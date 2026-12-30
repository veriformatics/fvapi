"""Named contract test cases for U9 Section B (HTTP/TLS/IPv6 exchange, curl config, B3-B6)."""
from __future__ import annotations

import json
import socket

from TestsU9.cases_a import Case, Ctx, check, same
from TestsU9.server import (
    PIECE_SIZE,
    ChunkedResp,
    CutShortResp,
    JsonResp,
    MockService,
    RedirectResp,
    Resp,
    Sequence,
    SilentDropResp,
    SlowResp,
    canonical_json,
    make_bundle,
)
from TestsU9.tools import (
    TEST_KEY,
    make_clean_env,
    make_curl_wrapper,
    make_synthetic_prefix,
    run_cli,
    stage_bin,
    write_key_file,
)


def _parse_curl_config(text: str) -> list[tuple[str, str | None]]:
    out: list[tuple[str, str | None]] = []
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if "=" in line:
            k, v = line.split("=", 1)
            k = k.strip()
            v = v.strip()
            if len(v) >= 2 and v[0] == '"' and v[-1] == '"':
                v = v[1:-1]
            out.append((k, v))
        else:
            out.append((line, None))
    return out


def _case_curl_invocation_and_config(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    bundle = make_bundle()
    cw = make_curl_wrapper(ctx.home)

    with MockService(
        host="127.0.0.1",
        tls_cert=ctx.certs.srv_127_cert,
        tls_key=ctx.certs.srv_127_key,
        expected_key=TEST_KEY,
        bundles=[bundle],
    ) as srv:
        # Pollute caller environment with proxy/TLS/curl vars that MUST NOT reach curl (B1)
        env = make_clean_env(
            ctx.home,
            path_prefix=[cw.bin_dir],
            url=srv.url,
            key_file=key_f,
            ca_file=ctx.certs.ca_cert,
            extra={
                "HTTP_PROXY": "http://127.0.0.1:9",
                "HTTPS_PROXY": "http://127.0.0.1:9",
                "ALL_PROXY": "http://127.0.0.1:9",
                "CURL_CA_BUNDLE": "/nonexistent/ca.pem",
                "SSL_CERT_FILE": "/nonexistent/cert.pem",
                "SSLKEYLOGFILE": str(ctx.home / "keylog.txt"),
            },
        )
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 0, f"https lookup failed: {res.stdout} {res.stderr}")
        recs = cw.records()
        same(len(recs), 2, "expected 2 curl calls (lookup POST + archive GET)")

        for idx, rec in enumerate(recs):
            same(rec["argv"], ["-q", "--config", "-"], f"curl[{idx}] argv")
            same(set(rec["env"].keys()), {"PATH", "LC_ALL"}, f"curl[{idx}] env leaked extra vars")
            same(rec["env"]["LC_ALL"], "C", f"curl[{idx}] LC_ALL")
            check(TEST_KEY not in " ".join(rec["argv"]), "key in curl argv")
            check(TEST_KEY not in json.dumps(rec["env"]), "key in curl env")
            check("ca.pem" in rec["cwd_files"], f"curl[{idx}] missing relative ca.pem in run cwd")
            check("none" in rec["cwd_files"], f"curl[{idx}] missing empty directory none beside ca.pem (B1 v2.8)")
            check(rec["cwd_files"]["none"]["is_dir"], f"curl[{idx}] none must be a directory (B1 v2.8)")
            check(rec["cwd_files"]["none"]["is_empty_dir"], f"curl[{idx}] none must be empty (B1 v2.8)")
            same(rec["cwd_files"]["none"]["mode"], "0o700", f"curl[{idx}] none directory mode")
            items = _parse_curl_config(rec["stdin"])
            keys = [k for k, _ in items]
            kv = dict(items)
            headers = [v for k, v in items if k == "header"]
            check("location" not in keys, "curl config must not follow redirects")
            same(kv.get("proto"), "=https", "proto")
            check("http1.1" in keys, "http1.1 missing")
            same(kv.get("noproxy"), "*", "noproxy")
            check("tlsv1.2" in keys, "tlsv1.2 missing")
            same(kv.get("cacert"), "ca.pem", "relative cacert")
            same(kv.get("capath"), "none", "relative capath = none beside cacert (B2 v2.8)")
            check(f"Authorization: Bearer {TEST_KEY}" in headers, "auth header missing")
            ua = kv.get("user-agent") or ""
            check(ua.startswith("fvapi/"), "user-agent")
            same(kv.get("connect-timeout"), "10", "connect-timeout")
            same(kv.get("max-time"), "900", "max-time")
            same(kv.get("speed-limit"), "1024", "speed-limit")
            same(kv.get("speed-time"), "30", "speed-time")
            same(kv.get("output"), "-", "output")
            same(kv.get("write-out"), "%{http_code}", "write-out")
            check("silent" in keys and "show-error" in keys and "globoff" in keys, "silent/show-error/globoff")
            if idx == 0:
                same(kv.get("max-filesize"), "8388608", "lookup bound")
                same(kv.get("data-binary"), "@body", "relative body")
                check("Content-Type: application/json" in headers, "content-type")
                check("Expect:" in headers, "Expect: header")
                check("body" in rec["cwd_files"], "body file in run cwd")
            else:
                same(kv.get("max-filesize"), "16777216", "archive bound")
                check("data-binary" not in keys, "GET must not have data-binary")
        check(not (ctx.home / "keylog.txt").exists(), "SSLKEYLOGFILE was honoured")

    # Plain HTTP (no CA) must NOT emit cacert or capath
    cw_http = make_curl_wrapper(ctx.home / "http-cw")
    with MockService(host="127.0.0.1", expected_key=TEST_KEY, bundles=[bundle]) as srv_h:
        env_h = make_clean_env(ctx.home / "http-env", path_prefix=[cw_http.bin_dir], url=srv_h.url, key_file=key_f)
        res_h = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_h)
        same(res_h.rc, 0, f"http lookup failed: {res_h.stdout} {res_h.stderr}")
        hrecs = cw_http.records()
        same(len(hrecs), 2, "expected 2 http curl calls")
        for idx, rec in enumerate(hrecs):
            hitems = _parse_curl_config(rec["stdin"])
            hkeys = [k for k, _ in hitems]
            check("cacert" not in hkeys and "capath" not in hkeys, f"http curl[{idx}] must not set cacert/capath")
            check("none" not in rec["cwd_files"], f"http curl[{idx}] should not create capath dir none")


def _case_tls_and_ipv6(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    bundle = make_bundle()

    # 1. HTTPS on 127.0.0.1 with right CA -> pass
    with MockService(host="127.0.0.1", tls_cert=ctx.certs.srv_127_cert, tls_key=ctx.certs.srv_127_key, expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home / "c1", url=srv.url, key_file=key_f, ca_file=ctx.certs.ca_cert)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 0, f"https 127.0.0.1 failed: {res.stdout} {res.stderr}")

    # 2. HTTPS on 127.0.0.1 with wrong hostname cert -> exit 5 unreachable (no retries)
    with MockService(host="127.0.0.1", tls_cert=ctx.certs.srv_wrong_cert, tls_key=ctx.certs.srv_wrong_key, expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home / "c2", url=srv.url, key_file=key_f, ca_file=ctx.certs.ca_cert)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 5, f"wrong cert name should fail 5: {res.stdout}")
        same(res.json_obj()["error"], "unreachable")

    # 3. HTTPS on 127.0.0.1 with unknown CA -> exit 5 unreachable
    with MockService(host="127.0.0.1", tls_cert=ctx.certs.srv_unknown_cert, tls_key=ctx.certs.srv_unknown_key, expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home / "c3", url=srv.url, key_file=key_f, ca_file=ctx.certs.ca_cert)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 5, f"unknown CA should fail 5: {res.stdout}")
        same(res.json_obj()["error"], "unreachable")

    # 4. HTTP and HTTPS on [::1] (IPv6 loopback; must not silently skip)
    check(socket.has_ipv6, "IPv6 loopback is required for b2.tls-ca-and-ipv6")
    with MockService(host="::1", expected_key=TEST_KEY, bundles=[bundle]) as srv_v6:
        env = make_clean_env(ctx.home / "c4", url=srv_v6.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 0, f"http [::1] failed: {res.stdout} {res.stderr}")
    with MockService(host="::1", tls_cert=ctx.certs.srv_v6_cert, tls_key=ctx.certs.srv_v6_key, expected_key=TEST_KEY, bundles=[bundle]) as srv_v6s:
        env = make_clean_env(ctx.home / "c5", url=srv_v6s.url, key_file=key_f, ca_file=ctx.certs.ca_cert)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 0, f"https [::1] failed: {res.stdout} {res.stderr}")


def _case_redirects_statuses_features(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    bundle = make_bundle()

    # Redirects (301/302/307/308) MUST NOT be followed and MUST end as bad_response (exit 5), count=1
    for code in (301, 302, 307, 308):
        with MockService(
            expected_key=TEST_KEY,
            bundles=[bundle],
            route_handlers={
                ("POST", "/v1/lookup"): lambda _r, _i, c=code: RedirectResp(c, "/v1/redirect-target"),
                ("GET", "/v1/redirect-target"): lambda _r, _i: JsonResp(200, bundle.hit_body()),
                ("POST", "/v1/redirect-target"): lambda _r, _i: JsonResp(200, bundle.hit_body()),
            },
        ) as srv:
            env = make_clean_env(ctx.home / f"r{code}", url=srv.url, key_file=key_f)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 5, f"redirect {code} exit")
            same(res.json_obj()["error"], "bad_response", f"redirect {code} error")
            same(srv.count_path("/v1/redirect-target"), 0, f"redirect {code} was followed!")
            same(srv.count_path("/v1/lookup"), 1, f"redirect {code} was retried!")

    # Unlisted HTTP status (201, 418, 404 unknown_route) + malformed JSON -> bad_response (exit 5)
    for label, action in (
        ("status-201", JsonResp(201, bundle.hit_body())),
        ("status-418", JsonResp(418, {"detail": "teapot", "error": "malformed"})),
        ("unknown-route", JsonResp(404, {"detail": "nope", "error": "unknown_route"})),
        ("bad-json", Resp(200, b"{not json")),
        ("dup-key", Resp(200, b'{"outcome":"hit","outcome":"hit"}')),
        ("json-array", Resp(200, b"[1,2,3]")),
    ):
        with MockService(
            expected_key=TEST_KEY,
            route_handlers={("POST", "/v1/lookup"): lambda _r, _i, a=action: a},
        ) as srv:
            env = make_clean_env(ctx.home / label, url=srv.url, key_file=key_f)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 5, f"{label} exit")
            same(res.json_obj()["error"], "bad_response", f"{label} error")
            same(srv.count_path("/v1/lookup"), 1, f"{label} retried")

    # Unknown required_features on 200 and on 503 busy -> exit 6 unsupported, NEVER retried
    for label, status, body in (
        ("rf-200", 200, bundle.hit_body(extra={"required_features": ["future-v2"]})),
        ("rf-503", 503, {"detail": "busy", "error": "busy", "required_features": ["future-v2"]}),
    ):
        with MockService(
            expected_key=TEST_KEY,
            route_handlers={("POST", "/v1/lookup"): lambda _r, _i, s=status, b=body: JsonResp(s, b)},
        ) as srv:
            env = make_clean_env(ctx.home / label, url=srv.url, key_file=key_f)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 6, f"{label} exit")
            same(res.json_obj()["error"], "unsupported", f"{label} error")
            same(srv.count_path("/v1/lookup"), 1, f"{label} retried")

    # Server 400 unsupported (unknown digest tag) -> exit 6 unsupported
    with MockService(
        expected_key=TEST_KEY,
        route_handlers={("POST", "/v1/lookup"): lambda _r, _i: JsonResp(400, {"detail": "unknown tag", "error": "unsupported"})},
    ) as srv:
        env = make_clean_env(ctx.home / "u400", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--digest", "sd9:" + "a" * 64], env)
        same(res.rc, 6, "400 unsupported exit")
        same(res.json_obj()["error"], "unsupported")


def _case_chunked_and_bounds(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    bundle = make_bundle()

    # 1. Valid chunked JSON hit -> accepted (exit 0)
    hit_bytes = canonical_json(bundle.hit_body())
    chunks = [hit_bytes[i:i + 17] for i in range(0, len(hit_bytes), 17)]
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={("POST", "/v1/lookup"): lambda _r, _i: ChunkedResp(200, chunks)},
    ) as srv:
        env = make_clean_env(ctx.home / "ch-ok", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 0, f"chunked hit failed: {res.stdout} {res.stderr}")

    # 2. Too long WITH Content-Length (8,388,609 > 8,388,608 on lookup) -> curl 63 -> bad_response (exit 5), count=1
    big_len = 8_388_609
    with MockService(
        expected_key=TEST_KEY,
        route_handlers={
            ("POST", "/v1/lookup"): lambda _r, _i: CutShortResp(200, big_len, b"x" * 16, content_type="application/json"),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "len-over", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 5, f"over-length CL exit: {res.stdout}")
        same(res.json_obj()["error"], "bad_response")
        same(srv.count_path("/v1/lookup"), 1, "over-length retried")

    # 3. Too long WITHOUT Content-Length (chunked streaming > 4,194,304 on piece) -> bad_response (exit 5)
    sp = make_synthetic_prefix(ctx.home / "sp-over")
    # Build 4 MiB + 1 byte export -> 2 pieces; serve chunked > 4 MiB for piece 0
    piece_data = b"A" * PIECE_SIZE
    bundle2 = make_bundle(profile_id=sp.profile["id"], export_bytes=piece_data)
    p0_sha = bundle2.manifest["exports"][0]["pieces"][0]
    bdir = bundle2.materialize_dir(ctx.home / "bdir-over")
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    fvapi2, _ = stage_bin(ctx.home / "s2", ctx.fvapi, synthetic_helper={"mode": "ok"})
    over_chunks = [b"B" * 65536] * 65  # 4,259,840 > 4,194,304
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle2],
        route_handlers={
            ("GET", f"/v1/bundles/{bundle2.archive_sha256}/pieces/{p0_sha}"): lambda _r, _i: ChunkedResp(200, over_chunks, content_type="application/octet-stream"),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "ch-over", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi2, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res.rc, 5, f"chunked over-bound piece exit: {res.stdout} {res.stderr}")
        same(res.json_obj()["error"], "bad_response")

    # 4. Exact 4,194,304-byte piece boundary -> accepted!
    with MockService(expected_key=TEST_KEY, bundles=[bundle2]) as srv:
        env = make_clean_env(ctx.home / "ch-exact", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi2, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res.rc, 0, f"exact 4 MiB piece failed: {res.stdout} {res.stderr}")


def _case_cut_short_silent_and_key_scrub(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    bundle = make_bundle()

    # 1. Cut short on lookup -> NEVER retried (count=1), unreachable (exit 5)
    with MockService(
        expected_key=TEST_KEY,
        route_handlers={("POST", "/v1/lookup"): lambda _r, _i: CutShortResp(200, 1000, b'{"outcome":"hi', content_type="application/json")},
    ) as srv:
        env = make_clean_env(ctx.home / "cut-lu", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 5)
        same(res.json_obj()["error"], "unreachable")
        same(srv.count_path("/v1/lookup"), 1, "lookup must NOT retry cut-short transfer")

    # 2. Silent drop on lookup -> NEVER retried (count=1), unreachable (exit 5)
    with MockService(
        expected_key=TEST_KEY,
        route_handlers={("POST", "/v1/lookup"): lambda _r, _i: SilentDropResp()},
    ) as srv:
        env = make_clean_env(ctx.home / "drop-lu", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 5)
        same(res.json_obj()["error"], "unreachable")
        same(srv.count_path("/v1/lookup"), 1, "lookup must NOT retry silent drop")

    # 3. Cut short then OK on GET (fetch) -> retries and succeeds!
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("GET", "/v1/entries/demo.entry"): Sequence([
                CutShortResp(200, 1000, b'{"id":', content_type="application/json"),
                JsonResp(200, bundle.entry_body()),
            ]),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "cut-get", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "out-cut")], env)
        same(res.rc, 0, f"GET cut-short retry failed: {res.stdout} {res.stderr}")
        same(srv.count_path("/v1/entries/demo.entry"), 2)

    # 4. Silent drop then OK on GET (fetch) -> retries and succeeds!
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("GET", "/v1/entries/demo.entry"): Sequence([
                SilentDropResp(),
                JsonResp(200, bundle.entry_body()),
            ]),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "drop-get", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "out-drop")], env)
        same(res.rc, 0, f"GET silent-drop retry failed: {res.stdout} {res.stderr}")
        same(srv.count_path("/v1/entries/demo.entry"), 2)

    # 5. Curl stderr holding key -> scrubbed completely from JSON detail + stderr (B3)
    cw = make_curl_wrapper(ctx.home / "scrub", script=[
        {"action": "fake", "rc": 60, "stderr": f"curl: (60) cert failure near {TEST_KEY}\nMore details here: https://curl.se/docs/sslcerts.html\n"},
    ])
    env_sc = make_clean_env(ctx.home / "scrub-env", path_prefix=[cw.bin_dir], url="http://127.0.0.1:1", key_file=key_f)
    res_sc = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_sc)
    same(len(cw.records()), 1, "curl wrapper was not invoked for key-scrub test")
    same(res_sc.rc, 5)
    same(res_sc.json_obj()["error"], "unreachable")
    same(res_sc.json_obj()["detail"], "", "detail holding key must be empty (B3)")
    check(TEST_KEY not in res_sc.stdout and TEST_KEY not in res_sc.stderr, "key leaked from curl stderr into output!")

    # 5b. B3 v2.8: curl stderr detail = last line starting with `curl: (`, else last non-empty line
    for label, raw_stderr, want_detail in (
        (
            "advice-after-curl",
            "curl: (60) SSL certificate problem: self-signed certificate\n"
            "More details here: https://curl.se/docs/sslcerts.html\n\n"
            "curl failed to verify the legitimacy of the server.\n",
            "curl: (60) SSL certificate problem: self-signed certificate",
        ),
        (
            "two-curl-lines",
            "curl: (6) first line\n"
            "curl: (60) second curl error line\n"
            "More details here: https://curl.se/docs/sslcerts.html\n",
            "curl: (60) second curl error line",
        ),
        (
            "no-curl-prefix",
            "transport layer warning\n"
            "final non-curl stderr line\n\n",
            "final non-curl stderr line",
        ),
        (
            "key-on-unselected-advice-line",
            "curl: (60) SSL certificate problem: clean chosen line\n"
            f"More details here: {TEST_KEY}\n",
            "curl: (60) SSL certificate problem: clean chosen line",
        ),
    ):
        cw_d = make_curl_wrapper(ctx.home / f"det-{label}", script=[
            {"action": "fake", "rc": 60, "stderr": raw_stderr},
        ])
        env_d = make_clean_env(ctx.home / f"det-env-{label}", path_prefix=[cw_d.bin_dir], url="http://127.0.0.1:1", key_file=key_f)
        res_d = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_d)
        same(len(cw_d.records()), 1, f"{label}: curl wrapper was not invoked")
        same(res_d.rc, 5, f"{label}: exit code")
        same(res_d.json_obj()["error"], "unreachable", f"{label}: error")
        same(res_d.json_obj()["detail"], want_detail, f"{label}: wrong curl stderr line chosen (B3 v2.10)")
        check(TEST_KEY not in res_d.stdout and TEST_KEY not in res_d.stderr, f"{label}: key leaked!")

    # 6. Service error detail repeating the key (B3 v2.4/v2.6) -> key in NO output (JSON or plain)!
    from TestsU9.server import miss_body
    for label, status, payload, want_rc in (
        ("srv-500", 500, {"detail": f"echoed key {TEST_KEY} back", "error": "internal"}, 5),
        ("srv-401", 401, {"detail": f"bad bearer {TEST_KEY}", "error": "unauthorized"}, 5),
        ("srv-miss", 404, miss_body([("spec_id", "demo.spec", [])], detail=f"miss key {TEST_KEY}"), 3),
    ):
        with MockService(
            expected_key=TEST_KEY,
            route_handlers={("POST", "/v1/lookup"): lambda _r, _i, s=status, p=payload: JsonResp(s, p)},
        ) as srv:
            env_k = make_clean_env(ctx.home / label, url=srv.url, key_file=key_f)
            for flags in (["--json", "lookup", "--spec", "demo.spec"], ["lookup", "--spec", "demo.spec"]):
                rk = run_cli(fvapi, flags, env_k)
                same(rk.rc, want_rc, f"{label} {flags} exit")
                check(TEST_KEY not in rk.stdout and TEST_KEY not in rk.stderr, f"key leaked from service {label} error detail!")
            same(srv.count_path("/v1/lookup"), 2, f"{label}: expected 2 requests (json + plain)")


def _case_retries_get(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    bundle = make_bundle()

    # 1. GET: 503 busy x 2 then 200 -> succeeds on 3rd attempt, with ~1s + ~2s gaps
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("GET", "/v1/entries/demo.entry"): Sequence([
                JsonResp(503, {"detail": "busy1", "error": "busy"}),
                JsonResp(503, {"detail": "busy2", "error": "busy"}),
                JsonResp(200, bundle.entry_body()),
            ]),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "g1", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "o1")], env)
        same(res.rc, 0, f"GET 503x2+200 failed: {res.stdout}")
        reqs = [r for r in srv.snapshot_requests() if r.path == "/v1/entries/demo.entry"]
        same(len(reqs), 3, "expected exactly 3 GET attempts")
        check(reqs[1].timestamp - reqs[0].timestamp >= 0.8, "first retry delay < 1s")
        check(reqs[2].timestamp - reqs[1].timestamp >= 1.7, "second retry delay < 2s")

    # 2. GET: 503 busy x 4 -> stops at 3 attempts, returns error=busy (exit 5)
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("GET", "/v1/entries/demo.entry"): Sequence([
                JsonResp(503, {"detail": "busy", "error": "busy"}),
                JsonResp(503, {"detail": "busy", "error": "busy"}),
                JsonResp(503, {"detail": "busy", "error": "busy"}),
                JsonResp(200, bundle.entry_body()),
            ]),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "g2", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "o2")], env)
        same(res.rc, 5)
        same(res.json_obj()["error"], "busy")
        same(srv.count_path("/v1/entries/demo.entry"), 3, "GET retried more than 3 times!")

    # 3. GET: proxy 502, 503 HTML, 504 HTML -> retried up to 3 -> unreachable
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("GET", "/v1/entries/demo.entry"): Sequence([
                Resp(502, b"<html>Bad Gateway</html>", content_type="text/html"),
                Resp(503, b"<html>Service Unavailable</html>", content_type="text/html"),
                Resp(504, b"<html>Gateway Timeout</html>", content_type="text/html"),
                JsonResp(200, bundle.entry_body()),
            ]),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "g3", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "o3")], env)
        same(res.rc, 5)
        same(res.json_obj()["error"], "unreachable")
        same(srv.count_path("/v1/entries/demo.entry"), 3, "GET proxy 502-504 retry count")

    # 4. GET: non-retryable 500 internal & 401 unauthorized -> count=1
    for status, code in ((500, "internal"), (401, "unauthorized")):
        with MockService(
            expected_key=TEST_KEY,
            route_handlers={("GET", "/v1/entries/demo.entry"): lambda _r, _i, s=status, c=code: JsonResp(s, {"detail": c, "error": c})},
        ) as srv:
            env = make_clean_env(ctx.home / f"g-{status}", url=srv.url, key_file=key_f)
            res = run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / f"o-{status}")], env)
            same(res.rc, 5)
            same(res.json_obj()["error"], code)
            same(srv.count_path("/v1/entries/demo.entry"), 1, f"GET must not retry {status}")


def _case_retries_lookup_strict(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    bundle = make_bundle()

    # 1. Lookup behind 503 busy x 2 then 200 -> retries and succeeds (count=3)
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("POST", "/v1/lookup"): Sequence([
                JsonResp(503, {"detail": "busy", "error": "busy"}),
                JsonResp(503, {"detail": "busy", "error": "busy"}),
                JsonResp(200, bundle.hit_body()),
            ]),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "l1", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 0, f"lookup 503 busy retry failed: {res.stdout}")
        same(srv.count_path("/v1/lookup"), 3)

    # 2. Lookup behind curl 6 and curl 7 -> retries and succeeds
    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        cw = make_curl_wrapper(ctx.home / "l2-cw", script=[
            {"action": "fake", "rc": 6, "stderr": "could not resolve host\n"},
            {"action": "fake", "rc": 7, "stderr": "failed to connect\n"},
            {"action": "pass"},
        ])
        env = make_clean_env(ctx.home / "l2", path_prefix=[cw.bin_dir], url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 0, f"lookup curl 6/7 retry failed: {res.stdout}")
        same(len(cw.records()), 4, "expected 3 lookup curls + 1 archive curl")

    # 3. Lookup behind proxy 502 / 503 / 504 -> NEVER retried (count=1), unreachable (exit 5)
    for st in (502, 503, 504):
        with MockService(
            expected_key=TEST_KEY,
            route_handlers={("POST", "/v1/lookup"): lambda _r, _i, s=st: Resp(s, b"<html>proxy error</html>", content_type="text/html")},
        ) as srv:
            env = make_clean_env(ctx.home / f"lp{st}", url=srv.url, key_file=key_f)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 5, f"lookup proxy {st} exit")
            same(res.json_obj()["error"], "unreachable", f"lookup proxy {st} error")
            same(srv.count_path("/v1/lookup"), 1, f"lookup retried behind proxy {st}!")

    # 4. Lookup behind curl 18, 28, 35, 52, 55, 56 (answer may have been recorded!) -> NEVER retried!
    for crc in (18, 28, 35, 52, 55, 56):
        cw = make_curl_wrapper(ctx.home / f"lc{crc}", script=[
            {"action": "fake", "rc": crc, "stderr": f"simulated curl {crc}\n"},
        ])
        env = make_clean_env(ctx.home / f"lc{crc}-env", path_prefix=[cw.bin_dir], url="http://127.0.0.1:1", key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 5, f"lookup curl {crc} exit")
        same(res.json_obj()["error"], "unreachable")
        same(len(cw.records()), 1, f"lookup retried behind curl {crc}!")


def _case_parallel_pieces_kept(ctx: Ctx) -> None:
    sp = make_synthetic_prefix(ctx.home)
    # 3-piece export (2 full 4 MiB pieces + small tail) -> fast in loopback RAM (<0.2s)
    exp_bytes = (b"P0" * (PIECE_SIZE // 2)) + (b"P1" * (PIECE_SIZE // 2)) + b"P2-tail-bytes\n"
    bundle = make_bundle(profile_id=sp.profile["id"], export_bytes=exp_bytes)
    p0, p1, p2 = bundle.manifest["exports"][0]["pieces"]
    bdir = bundle.materialize_dir(ctx.home / "bundle")
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, synthetic_helper={"mode": "ok"})
    cache = ctx.home / "cache"

    # First run: piece 1 returns 500 internal; pieces 0 and 2 succeed and MUST be kept in cache (B6)
    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("GET", f"/v1/bundles/{bundle.archive_sha256}/pieces/{p1}"): lambda _r, _i: JsonResp(500, {"detail": "boom", "error": "internal"}),
        },
    ) as srv1:
        env = make_clean_env(ctx.home, url=srv1.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix, cache_dir=cache)
        res1 = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res1.rc, 5, f"piece 500 should exit 5: {res1.stdout}")
        same(res1.json_obj()["error"], "internal")
        check((cache / "objects" / p0[:2] / p0[2:]).is_file(), "piece 0 was not kept after piece 1 failed")
        check((cache / "objects" / p2[:2] / p2[2:]).is_file(), "piece 2 was not kept after piece 1 failed")
        check(not (cache / "objects" / p1[:2] / p1[2:]).exists(), "failed piece 1 must not be in cache")

    # Second run: all pieces work; server must ONLY be asked for piece 1 (0 and 2 come from cache!)
    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv2:
        env = make_clean_env(ctx.home, url=srv2.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix, cache_dir=cache)
        res2 = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res2.rc, 0, f"second verify failed: {res2.stdout} {res2.stderr}")
        asked = [r.path for r in srv2.snapshot_requests()]
        same(asked, [f"/v1/bundles/{bundle.archive_sha256}/pieces/{p1}"], "already-cached pieces were re-fetched")


def _case_slow_transfer(ctx: Ctx) -> None:
    """B2/B3/B5: response trickling below speed-limit (1024 B/s) for 30 s -> curl exit 28 -> unreachable, lookup count=1."""
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    slow_body = b"{" + (b" " * 400) + b"}"
    with MockService(
        expected_key=TEST_KEY,
        route_handlers={
            ("POST", "/v1/lookup"): lambda _r, _i: SlowResp(200, slow_body, chunk_size=2, chunk_delay=0.5),
        },
    ) as srv:
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env, timeout=50.0)
        same(res.rc, 5, f"slow transfer exit: {res.stdout} {res.stderr}")
        same(res.json_obj()["error"], "unreachable")
        same(srv.count_path("/v1/lookup"), 1, "slow lookup must not retry behind curl 28")


def cases() -> list[Case]:
    return [
        Case("b1.curl-invocation-config", "B1/B2", "Exact curl argv, clean env (PATH+LC_ALL=C), relative files, all B2 lines, no redirect/key leak", _case_curl_invocation_and_config),
        Case("b2.tls-ca-and-ipv6", "A1/B2", "HTTPS with right CA, wrong cert hostname, unknown CA, plus HTTP and HTTPS on [::1]", _case_tls_and_ipv6),
        Case("b3.redirects-statuses-features", "B3/api", "301/302/307/308 not followed, unlisted status, bad JSON, unknown required_features, 400 unsupported", _case_redirects_statuses_features),
        Case("b3.chunked-and-bounds", "B3/B4", "Valid chunked JSON, over-bound with Content-Length (curl 63), over-bound chunked stream, exact 4 MiB piece", _case_chunked_and_bounds),
        Case("b3.cut-silent-key-scrub", "B3/B5", "Cut-short and silent-drop responses (GET retries vs lookup no-retry) and key scrubbed from curl stderr", _case_cut_short_silent_and_key_scrub),
        Case("b3.slow-transfer", "B2/B3/B5", "Trickle transfer below 1024 B/s for 30 s triggers curl speed-time (28) -> unreachable, lookup not retried", _case_slow_transfer),
        Case("b5.retries-get", "B5", "GET retries max 3 (1s+2s) on 503 busy and proxy 502-504, never on 500/401", _case_retries_get),
        Case("b5.retries-lookup-strict", "B5", "Lookup retries only 503 busy and curl 6/7, NEVER proxy 502-504 or curl 18/28/35/52/55/56", _case_retries_lookup_strict),
        Case("b6.parallel-pieces-kept", "B6/C1", "Multi-piece download keeps arrived pieces on partial failure and resumes from cache", _case_parallel_pieces_kept),
    ]
