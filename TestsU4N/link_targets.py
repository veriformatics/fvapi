"""E-A67b — V08a text is not the native symlink byte domain."""
from __future__ import annotations

import errno
import os
from functools import partial
from pathlib import Path

from TestsU4.diagnostic import export
from TestsU4.image import genesis_image
from TestsU4.model import State, summary
from TestsU4.oracle import id128
from TestsU4.transport import Failure, Harness, SetupError, check, equal, frame
from TestsU4N.binding import Case, J, Native, Trial, config, disk, materialize

SECRET = "u4n-link-private-marker"
RAW = SECRET.encode() + b"\xff\x80"
UNREPRESENTABLE = b"fixture_unrepresentable"


def name(index: int) -> str:
    return ".fvapi-tmp-" + id128(8041 + index)


def symlinks(targets: list[str]) -> J:
    return dict(op="import", acknowledgments=[], nodes=[dict(kind="symlink", path=name(i), target=text)
                for i, text in enumerate(targets)])


def terminal(s: Native, command: J) -> bytes:
    prior = s.output_bytes
    try:
        reply = s.send(command)
    except (SetupError, Failure):
        rc = s.process.wait(timeout=s.harness.timeout)
        s.stderr.seek(0)
        message = s.stderr.read()
        s.finish(assert_rc=False)
        equal(rc, 70, "V09 native fixture failure rc")
        equal(s.output_bytes, prior, "no partial response, attachment or descriptor")
        for marker in (SECRET.encode(), b"private-marker", name(0).encode(), os.fsencode(s.root)):
            check(marker not in message, "diagnostic contains fixture content or path")
        return message
    raise Failure(f"native fixture returned a frame: {reply.header['decision']}, expected fatal diagnostic")


def named(message: bytes, expected: bytes = UNREPRESENTABLE) -> None:
    check(expected in message, f"missing {expected.decode()} in content-free diagnostic")


def guard(root: Path, *, create: bool = False) -> tuple[int, bytes]:
    sibling = root.parent/SECRET
    if create:
        sibling.write_bytes(b"sibling-must-stay")
    return sibling.stat().st_ino, sibling.read_bytes()


def preflight(t: Trial, bad: str) -> None:
    root = t.root(); original = guard(root, create=True)
    with t.session(root, fixture="0:0") as s:
        s.send(config()).ok()
        request = symlinks([SECRET+"-first", bad])
        if t.plant:
            request["nodes"][1]["target"] = SECRET
        message = terminal(s, request)
        check(not os.path.lexists(root), "known impossibility before root mkdir")
        check(not s.stem.with_suffix(".links").exists(), "no earlier symlink constructed")
        equal(guard(root), original, "existing sibling unchanged")
        named(message)


def malformed(t: Trial) -> None:
    for bad in ("", SECRET+"x"*(4097-len(SECRET)), "λ"*2049):
        root = t.root(); original = guard(root, create=True)
        with t.session(root) as s:
            s.send(config()).ok()
            request = symlinks([SECRET, bad])
            if t.plant:
                request["nodes"][1]["target"] = SECRET+"\0end"
            s.misuse(frame(request)); s.finish(assert_rc=False)
            check(not os.path.lexists(root), "malformed V08a wrote a partial fixture")
            equal(guard(root), original)


def boundary(t: Trial) -> None:
    targets = ["z", "λ"*2047, "λ"*2047+"!", SECRET+"Q"*(4095-len(SECRET))]
    equal([len(text.encode()) for text in targets], [1, 4094, 4095, 4095])
    root = t.root(); original = guard(root, create=True)
    with t.session(root) as s:
        s.send(config()).ok()
        equal(s.send(symlinks(targets)).ok(), {"nodes": len(targets)}, "representable target accepted")
        if t.plant:
            p = root/name(2); p.unlink(); p.symlink_to(targets[2][:-1])
        for i, expected in enumerate(targets):
            equal(os.readlink(os.fsencode(root/name(i))), expected.encode(), "exact on-disk target bytes")
        equal(guard(root), original)


def at_call(t: Trial, code: int) -> None:
    targets = [f"{SECRET}-{i}" for i in range(5)]
    for stop in ([0, 1, 2, 3, 4, 5] if t.exhaustive else [0, 3]):
        root = t.root(); original = guard(root, create=True)
        message = b""
        with t.session(root, fixture=f"{0 if stop and t.plant else stop}:{code}") as s:
            s.send(config()).ok()
            if stop:
                message = terminal(s, symlinks(targets))
            else:
                equal(s.send(symlinks(targets)).ok(), {"nodes": len(targets)})
            log = s.stem.with_suffix(".links")
            check(log.is_file(), "positive fixture symlink control")
            count = stop-1 if stop else len(targets)
            expect = [f"{i+1} 0 0" for i in range(count)]
            if stop:
                expect.append(f"{stop} -1 {code}")
            equal(log.read_text().splitlines(), expect, "n-th real setup call, no retry or later calls")
            check(root.is_dir(), "call-time failure preserves incomplete root")
            actual = {p.name: os.readlink(p) for p in root.iterdir()}
            equal(len(actual), count, "exact successful prefix remains")
            check(actual.items() <= {name(i): text for i, text in enumerate(targets)}.items(), "surviving links exact")
            equal(guard(root), original)
        if stop:
            # Deliberately no control or lock in this image, independent of setup order.
            before = disk(root)
            with t.session(root) as recovered:
                recovered.send(config()).ok()
                recovered.send(dict(op="open")).err("corrupt", stage="node")
                recovered.fds(closed=True)
            equal(disk(root), before, "setup failure leaves no usable or repaired store")
            t.probes.append(dict(attempt=stop, errno=code, surviving=count))
            named(message, UNREPRESENTABLE if code == errno.ENAMETOOLONG else b"fixture_setup")


def raw_export(t: Trial, *, paged: bool, selected: bool) -> None:
    root = t.root(); original = guard(root, create=True)
    image = genesis_image(); materialize(root, image)
    with t.session(root) as s:
        s.send(config()).ok(); equal(s.send(dict(op="open")).ok(), summary(State()))
        before, snap = export(s, paged=paged)
        equal(before.files, image.files, "control export before raw link")
        p = root/("CURRENT" if selected else name(0))
        if selected:
            p.unlink()
        os.symlink(RAW, os.fsencode(p))
        if not selected:
            try:
                got, got_snap = export(s, paged=paged)
            except SetupError as exc:
                raise Failure("out-of-scope link stopped selected-only export") from exc
            equal((got.files, got.special, got.acknowledgments, got_snap),
                  (before.files, before.special, before.acknowledgments, snap), "outside scope invisible")
        if t.plant:
            p.unlink()
            if selected:
                p.write_bytes(image.files["CURRENT"])
            else:
                p.symlink_to(SECRET)
        named(terminal(s, dict(op="export", include_unselected=not selected, paged=paged)))
        equal(os.readlink(os.fsencode(p)), RAW, "export does not rewrite invalid bytes")
        equal(guard(root), original)


def structural(t: Trial) -> None:
    for control in (True, False):
        root = t.root(); image = genesis_image(); materialize(root, image)
        key = "CURRENT" if control else next(p for p in image.files if p.startswith("records/"))
        p = root/key; p.unlink(); os.symlink(RAW, os.fsencode(p))
        if t.plant:
            p.unlink(); p.write_bytes(image.files[key])
        with t.session(root) as s:
            s.send(config()).ok()
            reply = s.send(dict(op="open"))
            equal(reply.header.get("error"), dict(tag="corrupt", stage="current" if control else "node"),
                  "normal open uses structural classification")
            s.fds(closed=True)
        equal(os.readlink(os.fsencode(p)), RAW)


def model(t: Trial) -> None:
    targets = ["\0", SECRET+"\0suffix", "λ"*2048, "a"*4096]
    image = genesis_image()
    for i, text in enumerate(targets):
        image.special[name(i)] = dict(kind="symlink", target=text)
    if t.plant:
        image.special[name(1)]["target"] = SECRET
    with Harness(t.driver, t.timeout, t.evidence).session("model") as s:
        s.send(config()).ok(); image.import_into(s)
        equal(s.send(dict(op="open")).ok(), summary(State()))
        for paged in (False, True):
            got, _ = export(s, paged=paged, include_unselected=True)
            equal([got.special[name(i)]["target"] for i in range(len(targets))], targets,
                  "model V08a exact target including NUL")
        s.send(dict(op="close")).ok()


def cases() -> list[Case]:
    clause = "E-A67b,V08a,V09"
    out = [
        Case("links/nul", clause, "embedded NUL truncated or accepted", partial(preflight, bad=SECRET+"\0suffix")),
        Case("links/4096", clause, "byte ceiling checked after creation", partial(preflight, bad="λ"*2048)),
        Case("links/4095", clause, "legal boundary dropped or rewritten", boundary),
        Case("links/late-limit", clause, "late ENAMETOOLONG misclassified", partial(at_call, code=errno.ENAMETOOLONG)),
        Case("links/late-io", clause, "ordinary setup error called unrepresentable", partial(at_call, code=errno.EIO)),
        Case("links/normal-open", clause, "native read confused with fixture export", structural),
        Case("links/usage", clause, "invalid transport treated as host failure", malformed),
        Case("links/model", clause, "native constraints leaked into model", model),
    ]
    for selected in (False, True):
        for paged in (False, True):
            ident = "links/raw-" + ("selected" if selected else "loose") + ("-paged" if paged else "-inline")
            out.append(Case(ident, clause+",E-A24b", "omitted raw link, wrong scope or partial export",
                            partial(raw_export, selected=selected, paged=paged)))
    return out


def controls() -> dict[str, tuple[str, str, str]]:
    effects = {"4095": ("shorten actual target", "exact on-disk target bytes"),
               "usage": ("send valid embedded NUL instead", "misuse exits usage2"),
               "normal-open": ("put original bytes back", "normal open uses structural"),
               "model": ("truncate target in transport", "model V08a exact"),
               "late-limit": ("suppress injected errno", "native fixture returned a frame"),
               "late-io": ("suppress injected errno", "native fixture returned a frame")}
    return {c.ident: (c.ident, *effects.get(c.ident.split("/")[1], ("use a representable fixture", "native fixture returned a frame")))
            for c in cases()}
