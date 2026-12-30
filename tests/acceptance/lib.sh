#!/usr/bin/env bash
# Undocumented seams live here; their rulings belong in docs/api.md.
if [[ ${FVAPI_ACCEPTANCE_LIB_LOADED:-} == 1 ]]; then return 0; fi
FVAPI_ACCEPTANCE_LIB_LOADED=1
ACCEPTANCE_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
ACCEPTANCE_ROOT=$(cd -- "$ACCEPTANCE_DIR/../.." && pwd)
FVAPI_BIN=${FVAPI_BIN:-$ACCEPTANCE_ROOT/.lake/build/bin/fvapi}
LEAN_BIN=${LEAN_BIN:-/opt/lean/bin/lean}
CALL_TIMEOUT=${FVAPI_ACCEPTANCE_TIMEOUT:-180}
TERMS='provisional: internal evaluation only'
declare -a TEST_IDS=() TEST_FUNCS=() TEST_DESCRIPTIONS=()

register() { TEST_IDS+=("$1"); TEST_FUNCS+=("$2"); TEST_DESCRIPTIONS+=("$3"); }
fail() { printf 'ASSERTION: %s\n' "$*" >&2; return 1; }
need_binary() {
  [[ $FVAPI_BIN == /* && -x $FVAPI_BIN ]] || fail "BIN_NOT_FOUND: FVAPI_BIN is not an absolute executable: $FVAPI_BIN"
}
assert_eq() { [[ $1 == "$2" ]] || fail "expected [$2], got [$1]${3:+: $3}"; }
assert_json() {
  if ! jq -se 'length==1' "$1" >/dev/null || ! jq -e "$2" "$1" >/dev/null; then
    fail "JSON assertion [$2] on $1"
  fi
}
assert_file() { [[ -s $1 ]] || fail "missing/empty file: $1"; }
sha256() { sha256sum "$1" | cut -d ' ' -f 1; }
json_string() { jq -Rn --arg value "$1" '$value'; }

# U7 A3/C9: private state, founder key, ephemeral listener, ready file and event sink.
key_bootstrap() {
  client_env timeout "$CALL_TIMEOUT" "$FVAPI_BIN" admin init --state "$STORE" --output "$KEY_FILE"
}
key_replace() {
  client_env timeout "$CALL_TIMEOUT" "$FVAPI_BIN" admin key replace --state "$STORE" --output "$1"
}
start_server() {
  local deadline
  rm -f -- "$CASE/ready.json"
  HOME="$CASE/home" XDG_CONFIG_HOME="$CASE/home/.config" \
    FVAPI_CLAIM_TTL_MS="${CLAIM_TTL_MS:-120000}" \
    FVAPI_CERTIFICATE_BUDGET_MS="${CERTIFICATE_BUDGET_MS:-1000}" FVAPI_PAGE_MAX_BYTES="${PAGE_MAX_BYTES:-65536}" \
    "$FVAPI_BIN" serve --state "$STORE" --listen 127.0.0.1:0 --events "$CASE/events.jsonl" \
      --ready-file "$CASE/ready.json" >>"$CASE/server.log" 2>&1 &
  SERVER_PID=$!
  deadline=$((SECONDS + 15))
  until [[ -s $CASE/ready.json ]] && URL=$(jq -er '.url' "$CASE/ready.json" 2>/dev/null) &&
    [[ $URL =~ ^http://127\.0\.0\.1:[0-9]+$ ]] &&
    curl --noproxy '*' -fsS --max-time 1 "$URL/v1/health" >"$CASE/health.json" 2>/dev/null; do
    kill -0 "$SERVER_PID" 2>/dev/null || { fail 'server exited before readiness'; return 1; }
    (( SECONDS < deadline )) || { fail 'server did not become ready within 15 seconds'; return 1; }
    sleep 0.05
  done
}
boot() {
  STORE="$CASE/store"; KEY_FILE="$CASE/key"; mkdir -p -- "$CASE/home"
  key_bootstrap >"$CASE/key-bootstrap.json" 2>"$CASE/key-bootstrap.err"
  assert_file "$KEY_FILE"
  KEY=$(<"$KEY_FILE")
  [[ $KEY =~ ^fvapi_[^_]+_.+$ ]] || fail 'bootstrap did not produce a founder bearer key'
  start_server
}
stop_server() {
  [[ -n ${SERVER_PID:-} ]] || return 0
  kill "$SERVER_PID" 2>/dev/null || true
  wait "$SERVER_PID" 2>/dev/null || true
  SERVER_PID=
  if [[ -n ${URL:-} ]] && curl --noproxy '*' -fsS --max-time 1 "$URL/v1/health" >/dev/null 2>&1; then
    fail 'listener still accepts requests after server shutdown'
  fi
}
cleanup_case() {
  if [[ -n ${MCP_PID:-} ]]; then
    kill "$MCP_PID" 2>/dev/null || true
    wait "$MCP_PID" 2>/dev/null || true
    MCP_PID=
  fi
  if [[ -n ${REPLAY_PID:-} ]]; then
    kill "$REPLAY_PID" 2>/dev/null || true
    wait "$REPLAY_PID" 2>/dev/null || true
    REPLAY_PID=
  fi
  stop_server
}
client_env() {
  env HOME="$CASE/home" XDG_CONFIG_HOME="$CASE/home/.config" \
    FVAPI_URL="$URL" FVAPI_KEY_FILE="$KEY_FILE" \
    FVAPI_PROFILE="${PROFILE_FILE:-}" \
    PATH="/opt/lean/bin:$PATH" "$@"
}
cli() {
  CLI_RC=0
  client_env timeout "$CALL_TIMEOUT" "$FVAPI_BIN" --json "$@" >"$CASE/cli.json" 2>"$CASE/cli.err" || CLI_RC=$?
}
expect_cli() {
  local expected=$1; shift
  cli "$@"
  assert_eq "$CLI_RC" "$expected" "CLI: $*"
  assert_json "$CASE/cli.json" 'type == "object"'
}
http() {
  local method=$1 path=$2 data=${3:-} auth=${4:-valid} type=${5:-application/json}
  local -a args=(--noproxy '*' --silent --show-error --max-time "$CALL_TIMEOUT" --http1.1
    -X "$method" -D "$CASE/headers" -o "$CASE/http.json" -w '%{http_code}')
  case $auth in valid) args+=(-H "Authorization: Bearer $KEY");;
    bad) args+=(-H 'Authorization: Bearer fvapi_invalid_invalid');; none) :;;
    *) fail "invalid auth selector $auth"; return 1;; esac
  if [[ -n $data ]]; then args+=(-H "Content-Type: $type" --data-binary "@$data"); fi
  HTTP_STATUS=$(curl "${args[@]}" "$URL$path") || { fail "HTTP transport failed: $method $path"; return 1; }
}
expect_http() {
  local expected=$1; shift
  http "$@"
  assert_eq "$HTTP_STATUS" "$expected" "HTTP: $*"
  assert_json "$CASE/http.json" 'type == "object"'
  if (( HTTP_STATUS >= 400 )); then
    assert_json "$CASE/http.json" '(.error|type=="string") and (.detail|type=="string")'
  fi
}
expect_error() {
  local status=$1 error=$2; shift 2
  expect_http "$status" "$@"
  assert_json "$CASE/http.json" ".error == $(json_string "$error") and (.detail | type == \"string\")"
}
body() { printf '%s' "$1" >"$CASE/body.json"; }
lookup_spec() {
  jq -n --arg spec "$1" '{spec_id:$spec}' >"$CASE/query.json"
  expect_http 200 POST /v1/lookup "$CASE/query.json"
  cp -- "$CASE/http.json" "$CASE/lookup.json"
}
new_request() {
  jq -n --arg statement "${1:-theorem wanted : True := by trivial}" \
    --arg key "${2:-request-$RANDOM-$RANDOM}" '{statement:$statement,idempotency_key:$key}' >"$CASE/request.json"
  expect_http 202 POST /v1/requests "$CASE/request.json"
  # shellcheck disable=SC2034 # Cross-file test output.
  ROW_ID=$(jq -er '.row.id' "$CASE/http.json")
}
row_action() {
  local id=$1 action=$2 payload=${3:-\{\}}
  body "$payload"; http POST "/v1/rows/$id/$action" "$CASE/body.json"
}

# A5: admission consumes a deterministic source-package tar with manifest.json,
# lakefile.toml, lean-toolchain, Synthetic.lean and Challenge.lean. The server
# constructs its delivery export itself; no pre-baked successful kernel evidence.
# A6: typed targets + checker declaration/coverage fields below are package schema.
make_package() {
  local id=$1 revision=${2:-1} target_names=${3:-base} checker=${4:-none} coverage=${5:-full} variant=${6:-normal} subject=${7:-shared}
  local dir="$CASE/pkg-$id-$revision" targets='[]' name artifact digest
  local -a names
  mkdir -p -- "$dir"
  cp -- "$ACCEPTANCE_DIR/Synthetic.lean" "$dir/Synthetic.lean"
  case $variant in
    normal) :;;
    different) printf 'import Std\nnamespace Synthetic\ntheorem wanted : (3 : Nat) + 3 = 6 := rfl\nend Synthetic\n' >"$dir/Synthetic.lean";;
    wrong) printf 'import Std\nnamespace Synthetic\ntheorem wanted : True := by trivial\nend Synthetic\n' >"$dir/Synthetic.lean";;
    axiom) printf 'import Std\nnamespace Synthetic\naxiom syntheticAxiom : False\ntheorem wanted : False := syntheticAxiom\nend Synthetic\n' >"$dir/Synthetic.lean";;
    sorry) printf 'import Std\nnamespace Synthetic\ntheorem wanted : False := by sorry\nend Synthetic\n' >"$dir/Synthetic.lean";;
    *) fail "bad fixture variant $variant"; return 1;;
  esac
  cp -- "$dir/Synthetic.lean" "$dir/Challenge.lean"
  printf 'leanprover/lean4:v4.35.0\n' >"$dir/lean-toolchain"
  printf 'name = "synthetic"\nversion = "0.0.0"\n[[lean_lib]]\nname = "Synthetic"\n' >"$dir/lakefile.toml"
  "$LEAN_BIN" --version >"$CASE/lean-version"
  /usr/bin/grep -q '4\.35\.0' "$CASE/lean-version" || fail 'fixture toolchain is not Lean 4.35.0'
  (cd -- "$dir" && "$LEAN_BIN" -o Synthetic.olean Synthetic.lean) >"$CASE/lean.log" 2>&1
  cli digest "$dir/Challenge.lean" Synthetic.wanted
  assert_eq "$CLI_RC" 0 'synthetic statement digest'
  digest=$(jq -er '.statement_digest' "$CASE/cli.json")
  printf 'synthetic artifact %s\000\377\n' "$subject" >"$dir/artifact.bin"
  artifact=$(sha256 "$dir/artifact.bin")
  IFS=',' read -r -a names <<<"$target_names"
  for name in "${names[@]}"; do
    targets=$(jq -cn --argjson before "$targets" --arg spec "$name" --arg digest "$digest" --arg sha "$artifact" \
      '$before + [{spec_id:$spec,statement_digest:$digest,artifact_sha256:$sha,module:"Synthetic",declaration:"Synthetic.wanted"}]')
  done
  jq -n --arg id "$id" --argjson revision "$revision" --argjson targets "$targets" \
    --arg artifact "$artifact" --arg checker "$checker" --arg coverage "$coverage" --arg terms "$TERMS" \
    '{schema:"fvapi.package.v1",entry:{id:$id,revision:$revision,title:("Synthetic " + $id),kind:"theorem",
      claim:{module:"Synthetic",declaration:"Synthetic.wanted"},subject:{artifact_sha256:$artifact},targets:$targets,
      toolchain:"leanprover/lean4:v4.35.0",licence_spdx:"Apache-2.0",terms:$terms,
      checker:(if $checker == "none" then null else {spec_id:$checker,revision:$revision,
        declaration:"Synthetic.allA",coverage:$coverage} end)},
      challenge:{path:"Challenge.lean",declaration:"Synthetic.wanted"}}' >"$dir/manifest.json"
  PACKAGE="$CASE/$id-$revision.tar"
  tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner -cf "$PACKAGE" -C "$dir" \
    manifest.json lean-toolchain lakefile.toml Synthetic.lean Synthetic.olean Challenge.lean artifact.bin
  PACKAGE_DIR=$dir
  # shellcheck disable=SC2034 # Cross-file fixture output.
  FIXTURE_SHA=$artifact
  # shellcheck disable=SC2034 # Cross-file fixture output.
  FIXTURE_DIGEST=$digest
  jq -n --arg path "$PACKAGE" --arg sha "$(sha256 "$PACKAGE")" '{package:{sha256:$sha,path:$path}}' >"$CASE/admit.json"
}
admit_for_row() {
  jq --arg row "$1" '.row=$row' "$CASE/admit.json" >"$CASE/admit.next"
  mv -- "$CASE/admit.next" "$CASE/admit.json"
}
admit_package() {
  expect_http 200 POST /v1/admin/admit "$CASE/admit.json"
  assert_json "$CASE/http.json" '.entry != null and .revision != null and (.admission | type == "object")'
  cp -- "$CASE/http.json" "$CASE/admission.json"
}
seed_entry() { make_package "$@"; admit_package; }
fetch_entry() {
  expect_cli 0 fetch "$1" -o "$CASE/fetched"
  assert_file "$CASE/fetched/manifest.json"
}
fixture_and_fetch() { boot; seed_entry verified; fetch_entry verified; CHALLENGE="$PACKAGE_DIR/Challenge.lean"; }

# A7: delivery manifest = entry, files:[{path,sha256}], export_targets:[{module,
# declaration}], axioms, verification_profile, required_features. All edits below
# are adversarial caller data, never implementation/store internals.
edit_bundle_manifest() {
  jq "$1" "$CASE/fetched/manifest.json" >"$CASE/manifest.next"
  mv -- "$CASE/manifest.next" "$CASE/fetched/manifest.json"
}
verify_bundle() { expect_cli "$1" verify "$CASE/fetched" --challenge "${2:-$CHALLENGE}" "${@:3}"; }
verify_failed() { verify_bundle 1 "${1:-$CHALLENGE}"; assert_json "$CASE/cli.json" '.verdict == "fail" and (.causes | length > 0)'; }
# A16: optional local re-check image selected by --container; receipt names it.
# A17 (MAIN ruling): CH12 replays 24 declared answer-status combinations without
# --verify; opaque synthetic certificate bytes grade classification, not replay.
verify_in_container() {
  verify_bundle 0 "$CHALLENGE" --container
  assert_json "$CASE/cli.json" '.receipt.runtime.kind=="container" and .receipt.runtime.image!=null'
}

# A8: caller-held --profile FILE / FVAPI_PROFILE. Kernel policy stays fixed in
# the client. Synthetic executables isolate aggregation from real replay (VE01).
# Assumed runner protocol: JSON status + exit 0 accept, 1 reject, 78 decline.
refresh_profile_identity() {
  printf '%s' "$(jq -cS 'del(.id)' "$PROFILE_FILE")" >"$CASE/profile.identity"
  jq --arg id "sha256:$(sha256 "$CASE/profile.identity")" '.id=$id' "$PROFILE_FILE" >"$CASE/profile.next"
  mv -- "$CASE/profile.next" "$PROFILE_FILE"
}
write_profile_kernel() {
  local kernel=$1 mode=$2 file="$CASE/kernel-$1-$2" identity
  case $mode in
    missing) file="$CASE/does-not-exist"; identity=$(printf '%064d' 0);;
    accept) printf '#!/usr/bin/env bash\n# synthetic %s\nprintf '\''{"status":"accept"}\\n'\''\n' "$kernel" >"$file";;
    reject) printf '#!/usr/bin/env bash\nprintf '\''{"status":"reject"}\\n'\''\nexit 1\n' >"$file";;
    crash) printf '#!/usr/bin/env bash\nkill -SEGV "$$"\n' >"$file";;
    timeout) printf '#!/usr/bin/env bash\nwhile :; do read -r -t 1 _ || :; done\n' >"$file";;
    unsupported) printf '#!/usr/bin/env bash\nprintf '\''{"status":"unsupported","feature":"synthetic-feature"}\\n'\''\nexit 78\n' >"$file";;
    unnamed) printf '#!/usr/bin/env bash\nprintf '\''{"status":"unsupported"}\\n'\''\nexit 78\n' >"$file";;
    *) fail "bad kernel fault $mode"; return 1;;
  esac
  if [[ $mode != missing ]]; then chmod +x "$file"; identity=$(sha256 "$file"); fi
  jq --arg kernel "$kernel" --arg executable "$file" --arg sha "$identity" \
    '.kernels |= map(if .name==$kernel then .executable=$executable | .sha256=$sha else . end)' \
    "$PROFILE_FILE" >"$CASE/profile.next"
  mv -- "$CASE/profile.next" "$PROFILE_FILE"
  refresh_profile_identity
}
profile_fixture() {
  PROFILE_FILE="$CASE/caller-profile.json"
  jq -n '{version:1,export_format:"fvapi.export.v1",
    comparator_targets:[{module:"Synthetic",declaration:"Synthetic.wanted"}],canaries:[],
    kernels:[{name:"lean",implementation:"lean-default"},{name:"con-leche",implementation:"con-leche"},
      {name:"con-ron",implementation:"con-ron"}] | map(. + {timeout_ms:100})}' >"$PROFILE_FILE"
  write_profile_kernel lean accept; write_profile_kernel con-leche accept; write_profile_kernel con-ron accept
}
kernel_fault() {
  [[ -n ${PROFILE_FILE:-} ]] || profile_fixture
  write_profile_kernel "$1" "$2"
}
assert_verify_cause() {
  assert_json "$CASE/cli.json" ".verdict == \"fail\" and any(.causes[]; (if type == \"object\" then .code else . end) == $(json_string "$1"))"
}

# A9: MCP = newline-delimited JSON-RPC, standard lifecycle, structuredContent.
mcp_read_until() {
  local wanted=$1 line
  while IFS= read -r -t "$CALL_TIMEOUT" line <&"$MCP_READ_FD"; do
    printf '%s\n' "$line" >>"$CASE/mcp.out"
    printf '%s\n' "$line" | jq -e 'type=="object" and .jsonrpc=="2.0"' >/dev/null || { fail 'non-JSON-RPC stdout'; return 1; }
    if printf '%s\n' "$line" | jq -e --argjson id "$wanted" '.id==$id' >/dev/null; then return 0; fi
  done
  fail "MCP response $wanted missing or timed out"
}
mcp_rpc() {
  local method=$1 params=$2 original_read original_write rc=0
  : >"$CASE/mcp.out"
  coproc ACCEPTANCE_MCP {
    exec env HOME="$CASE/home" XDG_CONFIG_HOME="$CASE/home/.config" FVAPI_URL="$URL" FVAPI_KEY_FILE="$KEY_FILE" \
      FVAPI_PROFILE="${PROFILE_FILE:-}" PATH="/opt/lean/bin:$PATH" \
      timeout "$CALL_TIMEOUT" "$FVAPI_BIN" mcp 2>"$CASE/mcp.err"
  }
  MCP_PID=$ACCEPTANCE_MCP_PID
  original_read=${ACCEPTANCE_MCP[0]}; original_write=${ACCEPTANCE_MCP[1]}
  exec {MCP_READ_FD}<&"$original_read" {MCP_WRITE_FD}>&"$original_write"
  exec {original_read}<&- {original_write}>&-
  jq -cn '{jsonrpc:"2.0",id:1,method:"initialize",params:{protocolVersion:"2025-03-26",capabilities:{},clientInfo:{name:"fvapi-acceptance",version:"1"}}}' >&"$MCP_WRITE_FD"
  mcp_read_until 1
  jq -cn '{jsonrpc:"2.0",method:"notifications/initialized"}' >&"$MCP_WRITE_FD"
  jq -cn --arg method "$method" --argjson params "$params" \
    '{jsonrpc:"2.0",id:2,method:$method,params:$params}' >&"$MCP_WRITE_FD"
  mcp_read_until 2
  exec {MCP_WRITE_FD}>&- {MCP_READ_FD}<&-
  wait "$MCP_PID" || rc=$?
  MCP_PID=
  assert_eq "$rc" 0 'MCP process'
  jq -se 'map(select(.id==1)) | length==1 and .[0].error==null and .[0].result.protocolVersion!=null' "$CASE/mcp.out" >/dev/null
  jq -se 'map(select(.id==2)) | length==1 and .[0].error==null and (.[0].result|type=="object")' "$CASE/mcp.out" >/dev/null
}
mcp_call() {
  local tool=$1 rpc_args=$2 params
  params=$(jq -cn --arg tool "$tool" --argjson rpc_args "$rpc_args" '{name:$tool,arguments:$rpc_args}')
  mcp_rpc tools/call "$params"
  jq -se 'map(select(.id==2))[0].result.structuredContent | select(type=="object")' "$CASE/mcp.out" >"$CASE/mcp.json"
}
mcp_arguments() {
  local tool=$1; shift
  case $tool in
    lookup) jq -cn --arg spec "$1" '{spec_id:$spec}';;
    digest) jq -cn --rawfile source "$1" '{source:$source,theorem:"Synthetic.wanted"}';;
    request) jq -cn --rawfile source "$1" '{statement:$source}';;
    fetch_and_verify) jq -cn --arg id "$1" --arg challenge "$2" --arg output "$CASE/mcp-fetched" \
      '{id:$id,challenge:$challenge,output_dir:$output}';;
    check) jq -cn --arg id "$1" --arg input "$(base64 -w 0 "$2")" --arg spec "$3" --argjson revision "$4" \
      '{id:$id,input_base64:$input,spec_id:$spec,revision:$revision}';;
    *) fail "unsupported test MCP tool $tool"; return 1;;
  esac
}

# A10: sync writes a JSON envelope {last_seq,rows[]} to --output; receipts are
# JSON objects with principal/credential/scope/policy + build/profile/comparator.
# A12: schema validation follows full JSON-profile validation; root depth=1;
# limits are 1..1000, invalid cursors/limits => 400 malformed.
# A13: digest --json => {statement_digest}; the wire value includes its version.
# A14: rows use being_proved/declined/added, revision, keys as an object; resolve
# only fills an absent challenge. An expired claim can be reclaimed directly.
rows_sync() { expect_cli 0 rows sync --output "$CASE/mirror.json"; }
assert_receipt() {
  assert_json "$1" '.build != null and .verification_profile != null and .comparator != null'
}

# A15: FVA_BIN = gate-supplied pinned clean fva capsule wrapper; trust executes
# inside its local container, not as an unsandboxed build on the caller's host.
run_fva_trust() {
  local fva=${FVA_BIN:-/opt/fvapi/bin/fva-in-container}
  [[ $fva == /* && -x $fva ]] || { fail "pinned fva executable missing: $fva"; return 1; }
  client_env timeout "$CALL_TIMEOUT" "$fva" trust "$1" >"$CASE/fva.out" 2>"$CASE/fva.err"
}

# Independent reference: peel maximal target-set layers, then newest/id.
rank_reference() {
  jq 'def dominates($a;$b): (($b.targets - $a.targets | length) == 0) and (($a.targets - $b.targets | length) > 0);
    def peel($left;$ordered): if ($left|length)==0 then $ordered else
      [$left[] as $a | select(any($left[]; dominates(.;$a)) | not) | $a] | sort_by([(-.revision),.id]) as $layer |
      peel([$left[] | select(.id as $id | any($layer[]; .id == $id) | not)]; $ordered + $layer) end;
    peel(.;[]) | map({id,revision})' "$1"
}
collect_matches() {
  local cursor count page=0
  count=$(jq -er '.other_matches.count' "$CASE/lookup.json")
  jq '[{id:(if (.entry|type)=="object" then .entry.id else .entry end),revision}] + .other_matches.items' \
    "$CASE/lookup.json" >"$CASE/matches.json"
  cursor=$(jq -r '.other_matches.next_cursor // empty' "$CASE/lookup.json")
  while [[ -n $cursor ]]; do
    (( page += 1 )); (( page <= count + 1 )) || { fail 'lookup cursor does not terminate'; return 1; }
    expect_http 200 GET "/v1/lookup/matches?cursor=$(jq -rn --arg c "$cursor" '$c|@uri')"
    jq -s '.[0] + .[1].items' "$CASE/matches.json" "$CASE/http.json" >"$CASE/matches.next"
    mv -- "$CASE/matches.next" "$CASE/matches.json"
    cursor=$(jq -r '.next_cursor // empty' "$CASE/http.json")
  done
  assert_json "$CASE/matches.json" "length == $((count + 1)) and (unique_by([.id,.revision])|length) == length"
}

# A11 (MAIN ruling): python3 -I + stdlib accepts loopback connections for the
# malicious-server tests. This peer reads saved responses, never fvapi internals.
replay_response() {
  local payload=$1 bundle=${2:-} certificate=${3:-} certificate_path=${4:-} deadline
  command -v python3 >/dev/null || { fail 'adversarial HTTP peer needs python3'; return 1; }
  if [[ -n ${REPLAY_PID:-} ]]; then kill "$REPLAY_PID"; wait "$REPLAY_PID" 2>/dev/null || true; fi
  rm -f -- "$CASE/replay-ready.json"
  mkdir -p -- "$CASE/replay"
  cp -- "$payload" "$CASE/replay/answer.json"
  if [[ -f $CASE/health.json ]]; then cp -- "$CASE/health.json" "$CASE/replay/health.json"; fi
  [[ -z $bundle ]] || cp -- "$bundle" "$CASE/replay/bundle.bin"
  rm -f -- "$CASE/replay/certificate.bin" "$CASE/replay/certificate.path"
  if [[ -n $certificate ]]; then
    cp -- "$certificate" "$CASE/replay/certificate.bin"
    printf '%s' "$certificate_path" >"$CASE/replay/certificate.path"
  fi
  cat >"$CASE/http-peer.py" <<'PEER'
import http.server
import json
import pathlib
import sys

root = pathlib.Path(sys.argv[1])
ready = pathlib.Path(sys.argv[2])

class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *_args):
        pass

    def reply(self):
        with (root / "requests").open("a", encoding="utf-8") as log:
            log.write(self.command + " " + self.path + "\n")
        if self.headers.get("Transfer-Encoding", "").lower() == "chunked":
            while True:
                size = int(self.rfile.readline().split(b";", 1)[0], 16)
                if size == 0:
                    while self.rfile.readline() not in (b"\r\n", b"\n", b""):
                        pass
                    break
                self.rfile.read(size)
                self.rfile.read(2)
        else:
            length = int(self.headers.get("Content-Length", "0"))
            self.rfile.read(length)
        is_bundle = self.path.startswith("/v1/bundles/")
        cert_path = root / "certificate.path"
        is_cert = cert_path.exists() and self.path == cert_path.read_text(encoding="utf-8")
        file = root / ("certificate.bin" if is_cert else "bundle.bin" if is_bundle else "answer.json")
        if self.path == "/v1/health" and (root / "health.json").exists():
            file = root / "health.json"
        data = file.read_bytes() if file.exists() else b'{}'
        self.send_response(200 if file.exists() else 404)
        self.send_header("Content-Type", "application/octet-stream" if is_bundle or is_cert else "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(data)

    do_GET = reply
    do_POST = reply

server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
ready.write_text(json.dumps({"url": "http://127.0.0.1:" + str(server.server_port)}), encoding="utf-8")
server.serve_forever()
PEER
  python3 -I "$CASE/http-peer.py" "$CASE/replay" "$CASE/replay-ready.json" >"$CASE/replay.log" 2>&1 &
  REPLAY_PID=$!
  deadline=$((SECONDS + 3))
  until [[ -s $CASE/replay-ready.json ]] && URL=$(jq -er '.url' "$CASE/replay-ready.json") &&
    curl --noproxy '*' -fsS --max-time 1 "$URL/v1/health" >/dev/null 2>&1; do
    kill -0 "$REPLAY_PID" 2>/dev/null || { fail 'adversarial peer exited'; return 1; }
    (( SECONDS < deadline )) || { fail 'adversarial peer readiness timed out'; return 1; }; sleep 0.02
  done
}
