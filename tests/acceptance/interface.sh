#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

if_health() {
  boot
  expect_http 200 GET /v1/health '' none
  assert_json "$CASE/http.json" '.status != null and .version != null and .toolchain != null and .profile != null and .catalog_revision != null'
  assert_json "$CASE/http.json" '(.toolchain | tostring | contains("4.35.0"))'
}
if_errors() {
  boot
  expect_error 404 unknown_entry GET /v1/entries/absent
  expect_error 404 unknown_bundle GET "/v1/bundles/$(printf '%064d' 0)"
  expect_error 404 unknown_row GET /v1/rows/absent
}
if_malformed() {
  local input
  boot
  for input in '' '{' '[]' 'null' 'true' '1' '{"statement":}' '{"statement":"x",}' '{"statement":"x"}false'; do
    body "$input"; expect_error 400 malformed POST /v1/requests "$CASE/body.json"
  done
}
if_duplicate() {
  local input escaped
  escaped=$(printf '%b%s' '\134' 'u0069')
  boot
  for input in '{"spec_id":"a","spec_id":"b"}' '{"spec_id":"a","spec_id":"a"}' \
    "{\"spec_id\":\"a\",\"spec_${escaped}d\":\"b\"}" '{"probe":{"x":1,"x":2}}'; do
    body "$input"; expect_error 400 duplicate_key POST /v1/lookup "$CASE/body.json"
  done
}
if_query_fields() {
  local input
  boot
  body '{}'; expect_error 400 empty_query POST /v1/lookup "$CASE/body.json"
  for input in '{"statement":"legacy text"}' '{"spec_id":"x","probe":true}'; do
    body "$input"; expect_error 400 unknown_key POST /v1/lookup "$CASE/body.json"
  done
  for input in '{"spec_id":null}' '{"spec_id":1}' '{"artifact_sha256":[]}' '{"statement_digest":{}}'; do
    body "$input"; expect_error 400 malformed POST /v1/lookup "$CASE/body.json"
  done
}
if_utf8() {
  local invalid
  boot
  for invalid in '\300\257' '\355\240\200' '\364\220\200\200' '\200' '\000'; do
    { printf '{"statement":"'; printf '%b' "$invalid"; printf '"}'; } >"$CASE/body.json"
    expect_error 400 malformed POST /v1/requests "$CASE/body.json"
  done
  body '{"statement":"theorem unicode : α = α := rfl","note":"valid UTF-8: λ"}'
  expect_http 202 POST /v1/requests "$CASE/body.json"
}
if_integers() {
  local n sign i
  boot
  # Legal numeric lexemes reach schema validation; illegal ones fail the profile.
  for n in 0 1 -1 9007199254740991 -9007199254740991; do
    body "{\"probe\":$n}"; expect_error 400 unknown_key POST /v1/lookup "$CASE/body.json"
  done
  for n in 9007199254740992 -9007199254740992 1.0 1e0 0.1 NaN Infinity 01 +1; do
    body "{\"probe\":$n}"; expect_error 400 malformed POST /v1/lookup "$CASE/body.json"
  done
  for sign in '' '-'; do
    for i in {0..31}; do
      body "{\"probe\":$sign$((9007199254740992 + i))}"
      expect_error 400 malformed POST /v1/lookup "$CASE/body.json"
    done
  done
}
if_depth() {
  local depth
  boot
  for depth in 0 1 30 31; do
    jq -cn --argjson depth "$depth" '{probe:(reduce range($depth) as $i (0; [.]))}' >"$CASE/body.json"
    expect_error 400 unknown_key POST /v1/lookup "$CASE/body.json"
  done
  for depth in 32 33 64; do
    jq -cn --argjson depth "$depth" '{probe:(reduce range($depth) as $i (0; [.]))}' >"$CASE/body.json"
    expect_error 413 too_large POST /v1/lookup "$CASE/body.json"
  done
}
if_strings() {
  local n
  boot
  for n in 0 1 65535 65536; do
    jq -cn --argjson n "$n" '{statement:"theorem wanted : True := by trivial",note:("a" * $n)}' >"$CASE/body.json"
    expect_http 202 POST /v1/requests "$CASE/body.json"
  done
  for n in 65537 65538 131072; do
    jq -cn --argjson n "$n" '{statement:"theorem wanted : True := by trivial",note:("a" * $n)}' >"$CASE/body.json"
    expect_error 413 too_large POST /v1/requests "$CASE/body.json"
  done
  jq -cn '{statement:"theorem wanted : True := by trivial",note:("λ" * 32768)}' >"$CASE/body.json"
  expect_http 202 POST /v1/requests "$CASE/body.json"
  jq -cn '{statement:"theorem wanted : True := by trivial",note:("λ" * 32769)}' >"$CASE/body.json"
  expect_error 413 too_large POST /v1/requests "$CASE/body.json"
}
if_list_limits() {
  local limit
  boot
  for limit in 1 100 1000; do
    expect_http 200 GET "/v1/rows?limit=$limit"
    assert_json "$CASE/http.json" ".rows | length <= $limit"
  done
  for limit in 0 -1 1001 x 1.5; do expect_error 400 malformed GET "/v1/rows?limit=$limit"; done
  expect_error 400 malformed GET /v1/rows?cursor=invalid-cursor
}
if_default_page() {
  local i
  boot
  for i in {1..101}; do new_request "theorem wanted_$i : True := by trivial" "default-$i"; done
  expect_http 200 GET /v1/rows
  assert_json "$CASE/http.json" '(.rows|length) <= 100 and (.rows|length) > 0 and (.next_cursor|type == "string")'
}
if_keepalive() {
  local code
  boot
  code=$(curl --noproxy '*' -sS --max-time 5 --http1.1 -H "Authorization: Bearer $KEY" \
    -o "$CASE/first.json" "$URL/v1/catalog" --next --noproxy '*' -sS --max-time 5 --http1.1 \
    -H "Authorization: Bearer $KEY" -o "$CASE/second.json" -w '%{http_code} %{num_connects}' "$URL/v1/catalog")
  assert_eq "$code" '200 0' 'HTTP/1.1 connection reused'
  assert_json "$CASE/first.json" '.entries | type == "array"'
  assert_json "$CASE/second.json" '.entries | type == "array"'
}

if_byte_page() {
  local i padding
  PAGE_MAX_BYTES=4096; boot
  padding=$(jq -rn '"/-" + ("x"*1500) + "-/"')
  for i in {1..5}; do
    new_request "$padding"$'\n'"theorem bounded_$i : True := by trivial" "byte-page-$i"
  done
  expect_http 200 GET '/v1/rows?limit=1000'
  (( $(wc -c <"$CASE/http.json") <= PAGE_MAX_BYTES )) || fail 'page exceeds configured byte bound'
  assert_json "$CASE/http.json" '(.rows|length)>0 and (.rows|length)<5 and (.next_cursor|type=="string")'
}

if_request_types() {
  local input
  boot
  for input in '{}' '{"statement":null}' '{"statement":false}' '{"statement":[]}' \
    '{"statement":"theorem x : True := by trivial","note":1}' \
    '{"statement":"theorem x : True := by trivial","artifact_sha256":false}' \
    '{"statement":"theorem x : True := by trivial","idempotency_key":{}}'; do
    body "$input"; expect_error 400 malformed POST /v1/requests "$CASE/body.json"
  done
}

register IF01 if_health 'public health + pinned toolchain identity'
register IF02 if_errors 'absent entry, bundle and row: named 404 errors'
register IF03 if_malformed 'malformed JSON syntax and non-object roots'
register IF04 if_duplicate 'duplicate keys, escaped aliases and nested duplicates'
register IF05 if_query_fields 'empty query, legacy/extra keys and wrong wire types'
register IF06 if_utf8 'UTF-8 rejection property + valid Unicode'
register IF07 if_integers 'integer-only profile, ±2^53 boundary + generated overflows'
register IF08 if_depth 'depth cap: root-inclusive 32 accepted, 33 rejected'
register IF09 if_strings 'UTF-8 byte string cap: 64 KiB inclusive'
register IF10 if_list_limits 'list limit boundaries + malformed cursors'
register IF11 if_default_page 'default page max 100 with continuation'
register IF12 if_keepalive 'HTTP/1.1 keep-alive reuse'
register IF13 if_byte_page 'page byte bound dominates an otherwise legal item limit'
register IF14 if_request_types 'request requires string statement and typed optional fields'
