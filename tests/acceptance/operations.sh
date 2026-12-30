#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

op_auth_routes() {
  local route method
  boot
  body '{}'
  while read -r method route; do
    expect_error 401 unauthorized "$method" "$route" "$CASE/body.json" none
    expect_error 401 unauthorized "$method" "$route" "$CASE/body.json" bad
  done <<'ROUTES'
GET /v1/catalog
GET /v1/entries/absent
POST /v1/lookup
GET /v1/lookup/matches?cursor=invalid
GET /v1/bundles/absent
POST /v1/check/absent?spec=absent&revision=1
POST /v1/requests
GET /v1/rows
GET /v1/rows/changes?since=0
GET /v1/rows/absent
POST /v1/rows/absent/claim
POST /v1/rows/absent/release
POST /v1/rows/absent/decline
POST /v1/rows/absent/resolve
GET /v1/answers
POST /v1/admin/admit
ROUTES
  expect_http 200 GET /v1/catalog
}
op_auth_body() {
  local fd status port auth
  boot
  port=${URL##*:}
  for auth in '' 'Authorization: Bearer fvapi_invalid_invalid'; do
    exec {fd}<>"/dev/tcp/127.0.0.1/$port"
    {
      printf 'POST /v1/requests HTTP/1.1\r\nHost: 127.0.0.1\r\n'
      [[ -z $auth ]] || printf '%s\r\n' "$auth"
      printf 'Content-Length: 999999999\r\nExpect: 100-continue\r\n\r\n'
    } >&"$fd"
    IFS= read -r -t 2 status <&"$fd" || { exec {fd}>&-; fail 'auth waited for an unsent body'; return 1; }
    if [[ $status == 'HTTP/1.1 100 '* ]]; then
      while IFS= read -r -t 2 status <&"$fd" && [[ $status != $'\r' ]]; do :; done
      IFS= read -r -t 2 status <&"$fd" || { exec {fd}>&-; fail 'auth waited for body after interim 100'; return 1; }
    fi
    exec {fd}>&-
    [[ $status == 'HTTP/1.1 401 '* ]] || fail "auth-before-body returned $status"
  done
}
op_auth_precedence() {
  boot
  body '{"statement":"a","statement":"b"}'
  expect_error 401 unauthorized POST /v1/requests "$CASE/body.json" none
  jq -cn '{statement:("x" * 65537)}' >"$CASE/body.json"
  expect_error 401 unauthorized POST /v1/requests "$CASE/body.json" bad
}
op_replace() {
  local old caller
  boot; old=$KEY
  expect_cli 0 me; caller=$(jq -er '.caller_id' "$CASE/cli.json")
  key_replace "$CASE/replacement.key" >"$CASE/replace.json" 2>"$CASE/replace.err"
  assert_file "$CASE/replacement.key"
  KEY=$(<"$CASE/replacement.key"); cp -- "$CASE/replacement.key" "$KEY_FILE"
  [[ $KEY != "$old" ]] || fail 'replacement reused the secret'
  expect_http 200 GET /v1/catalog
  KEY=$old; expect_error 401 unauthorized GET /v1/catalog
  KEY=$(<"$KEY_FILE")
  expect_cli 0 me; assert_json "$CASE/cli.json" ".caller_id == $(json_string "$caller")"
}
op_key_restart() {
  boot
  expect_http 200 GET /v1/catalog
  stop_server; start_server
  expect_http 200 GET /v1/catalog
}
op_events() {
  local deadline marker='sensitive-synthetic-acceptance-contents'
  boot
  jq -n --arg statement "$marker" --arg note "$marker" '{statement:$statement,note:$note}' >"$CASE/request.json"
  expect_http 202 POST /v1/requests "$CASE/request.json"
  deadline=$((SECONDS + 3))
  until [[ -s $CASE/events.jsonl ]] && jq -se 'length > 0' "$CASE/events.jsonl" >/dev/null 2>&1; do
    (( SECONDS < deadline )) || { fail 'no structured event positive control'; return 1; }; sleep 0.02
  done
  jq -se 'length > 0 and all(.[]; type == "object")' "$CASE/events.jsonl" >/dev/null
  if /usr/bin/grep -Fq -- "$marker" "$CASE/events.jsonl" || /usr/bin/grep -Fq -- "$KEY" "$CASE/events.jsonl"; then
    fail 'structured events contain request content or bearer secret'
  fi
}

register OP01 op_auth_routes 'all protected routes reject missing/wrong bearer keys'
register OP02 op_auth_body '401 arrives while request body remains unsent'
register OP03 op_auth_precedence 'auth precedes malformed and oversized JSON'
register OP04 op_replace 'one active key: replace revokes old key, preserves caller'
register OP05 op_key_restart 'founder key persists across service restart'
register OP06 op_events 'nonempty structured events exclude content + credentials'
