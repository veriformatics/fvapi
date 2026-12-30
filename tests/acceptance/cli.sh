#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

cl_read_surfaces() {
  boot; seed_entry cli 1 cli.spec
  expect_cli 0 catalog
  assert_json "$CASE/cli.json" 'any(.entries[]; .id=="cli" and .has_checker==false)'
  expect_cli 0 show cli
  assert_json "$CASE/cli.json" '.id=="cli" and .revision==1'
  expect_cli 0 me; assert_json "$CASE/cli.json" '.caller_id!=null'
}
cl_miss() {
  boot
  expect_cli 3 lookup --spec cli.absent
  assert_json "$CASE/cli.json" '(.outcome=="miss" or .error=="miss") and .row.id!=null'
}
cl_usage() {
  boot
  expect_cli 2 lookup
  expect_cli 2 show
  expect_cli 2 check
  expect_cli 2 fetch
  expect_cli 2 verify
  expect_cli 2 request
  expect_cli 2 synthetic-invalid-command
}
cl_transport() {
  boot; stop_server
  expect_cli 5 catalog
  assert_json "$CASE/cli.json" '.error!=null'
}
cl_server_error() {
  boot; printf 'fvapi_invalid_invalid\n' >"$KEY_FILE"
  expect_cli 5 catalog
  assert_json "$CASE/cli.json" '.error=="unauthorized"'
}
cl_unknown_feature() {
  boot; seed_entry future 1 future.spec; lookup_spec future.spec
  jq '.required_features=["synthetic-future-feature"]' "$CASE/lookup.json" >"$CASE/future.json"
  stop_server; replay_response "$CASE/future.json"
  expect_cli 6 lookup --spec future.spec
  assert_json "$CASE/cli.json" '.error=="unsupported" or .outcome=="unsupported"'
  if /usr/bin/grep -q '^GET /v1/bundles/' "$CASE/replay/requests"; then fail 'unknown required feature used before rejection'; fi
}
cl_additive_response() {
  boot; seed_entry additive 1 additive.spec; lookup_spec additive.spec
  jq '.synthetic_optional_field={nested:[1,2,3]}' "$CASE/lookup.json" >"$CASE/additive.json"
  http GET "$(jq -er '.bundle.path' "$CASE/lookup.json")"; assert_eq "$HTTP_STATUS" 200
  cp -- "$CASE/http.json" "$CASE/bundle.tar"
  stop_server; replay_response "$CASE/additive.json" "$CASE/bundle.tar"
  expect_cli 0 lookup --spec additive.spec
  assert_json "$CASE/cli.json" '.outcome=="hit"'
}
cl_request_rows() {
  local id
  boot
  printf 'theorem from_cli : True := by trivial\n' >"$CASE/request.lean"
  expect_cli 0 request "$CASE/request.lean" --sha256 "$(printf '%064d' 0)" --note synthetic
  id=$(jq -er '.row.id' "$CASE/cli.json")
  expect_cli 0 rows
  assert_json "$CASE/cli.json" ".rows | any(.[]; .id==$(json_string "$id"))"
  expect_cli 0 rows claim "$id"; assert_json "$CASE/cli.json" '.state=="being_proved"'
  expect_cli 0 rows release "$id"; assert_json "$CASE/cli.json" '.state=="queued"'
  expect_cli 0 rows decline "$id" 'synthetic close'; assert_json "$CASE/cli.json" '.state=="declined"'
}

cl_duplicate_response() {
  local original
  boot; seed_entry response 1 response.spec; lookup_spec response.spec
  original=$(jq -c . "$CASE/lookup.json")
  printf '%s,"outcome":"hit"}\n' "${original%\}}" >"$CASE/duplicate.json"
  http GET "$(jq -er '.bundle.path' "$CASE/lookup.json")"; assert_eq "$HTTP_STATUS" 200
  cp -- "$CASE/http.json" "$CASE/bundle.tar"
  stop_server; replay_response "$CASE/duplicate.json" "$CASE/bundle.tar"
  expect_cli 5 lookup --spec response.spec
  assert_json "$CASE/cli.json" '.error=="malformed" or .error=="duplicate_key"'
}

register CL01 cl_read_surfaces 'CLI catalog/show/me expose founder catalog identity'
register CL02 cl_miss 'CLI miss exits 3 and returns demand row'
register CL03 cl_usage 'missing/invalid CLI arguments exit 2 with object output'
register CL04 cl_transport 'refused loopback connection exits transport error 5'
register CL05 cl_server_error 'unauthorized server response exits 5 with shared error'
register CL06 cl_unknown_feature 'unrecognized required HTTP feature exits 6 before bundle fetch'
register CL07 cl_additive_response 'additional optional response fields remain compatible'
register CL08 cl_request_rows 'CLI proof request + rows list/claim/release/decline'
register CL09 cl_duplicate_response 'client rejects duplicate keys in server JSON before use'
