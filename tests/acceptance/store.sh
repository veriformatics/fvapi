#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

st_revisions() {
  local sha
  boot; seed_entry revisioned 1 common
  expect_http 200 GET '/v1/entries/revisioned?revision=1'; cp -- "$CASE/http.json" "$CASE/old-entry.json"
  lookup_spec common; sha=$(jq -er '.bundle.sha256' "$CASE/lookup.json")
  http GET "/v1/bundles/$sha"; assert_eq "$HTTP_STATUS" 200; cp -- "$CASE/http.json" "$CASE/old.tar"
  seed_entry revisioned 2 common,extra
  expect_http 200 GET '/v1/entries/revisioned?revision=1'
  cmp -- "$CASE/old-entry.json" "$CASE/http.json"
  http GET "/v1/bundles/$sha"; assert_eq "$HTTP_STATUS" 200; cmp -- "$CASE/old.tar" "$CASE/http.json"
  expect_http 200 GET /v1/entries/revisioned
  assert_json "$CASE/http.json" '.revision==2'
}
st_restart() {
  local id
  boot; seed_entry durable 1 durable.spec
  new_request 'theorem durable : True := by trivial' durable; id=$ROW_ID
  expect_http 200 GET "/v1/rows/$id"; cp -- "$CASE/http.json" "$CASE/row.before"
  expect_http 200 GET /v1/entries/durable; cp -- "$CASE/http.json" "$CASE/entry.before"
  stop_server; start_server
  expect_http 200 GET "/v1/rows/$id"; cmp -- "$CASE/row.before" "$CASE/http.json"
  expect_http 200 GET /v1/entries/durable; cmp -- "$CASE/entry.before" "$CASE/http.json"
  lookup_spec durable.spec
}
st_catalog_snapshot() {
  local i cursor revision page=0
  boot
  for i in {1..4}; do seed_entry "catalog-$i" 1 common; done
  expect_http 200 GET '/v1/catalog?limit=1'
  revision=$(jq -ce '.catalog_revision' "$CASE/http.json")
  jq '[.entries[].id]' "$CASE/http.json" >"$CASE/catalog-ids.json"
  cursor=$(jq -er '.next_cursor' "$CASE/http.json")
  seed_entry later 1 common
  while [[ -n $cursor ]]; do
    (( page += 1 )); (( page <= 4 )) || { fail 'catalog cursor did not terminate'; return 1; }
    expect_http 200 GET "/v1/catalog?limit=1&cursor=$(jq -rn --arg c "$cursor" '$c|@uri')"
    assert_json "$CASE/http.json" ".catalog_revision==$revision"
    assert_json "$CASE/http.json" '(.entries|length)<=1'
    jq -s '.[0]+[.[1].entries[].id]' "$CASE/catalog-ids.json" "$CASE/http.json" >"$CASE/ids.next"
    mv -- "$CASE/ids.next" "$CASE/catalog-ids.json"
    cursor=$(jq -r '.next_cursor // empty' "$CASE/http.json")
  done
  assert_json "$CASE/catalog-ids.json" 'length==4 and (unique|length)==4 and index("later")==null'
}
st_receipts() {
  boot; seed_entry receipt 1 common
  jq '.admission' "$CASE/admission.json" >"$CASE/admission-receipt.json"; assert_receipt "$CASE/admission-receipt.json"
  fetch_entry receipt
  jq '.receipt' "$CASE/cli.json" >"$CASE/delivery-receipt.json"; assert_receipt "$CASE/delivery-receipt.json"
  assert_json "$CASE/delivery-receipt.json" '.principal!=null and .credential!=null and .scope!=null and .policy!=null'
}
st_targets() {
  boot; seed_entry typed 1 target.a,target.b
  expect_http 200 GET /v1/entries/typed
  assert_json "$CASE/http.json" ".subject.artifact_sha256==$(json_string "$FIXTURE_SHA") and (.targets|length)==2 and
    all(.targets[]; .module==\"Synthetic\" and .declaration==\"Synthetic.wanted\" and
      .artifact_sha256==$(json_string "$FIXTURE_SHA") and .statement_digest==$(json_string "$FIXTURE_DIGEST"))"
}
st_history() {
  boot; seed_entry history 1 history.spec
  lookup_spec history.spec
  seed_entry checker 1 checker.spec checker.spec
  printf A >"$CASE/input"; http POST '/v1/check/checker?spec=checker.spec&revision=1' "$CASE/input" valid application/octet-stream
  assert_eq "$HTTP_STATUS" 200
  expect_http 200 GET /v1/answers
  assert_json "$CASE/http.json" '(.answers|length)>=2 and all(.answers[]; .caller_id!=null) and
    any(.answers[]; .operation=="lookup") and any(.answers[]; .operation=="check")'
}

st_no_rewrite() {
  boot; seed_entry immutable 1 common
  expect_http 200 GET '/v1/entries/immutable?revision=1'
  jq -S . "$CASE/http.json" >"$CASE/immutable.before"
  make_package immutable 1 common,extra
  expect_http 422 POST /v1/admin/admit "$CASE/admit.json"
  assert_json "$CASE/http.json" '.error=="not_admitted"'
  expect_http 200 GET '/v1/entries/immutable?revision=1'
  jq -S . "$CASE/http.json" >"$CASE/immutable.after"
  cmp -- "$CASE/immutable.before" "$CASE/immutable.after"
}

register ST01 st_revisions 'new revisions preserve old entry + bundle bytes'
register ST02 st_restart 'acknowledged entry and row survive service restart'
register ST03 st_catalog_snapshot 'catalog cursor keeps one generation across admissions'
register ST04 st_receipts 'admission + delivery receipt identities and caller policy metadata'
register ST05 st_targets 'entry exposes exact typed theorem/subject bindings'
register ST06 st_history 'founder answer history includes lookup/check with caller ids'
register ST07 st_no_rewrite 'same id/revision cannot overwrite admitted entry bytes'
