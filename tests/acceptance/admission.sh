#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

ad_valid() {
  boot; seed_entry admitted 1 admission.spec
  assert_json "$CASE/admission.json" '.admission | .build != null and .verification_profile != null and .comparator != null'
  lookup_spec admission.spec
}
ad_challenge_mismatch() {
  boot
  new_request "$(<"$ACCEPTANCE_DIR/Synthetic.lean")" admission-mismatch
  row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200
  make_package wrong 1 wanted none full wrong
  admit_for_row "$ROW_ID"
  expect_http 422 POST /v1/admin/admit "$CASE/admit.json"
  assert_json "$CASE/http.json" '.error=="not_admitted" and (.statuses|length)>0'
  expect_http 200 GET "/v1/rows/$ROW_ID"
  assert_json "$CASE/http.json" '.state!="added" and .entry_revision==null'
  expect_error 404 unknown_entry GET /v1/entries/wrong
}
ad_sorry() {
  boot; make_package sorry 1 admission.spec none full sorry
  expect_http 422 POST /v1/admin/admit "$CASE/admit.json"
  assert_json "$CASE/http.json" '.error=="not_admitted" and (.statuses|length)>0'
  expect_error 404 unknown_entry GET /v1/entries/sorry
}
ad_hash() {
  boot; make_package hashed 1 admission.spec
  printf 'tampered admission bytes' >>"$PACKAGE"
  expect_http 422 POST /v1/admin/admit "$CASE/admit.json"
  assert_json "$CASE/http.json" '.error=="not_admitted"'
  expect_error 404 unknown_entry GET /v1/entries/hashed
}
ad_added() {
  boot
  new_request "$(<"$ACCEPTANCE_DIR/Synthetic.lean")" admission-added
  row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200
  make_package result 1 admission.spec; admit_for_row "$ROW_ID"; admit_package
  expect_http 200 GET "/v1/rows/$ROW_ID"
  assert_json "$CASE/http.json" '.state=="added" and .entry_revision!=null and .origin=="request"'
  lookup_spec admission.spec
}

register AD01 ad_valid 'kernel-only admission publishes synthetic theorem + identity receipt'
register AD02 ad_challenge_mismatch 'admission uses recorded row challenge, not package self-challenge'
register AD03 ad_sorry 'sorry evidence cannot become an admitted proof'
register AD04 ad_hash 'tampered source-package bytes fail admission atomically'
register AD05 ad_added 'valid admission closes claimed row as added + names revision'
