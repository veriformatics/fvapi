#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

bu_transport() {
  local sha path
  boot; seed_entry bundle 1 common; lookup_spec common
  assert_json "$CASE/lookup.json" '.bundle | (.sha256|test("^[0-9a-f]{64}$")) and (.path|startswith("/v1/bundles/")) and .packed_bytes>0 and .unpacked_bytes>0'
  sha=$(jq -er '.bundle.sha256' "$CASE/lookup.json"); path=$(jq -er '.bundle.path' "$CASE/lookup.json")
  http GET "$path"; assert_eq "$HTTP_STATUS" 200; cp -- "$CASE/http.json" "$CASE/one.tar"
  http GET "$path"; assert_eq "$HTTP_STATUS" 200; cp -- "$CASE/http.json" "$CASE/two.tar"
  cmp -- "$CASE/one.tar" "$CASE/two.tar"
  assert_eq "$(sha256 "$CASE/one.tar")" "$sha" 'advertised archive hash'
  assert_eq "$(wc -c <"$CASE/one.tar" | tr -d ' ')" "$(jq -r '.bundle.packed_bytes' "$CASE/lookup.json")"
}
bu_terms() {
  boot; seed_entry private 1 common
  expect_http 200 GET /v1/entries/private
  assert_json "$CASE/http.json" ".terms == $(json_string "$TERMS")"
  fetch_entry private
  assert_json "$CASE/fetched/manifest.json" ".entry.terms == $(json_string "$TERMS")"
  assert_json "$CASE/fetched/manifest.json" '.entry.licence_spdx == "Apache-2.0"'
}
bu_fetch_identity() {
  local sha
  boot; seed_entry bundle 1 common; lookup_spec common
  sha=$(jq -er '.bundle.sha256' "$CASE/lookup.json")
  expect_cli 0 fetch bundle -o "$CASE/by-id"; cp -- "$CASE/cli.json" "$CASE/id-receipt.json"
  expect_cli 0 fetch "$sha" -o "$CASE/by-sha"
  cmp -- "$CASE/by-id/manifest.json" "$CASE/by-sha/manifest.json"
  assert_json "$CASE/cli.json" ".bundle.sha256 == $(json_string "$sha")"
}
bu_one_call() {
  local sha deadline
  boot; seed_entry once 1 common
  expect_cli 0 lookup --spec common
  assert_json "$CASE/cli.json" '.outcome=="hit" and .bundle.local_path != null and .bundle.sha256 != null'
  sha=$(jq -er '.bundle.sha256' "$CASE/cli.json")
  assert_eq "$(sha256 "$(jq -er '.bundle.local_path' "$CASE/cli.json")")" "$sha" 'lookup downloaded and verified archive inside call'
  deadline=$((SECONDS+3))
  until [[ -s $CASE/events.jsonl ]] && jq -se --arg path "/v1/bundles/$sha" \
    'any(.[]; .route==$path)' "$CASE/events.jsonl" >/dev/null 2>&1; do
    (( SECONDS < deadline )) || { fail 'no bundle-transfer event'; return 1; }; sleep 0.02
  done
  jq -se --arg path "/v1/bundles/$sha" \
    '([.[]|select(.route=="/v1/lookup" and .method=="POST")]|length)==1 and
     ([.[]|select(.route==$path and .method=="GET")]|length)==1' "$CASE/events.jsonl" >/dev/null
}
bu_tampered_transfer() {
  boot; seed_entry tamper 1 common; lookup_spec common
  http GET "$(jq -er '.bundle.path' "$CASE/lookup.json")"
  assert_eq "$HTTP_STATUS" 200
  cp -- "$CASE/http.json" "$CASE/tampered.tar"; printf 'tampered' >>"$CASE/tampered.tar"
  stop_server
  replay_response "$CASE/lookup.json" "$CASE/tampered.tar"
  expect_cli 1 lookup --spec common
  assert_json "$CASE/cli.json" '.verdict=="fail" or .verification.status=="failed"'
  [[ ! -e $CASE/home/escaped ]] || fail 'tampered archive used before hash verification'
}
bu_missing_closure() {
  local file
  fixture_and_fetch
  file=$(jq -er '[.files[] | select(.path != "manifest.json")][0].path' "$CASE/fetched/manifest.json")
  [[ $file != /* && $file != *..* ]] || fail 'fixture manifest has unsafe path'
  assert_file "$CASE/fetched/$file"
  rm -- "$CASE/fetched/$file"
  verify_failed
}
bu_changed_local_bytes() {
  local file
  fixture_and_fetch
  file=$(jq -er '[.files[] | select(.path != "manifest.json")][0].path' "$CASE/fetched/manifest.json")
  printf 'one-byte-change' >>"$CASE/fetched/$file"
  verify_failed
}
bu_path_safety() {
  local original sha
  boot; seed_entry traversal 1 common; lookup_spec common
  original=$(jq -er '.bundle.path' "$CASE/lookup.json")
  http GET "$original"; assert_eq "$HTTP_STATUS" 200
  cp -- "$CASE/http.json" "$CASE/unsafe.tar"
  printf 'synthetic escape\n' >"$CASE/escape"
  # Fully rehashed malicious archive: hash verification alone is insufficient.
  tar --append --file "$CASE/unsafe.tar" --transform='s|^escape$|../escaped|' -C "$CASE" escape
  sha=$(sha256 "$CASE/unsafe.tar")
  jq --arg sha "$sha" --argjson bytes "$(wc -c <"$CASE/unsafe.tar")" \
    '.bundle.sha256=$sha | .bundle.path=("/v1/bundles/"+$sha) | .bundle.packed_bytes=$bytes' "$CASE/lookup.json" >"$CASE/unsafe-answer.json"
  stop_server; replay_response "$CASE/unsafe-answer.json" "$CASE/unsafe.tar"
  cli fetch "$sha" -o "$CASE/extracted"
  [[ $CLI_RC != 0 ]] || fail 'client accepted traversal archive'
  [[ ! -e $CASE/escaped ]] || fail 'archive escaped output directory'
}

register BU01 bu_transport 'deterministic archive, exact SHA-256 and byte length'
register BU02 bu_terms 'private entry + bundle keep provisional terms; synthetic code licence'
register BU03 bu_fetch_identity 'fetch by entry id and by archive hash yield same bundle'
register BU04 bu_one_call 'one CLI lookup performs answer + verified bundle transfers'
register BU05 bu_tampered_transfer 'tampered transfer fails SHA-256 before use'
register BU06 bu_missing_closure 'missing closure file fails caller verification'
register BU07 bu_changed_local_bytes 'changed delivered bytes fail caller verification'
register BU08 bu_path_safety 'valid-hash traversal archive cannot escape extraction root'
