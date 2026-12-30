#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

ca_fva() {
  local rc=0
  boot; seed_entry fva-flow 1 fva.synthetic
  lookup_spec fva.synthetic; fetch_entry fva-flow
  run_fva_trust "$CASE/fetched" || rc=$?
  assert_eq "$rc" 0 'real fva trust on API-delivered package'
}
ca_fvtrace() {
  boot; seed_entry fvtrace-flow 1 fvtrace.synthetic
  expect_cli 0 lookup --spec fvtrace.synthetic
  assert_json "$CASE/cli.json" '.outcome=="hit" and .bundle.local_path!=null'
  fetch_entry fvtrace-flow
  CHALLENGE="$PACKAGE_DIR/Challenge.lean"; verify_bundle 0
  assert_json "$CASE/cli.json" '.verdict=="pass" and .causes==[]'
  jq '.receipt' "$CASE/cli.json" >"$CASE/fvtrace-receipt.json"; assert_receipt "$CASE/fvtrace-receipt.json"
}

register CA01 ca_fva 'fva contract flow: lookup → fetch → real pinned fva trust'
register CA02 ca_fvtrace 'fvTrace contract flow: lookup → fetch → re-check → receipt'
