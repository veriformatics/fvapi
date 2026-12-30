#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

ch_seed() { seed_entry checker 1 checker.spec checker.spec "${1:-full}"; }
ch_http() { http POST '/v1/check/checker?spec=checker.spec&revision=1' "$1" valid application/octet-stream; }
ch_fields() {
  assert_json "$CASE/http.json" '(.verdict=="accept" or .verdict=="reject") and
    (.verification.status=="kernel_certificate" or .verification.status=="compiled_evaluation" or .verification.status=="failed") and
    (.coverage=="full" or .coverage=="partial") and .entry!=null and .revision==1 and .bundle.sha256!=null and has("output")'
  assert_json "$CASE/http.json" 'if .verification.status=="compiled_evaluation" then .verification.label=="compiled evaluation (trusts the Lean compiler)" else true end'
}
ch_exact_binding() {
  local query
  boot; ch_seed; printf A >"$CASE/input"
  for query in 'spec=other&revision=1' 'spec=checker.spec&revision=2'; do
    expect_error 409 unknown_entry POST "/v1/check/checker?$query" "$CASE/input" valid application/octet-stream
  done
  for query in '' '?spec=checker.spec' '?revision=1' '?spec=checker.spec&revision=x'; do
    expect_error 400 malformed POST "/v1/check/checker$query" "$CASE/input" valid application/octet-stream
  done
}
ch_no_checker() {
  boot; seed_entry theorem 1 theorem.spec; printf A >"$CASE/input"
  expect_error 409 no_checker POST '/v1/check/theorem?spec=theorem.spec&revision=1' "$CASE/input" valid application/octet-stream
}
ch_bytes_property() {
  local n bytes
  CERTIFICATE_BUDGET_MS=0; boot; ch_seed
  for n in 0 1 2 255 256 1024 65535 65536; do
    head -c "$n" /dev/zero | tr '\000' A >"$CASE/input"
    ch_http "$CASE/input"; assert_eq "$HTTP_STATUS" 200; ch_fields
    assert_json "$CASE/http.json" '.verdict=="accept" and .coverage=="full"'
  done
  for bytes in '\000' '\377' '\n' 'A\000A' 'AA\377'; do
    printf '%b' "$bytes" >"$CASE/input"
    ch_http "$CASE/input"; assert_eq "$HTTP_STATUS" 200; ch_fields
    assert_json "$CASE/http.json" '.verdict=="reject" and .coverage=="full"'
  done
}
ch_size() {
  CERTIFICATE_BUDGET_MS=0; boot; ch_seed
  head -c 65537 /dev/zero >"$CASE/input"
  expect_error 413 too_large POST '/v1/check/checker?spec=checker.spec&revision=1' "$CASE/input" valid application/octet-stream
}
ch_compiled() {
  CERTIFICATE_BUDGET_MS=0; boot; ch_seed; printf A >"$CASE/input"
  expect_cli 0 check checker "$CASE/input" --spec checker.spec --revision 1
  assert_json "$CASE/cli.json" '.verdict=="accept" and .coverage=="full" and .verification.status=="compiled_evaluation" and .verification.label=="compiled evaluation (trusts the Lean compiler)" and .verification.certificate==null'
  expect_cli 1 check checker "$CASE/input" --spec checker.spec --revision 1 --require-certificate
  assert_json "$CASE/cli.json" '.verification.status=="compiled_evaluation"'
}
ch_reject() {
  CERTIFICATE_BUDGET_MS=0; boot; ch_seed; printf B >"$CASE/input"
  expect_cli 4 check checker "$CASE/input" --spec checker.spec --revision 1
  assert_json "$CASE/cli.json" '.verdict=="reject" and .coverage=="full" and .verification.status=="compiled_evaluation"'
}
ch_partial_accept() {
  CERTIFICATE_BUDGET_MS=0; boot; ch_seed partial; printf A >"$CASE/input"
  expect_cli 7 check checker "$CASE/input" --spec checker.spec --revision 1
  assert_json "$CASE/cli.json" '.verdict=="accept" and .coverage=="partial"'
}
ch_partial_reject() {
  CERTIFICATE_BUDGET_MS=0; boot; ch_seed partial; printf B >"$CASE/input"
  expect_cli 7 check checker "$CASE/input" --spec checker.spec --revision 1
  assert_json "$CASE/cli.json" '.verdict=="reject" and .coverage=="partial"'
}
ch_failed_not_reject() {
  CERTIFICATE_BUDGET_MS=0; boot; ch_seed; printf B >"$CASE/input"
  ch_http "$CASE/input"; assert_eq "$HTTP_STATUS" 200
  jq '.verification={status:"failed",label:"synthetic verification failure"}' "$CASE/http.json" >"$CASE/failed.json"
  http GET "$(jq -er '.bundle.path' "$CASE/failed.json")"; assert_eq "$HTTP_STATUS" 200
  cp -- "$CASE/http.json" "$CASE/bundle.tar"
  stop_server; replay_response "$CASE/failed.json" "$CASE/bundle.tar"
  expect_cli 1 check checker "$CASE/input" --spec checker.spec --revision 1
  assert_json "$CASE/cli.json" '.verification.status=="failed"'
}
ch_observed_certificate() {
  local status sha
  boot; ch_seed; printf A >"$CASE/input"
  ch_http "$CASE/input"; assert_eq "$HTTP_STATUS" 200; ch_fields
  status=$(jq -er '.verification.status' "$CASE/http.json")
  case $status in
    kernel_certificate)
      sha=$(jq -er '.verification.certificate.export_sha256' "$CASE/http.json")
      http GET "$(jq -er '.verification.certificate.path' "$CASE/http.json")"; assert_eq "$HTTP_STATUS" 200
      assert_eq "$(sha256 "$CASE/http.json")" "$sha" 'observed certificate export'
      # A later call may exceed its own budget; the observed call alone is graded.
      assert_file "$CASE/http.json";;
    compiled_evaluation)
      expect_cli 1 check checker "$CASE/input" --spec checker.spec --revision 1 --require-certificate
      assert_json "$CASE/cli.json" '.verification.status=="compiled_evaluation" and .verification.label=="compiled evaluation (trusts the Lean compiler)"';;
    *) fail 'healthy checker returned verification failed';;
  esac
}

ch_certificate_input_property() {
  local n status certificate_path
  boot; ch_seed
  for n in 0 1 2 8 256; do
    head -c "$n" /dev/zero | tr '\000' A >"$CASE/input"
    ch_http "$CASE/input"; assert_eq "$HTTP_STATUS" 200; ch_fields
    cp -- "$CASE/http.json" "$CASE/certificate-answer.json"
    status=$(jq -er '.verification.status' "$CASE/http.json")
    case $status in
      compiled_evaluation)
        assert_json "$CASE/http.json" '.verification.label=="compiled evaluation (trusts the Lean compiler)" and .verification.certificate==null';;
      kernel_certificate)
        certificate_path=$(jq -er '.verification.certificate.path' "$CASE/certificate-answer.json")
        http GET "$certificate_path"; assert_eq "$HTTP_STATUS" 200
        cp -- "$CASE/http.json" "$CASE/certificate.export"
        http GET "$(jq -er '.bundle.path' "$CASE/certificate-answer.json")"; assert_eq "$HTTP_STATUS" 200
        cp -- "$CASE/http.json" "$CASE/certificate-bundle.tar"
        printf B >"$CASE/changed-input"
        stop_server
        replay_response "$CASE/certificate-answer.json" "$CASE/certificate-bundle.tar" "$CASE/certificate.export" "$certificate_path"
        expect_cli 1 check checker "$CASE/changed-input" --spec checker.spec --revision 1 --verify --require-certificate
        assert_json "$CASE/cli.json" '.verification.status=="failed" and
          any([.verification.causes[]?,.causes[]?][]; (if type=="object" then .code else . end)=="input_mismatch")'
        cleanup_case; start_server;;
      *) fail 'healthy checker claimed failed verification';;
    esac
  done
}

ch_exit_precedence_property() {
  local status coverage verdict required expected certificate_path certificate_sha
  local -a flags
  CERTIFICATE_BUDGET_MS=0; boot; ch_seed; printf A >"$CASE/input"
  ch_http "$CASE/input"; assert_eq "$HTTP_STATUS" 200
  cp -- "$CASE/http.json" "$CASE/matrix-base.json"
  http GET "$(jq -er '.bundle.path' "$CASE/matrix-base.json")"; assert_eq "$HTTP_STATUS" 200
  cp -- "$CASE/http.json" "$CASE/matrix-bundle.tar"
  printf 'synthetic opaque certificate: classification only\n' >"$CASE/matrix-certificate"
  certificate_sha=$(sha256 "$CASE/matrix-certificate")
  certificate_path=/v1/certificates/synthetic-status-fixture
  stop_server
  # No --verify: this fixture grades only the documented outcome taxonomy.
  for status in kernel_certificate compiled_evaluation failed; do
    for coverage in full partial; do
      for verdict in accept reject; do
        for required in false true; do
          jq --arg status "$status" --arg coverage "$coverage" --arg verdict "$verdict" \
            --arg sha "$certificate_sha" --arg path "$certificate_path" \
            '.verdict=$verdict | .coverage=$coverage | .verification={status:$status,
              label:(if $status=="compiled_evaluation" then "compiled evaluation (trusts the Lean compiler)" else "synthetic status fixture" end)} |
              if $status=="kernel_certificate" then .verification.certificate={export_sha256:$sha,path:$path} else . end' \
            "$CASE/matrix-base.json" >"$CASE/matrix-answer.json"
          replay_response "$CASE/matrix-answer.json" "$CASE/matrix-bundle.tar" "$CASE/matrix-certificate" "$certificate_path"
          expected=0; [[ $verdict == reject ]] && expected=4
          [[ $coverage == partial ]] && expected=7
          if [[ $status == failed || ($status == compiled_evaluation && $required == true) ]]; then expected=1; fi
          flags=(); [[ $required == false ]] || flags+=(--require-certificate)
          expect_cli "$expected" check checker "$CASE/input" --spec checker.spec --revision 1 "${flags[@]}"
          assert_json "$CASE/cli.json" ".verdict==$(json_string "$verdict") and .coverage==$(json_string "$coverage") and .verification.status==$(json_string "$status")"
        done
      done
    done
  done
}

register CH01 ch_exact_binding 'caller-named checker spec/revision + required argument validation'
register CH02 ch_no_checker 'theorem without checker returns no_checker (409)'
register CH03 ch_bytes_property 'exact byte predicate over empty/NUL/non-UTF8/64-KiB inputs'
register CH04 ch_size 'check input exceeds 64 KiB: too_large (413)'
register CH05 ch_compiled 'zero-budget fallback labelled compiled; certificate requirement fails'
register CH06 ch_reject 'full checker rejection exits 4, not verification failure'
register CH07 ch_partial_accept 'partial accept exits 7, never success'
register CH08 ch_partial_reject 'partial reject exits 7, never full rejection'
register CH09 ch_failed_not_reject 'failed verification exits 1 even when semantic verdict rejects'
register CH10 ch_observed_certificate 'observed certificate export hash; otherwise explicit compiled label'
register CH11 ch_certificate_input_property 'observed certificates cannot certify changed exact input bytes'
register CH12 ch_exit_precedence_property '24 status/coverage/verdict/certificate-flag combinations obey 1 > 7 > verdict'
