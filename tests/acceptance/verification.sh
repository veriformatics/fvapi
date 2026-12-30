#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

ve_pass() {
  fixture_and_fetch
  verify_bundle 0
  assert_json "$CASE/cli.json" '.verdict=="pass" and .causes==[] and
    any(.kernels[]; .name=="lean" and .status=="accept") and
    any(.kernels[]; .name=="con-leche" and .status=="accept") and
    any(.kernels[]; .name=="con-ron" and .status=="accept") and
    all(.kernels[]; .status=="accept" or (.status=="unsupported" and (.feature|type=="string" and length>0)))'
  jq '.receipt' "$CASE/cli.json" >"$CASE/receipt.json"; assert_receipt "$CASE/receipt.json"
  jq -e --slurpfile manifest "$CASE/fetched/manifest.json" '.bundle_axioms==$manifest[0].axioms' "$CASE/cli.json" >/dev/null
}
ve_wrong_challenge() {
  fixture_and_fetch
  printf 'import Std\nnamespace Synthetic\ntheorem wanted : True := by trivial\nend Synthetic\n' >"$CASE/caller.lean"
  verify_failed "$CASE/caller.lean"
  assert_verify_cause challenge_mismatch
}
ve_wrong_target() {
  fixture_and_fetch
  edit_bundle_manifest '.export_targets=[{module:"Synthetic",declaration:"Synthetic.decoy"}]'
  verify_failed
}
ve_default_axioms() {
  boot; seed_entry axiom 1 risky none full axiom
  fetch_entry axiom; CHALLENGE="$PACKAGE_DIR/Challenge.lean"
  verify_failed
  assert_verify_cause forbidden_axiom
}
ve_caller_axioms() {
  boot; seed_entry axiom 1 risky none full axiom
  fetch_entry axiom; CHALLENGE="$PACKAGE_DIR/Challenge.lean"
  verify_bundle 0 "$CHALLENGE" --axioms propext,Classical.choice,Quot.sound,Synthetic.syntheticAxiom
  assert_json "$CASE/cli.json" '.verdict=="pass"'
  verify_bundle 1 "$CHALLENGE" --axioms ''
  assert_verify_cause forbidden_axiom
}
ve_forged_axioms() {
  boot; seed_entry axiom 1 risky none full axiom
  fetch_entry axiom; CHALLENGE="$PACKAGE_DIR/Challenge.lean"
  edit_bundle_manifest '.axioms=[]'
  verify_failed
  assert_verify_cause forbidden_axiom
}
ve_missing_default() {
  fixture_and_fetch; kernel_fault lean missing
  verify_failed; assert_verify_cause kernel_missing
}
ve_reject() {
  fixture_and_fetch; kernel_fault con-leche reject
  verify_failed; assert_verify_cause kernel_rejected
}
ve_crash() {
  fixture_and_fetch; kernel_fault con-ron crash
  verify_failed; assert_verify_cause kernel_crashed
}
ve_timeout() {
  fixture_and_fetch; kernel_fault con-ron timeout
  verify_failed; assert_verify_cause kernel_timeout
}
ve_named_decline() {
  fixture_and_fetch; kernel_fault con-ron unsupported
  verify_bundle 0
  assert_json "$CASE/cli.json" '.verdict=="pass" and any(.kernels[]; .name=="con-ron" and .status=="unsupported" and .feature=="synthetic-feature") and any(.kernels[]; .name=="con-leche" and .status=="accept")'
}
ve_unnamed_decline() {
  fixture_and_fetch; kernel_fault con-ron unnamed
  verify_failed; assert_verify_cause unnamed_unsupported
}
ve_policy_property() {
  local lean leche ron kernel mode code expected
  fixture_and_fetch
  # Enumerate accept/reject/named-decline for three selected implementations.
  # Synthetic profile isolates policy aggregation; VE01 checks real kernels.
  for lean in accept reject unsupported; do
    for leche in accept reject unsupported; do
      for ron in accept reject unsupported; do
        profile_fixture
        for kernel in lean con-leche con-ron; do
          case $kernel in lean) mode=$lean;; con-leche) mode=$leche;; con-ron) mode=$ron;; esac
          [[ $mode == accept ]] || kernel_fault "$kernel" "$mode"
        done
        code=1; expected=fail
        if [[ $lean == accept && $leche != reject && $ron != reject && ($leche == accept || $ron == accept) ]]; then
          code=0; expected=pass
        fi
        verify_bundle "$code"
        assert_json "$CASE/cli.json" ".verdict == $(json_string "$expected")"
      done
    done
  done
}
ve_stale_profile() {
  fixture_and_fetch; profile_fixture
  jq '.id="sha256:0000000000000000000000000000000000000000000000000000000000000000"' "$PROFILE_FILE" >"$CASE/stale.json"
  mv -- "$CASE/stale.json" "$PROFILE_FILE"
  verify_failed; assert_verify_cause profile_mismatch
}
ve_unknown_feature() {
  fixture_and_fetch
  edit_bundle_manifest '.required_features=["synthetic-future-required-feature"]'
  verify_bundle 6
  assert_json "$CASE/cli.json" '.error=="unsupported" or .outcome=="unsupported"'
}

ve_missing_independent() {
  fixture_and_fetch; kernel_fault con-ron missing
  verify_failed; assert_verify_cause kernel_missing
}
ve_stale_executable() {
  fixture_and_fetch; profile_fixture
  printf '# changed executable bytes\n' >>"$CASE/kernel-con-ron-accept"
  verify_failed; assert_verify_cause kernel_identity_mismatch
}
ve_same_implementation() {
  fixture_and_fetch; profile_fixture
  jq '.kernels |= map(.implementation="lean-default")' "$PROFILE_FILE" >"$CASE/aliases.json"
  mv -- "$CASE/aliases.json" "$PROFILE_FILE"; refresh_profile_identity
  verify_failed; assert_verify_cause insufficient_independent_kernels
}
ve_profile_flag() {
  local profile
  fixture_and_fetch; kernel_fault con-ron crash; profile=$PROFILE_FILE; PROFILE_FILE=
  verify_bundle 1 "$CHALLENGE" --profile "$profile"
  assert_verify_cause kernel_crashed
}

ve_container() { fixture_and_fetch; verify_in_container; }

register VE01 ve_pass 'caller challenge + real kernels + default axiom policy PASS'
register VE02 ve_wrong_challenge 'valid proof of another caller theorem fails comparator'
register VE03 ve_wrong_target 'wrong target selected in delivery manifest never passes'
register VE04 ve_default_axioms 'undeclared extra axiom rejected by default caller allowlist'
register VE05 ve_caller_axioms 'caller can add/remove allowed axioms'
register VE06 ve_forged_axioms 'bundle axiom list cannot hide kernel-observed axiom'
register VE07 ve_missing_default 'missing default kernel evidence fails closed'
register VE08 ve_reject 'one independent kernel rejection defeats accepts'
register VE09 ve_crash 'one independent kernel crash defeats accepts'
register VE10 ve_timeout 'one independent kernel timeout defeats accepts'
register VE11 ve_named_decline 'named unsupported feature may decline if independent accept remains'
register VE12 ve_unnamed_decline 'unnamed unsupported decline is a failure'
register VE13 ve_policy_property '27 generated kernel-policy combinations obey acceptance predicate'
register VE14 ve_stale_profile 'stale verification-profile identity fails closed'
register VE15 ve_unknown_feature 'unrecognized required feature exits unsupported (6)'
register VE16 ve_missing_independent 'missing independent evidence is not an unsupported decline'
register VE17 ve_stale_executable 'stale dependency identity catches changed kernel executable'
register VE18 ve_same_implementation 'several aliases of Lean default are not an independent kernel'
register VE19 ve_profile_flag 'explicit --profile uses caller-held kernel configuration'
register VE20 ve_container 'optional local container re-check reports image + policy PASS'
