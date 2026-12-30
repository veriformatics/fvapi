#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

lo_entry_is() {
  assert_json "$CASE/http.json" ".outcome == \"hit\" and (if (.entry|type)==\"object\" then .entry.id else .entry end) == $(json_string "$1")"
}
lo_single_keys() {
  local key value
  boot; seed_entry alpha 1 spec.alpha
  while read -r key value; do
    jq -n --arg key "$key" --arg value "$value" '{($key):$value}' >"$CASE/query.json"
    expect_http 200 POST /v1/lookup "$CASE/query.json"; lo_entry_is alpha
  done <<KEYS
spec_id spec.alpha
artifact_sha256 $FIXTURE_SHA
statement_digest $FIXTURE_DIGEST
KEYS
}
lo_conjunction_property() {
  local mask
  boot; seed_entry alpha 1 spec.alpha
  for mask in {1..7}; do
    jq -n --argjson mask "$mask" --arg sha "$FIXTURE_SHA" --arg digest "$FIXTURE_DIGEST" \
      '({} + (if ($mask % 2)==1 then {spec_id:"spec.alpha"} else {} end)
      + (if (($mask/2|floor)%2)==1 then {artifact_sha256:$sha} else {} end)
      + (if (($mask/4|floor)%2)==1 then {statement_digest:$digest} else {} end))' >"$CASE/query.json"
    expect_http 200 POST /v1/lookup "$CASE/query.json"; lo_entry_is alpha
  done
}
lo_mismatch_property() {
  local left_sha left_digest right_sha right_digest mask
  boot; seed_entry left 1 spec.left
  left_sha=$FIXTURE_SHA; left_digest=$FIXTURE_DIGEST
  seed_entry right 1 spec.right none full different right
  right_sha=$FIXTURE_SHA; right_digest=$FIXTURE_DIGEST
  [[ $left_sha != "$right_sha" && $left_digest != "$right_digest" ]] || fail 'mismatch fixtures are not independent'
  for mask in {1..6}; do
    jq -n --argjson mask "$mask" --arg ls "$left_sha" --arg rs "$right_sha" --arg ld "$left_digest" --arg rd "$right_digest" \
      '{spec_id:(if ($mask%2)==1 then "spec.left" else "spec.right" end),
        artifact_sha256:(if (($mask/2|floor)%2)==1 then $ls else $rs end),
        statement_digest:(if (($mask/4|floor)%2)==1 then $ld else $rd end)}' >"$CASE/query.json"
    expect_error 404 miss POST /v1/lookup "$CASE/query.json"
    assert_json "$CASE/http.json" '(.keys|length)==3 and ([.keys[].key]|sort)==["artifact_sha256","spec_id","statement_digest"] and all(.keys[]; (.matched|length)==1) and .row.id != null'
    jq -e --slurpfile query "$CASE/query.json" 'all(.keys[]; . as $key | $key.value == $query[0][$key.key])' "$CASE/http.json" >/dev/null
    jq -e --arg ls "$left_sha" --arg ld "$left_digest" 'all(.keys[]; . as $k |
      (if ($k.value == "spec.left" or $k.value == $ls or $k.value == $ld) then "left" else "right" end) as $expected |
      (.matched[0] | if type=="object" then .id else . end) == $expected)' "$CASE/http.json" >/dev/null
  done
}
lo_no_matches() {
  boot
  body '{"spec_id":"absent","artifact_sha256":"0000000000000000000000000000000000000000000000000000000000000000"}'
  expect_error 404 miss POST /v1/lookup "$CASE/body.json"
  assert_json "$CASE/http.json" 'all(.keys[]; .matched == []) and .row.id != null'
  expect_http 200 GET "/v1/rows/$(jq -r '.row.id' "$CASE/http.json")"
  assert_json "$CASE/http.json" '.origin == "miss" and .state == "queued" and .count == 1'
}
lo_superset() {
  boot
  seed_entry small 99 common
  seed_entry large 1 common,extra
  lookup_spec common; lo_entry_is large
  collect_matches
  assert_json "$CASE/matches.json" 'map(.id) == ["large","small"]'
}
lo_revision_id() {
  boot
  seed_entry old 1 common
  seed_entry zeta 5 common
  seed_entry alpha 5 common
  lookup_spec common; collect_matches
  assert_json "$CASE/matches.json" 'map(.id) == ["alpha","zeta","old"]'
}
lo_generated_ranking() {
  local i bits names id revision expected='[]'
  boot
  for i in {0..15}; do
    bits=$((i % 8)); names=common
    (( bits & 1 )) && names+=,x
    (( bits & 2 )) && names+=,y
    (( bits & 4 )) && names+=,z
    printf -v id 'generated-%02d' "$i"; revision=$(((i * 7) % 5 + 1))
    seed_entry "$id" "$revision" "$names"
    expected=$(jq -cn --argjson before "$expected" --arg id "$id" --argjson revision "$revision" --arg names "$names" \
      '$before + [{id:$id,revision:$revision,targets:($names|split(","))}]')
  done
  printf '%s\n' "$expected" >"$CASE/candidates.json"
  rank_reference "$CASE/candidates.json" >"$CASE/expected.json"
  lookup_spec common; collect_matches
  jq -S . "$CASE/expected.json" >"$CASE/expected.canonical"
  jq -S . "$CASE/matches.json" >"$CASE/actual.canonical"
  cmp -- "$CASE/expected.canonical" "$CASE/actual.canonical"
  # Independent invariant in addition to the differential oracle.
  jq -e --slurpfile order "$CASE/matches.json" 'all(.[] as $a | .[] as $b |
    select(($b.targets-$a.targets|length)==0 and ($a.targets-$b.targets|length)>0) | {a:$a.id,b:$b.id};
    . as $pair | ($order[0]|map(.id)|index($pair.a)) < ($order[0]|map(.id)|index($pair.b)))' "$CASE/candidates.json" >/dev/null
}
lo_matches_snapshot() {
  local i
  boot
  for i in {1..5}; do seed_entry "entry-$i" "$i" common; done
  body '{"spec_id":"common"}'
  expect_http 200 POST '/v1/lookup?limit=1' "$CASE/body.json"
  cp -- "$CASE/http.json" "$CASE/lookup.json"
  assert_json "$CASE/lookup.json" '.other_matches.count==4 and (.other_matches.next_cursor|type=="string")'
  seed_entry later 99 common
  collect_matches
  assert_json "$CASE/matches.json" 'length==5 and all(.[]; .id != "later") and map(.id)==["entry-5","entry-4","entry-3","entry-2","entry-1"]'
}
lo_digest() {
  local first
  boot
  cp -- "$ACCEPTANCE_DIR/Synthetic.lean" "$CASE/source.lean"
  expect_cli 0 digest "$CASE/source.lean" Synthetic.wanted
  first=$(jq -er '.statement_digest' "$CASE/cli.json")
  expect_cli 0 digest "$CASE/source.lean" Synthetic.wanted
  assert_json "$CASE/cli.json" ".statement_digest == $(json_string "$first")"
  printf 'import Std\nnamespace Synthetic\n/- lexical change only -/\ntheorem wanted : (2 : Nat)  + 2 = 4 := by rfl\nend Synthetic\n' >"$CASE/whitespace.lean"
  expect_cli 0 digest "$CASE/whitespace.lean" Synthetic.wanted
  assert_json "$CASE/cli.json" ".statement_digest == $(json_string "$first")"
  expect_cli 0 digest "$CASE/source.lean" Synthetic.decoy
  assert_json "$CASE/cli.json" ".statement_digest != $(json_string "$first") and (.statement_digest|type==\"string\")"
}
lo_exact_artifact() {
  local sha
  boot; seed_entry bytes 1 exact
  sha=$FIXTURE_SHA
  jq -n --arg sha "$sha" '{spec_id:"exact",artifact_sha256:$sha}' >"$CASE/query.json"
  expect_http 200 POST /v1/lookup "$CASE/query.json"; lo_entry_is bytes
  printf 'one changed byte' >>"$PACKAGE_DIR/artifact.bin"
  jq -n --arg sha "$(sha256 "$PACKAGE_DIR/artifact.bin")" '{spec_id:"exact",artifact_sha256:$sha}' >"$CASE/query.json"
  expect_error 404 miss POST /v1/lookup "$CASE/query.json"
  assert_json "$CASE/http.json" 'any(.keys[]; .key=="artifact_sha256" and .matched==[])'
}

register LO01 lo_single_keys 'lookup each key independently'
register LO02 lo_conjunction_property 'all seven nonempty matching-key subsets hit same entry'
register LO03 lo_mismatch_property 'six mixed-key assignments miss and name each key match'
register LO04 lo_no_matches 'absent keys name empty matches and create demand row'
register LO05 lo_superset 'strict target superset outranks newer subset'
register LO06 lo_revision_id 'same coverage: newest revision, then lowest id'
register LO07 lo_generated_ranking '16 generated sets/revisions: differential maximal-layer ranking'
register LO08 lo_matches_snapshot 'other-match count, complete pages and generation snapshot'
register LO09 lo_digest 'caller digest deterministic, structural and theorem-specific'
register LO10 lo_exact_artifact 'artifact lookup binds exact bytes, not neighboring build'
