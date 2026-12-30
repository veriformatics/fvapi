#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

ro_request() {
  boot; new_request 'theorem requested : True := by trivial' new-row
  assert_json "$CASE/http.json" '.row.state=="queued"'
  expect_http 200 GET "/v1/rows/$ROW_ID"
  assert_json "$CASE/http.json" '.origin=="request" and .state=="queued" and .statement=="theorem requested : True := by trivial" and .count==1 and (.attempts|type=="array") and (.seq|type=="number")'
}
ro_idempotency() {
  local id i
  boot; new_request 'theorem first : True := by trivial' same-key; id=$ROW_ID
  for i in {1..8}; do
    new_request "theorem changed_$i : True := by trivial" same-key
    assert_eq "$ROW_ID" "$id" 'same idempotency key returns original row'
  done
  expect_http 200 GET "/v1/rows/$id"
  assert_json "$CASE/http.json" '.statement=="theorem first : True := by trivial" and .count==1'
}
ro_coalescing() {
  local id i
  boot
  body '{"spec_id":"absent","artifact_sha256":"0000000000000000000000000000000000000000000000000000000000000000"}'
  expect_error 404 miss POST /v1/lookup "$CASE/body.json"; id=$(jq -er '.row.id' "$CASE/http.json")
  for i in {2..7}; do
    body '{"artifact_sha256":"0000000000000000000000000000000000000000000000000000000000000000","spec_id":"absent"}'
    expect_error 404 miss POST /v1/lookup "$CASE/body.json"
    assert_json "$CASE/http.json" ".row.id==$(json_string "$id")"
  done
  expect_http 200 GET "/v1/rows/$id"
  assert_json "$CASE/http.json" '.count==7 and .origin=="miss"'
  body '{"spec_id":"different"}'; expect_error 404 miss POST /v1/lookup "$CASE/body.json"
  assert_json "$CASE/http.json" ".row.id!=$(json_string "$id")"
}
ro_closed_miss() {
  local old
  boot; body '{"spec_id":"closed-miss"}'
  expect_error 404 miss POST /v1/lookup "$CASE/body.json"; old=$(jq -er '.row.id' "$CASE/http.json")
  row_action "$old" decline '{"reason":"not in library scope"}'; assert_eq "$HTTP_STATUS" 200
  body '{"spec_id":"closed-miss"}'; expect_error 404 miss POST /v1/lookup "$CASE/body.json"
  assert_json "$CASE/http.json" ".row.id!=$(json_string "$old") and .row.state==\"queued\""
  expect_http 200 GET "/v1/rows/$old"
  assert_json "$CASE/http.json" '.state=="declined" and .count==1 and .reason=="not in library scope"'
}
ro_concurrent_miss() {
  local i id status rc
  local -a pids=()
  boot; body '{"spec_id":"concurrent-miss"}'
  for i in {1..4}; do
    curl --noproxy '*' -sS --max-time 10 -H "Authorization: Bearer $KEY" -H 'Content-Type: application/json' \
      --data-binary "@$CASE/body.json" -o "$CASE/concurrent-$i.json" -w '%{http_code}' \
      "$URL/v1/lookup" >"$CASE/concurrent-$i.status" &
    pids+=("$!")
  done
  for i in "${pids[@]}"; do rc=0; wait "$i" || rc=$?; assert_eq "$rc" 0 'concurrent transport'; done
  id=$(jq -er '.row.id' "$CASE/concurrent-1.json")
  for i in {1..4}; do
    status=$(<"$CASE/concurrent-$i.status"); assert_eq "$status" 404
    assert_json "$CASE/concurrent-$i.json" ".error==\"miss\" and .row.id==$(json_string "$id")"
  done
  expect_http 200 GET "/v1/rows/$id"
  assert_json "$CASE/http.json" '.count==4'
}
ro_cycle() {
  boot; new_request
  row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200
  assert_json "$CASE/http.json" '.state=="being_proved" and (.attempts|length)==1'
  row_action "$ROW_ID" release; assert_eq "$HTTP_STATUS" 200
  assert_json "$CASE/http.json" '.state=="queued" and (.attempts|length)==1'
  row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200
  assert_json "$CASE/http.json" '.state=="being_proved" and (.attempts|length)==2'
  row_action "$ROW_ID" decline '{"reason":"synthetic decision"}'; assert_eq "$HTTP_STATUS" 200
  assert_json "$CASE/http.json" '.state=="declined" and .reason=="synthetic decision"'
}
ro_transition_property() {
  local state action expected
  boot
  for state in queued being_proved declined; do
    for action in claim release decline resolve; do
      new_request 'theorem state_test : True := by trivial'
      case $state in
        being_proved) row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200;;
        declined) row_action "$ROW_ID" decline '{"reason":"closed"}'; assert_eq "$HTTP_STATUS" 200;;
      esac
      expected=409
      case "$state/$action" in queued/claim|queued/decline|being_proved/release|being_proved/decline) expected=200;; esac
      case $action in
        decline) row_action "$ROW_ID" "$action" '{"reason":"closed"}';;
        resolve) row_action "$ROW_ID" "$action" '{"statement":"theorem changed : True := by trivial"}';;
        *) row_action "$ROW_ID" "$action";;
      esac
      assert_eq "$HTTP_STATUS" "$expected" "$state -> $action"
      if [[ $expected == 409 ]]; then assert_json "$CASE/http.json" '.error=="bad_transition"'; fi
    done
  done
}
ro_resolve() {
  local id sha
  boot; sha=$(printf '%064d' 0)
  jq -n --arg sha "$sha" '{artifact_sha256:$sha}' >"$CASE/query.json"
  expect_error 404 miss POST /v1/lookup "$CASE/query.json"; id=$(jq -er '.row.id' "$CASE/http.json")
  row_action "$id" resolve '{"statement":"theorem resolved : True := by trivial"}'
  assert_eq "$HTTP_STATUS" 200
  assert_json "$CASE/http.json" ".origin==\"miss\" and .statement==\"theorem resolved : True := by trivial\" and .keys.artifact_sha256==$(json_string "$sha")"
  row_action "$id" resolve '{"statement":"theorem replaced : True := by trivial"}'
  assert_eq "$HTTP_STATUS" 409; assert_json "$CASE/http.json" '.error=="bad_transition"'
}
ro_expiry() {
  local deadline
  CLAIM_TTL_MS=150; boot; new_request
  row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200
  deadline=$((SECONDS + 5))
  until row_action "$ROW_ID" claim && [[ $HTTP_STATUS == 200 ]]; do
    assert_eq "$HTTP_STATUS" 409
    assert_json "$CASE/http.json" '.error=="bad_transition"'
    (( SECONDS < deadline )) || { fail 'expired claim not recoverable'; return 1; }; sleep 0.02
  done
  assert_json "$CASE/http.json" '.state=="being_proved" and (.attempts|length)>=2'
}
ro_origin() {
  local before_revision
  boot; new_request 'theorem origin : True := by trivial'
  expect_http 200 GET "/v1/rows/$ROW_ID"
  jq -S '{origin,keys,statement}' "$CASE/http.json" >"$CASE/origin.before"
  before_revision=$(jq -er '.revision' "$CASE/http.json")
  row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200
  row_action "$ROW_ID" release; assert_eq "$HTTP_STATUS" 200
  jq -S '{origin,keys,statement}' "$CASE/http.json" >"$CASE/origin.after"
  cmp -- "$CASE/origin.before" "$CASE/origin.after"
  assert_json "$CASE/http.json" ".revision>$before_revision and (.attempts|length)==1"
}
ro_pages_snapshot() {
  local i cursor page=0
  boot
  for i in {1..5}; do new_request "theorem page_$i : True := by trivial" "page-$i"; done
  expect_http 200 GET '/v1/rows?limit=2'
  jq '[.rows[].id]' "$CASE/http.json" >"$CASE/ids.json"
  cursor=$(jq -er '.next_cursor' "$CASE/http.json")
  new_request 'theorem later : True := by trivial' later; local later=$ROW_ID
  while [[ -n $cursor ]]; do
    (( page += 1 )); (( page <= 5 )) || { fail 'row cursor did not terminate'; return 1; }
    expect_http 200 GET "/v1/rows?limit=2&cursor=$(jq -rn --arg c "$cursor" '$c|@uri')"
    assert_json "$CASE/http.json" '(.rows|length)<=2'
    jq -s '.[0]+[.[1].rows[].id]' "$CASE/ids.json" "$CASE/http.json" >"$CASE/ids.next"
    mv -- "$CASE/ids.next" "$CASE/ids.json"
    cursor=$(jq -r '.next_cursor // empty' "$CASE/http.json")
  done
  assert_json "$CASE/ids.json" "length==5 and (unique|length)==5 and (index($(json_string "$later"))==null)"
}
ro_change_feed() {
  local i since=0 more=true pages=0 previous
  boot
  for i in {1..5}; do new_request "theorem feed_$i : True := by trivial" "feed-$i"; done
  row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200
  row_action "$ROW_ID" release; assert_eq "$HTTP_STATUS" 200
  printf '[]\n' >"$CASE/feed.json"
  while [[ $more == true ]]; do
    (( pages += 1 )); (( pages <= 20 )) || { fail 'change feed did not terminate'; return 1; }
    previous=$since
    expect_http 200 GET "/v1/rows/changes?since=$since&limit=2"
    assert_json "$CASE/http.json" "(.rows|length)<=2 and all(.rows[]; .seq>$previous)"
    jq -s '.[0]+.[1].rows' "$CASE/feed.json" "$CASE/http.json" >"$CASE/feed.next"
    mv -- "$CASE/feed.next" "$CASE/feed.json"
    since=$(jq -er '.last_seq' "$CASE/http.json"); more=$(jq -er '.more|tostring' "$CASE/http.json")
    if [[ $more == true ]]; then (( since > previous )) || fail 'change feed made no progress'; fi
  done
  assert_json "$CASE/feed.json" '(unique_by(.id)|length)==5 and (map(.seq)|unique|length)==length'
  expect_http 200 GET "/v1/rows/changes?since=$since"
  assert_json "$CASE/http.json" '.rows==[] and .more==false'
}
ro_sync() {
  local first new
  boot; new_request 'theorem first : True := by trivial' sync-first
  rows_sync; assert_file "$CASE/mirror.json"; first=$(jq -er '.last_seq' "$CASE/mirror.json")
  new_request 'theorem next : True := by trivial' sync-next; new=$ROW_ID
  rows_sync
  assert_json "$CASE/mirror.json" ".last_seq>$first and (.rows|unique_by(.id)|length)==2 and any(.rows[]; .id==$(json_string "$new"))"
  rows_sync
  assert_json "$CASE/mirror.json" '(.rows|length)==2'
}
ro_added_closed() {
  local action
  boot; new_request "$(<"$ACCEPTANCE_DIR/Synthetic.lean")" closed-added
  row_action "$ROW_ID" claim; assert_eq "$HTTP_STATUS" 200
  make_package added 1 added.spec; admit_for_row "$ROW_ID"; admit_package
  for action in claim release decline resolve; do
    case $action in
      decline) row_action "$ROW_ID" "$action" '{"reason":"x"}';;
      resolve) row_action "$ROW_ID" "$action" '{"statement":"theorem x : True := by trivial"}';;
      *) row_action "$ROW_ID" "$action";;
    esac
    assert_eq "$HTTP_STATUS" 409; assert_json "$CASE/http.json" '.error=="bad_transition"'
  done
}

register RO01 ro_request 'proof request queues immutable origin + challenge'
register RO02 ro_idempotency 'same idempotency key keeps row + original challenge'
register RO03 ro_coalescing 'same miss keys coalesce irrespective of JSON key order'
register RO04 ro_closed_miss 'closed miss remains closed; next miss opens a new row'
register RO05 ro_concurrent_miss 'concurrent same-key misses serialize without lost counts'
register RO06 ro_cycle 'claim/release/claim/decline preserve attempts'
register RO07 ro_transition_property '12 state/action combinations reject illegal transitions'
register RO08 ro_resolve 'artifact-only miss gains one immutable founder challenge'
register RO09 ro_expiry 'claim expiry is recoverable through a new claim'
register RO10 ro_origin 'work attempts preserve origin and advance revision counter'
register RO11 ro_pages_snapshot 'row cursors page one generation despite concurrent insert'
register RO12 ro_change_feed 'bounded incremental change feed, strict sequence progress'
register RO13 ro_sync 'rows sync advances sequence and idempotently merges mirror'
register RO14 ro_added_closed 'all mutation transitions on added row are rejected'
