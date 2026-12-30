#!/usr/bin/env bash
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"

mc_tools() {
  boot
  mcp_rpc tools/list '{}'
  jq -se 'map(select(.id==2))[0].result.tools | map(.name)|sort == ["check","digest","fetch_and_verify","lookup","request"]' "$CASE/mcp.out" >/dev/null
}
mc_lookup() {
  local expected actual path sha
  boot; seed_entry mcp 1 mcp.spec
  expect_cli 0 lookup --spec mcp.spec
  expected=$(jq -cS '{outcome,entry,revision,sha:.bundle.sha256}' "$CASE/cli.json")
  mcp_call lookup "$(mcp_arguments lookup mcp.spec)"
  actual=$(jq -cS '{outcome,entry,revision,sha:.bundle.sha256}' "$CASE/mcp.json")
  assert_eq "$actual" "$expected" 'MCP/CLI lookup parity'
  path=$(jq -er '.bundle.local_path' "$CASE/mcp.json"); sha=$(jq -er '.bundle.sha256' "$CASE/mcp.json")
  assert_eq "$(sha256 "$path")" "$sha" 'MCP lookup performs bundle transfer internally'
}
mc_miss() {
  local id
  boot; expect_cli 3 lookup --spec mcp.absent; id=$(jq -er '.row.id' "$CASE/cli.json")
  mcp_call lookup "$(mcp_arguments lookup mcp.absent)"
  assert_json "$CASE/mcp.json" "(.outcome==\"miss\" or .error==\"miss\") and .row.id==$(json_string "$id")"
}
mc_digest() {
  local digest
  boot
  expect_cli 0 digest "$ACCEPTANCE_DIR/Synthetic.lean" Synthetic.wanted
  digest=$(jq -er '.statement_digest' "$CASE/cli.json")
  mcp_call digest "$(mcp_arguments digest "$ACCEPTANCE_DIR/Synthetic.lean")"
  assert_json "$CASE/mcp.json" ".statement_digest==$(json_string "$digest")"
}
mc_request() {
  local id
  boot
  mcp_call request "$(mcp_arguments request "$ACCEPTANCE_DIR/Synthetic.lean")"
  assert_json "$CASE/mcp.json" '.row.state=="queued"'
  id=$(jq -er '.row.id' "$CASE/mcp.json")
  expect_http 200 GET "/v1/rows/$id"
  assert_json "$CASE/http.json" '.origin=="request"'
  jq -e --rawfile statement "$ACCEPTANCE_DIR/Synthetic.lean" '.statement==$statement' "$CASE/http.json" >/dev/null
}
mc_check() {
  local coverage bytes code expected actual
  CERTIFICATE_BUDGET_MS=0; boot
  for coverage in full partial; do
    seed_entry "checker-$coverage" 1 checker.spec checker.spec "$coverage"
    for bytes in A B; do
      printf '%s' "$bytes" >"$CASE/input"
      code=0; [[ $bytes == B ]] && code=4; [[ $coverage == partial ]] && code=7
      expect_cli "$code" check "checker-$coverage" "$CASE/input" --spec checker.spec --revision 1
      expected=$(jq -cS '{verdict,output,verification,coverage,entry,revision}' "$CASE/cli.json")
      mcp_call check "$(mcp_arguments check "checker-$coverage" "$CASE/input" checker.spec 1)"
      actual=$(jq -cS '{verdict,output,verification,coverage,entry,revision}' "$CASE/mcp.json")
      assert_eq "$actual" "$expected" 'MCP/CLI check label + coverage parity'
    done
  done
}
mc_fetch_verify() {
  boot; seed_entry verified 1 mcp.spec
  mcp_call fetch_and_verify "$(mcp_arguments fetch_and_verify verified "$PACKAGE_DIR/Challenge.lean")"
  assert_json "$CASE/mcp.json" '.verdict=="pass" and .causes==[]'
  jq '.receipt' "$CASE/mcp.json" >"$CASE/mcp-receipt.json"; assert_receipt "$CASE/mcp-receipt.json"
  kernel_fault con-ron crash
  mcp_call fetch_and_verify "$(mcp_arguments fetch_and_verify verified "$PACKAGE_DIR/Challenge.lean")"
  assert_json "$CASE/mcp.json" '.verdict=="fail" and (.causes|length)>0'
}

register MC01 mc_tools 'stdio JSON-RPC initialization + exact five-tool surface'
register MC02 mc_lookup 'MCP lookup matches CLI + verifies bundle transfer'
register MC03 mc_miss 'MCP miss shares CLI taxonomy and coalesced demand'
register MC04 mc_digest 'MCP digest matches caller CLI structural digest'
register MC05 mc_request 'MCP request queues exact source challenge'
register MC06 mc_check 'MCP/CLI parity for accept/reject × full/partial + compiled label'
register MC07 mc_fetch_verify 'MCP caller-side verify + caller profile failure parity'
