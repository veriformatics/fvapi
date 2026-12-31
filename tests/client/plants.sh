#!/usr/bin/env bash
# The defects that contract U9 H5 names + others of its kind, planted in the client itself (tests/planted.sh: how). Checks:
# blind:REGEX = cases of TestsU9, real:REGEX = those over Lean's own exporter + comparator, tool:LABEL = tests/client/real.py (all
# six kernels), served: = tests/client/served.py behind Caddy, proof = the claims of domain Client. sent-unread + path-unread show in the claims alone: later checks give the
# same end, only an object lies in the cache or a file was opened that should not have been.
#   plants.sh [PLANT ...]
# shellcheck disable=SC2034
set -u
KEEP=
CHOSEN=("$@")
RU=Fvapi/Client/Run.lean VE=Fvapi/Client/Verify.lean OB=Fvapi/Client/Objects.lean CU=Fvapi/Client/Curl.lean
RE=Fvapi/Client/Report.lean HA=Fvapi/Client/Hands.lean CH=FvapiLean/Challenge.lean
FILES=("$RU" "$VE" "$OB" "$CU" "$RE" "$HA" "$CH")
BUILD=(fvapi fvapi-digest) PROGRAMS=(fvapi fvapi-digest)
PROOF=(FvapiProof.Client.Claims)
seen() {
  local suite=(python3 -I -B TestsU9/suite.py "$2/fvapi" "$2/fvapi-digest" --count 0 --case "${1#*:}")
  case $1 in
  blind:*) "${suite[@]}" ;;
  real:*) "${suite[@]}" --real ;;
  tool:*) python3 -I tests/client/real.py "$2/fvapi" "${1#tool:}" ;;
  served:) python3 -I tests/client/served.py "$2/fvapi" .tools/bin/caddy ;;
  esac
}
bash tools/fetch-tools.sh caddy >/dev/null || exit 1
# shellcheck source=tests/planted.sh
source tests/planted.sh

# --- What a pass rests on (D3-D9) ---
plant name-unread proof "$VE" \
  '    unless made.name = name ∧ readName name = some name.toName ∧' \
  '    unless made.name = name ∧'
# No plant in the helper's look at String.toName: Lean 4.35 reads a name literal with that very function, so no text differs.
plant labels-in-turn 'tool:labels' "$CH" \
  '        (info.type.instantiateLevelParams info.levelParams (names.map .param))' \
  '        ((info.levelParams.zip names).foldl (fun type (old, name) =>
          type.instantiateLevelParams [old] [.param name]) info.type)'
plant labels-twice 'tool:twice' "$CH" 'names.eraseDups = names ∧ ' ''
plant taken-unlike 'real:^real\.d3\.t-taken-and-imported$' "$CH" \
  'old.levelParams = names ∧ (← same env old) do' 'old.levelParams = names do'
plant module-file 'real:^real\.d2\.' "$CH" '  if env.header.isModule then' '  if env.header.isModule ∧ false then'
plant unread-sums 'proof blind:^d6\.canaries-and-rehash$' "$VE" \
  '(Decidable.decide (after = before) && kept checks whole)' '(Decidable.decide (after = after) && kept checks whole)'
plant unread-copy 'proof blind:^d6\.canaries-and-rehash$' "$VE" \
  '(Decidable.decide (after = before) && kept checks whole)' '(Decidable.decide (after = before))'
plant kernel-says-yes 'proof blind:^d6\.canaries-and-rehash$' "$VE" \
  '    (if read.any accepted then ["canary_accepted"] else []) ++' '    []  ++'
plant comparator-says-yes 'proof blind:^d6\.canaries-and-rehash$' "$VE" \
  '  | none => some "canary_accepted"' '  | none => none'
plant manifest-axioms 'proof blind:^d4\.axioms-and-forged-manifest$' "$VE" \
  '    permitted := own.challenge.axioms' '    permitted := each.axioms'
plant other-orders 'proof blind:^d3\.step3-and-d7-parallel$' "$VE" \
  '    unless before.orders = (order made.name, order made.canary) do' \
  '    unless before.orders = (order made.name, order made.canary) ∨ true do'
plant own-surroundings 'tool:elsewhere' "$HA" '    #["-i", s!"PATH=' '    #[s!"PATH='
plant lean-on-path 'tool:elsewhere' "$HA" \
  '    if let some root ← builtWith then return .ok root
' ''

# --- What comes in (B, C, D1, E) ---
plant asked-twice 'blind:^b5\.retries-lookup-strict$' "$CU" \
  '(if recorded then [6, 7] else [6, 7, 18, 28, 35, 52, 55, 56]).contains exit' \
  '(if recorded ∧ false then [6, 7] else [6, 7, 18, 28, 35, 52, 55, 56]).contains exit'
plant redirected 'proof blind:^b3\.redirects-statuses-features$' "$CU" \
  '("silent", none), ("show-error", none), ("globoff", none)]' \
  '("silent", none), ("show-error", none), ("globoff", none), ("location", none)]'
plant unrooted 'proof blind:^b1\.' "$CU" '      [("cacert", some "ca.pem"), ("capath", some "none")] else [])' '      [] else [])'
plant rooted-twice 'proof served:' "$CU" '[("cacert", some "ca.pem"), ("capath", some "none")]' '[("cacert", some "ca.pem")]'
plant key-told 'blind:^b3\.cut-silent-key-scrub$' "$CU" \
  '  if leaks service why then "" else DigestAnswer.detail why' \
  '  if leaks service why then DigestAnswer.detail why else DigestAnswer.detail why'
plant kept-unread 'proof blind:^c1\.cache-hit-and-spoiled$' "$OB" '  match kept.filter fits with' '  match kept with'
plant sent-unread proof "$OB" \
  '    if fits bytes then .whole bytes else .lacking "the service sent other bytes than the name says"' \
  '    if fits bytes ∨ true then .whole bytes else .lacking "the service sent other bytes than the name says"'
plant pieces-lost 'blind:^b6\.parallel-pieces-kept$' "$OB" \
  '  | (_, other) :: rest => do
    let _ ← keepAll rest
    return some other' '  | (_, other) :: _ => return some other'
plant path-unread proof "$RU" \
  '    let .ok () := Bundle.Archive.ruled
        (⟨"manifest.json", .empty⟩ :: manifest.files.map fun one => ⟨one.path, .empty⟩) |
      return .error "the manifest'"'"'s paths are not a bundle'"'"'s"
' ''
plant keys-unheld 'proof blind:^e1\.lookup-asked-keys$' "$RU" \
  '        hitAgrees hash bytes bundle hit && holds bundle.manifest.entry keys) with' \
  '        hitAgrees hash bytes bundle hit) with'
plant links 'blind:^d1\.dir-rules-and-tamper$' "$HA" \
  '      let (size, bytes) ← pull top (one.path.splitOn "/") one.bytes' \
  '      try discard (pull top (one.path.splitOn "/") one.bytes) catch _ => pure ()
      let bytes ← IO.FS.readBinFile (FilePath.mk folder / one.path)
      let size := bytes.size'

# --- What stays, what is told (C2, C3, F) ---
plant open-cache 'blind:^c3\.modes-and-key-secrecy$' "$HA" \
  '  IO.setAccessRights fresh { user := { read := true, write := true } }' \
  '  IO.setAccessRights fresh { user := { read := true, write := true }, other := { read := true } }'
plant never-swept 'blind:^c2\.run-cleanup-and-sweep$' "$HA" \
  '  if ← (folder / "lock").pathExists then return (← locked folder "lock").isSome' \
  '  if ← (folder / "lock").pathExists then return (← locked folder "lock").isSome && false'
plant swept-link 'served:' "$HA" 'if ranHere one.fileName ∧ (← one.path.symlinkMetadata).type == .dir' \
  'if ranHere one.fileName ∧ (← one.path.metadata).type == .dir'
plant swept-other 'served:' "$HA" 'if ranHere one.fileName ∧ ' 'if '
plant loose-cache 'served:' "$HA" '    for act in [close cache, pure ()] do' '    for act in [pure (), pure ()] do'
# Two looks see to it: each start's over what lies in the cache, the one of whoever makes a directory.
plant linked-run 'served:' "$HA" '    unless (← folder.symlinkMetadata).type == .dir do throw why' '    unless ← folder.isDir do throw why' \
  '            (← one.path.symlinkMetadata).type == .dir do' '            (← one.path.isDir) do'
plant swept-alive 'blind:^c2\.run-cleanup-and-sweep$' "$HA" \
  '  if ← (folder / "lock").pathExists then return (← locked folder "lock").isSome' \
  '  if ← (folder / "lock").pathExists then return (← locked folder "lock").isSome || true'
plant told-as-fine 'proof blind:^f2\.exit-codes-all$' "$RE" \
  '(some judged) | .verdict judged => if judged.passed then 0 else 1' \
  '(some judged) | .verdict judged => if judged.passed then 0 else 0'
planted client
