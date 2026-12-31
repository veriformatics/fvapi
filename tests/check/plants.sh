#!/usr/bin/env bash
# The defects that contract U10 names + others of their kind, planted in the kit, the service, its worker, the maker + the client
# (tests/planted.sh: how). Checks: service:STEP+STEP = tests/check/service.py, maker:CASE = tests/check/maker.py, caller:LABEL =
# tests/check/caller.py ("_" for a blank), real:LABEL = tests/client/real.py, blind:CASE = TestsU10/suite.py, proof = the claims of
# domains Check, Client, Serve.
#   plants.sh [PLANT ...]
# shellcheck disable=SC2016,SC2034
set -u
KEEP=
CHOSEN=("$@")
KT=FvapiKit.lean TE=Fvapi/Check/Text.lean AN=Fvapi/Check/Answer.lean WO=Fvapi/Check/Worker.lean CK=Fvapi/Serve/Checking.lean
GI=Fvapi/Serve/Giving.lean BE=Fvapi/Serve/Bench.lean PI=Fvapi/Serve/Pieces.lean LI=Fvapi/Serve/Life.lean HO=Fvapi/Serve/House.lean
MK=FvapiLean/Certificate.lean ST=FvapiLean/Certificate/Statement.lean CC=Fvapi/Client/Check.lean HA=Fvapi/Client/Hands.lean
FILES=("$KT" "$TE" "$AN" "$WO" "$CK" "$GI" "$BE" "$PI" "$LI" "$HO" "$MK" "$ST" "$CC" "$HA")
BUILD=(fvapi fvapi-digest) PROGRAMS=(fvapi fvapi-digest)
PROOF=(FvapiProof.Check.Claims FvapiProof.Check.Run FvapiProof.Check.Taken FvapiProof.Check.Reads FvapiProof.Check.Gives
  FvapiProof.Client.Claims FvapiProof.Serve.Claims)
seen() {
  local what="${1#*:}" steps
  case $1 in
  service:*) IFS=+ read -ra steps <<<"$what" && python3 -I tests/check/service.py "$2/fvapi" .tools/bin/caddy "${steps[@]}" ;;
  maker:*) python3 -I tests/check/maker.py "$2/fvapi" "$what" ;;
  caller:*) python3 -I tests/check/caller.py "$2/fvapi" "${what//_/ }" ;;
  real:*) python3 -I tests/client/real.py "$2/fvapi" "$what" ;;
  blind:*) python3 -I -B TestsU10/suite.py "$2/fvapi" "$2/fvapi-digest" --case "^${what//./[.]}\$" ;;
  esac
}
bash tools/fetch-tools.sh caddy >/dev/null || exit 1
# shellcheck source=tests/planted.sh
source tests/planted.sh

# --- The program: its sandbox, its line (B) ---
plant network service:programs "$WO" '"--unshare-all", ' '"--unshare-user", "--unshare-pid", '
plant machine service:programs "$WO" '"--ro-bind", "/usr", "/usr",' '"--ro-bind", "/usr", "/usr", "--ro-bind", "/etc", "/etc",'
plant memory service:programs "$WO" '"--as=4294967296",' ''
plant files service:programs "$WO" '"--fsize=0", "bwrap"' '"--nofile=1024", "bwrap"'
plant processes service:programs "$WO" '--nproc=16 ' ''
plant scoreless service:confined "$WO" '"choom", "-n", "1000", "--", ' ''
plant dumped service:confined "$WO" '"--core=1:1"' '"--core=0:0"' '!says "core dumped"' 'true'
plant unraised service:confined "$WO" 'unless set.exitCode = 0 do' 'unless set.exitCode = 0 || true do'
plant untried service:confined "$WO" '!says "core dumped"' 'true'
plant whole-dump service:confined "$WO" '"/proc/self/coredump_filter" "0"' '"/proc/self/coredump_filter" "33"'
plant swallowed service:confined "$WO" '  IO.FS.writeFile "/proc/self/coredump_filter" "0"' '  try IO.FS.writeFile "/proc/self/coredump_filter" "0" catch _ => pure ()'
plant nesting service:programs "$WO" '"--disable-userns",' ''
plant panic service:programs "$WO" '"--setenv", "LEAN_ABORT_ON_PANIC", "1",' '"--setenv", "LEAN_NOTHING", "1",'
plant loose-line 'proof service:programs' "$TE" \
  '  | .ok value => if line = (Json.print value).push 0x0A then meant value else none' '  | .ok value => meant value'
# The worker's own limit catches these too: the claims alone see this one.
plant long-output proof "$CK" 'if Check.outputLimit < (Json.print output).size then' 'if Check.outputLimit + 1 < (Json.print output).size then'
plant twice-a-key proof "$KT" 'bif done.any fun member => same member.1 s then none else' 'bif false then none else'

# --- One certificate at a time, whatever ends (D3, D5) ---
plant turnless service:pair "$WO" '(runs state / "turn").toString,' '(folder / "turn").toString,'
plant late-word service:killed "$WO" 'if last ≤ (← IO.monoMsNow) then "late" else "lost"' '"late"'
plant leavings service:workers "$LI" '  step "workers" (Bench.sweep options.state)
' ''
plant lingering service:workers "$WO" '  Sys.Net.exit code.toUInt8
' ''
plant first-start service:workers "$BE" '  unless ← (Check.runs state).pathExists do return
' ''
plant third service:pair "$BE" 'def workers : Nat := 2' 'def workers : Nat := 3'
plant kept-place blind:live.workers "$HO" 'Rooms.most (← house.bench.places)' 'Rooms.most Bench.workers'
plant callers-lean blind:live.profile "$WO" 'match ← Client.Hands.builtWith with' 'match (← Client.Hands.release none).toOption with'
plant late-place service:sequence "$HO" 'if need.checks then house.rooms' 'if false then house.rooms' \
  'return { need with checks := false }' 'return need'
plant left-behind service:killed "$WO" '      finish folder
' ''

# --- What the word means, what is on record, what is told (D4, E) ---
plant slow-alarm 'proof service:late' "$AN" '["kernel_rejected", "challenge_mismatch", "forbidden_axiom"]' \
  '["kernel_rejected", "challenge_mismatch", "forbidden_axiom", "late"]'
plant quiet-lie 'proof service:liar' "$AN" 'one.causes.any refusals.contains then .failed' \
  '!one.causes.isEmpty && one.causes.all refusals.contains then .failed'
plant told-first proof "$CK" '          | .stale => return busy "catalog"
          | .failed outcome => return outcome' '          | .stale => return busy "catalog"
          | .failed _ => return .told 200 (Check.reply hash ask entry made)'
plant unrecorded 'proof service:refusals+records' "$CK" \
  '      match settledBy (← means.record charge (Check.refusing ask why)) with' \
  '      match (fun (_ : Nat) => Settled.done) charge with'
plant full-coverage proof "$AN" '    ("coverage", field (field entry.payload "checker") "coverage"),
    ("verification", verification)]' '    ("coverage", .str "full"),
    ("verification", verification)]'
plant untimed blind:live.event "$CK" ' ("program_ms", .int ended.ms),
      ("certificate_ms", .int ((tried.map (·.ms)).getD 0))]' ' ("program_ms", .int ended.ms)] ++
      (tried.map fun one => ("certificate_ms", .int one.ms)).toList'
plant any-revision 'proof service:refusals' "$AN" 'SealedRoot.revision? root id (some ask.revision) with' 'SealedRoot.revision? root id none with'

# --- What is given (F) ---
plant unhashed 'proof service:given' "$GI" 'if (hash bytes).hex = archive then return .object bytes' 'if true then return .object bytes'
plant anybodys proof "$AN" 'answer.caller == caller &&' '(answer.caller == caller || true) &&'
plant reused service:given "$PI" '(← upTo there bytes.size) ≠ bytes then' '(← upTo there bytes.size).size = 3 then'
plant one-more service:given "$PI" '(← upTo there bytes.size)' '(← upTo there (bytes.size - 1))'
plant named-event service:given "$GI" 'damaged "certificate" "digest"' 'damaged "certificate" archive'

# --- The maker (C) ---
plant trusted-export maker:another "$MK" '#[] #[] (checker :: targets).toArray then' '#[] #[] #[] then'
plant literals maker:another "$MK" '#[] #[] (checker :: targets).toArray then' '#[] #[] #[checker] then'
plant own-axiom maker:axioms "$MK" '(ground.find? one).any (· matches .axiomInfo _) &&' 'true &&'
plant sorry maker:sorry "$MK" 'one ≠ ``sorryAx && ' ''
plant taken-name maker:unfit "$MK" 'names.any space.isPrefixOf || ' ''
plant any-type maker:unfit "$MK" "v.levelParams.isEmpty && checker' v.type then" "checker' v.type then"
plant long maker:unfit "$MK" 'def limit : Nat := 16777216' 'def limit : Nat := 167772160'
plant unheard-target maker:unfit "$MK" 'let some one := (readName text).filter env.contains | throw (.failed, s!"there is no {text}")
    return one' 'return ((readName text).filter env.contains).getD checker'
plant chunk maker:statements "$TE" 'def chunkSize : Nat := 1024' 'def chunkSize : Nat := 1023'
plant minus 'proof maker:statements' "$ST" '(mkConst ``Int.negSucc) (number n)' '(mkConst ``Int.negSucc) (number (n + 1))'

# --- The client (G) ---
plant other-bytes 'proof caller:about_other_bytes' "$CC" 'if answer.get? "input_sha256" ≠ some (.str (hash input)) then' 'if false then'
plant coverage caller:another_coverage "$CC" ' ≠ coverage then' ' ≠ coverage ∧ coverage = "" then'
plant first-export caller:two_exports_for_one_specification "$CC" '      | [some place] =>' '      | some place :: _ =>'
plant any-entry 'proof caller:another_entry' "$CC" 'unless answer.get? "entry" = some (.str one.id) ∧' 'unless ("" = "") ∧'
plant empty-one caller:an_empty_one "$CC" '      archiveCounts hash bytes.size sha256 bytes with' '      bytes.isEmpty || archiveCounts hash bytes.size sha256 bytes with'
plant longer-one 'caller:a_longer_one_than_there_is blind:cli.sizes' "$CC" ' (short := true)' ''
plant word-behind 'real:behind blind:cli.challenge' "$HA" 'let last := (← helper.stdout.read 1).isEmpty' 'let last := true'
# Its helper outlives the test by five minutes, no longer.
plant endless-maker caller:a_checker_that_the_maker_is_never_done_with "$HA" 'Verify.Replay.seconds profile.comparatorMs' '"900"'
plant unwanted caller:none,_asked_for "$CC" '(if one.certified then ["no_certificate"] else [])' '[]'
planted check
