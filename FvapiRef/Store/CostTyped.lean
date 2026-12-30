import FvapiRef.Store.Cost
import FvapiRef.Store.Allocation

/-! E-A40 slice 1b: the compiled charge of `typedProposal`'s request arm as a twin that also
computes its result (erasure + bound: `FvapiProof.Store.CostTyped`). Sites = the compiled C of
each callee (`.lake/build/ir/Fvapi/Store/{Schema,Payloads,Model,Commands,Allocation,Apply}.c`).
A reuse site (`isShared` check) costs 0 only when it reuses a fresh exclusive object built in the
same call (named at the site); every other reuse site is charged as its allocation. -/
namespace Fvapi.Store.Cost

open Fvapi.Json

/-- One `lean_alloc_object` allocation of `bytes` (closure, array, string). -/
def heap (bytes : Nat) : Charge := ⟨0, 1, bytes⟩

/-- `lean_alloc_closure` with `fixed` captured arguments. -/
def closure (fixed : Nat) : Charge := heap (24 + 8 * fixed)

/-- `lean_string_data s` (`String.toList`, object.cpp `string_to_list_core`): the
`std::string` copy, `utf8_decode`'s code-point vector, then one cons cell per code point (boxed
`Char`s are scalars). -/
def stringData (s : String) : Charge :=
  stdStringCopy s.utf8ByteSize + vectorGrowth s.length + times s.length cell

/-- A short-circuit scan (`List.all`/`any`/`find?`/`decidableBAll`, field loops): the charge of
each visited element, up to and including the first one that stops the scan. -/
def scanCharge {α : Type} (f : α → Charge) (continues : α → Bool) : List α → Charge
  | [] => {}
  | x :: xs => f x + (if continues x then scanCharge f continues xs else {})

/-- `member v name` (Schema.c): the `find?` hit allocates its `some`, reused for the value. -/
def memberCharge (v : Value) (name : String) : Charge :=
  if (member v name).isSome then ctor 1 else {}

/-- `String.splitOn s ":"` (Init `splitOnAux`): per part one cell + its extracted string
(32 B header + bytes + NUL, unaligned); the final reversal reuses the exclusive cells. -/
def splitCharge (s : String) : Charge :=
  sum ((s.splitOn ":").map fun part => cell + heap (32 + part.utf8ByteSize + 1))

private def identChar (c : Char) : Bool := lowerDigit c || c == '.' || c == '_' || c == '-'

private def spdxChar (c : Char) : Bool := 0x20 ≤ c.toNat && c.toNat ≤ 0x7e

/-- `scalarDecidable` (Schema.lean) as written: a string kind converts its string once after its
size guard; `ident`/`spdx` then take `head?`/`getLast?` hits; `spdx` allocates its `Char` equality
closure and `source` its `∃` closure. Numbers, booleans, texts and literals compare in place.
Programs run `scalarFast` in its place (`scalarDecidable_eq_bytes`): byte loops without a character
list, so this charge is an upper bound of theirs. -/
def scalarCharge : Scalar → Value → Charge
  | .ident, .str s =>
    if Between 1 128 s then
      stringData s + (if s.toList.all identChar then
        ctor 1 + (if (s.toList.head?.map lowerDigit).getD false then ctor 1 else {}) else {})
    else {}
  | .token, .str s => if Between 1 128 s then stringData s else {}
  | .id128, .str s => if s.utf8ByteSize = 32 then stringData s else {}
  | .sha256, .str s => if s.utf8ByteSize = 64 then stringData s else {}
  | .profileId, .str s => splitCharge s + (match s.splitOn ":" with
      | ["sha256", h] => if h.utf8ByteSize = 64 then stringData h else {}
      | _ => {})
  | .digest, .str s => splitCharge s + (match s.splitOn ":" with
      | [tag, h] =>
        if Between 1 16 tag then
          stringData tag + (if tag.toList.all lowerDigit && h.utf8ByteSize = 64 then
            stringData h else {})
        else {}
      | _ => {})
  | .label, .str s => if Between 1 256 s then stringData s else {}
  | .spdx, .str s =>
    if Between 1 256 s then
      stringData s + (if s.toList.all spdxChar then
        closure 0 + ctor 1 + (if s.toList.head? ≠ some ' ' then ctor 1 else {}) else {})
    else {}
  | .source, .str s =>
    if Between 1 65536 s then stringData s + (if '\x00' ∈ s.toList then {} else closure 2)
    else {}
  | .leanName, .str s => if Between 1 1024 s then stringData s else {}
  | _, _ => {}

mutual
/-- `denotesDecidable` (Schema.c). A record allocates nothing beyond its field loop (`keysNodup` +
`keysKnown` are Bool loops, run after the fields hold). An array allocates one closure, then checks
its items until the first failure. -/
def denotesCharge : Schema → Value → Charge
  | .scalar k, v => scalarCharge k v
  | .array lo hi item, .arr xs =>
    if lo ≤ xs.length ∧ xs.length ≤ hi then
      closure 1 + scanCharge (denotesCharge item) (fun x => decide (Denotes item x)) xs
    else {}
  | .record fs, .obj ms => fieldsCharge fs (.obj ms)
  | .union bs, v => branchesCharge bs v
  | _, _ => {}

/-- `fieldsDecidable`: per field, its `member` hit, then the child until the first failure. -/
def fieldsCharge : List Field → Value → Charge
  | [], _ => {}
  | (name, needed, schema) :: fs, v =>
    match member v name with
    | none => if needed then {} else fieldsCharge fs v
    | some child =>
      ctor 1 + denotesCharge schema child +
        (if Denotes schema child then fieldsCharge fs v else {})

/-- `branchesDecidable`: each branch until the first that holds. -/
def branchesCharge : List Schema → Value → Charge
  | [], _ => {}
  | s :: ss, v => denotesCharge s v + (if Denotes s v then {} else branchesCharge ss v)
end

/-- `payloadLocalDecidable .requestContent` (Payloads.c): `body_mode` + `route`, then `body.bytes`
when the mode is `none` or `bytes`. -/
def contentLocalCharge (v : Value) : Charge :=
  let mode := textAt v "body_mode"
  let body := memberCharge v "body" + memberCharge (field v "body") "bytes"
  memberCharge v "body_mode" + memberCharge v "route" +
    (if mode = bodyMode (textAt v "route") then
      (if mode = "none" then body else {}) +
        (if (mode = "none" → numberAt (field v "body") "bytes" = 0) ∧ mode = "bytes" then body
         else {})
     else {})

/-- `instDecidablePayloadAdmissible .requestContent`: schema, then the local rule. -/
def contentCharge (v : Value) : Charge :=
  denotesCharge (payloadSchema .requestContent) v +
    (if Denotes (payloadSchema .requestContent) v then contentLocalCharge v else {})

/-- `instDecidableValid` (BlobRef): `Hex 64` of the digest. -/
def blobValidCharge (r : BlobRef) : Charge :=
  if r.digest.hex.utf8ByteSize = 64 then stringData r.digest.hex else {}

/-- `actorValidDecidable` (Model.c): the 3-cell token list, a `Value.str` + token check per
string until a failure, then scope and policy. -/
def actorValidCharge (a : Actor) : Charge :=
  let tokens := [a.caller, a.principal, a.credential]
  times 3 cell +
    scanCharge (fun s => ctor 1 + scalarCharge .token (.str s))
      (fun s => decide (ScalarDenotes .token (.str s))) tokens +
    (if ∀ s ∈ tokens, ScalarDenotes .token (.str s) then
      blobValidCharge a.scope + (if a.scope.Valid then blobValidCharge a.policy else {})
     else {})

/-- `contextValidDecidable c route`: actor, received ≤ MAX, content, `route`. -/
def contextValidCharge (c : Context) : Charge :=
  actorValidCharge c.actor +
    (if c.actor.Valid ∧ c.received ≤ maxNumber then
      contentCharge c.content +
        (if PayloadAdmissible .requestContent c.content then memberCharge c.content "route"
         else {})
     else {})

/-- `intentValidDecidable`: the statement's `Value.str` + source check, then `Hex 64` of an
artifact (direct on the string); the note's `Between` compares in place. -/
def intentValidCharge (i : Intent) : Charge :=
  ctor 1 + scalarCharge .source (.str i.statement) +
    (if ScalarDenotes .source (.str i.statement) then
      (match i.artifact with
       | some h => if h.utf8ByteSize = 64 then stringData h else {}
       | none => {})
     else {})

/-- `commandWellFormedDecidable` request arm (Commands.c): context, intent, then the key's
`Value.str` + token check; `now ≤ MAX` compares in place. -/
def wellFormedCharge (context : Context) (intent : Intent) (key : Option String) : Charge :=
  contextValidCharge context +
    (if context.Valid "request" then
      intentValidCharge intent +
        (if intent.Valid then
          (match key with
           | some k => ctor 1 + scalarCharge .token (.str k)
           | none => {})
         else {})
     else {})

/-- `factsValidFast` (Model.c): a `String.Slice` per 32-byte candidate until a failure. -/
def factsCharge (facts : Facts) : Charge :=
  if facts.now ≤ maxNumber then
    scanCharge (fun e => match e with
        | .candidate s => if s.utf8ByteSize = 32 then ctor 3 else {}
        | .unavailable => {})
      entropyHexFast facts.entropy
  else {}

/-- `idempotentOrigin` (Model.c `find?`): `some key` per origin whose caller + kind match, until
the hit; the hit's `some`. -/
def idempotentCharge (s : State) (caller key : String) : Charge :=
  scanCharge (fun o => if o.caller == caller && o.kind == .request then ctor 1 else {})
      (fun o => !(o.caller == caller && o.kind == .request && o.idempotency == some key))
      s.origins.newest +
    (if (idempotentOrigin s caller key).isSome then ctor 1 else {})

/-- `requestReplay` (Commands.c). -/
def replayCharge (s : State) (context : Context) (key : Option String) : Charge :=
  match key with
  | some k => idempotentCharge s context.actor.caller k
  | none => {}

/-- `latestRow` (Model.c): `List.reverse` of the shared revisions + the hit's `some`. -/
def latestRowCharge (s : State) (caller id : String) : Charge :=
  append s.revisions.length + (if (latestRow s caller id).isSome then ctor 1 else {})

/-- `mismatchedIntent` request arm (Apply.c): the replay lookup, `some intent` in the hit's fresh
`some` cell (0), and `instDecidableEqIntent_decEq`'s `String` equality closure once the
statements agree. -/
def mismatchCharge (s : State) (context : Context) (intent : Intent) (key : Option String) :
    Charge :=
  replayCharge s context key +
    (match requestReplay s context key with
     | some origin =>
       (match origin.intent with
        | some old => if old.statement = intent.statement then closure 0 else {}
        | none => {})
     | none => {})

/-- `allocate` (Allocation.c): each examined 32-byte candidate is converted once; every exit
allocates its pair, success also its `ok` cell (the shared tape cells cannot be reused). -/
def allocateCharge (used : List String) : Nat → List Entropy → Charge
  | 0, _ => ctor 2
  | _ + 1, [] => ctor 2
  | _ + 1, .unavailable :: _ => ctor 2
  | budget + 1, .candidate candidate :: rest =>
    (if candidate.utf8ByteSize = 32 then stringData candidate else {}) +
      (if candidate.utf8ByteSize ≠ 32 ∨ candidate.toList.all lowerHex ≠ true then ctor 2
       else if candidate ∈ used then
         (if budget = 0 then ctor 2 else allocateCharge used budget rest)
       else ctor 1 + ctor 2)

/-- `allocateCommand` request arm: `allocatedIds` (computed first, either branch: one cell per
origin + answer id), `needsRow`'s replay lookup, then the row allocation (`some` + Selection +
`ok` + pair, or the error pair) or, on replay, Selection + `ok` + pair. -/
def allocateRequestCharge (s : State) (context : Context) (key : Option String)
    (facts : Facts) : Charge :=
  times s.origins.length cell + times s.answers.length cell + replayCharge s context key +
    (if (requestReplay s context key).isNone then
      allocateCharge (allocatedIds s) 8 facts.entropy +
        (match (allocate (allocatedIds s) 8 facts.entropy).1 with
         | .ok _ => ctor 1 + ctor 3 + ctor 1 + ctor 2
         | .error _ => ctor 1 + ctor 2)
     else ctor 3 + ctor 1 + ctor 2)

/-- `propose` request arm (Apply.lean, private), restated. -/
def proposeRequest (s : State) (context : Context) (intent : Intent) (key : Option String)
    (facts : Facts) (ids : Selection) : Except Error (State × Result) := do
  match requestReplay s context key with
  | some origin =>
    let row ← require (latestRow s context.actor.caller origin.id)
    return (extend s "request-replay" context.actor.caller
      [auditFor s context "request" 202 "replay"] [] [] [] [] [] [] [], .replay row)
  | none =>
    let id ← require ids.row
    let origin := newOrigin s context id .request (intentKeys intent) (some intent) key
    let row := firstRow s origin facts.now
    return (extend s "request-created" context.actor.caller
      [auditFor s context "request" 202 "queued"] [origin] [row] [] [] [] [] [], .created row)

/-- `propose` request arm (Apply.c): replay = lookup, `latestRow`, `require`'s `ok`, Audit + cell,
`extend`, pair, `replay` + `ok` cells; created = `intentKeys` (Keys), `some intent`, Origin + Row,
Audit + 3 cells, `extend`, pair, `created` + `ok` cells. Reuse sites charged. -/
def proposeRequestCharge (s : State) (context : Context) (intent : Intent)
    (key : Option String) (ids : Selection) : Charge :=
  replayCharge s context key +
    (match requestReplay s context key with
     | some origin =>
       latestRowCharge s context.actor.caller origin.id +
         (if (latestRow s context.actor.caller origin.id).isSome then
           ctor 1 + ctor 5 + cell + extendCost s [auditFor s context "request" 202 "replay"]
             [] [] [] [] [] [] [] + ctor 2 + ctor 1 + ctor 1
          else {})
     | none =>
       (match ids.row with
        | some id =>
          let origin := newOrigin s context id .request (intentKeys intent) (some intent) key
          ctor 1 + ctor 3 + ctor 1 + ctor 8 + ctor 12 + ctor 5 + times 3 cell +
            extendCost s [auditFor s context "request" 202 "queued"] [origin]
              [firstRow s origin 0] [] [] [] [] [] + ctor 2 + ctor 1 + ctor 1
        | none => {}))

/-- `overflowing` (Apply.lean, private), restated. -/
def overflowCheck (next : State) (command : Command) : Option String :=
  let checks := (counterPairs next).map (fun pair => (pair.1, decide (maxNumber < pair.2))) ++
    [("entry_revision", match command with
      | .admit request => request.expected == maxNumber | _ => false),
     ("row_revision", next.revisions.any (fun row => maxNumber < row.revision)),
     ("miss_count", next.revisions.any (fun row => maxNumber < row.count)),
     ("attempt_event", next.revisions.any (fun row => maxNumber < row.attempts.length)),
     ("attempt_number", next.revisions.any (fun row => maxNumber < attemptCount row.attempts)),
     ("attempt_version", next.revisions.any (fun row =>
       row.attempts.any (fun attempt => maxNumber < attempt.version)))]
  (checks.find? Prod.snd).map Prod.fst

/-- `overflowing` (Apply.c): `counterPairs` (5 pairs + 5 cells; the map reuses that fresh list
in place), the 6 further pairs + cells, `attemptCount`'s map (one cell per attempt) per row
scanned until a hit, the `find?` hit's `some` (reused for the field name: fresh). -/
def overflowCharge (next : State) (command : Command) : Charge :=
  times 5 (ctor 2) + times 5 cell + times 6 (ctor 2) + times 6 cell +
    scanCharge (fun row => times row.attempts.length cell)
      (fun row => !decide (maxNumber < attemptCount row.attempts)) next.revisions.newest +
    (if (overflowCheck next command).isSome then ctor 1 else {})

/-- The three reject cells of `typedProposal` (`error` + 2 pairs). -/
def rejectCharge : Charge := ctor 1 + ctor 2 + ctor 2

/-- `typedProposal`'s request arm with its compiled charge. `basisInvalid`, `missing`,
`conflicts` and `ownerAllowed` decide the request arm in place (no branch, no allocation); the
success path reuses the fresh pairs of `allocateCommand` and `propose` (0). -/
def typedRequestTwin (_policy : OwnerPolicy) (state : State) (context : Context)
    (intent : Intent) (key : Option String) (facts : Facts) :
    (State × Except Error Result × List Entropy) × Charge :=
  let command := Command.request context intent key
  let reject (error : Error) (remaining : List Entropy) (spent : Charge) :
      (State × Except Error Result × List Entropy) × Charge :=
    ((state, .error error, remaining), spent + rejectCharge)
  let c₁ := factsCharge facts
  if ¬ facts.Valid then reject .invalid facts.entropy c₁ else
  let c₂ := c₁ + wellFormedCharge context intent key
  if ¬ commandWellFormed facts command then reject .invalid facts.entropy c₂ else
  let c₃ := c₂ + replayCharge state context key
  if ¬ commandStructure state facts command then reject .invalid facts.entropy c₃ else
  let c₄ := c₃ + memberCharge context.content "caller_id"
  if ¬ callerBindings state command then reject .callerReference facts.entropy c₄ else
  let c₅ := c₄ + mismatchCharge state context intent key
  if (requestReplay state context key).any (fun origin => origin.intent != some intent) then
    reject .idempotencyMismatch facts.entropy c₅ else
  let c₆ := c₅ + allocateRequestCharge state context key facts
  match allocateCommand state command facts with
  | (.error error, remaining) => reject (allocationError error) remaining c₆
  | (.ok ids, remaining) =>
    let c₇ := c₆ + proposeRequestCharge state context intent key ids
    match proposeRequest state context intent key facts ids with
    | .error error => reject error remaining c₇
    | .ok (next, result) =>
      let c₈ := c₇ + overflowCharge next command
      match overflowCheck next command with
      | some field => reject (.overflow field) remaining (c₈ + ctor 1)
      | none => ((next, .ok result, remaining), c₈)

/-- Characters of the entropy tape's candidates. -/
def tapeChars (tape : List Entropy) : Nat :=
  (tape.map fun e => match e with | .candidate s => s.length | .unavailable => 0).sum

/-- Attempts held by a revision list (overflow's `attemptCount` maps). -/
def attemptCells (rows : List Row) : Nat := (rows.map fun row => row.attempts.length).sum

/-- The request arm's closed object bound: the analyzer computes the facts + validation terms
from the command alone and every other term from the state's list lengths. -/
def requestBound (s : State) (context : Context) (intent : Intent) (key : Option String)
    (facts : Facts) : Nat :=
  (factsCharge facts).objects + (wellFormedCharge context intent key).objects +
    6 * s.origins.length + s.answers.length + s.revisions.length + stateSize s +
    attemptCells s.revisions.newest + tapeChars facts.entropy + 140

end Fvapi.Store.Cost
