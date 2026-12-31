import FvapiLean.Certificate.Statement
import Lean.Environment

/-! The proof of a certificate's statement (`docs/contracts/U10-check.md` C3): one lemma a chunk, by
evaluation, with the reader's states between them as terms. Nothing here is trusted: the kernels
read what comes out. -/
namespace FvapiLean.Certificate

open Lean
open FvapiKit (Chunk Frame Mode State Value Verdict)

/-- The environment so far + how many constants of ours it has. -/
structure Making where
  env : Environment
  count : Nat := 0

abbrev Make := StateT Making (Except String)

/-- The place of the certificate's own constants. -/
def space : Name := `FvapiCertificate

/-- What every certificate proves. -/
def theoremName : Name := space ++ `answer

/-- Nothing is checked here: D does that. -/
def declare (declaration : Declaration) : Make Unit := do
  let now ← get
  match now.env.addDeclCore 0 0 declaration none (doCheck := false) with
  | .ok env => set { now with env }
  | .error _ => throw "a part of the proof cannot be declared"

def fresh : Make Name := do
  let now ← get
  set { now with count := now.count + 1 }
  return .num space now.count

def define (type value : Expr) : Make Expr := do
  let name ← fresh
  declare (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  return mkConst name

/-- `a = b` by evaluation. -/
def evaluated (type a b : Expr) : Make Expr := do
  let name ← fresh
  let value := .app (.app (.const ``Eq.refl [.succ .zero]) type) b
  declare (.thmDecl { name, levelParams := [], type := equation type a b, value })
  return mkConst name

/-! ## The reader's states as terms

A state holds every value read so far: the lists that grow from chunk to chunk are named, each one's
term = what is new in front of the last name, else the terms would grow with the square of the
input. -/

/-- A growing list: whose it is, how long it was when it got this name. -/
structure Known where
  owner : Nat
  length : Nat
  name : Expr

/-- The reader's place, with the owner of each open container's list + of the text in hand. -/
structure Place where
  state : State
  owners : List Nat := []
  textOwner : Nat := 0
  next : Nat := 1

def textOf : Mode → Option (List Nat)
  | .text s | .escape s | .hex _ _ _ s | .pair _ s | .pairU _ s | .tail _ _ _ _ s => some s
  | _ => none

def Place.step (place : Place) (b : Nat) : Option Place := do
  let state ← FvapiKit.step b place.state.1 place.state.2
  let (before, now) := (place.state.2.length, state.2.length)
  let place :=
    if before < now then
      { place with owners := place.next :: place.owners, next := place.next + 1 }
    else if now < before then { place with owners := place.owners.drop 1 }
    else place
  let place :=
    if (textOf state.1).isSome && (textOf place.state.1).isNone then
      { place with textOwner := place.next, next := place.next + 1 }
    else place
  return { place with state }

def grown {α : Type} (type : Expr) (term : α → Expr) (l : List α) (owner : Nat)
    (known : List Known) : Make (Expr × Known) := do
  let old := known.find? fun one => one.owner = owner && one.length ≤ l.length
  let (length, rest) := match old with
    | some one => (one.length, one.name)
    | none => (0, nil type)
  if length = l.length ∧ old.isSome then return (rest, ⟨owner, length, rest⟩)
  let name ← define (list type) (listed type ((l.take (l.length - length)).map term) rest)
  return (name, ⟨owner, l.length, name⟩)

def frame' : Expr := mkConst ``Frame
def state' : Expr := pair' (mkConst ``Mode) (list frame')

/-- Mode + stack of a place, + the lists that have a name now. -/
def stateTerms (place : Place) (known : List Known) : Make (Expr × Expr × List Known) := do
  let mut stack := nil frame'
  let mut now : List Known := []
  for (frame, owner) in (place.state.2.zip place.owners).reverse do
    let (term, one) ← match frame with
      | .arr done => do
        let (items, one) ← grown value' value done owner known
        pure (mkApp (mkConst ``Frame.arr) items, one)
      | .obj done => do
        let (items, one) ← grown member' memberTerm done owner known
        pure (mkApp (mkConst ``Frame.obj) items, one)
      | .mem key done => do
        let (items, one) ← grown member' memberTerm done owner known
        pure (mkApp2 (mkConst ``Frame.mem) (text key) items, one)
    stack := cons frame' term stack
    now := one :: now
  let inText (name : Name) (numbers : List Nat) (s : List Nat) : Make (Expr × List Known) := do
    let (term, one) ← grown nat number s place.textOwner known
    return (mkApp (mkAppN (mkConst name) (numbers.map number).toArray) term, [one])
  let (mode, more) ← match place.state.1 with
    | .value => pure (mkConst ``Mode.value, [])
    | .first => pure (mkConst ``Mode.first, [])
    | .after v => pure (mkApp (mkConst ``Mode.after) (← define value' (value v)), [])
    | .key closes => pure (mkApp (mkConst ``Mode.key) (truth closes), [])
    | .colon => pure (mkConst ``Mode.colon, [])
    | .text s => inText ``Mode.text [] s
    | .escape s => inText ``Mode.escape [] s
    | .hex left n high s => inText ``Mode.hex [left, n, high] s
    | .pair high s => inText ``Mode.pair [high] s
    | .pairU high s => inText ``Mode.pairU [high] s
    | .tail left low top n s => inText ``Mode.tail [left, low, top, n] s
    | .minus => pure (mkConst ``Mode.minus, [])
    | .zero => pure (mkConst ``Mode.zero, [])
    | .digits negative n =>
      pure (mkApp2 (mkConst ``Mode.digits) (truth negative) (number n), [])
    | .word rest v => pure (mkApp2 (mkConst ``Mode.word) (text rest) (value v), [])
  return (mode, stack, now ++ more)
where
  memberTerm (one : List Nat × Value) : Expr :=
    pair (list nat) value' (text one.1) (value one.2)

/-! ## The chain -/

def optional (type : Expr) : Expr := .app (.const ``Option [.zero]) type
def some' (type one : Expr) : Expr := .app (.app (.const ``Option.some [.zero]) type) one
def none' (type : Expr) : Expr := .app (.const ``Option.none [.zero]) type

/-- One chunk's lemma with the states around it; none behind it where the text ends to be one. -/
structure Link where
  chunk : Expr
  mode : Expr
  stack : Expr
  next : Option (Expr × Expr)
  proof : Expr

/-- The links, the last one first, + the value that the reader gives in the end. -/
def links (chunks : List Chunk) : Make (List Link × Option Value) := do
  let mut place : Option Place := some { state := (.value, []) }
  let mut known : List Known := []
  let mut (mode, stack) := (mkConst ``Mode.value, nil frame')
  let mut made : List Link := []
  for one in chunks do
    let some before := place | break
    let term := chunk one
    let run := mkApp4 (mkConst ``FvapiKit.run) (mkApp (mkConst ``Chunk.size) term)
      (mkApp (mkConst ``Chunk.bytes) term) mode stack
    match (Chunk.list one.size one.bytes).foldlM Place.step before with
    | none =>
      let proof ← evaluated (optional state') run (none' state')
      made := ⟨term, mode, stack, none, proof⟩ :: made
      place := none
    | some after =>
      let (mode', stack', known') ← stateTerms after known
      let next := some' state' (pair (mkConst ``Mode) (list frame') mode' stack')
      let proof ← evaluated (optional state') run next
      made := ⟨term, mode, stack, some (mode', stack'), proof⟩ :: made
      (mode, stack) := (mode', stack')
      known := known'
      place := some after
  return (made, place.bind fun place => FvapiKit.finish place.state.1 place.state.2)

/-- `FvapiKit.check judge (FvapiKit.input chunks) = (said, output)`. -/
def chained (judge : Expr) (chunks : List Chunk) (said : Verdict) (output : Value) :
    Make Expr := do
  let (links, found) ← links chunks
  let read ← match found with
    | some v => pure (some' value' (← define value' (value v)))
    | none => pure (none' value')
  let chunk' := mkConst ``Chunk
  let mut rest := listed chunk' ((chunks.drop links.length).map chunk)
  let mut proof := mkApp2 (.const ``Eq.refl [.succ .zero]) (optional value') read
  for one in links do
    proof := match one.next with
      | some (mode, stack) => mkAppN (mkConst ``FvapiKit.link)
          #[one.chunk, rest, one.mode, mode, one.stack, stack, read, one.proof, proof]
      | none =>
        mkAppN (mkConst ``FvapiKit.broken) #[one.chunk, rest, one.mode, one.stack, one.proof]
    rest := cons chunk' one.chunk rest
  let out := answer said output
  let judged ← evaluated answer' (mkApp2 (mkConst ``FvapiKit.told) judge read) out
  return mkAppN (mkConst ``FvapiKit.answer) #[judge, rest, read, out, proof, judged]

/-- The judge of a checker that the kit made. -/
def judge? : Expr → Option Expr
  | .app (.const ``FvapiKit.check []) judge => some judge
  | .lam _ _ (.app (.app (.const ``FvapiKit.check []) judge) (.bvar 0)) _ =>
    if judge.hasLooseBVars then none else some judge
  | _ => none

/-- The theorem with its proof: chunk by chunk for a checker of the kit, any other in one step. -/
def prove (checker : Name) (body : Expr) (chunks : List Chunk) (said : Verdict) (output : Value) :
    Make Unit := do
  let type := statement checker chunks said output
  let value ← match judge? body with
    | some judge => chained judge chunks said output
    | none => pure (mkApp2 (.const ``Eq.refl [.succ .zero]) answer' (answer said output))
  declare (.thmDecl { name := theoremName, levelParams := [], type, value })

end FvapiLean.Certificate
