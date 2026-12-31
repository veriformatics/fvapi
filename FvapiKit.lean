/-! # fvapi kit 1

What a checker of the library is made of: a JSON value, a reader that a proof kernel can run, the
function `check` that a program runs + a certificate speaks of. One file on Lean's `Init` alone: the
package of an entry holds a copy of it, byte for byte. -/

namespace FvapiKit

/-- A JSON value. A text = the numbers of its characters: a kernel compares them with its own
`Nat.beq`. The members of an object stand as in the document, no key twice. -/
inductive Value where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : List Nat)
  | arr (xs : List Value)
  | obj (ms : List (List Nat × Value))
  deriving Inhabited

inductive Verdict where
  | accept
  | reject
  deriving DecidableEq

/-- What a program that panics goes on with. -/
instance : Inhabited Verdict := ⟨.reject⟩

/-- What an entry brings: the verdict on a document, with what there is to say of it. The output's
keys ascend. -/
abbrev Judge := Value → Verdict × Value

/-! ## The reader: one pass, one step a byte -/

/-- What stands open around the place, the innermost first. -/
inductive Frame where
  /-- An array: its elements so far, the last one first. -/
  | arr (done : List Value)
  /-- An object, before a key. -/
  | obj (done : List (List Nat × Value))
  /-- An object, behind this key. -/
  | mem (key : List Nat) (done : List (List Nat × Value))

/-- What may come next. -/
inductive Mode where
  /-- A value. -/
  | value
  /-- A value, or the end of an empty array. -/
  | first
  /-- A value is whole. -/
  | after (v : Value)
  /-- A key; `closes`: or the end of an empty object. -/
  | key (closes : Bool)
  | colon
  /-- More of a text (a key's where the innermost frame waits for one), the last character first. -/
  | text (s : List Nat)
  | escape (s : List Nat)
  /-- So many hex digits; `high` = the first half of a pair before them, else 0. -/
  | hex (left n high : Nat) (s : List Nat)
  /-- The second half of a pair: its backslash, its `u`. -/
  | pair (high : Nat) (s : List Nat)
  | pairU (high : Nat) (s : List Nat)
  /-- So many further bytes of a character, the next one between `low` + `top`. -/
  | tail (left low top n : Nat) (s : List Nat)
  | minus
  | zero
  | digits (negative : Bool) (n : Nat)
  | word (rest : List Nat) (v : Value)

abbrev State := Mode × List Frame

def blank (b : Nat) : Bool := b.beq 32 || (b.beq 10 || (b.beq 13 || b.beq 9))

def within (low b top : Nat) : Bool := Nat.ble low b && Nat.ble b top

def same : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: r => bif Nat.beq a b then same l r else false
  | _, _ => false

def number (negative : Bool) (n : Nat) : Value :=
  .int (bif negative then .negSucc (Nat.pred n) else .ofNat n)

/-- A value's first byte. -/
def begins (b : Nat) (stack : List Frame) : Option State :=
  bif b.beq 34 then some (.text [], stack)
  else bif within 49 b 57 then some (.digits false (Nat.sub b 48), stack)
  else bif b.beq 48 then some (.zero, stack)
  else bif b.beq 45 then some (.minus, stack)
  else bif b.beq 91 then
    (bif Nat.blt stack.length 32 then some (.first, .arr [] :: stack) else none)
  else bif b.beq 123 then
    (bif Nat.blt stack.length 32 then some (.key true, .obj [] :: stack) else none)
  else bif b.beq 116 then some (.word [114, 117, 101] (.bool true), stack)
  else bif b.beq 102 then some (.word [97, 108, 115, 101] (.bool false), stack)
  else bif b.beq 110 then some (.word [117, 108, 108] .null, stack)
  else none

/-- A byte behind a whole value. -/
def ends (b : Nat) (v : Value) (stack : List Frame) : Option State :=
  bif blank b then some (.after v, stack) else
  match stack with
  | .arr done :: rest =>
    bif b.beq 44 then some (.value, .arr (v :: done) :: rest)
    else bif b.beq 93 then some (.after (.arr (v :: done).reverse), rest)
    else none
  | .mem key done :: rest =>
    bif b.beq 44 then some (.key false, .obj ((key, v) :: done) :: rest)
    else bif b.beq 125 then some (.after (.obj ((key, v) :: done).reverse), rest)
    else none
  | _ => none

/-- A text is whole: a key, which no member before it has, or a value. -/
def whole (s : List Nat) : List Frame → Option State
  | .obj done :: rest =>
    bif done.any fun member => same member.1 s then none else some (.colon, .mem s done :: rest)
  | stack => some (.after (.str s), stack)

/-- A byte inside a text that begins or is a character. -/
def begun (b : Nat) (s : List Nat) : Option Mode :=
  bif within 32 b 127 then some (.text (b :: s))
  else bif within 194 b 223 then some (.tail 1 128 191 (Nat.sub b 192) s)
  else bif b.beq 224 then some (.tail 2 160 191 0 s)
  else bif b.beq 237 then some (.tail 2 128 159 13 s)
  else bif within 225 b 239 then some (.tail 2 128 191 (Nat.sub b 224) s)
  else bif b.beq 240 then some (.tail 3 144 191 0 s)
  else bif within 241 b 243 then some (.tail 3 128 191 (Nat.sub b 240) s)
  else bif b.beq 244 then some (.tail 3 128 143 4 s)
  else none

def escaped (b : Nat) (s : List Nat) : Option Mode :=
  bif b.beq 34 || (b.beq 92 || b.beq 47) then some (.text (b :: s))
  else bif b.beq 110 then some (.text (10 :: s))
  else bif b.beq 116 then some (.text (9 :: s))
  else bif b.beq 114 then some (.text (13 :: s))
  else bif b.beq 98 then some (.text (8 :: s))
  else bif b.beq 102 then some (.text (12 :: s))
  else bif b.beq 117 then some (.hex 4 0 0 s)
  else none

def hexDigit (b : Nat) : Option Nat :=
  bif within 48 b 57 then some (Nat.sub b 48)
  else bif within 97 b 102 then some (Nat.sub b 87)
  else bif within 65 b 70 then some (Nat.sub b 55)
  else none

/-- Four hex digits are there. -/
def coded (n high : Nat) (s : List Nat) : Option Mode :=
  bif Nat.beq high 0 then
    bif within 55296 n 56319 then some (.pair n s)
    else bif within 56320 n 57343 then none
    else some (.text (n :: s))
  else bif within 56320 n 57343 then
    some (.text
      (Nat.add 65536 (Nat.add (Nat.mul (Nat.sub high 55296) 1024) (Nat.sub n 56320)) :: s))
  else none

def step (b : Nat) (mode : Mode) (stack : List Frame) : Option State :=
  match mode with
  | .text s =>
    bif b.beq 34 then whole s.reverse stack
    else bif b.beq 92 then some (.escape s, stack)
    else (begun b s).map (·, stack)
  | .value => bif blank b then some (.value, stack) else begins b stack
  | .first =>
    bif blank b then some (.first, stack)
    else bif b.beq 93 then match stack with
      | .arr _ :: rest => some (.after (.arr []), rest)
      | _ => none
    else begins b stack
  | .after v => ends b v stack
  | .key closes =>
    bif blank b then some (.key closes, stack)
    else bif b.beq 34 then some (.text [], stack)
    else bif closes && b.beq 125 then match stack with
      | .obj _ :: rest => some (.after (.obj []), rest)
      | _ => none
    else none
  | .colon =>
    bif blank b then some (.colon, stack)
    else bif b.beq 58 then some (.value, stack)
    else none
  | .digits negative n =>
    bif within 48 b 57 then
      bif Nat.ble (Nat.add (Nat.mul n 10) (Nat.sub b 48)) 9007199254740991 then
        some (.digits negative (Nat.add (Nat.mul n 10) (Nat.sub b 48)), stack)
      else none
    else ends b (number negative n) stack
  | .zero => ends b (.int 0) stack
  | .minus => bif within 49 b 57 then some (.digits true (Nat.sub b 48), stack) else none
  | .word rest v => match rest with
    | [] => none
    | c :: rest => bif b.beq c then match rest with
        | [] => some (.after v, stack)
        | _ => some (.word rest v, stack)
      else none
  | .escape s => (escaped b s).map (·, stack)
  | .hex left n high s => match hexDigit b with
    | none => none
    | some d =>
      bif Nat.beq left 1 then (coded (Nat.add (Nat.mul n 16) d) high s).map (·, stack)
      else some (.hex (Nat.pred left) (Nat.add (Nat.mul n 16) d) high s, stack)
  | .pair high s => bif b.beq 92 then some (.pairU high s, stack) else none
  | .pairU high s => bif b.beq 117 then some (.hex 4 0 high s, stack) else none
  | .tail left low top n s =>
    bif within low b top then
      bif Nat.beq left 1 then some (.text (Nat.add (Nat.mul n 64) (Nat.sub b 128) :: s), stack)
      else some (.tail (Nat.pred left) 128 191 (Nat.add (Nat.mul n 64) (Nat.sub b 128)) s, stack)
    else none

/-- The document is over. -/
def finish (mode : Mode) (stack : List Frame) : Option Value :=
  match stack with
  | [] => match mode with
    | .after v => some v
    | .digits negative n => some (number negative n)
    | .zero => some (.int 0)
    | _ => none
  | _ => none

def readFrom : List Nat → Mode → List Frame → Option Value
  | [], mode, stack => finish mode stack
  | b :: rest, mode, stack => match step b mode stack with
    | none => none
    | some (mode, stack) => readFrom rest mode stack

/-- The value of a JSON text (UTF-8, whole numbers up to 2^53 - 1, 32 levels at most, no key
twice). -/
def read (bytes : List Nat) : Option Value := readFrom bytes .value []

/-! ## The function -/

/-- A document that is no such text is rejected; there is nothing to say of it. -/
def told (judge : Judge) : Option Value → Verdict × Value
  | some v => judge v
  | none => (.reject, .null)

/-- What the program of a checker computes, what its certificate is about. -/
def check (judge : Judge) (input : ByteArray) : Verdict × Value :=
  told judge (read (input.data.toList.map UInt8.toNat))

/-! ## Certificates: the bytes as numbers, one lemma for each -/

/-- So many bytes, the first one lowest. -/
structure Chunk where
  size : Nat
  bytes : Nat

def Chunk.list (size n : Nat) : List Nat :=
  match size with
  | 0 => []
  | size + 1 => n % 256 :: Chunk.list size (n / 256)

def bytesOf : List Chunk → List Nat
  | [] => []
  | c :: l => Chunk.list c.size c.bytes ++ bytesOf l

/-- The bytes that the chunks stand for. -/
def input (chunks : List Chunk) : ByteArray := ⟨((bytesOf chunks).map Nat.toUInt8).toArray⟩

/-- By the recursor itself: a kernel carries nothing but the next step. -/
noncomputable def run (size : Nat) : Nat → Mode → List Frame → Option State :=
  Nat.rec (motive := fun _ => Nat → Mode → List Frame → Option State)
    (fun _ mode stack => some (mode, stack))
    (fun _ next n mode stack => match step (Nat.mod n 256) mode stack with
      | none => none
      | some (mode, stack) => next (Nat.div n 256) mode stack)
    size

noncomputable def walk : List Chunk → Mode → List Frame → Option Value
  | [], mode, stack => finish mode stack
  | c :: l, mode, stack => match run c.size c.bytes mode stack with
    | none => none
    | some (mode, stack) => walk l mode stack

theorem readFrom_run (size n : Nat) (mode : Mode) (stack : List Frame) (rest : List Nat) :
    readFrom (Chunk.list size n ++ rest) mode stack = match run size n mode stack with
      | none => none
      | some (mode, stack) => readFrom rest mode stack := by
  induction size generalizing n mode stack with
  | zero => rfl
  | succ size ih =>
    show (match step (n % 256) mode stack with
      | none => none
      | some (mode, stack) => readFrom (Chunk.list size (n / 256) ++ rest) mode stack) =
      match (match step (n % 256) mode stack with
        | none => none
        | some (mode, stack) => run size (n / 256) mode stack) with
      | none => none
      | some (mode, stack) => readFrom rest mode stack
    cases step (n % 256) mode stack with
    | none => rfl
    | some state => exact ih _ _ _

theorem readFrom_walk (l : List Chunk) (mode : Mode) (stack : List Frame) :
    readFrom (bytesOf l) mode stack = walk l mode stack := by
  induction l generalizing mode stack with
  | nil => rfl
  | cons c l ih =>
    rw [bytesOf, readFrom_run, walk]
    cases run c.size c.bytes mode stack with
    | none => rfl
    | some state => exact ih _ _

theorem list_small (size n : Nat) : ∀ b ∈ Chunk.list size n, b < 256 := by
  induction size generalizing n with
  | zero => intro b h; cases h
  | succ size ih =>
    intro b h
    cases h with
    | head => exact Nat.mod_lt _ (by decide)
    | tail _ h => exact ih _ b h

theorem bytesOf_small (l : List Chunk) : ∀ b ∈ bytesOf l, b < 256 := by
  induction l with
  | nil => intro b h; cases h
  | cons c l ih =>
    intro b h
    rcases List.mem_append.mp h with h | h
    · exact list_small _ _ b h
    · exact ih b h

theorem input_bytes (l : List Chunk) : (input l).data.toList.map UInt8.toNat = bytesOf l := by
  show ((bytesOf l).map Nat.toUInt8).map UInt8.toNat = _
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (bytesOf l)]
  apply List.map_congr_left
  intro b h
  exact Nat.mod_eq_of_lt (bytesOf_small l b h)

/-- One chunk: from this state to that one. -/
theorem link {c : Chunk} {l : List Chunk} {mode mode' : Mode} {stack stack' : List Frame}
    {out : Option Value} (one : run c.size c.bytes mode stack = some (mode', stack'))
    (rest : walk l mode' stack' = out) : walk (c :: l) mode stack = out := by
  rw [walk, one]; exact rest

/-- A chunk in which the text ends to be one. -/
theorem broken {c : Chunk} {l : List Chunk} {mode : Mode} {stack : List Frame}
    (one : run c.size c.bytes mode stack = none) : walk (c :: l) mode stack = none := by
  rw [walk, one]

/-- What a certificate proves. -/
theorem answer {judge : Judge} {chunks : List Chunk} {value : Option Value} {out : Verdict × Value}
    (chain : walk chunks .value [] = value) (judged : told judge value = out) :
    check judge (input chunks) = out := by
  rw [check, input_bytes, read, readFrom_walk, chain]; exact judged

end FvapiKit
