import FvapiRef.Store.Cost
import Fvapi.Json.Decode

/-! E-A40 slice 2a: charge of the compiled JSON decoder (`Fvapi.Json.decode`), site by site from
`.lake/build/ir/Fvapi/Json/Decode.c`, with the runtime growth rules of Lean 4.35 `object.cpp`:
`lean_string_push` copies a shared string at `mk_capacity (size + 5)` = 2·(size + 5) and grows an
exclusive one to cap + size + 5 when size + 5 > cap (`string_ensure_capacity`); `lean_array_push`
grows an exclusive full array to (cap + 1)·2 and copies a shared one (expanding iff
cap < 2·size + 1). Strings start from the shared literal `""` (size 1 with NUL, cap 1); arrays from
the shared `#[]`. Each charge function mirrors its production function's control flow and reads
positions from the production helpers, so no result is recomputed differently. Reuse: a callee's
exclusive `some (x, j)` cells are rebuilt in place by the caller (`map`, member pairs, `.ok`), and
`canon` + `List.reverse` rebuild the exclusive parse tree in place; only sorting allocates there
(`mergeSortTR₂`: one `Prod` per split of the exclusive input = m − 1 for m ≥ 1 members). -/

namespace Fvapi.Store.Cost

open Fvapi.Json

/-- `some x` / `.ok x` / one-field constructor: 16 B. -/
def box1 : Charge := ctor 1

/-- `Prod` / two-field constructor: 24 B. -/
def pair : Charge := ctor 2

/-- `Value.bool b` (`lean_alloc_ctor(1, 0, 1)`: 9 B aligned to 16). -/
def boolCtor : Charge := ⟨1, 0, 16⟩

/-- A string object of capacity `cap` (32 B header: rc/tag, size, capacity, length). -/
def stringObj (cap : Nat) : Charge := ⟨0, 1, 32 + cap⟩

/-- An object array of capacity `cap` (24 B header + one pointer per slot). -/
def arrayObj (cap : Nat) : Charge := ⟨0, 1, 24 + 8 * cap⟩

/-- A string buffer: bytes in use (incl. the NUL), capacity, exclusively owned. -/
structure Buf where
  size : Nat
  cap : Nat
  own : Bool

/-- The shared `""` literal every parsed string starts from. -/
def emptyBuf : Buf := ⟨1, 1, false⟩

/-- `lean_string_push` of a scalar of `u` UTF-8 bytes. -/
def push (buf : Buf) (u : Nat) : Charge × Buf :=
  if !buf.own then
    let cap := 2 * (buf.size + 5)
    (stringObj cap, ⟨buf.size + u, cap, true⟩)
  else if buf.cap < buf.size + 5 then
    let cap := buf.cap + buf.size + 5
    (stringObj cap, ⟨buf.size + u, cap, true⟩)
  else ({}, ⟨buf.size + u, buf.cap, true⟩)

/-- An object-array accumulator: size, capacity, exclusively owned. -/
structure Acc where
  size : Nat
  cap : Nat
  own : Bool

/-- The shared `#[]` every parsed container starts from. -/
def emptyAcc : Acc := ⟨0, 0, false⟩

/-- `lean_array_push`. -/
def arrayPush (acc : Acc) : Charge × Acc :=
  if acc.own then
    if acc.size < acc.cap then ({}, ⟨acc.size + 1, acc.cap, true⟩)
    else
      let cap := (acc.cap + 1) * 2
      (arrayObj cap, ⟨acc.size + 1, cap, true⟩)
  else
    let cap := if acc.cap < 2 * acc.size + 1 then (acc.cap + 1) * 2 else acc.cap
    (arrayObj cap, ⟨acc.size + 1, cap, true⟩)

/-- `hex4`: one `hexVal` per digit until the first miss; the last `some` becomes the result. -/
def hex4Charge (b : ByteArray) (i : Nat) : Charge :=
  go 0
where
  go (k : Nat) : Charge :=
    if _h : k < 4 then
      match b[i + k]? with
      | none => {}
      | some c =>
        match hexVal c with
        | some _ => box1 + go (k + 1)
        | none => {}
    else {}
  termination_by 4 - k

/-- `unicodeEscape`: the result `Prod` reuses `hex4`'s exclusive `some`; a high surrogate first
allocates the `instDecidableEqUInt8` closure (24 B) and a `some` per probed byte. -/
def unicodeEscapeCharge (b : ByteArray) (i : Nat) : Charge :=
  match hex4 b i with
  | none => hex4Charge b i
  | some n =>
    hex4Charge b i +
    if n < 0xD800 ∨ 0xDFFF < n then pair
    else if 0xDBFF < n then {}
    else
      let closure : Charge := ⟨0, 1, 24⟩
      let first : Charge := if i + 4 < b.size then box1 else {}
      if b[i + 4]? = some 0x5C then
        let second : Charge := if i + 5 < b.size then box1 else {}
        if b[i + 5]? = some 0x75 then
          closure + first + second + hex4Charge b (i + 6) +
            match hex4 b (i + 6) with
            | some lo => if 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF then pair else {}
            | none => {}
        else closure + first + second
      else closure + first

/-- `escape`: a fresh `some (ch, i + 1)` per short escape. -/
def escapeCharge (b : ByteArray) (i : Nat) : Charge :=
  match b[i]? with
  | some 0x22 | some 0x5C | some 0x2F | some 0x62 | some 0x66 | some 0x6E | some 0x72
  | some 0x74 => pair + box1
  | some 0x75 => unicodeEscapeCharge b (i + 1)
  | _ => {}

/-- `parseStr` from `i` with buffer `buf`: growth per pushed scalar, escapes' results, and the
final fresh `some (acc, i + 1)`. -/
def strCharge (b : ByteArray) (i : Nat) (buf : Buf) : Charge :=
  if h : i < b.size then
    let c := b[i]
    if c == 0x22 then pair + box1
    else if c == 0x5C then
      match he : escape b (i + 1) with
      | some (ch, j) =>
        have := escape_lt he
        let (grow, next) := push buf ch.utf8Size
        escapeCharge b (i + 1) + grow + strCharge b j next
      | none => escapeCharge b (i + 1)
    else if c < 0x20 then {}
    else
      match hd : b.utf8DecodeChar? i with
      | some ch =>
        have := ch.utf8Size_pos
        let (grow, next) := push buf ch.utf8Size
        grow + strCharge b (i + ch.utf8Size) next
      | none => {}
  else {}
termination_by b.size - i

/-- `literal`: per expected byte a `some` for `b[i]?` (when in bounds) + one for `some c`
(`Option` `==`); the final `some i`. -/
def literalCharge (b : ByteArray) (i : Nat) : List UInt8 → Charge
  | [] => box1
  | c :: cs =>
    if i < b.size then
      if b[i]? == some c then box1 + box1 + literalCharge b (i + 1) cs else box1 + box1
    else box1

/-- Digits `digits` reads (each computes `acc` + compares it with `maxInt`, the last one possibly
past it). -/
def digitsRead (b : ByteArray) (i : Nat) (acc : Nat) : Nat :=
  if h : i < b.size then
    let c := b[i]
    if 0x30 ≤ c ∧ c ≤ 0x39 then
      let acc := 10 * acc + (c - 0x30).toNat
      if acc ≤ maxInt then digitsRead b (i + 1) acc + 1 else 1
    else 0
  else 0
termination_by b.size - i

/-- `maxInt` compiles to `lean_cstr_to_nat("9007199254740991")` in `digits`' loop body: one GMP
parse per digit (`mpz_init_set_str`: 2 limbs from libc `malloc`, freed after the comparison). -/
def maxIntLiteral : Charge := ⟨0, 1, 16⟩

/-- `digits` (and so `parseInt`'s nonzero runs): one `maxInt` literal per digit read + the final
fresh `some (acc, i)`. -/
def digitsCharge (b : ByteArray) (i : Nat) (acc : Nat) : Charge :=
  times (digitsRead b i acc) maxIntLiteral + if (digits b i acc).isSome then pair + box1 else {}

/-- `Int.ofNat n` past `LEAN_MAX_SMALL_INT` (2^31 - 1): `lean_big_size_t_to_int` = `mpz(uint64)`
(two `mpz_init_set_ui` limbs, `mpz_add` widening to 2 limbs, + `mpz_mul_2exp`'s widening when
n ≥ 2^32; libc) + `alloc_mpz` (24 B `mpz_object`, ctor path, + its copy's limb). -/
def ofNatCharge (n : Nat) : Charge :=
  if n ≤ 2147483647 then {} else if n < 4294967296 then ⟨1, 4, 64⟩ else ⟨1, 5, 80⟩

/-- `Int.neg` of a big integer (`lean_int_big_neg`): the negated copy's limb; + a fresh
`mpz_object` + its copy's limb unless the result is the scalar -2^31. -/
def negCharge (n : Nat) : Charge :=
  if n ≤ 2147483647 then {} else if n = 2147483648 then ⟨0, 1, 8⟩ else ⟨1, 2, 40⟩

/-- The integer a nonzero run converts (`Int.ofNat`, then `Int.neg` when negative). -/
def runIntCharge (b : ByteArray) (i : Nat) (negative : Bool) : Charge :=
  match digits b i 0 with
  | some (n, _) => ofNatCharge n + if negative then negCharge n else {}
  | none => {}

/-- `parseInt`: `0` → fresh `some (0, i + 1)`; otherwise `digits`' result rebuilt in place. -/
def intCharge (b : ByteArray) (i : Nat) : Charge :=
  match b[i]? with
  | some 0x30 => pair + box1
  | some 0x2D =>
    match b[i + 1]? with
    | some d => if 0x31 ≤ d ∧ d ≤ 0x39 then
        digitsCharge b (i + 1) 0 + runIntCharge b (i + 1) true else {}
    | none => {}
  | some d => if 0x31 ≤ d ∧ d ≤ 0x39 then digitsCharge b i 0 + runIntCharge b i false else {}
  | none => {}

/-- The `some` a `b[j]? == some x` test allocates when `j` is in bounds. -/
def probeCharge (b : ByteArray) (j : Nat) : Charge := if j < b.size then box1 else {}

mutual
/-- `parseValue`. -/
def valueCharge (b : ByteArray) (fuel i : Nat) : Charge :=
  match fuel with
  | 0 => {}
  | fuel + 1 =>
    match b[i]? with
    | some 0x6E =>
      literalCharge b (i + 1) [0x75, 0x6C, 0x6C] +
        if (Fvapi.Json.literal b (i + 1) [0x75, 0x6C, 0x6C]).isSome then pair else {}
    | some 0x74 =>
      literalCharge b (i + 1) [0x72, 0x75, 0x65] +
        if (Fvapi.Json.literal b (i + 1) [0x72, 0x75, 0x65]).isSome then boolCtor + pair else {}
    | some 0x66 =>
      literalCharge b (i + 1) [0x61, 0x6C, 0x73, 0x65] +
        if (Fvapi.Json.literal b (i + 1) [0x61, 0x6C, 0x73, 0x65]).isSome then boolCtor + pair
        else {}
    | some 0x22 =>
      strCharge b (i + 1) emptyBuf + if (parseStr b (i + 1) "").isSome then box1 else {}
    | some 0x5B =>
      let j := skipWs b (i + 1)
      probeCharge b j +
        if b[j]? == some 0x5D then pair + box1 else elemsCharge b fuel j emptyAcc
    | some 0x7B =>
      let j := skipWs b (i + 1)
      probeCharge b j +
        if b[j]? == some 0x7D then pair + box1 else membersCharge b fuel j emptyAcc
    | some _ => intCharge b i + if (parseInt b i).isSome then box1 else {}
    | none => {}

/-- `parseElems`: the closing element's result cells become `some (.arr …, k + 1)`. -/
def elemsCharge (b : ByteArray) (fuel i : Nat) (acc : Acc) : Charge :=
  match fuel with
  | 0 => {}
  | fuel + 1 =>
    valueCharge b fuel i +
    match parseValue b fuel i with
    | none => {}
    | some (_, j) =>
      let k := skipWs b j
      let (grow, next) := arrayPush acc
      match b[k]? with
      | some 0x2C => grow + elemsCharge b fuel (skipWs b (k + 1)) next
      | some 0x5D => grow + times next.size cell + box1
      | _ => {}

/-- `parseMembers`: the key's `some` cell holds the `:` probe, the value's `Prod` becomes the
member pair; the closing member adds `Value.obj` + a fresh `Prod`. -/
def membersCharge (b : ByteArray) (fuel i : Nat) (acc : Acc) : Charge :=
  match fuel with
  | 0 => {}
  | fuel + 1 =>
    probeCharge b i +
    if b[i]? != some 0x22 then {}
    else
      strCharge b (i + 1) emptyBuf +
      match parseStr b (i + 1) "" with
      | none => {}
      | some (_, j) =>
        let k := skipWs b j
        if b[k]? != some 0x3A then {}
        else
          valueCharge b fuel (skipWs b (k + 1)) +
          match parseValue b fuel (skipWs b (k + 1)) with
          | none => {}
          | some (_, m) =>
            let n := skipWs b m
            let (grow, next) := arrayPush acc
            match b[n]? with
            | some 0x2C => grow + membersCharge b fuel (skipWs b (n + 1)) next
            | some 0x7D => grow + times next.size cell + box1 + pair
            | _ => {}
end

/-- `mergeSortTR₂` over an exclusive list of `m` elements: one `Prod` per split. -/
def sortCharge (m : Nat) : Charge := times (m - 1) pair

mutual
/-- `hasDupKey`: per object the `mapTR` key list (m cells) + its sort. -/
def dupCharge : Value → Charge
  | .arr xs => dupListCharge xs
  | .obj ms => times ms.length cell + sortCharge ms.length + dupMembersCharge ms
  | _ => {}
def dupListCharge : List Value → Charge
  | [] => {}
  | v :: vs => dupCharge v + dupListCharge vs
def dupMembersCharge : List (String × Value) → Charge
  | [] => {}
  | (_, v) :: ms => dupCharge v + dupMembersCharge ms
end

mutual
/-- `canon` over the exclusive parse tree: in place but for each object's member sort; an empty
container is parseValue's shared closed `.arr []` / `.obj []`, so canon rebuilds it fresh. -/
def canonCharge : Value → Charge
  | .arr [] => box1
  | .arr xs => canonListCharge xs
  | .obj [] => box1
  | .obj ms => canonMembersCharge ms + sortCharge ms.length
  | _ => {}
def canonListCharge : List Value → Charge
  | [] => {}
  | v :: vs => canonCharge v + canonListCharge vs
def canonMembersCharge : List (String × Value) → Charge
  | [] => {}
  | (_, v) :: ms => canonCharge v + canonMembersCharge ms
end

/-- `decode`: errors are closed constants; `.ok` reuses the parse result's `some`. -/
def decodeCharge (b : ByteArray) : Charge :=
  if maxDepth < scanDepth b then {}
  else
    valueCharge b (2 * b.size + 2) (skipWs b 0) +
    match parseValue b (2 * b.size + 2) (skipWs b 0) with
    | some (v, j) =>
      if skipWs b j != b.size || !stringsFit v then {}
      else if hasDupKey v then dupCharge v
      else dupCharge v + canonCharge v
    | none => {}

end Fvapi.Store.Cost
