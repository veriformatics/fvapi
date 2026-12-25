import FvapiSpec.Store.Schema

/-! P22 index keys (reviewed spec): key atoms + strict comparator shared by the index views and
the E-A56 P21 local chunk rule. -/
namespace FvapiSpec.Store

open Fvapi.Json

inductive KeyAtom where
  | absent | text (value : String) | number (value : Nat)
  deriving Repr, DecidableEq

def AtomLess : KeyAtom → KeyAtom → Prop
  | .absent, .text _ => True
  | .text a, .text b => a < b
  | .number a, .number b => a < b
  | _, _ => False

def KeyLess : List KeyAtom → List KeyAtom → Prop
  | [], _ :: _ => True
  | a :: as, b :: bs => AtomLess a b ∨ (a = b ∧ KeyLess as bs)
  | _, _ => False

def optionAtom : Option String → KeyAtom
  | none => .absent | some s => .text s

/-- A string member as a key atom: absent unless present as a string. -/
def textAtom (v : Value) (name : String) : KeyAtom :=
  match member v name with
  | some (.str s) => .text s
  | _ => .absent

/-- The P22 key of a serialized index item of index `name` (E-A56 P21: the local chunk rule
compares keys, not items or their JSON spelling; the index views' `indexKey` on decoded items). -/
def itemKeyOf (name : String) (item : Value) : List KeyAtom :=
  let entry := (member item "entry").getD .null
  let entryKey := [KeyAtom.text (textAt entry "id"), .number (numberAt entry "revision")]
  if name = "entries" then entryKey
  else if name = "entry-heads" then [.text (textAt entry "id")]
  else if name = "spec" then .text (textAt item "spec_id") :: entryKey
  else if name = "digest" then .text (textAt item "statement_digest") :: entryKey
  else if name = "subject" then .text (textAt item "artifact_sha256") :: entryKey
  else if name = "rows" then [.text (textAt item "caller_id"), .text (textAt item "id")]
  else if name = "open-miss" then
    let keys := (member item "keys").getD .null
    [.text (textAt item "caller_id"), textAtom keys "spec_id", textAtom keys "artifact_sha256",
      textAtom keys "statement_digest"]
  else [.text (textAt item "caller_id"), .text (textAt item "key")]

/-- Adjacent keys strictly increase (E-A56 P21 within one chunk). -/
def KeysAscending : List (List KeyAtom) → Prop
  | a :: b :: rest => KeyLess a b ∧ KeysAscending (b :: rest)
  | _ => True

end FvapiSpec.Store
