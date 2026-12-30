import Fvapi.Store.Snapshot

namespace Fvapi.Store

open Fvapi.Json

def UsageFits (p : Limits) (used add : Usage) : Prop :=
  used.commands + add.commands ≤ p.queueCommands ∧
  used.retainedBytes + add.retainedBytes ≤ p.queueRetainedBytes ∧
  used.replyBytes + add.replyBytes ≤ p.queueReplyBytes ∧
  used.cursorCount + add.cursorCount ≤ p.cursorHandles ∧
  used.cursorBytes + add.cursorBytes ≤ p.cursorBytes ∧
  used.pinnedBytes + add.pinnedBytes ≤ p.pinnedBytes

def Exhausted (p : Limits) (used add : Usage) : Resource → Prop
  | .commands => p.queueCommands < used.commands + add.commands
  | .retainedBytes => p.queueRetainedBytes < used.retainedBytes + add.retainedBytes
  | .replyBytes => p.queueReplyBytes < used.replyBytes + add.replyBytes
  | .cursorHandles => p.cursorHandles < used.cursorCount + add.cursorCount
  | .cursorBytes => p.cursorBytes < used.cursorBytes + add.cursorBytes
  | .pinnedBytes => p.pinnedBytes < used.pinnedBytes + add.pinnedBytes

def resourceOrder : Resource → Nat
  | .commands => 0 | .retainedBytes => 1 | .replyBytes => 2
  | .cursorHandles => 3 | .cursorBytes => 4 | .pinnedBytes => 5

def allocateCursorTrace (limits : Limits) (table : List Cursor) (now : Nat)
    (context : CursorContext) (position retainedBytes pinnedBytes : Nat)
    (entropy : List Entropy) : Except PinError Cursor × List Entropy :=
  if ¬ context.Valid ∨ maxNumber < position then (.error .invalid, entropy)
  else if maxNumber < now + limits.cursorLifetime then (.error .overflow, entropy)
  else match reserve limits (cursorUsage table) ⟨0, 0, 0, 1, retainedBytes, pinnedBytes⟩ with
  | .error resource => (.error (.busy resource), entropy)
  | .ok _ =>
    let (allocation, remaining) := allocate (table.map Cursor.handle) 8 entropy
    let result := match allocation with
      | .error .entropyUnavailable => .error PinError.entropyUnavailable
      | .error .collisionExhausted => .error .collisionExhausted
      | .ok handle => .ok (Cursor.mk handle context position (now + limits.cursorLifetime)
          retainedBytes pinnedBytes)
    (result, remaining)

def allocateCursor (limits : Limits) (table : List Cursor) (now : Nat)
    (context : CursorContext) (position retainedBytes pinnedBytes : Nat)
    (entropy : List Entropy) : Except PinError (Cursor × List Entropy) :=
  let (result, remaining) := allocateCursorTrace limits table now context position
    retainedBytes pinnedBytes entropy
  result.map fun cursor => (cursor, remaining)

end Fvapi.Store
