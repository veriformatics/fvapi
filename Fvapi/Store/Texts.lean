import Fvapi.Json.Texts
import Fvapi.Store.Candidates
import Fvapi.Store.Model
import Std.Data.HashMap

/-! One copy of a text (cost close C5). Each decode makes its own copies of digests, member names +
words that the store holds already: in the key of an object, in a constant of the program. What is
kept of a record takes the held copy in their place, the same text either way: every function here
that returns what it is given is the identity (`FvapiProof.Store.Texts`). -/
namespace Fvapi.Store

open Fvapi.Json

/-- Where a text is found that is held already. -/
abbrev Texts := String → Option String

def Texts.share (texts : Texts) (text : String) : String :=
  match texts text with
  | some held => if held = text then held else text
  | none => text

mutual
private def wordsOf : Schema → List String
  | .scalar (.literal word) => [word]
  | .scalar _ => []
  | .array _ _ item => wordsOf item
  | .record fields => fieldWords fields
  | .union branches => branchWords branches
  | .object => []

private def fieldWords : List Field → List String
  | [] => []
  | (name, _, schema) :: fields => name :: wordsOf schema ++ fieldWords fields

private def branchWords : List Schema → List String
  | [] => []
  | branch :: branches => wordsOf branch ++ branchWords branches
end

/-- The member names + literal words of stored records. -/
private def words : Std.HashMap String String :=
  (kinds.flatMap fun kind => wordsOf (envelopeSchema (payloadSchema kind))).foldl
    (fun words word => words.insertIfNew word word) {}

/-- A digest as the key of its object has it, a word of the schemas as the program has it, `own`. A
text of a digest's length is looked for among the keys alone. -/
def CandidateData.texts (data : CandidateData) (own : Option String := none) : Texts := fun text =>
  if text.utf8ByteSize = 64 then data.heldDigest text
  else if own.any (· = text) then own
  else words[text]?

def Texts.shareActor (texts : Texts) (actor : Actor) : Actor := {
  caller := texts.share actor.caller
  principal := texts.share actor.principal
  credential := texts.share actor.credential
  scope := ⟨⟨texts.share actor.scope.digest.hex⟩, actor.scope.bytes⟩
  policy := ⟨⟨texts.share actor.policy.digest.hex⟩, actor.policy.bytes⟩ }

/-- `held` in place of an equal `value`. -/
@[inline] private def same {α : Type} [DecidableEq α] (held value : α) : α :=
  if held = value then held else value

/-- Requests follow each other under one credential: the last audit's actor, or its parts, where
they are the same. -/
def State.heldActor (state : State) (actor : Actor) : Actor :=
  match state.audits.newest.head? with
  | none => actor
  | some audit =>
    let held := audit.context.actor
    if held = actor then held else {
      caller := same held.caller actor.caller
      principal := same held.principal actor.principal
      credential := same held.credential actor.credential
      scope := same held.scope actor.scope
      policy := same held.policy actor.policy }

end Fvapi.Store
