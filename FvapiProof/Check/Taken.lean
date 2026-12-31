import FvapiProof.Check.Submits
import FvapiProof.Store.A5Basis
import FvapiSelf.Check

/-! The store takes what a check gives it (contract `docs/contracts/U10-check.md` H6): over the root
that such a command was made for, no guard of the reviewed store speaks against it. -/
namespace FvapiProof.Check

open Fvapi.Check
open Fvapi.Json (Value)
open Fvapi.Store (SealedRoot)
open Fvapi.Store.Session (Source)
open FvapiSpec.Check
open FvapiSpec.Store hiding Event
open FvapiSpec.Store.Formats (Convert.hash Convert.kind HashShape)
open FvapiSpec.StoreModel (toBytes toState)
open FvapiSpec.StoreServe (actorAt blobAt)
open FvapiProof.Lookup.Forms
open FvapiProof.Lookup.Record (blob_valid entry_kept number_back number_kept route_named sent
  token_kept)
open FvapiProof.Store (ReadRoot.stood ReadRoot.represented)

variable {hash : Fvapi.Store.Hash} {ask : Ask}

/-! ## The place that a state's own basis names -/

private theorem groups_last : ∀ all : List Nat, (generationGroups all).getLast? = all.getLast?
  | [] => rfl
  | head :: rest => by
    have ih := groups_last rest
    show (if (generationGroups rest).head? = some head then generationGroups rest
      else head :: generationGroups rest).getLast? = _
    rw [List.getLast?_cons, ← ih]
    split
    · rename_i same
      cases is : generationGroups rest with
      | nil => rw [is] at same; cases same
      | cons first more => rw [List.getLast?_cons]; rfl
    · exact List.getLast?_cons

private theorem groups_have : ∀ all : List Nat, ∀ each ∈ all, each ∈ generationGroups all
  | head :: rest, each, inside => by
    show each ∈ if (generationGroups rest).head? = some head then generationGroups rest
      else head :: generationGroups rest
    rcases List.mem_cons.mp inside with rfl | inside
    · split
      · rename_i same
        exact List.mem_of_mem_head? same
      · exact List.mem_cons_self
    · have there := groups_have rest each inside
      split
      · exact there
      · exact List.mem_cons_of_mem _ there

/-- A state that is committed is itself a place that a command may be decided at. -/
theorem own_valid {state : State} (committed : CommittedState state) :
    (own state).ValidAt state ∧
      state.generation = prefixGeneration state state.counters.operation := by
  obtain ⟨valid, groups⟩ := committed
  obtain ⟨_, _, _, families, _, operation, _, _, _, catalog⟩ := valid.2.2.1
  have whole : state.authority.take state.counters.operation = state.authority := by
    rw [operation, List.take_length]
  have below : ∀ event ∈ state.authority, 1 ≤ event.generation ∧
      event.generation ≤ state.generation := fun event inside => by
    have there := groups_have _ _
      (List.mem_map_of_mem (f := FvapiSpec.Store.Event.generation) inside)
    rw [groups, List.mem_range'_1] at there
    omega
  have last : prefixGeneration state state.counters.operation = state.generation := by
    rw [prefixGeneration, whole, ← List.getLast?_map, ← groups_last, groups, List.getLast?_range']
    split
    · simp [*]
    · simp only [Option.getD_some]
      omega
  have boundary : generationBoundary state state.generation = state.counters.operation := by
    rw [generationBoundary, operation, FvapiProof.Store.A5Basis.takeWhile_all fun event inside =>
      decide_eq_true (below event inside).2]
  have count : catalogAtPrefix state state.counters.operation = state.counters.catalog := by
    have family := congrArg List.length (families 0 (by decide))
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
      FvapiProof.Store.A5Basis.refs_count] at family
    rw [catalogAtPrefix, whole, catalog, family]
    congr 1
    funext reference
    cases reference <;> rfl
  refine ⟨⟨rfl, rfl, Nat.le_refl _, valid.2.1, count.symm, ?_⟩, last.symm⟩
  by_cases none_ : state.generation = 0
  · refine .inl ⟨none_, ?_⟩
    show state.counters.operation = 0
    rw [operation, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro event inside
    have := below event inside
    omega
  · exact .inr (.inl ⟨Nat.pos_of_ne_zero none_, Nat.le_refl _, boundary.symm, last⟩)

/-! ## The request as it is on record -/

/-- What the record of a check's request says, with who asks + when. -/
structure Said (hash : Fvapi.Store.Hash) (ask : Ask) (content : Value) : Prop where
  valid : (contextOf ask content).Valid "check"
  bound : (contextOf ask content).CallerBound
  sha256 : textAt (field content "body") "sha256" = (hash ask.input).hex
  bytes : numberAt (field content "body") "bytes" = ask.input.size

theorem content_held (shape : HashShape hash) (proper : Proper hash ask) {sources : List Source}
    (all : ∀ source ∈ ask.sources, source ∈ sources)
    {load : Kind → Value → Except DecisionError Value} (held : Held hash sources load) :
    ∃ content, load .requestContent (field ask.context "content") = .ok content ∧
      Said hash ask content := by
  have context := (proper_context shape proper).1
  obtain ⟨founder, captures, query, now, fine, time, few, small, content, bytes, is, sources_⟩ :=
    proper.record
  have short : ask.input.size ≤ maxNumber := Nat.le_trans proper.input (by decide)
  have caller := Serve.token_of fine.1 (by decide) (by decide)
  let names := ["caller_id", "route", "body_mode", "captures", "query", "body"]
  let payload : Value := jsonObject [("caller_id", .str founder.caller), ("route", .str "check"),
    ("body_mode", .str "bytes"), ("captures", FvapiSpec.Serve.blob hash captures),
    ("query", FvapiSpec.Serve.blob hash query), ("body", FvapiSpec.Serve.blob hash ask.input)]
  have body : field payload "body" = FvapiSpec.Serve.blob hash ask.input := by
    rw [field, at_json]
    rfl
  have sha256 : textAt (field payload "body") "sha256" = (hash ask.input).hex := by
    rw [body, FvapiSpec.Serve.blob, blobValue, textAt, at_json]
    rfl
  have size : numberAt (field payload "body") "bytes" = ask.input.size := by
    rw [body, FvapiSpec.Serve.blob, blobValue, numberAt, at_json]
    rfl
  have mode : textAt payload "body_mode" = "bytes" := by rw [textAt, at_json]; rfl
  have route : textAt payload "route" = "check" := by rw [textAt, at_json]; rfl
  have admissible : PayloadAdmissible .requestContent payload := by
    refine ⟨object_denotes names names rfl rfl (by decide) (by decide) <|
      with_field ((at_json _ _).trans rfl) caller <|
      with_field ((at_json _ _).trans rfl) (route_named (by decide)) <|
      with_field ((at_json _ _).trans rfl)
        (show Denotes (enumeration ["none", "json", "bytes"]) (.str "bytes") from
          .inr (.inr (.inl rfl))) <|
      with_field ((at_json _ _).trans rfl) (Serve.blob_good shape few) <|
      with_field ((at_json _ _).trans rfl) (Serve.blob_good shape small) <|
      with_field ((at_json _ _).trans rfl) (Serve.blob_good shape short) trivial, ?_, ?_, ?_⟩
    · rw [mode, route]
      rfl
    · rw [mode]
      exact fun none_ => absurd none_ (by decide)
    · rw [size]
      exact fun _ => proper.input
  have fits : Fits 31 payload := by
    refine object_fits names rfl (by decide) (by decide) fun given inside => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fits_str (Nat.le_trans caller.1.2 (by decide))
    · exact fits_str (by decide)
    · exact fits_str (by decide)
    · exact Serve.blob_fits shape few
    · exact Serve.blob_fits shape small
    · exact Serve.blob_fits shape short
  have encoded := record_encoded admissible trivial fits
  rw [← bytes] at encoded
  have loaded := held _ (all _ (by rw [sources_]; simp)) .requestContent content payload rfl encoded
  have content_ : field ask.context "content" =
      refValue ⟨.requestContent, ⟨(hash content).hex⟩, content.size⟩ := by
    rw [is, field, at_json]
    rfl
  have actor : textAt (field ask.context "actor") "caller_id" = founder.caller := by
    rw [is, field, at_json]
    simp only [List.find?_cons, Option.map_some, Option.getD_some, beq_self_eq_true]
    rw [textAt, at_json]
    rfl
  have own := sent context
  refine ⟨payload, by rw [content_]; exact loaded, ⟨⟨?_, blob_valid own.scope,
    blob_valid own.policy⟩, number_kept own.received, admissible, route⟩, ?_, sha256, size⟩
  · intro name inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact token_kept own.caller
    · exact token_kept own.principal
    · exact token_kept own.credential
  · show textAt payload "caller_id" = textAt (field ask.context "actor") "caller_id"
    rw [actor, textAt, at_json]
    rfl

/-! ## What the writer looks at -/

private theorem text_copied {value actor : Value} {name : String}
    (is : member value name = some (field actor name)) : textAt value name = textAt actor name := by
  simp only [textAt, is, field]
  cases member actor name <;> rfl

/-- An offer names the one who asks as the request's record does. -/
theorem offer_actor {context admission : Value} {entry : Entry} {audit : AnyRecordRef}
    {more : List Value} : ActorMatches (actorAt (field context "actor"))
      (FvapiSpec.Lookup.offer context entry admission audit more) := by
  have copied {name : String} (is : member (FvapiSpec.Lookup.offer context entry admission audit
      more) name = some (field (field context "actor") name)) :
      field (FvapiSpec.Lookup.offer context entry admission audit more) name =
        field (field context "actor") name := by rw [field, is]; rfl
  refine ⟨text_copied ((at_json _ _).trans rfl), text_copied ((at_json _ _).trans rfl),
    text_copied ((at_json _ _).trans rfl), ?_, ?_⟩
  · rw [copied (name := "scope") ((at_json _ _).trans rfl)]
    exact ⟨rfl, rfl⟩
  · rw [copied (name := "policy") ((at_json _ _).trans rfl)]
    exact ⟨rfl, rfl⟩

theorem blob_matches (bytes : ByteArray) :
    BlobMatches (FvapiSpec.Serve.blob hash bytes) (ref hash bytes) := by
  constructor
  · rw [FvapiSpec.Serve.blob, blobValue, textAt, at_json]
    rfl
  · rw [FvapiSpec.Serve.blob, blobValue, numberAt, at_json]
    rfl

private theorem refusal_allowed {why : Fvapi.Wire.Failure} (lacks : Lacks why) :
    AuditAllowed "check" (refusal why).1 (refusal why).2 ∧ (refusal why).1 ∈ [404, 409] := by
  unfold AuditAllowed
  rcases lacks with rfl | rfl | rfl <;> decide

private theorem checked : "check" ∈ ["check", "claim", "release", "decline", "resolve"] := by decide

private theorem entry_written (identity : EntryId) : entryValue identity =
    .obj [("id", .str identity.id), ("revision", .int identity.revision)] := by
  unfold entryValue jsonObject
  rw [List.mergeSort_of_pairwise]
  simp

theorem taken : FvapiSelf.Check.Taken := by
  intro hash dir limits engine budget ask before root sources command told load address now tape
    ground shown proper seen submits held received small
  have shape := ground.digest
  have rep := ReadRoot.represented (ReadRoot.stood ground shown) ground.limits
  have committed := rep.2.1
  obtain ⟨own_, prefix_⟩ := own_valid committed
  cases submits with
  | refusal meets _ stands =>
    obtain ⟨content, loaded, said⟩ := content_held shape proper (fun _ => id) held
    obtain ⟨allowed, among⟩ := refusal_allowed (meets_lacks meets)
    refine ⟨_, stands.2 load address content loaded nofun, fun error fails => ?_⟩
    cases fails with
    | invalid bad =>
      refine absurd bad (not_or.mpr ⟨not_not_intro ⟨said.valid, allowed, among, checked, small⟩,
        not_not_intro trivial⟩)
    | binding bad => exact absurd said.bound bad
    | basis bad => exact absurd ⟨own_, rfl, rfl, prefix_⟩ bad
    | owner bad => exact absurd trivial bad
    | entropy _ => exact Nat.le_refl _
    | collision _ => exact Nat.le_refl _
    | overflow _ _ _ => exact Nat.le_succ _
    | missingLookup is | missingCheck is | missingRow is | missingAdmissionRow is | rowCAS is
    | entryCAS is | admissionRowCAS is | duplicateEntry is | entryExhausted is
    | duplicateReceipt is | intent is => cases is
  | @answer entry made other receipt offered _ meets brought _ offers stands =>
    obtain ⟨content, loaded, said⟩ := content_held shape proper
      (fun _ inside => List.mem_append_left _ (List.mem_append_left _ inside)) held
    obtain ⟨audit, admission, -, -, is, encoded, issuance⟩ := offers
    have given := held (.record .deliveryReceipt receipt)
      (List.mem_append_right _ (List.mem_singleton_self _)) .deliveryReceipt receipt offered rfl
      encoded
    obtain ⟨_, _, tried, _, _, _, short, known⟩ := brought
    obtain ⟨entry_, among, there, spec⟩ : entryAt (toState root.state) entry.identity = some entry ∧
        entry ∈ (toState root.state).entries ∧ (member entry.payload "checker").isSome ∧
          textAt (checker entry) "spec_id" = ask.spec := by
      cases meets with
      | found among _ _ there spec =>
        exact ⟨(Lookup.Catalog.entry_at_iff rep.2.1.1).mpr ⟨among, rfl⟩, among, there, spec⟩
    obtain ⟨id, -⟩ := entry_kept rep among
    have admissible : PayloadAdmissible .deliveryReceipt offered := encoded.choose_spec.2.2.2
    have output : (ref hash (text made.output)).Valid :=
      ⟨shape _ (Nat.le_trans short (by decide)), Nat.le_trans short (by decide)⟩
    refine ⟨_, stands.2 load address content loaded fun receipt' same => ?_, fun error fails => ?_⟩
    · cases same
      rw [issuance, show (toBytes receipt).length = receipt.size from
        (FvapiProof.Bytes.size_toList receipt).symm]
      exact given
    cases fails with
    | invalid bad =>
      refine absurd bad (not_or.mpr ⟨not_not_intro ⟨said.valid, id, proper.spec,
        ⟨shape _ (Nat.le_trans proper.input (by decide)), Nat.le_trans proper.input (by decide)⟩,
        proper.input, output, admissible, small, ?_⟩, not_not_intro received⟩)
      show match verification hash made.known with | .certificate ref => ref.Valid | _ => True
      cases same : made.known with
      | certificate sha256 =>
        have small := known_small known sha256 same
        exact ⟨shape _ small, small⟩
      | compiled | failed => trivial
    | binding bad =>
      have only {other : Entry} (at_ : other ∈ entryAt (toState root.state) entry.identity) :
          other = entry := Option.some.inj (at_.symm.trans entry_)
      refine absurd ⟨said.bound, is ▸ offer_actor, fun other at_ => ?_, ?_, said.sha256, said.bytes,
        fun other at_ => ?_⟩ bad
      · cases only at_
        have offered_ : arrayAt offered "offered" = field entry.payload "archive" ::
            (certificate made.known).map (FvapiSpec.Serve.blob hash) := by
          rw [is, FvapiSpec.Lookup.offer, arrayAt, at_json]
          rfl
        show match verification hash made.known with
          | .certificate certificate => ∃ value,
              arrayAt offered "offered" = [field entry.payload "archive", value] ∧
              BlobMatches value certificate
          | _ => arrayAt offered "offered" = [field entry.payload "archive"]
        rw [offered_]
        cases made.known with
        | certificate sha256 => exact ⟨_, rfl, blob_matches _⟩
        | compiled | failed => rfl
      · show field offered "entry" = _
        rw [is, FvapiSpec.Lookup.offer, field, at_json]
        exact entry_written _
      · cases only at_
        exact ⟨there, spec⟩
    | basis bad => exact absurd ⟨own_, rfl, rfl⟩ bad
    | missingCheck same none_ =>
      cases same
      rw [show entryAt (toState root.state) entry.identity = none from none_] at entry_
      cases entry_
    | owner bad => exact absurd trivial bad
    | entropy _ => exact Nat.le_refl _
    | collision _ => exact Nat.le_refl _
    | overflow _ _ _ => exact Nat.le_succ _
    | missingLookup is | missingRow is | missingAdmissionRow is | rowCAS is | entryCAS is
    | admissionRowCAS is | duplicateEntry is | entryExhausted is | duplicateReceipt is
    | intent is => cases is

end FvapiProof.Check
