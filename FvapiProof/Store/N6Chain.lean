import FvapiProof.Store.N6Index
import FvapiProof.Store.StartupSound
import FvapiProof.Store.SurfacePrivate
import Fvapi.Store.Prepare
import Fvapi.Store.Apply
import FvapiRef.Store.GraphBy

open private Fvapi.Store.attemptHead Fvapi.Store.attemptHeadIdx from FvapiRef.Store.Prepare
open private Fvapi.Store.propose Fvapi.Store.typedProposal from FvapiRef.Store.Apply

/-! Store walks SW-N6a: the oracle chain at the frozen oracle = the frozen chain; with exact
indexes the indexed construction checker and preparation = the frozen ones on every state that
extends the batch base; proposals extend their state. -/
namespace FvapiProof.Store.N6Chain

open Fvapi.Store FvapiProof.Store.N6Index

/-! ### The chain at the frozen oracle -/

theorem blockGenerationBy_frozen (state : State) (world : World) (stream : Stream)
    (block : Block) :
    blockGenerationBy (expectedStreamGeneration state) world stream block =
      blockGeneration state world stream block := rfl

theorem historyHeadBy_frozen (state : State) (world : World) (head : Fvapi.Json.Value)
    (stream : Stream) :
    historyHeadBy (expectedStreamGeneration state) world head stream =
      historyHead? state world head stream := rfl

theorem historyItemsBy_frozen (state : State) (world : World) (head : Fvapi.Json.Value)
    (stream : Stream) :
    historyItemsBy (expectedStreamGeneration state) world head stream =
      historyItems? state world head stream := rfl

theorem meaningBy_frozen (state : State) (address : AddressMap) (world : World)
    (logical : LogicalRef) (ref : AnyRecordRef) (payload : Fvapi.Json.Value) :
    meaningBy (expectedStreamGeneration state) state address world logical ref payload =
      meaning state address world logical ref payload := by
  cases logical with
  | row caller id revision =>
    simp only [meaningBy, meaning, historyItemsBy_frozen]
    rfl
  | _ => rfl

theorem crossRecordBy_frozen (hash : Hash) (state : State) (world : World) (kind : Kind)
    (payload : Fvapi.Json.Value) :
    crossRecordBy (expectedStreamGeneration state) hash state world kind payload =
      crossRecord hash state world kind payload := by
  cases kind
  case admissionReceipt =>
    simp only [crossRecordBy, crossRecord, historyItemsBy_frozen]
    rfl
  all_goals rfl

theorem recordCrossValidBy_frozen (hash : Hash) (state : State) (world : World) :
    recordCrossValidBy (expectedStreamGeneration state) hash state world =
      recordCrossValid hash state world := by
  funext entry
  simp only [recordCrossValidBy, recordCrossValid, crossRecordBy_frozen]
  rfl

theorem logicalMeaningBy_frozen (state : State) (address : AddressMap) (world : World) :
    logicalMeaningBy (expectedStreamGeneration state) state address world =
      logicalMeaning state address world := by
  funext logical
  simp only [logicalMeaningBy, logicalMeaning, meaningBy_frozen]
  rfl

theorem constructionValidBy_frozen (hash : Hash) (input : CheckedInput) (proposal : State)
    (cache : ReadCache) :
    constructionValidBy (expectedStreamGeneration proposal) hash input proposal cache =
      constructionValid hash input proposal cache := by
  apply Bool.eq_iff_iff.mpr
  rw [constructionValid_iff]
  unfold constructionValidBy ConstructionValid
  cases (visitList hash (cacheSource cache) [] (candidateRoots input proposal)).1 with
  | error _ => simp
  | ok reachable =>
    simp only [crossRecordBy_frozen, logicalMeaningBy_frozen, recordCrossValidBy_frozen,
      Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- With exact committed indexes, the driver's construction checker = `constructionValid` on any
proposal extending the batch base. -/
theorem constructionValidIdx_eq {gens : GenIndex} {rows : RowIndex} {base proposal : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (grown : Extends base proposal) (hash : Hash) (input : CheckedInput) (cache : ReadCache) :
    constructionValidIdx gens rows base hash input proposal cache =
      constructionValid hash input proposal cache := by
  have oracle : expectedStreamGenerationIdx gens rows base proposal =
      expectedStreamGeneration proposal :=
    funext fun stream => funext fun position =>
      expectedStreamGenerationIdx_eq genExact rowExact grown stream position
  unfold constructionValidIdx
  rw [oracle, constructionValidBy_frozen]

/-! ### Proposals extend their state -/

theorem extend_extends (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    Extends s (extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors) := by
  constructor
  · simp only [extend, FvapiProof.Store.Hist.toList_pushMany]
    exact List.prefix_append _ _
  · simp only [extend, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
    exact List.prefix_append _ _

theorem propose_extends {s : State} {c : Command} {facts : Facts} {ids : Selection}
    {next : State} {r : Result} (ok : Fvapi.Store.propose s c facts ids = .ok (next, r)) :
    Extends s next := by
  simp only [Fvapi.Store.propose] at ok
  repeat' (first
    | split at ok
    | (obtain ⟨_, -, ok⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ok))
  all_goals (try simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok)
  all_goals (try obtain ⟨rfl, -⟩ := ok)
  all_goals first
    | exact extends_refl _
    | exact extend_extends ..
    | (split <;> first | exact extends_refl _ | exact extend_extends ..)
    | cases ok

/-- Every typed proposal (accepted or rejected) extends its state. -/
theorem typedProposal_extends (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) : Extends state (Fvapi.Store.typedProposal policy state command facts).1 := by
  simp only [Fvapi.Store.typedProposal, Id.run]
  repeat' split
  all_goals first
    | exact extends_refl _
    | exact propose_extends ‹Fvapi.Store.propose _ _ _ _ = Except.ok _›
    | trace_state

/-! ### Preparation -/

theorem attemptHeadIdx_eq {gens : GenIndex} {rows : RowIndex} {base before next : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (grownBefore : Extends base before) (grownNext : Extends base next) (founder : String)
    (hash : Hash) (data : CandidateData) (row : Row) :
    Fvapi.Store.attemptHeadIdx gens rows base founder hash before next data row =
      Fvapi.Store.attemptHead historyHead? founder hash before next data row := by
  have oracle : expectedStreamGenerationIdx gens rows base before =
      expectedStreamGeneration before :=
    funext fun stream => funext fun position =>
      expectedStreamGenerationIdx_eq genExact rowExact grownBefore stream position
  unfold Fvapi.Store.attemptHeadIdx Fvapi.Store.attemptHead
  rw [latestRowIdx_eq rowExact grownBefore.2, introducedGenerationIdx_eq genExact grownNext.1,
    oracle]
  rfl

/-- With exact committed indexes, the driver's preparation = `prepareRecords historyHead?` for a
command state + proposal that both extend the batch base. -/
theorem prepareRecordsIdx_eq {gens : GenIndex} {rows : RowIndex} {base before next : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base)
    (grownBefore : Extends base before) (grownNext : Extends base next) (founder : String)
    (hash : Hash) (start : CandidateData) (result : Result) :
    prepareRecordsIdx gens rows base founder hash before start next result =
      prepareRecords historyHead? founder hash before start next result := by
  unfold prepareRecordsIdx prepareRecords
  simp only [attemptHeadIdx_eq genExact rowExact grownBefore grownNext]

end FvapiProof.Store.N6Chain
