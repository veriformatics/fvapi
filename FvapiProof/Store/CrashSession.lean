import FvapiProof.Store.CrashWorld

open private Fvapi.Store.Session.framed from Fvapi.Store.Session
open private Fvapi.Store.DevRuntime.dispatchOperation Fvapi.Store.DevRuntime.validateTransport
  Fvapi.Store.DevRuntime.openStore Fvapi.Store.DevRuntime.initStore
  Fvapi.Store.DevRuntime.closeStore Fvapi.Store.DevRuntime.drain Fvapi.Store.DevRuntime.stage
  Fvapi.Store.DevRuntime.enqueue Fvapi.Store.DevRuntime.clock Fvapi.Store.DevRuntime.checked
  Fvapi.Store.DevRuntime.operationSchema from Fvapi.Store.DevRuntime

/-! U4B, B5: a step of the owner's session reaches the driver's own operation (contract
`docs/contracts/U4B-native.md` § 4, N3): at rest nothing stands between them. -/
namespace FvapiProof.Store.CrashSession

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime

section Dispatch

variable {hash : Hash} {settings : Engine.Settings} {state : Native.State}
  {response : Native.Response} {frame : DevProtocol.Frame} {backend : Backend}

omit hash settings state response frame backend in
theorem framed_op (operation : String) (fields : List (String × Value))
    (attachments : List DevProtocol.Attachment) :
    textAt (Fvapi.Store.Session.framed operation fields attachments).header "op" = operation := by
  unfold textAt Fvapi.Store.Session.framed
  dsimp only
  rw [FvapiProof.Store.StartupProject.member_object]
  rfl

omit hash settings state response frame backend in
theorem framed_plain (operation : String) :
    (Fvapi.Store.Session.framed operation []).header =
      .obj [("blobs", .arr []), ("op", .str operation)] := by
  have more : ¬ ("op" : String) ≤ "blobs" := by decide
  simp [Fvapi.Store.Session.framed, Value.object, Value.sortMembers, more]

omit hash settings state response frame backend in
theorem framed_eq (operation : String) : Fvapi.Store.Session.framed operation [] =
    ⟨.obj [("blobs", .arr []), ("op", .str operation)], []⟩ :=
  congrArg (fun header => (⟨header, []⟩ : DevProtocol.Frame)) (framed_plain operation)

/-- The driver as the owner calls it. -/
abbrev driven (hash : Hash) (settings : Engine.Settings) (state : Native.State)
    (frame : DevProtocol.Frame) : Except Trap Native.Response :=
  @dispatch Held (Held.world hash) (Engine.host settings)
    Engine.fixtures
      (.native settings.root) state frame

/-- No page is out: the frame goes to the operation. -/
theorem driven_operation {operation : String} (is : textAt frame.header "op" = operation)
    (other : operation ∉ ["diagnostic-page", "diagnostic-release"])
      (transfer : state.transfer = none) :
    driven hash settings state frame =
      @Fvapi.Store.DevRuntime.dispatchOperation Held (Held.world hash) (Engine.host settings)
        Engine.fixtures (.native settings.root) state
          frame := by
  unfold driven dispatch
  simp only [is, other, transfer, ↓reduceIte]

theorem driven_open {config : DevConfig.Config} (transfer : state.transfer = none)
    (pending : state.pending = none) (configured : state.config = some config) :
    driven hash settings state (Fvapi.Store.Session.framed "open" []) =
      @Fvapi.Store.DevRuntime.openStore Held (Held.world hash) (Engine.host settings) state config
        (.obj [("blobs", .arr []), ("op", .str "open")]) := by
  rw [driven_operation (framed_op "open" [] []) (by decide) transfer, framed_eq]
  unfold Fvapi.Store.DevRuntime.dispatchOperation
  have valid : Fvapi.Store.DevRuntime.validateTransport
      ⟨.obj [("blobs", .arr []), ("op", .str "open")], []⟩ =
        .ok (Fvapi.Store.DevRuntime.operationSchema "open" []) := rfl
  have op : textAt (.obj [("blobs", .arr []), ("op", .str "open")]) "op" = "open" := rfl
  have checks : Fvapi.Store.DevRuntime.checked (Fvapi.Store.DevRuntime.operationSchema "open" [])
      (.obj [("blobs", .arr []), ("op", .str "open")]) = .ok true := rfl
  rw [valid]
  simp only [op, pending, configured, checks, Option.isSome_none, Bool.false_eq_true, false_and,
    ↓reduceIte, String.reduceEq, true_or]
  rfl

theorem driven_close {config : DevConfig.Config} (transfer : state.transfer = none)
    (pending : state.pending = none) (configured : state.config = some config) :
    driven hash settings state (Fvapi.Store.Session.framed "close" []) =
      @Fvapi.Store.DevRuntime.closeStore Held (Held.world hash) (Engine.host settings) state
        (.obj [("blobs", .arr []), ("op", .str "close")]) := by
  rw [driven_operation (framed_op "close" [] []) (by decide) transfer, framed_eq]
  unfold Fvapi.Store.DevRuntime.dispatchOperation
  have valid : Fvapi.Store.DevRuntime.validateTransport
      ⟨.obj [("blobs", .arr []), ("op", .str "close")], []⟩ =
        .ok (Fvapi.Store.DevRuntime.operationSchema "close" []) := rfl
  have op : textAt (.obj [("blobs", .arr []), ("op", .str "close")]) "op" = "close" := rfl
  rw [valid]
  simp only [op, pending, configured, Option.isSome_none, Bool.false_eq_true, false_and,
    ↓reduceIte, String.reduceEq, or_self]
  rfl

theorem driven_drain {config : DevConfig.Config} {root : SealedRoot}
    (transfer : state.transfer = none) (pending : state.pending = none)
    (configured : state.config = some config) (opened : state.opened = true)
    (rooted : state.root = some root) :
    driven hash settings state (Fvapi.Store.Session.framed "drain" []) =
      @Fvapi.Store.DevRuntime.drain Held (Held.world hash) (Engine.host settings) state config root
        (.obj [("blobs", .arr []), ("op", .str "drain")]) state.model.isSome none := by
  rw [driven_operation (framed_op "drain" [] []) (by decide) transfer, framed_eq]
  unfold Fvapi.Store.DevRuntime.dispatchOperation
  have valid : Fvapi.Store.DevRuntime.validateTransport
      ⟨.obj [("blobs", .arr []), ("op", .str "drain")], []⟩ =
        .ok (Fvapi.Store.DevRuntime.operationSchema "drain" []) := rfl
  have op : textAt (.obj [("blobs", .arr []), ("op", .str "drain")]) "op" = "drain" := rfl
  have direct : ("drain" == "batch") = false := by decide
  rw [valid]
  cases state.poisoned <;>
    simp only [op, pending, configured, opened, rooted, direct, Option.isSome_none,
      Bool.false_eq_true, false_and, ↓reduceIte, String.reduceEq, or_self, not_true_eq_false,
      List.mem_cons, List.not_mem_nil, or_false, or_true, Bool.false_and] <;> rfl

theorem driven_init {config : DevConfig.Config} {fields : List (String × Value)}
    (transfer : state.transfer = none) (pending : state.pending = none)
    (configured : state.config = some config) :
    driven hash settings state (Fvapi.Store.Session.framed "init" fields) =
      (Fvapi.Store.DevRuntime.validateTransport (Fvapi.Store.Session.framed "init" fields)).bind
        fun _ => @Fvapi.Store.DevRuntime.initStore Held (Held.world hash) (Engine.host settings)
          (.native settings.root) state config (Fvapi.Store.Session.framed "init" fields).header :=
            by
  have op := framed_op "init" fields []
  rw [driven_operation op (by decide) transfer]
  unfold Fvapi.Store.DevRuntime.dispatchOperation
  cases valid : Fvapi.Store.DevRuntime.validateTransport
      (Fvapi.Store.Session.framed "init" fields) with
  | error trap => rfl
  | ok schema =>
    simp only [op, pending, configured, Option.isSome_none, Bool.false_eq_true, false_and,
      ↓reduceIte, String.reduceEq]
    rfl

theorem driven_clock {config : DevConfig.Config} {fields : List (String × Value)}
    (transfer : state.transfer = none) (pending : state.pending = none)
    (configured : state.config = some config) :
    driven hash settings state (Fvapi.Store.Session.framed "clock" fields) =
      (Fvapi.Store.DevRuntime.validateTransport (Fvapi.Store.Session.framed "clock" fields)).bind
        fun _ => Fvapi.Store.DevRuntime.clock state config
          (Fvapi.Store.Session.framed "clock" fields).header := by
  have op := framed_op "clock" fields []
  rw [driven_operation op (by decide) transfer]
  unfold Fvapi.Store.DevRuntime.dispatchOperation
  cases valid : Fvapi.Store.DevRuntime.validateTransport
      (Fvapi.Store.Session.framed "clock" fields) with
  | error trap => rfl
  | ok schema =>
    simp only [op, pending, configured, Option.isSome_none, Bool.false_eq_true, false_and,
      ↓reduceIte, String.reduceEq]
    rfl

theorem driven_stage {config : DevConfig.Config} {root : SealedRoot}
    {fields : List (String × Value)} {attachments : List DevProtocol.Attachment}
    (transfer : state.transfer = none) (pending : state.pending = none)
    (configured : state.config = some config) (opened : state.opened = true)
    (rooted : state.root = some root) (clean : state.poisoned = false) :
    driven hash settings state (Fvapi.Store.Session.framed "stage" fields attachments) =
      (Fvapi.Store.DevRuntime.validateTransport
          (Fvapi.Store.Session.framed "stage" fields attachments)).bind
        fun _ => @Fvapi.Store.DevRuntime.stage Held (Held.world hash) state
          (Fvapi.Store.Session.framed "stage" fields attachments).header attachments := by
  have op := framed_op "stage" fields attachments
  have direct : ("stage" == "batch") = false := by decide
  rw [driven_operation op (by decide) transfer]
  unfold Fvapi.Store.DevRuntime.dispatchOperation
  cases valid : Fvapi.Store.DevRuntime.validateTransport
      (Fvapi.Store.Session.framed "stage" fields attachments) with
  | error trap => rfl
  | ok schema =>
    simp only [op, pending, configured, opened, rooted, clean, direct, Option.isSome_none,
      Bool.false_eq_true, false_and, ↓reduceIte, String.reduceEq, or_self, not_true_eq_false,
      Bool.false_and]
    rfl

theorem driven_enqueue {config : DevConfig.Config} {root : SealedRoot}
    {fields : List (String × Value)}
    (transfer : state.transfer = none) (pending : state.pending = none)
    (configured : state.config = some config) (opened : state.opened = true)
    (rooted : state.root = some root) (clean : state.poisoned = false) :
    driven hash settings state (Fvapi.Store.Session.framed "enqueue" fields) =
      (Fvapi.Store.DevRuntime.validateTransport
          (Fvapi.Store.Session.framed "enqueue" fields)).bind
        fun _ => @Fvapi.Store.DevRuntime.enqueue Held (Held.world hash) state config root
          (Fvapi.Store.Session.framed "enqueue" fields).header := by
  have op := framed_op "enqueue" fields []
  have direct : ("enqueue" == "batch") = false := by decide
  rw [driven_operation op (by decide) transfer]
  unfold Fvapi.Store.DevRuntime.dispatchOperation
  cases valid : Fvapi.Store.DevRuntime.validateTransport
      (Fvapi.Store.Session.framed "enqueue" fields) with
  | error trap => rfl
  | ok schema =>
    simp only [op, pending, configured, opened, rooted, clean, direct, Option.isSome_none,
      Bool.false_eq_true, false_and, ↓reduceIte, String.reduceEq, or_self, not_true_eq_false,
      Bool.false_and]
    rfl

end Dispatch

end FvapiProof.Store.CrashSession
