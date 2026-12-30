import FvapiRef.Store.CostRoots
import Fvapi.Store.Queue

/-! E-A40 v2.1 C1: the arithmetic behind the row retentions. The schema cell is 16 B; a misfit
keeps the dropped prefix's spine (one cell per remaining ticket, at most the incoming spine's
cells; that one spine is live at a time is compiled-IR evidence, `.claude/rules/c1-roots.md`); an
enqueued ticket's `retained` + `reply` stay within the validated limits, below 2^63, so E-A
releases everything on the enqueued path (a Nat below 2^63 = a scalar: runtime trust item, `lean.h`
`LEAN_MAX_SMALL_NAT`, law `.claude/rules/c1-roots.md`); E-A never retains past its charge. -/
namespace FvapiProof.Store.CostRoots

open Fvapi.Store Fvapi.Store.Cost

theorem schema_bytes (n c : Nat) : rootRetained .schema n c = 16 := rfl

theorem released_bytes (n c : Nat) : rootRetained .released n c = 0 := rfl

theorem times_bytes (n : Nat) (c : Charge) : (times n c).bytes = n * c.bytes := rfl

theorem cell_bytes : cell.bytes = 24 := rfl

/-- The misfit's new spine = `selected.dropLast` (DevRuntime `modelDrainPrefix`). -/
theorem misfit_spine {α : Type} (selected : List α) (c : Nat) :
    rootRetained .misfit selected.length c = (times selected.dropLast.length cell).bytes := by
  simp [rootRetained, List.length_dropLast]

/-- Capacity: each misfit's new spine ≤ the incoming spine's cells (the temporal claim, one spine
live at a time, is the compiled-IR evidence, not this lemma). -/
theorem misfit_le_spine (n c : Nat) : rootRetained .misfit n c ≤ (times n cell).bytes := by
  simp only [rootRetained, times_bytes, cell_bytes]
  omega

/-- An enqueued ticket's retained charge fits the batch limit (`enqueueTicket`, Queue:39–50). -/
theorem enqueue_retained_le {limits : Limits} {queue queue' : QueueState}
    {ticket : PendingTicket} (h : enqueueTicket limits queue ticket = .ok queue') :
    ticket.retained ≤ limits.batchRetainedBytes := by
  unfold enqueueTicket at h
  by_cases h1 : queue.contains ticket.id = true
  · simp [h1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  · by_cases h2 : limits.batchRetainedBytes < ticket.retained
    · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · omega

/-- An enqueued ticket's reply reservation fits the driver reply limit. -/
theorem enqueue_reply_le {limits : Limits} {queue queue' : QueueState}
    {ticket : PendingTicket} (h : enqueueTicket limits queue ticket = .ok queue') :
    ticket.reply ≤ limits.replyBytes := by
  unfold enqueueTicket at h
  by_cases h1 : queue.contains ticket.id = true
  · simp [h1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  · by_cases h2 : limits.batchRetainedBytes < ticket.retained
    · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · cases hr : reserve limits queue.usage
          { commands := 1, retainedBytes := ticket.held, replyBytes := ticket.reply } with
      | error _ =>
        simp [h1, h2, hr, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | ok _ =>
        by_cases h3 : limits.replyBytes < queue.replyBytes + ticket.reply
        · simp [h1, h2, hr, h3, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        · omega

theorem maxNumber_lt : maxNumber < 2 ^ 63 := by decide

/-- A retained Nat below 2^63 (a scalar) leaves E-A nothing to retain. -/
theorem enqueueAnalysis_scalar {n : Nat} (c : Nat) (h : n < 2 ^ 63) :
    rootRetained .enqueueAnalysis n c = 0 := by
  simp [rootRetained, h]

/-- E-A never retains past its charge: C4 T4's `hc` (r ≤ c) for the E-A child, by definition. -/
theorem enqueueAnalysis_le_charge (n c : Nat) : rootRetained .enqueueAnalysis n c ≤ c := by
  simp only [rootRetained]
  split
  · exact Nat.zero_le c
  · exact Nat.le_refl c

/-- Under validated limits an enqueued ticket's two Nats stay below 2^63 (scalars): the ticket
transfers no analysis allocation into the queue (`limits.Valid` = the configure
validation, `DevConfig`; the driver invariant connects it to the saved configuration). -/
theorem enqueue_scalars {limits : Limits} {queue queue' : QueueState} {ticket : PendingTicket}
    (hv : limits.Valid) (h : enqueueTicket limits queue ticket = .ok queue') :
    ticket.retained < 2 ^ 63 ∧ ticket.reply < 2 ^ 63 := by
  have hr := enqueue_retained_le h
  have hp := enqueue_reply_le h
  have hb := (hv.1 limits.batchRetainedBytes (by simp)).2
  have hq := (hv.1 limits.replyBytes (by simp)).2
  have hm := maxNumber_lt
  omega

/-- E-A on the enqueued path: the retained Nat that enters the ticket is a scalar ⇒ r = 0. -/
theorem enqueue_retained_free {limits : Limits} {queue queue' : QueueState}
    {ticket : PendingTicket} (c : Nat) (hv : limits.Valid)
    (h : enqueueTicket limits queue ticket = .ok queue') :
    rootRetained .enqueueAnalysis ticket.retained c = 0 :=
  enqueueAnalysis_scalar c (enqueue_scalars hv h).1

end FvapiProof.Store.CostRoots
