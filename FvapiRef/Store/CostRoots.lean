import FvapiRef.Store.Cost

/-! E-A40 v2.1 C1: the retention `r` of each non-writer region row at its release point = the
bytes its fresh allocations may still hold there (`Fits` premise `e ≤ r`, C4). Evidence that the
compiled driver holds no more = check `tests/store/model/c1-roots.py` + the runtime's release rule
(law `.claude/rules/c1-roots.md`); rows whose roots are history-sized (`program`, the pure
`resident` set) keep the cumulative default `r := c` and have no row here; E-A keeps it when its
Nat is a big number. -/
namespace Fvapi.Store.Cost

/-- Non-writer region rows with a constant or value-determined retention. -/
inductive RootRow where
  /-- `checked`'s `.ok` cell (`ctor_1[Except.ok]`), held as the frame's reset token -/
  | schema
  /-- model analysis (M-A), forecast + reply check (M-F), enqueue parser up to the analysis (E-P;
  a cancelled enqueue reuses the parser's 16 B cell as its response), pure post guard (P-G, at its
  decision) -/
  | released
  /-- enqueue analysis (E-A) at the reply reservation: the retained Nat alone, a scalar below 2^63;
  under `limits.Valid` it is big only when caller-declared absent-blob sizes (each ≤ 2^53 − 1, the
  decoder's cap) + 128 B per key pass 2^63 (≥ 1024 keys), a ticket `enqueueTicket` then refuses
  (unvalidated limits: the `none` fallback `batchRetainedBytes + 1` too); a GMP number's heap size
  has no evidenced bound ⇒ no release claimed there (`r := c`) -/
  | enqueueAnalysis
  /-- drain iteration misfit (D-I): the new spine of the dropped prefix (`fuel` = its length + 1,
  a scalar) -/
  | misfit

/-- `n` = the drain prefix length (D-I) | the retained value (E-A); `c` = the row's cumulative
charge, E-A's retention for a big-number Nat; the other rows ignore `c`. -/
def rootRetained : RootRow → Nat → Nat → Nat
  | .schema, _, _ => (ctor 1).bytes
  | .released, _, _ => 0
  | .enqueueAnalysis, retained, c => if retained < 2 ^ 63 then 0 else c
  | .misfit, n, _ => (times (n - 1) cell).bytes

end Fvapi.Store.Cost
