#!/usr/bin/env python3
"""C8b variant drivers: source edits applied in place under ROOT (the build job keeps the stock files, restores them
on exit + asserts the stock driver sha after its rebuild). argv: ROOT MODE L — MODE b1 = modelDrainPrefix's misfit
ceiling 16777216 → L alone (B1, the P5 driver: L = 1,583 ⇒ 2 tickets fit, k = n − 2 misfits); b2 = b1 + the four
source plants (leak, spine, hcons, E1 extra), each semantics-preserving on its probe path and placed so that it
keeps a root alive across the graded CHECK."""
import sys
from pathlib import Path

root, mode, ceiling = Path(sys.argv[1]), sys.argv[2], int(sys.argv[3])
assert mode in ("b1", "b2")


def edit(rel: str, pairs: list[tuple[str, str]]) -> None:
    p = root / rel
    t = p.read_text()
    for a, b in pairs:
        assert t.count(a) == 1, (rel, a[:80])
        t = t.replace(a, b)
    p.write_text(t)
    print("edited", rel)


runtime = [("""      if config.limits.replyBytes < state.queue.replyBytes - reservation + predicted ∨
          16777216 < predicted then
        modelDrainPrefix fuel state config root request selected.dropLast""",
            f"""      if config.limits.replyBytes < state.queue.replyBytes - reservation + predicted ∨
          {ceiling} < predicted then
        modelDrainPrefix fuel state config root request selected.dropLast""")]
if mode == "b2":
    runtime = [
        # spine: the recursion keeps `selected` (the previous spine) live across the now non-tail call; `length`,
        # not `isEmpty`: B2 v1 (ea34ece5) compiled `selected.isEmpty` to the entry test's cached flag (CSE) ⇒
        # lean_array_mk consumed the spine before the call (an unrealized plant)
        (runtime[0][0], f"""      if config.limits.replyBytes < state.queue.replyBytes - reservation + predicted ∨
          {ceiling} < predicted then
        let rest ← modelDrainPrefix fuel state config root request selected.dropLast
        if selected.length = 0 then throw (.capability "accepted_reply_reservation") else pure rest"""),
        # leak: `view` stays live past the batchEvaluation call (a second, order-reversed charge after it)
        ("""  let program := batchEvaluation state config root commands "batch" []
  match ← forecast state program header "batch" with""",
         """  let program := batchEvaluation state config root commands "batch" []
  if config.limits.batchRetainedBytes < DevBudget.chargedBytes (Std.HashSet.ofList root.selected) view
      ⟨header, []⟩ commands.reverse then
    return failure state "batch" (.busy "batch_retained_bytes")
  match ← forecast state program header "batch" with"""),
        # E1 extra: a second big value born before the reservation call, used after it; the use before the call
        # pins its birth there: B2 v1 (ea34ece5) let-floated a use-after-only `retained * 2` past the call (an
        # unrealized plant); both tests are false for every Nat (2r < r, 2r + reply < r)
        ("""  let reply := DevReply.reservation command
  if 16777216 < reply then return failure state "enqueue" (.busy "driver_reply")""",
         """  let extra := retained * 2
  if extra < retained then return failure state "enqueue" (.busy "driver_reply")
  let reply := DevReply.reservation command
  if 16777216 < reply ∨ extra + reply < retained then
    return failure state "enqueue" (.busy "driver_reply")"""),
    ]
edit("Fvapi/Store/DevRuntime.lean", runtime)
if mode == "b2":
    # hcons transient: each level builds + drops 2·count cells before its cons
    edit("Fvapi/Store/Queue.lean", [("""    if count = 0 ∨ bytes < ticket.retained then []
    else ticket :: fittingPrefix (count - 1) (bytes - ticket.retained) rest""",
                                     """    if count = 0 ∨ bytes < ticket.retained then []
    else if (List.replicate (2 * count) ticket).length = 0 then []
    else ticket :: fittingPrefix (count - 1) (bytes - ticket.retained) rest""")])
