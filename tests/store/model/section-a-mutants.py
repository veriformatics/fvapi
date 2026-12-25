#!/usr/bin/env python3
"""Section A mutants (docs/contracts/U4A-storewalk.md rows SW-A1 ... A8 + docs/contracts/U4A-close.md section 3.1): every targeted
case + seam row is credited by the mutants it kills. Each mutant = exact replacements in one production file (every
anchor occurs once, every binder stays used: warnings are errors), built as the driver (+ the family's seam where the
mutated twin is linked there), then the family's cases + seam: the failing set must equal KILLS, no more, no less.
  a1 a2 a3 a5 a6 a7 a8 = the families of tests/store/model/aN-cases.py + ANSeam.lean.
A mutant with an empty set passes everything here: nohead = equivalent on the certified domain (consultant-75 S1);
sealnone + noidem = killed by the blind cases D06-shared-committed-staged-namespace | C21-batch-created-replay-reject-
following-success (.claude/rules/a2-cases.md).
Usage (vflab, repo root, blind tree at .lake/blind): section-a-mutants.py list | clean [FAMILY ...] | run [FAMILY | NAME ...]
clean = every case + row passes on the unmutated tree. run = clean first, then each selected mutant, then the sources
restored + the driver's sha256 = the clean one. rc 0 = all as recorded; 1 = a difference; 2 = usage."""
from __future__ import annotations

import hashlib
import subprocess
import sys
import time
from pathlib import Path

O, PS, ST, SE, G, AF, BI, DP, PB = (
    f"Fvapi/Store/{name}.lean" for name in ("A3Overlay", "PointSidecars", "Startup", "Seal", "GraphBy", "AttemptFacts",
                                            "BasisIndex", "DescriptorPoints", "ProposalBy"))
SEAMS = ("a1", "a5", "a7", "a8")
EXT_PTS = "    ov.points.extend delta,\n"
SEAL_PTS = "      points := before.points.extend (StateDelta.of before.state state)\n"
SEAL_IDX = ("      basisIdx := (before.basisIdx.extend\n"
            "        (state.authority.drop before.state.authority.length)).withHead state }\n")
START_ENT = "      state.entries.drop 0, state.deliveries.drop 0⟩ with\n"
START_IDX = "           basisIdx := BasisIndex.ofState state }"
LIVE_CAT = "    Decidable.decide (bi.lastEntry ≤ b.operation) &&\n"
WORK_ARM = "      (b.generation == pre.generation + 1 && Decidable.decide (bi.headOp < b.operation)))\n"
TUPLE = '  | .obj [("id", .str id), ("revision", .int (.ofNat n))] => some (id, n)\n'
HEAD_REV = "  | some (.entryHead identity) => identity.revision\n  | _ => 0\n"
F06 = "    committedChallenge := committedChallengeA8 ov.gens\n"
F09 = "    descriptorHas := descriptorHasA8 ov.gens ov.descNew\n"
OBS8 = "    descNew := ov.descNew.observe fresh }\n"
KEY8 = '  ⟨.challenge, ⟨textAt challenge "sha256"⟩, numberAt challenge "bytes"⟩\n'
HAS8 = "  gens.contains (genKey (.descriptor ref)) || fresh.contains (genKey (.descriptor ref))\n"
ORDINAL = "  a.shapeFast && (a.event == old.attempts.length + 1 &&\n"
APPENDED = "    | some a => a.shapeFast && a.event == old.attempts.length + 1\n"


def has8(change: str) -> str:
    return (f"  gens.contains (genKey (.descriptor {{ ref with {change} }})) ||\n"
            f"    fresh.contains (genKey (.descriptor {{ ref with {change} }}))\n")


# family -> name -> (file, [(anchor, replacement)])
MUTANTS: dict[str, dict[str, tuple[str, list[tuple[str, str]]]]] = {
    "a1": {
        # entryCompare ignores the revision | the id; bytesCompareFrom decides at byte 0
        "rev": (PS, [("  | .eq => compare first.2 second.2\n", "  | .eq => .eq\n")]),
        "idcmp": (PS, [("  | .eq => compare first.2 second.2\n  | other => other\n",
                        "  | .eq => compare first.2 second.2\n  | _ => compare first.2 second.2\n")]),
        "prefix": (PS, [("      | .eq => bytesCompareFrom a b (i + 1)\n",
                         "      | .eq => if i = 0 then .eq else bytesCompareFrom a b (i + 1)\n")]),
        # P17 without terms | without the offered archive | a missed tuple passes; C07's parse miss passes
        "terms": (O, [('    Decidable.decide (entryValue entry.identity = field payload "entry" ∧\n'
                       '      textAt entry.payload "terms" = textAt payload "terms") &&\n',
                       '    Decidable.decide (entryValue entry.identity = field payload "entry") &&\n')]),
        "offer": (O, [('    ((Decidable.decide (field payload "offered" = .arr [field entry.payload "archive"]) &&\n',
                       "    ((true &&\n")]),
        "p17miss": (O, [('  ((entryKeyOf? (field payload "entry")).bind entries).any fun entry =>\n',
                         '  ((entryKeyOf? (field payload "entry")).bind entries).all fun entry =>\n')]),
        "c07miss": (O, [("  | some key => ov.points.entries.contains key\n  | none => false\n",
                         "  | some key => ov.points.entries.contains key\n  | none => true\n")]),
        # startup's fold without entries | receipts; the newest entry of an identity wins
        "startent": (PS, [(START_ENT, "      [], state.deliveries.drop 0⟩ with\n")]),
        "startrcpt": (PS, [(START_ENT, "      state.entries.drop 0, []⟩ with\n")]),
        "newest": (PS, [("      map.insertIfNew (entry.identity.id, entry.identity.revision) entry) points.entries,\n",
                         "      map.insert (entry.identity.id, entry.identity.revision) entry) points.entries,\n")]),
        # entryKeyOf? takes a reordered tuple | trailing members
        "tupleorder": (PS, [(TUPLE, TUPLE + '  | .obj [("revision", .int (.ofNat n)), ("id", .str id)] => some (id, n)\n')]),
        "tupleextra": (PS, [(TUPLE, '  | .obj (("id", .str id) :: ("revision", .int (.ofNat n)) :: _) => some (id, n)\n')]),
        # the admission CAS: the absent arm = 1; the head - 1
        "cas0": (O, [(HEAD_REV, HEAD_REV.replace("_ => 0", "_ => 1"))]),
        "casoff": (O, [(HEAD_REV, HEAD_REV.replace("identity.revision", "identity.revision - 1"))]),
        # the overlay hides a batch's NEW entries | receipts | entry heads
        "ovent": (O, [(EXT_PTS, "    ov.points.extend { delta with entries := [] },\n")]),
        "ovrcpt": (O, [(EXT_PTS, "    ov.points.extend { delta with deliveries := [] },\n")]),
        "ovheads": (O, [("    delta.entries.foldl (IndexChunks.applyEntry .entryHeads) ov.entryHeads,\n",
                         "    ov.entryHeads,\n")]),
        # guard ranks: overflow before the prior CAS; duplicate | derived next at expected = 2^53 - 1 (E-A35); the
        # receipt's tuple equality inside the absent-entry quantifier
        "early-overflow": (PB, [("      if o.latestEntryRevision request.entry.identity.id ≠ request.expected ∨\n",
                                 '      if request.expected = maxNumber then some (.overflow "entry_revision")\n'
                                 "      else if o.latestEntryRevision request.entry.identity.id ≠ request.expected ∨\n")]),
        "dup-inclusive": (PB, [("      else if request.expected < maxNumber ∧ (o.entryAt request.entry.identity).isSome then\n",
                                "      else if request.expected ≤ maxNumber ∧ (o.entryAt request.entry.identity).isSome then\n")]),
        "next-inclusive": (PB, [("      else if request.expected < maxNumber ∧\n          request.entry.identity.revision ≠",
                                 "      else if request.expected ≤ maxNumber ∧\n          request.entry.identity.revision ≠")]),
        "tuple-inside": (PB, [("""        field v "entry" = (match r.selected with
          | some entry => .obj [("id", .str entry.id), ("revision", .int entry.revision)]
          | none => .null) ∧
        ∀ identity ∈ r.selected, ∀ e ∈ o.entryAt identity,
""", """        ∀ identity ∈ r.selected, ∀ e ∈ o.entryAt identity,
          field v "entry" = .obj [("id", .str identity.id), ("revision", .int identity.revision)] ∧
""")]),
    },
    "a2": {
        # PointSidecars.extend skips NEW origins | answers; startup | the seal | the overlay keep the old id sets
        "noorig": (PS, [("  ⟨delta.origins.foldl (fun ids origin => ids.insert origin.id) points.originIds,",
                         "  ⟨points.originIds,")]),
        "noans": (PS, [("    delta.answers.foldl (fun ids answer => ids.insert answer.id) points.answerIds,\n",
                        "    points.answerIds,\n")]),
        "startnone": (ST, [("points := PointSidecars.ofState state\n",
                            "points := { PointSidecars.ofState state with originIds := {}, answerIds := {} }\n")]),
        "sealnone": (SE, [(SEAL_PTS, "      points := { before.points.extend (StateDelta.of before.state state) with\n"
                                     "        originIds := before.points.originIds, answerIds := before.points.answerIds }\n")]),
        "ovpoints": (O, [(EXT_PTS, "    { ov.points.extend delta with\n"
                                   "      originIds := ov.points.originIds, answerIds := ov.points.answerIds },\n")]),
        "noidem": (O, [("    delta.origins.foldl (IndexChunks.applyOrigin .idempotency) ov.idempotency,\n",
                        "    ov.idempotency,\n")]),
        # a refused command keeps the ids it drew: the rest of the batch skips them
        "leaked-id": (PB, [("""      preparedLoopBy src checker policy hash before now base parse build rest next nextOv nextData
        decision.remaining (decision.outcome.map Effect.settle :: outcomes)
""", """      let drawn := if decision.outcome.isOk then []
        else (remaining.take (remaining.length - decision.remaining.length)).filter (· != .unavailable)
      preparedLoopBy src checker policy hash before now base parse build rest next nextOv nextData
        (decision.remaining.filter (!drawn.contains ·)) (decision.outcome.map Effect.settle :: outcomes)
""")]),
    },
    "a3": {
        # startup | the seal keep no NEW attempt position; the row index answers the oldest; observe hides NEW revisions
        "startpos": (ST, [("positions := PositionIndex.ofState state\n", "positions := {}\n")]),
        "sealpos": (SE, [("positions := before.positions.extend (state.revisions.drop before.state.revisions.length) }",
                          "positions := before.positions.extend ((state.revisions.drop before.state.revisions.length)"
                          ".take 0) }")]),
        "oldest": (O, [("(ov.rows.get? (caller, id)).bind List.head?", "(ov.rows.get? (caller, id)).bind List.getLast?")]),
        "observe": (O, [("ov.extend (StateDelta.of pre next)",
                         "ov.extend { StateDelta.of pre next with revisions := [] }")]),
    },
    "a5": {
        # the overlay advances no last entry; the seal extends by no event | keeps the last entry | sets no head
        "obslast": (BI, [("  { bi with lastEntry := lastEntryAfter bi.lastEntry events }\n",
                          "  { bi with lastEntry := lastEntryAfter bi.lastEntry (events.take 0) }\n")]),
        "sealmap": (SE, [(SEAL_IDX, "      basisIdx := (before.basisIdx.extend\n"
                                    "        ((state.authority.drop before.state.authority.length).take 0)).withHead state }\n")]),
        "seallast": (SE, [(SEAL_IDX, "      basisIdx := { (before.basisIdx.extend\n"
                                     "        (state.authority.drop before.state.authority.length)).withHead state with\n"
                                     "        lastEntry := before.basisIdx.lastEntry } }\n")]),
        "sealhead": (SE, [(SEAL_IDX, "      basisIdx := before.basisIdx.extend\n"
                                     "        (state.authority.drop before.state.authority.length) }\n")]),
        # startup's index empty | without its group map | without its last entry
        "startidx": (ST, [(START_IDX, "           basisIdx := {} }")]),
        "startgroups": (ST, [(START_IDX, "           basisIdx := { BasisIndex.ofState state with groupLast := {} } }")]),
        "startlast": (ST, [(START_IDX, "           basisIdx := { BasisIndex.ofState state with lastEntry := 0 } }")]),
        # the guard's bounds: last entry < op; the working range from the head | the current op alone; a semantic failure's
        # generation; the map keeps a group's first op | is never read; the head shortcut skipped
        "catlt": (BI, [(LIVE_CAT, LIVE_CAT.replace("≤", "<"))]),
        "workge": (BI, [(WORK_ARM, WORK_ARM.replace("bi.headOp < b", "bi.headOp ≤ b"))]),
        "workcur": (BI, [(WORK_ARM, "      (b.generation == pre.generation + 1 && Decidable.decide (bi.headOp < b.operation) &&\n"
                                    "        b.operation == pre.counters.operation))\n")]),
        "semgen": (BI, [("  else if Decidable.decide (bi.headOp < pre.counters.operation) then pre.generation + 1\n"
                         "  else bi.headGen\n", "  else bi.headGen\n")]),
        "firstwins": (BI, [("    groupLast := bi.groupLast.insert event.generation event.operation\n",
                            "    groupLast := bi.groupLast.insertIfNew event.generation event.operation\n")]),
        "nomap": (BI, [("  else bi.groupLast.get? generation == some operation\n",
                        "  else false && bi.groupLast.get? generation == some operation\n")]),
        "nohead": (BI, [("  if generation == bi.headGen then operation == bi.headOp\n",
                         "  if false && generation == bi.headGen then operation == bi.headOp\n")]),
        # the operation bound dropped; the generation bound exclusive at 2^53 - 1
        "op-bound": (BI, [("    Decidable.decide (b.operation ≤ pre.counters.operation) &&\n", "")]),
        "gen-bound": (BI, [("    Decidable.decide (b.generation ≤ maxNumber) &&\n",
                            "    Decidable.decide (b.generation < maxNumber) &&\n")]),
        # the guard's rank: basis before the caller binding | missing entry before the basis
        "basis-first": (PB, [("  else if ¬ callerBindingsBy o state command then some .callerReference\n"
                              "  else if o.basisInvalid command then some .staleBasis\n",
                              "  else if o.basisInvalid command then some .staleBasis\n"
                              "  else if ¬ callerBindingsBy o state command then some .callerReference\n")]),
        "missing-first": (PB, [("  else if o.basisInvalid command then some .staleBasis\n"
                                "  else match missingBy o command with\n    | some error => some error\n"
                                "    | none => match conflictsBy o command with\n",
                                "  else match missingBy o command with\n    | some error => some error\n"
                                "    | none => if o.basisInvalid command then some .staleBasis\n"
                                "      else match conflictsBy o command with\n")]),
    },
    "a6": {
        # the NEW entry's meaning without its admission binding
        "noadm": (G, [("        decide (entry.identity = identity ∧ payload = entry.payload ∧\n"
                       '          field payload "admission" = refValue (address (.admission identity))))\n',
                       "        decide (entry.identity = identity ∧ payload = entry.payload))\n")]),
    },
    "a7": {
        # startup folds oldest first; a number keeps its first event; the count ignores the appended attempts
        "oldest-facts": (AF, [("  (state.revisions.newest.foldl AttemptFacts.startStep ({}, {})).1\n",
                               "  (state.revisions.newest.reverse.foldl AttemptFacts.startStep ({}, {})).1\n")]),
        "version": (AF, [("  { latest := f.latest.insert a.number a, max := Max.max f.max a.number, events := f.events + 1 }\n",
                          "  { latest := if f.latest.contains a.number then f.latest else f.latest.insert a.number a,\n"
                          "    max := Max.max f.max a.number, events := f.events + 1 }\n")]),
        "count": (AF, [("    (row.attempts.drop f.events).foldl (fun n a => Max.max n a.number) f.max\n",
                        "    (row.attempts.drop f.events).foldl (fun n _ => n) f.max\n")]),
        # the appended event's ordinal off by one | any shape-valid attempt accepted
        "ordinal": (O, [(ORDINAL, ORDINAL.replace("+ 1", "+ 2"))]),
        "anyattempt": (O, [(ORDINAL, "  a.shapeFast && (true || a.event == old.attempts.length + 1 &&\n"),
                           (APPENDED, "    | some a => a.shapeFast && (true || a.event == old.attempts.length + 1)\n")]),
        # the overlay | the seal keep the old facts
        "noobserve": (O, [(EXT_PTS, "    { ov.points.extend delta with facts := ov.points.facts },\n")]),
        "noseal": (SE, [(SEAL_PTS, "      points := { before.points.extend (StateDelta.of before.state state) with\n"
                                   "        facts := before.points.facts }\n")]),
        # the append twin without its shape | the successor without its shape | ordinal | scalar shape; the claim window
        "noshape": (O, [(ORDINAL, "  (a.event == old.attempts.length + 1 &&\n")]),
        "noshapeU": (O, [(APPENDED, "    | some a => a.event == old.attempts.length + 1\n")]),
        "noordU": (O, [(APPENDED, "    | some a => a.shapeFast && (a.event == old.attempts.length + 1 || true)\n")]),
        "noscalar": (O, [("  Decidable.decide next.ScalarShape && match appended with\n",
                          "  (Decidable.decide next.ScalarShape || true) && match appended with\n")]),
        "noclaim": (O, [("    | some p => a.version == p.version + 1 && (a.claimed == p.claimed && a.expires == p.expires))\n",
                         "    | some p => a.version == p.version + 1)\n")]),
        # a command refused after its construction leaves its overlay to the rest of the batch (typed | demand loop)
        "leaked-overlay": (PB, [("        | .error _ => ov\n      preparedLoopBy",
                                 "        | .error _ => match typedProposalBy (src.oracle state ov) policy state command\n"
                                 "            ⟨now, remaining⟩ with\n"
                                 "          | (proposal, .ok _, _) => src.observe state proposal ov\n"
                                 "          | _ => ov\n      preparedLoopBy")]),
        "leaked-overlay-demand": (PB, [("          | .error _ => ov\n        preparedDemandLoopBy",
                                        "          | .error _ => match proposalDemandBy (src.oracle state ov) policy state\n"
                                        "              command facts with\n"
                                        "            | .done (proposal, .ok _, _) => src.observe state proposal ov\n"
                                        "            | _ => ov\n        preparedDemandLoopBy")]),
    },
    "a8": {
        # C06 also reads the NEW keys | is always true; C09 without the NEW | the committed keys; observe adds none
        "c06new": (O, [(F06, "    committedChallenge := fun receipt => committedChallengeA8 ov.gens receipt ||\n"
                             "      ov.descNew.contains (genKey (.descriptor (challengeRef receipt)))\n")]),
        "c06any": (O, [(F06, "    committedChallenge := fun _ => true\n")]),
        "c09nonew": (O, [(F09, "    descriptorHas := descriptorHasA8 ov.gens {}\n")]),
        "c09nogens": (O, [(F09, "    descriptorHas := descriptorHasA8 {} ov.descNew\n")]),
        "obsnone": (O, [(OBS8, "    descNew := ov.descNew.observe (fresh.take 0) }\n")]),
        # the C06 key's kind | length; the C09 key's kind | length; the NEW key set empty; the twins always true
        "keykind": (DP, [(KEY8, KEY8.replace(".challenge", ".verificationProfile"))]),
        "keybytes": (DP, [(KEY8, KEY8.replace('"bytes"', '"bytes" + 1'))]),
        "keylenm": (DP, [(KEY8, KEY8.replace('"bytes"', '"bytes" - 1'))]),
        "haskind": (DP, [(HAS8, has8("kind := .challenge"))]),
        "hasprof": (DP, [(HAS8, has8("kind := .verificationProfile"))]),
        "haslen": (DP, [(HAS8, has8("bytes := 0"))]),
        "haslenm": (DP, [(HAS8, has8("bytes := ref.bytes - 1"))]),
        "notenone": (DP, [("  | .descriptor _ => set.insert (genKey root)\n", "  | .descriptor _ => set\n")]),
        "c06true": (DP, [("  gens.contains (genKey (.descriptor (challengeRef receipt)))\n",
                          "  true || gens.contains (genKey (.descriptor (challengeRef receipt)))\n")]),
        "c09true": (DP, [(HAS8, "  true || gens.contains (genKey (.descriptor ref)) ||\n"
                                "    fresh.contains (genKey (.descriptor ref))\n")]),
        # an exact repeat (no state change) skips the visit of its record's closure
        "repeat-unvisited": (PB, [("""      let (loaded, reads) := visitList hash input.objects [] (candidateRoots input proposal)
      let decision : CheckedDecision := match loaded with
""", """      let (loaded, reads) := visitList hash input.objects []
        (if proposal.counters.operation == before.counters.operation then []
          else candidateRoots input proposal)
      let decision : CheckedDecision := match loaded with
""")]),
    },
}

# family -> name -> the failing cases + seam rows ("grid-X" etc. = the seam's row names)
KILLS: dict[str, dict[str, str]] = {
    "a1": {
        "rev": "T1 T6 T10 c07-absent-revision p17-exact-newer entryAt-hit entryAt-absent rank-below-gap "
               "rank-below-last",
        "idcmp": "T9 c07-absent-id",
        "prefix": "T1 T7 dup-other-terms dup-other-entry dup-member-order",
        "terms": "T4 p17-terms site1-terms site2-terms",
        "offer": "T4 p17-offer site1-offer site2-offer",
        "p17miss": "p17-absent p17-reordered p17-extra-member p17-negative-revision p17-null site1-absent site2-absent",
        "c07miss": "c07-reordered c07-extra-member c07-missing-revision c07-negative-revision c07-string-revision "
                   "c07-int-id c07-duplicate-member c07-null c07-array",
        "startent": "T7 c07-exact c07-exact-newer p17-exact p17-exact-newer site1-exact site2-exact entryAt-oldest-dup "
                    "entryAt-hit rank-below-held",
        "startrcpt": "T7 dup-same",
        "newest": "entryAt-oldest-dup",
        "tupleorder": "c07-reordered",
        "tupleextra": "c07-extra-member",
        "cas0": "T1 T4 T6 T7 T9 T10 cas-absent",
        "casoff": "T1 T6 T9 cas-latest cas-single cas-max rank-max-held rank-max-absent rank-below-held rank-below-last",
        "ovent": "T6",
        "ovrcpt": "T6",
        "ovheads": "T6",
        "early-overflow": "T9 rank-max-held rank-max-absent rank-max-stale",
        "dup-inclusive": "rank-max-held",
        "next-inclusive": "rank-max-held rank-max-absent",
        "tuple-inside": "T10",
    },
    "a2": {
        "noorig": "T1 T2",
        "noans": "T1",
        "startnone": "T1",
        "sealnone": "",
        "ovpoints": "T2",
        "noidem": "",
        "leaked-id": "T3",
    },
    "a3": {
        "startpos": "T1",
        "sealpos": "T1",
        "oldest": "T1 T2 T3",
        "observe": "T1 T3",
    },
    "a5": {
        "obslast": "T6 grid-entry-working grid-genesis-working",
        "sealmap": "T1 T3 T12",
        "seallast": "T1 T6",
        "sealhead": "T11 T13",
        "startidx": "TR",
        "startgroups": "TR",
        "startlast": "TR",
        "catlt": "T1 T3 T7 grid-entry-head grid-entry-working grid-genesis grid-genesis-working "
                 "grid-groups-working grid-one-group grid-singletons",
        "workge": "T11 grid-entry-head grid-genesis grid-groups grid-groups-working grid-one-group grid-singletons",
        "workcur": "T5 grid-entry-working grid-genesis-working grid-groups-working",
        "semgen": "T13 grid-entry-working grid-genesis-working grid-groups-working grid-singletons",
        "firstwins": "T12 TR grid-groups-working",
        "nomap": "T3 T12 TR grid-groups-working",
        "nohead": "",
        "op-bound": "grid-entry-head grid-entry-working grid-genesis grid-genesis-working grid-groups "
                    "grid-groups-working grid-one-group grid-singletons max-lookup-g4-op9007199254740991 "
                    "max-lookup-g4-op9007199254740992",
        "gen-bound": "max-head",
        "basis-first": "T14",
        "missing-first": "T14",
    },
    "a6": {"noadm": "T1 T3"},
    "a7": {
        "oldest-facts": "T7",
        "version": "T1 T3 T4 T7 append-head-number append-head-version-of-oldest",
        "count": "T1 T2 T3 T4 T5 T6 T7 T8 T9",
        "ordinal": "T1 T2 T3 T4 T5 T6 T7 T8 T9 append-event-gap append-head-number append-new-number "
                   "append-nonhead-number append-released-ok",
        "anyattempt": "T1 T2 T5 T6 T7 admit-appended-ordinal-bad append-event-first append-event-gap "
                      "append-event-repeat append-head-claimed-moved append-head-expires-moved "
                      "append-head-version-of-oldest append-head-version-skip append-new-number-version-2 "
                      "append-nonhead-from-head append-number-gap update-appended-ordinal-bad",
        "noobserve": "T3 T4",
        "noseal": "T1 T2 T3 T4 T5 T6 T7 T8 T9",
        "noshape": "append-claimed-after-expires append-ended-before-claimed append-ended-past-max "
                   "append-ended-while-active append-expires-past-max append-released-not-ended",
        "noshapeU": "admit-appended-shape-bad update-appended-shape-bad",
        "noordU": "admit-appended-ordinal-bad update-appended-ordinal-bad",
        "noscalar": "update-declined-without-reason update-reason-too-long update-reason-without-declined",
        "noclaim": "append-head-claimed-moved append-head-expires-moved",
        "leaked-overlay": "T8",
        "leaked-overlay-demand": "T9",
    },
    "a8": {
        "c06new": "T2",
        "c06any": "T2 T4 T5 T8 T10 T11",
        "c09nonew": "T7",
        "c09nogens": "T6 T10 repeat-whole",
        "obsnone": "T7",
        "keykind": "T2 T4 T5 T8 T10 T11 c06-committed c06-other-kind grid-alias-lengths grid-committed "
                   "grid-committed-new grid-late-groups",
        "keybytes": "T2 T4 T5 T8 T10 T11 c06-committed grid-alias-kinds grid-alias-lengths grid-committed "
                    "grid-committed-new grid-late-groups",
        "keylenm": "T2 T4 T5 T8 T10 T11 c06-committed c06-wrong-length grid-alias-kinds grid-alias-lengths "
                   "grid-committed grid-committed-new grid-late-groups",
        "haskind": "T6 c09-other-kind c09-profile grid-alias-kinds grid-alias-lengths grid-committed "
                   "grid-committed-new grid-genesis-new grid-late-groups grid-new-only",
        "hasprof": "T6 T7 T10 c09-committed c09-new c09-profile-as-challenge grid-alias-kinds grid-alias-lengths "
                   "grid-committed grid-committed-new grid-genesis-new grid-late-groups grid-new-only repeat-whole",
        "haslen": "T6 T7 T10 c09-committed c09-new c09-profile grid-alias-kinds grid-alias-lengths grid-committed "
                  "grid-committed-new grid-genesis-new grid-late-groups grid-new-only repeat-whole",
        "haslenm": "T6 T7 T10 c09-committed c09-new c09-profile c09-wrong-length grid-alias-kinds "
                   "grid-alias-lengths grid-committed grid-committed-new grid-genesis-new grid-late-groups "
                   "grid-new-only repeat-whole",
        "notenone": "T7 c09-new grid-alias-kinds grid-alias-lengths grid-committed-new grid-genesis-new "
                    "grid-late-groups grid-new-only",
        "c06true": "T2 T4 T5 T8 T10 T11 c06-never-seen c06-new c06-other-kind c06-wrong-length grid-alias-kinds "
                   "grid-alias-lengths grid-committed grid-committed-new grid-genesis grid-genesis-new "
                   "grid-late-groups grid-new-only",
        "c09true": "T2 T4 T5 T6 T7 T8 T10 T11 c09-never-seen c09-other-kind c09-profile-as-challenge "
                   "c09-wrong-length grid-alias-kinds grid-alias-lengths grid-committed grid-committed-new "
                   "grid-genesis grid-genesis-new grid-late-groups grid-new-only",
        "repeat-unvisited": "T6 T7 repeat-broken",
    },
}


def outcomes(argv: list[str], prefix: str) -> dict[str, bool]:
    """Every line "PREFIX NAME PASS|FAIL ..." of one suite; a suite that prints none is a harness failure."""
    run = subprocess.run(argv, capture_output=True, text=True, check=False)
    rows = [line.split() for line in run.stdout.splitlines() if line.startswith(prefix + " ")]
    found = {words[1]: words[2] == "PASS" for words in rows if len(words) > 2 and words[2] in ("PASS", "FAIL")}
    if not found or (run.returncode != 0) != (not all(found.values())):
        sys.exit(f"section-a {prefix}: rc {run.returncode}, {len(found)} verdicts: {(run.stdout + run.stderr)[-400:]}")
    return found


def failing(family: str) -> tuple[set[str], int]:
    found = outcomes([sys.executable, "-I", f"tests/store/model/{family}-cases.py", ".lake/build/bin/fvapi", ".lake/blind"],
                     f"{family}-case")
    if family in SEAMS:
        found |= outcomes([f".lake/build/bin/fvapi-store-{family}-seam"], f"{family}-seam")
    return {name for name, passed in found.items() if not passed}, len(found)


def build(family: str) -> str | None:
    targets = ["fvapi"] + ([f"fvapi-store-{family}-seam"] if family in SEAMS else [])
    run = subprocess.run(["lake", "build", *targets], capture_output=True, text=True, check=False)
    if run.returncode == 0:
        return None
    return "\n".join([line for line in (run.stdout + run.stderr).splitlines() if "error" in line][:6])


def driver() -> str:
    return hashlib.sha256(Path(".lake/build/bin/fvapi").read_bytes()).hexdigest()


def clean(families: list[str]) -> int:
    bad = 0
    for family in families:
        if (error := build(family)) is not None:
            sys.exit(f"section-a clean {family}: build: {error}")
        lost, count = failing(family)
        bad += bool(lost)
        print(f"section-a clean {family} {'pass' if not lost else 'FAIL'} of={count} {' '.join(sorted(lost))}", flush=True)
    return bad


def mutate(family: str, name: str) -> int:
    path, pairs = MUTANTS[family][name]
    source = Path(path)
    text = original = source.read_text(encoding="utf-8")
    for anchor, replacement in pairs:
        if text.count(anchor) != 1:
            print(f"section-a {family} {name} ANCHOR count={text.count(anchor)} {anchor[:70]!r}", flush=True)
            return 1
        text = text.replace(anchor, replacement)
    start = time.monotonic()
    try:
        source.write_text(text, encoding="utf-8")
        error = build(family)
        if error is not None:
            print(f"section-a {family} {name} BUILD {error}", flush=True)
            return 1
        sha = driver()[:8]
        lost, count = failing(family)
    finally:
        source.write_text(original, encoding="utf-8")
    want = set(KILLS.get(family, {}).get(name, "?").split())
    same = lost == want
    print(f"section-a {family} {name} {'ok' if same else 'DIFF'} driver={sha} of={count} s={time.monotonic() - start:.0f} "
          f"kills={' '.join(sorted(lost)) or '-'}"
          + ("" if same else f" | unexpected={' '.join(sorted(lost - want)) or '-'} missing={' '.join(sorted(want - lost)) or '-'}"),
          flush=True)
    return 0 if same else 1


def main(argv: list[str]) -> int:
    names = [(family, name) for family, rows in MUTANTS.items() for name in rows]
    picked = argv[1:]
    if argv[:1] == ["list"] and not picked:
        for family, name in names:
            print(family, name, MUTANTS[family][name][0], "=", KILLS.get(family, {}).get(name, "?") or "-")
        return 0
    if argv[:1] not in (["clean"], ["run"]) or any(
            word not in MUTANTS and (argv[0] == "clean" or word not in [n for _, n in names]) for word in picked):
        print(__doc__, file=sys.stderr)
        return 2
    selected = [(family, name) for family, name in names if not picked or family in picked or name in picked]
    bad = clean([family for family in MUTANTS if any(f == family for f, _ in selected)])
    if argv[0] == "clean":
        return 1 if bad else 0
    before = driver()
    bad += sum(mutate(family, name) for family, name in selected)
    if (error := build("a1")) is not None or driver() != before:
        print(f"section-a restore FAIL {error or 'another driver'}")
        bad += 1
    print(f"section-a mutants={len(selected)} bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
