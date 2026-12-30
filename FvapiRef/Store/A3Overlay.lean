import Fvapi.Store.A3Overlay
import FvapiRef.Store.GraphBy
import FvapiRef.Store.Prepare

namespace Fvapi.Store

/-- The driver's construction checker: the K7 step checker with the `.attempts` positions read
from `ov` (the decision's tentative overlay = the proposal's). -/
def constructionValidA3 (gens : GenIndex) (base : State) (ov : A3Overlay) : ConstructionChecker :=
  fun hash input proposal cache => constructionValidStepK
    (expectedStreamGenerationBy ov.positions.first? (introducedGenerationIdx gens base proposal)
      proposal) hash input proposal cache

/-- SW-A6: the driver's construction checker = `constructionValidA3` with the NEW-root meaning over
the serial step's delta + SW-A7's exact row encoder (count = the tentative overlay's attempt facts;
`FvapiProof.Store.A6Meaning`). -/
def constructionValidA6 (gens : GenIndex) (base : State) (ov : A3Overlay) : ConstructionChecker :=
  fun hash input proposal cache => constructionValidA6K
    (expectedStreamGenerationBy ov.positions.first? (introducedGenerationIdx gens base proposal)
      proposal) (fun row => ov.points.facts.countAfter row) hash input proposal cache

/-- The driver's build: `prepareRecordsIdx` with the old row + its attempt positions read from
`ov` (the serial prestate's overlay). -/
def prepareRecordsA3 (gens : GenIndex) (base : State) (founder : String) (hash : Hash)
    (ov : A3Overlay) : State → CandidateData → State → Result → Except ReadError CandidateData :=
  prepareRecordsBy (fun _ => latestRowA3 ov)
    (fun state => expectedStreamGenerationBy ov.positions.first?
      (introducedGenerationIdx gens base state) state)
    (introducedGenerationIdx gens base) founder hash

end Fvapi.Store
