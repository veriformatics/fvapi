import FvapiLean.Certificate.Statement
import FvapiSpec.Check.Answer
import FvapiSpec.Check.Statement

/-! What is claimed of a checker's answer on the service's side (domain Check; contract
`docs/contracts/U10-check.md` H1–H9): the kit's reader, the bytes in chunks, the program's line, the
theorem of a certificate; how a verdict is known, what is recorded + told, which bytes a name
gives. -/
namespace FvapiSelf.Check

open Fvapi.Check (Known certifying knownBy)
open Fvapi.Serve.Checking (check)
open Fvapi.Serve.Giving (give)
open FvapiSpec.Check
open FvapiSpec.Store (errorRank maxNumber numberAt textAt)
open FvapiSpec.Store.Formats (Convert.hash Convert.world)
open FvapiSpec.StoreModel (toState)
open FvapiSpec.StoreReads (Ground Shown)

def Reads : Prop := FvapiSpec.Check.Reads
def Cuts : Prop := FvapiSpec.Check.Cuts
def Prints : Prop := FvapiSpec.Check.Prints

/-- H4: what the maker writes says it. -/
def States : Prop := FvapiSpec.Check.States fun checker bytes verdict output =>
  FvapiLean.Certificate.statement checker (Fvapi.Check.chunks bytes.data.toList) verdict
    output

/-- H5: the word for a verdict is that of the reviewed text; a certificate's name is given only for
one that comparator + kernels have passed for this very answer + that lies in its place, + it is
given wherever the world does its part; a refusal is told iff one of them said just that no to a
certificate for this very answer: never for want of time, never swallowed. Every run ends so. -/
def Labels : Prop :=
  (∀ tried known, knownBy tried = known ↔ KnownBy tried known) ∧
  ∀ state profile errand input verdict output log out,
    FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)) →
    FvapiSpec.Client.Runs (certifying state profile errand input verdict output) log out →
      ∃ result, out = .ok result ∧
      (∀ sha256, result = .ok sha256 → ∃ trial runs,
        Backed state profile errand input verdict output log sha256 trial runs) ∧
      (∀ causes, result = .error causes → causes ≠ [] ∧ ∀ cause, Refusal cause →
        (cause ∈ causes ↔ Refused state profile errand input verdict output log cause)) ∧
      (Willing errand log → ∃ sha256, result = .ok sha256)

/-- H6 + H7: whatever everything outside does, the store is given nothing but the refusal that
holds over the root of that very turn, or the answer that a worker has brought; nothing else is
given to it behind one, unless it refused that one unread; of one that it has kept the caller is
told just that, or that he cannot be sure; he is told nothing else than what it has kept. -/
def Keeps : Prop :=
  ∀ hash dir limits engine course budget ask attempts outcome log,
    Ground hash dir limits engine → Course.Honest hash dir course → Proper hash ask →
    (check hash (scripted course) budget ask attempts).run [] = (outcome, log) →
    (∀ before root sources command answer after,
      log = before ++ .submitted root sources command answer :: after →
      ∃ told, Submits hash budget ask before root sources command told ∧
        (Stale answer ∨ ∀ event ∈ after, ∃ yes, event = .still yes) ∧
        ((Event.submitted root sources command answer).kept →
          outcome = .told told.1 told.2 ∨ ∃ error, outcome = .failed error true)) ∧
    ((∃ status value, outcome = .told status value ∧ ∃ event ∈ log, event.kept) ∨
      ∃ error unsure, outcome = .failed error unsure)

/-- Where everything outside does its part, a check is answered: refusal or reply is told, whatever
else comes into the store in the meantime; also where the entry itself comes, but for the last
attempt. Every root that a store shows can be where such a course begins. -/
def Answers : Prop :=
  (∀ hash dir limits engine budget ask attempts calm, Ground hash dir limits engine →
    Proper hash ask → calm < attempts → ∀ course : Course, course.Good hash dir ask calm →
      ∃ status value log,
        (check hash (scripted course) budget ask attempts).run [] = (.told status value, log)) ∧
  ∀ hash dir ask calm root, Shown hash dir root → ∃ course : Course,
    course.Honest hash dir ∧ course.Good hash dir ask calm ∧ course.look [] = .ok root

/-- H6, the store's side: over the root that it was made for, no guard of the reviewed store speaks
against such a command; the ids that are drawn for it + the ends of the counters alone are left.
`Held` = its references lead to the records that came with it. -/
def Taken : Prop :=
  ∀ hash dir limits engine budget ask before root sources command told load address now tape,
    Ground hash dir limits engine → Shown hash dir root → Proper hash ask →
    (∀ seen, .looked seen ∈ before → Shown hash dir seen) →
    Submits hash budget ask before root sources command told → Held hash sources load →
    numberAt ask.context "received_ms" ≤ now → now ≤ maxNumber →
    ∃ meant, FvapiSpec.StoreServe.commandAt (Convert.hash hash) load address (toState root.state)
        command = .ok meant ∧
      ∀ error, FvapiSpec.Store.Fails FvapiSpec.Store.structuralPolicy (toState root.state) meant
        ⟨now, tape⟩ error → errorRank .entropyUnavailable ≤ errorRank error

/-- H8: such a reply is one that a client of the page reads: no check ends as the service's own
failure for the form of its answer. -/
def Fits : Prop :=
  ∀ hash dir limits engine budget ask before root sources command status value,
    Ground hash dir limits engine → Shown hash dir root → Proper hash ask →
    Submits hash budget ask before root sources command (status, value) →
      FvapiSpec.Serve.Reads .check status value

/-- H9: a name gives the bytes of the archive that has it, else those of the certificate behind an
answer to this very caller, just where its file is there with that SHA-256; it gives nothing just
where there is neither; a piece belongs to an archive alone. Everything else = a damaged file. -/
def Gives : Prop :=
  ∀ hash dir limits engine root files caller archive, Ground hash dir limits engine →
    Shown hash dir root →
    let digest := fun bytes => (hash bytes).hex
    let state := toState root.state
    let given := fun piece => Id.run (give hash (shelved (.ok root) files) caller archive piece)
    ∃ stored, FvapiSpec.Lookup.ArchiveKnown digest (Convert.world root.data.world) state.entries
        archive stored ∧
      (∀ bytes, given none = .object bytes ↔ stored = some bytes ∨
        stored = none ∧ Owns hash state caller archive ∧
          files .certificate archive none = .ok bytes ∧ digest bytes = archive) ∧
      (given none = .nothing ↔ stored = none ∧ ¬Owns hash state caller archive) ∧
      (∀ piece, (given (some piece) = .nothing ↔
          FvapiSpec.Lookup.PieceKnown digest stored piece .missing) ∧
        ∃ known, FvapiSpec.Lookup.PieceKnown digest stored piece known ∧
          ∀ bytes, given (some piece) = .object bytes ↔ ∃ size, known = .found size ∧
            files .piece piece (some size) = .ok bytes) ∧
      ∀ piece, (∃ bytes, given piece = .object bytes) ∨ given piece = .nothing ∨
        ∃ error, given piece = .failed error false ∧ textAt error "tag" = "damaged"

end FvapiSelf.Check
