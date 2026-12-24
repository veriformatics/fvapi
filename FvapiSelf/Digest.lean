import FvapiSpec.Digest

/-! Closed claims about the shipped statement-digest encoder (`docs/contracts/U5-lookup.md` D9), for
every hash function `H`; `fvapi-digest` passes SHA-256. -/

namespace FvapiSelf.Digest

open Lean FvapiSpec.Digest

/-- Every answer of the shipped encoder, under any limits, is the reviewed definition's result: the
same digest or the same refusal. -/
def DigestExact : Prop :=
  ∀ (H : ByteArray → ByteArray) (us : List Name) (type : Expr) (lim : FvapiLean.Digest.Limits),
    Agrees (FvapiLean.Digest.statement H us type lim) (statement (onBytes H) us type)

/-- A type of at most `visits` nodes and `depth` levels always gets a digest or a refusal. -/
def DigestAnswered : Prop :=
  ∀ (H : ByteArray → ByteArray) (us : List Name) (type : Expr) (lim : FvapiLean.Digest.Limits),
    nodes type ≤ lim.visits → height type ≤ lim.depth →
      FvapiLean.Digest.statement H us type lim ≠ .tooLarge

/-- Two statements with equally many universe labels and one `canon` never get two digests, each
side under its own limits: metadata, binder and let labels, binder info, the nondependency flag and
a consistent renaming of the universe labels change nothing. -/
def DigestErasure : Prop :=
  ∀ (H : ByteArray → ByteArray) (us vs : List Name) (s t : Expr)
    (lim lim' : FvapiLean.Digest.Limits) (x y : ByteArray),
    us.length = vs.length → canon us s = canon vs t →
      Answers (FvapiLean.Digest.statement H us s lim) x →
        Answers (FvapiLean.Digest.statement H vs t lim') y → x = y

/-- A digest's text is `sd1:` + two lowercase hex digits per byte: 64 for a 32-byte hash. -/
def DigestText : Prop :=
  ∀ digest : ByteArray,
    (FvapiLean.Digest.text digest).toList = text digest.data.toList ∧
      (digest.size = 32 → (FvapiLean.Digest.text digest).length = 68)

end FvapiSelf.Digest
