import FvapiProof.Lookup.Record
import FvapiProof.Store.N22Fixture

/-! How long the texts are that a lookup tells: `Fvapi.Json.printSize` of names, entries, lists +
records, each no more than a number. -/
namespace FvapiProof.Lookup.Sizes

open Fvapi.Json (Value printSize strSize listSize)
open FvapiSpec.Store
open FvapiSpec.Json (escapeChar maxStringBytes)
open FvapiSpec.StoreModel (toKeys toEntryId)
open FvapiProof.Json.Size
open FvapiProof.Lookup.Forms
open FvapiProof.Store.N22Fixture.Split (split_is utf8ByteSize_ofList width width_append)

/-! ## Texts in parts -/

/-- A text in two parts, put together again. -/
theorem split_back {s one two : String} (parts : s.splitOn ":" = [one, two]) :
    s.toList = one.toList ++ ':' :: two.toList := by
  rw [show (":" : String) = String.ofList [':'] from rfl, split_is (by decide)] at parts
  have whole := List.intercalate_splitOn ':' (xs := s.toList)
  match found : s.toList.splitOn ':' with
  | [] => rw [found] at parts; cases parts
  | [_] => rw [found] at parts; cases parts
  | _ :: _ :: _ :: _ => rw [found] at parts; cases parts
  | [a, b] =>
    rw [found] at parts whole
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at parts
    rw [← parts.1, ← parts.2, String.toList_ofList, String.toList_ofList, ← whole]
    simp

/-! ## Names -/

/-- A character that is printed as it is. -/
def plain (c : Char) : Bool := unreserved c || c == ':' || c == '/'

private theorem plain_small : ∀ n : Fin 128, plain (Char.ofNat n.val) = true →
    escapeChar (Char.ofNat n.val) = String.utf8EncodeChar (Char.ofNat n.val) := by decide

theorem plain_ascii {c : Char} (is : plain c = true) : c.toNat < 128 := by
  simp only [plain, unreserved, lowerDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at is
  have high : ∀ {d : Char}, c ≤ d → d.toNat < 128 → c.toNat < 128 := fun le less =>
    Nat.lt_of_le_of_lt le less
  rcases is with (((((((⟨_, upper⟩ | ⟨_, upper⟩) | ⟨_, upper⟩) | rfl) | rfl) | rfl) | rfl) |
    rfl) | rfl
  · exact high upper (by decide)
  · exact high upper (by decide)
  · exact high upper (by decide)
  all_goals decide

theorem plain_size {text : String} (all : ∀ c ∈ text.toList, plain c = true) :
    printSize (.str text) = text.utf8ByteSize + 2 := by
  have encoded := congrArg ByteArray.size (String.utf8Encode_toList (b := text))
  have length : (text.toList.flatMap String.utf8EncodeChar).length = text.utf8ByteSize := by
    simpa [List.utf8Encode] using encoded
  have same : text.toList.flatMap escapeChar = text.toList.flatMap String.utf8EncodeChar := by
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun c inside => ?_)
    have is := all c inside
    have small := plain_small ⟨c.toNat, plain_ascii is⟩
    simp only [Char.ofNat_toNat] at small
    exact small is
  rw [printSize_canonical]
  simp only [FvapiSpec.Json.canonical, FvapiSpec.Json.strText, same, List.length_cons,
    List.length_append, List.length_nil, length]

theorem hex_plain {n : Nat} {text : String} (hex : Hex n text) :
    ∀ c ∈ text.toList, plain c = true := by
  intro c inside
  have is := List.all_eq_true.mp hex.2 c inside
  simp only [lowerHex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at is
  simp only [plain, unreserved, lowerDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases is with ⟨low, high⟩ | is
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨low, Char.le_trans high
      (by decide)⟩)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr is)))))))

theorem ident_size {text : String} (is : ScalarDenotes .ident (.str text)) :
    printSize (.str text) ≤ 130 := by
  rw [plain_size fun c inside => by
    have is := List.all_eq_true.mp is.2.1 c inside
    simp only [Bool.or_eq_true] at is
    simp only [plain, unreserved, Bool.or_eq_true]
    rcases is with ((is | is) | is) | is
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl is))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr is)))))
    · exact .inl (.inl (.inl (.inl (.inr is))))
    · exact .inl (.inl (.inr is))]
  have := is.1.2
  omega

theorem token_size {text : String} (is : ScalarDenotes .token (.str text)) :
    printSize (.str text) ≤ 130 := by
  rw [plain_size fun c inside => by
    simp only [plain, List.all_eq_true.mp is.2 c inside, Bool.true_or]]
  have := is.1.2
  omega

theorem hex_size {n : Nat} {text : String} (hex : Hex n text) : printSize (.str text) = n + 2 := by
  rw [plain_size (hex_plain hex), hex.1]

/-- A digest's text: its tag, a colon, 64 digits. -/
theorem digest_width {text : String} (is : ScalarDenotes .digest (.str text)) :
    text.utf8ByteSize ≤ 81 ∧ ∀ c ∈ text.toList, plain c = true := by
  simp only [ScalarDenotes] at is
  split at is
  · rename_i tag hash parts
    have whole := split_back parts
    obtain ⟨short, letters, hex⟩ := is
    refine ⟨?_, fun c inside => ?_⟩
    · have sizes := utf8ByteSize_ofList text.toList
      have tags := utf8ByteSize_ofList tag.toList
      have hashes := utf8ByteSize_ofList hash.toList
      rw [String.ofList_toList] at sizes tags hashes
      rw [whole, width_append, width, ← tags, ← hashes, show (':' : Char).utf8Size = 1 from rfl]
        at sizes
      have := short.2
      have := hex.1
      omega
    · rw [whole] at inside
      rcases List.mem_append.mp inside with inside | inside
      · have is := List.all_eq_true.mp letters c inside
        simp only [plain, unreserved, is, Bool.true_or]
      · rcases List.mem_cons.mp inside with rfl | inside
        · decide
        · exact hex_plain hex c inside
  · exact is.elim

theorem digest_size {text : String} (is : ScalarDenotes .digest (.str text)) :
    printSize (.str text) ≤ 83 := by
  obtain ⟨short, letters⟩ := digest_width is
  rw [plain_size letters]
  omega

theorem number_size {n : Nat} (small : n ≤ maxNumber) : printSize (.int n) ≤ 16 := by
  rw [printSize_canonical]
  exact FvapiProof.Store.Formats.nonnegative_int_length_le n
    ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr small⟩

/-! ## Records -/

/-- Names that take no more than 28 bytes with their quotes: their places + the values. -/
theorem object_size {given : List (String × Value)} (names : List String)
    (named : given.map Prod.fst = names)
    (short : ∀ name ∈ names, (FvapiSpec.Json.strText name).length ≤ 28) :
    printSize (Value.object given) ≤
      2 + 30 * names.length + (given.map fun member => printSize member.2).sum := by
  subst named
  rw [printSize_object, List.length_map]
  have parts : (given.map memberSize).sum + given.length ≤
      30 * given.length + (given.map fun member => printSize member.2).sum := by
    induction given with
    | nil => exact Nat.le_refl 0
    | cons member rest ih =>
      have ih := ih fun name inside => short name (List.mem_cons_of_mem _ inside)
      have here := short member.1 (List.mem_cons_self ..)
      rw [← strSize_eq] at here
      simp only [List.map_cons, List.sum_cons, List.length_cons, memberSize]
      omega
  omega

theorem entry_size {identity : EntryId} (valid : entryIdValid identity) :
    printSize (entryValue identity) ≤ 208 := by
  have id := ident_size valid.1
  have revision := number_size valid.2.2
  refine Nat.le_trans (object_size ["id", "revision"] rfl (by decide)) ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  omega

/-- A list of entries by their names. -/
theorem entries_size {list : List EntryId} (valid : ∀ identity ∈ list, entryIdValid identity) :
    listSize (list.map entryValue) ≤ 209 * list.length := by
  rw [listSize_closed, List.length_map, List.map_map]
  have parts : (list.map (printSize ∘ entryValue)).sum ≤ 208 * list.length := by
    induction list with
    | nil => exact Nat.le_refl 0
    | cons identity rest ih =>
      have ih := ih fun other inside => valid other (List.mem_cons_of_mem _ inside)
      have here := entry_size (valid identity (List.mem_cons_self ..))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
      omega
  omega

private theorem maybe_size {name : String} {kind : Scalar} {given : Option String} {n : Nat}
    (valid : ∀ text ∈ given, ScalarDenotes kind (.str text))
    (small : ∀ {text}, ScalarDenotes kind (.str text) → printSize (.str text) ≤ n) :
    ((optionalValue name Value.str given).map fun member => printSize member.2).sum ≤ n := by
  cases given with
  | none => exact Nat.zero_le _
  | some text =>
    show printSize (.str text) + 0 ≤ n
    exact small (valid text rfl)

/-! ## A request's keys -/

private theorem one_name {α : Type} (name : String) (f : α → Value) (given : Option α) :
    ((optionalValue name f given).map Prod.fst).Sublist [name] := by
  cases given with
  | none => exact List.nil_sublist _
  | some _ => exact List.Sublist.refl _

private theorem key_names (keys : Keys) : ((optionalValue "spec_id" Value.str keys.spec ++
    optionalValue "artifact_sha256" Value.str keys.artifact ++
    optionalValue "statement_digest" Value.str keys.statement).map Prod.fst).Sublist
      ["spec_id", "artifact_sha256", "statement_digest"] := by
  simp only [List.map_append]
  exact ((one_name _ _ _).append (one_name _ _ _)).append (one_name _ _ _)

theorem keys_size {keys : Keys} (valid : keys.Valid) : printSize (keysValue keys) ≤ 371 := by
  have names := key_names keys
  refine Nat.le_trans (object_size _ rfl fun name inside => ?_) ?_
  · have : ∀ name ∈ ["spec_id", "artifact_sha256", "statement_digest"],
        (FvapiSpec.Json.strText name).length ≤ 28 := by decide
    exact this name (names.subset inside)
  · have count := names.length_le
    have spec := maybe_size (name := "spec_id") valid.1 ident_size
    have artifact := maybe_size (name := "artifact_sha256") (kind := .sha256) valid.2.1
      fun is => Nat.le_of_eq (hex_size is)
    have statement := maybe_size (name := "statement_digest") valid.2.2 digest_size
    simp only [List.map_append, List.sum_append, List.length_append, List.length_map,
      List.length_cons, List.length_nil] at count ⊢
    omega

theorem keys_fits {d : Nat} {keys : Keys} (valid : keys.Valid) : Fits (d + 1) (keysValue keys) := by
  have names := key_names keys
  refine object_fits _ rfl (names.nodup (by decide)) (fun name inside => ?_) fun given inside => ?_
  · have : ∀ name ∈ ["spec_id", "artifact_sha256", "statement_digest"],
        name.utf8ByteSize ≤ maxStringBytes := by decide
    exact this name (names.subset inside)
  · have maybe : ∀ {name : String} {given : Option String},
        (∀ text ∈ given, text.utf8ByteSize ≤ maxStringBytes) →
        ∀ member ∈ optionalValue name Value.str given, Fits d member.2 := by
      intro name given short member inside
      cases given with
      | none => cases inside
      | some text =>
        obtain rfl := List.mem_singleton.mp inside
        exact fits_str (short text rfl)
    rcases List.mem_append.mp inside with inside | inside
    · rcases List.mem_append.mp inside with inside | inside
      · exact maybe (fun text is => Nat.le_trans (valid.1 text is).1.2 (by decide)) _ inside
      · exact maybe (fun text is => by rw [(valid.2.1 text is).1]; decide) _ inside
    · exact maybe (fun text is => Nat.le_trans (digest_width (valid.2.2 text is)).1 (by decide)) _
        inside

end FvapiProof.Lookup.Sizes
