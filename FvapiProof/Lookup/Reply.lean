import FvapiProof.Lookup.Lists

/-! What an answer says (`Fvapi.Lookup.Plan.reply`; contract `docs/contracts/U5-lookup.md` L3) = the
reviewed text. -/
open private Fvapi.Lookup.bundle Fvapi.Lookup.shows from Fvapi.Lookup

namespace FvapiProof.Lookup.Reply

open Fvapi.Json (Value)
open Fvapi.Store (BoundCollection SealedRoot)
open FvapiSpec.Lookup FvapiSpec.Store
open FvapiSpec.StoreModel (toEntry toKeys toState)
open FvapiProof.Lookup.Lists
open FvapiProof.Store.Formats (field_equal text_equal)

theorem optional_is {α : Type} (name : String) (f : α → Value) (given : Option α) :
    Fvapi.Store.optionalValue name f given = optionalValue name f given := by
  cases given <;> rfl

theorem bundle_is (payload : Value) : Fvapi.Lookup.bundle payload = bundleText payload := by
  unfold Fvapi.Lookup.bundle bundleText
  simp only [field_equal, text_equal]
  rfl

theorem told_each {β γ δ ε : Type} {relation : β → γ → Prop} {f : γ × δ → ε} {g : β × δ → ε}
    (same : ∀ one other beside, relation one other → f (other, beside) = g (one, beside)) :
    ∀ {ones : List β} {others : List γ} (besides : List δ), RelatedLists relation ones others →
      (others.zip besides).map f = (ones.zip besides).map g
  | [], [], _, _ => rfl
  | [], _ :: _, _, related => related.elim
  | _ :: _, [], _, related => related.elim
  | _ :: _, _ :: _, [], _ => rfl
  | one :: _, other :: _, beside :: besides, related => by
    simp only [List.zip_cons_cons, List.map_cons, same one other beside related.1,
      told_each same besides related.2]

theorem told_beside {α β γ δ ε : Type} {relation : β → γ → Prop} {f : α × γ × δ → ε}
    {g : α × β × δ → ε}
    (same : ∀ x one other beside, relation one other → f (x, other, beside) = g (x, one, beside)) :
    ∀ (xs : List α) {ones : List β} {others : List γ} (besides : List δ),
      RelatedLists relation ones others →
      (xs.zip (others.zip besides)).map f = (xs.zip (ones.zip besides)).map g
  | [], _, _, _, _ => rfl
  | _ :: _, [], [], _, _ => rfl
  | _ :: _, [], _ :: _, _, related => related.elim
  | _ :: _, _ :: _, [], _, related => related.elim
  | _ :: _, _ :: _, _ :: _, [], _ => rfl
  | x :: xs, one :: _, other :: _, beside :: besides, related => by
    simp only [List.zip_cons_cons, List.map_cons, same x one other beside related.1,
      told_beside same xs besides related.2]

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String} {root : SealedRoot} {ask : Fvapi.Lookup.Ask} {asker : String}

theorem shows_is {list : Listing} {made : BoundCollection × Fvapi.Store.Page}
    (has : Has hash dir limits engine root asker list made) (count items : String)
    (cursor : Option String) :
    Fvapi.Lookup.shows count items made.2 cursor = list.shown count items cursor := by
  unfold Fvapi.Lookup.shows Listing.shown
  rw [has.total, has.items, optional_is]

theorem reply_is {state : State} {order : Keys → List EntryId} {made : Fvapi.Lookup.Plan}
    (related : RelatedLists (Has hash dir limits engine root asker) (listings ask order) made.lists)
    (hit : made.hit.map toEntry = (order (toKeys ask.keys)).head?.bind (entryAt state))
    (cursors : List (Option String)) (told : Value) : made.reply ask cursors told =
      reply state ask order cursors (field (field (field told "result") "row") "payload") := by
  unfold Fvapi.Lookup.Plan.reply reply
  dsimp only
  rw [← hit]
  cases made.hit with
  | none =>
    dsimp only [Option.map_none]
    rw [each_single, List.zip_map_left, List.zip_map_left, List.zip_map_right, List.map_map,
      List.map_map]
    rw [told_beside (g := (fun x : (String × String × Keys) × Listing × Option String =>
      jsonObject ([("key", .str x.1.1), ("value", .str x.1.2.1)] ++
        x.2.1.shown "matched_count" "matched" x.2.2)) ∘
          Prod.map (fun given : String × String × Fvapi.Store.Keys =>
            (given.1, given.2.1, toKeys given.2.2)) id) ?_ _ _ related]
    · simp only [field_equal]
      rfl
    · intro x one other beside has
      dsimp only [Function.comp_apply, Prod.map]
      rw [shows_is has]
      rfl
  | some entry =>
    dsimp only [Option.map_some]
    rw [bundle_is]
    rw [List.zip_map_left, List.map_map]
    have lists := told_each (f := fun x : (BoundCollection × Fvapi.Store.Page) × Option String =>
        ("other_matches", Value.object (Fvapi.Lookup.shows "count" "items" x.1.2 x.2)))
      (g := fun x => ("other_matches", jsonObject (x.1.shown "count" "items" x.2)))
      (fun one other beside has => by dsimp only; rw [shows_is has]; rfl) cursors related
    exact congrArg (fun lists => Fvapi.Lookup.Reply.mk 200 (jsonObject ([("outcome", .str "hit"),
      ("entry", .str entry.identity.id), ("revision", .int entry.identity.revision),
      ("bundle", bundleText entry.payload)] ++ lists))) lists

end FvapiProof.Lookup.Reply
