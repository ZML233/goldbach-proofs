import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Ordinary

/-!
Converting an estimate for the total number of failed consecutive pairs
into the per-predecessor budget of `Ordinary.Data`. Only the left list
of each consecutive pair of rows is shortened. A retained candidate's
forbidden list is still measured in the original right list.
-/

namespace GN06.Ordinary
open GN06.Segments Finset

noncomputable section
open scoped Classical

variable {s j R lower N H : ℕ} {S : Segment}
  {G : GridStep.Grid S s} {P : Layout} {I T : Finset ℕ}
  {X : ℕ → Translate.Supply.Anchor s} {Y : ℕ → ℤ}
  {A₀ : ℕ → Duo} {Z : ℕ → Finset Duo} {bad : ℕ → Duo → Finset Duo}

/-- For a bad relation on two lists use the right-hand fiber as the
forbidden set. Counting all failed ordered pairs gives its total size. -/
theorem bad_card {α β : Type*} (A : Finset α) (B : Finset β) (fail : α → β → Prop)
    [∀ x, DecidablePred (fail x)] :
    ((A ×ˢ B).filter (fun z => fail z.1 z.2)).card =
      ∑ x ∈ A, (B.filter (fail x)).card := by
  rw [card_filter,sum_product]
  apply sum_congr rfl
  intro x _
  rw [card_filter]

section Trimming

/-- Remove all predecessors with more than H forbidden successors.
The total number of forbidden ordered pairs may be estimated before
any retained pair is known. -/
theorem trim_card {α β : Type*} (Z : Finset α) (bad : α → Finset β)
    {H D : ℕ} (h : ∑ x ∈ Z, (bad x).card ≤ D * (H+1)) :
    Z.card ≤ (Z.filter (fun x => (bad x).card ≤ H)).card + D := by
  let B := Z.filter (fun x => ¬ (bad x).card ≤ H)
  have hc : B.card * (H+1) ≤ D * (H+1) := by
    calc
      _ = ∑ _x ∈ B, (H+1) := by simp
      _ ≤ ∑ x ∈ B, (bad x).card := sum_le_sum (fun x hx =>
        Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hx).2))
      _ ≤ ∑ x ∈ Z, (bad x).card := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ D * (H+1) := h
  have hl := Nat.le_of_mul_le_mul_right hc (Nat.succ_pos _)
  have heq : (Z.filter (fun x => (bad x).card ≤ H)).card + B.card = Z.card :=
    card_filter_add_card_filter_not _
  omega

theorem PairPool.mono {D D' : Finset Duo} (h : PairPool R lower N D) (hs : D' ⊆ D) :
    PairPool R lower N D' :=
  ⟨fun j => (card_le_card (image_mono _ hs)).trans (h.width j),
    fun j _ hx _ hy => h.short j _ (hs hx) _ (hs hy), fun _ hx => h.valid _ (hs hx)⟩

theorem Allowed.mono {Z' : ℕ → Finset Duo} {x : Duo} {n : ℕ}
    (h : Allowed T A₀ Z' n x) (hs : Z' n ⊆ Z n) : Allowed T A₀ Z n x :=
  ⟨fun hn => ⟨hs (h.1 hn).1,(h.1 hn).2⟩,h.2⟩

/-- A sufficient local condition stated with a total bound on
exceptional pairs at each pair of consecutive free rows. -/
theorem Data.of_sparse {value : ℕ → ℕ} {D : ℕ}
    (hv : P.value = value)
    (hl : ∀ x ∈ Z 0, ∀ y ∈ Z (copies (advance j)), Wide x → Wide y →
      (withEnds P x y).Low (2^s) (advance j))
    (hz : ∀ i ∈ freeRows G (advance j) I,
      PairPool (4*copies (advance j)) (scale (advance j)/2+1) N (Z i) ∧
      128 * copies (advance j) * N + H + D < (Z i).card)
    (hb : ∀ i ∈ freeRows G (advance j) I, i+1 ∈ freeRows G (advance j) I →
      ∑ x ∈ Z i, (bad i x).card ≤ D * (H+1))
    (hmid : ∀ i ∈ G.ordinary (advance j) I, ∀ x y,
      Allowed (freeRows G (advance j) I) (fun _ => (0,0)) Z i x →
      Allowed (freeRows G (advance j) I) (fun _ => (0,0)) Z (i+1) y →
      (i ∈ freeRows G (advance j) I → i+1 ∈ freeRows G (advance j) I → y ∉ bad i x) →
      ∀ t : Row.Slot,
      let a : Ends := fun l => Row.source S (gridRow G j I X Y i x) (l,t)
      let b : Ends := fun l => Row.target S (gridRow G j I X Y (i+1) y) (l,t)
      ∃ L : Finset ℕ, Pool (4*copies (advance j)) (scale (advance j)/2+1) a b L ∧
        (∀ c ∈ L, Local P (2^s) (advance j) a b c) ∧ 256 * copies (advance j) < L.card) :
    Data G j value I X Y := by
  let T := freeRows G (advance j) I
  let Z' : ℕ → Finset Duo := fun n => if n+1 ∈ T then
    (Z n).filter (fun x => (bad n x).card ≤ H) else Z n
  have hsub (i : ℕ) : Z' i ⊆ Z i := by
    unfold Z'
    split
    · exact filter_subset _ _
    · exact Subset.refl _
  refine ⟨P,Z',bad,N,H,hv,fun x hx y hy => hl x (hsub _ hx) y (hsub _ hy),?_,?_,?_⟩
  · intro i hi
    obtain ⟨hpool,hn⟩ := hz i hi
    refine ⟨hpool.mono (hsub _),?_⟩
    unfold Z'
    split
    next h =>
      have := trim_card (Z i) (bad i) (hb i hi h)
      omega
    next => omega
  · intro i _ hi x hx
    rw [show Z' i = _ from ite_eq_left hi] at hx
    exact (mem_filter.mp hx).2
  · intro i hi x y hx hy
    exact hmid i hi x y (hx.mono (hsub _)) (hy.mono (hsub _))

end Trimming


end
end GN06.Ordinary
