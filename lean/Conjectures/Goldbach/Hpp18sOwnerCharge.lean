import Mathlib

theorem Conjectures.Goldbach.Hpp18sOwnerCharge : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (p : ℕ → ℕ),
      let R := fun i => X.filter (fun x => x < i ∧ Nat.Prime (i-x))
      let U := T.biUnion R
      let ok := fun f : ℕ → ℕ => ∀ x ∈ U, f x ∈ T ∧ x ∈ R (f x)
      let L := fun (f : ℕ → ℕ) (i : ℕ) => (U.filter (fun x => f x = i)).card
      (∀ f, ok f → (∑ i ∈ T.filter (fun i => ∀ x ∈ R i, ¬ Nat.Prime x), L f i) ≤
        (U.filter (fun x => ¬ Nat.Prime x)).card) ∧
      ∃ f, ok f ∧ ∀ t : ℕ,
        (∑ i ∈ T.filter (fun i => t ≤ p i), L f i) =
          ((T.filter (fun i => t ≤ p i)).biUnion R).card) := by
  classical
  intro T X p R U ok L
  have fibers (f : ℕ → ℕ) (J : Finset ℕ) :
      (∑ i ∈ J, L f i) = (U.filter (fun x => f x ∈ J)).card :=
    Finset.sum_card_fiberwise_eq_card_filter U J f
  constructor
  · intro f hf
    rw [fibers]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxU,hfRow⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxU, (Finset.mem_filter.mp hfRow).2 x (hf x hxU).2⟩
  · have available (x : ℕ) : ∃ i : ℕ, x ∈ U →
        i ∈ T ∧ x ∈ R i ∧ ∀ j ∈ T, x ∈ R j → p j ≤ p i := by
      by_cases hx : x ∈ U
      · obtain ⟨j,hj,hjx⟩ := Finset.mem_biUnion.mp hx
        have hRows : (T.filter (fun i => x ∈ R i)).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,hjx⟩⟩
        obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (T.filter (fun i => x ∈ R i)) p hRows
        obtain ⟨hiT,hix⟩ := Finset.mem_filter.mp hi
        exact ⟨i, fun _ => ⟨hiT,hix,fun k hk hkx => hmax k (Finset.mem_filter.mpr ⟨hk,hkx⟩)⟩⟩
      · exact ⟨0, fun h => (hx h).elim⟩
    choose f hf using available
    refine ⟨f, fun x hx => ⟨(hf x hx).1,(hf x hx).2.1⟩, ?_⟩
    intro t
    rw [fibers]
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨hxU,hxf⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨f x, hxf, (hf x hxU).2.1⟩
    · intro hx
      obtain ⟨j,hj,hjx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hjT,hjt⟩ := Finset.mem_filter.mp hj
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨j,hjT,hjx⟩
      exact Finset.mem_filter.mpr ⟨hxU, Finset.mem_filter.mpr
        ⟨(hf x hxU).1, hjt.trans ((hf x hxU).2.2 j hjT hjx)⟩⟩
