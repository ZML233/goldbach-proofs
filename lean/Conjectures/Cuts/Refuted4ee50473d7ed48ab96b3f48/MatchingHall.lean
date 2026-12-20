import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Bounded
import Mathlib.Combinatorics.Hall.Finite

namespace Drift.Matching

open Finset

/-- A weighted Hall criterion. The weights are the same in both incidence sums. -/
theorem weighted_hall {S : Finset ℕ} {E : ℕ → Finset ℕ} {w : ℕ → ℕ → ℕ} {d : ℝ}
    (hd : 0 < d)
    (hl : ∀ y ∈ S, d ≤ ((∑ p ∈ E y, w y p : ℕ) : ℝ))
    (hr : ∀ p ∈ S.biUnion E, ((∑ y ∈ S with p ∈ E y, w y p : ℕ) : ℝ) ≤ d) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑S ∧ ∀ y ∈ S, f y ∈ E y := by
  let R : S → Finset ℕ := fun y => E y
  have hs (A : Finset S) : A.card ≤ (A.biUnion R).card := by
    let T := A.image (fun y => y.val)
    let P := A.biUnion R
    have hT : T ⊆ S := by
      exact image_subset_iff.mpr fun x _ => x.property
    have hP : P ⊆ S.biUnion E := by
      intro p hp
      obtain ⟨x, _, hx⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨x, x.property, hx⟩
    have sub (y : ℕ) (hy : y ∈ T) : E y ⊆ P := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact fun _ hp => mem_biUnion.mpr ⟨x, hx, hp⟩
    have hsum : (∑ y ∈ T, ∑ p ∈ E y, w y p) ≤ ∑ p ∈ P, ∑ y ∈ S with p ∈ E y, w y p := by
      calc
        _ = ∑ y ∈ T, ∑ p ∈ P, if p ∈ E y then w y p else 0 := by
          apply sum_congr rfl
          intro y hy
          rw [← sum_filter]
          congr 1
          ext p
          exact ⟨fun h => mem_filter.mpr ⟨sub y hy h, h⟩, fun h => (mem_filter.mp h).2⟩
        _ ≤ _ := by
          rw [sum_comm]
          apply sum_le_sum
          intro p _
          rw [← sum_filter]
          exact sum_le_sum_of_subset (filter_subset_filter _ hT)
    have hcast : (T.card : ℝ) * d ≤ P.card * d := by
      calc
        _ = ∑ _y ∈ T, d := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ T, ((∑ p ∈ E y, w y p : ℕ) : ℝ) :=
          sum_le_sum fun y hy => hl y (hT hy)
        _ ≤ ∑ p ∈ P, ((∑ y ∈ S with p ∈ E y, w y p : ℕ) : ℝ) := by
          simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hsum
        _ ≤ ∑ _p ∈ P, d := sum_le_sum fun p hp => hr p (hP hp)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hnat := (Nat.cast_le (α := ℝ)).mp (le_of_mul_le_mul_right hcast hd)
    rw [show T.card = A.card from card_image_of_injective A Subtype.val_injective] at hnat
    exact hnat
  obtain ⟨f, hf, hE⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' R).mp hs
  refine ⟨fun y => if h : y ∈ S then f ⟨y,h⟩ else 0, ?_, ?_⟩
  · intro x hx y hy he
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [dite_eq_left hx, dite_eq_left hy] at he
    exact congrArg Subtype.val (hf he)
  · intro y hy
    simp only [dite_eq_left hy]
    exact hE ⟨y,hy⟩

end Drift.Matching
