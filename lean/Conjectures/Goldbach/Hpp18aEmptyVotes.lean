import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open scoped BigOperators
theorem Conjectures.Goldbach.Hpp18aEmptyVotes : (by
  classical
  exact
    ∀ (B : Finset ℕ) (m : ℕ → ℕ) (v : ℕ → ℚ), (∀ i ∈ B, 0 < m i) →
      let ok := fun h : ℕ → ℕ => ∀ i ∈ B, h i ≤ m i
      let E := fun h : ℕ → ℕ => ∑ i ∈ B, |v i - (h i : ℚ)|
      let W := fun (T : Finset ℕ) (h : ℕ → ℕ) =>
        (B.filter (fun i => ¬ (i ∈ T ↔ 0 < h i))).card
      ∃ T ⊆ B, ∀ R ⊆ B, ∀ h, ok h → ∃ g, ok g ∧ E g ≤ E h ∧ W T h ≤ W R g) := by
  classical
  intro B m v hm
  dsimp only
  let T := B.filter (fun i => (1/2 : ℚ) ≤ v i)
  refine ⟨T, Finset.filter_subset _ _, ?_⟩
  intro R hR h hh
  let flip (i : ℕ) := (¬ (i ∈ T ↔ 0 < h i)) ∧ (i ∈ R ↔ 0 < h i)
  let g (i : ℕ) := if flip i then (if h i = 0 then 1 else 0) else h i
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hf : flip i
    · by_cases hz : h i = 0 <;> simp [g, hf, hz, Nat.succ_le_of_lt (hm i hi)]
    · simpa [g, hf] using hh i hi
  · apply Finset.sum_le_sum
    intro i hi
    by_cases hf : flip i
    · have ht : i ∈ T ↔ (1/2 : ℚ) ≤ v i := by simp [T, hi]
      by_cases hz : h i = 0
      · have hv : (1/2 : ℚ) ≤ v i := by
          have := hf.1
          simpa [hz, ht] using this
        simp only [g, hf, hz, ite_true, Nat.cast_one, Nat.cast_zero, sub_zero]
        rw [abs_of_nonneg (show 0 ≤ v i by linarith), abs_le]
        constructor <;> linarith
      · have hp : 0 < h i := Nat.pos_of_ne_zero hz
        have hv : v i < (1/2 : ℚ) := by
          have := hf.1
          simpa [hp, ht, not_le] using this
        have hh1 : (1:ℚ) ≤ (h i : ℚ) := by exact_mod_cast hp
        simp only [g, hf, hz, ite_true, ite_false, Nat.cast_zero, sub_zero]
        rw [abs_of_nonpos (show v i - (h i : ℚ) ≤ 0 by linarith), abs_le]
        constructor <;> linarith
    · simp [g, hf]
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hiB, ht⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hiB, ?_⟩
    by_cases hr : i ∈ R ↔ 0 < h i
    · have hf : flip i := ⟨ht, hr⟩
      by_cases hz : h i = 0
      · have hn : i ∉ R := by simpa [hz] using hr
        simp [g, hf, hz, hn]
      · have hp : 0 < h i := Nat.pos_of_ne_zero hz
        have hr' : i ∈ R := hr.mpr hp
        simp [g, hf, hz, hr']
    · have hf : ¬ flip i := fun h => hr h.2
      simpa [g, hf] using hr

