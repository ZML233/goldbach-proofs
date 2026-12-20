import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz43vWorst : (by
  classical
  exact
    ∀ (I E Q : Finset ℕ) (a c : ℕ → ℚ) (w : ℕ → ℕ → ℚ),
      Q ⊆ E → (∀ i ∈ I, ∀ e ∈ E, 0 ≤ w i e) →
      let L := fun (Y : Finset ℕ) (i : ℕ) => a i + ∑ e ∈ Y, w i e
      let R := fun i => ∑ e ∈ E \ Q, w i e
      let W := fun Y : Finset ℕ => ∑ i ∈ I,
        (min (c i) (L Y i + R i) - min (c i) (L Y i))
      W ∅ = (∑ i ∈ I, min (max 0 (c i - a i)) (R i)) ∧
        ∀ Y : Finset ℕ, Y ⊆ Q → W Y ≤ W ∅) := by
  classical
  intro I E Q a c w hq hw L R W
  have aux (b x t : ℚ) (ht : 0 ≤ t) :
      min b (x+t) - min b x = min (max 0 (b-x)) t := by
    simp only [min_def,max_def]
    split_ifs <;> linarith
  have hr (i) (hi : i ∈ I) : 0 ≤ R i :=
    sum_nonneg (fun e he => hw i hi e (mem_sdiff.mp he).1)
  constructor
  · apply sum_congr rfl
    intro i hi
    simp only [L,sum_empty,add_zero]
    exact aux _ _ _ (hr i hi)
  · intro Y hy
    apply sum_le_sum
    intro i hi
    rw [aux _ _ _ (hr i hi), aux _ _ _ (hr i hi)]
    apply min_le_min_right
    apply max_le_max le_rfl
    have h : 0 ≤ ∑ e ∈ Y, w i e := sum_nonneg (fun e he => hw i hi e (hq (hy he)))
    simp only [L,sum_empty]
    linarith
