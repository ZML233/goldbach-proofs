import Conjectures.Erdos.P114.M1395
import Mathlib.Algebra.Order.Floor.Ring
noncomputable section
namespace EHP
theorem unitInterval_partition (N : ℕ) (hN : 0 < N) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin N, t ∈ Set.Icc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hlast : t = 1
  · subst t
    refine ⟨⟨N - 1, by omega⟩, ?_⟩
    have he : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      exact_mod_cast Nat.sub_add_cancel hN
    constructor
    · apply (div_le_iff₀ hNr).mpr
      linarith
    · apply (le_div_iff₀ hNr).mpr
      linarith
  · have ht1 : t < 1 := lt_of_le_of_ne ht.2 hlast
    let j : ℕ := ⌊(N : ℝ) * t⌋₊
    have hj : j < N := by
      apply (Nat.floor_lt (mul_nonneg hNr.le ht.1)).mpr
      nlinarith
    refine ⟨⟨j, hj⟩, ?_⟩
    constructor
    · apply (div_le_iff₀ hNr).mpr
      have H := Nat.floor_le (mul_nonneg hNr.le ht.1)
      simpa only [j, mul_comm] using H
    · apply (le_div_iff₀ hNr).mpr
      have H := Nat.lt_floor_add_one ((N : ℝ) * t)
      dsimp [j]
      nlinarith
end EHP
