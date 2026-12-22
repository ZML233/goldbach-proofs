import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity

/- Source: Conjectures.Erdos.SmoothTriplesExactSquareRootDensity, commit 5fa741f3e,
   based on the product law of Brice Pouly. -/

theorem Conjectures.Erdos.SmoothTriplesExplicitOrdinaryUpperDensity : (by
  classical
  exact
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let Q := fun X : ℝ =>
      (((Finset.Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
        S X (m-1) ∧ S X m ∧ S X (m+1)).card : ℝ) / X
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop, Q X ≤ 3/50 + ε) := by
  classical
  intro S Q ε hε
  have h : Filter.Tendsto Q Filter.atTop (nhds (((1 : ℝ) - Real.log 2)^3)) :=
    Conjectures.Erdos.SmoothTriplesExactSquareRootDensity
  have hn : (0 : ℝ) ≤ 1 - Real.log 2 := by linarith only [Real.log_two_lt_d9]
  have hc : (1 - Real.log 2)^3 ≤ (0.31 : ℝ)^3 :=
    pow_le_pow_left₀ hn (by linarith only [Real.log_two_gt_d9]) 3
  have hu : (1 - Real.log 2)^3 < 3/50 + ε := by linarith only [hc,hε]
  filter_upwards [h.eventually (Iio_mem_nhds hu)] with X hX
  exact le_of_lt hX
