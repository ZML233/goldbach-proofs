import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/-!
The dilogarithm calculation at fourth roots of unity. See D. Goel,
*Catalan's Constant and Its Cousins Are Transcendental*, §3, for the
character identity. Here the even powers cancel term by term.
-/

noncomputable section
namespace CatalanProof
open Complex Set

def value : ℝ := ∑' n : ℕ, (-1 : ℝ)^n / (2*(n : ℝ) + 1)^2

def li (z : ℂ) : ℂ := ∑' n : ℕ, z ^ (n+1) / ((n : ℂ) + 1)^2

private theorem pseries : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

private theorem majorant (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z ^ (n+1) / ((n : ℂ) + 1)^2‖ ≤ 1 / ((n : ℝ) + 1)^2 := by
  rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast,
    Nat.cast_add_one]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

theorem continuous_li : ContinuousOn li {z | ‖z‖ ≤ 1} :=
  continuousOn_tsum (f := fun (n : ℕ) (z : ℂ) => z ^ (n+1) / ((n : ℂ) + 1)^2)
    (by intro n; fun_prop) pseries (fun n _ h => majorant n h)

theorem deriv_li {z : ℂ} (hz : ‖z‖ < 1) (hn : z ≠ 0) :
    HasDerivAt li (-log (1 - z) / z) z := by
  obtain ⟨r, hr, hr1⟩ := exists_between hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hr.le
  have h : HasDerivAt li (∑' n : ℕ, z^n / ((n : ℂ) + 1)) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (w : ℂ) => w ^ (n+1) / ((n : ℂ) + 1)^2)
      (g' := fun (n : ℕ) (w : ℂ) => w ^ n / ((n : ℂ) + 1))
      (summable_geometric_of_lt_one hr0 hr1) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := r))
      (convex_ball ..).isPreconnected ?_ ?_ (y₀ := z) (by simpa) ?_ (by simpa)
    · intro n w _
      convert (hasDerivAt_pow (n+1) w).div_const (((n : ℂ) + 1)^2) using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
    · intro n w hw
      rw [norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      apply le_trans (div_le_self (by positivity) (by simp))
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using le_of_lt (Metric.mem_ball.mp hw)) _
    · exact Summable.of_norm_bounded pseries (fun n => majorant n hz.le)
  have hs := (Complex.hasSum_taylorSeries_neg_log' hz).div_const z
  have hsum : (∑' n : ℕ, z^n / ((n : ℂ) + 1)) = -log (1-z) / z := by
    rw [← hs.tsum_eq]
    exact tsum_congr fun n => by rw [pow_succ]; field_simp
  rwa [hsum] at h

theorem li_diff : li I - li (-I) = 2 * I * value := by
  have hs (z : ℂ) (hz : ‖z‖ ≤ 1) :
      Summable (fun n : ℕ => z^(n+1) / ((n : ℂ)+1)^2) :=
    Summable.of_norm_bounded pseries (fun n => majorant n hz)
  have hi := hs I (by simp)
  have hj := hs (-I) (by simp)
  let f (n : ℕ) := I^(n+1) / ((n : ℂ)+1)^2 - (-I)^(n+1) / ((n : ℂ)+1)^2
  have hf : Summable f := hi.sub hj
  rw [li, li, ← hi.tsum_sub hj, ← tsum_even_add_odd (f := f)
    (hf.comp_injective (by intro i j e; omega))
    (hf.comp_injective (by intro i j e; change 2*i+1 = 2*j+1 at e; omega))]
  have ho (n : ℕ) : f (2*n+1) = 0 := by
    simp [f, show 2*n+1+1 = 2*(n+1) by omega, pow_mul]
  simp_rw [ho, tsum_zero, add_zero]
  rw [value, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold f
  rw [pow_succ I, pow_succ (-I), pow_mul I, pow_mul (-I), neg_sq, I_sq]
  push_cast
  ring
end CatalanProof
