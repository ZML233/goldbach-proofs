import Mathlib

theorem Conjectures.Goldbach.RoughRootErrorBudget : (by
  classical
  exact ∀ (N k E F : ℕ) (x c Y : ℝ),
    let z := Nat.nthRoot k N
    let L := Real.log (N : ℝ)
    4 ≤ N → 1 ≤ k → 0 ≤ x → x^k = (N : ℝ) →
    0 < c → c * (N : ℝ) / L^2 ≤ Y →
    z * E ≤ N → z * F ≤ k * N →
    x * ((E : ℝ) + (Y * L / (N : ℝ)) * (F : ℝ)) ≤
      2 * (1/c + (k : ℝ)) * L^2 * Y) := by
  classical
  intro N k E F x c Y z L hN hk hx hxk hc hY hE hF
  have hk0 : k ≠ 0 := by omega
  have hz1 : 1 ≤ z := by
    rw [Nat.le_nthRoot_iff hk0]
    rw [one_pow]
    omega
  have hlt : N < (z + 1) ^ k := Nat.lt_pow_nthRoot_add_one hk0 N
  have hltR : x ^ k < ((z : ℝ) + 1) ^ k := by
    rw [hxk]
    exact_mod_cast hlt
  have hxz : x < (z : ℝ) + 1 := by
    have hz0 : (0 : ℝ) ≤ (z : ℝ) + 1 := by positivity
    exact lt_of_pow_lt_pow_left₀ k hz0 hltR
  have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
  have hx2 : x ≤ 2 * (z : ℝ) := by linarith
  have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL1 : (1 : ℝ) ≤ L := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rw [Real.log_exp] at h2
    exact h2
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
  have hY' : c * (N : ℝ) ≤ Y * L ^ 2 := by
    rw [div_le_iff₀ hL2pos] at hY
    exact hY
  have hYpos : 0 < Y := by
    have h3 : 0 < c * (N : ℝ) := mul_pos hc hNpos
    have h4 : 0 < Y * L ^ 2 := by linarith
    by_contra hneg
    have h5 : Y ≤ 0 := not_lt.mp hneg
    have h6 : Y * L ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h5 hL2pos.le
    linarith
  have hER : (z : ℝ) * (E : ℝ) ≤ (N : ℝ) := by exact_mod_cast hE
  have hFR : (z : ℝ) * (F : ℝ) ≤ (k : ℝ) * (N : ℝ) := by exact_mod_cast hF
  have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
  have hF0 : (0 : ℝ) ≤ (F : ℝ) := Nat.cast_nonneg F
  have hk0R : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hxE : x * (E : ℝ) ≤ 2 * (N : ℝ) := by
    have h7 : x * (E : ℝ) ≤ 2 * (z : ℝ) * (E : ℝ) := mul_le_mul_of_nonneg_right hx2 hE0
    linarith
  have hxF : x * (F : ℝ) ≤ 2 * ((k : ℝ) * (N : ℝ)) := by
    have h7 : x * (F : ℝ) ≤ 2 * (z : ℝ) * (F : ℝ) := mul_le_mul_of_nonneg_right hx2 hF0
    linarith
  have hcoef : 0 ≤ Y * L / (N : ℝ) := by positivity
  have hsecond : (Y * L / (N : ℝ)) * (x * (F : ℝ)) ≤ 2 * (k : ℝ) * (Y * L) := by
    have h8 := mul_le_mul_of_nonneg_left hxF hcoef
    have h9 : (Y * L / (N : ℝ)) * (2 * ((k : ℝ) * (N : ℝ))) = 2 * (k : ℝ) * (Y * L) := by
      field_simp
    linarith
  have hYL : Y * L ≤ L ^ 2 * Y := by
    have h10 : Y * 1 ≤ Y * L := mul_le_mul_of_nonneg_left hL1 hYpos.le
    have h11 : (Y * L) * 1 ≤ (Y * L) * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
    nlinarith
  have hsecond' : 2 * (k : ℝ) * (Y * L) ≤ 2 * (k : ℝ) * (L ^ 2 * Y) :=
    mul_le_mul_of_nonneg_left hYL (by positivity)
  have hfirst : 2 * (N : ℝ) ≤ 2 * (1 / c) * (L ^ 2 * Y) := by
    have h12 : (N : ℝ) ≤ (1 / c) * (L ^ 2 * Y) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
      linarith
    linarith
  have hexp : x * ((E : ℝ) + (Y * L / (N : ℝ)) * (F : ℝ))
      = x * (E : ℝ) + (Y * L / (N : ℝ)) * (x * (F : ℝ)) := by ring
  have hexp2 : 2 * (1 / c + (k : ℝ)) * L ^ 2 * Y
      = 2 * (1 / c) * (L ^ 2 * Y) + 2 * (k : ℝ) * (L ^ 2 * Y) := by ring
  rw [hexp, hexp2]
  linarith
