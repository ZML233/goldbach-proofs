import Mathlib

theorem Conjectures.CenterManuscripts.ElliottFixedShift :
    (by
  classical
  exact ∀ F C h L r : ℝ, 0≤C → 1≤h → 1≤L → 0<r → r/2 ≤ 1/100 → |F|≤1 →
    (h ≤ L^((1:ℝ)/100) → |F| ≤ C*L^(-r)) → |F| ≤ (C+h)*L^(-(r/2))) := by
  classical
  intro F C h L r hC hh hL hr hr100 hF hshort
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hpow_nonneg : 0 ≤ L ^ (-(r / 2)) := Real.rpow_nonneg (le_of_lt hL0) _
  by_cases hsmall : h ≤ L ^ ((1 : ℝ) / 100)
  · have h1 : |F| ≤ C * L ^ (-r) := hshort hsmall
    have h2 : L ^ (-r) ≤ L ^ (-(r / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have h3 : C * L ^ (-r) ≤ C * L ^ (-(r / 2)) :=
      mul_le_mul_of_nonneg_left h2 hC
    have h4 : C * L ^ (-(r / 2)) ≤ (C + h) * L ^ (-(r / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_nonneg
    exact le_trans h1 (le_trans h3 h4)
  · have hlarge : L ^ ((1 : ℝ) / 100) < h := lt_of_not_ge hsmall
    have hhalf_nonneg : 0 ≤ r / 2 := by linarith
    have hbase : L ^ (r / 2) ≤ L ^ ((1 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le hL hr100
    have hCh : L ^ (r / 2) ≤ C + h := by
      linarith
    have hpos : 0 < L ^ (r / 2) := Real.rpow_pos_of_pos hL0 _
    have hres : 1 ≤ (C + h) / L ^ (r / 2) :=
      (le_div_iff₀ hpos).mpr (by simpa using hCh)
    have htarget : 1 ≤ (C + h) * L ^ (-(r / 2)) := by
      rw [Real.rpow_neg (le_of_lt hL0), div_eq_mul_inv]
      exact hres
    exact le_trans hF htarget
