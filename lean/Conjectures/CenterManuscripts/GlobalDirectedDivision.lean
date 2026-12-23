import Mathlib

theorem Conjectures.CenterManuscripts.GlobalDirectedDivision : (by
  classical
  exact ∀ a b c d x y : ℝ, a≤x → x≤b → 0<c → c≤y → y≤d → a/(if 0≤a then d else c) ≤ x/y ∧ x/y ≤ b/(if 0≤b then c else d)) := by
  classical
  intro a b c d x y ha hb hc hy hd
  have h : 0 < y := lt_of_lt_of_le hc hy
  have h' := lt_of_lt_of_le h hd
  constructor
  · split
    · apply (div_le_div_iff₀ h' h).mpr
      exact le_trans (mul_le_mul_of_nonneg_left hd (by assumption : 0 ≤ a)) (mul_le_mul_of_nonneg_right ha h'.le)
    · apply (div_le_div_iff₀ hc h).mpr
      exact le_trans (mul_le_mul_of_nonpos_left hy (by linarith : a ≤ 0)) (mul_le_mul_of_nonneg_right ha hc.le)
  · split
    · apply (div_le_div_iff₀ h hc).mpr
      exact le_trans (mul_le_mul_of_nonneg_right hb hc.le) (mul_le_mul_of_nonneg_left hy (by assumption : 0 ≤ b))
    · apply (div_le_div_iff₀ h h').mpr
      exact le_trans (mul_le_mul_of_nonneg_right hb h'.le) (mul_le_mul_of_nonpos_left hd (by linarith : b ≤ 0))
