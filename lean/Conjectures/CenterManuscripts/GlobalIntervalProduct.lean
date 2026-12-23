import Mathlib

theorem Conjectures.CenterManuscripts.GlobalIntervalProduct : (by
  classical
  exact ∀ a b c d x y : ℝ, a≤x → x≤b → c≤y → y≤d → min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧ x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d))) := by
  classical
  intro a b c d x y ha hb hc hd
  constructor
  · rcases le_total 0 y with hy|hy
    · apply le_trans _ (mul_le_mul_of_nonneg_right ha hy)
      apply min_le_of_left_le
      rcases le_total 0 a with h|h
      · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hc h)
      · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hd h)
    · apply le_trans _ (mul_le_mul_of_nonpos_right hb hy)
      apply min_le_of_right_le
      rcases le_total 0 b with h|h
      · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hc h)
      · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hd h)
  · rcases le_total 0 y with hy|hy
    · apply le_trans (mul_le_mul_of_nonneg_right hb hy)
      apply le_max_of_le_right
      rcases le_total 0 b with h|h
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hd h)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hc h)
    · apply le_trans (mul_le_mul_of_nonpos_right ha hy)
      apply le_max_of_le_left
      rcases le_total 0 a with h|h
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hd h)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hc h)
