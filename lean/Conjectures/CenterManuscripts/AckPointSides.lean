import Mathlib

theorem Conjectures.CenterManuscripts.AckPointSides : (by
  classical
  exact ∀ d x y : ℚ, 0 < d → y ≠ 0 → x*(x^2-d^2)=y^2 → (let a := |x^2-d^2| / |y|; let b := 2*d*|x| / |y|; let c := (x^2+d^2) / |y|; 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2+b^2=c^2 ∧ a*b/2=d)) := by
  intro d x y hd hy h
  have hy2 : 0 < y ^ 2 := by positivity
  have hx : x ≠ 0 := by
    intro hx
    rw [hx] at h
    have h0 : (0:ℚ) * (0 ^ 2 - d ^ 2) = 0 := by ring
    linarith
  have hxd : x ^ 2 - d ^ 2 ≠ 0 := by
    intro hxd
    rw [hxd, mul_zero] at h
    linarith
  have hay : 0 < |y| := abs_pos.mpr hy
  have hax : 0 < |x| := abs_pos.mpr hx
  have haxd : 0 < |x ^ 2 - d ^ 2| := abs_pos.mpr hxd
  have hc : 0 < x ^ 2 + d ^ 2 := by positivity
  have hA2 : |x ^ 2 - d ^ 2| ^ 2 = (x ^ 2 - d ^ 2) ^ 2 := sq_abs _
  have hB2 : |x| ^ 2 = x ^ 2 := sq_abs _
  have hY2 : |y| ^ 2 = y ^ 2 := sq_abs _
  have hAB : |x ^ 2 - d ^ 2| * |x| = |y| ^ 2 := by
    rw [hY2, ← abs_mul]
    have e : (x ^ 2 - d ^ 2) * x = y ^ 2 := by linear_combination h
    rw [e]
    exact abs_of_pos hy2
  intro a b c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos haxd hay
  · exact div_pos (mul_pos (mul_pos two_pos hd) hax) hay
  · exact div_pos hc hay
  · show (|x ^ 2 - d ^ 2| / |y|) ^ 2 + (2 * d * |x| / |y|) ^ 2 = ((x ^ 2 + d ^ 2) / |y|) ^ 2
    rw [div_pow, div_pow, div_pow, ← add_div]
    congr 1
    linear_combination hA2 + 4 * d ^ 2 * hB2
  · show |x ^ 2 - d ^ 2| / |y| * (2 * d * |x| / |y|) / 2 = d
    have e : |x ^ 2 - d ^ 2| / |y| * (2 * d * |x| / |y|) / 2 = d * (|x ^ 2 - d ^ 2| * |x|) / |y| ^ 2 := by ring
    rw [e, hAB, mul_div_assoc, div_self (ne_of_gt (pow_pos hay 2)), mul_one]
