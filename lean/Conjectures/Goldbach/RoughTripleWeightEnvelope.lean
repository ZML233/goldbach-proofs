import Mathlib

theorem Conjectures.Goldbach.RoughTripleWeightEnvelope : (by
  classical
  exact ∀ x y z : ℝ, 1/5 ≤ x → x ≤ y → y ≤ z → z ≤ 1/2 → x+y+z = 1 →
    let B := 2 - 4*(x^2+y^2+z^2)
    let m := if x ≤ 1/4 then 4*x-8*x^2 else 16*x-24*x^2-2
    max (2*x) (2*(1+x)/5) ≤ m ∧ m ≤ B ∧
      (m = B ↔ z = 1/2 ∨ y = x)) := by
  intro x y z hx hxy hyz hz hs B m
  have hi : x ≤ 1/3 := by linarith
  by_cases h : x ≤ 1/4
  · have hm : m = 4*x-8*x^2 := if_pos h
    have gap : B - m = 8 * (1/2-z) * (1/2-y) := by
      dsimp [B]
      rw [hm, show z = 1-x-y by linarith]
      ring
    refine ⟨max_le ?_ ?_, sub_nonneg.mp ?_, ?_⟩
    · nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
    · rw [gap]; exact mul_nonneg (by linarith) (by linarith)
    · rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, gap]
      constructor
      · intro heq
        rcases mul_eq_zero.mp heq with heq | heq
        · left; linarith
        · left; linarith
      · rintro (he | he)
        · rw [he]; ring
        · have he' : z = 1/2 := by linarith
          rw [he']; ring
  · have hm : m = 16*x-24*x^2-2 := if_neg h
    have gap : B - m = 8 * (y-x) * (z-x) := by
      dsimp [B]
      rw [hm, show z = 1-x-y by linarith]
      ring
    refine ⟨max_le ?_ ?_, sub_nonneg.mp ?_, ?_⟩
    · nlinarith [mul_nonneg (show 0 ≤ x-1/4 by linarith) (sub_nonneg.mpr hi)]
    · nlinarith [mul_nonneg (show 0 ≤ x-1/4 by linarith) (sub_nonneg.mpr hi)]
    · rw [gap]; exact mul_nonneg (by linarith) (by linarith)
    · constructor
      · intro heq
        have hzero : 8 * (y-x) * (z-x) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with he | he <;> right <;> linarith
      · rintro (he | he)
        · linarith
        · rw [he, sub_self, mul_zero, zero_mul] at gap
          linarith
