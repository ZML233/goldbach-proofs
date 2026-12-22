import Mathlib

theorem Conjectures.Bsd.ClosureWaveRadialGaussianMellin : (
by classical exact ∀ {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re), 2 * ∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s - 1) * (Real.exp (-b * x ^ 2) : ℂ) = (b : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2)
) := by
  intro b hb s hs
  have hp : 0 < (s / 2).re := by
    rw [Complex.div_re]; simp; positivity
  have key := Complex.integral_cpow_mul_exp_neg_mul_Ioi hp hb
  have cv := MeasureTheory.integral_comp_rpow_Ioi_of_pos (E := ℂ)
    (g := fun y : ℝ => (y : ℂ) ^ (s / 2 - 1) * Complex.exp (-((b : ℂ) * (y : ℂ)))) (p := 2) (by norm_num)
  have hrhs : (1 / (b : ℂ)) ^ (s / 2) = (b : ℂ) ^ (-(s / 2)) := by
    have h1 : (b : ℂ) ^ (-(s / 2)) = (b : ℂ) ^ (((-1 : ℝ) : ℂ) * (s / 2)) := by
      congr 1; push_cast; ring
    rw [h1, Complex.cpow_mul_ofReal_nonneg hb.le, Real.rpow_neg_one]
    congr 1; push_cast; ring
  rw [← hrhs, ← key, ← cv, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : 0 < x := hx
  show _ = _
  rw [Complex.real_smul]
  have e1 : ((x ^ (2 : ℝ) : ℝ) : ℂ) ^ (s / 2 - 1) = (x : ℂ) ^ (((2 : ℝ) : ℂ) * (s / 2 - 1)) := by
    rw [Complex.cpow_mul_ofReal_nonneg hx0.le]
  have e2 : (x : ℂ) ^ (s - 1) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (((2 : ℝ) : ℂ) * (s / 2 - 1)) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hx0.ne')]
    congr 1; push_cast; ring
  have e3 : x ^ ((2 : ℝ) - 1) = x := by norm_num
  have e4 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  rw [e1, e2, e3, Complex.cpow_one]
  rw [e4]
  push_cast
  rw [neg_mul]
  ring
