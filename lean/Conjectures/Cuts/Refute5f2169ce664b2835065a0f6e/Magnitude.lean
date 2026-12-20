import Mathlib

/- From TriangleLogSaving.Ir6.Magnitude by shioko-chan (6bcc0804c),
with local names and dependencies for this refutation. -/
open Real MeasureTheory Finset
namespace WrapScan
noncomputable section

lemma magnitude {x k b W E : ℝ} {I z : ℂ}
    (hx : 0 < x) (hk : x/2 ≤ k) (hk' : k ≤ 2*x)
    (hb : 5/(28*π*x) ≤ -b) (hb' : -b ≤ 5/(3*π*x))
    (hw : 0 ≤ W) (hw' : W ≤ 1) (hz : ‖z‖ = 1) (he : E ≤ 1/8)
    (h : ‖I-((W*√(2*π/|b|):ℝ):ℂ)*z‖ ≤ E*√x) :
    ‖I‖ / √k ≤ 34 ∧ (1/4 ≤ W → 1/16 ≤ ‖I‖ / √k) := by
  have bp := (by positivity : 0 < 5/(28*π*x)).trans_le hb
  have be : |b| = -b := abs_of_nonpos (by linarith)
  have h₁ : √x ≤ √(2*π/|b|) := by
    apply Real.sqrt_le_sqrt
    rw [be,le_div_iff₀ bp]
    apply (mul_le_mul_of_nonneg_left hb' hx.le).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 5 ≤ 6*π^2 by nlinarith [Real.pi_gt_three]) hx.le]
  have h₂ : √(2*π/|b|) ≤ 16*√x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hx.le,be,div_le_iff₀ bp]
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (show 56*π^2 ≤ 16^2*5 by nlinarith [Real.pi_le_four,Real.pi_pos]) hx.le]
  have kp : 0 < k := by linarith
  have sk : √x ≤ 2*√k := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt kp.le]
    exact ⟨by positivity,by linarith⟩
  have sk' : √k ≤ 2*√x := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hx.le]
    exact ⟨by positivity,by linarith⟩
  have ha := (abs_norm_sub_norm_le I _).trans (h.trans
    (mul_le_mul_of_nonneg_right he (sqrt_nonneg x)))
  rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ W*√(2*π/|b|))] at ha
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [(abs_le.mp ha).2,mul_le_of_le_one_left (sqrt_nonneg (2*π/|b|)) hw',h₂,sk,sqrt_nonneg k]
  · intro hu
    rw [le_div_iff₀ (by positivity)]
    linarith only [(abs_le.mp ha).1,mul_le_mul_of_nonneg_right hu (sqrt_nonneg (2*π/|b|)),h₁,sk']

end
end WrapScan
