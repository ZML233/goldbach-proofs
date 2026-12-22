import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Estimate the sum of the two-step mixed moment and the three-step pure
   moment by the two ordinary one-step rows at q and 3q. The input s is
   the sum of the squared lengths of the two parity means, and t is the
   length of their sum. -/
namespace LagBalanced

lemma pairGap {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (ht : 2*(x+y) ≤ 2+t+t^2) :
    x*y + (x^3+y^3)/2 ≤ (18/5) * (3/16 * (x+y+t^2)) := by
  have h : x*y + (x^3+y^3)/2 ≤ (x+y)^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg x),
      mul_le_mul_of_nonneg_left hy' (sq_nonneg y)]
  refine h.trans ?_
  rcases le_total (x+y) 1 with h1 | h1
  · nlinarith only [sq_nonneg t, hx, hy, mul_nonneg (add_nonneg hx hy) (sub_nonneg.mpr h1)]
  · have hc : (x+y)^2 ≤ 3*(x+y)-2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 2-(x+y) by linarith)]
    linarith only [hc,ht,sq_nonneg (14*t-11)]

lemma pairMixed {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y*(x+y) ≤ x^3+y^3 := by
  nlinarith only [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

lemma metric {a b : ℂ} (ha : ‖a^2-b‖ ≤ 1-‖a‖^2) (hb : ‖b^2-a‖ ≤ 1-‖b‖^2) :
    2*(‖a‖^2+‖b‖^2) ≤ 2+‖a+b‖+‖a+b‖^2 := by
  have h : ‖a^2+b^2‖ ≤ (1-‖a‖^2)+(1-‖b‖^2)+‖a+b‖ := by
    rw [show a^2+b^2=(a^2-b+(b^2-a))+(a+b) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ha hb)) le_rfl)
  have h2 : ‖a-b‖^2 ≤ 2*‖a^2+b^2‖+‖a+b‖^2 := by
    rw [← norm_pow, show (a-b)^2=2*(a^2+b^2)-(a+b)^2 by ring]
    have hz := norm_sub_le ((2:ℂ)*(a^2+b^2)) ((a+b)^2)
    simpa only [norm_mul,norm_pow,Complex.norm_ofNat] using hz
  have h3 : ‖a+b‖^2 + ‖a-b‖^2 = 2*(‖a‖^2+‖b‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  linarith only [h,h2,h3]

lemma pairComplex {a b : ℂ} (ha : ‖a^2-b‖ ≤ 1-‖a‖^2) (hb : ‖b^2-a‖ ≤ 1-‖b‖^2) :
    ‖a‖^2*‖b‖^2 + (‖a‖^6+‖b‖^6)/2 ≤
      (18/5) * (3/16 * (‖a‖^2+‖b‖^2+‖a+b‖^2)) := by
  have h := pairGap (sq_nonneg ‖a‖) (sq_nonneg ‖b‖)
    (by linarith [norm_nonneg (a^2-b)]) (by linarith [norm_nonneg (b^2-a)]) (metric ha hb)
  simpa only [← pow_mul] using h

end LagBalanced
