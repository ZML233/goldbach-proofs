import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace Ca
noncomputable section
open Finset
variable {k : ℕ}
def J (x : Fin k → ℝ) (c : Fin k → ℂ) :=
  ∫ t : ℝ, ‖∑ i, c i * Complex.exp (((t * x i : ℝ):ℂ) * Complex.I)‖^2 / (1 + t^2)
def ker (x : Fin k → ℝ) (c : Fin k → ℂ) (S : Finset (Fin k)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, (c i * star (c j)).re * Real.exp (-|x i - x j|)
def st (x : Fin k → ℝ) (c : Fin k → ℂ) (S : Finset (Fin k)) (z : ℝ) : ℂ :=
  ∑ i ∈ S, c i * (Real.exp (x i - z) : ℂ)
end
end Ca

namespace Ca
open Complex Real MeasureTheory Set FourierTransform
open scoped FourierTransform
-- Cauchy density transform adapted from the official Goldbach project
-- Conjectures.Goldbach.ShortIntervalFourFifthsGrh, FourFifths.fourier_poissonCauchy.
noncomputable def poissonExp (x : ℝ) : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * |x|)

theorem fourier_poissonExp (w : ℝ) :
    𝓕 poissonExp w = ((Real.pi * (1 + w ^ 2))⁻¹ : ℝ) := by
  let A : ℂ := 2 * Real.pi * (1 - (w : ℂ) * Complex.I)
  let B : ℂ := -2 * Real.pi * (1 + (w : ℂ) * Complex.I)
  have ha : 0 < A.re := by simp [A]; positivity
  have hb : B.re < 0 := by simp [B]; positivity
  let F (x : ℝ) : ℂ := Complex.exp ((-2 * Real.pi * x * w : ℝ) * Complex.I) * poissonExp x
  have hpos (x : ℝ) (hx : 0 < x) : F x = Complex.exp (B * x) := by
    simp only [F, poissonExp, abs_of_pos hx, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [B]
    ring
  have hneg (x : ℝ) (hx : x ≤ 0) : F x = Complex.exp (A * x) := by
    simp only [F, poissonExp, abs_of_nonpos hx, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [A]
    ring
  have hi : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic ha 0).congr_fun (fun x hx => (hneg x hx).symm) measurableSet_Iic
  have hj : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun (fun x hx => (hpos x hx).symm) measurableSet_Ioi
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, F x) = _
  have epos : EqOn F (fun x : ℝ => Complex.exp (B * x)) (Ioi (0 : ℝ)) := fun _ hx => hpos _ hx
  rw [← intervalIntegral.integral_Iic_add_Ioi hi hj, setIntegral_congr_fun measurableSet_Iic hneg,
    setIntegral_congr_fun measurableSet_Ioi epos, integral_exp_mul_complex_Iic ha,
    integral_exp_mul_complex_Ioi hb]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  have hau : A ≠ 0 := by intro h; simp [h] at ha
  have hbu : B ≠ 0 := by intro h; simp [h] at hb
  have hd : ((1 + w ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1 + w^2).ne'
  push_cast at hd
  field_simp [hau, hbu, hd, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  dsimp [A,B]
  ring_nf
  simp [Complex.I_sq]
  ring

noncomputable def poissonCauchy (x : ℝ) : ℂ := ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ)

private theorem poissonCauchy_integrable : Integrable poissonCauchy := by
  have hi : Integrable (fun x : ℝ => ((Real.pi⁻¹ * (1 + x ^ 2)⁻¹ : ℝ) : ℂ)) :=
    (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).ofReal
  change Integrable (fun x : ℝ => (((Real.pi * (1 + x ^ 2))⁻¹ : ℝ) : ℂ))
  simpa only [mul_inv_rev, mul_comm Real.pi⁻¹] using hi

theorem fourier_poissonCauchy (x : ℝ) : 𝓕 poissonCauchy x = poissonExp x := by
  have hf : Integrable poissonExp := by
    have h := fourier_poissonExp 0
    rw [Real.fourier_real_eq_integral_exp_smul] at h
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
      zero_pow (by decide : 2 ≠ 0), add_zero, mul_one] at h
    by_contra hn
    rw [integral_undef hn] at h
    exact (by exact_mod_cast (inv_ne_zero Real.pi_ne_zero).symm : (0 : ℂ) ≠ (Real.pi⁻¹ : ℝ)) h
  have hc : Continuous poissonExp := by unfold poissonExp; fun_prop
  have he : 𝓕 poissonExp = poissonCauchy := funext fourier_poissonExp
  have ht : Integrable (𝓕 poissonExp) := he ▸ poissonCauchy_integrable
  have hinv := hf.fourierInv_fourier_eq ht (hc.continuousAt (x := -x))
  simpa [he, Real.fourierInv_eq_fourier_neg, poissonExp] using hinv

end Ca

namespace Ca
open MeasureTheory
lemma freq (u : ℝ) :
    (∫ t : ℝ, Complex.exp (((t*u:ℝ):ℂ)*Complex.I) / (↑(1+t^2:ℝ):ℂ)) =
      ((Real.pi * Real.exp (-|u|):ℝ):ℂ) := by
  have h := fourier_poissonCauchy (-u/(2*Real.pi))
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  have hi := congrArg (fun z : ℂ => (Real.pi : ℂ) * z) h
  have he (t : ℝ) : -2*Real.pi*t*(-u/(2*Real.pi)) = t*u := by
    field_simp
  have hx : -2*Real.pi*|-u/(2*Real.pi)| = -|u| := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    field_simp
  have hp : poissonExp (-u/(2*Real.pi)) = (Real.exp (-|u|) : ℂ) := by
    rw [poissonExp, Complex.ofReal_exp, ← hx]
    push_cast
    rfl
  rw [← integral_const_mul, hp, ← Complex.ofReal_mul] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [he, smul_eq_mul, poissonCauchy, Complex.ofReal_inv, Complex.ofReal_mul Real.pi]
  have hn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : ((1+t^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
end Ca


namespace Ca
open MeasureTheory Finset
open scoped ComplexConjugate
set_option maxHeartbeats 950000 in
lemma expand {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ)
    (hf : ∀ u : ℝ, (∫ t : ℝ, Complex.exp (((t*u:ℝ):ℂ)*Complex.I) / (↑(1+t^2:ℝ):ℂ)) =
      ((Real.pi * Real.exp (-|u|):ℝ):ℂ)) :
    J x c = Real.pi * ker x c Finset.univ := by
  let F (u t : ℝ) := Complex.exp (((t*u:ℝ):ℂ)*Complex.I) / (↑(1+t^2:ℝ):ℂ)
  let G (i j : Fin k) (t : ℝ) := c i * star (c j) * F (x i - x j) t
  have hF (u : ℝ) : Integrable (F u) := by
    have hc : Continuous (F u) := by
      unfold F
      have hc1 : Continuous (fun t : ℝ => Complex.exp (((t*u:ℝ):ℂ)*Complex.I)) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_id'.mul continuous_const)).mul continuous_const))
      have hc2 : Continuous (fun t : ℝ => (↑(1+t^2:ℝ):ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.add (continuous_id'.pow 2))
      refine hc1.div hc2 ?_
      intro t
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    apply integrable_inv_one_add_sq.mono' hc.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun t => ?_
    unfold F
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1+t^2),one_div]
  have hG (i j : Fin k) : Integrable (G i j) := (hF _).const_mul _
  have point (t : ℝ) :
      ((‖∑ i, c i * Complex.exp (((t * x i : ℝ):ℂ) * Complex.I)‖^2 / (1 + t^2) : ℝ) : ℂ)
        = ∑ i, ∑ j, G i j t := by
    rw [Complex.ofReal_div,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold G F
    rw [Complex.star_def,map_mul,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      mul_neg, mul_mul_mul_comm (c i),← Complex.exp_add,
      show ((↑(t*x i):ℂ)*Complex.I + -((↑(t*x j):ℂ)*Complex.I)) =
        (↑(t*(x i-x j)):ℂ)*Complex.I by rw [mul_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg],
      mul_div_assoc]
  have he : (J x c : ℂ) = ∑ i, ∑ j, c i * star (c j) *
      ((Real.pi * Real.exp (-|x i - x j|) : ℝ):ℂ) := by
    unfold J
    rw [← integral_complex_ofReal]
    simp_rw [point]
    have hh (i : Fin k) : Integrable (fun t : ℝ => ∑ j, G i j t) :=
      integrable_finsetSum univ (fun j _ => hG i j)
    rw [integral_finsetSum univ (fun i _ => hh i)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum univ (fun j _ => hG i j)]
    refine sum_congr rfl fun j _ => ?_
    unfold G F
    rw [integral_const_mul, hf]
  have he := congrArg Complex.re he
  rw [Complex.ofReal_re] at he
  rw [he,ker, Complex.re_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring
end Ca

namespace Ca
open Finset
lemma step {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ) (S : Finset (Fin k)) (j : Fin k)
    (hj : j ∉ S) (z : ℝ) (hz : ∀ i ∈ S, x i ≤ z) (hy : z ≤ x j) :
    let a := Real.exp (z-x j)
    st x c (insert j S) (x j) = (a:ℂ)*st x c S z + c j ∧
    ker x c (insert j S) - ‖st x c (insert j S) (x j)‖^2 =
      ker x c S - ‖st x c S z‖^2 + (1-a^2)*‖st x c S z‖^2 := by
  intro a
  have shift : st x c S (x j) = (a:ℂ) * st x c S z := by
    unfold st
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [show x i - x j = (z - x j) + (x i - z) by ring, Real.exp_add, Complex.ofReal_mul]
    dsimp [a]
    ring
  have hs : st x c (insert j S) (x j) = (a:ℂ)*st x c S z + c j := by
    rw [← shift]
    unfold st
    rw [sum_insert hj, sub_self, Real.exp_zero, Complex.ofReal_one, mul_one, add_comm]
  refine ⟨hs,?_⟩
  let K := fun i l => (c i * star (c l)).re * Real.exp (-|x i - x l|)
  have symm (i : Fin k) : K j i = K i j := by
    dsimp [K]
    rw [abs_sub_comm (x j) (x i)]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have diag : K j j = Complex.normSq (c j) := by
    simp [K, Complex.normSq_apply]
  have cross : ∑ i ∈ S, K i j = ((a:ℂ) * st x c S z * star (c j)).re := by
    rw [← shift, st, sum_mul, Complex.re_sum]
    refine sum_congr rfl ?_
    intro i hi
    dsimp [K]
    rw [abs_of_nonpos (sub_nonpos.mpr ((hz i hi).trans hy)), neg_neg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
    ring
  have hk : ker x c (insert j S) =
      Complex.normSq (c j) + 2 * ((a:ℂ) * st x c S z * star (c j)).re + ker x c S := by
    change (∑ i ∈ insert j S, ∑ l ∈ insert j S, K i l) = _
    simp only [sum_insert hj, sum_add_distrib]
    rw [diag, show (∑ i ∈ S, K j i) = ∑ i ∈ S, K i j from sum_congr rfl (fun i _ => symm i),
      cross]
    change _ = _ + (∑ i ∈ S, ∑ l ∈ S, K i l)
    ring
  rw [hk, hs, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def]
  ring
end Ca

namespace Ca
open Real
lemma expDelta (x y H G : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y≤1) (hh : 0<H)
    (hg : G = max H (1/2)) :
    let a := Real.exp (H*x-H*y)
    let b := Real.exp (G*Real.log x-G*Real.log y)
    0≤b ∧ b≤a ∧ a≤1 ∧ (a*Real.sqrt x-b*Real.sqrt y)^2 ≤
      (1-a)*(1-b^2)*(if H < 1/2 then 1/2 else 1) := by
  intro a b
  let d := log y - log x
  let r := exp ((1/2-G)*d)
  have hy0 := hx.trans_le hxy
  have hd : 0 ≤ d := sub_nonneg.mpr (log_le_log hx hxy)
  have hx1 := hxy.trans hy
  have hlow : y-x ≤ d := by
    have h := log_le_sub_one_of_pos (div_pos hx hy0)
    rw [log_div hx.ne' hy0.ne',le_sub_iff_add_le,le_div_iff₀ hy0] at h
    have hz := mul_le_of_le_one_left hd hy
    unfold d at hz ⊢
    linarith
  have hhigh : x*d ≤ y-x := by
    have h := log_le_sub_one_of_pos (div_pos hy0 hx)
    rw [log_div hy0.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at h
    unfold d
    linarith
  have gH : H ≤ G := hg ▸ le_max_left _ _
  have g0 : 1/2 ≤ G := hg ▸ le_max_right _ _
  have hb : b = exp (-G*d) := by unfold b d; congr 1;ring
  have ha0 : 0 < a := exp_pos _
  have hb0 : 0 < b := exp_pos _
  have hba : b ≤ a := by
    rw [hb]
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hlow hh.le,mul_le_mul_of_nonneg_right gH hd]
  have ha : a ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hxy hh.le))
  refine ⟨hb0.le,hba,ha,?_⟩
  have hb1 := hba.trans ha
  have hb2 : b^2 ≤ b := by rw [sq]; exact mul_le_of_le_one_right hb0.le hb1
  have hr : r ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g0) hd)
  have hbr : b ≤ r := by
    rw [hb]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hd)
  have eq : b * √y = r * √x := by
    rw [hb, ← exp_log (sqrt_pos.mpr hy0), ← exp_log (sqrt_pos.mpr hx),
      log_sqrt hy0.le, log_sqrt hx.le]
    unfold r d
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [eq, ← sub_mul, mul_pow, sq_sqrt hx.le, mul_comm _ x]
  by_cases hs : H < 1/2
  · have hG : G = 1/2 := hg.trans (max_eq_right hs.le)
    have hr1 : r = 1 := by simp [r,hG]
    rw [hr1,one_mul] at eq
    have he : b^2*y = x := by
      have h := congrArg (fun t : ℝ => t^2) eq
      simpa only [mul_pow,sq_sqrt hx.le,sq_sqrt hy0.le] using h
    have h1 : 1-a ≤ H*(y-x) := by
      unfold a
      linarith [add_one_le_exp (H*x-H*y)]
    have h2 : x*(1-a) ≤ (1-b^2)*(1/2) := by
      calc
        _ ≤ 1-a := mul_le_of_le_one_left (sub_nonneg.mpr ha) hx1
        _ ≤ H*(y-x) := h1
        _ ≤ (1/2)*(y-x) := mul_le_mul_of_nonneg_right hs.le (sub_nonneg.mpr hxy)
        _ = (1/2)*((1-b^2)*y) := by rw [sub_mul,one_mul,he]
        _ ≤ (1-b^2)*(1/2) := by
          linarith [mul_le_of_le_one_right (sub_nonneg.mpr (hb2.trans hb1)) hy]
    rw [hr1,ite_eq_left hs]
    linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha)]
  rw [ite_eq_right hs,mul_one]
  rcases le_total a r with har|hra
  · have h : x*(r-a) ≤ 1-a :=
      (mul_le_of_le_one_left (sub_nonneg.mpr har) hx1).trans (by linarith)
    have ht : r-a ≤ 1-b^2 := by linarith
    have v := mul_le_mul h ht (sub_nonneg.mpr har) (sub_nonneg.mpr ha)
    linarith only [v]
  have hG : G = H := hg.trans (max_eq_left (le_of_not_gt hs))
  have h1 : 1-b ≤ H*d := by
    rw [hb,hG]
    linarith [add_one_le_exp (-H*d)]
  have h2 : a-r ≤ a*(H*d) := by
    have ht := mul_le_of_le_one_left hb0.le ha
    linarith only [ht,hbr,mul_le_mul_of_nonneg_left h1 ha0.le]
  have h3 : a*(H*(y-x)) ≤ 1-a := by
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (H*y-H*x)) ha0.le
    have he : a * exp (H*y-H*x) = 1 := by
      unfold a
      rw [← exp_add,show H*x-H*y+(H*y-H*x) = 0 by ring,exp_zero]
    rw [he] at ht
    linarith only [ht]
  have h : x*(a-r) ≤ 1-a := by
    calc
      _ ≤ x*(a*(H*d)) := mul_le_mul_of_nonneg_left h2 hx.le
      _ = a*(H*(x*d)) := by ring
      _ ≤ a*(H*(y-x)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hhigh hh.le) ha0.le
      _ ≤ 1-a := h3
  have ht : a-r ≤ 1-b^2 := by linarith
  rw [sq,← mul_assoc]
  exact mul_le_mul h ht (sub_nonneg.mpr hra) (sub_nonneg.mpr ha)
end Ca

namespace Ca
lemma endBound (s r : ℂ) (x : ℝ) (hx : 0<x) (hu : x≤1) :
    ‖s‖^2 ≤ 2*‖s-(Real.sqrt x:ℂ)*r‖^2 + 2*‖r‖^2 := by
  let d := s-(Real.sqrt x:ℂ)*r
  have h : ‖s‖ ≤ ‖d‖ + Real.sqrt x * ‖r‖ := by
    have h := norm_add_le d ((Real.sqrt x:ℂ)*r)
    rw [show d + _ = s from sub_add_cancel _ _, Complex.norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg x)] at h
    exact h
  have hh : (Real.sqrt x * ‖r‖)^2 ≤ ‖r‖^2 := by
    rw [mul_pow, Real.sq_sqrt hx.le]
    exact mul_le_of_le_one_left (sq_nonneg _) hu
  change ‖s‖^2 ≤ 2*‖d‖^2 + 2*‖r‖^2
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖d‖ - Real.sqrt x * ‖r‖),hh]

lemma weightedSq (a d w C : ℝ) (h0 : 0 ≤ a) (ha : a ≤ 1) (hc : 0 ≤ C)
    (he : w^2 ≤ (1-a)*C) : (a*d+w)^2 ≤ a*d^2 + C := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    have hw : w = 0 := by nlinarith only [he]
    simpa [hw] using le_add_of_nonneg_right (a := d^2) hc
  · apply (mul_le_mul_iff_right₀ (sub_pos.mpr ha)).mp
    linarith only [mul_nonneg h0 (sq_nonneg ((1-a)*d-w)),he]

lemma control (s r : ℂ) (x y a b D : ℝ) (hx : 0<x) (hu : x≤1) (hb : 0≤b)
    (hba : b≤a) (ha : a≤1) (hd : 0≤D)
    (he : (a*Real.sqrt x-b*Real.sqrt y)^2 ≤ (1-a)*(1-b^2)*D) :
    (1-a^2)*‖s‖^2 + 4*‖(a:ℂ)*s-(Real.sqrt y:ℂ)*((b:ℂ)*r)‖^2 ≤
    4*‖s-(Real.sqrt x:ℂ)*r‖^2 + (2+4*D)*(1-b^2)*‖r‖^2 := by
  let d := s-(Real.sqrt x:ℂ)*r
  let u := a*Real.sqrt x-b*Real.sqrt y
  let C := D*(1-b^2)*‖r‖^2
  have ha0 := hb.trans hba
  have hab := pow_le_pow_left₀ hb hba 2
  have ha1 : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ ha0 ha 2
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr (hab.trans ha1))) (sq_nonneg _)
  have hsq : (|u| * ‖r‖)^2 ≤ (1-a)*C := by
    rw [mul_pow,sq_abs]
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg ‖r‖)).trans_eq (by unfold C;ring)
  have htri : ‖(a:ℂ)*s-(Real.sqrt y:ℂ)*((b:ℂ)*r)‖ ≤ a*‖d‖ + |u| * ‖r‖ := by
    have h := norm_add_le ((a:ℂ)*d) ((u:ℂ)*r)
    have eq : (a:ℂ)*d+(u:ℂ)*r = (a:ℂ)*s-(Real.sqrt y:ℂ)*((b:ℂ)*r) := by
      unfold u d
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    rw [eq,Complex.norm_mul (a:ℂ),Complex.norm_mul (u:ℂ),
      Complex.norm_of_nonneg ha0,Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  have hbound := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (weightedSq a ‖d‖ (|u| * ‖r‖) C ha0 ha hc hsq)
  have hs : (1-a^2)*‖s‖^2 ≤ (1-a^2)*(2*‖d‖^2 + 2*‖r‖^2) :=
    mul_le_mul_of_nonneg_left (endBound s r x hx hu) (sub_nonneg.mpr ha1)
  unfold C at hbound
  change _ ≤ 4*‖d‖^2 + (2+4*D)*(1-b^2)*‖r‖^2
  linarith only [hs,hbound,mul_le_mul_of_nonneg_right hab (sq_nonneg ‖r‖),
    mul_nonneg (sq_nonneg (1-a)) (sq_nonneg ‖d‖)]
end Ca

namespace Ca
open Finset
set_option maxHeartbeats 1500000 in
lemma matrix {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ) (H : ℝ) (hh : 0 < H)
    (h : ∀ i, 0 < x i ∧ x i ≤ 1) :
    let G := max H (1/2)
    let D : ℝ := if H < 1/2 then 1/2 else 1
    let X := fun i => H*x i
    let Y := fun i => G*Real.log (x i)
    let v := fun i => c i / (Real.sqrt (x i) : ℂ)
    ker X c univ ≤ (2+4*D)*ker Y v univ := by
  intro G D X Y v
  have gd : 0 ≤ D := by unfold D;split <;> norm_num
  have gg : 0 < G := hh.trans_le (le_max_left _ _)
  let A := fun (S : Finset (Fin k)) (z : ℝ) => st X c S (H*z)
  let B := fun (S : Finset (Fin k)) (z : ℝ) => st Y v S (G*Real.log z)
  have inv (S : Finset (Fin k)) (z : ℝ) (hz : 0<z) (hu : z ≤ 1)
      (hm : ∀ i ∈ S, x i ≤ z) (hm' : S.Nonempty → ∃ i ∈ S, x i = z) :
      ker X c S - ‖A S z‖^2 + 4*‖A S z-(Real.sqrt z:ℂ)*B S z‖^2 ≤
      (2+4*D)*(ker Y v S - ‖B S z‖^2) := by
    induction S using Finset.strongInductionOn generalizing z with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨j,hj,rfl⟩ := hm' hS
        let T := S.erase j
        obtain ⟨w,wp,wy,wm,wm'⟩ : ∃ w : ℝ, 0<w ∧ w ≤ x j ∧ (∀ i ∈ T, x i ≤ w) ∧
            (T.Nonempty → ∃ i ∈ T, x i = w) := by
          by_cases ht : T.Nonempty
          · obtain ⟨l,hl,hl'⟩ := T.exists_max_image x ht
            exact ⟨x l,(h l).1,hm l (mem_of_mem_erase hl),hl',fun _ => ⟨l,hl,rfl⟩⟩
          · exact ⟨x j,hz,le_rfl,fun i hi => (ht ⟨i,hi⟩).elim,fun hh => (ht hh).elim⟩
        have prev := ih T (erase_ssubset hj) w wp (wy.trans hu) wm wm'
        have jt : j ∉ T := notMem_erase j S
        obtain ⟨sa,ka⟩ := step X c T j jt (H*w)
          (fun i hi => mul_le_mul_of_nonneg_left (wm i hi) hh.le) (mul_le_mul_of_nonneg_left wy hh.le)
        obtain ⟨sb,kb⟩ := step Y v T j jt (G*Real.log w)
          (fun i hi => mul_le_mul_of_nonneg_left (Real.log_le_log (h i).1 (wm i hi)) gg.le)
          (mul_le_mul_of_nonneg_left (Real.log_le_log wp wy) gg.le)
        have eq : insert j T = S := insert_erase hj
        rw [eq] at sa sb ka kb
        obtain ⟨hb,hba,ha,hd⟩ := expDelta w (x j) H G wp wy hu hh rfl
        have hc := control (A T w) (B T w) w (x j) _ _ D wp (wy.trans hu) hb hba ha gd hd
        have es : A S (x j) - (Real.sqrt (x j):ℂ)*B S (x j) =
            (Real.exp (H*w-H*x j):ℂ)*A T w -
             (Real.sqrt (x j):ℂ)*((Real.exp (G*Real.log w-G*Real.log (x j)):ℂ)*B T w) := by
          change st X c S (X j) - (Real.sqrt (x j):ℂ)*st Y v S (Y j) = _
          rw [sa,sb,mul_add,show (Real.sqrt (x j):ℂ)*v j = c j from
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hz).ne')]
          simp only [X,Y,A,B]
          ring
        rw [es]
        change ker X c S - ‖A S (x j)‖^2 = _ at ka
        change ker Y v S - ‖B S (x j)‖^2 = _ at kb
        rw [ka,kb]
        simp only [X,Y,A,B] at prev hc ⊢
        linarith only [prev,hc]
      · rw [not_nonempty_iff_eq_empty.mp hS]
        simp [A,B,st,ker]
  by_cases hS : (univ : Finset (Fin k)).Nonempty
  · obtain ⟨j,hj,hj'⟩ := univ.exists_max_image x hS
    have hi := inv univ (x j) (h j).1 (h j).2 hj' (fun _ => ⟨j,hj,rfl⟩)
    have e := endBound (A univ (x j)) (B univ (x j)) (x j) (h j).1 (h j).2
    linarith only [hi,e,sq_nonneg ‖A univ (x j) - (Real.sqrt (x j):ℂ)* B univ (x j)‖,
      mul_nonneg gd (sq_nonneg ‖B univ (x j)‖)]
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simp [ker]
end Ca

namespace Ca
open MeasureTheory Finset
lemma scale {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ) (H G : ℝ) (hH : 0<H) (hG : H≤G) :
    J (fun i => G*x i) c ≤ (G/H)*J (fun i => H*x i) c := by
  let r := G/H
  have hr : 1 ≤ r := (one_le_div hH).mpr hG
  have hp : 0 < r := zero_lt_one.trans_le hr
  let S := fun (a t : ℝ) => ∑ i, c i * Complex.exp (((t * (a * x i) : ℝ) : ℂ) * Complex.I)
  let F := fun (a t : ℝ) => ‖S a t‖^2 / (1+t^2)
  have hf : Integrable (F H) := by
    apply (integrable_inv_one_add_sq.const_mul ((∑ i, ‖c i‖)^2)).mono'
    · apply Continuous.aestronglyMeasurable
      have hs : Continuous (S H) := by unfold S; fun_prop
      exact (hs.norm.pow 2).div (continuous_const.add (continuous_id'.pow 2))
        (fun t => by change (1:ℝ) + t^2 ≠ 0; positivity)
    · apply ae_of_all
      intro t
      have hS : ‖S H t‖ ≤ ∑ i, ‖c i‖ := by
        unfold S
        apply (norm_sum_le _ _).trans
        simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
      change ‖‖S H t‖^2 / (1+t^2)‖ ≤ _ * (1 + t^2)⁻¹
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hS _) (by positivity)
  change (∫ t : ℝ, F G t) ≤ r * ∫ t : ℝ, F H t
  apply (mul_le_mul_iff_right₀ hp).mp
  have he := Measure.integral_comp_div (F G) r
  rw [smul_eq_mul, abs_of_pos hp] at he
  rw [← he, ← mul_assoc, ← integral_const_mul]
  apply integral_mono_of_nonneg _ (hf.const_mul (r*r))
  · apply ae_of_all
    intro t
    change F G (t/r) ≤ r*r*F H t
    have hS : S G (t/r) = S H t := by
      have hg : 0 < G := hH.trans_le hG
      have heq (i : Fin k) : t/r * (G*x i) = t * (H*x i) := by
        unfold r
        field_simp
      simp only [S, heq]
    unfold F
    rw [hS, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : r*r*(1+(t/r)^2) = r*r+t^2 := by field_simp
    have hle : 1+t^2 ≤ r*r*(1+(t/r)^2) := by rw [hid]; nlinarith
    calc
      _ ≤ ‖S H t‖^2 * (r*r*(1+(t/r)^2)) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = _ := by ring
  · apply ae_of_all
    intro t
    change 0 ≤ F G (t/r)
    unfold F
    positivity
end Ca

open Ca MeasureTheory in
theorem Conjectures.Goldbach.RoughCauchyAdditiveMellinEnergy : (by
  classical
  exact
    let E := fun (t : ℝ) => Complex.exp ((t : ℂ) * Complex.I)
    let J := fun (f : ℝ → ℂ) => ∫ t : ℝ, ‖f t‖^2 / (1 + t^2)
    ∀ (k : ℕ) (x : Fin k → ℝ) (c : Fin k → ℂ) (H : ℝ),
      0 < H → (∀ i, 0 < x i ∧ x i ≤ 1) →
    let A := fun t : ℝ => ∑ i, c i * E (H * t * x i)
    let M := fun t : ℝ => ∑ i, (c i / (Real.sqrt (x i) : ℂ)) * E (H * t * Real.log (x i))
    J A ≤ (10 + 2 / H) * J M) := by
  intro E J₀ k x c H hH hx A M
  let G := max H (1/2)
  let D : ℝ := if H < 1/2 then 1/2 else 1
  let v := fun i => c i / (Real.sqrt (x i) : ℂ)
  let X := fun i => H*x i
  let Y := fun i => G*Real.log (x i)
  let Z := fun i => H*Real.log (x i)
  have hD : 0 ≤ D := by unfold D;split <;> norm_num
  have ha : J₀ A = Ca.J X c := by
    dsimp only [J₀,A,E,Ca.J,X]
    simp only [mul_left_comm H, mul_assoc]
  have hm : J₀ M = Ca.J Z v := by
    dsimp only [J₀,M,E,Ca.J,Z,v]
    simp only [mul_left_comm H, mul_assoc]
  have h0 : 0 ≤ Ca.J Z v := by
    unfold Ca.J
    exact integral_nonneg (fun _ => by positivity)
  rw [ha,hm]
  calc
    _ ≤ (2+4*D)*Ca.J Y v := by
      rw [Ca.expand X c Ca.freq,Ca.expand Y v Ca.freq, mul_left_comm (2+4*D)]
      exact mul_le_mul_of_nonneg_left (Ca.matrix x c H hH hx) Real.pi_pos.le
    _ ≤ (2+4*D)*(G/H*Ca.J Z v) :=
      mul_le_mul_of_nonneg_left (Ca.scale (fun i => Real.log (x i)) v H G hH (le_max_left _ _))
        (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ h0
      unfold D G
      split
      · next h => rw [max_eq_right h.le];field_simp;linarith
      · next h => rw [max_eq_left (not_lt.mp h)];field_simp;linarith
