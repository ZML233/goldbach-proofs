import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaTranslatedPartialFractions
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaZeroCounting

namespace Conjectures.TriangleLogSaving.Pv06.ExplicitKernel

open Filter MeasureTheory Set Finset
open AnalyticNumberTheory.AnalyticTools.EntireFunctions AnalyticNumberTheory.RiemannZeta
open scoped Interval Topology FourierTransform ArithmeticFunction.vonMangoldt

noncomputable section

/-! ### Log-separation & shifts -/

def shift (a b : ℕ) : ℝ := Real.log ((a : ℝ) / (b : ℝ))

theorem log_step (a : ℕ) (ha : 0 < a) :
    1 / ((a : ℝ) + 1) ≤ Real.log ((a : ℝ) + 1) - Real.log (a : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at h
  have he : (a : ℝ) / ((a : ℝ) + 1) - 1 = -(1 / ((a : ℝ) + 1)) := by field_simp; ring
  rw [he] at h
  linarith

theorem log_sep {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (hne : k ≠ a) :
    1 / ((a : ℝ) + 1) ≤ |Real.log (k : ℝ) - Real.log (a : ℝ)| := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (k : ℝ) + 1 ≤ a := by exact_mod_cast (show k + 1 ≤ a by omega)
    have h := Real.log_le_log (show 0 < (k : ℝ) + 1 by positivity) h1
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hk' (by linarith)))]
    exact (one_div_le_one_div_of_le (by positivity) (by linarith : (k : ℝ) + 1 ≤ (a : ℝ) + 1)).trans
      ((log_step k hk).trans (by linarith))
  · have h1 : (a : ℝ) + 1 ≤ k := by exact_mod_cast (show a + 1 ≤ k by omega)
    have h := Real.log_le_log (show 0 < (a : ℝ) + 1 by positivity) h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha' (by linarith)))]
    exact (log_step a ha).trans (by linarith)

theorem shift_pos {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    1 / ((a : ℝ) + 1) ≤ shift a b := by
  have ha : 0 < a := hb.trans hba
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : (b : ℝ) ≤ a := by exact_mod_cast hba.le
  have h := log_sep ha hb hba.ne
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hb' h'))] at h
  unfold shift
  rw [Real.log_div ha'.ne' hb'.ne']
  linarith

theorem dilation_sep {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hne : n * b ≠ a) :
    1 / ((a : ℝ) + 1) ≤ |Real.log (n : ℝ) - shift a b| := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := log_sep ha (Nat.mul_pos hn hb) hne
  rw [Nat.cast_mul, Real.log_mul hn'.ne' hb'.ne'] at h
  unfold shift
  rw [Real.log_div ha'.ne' hb'.ne', show
    Real.log (n : ℝ) - (Real.log (a : ℝ) - Real.log (b : ℝ)) =
      Real.log (n : ℝ) + Real.log (b : ℝ) - Real.log (a : ℝ) by ring]
  exact h

/-! ### Laplace transform, vertical line, and L¹ explicit formula -/

def lap (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (f u : ℂ) * Complex.exp (z * (u : ℂ))

def line (t : ℝ) : ℂ := (3 / 2 : ℂ) + (2 * Real.pi * t : ℝ) * Complex.I

def linefun (f : ℝ → ℝ) (t : ℝ) : ℂ := lap f (line t)

def lineWeight (f : ℝ → ℝ) (u : ℝ) : ℂ := (f u : ℂ) * Complex.exp ((3 / 2 : ℂ) * (u : ℂ))

def sLine (t : ℝ) : ℂ := 1 / 2 + line t

def physicalPole (f : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (f u : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ))

theorem linefun_eq (f : ℝ → ℝ) (t : ℝ) :
    linefun f t = (𝓕⁻ (lineWeight f)) t := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  unfold linefun lap lineWeight line
  apply integral_congr_ae
  filter_upwards [] with u
  rw [smul_eq_mul, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 450000 in
theorem lineWeight_inv {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (u : ℝ) :
    (∫ t : ℝ, linefun f t * Complex.exp (-(2 * Real.pi * t * u : ℝ) * Complex.I)) = lineWeight f u := by
  let g : ℝ → ℂ := 𝓕⁻ (lineWeight f)
  have hg : linefun f = g := funext (linefun_eq f)
  have hgi : Integrable g := hg ▸ hq
  have hfwd : (𝓕 (lineWeight f)) = fun t : ℝ => g (-t) := by
    funext t
    unfold g
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  have hgi' : Integrable (𝓕 (lineWeight f)) := by
    rw [hfwd]
    exact hgi.comp_neg
  have h : (𝓕 g) u = lineWeight f u :=
    MeasureTheory.Integrable.fourier_fourierInv_eq
      (V := ℝ) (E := ℂ) (f := lineWeight f) hi hgi' hC.continuousAt
  refine Eq.trans ?_ h
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [hg, smul_eq_mul]
  have he : (-(2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I =
      ((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, mul_comm]

theorem sLine_cont : Continuous sLine := by
  have h : Continuous (fun t : ℝ => 2 * Real.pi * t) := continuous_const.mul continuous_id
  exact continuous_const.add (continuous_const.add
    ((Complex.continuous_ofReal.comp h).mul continuous_const))

theorem sLine_re (t : ℝ) : (sLine t).re = 2 := by norm_num [sLine, line, Complex.mul_re]

theorem sLine_im (t : ℝ) : (sLine t).im = 2 * Real.pi * t := by norm_num [sLine, line, Complex.mul_im]

theorem sLine_sub_ne (t : ℝ) {w : ℂ} (hw : w.re < 2) : sLine t - w ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [Complex.sub_re, sLine_re, Complex.zero_re] at h'
  linarith

theorem line_norm_exp (t : ℝ) (w : ℂ) (u : ℝ) :
    ‖Complex.exp ((w - sLine t) * (u : ℂ))‖ = Real.exp ((w.re - 2) * u) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.sub_re, sLine_re]

theorem integrable_resolvent {f : ℝ → ℝ} (hq : Integrable (linefun f))
    {w : ℂ} (hw : w.re < 2) :
    Integrable (fun t => linefun f t / (sLine t - w)) := by
  have hc : 0 < 2 - w.re := by linarith
  let g : ℝ → ℂ := fun t => (sLine t - w)⁻¹
  have hg : Continuous g :=
    (sLine_cont.sub continuous_const).inv₀ (fun t => sLine_sub_ne t hw)
  have hb : ∀ t : ℝ, ‖g t‖ ≤ (2 - w.re)⁻¹ := by
    intro t
    have hr := Complex.abs_re_le_norm (sLine t - w)
    rw [Complex.sub_re, sLine_re, abs_of_pos hc] at hr
    exact (norm_inv _).trans_le (inv_anti₀ hc hr)
  simpa only [g, div_eq_mul_inv] using
    hq.mul_bdd hg.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hb)

set_option maxHeartbeats 1200000 in
theorem resolvent_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f))
    {w : ℂ} (hw : w.re < 2) :
    (∫ t : ℝ, linefun f t / (sLine t - w)) = physicalPole f w := by
  let F := fun t u : ℝ => linefun f t * Complex.exp ((w - sLine t) * (u : ℂ))
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hExp : Integrable (fun u : ℝ => Real.exp ((w.re - 2) * u)) ν :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hP : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hq' : AEStronglyMeasurable (fun p : ℝ × ℝ => linefun f p.1) (volume.prod ν) :=
      hq.aestronglyMeasurable.comp_fst
    have he : Measurable (fun p : ℝ × ℝ => Complex.exp ((w - sLine p.1) * (p.2 : ℂ))) :=
      (Complex.continuous_exp.comp
        ((continuous_const.sub (sLine_cont.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp continuous_snd))).measurable
    apply (hq.norm.mul_prod hExp).mono' (hq'.mul he.aestronglyMeasurable)
    filter_upwards [] with p
    change ‖linefun f p.1 * Complex.exp ((w - sLine p.1) * (p.2 : ℂ))‖ ≤ _
    rw [norm_mul, line_norm_exp]
  have hLeft (t : ℝ) : (∫ u, F t u ∂ν) = linefun f t / (sLine t - w) := by
    have hRe : (w - sLine t).re < 0 := by rw [Complex.sub_re, sLine_re]; linarith
    unfold F ν
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hRe 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hn : w - sLine t ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr (sLine_sub_ne t hw)
    field_simp [hn, sLine_sub_ne t hw]
    ring
  have hRight (u : ℝ) : (∫ t, F t u) = (f u : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) := by
    have he (t : ℝ) : F t u =
        Complex.exp ((w - 2) * (u : ℂ)) * (linefun f t * Complex.exp (-(2 * Real.pi * t * u : ℝ) * Complex.I)) := by
      unfold F sLine line
      rw [mul_left_comm (Complex.exp ((w - 2) * (u : ℂ))), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [he]
    rw [integral_const_mul, lineWeight_inv hC hi hq]
    unfold lineWeight
    rw [mul_left_comm (Complex.exp ((w - 2) * (u : ℂ))), ← Complex.exp_add]
    congr 2
    ring
  simp_rw [← hLeft]
  rw [integral_integral_swap hP]
  unfold physicalPole
  simp_rw [hRight]
  rfl

theorem constant_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) :
    (∫ t : ℝ, linefun f t) = (f 0 : ℂ) := by
  simpa only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, lineWeight] using
    lineWeight_inv hC hi hq 0

def mangTerm (t : ℝ) (n : ℕ) : ℂ := LSeries.term (fun n => (Λ n : ℂ)) (sLine t) n

def primeTerm (f : ℝ → ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((Λ n * f (Real.log n) / (Real.sqrt n) : ℝ) : ℂ)

theorem mangTerm_norm (t : ℝ) (n : ℕ) : ‖mangTerm t n‖ = ‖mangTerm 0 n‖ := by
  unfold mangTerm
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, sLine_re, sLine_re]

theorem mangTerm_norm_summable : Summable fun n : ℕ => ‖mangTerm 0 n‖ := by
  apply summable_norm_iff.mpr
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt (s := sLine 0) (by rw [sLine_re]; norm_num)

theorem mangTerm_cont (n : ℕ) : Continuous (fun t => mangTerm t n) := by
  unfold mangTerm LSeries.term
  by_cases hn : n = 0
  · simpa only [hn, ite_true] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · simp only [ite_eq_right hn]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp_rw [Complex.cpow_def_of_ne_zero hn']
    have hC : Continuous (fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * sLine t)) :=
      Complex.continuous_exp.comp (continuous_const.mul sLine_cont)
    exact continuous_const.div hC (fun t => Complex.exp_ne_zero _)

theorem mangTerm_factor {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    mangTerm t n = ((Λ n / ((n : ℝ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * t * Real.log n : ℝ) * Complex.I) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn'' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold mangTerm LSeries.term
  rw [ite_eq_right hn, Complex.cpow_def_of_ne_zero hn'', ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn'.le]
  have he : (Real.log (n : ℝ) : ℂ) * sLine t =
      (((2 * Real.log (n : ℝ) : ℝ) : ℂ)) + (2 * Real.pi * t * Real.log (n : ℝ) : ℝ) * Complex.I := by
    unfold sLine line
    push_cast
    ring
  have h2 : Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 := by
    calc
      _ = Real.exp (Real.log (n : ℝ)) ^ 2 := Real.exp_nat_mul _ 2
      _ = _ := by rw [Real.exp_log hn']
  rw [he, Complex.exp_add, ← Complex.ofReal_exp, h2, Complex.ofReal_div, neg_mul, Complex.exp_neg]
  field_simp

theorem primeTerm_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (n : ℕ) :
    (∫ t : ℝ, linefun f t * mangTerm t n) = primeTerm f n := by
  by_cases hn : n = 0
  · subst n
    simp [mangTerm, LSeries.term, primeTerm]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp_rw [mangTerm_factor hn]
  have he (t : ℝ) : linefun f t *
      (((Λ n / (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.exp (-(2 * Real.pi * t * Real.log n : ℝ) * Complex.I)) =
      ((Λ n / (n : ℝ) ^ 2 : ℝ) : ℂ) * (linefun f t * Complex.exp (-(2 * Real.pi * t * Real.log n : ℝ) * Complex.I)) := by
    ring
  simp_rw [he]
  rw [integral_const_mul, lineWeight_inv hC hi hq, primeTerm, ite_eq_right hn, lineWeight]
  have he' : Complex.exp ((3 / 2 : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ)) =
      ((n : ℝ) * Real.sqrt n : ℝ) := by
    have h : (3 / 2 : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ) = ((Real.log (n : ℝ) * (1 + 1 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, ← Complex.ofReal_exp, mul_add, mul_one, Real.exp_add, Real.exp_log hn',
        show Real.log (n : ℝ) * (1 / 2) = Real.log (Real.sqrt n) by rw [Real.log_sqrt hn'.le]; ring,
        Real.exp_log (Real.sqrt_pos.mpr hn')]
  rw [he', ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [show (n : ℝ) ^ 2 = (n : ℝ) * (Real.sqrt n) ^ 2 by rw [Real.sq_sqrt hn'.le]; ring]
  field_simp

theorem primeSide {f : ℝ → ℝ} (hC : Continuous (lineWeight f)) (hi : Integrable (lineWeight f))
    (hq : Integrable (linefun f)) :
    HasSum (primeTerm f) (∫ t : ℝ, linefun f t * (-deriv riemannZeta (sLine t) / riemannZeta (sLine t))) := by
  let U := fun n t => linefun f t * mangTerm t n
  have hU (n : ℕ) : Integrable (U n) := by
    have hi' := hq.norm.mul_const ‖mangTerm 0 n‖
    apply hi'.mono' (hq.aestronglyMeasurable.mul (mangTerm_cont n).measurable.aestronglyMeasurable)
    filter_upwards [] with t
    change ‖linefun f t * mangTerm t n‖ ≤ _
    rw [norm_mul, mangTerm_norm]
  have hS : Summable fun n => ∫ t : ℝ, ‖U n t‖ := by
    have he (n : ℕ) : (∫ t : ℝ, ‖U n t‖) = (∫ t : ℝ, ‖linefun f t‖) * ‖mangTerm 0 n‖ := by
      unfold U
      simp_rw [norm_mul, mangTerm_norm]
      rw [integral_mul_const]
    simp_rw [he]
    exact mangTerm_norm_summable.mul_left _
  have h := hasSum_integral_of_summable_integral_norm hU hS
  have hEq (t : ℝ) : (∑' n, U n t) = linefun f t * (-deriv riemannZeta (sLine t) / riemannZeta (sLine t)) := by
    unfold U
    rw [tsum_mul_left]
    congr 1
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by rw [sLine_re]; norm_num)
  simp_rw [hEq, show (fun n => ∫ t : ℝ, U n t) = primeTerm f from
    funext (primeTerm_integral hC hi hq)] at h
  exact h

def centeredTerm (f : ℝ → ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  linefun f t * centeredPole w (sLine t)

theorem centeredTerm_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (hf0 : f 0 = 0)
    {w : ℂ} (hw0 : w ≠ 0) (hw : w.re ≤ 1) :
    (∫ t : ℝ, centeredTerm f w t) = physicalPole f w := by
  have hr : w.re < 2 := by linarith
  have hF (t : ℝ) : centeredTerm f w t =
      linefun f t / (sLine t - w) + linefun f t * w⁻¹ := by
    rw [centeredTerm, centeredPole_eq hw0 (sub_ne_zero.mp (sLine_sub_ne t hr))]
    ring
  simp_rw [hF]
  rw [integral_add (integrable_resolvent hq hr) (hq.mul_const _), integral_mul_const,
      resolvent_integral hC hi hq hr, constant_integral hC hi hq, hf0, Complex.ofReal_zero, zero_mul, add_zero]

theorem centeredTerm_meas {f : ℝ → ℝ} (hq : Integrable (linefun f))
    {w : ℂ} (hw0 : w ≠ 0) (hw : w.re ≤ 1) :
    AEStronglyMeasurable (centeredTerm f w) volume := by
  unfold centeredTerm centeredPole
  have hl : Continuous sLine := sLine_cont
  have hd : Continuous (fun t => w * (sLine t - w)) :=
    continuous_const.mul (hl.sub continuous_const)
  have hc := hl.div hd (fun t => mul_ne_zero hw0 (sLine_sub_ne t (by linarith)))
  exact hq.aestronglyMeasurable.mul hc.measurable.aestronglyMeasurable

theorem integrable_compact_lap {f : ℝ → ℝ} (hC : Continuous f) {r : ℝ}
    (hzero : ∀ u : ℝ, r ≤ |u| → f u = 0) (z : ℂ) :
    Integrable (fun u : ℝ => (f u : ℂ) * Complex.exp (z * (u : ℂ))) := by
  have hc : Continuous (fun u : ℝ => (f u : ℂ) * Complex.exp (z * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp hC).mul (by fun_prop)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-r) r) isCompact_Icc
  intro u hu
  by_contra h
  have hr : r ≤ |u| := by
    rw [Set.mem_Icc, not_and_or] at h
    rcases h with h | h
    · exact (show r ≤ -u by linarith).trans (neg_le_abs _)
    · exact (le_of_lt (lt_of_not_ge h)).trans (le_abs_self _)
  exact hu (by
    change (f u : ℂ) * Complex.exp (z * (u : ℂ)) = 0
    rw [hzero u hr, Complex.ofReal_zero, zero_mul])

def shape (t : ℝ) : ℝ := (1 + |t|) ^ (-(4 / 3 : ℝ))

theorem shape_le_one (t : ℝ) : shape t ≤ 1 := by
  unfold shape
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)

set_option maxHeartbeats 800000 in
theorem shape_integrable : Integrable shape := by
  let f := fun x : ℝ => x ^ (-(4 / 3 : ℝ))
  have hI : IntegrableOn f (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hi : Integrable ((Ioi (1 : ℝ)).indicator f) := hI.integrable_indicator measurableSet_Ioi
  have ht := hi.comp_add_right (1 : ℝ)
  have hPos : IntegrableOn shape (Ioi 0) := by
    apply (integrable_indicator_iff measurableSet_Ioi).mp
    convert ht using 1
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, indicator_of_mem (show x + 1 ∈ Ioi (1 : ℝ) from by change 1 < x + 1; linarith)]
      unfold shape f
      rw [abs_of_pos hx, add_comm]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x + 1 ∉ Ioi (1 : ℝ) from fun h => hx (by change 1 < x + 1 at h; linarith))]
  have hNeg : IntegrableOn shape (Iio 0) := by
    have H : IntegrableOn (fun t => shape (-t)) (Iio (-(0 : ℝ))) := hPos.comp_neg_Iio
    have he : (fun t => shape (-t)) = shape := funext (fun t => by unfold shape; rw [abs_neg])
    simpa only [he, neg_zero] using H
  have hc : IntegrableOn shape (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hPos
  have hh := hNeg.union hc
  rwa [Iio_union_Ici, integrableOn_univ] at hh

theorem shape_shift_integrable (a : ℝ) : Integrable (fun t => shape (t - a)) :=
  shape_integrable.comp_sub_right a

theorem shape_shift_integral (a : ℝ) :
    (∫ t : ℝ, shape (t - a)) = ∫ t : ℝ, shape t := by
  simpa only [sub_eq_add_neg] using integral_add_right_eq_self shape (-a)

theorem root_norm_four_thirds (Z : ZetaZeroEnumeration) :
    Summable fun n => ‖Z.zero n‖ ^ (-(4 / 3 : ℝ)) := by
  refine summable_norm_rpow_neg_of_enumeration differentiable_xi (by norm_num)
    entireOrderLe_xi_one (by rw [xi_zero]; norm_num) (by norm_num)
    Z.zero_ne_zero Z.finite_norm_le ?_
  intro ρ _
  by_cases h : ρ ∈ CriticalStripZeros
  · rw [← analyticOrderNatAt_riemannZeta_eq_xi h.2.1 h.2.2]
    exact Z.count_fiber ρ h
  have he : ({n : ℕ | Z.zero n = ρ}) = ∅ := by
    ext n
    constructor
    · intro hn
      change Z.zero n = ρ at hn
      exact False.elim (h (hn ▸ Z.mem_strip n))
    · simp
  have hn : xi ρ ≠ 0 := fun hh => h (by rw [criticalStripZeros_eq_xi_zeros]; exact hh)
  rw [he, Set.ncard_empty, analyticOrderNatAt,
    (analyticOnNhd_xi ρ trivial).analyticOrderAt_eq_zero.mpr hn]
  rfl

theorem triv_norm_four_thirds :
    Summable fun n => ‖trivialZetaZero n‖ ^ (-(4 / 3 : ℝ)) := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-(4 / 3 : ℝ)) < -1))
  apply ((summable_nat_add_iff 1).mpr h |>.mul_left (2 ^ (-(4 / 3 : ℝ)))).congr
  intro n
  have he : ‖trivialZetaZero n‖ = 2 * ((n : ℝ) + 1) := by
    unfold trivialZetaZero
    rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by simp, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [he, Real.mul_rpow (by norm_num) (by positivity), Nat.cast_add, Nat.cast_one]

theorem abs_prod_bound (t v : ℝ) :
    (1 + |t|) ^ (-(2 / 3 : ℝ)) * (1 + |t - v|) ^ (-(2 / 3 : ℝ)) ≤ (shape t + shape (t - v)) / 2 := by
  let a := (1 + |t|) ^ (-(2 / 3 : ℝ))
  let b := (1 + |t - v|) ^ (-(2 / 3 : ℝ))
  have ha : a ^ 2 = shape t := by
    unfold a shape
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hb : b ^ 2 = shape (t - v) := by
    unfold b shape
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  change a * b ≤ _
  rw [← ha, ← hb]
  nlinarith [sq_nonneg (a - b)]

theorem sLine_size (t : ℝ) :
    1 ≤ ‖sLine t‖ ∧ ‖sLine t‖ ≤ (2 + 2 * Real.pi) * (1 + |t|) := by
  have hr := Complex.abs_re_le_norm (sLine t)
  rw [sLine_re, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hr
  refine ⟨(by norm_num : (1 : ℝ) ≤ 2).trans hr, ?_⟩
  have h := Complex.norm_le_abs_re_add_abs_im (sLine t)
  rw [sLine_re, sLine_im, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
  exact h.trans (by nlinarith [abs_nonneg t, Real.pi_pos])

theorem sLine_dist_size (w : ℂ) (hw : w.re ≤ 1) (t : ℝ) :
    1 ≤ ‖sLine t - w‖ ∧ 1 + |t - w.im / (2 * Real.pi)| ≤ 2 * ‖sLine t - w‖ := by
  have hr := Complex.abs_re_le_norm (sLine t - w)
  rw [Complex.sub_re, sLine_re, abs_of_nonneg (by linarith : 0 ≤ 2 - w.re)] at hr
  have hd : 1 ≤ ‖sLine t - w‖ := (by linarith : 1 ≤ 2 - w.re).trans hr
  refine ⟨hd, ?_⟩
  have hi := Complex.abs_im_le_norm (sLine t - w)
  have hp : 0 < 2 * Real.pi := by positivity
  have hp1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [Complex.sub_im, sLine_im, show 2 * Real.pi * t - w.im =
    (2 * Real.pi) * (t - w.im / (2 * Real.pi)) by field_simp, abs_mul, abs_of_pos hp] at hi
  have hI := (le_mul_of_one_le_left (abs_nonneg (t - w.im / (2 * Real.pi))) hp1).trans hi
  linarith

def poleConst (Q : ℝ) : ℝ := Q * 2 ^ ((1 / 3 : ℝ)) * (2 + 2 * Real.pi) ^ ((4 / 3 : ℝ)) * 2 ^ ((2 / 3 : ℝ))

theorem weighted_centered_bound {f : ℝ → ℝ} (Q : ℝ) (hQ : 0 ≤ Q)
    (hq : ∀ t, ‖linefun f t‖ ≤ Q / (1 + |t|) ^ 2) {w : ℂ} (hw0 : w ≠ 0) (hw : w.re ≤ 1)
    (t : ℝ) :
    ‖centeredTerm f w t‖ ≤ (poleConst Q / 2) * ‖w‖ ^ (-(4 / 3 : ℝ)) *
      (shape t + shape (t - w.im / (2 * Real.pi))) := by
  let S := ‖sLine t‖
  let R := ‖w‖
  let D := ‖sLine t - w‖
  let a := 1 + |t|
  let b := 1 + |t - w.im / (2 * Real.pi)|
  let C := 2 + 2 * Real.pi
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hC : 0 < C := by unfold C; positivity
  have hS : 1 ≤ S := (sLine_size t).1
  have hD : 1 ≤ D := (sLine_dist_size w hw t).1
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hR : 0 < R := norm_pos_iff.mpr hw0
  have hRD : R ≤ 2 * S * D := by
    have h1 : R ≤ S + D := by
      calc R = ‖sLine t - (sLine t - w)‖ := by rw [sub_sub_cancel]
        _ ≤ S + D := norm_sub_le _ _
    have h2 := mul_le_mul_of_nonneg_left hD hS0.le
    have h3 := mul_le_mul_of_nonneg_right hS hD0.le
    nlinarith only [h1, h2, h3]
  have hbD : b / 2 ≤ D := by have h := (sLine_dist_size w hw t).2; change b ≤ 2 * D at h; linarith
  have hα := Real.rpow_le_rpow hR.le hRD (by norm_num : 0 ≤ (1 / 3 : ℝ))
  have hRpow : R ^ ((4 / 3 : ℝ)) = R * R ^ ((1 / 3 : ℝ)) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hR, Real.rpow_one]
  have hSpow : S ^ ((4 / 3 : ℝ)) = S * S ^ ((1 / 3 : ℝ)) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hS0, Real.rpow_one]
  have hDpow : D = D ^ ((1 / 3 : ℝ)) * D ^ ((2 / 3 : ℝ)) := by
    rw [← Real.rpow_add hD0, show (1 / 3 + 2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hFrac : S / (R * D) ≤ (2 ^ ((1 / 3 : ℝ)) * S ^ ((4 / 3 : ℝ))) * (R ^ (-(4 / 3 : ℝ)) * D ^ (-(2 / 3 : ℝ))) := by
    calc
      _ = S * R ^ ((1 / 3 : ℝ)) / (R ^ ((4 / 3 : ℝ)) * D) := by rw [hRpow]; field_simp
      _ ≤ S * (2 * S * D) ^ ((1 / 3 : ℝ)) / (R ^ ((4 / 3 : ℝ)) * D) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα hS0.le) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) hD0.le, Real.mul_rpow (by norm_num) hS0.le,
          hSpow, Real.rpow_neg hR.le, Real.rpow_neg hD0.le]
        conv_lhs => enter [2, 2]; rw [hDpow]
        field_simp
  have hAS : S ^ ((4 / 3 : ℝ)) ≤ C ^ ((4 / 3 : ℝ)) * a ^ ((4 / 3 : ℝ)) := by
    rw [← Real.mul_rpow hC.le ha.le]
    exact Real.rpow_le_rpow hS0.le (sLine_size t).2 (by norm_num)
  have hBD : D ^ (-(2 / 3 : ℝ)) ≤ 2 ^ ((2 / 3 : ℝ)) * b ^ (-(2 / 3 : ℝ)) := by
    rw [Real.rpow_neg hD0.le, Real.rpow_neg hb.le]
    calc
      _ ≤ ((b / 2) ^ ((2 / 3 : ℝ)))⁻¹ := inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) hbD (by norm_num))
      _ = _ := by rw [Real.div_rpow hb.le (by norm_num), inv_div, div_eq_mul_inv]
  have hAeq : a ^ ((4 / 3 : ℝ)) / a ^ 2 = a ^ (-(2 / 3 : ℝ)) := by
    rw [← (Real.rpow_natCast a 2), ← Real.rpow_sub ha]
    norm_num
  unfold centeredTerm centeredPole
  rw [norm_mul, norm_div, norm_mul]
  change ‖linefun f t‖ * (S / (R * D)) ≤ _
  calc
    _ ≤ (Q / a ^ 2) * ((2 ^ ((1 / 3 : ℝ)) * S ^ ((4 / 3 : ℝ))) * (R ^ (-(4 / 3 : ℝ)) * D ^ (-(2 / 3 : ℝ)))) :=
      mul_le_mul (hq t) hFrac (by positivity) (by positivity)
    _ ≤ Q / a ^ 2 * (2 ^ (1 / 3 : ℝ) * (C ^ (4 / 3 : ℝ) * a ^ (4 / 3 : ℝ)) *
          (R ^ (-(4 / 3 : ℝ)) * (2 ^ (2 / 3 : ℝ) * b ^ (-(2 / 3 : ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        gcongr
    _ = (poleConst Q * R ^ (-(4 / 3 : ℝ))) * (a ^ (-(2 / 3 : ℝ)) * b ^ (-(2 / 3 : ℝ))) := by
      unfold poleConst
      rw [← hAeq]
      ring
    _ ≤ (poleConst Q / 2) * R ^ (-(4 / 3 : ℝ)) * (shape t + shape (t - w.im / (2 * Real.pi))) := by
      have hh := mul_le_mul_of_nonneg_left (abs_prod_bound t (w.im / (2 * Real.pi)))
        (show 0 ≤ poleConst Q * R ^ (-(4 / 3 : ℝ)) by unfold poleConst; positivity)
      exact hh.trans_eq (by ring)

theorem integrable_tsum_of_L1 {U : ℕ → ℝ → ℂ} (hU : ∀ n, Integrable (U n))
    (hS : Summable fun n => ∫ t : ℝ, ‖U n t‖)
    (hpoint : ∀ t, Summable fun n => ‖U n t‖) :
    Integrable (fun t : ℝ => ∑' n, U n t) := by
  constructor
  · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k t => ∑ n ∈ Finset.range k, U n t) ?_ ?_
    · intro k
      exact (integrable_finsetSum _ (fun n _ => hU n)).aestronglyMeasurable
    · filter_upwards [] with t
      exact (hpoint t).of_norm.hasSum.tendsto_sum_nat
  apply hasFiniteIntegral_iff_eNorm.mpr
  calc
    _ ≤ ∫⁻ t : ℝ, ∑' n, ‖U n t‖ₑ :=
      lintegral_mono fun t => eNorm_tsum_le_tsum_eNorm
    _ = ∑' n, ∫⁻ t : ℝ, ‖U n t‖ₑ :=
      lintegral_tsum (fun n => (hU n).aestronglyMeasurable.aemeasurable.eNorm)
    _ < ⊤ := by
      simp_rw [← eNorm_integral_norm_eq_lintegral_eNorm (hU _)]
      rw [lt_top_iff_ne_top]
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hS.abs)

theorem centered_L1_sums {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (hf0 : f 0 = 0)
    (Q : ℝ) (hQ : 0 ≤ Q) (hLine : ∀ t, ‖linefun f t‖ ≤ Q / (1 + |t|) ^ 2)
    (w : ℕ → ℂ) (hw0 : ∀ n, w n ≠ 0) (hw : ∀ n, (w n).re ≤ 1)
    (hs : Summable fun n => ‖w n‖ ^ (-(4 / 3 : ℝ))) :
    HasSum (fun n => physicalPole f (w n))
      (∫ t : ℝ, linefun f t * (∑' n, centeredPole (w n) (sLine t))) ∧
    Integrable (fun t : ℝ => linefun f t * (∑' n, centeredPole (w n) (sLine t))) := by
  let U := fun n => centeredTerm f (w n)
  let b := fun n => ‖w n‖ ^ (-(4 / 3 : ℝ))
  let K := poleConst Q / 2
  let v := fun n => (w n).im / (2 * Real.pi)
  have hK : 0 ≤ K := by unfold K poleConst; positivity
  have hb (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  have hbd (n : ℕ) (t : ℝ) : ‖U n t‖ ≤ (K * b n) * (shape t + shape (t - v n)) :=
    weighted_centered_bound Q hQ hLine (hw0 n) (hw n) t
  have hdom (n : ℕ) : Integrable (fun t : ℝ => (K * b n) * (shape t + shape (t - v n))) :=
    (shape_integrable.add (shape_shift_integrable (v n))).const_mul _
  have hU (n : ℕ) : Integrable (U n) :=
    (hdom n).mono' (centeredTerm_meas hq (hw0 n) (hw n))
      (Filter.Eventually.of_forall (hbd n))
  have hP (t : ℝ) : Summable fun n => ‖U n t‖ := by
    apply (hs.mul_left (2 * K)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    exact (hbd n t).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (shape_le_one t) (shape_le_one (t - v n))) (mul_nonneg hK (hb n))).trans_eq (by ring))
  have hS : Summable fun n => ∫ t : ℝ, ‖U n t‖ := by
    let J := ∫ t : ℝ, shape t
    apply (hs.mul_left (2 * K * J)).of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    refine (integral_mono (hU n).norm (hdom n) (hbd n)).trans_eq ?_
    rw [integral_const_mul, integral_add shape_integrable (shape_shift_integrable (v n)),
      shape_shift_integral]
    change K * b n * (J + J) = _
    ring
  have hSumFn (t : ℝ) : (∑' n, U n t) = linefun f t * (∑' n, centeredPole (w n) (sLine t)) := by
    unfold U centeredTerm
    rw [tsum_mul_left]
  have h := hasSum_integral_of_summable_integral_norm hU hS
  have hInt := integrable_tsum_of_L1 hU hS hP
  refine ⟨?_, ?_⟩
  · simp_rw [hSumFn, show (fun n => ∫ t : ℝ, U n t) = (fun n => physicalPole f (w n)) from
      funext (fun n => centeredTerm_integral hC hi hq hf0 (hw0 n) (hw n))] at h
    exact h
  · simpa only [hSumFn] using hInt

theorem compare_L1 (Z : ZetaZeroEnumeration) {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (hf0 : f 0 = 0)
    (Q : ℝ) (hQ : 0 ≤ Q) (hLine : ∀ t, ‖linefun f t‖ ≤ Q / (1 + |t|) ^ 2) :
    Summable (fun n => physicalPole f (Z.zero n)) ∧
      Summable (fun n => physicalPole f (trivialZetaZero n)) ∧
      (∑' n, primeTerm f n) = physicalPole f 1 -
        (∑' n, physicalPole f (Z.zero n)) - ∑' n, physicalPole f (trivialZetaZero n) := by
  have h1 (n : ℕ) := (mem_criticalStripZeros.mp (Z.mem_strip n)).2.2
  have hZ1 : ∀ n, (Z.zero n).re ≤ 1 := fun n => (h1 n).le
  have hT1 : ∀ n, (trivialZetaZero n).re ≤ 1 := by
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    simp [trivialZetaZero, Complex.mul_re]
    linarith
  obtain ⟨hS, hSi⟩ := centered_L1_sums hC hi hq hf0 Q hQ hLine Z.zero
    Z.zero_ne_zero hZ1 (root_norm_four_thirds Z)
  obtain ⟨hT, hTi⟩ := centered_L1_sums hC hi hq hf0 Q hQ hLine trivialZetaZero
    trivialZetaZero_ne_zero hT1 triv_norm_four_thirds
  have hP := (primeSide hC hi hq).tsum_eq
  refine ⟨hS.summable, hT.summable, hP.trans ?_⟩
  have hP1 := (integrable_resolvent (w := 1) hq (by norm_num)).add (hq.mul_const ((1 : ℂ)⁻¹))
  have hP2 : Integrable (centeredTerm f 1) := by
    convert hP1 using 1
    funext t
    dsimp [centeredTerm]
    rw [centeredPole_eq one_ne_zero (sub_ne_zero.mp (sLine_sub_ne t (w := 1) (by norm_num)))]
    ring
  have hA (t : ℝ) :
      linefun f t * (-deriv riemannZeta (sLine t) / riemannZeta (sLine t)) =
        linefun f t * (-Complex.log (2 * (Real.pi : ℂ))) + centeredTerm f 1 t -
        linefun f t * (∑' n, centeredPole (Z.zero n) (sLine t)) -
        linefun f t * (∑' n, centeredPole (trivialZetaZero n) (sLine t)) := by
    rw [Z.neg_logDeriv_eq_centered (sub_ne_zero.mp (sLine_sub_ne t (w := 1) (by norm_num)))
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re
        (by rw [sLine_re]; norm_num)), centeredTerm]
    ring
  simp_rw [hA]
  let A : ℝ → ℂ := fun t => linefun f t * (-Complex.log (2 * (Real.pi : ℂ)))
  let B : ℝ → ℂ := centeredTerm f 1
  let C : ℝ → ℂ := fun t => linefun f t * (∑' n, centeredPole (Z.zero n) (sLine t))
  let D : ℝ → ℂ := fun t => linefun f t * (∑' n, centeredPole (trivialZetaZero n) (sLine t))
  have hAi : Integrable A := hq.mul_const _
  have hBi : Integrable B := hP2
  have hCi : Integrable C := hSi
  have hDi : Integrable D := hTi
  change (∫ t : ℝ, (A + B - C - D) t) = _
  rw [integral_sub' ((hAi.add hBi).sub hCi) hDi, integral_sub' (hAi.add hBi) hCi,
      integral_add' hAi hBi]
  dsimp only [A, B, C, D]
  rw [integral_mul_const, constant_integral hC hi hq, hf0, Complex.ofReal_zero, zero_mul, zero_add,
      centeredTerm_integral hC hi hq hf0 one_ne_zero (by norm_num), ← hS.tsum_eq, ← hT.tsum_eq]

/-! ### Critical strip zeros, positive ordinates, and unit-block zero counting -/

def critPt (y : ℝ) : ℂ := 1 / 2 + (y : ℂ) * Complex.I

theorem critPt_re (y : ℝ) : (critPt y).re = 1 / 2 := by norm_num [critPt, Complex.mul_re]
theorem critPt_im (y : ℝ) : (critPt y).im = y := by norm_num [critPt, Complex.mul_im]

theorem critPt_eta {w : ℂ} (hw : w.re = 1 / 2) : critPt w.im = w := by
  apply Complex.ext <;> simp [critPt_re, critPt_im, hw]

def ord (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (critPt y)

theorem ord_pos_iff (y : ℝ) : 0 < ord y ↔ critPt y ∈ CriticalStripZeros := by
  rw [mem_criticalStripZeros, critPt_re]
  simp only [show 0 < (1 / 2 : ℝ) by norm_num, show (1 / 2 : ℝ) < 1 by norm_num, and_true]
  constructor
  · exact fun h => apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  intro h
  have hx : xi ≠ 0 := by
    intro he
    have hv := congrFun he 0
    rw [xi_zero] at hv
    norm_num at hv
  have htop := analyticOrderAt_ne_top_of_differentiable_ne_zero differentiable_xi hx (critPt y)
  have ha : AnalyticAt ℂ xi (critPt y) := analyticOnNhd_xi _ trivial
  have h0 : xi (critPt y) = 0 := by
    have hh : critPt y ∈ CriticalStripZeros := ⟨h, by rw [critPt_re]; norm_num,
      by rw [critPt_re]; norm_num⟩
    rw [criticalStripZeros_eq_xi_zeros] at hh
    exact hh
  have hn := ha.analyticOrderAt_ne_zero.mpr h0
  rw [← Nat.cast_analyticOrderNatAt htop] at hn
  have hN : 0 < analyticOrderNatAt xi (critPt y) := by
    exact Nat.pos_of_ne_zero (fun he => hn (by simp [he]))
  unfold ord
  rw [analyticOrderNatAt_riemannZeta_eq_xi (by rw [critPt_re]; norm_num)
    (by rw [critPt_re]; norm_num)]
  exact hN

theorem root_re {ρ : ℂ} (hRH : RiemannHypothesis) (hρ : ρ ∈ CriticalStripZeros) :
    ρ.re = 1 / 2 := riemannHypothesisProp_iff_criticalStripZeros.mp
      (riemannHypothesisProp_iff_mathlib.mpr hRH) ρ hρ

theorem finite_complex_window (H : ℝ) :
    {ρ : CriticalStripZeros | |(ρ : ℂ).im| ≤ H}.Finite := by
  have hs : {ρ : ℂ | ρ ∈ CriticalStripZeros ∧ |ρ.im| ≤ H}.Finite :=
    (criticalStripZeros_strip_finite (-H) H).subset (fun ρ h =>
      ⟨h.1, (abs_le.mp h.2).1, (abs_le.mp h.2).2⟩)
  exact (hs.preimage Subtype.val_injective.injOn).subset (fun ρ h => ⟨ρ.property, h⟩)

def complexWindow (H : ℝ) : Finset CriticalStripZeros := (finite_complex_window H).toFinset

def posPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => 0 < (ρ : ℂ).im)

def negPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => (ρ : ℂ).im < 0)

def centerPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => (ρ : ℂ).im = 0)

def imEmbedding (hRH : RiemannHypothesis) : CriticalStripZeros ↪ ℝ :=
  ⟨fun ρ => (ρ : ℂ).im, fun a b h => by
    apply Subtype.ext
    exact Complex.ext ((root_re hRH a.property).trans (root_re hRH b.property).symm) h⟩

def positiveOrdinates (hRH : RiemannHypothesis) (H : ℝ) : Finset ℝ :=
  (posPart H).map (imEmbedding hRH)

theorem positiveOrdinates_spec (hRH : RiemannHypothesis) (H y : ℝ) :
    y ∈ positiveOrdinates hRH H ↔ y ∈ Ioc 0 H ∧ 0 < ord y := by
  unfold positiveOrdinates
  rw [Finset.mem_map]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hp := (Finset.mem_filter.mp hρ).2
    have hw : |(ρ : ℂ).im| ≤ H := (finite_complex_window H).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
    change ((ρ : ℂ).im ∈ Ioc 0 H) ∧ 0 < ord (ρ : ℂ).im
    refine ⟨⟨hp, (le_abs_self _).trans hw⟩, (ord_pos_iff _).mpr ?_⟩
    rw [critPt_eta (root_re hRH ρ.property)]
    exact ρ.property
  · rintro ⟨hy, ho⟩
    have hρ := (ord_pos_iff y).mp ho
    let ρ : CriticalStripZeros := ⟨critPt y, hρ⟩
    have hi : (ρ : ℂ).im = y := critPt_im y
    refine ⟨ρ, Finset.mem_filter.mpr ⟨(finite_complex_window H).mem_toFinset.mpr ?_, ?_⟩, hi⟩
    · change |(ρ : ℂ).im| ≤ H
      rw [hi, abs_of_pos hy.1]
      exact hy.2
    · exact hi.symm ▸ hy.1

def conjugateRoot (ρ : CriticalStripZeros) : CriticalStripZeros :=
  ⟨star (ρ : ℂ), star_mem_criticalStripZeros ρ.property⟩

theorem conjugateRoot_involutive : Function.Involutive conjugateRoot := by
  intro ρ
  apply Subtype.ext
  exact star_star (ρ : ℂ)

theorem conjugateRoot_im (ρ : CriticalStripZeros) :
    (conjugateRoot ρ : ℂ).im = -(ρ : ℂ).im := Complex.conj_im _

theorem conjugateRoot_mem_neg {H : ℝ} {ρ : CriticalStripZeros} :
    conjugateRoot ρ ∈ negPart H ↔ ρ ∈ posPart H := by
  unfold posPart negPart complexWindow
  rw [Finset.mem_filter, Finset.mem_filter, (finite_complex_window H).mem_toFinset,
    (finite_complex_window H).mem_toFinset]
  change (|(conjugateRoot ρ : ℂ).im| ≤ H ∧ (conjugateRoot ρ : ℂ).im < 0) ↔
    (|(ρ : ℂ).im| ≤ H ∧ 0 < (ρ : ℂ).im)
  rw [conjugateRoot_im, abs_neg, neg_lt_zero]

def mult (ρ : CriticalStripZeros) : ℕ := analyticOrderNatAt riemannZeta (ρ : ℂ)

theorem conjugateRoot_mult (ρ : CriticalStripZeros) : mult (conjugateRoot ρ) = mult ρ :=
  analyticOrderNatAt_riemannZeta_star ρ.property.2.1 ρ.property.2.2

theorem finite_num_window (Z : ZetaZeroEnumeration) (H : ℝ) :
    {n | |(Z.zero n).im| ≤ H}.Finite := by
  apply (Z.finite_norm_le (H + 1)).subset
  intro n hn
  have hr := (mem_criticalStripZeros.mp (Z.mem_strip n)).2
  have hh := Complex.norm_le_abs_re_add_abs_im (Z.zero n)
  rw [abs_of_pos hr.1] at hh
  change |(Z.zero n).im| ≤ H at hn
  exact hh.trans (by linarith [hr.2])

lemma zeroCountUpTo_zero : (zeroCountUpTo 0 : ℝ) = 0 := by
  have h0 : zeroCountUpTo 0 = 0 := by
    rw [zeroCountUpTo_eq_sum]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hρ
    have hle := ((criticalStripZeros_strip_finite 0 0).mem_toFinset.mp hmem).2.2
    linarith
  exact_mod_cast h0

lemma zeroCountUpTo_mono {a b : ℝ} (hab : a ≤ b) :
    (zeroCountUpTo a : ℝ) ≤ (zeroCountUpTo b : ℝ) := by
  exact_mod_cast (by
    rw [zeroCountUpTo_eq_sum, zeroCountUpTo_eq_sum]
    refine Finset.sum_le_sum_of_subset ?_
    intro ρ hρ
    rw [Finset.mem_filter, (criticalStripZeros_strip_finite 0 a).mem_toFinset] at hρ
    rw [Finset.mem_filter, (criticalStripZeros_strip_finite 0 b).mem_toFinset]
    exact ⟨⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2.trans hab⟩, hρ.2⟩ :
    zeroCountUpTo a ≤ zeroCountUpTo b)

lemma zeroCountUpTo_unit_step :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (zeroCountUpTo ((k : ℝ) + 1) : ℝ) - (zeroCountUpTo (k : ℝ) : ℝ) ≤
        C * Real.log ((k : ℝ) + 2) := by
  obtain ⟨c, hc, hRVM⟩ := riemannVonMangoldt_asymptotic
  let R : ℝ := 2 * Real.pi * Real.exp 1
  have hR1 : 1 ≤ R := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
    have hp := Real.pi_gt_three
    unfold R; nlinarith
  have hRpos : 0 < R := by linarith
  let C0 : ℝ := max (2 * (zeroCountUpTo 2 : ℝ) + 1) (2 * c + 2)
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C0, hC0_pos, fun k => ?_⟩
  by_cases hk : k < 2
  · have hk1 : ((k : ℝ) + 1) ≤ 2 := by
      exact_mod_cast (show k + 1 ≤ 2 by omega)
    have hlog : 1 / 2 ≤ Real.log ((k : ℝ) + 2) := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
    have hm := zeroCountUpTo_mono hk1
    have hnn : (0 : ℝ) ≤ (zeroCountUpTo (k : ℝ) : ℝ) := Nat.cast_nonneg _
    have hC0 : 2 * (zeroCountUpTo 2 : ℝ) + 1 ≤ C0 := le_max_left _ _
    nlinarith
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hhi := (abs_le.mp (hRVM ((k : ℝ) + 1) hk1)).2
    have hlo := (abs_le.mp (hRVM (k : ℝ) hk2)).1
    have hdiff_log : ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / R) -
        (k : ℝ) * Real.log ((k : ℝ) / R) ≤ Real.log ((k : ℝ) + 2) + 1 := by
      have hsplit : ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / R) -
          (k : ℝ) * Real.log ((k : ℝ) / R) =
          Real.log (((k : ℝ) + 1) / R) +
          (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [Real.log_div (by positivity) hRpos.ne', Real.log_div hkpos.ne' hRpos.ne',
            Real.log_div (by positivity) hkpos.ne']
        ring
      rw [hsplit]
      have h1 : Real.log (((k : ℝ) + 1) / R) ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log (by positivity) ((div_le_iff₀ hRpos).mpr (by nlinarith))
      have h2 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have hl := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / (k : ℝ) by positivity)
        have he : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hkpos.ne']; ring
        linarith
      have h3 : (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 := by
        calc
          (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ))
            ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left h2 hkpos.le
          _ = 1 := by field_simp [hkpos.ne']
      linarith
    have hlog_ge : 1 / 2 ≤ Real.log ((k : ℝ) + 2) := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ (k : ℝ) + 2)]
    have hlog_k : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log hkpos (by linarith)
    have hlog_k1 : Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hmain : (((k : ℝ) + 1) / (2 * Real.pi)) * Real.log (((k : ℝ) + 1) / R) -
        ((k : ℝ) / (2 * Real.pi)) * Real.log ((k : ℝ) / R) ≤ 2 * Real.log ((k : ℝ) + 2) := by
      have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hdiv : (((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / R) -
          (k : ℝ) * Real.log ((k : ℝ) / R)) / (2 * Real.pi) ≤
          (Real.log ((k : ℝ) + 2) + 1) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hdiff_log (by positivity)
      have hdiv2 : (Real.log ((k : ℝ) + 2) + 1) / (2 * Real.pi) ≤ 2 * Real.log ((k : ℝ) + 2) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith [show (((k : ℝ) + 1) / (2 * Real.pi)) * Real.log (((k : ℝ) + 1) / R) -
          ((k : ℝ) / (2 * Real.pi)) * Real.log ((k : ℝ) / R) =
          (((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / R) -
            (k : ℝ) * Real.log ((k : ℝ) / R)) / (2 * Real.pi) by ring]
    have hC0 : 2 * c + 2 ≤ C0 := le_max_right _ _
    have hsub : (zeroCountUpTo ((k : ℝ) + 1) : ℝ) - (zeroCountUpTo (k : ℝ) : ℝ) ≤
        2 * Real.log ((k : ℝ) + 2) + c * Real.log ((k : ℝ) + 1) + c * Real.log (k : ℝ) := by
      change (zeroCountUpTo ((k : ℝ) + 1) : ℝ) -
        ((((k : ℝ) + 1) / (2 * Real.pi)) * Real.log (((k : ℝ) + 1) / R) + 7 / 8) ≤
        c * Real.log ((k : ℝ) + 1) at hhi
      change -(c * Real.log (k : ℝ)) ≤ (zeroCountUpTo (k : ℝ) : ℝ) -
        (((k : ℝ) / (2 * Real.pi)) * Real.log ((k : ℝ) / R) + 7 / 8) at hlo
      linarith
    have herr : c * Real.log ((k : ℝ) + 1) + c * Real.log (k : ℝ) ≤ 2 * c * Real.log ((k : ℝ) + 2) := by
      nlinarith
    nlinarith

lemma posPart_mass_eq (H : ℝ) :
    (∑ ρ ∈ posPart H, (mult ρ : ℝ)) = (zeroCountUpTo H : ℝ) := by
  have he : (posPart H).map
      (⟨Subtype.val, Subtype.val_injective⟩ : CriticalStripZeros ↪ ℂ) =
      (criticalStripZeros_strip_finite 0 H).toFinset.filter (fun ρ : ℂ => 0 < ρ.im) := by
    ext ρ
    rw [Finset.mem_map, Finset.mem_filter, (criticalStripZeros_strip_finite 0 H).mem_toFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hp := (Finset.mem_filter.mp hz).2
      have hW := (finite_complex_window H).mem_toFinset.mp (Finset.mem_filter.mp hz).1
      exact ⟨⟨z.property, hp.le, (le_abs_self _).trans hW⟩, hp⟩
    · rintro ⟨⟨hr, _, hH⟩, hp⟩
      refine ⟨⟨ρ, hr⟩, Finset.mem_filter.mpr ⟨(finite_complex_window H).mem_toFinset.mpr ?_, hp⟩, rfl⟩
      change |ρ.im| ≤ H
      rwa [abs_of_pos hp]
  rw [zeroCountUpTo_eq_sum, Nat.cast_sum, ← he, Finset.sum_map]
  rfl

lemma num_Ioc_card (Z : ZetaZeroEnumeration) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((((finite_num_window Z b).toFinset.filter
      (fun n => a < (Z.zero n).im ∧ (Z.zero n).im ≤ b)).card : ℝ)) =
      (zeroCountUpTo b : ℝ) - (zeroCountUpTo a : ℝ) := by
  let K := (finite_num_window Z b).toFinset.filter (fun n => a < (Z.zero n).im ∧ (Z.zero n).im ≤ b)
  let W : Finset CriticalStripZeros :=
    (posPart b).filter (fun ρ : CriticalStripZeros => a < (ρ : ℂ).im)
  let g : ℂ → ℂ := fun w => if a < w.im ∧ w.im ≤ b then 1 else 0
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    refine ite_eq_right fun h => hn ?_
    have habs : |(Z.zero n).im| ≤ b := by
      rw [abs_of_pos (lt_of_le_of_lt ha h.1)]
      exact h.2
    exact Finset.mem_filter.mpr ⟨(finite_num_window Z b).mem_toFinset.mpr habs, h⟩
  have hD := (Z.hasSum_distinct hg).tsum_eq
  rw [tsum_eq_sum (s := W) (fun ρ hρ => by
    have hnot : ¬ (a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b) := by
      rintro ⟨h1, h2⟩
      apply hρ
      have habs : |(ρ : ℂ).im| ≤ b := by rw [abs_of_pos (lt_of_le_of_lt ha h1)]; exact h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(finite_complex_window b).mem_toFinset.mpr habs, lt_of_le_of_lt ha h1⟩, h1⟩
    simp [g, hnot])] at hD
  have hK : (∑ n ∈ K, g (Z.zero n)) = (K.card : ℂ) := by
    rw [show (K.card : ℂ) = ∑ _n ∈ K, (1 : ℂ) by simp]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_filter.mp hn).2
  have hW : (∑ ρ ∈ W, (mult ρ : ℂ) * g ρ) = ∑ ρ ∈ W, (mult ρ : ℂ) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h1 : a < (ρ : ℂ).im := (Finset.mem_filter.mp hρ).2
    have h2 : (ρ : ℂ).im ≤ b := by
      have hm := (finite_complex_window b).mem_toFinset.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
      exact (le_abs_self _).trans hm
    simp [g, h1, h2]
  have hcard : (K.card : ℝ) = ∑ ρ ∈ W, (mult ρ : ℝ) := by
    have hre := congrArg Complex.re (hK.symm.trans (hD.symm.trans hW))
    simpa [Complex.re_sum] using hre
  rw [hcard]
  have hsplit : posPart b = posPart a ∪ W := by
    ext ρ
    simp only [W, posPart, Finset.mem_union, Finset.mem_filter,
      Set.Finite.mem_toFinset, complexWindow, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hp⟩
      rw [abs_of_pos hp] at hb
      by_cases hle : (ρ : ℂ).im ≤ a
      · left; exact ⟨by rwa [abs_of_pos hp], hp⟩
      · right; exact ⟨⟨by rwa [abs_of_pos hp], hp⟩, lt_of_not_ge hle⟩
    · rintro (⟨ha', hp⟩ | ⟨⟨hb, hp⟩, _⟩)
      · exact ⟨ha'.trans hab, hp⟩
      · exact ⟨hb, hp⟩
  have hdisj : Disjoint (posPart a) W := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hle : (ρ : ℂ).im ≤ a := (le_abs_self _).trans
      ((finite_complex_window a).mem_toFinset.mp (Finset.mem_filter.mp h1).1)
    have hgt : a < (ρ : ℂ).im := (Finset.mem_filter.mp h2).2
    linarith
  have hsum := Finset.sum_union hdisj (f := fun ρ => (mult ρ : ℝ))
  rw [← hsplit, posPart_mass_eq b, posPart_mass_eq a] at hsum
  linarith

lemma num_Ico_neg_card (Z : ZetaZeroEnumeration) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((((finite_num_window Z b).toFinset.filter
      (fun n => -b ≤ (Z.zero n).im ∧ (Z.zero n).im < -a)).card : ℝ)) =
      (zeroCountUpTo b : ℝ) - (zeroCountUpTo a : ℝ) := by
  let K := (finite_num_window Z b).toFinset.filter (fun n => -b ≤ (Z.zero n).im ∧ (Z.zero n).im < -a)
  let W : Finset CriticalStripZeros :=
    (negPart b).filter (fun ρ : CriticalStripZeros => (ρ : ℂ).im < -a)
  let g : ℂ → ℂ := fun w => if -b ≤ w.im ∧ w.im < -a then 1 else 0
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    refine ite_eq_right fun h => hn ?_
    have habs : |(Z.zero n).im| ≤ b := by
      rw [abs_of_neg (lt_of_lt_of_le h.2 (by linarith))]; linarith
    exact Finset.mem_filter.mpr ⟨(finite_num_window Z b).mem_toFinset.mpr habs, h⟩
  have hD := (Z.hasSum_distinct hg).tsum_eq
  rw [tsum_eq_sum (s := W) (fun ρ hρ => by
    have hnot : ¬ (-b ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im < -a) := by
      rintro ⟨h1, h2⟩
      apply hρ
      have habs : |(ρ : ℂ).im| ≤ b := by
        rw [abs_of_neg (lt_of_lt_of_le h2 (by linarith))]; linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(finite_complex_window b).mem_toFinset.mpr habs, lt_of_lt_of_le h2 (by linarith)⟩, h2⟩
    simp [g, hnot])] at hD
  have hK : (∑ n ∈ K, g (Z.zero n)) = (K.card : ℂ) := by
    rw [show (K.card : ℂ) = ∑ _n ∈ K, (1 : ℂ) by simp]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_filter.mp hn).2
  have hW : (∑ ρ ∈ W, (mult ρ : ℂ) * g ρ) = ∑ ρ ∈ W, (mult ρ : ℂ) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h1 : (ρ : ℂ).im < -a := (Finset.mem_filter.mp hρ).2
    have h2 : -b ≤ (ρ : ℂ).im := by
      have hm := (finite_complex_window b).mem_toFinset.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
      linarith [(neg_le_abs ((ρ : ℂ).im)).trans hm]
    simp [g, h1, h2]
  have hcard : (K.card : ℝ) = ∑ ρ ∈ W, (mult ρ : ℝ) := by
    have hre := congrArg Complex.re (hK.symm.trans (hD.symm.trans hW))
    simpa [Complex.re_sum] using hre
  rw [hcard]
  have hbij : (∑ ρ ∈ W, (mult ρ : ℝ)) =
      ∑ ρ ∈ (posPart b).filter (fun ρ : CriticalStripZeros => a < (ρ : ℂ).im),
        (mult ρ : ℝ) := by
    refine Finset.sum_bij (fun ρ _ => conjugateRoot ρ) ?_
      (fun x _ y _ h => conjugateRoot_involutive.injective h) ?_ (fun ρ _ => (conjugateRoot_mult ρ).symm ▸ rfl)
    · intro ρ hρ
      obtain ⟨hneg, hlt⟩ := Finset.mem_filter.mp hρ
      refine Finset.mem_filter.mpr ⟨conjugateRoot_mem_neg.mp ?_, ?_⟩
      · rwa [conjugateRoot_involutive]
      · rw [conjugateRoot_im]; linarith
    · intro ρ hρ
      obtain ⟨hpos, hgt⟩ := Finset.mem_filter.mp hρ
      refine ⟨conjugateRoot ρ, Finset.mem_filter.mpr ⟨conjugateRoot_mem_neg.mpr hpos, ?_⟩,
        conjugateRoot_involutive ρ⟩
      rw [conjugateRoot_im]; linarith
  rw [hbij]
  have hsplit : posPart b =
      posPart a ∪ (posPart b).filter (fun ρ : CriticalStripZeros => a < (ρ : ℂ).im) := by
    ext ρ
    simp only [posPart, Finset.mem_union, Finset.mem_filter,
      Set.Finite.mem_toFinset, complexWindow, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hp⟩
      rw [abs_of_pos hp] at hb
      by_cases hle : (ρ : ℂ).im ≤ a
      · left; exact ⟨by rwa [abs_of_pos hp], hp⟩
      · right; exact ⟨⟨by rwa [abs_of_pos hp], hp⟩, lt_of_not_ge hle⟩
    · rintro (⟨ha', hp⟩ | ⟨⟨hb, hp⟩, _⟩)
      · exact ⟨ha'.trans hab, hp⟩
      · exact ⟨hb, hp⟩
  have hdisj : Disjoint (posPart a)
      ((posPart b).filter (fun ρ : CriticalStripZeros => a < (ρ : ℂ).im)) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hle : (ρ : ℂ).im ≤ a := (le_abs_self _).trans
      ((finite_complex_window a).mem_toFinset.mp (Finset.mem_filter.mp h1).1)
    linarith [(Finset.mem_filter.mp h2).2]
  have hsum := Finset.sum_union hdisj (f := fun ρ => (mult ρ : ℝ))
  rw [← hsplit, posPart_mass_eq b, posPart_mass_eq a] at hsum
  linarith

lemma num_zero_im_card (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    (((finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)).card : ℝ) ≤
      (ord 0 : ℝ) := by
  let K := (finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)
  let g : ℂ → ℂ := fun w => if w.im = 0 then 1 else 0
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    refine ite_eq_right fun h => hn ?_
    exact Finset.mem_filter.mpr ⟨(finite_num_window Z 0).mem_toFinset.mpr (by simp [h]), h⟩
  have hD := (Z.hasSum_distinct hg).tsum_eq
  rw [tsum_eq_sum (s := centerPart 0) (fun ρ hρ => by
    have hne : (ρ : ℂ).im ≠ 0 := by
      intro h0
      apply hρ
      exact Finset.mem_filter.mpr ⟨(finite_complex_window 0).mem_toFinset.mpr (by simp [h0]), h0⟩
    simp [g, hne])] at hD
  have hK : (∑ n ∈ K, g (Z.zero n)) = (K.card : ℂ) := by
    rw [show (K.card : ℂ) = ∑ _n ∈ K, (1 : ℂ) by simp]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_filter.mp hn).2
  have hW : (∑ ρ ∈ centerPart 0, (mult ρ : ℂ) * g ρ) =
      ∑ ρ ∈ centerPart 0, (mult ρ : ℂ) :=
    Finset.sum_congr rfl fun ρ hρ => by simp [g, (Finset.mem_filter.mp hρ).2]
  have hcard : (K.card : ℝ) = ∑ ρ ∈ centerPart 0, (mult ρ : ℝ) := by
    have hre := congrArg Complex.re (hK.symm.trans (hD.symm.trans hW))
    simpa [Complex.re_sum] using hre
  rw [hcard]
  have he : ∀ ρ ∈ centerPart 0, (ρ : ℂ) = critPt 0 := fun ρ hρ => by
    rw [← critPt_eta (root_re hRH ρ.property), (Finset.mem_filter.mp hρ).2]
  by_cases h : critPt 0 ∈ CriticalStripZeros
  · let ρ0 : CriticalStripZeros := ⟨critPt 0, h⟩
    have hh : centerPart 0 ⊆ {ρ0} := fun ρ hρ =>
      Finset.mem_singleton.mpr (Subtype.ext (he ρ hρ))
    simpa [ρ0, mult, ord] using
      Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.cast_nonneg _)
  · have hh : centerPart 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun ρ hρ => h (he ρ hρ ▸ ρ.property)
    rw [hh, Finset.sum_empty]
    positivity

def unitBlock (Z : ZetaZeroEnumeration) (m : ℤ) : Finset ℕ :=
  (finite_num_window Z (|(m : ℝ)| + 1)).toFinset.filter
    (fun n => (m : ℝ) ≤ (Z.zero n).im ∧ (Z.zero n).im < (m : ℝ) + 1)

lemma mem_unitBlock_iff (Z : ZetaZeroEnumeration) (m : ℤ) (n : ℕ) :
    n ∈ unitBlock Z m ↔ (m : ℝ) ≤ (Z.zero n).im ∧ (Z.zero n).im < (m : ℝ) + 1 := by
  unfold unitBlock
  rw [Finset.mem_filter, (finite_num_window Z _).mem_toFinset]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    change |(Z.zero n).im| ≤ |(m : ℝ)| + 1
    rw [abs_le]
    constructor
    · linarith [neg_le_abs (m : ℝ)]
    · linarith [le_abs_self (m : ℝ)]

lemma unitBlock_card_le (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℤ, ((unitBlock Z m).card : ℝ) ≤ C * Real.log (|(m : ℝ)| + 2) := by
  obtain ⟨Cs, hCs, hstep⟩ := zeroCountUpTo_unit_step
  let C : ℝ := 2 * Cs + 2 * (ord 0 : ℝ) + 1
  refine ⟨C, by positivity, fun m => ?_⟩
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm with k
    have hmk : |(((k : ℤ) : ℝ))| = (k : ℝ) := by
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    by_cases hk0 : k = 0
    · subst hk0
      have hsub : unitBlock Z 0 ⊆
          ((finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)) ∪
          ((finite_num_window Z 1).toFinset.filter (fun n => 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ 1)) := by
        intro n hn
        have h := (mem_unitBlock_iff Z 0 n).mp hn
        simp only [Int.cast_zero, zero_add] at h
        rw [Finset.mem_union]
        by_cases hz : (Z.zero n).im = 0
        · left
          exact Finset.mem_filter.mpr ⟨(finite_num_window Z 0).mem_toFinset.mpr (by simp [hz]), hz⟩
        · right
          have hpos : 0 < (Z.zero n).im := lt_of_le_of_ne h.1 (Ne.symm hz)
          exact Finset.mem_filter.mpr ⟨(finite_num_window Z 1).mem_toFinset.mpr
            (by change |(Z.zero n).im| ≤ 1; rw [abs_of_pos hpos]; exact h.2.le), ⟨hpos, h.2.le⟩⟩
      have hcard_nat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hc : ((unitBlock Z 0).card : ℝ) ≤
          (((finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)).card : ℝ) +
          (((finite_num_window Z 1).toFinset.filter
            (fun n => 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ 1)).card : ℝ) := by
        exact_mod_cast hcard_nat
      have h1 := num_zero_im_card Z hRH
      have h2 := num_Ioc_card Z (a := 0) (b := 1) le_rfl (by norm_num)
      have h3 := hstep 0
      simp only [Nat.cast_zero, zero_add] at h3
      rw [zeroCountUpTo_zero, sub_zero] at h2 h3
      have hlog0 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      simpa only [Nat.cast_zero, Int.cast_zero, abs_zero, zero_add] using
        (by dsimp only [C]; nlinarith : ((unitBlock Z 0).card : ℝ) ≤ C * Real.log 2)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsub : unitBlock Z (k : ℤ) ⊆
          ((finite_num_window Z (k : ℝ)).toFinset.filter
            (fun n => ((k - 1 : ℕ) : ℝ) < (Z.zero n).im ∧ (Z.zero n).im ≤ (k : ℝ))) ∪
          ((finite_num_window Z ((k : ℝ) + 1)).toFinset.filter
            (fun n => (k : ℝ) < (Z.zero n).im ∧ (Z.zero n).im ≤ (k : ℝ) + 1)) := by
        intro n hn
        have h := (mem_unitBlock_iff Z (k : ℤ) n).mp hn
        simp only [Int.cast_natCast] at h
        rw [Finset.mem_union]
        by_cases heq : (Z.zero n).im = (k : ℝ)
        · left
          have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - 1 < k by omega)
          exact Finset.mem_filter.mpr ⟨(finite_num_window Z (k : ℝ)).mem_toFinset.mpr
            (by change |(Z.zero n).im| ≤ (k : ℝ); rw [heq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]),
            ⟨heq ▸ hlt, heq.le⟩⟩
        · right
          have hgt : (k : ℝ) < (Z.zero n).im := lt_of_le_of_ne h.1 (Ne.symm heq)
          exact Finset.mem_filter.mpr ⟨(finite_num_window Z ((k : ℝ) + 1)).mem_toFinset.mpr
            (by change |(Z.zero n).im| ≤ (k : ℝ) + 1; rw [abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg (α := ℝ) k) hgt)]; exact h.2.le),
            ⟨hgt, h.2.le⟩⟩
      have hcard_nat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hc : ((unitBlock Z (k : ℤ)).card : ℝ) ≤
          (((finite_num_window Z (k : ℝ)).toFinset.filter
            (fun n => ((k - 1 : ℕ) : ℝ) < (Z.zero n).im ∧ (Z.zero n).im ≤ (k : ℝ))).card : ℝ) +
          (((finite_num_window Z ((k : ℝ) + 1)).toFinset.filter
            (fun n => (k : ℝ) < (Z.zero n).im ∧ (Z.zero n).im ≤ (k : ℝ) + 1)).card : ℝ) := by
        simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hcard_nat
      have h1 := num_Ioc_card Z (a := ((k - 1 : ℕ) : ℝ)) (b := (k : ℝ))
        (Nat.cast_nonneg _) (by exact_mod_cast (show k - 1 ≤ k by omega))
      have h2 := num_Ioc_card Z (a := (k : ℝ)) (b := (k : ℝ) + 1) (Nat.cast_nonneg _) (by linarith)
      have hs1 := hstep (k - 1)
      have hs2 := hstep k
      have hkm : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (show k - 1 + 1 = k by omega)
      rw [hkm] at hs1
      have hlog_le : Real.log (((k - 1 : ℕ) : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [hmk]
      dsimp only [C]
      nlinarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 2)]
  · push Not at hm
    have hpos : 0 ≤ -(m + 1) := by omega
    lift -(m + 1) to ℕ using hpos with k hk
    have hm_eq : m = -((k : ℤ) + 1) := by omega
    rw [hm_eq]
    have habs : |((-((k : ℤ) + 1) : ℤ) : ℝ)| = (k : ℝ) + 1 := by
      push_cast
      rw [abs_neg, abs_of_pos (by positivity)]
    have hsub : unitBlock Z (-((k : ℤ) + 1)) ⊆
        (finite_num_window Z ((k : ℝ) + 1)).toFinset.filter
          (fun n => -((k : ℝ) + 1) ≤ (Z.zero n).im ∧ (Z.zero n).im < -(k : ℝ)) := by
      intro n hn
      have h := (mem_unitBlock_iff Z (-((k : ℤ) + 1)) n).mp hn
      push_cast at h
      have h1 : -((k : ℝ) + 1) ≤ (Z.zero n).im := by linarith [h.1]
      have h2 : (Z.zero n).im < -(k : ℝ) := by linarith [h.2]
      refine Finset.mem_filter.mpr ⟨(finite_num_window Z ((k : ℝ) + 1)).mem_toFinset.mpr ?_, ⟨h1, h2⟩⟩
      change |(Z.zero n).im| ≤ (k : ℝ) + 1
      rw [abs_le]
      constructor <;> linarith
    have hcard_nat := Finset.card_le_card hsub
    have hc : ((unitBlock Z (-((k : ℤ) + 1))).card : ℝ) ≤
        (((finite_num_window Z ((k : ℝ) + 1)).toFinset.filter
          (fun n => -((k : ℝ) + 1) ≤ (Z.zero n).im ∧ (Z.zero n).im < -(k : ℝ))).card : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr hcard_nat
    have h1 := num_Ico_neg_card Z (a := (k : ℝ)) (b := (k : ℝ) + 1) (Nat.cast_nonneg k) (by linarith)
    have h2 := hstep k
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 1 + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [habs]
    dsimp only [C]
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1 + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    nlinarith

lemma sum_inv_sq_shift_le (u : ℝ) (hu : 0 ≤ u) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + u + (k : ℝ)) ^ 2 ≤ 2 / (1 + u) := by
  have hstep : ∀ k : ℕ, (1 : ℝ) / (1 + u + ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
      1 / (1 + u + (k : ℝ)) - 1 / (1 + u + ((k + 1 : ℕ) : ℝ)) := by
    intro k
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    let g : ℕ → ℝ := fun k => 1 / (1 + u + (k : ℝ))
    have htail : ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + u + ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
        1 / (1 + u) := by
      calc
        ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + u + ((k + 1 : ℕ) : ℝ)) ^ 2
          ≤ ∑ k ∈ Finset.range N, (g k - g (k + 1)) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = g 0 - g N := Finset.sum_range_sub' g N
        _ ≤ g 0 := sub_le_self _ (by dsimp [g]; positivity)
        _ = 1 / (1 + u) := by simp [g]
    have h0 : (1 : ℝ) / (1 + u) ^ 2 ≤ 1 / (1 + u) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith [show (2 : ℝ) / (1 + u) = 1 / (1 + u) + 1 / (1 + u) by ring]

def posNum (Z : ZetaZeroEnumeration) (T : ℝ) : Finset ℕ :=
  (finite_num_window Z T).toFinset.filter (fun n => 0 < (Z.zero n).im)

lemma mem_posNum_iff (Z : ZetaZeroEnumeration) (T : ℝ) (n : ℕ) :
    n ∈ posNum Z T ↔ 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T := by
  unfold posNum
  rw [Finset.mem_filter, (finite_num_window Z T).mem_toFinset]
  change (|(Z.zero n).im| ≤ T ∧ 0 < (Z.zero n).im) ↔ _
  constructor
  · rintro ⟨h, hp⟩; exact ⟨hp, (le_abs_self _).trans h⟩
  · rintro ⟨hp, h⟩; exact ⟨by rwa [abs_of_pos hp], hp⟩

lemma posNum_sum_eq_full (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) {T : ℝ}
    {Γ : Finset ℝ} (hΓ : ∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 T ∧ 0 < ord y)
    {E : Type*} [AddCommMonoid E] (f : ℝ → E) :
    (∑ n ∈ posNum Z T, f (Z.zero n).im) = ∑ y ∈ Γ, ord y • f y := by
  have hmaps : ∀ n ∈ posNum Z T, (Z.zero n).im ∈ Γ := by
    intro n hn
    rw [hΓ]
    refine ⟨(mem_posNum_iff Z T n).mp hn, (ord_pos_iff _).mpr ?_⟩
    rw [critPt_eta (root_re hRH (Z.mem_strip n))]
    exact Z.mem_strip n
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => f (Z.zero n).im)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hconst : ∑ n ∈ (posNum Z T).filter (fun n => (Z.zero n).im = y), f (Z.zero n).im =
      ((posNum Z T).filter (fun n => (Z.zero n).im = y)).card • f y := by
    rw [Finset.sum_congr rfl (fun n hn => congrArg f (Finset.mem_filter.mp hn).2),
        Finset.sum_const]
  rw [hconst]
  congr 1
  have hp := (hΓ y).mp hy
  let V : Set ℕ := {n | Z.zero n = critPt y}
  have hV : V.Finite := (Z.finite_norm_le ‖critPt y‖).subset fun n hn => by
    change Z.zero n = critPt y at hn
    rw [Set.mem_ofPred_eq, hn]
  have hf : (posNum Z T).filter (fun n => (Z.zero n).im = y) = hV.toFinset := by
    ext n
    rw [Finset.mem_filter, hV.mem_toFinset]
    change (n ∈ posNum Z T ∧ (Z.zero n).im = y) ↔ Z.zero n = critPt y
    constructor
    · rintro ⟨_, he⟩
      rw [← critPt_eta (root_re hRH (Z.mem_strip n)), he]
    · intro h
      rw [h, critPt_im]
      exact ⟨(mem_posNum_iff Z T n).mpr (by simpa only [h, critPt_im] using Set.mem_Ioc.mp hp.1), rfl⟩
  rw [hf, ← Set.ncard_eq_toFinset_card V hV]
  exact Z.count_fiber _ ((ord_pos_iff y).mp hp.2)

end
end Conjectures.TriangleLogSaving.Pv06.ExplicitKernel
