import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
A continuous first-order remainder for the trigonometric logarithmic integral.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
def hav (x : ℝ) := (1-cos x)/x
def crumb (x : ℝ) := (1-sinc (x/2))/x

lemma cos_half (x : ℝ) : 1 - cos x = 2*sin (x/2)^2 := by
  have h := Real.cos_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at h
  linarith [Real.sin_sq_add_cos_sq (x/2)]

lemma small_cos (x : ℝ) : |1-cos x| ≤ |x|^2 / 2 := by
  rw [cos_half,abs_of_nonneg (by positivity),sq_abs]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x:=x/2)) 2
  rw [sq_abs,sq_abs] at hh
  linarith

lemma small_quot {f : ℝ → ℝ} (h : ∀ᶠ x in 𝓝 (0:ℝ), |f x| ≤ |x|^2) :
    ContinuousAt (fun x => f x/x) 0 := by
  rw [ContinuousAt,div_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_
    (show Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) by simpa using (continuous_abs.tendsto (0:ℝ)))
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,abs_div]
  rcases (abs_nonneg x).eq_or_lt with he | he
  · simp [← he]
  exact (div_le_iff₀ he).mpr (by simpa [sq] using hx)

lemma hav_cont : Continuous hav := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact small_quot (f:=fun x => 1-cos x)
      (Eventually.of_forall fun x => (small_cos x).trans (by linarith [sq_nonneg |x|]))
  exact (continuousAt_const.sub continuous_cos.continuousAt).div continuousAt_id hx

lemma crumb_cont : Continuous crumb := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    apply small_quot
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |(0:ℝ)| < π by simpa using Real.pi_pos))] with y hy
    have h : |y/2| < π/2 := by rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (sinc_le_one _))]
    have ha := (le_abs_self _).trans (small_cos (y/2))
    rw [sq_abs] at ha ⊢
    linarith [cos_le_sinc h,sq_nonneg y]
  exact (continuousAt_const.sub (continuous_sinc.continuousAt.comp
    (continuousAt_id.div_const 2))).div continuousAt_id hx

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Integrating the continuous difference between a pole and the half-angle cotangent.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
def rest (x : ℝ) := (hav (x/2)/2 - crumb x) / sinc (x/2)
def potential (x : ℝ) := -log (sinc (x/2))

lemma sinc_half (h : x ∈ Icc 0 π) : 0 < sinc (x/2) :=
  sinc_pos (by rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ x/2)]; linarith [h.2,pi_pos])

lemma rest_cont : ContinuousOn rest (Icc 0 π) :=
  ((hav_cont.comp (continuous_id.div_const _)).div_const _ |>.sub crumb_cont).continuousOn.div
    (continuous_sinc.comp (continuous_id.div_const _)).continuousOn (fun _ h => (sinc_half h).ne')

lemma pot_cont : ContinuousOn potential (Icc 0 π) :=
  ((continuous_sinc.comp (continuous_id.div_const _)).continuousOn.log
    (fun _ h => (sinc_half h).ne')).neg

lemma rest_eq (h : x ∈ Ioc 0 π) : rest x = 1/x - cos (x/2) / (2*sin (x/2)) := by
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [h.1] : 0 < x/2) (by linarith [h.2,pi_pos])
  have hx := h.1
  rw [rest,hav,crumb,sinc_of_ne_zero (by linarith : x/2 ≠ 0)]
  field_simp
  ring

lemma pot_deriv (h : x ∈ Ioo 0 π) : HasDerivAt potential (rest x) x := by
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [h.1] : 0 < x/2) (by linarith [h.2,pi_pos])
  have hx := h.1
  have ht := (hasDerivAt_id' x).div_const 2
  have hg := ((ht.sin.div ht (by linarith : x/2 ≠ 0)).log (div_pos hs (by linarith)).ne').neg
  rw [rest_eq (Ioo_subset_Ioc_self h)]
  convert hg.congr_of_eventuallyEq (f₁:=potential) ?_ using 1
  · dsimp only [Pi.div_apply]; field_simp; ring
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [potential,sinc_of_ne_zero (by linarith : y/2 ≠ 0)]
  rfl

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Integrals of odd and even modes, including the constant mode.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
def tone (n : ℕ) (x : ℝ) := sin (n*x)

lemma tone_int (n : ℕ) : IntervalIntegrable (tone n) volume 0 π :=
  (show Continuous (tone n) by unfold tone; fun_prop).intervalIntegrable ..

lemma tone_total (n : ℕ) :
    (∫ x in (0:ℝ)..π, tone n x) = (1-(-1)^n)/n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [tone,h]
  have hn : (n:ℝ) ≠ 0 := by positivity
  unfold tone
  rw [intervalIntegral.integral_comp_mul_left sin hn,integral_sin,mul_zero,cos_zero,
    Real.cos_nat_mul_pi,smul_eq_mul,div_eq_inv_mul]

lemma tone_even (n : ℕ) : (∫ x in (0:ℝ)..π, tone (2*n) x) = 0 := by
  simp [tone_total,pow_mul]

lemma tone_odd (n : ℕ) : (∫ x in (0:ℝ)..π, tone (2*n+1) x) = 2/(2*n+1) := by
  rw [tone_total,pow_succ,pow_mul]
  norm_num

lemma tone_change (n : ℕ) (x : ℝ) :
    tone (2*n+1) x * (1+cos x) =
      tone (2*n+1) x + (tone (2*(n+1)) x + tone (2*n) x)/2 := by
  unfold tone
  push_cast
  rw [show 2*((n:ℝ)+1)*x = (2*n+1)*x+x by ring,
      show 2*(n:ℝ)*x = (2*n+1)*x-x by ring,sin_add,sin_sub]
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Two successive Fourier frequencies produce one odd harmonic increment.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
def wave (n : ℕ) (x : ℝ) := (1-cos (2*n*x)) * (1/x-rest x)

lemma wave_step (h : x ∈ Ioc 0 π) (n : ℕ) :
    wave (n+1) x = wave n x + (tone (2*n+1) x +
      (tone (2*(n+1)) x + tone (2*n) x)/2) := by
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [h.1] : 0 < x/2) (by linarith [h.2,pi_pos])
  rw [← tone_change,← sub_eq_iff_eq_add',wave,wave,← sub_mul,
    sub_sub_sub_cancel_left,Real.cos_sub_cos,rest_eq h,sub_sub_cancel]
  push_cast
  rw [show (2*(n:ℝ)*x+2*(n+1)*x)/2=(2*n+1)*x by ring,
    show (2*(n:ℝ)*x-2*(n+1)*x)/2= -x by ring,sin_neg]
  have ha : sin x = 2*sin (x/2)*cos (x/2) := by
    rw [← sin_two_mul,two_mul,add_halves]
  have hb : cos x = 2*cos (x/2)^2 - 1 := by
    rw [← cos_two_mul,two_mul,add_halves]
  unfold tone
  push_cast
  rw [ha,hb]
  field_simp
  ring

lemma wave_decompose (n : ℕ) (x : ℝ) :
    wave n x = (2*n)*hav (2*n*x) - rest x + rest x * cos (2*n*x) := by
  by_cases hn : (n:ℝ) = 0
  · simp [wave,hn]
  by_cases hx : x = 0
  · simp [wave,hav,hx]
  unfold wave hav
  field_simp
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
The oscillatory part of the continuous cotangent correction vanishes.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open scoped FourierTransform
def twist (w x : ℝ) : ℂ := Real.fourierChar (-(x*w)) • (rest x:ℂ)

lemma twist_limit :
    Tendsto (fun w => ∫ x in Ioc 0 π, twist w x) atTop (𝓝 0) := by
  have hh := (Real.tendsto_integral_exp_smul_cocompact
    ((Ioc 0 π).indicator (fun x => (rest x:ℂ)))).mono_left atTop_le_cocompact
  refine hh.congr fun w => ?_
  rw [← integral_indicator measurableSet_Ioc]
  congr 1
  ext x
  by_cases hx : x ∈ Ioc 0 π <;> simp [hx,twist]

lemma twist_cos (n : ℕ) (x : ℝ) :
    Complex.reCLM (twist (n/π) x) = rest x * cos (2*n*x) := by
  unfold twist
  rw [Circle.smul_def,Real.fourierChar_apply,
    show 2*π*(-(x*((n:ℝ)/π))) = -(2*n*x) by field_simp]
  change (Complex.exp (↑(-(2*n*x:ℝ))*Complex.I) * ↑(rest x)).re = _
  rw [Complex.mul_re,Complex.exp_ofReal_mul_I_re,cos_neg,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma twist_int (w : ℝ) : IntegrableOn (twist w) (Ioc 0 π) := by
  apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  unfold twist
  simp only [Circle.smul_def,Real.fourierChar_apply]
  exact (by fun_prop : Continuous (fun x : ℝ =>
    Complex.exp (↑(2*π*(-(x*w))) * Complex.I))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn rest_cont)

lemma rest_vanish :
    Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..π, rest x * cos (2*n*x)) atTop (𝓝 0) := by
  have h := twist_limit.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const pi_pos)
  have hr := (Complex.reCLM.continuous.tendsto 0).comp h
  rw [map_zero] at hr
  refine hr.congr fun n => ?_
  simp only [Function.comp_apply,← Complex.reCLM.integral_comp_comm (twist_int _),
    twist_cos,intervalIntegral.integral_of_le pi_pos.le]

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Exact harmonic formula for the integrated cotangent polynomial.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
lemma rest_int : IntervalIntegrable rest volume 0 π := by
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le pi_pos.le]; exact rest_cont

lemma wave_int (n : ℕ) : IntervalIntegrable (wave n) volume 0 π := by
  rw [show wave n = fun x => _ from funext (wave_decompose n)]
  apply IntervalIntegrable.add
  · exact (show Continuous (fun x : ℝ => 2*n*hav (2*n*x)) by have := hav_cont; exact continuous_const.mul (hav_cont.comp (by fun_prop))).intervalIntegrable .. |>.sub rest_int
  exact rest_int.mul_continuousOn (by fun_prop)

lemma wave_succ (n : ℕ) : (∫ x in (0:ℝ)..π, wave (n+1) x) =
    (∫ x in (0:ℝ)..π, wave n x) + 2/(2*n+1) := by
  have hj := (tone_int (2*(n+1))).add (tone_int (2*n))
  have he : ∀ x ∈ [[(0:ℝ),π]], wave (n+1) x = wave n x +
      (tone (2*n+1) x + (tone (2*(n+1)) x + tone (2*n) x)/2) := by
    intro x hx
    rw [uIcc_of_le pi_pos.le] at hx
    rcases hx.1.eq_or_lt with e|e
    · subst x; simp [tone,wave]
    exact wave_step ⟨e,hx.2⟩ n
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_add (wave_int n) ((tone_int _).add (hj.div_const 2)),
    intervalIntegral.integral_add (tone_int _) (hj.div_const 2),intervalIntegral.integral_div,
    intervalIntegral.integral_add (tone_int _) (tone_int _),tone_even,tone_even,tone_odd]
  ring

lemma wave_total (n : ℕ) :
    (∫ x in (0:ℝ)..π, wave n x) = 2*(harmonic (2*n):ℝ) - harmonic n := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    rw [wave_succ,ih,show 2*(n+1) = 2*n+1+1 by omega,harmonic_succ,harmonic_succ (2*n),
      harmonic_succ n]
    push_cast
    rw [show 2*(n:ℝ)+1+1 = 2*(n+1) by ring,mul_inv]
    ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Exact comparison of the cosine logarithmic integral with harmonic numbers.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
def cin (x : ℝ) := ∫ y in (0:ℝ)..x, hav y

lemma rest_total : (∫ x in (0:ℝ)..π, rest x) = log (π/2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le pot_cont
    (fun _ h => pot_deriv h) rest_int]
  simp [potential,sinc_of_ne_zero (by positivity : π/2 ≠ 0)]

  rw [← log_inv,inv_div]
lemma hav_rescale (a b : ℝ) :
    (∫ x in (0:ℝ)..b, a * hav (a*x)) = cin (a*b) := by
  by_cases ha : a = 0
  · simp [ha,cin]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left hav ha,
    smul_eq_mul,mul_zero,← mul_assoc,mul_inv_cancel₀ ha,one_mul,cin]

lemma cin_eq (n : ℕ) :
    cin (2*n*π) = 2*(harmonic (2*n):ℝ) - harmonic n + log (π/2) -
      (∫ x in (0:ℝ)..π, rest x * cos (2*n*x)) := by
  have hi : IntervalIntegrable (fun x => 2*n*hav (2*n*x)) volume 0 π :=
    (continuous_const.mul (hav_cont.comp (by fun_prop))).intervalIntegrable ..
  have hh := wave_total n
  simp_rw [wave_decompose] at hh
  rw [intervalIntegral.integral_add (hi.sub rest_int) (rest_int.mul_continuousOn (by fun_prop)),
    intervalIntegral.integral_sub hi rest_int,rest_total,hav_rescale] at hh
  linarith

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Euler's constant in the integer-period limit of the cosine integral.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
lemma mult_top (hk : 0 < k) : Tendsto (fun n : ℕ => k*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id

lemma cin_limit :
    Tendsto (fun n : ℕ => cin (2*n*π) - log n)
      atTop (𝓝 (eulerMascheroniConstant + log (2*π))) := by
  have hm := tendsto_harmonic_sub_log
  have h := (((hm.comp (mult_top (k:=2) (by decide))).const_mul 2).sub hm).sub rest_vanish
  have he := h.add_const (2*log 2 + log (π/2))
  rw [show 2*eulerMascheroniConstant-eulerMascheroniConstant-0+
    (2*log 2+log (π/2)) = eulerMascheroniConstant + log (2*π) by
    rw [log_div pi_pos.ne' (by norm_num),log_mul (by norm_num) pi_pos.ne']; ring] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,cin_eq,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
  ring

lemma period_limit (hk : 0 < k) :
    Tendsto (fun n : ℕ => cin (2*π*k*n) - log n)
      atTop (𝓝 (eulerMascheroniConstant + log (2*π*k))) := by
  have he := (cin_limit.comp (mult_top hk)).add_const (log k)
  rw [add_assoc,← log_mul (by positivity) (by positivity)] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_mul,
    log_mul (by positivity : (k:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
  ring_nf

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Fourier integral of the endpoint logarithm by a continuous primitive.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
lemma cin_deriv (x : ℝ) : HasDerivAt cin (hav x) x :=
  intervalIntegral.integral_hasDerivAt_right (hav_cont.intervalIntegrable ..)
    hav_cont.stronglyMeasurable.stronglyMeasurableAtFilter hav_cont.continuousAt

lemma cin_cont : Continuous cin := continuous_iff_continuousAt.mpr fun x => (cin_deriv x).continuousAt

def sl (c x : ℝ) := (log x * (1 - cos (c*x)) - cin (c*x))/c

lemma sl_cont (hc : 0 < c) : Continuous (sl c) := by
  have he : sl c = fun x => (x*log x * (c*hav (c*x)) - cin (c*x))/c := by
    funext x
    rcases eq_or_ne x 0 with h|h
    · simp [sl,h]
    unfold sl hav
    field_simp
  rw [he]
  have h := hav_cont
  have h' := cin_cont
  exact ((continuous_mul_log.mul (continuous_const.mul (h.comp (by fun_prop)))).sub
    (h'.comp (by fun_prop))).div_const _

lemma sl_deriv (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (sl c) (log x * sin (c*x)) x := by
  have hm := (hasDerivAt_id' x).const_mul c
  have h := ((((hasDerivAt_log hx.ne').mul (hm.cos.const_sub 1)).sub
    ((cin_deriv (c*x)).comp x hm)).div_const c)
  convert h using 1
  · rfl
  simp only [hav]
  field_simp
  ring

lemma log_sine_total (hc : 0 < c) (hb : 0 ≤ b) (he : cos (c*b) = 1) :
    (∫ t in (0:ℝ)..b, log t * sin (c*t)) = -cin (c*b)/c := by
  have hi : IntervalIntegrable (fun x => log x * sin (c*x)) volume 0 b :=
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb (sl_cont hc).continuousOn
    (fun y hy => sl_deriv hc hy.1) hi]
  simp [sl,he,cin]

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Integer-period sine modes and the sum of translated logarithms.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral
def freq (k : ℕ) := 2*π*k
def mode (k : ℕ) (x : ℝ) := sin (freq k*x)
lemma freq_pos (hk : 0 < k) : 0 < freq k := by unfold freq; positivity
lemma mode_cont (k : ℕ) : Continuous (mode k) := by unfold mode; fun_prop

lemma mode_shift (k m : ℕ) (x : ℝ) : mode k (x+m) = mode k x := by
  rw [mode,mode,mul_add,show freq k*m = ((k*m:ℕ):ℝ)*(2*π) by unfold freq; push_cast; ring,
    sin_add_nat_mul_two_pi]

lemma freq_cos (k m : ℕ) : cos (freq k*m) = 1 := by
  rw [show freq k*m = ((k*m:ℕ):ℝ)*(2*π) by unfold freq; push_cast; ring,cos_nat_mul_two_pi]

lemma log_int (m : ℕ) : IntervalIntegrable (fun x => log (x+m)) volume 0 1 :=
  by simpa using (intervalIntegrable_log' (a:=(m:ℝ)) (b:=1+m)).comp_add_right (m:ℝ)

lemma log_mode (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => log x * mode k x) volume a b :=
  intervalIntegrable_log'.mul_continuousOn (mode_cont k).continuousOn

lemma log_shift (hk : 0 < k) (n : ℕ) :
    ∑ m ∈ Finset.range n, (∫ x in (0:ℝ)..1, log (x+m) * mode k x) =
      -cin (freq k*n)/freq k := by
  have he (m : ℕ) : (∫ x in (0:ℝ)..1, log (x+m) * mode k x) =
      ∫ x in (m:ℝ)..↑(m+1:ℕ), log x * mode k x := by
    conv => lhs; arg 1; ext x; rw [← mode_shift k m x]
    rw [integral_comp_add_right (fun x => log x * mode k x) m,zero_add,add_comm 1,Nat.cast_add_one]
  simp only [he]
  rw [sum_integral_adjacent_intervals (a:=fun m : ℕ => (m:ℝ))
    (fun _ _ => log_mode k _ _),Nat.cast_zero]
  exact log_sine_total (freq_pos hk) (Nat.cast_nonneg _) (freq_cos k n)

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
The sine coefficient of any affine function on the unit interval.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
lemma freq_zero (k : ℕ) : sin (freq k) = 0 := by
  have h := Real.sin_nat_mul_pi (2*k)
  push_cast at h
  rwa [show freq k = 2*k*π by unfold freq; ring]

lemma freq_one (k : ℕ) : cos (freq k) = 1 := by simpa using freq_cos k 1

lemma affine_sine (hk : 0 < k) (a b : ℝ) :
    (∫ x in (0:ℝ)..1, (x*a+b) * mode k x) = -a/freq k := by
  have hc := freq_pos hk
  let c := freq k
  let F (x : ℝ) := (a*sin (c*x) - (x*a+b)*c*cos (c*x))/c^2
  have hd (x : ℝ) : HasDerivAt F ((x*a+b)*mode k x) x := by
    have hx := (hasDerivAt_id' x).const_mul c
    have h := (((hx.sin.const_mul a).sub
      (((((hasDerivAt_id' x).mul_const a).add_const b).mul_const c).mul hx.cos)).div_const (c^2))
    have hn : c ≠ 0 := hc.ne'
    convert h using 1
    unfold mode
    change _ * sin (c*x) = _
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => (x*a+b)*mode k x) from
      ((continuous_id.mul continuous_const).add continuous_const).mul
        (mode_cont k)).intervalIntegrable ..)]
  simp [F,c,freq_zero,freq_one]
  field_simp
  ring

lemma mode_zero (hk : 0 < k) : (∫ x in (0:ℝ)..1, mode k x) = 0 := by
  simpa using affine_sine hk 0 1

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
An integrable real logarithm of Gamma and a uniform Euler remainder.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def lg (x : ℝ) := log (Gamma x)
lemma lg_one : lg 1 = 0 := by simp [lg]

lemma lg_step (hx : 0 < x) : lg (x+1) = lg x + log x := by
  rw [lg,lg,Gamma_add_one hx.ne',log_mul hx.ne' (Gamma_pos_of_pos hx).ne',add_comm]

lemma lg_cont : ContinuousOn lg (Ioi 0) :=
  convexOn_log_Gamma.continuousOn isOpen_Ioi

lemma lg_int : IntervalIntegrable lg volume 0 1 := by
  have h : ContinuousOn (fun x : ℝ => lg (x+1)) [[(0:ℝ),1]] := by
    refine lg_cont.comp (continuous_id'.add continuous_const).continuousOn ?_
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    exact show 0 < x+1 by linarith [hx.1]
  refine (h.intervalIntegrable.sub intervalIntegrable_log').congr ?_
  rw [Set.uIoc_of_le zero_le_one]
  intro x hx
  simp only [lg_step hx.1,add_sub_cancel_right]

lemma lg_uniform (hx : x ∈ Set.Ioc 0 1) (hn : n ≠ 0) :
    |lg x - logGammaSeq x n| ≤ log (n+1) - log n := by
  have hd := ge_logGammaSeq convexOn_log_Gamma (@lg_step) hx.1 hn
  have hu := le_logGammaSeq convexOn_log_Gamma (@lg_step) hx.1 hx.2 n
  change lg 1 + _ ≤ lg x at hd
  change lg x ≤ lg 1 + _ - _ + _ at hu
  rw [lg_one,zero_add] at hd hu
  rw [abs_of_nonneg (sub_nonneg.mpr hd)]
  have he := log_le_log (by positivity : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ n+1)
  nlinarith [hx.2]

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Computing the finite Euler approximation against a sine mode.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def finiteWave (k n : ℕ) (x : ℝ) := logGammaSeq x n * mode k x

lemma translated_sum (k n : ℕ) : IntervalIntegrable
    (fun x => ∑ m ∈ Finset.range n, log (x+m) * mode k x) volume 0 1 := by
  rw [show (fun x:ℝ => ∑ m ∈ Finset.range n, log (x+m) * mode k x) = ∑ m ∈ Finset.range n, fun x:ℝ => log (x+m)*mode k x by funext x; rw [Finset.sum_apply] ]
  exact IntervalIntegrable.sum (Finset.range n) (f:=fun (m:ℕ) (x:ℝ) => log (x+m) * mode k x)
      (fun m _ => (log_int m).mul_continuousOn (mode_cont k).continuousOn)

lemma affine_int (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => (x*a+b)*mode k x) volume 0 1 :=
  (((continuous_id.mul continuous_const).add continuous_const).mul
    (mode_cont k)).intervalIntegrable ..

lemma finiteWave_int (k n : ℕ) : IntervalIntegrable (finiteWave k n) volume 0 1 := by
  unfold finiteWave
  simp only [logGammaSeq,sub_mul,sum_mul]
  exact (affine_int k _ _).sub (translated_sum k _)

lemma finiteWave_eq (hk : 0 < k) (n : ℕ) :
    (∫ x in (0:ℝ)..1, finiteWave k n x) =
      (cin (freq k*(n+1)) - log n)/freq k := by
  simp only [finiteWave,logGammaSeq,sub_mul,sum_mul]
  rw [integral_sub (affine_int k _ _) (translated_sum k _),affine_sine hk,
    integral_finsetSum (fun m _ => (log_int m).mul_continuousOn (mode_cont k).continuousOn),
    log_shift hk,Nat.cast_add_one]
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Euler approximation and the sine coefficients of log Gamma.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
lemma approxWave (k : ℕ) :
    Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..1, finiteWave k n x) atTop
      (𝓝 (∫ x in (0:ℝ)..1, lg x * mode k x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_log_nat_add_one_sub_log
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_sub_rev, ← integral_sub
    (lg_int.mul_continuousOn (mode_cont k).continuousOn) (finiteWave_int k n)]
  suffices h : ∀ x ∈ Ι (0:ℝ) 1, ‖lg x * mode k x - finiteWave k n x‖ ≤
      log (n+1) - log n by simpa using norm_integral_le_of_norm_le_const h
  rw [Set.uIoc_of_le zero_le_one]
  intro x hx
  rw [finiteWave,← sub_mul,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
    (lg_uniform hx hn.ne')

lemma gamma_sine (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, lg x * mode k x) =
      (eulerMascheroniConstant + log (freq k))/freq k := by
  apply tendsto_nhds_unique (approxWave k)
  have he := (((period_limit hk).comp (tendsto_add_atTop_nat 1)).add
    tendsto_log_nat_add_one_sub_log).div_const (freq k)
  rw [add_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [finiteWave_eq hk,Function.comp_apply,Nat.cast_add_one,freq]
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Odd part after removal of the linear term.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def offset : ℝ := eulerMascheroniConstant + log (2*π)
def oddPart (x : ℝ) := (lg x - lg (1-x))/2 - offset*(1/2-x)
def first (x : ℝ) := ∫ y in (0:ℝ)..x, oddPart y

lemma reflected_int : IntervalIntegrable (fun x => lg (1-x)) volume 0 1 := by
  simpa using (lg_int.symm.comp_sub_left 1)

lemma odd_int : IntervalIntegrable oddPart volume 0 1 :=
  ((lg_int.sub reflected_int).div_const _).sub
    ((continuous_const.mul (continuous_const.sub continuous_id')).intervalIntegrable ..)

lemma odd_cont (hx : x ∈ Set.Ioo (0:ℝ) 1) : ContinuousAt oddPart x := by
  have h (z : ℝ) (hz : 0 < z) := lg_cont.continuousAt (isOpen_Ioi.mem_nhds hz)
  exact (((h x hx.1).sub ((h _ (sub_pos.mpr hx.2)).comp
    (continuousAt_const.sub (continuousAt_id' x)))).div_const _).sub
    (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id' x)))

lemma first_cont : ContinuousOn first [[(0:ℝ),1]] :=
  continuousOn_primitive_interval' odd_int (Set.left_mem_uIcc ..)

lemma first_zero : first 0 = 0 := integral_same

lemma first_deriv (hx : x ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt first (oddPart x) x := by
  have hc := odd_cont hx
  refine integral_hasDerivAt_right (odd_int.mono_set ?_) ?_ hc
  · rw [Set.uIcc_of_le hx.1.le,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hx.2.le
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (fun z hz => (odd_cont hz).continuousWithinAt) x hx

lemma first_symm (hx : x ∈ Set.Icc (0:ℝ) 1) : first (1-x) = first x := by
  have h (x : ℝ) : oddPart (1-x) = - oddPart x := by
    unfold oddPart
    rw [sub_sub_cancel]
    ring
  have e := integral_comp_sub_left (a:=0) (b:=x) oddPart 1
  simp only [h,intervalIntegral.integral_neg,sub_zero] at e
  have t := integral_comp_sub_left (a:=0) (b:=1) oddPart 1
  simp only [h,intervalIntegral.integral_neg,sub_zero,sub_self] at t
  have f := integral_add_adjacent_intervals (μ:=volume) (f:=oddPart) (a:=0) (b:=1-x) (c:=1)
  have hl := sub_nonneg.mpr hx.2
  have hr : 1-x ≤ 1 := sub_le_self _ hx.1
  have p := f (odd_int.mono_set (by
    rw [Set.uIcc_of_le hl,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hr)) (odd_int.mono_set (by
    rw [Set.uIcc_of_le hr,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left hl))
  unfold first
  linarith

lemma first_one : first 1 = 0 := by
  simpa [first_zero] using first_symm (x:=0) ⟨le_rfl,zero_le_one⟩

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of the linear contribution.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
lemma mode_reflect (k : ℕ) (x : ℝ) : mode k (1-x) = -mode k x := by
  simp [mode,mul_sub,sin_sub,freq_zero,freq_one]

lemma lg_reflect (k : ℕ) :
    (∫ x in (0:ℝ)..1, lg (1-x)*mode k x) = -∫ x in (0:ℝ)..1, lg x*mode k x := by
  have h := integral_comp_sub_left (a:=0) (b:=1) (fun x => lg x * mode k x) 1
  simp only [mode_reflect,mul_neg,intervalIntegral.integral_neg,sub_zero,sub_self] at h
  exact neg_eq_iff_eq_neg.mp h

lemma odd_sine (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, oddPart x * mode k x) = log k / freq k := by
  have e (x : ℝ) : oddPart x * mode k x =
      (lg x * mode k x - lg (1-x) * mode k x)/2 -
        offset*((x*(-1)+1/2)*mode k x) := by unfold oddPart; ring
  have h := lg_int.mul_continuousOn (mode_cont k).continuousOn
  have i := reflected_int.mul_continuousOn (mode_cont k).continuousOn
  simp only [e]
  rw [intervalIntegral.integral_sub ((h.sub i).div_const _) ((affine_int k _ _).const_mul _),
    intervalIntegral.integral_div,intervalIntegral.integral_sub h i,lg_reflect,gamma_sine hk,
    intervalIntegral.integral_const_mul,affine_sine hk,offset]
  rw [show log (freq k) = log (2*π) + log k by
    exact log_mul (by positivity) (by positivity)]
  ring

lemma first_sine (k : ℕ) : (∫ x in (0:ℝ)..1, first x * mode k x) = 0 := by
  have h := integral_comp_sub_left (a:=0) (b:=1) (fun x => first x * mode k x) 1
  rw [sub_self,sub_zero] at h
  have e : (∫ x in (0:ℝ)..1, first (1-x) * mode k (1-x)) =
      ∫ x in (0:ℝ)..1, -(first x * mode k x) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    simp only [first_symm hx,mode_reflect,mul_neg]
  rw [e,intervalIntegral.integral_neg] at h
  linarith

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Cosine coefficients by integration of the odd kernel.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def cosine (k : ℕ) (x : ℝ) := cos (freq k*x)

lemma cosine_cont (k : ℕ) : Continuous (cosine k) := by unfold cosine; fun_prop

lemma first_cos (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, first x * cosine k x) = -(log k) / (freq k)^2 := by
  have hf := freq_pos hk
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=first) (u':=oddPart) (v:=mode k) (v':=fun x => cosine k x * freq k)
    first_cont (mode_cont k).continuousOn
    (by rw [min_eq_left zero_le_one,max_eq_right zero_le_one]; exact fun _ => first_deriv)
    (fun x _ => by have he := ((hasDerivAt_id' x).const_mul (freq k)).sin; rw [mul_one] at he; exact he)
    odd_int (((cosine_cont k).mul continuous_const).intervalIntegrable ..)
  simp only [first_one,first_zero,zero_mul,zero_sub,neg_zero,odd_sine hk,
    ← mul_assoc,intervalIntegral.integral_mul_const] at h
  rw [← mul_div_cancel_right₀ (∫ x in (0:ℝ)..1, first x * cosine k x) hf.ne',h]
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Absolute convergence of the logarithm over squares.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
lemma logSeries : Summable (fun n : ℕ => log n/(n:ℝ)^2) := by
  have h := (summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h
  · by_cases hn : n=0
    · simp [hn]
    · exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
        (sq_nonneg _)
  · by_cases hn : n=0
    · simp [hn]
    have hn' : (n:ℝ) ≠ 0 := by positivity
    calc
      _ ≤ ((n:ℝ)^(1/2:ℝ)/(1/2))/(n:ℝ)^2 := div_le_div_of_nonneg_right
        (log_le_rpow_div (by positivity) (by norm_num)) (sq_nonneg _)
      _ = 2 * ((n:ℝ)^(1/2:ℝ)/(n:ℝ)^2) := by ring
      _ = _ := by
        rw [← Real.rpow_sub_natCast hn',show (1:ℝ)/2 - ((2:ℕ):ℝ) = -(3/2) by norm_num,
          Real.rpow_neg (by positivity),one_div]

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
The continuous function on the circle and its Fourier coefficients.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def circle : C(AddCircle (1:ℝ),ℂ) :=
  ⟨AddCircle.liftIco 1 0 (fun x => (first x : ℂ)),
    AddCircle.liftIco_continuous (by simp [first_one, first_zero])
      (by rw [zero_add,← Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]; exact Complex.continuous_ofReal.comp_continuousOn first_cont)⟩

lemma circle_eq (hx : x ∈ Set.Ico (0:ℝ) 1) : circle x = first x := by
  exact AddCircle.liftIco_coe_apply (f:=fun y => (first y:ℂ)) (p:=(1:ℝ)) (a:=0)
    (by simpa using hx)

lemma circle_coeff (n : ℤ) :
    fourierCoeff circle n =
      ∫ x in (0:ℝ)..1, fourier (-n) (x : AddCircle (1:ℝ)) * first x := by
  rw [fourierCoeff_eq_intervalIntegral circle n 0]
  simp only [zero_add,div_one,one_smul,smul_eq_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 1 from by simp [ae_iff] ] with x hx h
  rw [Set.uIoc_of_le zero_le_one] at h
  simp only [circle_eq (x:=x) ⟨h.1.le,lt_of_le_of_ne h.2 hx⟩]

lemma plus_exp (k : ℕ) (x : ℝ) :
    fourier (k:ℤ) (x : AddCircle (1:ℝ)) = (cosine k x:ℂ) + (mode k x:ℂ) * Complex.I := by
  rw [fourier_coe_apply,Complex.ofReal_one,div_one,Int.cast_natCast,
    show (2:ℂ)*π*Complex.I*k*x = (↑(freq k*x) : ℂ)*Complex.I by
      unfold freq; push_cast; ring,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  rfl

lemma minus_exp (k : ℕ) (x : ℝ) :
    fourier (-(k:ℤ)) (x : AddCircle (1:ℝ)) = (cosine k x:ℂ) - (mode k x:ℂ) * Complex.I := by
  rw [fourier_coe_apply,Complex.ofReal_one,div_one,Int.cast_neg,Int.cast_natCast,
    show (2:ℂ)*π*Complex.I*(-(k:ℂ))*x = -(↑(freq k*x) : ℂ)*Complex.I by
      unfold freq; push_cast; ring,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      ← Complex.ofReal_cos,← Complex.ofReal_sin,neg_mul,← sub_eq_add_neg]
  rfl

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Both signs of the nonconstant Fourier coefficients.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def amp (k : ℕ) := -(log k) / (freq k)^2

lemma combined_exp (hk : 0 < k) (z : ℂ) :
    (∫ x in (0:ℝ)..1, ((cosine k x:ℂ)+(mode k x:ℂ)*z)*(first x:ℂ)) =
      (amp k : ℂ) := by
  have he (x : ℝ) : ((cosine k x:ℂ)+(mode k x:ℂ)*z)*(first x:ℂ) =
      (↑(first x*cosine k x):ℂ) + (↑(first x*mode k x):ℂ)*z := by push_cast; ring
  have h (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable (fun x => (↑(first x*g x):ℂ)) volume 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn (first_cont.mul hg.continuousOn)).intervalIntegrable
  simp only [he]
  rw [intervalIntegral.integral_add (h _ (cosine_cont k)) ((h _ (mode_cont k)).mul_const z),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal,first_cos hk,first_sine,Complex.ofReal_zero,
    zero_mul,add_zero]
  rfl

lemma coefficient_plus (hk : 0 < k) : fourierCoeff circle k = (amp k:ℂ) := by
  simp only [circle_coeff,minus_exp,sub_eq_add_neg,← mul_neg]
  exact combined_exp hk (-Complex.I)

lemma coefficient_minus (hk : 0 < k) : fourierCoeff circle (-(k:ℤ)) = (amp k:ℂ) := by
  simp only [circle_coeff,neg_neg,plus_exp]
  exact combined_exp hk Complex.I

lemma series_summable : Summable (fourierCoeff circle) := by
  have hs : Summable (fun k : ℕ => (amp k:ℂ)) := by
    suffices hu : Summable amp from (Complex.hasSum_ofReal.mpr hu.hasSum).summable
    exact (logSeries.mul_left (-1/(2*π)^2)).congr fun n => by
      unfold amp freq
      rw [mul_pow]
      ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hs.congr_atTop ((eventually_gt_atTop 0).mono fun _ hk => (coefficient_plus hk).symm),
    hs.congr_atTop ((eventually_gt_atTop 0).mono fun _ hk => (coefficient_minus hk).symm)⟩

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Reconstruction relative to the value at the origin.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def arc (k : ℕ) (x : ℝ) := 2*(1-cosine k x)/(freq k)^2

lemma first_series (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun k : ℕ => log k * arc k x) (first x) := by
  have h (y : ℝ) := has_pointwise_sum_fourier_series_of_summable series_summable y
  have he := ((h x).sub (h 0)).nat_add_neg
  have h0 := circle_eq (x:=0) ⟨le_rfl,zero_lt_one⟩
  rw [circle_eq hx,h0,first_zero,Complex.ofReal_zero,sub_zero] at he
  simp only [fourier_zero,smul_eq_mul,mul_one,sub_self,add_zero] at he
  apply Complex.hasSum_ofReal.mp
  convert he using 1
  ext1 k
  by_cases hk : k=0
  · subst k
    simp
  rw [coefficient_plus (Nat.pos_of_ne_zero hk),coefficient_minus (Nat.pos_of_ne_zero hk),
    plus_exp,plus_exp,minus_exp,minus_exp]
  simp only [arc,amp,show cosine k 0 = 1 by simp [cosine],show mode k 0 = 0 by simp [mode] ]
  push_cast
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Quadratic Bernoulli cosine expansion at real inputs.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def antideriv (x : ℝ) := (x-x^2)/2

lemma b2 (x : ℝ) :
    Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)) =
      x^2-x+1/6 := by
  norm_num [Polynomial.bernoulli_def,Finset.sum_range_succ,bernoulli_two,
    Polynomial.map_monomial,Polynomial.eval_monomial,Nat.choose]
  ring

lemma b2_series (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun k : ℕ => 1/(k:ℝ)^2 * cos (2*π*k*x)) (π^2 * (x^2-x+1/6)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k:=1) (by norm_num) hx
  rw [show 2*1 = (2:ℕ) by rfl,b2] at h
  norm_num [Nat.factorial] at h
  convert h using 1
  · funext k; simp
  · ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
The elementary periodic Green function and its absolutely convergent series.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
def saw (x : ℝ) := antideriv (Int.fract x)
lemma saw_zero : saw 0 = 0 := by simp [saw,antideriv]

lemma saw_bounds (x : ℝ) : 0 ≤ saw x ∧ saw x ≤ 1 := by
  have h := Int.fract_nonneg x
  have k := Int.fract_lt_one x
  unfold saw antideriv
  constructor <;> nlinarith [sq_nonneg (Int.fract x)]

lemma arc_nonneg (k : ℕ) (x : ℝ) : 0 ≤ arc k x :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))) (sq_nonneg _)

lemma arc_frac (k : ℕ) (x : ℝ) : arc k (Int.fract x) = arc k x := by
  unfold arc cosine freq Int.fract
  rw [mul_sub _ x,show 2*π*k*⌊x⌋ = (((k:ℤ)*⌊x⌋:ℤ):ℝ)*(2*π) by push_cast;ring,
    Real.cos_sub_int_mul_two_pi]

lemma arc_series (x : ℝ) : HasSum (fun k : ℕ => arc k x) (saw x) := by
  have hx := b2_series (x:=Int.fract x) ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  have h := ((b2_series (x:=0) ⟨le_rfl,zero_le_one⟩).sub hx).mul_left (2/(2*π)^2)
  convert h using 1
  · funext k
    rw [← arc_frac]
    simp only [arc,freq,cosine,mul_zero,cos_zero,mul_one,mul_pow]
    ring
  · unfold saw antideriv
    field_simp
    ring

lemma arc_scale (k m : ℕ) (x : ℝ) :
    arc (m*k) x = arc k (m*x) / (m:ℝ)^2 := by
  unfold arc cosine freq
  rw [Nat.cast_mul,show 2*π*(m*k:ℝ)*x=2*π*k*(m*x) by ring]
  simp only [mul_pow]
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Summability of the two-variable expansion of the primitive.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
def coeff (m : ℕ) := Λ m / (m:ℝ)^2

lemma coeff_nonneg (m : ℕ) : 0 ≤ coeff m :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

lemma coeff_summable : Summable coeff :=
  Summable.of_nonneg_of_le coeff_nonneg
    (fun _ => div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (sq_nonneg _))
    logSeries

def pair (x : ℝ) (v : ℕ × ℕ) := Λ v.1 * arc (v.1*v.2) x
def indices (v : ℕ × ℕ) := v.1*v.2

lemma pair_row (x : ℝ) (m : ℕ) : HasSum (fun k => pair x (m,k)) (coeff m*saw (m*x)) := by
  convert (arc_series (m*x)).mul_left (coeff m) using 1
  funext k
  simp only [pair,arc_scale,coeff]
  ring

lemma pair_summable (x : ℝ) : Summable (pair x) := by
  have h : 0 ≤ pair x := fun _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (arc_nonneg ..)
  refine (summable_prod_of_nonneg h).mpr ⟨fun m => (pair_row x m).summable,?_⟩
  simp only [(pair_row x _).tsum_eq]
  exact Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (coeff_nonneg _) (saw_bounds _).1)
    (fun _ => mul_le_of_le_one_right (coeff_nonneg _) (saw_bounds _).2)
    coeff_summable

lemma pair_group (x : ℝ) (k : ℕ) :
    (∑' v : ↥(indices ⁻¹' {k}), pair x v) = log k * arc k x := by
  by_cases hk : k = 0
  · subst k
    have he (v : ↥(indices ⁻¹' {0})) : pair x v = 0 := by
      have hd : v.val.1 * v.val.2 = 0 := v.property
      simp [pair,hd,arc,freq]
    simp [he]
  have he : indices ⁻¹' {k} = (↑k.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    ext v
    simp [indices,Nat.mem_divisorsAntidiagonal,hk]
  rw [he]
  change (∑' v : ↥k.divisorsAntidiagonal, pair x v) = _
  rw [Finset.tsum_subtype]
  calc
    _ = ∑ v ∈ k.divisorsAntidiagonal, Λ v.1 * arc k x := by
      exact sum_congr rfl fun v hv => by rw [pair,(Nat.mem_divisorsAntidiagonal.mp hv).1]
    _ = _ := by
      rw [← sum_mul,Nat.sum_divisorsAntidiagonal (fun i _ => Λ i),
        ArithmeticFunction.vonMangoldt_sum]

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Kummer's formula with an absolutely convergent periodic primitive.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
def kernel (x : ℝ) := oddPart (Int.fract x)
def primitive (x : ℝ) := first (Int.fract x)

lemma saw_nat (k : ℕ) (x : ℝ) : saw (k*Int.fract x) = saw (k*x) := by
  unfold saw Int.fract
  rw [mul_sub,show (k:ℝ)*⌊x⌋ = (↑((k:ℤ)*⌊x⌋) : ℝ) by push_cast;ring,
    Int.floor_sub_intCast]
  push_cast
  congr 1
  ring

theorem identity (x : ℝ) :
    HasSum (fun n : ℕ => coeff n * saw (n*x)) (primitive x) := by
  let y := Int.fract x
  have he := (pair_summable y).hasSum
  have hf := he.tsum_fiberwise indices
  simp only [pair_group] at hf
  have ht := hf.unique (first_series (x:=y) ⟨Int.fract_nonneg x,Int.fract_lt_one x⟩)
  rw [ht] at he
  exact he.prod_fiberwise fun m => by simpa only [y,saw_nat] using pair_row y m

lemma primitive_eq (hx : x ∈ Set.Ico (0:ℝ) 1) : primitive x = first x := by
  rw [primitive,Int.fract_eq_self.mpr hx]

lemma kernel_eq (hx : x ∈ Set.Ico (0:ℝ) 1) : kernel x = oddPart x := by
  rw [kernel,Int.fract_eq_self.mpr hx]

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
The factorial identity and harmonic prime sum.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
def mass (x : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n

lemma log_fact (h : n ≤ m) :
    log (n.factorial:ℝ) = ∑ k ∈ Ioc 0 m, Λ k * ((n / k:ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (Ioc 0 m).filter (fun k => k ∣ n+1) = (n+1).divisors := by
      ext k
      rw [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun hs =>
        ⟨⟨Nat.pos_of_dvd_of_pos hs.1 (by omega),(Nat.le_of_dvd (by omega) hs.1).trans h⟩,hs.1⟩⟩
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),
      ih (by omega),add_comm]
    simp only [Nat.succ_div,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
      mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,← sum_filter,he,
      ArithmeticFunction.vonMangoldt_sum]

lemma mass_diff (h : a ≤ b) :
    mass b - mass a = ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n:ℝ)⁻¹*Λ n := by
  unfold mass
  simp only [div_eq_inv_mul]
  rw [sub_eq_iff_eq_add,add_comm,Finset.sum_Ioc_consecutive (fun n : ℕ => (n:ℝ)⁻¹*Λ n) (Nat.zero_le _) (Nat.floor_mono h)]

lemma mass_cut (x : ℝ) (m : ℕ) (hx : ⌊x⌋₊ ≤ m) :
    mass x = ∑ k ∈ Ioc 0 m, if k ≤ ⌊x⌋₊ then Λ k/k else 0 := by
  rw [← sum_filter,mass]
  congr 1
  ext
  simp only [mem_filter,mem_Ioc]
  omega

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
The constant term of Stirling's formula, together with the floor error.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
def residual (n : ℕ) :=
  log (n.factorial:ℝ) - ((n:ℝ)*log n - n + log n/2)

lemma stirling : Tendsto residual atTop (𝓝 (log (2*π)/2)) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log
    (by positivity)).add_const (log 2 / 2)
  rw [log_sqrt pi_pos.le,show log π /2 + log 2 /2 = log (2*π)/2 by
    rw [log_mul (by norm_num) pi_pos.ne'];ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold residual Stirling.stirlingSeq
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_pow,
    log_div (by positivity) (by positivity),log_exp,log_mul (by norm_num) (by positivity)]
  ring

lemma floor_log : Tendsto (fun x : ℝ => log ⌊x⌋₊ - log x) atTop (𝓝 0) := by
  have h := (tendsto_nat_floor_div_atTop (R:=ℝ)).log one_ne_zero
  rw [log_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact log_div (by exact_mod_cast (Nat.floor_pos.mpr hx).ne') (by linarith)

lemma floor_cost : Tendsto
    (fun x : ℝ => (⌊x⌋₊:ℝ) * (log x - log ⌊x⌋₊) - (x-⌊x⌋₊)) atTop (𝓝 0) := by
  have h := (tendsto_nat_floor_div_atTop (R:=ℝ)).sub_const 1
  rw [sub_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have ht : 0 < x := by linarith
    have hf : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
    have hu := Nat.floor_le ht.le
    have hw := one_sub_inv_le_log_of_pos (div_pos ht hf)
    rw [log_div ht.ne' hf.ne',inv_div] at hw
    have hp : (⌊x⌋₊:ℝ) / x ≤ 1 := (div_le_one ht).mpr hu
    nlinarith [mul_nonneg (sub_nonneg.mpr hp)
      (sub_nonneg.mpr (Nat.lt_floor_add_one x).le),mul_le_mul_of_nonneg_left hw hf.le,
      div_mul_cancel₀ (⌊x⌋₊:ℝ) ht.ne']
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have ht : 0 < x := by linarith
    have hf : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
    have hw := log_le_sub_one_of_pos (div_pos ht hf)
    rw [log_div ht.ne' hf.ne'] at hw
    nlinarith [mul_le_mul_of_nonneg_left hw hf.le,div_mul_cancel₀ x hf.ne']

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
The two floor moments and normalized factorial asymptotics.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
def cost (x : ℝ) := (⌊x⌋₊:ℝ) * log x - log (⌊x⌋₊.factorial : ℝ)

lemma cost_limit : Tendsto (fun x : ℝ => cost x - x + log x / 2) atTop
    (𝓝 (-(log (2*π)/2))) := by
  have h := (floor_cost.sub (stirling.comp tendsto_nat_floor_atTop)).sub (floor_log.div_const 2)
  rw [zero_div,sub_zero,zero_sub] at h
  refine h.congr (fun x => ?_)
  simp only [Function.comp_apply,cost,residual]
  ring

lemma log_small : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero

lemma log_factorial_limit : Tendsto
    (fun x : ℝ => log (⌊x⌋₊.factorial : ℝ)/x - log x) atTop (𝓝 (-1)) := by
  have h := (cost_limit.neg.div_atTop tendsto_id).add (log_small.div_const 2)
  simp only [zero_div,add_zero] at h
  have he : Tendsto (fun x : ℝ => (x-⌊x⌋₊)*(log x / x)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ log_small
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact mul_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))
        (div_nonneg (log_nonneg hx) (by linarith))
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact mul_le_of_le_one_left (div_nonneg (log_nonneg hx) (by linarith))
        (by linarith [Nat.lt_floor_add_one x])
  have t := (h.sub he).sub_const 1
  rw [sub_zero,zero_sub] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [cost,id_eq]
  field_simp
  ring

lemma harmonic_limit : Tendsto
    (fun x : ℝ => (harmonic ⌊x⌋₊:ℝ) - log x) atTop (𝓝 eulerMascheroniConstant) := by
  have h := (tendsto_eulerMascheroniSeq.comp (tendsto_nat_floor_atTop (α:=ℝ))).add
    (tendsto_log_nat_add_one_sub_log.comp tendsto_nat_floor_atTop)
  have t := h.add floor_log
  simp only [add_zero] at t
  refine t.congr (fun x => ?_)
  simp only [Function.comp_apply,eulerMascheroniSeq]
  ring

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
Rearranging the first rows in the summatory divisor formula.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
lemma psi_cut (x : ℝ) (m : ℕ) (hx : ⌊x⌋₊ ≤ m) :
    psi x = ∑ k ∈ Ioc 0 m, if k ≤ ⌊x⌋₊ then Λ k else 0 := by
  rw [← sum_filter,psi]
  congr 1
  ext
  simp only [mem_filter,mem_Ioc]
  omega

lemma cut_count (n k j : ℕ) (hk : 0 < k) :
    (∑ i ∈ Ioc 0 j, if k ≤ n/i then Λ k else 0) = Λ k * ((min j (n/k) : ℕ):ℝ) := by
  rw [← sum_filter]
  have e : (Ioc 0 j).filter (fun i => k ≤ n/i) = Ioc 0 (min j (n/k)) := by
    ext i
    simp only [mem_filter,mem_Ioc,le_min_iff,Nat.le_div_iff_mul_le hk]
    by_cases hi : 0 < i
    · rw [Nat.le_div_iff_mul_le hi,Nat.mul_comm k i]
      tauto
    · tauto
  rw [e,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul,mul_comm]

lemma cut_rows (x : ℝ) (j : ℕ) :
    (∑ i ∈ Ioc 0 j, psi (x/i)) =
    ∑ k ∈ Ioc 0 ⌊x⌋₊, Λ k * ((min j (⌊x⌋₊/k) : ℕ):ℝ) := by
  calc
    _ = ∑ i ∈ Ioc 0 j, ∑ k ∈ Ioc 0 ⌊x⌋₊, if k ≤ ⌊x⌋₊/i then Λ k else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [psi_cut _ ⌊x⌋₊ (by rw [Nat.floor_div_natCast]; exact Nat.div_le_self ..),
        Nat.floor_div_natCast]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun k hk => cut_count _ _ _ (mem_Ioc.mp hk).1

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
A truncation whose entire error is bounded by one short Chebyshev sum.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
def debt (x : ℝ) (j : ℕ) :=
  x * mass (x/j) - log (⌊x⌋₊.factorial:ℝ) +
    (∑ i ∈ Ioc 0 j, psi (x/i)) - (j:ℝ)*psi (x/j)

lemma debt_term (hx : 0 ≤ x) (hj : 0 < j) (hk : 0 < k) :
    |x * (if k ≤ ⌊x⌋₊/j then Λ k/k else 0) - Λ k * ((⌊x⌋₊/k:ℕ):ℝ)
        + Λ k * ((min j (⌊x⌋₊/k) : ℕ):ℝ)
        - j * (if k ≤ ⌊x⌋₊/j then Λ k else 0)| ≤
      (if k ≤ ⌊x⌋₊/j then Λ k else 0) := by
  have he : k ≤ ⌊x⌋₊/j ↔ j ≤ ⌊x⌋₊/k := by
    rw [Nat.le_div_iff_mul_le hj,Nat.le_div_iff_mul_le hk,mul_comm]
  split_ifs with h
  · rw [min_eq_left (he.mp h),← Nat.floor_div_natCast]
    have hw := ArithmeticFunction.vonMangoldt_nonneg (n:=k)
    have hl := Nat.floor_le (show 0 ≤ x/k by positivity)
    have hu := Nat.lt_floor_add_one (x/k)
    rw [show x*(Λ k/k) = Λ k*(x/k) by ring,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hl hw,
      mul_le_mul_of_nonneg_left hu.le hw]
  · simp [min_eq_right (not_le.mp (mt he.mpr h)).le]

lemma debt_le (hx : 0 ≤ x) (hj : 0 < j) : |debt x j| ≤ psi (x/j) := by
  have he : ⌊x/j⌋₊ ≤ ⌊x⌋₊ := by rw [Nat.floor_div_natCast];exact Nat.div_le_self ..
  unfold debt
  rw [log_fact le_rfl,mass_cut (x/j) _ he,psi_cut (x/j) _ he,cut_rows,Nat.floor_div_natCast,
    mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ hk => debt_term hx hj (mem_Ioc.mp hk).1)

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
The fixed rows tend to harmonic weights.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
lemma scale_top (hj : 0 < j) : Tendsto (fun x : ℝ => x/j) atTop atTop :=
  tendsto_id.atTop_div_const (by positivity)

lemma scale_psi (hj : 0 < j) :
    Tendsto (fun x : ℝ => psi (x/j) / x) atTop (𝓝 (j:ℝ)⁻¹) := by
  have h := (tendsto_psi_div_atTop.comp (scale_top hj)).div_const j
  rw [one_div] at h
  refine h.congr (fun x => ?_)
  simp only [Function.comp_apply]
  rw [div_div_eq_mul_div, div_right_comm,mul_div_cancel_right₀ _ (by positivity)]

lemma psi_rows (j : ℕ) :
    Tendsto (fun x : ℝ => (∑ i ∈ Ioc 0 j, psi (x/i)) / x) atTop (𝓝 (harmonic j : ℝ)) := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,sum_div]
  rw [show Icc 1 j = Ioc 0 j by ext i; simp [Nat.succ_le_iff]]
  exact tendsto_finsetSum _ fun _ hi => scale_psi (mem_Ioc.mp hi).1

lemma harmonic_tail :
    Tendsto (fun j : ℕ => (harmonic j:ℝ) - log j) atTop (𝓝 eulerMascheroniConstant) := by
  simpa only [eulerMascheroniSeq,sub_add_sub_cancel,add_zero] using
    tendsto_eulerMascheroniSeq.add tendsto_log_nat_add_one_sub_log

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
Abel summation on a compact positive interval.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
open intervalIntegral
def drift (t : ℝ) := (psi t / t - 1) * t⁻¹

lemma inv_int (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  exact continuous_id'.continuousOn.inv₀ (fun _ h => (ha.trans_le h.1).ne')

lemma mass_interval (ha : 0 < a) (hab : a ≤ b) :
    mass b - mass a = psi b/b - psi a/a +
      (∫ t in a..b, drift t) + log (b/a) := by
  have hc : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv']
    exact (((continuous_id'.continuousOn (s:=Set.Icc a b)).pow 2).inv₀
      (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')).neg.integrableOn_Icc
  have hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t :=
    fun _ ht => differentiableAt_id.inv (ha.trans_le ht.1).ne'
  have hi : IntervalIntegrable
      (fun t : ℝ => deriv (fun t : ℝ => t⁻¹) t * psi t) volume a b := by
    simp only [psi_eq_sum_Icc]
    refine IntegrableOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact integrableOn_mul_sum_Icc _ ha.le hc
  have he (t : ℝ) : drift t = -(deriv (fun t : ℝ => t⁻¹) t * psi t) - t⁻¹ := by
    rw [drift,deriv_inv]
    ring
  rw [mass_diff hab,sum_mul_eq_sub_sub_integral_mul _ ha.le hab hd hc,← integral_of_le hab]
  simp only [← psi_eq_sum_Icc,he]
  rw [intervalIntegral.integral_sub (f:=fun t => -(deriv (fun t : ℝ => t⁻¹) t * psi t)) hi.neg (inv_int ha hab),intervalIntegral.integral_neg,
    integral_inv_of_pos ha (ha.trans_le hab)]
  ring

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
Prime weight accumulated on a fixed multiplicative interval.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
lemma drift_limit (hj : 0 < j) :
    Tendsto (fun x : ℝ => ∫ t in x/j..x, drift t) atTop (𝓝 0) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hlog := log_nonneg hj'
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (log j + 1)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp tendsto_psi_div_atTop δ hd)
  filter_upwards [eventually_gt_atTop (0:ℝ),(scale_top hj).eventually (eventually_ge_atTop a)]
    with x hx hax
  have hxj : 0 < x/j := by positivity
  have he := div_le_self hx.le hj'
  have hu : ∀ᵐ t : ℝ, t ∈ Set.Ioc (x/j) x → ‖drift t‖ ≤ δ*t⁻¹ := by
    refine ae_of_all _ fun t ht => ?_
    have hp := ha t (hax.trans ht.1.le)
    rw [Real.dist_eq] at hp
    rw [drift,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (hxj.trans ht.1))]
    exact mul_le_mul_of_nonneg_right hp.le (inv_nonneg.mpr (hxj.trans ht.1).le)
  rw [dist_zero_right]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le he hu
    ((inv_int hxj he).const_mul δ))
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hxj hx,
    div_div_cancel₀ hx.ne']
  exact (mul_lt_mul_of_pos_left (lt_add_one (log j)) hd).trans_eq
    (div_mul_cancel₀ ε (by positivity : log j + 1 ≠ 0))

lemma mass_ratio (hj : 0 < j) :
    Tendsto (fun x : ℝ => mass x - mass (x/j)) atTop (𝓝 (log j)) := by
  have h := ((tendsto_psi_div_atTop.sub (tendsto_psi_div_atTop.comp
    (scale_top hj))).add (drift_limit hj)).add_const (log j)
  rw [sub_self,zero_add,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [mass_interval (by positivity : 0 < x/j)
    (div_le_self hx.le (by exact_mod_cast hj)),div_div_cancel₀ hx.ne']
  rfl

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
Mertens' limit with the Euler constant, using only the ordinary prime number theorem.
-/
noncomputable section
namespace OrderTriple.Mertens
open Real Finset Filter MeasureTheory Chebyshev
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt
variable {n m k j : ℕ} {a b c t x y z r u ε : ℝ}
lemma mass_corrected (hj : 0 < j) :
    Tendsto (fun x : ℝ => mass x - log x - debt x j / x) atTop
      (𝓝 (-((harmonic j:ℝ) - log j))) := by
  have h := (((mass_ratio hj).add log_factorial_limit).sub (psi_rows j)).add
    ((scale_psi hj).const_mul (j:ℝ))
  rw [mul_inv_cancel₀ (by positivity : (j:ℝ) ≠ 0),
    show log j + -1 - harmonic j + 1 = -((harmonic j:ℝ) - log j) by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold debt
  field_simp
  ring

theorem mass_limit : Tendsto (fun x : ℝ => mass x - log x) atTop
    (𝓝 (-eulerMascheroniConstant)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  have ht : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  obtain ⟨j,hj,h1,h2⟩ := ((eventually_gt_atTop 0).and
    ((Metric.tendsto_nhds.mp harmonic_tail.neg (ε/3) he).and
      (ht.eventually (gt_mem_nhds he)))).exists
  filter_upwards [eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp (mass_corrected hj) (ε/3) he,
    (scale_psi hj).eventually (gt_mem_nhds h2)] with x hx hu hv
  have hd := div_le_div_of_nonneg_right (debt_le hx.le hj) hx.le
  have hb : |debt x j / x| < ε/3 := by rw [abs_div,abs_of_pos hx]; exact hd.trans_lt hv
  rw [Real.dist_eq,abs_lt] at hu h1 ⊢
  rw [abs_lt] at hb
  constructor <;> linarith

end OrderTriple.Mertens
end

/-
SPDX-License-Identifier: Apache-2.0
A calculus of primitives on intervals including changes of variables.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
variable {f g F G : ℝ → ℝ}
structure Piece (f F : ℝ → ℝ) (a b : ℝ) : Prop where
  ii : IntervalIntegrable f volume a b
  eq : (∫ x in a..b, f x) = F b - F a

lemma Piece.symm (h : Piece f F a b) : Piece f F b a := by
  refine ⟨h.ii.symm,?_⟩
  rw [integral_symm,h.eq,neg_sub]

lemma Piece.trans (h : Piece f F a b) (k : Piece f F b c) : Piece f F a c := by
  refine ⟨h.ii.trans k.ii,?_⟩
  rw [← integral_add_adjacent_intervals h.ii k.ii,h.eq,k.eq]
  ring

lemma Piece.refl (f F : ℝ → ℝ) (x : ℝ) : Piece f F x x := by
  exact ⟨IntervalIntegrable.refl,by simp⟩

lemma Piece.addRight (h : Piece f F (a+y) (b+y)) :
    Piece (fun x => f (x+y)) (fun x => F (x+y)) a b := by
  refine ⟨?_,?_⟩
  · simpa only [add_sub_cancel_right] using h.ii.comp_add_right y
  · rw [integral_comp_add_right,h.eq]

lemma Piece.scale (hx : x ≠ 0) (h : Piece f F (x*a) (x*b)) :
    Piece (fun t => f (x*t)) (fun t => F (x*t)/x) a b := by
  refine ⟨?_,?_⟩
  · simpa only [mul_div_cancel_left₀ _ hx] using h.ii.comp_mul_left (c:=x)
  · rw [integral_comp_mul_left f hx,h.eq,smul_eq_mul]
    ring

lemma Piece.weight (c : ℝ) (h : Piece f F a b) :
    Piece (fun x => c*f x) (fun x => c*F x) a b := by
  refine ⟨h.ii.const_mul _,?_⟩
  rw [intervalIntegral.integral_const_mul,h.eq,mul_sub]

lemma Piece.sub (h : Piece f F a b) (k : Piece g G a b) :
    Piece (fun x => f x - g x) (fun x => F x - G x) a b := by
  refine ⟨h.ii.sub k.ii,?_⟩
  rw [intervalIntegral.integral_sub h.ii k.ii,h.eq,k.eq]
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Extending a primitive with equal boundary values over every integer translate.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
variable {f g F G : ℝ → ℝ}
lemma Piece.wrap (hx : x ∈ Set.Icc (0:ℝ) 1) (h : Piece f F 0 x)
    (hF : F 1 = F 0) :
    Piece (fun t => f (Int.fract t)) (fun t => F (Int.fract t)) 0 x := by
  have he : f =ᵐ[volume.restrict (Ι (0:ℝ) x)] (fun t => f (Int.fract t)) := by
    rw [Set.uIoc_of_le hx.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
      (show ∀ᵐ x : ℝ, x ≠ 1 from by simp [ae_iff])] with t ht hn
    rw [Int.fract_eq_self.mpr ⟨ht.1.le,lt_of_le_of_ne (ht.2.trans hx.2) hn⟩]
  refine ⟨h.ii.congr_ae he,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict he,h.eq,Int.fract_zero]
  rcases hx.2.eq_or_lt with rfl|hl
  · simp [hF]
  · rw [Int.fract_eq_self.mpr ⟨hx.1,hl⟩]

lemma Piece.translate (n : ℤ) (h : Piece (fun t => f (Int.fract t))
    (fun t => F (Int.fract t)) 0 x) :
    Piece (fun t => f (Int.fract t)) (fun t => F (Int.fract t)) n (n+x) := by
  have he : Piece (fun t => f (Int.fract t)) (fun t => F (Int.fract t))
      ((n:ℝ) + ↑(-n)) (n+x+↑(-n)) := by
    simpa using h
  simpa only [Int.fract_add_intCast] using he.addRight

lemma periodic_integral (h : ∀ x ∈ Set.Icc (0:ℝ) 1, Piece f F 0 x) (hF : F 1 = F 0)
    (a b : ℝ) :
    Piece (fun t => f (Int.fract t)) (fun t => F (Int.fract t)) a b := by
  have ih (i : ℤ) (n : ℕ) :
      Piece (fun t => f (Int.fract t)) (fun t => F (Int.fract t)) i ((i:ℝ)+n) := by
    induction n with
    | zero => simpa using Piece.refl (fun t => f (Int.fract t)) (fun t => F (Int.fract t)) (i:ℝ)
    | succ n hn =>
      have e := ((h 1 ⟨zero_le_one,le_rfl⟩).wrap ⟨zero_le_one,le_rfl⟩ hF).translate (i+n)
      push_cast at e ⊢
      rw [← add_assoc]
      exact hn.trans e
  have h1 (x : ℝ) : Piece (fun t => f (Int.fract t)) (fun t => F (Int.fract t)) ⌊x⌋ x := by
    have hp : Int.fract x ∈ Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    simpa only [Int.floor_add_fract] using ((h _ hp).wrap hp hF).translate ⌊x⌋
  have h2 (i j : ℤ) (hl : i ≤ j) :
      Piece (fun t => f (Int.fract t)) (fun t => F (Int.fract t)) i j := by
    obtain ⟨n,rfl⟩ := Int.le.dest hl
    push_cast
    exact ih i n
  refine (h1 a).symm.trans (Piece.trans ?_ (h1 b))
  rcases le_total ⌊a⌋ ⌊b⌋ with hl|hl
  · exact h2 _ _ hl
  · exact (h2 _ _ hl).symm

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Integration by parts for a primitive, allowing jumps of its density.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
variable {f g F G : ℝ → ℝ}
def rho (x : ℝ) := (x^2)⁻¹

lemma rho_smooth (ha : 0 < a) (hab : a ≤ b) : ContDiffOn ℝ 1 rho [[a,b]] := by
  rw [Set.uIcc_of_le hab]
  exact (contDiffOn_id.pow 2).inv (fun _ h => pow_ne_zero _ (ha.trans_le h.1).ne')

lemma rho_decreasing (hx : 0 < x) : deriv rho x ≤ 0 := by
  have h : HasDerivAt rho (-(2 * x)/ (x^2)^2) x := by
    have d := ((hasDerivAt_id' x).pow 2).inv (show x^2 ≠ 0 by positivity)
    norm_num at d
    exact d
  rw [h.deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

lemma weighted_parts (ha : 0 < a) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x * rho x) =
      rho b * (∫ t in a..b, f t) -
        ∫ x in a..b, deriv rho x * (∫ t in a..x, f t) := by
  let H (x : ℝ) := ∫ t in a..x, f t
  have hd := (rho_smooth ha hab).absolutelyContinuousOnInterval
  have hi : AbsolutelyContinuousOnInterval H a b :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (Set.left_mem_uIcc ..)
  have he : (∫ x in a..b, f x * rho x) = ∫ x in a..b, rho x * deriv H x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx h
    have hx' : HasDerivAt H (f x) x :=
      hx (Set.uIoc_subset_uIcc h) a (Set.left_mem_uIcc ..)
    rw [hx'.deriv,mul_comm]
  rw [he,hd.integral_mul_deriv_eq_deriv_mul hi]
  simp [H]

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
The sawtooth and Kummer kernel have periodic primitives on the real line.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
variable {f g F G : ℝ → ℝ}
def tooth (x : ℝ) := 1/2 - Int.fract x

lemma tooth_bound (x : ℝ) : |tooth x| ≤ 1 := by
  rw [tooth,abs_le]
  constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x]

lemma tooth_piece (a b : ℝ) : Piece tooth saw a b := by
  refine periodic_integral (f:=fun t : ℝ => 1/2-t) (F:=antideriv) ?_
    (by norm_num [antideriv]) a b
  intro x _
  have h : IntervalIntegrable (fun t : ℝ => 1/2-t) volume 0 x :=
    (continuous_const.sub continuous_id').intervalIntegrable ..
  refine ⟨h,integral_eq_sub_of_hasDerivAt (fun y _ => ?_) h⟩
  have he := ((hasDerivAt_id' y).sub ((hasDerivAt_id' y).pow 2)).div_const 2
  convert! he using 1
  ring

lemma kernel_piece (a b : ℝ) : Piece kernel primitive a b := by
  refine periodic_integral (f:=oddPart) (F:=first) ?_ (first_one.trans first_zero.symm) a b
  intro x hx
  refine ⟨odd_int.mono_set ?_,by rw [first_zero,sub_zero];rfl⟩
  rw [Set.uIcc_of_le hx.1,Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc_right hx.2

lemma kernel_scaled (hc : c ≠ 0) (u a b : ℝ) :
    Piece (fun t => kernel (c*t+u)) (fun t => primitive (c*t+u) / c) a b :=
  ((kernel_piece _ _).addRight).scale hc

lemma tooth_scaled (hc : c ≠ 0) (hn : 0 < n) (u a b : ℝ) :
    Piece (fun t => Λ n / n * tooth (n*(c*t+u)))
      (fun t => coeff n * saw (n*(c*t+u))/c) a b := by
  have he := (((tooth_piece _ _).scale (x:=(n:ℝ)) (by positivity)
      (a:=c*a+u) (b:=c*b+u)).addRight (y:=u) (a:=c*a) (b:=c*b)).scale hc
  convert he.weight (Λ n / n) using 1
  funext t
  unfold coeff
  ring

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
The reciprocal square weight preserves a uniform primitive bound.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
variable {f g F G : ℝ → ℝ}
lemma rho_nonneg (x : ℝ) : 0 ≤ rho x := inv_nonneg.mpr (sq_nonneg _)

lemma rho_anti (ha : 0 < a) (hab : a ≤ b) : rho b ≤ rho a := by
  simpa only [one_div,rho] using one_div_le_one_div_of_le
    (by positivity : 0 < a^2) (pow_le_pow_left₀ ha.le hab 2)

lemma weighted_error (ha : 0 < a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hc : ∀ x ∈ Set.Icc a b, |∫ t in a..x, f t| ≤ c) :
    |∫ x in a..b, f x * rho x| ≤ c*rho a := by
  have hd := (rho_smooth ha hab).absolutelyContinuousOnInterval
  have hw : ∀ᵐ x : ℝ, x ∈ Set.Ioc a b →
      ‖deriv rho x * (∫ t in a..x, f t)‖ ≤ -(deriv rho x)*c := by
    refine ae_of_all _ fun x hx => ?_
    have hn := rho_decreasing (ha.trans hx.1)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos hn]
    exact mul_le_mul_of_nonneg_left (hc x ⟨hx.1.le,hx.2⟩) (neg_nonneg.mpr hn)
  have hi := norm_integral_le_of_norm_le hab hw (hd.intervalIntegrable_deriv.neg.mul_const c)
  rw [Real.norm_eq_abs,intervalIntegral.integral_mul_const,intervalIntegral.integral_neg,
    hd.integral_deriv_eq_sub] at hi
  rw [weighted_parts ha hab hf]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (rho_nonneg b)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hc b ⟨hab,le_rfl⟩) (rho_nonneg b)) hi).trans
  exact le_of_eq (by ring)

lemma weighted_int (ha : 0 < a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => f t * rho t) volume a b :=
  hf.mul_continuousOn (rho_smooth ha hab).continuousOn

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform bounds for the finite tails of a series of primitives.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
variable {f g F G : ℝ → ℝ}
variable {p : ℕ → ℝ → ℝ} {d : ℕ → ℝ}

lemma primitive_tail (hd : Summable d) (hv : ∀ i, |p i a| ≤ d i)
    (hs : HasSum (fun i => p i a) b) (s : Finset ℕ) :
    |b - ∑ i ∈ s, p i a| ≤ (∑' i, d i) - ∑ i ∈ s, d i := by
  have hl := (hd.hasSum.add hs)
  have hu := (hd.hasSum.sub hs)
  have hl' := hl.summable.sum_le_tsum s (fun i _ => by linarith [(abs_le.mp (hv i)).1])
  have hu' := hu.summable.sum_le_tsum s (fun i _ => by linarith [(abs_le.mp (hv i)).2])
  rw [hl.tsum_eq,sum_add_distrib] at hl'
  rw [hu.tsum_eq,sum_sub_distrib] at hu'
  rw [abs_le]
  constructor <;> linarith

lemma primitive_series (ha : 0 < a) (hab : a ≤ b) (hd : Summable d)
    (hi : ∀ i x, IntervalIntegrable (p i) volume a x)
    (hf : IntervalIntegrable f volume a b)
    (he : ∀ x, HasSum (fun i => ∫ t in a..x, p i t) (∫ t in a..x, f t))
    (hv : ∀ i x, |∫ t in a..x, p i t| ≤ d i) :
    HasSum (fun i => ∫ t in a..b, p i t * rho t) (∫ t in a..b, f t * rho t) := by
  rw [HasSum,tendsto_iff_norm_sub_tendsto_zero]
  have hu := ((tendsto_const_nhds (x:=(∑' i,d i))).sub hd.hasSum).mul_const (rho a)
  rw [sub_self,zero_mul] at hu
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hu
  have iw (x : ℝ) : IntervalIntegrable (fun t => ∑ i ∈ s, p i t) volume a x := by
    exact (IntervalIntegrable.sum s (f:=p) fun i _ => hi i x).congr
      (fun _ _ => Finset.sum_apply ..)
  have hw (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |∫ t in a..x, (f t - ∑ i ∈ s, p i t)| ≤ (∑' i, d i) - ∑ i ∈ s, d i := by
    rw [intervalIntegral.integral_sub (hf.mono_set ?_) (iw x),
      integral_finsetSum (fun i _ => hi i x)]
    · exact primitive_tail (p:=fun i y => ∫ t in a..y, p i t) (a:=x) hd
        (fun i => hv i x) (he x) s
    · exact Set.uIcc_subset_uIcc (Set.left_mem_uIcc ..) (by
        rw [Set.uIcc_of_le hab];assumption)
  have hw' := weighted_error ha hab (hf.sub (iw b)) hw
  rw [Real.norm_eq_abs,abs_sub_comm,← integral_finsetSum
    (fun i _ => weighted_int ha hab (hi i b))]
  simp only [sub_mul,Finset.sum_mul] at hw'
  rw [intervalIntegral.integral_sub (weighted_int ha hab hf) (by
    simpa only [Finset.sum_mul] using weighted_int ha hab (iw b))] at hw'
  simpa only [sub_mul,Finset.sum_mul] using hw'

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
The weighted Kummer series holds absolutely on every compact positive interval.
-/
noncomputable section
namespace OrderTriple.Kummer
open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators Interval
variable {n m k : ℕ} {a b c t x y z r u : ℝ}
open intervalIntegral Real.BohrMollerup
open scoped ArithmeticFunction.vonMangoldt
variable {f g F G : ℝ → ℝ}
def atom (c u : ℝ) (n : ℕ) (t : ℝ) :=
  Λ n/n * tooth (n*(c*t+u))

lemma atom_piece (hc : 0 < c) (u a b : ℝ) (n : ℕ) :
    Piece (atom c u n) (fun t => coeff n * saw (n*(c*t+u))/c) a b := by
  by_cases hn : n=0
  · subst n
    unfold atom coeff
    constructor <;> simp
  exact tooth_scaled hc.ne' (Nat.pos_of_ne_zero hn) u a b

lemma atom_bound (hc : 0 < c) (u a b : ℝ) (n : ℕ) :
    |∫ x in a..b, atom c u n x| ≤ coeff n/c := by
  rw [(atom_piece hc u a b n).eq,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_pos hc,abs_of_nonneg (coeff_nonneg n)]
  apply div_le_div_of_nonneg_right _ hc.le
  apply mul_le_of_le_one_right (coeff_nonneg _)
  rw [abs_le]
  constructor <;> linarith [saw_bounds (n*(c*a+u)),saw_bounds (n*(c*b+u))]

lemma weighted_atom_bound (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) (u : ℝ) (n : ℕ) :
    |∫ x in a..b, atom c u n x * rho x| ≤ coeff n/c * rho a :=
  weighted_error ha hab (atom_piece hc u a b n).ii (fun x _ => atom_bound hc u a x n)

lemma integrated (hc : 0 < c) (u : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    HasSum (fun n => ∫ x in a..b, atom c u n x * rho x)
      (∫ x in a..b, kernel (c*x+u) * rho x) := by
  refine primitive_series ha hab (coeff_summable.div_const c)
    (fun i x => (atom_piece hc u a x i).ii) (kernel_scaled hc.ne' u a b).ii ?_
    (fun i x => atom_bound hc u a x i)
  intro x
  simp only [(atom_piece hc u a x _).eq,(kernel_scaled hc.ne' u a x).eq]
  exact ((identity _).div_const c).sub ((identity _).div_const c)

end OrderTriple.Kummer
end

/-
SPDX-License-Identifier: Apache-2.0
Step restrictions and positive interval integrals.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def ray (r t : ℝ) : ℝ := if r ≤ t then 1 else 0

lemma ii_ind (hf : IntervalIntegrable f volume a b)
    {s : Set ℝ} (hs : MeasurableSet s) : IntervalIntegrable (s.indicator f) volume a b :=
  ⟨hf.1.indicator hs,hf.2.indicator hs⟩

lemma ray_mul (r : ℝ) (f : ℝ → ℝ) :
    (fun x => ray r x * f x) = (Set.Ici r).indicator f := by
  funext x
  simp [ray,Set.indicator,ite_mul]

lemma ray_int (hf : IntervalIntegrable f volume a b) (r : ℝ) :
    IntervalIntegrable (fun x => ray r x * f x) volume a b := by
  rw [ray_mul]
  exact ii_ind hf measurableSet_Ici

lemma ray_integral (f : ℝ → ℝ) (hab : a ≤ b) (hr : r ≤ b) :
    (∫ t in a..b, ray r t * f t) = ∫ t in max a r..b, f t := by
  rw [ray_mul]
  have he : (∫ t in a..b, (Set.Ici r).indicator f t) =
      ∫ t in a..b, (Set.Ioi r).indicator f t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ r from by simp [ae_iff] ] with x hx _
    simp [Set.indicator,le_iff_lt_or_eq,hx.symm]
  rw [he,integral_of_le hab,integral_of_le (max_le hab hr),MeasureTheory.integral_indicator
    measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,Set.inter_comm,Set.Ioc_inter_Ioi]

lemma int_congr (hab : a ≤ b) (h : ∀ t ∈ Set.Ioc a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ ?_)
  rw [Set.uIoc_of_le hab]
  exact h

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Finite step expansions whose weighted variation stays bounded as the cutoff grows.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
structure Expansion (g : ℝ → ℝ) (b : ℝ) where
  I : Type
  [fin : Fintype I]
  l : I → ℝ
  w : I → ℝ
  pos : ∀ i, 0 < l i
  le : ∀ i, l i ≤ b
  law : ∀ t ∈ Set.Ioc 0 b, g t = ∑ i, w i * ray (l i) t

instance (e : Expansion g b) : Fintype e.I := e.fin

def Variation (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → ∃ e : Expansion g b, ∑ i, |e.w i| * rho (e.l i) ≤ C

def Expansion.minus (e : Expansion f b) (d : Expansion g b) :
    Expansion (fun t => f t - g t) b where
  I := e.I ⊕ d.I
  l := Sum.elim e.l d.l
  w := Sum.elim e.w (fun i => -d.w i)
  pos := by rintro (i|i); exact e.pos i; exact d.pos i
  le := by rintro (i|i); exact e.le i; exact d.le i
  law := by
    intro t ht
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,
      e.law t ht,d.law t ht,sub_eq_add_neg]

lemma Variation.sub (hf : Variation f) (hg : Variation g) :
    Variation (fun t => f t - g t) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun b hb => ?_⟩
  obtain ⟨e,he⟩ := hf b hb
  obtain ⟨d,hd⟩ := hg b hb
  refine ⟨e.minus d,?_⟩
  change (∑ i : e.I ⊕ d.I, |Sum.elim e.w (fun i => -d.w i) i| *
    rho (Sum.elim e.l d.l i)) ≤ C+D
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,abs_neg]
  exact add_le_add he hd

lemma ray_var (hr : 0 < r) : Variation (ray r) := by
  refine ⟨rho r,rho_nonneg r,fun b _ => ?_⟩
  by_cases h : r ≤ b
  · let e : Expansion (ray r) b := ⟨Unit,fun _ => r,fun _ => 1,fun _ => hr,fun _ => h,
      fun t _ => by simp⟩
    exact ⟨e,by change (∑ _i : Unit, |(1:ℝ)| * rho r) ≤ rho r; simp⟩
  · let e : Expansion (ray r) b := ⟨Empty,isEmptyElim,isEmptyElim,
      isEmptyElim,isEmptyElim,fun t ht => by
        simp [ray,show ¬r ≤ t from fun he => h (he.trans ht.2)]⟩
    exact ⟨e,by change (∑ i : Empty, |e.w i| * rho (e.l i)) ≤ rho r
                simpa using rho_nonneg r⟩

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Decomposition of a shifted floor into its positive jumps.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def stair (c u x : ℝ) : ℝ := ⌊c*x+u⌋₊
def jump (c u : ℝ) (n : ℕ) := (n-u)/c

lemma jump_pos (hc : 0 < c) (hu : u < 1) (hn : 0 < n) :
    0 < jump c u n := div_pos (sub_pos.mpr (hu.trans_le (by exact_mod_cast hn))) hc

lemma jump_le (hc : 0 < c) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    jump c u n ≤ t ↔ n ≤ ⌊c*t+u⌋₊ := by
  rw [jump,div_le_iff₀ hc,Nat.le_floor_iff (by positivity),mul_comm t,sub_le_iff_le_add]

lemma stair_eq (hc : 0 < c) (hu : 0 ≤ u) (ht : 0 ≤ t) (htb : t ≤ b) :
    stair c u t = ∑ n ∈ Ioc 0 ⌊c*b+u⌋₊, ray (jump c u n) t := by
  simp only [ray,jump_le hc hu ht,← sum_filter]
  have hf : (Ioc 0 ⌊c*b+u⌋₊).filter (fun n => n ≤ ⌊c*t+u⌋₊) = Ioc 0 ⌊c*t+u⌋₊ := by
    have he := Nat.floor_mono (show c*t+u ≤ c*b+u from by gcongr)
    ext n
    simp only [mem_filter,mem_Ioc]
    omega
  rw [hf,stair,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul,mul_one]

def stair_expansion (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1) (hb : 0 < b) :
    Expansion (stair c u) b where
  I := ↥(Ioc 0 ⌊c*b+u⌋₊)
  l := fun i => jump c u i.val
  w := fun _ => 1
  pos := fun i => jump_pos hc hu.2 (mem_Ioc.mp i.property).1
  le := fun i => (jump_le hc hu.1 hb.le).mpr (mem_Ioc.mp i.property).2
  law := by
    intro t ht
    rw [stair_eq hc hu.1 ht.1.le ht.2]
    simp only [one_mul]
    exact (Finset.sum_coe_sort _ (fun n => ray (jump c u n) t)).symm

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Integrating a finite sum of jumps against a locally integrable function.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma ii_of_sum {I : Type} {p : I → ℝ → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, IntervalIntegrable (p i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, p i t) volume a b :=
  (IntervalIntegrable.sum s h).congr (fun _ _ => Finset.sum_apply ..)

lemma Expansion.ii (e : Expansion g b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => g t * f t) volume a b := by
  have h (i : e.I) : IntervalIntegrable (fun t => e.w i * (ray (e.l i) t * f t))
      volume a b := (ray_int hf _).const_mul _
  refine (ii_of_sum (s:=univ) (fun i _ => h i)).congr ?_
  rw [Set.uIoc_of_le hab]
  intro x hx
  simp only [e.law x ⟨ha.trans_lt hx.1,hx.2⟩,sum_mul,mul_assoc]

lemma Expansion.integral (e : Expansion g b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, g t * f t) =
      ∑ i, e.w i * ∫ t in max a (e.l i)..b, f t := by
  have h (i : e.I) : IntervalIntegrable (fun t => e.w i * (ray (e.l i) t * f t))
      volume a b := (ray_int hf _).const_mul _
  calc
    _ = ∫ t in a..b, ∑ i, e.w i * (ray (e.l i) t * f t) := by
      refine int_congr hab fun x hx => ?_
      simp only [e.law x ⟨ha.trans_lt hx.1,hx.2⟩,sum_mul,mul_assoc]
    _ = _ := by
      rw [integral_finsetSum (fun i _ => h i)]
      refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul,ray_integral f hab (e.le i)]

lemma Variation.ii (hg : Variation g) (ha : 0 < a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => g t * f t) volume a b := by
  obtain ⟨_,_,h⟩ := hg
  obtain ⟨e,_⟩ := h b (ha.trans_le hab)
  exact e.ii ha.le hab hf

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform weighted variation of shifted floor functions.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma jump_rho (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1) (hn : 0 < n) :
    rho (jump c u n) ≤ rho ((1-u)/c) * (1 / (n:ℝ)^2) := by
  have he : 0 < (1-u)/c := div_pos (sub_pos.mpr hu.2) hc
  have hl : (1-u)/c * n ≤ jump c u n := by
    rw [jump,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [hu.1]
  refine (rho_anti (by positivity) hl).trans_eq ?_
  simp [rho,mul_pow,mul_comm]

lemma stair_var (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    Variation (stair c u) := by
  let d := fun n : ℕ => rho ((1-u)/c) * (1 / (n:ℝ)^2)
  have hs : Summable d := (summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left _
  have hd (n : ℕ) : 0 ≤ d n := mul_nonneg (rho_nonneg _) (by positivity)
  refine ⟨∑' n, d n,tsum_nonneg hd,fun b hb => ⟨stair_expansion hc hu hb,?_⟩⟩
  let s := Ioc 0 ⌊c*b+u⌋₊
  change (∑ n : ↥s, |(1:ℝ)| * rho (jump c u n.val)) ≤ _
  simp only [abs_one,one_mul]
  rw [Finset.sum_coe_sort s (fun n => rho (jump c u n))]
  exact (sum_le_sum fun _ hn => jump_rho hc hu (mem_Ioc.mp hn).1).trans
    (hs.sum_le_tsum s (fun i _ => hd i))

def digit (u v a t : ℝ) :=
  stair (u+v) a t - stair u a t - stair v 0 t

lemma digit_var (hu : 0 < u) (hv : 0 < v) (ha : a ∈ Set.Ico (0:ℝ) 1) :
    Variation (digit u v a) :=
  ((stair_var (add_pos hu hv) ha).sub (stair_var hu ha)).sub
    (stair_var hv ⟨le_rfl,zero_lt_one⟩)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Testing the integrated kernel formula against an arbitrary step expansion.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def against (g f : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, g t * (f t * rho t)

lemma Variation.series (hg : Variation g) (hc : 0 < c) (u : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    HasSum (fun n => against g (atom c u n) a b)
      (against g (fun t => kernel (c*t+u)) a b) := by
  obtain ⟨_,_,h⟩ := hg
  obtain ⟨e,_⟩ := h b (ha.trans_le hab)
  have hi (n : ℕ) := weighted_int ha hab (atom_piece hc u a b n).ii
  have hj := weighted_int ha hab (kernel_scaled hc.ne' u a b).ii
  simp only [against,e.integral ha.le hab (hi _),e.integral ha.le hab hj]
  exact hasSum_sum (fun i _ =>
    (integrated hc u (lt_max_of_lt_left ha) (max_le hab (e.le i))).mul_left (e.w i))

lemma Variation.bound (hg : Variation g) (hc : 0 < c) (u : ℝ) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ n a b, 0 < a → a ≤ b →
      |against g (atom c u n) a b| ≤ d n := by
  obtain ⟨C,_,h⟩ := hg
  refine ⟨fun n => C*(coeff n/c),(coeff_summable.div_const c).mul_left C,?_⟩
  intro n a b ha hab
  obtain ⟨e,he⟩ := h b (ha.trans_le hab)
  have hn := div_nonneg (coeff_nonneg n) hc.le
  rw [against,e.integral ha.le hab (weighted_int ha hab (atom_piece hc u a b n).ii)]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hn)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hl : 0 < max a (e.l i) := lt_max_of_lt_left ha
  refine (weighted_atom_bound hc hl (max_le hab (e.le i)) u n).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (rho_anti (e.pos i) (le_max_right ..)) hn

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Binary carries and compact test intervals.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
structure Test (g : ℝ → ℝ) : Prop where
  var : Variation g
  bound : ∀ t : ℝ, 0 < t → |g t| ≤ 1

lemma digit_binary (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    digit u v a t = 0 ∨ digit u v a t = 1 := by
  let x := u*t+a
  let y := v*t
  have hx : 0 ≤ x := by unfold x;positivity
  have hy : 0 ≤ y := by unfold y;positivity
  have h1 : ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊x+y⌋₊ := by
    rw [Nat.le_floor_iff (by positivity),Nat.cast_add]
    exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)
  have h2 : ⌊x+y⌋₊ < ⌊x⌋₊ + ⌊y⌋₊ + 2 := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith [Nat.lt_floor_add_one x,Nat.lt_floor_add_one y]
  have he : ⌊x+y⌋₊ = ⌊x⌋₊+⌊y⌋₊ ∨ ⌊x+y⌋₊ = ⌊x⌋₊+⌊y⌋₊+1 := by omega
  rw [digit,stair,stair,stair,add_zero,show (u+v)*t+a=x+y by unfold x y;ring]
  rcases he with h|h
  · left; rw [h];push_cast;unfold x y;ring
  · right; rw [h];push_cast;unfold x y;ring

lemma test_digit (hu : 0 < u) (hv : 0 < v) (ha : a ∈ Set.Ico (0:ℝ) 1) :
    Test (digit u v a) := by
  refine ⟨digit_var hu hv ha,fun t ht => ?_⟩
  rcases digit_binary hu hv ha.1 ht.le with h|h <;> simp [h]

def block (a b t : ℝ) := ray a t - ray b t

lemma test_block (ha : 0 < a) (hb : 0 < b) : Test (block a b) := by
  refine ⟨(ray_var ha).sub (ray_var hb),fun t _ => ?_⟩
  unfold block ray
  split_ifs <;> norm_num

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
A weak error tested by bounded functions with controlled jumps.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
structure Weak (p : ℝ → ℝ → ℝ) : Prop where
  ii : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → IntervalIntegrable (p b) volume a b
  lim : ∀ ⦃g : ℝ → ℝ⦄, Test g → ∀ ⦃a : ℝ⦄, 0 < a →
    Tendsto (fun b => against g (p b) a b) atTop (𝓝 0)

lemma against_sub (hg : Test g) (ha : 0 < a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hF : IntervalIntegrable F volume a b) :
    against g (fun t => f t - F t) a b = against g f a b - against g F a b := by
  simp only [against,sub_mul,mul_sub]
  exact intervalIntegral.integral_sub (hg.var.ii ha hab (weighted_int ha hab hf))
    (hg.var.ii ha hab (weighted_int ha hab hF))

variable {p q : ℝ → ℝ → ℝ}
lemma Weak.sub (hp : Weak p) (hq : Weak q) : Weak (fun b t => p b t - q b t) where
  ii {a b} ha hab := (hp.ii ha hab).sub (hq.ii ha hab)
  lim {g} hg {a} ha := by
    have h := (hp.lim hg ha).sub (hq.lim hg ha)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop a] with b hb
    exact (against_sub hg ha hb (hp.ii ha hb) (hq.ii ha hb)).symm

lemma Weak.smul (hp : Weak p) (c : ℝ) : Weak (fun b t => c*p b t) where
  ii {a b} ha hab := (hp.ii ha hab).const_mul c
  lim {g} hg {a} ha := by
    have h := (hp.lim hg ha).const_mul c
    rw [mul_zero] at h
    refine h.congr (fun b => ?_)
    unfold against
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun _ _ => by ring)

lemma Weak.add (hp : Weak p) (hq : Weak q) : Weak (fun b t => p b t + q b t) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using hp.sub (hq.smul (-1))

lemma Weak.congr (hp : Weak p) (he : ∀ a b, 0 < a → a ≤ b →
    (p b) =ᵐ[volume.restrict (Ι a b)] q b) : Weak q where
  ii {a b} ha hab := (hp.ii ha hab).congr_ae (he a b ha hab)
  lim {g} hg {a} ha := by
    refine (hp.lim hg ha).congr' ?_
    filter_upwards [eventually_ge_atTop a] with b hb
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [he a b ha hb] with t ht
    simp only [ht]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Change of variables for the reciprocal square measure.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma div_smooth (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    ContinuousOn (fun x : ℝ => c/x) [[a,b]] := by
  rw [Set.uIcc_of_le hab]
  exact continuousOn_const.div continuous_id'.continuousOn
    (fun _ h => (ha.trans_le h.1).ne')

lemma div_deriv (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt (fun t => c/t) (-c*rho x) x := by
  rw [min_eq_left hab,max_eq_right hab]
  intro x hx
  have h := (hasDerivAt_const x c).div (hasDerivAt_id' x) (ha.trans hx.1).ne'
  simpa only [zero_mul,mul_one,zero_sub,div_eq_mul_inv,rho] using! h

lemma div_neg (hc : 0 < c) (a b : ℝ) :
    ∀ x ∈ Set.Ioo (min a b) (max a b), -c*rho x ≤ 0 :=
  fun x _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (rho_nonneg x)

lemma reciprocal (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ t in a..b, f (c/t)*rho t) = (∫ x in c/b..c/a, f x)/c := by
  have h := integral_comp_mul_deriv_of_deriv_nonpos (g:=f)
    (div_smooth ha hab c) (div_deriv ha hab c) (div_neg hc a b)
  rw [integral_symm (a:=c/a),← h,eq_div_iff hc.ne',
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Function.comp_apply]
  ring

lemma reciprocal_int (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hf : IntervalIntegrable f volume (c/b) (c/a)) :
    IntervalIntegrable (fun t => f (c/t)) volume a b := by
  have h := (integrable_comp_mul_deriv_iff_of_deriv_nonpos (g:=f)
    (div_smooth ha hab c) (div_deriv ha hab c) (div_neg hc a b)).mpr hf.symm
  refine (h.mul_continuousOn
    (show Continuous (fun x : ℝ => x^2 / (-c)) by fun_prop).continuousOn).congr ?_
  rw [Set.uIoc_of_le hab]
  intro x hx
  have hp := ha.trans hx.1
  simp only [Function.comp_apply,rho]
  field_simp

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Vanishing of continuous Cesàro averages with locally integrable input.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
structure Fades (f : ℝ → ℝ) : Prop where
  ii : ∀ ⦃a b⦄, 1 ≤ a → a ≤ b → IntervalIntegrable f volume a b
  lim : Tendsto f atTop (𝓝 0)

lemma Fades.avg (hf : Fades f) : Tendsto
    (fun x : ℝ => (∫ t in (1:ℝ)..x, f t)/x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/2 := by positivity
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and (Metric.tendsto_nhds.mp hf.lim _ he))
  have ha' := (ha a le_rfl).1
  have ha0 : 0 < a := by linarith
  have hd := (tendsto_const_nhds (x:=∫ t in (1:ℝ)..a, f t)).div_atTop
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  filter_upwards [eventually_ge_atTop a,Metric.tendsto_nhds.mp hd _ he] with x hx h1
  have hx' := ha0.trans_le hx
  have h2 : |∫ t in a..x, f t| ≤ ε/2*x := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε/2) ?_).trans ?_
    · rw [Set.uIoc_of_le hx]
      intro y hy
      simpa only [dist_zero_right] using ((ha y hy.1.le).2).le
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ ha0.le) he.le
  rw [Real.dist_eq,sub_zero] at h1 ⊢
  rw [← integral_add_adjacent_intervals (hf.ii le_rfl ha') (hf.ii ha' hx),add_div]
  apply (abs_add_le ..).trans_lt
  have he' : |(∫ t in a..x, f t)/x| ≤ ε/2 := by
    rw [abs_div,abs_of_pos hx',div_le_iff₀ hx']
    exact h2
  change |(∫ t in (1:ℝ)..a, f t)/x| < _ at h1
  linarith

lemma Fades.abs (hf : Fades f) : Fades (fun x => |f x|) where
  ii {_ _} ha hab := (hf.ii ha hab).abs
  lim := by simpa only [abs_zero] using hf.lim.abs

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform digamma estimate from the recurrence and convexity.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma lg_diff (hx : 0 < x) : DifferentiableAt ℝ lg x := by
  exact (differentiableAt_Gamma (s:=x) (fun m => by
    linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))])).log (Gamma_pos_of_pos hx).ne'

lemma lg_shift_deriv (hx : 0 < x) :
    deriv lg (x+1) = deriv lg x + 1/x := by
  have he : (fun y => lg (y+1)) =ᶠ[𝓝 x] fun y => lg y + log y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact lg_step hy
  have h1 := ((lg_diff (x:=x+1) (by linarith)).hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const 1))
  rw [mul_one] at h1
  exact h1.unique (he.hasDerivAt_iff.mpr ((lg_diff hx).hasDerivAt.add
    ((hasDerivAt_id' x).log hx.ne')))

lemma lg_slope (hx : 0 < x) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    |deriv lg (x+d) - log x| ≤ 1/x := by
  have cv : ConvexOn ℝ (Set.Ioi 0) lg := convexOn_log_Gamma
  have hm := cv.monotoneOn_deriv (fun _ h => lg_diff h)
  have hx1 : 0 < x+1 := by linarith
  have hxd : 0 < x+d := by linarith [hd.1]
  have hlo := hm (show x ∈ Set.Ioi (0:ℝ) from hx) (show x+d ∈ Set.Ioi (0:ℝ) from hxd) (le_add_of_nonneg_right hd.1)
  have hup := hm (show x+d ∈ Set.Ioi (0:ℝ) from hxd) (show x+1 ∈ Set.Ioi (0:ℝ) from hx1) (by linarith [hd.2])
  have he : slope lg x (x+1) = log x := by
    rw [slope_def_field,lg_step hx]
    ring
  have h1 := (cv.deriv_le_slope (show x ∈ Set.Ioi (0:ℝ) from hx) (show x+1 ∈ Set.Ioi (0:ℝ) from hx1) (by linarith) (lg_diff hx)).trans_eq he
  have h2 := he.symm.trans_le (cv.slope_le_deriv (show x ∈ Set.Ioi (0:ℝ) from hx) (show x+1 ∈ Set.Ioi (0:ℝ) from hx1) (by linarith) (lg_diff hx1))
  rw [abs_le]
  constructor <;> linarith [lg_shift_deriv hx]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
A logarithmic bound for the finite gamma difference at the far endpoint.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def entropy (x : ℝ) := x*log x-x

lemma entropy_deriv (hx : 0 < x) : HasDerivAt entropy (log x) x := by
  have he := ((hasDerivAt_id' x).mul (hasDerivAt_log hx.ne')).sub (hasDerivAt_id' x)
  rw [one_mul,mul_inv_cancel₀ hx.ne',add_sub_cancel_right] at he
  exact he

def remainder (d x : ℝ) := lg (x+d) - entropy x

lemma rem_deriv (hx : 0 < x) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (remainder d) (deriv lg (x+d) - log x) x := by
  have h := (lg_diff (add_pos_of_pos_of_nonneg hx hd.1)).hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const d)
  rw [mul_one] at h
  exact h.sub (entropy_deriv hx)

lemma mono_aux {f : ℝ → ℝ} (hd : ∀ x : ℝ, 0 < x →
    ∃ y : ℝ, HasDerivAt f y x ∧ 0 ≤ y) : MonotoneOn f (Set.Ioi 0) := by
  have hp : DifferentiableOn ℝ f (Set.Ioi 0) :=
    fun x hx => (hd x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hp.continuousOn ?_ ?_
  · rwa [isOpen_Ioi.interior_eq]
  · rw [isOpen_Ioi.interior_eq]
    intro x hx
    obtain ⟨_,h,h'⟩ := hd x hx
    rwa [h.deriv]

lemma rem_diff_le (hx : 0 < x) (hxy : x ≤ y) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    |remainder d y - remainder d x| ≤ log y - log x := by
  have h₁ : MonotoneOn (fun z => log z + remainder d z) (Set.Ioi 0) := by
    apply mono_aux
    intro z hz
    refine ⟨_,(hasDerivAt_log hz.ne').add (rem_deriv hz hd),?_⟩
    linarith only [(abs_le.mp (lg_slope hz hd)).1,one_div z]
  have h₂ : MonotoneOn (fun z => log z - remainder d z) (Set.Ioi 0) := by
    apply mono_aux
    intro z hz
    refine ⟨_,(hasDerivAt_log hz.ne').sub (rem_deriv hz hd),?_⟩
    linarith only [(abs_le.mp (lg_slope hz hd)).2,one_div z]
  rw [abs_le]
  have hy := hx.trans_le hxy
  constructor <;> linarith only [h₁ hx hy hxy,h₂ hx hy hxy]

lemma rem_bound (hx : 0 < x) (hy : 0 < y) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    |remainder d y - remainder d x| ≤ |log (y/x)| := by
  rw [log_div hy.ne' hx.ne']
  rcases le_total x y with h|h
  · exact (rem_diff_le hx h hd).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm (log y)]
    exact (rem_diff_le hy h hd).trans (le_abs_self _)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The endpoint remainder for each sign, uniformly up to the cut.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def slack (c u b : ℝ) := stair c u b + 1 - (c*b+u)

lemma slack_range (hc : 0 < c) (hb : 0 < b) (hu : 0 ≤ u) :
    slack c u b ∈ Set.Icc (0:ℝ) 1 := by
  rw [slack,stair]
  constructor
  · exact sub_nonneg.mpr (Nat.lt_floor_add_one _).le
  · linarith only [Nat.floor_le (show 0 ≤ c*b+u by positivity)]

def defectJ (c u b t : ℝ) :=
  lg (stair c u b+1-(u+c*t)) - lg (stair c u b+1-u) -
    (entropy (c*(b-t))-entropy (c*b))

lemma defect_bound (hc : 0 < c) (hb : 0 < b) (hu : 0 ≤ u) (ht : t < b) :
    |defectJ c u b t| ≤ |log (1-t/b)| := by
  have h := rem_bound (mul_pos hc hb) (mul_pos hc (sub_pos.mpr ht)) (slack_range hc hb hu)
  rw [mul_div_mul_left _ _ hc.ne',sub_div,div_self hb.ne',remainder,remainder,slack,
    show c*(b-t)+(stair c u b+1-(c*b+u)) = stair c u b+1-(u+c*t) by ring,
    show c*b+(stair c u b+1-(c*b+u))=stair c u b+1-u by ring] at h
  convert h using 2
  unfold defectJ
  ring

lemma defect_other (hc : 0 < c) (hb : 0 < b) (hu : 0 ≤ u) (ht : 0 < t) :
    |defectJ c u b (-t)| ≤ |log (1+t/b)| := by
  simpa only [neg_div,sub_neg_eq_add] using defect_bound hc hb hu
    (by linarith : -t < b)

lemma entropy_scale (hc : 0 < c) (hx : 0 < x) :
    entropy (c*x) = c*entropy x + c*x*log c := by
  rw [entropy,entropy,log_mul hc.ne' hx.ne']
  ring

end OrderTriple.Carry
end
