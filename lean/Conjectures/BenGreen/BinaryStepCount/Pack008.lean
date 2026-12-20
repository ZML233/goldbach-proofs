import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/GaussianFrequency.lean
section
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory
namespace Green17

noncomputable def smoothPhase (t θ : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)

theorem smoothPhase_norm (t θ : ℝ) : ‖smoothPhase t θ‖ = 1 := by
  unfold smoothPhase
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

theorem smoothPhase_add (s t θ : ℝ) :
    smoothPhase (s+t) θ = smoothPhase s θ * smoothPhase t θ := by
  unfold smoothPhase
  rw [Complex.ofReal_add, add_mul, add_mul, Complex.exp_add]

theorem smoothPhase_integrable (v : ℝ≥0) (t : ℝ) :
    Integrable (smoothPhase t) (gaussianReal 0 v) := by
  refine (integrable_const (1 : ℝ)).mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold smoothPhase
    fun_prop
  · exact Filter.Eventually.of_forall fun θ => by simp [smoothPhase_norm]

 
theorem integral_smoothPhase (η : ℝ≥0) (t : ℝ) :
    (∫ θ, smoothPhase t θ ∂(gaussianReal 0 (2*η))) =
      (Real.exp (-(η : ℝ)*t^2) : ℂ) := by
  change (∫ θ : ℝ, Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) ∂_) = _
  rw [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_zero, mul_zero]
  ring

 
theorem integral_sum_smoothPhase {Z : Type*} [Fintype Z]
    (η : ℝ≥0) (c : Z → ℂ) (t : Z → ℝ) :
    (∫ θ, (∑ z, c z * smoothPhase (t z) θ) ∂(gaussianReal 0 (2*η))) =
      ∑ z, c z * (Real.exp (-(η : ℝ)*(t z)^2) : ℂ) := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro z _
    rw [integral_const_mul, integral_smoothPhase]
  · intro z _
    exact (smoothPhase_integrable (2*η) (t z)).const_mul _

 
theorem exists_frequency_of_damped_gt {Z : Type*} [Fintype Z]
    (η : ℝ≥0) (c : Z → ℂ) (t : Z → ℝ) (δ : ℝ)
    (hδ : δ < ‖∑ z, c z * (Real.exp (-(η : ℝ)*(t z)^2) : ℂ)‖) :
    ∃ θ : ℝ, δ < ‖∑ z, c z * smoothPhase (t z) θ‖ := by
  by_contra h
  push Not at h
  have hh := norm_integral_le_of_norm_le_const
    (μ := gaussianReal 0 (2*η)) (Filter.Eventually.of_forall h)
  rw [integral_sum_smoothPhase] at hh
  have hmass : (gaussianReal 0 (2*η)).real Set.univ = 1 := by simp
  rw [hmass, mul_one] at hh
  exact not_le_of_gt hδ hh

 
theorem gaussian_smoothedAmplitude (η : ℝ) (hη : 0 < η) (t : ℝ) :
    Real.exp t * Real.exp (-η*t^2) =
      Real.exp (1 / (4*η)) * Real.exp (-η*(t-1/(2*η))^2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

 
theorem exists_frequency_of_logGaussian_gt {Z : Type*} [Fintype Z]
    (η : ℝ≥0) (hη : 0 < (η : ℝ)) (c : Z → ℂ) (t : Z → ℝ) (δ : ℝ)
    (h : δ * Real.exp (1/(4*(η : ℝ))) <
      ‖∑ z, c z * ((Real.exp (t z) * Real.exp (-(η : ℝ)*(t z)^2) : ℝ) : ℂ)‖) :
    ∃ θ : ℝ, δ < ‖∑ z, c z * smoothPhase (t z) θ‖ := by
  let K := Real.exp (1/(4*(η : ℝ)))
  let a := 1/(2*(η : ℝ))
  have hK : 0 < K := Real.exp_pos _
  have hscaled :
      (∑ z, c z * ((Real.exp (t z) * Real.exp (-(η : ℝ)*(t z)^2) : ℝ) : ℂ)) =
        (K : ℂ) * ∑ z, c z * (Real.exp (-(η : ℝ)*(t z-a)^2) : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [gaussian_smoothedAmplitude _ hη]
    change c z * ((K * Real.exp (-(η : ℝ)*(t z-a)^2) : ℝ) : ℂ) = _
    simp only [Complex.ofReal_mul]
    ring
  rw [hscaled, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK] at h
  obtain ⟨θ,hθ⟩ := exists_frequency_of_damped_gt η c (fun z => t z-a) δ
    ((mul_lt_mul_iff_right₀ hK).mp (by simpa only [mul_comm K] using h))
  refine ⟨θ,?_⟩
  have hshift :
      (∑ z, c z * smoothPhase (t z-a) θ) =
        smoothPhase (-a) θ * ∑ z, c z * smoothPhase (t z) θ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [sub_eq_add_neg, smoothPhase_add]
    ring
  rw [hshift, norm_mul, smoothPhase_norm, one_mul] at hθ
  exact hθ

 
theorem smoothPhase_sum {I : Type*} (m : Finset I) (t : I → ℝ) (θ : ℝ) :
    smoothPhase (∑ i ∈ m, t i) θ = ∏ i ∈ m, smoothPhase (t i) θ := by
  classical
  induction m using Finset.induction_on with
  | empty => simp [smoothPhase]
  | insert i m hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, smoothPhase_add, ih]

 
theorem prod_logGaussianPhase {I : Type*} [Fintype I] (r : I → ℝ) (u : I → ℂ)
    (hr : ∀ i, 0 ≤ r i) (θ : ℝ) :
    (∏ i, if 0 < r i then u i * smoothPhase (Real.log (r i)) θ else 0) =
      if 0 < ∏ i, r i then (∏ i, u i) * smoothPhase (Real.log (∏ i, r i)) θ else 0 := by
  classical
  by_cases h : ∀ i, 0 < r i
  · rw [ite_eq_left (Finset.prod_pos fun i _ => h i), Real.log_prod (fun i _ => (h i).ne'),
      smoothPhase_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => ite_eq_left (h i))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hzero : r i = 0 := le_antisymm hi (hr i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero]),
      Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp

 
theorem smoothedProductAmplitude_eq_integral {I : Type*} [Fintype I]
    (η : ℝ≥0) (hη : 0 < (η : ℝ)) (r : I → ℝ) (u : I → ℂ) (hr : ∀ i, 0 ≤ r i) :
    (∏ i, u i) * (((∏ i, r i) * Real.exp (-(η : ℝ)*(Real.log (∏ i, r i))^2) : ℝ) : ℂ) =
      (Real.exp (1/(4*(η : ℝ))) : ℂ) *
      ∫ θ, smoothPhase (-(1/(2*(η : ℝ)))) θ *
        (∏ i, if 0 < r i then u i * smoothPhase (Real.log (r i)) θ else 0) ∂(gaussianReal 0 (2*η)) := by
  simp_rw [prod_logGaussianPhase r u hr]
  let R := ∏ i, r i
  by_cases hR : 0 < R
  · have hR' : 0 < ∏ i, r i := hR
    simp only [ite_eq_left hR']
    have hshift (θ : ℝ) :
        smoothPhase (-(1/(2*(η : ℝ)))) θ *
          ((∏ i, u i) * smoothPhase (Real.log R) θ) =
        (∏ i, u i) * smoothPhase (Real.log R-1/(2*(η : ℝ))) θ := by
      rw [sub_eq_add_neg, smoothPhase_add]
      ring
    change (∏ i, u i) * ((R * Real.exp (-(η : ℝ)*(Real.log R)^2) : ℝ) : ℂ) = _
    dsimp [R] at hshift
    simp_rw [hshift]
    rw [integral_const_mul, integral_smoothPhase]
    have hs := gaussian_smoothedAmplitude (η : ℝ) hη (Real.log R)
    rw [Real.exp_log hR] at hs
    rw [hs, Complex.ofReal_mul]
    ring
  · have hzero : R = 0 := le_antisymm (le_of_not_gt hR) (Finset.prod_nonneg fun i _ => hr i)
    change (∏ i, u i) * ((R * Real.exp (-(η : ℝ)*(Real.log R)^2) : ℝ) : ℂ) = _
    simp [hzero, show (∏ i, r i) = 0 from hzero]

end Green17
end

-- Green17/PhaseL2Transfer.lean
section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Green17

theorem smoothPhase_sub_norm_le (t x y : ℝ) :
    ‖smoothPhase t x - smoothPhase t y‖ ≤ ‖t‖ * ‖x - y‖ := by
  have h : smoothPhase t x = smoothPhase t (x-y) * smoothPhase t y := by
    unfold smoothPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← sub_one_mul, norm_mul, smoothPhase_norm, mul_one, ← norm_mul]
  unfold smoothPhase
  rw [← Complex.ofReal_mul, mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem lp2_integral_norm_le (f : Ω →₂[μ] ℝ) : (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have hf := Lp.memLp f
  rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable, Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2))

theorem integrable_smoothPhase_comp {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (t : ℝ) :
    Integrable (fun x => smoothPhase t (f x)) μ := by
  refine (integrable_const (1:ℝ)).mono ?_ (.of_forall fun x => by rw [smoothPhase_norm]; norm_num)
  have h : Continuous (smoothPhase t) := by unfold smoothPhase; fun_prop
  exact h.comp_aestronglyMeasurable hf

theorem norm_integral_smoothPhase_sub_le (t : ℝ) (f g : Ω →₂[μ] ℝ) :
    ‖(∫ x, smoothPhase t (f x) ∂μ) - (∫ x, smoothPhase t (g x) ∂μ)‖ ≤ ‖t‖ * ‖f-g‖ := by
  rw [← integral_sub (integrable_smoothPhase_comp (Lp.aestronglyMeasurable f) t)
    (integrable_smoothPhase_comp (Lp.aestronglyMeasurable g) t)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, ‖t‖ * ‖(f-g) x‖ ∂μ := by
      refine integral_mono_ae
        ((integrable_smoothPhase_comp (Lp.aestronglyMeasurable f) t).sub
          (integrable_smoothPhase_comp (Lp.aestronglyMeasurable g) t)).norm
        (((Lp.memLp (f-g)).integrable (by norm_num)).norm.const_mul ‖t‖) ?_
      filter_upwards [Lp.coeFn_sub f g] with x hx
      rw [hx]
      exact smoothPhase_sub_norm_le t _ _
    _ = ‖t‖ * (∫ x, ‖(f-g) x‖ ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (lp2_integral_norm_le (f-g)) (norm_nonneg _)

end Green17
end

-- Green17/ScalarHybrid.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17

noncomputable def phaseTaylor2 (x : ℝ) : ℂ :=
  1 + Complex.I * (x : ℂ) - (x : ℂ)^2 / 2

theorem phaseTaylor2_remainder (x : ℝ) :
    ‖smoothPhase 1 x - phaseTaylor2 x‖ ≤ 4 * |x|^3 := by
  by_cases hs : |x| ≤ 1
  · let z : ℂ := (x : ℂ) * Complex.I
    have hn : ‖z‖ = |x| := by simp [z, Complex.norm_real]
    have ht := Complex.exp_bound (x := z) (hn := (by decide : 0 < (3 : Nat))) (by rwa [hn])
    have hpoly : (∑ m ∈ Finset.range 3, z^m / m.factorial) = phaseTaylor2 x := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Nat.cast_one, pow_zero, div_one, zero_add, pow_one]
      unfold phaseTaylor2 z
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hpoly, hn] at ht
    change ‖Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I) - phaseTaylor2 x‖ ≤ _
    simp only [Complex.ofReal_one, one_mul]
    apply ht.trans
    rw [mul_comm 4]
    gcongr
    norm_num [Nat.factorial]
  · have h1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hs)
    have h0 : 0 ≤ |x| := abs_nonneg x
    have he : ‖smoothPhase 1 x‖ = 1 := smoothPhase_norm _ _
    have hI : ‖Complex.I * (x : ℂ)‖ = |x| := by simp [Complex.norm_real]
    have hx : ‖(x : ℂ)^2 / 2‖ = |x|^2 / 2 := by
      simp [norm_pow, Complex.norm_real]
    have hp : ‖phaseTaylor2 x‖ ≤ (1 + |x|) + |x|^2 / 2 := by
      unfold phaseTaylor2
      refine (norm_sub_le _ _).trans ?_
      rw [hx]
      gcongr
      simpa only [norm_one, hI] using norm_add_le (1 : ℂ) (Complex.I * (x : ℂ))
    calc
      _ ≤ ‖smoothPhase 1 x‖ + ‖phaseTaylor2 x‖ := norm_sub_le _ _
      _ ≤ 1 + ((1 + |x|) + |x|^2 / 2) := by rw [he]; gcongr
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right h1 h0
        have hn := mul_le_mul_of_nonneg_right h1 (sq_nonneg |x|)
        nlinarith only [h1, hm, hn]

theorem smoothPhase_comp_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : AEStronglyMeasurable V μ) (t : ℝ) :
    Integrable (fun z => smoothPhase t (V z)) μ := by
  refine (integrable_const (1 : ℝ)).mono ?_ ?_
  · have h : Continuous (smoothPhase t) := by unfold smoothPhase; fun_prop
    exact h.comp_aestronglyMeasurable hV
  · exact Filter.Eventually.of_forall fun z => by simp [smoothPhase_norm]

theorem phaseTaylor2_comp_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ) :
    Integrable (fun z => phaseTaylor2 (V z)) μ := by
  have h0 : Integrable (fun _ : X => (1 : ℂ)) μ := integrable_const _
  have h1 : Integrable (fun z => Complex.I * (V z : ℂ)) μ := hV.ofReal.const_mul _
  have h2 : Integrable (fun z => ((V z)^2 : ℝ) |> Complex.ofReal) μ := hV2.ofReal
  have ht := (h0.add h1).sub (h2.mul_const ((2 : ℂ)⁻¹))
  apply ht.congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [phaseTaylor2, Complex.ofReal_pow, div_eq_mul_inv, Pi.add_apply, Pi.sub_apply]

theorem integral_phaseTaylor2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ) :
    (∫ z, phaseTaylor2 (V z) ∂μ) =
      1 + Complex.I * (∫ z, V z ∂μ : ℝ) - (∫ z, (V z)^2 ∂μ : ℝ) / 2 := by
  have h0 : Integrable (fun _ : X => (1 : ℂ)) μ := integrable_const _
  have h1 : Integrable (fun z => Complex.I * (V z : ℂ)) μ := hV.ofReal.const_mul _
  have h2 : Integrable (fun z => ((V z)^2 : ℝ) |> Complex.ofReal) μ := hV2.ofReal
  simp only [phaseTaylor2, ← Complex.ofReal_pow, div_eq_mul_inv]
  have e := integral_sub (h0.add h1) (h2.mul_const ((2 : ℂ)⁻¹))
  have a := integral_add h0 h1
  simp only [Pi.add_apply] at e a
  rw [e, a, integral_const_mul, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_const]
  simp

theorem integrated_phaseTaylor2_remainder {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (V : X → ℝ) (hV : Integrable V μ)
    (hV2 : Integrable (fun z => (V z)^2) μ)
    (hV3 : Integrable (fun z => |V z|^3) μ) :
    ‖(∫ z, smoothPhase 1 (V z) ∂μ) - ∫ z, phaseTaylor2 (V z) ∂μ‖ ≤
      4 * ∫ z, |V z|^3 ∂μ := by
  have a := smoothPhase_comp_integrable V hV.aestronglyMeasurable 1
  have b := phaseTaylor2_comp_integrable V hV hV2
  rw [← integral_sub a b]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  exact integral_mono (a.sub b).norm (hV3.const_mul 4) (fun z => phaseTaylor2_remainder (V z))

 
theorem scalar_hybrid_replacement {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : ℝ) (V : X → ℝ) (W : Y → ℝ)
    (hv : Integrable V μ) (hw : Integrable W ν)
    (hv2 : Integrable (fun x => (V x)^2) μ) (hw2 : Integrable (fun x => (W x)^2) ν)
    (hv3 : Integrable (fun x => |V x|^3) μ) (hw3 : Integrable (fun x => |W x|^3) ν)
    (mom1 : (∫ x, V x ∂μ) = ∫ x, W x ∂ν)
    (mom2 : (∫ x, (V x)^2 ∂μ) = ∫ x, (W x)^2 ∂ν) :
    ‖(∫ x, smoothPhase 1 (A + V x) ∂μ) - ∫ x, smoothPhase 1 (A + W x) ∂ν‖ ≤
      4 * ((∫ x, |V x|^3 ∂μ) + ∫ x, |W x|^3 ∂ν) := by
  have shift (b : ℝ) : smoothPhase 1 (A+b) = smoothPhase 1 A * smoothPhase 1 b := by
    unfold smoothPhase
    rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
  simp only [shift, integral_const_mul, ← mul_sub, norm_mul, smoothPhase_norm, one_mul]
  have p : (∫ x, phaseTaylor2 (V x) ∂μ) = ∫ x, phaseTaylor2 (W x) ∂ν := by
    rw [integral_phaseTaylor2 V hv hv2, integral_phaseTaylor2 W hw hw2, mom1, mom2]
  have l := integrated_phaseTaylor2_remainder V hv hv2 hv3
  have r := integrated_phaseTaylor2_remainder W hw hw2 hw3
  let m := ∫ x, phaseTaylor2 (V x) ∂μ
  let v := ∫ x, smoothPhase 1 (V x) ∂μ
  let w := ∫ x, smoothPhase 1 (W x) ∂ν
  change ‖v - w‖ ≤ _
  have er : ‖m - w‖ ≤ 4 * ∫ x, |W x|^3 ∂ν := by
    change ‖(∫ x, phaseTaylor2 (V x) ∂μ) - w‖ ≤ _
    rw [p, norm_sub_rev]
    exact r
  calc
    _ = ‖(v - m) + (m - w)‖ := by congr 1; ring
    _ ≤ ‖v - m‖ + ‖m - w‖ := norm_add_le _ _
    _ ≤ _ := by linarith

theorem finite_hybrid_telescope (F : ℕ → ℂ) (Err : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, ‖F (j+1) - F j‖ ≤ Err j) :
    ‖F n - F 0‖ ≤ ∑ j ∈ Finset.range n, Err j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ]
    calc
      _ = ‖(F (n+1) - F n) + (F n - F 0)‖ := by congr 1; ring
      _ ≤ ‖F (n+1) - F n‖ + ‖F n - F 0‖ := norm_add_le _ _
      _ ≤ _ := by linarith [h n (Nat.lt_succ_self n)]

end Green17
end

-- Green17/ConditionalHybrid.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17

 
theorem conditional_scalar_hybrid_replacement
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure Z} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Z → ℝ) (V : Z → X → ℝ) (W : Z → Y → ℝ)
    (hv : ∀ z, Integrable (V z) μ) (hw : ∀ z, Integrable (W z) ν)
    (hv2 : ∀ z, Integrable (fun x => (V z x)^2) μ)
    (hw2 : ∀ z, Integrable (fun x => (W z x)^2) ν)
    (hv3 : ∀ z, Integrable (fun x => |V z x|^3) μ)
    (hw3 : ∀ z, Integrable (fun x => |W z x|^3) ν)
    (mom1 : ∀ᵐ z ∂ρ, (∫ x, V z x ∂μ) = ∫ x, W z x ∂ν)
    (mom2 : ∀ᵐ z ∂ρ, (∫ x, (V z x)^2 ∂μ) = ∫ x, (W z x)^2 ∂ν)
    (hleft : Integrable (fun z => ∫ x, smoothPhase 1 (A z + V z x) ∂μ) ρ)
    (hright : Integrable (fun z => ∫ x, smoothPhase 1 (A z + W z x) ∂ν) ρ)
    (hthirdleft : Integrable (fun z => ∫ x, |V z x|^3 ∂μ) ρ)
    (hthirdright : Integrable (fun z => ∫ x, |W z x|^3 ∂ν) ρ) :
    ‖(∫ z, ∫ x, smoothPhase 1 (A z + V z x) ∂μ ∂ρ) -
      ∫ z, ∫ x, smoothPhase 1 (A z + W z x) ∂ν ∂ρ‖ ≤
    4 * ((∫ z, ∫ x, |V z x|^3 ∂μ ∂ρ) + ∫ z, ∫ x, |W z x|^3 ∂ν ∂ρ) := by
  rw [← integral_sub hleft hright, ← integral_add hthirdleft hthirdright, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hleft.sub hright).norm
    ((hthirdleft.add hthirdright).const_mul 4) ?_)
  filter_upwards [mom1, mom2] with z a b
  exact scalar_hybrid_replacement (A z) (V z) (W z) (hv z) (hw z) (hv2 z) (hw2 z)
    (hv3 z) (hw3 z) a b

 
theorem finite_hybrid_telescope_influence (F : ℕ → ℂ) (I : ℕ → ℝ)
    (C δ : ℝ) (n : ℕ) (hC : 0 ≤ C) (hI : ∀ j < n, 0 ≤ I j ∧ I j ≤ δ)
    (h : ∀ j < n, ‖F (j+1) - F j‖ ≤ C * (I j * Real.sqrt (I j))) :
    ‖F n - F 0‖ ≤ (C * Real.sqrt δ) * ∑ j ∈ Finset.range n, I j := by
  refine (finite_hybrid_telescope F _ n h).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨ha,hb⟩ := hI j (Finset.mem_range.mp hj)
  have ht := Real.sqrt_le_sqrt hb
  calc
    _ ≤ C * (I j * Real.sqrt δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht ha) hC
    _ = _ := by ring

theorem linear_score_sq {D : Type*} [Fintype D] (a v : D → ℝ) :
    (∑ i, a i * v i)^2 = ∑ i, ∑ j, (a i * a j) * (v i * v j) := by
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl fun i _ => ?_
  apply Finset.sum_congr rfl fun j _ => ?_
  ring

 
theorem linear_score_moments_match
    {D X Y : Type*} [Fintype D] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    (a : D → ℝ) (V : D → X → ℝ) (W : D → Y → ℝ)
    (hv : ∀ i, Integrable (V i) μ) (hw : ∀ i, Integrable (W i) ν)
    (hvv : ∀ i j, Integrable (fun x => V i x * V j x) μ)
    (hww : ∀ i j, Integrable (fun x => W i x * W j x) ν)
    (m1 : ∀ i, (∫ x, V i x ∂μ) = ∫ x, W i x ∂ν)
    (m2 : ∀ i j, (∫ x, V i x * V j x ∂μ) = ∫ x, W i x * W j x ∂ν) :
    ((∫ x, (∑ i, a i * V i x) ∂μ) = ∫ x, (∑ i, a i * W i x) ∂ν) ∧
      ((∫ x, (∑ i, a i * V i x)^2 ∂μ) = ∫ x, (∑ i, a i * W i x)^2 ∂ν) := by
  constructor
  · rw [integral_finsetSum _ (fun i _ => (hv i).const_mul (a i)),
      integral_finsetSum _ (fun i _ => (hw i).const_mul (a i))]
    simp only [integral_const_mul, m1]
  · simp only [linear_score_sq]
    have lhs (i j : D) : Integrable (fun x => (a i * a j) * (V i x * V j x)) μ :=
      (hvv i j).const_mul _
    have rhs (i j : D) : Integrable (fun x => (a i * a j) * (W i x * W j x)) ν :=
      (hww i j).const_mul _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => lhs i j)),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => rhs i j))]
    apply Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => lhs i j), integral_finsetSum _ (fun j _ => rhs i j)]
    simp only [integral_const_mul, m2]

end Green17
end

-- Green17/OscillatoryTaylor.lean
section
open Set
open scoped BigOperators
namespace Green17

noncomputable def oscillatoryTaylor (n : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), y^k / (k.factorial : ℂ)

theorem iteratedDeriv_oscillator (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => Complex.exp ((x:ℂ)*c)) =
      fun x : ℝ => c^n * Complex.exp ((x:ℂ)*c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h₀ : HasDerivAt (fun y : ℝ => (y:ℂ)) (1:ℂ) x := by
      change HasDerivAt Complex.ofRealCLM (1:ℂ) x
      exact Complex.ofRealCLM.hasDerivAt
    have h := ((h₀.mul_const c).cexp).const_mul (c^n)
    rw [h.deriv,pow_succ]
    ring

theorem oscillatoryTaylor_bound_nonneg (n : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (c : ℂ) (hc : c.re = 0) (hn : ‖c‖ = 1) :
    ‖Complex.exp ((x:ℂ)*c) - oscillatoryTaylor n ((x:ℂ)*c)‖ ≤
      x^(n+1)/(n.factorial:ℝ) := by
  let f := fun y : ℝ => Complex.exp ((y:ℂ)*c)
  let S := Icc (0:ℝ) (x+1)
  have hx1 : 0 < x+1 := by linarith
  have hdiff : ContDiff ℝ ⊤ f := by
    change ContDiff ℝ ⊤ (fun y : ℝ => Complex.exp (Complex.ofRealCLM y*c))
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hi (k : ℕ) (y : ℝ) (hy : y ∈ S) :
      iteratedDerivWithin k f S y = c^k * f y := by
    have hd : ContDiff ℝ (k:ℕ) f := hdiff.of_le le_top
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx1)
      hd.contDiffAt hy]
    exact congrFun (iteratedDeriv_oscillator c k) y
  have hb (y : ℝ) (hy : y ∈ S) : ‖iteratedDerivWithin (n+1) f S y‖ ≤ 1 := by
    rw [hi _ _ hy, norm_mul, norm_pow, hn, one_pow, one_mul]
    dsimp [f]
    rw [Complex.norm_exp]
    simp [Complex.mul_re,hc]
  have hp : taylorWithinEval f n S 0 x = oscillatoryTaylor n ((x:ℂ)*c) := by
    unfold taylorWithinEval taylorWithin oscillatoryTaylor
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [PolynomialModule.comp_eval]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_zero,
      PolynomialModule.eval_single, taylorCoeffWithin]
    rw [hi _ _ (show (0:ℝ) ∈ S from ⟨le_rfl,hx1.le⟩)]
    simp [f,Complex.real_smul,mul_pow,div_eq_mul_inv]
    ring
  have hdn : ContDiff ℝ (n+1:ℕ) f := hdiff.of_le le_top
  have h := taylor_mean_remainder_bound (f := f) (C := 1) (n := n) (a := 0) (b := x+1)
    hdn.contDiffOn (show x ∈ S from ⟨hx,by linarith⟩) hb
  change ‖f x - taylorWithinEval f n S 0 x‖ ≤
    1 * (x-0)^(n+1)/(n.factorial:ℝ) at h
  rw [hp,one_mul,sub_zero] at h
  exact h

 
theorem oscillatoryTaylor_bound (n : ℕ) (x : ℝ) :
    ‖smoothPhase 1 x - oscillatoryTaylor n ((x:ℂ)*Complex.I)‖ ≤
      |x|^(n+1)/(n.factorial:ℝ) := by
  have hphase : smoothPhase 1 x = Complex.exp ((x:ℂ)*Complex.I) := by
    simp [smoothPhase]
  rw [hphase]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact oscillatoryTaylor_bound_nonneg n x hx Complex.I (by simp) (by simp)
  · have h := oscillatoryTaylor_bound_nonneg n (-x) (by linarith) (-Complex.I) (by simp) (by simp)
    have hz : ((-x : ℝ):ℂ) * (-Complex.I) = (x:ℂ)*Complex.I := by
      simp
    rw [hz] at h
    simpa only [abs_of_neg (lt_of_not_ge hx)] using h

end Green17
end

-- Green17/PhaseLimitFromMoments.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17

theorem oscillatoryTaylor_as_monomials (n : ℕ) (x : ℝ) :
    oscillatoryTaylor n ((x:ℂ)*Complex.I) =
      ∑ k ∈ Finset.range (n+1), (Complex.I^k/(k.factorial:ℂ)) * (x^k:ℝ) := by
  unfold oscillatoryTaylor
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, Complex.ofReal_pow]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem oscillatoryTaylor_integrable (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) :
    Integrable (fun x => oscillatoryTaylor n ((f x:ℂ)*Complex.I)) μ := by
  simp_rw [oscillatoryTaylor_as_monomials]
  exact integrable_finsetSum _ (fun k _ => (h k).ofReal.const_mul _)

set_option maxHeartbeats 1000000 in
theorem oscillatoryTaylor_integral (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) :
    (∫ x, oscillatoryTaylor n ((f x:ℂ)*Complex.I) ∂μ) =
      ∑ k ∈ Finset.range (n+1),
        (Complex.I^k/(k.factorial:ℂ)) * Complex.ofReal (∫ x, (f x)^k ∂μ) := by
  simp_rw [oscillatoryTaylor_as_monomials]
  rw [integral_finsetSum (Finset.range (n+1)) (μ := μ)
    (f := fun k x => (Complex.I^k/(k.factorial:ℂ)) * Complex.ofReal ((f x)^k))
    (fun k _ => (h k).ofReal.const_mul _)]
  simp_rw [integral_const_mul, integral_complex_ofReal]

theorem phaseIntegral_taylor_error [IsProbabilityMeasure μ] (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) (hen : Even (n+1)) :
    ‖(∫ x, smoothPhase 1 (f x) ∂μ) - ∫ x, oscillatoryTaylor n ((f x:ℂ)*Complex.I) ∂μ‖ ≤
      (∫ x, (f x)^(n+1) ∂μ) / (n.factorial:ℝ) := by
  have hr : Integrable (fun x => oscillatoryTaylor n ((f x:ℂ)*Complex.I)) μ :=
    oscillatoryTaylor_integrable f h n
  have hm : Integrable f μ := by simpa only [pow_one] using h 1
  have hct : Continuous (smoothPhase 1) := by
    unfold smoothPhase
    change Continuous (fun x : ℝ => Complex.exp ((1:ℂ) * Complex.ofRealCLM x * Complex.I))
    fun_prop
  have hl : Integrable (fun x => smoothPhase 1 (f x)) μ :=
    Integrable.of_bound (hct.comp_aestronglyMeasurable hm.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun _ => (smoothPhase_norm _ _).le)
  have hi : Integrable (fun x => (f x)^(n+1) / (n.factorial:ℝ)) μ :=
    (h (n+1)).div_const _
  rw [← integral_sub hl hr, ← integral_div]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hl.sub hr).norm hi (Filter.Eventually.of_forall fun x => ?_))
  simpa only [hen.pow_abs] using oscillatoryTaylor_bound n (f x)

 
theorem tendsto_phase_integral_of_moments
    {I : Type*} {l : Filter I} (α : I → Type*) [∀ i, MeasurableSpace (α i)]
    (ρ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (f : ∀ i, α i → ℝ) [IsProbabilityMeasure μ] (g : X → ℝ)
    (hpf : ∀ (i : I) (k : ℕ), Integrable (fun x => (f i x)^k) (ρ i))
    (hpg : ∀ k : ℕ, Integrable (fun x => (g x)^k) μ)
    (hm : ∀ k : ℕ, Tendsto (fun i => ∫ x, (f i x)^k ∂ρ i) l
      (𝓝 (∫ x, (g x)^k ∂μ)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, Even (n+1) ∧ (∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ) < ε) :
    Tendsto (fun i => ∫ x, smoothPhase 1 (f i x) ∂ρ i) l
      (𝓝 (∫ x, smoothPhase 1 (g x) ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hen,herr⟩ := ht (ε/4) (by positivity)
  let P (i : I) := ∫ x, oscillatoryTaylor n ((f i x:ℂ)*Complex.I) ∂ρ i
  let Q := ∫ x, oscillatoryTaylor n ((g x:ℂ)*Complex.I) ∂μ
  have hp : Tendsto P l (𝓝 Q) := by
    change Tendsto (fun i => ∫ x, oscillatoryTaylor n ((f i x:ℂ)*Complex.I) ∂ρ i) l
      (𝓝 (∫ x, oscillatoryTaylor n ((g x:ℂ)*Complex.I) ∂μ))
    simp_rw [oscillatoryTaylor_integral _ (hpf _) n]
    rw [oscillatoryTaylor_integral g hpg n]
    exact tendsto_finsetSum _ (fun k _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hm k)).const_mul _)
  have he : Tendsto (fun i => (∫ x, (f i x)^(n+1) ∂ρ i)/(n.factorial:ℝ)) l
      (𝓝 ((∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ))) :=
    (hm (n+1)).div_const _
  have he' := (tendsto_order.1 he).2 (ε/3) (by linarith)
  have hp' := Metric.tendsto_nhds.1 hp (ε/3) (by positivity)
  filter_upwards [he',hp'] with i hei hpi
  rw [dist_eq_norm]
  have ha := phaseIntegral_taylor_error (f i) (hpf i) n hen
  have hb := phaseIntegral_taylor_error g hpg n hen
  let Z := ∫ x, smoothPhase 1 (f i x) ∂ρ i
  let W := ∫ x, smoothPhase 1 (g x) ∂μ
  change ‖Z-W‖ < ε
  have hh : ‖Z-W‖ ≤ ‖Z-P i‖ + ‖P i-Q‖ + ‖W-Q‖ := by
    have h₀ : Z-W = ((Z-P i)+(P i-Q))+(Q-W) := by abel
    rw [h₀]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_sub_rev]))
  rw [dist_eq_norm] at hpi
  linarith

end Green17
end
