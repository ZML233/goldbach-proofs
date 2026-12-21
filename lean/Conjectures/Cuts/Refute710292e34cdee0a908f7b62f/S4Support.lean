import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Tilt
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Cos
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Mult
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Moment
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Geom
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Detect
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Goals
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4TiltPoint
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Mob
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Stages
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Gap
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Paley

section
noncomputable section
open V17 MeasureTheory Filter Finset
namespace SM4

private lemma ratio_den_bound {v : ℂ} (hv : ‖v‖ ≤ 3/4) :
    1/4 ≤ ‖1-v‖ := by
  have h := norm_sub_norm_le (1 : ℂ) v
  rw [norm_one] at h
  linarith

private lemma ratio_error {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3/4)
    {x y v : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 2*r^2) (hv : ‖v‖ ≤ r) :
    ‖2*x*v^2/(1-v) - 2*x*y - y^2‖ ≤ 16*r^3 := by
  have hd := ratio_den_bound (hv.trans hr')
  have h₁ : ‖2*x*v^2/(1-v)‖ ≤ 8*r^3 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
      div_le_iff₀ (by linarith : 0 < ‖1-v‖)]
    calc
      _ ≤ 2*r*r^2 := by gcongr
      _ = 8*r^3*(1/4) := by ring
      _ ≤ _ := by gcongr
  have h₂ : ‖2*x*y‖ ≤ 4*r^3 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ 2*r*(2*r^2) := by gcongr
      _ = _ := by ring
  have h₃ : ‖y^2‖ ≤ 4*r^3 := by
    rw [norm_pow]
    calc
      _ ≤ (2*r^2)^2 := by gcongr
      _ = 4*r^3*r := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)
  apply (norm_sub_le _ _).trans
  have h := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  linarith

private lemma ratio_poly_sq {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3/4)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 2*r^2) :
    ‖(1+(x+y))^2‖ ≤ 1 + 2*(x+y).re + ‖x‖^2 + 8*r^3 := by
  have hxy : ‖x+y‖^2 ≤ ‖x‖^2 + 8*r^3 := by
    calc
      _ ≤ (‖x‖+2*r^2)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add le_rfl hy)) _
      _ = ‖x‖^2 + 4*r^2*‖x‖ + 4*r^3*r := by ring
      _ ≤ ‖x‖^2 + 4*r^2*r + 4*r^3*1 := by gcongr; linarith
      _ = _ := by ring
  rw [norm_pow, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq (x+y)]
  simp only [Complex.normSq_one, one_mul, Complex.conj_re]
  linarith

private lemma ratio_alg (x y v : ℂ) (hy : 2*y = 2*x*v - x^2) (hv : 1-v ≠ 0) :
    (1-v+2*x)/(1-v) = (1+(x+y))^2 + (2*x*v^2/(1-v) - 2*x*y - y^2) := by
  have h : (1+(x+y))^2 - 2*x*y - y^2 = 1+2*x+2*x*v := by
    linear_combination hy
  rw [show (1+(x+y))^2 + (2*x*v^2/(1-v) - 2*x*y - y^2) =
    ((1+(x+y))^2 - 2*x*y - y^2) + 2*x*v^2/(1-v) by ring, h]
  field_simp
  ring

private lemma ratio_pointwise {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3/4)
    (a b z : ℂ) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hz : ‖z‖ = 1) :
    let d := (b-a)/2
    let h := d*b-d^2/2
    ‖(1-z*a)/(1-z*b)‖ ≤ (1 + ‖a-b‖^2/4 + 24*r^3) + 2*(z*d + z^2*h).re := by
  intro d h
  have hd : ‖d‖ ≤ r := by
    rw [show d = (b-a)/2 from rfl, norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le b a]
  have hh : ‖h‖ ≤ 2*r^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_div (d^2) 2, norm_pow, Complex.norm_ofNat]
    calc
      _ ≤ r*r + r^2/2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg r]
  have hx : ‖z*d‖ ≤ r := by rwa [norm_mul, hz, one_mul]
  have hy : ‖z^2*h‖ ≤ 2*r^2 := by rwa [norm_mul, norm_pow, hz, one_pow, one_mul]
  have hv : ‖z*b‖ ≤ r := by rwa [norm_mul, hz, one_mul]
  have hn : 1-z*b ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (ratio_den_bound (hv.trans hr')))
  have he : 2*(z^2*h) = 2*(z*d)*(z*b) - (z*d)^2 := by unfold h; ring
  have hd' : ‖z*d‖^2 = ‖a-b‖^2/4 := by
    unfold d
    rw [norm_mul, hz, one_mul, norm_div, Complex.norm_ofNat, norm_sub_rev b a]
    ring
  rw [show 1-z*a = 1-z*b+2*(z*d) by unfold d; ring, ratio_alg _ _ _ he hn]
  refine (norm_add_le _ _).trans ?_
  have hp := ratio_poly_sq hr hr' hx hy
  rw [hd'] at hp
  linarith only [hp, ratio_error hr hr' hx hy hv]

private lemma ratio_mode_integral (n : ℕ) (hn : n ≠ 0) :
    (∫ u, (e (2*Real.pi*u))^n ∂U) = 0 := by
  have he (u : ℝ) : (e (2*Real.pi*u))^n =
      Complex.exp (((n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * u) := by
    rw [e, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [U, mult_coord_integral, ite_eq_right (by exact_mod_cast hn)]

private lemma ratio_mean_zero (d h : ℂ) :
    Integrable (fun u => (e (2*Real.pi*u)*d + (e (2*Real.pi*u))^2*h).re) U ∧
    (∫ u, (e (2*Real.pi*u)*d + (e (2*Real.pi*u))^2*h).re ∂U) = 0 := by
  have h₁ : Integrable (fun u => e (2*Real.pi*u)*d) U :=
    (show Continuous (fun u : ℝ => e (2*Real.pi*u)*d) by unfold e; fun_prop).integrableOn_Icc
  have h₂ : Integrable (fun u => (e (2*Real.pi*u))^2*h) U :=
    (show Continuous (fun u : ℝ => (e (2*Real.pi*u))^2*h) by unfold e; fun_prop).integrableOn_Icc
  have hz₁ : (∫ u, e (2*Real.pi*u) ∂U) = 0 := by
    simpa using ratio_mode_integral 1 one_ne_zero
  have hz₂ := ratio_mode_integral 2 (by norm_num)
  have hi : (∫ u, e (2*Real.pi*u)*d + (e (2*Real.pi*u))^2*h ∂U) = 0 := by
    rw [integral_add h₁ h₂, integral_mul_const, integral_mul_const, hz₁, hz₂]
    simp
  have hf : Integrable (fun u => e (2*Real.pi*u)*d + (e (2*Real.pi*u))^2*h) U :=
    h₁.add h₂
  exact ⟨hf.re, (integral_re hf).trans (by rw [hi]; simp)⟩

theorem ratio_integrable (a b : ℂ) (hb : ‖b‖ ≤ 3/4) :
    Integrable (fun u => ‖(1-e (2*Real.pi*u)*a)/(1-e (2*Real.pi*u)*b)‖) U := by
  have hn (u : ℝ) : 1-e (2*Real.pi*u)*b ≠ 0 := by
    have hv : ‖e (2*Real.pi*u)*b‖ ≤ 3/4 := by
      rwa [norm_mul, EulerTail.norm_e, one_mul]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (ratio_den_bound hv))
  have hc (c : ℂ) : Continuous (fun u : ℝ => 1-e (2*Real.pi*u)*c) := by
    unfold e
    fun_prop
  exact ((hc a).div (hc b) hn).norm.integrableOn_Icc

/-- Uniform estimate for a single random phase. -/
theorem ratio_integral_le (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 3/4)
    (a b : ℂ) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    (∫ u, ‖(1-e (2*Real.pi*u)*a)/(1-e (2*Real.pi*u)*b)‖ ∂U) ≤
      Real.exp (‖a-b‖^2/4 + 24*r^3) := by
  have : IsProbabilityMeasure U := by
    constructor
    simp [U, Real.volume_Icc]
  let d := (b-a)/2
  let h := d*b-d^2/2
  let F := fun u : ℝ => (e (2*Real.pi*u)*d + (e (2*Real.pi*u))^2*h).re
  let B := 1 + ‖a-b‖^2/4 + 24*r^3
  obtain ⟨hF, hz⟩ : Integrable F U ∧ (∫ u, F u ∂U) = 0 := ratio_mean_zero d h
  have hi : Integrable (fun u => B + 2*F u) U :=
    (integrable_const _).add (hF.const_mul _)
  refine (integral_mono (ratio_integrable a b (hb.trans hr')) hi
    (fun u => ratio_pointwise hr hr' a b (e (2*Real.pi*u)) ha hb (EulerTail.norm_e _))).trans ?_
  rw [integral_add (integrable_const _) (hF.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, hz]
  unfold B
  linarith only [Real.add_one_le_exp (‖a-b‖^2/4 + 24*r^3)]

theorem exists_ratio_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Icc (0:ℝ) (3/4), ∀ a b : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r →
      (∫ u, ‖(1-e (2*Real.pi*u)*a)/(1-e (2*Real.pi*u)*b)‖ ∂U) ≤
        Real.exp (‖a-b‖^2/4 + C*r^3) :=
  ⟨24, by norm_num, fun r hr => ratio_integral_le r hr.1 hr.2⟩

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

private lemma product_radius_sum (K : ℕ) :
    (∑ p ∈ Nat.primesLE K, (1 / Real.sqrt p)^3) ≤
      ∑' n : ℕ, 1 / (n : ℝ) ^ (3/2 : ℝ) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3/2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine le_trans ?_ (hs.sum_le_tsum (Nat.primesLE K) (fun _ _ => by positivity))
  apply le_of_eq
  apply sum_congr rfl
  intro p _
  rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    one_div]
  norm_num

private lemma product_fac_radius {K : ℕ} (hK : 2 ≤ K) {z : ℂ} (hz : 1 ≤ z.re) :
    ∀ p ∈ Nat.primesLE K, ‖fac K p z‖ ≤ 1 / Real.sqrt p := by
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
  have hy : 0 ≤ y K p := div_nonneg (Real.log_nonneg hp1) (geom_h_pos hK).le
  rw [fac_norm_formula]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy)

private lemma product_ratio_bound (hs : SingleEst) :
    ∃ B : ℝ, ∀ (K : ℕ) (a b : ℕ → ℂ),
      (∀ p ∈ Nat.primesLE K, ‖a p‖ ≤ 1 / Real.sqrt p) →
      (∀ p ∈ Nat.primesLE K, ‖b p‖ ≤ 1 / Real.sqrt p) →
      (∫ x, ‖(∏ p ∈ Nat.primesLE K, (1 - mult K x p * a p)) /
        (∏ p ∈ Nat.primesLE K, (1 - mult K x p * b p))‖ ∂μ K) ≤
        Real.exp (B + (∑ p ∈ Nat.primesLE K, ‖a p - b p‖^2) / 4) := by
  obtain ⟨C,hC,hs⟩ := hs
  refine ⟨C * ∑' n : ℕ, 1 / (n : ℝ) ^ (3/2 : ℝ), ?_⟩
  intro K a b ha hb
  simp only [← Finset.prod_div_distrib, Complex.norm_prod]
  refine le_of_eq_of_le (integral_prime_prod (K := K) (Nat.primesLE K) (Subset.refl _)
    (fun p w => ‖(1 - w * a p) / (1 - w * b p)‖)) ?_
  refine le_trans (b := ∏ p ∈ Nat.primesLE K,
    Real.exp (‖a p - b p‖^2 / 4 + C * (1 / Real.sqrt p)^3)) ?_ ?_
  · apply Finset.prod_le_prod₀
    · intro p _
      exact integral_nonneg fun _ => norm_nonneg _
    · intro p hp
      exact hs _ (by positivity) (EulerTail.radius_le (Nat.prime_of_mem_primesLE hp).two_le)
        _ _ (ha p hp) (hb p hp)
  · rw [← Real.exp_sum, sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, add_comm]
    exact Real.exp_le_exp.mpr
      (add_le_add_left (mul_le_mul_of_nonneg_left (product_radius_sum K) hC.le) _)

private lemma product_fac_one_sum (hz : ZetaEst) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ K in atTop,
      (∑ p ∈ Nat.primesLE K, ‖fac K p 1‖^2) ≤ Real.log (h K) + T := by
  obtain ⟨T,hT,c,hc,hz⟩ := hz
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_ge_atTop 2, (h_tendsto.const_mul_atTop hc).eventually_ge_atTop
    ‖(2 : ℂ)‖] with K hK hw
  have he (p : ℕ) : ‖fac K p 1‖^2 =
      (Complex.exp (-(2 : ℂ) * (y K p : ℂ))).re / (p : ℝ) := by
    have hw' : -(2 : ℂ) * (y K p : ℂ) = ((-2 * y K p : ℝ) : ℂ) := by push_cast; rfl
    rw [fac_norm_formula, Complex.one_re, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      sq, ← Real.exp_add, hw', ← Complex.ofReal_exp, Complex.ofReal_re]
    ring_nf
  simp_rw [he]
  have hu := (abs_le.mp (hz K hK 2 (by norm_num) hw)).2
  rw [Complex.norm_ofNat] at hu
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

theorem productEst_of_singleEst_zetaEst (hs : SingleEst) (hz : ZetaEst) : ProductEst := by
  obtain ⟨B,hB⟩ := product_ratio_bound hs
  obtain ⟨T,hT,hTS⟩ := product_fac_one_sum hz
  refine ⟨Real.exp (B + T/4), Real.exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hTS] with K hK hsum
  have h1 := product_fac_radius hK (z := 1) (by simp)
  constructor
  · have hi := hB K (fun p => fac K p 1) (fun _ => 0) h1
      (fun p _ => by rw [norm_zero]; positivity)
    simp only [mul_zero, sub_zero, prod_const_one, div_one] at hi
    simp only [D, prodL, Finset.prod_inv_distrib, inv_inv]
    refine hi.trans ?_
    rw [Real.rpow_def_of_pos (geom_h_pos hK), ← Real.exp_add, Real.exp_le_exp]
    linarith
  · intro z hz
    have hz' := product_fac_radius hK hz
    have haux : Real.exp (B + distSq K z / 4) ≤
        Real.exp (B + T / 4) * Real.exp (distSq K z / 4) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    simp only [D, prodL, Finset.prod_inv_distrib, inv_div_inv]
    constructor
    · have hi := hB K (fun p => fac K p 1) (fun p => fac K p z) h1 hz'
      simp_rw [norm_sub_rev (fac K _ 1) (fac K _ z)] at hi
      exact hi.trans haux
    · exact (hB K (fun p => fac K p z) (fun p => fac K p 1) hz' h1).trans haux

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

variable {K : ℕ}

lemma integrable_kernelWeight (hk : 2 ≤ K) (x : X K) :
    Integrable (KernelWeight K x) := by
  have hw : Integrable (fun u : ℝ => (((1 + u ^ 2)⁻¹ : ℝ) : ℂ)) :=
    integrable_inv_one_add_sq.ofReal
  have hi := (series_transform hk x hw).1
  convert hi.norm.div_const ‖D K x‖ using 1
  ext1 u
  rw [KernelWeight, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1 + u ^ 2 : ℝ)⁻¹)]
  unfold line
  ring

lemma kernelInt_nonneg (K : ℕ) (x : X K) : 0 ≤ KernelInt K x := by
  apply integral_nonneg
  intro u
  unfold KernelWeight
  positivity

private def invScale : ℂ := 1 / (2 * (Real.pi : ℂ))

private lemma invScale_pos : 0 < ‖invScale‖ := by
  exact norm_pos_iff.mpr (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))

private lemma transform_scaled (k : ℝ → ℂ) (r : ℝ) :
    transform (fun u => invScale * k u) r =
      invScale * ∫ u : ℝ, Complex.exp (-mellinLine u * r) * k u := by
  rw [transform, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  change invScale * k u * Complex.exp (-mellinLine u * r) = _
  ring

private lemma scaled_error_le (hk : 2 ≤ K) (x : X K) {k : ℝ → ℂ} {B : ℝ}
    (hb : ∀ u, ‖k u‖ ≤ B / (1 + u ^ 2)) :
    ‖(∫ u, invScale * k u * prodL K x (line u)) / D K x‖ ≤
      ‖invScale‖ * B * KernelInt K x := by
  rw [← integral_div, KernelInt, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_kernelWeight hk x).const_mul (‖invScale‖ * B)) ?_
  filter_upwards with u
  rw [mul_div_assoc, norm_mul, norm_mul]
  calc
    _ ≤ ‖invScale‖ * (B / (1 + u ^ 2)) * ‖prodL K x (line u) / D K x‖ := by
      gcongr
      exact hb u
    _ = _ := by unfold KernelWeight line; ring

private lemma kernel_first_le (hk : 2 ≤ K) (x : X K) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖H K x z - sumF K x‖ ≤ ‖invScale‖ * Real.exp 1 * KernelInt K x * ‖D K x‖ := by
  apply (div_le_iff₀ (norm_pos_iff.mpr (D_ne_zero hk x))).mp
  rw [← norm_div, eval_first hk x z ((integrable_fKernel hz).const_mul invScale)
    (fun r => (transform_scaled (fKernel z) r).trans (fCut_inversion hz r).symm)]
  exact scaled_error_le hk x (norm_fKernel_le hz)

private lemma kernel_second_le (hk : 2 ≤ K) (x : X K) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖(s * test K x s - prodL K x s) / D K x‖ ≤
      ‖invScale‖ * (Real.exp ((1 - s.re) / 4) * (1 + ‖s‖) ^ 2) * KernelInt K x := by
  rw [eval_second hk x hs ((integrable_gKernel hs).const_mul invScale)
    (fun r => (transform_scaled (gKernel s) r).trans (gCut_inversion hs r).symm)]
  exact scaled_error_le hk x (norm_gKernel_le hs)

lemma integrable_test_error (hk : 2 ≤ K) {s : ℂ} (hs : 2 ≤ s.re) :
    Integrable (fun x => ‖(s * test K x s - prodL K x s) / D K x‖) (μ K) := by
  have htest : Continuous (fun x : X K => s * test K x s) := by
    simp_rw [eval_test hk _ hs]
    refine continuous_finsetSum _ fun n _ => ?_
    exact ((continuous_mult K n).div_const _).mul continuous_const
  exact ((htest.sub (continuous_prodL hk (s := s) (by linarith))).div
    (continuous_D hk) (D_ne_zero hk)).norm.integrableOn_Icc

theorem lineEst_imp_testEst_kernelGoal :
    LineEst → TestEst ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, KernelGoal K C := by
  rintro ⟨C, hC, hline⟩
  have hp := invScale_pos
  constructor
  · refine ⟨‖invScale‖ * Real.exp (1/4) * C, by positivity, ?_⟩
    filter_upwards [hline, eventually_ge_atTop 2] with K hK hk
    intro s hs
    have hi := integrable_test_error hk hs
    refine ⟨hi, ?_⟩
    let B := ‖invScale‖ * (Real.exp ((1 - s.re) / 4) * (1 + ‖s‖) ^ 2)
    calc
      _ ≤ ∫ x, B * KernelInt K x ∂μ K :=
        integral_mono hi (hK.1.const_mul B) (fun x => kernel_second_le hk x hs)
      _ = B * (∫ x, KernelInt K x ∂μ K) := integral_const_mul _ _
      _ ≤ B * C := mul_le_mul_of_nonneg_left hK.2 (by unfold B; positivity)
      _ = _ := by
        unfold B
        rw [show (1 - s.re) / 4 = 1/4 + -s.re/4 by ring, Real.exp_add]
        ring
  · refine ⟨‖invScale‖ * Real.exp 1 * C, by positivity, ?_⟩
    filter_upwards [hline, eventually_ge_atTop 2] with K hK hk
    refine ⟨fun x => ‖invScale‖ * Real.exp 1 * KernelInt K x,
      hK.1.const_mul _, ?_, fun x => ⟨?_, fun z hz => kernel_first_le hk x hz⟩⟩
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hK.2 (by positivity)
    · exact mul_nonneg (by positivity) (kernelInt_nonneg K x)

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
namespace SM4

private lemma join_sub_ne {r : ℝ} {z : ℂ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hz : ‖z‖ = 1) : 1 - (r : ℂ) * z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h := congrArg norm he
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    hz, mul_one] at h
  exact hr1.ne h.symm

private lemma join_mask_zero (K l p : ℕ) : mask K l p 0 = 1 := by
  simp [mask, tau, e]

private lemma join_center {K l : ℕ} (x : X K)
    (hq : ∀ p ∈ band K l, 0 ≤ q K l p ∧ q K l p < 1) :
    ‖Rtilt K l x 0‖ = centerMass K l * Real.exp (rootSum K l x) := by
  rw [Rtilt, norm_prod, centerMass, rootSum, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨h0, h1⟩ := hq p hp
  have hz : ‖ph K x p‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hn : 1 + (q K l p : ℂ) * ph K x p ≠ 0 := by
    simpa only [mul_neg, sub_neg_eq_add] using
      join_sub_ne h0 h1 (show ‖-ph K x p‖ = 1 by rw [norm_neg, hz])
  have hd : 0 < 1 - (q K l p)^2 :=
    sub_pos.mpr (pow_lt_one₀ h0 h1 (by decide))
  rw [join_mask_zero, mul_one, inv_one_sub_mul_mob h0 h1 hz, norm_div,
    Real.exp_log (norm_pos_iff.mpr hn), ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
    div_eq_mul_inv, mul_comm]

private lemma join_log {K l : ℕ} (z : ℕ → ℂ)
    (hz : ∀ p ∈ band K l, ‖z p‖ = 1)
    (hq : ∀ p ∈ band K l, 0 ≤ q K l p ∧ q K l p < 1) (k : ℤ) :
    (∏ p ∈ band K l, (1 - (q K l p : ℂ) * z p * mask K l p k)⁻¹) ≠ 0 ∧
    Real.log ‖(∏ p ∈ band K l, (1 - (q K l p : ℂ) * z p * mask K l p k)⁻¹) /
      (∏ p ∈ band K l, (1 - (q K l p : ℂ) * z p * mask K l p 0)⁻¹)‖ =
      ∑ p ∈ band K l, (-Real.log ‖1 - (q K l p : ℂ) * z p * mask K l p k‖ -
        (-Real.log ‖1 - (q K l p : ℂ) * z p‖)) := by
  have hf (j : ℤ) (p : ℕ) (hp : p ∈ band K l) :
      (1 - (q K l p : ℂ) * z p * mask K l p j)⁻¹ ≠ 0 := by
    rw [mul_assoc]
    apply inv_ne_zero
    apply join_sub_ne (hq p hp).1 (hq p hp).2
    rw [norm_mul, hz p hp, one_mul]
    exact Complex.norm_exp_I_mul_ofReal _
  have hn (j : ℤ) := prod_ne_zero_iff.mpr (hf j)
  refine ⟨hn k, ?_⟩
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (hn k)) (norm_ne_zero_iff.mpr (hn 0)),
    norm_prod, norm_prod, Real.log_prod (fun p hp => norm_ne_zero_iff.mpr (hf k p hp)),
    Real.log_prod (fun p hp => norm_ne_zero_iff.mpr (hf 0 p hp)), ← sum_sub_distrib]
  simp only [join_mask_zero, mul_one, norm_inv, Real.log_inv]

theorem tilt_join_eventually (l : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ x : X K,
      ‖Rtilt K l x 0‖ = centerMass K l * Real.exp (rootSum K l x) ∧
      (∀ k : ℤ, |noise K l x k| ≤ 1 →
        Real.log ‖Rtilt K l x k / Rtilt K l x 0‖ -
        Real.log ‖Rband K l x k / Rband K l x 0‖ ≤ cosCost K l k + 2) ∧
      ∀ k : ℤ, Rtilt K l x k ≠ 0 ∧ Rband K l x k ≠ 0 := by
  filter_upwards [band_q_cube_eventually l] with K hK x
  obtain ⟨hband, hcube⟩ := hK
  have hq (p : ℕ) (hp : p ∈ band K l) : 0 ≤ q K l p ∧ q K l p < 1 :=
    ⟨(hband p hp).2.2.1, (hband p hp).2.2.2.trans_lt (by norm_num)⟩
  have hz (p : ℕ) : ‖ph K x p‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hw (p : ℕ) (k : ℤ) : ‖mask K l p k‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have ht := join_log (fun p => mob (q K l p) (ph K x p))
    (fun p hp => norm_mob (hq p hp).1 (hq p hp).2 (hz p)) hq
  have hb := join_log (ph K x) (fun p _ => hz p) hq
  refine ⟨join_center x hq, ?_, fun k => ⟨(ht k).1, (hb k).1⟩⟩
  intro k hk
  unfold Rtilt Rband
  rw [(ht k).2, (hb k).2, ← sum_sub_distrib]
  calc
    _ ≤ cosCost K l k - noise K l x k + 10000 * (∑ p ∈ band K l, q K l p ^ 3) := by
      rw [cosCost, noise, ← sum_sub_distrib, Finset.mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sub]
      exact tiltFactor_le (hq p hp).1 (hband p hp).2.2.2 (hz p) (hw p k)
    _ ≤ _ := by linarith only [hcube, (abs_le.mp hk).1]

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace SM4

variable {K : ℕ}

lemma line_ratio_mean_le (hK : 2 ≤ K) {z : ℂ} (hz : 1 ≤ z.re) :
    (∫ x, ‖prodL K x z / D K x‖ ∂μ K) ≤ 2 * h K := by
  have hr : Integrable (fun x => ‖prodL K x z / D K x‖) (μ K) :=
    ((continuous_prodL hK hz).div (continuous_D hK) (D_ne_zero hK)).norm.integrableOn_Icc
  have ha := integrable_prodL_norm_sq hK hz
  have hb := integrable_D_inv_norm_sq hK
  calc
    _ ≤ ∫ x, (‖prodL K x z‖ ^ 2 + ‖(D K x)⁻¹‖ ^ 2) / 2 ∂μ K := by
      apply integral_mono hr ((ha.add hb).div_const 2)
      intro x
      change ‖prodL K x z / D K x‖ ≤ (‖prodL K x z‖ ^ 2 + ‖(D K x)⁻¹‖ ^ 2) / 2
      rw [div_eq_mul_inv, norm_mul]
      nlinarith [sq_nonneg (‖prodL K x z‖ - ‖(D K x)⁻¹‖)]
    _ ≤ _ := by
      rw [integral_div, integral_add ha hb]
      linarith [integral_prodL_norm_sq_le hK hz, integral_D_inv_norm_sq_le hK]

private def lineTail (c R u : ℝ) : ℝ := (4/c) * R / (R^2 + u^2)

private lemma lineTail_mass {c R : ℝ} (hR : 0 < R) :
    Integrable (lineTail c R) ∧ (∫ u, lineTail c R u) = (4/c) * Real.pi := by
  have he : lineTail c R =
      fun u => ((4/c) * R⁻¹) * (1 + (R⁻¹ * u)^2)⁻¹ := by
    funext u
    unfold lineTail
    rw [mul_assoc (4/c) R⁻¹, mul_div_assoc]
    congr 1
    field_simp
  rw [he]
  refine ⟨(integrable_inv_one_add_mul_sq (inv_ne_zero hR.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hR),
    mul_assoc, mul_div_cancel₀ _ (inv_ne_zero hR.ne')]

private lemma lineTail_bound {c : ℝ} (hc : 0 < c) (hK : 2 ≤ K) (u : ℝ)
    (hu : c * h K ≤ ‖mellinLine u‖) :
    (2 * h K) / (1 + u^2) ≤ lineTail c (c * h K) u := by
  have hh := geom_h_pos hK
  have hs : (c * h K)^2 ≤ 1 + u^2 := by
    rw [← mellinLine_sq]
    gcongr
  unfold lineTail
  rw [show 4 / c * (c * h K) = 4 * h K by field_simp]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hs hh.le]

private def lineInner (u : ℝ) : ℝ := (1 + u^2) ^ (-(3/2:ℝ) / 2)

private lemma lineInner_integrable : Integrable lineInner := by
  have hi : Integrable (fun u : ℝ => (1 + ‖u‖^2) ^ (-(3/2:ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num)
  unfold lineInner
  simpa only [Real.norm_eq_abs, sq_abs] using hi

private lemma lineInner_bound (C d u : ℝ)
    (hd : d ≤ C + 2 * Real.log (1 + ‖mellinLine u‖)) :
    Real.exp (d / 4) / (1 + u^2) ≤ Real.exp ((C + 2 * Real.log 2) / 4) * lineInner u := by
  have hpos : 0 < 1 + u^2 := by positivity
  have hn := mellinLine_norm u
  have hz : 0 < ‖mellinLine u‖ := by linarith
  have hl := Real.log_le_log (by positivity : 0 < 1 + ‖mellinLine u‖)
    (show 1 + ‖mellinLine u‖ ≤ 2 * ‖mellinLine u‖ by linarith)
  rw [Real.log_mul (by norm_num) hz.ne'] at hl
  unfold lineInner
  rw [show -(3/2:ℝ) / 2 = 1/4 - 1 by norm_num, Real.rpow_sub_one hpos.ne',
    ← mul_div_assoc, Real.rpow_def_of_pos hpos, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ hpos.le
  apply Real.exp_le_exp.mpr
  rw [← mellinLine_sq, Real.log_pow, Nat.cast_ofNat]
  linarith


lemma line_kernel_continuous (hK : 2 ≤ K) :
    Continuous (Function.uncurry (KernelWeight K)) := by
  have hL : Continuous (fun p : X K × ℝ => prodL K p.1 (mellinLine p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (continuousAt_prodL hK p.1 (mellinLine_re p.2).ge).comp
      (f := fun t : X K × ℝ => (t.1, mellinLine t.2))
      (continuous_fst.prodMk (continuous_mellinLine.comp continuous_snd)).continuousAt
  have hr := hL.div ((continuous_D hK).comp continuous_fst) (fun p => D_ne_zero hK p.1)
  exact hr.norm.div (continuous_const.add (continuous_snd.pow 2))
    (fun p => show 1 + p.2^2 ≠ 0 by positivity)

lemma line_kernel_nonneg (K : ℕ) (x : X K) (u : ℝ) : 0 ≤ KernelWeight K x u := by
  unfold KernelWeight
  positivity

lemma line_kernel_fubini (hK : 2 ≤ K) {g : ℝ → ℝ} (hg : Integrable g)
    (hb : ∀ u : ℝ, (∫ x, KernelWeight K x u ∂μ K) ≤ g u) :
    Integrable (KernelInt K) (μ K) ∧ (∫ x, KernelInt K x ∂μ K) ≤ ∫ u, g u := by
  have hm := (line_kernel_continuous hK).stronglyMeasurable
  have hi : Integrable (fun u => ∫ x, KernelWeight K x u ∂μ K) := by
    refine hg.mono' (hm.integral_prod_left' (μ := μ K)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => line_kernel_nonneg K x u))]
    exact hb u
  have hp : Integrable (Function.uncurry (KernelWeight K)) ((μ K).prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with u
      exact ((line_kernel_continuous hK).comp
        (continuous_id.prodMk (continuous_const (y := u)))).integrableOn_Icc
    · simpa only [Function.uncurry, Real.norm_of_nonneg (line_kernel_nonneg K _ _)]
        using hi
  exact ⟨hp.integral_prod_left, (integral_integral_swap hp).trans_le (integral_mono hi hg hb)⟩

theorem lineEst_of_dist_product (hdist : DistEst) (hprod : ProductEst) : LineEst := by
  obtain ⟨C,c,_,hc,hd⟩ := hdist
  obtain ⟨P,hP,hp⟩ := hprod
  let B := P * Real.exp ((C + 2 * Real.log 2) / 4)
  have hB : 0 < B := by unfold B; positivity
  have hInn : 0 ≤ ∫ u, lineInner u := by
    apply integral_nonneg
    intro u
    unfold lineInner
    positivity
  refine ⟨B * (∫ u, lineInner u) + (4/c) * Real.pi, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hd, hp] with K hK hdistK hprodK
  have hh := geom_h_pos hK
  obtain ⟨ht, he⟩ := lineTail_mass (c := c) (mul_pos hc hh)
  have hi := lineInner_integrable.const_mul B
  have hb : ∀ u : ℝ, (∫ x, KernelWeight K x u ∂μ K) ≤
      B * lineInner u + lineTail c (c * h K) u := by
    intro u
    have hu : 0 < 1 + u^2 := by positivity
    have hz := (mellinLine_re u).ge
    change (∫ x, ‖prodL K x (mellinLine u) / D K x‖ / (1 + u^2) ∂μ K) ≤ _
    rw [integral_div]
    rcases le_total ‖mellinLine u‖ (c * h K) with hlo | hhi
    · refine le_add_of_le_of_nonneg ?_ (by unfold lineTail; positivity)
      refine (div_le_div_of_nonneg_right (hprodK.2 _ hz).1 hu.le).trans ?_
      unfold B
      rw [mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lineInner_bound C _ u (hdistK _ hz hlo)) hP.le
    · refine le_add_of_nonneg_of_le (by unfold lineInner; positivity) ?_
      exact (div_le_div_of_nonneg_right (line_ratio_mean_le hK hz) hu.le).trans
        (lineTail_bound hc hK u hhi)
  obtain ⟨hiK, hle⟩ := line_kernel_fubini hK (hi.add ht) hb
  refine ⟨hiK, hle.trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi ht, he, integral_const_mul]

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4
namespace BandAux

def E (r x : ℝ) := Real.exp (-(r*x))
def P (K : ℕ) (f : ℝ → ℝ) := ∑ p ∈ Nat.primesLE K, f (y K p) / (p:ℝ)
def M (K l : ℕ) := ∑ p ∈ band K l, q K l p ^ 2

lemma pos (r x : ℝ) : 0 < E r x := Real.exp_pos _
lemma one {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) : E r x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hx))

lemma ypos {K p : ℕ} (hK : 2 ≤ K) (hp : p ∈ Nat.primesLE K) : 0 ≤ y K p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega)))

lemma npos (l : ℕ) : 0 < (N l : ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
lemma logN (l : ℕ) : (l:ℝ)^4 ≤ Real.log (N l) :=
  (Real.le_log_iff_exp_le (npos l)).mpr (Nat.le_ceil _)

lemma qsq (K l p : ℕ) : (q K l p)^2 = E (2*A l) (y K p) / (p:ℝ) := by
  unfold q E
  rw [div_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
  congr 2
  ring

lemma high {l : ℕ} (hl : 0 < (l:ℝ)) {x : ℝ} (hx : 1/(l:ℝ)^4 < x) :
    E (2*A l) x ≤ x := by
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have h1 := (div_lt_iff₀ (by positivity : 0 < (l:ℝ)^4)).mp hx
  have h2 : 1 ≤ A l * x^2 := by
    unfold A
    nlinarith [sq_nonneg (x * (l:ℝ)^4 - 1)]
  unfold E
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*A l*x)) hx0.le]

lemma trim {K l : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ (N l:ℝ)) (f : ℝ → ℝ)
    (lo : ∀ x, 0 ≤ x → x < 1/(N l:ℝ) → f x ≤ 32*(N l:ℝ)*x)
    (hi : ∀ x, 0 ≤ x → 1/(l:ℝ)^4 < x → f x ≤ 2*x) :
    P K f ≤ (∑ p ∈ band K l, f (y K p) / (p:ℝ)) + 68 := by
  have hn0 := npos l
  have hsmall := sum_y_div_prime_le hK (show 0 < 1/(N l:ℝ) by positivity)
    (div_le_self (by norm_num) hn)
  have htotal : (∑ p ∈ Nat.primesLE K, y K p / (p:ℝ)) ≤ 2 := by
    have hk : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
    calc
      _ = (∑ p ∈ Nat.primesLE K, Real.log p / (p:ℝ)) / Real.log K := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun _ _ => div_right_comm _ _ _
      _ ≤ 2 := (div_le_iff₀ hk).mpr (sum_log_div_prime_le hK)
  calc
    _ ≤ (∑ p ∈ band K l, f (y K p) / (p:ℝ)) +
        32*(N l:ℝ) * (∑ p ∈ Nat.primesLE K with y K p ≤ 1/(N l:ℝ), y K p / (p:ℝ)) +
        2 * (∑ p ∈ Nat.primesLE K, y K p / (p:ℝ)) := by
      unfold P band
      rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      have hy := ypos hK hp
      have hd : 0 ≤ y K p / (p:ℝ) := by positivity
      have hu : 0 ≤ 32*(N l:ℝ) *
          (if y K p ≤ 1/(N l:ℝ) then y K p / (p:ℝ) else 0) := by split <;> positivity
      by_cases hb : 1/(N l:ℝ) ≤ y K p ∧ y K p ≤ 1/(l:ℝ)^4
      · rw [ite_eq_left hb]
        linarith
      rw [ite_eq_right hb]
      by_cases hlow : y K p < 1/(N l:ℝ)
      · rw [ite_eq_left hlow.le, zero_add, ← mul_div_assoc]
        exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (lo _ hy hlow)
          (Nat.cast_nonneg _)) (by positivity)
      · have hg := lt_of_not_ge (fun h => hb ⟨le_of_not_gt hlow,h⟩)
        rw [zero_add, ← mul_div_assoc]
        exact le_add_of_nonneg_of_le hu
          (div_le_div_of_nonneg_right (hi _ hy hg) (Nat.cast_nonneg _))
    _ ≤ _ := by
      have hu := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 32*(N l:ℝ) by positivity)
      have he : 32*(N l:ℝ)*(2*(1/(N l:ℝ))) = 64 := by field_simp; ring
      linarith

lemma lower {K l : ℕ} (hK : 2 ≤ K) (hl : 0 < (l:ℝ)) (hn : 1 ≤ (N l:ℝ)) :
    P K (E (2*A l)) - P K (E (2*N l)) ≤ M K l + 68 := by
  have ht := trim (l := l) hK hn (fun x => E (2*A l) x - E (2*N l) x)
    (by
      intro x hx _
      have ha : 0 ≤ A l := by unfold A; positivity
      have he : -(2*(N l:ℝ)*x) + 1 ≤ E (2*N l) x := Real.add_one_le_exp _
      nlinarith [one (show 0 ≤ 2*A l by positivity) hx, mul_nonneg (npos l).le hx])
    (by
      intro x hx hx'
      linarith [high hl hx', pos (2*N l) x])
  unfold P at *
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (ht.trans (add_le_add_left ?_ _))
  · exact sum_congr rfl fun p _ => (sub_div _ _ _).symm
  · unfold M
    refine sum_le_sum fun p _ => ?_
    rw [qsq]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pos _ _).le) (Nat.cast_nonneg _)

lemma upper {K l : ℕ} (hK : 2 ≤ K) (han : A l ≤ N l) :
    M K l ≤ P K (E (2*A l)) - P K (E (2*N l)) +
      (P K (E (N l)) - P K (E (2*N l))) := by
  unfold M P
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show band K l ⊆ Nat.primesLE K from filter_subset _ _) ?_)
  · refine sum_le_sum fun p hp => ?_
    have h1 := (div_le_iff₀ (npos l)).mp (mem_filter.mp hp).2.1
    have h2 : 2 ≤ Real.exp ((N l:ℝ)*y K p) := by
      linarith [Real.add_one_le_exp ((N l:ℝ)*y K p)]
    have he : E (2*N l) (y K p) * Real.exp ((N l:ℝ)*y K p) = E (N l) (y K p) := by
      unfold E
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := mul_le_mul_of_nonneg_left h2 (pos (2*N l) (y K p)).le
    rw [he] at h3
    have h4 := div_le_div_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) p)
    rw [mul_comm _ (2:ℝ), mul_div_assoc] at h4
    rw [qsq]
    linarith
  · intro p hp _
    have hy := ypos hK hp
    have hm (r : ℝ) (hr : r ≤ 2*N l) :
        E (2*N l) (y K p) / (p:ℝ) ≤ E r (y K p) / (p:ℝ) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right hr hy))) (Nat.cast_nonneg _)
    exact add_nonneg (sub_nonneg.mpr (hm _ (by linarith)))
      (sub_nonneg.mpr (hm _ (by linarith [npos l])))

lemma small_log {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) :
    0 < 1-u^2 ∧ Real.log (1-u^2)⁻¹ ≤ u^2 + u^3 := by
  have h : 0 < 1-u^2 := by nlinarith
  refine ⟨h, (Real.log_le_sub_one_of_pos (inv_pos.mpr h)).trans ?_⟩
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h]
  have ht : 0 ≤ 1-u-u^2 := by nlinarith
  linarith [show 0 ≤ u^3*(1-u-u^2) by positivity]

lemma center (l : ℕ) :
    ∀ᶠ K in atTop, Real.log (centerMass K l) ≤ M K l + 1 := by
  filter_upwards [band_q_cube_eventually l] with K hq
  have hm (p : ℕ) (hp : p ∈ band K l) :=
    small_log (hq.1 p hp).2.2.1 (hq.1 p hp).2.2.2
  unfold centerMass
  rw [Real.log_prod (fun p hp => (inv_pos.mpr (hm p hp).1).ne')]
  have ht := sum_le_sum fun p hp => (hm p hp).2
  rw [sum_add_distrib] at ht
  unfold M
  linarith [hq.2]

def W (l : ℕ) (k : ℤ) := (((2*A l:ℝ):ℂ) + Complex.I * (tau k:ℂ))
def T (K : ℕ) (w : ℂ) :=
  ∑ p ∈ Nat.primesLE K, (Complex.exp (-w * (y K p : ℂ))).re / (p:ℝ)

lemma real_T (K : ℕ) (r : ℝ) : T K r = P K (E r) := by
  unfold T P E
  refine sum_congr rfl fun p _ => ?_
  rw [neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.ofReal_re]

lemma tau_le {l : ℕ} {k : ℤ} (hk : k ∈ modes l) : |tau k| ≤ 32*(N l:ℝ) := by
  have hk' : |k| ≤ (N l:ℤ) := abs_le.mpr (mem_Icc.mp hk)
  have hk'' : |(k:ℝ)| ≤ (N l:ℝ) := by exact_mod_cast hk'
  unfold tau
  rw [abs_mul, abs_of_pos (show 0 < 8*Real.pi by positivity)]
  exact mul_le_mul (by linarith [Real.pi_le_four]) hk'' (abs_nonneg _) (by norm_num)

lemma cos_trim {K l : ℕ} (hK : 2 ≤ K) (hl : 0 < (l:ℝ)) (hn : 1 ≤ (N l:ℝ))
    {k : ℤ} (hk : k ∈ modes l) :
    cosCost K l k ≤ T K (W l k) - P K (E (2*A l)) + 68 := by
  let f := fun x : ℝ => E (2*A l) x * (1 - Real.cos (-(tau k)*x))
  have ht := trim hK hn f
    (by
      intro x hx _
      have ha : 0 ≤ 2*A l := by unfold A; positivity
      apply le_trans (mul_le_of_le_one_left
        (sub_nonneg.mpr (Real.cos_le_one _)) (one ha hx))
      have hb := Real.abs_cos_sub_cos_le 0 (-(tau k)*x)
      rw [Real.cos_zero, zero_sub, abs_neg, abs_mul, abs_neg, abs_of_nonneg hx] at hb
      exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (tau_le hk) hx)))
    (by
      intro x hx hx'
      change E (2*A l) x * _ ≤ _
      rw [mul_comm (2:ℝ) x]
      exact mul_le_mul (high hl hx') (by linarith [Real.neg_one_le_cos (-(tau k)*x)])
        (sub_nonneg.mpr (Real.cos_le_one _)) hx)
  have hsum : P K f = P K (E (2*A l)) - T K (W l k) := by
    unfold P T
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [f, E, W, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero,
      zero_add, neg_mul]
    ring
  have hband : (∑ p ∈ band K l, f (y K p) / (p:ℝ)) = -cosCost K l k := by
    unfold cosCost
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [qsq]
    simp [mask, e, Complex.exp_re, f]
    ring
  rw [hsum,hband] at ht
  linarith

lemma norm_W (l : ℕ) (k : ℤ) (ha : 0 < A l) :
    0 < ‖zetaPt l k‖ ∧ ‖zetaPt l k‖ ≤ ‖W l k‖ := by
  have hs : (zetaPt l k).re = A l := by simp [zetaPt]
  have hpos : 0 < ‖zetaPt l k‖ := by
    exact lt_of_lt_of_le (hs.symm ▸ ha : 0 < (zetaPt l k).re) (Complex.re_le_norm _)
  refine ⟨hpos, ?_⟩
  have hsq : ‖zetaPt l k‖^2 ≤ ‖W l k‖^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, zetaPt, W]
    nlinarith [sq_nonneg (A l)]
  nlinarith [norm_nonneg (W l k)]

def Good (C : ℝ) (K : ℕ) (w : ℂ) :=
  |T K w - (Real.log (h K) - Real.log ‖w‖)| ≤ C

lemma good (hz : ZetaEst) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 2 ≤ w.re → ∀ᶠ K in atTop, Good C K w := by
  obtain ⟨C,hC,c,hc,hz'⟩ := hz
  refine ⟨C,hC,fun w hw => ?_⟩
  filter_upwards [eventually_ge_atTop 2, h_tendsto.eventually_ge_atTop (‖w‖/c)]
    with K hK hh
  exact hz' K hK w hw ((div_le_iff₀ hc).mp hh |>.trans_eq (mul_comm _ _))

lemma good_real {C r : ℝ} {K : ℕ} (hr : 0 < r) (hg : Good C K r) :
    -C ≤ P K (E r) - (Real.log (h K) - Real.log r) ∧
    P K (E r) - (Real.log (h K) - Real.log r) ≤ C := by
  unfold Good at hg
  rw [real_T, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hg
  exact abs_le.mp hg

lemma params {l : ℕ} {C : ℝ} (hc : 0 < C) (hl : 4*C+100 ≤ (l:ℝ)) :
    0 < (l:ℝ) ∧ 1 ≤ A l ∧ 2 ≤ (N l:ℝ) ∧ A l ≤ N l ∧
    Real.log (A l) + 2*C + 68 ≤ (l:ℝ)^4 / 2 := by
  have hl' : 1 ≤ (l:ℝ) := by linarith
  have hl0 : 0 < (l:ℝ) := by linarith
  have ha : 1 ≤ A l := one_le_pow₀ hl'
  have hlog : Real.log (A l) ≤ 8*(l:ℝ) := by
    unfold A
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hl0]
  have hpow : 100*(l:ℝ) ≤ (l:ℝ)^4 := by
    have hs : (l:ℝ)^2 ≤ (l:ℝ)^4 := pow_le_pow_right₀ hl' (by norm_num)
    nlinarith
  have hn : 2 ≤ (N l:ℝ) := by linarith [logN l, Real.log_le_sub_one_of_pos (npos l)]
  have han : A l ≤ N l :=
    (Real.log_le_log_iff (by linarith : 0 < A l) (npos l)).mp (by linarith [logN l])
  exact ⟨hl0,ha,hn,han,by linarith⟩

end BandAux

open BandAux in
theorem bandEst_of_zetaEst (hz : ZetaEst) : BandEst := by
  obtain ⟨C,hc,hg⟩ := good hz
  unfold BandEst
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*C+100)] with l hl
  obtain ⟨hl0,ha,hn,han,hlog⟩ := params hc hl
  have ha0 : 0 < A l := by linarith
  have hn0 := npos l
  have hn1 : 1 ≤ (N l:ℝ) := by linarith
  have hgr (r : ℝ) (hr : 2 ≤ r) : ∀ᶠ K in atTop, Good C K r :=
    hg _ (by simpa using hr)
  have hw : ∀ᶠ K in atTop, ∀ k ∈ modes l, Good C K (W l k) := by
    apply (eventually_all_finset _).mpr
    intro k _
    apply hg
    simp [W]
    linarith
  filter_upwards [eventually_ge_atTop 2, center l, hgr (2*A l) (by linarith),
    hgr (N l) hn, hgr (2*N l) (by linarith), hw] with K hK hm hA hN hN2 hw'
  have h1 := good_real (by positivity) hA
  have h2 := good_real hn0 hN
  have h3 := good_real (by positivity) hN2
  rw [Real.log_mul (by norm_num) ha0.ne'] at h1
  rw [Real.log_mul (by norm_num) hn0.ne'] at h3
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨?_,?_,?_⟩
  · change _ ≤ BandAux.M K l
    linarith [lower hK hl0 hn1, logN l]
  · have hpos : 0 < Real.exp (l:ℝ) * (N l:ℝ) := by positivity
    apply (Real.log_le_log_iff (rotation_centerMass_pos K l) hpos).mp
    rw [Real.log_mul (Real.exp_pos _).ne' hn0.ne', Real.log_exp]
    linarith [upper hK han, Real.log_nonneg ha]
  · intro k hk
    obtain ⟨hs,hsw⟩ := norm_W l k ha0
    rw [Real.log_div ha0.ne' hs.ne']
    have hwk := (abs_le.mp (hw' k hk)).2
    linarith [cos_trim hK hl0 hn1 hk, Real.log_le_log hs hsw]

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17 ProbabilityTheory
open scoped Classical
namespace SM4

private theorem rc_coords (K : ℕ) :
    iIndepFun (fun (i : Fin (K+1)) (x : X K) => x i) (μ K) := by
  rw [μ_eq_pi]
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  exact iIndepFun_pi (μ := fun _ : Fin (K+1) => volume.restrict (Set.Icc (0 : ℝ) 1))
    (X := fun _ => @id ℝ) (fun _ => aemeasurable_id)

private theorem rc_meas {K l : ℕ} {Ω : Type} [MeasurableSpace Ω] (f : Ω → X K)
    (hf : ∀ p ∈ band K l, Measurable fun x => f x (Fin.ofNat (K+1) p)) :
    Measurable (fun x => rootSum K l (f x)) := by
  unfold rootSum
  apply Finset.measurable_sum
  intro p hp
  have he := hf p hp
  apply Measurable.log
  have hc : Continuous (fun u : ℝ => ‖1 + (q K l p : ℂ) * e (2*Real.pi*u)‖) := by
    unfold e
    fun_prop
  exact hc.measurable.comp he

private theorem rc_meas_on {K l : ℕ} (S : Set (Fin (K+1)))
    (hs : ∀ p ∈ band K l, Fin.ofNat (K+1) p ∈ S) :
    Measurable[MeasurableSpace.comap (fun (x : X K) (i : S) => x i) inferInstance]
      (rootSum K l) := by
  let r := fun (x : X K) (i : S) => x i
  exact @rc_meas K l (X K) (MeasurableSpace.comap r inferInstance) id
    (fun p hp => (measurable_pi_apply (⟨_, hs p hp⟩ : S)).comp (comap_measurable r))

private theorem rc_val {K l p : ℕ} (hp : p ∈ band K l) :
    (Fin.ofNat (K+1) p).val = p :=
  (Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt
    (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1))

-- Split the coordinates at 1 / N L. All later bands lie strictly below this cutoff.
private theorem rc_split (K L : ℕ) (E : Finset ℕ) (hE : ∀ l ∈ E, N L < l^4) :
    (μ K).real {x | ∀ l ∈ insert L E, -10*(l:ℝ) < rootSum K l x} =
      (μ K).real {x | -10*(L:ℝ) < rootSum K L x} *
      (μ K).real {x | ∀ l ∈ E, -10*(l:ℝ) < rootSum K l x} := by
  let S : Set (Fin (K+1)) := {i | 1/(N L:ℝ) ≤ y K i.val}
  have hi := (rc_coords K).indepFun_set S Sᶜ disjoint_compl_right
    (fun i => measurable_pi_apply i)
  have hS : ∀ p ∈ band K L, Fin.ofNat (K+1) p ∈ S := by
    intro p hp
    change 1/(N L:ℝ) ≤ y K (Fin.ofNat (K+1) p).val
    rw [rc_val hp]
    exact (mem_filter.mp hp).2.1
  have hT : ∀ l ∈ E, ∀ p ∈ band K l, Fin.ofNat (K+1) p ∈ Sᶜ := by
    intro l hl p hp
    change ¬ 1/(N L:ℝ) ≤ y K (Fin.ofNat (K+1) p).val
    rw [rc_val hp]
    have hN : 0 < N L := Nat.ceil_pos.mpr (Real.exp_pos _)
    exact not_le.mpr ((mem_filter.mp hp).2.2.trans_lt
      (one_div_lt_one_div_of_lt (by exact_mod_cast hN) (by exact_mod_cast hE l hl)))
  have hset : {x | ∀ l ∈ insert L E, -10*(l:ℝ) < rootSum K l x} =
      {x | -10*(L:ℝ) < rootSum K L x} ∩
      {x | ∀ l ∈ E, -10*(l:ℝ) < rootSum K l x} := by
    ext x
    simp
  rw [hset, Measure.real, Measure.real, Measure.real, hi.meas_inter, ENNReal.toReal_mul]
  · exact measurableSet_lt measurable_const (rc_meas_on S hS)
  · simp only [Set.ofPred_forall]
    exact E.measurableSet_biInter fun l hl =>
      measurableSet_lt measurable_const (rc_meas_on Sᶜ (hT l hl))

private theorem rc_single {K l : ℕ}
    (hl : 1/100 ≤ (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ)}) :
    (μ K).real {x | -10*(l:ℝ) < rootSum K l x} ≤ 99/100 := by
  have hm : Measurable (rootSum K l) :=
    rc_meas (K := K) (l := l) (id : X K → X K) (fun _ _ => measurable_pi_apply _)
  have hc : {x | -10*(l:ℝ) < rootSum K l x} =
      {x | rootSum K l x ≤ -10*(l:ℝ)}ᶜ := by
    ext x
    simp
  rw [hc, probReal_compl_eq_one_sub (measurableSet_le hm measurable_const)]
  linarith

/-- Choose the bands before K, with a geometric bound on the probability of missing all of them. -/
theorem rootCover_pow (m L : ℕ) :
    ∃ E : Finset ℕ, E.card = m ∧ (∀ l ∈ E, L ≤ l) ∧
    ∀ K, (∀ l ∈ E, 1/100 ≤ (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ)}) →
      (μ K).real {x | ∀ l ∈ E, -10*(l:ℝ) < rootSum K l x} ≤ (99/100:ℝ)^m := by
  induction m generalizing L with
  | zero =>
    refine ⟨∅, rfl, by simp, ?_⟩
    intro K _
    simp
  | succ m ih =>
    obtain ⟨E, hc, hL, hprob⟩ := ih (L + N L + 1)
    have hnot : L ∉ E := by
      intro h
      have := hL L h
      omega
    refine ⟨insert L E, by rw [card_insert_of_notMem hnot, hc], ?_, ?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | h
      · exact le_rfl
      · have := hL l h
        omega
    intro K h
    have hsep : ∀ l ∈ E, N L < l^4 := by
      intro l hl
      have := hL l hl
      have h1 : 1 ≤ l := by omega
      exact lt_of_lt_of_le (show N L < l by omega)
        (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ (4:ℕ) by decide))
    rw [rc_split K L E hsep, pow_succ']
    exact mul_le_mul (rc_single (h L (mem_insert_self L E)))
      (hprob K fun l hl => h l (mem_insert_of_mem hl)) measureReal_nonneg (by norm_num)

theorem rootCover :
    ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ L : ℕ, ∃ E : Finset ℕ,
    E.card = m ∧ (∀ l ∈ E, L ≤ l) ∧
    ∀ K, (∀ l ∈ E, 1/100 ≤ (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ)}) →
      (μ K).real {x | ∀ l ∈ E, -10*(l:ℝ) < rootSum K l x} ≤ δ := by
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (show (99/100:ℝ) < 1 by norm_num)
  refine ⟨m, ?_⟩
  intro L
  obtain ⟨E, hc, hL, hprob⟩ := rootCover_pow m L
  exact ⟨E, hc, hL, fun K h => (hprob K h).trans hm.le⟩

theorem rootCover_exists (δ : ℝ) (hδ : 0 < δ) (L : ℕ) :
    ∃ E : Finset ℕ, (∀ l ∈ E, L ≤ l) ∧
    ∀ K, (∀ l ∈ E, 1/100 ≤ (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ)}) →
      (μ K).real {x | ∀ l ∈ E, -10*(l:ℝ) < rootSum K l x} ≤ δ := by
  obtain ⟨_, h⟩ := rootCover δ hδ
  obtain ⟨E, _, hL, hprob⟩ := h L
  exact ⟨E, hL, hprob⟩

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace SM4

private def rootErr (K l : ℕ) (x : X K) : ℝ :=
  ∑ p ∈ band K l, logRem (q K l p : ℂ) (x (Fin.ofNat (K+1) p))

private lemma rootErr_eq (K l : ℕ) (x : X K) :
    rootErr K l x = rootSum K l x - ∑ p ∈ band K l, q K l p * (ph K x p).re := by
  unfold rootErr rootSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold logRem ph
  rw [mul_comm _ (q K l p : ℂ)]
  simp [Complex.mul_re]

private lemma rootErr_bad {K l : ℕ}
    (hp : ∀ p ∈ band K l, p ≤ K)
    (hq : ∀ p ∈ band K l, 0 ≤ q K l p ∧ q K l p ≤ 1/100)
    (hc : ∑ p ∈ band K l, q K l p ^ 3 ≤ 1/10000) :
    (μ K).real {x | 1 ≤ rootErr K l x ^ 2} ≤ 1/100 := by
  have hn (p : ℕ) (h : p ∈ band K l) : ‖(q K l p : ℂ)‖ = q K l p := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq p h).1]
  have ha (p : ℕ) (h : p ∈ band K l) : ‖(q K l p : ℂ)‖ ≤ 3/4 := by
    rw [hn p h]
    exact (hq p h).2.trans (by norm_num)
  have hcts : Continuous (rootErr K l) :=
    continuous_finsetSum (band K l) fun p h =>
      (continuous_logRem (ha p h)).comp (continuous_apply (Fin.ofNat (K+1) p))
  have hi : Integrable (fun x => rootErr K l x ^ 2) (μ K) := Narrow.ci (hcts.pow 2)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => sq_nonneg (rootErr K l x)) hi 1
  rw [one_mul] at hm
  refine hm.trans ?_
  calc
    _ ≤ ∑ p ∈ band K l, (10 * (q K l p)^2)^2 := by
      refine coord_sq_sum_le (band K l) (fun p => logRem (q K l p : ℂ))
        (fun p => 10 * (q K l p)^2) hp
        (fun p h => (continuous_logRem (ha p h)).measurable)
        (fun p h => integral_logRem (ha p h)) ?_
      intro p h t
      simpa only [hn p h] using abs_logRem_le (ha p h) t
    _ = 100 * ∑ p ∈ band K l, q K l p ^ 4 := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun p _ => by ring
    _ ≤ 100 * ∑ p ∈ band K l, q K l p ^ 3 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p h => ?_) (by norm_num)
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (hq p h).1 3) ((hq p h).2.trans (by norm_num))
    _ ≤ 1/100 := by linarith only [hc]

private lemma root_sqrt_bound {l V : ℝ} (hl : 100 ≤ l) (hv : l^4/2 ≤ V) :
    10*l + 2 ≤ Real.sqrt V / 4 := by
  have hs : l^2/2 ≤ Real.sqrt V := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hv, sq_nonneg (l^2)]
  nlinarith only [hs, hl, sq_nonneg (l - 100)]

theorem rootEst_of_bandEst (hB : BandEst) : RootEst := by
  unfold BandEst at hB
  unfold RootEst
  filter_upwards [hB, eventually_ge_atTop 100] with l hb hl
  filter_upwards [hb, band_q_cube_eventually l] with K hK hq
  let V := ∑ p ∈ band K l, q K l p ^ 2
  let Y (x : X K) := ∑ p ∈ band K l, q K l p * (ph K x p).re
  have hp : ∀ p ∈ band K l, p ≤ K := fun p h => (hq.1 p h).2.1
  have hl' : 100 ≤ (l : ℝ) := by exact_mod_cast hl
  have hv : 0 < V := lt_of_lt_of_le (by have : 0 < (l : ℝ) := by linarith
                                        positivity) hK.1
  have hs : 10*(l : ℝ) + 2 ≤ Real.sqrt V / 4 := root_sqrt_bound hl' hK.1
  have hY : 1/50 ≤ (μ K).real {x | Y x ≤ -Real.sqrt V / 4} :=
    ph_re_lower_tail (band K l) (q K l) hp hv
  have hr := rootErr_bad hp (fun p h => (hq.1 p h).2.2) hq.2
  have hsub : {x | Y x ≤ -Real.sqrt V / 4} ⊆
      {x | rootSum K l x ≤ -10*(l : ℝ)} ∪ {x | 1 ≤ rootErr K l x ^ 2} := by
    intro x hx
    change Y x ≤ -Real.sqrt V / 4 at hx
    apply or_iff_not_imp_right.mpr
    intro he
    change ¬ 1 ≤ rootErr K l x ^ 2 at he
    have he' : rootErr K l x < 1 := by
      nlinarith only [lt_of_not_ge he, sq_nonneg (rootErr K l x - 1)]
    have heq : rootErr K l x = rootSum K l x - Y x := rootErr_eq K l x
    change rootSum K l x ≤ -10*(l : ℝ)
    linarith only [heq, he', hx, hs]
  have hu := (hY.trans (measureReal_mono hsub)).trans (measureReal_union_le _ _)
  linarith only [hu, hr]

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter V17 Finset
namespace SM4

private theorem ngscalar_bounds {u H t : ℝ} (hu : 400000000 ≤ u)
    (hlog : u ≤ 10 * Real.log H) (hH : 1 ≤ H) (ht : t = 100 * u) :
    let R := Real.exp (u / 1000)
    (R ^ 2)⁻¹ + t * (R * (1 + t) / Real.sqrt H * (R * H ^ (1/4 : ℝ)) +
      10 * (Real.exp u)⁻¹) < R⁻¹ := by
  intro R
  have hpos : 0 < H := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hR : 0 < R := Real.exp_pos _
  have h10 : 10 ≤ R := by
    exact le_trans (by linarith : 10 ≤ u / 1000 + 1) (Real.add_one_le_exp _)
  have htR : 1 + t ≤ R := by
    calc
      1 + t ≤ (u / 2000 + 1) ^ 2 := by
        nlinarith only [ht, mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u by linarith)]
      _ ≤ Real.exp (u / 2000) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) 2
      _ = R := by
        rw [← Real.exp_nat_mul]
        unfold R
        congr 1
        push_cast
        ring
  have ht1 : t ≤ R := by linarith
  have hrpow : H ^ (1/4 : ℝ) / Real.sqrt H ≤ Real.exp (-u / 40) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos,
      ← Real.exp_sub, Real.exp_le_exp]
    linarith
  have herr : t * (R * (1 + t) / Real.sqrt H * (R * H ^ (1/4 : ℝ))) ≤ (R ^ 2)⁻¹ := by
    calc
      _ = t * (1 + t) * R ^ 2 * (H ^ (1/4 : ℝ) / Real.sqrt H) := by ring
      _ ≤ R * R * R ^ 2 * Real.exp (-u / 40) := by gcongr
      _ = R ^ 4 * Real.exp (-u / 40) := by ring
      _ ≤ (R ^ 2)⁻¹ := by
        unfold R
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg,
          Real.exp_le_exp]
        push_cast
        linarith
  have hmain : t * (10 * (Real.exp u)⁻¹) ≤ (R ^ 2)⁻¹ := by
    calc
      _ ≤ R * (R * (Real.exp u)⁻¹) := by gcongr
      _ = R ^ 2 * (Real.exp u)⁻¹ := by ring
      _ ≤ (R ^ 2)⁻¹ := by
        unfold R
        rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_neg,
          Real.exp_le_exp]
        push_cast
        linarith
  have hgap : 3 * (R ^ 2)⁻¹ < R⁻¹ := by
    rw [mul_inv_lt_iff₀ (by positivity : 0 < R ^ 2), sq, ← mul_assoc, inv_mul_cancel₀ hR.ne',
      one_mul]
    linarith
  rw [mul_add]
  linarith only [herr, hmain, hgap]

theorem ngscalar :
    ∀ᶠ u : ℝ in atTop, ∀ K m : ℕ, u ≤ 10 * Real.log (h K) → 1 ≤ h K →
      ∀ x : X K, 0 < S K x → D K x ≠ 0 →
      let s : ℂ := ((100 * u : ℝ) : ℂ)
      let R := Real.exp (u / 1000)
      prodL K x s ≠ 0 →
      ‖sample K m x s‖ ≤ 10 * S K x →
      ‖D K x / prodL K x s‖ ≤ R →
      ‖(s * test K x s - prodL K x s) / D K x‖ ≤ (R ^ 2)⁻¹ →
      ‖(D K x)⁻¹‖ ≤ R * (h K) ^ (1/4 : ℝ) →
      ‖test K x s - sample K m x s‖ ≤ R * (1 + ‖s‖) / Real.sqrt (h K) →
      Dratio K x < Real.exp u := by
  filter_upwards [eventually_ge_atTop (400000000 : ℝ)] with u hu
  intro K m hlog hH x hS hD s R hP hsample hquot herr hinv hdiff
  have ht : ‖s‖ = 100 * u := by
    unfold s
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 100 * u)]
  have hR : 0 < R := Real.exp_pos _
  have hlo : R⁻¹ ≤ ‖prodL K x s / D K x‖ := by
    apply inv_le_of_inv_le₀ (norm_pos_iff.mpr (div_ne_zero hP hD))
    rw [← norm_inv, inv_div]
    exact hquot
  by_contra! hbad
  have hsmall : S K x * ‖(D K x)⁻¹‖ ≤ (Real.exp u)⁻¹ := by
    rw [norm_inv, ← div_eq_mul_inv, ← inv_div]
    exact inv_anti₀ (Real.exp_pos _) hbad
  have htest : ‖test K x s‖ * ‖(D K x)⁻¹‖ ≤
      R * (1 + ‖s‖) / Real.sqrt (h K) * (R * (h K) ^ (1/4 : ℝ)) +
        10 * (Real.exp u)⁻¹ := by
    calc
      _ ≤ (‖test K x s - sample K m x s‖ + ‖sample K m x s‖) * ‖(D K x)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (norm_le_norm_sub_add _ _) (norm_nonneg _)
      _ = ‖test K x s - sample K m x s‖ * ‖(D K x)⁻¹‖ +
          ‖sample K m x s‖ * ‖(D K x)⁻¹‖ := by rw [add_mul]
      _ ≤ R * (1 + ‖s‖) / Real.sqrt (h K) * (R * (h K) ^ (1/4 : ℝ)) +
          10 * S K x * ‖(D K x)⁻¹‖ := by gcongr
      _ ≤ _ := by rw [mul_assoc 10]; gcongr
  apply (not_lt_of_ge hlo)
  refine lt_of_le_of_lt (norm_le_norm_sub_add _ (s * test K x s / D K x)) ?_
  rw [norm_sub_rev, ← sub_div]
  have hid : ‖s * test K x s / D K x‖ = ‖s‖ * (‖test K x s‖ * ‖(D K x)⁻¹‖) := by
    rw [div_eq_mul_inv, norm_mul, norm_mul, mul_assoc]
  rw [hid]
  exact lt_of_le_of_lt (add_le_add herr (mul_le_mul_of_nonneg_left htest (norm_nonneg _)))
    (ngscalar_bounds hu hlog hH ht)

end SM4
end
end
