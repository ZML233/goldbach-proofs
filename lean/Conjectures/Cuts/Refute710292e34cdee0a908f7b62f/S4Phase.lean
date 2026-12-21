import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Orig
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.B16Twist
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.B16Base

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

variable {K n : ℕ}

/-- Translate the prime angles by the time parameter, in turns. -/
def shift (K : ℕ) (u : ℝ) : X K → X K :=
  Am16Twist.rotate (Nat.primesLE K) (fun i => -(u * Real.log i.val) / (2 * Real.pi))

theorem shift_mp (K : ℕ) (u : ℝ) :
    MeasurePreserving (shift K u) (μ K) (μ K) :=
  Am16Twist.rotate_mp _ _

private lemma shift_log_sum (hn : n ∈ Icc 1 K) :
    (∑ i : Fin (K+1), (n.factorization i.val : ℝ) * Real.log i.val) = Real.log n := by
  obtain ⟨hn, hnK⟩ := mem_Icc.mp hn
  rw [Fin.sum_univ_eq_sum_range (fun p => (n.factorization p : ℝ) * Real.log p)]
  have hs : n.primeFactors ⊆ range (K+1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hnK))
  rw [← sum_subset hs (by
    intro p _ hp
    rw [show n.factorization p = 0 from Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul])]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0), Nat.cast_prod]
  rw [Real.log_prod]
  · simp_rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

theorem mult_shift (u : ℝ) (x : X K) (hn : n ∈ Icc 1 K) :
    mult K (shift K u x) n = mult K x n * e (-(u * Real.log n)) := by
  let b := fun i : Fin (K+1) => -(u * Real.log i.val) / (2 * Real.pi) + x i
  let m : ℤ := ∑ i : Fin (K+1), (n.factorization i.val : ℤ) * ⌊b i⌋
  have he : 2 * Real.pi * arg K (shift K u x) n =
      2 * Real.pi * arg K x n + -(u * Real.log n) - (m:ℝ) * (2 * Real.pi) := by
    unfold arg
    rw [← shift_log_sum hn]
    dsimp only [m]
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_neg_distrib, sum_mul, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val.Prime
    · have hp : i.val ∈ Nat.primesLE K := Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ i.isLt, hi⟩
      simp only [shift, Am16Twist.rotate, ite_eq_left hp, b, Int.fract]
      field_simp
      ring
    · simp [Nat.factorization_eq_zero_of_not_prime n hi]
  unfold mult e
  rw [he, ← Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [show Complex.I * (2 * Real.pi * (arg K x n : ℂ) + -((u:ℂ) * Real.log n) -
       (m:ℂ) * (2 * Real.pi)) =
       Complex.I * (2 * Real.pi * (arg K x n : ℂ)) + Complex.I * -((u:ℂ) * Real.log n) -
         (m:ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma shift_a (u : ℝ) (x : X K) (hn : n ∈ Icc 1 K) :
    SM4.a K (shift K u x) n =
      SM4.a K x n * Complex.exp (-Complex.I * u * Real.log n) := by
  unfold SM4.a
  rw [mult_shift u x hn, e]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  rw [show Complex.I * -((u:ℂ) * Real.log n) = -Complex.I * u * Real.log n by ring]
  ring

private lemma shift_h_ne (hK : 2 ≤ K) : (h K : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr
    (Real.log_pos (by exact_mod_cast (show 1 < K by omega) : (1:ℝ) < K)).ne'

theorem H_shift (hK : 2 ≤ K) (u : ℝ) (x : X K) (z : ℂ) :
    H K (shift K u x) z = e (-(u * h K)) * H K x (z + (u:ℂ) * h K) := by
  unfold H
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [shift_a u x hn, mul_assoc, mul_left_comm (e _), ← Complex.exp_add, e, ← Complex.exp_add]
  unfold y
  push_cast
  have := shift_h_ne hK
  congr 2
  field_simp
  ring

theorem orig_F_exp (K : ℕ) (x : X K) (z : ℂ) :
    SM4Check.F K x z =
      ∑ n ∈ Icc 1 K, SM4.a K x n * Complex.exp (-Complex.I * z * Real.log n) := by
  unfold SM4Check.F
  dsimp only
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < n := (mem_Icc.mp hn).1
  have hp : 0 < (n:ℝ) := by positivity
  have hr : Complex.exp ((Real.log n : ℂ) / 2) = (Real.sqrt n : ℂ) := by
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div, ← Real.log_sqrt hp.le,
      ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  have ha : (∑ p : Fin (K+1), (n.factorization p.val:ℝ)*(2*Real.pi*x p)) =
      2 * Real.pi * arg K x n := by
    unfold arg
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [ha, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn'.ne' : (n:ℂ) ≠ 0),
    ← Complex.ofReal_natCast n, ← Complex.ofReal_log hp.le,
    show (Real.log n : ℂ) * (-1/2-Complex.I*z) =
      -Complex.I * z * Real.log n - (Real.log n : ℂ)/2 by ring,
    Complex.exp_sub, hr]
  unfold SM4.a mult e
  ring

private lemma shift_measurable_aux {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [SecondCountableTopology A]
    (f : A → ℂ → ℂ) (hc : Continuous (Function.uncurry f)) (b : ℝ) :
    Measurable (fun p : A × ℝ =>
      if f p.1 p.2 = 0 then (0:ℝ) else |b + (deriv (f p.1) p.2 / f p.1 p.2).im|) := by
  have hi : Measurable (fun p : A × ℝ => (p.1, (p.2 : ℂ))) :=
    measurable_fst.prodMk (Complex.measurable_ofReal.comp measurable_snd)
  have hm : Measurable (fun p : A × ℝ => f p.1 p.2) := hc.measurable.comp hi
  have hd : Measurable (fun p : A × ℝ => deriv (f p.1) (p.2:ℂ)) :=
    (measurable_deriv_with_param hc).comp hi
  have ha : Measurable (fun p : A × ℝ => b + (deriv (f p.1) p.2 / f p.1 p.2).im) :=
    (measurable_const (a := b)).add (Complex.measurable_im.comp (hd.div hm))
  exact Measurable.ite (measurableSet_eq_fun hm (measurable_const (a := (0:ℂ))))
    (measurable_const (a := (0:ℝ))) ha.norm

private lemma shift_F_continuous (K : ℕ) :
    Continuous (Function.uncurry (SM4Check.F K)) := by
  change Continuous (fun p : X K × ℂ => SM4Check.F K p.1 p.2)
  simp only [orig_F_exp, SM4.a, mult, e, arg]
  fun_prop

theorem centered_measurable (K : ℕ) :
    Measurable (Function.uncurry (SM4Check.centered K)) :=
  shift_measurable_aux (SM4Check.F K) (shift_F_continuous K) (Real.log K)

theorem sumF_shift (u : ℝ) (x : X K) :
    sumF K (shift K u x) = SM4Check.F K x u := by
  rw [orig_F_exp, sumF]
  exact sum_congr rfl fun _ hn => shift_a u x hn

theorem H_shift_orig_F (u : ℝ) (x : X K) (z : ℂ) :
    H K (shift K u x) z =
      Complex.exp (Complex.I * z) * SM4Check.F K x ((u:ℂ) + z / h K) := by
  rw [orig_F_exp, H, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [shift_a u x hn, mul_assoc, mul_left_comm (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
  unfold y
  rw [Complex.ofReal_div]
  congr 2
  ring


theorem deriv_H_shift (u : ℝ) (x : X K) :
    deriv (H K (shift K u x)) 0 =
      Complex.I * SM4Check.F K x u + deriv (SM4Check.F K x) u / (h K : ℂ) := by
  have hd : DifferentiableAt ℂ (SM4Check.F K x) (u:ℂ) := by
    rw [show SM4Check.F K x = _ from funext (orig_F_exp K x)]
    fun_prop
  have hin := ((hasDerivAt_id' (0 : ℂ)).div_const (h K : ℂ)).const_add (u:ℂ)
  have hf := hd.hasDerivAt.comp_of_eq (0:ℂ) hin (by simp)
  have hg := ((hasDerivAt_id' (0:ℂ)).const_mul Complex.I).cexp
  rw [show H K (shift K u x) = _ from funext (H_shift_orig_F u x)]
  simpa only [Function.comp_def, mul_zero, Complex.exp_zero, mul_one, one_mul,
    zero_div, add_zero, mul_one_div] using (hg.fun_mul hf).deriv

theorem centered_eq_speed_shift (hK : 2 ≤ K) (u : ℝ) (x : X K) :
    SM4Check.centered K x u = h K * speed K (shift K u x) := by
  have hp : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega) : (1:ℝ) < K)
  unfold SM4Check.centered SM4Check.speed speed
  rw [sumF_shift u x, deriv_H_shift]
  by_cases hz : SM4Check.F K x (u:ℂ) = 0
  · simp [hz]
  rw [ite_eq_right hz, add_div, mul_div_cancel_right₀ _ hz,
    div_right_comm, Complex.add_im, Complex.I_im, Complex.div_ofReal_im]
  conv_rhs => lhs; rw [← abs_of_pos hp]
  rw [← abs_mul, mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
  rfl

theorem centered_integral (hK : 2 ≤ K) (hi : Integrable (speed K) (μ K)) (u : ℝ) :
    Integrable (fun x => SM4Check.centered K x u) (μ K) ∧
    (∫ x, SM4Check.centered K x u ∂μ K) = h K * (∫ x, speed K x ∂μ K) := by
  have hm := shift_mp K u
  have ha : AEStronglyMeasurable (speed K) ((μ K).map (shift K u)) := by
    rw [hm.map_eq]
    exact hi.aestronglyMeasurable
  simp only [centered_eq_speed_shift hK]
  refine ⟨(hm.integrable_comp_of_integrable hi).const_mul (h K), ?_⟩
  rw [integral_const_mul, ← integral_map hm.aemeasurable ha, hm.map_eq]

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Topology ENNReal
namespace SM4

/-- The angle statistic is zero if either endpoint vanishes. -/
def meshSpeed (g : ℂ → ℂ) (n : ℕ) : ℝ :=
  let r := g ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) / g 0
  (n : ℝ) * |r.im| / ‖r‖

theorem tendsto_meshSpeed {g : ℂ → ℂ} (hd : DifferentiableAt ℂ g 0) (h0 : g 0 ≠ 0) :
    Tendsto (fun n : ℕ => 4 * meshSpeed g n) atTop (𝓝 |(deriv g 0 / g 0).im|) := by
  let z : ℕ → ℂ := fun n => ((1 / (4 * (n : ℝ)) : ℝ) : ℂ)
  let r : ℂ → ℂ := fun w => g w / g 0
  have hr : HasDerivAt r (deriv g 0 / g 0) 0 := hd.hasDerivAt.div_const (g 0)
  have hr0 : r 0 = 1 := div_self h0
  have ht : Tendsto (fun n : ℕ => 1 / (4 * (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).const_div_atTop 1
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def, z] using (Complex.continuous_ofReal.tendsto 0).comp ht
  have hzne : Tendsto z atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (by positivity : (1 / (4 * (n : ℝ)) : ℝ) ≠ 0)
  have hs : Tendsto (fun n => |(slope r 0 (z n)).im|) atTop (𝓝 |(deriv g 0 / g 0).im|) :=
    ((Complex.continuous_im.tendsto _).comp (hr.tendsto_slope.comp hzne)).abs
  have hn : Tendsto (fun n => ‖r (z n)‖) atTop (𝓝 1) := by
    simpa only [hr0, norm_one, Function.comp_apply] using (hr.continuousAt.tendsto.comp hz).norm
  have hlim := hs.div hn one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  change |(slope r 0 (z n)).im| / ‖r (z n)‖ =
    4 * ((n : ℝ) * |(r (z n)).im| / ‖r (z n)‖)
  have hinv : (z n)⁻¹ = ((4 * (n : ℝ) : ℝ) : ℂ) := by
    rw [show z n = ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_inv, one_div, inv_inv]
  rw [slope_def_field, sub_zero, div_eq_mul_inv _ (z n), hinv, hr0, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.sub_im, Complex.one_im,
    sub_zero, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))]
  ring

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Fatou for an a.e. limit with a uniform bound on the integrals of the norms. -/
theorem fatou_integral_norm {u : ℕ → Y → ℝ} {v : Y → ℝ} {B : ℝ}
    (hi : ∀ n, Integrable (u n) ν) (hb : ∀ n, (∫ x, ‖u n x‖ ∂ν) ≤ B)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Integrable v ν ∧ (∫ x, ‖v x‖ ∂ν) ≤ B := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) hl
  have hbound : (∫⁻ x, ‖v x‖ₑ ∂ν) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n => ‖u n x‖ₑ) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hl] with x hx using hx.eNorm.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖u n x‖ₑ ∂ν) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aemeasurable.eNorm)
      _ ≤ _ := by
        apply liminf_le_of_frequently_le'
        refine Frequently.of_forall fun n => ?_
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
        exact ENNReal.ofReal_le_ofReal (hb n)
  refine ⟨⟨hm, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩, ?_⟩
  have hB : 0 ≤ B := (integral_nonneg (fun x => norm_nonneg (u 0 x))).trans (hb 0)
  rw [integral_norm_eq_lintegral_eNorm hm]
  simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

theorem fatou_meshSpeed {f : Y → ℂ → ℂ} {C : ℝ}
    (hd : ∀ᵐ x ∂ν, DifferentiableAt ℂ (f x) 0) (h0 : ∀ᵐ x ∂ν, f x 0 ≠ 0)
    (hi : ∀ n : ℕ, 1 ≤ n → Integrable (fun x => meshSpeed (f x) n) ν)
    (hb : ∀ n : ℕ, 1 ≤ n → (∫ x, meshSpeed (f x) n ∂ν) ≤ C) :
    Integrable (fun x => |(deriv (f x) 0 / f x 0).im|) ν ∧
      (∫ x, |(deriv (f x) 0 / f x 0).im| ∂ν) ≤ 4 * C := by
  let u : ℕ → Y → ℝ := fun n x => 4 * meshSpeed (f x) (n + 1)
  let v : Y → ℝ := fun x => |(deriv (f x) 0 / f x 0).im|
  have hu : ∀ n, Integrable (u n) ν := fun n =>
    (hi (n + 1) (Nat.succ_pos n)).const_mul 4
  have hbu : ∀ n, (∫ x, ‖u n x‖ ∂ν) ≤ 4 * C := by
    intro n
    have hnn : ∀ x, 0 ≤ u n x := by
      intro x
      dsimp [u, meshSpeed]
      positivity
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    unfold u
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb (n + 1) (Nat.succ_pos n)) (by norm_num)
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
    filter_upwards [hd, h0] with x hx hx0
    exact (tendsto_meshSpeed hx hx0).comp (tendsto_add_atTop_nat 1)
  simpa only [v, Real.norm_eq_abs, abs_abs] using fatou_integral_norm hu hbu hl

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical Real ENNReal
namespace SM4
namespace SmallBall
open V17.Narrow Am16.Small

variable {K : ℕ}

def wave (w : ℂ) (u : ℝ) := ‖w‖ * Real.cos (w.arg + 2 * π * u)

lemma re_wave (w : ℂ) (u : ℝ) : (w * e (2 * π * u)).re = wave w u := by
  have he : w * e (2 * π * u) =
      (‖w‖ : ℂ) * Complex.exp (↑(w.arg + 2 * π * u) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I, e, mul_comm Complex.I]
  rw [he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rfl

lemma wave_mean (w : ℂ) : (∫ u, wave w u ∂uni) = 0 := by
  unfold wave
  rw [integral_const_mul, cos_mean, mul_zero]

lemma wave_sq (w : ℂ) : (∫ u, wave w u ^ 2 ∂uni) = ‖w‖ ^ 2 / 2 := by
  simp_rw [wave, mul_pow]
  rw [integral_const_mul, cos_sq_mean]
  ring

lemma wave_bound (w : ℂ) (u : ℝ) : |wave w u| ≤ ‖w‖ := by
  rw [wave, abs_mul, abs_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

variable (P : Finset (Fin (K+1))) (c : Fin (K+1) → ℂ)

def proj (x : X K) : ℝ := ∑ p ∈ P, wave (c p) (x p)

lemma proj_cont : Continuous (proj P c) := by
  unfold proj wave
  fun_prop

lemma proj_slice {p : Fin (K+1)} (hp : p ∈ P) (z : Fin K → ℝ) :
    ∃ a : ℝ, ∀ u, proj P c (ins p z u) = a + wave (c p) u := by
  refine ⟨∑ q ∈ P.erase p, wave (c q) (ins p z 0 q), fun u => ?_⟩
  rw [proj, ← sum_erase_add _ _ hp]
  have hi : ins p z u p = u := by simp [ins]
  rw [hi]
  refine congrArg (fun t : ℝ => t + wave (c p) u) ?_
  apply sum_congr rfl
  intro q hq
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (mem_erase.mp hq).1
  rw [← hj]
  simp [ins]

lemma proj_integral {f : X K → ℝ} (hf : Continuous f) :
    (∫ x, proj P c x * f x ∂μ K) =
      ∑ p ∈ P, ∫ x, wave (c p) (x p) * f x ∂μ K := by
  simp_rw [proj, sum_mul]
  rw [integral_finsetSum _ (fun i _ => ci (by unfold wave; fun_prop))]

lemma proj_var {p : Fin (K+1)} (hp : p ∈ P) :
    (∫ x, wave (c p) (x p) * proj P c x ∂μ K) ≤ ‖c p‖ ^ 2 / 2 := by
  have hs := proj_cont P c
  have hi : (∫ _ : X K, ‖c p‖ ^ 2 / 2 ∂μ K) = ‖c p‖ ^ 2 / 2 := by simp
  refine le_trans ?_ hi.le
  apply slice_le p (ci (by unfold wave; fun_prop)) (integrable_const _)
  intro z
  have := uni_prob
  obtain ⟨a,ha⟩ := proj_slice P c hp z
  have hi' (u : ℝ) : ins p z u p = u := by simp [ins]
  simp_rw [hi', ha]
  rw [affine (by unfold wave; fun_prop) (wave_mean (c p)), wave_sq]
  simp

lemma proj_clip (b : ℝ) {p : Fin (K+1)} (hp : p ∈ P) {δ : ℝ} (hd : ‖c p‖ ≤ δ)
    (r : ℝ) :
    ‖c p‖ ^ 2 / 2 * (μ K).real {x | |b + proj P c x| ≤ r} ≤
      ∫ x, wave (c p) (x p) * clip (r + 2 * δ) (b + proj P c x) ∂μ K := by
  have hy : Continuous (fun x => b + proj P c x) := continuous_const.add (proj_cont P c)
  rw [← integral_indicator_one (measurableSet_le hy.measurable.abs measurable_const),
    ← integral_const_mul]
  apply slice_le p ((prob_int hy r).const_mul _) (ci (by unfold wave clip proj; fun_prop))
  intro z
  rw [integral_const_mul, slice_prob _ hy]
  obtain ⟨a,ha⟩ := proj_slice P c hp z
  have hi (u : ℝ) : ins p z u p = u := by simp [ins]
  simp_rw [hi, ha, ← add_assoc b a, ← wave_sq (c p)]
  exact clip_section (by unfold wave; fun_prop) (wave_mean (c p))
    (fun u => (wave_bound (c p) u).trans hd) (b + a) r

lemma proj_coarse (b : ℝ) (hc : ∑ p ∈ P, ‖c p‖ ^ 2 = 1) {δ : ℝ}
    (hd : 0 ≤ δ) (hδ : ∀ p ∈ P, ‖c p‖ ≤ δ) (r : ℝ) (hr : 0 ≤ r) :
    (μ K).real {x | |b + proj P c x| ≤ r} ≤ 3 * (r + 2 * δ) := by
  let R := r + 2 * δ
  let S := proj P c
  have hs : Continuous S := proj_cont P c
  have ht : Continuous (fun x => clip R (b + S x)) := by unfold clip; fun_prop
  have hv0 : (∑ p ∈ P, ‖c p‖ ^ 2 / 2) = 1 / 2 := by rw [← sum_div, hc]
  have hv : (∫ x, S x * S x ∂μ K) ≤ 1 / 2 := by
    rw [proj_integral P c hs, ← hv0]
    exact sum_le_sum fun p hp => proj_var P c hp
  have hR : 0 ≤ R := by unfold R; positivity
  have he : 1 / 2 * (μ K).real {x | |b + S x| ≤ r} ≤ R * (1 / 2 + 1) := by
    calc
      _ ≤ ∫ x, S x * clip R (b + S x) ∂μ K := by
        rw [proj_integral P c ht, ← hv0, sum_mul]
        exact sum_le_sum fun p hp => proj_clip P c b hp (hδ p hp) r
      _ ≤ ∫ x, R * (S x * S x + 1) ∂μ K := by
        apply integral_mono (ci (hs.mul ht)) (ci (by fun_prop))
        intro x
        have hm : |S x| ≤ S x * S x + 1 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (S x - 1), sq_nonneg (S x + 1)]
        calc
          _ ≤ |S x * clip R (b + S x)| := le_abs_self _
          _ ≤ _ := by
            change _ ≤ R * (S x * S x + 1)
            rw [abs_mul, mul_comm R]
            exact mul_le_mul hm (clip_bound hR _) (abs_nonneg _) ((abs_nonneg _).trans hm)
      _ ≤ _ := by
        rw [integral_const_mul, integral_add (ci (f := fun x => S x * S x) (hs.mul hs))
          (integrable_const _), integral_const, probReal_univ, one_smul]
        exact mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) hR
  change (μ K).real {x | |b + S x| ≤ r} ≤ 3 * R
  linarith

lemma wave_large (w : ℂ) (b s : ℝ) (hs : 0 ≤ s) (hw : s ^ 2 < ‖w‖) :
    uni.real {u | |b + wave w u| ≤ s ^ 4} ≤ 8 * s := by
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt (sq_nonneg _) hw
  have hsub : {u | |b + wave w u| ≤ s ^ 4} ⊆
      {u | ‖jsPhase w.arg (↑(2 * b / ‖w‖)) u‖ ≤ (2 * s) ^ 2} := by
    intro u hu
    change |b + wave w u| ≤ s ^ 4 at hu
    change ‖jsPhase _ _ _‖ ≤ _
    rw [jsPhase, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      show 2 * b / ‖w‖ + 2 * Real.cos (w.arg + 2 * π * u) =
        2 * (b + wave w u) / ‖w‖ by unfold wave; field_simp,
      abs_div, abs_of_pos hw0, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ hw0]
    nlinarith [mul_le_mul_of_nonneg_left hw.le (sq_nonneg s), show 0 ≤ s ^ 4 by positivity]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans
    (jsPhase_small _ _ _ (sq_nonneg _)))).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (by positivity)]
  linarith

lemma proj_large (b s : ℝ) (hs : 0 ≤ s) {p : Fin (K+1)}
    (hp : p ∈ P) (hw : s ^ 2 < ‖c p‖) :
    (μ K).real {x | |b + proj P c x| ≤ s ^ 4} ≤ 8 * s := by
  have hy : Continuous (fun x => b + proj P c x) := continuous_const.add (proj_cont P c)
  have hi : (∫ _ : X K, 8 * s ∂μ K) = 8 * s := by simp
  refine le_trans ?_ hi.le
  rw [← integral_indicator_one (measurableSet_le hy.measurable.abs measurable_const)]
  apply slice_le p (prob_int hy _) (integrable_const _)
  intro z
  have := uni_prob
  rw [slice_prob _ hy, integral_const, probReal_univ, one_smul]
  obtain ⟨a,ha⟩ := proj_slice P c hp z
  simp_rw [ha, ← add_assoc b a]
  exact wave_large _ (b + a) s hs hw

end SmallBall

open SmallBall in
theorem independent_small (K : ℕ) (P : Finset (Fin (K+1))) (b : ℂ)
    (c : Fin (K+1) → ℂ) (hc : ∑ p ∈ P, ‖c p‖ ^ 2 = 1) (s : ℝ) (hs : 0 ≤ s) :
    (μ K).real {x | ‖b + ∑ p ∈ P, c p * e (2 * π * x p)‖ ≤ s ^ 4} ≤ 100 * s := by
  by_cases hs1 : 1 ≤ s
  · exact measureReal_le_one.trans (by linarith)
  have hsub : {x : X K | ‖b + ∑ p ∈ P, c p * e (2 * π * x p)‖ ≤ s ^ 4} ⊆
      {x | |b.re + proj P c x| ≤ s ^ 4} := by
    intro x hx
    have h := (Complex.abs_re_le_norm (b + ∑ p ∈ P, c p * e (2 * π * x p))).trans hx
    simpa only [Complex.add_re, Complex.re_sum, re_wave, proj, Set.mem_ofPred_eq] using h
  refine (measureReal_mono (μ := μ K) hsub).trans ?_
  by_cases hδ : ∀ p ∈ P, ‖c p‖ ≤ s ^ 2
  · refine (proj_coarse P c b.re hc (sq_nonneg s) hδ (s ^ 4) (by positivity)).trans ?_
    have h2 : s ^ 2 ≤ s := by nlinarith
    have h4 : s ^ 4 ≤ s ^ 2 := by nlinarith [sq_le_sq₀ (sq_nonneg s) hs |>.mpr h2]
    linarith
  · push Not at hδ
    obtain ⟨p,hp,hw⟩ := hδ
    exact (proj_large P c b.re s hs hp hw).trans (by linarith)

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

def primeSlice (X : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊X⌋₊ \ Nat.primesLE ⌊X/16⌋₊

lemma mem_primeSlice {X : ℝ} (hX : 0 ≤ X) {p : ℕ} :
    p ∈ primeSlice X ↔ p.Prime ∧ X / 16 < p ∧ (p : ℝ) ≤ X := by
  simp only [primeSlice, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hX,
    Nat.le_floor_iff (show 0 ≤ X / 16 by positivity), ← not_le]
  tauto

private lemma log16_le_four : Real.log 16 ≤ 4 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

private lemma eventually_pi_mul_log_le :
    ∀ᶠ X : ℝ in atTop, (Nat.primeCounting ⌊X⌋₊ : ℝ) * Real.log X ≤ 2 * X := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1/2 by norm_num)] with X hx he
  apply ((le_div_iff₀ (Real.log_pos hx)).mp he).trans
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  rw [Real.log_four_eq]
  linarith [Real.log_two_lt_d9]

private lemma pi_mul_log_ge {X : ℝ} (hx : 10 ≤ X) :
    X / 2 ≤ (Nat.primeCounting ⌊X⌋₊ : ℝ) * Real.log X := by
  have hf : 4 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hn : (4 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hf
  have hl := Real.log_pos (show 1 < (⌊X⌋₊ : ℝ) by linarith)
  have hp := (div_le_iff₀ hl).mp (Chebyshev.pi_ge_of_four_le hf)
  refine le_trans ?_ (hp.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith) (Nat.floor_le (by linarith))) (by positivity)))
  have hb : (3 : ℝ) / 5 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [Nat.lt_floor_add_one X, mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (⌊X⌋₊ : ℝ) by positivity)]

lemma eventually_primeSlice_card :
    ∀ᶠ X : ℝ in atTop, X/4 ≤ ((primeSlice X).card : ℝ) * Real.log X ∧
      ((primeSlice X).card : ℝ) * Real.log X ≤ 2*X := by
  have ht : Tendsto (fun X : ℝ => X / 16) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (10 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 8,
    eventually_pi_mul_log_le, ht.eventually eventually_pi_mul_log_le] with X hx hl hu hs
  have h0 : 0 < X := by linarith
  have hlog : Real.log X ≤ 2 * Real.log (X/16) := by
    rw [Real.log_div h0.ne' (by norm_num)]
    linarith [log16_le_four]
  have hsmall : (Nat.primeCounting ⌊X/16⌋₊ : ℝ) * Real.log X ≤ X/4 := by
    linarith [mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ (Nat.primeCounting ⌊X/16⌋₊ : ℝ) by positivity)]
  have hsub := Nat.primesLE_mono (Nat.floor_mono (show X/16 ≤ X by linarith))
  unfold primeSlice
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, sub_mul]
  constructor
  · linarith [pi_mul_log_ge hx]
  · exact (sub_le_self _ (mul_nonneg (by positivity) (by linarith))).trans hu

lemma eventually_primeSlice_mass :
    ∀ᶠ X : ℝ in atTop,
      (1/4) / Real.log X ≤ ∑ p ∈ primeSlice X, 1/(p : ℝ) ∧
      (∑ p ∈ primeSlice X, 1/(p : ℝ)) ≤ 32 / Real.log X := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_primeSlice_card] with X hx hc
  have h0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  constructor
  · calc
      _ ≤ ∑ _p ∈ primeSlice X, 1/X := by
        rw [sum_const, nsmul_eq_mul]
        field_simp
        linarith [hc.1]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_, h1, h2⟩ := (mem_primeSlice h0.le).mp hp
        exact one_div_le_one_div_of_le (by linarith) h2
  · calc
      _ ≤ ∑ _p ∈ primeSlice X, 1/(X/16) := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (by positivity) ((mem_primeSlice h0.le).mp hp).2.1.le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        field_simp
        linarith [hc.2]

lemma primeSlice_subset_big_cell {K : ℕ} (hk : 0 < K) (hb : 0 < h K)
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1/4) (hw : 4 ≤ (v-u) * h K) :
    primeSlice (Real.exp ((1-u) * h K)) ⊆
      (big K).filter (fun p => u ≤ 1-y K p ∧ 1-y K p < v) := by
  intro p hp
  obtain ⟨hpr, hlo, hhi⟩ := (mem_primeSlice (Real.exp_pos _).le).mp hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  have h1 := (Real.log_le_iff_le_exp hp0).mpr hhi
  have h2 := Real.log_lt_log (by positivity) hlo
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h2
  have hpk : p ≤ K := by
    have he : (p : ℝ) ≤ K := by
      apply (Real.log_le_log_iff hp0 (by exact_mod_cast hk)).mp
      change Real.log p ≤ h K
      linarith [mul_nonneg hu hb.le]
    exact_mod_cast he
  have h3 : y K p ≤ 1-u := (div_le_iff₀ hb).mpr h1
  have h4 : 1-v < y K p := (lt_div_iff₀ hb).mpr (by linarith [log16_le_four])
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpk, hpr⟩, by linarith⟩,
    by linarith, by linarith⟩

lemma eventually_big_cell_mass :
    ∀ᶠ K : ℕ in atTop, ∀ u v : ℝ, 0 ≤ u → v ≤ 1/4 → 4 ≤ (v-u) * h K →
      (1/4) / h K ≤ ∑ p ∈ big K with u ≤ 1-y K p ∧ 1-y K p < v, 1/(p : ℝ) := by
  obtain ⟨T, ht⟩ := eventually_atTop.1 eventually_primeSlice_mass
  have hlim : Tendsto (fun K => Real.exp (3/4 * h K)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (h_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3/4))
  filter_upwards [eventually_gt_atTop (0 : ℕ), h_tendsto.eventually_gt_atTop 0,
    hlim.eventually_ge_atTop T] with K hk hb hT u v hu hv hw
  have huv : u ≤ v := by
    by_contra! hnot
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnot.le) hb.le]
  have hc : 3/4 * h K ≤ (1-u) * h K :=
    mul_le_mul_of_nonneg_right (by linarith) hb.le
  have hm := (ht _ (hT.trans (Real.exp_le_exp.mpr hc))).1
  rw [Real.log_exp] at hm
  refine le_trans ?_ (hm.trans (sum_le_sum_of_subset_of_nonneg
    (primeSlice_subset_big_cell hk hb hu hv hw) (fun p _ _ => by positivity)))
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [mul_nonneg hu hb.le])

lemma eventually_big_grid :
    ∀ᶠ K : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ h K / 100 ≤ (m : ℝ) ∧ (m : ℝ) ≤ h K ∧
      ∀ i ∈ range m, (1/4) / h K ≤ ∑ p ∈ big K with
        (i : ℝ)/(4*m) ≤ 1-y K p ∧ 1-y K p < ((i : ℝ)+1)/(4*m), 1/(p : ℝ) := by
  filter_upwards [h_tendsto.eventually_ge_atTop 32, eventually_big_cell_mass] with K hb hcell
  let m := ⌊h K / 16⌋₊
  have h1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have h2 : (m : ℝ) ≤ h K / 16 := Nat.floor_le (by linarith)
  have h3 : h K / 16 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨m, h1, by linarith, by linarith, ?_⟩
  intro i hi
  have him : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  have hm : 0 < (m : ℝ) := by linarith
  have hd : 0 < 4 * (m : ℝ) := by positivity
  apply hcell _ _ (by positivity)
  · rw [div_le_iff₀ hd]
    linarith
  · rw [← sub_div, add_sub_cancel_left, div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith

end SM4
end
end
