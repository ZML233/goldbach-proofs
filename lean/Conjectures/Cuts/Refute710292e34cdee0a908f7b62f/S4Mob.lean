import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Tilt
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.B16Twist
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Mult

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical ComplexConjugate ENNReal
namespace SM4

private def mZ (u : ℝ) : ℂ := e (2 * Real.pi * u)
private def mD (q u : ℝ) : ℂ := 1 - (q : ℂ) * mZ u
private def mT (q u : ℝ) : ℝ := u - (mD q u).arg / Real.pi
private def mW (q : ℝ) (z : ℂ) : ℝ := (1 - q^2) / ‖1 - (q : ℂ) * z‖^2

private lemma mZ_norm (u : ℝ) : ‖mZ u‖ = 1 := by
  simp [mZ, e, Complex.norm_exp]

private lemma mD_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (u : ℝ) :
    0 < (mD q u).re := by
  have h := Complex.re_le_norm ((q : ℂ) * mZ u)
  rw [norm_mul, mZ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at h
  rw [mD, Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr (h.trans_lt h1)

private lemma mD_ne {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (u : ℝ) :
    mD q u ≠ 0 := by
  intro h
  have hp := mD_pos h0 h1 u
  simp [h] at hp

private lemma mD_deriv (q u : ℝ) :
    HasDerivAt (mD q) ((mD q u - 1) * (2 * (Real.pi : ℂ) * Complex.I)) u := by
  have hu := ((hasDerivAt_id' u).const_mul (2 * Real.pi)).ofReal_comp
  have he := (hu.const_mul Complex.I).cexp
  have hd := (he.const_mul (q : ℂ)).const_sub (1 : ℂ)
  convert hd using 1
  · rfl
  · unfold mD mZ e
    push_cast
    ring

private lemma mT_calc {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (u : ℝ) :
    1 - (((mD q u - 1) * (2 * (Real.pi : ℂ) * Complex.I)) / mD q u).im / Real.pi =
      mW q (mZ u) := by
  let d := mD q u
  have hd : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (mD_ne h0 h1 u)
  have hq : ‖d - 1‖ = q := by
    simp [d, mD, mZ_norm, abs_of_nonneg h0]
  have hsq : ‖d - 1‖^2 = q^2 := congrArg (fun t : ℝ => t^2) hq
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im] at hsq
  change 1 - (((d - 1) * (2 * (Real.pi : ℂ) * Complex.I)) / d).im / Real.pi =
    (1 - q^2) / ‖d‖^2
  rw [Complex.div_im, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, add_zero,
    sub_zero, zero_sub]
  have hpi := Real.pi_ne_zero
  field_simp
  simp only [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

private lemma mT_deriv {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (u : ℝ) :
    HasDerivAt (mT q) (mW q (mZ u)) u := by
  have hl := (mD_deriv q u).clog_real
    (Complex.mem_slitPlane_iff.mpr (Or.inl (mD_pos h0 h1 u)))
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hl
  simp only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] at hi
  rw [← mT_calc h0 h1 u]
  exact (hasDerivAt_id' u).sub (hi.div_const Real.pi)

private lemma mZ_inv_phase {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (u : ℝ) :
    mZ (mT q u) = (mZ u - q) / mD q u := by
  have hlog : Complex.I * ((2 * Real.pi * mT q u : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) +
        (conj (Complex.log (mD q u)) - Complex.log (mD q u)) := by
    have hc : conj (Complex.log (mD q u)) - Complex.log (mD q u) =
        -2 * ((mD q u).arg : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_im]
      ring
    rw [hc, mT]
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  have hmul : mZ u * conj (mZ u) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mZ_norm]
    norm_num
  change Complex.exp (Complex.I * ((2 * Real.pi * mT q u : ℝ) : ℂ)) = _
  rw [hlog, Complex.exp_add, Complex.exp_sub, Complex.exp_conj,
    Complex.exp_log (mD_ne h0 h1 u)]
  change mZ u * (conj (mD q u) / mD q u) = _
  rw [← mul_div_assoc]
  congr 1
  rw [mD, map_sub, map_one, map_mul, Complex.conj_ofReal, mul_sub, mul_one,
    mul_left_comm (mZ u) (q : ℂ), hmul, mul_one]

private lemma mZ_mob_inv {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (u : ℝ) :
    mob q (mZ (mT q u)) = mZ u := by
  have hd := mD_ne h0 h1 u
  have hq : (1 : ℂ) - (q : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - q^2 ≠ 0 by nlinarith)
  rw [mZ_inv_phase h0 h1, mob, div_add' _ _ _ hd, ← mul_div_assoc, one_add_div hd,
    div_div_div_cancel_right₀ hd]
  rw [show mD q u + (q : ℂ) * (mZ u - q) = 1 - (q : ℂ)^2 by unfold mD; ring]
  apply (div_eq_iff hq).mpr
  unfold mD
  ring

private lemma mT_endpoints {q : ℝ} (h1 : q < 1) : mT q 0 = 0 ∧ mT q 1 = 1 := by
  have hz : mZ 0 = 1 := by simp [mZ, e]
  have ho : mZ 1 = 1 := by
    simp only [mZ, e, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_comm, Complex.exp_two_pi_mul_I]
  have ha : (1 - (q : ℂ)).arg = 0 := by
    simpa using Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr h1.le)
  simp [mT, mD, hz, ho, ha]

private lemma mT_change {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Icc (0 : ℝ) 1, g u =
    ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mW q (mZ u)) * g (mT q u) := by
  have hd : Differentiable ℝ (mT q) := fun u => (mT_deriv h0 h1 u).differentiableAt
  have hm : Monotone (mT q) := by
    apply monotone_of_deriv_nonneg hd
    intro u
    rw [(mT_deriv h0 h1 u).deriv, mW]
    exact div_nonneg (by nlinarith) (sq_nonneg _)
  have hIm := hd.continuous.continuousOn.image_Icc_of_monotoneOn
    (show (0 : ℝ) ≤ 1 by norm_num) (hm.monotoneOn _)
  rw [(mT_endpoints h1).1, (mT_endpoints h1).2] at hIm
  have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (s := Set.Icc (0 : ℝ) 1) (f := mT q) (f' := fun u => mW q (mZ u))
    measurableSet_Icc (fun u _ => (mT_deriv h0 h1 u).hasDerivWithinAt)
    (hm.monotoneOn _) g
  rw [hIm] at h
  exact h

theorem map_mob_phase {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Measure.map (fun u : ℝ => mob q (e (2 * Real.pi * u)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) =
    (Measure.map (fun u : ℝ => e (2 * Real.pi * u))
      (volume.restrict (Set.Icc (0 : ℝ) 1))).withDensity
      (fun z : ℂ => ENNReal.ofReal ((1 - q^2) / ‖1 - (q : ℂ) * z‖^2)) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let w : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (mW q z)
  change Measure.map (fun u => mob q (mZ u)) μ₁ = (Measure.map mZ μ₁).withDensity w
  have hz : Measurable mZ := by unfold mZ e; fun_prop
  have hm : Measurable (fun u => mob q (mZ u)) := by unfold mob; fun_prop
  have hw : Measurable w := by unfold w mW; fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs),
    withDensity_apply w hs, setLIntegral_map hs hw hz, ← lintegral_indicator (hz hs)]
  rw [mT_change h0 h1]
  apply lintegral_congr
  intro u
  simp only [Set.indicator, Set.mem_preimage, mZ_mob_inv h0 h1, Pi.one_apply]
  split <;> simp [w]

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical

namespace SM4

section Rotation
variable {Y : Type*} {n : ℕ} {m η : ℝ}

/-- A single successful center controls every summand on the shorter interval. -/
private theorem rotation_pointwise
    (R : ℤ → Y → ℝ) (T : ℤ → Y → Y)
    (hR : ∀ k x, 0 ≤ R k x)
    (hshift : ∀ k j x, R k (T j x) = R (k+j) x)
    {b : ℝ} (hb : 0 ≤ b) (x : Y) :
    let S := {z | ∑ k ∈ Icc (-(n:ℤ)) (n:ℤ), R k z < b}
    ∑ i ∈ Ico (0:ℤ) (n:ℤ), S.indicator (R 0) (T i x) ≤ b := by
  intro S
  let J := Ico (0:ℤ) (n:ℤ)
  by_cases hx : ∃ j ∈ J, T j x ∈ S
  · obtain ⟨j, hj, hs⟩ := hx
    have hsub : J.image (fun i => i-j) ⊆ Icc (-(n:ℤ)) (n:ℤ) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      have hi' := mem_Ico.mp hi
      have hj' := mem_Ico.mp hj
      apply mem_Icc.mpr
      omega
    calc
      _ ≤ ∑ i ∈ J, R (i-j) (T j x) := by
        refine sum_le_sum fun i _ => ?_
        rw [hshift, sub_add_cancel]
        by_cases hi : T i x ∈ S
        · rw [Set.indicator_of_mem hi, hshift, zero_add]
        · rw [Set.indicator_of_notMem hi]
          exact hR _ _
      _ = ∑ k ∈ J.image (fun i => i-j), R k (T j x) :=
        by rw [sum_image (fun i _ i' _ he => sub_left_inj.mp he)]
      _ ≤ ∑ k ∈ Icc (-(n:ℤ)) (n:ℤ), R k (T j x) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hR k _)
      _ ≤ b := le_of_lt hs
  · rw [sum_eq_zero (fun i hi => Set.indicator_of_notMem
        (fun h => hx ⟨i, hi, h⟩) (R 0))]
    exact hb

/-- The mass at the center of a low-sum window, averaged under a stationary law. -/
theorem rotation_setIntegral_le [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (R : ℤ → Y → ℝ) (T : ℤ → Y → Y)
    (hR : ∀ k x, 0 ≤ R k x) (hi : ∀ k, Integrable (R k) ν)
    (hT : ∀ j, MeasurePreserving (T j) ν ν)
    (hshift : ∀ k j x, R k (T j x) = R (k+j) x)
    (hn : 0 < n) (hm : 0 < m) (hη : 0 < η) :
    (∫ x in {z | ∑ k ∈ Icc (-(n:ℤ)) (n:ℤ), R k z < η * (n:ℝ) * m},
      R 0 x ∂ν) ≤ η * m := by
  let b := η * (n:ℝ) * m
  let S := {z | ∑ k ∈ Icc (-(n:ℤ)) (n:ℤ), R k z < b}
  let J := Ico (0:ℤ) (n:ℤ)
  have hJ : J.card = n := by unfold J; rw [Int.card_Ico]; omega
  have hs : NullMeasurableSet S ν :=
    nullMeasurableSet_lt
      (integrable_finsetSum (Icc (-(n:ℤ)) (n:ℤ)) (f := R)
        (fun k _ => hi k)).aemeasurable aemeasurable_const
  let F := S.indicator (R 0)
  have hf : Integrable F ν := (hi 0).indicator₀ hs
  let g := fun j x => F (T j x)
  have hg : ∀ j ∈ J, Integrable (g j) ν :=
    fun j _ => (hT j).integrable_comp_of_integrable hf
  have heq (j : ℤ) : (∫ x, g j x ∂ν) = ∫ x in S, R 0 x ∂ν := by
    have hfm : AEStronglyMeasurable F (ν.map (T j)) := by
      rw [(hT j).map_eq]
      exact hf.aestronglyMeasurable
    unfold g
    rw [← integral_map (hT j).aemeasurable hfm, (hT j).map_eq]
    exact integral_indicator₀ hs
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  calc
    _ = ∑ j ∈ J, ∫ x, g j x ∂ν := by
      simp only [heq, sum_const, hJ, nsmul_eq_mul]
      rfl
    _ = ∫ x, ∑ j ∈ J, g j x ∂ν := (integral_finsetSum J hg).symm
    _ ≤ ∫ _ : Y, b ∂ν :=
      integral_mono (integrable_finsetSum J hg) (integrable_const b)
        (rotation_pointwise (n := n) R T hR hshift (show 0 ≤ b by unfold b; positivity))
    _ = (n:ℝ) * (η * m) := by
      simp [b]
      ring

end Rotation

/-- Rotate each band coordinate by the signed phase in turns. -/
def bandRotate (K l : ℕ) (j : ℤ) : X K → X K :=
  Am16Twist.rotate (band K l) (fun i => -(tau j) * y K i.val / (2 * Real.pi))

theorem bandRotate_mp (K l : ℕ) (j : ℤ) :
    MeasurePreserving (bandRotate K l j) (μ K) (μ K) :=
  Am16Twist.rotate_mp _ _

private lemma rotation_e_add (u v : ℝ) : e (u + v) = e u * e v := by
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

theorem ph_bandRotate {K l p : ℕ} (hp : p ∈ band K l) (j : ℤ) (x : X K) :
    ph K (bandRotate K l j x) p = mask K l p j * ph K x p := by
  have hpK := Nat.le_of_mem_primesLE (mem_filter.mp hp).1
  have he (u : ℝ) : e (2 * Real.pi * Int.fract u) = e (2 * Real.pi * u) := by
    simpa only [sub_zero] using Am16Twist.e_fract_sub u 0
  rw [ph, bandRotate, Am16Twist.rotate, Am16Twist.idx_val hpK, ite_eq_left hp, he,
    mul_add, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), rotation_e_add]
  rfl

theorem Rband_bandRotate (K l : ℕ) (k j : ℤ) (x : X K) :
    Rband K l (bandRotate K l j x) k = Rband K l x (k+j) := by
  have hmask (p : ℕ) : mask K l p (k+j) = mask K l p j * mask K l p k := by
    unfold mask
    rw [← rotation_e_add]
    congr 1
    unfold tau
    push_cast
    ring
  unfold Rband
  refine prod_congr rfl fun p hp => ?_
  rw [ph_bandRotate hp, hmask]
  congr 2
  ring

private lemma rotation_q {K l p : ℕ} (hp : p ∈ band K l) :
    0 ≤ q K l p ∧ q K l p < 1 := by
  have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp'.one_lt
  have hy : 0 ≤ y K p := le_trans (by positivity) (mem_filter.mp hp).2.1
  have hA : 0 ≤ A l := by unfold A; positivity
  have h2 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hy)
  unfold q
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (h2.trans_lt ?_)⟩
  rw [Real.lt_sqrt (by norm_num)]
  simpa using h1

theorem rotation_centerMass_pos (K l : ℕ) : 0 < centerMass K l := by
  refine prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr ?_)
  obtain ⟨h0, h1⟩ := rotation_q hp
  exact pow_lt_one₀ h0 h1 (by decide)

theorem rotation_Rband_continuous (K l : ℕ) (k : ℤ) :
    Continuous (fun x => Rband K l x k) := by
  unfold Rband
  refine continuous_finsetProd _ fun p hp => Continuous.inv₀ ?_ ?_
  · unfold ph e
    fun_prop
  · intro x
    apply sub_ne_zero.mpr
    intro he
    obtain ⟨h0, h1⟩ := rotation_q hp
    have hn := congrArg norm he
    have he' (u : ℝ) : ‖e u‖ = 1 := Complex.norm_exp_I_mul_ofReal u
    simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h0, ph, mask, he', mul_one] at hn
    exact h1.ne hn.symm

theorem rotation_Rband_integrable (K l : ℕ) (k : ℤ) :
    Integrable (fun x => ‖Rband K l x k‖ ^ 2) (μ K) :=
  ((rotation_Rband_continuous K l k).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

theorem Rband_rotation_le (K l : ℕ) {η : ℝ} (hη : 0 < η) :
    (∫ x in {z | ∑ k ∈ modes l, ‖Rband K l z k‖ ^ 2 < η * (N l:ℝ) * centerMass K l},
      ‖Rband K l x 0‖ ^ 2 ∂μ K) ≤ η * centerMass K l := by
  have hn : 0 < N l := Nat.ceil_pos.mpr (Real.exp_pos _)
  exact rotation_setIntegral_le (μ K) (fun k x => ‖Rband K l x k‖ ^ 2) (bandRotate K l)
    (fun _ _ => sq_nonneg _) (rotation_Rband_integrable K l) (bandRotate_mp K l)
    (fun k j x => by rw [Rband_bandRotate]) hn (rotation_centerMass_pos K l) hη

end SM4
end
end

section
noncomputable section
open V17 MeasureTheory Filter Finset
open scoped Classical Topology
namespace SM4

private lemma noise_band_info {K l p : ℕ} (hp : p ∈ band K l) :
    p.Prime ∧ p ≤ K :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).symm

private lemma noise_q_range {K l p : ℕ} (hp : p ∈ band K l) :
    0 ≤ q K l p ∧ q K l p ≤ 1 / Real.sqrt p := by
  have hy : 0 ≤ y K p := le_trans (by positivity) (mem_filter.mp hp).2.1
  have ha : 0 ≤ A l := by unfold A; positivity
  unfold q
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hy))
    (Real.sqrt_nonneg _)⟩

lemma noise_band_exp_lower {K l p : ℕ} (hh : 0 < h K) (hp : p ∈ band K l) :
    Real.exp (h K / (N l : ℝ)) ≤ (p : ℝ) := by
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (noise_band_info hp).1.pos
  apply (Real.le_log_iff_exp_le hpos).mp
  have hy : 1 / (N l : ℝ) ≤ Real.log p / h K := (mem_filter.mp hp).2.1
  convert (le_div_iff₀ hh).mp hy using 1
  ring

lemma noise_band_gt_eventually (l B : ℕ) :
    ∀ᶠ K in atTop, ∀ p ∈ band K l, B < p := by
  have hn : 0 < (N l : ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have ht : Tendsto (fun K => Real.exp (h K / (N l : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (h_tendsto.atTop_div_const hn)
  filter_upwards [h_tendsto.eventually_gt_atTop 0, ht.eventually_gt_atTop (B : ℝ)]
    with K hh hb p hp
  exact_mod_cast hb.trans_le (noise_band_exp_lower hh hp)

lemma band_q_eventually (l : ℕ) :
    ∀ᶠ K in atTop, ∀ p ∈ band K l,
      p.Prime ∧ p ≤ K ∧ 0 ≤ q K l p ∧ q K l p ≤ 1/100 := by
  filter_upwards [noise_band_gt_eventually l 10000] with K hK p hp
  obtain ⟨hpr,hpk⟩ := noise_band_info hp
  obtain ⟨hq,hq'⟩ := noise_q_range hp
  have hs : 100 ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact (hK p hp).le
  exact ⟨hpr,hpk,hq,hq'.trans (one_div_le_one_div_of_le (by norm_num) hs)⟩

private lemma noise_cube_majorant {K l p : ℕ} (hp : p ∈ band K l) :
    q K l p ^ 3 ≤ 1 / (p : ℝ) ^ (3/2 : ℝ) := by
  obtain ⟨hq,hq'⟩ := noise_q_range hp
  refine (pow_le_pow_left₀ hq hq' 3).trans_eq ?_
  rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    one_div]
  norm_num

lemma sum_q_cube_tendsto (l : ℕ) :
    Tendsto (fun K => ∑ p ∈ band K l, q K l p ^ 3) atTop (𝓝 0) := by
  have hsum : Summable (fun p : ℕ => 1 / (p : ℝ) ^ (3/2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hsum δ hδ
  filter_upwards [noise_band_gt_eventually l (s.sup id)] with K hK
  have hd : Disjoint (band K l) s := disjoint_left.mpr fun p hp hps =>
    (not_le_of_gt (hK p hp)) (le_sup (f := id) hps)
  have hnn : 0 ≤ ∑ p ∈ band K l, q K l p ^ 3 :=
    sum_nonneg fun p hp => pow_nonneg (noise_q_range hp).1 _
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact lt_of_le_of_lt (sum_le_sum fun _ hp => noise_cube_majorant hp)
    ((le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hs _ hd))

lemma sum_q_cube_eventually (l : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K in atTop, (∑ p ∈ band K l, q K l p ^ 3) ≤ δ :=
  (sum_q_cube_tendsto l).eventually (ge_mem_nhds hδ)

lemma band_q_cube_eventually (l : ℕ) :
    ∀ᶠ K in atTop, (∀ p ∈ band K l,
      p.Prime ∧ p ≤ K ∧ 0 ≤ q K l p ∧ q K l p ≤ 1/100) ∧
      (∑ p ∈ band K l, q K l p ^ 3) ≤ 1/10000 :=
  (band_q_eventually l).and (sum_q_cube_eventually l (by norm_num))

private lemma noise_mult_sq {K l p : ℕ} (hp : p ∈ band K l) (x : X K) :
    mult K x (p ^ 2) = ph K x p ^ 2 := by
  obtain ⟨hpr,hpk⟩ := noise_band_info hp
  let i := Fin.ofNat (K + 1) p
  have hi : i.val = p := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hpk)
  have harg : V17.arg K x p = x i := by
    unfold V17.arg
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · rw [hi, hpr.factorization_self, Nat.cast_one, one_mul]
    · intro j _ hji
      have hj : p ≠ j.val := fun he => hji (Fin.ext (he.symm.trans hi.symm))
      rw [hpr.factorization, Finsupp.single_eq_of_ne hj.symm, Nat.cast_zero, zero_mul]
  rw [pow_two p, mult_mul K x hpr.pos hpr.pos, ← pow_two, mult, harg]
  rfl

private def noiseFreq (K l : ℕ) := (band K l).image (fun p => p ^ 2)
private def noiseCoeff (K l : ℕ) (k : ℤ) (n : ℕ) : ℂ :=
  ((q K l (Nat.sqrt n) ^ 2 : ℝ) : ℂ) * (mask K l (Nat.sqrt n) k - 1)

private lemma noise_sum_image (K l : ℕ) {E : Type} [AddCommMonoid E] (f : ℕ → E) :
    ∑ n ∈ noiseFreq K l, f n = ∑ p ∈ band K l, f (p ^ 2) := by
  apply sum_image
  intro p _ r _ he
  simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt he

private lemma noise_as_re (K l : ℕ) (k : ℤ) (x : X K) :
    noise K l x k =
      (∑ n ∈ noiseFreq K l, noiseCoeff K l k n * mult K x n).re := by
  rw [noise_sum_image, Complex.re_sum, noise]
  refine sum_congr rfl fun p hp => ?_
  rw [noiseCoeff, Nat.sqrt_eq', noise_mult_sq hp, mul_assoc,
    mul_comm (mask K l p k - 1)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma noise_sq_integrable (K l : ℕ) (k : ℤ) :
    Integrable (fun x => noise K l x k ^ 2) (μ K) := by
  simp_rw [noise_as_re]
  exact ((Complex.continuous_re.comp (continuous_mult_sum K (noiseFreq K l) (noiseCoeff K l k))).pow 2).integrableOn_Icc

private lemma noise_parseval_bound (K l : ℕ) (k : ℤ) :
    (∫ x, noise K l x k ^ 2 ∂μ K) ≤ ∑ n ∈ noiseFreq K l, ‖noiseCoeff K l k n‖ ^ 2 := by
  have hs : ∀ n ∈ noiseFreq K l, 0 < n := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact pow_pos (noise_band_info hp).1.pos _
  have ht : ∀ n ∈ noiseFreq K l, ∀ r ∈ n.primeFactors, r ≤ K := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    rw [Nat.primeFactors_pow p (by decide : 2 ≠ 0)]
    exact fun _ hr => (Nat.le_of_mem_primeFactors hr).trans (noise_band_info hp).2
  rw [← mult_parseval K _ _ hs ht]
  refine integral_mono (noise_sq_integrable K l k) (integrable_mult_sum_norm_sq K _ _) ?_
  intro x
  simp only [noise_as_re]
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))

lemma noise_second_le (K l : ℕ) (k : ℤ) :
    (∫ x, noise K l x k ^ 2 ∂μ K) ≤ 4 * (∑ p ∈ band K l, q K l p ^ 3) := by
  refine (noise_parseval_bound K l k).trans ?_
  rw [noise_sum_image, Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hq := (noise_q_range hp).1
  have hq1 : q K l p ≤ 1 := by
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (noise_band_info hp).1.pos
    have hs : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt h1
    exact (noise_q_range hp).2.trans (one_div_le_one_div_of_le zero_lt_one hs |>.trans
      (by norm_num))
  have hm : ‖mask K l p k - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [mask, EulerTail.norm_e, norm_one]
    norm_num
  rw [noiseCoeff, Nat.sqrt_eq', norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (q K l p ^ 2 * 2) ^ 2 := by gcongr
    _ = 4 * q K l p ^ 3 * q K l p := by ring
    _ ≤ 4 * q K l p ^ 3 := mul_le_of_le_one_right (by positivity) hq1

lemma noise_second_tendsto (l : ℕ) (k : ℤ) :
    Tendsto (fun K => ∫ x, noise K l x k ^ 2 ∂μ K) atTop (𝓝 0) := by
  have ht := (sum_q_cube_tendsto l).const_mul (4 : ℝ)
  rw [mul_zero] at ht
  exact squeeze_zero (fun K => integral_nonneg fun x => sq_nonneg _)
    (fun K => noise_second_le K l k) ht

lemma noise_bad_le (K l : ℕ) :
    (μ K).real {x | ∃ k ∈ modes l, 1 < |noise K l x k|} ≤
      ∑ k ∈ modes l, ∫ x, noise K l x k ^ 2 ∂μ K := by
  let f (k : ℤ) (x : X K) := noise K l x k ^ 2
  have hi : ∀ k ∈ modes l, Integrable (f k) (μ K) :=
    fun k _ => noise_sq_integrable K l k
  have hn (x : X K) : 0 ≤ ∑ k ∈ modes l, f k x :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hsub : {x | ∃ k ∈ modes l, 1 < |noise K l x k|} ⊆
      {x | 1 ≤ ∑ k ∈ modes l, f k x} := by
    rintro x ⟨k,hk,hx⟩
    have hx' : 1 ≤ f k x := by
      have hh := pow_le_pow_left₀ zero_le_one hx.le 2
      simpa only [one_pow, sq_abs] using hh
    exact hx'.trans (single_le_sum (f := fun j => f j x) (fun j _ => sq_nonneg _) hk)
  refine (measureReal_mono (μ := μ K) hsub).trans ?_
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn)
    (integrable_finsetSum (modes l) (f := f) hi) 1
  rw [one_mul, integral_finsetSum _ hi] at hm
  exact hm

lemma noise_bad_tendsto (l : ℕ) :
    Tendsto (fun K => (μ K).real {x | ∃ k ∈ modes l, 1 < |noise K l x k|})
      atTop (𝓝 0) := by
  have ht := tendsto_finsetSum (modes l) (fun k _ => noise_second_tendsto l k)
  simp only [sum_const_zero] at ht
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun K => noise_bad_le K l) ht

lemma noise_bad_eventually (l : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K in atTop, (μ K).real {x | ∃ k ∈ modes l, 1 < |noise K l x k|} ≤ δ :=
  (noise_bad_tendsto l).eventually (ge_mem_nhds hδ)

lemma noise_bad_measure_eventually (l : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K in atTop, μ K {x | ∃ k ∈ modes l, 1 < |noise K l x k|} ≤ ENNReal.ofReal δ := by
  filter_upwards [noise_bad_eventually l hδ] with K hK
  have hm := ENNReal.ofReal_le_ofReal hK
  rw [ofReal_measureReal (measure_ne_top (μ K) _)] at hm
  exact hm

end SM4
end
end

section
noncomputable section
open V17 MeasureTheory Filter Finset
open scoped Classical
namespace SM4

private lemma tilt_log_row {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    (∑ p ∈ Nat.primesLE K with p ∣ m, Real.log p) ≤ Real.log K := by
  have hs : (Nat.primesLE K).filter (fun p => p ∣ m) = m.primeFactors := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hm.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hm h.2.1).trans hmK, h.1⟩, h.2.1⟩⟩
  have hp : ∀ p ∈ m.primeFactors, 0 < (p : ℝ) := fun p h =>
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  rw [hs, ← Real.log_prod (f := fun p : ℕ => (p : ℝ)) (fun p h => (hp p h).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr ((Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)).trans hmK)

private lemma tilt_log_double (K : ℕ) :
    (∑ p ∈ Nat.primesLE K, ((K / p : ℕ) : ℝ) * Real.log p) ≤
      (K : ℝ) * Real.log K := by
  calc
    _ = ∑ p ∈ Nat.primesLE K, ∑ m ∈ Ioc 0 K, if p ∣ m then Real.log p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ m ∈ Ioc 0 K, ∑ p ∈ Nat.primesLE K with p ∣ m, Real.log p := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _m ∈ Ioc 0 K, Real.log K := by
      refine sum_le_sum fun m hm => ?_
      exact tilt_log_row (mem_Ioc.mp hm).1 (mem_Ioc.mp hm).2
    _ = _ := by simp [nsmul_eq_mul]

private lemma tilt_log_term {K p : ℕ} (hp : p ∈ Nat.primesLE K) :
    (K : ℝ) * (Real.log p / (p : ℝ)) ≤ 2 * (((K / p : ℕ) : ℝ) * Real.log p) := by
  obtain ⟨hpK, hprime⟩ := Nat.mem_primesLE.mp hp
  have hq : 1 ≤ K / p := Nat.div_pos hpK hprime.pos
  have hn : K ≤ p * (2 * (K / p)) := by
    refine (Nat.lt_mul_div_succ K hprime.pos).le.trans (Nat.mul_le_mul_left _ ?_)
    omega
  have hr : (K : ℝ) ≤ (p : ℝ) * (2 * ((K / p : ℕ) : ℝ)) := by exact_mod_cast hn
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  rw [← mul_div_assoc, div_le_iff₀ hp']
  calc
    _ ≤ ((p : ℝ) * (2 * ((K / p : ℕ) : ℝ))) * Real.log p :=
      mul_le_mul_of_nonneg_right hr hl
    _ = _ := by ring

private lemma tilt_log_bound {K : ℕ} (hK : 0 < K) :
    (∑ p ∈ Nat.primesLE K, Real.log p / (p : ℝ)) ≤ 2 * Real.log K := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hK)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE K, 2 * (((K / p : ℕ) : ℝ) * Real.log p) :=
      sum_le_sum fun _ hp => tilt_log_term hp
    _ = 2 * (∑ p ∈ Nat.primesLE K, ((K / p : ℕ) : ℝ) * Real.log p) :=
      (Finset.mul_sum ..).symm
    _ ≤ 2 * ((K : ℝ) * Real.log K) := mul_le_mul_of_nonneg_left (tilt_log_double K) (by norm_num)
    _ = _ := by ring

theorem sum_log_div_prime_le {K : ℕ} (hK : 2 ≤ K) :
    (∑ p ∈ Nat.primesLE K, Real.log p / (p : ℝ)) ≤ 2 * Real.log K :=
  tilt_log_bound (by omega)

theorem sum_y_div_prime_le {K : ℕ} {d : ℝ} (hK : 2 ≤ K) (hd : 0 < d) (hd1 : d ≤ 1) :
    (∑ p ∈ Nat.primesLE K with y K p ≤ d, y K p / (p : ℝ)) ≤ 2 * d := by
  have hk : 1 < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hk0 : 0 < (K : ℝ) := zero_lt_one.trans hk
  have hl : 0 < Real.log K := Real.log_pos hk
  let M := ⌊(K : ℝ) ^ d⌋₊
  have hr : 1 ≤ (K : ℝ) ^ d := Real.one_le_rpow hk.le hd.le
  have hr0 : 0 ≤ (K : ℝ) ^ d := zero_le_one.trans hr
  have hm : 1 ≤ M := (Nat.le_floor_iff hr0).mpr (by simpa using hr)
  have hmr : (M : ℝ) ≤ (K : ℝ) ^ d := Nat.floor_le hr0
  have hmK : M ≤ K := Nat.cast_le (α := ℝ) |>.mp
    (hmr.trans (Real.rpow_le_self_of_one_le hk.le hd1))
  have hcut : (Nat.primesLE K).filter (fun p => y K p ≤ d) = Nat.primesLE M := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesLE]
    have hiff (hp : p.Prime) : y K p ≤ d ↔ p ≤ M := by
      unfold y V17.h
      rw [div_le_iff₀ hl, ← Real.le_rpow_iff_log_le (Nat.cast_pos.mpr hp.pos) hk0,
        Nat.le_floor_iff hr0]
    exact ⟨fun h => ⟨(hiff h.1.2).mp h.2, h.1.2⟩,
      fun h => ⟨⟨h.1.trans hmK, h.2⟩, (hiff h.2).mpr h.1⟩⟩
  have hlog : Real.log M ≤ d * Real.log K :=
    (Real.le_rpow_iff_log_le (Nat.cast_pos.mpr hm) hk0).mp hmr
  rw [hcut]
  calc
    _ = (∑ p ∈ Nat.primesLE M, Real.log p / (p : ℝ)) / Real.log K := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun p _ => ?_
      exact div_right_comm _ _ _
    _ ≤ 2 * d := by
      apply (div_le_iff₀ hl).mpr
      rw [mul_assoc]
      exact (tilt_log_bound hm).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))

theorem sum_y_sq_div_prime_le {K : ℕ} {d : ℝ} (hK : 2 ≤ K) (hd : 0 < d) (hd1 : d ≤ 1) :
    (∑ p ∈ Nat.primesLE K with y K p ≤ d, (y K p)^2 / (p : ℝ)) ≤ 2 * d^2 := by
  calc
    _ ≤ d * (∑ p ∈ Nat.primesLE K with y K p ≤ d, y K p / (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hmem, hpd⟩ := mem_filter.mp hp
      have hp1 := (Nat.mem_primesLE.mp hmem).2.one_le
      have hy : 0 ≤ y K p := div_nonneg
        (Real.log_nonneg (by exact_mod_cast hp1))
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega)))
      rw [sq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpd hy) (Nat.cast_nonneg _)
    _ ≤ d * (2 * d) := mul_le_mul_of_nonneg_left (sum_y_div_prime_le hK hd hd1) hd.le
    _ = _ := by ring

end SM4
end
end
