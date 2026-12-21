import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Tilt

section
noncomputable section
open V17 MeasureTheory Filter Finset ProbabilityTheory
open scoped Classical
namespace SM4

def logGap (a b : ℂ) (x : ℝ) :=
  Real.log ‖1 - e (2 * Real.pi * x) * a‖ - Real.log ‖1 - e (2 * Real.pi * x) * b‖

def logRem (a : ℂ) (x : ℝ) :=
  Real.log ‖1 + e (2 * Real.pi * x) * a‖ - (e (2 * Real.pi * x) * a).re

lemma gap_norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simp [e, Complex.norm_exp]

lemma gap_lower {a w : ℂ} (ha : ‖a‖ ≤ 3/4) (hw : ‖w‖ ≤ 1) :
    1/4 ≤ ‖1 - w * a‖ := by
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_one, norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg a) hw]

lemma continuous_logPhase {a : ℂ} (ha : ‖a‖ ≤ 3/4) :
    Continuous (fun x : ℝ => Real.log ‖1 - e (2 * Real.pi * x) * a‖) := by
  apply Continuous.log
  · unfold e
    fun_prop
  · intro x
    exact ((by norm_num : (0 : ℝ) < 1/4).trans_le
      (gap_lower ha (gap_norm_e (2 * Real.pi * x)).le)).ne'

lemma integral_logPhase {a : ℂ} (ha : ‖a‖ ≤ 3/4) :
    (∫ x in Set.Icc (0 : ℝ) 1, Real.log ‖1 - e (2 * Real.pi * x) * a‖) = 0 := by
  let g : ℂ → ℂ := fun w => 1 - w * a
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 |(1 : ℝ)|) := by
    unfold g
    fun_prop
  have hne : ∀ w ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|, g w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/4).trans_le (gap_lower ha hw'))
  have hav := hg.circleAverage_log_norm_of_ne_zero hne
  let f : ℝ → ℝ := fun θ => Real.log ‖g (circleMap 0 1 θ)‖
  have hid (x : ℝ) : Real.log ‖1 - e (2 * Real.pi * x) * a‖ = f (2 * Real.pi * x) := by
    simp [f, g, circleMap, e, mul_comm Complex.I]
  simp_rw [hid]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left f Real.two_pi_pos.ne', mul_zero, mul_one]
  change Real.circleAverage (fun w => Real.log ‖g w‖) 0 1 = 0
  rw [hav]
  simp [g]

lemma continuous_logGap {a b : ℂ} (ha : ‖a‖ ≤ 3/4) (hb : ‖b‖ ≤ 3/4) :
    Continuous (logGap a b) :=
  (continuous_logPhase ha).sub (continuous_logPhase hb)

lemma integral_logGap {a b : ℂ} (ha : ‖a‖ ≤ 3/4) (hb : ‖b‖ ≤ 3/4) :
    (∫ x in Set.Icc (0 : ℝ) 1, logGap a b x) = 0 := by
  unfold logGap
  rw [integral_sub ((continuous_logPhase ha).continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_logPhase hb).continuousOn.integrableOn_compact isCompact_Icc),
    integral_logPhase ha, integral_logPhase hb, sub_zero]

lemma logGap_le {a b : ℂ} (ha : ‖a‖ ≤ 3/4) (hb : ‖b‖ ≤ 3/4) (x : ℝ) :
    logGap a b x ≤ 4 * ‖a - b‖ := by
  let w := e (2 * Real.pi * x)
  have hw : ‖w‖ = 1 := gap_norm_e _
  have hu : 0 < ‖1 - w * a‖ := (by norm_num : (0 : ℝ) < 1/4).trans_le (gap_lower ha hw.le)
  have hv : 0 < ‖1 - w * b‖ := (by norm_num : (0 : ℝ) < 1/4).trans_le (gap_lower hb hw.le)
  have hd := norm_sub_norm_le (1 - w * a) (1 - w * b)
  rw [sub_sub_sub_cancel_left, ← mul_sub, norm_mul, hw, one_mul, norm_sub_rev b a] at hd
  change Real.log ‖1 - w * a‖ - Real.log ‖1 - w * b‖ ≤ _
  rw [← Real.log_div hu.ne' hv.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hu hv)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hv]
  nlinarith [mul_le_mul_of_nonneg_left (gap_lower hb hw.le) (norm_nonneg (a-b))]

lemma abs_logGap_le {a b : ℂ} (ha : ‖a‖ ≤ 3/4) (hb : ‖b‖ ≤ 3/4) (x : ℝ) :
    |logGap a b x| ≤ 4 * ‖a - b‖ := by
  refine abs_le.mpr ⟨?_, logGap_le ha hb x⟩
  have h := logGap_le hb ha x
  rw [norm_sub_rev b a] at h
  unfold logGap at *
  linarith

lemma continuous_logPlus {a : ℂ} (ha : ‖a‖ ≤ 3/4) :
    Continuous (fun x : ℝ => Real.log ‖1 + e (2 * Real.pi * x) * a‖) := by
  simpa only [mul_neg, sub_neg_eq_add] using
    continuous_logPhase (a := -a) (by rwa [norm_neg])

lemma integral_logPlus {a : ℂ} (ha : ‖a‖ ≤ 3/4) :
    (∫ x in Set.Icc (0 : ℝ) 1, Real.log ‖1 + e (2 * Real.pi * x) * a‖) = 0 := by
  simpa only [mul_neg, sub_neg_eq_add] using
    integral_logPhase (a := -a) (by rwa [norm_neg])

lemma continuous_logRem {a : ℂ} (ha : ‖a‖ ≤ 3/4) : Continuous (logRem a) := by
  unfold logRem
  apply (continuous_logPlus ha).sub
  unfold e
  fun_prop

lemma integral_logRem {a : ℂ} (ha : ‖a‖ ≤ 3/4) :
    (∫ x in Set.Icc (0 : ℝ) 1, logRem a x) = 0 := by
  have he : (∫ x in Set.Icc (0 : ℝ) 1, e (2 * Real.pi * x)) = 0 := by
    simpa [Narrow.uni, Narrow.term] using Narrow.term_zero 1 0 1 one_ne_zero
  have hi : IntegrableOn (fun x : ℝ => e (2 * Real.pi * x) * a) (Set.Icc 0 1) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold e
    fun_prop
  unfold logRem
  have hir : IntegrableOn (fun x : ℝ => (e (2 * Real.pi * x) * a).re) (Set.Icc 0 1) := hi.re
  have hr : (∫ x in Set.Icc (0 : ℝ) 1, (e (2 * Real.pi * x) * a).re) = 0 := by
    exact (integral_re hi).trans (by rw [integral_mul_const, he, zero_mul]; rfl)
  rw [integral_sub ((continuous_logPlus ha).continuousOn.integrableOn_compact isCompact_Icc)
    hir, integral_logPlus ha, hr, sub_zero]

lemma abs_logRem_le_two {a : ℂ} (ha : ‖a‖ ≤ 3/4) (x : ℝ) :
    |logRem a x| ≤ 2 * ‖a‖^2 := by
  let z := e (2 * Real.pi * x) * a
  have hz : ‖z‖ = ‖a‖ := by unfold z; rw [norm_mul, gap_norm_e, one_mul]
  have hlt : ‖z‖ < 1 := by linarith
  have hi : (1 - ‖z‖)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖z‖)]
    linarith
  change |Real.log ‖1 + z‖ - z.re| ≤ _
  rw [← Complex.log_re, ← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  apply (Complex.norm_log_one_add_sub_self_le hlt).trans
  rw [hz] at hi ⊢
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖a‖)]

lemma abs_logRem_le {a : ℂ} (ha : ‖a‖ ≤ 3/4) (x : ℝ) :
    |logRem a x| ≤ 10 * ‖a‖^2 := by
  linarith [abs_logRem_le_two ha x, sq_nonneg ‖a‖]

lemma coord_gap_integral {K : ℕ} (i : Fin (K+1)) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x : X K, g (x i) ∂μ K) = ∫ t in Set.Icc (0 : ℝ) 1, g t := by
  have := Narrow.uni_prob
  rw [Narrow.cube]
  have he := measurePreserving_eval (fun _ : Fin (K+1) => Narrow.uni) i
  exact (integral_map he.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (by rw [he.map_eq]; rfl)

lemma coord_gap_cross {K : ℕ} {i j : Fin (K+1)} (hij : i ≠ j)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h0 : (∫ t in Set.Icc (0 : ℝ) 1, f t) = 0) :
    (∫ x : X K, f (x i) * g (x j) ∂μ K) = 0 := by
  have hi : iIndepFun (fun (i : Fin (K+1)) (x : X K) => x i) (μ K) := by
    have := Narrow.uni_prob
    rw [Narrow.cube]
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have he := (hi.indepFun hij).integral_fun_comp_mul_comp (f := f) (g := g)
    (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [he, coord_gap_integral i hf, h0, zero_mul]

lemma coord_sq_sum_eq {K : ℕ} (P : Finset ℕ) (f : ℕ → ℝ → ℝ) (B : ℕ → ℝ)
    (hP : ∀ p ∈ P, p ≤ K) (hf : ∀ p ∈ P, Measurable (f p))
    (h0 : ∀ p ∈ P, (∫ t in Set.Icc (0 : ℝ) 1, f p t) = 0)
    (hb : ∀ p ∈ P, ∀ t, |f p t| ≤ B p) :
    (∫ x : X K, (∑ p ∈ P, f p (x (Fin.ofNat (K+1) p)))^2 ∂μ K) =
      ∑ p ∈ P, ∫ t in Set.Icc (0 : ℝ) 1, (f p t)^2 := by
  let j : ℕ → Fin (K+1) := Fin.ofNat (K+1)
  let g (p r : ℕ) (x : X K) := f p (x (j p)) * f r (x (j r))
  have hj (p : ℕ) (hp : p ∈ P) : (j p).val = p :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hP p hp))
  have hi (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) : Integrable (g p r) (μ K) := by
    have hm : Measurable (g p r) :=
      ((hf p hp).comp (measurable_pi_apply (j p))).mul
        ((hf r hr).comp (measurable_pi_apply (j r)))
    apply Integrable.of_bound hm.aestronglyMeasurable (B p * B r)
    refine ae_of_all _ fun x => ?_
    unfold g
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb p hp _) (hb r hr _) (abs_nonneg _) ((abs_nonneg _).trans (hb p hp 0))
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  change (∫ x : X K, ∑ p ∈ P, ∑ r ∈ P, g p r x ∂μ K) = _
  rw [integral_finsetSum P (f := fun p x => ∑ r ∈ P, g p r x)
    (fun p hp => integrable_finsetSum P (f := g p) (hi p hp))]
  refine sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum P (f := g p) (hi p hp), sum_eq_single_of_mem p hp]
  · exact coord_gap_integral (j p) ((hf p hp).mul (hf p hp))
  · intro r hr hne
    have hpr : j p ≠ j r := by
      intro h
      exact hne ((hj r hr).symm.trans ((congrArg Fin.val h.symm).trans (hj p hp)))
    exact coord_gap_cross hpr (hf p hp) (hf r hr) (h0 p hp)

lemma coord_sq_sum_le {K : ℕ} (P : Finset ℕ) (f : ℕ → ℝ → ℝ) (B : ℕ → ℝ)
    (hP : ∀ p ∈ P, p ≤ K) (hf : ∀ p ∈ P, Measurable (f p))
    (h0 : ∀ p ∈ P, (∫ t in Set.Icc (0 : ℝ) 1, f p t) = 0)
    (hb : ∀ p ∈ P, ∀ t, |f p t| ≤ B p) :
    (∫ x : X K, (∑ p ∈ P, f p (x (Fin.ofNat (K+1) p)))^2 ∂μ K) ≤
      ∑ p ∈ P, (B p)^2 := by
  rw [coord_sq_sum_eq P f B hP hf h0 hb]
  refine sum_le_sum fun p hp => ?_
  have := Narrow.uni_prob
  change (∫ t, (f p t)^2 ∂Narrow.uni) ≤ _
  calc
    _ ≤ ∫ _ : ℝ, (B p)^2 ∂Narrow.uni := by
      apply integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg (f p t)) (integrable_const _)
      exact ae_of_all _ fun t => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb p hp t) 2
    _ = _ := by simp

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical Topology
namespace SM4

def primeZetaRe (s : ℂ) : ℝ :=
  ∑' n : ℕ, if n.Prime then ((n : ℂ) ^ (-s)).re else 0

def primeZetaErr : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

lemma primeZetaRe_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => ∑ p ∈ Nat.primesLE n, ((p : ℂ) ^ (-s)).re)
      atTop (𝓝 (primeZetaRe s)) := by
  have hu : Summable (fun n : ℕ => if n.Prime then ((n : ℂ) ^ (-s)).re else 0) := by
    refine Summable.of_norm_bounded (summable_riemannZetaSummand hs) ?_
    intro n
    split
    · rw [Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    · rw [norm_zero]
      exact norm_nonneg _
  simpa only [primeZetaRe, Nat.primesLE, Nat.primesBelow, sum_filter, Function.comp_def] using
    hu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma prime_cpow_bound {s : ℂ} (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ) ∧ ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Real.rpow_neg
      (Nat.cast_nonneg _), one_div]
    exact inv_anti₀ (by linarith : (0 : ℝ) < p)
      (Real.self_le_rpow_of_one_le (by linarith) hs.le)
  exact ⟨h1, h1.trans (one_div_le_one_div_of_le (by norm_num) h2)⟩

private lemma log_linear_err {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |z.re - Real.log ‖(1 - z)⁻¹‖| ≤ ‖z‖ ^ 2 := by
  rw [abs_sub_comm, ← Complex.log_re, ← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  apply (Complex.norm_log_one_sub_inv_sub_self_le (by linarith : ‖z‖ < 1)).trans
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖z‖)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)]

lemma primeZetaRe_log {s : ℂ} (hs : 1 < s.re) :
    |primeZetaRe s - Real.log ‖riemannZeta s‖| ≤ primeZetaErr := by
  have ht := ((riemannZeta_eulerProduct hs).comp (tendsto_add_atTop_nat 1)).norm.log
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs))
  apply le_of_tendsto ((primeZetaRe_limit hs).sub ht).abs
  filter_upwards with n
  change |(∑ p ∈ Nat.primesLE n, ((p : ℂ) ^ (-s)).re) -
    Real.log ‖∏ p ∈ Nat.primesLE n, (1 - (p : ℂ) ^ (-s))⁻¹‖| ≤ _
  have hne (p : ℕ) (hp : p ∈ Nat.primesLE n) : ‖(1 - (p : ℂ) ^ (-s))⁻¹‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply inv_ne_zero
    apply sub_ne_zero.mpr
    intro he
    have hh := (prime_cpow_bound hs (Nat.mem_primesLE.mp hp).2).2
    rw [← he, norm_one] at hh
    norm_num at hh
  rw [norm_prod, Real.log_prod hne, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  apply le_trans _ (hsum.sum_le_tsum (Nat.primesLE n) (by intros; positivity))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hb, hc⟩ := prime_cpow_bound hs (Nat.mem_primesLE.mp hp).2
  apply (log_linear_err hc).trans
  simpa only [div_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2

lemma zeta_residue_log :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 < s.re → ‖s - 1‖ ≤ c →
      |Real.log ‖riemannZeta s‖ + Real.log ‖s - 1‖| ≤ 1 := by
  have ht := riemannZeta_residue_one.norm.log (norm_ne_zero_iff.mpr one_ne_zero)
  rw [norm_one, Real.log_one] at ht
  have hu := ht.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))
  obtain ⟨d, hd, hd'⟩ := Metric.mem_nhdsWithin_iff.mp hu
  refine ⟨d / 2, by positivity, fun s hs hsd => ?_⟩
  have hs1 : s ≠ 1 := by
    intro he
    simp [he] at hs
  have hb : s ∈ Metric.ball (1 : ℂ) d ∩ ({1} : Set ℂ)ᶜ :=
    ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, hs1⟩
  have hx : |Real.log ‖(s - 1) * riemannZeta s‖| < 1 := hd' hb
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1))
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)), add_comm] at hx
  exact hx.le

def primeTiltTerm (K : ℕ) (w : ℂ) (p : ℕ) : ℝ :=
  (Complex.exp (-w * (y K p : ℂ))).re / (p : ℝ)

def primeTiltSum (K : ℕ) (w : ℂ) : ℝ :=
  primeZetaRe (1 + w / (h K : ℂ))

private lemma tiltPoint_re {K : ℕ} (hh : 0 < h K) {w : ℂ} (hw : 0 < w.re) :
    1 < (1 + w / (h K : ℂ)).re := by
  rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
  exact lt_add_of_pos_right _ (div_pos hw hh)

lemma primeTiltSum_limit {K : ℕ} (hh : 0 < h K) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun n : ℕ => ∑ p ∈ Nat.primesLE n, primeTiltTerm K w p)
      atTop (𝓝 (primeTiltSum K w)) := by
  apply (primeZetaRe_limit (tiltPoint_re hh hw)).congr'
  filter_upwards with n
  refine sum_congr rfl fun p hp => ?_
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
  have he : (p : ℂ) ^ (-(1 + w / (h K : ℂ))) =
      Complex.exp (-w * (y K p : ℂ)) / (p : ℂ) := by
    rw [neg_add, Complex.cpow_add _ _ h0, Complex.cpow_neg_one,
      Complex.cpow_def_of_ne_zero h0, div_eq_mul_inv (Complex.exp _), mul_comm]
    unfold y
    rw [Complex.ofReal_div, Complex.natCast_log]
    congr 2
    ring
  rw [he, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  rfl

lemma primeTiltSum_log :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : ℕ), 0 < h K → ∀ w : ℂ,
      0 < w.re → ‖w‖ ≤ c * h K →
      |primeTiltSum K w - (Real.log (h K) - Real.log ‖w‖)| ≤ primeZetaErr + 1 := by
  obtain ⟨c, hc, hb⟩ := zeta_residue_log
  refine ⟨c, hc, fun K hh w hw hwc => ?_⟩
  have hw0 : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm _)
  have hs := tiltPoint_re hh hw
  have he : ‖1 + w / (h K : ℂ) - 1‖ = ‖w‖ / h K := by
    rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hres := hb _ hs (by rw [he]; exact (div_le_iff₀ hh).mpr hwc)
  rw [he, Real.log_div hw0.ne' hh.ne'] at hres
  have ha := primeZetaRe_log hs
  unfold primeTiltSum
  rw [abs_le] at ha hres ⊢
  constructor <;> linarith

private lemma tilted_real (K p : ℕ) (u : ℝ) :
    primeTiltTerm K (u : ℂ) p = Real.exp (-u * y K p) / (p : ℝ) := by
  unfold primeTiltTerm
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma tilt_diff_nonneg {K p : ℕ} (hh : 0 < h K) (hp : p.Prime) :
    0 ≤ primeTiltTerm K 1 p - primeTiltTerm K 2 p := by
  have hy : 0 ≤ y K p := div_nonneg
    (Real.log_nonneg (by exact_mod_cast hp.one_le)) hh.le
  have h1 := tilted_real K p 1
  have h2 := tilted_real K p 2
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat] at h1 h2
  rw [h1, h2, sub_nonneg]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg p)

private lemma tilt_tail_point {K p : ℕ} (hh : 0 < h K) (hK : 2 ≤ K) (hp : K < p)
    {w : ℂ} (hw : 2 ≤ w.re) :
    |primeTiltTerm K w p| ≤ primeTiltTerm K 1 p - primeTiltTerm K 2 p := by
  have hy : 1 ≤ y K p := by
    unfold y
    rw [le_div_iff₀ hh, one_mul]
    exact Real.log_le_log (by exact_mod_cast (show 0 < K by omega)) (by exact_mod_cast hp.le)
  have h1 := tilted_real K p 1
  have h2 := tilted_real K p 2
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat] at h1 h2
  rw [h1, h2, ← sub_div]
  unfold primeTiltTerm
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Complex.abs_re_le_norm _).trans
  rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  apply le_trans (Real.exp_le_exp.mpr
    (show -w.re * y K p ≤ -2 * y K p from
      mul_le_mul_of_nonneg_right (neg_le_neg hw) (by linarith)))
  have he : Real.exp (-1 * y K p) = Real.exp (-2 * y K p) * Real.exp (y K p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have ht : 2 ≤ Real.exp (y K p) := by linarith [Real.add_one_le_exp (y K p)]
  linarith [mul_le_mul_of_nonneg_left ht (Real.exp_pos (-2 * y K p)).le]

lemma primeTiltSum_tail {K : ℕ} (hK : 2 ≤ K) {w : ℂ} (hw : 2 ≤ w.re) :
    |primeTiltSum K w - ∑ p ∈ Nat.primesLE K, primeTiltTerm K w p| ≤
      primeTiltSum K 1 - primeTiltSum K 2 := by
  have hh : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have htw := primeTiltSum_limit hh (show 0 < w.re by linarith)
  have ht1 := primeTiltSum_limit hh (w := 1) (by norm_num)
  have ht2 := primeTiltSum_limit hh (w := 2) (by norm_num)
  apply le_of_tendsto_of_tendsto
    (htw.sub (tendsto_const_nhds (x := ∑ p ∈ Nat.primesLE K, primeTiltTerm K w p))).abs
    (ht1.sub ht2)
  filter_upwards [eventually_ge_atTop K] with n hn
  have hsub : Nat.primesLE K ⊆ Nat.primesLE n := Nat.primesLE_mono hn
  rw [← sum_sdiff hsub (f := primeTiltTerm K w), add_sub_cancel_right, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset (s := Nat.primesLE n) (t := Nat.primesLE K))
    (f := fun p => primeTiltTerm K 1 p - primeTiltTerm K 2 p)
    (fun p hp _ => tilt_diff_nonneg hh (Nat.mem_primesLE.mp hp).2))
  refine sum_le_sum fun p hp => tilt_tail_point hh hK ?_ hw
  obtain ⟨hpn, hpk⟩ := mem_sdiff.mp hp
  exact lt_of_not_ge fun hle => hpk (Nat.mem_primesLE.mpr ⟨hle, (Nat.mem_primesLE.mp hpn).2⟩)

theorem prime_exp_log :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (K : ℕ), 2 ≤ K → ∀ w : ℂ,
      2 ≤ w.re → ‖w‖ ≤ c * h K →
      |(∑ p ∈ Nat.primesLE K, (Complex.exp (-w * (y K p : ℂ))).re / (p : ℝ)) -
        (Real.log (h K) - Real.log ‖w‖)| ≤ C := by
  obtain ⟨c, hc, hb⟩ := primeTiltSum_log
  have he : 0 ≤ primeZetaErr := tsum_nonneg fun _ => by positivity
  refine ⟨Real.log 2 + 3 * (primeZetaErr + 1), by positivity, c, hc,
    fun K hK w hw hwc => ?_⟩
  have hh : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have h2 : 2 ≤ c * h K := hw.trans ((Complex.re_le_norm w).trans hwc)
  have hu := hb K hh w (by linarith) hwc
  have h1' := hb K hh 1 (by norm_num) (by rw [norm_one]; linarith)
  have h2' := hb K hh 2 (by norm_num) (by rw [Complex.norm_ofNat]; exact h2)
  rw [norm_one, Real.log_one, sub_zero] at h1'
  rw [Complex.norm_ofNat] at h2'
  have ht := primeTiltSum_tail hK hw
  change |(∑ p ∈ Nat.primesLE K, primeTiltTerm K w p) -
    (Real.log (h K) - Real.log ‖w‖)| ≤ _
  rw [abs_le] at hu h1' h2' ht ⊢
  constructor <;> linarith

end SM4
end
end
