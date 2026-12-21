import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Goals
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Split

section
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical ENNReal
namespace SM4

theorem replace_mp (K : ℕ) :
    MeasurePreserving (fun z : X K × X K => replace K z.1 z.2) ((μ K).prod (μ K)) (μ K) := by
  let _ : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Icc]⟩
  let f : Fin (K+1) → ℝ × ℝ → ℝ := fun i v => if i.val ∈ big K then v.2 else v.1
  have hf (i : Fin (K+1)) : MeasurePreserving (f i) (U.prod U) U := by
    by_cases hi : i.val ∈ big K
    · simpa only [f, ite_eq_left hi] using (measurePreserving_snd (μ := U) (ν := U))
    · simpa only [f, ite_eq_right hi] using (measurePreserving_fst (μ := U) (ν := U))
  rw [μ_eq_pi]
  exact (measurePreserving_pi (fun _ => U.prod U) (fun _ => U) hf).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (K+1)) (fun _ => U) (fun _ => U)).symm

private lemma ratio_sumF_cont (K : ℕ) : Continuous (sumF K) :=
  continuous_finsetSum _ fun n _ => (continuous_mult K n).div_const _

private lemma ratio_S_cont (K : ℕ) : Continuous (S K) := by
  have hpre (v : ℝ) : Continuous (fun x => pre K x v) :=
    continuous_finsetSum _ fun n _ => (continuous_mult K n).div_const _
  exact (continuous_finsetSum (big K) fun p _ =>
    ((hpre (1-y K p)).norm.pow 2).div_const (p : ℝ)).sqrt

private lemma ratio_cond_small (K : ℕ) (x : X K) (hx : 0 < S K x)
    (s : ℝ) (hs : 0 ≤ s) :
    (μ K).real {u | ‖sumF K (replace K x u)‖ ≤ s ^ 4 * S K (replace K x u)} ≤ 100*s := by
  let j := Fin.ofNat (K+1)
  have hj (p : ℕ) (hp : p ∈ big K) : (j p).val = p := by
    exact (Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt
      (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1))
  have hinj : Set.InjOn j ↑(big K) := by
    intro a ha b hb hab
    exact (hj a ha).symm.trans ((congrArg Fin.val hab).trans (hj b hb))
  let c (i : Fin (K+1)) : ℂ :=
    pre K x (1-y K i.val) / (Real.sqrt i.val : ℂ) / (S K x : ℂ)
  have hc : ∑ i ∈ (big K).image j, ‖c i‖ ^ 2 = 1 := by
    have hs2 : S K x ^ 2 = varS K x :=
      Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)
    rw [sum_image hinj, ← div_self (pow_ne_zero 2 hx.ne'), hs2, varS, sum_div]
    refine sum_congr rfl fun p hp => ?_
    simp only [c, hj p hp, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx, abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (Nat.cast_nonneg p), hs2, varS]
  obtain ⟨b,hb⟩ := sumF_replace K x
  refine le_trans (measureReal_mono (μ := μ K) ?_)
    (independent_small K ((big K).image j) (b / (S K x : ℂ)) c hc s hs)
  intro u hu
  change ‖sumF K (replace K x u)‖ ≤ s ^ 4 * S K (replace K x u) at hu
  rw [S_replace, ← div_le_iff₀ hx, ← abs_of_pos hx, ← Real.norm_eq_abs,
    ← Complex.norm_real, ← norm_div, hb, add_div, sum_div] at hu
  simp only [Set.mem_ofPred_eq, sum_image hinj]
  refine le_trans (le_of_eq (congrArg norm (congrArg (fun z => b / (S K x : ℂ) + z) ?_))) hu
  refine sum_congr rfl fun p hp => ?_
  simp only [c, hj p hp, div_mul_eq_mul_div, j]

private lemma ratio_small (K : ℕ) (hS : ∀ x, 0 < S K x) (s : ℝ) (hs : 0 ≤ s) :
    (μ K).real {x | ‖sumF K x‖ ≤ s ^ 4 * S K x} ≤ 100 * s := by
  have hm : MeasurableSet {x | ‖sumF K x‖ ≤ s ^ 4 * S K x} :=
    measurableSet_le (ratio_sumF_cont K).norm.measurable
      (measurable_const.mul (ratio_S_cont K).measurable)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (μ K) _) (by positivity)).mp
  rw [← (replace_mp K).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply (hm.preimage (replace_mp K).measurable)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (100*s)) ?_).trans (by simp)
  intro x
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (μ K) _) (by positivity)).mpr
    (ratio_cond_small K x (hS x) s hs)

private lemma ratio_S_pos : ∀ᶠ K : ℕ in atTop, ∀ x, 0 < S K x := by
  filter_upwards [eventually_S_lower, h_tendsto.eventually (eventually_gt_atTop 0)]
    with K hlow hh x
  exact lt_of_lt_of_le (by positivity) (hlow x)

theorem eventually_sumF_small : ∀ᶠ K : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
    (μ K).real {x | ‖sumF K x‖ ≤ s ^ 4 * S K x} ≤ 100 * s := by
  filter_upwards [ratio_S_pos] with K hS
  exact ratio_small K hS

private lemma ratio_ae_ne (K : ℕ) (hS : ∀ x, 0 < S K x) :
    ∀ᵐ x ∂μ K, sumF K x ≠ 0 := by
  have h0 := ratio_small K hS 0 le_rfl
  have he := le_antisymm h0 (by simp)
  rw [ae_iff]
  simpa using (measureReal_eq_zero_iff (μ := μ K) (s := {x | sumF K x = 0})).mp
    (by simpa using he)

private def ratioScale (K : ℕ) (x : X K) : ℂ :=
  ((625 * Real.sqrt (‖sumF K x‖ / S K x) : ℝ) : ℂ)

private lemma ratioScale_norm (K : ℕ) (x : X K) :
    ‖ratioScale K x‖ = 625 * Real.sqrt (‖sumF K x‖ / S K x) := by
  rw [ratioScale, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma ratioScale_small (K : ℕ) (hS : ∀ x, 0 < S K x)
    (r : ℝ) (hr : 0 ≤ r) :
    μ K {x | ‖ratioScale K x‖ ≤ r} ≤ ENNReal.ofReal (4 * Real.sqrt r) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (μ K) _) (by positivity)).mpr
  refine (measureReal_mono (μ := μ K) ?_).trans
    ((ratio_small K hS (Real.sqrt r / 25) (by positivity)).trans (by linarith))
  intro x hx
  change ‖ratioScale K x‖ ≤ r at hx
  rw [ratioScale_norm, mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 625),
    Real.sqrt_le_iff] at hx
  have he : (Real.sqrt r / 25)^4 = (r / 625)^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul, div_pow, Real.sq_sqrt hr]
    norm_num
  exact (div_le_iff₀ (hS x)).mp (hx.2.trans_eq he.symm)

private lemma ratio_lp_le (K : ℕ) (x : X K) (hS : 0 < S K x) (hx : sumF K x ≠ 0) :
    lp (Xratio K x)^2 ≤ 8 * (Real.log 625)^2 +
      8 * (max 0 (-Real.log ‖ratioScale K x‖))^2 := by
  let z := ‖sumF K x‖ / S K x
  have hz : 0 < z := div_pos (norm_pos_iff.mpr hx) hS
  have he : Xratio K x = z⁻¹ := (inv_div _ _).symm
  have hlog : Real.log ‖ratioScale K x‖ = Real.log 625 + Real.log z / 2 := by
    rw [ratioScale_norm, Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hz).ne',
      Real.log_sqrt hz.le]
  let a := Real.log 625
  let b := max 0 (-Real.log ‖ratioScale K x‖)
  have ha : 0 ≤ a := Real.log_nonneg (by norm_num)
  have hb : 0 ≤ b := le_max_left _ _
  have hmax : lp (Xratio K x) ≤ 2 * a + 2 * b := by
    rw [lp, he, Real.log_inv]
    refine max_le (by positivity) ?_
    have h : -Real.log ‖ratioScale K x‖ ≤ b := le_max_right _ _
    rw [hlog] at h
    change - (a + Real.log z / 2) ≤ b at h
    linarith
  refine (pow_le_pow_left₀ (show 0 ≤ lp (Xratio K x) from le_max_left _ _) hmax 2).trans ?_
  change (2 * a + 2 * b)^2 ≤ 8 * a^2 + 8 * b^2
  nlinarith [sq_nonneg (a-b)]

theorem ratio_goal : ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop, RatioGoal K C := by
  let B := 8 * (Real.log 625)^2
  refine ⟨B + 8 * 32, by unfold B; positivity, ?_⟩
  filter_upwards [ratio_S_pos] with K hS
  have hne := ratio_ae_ne K hS
  have hmF := (ratio_sumF_cont K).norm.measurable
  have hmS := (ratio_S_cont K).measurable
  have hscale : Measurable (ratioScale K) := by
    unfold ratioScale
    fun_prop
  let g := fun x => (max 0 (-Real.log ‖ratioScale K x‖))^2
  obtain ⟨hg,hb⟩ := js_logNeg_sq_of_small (μ K) (ratioScale K) hscale (ratioScale_small K hS)
  have hi : Integrable (fun x => B + 8 * g x) (μ K) :=
    (integrable_const B).add (hg.const_mul 8)
  have hle : ∀ᵐ x ∂μ K, lp (Xratio K x)^2 ≤ B + 8 * g x := by
    filter_upwards [hne] with x hx
    exact ratio_lp_le K x (hS x) hx
  have hm : Measurable (fun x => lp (Xratio K x)^2) :=
    (measurable_const.max (hmS.div hmF).log).pow_const 2
  have hint := hi.mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) hle
  refine ⟨hS, hne, hint, (integral_mono_ae hint hi hle).trans ?_⟩
  rw [integral_add (integrable_const _) (hg.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num))

end SM4
end
end
