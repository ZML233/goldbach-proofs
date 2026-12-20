import Conjectures.BrownianBuriedPoints.InfiniteArms.Restart

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open Real
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → ℝ} {B C k j p : ℝ}

/-- Split an integral at one level of the section probability. -/
lemma cap_step (hi : Integrable v μ) (hm : Measurable v)
    {t : ℝ} (ht : 0 ≤ t) (hv : ∀ᵐ f ∂μ, v f ≤ p) :
    (∫ f, v f ∂μ) ≤ μ.real {f | t < v f} * p + ∫ f, min (v f) t ∂μ := by
  let E := {f | t < v f}
  have he : MeasurableSet E := measurableSet_lt measurable_const hm
  have hi' : Integrable (fun f => min (v f) t) μ := hi.inf (integrable_const t)
  rw [← smul_eq_mul,← integral_indicator_const p he,
    ← integral_add ((integrable_const _).indicator he) hi']
  refine integral_mono_ae hi (((integrable_const _).indicator he).add hi') ?_
  filter_upwards [hv] with f hf
  by_cases h : f ∈ E
  · rw [indicator_of_mem h,min_eq_right (le_of_lt (show t < v f from h))]
    exact hf.trans (le_add_of_nonneg_right ht)
  rw [indicator_of_notMem h,zero_add,min_eq_left (le_of_not_gt h)]

private lemma cap_rec (hi : Integrable v μ) (hm : Measurable v)
    (hk : 0 < k) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (n : ℕ) (hj : 1 ≤ j)
    (h : ∀ x : ℝ, j ≤ x → μ.real {f | k/x < v f} ≤ B * (log x + C)) :
    (∫ f, min (v f) (k/j) ∂μ) ≤
      k/j * (B * (2*(log j + C) + 4*log 2) + (1/2:ℝ)^n) := by
  have hj' : 0 < j := zero_lt_one.trans_le hj
  have ht := div_pos hk hj'
  have hi' : Integrable (fun f => min (v f) (k/j)) μ := hi.inf (integrable_const _)
  induction n generalizing j with
  | zero =>
    have he := integral_mono hi' (integrable_const (k/j))
      (show (fun f => min (v f) (k/j)) ≤ fun _ => k/j from fun _ => min_le_right _ _)
    rw [integral_const,probReal_univ,one_smul] at he
    refine he.trans ?_
    rw [pow_zero]
    exact le_mul_of_one_le_right ht.le (le_add_of_nonneg_left
      (mul_nonneg hB (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (log_nonneg hj) hC))
        (mul_nonneg (by norm_num) (log_nonneg (by norm_num))))))
  | succ n ih =>
    have h2 : j ≤ 2*j := by linarith
    have ht2 : 0 ≤ k/(2*j) := by positivity
    have hlt : k/(2*j) ≤ k/j := div_le_div_of_nonneg_left hk.le hj' h2
    have he := cap_step hi' (hm.min measurable_const) ht2
      (Eventually.of_forall fun f => min_le_right _ _)
    have hm' : μ.real {f | k/(2*j) < min (v f) (k/j)} ≤ B * (log (2*j)+C) :=
      (measureReal_mono (s₁ := {f | k/(2*j) < min (v f) (k/j)}) (fun f hf => (lt_min_iff.mp (show k/(2*j) < min (v f) (k/j) from hf)).1)).trans (h _ h2)
    simp only [min_assoc,min_eq_right hlt] at he
    have hi2 := ih (hj.trans h2) (fun x hx => h x (h2.trans hx)) (by positivity) (by positivity) (hi.inf (integrable_const _))
    refine he.trans ((add_le_add (mul_le_mul_of_nonneg_right hm' ht.le) hi2).trans_eq ?_)
    rw [log_mul (by norm_num) hj'.ne',pow_succ]
    ring

lemma cap_estimate (hi : Integrable v μ) (hm : Measurable v)
    (hk : 0 < k) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hj : 1 ≤ j) (hp : 0 ≤ p) (hv : ∀ᵐ f ∂μ, v f ≤ p)
    (h : ∀ x : ℝ, j ≤ x → μ.real {f | k/x < v f} ≤ B * (log x + C)) :
    (∫ f, v f ∂μ) ≤
      B * ((log j + C) * p + k/j * (2*(log j + C) + 4*log 2)) := by
  have ht : Tendsto (fun n : ℕ =>
      k/j * (B * (2*(log j + C) + 4*log 2) + (1/2:ℝ)^n)) atTop
      (𝓝 (k/j * (B * (2*(log j + C) + 4*log 2)))) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := B * (2*(log j + C) + 4*log 2))).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num))).const_mul (k/j)
  have hrem := ge_of_tendsto ht (Eventually.of_forall fun n => cap_rec hi hm hk hB hC n hj h)
  refine (cap_step hi hm (div_nonneg hk.le (zero_le_one.trans hj)) hv).trans
    ((add_le_add (mul_le_mul_of_nonneg_right (h _ le_rfl) hp) hrem).trans_eq ?_)
  ring

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
