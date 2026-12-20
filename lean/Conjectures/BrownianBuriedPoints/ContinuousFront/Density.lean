import Conjectures.BrownianBuriedPoints.ContinuousFront.Skipped
import Conjectures.BrownianBuriedPoints.ContinuousFront.Fubini

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

def rich (S : Set ℝ) (h x : ℝ) (m : ℕ) :=
  ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < 1/(m+1:ℝ) →
    0 < volume (S ∩ Ioo (x-q*(1+8*h)) (x-q*(1+2*h)))

lemma fails_rich {S : Set ℝ} {h x r : ℝ} {m : ℕ}
    (hh : 0 < h) (hr : 0 < r) (hb : r < 1/(m+1:ℝ))
    (hs : Disjoint (Ioo (x-r*(1+10*h)) (x-r)) S) :
    ¬ rich S h x m := by
  have h₁ : 0 < 1+8*h := by positivity
  have h₂ : r < r*(1+10*h)/(1+8*h) := (lt_div_iff₀ h₁).mpr
    (mul_lt_mul_of_pos_left (by linarith) hr)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hb h₂)
  obtain ⟨hqa,hqb⟩ := lt_min_iff.mp hq'
  intro hd
  obtain ⟨y,hy,hy₁,hy₂⟩ := nonempty_of_measure_ne_zero (hd q (hr.trans hq) hqa).ne'
  exact disjoint_left.mp hs ⟨by linarith [(lt_div_iff₀ h₁).mp hqb],
    by linarith [mul_pos (hr.trans hq) hh]⟩ hy

lemma rich_ae (S : Set ℝ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ x ∂(volume.restrict S), ∃ m, rich S h x m := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    volume S ((1+5*h)/h)] with x hx
  let w (q : ℝ) := x-q*(1+5*h)
  let d (q : ℝ) := h*q
  have hd : Tendsto d (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous d := by unfold d; fun_prop
      have ht : Tendsto d (𝓝[>] 0) (𝓝 (d 0)) := hc.continuousWithinAt
      rwa [show d 0 = 0 from mul_zero h] at ht
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact mul_pos hh hq
  have hw : ∀ᶠ q in 𝓝[>] 0, x ∈ closedBall (w q) ((1+5*h)/h*d q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : 0 < q := hq
    rw [mem_closedBall,Real.dist_eq]
    dsimp only [w,d]
    rw [sub_sub_cancel,abs_of_pos (by positivity)]
    exact le_of_eq (by field_simp)
  have hp := (hx w d hd hw).eventually (lt_mem_nhds (show (0:ℝ≥0∞) < 1 by simp))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hp
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m,fun q hq hq' => ?_⟩
  have ht : 0 < volume (S ∩ closedBall (w q) (d q)) /
      volume (closedBall (w q) (d q)) := hsub (a := (q:ℝ))
    ⟨by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hq]; exact hq'.trans hm,hq⟩
  have hpos : 0 < volume (S ∩ closedBall (w q) (d q)) := by
    by_contra! hz
    rw [nonpos_iff_eq_zero.mp hz,ENNReal.zero_div] at ht
    exact lt_irrefl _ ht
  apply hpos.trans_le
  apply measure_mono
  apply inter_subset_inter_right
  rw [Real.closedBall_eq_Icc]
  exact Icc_subset_Ioo (by dsimp only [w,d]; linarith [mul_pos hh hq])
    (by dsimp only [w,d]; linarith [mul_pos hh hq])

lemma measurable_rich (b h : ℝ) (m : ℕ) :
    MeasurableSet {z : Ω × ℝ | rich (passed z.1 b) h z.2 m} := by
  simp only [rich,Set.ofPred_forall]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => ?_
  let S := {p : (Ω × ℝ) × ℝ | p.2 ∈ passed p.1.1 b ∧
    p.1.2-q*(1+8*h) < p.2 ∧ p.2 < p.1.2-q*(1+2*h)}
  have hs : MeasurableSet S :=
    ((measurable_passage b).preimage
      ((measurable_fst.fst).prodMk measurable_snd)).inter
      ((measurableSet_lt (measurable_fst.snd.sub measurable_const) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.snd.sub measurable_const)))
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := volume) hs)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
