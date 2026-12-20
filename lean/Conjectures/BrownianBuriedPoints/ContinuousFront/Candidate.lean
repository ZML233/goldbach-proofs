import Conjectures.BrownianBuriedPoints.ContinuousFront.DenseTip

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

open ContinuousFrontFoundation
variable {f g : Ω} {b x t s δ : ℝ} {N : ℕ}

def hit (b x : ℝ) (N : ℕ) (f : Ω) := candidate b N (f,x)

lemma hit_meas (b x : ℝ) (N : ℕ) : Measurable (hit b x N) :=
  (candidate_meas b N).comp (measurable_id.prodMk measurable_const)

lemma hit_lower (hN : t ≤ N) (ht : x < front f b t) : t ≤ hit b x N f := by
  unfold hit candidate
  refine le_ciInf fun q => ?_
  split
  · next h => exact le_of_not_gt fun h' =>
      h.not_gt (ht.trans_le (decreasing f b h'.le))
  exact hN

lemma hit_nonneg (h : x < b) (N : ℕ) (f : Ω) : 0 ≤ hit b x N f :=
  hit_lower (Nat.cast_nonneg N) (by rwa [initial _ _ le_rfl])

lemma hit_bound (h : x < b) (f : Ω) (N : ℕ) (q : ℚ) :
    hit b x N f ≤ if front f b q ≤ x then (q:ℝ) else N := by
  let v (u : ℚ) := if front f b u ≤ x then (u:ℝ) else (N:ℝ)
  have hl : BddBelow (range v) := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,rfl⟩
    unfold v
    split
    · next hu =>
        exact le_of_not_gt fun h' => h.not_ge ((initial f b h'.le).symm.trans_le hu)
    exact Nat.cast_nonneg _
  exact ciInf_le hl q

lemma hit_cap (h : x < b) (f : Ω) (N : ℕ) : hit b x N f ≤ N := by
  have hc := hit_bound h f N 0
  rwa [Rat.cast_zero,initial _ _ le_rfl,ite_eq_right h.not_ge] at hc

lemma before_hit (h : x < b) (ht : t < hit b x N f) : x < front f b t := by
  by_contra! h'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
  have hb := hit_bound h f N q
  rw [ite_eq_left ((decreasing f b hq.le).trans h')] at hb
  exact hq'.not_ge hb

lemma at_hit (h : sound f b) (ht : hit b x N f < N) :
    front f b (hit b x N f) ≤ x := by
  by_contra! hn
  obtain ⟨q,hq,hq',hx⟩ := h.later ht hn
  exact hq.not_ge (hit_lower hq'.le hx)

lemma hit_delayed (h : x < b) (N : ℕ) (hd : 0 < δ) :
    Past (fun f => hit b x N f + δ) univ := by
  refine ⟨fun f => add_nonneg (hit_nonneg h N f) hd.le,MeasurableSet.univ,
    fun t _ => ⟨measurableSet_le ((hit_meas b x N).add_const δ) measurable_const,
      fun f g he ht => ⟨?_,iff_of_true (mem_univ _) (mem_univ _)⟩⟩⟩
  by_contra! hn
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (show t-δ < hit b x N g by linarith)
    (sub_lt_self t hd))
  obtain ⟨hg,hst⟩ := lt_min_iff.mp hs'
  have hT : T g s = T f s := image_congr (he.symm.mono (Icc_subset_Icc_right hst.le))
  have h' := before_hit h hg
  unfold front at h'
  rw [hT] at h'
  have hl := hit_lower (hg.le.trans (hit_cap h g N)) h'
  linarith

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
