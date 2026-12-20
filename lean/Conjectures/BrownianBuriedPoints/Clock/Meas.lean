import Conjectures.BrownianBuriedPoints.Clock.Compact

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {S A : Set ℂ} {x y : ℂ} {f : Ω} {r : ℝ}

def cluster (f : Ω) (x : ℂ) := insert x (RClass (T f 1) x)

lemma cluster_compact (f : Ω) (x : ℂ) : IsCompact (cluster f x) :=
  (isCompact_RClass (continuous_X f) zero_le_one x).insert _

lemma cluster_ne (f : Ω) (x : ℂ) : (cluster f x).Nonempty :=
  ⟨x,mem_insert _ _⟩

lemma cluster_eq (hx : x ∈ T f 1) : cluster f x = RClass (T f 1) x :=
  insert_eq_of_mem (related_self hx)

lemma from_zone (hs : IsClosed S) (ha : IsCompact A) (h : x ∈ reach S A) :
    x ∈ A ∨ (RClass S x ∩ A).Nonempty := by
  rcases h with h|h
  · exact .inl h
  refine .inr (comes_hit hs ha fun r hr n => ?_)
  exact arc_expand (arc_flip (h _ (half_pos hr) n)) Subset.rfl
    (closedBall_subset_ball (half_lt_self hr))
    (fun z hz => mem_thickening_iff.mpr ⟨z,hz,by simpa⟩)

lemma near_iff (f : Ω) (x y : ℂ) (r : ℝ) :
    infDist y (cluster f x) < r ↔
      ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < r ∧ x ∈ reach (T f 1) (closedBall y q) := by
  rw [infDist_lt_iff (cluster_ne _ _)]
  constructor
  · rintro ⟨z,hz,hz'⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hz'
    refine ⟨q,dist_nonneg.trans_lt hq,hq',?_⟩
    rw [dist_comm] at hq
    by_cases he : x = z
    · exact .inl (he.symm ▸ mem_closedBall.mpr hq.le)
    have he' : z ∈ RClass (T f 1) x := hz.resolve_left (Ne.symm he)
    right
    intro ε hε n
    obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball z (mem_ball.mpr hq)
    exact arc_expand (arc_flip (he'.2.2.resolve_left he _ (lt_min hd hε) n))
      Subset.rfl ((ball_subset_ball (min_le_left _ _)).trans (hsub.trans ball_subset_closedBall))
        ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall)
  rintro ⟨q,_,hq,hq'⟩
  rcases from_zone (compact_trace f 1).isClosed (isCompact_closedBall _ _) hq' with h|⟨z,hz,hz'⟩
  · exact ⟨x,.inl rfl,by rw [dist_comm]; exact (mem_closedBall.mp h).trans_lt hq⟩
  exact ⟨z,.inr hz,by rw [dist_comm]; exact (mem_closedBall.mp hz').trans_lt hq⟩

variable {α : Type*} [MeasurableSpace α] {F₀ : α → Ω} {Y Z : α → ℂ}

set_option maxHeartbeats 400000 in
lemma cluster_dist (hf : Measurable F₀) (hy : Measurable Y) (z : ℂ) :
    Measurable (fun a => infDist z (cluster (F₀ a) (Y a))) := by
  refine measurable_of_Iio fun r => ?_
  change MeasurableSet {a | infDist z (cluster (F₀ a) (Y a)) < r}
  simp only [near_iff, ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases hq : 0 < (q:ℝ)
  swap
  · simp [hq]
  have hc : IsClosed (closedBall z (q:ℝ)) := isClosed_closedBall
  have hn : (closedBall z (q:ℝ)).Nonempty := ⟨z,mem_closedBall_self hq.le⟩
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun x f => infDist x (reach (T f 1) (closedBall z q)))
    (fun _ => continuous_infDist_pt _) (measurable_near hc hn)
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  simp_rw [(closed_reach _ hc).mem_iff_infDist_zero (reach_ne hn _)]
  have he := hm.comp (hy.prodMk hf)
  simp only [Function.comp_def,Function.uncurry] at he
  exact measurableSet_eq_fun he measurable_const

set_option maxHeartbeats 600000 in
lemma cluster_joint (hf : Measurable F₀) (hy : Measurable Y) (hz : Measurable Z) :
    Measurable (fun a => infDist (Z a) (cluster (F₀ a) (Y a))) := by
  have he := (measurable_uncurry_of_continuous_of_measurable
    (u := fun z a => infDist z (cluster (F₀ a) (Y a)))
    (fun _ => continuous_infDist_pt _) (cluster_dist hf hy)).comp (hz.prodMk measurable_id)
  simpa only [Function.comp_def,Function.uncurry,id_eq] using he

lemma cluster_mem (hf : Measurable F₀) (hy : Measurable Y) (hz : Measurable Z) :
    MeasurableSet {a | Z a ∈ cluster (F₀ a) (Y a)} := by
  simp_rw [(cluster_compact _ _).isClosed.mem_iff_infDist_zero (cluster_ne _ _)]
  exact measurableSet_eq_fun (cluster_joint hf hy hz) measurable_const

end
end Conjectures.BrownianBuriedPoints.ClockAux
