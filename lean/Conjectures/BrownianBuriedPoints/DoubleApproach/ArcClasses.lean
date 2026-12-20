import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Events
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Colors
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Trials
import Conjectures.BrownianBuriedPoints.FrozenTargets.BuriedNoSep

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the scratch reductions for DoubleApproach and RootDichotomy,
using community BrownianBuriedPoints lemmas under Apache-2.0.
-/

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {S S' A B A' B' : Set ℂ} {x y z : ℂ} {n m : ℕ} {r : ℝ}

lemma arc_expand (h : arc S A B n) (hs : S ⊆ S') (ha : A ⊆ A') (hb : B ⊆ B') :
    arc S' A' B' n := by
  obtain ⟨g,hg,hd⟩ := h
  exact ⟨g,fun i => ⟨(hg i).1,(hg i).2.1,fun _ ht => hs ((hg i).2.2.1 ht),
    ha (hg i).2.2.2.1,hb (hg i).2.2.2.2⟩,hd⟩

lemma arc_flip (h : arc S A B n) : arc S B A n := by
  obtain ⟨g,hg,hd⟩ := h
  have ht : MapsTo (fun t : ℝ => 1-t) I_unit I_unit :=
    fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have hs (i) : pathRev (g i) '' I_unit ⊆ g i '' I_unit :=
    fun _ ⟨_,h,e⟩ => ⟨_,ht h,e⟩
  refine ⟨fun i => pathRev (g i),fun i => ⟨pathRev_continuousOn (hg i).1,?_,
    fun _ h => (hg i).2.2.1 (ht h),?_,?_⟩,
    fun i j he => (hd i j he).mono (hs i) (hs j)⟩
  · exact fun _ ha _ hb he => sub_right_inj.mp ((hg i).2.1 (ht ha) (ht hb) he)
  · simpa [pathRev] using (hg i).2.2.2.2
  simpa [pathRev] using (hg i).2.2.2.1

lemma related_self (h : x ∈ S) : x ∈ RClass S x := ⟨h,h,.inl rfl⟩

lemma related_swap (h : y ∈ RClass S x) : x ∈ RClass S y :=
  ⟨h.2.1,h.1,h.2.2.imp Eq.symm fun hh t ht k => arc_flip (hh t ht k)⟩

lemma related_mono (h : y ∈ RClass S x) (hs : S ⊆ S') : y ∈ RClass S' x :=
  ⟨hs h.1,hs h.2.1,h.2.2.imp id fun hh t ht k => arcs_mono hs Subset.rfl (hh t ht k)⟩

lemma related_closed (hs : IsClosed S) (x : ℂ) : IsClosed (RClass S x) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z,hz,_⟩ := Metric.mem_closure_iff.mp hy 1 zero_lt_one
  refine ⟨hz.1,hs.closure_subset (closure_mono (show RClass S x ⊆ S from fun _ h => h.2.1) hy),?_⟩
  by_cases e : x = y
  · exact .inl e
  right
  intro r hr n
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hy _ (half_pos (lt_min hr (dist_pos.mpr (Ne.symm e))))
  have he : x ≠ w := by
    intro h
    rw [← h] at hw'
    linarith [min_le_right r (dist y x),dist_pos.mpr (Ne.symm e)]
  apply arc_expand (hw.2.2.resolve_left he _ (half_pos hr) n) Subset.rfl
    (ball_subset_ball (half_le_self hr.le))
  intro v hv
  exact mem_ball.mpr ((dist_triangle v w y).trans_lt (by
    rw [dist_comm w y]
    linarith [mem_ball.mp hv,min_le_left r (dist y x)]))

lemma all_split (h : connectedAll S A (B ∪ B')) :
    connectedAll S A B ∨ connectedAll S A B' := by
  classical
  by_contra! hn
  unfold connectedAll at hn
  push Not at hn
  obtain ⟨⟨n,hn⟩,m,hm⟩ := hn
  obtain ⟨g,hg,hd⟩ := h (n+m)
  let I := Finset.univ.filter fun i => g i 1 ∈ B
  have chooseArcs (k : ℕ) (U : Set ℂ) (F : Finset (Fin (n+m)))
      (hk : k ≤ F.card) (hu : ∀ i ∈ F, g i 1 ∈ U) : arc S A U k := by
    let e := (Fin.castLEEmb hk).trans (F.equivFin.symm.toEmbedding)
    refine ⟨fun i => g (e i),fun i =>
      ⟨(hg _).1,(hg _).2.1,(hg _).2.2.1,(hg _).2.2.2.1,hu _ (e i).property⟩,?_⟩
    exact fun i j hij => hd _ _ (fun he => hij (e.injective (Subtype.ext he)))
  by_cases hle : n ≤ I.card
  · exact hn (chooseArcs n B I hle fun _ hi => (Finset.mem_filter.mp hi).2)
  have hct : I.card + Iᶜ.card = n+m := by
    simp
  exact hm (chooseArcs m B' Iᶜ (by omega) fun i hi =>
    (hg i).2.2.2.2.resolve_left fun h' => (Finset.mem_compl.mp hi)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {S A W : Set ℂ} {x y z : ℂ} {f : Ω} {r : ℝ}

lemma all_finite {ι : Type*} {I : Finset ι} {B : ι → Set ℂ}
    (h : connectedAll S A (⋃ i ∈ I, B i)) : ∃ i ∈ I, connectedAll S A (B i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg,_⟩ := h 1
    simpa using (hg 0).2.2.2.2
  | @insert a I _ ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases all_split h with h|h
    · exact ⟨a,Finset.mem_insert_self _ _,h⟩
    obtain ⟨b,hb,hb'⟩ := ih h
    exact ⟨b,Finset.mem_insert_of_mem hb,hb'⟩

def comes (S : Set ℂ) (x : ℂ) (W : Set ℂ) :=
  ∀ r : ℝ, 0 < r → connectedAll S (ball x r) (thickening r W)

lemma comes_hit (hs : IsClosed S) (hk : IsCompact W) (hc : comes S x W) :
    (RClass S x ∩ W).Nonempty := by
  classical
  have hx : x ∈ S := by
    apply hs.closure_subset
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨g,hg,_⟩ := hc _ hr 1
    exact ⟨_,(hg 0).2.2.1 zero_mem_I_unit,by
      rw [dist_comm]; exact (hg 0).2.2.2.1⟩
  by_contra hn
  have he (z : W) : ∃ r : ℝ, 0 < r ∧ ¬connectedAll S (ball x r) (ball z.val r) := by
    by_contra! hh
    apply hn
    refine ⟨_,⟨hx,hs.closure_subset ?_,.inr hh⟩,z.property⟩
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨g,hg,_⟩ := hh _ hr 1
    exact ⟨_,(hg 0).2.2.1 one_mem_I_unit,by
      rw [dist_comm]; exact (hg 0).2.2.2.2⟩
  choose d hd hd' using he
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover (fun z : W => ball z.val (d z))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hd _)⟩)
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_thickening_subset_open
    (isOpen_biUnion fun _ _ => isOpen_ball) hI
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ (I : Set W), r < d z := by
    rw [eventually_all_finite I.finite_toSet]
    exact fun z _ => (eventually_lt_nhds (hd z)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hlt,hr'⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and ht)).exists
  have hconn : connectedAll S (ball x r) (⋃ z ∈ I, ball z.val (d z)) :=
    fun n => arcs_mono Subset.rfl ((thickening_mono hlt.le _).trans hsub) (hc r hr n)
  obtain ⟨z,hz,hz'⟩ := all_finite hconn
  exact hd' z (fun n => arc_expand (hz' n) Subset.rfl
    (ball_subset_ball (hr' z hz).le) Subset.rfl)

lemma of_related (h : y ∈ RClass S x) (hne : x ≠ y) (hy : y ∈ W) :
    comes S x W := fun r hr n =>
  arcs_mono Subset.rfl (ball_subset_thickening hy r) (h.2.2.resolve_left hne r hr n)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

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
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {S S' A B U V C : Set ℂ} {D : Finset ℂ} {x y w z : ℂ} {r a b : ℝ}

lemma convey {φ : ℂ → ℂ} (hc : Continuous φ) (hi : Function.Injective φ)
    (hm : MapsTo φ S S') (h : y ∈ RClass S x) : φ y ∈ RClass S' (φ x) := by
  refine ⟨hm h.1,hm h.2.1,h.2.2.imp (congrArg φ) ?_⟩
  intro h' δ hδ n
  obtain ⟨u,hu,hu'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) δ hδ
  obtain ⟨v,hv,hv'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := y)) δ hδ
  obtain ⟨g,hg,hd⟩ := h' _ (lt_min hu hv) n
  refine ⟨fun i => φ ∘ g i,fun i => ⟨hc.comp_continuousOn (hg i).1,
    fun _ h₁ _ h₂ he => (hg i).2.1 h₁ h₂ (hi he),fun _ ht => hm ((hg i).2.2.1 ht),
    hu' (lt_min_iff.mp (mem_ball.mp (hg i).2.2.2.1)).1,
    hv' (lt_min_iff.mp (mem_ball.mp (hg i).2.2.2.2)).2⟩,?_⟩
  intro i j hij
  rw [image_comp,image_comp]
  exact disjoint_image_of_injective hi (hd i j hij)

lemma norm_le_norm_add_dist (x y : ℂ) : ‖x‖ ≤ ‖y‖ + dist x y := by
  rw [dist_eq_norm]; linarith [norm_sub_norm_le x y]

lemma touches (h : Color S (ball x r) U V D) (hr : 0 < r) (hy : y ∈ RClass S x)
    (hb : barrier a b C) (hcross : (‖x‖ < a ∧ b < ‖y‖) ∨ (‖y‖ < a ∧ b < ‖x‖))
    (hab : a ≤ b) : (C ∩ U).Nonempty := by
  have hne : x ≠ y := by
    rintro rfl
    rcases hcross with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
  obtain ⟨δ,hδ,hgood⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ ball x δ, ∀ q ∈ ball y δ,
      (‖p‖ ≤ a ∧ b ≤ ‖q‖) ∨ (‖q‖ ≤ a ∧ b ≤ ‖p‖) := by
    rcases hcross with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · refine ⟨_,lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂),fun p hp q hq => .inl ?_⟩
      have hp' := (lt_min_iff.mp (mem_ball.mp hp)).1
      have hq' := (lt_min_iff.mp (mem_ball.mp hq)).2
      constructor <;> linarith [norm_le_norm_add_dist p x,norm_le_norm_add_dist y q,dist_comm y q]
    refine ⟨_,lt_min (sub_pos.mpr h₂) (sub_pos.mpr h₁),fun p hp q hq => .inr ?_⟩
    have hp' := (lt_min_iff.mp (mem_ball.mp hp)).1
    have hq' := (lt_min_iff.mp (mem_ball.mp hq)).2
    constructor <;> linarith [norm_le_norm_add_dist x p,norm_le_norm_add_dist q y,dist_comm x p]
  obtain ⟨g,hg,hs,h₀,h₁⟩ := avoid_cut D (hy.2.2.resolve_left hne _ (lt_min hr hδ) _)
  have h₀' := mem_image_of_mem g zero_mem_I_unit
  have h₁' := mem_image_of_mem g one_mem_I_unit
  have hi := hb.2 _ (isPreconnected_Icc.image _ hg)
  have hh : (g '' I_unit ∩ C).Nonempty := by
    rcases hgood _ (ball_subset_ball (min_le_right _ _) h₀) _
      (ball_subset_ball (min_le_right _ _) h₁) with h'|h'
    · exact hi _ h₀' h'.1 _ h₁' h'.2
    exact hi _ h₁' h'.1 _ h₀' h'.2
  obtain ⟨p,hp,hp'⟩ := hh
  exact ⟨p,hp',h.avoid hg hs (ball_subset_ball (min_le_left _ _) h₀) hp⟩


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {S : Set ℂ} {f : Ω} {u v s t d m r : ℝ} {x y : ℂ}

lemma sub_trace (h : v ≤ u) : T f v ⊆ T f u :=
  image_mono (Icc_subset_Icc_right h)

lemma point_class (h : s ∈ Icc (0:ℝ) u) : X f s ∈ HClass f u s := by
  have hx : X f s ∈ T f u := mem_image_of_mem _ h
  exact ⟨hx,hx,.inl rfl⟩

lemma k_rule (hu : 0 ≤ u) (hx : x ∈ KSet (T f u)) (hy : y ∈ KSet (T f u))
    (h : y ∈ RClass (T f u) x) : RClass (T f u) x = RClass (T f u) y := by
  have h₁ := RClass_eq_RSep (continuous_X f) hu x
  unfold T at h ⊢
  rw [h₁,RClass_eq_RSep (continuous_X f) hu y]
  exact RSep_eq_of_mem_RSep_of_mem_KSet (continuous_X f) hu hx hy (h₁ ▸ h)

lemma same_class (hv : 0 ≤ v) (hu : v ≤ u) (hx : X f s ∈ KSet (T f v))
    (ht : X f t ∈ DComp f v (X f s)) :
    HClass f u t = HClass f u s ∧ X f t ∈ KSet (T f u) := by
  have h := HSep_eq_of_mem_DComp f hv hu hx ht
  refine ⟨?_,h.2⟩
  unfold HClass T
  rw [RClass_eq_RSep (continuous_X f) (hv.trans hu),RClass_eq_RSep (continuous_X f) (hv.trans hu)]
  exact h.1

def activeMark (f : Ω) (v d m s : ℝ) :=
  s ∈ Icc 0 v ∧ X f s ∈ KSet (T f v) ∧
  m ≤ (occMass f v (DComp f v (X f s))).toReal ∧ d ≤ diam (DComp f v (X f s))

def closeMark (f : Ω) (u r s : ℝ) :=
  (HClass f u s ∩ closedBall (X f u) r).Nonempty

def nearPair (u d m r : ℝ) : Set Ω := {f | ∃ v s t : ℝ,
  v ≤ u ∧ v ≤ 2 ∧ activeMark f v d m s ∧ activeMark f v d m t ∧
  closeMark f u r s ∧ closeMark f u r t ∧ HClass f u s ≠ HClass f u t}

def visits (f : Ω) (v s : ℝ) : Set ℝ := {t | t ∈ Icc 0 v ∧ X f t ∈ DComp f v (X f s)}

lemma activeMark.subset (h : activeMark f v d m s) (hv : v ≤ u) :
    DComp f v (X f s) ⊆ HClass f u s := by
  intro y hy
  obtain ⟨t,ht,rfl⟩ := (show y ∈ KSet (T f v) from connectedComponentIn_subset _ _ hy).1
  rw [← (same_class (h.1.1.trans h.1.2) hv h.2.1 hy).1]
  exact point_class (Icc_subset_Icc_right hv ht)

lemma activeMark.distant (h : activeMark f v d m s) (hv : v ≤ u) (hd : 2*r < d) (z : ℂ) :
    ∃ y ∈ HClass f u s, r < dist y z := by
  by_contra! hn
  have he : DComp f v (X f s) ⊆ closedBall z r := fun _ hy =>
    mem_closedBall.mpr (hn _ (h.subset hv hy))
  have hb := diam_mono he (isBounded_closedBall (x := z) (r := r))
  have hn' : 0 ≤ r := dist_nonneg.trans (hn _ (point_class (Icc_subset_Icc_right hv h.1)))
  exact hd.not_ge (h.2.2.2.trans (hb.trans (diam_closedBall hn')))

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {u v s t d m : ℝ} {f : Ω}

def clockMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 2)
instance : IsFiniteMeasure clockMeasure := by unfold clockMeasure; infer_instance

def sample : Measure (ℝ × ℝ) := clockMeasure.prod clockMeasure
instance : IsFiniteMeasure sample := by unfold sample; infer_instance

def linked (u : ℝ) (f : Ω) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 u ∧ p.2 ∈ Icc 0 u ∧ X f p.2 ∈ HClass f u p.1}

def score (u : ℝ) (f : Ω) := sample.real (linked u f)

lemma linked_mono (h : v ≤ u) (f : Ω) : linked v f ⊆ linked u f :=
  fun _ hp => ⟨Icc_subset_Icc_right h hp.1,Icc_subset_Icc_right h hp.2.1,
    related_mono hp.2.2 (sub_trace h)⟩

set_option maxHeartbeats 500000 in
lemma link_meas (hu : 0 ≤ u) : MeasurableSet {p : Ω × ℝ × ℝ | p.2 ∈ linked u p.1} := by
  let c := u.toNNReal
  have hc : (c:ℝ) = u := Real.coe_toNNReal _ hu
  have hm : Measurable (fun p : Ω × ℝ × ℝ => resize2 c p.1) :=
    (resize_cont.measurable.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
    (resize_cont.measurable.comp (measurable_const.prodMk (measurable_snd.comp measurable_fst)))
  have he : {p : Ω × ℝ × ℝ | p.2 ∈ linked u p.1} =
      {p : Ω × ℝ × ℝ | p.2.1 ∈ Icc 0 u} ∩ {p | p.2.2 ∈ Icc 0 u ∧
        X p.1 p.2.2 ∈ cluster (resize2 c p.1) (X p.1 p.2.1)} := by
    ext p
    simp only [linked,mem_ofPred_eq,mem_inter_iff]
    refine and_congr_right fun hs => and_congr_right fun _ => ?_
    have hT := resize_trace c p.1
    rw [hc] at hT
    rw [cluster_eq (by rw [hT]; exact mem_image_of_mem _ hs),hT]
    rfl
  rw [he]
  exact (measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)).inter
    ((measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)).inter
    (cluster_mem hm
      (path_joint.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (path_joint.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))

lemma score_meas (hu : 0 ≤ u) : Measurable (score u) :=
  (measurable_measure_prodMk_left (ν := sample) (link_meas hu)).ennreal_toReal

lemma score_mono (h : v ≤ u) (f : Ω) : score v f ≤ score u f :=
  measureReal_mono (linked_mono h f)

lemma score_nn (u : ℝ) (f : Ω) : 0 ≤ score u f := measureReal_nonneg

lemma score_le (u : ℝ) (f : Ω) : score u f ≤ 4 := by
  refine (measureReal_mono (μ := sample) (subset_univ (linked u f))).trans ?_
  rw [← univ_prod_univ (α := ℝ) (β := ℝ), sample, measureReal_prod_prod]
  norm_num [clockMeasure, Measure.real_def]

lemma visits_mass (hv : v ≤ 2) (h : activeMark f v d m s) :
    m ≤ clockMeasure.real (visits f v s) := by
  unfold clockMeasure Measure.real
  rw [Measure.restrict_apply' measurableSet_Icc,inter_eq_self_of_subset_left
    (show visits f v s ⊆ Icc (0:ℝ) 2 from fun _ hx => Icc_subset_Icc_right hv hx.1)]
  exact h.2.2.1

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {f : Ω} {u v w s t d m : ℝ}

lemma class_from_visits (hv : v ≤ u) (hs : activeMark f v d m s)
    (ht : activeMark f v d m t) {a b : ℝ} (ha : a ∈ visits f v s)
    (hb : b ∈ visits f v t) :
    (a,b) ∈ linked u f ↔ HClass f u s = HClass f u t := by
  have hv₀ := hs.1.1.trans hs.1.2
  obtain ⟨he,hka⟩ := same_class hv₀ hv hs.2.1 ha.2
  obtain ⟨he',hkb⟩ := same_class hv₀ hv ht.2.1 hb.2
  rw [← he,← he']
  have hb' := Icc_subset_Icc_right hv hb.1
  refine ⟨fun h => k_rule (hv₀.trans hv) hka hkb h.2.2,
    fun h => ⟨Icc_subset_Icc_right hv ha.1,hb',?_⟩⟩
  rw [h]
  exact point_class hb'

lemma increase (hv : v ≤ u) (hv' : v ≤ 2) (hs : activeMark f v d m s)
    (ht : activeMark f v d m t) (hm : 0 < m) (hu : u ≤ w)
    (hne : HClass f u s ≠ HClass f u t) (he : HClass f w s = HClass f w t) :
    m^2 ≤ score w f - score u f := by
  have hme : MeasurableSet (linked u f) :=
    (link_meas ((hs.1.1.trans hs.1.2).trans hv)).preimage (measurable_const.prodMk measurable_id)
  unfold score
  rw [← measureReal_sdiff (linked_mono hu f) hme]
  have hsub : (visits f v s) ×ˢ (visits f v t) ⊆ linked w f \ linked u f := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ⟨(class_from_visits (hv.trans hu) hs ht ha hb).mpr he,
      fun h => hne ((class_from_visits hv hs ht ha hb).mp h)⟩
  refine le_trans ?_ (measureReal_mono hsub)
  rw [sample,measureReal_prod_prod,sq]
  exact mul_le_mul (visits_mass hv' hs) (visits_mass hv' ht) hm.le measureReal_nonneg

lemma far_visit (h : activeMark f v d m s) (hd : 2*u < d) (z : ℂ) :
    ∃ a ∈ visits f v s, u < dist (X f a) z := by
  by_contra! hn
  have he : DComp f v (X f s) ⊆ closedBall z u := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := (show y ∈ KSet (T f v) from connectedComponentIn_subset _ _ hy).1
    exact mem_closedBall.mpr (hn t ⟨ht,hy⟩)
  have hx : X f s ∈ DComp f v (X f s) := mem_connectedComponentIn h.2.1
  have hn' : 0 ≤ u := dist_nonneg.trans (hn _ ⟨h.1,hx⟩)
  exact hd.not_ge (h.2.2.2.trans ((diam_mono he isBounded_closedBall).trans (diam_closedBall hn')))

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {S : Set ℂ} {D : Finset ℂ}
lemma sides {A B : Set ℂ} (h : FinSepSet S A B D) (x : ℂ) :
    ∃ E : Finset ℂ, x ∈ E ∧ ∃ U V : Set ℂ,
      Color S A U V E ∧ Color S B V U E := by
  classical
  obtain ⟨U,V,hu,hv,hd,hc,ha,hb⟩ := h
  let E := insert x D
  have hs : S \ (E : Set ℂ) ⊆ S \ (D : Set ℂ) :=
    fun _ h => ⟨h.1,fun hm => h.2 (Finset.mem_insert_of_mem hm)⟩
  have hcov : S \ (E : Set ℂ) ⊆ (U \ (E : Set ℂ)) ∪ (V \ (E : Set ℂ)) := by
    intro z hz
    exact (hc (hs hz)).imp (fun h => ⟨h,hz.2⟩) (fun h => ⟨h,hz.2⟩)
  have ho := hu.sdiff E.finite_toSet.isClosed
  have ho' := hv.sdiff E.finite_toSet.isClosed
  have hd' : Disjoint (U \ (E : Set ℂ)) (V \ (E : Set ℂ)) :=
    hd.mono sdiff_subset sdiff_subset
  exact ⟨E,Finset.mem_insert_self _ _,_,_,
    ⟨ho,ho',hd',hcov,fun _ hz => ⟨ha ⟨hz.1,hs hz.2⟩,hz.2.2⟩,
      disjoint_left.mpr fun _ hz => hz.2⟩,
    ⟨ho',ho,hd'.symm,fun _ hz => (hcov hz).symm,
      fun _ hz => ⟨hb ⟨hz.1,hs hz.2⟩,hz.2.2⟩,disjoint_left.mpr fun _ hz => hz.2⟩⟩

variable {f : Ω} {x y p q z : ℂ} {r u w : ℝ}

lemma join_walls (hs : RClass S x = RSep S x) (hr : 0 < r) (hf : fence r S)
    (hx : 2*r < ‖x‖) (hy : 2*r < ‖y‖) (hp : ‖p‖ < r/2) (hq : ‖q‖ < r/2)
    (hp' : p ∈ RClass S x) (hq' : q ∈ RClass S y) :
    y ∈ RClass S x := by
  rw [hs]
  refine ⟨hp'.1,hq'.1,.inr fun δ hδ n => ?_⟩
  rintro ⟨F,_,hF⟩
  obtain ⟨E,_,U,V,hU,hV⟩ := sides hF y
  obtain ⟨C,hC,hb⟩ := hf E
  obtain ⟨a,ha,haU⟩ := touches hU hδ hp' hb (.inr ⟨hp,hx⟩) (by linarith)
  obtain ⟨b,hb',hbV⟩ := touches hV hδ hq' hb (.inr ⟨hq,hy⟩) (by linarith)
  have hc := hb.1.subset_left_of_subset_union hU.left hU.right hU.disj
    (hC.trans hU.cover) ⟨a,ha,haU⟩
  exact disjoint_left.mp hU.disj (hc hb') hbV

def moved (f : Ω) (w : ℝ) (z : ℂ) := (fun t => X f t - z) '' Icc 0 w

lemma bridge (hu : 0 ≤ u) (hw : u ≤ w) (hr : 0 < r) (hf : fence r (moved f w z))
    (hx : 2*r < dist x z) (hy : 2*r < dist y z) (hp : dist p z < r/2) (hq : dist q z < r/2)
    (hp' : p ∈ RClass (T f u) x) (hq' : q ∈ RClass (T f u) y) :
    y ∈ RClass (T f w) x := by
  have hm : MapsTo (fun a => a-z) (T f u) (moved f w z) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,Icc_subset_Icc_right hw ht,rfl⟩
  have hi : Function.Injective (fun a : ℂ => a-z) := fun _ _ => sub_left_inj.mp
  have hs : RClass (moved f w z) (x-z) = RSep (moved f w z) (x-z) :=
    RClass_eq_RSep ((continuous_X f).sub continuous_const) (hu.trans hw) _
  rw [dist_eq_norm] at hx hy hp hq
  have ha := join_walls hs hr hf hx hy hp hq
    (convey (by fun_prop) hi hm hp') (convey (by fun_prop) hi hm hq')
  have hback : MapsTo (fun a => a+z) (moved f w z) (T f w) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,ht,(sub_add_cancel _ _).symm⟩
  simpa only [sub_add_cancel] using convey (by fun_prop)
    (show Function.Injective (fun a : ℂ => a+z) from add_left_injective z) hback ha

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end
