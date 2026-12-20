import Conjectures.BrownianBuriedPoints.FirstMerger.Typical

/-
SPDX-License-Identifier: Apache-2.0
Uses the community BrownianBuriedPoints modules under Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FirstMergerAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux DoubleApproachAux AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {f g : Ω} {s t a b u v w q d m r h : ℝ}

open ContinuousFrontFoundation TopologicalSpace

def frozen (q : ℝ) (f : Ω) (s : ℝ) := cluster (resize2 q.toNNReal f) (X f s)

lemma frozen_eq (hs : s ∈ Icc 0 q) : frozen q f s = HClass f q s := by
  have ht := resize_trace q.toNNReal f
  rw [Real.coe_toNNReal _ (hs.1.trans hs.2)] at ht
  unfold frozen HClass
  rw [cluster_eq (by rw [ht]; exact mem_image_of_mem _ hs),ht]

def gap (q : ℝ) (z : SampleSpace) (x : ℝ) :=
  infDist (X z.1 x) (frozen q z.1 z.2.1)

lemma gap_cont (q : ℝ) (z : SampleSpace) : Continuous (gap q z) :=
  (continuous_infDist_pt (frozen q z.1 z.2.1)).comp (continuous_X z.1)

lemma gap_meas (q x : ℝ) : Measurable (fun z : SampleSpace => gap q z x) := by
  have hm : Measurable (fun z : SampleSpace => resize2 q.toNNReal z.1) :=
    (resize_cont.measurable.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
    (resize_cont.measurable.comp (measurable_const.prodMk (measurable_snd.comp measurable_fst)))
  have h₁ : Measurable (fun z : SampleSpace => X z.1 z.2.1) :=
    path_joint.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h₂ : Measurable (fun z : SampleSpace => X z.1 x) :=
    path_joint.measurable.comp (measurable_fst.prodMk measurable_const)
  exact cluster_joint hm h₁ h₂

lemma dense_floor {Z Y : Type*} [MeasurableSpace Z] [TopologicalSpace Y]
    [SeparableSpace Y] [Nonempty Y] (G : Z → Y → ℝ)
    (hc : ∀ z, Continuous (G z)) (hm : ∀ y, Measurable (fun z => G z y)) (d : ℝ) :
    MeasurableSet {z | ∀ x, d ≤ G z x} := by
  have he : {z | ∀ x, d ≤ G z x} = ⋂ n : ℕ, {z | d ≤ G z (denseSeq Y n)} := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter]
    refine ⟨fun h _ => h _, ?_⟩
    intro h x
    have hs : range (denseSeq Y) ⊆ {x | d ≤ G z x} := range_subset_iff.mpr h
    have hh : IsClosed {x | d ≤ G z x} := isClosed_le continuous_const (hc z)
    exact closure_minimal hs hh ((denseRange_denseSeq Y) x)
  rw [he]
  exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hm _)

lemma gap_floor (hqu : q ≤ u) (d : ℝ) :
    MeasurableSet {z : SampleSpace | ∀ x ∈ Icc q u, d ≤ gap q z x} := by
  let J := Icc q u
  let : Nonempty J := ⟨⟨q,left_mem_Icc.mpr hqu⟩⟩
  have he : {z : SampleSpace | ∀ x ∈ Icc q u, d ≤ gap q z x} =
      {z | ∀ x : J, d ≤ gap q z x} := by
    ext z
    exact ⟨fun h x => h _ x.property,fun h x hx => h ⟨x,hx⟩⟩
  rw [he]
  exact dense_floor (fun z (x : J) => gap q z x)
    (fun z => (gap_cont q z).comp continuous_subtype_val) (fun _ => gap_meas _ _) d

-- Sample pairs that first become related during this grid interval.
def frame (q u h r : ℝ) : Set SampleSpace := {z |
  max z.2.1 z.2.2 < q ∧ z.2 ∈ linked (u+h) z.1 ∧ z.2 ∉ linked u z.1 ∧
  gap q z u ≤ r ∧ ∃ d : ℚ, 0 < (d:ℝ) ∧ ∀ x ∈ Icc q u, (d:ℝ) ≤ gap q z x}

lemma frame_meas (hq : 0 ≤ q) (hqu : q ≤ u) (hh : 0 ≤ h) (r : ℝ) :
    MeasurableSet (frame q u h r) := by
  have hu := hq.trans hqu
  have hm : MeasurableSet {z : SampleSpace | max z.2.1 z.2.2 < q} :=
    measurableSet_lt ((measurable_fst.comp measurable_snd).max
      (measurable_snd.comp measurable_snd)) measurable_const
  have he : MeasurableSet {z : SampleSpace | ∃ d : ℚ, 0 < (d:ℝ) ∧ ∀ x ∈ Icc q u, (d:ℝ) ≤ gap q z x} := by
    simp only [ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter (gap_floor hqu _)
  exact hm.inter ((link_meas (add_nonneg hu hh)).inter ((link_meas hu).compl.inter
    ((measurableSet_le (gap_meas q u) (measurable_const (a := r))).inter he)))

lemma frame_bound {z : SampleSpace} (hz : z ∈ frame q u h r)
    {y k : ℝ} (hy : u+h ≤ y) : z ∉ frame q y k r := by
  exact fun hy' => hy'.2.2.1 (linked_mono hy z.1 hz.2.1)

lemma belongs_frame (hvu : v < q) (hqu : q ≤ u) (hh : 0 ≤ h)
    (hs : activeMark f v d m s) (ht : activeMark f v d m t)
    (hc : cold f u q s) (hclose : closeMark f u r s)
    (hn : HClass f u s ≠ HClass f u t) (he : HClass f (u+h) s = HClass f (u+h) t) :
    ∀ p ∈ (visits f v s) ×ˢ (visits f v t), (f,p) ∈ frame q u h r := by
  rintro ⟨i,j⟩ ⟨hi,hj⟩
  have hv := hs.1.1.trans hs.1.2
  have hq := hv.trans hvu.le
  have hf : frozen q f i = HClass f q s :=
    (frozen_eq (Icc_subset_Icc_right hvu.le hi.1)).trans (same_class hv hvu.le hs.2.1 hi.2).1
  have hvu' := hvu.le.trans hqu
  refine ⟨max_lt (hi.1.2.trans_lt hvu) (hj.1.2.trans_lt hvu),
    (class_from_visits (hvu'.trans (le_add_of_nonneg_right hh)) hs ht hi hj).mpr he,
    fun h' => hn ((class_from_visits hvu' hs ht hi hj).mp h'),?_,?_⟩
  · obtain ⟨x,hx,hx'⟩ := hclose
    rw [cold_equal hq hqu (Icc_subset_Icc_right hvu.le hs.1) hc] at hx
    change infDist (X f u) (frozen q f i) ≤ r
    rw [hf]
    exact (infDist_le_dist_of_mem hx).trans ((dist_comm _ _).le.trans (mem_closedBall.mp hx'))
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hqu)
    (gap_cont q (f,i,j)).continuousOn
  have hp : 0 < gap q (f,i,j) x := by
    change 0 < infDist (X f x) (frozen q f i)
    rw [hf]
    apply (isCompact_RClass (continuous_X f) hq _).isClosed.notMem_iff_infDist_pos
      ⟨_,point_class (Icc_subset_Icc_right hvu.le hs.1)⟩ |>.mp
    exact fun h' => disjoint_left.mp hc h' ⟨x,hx,rfl⟩
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hp
  exact ⟨a,ha,fun _ hy => ha'.le.trans (hmin hy)⟩

lemma frames_weight (hv : v < q) (hqu : q ≤ u) (hq : q ≤ 2) (hh : 0 ≤ h) (hm : 0 < m)
    (hs : activeMark f v d m s) (ht : activeMark f v d m t)
    (hc : cold f u q s) (hclose : closeMark f u r s)
    (hn : HClass f u s ≠ HClass f u t) (he : HClass f (u+h) s = HClass f (u+h) t) :
    m^2 ≤ sample.real (Prod.mk f ⁻¹' frame q u h r) := by
  have hsub : (visits f v s) ×ˢ (visits f v t) ⊆ Prod.mk f ⁻¹' frame q u h r :=
    fun p hp => belongs_frame hv hqu hh hs ht hc hclose hn he p hp
  refine le_trans ?_ (measureReal_mono hsub)
  rw [sample,measureReal_prod_prod,sq]
  exact mul_le_mul (visits_mass (hv.le.trans hq) hs) (visits_mass (hv.le.trans hq) ht)
    hm.le measureReal_nonneg

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
