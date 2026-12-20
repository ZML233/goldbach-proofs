import Conjectures.BrownianBuriedPoints.Clock.CodeMeas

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

def mark (f : Ω) (s : ℝ) (e : Option Route) := root f (X f s) e

/-- Eligibility forces the marked point to be determined by the exterior. -/
def eligible (f : Ω) (s : ℝ) (e : Option Route) (a b : ℝ) : Prop :=
  s ∈ rest a b ∧ mark f s e ∈ cluster f (X f s) ∧
    (e = none ∨ Disjoint (cluster f (X f s)) (segment f a b))

def target (f : Ω) (a b r : ℝ) (x : ℂ) :=
  RClass (exterior f a b) x ∩ closedBall (X f a) (r/32)

def deficit (f : Ω) (s : ℝ) (e : Option Route) (a b r m N : ℝ) :=
  eligible f s e a b ∧ r/8 ≤ dist (mark f s e) (X f a) ∧ ‖X f b‖ ≤ N ∧
    (occMass f 1 (cluster f (mark f s e) ∩ ball (X f a) (r/4))).toReal < m

def bad (f : Ω) (s : ℝ) (e : Option Route) (a b r m N : ℝ) :=
  deficit f s e a b r m N ∧ ∃ t ∈ Icc a (a+(b-a)/2), X f t ∈ target f a b r (mark f s e)

def cert (f : Ω) (s : ℝ) (e : Option Route) (a b r m N : ℝ) (q : ℝ × Crew) :=
  deficit f s e a b r m N ∧ q.1 ∈ Icc a (a+(b-a)/2) ∧
    proofOf (exterior f a b) (mark f s e) (X f q.1) q.2 ∧ dist (X f q.1) (X f a) ≤ r/32

lemma bad_iff {f s e a b r m N} :
    bad f s e a b r m N ↔ ∃ q, cert f s e a b r m N q := by
  constructor
  · rintro ⟨h,t,ht,hx,hy⟩
    obtain ⟨G,hg⟩ := related_code.mp hx
    exact ⟨(t,G),h,ht,hg,mem_closedBall.mp hy⟩
  rintro ⟨⟨t,G⟩,h,ht,hg,hy⟩
  exact ⟨h,t,ht,related_code.mpr ⟨G,hg⟩,mem_closedBall.mpr hy⟩

variable {α : Type*} [MeasurableSpace α] {F₀ : α → Ω} {s : α → ℝ} {Y : α → ℂ}

lemma miss_meas (hf : Measurable F₀) (hy : Measurable Y) (a b : ℝ) :
    MeasurableSet {p | Disjoint (cluster (F₀ p) (Y p)) (segment (F₀ p) a b)} := by
  let H (p : α) (u : ℝ) := infDist (X (F₀ p) u) (cluster (F₀ p) (Y p))
  have he : {p | Disjoint (cluster (F₀ p) (Y p)) (segment (F₀ p) a b)} =
      (detects H a b)ᶜ := by
    ext p
    have hm (u : ℝ) : H p u ≤ 0 ↔ X (F₀ p) u ∈ cluster (F₀ p) (Y p) := by
      rw [(cluster_compact _ _).isClosed.mem_iff_infDist_zero (cluster_ne _ _)]
      exact ⟨fun h => le_antisymm h infDist_nonneg,fun h => h.le⟩
    constructor
    · rintro h ⟨u,hu,hu'⟩
      exact disjoint_left.mp h ((hm _).mp hu') ⟨u,hu,rfl⟩
    intro h
    apply disjoint_left.mpr
    rintro _ hm' ⟨u,hu,rfl⟩
    exact h ⟨_,hu,(hm _).mpr hm'⟩
  rw [he]
  exact (detects_meas (H := H) (fun p => (continuous_infDist_pt _).comp (continuous_X _))
    (fun _ => cluster_joint hf hy (mx hf measurable_const)) _ _).compl

set_option maxHeartbeats 500000 in
lemma cert_meas (hf : Measurable F₀) (hs : Measurable s) (e : Option Route)
    (a b r m N : ℝ) {q : α → ℝ × Crew} (hq : Measurable q) :
    MeasurableSet {p | cert (F₀ p) (s p) e a b r m N (q p)} := by
  have hz := mx hf hs
  have hm : Measurable (fun p => mark (F₀ p) (s p) e) := root_meas hf hz e
  have ha := mx hf (measurable_const (a := a))
  have hb := mx hf (measurable_const (a := b))
  have ht := mx hf hq.fst
  have he : MeasurableSet {p | eligible (F₀ p) (s p) e a b} :=
    ((compact_rest a b).isClosed.measurableSet.preimage hs).inter
    ((cluster_mem hf hz hm).inter ((MeasurableSet.const _).union (miss_meas hf hz a b)))
  have hd : MeasurableSet {p | deficit (F₀ p) (s p) e a b r m N} :=
    he.inter ((measurableSet_le measurable_const (hm.dist ha)).inter
    ((measurableSet_le hb.norm measurable_const).inter
    (measurableSet_lt (mass_meas hf hm ha (r/4)).ennreal_toReal measurable_const)))
  exact hd.inter ((measurableSet_Icc.preimage hq.fst).inter
    ((proof_meas hf hm ht hq.snd _ _).inter (measurableSet_le (ht.dist ha) measurable_const)))

lemma bad_null [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]
    [StandardBorelSpace α] [SecondCountableTopology α]
    (μ : Measure α) [IsFiniteMeasure μ] (hf : Measurable F₀) (hs : Measurable s)
    (e : Option Route) (a b r m N : ℝ) :
    NullMeasurableSet {p | bad (F₀ p) (s p) e a b r m N} μ := by
  simp_rw [bad_iff]
  exact null_projection μ (cert_meas (hf.comp measurable_fst) (hs.comp measurable_fst)
    e a b r m N measurable_snd)

end
end Conjectures.BrownianBuriedPoints.ClockAux
