import Conjectures.BrownianBuriedPoints.Clock.Label
import Conjectures.BrownianBuriedPoints.Clock.Meas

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

variable {α : Type*} [MeasurableSpace α] {H : α → ℝ → ℝ} {F₀ : α → Ω}
  {Y Z : α → ℂ} {t : α → ℝ}

def detects (H : α → ℝ → ℝ) (a b : ℝ) := {z | ∃ u ∈ Icc a b, H z u ≤ 0}

lemma detects_meas (hc : ∀ f, Continuous (H f)) (hm : ∀ u, Measurable (fun f => H f u))
    (a b : ℝ) : MeasurableSet (detects H a b) := by
  rcases lt_or_ge b a with h|h
  · simp [detects,Icc_eq_empty_of_lt h]
  let J := Icc a b
  let _ : Nonempty J := ⟨⟨a,le_rfl,h⟩⟩
  let d := TopologicalSpace.denseSeq J
  have he : detects H a b = ⋂ n : ℕ, ⋃ k : ℕ, {f | H f (d k) < 1 / (n+1:ℝ)} := by
    ext f
    simp only [detects,mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · rintro ⟨t,ht,ht'⟩ n
      exact (TopologicalSpace.denseRange_denseSeq J).exists_mem_open
        (isOpen_lt ((hc f).comp continuous_subtype_val) continuous_const)
        ⟨⟨t,ht⟩,ht'.trans_lt (by positivity : 0 < 1 / (n+1:ℝ))⟩
    intro hf
    obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h) (hc f).continuousOn
    refine ⟨t,ht,le_of_not_gt fun hpos => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
    obtain ⟨k,hk⟩ := hf n
    exact (ht' (d k).property).not_gt (hk.trans hn)
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (hm _) measurable_const

lemma mx (hf : Measurable F₀) (ht : Measurable t) :
    Measurable fun a => X (F₀ a) (t a) :=
  path_joint.measurable.comp (hf.prodMk ht)

lemma label_meas (hf : Measurable F₀) (hy : Measurable Y) (e : Route) :
    Measurable fun a => label (F₀ a) (cluster (F₀ a) (Y a)) e := by
  apply mx hf
  apply (walk_cont e).measurable.comp
  let L (a : α) (u : ℝ) := infDist (X (F₀ a) (walk e u)) (cluster (F₀ a) (Y a))
  have hl (a : α) : Continuous (L a) :=
    (continuous_infDist_pt _).comp ((continuous_X _).comp (walk_cont _))
  have hm (u : ℝ) : Measurable (fun a => L a u) :=
    cluster_joint hf hy (mx hf measurable_const)
  refine measurable_of_Iic fun b => ?_
  have he : (fun a => sInf (stops (F₀ a) (cluster (F₀ a) (Y a)) e)) ⁻¹' Iic b =
      {a | 1 ≤ b} ∪ detects L 0 b := by
    ext a
    let Q : Ω → ℝ → ℝ := fun _ => L a
    have hg : Gauge 0 Q :=
      ⟨fun _ => hl _,fun _ => measurable_const,fun _ _ _ _ _ => rfl⟩
    have he' : stops (F₀ a) (cluster (F₀ a) (Y a)) e = alarmSet Q 0 1 (F₀ a) := by
      unfold stops alarmSet
      congr 1
      ext u
      simp only [mem_ofPred_eq]
      refine and_congr_right fun _ => ?_
      rw [(cluster_compact _ _).isClosed.mem_iff_infDist_zero (cluster_ne _ _)]
      exact ⟨fun h => h.le,fun h => le_antisymm h infDist_nonneg⟩
    rw [mem_preimage,mem_Iic,he']
    exact hg.alarm_le (f := F₀ a) zero_le_one
  rw [he]
  exact (MeasurableSet.const _).union (detects_meas hl hm _ _)

def root (f : Ω) (z : ℂ) : Option Route → ℂ
  | none => z
  | some e => label f (cluster f z) e

lemma root_meas (hf : Measurable F₀) (hy : Measurable Y) (e : Option Route) :
    Measurable fun a => root (F₀ a) (Y a) e := by
  cases e
  · exact hy
  exact label_meas hf hy _

lemma mass_meas (hf : Measurable F₀) (hy : Measurable Y) (hz : Measurable Z) (r : ℝ) :
    Measurable fun a => occMass (F₀ a) 1 (cluster (F₀ a) (Y a) ∩ ball (Z a) r) := by
  have hm : MeasurableSet {p : α × ℝ | p.2 ∈ I_unit ∧ X (F₀ p.1) p.2 ∈
      cluster (F₀ p.1) (Y p.1) ∩ ball (Z p.1) r} := by
    have hx := mx (hf.comp (@measurable_fst α ℝ _ _)) measurable_snd
    exact (measurableSet_Icc.preimage measurable_snd).inter
      ((cluster_mem (hf.comp measurable_fst) (hy.comp measurable_fst) hx).inter
        (measurableSet_lt (hx.dist (hz.comp measurable_fst)) measurable_const))
  exact measurable_measure_prodMk_left (ν := volume) hm

end
end Conjectures.BrownianBuriedPoints.ClockAux
