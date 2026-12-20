import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Restart

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

/-- A continuous observation of the path. Only its values after time a are tested. -/
structure Gauge (a : ℝ) (H : Ω → ℝ → ℝ) : Prop where
  cont : ∀ f, Continuous (H f)
  meas : ∀ u, Measurable (fun f => H f u)
  same : ∀ f g t, a ≤ t → EqOn (X f) (X g) (Icc 0 t) → H f t = H g t

def scan (H : Ω → ℝ → ℝ) (a b : ℝ) :=
  {f | ∃ t ∈ Icc a b, H f t ≤ 0}

def alarmSet (H : Ω → ℝ → ℝ) (a b : ℝ) (f : Ω) :=
  insert b {t | a ≤ t ∧ H f t ≤ 0}
def alarm (H : Ω → ℝ → ℝ) (a b : ℝ) (f : Ω) := sInf (alarmSet H a b f)

def Observed (a : ℝ) (B : Set Ω) : Prop := MeasurableSet B ∧
  ∀ f g, EqOn (X f) (X g) (Icc 0 a) → (f ∈ B ↔ g ∈ B)

variable {a b c t : ℝ} {f g : Ω} {H : Ω → ℝ → ℝ} {B : Set Ω}

lemma Observed.univ (a : ℝ) : Observed a Set.univ :=
  ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩

lemma scan_meas (hc : ∀ f, Continuous (H f)) (hm : ∀ u, Measurable (fun f => H f u))
    (a b : ℝ) : MeasurableSet (scan H a b) := by
  rcases lt_or_ge b a with h|h
  · simp [scan,Icc_eq_empty_of_lt h]
  let J := Icc a b
  let _ : Nonempty J := ⟨⟨a,le_rfl,h⟩⟩
  let d := TopologicalSpace.denseSeq J
  have he : scan H a b = ⋂ n : ℕ, ⋃ k : ℕ, {f | H f (d k) < 1 / (n+1:ℝ)} := by
    ext f
    simp only [scan,mem_ofPred_eq,mem_iInter,mem_iUnion]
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

lemma Gauge.observed (h : Gauge a H) (b : ℝ) : Observed b (scan H a b) := by
  refine ⟨scan_meas h.cont h.meas _ _,fun f g he => ?_⟩
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  rw [h.same f g u hu.1 (he.mono (Icc_subset_Icc_right hu.2))]

lemma Gauge.least (h : Gauge a H) (hab : a ≤ b) (f : Ω) :
    IsLeast (alarmSet H a b f) (alarm H a b f) := by
  have hc : IsClosed (alarmSet H a b f) :=
    by
      rw [alarmSet,← singleton_union]
      exact isClosed_singleton.union (isClosed_Ici.inter (isClosed_le (h.cont f) continuous_const))
  have hb : BddBelow (alarmSet H a b f) :=
    ⟨a,fun t ht => ht.elim (fun e => hab.trans_eq e.symm) (fun h' => h'.1)⟩
  exact ⟨hc.csInf_mem ⟨b,.inl rfl⟩ hb,fun _ h' => csInf_le hb h'⟩

lemma Gauge.bounds (h : Gauge a H) (hab : a ≤ b) (f : Ω) :
    alarm H a b f ∈ Icc a b :=
  ⟨(h.least hab f).1.elim (fun e => hab.trans_eq e.symm) (fun h' => h'.1),
    (h.least hab f).2 (.inl rfl)⟩

lemma Gauge.alarm_le (h : Gauge a H) (hab : a ≤ b) :
    alarm H a b f ≤ t ↔ b ≤ t ∨ f ∈ scan H a t := by
  have hl := h.least hab f
  constructor
  · intro ht
    rcases hl.1 with e|ha
    · exact .inl (e ▸ ht)
    exact .inr ⟨_,⟨ha.1,ht⟩,ha.2⟩
  rintro (ht|⟨s,hs,hs'⟩)
  · exact (hl.2 (.inl rfl)).trans ht
  exact (hl.2 (.inr ⟨hs.1,hs'⟩)).trans hs.2

lemma Gauge.hits (h : Gauge a H) (hab : a ≤ b) (hf : f ∈ scan H a b) :
    H f (alarm H a b f) ≤ 0 := by
  obtain ⟨s,hs,hs'⟩ := hf
  have hl := h.least hab f
  rcases hl.1 with he|ha
  · have eq := le_antisymm (hl.2 (.inr ⟨hs.1,hs'⟩)) (hs.2.trans_eq he.symm)
    exact eq.symm ▸ hs'
  exact ha.2

theorem Gauge.past (h : Gauge a H) (ha : 0 ≤ a) (hab : a ≤ b) (ho : Observed a B) :
    Past (alarm H a b) B := by
  refine ⟨fun f => ha.trans (h.bounds hab f).1,ho.1,fun t _ => ⟨?_,?_⟩⟩
  · simp only [h.alarm_le hab,ofPred_or]
    exact (MeasurableSet.const _).union (h.observed t).1
  intro f g he ht
  have hat := (h.bounds hab f).1.trans ht
  exact ⟨(h.alarm_le hab).mpr (((h.alarm_le hab).mp ht).imp_right
    ((h.observed t).2 f g he).mp),ho.2 f g (he.mono (Icc_subset_Icc_right hat))⟩

def sensor (x : ℂ) (r : ℝ) (f : Ω) (t : ℝ) := dist (X f t) x - r

lemma gauge_sensor (x : ℂ) (r : ℝ) (ha : 0 ≤ a) : Gauge a (sensor x r) := by
  refine ⟨fun f => ((continuous_X f).dist continuous_const).sub continuous_const,
    fun u => ((measurable_X_eval u).dist measurable_const).sub measurable_const,?_⟩
  intro f g t ht he
  rw [sensor,sensor,he (show t ∈ Icc 0 t from ⟨ha.trans ht,le_rfl⟩)]

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
