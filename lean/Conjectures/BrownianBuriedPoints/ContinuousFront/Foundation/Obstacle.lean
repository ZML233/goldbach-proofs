import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Sensor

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

/-- A closed connected target fixed by the path through time a. -/
structure Obstacle (a : ℝ) (H : Ω → Set ℂ) : Prop where
  start : 0 ≤ a
  closed : ∀ f, IsClosed (H f)
  ne : ∀ f, (H f).Nonempty
  conn : ∀ f, IsPreconnected (H f)
  same : ∀ f g, EqOn (X f) (X g) (Icc 0 a) → H f = H g
  meas : ∀ t, Measurable (fun f => infDist (X f t) (H f))

variable {H : Ω → Set ℂ} {A : Set ℂ} {a b c r t : ℝ} {f : Ω}

lemma fixed_obstacle (ha : 0 ≤ a) (hc : IsClosed A) (hn : A.Nonempty)
    (hp : IsPreconnected A) : Obstacle a (fun _ => A) :=
  ⟨ha,fun _ => hc,fun _ => hn,fun _ => hp,fun _ _ _ => rfl,
    fun t => (continuous_infDist_pt _).measurable.comp (measurable_X_eval t)⟩

lemma trace_obstacle (hc : 0 ≤ c) (hca : c ≤ a) :
    Obstacle a (fun f => T f c) := by
  have hn (f : Ω) : (T f c).Nonempty := ⟨X f 0,0,⟨le_rfl,hc⟩,rfl⟩
  refine ⟨hc.trans hca,fun f => (compact_trace f c).isClosed,hn,
    fun f => isPreconnected_Icc.image _ (continuous_X f).continuousOn,
    fun _ _ he => (he.mono (Icc_subset_Icc_right hca)).image_eq,?_⟩
  intro u
  refine measurable_of_Iic fun r => ?_
  let K (f : Ω) (s : ℝ) := dist (X f u) (X f s) - r
  have eq : (fun f => infDist (X f u) (T f c)) ⁻¹' Iic r = scan K 0 c := by
    ext f
    rw [mem_preimage,mem_Iic]
    constructor
    · intro h
      obtain ⟨_,⟨s,hs,rfl⟩,he⟩ :=
        (compact_trace f c).isClosed.exists_infDist_eq_dist (hn f) (X f u)
      exact ⟨s,hs,sub_nonpos.mpr (he.symm.trans_le h)⟩
    rintro ⟨s,hs,hs'⟩
    exact (infDist_le_dist_of_mem (show X f s ∈ T f c from ⟨s,hs,rfl⟩)).trans (sub_nonpos.mp hs')
  rw [eq]
  exact scan_meas (fun f => (continuous_const.dist (continuous_X f)).sub continuous_const)
    (fun s => ((measurable_X_eval _).dist (measurable_X_eval s)).sub measurable_const) _ _

def watch (H : Ω → Set ℂ) (r : ℝ) (f : Ω) (t : ℝ) :=
  infDist (X f t) (H f) - r

def encounter (H : Ω → Set ℂ) (a b r : ℝ) := alarm (watch H r) a b

namespace Obstacle
variable (h : Obstacle a H) (hab : a ≤ b)
include h

lemma gauge (r : ℝ) : Gauge a (watch H r) := by
  refine ⟨fun f => ((continuous_infDist_pt _).comp (continuous_X f)).sub continuous_const,
    fun t => (h.meas t).sub measurable_const,?_⟩
  intro f g t ht he
  rw [watch,watch,h.same f g (he.mono (Icc_subset_Icc_right ht)),
    he (show t ∈ Icc 0 t from ⟨h.start.trans ht,le_rfl⟩)]

include hab

lemma past (r : ℝ) : Past (encounter H a b r) univ :=
  (h.gauge r).past h.start hab (Observed.univ _)

lemma span (r : ℝ) (f : Ω) : encounter H a b r f ∈ Icc a b :=
  (h.gauge r).bounds hab f

lemma le_hit (ha : a ≤ t) (ht : X f t ∈ H f) (hr : 0 ≤ r) :
    encounter H a b r f ≤ t :=
  ((h.gauge r).least hab f).2 (.inr ⟨ha,sub_nonpos.mpr
    ((infDist_zero_of_mem ht).trans_le hr)⟩)

lemma near (he : encounter H a b r f < b) :
    infDist (X f (encounter H a b r f)) (H f) ≤ r :=
  sub_nonpos.mp (((h.gauge r).least hab f).1.resolve_left he.ne).2

lemma hit (he : encounter H a b 0 f < b) :
    X f (encounter H a b 0 f) ∈ H f :=
  ((h.closed f).mem_iff_infDist_zero (h.ne f)).mpr
    (le_antisymm (h.near hab he) infDist_nonneg)

lemma strict_before (ht : t ∈ Ico a (encounter H a b r f)) :
    r < infDist (X f t) (H f) :=
  lt_of_not_ge fun he => ht.2.not_ge
    (((h.gauge r).least hab f).2 (.inr ⟨ht.1,sub_nonpos.mpr he⟩))

lemma sooner (hr : 0 ≤ r) (f : Ω) :
    encounter H a b r f ≤ encounter H a b 0 f := by
  rcases (h.span hab 0 f).2.eq_or_lt with he|he
  · exact (h.span hab r f).2.trans_eq he.symm
  exact h.le_hit hab (h.span hab 0 f).1 (h.hit hab he) hr

lemma exact_dist (hr : r ≤ infDist (X f a) (H f)) (he : encounter H a b r f < b) :
    infDist (X f (encounter H a b r f)) (H f) = r := by
  have hn := h.near hab he
  have hc : Continuous (fun s => infDist (X f s) (H f)) :=
    (continuous_infDist_pt _).comp (continuous_X f)
  obtain ⟨t,ht,he'⟩ := intermediate_value_Icc' (h.span hab r f).1 hc.continuousOn
    (show r ∈ Icc _ _ from ⟨hn,hr⟩)
  rcases ht.2.eq_or_lt with eq|lt
  · exact eq ▸ he'
  exact False.elim ((h.strict_before hab ⟨ht.1,lt⟩).ne he'.symm)

lemma separating (hr : r ≤ infDist (X f a) (H f)) (he : encounter H a b r f < b)
    (ht : t ∈ Icc a (encounter H a b r f)) {z : ℂ} (hz : z ∈ H f) : r ≤ dist (X f t) z := by
  refine le_trans ?_ (infDist_le_dist_of_mem hz)
  rcases ht.2.eq_or_lt with e|e
  · rw [e,h.exact_dist hab hr he]
  exact (h.strict_before hab ⟨ht.1,e⟩).le

theorem tends (f : Ω) : Tendsto (fun n : ℕ => encounter H a b (1/(n+1:ℝ)) f)
    atTop (𝓝 (encounter H a b 0 f)) := by
  rw [tendsto_order]
  refine ⟨?_,fun c hc => Eventually.of_forall fun n =>
    (h.sooner hab (by positivity) f).trans_lt hc⟩
  intro c hc
  rcases lt_or_ge c a with hca|hca
  · exact Eventually.of_forall fun n => hca.trans_le (h.span hab _ f).1
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hca)
    ((continuous_infDist_pt (H f)).comp (continuous_X f)).continuousOn
  have hs' := h.strict_before hab (show s ∈ Ico a (encounter H a b 0 f) from
    ⟨hs.1,hs.2.trans_lt hc⟩)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hs')] with n hn
  by_contra! he
  exact hn.not_ge ((hm ⟨(h.span hab _ f).1,he⟩).trans
    (h.near hab (he.trans_lt (hc.trans_le (h.span hab 0 f).2))))

end Obstacle

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
