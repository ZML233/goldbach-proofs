import Conjectures.BrownianBuriedPoints.ContinuousFront.PrefixChain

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
variable {P : Measure F} [IsProbabilityMeasure P]
  {ι : Type} {p b a m N ε r t : ℝ} {z u : ℂ} {d : ι → ℝ} {i j : ι}
  {f g : Ω}

/-- A barrier before any other test disk is entered. The location of the
barrier center may differ from the test center by a small fraction of r. -/
def interrupts (z : ℂ) (ε : ℝ) (d : ι → ℝ) (i : ι) (u : ℂ) :=
  {g : Ω | ∃ t : ℝ, 0 ≤ t ∧
    (∀ s ∈ Icc 0 t, ∀ j, j ≠ i → ε*d j < dist (u + X g s) (z - d j)) ∧
    ∃ y : ℂ, dist y z ≤ ε*d i ∧
      fence (d i) ((fun s => u + X g s - y) '' Icc 0 t)}

def diskChance (μ : Measure Ω) (p ε : ℝ) (d : ι → ℝ) :=
  ∀ (z : ℂ) (i : ι) (u : ℂ), dist u (z - d i) ≤ ε*d i →
    p ≤ μ.real (interrupts z ε d i u)

def probe (z : ℂ) (ε N : ℝ) (d : ι → ℝ) (i : ι) :=
  alarm (sensor (z - d i) (ε*d i)) 0 N

lemma probe_past (z : ℂ) (ε : ℝ) (hN : 0 ≤ N) (d : ι → ℝ) (i : ι) :
    Past (probe z ε N d i) univ :=
  (gauge_sensor _ _ le_rfl).past le_rfl hN (Observed.univ _)

lemma probe_hit (hN : 0 ≤ N) (ht : probe z ε N d i f < N) :
    dist (X f (probe z ε N d i f)) (z - d i) ≤ ε*d i :=
  sub_nonpos.mp ((((gauge_sensor (z - d i) (ε*d i) le_rfl).least hN f).1.resolve_left ht.ne).2)

lemma probe_le (hN : 0 ≤ N) (ht : 0 ≤ t)
    (h : dist (X f t) (z - d i) ≤ ε*d i) :
    probe z ε N d i f ≤ t :=
  ((gauge_sensor (z - d i) (ε*d i) le_rfl).least hN f).2 (.inr ⟨ht,sub_nonpos.mpr h⟩)

def probeEnd (z : ℂ) (b m ε N : ℝ) (d : ι → ℝ) :=
  {f | ∃ s : ℚ, 0 ≤ (s:ℝ) ∧ (s:ℝ) < N ∧
    (∀ j, probe z ε N d j f ≤ s) ∧
    infDist z (reach (T f s) (bank b)) < m/8 ∧ z.re - m/8 < front f b s}

lemma bankDist_meas (z : ℂ) (b : ℝ) (ht : 0 ≤ t) :
    Measurable (fun f => infDist z (reach (T f t) (bank b))) := by
  have hm : Measurable (fun f => resize2 t.toNNReal f) :=
    (resize_cont.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      (resize_cont.measurable.comp (measurable_const.prodMk measurable_snd))
  have he := (measurable_near (closed_bank b) (bank_ne b) z).comp hm
  simpa only [Function.comp_def,resize_trace,Real.coe_toNNReal _ ht] using! he

lemma probeEnd_meas [Fintype ι] (z : ℂ) (b m ε : ℝ) (hN : 0 ≤ N) (d : ι → ℝ) :
    MeasurableSet (probeEnd z b m ε N d) := by
  simp only [probeEnd,ofPred_exists]
  refine MeasurableSet.iUnion fun s => ?_
  by_cases hs : 0 ≤ (s:ℝ)
  swap
  · simp [hs]
  simp only [hs,true_and,ofPred_and,ofPred_forall]
  exact (MeasurableSet.const _).inter ((MeasurableSet.iInter fun i =>
    measurableSet_le (probe_past z ε hN d i).meas measurable_const).inter
    ((measurableSet_lt (bankDist_meas z b hs) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_front s b))))

lemma gap_small {y : ℂ} (hε : ε ≤ 1/8) (hm : 0 < m) (hr : m ≤ r)
    (hy : dist y z ≤ ε*r)
    (hnear : infDist z (reach (T f t) (bank b)) < m/8) :
    gap (z.re - m/8) b (T f t) y < r/2 := by
  have hy' := hy.trans (mul_le_mul_of_nonneg_right hε (hm.trans_le hr).le)
  rw [gap,max_lt_iff]
  constructor
  · let v : ℂ := z - ((m/8:ℝ):ℂ)
    have hv : v ∈ west (z.re-m/8) := by simp [v,west]
    have hd : dist z v = m/8 := by
      rw [dist_eq_norm,show v = z - ((m/8:ℝ):ℂ) from rfl,sub_sub_cancel,
        Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (infDist_le_dist_of_mem
      (show v ∈ reach (T f t) (west (z.re - m/8)) from .inl hv))
      ((dist_triangle _ z _).trans_lt (by linarith))
  obtain ⟨v,hv,hv'⟩ := (infDist_lt_iff (reach_ne (bank_ne b) _)).mp hnear
  exact lt_of_le_of_lt (infDist_le_dist_of_mem hv)
    ((dist_triangle _ z _).trans_lt (by linarith))

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
