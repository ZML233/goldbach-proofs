import Conjectures.BrownianBuriedPoints.ContinuousFront.Distribution
import Mathlib.MeasureTheory.Measure.Continuity

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets and Excursions (Apache-2.0).
-/

open Set Topology Filter MeasureTheory
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase
noncomputable section

/-- Right continuity is necessary even when the interval law is the only requirement. -/
lemma right_of_law {f : Ω} {b : ℝ} {ν : Measure ℝ}
    (hl : ∀ t : ℝ, 0 ≤ t → ν (Ioc 0 t) = ENNReal.ofReal (b - front f b t))
    {t : ℝ} (ht : 0 ≤ t) : ContinuousWithinAt (disp f b) (Ici t) t := by
  have hcap : (⋂ r > t, Ioc (0 : ℝ) r) = Ioc 0 t := by
    ext x
    simp only [mem_iInter, mem_Ioc]
    constructor
    · intro hx
      refine ⟨(hx _ (lt_add_one t)).1, ?_⟩
      by_contra! h
      obtain ⟨r,hr,hr'⟩ := exists_between h
      exact hr'.not_ge (hx r hr).2
    exact fun h _ hr => ⟨h.1,h.2.trans hr.le⟩
  have hlim := tendsto_measure_biInter_gt (μ := ν) (a := t) (s := fun u => Ioc 0 u)
    (fun _ _ => measurableSet_Ioc.nullMeasurableSet) (fun _ _ _ h => Ioc_subset_Ioc_right h)
    ⟨_,lt_add_one t, by rw [hl _ (ht.trans (lt_add_one t).le)]; exact ENNReal.ofReal_ne_top⟩
  rw [hcap] at hlim
  have hfin : ν (Ioc 0 t) ≠ ⊤ := by rw [hl _ ht]; exact ENNReal.ofReal_ne_top
  have ha (u : ℝ) (hu : 0 ≤ u) : (ν (Ioc 0 u)).toReal = disp f b u := by
    rw [hl _ hu, ENNReal.toReal_ofReal (sub_nonneg.mpr (front_le_bank f b u))]
    rfl
  rw [← continuousWithinAt_Ioi_iff_Ici]
  change Tendsto _ _ _
  have h := (ENNReal.tendsto_toReal hfin).comp hlim
  rw [ha _ ht] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun u hu => ha u (ht.trans (le_of_lt hu)))

/-- For any Stieltjes function, almost every time for its measure is a strict record. -/
theorem strict_record (g : StieltjesFunction ℝ) :
    ∀ᵐ t ∂g.measure, ∀ s < t, g s < g t := by
  have hq (q : ℚ) : ∀ᵐ t ∂g.measure, (q : ℝ) < t → g q < g t := by
    let E := {t : ℝ | (q : ℝ) < t ∧ g t = g q}
    obtain ⟨D,hd,hdc,hco⟩ := exists_countable_subset_mem_closure_inter_Ici E
    have hnull : g.measure (⋃ u ∈ D, Ioc (q : ℝ) u) = 0 := by
      refine (measure_biUnion_null_iff hdc).mpr ?_
      intro u hu
      rw [g.measure_Ioc, (hd hu).2, sub_self, ENNReal.ofReal_zero]
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro t ht
    change ¬ ((q : ℝ) < t → g q < g t) at ht
    push Not at ht
    have hte : t ∈ E := ⟨ht.1, le_antisymm ht.2 (g.mono ht.1.le)⟩
    obtain ⟨u,⟨hu,htu⟩,_⟩ := Metric.mem_closure_iff.mp (hco t hte) 1 zero_lt_one
    exact mem_biUnion hu ⟨ht.1,htu⟩
  filter_upwards [ae_all_iff.mpr hq] with t ht
  intro s hst
  obtain ⟨q,hq',hqt⟩ := exists_rat_btwn hst
  exact (g.mono hq'.le).trans_lt (ht q hqt)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
