import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSlopeAtomDense : (by classical exact ∀ {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ], Dense {t : ℝ | μ {t} = 0}) := by
  intro μ _
  have hc : Set.Countable {x : ℝ | 0 < μ {x}} :=
    MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion
      (As := fun x : ℝ => {x}) (fun x => measurableSet_singleton x)
      (fun _ _ h => Set.disjoint_singleton.mpr h)
  have hd := hc.dense_compl ℝ
  convert hd using 1
  ext x
  simp [nonpos_iff_eq_zero]
