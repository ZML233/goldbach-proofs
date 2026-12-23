import Mathlib

open MeasureTheory

theorem Conjectures.Goldbach.BsdClosureRadcomSlopeAtomIff : (by classical exact ∀ {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ] (t : ℝ), μ.real (Set.Ici t) = μ.real (Set.Ioi t) ↔ μ {t} = 0) := by
  intro μ _ t
  have h1 : Set.Ici t = Set.Ioi t ∪ {t} := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq.symm
    · intro h
      rcases h with h | h
      · exact le_of_lt h
      · rw [h]
  have hdisj : Disjoint (Set.Ioi t) {t} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_Ioi, Set.mem_singleton_iff] at hx hx'
    linarith
  have hunion : μ (Set.Ici t) = μ (Set.Ioi t) + μ {t} := by
    rw [h1, measure_union hdisj (measurableSet_singleton t)]
  have hmeas1 : μ (Set.Ioi t) ≠ ⊤ := measure_ne_top _ _
  have hmeas2 : μ {t} ≠ ⊤ := measure_ne_top _ _
  have hreal : μ.real (Set.Ici t) = μ.real (Set.Ioi t) + μ.real {t} := by
    rw [Measure.real, Measure.real, Measure.real, hunion, ENNReal.toReal_add hmeas1 hmeas2]
  constructor
  · intro h
    have hz : μ.real {t} = 0 := by linarith
    have hz' : (μ {t}).toReal = 0 := by simpa [Measure.real] using hz
    rcases (ENNReal.toReal_eq_zero_iff (μ {t})).mp hz' with h0 | htop
    · exact h0
    · exact absurd htop hmeas2
  · intro h
    have hz : μ.real {t} = 0 := by rw [Measure.real, h]; simp
    linarith
