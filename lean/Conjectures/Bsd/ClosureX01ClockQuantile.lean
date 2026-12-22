import Mathlib

/- Rational observation times reduce all required inclusions for one
threshold to a countable intersection of full-measure sets. The prescribed
linear clock then gives the missing inclusion in measure. -/
namespace RationalClock
open Set MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {a b : ℝ} (E : Ioc a b → Set Ω)

noncomputable def stamp (q : ℚ) (x : Ω) : ℝ := by
  classical
  exact if h : (q:ℝ) ∈ Ioc a b then if x ∈ E ⟨q,h⟩ then q else b else b

noncomputable def time (x : Ω) := ⨅ q, stamp E q x

lemma measurable (h : ∀ t, MeasurableSet (E t)) : Measurable (time E) := by
  apply Measurable.iInf
  intro q
  change Measurable (fun x => stamp E q x)
  by_cases e : (q:ℝ) ∈ Ioc a b
  · simp only [stamp,dif_pos e]
    exact Measurable.ite (h _) measurable_const measurable_const
  · simp only [stamp,dif_neg e]
    exact measurable_const

lemma bounded (h : a ≤ b) (q : ℚ) (x : Ω) : stamp E q x ∈ Icc a b := by
  unfold stamp
  split
  next e =>
    split
    · exact ⟨e.1.le,e.2⟩
    · exact ⟨h,le_rfl⟩
  next => exact ⟨h,le_rfl⟩

lemma low (h : a ≤ b) (x) : BddBelow (range fun q => stamp E q x) := by
  exact ⟨a,forall_mem_range.mpr fun q => (bounded E h q x).1⟩

lemma cover (h : a ≤ b) (mono : ∀ s t, s ≤ t → E s ≤ᵐ[μ] E t)
    (t : Ioc a b) : (time E ⁻¹' Iio t.val) ≤ᵐ[μ] E t := by
  have aux (q : ℚ) : ∀ᵐ x ∂μ, stamp E q x < t.val → x ∈ E t := by
    by_cases e : (q:ℝ) ∈ Ioc a b
    · by_cases l : (q:ℝ) < t.val
      · filter_upwards [mono ⟨q,e⟩ t l.le] with x hx he
        simp only [stamp,dif_pos e] at he
        split at he
        · exact hx (by assumption)
        · exact (not_lt.mpr t.2.2 he).elim
      · exact Eventually.of_forall fun x he => by
          simp only [stamp,dif_pos e] at he
          split at he
          · exact (l he).elim
          · exact (not_lt.mpr t.2.2 he).elim
    · exact Eventually.of_forall fun x he => by
        simp only [stamp,dif_neg e] at he
        exact (not_lt.mpr t.2.2 he).elim
  filter_upwards [ae_all_iff.mpr aux] with x hx
  intro he
  obtain ⟨q,hq⟩ := (ciInf_lt_iff (low E h x)).mp he
  exact hx q hq

end RationalClock

open Set MeasureTheory Filter RationalClock in
theorem Conjectures.Bsd.ClosureX01ClockQuantile : (by classical exact (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ] {a b : ℝ},
  a ≤ b → ∀ (E : Set.Ioc a b → Set Ω), (∀ t, MeasurableSet (E t)) →
  (∀ s t, s ≤ t → E s ≤ᵐ[μ] E t) → ∀ {k : ℝ},
  (∀ t, μ.real (E t) = ((t : ℝ) - a) * k) → μ.real Set.univ = (b - a) * k →
  ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, f ω ∈ Set.Icc a b) ∧
    (∀ᵐ ω ∂μ, f ω ∈ Set.Ico a b) ∧
    ∀ t : Set.Ioc a b, (f ⁻¹' Set.Iio t.val) =ᵐ[μ] E t)) := by
  classical
  intro Ω _ μ _ a b h E m mono k shape total
  have ht := RationalClock.measurable E m
  have bound (x) : time E x ∈ Icc a b :=
    ⟨le_ciInf fun q => (bounded E h q x).1,ciInf_le_of_le (low E h x) 0 (bounded E h _ x).2⟩
  have mass (t : ℝ) (l : a < t) (u : t ≤ b) :
      (t-a)*k ≤ μ.real (time E ⁻¹' Iio t) := by
    by_contra! e
    have hp : 0 < k := pos_of_mul_pos_right (lt_of_le_of_lt measureReal_nonneg e) (sub_pos.mpr l).le
    obtain ⟨q,hq,qt⟩ := exists_rat_btwn
      (show max a (μ.real (time E ⁻¹' Iio t)/k + a) < t from
        max_lt l (lt_sub_iff_add_lt.mp ((div_lt_iff₀ hp).mpr e)))
    obtain ⟨r,z⟩ := max_lt_iff.mp hq
    have hq' : (q:ℝ) ∈ Ioc a b := ⟨r,qt.le.trans u⟩
    have sub : E ⟨q,hq'⟩ ⊆ time E ⁻¹' Iio t := by
      intro x hx
      refine lt_of_le_of_lt (ciInf_le (low E h x) q) ?_
      simpa [stamp,hq',hx] using qt
    have j := measureReal_mono (μ:=μ) sub
    rw [shape] at j
    exact (not_lt.mpr j) ((div_lt_iff₀ hp).mp (lt_sub_iff_add_lt.mpr z))
  refine ⟨time E,ht,bound,?_,?_⟩
  · have full : (time E ⁻¹' Iio b) =ᵐ[μ] (Set.univ : Set Ω) := by
      apply (ae_eq_univ_iff_measure_eq (ht measurableSet_Iio).nullMeasurableSet).mpr
      apply le_antisymm (measure_mono (subset_univ _))
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      change μ.real _ ≤ μ.real _
      rw [total]
      rcases h.eq_or_lt with rfl|l
      · simp
      · exact mass b l le_rfl
    filter_upwards [full] with x hx
    exact ⟨(bound x).1,show x ∈ time E ⁻¹' Iio b from hx.mpr trivial⟩
  · intro t
    apply ae_eq_of_ae_subset_of_measure_ge (cover E h mono t) _ (ht measurableSet_Iio).nullMeasurableSet (measure_ne_top _ _)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change μ.real _ ≤ μ.real _
    rw [shape]
    exact mass t t.2.1 t.2.2
