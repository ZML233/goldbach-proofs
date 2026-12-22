import Mathlib
open MeasureTheory Filter Topology Set
open scoped symmDiff

/- No lattice operations on the starting collection are needed.
Choose thresholds approaching from above the desired level while avoiding
the countably many atoms of the distribution of f. -/
namespace SeenThreshold

lemma pass {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set (MeasuredSets μ)} (A : MeasuredSets μ) (g : ℕ → MeasuredSets μ)
    (hg : ∀ n, g n ∈ closure s) (he : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, a ∈ g n ↔ a ∈ A) :
    A ∈ closure s := by
  let T n := (g n : Set α) ∆ (A : Set α)
  have h : Tendsto (fun n => μ (T n)) atTop (𝓝 (μ ∅)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
      MeasurableSet.empty (fun n => (g n).2.symmDiff A.2)
    filter_upwards [he] with a ha
    filter_upwards [ha] with n hn
    simp [T, mem_symmDiff, show a ∈ (g n : Set α) ↔ a ∈ (A : Set α) from hn]
    exact ⟨hn.mp,hn.mpr⟩
  rw [measure_empty] at h
  refine isClosed_closure.mem_of_tendsto (show Tendsto g atTop (𝓝 A) from ?_) (Eventually.of_forall hg)
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  exact h.eventually (gt_mem_nhds hε)

end SeenThreshold

theorem Conjectures.Bsd.ClosureSeedsSeenLimit : (by classical exact ∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ] (s : Set (MeasureTheory.MeasuredSets μ)), (⟨Set.univ, MeasurableSet.univ⟩ : MeasureTheory.MeasuredSets μ) ∈ s → (⟨∅, MeasurableSet.empty⟩ : MeasureTheory.MeasuredSets μ) ∈ s → (∀ x y : MeasureTheory.MeasuredSets μ, x ∈ s → y ∈ s → (⟨(x : Set α) ∪ (y : Set α), x.2.union y.2⟩ : MeasureTheory.MeasuredSets μ) ∈ s) → (∀ x y : MeasureTheory.MeasuredSets μ, x ∈ s → y ∈ s → (⟨(x : Set α) ∩ (y : Set α), x.2.inter y.2⟩ : MeasureTheory.MeasuredSets μ) ∈ s) → ∀ (F : ℕ → α → ℝ) (f : α → ℝ), (∀ n : ℕ, ∀ t : ℝ, ∃ h : MeasurableSet {a : α | t < F n a}, (⟨{a : α | t < F n a}, h⟩ : MeasureTheory.MeasuredSets μ) ∈ closure s) → Measurable f → (∀ᵐ a ∂μ, Filter.Tendsto (fun n : ℕ => F n a) Filter.atTop (nhds (f a))) → ∀ t : ℝ, ∃ h : MeasurableSet {a : α | t < f a}, (⟨{a : α | t < f a}, h⟩ : MeasureTheory.MeasuredSets μ) ∈ closure s) := by
  intro α _ μ _ s _ _ _ _ F f hF hf he t
  let T (u : ℝ) : MeasuredSets μ := ⟨{a | u < f a}, measurableSet_lt measurable_const hf⟩
  have good (u : ℝ) (hu : ¬ 0 < μ {a | f a = u}) : T u ∈ closure s := by
    choose m hm using (fun n => hF n u)
    apply SeenThreshold.pass (T u) (fun n => ⟨_,m n⟩) hm
    have ha : ∀ᵐ a ∂μ, f a ≠ u := by simpa [ae_iff] using (not_lt.mp hu).antisymm bot_le
    filter_upwards [he,ha] with a h ha'
    change ∀ᶠ n in atTop, u < F n a ↔ u < f a
    rcases ha'.lt_or_gt with hlt | hgt
    · filter_upwards [h.eventually (gt_mem_nhds hlt)] with n hn
      exact iff_of_false (not_lt.mpr (le_of_lt hn)) (not_lt.mpr hlt.le)
    · filter_upwards [h.eventually (lt_mem_nhds hgt)] with n hn
      exact iff_of_true hn hgt
  obtain ⟨u,_,hu,htu⟩ := exists_seq_strictAnti_tendsto t
  have hd := (Measure.countable_meas_level_set_pos (μ := μ) hf).dense_compl ℝ
  choose v hv hv' using fun n => hd.exists_between (hu n)
  have htv : Tendsto v atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htu
      (fun n => (hv' n).1.le) (fun n => (hv' n).2.le)
  refine ⟨(T t).2, SeenThreshold.pass (T t) (fun n => T (v n))
    (fun n => good (v n) (hv n)) ?_⟩
  apply Eventually.of_forall
  intro a
  change ∀ᶠ n in atTop, v n < f a ↔ t < f a
  by_cases h : t < f a
  · filter_upwards [htv.eventually (gt_mem_nhds h)] with n hn
    exact iff_of_true hn h
  · exact Eventually.of_forall fun n => ⟨fun h' => (hv' n).1.trans h',fun h' => (h h').elim⟩
