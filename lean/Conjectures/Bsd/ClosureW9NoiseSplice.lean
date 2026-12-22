import Mathlib
open MeasureTheory Finset

theorem Conjectures.Bsd.ClosureW9NoiseSplice : (by classical exact ∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ] (s : Finset ℕ), MeasureTheory.MeasurePreserving (fun uv : (ℕ → α) × (ℕ → α) => fun i => if i ∈ s then uv.1 i else uv.2 i) ((MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)).prod (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ))) (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ))) := by
  intro α inst μ prob s
  let f := fun uv : (ℕ → α) × (ℕ → α) => fun i => if i ∈ s then uv.1 i else uv.2 i
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ s
    · simpa only [Function.comp_def,f,h,ite_true] using (measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : (ℕ → α) × (ℕ → α) → ℕ → α))
    · simpa only [Function.comp_def,f,h,ite_false] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : (ℕ → α) × (ℕ → α) → ℕ → α))
  refine ⟨hf,Measure.eq_infinitePi _ ?_⟩
  intro I t ht
  have e : f ⁻¹' (Set.pi (↑I) t) =
      (Set.pi (↑(I.filter fun i => i ∈ s)) t) ×ˢ (Set.pi (↑(I.filter fun i => i ∉ s)) t) := by
    ext uv
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,mem_coe,mem_filter]
    constructor
    · intro h
      constructor
      · intro i hi;simpa [f,hi.2] using h i hi.1
      · intro i hi;simpa [f,hi.2] using h i hi.1
    · rintro ⟨a,b⟩ i hi
      by_cases h : i ∈ s
      · simpa [f,h] using a i ⟨hi,h⟩
      · simpa [f,h] using b i ⟨hi,h⟩
  rw [Measure.map_apply hf (MeasurableSet.pi I.countable_toSet (fun i _ => ht i)),e,
    Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => ht i),Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact prod_filter_mul_prod_filter_not _ _ _
