import Mathlib

theorem Conjectures.Goldbach.BsdClosureGoodufMono : (by classical exact ∀ {ι K α : Type*} (U : Ultrafilter ι), (∀ (P : Finset K → Set ι), Antitone P → (∀ s, P s ∈ U) → ∃ r : ι → Finset K, (∀ k, ∀ᶠ i in U, k ∈ r i) ∧ (∀ᶠ i in U, i ∈ P (r i))) → ∀ (f : α → K), Function.Injective f → ∀ (P : Finset α → Set ι), Antitone P → (∀ s, P s ∈ U) → ∃ r : ι → Finset α, (∀ k, ∀ᶠ i in U, k ∈ r i) ∧ (∀ᶠ i in U, i ∈ P (r i))) := by
  classical
  intro ι K α U hU f hf P hP hPU
  let Q : Finset K → Set ι := fun t => P (t.preimage f hf.injOn)
  have hQ_anti : Antitone Q := fun t₁ t₂ h =>
    hP fun a ha => Finset.mem_preimage.mpr (h (Finset.mem_preimage.mp ha))
  have hQU : ∀ t, Q t ∈ U := fun t => hPU _
  obtain ⟨rK, hrK1, hrK2⟩ := hU Q hQ_anti hQU
  refine ⟨fun i => (rK i).preimage f hf.injOn, ?_, hrK2⟩
  intro k
  exact (hrK1 (f k)).mono fun i hi => Finset.mem_preimage.mpr hi
