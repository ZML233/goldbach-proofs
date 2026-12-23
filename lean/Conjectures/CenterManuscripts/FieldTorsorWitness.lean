import Mathlib

theorem Conjectures.CenterManuscripts.FieldTorsorWitness : (by
  classical
  exact ∀ (G X : Type) [AddCommGroup G] (n : ℕ) (act : G → X → X) (φ : X → G) (r : Finset G), (∀ g x, φ (act g x) = φ x + n • g) → (∀ y, ∃ t ∈ r, ∃ z, y - t = n • z) → ∀ w : G → Option X, (∀ t ∈ r, (w t = none ↔ ¬ ∃ x, φ x = t) ∧ (∀ x, w t = some x → φ x = t)) → ((Nonempty X ↔ ∃ t ∈ r, (w t).isSome = true) ∧ (∀ t ∈ r, ∀ x, w t = some x → φ x = t))) := by
  intro G X _ n act φ r ha hr w hw
  refine ⟨⟨?_, ?_⟩, fun t ht => (hw t ht).2⟩
  · rintro ⟨x⟩
    obtain ⟨t,ht,z,hz⟩ := hr (φ x)
    refine ⟨t,ht,?_⟩
    have h : φ (act (-z) x) = t := by
      rw [ha, smul_neg, ← hz]
      abel
    cases e : w t with
    | none => exact ((hw t ht).1.mp e ⟨_,h⟩).elim
    | some y => rfl
  · rintro ⟨t,ht,h⟩
    cases e : w t with
    | none => simp [e] at h
    | some y => exact ⟨y⟩
