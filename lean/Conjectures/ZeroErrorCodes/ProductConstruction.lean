import Mathlib

theorem Conjectures.ZeroErrorCodes.ProductConstruction : (by
  classical
  exact
    let near : (m : ℕ) → Fin m → Fin m → Prop :=
      fun m s t => s = t ∨ (s.val + 1) % m = t.val ∨ (t.val + 1) % m = s.val
    let Indep : (m k : ℕ) → Finset (Fin k → Fin m) → Prop :=
      fun m k S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, ¬ near m (x i) (y i)
    ∀ (m a b : ℕ) (S : Finset (Fin a → Fin m)) (T : Finset (Fin b → Fin m)), Indep m a S → Indep m b T → ∃ U : Finset (Fin (a + b) → Fin m), Indep m (a + b) U ∧ U.card = S.card * T.card) := by
  classical
  intro near Indep m a b S T hS hT
  let f : (Fin a → Fin m) × (Fin b → Fin m) → (Fin (a+b) → Fin m) :=
    fun p => Fin.append p.1 p.2
  have hf : Function.Injective f := by
    intro p q h
    apply Prod.ext
    · funext i
      simpa only [f, Fin.append_left] using congrFun h (Fin.castAdd b i)
    · funext i
      simpa only [f, Fin.append_right] using congrFun h (Fin.natAdd a i)
  refine ⟨(S ×ˢ T).image f, ?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hq
    by_cases he : p.1 = q.1
    · have h₂ : p.2 ≠ q.2 := fun h => hne (congrArg f (Prod.ext he h))
      obtain ⟨i, hi⟩ := hT _ hp₂ _ hq₂ h₂
      exact ⟨Fin.natAdd a i, by simpa only [f, Fin.append_right] using hi⟩
    · obtain ⟨i, hi⟩ := hS _ hp₁ _ hq₁ he
      exact ⟨Fin.castAdd b i, by simpa only [f, Fin.append_left] using hi⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_product]
