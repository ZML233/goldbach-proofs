import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedMw : (by classical exact ∀ {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] (i : A) (f : (A → B) → ℝ), ∑ α : A → B, ∑ j : B, f (Function.update α i j) = ∑ α : A → B, ∑ _ : B, f α) := by
  classical
  intro A B _ _ _ i f
  have h1 : ∑ α : A → B, ∑ j : B, f (Function.update α i j) =
      ∑ p : (A → B) × B, f (Function.update p.1 i p.2) :=
    (Fintype.sum_prod_type (fun p : (A → B) × B => f (Function.update p.1 i p.2))).symm
  have h2 : ∑ α : A → B, ∑ _ : B, f α = ∑ p : (A → B) × B, f p.1 :=
    (Fintype.sum_prod_type (fun p : (A → B) × B => f p.1)).symm
  rw [h1, h2]
  let e : (A → B) × B ≃ (A → B) × B :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun ⟨α, j⟩ => by
        simp [Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨α, j⟩ => by
        simp [Function.update_idem, Function.update_eq_self] }
  exact Fintype.sum_equiv e (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
