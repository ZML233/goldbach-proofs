import Mathlib

theorem Conjectures.ReluMaxWidth.Padding : (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let Comp : (N p q : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N p q f => ∃ W a U b v c, ∀ x, F N p q W a U b v c x = f x
    ∀ (N p q p₂ q₂ : ℕ) (f : (Fin N → ℝ) → ℝ), p ≤ p₂ → q ≤ q₂ → Comp N p q f → Comp N p₂ q₂ f) := by
  dsimp only
  intro N p q p₂ q₂ f hp hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hq
  rintro ⟨W, a, U, b, v, c, hf⟩
  refine ⟨Fin.addCases W (fun _ => fun _ => 0), Fin.addCases a (fun _ => 0),
    Fin.addCases (fun i => Fin.addCases (U i) (fun _ => 0)) (fun _ => fun _ => 0),
    Fin.addCases b (fun _ => 0), Fin.addCases v (fun _ => 0), c, ?_⟩
  intro x
  rw [← hf x]
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    zero_mul, Finset.sum_const_zero, add_zero]
