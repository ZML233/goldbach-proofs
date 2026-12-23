import Mathlib

theorem Conjectures.ReluMaxWidth.ParallelSum : (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let Comp : (N p q : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N p q f => ∃ W a U b v c, ∀ x, F N p q W a U b v c x = f x
    ∀ (N p₁ q₁ p₂ q₂ : ℕ) (f g : (Fin N → ℝ) → ℝ) (s t : ℝ), Comp N p₁ q₁ f → Comp N p₂ q₂ g → Comp N (p₁ + p₂) (q₁ + q₂) (fun x => s * f x + t * g x)) := by
  classical
  intro F Comp N p₁ q₁ p₂ q₂ f g s t hf hg
  obtain ⟨W, a, U, b, v, c, hf⟩ := hf
  obtain ⟨W', a', U', b', v', c', hg⟩ := hg
  refine ⟨Fin.append W W', Fin.append a a',
    Fin.append (fun j => Fin.append (U j) (fun _ : Fin p₂ => (0 : ℝ)))
      (fun j => Fin.append (fun _ : Fin p₁ => (0 : ℝ)) (U' j)),
    Fin.append b b', Fin.append (fun j => s * v j) (fun j => t * v' j),
    s * c + t * c', ?_⟩
  intro x
  change _ = s * f x + t * g x
  rw [← hf x, ← hg x]
  simp only [F, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_assoc, ← Finset.mul_sum]
  ring
