import Mathlib

theorem Conjectures.ReluMaxWidth.ThreeInputs : (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let IsMax : (N : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N f => ∀ x : Fin N → ℝ, ∃ i : Fin N, (∀ j, x j ≤ x i) ∧ f x = x i
    let Rep : (N p q : ℕ) → Prop :=
      fun N p q => ∃ W a U b v c, IsMax N (F N p q W a U b v c)
    Rep 3 5 3) := by

  classical
  intro F IsMax Rep
  refine ⟨![![1,-1,0], ![0,1,0], ![0,-1,0], ![0,0,1], ![0,0,-1]], 0,
    ![![1,1,-1,-1,1], ![0,0,0,1,0], ![0,0,0,0,1]], 0, ![1,1,-1], 0, ?_⟩
  intro x
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hm (j) := hi j (Finset.mem_univ j)
  refine ⟨i, hm, ?_⟩
  have hp (a : ℝ) : max 0 a - max 0 (-a) = a := by
    rcases le_total 0 a with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hv : max (max (x 0) (x 1)) (x 2) = x i := by
    apply le_antisymm (max_le (max_le (hm 0) (hm 1)) (hm 2))
    fin_cases i <;> simp
  norm_num [F, Fin.sum_univ_succ]
  rw [← hv]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  grind
