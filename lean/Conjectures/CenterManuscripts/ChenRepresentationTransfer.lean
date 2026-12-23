import Mathlib

theorem Conjectures.CenterManuscripts.ChenRepresentationTransfer : (by
  classical
  exact ∀ (N p r q : ℕ), Nat.Prime p → (r=1 ∨ Nat.Prime r) → Nat.Prime q → N=p+r*q → (r:ℝ) ≤ (q:ℝ)^((93241:ℝ)/125000) → ((∃ t : ℕ, Nat.Prime t ∧ N=p+t) ∨ ∃ u v : ℕ, Nat.Prime u ∧ Nat.Prime v ∧ u≠v ∧ N=p+u*v)) := by
  classical
  intro N p r q hp hr hq hN h
  rcases hr with rfl | hr
  · exact Or.inl ⟨q,hq,by simpa using hN⟩
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hs : (q : ℝ)^((93241:ℝ)/125000) < (q : ℝ)^((1:ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt hq' (by norm_num)
  rw [Real.rpow_one] at hs
  have hlt : r < q := by exact_mod_cast lt_of_le_of_lt h hs
  exact Or.inr ⟨r,q,hr,hq,hlt.ne,hN⟩
