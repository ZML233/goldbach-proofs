import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedPlaceApiA : (by classical exact ∀ {R : Type*} [Field R] (q : ℕ), 1 < q → (∀ x : R, x ^ q = x) → Finite R ∧ Nat.card R ≤ q) := by
  intro R _ q hq h
  classical
  have hf : (Polynomial.X ^ q - Polynomial.X : Polynomial R) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hq
  have hmem : ∀ x : R, x ∈ (Polynomial.X ^ q - Polynomial.X : Polynomial R).roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    simp [h x]
  let : Fintype R := ⟨_, hmem⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card R = (Polynomial.X ^ q - Polynomial.X : Polynomial R).roots.toFinset.card := rfl
    _ ≤ Multiset.card (Polynomial.X ^ q - Polynomial.X : Polynomial R).roots :=
      Multiset.toFinset_card_le _
    _ ≤ (Polynomial.X ^ q - Polynomial.X : Polynomial R).natDegree := Polynomial.card_roots' _
    _ = q := Polynomial.natDegree_X_pow_sub_X hq
