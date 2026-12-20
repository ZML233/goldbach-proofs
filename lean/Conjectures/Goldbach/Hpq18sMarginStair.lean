import Mathlib

theorem Conjectures.Goldbach.Hpq18sMarginStair : (by
  classical
  exact
    ∀ (m n : ℕ) (a b : ℕ → ℕ) (X : Finset ℕ) (c : ℕ → ℕ),
      Antitone a → Antitone b →
      let D := fun i j : ℕ =>
        ((∑ h ∈ Finset.range i, a h) : ℤ) + ((∑ h ∈ Finset.range j, b h) : ℤ) -
        ((∑ x ∈ X, min (c x) (if Nat.Prime x then j else i+j)) : ℤ)
      ∃ f : ℕ → ℕ, Monotone f ∧
        (∀ i ≤ m, f i ≤ n ∧ ∀ j ≤ n, D i j ≤ D i (f i) ∧
          (D i j = D i (f i) → f i ≤ j)) ∧
        ((∀ i ≤ m, ∀ j ≤ n, D i j ≤ 0) ↔ (∀ i ≤ m, D i (f i) ≤ 0))) := by
  classical
  intro m n a b X c _ _ D
  let cap (i j : ℕ) := ∑ x ∈ X, min (c x) (if Nat.Prime x then j else i+j)
  have step (c₀ s t : ℕ) : min c₀ (s+t) = min c₀ s + min t (c₀-s) := by omega
  have hDiff (i k j l : ℕ) (hik : i ≤ k) (hjl : j ≤ l) :
      D i l + D k j ≤ D i j + D k l := by
    have hCap : cap i j + cap k l ≤ cap i l + cap k j := by
      simp only [cap, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      by_cases hp : Nat.Prime x
      · simp [hp, Nat.add_comm]
      · simp only [hp, ite_false]
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjl
        rw [← Nat.add_assoc i j t, ← Nat.add_assoc k j t, step (c x) (i+j) t, step (c x) (k+j) t]
        have hsmall : min t (c x-(k+j)) ≤ min t (c x-(i+j)) :=
          min_le_min_left t (by omega)
        omega
    have hInt : (cap i j : ℤ) + (cap k l : ℤ) ≤ (cap i l : ℤ) + (cap k j : ℤ) := by
      exact_mod_cast hCap
    simp only [cap, Nat.cast_sum, Nat.cast_min, Nat.cast_ite, Nat.cast_add] at hInt
    dsimp only [D]
    linarith only [hInt]
  let F (i : ℕ) := (Finset.range (n+1)).filter (fun j => ∀ k ≤ n, D i k ≤ D i j)
  have hNon (i : ℕ) : (F i).Nonempty := by
    have hRange : (Finset.range (n+1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ (D i) hRange
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,fun k hk => hmax k (Finset.mem_range.mpr (by omega))⟩⟩
  let f (i : ℕ) := (F i).min' (hNon i)
  have flags (i : ℕ) : f i ≤ n ∧ ∀ j ≤ n, D i j ≤ D i (f i) ∧ (D i j = D i (f i) → f i ≤ j) := by
    have hf : f i ∈ F i := Finset.min'_mem _ _
    obtain ⟨hr, hmax⟩ := Finset.mem_filter.mp hf
    have hlt := Finset.mem_range.mp hr
    refine ⟨by omega, fun j hj => ⟨hmax j hj, ?_⟩⟩
    intro eq
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun k hk => eq.symm ▸ hmax k hk⟩
  have hMono : Monotone f := by
    intro i k hik
    by_contra! hh
    have h₁ := (flags i).2 (f k) (flags k).1
    have h₂ := ((flags k).2 (f i) (flags i).1).1
    have hCross := hDiff i k (f k) (f i) hik hh.le
    have hEq : D i (f k) = D i (f i) := by omega
    exact (not_lt_of_ge (h₁.2 hEq)) hh
  refine ⟨f,hMono,fun i _ => flags i,?_⟩
  constructor
  · intro h i hi
    exact h i hi (f i) (flags i).1
  · intro h i hi j hj
    exact ((flags i).2 j hj).1.trans (h i hi)
