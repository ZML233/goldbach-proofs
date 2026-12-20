import Mathlib

theorem Conjectures.Goldbach.Hpz40aBudget : (by
  classical
  exact
    ∀ (r : ℕ → ℕ) (B : Finset ℕ → ℕ),
      let E := fun (S : Finset ℕ) (a b : ℚ) =>
        ∑ t ∈ S, (1 - a*(r t : ℚ) - b*(r t : ℚ)^2)^2
      (∀ (S : Finset ℕ) (n : ℕ), B S ≤ n ↔ ∃ a b : ℚ, E S a b < (n : ℚ)+1) →
      ∀ U V : Finset ℕ, Disjoint U V →
        ((U ∪ V).filter (fun t => r t = 0)).card ≤ B (U ∪ V) ∧
        B U + B V ≤ B (U ∪ V)) := by
  classical
  intro r B E h U V hd
  obtain ⟨a,b,hab⟩ := (h (U ∪ V) _).mp (le_refl _)
  have low (S : Finset ℕ) : (B S : ℚ) ≤ E S a b := by
    by_cases he : B S = 0
    · rw [he, Nat.cast_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra! hlt
    have h₁ : ((B S - 1 : ℕ) : ℚ) + 1 = B S := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    have h₂ := (h S (B S - 1)).mpr ⟨a,b,by rwa [h₁]⟩
    omega
  constructor
  · have hz : (((U ∪ V).filter (fun t => r t = 0)).card : ℚ) ≤ E (U ∪ V) a b := by
      have he : (((U ∪ V).filter (fun t => r t = 0)).card : ℚ) =
          ∑ t ∈ U ∪ V, if r t = 0 then (1 : ℚ) else 0 := by simp
      rw [he]
      refine Finset.sum_le_sum fun t _ => ?_
      split
      · rename_i ht; simp [ht]
      · exact sq_nonneg _
    have hlt := hz.trans_lt hab
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add] at hlt
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  · have hu : E (U ∪ V) a b = E U a b + E V a b := Finset.sum_union hd
    rw [hu] at hab
    have hlt := (add_le_add (low U) (low V)).trans_lt hab
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, ← Nat.cast_add] at hlt
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
