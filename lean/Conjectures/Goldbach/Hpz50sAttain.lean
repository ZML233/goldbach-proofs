import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz50sAttain : (by
  classical
  exact
    ∀ (n : ℕ) (x F : ℕ → ℝ), F 0 = 0 →
      (∀ a b : ℕ, a < b → b ≤ n → (x b - x a)^2 ≤ F b - F a) →
      (∀ b : ℕ, 0 < b → b ≤ n → ∃ a < b, (x b - x a)^2 = F b - F a) →
      ∃ (m : ℕ) (p : ℕ → ℕ), p 0 = 0 ∧ p m = n ∧
        (∀ i < m, p i < p (i+1) ∧ (x (p (i+1)) - x (p i))^2 = F (p (i+1)) - F (p i)) ∧
        (∑ i ∈ Finset.range m, (x (p (i+1)) - x (p i))^2) = F n) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x F hF0 hineq heq
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst n
      refine ⟨0, fun _ => 0, rfl, rfl, ?_, ?_⟩
      · intro i hi
        omega
      · simp [hF0]
    · rcases heq n hnpos le_rfl with ⟨a, han, haeq⟩
      have hle_an : a ≤ n := le_of_lt han
      have hineq_a : ∀ u v : ℕ, u < v → v ≤ a →
          (x v - x u)^2 ≤ F v - F u := by
        intro u v huv hva
        exact hineq u v huv (le_trans hva hle_an)
      have heq_a : ∀ b : ℕ, 0 < b → b ≤ a →
          ∃ a' < b, (x b - x a')^2 = F b - F a' := by
        intro b hab hba
        exact heq b hab (le_trans hba hle_an)
      rcases ih a han x F hF0 hineq_a heq_a with
        ⟨m, p, hp0, hpa, hstep, hsum⟩
      let p' : ℕ → ℕ := fun i => if i ≤ m then p i else n
      refine ⟨m + 1, p', ?_, ?_, ?_, ?_⟩
      · simp [p', hp0]
      · simp [p']
      · intro i hi
        by_cases hlt : i < m
        · have hile : i ≤ m := by omega
          have hsuccle : i + 1 ≤ m := by omega
          have hpi : p' i = p i := by simp [p', hile]
          have hpi1 : p' (i + 1) = p (i + 1) := by simp [p', hsuccle]
          rw [hpi, hpi1]
          exact hstep i hlt
        · have hieq : i = m := by omega
          subst i
          have hpm' : p' m = a := by simp [p', hpa]
          have hpnext : p' (m + 1) = n := by simp [p']
          rw [hpm', hpnext]
          exact ⟨han, haeq⟩
      · have hsum_append :
            (∑ i ∈ Finset.range (m + 1),
              (x (p' (i+1)) - x (p' i))^2) =
              (∑ i ∈ Finset.range m,
                (x (p (i+1)) - x (p i))^2) + (x n - x a)^2 := by
          rw [Finset.sum_range_succ]
          congr 1
          · apply Finset.sum_congr rfl
            intro i hi
            have hilt : i < m := Finset.mem_range.mp hi
            have hile : i ≤ m := by omega
            have hsuccle : i + 1 ≤ m := by omega
            simp [p', hile, hsuccle]
          · have hpm' : p' m = a := by simp [p', hpa]
            have hpnext : p' (m + 1) = n := by simp [p']
            rw [hpm', hpnext]
        rw [hsum_append, hsum, haeq]
        ring
