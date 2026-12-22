import Mathlib

theorem Conjectures.Bsd.ClosureConvexAntitone : (by classical exact ∀ (f : ℕ → ℝ) (B : ℝ), (∀ n : ℕ, f n ≤ B) → (∀ n : ℕ, f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) → Antitone f) := by
  classical
  intro f B hB hconv
  have hmono : Monotone (fun n : ℕ => f (n + 1) - f n) :=
    monotone_nat_of_le_succ hconv
  have hnonpos : ∀ n : ℕ, f (n + 1) - f n ≤ 0 := by
    intro n
    by_contra hn
    let d : ℝ := f (n + 1) - f n
    have hdpos : 0 < d := by
      dsimp [d]
      linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (max ((B - f n) / d) 0)
    have hfrac : (B - f n) / d < (k : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hk
    have hk_mul : B - f n < (k : ℝ) * d := (div_lt_iff₀ hdpos).mp hfrac
    have hstep : ∀ j : ℕ, d ≤ f (n + j + 1) - f (n + j) := by
      intro j
      have := hmono (Nat.le_add_right n j)
      simpa [d, Nat.add_assoc] using this
    have hineq : ∀ j : ℕ, f n + (j : ℝ) * d ≤ f (n + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := hstep j
        have hj' : f (n + j + 1) ≤ f (n + (j + 1)) := by
          rw [Nat.add_assoc]
        calc
          f n + (((j + 1 : ℕ) : ℝ) * d) = f n + (j : ℝ) * d + d := by
            push_cast
            ring
          _ ≤ f (n + j) + d := by linarith
          _ ≤ f (n + (j + 1)) := by linarith [hj, hj']
    have := hineq k
    have hle := hB (n + k)
    linarith
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hstep : f (n + 1) ≤ f n := by
      have := hnonpos n
      linarith
    exact hstep.trans ih
