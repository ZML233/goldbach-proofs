import Main
import Conjectures.Cuts.Refuted0610b8c2548f42f6c29386b.Analytic

theorem Conjectures.Cuts.Refuted0610b8c2548f42f6c29386b : ¬ (by
  classical
  exact
    let P (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)
    let S (i : ℕ) : ℕ := P i + P (i + 1)
    let a (n : ℕ) : ℕ :=
      if n = 0 then 0
      else sInf { k : ℕ | k > n ∧ S n ∣ S k }
    ∃ C : ℕ, ∀ n : ℕ, n > 0 → S (a n) / S n ≤ C) := by
  exact PrimePair.finish (PrimePair.produce (PrimePair.analytic LFunction_eq_zero_re))
