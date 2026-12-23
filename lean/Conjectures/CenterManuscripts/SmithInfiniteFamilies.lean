import Mathlib
import Conjectures.CenterManuscripts.SmithInfiniteFamilies.Port2
theorem Conjectures.CenterManuscripts.SmithInfiniteFamilies : (by
  classical
  exact let S := fun n : ℕ => (Nat.digits 10 n).sum; let H := fun n : ℕ => 1<n ∧ ¬n.Prime ∧ (n.primeFactorsList.map S).sum=S n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n; Set.Infinite {n : ℕ | H n ∧ IsSquare n} ∧ Set.Infinite {n : ℕ | H n ∧ ¬ IsSquare n} ∧ ∀ D : ℕ, D = 1 ∨ D = 27 → Set.Infinite {n : ℕ | H n ∧ ∃ x : ℕ, 0 < x ∧ n = D*x^2}) := by
  classical
  change Set.Infinite {n : ℕ | (1 < n ∧ ¬ n.Prime ∧ (n.primeFactorsList.map Smith.S).sum = Smith.S n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) ∧ IsSquare n} ∧
    Set.Infinite {n : ℕ | (1 < n ∧ ¬ n.Prime ∧ (n.primeFactorsList.map Smith.S).sum = Smith.S n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) ∧ ¬ IsSquare n} ∧
    ∀ D : ℕ, D = 1 ∨ D = 27 → Set.Infinite {n : ℕ | (1 < n ∧ ¬ n.Prime ∧ (n.primeFactorsList.map Smith.S).sum = Smith.S n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) ∧ ∃ x : ℕ, 0 < x ∧ n = D*x^2}
  have hm := Smith.mcdaniel
  refine ⟨?_, ?_, ?_⟩
  · simpa [Smith.SmithNumber, Smith.Powerful, Smith.F, and_assoc] using hm.1
  · simpa [Smith.SmithNumber, Smith.Powerful, Smith.F, and_assoc] using hm.2
  · intro D hD
    refine (Smith.prescribed_forms D hD).mono ?_
    rintro n ⟨hs, hx⟩
    have hp : Smith.Powerful n := by
      rcases hD with rfl | rfl
      · rcases hx with ⟨x, hx0, rfl⟩
        simpa using Smith.square_powerful x
      · rcases hx with ⟨x, hx0, rfl⟩
        exact (Smith.other_powerful x hx0).1
    refine ⟨?_, hx⟩
    rcases hs with ⟨h1, h2, hF⟩
    exact ⟨h1, h2, by simpa [Smith.F] using hF, hp⟩
