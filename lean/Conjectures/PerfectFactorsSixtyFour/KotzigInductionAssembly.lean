import Mathlib

theorem Conjectures.PerfectFactorsSixtyFour.KotzigInductionAssembly : (by
  classical
  exact (
  let P := fun N : Nat => ∃ m : Fin (N-1) → Fin N → Fin N,
    (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧
    (∀ x y, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → j = i) ∧
    (∀ i j, i ≠ j → ∀ c : Fin N → Bool,
      (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
  ∀ B : Nat, 2 ≤ B → (∀ n : Nat, 2 ≤ n → n ≤ B → P (2*n)) → (∀ n : Nat, B < n → (∀ k : Nat, 2 ≤ k → k < n → P (2*k)) → P (2*n)) → ∀ n : Nat, 1 ≤ n → P (2*n))) := by
  classical
  dsimp only
  let P := fun N : Nat => ∃ m : Fin (N-1) → Fin N → Fin N,
    (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧
    (∀ x y, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → j = i) ∧
    (∀ i j, i ≠ j → ∀ c : Fin N → Bool,
      (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
  change ∀ B : Nat, 2 ≤ B → (∀ n : Nat, 2 ≤ n → n ≤ B → P (2*n)) → (∀ n : Nat, B < n → (∀ k : Nat, 2 ≤ k → k < n → P (2*k)) → P (2*n)) → ∀ n : Nat, 1 ≤ n → P (2*n)
  have hP2 : P 2 := by
    dsimp [P]
    decide
  intro B hB hbase hstep n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst n
      exact hP2
    · have hn2 : 2 ≤ n := by omega
      by_cases hle : n ≤ B
      · exact hbase n hn2 hle
      · have hlt : B < n := by omega
        exact hstep n hlt (fun k hk2 hklt => ih k hklt (by omega))
