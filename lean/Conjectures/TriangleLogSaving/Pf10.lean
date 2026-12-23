import Mathlib
import Conjectures.TriangleLogSaving.Pf10.Reduction
import Conjectures.TriangleLogSaving.Pf10.MajorMinor

theorem Conjectures.TriangleLogSaving.Pf10 : (open scoped Classical in
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n : ℕ => (Finset.range n).filter fun q =>
 n < 2*q ∧ 4*q ≤ 3*n ∧ Nat.Prime q ∧ rough n (n-q)
let hit := fun n q : ℕ => ∃ l ∈ Finset.Icc 2 n,
 Nat.Prime l ∧ n < l^3 ∧ l^5 ≤ n^2 ∧ l ∣ n-q
let T := fun n => ((R n).filter (hit n)).card
let D := fun n => ((R n).filter fun q => ¬ Nat.Prime (n-q)).card
let κ := Real.log (4/3) / Real.log 2
∀ ε : ℝ, 0 < ε → ∀ b : ℕ, ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let E := (Finset.Ico X (2*X)).filter Even
let W := ∑ n ∈ E, (R n).card
b ≤ W ∧ (∑ n ∈ E, |(D n:ℝ) - (T n:ℝ)/κ|) < ε*W) := by
  exact Pf10.pf10_of_conv_var_bound Pf10.conv_var_bound
