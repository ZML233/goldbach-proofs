import Conjectures.TriangleLogSaving.Fb03.Combine

/-!
A weighted prime count is compared with the verified finite Ramanujan
model from our FB13 proof. A four-cycle argument controls the Fourier
remainder, with a moment estimate for the whole density of products of
differences. For the model tail we average first in one prime variable,
then bound the resulting correlations by a product of local masses.
The small denominators disappear upon centering in residue classes.

We use the verified PF17 progression estimate and the FB13 finite
model, including the underlying Siegel-Walfisz and Vaughan estimates.
-/

theorem Conjectures.TriangleLogSaving.Fb03 : (open scoped Classical in
let P := fun n : ℕ => (Finset.range n).filter fun p =>
 Nat.Prime p ∧ n < 9*p^2 ∧ 25*p^2 ≤ 4*n
let M := fun n : ℕ => (Finset.range n).filter fun m =>
 Nat.Prime m ∧ 16*n < 25*m^2 ∧ m^2 ≤ n
let W := fun n : ℕ => (Finset.Icc 1 (max 1 ⌊Real.log (Real.log n)⌋₊)).lcm id
let F := fun n : ℕ => fun x : ℕ × ℕ => if Nat.Prime (n-x.1*x.2) then (1:ℝ) else 0
let rect := fun n => P n ×ˢ M n
let H := fun n => ∑ x ∈ rect n, F n x
let f := fun n (x : ℕ × ℕ) =>
 let B := (rect n).filter fun y => y.1 % W n = x.1 % W n ∧ y.2 % W n = x.2 % W n
 (∑ y ∈ B, F n y) / B.card
let K := fun n =>
 let fam := (P n).powerset ×ˢ (M n).powerset
 if h : fam.Nonempty then fam.sup' h (fun z => |∑ x ∈ z.1 ×ˢ z.2, (F n x - f n x)|) else 0
∃ c : ℝ, 0 < c ∧
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let E := (Finset.Ico X (2*X)).filter Even
let total := ∑ n ∈ E, H n
c*(X:ℝ)^2 ≤ (Real.log X)^3 * total ∧ (∑ n ∈ E, K n) < ε*total) := by
  exact Rect.comparison
