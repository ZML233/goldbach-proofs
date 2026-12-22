import Mathlib
import Conjectures.TriangleLogSaving.Bg02.Upper
import Conjectures.TriangleLogSaving.Bg02.Lower

open Conjectures.TriangleLogSaving.Bg02.Upper
open Conjectures.TriangleLogSaving.Bg02.Lower

theorem Conjectures.TriangleLogSaving.Bg02 : (open scoped Classical in
∀ β : ℝ, 0 < β → (β < 1/3 ↔
∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let mass := fun e : (ℕ × ℕ) × (ℕ × ℕ) => Real.log e.2.1 * Real.log e.2.2
let row := fun (B : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (t : ℕ) =>
  B.filter fun e => e.2.1 = t
let col := fun (B : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (t : ℕ) =>
  B.filter fun e => e.2.2 = t
let tol := Real.exp (-((n:ℝ)^β))
let close := fun (U V : Finset ((ℕ × ℕ) × (ℕ × ℕ))) =>
  U.card = V.card ∧ |(∑ e ∈ U, mass e) - (∑ e ∈ V, mass e)| ≤ tol
∃ U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)), U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧
 δ*n ≤ (U.card:ℝ) ∧ ∀ t ∈ J, close (row U t) (row V t) ∧ close (col U t) (col V t))) := by
  intro β hβ0
  constructor
  · exact rhs_of_lt_third hβ0
  · intro h
    by_contra hlt
    exact not_rhs_of_ge_third (le_of_not_gt hlt) h
