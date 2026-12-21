import Mathlib
import Conjectures.TriangleLogSaving.By22.Parseval

theorem Conjectures.TriangleLogSaving.By22 : (open scoped Classical in
RiemannHypothesis →
let b := Real.log 2
let g := fun v : ℝ => Real.sinh (max (b-|v|) 0)
let ig := (15/16:ℝ)-b
let coeff := fun k : ℕ =>
  ∫ v : ℝ in Set.Icc (-b) b, (g v:ℂ) * Complex.exp (((1/2:ℂ) - (k:ℂ)*Complex.I)*(v:ℂ))
let window := fun u : ℝ => (Finset.range (⌈2*Real.exp u⌉₊+1)).filter fun p =>
  Nat.Prime p ∧ Real.exp u < 2*p ∧ (p:ℝ) < 2*Real.exp u
let z := fun (T u : ℝ) (p k : ℕ) =>
  let v := Real.log ((p:ℝ)/Real.exp u)
  let d := Real.log p * g v / Real.sqrt ((p:ℝ)*T*Real.log T*ig)
  (d:ℂ) * (Complex.exp (-(k:ℂ)*Complex.I*(v:ℂ)) - coeff k / coeff 0)
let energy := fun T u : ℝ => ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
  Complex.normSq (∑ p ∈ window u, z T u p k)
let rho := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta (rho y)
∀ A : ℝ, 1 < A → ∃ B T₀ : ℝ, 0 < B ∧ 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
let L := Real.log T
let normT := T*L/(2*Real.pi)
∃ F : Finset ℝ, (∀ y : ℝ, y ∈ F ↔ 0 < y ∧ y ≤ T ∧ riemannZeta (rho y) = 0) ∧
  (∀ y ∈ F, 0 < mult y) ∧
  ∀ u : ℝ, L/2 ≤ u → u ≤ A*L →
    let omega := fun v : ℝ => Complex.normSq (∑ y ∈ F, (mult y:ℂ) *
      Complex.exp (Complex.I*(y:ℂ)*(v:ℂ))) / normT
    let H := (∫ v : ℝ in Set.Icc (-b) b, (g v)^2 * omega (u-v)) / ig
    |energy T u - H| ≤ B*L^3/T^(1/8:ℝ)) := by
  intro hRH
  exact Conjectures.TriangleLogSaving.By22.by22_main hRH
