import Conjectures.BenGreen.U4Dilation.Assemble

/-!
# The dilation estimate for the fourth Gowers norm

The cutoff separates two uses of the characteristic. Below it, the
logarithmic quadratic estimate and the transfer theorem suffice. Above it,
the bounded integral lift in Lift and Potential gives a dense affine slice
using only a logarithmic number of doubling steps. We apply this to graphs
of large Wigner coefficients in both orientations. Incidence and Cost
average the rank of the resulting matrix relations before the stability
step. FiveBridge and Direction then produce the common affine frequency
needed for cubic integration.
-/

theorem Conjectures.BenGreen.U4Dilation : (by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (3+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3+1) → V, D h x).re →
    let l := Real.log (2 / δ)
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
    Real.exp (-(K * l * Real.log p) - Real.exp (K * l)) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  exact GreenDilation.inverse
