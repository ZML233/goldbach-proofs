import Mathlib
import Conjectures.BenGreen.U4Cubic.MiddleDefs
import Conjectures.BenGreen.U4Cubic.MiddleFourth
import Conjectures.BenGreen.U4Cubic.MiddleExtract
import Conjectures.BenGreen.U4Cubic.MiddlePruning
import Conjectures.BenGreen.U4Cubic.MiddleFit
import Conjectures.BenGreen.U4Cubic.MiddleFive
import Conjectures.BenGreen.U4Cubic.MiddleFreeze

theorem Conjectures.BenGreen.U4Cubic : (by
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
    let x := Real.log (1 / δ)
    let L := Real.log p
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
    Real.exp (-(K * x * L * min (1+x) L)) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  classical
  exact Conjectures.BenGreen.U4Cubic.Middle.cubic_of_blueprint
    Conjectures.BenGreen.U4Cubic.MiddleFourth.fourth
    Conjectures.BenGreen.U4Cubic.MiddleExtract.extract
    Conjectures.BenGreen.U4Cubic.MiddlePruning.prune
    Conjectures.BenGreen.U4Cubic.MiddleFit.stabilize
    Conjectures.BenGreen.U4Cubic.MiddleFive.five
    Conjectures.BenGreen.U4Cubic.MiddleFreeze.freeze
