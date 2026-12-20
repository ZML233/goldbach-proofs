import Mathlib
import Conjectures.BenGreen.U4Sumset.Defs
import Conjectures.BenGreen.U4Sumset.Popular
import Conjectures.BenGreen.U4Sumset.Model
import Conjectures.BenGreen.U4Sumset.Build
import Conjectures.BenGreen.U4Sumset.Probe
import Conjectures.BenGreen.U4Sumset.Recovery

theorem Conjectures.BenGreen.U4Sumset : (by
  classical
  exact
    ∀ (m : ℕ) (H : ℝ), 1 ≤ m → 0 < H →
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    let dif := fun D : Finset V => (D ×ˢ D).image (fun z => z.1 - z.2)
    ∀ (D : Finset V) (a d : ℝ), D.Nonempty → 0 ≤ a → 0 ≤ d →
    N * (p : ℝ)^(-a) ≤ D.card → ((dif D).card : ℝ) ≤ (p : ℝ)^d * D.card →
    ∃ U : Submodule (ZMod p) V,
     ((n - Module.finrank (ZMod p) U : ℕ) : ℝ) ≤ H * (1+a+Real.log p * (1+d)) ∧
     (∀ v ∈ U, ∃ x y : Fin m → V, (∀ i, x i ∈ D ∧ y i ∈ D) ∧ v = ∑ i, (x i - y i))) →
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (3+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
    c * δ^(K * Real.log p) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  classical
  exact Conjectures.BenGreen.U4Sumset.assemble
    Conjectures.BenGreen.U4Sumset.popular
    Conjectures.BenGreen.U4Sumset.model
    Conjectures.BenGreen.U4Sumset.build
    Conjectures.BenGreen.U4Sumset.probe
    Conjectures.BenGreen.U4Sumset.recoverFit
