import Mathlib
import Conjectures.BenGreen.U4Indexed.Defs
import Conjectures.BenGreen.U4Indexed.Graphs
import Conjectures.BenGreen.U4Indexed.Labels
import Conjectures.BenGreen.U4Indexed.Dictionary
import Conjectures.BenGreen.U4Indexed.Recovery
import Conjectures.BenGreen.U4Indexed.Finish

theorem Conjectures.BenGreen.U4Indexed : (by
  classical
  exact
    ∀ H : ℝ, 0 < H →
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ i j : ℕ,
    let M := Matrix (Fin i) (Fin j) (ZMod p)
    let rk := fun a : M => (Matrix.rank a : ℝ)
    ∀ (C : V → M) (D : Finset M) (q R : ℝ), D.Nonempty → 0 ≤ q → 0 ≤ R →
    (D.card : ℝ) ≤ (p : ℝ)^q →
    (∃ Z : V → V → M, (∀ x y, Z x y ∈ D) ∧
     (∑ x, ∑ y, rk (C x + C y - C (x + y) - Z x y)) ≤ R * N^2) →
    let J := R + Real.log p * (1+q)
    ∃ (S : Finset (M × (V →ₗ[ZMod p] M))) (u : V → M × (V →ₗ[ZMod p] M)),
      (S.card : ℝ) ≤ (p : ℝ)^(H * J) ∧ (∀ x, u x ∈ S) ∧
      (∑ x, rk (C x - ((u x).1 + (u x).2 x))) ≤ H * J * N) →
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
  exact Conjectures.BenGreen.U4Indexed.assemble
    Conjectures.BenGreen.U4Indexed.graphs
    Conjectures.BenGreen.U4Indexed.code
    Conjectures.BenGreen.U4Indexed.sampleSeed
    Conjectures.BenGreen.U4Indexed.recover
    Conjectures.BenGreen.U4Indexed.finish
