import Conjectures.Goldbach.BuchstabD1aMultibandL2c

/-
SPDX-License-Identifier: Apache-2.0
The reduction to a plain prime count is adapted from L2c (d48a8dcf).
The constant in this statement is the one required in the next problem.
-/
namespace L4Study
open CubicStudy
def CountBound : Prop := by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2566571 / 1000000 - η) * Θ N ≤ ((∑ p ∈ pool N, hit N p : ℤ) : ℝ)

theorem reduce (h : CountBound) : (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    ∃ (R M : ℕ) (root : Fin R → Fin M) (γ : Fin R → ℕ) (φ : Fin M → ℕ)
        (ψ : Fin M → Fin M → ℕ) (χ : Fin M → Fin M → Fin M → ℕ) (D : ℕ)
        (B : ℕ → Fin (M + 1) → ℝ),
      let pairWays (c : Fin M → ℕ) (i j : Fin M) : ℕ :=
        if j ≤ i then (if i = j then (c i).choose 2 else c i * c j) else 0
      let tripleWays (c : Fin M → ℕ) (i j k : Fin M) : ℕ :=
        if k ≤ j ∧ j ≤ i then
          if i = j ∧ j = k then (c i).choose 3
          else if i = j then (c i).choose 2 * c k
          else if j = k then c i * (c j).choose 2
          else c i * c j * c k
        else 0
      let weight (c : Fin M → ℕ) : ℤ :=
        (∑ r : Fin R, if (∀ j : Fin M, j < root r → c j = 0) then (γ r : ℤ) else 0) -
        (∑ i : Fin M, (φ i : ℤ) * (c i : ℤ)) +
        (∑ i : Fin M, ∑ j : Fin M, (ψ i j : ℤ) * (pairWays c i j : ℤ)) -
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (χ i j k : ℤ) * (tripleWays c i j k : ℤ))
      let e (i j : Fin M) : ℕ := if i = j then 1 else 0
      0 < D ∧ (∑ r : Fin R, γ r) ≤ D ∧
      (∀ i : Fin M, weight (e i) ≤ (D : ℤ)) ∧
      (∀ i j : Fin M, j ≤ i → weight (fun k => e i k + e j k) ≤ (D : ℤ)) ∧
      (∀ N : ℕ, 4 ≤ N → (∀ i : Fin M, B N i.castSucc < B N i.succ) ∧
        B N (Fin.last M) = (N : ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        let P := (Finset.range N).filter fun p : ℕ => p.Prime ∧ Nat.Coprime (N - p) N ∧
          (∀ q : ℕ, q.Prime → q ∣ N - p → B N 0 ≤ (q : ℝ))
        let total : ℤ := ∑ p ∈ P,
          let factors := (N - p).primeFactorsList
          let c (i : Fin M) := factors.countP (fun q : ℕ =>
            decide (B N i.castSucc ≤ (q : ℝ) ∧ (q : ℝ) < B N i.succ))
          let w := weight c
          w - (if 3 ≤ factors.length then max 0 w else 0)
        (D : ℝ) * ((2566571 / 1000000 - η) * Θ N) ≤ (total : ℝ))) := by
  classical
  refine ⟨1, 1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ _ => 0,
    fun _ _ _ => 0, 1, fun N i => if i.val = 0 then 0 else (N : ℝ), ?_⟩
  refine ⟨by decide, by simp, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j _
    simp
  · intro N hN
    constructor
    · intro i
      simp
      positivity
    · simp
  · intro η hη
    obtain ⟨n, hn⟩ := h η hη
    refine ⟨n, fun N hn' he => ?_⟩
    simpa [pool, hit] using hn N hn' he
end L4Study
