import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.SignedBridge
import Conjectures.Goldbach.DswAllOdd.RelayAttach
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.FiberBridge
import Conjectures.Goldbach.DswAllOdd.RelayFive
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.TwinPrimes.OddtwinSievedAffineFibers in CGandGameEngineLearner/goldbach-proofs.
-- Reuse the compatible small-band interface verified with DswResidual.


-- The signed block sieve and factor removal follow section 5 of
-- fq-char3-two-point-chowla, all-finite-fields-twin-goldbach,
-- revision cd60063b8fe9579b0aba6f0d2b992882d8637dd3.
theorem Conjectures.Goldbach.DswAllOdd.RelayAffine : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) → (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let near := fun (τ : ℝ) (n N m d : ℕ) =>
      0 < N ∧ N ≤ n ∧ n ≤ 2*N ∧ 2 ≤ m ∧ m ≤ N ∧ d < m ∧
      ∃ u v : ℝ, (1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ v ≤ (3-2*u)/5 ∧
        (if Fintype.card F = 625 then 1 ≤ 5*v-3*u else 3/8 ≤ v)) ∧
        |(d:ℝ)/N-u| ≤ τ ∧ |1-(m:ℝ)/N-v| ≤ τ
    let budget := fun n : ℕ =>
      let box := (Finset.range (2*n+1)).biUnion (fun i => (Finset.univ : Finset (Fin i → F)).image (enc i))
      let A := box.sup (fun T => (box.filter (fun K => K ∣ T^K.natDegree)).card)
      let B := box.sup (fun Z => (box.filter (fun K => K ∣ Z)).card)
      ((1+A : ℕ) : ℝ) * ((1+B : ℕ) : ℝ)
    let μ := fun Y : Polynomial F => UniqueFactorizationMonoid.moebius Y
    let gap := fun (N m d : ℕ) (g a : Polynomial F) =>
      let wt := fun Y : Polynomial F =>
        ∑ x : Fin (N-d) → F, if enc _ x ∣ Y then (μ (enc _ x):ℝ) else 0
      let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter (fun r =>
        IsCoprime (∑ i : Fin m, Polynomial.C (r i) * Polynomial.X^(i:ℕ)) g)).card
      let main := ∑ x : Fin N → F, if g ∣ enc _ x - a then wt (enc _ x) else 0
      let avg := ∑ x : Fin N → F, if IsCoprime (enc _ x) g then wt (enc _ x) else 0
      |main - avg / phi| / q^(N-m)
    ∀ τ ε η : ℝ, 0 < τ → 0 < ε → 0 < η →
      ∃ K : ℝ, ∃ b : ℕ, 0 < K ∧
        ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
          let cnt := ((Finset.univ : Finset (Fin n → F)).filter
            (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C (s:F)*enc n x+h))).card
          ∃ I : ℕ, ∃ (N m d : Fin I → ℕ) (g a : Fin I → Polynomial F) (w : Fin I → ℝ),
            (∀ i, near τ n (N i) (m i) (d i) ∧ (g i).Monic ∧ Squarefree (g i) ∧
              (g i).natDegree=m i ∧ IsCoprime (a i) (g i) ∧ 0 ≤ w i) ∧
            (∑ i, w i) ≤ K*((n:ℝ)+1)^b*q^(η*(n:ℝ))*budget n ∧
            |(n:ℝ)^2 * (cnt:ℝ) / (q^n*sing h) - 1| ≤ ε +
              ∑ i, w i * gap (N i) (m i) (d i) (g i) (a i)) := by
  apply FruitG1Affine.fibers_of_signed
  apply FruitG1Affine.signed_of_sieve
  intro F _ _ ho _
  exact FruitG1Affine.Reduction.sieve_from_five ho (FruitG1Affine.Reduction.five_control F)
