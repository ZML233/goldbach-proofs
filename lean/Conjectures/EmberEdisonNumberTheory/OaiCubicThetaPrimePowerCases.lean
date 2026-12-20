import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaResidueFourierInflation.FiniteInflation
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimePowerCases.PrimeFourier

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/CubicMoment/Theta/CubicThetaPrimeLocalCases.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimePowerCases : (∀ (p : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Eisenstein) (hp : OaiCubicThetaPrimePowerCases.CubicFirstMoment.primaryPrime p) (h : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Eisenstein),
    let w := fun (n : ℕ) (x : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Residues p) => (OaiCubicThetaPrimePowerCases.CubicFirstMoment.cubicResidueChar p hp x) ^ n
    let θ := fun (q : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Eisenstein) (x : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Residues q) =>
      (Real.fourierChar (OaiCubicThetaPrimePowerCases.CubicFirstMoment.tracePair ((OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueRepresentative q x : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Eisenstein) : ℂ)
        (1 / ((q : ℂ) * OaiCubicThetaPrimePowerCases.CubicFirstMoment.traceLambda))) : ℂ)
    let r3 := OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueReduction (dvd_pow_self p (Nat.succ_ne_zero 2))
    let r4 := OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueReduction (dvd_pow_self p (Nat.succ_ne_zero 3))
    (∑' x : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Residues (p ^ 3), w 3 (r3 x) *
      θ (p ^ 3) (Ideal.Quotient.mk (OaiCubicThetaPrimePowerCases.CubicFirstMoment.modulus (p ^ 3)) (p ^ 2 * h) * x)) =
      (OaiCubicThetaPrimePowerCases.CubicFirstMoment.norm (p ^ 2) : ℂ) *
        @ite ℂ (p ∣ h) (Classical.propDecidable _) ((OaiCubicThetaPrimePowerCases.CubicFirstMoment.norm p : ℂ) - 1) (-1) ∧
    (∑' x : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Residues (p ^ 4), w 4 (r4 x) *
      θ (p ^ 4) (Ideal.Quotient.mk (OaiCubicThetaPrimePowerCases.CubicFirstMoment.modulus (p ^ 4)) (p ^ 3 * h) * x)) =
      (OaiCubicThetaPrimePowerCases.CubicFirstMoment.norm (p ^ 3) : ℂ) * ∑' y : OaiCubicThetaPrimePowerCases.CubicFirstMoment.Residues p,
        w 1 y * θ p (Ideal.Quotient.mk (OaiCubicThetaPrimePowerCases.CubicFirstMoment.modulus p) h * y)) := by
  classical
  intro p hp h w θ r3 r4
  have hpC : (p : ℂ) ≠ 0 := fun hzero => hp.2.ne_zero (Subtype.ext hzero)
  have hpow (n : ℕ) : p ^ n ≠ 0 := by
    intro hzero
    exact pow_ne_zero n hpC (congrArg Subtype.val hzero)
  have h3 := OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueFourier_inflation_of_eq (hpow 3) hp.2.ne_zero (hpow 2)
    (pow_succ' p 2) (dvd_pow_self p (Nat.succ_ne_zero 2)) (w 3) h
  have h4 := OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueFourier_inflation_of_eq (hpow 4) hp.2.ne_zero (hpow 3)
    (pow_succ' p 3) (dvd_pow_self p (Nat.succ_ne_zero 3)) (w 4) h
  constructor
  · exact h3.trans (congrArg (fun z : ℂ => (OaiCubicThetaPrimePowerCases.CubicFirstMoment.norm (p ^ 2) : ℂ) * z)
      (OaiCubicThetaPrimePowerCases.CubicFirstMoment.cubicThetaPrimeFourier_three hp h))
  · exact h4.trans (congrArg (fun z : ℂ => (OaiCubicThetaPrimePowerCases.CubicFirstMoment.norm (p ^ 3) : ℂ) * z)
      (OaiCubicThetaPrimePowerCases.CubicFirstMoment.cubicThetaPrimeFourier_period hp (Nat.succ_ne_zero 0) h))
