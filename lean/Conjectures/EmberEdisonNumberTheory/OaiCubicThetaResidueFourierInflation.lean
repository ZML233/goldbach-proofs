import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaResidueFourierInflation.FiniteInflation

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/CubicMoment/Theta/CubicThetaFiniteInflation.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaResidueFourierInflation : (let ω := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
    let R := ↥(Algebra.adjoin ℤ ({ω} : Set ℂ))
    ∀ (d k h : R), d ≠ 0 → k ≠ 0 →
      let Q : R → Ideal R := fun a => Ideal.span {a}
      let ρ : (R ⧸ Q (d * k)) →+* (R ⧸ Q d) :=
        Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right d k))
      ∀ f : (R ⧸ Q d) → ℂ,
      ∃ (ψdk : AddChar (R ⧸ Q (d * k)) ℂ) (ψd : AddChar (R ⧸ Q d) ℂ),
        (∀ a : R, ψdk (Ideal.Quotient.mk (Q (d * k)) a) =
          (Real.fourierChar (2 * ((a : ℂ) * (1 / ((((d * k : R) : ℂ)) * (1 + 2 * ω)))).re) : ℂ)) ∧
        (∀ a : R, ψd (Ideal.Quotient.mk (Q d) a) =
          (Real.fourierChar (2 * ((a : ℂ) * (1 / ((d : ℂ) * (1 + 2 * ω)))).re) : ℂ)) ∧
        (∑' x : (R ⧸ Q (d * k)), f (ρ x) * ψdk (Ideal.Quotient.mk (Q (d * k)) (k * h) * x)) =
          (Complex.normSq (k : ℂ) : ℂ) * ∑' y : (R ⧸ Q d), f y * ψd (Ideal.Quotient.mk (Q d) h * y)) := by
  intro ω R d k h hd hk Q ρ f
  have hdk : d * k ≠ 0 := by
    intro hzero
    have himage : (d : ℂ) * (k : ℂ) = 0 := congrArg Subtype.val hzero
    rcases mul_eq_zero.mp himage with hleft | hright
    · exact hd (Subtype.ext hleft)
    · exact hk (Subtype.ext hright)
  refine ⟨OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueFourierChar (d * k) hdk,
    OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueFourierChar d hd, ?_, ?_, ?_⟩
  · intro a
    exact OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueFourierChar_mk (d * k) hdk a
  · intro a
    exact OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueFourierChar_mk d hd a
  · exact OaiCubicThetaPrimePowerCases.CubicFirstMoment.residueFourier_inflation hd hk f h
