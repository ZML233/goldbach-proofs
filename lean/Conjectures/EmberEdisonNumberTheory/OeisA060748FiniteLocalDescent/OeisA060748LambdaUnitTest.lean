import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748LambdaDivision

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

open scoped NumberField

namespace OEIS.A060748

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private theorem eisensteinCoordinates_bijective {ω : K} (hω : IsPrimitiveRoot ω 3) :
    Function.Bijective (fun p : ℤ × ℤ => (p.1 : 𝓞 K) + p.2 * hω.toInteger) := by
  let P := hω.integralPowerBasis
  have hdim : P.dim = 2 := by rw [hω.integralPowerBasis_dim]; decide
  let B := P.basis.reindex (finCongr hdim)
  have hB₀ : B 0 = 1 := by simp [B, Module.Basis.reindex_apply, P.basis_eq_pow]
  have hB₁ : B 1 = hω.toInteger := by simp [B, Module.Basis.reindex_apply, P.basis_eq_pow, P]
  let coord (a b : ℤ) : 𝓞 K := a • (1 : 𝓞 K) + b • hω.toInteger
  have repr₀ (a b : ℤ) : B.repr (coord a b) 0 = a := by
    simp only [coord, ← hB₀, ← hB₁, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Module.Basis.repr_self_apply]
    simp
  have repr₁ (a b : ℤ) : B.repr (coord a b) 1 = b := by
    simp only [coord, ← hB₀, ← hB₁, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Module.Basis.repr_self_apply]
    simp
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hcoord : coord a b = coord c d := by simpa [coord, zsmul_eq_mul] using h
    apply Prod.ext
    · simpa only [repr₀] using congrArg (fun x => B.repr x 0) hcoord
    · simpa only [repr₁] using congrArg (fun x => B.repr x 1) hcoord
  · intro x
    refine ⟨(B.repr x 0, B.repr x 1), ?_⟩
    simpa only [Fin.sum_univ_two, hB₀, hB₁, zsmul_eq_mul, mul_one] using B.sum_repr x

theorem divideLambda_eq_none_iff {ω : K} (hω : IsPrimitiveRoot ω 3) (p : ℤ × ℤ) :
    divideLambda p = none ↔ ¬ (1 - hω.toInteger) ∣ ((p.1 : 𝓞 K) + p.2 * hω.toInteger) := by
  constructor
  · intro hn
    rintro ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := (eisensteinCoordinates_bijective hω).2 x
    let t := (q.1 + q.2, 2 * q.2 - q.1)
    have hd : divideLambda t = some q := divideLambda_eq_some_iff.mpr ⟨rfl, rfl⟩
    have hpt : p = t := (eisensteinCoordinates_bijective hω).1 (hx.trans (divideLambda_sound hω hd).symm)
    rw [hpt, hd] at hn
    contradiction
  · intro hn
    cases hd : divideLambda p with
    | none => rfl
    | some q => exact False.elim (hn ⟨_, divideLambda_sound hω hd⟩)

end OEIS.A060748
