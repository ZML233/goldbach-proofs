import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaResidueFourierInflation.ResidueCharacters

/-
Adapted from OpenAI math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Licensed under the Apache License, Version 2.0. See LICENSE.
This file contains changes for the cubic theta prime-power submission.
Upstream source files:
  lean/OAI/NumberTheory/CubicGram/GaussCharacters.lean
  lean/OAI/NumberTheory/CubicGram/Conjugation.lean
  lean/OAI/NumberTheory/CubicGram/Jacobi.lean
-/

/-! The prime cubic character and its third power. -/

namespace OaiCubicThetaPrimePowerCases.CubicFirstMoment

noncomputable section

open scoped BigOperators Classical
open Module

lemma cube_pow_mod {M : Type*} [Monoid M] {x : M} (hx : x^3 = 1) (n : ℕ) :
    x ^ (n % 3) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 3]
  rw [pow_add, pow_mul, hx, one_pow, mul_one]

lemma cubicSymbol_euler_value {p v : Eisenstein} (hp : primaryPrime p)
    (hv : IsUnit (Ideal.Quotient.mk (modulus p) v)) (j : Fin 3)
    (hj : Ideal.Quotient.mk (modulus p) (v ^ ((normNat p - 1) / 3)) =
      Ideal.Quotient.mk (modulus p) (omegaE ^ (j : ℕ))) :
    cubicSymbolAtPrime p v = omega ^ (j : ℕ) := by
  have he := (cubicSymbol_euler_exists_unique hp hv).exists
  rw [cubicSymbolAtPrime, ite_eq_left hv, dite_eq_left he]
  have hh := (cubicSymbol_euler_exists_unique hp hv).unique (Classical.choose_spec he) hj
  exact congrArg (fun k : Fin 3 => omega ^ (k : ℕ)) hh

lemma cubicSymbolAtPrime_one {p : Eisenstein} (hp : primaryPrime p) :
    cubicSymbolAtPrime p 1 = 1 := by
  have he : Ideal.Quotient.mk (modulus p) ((1 : Eisenstein) ^ ((normNat p - 1) / 3)) =
      Ideal.Quotient.mk (modulus p) (omegaE ^ (0 : ℕ)) := by simp
  simpa using cubicSymbol_euler_value hp (by simp) 0 he

lemma cubicSymbolAtPrime_mul {p : Eisenstein} (hp : primaryPrime p) (v w : Eisenstein) :
    cubicSymbolAtPrime p (v*w) = cubicSymbolAtPrime p v * cubicSymbolAtPrime p w := by
  by_cases hv : IsUnit (Ideal.Quotient.mk (modulus p) v)
  · by_cases hw : IsUnit (Ideal.Quotient.mk (modulus p) w)
    · obtain ⟨j,hj,_⟩ := cubicSymbol_euler_exists_unique hp hv
      obtain ⟨k,hk,_⟩ := cubicSymbol_euler_exists_unique hp hw
      have hjv := cubicSymbol_euler_value hp hv j hj
      have hkw := cubicSymbol_euler_value hp hw k hk
      let ℓ : Fin 3 := ⟨((j : ℕ) + (k : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩
      have hω : (Ideal.Quotient.mk (modulus p) omegaE) ^ 3 = 1 := by
        rw [← map_pow, omegaE_cube, map_one]
      have he : Ideal.Quotient.mk (modulus p) ((v*w) ^ ((normNat p - 1) / 3)) =
          Ideal.Quotient.mk (modulus p) (omegaE ^ (ℓ : ℕ)) := by
        simp only [map_pow] at hj hk ⊢
        rw [map_mul, mul_pow, hj, hk, ← pow_add]
        exact (cube_pow_mod hω _).symm
      have hvw : IsUnit (Ideal.Quotient.mk (modulus p) (v*w)) := by
        rw [map_mul]
        exact hv.mul hw
      rw [cubicSymbol_euler_value hp hvw ℓ he, hjv, hkw, ← pow_add]
      exact cube_pow_mod omega_cube _
    · have hvw : ¬ IsUnit (Ideal.Quotient.mk (modulus p) (v*w)) := by
        rw [map_mul, (Commute.all _ _).isUnit_mul_iff]
        tauto
      simp only [cubicSymbolAtPrime, hvw, hw, ite_false, mul_zero]
  · have hvw : ¬ IsUnit (Ideal.Quotient.mk (modulus p) (v*w)) := by
      rw [map_mul, (Commute.all _ _).isUnit_mul_iff]
      tauto
    simp only [cubicSymbolAtPrime, hvw, hv, ite_false, zero_mul]

def cubicResidueChar (p : Eisenstein) (hp : primaryPrime p) : MulChar (Residues p) ℂ where
  toFun x := cubicSymbolAtPrime p (residueRepresentative p x)
  map_one' := by
    rw [cubicSymbolAtPrime_congr (show
      Ideal.Quotient.mk (modulus p) (residueRepresentative p 1) =
        Ideal.Quotient.mk (modulus p) 1 by rw [residueRepresentative_spec, map_one])]
    exact cubicSymbolAtPrime_one hp
  map_mul' x y := by
    rw [cubicSymbolAtPrime_congr (show
      Ideal.Quotient.mk (modulus p) (residueRepresentative p (x*y)) =
        Ideal.Quotient.mk (modulus p) (residueRepresentative p x * residueRepresentative p y) by
          rw [map_mul, residueRepresentative_spec, residueRepresentative_spec,
            residueRepresentative_spec])]
    exact cubicSymbolAtPrime_mul hp _ _
  map_nonunit' x hx := by
    simp only [cubicSymbolAtPrime, residueRepresentative_spec, hx, ite_false]

@[simp] lemma cubicResidueChar_mk (p : Eisenstein) (hp : primaryPrime p) (v : Eisenstein) :
    cubicResidueChar p hp (Ideal.Quotient.mk (modulus p) v) = cubicSymbolAtPrime p v :=
  cubicSymbolAtPrime_congr (residueRepresentative_spec _ _)

lemma cubicSymbolAtPrime_unit_cube {p v : Eisenstein} (hp : primaryPrime p)
    (hv : IsUnit (Ideal.Quotient.mk (modulus p) v)) :
    cubicSymbolAtPrime p v ^ 3 = 1 := by
  obtain ⟨j,hj,_⟩ := cubicSymbol_euler_exists_unique hp hv
  rw [cubicSymbol_euler_value hp hv j hj, ← pow_mul, Nat.mul_comm, pow_mul,
    omega_cube, one_pow]

lemma cubicResidueChar_cube {p : Eisenstein} (hp : primaryPrime p) :
    cubicResidueChar p hp ^ 3 = 1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply' _ (by norm_num), MulChar.one_apply u.isUnit]
  apply cubicSymbolAtPrime_unit_cube hp
  rw [residueRepresentative_spec]
  exact u.isUnit

end

end OaiCubicThetaPrimePowerCases.CubicFirstMoment
