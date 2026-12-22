import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.LinearCombination

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

def eisensteinModNineRep {ω : K} (hω : IsPrimitiveRoot ω 3) (p : Fin 9 × Fin 9) : 𝓞 K :=
  (p.1.val : 𝓞 K) + (p.2.val : 𝓞 K) * hω.toInteger

theorem eisensteinModNineRep_bijective {ω : K} (hω : IsPrimitiveRoot ω 3) :
    Function.Bijective (fun p => Ideal.Quotient.mk
      (Ideal.span ({(9 : 𝓞 K)} : Set (𝓞 K))) (eisensteinModNineRep hω p)) := by
  let P := hω.integralPowerBasis
  have hdim : P.dim = 2 := by
    rw [hω.integralPowerBasis_dim]
    decide
  let B := P.basis.reindex (finCongr hdim)
  have hB₀ : B 0 = 1 := by
    simp [B, Module.Basis.reindex_apply, P.basis_eq_pow]
  have hB₁ : B 1 = hω.toInteger := by
    simp [B, Module.Basis.reindex_apply, P.basis_eq_pow, P]
  let coord (a b : ℤ) : 𝓞 K := a • (1 : 𝓞 K) + b • hω.toInteger
  have hcoord (p : Fin 9 × Fin 9) :
      eisensteinModNineRep hω p = coord p.1.val p.2.val := by
    simp [eisensteinModNineRep, coord, zsmul_eq_mul]
  have repr₀ (a b : ℤ) : B.repr (coord a b) 0 = a := by
    simp only [coord, ← hB₀, ← hB₁, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Module.Basis.repr_self_apply]
    simp
  have repr₁ (a b : ℤ) : B.repr (coord a b) 1 = b := by
    simp only [coord, ← hB₀, ← hB₁, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Module.Basis.repr_self_apply]
    simp
  let I := Ideal.span ({(9 : 𝓞 K)} : Set (𝓞 K))
  constructor
  · intro p q heq
    have hmem : eisensteinModNineRep hω p - eisensteinModNineRep hω q ∈ I :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp heq
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hmem
    have ht' : coord p.1.val p.2.val - coord q.1.val q.2.val = (9 : ℤ) • t := by
      simpa only [hcoord, zsmul_eq_mul, Int.cast_ofNat] using ht
    have h₀ := congrArg (fun x => B.repr x 0) ht'
    have h₁ := congrArg (fun x => B.repr x 1) ht'
    simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, repr₀, repr₁,
      smul_eq_mul] at h₀ h₁
    apply Prod.ext
    · apply Fin.ext
      have hp := p.1.isLt
      have hq := q.1.isLt
      omega
    · apply Fin.ext
      have hp := p.2.isLt
      have hq := q.2.isLt
      omega
  · intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    let a := B.repr x 0
    let b := B.repr x 1
    have hx : coord a b = x := by
      simpa only [coord, a, b, Fin.sum_univ_two, hB₀, hB₁] using B.sum_repr x
    have ha₀ : 0 ≤ a % 9 := Int.emod_nonneg _ (by decide)
    have hb₀ : 0 ≤ b % 9 := Int.emod_nonneg _ (by decide)
    let p : Fin 9 × Fin 9 := (⟨(a % 9).toNat, by omega⟩, ⟨(b % 9).toNat, by omega⟩)
    have ha : a - (p.1.val : ℤ) = 9 * (a / 9) := by dsimp [p]; omega
    have hb : b - (p.2.val : ℤ) = 9 * (b / 9) := by dsimp [p]; omega
    refine ⟨p, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ?_⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-coord (a / 9) (b / 9), ?_⟩
    have ha' : (a : 𝓞 K) - (p.1.val : 𝓞 K) = 9 * ((a / 9 : ℤ) : 𝓞 K) := by exact_mod_cast ha
    have hb' : (b : 𝓞 K) - (p.2.val : 𝓞 K) = 9 * ((b / 9 : ℤ) : 𝓞 K) := by exact_mod_cast hb
    simp only [eisensteinModNineRep, ← hx, coord, zsmul_eq_mul, mul_one]
    linear_combination -ha' - hω.toInteger * hb'

theorem card_eisenstein_quotient_nine {ω : K} (hω : IsPrimitiveRoot ω 3) :
    Nat.card (𝓞 K ⧸ Ideal.span ({(9 : 𝓞 K)} : Set (𝓞 K))) = 81 := by
  let e := Equiv.ofBijective _ (eisensteinModNineRep_bijective hω)
  rw [← Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

end OEIS.A060748
