import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisQuarticRamifiedNormCongruence : (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    Module.finrank ℚ K = 4 → ∀ (m : ℕ) (P : Ideal (NumberField.RingOfIntegers K)), P.IsPrime →
    P.under ℤ = Ideal.span (Set.singleton (m : ℤ)) →
    (∀ Q : Ideal (NumberField.RingOfIntegers K), Q.IsPrime → Q.under ℤ = P.under ℤ → Q = P) →
    ∀ (β : NumberField.RingOfIntegers K), β ∈ P → ∀ (a : ℤ) (η : NumberField.RingOfIntegers K),
      (Algebra.norm ℤ ((a : NumberField.RingOfIntegers K) - η * β) : ZMod m) = (a : ZMod m) ^ 4) := by
  classical
  intro K _ _ _ hdeg m P hprime hspan hunique β hβ a η
  letI : P.IsPrime := hprime
  let A := NumberField.RingOfIntegers K
  let γ : A := (a : A) - η * β
  let red := Ideal.Quotient.mk P
  have hβ' (σ : K ≃ₐ[ℚ] K) : σ • β ∈ P := by
    let f : A →+* A := MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) A σ
    have hQ : (P.comap f).under ℤ = P.under ℤ := by
      ext z
      change f (z : A) ∈ P ↔ (z : A) ∈ P
      rw [map_intCast]
    have hsame := hunique (P.comap f) (Ideal.IsPrime.comap f) hQ
    change β ∈ P.comap f
    rw [hsame]
    exact hβ
  have hprod : (Algebra.norm ℤ γ : A) =
      ∏ σ : K ≃ₐ[ℚ] K, σ • γ := by
    apply NumberField.RingOfIntegers.coe_injective
    change ((Algebra.norm ℤ γ : ℤ) : K) = algebraMap A K _
    rw [← Rat.cast_intCast, Algebra.coe_norm_int]
    change algebraMap ℚ K (Algebra.norm ℚ (γ : K)) = algebraMap A K _
    rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    rfl
  have hterm (σ : K ≃ₐ[ℚ] K) : red (σ • γ) = red (a : A) := by
    let f : A →+* A := MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) A σ
    have hzero : red (f β) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hβ' σ)
    change red (f ((a : A) - η * β)) = red (a : A)
    rw [map_sub, map_mul, map_intCast, map_sub, map_mul, hzero, mul_zero, sub_zero]
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 4 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  have hred : red ((Algebra.norm ℤ γ : ℤ) : A) = red ((a ^ 4 : ℤ) : A) := by
    rw [hprod, map_prod]
    simp only [hterm, Finset.prod_const, Finset.card_univ, hcard, Int.cast_pow, map_pow]
  have hd : (a ^ 4 - Algebra.norm ℤ γ) ∈ P.under ℤ := by
    change (((a ^ 4 - Algebra.norm ℤ γ : ℤ) : A)) ∈ P
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [Int.cast_sub, map_sub, hred, sub_self]
  have hdiv : (m : ℤ) ∣ a ^ 4 - Algebra.norm ℤ γ := by
    apply Ideal.mem_span_singleton.mp
    exact hspan ▸ hd
  simpa only [Int.cast_pow] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub (Algebra.norm ℤ γ) (a ^ 4) m).2 hdiv
