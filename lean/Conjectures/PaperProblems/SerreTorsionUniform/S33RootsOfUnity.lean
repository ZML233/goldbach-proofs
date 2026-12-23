import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/NumberField/Galois/RootsOfUnity.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Polynomial NumberField

theorem IsPrimitiveRoot.isConjRoot_of_irreducible {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} [NeZero (n : K)] {ζ η : L} (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n)
    (irreducible : Irreducible (cyclotomic n K)) : IsConjRoot K ζ η :=
  (hζ.minpoly_eq_cyclotomic_of_irreducible irreducible).symm.trans
    (hη.minpoly_eq_cyclotomic_of_irreducible irreducible)

theorem IsPrimitiveRoot.coe_autToPow_eq {K L : Type*} [Field K] [Field L] [Algebra K L] {m k : ℕ}
    [NeZero m] {ζ : L} (hζ : IsPrimitiveRoot ζ m) {τ : Gal(L/K)} (apply_eq : τ ζ = ζ ^ k) :
    (hζ.autToPow K τ : ZMod m) = k := by
  refine ZMod.val_injective m (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  simp [apply_eq, ← pow_eq_pow_mod k hζ.pow_eq_one]

theorem ProfiniteInt.exists_reduce_cyclotomic_eq {K : Type} [Field K] [Algebra K ℂ] {n y : ℕ}
    [NeZero n] (irreducible : Irreducible (Polynomial.cyclotomic n K)) (coprime : y.Coprime n) :
    ∃ σ : Gal(ℂ/K), reduce n (cyclotomic σ) = y := by

  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ n
  have conj : IsConjRoot K ζ (ζ ^ y) :=
    hζ.isConjRoot_of_irreducible (hζ.pow_of_coprime y coprime) irreducible
  obtain ⟨σ, moves : σ ζ = ζ ^ y⟩ := conj.exists_algEquiv_apply_eq
  exact ⟨σ, by simpa [moves] using map_zpow_eq_zpow_iff (σ := σ) hζ 1 y⟩

open ZMod ProfiniteInt in

theorem Modular.map_stdAddChar {n : ℕ} [NeZero n] (σ : ℂ ≃+* ℂ) (t : ZMod n) :
    σ (stdAddChar t) = stdAddChar (reduce n (cyclotomic σ) * t) := by
  simp [map_eq_pow_cyclotomic σ (stdAddChar_pow_eq_one t), ← AddChar.map_nsmul_eq_pow]

open IntermediateField in

theorem NumberField.irreducible_cyclotomic_of_coprime_discr {K : Type} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (prime_to : n.Coprime (discr K).natAbs) : Irreducible (cyclotomic n K) := by

  let L := CyclotomicField n K
  obtain ⟨ζ, hζ⟩ : ∃ ζ : L, IsPrimitiveRoot ζ n := ⟨_, IsCyclotomicExtension.zeta_spec n K L⟩
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.isGalois {n} ℚ ℚ⟮ζ⟯
  let ι := IsScalarTower.toAlgHom ℚ K L
  have coprime : IsCoprime (discr ℚ⟮ζ⟯) (discr ι.fieldRange) := by
    rw [Int.isCoprime_iff_nat_coprime, IsCyclotomicExtension.Rat.natAbs_discr n,
      ← discr_eq_discr_of_algEquiv K ι.equivFieldRange]
    exact (prime_to.pow_left _).coprime_div_left n.prod_primeFactors_pow_totient_ediv_dvd
  have disjoint : ℚ⟮ζ⟯.LinearDisjoint K :=
    linearDisjoint_iff'.1 (linearDisjoint_of_isGalois_isCoprime_discr L _ _ coprime)
  have independent : LinearIndependent K fun i : Fin n.totient => ζ ^ i.1 := by
    rw [← natDegree_cyclotomic n ℚ, cyclotomic_eq_minpoly_rat hζ (NeZero.pos n), ← minpoly_gen]
    exact disjoint.linearIndependent_left (linearIndependent_pow (AdjoinSimple.gen ℚ ζ))
  rw [← minpoly.eq_of_linearIndependent K ζ (cyclotomic.monic n K)
    (by simpa [aeval_def, ← eval_map] using hζ.isRoot_cyclotomic (NeZero.pos n)) _
    (degree_cyclotomic n K) independent]
  exact minpoly.irreducible (.of_finite K ζ)
