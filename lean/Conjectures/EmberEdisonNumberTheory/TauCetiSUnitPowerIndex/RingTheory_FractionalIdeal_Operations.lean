import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.PicardGroup

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/FractionalIdeal/Operations.lean
-/

section

open scoped nonZeroDivisors

namespace FractionalIdeal

section RingEquiv

variable {R R' : Type*} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']

 
theorem canonicalEquiv_eq_ringEquivOfRingEquiv (K K' : Type*) [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R K'] [IsFractionRing R K] [IsFractionRing R K'] :
    canonicalEquiv R⁰ K K' = ringEquivOfRingEquiv K K' (RingEquiv.refl R) := by
  let : RingHomInvPair (RingEquiv.refl R : R →+* R) (RingEquiv.refl R).symm :=
    RingHomInvPair.of_ringEquiv (RingEquiv.refl R)
  let : RingHomInvPair ((RingEquiv.refl R).symm : R →+* R) (RingEquiv.refl R) :=
    RingHomInvPair.of_ringEquiv (RingEquiv.refl R).symm
  ext I x
  rw [FractionalIdeal.mem_canonicalEquiv_apply]
  erw [FractionalIdeal.ringEquivOfRingEquiv_apply]
  
  
  change _ ↔ x ∈ Submodule.map
      (IsFractionRing.semilinearEquivOfRingEquiv K K' (RingEquiv.refl R)).toLinearMap I.val
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    erw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
      IsFractionRing.ringEquivOfRingEquiv_apply]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    erw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
      IsFractionRing.ringEquivOfRingEquiv_apply]
    
    
    
    rfl

 
@[simp]
theorem ringEquivOfRingEquiv_coeIdeal (K L : Type*)
    [CommRing K] [CommRing L] [Algebra R K] [Algebra R' L] [IsFractionRing R K]
    [IsFractionRing R' L] (f : R ≃+* R')
    (I : Ideal R) :
    ringEquivOfRingEquiv K L f (I : FractionalIdeal R⁰ K) =
      (Ideal.map (f : R →+* R') I : FractionalIdeal R'⁰ L) := by
  
  
  let : RingHomInvPair (f : R →+* R') (f.symm : R' →+* R) := RingHomInvPair.of_ringEquiv f
  let : RingHomInvPair (f.symm : R' →+* R) (f : R →+* R') := RingHomInvPair.of_ringEquiv f.symm
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [← FractionalIdeal.val_eq_coe, FractionalIdeal.ringEquivOfRingEquiv_apply_val,
    FractionalIdeal.val_eq_coe, FractionalIdeal.coeToSubmodule_coeIdeal,
    FractionalIdeal.coeToSubmodule_coeIdeal]
  ext x
  simp only [Submodule.mem_map, FractionalIdeal.mem_coeSubmodule]
  constructor
  · rintro ⟨y, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨f r, Ideal.mem_map_of_mem _ hr, by
      erw [IsFractionRing.semilinearEquivOfRingEquiv_algebraMap]⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective (f : R →+* R') f.surjective).mp hs
    exact ⟨algebraMap R K r, ⟨r, hr, rfl⟩, by
      erw [IsFractionRing.semilinearEquivOfRingEquiv_algebraMap]; rfl⟩

end RingEquiv

section Localization

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
  [IsLocalization S P]

 
@[simp]
theorem isUnit_num_iff {I : FractionalIdeal S P} :
    IsUnit (I.num : FractionalIdeal S P) ↔ IsUnit I := by
  rw [← den_mul_self_eq_num' S P I, IsUnit.mul_iff,
    and_iff_right ((IsLocalization.map_units P I.den).map (spanSingleton S))]

 
theorem spanSingleton_inv_mul_cancel_left (x : Pˣ) (I : FractionalIdeal S P) :
    spanSingleton S ((x⁻¹ : Pˣ) : P) * (spanSingleton S (x : P) * I) = I := by
  rw [← mul_assoc, ← map_mul (spanSingleton _), Units.inv_mul, map_one (spanSingleton _), one_mul]

 
theorem isUnit_of_restrictScalars_mul_eq_one {A : Type*} [CommSemiring A] [Algebra A R]
    [Algebra A P] [IsScalarTower A R P] {I : FractionalIdeal S P} {t : Submodule A P}
    (hinv : (I : Submodule R P).restrictScalars A * t = (1 : Submodule R P).restrictScalars A) :
    IsUnit I := by
  
  have hJ : (I : Submodule R P) * Submodule.span R (t : Set P) = 1 := by
    have h := congrArg (fun N : Submodule A P ↦ Submodule.span R (N : Set P)) hinv
    rwa [Submodule.mul_eq_span_mul_set, Submodule.span_span_of_tower,
      Submodule.coe_restrictScalars, Submodule.coe_restrictScalars, Submodule.span_eq,
      ← Submodule.span_mul_span, Submodule.span_eq] at h
  
  obtain ⟨u, hu⟩ : IsUnit (I : Submodule R P) := .of_mul_eq_one _ hJ
  exact ⟨unitsMulEquivSubmodule.symm u, coeToSubmodule_inj.mp hu⟩

end Localization

 
lemma toPrincipalIdeal_eq_one_iff {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, ← coeToSubmodule_inj,
    coeToSubmodule_spanSingleton, coeToSubmodule_one, Submodule.span_singleton_eq_one_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

 
@[simp] theorem toPrincipalIdeal_neg {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (x : Kˣ) :
    toPrincipalIdeal R K (-x) = toPrincipalIdeal R K x := by
  have hneg : toPrincipalIdeal R K (-1 : Kˣ) = 1 :=
    (toPrincipalIdeal_eq_one_iff _).mpr ⟨-1, Units.ext (by simp)⟩
  rw [← neg_one_mul x, map_mul, hneg, one_mul]

end FractionalIdeal

namespace Ideal

 
theorem moduleInvertible_of_isUnit_fractionalIdeal {R : Type*} [CommRing R]
    {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P] [IsLocalization S P]
    [FaithfulSMul R P] (I : Ideal R) (hI : IsUnit (I : FractionalIdeal S P)) :
    Module.Invertible R I := by
  let U : (Submodule R P)ˣ := FractionalIdeal.unitsMulEquivSubmodule hI.unit
  have hU : (U : Submodule R P) = (I : FractionalIdeal S P).coeToSubmodule :=
    congrArg FractionalIdeal.coeToSubmodule hI.unit_spec
  have hmap : Submodule.map (Algebra.linearMap R P) I =
      (I : FractionalIdeal S P).coeToSubmodule := by
    rw [FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule]
  let e : I ≃ₗ[R] U :=
    (Submodule.equivMapOfInjective (Algebra.linearMap R P)
      (FaithfulSMul.algebraMap_injective R P) I).trans
      ((LinearEquiv.ofEq _ _ hmap).trans (LinearEquiv.ofEq _ _ hU.symm))
  exact Module.Invertible.congr e.symm

end Ideal
