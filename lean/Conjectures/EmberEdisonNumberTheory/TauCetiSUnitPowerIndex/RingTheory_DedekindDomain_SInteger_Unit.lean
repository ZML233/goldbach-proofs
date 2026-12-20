import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_DedekindDomain_SelmerGroup
import Mathlib.RingTheory.DedekindDomain.SInteger
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.Algebra_Algebra_Subalgebra_Lattice
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.GroupTheory_Finiteness

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/DedekindDomain/SInteger/Unit.lean
-/

section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

 
noncomputable def unitValuation : S.unit K →* (↥S → Multiplicative ℤ) :=
  MonoidHom.pi fun v ↦ (v : HeightOneSpectrum R).valuationOfNeZero.comp (S.unit K).subtype

@[simp]
theorem unitValuation_apply (u : S.unit K) (v : ↥S) :
    unitValuation S K u v = (v : HeightOneSpectrum R).valuationOfNeZero ((u : Kˣ)) := by
  rfl

 
@[simp] theorem mem_unit_iff {x : Kˣ} :
    x ∈ S.unit K ↔ ∀ v ∉ S, (v : HeightOneSpectrum R).valuation K (x : K) = 1 := Iff.rfl

 
theorem unit_mono {S S' : Set (HeightOneSpectrum R)} (h : S ⊆ S') : S.unit K ≤ S'.unit K :=
  fun _ hx ↦ (mem_unit_iff ..).mpr fun v hv ↦ (mem_unit_iff ..).mp hx v fun hvS ↦ hv (h hvS)

 
theorem unitValuation_ker :
    (unitValuation S K).ker = ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, funext_iff]
  constructor
  · intro h
    refine (mem_unit_iff ..).mpr fun v _ ↦ ?_
    by_cases hvS : v ∈ S
    · have := h ⟨v, hvS⟩
      rwa [unitValuation_apply, Pi.one_apply, valuationOfNeZero_eq_one_iff] at this
    · exact Set.unit_valuation_eq_one _ _ u hvS
  · intro h v
    rw [unitValuation_apply, Pi.one_apply, valuationOfNeZero_eq_one_iff]
    exact (mem_unit_iff ..).mp h v (Set.notMem_empty v)

 
theorem unit_fg [Finite S] (hu : Group.FG ((∅ : Set (HeightOneSpectrum R)).unit K)) :
    Group.FG (S.unit K) := by
  
  
  
  have : Group.FG (unitValuation S K).ker := by
    rw [unitValuation_ker]
    exact Group.fg_of_surjective
      (f := (Subgroup.subgroupOfEquivOfLe (unit_mono K S.empty_subset)).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe (unit_mono K S.empty_subset)).symm.surjective
  exact Group.fg_of_fg_ker_of_fg_range (unitValuation S K)

 
noncomputable def unitEmptyEquivUnits : (∅ : Set (HeightOneSpectrum R)).unit K ≃* Rˣ :=
  (unitEquivUnitsInteger (∅ : Set (HeightOneSpectrum R)) K).trans
    (Units.mapEquiv
      ((Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K)).trans
        (Algebra.botEquivOfInjective (IsFractionRing.injective R K))).toRingEquiv.toMulEquiv)

 
@[simp]
theorem algebraMap_unitEmptyEquivUnits_apply (u : (∅ : Set (HeightOneSpectrum R)).unit K) :
    algebraMap R K ((unitEmptyEquivUnits K u : Rˣ) : R) = ((u : Kˣ) : K) := by
  
  
  
  simp only [unitEmptyEquivUnits, RingEquiv.toMulEquiv_eq_coe, MulEquiv.trans_apply,
    Units.coe_mapEquiv, RingEquiv.coe_toMulEquiv, RingEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    val_unitEquivUnitsInteger_apply_coe, Algebra.algebraMap_botEquivOfInjective]

 
theorem mem_unit_empty_iff {x : Kˣ} :
    x ∈ (∅ : Set (HeightOneSpectrum R)).unit K ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = (x : K) := by
  constructor
  · intro hx
    exact ⟨unitEmptyEquivUnits K ⟨x, hx⟩, algebraMap_unitEmptyEquivUnits_apply K ⟨x, hx⟩⟩
  · rintro ⟨u, hu⟩
    refine (mem_unit_iff _ K).mpr fun v _ ↦ ?_
    rw [← hu]
    refine eq_one_of_one_le_mul_left (v.valuation_le_one (K := K) (u : R))
      (v.valuation_le_one (K := K) (↑u⁻¹ : R)) ?_
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]

 
instance unit_fg_of_units [Finite S] [Monoid.FG Rˣ] : Group.FG (S.unit K) :=
  have : Group.FG Rˣ := Group.fg_iff_monoid_fg.mpr ‹_›
  unit_fg S K <| Group.fg_of_surjective (f := (unitEmptyEquivUnits K).symm.toMonoidHom)
    (unitEmptyEquivUnits K).symm.surjective

end Set

end
