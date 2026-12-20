import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.GroupTheory_Index_NSmul
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_ClassGroup_Basic
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_DedekindDomain_Factorization
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_DedekindDomain_SInteger_Power
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_DedekindDomain_SInteger_Unit

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/DedekindDomain/SInteger/Rank.lean
-/

section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace TauCeti

noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

 
theorem pow_mem_range_unitValuation (S : Set (HeightOneSpectrum R)) [Finite S]
    (n : ℕ) (hn : ∀ c : ClassGroup R, c ^ n = 1) (f : S → Multiplicative ℤ) :
    f ^ n ∈ (Set.unitValuation S K).range := by
  classical
  let := Fintype.ofFinite S
  let I : (FractionalIdeal R⁰ K)ˣ :=
    ∏ v : S, v.val.unitOfPrime K ^ (-Multiplicative.toAdd (f v))
  have hcount (w : HeightOneSpectrum R) :
      FractionalIdeal.count K w (I : FractionalIdeal R⁰ K) =
        if h : w ∈ S then -Multiplicative.toAdd (f ⟨w, h⟩) else 0 := by
    simp only [I, Units.coe_prod, Units.val_zpow_eq_zpow_val,
      HeightOneSpectrum.coe_unitOfPrime]
    rw [FractionalIdeal.count_prod]
    · simp only [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal]
      by_cases hw : w ∈ S
      · rw [Finset.sum_eq_single (⟨w, hw⟩ : S)]
        · simp [hw]
        · intro v _ hv
          have hvw : v.val ≠ w := fun h => hv (Subtype.ext h)
          simp [hvw]
        · simp
      · have hne : ∀ v : S, v.val ≠ w := fun v h => hw (h ▸ v.property)
        simp [hw, hne]
    · intro v _
      exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.val.ne_bot)
  have hprincipal : ClassGroup.mk K (I ^ n) = 1 := by
    rw [map_pow]
    exact hn _
  obtain ⟨u, hu⟩ := ClassGroup.mk_eq_one_iff_exists.mp hprincipal
  have huval (w : HeightOneSpectrum R) :
      Multiplicative.toAdd (w.valuationOfNeZero u) =
        if h : w ∈ S then (n : ℤ) * Multiplicative.toAdd (f ⟨w, h⟩)
          else 0 := by
    have h := congrArg (fun J : (FractionalIdeal R⁰ K)ˣ =>
      FractionalIdeal.count K w (J : FractionalIdeal R⁰ K)) hu
    rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation,
      ← HeightOneSpectrum.valuationOfNeZero_eq, Units.val_pow_eq_pow_val,
      FractionalIdeal.count_pow, hcount] at h
    
    simp only [WithZero.log, WithZero.recZeroCoe_coe] at h
    split_ifs at h ⊢ <;> linarith
  have huS : u ∈ S.unit K := by
    apply (Set.mem_unit_iff S K).mpr
    intro w hw
    rw [← HeightOneSpectrum.valuationOfNeZero_eq_one_iff]
    apply Multiplicative.toAdd.injective
    simpa [hw] using huval w
  refine ⟨⟨u, huS⟩, ?_⟩
  apply funext
  intro v
  apply Multiplicative.toAdd.injective
  simpa [Set.unitValuation_apply, v.property, Int.toAdd_pow, mul_comm] using huval v.val

 
theorem finiteIndex_range_unitValuation [Finite (ClassGroup R)]
    (S : Set (HeightOneSpectrum R)) [Finite S] :
    (Set.unitValuation S K).range.FiniteIndex := by
  have hn : Nat.card (ClassGroup R) ≠ 0 := Nat.card_pos.ne'
  have : (powMonoidHom (Nat.card (ClassGroup R)) :
      (S → Multiplicative ℤ) →* (S → Multiplicative ℤ)).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hn
  exact Subgroup.finiteIndex_of_le (H := (powMonoidHom (Nat.card (ClassGroup R)) :
    (S → Multiplicative ℤ) →* (S → Multiplicative ℤ)).range) (by
      rintro _ ⟨f, rfl⟩
      exact pow_mem_range_unitValuation R K S _ (fun _ => pow_card_eq_one') f)

 
theorem finrank_sUnits [Finite (ClassGroup R)] [Monoid.FG Rˣ]
    (S : Set (HeightOneSpectrum R)) [Finite S] :
    Module.finrank ℤ (Additive (S.unit K)) =
      Module.finrank ℤ (Additive Rˣ) + Nat.card S := by
  classical
  let := Fintype.ofFinite S
  let f := (Set.unitValuation S K).toAdditive.toIntLinearMap
  let e : Additive (S → Multiplicative ℤ) ≃ₗ[ℤ] (S → ℤ) :=
    (MulEquiv.funMultiplicative S ℤ).symm.toAdditiveLeft.toIntLinearEquiv
  have : Module.Finite ℤ (Additive (S → Multiplicative ℤ)) :=
    Module.Finite.equiv e.symm
  have : Module.IsTorsionFree ℤ (Additive (S → Multiplicative ℤ)) :=
    e.injective.moduleIsTorsionFree _ e.map_smul
  have : (Set.unitValuation S K).range.toAddSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_toAddSubgroup_iff.mpr (finiteIndex_range_unitValuation R K S)
  have hrange : Module.finrank ℤ f.range = Nat.card S := by
    have h := AddSubgroup.finrank_eq_of_finiteIndex
      (Set.unitValuation S K).range.toAddSubgroup
    exact h.trans (e.finrank_eq.trans (by simp [Nat.card_eq_fintype_card]))
  let eker : f.ker ≃+ Additive (Set.unitValuation S K).ker :=
    
    
    { toFun := fun x => .ofMul ⟨x.val.toMul, x.property⟩
      invFun := fun x => ⟨.ofMul x.toMul.val, x.toMul.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let ek := (MulEquiv.subgroupCongr (Set.unitValuation_ker S K)).trans
    ((Subgroup.subgroupOfEquivOfLe (Set.unit_mono K S.empty_subset)).trans
      (Set.unitEmptyEquivUnits K))
  have hker : Module.finrank ℤ f.ker = Module.finrank ℤ (Additive Rˣ) :=
    (eker.trans ek.toAdditive).toIntLinearEquiv.finrank_eq
  have : Module.Finite ℤ (Additive (S.unit K)) := Module.Finite.iff_addGroup_fg.mpr
    (AddGroup.fg_iff_mul_fg.mpr inferInstance)
  have h := f.ker.finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, hrange, hker] at h
  exact h.symm.trans (Nat.add_comm _ _)

 
theorem relIndex_range_powMonoidHom_sUnits [Finite (ClassGroup R)] [Monoid.FG Rˣ]
    (S : Set (HeightOneSpectrum R)) [Finite S] (n : ℕ) [NeZero n] :
    (powMonoidHom n : Kˣ →* Kˣ).range.relIndex (S.unit K) =
      n ^ (Module.finrank ℤ (Additive Rˣ) + Nat.card S) * Nat.card (rootsOfUnity n K) := by
  rw [Subgroup.relIndex, Set.range_powMonoidHom_subgroupOf_unit,
    Subgroup.index_range_powMonoidHom_of_fg _ _, finrank_sUnits,
    Set.natCard_ker_powMonoidHom_unit]

 
instance isFiniteRelIndex_range_powMonoidHom_sUnits [Finite (ClassGroup R)] [Monoid.FG Rˣ]
    (S : Set (HeightOneSpectrum R)) [Finite S] (n : ℕ) [NeZero n] :
    (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex (S.unit K) :=
  ⟨by
    rw [relIndex_range_powMonoidHom_sUnits R K S n]
    exact mul_ne_zero (pow_ne_zero _ (NeZero.ne n)) Nat.card_pos.ne'⟩

end

end TauCeti
