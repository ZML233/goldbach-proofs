import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_DedekindDomain_Ideal_Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/DedekindDomain/ValuationOfNeZero.lean
-/

section

open scoped WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

 
@[simp]
theorem valuationOfNeZero_eq_iff (v : HeightOneSpectrum R) (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K u = (m : ℤᵐ⁰) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

 

theorem valuationOfNeZero_eq_one_iff (v : HeightOneSpectrum R) (x : Kˣ) :
    v.valuationOfNeZero x = 1 ↔ v.valuation K x = 1 := by
  simp only [valuationOfNeZero_eq_iff, WithZero.coe_one]

section Transport

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
  {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]

 
theorem exists_valuationOfNeZero_map_eq (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L)) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) :
    ∃ e : ℕ, ∀ u : Lˣ, w.valuationOfNeZero (Units.map (φ : L →* N) u) =
      (comapOfNeBot ψ w hne).valuationOfNeZero u ^ e := by
  
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra L N := φ.toAlgebra
  let _ : Algebra B N := (φ.comp (algebraMap B L)).toAlgebra
  have hψ : Function.Injective ψ := .of_comp (f := algebraMap C N) <| by
    rw [← RingHom.coe_comp, hcomp]
    exact φ.injective.comp (IsFractionRing.injective B L)
  have : IsScalarTower B L N := .of_algebraMap_eq' rfl
  have : IsScalarTower B C N := .of_algebraMap_eq' hcomp.symm
  have : Module.IsTorsionFree B C := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have : w.asIdeal.LiesOver (comapOfNeBot ψ w hne).asIdeal := ⟨comapOfNeBot_asIdeal ψ w hne⟩
  refine ⟨w.asIdeal.ramificationIdx B, fun u ↦ ?_⟩
  rw [valuationOfNeZero_eq_iff, WithZero.coe_pow, valuationOfNeZero_eq]
  exact (valuation_liesOver N (comapOfNeBot ψ w hne) w (u : L)).symm

 
theorem dvd_toAdd_valuationOfNeZero_map (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L)) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) {n : ℤ} (u : Lˣ)
    (h : n ∣ Multiplicative.toAdd ((comapOfNeBot ψ w hne).valuationOfNeZero u)) :
    n ∣ Multiplicative.toAdd (w.valuationOfNeZero (Units.map (φ : L →* N) u)) := by
  obtain ⟨e, he⟩ := exists_valuationOfNeZero_map_eq φ ψ hcomp w hne
  simpa only [he u, toAdd_pow, nsmul_eq_mul] using h.mul_left _

end Transport

end IsDedekindDomain.HeightOneSpectrum

end
