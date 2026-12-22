import Mathlib
/-
Ported from the openai/math library (OAI/NumberTheory/ShaCohomology.lean),
Copyright 2026 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Modified: lemmas inlined as private
declarations and adapted to toolchain 4.36 and current Mathlib.
-/
open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology

private theorem PortShaCrossedZero.injective_i (C : CochainComplex (TopModuleCat ℤ) ℕ) :
    Function.Injective (C.iCycles 1).hom := by
  let S := C.sc 1
  let e := S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)
  change Function.Injective S.iCycles.hom
  have he : e.inv ≫ TopModuleCat.kerι S.g = S.iCycles :=
    S.isoCyclesOfIsLimit_inv_ι (TopModuleCat.isLimitKer S.g)
  rw [← he]
  intro x y h
  have eq : e.inv x = e.inv y := Subtype.ext h
  simpa using congrArg (fun z => e.hom z) eq

private theorem PortShaCrossedZero.pi_properties (C : CochainComplex (TopModuleCat ℤ) ℕ) :
    ∀ z, (C.homologyπ 1).hom z = 0 ↔ ∃ a, (C.toCycles 0 1).hom a = z := by
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  intro z
  rw [← he.eq_iff, map_zero]
  change (C.homologyπ 1 ≫ e.hom).hom z = 0 ↔ _
  rw [h, TopModuleCat.hom_cokerπ]
  exact Submodule.Quotient.mk_eq_zero _

private theorem PortShaCrossedZero.diff {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : TopRep ℤ G} (z : cocycles X 1) (g h : G) :
    (((homogeneousCochains X).iCycles 1).hom z).val g h =
      (((homogeneousCochains X).iCycles 1).hom z).val 1 h -
      (((homogeneousCochains X).iCycles 1).hom z).val 1 g := by
  have e := ConcreteCategory.congr_hom ((homogeneousCochains X).iCycles_d 1 2) z
  change ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).iCycles 1).hom z) = 0 at e
  rw [Subtype.ext_iff, homogeneousCochains.d_apply X 1] at e
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e 1) g) h
  exact sub_eq_zero.mp H

theorem Conjectures.Bsd.PortShaCrossedZero : (
by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep ℤ G),
    ∀ z : ContinuousCohomology.cocycles X 1,
    let c := (((TopRep.homogeneousCochains X).iCycles 1).hom z).val
    ((ContinuousCohomology.π X 1).hom z = 0 ↔ ∃ P : X, ∀ g : G, c 1 g = X.ρ g P - P)) := by
  intro G _ _ _ X z
  intro c
  let C := homogeneousCochains X
  have hpi := PortShaCrossedZero.pi_properties C z
  change (C.homologyπ 1).hom z = 0 ↔ _
  rw [hpi]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.val 1, fun g => ?_⟩
    have h := DFunLike.ext_iff.mp (a.property g) g
    change X.ρ g (a.val (g⁻¹ * g)) = a.val g at h
    rw [inv_mul_cancel] at h
    have e : (C.iCycles 1).hom ((C.toCycles 0 1).hom a) = (C.d 0 1).hom a :=
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) a
    change ((C.iCycles 1).hom ((C.toCycles 0 1).hom a)).val 1 g = _
    rw [e, homogeneousCochains.d_apply X 0, h]
    rfl
  · rintro ⟨P, hP⟩
    let f : C(G, X) := c 1 + ContinuousMap.const G P
    have hf (g : G) : f g = X.ρ g P := by
      change c 1 g + P = _
      rw [hP, sub_add_cancel]
    let a : C.X 0 := ⟨f, by
      intro g
      apply ContinuousMap.ext
      intro x
      change X.ρ g (f (g⁻¹ * x)) = f x
      rw [hf, hf, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
    refine ⟨a, PortShaCrossedZero.injective_i C ?_⟩
    change (C.toCycles 0 1 ≫ C.iCycles 1).hom a = _
    rw [C.toCycles_i, Subtype.ext_iff, homogeneousCochains.d_apply X 0]
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change f h - f g = c g h
    rw [PortShaCrossedZero.diff]
    exact add_sub_add_right_eq_sub _ _ P
