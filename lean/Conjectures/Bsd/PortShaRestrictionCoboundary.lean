import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0; you may not use this file except in compliance
with the License. Obtain a copy at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for permissions and limitations.
This file was modified to prove Conjectures.Bsd.PortShaRestrictionCoboundary directly on cocycles.

Upstream attribution:
Copyright (c) 2026 Edison Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, David Kurniadi Angdinata
-/

namespace PortShaRestrictionCoboundaryProof

open CategoryTheory Limits TopRep ContinuousCohomology

private lemma homology_pi_eq_zero_iff (C : CochainComplex (TopModuleCat ℤ) ℕ) (z : C.cycles 1) :
    (C.homologyπ 1).hom z = 0 ↔ ∃ a, (C.toCycles 0 1).hom a = z := by
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [← he.eq_iff, map_zero]
  change (C.homologyπ 1 ≫ e.hom).hom z = 0 ↔ _
  rw [h, TopModuleCat.hom_cokerπ]
  exact Submodule.Quotient.mk_eq_zero _

end PortShaRestrictionCoboundaryProof

theorem Conjectures.Bsd.PortShaRestrictionCoboundary : (by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep ℤ G),
    ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G),
    ∀ z : ContinuousCohomology.cocycles X 1,
    let c := (((TopRep.homogeneousCochains X).iCycles 1).hom z).val
    (ContinuousCohomology.map φ (CategoryTheory.CategoryStruct.id _) (X := X) 1).hom ((ContinuousCohomology.π X 1).hom z) = 0 →
    ∃ P : X, ∀ h : H, c 1 (φ h) = X.ρ (φ h) P - P) := by
  classical
  intro G _ _ _ X H _ _ _ φ z
  dsimp only
  intro hz0
  let Y : TopRep ℤ H := TopRep.res φ.toMonoidHom X
  let f : Y ⟶ Y := CategoryTheory.CategoryStruct.id Y
  let z' : ContinuousCohomology.cocycles Y 1 :=
    (ContinuousCohomology.cocyclesMap φ f 1 (X := X)).hom z
  have hz' : (ContinuousCohomology.π Y 1).hom z' = 0 := by
    have e := CategoryTheory.ConcreteCategory.congr_hom
      (ContinuousCohomology.π_map φ f 1 (X := X)) z
    change (ContinuousCohomology.map φ f 1 (X := X)).hom ((ContinuousCohomology.π X 1).hom z) =
      (ContinuousCohomology.π Y 1).hom z' at e
    exact e.symm.trans hz0
  obtain ⟨a, ha⟩ :=
    (PortShaRestrictionCoboundaryProof.homology_pi_eq_zero_iff (TopRep.homogeneousCochains Y) z').1 hz'
  refine ⟨a.val 1, fun h => ?_⟩
  have hinv := DFunLike.ext_iff.mp (a.property h) h
  change Y.ρ h (a.val (h⁻¹ * h)) = a.val h at hinv
  rw [inv_mul_cancel] at hinv
  have ed : ((TopRep.homogeneousCochains Y).iCycles 1).hom z' =
      ((TopRep.homogeneousCochains Y).d 0 1).hom a := by
    rw [← ha]
    exact CategoryTheory.ConcreteCategory.congr_hom
      ((TopRep.homogeneousCochains Y).toCycles_i 0 1) a
  have ec : ((TopRep.homogeneousCochains Y).iCycles 1).hom z' =
      ((ContinuousCohomology.cochainsMap φ f (X := X)).f 1).hom
        (((TopRep.homogeneousCochains X).iCycles 1).hom z) :=
    CategoryTheory.ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (ContinuousCohomology.cochainsMap φ f (X := X)) 1) z
  have hval :
      (((ContinuousCohomology.cochainsMap φ f (X := X)).f 1).hom
        (((TopRep.homogeneousCochains X).iCycles 1).hom z)).val 1 h =
      (((TopRep.homogeneousCochains Y).d 0 1).hom a).val 1 h := by
    rw [← ec, ed]
  rw [TopRep.homogeneousCochains.d_apply Y 0] at hval
  change (((TopRep.homogeneousCochains X).iCycles 1).hom z).val (φ 1) (φ h) =
    a.val h - a.val 1 at hval
  rw [map_one, ← hinv] at hval
  exact hval
