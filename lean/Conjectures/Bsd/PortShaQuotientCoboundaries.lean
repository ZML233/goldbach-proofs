import Mathlib
/- Ported from openai/math, lean/OAI/NumberTheory/ShaCohomology.lean (pi_properties),
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0. Modified: inlined as a single theorem. -/
open CategoryTheory CategoryTheory.Limits
theorem Conjectures.Bsd.PortShaQuotientCoboundaries : (
by
  classical
  exact ∀ C : CochainComplex (TopModuleCat ℤ) ℕ, Function.Surjective (C.homologyπ 1).hom ∧ (∀ z, ((C.homologyπ 1).hom z = 0 ↔ ∃ a, (C.toCycles 0 1).hom a = z))) := by
  intro C
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  constructor
  · intro x
    obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom.hom x)
    exact ⟨z, he ((ConcreteCategory.congr_hom h z).trans hz)⟩
  · intro z
    rw [← he.eq_iff, map_zero]
    change (C.homologyπ 1 ≫ e.hom).hom z = 0 ↔ _
    rw [h, TopModuleCat.hom_cokerπ]
    exact Submodule.Quotient.mk_eq_zero _
