import Mathlib

/- Ported from openai/math, lean/OAI/NumberTheory/ShaCohomology.lean (lemmas translate, diff, crossed).
Copyright 2026 The Formal Conjectures Authors. Licensed under the Apache License, Version 2.0.
This file was modified: the three lemmas are inlined into one proof and adapted to toolchain 4.36. -/
theorem Conjectures.Bsd.PortShaCrossedEvaluation : (
by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep ℤ G),
    ∀ z : ContinuousCohomology.cocycles X 1,
    let c := (((TopRep.homogeneousCochains X).iCycles 1).hom z).val
    ∀ g h : G, c 1 (g*h) = c 1 g + X.ρ g (c 1 h)) := by
  intro G _ _ _ X z c g h
  have tr : X.ρ g (c 1 h) = c g (g * h) := by
    have e := (((TopRep.homogeneousCochains X).iCycles 1).hom z).property g
    have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e g) (g * h)
    change X.ρ g (c (g⁻¹ * g) (g⁻¹ * (g * h))) = _ at H
    rw [inv_mul_cancel, inv_mul_cancel_left] at H
    exact H
  have df : c g (g * h) = c 1 (g * h) - c 1 g := by
    have e := CategoryTheory.ConcreteCategory.congr_hom ((TopRep.homogeneousCochains X).iCycles_d 1 2) z
    change ((TopRep.homogeneousCochains X).d 1 2).hom (((TopRep.homogeneousCochains X).iCycles 1).hom z) = 0 at e
    rw [Subtype.ext_iff, TopRep.homogeneousCochains.d_apply X 1] at e
    have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e 1) g) (g * h)
    exact sub_eq_zero.mp H
  rw [tr, df, add_sub_cancel]
