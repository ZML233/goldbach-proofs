import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.S28TorsionRepresentation

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

open UpperHalfPlane Real Modular WeierstrassCurve Matrix
open scoped MatrixGroups Classical
noncomputable section

namespace CMJ

def values : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
    16581375, -884736000, -147197952000, -262537412640768000}

theorem analyticCM (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : E.HasComplexMultiplication) :
    ∃ τ : ℍ, jInvariant τ = ↑E.j ∧ ¬ NonCM τ := by
  obtain ⟨σ, L, h₂, h₃, α, hα, hL⟩ := h
  have : (E.baseChange ℂ).IsElliptic := inferInstanceAs (E.map _).IsElliptic
  obtain ⟨τ, hτ⟩ := jInvariant_surjective (algebraMap ℚ ℂ E.j)
  refine ⟨τ, hτ, fun nc => ?_⟩
  obtain ⟨C, hC⟩ := (weierstrassCurve τ).exists_variableChange_of_j_eq (E.baseChange ℂ)
    ((weierstrassCurve_j τ).trans (hτ.trans (E.map_j _).symm))
  obtain ⟨L', periods, mem_iff⟩ := exists_isPeriodPair hC
  have hL' : (E.baseChange ℂ).IsPeriodPair L := by
    rw [Subsingleton.elim σ (algebraMap ℚ ℂ)] at h₂ h₃
    exact ⟨by simpa [baseChange] using h₂, by simpa [baseChange] using h₃⟩
  rw [periods.lattice_eq hL'] at mem_iff
  have closed : ∀ z ∈ (periodPair τ).lattice, α * z ∈ (periodPair τ).lattice := by
    intro z hz
    rw [← mem_iff, mul_left_comm]
    exact hL _ ((mem_iff z).2 hz)
  have hzero : α ≠ 0 := by simpa using hα 0
  obtain ⟨X, hX, eq⟩ := exists_isIsogeny_of_mul_mem hzero closed
  obtain ⟨k, rfl⟩ := nc X hX
  exact hα k (by simp [← eq, rowValue])

end CMJ
