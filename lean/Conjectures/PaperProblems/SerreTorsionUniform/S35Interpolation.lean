import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Valuation/Interpolation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Finset

variable {R A Γ ι κ : Type*} [CommRing R] [Monoid A] [LinearOrderedCommGroupWithZero Γ] [Fintype ι]

theorem Valuation.exists_map_mul_prod_sub_le (v : Valuation R Γ) {χ : ι → A →* R}
    (integral : ∀ i a, v (χ i a) ≤ 1) {c : ι → R} {r : Γ}
    (sum_le : ∀ a, v (∑ i, c i * χ i a) ≤ r) (i₀ : ι) {T : Set κ} {x : A} {y : κ → R}
    (covers : ∀ i ≠ i₀, (∀ a, v (χ i a - χ i₀ a) < 1) → ∃ k ∈ T, χ i₀ x - χ i x = y k) :
    ∃ s : Finset κ, ↑s ⊆ T ∧ v (c i₀) * ∏ k ∈ s, v (y k) ≤ r := by

  classical
  let B := Algebra.adjoin v.integer (MonoidHom.mrange (MonoidHom.pi χ) : Set (ι → R))
  have bound {φ} (hφ : φ ∈ B) : v (c ⬝ᵥ φ) ≤ r := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hφ
    let bounded := (v.leSubmodule r).comap (dotProductBilin R v.integer c)
    exact (Submodule.span_le (p := bounded)).2 (Set.range_subset_iff.2 sum_le) hφ
  have factor (x) {y} (hy : v y ≤ 1) : (χ · x - y) ∈ B :=
    sub_mem (Algebra.subset_adjoin ⟨x, rfl⟩) (B.algebraMap_mem ⟨y, hy⟩)

  let far : Finset ι := {j | ∃ a, 1 ≤ v (χ j a - χ i₀ a)}
  choose! z separates using fun j (hj : j ∈ far) ↦ (mem_filter.1 hj).2
  let Ψ := ∏ j ∈ far, (χ · (z j) - χ j (z j))
  have Ψ_mem : Ψ ∈ B := prod_mem fun j _ ↦ factor (z j) (integral j (z j))
  have Ψ_large : 1 ≤ v (Ψ i₀) := by
    simpa [Ψ, v.map_sub_swap (χ i₀ (z _))] using one_le_prod separates

  have covered : ∀ j : {j // j ≠ i₀ ∧ j ∉ far}, ∃ k ∈ T, χ i₀ x - χ j x = y k :=
    fun ⟨j, ne, near⟩ ↦ covers j ne (by simpa [far] using near)
  choose k mem eq using covered
  let s := univ.image k
  let Φ := ∏ l ∈ s, (χ · x - (χ i₀ x - y l))
  have Φ_mem : Φ ∈ B :=
    prod_mem (forall_mem_image.2 fun j _ ↦ factor x (by grw [← eq, sub_sub_cancel, integral]))

  have vanishes (i) (ne : i ≠ i₀) : c i * (Φ i * Ψ i) = 0 := by
    by_cases hi : i ∈ far
    · simp [Ψ, prod_eq_zero hi]
    · simp [Φ, s, prod_eq_zero (mem_image_of_mem k (mem_univ ⟨i, ne, hi⟩)), ← eq]
  refine ⟨s, by grind, ?_⟩
  calc v (c i₀) * ∏ l ∈ s, v (y l)
    _ = v (c i₀ * Φ i₀) := by simp [Φ]
    _ ≤ v (c i₀ * Φ i₀) * v (Ψ i₀) := le_mul_of_one_le_right' Ψ_large
    _ = v (∑ i, c i * (Φ i * Ψ i)) := by simp [Fintype.sum_eq_single i₀ vanishes, mul_assoc]
    _ ≤ r := bound (mul_mem Φ_mem Ψ_mem)
