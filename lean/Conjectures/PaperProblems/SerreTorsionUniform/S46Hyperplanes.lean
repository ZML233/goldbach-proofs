import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S05Dickson
import Conjectures.PaperProblems.SerreTorsionUniform.S40Weight

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Hyperplanes.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Matrix Modular
open scoped Matrix.Module MatrixGroups LinearAlgebra.Projectivization Classical

namespace Serre

variable {p : ℕ} [Fact p.Prime] {A : MatMod p} {V : Submodule (ZMod p) (MatMod p)}

theorem detPairing_surjective : Function.Surjective (detPairing (p := p)) := fun f ↦ by
  refine ⟨adjugate (of fun i j ↦ f (single j i 1)), Matrix.ext_linearMap _ fun i j ↦ ?_⟩
  ext
  simp [detPairing_apply, adjugate_adjugate', trace_single_mul]

def CarriesLine (V : Submodule (ZMod p) (MatMod p)) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Algebra (ZMod p) k) (x ℓ : ℙ k (Fin 2 → k)),
    ∀ A ∈ V, A • x.rep ∈ ℓ.submodule

variable {k : Type*} [Field k] [Algebra (ZMod p) k] {v : Fin 2 → k} {ℓ : ℙ k (Fin 2 → k)}

theorem smul_ne_zero_of_det_ne_zero (hA : A.det ≠ 0) (hv : v ≠ 0) : A • v ≠ 0 :=
  ((isUnit_iff_isUnit_det A).2 hA.isUnit).smul_eq_zero.not.2 hv

theorem exists_trace_eq_zero_smul_notMem (hv : v ≠ 0) :
    ∃ Z : MatMod p, Z.trace = 0 ∧ Z • v ∉ ℓ.submodule := by

  by_contra! line
  simp only [ℓ.submodule_eq, Submodule.mem_span_singleton] at line
  obtain ⟨a, upper⟩ := line !![0, 1; 0, 0] (by simp)
  obtain ⟨b, lower⟩ := line !![0, 0; 1, 0] (by simp)
  obtain ⟨c, diagonal⟩ := line !![1, 0; 0, -1] (by simp)
  simp [funext_iff] at upper lower diagonal hv
  grind

theorem exists_orthogonal (carries : CarriesLine V) (X : MatMod p) :
    ∃ ψ ≠ 0, V ≤ (detPairing ψ).ker ∧ (detPairing ψ X = 0 → X ∈ V) ∧
      (X ∈ ZMod p ∙ ψ → X.det = 0) := by

  obtain ⟨k, _, _, x, ℓ, carries⟩ := carries
  obtain ⟨A, hA, orthogonal⟩ : ∃ A ∉ V, X.det ≠ 0 → detPairing X A = 0 := by
    by_cases singular : X.det = 0
    · obtain ⟨Z, -, moves⟩ := exists_trace_eq_zero_smul_notMem (p := p) x.rep_ne_zero
      exact ⟨Z, mt (carries _) moves, by simp [singular]⟩
    obtain ⟨Z, traceless, moves⟩ : ∃ Z : MatMod p, Z.trace = 0 ∧ Z • X • x.rep ∉ ℓ.submodule :=
      exists_trace_eq_zero_smul_notMem (smul_ne_zero_of_det_ne_zero singular x.rep_ne_zero)
    exact ⟨Z * X, mt (carries _) (by rwa [← mul_smul] at moves), fun _ ↦ by
      simp [detPairing_apply, mul_assoc, mul_adjugate, traceless]⟩

  obtain ⟨f, contains, ne_zero, misses⟩ :
      ∃ f : Module.Dual (ZMod p) (MatMod p), V ≤ f.ker ∧ f A ≠ 0 ∧ (f X = 0 → X ∈ V) := by

    obtain ⟨f, hf, f_le⟩ := V.exists_le_ker_of_notMem hA
    by_cases! misses : f X = 0 → X ∈ V
    · exact ⟨f, f_le, hf, misses⟩
    obtain ⟨g, hg, g_le⟩ := V.exists_le_ker_of_notMem misses.2
    by_cases zero : g A = 0
    · exact ⟨f + g, fun B hB ↦ by simp_all [IsConcreteLE.le_iff], by simp [*]⟩
    · exact ⟨g, g_le, zero, (absurd · hg)⟩
  obtain ⟨ψ, rfl⟩ := detPairing_surjective f
  refine ⟨ψ, fun zero ↦ ne_zero (by simp [zero]), contains, misses, ?_⟩

  intro mem
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 mem
  by_contra invertible
  obtain rfl : t = 0 := by simpa [ne_zero] using orthogonal invertible
  simp at invertible

end Serre
