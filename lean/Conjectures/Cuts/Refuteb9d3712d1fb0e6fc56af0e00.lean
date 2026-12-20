import Mathlib
import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Hereditary

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Formal Conjectures Authors.
Statement adapted by Goldbach from Open Problems in Topology II, Chapter 13,
problem 336, hereditary version.

The construction is based on the outline in B. Tsaban, A solution of the
D-space problem, arXiv 2609.08039v4, Announcement 5.1, and J. T. Moore,
A solution to the L space problem, arXiv math/0409149. We prove the
necessary coloring and reflection statements here. The ordinal, oscillation
and Kronecker lemmas are adapted from Lucas Wiman and David R. MacIver,
topology-by-example (Apache 2.0), via the local book_problems_raid shard 2
draft. The extra tests in Reflection and Locality permit the final choice
below the cut to avoid the entire finite family's exceptional sets.
-/

namespace Refute336HL

open Set
universe u

/-- Transfer the obstruction to the universe of the frozen statement. -/
theorem obstruction (h :
    ∀ (X : Type u) (_ : TopologicalSpace X),
      T3Space X → HereditarilyLindelofSpace X →
      ∀ N : X → Set X, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ) : False := by
  have ht := hereditary
  let e : ULift.{u} TsabanPt ≃ₜ TsabanPt := Homeomorph.ulift
  have hl : HereditarilyLindelofSpace (ULift.{u} TsabanPt) :=
    ⟨fun s _ => e.isInducing.isLindelof_iff.mpr (HereditarilyLindelofSpace.isLindelof _)⟩
  apply not_D_of_lindelof inferInstance
  intro N hn
  obtain ⟨D, hc, hd, hcover⟩ := h _ _ e.isEmbedding.t3Space hl (fun x => e ⁻¹' N (e x))
    (fun x => ⟨(hn (e x)).1.preimage e.continuous, (hn (e x)).2⟩)
  refine ⟨e '' D, e.isClosedMap D hc, hd.image e.isInducing, eq_univ_of_forall ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨d, hdD, hx⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ x)
  exact mem_iUnion₂.mpr ⟨e d, ⟨d, hdD, rfl⟩, hx⟩

end Refute336HL

theorem Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00 : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X),
          T3Space X → HereditarilyLindelofSpace X → (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  exact Refute336HL.obstruction
