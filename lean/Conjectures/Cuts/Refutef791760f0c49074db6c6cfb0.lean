import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Cellular

/- SPDX-License-Identifier: Apache-2.0

A counterexample to the cardinality bound for weakly first countable
Tychonoff spaces with countable cellularity. The question is attributed to
A. V. Arhangelskii in Formal Conjectures, Paper/WeaklyFirstCountable.lean
(revision 3bc39c3ca064f803f3c959ece04039846e6b3b33).

The construction uses a large well-order, countably generated lower sets
and the space of monotone sequences in these sets. Over each label we
use a maximal family of paths, distinct paths having disjoint pieces
at all high ranks. A point and the tails of its paths to the next level
give the weak base. The meeting rule for two adjacent jumps is designed
both to propagate clopen tests and to force intersections after thinning
an uncountable family. See Separation and Cellular for these two proofs.
-/

open CellBound

namespace CellBound

noncomputable def largeLabel (s : Set ℝ) : Label :=
  ⟨fun _ => Run.fixed (Cut.principal ⟨s⟩), fun _ => 0⟩

noncomputable def largePoint (s : Set ℝ) : Tower := ⟨0,0,point (largeLabel s)⟩

theorem largePoint_inj : Function.Injective largePoint := by
  intro s t e
  have h := congrArg (fun x : Tower => x.site.2.val.base) e
  change (point (largeLabel s)).val.base = (point (largeLabel t)).val.base at h
  rw [point_base,point_base] at h
  have he : Cut.principal ⟨s⟩ = Cut.principal ⟨t⟩ :=
    congrArg (fun u : Label => (u.runs 0).val 0) h
  exact congrArg Letter.value (Cut.principal_inj he)

theorem large : Cardinal.continuum < Cardinal.mk Tower := by
  apply lt_of_lt_of_le _ (Cardinal.mk_le_of_injective largePoint_inj)
  rw [Cardinal.mk_set, Cardinal.mk_real]
  exact Cardinal.cantor _

end CellBound

theorem Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0 : ¬ (by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), T35Space X →
      (∃ B : X → ℕ → Set X,
        (∀ x, Antitone (B x) ∧ ∀ n, x ∈ B x n) ∧
        ∀ U : Set X, (IsOpen U ↔ (∀ x ∈ U, ∃ n, B x n ⊆ U))) →
      (∀ F : Set (Set X), F.PairwiseDisjoint id →
        (∀ U ∈ F, IsOpen U ∧ U.Nonempty) → F.Countable) →
      Cardinal.mk X ≤ Cardinal.continuum) := by
  intro h
  exact large.not_ge (h Tower topology tower_t35 weak_base cellular)
