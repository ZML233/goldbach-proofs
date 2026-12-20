import Mathlib
import Conjectures.Cuts.Refute0e4504c8e14fd56ec2e362af

-- Open Problems in Topology II, Chapter 13, Problem 344.
-- The Formal Conjectures Authors, Apache-2.0.
-- Uses the Tychonoff counterexample by zhilizeng6648, commit 82ece6dcf.

theorem Conjectures.Cuts.Refute321e1172dcedf0b81c4dcaae : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → (∃ A B : Set X, A ∪ B = Set.univ ∧ (∀ N : (A) → Set (A), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (A), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ) ∧ (∀ N : (B) → Set (B), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (B), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) → (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  intro h
  apply Conjectures.Cuts.Refute0e4504c8e14fd56ec2e362af
  intro X t ht
  let _ := t
  let _ := ht
  exact h X t (by infer_instance)
