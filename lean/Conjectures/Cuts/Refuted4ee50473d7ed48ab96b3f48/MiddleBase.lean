import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace Drift.Middle
open Finset

/-- Surviving a single choice of the residues of the middle primes. -/
def Clear (t : ℕ) (v : ℕ → ℕ) (A : Finset ℕ) : Prop :=
  ∀ z ∈ A, ∀ q : ℕ, q.Prime → t^100 < q → q ≤ 2^(t^2)*t^10 → (v q + z) % q ≠ 0

open scoped Classical in
noncomputable def kept (t : ℕ) (v : ℕ → ℕ) (P : Finset ℕ) (T : ℕ → Finset ℕ) :=
  P.filter (fun p => Clear t v (T p))

theorem mem_kept {t p : ℕ} {v : ℕ → ℕ} {P : Finset ℕ} {T : ℕ → Finset ℕ} :
    p ∈ kept t v P T ↔ p ∈ P ∧ Clear t v (T p) := by
  classical
  exact mem_filter

/-- A single residue vector works for all lists simultaneously. -/
def Supply (t : ℕ) : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ → ℕ) (P : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℕ),
    S.card ≤ 2^(t^2)*t^5 →
    (∀ y ∈ S, P y ⊆ Ioc (a y) (a y + 2^(t^2))) →
    (∀ y ∈ S, 2^(t^2) / t^6 ≤ (P y).card) →
    (∀ y ∈ S, ∀ p ∈ P y, p + 20 ≤ y) →
    (∀ y ∈ S, ∀ p ∈ P y, (T y p).card ≤ 7) →
    (∀ y ∈ S, ∀ p ∈ P y, ∀ z ∈ T y p, ∃ u ∈ Icc 2 20,
      z = y + p - 11 + u ∨ z = y - p - 11 + u) →
    ∃ v : ℕ → ℕ, ∀ y ∈ S, 2^(t^2) / t^40 ≤ (kept t v (P y) (T y)).card

end Drift.Middle
