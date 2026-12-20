import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union

namespace Drift.Matching

/-- Choose a nonempty set of active sources with distinct labels.
Each chosen label activates all its targets and avoids its forbidden sources. -/
def Supply (t : ℕ) : Prop :=
  let W : ℕ := 2^(t^2)
  ∀ (S : Finset ℕ) (z : ℕ) (C : ℕ → Finset ℕ) (T F : ℕ → ℕ → Finset ℕ),
    z ∈ S → S.card ≤ W*t^5 →
    (∀ y ∈ S, W / t^40 ≤ (C y).card ∧ (C y).card ≤ W) →
    (∀ y ∈ S, ∀ p ∈ C y, T y p ⊆ S ∧ (T y p).card ≤ 7 ∧ y ∉ T y p ∧
      (F y p).card ≤ t^5 ∧ Disjoint (insert y (T y p)) (F y p)) →
    (∀ y ∈ S, ∀ q, ((C y).filter fun p => q ∈ T y p ∪ F y p).card ≤ 100) →
    (∀ p q, (S.filter fun y => p ∈ C y ∧ q ∈ T y p).card ≤ 100) →
    ∃ A : Finset ℕ, ∃ f : ℕ → ℕ, A ⊆ S ∧ z ∈ A ∧ Set.InjOn f ↑A ∧
      ∀ y ∈ A, f y ∈ C y ∧ T y (f y) ⊆ A ∧ Disjoint A (F y (f y))

end Drift.Matching
