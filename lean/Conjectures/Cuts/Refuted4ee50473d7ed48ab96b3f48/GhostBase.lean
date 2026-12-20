import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.FinishBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingBase

namespace Drift

/-- The final outward steps are allowed to leave the selected source bands.
Only destinations lying in the original source set must be activated. -/
def Selectable (t : ℕ) : Prop :=
  let W := 2^(t^2)
  let M := 2^(256*t^2)
  ∀ (S : Finset ℕ) (z : ℕ) (C : ℕ → Finset ℕ),
    z ∈ S → S.card ≤ W*t^5 →
    (∀ y ∈ S, y ≤ M^2) →
    (∃ B : Finset ℕ, B.card ≤ t^5 ∧ ∀ y ∈ S, ∃ a ∈ B, a ≤ y ∧ y ≤ a+100*W) →
    (∀ y ∈ S, W / t^40 ≤ (C y).card ∧ (C y).card ≤ W) →
    (∀ y ∈ S, ∀ p ∈ C y, p.Prime ∧ M/2 ≤ p ∧ p+20 ≤ y) →
    ∃ (A : Finset ℕ) (f : ℕ → ℕ), A ⊆ S ∧ z ∈ A ∧ Set.InjOn f ↑A ∧
      (∀ y ∈ A, f y ∈ C y ∧ Out y (f y) ∩ S ⊆ A) ∧
      (∀ y ∈ A, ∀ w ∈ A, y ≠ w → ¬ y ≡ w [MOD f y])

end Drift
