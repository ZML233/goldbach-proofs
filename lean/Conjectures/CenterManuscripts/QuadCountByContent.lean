import Mathlib

theorem Conjectures.CenterManuscripts.QuadCountByContent : (by
  classical
  exact ∀ (X : Type) [Fintype X] (m : ℕ) (δ : X → ℕ), 0 < m → (∀ x, δ x ∣ m) → Fintype.card X = ∑ d ∈ m.divisors, (Finset.univ.filter (fun x => δ x = m/d)).card) := by
  intro X _ m δ hm hδ
  have h1 : ∑ d ∈ m.divisors, (Finset.univ.filter (fun x => δ x = m / d)).card = ∑ d ∈ m.divisors, (Finset.univ.filter (fun x => δ x = d)).card :=
    Nat.sum_div_divisors m (fun d => (Finset.univ.filter (fun x => δ x = d)).card)
  rw [h1, ← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise (fun x _ => Nat.mem_divisors.mpr ⟨hδ x, hm.ne'⟩)
