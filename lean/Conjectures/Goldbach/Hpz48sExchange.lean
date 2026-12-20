import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Hpz48sExchange : (by
  classical
  exact
    ∀ (S A B : Finset ℕ) (f g : ℕ → ℤ) (e : ℕ) (x : ℕ),
      A ⊆ S → B ⊆ S → A.card = B.card →
      (∀ i ∈ A, ∀ j ∈ S \ A, f i ≤ f j) →
      (∀ i ∈ B, ∀ j ∈ S \ B, g i ≤ g j) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → f i - f j ≤ g i - g j + e) →
      x ∈ A → x ∉ B →
      (A.filter (· < x)).card < (B.filter (· < x)).card →
      ∃ y ∈ B \ A, y < x ∧ g y ≤ g x ∧ g x ≤ g y + e) := by
  classical
  intro S A B f g e x hAS hBS _hcard hf hg hdiff hxA hxB hlt
  have hnot : ¬ B.filter (· < x) ⊆ A.filter (· < x) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨y, hyBf, hyAf⟩ := Finset.not_subset.mp hnot
  rcases Finset.mem_filter.mp hyBf with ⟨hyB, hyx⟩
  have hyA : y ∉ A := fun h => hyAf (Finset.mem_filter.mpr ⟨h, hyx⟩)
  have hyS : y ∈ S := hBS hyB
  have hxS : x ∈ S := hAS hxA
  have hgyx : g y ≤ g x := hg y hyB x (Finset.mem_sdiff.mpr ⟨hxS, hxB⟩)
  have hfxy : f x ≤ f y := hf x hxA y (Finset.mem_sdiff.mpr ⟨hyS, hyA⟩)
  have hfg : f y - f x ≤ g y - g x + (e : ℤ) := hdiff y hyS x hxS hyx
  refine ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩, hyx, hgyx, ?_⟩
  omega
