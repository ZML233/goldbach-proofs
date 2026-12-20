import Mathlib
import ResearchSupport.Defs

private theorem dotResidueImage {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommMonoid γ] (S : Finset α) (U : Finset β) (f : α → β)
    (a : β → γ) (n : ℕ) (hsub : U ⊆ S.image f)
    (hU : U.card = n) (hS : S.card ≤ n) :
    U = S.image f ∧ Set.InjOn f (S : Set α) ∧
      (∑ x ∈ U, a x) = ∑ q ∈ S, a (f q) := by
  classical
  have h1 := Finset.card_le_card hsub
  have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
  have h3 : (S.image f).card = S.card := by omega
  have heq : U = S.image f := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hinj : Set.InjOn f (S : Set α) := Finset.card_image_iff.mp h3
  refine ⟨heq, hinj, ?_⟩
  rw [heq, Finset.sum_image hinj]


theorem Conjectures.Goldbach.Hpz37aResidue : by
  classical
  exact
    ∀ (Q U V W : Finset ℕ) (f g h : ℕ → ℕ) (n m : ℕ) (a b c : ℕ → ZMod m),
      2 ≤ m → U.card = n → V.card = n → W.card = n →
      (∀ q ∈ Q, a (f q) + b (g q) + c (h q) = 0) →
      (∑ x ∈ U, a x) + (∑ y ∈ V, b y) + (∑ z ∈ W, c z) ≠ 0 →
      ∀ S ⊆ Q, U ⊆ S.image f → V ⊆ S.image g → W ⊆ S.image h → n+1 ≤ S.card := by
  classical
  intro Q U V W f g h n m a b c _ hU hV hW hzero hne S hSQ hsU hsV hsW
  by_contra hn
  have hs : S.card ≤ n := by omega
  have ha := (dotResidueImage S U f a n hsU hU hs).2.2
  have hb := (dotResidueImage S V g b n hsV hV hs).2.2
  have hc := (dotResidueImage S W h c n hsW hW hs).2.2
  apply hne
  rw [ha, hb, hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun q hq => hzero q (hSQ hq))
