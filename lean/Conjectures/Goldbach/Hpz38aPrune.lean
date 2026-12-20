import Mathlib

theorem Conjectures.Goldbach.Hpz38aPrune : (by
  classical
  exact
    ∀ (Q U V W S : Finset ℕ) (f g h : ℕ → ℕ) (n : ℕ),
      U.card = n → V.card = n → W.card = n →
      let bad := Q.filter (fun x : ℕ => ∃ a b c : ℕ → ℤ,
        (∀ y ∈ Q, 0 ≤ a (f y) + b (g y) + c (h y)) ∧
        (∑ i ∈ U, a i) + (∑ i ∈ V, b i) + (∑ i ∈ W, c i) = 0 ∧
        0 < a (f x) + b (g x) + c (h x))
      S ⊆ Q → S.card ≤ n → U ⊆ S.image f → V ⊆ S.image g → W ⊆ S.image h →
      Disjoint S bad) := by
  classical
  intro Q U V W S f g h n hU hV hW bad hS hd hu hv hw
  have aux {α : Type} [AddCommMonoid α] (A : Finset ℕ) (j : ℕ → ℕ) (z : ℕ → α)
      (ha : A.card = n) (hs : A ⊆ S.image j) :
      (∑ x ∈ A, z x) = ∑ t ∈ S, z (j t) := by
    have h₁ := Finset.card_le_card hs
    have h₂ : (S.image j).card ≤ S.card := Finset.card_image_le
    have eq := Finset.eq_of_subset_of_card_le hs (by omega)
    have inj : Set.InjOn j ↑S := Finset.card_image_iff.mp (by omega)
    rw [eq,Finset.sum_image inj]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨_,a,b,c,hn,hs,hp⟩ := Finset.mem_filter.mp hx'
  rw [aux U f a hU hu,aux V g b hV hv,aux W h c hW hw,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hs
  have le := Finset.single_le_sum (s := S)
    (f := fun y => a (f y) + b (g y) + c (h y)) (fun y hy => hn y (hS hy)) hx
  exact (ne_of_gt (lt_of_lt_of_le hp le)) hs
