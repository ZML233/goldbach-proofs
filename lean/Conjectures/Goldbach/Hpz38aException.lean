import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz38aException : (by
  classical
  exact
    ∀ (Q U V W S : Finset ℕ) (f g h : ℕ → ℕ) (n m : ℕ)
        (a b c : ℕ → ℤ) (u v w : ℕ → ZMod m) (B r : ℤ),
      U.card = n → V.card = n → W.card = n → 2 ≤ m → 0 < r →
      let d := fun i => a (f i) + b (g i) + c (h i)
      let z := fun i => u (f i) + v (g i) + w (h i)
      (∀ i ∈ Q, 0 ≤ d i ∧ (z i ≠ 0 → r ≤ d i)) →
      (∑ i ∈ U, a i) + (∑ i ∈ V, b i) + (∑ i ∈ W, c i) = B →
      S ⊆ Q → S.card ≤ n → U ⊆ S.image f → V ⊆ S.image g → W ⊆ S.image h →
      ∃ E ⊆ S, (∀ i ∈ E, z i ≠ 0) ∧ (E.card : ℤ)*r ≤ B ∧
        (∑ i ∈ E, z i) = (∑ i ∈ U, u i) + (∑ i ∈ V, v i) + (∑ i ∈ W, w i)) := by
  classical
  intro Q U V W S f g h n m a b c u v w B r hu hv hw _ _ d z hd hb hs hn hf hg hh
  have pull {M : Type} [AddCommMonoid M] (X : Finset ℕ) (p : ℕ → ℕ)
      (hx : X.card = n) (he : X ⊆ S.image p) (F : ℕ → M) :
      ∑ i ∈ S, F (p i) = ∑ i ∈ X, F i := by
    have ha := card_le_card he
    have hz : (S.image p).card ≤ S.card := card_image_le
    have eq := eq_of_subset_of_card_le he (by omega)
    rw [eq,sum_image (card_image_iff.mp (by omega : (S.image p).card = S.card))]
  let E := S.filter (fun i => z i ≠ 0)
  refine ⟨E,filter_subset _ _,fun i hi => (mem_filter.mp hi).2,?_,?_⟩
  · have he : ∑ i ∈ S, d i = B := by
      unfold d
      rw [sum_add_distrib,sum_add_distrib,pull U f hu hf a,pull V g hv hg b,pull W h hw hh c,hb]
    have hl : ∑ _i ∈ E, r ≤ ∑ i ∈ E, d i :=
      sum_le_sum (fun i hi => (hd i (hs (mem_filter.mp hi).1)).2 (mem_filter.mp hi).2)
    rw [sum_const,nsmul_eq_mul] at hl
    exact hl.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => (hd i (hs hi)).1)).trans_eq he)
  · have he : ∑ i ∈ E, z i = ∑ i ∈ S, z i := by
      exact sum_subset (filter_subset _ _) (fun i hi hn =>
        Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hi,he⟩))
    rw [he]
    unfold z
    rw [sum_add_distrib,sum_add_distrib,pull U f hu hf u,pull V g hv hg v,pull W h hw hh w]
