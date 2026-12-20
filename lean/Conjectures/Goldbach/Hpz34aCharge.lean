import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz34aCharge : (by
  classical
  exact
    ∀ (F G : Finset (Finset ℕ)) (H : Finset ℕ) (w : ℕ → ℕ) (c a b : ℕ),
      0 < c → (∀ i ∈ H, w i ≤ c) →
      (∀ X ∈ F, ∀ Y ∈ G, X ∩ Y ⊆ H) →
      (∀ X ∈ F, a ≤ ∑ i ∈ X, if i ∈ H then w i else c) →
      (∀ Y ∈ G, b ≤ ∑ i ∈ Y, if i ∈ H then c - w i else c) →
      ∀ X ∈ F, ∀ Y ∈ G, a + b ≤ (X ∪ Y).card * c) := by
  classical
  intro F G H w c a b hc hw hsub ha hb X hX Y hY
  let f : ℕ → ℕ := fun i => if i ∈ H then w i else c
  let g : ℕ → ℕ := fun i => if i ∈ H then c - w i else c
  have ha' : a ≤ ∑ i ∈ X, f i := by simpa [f] using ha X hX
  have hb' : b ≤ ∑ i ∈ Y, g i := by simpa [g] using hb Y hY
  have hA : (∑ i ∈ X \ Y, f i) ≤ (X \ Y).card * c := by
    calc
      (∑ i ∈ X \ Y, f i) ≤ ∑ _i ∈ X \ Y, c := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [f]
        split_ifs with hiH
        · exact hw i hiH
        · exact le_rfl
      _ = (X \ Y).card * c := by simp [Finset.sum_const]
  have hB : (∑ i ∈ Y \ X, g i) ≤ (Y \ X).card * c := by
    calc
      (∑ i ∈ Y \ X, g i) ≤ ∑ _i ∈ Y \ X, c := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [g]
        split_ifs with hiH
        · exact Nat.sub_le c (w i)
        · exact le_rfl
      _ = (Y \ X).card * c := by simp [Finset.sum_const]
  have hI :
      (∑ i ∈ X ∩ Y, f i) + (∑ i ∈ X ∩ Y, g i) =
        (X ∩ Y).card * c := by
    rw [← Finset.sum_add_distrib]
    have hpoint : ∀ i ∈ X ∩ Y, f i + g i = c := by
      intro i hi
      have hiH : i ∈ H := hsub X hX Y hY hi
      dsimp [f, g]
      rw [if_pos hiH, if_pos hiH]
      exact Nat.add_sub_of_le (hw i hiH)
    calc
      (∑ i ∈ X ∩ Y, (f i + g i)) = ∑ _i ∈ X ∩ Y, c :=
        Finset.sum_congr rfl hpoint
      _ = (X ∩ Y).card * c := by simp [Finset.sum_const]
  have hXsplit :
      (∑ i ∈ X, f i) = (∑ i ∈ X \ Y, f i) + (∑ i ∈ X ∩ Y, f i) := by
    have h := Finset.sum_sdiff (s₁ := X ∩ Y) (s₂ := X) (f := f)
      Finset.inter_subset_left
    have hxe : X \ (X ∩ Y) = X \ Y := by
      ext i
      simp
    rw [hxe] at h
    exact h.symm
  have hYsplit :
      (∑ i ∈ Y, g i) = (∑ i ∈ Y \ X, g i) + (∑ i ∈ Y ∩ X, g i) := by
    have h := Finset.sum_sdiff (s₁ := Y ∩ X) (s₂ := Y) (f := g)
      Finset.inter_subset_left
    have hye : Y \ (Y ∩ X) = Y \ X := by
      ext i
      simp [and_assoc]
    rw [hye] at h
    exact h.symm
  have hinter_comm : Y ∩ X = X ∩ Y := Finset.inter_comm Y X
  have hS :
      (∑ i ∈ X, f i) + (∑ i ∈ Y, g i) ≤
        ((X \ Y).card + (Y \ X).card + (X ∩ Y).card) * c := by
    rw [hXsplit, hYsplit, hinter_comm]
    calc
      ((∑ i ∈ X \ Y, f i) + (∑ i ∈ X ∩ Y, f i)) +
          ((∑ i ∈ Y \ X, g i) + (∑ i ∈ X ∩ Y, g i)) =
          (∑ i ∈ X \ Y, f i) + (∑ i ∈ Y \ X, g i) +
            ((∑ i ∈ X ∩ Y, f i) + (∑ i ∈ X ∩ Y, g i)) := by ring
      _ ≤ (X \ Y).card * c + (Y \ X).card * c +
            (X ∩ Y).card * c := by
        exact add_le_add (add_le_add hA hB) (le_of_eq hI)
      _ = ((X \ Y).card + (Y \ X).card + (X ∩ Y).card) * c := by ring
  have hcard :
      (X ∪ Y).card = (X \ Y).card + (Y \ X).card + (X ∩ Y).card := by
    have hcu := Finset.card_union_add_card_inter X Y
    have hxe : X \ (X ∩ Y) = X \ Y := by
      ext i
      simp
    have hye : Y \ (Y ∩ X) = Y \ X := by
      ext i
      simp [and_assoc]
    have hxcard : (X \ Y).card = X.card - (X ∩ Y).card := by
      rw [← hxe]
      exact Finset.card_sdiff_of_subset Finset.inter_subset_left
    have hycard : (Y \ X).card = Y.card - (X ∩ Y).card := by
      rw [← hye, Finset.inter_comm X Y]
      exact Finset.card_sdiff_of_subset Finset.inter_subset_left
    have hIx : (X ∩ Y).card ≤ X.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hIy : (X ∩ Y).card ≤ Y.card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [hxcard, hycard]
    omega
  rw [hcard]
  exact le_trans (add_le_add ha' hb') hS
