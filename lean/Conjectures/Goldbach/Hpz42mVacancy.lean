import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

open Finset

theorem Conjectures.Goldbach.Hpz42mVacancy : (by
  classical
  exact
    ∀ (V F : Finset ℕ) (s : ℕ → Finset ℕ) (b p : ℕ → ℕ)
        (D : Finset ℕ → ℤ),
      let h := fun (A U : Finset ℕ) =>
        ((F.filter (fun e => s e ⊆ U)).card : ℤ) - (∑ i ∈ U, (b i : ℤ)) -
          ((A.filter (fun j => p j ∈ U)).card : ℤ)
      (∀ A, (∃ U : Finset ℕ, U ⊆ V ∧ D A = h A U) ∧
        (∀ U : Finset ℕ, U ⊆ V → h A U ≤ D A)) →
      ∀ A B, D A + D B ≤ D (A ∪ B) + D (A ∩ B)) := by
  classical
  intro V F s b p D h opt A B
  obtain ⟨X,hX,eX⟩ := (opt A).1
  obtain ⟨Y,hY,eY⟩ := (opt B).1
  rw [eX,eY]
  refine le_trans ?_ (add_le_add ((opt (A ∪ B)).2 (X ∩ Y)
    ((inter_subset_left).trans hX)) ((opt (A ∩ B)).2 (X ∪ Y) (union_subset hX hY)))
  let C := fun U : Finset ℕ => F.filter (fun e => s e ⊆ U)
  let P := fun (G U : Finset ℕ) => G.filter (fun j => p j ∈ U)
  have hc : (C X).card + (C Y).card ≤ (C (X ∪ Y)).card + (C (X ∩ Y)).card := by
    rw [← card_union_add_card_inter]
    apply Nat.add_le_add <;> apply card_le_card <;> intro i hi
    · simp only [C, mem_union, mem_filter] at hi ⊢
      rcases hi with ⟨hf,hs⟩ | ⟨hf,hs⟩
      · exact ⟨hf, fun _ hj => mem_union_left _ (hs hj)⟩
      · exact ⟨hf, fun _ hj => mem_union_right _ (hs hj)⟩
    · simp only [C, mem_inter, mem_filter] at hi ⊢
      exact ⟨hi.1.1, fun _ hj => mem_inter.mpr ⟨hi.1.2 hj,hi.2.2 hj⟩⟩
  have hp : (P (A ∪ B) (X ∩ Y)).card + (P (A ∩ B) (X ∪ Y)).card ≤
      (P A X).card + (P B Y).card := by
    rw [← card_union_add_card_inter, ← card_union_add_card_inter (P A X)]
    apply Nat.add_le_add <;> apply card_le_card <;> intro i hi <;>
      simp only [P,mem_filter,mem_union,mem_inter] at hi ⊢ <;> grind only
  have hb := sum_union_inter (s₁ := X) (s₂ := Y) (f := fun i => (b i : ℤ))
  dsimp only [h]
  dsimp only [C] at hc
  dsimp only [P] at hp
  omega
