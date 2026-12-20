import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz48mSplice : by
  classical
  exact
    ∀ (n r s : ℕ) (B : Submodule ℚ (Fin n → ℚ)) (u v : Fin n → ℚ),
      let d := fun x y : Fin n → ℚ => (Finset.univ.filter (fun i => x i ≠ y i)).card
      ((∃ a ∈ B, ∃ b ∈ B, ∃ w : Fin n → ℚ, d (u+a) w ≤ r ∧ d (v+b) w ≤ s) ↔
        (∃ c ∈ B, d (u-v) c ≤ r+s)) := by
  classical
  intro n r s B u v
  let d := fun x y : Fin n → ℚ => (Finset.univ.filter (fun i => x i ≠ y i)).card
  change (∃ a ∈ B, ∃ b ∈ B, ∃ w : Fin n → ℚ, d (u+a) w ≤ r ∧ d (v+b) w ≤ s) ↔
    (∃ c ∈ B, d (u-v) c ≤ r+s)
  constructor
  · rintro ⟨a,ha,b,hb,w,hr,hs⟩
    refine ⟨b-a,B.sub_mem hb ha,?_⟩
    have hsub : (Finset.univ.filter (fun i : Fin n => (u-v) i ≠ (b-a) i)) ⊆
        (Finset.univ.filter (fun i : Fin n => (u+a) i ≠ w i)) ∪
        (Finset.univ.filter (fun i : Fin n => (v+b) i ≠ w i)) := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases h1 : (u+a) i = w i
      · right
        intro h2
        apply hne
        simp only [Pi.add_apply,Pi.sub_apply] at *
        linarith
      · exact Or.inl h1
    dsimp only [d] at *
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hr hs))
  · rintro ⟨c,hc,hdis⟩
    let D := Finset.univ.filter (fun i : Fin n => u i ≠ (v+c) i)
    have hD : D.card = d (u-v) c := by
      dsimp only [D,d]
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply,Pi.sub_apply]
      constructor <;> intro hne <;> intro heq <;> apply hne <;> linarith
    have hbound : D.card ≤ r+s := hD.trans_le hdis
    obtain ⟨S,hSD,hSc⟩ := Finset.exists_subset_card_eq (Nat.min_le_right r D.card)
    let w : Fin n → ℚ := fun i => if i ∈ S then (v+c) i else u i
    refine ⟨0,B.zero_mem,c,hc,w,?_,?_⟩
    · rw [add_zero]
      have heq : Finset.univ.filter (fun i => u i ≠ w i) = S := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        by_cases hi : i ∈ S
        · have hne := (Finset.mem_filter.mp (hSD hi)).2
          simpa [w,hi] using hne
        · simp [w,hi]
      dsimp only [d]
      rw [heq,hSc]
      exact Nat.min_le_left _ _
    · have heq : Finset.univ.filter (fun i => (v+c) i ≠ w i) = D \ S := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,D]
        by_cases hi : i ∈ S
        · simp [w,hi]
        · simp [w,hi,ne_comm]
      dsimp only [d]
      rw [heq,Finset.card_sdiff_of_subset hSD,hSc]
      omega
