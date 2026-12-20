import Mathlib

theorem Conjectures.Goldbach.Hpz46mCuts : (by
  classical
  exact
    ∀ (n K : ℕ) (f g : Fin n → ℕ), Monotone f → Monotone g →
      (∀ i, f i < K ∧ g i < K) →
      (∑ j ∈ Finset.range K, Nat.dist
        (Finset.univ.filter (fun i => f i < j)).card
        (Finset.univ.filter (fun i => g i < j)).card) =
        ∑ i, Nat.dist (f i) (g i)) := by
  classical
  intro n K f g hf hg hK
  let c (x j : ℕ) : ℕ := if x < j then 1 else 0
  have distSum {α : Type} (S : Finset α) (u v : α → ℕ)
      (h : (∀ i, u i ≤ v i) ∨ (∀ i, v i ≤ u i)) :
      Nat.dist (∑ i ∈ S, u i) (∑ i ∈ S, v i) = ∑ i ∈ S, Nat.dist (u i) (v i) := by
    rcases h with h | h
    · rw [Nat.dist_eq_sub_of_le (Finset.sum_le_sum (fun i _ => h i)),
          ← Finset.sum_tsub_distrib S (fun i _ => h i)]
      exact Finset.sum_congr rfl fun i _ => (Nat.dist_eq_sub_of_le (h i)).symm
    · rw [Nat.dist_eq_sub_of_le_right (Finset.sum_le_sum (fun i _ => h i)),
          ← Finset.sum_tsub_distrib S (fun i _ => h i)]
      exact Finset.sum_congr rfl fun i _ => (Nat.dist_eq_sub_of_le_right (h i)).symm
  have rows (a : Fin n → ℕ) (j : ℕ) :
      (Finset.univ.filter (fun i => a i < j)).card = ∑ i, c (a i) j := by
    unfold c
    rw [← Finset.sum_filter]
    simp
  have cols (x : ℕ) : (∑ j ∈ Finset.range K, c x j) = K - (x+1) := by
    have h : (Finset.range K).filter (fun j => x < j) = Finset.Ico (x+1) K := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    unfold c
    rw [← Finset.sum_filter,h]
    simp
  have nested (j : ℕ) :
      (∀ i, c (f i) j ≤ c (g i) j) ∨ (∀ i, c (g i) j ≤ c (f i) j) := by
    by_cases h : ∀ i, c (f i) j ≤ c (g i) j
    · exact Or.inl h
    right
    obtain ⟨t,ht⟩ := not_forall.mp h
    intro i
    rcases le_total i t with hi | hi
    · have := hf hi
      unfold c at ht ⊢
      split_ifs at ht ⊢ <;> omega
    · have := hg hi
      unfold c at ht ⊢
      split_ifs at ht ⊢ <;> omega
  calc
    _ = ∑ j ∈ Finset.range K, ∑ i, Nat.dist (c (f i) j) (c (g i) j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rows f,rows g]
      exact distSum Finset.univ (fun i => c (f i) j) (fun i => c (g i) j) (nested j)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : (∀ j, c (f i) j ≤ c (g i) j) ∨ (∀ j, c (g i) j ≤ c (f i) j) := by
        rcases le_total (g i) (f i) with l | l
        · left; intro j; unfold c; split_ifs <;> omega
        · right; intro j; unfold c; split_ifs <;> omega
      rw [← distSum (Finset.range K) (c (f i)) (c (g i)) h,cols,cols]
      have := hK i
      unfold Nat.dist
      omega
