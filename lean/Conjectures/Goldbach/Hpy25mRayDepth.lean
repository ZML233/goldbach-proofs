import Mathlib

theorem Conjectures.Goldbach.Hpy25mRayDepth : (by
  classical
  exact
    ∀ (n N : ℕ) (D : ℕ → Fin n → ℚ) (M δ : ℚ),
      0 < M → 0 < δ → (∀ t ≤ N, ∀ i, 0 < D t i) →
      (∀ i, D 0 i ≤ M) → (∀ i, δ ≤ D N i) →
      (∀ t < N, ∃ i j : Fin n, i ≠ j ∧
        1 / D t i + 1 / D t j ≤ 1 / D (t+1) i ∧
        ∀ k, k ≠ i → D (t+1) k = D t k) →
      ((N : ℚ) + (n : ℚ)) * δ ≤ (n : ℚ) * M) := by
  classical
  intro n N D M δ hM hδ hPos hInit hEnd hStep
  let P (t : ℕ) : ℚ := ∑ i, 1 / D t i
  have copies (d : ℚ) : (∑ _i : Fin n, 1 / d) = (n : ℚ)/d := by
    simp [div_eq_mul_inv, nsmul_eq_mul]
  have clock (t : ℕ) (ht : t ≤ N) :
      (∀ i, D t i ≤ M) ∧ ((t : ℚ)+(n : ℚ))/M ≤ P t := by
    induction t with
    | zero =>
      refine ⟨hInit,?_⟩
      rw [Nat.cast_zero,zero_add,← copies M]
      exact Finset.sum_le_sum (fun i _ => one_div_le_one_div_of_le (hPos 0 ht i) (hInit i))
    | succ t ih =>
      have ht' : t ≤ N := by omega
      obtain ⟨hBound,hClock⟩ := ih ht'
      obtain ⟨i,j,_,hGrow,hFixed⟩ := hStep t (by omega)
      have hjNon : 0 ≤ 1/D t j := one_div_nonneg.mpr (hPos t ht' j).le
      have hRecip : 1/D t i ≤ 1/D (t+1) i := (le_add_of_nonneg_right hjNon).trans hGrow
      have hDown : D (t+1) i ≤ D t i := le_of_one_div_le_one_div (hPos t ht' i) hRecip
      constructor
      · intro k
        by_cases hki : k=i
        · subst k
          exact hDown.trans (hBound i)
        · rw [hFixed k hki]
          exact hBound k
      · have hRest : (∑ l ∈ (Finset.univ : Finset (Fin n)).erase i, 1/D (t+1) l) =
            ∑ l ∈ (Finset.univ : Finset (Fin n)).erase i, 1/D t l := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [hFixed l (Finset.mem_erase.mp hl).1]
        have hSplit (v : ℕ) : P v =
            1/D v i + ∑ l ∈ (Finset.univ : Finset (Fin n)).erase i, 1/D v l :=
          (Finset.add_sum_erase _ (fun l => 1/D v l) (Finset.mem_univ i)).symm
        have hjMin : 1/M ≤ 1/D t j := one_div_le_one_div_of_le (hPos t ht' j) (hBound j)
        have hIncrease : P t + 1/M ≤ P (t+1) := by
          rw [hSplit t,hSplit (t+1),hRest]
          linarith only [hGrow,hjMin]
        have hRewrite : ((t.succ : ℕ) + (n : ℚ))/M = ((t : ℚ)+(n : ℚ))/M + 1/M := by
          push_cast
          ring
        rw [hRewrite]
        exact (add_le_add hClock (show 1/M ≤ 1/M by rfl)).trans hIncrease
  have hUpper : P N ≤ (n : ℚ)/δ := by
    rw [← copies δ]
    exact Finset.sum_le_sum (fun i _ => one_div_le_one_div_of_le hδ (hEnd i))
  exact (div_le_div_iff₀ hM hδ).mp ((clock N le_rfl).2.trans hUpper)
