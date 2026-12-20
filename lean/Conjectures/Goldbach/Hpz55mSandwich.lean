import Mathlib

theorem Conjectures.Goldbach.Hpz55mSandwich : (by
  classical
  exact
    ∀ (n U : ℕ) (w : ℕ → ℕ), 0 < n →
      (∀ i < n, w i ≤ U) → (∀ i j, i ≤ j → j < n → w i ≤ w j) →
      let T := ∑ i ∈ Finset.range n, w i
      ∀ k ≤ n, T - (n-k)*U ≤ (∑ i ∈ Finset.range k, w i) ∧
        (∑ i ∈ Finset.range k, w i) ≤ k*(T/n) + (k - (n - Nat.mod T n))) := by
  classical
  intro n U w hn hU hmono
  dsimp only
  intro k hk
  let T : ℕ := ∑ i ∈ Finset.range n, w i
  let A : ℕ := ∑ i ∈ Finset.range k, w i
  let B : ℕ := ∑ i ∈ Finset.Ico k n, w i
  have hsplit : A + B = T := by
    dsimp [A, B, T]
    exact Finset.sum_range_add_sum_Ico w hk
  have hBle : B ≤ (n - k) * U := by
    have h1 : B ≤ ∑ i ∈ Finset.Ico k n, U := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact hU i (Finset.mem_Ico.mp hi).2
    have h2 : (∑ i ∈ Finset.Ico k n, U) = (n - k) * U := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [Finset.sum_const]
    omega
  have hlow : T - (n - k) * U ≤ A := by
    let Q : ℕ := (n - k) * U
    omega
  refine ⟨hlow, ?_⟩
  let v : ℕ := T / n
  let r : ℕ := Nat.mod T n
  have hTdiv : n * v + r = T := by
    dsimp [v, r]
    exact Nat.div_add_mod T n
  have hrlt : r < n := by
    dsimp [r]
    exact Nat.mod_lt T hn
  by_contra hle
  have hlt : k * v + (k - (n - r)) < A := not_le.mp hle
  have hkvlt : k * v < A := by omega
  have hex : ∃ i, i < k ∧ v < w i := by
    by_contra hno
    push Not at hno
    have hsum : A ≤ k * v := by
      dsimp [A]
      calc
        (∑ i ∈ Finset.range k, w i) ≤ ∑ i ∈ Finset.range k, v := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hno i (Finset.mem_range.mp hi)
        _ = k * v := by
          simp [Finset.sum_const]
    omega
  rcases hex with ⟨i0, hi0k, hi0v⟩
  have hi0n : i0 < n := by omega
  have hsuffix_ge : (n - k) * (v + 1) ≤ B := by
    have hB' : B = ∑ j ∈ Finset.range (n - k), w (k + j) := by
      dsimp [B]
      rw [Finset.sum_Ico_eq_sum_range]
    rw [hB']
    have hconst : (n - k) * (v + 1) =
        ∑ j ∈ Finset.range (n - k), (v + 1) := by
      simp [Finset.sum_const]
    rw [hconst]
    refine Finset.sum_le_sum ?_
    intro j hj
    have hjn : j < n - k := Finset.mem_range.mp hj
    have hkj : k + j < n := by omega
    have hle' : w i0 ≤ w (k + j) := hmono i0 (k + j) (by omega) hkj
    omega
  by_cases hkcase : k ≤ n - r
  · have hm0 : k - (n - r) = 0 := Nat.sub_eq_zero_of_le hkcase
    have hAgt : k * v + 1 ≤ A := by omega
    have hTlow : n * v + (n - k) + 1 ≤ T := by
      have hkadd : k + (n - k) = n := by omega
      calc
        n * v + (n - k) + 1 =
            (k * v + 1) + (n - k) * (v + 1) := by
              calc
                n * v + (n - k) + 1 = ((k + (n - k)) * v) + (n - k) + 1 := by
                  rw [hkadd]
                _ = (k * v + 1) + (n - k) * (v + 1) := by ring
        _ ≤ A + B := Nat.add_le_add hAgt hsuffix_ge
        _ = T := hsplit
    have hrge : n - k + 1 ≤ r := by omega
    omega
  · have hkgt : n - r < k := by omega
    let m : ℕ := k - (n - r)
    have hAgt : k * v + m + 1 ≤ A := by dsimp [m]; omega
    have hTlow : n * v + (n - k) + m + 1 ≤ T := by
      have hkadd : k + (n - k) = n := by omega
      calc
        n * v + (n - k) + m + 1 =
            (k * v + m + 1) + (n - k) * (v + 1) := by
              calc
                n * v + (n - k) + m + 1 =
                    ((k + (n - k)) * v) + (n - k) + m + 1 := by
                  rw [hkadd]
                _ = (k * v + m + 1) + (n - k) * (v + 1) := by ring
        _ ≤ A + B := Nat.add_le_add hAgt hsuffix_ge
        _ = T := hsplit
    have hsumr : (n - k) + m + 1 = r + 1 := by
      dsimp [m]
      omega
    omega