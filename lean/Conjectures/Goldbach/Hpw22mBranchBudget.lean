import Mathlib

theorem Conjectures.Goldbach.Hpw22mBranchBudget : (by
  classical
  exact
    ∀ (H : ℕ → ℕ → ℚ) (X : Finset ℕ),
      (∀ i ∈ X, ∀ j ∈ X, H i j = H j i) →
      ∀ c : ℕ → ℕ → ℚ,
      (∀ i ∈ X, ∀ j ∈ X, 0 ≤ c i j) →
      (∀ i ∈ X, ∀ j ∈ X, i ≠ j → (H i j)^2 ≤ c i j * c j i) →
      (∀ i ∈ X, c i i = 0) →
      ∀ (S : Finset ℕ) (k : ℕ) (t : ℕ → ℚ), S ⊆ X →
      (∀ i ∈ X, 0 ≤ t i) →
      (∀ i ∈ X, (∑ j ∈ S, c i j) + (∑ j ∈ X \ S, max (c i j - t i) 0) +
        ((if i ∈ S then k else k - 1 : ℕ) : ℚ) * t i ≤ H i i) →
      ∀ Y ⊆ X, S ⊆ Y → (Y \ S).card ≤ k →
      ∀ x : ℕ → ℚ, 0 ≤ ∑ i ∈ Y, ∑ j ∈ Y, x i * H i j * x j) := by
  classical
  intro H X hsym c hcn hcross hdiag S k t hSX htn hbudget Y hYX hSY hk x
  have hrow (i : ℕ) (hi : i ∈ Y) : ∑ j ∈ Y, c i j ≤ H i i := by
    let T := (Y \ S).erase i
    let m := if i ∈ S then k else k - 1
    have hT : T ⊆ Y \ S := Finset.erase_subset _ _
    have hTX : T ⊆ X \ S := by
      intro j hj
      obtain ⟨hy, hs⟩ := Finset.mem_sdiff.mp (hT hj)
      exact Finset.mem_sdiff.mpr ⟨hYX hy, hs⟩
    have hm : T.card ≤ m := by
      by_cases hs : i ∈ S
      · simpa [m, hs] using (Finset.card_le_card hT).trans hk
      · have hei : i ∈ Y \ S := Finset.mem_sdiff.mpr ⟨hi, hs⟩
        dsimp [T, m]
        rw [if_neg hs, Finset.card_erase_of_mem hei]
        exact Nat.sub_le_sub_right hk 1
    have he : (∑ j ∈ Y \ S, c i j) = ∑ j ∈ T, c i j := by
      by_cases hs : i ∈ S
      · have hn : i ∉ Y \ S := fun ht => (Finset.mem_sdiff.mp ht).2 hs
        simp [T, Finset.erase_eq_of_notMem hn]
      · have hei : i ∈ Y \ S := Finset.mem_sdiff.mpr ⟨hi, hs⟩
        exact by rw [← Finset.sum_erase_add (Y \ S) (c i) hei, hdiag i (hYX hi), add_zero]
    have hsplit : (∑ j ∈ Y \ S, c i j) + (∑ j ∈ S, c i j) = ∑ j ∈ Y, c i j :=
      Finset.sum_sdiff hSY
    have hmax : (∑ j ∈ T, max (c i j - t i) 0) ≤ ∑ j ∈ X \ S, max (c i j - t i) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hTX (fun j _ _ => le_max_right _ _)
    have hcnt : (T.card : ℚ) * t i ≤ (m : ℚ) * t i :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (htn i (hYX hi))
    have hb : (∑ j ∈ T, c i j) ≤ (∑ j ∈ T, max (c i j - t i) 0) + (T.card : ℚ) * t i := by
      calc
        (∑ j ∈ T, c i j) ≤ ∑ j ∈ T, (max (c i j - t i) 0 + t i) := by
          apply Finset.sum_le_sum
          intro j hj
          linarith only [le_max_left (c i j - t i) (0 : ℚ)]
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    have hh := hbudget i (hYX hi)
    change (∑ j ∈ S, c i j) + (∑ j ∈ X \ S, max (c i j - t i) 0) + (m : ℚ) * t i ≤ H i i at hh
    linarith only [hh, hmax, hcnt, hb, hsplit, he]
  let C := fun i j => c i j * (x i)^2
  let E := fun i j => if i = j then 0 else x i * H i j * x j
  have hpair (i : ℕ) (hi : i ∈ Y) (j : ℕ) (hj : j ∈ Y) : 0 ≤ C i j + C j i + 2 * E i j := by
    have ha : 0 ≤ C i j := mul_nonneg (hcn i (hYX hi) j (hYX hj)) (sq_nonneg _)
    have hb : 0 ≤ C j i := mul_nonneg (hcn j (hYX hj) i (hYX hi)) (sq_nonneg _)
    by_cases he : i = j
    · simpa [E, he] using add_nonneg ha hb
    have hsq : (E i j)^2 ≤ C i j * C j i := by
      calc
        (E i j)^2 = (H i j)^2 * ((x i)^2 * (x j)^2) := by simp only [E, if_neg he]; ring
        _ ≤ (c i j * c j i) * ((x i)^2 * (x j)^2) :=
          mul_le_mul_of_nonneg_right (hcross i (hYX hi) j (hYX hj) he)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = C i j * C j i := by dsimp [C]; ring
    by_contra! hn
    have h1 : 0 < -(C i j + C j i + 2 * E i j) := by linarith only [hn]
    have h2 : 0 < C i j + C j i - 2 * E i j := by linarith only [hn, ha, hb]
    nlinarith only [mul_pos h1 h2, sq_nonneg (C i j - C j i), hsq]
  have hs : 0 ≤ ∑ i ∈ Y, ∑ j ∈ Y, (C i j + C j i + 2 * E i j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hpair i hi j hj
  have hswap : (∑ i ∈ Y, ∑ j ∈ Y, C j i) = ∑ i ∈ Y, ∑ j ∈ Y, C i j := Finset.sum_comm
  have hoff : 0 ≤ (∑ i ∈ Y, ∑ j ∈ Y, C i j) + ∑ i ∈ Y, ∑ j ∈ Y, E i j := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hswap] at hs
    linarith only [hs]
  have hdiagBound : (∑ i ∈ Y, ∑ j ∈ Y, C i j) ≤ ∑ i ∈ Y, H i i * (x i)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    simpa only [C, Finset.sum_mul] using mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (x i))
  have hRowEq (i : ℕ) (hi : i ∈ Y) :
      (∑ j ∈ Y, x i * H i j * x j) = H i i * (x i)^2 + ∑ j ∈ Y, E i j := by
    have he (j : ℕ) : x i * H i j * x j = (if j = i then H i i * (x i)^2 else 0) + E i j := by
      by_cases hij : j = i
      · subst j
        simp only [E, if_true, add_zero]
        ring
      · simp [E, hij, Ne.symm hij]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp [hi]
  calc
    0 ≤ (∑ i ∈ Y, H i i * (x i)^2) + ∑ i ∈ Y, ∑ j ∈ Y, E i j := by
      linarith only [hoff, hdiagBound]
    _ = _ := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => (hRowEq i hi).symm

