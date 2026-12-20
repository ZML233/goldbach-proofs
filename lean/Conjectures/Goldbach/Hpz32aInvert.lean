import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz32aInvert : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (k r : ℕ), (∀ X ∈ F, X.card ≤ k) →
      (((F ×ˢ F).filter (fun z => (z.1 ∩ z.2).card = r)).card : ℤ) =
        ∑ d ∈ Finset.Icc r k, (-1 : ℤ)^(d-r) * (Nat.choose d r : ℤ) *
          (∑ X ∈ F, ∑ Y ∈ F, ((X ∩ Y).card.choose d : ℤ))) := by
  classical
  intro F k r hF
  have hterm : ∀ n : ℕ, n ≤ k →
      (∑ d ∈ Finset.Icc r k,
        (-1 : ℤ)^(d-r) * (Nat.choose d r : ℤ) * (Nat.choose n d : ℤ)) =
        (if n = r then (1 : ℤ) else 0) := by
    intro n hn
    by_cases hrn : r ≤ n
    · have hIcc : (∑ d ∈ Finset.Icc r k,
          (-1 : ℤ)^(d-r) * (Nat.choose d r : ℤ) * (Nat.choose n d : ℤ)) =
          ∑ d ∈ Finset.Icc r n,
          (-1 : ℤ)^(d-r) * (Nat.choose d r : ℤ) * (Nat.choose n d : ℤ) := by
        symm
        apply Finset.sum_subset
        · intro d hd
          simp only [Finset.mem_Icc] at hd ⊢
          exact ⟨hd.1, le_trans hd.2 hn⟩
        · intro d hd hdn
          simp only [Finset.mem_Icc] at hd hdn
          have hnd : n < d := by
            by_contra h
            apply hdn
            exact ⟨hd.1, le_of_not_gt h⟩
          rw [Nat.choose_eq_zero_of_lt hnd]
          simp
      rw [hIcc]
      have hIccIco : Finset.Icc r n = Finset.Ico r (n + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hIccIco, Finset.sum_Ico_eq_sum_range]
      have hrange : n + 1 - r = n - r + 1 := by omega
      rw [hrange]
      have hcongr : ∀ j ∈ Finset.range (n - r + 1),
          (-1 : ℤ)^(r + j - r) * (Nat.choose (r + j) r : ℤ) *
              (Nat.choose n (r + j) : ℤ) =
            (Nat.choose n r : ℤ) * ((-1 : ℤ)^j * (Nat.choose (n - r) j : ℤ)) := by
        intro j hj
        have hjr : r + j - r = j := by omega
        have hrd : r ≤ r + j := by omega
        have hchoose := Nat.choose_mul (n := n) (k := r + j) (s := r) hrd
        rw [hjr] at hchoose
        have hchoose' : (r + j).choose r * n.choose (r + j) =
            n.choose r * (n - r).choose j := by
          rw [mul_comm]
          exact hchoose
        have hcast : (Nat.choose (r + j) r : ℤ) * (Nat.choose n (r + j) : ℤ) =
            (Nat.choose n r : ℤ) * (Nat.choose (n - r) j : ℤ) := by
          exact_mod_cast hchoose'
        rw [hjr]
        calc (-1 : ℤ)^j * (Nat.choose (r + j) r : ℤ) * (Nat.choose n (r + j) : ℤ)
            = (-1 : ℤ)^j * ((Nat.choose (r + j) r : ℤ) * (Nat.choose n (r + j) : ℤ)) := by
              ring
          _ = (-1 : ℤ)^j * ((Nat.choose n r : ℤ) * (Nat.choose (n - r) j : ℤ)) := by
              rw [hcast]
          _ = (Nat.choose n r : ℤ) * ((-1 : ℤ)^j * (Nat.choose (n - r) j : ℤ)) := by
              ring
      rw [Finset.sum_congr rfl hcongr]
      rw [← Finset.mul_sum]
      rw [Int.alternating_sum_range_choose (n := n - r)]
      by_cases hnr : n = r
      · subst hnr
        simp
      · have hne : n - r ≠ 0 := by omega
        simp [hnr, hne]
    · have hlt : n < r := Nat.lt_of_not_le hrn
      have hL : (∑ d ∈ Finset.Icc r k,
          (-1 : ℤ)^(d-r) * (Nat.choose d r : ℤ) * (Nat.choose n d : ℤ)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        simp only [Finset.mem_Icc] at hd
        have hnd : n < d := lt_of_lt_of_le hlt hd.1
        rw [Nat.choose_eq_zero_of_lt hnd]
        simp
      rw [hL]
      have hne : n ≠ r := by omega
      simp [hne]
  have hL : (((F ×ˢ F).filter (fun z => (z.1 ∩ z.2).card = r)).card : ℤ) =
      ∑ X ∈ F, ∑ Y ∈ F, (if (X ∩ Y).card = r then (1 : ℤ) else 0) := by
    have h1 : (((F ×ˢ F).filter (fun z => (z.1 ∩ z.2).card = r)).card : ℤ) =
        ∑ z ∈ (F ×ˢ F).filter (fun z => (z.1 ∩ z.2).card = r), (1 : ℤ) := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      simp
    rw [h1, Finset.sum_filter]
    rw [Finset.sum_product]
  have hR : (∑ d ∈ Finset.Icc r k, (-1 : ℤ)^(d-r) * (Nat.choose d r : ℤ) *
        (∑ X ∈ F, ∑ Y ∈ F, ((X ∩ Y).card.choose d : ℤ))) =
      ∑ X ∈ F, ∑ Y ∈ F, ∑ d ∈ Finset.Icc r k,
        (-1 : ℤ)^(d-r) * (Nat.choose d r : ℤ) * (Nat.choose (X ∩ Y).card d : ℤ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X hX
    rw [Finset.sum_comm]
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro X hX
  apply Finset.sum_congr rfl
  intro Y hY
  exact (hterm (X ∩ Y).card
    (le_trans (Finset.card_le_card Finset.inter_subset_left) (hF X hX))).symm
