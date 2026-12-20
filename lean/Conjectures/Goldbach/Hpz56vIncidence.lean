import Mathlib

theorem Conjectures.Goldbach.Hpz56vIncidence : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (R : ℕ → Finset ℕ),
      let m := fun x => (I.filter (fun i => x ∈ R i)).card
      (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card) + 2 * X.card =
        2 * ((∑ x ∈ X, m x) + (X.filter (fun x => m x = 0)).card) +
          ∑ x ∈ X, (m x - 2) * (m x - 2 + 1)) := by
  classical
  intro X I R
  let m : ℕ → ℕ := fun x => (I.filter (fun i => x ∈ R i)).card
  change (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card) + 2 * X.card =
    2 * ((∑ x ∈ X, m x) + (X.filter (fun x => m x = 0)).card) +
      ∑ x ∈ X, (m x - 2) * (m x - 2 + 1)
  have hcard_inter : ∀ i j : ℕ,
      (X ∩ R i ∩ R j).card = ∑ x ∈ X, (if x ∈ R i ∧ x ∈ R j then (1:ℕ) else 0) := by
    intro i j
    have hset : X ∩ R i ∩ R j = X.filter (fun x => x ∈ R i ∧ x ∈ R j) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [hset, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hL : (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card)
      = ∑ x ∈ X, m x * (m x - 1) := by
    calc
      (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card)
          = ∑ i ∈ I, ∑ j ∈ I.erase i, ∑ x ∈ X,
              (if x ∈ R i ∧ x ∈ R j then (1:ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact hcard_inter i j
      _ = ∑ x ∈ X, ∑ i ∈ I, ∑ j ∈ I.erase i,
              (if x ∈ R i ∧ x ∈ R j then (1:ℕ) else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
      _ = ∑ x ∈ X, m x * (m x - 1) := by
            apply Finset.sum_congr rfl
            intro x hx
            let T : Finset ℕ := I.filter (fun i => x ∈ R i)
            have hm : m x = T.card := rfl
            have hinner : ∀ i ∈ I,
                (∑ j ∈ I.erase i, (if x ∈ R i ∧ x ∈ R j then (1:ℕ) else 0)) =
                  if x ∈ R i then (T.card - 1) else 0 := by
              intro i hi
              by_cases hxi : x ∈ R i
              · simp only [hxi, true_and, ite_true]
                have hsum : (∑ j ∈ I.erase i, (if x ∈ R j then (1:ℕ) else 0)) =
                    ((I.erase i).filter (fun j => x ∈ R j)).card := by
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                rw [hsum]
                have hset : (I.erase i).filter (fun j => x ∈ R j) = T.erase i := by
                  ext j
                  simp only [T, Finset.mem_filter, Finset.mem_erase]
                  constructor
                  · rintro ⟨⟨hji, hjI⟩, hxR⟩
                    exact ⟨hji, hjI, hxR⟩
                  · rintro ⟨hji, hjI, hxR⟩
                    exact ⟨⟨hji, hjI⟩, hxR⟩
                rw [hset]
                have hiT : i ∈ T := by
                  simp [T, hi, hxi]
                rw [Finset.card_erase_of_mem hiT]
              · simp [hxi]
            calc
              (∑ i ∈ I, ∑ j ∈ I.erase i, (if x ∈ R i ∧ x ∈ R j then (1:ℕ) else 0))
                  = ∑ i ∈ I, if x ∈ R i then (T.card - 1) else 0 := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    exact hinner i hi
              _ = ∑ i ∈ T, (T.card - 1) := by
                    rw [← Finset.sum_filter]
              _ = T.card * (T.card - 1) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    norm_num
              _ = m x * (m x - 1) := by rw [hm]
  have h2card : (2 * X.card : ℕ) = ∑ x ∈ X, 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    norm_num
    omega
  have hLtot : (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card) + 2 * X.card =
      ∑ x ∈ X, (m x * (m x - 1) + 2) := by
    rw [hL, h2card, ← Finset.sum_add_distrib]
  have hzero_card : (X.filter (fun x => m x = 0)).card =
      ∑ x ∈ X, (if m x = 0 then (1:ℕ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hRHS : 2 * ((∑ x ∈ X, m x) + (X.filter (fun x => m x = 0)).card) +
        ∑ x ∈ X, (m x - 2) * (m x - 2 + 1) =
      ∑ x ∈ X, (2 * m x + 2 * (if m x = 0 then (1:ℕ) else 0) +
        (m x - 2) * (m x - 2 + 1)) := by
    rw [Nat.mul_add, Finset.mul_sum, hzero_card, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ x ∈ X, (m x * (m x - 1) + 2 : ℕ) =
      2 * m x + 2 * (if m x = 0 then (1:ℕ) else 0) +
        (m x - 2) * (m x - 2 + 1) := by
    intro x hx
    by_cases h0 : m x = 0
    · simp [h0]
    · by_cases h1 : m x = 1
      · simp [h1]
      · have hk2 : 2 ≤ m x := by omega
        have hif : (if m x = 0 then (1:ℕ) else 0) = 0 := by simp [h0]
        rw [hif]
        set t := m x - 2 with ht
        have hk : m x = t + 2 := by omega
        rw [hk]
        have ht1 : t + 2 - 1 = t + 1 := by omega
        rw [ht1]
        ring
  rw [hLtot, hRHS]
  apply Finset.sum_congr rfl
  intro x hx
  exact hpt x hx
