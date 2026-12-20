import Mathlib

theorem Conjectures.Goldbach.Hpw23aFirstHit : (by
  classical
  exact
    ∀ (E J : Finset ℕ) (A : ℕ → Finset ℕ),
      let deg := fun i => ((J.filter (fun j => i ∈ A j)).card : ℤ)
      let loss := fun T : Finset ℕ => (∑ i ∈ T, deg i) -
        ((J.filter (fun j => (T ∩ A j).Nonempty)).card : ℤ)
      let hits := fun i => ((J.filter (fun j => i ∈ A j ∧
        ∃ k ∈ E, k < i ∧ k ∈ A j)).card : ℤ)
      ∀ b : ℤ, 0 ≤ b → ∀ T ⊆ E,
        loss T ≤ b * (T.card : ℤ) + ∑ i ∈ E, max (hits i - b) 0) := by
  classical
  intro E J A
  let deg : ℕ → ℤ := fun i => ((J.filter (fun j => i ∈ A j)).card : ℤ)
  let loss : Finset ℕ → ℤ := fun T =>
    (∑ i ∈ T, deg i) -
      ((J.filter (fun j => (T ∩ A j).Nonempty)).card : ℤ)
  let hits : ℕ → ℤ := fun i =>
    ((J.filter (fun j => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j)).card : ℤ)
  change ∀ b : ℤ, 0 ≤ b → ∀ T ⊆ E,
    loss T ≤ b * (T.card : ℤ) + ∑ i ∈ E, max (hits i - b) 0
  intro b hb T hTE
  have hInc_eq : (∑ i ∈ T, (J.filter (fun j => i ∈ A j)).card)
      = ∑ j ∈ J, (T ∩ A j).card := by
    calc
      (∑ i ∈ T, (J.filter (fun j => i ∈ A j)).card)
          = ∑ i ∈ T, ∑ j ∈ J, (if i ∈ A j then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ j ∈ J, ∑ i ∈ T, (if i ∈ A j then 1 else 0) := Finset.sum_comm
      _ = ∑ j ∈ J, (T ∩ A j).card := by
              apply Finset.sum_congr rfl
              intro j hj
              have h : T ∩ A j = T.filter (fun i => i ∈ A j) := by
                ext x
                simp
              rw [h, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hHit_eq : (∑ i ∈ T,
        (J.filter (fun j => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j)).card)
      = ∑ j ∈ J, ∑ i ∈ T,
          (if (i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j) then 1 else 0) := by
    calc
      (∑ i ∈ T,
          (J.filter (fun j => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j)).card)
          = ∑ i ∈ T, ∑ j ∈ J,
              (if (i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j) then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ j ∈ J, ∑ i ∈ T,
              (if (i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j) then 1 else 0) :=
            Finset.sum_comm
  have hperj : ∀ j ∈ J,
      (T ∩ A j).card ≤
        (if (T ∩ A j).Nonempty then 1 else 0) +
        ∑ i ∈ T, (if (i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j) then 1 else 0) := by
    intro j hjJ
    let S : Finset ℕ := T ∩ A j
    change S.card ≤ (if S.Nonempty then 1 else 0) +
      ∑ i ∈ T, (if (i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j) then 1 else 0)
    by_cases hne : S.Nonempty
    · let m : ℕ := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      have hmT : m ∈ T := (Finset.mem_inter.mp hmS).1
      have hmA : m ∈ A j := (Finset.mem_inter.mp hmS).2
      have hmE : m ∈ E := hTE hmT
      have hsub : S.erase m ⊆
          T.filter (fun i => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j) := by
        intro i hi
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hine : i ≠ m := (Finset.mem_erase.mp hi).1
        have hiT : i ∈ T := (Finset.mem_inter.mp hiS).1
        have hiA : i ∈ A j := (Finset.mem_inter.mp hiS).2
        have hle : m ≤ i := Finset.min'_le S i hiS
        have hlt : m < i := lt_of_le_of_ne hle (Ne.symm hine)
        rw [Finset.mem_filter]
        exact ⟨hiT, hiA, ⟨m, hmE, hlt, hmA⟩⟩
      have hcard_le : (S.erase m).card ≤
          (T.filter (fun i => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j)).card :=
        Finset.card_le_card hsub
      have hRHS : (T.filter (fun i => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j)).card =
          ∑ i ∈ T, (if (i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j) then 1 else 0) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hRHS] at hcard_le
      have hcardS : S.card = (S.erase m).card + 1 := by
        have hce : (S.erase m).card = S.card - 1 := Finset.card_erase_of_mem hmS
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        omega
      have hif : (if S.Nonempty then (1:ℕ) else 0) = 1 := if_pos hne
      rw [hif]
      omega
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hif : (if S.Nonempty then (1:ℕ) else 0) = 0 := if_neg hne
      rw [hif, hSempty]
      simp
  let Touched : Finset ℕ := J.filter (fun j => (T ∩ A j).Nonempty)
  have hTouched_card : Touched.card =
      ∑ j ∈ J, (if (T ∩ A j).Nonempty then 1 else 0) := by
    dsimp only [Touched]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsum_perj := Finset.sum_le_sum hperj
  have hrhs : (∑ j ∈ J, ((if (T ∩ A j).Nonempty then (1:ℕ) else 0) +
        ∑ i ∈ T, (if (i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j) then 1 else 0)))
      = Touched.card +
        ∑ i ∈ T, (J.filter (fun j => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j)).card := by
    rw [Finset.sum_add_distrib, hTouched_card]
    congr 1
    exact hHit_eq.symm
  let HitSumNat : ℕ :=
    ∑ i ∈ T, (J.filter (fun j => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j)).card
  have hnat_ineq : (∑ i ∈ T, (J.filter (fun j => i ∈ A j)).card) ≤
      Touched.card + HitSumNat := by
    rw [← hInc_eq, hrhs] at hsum_perj
    exact hsum_perj
  have hloss_le_sum_hits : loss T ≤ ∑ i ∈ T, hits i := by
    have hsum_deg_cast : (∑ i ∈ T, deg i) =
        ((∑ i ∈ T, (J.filter (fun j => i ∈ A j)).card : ℕ) : ℤ) := by
      dsimp only [deg]
      exact (Nat.cast_sum T (fun i => (J.filter (fun j => i ∈ A j)).card)).symm
    have hhits_cast : (∑ i ∈ T, hits i) = (HitSumNat : ℤ) := by
      dsimp only [hits, HitSumNat]
      exact (Nat.cast_sum T (fun i =>
        (J.filter (fun j => i ∈ A j ∧ ∃ k ∈ E, k < i ∧ k ∈ A j)).card)).symm
    have hcast_ineq :
        (((∑ i ∈ T, (J.filter (fun j => i ∈ A j)).card : ℕ) : ℤ)) ≤
          (Touched.card : ℤ) + (HitSumNat : ℤ) := by
      have hZ : (((∑ i ∈ T, (J.filter (fun j => i ∈ A j)).card : ℕ) : ℤ)) ≤
          ((Touched.card + HitSumNat : ℕ) : ℤ) := by
        exact_mod_cast hnat_ineq
      simpa only [Nat.cast_add] using hZ
    have hlossZ : loss T = (∑ i ∈ T, deg i) - (Touched.card : ℤ) := by
      dsimp only [loss, Touched]
    rw [hlossZ, hsum_deg_cast, hhits_cast]
    linarith
  have hsummary : ∀ i ∈ T, hits i ≤ b + max (hits i - b) 0 := by
    intro i hi
    have hmax := le_max_left (hits i - b) (0:ℤ)
    linarith
  have hsum_hits : (∑ i ∈ T, hits i) ≤
      b * (T.card : ℤ) + ∑ i ∈ T, max (hits i - b) 0 := by
    calc
      (∑ i ∈ T, hits i)
          ≤ ∑ i ∈ T, (b + max (hits i - b) 0) := Finset.sum_le_sum hsummary
      _ = (∑ i ∈ T, b) + ∑ i ∈ T, max (hits i - b) 0 := Finset.sum_add_distrib
      _ = b * (T.card : ℤ) + ∑ i ∈ T, max (hits i - b) 0 := by
            have hconst : (∑ i ∈ T, b) = b * (T.card : ℤ) := by
              rw [Finset.sum_const]
              simp [nsmul_eq_mul, mul_comm]
            rw [hconst]
  have hmax_le : (∑ i ∈ T, max (hits i - b) 0) ≤
      ∑ i ∈ E, max (hits i - b) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTE (fun x hxE hxT => le_max_right _ _)
  have hfinal_le : b * (T.card : ℤ) + ∑ i ∈ T, max (hits i - b) 0 ≤
      b * (T.card : ℤ) + ∑ i ∈ E, max (hits i - b) 0 := by linarith
  exact le_trans hloss_le_sum_hits (le_trans hsum_hits hfinal_le)

