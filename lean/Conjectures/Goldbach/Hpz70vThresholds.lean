import Mathlib

open Finset

private lemma hpz70_zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hval : ((z.val : ℕ) : ZMod 2) = z := ZMod.natCast_zmod_val z
  have hv : z.val = 0 ∨ z.val = 1 := by
    have hlt := ZMod.val_lt z
    omega
  rcases hv with h | h
  · left
    rw [← hval, h]
    simp
  · right
    rw [← hval, h]
    simp

private lemma hpz70_one_sub_ge (a t : ℕ) :
    (1 : ℕ) - (if a ≤ t then (1 : ℕ) else 0) = (if t < a then (1 : ℕ) else 0) := by
  by_cases h : a ≤ t
  · have h' : ¬ t < a := by omega
    simp [h, h']
  · have h' : t < a := by omega
    simp [h, h']

private lemma hpz70_one_sub_lt (a t : ℕ) :
    (1 : ℕ) - (if t < a then (1 : ℕ) else 0) = (if a ≤ t then (1 : ℕ) else 0) := by
  by_cases h : t < a
  · have h' : ¬ a ≤ t := by omega
    simp [h, h']
  · have h' : a ≤ t := by omega
    simp [h, h']

private lemma hpz70_sum_lt (D K : ℕ) (hK : K ≤ D) :
    (∑ t : Fin D, (if (t : ℕ) < K then (1 : ℕ) else 0)) = K := by
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => if t < K then (1 : ℕ) else 0) D]
  have hf : (Finset.range D).filter (fun t : ℕ => t < K) = Finset.range K := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hf]
  simp

private lemma hpz70_sum_ge (D a : ℕ) (ha : a ≤ D) :
    (∑ t : Fin D, (if a ≤ (t : ℕ) then (1 : ℕ) else 0)) = D - a := by
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => if a ≤ t then (1 : ℕ) else 0) D]
  have hf : (Finset.range D).filter (fun t : ℕ => a ≤ t) = Finset.Ico a D := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hf]
  simp [Nat.card_Ico]

private lemma hpz70_sum_lt_sub (D a b : ℕ) (ha : a ≤ D) (hb : b ≤ D) :
    (∑ t : Fin D, ((if (t : ℕ) < a then (1 : ℕ) else 0) -
      (if (t : ℕ) < b then (1 : ℕ) else 0))) = a - b := by
  by_cases hba : b ≤ a
  · have hterm : ∀ t : Fin D,
        ((if (t : ℕ) < a then (1 : ℕ) else 0) - (if (t : ℕ) < b then (1 : ℕ) else 0))
          = (if b ≤ (t : ℕ) ∧ (t : ℕ) < a then (1 : ℕ) else 0) := by
      intro t
      by_cases h1 : (t : ℕ) < b
      · have h2 : (t : ℕ) < a := lt_of_lt_of_le h1 hba
        have h3 : ¬ (b ≤ (t : ℕ) ∧ (t : ℕ) < a) := by omega
        simp [h1, h2, h3]
      · by_cases h2 : (t : ℕ) < a
        · have hb' : b ≤ (t : ℕ) := le_of_not_gt h1
          simp [h1, h2, hb']
        · have h3 : ¬ (b ≤ (t : ℕ) ∧ (t : ℕ) < a) := fun h => h2 h.2
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => if b ≤ t ∧ t < a then (1 : ℕ) else 0) D]
    have hf : (Finset.range D).filter (fun t : ℕ => b ≤ t ∧ t < a) = Finset.Ico b a := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hf]
    simp [Nat.card_Ico]
  · have hlt : a < b := lt_of_not_ge hba
    have hterm : ∀ t : Fin D,
        ((if (t : ℕ) < a then (1 : ℕ) else 0) - (if (t : ℕ) < b then (1 : ℕ) else 0)) = 0 := by
      intro t
      by_cases h1 : (t : ℕ) < a
      · have h2 : (t : ℕ) < b := lt_trans h1 hlt
        simp [h1, h2]
      · by_cases h2 : (t : ℕ) < b
        · simp [h1, h2]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    simp
    omega

private lemma hpz70_sum_ge_sub (D a b : ℕ) (ha : a ≤ D) (hb : b ≤ D) :
    (∑ t : Fin D, ((if D - a ≤ (t : ℕ) then (1 : ℕ) else 0) -
      (if D - b ≤ (t : ℕ) then (1 : ℕ) else 0))) = a - b := by
  by_cases hba : b ≤ a
  · have hterm : ∀ t : Fin D,
        ((if D - a ≤ (t : ℕ) then (1 : ℕ) else 0) - (if D - b ≤ (t : ℕ) then (1 : ℕ) else 0))
          = (if D - a ≤ (t : ℕ) ∧ (t : ℕ) < D - b then (1 : ℕ) else 0) := by
      intro t
      by_cases h1 : D - a ≤ (t : ℕ)
      · by_cases h2 : D - b ≤ (t : ℕ)
        · have h3 : ¬ (D - a ≤ (t : ℕ) ∧ (t : ℕ) < D - b) := by omega
          simp [h1, h2, h3]
        · have h3 : D - a ≤ (t : ℕ) ∧ (t : ℕ) < D - b := by omega
          simp [h1, h2, h3]
      · have h2 : ¬ D - b ≤ (t : ℕ) := by omega
        have h3 : ¬ (D - a ≤ (t : ℕ) ∧ (t : ℕ) < D - b) := by omega
        simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => if D - a ≤ t ∧ t < D - b then (1 : ℕ) else 0) D]
    have hf : (Finset.range D).filter (fun t : ℕ => D - a ≤ t ∧ t < D - b) =
        Finset.Ico (D - a) (D - b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hf]
    simp [Nat.card_Ico]
    omega
  · have hlt : a < b := lt_of_not_ge hba
    have hterm : ∀ t : Fin D,
        ((if D - a ≤ (t : ℕ) then (1 : ℕ) else 0) -
          (if D - b ≤ (t : ℕ) then (1 : ℕ) else 0)) = 0 := by
      intro t
      by_cases h1 : D - a ≤ (t : ℕ)
      · have h2 : D - b ≤ (t : ℕ) := by omega
        simp [h1, h2]
      · by_cases h2 : D - b ≤ (t : ℕ)
        · simp [h1, h2]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    simp
    omega

private lemma hpz70_sup_lt_ind {α : Type} (S : Finset α) (u : α → ℕ) (t : ℕ) :
    S.sup (fun i => if t < u i then (1 : ℕ) else 0) = if t < S.sup u then 1 else 0 := by
  by_cases h : t < S.sup u
  · obtain ⟨i, hi, hlt⟩ := (Finset.lt_sup_iff).1 h
    have hle : (1 : ℕ) ≤ S.sup (fun i => if t < u i then (1 : ℕ) else 0) := by
      have h1 := Finset.le_sup (s := S) (f := fun i => if t < u i then (1 : ℕ) else 0) hi
      simpa only [if_pos hlt] using h1
    have hbb : S.sup (fun i => if t < u i then (1 : ℕ) else 0) ≤ 1 := by
      apply Finset.sup_le_iff.mpr
      intro i hi
      split_ifs <;> omega
    simp only [if_pos h]
    omega
  · have hz : S.sup (fun i => if t < u i then (1 : ℕ) else 0) = 0 := by
      apply le_antisymm
      · apply Finset.sup_le_iff.mpr
        intro i hi
        have hlt : ¬ t < u i := fun hlt => h (lt_of_lt_of_le hlt (Finset.le_sup hi))
        simp only [if_neg hlt]
        exact Nat.zero_le 0
      · exact Nat.zero_le _
    rw [hz]
    simp only [if_neg h]

private lemma hpz70_sup_ge_ind {α : Type} (S : Finset α) (u : α → ℕ) (D t : ℕ) (ht : t < D) :
    S.sup (fun i => if D - u i ≤ t then (1 : ℕ) else 0) = if D - S.sup u ≤ t then 1 else 0 := by
  by_cases h : D - S.sup u ≤ t
  · rcases S.eq_empty_or_nonempty with hE | hne
    · rw [hE] at h ⊢
      simp at h ⊢
      omega
    · obtain ⟨i, hi, hM⟩ := Finset.exists_mem_eq_sup S hne u
      have h1 : D - u i ≤ t := by rw [← hM]; exact h
      have hle : (1 : ℕ) ≤ S.sup (fun i => if D - u i ≤ t then (1 : ℕ) else 0) := by
        have h2 := Finset.le_sup (s := S) (f := fun i => if D - u i ≤ t then (1 : ℕ) else 0) hi
        simpa only [if_pos h1] using h2
      have hbb : S.sup (fun i => if D - u i ≤ t then (1 : ℕ) else 0) ≤ 1 := by
        apply Finset.sup_le_iff.mpr
        intro i hi
        split_ifs <;> omega
      simp only [if_pos h]
      omega
  · have hz : S.sup (fun i => if D - u i ≤ t then (1 : ℕ) else 0) = 0 := by
      apply le_antisymm
      · apply Finset.sup_le_iff.mpr
        intro i hi
        have hlt : ¬ D - u i ≤ t := by
          have h1 : u i ≤ S.sup u := Finset.le_sup hi
          omega
        simp only [if_neg hlt]
        exact Nat.zero_le 0
      · exact Nat.zero_le _
    rw [hz]
    simp only [if_neg h]

theorem Conjectures.Goldbach.Hpz70vThresholds : ((by
  classical
  exact
    ∀ (n m D : ℕ) (A : Fin m → Finset (Fin n)) (x : Fin n → Fin m → ℕ)
        (s : Fin n → Fin m → ZMod 2), 0 < D → (∀ i j, x i j ≤ D) →
      (∃ (r : Fin n → ZMod 2) (c : Fin m → ZMod 2), ∀ j, ∀ i ∈ A j, s i j = r i + c j) →
      let H := fun (d : ℕ) (z : Fin n → Fin m → ℕ) (j : Fin m) =>
        (A j).sup (fun i => if s i j = 0 then z i j else d-z i j)
      ∃ y : Fin D → Fin n → Fin m → ℕ, (∀ t i j, y t i j ≤ 1) ∧
        (∀ i j, (∑ t, y t i j) = x i j) ∧
        (∀ i j k, (∑ t, (y t i j - y t i k)) = x i j - x i k) ∧
        (∀ j, (∑ t, H 1 (y t) j) = H D x j))) := by
  intro n m D A x s hD hx hfac
  dsimp only
  obtain ⟨r, c, hrc⟩ := hfac
  let y : Fin D → Fin n → Fin m → ℕ := fun t i j =>
    if r i = 0 then (if (t : ℕ) < x i j then 1 else 0)
    else (if D - x i j ≤ (t : ℕ) then 1 else 0)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro t i j
    simp only [y]
    split_ifs <;> omega
  · intro i j
    simp only [y]
    by_cases hr : r i = 0
    · simp only [hr, if_true]
      exact hpz70_sum_lt D (x i j) (hx i j)
    · simp only [hr, if_false]
      rw [hpz70_sum_ge D (D - x i j) (Nat.sub_le D (x i j))]
      have h2 := hx i j
      omega
  · intro i j k
    simp only [y]
    by_cases hr : r i = 0
    · simp only [hr, if_true]
      exact hpz70_sum_lt_sub D (x i j) (x i k) (hx i j) (hx i k)
    · simp only [hr, if_false]
      exact hpz70_sum_ge_sub D (x i j) (x i k) (hx i j) (hx i k)
  · intro j
    set M : ℕ := (A j).sup (fun i => if s i j = 0 then x i j else D - x i j) with hM
    have hMle : M ≤ D := by
      rw [hM]
      apply Finset.sup_le_iff.mpr
      intro i hi
      split_ifs
      · exact hx i j
      · exact Nat.sub_le D (x i j)
    by_cases hc : c j = 0
    · have hconv : ∀ t : Fin D,
          (A j).sup (fun i => if s i j = 0 then y t i j else 1 - y t i j)
            = (A j).sup (fun i => if (t : ℕ) < (if s i j = 0 then x i j else D - x i j)
                then 1 else 0) := by
        intro t
        apply Finset.sup_congr rfl
        intro i hi
        have hs : s i j = r i := by
          have h := hrc j i hi
          rw [hc] at h
          simpa using h
        by_cases hr : r i = 0
        · have hs0 : s i j = 0 := by rw [hs, hr]
          simp only [hs0, if_true, y, hr]
        · have hr1 : r i = 1 := by
            rcases hpz70_zmod2_cases (r i) with h | h
            · exact absurd h hr
            · exact h
          have hs1 : s i j = 1 := by rw [hs, hr1]
          have hne : ¬ s i j = 0 := by rw [hs1]; decide
          rw [if_neg hne, if_neg hne]
          simp only [y, if_neg hr]
          exact hpz70_one_sub_ge (D - x i j) (t : ℕ)
      calc (∑ t : Fin D, (A j).sup (fun i => if s i j = 0 then y t i j else 1 - y t i j))
          = ∑ t : Fin D, (A j).sup (fun i => if (t : ℕ) < (if s i j = 0 then x i j else D - x i j)
              then 1 else 0) := Finset.sum_congr rfl (fun t _ => hconv t)
        _ = ∑ t : Fin D, (if (t : ℕ) < (A j).sup (fun i => if s i j = 0 then x i j else D - x i j)
              then 1 else 0) := Finset.sum_congr rfl (fun t _ =>
                hpz70_sup_lt_ind (A j) (fun i => if s i j = 0 then x i j else D - x i j) (t : ℕ))
        _ = ∑ t : Fin D, (if (t : ℕ) < M then 1 else 0) := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [hM]
        _ = M := hpz70_sum_lt D M hMle
    · have hc1 : c j = 1 := by
        rcases hpz70_zmod2_cases (c j) with h | h
        · exact absurd h hc
        · exact h
      have hconv : ∀ t : Fin D,
          (A j).sup (fun i => if s i j = 0 then y t i j else 1 - y t i j)
            = (A j).sup (fun i => if D - (if s i j = 0 then x i j else D - x i j) ≤ (t : ℕ)
                then 1 else 0) := by
        intro t
        apply Finset.sup_congr rfl
        intro i hi
        have hs : s i j = r i + 1 := by
          have h := hrc j i hi
          rw [hc1] at h
          simpa using h
        by_cases hr : r i = 0
        · have hs1 : s i j = 1 := by rw [hs, hr]; decide
          have hne : ¬ s i j = 0 := by rw [hs1]; decide
          have hxij := hx i j
          have hsub : D - (D - x i j) = x i j := by omega
          rw [if_neg hne, if_neg hne]
          rw [hsub]
          simp only [y, if_pos hr]
          exact hpz70_one_sub_lt (x i j) (t : ℕ)
        · have hr1 : r i = 1 := by
            rcases hpz70_zmod2_cases (r i) with h | h
            · exact absurd h hr
            · exact h
          have hs0 : s i j = 0 := by rw [hs, hr1]; decide
          simp only [hs0, if_true, y, if_neg hr]
      calc (∑ t : Fin D, (A j).sup (fun i => if s i j = 0 then y t i j else 1 - y t i j))
          = ∑ t : Fin D, (A j).sup (fun i => if D - (if s i j = 0 then x i j else D - x i j) ≤ (t : ℕ)
              then 1 else 0) := Finset.sum_congr rfl (fun t _ => hconv t)
        _ = ∑ t : Fin D, (if D - (A j).sup (fun i => if s i j = 0 then x i j else D - x i j) ≤ (t : ℕ)
              then 1 else 0) := Finset.sum_congr rfl (fun t _ =>
                hpz70_sup_ge_ind (A j) (fun i => if s i j = 0 then x i j else D - x i j) D (t : ℕ) t.isLt)
        _ = ∑ t : Fin D, (if D - M ≤ (t : ℕ) then 1 else 0) := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [hM]
        _ = M := by
              rw [hpz70_sum_ge D (D - M) (Nat.sub_le D M)]
              omega
