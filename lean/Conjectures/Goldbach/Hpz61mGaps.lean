import Mathlib

private def hpz61mFactor (h j : ℕ) : ℚ :=
  ((1 + (h : ℚ) ^ 2) / (1 + (j : ℚ) ^ 2) - 1) / (h : ℚ) ^ 2

private lemma hpz61mFactor_self (h : ℕ) : hpz61mFactor h h = 0 := by
  unfold hpz61mFactor
  have hne : (1 + (h : ℚ) ^ 2) ≠ 0 := by positivity
  rw [div_self hne, sub_self, zero_div]

private lemma hpz61mFactor_pos {h j : ℕ} (hh : 0 < h) (hjh : j < h) :
    0 < hpz61mFactor h j := by
  unfold hpz61mFactor
  have hlt : (j : ℚ) < (h : ℚ) := Nat.cast_lt.mpr hjh
  have hsq : (j : ℚ) ^ 2 < (h : ℚ) ^ 2 := by nlinarith
  have hd : (0 : ℚ) < 1 + (j : ℚ) ^ 2 := by positivity
  have h1 : (1 : ℚ) < (1 + (h : ℚ) ^ 2) / (1 + (j : ℚ) ^ 2) :=
    (one_lt_div hd).mpr (by linarith)
  have hnum : (0 : ℚ) < (1 + (h : ℚ) ^ 2) / (1 + (j : ℚ) ^ 2) - 1 := sub_pos.mpr h1
  have hden : (0 : ℚ) < (h : ℚ) ^ 2 := by positivity
  exact div_pos hnum hden

private lemma hpz61mFactor_neg {h j : ℕ} (hh : 0 < h) (hhj : h < j) :
    hpz61mFactor h j < 0 := by
  unfold hpz61mFactor
  have hlt : (h : ℚ) < (j : ℚ) := Nat.cast_lt.mpr hhj
  have hsq : (h : ℚ) ^ 2 < (j : ℚ) ^ 2 := by nlinarith
  have hd : (0 : ℚ) < 1 + (j : ℚ) ^ 2 := by positivity
  have h1 : (1 + (h : ℚ) ^ 2) / (1 + (j : ℚ) ^ 2) < 1 :=
    (div_lt_one hd).mpr (by linarith)
  have hnum : (1 + (h : ℚ) ^ 2) / (1 + (j : ℚ) ^ 2) - 1 < 0 := sub_neg.mpr h1
  have hden : (0 : ℚ) < (h : ℚ) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

private lemma prod_le_zero_iff_odd_of_not_mem (A : Finset ℕ) (hpos : ∀ h ∈ A, 0 < h)
    (j : ℕ) (hj : j ∉ A) :
    (∏ h ∈ A, hpz61mFactor h j ≤ 0) ↔ Odd (A.filter (fun k => k < j)).card := by
  set Alt := A.filter (fun k => k < j)
  set Agt := A.filter (fun k => ¬ k < j)
  have hsplit : (∏ h ∈ Alt, hpz61mFactor h j) * (∏ h ∈ Agt, hpz61mFactor h j) =
      ∏ h ∈ A, hpz61mFactor h j :=
    Finset.prod_filter_mul_prod_filter_not A (fun k => k < j) (fun h => hpz61mFactor h j)
  have hgt_pos : 0 < ∏ h ∈ Agt, hpz61mFactor h j := by
    refine Finset.prod_pos fun h hh => ?_
    have hhA : h ∈ A := (Finset.mem_filter.mp hh).1
    have hnotlt : ¬ h < j := (Finset.mem_filter.mp hh).2
    have hne : h ≠ j := fun heq => hj (heq ▸ hhA)
    exact hpz61mFactor_pos (hpos h hhA) (by omega)
  have hlt_pos : 0 < ∏ h ∈ Alt, (-hpz61mFactor h j) := by
    refine Finset.prod_pos fun h hh => ?_
    have hhA : h ∈ A := (Finset.mem_filter.mp hh).1
    have hlt : h < j := (Finset.mem_filter.mp hh).2
    exact neg_pos.mpr (hpz61mFactor_neg (hpos h hhA) hlt)
  have hlt_eq : ∏ h ∈ Alt, hpz61mFactor h j =
      (-1 : ℚ) ^ Alt.card * ∏ h ∈ Alt, (-hpz61mFactor h j) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h _ => ?_
    ring
  have hprod : ∏ h ∈ A, hpz61mFactor h j =
      (-1 : ℚ) ^ Alt.card * ((∏ h ∈ Alt, (-hpz61mFactor h j)) * (∏ h ∈ Agt, hpz61mFactor h j)) := by
    rw [← hsplit, hlt_eq, mul_assoc]
  have hP : 0 < (∏ h ∈ Alt, (-hpz61mFactor h j)) * (∏ h ∈ Agt, hpz61mFactor h j) :=
    mul_pos hlt_pos hgt_pos
  rcases Nat.even_or_odd Alt.card with heven | hodd
  · rw [hprod, heven.neg_one_pow, one_mul]
    have hnotodd : ¬ Odd Alt.card := Nat.not_odd_iff_even.mpr heven
    constructor
    · intro hle
      linarith
    · intro ho
      exact False.elim (hnotodd ho)
  · rw [hprod, hodd.neg_one_pow]
    constructor
    · intro _
      exact hodd
    · intro _
      linarith

theorem Conjectures.Goldbach.Hpz61mGaps : (by
  classical
  exact
    ∀ A : Finset ℕ, (∀ h ∈ A, 0 < h) →
      let F := fun j : ℕ => ∏ h ∈ A, (((1 + (h : ℚ)^2) / (1 + (j : ℚ)^2) - 1) / (h : ℚ)^2)
      ((∀ j : ℕ, 0 < j → F j ≤ 0) ↔
        (Odd A.card ∧ (∀ h ∈ A, Even (A.filter (fun k => k < h)).card → (h = 1 ∨ h-1 ∈ A))))) := by
  intro A hpos
  dsimp only
  constructor
  · intro hF
    have hodd_of_not_mem : ∀ j : ℕ, 0 < j → j ∉ A → Odd (A.filter (fun k => k < j)).card := by
      intro j hjpos hjnot
      exact (prod_le_zero_iff_odd_of_not_mem A hpos j hjnot).mp (hF j hjpos)
    constructor
    · set j : ℕ := A.sup id + 1
      have hjpos : 0 < j := Nat.succ_pos _
      have hlt_all : ∀ k ∈ A, k < j := by
        intro k hk
        have hle : k ≤ A.sup id := Finset.le_sup (f := id) hk
        omega
      have hjnot : j ∉ A := by
        intro hjA
        have := hlt_all j hjA
        omega
      have hfilt : A.filter (fun k => k < j) = A := by
        ext k
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact hlt_all k
      have hodd := hodd_of_not_mem j hjpos hjnot
      rwa [hfilt] at hodd
    · intro h hhA heven
      by_cases hh1 : h = 1
      · exact Or.inl hh1
      · right
        by_contra hnotmem
        have hhpos : 0 < h := hpos h hhA
        have hjpos : 0 < h - 1 := by omega
        have hodd := hodd_of_not_mem (h - 1) hjpos hnotmem
        have hfilt : A.filter (fun k => k < h - 1) = A.filter (fun k => k < h) := by
          ext k
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hkA, hklt⟩
            exact ⟨hkA, by omega⟩
          · rintro ⟨hkA, hklt⟩
            refine ⟨hkA, ?_⟩
            have hkne : k ≠ h - 1 := fun heq => hnotmem (heq ▸ hkA)
            omega
        have hcard_eq : (A.filter (fun k => k < h - 1)).card =
            (A.filter (fun k => k < h)).card := by
          convert congrArg Finset.card hfilt
        rw [hcard_eq] at hodd
        exact (Nat.not_odd_iff_even.mpr heven) hodd
  · rintro ⟨hoddA, hgap⟩ j hjpos
    by_cases hjA : j ∈ A
    · have hzero : ∏ h ∈ A, hpz61mFactor h j = 0 :=
        Finset.prod_eq_zero hjA (hpz61mFactor_self j)
      change ∏ h ∈ A, hpz61mFactor h j ≤ 0
      linarith
    · change ∏ h ∈ A, hpz61mFactor h j ≤ 0
      rw [prod_le_zero_iff_odd_of_not_mem A hpos j hjA]
      by_contra hnotodd
      have heven_j : Even (A.filter (fun k => k < j)).card :=
        Nat.not_odd_iff_even.mp hnotodd
      set B := A.filter (fun k => j < k)
      have hBne : B.Nonempty := by
        by_contra hBempty
        rw [Finset.not_nonempty_iff_eq_empty] at hBempty
        have hfilt : A.filter (fun k => k < j) = A := by
          ext k
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hkA
          have hne : k ≠ j := fun heq => hjA (heq ▸ hkA)
          have hnotgt : ¬ j < k := by
            intro hgt
            have hkB : k ∈ B := Finset.mem_filter.mpr ⟨hkA, hgt⟩
            rw [hBempty] at hkB
            exact Finset.notMem_empty k hkB
          omega
        rw [hfilt] at heven_j
        exact (Nat.not_odd_iff_even.mpr heven_j) hoddA
      set h := B.min' hBne
      have hhB : h ∈ B := Finset.min'_mem B hBne
      have hhA : h ∈ A := (Finset.mem_filter.mp hhB).1
      have hjh : j < h := (Finset.mem_filter.mp hhB).2
      have hfilt_eq : A.filter (fun k => k < h) = A.filter (fun k => k < j) := by
        ext k
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hkA, hkh⟩
          refine ⟨hkA, ?_⟩
          have hne : k ≠ j := fun heq => hjA (heq ▸ hkA)
          have hnotgt : ¬ j < k := by
            intro hgt
            have hkB : k ∈ B := Finset.mem_filter.mpr ⟨hkA, hgt⟩
            have hle : h ≤ k := Finset.min'_le B k hkB
            omega
          omega
        · rintro ⟨hkA, hkj⟩
          exact ⟨hkA, by omega⟩
      have heven_h : Even (A.filter (fun k => k < h)).card := by
        have hcard : (A.filter (fun k => k < h)).card = (A.filter (fun k => k < j)).card := by
          convert congrArg Finset.card hfilt_eq
        rw [hcard]
        exact heven_j
      have hres := hgap h hhA (by convert heven_h)
      rcases hres with hh1 | hpred
      · omega
      · have hpred_mem : h - 1 ∈ A.filter (fun k => k < h) :=
          Finset.mem_filter.mpr ⟨hpred, by omega⟩
        rw [hfilt_eq] at hpred_mem
        have hpred_lt : h - 1 < j := (Finset.mem_filter.mp hpred_mem).2
        omega
