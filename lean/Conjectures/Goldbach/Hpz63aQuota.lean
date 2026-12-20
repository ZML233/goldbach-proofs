import Mathlib

open Finset

private def dval {m n : ℕ} (E : Finset (Fin m × Fin n)) (i : Fin m) (Y : Finset (Fin n)) : ℕ :=
  (E.filter (fun e => e.1 = i ∧ e.2 ∉ Y)).card

private def fval {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ) (b : Fin n → ℕ)
    (Y : Finset (Fin n)) : ℕ :=
  (∑ j ∈ Y, b j) + ∑ i : Fin m, min (a i) (dval E i Y)

private def cval {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ) (b : Fin n → ℕ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) : ℕ :=
  (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) + (E.filter fun e => e.1 ∉ X ∧ e.2 ∉ Y).card

private lemma dval_filter {m n : ℕ} (E : Finset (Fin m × Fin n)) (i : Fin m) (Y : Finset (Fin n)) :
    dval E i Y = ((E.filter (fun e => e.1 = i)).filter (fun e => e.2 ∉ Y)).card := by
  unfold dval
  rw [Finset.filter_filter]

private lemma dval_inter_union {m n : ℕ} (E : Finset (Fin m × Fin n)) (i : Fin m)
    (Y1 Y2 : Finset (Fin n)) :
    dval E i (Y1 ∩ Y2) + dval E i (Y1 ∪ Y2) = dval E i Y1 + dval E i Y2 := by
  rw [dval_filter, dval_filter, dval_filter, dval_filter]
  set N := E.filter (fun e => e.1 = i) with hN
  have hU : N.filter (fun e => e.2 ∉ Y1) ∪ N.filter (fun e => e.2 ∉ Y2) =
      N.filter (fun e => e.2 ∉ (Y1 ∩ Y2)) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, not_and]
    tauto
  have hI : N.filter (fun e => e.2 ∉ Y1) ∩ N.filter (fun e => e.2 ∉ Y2) =
      N.filter (fun e => e.2 ∉ (Y1 ∪ Y2)) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_union, not_or]
    tauto
  rw [← hU, ← hI]
  exact Finset.card_union_add_card_inter _ _

private lemma dval_mono {m n : ℕ} (E : Finset (Fin m × Fin n)) (i : Fin m)
    {Y1 Y2 : Finset (Fin n)} (h : Y1 ⊆ Y2) : dval E i Y2 ≤ dval E i Y1 := by
  unfold dval
  refine Finset.card_le_card ?_
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.1, fun h2 => he.2.2 (h h2)⟩

private lemma min_modular (a p q r s : ℕ) (hpq : p + q = r + s) (hs1 : s ≤ p) (hs2 : s ≤ q)
    (hp1 : p ≤ r) (hp2 : q ≤ r) :
    min a r + min a s ≤ min a p + min a q := by
  have key : ∀ (p q : ℕ), s ≤ p → s ≤ q → p ≤ r → q ≤ r → p ≤ q → p + q = r + s →
      min a r + min a s ≤ min a p + min a q := by
    intro p q hs1 hs2 hp1 hp2 hle hpq
    by_cases hA : a ≤ p
    · have h1 : min a p = a := min_eq_left hA
      have h2 : min a q = a := min_eq_left (le_trans hA hle)
      have h3 : min a r = a := min_eq_left (le_trans hA hp1)
      have h4 : min a s ≤ a := min_le_left _ _
      omega
    · have hpa : p < a := by omega
      by_cases hB : a ≤ q
      · have h2 : min a q = a := min_eq_left hB
        have h1 : min a p = p := min_eq_right (le_of_lt hpa)
        have h4 : min a s = s := min_eq_right (le_trans hs1 (le_of_lt hpa))
        have h3 : min a r ≤ a := min_le_left _ _
        omega
      · have hqa : q < a := by omega
        have h1 : min a p = p := min_eq_right (le_of_lt hpa)
        have h2 : min a q = q := min_eq_right (le_of_lt hqa)
        have h3 : min a r ≤ r := min_le_right _ _
        have h4 : min a s ≤ s := min_le_right _ _
        omega
  rcases le_total p q with hle | hle
  · exact key p q hs1 hs2 hp1 hp2 hle hpq
  · have := key q p hs2 hs1 hp2 hp1 hle (by omega)
    omega

private lemma fval_submod {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ)
    (b : Fin n → ℕ) (Y1 Y2 : Finset (Fin n)) :
    fval E a b (Y1 ∩ Y2) + fval E a b (Y1 ∪ Y2) ≤ fval E a b Y1 + fval E a b Y2 := by
  unfold fval
  have hb : (∑ j ∈ Y1 ∩ Y2, b j) + (∑ j ∈ Y1 ∪ Y2, b j) =
      (∑ j ∈ Y1, b j) + (∑ j ∈ Y2, b j) := by
    rw [add_comm, Finset.sum_union_inter]
  have hi : (∑ i : Fin m, min (a i) (dval E i (Y1 ∩ Y2))) +
      (∑ i : Fin m, min (a i) (dval E i (Y1 ∪ Y2))) ≤
      (∑ i : Fin m, min (a i) (dval E i Y1)) +
      (∑ i : Fin m, min (a i) (dval E i Y2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact min_modular (a i) (dval E i Y1) (dval E i Y2) (dval E i (Y1 ∩ Y2))
      (dval E i (Y1 ∪ Y2)) (dval_inter_union E i Y1 Y2).symm
      (dval_mono E i Finset.subset_union_left) (dval_mono E i Finset.subset_union_right)
      (dval_mono E i Finset.inter_subset_left) (dval_mono E i Finset.inter_subset_right)
  omega

private lemma avoid_eq_sum {m n : ℕ} (E : Finset (Fin m × Fin n)) (X : Finset (Fin m))
    (Y : Finset (Fin n)) :
    (E.filter fun e => e.1 ∉ X ∧ e.2 ∉ Y).card = ∑ i ∈ Finset.univ \ X, dval E i Y := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin n => e.1)
    (s := E.filter fun e => e.1 ∉ X ∧ e.2 ∉ Y) (t := Finset.univ \ X)]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [dval_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi ⊢
    constructor
    · rintro ⟨⟨he, hx, hy⟩, h1⟩
      exact ⟨⟨he, h1⟩, hy⟩
    · rintro ⟨⟨he, h1⟩, hy⟩
      exact ⟨⟨he, by rw [h1]; exact hi, hy⟩, h1⟩
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp he).2.1

private lemma cval_eq_sum {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ) (b : Fin n → ℕ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    cval E a b X Y = (∑ j ∈ Y, b j) + (∑ i ∈ X, a i) + ∑ i ∈ Finset.univ \ X, dval E i Y := by
  unfold cval
  rw [avoid_eq_sum]
  omega

private lemma sum_split_X {m : ℕ} (X : Finset (Fin m)) (f : Fin m → ℕ) :
    (∑ i : Fin m, f i) = (∑ i ∈ X, f i) + ∑ i ∈ Finset.univ \ X, f i := by
  rw [← Finset.sum_union (by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha)]
  congr 1
  ext i
  simp

private lemma fval_le_cval {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ) (b : Fin n → ℕ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    fval E a b Y ≤ cval E a b X Y := by
  rw [cval_eq_sum, fval, sum_split_X X (fun i => min (a i) (dval E i Y))]
  have h1 : (∑ i ∈ X, min (a i) (dval E i Y)) ≤ ∑ i ∈ X, a i :=
    Finset.sum_le_sum (fun i _ => min_le_left _ _)
  have h2 : (∑ i ∈ Finset.univ \ X, min (a i) (dval E i Y)) ≤
      ∑ i ∈ Finset.univ \ X, dval E i Y :=
    Finset.sum_le_sum (fun i _ => min_le_right _ _)
  omega

private lemma exists_cval_eq_fval {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ)
    (b : Fin n → ℕ) (Y : Finset (Fin n)) :
    ∃ X : Finset (Fin m), cval E a b X Y = fval E a b Y := by
  refine ⟨Finset.univ.filter (fun i => a i ≤ dval E i Y), ?_⟩
  set X := Finset.univ.filter (fun i => a i ≤ dval E i Y)
  rw [cval_eq_sum, fval, sum_split_X X (fun i => min (a i) (dval E i Y))]
  have h1 : (∑ i ∈ X, min (a i) (dval E i Y)) = ∑ i ∈ X, a i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact min_eq_left hi
  have h2 : (∑ i ∈ Finset.univ \ X, min (a i) (dval E i Y)) =
      ∑ i ∈ Finset.univ \ X, dval E i Y := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [X, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : ¬ a i ≤ dval E i Y := hi
    exact min_eq_right (le_of_lt (lt_of_not_ge this))
  omega

private lemma cval_eq_fval_imp {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ)
    (b : Fin n → ℕ) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (h : cval E a b X Y = fval E a b Y) :
    ∀ i ∈ X, a i ≤ dval E i Y := by
  intro i hi
  rw [cval_eq_sum, fval, sum_split_X X (fun i => min (a i) (dval E i Y))] at h
  have h1 : (∑ i ∈ X, min (a i) (dval E i Y)) ≤ ∑ i ∈ X, a i :=
    Finset.sum_le_sum (fun j _ => min_le_left _ _)
  have h2 : (∑ i ∈ Finset.univ \ X, min (a i) (dval E i Y)) ≤
      ∑ i ∈ Finset.univ \ X, dval E i Y :=
    Finset.sum_le_sum (fun j _ => min_le_right _ _)
  have heq : (∑ i ∈ X, min (a i) (dval E i Y)) = ∑ i ∈ X, a i := by omega
  have hall := (Finset.sum_eq_sum_iff_of_le
    (fun j _ => min_le_left (a j) (dval E j Y))).mp heq i hi
  have := min_le_right (a i) (dval E i Y)
  omega

private lemma hz63_forward (m n K : ℕ) (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ)
    (b : Fin n → ℕ) (F : Finset (Fin m × Fin n)) (hFE : F ⊆ E) (hK : K ≤ F.card)
    (hA : ∀ i, (F.filter fun e => e.1 = i).card ≤ a i)
    (hB : ∀ j, (F.filter fun e => e.2 = j).card ≤ b j)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    K ≤ (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) +
      (E.filter fun e => e.1 ∉ X ∧ e.2 ∉ Y).card := by
  classical
  have h1 : (F.filter (fun e : Fin m × Fin n => e.1 ∈ X)).card +
      (F.filter (fun e : Fin m × Fin n => e.1 ∉ X)).card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F)
      (p := fun e : Fin m × Fin n => e.1 ∈ X)
  have h2 : (F.filter (fun e : Fin m × Fin n => e.1 ∉ X ∧ e.2 ∈ Y)).card +
      (F.filter (fun e : Fin m × Fin n => e.1 ∉ X ∧ e.2 ∉ Y)).card =
      (F.filter (fun e : Fin m × Fin n => e.1 ∉ X)).card := by
    have := Finset.card_filter_add_card_filter_not
      (s := F.filter (fun e : Fin m × Fin n => e.1 ∉ X))
      (p := fun e : Fin m × Fin n => e.2 ∈ Y)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    simpa only [and_comm] using this
  have hAub : (F.filter (fun e : Fin m × Fin n => e.1 ∈ X)).card ≤ ∑ i ∈ X, a i := by
    have hfib : (F.filter (fun e : Fin m × Fin n => e.1 ∈ X)).card =
        ∑ i ∈ X, (F.filter (fun e : Fin m × Fin n => e.1 = i)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin n => e.1)
        (s := F.filter (fun e : Fin m × Fin n => e.1 ∈ X)) (t := X)]
      · refine Finset.sum_congr rfl ?_
        intro i hi
        congr 1
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, _⟩, h2⟩
          exact ⟨he, h2⟩
        · rintro ⟨he, h2⟩
          exact ⟨⟨he, by rw [h2]; exact hi⟩, h2⟩
      · intro e he
        exact (Finset.mem_filter.mp he).2
    rw [hfib]
    exact Finset.sum_le_sum (fun i _ => hA i)
  have hBub : (F.filter (fun e : Fin m × Fin n => e.1 ∉ X ∧ e.2 ∈ Y)).card ≤
      ∑ j ∈ Y, b j := by
    have hsub : (F.filter (fun e : Fin m × Fin n => e.1 ∉ X ∧ e.2 ∈ Y)).card ≤
        (F.filter (fun e : Fin m × Fin n => e.2 ∈ Y)).card := by
      refine Finset.card_le_card ?_
      intro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.2⟩
    have hfib : (F.filter (fun e : Fin m × Fin n => e.2 ∈ Y)).card =
        ∑ j ∈ Y, (F.filter (fun e : Fin m × Fin n => e.2 = j)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin n => e.2)
        (s := F.filter (fun e : Fin m × Fin n => e.2 ∈ Y)) (t := Y)]
      · refine Finset.sum_congr rfl ?_
        intro j hj
        congr 1
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, _⟩, h2⟩
          exact ⟨he, h2⟩
        · rintro ⟨he, h2⟩
          exact ⟨⟨he, by rw [h2]; exact hj⟩, h2⟩
      · intro e he
        exact (Finset.mem_filter.mp he).2
    calc (F.filter (fun e : Fin m × Fin n => e.1 ∉ X ∧ e.2 ∈ Y)).card
        ≤ (F.filter (fun e : Fin m × Fin n => e.2 ∈ Y)).card := hsub
      _ = ∑ j ∈ Y, (F.filter (fun e : Fin m × Fin n => e.2 = j)).card := hfib
      _ ≤ ∑ j ∈ Y, b j := Finset.sum_le_sum (fun j _ => hB j)
  have hCub : (F.filter (fun e : Fin m × Fin n => e.1 ∉ X ∧ e.2 ∉ Y)).card ≤
      (E.filter fun e => e.1 ∉ X ∧ e.2 ∉ Y).card :=
    Finset.card_le_card (Finset.filter_subset_filter
      (p := fun e : Fin m × Fin n => e.1 ∉ X ∧ e.2 ∉ Y) hFE)
  omega

private lemma fval_erase {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ)
    (b : Fin n → ℕ) (Y : Finset (Fin n)) (j : Fin n) (hj : j ∈ Y) :
    fval E a b (Y.erase j) + b j = fval E a b Y +
      (Finset.univ.filter (fun i : Fin m => (i, j) ∈ E ∧ dval E i Y < a i)).card := by
  unfold fval
  have hb : (∑ j' ∈ Y.erase j, b j') + b j = ∑ j' ∈ Y, b j' := by
    rw [add_comm]
    exact Finset.add_sum_erase Y b hj
  have hbr : (∑ j' ∈ Y.erase j, b j') + (∑ i : Fin m, min (a i) (dval E i (Y.erase j))) + b j
      = (∑ j' ∈ Y.erase j, b j') + b j +
        (∑ i : Fin m, min (a i) (dval E i (Y.erase j))) := by
    rw [add_assoc, add_comm (∑ i : Fin m, min (a i) (dval E i (Y.erase j))) (b j), ← add_assoc]
  rw [hbr, hb, add_assoc]
  congr 1
  have hdval : ∀ i : Fin m, dval E i (Y.erase j) =
      dval E i Y + (if (i, j) ∈ E then 1 else 0) := by
    intro i
    unfold dval
    have hset : E.filter (fun e => e.1 = i ∧ e.2 ∉ Y.erase j) =
        E.filter (fun e => e.1 = i ∧ e.2 ∉ Y) ∪
          E.filter (fun e => e.1 = i ∧ e.2 = j) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he, h1, h2⟩
        by_cases h3 : e.2 = j
        · exact Or.inr ⟨he, h1, h3⟩
        · refine Or.inl ⟨he, h1, fun hY => h2 ?_⟩
          exact Finset.mem_erase.mpr ⟨h3, hY⟩
      · rintro (⟨he, h1, h2⟩ | ⟨he, h1, h3⟩)
        · refine ⟨he, h1, fun hmem => ?_⟩
          exact h2 (Finset.mem_erase.mp hmem).2
        · refine ⟨he, h1, fun hmem => ?_⟩
          exact (Finset.mem_erase.mp hmem).1 h3
    rw [hset, Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter] at he1 he2
      exact he1.2.2 (by rw [he2.2.2]; exact hj))]
    congr 1
    by_cases hij : (i, j) ∈ E
    · rw [if_pos hij]
      have hsingle : E.filter (fun e => e.1 = i ∧ e.2 = j) = {(i, j)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨he, h1, h2⟩
          exact Prod.ext h1 h2
        · rintro rfl
          exact ⟨hij, rfl, rfl⟩
      rw [hsingle, Finset.card_singleton]
    · rw [if_neg hij]
      have hempty : E.filter (fun e => e.1 = i ∧ e.2 = j) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨he, h1, h2⟩
        exact hij (by rw [← h1, ← h2]; exact he)
      rw [hempty, Finset.card_empty]
  have hterm : ∀ i : Fin m, min (a i) (dval E i (Y.erase j)) =
      min (a i) (dval E i Y) + (if (i, j) ∈ E ∧ dval E i Y < a i then 1 else 0) := by
    intro i
    rw [hdval i]
    by_cases hij : (i, j) ∈ E
    · rw [if_pos hij]
      by_cases hlt : dval E i Y < a i
      · rw [if_pos ⟨hij, hlt⟩]
        have h1 : dval E i Y + 1 ≤ a i := by omega
        rw [min_eq_right h1, min_eq_right (le_of_lt hlt)]
      · rw [if_neg (fun h => hlt h.2)]
        have h1 : a i ≤ dval E i Y := by omega
        rw [min_eq_left (by omega : a i ≤ dval E i Y + 1), min_eq_left h1]
        simp
    · rw [if_neg hij, if_neg (fun h => hij h.1)]
      simp
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_boole]
  simp

private lemma fval_le_erase_imp {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ)
    (b : Fin n → ℕ) (Y : Finset (Fin n)) (j : Fin n) (hj : j ∈ Y)
    (h : fval E a b Y ≤ fval E a b (Y.erase j)) :
    b j ≤ (Finset.univ.filter (fun i : Fin m => (i, j) ∈ E ∧ dval E i Y < a i)).card := by
  have := fval_erase E a b Y j hj
  omega

private lemma exists_pos_edge {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ)
    (b : Fin n → ℕ) (K : ℕ) (hK : 0 < K) (hf : ∀ Y : Finset (Fin n), K ≤ fval E a b Y) :
    ∃ e ∈ E, 1 ≤ a e.1 ∧ 1 ≤ b e.2 := by
  classical
  by_contra h
  have hne : ∀ e ∈ E, a e.1 = 0 ∨ b e.2 = 0 := by
    intro e he
    by_cases ha : a e.1 = 0
    · exact Or.inl ha
    · right
      by_contra hb
      exact h ⟨e, he, by omega, by omega⟩
  set Y0 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => b j = 0) with hY0
  have hY0b : (∑ j ∈ Y0, b j) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    exact (Finset.mem_filter.mp hj).2
  have hterm : ∀ i : Fin m, min (a i) (dval E i Y0) = 0 := by
    intro i
    by_cases hai : a i = 0
    · simp [hai]
    · have hd : dval E i Y0 = 0 := by
        unfold dval
        have hempty : E.filter (fun e : Fin m × Fin n => e.1 = i ∧ e.2 ∉ Y0) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨he, h1, h2⟩
          rcases hne e he with h0 | h0
          · exact hai (by rw [← h1]; exact h0)
          · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        rw [hempty, Finset.card_empty]
      simp [hd]
  have hzero : fval E a b Y0 = 0 := by
    rw [fval, hY0b, zero_add]
    exact Finset.sum_eq_zero (fun i _ => hterm i)
  have := hf Y0
  omega

private lemma exists_uncovered {m n : ℕ} (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ)
    (b : Fin n → ℕ) (K : ℕ) (hK : 0 < K) (hf : ∀ Y : Finset (Fin n), K ≤ fval E a b Y) :
    ∃ e ∈ E, 1 ≤ a e.1 ∧ 1 ≤ b e.2 ∧
      ∀ Y : Finset (Fin n), fval E a b Y = K → e.2 ∈ Y → dval E e.1 Y < a e.1 := by
  classical
  obtain ⟨e0, he0E, hae0, hbe0⟩ := exists_pos_edge E a b K hK hf
  set Tj : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun Y : Finset (Fin n) => fval E a b Y = K ∧ e0.2 ∈ Y) with hTj
  by_cases hne : Tj.Nonempty
  · obtain ⟨Ys, hYsT, hYsMax⟩ := Finset.exists_max_image Tj
      (fun Y : Finset (Fin n) => (Finset.univ \ Y).card) hne
    have hYsT' : fval E a b Ys = K ∧ e0.2 ∈ Ys := by
      simpa [hTj] using hYsT
    have hclos : ∀ Y ∈ Tj, fval E a b (Ys ∩ Y) = K := by
      intro Y hYT
      have hYT' : fval E a b Y = K ∧ e0.2 ∈ Y := by simpa [hTj] using hYT
      have h2 : fval E a b Y = K := hYT'.1
      have hs := fval_submod E a b Ys Y
      have h3 := hf (Ys ∩ Y)
      have h4 := hf (Ys ∪ Y)
      omega
    have hmem : ∀ Y ∈ Tj, Ys ∩ Y ∈ Tj := by
      intro Y hYT
      have hYT' : fval E a b Y = K ∧ e0.2 ∈ Y := by simpa [hTj] using hYT
      have h2 : e0.2 ∈ Y := hYT'.2
      have hfK : fval E a b (Ys ∩ Y) = K := hclos Y hYT
      have hin : e0.2 ∈ Ys ∩ Y := Finset.mem_inter.mpr ⟨hYsT'.2, h2⟩
      simp only [hTj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hfK, hin⟩
    have hsub : ∀ Y ∈ Tj, Ys ⊆ Y := by
      intro Y hYT
      have hincl : Finset.univ \ Ys ⊆ Finset.univ \ (Ys ∩ Y) := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        intro h2
        exact hx (Finset.mem_inter.mp h2).1
      have hmax := hYsMax (Ys ∩ Y) (hmem Y hYT)
      have heqcard : (Finset.univ \ Ys).card = (Finset.univ \ (Ys ∩ Y)).card :=
        le_antisymm (Finset.card_le_card hincl) hmax
      have heq : Finset.univ \ Ys = Finset.univ \ (Ys ∩ Y) :=
        Finset.eq_of_subset_of_card_le hincl (le_of_eq heqcard.symm)
      intro a ha
      have hna : a ∉ Finset.univ \ Ys := by simp [ha]
      have hnb : a ∉ Finset.univ \ (Ys ∩ Y) := by rw [← heq]; exact hna
      have hmem' : a ∈ Ys ∩ Y := by
        simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hnb
      exact (Finset.mem_inter.mp hmem').2
    have hYsK : fval E a b Ys = K := hYsT'.1
    have hle_erase : fval E a b Ys ≤ fval E a b (Ys.erase e0.2) := by
      rw [hYsK]
      exact hf _
    have hcount := fval_le_erase_imp E a b Ys e0.2 hYsT'.2 hle_erase
    have hpos : 0 < (Finset.univ.filter
        (fun i : Fin m => (i, e0.2) ∈ E ∧ dval E i Ys < a i)).card := by
      omega
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0
    refine ⟨(i0, e0.2), hi0.1, ?_, hbe0, ?_⟩
    · show 1 ≤ a i0
      have := hi0.2
      omega
    · intro Y hY hjem
      have hYT : Y ∈ Tj := by
        simp only [hTj, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hY, hjem⟩
      have hsubY : Ys ⊆ Y := hsub Y hYT
      have := dval_mono E i0 hsubY
      show dval E i0 Y < a i0
      omega
  · refine ⟨e0, he0E, hae0, hbe0, ?_⟩
    intro Y hY hjem
    have hYT : Y ∈ Tj := by
      simp only [hTj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hY, hjem⟩
    exact absurd ⟨Y, hYT⟩ hne

theorem Conjectures.Goldbach.Hpz63aQuota : ((by
  classical
  exact
    ∀ (m n K : ℕ) (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ) (b : Fin n → ℕ),
      (∃ F ⊆ E, K ≤ F.card ∧
        (∀ i, (F.filter fun e => e.1 = i).card ≤ a i) ∧
        (∀ j, (F.filter fun e => e.2 = j).card ≤ b j)) ↔
      ∀ (X : Finset (Fin m)) (Y : Finset (Fin n)),
        K ≤ (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) + (E.filter fun e => e.1 ∉ X ∧ e.2 ∉ Y).card
)) := by
  intro m n K E a b
  constructor
  · rintro ⟨F, hFE, hK, hA, hB⟩
    intro X Y
    exact hz63_forward m n K E a b F hFE hK hA hB X Y
  · intro H
    have main : ∀ (K : ℕ) (E : Finset (Fin m × Fin n)) (a : Fin m → ℕ) (b : Fin n → ℕ),
        (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)),
            K ≤ (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) +
              (E.filter fun e => e.1 ∉ X ∧ e.2 ∉ Y).card) →
        ∃ F ⊆ E, K ≤ F.card ∧
          (∀ i, (F.filter fun e => e.1 = i).card ≤ a i) ∧
          (∀ j, (F.filter fun e => e.2 = j).card ≤ b j) := by
      intro K
      induction K with
      | zero =>
        intro E a b _
        exact ⟨∅, Finset.empty_subset E, by simp⟩
      | succ K ih =>
        intro E a b H
        have hf : ∀ Y : Finset (Fin n), K + 1 ≤ fval E a b Y := by
          intro Y
          obtain ⟨X, hX⟩ := exists_cval_eq_fval E a b Y
          rw [← hX]
          exact H X Y
        obtain ⟨e, heE, hae, hbe, hunc⟩ :=
          exists_uncovered E a b (K + 1) (Nat.succ_pos K) hf
        set a' : Fin m → ℕ := Function.update a e.1 (a e.1 - 1) with ha'
        set b' : Fin n → ℕ := Function.update b e.2 (b e.2 - 1) with hb'
        have hsum_a : ∀ X : Finset (Fin m),
            (∑ i ∈ X, a' i) + (if e.1 ∈ X then 1 else 0) = ∑ i ∈ X, a i := by
          intro X
          by_cases hx : e.1 ∈ X
          · rw [if_pos hx]
            rw [ha', Finset.sum_update_of_mem hx, Finset.sdiff_singleton_eq_erase]
            have h2 := Finset.sum_erase_add X a hx
            omega
          · rw [if_neg hx]
            have h0 : ∀ i ∈ X, a' i = a i := by
              intro i hiX
              have hne : e.1 ≠ i := fun h => hx (h ▸ hiX)
              rw [ha']
              have hne' : i ≠ e.1 := fun h => hne h.symm
              simp [Function.update, hne, hne']
            rw [Finset.sum_congr rfl h0, add_zero]
        have hsum_b : ∀ Y : Finset (Fin n),
            (∑ j ∈ Y, b' j) + (if e.2 ∈ Y then 1 else 0) = ∑ j ∈ Y, b j := by
          intro Y
          by_cases hy : e.2 ∈ Y
          · rw [if_pos hy]
            rw [hb', Finset.sum_update_of_mem hy, Finset.sdiff_singleton_eq_erase]
            have h2 := Finset.sum_erase_add Y b hy
            omega
          · rw [if_neg hy]
            have h0 : ∀ j ∈ Y, b' j = b j := by
              intro j hjY
              have hne : e.2 ≠ j := fun h => hy (h ▸ hjY)
              rw [hb']
              have hne' : j ≠ e.2 := fun h => hne h.symm
              simp [Function.update, hne, hne']
            rw [Finset.sum_congr rfl h0, add_zero]
        have hcard : ∀ (X : Finset (Fin m)) (Y : Finset (Fin n)),
            ((E.erase e).filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).card +
              (if e.1 ∉ X ∧ e.2 ∉ Y then 1 else 0) =
              (E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).card := by
          intro X Y
          by_cases hp : e.1 ∉ X ∧ e.2 ∉ Y
          · rw [if_pos hp]
            have hef : e ∈ E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y) :=
              Finset.mem_filter.mpr ⟨heE, hp⟩
            have h1 : ((E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).erase e).card
                + 1 = (E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).card :=
              Finset.card_erase_add_one hef
            rwa [← Finset.filter_erase] at h1
          · rw [if_neg hp]
            have h1 : (E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).erase e =
                E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y) := by
              refine Finset.erase_eq_of_notMem ?_
              intro hmem
              exact hp (Finset.mem_filter.mp hmem).2
            rw [Finset.filter_erase, h1, add_zero]
        have H' : ∀ X Y, K ≤ (∑ i ∈ X, a' i) + (∑ j ∈ Y, b' j) +
            ((E.erase e).filter fun e' => e'.1 ∉ X ∧ e'.2 ∉ Y).card := by
          intro X Y
          have hS : (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) +
              (E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).card =
              ((∑ i ∈ X, a' i) + (∑ j ∈ Y, b' j) +
                ((E.erase e).filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).card) +
              ((if e.1 ∈ X then 1 else 0) + (if e.2 ∈ Y then 1 else 0) +
                (if e.1 ∉ X ∧ e.2 ∉ Y then 1 else 0)) := by
            have h1 := hsum_a X
            have h2 := hsum_b Y
            have h3 := hcard X Y
            omega
          have hc := H X Y
          by_cases hbad : e.1 ∈ X ∧ e.2 ∈ Y
          · have ht : (if e.1 ∈ X then 1 else 0) + (if e.2 ∈ Y then 1 else 0) +
                (if e.1 ∉ X ∧ e.2 ∉ Y then 1 else 0) = 2 := by
              simp [hbad.1, hbad.2]
            have hgt : K + 1 < (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) +
                (E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).card := by
              rcases lt_or_eq_of_le hc with hlt | heq
              · exact hlt
              · exfalso
                have h1 : fval E a b Y ≤ (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) +
                    (E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).card :=
                  fval_le_cval E a b X Y
                have hfe : fval E a b Y = K + 1 := by
                  have h0 := hf Y
                  omega
                have heq' : cval E a b X Y = fval E a b Y := by
                  show (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) +
                    (E.filter (fun e' : Fin m × Fin n => e'.1 ∉ X ∧ e'.2 ∉ Y)).card =
                    fval E a b Y
                  omega
                have hopt := cval_eq_fval_imp E a b X Y heq'
                have h2 := hopt e.1 hbad.1
                have h3 := hunc Y hfe hbad.2
                omega
            omega
          · have ht : (if e.1 ∈ X then 1 else 0) + (if e.2 ∈ Y then 1 else 0) +
                (if e.1 ∉ X ∧ e.2 ∉ Y then 1 else 0) = 1 := by
              by_cases hx : e.1 ∈ X <;> by_cases hy : e.2 ∈ Y
              · exact absurd ⟨hx, hy⟩ hbad
              · simp [hx, hy]
              · simp [hx, hy]
              · simp [hx, hy]
            omega
        obtain ⟨F', hF'sub, hF'card, hF'A, hF'B⟩ := ih (E.erase e) a' b' H'
        refine ⟨insert e F', ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact heE
          · exact Finset.mem_of_subset (Finset.erase_subset e E) (hF'sub hx)
        · have hnot : e ∉ F' := fun h => (Finset.mem_erase.mp (hF'sub h)).1 rfl
          rw [Finset.card_insert_of_notMem hnot]
          omega
        · intro i
          rw [Finset.filter_insert]
          by_cases hi : e.1 = i
          · rw [if_pos hi]
            have hnot : e ∉ F'.filter (fun e' : Fin m × Fin n => e'.1 = i) := by
              intro hmem
              exact (Finset.mem_erase.mp (hF'sub (Finset.mem_filter.mp hmem).1)).1 rfl
            rw [Finset.card_insert_of_notMem hnot]
            have h1 := hF'A i
            have h2 : a' i = a i - 1 := by
              rw [ha', hi]
              simp
            have h3 : 1 ≤ a i := by rw [← hi]; exact hae
            omega
          · rw [if_neg hi]
            have h1 := hF'A i
            have h2 : a' i = a i := by
              rw [ha']
              have hne : e.1 ≠ i := hi
              have hne' : i ≠ e.1 := fun h => hne h.symm
              simp [Function.update, hne, hne']
            omega
        · intro j
          rw [Finset.filter_insert]
          by_cases hj : e.2 = j
          · rw [if_pos hj]
            have hnot : e ∉ F'.filter (fun e' : Fin m × Fin n => e'.2 = j) := by
              intro hmem
              exact (Finset.mem_erase.mp (hF'sub (Finset.mem_filter.mp hmem).1)).1 rfl
            rw [Finset.card_insert_of_notMem hnot]
            have h1 := hF'B j
            have h2 : b' j = b j - 1 := by
              rw [hb', hj]
              simp
            have h3 : 1 ≤ b j := by rw [← hj]; exact hbe
            omega
          · rw [if_neg hj]
            have h1 := hF'B j
            have h2 : b' j = b j := by
              rw [hb']
              have hne : e.2 ≠ j := hj
              have hne' : j ≠ e.2 := fun h => hne h.symm
              simp [Function.update, hne, hne']
            omega
    exact main K E a b H
