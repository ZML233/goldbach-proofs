import Mathlib

namespace Jz04Proof

open Finset
open scoped Classical

noncomputable section

private def orient (D U : Finset ℕ) (x : ℕ) : Finset ℕ :=
  if x ∈ U then U else D \ U

private lemma orient_subset {D U : Finset ℕ} {x : ℕ} (hU : U ⊆ D) :
    orient D U x ⊆ D := by
  unfold orient
  split_ifs
  · exact hU
  · exact sdiff_subset

private lemma mem_orient_self {D U : Finset ℕ} {x : ℕ} (hx : x ∈ D) :
    x ∈ orient D U x := by
  unfold orient
  split_ifs with h
  · exact h
  · exact mem_sdiff.mpr ⟨hx, h⟩

private lemma sep_iff_notMem_orient {D U : Finset ℕ} {x y : ℕ} (hy : y ∈ D) :
    (x ∈ U ↔ y ∉ U) ↔ y ∉ orient D U x := by
  unfold orient
  split_ifs with h
  · simp [h]
  · simp [h, hy]

private lemma balanced_iff_orient {D U : Finset ℕ} {x : ℕ} (hU : U ⊆ D) (m : ℕ → ℝ) :
    2 * (∑ u ∈ U, m u) = ∑ u ∈ D, m u ↔ 2 * (∑ u ∈ orient D U x, m u) = ∑ u ∈ D, m u := by
  unfold orient
  split_ifs
  · rfl
  · have h := Finset.sum_sdiff hU (f := m)
    constructor <;> intro h1 <;> linarith

private def pieceWeight {k : ℕ} (D : Finset ℕ) (cls : ℕ → Fin k) (w : Fin k → ℝ) (u : ℕ) : ℝ :=
  w (cls u) / ((D.filter fun v => cls v = cls u).card : ℝ)

private lemma pieceWeight_pos {k : ℕ} {D : Finset ℕ} {cls : ℕ → Fin k} {w : Fin k → ℝ}
    (hw : ∀ i, (D.filter fun v => cls v = i).Nonempty → 0 < w i) :
    ∀ u ∈ D, 0 < pieceWeight D cls w u := by
  intro u hu
  have hne : (D.filter fun v => cls v = cls u).Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  exact div_pos (hw (cls u) hne) (Nat.cast_pos.mpr hne.card_pos)

private lemma sum_pieceWeight_filter {k : ℕ} {D : Finset ℕ} {cls : ℕ → Fin k} {w : Fin k → ℝ}
    (hw0 : ∀ i, D.filter (fun v => cls v = i) = ∅ → w i = 0)
    (I : Finset (Fin k)) :
    (∑ u ∈ D.filter (fun v => cls v ∈ I), pieceWeight D cls w u) = ∑ i ∈ I, w i := by
  have hpart : D.filter (fun v => cls v ∈ I) = I.biUnion (fun i => D.filter fun v => cls v = i) := by
    ext u
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hu, hI⟩; exact ⟨cls u, hI, hu, rfl⟩
    · rintro ⟨i, hI, hu, heq⟩; exact ⟨hu, heq ▸ hI⟩
  have hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (D.filter fun v => cls v = i) (D.filter fun v => cls v = j) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun u h1 h2 => hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hne : (D.filter fun v => cls v = i).Nonempty
  · have hval : ∀ u ∈ D.filter (fun v => cls v = i),
        pieceWeight D cls w u = w i / ((D.filter fun v => cls v = i).card : ℝ) := by
      intro u hu
      unfold pieceWeight
      rw [(mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((D.filter fun v => cls v = i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    exact mul_div_cancel₀ (w i) hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty, hw0 i hne]

private lemma branch_subset_orient
    {D A B C U : Finset ℕ} {x : ℕ}
    (hx : x ∈ D)
    (hAD : A ⊆ D) (hBD : B ⊆ D) (hCD : C ⊆ D) (hUD : U ⊆ D)
    (hxA : x ∈ A) (hxB : x ∈ B) (hxC : x ∈ C)
    (hAB : A ∩ B = {x}) (hAC : A ∩ C = {x}) (hBC : B ∩ C = {x})
    (hno4 : ¬ ∃ m : ℕ → ℝ, (∀ u ∈ D, 0 < m u) ∧
      2 * (∑ u ∈ A, m u) = ∑ u ∈ D, m u ∧
      2 * (∑ u ∈ B, m u) = ∑ u ∈ D, m u ∧
      2 * (∑ u ∈ C, m u) = ∑ u ∈ D, m u ∧
      2 * (∑ u ∈ U, m u) = ∑ u ∈ D, m u)
    (hOin : ((D \ (A ∪ B ∪ C)) ∩ orient D U x).Nonempty)
    (hOout : ((D \ (A ∪ B ∪ C)) \ orient D U x).Nonempty)
    (hAout : (A.erase x \ orient D U x).Nonempty)
    (hCout : (C.erase x \ orient D U x).Nonempty) :
    B ⊆ orient D U x := by
  set V := orient D U x
  have hxV : x ∈ V := mem_orient_self hx
  have hVD : V ⊆ D := orient_subset hUD
  by_contra hnot
  have hBout : (B.erase x \ V).Nonempty := by
    obtain ⟨w, hwB, hwV⟩ := Finset.not_subset.mp hnot
    have hwx : w ≠ x := fun h => hwV (h ▸ hxV)
    exact ⟨w, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwx, hwB⟩, hwV⟩⟩
  have hnotAB : ∀ u, u ≠ x → u ∈ A → u ∉ B := fun u hux huA huB =>
    hux (mem_singleton.mp (hAB ▸ mem_inter.mpr ⟨huA, huB⟩))
  have hnotAC : ∀ u, u ≠ x → u ∈ A → u ∉ C := fun u hux huA huC =>
    hux (mem_singleton.mp (hAC ▸ mem_inter.mpr ⟨huA, huC⟩))
  have hnotBC : ∀ u, u ≠ x → u ∈ B → u ∉ C := fun u hux huB huC =>
    hux (mem_singleton.mp (hBC ▸ mem_inter.mpr ⟨huB, huC⟩))
  let cls : ℕ → Fin 9 := fun u =>
    if u = x then 0
    else if u ∈ A then (if u ∈ V then 1 else 2)
    else if u ∈ B then (if u ∈ V then 3 else 4)
    else if u ∈ C then (if u ∈ V then 5 else 6)
    else if u ∈ V then 7 else 8
  let S : Fin 9 → Finset ℕ := fun i => D.filter fun v => cls v = i
  have hS0 : (S 0).Nonempty := ⟨x, mem_filter.mpr ⟨hx, by simp [cls]⟩⟩
  have hS2 : (S 2).Nonempty := by
    obtain ⟨u, hu⟩ := hAout
    obtain ⟨huA, hunV⟩ := mem_sdiff.mp hu
    obtain ⟨hux, huA'⟩ := mem_erase.mp huA
    exact ⟨u, mem_filter.mpr ⟨hAD huA', by simp [cls, hux, huA', hunV]⟩⟩
  have hS4 : (S 4).Nonempty := by
    obtain ⟨u, hu⟩ := hBout
    obtain ⟨huB, hunV⟩ := mem_sdiff.mp hu
    obtain ⟨hux, huB'⟩ := mem_erase.mp huB
    have hunA : u ∉ A := fun h => hnotAB u hux h huB'
    exact ⟨u, mem_filter.mpr ⟨hBD huB', by simp [cls, hux, hunA, huB', hunV]⟩⟩
  have hS6 : (S 6).Nonempty := by
    obtain ⟨u, hu⟩ := hCout
    obtain ⟨huC, hunV⟩ := mem_sdiff.mp hu
    obtain ⟨hux, huC'⟩ := mem_erase.mp huC
    have hunA : u ∉ A := fun h => hnotAC u hux h huC'
    have hunB : u ∉ B := fun h => hnotBC u hux h huC'
    exact ⟨u, mem_filter.mpr ⟨hCD huC', by simp [cls, hux, hunA, hunB, huC', hunV]⟩⟩
  have hS7 : (S 7).Nonempty := by
    obtain ⟨u, hu⟩ := hOin
    obtain ⟨huO, huV⟩ := mem_inter.mp hu
    obtain ⟨huD, hun⟩ := mem_sdiff.mp huO
    simp only [mem_union, not_or] at hun
    have hux : u ≠ x := fun h => hun.1.1 (h ▸ hxA)
    exact ⟨u, mem_filter.mpr ⟨huD, by simp [cls, hux, hun.1.1, hun.1.2, hun.2, huV]⟩⟩
  have hS8 : (S 8).Nonempty := by
    obtain ⟨u, hu⟩ := hOout
    obtain ⟨huO, hunV⟩ := mem_sdiff.mp hu
    obtain ⟨huD, hun⟩ := mem_sdiff.mp huO
    simp only [mem_union, not_or] at hun
    have hux : u ≠ x := fun h => hun.1.1 (h ▸ hxA)
    exact ⟨u, mem_filter.mpr ⟨huD, by simp [cls, hux, hun.1.1, hun.1.2, hun.2, hunV]⟩⟩
  let w1 : ℝ := if (S 1).Nonempty then 1 else 0
  let w3 : ℝ := if (S 3).Nonempty then 1 else 0
  let w5 : ℝ := if (S 5).Nonempty then 1 else 0
  let w7 : ℝ := 1
  let SV : ℝ := w1 + w3 + w5 + w7
  let w2 : ℝ := SV - w1
  let w4 : ℝ := SV - w3
  let w6 : ℝ := SV - w5
  let w8 : ℝ := 10
  let w0 : ℝ := w1 + w3 + w5 + 2 * w7 + w8
  let w : Fin 9 → ℝ
    | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4
    | 5 => w5 | 6 => w6 | 7 => w7 | 8 => w8
  have hw1_nn : 0 ≤ w1 := by dsimp [w1]; split_ifs <;> norm_num
  have hw3_nn : 0 ≤ w3 := by dsimp [w3]; split_ifs <;> norm_num
  have hw5_nn : 0 ≤ w5 := by dsimp [w5]; split_ifs <;> norm_num
  have hw_pos : ∀ i : Fin 9, (S i).Nonempty → 0 < w i := by
    intro i hi
    fin_cases i
    · change 0 < w0; dsimp [w0, w7, w8]; linarith
    · have h1 : (S 1).Nonempty := hi; change 0 < w1; simp [w1, h1]
    · change 0 < w2; dsimp [w2, SV, w7]; linarith
    · have h3 : (S 3).Nonempty := hi; change 0 < w3; simp [w3, h3]
    · change 0 < w4; dsimp [w4, SV, w7]; linarith
    · have h5 : (S 5).Nonempty := hi; change 0 < w5; simp [w5, h5]
    · change 0 < w6; dsimp [w6, SV, w7]; linarith
    · change 0 < w7; norm_num
    · change 0 < w8; norm_num
  have hw0_eq : ∀ i : Fin 9, S i = ∅ → w i = 0 := by
    intro i hi
    fin_cases i
    · exact absurd hi hS0.ne_empty
    · have h1 : S 1 = ∅ := hi
      change w1 = 0; simp [w1, h1]
    · exact absurd hi hS2.ne_empty
    · have h3 : S 3 = ∅ := hi
      change w3 = 0; simp [w3, h3]
    · exact absurd hi hS4.ne_empty
    · have h5 : S 5 = ∅ := hi
      change w5 = 0; simp [w5, h5]
    · exact absurd hi hS6.ne_empty
    · exact absurd hi hS7.ne_empty
    · exact absurd hi hS8.ne_empty
  let m := pieceWeight D cls w
  have hm_pos : ∀ u ∈ D, 0 < m u := pieceWeight_pos hw_pos
  have hD_eq : D = D.filter (fun v => cls v ∈ (Finset.univ : Finset (Fin 9))) := by simp
  have hA_eq : A = D.filter (fun v => cls v ∈ ({0, 1, 2} : Finset (Fin 9))) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hu
      refine ⟨hAD hu, ?_⟩
      by_cases hux : u = x
      · left; simp [cls, hux]
      · by_cases huV : u ∈ V
        · right; left; simp [cls, hux, hu, huV]
        · right; right; simp [cls, hux, hu, huV]
    · rintro ⟨_, h⟩
      by_cases hux : u = x
      · exact hux ▸ hxA
      · by_cases huA : u ∈ A
        · exact huA
        · simp only [cls, hux, huA, ↓reduceIte] at h
          split_ifs at h <;> simp at h
  have hB_eq : B = D.filter (fun v => cls v ∈ ({0, 3, 4} : Finset (Fin 9))) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hu
      refine ⟨hBD hu, ?_⟩
      by_cases hux : u = x
      · left; simp [cls, hux]
      · have hunA : u ∉ A := fun h => hnotAB u hux h hu
        by_cases huV : u ∈ V
        · right; left; simp [cls, hux, hunA, hu, huV]
        · right; right; simp [cls, hux, hunA, hu, huV]
    · rintro ⟨_, h⟩
      by_cases hux : u = x
      · exact hux ▸ hxB
      · by_cases huB : u ∈ B
        · exact huB
        · simp only [cls, hux, ↓reduceIte] at h
          split_ifs at h <;> simp at h
  have hC_eq : C = D.filter (fun v => cls v ∈ ({0, 5, 6} : Finset (Fin 9))) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hu
      refine ⟨hCD hu, ?_⟩
      by_cases hux : u = x
      · left; simp [cls, hux]
      · have hunA : u ∉ A := fun h => hnotAC u hux h hu
        have hunB : u ∉ B := fun h => hnotBC u hux h hu
        by_cases huV : u ∈ V
        · right; left; simp [cls, hux, hunA, hunB, hu, huV]
        · right; right; simp [cls, hux, hunA, hunB, hu, huV]
    · rintro ⟨_, h⟩
      by_cases hux : u = x
      · exact hux ▸ hxC
      · by_cases huC : u ∈ C
        · exact huC
        · simp only [cls, hux, ↓reduceIte] at h
          split_ifs at h <;> simp at h
  have hV_eq : V = D.filter (fun v => cls v ∈ ({0, 1, 3, 5, 7} : Finset (Fin 9))) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hu
      refine ⟨hVD hu, ?_⟩
      dsimp only [cls]
      split_ifs <;> simp
    · rintro ⟨_, h⟩
      by_cases hux : u = x
      · exact hux ▸ hxV
      · by_cases huV : u ∈ V
        · exact huV
        · simp only [cls, hux, ↓reduceIte] at h
          split_ifs at h <;> simp at h
  have hsumD : ∑ u ∈ D, m u = w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 := by
    rw [hD_eq, sum_pieceWeight_filter hw0_eq]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change w0 + (w1 + (w2 + (w3 + (w4 + (w5 + (w6 + (w7 + w8))))))) = _
    ring
  have hsumA : ∑ u ∈ A, m u = w0 + w1 + w2 := by
    rw [hA_eq, sum_pieceWeight_filter hw0_eq]; simp [w]; ring
  have hsumB : ∑ u ∈ B, m u = w0 + w3 + w4 := by
    rw [hB_eq, sum_pieceWeight_filter hw0_eq]; simp [w]; ring
  have hsumC : ∑ u ∈ C, m u = w0 + w5 + w6 := by
    rw [hC_eq, sum_pieceWeight_filter hw0_eq]; simp [w]; ring
  have hsumV : ∑ u ∈ V, m u = w0 + w1 + w3 + w5 + w7 := by
    rw [hV_eq, sum_pieceWeight_filter hw0_eq]; simp [w]; ring
  have hbalV : 2 * (∑ u ∈ V, m u) = ∑ u ∈ D, m u := by
    rw [hsumV, hsumD]; dsimp [w0, w2, w4, w6, SV]; ring
  exact hno4 ⟨m, hm_pos,
    by rw [hsumA, hsumD]; dsimp [w0, w2, w4, w6, SV]; ring,
    by rw [hsumB, hsumD]; dsimp [w0, w2, w4, w6, SV]; ring,
    by rw [hsumC, hsumD]; dsimp [w0, w2, w4, w6, SV]; ring,
    (balanced_iff_orient hUD m).mpr hbalV⟩

private lemma shared_weights (p : Fin 13 → Prop)
    (hp0 : p 0) (hp1 : p 1) (hp12 : p 12)
    (h10 : p 2 ∨ p 6) (h01 : p 3 ∨ p 7)
    (hC1 : p 5 ∨ p 7) (hC2 : p 5 ∨ p 6) :
    ∃ w : Fin 13 → ℝ,
      (∀ i, p i → 0 < w i) ∧
      (∀ i, ¬ p i → w i = 0) ∧
      2 * (w 0 + w 1 + w 2 + w 3 + w 4) =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 ∧
      2 * (w 0 + w 5 + w 6 + w 7 + w 8) =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 ∧
      2 * (w 0 + w 2 + w 4 + w 6 + w 8 + w 10 + w 12) =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 ∧
      2 * (w 0 + w 3 + w 4 + w 7 + w 8 + w 11 + w 12) =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 := by
  let w4 : ℝ := if p 4 then 1 else 0
  let w8 : ℝ := if p 8 then 1 else 0
  let w9 : ℝ := if p 9 then 1 else 0
  let w10 : ℝ := if p 10 then 1 else 0
  let w11 : ℝ := if p 11 then 1 else 0
  let w12 : ℝ := 100
  let w0 : ℝ := w9 + w10 + w11 + w12
  have h4_bd : 0 ≤ w4 ∧ w4 ≤ 1 := by dsimp [w4]; split_ifs <;> norm_num
  have h8_bd : 0 ≤ w8 ∧ w8 ≤ 1 := by dsimp [w8]; split_ifs <;> norm_num
  have h9_bd : 0 ≤ w9 ∧ w9 ≤ 1 := by dsimp [w9]; split_ifs <;> norm_num
  have h10_bd : 0 ≤ w10 ∧ w10 ≤ 1 := by dsimp [w10]; split_ifs <;> norm_num
  have h11_bd : 0 ≤ w11 ∧ w11 ≤ 1 := by dsimp [w11]; split_ifs <;> norm_num
  by_cases h5 : p 5
  · let t1 : ℝ := 10 - w10
    let t2 : ℝ := 10 - w11
    let w2 : ℝ := if p 2 ∧ p 6 then t1 / 2 else if p 2 then t1 else 0
    let w6 : ℝ := if p 2 ∧ p 6 then t1 / 2 else if p 2 then 0 else t1
    let w3 : ℝ := if p 3 ∧ p 7 then t2 / 2 else if p 3 then t2 else 0
    let w7 : ℝ := if p 3 ∧ p 7 then t2 / 2 else if p 3 then 0 else t2
    let w1 : ℝ := w6 + w8 + w10 + w12 - w3
    let w5 : ℝ := w2 + w4 + w10 + w12 - w7
    let w : Fin 13 → ℝ
      | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4
      | 5 => w5 | 6 => w6 | 7 => w7 | 8 => w8
      | 9 => w9 | 10 => w10 | 11 => w11 | 12 => w12
    have h26 : w2 + w6 = t1 := by dsimp only [w2, w6]; split_ifs <;> ring
    have h37 : w3 + w7 = t2 := by dsimp only [w3, w7]; split_ifs <;> ring
    have hw2_nn : 0 ≤ w2 := by dsimp only [w2, t1]; split_ifs <;> linarith
    have hw6_nn : 0 ≤ w6 := by dsimp only [w6, t1]; split_ifs <;> linarith
    have hw3_le : w3 ≤ 10 := by dsimp only [w3, t2]; split_ifs <;> linarith
    have hw7_le : w7 ≤ 10 := by dsimp only [w7, t2]; split_ifs <;> linarith
    refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      fin_cases i
      · change 0 < w0; dsimp only [w0, w12]; linarith
      · change 0 < w1; dsimp only [w1, w12]; linarith
      · have h2 : p 2 := hi; change 0 < w2; dsimp only [w2, t1]; split_ifs <;> linarith
      · have h3 : p 3 := hi; change 0 < w3; dsimp only [w3, t2]; split_ifs <;> linarith
      · have h4 : p 4 := hi; change 0 < w4; simp [w4, h4]
      · change 0 < w5; dsimp only [w5, w12]; linarith
      · have h6 : p 6 := hi; change 0 < w6; dsimp only [w6, t1]; split_ifs with h h'
        · linarith
        · exact absurd ⟨h', h6⟩ h
        · linarith
      · have h7 : p 7 := hi; change 0 < w7; dsimp only [w7, t2]; split_ifs with h h'
        · linarith
        · exact absurd ⟨h', h7⟩ h
        · linarith
      · have h8 : p 8 := hi; change 0 < w8; simp [w8, h8]
      · have h9 : p 9 := hi; change 0 < w9; simp [w9, h9]
      · have h10' : p 10 := hi; change 0 < w10; simp [w10, h10']
      · have h11' : p 11 := hi; change 0 < w11; simp [w11, h11']
      · change 0 < w12; norm_num
    · intro i hi
      fin_cases i
      · exact absurd hp0 hi
      · exact absurd hp1 hi
      · have h2 : ¬ p 2 := hi; change w2 = 0; dsimp only [w2]; split_ifs <;> tauto
      · have h3 : ¬ p 3 := hi; change w3 = 0; dsimp only [w3]; split_ifs <;> tauto
      · have h4 : ¬ p 4 := hi; change w4 = 0; simp [w4, h4]
      · exact absurd h5 hi
      · have h6 : ¬ p 6 := hi; have h2 : p 2 := h10.resolve_right h6
        change w6 = 0; dsimp only [w6]; split_ifs <;> tauto
      · have h7 : ¬ p 7 := hi; have h3 : p 3 := h01.resolve_right h7
        change w7 = 0; dsimp only [w7]; split_ifs <;> tauto
      · have h8 : ¬ p 8 := hi; change w8 = 0; simp [w8, h8]
      · have h9 : ¬ p 9 := hi; change w9 = 0; simp [w9, h9]
      · have h10' : ¬ p 10 := hi; change w10 = 0; simp [w10, h10']
      · have h11' : ¬ p 11 := hi; change w11 = 0; simp [w11, h11']
      · exact absurd hp12 hi
    · change 2 * (w0 + w1 + w2 + w3 + w4) = _; dsimp only [w0, w1, w5]; ring
    · change 2 * (w0 + w5 + w6 + w7 + w8) = _; dsimp only [w0, w1, w5]; ring
    · change 2 * (w0 + w2 + w4 + w6 + w8 + w10 + w12) = _; dsimp only [w0, w1, w5]; ring
    · change 2 * (w0 + w3 + w4 + w7 + w8 + w11 + w12) = _
      dsimp only [w0, w1, w5]; dsimp only [t1, t2] at h26 h37; linarith
  · have hp6 : p 6 := hC2.resolve_left h5
    have hp7 : p 7 := hC1.resolve_left h5
    let w2 : ℝ := if p 2 then 1 else 0
    let w3 : ℝ := if p 3 then 1 else 0
    let w6 : ℝ := w3 + w4 + w11 + w12
    let w7 : ℝ := w2 + w4 + w10 + w12
    let w1 : ℝ := w4 + w8 + w10 + w11 + 2 * w12
    let w5 : ℝ := 0
    let w : Fin 13 → ℝ
      | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4
      | 5 => w5 | 6 => w6 | 7 => w7 | 8 => w8
      | 9 => w9 | 10 => w10 | 11 => w11 | 12 => w12
    have h2_nn : 0 ≤ w2 := by dsimp [w2]; split_ifs <;> norm_num
    have h3_nn : 0 ≤ w3 := by dsimp [w3]; split_ifs <;> norm_num
    refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      fin_cases i
      · change 0 < w0; dsimp only [w0, w12]; linarith
      · change 0 < w1; dsimp only [w1, w12]; linarith
      · have h2 : p 2 := hi; change 0 < w2; simp [w2, h2]
      · have h3 : p 3 := hi; change 0 < w3; simp [w3, h3]
      · have h4 : p 4 := hi; change 0 < w4; simp [w4, h4]
      · exact absurd hi h5
      · change 0 < w6; dsimp only [w6, w12]; linarith
      · change 0 < w7; dsimp only [w7, w12]; linarith
      · have h8 : p 8 := hi; change 0 < w8; simp [w8, h8]
      · have h9 : p 9 := hi; change 0 < w9; simp [w9, h9]
      · have h10' : p 10 := hi; change 0 < w10; simp [w10, h10']
      · have h11' : p 11 := hi; change 0 < w11; simp [w11, h11']
      · change 0 < w12; norm_num
    · intro i hi
      fin_cases i
      · exact absurd hp0 hi
      · exact absurd hp1 hi
      · have h2 : ¬ p 2 := hi; change w2 = 0; simp [w2, h2]
      · have h3 : ¬ p 3 := hi; change w3 = 0; simp [w3, h3]
      · have h4 : ¬ p 4 := hi; change w4 = 0; simp [w4, h4]
      · rfl
      · exact absurd hp6 hi
      · exact absurd hp7 hi
      · have h8 : ¬ p 8 := hi; change w8 = 0; simp [w8, h8]
      · have h9 : ¬ p 9 := hi; change w9 = 0; simp [w9, h9]
      · have h10' : ¬ p 10 := hi; change w10 = 0; simp [w10, h10']
      · have h11' : ¬ p 11 := hi; change w11 = 0; simp [w11, h11']
      · exact absurd hp12 hi
    · change 2 * (w0 + w1 + w2 + w3 + w4) = _; dsimp only [w0, w1, w5, w6, w7]; ring
    · change 2 * (w0 + w5 + w6 + w7 + w8) = _; dsimp only [w0, w1, w5, w6, w7]; ring
    · change 2 * (w0 + w2 + w4 + w6 + w8 + w10 + w12) = _; dsimp only [w0, w1, w5, w6, w7]; ring
    · change 2 * (w0 + w3 + w4 + w7 + w8 + w11 + w12) = _; dsimp only [w0, w1, w5, w6, w7]; ring

private lemma shared_missing_nested
    {D A B C U₁ U₂ : Finset ℕ} {x : ℕ}
    (hx : x ∈ D)
    (hAD : A ⊆ D) (hBD : B ⊆ D) (hCD : C ⊆ D) (hU₁D : U₁ ⊆ D) (hU₂D : U₂ ⊆ D)
    (hxA : x ∈ A) (hxB : x ∈ B) (hxC : x ∈ C)
    (hB2 : 2 ≤ B.card)
    (hAB : A ∩ B = {x}) (hAC : A ∩ C = {x}) (hBC : B ∩ C = {x})
    (hno4 : ¬ ∃ m : ℕ → ℝ, (∀ u ∈ D, 0 < m u) ∧
      2 * (∑ u ∈ A, m u) = ∑ u ∈ D, m u ∧
      2 * (∑ u ∈ C, m u) = ∑ u ∈ D, m u ∧
      2 * (∑ u ∈ U₁, m u) = ∑ u ∈ D, m u ∧
      2 * (∑ u ∈ U₂, m u) = ∑ u ∈ D, m u)
    (hBV₁ : B ⊆ orient D U₁ x) (hBV₂ : B ⊆ orient D U₂ x)
    (hCout₁ : (C.erase x \ orient D U₁ x).Nonempty)
    (hCout₂ : (C.erase x \ orient D U₂ x).Nonempty)
    (hA00 : (A.erase x \ (orient D U₁ x ∪ orient D U₂ x)).Nonempty) :
    (A ∪ C) ∩ orient D U₁ x ⊆ (A ∪ C) ∩ orient D U₂ x ∨
    (A ∪ C) ∩ orient D U₂ x ⊆ (A ∪ C) ∩ orient D U₁ x := by
  set V₁ := orient D U₁ x
  set V₂ := orient D U₂ x
  have hxV₁ : x ∈ V₁ := mem_orient_self hx
  have hxV₂ : x ∈ V₂ := mem_orient_self hx
  have hV₁D : V₁ ⊆ D := orient_subset hU₁D
  have hV₂D : V₂ ⊆ D := orient_subset hU₂D
  by_contra hnot
  push Not at hnot
  obtain ⟨p₁, hp₁, hp₁_n⟩ := Finset.not_subset.mp hnot.1
  obtain ⟨p₂, hp₂, hp₂_n⟩ := Finset.not_subset.mp hnot.2
  have hp₁_ne : p₁ ≠ x := fun h => hp₁_n (mem_inter.mpr ⟨(mem_inter.mp hp₁).1, h ▸ hxV₂⟩)
  have hp₂_ne : p₂ ≠ x := fun h => hp₂_n (mem_inter.mpr ⟨(mem_inter.mp hp₂).1, h ▸ hxV₁⟩)
  have hnotAC : ∀ u, u ≠ x → u ∈ A → u ∉ C := fun u hux huA huC =>
    hux (mem_singleton.mp (hAC ▸ mem_inter.mpr ⟨huA, huC⟩))
  let cls : ℕ → Fin 13 := fun u =>
    if u = x then 0
    else if u ∈ A then
      if u ∈ V₁ then (if u ∈ V₂ then 4 else 2) else (if u ∈ V₂ then 3 else 1)
    else if u ∈ C then
      if u ∈ V₁ then (if u ∈ V₂ then 8 else 6) else (if u ∈ V₂ then 7 else 5)
    else
      if u ∈ V₁ then (if u ∈ V₂ then 12 else 10) else (if u ∈ V₂ then 11 else 9)
  let S : Fin 13 → Finset ℕ := fun i => D.filter fun v => cls v = i
  have hS0 : (S 0).Nonempty := ⟨x, mem_filter.mpr ⟨hx, by simp [cls]⟩⟩
  have hS1 : (S 1).Nonempty := by
    obtain ⟨u, hu⟩ := hA00
    obtain ⟨huA, hun⟩ := mem_sdiff.mp hu
    obtain ⟨hux, huA'⟩ := mem_erase.mp huA
    simp only [mem_union, not_or] at hun
    exact ⟨u, mem_filter.mpr ⟨hAD huA', by simp [cls, hux, huA', hun.1, hun.2]⟩⟩
  have hS12 : (S 12).Nonempty := by
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (B.erase x).card by rw [card_erase_of_mem hxB]; omega)
    obtain ⟨hbx, hbB⟩ := mem_erase.mp hb
    have hbA : b ∉ A := fun h => hbx (mem_singleton.mp (hAB ▸ mem_inter.mpr ⟨h, hbB⟩))
    have hbC : b ∉ C := fun h => hbx (mem_singleton.mp (hBC ▸ mem_inter.mpr ⟨hbB, h⟩))
    exact ⟨b, mem_filter.mpr ⟨hBD hbB, by simp [cls, hbx, hbA, hbC, hBV₁ hbB, hBV₂ hbB]⟩⟩
  have h10_ne : (S 2).Nonempty ∨ (S 6).Nonempty := by
    obtain ⟨hp1AC, hp1V1⟩ := mem_inter.mp hp₁
    have hp1nV2 : p₁ ∉ V₂ := fun h => hp₁_n (mem_inter.mpr ⟨hp1AC, h⟩)
    rcases mem_union.mp hp1AC with hA | hC
    · exact Or.inl ⟨p₁, mem_filter.mpr ⟨hAD hA, by simp [cls, hp₁_ne, hA, hp1V1, hp1nV2]⟩⟩
    · have hunA : p₁ ∉ A := fun h => hnotAC p₁ hp₁_ne h hC
      exact Or.inr ⟨p₁, mem_filter.mpr ⟨hCD hC, by simp [cls, hp₁_ne, hunA, hC, hp1V1, hp1nV2]⟩⟩
  have h01_ne : (S 3).Nonempty ∨ (S 7).Nonempty := by
    obtain ⟨hp2AC, hp2V2⟩ := mem_inter.mp hp₂
    have hp2nV1 : p₂ ∉ V₁ := fun h => hp₂_n (mem_inter.mpr ⟨hp2AC, h⟩)
    rcases mem_union.mp hp2AC with hA | hC
    · exact Or.inl ⟨p₂, mem_filter.mpr ⟨hAD hA, by simp [cls, hp₂_ne, hA, hp2nV1, hp2V2]⟩⟩
    · have hunA : p₂ ∉ A := fun h => hnotAC p₂ hp₂_ne h hC
      exact Or.inr ⟨p₂, mem_filter.mpr ⟨hCD hC, by simp [cls, hp₂_ne, hunA, hC, hp2nV1, hp2V2]⟩⟩
  have hC1_ne : (S 5).Nonempty ∨ (S 7).Nonempty := by
    obtain ⟨z, hz⟩ := hCout₁
    obtain ⟨hzC, hznV1⟩ := mem_sdiff.mp hz
    obtain ⟨hzx, hzC'⟩ := mem_erase.mp hzC
    have hznA : z ∉ A := fun h => hnotAC z hzx h hzC'
    by_cases h2 : z ∈ V₂
    · exact Or.inr ⟨z, mem_filter.mpr ⟨hCD hzC', by simp [cls, hzx, hznA, hzC', hznV1, h2]⟩⟩
    · exact Or.inl ⟨z, mem_filter.mpr ⟨hCD hzC', by simp [cls, hzx, hznA, hzC', hznV1, h2]⟩⟩
  have hC2_ne : (S 5).Nonempty ∨ (S 6).Nonempty := by
    obtain ⟨z, hz⟩ := hCout₂
    obtain ⟨hzC, hznV2⟩ := mem_sdiff.mp hz
    obtain ⟨hzx, hzC'⟩ := mem_erase.mp hzC
    have hznA : z ∉ A := fun h => hnotAC z hzx h hzC'
    by_cases h1 : z ∈ V₁
    · exact Or.inr ⟨z, mem_filter.mpr ⟨hCD hzC', by simp [cls, hzx, hznA, hzC', h1, hznV2]⟩⟩
    · exact Or.inl ⟨z, mem_filter.mpr ⟨hCD hzC', by simp [cls, hzx, hznA, hzC', h1, hznV2]⟩⟩
  obtain ⟨w, hw_pos, hw_zero, hEqA, hEqC, hEqV₁, hEqV₂⟩ :=
    shared_weights (fun i => (S i).Nonempty) hS0 hS1 hS12 h10_ne h01_ne hC1_ne hC2_ne
  have hw0_eq : ∀ i : Fin 13, S i = ∅ → w i = 0 := fun i hi =>
    hw_zero i (by rw [hi]; exact not_nonempty_empty)
  let m := pieceWeight D cls w
  have hm_pos : ∀ u ∈ D, 0 < m u := pieceWeight_pos hw_pos
  have hD_eq : D = D.filter (fun v => cls v ∈ (Finset.univ : Finset (Fin 13))) := by simp
  have hA_eq : A = D.filter (fun v => cls v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 13))) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hu
      refine ⟨hAD hu, ?_⟩
      by_cases hux : u = x
      · simp [cls, hux]
      · simp only [cls, hux, hu, ↓reduceIte]; split_ifs <;> simp
    · rintro ⟨_, h⟩
      by_cases hux : u = x
      · exact hux ▸ hxA
      · by_cases huA : u ∈ A
        · exact huA
        · simp only [cls, hux, huA, ↓reduceIte] at h; split_ifs at h <;> simp at h
  have hC_eq : C = D.filter (fun v => cls v ∈ ({0, 5, 6, 7, 8} : Finset (Fin 13))) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hu
      refine ⟨hCD hu, ?_⟩
      by_cases hux : u = x
      · simp [cls, hux]
      · have hunA : u ∉ A := fun h => hnotAC u hux h hu
        simp only [cls, hux, hunA, hu, ↓reduceIte]; split_ifs <;> simp
    · rintro ⟨_, h⟩
      by_cases hux : u = x
      · exact hux ▸ hxC
      · by_cases huC : u ∈ C
        · exact huC
        · simp only [cls, hux, ↓reduceIte] at h; split_ifs at h <;> simp at h
  have hV₁_eq : V₁ = D.filter (fun v => cls v ∈ ({0, 2, 4, 6, 8, 10, 12} : Finset (Fin 13))) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hu
      refine ⟨hV₁D hu, ?_⟩
      dsimp only [cls]; split_ifs <;> simp
    · rintro ⟨_, h⟩
      by_cases hux : u = x
      · exact hux ▸ hxV₁
      · by_cases hu1 : u ∈ V₁
        · exact hu1
        · simp only [cls, hux, ↓reduceIte] at h; split_ifs at h <;> simp at h
  have hV₂_eq : V₂ = D.filter (fun v => cls v ∈ ({0, 3, 4, 7, 8, 11, 12} : Finset (Fin 13))) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hu
      refine ⟨hV₂D hu, ?_⟩
      dsimp only [cls]; split_ifs <;> simp
    · rintro ⟨_, h⟩
      by_cases hux : u = x
      · exact hux ▸ hxV₂
      · by_cases hu2 : u ∈ V₂
        · exact hu2
        · simp only [cls, hux, ↓reduceIte] at h; split_ifs at h <;> simp at h
  have hsumD : ∑ u ∈ D, m u =
      w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 := by
    rw [hD_eq, sum_pieceWeight_filter hw0_eq]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + w 12))))))))))) = _
    ring
  have hsumA : ∑ u ∈ A, m u = w 0 + w 1 + w 2 + w 3 + w 4 := by
    rw [hA_eq, sum_pieceWeight_filter hw0_eq]; simp; ring
  have hsumC : ∑ u ∈ C, m u = w 0 + w 5 + w 6 + w 7 + w 8 := by
    rw [hC_eq, sum_pieceWeight_filter hw0_eq]; simp; ring
  have hsumV₁ : ∑ u ∈ V₁, m u = w 0 + w 2 + w 4 + w 6 + w 8 + w 10 + w 12 := by
    rw [hV₁_eq, sum_pieceWeight_filter hw0_eq]; simp; ring
  have hsumV₂ : ∑ u ∈ V₂, m u = w 0 + w 3 + w 4 + w 7 + w 8 + w 11 + w 12 := by
    rw [hV₂_eq, sum_pieceWeight_filter hw0_eq]; simp; ring
  exact hno4 ⟨m, hm_pos,
    by rw [hsumA, hsumD]; exact hEqA,
    by rw [hsumC, hsumD]; exact hEqC,
    (balanced_iff_orient hU₁D m).mpr (by rw [hsumV₁, hsumD]; exact hEqV₁),
    (balanced_iff_orient hU₂D m).mpr (by rw [hsumV₂, hsumD]; exact hEqV₂)⟩

lemma jz04_core :
    let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
      ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
        ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
    let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
    ∀ D : Finset ℕ, ∀ x ∈ D, ∀ P K : Finset (Finset ℕ),
      P ⊆ D.powerset → P.card = 3 → (∀ A ∈ P, x ∈ A ∧ 2 ≤ A.card) →
      (∀ A ∈ P, ∀ C ∈ P, A ≠ C → A ∩ C = {x}) →
      K ⊆ D.powerset → Disjoint P K → noFour D (P ∪ K) →
      let O := D \ P.biUnion id
      (∀ U ∈ K, U ≠ ∅ → U ≠ D → (O ∩ U).Nonempty ∧ (O \ U).Nonempty) →
      (∀ A ∈ P, ∀ C ∈ P, A ≠ C → ∀ y ∈ A.erase x, ∀ z ∈ C.erase x,
        ∃ U ∈ K, sep U x y ∧ sep U x z) →
      ∀ A ∈ P, ∀ C ∈ P, A ≠ C → ∃ U ∈ K, ∀ y ∈ (A ∪ C).erase x, sep U x y := by
  dsimp only
  intro D x hx P K hPD hP3 hPx hPinter hKD hPK hno4 hO hpair A hAP C hCP hACne
  have hPex : ((P.erase A).erase C).card = 1 := by
    have hCA : C ∈ P.erase A := mem_erase.mpr ⟨hACne.symm, hCP⟩
    rw [card_erase_of_mem hCA, card_erase_of_mem hAP, hP3]
  obtain ⟨B, hBeq⟩ := card_eq_one.mp hPex
  have hBmem : B ∈ (P.erase A).erase C := by rw [hBeq]; exact mem_singleton_self B
  have hBCne : B ≠ C := (mem_erase.mp hBmem).1
  have hBAne : B ≠ A := (mem_erase.mp (mem_erase.mp hBmem).2).1
  have hBP : B ∈ P := (mem_erase.mp (mem_erase.mp hBmem).2).2
  have hPeq : P = {A, B, C} := by
    apply eq_of_subset_of_card_le
    · intro X hXP
      by_cases h1 : X = A
      · simp [h1]
      · by_cases h2 : X = C
        · simp [h2]
        · have hX : X ∈ (P.erase A).erase C := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hXP⟩⟩
          rw [hBeq, mem_singleton] at hX
          simp [hX]
    · rw [hP3, card_eq_three.mpr ⟨A, B, C, hBAne.symm, hACne, hBCne, rfl⟩]
  have hbiU : P.biUnion id = A ∪ B ∪ C := by
    rw [hPeq]; ext u; simp
  have hAD : A ⊆ D := mem_powerset.mp (hPD hAP)
  have hBD : B ⊆ D := mem_powerset.mp (hPD hBP)
  have hCD : C ⊆ D := mem_powerset.mp (hPD hCP)
  obtain ⟨hxA, hA2⟩ := hPx A hAP
  obtain ⟨hxB, hB2⟩ := hPx B hBP
  obtain ⟨hxC, hC2⟩ := hPx C hCP
  have hAB : A ∩ B = {x} := hPinter A hAP B hBP hBAne.symm
  have hAC : A ∩ C = {x} := hPinter A hAP C hCP hACne
  have hBC : B ∩ C = {x} := hPinter B hBP C hCP hBCne
  have hO_orient : ∀ U ∈ K, (A.erase x \ orient D U x).Nonempty →
      ((D \ (A ∪ B ∪ C)) ∩ orient D U x).Nonempty ∧ ((D \ (A ∪ B ∪ C)) \ orient D U x).Nonempty := by
    intro U hUK ⟨y, hy⟩
    obtain ⟨hyA, hynV⟩ := mem_sdiff.mp hy
    have hyD : y ∈ D := hAD (mem_erase.mp hyA).2
    have hsep : x ∈ U ↔ y ∉ U := (sep_iff_notMem_orient hyD).mpr hynV
    have hUne0 : U ≠ ∅ := by intro h; subst h; simp at hsep
    have hUneD : U ≠ D := by intro h; subst h; simp [hx, hyD] at hsep
    obtain ⟨h1, h2⟩ := hO U hUK hUne0 hUneD
    rw [hbiU] at h1 h2
    unfold orient
    split_ifs
    · exact ⟨h1, h2⟩
    · constructor
      · obtain ⟨u, hu⟩ := h2
        exact ⟨u, mem_inter.mpr ⟨(mem_sdiff.mp hu).1,
          mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hu).1).1, (mem_sdiff.mp hu).2⟩⟩⟩
      · obtain ⟨u, hu⟩ := h1
        exact ⟨u, mem_sdiff.mpr ⟨(mem_inter.mp hu).1, fun h => (mem_sdiff.mp h).2 (mem_inter.mp hu).2⟩⟩
  let M := fun U : Finset ℕ => (A ∪ C).erase x \ orient D U x
  let KAC := K.filter fun U => (A.erase x \ orient D U x).Nonempty ∧ (C.erase x \ orient D U x).Nonempty
  have hKAC_ne : KAC.Nonempty := by
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (A.erase x).card by rw [card_erase_of_mem hxA]; omega)
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (C.erase x).card by rw [card_erase_of_mem hxC]; omega)
    obtain ⟨U, hUK, hsy, hsz⟩ := hpair A hAP C hCP hACne y hy z hz
    refine ⟨U, mem_filter.mpr ⟨hUK, ?_, ?_⟩⟩
    · exact ⟨y, mem_sdiff.mpr ⟨hy, (sep_iff_notMem_orient (hAD (mem_erase.mp hy).2)).mp hsy⟩⟩
    · exact ⟨z, mem_sdiff.mpr ⟨hz, (sep_iff_notMem_orient (hCD (mem_erase.mp hz).2)).mp hsz⟩⟩
  have hKAC_B : ∀ U ∈ KAC, B ⊆ orient D U x := by
    intro U hU
    obtain ⟨hUK, hAo, hCo⟩ := mem_filter.mp hU
    have hUD : U ⊆ D := mem_powerset.mp (hKD hUK)
    obtain ⟨hOi, hOo⟩ := hO_orient U hUK hAo
    refine branch_subset_orient hx hAD hBD hCD hUD hxA hxB hxC hAB hAC hBC ?_ hOi hOo hAo hCo
    rintro ⟨m, hm, hmA, hmB, hmC, hmU⟩
    have hUnP : U ∉ P := disjoint_right.mp hPK hUK
    have hWsub : insert U P ∈ (P ∪ K).powerset :=
      mem_powerset.mpr (insert_subset (mem_union_right P hUK) subset_union_left)
    have hWcard : (insert U P).card = 4 := by rw [card_insert_of_notMem hUnP, hP3]
    refine hno4 ⟨insert U P, hWsub, hWcard, m, hm, fun X hX => ?_⟩
    rcases mem_insert.mp hX with rfl | hXP
    · exact hmU
    · rw [hPeq] at hXP
      rcases mem_insert.mp hXP with rfl | hXP
      · exact hmA
      · rcases mem_insert.mp hXP with rfl | hXP
        · exact hmB
        · rw [mem_singleton.mp hXP]; exact hmC
  obtain ⟨U₀, hU₀, hmax⟩ := Finset.exists_max_image KAC (fun U => (M U).card) hKAC_ne
  obtain ⟨hU₀K, hA₀, hC₀⟩ := mem_filter.mp hU₀
  refine ⟨U₀, hU₀K, fun w hw => ?_⟩
  have hwD : w ∈ D := by
    rcases mem_union.mp (mem_erase.mp hw).2 with h | h
    · exact hAD h
    · exact hCD h
  rw [sep_iff_notMem_orient hwD]
  by_contra hwV₀
  have hM_nested : ∀ U₁ ∈ KAC, U₁ ≠ U₀ →
      ((A.erase x \ (orient D U₀ x ∪ orient D U₁ x)).Nonempty ∨
       (C.erase x \ (orient D U₀ x ∪ orient D U₁ x)).Nonempty) →
      M U₀ ⊆ M U₁ ∨ M U₁ ⊆ M U₀ := by
    intro U₁ hU₁ hne hsh
    obtain ⟨hU₁K, hA₁, hC₁⟩ := mem_filter.mp hU₁
    have hU₀D : U₀ ⊆ D := mem_powerset.mp (hKD hU₀K)
    have hU₁D : U₁ ⊆ D := mem_powerset.mp (hKD hU₁K)
    have hW4 : ¬ ∃ m : ℕ → ℝ, (∀ u ∈ D, 0 < m u) ∧
        2 * (∑ u ∈ A, m u) = ∑ u ∈ D, m u ∧
        2 * (∑ u ∈ C, m u) = ∑ u ∈ D, m u ∧
        2 * (∑ u ∈ U₀, m u) = ∑ u ∈ D, m u ∧
        2 * (∑ u ∈ U₁, m u) = ∑ u ∈ D, m u := by
      rintro ⟨m, hm, hmA, hmC, hm0, hm1⟩
      let W : Finset (Finset ℕ) := {A, C, U₀, U₁}
      have hA_U0 : A ≠ U₀ := fun h => disjoint_left.mp hPK hAP (h ▸ hU₀K)
      have hA_U1 : A ≠ U₁ := fun h => disjoint_left.mp hPK hAP (h ▸ hU₁K)
      have hC_U0 : C ≠ U₀ := fun h => disjoint_left.mp hPK hCP (h ▸ hU₀K)
      have hC_U1 : C ≠ U₁ := fun h => disjoint_left.mp hPK hCP (h ▸ hU₁K)
      have hWsub : W ∈ (P ∪ K).powerset := mem_powerset.mpr fun X hX => by
        simp only [W, mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · exact mem_union_left K hAP
        · exact mem_union_left K hCP
        · exact mem_union_right P hU₀K
        · exact mem_union_right P hU₁K
      have hWcard : W.card = 4 := by
        dsimp only [W]
        rw [card_insert_of_notMem (by simp [hACne, hA_U0, hA_U1]),
          card_insert_of_notMem (by simp [hC_U0, hC_U1]),
          card_insert_of_notMem (by simp [hne.symm]), card_singleton]
      refine hno4 ⟨W, hWsub, hWcard, m, hm, fun X hX => ?_⟩
      simp only [W, mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl <;> assumption
    have hVnest : (A ∪ C) ∩ orient D U₀ x ⊆ (A ∪ C) ∩ orient D U₁ x ∨
        (A ∪ C) ∩ orient D U₁ x ⊆ (A ∪ C) ∩ orient D U₀ x := by
      rcases hsh with hA00 | hC00
      · exact shared_missing_nested hx hAD hBD hCD hU₀D hU₁D hxA hxB hxC hB2 hAB hAC hBC
          hW4 (hKAC_B U₀ hU₀) (hKAC_B U₁ hU₁) hC₀ hC₁ hA00
      · have hW4' : ¬ ∃ m : ℕ → ℝ, (∀ u ∈ D, 0 < m u) ∧
            2 * (∑ u ∈ C, m u) = ∑ u ∈ D, m u ∧
            2 * (∑ u ∈ A, m u) = ∑ u ∈ D, m u ∧
            2 * (∑ u ∈ U₀, m u) = ∑ u ∈ D, m u ∧
            2 * (∑ u ∈ U₁, m u) = ∑ u ∈ D, m u := by
          rintro ⟨m, hm, hmC, hmA, hm0, hm1⟩
          exact hW4 ⟨m, hm, hmA, hmC, hm0, hm1⟩
        have h := shared_missing_nested hx hCD hBD hAD hU₀D hU₁D hxC hxB hxA hB2
          (inter_comm B C ▸ hBC) (inter_comm A C ▸ hAC) (inter_comm A B ▸ hAB)
          hW4' (hKAC_B U₀ hU₀) (hKAC_B U₁ hU₁) hA₀ hA₁ hC00
        simpa only [union_comm C A] using h
    rcases hVnest with h01 | h10
    · refine Or.inr fun u hu => ?_
      obtain ⟨huAC, hun1⟩ := mem_sdiff.mp hu
      refine mem_sdiff.mpr ⟨huAC, fun hu0 => hun1 ?_⟩
      exact (mem_inter.mp (h01 (mem_inter.mpr ⟨(mem_erase.mp huAC).2, hu0⟩))).2
    · refine Or.inl fun u hu => ?_
      obtain ⟨huAC, hun0⟩ := mem_sdiff.mp hu
      refine mem_sdiff.mpr ⟨huAC, fun hu1 => hun0 ?_⟩
      exact (mem_inter.mp (h10 (mem_inter.mpr ⟨(mem_erase.mp huAC).2, hu1⟩))).2
  rcases mem_union.mp (mem_erase.mp hw).2 with hwA | hwC
  · have hwA' : w ∈ A.erase x := mem_erase.mpr ⟨(mem_erase.mp hw).1, hwA⟩
    obtain ⟨z₀, hz₀⟩ := hC₀
    obtain ⟨hz₀C, hz₀n0⟩ := mem_sdiff.mp hz₀
    obtain ⟨U₁, hU₁K, hsw, hsz⟩ := hpair A hAP C hCP hACne w hwA' z₀ hz₀C
    have hwn1 : w ∉ orient D U₁ x := (sep_iff_notMem_orient (hAD hwA)).mp hsw
    have hz₀n1 : z₀ ∉ orient D U₁ x := (sep_iff_notMem_orient (hCD (mem_erase.mp hz₀C).2)).mp hsz
    have hU₁ : U₁ ∈ KAC := mem_filter.mpr ⟨hU₁K, ⟨w, mem_sdiff.mpr ⟨hwA', hwn1⟩⟩, ⟨z₀, mem_sdiff.mpr ⟨hz₀C, hz₀n1⟩⟩⟩
    have hne : U₁ ≠ U₀ := fun h => hwn1 (h ▸ hwV₀)
    have hC00 : (C.erase x \ (orient D U₀ x ∪ orient D U₁ x)).Nonempty :=
      ⟨z₀, mem_sdiff.mpr ⟨hz₀C, by simp [hz₀n0, hz₀n1]⟩⟩
    have hnest := hM_nested U₁ hU₁ hne (Or.inr hC00)
    have hwM1 : w ∈ M U₁ := mem_sdiff.mpr ⟨hw, hwn1⟩
    have hwnM0 : w ∉ M U₀ := fun h => (mem_sdiff.mp h).2 hwV₀
    rcases hnest with hsub | hsub
    · have hlt : (M U₀).card < (M U₁).card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hwnM0 (h ▸ hwM1)⟩)
      have hle := hmax U₁ hU₁
      omega
    · exact hwnM0 (hsub hwM1)
  · have hwC' : w ∈ C.erase x := mem_erase.mpr ⟨(mem_erase.mp hw).1, hwC⟩
    obtain ⟨y₀, hy₀⟩ := hA₀
    obtain ⟨hy₀A, hy₀n0⟩ := mem_sdiff.mp hy₀
    obtain ⟨U₁, hU₁K, hsy, hsw⟩ := hpair A hAP C hCP hACne y₀ hy₀A w hwC'
    have hwn1 : w ∉ orient D U₁ x := (sep_iff_notMem_orient (hCD hwC)).mp hsw
    have hy₀n1 : y₀ ∉ orient D U₁ x := (sep_iff_notMem_orient (hAD (mem_erase.mp hy₀A).2)).mp hsy
    have hU₁ : U₁ ∈ KAC := mem_filter.mpr ⟨hU₁K, ⟨y₀, mem_sdiff.mpr ⟨hy₀A, hy₀n1⟩⟩, ⟨w, mem_sdiff.mpr ⟨hwC', hwn1⟩⟩⟩
    have hne : U₁ ≠ U₀ := fun h => hwn1 (h ▸ hwV₀)
    have hA00 : (A.erase x \ (orient D U₀ x ∪ orient D U₁ x)).Nonempty :=
      ⟨y₀, mem_sdiff.mpr ⟨hy₀A, by simp [hy₀n0, hy₀n1]⟩⟩
    have hnest := hM_nested U₁ hU₁ hne (Or.inl hA00)
    have hwM1 : w ∈ M U₁ := mem_sdiff.mpr ⟨hw, hwn1⟩
    have hwnM0 : w ∉ M U₀ := fun h => (mem_sdiff.mp h).2 hwV₀
    rcases hnest with hsub | hsub
    · have hlt : (M U₀).card < (M U₁).card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hwnM0 (h ▸ hwM1)⟩)
      have hle := hmax U₁ hU₁
      omega
    · exact hwnM0 (hsub hwM1)

end

end Jz04Proof

theorem Conjectures.TriangleLogSaving.Jz04 : (open scoped Classical in
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
∀ D : Finset ℕ, ∀ x ∈ D, ∀ P K : Finset (Finset ℕ),
  P ⊆ D.powerset → P.card = 3 → (∀ A ∈ P, x ∈ A ∧ 2 ≤ A.card) →
  (∀ A ∈ P, ∀ C ∈ P, A ≠ C → A ∩ C = {x}) →
  K ⊆ D.powerset → Disjoint P K → noFour D (P ∪ K) →
  let O := D \ P.biUnion id
  (∀ U ∈ K, U ≠ ∅ → U ≠ D → (O ∩ U).Nonempty ∧ (O \ U).Nonempty) →
  (∀ A ∈ P, ∀ C ∈ P, A ≠ C → ∀ y ∈ A.erase x, ∀ z ∈ C.erase x,
    ∃ U ∈ K, sep U x y ∧ sep U x z) →
  ∀ A ∈ P, ∀ C ∈ P, A ≠ C → ∃ U ∈ K, ∀ y ∈ (A ∪ C).erase x, sep U x y) := by
  exact Jz04Proof.jz04_core
