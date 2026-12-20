import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
The rational Farkas lemma is adapted from the first section of
Conjectures.Goldbach.Hpk18sLossPrices (goldbach-proofs, d21e7fd2d3ca8ca3cf39e241070628c51eeab3de).
The application to symmetric quadratic forms below is independent of the
signs of the off-diagonal entries.
-/
namespace ScaleRational

/-! ### Part 1: Fourier-Motzkin / Farkas' Lemma over `ℚ` -/

private lemma farkas_ineq : ∀ (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Fin n → ℚ) (b : ι → ℚ),
    (∃ x : Fin n → ℚ, ∀ i : ι, (∑ j : Fin n, A i j * x j) ≤ b i) ∨
    (∃ y : ι → ℚ, (∀ i, 0 ≤ y i) ∧ (∀ j : Fin n, (∑ i : ι, y i * A i j) = 0) ∧
      (∑ i : ι, y i * b i) < 0) := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ A b
    by_cases h : ∀ i : ι, 0 ≤ b i
    · left
      refine ⟨Fin.elim0, fun i => ?_⟩
      simpa using h i
    · right
      push Not at h
      rcases h with ⟨i₀, hi₀⟩
      refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs <;> norm_num
      · intro j
        exact j.elim0
      · simp [hi₀]
  | succ n ih =>
    intro ι _ _ A b
    let a : ι → ℚ := fun i => A i 0
    let A' : ι → Fin n → ℚ := fun i j => A i j.succ
    let ι' := ι ⊕ (ι × ι)
    let Anew : ι' → Fin n → ℚ := fun z j =>
      match z with
      | Sum.inl i => if a i = 0 then A' i j else 0
      | Sum.inr (i, k) =>
          if 0 < a i ∧ a k < 0 then (-a k) * A' i j + a i * A' k j else 0
    let bnew : ι' → ℚ := fun z =>
      match z with
      | Sum.inl i => if a i = 0 then b i else 0
      | Sum.inr (i, k) =>
          if 0 < a i ∧ a k < 0 then (-a k) * b i + a i * b k else 0
    rcases ih Anew bnew with ⟨x', hx'⟩ | ⟨y', hy'0, hy'A, hy'b⟩
    · left
      let s : ι → ℚ := fun i => ∑ j : Fin n, A' i j * x' j
      let L : Finset ℚ := (Finset.univ.filter (fun k : ι => a k < 0)).image (fun k => (b k - s k) / a k)
      let U : Finset ℚ := (Finset.univ.filter (fun i : ι => 0 < a i)).image (fun i => (b i - s i) / a i)
      have hLU : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
        intro l hl u hu
        rcases Finset.mem_image.mp hl with ⟨k, hk, rfl⟩
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        have hak : a k < 0 := (Finset.mem_filter.mp hk).2
        have hai : 0 < a i := (Finset.mem_filter.mp hi).2
        have hpair := hx' (Sum.inr (i, k))
        simp only [Anew, bnew, hai, hak, and_self, ↓reduceIte] at hpair
        have hlin : (-a k) * s i + a i * s k ≤ (-a k) * b i + a i * b k := by
          have hexp :
              ∑ j : Fin n, ((-a k) * A' i j + a i * A' k j) * x' j =
                (-a k) * s i + a i * s k := by
            simp only [s, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        have hnum : 0 ≤ (b k - s k) * a i - (b i - s i) * a k := by linarith
        have hden : a k * a i < 0 := mul_neg_of_neg_of_pos hak hai
        have h1 : (b k - s k) / a k - (b i - s i) / a i =
            ((b k - s k) * a i - (b i - s i) * a k) / (a k * a i) := by
          field_simp [ne_of_lt hak, ne_of_gt hai]
        have hle0 : ((b k - s k) * a i - (b i - s i) * a k) / (a k * a i) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos hnum (le_of_lt hden)
        linarith
      have hx0 : ∃ x₀ : ℚ, (∀ l ∈ L, l ≤ x₀) ∧ (∀ u ∈ U, x₀ ≤ u) := by
        by_cases hL : L.Nonempty
        · refine ⟨L.max' hL, fun l hl => Finset.le_max' L l hl, fun u hu => ?_⟩
          exact (Finset.max'_le_iff L hL).mpr fun l hl => hLU l hl u hu
        · rw [Finset.not_nonempty_iff_eq_empty] at hL
          by_cases hU : U.Nonempty
          · refine ⟨U.min' hU, by simp [hL], fun u hu => Finset.min'_le U u hu⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hU
            exact ⟨0, by simp [hL], by simp [hU]⟩
      rcases hx0 with ⟨x₀, hx0L, hx0U⟩
      refine ⟨Fin.cons x₀ x', fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      change a i * x₀ + s i ≤ b i
      rcases lt_trichotomy (a i) 0 with hai | hai | hai
      · have hmem : (b i - s i) / a i ∈ L :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩, rfl⟩
        have hle := hx0L _ hmem
        have hmul := mul_le_mul_of_nonpos_left hle (le_of_lt hai)
        have hcancel : a i * ((b i - s i) / a i) = b i - s i :=
          mul_div_cancel₀ _ (ne_of_lt hai)
        linarith
      · have hzero := hx' (Sum.inl i)
        simp only [Anew, bnew, hai, ↓reduceIte] at hzero
        change s i ≤ b i at hzero
        rw [hai, zero_mul, zero_add]
        exact hzero
      · have hmem : (b i - s i) / a i ∈ U :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩, rfl⟩
        have hle := hx0U _ hmem
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hai)
        have hcancel : a i * ((b i - s i) / a i) = b i - s i :=
          mul_div_cancel₀ _ (ne_of_gt hai)
        linarith
    · right
      let y : ι → ℚ := fun i =>
        (if a i = 0 then y' (Sum.inl i) else 0) +
        (if 0 < a i then ∑ k : ι, if a k < 0 then y' (Sum.inr (i, k)) * (-a k) else 0 else 0) +
        (if a i < 0 then ∑ p : ι, if 0 < a p then y' (Sum.inr (p, i)) * a p else 0 else 0)
      have hy_nonneg : ∀ i : ι, 0 ≤ y i := by
        intro i
        have h1 : 0 ≤ (if a i = 0 then y' (Sum.inl i) else 0) := by
          split_ifs
          · exact hy'0 (Sum.inl i)
          · exact le_rfl
        have h2 : 0 ≤ (if 0 < a i then
            ∑ k : ι, if a k < 0 then y' (Sum.inr (i, k)) * (-a k) else 0 else 0) := by
          split_ifs
          · refine Finset.sum_nonneg fun k _ => ?_
            split_ifs with hak
            · exact mul_nonneg (hy'0 (Sum.inr (i, k))) (by linarith)
            · exact le_rfl
          · exact le_rfl
        have h3 : 0 ≤ (if a i < 0 then
            ∑ p : ι, if 0 < a p then y' (Sum.inr (p, i)) * a p else 0 else 0) := by
          split_ifs
          · refine Finset.sum_nonneg fun p _ => ?_
            split_ifs with hap
            · exact mul_nonneg (hy'0 (Sum.inr (p, i))) (le_of_lt hap)
            · exact le_rfl
          · exact le_rfl
        linarith
      have hlin : ∀ f : ι → ℚ,
          (∑ i : ι, y i * f i) =
            (∑ i : ι, if a i = 0 then y' (Sum.inl i) * f i else 0) +
            ∑ p : ι × ι,
              if 0 < a p.1 ∧ a p.2 < 0 then
                y' (Sum.inr p) * ((-a p.2) * f p.1 + a p.1 * f p.2)
              else 0 := by
        intro f
        have hsplit :
            (∑ i : ι, y i * f i) =
              (∑ i : ι, (if a i = 0 then y' (Sum.inl i) else 0) * f i) +
              (∑ i : ι, (if 0 < a i then ∑ k : ι, if a k < 0 then y' (Sum.inr (i, k)) * (-a k) else 0 else 0) * f i) +
              (∑ i : ι, (if a i < 0 then ∑ p : ι, if 0 < a p then y' (Sum.inr (p, i)) * a p else 0 else 0) * f i) := by
          simp only [y, add_mul, Finset.sum_add_distrib]
        rw [hsplit]
        have ht1 :
            (∑ i : ι, (if a i = 0 then y' (Sum.inl i) else 0) * f i) =
              ∑ i : ι, if a i = 0 then y' (Sum.inl i) * f i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        have ht2 :
            (∑ i : ι, (if 0 < a i then ∑ k : ι, if a k < 0 then y' (Sum.inr (i, k)) * (-a k) else 0 else 0) * f i) =
              ∑ i : ι, ∑ k : ι, if 0 < a i ∧ a k < 0 then y' (Sum.inr (i, k)) * ((-a k) * f i) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hai : 0 < a i
          · simp only [hai, ↓reduceIte, true_and, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
          · simp only [hai, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
        have ht3 :
            (∑ i : ι, (if a i < 0 then ∑ p : ι, if 0 < a p then y' (Sum.inr (p, i)) * a p else 0 else 0) * f i) =
              ∑ p : ι, ∑ i : ι, if 0 < a p ∧ a i < 0 then y' (Sum.inr (p, i)) * (a p * f i) else 0 := by
          have ht3a :
              (∑ i : ι, (if a i < 0 then ∑ p : ι, if 0 < a p then y' (Sum.inr (p, i)) * a p else 0 else 0) * f i) =
                ∑ i : ι, ∑ p : ι, if 0 < a p ∧ a i < 0 then y' (Sum.inr (p, i)) * (a p * f i) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hai : a i < 0
            · simp only [hai, ↓reduceIte, and_true, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              split_ifs <;> ring
            · simp only [hai, ↓reduceIte, and_false, zero_mul, Finset.sum_const_zero]
          rw [ht3a, Finset.sum_comm]
        rw [ht1, ht2, ht3, add_assoc]
        congr 1
        rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      refine ⟨y, hy_nonneg, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · rw [hlin (fun i => A i 0)]
          have h1 : (∑ i : ι, if a i = 0 then y' (Sum.inl i) * A i 0 else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            split_ifs with h0
            · change y' (Sum.inl i) * a i = 0
              rw [h0, mul_zero]
            · rfl
          have h2 :
              (∑ p : ι × ι,
                if 0 < a p.1 ∧ a p.2 < 0 then
                  y' (Sum.inr p) * ((-a p.2) * A p.1 0 + a p.1 * A p.2 0)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs
            · change y' (Sum.inr p) * ((-a p.2) * a p.1 + a p.1 * a p.2) = 0
              ring
            · rfl
          rw [h1, h2, add_zero]
        · intro j'
          rw [hlin (fun i => A' i j')]
          have hsum := hy'A j'
          rw [Fintype.sum_sum_type] at hsum
          have heq1 :
              (∑ i : ι, y' (Sum.inl i) * Anew (Sum.inl i) j') =
                ∑ i : ι, if a i = 0 then y' (Sum.inl i) * A' i j' else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Anew]
            split_ifs <;> ring
          have heq2 :
              (∑ p : ι × ι, y' (Sum.inr p) * Anew (Sum.inr p) j') =
                ∑ p : ι × ι,
                  if 0 < a p.1 ∧ a p.2 < 0 then
                    y' (Sum.inr p) * ((-a p.2) * A' p.1 j' + a p.1 * A' p.2 j')
                  else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [Anew]
            split_ifs <;> ring
          rw [← heq1, ← heq2, hsum]
      · rw [hlin b]
        have hsum := hy'b
        rw [Fintype.sum_sum_type] at hsum
        have heq1 :
            (∑ i : ι, y' (Sum.inl i) * bnew (Sum.inl i)) =
              ∑ i : ι, if a i = 0 then y' (Sum.inl i) * b i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [bnew]
          split_ifs <;> ring
        have heq2 :
            (∑ p : ι × ι, y' (Sum.inr p) * bnew (Sum.inr p)) =
              ∑ p : ι × ι,
                if 0 < a p.1 ∧ a p.2 < 0 then
                  y' (Sum.inr p) * ((-a p.2) * b p.1 + a p.1 * b p.2)
                else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [bnew]
          split_ifs <;> ring
        rw [← heq1, ← heq2]
        exact hsum

private lemma farkas_fintype {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → κ → ℚ) (b : ι → ℚ) :
    (∃ x : κ → ℚ, ∀ i : ι, (∑ j : κ, A i j * x j) ≤ b i) ∨
    (∃ y : ι → ℚ, (∀ i, 0 ≤ y i) ∧ (∀ j : κ, (∑ i : ι, y i * A i j) = 0) ∧
      (∑ i : ι, y i * b i) < 0) := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  rcases farkas_ineq (Fintype.card κ) (fun i j => A i (e.symm j)) b with ⟨x, hx⟩ | ⟨y, hy0, hyA, hyb⟩
  · left
    refine ⟨fun j => x (e j), fun i => ?_⟩
    have h := hx i
    have hsum : (∑ j : κ, A i j * x (e j)) = ∑ j : Fin (Fintype.card κ), A i (e.symm j) * x j := by
      refine Fintype.sum_equiv e _ _ fun j => ?_
      simp
    rw [hsum]
    exact h
  · right
    refine ⟨y, hy0, fun j => ?_, hyb⟩
    have h := hyA (e j)
    simpa using h

end ScaleRational
open Finset Sum ScaleRational
set_option maxHeartbeats 1700000 in
theorem Conjectures.Goldbach.Hpw22mScaleNull : (by
  classical
  exact
    ∀ (H : ℕ → ℕ → ℚ) (X : Finset ℕ),
      (∀ i ∈ X, ∀ j ∈ X, H i j = H j i) →
      (∀ i ∈ X, ∀ j ∈ X, i ≠ j → H i j ≤ 0) →
      (∀ x : ℕ → ℚ, 0 ≤ ∑ i ∈ X, ∑ j ∈ X, x i * H i j * x j) →
      ∃ w : ℕ → ℚ, ∀ i ∈ X, 0 < w i ∧ 0 ≤ ∑ j ∈ X, H i j * w j) := by
  classical
  intro H X hs _ ps
  let ext := fun (x : ↥X → ℚ) i => if hi : i ∈ X then x ⟨i,hi⟩ else 0
  have ex (x : ↥X → ℚ) (i : ↥X) : ext x i.val = x i := by
    unfold ext; rw [dif_pos i.property]
  let B := fun (x y : ↥X → ℚ) => ∑ i : ↥X, ∑ j : ↥X, x i * H i j * y j
  have pos (x) : 0 ≤ B x x := by
    have p := ps (ext x)
    rw [← sum_coe_sort X] at p
    simp_rw [← sum_coe_sort X,ex] at p
    exact p
  have sym (x y) : B x y = B y x := by
    unfold B
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hs i i.property j j.property]
    ring
  let A : (↥X ⊕ ↥X) → ↥X → ℚ := fun r j => match r with
    | inl i => -H i j
    | inr i => if i = j then -1 else 0
  let b : (↥X ⊕ ↥X) → ℚ := Sum.elim (fun _ => 0) (fun _ => -1)
  rcases farkas_fintype A b with ⟨w,hw⟩ | ⟨y,nn,col,neg⟩
  · refine ⟨ext w,?_⟩
    intro i hi
    let j : ↥X := ⟨i,hi⟩
    have a := hw (inl j)
    have v := hw (inr j)
    simp [A,b,ite_mul,sum_neg_distrib] at a v
    constructor
    · change 0 < ext w j.val
      rw [ex]
      linarith
    · rw [← sum_coe_sort X]
      simp only [ex]
      simpa using a
  let u : ↥X → ℚ := fun i => y (inl i)
  let v : ↥X → ℚ := fun i => y (inr i)
  have lin (x : ↥X → ℚ) : B u x = -(∑ j : ↥X, v j * x j) := by
    unfold B
    rw [sum_comm,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul]
    have h := col j
    simp [Fintype.sum_sum_type,A,mul_ite,sum_neg_distrib] at h
    have eq : (∑ i : ↥X, u i * H i j) = -v j := by unfold u v; linarith!
    rw [eq,neg_mul]
  have hz : B u u = 0 := by
    apply le_antisymm _ (pos u)
    rw [lin]
    exact neg_nonpos.mpr (sum_nonneg fun j _ => mul_nonneg (nn _) (nn _))
  let a : ↥X → ℚ := fun _ => 1
  have lt : B u a < 0 := by
    rw [lin]
    simp [Fintype.sum_sum_type,b,sum_neg_distrib] at neg
    simpa [v,a] using neg
  let t := (-1 - B a a) / (2 * B u a)
  have calcB (x) : B (a + t • u) x = B a x + t * B u x := by
    unfold B
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  have h := pos (a + t • u)
  rw [calcB,sym a (a + t • u),calcB,sym u (a + t • u),calcB,hz,sym a u] at h
  have eq : t * (2 * B u a) = -1 - B a a := div_mul_cancel₀ _ (by linarith)
  exfalso
  linarith
