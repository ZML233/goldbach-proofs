import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
The rational Farkas lemma is adapted from the first section of
Conjectures.Goldbach.Hpk18sLossPrices (goldbach-proofs, d21e7fd2d3ca8ca3cf39e241070628c51eeab3de).
The signed cover and support compression are specific to the present problem.
-/
namespace SharedRational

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


open Finset Sum

set_option maxHeartbeats 1800000 in
private theorem compress {U W : Type} [Fintype U] [Fintype W] [DecidableEq U]
    (v : U → W → ℚ) (b : W → ℚ) (M : ℚ)
    (h : ∃ x : U → ℚ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ M ∧
      ∀ i, (∑ j, x j * v j i) = b i) :
    ∃ x : U → ℚ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ M ∧
      (∀ i, (∑ j, x j * v j i) = b i) ∧ (univ.filter (fun j => x j ≠ 0)).card ≤ Fintype.card W := by
  classical
  let ok := fun x : U → ℚ => (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ M ∧ ∀ i, (∑ j, x j * v j i) = b i
  let supp := fun x : U → ℚ => univ.filter (fun j => x j ≠ 0)
  let sets := (univ : Finset U).powerset.filter fun S => ∃ x, ok x ∧ supp x = S
  have mem (x) (hx : ok x) : supp x ∈ sets := mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),x,hx,rfl⟩
  obtain ⟨y,hy⟩ := h
  obtain ⟨S,hS,best⟩ := sets.exists_min_image Finset.card ⟨_,mem y hy⟩
  obtain ⟨x,⟨nn,cm,eq⟩,es⟩ := (mem_filter.mp hS).2
  refine ⟨x,nn,cm,eq,?_⟩
  change (supp x).card ≤ _
  rw [es]
  have pos (j : ↥S) : 0 < x j.val := by
    have hj : j.val ∈ supp x := (show S ⊆ supp x from es.ge) j.property
    exact lt_of_le_of_ne (nn _) (Ne.symm (mem_filter.mp hj).2)
  by_contra! hc
  have dep : ¬ LinearIndependent ℚ (fun j : ↥S => v j.val) := by
    intro l
    have hh := l.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe] at hh
    omega
  obtain ⟨g,ge,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  have orient : ∃ d : ↥S → ℚ, (∑ i, d i • v i.val) = 0 ∧ 0 ≤ ∑ i, d i ∧ d j ≠ 0 := by
    rcases le_total 0 (∑ i, g i) with hl | hl
    · exact ⟨g,ge,hl,hj⟩
    refine ⟨fun i => -g i,?_,?_,neg_ne_zero.mpr hj⟩
    · simp only [neg_smul,sum_neg_distrib,ge,neg_zero]
    · rw [sum_neg_distrib]; exact neg_nonneg.mpr hl
  obtain ⟨d,de,ds,dj⟩ := orient
  have some : ∃ i, 0 < d i := by
    by_contra! no
    have h0 := sum_nonpos (s:=univ) fun i _ => no i
    exact dj ((sum_eq_zero_iff_of_nonpos (s:=univ) (fun i _ => no i)).mp
      (le_antisymm h0 ds) j (mem_univ _))
  obtain ⟨i,hi⟩ := some
  obtain ⟨t,ht,small⟩ := (univ.filter (fun i => 0 < d i)).exists_min_image
    (fun i => x i.val / d i) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let a := x t.val / d t
  have tp := (mem_filter.mp ht).2
  have ap : 0 < a := div_pos (pos t) tp
  let f := fun i => if h : i ∈ S then d ⟨i,h⟩ else 0
  have fe (i : ↥S) : f i.val = d i := by unfold f; rw [dif_pos i.property]
  have sumF (p : U → ℚ) : (∑ i, f i * p i) = ∑ i : ↥S, d i * p i.val := by
    rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [f,hi] : ∀ i ∈ univ, i ∉ S → f i * p i = 0),
      ← sum_coe_sort S]
    simp_rw [fe]
  let z := fun i => x i - a * f i
  have okz : ok z := by
    refine ⟨?_,?_,?_⟩
    · intro k
      apply sub_nonneg.mpr
      by_cases hk : k ∈ S
      · let q : ↥S := ⟨k,hk⟩
        change a * f q.val ≤ x q.val
        rw [fe]
        rcases lt_or_ge 0 (d q) with hq | hq
        · exact (le_div_iff₀ hq).mp (small q (mem_filter.mpr ⟨mem_univ _,hq⟩))
        exact (mul_nonpos_of_nonneg_of_nonpos ap.le hq).trans (nn _)
      simpa [f,hk] using nn k
    · have e := sumF (fun _ => 1)
      simp only [mul_one] at e
      unfold z
      rw [sum_sub_distrib,← mul_sum,e]
      exact (sub_le_self _ (mul_nonneg ap.le ds)).trans cm
    · intro k
      have u : (∑ i, d i * v i.val k) = 0 :=
        (Finset.sum_apply k univ (fun i : ↥S => d i • v i.val)).symm.trans (congrFun de k)
      simp only [z,sub_mul,mul_assoc,sum_sub_distrib,eq,← mul_sum,sumF,u,mul_zero,sub_zero]
  have sub : supp z ⊆ S := by
    intro k hk
    by_contra no
    have e : x k = 0 := by
      by_contra h
      exact no (es ▸ (show k ∈ supp x from mem_filter.mpr ⟨mem_univ _,h⟩))
    exact (mem_filter.mp hk).2 (by simp [z,e,f,no])
  have e := eq_of_subset_of_card_le sub (best _ (mem z okz))
  have ht' : t.val ∈ supp z := e.symm ▸ t.property
  exact (mem_filter.mp ht').2 (by unfold z; rw [fe]; exact sub_eq_zero.mpr (div_mul_cancel₀ _ tp.ne').symm)


set_option maxHeartbeats 1800000 in
private theorem feasibility {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (v : U → W → ℚ) (b : W → ℚ) (M : ℚ) (hm : 0 ≤ M)
    (hyp : ∀ p : W → ℚ, (∀ j, (∑ i, v j i * p i) ≤ 1) → (∑ i, b i * p i) ≤ M) :
    ∃ x : U → ℚ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ M ∧ ∀ i, (∑ j, x j * v j i) = b i := by
  classical
  let R := (W ⊕ W) ⊕ (U ⊕ Unit)
  let A : R → U → ℚ := fun r j => match r with
    | inl (inl i) => v j i
    | inl (inr i) => -v j i
    | inr (inl u) => if u = j then -1 else 0
    | inr (inr _) => 1
  let c : R → ℚ := fun r => match r with
    | inl (inl i) => b i
    | inl (inr i) => -b i
    | inr (inl _) => 0
    | inr (inr _) => M
  rcases farkas_fintype A c with ⟨x,hx⟩|⟨y,nn,col,neg⟩
  · refine ⟨x,?_,?_,?_⟩
    · intro j
      simpa [A,c,ite_mul] using hx (inr (inl j))
    · simpa [A,c] using hx (inr (inr ()))
    · intro i
      have a := hx (inl (inl i))
      have l := hx (inl (inr i))
      simp [A,c,sum_neg_distrib] at a l
      simp_rw [mul_comm (x _)]
      exact le_antisymm a l
  let p := fun i => y (inl (inr i)) - y (inl (inl i))
  let t := y (inr (inr ()))
  have le (j) : (∑ i, v j i * p i) ≤ t := by
    have h := col j
    simp [R,Fintype.sum_sum_type,A,mul_ite,sum_neg_distrib] at h
    simp_rw [p,mul_sub,sum_sub_distrib,mul_comm (v _ _)]
    unfold t
    linarith [nn (inr (inl j))]
  have low : t*M < ∑ i, b i * p i := by
    simp [R,Fintype.sum_sum_type,c,sum_neg_distrib] at neg
    simp_rw [p,mul_sub,sum_sub_distrib,mul_comm (b _)]
    unfold t
    linarith
  have big : ∃ a : ℚ, 0 < a ∧ t ≤ a ∧ a * M < ∑ i, b i * p i := by
    rcases (show 0 ≤ t from nn _).eq_or_lt with z|lt
    · rw [← z,zero_mul] at low
      let a := (∑ i, b i * p i) / (M+1)
      have eq : a * (M+1) = ∑ i, b i * p i := div_mul_cancel₀ _ (by linarith)
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      exact ⟨a,ha,by linarith,by linarith⟩
    exact ⟨t,lt,le_rfl,low⟩
  obtain ⟨a,ha,at',bad⟩ := big
  have h := hyp (fun i => p i / a) (by
    intro j
    simp_rw [div_eq_mul_inv,← mul_assoc,← sum_mul,← div_eq_mul_inv]
    exact (div_le_one ha).mpr ((le j).trans at'))
  simp_rw [div_eq_mul_inv,← mul_assoc,← sum_mul,← div_eq_mul_inv] at h
  have := (div_le_iff₀ ha).mp h
  exfalso
  linarith
end SharedRational

open Finset Sum SharedRational
set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.Hps18aSharedPrice : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (D : ℕ → Finset ℕ) (b : ℕ → ℚ) (M : ℚ), 0 ≤ M →
      ((∃ e : ℕ → ℚ, (∀ i ∈ I, (∑ x ∈ X.filter (fun x => i ∈ D x), e x) = b i) ∧
        (∑ x ∈ X, |e x|) ≤ M ∧ (X.filter (fun x => e x ≠ 0)).card ≤ I.card) ↔
        (∀ p : ℕ → ℚ, (∀ x ∈ X, |∑ i ∈ I ∩ D x, p i| ≤ 1) →
          (∑ i ∈ I, b i * p i) ≤ M))) := by
  classical
  intro X I D b M hm
  let A := fun x i => if i ∈ D x then (1:ℚ) else 0
  have row (e : ℕ → ℚ) (i) :
      (∑ x ∈ X.filter (fun x => i ∈ D x), e x) = ∑ x ∈ X, e x * A x i := by
    simp [sum_filter,A,mul_ite]
  have col (p : ℕ → ℚ) (x) :
      (∑ i ∈ I ∩ D x, p i) = ∑ i ∈ I, A x i * p i := by
    rw [← filter_mem_eq_inter]
    simp [sum_filter,A,ite_mul]
  constructor
  · rintro ⟨e,he,hle,_⟩ p hp
    apply le_trans _ hle
    calc
      _ = ∑ i ∈ I, (∑ x ∈ X, e x * A x i) * p i :=
        sum_congr rfl fun i hi => by rw [← row,he i hi]
      _ = ∑ x ∈ X, e x * ∑ i ∈ I ∩ D x, p i := by
        simp_rw [sum_mul,col,mul_sum,mul_assoc]
        exact sum_comm
      _ ≤ _ := sum_le_sum fun x hx => (le_abs_self _).trans (by
        rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hp x hx) (abs_nonneg (e x)))
  · intro h
    let v : (↥X ⊕ ↥X) → ↥I → ℚ := Sum.elim
      (fun x i => A x i) (fun x i => -A x i)
    have lift (p : ↥I → ℚ) (hp : ∀ j, (∑ i, v j i * p i) ≤ 1) :
        (∑ i : ↥I, b i * p i) ≤ M := by
      let g := fun i => if hi : i ∈ I then p ⟨i,hi⟩ else 0
      have eg (i : ↥I) : g i.val = p i := by unfold g; rw [dif_pos i.property]
      have goal := h g (by
        intro x hx
        rw [col,← sum_coe_sort I]
        simp_rw [eg]
        have low := hp (inr ⟨x,hx⟩)
        simp only [v,Sum.elim_inr,neg_mul,sum_neg_distrib] at low
        exact abs_le.mpr ⟨by linarith,hp (inl ⟨x,hx⟩)⟩)
      rw [← sum_coe_sort I] at goal
      simp_rw [eg] at goal
      exact goal
    obtain ⟨u,nn,mass,hits,size⟩ := compress v (fun i => b i) M
      (feasibility v (fun i => b i) M hm lift)
    let e := fun x => if hx : x ∈ X then u (inl ⟨x,hx⟩) - u (inr ⟨x,hx⟩) else 0
    have ex (x : ↥X) : e x.val = u (inl x) - u (inr x) := by unfold e; rw [dif_pos x.property]
    refine ⟨e,?_,?_,?_⟩
    · intro i hi
      rw [row,← sum_coe_sort X]
      have z := hits ⟨i,hi⟩
      simp only [v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_neg,sum_neg_distrib] at z
      simp only [ex,sub_mul,sum_sub_distrib]
      rw [sub_eq_add_neg]
      exact z
    · rw [← sum_coe_sort X]
      rw [Fintype.sum_sum_type,← sum_add_distrib] at mass
      refine (sum_le_sum ?_).trans mass
      intro x _
      rw [ex]
      exact abs_le.mpr ⟨by linarith [nn (inl x)],by linarith [nn (inr x)]⟩
    · let U := univ.filter (fun j => u j ≠ 0)
      let key : ↥X ⊕ ↥X → ℕ := Sum.elim Subtype.val Subtype.val
      have sub : X.filter (fun x => e x ≠ 0) ⊆ U.image key := by
        intro j hj
        obtain ⟨hX,nz⟩ := mem_filter.mp hj
        let q : ↥X := ⟨j,hX⟩
        apply mem_image.mpr
        by_cases a : u (inl q) = 0
        · have d : u (inr q) ≠ 0 := by
            intro no
            apply nz
            change e q.val = 0
            rw [ex,a,no,sub_zero]
          exact ⟨inr q,mem_filter.mpr ⟨mem_univ _,d⟩,rfl⟩
        exact ⟨inl q,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩
      rw [Fintype.card_coe] at size
      exact (card_le_card sub).trans (card_image_le.trans size)
