import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
The rational elimination and strong duality lemmas in the first two sections
are adapted from Conjectures.Goldbach.Hpk18sLossPrices in goldbach-proofs
at d21e7fd2d3ca8ca3cf39e241070628c51eeab3de. The original lemmas are private.
The signed moment program and its optimality proof below specialize them here.
-/
namespace NoiseProgram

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

/-! ### Part 2: General Rational LP Strong Duality -/

private abbrev DualRow (ι κ : Type) : Type := ι ⊕ ι ⊕ κ ⊕ κ ⊕ Unit
private abbrev DualCol (ι κ : Type) : Type := κ ⊕ ι

private lemma lp_strong_duality {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ)
    (hx₀ : ∃ x : κ → ℚ, ∀ i : ι, (∑ j : κ, M i j * x j) ≤ b i)
    (hy₀ : ∃ y : ι → ℚ, (∀ i : ι, 0 ≤ y i) ∧ (∀ j : κ, (∑ i : ι, y i * M i j) = c j)) :
    ∃ (x : κ → ℚ) (y : ι → ℚ),
      (∀ i : ι, (∑ j : κ, M i j * x j) ≤ b i) ∧
      (∀ i : ι, 0 ≤ y i) ∧
      (∀ j : κ, (∑ i : ι, y i * M i j) = c j) ∧
      (∑ j : κ, c j * x j) = (∑ i : ι, b i * y i) := by
  let A : DualRow ι κ → DualCol ι κ → ℚ := fun r col =>
    match r, col with
    | Sum.inl i, Sum.inl j => M i j
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl i), Sum.inl _ => 0
    | Sum.inr (Sum.inl i), Sum.inr i' => if i = i' then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr i => M i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), Sum.inr i => -M i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inl j => -c j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inr i => b i
  let rhs : DualRow ι κ → ℚ := fun r =>
    match r with
    | Sum.inl i => b i
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl j)) => c j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => -c j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 0
  rcases farkas_fintype A rhs with ⟨z, hz⟩ | ⟨uall, hu0, huA, hub⟩
  · let x : κ → ℚ := fun j => z (Sum.inl j)
    let y : ι → ℚ := fun i => z (Sum.inr i)
    have hprimal : ∀ i : ι, (∑ j : κ, M i j * x j) ≤ b i := by
      intro i
      have h := hz (Sum.inl i)
      rw [Fintype.sum_sum_type] at h
      simpa [A, rhs, x] using h
    have hy_nonneg : ∀ i : ι, 0 ≤ y i := by
      intro i
      have h := hz (Sum.inr (Sum.inl i))
      rw [Fintype.sum_sum_type] at h
      simp only [A, rhs, zero_mul, Finset.sum_const_zero, zero_add] at h
      have hsum : (∑ i' : ι, (if i = i' then (-1 : ℚ) else 0) * z (Sum.inr i')) = -y i := by
        simp [y]
      rw [hsum] at h
      linarith
    have hdual : ∀ j : κ, (∑ i : ι, y i * M i j) = c j := by
      intro j
      have h1 := hz (Sum.inr (Sum.inr (Sum.inl j)))
      have h2 := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      rw [Fintype.sum_sum_type] at h1 h2
      simp only [A, rhs, zero_mul, Finset.sum_const_zero, zero_add] at h1 h2
      have h1' : (∑ i : ι, y i * M i j) ≤ c j := by
        convert h1 using 1
        refine Finset.sum_congr rfl fun i _ => by simp [y]; ring
      have h2' : -(∑ i : ι, y i * M i j) ≤ -c j := by
        convert h2 using 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [y]; ring
      linarith
    have hgap : (∑ i : ι, b i * y i) ≤ ∑ j : κ, c j * x j := by
      have h := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      rw [Fintype.sum_sum_type] at h
      simp only [A, rhs] at h
      have hsum1 : (∑ j : κ, (-c j) * z (Sum.inl j)) = -(∑ j : κ, c j * x j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [x]
      rw [hsum1] at h
      linarith
    have hweak : (∑ j : κ, c j * x j) ≤ ∑ i : ι, b i * y i := by
      calc
        ∑ j : κ, c j * x j
          = ∑ j : κ, (∑ i : ι, y i * M i j) * x j := by
              refine Finset.sum_congr rfl fun j _ => by rw [hdual j]
        _ = ∑ i : ι, y i * (∑ j : κ, M i j * x j) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : ι, y i * b i :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hprimal i) (hy_nonneg i)
        _ = ∑ i : ι, b i * y i :=
              Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact ⟨x, y, hprimal, hy_nonneg, hdual, le_antisymm hweak hgap⟩
  · exfalso
    let u : ι → ℚ := fun i => uall (Sum.inl i)
    let v : ι → ℚ := fun i => uall (Sum.inr (Sum.inl i))
    let p : κ → ℚ := fun j => uall (Sum.inr (Sum.inr (Sum.inl j)))
    let q : κ → ℚ := fun j => uall (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    let t : ℚ := uall (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    let w : κ → ℚ := fun j => q j - p j
    have hu_nonneg : ∀ i, 0 ≤ u i := fun i => hu0 _
    have hv_nonneg : ∀ i, 0 ≤ v i := fun i => hu0 _
    have ht_nonneg : 0 ≤ t := hu0 _
    have hcol_x : ∀ j : κ, (∑ i : ι, u i * M i j) = t * c j := by
      intro j
      have h := huA (Sum.inl j)
      simp only [Fintype.sum_sum_type, A, mul_zero, Finset.sum_const_zero, zero_add,
        Fintype.sum_unique] at h
      change (∑ i : ι, u i * M i j) + t * (-c j) = 0 at h
      linarith
    have hcol_y : ∀ i : ι, (∑ j : κ, M i j * w j) ≤ t * b i := by
      intro i
      have h := huA (Sum.inr i)
      simp only [Fintype.sum_sum_type, A, mul_zero, Finset.sum_const_zero, zero_add,
        Fintype.sum_unique] at h
      have hv_term : (∑ i' : ι, uall (Sum.inr (Sum.inl i')) * (if i' = i then (-1 : ℚ) else 0)) = -v i := by
        simp [v]
      rw [hv_term] at h
      have hpq :
          (∑ j : κ, p j * M i j) + (∑ j : κ, q j * (-M i j)) = -(∑ j : κ, M i j * w j) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [w]; ring
      change -v i + ((∑ j : κ, p j * M i j) + ((∑ j : κ, q j * (-M i j)) + t * b i)) = 0 at h
      have hvi := hv_nonneg i
      linarith
    have hrhs_lt : (∑ i : ι, u i * b i) < ∑ j : κ, c j * w j := by
      have h := hub
      simp only [Fintype.sum_sum_type, rhs, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h
      have hpq :
          (∑ j : κ, p j * c j) + (∑ j : κ, q j * (-c j)) = -(∑ j : κ, c j * w j) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [w]; ring
      change (∑ i : ι, u i * b i) + ((∑ j : κ, p j * c j) + (∑ j : κ, q j * (-c j))) < 0 at h
      linarith
    rcases eq_or_lt_of_le ht_nonneg with ht0 | htpos
    · rcases hx₀ with ⟨x₀, hx₀⟩
      rcases hy₀ with ⟨y₀, hy₀_nonneg, hy₀_eq⟩
      have hub_nonneg : 0 ≤ ∑ i : ι, u i * b i := by
        calc
          (0 : ℚ) = ∑ j : κ, (0 : ℚ) * x₀ j := by simp
          _ = ∑ j : κ, (∑ i : ι, u i * M i j) * x₀ j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp [hcol_x j, ← ht0]
          _ = ∑ i : ι, u i * (∑ j : κ, M i j * x₀ j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : ι, u i * b i :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx₀ i) (hu_nonneg i)
      have hcw_nonpos : (∑ j : κ, c j * w j) ≤ 0 := by
        calc
          ∑ j : κ, c j * w j
            = ∑ j : κ, (∑ i : ι, y₀ i * M i j) * w j := by
                refine Finset.sum_congr rfl fun j _ => by rw [hy₀_eq j]
          _ = ∑ i : ι, y₀ i * (∑ j : κ, M i j * w j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : ι, y₀ i * 0 := by
                refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hy₀_nonneg i)
                have := hcol_y i
                rwa [← ht0, zero_mul] at this
          _ = 0 := by simp
      linarith
    · have hmul_le : t * (∑ j : κ, c j * w j) ≤ t * (∑ i : ι, u i * b i) := by
        calc
          t * (∑ j : κ, c j * w j)
            = ∑ j : κ, (t * c j) * w j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : κ, (∑ i : ι, u i * M i j) * w j := by
                refine Finset.sum_congr rfl fun j _ => by rw [hcol_x j]
          _ = ∑ i : ι, u i * (∑ j : κ, M i j * w j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : ι, u i * (t * b i) :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcol_y i) (hu_nonneg i)
          _ = t * (∑ i : ι, u i * b i) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
      have hle : (∑ j : κ, c j * w j) ≤ ∑ i : ι, u i * b i :=
        le_of_mul_le_mul_left hmul_le htpos
      linarith

end NoiseProgram
open Finset Sum NoiseProgram
set_option maxHeartbeats 2600000 in
theorem Conjectures.Goldbach.Hpq18aNoiseDual : (by
  classical
  exact
    ∀ N d : ℕ, 0 < N → d ≤ N →
      let S := Finset.Icc 1 N
      let K := Finset.Icc 1 d
      let ok := fun (c : ℕ → ℚ) (e : ℚ) =>
        ∀ i ∈ S, |1 + ∑ k ∈ K, c k * Nat.choose i k| ≤ e

      ∀ (M : ℚ) (b : ℕ → ℚ), 0 < M → (∀ k ∈ K, 0 ≤ b k) →
        let cost := fun (c : ℕ → ℚ) (e : ℚ) => M*e + ∑ k ∈ K, b k * |c k|
        let good := fun y : ℕ → ℚ => (∑ i ∈ S, |y i|) ≤ M ∧
          ∀ k ∈ K, |∑ i ∈ S, y i * Nat.choose i k| ≤ b k
        ∃ (c y : ℕ → ℚ) (e : ℚ), ok c e ∧ good y ∧ cost c e = (∑ i ∈ S, y i) ∧
          (∀ a t, ok a t → cost c e ≤ cost a t) ∧
          ∀ z, good z → (∑ i ∈ S, z i) ≤ ∑ i ∈ S, y i) := by
  classical
  intro N d hn hd S K ok M b hm hb cost good
  have weak (c : ℕ → ℚ) (e : ℚ) (hc : ok c e) (y : ℕ → ℚ) (hy : good y) :
      (∑ i ∈ S, y i) ≤ cost c e := by
    have hi : 1 ∈ S := mem_Icc.mpr ⟨le_rfl,hn⟩
    have he := (abs_nonneg _).trans (hc 1 hi)
    have first : (∑ i ∈ S, y i * (1 + ∑ k ∈ K, c k * Nat.choose i k)) ≤ M*e := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hy.1 he)
      rw [sum_mul]
      exact sum_le_sum fun i hi => (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc i hi) (abs_nonneg _))
    have other : (∑ k ∈ K, -(∑ i ∈ S, y i * Nat.choose i k) * c k) ≤
        ∑ k ∈ K, b k * |c k| := by
      exact sum_le_sum fun k hk => (le_abs_self _).trans (by
        rw [abs_mul,abs_neg]; exact mul_le_mul_of_nonneg_right (hy.2 k hk) (abs_nonneg _))
    have h : (∑ i ∈ S, y i * (1 + ∑ k ∈ K, c k * Nat.choose i k)) =
        (∑ i ∈ S, y i) + ∑ k ∈ K, (∑ i ∈ S, y i * Nat.choose i k) * c k := by
      simp_rw [mul_add,mul_one,mul_sum]
      rw [sum_add_distrib,sum_comm (s:=S) (t:=K)]
      congr 1
      exact sum_congr rfl fun k _ => by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [h] at first
    simp_rw [neg_mul,sum_neg_distrib] at other
    unfold cost
    linarith
  let R := (↥S ⊕ ↥S) ⊕ (↥K ⊕ ↥K)
  let C := (↥K ⊕ ↥K) ⊕ Unit
  let A : R → C → ℚ := fun r j => match r,j with
    | inl (inl i),inl (inl k) => (Nat.choose i.val k.val : ℚ)
    | inl (inr i),inl (inl k) => -(Nat.choose i.val k.val : ℚ)
    | inl _,inl (inr _) => 0
    | inl _,inr _ => -1
    | inr (inl k),inl (inl t) => if k = t then 1 else 0
    | inr (inr k),inl (inl t) => if k = t then -1 else 0
    | inr (inl k),inl (inr t) => if k = t then -1 else 0
    | inr (inr k),inl (inr t) => if k = t then -1 else 0
    | inr _,inr _ => 0
  let rhs : R → ℚ := fun r => match r with
    | inl (inl _) => -1
    | inl (inr _) => 1
    | inr _ => 0
  let obj : C → ℚ := fun j => match j with
    | inl (inl _) => 0
    | inl (inr k) => -b k.val
    | inr _ => -M
  have primal : ∃ x : C → ℚ, ∀ r : R, (∑ j : C, A r j * x j) ≤ rhs r := by
    refine ⟨Sum.elim (fun _ => 0) (fun _ => 1),?_⟩
    rintro ((i|i)|(k|k)) <;> simp [C,Fintype.sum_sum_type,A,rhs]
  have dual : ∃ y : R → ℚ, (∀ i, 0 ≤ y i) ∧ ∀ j, (∑ r : R, y r * A r j) = obj j := by
    let i0 : ↥S := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
    let p := fun i => if i = i0 then M/2 else 0
    let q := fun k : ↥K => b k / 2
    refine ⟨Sum.elim (Sum.elim p p) (Sum.elim q q),?_,?_⟩
    · rintro ((i|i)|(k|k))
      · simp only [Sum.elim_inl,p]; split <;> linarith
      · simp only [Sum.elim_inr,Sum.elim_inl,p]; split <;> linarith
      · exact div_nonneg (hb _ k.property) (by norm_num : (0:ℚ) ≤ 2)
      · exact div_nonneg (hb _ k.property) (by norm_num : (0:ℚ) ≤ 2)
    · rintro ((k|k)|u)
      · simp [R,Fintype.sum_sum_type,A,obj,mul_ite,sum_neg_distrib]
      · simp [R,Fintype.sum_sum_type,A,obj,mul_ite,q]; ring
      · simp [R,Fintype.sum_sum_type,A,obj,p,sum_neg_distrib]
  obtain ⟨x,y,hx,nn,hy,eq⟩ := lp_strong_duality A rhs obj primal dual
  let c := fun k => if h : k ∈ K then x (inl (inl ⟨k,h⟩)) else 0
  let z := fun i => if h : i ∈ S then y (inl (inl ⟨i,h⟩)) - y (inl (inr ⟨i,h⟩)) else 0
  let e := x (inr ())
  have cv (k : ↥K) : c k.val = x (inl (inl k)) := by
    unfold c; rw [dif_pos k.property]
  have zv (i : ↥S) : z i.val = y (inl (inl i)) - y (inl (inr i)) := by
    unfold z; rw [dif_pos i.property]
  have hc : ok c e := by
    intro i hi
    have a := hx (inl (inl ⟨i,hi⟩))
    have p := hx (inl (inr ⟨i,hi⟩))
    simp [C,Fintype.sum_sum_type,A,rhs,sum_neg_distrib] at a p
    rw [← sum_coe_sort K]
    simp only [cv]
    unfold e
    simp_rw [mul_comm (x _)]
    exact abs_le.mpr ⟨by linarith!,by linarith!⟩
  have penalty (k : ↥K) : |x (inl (inl k))| ≤ x (inl (inr k)) := by
    have a := hx (inr (inl k))
    have p := hx (inr (inr k))
    simp [C,Fintype.sum_sum_type,A,rhs,ite_mul] at a p
    exact abs_le.mpr ⟨by linarith!,by linarith!⟩
  have hz : good z := by
    constructor
    · have q := hy (inr ())
      simp [R,Fintype.sum_sum_type,A,obj,sum_neg_distrib] at q
      rw [← sum_coe_sort S]
      calc
        _ ≤ ∑ i : ↥S, (y (inl (inl i)) + y (inl (inr i))) := by
          refine sum_le_sum fun i _ => ?_
          simp only [zv]
          have w := nn (inl (inl i))
          have v := nn (inl (inr i))
          exact abs_le.mpr ⟨by linarith!,by linarith!⟩
        _ ≤ M := by rw [sum_add_distrib]; linarith!
    · intro k hk
      let j : ↥K := ⟨k,hk⟩
      have a := hy (inl (inl j))
      have p := hy (inl (inr j))
      have w := nn (inr (inl j))
      have v := nn (inr (inr j))
      simp [R,Fintype.sum_sum_type,A,obj,mul_ite,sum_neg_distrib] at a p
      rw [← sum_coe_sort S]
      simp only [zv,sub_mul,sum_sub_distrib]
      exact abs_le.mpr ⟨by linarith!,by linarith!⟩
  have upper : cost c e ≤ ∑ i ∈ S, z i := by
    simp [C,R,Fintype.sum_sum_type,rhs,obj,sum_neg_distrib] at eq
    unfold cost e
    rw [← sum_coe_sort S,← sum_coe_sort K]
    simp only [zv,cv,sum_sub_distrib]
    have r := sum_le_sum (s:=univ) fun (k : ↥K) _ =>
      mul_le_mul_of_nonneg_left (penalty k) (hb _ k.property)
    linarith!
  have hit := le_antisymm upper (weak c e hc z hz)
  exact ⟨c,z,e,hc,hz,hit,fun a t h => hit.le.trans (weak a t h z hz),
    fun v hv => (weak c e hc v hv).trans hit.le⟩
