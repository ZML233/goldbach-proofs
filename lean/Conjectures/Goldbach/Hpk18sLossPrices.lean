import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpk18sLossPricesAux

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

/-! ### Part 3: Weak & Strong Duality for `Hpk18sLossPrices` -/

private lemma weak_duality (T P J : Finset ℕ) (g b : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (W : ℕ → Finset (ℕ × ℕ)) (hW : ∀ j ∈ J, W j ⊆ T ×ˢ P)
    (y : ℕ → ℚ) (x : ℕ → ℕ → ℚ)
    (hok : (∀ t ∈ T, 0 ≤ y t ∧ y t ≤ 1 ∧ (∑ p ∈ P, x t p) = (g t : ℚ) * y t ∧
              ∀ p ∈ P, 0 ≤ x t p ∧ x t p ≤ (u t p : ℚ) * y t) ∧
            (∀ j ∈ J, (∑ z ∈ W j, x z.1 z.2) ≤ (b j : ℚ)))
    (a l : ℕ → ℚ) (ha : ∀ j ∈ J, 0 ≤ a j) :
    (∑ t ∈ T, y t) ≤
      (∑ j ∈ J, (b j : ℚ) * a j) + ∑ t ∈ T, max 0 (1 - (g t : ℚ) * l t +
        ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ∑ j ∈ J.filter (fun j => (t, p) ∈ W j), a j)) := by
  classical
  let ctp : ℕ → ℕ → ℚ := fun t p => ∑ j ∈ J.filter (fun j => (t, p) ∈ W j), a j
  have hrow : ∀ t ∈ T,
      y t - (∑ p ∈ P, x t p * ctp t p) ≤
        max 0 (1 - (g t : ℚ) * l t + ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ctp t p)) := by
    intro t ht
    rcases hok.1 t ht with ⟨hy0, hy1, hxeq, hxcap⟩
    have hcell :
        (∑ p ∈ P, x t p * (l t - ctp t p)) ≤
          y t * ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ctp t p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rcases hxcap p hp with ⟨hx0, hxle⟩
      have h1 : x t p * (l t - ctp t p) ≤ x t p * max 0 (l t - ctp t p) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hx0
      have h2 : x t p * max 0 (l t - ctp t p) ≤ ((u t p : ℚ) * y t) * max 0 (l t - ctp t p) :=
        mul_le_mul_of_nonneg_right hxle (le_max_left _ _)
      linarith
    have hlhs :
        (∑ p ∈ P, x t p * (l t - ctp t p)) =
          (g t : ℚ) * y t * l t - ∑ p ∈ P, x t p * ctp t p := by
      have hexp :
          (∑ p ∈ P, x t p * (l t - ctp t p)) =
            (∑ p ∈ P, x t p) * l t - ∑ p ∈ P, x t p * ctp t p := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hexp, hxeq]
    have hstep1 :
        y t - ∑ p ∈ P, x t p * ctp t p ≤
          y t * (1 - (g t : ℚ) * l t + ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ctp t p)) := by
      linarith
    have hstep2 :
        y t * (1 - (g t : ℚ) * l t + ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ctp t p)) ≤
          y t * max 0 (1 - (g t : ℚ) * l t + ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ctp t p)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hy0
    have hstep3 :
        y t * max 0 (1 - (g t : ℚ) * l t + ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ctp t p)) ≤
          1 * max 0 (1 - (g t : ℚ) * l t + ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ctp t p)) :=
      mul_le_mul_of_nonneg_right hy1 (le_max_left _ _)
    linarith
  have hsum_rows :
      (∑ t ∈ T, y t) - (∑ t ∈ T, ∑ p ∈ P, x t p * ctp t p) ≤
        ∑ t ∈ T, max 0 (1 - (g t : ℚ) * l t +
          ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ctp t p)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hrow
  have hswap :
      (∑ t ∈ T, ∑ p ∈ P, x t p * ctp t p) =
        ∑ j ∈ J, a j * (∑ z ∈ W j, x z.1 z.2) := by
    have h1 :
        (∑ t ∈ T, ∑ p ∈ P, x t p * ctp t p) =
          ∑ t ∈ T, ∑ p ∈ P, ∑ j ∈ J, if (t, p) ∈ W j then x t p * a j else 0 := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => ?_
      simp only [ctp, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have h2 :
        (∑ t ∈ T, ∑ p ∈ P, ∑ j ∈ J, if (t, p) ∈ W j then x t p * a j else 0) =
          ∑ j ∈ J, ∑ t ∈ T, ∑ p ∈ P, if (t, p) ∈ W j then x t p * a j else 0 := by
      have ha' :
          (∑ t ∈ T, ∑ p ∈ P, ∑ j ∈ J, if (t, p) ∈ W j then x t p * a j else 0) =
            ∑ t ∈ T, ∑ j ∈ J, ∑ p ∈ P, if (t, p) ∈ W j then x t p * a j else 0 :=
        Finset.sum_congr rfl fun t _ => Finset.sum_comm
      rw [ha', Finset.sum_comm]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_product']
    have hfilt :
        (∑ z ∈ T ×ˢ P, if z ∈ W j then x z.1 z.2 * a j else 0) =
          ∑ z ∈ (T ×ˢ P).filter (fun z => z ∈ W j), x z.1 z.2 * a j := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hfeq : (T ×ˢ P).filter (fun z => z ∈ W j) = W j := by
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hW j hj h, h⟩⟩
    rw [hfeq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => mul_comm _ _
  have hbudget :
      (∑ t ∈ T, ∑ p ∈ P, x t p * ctp t p) ≤ ∑ j ∈ J, (b j : ℚ) * a j := by
    rw [hswap]
    refine Finset.sum_le_sum fun j hj => ?_
    have hle := mul_le_mul_of_nonneg_left (hok.2 j hj) (ha j hj)
    linarith
  linarith

private abbrev LPCol (T P : Finset ℕ) : Type :=
  {t // t ∈ T} ⊕ ({t // t ∈ T} × {p // p ∈ P})

private abbrev LPRow (T P J : Finset ℕ) : Type :=
  {t // t ∈ T} ⊕
  {t // t ∈ T} ⊕
  {t // t ∈ T} ⊕
  {t // t ∈ T} ⊕
  ({t // t ∈ T} × {p // p ∈ P}) ⊕
  ({t // t ∈ T} × {p // p ∈ P}) ⊕
  {j // j ∈ J}

private lemma strong_duality_loss_prices (T P J : Finset ℕ) (g b : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (W : ℕ → Finset (ℕ × ℕ)) (hW : ∀ j ∈ J, W j ⊆ T ×ˢ P) :
    ∃ (y : ℕ → ℚ) (x : ℕ → ℕ → ℚ) (a l : ℕ → ℚ),
      ((∀ t ∈ T, 0 ≤ y t ∧ y t ≤ 1 ∧ (∑ p ∈ P, x t p) = (g t : ℚ) * y t ∧
          ∀ p ∈ P, 0 ≤ x t p ∧ x t p ≤ (u t p : ℚ) * y t) ∧
        (∀ j ∈ J, (∑ z ∈ W j, x z.1 z.2) ≤ (b j : ℚ))) ∧
      (∀ j ∈ J, 0 ≤ a j) ∧
      (∑ t ∈ T, y t) =
        (∑ j ∈ J, (b j : ℚ) * a j) + ∑ t ∈ T, max 0 (1 - (g t : ℚ) * l t +
          ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ∑ j ∈ J.filter (fun j => (t, p) ∈ W j), a j)) := by
  classical
  let M : LPRow T P J → LPCol T P → ℚ := fun i v =>
    match i, v with
    -- 1. -y_t ≤ 0
    | Sum.inl t, Sum.inl t' => if t = t' then -1 else 0
    | Sum.inl _, Sum.inr _ => 0
    -- 2. y_t ≤ 1
    | Sum.inr (Sum.inl t), Sum.inl t' => if t = t' then 1 else 0
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    -- 3. (∑_p x_{t,p}) - g_t * y_t ≤ 0
    | Sum.inr (Sum.inr (Sum.inl t)), Sum.inl t' => if t = t' then -(g t.1 : ℚ) else 0
    | Sum.inr (Sum.inr (Sum.inl t)), Sum.inr (t', _) => if t = t' then 1 else 0
    -- 4. -(∑_p x_{t,p}) + g_t * y_t ≤ 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))), Sum.inl t' => if t = t' then (g t.1 : ℚ) else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))), Sum.inr (t', _) => if t = t' then -1 else 0
    -- 5. -x_{t,p} ≤ 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tp)))), Sum.inr tp' => if tp = tp' then -1 else 0
    -- 6. x_{t,p} - u_{t,p} * y_t ≤ 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tp))))), Sum.inl t' =>
        if tp.1 = t' then -(u tp.1.1 tp.2.1 : ℚ) else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tp))))), Sum.inr tp' =>
        if tp = tp' then 1 else 0
    -- 7. ∑_{(t,p) ∈ W j} x_{t,p} ≤ b_j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))), Sum.inr (t', p') =>
        if (t'.1, p'.1) ∈ W j.1 then 1 else 0
  let rhs : LPRow T P J → ℚ := fun i =>
    match i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) => (b j.1 : ℚ)
  let obj : LPCol T P → ℚ := fun v =>
    match v with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  have hx₀ : ∃ x : LPCol T P → ℚ, ∀ i : LPRow T P J, (∑ v : LPCol T P, M i v * x v) ≤ rhs i := by
    refine ⟨fun _ => 0, fun i => ?_⟩
    simp only [mul_zero, Finset.sum_const_zero]
    rcases i with t | t | t | t | tp | tp | j <;> simp [rhs]
  have hy₀ : ∃ y : LPRow T P J → ℚ,
      (∀ i : LPRow T P J, 0 ≤ y i) ∧ (∀ v : LPCol T P, (∑ i : LPRow T P J, y i * M i v) = obj v) := by
    let y0 : LPRow T P J → ℚ := fun i =>
      match i with
      | Sum.inr (Sum.inl _) => 1
      | _ => 0
    refine ⟨y0, ?_, ?_⟩
    · intro i
      rcases i with t | t | t | t | tp | tp | j <;> simp [y0]
    · intro v
      rcases v with t | ⟨t, p⟩ <;>
        simp [y0, M, obj, Fintype.sum_sum_type]
  rcases lp_strong_duality M rhs obj hx₀ hy₀ with ⟨xopt, yopt, hprimal, hdual0, hdualeq, hopt⟩
  -- Extract primal variables (y, x) extended by 0 outside T, P
  let y : ℕ → ℚ := fun t => if ht : t ∈ T then xopt (Sum.inl ⟨t, ht⟩) else 0
  let x : ℕ → ℕ → ℚ := fun t p =>
    if ht : t ∈ T then if hp : p ∈ P then xopt (Sum.inr (⟨t, ht⟩, ⟨p, hp⟩)) else 0 else 0
  -- Extract dual variables
  let σ : {t // t ∈ T} → ℚ := fun t => yopt (Sum.inl t)
  let w : {t // t ∈ T} → ℚ := fun t => yopt (Sum.inr (Sum.inl t))
  let lp : {t // t ∈ T} → ℚ := fun t => yopt (Sum.inr (Sum.inr (Sum.inl t)))
  let lm : {t // t ∈ T} → ℚ := fun t => yopt (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
  let τ : ({t // t ∈ T} × {p // p ∈ P}) → ℚ := fun tp =>
    yopt (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tp)))))
  let z : ({t // t ∈ T} × {p // p ∈ P}) → ℚ := fun tp =>
    yopt (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tp))))))
  let aSub : {j // j ∈ J} → ℚ := fun j =>
    yopt (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))))
  let a : ℕ → ℚ := fun j => if hj : j ∈ J then aSub ⟨j, hj⟩ else 0
  let l : ℕ → ℚ := fun t => if ht : t ∈ T then lm ⟨t, ht⟩ - lp ⟨t, ht⟩ else 0
  -- Verify ok y x
  have hok :
      (∀ t ∈ T, 0 ≤ y t ∧ y t ≤ 1 ∧ (∑ p ∈ P, x t p) = (g t : ℚ) * y t ∧
          ∀ p ∈ P, 0 ≤ x t p ∧ x t p ≤ (u t p : ℚ) * y t) ∧
      (∀ j ∈ J, (∑ p ∈ W j, x p.1 p.2) ≤ (b j : ℚ)) := by
    constructor
    · intro t ht
      let ts : {t // t ∈ T} := ⟨t, ht⟩
      have hyt : y t = xopt (Sum.inl ts) := by simp [y, ht, ts]
      have h1 : 0 ≤ y t := by
        have h := hprimal (Sum.inl ts)
        simp only [Fintype.sum_sum_type, M, rhs, zero_mul, Finset.sum_const_zero, add_zero] at h
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
        linarith
      have h2 : y t ≤ 1 := by
        have h := hprimal (Sum.inr (Sum.inl ts))
        simp only [Fintype.sum_sum_type, M, rhs, zero_mul, Finset.sum_const_zero, add_zero] at h
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
        linarith
      have hsumx :
          (∑ tp : {t // t ∈ T} × {p // p ∈ P},
            (if ts = tp.1 then (1 : ℚ) else 0) * xopt (Sum.inr tp)) = ∑ p ∈ P, x t p := by
        rw [Fintype.sum_prod_type]
        have hinner :
            (∑ t' : {t // t ∈ T}, ∑ p' : {p // p ∈ P},
              (if ts = t' then (1 : ℚ) else 0) * xopt (Sum.inr (t', p'))) =
              ∑ p' : {p // p ∈ P}, xopt (Sum.inr (ts, p')) := by
          have : ∀ t' : {t // t ∈ T},
              (∑ p' : {p // p ∈ P}, (if ts = t' then (1 : ℚ) else 0) * xopt (Sum.inr (t', p'))) =
                if ts = t' then ∑ p' : {p // p ∈ P}, xopt (Sum.inr (t', p')) else 0 := by
            intro t'
            split_ifs <;> simp
          simp_rw [this]
          simp
        rw [hinner, ← Finset.sum_coe_sort P (fun p => x t p)]
        refine Finset.sum_congr rfl fun p' _ => ?_
        simp [x, ht, p'.2, ts]
      have h3 : (∑ p ∈ P, x t p) = (g t : ℚ) * y t := by
        have hle := hprimal (Sum.inr (Sum.inr (Sum.inl ts)))
        have hge := hprimal (Sum.inr (Sum.inr (Sum.inr (Sum.inl ts))))
        simp only [Fintype.sum_sum_type, M, rhs] at hle hge
        have ht1 :
            (∑ t' : {t // t ∈ T}, (if ts = t' then -(g ts.1 : ℚ) else 0) * xopt (Sum.inl t')) =
              -(g t : ℚ) * y t := by
          simp [hyt, ts]
        have ht2 :
            (∑ t' : {t // t ∈ T}, (if ts = t' then (g ts.1 : ℚ) else 0) * xopt (Sum.inl t')) =
              (g t : ℚ) * y t := by
          simp [hyt, ts]
        have hnegx :
            (∑ tp : {t // t ∈ T} × {p // p ∈ P},
              (if ts = tp.1 then (-1 : ℚ) else 0) * xopt (Sum.inr tp)) = -(∑ p ∈ P, x t p) := by
          rw [← hsumx, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun tp _ => ?_
          split_ifs <;> ring
        rw [ht1, hsumx] at hle
        rw [ht2, hnegx] at hge
        linarith
      have h4 : ∀ p ∈ P, 0 ≤ x t p ∧ x t p ≤ (u t p : ℚ) * y t := by
        intro p hp
        let ps : {p // p ∈ P} := ⟨p, hp⟩
        have hxtp : x t p = xopt (Sum.inr (ts, ps)) := by simp [x, ht, hp, ts, ps]
        have hx0 : 0 ≤ x t p := by
          have h := hprimal (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ts, ps))))))
          simp only [Fintype.sum_sum_type, M, rhs, zero_mul, Finset.sum_const_zero, zero_add] at h
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
          linarith
        have hxle : x t p ≤ (u t p : ℚ) * y t := by
          have h := hprimal (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ts, ps)))))))
          simp only [Fintype.sum_sum_type, M, rhs] at h
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
          change -(u t p : ℚ) * xopt (Sum.inl ts) + 1 * xopt (Sum.inr (ts, ps)) ≤ 0 at h
          rw [← hyt, ← hxtp] at h
          linarith
        exact ⟨hx0, hxle⟩
      exact ⟨h1, h2, h3, h4⟩
    · intro j hj
      let js : {j // j ∈ J} := ⟨j, hj⟩
      have h := hprimal (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr js))))))
      simp only [Fintype.sum_sum_type, M, rhs, zero_mul, Finset.sum_const_zero, zero_add] at h
      have hsumW :
          (∑ tp : {t // t ∈ T} × {p // p ∈ P},
            (if (tp.1.1, tp.2.1) ∈ W j then (1 : ℚ) else 0) * xopt (Sum.inr tp)) =
            ∑ q ∈ W j, x q.1 q.2 := by
        rw [Fintype.sum_prod_type]
        have hrew :
            (∑ t' : {t // t ∈ T}, ∑ p' : {p // p ∈ P},
              (if (t'.1, p'.1) ∈ W j then (1 : ℚ) else 0) * xopt (Sum.inr (t', p'))) =
              ∑ t ∈ T, ∑ p ∈ P, if (t, p) ∈ W j then x t p else 0 := by
          rw [← Finset.sum_coe_sort T]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [← Finset.sum_coe_sort P]
          refine Finset.sum_congr rfl fun p' _ => ?_
          split_ifs <;> simp [x, t'.2, p'.2]
        rw [hrew, ← Finset.sum_product']
        simp only [Prod.mk.eta]
        rw [← Finset.sum_filter]
        have hfeq : (T ×ˢ P).filter (fun q => q ∈ W j) = W j := by
          ext q
          simp only [Finset.mem_filter]
          exact ⟨fun hq => hq.2, fun hq => ⟨hW j hj hq, hq⟩⟩
        rw [hfeq]
      rw [← hsumW]
      exact h
  have ha_nonneg : ∀ j ∈ J, 0 ≤ a j := by
    intro j hj
    simp only [a, hj, ↓reduceDIte]
    exact hdual0 _
  -- Dual constraints give value a l ≤ dual objective
  have hz_bound : ∀ (ts : {t // t ∈ T}) (ps : {p // p ∈ P}),
      max 0 (l ts.1 - ∑ j ∈ J.filter (fun j => (ts.1, ps.1) ∈ W j), a j) ≤ z (ts, ps) := by
    intro ts ps
    have h := hdualeq (Sum.inr (ts, ps))
    simp only [Fintype.sum_sum_type, M, obj, mul_zero, Finset.sum_const_zero, zero_add] at h
    have hlp :
        (∑ t' : {t // t ∈ T}, lp t' * (if t' = ts then (1 : ℚ) else 0)) = lp ts := by
      simp
    have hlm :
        (∑ t' : {t // t ∈ T}, lm t' * (if t' = ts then (-1 : ℚ) else 0)) = -lm ts := by
      simp
    have hτ :
        (∑ tp' : {t // t ∈ T} × {p // p ∈ P}, τ tp' * (if tp' = (ts, ps) then (-1 : ℚ) else 0)) =
          -τ (ts, ps) := by
      simp
    have hz' :
        (∑ tp' : {t // t ∈ T} × {p // p ∈ P}, z tp' * (if tp' = (ts, ps) then (1 : ℚ) else 0)) =
          z (ts, ps) := by
      simp
    have ha_sum :
        (∑ j' : {j // j ∈ J}, aSub j' * (if (ts.1, ps.1) ∈ W j'.1 then (1 : ℚ) else 0)) =
          ∑ j ∈ J.filter (fun j => (ts.1, ps.1) ∈ W j), a j := by
      rw [Finset.sum_filter, ← Finset.sum_coe_sort J]
      refine Finset.sum_congr rfl fun j' _ => ?_
      split_ifs <;> simp [a, j'.2]
    change (∑ t' : {t // t ∈ T}, lp t' * (if t' = ts then (1 : ℚ) else 0)) +
      ((∑ t' : {t // t ∈ T}, lm t' * (if t' = ts then (-1 : ℚ) else 0)) +
      ((∑ tp' : {t // t ∈ T} × {p // p ∈ P}, τ tp' * (if tp' = (ts, ps) then (-1 : ℚ) else 0)) +
      ((∑ tp' : {t // t ∈ T} × {p // p ∈ P}, z tp' * (if tp' = (ts, ps) then (1 : ℚ) else 0)) +
      (∑ j' : {j // j ∈ J}, aSub j' * (if (ts.1, ps.1) ∈ W j'.1 then (1 : ℚ) else 0))))) = 0 at h
    rw [hlp, hlm, hτ, hz', ha_sum] at h
    have hl_eq : l ts.1 = lm ts - lp ts := by simp [l, ts.2]
    have hτ0 : 0 ≤ τ (ts, ps) := hdual0 _
    have hz0 : 0 ≤ z (ts, ps) := hdual0 _
    refine max_le hz0 ?_
    linarith
  have hw_bound : ∀ ts : {t // t ∈ T},
      max 0 (1 - (g ts.1 : ℚ) * l ts.1 +
        ∑ p ∈ P, (u ts.1 p : ℚ) * max 0 (l ts.1 - ∑ j ∈ J.filter (fun j => (ts.1, p) ∈ W j), a j)) ≤
        w ts := by
    intro ts
    have h := hdualeq (Sum.inl ts)
    simp only [Fintype.sum_sum_type, M, obj, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h
    have hσ : (∑ t' : {t // t ∈ T}, σ t' * (if t' = ts then (-1 : ℚ) else 0)) = -σ ts := by simp
    have hw : (∑ t' : {t // t ∈ T}, w t' * (if t' = ts then (1 : ℚ) else 0)) = w ts := by simp
    have hlp : (∑ t' : {t // t ∈ T}, lp t' * (if t' = ts then -(g t'.1 : ℚ) else 0)) =
        -(g ts.1 : ℚ) * lp ts := by
      simp [mul_comm]
    have hlm : (∑ t' : {t // t ∈ T}, lm t' * (if t' = ts then (g t'.1 : ℚ) else 0)) =
        (g ts.1 : ℚ) * lm ts := by
      simp [mul_comm]
    have hzsum :
        (∑ tp' : {t // t ∈ T} × {p // p ∈ P},
          z tp' * (if tp'.1 = ts then -(u tp'.1.1 tp'.2.1 : ℚ) else 0)) =
          -(∑ ps : {p // p ∈ P}, (u ts.1 ps.1 : ℚ) * z (ts, ps)) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ t' : {t // t ∈ T},
          (∑ ps : {p // p ∈ P}, z (t', ps) * (if t' = ts then -(u t'.1 ps.1 : ℚ) else 0)) =
            if t' = ts then -(∑ ps : {p // p ∈ P}, (u t'.1 ps.1 : ℚ) * z (t', ps)) else 0 := by
        intro t'
        split_ifs
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ps _ => by ring
        · simp
      simp_rw [hinner]
      simp
    change (∑ t' : {t // t ∈ T}, σ t' * (if t' = ts then (-1 : ℚ) else 0)) +
      ((∑ t' : {t // t ∈ T}, w t' * (if t' = ts then (1 : ℚ) else 0)) +
      ((∑ t' : {t // t ∈ T}, lp t' * (if t' = ts then -(g t'.1 : ℚ) else 0)) +
      ((∑ t' : {t // t ∈ T}, lm t' * (if t' = ts then (g t'.1 : ℚ) else 0)) +
      (∑ tp' : {t // t ∈ T} × {p // p ∈ P},
        z tp' * (if tp'.1 = ts then -(u tp'.1.1 tp'.2.1 : ℚ) else 0))))) = 1 at h
    rw [hσ, hw, hlp, hlm, hzsum] at h
    have hl_eq : l ts.1 = lm ts - lp ts := by simp [l, ts.2]
    have hσ0 : 0 ≤ σ ts := hdual0 _
    have hw0 : 0 ≤ w ts := hdual0 _
    have hsum_le :
        (∑ p ∈ P, (u ts.1 p : ℚ) * max 0 (l ts.1 - ∑ j ∈ J.filter (fun j => (ts.1, p) ∈ W j), a j)) ≤
          ∑ ps : {p // p ∈ P}, (u ts.1 ps.1 : ℚ) * z (ts, ps) := by
      rw [← Finset.sum_coe_sort P]
      refine Finset.sum_le_sum fun ps _ => ?_
      exact mul_le_mul_of_nonneg_left (hz_bound ts ps) (Nat.cast_nonneg _)
    refine max_le hw0 ?_
    have hgl : (g ts.1 : ℚ) * l ts.1 = (g ts.1 : ℚ) * lm ts - (g ts.1 : ℚ) * lp ts := by
      rw [hl_eq]; ring
    linarith
  -- Compare primal objective and dual objective from hopt
  have hprimal_obj : (∑ v : LPCol T P, obj v * xopt v) = ∑ t ∈ T, y t := by
    rw [Fintype.sum_sum_type]
    simp only [obj, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun ts _ => ?_
    simp [y, ts.2]
  have hdual_obj :
      (∑ i : LPRow T P J, rhs i * yopt i) = (∑ j ∈ J, (b j : ℚ) * a j) + ∑ ts : {t // t ∈ T}, w ts := by
    simp only [Fintype.sum_sum_type, rhs, zero_mul, one_mul, Finset.sum_const_zero, zero_add]
    rw [add_comm]
    congr 1
    rw [← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun js _ => ?_
    simp [a, js.2, aSub]
  have hval_le :
      (∑ j ∈ J, (b j : ℚ) * a j) + ∑ t ∈ T, max 0 (1 - (g t : ℚ) * l t +
        ∑ p ∈ P, (u t p : ℚ) * max 0 (l t - ∑ j ∈ J.filter (fun j => (t, p) ∈ W j), a j)) ≤
        ∑ t ∈ T, y t := by
    rw [← hprimal_obj, hopt, hdual_obj]
    refine add_le_add le_rfl ?_
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_le_sum fun ts _ => hw_bound ts
  have hle_val := weak_duality T P J g b u W hW y x hok a l ha_nonneg
  exact ⟨y, x, a, l, hok, ha_nonneg, le_antisymm hle_val hval_le⟩

end Hpk18sLossPricesAux

theorem Conjectures.Goldbach.Hpk18sLossPrices : (by
  classical
  exact
    ∀ (T P J : Finset ℕ) (g b : ℕ → ℕ) (u : ℕ → ℕ → ℕ) (W : ℕ → Finset (ℕ × ℕ)),
    (∀ j ∈ J, W j ⊆ T ×ˢ P) →
    let ok := fun (y : ℕ → ℚ) (x : ℕ → ℕ → ℚ) =>
      (∀ t ∈ T, 0 ≤ y t ∧ y t ≤ 1 ∧ (∑ p ∈ P, x t p) = (g t : ℚ)*y t ∧
        ∀ p ∈ P, 0 ≤ x t p ∧ x t p ≤ (u t p : ℚ)*y t) ∧
      (∀ j ∈ J, (∑ z ∈ W j, x z.1 z.2) ≤ (b j : ℚ))
    let value := fun (a l : ℕ → ℚ) =>
      (∑ j ∈ J, (b j : ℚ)*a j) + ∑ t ∈ T, max 0 (1 - (g t : ℚ)*l t +
        ∑ p ∈ P, (u t p : ℚ)*max 0 (l t - ∑ j ∈ J.filter (fun j => (t,p) ∈ W j), a j))
    (∀ y x, ok y x → ∀ a l : ℕ → ℚ, (∀ j ∈ J, 0 ≤ a j) →
      (∑ t ∈ T, y t) ≤ value a l) ∧
      ∃ y x a l, ok y x ∧ (∀ j ∈ J, 0 ≤ a j) ∧ (∑ t ∈ T, y t) = value a l) := by
  classical
  intro T P J g b u W hW ok value
  constructor
  · intro y x hok a l ha
    exact Hpk18sLossPricesAux.weak_duality T P J g b u W hW y x hok a l ha
  · exact Hpk18sLossPricesAux.strong_duality_loss_prices T P J g b u W hW
