import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset

theorem Conjectures.Goldbach.Hpz85mAtoms : (by
  classical
  exact
    ∀ (k : ℕ) (t : ℕ → ℝ), 0 < k → t 0 = 1 → (∀ i < k, t i < t (i+1)) →
      IsGreatest {v : ℝ | ∃ (n : ℕ) (x w : Fin n → ℝ),
        (∀ j, 0 ≤ x j ∧ x j ≤ 1 ∧ 0 ≤ w j) ∧
        (∀ i ≤ k, (∑ j ∈ Finset.univ.filter (fun j => 1 / t i < x j), w j) ≤ (t i)^2) ∧
        v = ∑ j ∈ Finset.univ.filter (fun j => 1 / t k < x j), w j * x j}
        (1 + ∑ i ∈ Finset.range k, ((t (i+1))^2 - (t i)^2) / t i)) := by
  classical
  intro k t hk h0 ht
  have mono (i j : ℕ) (h : i < j) (hj : j ≤ k) : t i < t j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases a : i = j
      · subst i;exact ht j hj
      exact (ih (by omega) (by omega)).trans (ht j hj)
  have lb (i) (hi : i ≤ k) : 1 ≤ t i := by
    by_cases e : i = 0
    · simp [e,h0]
    rw [← h0];exact (mono 0 i (by omega) hi).le
  have pos (i) (hi : i ≤ k) : 0 < t i := zero_lt_one.trans_le (lb i hi)
  let W := fun i => if i = 0 then (0 : ℝ) else (t i)^2
  let D := fun i => W (i+1)-W i
  let C := fun j => ∑ i ∈ range j, D i * (1/t i)
  have eq : C k = 1 + ∑ i ∈ range k, ((t (i+1))^2-(t i)^2)/t i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    unfold C
    rw [sum_range_succ',sum_range_succ']
    simp only [D,W,Nat.succ_ne_zero,ite_false,ite_true,h0,mul_one_div]
    ring
  rw [← eq]
  constructor
  · refine ⟨k,fun j => 1/t j.val,fun j => D j.val,?_,?_,?_⟩
    · intro j
      refine ⟨(one_div_pos.mpr (pos j j.isLt.le)).le,?_,?_⟩
      · simpa using one_div_le_one_div_of_le zero_lt_one (lb j j.isLt.le)
      simp only [D,W,Nat.succ_ne_zero,ite_false]
      split
      · simpa using sq_nonneg (t (j.val+1))
      have a := ht j j.isLt
      have b := pos j j.isLt.le
      nlinarith
    · intro i hi
      have e (j : ℕ) (hj : j < k) : 1/t i < 1/t j ↔ j < i := by
        constructor
        · intro h
          by_contra! l
          rcases l.eq_or_lt with rfl|r
          · exact lt_irrefl _ h
          exact lt_asymm h (one_div_lt_one_div_of_lt (pos i hi) (mono i j r hj.le))
        exact fun r => one_div_lt_one_div_of_lt (pos j hj.le) (mono j i r hi)
      rw [sum_filter,Fin.sum_univ_eq_sum_range (fun j => if 1/t i < 1/t j then D j else 0)]
      calc
        _ = ∑ j ∈ range k, if j < i then D j else 0 := by
          apply sum_congr rfl
          intro j hj
          simp only [e j (mem_range.mp hj)]
        _ = W i - W 0 := by
          rw [← sum_filter,show (range k).filter (· < i) = range i by ext; simp;omega]
          exact sum_range_sub W i
        _ ≤ _ := by simp [W]; split <;> simp [sq_nonneg]
    · have e : (univ.filter fun j : Fin k => 1/t k < 1/t j.val) = univ := by
        apply filter_true_of_mem
        intro j _
        exact one_div_lt_one_div_of_lt (pos j j.isLt.le) (mono j k j.isLt le_rfl)
      rw [e]
      exact (Fin.sum_univ_eq_sum_range (fun i => D i * (1/t i)) k).symm
  rintro v ⟨n,x,w,hx,hw,rfl⟩
  let S := fun i => univ.filter (fun j => 1/t i < x j)
  let M := fun i => ∑ j ∈ S i, w j
  let L := fun i => ∑ j ∈ S i, w j*x j
  have s0 : S 0 = ∅ := by
    ext j; simp [S,h0,not_lt.mpr (hx j).2.1]
  have cap (i) (hi : i ≤ k) : M i ≤ W i := by
    by_cases e : i = 0
    · simp [e,W,M,s0]
    simpa [W,e] using (show M i ≤ (t i)^2 from hw i hi)
  have bound (i) (hi : i ≤ k) : L i ≤ C i + (M i-W i)*(1/t i) := by
    induction i with
    | zero => simp [L,M,C,W,s0]
    | succ i ih =>
      have r := one_div_lt_one_div_of_lt (pos i (by omega)) (ht i hi)
      have sub : S i ⊆ S (i+1) := fun j hj =>
        mem_filter.mpr ⟨mem_univ _,r.trans (mem_filter.mp hj).2⟩
      have step : L (i+1) - L i ≤ (M (i+1)-M i)*(1/t i) := by
        unfold L M
        rw [← sum_sdiff sub,← sum_sdiff sub,add_sub_cancel_right,add_sub_cancel_right,sum_mul]
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (hx j).2.2
        exact le_of_not_gt (fun l => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,l⟩))
      have cmp := mul_le_mul_of_nonpos_left r.le (sub_nonpos.mpr (cap i.succ hi))
      have ce : C (i+1) = C i + (W (i+1)-W i)*(1/t i) := sum_range_succ _ i
      rw [ce]
      linarith [ih (by omega)]
  exact (bound k le_rfl).trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (cap k le_rfl)) (one_div_pos.mpr (pos k le_rfl)).le))
