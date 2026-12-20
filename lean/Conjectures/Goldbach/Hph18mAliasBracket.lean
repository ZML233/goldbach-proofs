import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

namespace Hph18mAliasBracketAux

open Finset

private lemma neg_one_pow_mul_prod (k : ℕ) (f : ℕ → ℤ) (c : ℤ) :
    (-1 : ℤ) ^ k * ∏ j ∈ Finset.range k, (f j - c) =
      ∏ j ∈ Finset.range k, (c - f j) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
      calc ((-1 : ℤ) ^ k * (-1 : ℤ)) *
            ((∏ j ∈ Finset.range k, (f j - c)) * (f k - c))
          = ((-1 : ℤ) ^ k * ∏ j ∈ Finset.range k, (f j - c)) * (c - f k) := by ring
        _ = (∏ j ∈ Finset.range k, (c - f j)) * (c - f k) := by rw [ih]

private lemma term_pos_of_gt {q x : ℤ} {k : ℕ} (hq : 0 < q) (hx : q * (k : ℤ) < |x|) :
    0 < ∏ j ∈ Finset.range k, (x ^ 2 - (q * ((j : ℤ) + 1)) ^ 2) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hk_lt : q * (k : ℤ) < |x| := by
        have hstep : q * (k : ℤ) ≤ q * ((k : ℕ) + 1 : ℤ) := by
          have : q * ((k : ℤ) + 1) = q * (k : ℤ) + q := by ring
          omega
        exact lt_of_le_of_lt hstep hx
      rw [Finset.prod_range_succ]
      refine Int.mul_pos (ih hk_lt) ?_
      have hx' : q * ((k : ℤ) + 1) < |x| := by
        push_cast at hx
        exact hx
      have hx2 : x ^ 2 = |x| ^ 2 := by
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h]; ring
      have hu_pos : 0 < q * ((k : ℤ) + 1) := Int.mul_pos hq (by omega)
      rw [hx2]
      have hdiff : |x| ^ 2 - (q * ((k : ℤ) + 1)) ^ 2 =
          (|x| - q * ((k : ℤ) + 1)) * (|x| + q * ((k : ℤ) + 1)) := by ring
      rw [hdiff]
      exact Int.mul_pos (by omega) (by omega)

private lemma int_mul_le_of_pos_left {q a b : ℤ} (hq : 0 < q) (h : q * a ≤ q * b) : a ≤ b := by
  have h1 : 0 ≤ q * (b - a) := by
    have : q * (b - a) = q * b - q * a := by ring
    omega
  by_contra hlt
  have hneg : b - a < 0 := by omega
  have hmul_neg : q * (b - a) < 0 := by
    have hpos : 0 < q * (a - b) := Int.mul_pos hq (by omega)
    have : q * (b - a) = -(q * (a - b)) := by ring
    omega
  omega

private lemma term_eq_zero_of_le {q x : ℤ} {k : ℕ} (hq : 0 < q) (hdvd : q ∣ x)
    (hne : x ≠ 0) (hle : |x| ≤ q * (k : ℤ)) :
    ∏ j ∈ Finset.range k, (x ^ 2 - (q * ((j : ℤ) + 1)) ^ 2) = 0 := by
  rcases hdvd with ⟨m, rfl⟩
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hne
    simp [hm0]
  have hmul_abs : |q * m| = q * |m| := by
    rcases le_or_gt 0 m with hm | hm
    · rw [abs_of_nonneg hm, abs_of_nonneg (Int.mul_nonneg (le_of_lt hq) hm)]
    · rw [abs_of_neg hm]
      have hqm : q * m < 0 := by
        have : 0 < q * (-m) := Int.mul_pos hq (by omega)
        have heq : q * m = -(q * (-m)) := by ring
        omega
      rw [abs_of_neg hqm]
      ring
  have hm_abs_le : |m| ≤ (k : ℤ) := by
    rw [hmul_abs] at hle
    exact int_mul_le_of_pos_left hq hle
  let t : ℕ := m.natAbs
  have ht_pos : 0 < t := Int.natAbs_pos.mpr hm_ne
  have ht_le : t ≤ k := by
    have : (t : ℤ) ≤ (k : ℤ) := by
      dsimp [t]
      rw [Int.natCast_natAbs]
      exact hm_abs_le
    omega
  let j0 : ℕ := t - 1
  have hj0_mem : j0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  refine Finset.prod_eq_zero hj0_mem ?_
  have hj0_int : (j0 : ℤ) + 1 = (t : ℤ) := by omega
  have hm_sq : m ^ 2 = (t : ℤ) ^ 2 := by
    rcases Int.natAbs_eq m with h | h
    · rw [h]
    · rw [h]; ring
  rw [hj0_int]
  calc (q * m) ^ 2 - (q * (t : ℤ)) ^ 2 = q ^ 2 * (m ^ 2 - (t : ℤ) ^ 2) := by ring
    _ = 0 := by rw [hm_sq]; ring

private lemma int_sum_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      omega

private lemma int_sum_eq_zero_iff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a = 0) ↔ ∀ a ∈ s, f a = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 : ∀ b ∈ t, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
      have hsum2 : 0 ≤ ∑ b ∈ t, f b := int_sum_nonneg t f h2
      constructor
      · intro hsum b hb
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · omega
        · exact (ih h2).mp (by omega) b hbt
      · intro hall
        have ha0 : f a = 0 := hall a (Finset.mem_insert_self a t)
        have ht0 : ∑ b ∈ t, f b = 0 :=
          (ih h2).mpr fun b hb => hall b (Finset.mem_insert_of_mem hb)
        omega

end Hph18mAliasBracketAux

theorem Conjectures.Goldbach.Hph18mAliasBracket : (by
  classical
  exact
    ∀ (A B : Finset ℤ) (n q : ℤ), 0 < q →
    let W := (A ×ˢ B).filter (fun z => q ∣ z.1+z.2-n)
    let D := fun z : ℤ × ℤ => z.1+z.2-n
    let R := (W.filter (fun z => D z = 0)).card

    ∀ k : ℕ,
    let F := fun x : ℤ => ∏ j ∈ Finset.range k, ((q*((j : ℤ)+1))^2-x^2)
    let e := (∑ z ∈ W, F (D z)) - (R : ℤ)*F 0
    0 ≤ (-1 : ℤ)^k * e ∧ (e = 0 ↔ ∀ z ∈ W, |D z| ≤ q*(k : ℤ))) := by
  classical
  intro A B n q hq W D R k F e
  let W0 := W.filter (fun z => D z = 0)
  let Wne := W.filter (fun z => D z ≠ 0)
  have hsum_split : ∑ z ∈ W, F (D z) =
      (∑ z ∈ W0, F (D z)) + ∑ z ∈ Wne, F (D z) := by
    dsimp [W0, Wne]
    exact (Finset.sum_filter_add_sum_filter_not W (fun z => D z = 0) (fun z => F (D z))).symm
  have hsum_W0 : ∑ z ∈ W0, F (D z) = (R : ℤ) * F 0 := by
    have hcongr : ∑ z ∈ W0, F (D z) = ∑ _z ∈ W0, F 0 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have he_eq : e = ∑ z ∈ Wne, F (D z) := by
    dsimp [e]
    rw [hsum_split, hsum_W0]
    ring
  let G : ℤ → ℤ := fun x => ∏ j ∈ Finset.range k, (x ^ 2 - (q * ((j : ℤ) + 1)) ^ 2)
  have hmul_e : (-1 : ℤ) ^ k * e = ∑ z ∈ Wne, G (D z) := by
    rw [he_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp [F, G]
    exact Hph18mAliasBracketAux.neg_one_pow_mul_prod k
      (fun j => (q * ((j : ℤ) + 1)) ^ 2) ((D z) ^ 2)
  have hG_nonneg : ∀ z ∈ Wne, 0 ≤ G (D z) := by
    intro z hz
    have hzW : z ∈ W := (Finset.mem_filter.mp hz).1
    have hzne : D z ≠ 0 := (Finset.mem_filter.mp hz).2
    have hdvd : q ∣ D z := (Finset.mem_filter.mp hzW).2
    by_cases hle : |D z| ≤ q * (k : ℤ)
    · have hz0 : G (D z) = 0 :=
        Hph18mAliasBracketAux.term_eq_zero_of_le hq hdvd hzne hle
      omega
    · have hgt : q * (k : ℤ) < |D z| := lt_of_not_ge hle
      have hpos : 0 < G (D z) := Hph18mAliasBracketAux.term_pos_of_gt hq hgt
      omega
  have hnonneg : 0 ≤ (-1 : ℤ) ^ k * e := by
    rw [hmul_e]
    exact Hph18mAliasBracketAux.int_sum_nonneg Wne (fun z => G (D z)) hG_nonneg
  refine ⟨hnonneg, ?_⟩
  have he_iff_mul : e = 0 ↔ (-1 : ℤ) ^ k * e = 0 := by
    constructor
    · intro h0
      simp [h0]
    · intro hmul0
      have hsq : (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * e) = e := by
        rw [← mul_assoc, ← pow_two, ← pow_mul, mul_comm k 2, pow_mul]
        simp
      rw [hmul0, mul_zero] at hsq
      exact hsq.symm
  rw [he_iff_mul, hmul_e, Hph18mAliasBracketAux.int_sum_eq_zero_iff Wne (fun z => G (D z)) hG_nonneg]
  constructor
  · intro hall z hzW
    by_cases hz0 : D z = 0
    · rw [hz0, abs_zero]
      exact Int.mul_nonneg (le_of_lt hq) (Int.natCast_nonneg k)
    · have hzWne : z ∈ Wne := Finset.mem_filter.mpr ⟨hzW, hz0⟩
      have hGz : G (D z) = 0 := hall z hzWne
      by_contra hnot
      have hgt : q * (k : ℤ) < |D z| := lt_of_not_ge hnot
      have hpos : 0 < G (D z) := Hph18mAliasBracketAux.term_pos_of_gt hq hgt
      omega
  · intro hbound z hzWne
    have hzW : z ∈ W := (Finset.mem_filter.mp hzWne).1
    have hzne : D z ≠ 0 := (Finset.mem_filter.mp hzWne).2
    have hdvd : q ∣ D z := (Finset.mem_filter.mp hzW).2
    exact Hph18mAliasBracketAux.term_eq_zero_of_le hq hdvd hzne (hbound z hzW)
