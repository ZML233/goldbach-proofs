import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace DswStepSharedPrimeFourierMarkerAux

private lemma geom_sum_mul_sub_one (w : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, w ^ j) * (w - 1) = w ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private lemma fin4_pair_count (P : Fin 4 → Prop) [DecidablePred P] :
    (∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
      if P i ∧ P l then 1 else 0) =
    Nat.choose (Finset.univ.filter P).card 2 := by
  have hcard : (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
  rw [hcard]
  simp_rw [Finset.sum_filter, Fin.sum_univ_four]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp only [h0, h1, h2, h3, and_self, and_false, false_and, ↓reduceIte] <;>
    decide

private lemma fin4_choose_le_six (P : Fin 4 → Prop) [DecidablePred P] :
    Nat.choose (Finset.univ.filter P).card 2 ≤ 6 := by
  have hcard : (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
  rw [hcard]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp only [h0, h1, h2, h3, ↓reduceIte] <;>
    decide

end DswStepSharedPrimeFourierMarkerAux

theorem Conjectures.Goldbach.DswStepSharedPrimeFourierMarker : (by
  classical
  exact ∀ (ι : Type) [Fintype ι] (S : Fin 4 → Finset ι) (N : ℕ) (ζ : ℂ),
    6 * Fintype.card ι < N → IsPrimitiveRoot ζ N →
    let k := fun p : ι => (Finset.univ.filter (fun i : Fin 4 => p ∈ S i)).card
    let m := ∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l), (S i ∩ S l).card
    (∑ j ∈ Finset.range N, (∑ r ∈ Finset.Ico 1 N, (ζ^(j*r))⁻¹ / (r : ℂ)) *
      (∏ p : ι, ζ^(j*Nat.choose (k p) 2))) / (N : ℂ) =
      if m = 0 then 0 else (m : ℂ)⁻¹) := by
  classical
  intro ι _ S N ζ hN hζ
  dsimp only
  set k : ι → ℕ := fun p => (Finset.univ.filter (fun i : Fin 4 => p ∈ S i)).card
  set m : ℕ := ∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l), (S i ∩ S l).card
  have hm_eq : m = ∑ p : ι, Nat.choose (k p) 2 := by
    have hcard_inter : ∀ i l : Fin 4,
        (S i ∩ S l).card = ∑ p : ι, if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
      intro i l
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp [Finset.mem_inter]
    calc
      m = ∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            ∑ p : ι, if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro l _
          exact hcard_inter i l
      _ = ∑ i : Fin 4, ∑ p : ι, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
          apply Finset.sum_congr rfl; intro i _
          exact Finset.sum_comm
      _ = ∑ p : ι, ∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            if p ∈ S i ∧ p ∈ S l then 1 else 0 := Finset.sum_comm
      _ = ∑ p : ι, Nat.choose (k p) 2 := by
          apply Finset.sum_congr rfl; intro p _
          exact DswStepSharedPrimeFourierMarkerAux.fin4_pair_count (fun i => p ∈ S i)
  have hm_lt : m < N := by
    have hle : m ≤ 6 * Fintype.card ι := by
      rw [hm_eq]
      calc
        ∑ p : ι, Nat.choose (k p) 2 ≤ ∑ _p : ι, 6 := by
          apply Finset.sum_le_sum; intro p _
          exact DswStepSharedPrimeFourierMarkerAux.fin4_choose_le_six (fun i => p ∈ S i)
        _ = 6 * Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    omega
  have hN_pos : 0 < N := by omega
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (Nat.ne_of_gt hN_pos)
  have hprod : ∀ j : ℕ, (∏ p : ι, ζ ^ (j * Nat.choose (k p) 2)) = ζ ^ (j * m) := by
    intro j
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hm_eq]
  have hsum_swap :
      (∑ j ∈ Finset.range N, (∑ r ∈ Finset.Ico 1 N, (ζ ^ (j * r))⁻¹ / (r : ℂ)) *
        (∏ p : ι, ζ ^ (j * Nat.choose (k p) 2))) =
      ∑ r ∈ Finset.Ico 1 N, ((r : ℂ)⁻¹ *
        ∑ j ∈ Finset.range N, (ζ ^ m * (ζ ^ r)⁻¹) ^ j) := by
    calc
      (∑ j ∈ Finset.range N, (∑ r ∈ Finset.Ico 1 N, (ζ ^ (j * r))⁻¹ / (r : ℂ)) *
          (∏ p : ι, ζ ^ (j * Nat.choose (k p) 2)))
          = ∑ j ∈ Finset.range N, ∑ r ∈ Finset.Ico 1 N,
              (r : ℂ)⁻¹ * (ζ ^ m * (ζ ^ r)⁻¹) ^ j := by
            apply Finset.sum_congr rfl; intro j _
            rw [hprod j, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r _
            rw [mul_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm m j, mul_comm r j, div_eq_mul_inv]
            ring
      _ = ∑ r ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
            (r : ℂ)⁻¹ * (ζ ^ m * (ζ ^ r)⁻¹) ^ j := Finset.sum_comm
      _ = ∑ r ∈ Finset.Ico 1 N, ((r : ℂ)⁻¹ *
            ∑ j ∈ Finset.range N, (ζ ^ m * (ζ ^ r)⁻¹) ^ j) := by
            apply Finset.sum_congr rfl; intro r _
            rw [← Finset.mul_sum]
  have hinner : ∀ r ∈ Finset.Ico 1 N,
      (∑ j ∈ Finset.range N, (ζ ^ m * (ζ ^ r)⁻¹) ^ j) =
      if r = m then (N : ℂ) else 0 := by
    intro r hr
    have hr_lt : r < N := (Finset.mem_Ico.mp hr).2
    by_cases hrm : r = m
    · subst hrm
      have h1 : ζ ^ m * (ζ ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m hζ_ne)
      simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ↓reduceIte]
    · set w : ℂ := ζ ^ m * (ζ ^ r)⁻¹
      have hw_pow : w ^ N = 1 := by
        dsimp only [w]
        rw [mul_pow, ← pow_mul, mul_comm m N, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
          inv_pow, ← pow_mul, mul_comm r N, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
      have hw_ne : w ≠ 1 := by
        intro hw1
        have hpow_eq : ζ ^ m = ζ ^ r := by
          have hzr : ζ ^ r ≠ 0 := pow_ne_zero r hζ_ne
          calc
            ζ ^ m = w * ζ ^ r := by
              dsimp only [w]
              rw [mul_assoc, inv_mul_cancel₀ hzr, mul_one]
            _ = ζ ^ r := by rw [hw1, one_mul]
        exact hrm (hζ.pow_inj hm_lt hr_lt hpow_eq).symm
      have hmul : (∑ j ∈ Finset.range N, w ^ j) * (w - 1) = 0 := by
        rw [DswStepSharedPrimeFourierMarkerAux.geom_sum_mul_sub_one, hw_pow, sub_self]
      have hsum0 : (∑ j ∈ Finset.range N, w ^ j) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw_ne)
      simp only [hrm, ↓reduceIte]
      exact hsum0
  rw [hsum_swap]
  have hsum_eval :
      (∑ r ∈ Finset.Ico 1 N, (r : ℂ)⁻¹ * ∑ j ∈ Finset.range N, (ζ ^ m * (ζ ^ r)⁻¹) ^ j) =
      ∑ r ∈ Finset.Ico 1 N, if r = m then (r : ℂ)⁻¹ * (N : ℂ) else 0 := by
    apply Finset.sum_congr rfl; intro r hr
    rw [hinner r hr]
    by_cases hrm : r = m
    · simp only [hrm, ↓reduceIte]
    · simp only [hrm, ↓reduceIte, mul_zero]
  rw [hsum_eval]
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte]
    have hzero : (∑ r ∈ Finset.Ico 1 N, if r = 0 then (r : ℂ)⁻¹ * (N : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      have hr1 : r ≠ 0 := by
        have := (Finset.mem_Ico.mp hr).1
        omega
      simp only [hr1, ↓reduceIte]
    rw [hzero, zero_div]
  · simp only [hm0, ↓reduceIte]
    have hm_mem : m ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, hm_lt⟩
    rw [Finset.sum_ite_eq' (Finset.Ico 1 N) m (fun r => (r : ℂ)⁻¹ * (N : ℂ))]
    simp only [hm_mem, ↓reduceIte]
    exact mul_div_cancel_right₀ (m : ℂ)⁻¹ hN_ne
