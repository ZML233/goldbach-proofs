import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPositiveExpansion
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralitySubstitutedCancellation.NegativeBinomial
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralitySeriesCancellation.SeriesCancellation

/-
SPDX-License-Identifier: Apache-2.0
Transfer the coefficientwise cancellation to substituted univariate power series.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#1-the-key-identity
-/

namespace A380681.SubstitutedCancellation

open PowerSeries Finset A380681.SeriesCancellation

variable {R : Type*} [CommRing R]

private theorem select_degree (k e : ℕ) (a : R) (w : ℕ → R) :
    (∑ d ∈ range (k + 1), (if e = d then a else 0) * w d) =
      if e ≤ k then a * w e else 0 := by
  by_cases he : e ≤ k
  · have hmem := mem_range.mpr (Nat.lt_succ_of_le he)
    rw [if_pos he, sum_eq_single e]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg he]
    apply sum_eq_zero
    intro d hd
    have hne : e ≠ d := by
      intro h
      exact he (h.symm ▸ Nat.lt_succ_iff.mp (mem_range.mp hd))
    simp [hne]

private theorem nonnegative_expanded (Y : PowerSeries R) {n k : ℕ} (hn : n ≤ k) :
    coeff k (X ^ n * (Y - X ^ n) ^ n) =
      ∑ j ∈ range (k + 1), ∑ d ∈ range (k + 1),
        (nonnegativeTerm j d n : R) * coeff (k - d) (Y ^ j) := by
  classical
  rw [Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPositiveExpansion]
  calc
    _ = ∑ j ∈ range (n + 1), ∑ d ∈ range (k + 1),
          (nonnegativeTerm j d n : R) * coeff (k - d) (Y ^ j) := by
      apply sum_congr rfl
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simp only [nonnegativeTerm, hjn, true_and, Int.cast_ite, Int.cast_mul,
        Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_zero, select_degree]
      split <;> simp_all
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ hn))
      intro j _ hj
      have hjn : ¬ j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
      simp [nonnegativeTerm, hjn]

private theorem negative_weighted (Y : PowerSeries R) (j k m : ℕ) (hm : 0 < m) :
    (∑ d ∈ range (k + 1), (negativeTerm j d m : R) * coeff (k - d) (Y ^ j)) =
      if m * (m - 1) + m * j ≤ k then
        ((-1 : R) ^ m * ((m - 1 + j).choose (m - 1) : R)) *
          coeff (k - (m * (m - 1) + m * j)) (Y ^ j)
      else 0 := by
  have hdegree : m * (m + j - 1) = m * (m - 1) + m * j := by
    rw [← Nat.mul_add, show m + j - 1 = m - 1 + j by omega]
  have hchoose : (m + j - 1).choose j = (m - 1 + j).choose (m - 1) := by
    rw [show m + j - 1 = m - 1 + j by omega]
    exact Nat.choose_symm_of_eq_add (Nat.add_comm _ _)
  have hm' : 1 ≤ m := hm
  simp only [negativeTerm, hm', true_and, Int.cast_ite, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_zero, hdegree, hchoose, select_degree]

private theorem negative_expanded (Y : PowerSeries R) (k m : ℕ) (hm : 0 < m)
    (u : (PowerSeries R)ˣ) (hu : (u : PowerSeries R) = 1 - X ^ m * Y) :
    (-1 : R) ^ m * coeff k (X ^ (m * (m - 1)) * (↑(u⁻¹ ^ m) : PowerSeries R)) =
      ∑ j ∈ range (k + 1), ∑ d ∈ range (k + 1),
        (negativeTerm j d m : R) * coeff (k - d) (Y ^ j) := by
  rw [coeff_X_pow_mul']
  let lower := m * (m - 1)
  change (-1 : R) ^ m * (if lower ≤ k then
    coeff (k - lower) (↑(u⁻¹ ^ m) : PowerSeries R) else 0) = _
  by_cases hlower : lower ≤ k
  · have hexpansion := A380681.SubstitutedCancellation.NegativeBinomial.coeff_inverse_pow Y m (m - 1) (k - lower) hm u hu
    rw [show m - 1 + 1 = m by omega] at hexpansion
    rw [if_pos hlower, hexpansion, mul_sum]
    let terms := fun j : ℕ => (-1 : R) ^ m * (((m - 1 + j).choose (m - 1) : R) *
      if m * j ≤ k - lower then coeff (k - lower - m * j) (Y ^ j) else 0)
    change (∑ j ∈ range (k - lower + 1), terms j) = _
    have hpad : (∑ j ∈ range (k - lower + 1), terms j) = ∑ j ∈ range (k + 1), terms j := by
      apply sum_subset (range_mono (Nat.succ_le_succ (Nat.sub_le _ _)))
      intro j _ hj
      have hjm := Nat.le_mul_of_pos_left j hm
      have : ¬ m * j ≤ k - lower := by
        simp only [mem_range] at hj
        omega
      simp [terms, this]
    rw [hpad]
    apply sum_congr rfl
    intro j _
    rw [negative_weighted Y j k m hm]
    change terms j = (if lower + m * j ≤ k then _ else 0)
    have hcond : m * j ≤ k - lower ↔ lower + m * j ≤ k := by omega
    simp only [terms, hcond, Nat.sub_sub]
    split <;> simp [mul_assoc, lower]
  · rw [if_neg hlower, mul_zero]
    symm
    apply sum_eq_zero
    intro j _
    rw [negative_weighted Y j k m hm]
    exact if_neg (by omega : ¬ lower + m * j ≤ k)

theorem cancelled : (∀ {R : Type*} [CommRing R] (Y : PowerSeries R) (k : ℕ)
    (u : ℕ → (PowerSeries R)ˣ),
  (∀ m, 0 < m → (u m : PowerSeries R) = 1 - PowerSeries.X ^ m * Y) →
  (Finset.range (k + 1)).sum (fun n =>
    PowerSeries.coeff k (PowerSeries.X ^ n * (Y - PowerSeries.X ^ n) ^ n)) +
  (Finset.Icc 1 (k + 1)).sum (fun m => (-1 : R) ^ m *
    PowerSeries.coeff k (PowerSeries.X ^ (m * (m - 1)) *
      (↑((u m)⁻¹ ^ m) : PowerSeries R))) = 0) := by
  intro R _ Y k u hu
  classical
  have hpos : (∑ n ∈ range (k + 1), coeff k (X ^ n * (Y - X ^ n) ^ n)) =
      ∑ j ∈ range (k + 1), ∑ d ∈ range (k + 1), ∑ n ∈ range (k + 1),
        (nonnegativeTerm j d n : R) * coeff (k - d) (Y ^ j) := by
    calc
      _ = ∑ n ∈ range (k + 1), ∑ j ∈ range (k + 1), ∑ d ∈ range (k + 1),
          (nonnegativeTerm j d n : R) * coeff (k - d) (Y ^ j) :=
        sum_congr rfl (fun n hn => nonnegative_expanded Y (Nat.lt_succ_iff.mp (mem_range.mp hn)))
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
  have hneg : (∑ m ∈ Icc 1 (k + 1), (-1 : R) ^ m *
        coeff k (X ^ (m * (m - 1)) * (↑((u m)⁻¹ ^ m) : PowerSeries R))) =
      ∑ j ∈ range (k + 1), ∑ d ∈ range (k + 1), ∑ m ∈ Icc 1 (k + 1),
        (negativeTerm j d m : R) * coeff (k - d) (Y ^ j) := by
    calc
      _ = ∑ m ∈ Icc 1 (k + 1), ∑ j ∈ range (k + 1), ∑ d ∈ range (k + 1),
          (negativeTerm j d m : R) * coeff (k - d) (Y ^ j) := by
        apply sum_congr rfl
        intro m hm
        exact negative_expanded Y k m (mem_Icc.mp hm).1 (u m) (hu m (mem_Icc.mp hm).1)
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
  rw [hpos, hneg, ← sum_add_distrib]
  apply sum_eq_zero
  intro j _
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro d hd
  rw [← sum_mul, ← sum_mul, ← add_mul]
  have hdk : d ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hd)
  have hpadPos : (∑ n ∈ range (d + 1), (nonnegativeTerm j d n : R)) =
      ∑ n ∈ range (k + 1), (nonnegativeTerm j d n : R) := by
    apply sum_subset (range_mono (Nat.succ_le_succ hdk))
    intro n _ hn
    rw [nonnegativeTerm_eq_zero_of_notMem hn, Int.cast_zero]
  have hpadNeg : (∑ m ∈ Icc 1 (d + 1), (negativeTerm j d m : R)) =
      ∑ m ∈ Icc 1 (k + 1), (negativeTerm j d m : R) := by
    apply sum_subset
    · intro m hm
      exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (Nat.succ_le_succ hdk)⟩
    · intro m _ hm
      rw [negativeTerm_eq_zero_of_notMem hm, Int.cast_zero]
  have hz := congrArg (Int.castRingHom R) (coefficients_add_eq_zero j d)
  simp only [nonnegativeCoeff, negativeCoeff, map_add, map_sum, map_zero, Int.coe_castRingHom] at hz
  rw [← hpadPos, ← hpadNeg, hz, zero_mul]

theorem normalized (F : PowerSeries R) (k A B : ℕ) (hA : k + 1 ≤ A) (hB : k + 1 ≤ B)
    (u : ℕ → (PowerSeries R)ˣ)
    (hu : ∀ m, 0 < m → (u m : PowerSeries R) = 1 + X ^ m * F) :
    (∑ n ∈ range A, (-1 : R) ^ n * coeff k (X ^ n * (F + X ^ n) ^ n)) +
    (∑ m ∈ Icc 1 B, (-1 : R) ^ m *
      coeff k (X ^ (m * (m - 1)) * (↑((u m)⁻¹ ^ m) : PowerSeries R))) = 0 := by
  let positive := fun n : ℕ => (-1 : R) ^ n * coeff k (X ^ n * (F + X ^ n) ^ n)
  let negative := fun m : ℕ => (-1 : R) ^ m *
    coeff k (X ^ (m * (m - 1)) * (↑((u m)⁻¹ ^ m) : PowerSeries R))
  have hpos (n : ℕ) : coeff k (X ^ n * (-F - X ^ n) ^ n) = positive n := by
    have hsign : (-1 : PowerSeries R) ^ n = C ((-1 : R) ^ n) := by simp
    rw [show -F - X ^ n = -(F + X ^ n) by abel, neg_pow, hsign, mul_left_comm, coeff_C_mul]
  have hneg (m : ℕ) (hm : 0 < m) : (u m : PowerSeries R) = 1 - X ^ m * (-F) := by
    simpa only [mul_neg, sub_neg_eq_add] using hu m hm
  have hbase : (∑ n ∈ range (k + 1), positive n) + (∑ m ∈ Icc 1 (k + 1), negative m) = 0 := by
    simpa only [hpos] using cancelled (-F) k u hneg
  have hpadPos : (∑ n ∈ range (k + 1), positive n) = ∑ n ∈ range A, positive n := by
    apply sum_subset (range_mono hA)
    intro n _ hn
    have hnk : ¬ n ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hn
    simp [positive, coeff_X_pow_mul', hnk]
  have hpadNeg : (∑ m ∈ Icc 1 (k + 1), negative m) = ∑ m ∈ Icc 1 B, negative m := by
    apply sum_subset
    · intro m hm
      exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hB⟩
    · intro m hm hb
      have hm' := (mem_Icc.mp hm).1
      have hmBig : k + 1 < m := by
        exact lt_of_not_ge fun h => hb (mem_Icc.mpr ⟨hm', h⟩)
      have hmul := Nat.le_mul_of_pos_left (m - 1) hm'
      have hmk : ¬ m * (m - 1) ≤ k := by omega
      simp [negative, coeff_X_pow_mul', hmk]
  exact (congrArg₂ (· + ·) hpadPos hpadNeg).symm.trans hbase

end A380681.SubstitutedCancellation
