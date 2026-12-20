import Mathlib

theorem Conjectures.Goldbach.ZparMbF2ShiftAndRegion1Cs : (by
  classical
  exact (
(∀ (N b D0 D1 M : ℕ), 2 ≤ N → 1 ≤ b →
    (Finset.sum (Finset.Ico 1 N) (fun n =>
      if b ∣ N - n then
        (1 + ((-1 : ℝ) ^ (N - n).primeFactorsList.length)) *
          ArithmeticFunction.vonMangoldt n * (ArithmeticFunction.moebius ((N - n) / b) : ℝ)
      else 0) =
    Finset.sum (Finset.Ico 1 N) (fun n =>
      if b ∣ N - n then
        ArithmeticFunction.vonMangoldt n * (ArithmeticFunction.moebius ((N - n) / b) : ℝ)
      else 0) +
    ((-1 : ℝ) ^ b.primeFactorsList.length) * Finset.sum (Finset.Ico 1 N) (fun n =>
      if b ∣ N - n then
        ArithmeticFunction.vonMangoldt n * ((ArithmeticFunction.moebius ((N - n) / b) : ℝ) ^ 2)
      else 0)) ∧
    ((Finset.sum (Finset.Icc 1 M) (fun m =>
      (ArithmeticFunction.moebius m : ℝ) * Finset.sum (Finset.Ico D0 D1) (fun d =>
        if d * m < N then
          Real.log (d : ℝ) * (ArithmeticFunction.moebius (N - d * m) : ℝ)
        else 0))) ^ 2 ≤
    Finset.sum (Finset.Icc 1 M) (fun m => (ArithmeticFunction.moebius m : ℝ) ^ 2) *
      (Finset.sum (Finset.Ico D0 D1) (fun d =>
        (Real.log (d : ℝ) ^ 2) * Finset.sum (Finset.Icc 1 M) (fun m =>
          if d * m < N then (ArithmeticFunction.moebius (N - d * m) : ℝ) ^ 2 else 0)) +
      Finset.sum (Finset.Ico D0 D1) (fun d1 =>
        Finset.sum (Finset.Ico D0 D1) (fun d2 =>
          if d1 ≠ d2 then
            Real.log (d1 : ℝ) * Real.log (d2 : ℝ) *
              Finset.sum (Finset.Icc 1 M) (fun m =>
                if d1 * m < N ∧ d2 * m < N then
                  (ArithmeticFunction.moebius (N - d1 * m) : ℝ) *
                  (ArithmeticFunction.moebius (N - d2 * m) : ℝ)
                else 0)
          else 0)))))
)) := by
  intro N b D0 D1 M hN hb
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Ico.mp hn
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      have hb0 : b ≠ 0 := by omega
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [mul_zero] at ha
        omega
      rw [ha, Nat.mul_div_cancel_left a (by omega)]
      have hΩ : (b * a).primeFactorsList.length =
          b.primeFactorsList.length + a.primeFactorsList.length := by
        rw [← ArithmeticFunction.cardFactors_apply, ← ArithmeticFunction.cardFactors_apply,
          ← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_mul hb0 ha0]
      have hμ : (ArithmeticFunction.moebius a : ℝ) * (-1 : ℝ) ^ a.primeFactorsList.length =
          (ArithmeticFunction.moebius a : ℝ) ^ 2 := by
        by_cases hsq : Squarefree a
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ArithmeticFunction.cardFactors_apply]
          push_cast
          ring
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          simp
      rw [hΩ, pow_add]
      linear_combination (ArithmeticFunction.vonMangoldt n * (-1 : ℝ) ^ b.primeFactorsList.length) * hμ
    · simp
  · refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (le_of_eq ?_)
    congr 1
    calc _ = ∑ m ∈ Finset.Icc 1 M, ∑ d1 ∈ Finset.Ico D0 D1, ∑ d2 ∈ Finset.Ico D0 D1,
          (if d1 * m < N ∧ d2 * m < N then
            Real.log (d1 : ℝ) * Real.log (d2 : ℝ) *
              ((ArithmeticFunction.moebius (N - d1 * m) : ℝ) *
                (ArithmeticFunction.moebius (N - d2 * m) : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
          by_cases h1 : d1 * m < N <;> by_cases h2 : d2 * m < N <;> simp [h1, h2] <;> ring
      _ = ∑ d1 ∈ Finset.Ico D0 D1, ∑ d2 ∈ Finset.Ico D0 D1, ∑ m ∈ Finset.Icc 1 M,
          (if d1 * m < N ∧ d2 * m < N then
            Real.log (d1 : ℝ) * Real.log (d2 : ℝ) *
              ((ArithmeticFunction.moebius (N - d1 * m) : ℝ) *
                (ArithmeticFunction.moebius (N - d2 * m) : ℝ)) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ d1 ∈ Finset.Ico D0 D1, ∑ d2 ∈ Finset.Ico D0 D1, ((if d1 = d2 then
            ∑ m ∈ Finset.Icc 1 M, (if d1 * m < N ∧ d2 * m < N then
              Real.log (d1 : ℝ) * Real.log (d2 : ℝ) *
                ((ArithmeticFunction.moebius (N - d1 * m) : ℝ) *
                  (ArithmeticFunction.moebius (N - d2 * m) : ℝ)) else 0) else 0) +
          (if d1 ≠ d2 then
            Real.log (d1 : ℝ) * Real.log (d2 : ℝ) *
              ∑ m ∈ Finset.Icc 1 M, (if d1 * m < N ∧ d2 * m < N then
                (ArithmeticFunction.moebius (N - d1 * m) : ℝ) *
                (ArithmeticFunction.moebius (N - d2 * m) : ℝ) else 0) else 0)) := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
          by_cases hd : d1 = d2
          · simp [hd]
          · simp only [hd, if_false, if_true, ne_eq, not_false_eq_true, zero_add]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs <;> ring
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.sum_ite_eq, if_pos hd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h1 : d * m < N <;> simp [h1] <;> ring
