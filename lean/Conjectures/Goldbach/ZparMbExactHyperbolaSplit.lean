import Mathlib

theorem Conjectures.Goldbach.ZparMbExactHyperbolaSplit : (by
  classical
  exact (
(∀ (N b D : ℕ), 2 ≤ N → 1 ≤ b → 1 ≤ D →
    (Finset.sum (Finset.Ico 1 N) (fun n =>
      if b ∣ N - n then
        ArithmeticFunction.vonMangoldt n * (ArithmeticFunction.moebius ((N - n) / b) : ℝ)
      else 0) =
    Finset.sum (Finset.Icc 1 D) (fun d =>
      Real.log (d : ℝ) * Finset.sum (Finset.Icc 1 ((N - 1) / d)) (fun m =>
        if b ∣ N - d * m then
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius ((N - d * m) / b) : ℝ)
        else 0)) +
    Finset.sum (Finset.Icc 1 ((N - 1) / D)) (fun m =>
      (ArithmeticFunction.moebius m : ℝ) * Finset.sum (Finset.Icc (D + 1) ((N - 1) / m)) (fun d =>
        if b ∣ N - d * m then
          Real.log (d : ℝ) * (ArithmeticFunction.moebius ((N - d * m) / b) : ℝ)
        else 0))) ∧
    ((∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p ∣ Nat.gcd b N ∧ q ∣ Nat.gcd b N) →
      Finset.sum (Finset.Ico 1 N) (fun n =>
        if b ∣ N - n then
          ArithmeticFunction.vonMangoldt n * (ArithmeticFunction.moebius ((N - n) / b) : ℝ)
        else 0) = 0))
)) := by
  intro N b D hN hb hD
  refine ⟨?_, ?_⟩
  · let F : ℕ → ℕ → ℝ := fun d m => if b ∣ N - d * m then
      Real.log (d : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
        (ArithmeticFunction.moebius ((N - d * m) / b) : ℝ) else 0
    have hΛ : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n =
        ∑ x ∈ n.divisorsAntidiagonal, Real.log (x.1 : ℝ) * (ArithmeticFunction.moebius x.2 : ℝ) := by
      intro n
      rw [← ArithmeticFunction.log_mul_moebius_eq_vonMangoldt, ArithmeticFunction.mul_apply]
      simp only [ArithmeticFunction.log_apply, ArithmeticFunction.intCoe_apply]
    have hL : Finset.sum (Finset.Ico 1 N) (fun n =>
        if b ∣ N - n then
          ArithmeticFunction.vonMangoldt n * (ArithmeticFunction.moebius ((N - n) / b) : ℝ)
        else 0) =
        ∑ d ∈ Finset.Icc 1 (N - 1), ∑ m ∈ Finset.Icc 1 (N - 1), if d * m ≤ N - 1 then F d m else 0 := by
      have hmaps : ∀ x ∈ (Finset.Icc 1 (N - 1) ×ˢ Finset.Icc 1 (N - 1)).filter
          (fun x : ℕ × ℕ => x.1 * x.2 ≤ N - 1), (fun x : ℕ × ℕ => x.1 * x.2) x ∈ Finset.Ico 1 N := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
        simp only [Finset.mem_Ico]
        have := Nat.mul_pos (show 0 < x.1 by omega) (show 0 < x.2 by omega)
        omega
      rw [← Finset.sum_product' (f := fun d m => if d * m ≤ N - 1 then F d m else 0)]
      conv_rhs => rw [← Finset.sum_filter]
      conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2) (t := Finset.Ico 1 N) hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      have hset : ((Finset.Icc 1 (N - 1) ×ˢ Finset.Icc 1 (N - 1)).filter
          (fun x : ℕ × ℕ => x.1 * x.2 ≤ N - 1)).filter (fun x : ℕ × ℕ => x.1 * x.2 = n) =
          n.divisorsAntidiagonal := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
        constructor
        · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩
          exact ⟨h6, by omega⟩
        · rintro ⟨h6, hn0⟩
          have hx : 0 < x := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h6 ▸ hn0))
          have hy : 0 < y := Nat.pos_of_ne_zero (right_ne_zero_of_mul (h6 ▸ hn0))
          have e1 : x ≤ x * y := Nat.le_mul_of_pos_right x hy
          have e2 : y ≤ x * y := Nat.le_mul_of_pos_left y hx
          refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩, h6⟩
      rw [hset]
      have hF : ∀ x ∈ n.divisorsAntidiagonal, F x.1 x.2 =
          if b ∣ N - n then Real.log (x.1 : ℝ) * (ArithmeticFunction.moebius x.2 : ℝ) *
            (ArithmeticFunction.moebius ((N - n) / b) : ℝ) else 0 := by
        intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        simp only [F]
        rw [hx.1]
      rw [Finset.sum_congr rfl hF]
      by_cases h : b ∣ N - n
      · simp only [h, if_true]
        rw [← Finset.sum_mul, hΛ]
      · simp only [h, if_false, Finset.sum_const_zero]
    have hI : Finset.sum (Finset.Icc 1 D) (fun d =>
        Real.log (d : ℝ) * Finset.sum (Finset.Icc 1 ((N - 1) / d)) (fun m =>
          if b ∣ N - d * m then
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius ((N - d * m) / b) : ℝ)
          else 0)) =
        ∑ d ∈ Finset.Icc 1 (N - 1), ∑ m ∈ Finset.Icc 1 (N - 1),
          if d * m ≤ N - 1 ∧ d ≤ D then F d m else 0 := by
      have h1 : ∀ d ∈ Finset.Icc 1 D, Real.log (d : ℝ) * Finset.sum (Finset.Icc 1 ((N - 1) / d)) (fun m =>
          if b ∣ N - d * m then
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius ((N - d * m) / b) : ℝ)
          else 0) = ∑ m ∈ Finset.Icc 1 (N - 1), if d * m ≤ N - 1 then F d m else 0 := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr
        · ext m
          simp only [Finset.mem_filter, Finset.mem_Icc]
          rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm m d]
          have := Nat.le_mul_of_pos_left m (show 0 < d by omega)
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, by omega⟩, h2⟩
          · rintro ⟨⟨h1, _⟩, h2⟩
            exact ⟨h1, h2⟩
        · intro m _
          simp only [F]
          split_ifs <;> ring
      rw [Finset.sum_congr rfl h1]
      have h2 : ∀ d ∈ Finset.Icc 1 (N - 1), (∑ m ∈ Finset.Icc 1 (N - 1),
          if d * m ≤ N - 1 ∧ d ≤ D then F d m else 0) =
          if d ≤ D then ∑ m ∈ Finset.Icc 1 (N - 1), (if d * m ≤ N - 1 then F d m else 0) else 0 := by
        intro d _
        by_cases h : d ≤ D
        · simp only [h, and_true, if_true]
        · simp only [h, and_false, if_false, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
      symm
      apply Finset.sum_subset
      · intro d
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      · intro d hd hnot
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd hnot
        apply Finset.sum_eq_zero
        intro m hm
        rw [Finset.mem_Icc] at hm
        have := Nat.le_mul_of_pos_right d (show 0 < m by omega)
        rw [if_neg (by omega)]
    have hII : Finset.sum (Finset.Icc 1 ((N - 1) / D)) (fun m =>
        (ArithmeticFunction.moebius m : ℝ) * Finset.sum (Finset.Icc (D + 1) ((N - 1) / m)) (fun d =>
          if b ∣ N - d * m then
            Real.log (d : ℝ) * (ArithmeticFunction.moebius ((N - d * m) / b) : ℝ)
          else 0)) =
        ∑ d ∈ Finset.Icc 1 (N - 1), ∑ m ∈ Finset.Icc 1 (N - 1),
          if d * m ≤ N - 1 ∧ ¬ d ≤ D then F d m else 0 := by
      rw [Finset.sum_comm (s := Finset.Icc 1 (N - 1)) (t := Finset.Icc 1 (N - 1))]
      have h1 : ∀ m ∈ Finset.Icc 1 ((N - 1) / D),
          (ArithmeticFunction.moebius m : ℝ) * Finset.sum (Finset.Icc (D + 1) ((N - 1) / m)) (fun d =>
            if b ∣ N - d * m then
              Real.log (d : ℝ) * (ArithmeticFunction.moebius ((N - d * m) / b) : ℝ)
            else 0) =
          ∑ d ∈ Finset.Icc 1 (N - 1), if d * m ≤ N - 1 ∧ ¬ d ≤ D then F d m else 0 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr
        · ext d
          simp only [Finset.mem_filter, Finset.mem_Icc]
          rw [Nat.le_div_iff_mul_le (by omega)]
          have := Nat.le_mul_of_pos_right d (show 0 < m by omega)
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨by omega, by omega⟩, h2, by omega⟩
          · rintro ⟨⟨_, _⟩, h2, h3⟩
            exact ⟨by omega, h2⟩
        · intro d _
          simp only [F]
          split_ifs <;> ring
      rw [Finset.sum_congr rfl h1]
      apply Finset.sum_subset
      · intro m
        simp only [Finset.mem_Icc]
        have := Nat.div_le_self (N - 1) D
        omega
      · intro m hm hnot
        simp only [Finset.mem_Icc, not_and, not_le] at hm hnot
        have hlt : N - 1 < m * D := (Nat.div_lt_iff_lt_mul (by omega)).mp (hnot hm.1)
        apply Finset.sum_eq_zero
        intro d _
        by_cases hdD : d ≤ D
        · rw [if_neg (by omega)]
        · have := Nat.mul_le_mul_right m (show D ≤ d by omega)
          rw [if_neg (by rw [Nat.mul_comm m D] at hlt; omega)]
    rw [hL, hI, hII, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : d * m ≤ N - 1 <;> by_cases h2 : d ≤ D <;> simp [h1, h2]
  · rintro ⟨p, q, hp, hq, hpq, hpd, hqd⟩
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_Ico] at hn
    split_ifs with h
    · have hpb := (Nat.dvd_gcd_iff.mp hpd)
      have hqb := (Nat.dvd_gcd_iff.mp hqd)
      have hnn : N - (N - n) = n := by omega
      have hpn : p ∣ n := hnn ▸ Nat.dvd_sub hpb.2 (hpb.1.trans h)
      have hqn : q ∣ n := hnn ▸ Nat.dvd_sub hqb.2 (hqb.1.trans h)
      have hnot : ¬ IsPrimePow n := by
        rw [isPrimePow_nat_iff]
        rintro ⟨r, k, hr, hk, rfl⟩
        have e1 := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
        have e2 := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqn)
        exact hpq (e1.trans e2.symm)
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot, zero_mul]
    · rfl
