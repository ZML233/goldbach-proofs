import Mathlib

namespace RoughResidualEndpointLossAux

private lemma abs_R_le_half (t : ℝ) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |-2 * t * (1 - t) -
      (-3 * (max (1 - 4 * t) 0) ^ 2 + 8 * (max (1 - 3 * t) 0) ^ 2 -
        5 * (max (1 - 2 * t) 0) ^ 2) / 2| ≤ (1 / 2 : ℝ) := by
  by_cases h1 : t ≤ 1 / 4
  · rw [max_eq_left (by linarith only [h1]),
        max_eq_left (by linarith only [h1]),
        max_eq_left (by linarith only [h1])]
    have hzero : -2 * t * (1 - t) -
        (-3 * (1 - 4 * t) ^ 2 + 8 * (1 - 3 * t) ^ 2 - 5 * (1 - 2 * t) ^ 2) / 2 = 0 := by ring
    rw [hzero, abs_zero]
    norm_num
  · have h1' : 1 / 4 ≤ t := le_of_not_ge h1
    by_cases h2 : t ≤ 1 / 3
    · rw [max_eq_right (by linarith only [h1']),
          max_eq_left (by linarith only [h2]),
          max_eq_left (by linarith only [h2])]
      have hval : -2 * t * (1 - t) -
          (-3 * (0 : ℝ) ^ 2 + 8 * (1 - 3 * t) ^ 2 - 5 * (1 - 2 * t) ^ 2) / 2 =
          -(3 / 2) * (4 * t - 1) ^ 2 := by ring
      rw [hval]
      have hs1 : (0 : ℝ) ≤ (4 * t - 1) ^ 2 := sq_nonneg _
      have hs2 : (4 * t - 1) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith only [h1', h2]
      rw [abs_le]
      constructor <;> linarith only [hs1, hs2]
    · have h2' : 1 / 3 ≤ t := le_of_not_ge h2
      by_cases h3 : t ≤ 1 / 2
      · rw [max_eq_right (by linarith only [h1']),
            max_eq_right (by linarith only [h2']),
            max_eq_left (by linarith only [h3])]
        have hval : -2 * t * (1 - t) -
            (-3 * (0 : ℝ) ^ 2 + 8 * (0 : ℝ) ^ 2 - 5 * (1 - 2 * t) ^ 2) / 2 =
            12 * (t - 1 / 2) ^ 2 - 1 / 2 := by ring
        rw [hval]
        have hs1 : (0 : ℝ) ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
        have hs2 : (t - 1 / 2) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by nlinarith only [h2', h3]
        rw [abs_le]
        constructor <;> linarith only [hs1, hs2]
      · have h3' : 1 / 2 ≤ t := le_of_not_ge h3
        rw [max_eq_right (by linarith only [h1']),
            max_eq_right (by linarith only [h2']),
            max_eq_right (by linarith only [h3'])]
        have hval : -2 * t * (1 - t) -
            (-3 * (0 : ℝ) ^ 2 + 8 * (0 : ℝ) ^ 2 - 5 * (0 : ℝ) ^ 2) / 2 =
            2 * (t - 1 / 2) ^ 2 - 1 / 2 := by ring
        rw [hval]
        have hs1 : (0 : ℝ) ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
        have hs2 : (t - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [h3', ht1]
        rw [abs_le]
        constructor <;> linarith only [hs1, hs2]

private lemma abs_sum_moebius_R_sub_le (N n : ℕ) (hN : 4 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (a : ℝ) (ha : |a| ≤ 1 / 2) :
    |(∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) *
          (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
        (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
          8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
          5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2)) - a| ≤
      (n.divisors.card : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsum :
      |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) *
            (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
          (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
            8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
            5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2)| ≤
        (n.divisors.card : ℝ) * (1 / 2) := by
    calc |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
            (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) *
              (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
            (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
              8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
              5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2)|
        ≤ ∑ d ∈ n.divisors, |(ArithmeticFunction.moebius d : ℝ) *
            (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) *
              (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
            (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
              8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
              5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ n.divisors, (1 / 2 : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
          have hdn : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
          have ht0 : 0 ≤ Real.log (d : ℝ) / Real.log (N : ℝ) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hlogN.le
          have ht1 : Real.log (d : ℝ) / Real.log (N : ℝ) ≤ 1 :=
            (div_le_one hlogN).mpr
              (Real.log_le_log (by exact_mod_cast (show 0 < d by omega))
                (by exact_mod_cast (hdn.trans hnN)))
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hR := abs_R_le_half _ ht0 ht1
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| *
                |-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) *
                  (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
                (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
                  8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
                  5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2|
              ≤ 1 * (1 / 2) := mul_le_mul hmu hR (abs_nonneg _) zero_le_one
            _ = 1 / 2 := one_mul _
      _ = (n.divisors.card : ℝ) * (1 / 2) := by simp
  have hcard : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    have h1mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1, h1mem⟩)
  have htri := abs_sub
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) *
        (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
      (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
        8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
        5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2)) a
  linarith only [htri, hsum, ha, hcard]

private lemma divisors_card_le_two_mul_short (N n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.divisors.card ≤ 2 * ((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card := by
  let S := (Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)
  let L := n.divisors.filter (fun d => d ≤ N.sqrt)
  let H := n.divisors.filter (fun d => N.sqrt < d)
  have hsplit : L.card + H.card = n.divisors.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := n.divisors) (p := fun d => d ≤ N.sqrt)
    simpa only [L, H, not_le] using h
  have hL : L.card ≤ S.card := by
    apply Finset.card_le_card
    intro d hd
    have hmem := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hmem.1, hmem.2⟩,
       Nat.dvd_of_mem_divisors hmem.1⟩
  have hH : H.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun d => n / d)
    · intro d hd
      have hmem := Finset.mem_filter.mp hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hmem.1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hqpos : 1 ≤ n / d :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hqle : n / d ≤ N.sqrt := by
        by_contra hgt
        have hgt' : N.sqrt < n / d := Nat.lt_of_not_ge hgt
        have hmul_le : (N.sqrt + 1) * (N.sqrt + 1) ≤ d * (n / d) :=
          Nat.mul_le_mul (Nat.succ_le_of_lt hmem.2) (Nat.succ_le_of_lt hgt')
        rw [hmul] at hmul_le
        have hlt : N < (N.sqrt + 1) * (N.sqrt + 1) := Nat.lt_succ_sqrt N
        omega
      have hqdvd : n / d ∣ n := ⟨d, by rw [mul_comm, hmul]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hqle⟩, hqdvd⟩
    · intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      have h1 := Finset.mem_filter.mp hd1
      have h2 := Finset.mem_filter.mp hd2
      have hm1 : d1 * (n / d1) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h1.1)
      have hm2 : d2 * (n / d2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h2.1)
      have hqpos : 0 < n / d1 :=
        Nat.pos_of_ne_zero fun hq0 => by rw [hq0, mul_zero] at hm1; omega
      have hmul : d1 * (n / d1) = d2 * (n / d1) := by rw [hm1, heq, hm2]
      exact Nat.eq_of_mul_eq_mul_right hqpos hmul
  calc n.divisors.card = L.card + H.card := hsplit.symm
    _ ≤ S.card + S.card := Nat.add_le_add hL hH
    _ = 2 * S.card := (Nat.two_mul S.card).symm

private lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [Real.log_one]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
    have hexp : -1 / ((k + 1 : ℕ) : ℝ) + 1 ≤ Real.exp (-1 / ((k + 1 : ℕ) : ℝ)) :=
      Real.add_one_le_exp _
    have hfrac : -1 / ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [neg_div, Nat.cast_add, Nat.cast_one]
      have hne : (k : ℝ) + 1 ≠ 0 := by linarith only [hk_pos]
      calc -((1 : ℝ) / ((k : ℝ) + 1)) + 1
          = ((k : ℝ) + 1 - 1) / ((k : ℝ) + 1) := by rw [sub_div, div_self hne]; ring
        _ = (k : ℝ) / ((k : ℝ) + 1) := by ring
    rw [hfrac] at hexp
    have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
    rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp, neg_div] at hlog
    linarith only [ih, hlog]

private lemma card_filter_dvd_Icc_le (K d : ℕ) (_hd : 1 ≤ d) :
    ((Finset.Icc 1 K).filter (fun n => d ∣ n)).card ≤ K / d := by
  have hle : ((Finset.Icc 1 K).filter (fun n => d ∣ n)).card ≤ (Finset.Icc 1 (K / d)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      have hmem := Finset.mem_filter.mp hn
      have hIcc := Finset.mem_Icc.mp hmem.1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hmem.2
      have hqpos : 1 ≤ n / d :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      exact Finset.mem_Icc.mpr ⟨hqpos, Nat.div_le_div_right hIcc.2⟩
    · intro n1 hn1 n2 hn2 heq
      dsimp only at heq
      have h1 := Finset.mem_filter.mp hn1
      have h2 := Finset.mem_filter.mp hn2
      have hm1 : d * (n1 / d) = n1 := Nat.mul_div_cancel' h1.2
      have hm2 : d * (n2 / d) = n2 := Nat.mul_div_cancel' h2.2
      rw [← hm1, heq, hm2]
  have hcard : (Finset.Icc 1 (K / d)).card = K / d := by simp [Nat.card_Icc]
  exact hle.trans_eq hcard

private lemma card_filter_dvd_Ico_le (a b d : ℕ) (hab : a ≤ b) (hd : 1 ≤ d) :
    ((Finset.Ico a b).filter (fun n => d ∣ n)).card ≤ (b - a) / d + 1 := by
  let S := (Finset.Ico a b).filter (fun n => d ∣ n)
  change S.card ≤ (b - a) / d + 1
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    have hm_f := Finset.mem_filter.mp hm_mem
    have hm_ico := Finset.mem_Ico.mp hm_f.1
    have hle : S.card ≤ (Finset.range ((b - a) / d + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun n => (n - m) / d)
      · intro n hn
        have hmn : m ≤ n := Finset.min'_le S n hn
        have hnb := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
        have hsub_le : n - m ≤ b - a := by have := hm_ico.1; omega
        have hqle : (n - m) / d ≤ (b - a) / d := Nat.div_le_div_right hsub_le
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hqle)
      · intro n1 hn1 n2 hn2 heq
        dsimp only at heq
        have h1f := Finset.mem_filter.mp hn1
        have h2f := Finset.mem_filter.mp hn2
        have hm1 : m ≤ n1 := Finset.min'_le S n1 hn1
        have hm2 : m ≤ n2 := Finset.min'_le S n2 hn2
        have e1 : d * ((n1 - m) / d) = n1 - m := Nat.mul_div_cancel' (Nat.dvd_sub h1f.2 hm_f.2)
        have e2 : d * ((n2 - m) / d) = n2 - m := Nat.mul_div_cancel' (Nat.dvd_sub h2f.2 hm_f.2)
        have hsub_eq : n1 - m = n2 - m := by rw [← e1, heq, e2]
        omega
    rwa [Finset.card_range] at hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma sum_short_divisors_swap (S : Finset ℕ) (M : ℕ) :
    ∑ n ∈ S, (((Finset.Icc 1 M).filter (fun d => d ∣ n)).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, ((S.filter (fun n => d ∣ n)).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

private lemma nat_div_cast_le (K d : ℕ) (hd : 1 ≤ d) :
    ((K / d : ℕ) : ℝ) ≤ (K : ℝ) / (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [le_div_iff₀ hdpos]
  exact_mod_cast Nat.div_mul_le_self K d

private lemma nat_sqrt_cast_le_real_sqrt (N : ℕ) :
    (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  have h : N.sqrt * N.sqrt ≤ N := Nat.sqrt_le N
  have h' : N.sqrt ^ 2 ≤ N := by rw [sq]; exact h
  exact_mod_cast h'

private lemma two_pow_card_le_prod (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    2 ^ s.card ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    exact Nat.mul_le_mul (hs a (Finset.mem_insert_self a s))
      (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))

private lemma card_noncoprime_le_log (N : ℕ) (hN : 4 ≤ N) (T3 : Finset ℕ)
    (hsub : ∀ n ∈ T3, 2 ≤ n ∧ n < N ∧ (N - n).Prime ∧ ¬ n.Coprime N) :
    (T3.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hcard : T3.card ≤ N.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun n => N - n)
    · intro n hn
      rcases hsub n hn with ⟨hn2, hnN, hp, hnc⟩
      have hg_ne : n.gcd N ≠ 1 := hnc
      have hg_dvd_p : n.gcd N ∣ N - n :=
        Nat.dvd_sub (Nat.gcd_dvd_right n N) (Nat.gcd_dvd_left n N)
      have hg_eq : n.gcd N = N - n :=
        (hp.eq_one_or_self_of_dvd _ hg_dvd_p).resolve_left hg_ne
      have hpdvd : N - n ∣ N := by
        rw [← hg_eq]
        exact Nat.gcd_dvd_right n N
      exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
    · intro n1 hn1 n2 hn2 heq
      dsimp only at heq
      have h1 := hsub n1 hn1
      have h2 := hsub n2 hn2
      omega
  have hpow_pf : 2 ^ N.primeFactors.card ≤ N :=
    (two_pow_card_le_prod N.primeFactors fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N))
  have hpow_nat : 2 ^ T3.card ≤ N :=
    (Nat.pow_le_pow_right (by omega : 0 < 2) hcard).trans hpow_pf
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ T3.card := pow_pos (by norm_num) _
  have h2pow_le : (2 : ℝ) ^ T3.card ≤ (N : ℝ) := by exact_mod_cast hpow_nat
  have hlog := Real.log_le_log h2pow_pos h2pow_le
  rw [Real.log_pow] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ hlog2_pos).mpr hlog

private lemma sum_union_le_nonneg (s t : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ s ∪ t, f n ≤ ∑ n ∈ s, f n + ∑ n ∈ t, f n := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ n ∈ s ∩ t, f n := Finset.sum_nonneg fun n _ => hf n
  linarith only [h, hi]

end RoughResidualEndpointLossAux

theorem Conjectures.Goldbach.RoughResidualEndpointLoss : (by
  classical
  exact
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let R := fun t : ℝ => -2*t*(1-t) -
      (-3*(max (1-4*t) 0)^2 + 8*(max (1-3*t) 0)^2 - 5*(max (1-2*t) 0)^2)/2
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let F := fun N n : ℕ => ∑ d ∈ n.divisors, μ d * R (u N d)
    let A := fun N n : ℕ => if n.primeFactorsList.length = 2 ∧
      n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    ∀ N K : ℕ, 4 ≤ N → 1 ≤ K → K ≤ N →
      ∀ T : Finset ℕ, T ⊆ I N →
       (∀ n ∈ T, n ≤ K ∨ N-n ≤ K ∨ ¬ n.Coprime N) →
       (∑ n ∈ T, |F N n - A N n|) ≤
         4*(K:ℝ)*(1 + Real.log (Real.sqrt (N:ℝ))) +
         4*Real.sqrt (N:ℝ) + 2*Real.sqrt (N:ℝ)*Real.log (N:ℝ)/Real.log 2) := by
  intro I R u μ F A N K hN hK1 hKN T hTsub hTcov
  let T1 := T.filter (fun n => n ≤ K)
  let T2 := T.filter (fun n => N - n ≤ K)
  let T3 := T.filter (fun n => ¬ n.Coprime N)
  have hmemI : ∀ n ∈ T, 2 ≤ n ∧ n < N ∧ (N - n).Prime := by
    intro n hn
    have hI := Finset.mem_filter.mp (hTsub hn)
    have hIco := Finset.mem_Ico.mp hI.1
    exact ⟨hIco.1, hIco.2, hI.2⟩
  have hpw : ∀ n ∈ T, |F N n - A N n| ≤ (n.divisors.card : ℝ) := by
    intro n hn
    have ⟨hn2, hnN, _⟩ := hmemI n hn
    have ha : |A N n| ≤ 1 / 2 := by
      dsimp only [A]
      split_ifs <;> norm_num
    exact RoughResidualEndpointLossAux.abs_sum_moebius_R_sub_le
      N n hN (by omega) (by omega) (A N n) ha
  have hsub_cov : T ⊆ T1 ∪ (T2 ∪ T3) := by
    intro n hn
    simp only [Finset.mem_union]
    rcases hTcov n hn with h1 | h2 | h3
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn, h1⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hn, h2⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hn, h3⟩))
  have hcov_sum :
      ∑ n ∈ T, |F N n - A N n| ≤
        ∑ n ∈ T1, (n.divisors.card : ℝ) +
        ∑ n ∈ T2, (n.divisors.card : ℝ) +
        ∑ n ∈ T3, (n.divisors.card : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_cov (fun n _ _ => abs_nonneg (F N n - A N n))
    have h2 := RoughResidualEndpointLossAux.sum_union_le_nonneg T1 (T2 ∪ T3)
      (fun n => |F N n - A N n|) (fun n => abs_nonneg _)
    have h3 := RoughResidualEndpointLossAux.sum_union_le_nonneg T2 T3
      (fun n => |F N n - A N n|) (fun n => abs_nonneg _)
    have hb1 : ∑ n ∈ T1, |F N n - A N n| ≤ ∑ n ∈ T1, (n.divisors.card : ℝ) :=
      Finset.sum_le_sum fun n hn => hpw n (Finset.mem_filter.mp hn).1
    have hb2 : ∑ n ∈ T2, |F N n - A N n| ≤ ∑ n ∈ T2, (n.divisors.card : ℝ) :=
      Finset.sum_le_sum fun n hn => hpw n (Finset.mem_filter.mp hn).1
    have hb3 : ∑ n ∈ T3, |F N n - A N n| ≤ ∑ n ∈ T3, (n.divisors.card : ℝ) :=
      Finset.sum_le_sum fun n hn => hpw n (Finset.mem_filter.mp hn).1
    linarith only [h1, h2, h3, hb1, hb2, hb3]
  have hNsqrt_pos : 1 ≤ N.sqrt := by
    have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  have hNsqrt_rpos : (0 : ℝ) < (N.sqrt : ℝ) := by exact_mod_cast (show 0 < N.sqrt by omega)
  have hlog_sqrt_le : Real.log (N.sqrt : ℝ) ≤ Real.log (Real.sqrt (N : ℝ)) :=
    Real.log_le_log hNsqrt_rpos (RoughResidualEndpointLossAux.nat_sqrt_cast_le_real_sqrt N)
  have hharm : ∑ d ∈ Finset.Icc 1 N.sqrt, (1 : ℝ) / (d : ℝ) ≤
      1 + Real.log (Real.sqrt (N : ℝ)) :=
    (RoughResidualEndpointLossAux.harmonic_le_one_add_log N.sqrt hNsqrt_pos).trans
      (by linarith only [hlog_sqrt_le])
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hT1_sub : T1 ⊆ Finset.Icc 1 K := by
    intro n hn
    have hf := Finset.mem_filter.mp hn
    have ⟨hn2, _, _⟩ := hmemI n hf.1
    exact Finset.mem_Icc.mpr ⟨by omega, hf.2⟩
  have hS1 : ∑ n ∈ T1, (n.divisors.card : ℝ) ≤
      2 * (K : ℝ) * (1 + Real.log (Real.sqrt (N : ℝ))) := by
    calc ∑ n ∈ T1, (n.divisors.card : ℝ)
        ≤ ∑ n ∈ T1, (2 : ℝ) * (((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have ⟨hn2, hnN, _⟩ := hmemI n (Finset.mem_filter.mp hn).1
          exact_mod_cast RoughResidualEndpointLossAux.divisors_card_le_two_mul_short N n
            (by omega) (by omega)
      _ = 2 * ∑ n ∈ T1, (((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ n ∈ Finset.Icc 1 K, (((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hT1_sub (fun _ _ _ => Nat.cast_nonneg _)
      _ = 2 * ∑ d ∈ Finset.Icc 1 N.sqrt, (((Finset.Icc 1 K).filter (fun n => d ∣ n)).card : ℝ) := by
          rw [RoughResidualEndpointLossAux.sum_short_divisors_swap]
      _ ≤ 2 * ∑ d ∈ Finset.Icc 1 N.sqrt, (K : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hc1 : (((Finset.Icc 1 K).filter (fun n => d ∣ n)).card : ℝ) ≤ ((K / d : ℕ) : ℝ) := by
            exact_mod_cast RoughResidualEndpointLossAux.card_filter_dvd_Icc_le K d hd1
          have hc2 := RoughResidualEndpointLossAux.nat_div_cast_le K d hd1
          rw [mul_one_div]
          linarith only [hc1, hc2]
      _ = 2 * (K : ℝ) * ∑ d ∈ Finset.Icc 1 N.sqrt, (1 : ℝ) / (d : ℝ) := by
          rw [← Finset.mul_sum, ← mul_assoc]
      _ ≤ 2 * (K : ℝ) * (1 + Real.log (Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hharm (by linarith only [hK_nonneg])
  have hT2_sub : T2 ⊆ Finset.Ico (N - K) N := by
    intro n hn
    have hf := Finset.mem_filter.mp hn
    have ⟨_, hnN, _⟩ := hmemI n hf.1
    exact Finset.mem_Ico.mpr ⟨by omega, hnN⟩
  have hIcc_card : ((Finset.Icc 1 N.sqrt).card : ℝ) = (N.sqrt : ℝ) := by
    have h : (Finset.Icc 1 N.sqrt).card = N.sqrt := by simp [Nat.card_Icc]
    exact_mod_cast h
  have hsqrt_le : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) :=
    RoughResidualEndpointLossAux.nat_sqrt_cast_le_real_sqrt N
  have hS2 : ∑ n ∈ T2, (n.divisors.card : ℝ) ≤
      2 * (K : ℝ) * (1 + Real.log (Real.sqrt (N : ℝ))) + 2 * Real.sqrt (N : ℝ) := by
    calc ∑ n ∈ T2, (n.divisors.card : ℝ)
        ≤ ∑ n ∈ T2, (2 : ℝ) * (((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have ⟨hn2, hnN, _⟩ := hmemI n (Finset.mem_filter.mp hn).1
          exact_mod_cast RoughResidualEndpointLossAux.divisors_card_le_two_mul_short N n
            (by omega) (by omega)
      _ = 2 * ∑ n ∈ T2, (((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ n ∈ Finset.Ico (N - K) N,
            (((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hT2_sub (fun _ _ _ => Nat.cast_nonneg _)
      _ = 2 * ∑ d ∈ Finset.Icc 1 N.sqrt,
            (((Finset.Ico (N - K) N).filter (fun n => d ∣ n)).card : ℝ) := by
          rw [RoughResidualEndpointLossAux.sum_short_divisors_swap]
      _ ≤ 2 * ∑ d ∈ Finset.Icc 1 N.sqrt, ((K : ℝ) * ((1 : ℝ) / (d : ℝ)) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hc0 := RoughResidualEndpointLossAux.card_filter_dvd_Ico_le
            (N - K) N d (by omega) hd1
          have hsub_K : N - (N - K) = K := by omega
          rw [hsub_K] at hc0
          have hc1 : (((Finset.Ico (N - K) N).filter (fun n => d ∣ n)).card : ℝ) ≤
              ((K / d : ℕ) : ℝ) + 1 := by exact_mod_cast hc0
          have hc2 := RoughResidualEndpointLossAux.nat_div_cast_le K d hd1
          rw [mul_one_div]
          linarith only [hc1, hc2]
      _ = 2 * (K : ℝ) * (∑ d ∈ Finset.Icc 1 N.sqrt, (1 : ℝ) / (d : ℝ)) +
            2 * ((Finset.Icc 1 N.sqrt).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
          ring
      _ = 2 * (K : ℝ) * (∑ d ∈ Finset.Icc 1 N.sqrt, (1 : ℝ) / (d : ℝ)) + 2 * (N.sqrt : ℝ) := by
          rw [hIcc_card]
      _ ≤ 2 * (K : ℝ) * (1 + Real.log (Real.sqrt (N : ℝ))) + 2 * Real.sqrt (N : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hharm (show 0 ≤ 2 * (K : ℝ) by linarith only [hK_nonneg])
          linarith only [hm, hsqrt_le]
  have hT3_card : (T3.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    apply RoughResidualEndpointLossAux.card_noncoprime_le_log N hN T3
    intro n hn
    have hf := Finset.mem_filter.mp hn
    have ⟨hn2, hnN, hp⟩ := hmemI n hf.1
    exact ⟨hn2, hnN, hp, hf.2⟩
  have hsqrt_nonneg : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hS3 : ∑ n ∈ T3, (n.divisors.card : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / Real.log 2 := by
    calc ∑ n ∈ T3, (n.divisors.card : ℝ)
        ≤ ∑ _n ∈ T3, (2 * Real.sqrt (N : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          have ⟨hn2, hnN, _⟩ := hmemI n (Finset.mem_filter.mp hn).1
          have h1 : (n.divisors.card : ℝ) ≤
              2 * (((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card : ℝ) := by
            exact_mod_cast RoughResidualEndpointLossAux.divisors_card_le_two_mul_short N n
              (by omega) (by omega)
          have h2 : (((Finset.Icc 1 N.sqrt).filter (fun d => d ∣ n)).card : ℝ) ≤
              ((Finset.Icc 1 N.sqrt).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le (Finset.Icc 1 N.sqrt) (fun d => d ∣ n)
          rw [hIcc_card] at h2
          linarith only [h1, h2, hsqrt_le]
      _ = (T3.card : ℝ) * (2 * Real.sqrt (N : ℝ)) := by simp
      _ ≤ (Real.log (N : ℝ) / Real.log 2) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hT3_card (by linarith only [hsqrt_nonneg])
      _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / Real.log 2 := by ring
  linarith only [hcov_sum, hS1, hS2, hS3, hsqrt_nonneg]
