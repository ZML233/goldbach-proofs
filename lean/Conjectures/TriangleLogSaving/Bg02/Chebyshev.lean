import Mathlib

namespace Conjectures.TriangleLogSaving.Bg02.Chebyshev

/-- Primorial up to n: product of all primes in [1, n]. -/
def primorial (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter Nat.Prime).prod id

/-- Prime counting function π(n). -/
def primeCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter Nat.Prime).card

/-- For any odd number 2k+1, C(2k+1, k) ≤ 4^k. -/
private lemma choose_odd_middle_le_four_pow (k : ℕ) :
    (2 * k + 1).choose k ≤ 4 ^ k := by
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rwa [show 2 * k + 1 - k = k + 1 by omega] at this
  have hsum : ∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hle : (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) ≤
      ∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i := by
    have hdisj : Disjoint ({k} : Finset ℕ) {k + 1} := by simp
    have hsub : ({k} ∪ {k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    calc (2 * k + 1).choose k + (2 * k + 1).choose (k + 1)
        = ∑ i ∈ ({k} ∪ {k + 1} : Finset ℕ), (2 * k + 1).choose i := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_singleton]
      _ ≤ ∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have h4 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', pow_mul]
    norm_num
  omega

/-- Every prime p with k + 1 < p ≤ 2k + 1 divides C(2k + 1, k). -/
private lemma prime_dvd_choose_odd {k p : ℕ} (hp : p.Prime)
    (hlo : k + 1 < p) (hhi : p ≤ 2 * k + 1) :
    p ∣ (2 * k + 1).choose k := by
  have hmul : (2 * k + 1).choose k * k.factorial * (k + 1).factorial = (2 * k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    rwa [show 2 * k + 1 - k = k + 1 by omega] at h
  have hdvd_num : p ∣ (2 * k + 1).factorial :=
    Nat.dvd_factorial hp.pos hhi
  rw [← hmul] at hdvd_num
  have hnot1 : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]; omega
  have hnot2 : ¬ p ∣ (k + 1).factorial := by
    rw [hp.dvd_factorial]; omega
  rcases hp.dvd_mul.mp hdvd_num with h12 | h2
  · rcases hp.dvd_mul.mp h12 with h1 | h1
    · exact h1
    · exact absurd h1 hnot1
  · exact absurd h2 hnot2

/-- Product of distinct primes each dividing m divides m. -/
private lemma prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (m : ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ m) :
    S.prod id ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
      have hpm : p ∣ m := hdvd p (Finset.mem_insert_self p s)
      have hsm : s.prod id ∣ m := ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime p (s.prod id) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hq' : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (Nat.coprime_primes hp hq').mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd hpm hsm

/-- Elementary Chebyshev upper bound: primorial n ≤ 4^n for all n : ℕ. -/
theorem primorial_le_four_pow (n : ℕ) : primorial n ≤ 4 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [primorial]
    | 1 =>
        have : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
        rw [primorial, this]; norm_num
    | 2 =>
        have : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
        simp [primorial, this]
    | m + 3 =>
        by_cases hodd : Even (m + 3)
        · -- Even ≥ 4: not prime, so primorial (m+3) = primorial (m+2)
          have hnp : ¬ (m + 3).Prime := by
            intro hp
            rcases hp.eq_two_or_odd with h2 | hod
            · omega
            · rcases hodd with ⟨t, ht⟩
              omega
          have hset : (Finset.Icc 1 (m + 3)).filter Nat.Prime =
              (Finset.Icc 1 (m + 2)).filter Nat.Prime := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, h2⟩, hp⟩
              refine ⟨⟨h1, ?_⟩, hp⟩
              by_contra hgt
              have : p = m + 3 := by omega
              exact hnp (this ▸ hp)
            · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
          calc primorial (m + 3)
              = primorial (m + 2) := by simp [primorial, hset]
            _ ≤ 4 ^ (m + 2) := ih (m + 2) (by omega)
            _ ≤ 4 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        · -- Odd ≥ 3: write m + 3 = 2k + 1 with k ≥ 1
          let k := (m + 2) / 2
          have hm_mod : (m + 3) % 2 = 1 := by
            rw [Nat.even_iff] at hodd; omega
          have h2k1 : m + 3 = 2 * k + 1 := by omega
          let lo := (Finset.Icc 1 (k + 1)).filter Nat.Prime
          let hi := (Finset.Icc (k + 2) (2 * k + 1)).filter Nat.Prime
          have hdisj : Disjoint lo hi := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [lo, hi, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
            omega
          have hunion : (Finset.Icc 1 (m + 3)).filter Nat.Prime = lo ∪ hi := by
            ext p
            simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, h2⟩, hp⟩
              by_cases hle : p ≤ k + 1
              · left; exact ⟨⟨h1, hle⟩, hp⟩
              · right; exact ⟨⟨by omega, by omega⟩, hp⟩
            · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
          have hhi_dvd : hi.prod id ∣ (2 * k + 1).choose k := by
            apply prod_primes_dvd_of_forall_dvd
            · intro p hp; exact (Finset.mem_filter.mp hp).2
            · intro p hp
              have ⟨hb, hpr⟩ := Finset.mem_filter.mp hp
              rw [Finset.mem_Icc] at hb
              exact prime_dvd_choose_odd hpr (by omega) hb.2
          have hhi_le : hi.prod id ≤ 4 ^ k :=
            le_trans (Nat.le_of_dvd (Nat.choose_pos (by omega)) hhi_dvd)
              (choose_odd_middle_le_four_pow k)
          have hlo_le : lo.prod id ≤ 4 ^ (k + 1) := ih (k + 1) (by omega)
          calc primorial (m + 3)
              = lo.prod id * hi.prod id := by simp [primorial, hunion, Finset.prod_union hdisj]
            _ ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul hlo_le hhi_le
            _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega
            _ = 4 ^ (m + 3) := by rw [h2k1]

/-- For every prime p, m.factorization p ≤ Nat.log p (2k) for m = C(2k, k). -/
private lemma factorization_choose_middle_le_log {k p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((2 * k).choose k).factorization p ≤ Nat.log p (2 * k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rwa [show 2 * k - k = k by omega] at h
  have hpos_c : (2 * k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hpos_f : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hval_eq : multiplicity p ((2 * k).choose k) + 2 * multiplicity p k.factorial =
      multiplicity p (2 * k).factorial := by
    have h1 := congr_arg (multiplicity p) hmul
    rw [Nat.multiplicity_mul (Nat.mul_ne_zero hpos_c hpos_f) hpos_f, Nat.multiplicity_mul hpos_c hpos_f] at h1
    omega
  let b := Nat.log p (2 * k) + 1
  have hb2 : Nat.log p (2 * k) < b := by omega
  have hb1 : Nat.log p k < b := Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have hleg2 := multiplicity_factorial hb2
  have hleg1 := multiplicity_factorial hb1
  rw [hleg2, hleg1] at hval_eq
  have hsum_le : ∑ i ∈ Finset.Ico 1 b, (2 * k / p ^ i) ≤
      2 * (∑ i ∈ Finset.Ico 1 b, (k / p ^ i)) + (Finset.Ico 1 b).card := by
    rw [Finset.mul_sum]
    have hcard : (Finset.Ico 1 b).card = ∑ _i ∈ Finset.Ico 1 b, 1 := by simp
    calc ∑ i ∈ Finset.Ico 1 b, (2 * k / p ^ i)
        ≤ ∑ i ∈ Finset.Ico 1 b, (2 * (k / p ^ i) + 1) := by
            apply Finset.sum_le_sum
            intro i _
            have hpi : 0 < p ^ i := pow_pos hp.pos i
            have hdm := Nat.div_add_mod k (p ^ i)
            have hlt := Nat.mod_lt k hpi
            have hlt2 : 2 * k / p ^ i < 2 * (k / p ^ i) + 2 := Nat.div_lt_of_lt_mul (by nlinarith)
            omega
      _ = ∑ i ∈ Finset.Ico 1 b, (2 * (k / p ^ i)) + ∑ _i ∈ Finset.Ico 1 b, 1 :=
            Finset.sum_add_distrib
      _ = ∑ i ∈ Finset.Ico 1 b, (2 * (k / p ^ i)) + (Finset.Ico 1 b).card := by rw [← hcard]
  have hcard_Ico : (Finset.Ico 1 b).card = Nat.log p (2 * k) := by simp [b]
  rw [Nat.factorization_def _ hp]
  omega

/-- C(2k, k) ≤ (2k)^(π(2k)) for all k ≥ 1. -/
private lemma choose_middle_le_pow_primeCount {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k ≤ (2 * k) ^ (primeCount (2 * k)) := by
  let m := (2 * k).choose k
  have hm_pos : 0 < m := Nat.choose_pos (by omega)
  have hfac : m = m.primeFactors.prod fun p => p ^ (m.factorization p) := by
    symm
    have h := Nat.prod_factorization_pow_eq_self hm_pos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hsub : m.primeFactors ⊆ (Finset.Icc 1 (2 * k)).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.pos, ?_⟩, hp.1⟩
    have hdvd : p ∣ (2 * k).factorial := by
      have hmul : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        rwa [show 2 * k - k = k by omega] at h
      rw [← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp.2.1 _) _
    exact (hp.1.dvd_factorial).mp hdvd
  calc m
      = m.primeFactors.prod fun p => p ^ (m.factorization p) := hfac
    _ ≤ m.primeFactors.prod fun _p => 2 * k := by
          apply Finset.prod_le_prod
          intro p hp
          have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
          calc p ^ (m.factorization p)
              ≤ p ^ (Nat.log p (2 * k)) :=
                  Nat.pow_le_pow_right hpr.pos (factorization_choose_middle_le_log hpr hk)
            _ ≤ 2 * k := Nat.pow_log_le_self p (by omega)
    _ = (2 * k) ^ m.primeFactors.card := by simp
    _ ≤ (2 * k) ^ (primeCount (2 * k)) :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

/-- Upper bound on π(x) for x ≥ 16: π(x) ≤ 4 * x / log x. -/
theorem primeCount_upper {x : ℕ} (hx : 16 ≤ x) :
    (primeCount x : ℝ) ≤ 4 * (x : ℝ) / Real.log (x : ℝ) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  let s := Nat.sqrt x
  let lo := (Finset.Icc 1 s).filter Nat.Prime
  let hi := (Finset.Icc (s + 1) x).filter Nat.Prime
  have hunion : (Finset.Icc 1 x).filter Nat.Prime = lo ∪ hi := by
    ext p
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    have hs_le : s ≤ x := Nat.sqrt_le_self x
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hps : p ≤ s
      · left; exact ⟨⟨h1, hps⟩, hp⟩
      · right; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [lo, hi, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    omega
  have hlo_card : lo.card ≤ s := by
    calc lo.card
        ≤ (Finset.Icc 1 s).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = s := by simp
  have hhi_sum : (hi.card : ℝ) * (Real.log (x : ℝ) / 2) ≤ (x : ℝ) * Real.log 4 := by
    have h1 : ∀ p ∈ hi, Real.log (x : ℝ) / 2 ≤ Real.log (p : ℝ) := by
      intro p hp
      have hb := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_Icc] at hb
      have hsq : x < p * p := by
        have := Nat.lt_succ_sqrt x
        have hp' : s + 1 ≤ p := hb.1
        nlinarith
      have hsqR : (x : ℝ) ≤ (p : ℝ) ^ 2 := by
        exact_mod_cast (show x ≤ p ^ 2 by rw [sq]; omega)
      have hlog_sq : Real.log (x : ℝ) ≤ 2 * Real.log (p : ℝ) := by
        calc Real.log (x : ℝ)
            ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log hx_pos hsqR
          _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; ring
      linarith
    have hprim : Real.log ((hi.prod id : ℕ) : ℝ) ≤ (x : ℝ) * Real.log 4 := by
      have hdvd_le : hi.prod id ≤ primorial x := by
        apply Nat.le_of_dvd
        · apply Finset.prod_pos
          intro p hp; exact (Finset.mem_filter.mp hp).2.pos
        · rw [primorial, hunion, Finset.prod_union hdisj]
          exact dvd_mul_left _ _
      have hle4 : ((hi.prod id : ℕ) : ℝ) ≤ (4 : ℝ) ^ x := by
        exact_mod_cast le_trans hdvd_le (primorial_le_four_pow x)
      have hpos : (0 : ℝ) < ((hi.prod id : ℕ) : ℝ) := by
        have hpn : 0 < hi.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
        exact_mod_cast hpn
      calc Real.log ((hi.prod id : ℕ) : ℝ)
          ≤ Real.log ((4 : ℝ) ^ x) := Real.log_le_log hpos hle4
        _ = (x : ℝ) * Real.log 4 := by rw [Real.log_pow]
    have hlog_prod : ∑ p ∈ hi, Real.log (p : ℝ) = Real.log ((hi.prod id : ℕ) : ℝ) := by
      have hcast : ((hi.prod id : ℕ) : ℝ) = ∏ p ∈ hi, (p : ℝ) := by simp [Nat.cast_prod]
      rw [hcast, Real.log_prod (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero)]
    calc (hi.card : ℝ) * (Real.log (x : ℝ) / 2)
        = ∑ _p ∈ hi, (Real.log (x : ℝ) / 2) := by simp
      _ ≤ ∑ p ∈ hi, Real.log (p : ℝ) := Finset.sum_le_sum h1
      _ = Real.log ((hi.prod id : ℕ) : ℝ) := hlog_prod
      _ ≤ (x : ℝ) * Real.log 4 := hprim
  have hlog4 : Real.log 4 ≤ (1.5 : ℝ) := by
    have : (4 : ℝ) ≤ Real.exp 1.5 := by
      have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (1.5 : ℝ) ≤ Real.exp 0.5 := by linarith [Real.add_one_le_exp (0.5 : ℝ)]
      have hmul : Real.exp 1 * Real.exp 0.5 = Real.exp 1.5 := by rw [← Real.exp_add]; norm_num
      have hprod : (4 : ℝ) ≤ (2.71 : ℝ) * 1.5 := by norm_num
      exact le_trans hprod (hmul ▸ mul_le_mul h1 h2 (by norm_num) (Real.exp_pos 1).le)
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hhi_bound : (hi.card : ℝ) ≤ 3 * (x : ℝ) / Real.log (x : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    nlinarith
  have hlo_bound : (lo.card : ℝ) ≤ 1 * (x : ℝ) / Real.log (x : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hs_le_real : (lo.card : ℝ) ≤ Real.sqrt (x : ℝ) := by
      have h1 : (lo.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlo_card
      have h2 : (s : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le x)
      exact le_trans h1 ((Real.le_sqrt (Nat.cast_nonneg _) hx_pos.le).mpr h2)
    -- Use log x = 2 * log (√x) ≤ 2 * (√x - 1) ≤ 2 * √x
    -- Better: for x ≥ 16, log x ≤ 1.2 * √x (since for t = √x ≥ 4, log(t^2) = 2 log t = 4 log (t^(1/2)) ≤ 4 (t^(1/2) - 1) ≤ 1.2 * t)
    have hsqrt_ge : (4 : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hx_pos.le]
      exact_mod_cast hx
    have hlog_le_sqrt : Real.log (x : ℝ) ≤ 1 * Real.sqrt (x : ℝ) := by
      have ht_pos : 0 < Real.sqrt (x : ℝ) := by linarith
      have hu_pos : 0 < Real.sqrt (Real.sqrt (x : ℝ)) := Real.sqrt_pos.mpr ht_pos
      have hu_ge : (2 : ℝ) ≤ Real.sqrt (Real.sqrt (x : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) ht_pos.le]; norm_num; exact hsqrt_ge
      have h1 : Real.log (Real.sqrt (Real.sqrt (x : ℝ))) ≤
          Real.sqrt (Real.sqrt (x : ℝ)) - 1 := Real.log_le_sub_one_of_pos hu_pos
      have h2 : Real.log (x : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (x : ℝ))) := by
        calc Real.log (x : ℝ)
            = Real.log (Real.sqrt (x : ℝ) ^ 2) := by rw [Real.sq_sqrt hx_pos.le]
          _ = 2 * Real.log (Real.sqrt (x : ℝ)) := by rw [Real.log_pow]; ring
          _ = 2 * Real.log (Real.sqrt (Real.sqrt (x : ℝ)) ^ 2) := by rw [Real.sq_sqrt ht_pos.le]
          _ = 4 * Real.log (Real.sqrt (Real.sqrt (x : ℝ))) := by rw [Real.log_pow]; ring
      have h3 : (Real.sqrt (Real.sqrt (x : ℝ))) ^ 2 = Real.sqrt (x : ℝ) := Real.sq_sqrt ht_pos.le
      nlinarith
    have hsq_eq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx_pos.le
    calc (lo.card : ℝ) * Real.log (x : ℝ)
        ≤ Real.sqrt (x : ℝ) * (1 * Real.sqrt (x : ℝ)) :=
            mul_le_mul hs_le_real hlog_le_sqrt hlog_pos.le (Real.sqrt_nonneg _)
      _ = 1 * (x : ℝ) := by linarith
  have hcard_eq : (primeCount x : ℝ) = (lo.card : ℝ) + (hi.card : ℝ) := by
    rw [primeCount, hunion, Finset.card_union_of_disjoint hdisj]
    push_cast; rfl
  calc (primeCount x : ℝ) = (lo.card : ℝ) + (hi.card : ℝ) := hcard_eq
    _ ≤ 1 * (x : ℝ) / Real.log (x : ℝ) + 3 * (x : ℝ) / Real.log (x : ℝ) := add_le_add hlo_bound hhi_bound
    _ = 4 * (x : ℝ) / Real.log (x : ℝ) := by rw [← add_div]; ring

/-- Lower bound on π(x) for x ≥ 256: (1 / 2) * x / log x ≤ π(x). -/
theorem primeCount_lower {x : ℕ} (hx : 256 ≤ x) :
    (1 / 2 : ℝ) * (x : ℝ) / Real.log (x : ℝ) ≤ (primeCount x : ℝ) := by
  let k := x / 2
  have hk : 128 ≤ k := by omega
  have h2k_le : 2 * k ≤ x := by omega
  have h2k_ge : x - 1 ≤ 2 * k := by omega
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlog2k_pos : 0 < Real.log (2 * k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < 2 * k by omega))
  -- 4^k ≤ (2k + 1) * C(2k, k) ≤ (2k + 1) * (2k)^(π(2k))
  have h4k_le : (4 : ℝ) ^ k ≤ ((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) ^ (primeCount (2 * k)) := by
    have hsum : ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i = 2 ^ (2 * k) :=
      Nat.sum_range_choose (2 * k)
    have hmid : 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
      have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      rw [h4, ← hsum]
      calc ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i
          ≤ ∑ _i ∈ Finset.range (2 * k + 1), (2 * k).choose k := by
              apply Finset.sum_le_sum
              intro i _
              have := Nat.choose_le_middle i (2 * k)
              simpa [show 2 * k / 2 = k by omega] using this
        _ = (2 * k + 1) * (2 * k).choose k := by simp
    have hnat : 4 ^ k ≤ (2 * k + 1) * (2 * k) ^ (primeCount (2 * k)) :=
      le_trans hmid (Nat.mul_le_mul_left _ (choose_middle_le_pow_primeCount (by omega)))
    exact_mod_cast hnat
  have hlog_ineq : (k : ℝ) * Real.log 4 - Real.log (2 * k + 1 : ℝ) ≤
      (primeCount (2 * k) : ℝ) * Real.log (2 * k : ℝ) := by
    have hpos_r : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) ^ (primeCount (2 * k)) := by
      positivity
    have h := Real.log_le_log (by positivity) h4k_le
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  have hmono : (primeCount (2 * k) : ℝ) ≤ (primeCount x : ℝ) := by
    have hsub : (Finset.Icc 1 (2 * k)).filter Nat.Prime ⊆ (Finset.Icc 1 x).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 h2k_le⟩, hp.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hlog_mono : Real.log (2 * k : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log h2k_pos (by exact_mod_cast h2k_le)
  have hlog4_ge : (1.3 : ℝ) ≤ Real.log 4 := by
    have : Real.exp 1.3 ≤ (4 : ℝ) := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 0.3 ≤ 1.45 := by
        have := Real.exp_bound (x := (0.3 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at this
        rw [abs_le] at this
        linarith
      have hmul : Real.exp 1.3 = Real.exp 1 * Real.exp 0.3 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1, Real.exp_pos 0.3]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
  have hlog_2k1_le : Real.log (2 * k + 1 : ℝ) ≤ 0.1 * (x : ℝ) := by
    have h1 : Real.log (2 * k + 1 : ℝ) ≤ Real.log (x + 1 : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show 2 * k + 1 ≤ x + 1 by omega))
    have h2 : Real.log (x + 1 : ℝ) ≤ 0.1 * (x : ℝ) := by
      have hu : (x + 1 : ℝ) / 20 ≤ Real.exp ((x + 1 : ℝ) / 20) - 1 := by
        linarith [Real.add_one_le_exp ((x + 1 : ℝ) / 20)]
      have hlog_u : Real.log ((x + 1 : ℝ) / 20) ≤ (x + 1 : ℝ) / 20 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog20 : Real.log (20 : ℝ) ≤ 3 := by
        have : (20 : ℝ) ≤ Real.exp 3 := by
          have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          have hpow : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
          have hnum : (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
          linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
      have hsplit : Real.log (x + 1 : ℝ) = Real.log (20 : ℝ) + Real.log ((x + 1 : ℝ) / 20) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        congr 1; ring
      have hxR : (256 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    linarith
  have hk_ge : (x : ℝ) / 2 - 1 ≤ (k : ℝ) := by
    have : x ≤ 2 * k + 1 := by omega
    have hR : (x : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hxR : (256 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  rw [div_le_iff₀ hlogx_pos]
  calc (1 / 2 : ℝ) * (x : ℝ)
      ≤ (k : ℝ) * Real.log 4 - Real.log (2 * k + 1 : ℝ) := by nlinarith
    _ ≤ (primeCount (2 * k) : ℝ) * Real.log (2 * k : ℝ) := hlog_ineq
    _ ≤ (primeCount x : ℝ) * Real.log (x : ℝ) :=
          mul_le_mul hmono hlog_mono hlog2k_pos.le (Nat.cast_nonneg _)

/-- Prime count in [x, 16*x] is at least x / log x for all x ≥ 16^10. -/
theorem card_primes_Icc_16_ge {x : ℕ} (hx : 16 ^ 10 ≤ x) :
    (x : ℝ) / Real.log (x : ℝ) ≤ (((Finset.Icc x (16 * x)).filter Nat.Prime).card : ℝ) := by
  have hx16 : 16 ≤ x := by omega
  have hx256 : 256 ≤ 16 * x := by omega
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlog16_pos : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  have hlog16x : Real.log (16 * x : ℝ) ≤ 1.1 * Real.log (x : ℝ) := by
    have h1 : Real.log (16 * x : ℝ) = Real.log (16 : ℝ) + Real.log (x : ℝ) :=
      Real.log_mul (by norm_num) hx_pos.ne'
    have h2 : 10 * Real.log (16 : ℝ) ≤ Real.log (x : ℝ) := by
      have : Real.log ((16 : ℝ) ^ 10) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hx)
      rwa [Real.log_pow] at this
    linarith
  have hlo : (1 / 2 : ℝ) * (16 * x : ℝ) / Real.log (16 * x : ℝ) ≤ (primeCount (16 * x) : ℝ) := by
    have h := primeCount_lower hx256
    push_cast at h
    exact h
  have hup : (primeCount x : ℝ) ≤ 4 * (x : ℝ) / Real.log (x : ℝ) :=
    primeCount_upper hx16
  have hlo_simp : 7 * (x : ℝ) / Real.log (x : ℝ) ≤ (primeCount (16 * x) : ℝ) := by
    have hlog16x_pos : 0 < Real.log (16 * x : ℝ) := by
      have : (1 : ℝ) < 16 * (x : ℝ) := by exact_mod_cast (show 1 < 16 * x by omega)
      exact Real.log_pos this
    calc 7 * (x : ℝ) / Real.log (x : ℝ)
        ≤ (1 / 2 : ℝ) * (16 * x : ℝ) / (1.1 * Real.log (x : ℝ)) := by
            rw [div_le_div_iff₀ hlogx_pos (by positivity)]
            nlinarith
      _ ≤ (1 / 2 : ℝ) * (16 * x : ℝ) / Real.log (16 * x : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlog16x_pos hlog16x
      _ ≤ (primeCount (16 * x) : ℝ) := hlo
  have hsplit : primeCount (16 * x) ≤ primeCount x + ((Finset.Icc x (16 * x)).filter Nat.Prime).card := by
    calc primeCount (16 * x)
        ≤ ((Finset.Icc 1 x).filter Nat.Prime ∪ (Finset.Icc x (16 * x)).filter Nat.Prime).card := by
            apply Finset.card_le_card
            intro p hp
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            by_cases hle : p ≤ x
            · left; exact ⟨⟨hp.1.1, hle⟩, hp.2⟩
            · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      _ ≤ primeCount x + ((Finset.Icc x (16 * x)).filter Nat.Prime).card := Finset.card_union_le _ _
  have hsplitR : (primeCount (16 * x) : ℝ) ≤ (primeCount x : ℝ) +
      (((Finset.Icc x (16 * x)).filter Nat.Prime).card : ℝ) := by exact_mod_cast hsplit
  have hgap : (x : ℝ) / Real.log (x : ℝ) + 4 * (x : ℝ) / Real.log (x : ℝ) ≤ 7 * (x : ℝ) / Real.log (x : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hlogx_pos.le
  linarith

end Conjectures.TriangleLogSaving.Bg02.Chebyshev
