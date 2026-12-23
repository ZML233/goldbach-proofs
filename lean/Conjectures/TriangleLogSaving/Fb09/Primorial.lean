import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

open scoped Classical

private lemma mathlib_primorial_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ 4 ^ n :=
  primorial_le_four_pow n

theorem primorial_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) ≤ 4 ^ n := by
  have hset : (Finset.Icc 1 n).filter Nat.Prime = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨Nat.lt_succ_of_le hpn, hp⟩
    · rintro ⟨hpn, hp⟩
      exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hpn⟩, hp⟩
  rw [hset]
  exact mathlib_primorial_le_four_pow n

private lemma lcm_Icc_ne_zero (n : ℕ) : (Finset.Icc 1 n).lcm id ≠ 0 := by
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨m, hm, hm0⟩
  simp only [Finset.mem_Icc, id_eq] at hm hm0
  omega

private lemma prime_pow_dvd_lcm_iff {s : Finset ℕ} {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (hs : ∀ m ∈ s, m ≠ 0) :
    p ^ e ∣ s.lcm id ↔ ∃ m ∈ s, p ^ e ∣ m := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hdvd
    have h1 : p ^ e = 1 := Nat.dvd_one.mp hdvd
    have h2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  | @insert a s ha ih =>
    have hsa : a ≠ 0 := hs a (Finset.mem_insert_self a s)
    have hss : ∀ m ∈ s, m ≠ 0 := fun m hm => hs m (Finset.mem_insert_of_mem hm)
    have hslcm : s.lcm id ≠ 0 := by
      intro h
      rw [Finset.lcm_eq_zero_iff] at h
      rcases h with ⟨m, hm, hm0⟩
      exact hss m hm hm0
    rw [Finset.lcm_insert]
    change p ^ e ∣ Nat.lcm a (s.lcm id) ↔ ∃ m ∈ insert a s, p ^ e ∣ m
    have hlcm_ne : Nat.lcm a (s.lcm id) ≠ 0 := Nat.lcm_ne_zero hsa hslcm
    rw [hp.pow_dvd_iff_le_factorization hlcm_ne, Nat.factorization_lcm hsa hslcm]
    simp only [Finsupp.sup_apply, le_sup_iff, ← hp.pow_dvd_iff_le_factorization hsa,
      ← hp.pow_dvd_iff_le_factorization hslcm, ih hss, Finset.mem_insert, exists_eq_or_imp]

private lemma lcm_Icc_prime_pow_le {n p : ℕ} (hp : p ∈ ((Finset.Icc 1 n).lcm id).primeFactors) :
    p ^ ((Finset.Icc 1 n).lcm id).factorization p ≤ n := by
  set M := (Finset.Icc 1 n).lcm id
  have hM : M ≠ 0 := lcm_Icc_ne_zero n
  have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have he : 1 ≤ M.factorization p := by
    have hsupp : p ∈ M.factorization.support := by
      rw [Nat.support_factorization]
      exact hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
  have hdvd : p ^ M.factorization p ∣ M := Nat.ordProj_dvd M p
  have hs : ∀ m ∈ Finset.Icc 1 n, m ≠ 0 := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    omega
  obtain ⟨m, hm, hpm⟩ := (prime_pow_dvd_lcm_iff hprime he hs).mp hdvd
  have hm1 : 0 < m := by
    have := (Finset.mem_Icc.mp hm).1
    omega
  exact le_trans (Nat.le_of_dvd hm1 hpm) (Finset.mem_Icc.mp hm).2

private lemma lcm_Icc_prime_le {n p : ℕ} (hp : p ∈ ((Finset.Icc 1 n).lcm id).primeFactors) :
    p ≤ n := by
  set M := (Finset.Icc 1 n).lcm id
  have hsupp : p ∈ M.factorization.support := by
    rw [Nat.support_factorization]
    exact hp
  have he : M.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hsupp
  exact le_trans (Nat.le_self_pow he p) (lcm_Icc_prime_pow_le hp)

theorem lcm_Icc_le (n : ℕ) :
    (Finset.Icc 1 n).lcm id ≤ 4 ^ n * n ^ (Nat.sqrt n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set M := (Finset.Icc 1 n).lcm id
  have hM : M ≠ 0 := lcm_Icc_ne_zero n
  have hprod : M = ∏ p ∈ M.primeFactors, p ^ M.factorization p :=
    Nat.prod_primeFactors_pow_factorization hM
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not M.primeFactors (fun p => p ≤ Nat.sqrt n)]
  have h1 :
      ∏ p ∈ M.primeFactors.filter (fun p => p ≤ Nat.sqrt n), p ^ M.factorization p ≤
        n ^ Nat.sqrt n := by
    have hle :
        ∏ p ∈ M.primeFactors.filter (fun p => p ≤ Nat.sqrt n), p ^ M.factorization p ≤
          ∏ _p ∈ M.primeFactors.filter (fun p => p ≤ Nat.sqrt n), n := by
      refine Finset.prod_le_prod fun p hp => ?_
      exact lcm_Icc_prime_pow_le (Finset.mem_filter.mp hp).1
    rw [Finset.prod_const] at hle
    have hsub : M.primeFactors.filter (fun p => p ≤ Nat.sqrt n) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpM, hps⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hpM).1.one_le, hps⟩
    have hcard : (M.primeFactors.filter (fun p => p ≤ Nat.sqrt n)).card ≤ Nat.sqrt n := by
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega
    exact le_trans hle (Nat.pow_le_pow_right hn hcard)
  have h2 :
      ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n), p ^ M.factorization p ≤ 4 ^ n := by
    have hle :
        ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n), p ^ M.factorization p ≤
          ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n), p := by
      refine Finset.prod_le_prod fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpM, hgt⟩
      have hgt' : Nat.sqrt n < p := Nat.lt_of_not_ge hgt
      have hsq : n < p ^ 2 := Nat.sqrt_lt'.mp hgt'
      have hpow : p ^ M.factorization p ≤ n := lcm_Icc_prime_pow_le hpM
      have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hpM).1
      have he1 : M.factorization p ≤ 1 := by
        by_contra hge
        have h2e : 2 ≤ M.factorization p := by omega
        have hle2 : p ^ 2 ≤ p ^ M.factorization p := Nat.pow_le_pow_right hprime.pos h2e
        omega
      calc
        p ^ M.factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hprime.pos he1
        _ = p := pow_one p
    have hsub :
        M.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n) ⊆
          (Finset.Icc 1 n).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpM, _⟩
      have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hpM).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, lcm_Icc_prime_le hpM⟩, hprime⟩
    have hmono :
        ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n), p ≤
          ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => ?_
      exact (Finset.mem_filter.mp hp).2.one_le
    exact le_trans (le_trans hle hmono) (primorial_le_four_pow n)
  calc
    (∏ p ∈ M.primeFactors.filter (fun p => p ≤ Nat.sqrt n), p ^ M.factorization p) *
        (∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n), p ^ M.factorization p)
      ≤ n ^ Nat.sqrt n * 4 ^ n := Nat.mul_le_mul h1 h2
    _ = 4 ^ n * n ^ Nat.sqrt n := Nat.mul_comm _ _

theorem W_pos (k : ℕ) : 0 < W k :=
  Nat.pos_of_ne_zero (lcm_Icc_ne_zero (w k))

theorem W_totient_pos (k : ℕ) : 0 < (W k).totient :=
  Nat.totient_pos.mpr (W_pos k)

theorem dvd_W_of_le_w {k d : ℕ} (hd1 : 1 ≤ d) (hdw : d ≤ w k) : d ∣ W k :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd1, hdw⟩)

theorem L_eq (k : ℕ) : L k = (k : ℝ) * Real.log 2 := by
  unfold L X
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem tendsto_L : Filter.Tendsto L Filter.atTop Filter.atTop := by
  have hfn : L = fun k : ℕ => (k : ℝ) * Real.log 2 := funext L_eq
  rw [hfn]
  exact Filter.Tendsto.atTop_mul_const (Real.log_pos one_lt_two) tendsto_natCast_atTop_atTop

theorem tendsto_w : Filter.Tendsto w Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun k : ℕ => Real.log (L k)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_L
  rw [Filter.tendsto_atTop]
  intro N
  filter_upwards [hlog.eventually_ge_atTop (N : ℝ)] with k hk
  exact Nat.le_floor hk

theorem two_dvd_W : ∀ᶠ k : ℕ in Filter.atTop, 2 ∣ W k := by
  filter_upwards [tendsto_w.eventually_ge_atTop 2] with k hk
  exact dvd_W_of_le_w (by omega) hk

private lemma log_four_le_three_halves : Real.log 4 ≤ (3 : ℝ) / 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  linarith only [h2]

private lemma sqrt_mul_log_le_half {u : ℝ} (hu : 4096 ≤ u) :
    Real.sqrt u * Real.log u ≤ u / 2 := by
  set t := Real.sqrt (Real.sqrt u)
  have hu_pos : 0 < u := by linarith only [hu]
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  have ht2 : t ^ 2 = Real.sqrt u := Real.sq_sqrt (le_of_lt hs_pos)
  have ht4 : t ^ 4 = u := by
    calc
      t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt u) ^ 2 := by rw [ht2]
      _ = u := Real.sq_sqrt (le_of_lt hu_pos)
  have ht8 : 8 ≤ t := by
    by_contra hlt
    have hlt' : t < 8 := lt_of_not_ge hlt
    have hpow : t ^ 4 < (8 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt' (le_of_lt ht_pos) (by norm_num)
    have h84 : (8 : ℝ) ^ 4 = 4096 := by norm_num
    linarith only [ht4, hpow, h84, hu]
  have hlog : Real.log u = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]
    norm_num
  have hlogt : Real.log t ≤ t := by
    have hsub := Real.log_le_sub_one_of_pos ht_pos
    linarith only [hsub]
  have h1 : Real.sqrt u * Real.log u ≤ 4 * t ^ 3 := by
    rw [← ht2, hlog]
    have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith only [ht2_nonneg, hlogt]
  have h2 : 4 * t ^ 3 ≤ t ^ 4 / 2 := by
    have ht3_nonneg : 0 ≤ t ^ 3 := pow_nonneg (le_of_lt ht_pos) 3
    have hdiff : t ^ 4 / 2 - 4 * t ^ 3 = t ^ 3 * (t - 8) / 2 := by ring
    have hnonneg : 0 ≤ t ^ 3 * (t - 8) / 2 := by
      have : 0 ≤ t - 8 := by linarith only [ht8]
      positivity
    linarith only [hdiff, hnonneg]
  linarith only [h1, h2, ht4]

theorem W_le_L_sq : ∀ᶠ k : ℕ in Filter.atTop, (W k : ℝ) ≤ (L k) ^ 2 := by
  have hlog : Filter.Tendsto (fun k : ℕ => Real.log (L k)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_L
  filter_upwards [tendsto_L.eventually_ge_atTop 1, hlog.eventually_ge_atTop 4096] with k hL1 hu
  set u := Real.log (L k)
  have hL_pos : 0 < L k := by linarith only [hL1]
  have hu_pos : 0 < u := by linarith only [hu]
  have hW_nat : W k ≤ 4 ^ (w k) * (w k) ^ (Nat.sqrt (w k)) := lcm_Icc_le (w k)
  have hW_real : (W k : ℝ) ≤ (4 : ℝ) ^ (w k) * (w k : ℝ) ^ (Nat.sqrt (w k)) := by
    exact_mod_cast hW_nat
  have hw_ge : 4096 ≤ w k := Nat.le_floor hu
  have hw_pos : (0 : ℝ) < (w k : ℝ) := by
    have : (1 : ℕ) ≤ w k := by omega
    exact_mod_cast this
  have hw_ge_one : (1 : ℝ) ≤ (w k : ℝ) := by
    have : (1 : ℕ) ≤ w k := by omega
    exact_mod_cast this
  have hw_le_u : (w k : ℝ) ≤ u := Nat.floor_le (le_of_lt hu_pos)
  have hsqrt_le : (Nat.sqrt (w k) : ℝ) ≤ Real.sqrt u := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_nat : (Nat.sqrt (w k)) ^ 2 ≤ w k := by
      rw [sq]
      exact Nat.sqrt_le (w k)
    have hsq_real : (Nat.sqrt (w k) : ℝ) ^ 2 ≤ (w k : ℝ) := by
      exact_mod_cast hsq_nat
    linarith only [hsq_real, hw_le_u]
  have hprod_pos : 0 < (4 : ℝ) ^ (w k) * (w k : ℝ) ^ (Nat.sqrt (w k)) := by positivity
  have hLsq_pos : 0 < (L k) ^ 2 := by positivity
  have hlog_bound :
      Real.log ((4 : ℝ) ^ (w k) * (w k : ℝ) ^ (Nat.sqrt (w k))) ≤ Real.log ((L k) ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hterm1 : (w k : ℝ) * Real.log 4 ≤ (3 : ℝ) / 2 * u := by
      have h1 : (w k : ℝ) * Real.log 4 ≤ u * ((3 : ℝ) / 2) :=
        mul_le_mul hw_le_u log_four_le_three_halves h4_nonneg (le_of_lt hu_pos)
      linarith only [h1]
    have hlogw_nonneg : 0 ≤ Real.log (w k : ℝ) := Real.log_nonneg hw_ge_one
    have hlogw_le : Real.log (w k : ℝ) ≤ Real.log u := Real.log_le_log hw_pos hw_le_u
    have hterm2 : (Nat.sqrt (w k) : ℝ) * Real.log (w k : ℝ) ≤ u / 2 := by
      have h1 : (Nat.sqrt (w k) : ℝ) * Real.log (w k : ℝ) ≤ Real.sqrt u * Real.log u :=
        mul_le_mul hsqrt_le hlogw_le hlogw_nonneg (Real.sqrt_nonneg u)
      exact le_trans h1 (sqrt_mul_log_le_half hu)
    change (w k : ℝ) * Real.log 4 + (Nat.sqrt (w k) : ℝ) * Real.log (w k : ℝ) ≤ ((2 : ℕ) : ℝ) * u
    norm_num
    linarith only [hterm1, hterm2]
  have hbound : (4 : ℝ) ^ (w k) * (w k : ℝ) ^ (Nat.sqrt (w k)) ≤ (L k) ^ 2 :=
    (Real.log_le_log_iff hprod_pos hLsq_pos).mp hlog_bound
  exact le_trans hW_real hbound

private lemma prod_Icc_two_div_pred (n : ℕ) (hn : 1 ≤ n) :
    (∏ m ∈ Finset.Icc 2 n, ((m : ℝ) / ((m : ℝ) - 1))) = (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have h2 : 2 ≤ n + 1 := by omega
      rw [Finset.prod_Icc_succ_top h2, ih hn_pos]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)
      push_cast
      field_simp [hn_ne]
      ring

private lemma real_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith only [ha1, hs1]

theorem W_div_totient_le_w_of_pos {k : ℕ} (hw : 1 ≤ w k) :
    (W k : ℝ) / ((W k).totient : ℝ) ≤ (w k : ℝ) := by
  set M := W k
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (W_pos k)
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have htot_rat := Nat.totient_eq_mul_prod_factors M
  have htot_real :
      ((M.totient : ℕ) : ℝ) =
        (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hcast := congrArg (Rat.cast : ℚ → ℝ) htot_rat
    push_cast at hcast
    exact hcast
  have hprod_eq :
      ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) =
        (∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith only [hp2]
    have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
    field_simp [hp_ne, hpm1_ne]
  have hdiv_eq :
      (M : ℝ) / ((M.totient : ℕ) : ℝ) =
        ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [htot_real, hprod_eq]
    have hprod_ne : (∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp2]
      exact ne_of_gt (div_pos hp_pos hpm1_pos)
    field_simp [hM_ne, hprod_ne]
  rw [hdiv_eq]
  have hsub : M.primeFactors ⊆ Finset.Icc 2 (w k) := by
    intro p hp
    have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    exact Finset.mem_Icc.mpr ⟨hprime.two_le, lcm_Icc_prime_le hp⟩
  have hmono :
      ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ m ∈ Finset.Icc 2 (w k), ((m : ℝ) / ((m : ℝ) - 1)) := by
    rw [← Finset.prod_sdiff hsub]
    have hge1 : ∀ m ∈ Finset.Icc 2 (w k), 1 ≤ (m : ℝ) / ((m : ℝ) - 1) := by
      intro m hm
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith only [hm2]
      rw [one_le_div hm1_pos]
      linarith only [hm2]
    have hsdiff : 1 ≤ ∏ m ∈ Finset.Icc 2 (w k) \ M.primeFactors, ((m : ℝ) / ((m : ℝ) - 1)) :=
      real_one_le_prod fun m hm => hge1 m (Finset.mem_sdiff.mp hm).1
    have hnonneg : 0 ≤ ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge1 p (hsub hp))
    exact le_mul_of_one_le_left hnonneg hsdiff
  rw [prod_Icc_two_div_pred (w k) hw] at hmono
  exact hmono

theorem W_div_totient_le_w :
    ∀ᶠ k : ℕ in Filter.atTop, (W k : ℝ) / ((W k).totient : ℝ) ≤ (w k : ℝ) := by
  filter_upwards [tendsto_w.eventually_ge_atTop 1] with k hk
  exact W_div_totient_le_w_of_pos hk

private lemma six_mul_sq_add_one_lt_two_pow {k : ℕ} (hk : 11 ≤ k) :
    6 * (k ^ 2 + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 6 * ((m + 1) ^ 2 + 1) ≤ 2 * (6 * (m ^ 2 + 1)) := by
      have hm2 : 2 ≤ m := by omega
      nlinarith only [hm2]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma eight_mul_sqrt_le_two_pow {k : ℕ} (hk : 11 ≤ k) :
    8 * Nat.sqrt (2 ^ k) ≤ 2 ^ k := by
  have h64 : 64 ≤ 2 ^ k := by
    have h6 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h26 : 2 ^ 6 = 64 := by norm_num
    omega
  have hsq : (8 * Nat.sqrt (2 ^ k)) ^ 2 ≤ (2 ^ k) ^ 2 := by
    have hs : Nat.sqrt (2 ^ k) ^ 2 ≤ 2 ^ k := by
      rw [sq]
      exact Nat.sqrt_le (2 ^ k)
    calc
      (8 * Nat.sqrt (2 ^ k)) ^ 2 = 64 * Nat.sqrt (2 ^ k) ^ 2 := by ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h64 hs
      _ = (2 ^ k) ^ 2 := by ring
  by_contra hlt
  have hlt' : 2 ^ k < 8 * Nat.sqrt (2 ^ k) := lt_of_not_ge hlt
  have hpow : (2 ^ k) ^ 2 < (8 * Nat.sqrt (2 ^ k)) ^ 2 := Nat.pow_lt_pow_left hlt' two_ne_zero
  omega

theorem eventually_params :
    ∀ᶠ k : ℕ in Filter.atTop,
      11 ≤ k ∧
      2 ≤ w k ∧
      4 ≤ blkStep k ∧
      2 ≤ numBlks k ∧
      lo k < hi k ∧
      hi k < (X k : ℝ) ∧
      qHi k < X k ∧
      (H k : ℝ) ≤ (L k) ^ 2 + 1 := by
  filter_upwards [Filter.eventually_ge_atTop 11, tendsto_w.eventually_ge_atTop 2] with k hk hw2
  have hH_le : (H k : ℝ) ≤ (L k) ^ 2 + 1 := by
    unfold H
    exact le_of_lt (Nat.ceil_lt_add_one (sq_nonneg (L k)))
  have hX_pos : (0 : ℝ) < (X k : ℝ) := by
    unfold X
    positivity
  have hH_nonneg : (0 : ℝ) ≤ (H k : ℝ) := Nat.cast_nonneg _
  have hlo_lt_hi : lo k < hi k := by
    unfold lo hi
    linarith only [hX_pos, hH_nonneg]
  have hhi_lt_X : hi k < (X k : ℝ) := by
    have hL_le : (L k) ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [L_eq k, mul_pow]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith only [this]
      have hsq1 : (Real.log 2) ^ 2 ≤ 1 := by nlinarith only [hlog2_pos, hlog2_le]
      have hk2_nonneg : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
      nlinarith only [hsq1, hk2_nonneg]
    have h6_nat : 6 * (k ^ 2 + 1) < X k := six_mul_sq_add_one_lt_two_pow hk
    have h6_real : 6 * ((k : ℝ) ^ 2 + 1) < (X k : ℝ) := by
      exact_mod_cast h6_nat
    unfold hi
    linarith only [hH_le, hL_le, h6_real]
  have hhi_nonneg : 0 ≤ hi k := by
    unfold hi
    linarith only [hX_pos, hH_nonneg]
  have hqHi_lt : qHi k < X k := by
    unfold qHi
    exact (Nat.floor_lt hhi_nonneg).mpr hhi_lt_X
  have hblkStep : 4 ≤ blkStep k := by
    unfold blkStep X
    rw [Nat.le_sqrt]
    have h4 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h24 : 2 ^ 4 = 16 := by norm_num
    omega
  have hnumBlks : 2 ≤ numBlks k := by
    unfold numBlks
    have hstep_pos : 0 < blkStep k := by omega
    rw [Nat.le_div_iff_mul_le hstep_pos]
    have h8_nat : 8 * blkStep k ≤ X k := eight_mul_sqrt_le_two_pow hk
    have h8_real : 8 * (blkStep k : ℝ) ≤ (X k : ℝ) := by
      exact_mod_cast h8_nat
    have hqLo_le : (qLo k : ℝ) ≤ (X k : ℝ) / 2 := by
      unfold qLo
      have hmul : 2 * (X k / 2) ≤ X k := Nat.mul_div_le (X k) 2
      have hmul_r : 2 * ((X k / 2 : ℕ) : ℝ) ≤ (X k : ℝ) := by exact_mod_cast hmul
      linarith only [hmul_r]
    have hle_hi : ((qLo k + 2 * blkStep k : ℕ) : ℝ) ≤ hi k := by
      push_cast
      unfold hi
      linarith only [hqLo_le, h8_real, hH_nonneg]
    have hle_qHi : qLo k + 2 * blkStep k ≤ qHi k := Nat.le_floor hle_hi
    omega
  exact ⟨hk, hw2, hblkStep, hnumBlks, hlo_lt_hi, hhi_lt_X, hqHi_lt, hH_le⟩

end Fb09
