import Mathlib

-- Totient lemmas and divisor interchange adapted from this repository's
-- BlueLiouvilleSquareTotientTail.lean (Apache-2.0), with first-power weights.
noncomputable section
namespace RoughEdge
open Finset Real

private lemma odd_le_totient_sq (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) : n ≤ n.totient ^ 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hpodd : Odd p := hodd.of_dvd_nat hpdvd
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        rcases hpodd with ⟨r, hr⟩
        omega
      set k := n.factorization p
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩))
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hnm; omega)
      have hm_odd : Odd m := hodd.of_dvd_nat ⟨p ^ k, by rw [mul_comm]; exact hnm⟩
      have hcop : Nat.Coprime (p ^ k) m := by
        have hndvd : ¬ p ∣ m := by
          intro hpm
          have hpk1 : p ^ (k + 1) ∣ n := by
            rcases hpm with ⟨r, hr⟩
            exact ⟨r, by rw [hnm, hr, pow_succ]; ring⟩
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).1 hpk1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have htot_mul : n.totient = (p ^ k).totient * m.totient := by
        rw [hnm, Nat.totient_mul hcop]
      have htot_pk : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk
      have hmlt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = n := hnm.symm
      have ihm : m ≤ m.totient ^ 2 := ih m hmlt hm_pos hm_odd
      have hpk_sq : p ^ k ≤ (p ^ k).totient ^ 2 := by
        rw [htot_pk]
        have h1' : p ≤ (p - 1) ^ 2 := by
          have hp1 : 1 ≤ p := by omega
          zify [hp1] at hp3 ⊢
          nlinarith
        have h2' : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
        calc p ^ k = p ^ (k - 1) * p := h2'
          _ ≤ p ^ (k - 1) * (p - 1) ^ 2 := Nat.mul_le_mul_left _ h1'
          _ ≤ p ^ (k - 1) * (p ^ (k - 1) * (p - 1) ^ 2) :=
              Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
      calc n = p ^ k * m := hnm
        _ ≤ (p ^ k).totient ^ 2 * m.totient ^ 2 := Nat.mul_le_mul hpk_sq ihm
        _ = ((p ^ k).totient * m.totient) ^ 2 := by ring
        _ = n.totient ^ 2 := by rw [← htot_mul]

private lemma two_mul_totient_sq_ge (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * n.totient ^ 2 := by
  set k := n.factorization 2
  set m := n / 2 ^ k
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  have hnm : n = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hnm; omega)
  have hm_ndvd2 : ¬ 2 ∣ m := by
    intro h2m
    have h2k1 : 2 ^ (k + 1) ∣ n := by
      rcases h2m with ⟨r, hr⟩
      exact ⟨r, by rw [hnm, hr, pow_succ]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 h2k1
    omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_ndvd2).pow_left k
  have htot_mul : n.totient = (2 ^ k).totient * m.totient := by
    rw [hnm, Nat.totient_mul hcop]
  have hm_sq : m ≤ m.totient ^ 2 := odd_le_totient_sq m hm_pos hm_odd
  have h2k_le : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · rw [hk0]; decide
    · rw [Nat.totient_prime_pow Nat.prime_two hk]
      have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
        ring
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
      calc 2 ^ k = 2 * 2 ^ (k - 1) := h1
        _ ≤ 2 * (2 ^ (k - 1) * 2 ^ (k - 1)) :=
            Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hpos)
        _ = 2 * (2 ^ (k - 1) * (2 - 1)) ^ 2 := by ring
  calc n = 2 ^ k * m := hnm
    _ ≤ (2 * (2 ^ k).totient ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2k_le hm_sq
    _ = 2 * ((2 ^ k).totient * m.totient) ^ 2 := by ring
    _ = 2 * n.totient ^ 2 := by rw [← htot_mul]

private lemma ratio_le_divisor_sum (a : ℕ) (ha : 1 ≤ a) :
    (a : ℝ) / (a.totient : ℝ) ≤ ∑ d ∈ a.divisors, (1 : ℝ) / (d.totient : ℝ) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a = 1
    · subst h1; simp
    · set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ a := Nat.minFac_dvd a
      set k := a.factorization p
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩))
      set m := a / p ^ k
      have hpk_dvd : p ^ k ∣ a := Nat.ordProj_dvd a p
      have ham : a = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ham; omega)
      have hndvd : ¬ p ∣ m := by
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ a := by
          rcases hpm with ⟨r, hr⟩
          exact ⟨r, by rw [ham, hr, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).1 hpk1
        omega
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hmlt : m < a := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = a := ham.symm
      have ihm := ih m hmlt hm_pos
      have htot_a : a.totient = (p ^ k).totient * m.totient := by
        rw [ham, Nat.totient_mul hcop]
      have htot_pk : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk
      have hp_ratio : ((p ^ k : ℕ) : ℝ) / ((p ^ k).totient : ℝ) = 1 + 1 / ((p - 1 : ℕ) : ℝ) := by
        rw [htot_pk]
        have hp2 : 2 ≤ p := hp.two_le
        have hpm1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
        have hpk1 : (p ^ k : ℕ) = p ^ (k - 1) * p := by
          conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
        have hpk_pos : (0 : ℝ) < ((p ^ (k - 1) : ℕ) : ℝ) := by positivity
        have hp_eq : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
          have : p = (p - 1) + 1 := by omega
          exact_mod_cast this
        rw [hpk1]
        push_cast
        rw [hp_eq]
        field_simp
      have hlhs : (a : ℝ) / (a.totient : ℝ) =
          (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := by
        rw [htot_a, ham]
        push_cast
        have : ((p ^ k : ℕ) : ℝ) * (m : ℝ) / (((p ^ k).totient : ℝ) * (m.totient : ℝ)) =
            (((p ^ k : ℕ) : ℝ) / ((p ^ k).totient : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := by
          ring
        rw [← hp_ratio]
        simpa [Nat.cast_pow] using this
      -- Disjoint subsets of a.divisors: m.divisors and m.divisors.image (p * ·)
      let S₁ := m.divisors
      let S₂ := m.divisors.image (fun d => p * d)
      have hsub1 : S₁ ⊆ a.divisors := by
        intro d hd
        exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) ⟨p ^ k, by rw [mul_comm]; exact ham⟩, by omega⟩
      have hsub2 : S₂ ⊆ a.divisors := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hpk' : p ∣ p ^ k := dvd_pow_self p (by omega)
        exact Nat.mem_divisors.mpr ⟨by rw [ham]; exact mul_dvd_mul hpk' hdm, by omega⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
        have hpx : p * d ∣ m := Nat.dvd_of_mem_divisors hx1
        exact hndvd (dvd_trans (dvd_mul_right p d) hpx)
      have hsum2 : ∑ x ∈ S₂, (1 : ℝ) / (x.totient : ℝ) =
          (1 / ((p - 1 : ℕ) : ℝ)) * ∑ d ∈ m.divisors, (1 : ℝ) / (d.totient : ℝ) := by
        rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp.pos hxy), Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr fun hpd => hndvd (dvd_trans hpd hdm)
        rw [Nat.totient_mul hcop_pd, Nat.totient_prime hp]
        push_cast
        ring
      have hsum_union : (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ∑ d ∈ m.divisors, (1 : ℝ) / (d.totient : ℝ) =
          ∑ x ∈ S₁ ∪ S₂, (1 : ℝ) / (x.totient : ℝ) := by
        rw [Finset.sum_union hdisj, hsum2]
        ring
      have hsum_le : ∑ x ∈ S₁ ∪ S₂, (1 : ℝ) / (x.totient : ℝ) ≤
          ∑ d ∈ a.divisors, (1 : ℝ) / (d.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub1 hsub2) (fun _ _ _ => by positivity)
      have hpos_fac : (0 : ℝ) ≤ 1 + 1 / ((p - 1 : ℕ) : ℝ) := by positivity
      calc (a : ℝ) / (a.totient : ℝ)
          = (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := hlhs
        _ ≤ (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ∑ d ∈ m.divisors, (1 : ℝ) / (d.totient : ℝ) :=
            mul_le_mul_of_nonneg_left ihm hpos_fac
        _ = ∑ x ∈ S₁ ∪ S₂, (1 : ℝ) / (x.totient : ℝ) := hsum_union
        _ ≤ ∑ d ∈ a.divisors, (1 : ℝ) / (d.totient : ℝ) := hsum_le


private lemma sum_inv_d_totient_le (B : ℕ) :
    ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 4 := by
  by_cases hB : B = 0
  · subst hB; simp
  · have hsplit : Finset.Icc 1 B = insert 1 (Finset.Ioc 1 B) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : (1 : ℕ) ∉ Finset.Ioc 1 B := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hterm : ∀ d ∈ Finset.Ioc 1 B,
        (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
          3 * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) := by
      intro d hd
      have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hd1 : 1 ≤ d := by omega
      have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
      have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have hsq : (d : ℝ) ≤ 2 * (d.totient : ℝ) ^ 2 := by exact_mod_cast two_mul_totient_sq_ge d hd1
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have hs_le : Real.sqrt (d : ℝ) ≤ Real.sqrt 2 * (d.totient : ℝ) := by
        have h1 : Real.sqrt (d : ℝ) ≤ Real.sqrt (2 * (d.totient : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq htot_pos.le] at h1
        exact h1
      have hsqrt2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hs_le3 : Real.sqrt (d : ℝ) ≤ (3 / 2 : ℝ) * (d.totient : ℝ) :=
        hs_le.trans (mul_le_mul_of_nonneg_right hsqrt2 htot_pos.le)
      have hstep1 : (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ (3 / 2 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos hd0 htot_pos) (mul_pos hd0 (Real.sqrt_pos.mpr hd0))]
        nlinarith
      have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
      have hsd1 : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hdm1
      have hsd_le : Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hdiff : Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 1) =
          1 / (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) := by
        rw [eq_div_iff (by linarith)]
        have hsq1 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
        have hsq2 : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hdm1.le
        nlinarith
      have hstep2 : (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
          2 * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) := by
        have hrhs : 1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ) =
            (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 1)) / (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (d : ℝ)) := by
          field_simp
        rw [hrhs, hdiff]
        have hden_pos : 0 < (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) *
            (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (d : ℝ)) := by positivity
        have hrew : 2 * (1 / (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) /
            (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (d : ℝ))) =
            2 / ((Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) *
              (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (d : ℝ))) := by field_simp
        rw [hrew, div_le_div_iff₀ (mul_pos hd0 hsd) hden_pos]
        have hprod1 : (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) * Real.sqrt ((d : ℝ) - 1) ≤
            2 * (d : ℝ) := by
          have hsq1 : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
          nlinarith
        nlinarith
      have hcomb : (3 / 2 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) =
          (3 / 2 : ℝ) * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by ring
      linarith
    have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ Finset.Ioc 1 n, (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) =
          1 - 1 / Real.sqrt (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ r ihr =>
        rcases Nat.eq_or_lt_of_le hn with h1 | hlt
        · rw [← h1]; simp
        · have hr1 : 1 ≤ r := Nat.le_of_lt_succ hlt
          have hIoc : Finset.Ioc 1 (r + 1) = insert (r + 1) (Finset.Ioc 1 r) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnotmem' : r + 1 ∉ Finset.Ioc 1 r := by simp
          rw [hIoc, Finset.sum_insert hnotmem', ihr hr1]
          push_cast
          ring
    have htail : ∑ d ∈ Finset.Ioc 1 B, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 3 := by
      calc ∑ d ∈ Finset.Ioc 1 B, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
          ≤ ∑ d ∈ Finset.Ioc 1 B, 3 * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 3 * ∑ d ∈ Finset.Ioc 1 B, (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = 3 * (1 - 1 / Real.sqrt (B : ℝ)) := by rw [htele B (by omega)]
        _ ≤ 3 := by
            have : (0 : ℝ) ≤ 1 / Real.sqrt (B : ℝ) := by positivity
            linarith
    norm_num at htail ⊢
    linarith


private lemma harm (a b : ℕ) (h : a < b) :
    ∑ m ∈ Ioc a b, (1:ℝ)/m ≤ 1 + log (b:ℝ) - log ((a:ℝ)+1) := by
  induction b, h using Nat.le_induction with
  | base =>
    rw [show Ioc a (a+1) = {a+1} by ext i;simp,sum_singleton]
    push_cast
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (show (1:ℝ) ≤ (a:ℝ)+1 by simp)]
  | succ b hb ih =>
    have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hl := log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ)/(b+1))
    rw [log_div hb'.ne' (by positivity),show (b:ℝ)/(b+1) = 1-1/(b+1) by field_simp;ring] at hl
    rw [show Ioc a (b+1) = insert (b+1) (Ioc a b) by ext i;simp;omega,
      sum_insert (by simp)]
    push_cast
    linarith

private lemma harmonic (A B d : ℕ) (hA : 1 ≤ A) (hab : A ≤ B) (hd : 1 ≤ d) :
    ∑ m ∈ Ioc (A/d) (B/d), (1:ℝ)/m ≤ 1 + log ((B:ℝ)/A) := by
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  by_cases hh : A/d < B/d
  · refine (harm _ _ hh).trans ?_
    have hb : 0 < ((B/d:ℕ):ℝ) := by exact_mod_cast (Nat.zero_le _ |>.trans_lt hh)
    rw [add_sub_assoc,← log_div hb.ne' (by positivity)]
    apply add_le_add_right
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) ha]
    have hu : (A:ℝ) ≤ (((A/d:ℕ):ℝ)+1)*d := by
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (A/d))).le
    have hv : ((B/d:ℕ):ℝ)*d ≤ B := by exact_mod_cast Nat.div_mul_le_self B d
    linarith only [mul_le_mul_of_nonneg_left hu hb.le,
      mul_le_mul_of_nonneg_right hv (show 0 ≤ ((A/d:ℕ):ℝ)+1 by positivity)]
  · rw [Ioc_eq_empty (by omega),sum_empty]
    have hl := Real.log_nonneg ((one_le_div ha).mpr (by exact_mod_cast hab : (A:ℝ) ≤ B))
    linarith
private lemma main_bound (A B : ℕ) (hA : 1 ≤ A) (hab : A ≤ B) :
    ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / (a.totient : ℝ) ≤ 4 * (1 + log ((B:ℝ)/A)) := by
  have hstep1 : ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / (a.totient : ℝ) ≤
      ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (1 : ℝ) / ((a : ℝ) * (d.totient : ℝ)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hrat := ratio_le_divisor_sum a ha1
    have hmul := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ 1 / ((a : ℝ)) by positivity)
    rw [Finset.mul_sum] at hmul
    have hlhs : (1 : ℝ) / (a.totient : ℝ) = (1 / ((a : ℝ))) * ((a : ℝ) / (a.totient : ℝ)) := by
      field_simp
    rw [hlhs]
    refine hmul.trans_eq (Finset.sum_congr rfl fun d _ => by ring)
  have hswap : ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (1 : ℝ) / ((a : ℝ) * (d.totient : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 B, (1 / (d.totient : ℝ)) *
        ((1 / ((d : ℝ))) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((m : ℝ))) := by
    -- Rewrite LHS as sum over pairs (a, d) and inject into sum over (d, m) with a = d * m
    have h1 : ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (1 : ℝ) / ((a : ℝ) * (d.totient : ℝ)) =
        ∑ d ∈ Finset.Icc 1 B, ∑ a ∈ (Finset.Ioc A B).filter (fun a => d ∣ a),
          (1 : ℝ) / ((a : ℝ) * (d.totient : ℝ)) := by
      trans (∑ a ∈ Finset.Ioc A B, ∑ d ∈ (Finset.Icc 1 B).filter (fun d => d ∣ a),
          (1 : ℝ) / ((a : ℝ) * (d.totient : ℝ)))
      · refine Finset.sum_congr rfl fun a ha => ?_
        have haB : a ≤ B := (Finset.mem_Ioc.mp ha).2
        have ha0 : a ≠ 0 := by have := (Finset.mem_Ioc.mp ha).1; omega
        have heq : a.divisors = (Finset.Icc 1 B).filter (fun d => d ∣ a) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hda, _⟩
            have hd0 : 1 ≤ d := Nat.pos_of_dvd_of_pos hda (Nat.pos_of_ne_zero ha0)
            have hda_le : d ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hda
            exact ⟨⟨hd0, hda_le.trans haB⟩, hda⟩
          · rintro ⟨_, hda⟩
            exact ⟨hda, ha0⟩
        rw [heq]
      · simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
    rw [h1]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hbi : (Finset.Ioc A B).filter (fun a => d ∣ a) =
        (Finset.Ioc (A / d) (B / d)).image (fun m => d * m) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hAa, haB⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · exact (Nat.div_lt_iff_lt_mul hd1).mpr (by rw [mul_comm]; exact hAa)
        · exact (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact haB)
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨m, rfl⟩⟩
        · have := (Nat.div_lt_iff_lt_mul hd1).mp hm1
          rw [mul_comm] at this
          exact this
        · have := (Nat.le_div_iff_mul_le hd1).mp hm2
          rw [mul_comm] at this
          exact this
    rw [hbi, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd1 hxy)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
    push_cast
    ring
  calc ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / (a.totient : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 B, (1 / (d.totient : ℝ)) *
          ((1 / ((d : ℝ))) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((m : ℝ))) :=
        hstep1.trans hswap
    _ ≤ (1+log ((B:ℝ)/A)) * ∑ d ∈ Icc 1 B, (1:ℝ)/((d:ℝ)*d.totient) := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hh := harmonic A B d hA hab (mem_Icc.mp hd).1
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity :
        0 ≤ 1/(d:ℝ))) (by positivity : 0 ≤ 1/(d.totient:ℝ))).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [mul_comm 4]
      have ha : 0 < (A:ℝ) := by exact_mod_cast hA
      have hl := log_nonneg ((one_le_div ha).mpr (by exact_mod_cast hab : (A:ℝ) ≤ B))
      exact mul_le_mul_of_nonneg_left (sum_inv_d_totient_le B) (by linarith)


def hits (N d : ℕ) := (((Ico 2 N).filter (fun n => (N-n).Prime)).filter (fun n => d ∣ n))
def disc (N d : ℕ) (X : ℝ) :=
  ((hits N d).card:ℝ) - if d.Coprime N then X/(d.totient:ℝ) else 0

lemma sparse (N d : ℕ) (X : ℝ) (h : ¬d.Coprime N) : |disc N d X| ≤ 1 := by
  have key (n : ℕ) (hn : n ∈ hits N d) : N-n = d.gcd N ∧ n < N := by
    simp only [hits,mem_filter,mem_Ico] at hn
    have hd := Nat.dvd_sub (Nat.gcd_dvd_right d N) ((Nat.gcd_dvd_left d N).trans hn.2)
    exact ⟨((hn.1.2.eq_one_or_self_of_dvd _ hd).resolve_left h).symm,hn.1.1.2⟩
  have hh : (hits N d).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha₁,ha₂⟩ := key a ha
    obtain ⟨hb₁,hb₂⟩ := key b hb
    omega
  rw [disc,ite_eq_right h,sub_zero,abs_of_nonneg (by positivity)]
  exact_mod_cast hh

def edge (N d : ℕ) := (1-2*log (d:ℝ)/log (N:ℝ))^2

lemma mono (N d e : ℕ) (hN : 4 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e) (he : e^2 ≤ N) :
    edge N e ≤ edge N d := by
  have hn := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq : 0 < (e:ℝ) := by exact_mod_cast hd.trans hde
  have ht := log_le_log (by positivity : (0:ℝ) < (e:ℝ)^2)
    (show (e:ℝ)^2 ≤ (N:ℝ) by exact_mod_cast he)
  rw [log_pow] at ht
  push_cast at ht
  exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn).mpr ht))
    (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_le_log hp (by exact_mod_cast hde : (d:ℝ) ≤ e))
        (by norm_num)) hn.le) _) 2

def item (N : ℕ) (X : ℝ) (F : ℕ → ℝ) (d : ℕ) :=
  (ArithmeticFunction.moebius d : ℝ) * F d * disc N d X

lemma entry (N d : ℕ) (X : ℝ) (F : ℕ → ℝ) (hf : |F d| ≤ edge N d) :
    |item N X F d| ≤ edge N d * |disc N d X| := by
  have hm : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 :=
    by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  rw [item,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hm).trans hf)
    (abs_nonneg _)

lemma finish (N D R : ℕ) (hN : 4 ≤ N) (hd : 1 ≤ D) (hr : D ≤ R) (hs : R^2 ≤ N)
    (X B : ℝ) (hb : 0 ≤ B)
    (hu : ∀ d ∈ Ioc D R, d.Coprime N → (d.totient:ℝ)*|disc N d X| ≤ B)
    (F : ℕ → ℝ) (hf : ∀ d ∈ Icc 1 R, |F d| ≤ edge N d) :
    |∑ d ∈ Icc 1 R, item N X F d| ≤
      (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime N), |disc N d X|) +
      R + 4 * B * (1+log ((R:ℝ)/D)) * edge N D := by
  have small (d : ℕ) (h : d ∈ Icc 1 R) : |item N X F d| ≤ |disc N d X| := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    have ht := mono N 1 d hN le_rfl h₁ ((Nat.pow_le_pow_left h₂ 2).trans hs)
    have he : edge N 1 = 1 := by simp [edge]
    exact (entry N d X F (hf d h)).trans (mul_le_of_le_one_left (abs_nonneg _) (ht.trans_eq he))
  have first : (∑ d ∈ Icc 1 D, |item N X F d|) ≤
      (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime N), |disc N d X|) + (D:ℝ) := by
    rw [sum_filter,show (D:ℝ) = ∑ _d ∈ Icc 1 D, (1:ℝ) by simp,← sum_add_distrib]
    refine sum_le_sum fun d h => ?_
    have hh := small d (Icc_subset_Icc le_rfl hr h)
    split_ifs with he
    · linarith
    · simpa using hh.trans (sparse N d X he)
  have hp : 0 ≤ edge N D := sq_nonneg _
  have last : (∑ d ∈ Ioc D R, |item N X F d|) ≤
      (R:ℝ)-D + (edge N D*B)*(4*(1+log ((R:ℝ)/D))) := by
    refine le_trans (b:=∑ d ∈ Ioc D R, ((1:ℝ)+edge N D*B*(1/(d.totient:ℝ)))) ?_ ?_
    · refine sum_le_sum fun d h => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
      have h₃ : d ∈ Icc 1 R := mem_Icc.mpr ⟨by omega,h₂⟩
      by_cases he : d.Coprime N
      · have ht := mono N D d hN hd h₁.le ((Nat.pow_le_pow_left h₂ 2).trans hs)
        have ht' : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
        have hw := (le_div_iff₀' ht').mpr (hu d h he)
        refine (entry N d X F (hf d h₃)).trans ?_
        refine (mul_le_mul ht hw (abs_nonneg _) hp).trans ?_
        rw [show edge N D * (B / (d.totient:ℝ)) = edge N D * B * (1 / (d.totient:ℝ)) by ring]
        exact le_add_of_nonneg_left zero_le_one
      · exact ((small d h₃).trans (sparse N d X he)).trans (le_add_of_nonneg_right (by positivity))
    · rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one,
        Nat.cast_sub hr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (main_bound D R hd hr) (by positivity))
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [show Icc 1 R = Icc 1 D ∪ Ioc D R by ext i;simp;omega,
    sum_union (by rw [disjoint_left];simp only [mem_Icc,mem_Ioc];intros;omega)]
  linarith only [first,last]

end RoughEdge
end

theorem Conjectures.Goldbach.RoughQuadraticEdgeDiscrepancy : (by
  classical
  exact
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let U := fun (N d : ℕ) (X : ℝ) =>
      ((((I N).filter (fun n => d ∣ n)).card : ℝ) -
        if d.Coprime N then X / (d.totient:ℝ) else 0)
    (∀ D R : ℕ, 1 ≤ D → D ≤ R →
      (∑ d ∈ Finset.Ioc D R, 1 / (d.totient:ℝ)) ≤
        4 * (1 + Real.log ((R:ℝ)/D))) ∧
    (∀ N D R : ℕ, 4 ≤ N → 1 ≤ D → D ≤ R → R^2 ≤ N →
      ∀ X B : ℝ, 0 ≤ B →
      (∀ d ∈ Finset.Ioc D R, d.Coprime N → (d.totient:ℝ)*|U N d X| ≤ B) →
      ∀ F : ℕ → ℝ, (∀ d ∈ Finset.Icc 1 R,
        |F d| ≤ (1-2*Real.log (d:ℝ)/Real.log (N:ℝ))^2) →
      |∑ d ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius d : ℝ) * F d * U N d X| ≤
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), |U N d X|) +
        R + 4 * B * (1 + Real.log ((R:ℝ)/D)) *
          (1-2*Real.log (D:ℝ)/Real.log (N:ℝ))^2)) := by
  classical
  exact ⟨RoughEdge.main_bound, RoughEdge.finish⟩
