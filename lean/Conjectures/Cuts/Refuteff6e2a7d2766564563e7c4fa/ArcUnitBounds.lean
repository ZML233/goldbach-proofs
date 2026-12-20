import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcUnitBasic

/-! The prime divisors removed above K^500 contribute at most 2 / K^499
to the loss of the unnormalized Euler product. -/

namespace GN06.Arc

open Finset GN06.ColumnGraph GN06.ColumnGraph.Concrete
noncomputable section

variable {M K d j p : ℕ}

/-- Prime factors of d not present in the sieve or in M. -/
def omitted (M K d : ℕ) : Finset ℕ := extra M d \ common M K d

theorem common_subset_extra (hd : 0 < d) : common M K d ⊆ extra M d := by
  intro p hp
  obtain ⟨hp,hdp⟩ := mem_filter.mp hp
  obtain ⟨_,hp,hm⟩ := mem_primes.mp hp
  exact mem_extra.mpr ⟨hp,hdp,hd.ne',hm⟩

theorem omitted_spec (hp : p ∈ omitted M K d) :
    p.Prime ∧ ¬p ∣ M ∧ K^500 < p := by
  obtain ⟨he, hc⟩ := mem_sdiff.mp hp
  obtain ⟨hpr, hd, _, hm⟩ := mem_extra.mp he
  refine ⟨hpr, hm, lt_of_not_ge fun h => hc ?_⟩
  exact mem_filter.mpr ⟨mem_primes.mpr ⟨h,hpr,hm⟩,hd⟩

theorem omitted_card (hd : 0 < d) (hdK : d ≤ 2^(2*K)) :
    (omitted M K d).card ≤ 2*K := by
  have hsub : omitted M K d ⊆ d.primeFactors := by
    intro p hp
    exact (mem_filter.mp (mem_sdiff.mp hp).1).1
  refine (card_le_card hsub).trans ?_
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^d.primeFactors.card = ∏ _ ∈ d.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p :=
      prod_le_prod fun _ h => (Nat.prime_of_mem_primeFactors h).two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
    _ ≤ _ := hdK

theorem omitted_recip (hK : 2^160 ≤ K) (hp : p ∈ omitted M K d) :
    1 / (p : ℝ) ≤ 1 / (K : ℝ)^500 := by
  have hk : 0 < K := lt_of_lt_of_le (by decide) hK
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (omitted_spec hp).2.2.le)

theorem omitted_sum (hd : 0 < d) (hK : 2^160 ≤ K) (hdK : d ≤ 2^(2*K)) :
    ∑ p ∈ omitted M K d, 1 / (p : ℝ) ≤ 2 / (K : ℝ)^499 := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le (by decide) hK).ne'
  have hsize : ((omitted M K d).card : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast omitted_card (M := M) hd hdK
  calc
    _ ≤ ∑ _ ∈ omitted M K d, 1 / (K : ℝ)^500 :=
      sum_le_sum fun _ hp => omitted_recip hK hp
    _ = (omitted M K d).card * (1 / (K : ℝ)^500) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (K : ℝ) * (1 / (K : ℝ)^500) := mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = 2 / (K : ℝ)^499 := by
      rw [pow_succ (K : ℝ) 499]
      field_simp

private theorem factor_pos (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have hv : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hv)).mpr hv)

private theorem product_loss (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    1 - (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ ∑ p ∈ P, 1 / (p : ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    have hp' : ∀ q ∈ P, q.Prime := fun q h => hp q (mem_insert_of_mem h)
    have hprod : (∏ q ∈ P, (1 - 1 / (q : ℝ))) ≤ 1 :=
      prod_le_one₀ (fun q h => (factor_pos (hp' q h)).le)
        (fun q _ => sub_le_self _ (by positivity))
    rw [prod_insert hn, sum_insert hn, sub_mul, one_mul]
    have h := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 1 / (p : ℝ))
    linarith only [h, ih hp']

theorem omitted_product (hd : 0 < d) (hK : 2^160 ≤ K) (hdK : d ≤ 2^(2*K)) :
    let c := ∏ p ∈ omitted M K d, (1 - 1 / (p : ℝ))
    1 / 2 ≤ c ∧ c ≤ 1 ∧ 1 - c ≤ 2 / (K : ℝ)^499 := by
  have hp : ∀ p ∈ omitted M K d, p.Prime := fun _ h => (omitted_spec h).1
  have ha := (product_loss _ hp).trans (omitted_sum hd hK hdK)
  have hb : (4 : ℝ) ≤ K := by exact_mod_cast (le_trans (by decide : 4 ≤ (2:ℕ)^160) hK)
  have hc := hb.trans (le_self_pow₀ (le_trans (by norm_num : (1:ℝ) ≤ 4) hb)
    (by decide : 499 ≠ 0))
  have hsmall (x : ℝ) (hx : 4 ≤ x) : 2 / x ≤ 1 / 2 :=
    (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hx)).mpr (by linarith only [hx])
  have ht := hsmall _ hc
  refine ⟨?_, prod_le_one₀ (fun p h => (factor_pos (hp p h)).le)
    (fun _ _ => sub_le_self _ (by positivity)), ha⟩
  linarith only [ha, ht]

theorem common_normalization_eq (hd : 0 < d) :
    (∏ p ∈ common M K d, (1 - 1 / (p : ℝ))⁻¹) =
      (∏ p ∈ extra M d, (1 - 1 / (p : ℝ))⁻¹) *
      (∏ p ∈ omitted M K d, (1 - 1 / (p : ℝ))) := by
  have hpos : 0 < ∏ p ∈ omitted M K d, (1 - 1 / (p : ℝ)) :=
    prod_pos fun _ hp => factor_pos (omitted_spec hp).1
  have hsplit : (∏ p ∈ omitted M K d, (1 - 1 / (p : ℝ))⁻¹) *
      (∏ p ∈ common M K d, (1 - 1 / (p : ℝ))⁻¹) =
      ∏ p ∈ extra M d, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_sdiff (common_subset_extra hd)
  rw [prod_inv_distrib] at hsplit
  rw [← hsplit, mul_comm _ (∏ p ∈ common M K d, (1 - 1 / (p : ℝ))⁻¹),
    mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

theorem extra_normalization (hd : 0 < d) (hj : 5 ≤ j) (hK : 2^160 ≤ K)
    (hdK : d ≤ 2^(2*K))
    (hp : ∀ p ∈ primes M K, 2^j ≤ p ∧ p < 2^(1024*j)) :
    0 ≤ (∏ p ∈ extra M d, (1 - 1 / (p : ℝ))⁻¹) ∧
      (∏ p ∈ extra M d, (1 - 1 / (p : ℝ))⁻¹) ≤ (2 : ℝ)^161 := by
  have hn : 0 ≤ ∏ p ∈ extra M d, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun _ h => (inv_pos.mpr (factor_pos (mem_extra.mp h).1)).le
  have hq : ∀ p ∈ common M K d, p.Prime ∧ 2^j ≤ p ∧ p < 2^(1024*j) := by
    intro p h
    have hv := (mem_filter.mp h).1
    exact ⟨(mem_primes.mp hv).2.1, hp p hv⟩
  have ht := (PrimeWeights.normalization hj hq).2
  rw [common_normalization_eq hd] at ht
  have hmul := (mul_le_mul_of_nonneg_left (omitted_product (M := M) hd hK hdK).1 hn).trans ht
  refine ⟨hn, ?_⟩
  rw [pow_succ (2 : ℝ) 160]
  linarith only [hmul]

theorem unitWeight_le (hM : 0 < M) (hd : 0 < d) (hj : 5 ≤ j) (hK : 2^160 ≤ K)
    (hdK : d ≤ 2^(2*K)) (hp : ∀ p ∈ primes M K, 2^j ≤ p ∧ p < 2^(1024*j))
    (n : ℕ) :
    (M.totient : ℝ) / M * unitWeight (M * d) n ≤ (2 : ℝ)^161 := by
  unfold unitWeight
  split
  · rw [extra_factor hM hd]
    exact (extra_normalization hd hj hK hdK hp).2
  · rw [mul_zero]
    positivity

end
end GN06.Arc
