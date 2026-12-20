import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Weighted
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Scalar

/- The seed construction is adapted from
   PortWangSieveS1BaseCountLowerPremise/Sieve.lean and
   WeakChenLi2026S2SieveLower/Certificates.lean
   (Goldbach-Proofs contributors, Apache-2.0).
   We allow an additional, arbitrarily small, exponent cap. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Dyadic2k.RI
open private FIGold.upper_brun_weights from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights

theorem small_seed {e z : ℝ} (he : 0 < e) (hz : 0 < z) :
    ∃ η : ℝ, 0 < η ∧ η < min z (1/10^10) ∧
      ∀ᶠ N : ℕ in atTop, ∃ aL aU, SeedPair η e N aL aU := by
  obtain ⟨M,hM,hsmall⟩ := FIGold.upper_brun_weights e he
  let b := min z (1/10^10)
  let η := (b/2) / (M:ℝ)
  have hb : 0 < b := lt_min hz (by norm_num)
  have hb' : b ≤ 1/10^10 := min_le_right _ _
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < b :=
    (div_le_self (by positivity : 0 ≤ b/2) hm').trans_lt (by linarith)
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [(floor_power_tendsto hη).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hcut hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hbudget : ⌊(N:ℝ)^η⌋₊ ^ M ≤ smallLevel N := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    calc
      _ ≤ ((N:ℝ)^η)^M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = (N:ℝ)^(b/2) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        unfold η
        rw [div_mul_cancel₀ _ hm.ne']
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [hb'])
  have hp : primeSet η N ⊆ oddPrimesUpTo ⌊(N:ℝ)^η⌋₊ := filter_subset _ _
  obtain ⟨aL,aU,hs,hb,hpr,hpt,hL,hU,hV,hLU⟩ := hsmall _ _ hcut hbudget _ hp
  refine ⟨aL,aU,⟨fun n hn => (hs n hn).1,fun n => (hb n).1,?_⟩,
    ⟨fun n hn => (hs n hn).2,fun n => (hb n).2,?_⟩,hpt,hL,hU,hV,hLU⟩
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).1)
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).2)

variable {X : ℕ → Finset ℕ} {T : ℕ → ℕ → ℝ} {a b : Weight}
  {k η z θ : ℝ} {N : ℕ}

theorem lower_ready (hz : 0 < z) (ht : z < θ) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ m ≠ 0,
      divisorSum (tail N η z θ false) m ≤ sieveSetIndicator (band η z N) m := by
  filter_upwards [cut_level hz.le zero_lt_one (by simpa using ht : z*1 < θ),
    (floor_power_tendsto (hz.trans ht)).eventually_ge_atTop 2] with N hcut h2 η m hm
  rw [div_one, Real.rpow_one] at hcut
  have hD (p) (hp : p ∈ band η z N) : p < ⌊(N:ℝ)^θ⌋₊ :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)
  exact (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) hD h2).1

theorem sieve_nonneg (P : Finset ℕ) (m : ℕ) : 0 ≤ sieveSetIndicator P m := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem sieve_sub {P Q : Finset ℕ} (h : P ⊆ Q) (m : ℕ) :
    sieveSetIndicator Q m ≤ sieveSetIndicator P m := by
  unfold sieveSetIndicator
  split
  · rename_i hq
    rw [ite_eq_left (show ∀ p ∈ P, ¬p ∣ m from fun p hp => hq p (h hp))]
  split <;> norm_num

theorem sieve_split (hN : 1 ≤ N) (hη : η ≤ z) (m : ℕ) :
    sieveSetIndicator (primeSet z N) m =
      sieveSetIndicator (primeSet η N) m * sieveSetIndicator (band η z N) m := by
  have hi : (∀ p ∈ primeSet z N, ¬p ∣ m) ↔
      (∀ p ∈ primeSet η N, ¬p ∣ m) ∧ (∀ p ∈ band η z N, ¬p ∣ m) := by
    rw [← band_union hN hη]
    exact Finset.forall_mem_union
  unfold sieveSetIndicator
  by_cases ha : ∀ p ∈ primeSet η N, ¬p ∣ m
  · rw [ite_eq_left ha,one_mul]
    exact if_congr (hi.trans (and_iff_right ha)) rfl rfl
  rw [ite_eq_right ha,zero_mul,ite_eq_right (fun h => ha (hi.mp h).1)]

theorem upper_compare (hN : 1 ≤ N) (hη : η ≤ z) (hz : z ≤ 7/100)
    (hT : ∀ p ∈ X N, p < N ∧ 0 ≤ T N (N-p)) (hs : SeedPair η k N a b)
    (ht : ∀ m ≠ 0, sieveSetIndicator (band η z N) m ≤ divisorSum (tail N η z θ true) m) :
    sifted X T N ≤ weighted X T N b (tail N η z θ true) := by
  apply sum_le_sum
  intro p hp
  obtain ⟨hn,htp⟩ := hT p hp
  have hm := Nat.sub_ne_zero_of_lt hn
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.log_natCast_nonneg _) htp)
  refine le_trans (sieve_sub (primeSet_mono hN hz) _) ?_
  rw [sieve_split hN hη]
  exact mul_le_mul (hs.pointwise _ hm).2 (ht _ hm) (sieve_nonneg _ _)
    ((sieve_nonneg _ _).trans (hs.pointwise _ hm).2)

def corr (N : ℕ) (η : ℝ) : Weight := tail N η (6/1000) (25/1000) true

theorem lower_compare (hN : 1 ≤ N) (hη : η ≤ 7/100)
    (hT : ∀ p ∈ X N, p < N ∧ 0 ≤ T N (N-p)) (hs : SeedPair η k N a b)
    (ht : ∀ m ≠ 0, divisorSum (tail N η (7/100) θ false) m ≤ sieveSetIndicator (band η (7/100) N) m)
    (hc : ∀ m ≠ 0, sieveSetIndicator (band η (6/1000) N) m ≤ divisorSum (corr N η) m) :
    weighted X T N b (tail N η (7/100) θ false) -
      (weighted X T N b (corr N η) - weighted X T N a (corr N η)) ≤ sifted X T N := by
  unfold weighted sifted
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hn,htp⟩ := hT p hp
  have hm := Nat.sub_ne_zero_of_lt hn
  rw [← mul_sub,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.log_natCast_nonneg _) htp)
  rw [sieve_split hN hη]
  have hsub : band η (6/1000) N ⊆ band η (7/100) N :=
    sdiff_subset_sdiff (primeSet_mono hN (by norm_num)) (Subset.refl _)
  exact lower_product (hs.pointwise _ hm).1 (hs.pointwise _ hm).2 (sieve_nonneg _ _)
    (ht _ hm) ((sieve_sub hsub _).trans (hc _ hm)) (sieve_nonneg _ _)

end L2cCurve
end
