import QuarterNet
namespace QuarterFifth
open Finset Filter OAI.LargePrimeGaps
open GoldbachRoughFifth hiding centralPrimes hits small_prime_not_dvd_target hits_eq_coprime
  progression centralSieve centralSieve_multSum centralSieve_siftedSum bvAPMass_central_eq
  centralSieve_rem_bv finite_lower_for_central explicit_central_prime_distribution
  explicit_centralSieve_siftedSum_le_count
open ExplicitRoughFifth hiding centralLength centralLength_ratio explicitConstant exists_parameter
  exp_cancel_sieveFactor count_lower
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open scoped Topology


namespace Recovery






noncomputable def blockLoss (S : BoundingSieve) (D : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ q ∈ S.prodPrimes.divisors.image Nat.minFac,
    -(∑ e ∈ T, firstSign D q e.primeFactors * S.rem e)

theorem block_exact (S : BoundingSieve) (N D : ℕ)
    (hs : ∀ n ∈ S.support, n ≤ N) (hD : 1 < D)
    (hd : ∀ p ∈ S.prodPrimes.primeFactors, p < D) :
    netLoss S N D = blockLoss S D S.prodPrimes.divisors := by
  have hf : ∀ d ∈ S.prodPrimes.divisors, Nat.minFac d ∈
      S.prodPrimes.divisors.image Nat.minFac := fun d h => mem_image_of_mem _ h
  unfold netLoss blockLoss
  dsimp only
  rw [← sum_fiberwise_of_maps_to hf]
  exact sum_congr rfl fun q _ => first_AP S N D q hs hD hd

theorem block_split (S : BoundingSieve) (D Y : ℕ) (T : Finset ℕ) :
    |blockLoss S D T - blockLoss S D (T.filter (fun e => ¬ e ≤ Y))| ≤
      ∑ e ∈ T with e ≤ Y, |S.rem e| := by
  unfold blockLoss
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (preliminary_cost (S.prodPrimes.divisors.image Nat.minFac)
    (T.filter (· ≤ Y)) D S.rem (fun _ _ => True))
  apply sum_le_sum
  intro q _
  rw [← sum_filter_add_sum_filter_not T (fun e => e ≤ Y)
    (fun e => firstSign D q e.primeFactors * S.rem e)]
  simp only [filter_true]
  rw [show ∀ x y : ℝ, -(x+y) - -y = -x from fun x y => by ring, abs_neg]

theorem block_BV :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      ∀ Y : ℕ, (Y:ℝ) ≤ (N:ℝ)^(0.499999994:ℝ) → ∀ D : ℕ,
      let S := QuarterFifth.centralSieve N he
      let T := S.prodPrimes.divisors
      |blockLoss S D T - blockLoss S D (T.filter (fun e => ¬ e ≤ Y))| ≤
        E * N / (Real.log N)^2 := by
  let b : ℝ := 0.499999994
  obtain ⟨E,hE,hd⟩ := QuarterFifth.explicit_central_prime_distribution b
    (by norm_num [b]) (by norm_num [b]) 2 (by norm_num)
  refine ⟨E,hE,?_⟩
  filter_upwards [hd,eventually_ge_atTop 6] with N hd hn he Y hy D
  let S := QuarterFifth.centralSieve N he
  have h := hd Y (GoldbachRoughFifth.primorial N) hy (primorial_coprime N).symm
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  have hsub : S.prodPrimes.divisors.filter (fun e => e ≤ Y) ⊆
      (Icc 1 Y).filter (fun e => e ∣ S.prodPrimes) := by
    intro e he'
    obtain ⟨h1,h2⟩ := mem_filter.mp he'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h1,h2⟩,Nat.dvd_of_mem_divisors h1⟩
  refine (block_split S D Y _).trans
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_)
  change (∑ d ∈ (Icc 1 Y).filter (fun d => d ∣ GoldbachRoughFifth.primorial N),
    |(QuarterFifth.centralSieve N he).rem d|) ≤ E * N / (Real.log N)^2
  simpa only [QuarterFifth.centralSieve_rem_bv hn he] using h

theorem switch_above (S : BoundingSieve) (N d L Y : ℕ)
    (hs : ∀ n ∈ S.support, n ≤ N) (hy : Y < d) (hl : L.Coprime d) :
    countAt S d L =
      ∑ m ∈ range (N/(Y+1)+1) with L.Coprime m ∧ d*m ∈ S.support, S.weights (d*m) := by
  rw [countAt_eq S N d L hs (by omega) hl]
  congr 1
  ext m
  simp only [mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,h,h'⟩
    refine ⟨(Nat.le_div_iff_mul_le (by omega : 0 < Y+1)).mpr ?_,h,h'⟩
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right m hy).trans (hs _ h')
  · rintro ⟨h,h'⟩
    exact ⟨h.trans (Nat.div_le_self _ _),h'⟩

end Recovery
end QuarterFifth
#print axioms QuarterFifth.Recovery.block_exact
#print axioms QuarterFifth.Recovery.block_BV
#print axioms QuarterFifth.Recovery.switch_above
