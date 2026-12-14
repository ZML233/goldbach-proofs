import QuarterGrowing

/- Signed deficit in units of the canonical sifted model. -/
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


noncomputable def netLoss (S : BoundingSieve) (N D : ℕ) : ℝ :=
  let w := lowerRosserWeight S.prodPrimes D
  ∑ d ∈ S.prodPrimes.divisors, (loss w d * canonical S d - loss w d * row S N d)

def NetBound (S : BoundingSieve) (N D : ℕ) : Prop :=
  netLoss S N D ≤ 0.0715 * canonical S 1

theorem net_of_excess (S : BoundingSieve) (N D : ℕ) (T : Finset ℕ) (P Z : ℕ → ℝ)
    (ε : ℝ) (hid : netLoss S N D = ∑ q ∈ T, (P q + Z q))
    (hp : ∑ q ∈ T, |P q| ≤ ε * canonical S 1)
    (hz : ∑ q ∈ T, Z q ≤ (0.0715 - ε) * canonical S 1) : NetBound S N D := by
  unfold NetBound
  rw [hid, sum_add_distrib]
  have h : ∑ q ∈ T, P q ≤ ε * canonical S 1 :=
    (sum_le_sum fun _ _ => le_abs_self _).trans hp
  linarith only [h,hz]

noncomputable def netFactor : ℝ :=
  0.9285 * (1/2) * (5 * Real.exp (-Real.eulerMascheroniConstant))

theorem net_gap (S : BoundingSieve) (N D : ℕ) (hs : ∀ n ∈ S.support, n ≤ N)
    (_hd : ∀ p ∈ S.prodPrimes.primeFactors, p < D) (ha : NetBound S N D) :
    let w := lowerRosserWeight S.prodPrimes D
    0.9285 * canonical S 1 - S.totalMass * S.mainSum w ≤ gap S w := by
  intro w
  have h : (∑ d ∈ S.prodPrimes.divisors,
      (loss w d * canonical S d - loss w d * row S N d)) ≤ 0.0715 * canonical S 1 := ha
  rw [sum_sub_distrib,model_sum S w _ (canonical_sums S),← exchange S N w hs] at h
  linarith only [h]

theorem finite_net (N : ℕ) (hN : 6 ≤ N) (he : Even N) (D : ℕ)
    (hd : ∀ p ∈ (GoldbachRoughFifth.primorial N).primeFactors, p < D)
    (ha : NetBound (centralSieve N he) N D) :
    0.9285 * (centralSieve N he).totalMass * sieveDensity N -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ GoldbachRoughFifth.primorial N), |(centralSieve N he).rem d|) ≤
      (centralSieve N he).siftedSum := by
  let S := centralSieve N he
  let P := GoldbachRoughFifth.primorial N
  let w := lowerRosserWeight P D
  have hs : ∀ n ∈ S.support, n ≤ N := by
    intro n hn
    obtain ⟨p,_,rfl⟩ := mem_image.mp hn
    exact Nat.sub_le .. 
  have hgap := net_gap S N D hs hd ha
  have hb1 : canonical S 1 = S.totalMass * sieveDensity N := central_one N he
  have hfinite := retain (S := S) D w (lowerRosserWeight_hasLowerLevelSupport P D)
  change 0.9285 * canonical S 1 - S.totalMass * S.mainSum w ≤ gap S w at hgap
  have hsub : P.divisors.filter (fun d => d < D) ⊆ (Icc 1 D).filter (fun d => d ∣ P) := by
    intro d hd
    obtain ⟨hdv,hlt⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv,hlt.le⟩,
      Nat.dvd_of_mem_divisors hdv⟩
  have herr : lowerErrSum S D w ≤
      ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P), |S.rem d| := by
    calc
      _ ≤ ∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d| :=
        sum_le_sum fun d _ => mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one P D d)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  change 0.9285 * S.totalMass * sieveDensity N -
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P), |S.rem d|) ≤ S.siftedSum
  linarith only [herr,hfinite,hb1,hgap]

theorem count_net (s : ℝ) (hs : 2 < s) (hs5 : s < 5/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      NetBound (centralSieve N he) N (levelFor s N) →
      (netFactor - ε) * model N ≤ ((hits N).card : ℝ) := by
  let σ : ℝ := (s/5 + 1/2) / 2
  have hσ : σ < 1/2 := by dsimp [σ]; linarith
  have hsσ : s/5 < σ := by dsimp [σ]; linarith
  let e := Real.exp (-Real.eulerMascheroniConstant)
  have hepos : 0 < e := Real.exp_pos _
  let k : ℝ := 0.9285
  have hk : k * (1/2 : ℝ) * (5*e) = netFactor := rfl
  obtain ⟨E, hE, hdist⟩ :=
    explicit_central_prime_distribution σ (by dsimp [σ]; linarith) hσ 2 (by norm_num)
  let lower := fun N : ℕ => k * (centralLength N / N) *
    (Real.log N * sieveDensity N / (2 * twinConstant * divisorCorrection N))
  let error := fun N : ℕ => (E / (2*twinConstant)) / Real.log N
  let F : Filter ℕ := atTop ⊓ 𝓟 {N : ℕ | Even N}
  have hlower : Tendsto lower F (𝓝 (netFactor)) := by
    rw [← hk]
    exact ((centralLength_ratio.mono_left inf_le_left).const_mul k).mul density_normalization
  have herr : Tendsto error F (𝓝 0) := by
    simpa only [error, div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.const_mul (E / (2*twinConstant))).comp
      ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left inf_le_left)
  have hfinal : ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      netFactor - ε < lower N - error N := by
    change ∀ᶠ N : ℕ in atTop, N ∈ ({n : ℕ | Even n} : Set ℕ) →
      netFactor - ε < lower N - error N
    refine (eventually_inf_principal (s := {n : ℕ | Even n})).mp ?_
    have h := hlower.sub herr
    rw [sub_zero] at h
    exact h.eventually_const_lt (by linarith only [hε])
  filter_upwards [hfinal, hdist, eventually_level_le (show 0 ≤ s by linarith) hsσ,
    cutoff_tendsto.eventually_ge_atTop 2, eventually_support_lt_level (show 1 ≤ s by linarith),
    eventually_ge_atTop 6] with N hf hd hlevel hcut hsupport hN he ha
  let Y := levelFor s N
  have hsieve := finite_net N hN he Y hsupport ha
  have hsum := hd Y (GoldbachRoughFifth.primorial N) hlevel (primorial_coprime N).symm
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hsum
  have hsum' : (∑ d ∈ (Icc 1 Y).filter (fun d => d ∣ GoldbachRoughFifth.primorial N),
        |(centralSieve N he).rem d|) ≤ E * N / (Real.log N)^2 := by
    simpa only [centralSieve_rem_bv hN he] using hsum
  have hweighted := (sub_le_sub_left hsum' _).trans
    (hsieve.trans (explicit_centralSieve_siftedSum_le_count N hN he))
  change k * centralLength N * sieveDensity N -
    E * N / (Real.log N)^2 ≤ ((hits N).card : ℝ) * Real.log N at hweighted
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 < twinConstant := twinConstant_pos
  have hD := one_le_divisorCorrection N
  have hDpos : 0 < divisorCorrection N := by linarith
  let M := model N * Real.log N
  have hm : M = 2 * twinConstant * divisorCorrection N * N / Real.log N := by
    dsimp [M, model]
    field_simp [hl.ne', hn.ne', hC.ne', hDpos.ne']
  have hmpos : 0 < M := by rw [hm]; positivity
  have hmL : M * lower N = k * centralLength N * sieveDensity N := by
    rw [hm]
    dsimp [lower]
    field_simp [hl.ne', hn.ne', hC.ne', hDpos.ne']
  have hmE : E * N / (Real.log N)^2 ≤ M * error N := by
    rw [hm]
    have hnonneg : 0 ≤ E * N / (Real.log N)^2 := by positivity
    calc
      _ ≤ (E * N / (Real.log N)^2) * divisorCorrection N := le_mul_of_one_le_right hnonneg hD
      _ = _ := by dsimp [error]; field_simp [hl.ne', hC.ne']
  apply (le_of_mul_le_mul_right ?_ hl)
  calc
    _ = M * (netFactor - ε) := by dsimp [M]; ring
    _ ≤ M * (lower N - error N) := mul_le_mul_of_nonneg_left (hf he).le hmpos.le
    _ ≤ k * centralLength N * sieveDensity N - E * N / (Real.log N)^2 := by
      rw [mul_sub, hmL]
      exact sub_le_sub_left hmE _
    _ ≤ _ := hweighted

theorem clean_net (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      NetBound (centralSieve N he) N (levelFor exponent N) →
      (2 * netFactor - ε) * theta N ≤ Signed.mass N := by
  filter_upwards [count_net exponent (by norm_num [exponent]) (by norm_num [exponent])
    (ε/3) (by positivity), Switch.negligible (ε/3) (by positivity)] with N h hb he ha
  have heq : Signed.mass N + (Switch.bad N).card = (hits N).card := by
    unfold Signed.mass
    exact_mod_cast card_filter_add_card_filter_not (s := hits N) (fun p => Squarefree (N-p))
  specialize h he ha
  unfold theta at *
  linarith only [h,hb,heq]
theorem net_mass :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      NetBound (QuarterFifth.centralSieve N he) N (levelFor exponent N) →
      2.60 * theta N ≤ Signed.mass N := by
  filter_upwards [clean_net 0.0005 (by norm_num)] with N h he ha
  have hn : 0 ≤ theta N := by
    have := twinConstant_pos
    have hD : 0 < divisorCorrection N := lt_of_lt_of_le zero_lt_one (one_le_divisorCorrection N)
    unfold theta model
    positivity
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hn) (h he ha)
  unfold netFactor
  linarith only [gamma_bound]

end Recovery
end QuarterFifth
#print axioms QuarterFifth.Recovery.net_mass
