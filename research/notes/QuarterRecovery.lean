import QuarterSigned

/- Rosser remainder retained pointwise. Adapted from QuarterFifth and the
   upstream RoughFifthMass lower Moebius inequality (Apache-2.0). -/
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

noncomputable def gap (S : BoundingSieve) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ S.support, S.weights n *
    ((if Nat.gcd S.prodPrimes n = 1 then 1 else 0) -
      ∑ d ∈ (Nat.gcd S.prodPrimes n).divisors, w d)

theorem gap_nonneg (S : BoundingSieve) (w : ℕ → ℝ)
    (hw : IsLowerMoebiusOn S.prodPrimes w) : 0 ≤ gap S w :=
  sum_nonneg fun n _ => mul_nonneg (S.weights_nonneg n)
    (sub_nonneg.mpr (hw _ (Nat.gcd_dvd_left _ _)))

theorem exact_gap (S : BoundingSieve) (muMinus : ℕ → ℝ) :
    ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.multSum d =
      S.siftedSum - gap S muMinus := by
  calc
    ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.multSum d =
        ∑ n ∈ S.support, ∑ d ∈ S.prodPrimes.divisors,
          if d ∣ n then S.weights n * muMinus d else 0 := by
      symm
      rw [Finset.sum_comm]
      simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]
    _ = ∑ n ∈ S.support, S.weights n *
        ∑ d ∈ (Nat.gcd S.prodPrimes n).divisors, muMinus d := by
      symm
      simp_rw [Finset.mul_sum, ← Finset.sum_filter]
      congr with n
      congr
      · rw [← Nat.divisors_filter_dvd_of_dvd S.prodPrimes_ne_zero
          (Nat.gcd_dvd_left _ _)]
        ext x
        simp +contextual [Nat.dvd_gcd_iff]

    _ = S.siftedSum - gap S muMinus := by
      rw [S.siftedSum_eq_sum_support_mul_ite, gap, ← sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      ring

theorem retain {S : BoundingSieve}
    (D : ℕ) (muMinus : ℕ → ℝ)
    (hsupp : HasLowerLevelSupport S.prodPrimes D muMinus) :
    S.totalMass * S.mainSum muMinus - lowerErrSum S D muMinus ≤ S.siftedSum - gap S muMinus := by
  rw [← errSum_eq_lowerErrSum hsupp]
  have hrem : -S.errSum muMinus ≤
      ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.rem d := by
    rw [BoundingSieve.errSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro d hd
    rw [← abs_mul]
    exact neg_abs_le _
  calc
    S.totalMass * S.mainSum muMinus - S.errSum muMinus ≤
        S.totalMass * S.mainSum muMinus +
          ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.rem d := by
      linarith
    _ = ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.multSum d := by
      rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr with d
      rw [BoundingSieve.rem]
      ring
    _ = _ := exact_gap S muMinus


noncomputable def credit (N D : ℕ) (he : Even N) : ℝ :=
  gap (centralSieve N he) (lowerRosserWeight (GoldbachRoughFifth.primorial N) D) / Real.log N

theorem credit_nonneg (N D : ℕ) (he : Even N)
    (hD : ∀ p ∈ (GoldbachRoughFifth.primorial N).primeFactors, p < D) :
    0 ≤ credit N D he :=
  div_nonneg (gap_nonneg _ _ (lowerRosserWeight_certificate (primorial_squarefree N)
    (primorial_squarefree N).ne_zero hD)) (Real.log_natCast_nonneg _)

theorem finite_gain (N : ℕ) (hN : 6 ≤ N) (he : Even N) (D : ℕ)
    {k : ℝ} (hmain : k * sieveDensity N ≤
        (centralSieve N he).mainSum (lowerRosserWeight (GoldbachRoughFifth.primorial N) D)) :
    k * (centralSieve N he).totalMass * sieveDensity N -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ GoldbachRoughFifth.primorial N), |(centralSieve N he).rem d|) ≤
      (centralSieve N he).siftedSum - gap (centralSieve N he)
        (lowerRosserWeight (GoldbachRoughFifth.primorial N) D) := by
  let S := centralSieve N he
  let P := GoldbachRoughFifth.primorial N
  let w := lowerRosserWeight P D
  have hfinite := retain (S := S) D w
    (lowerRosserWeight_hasLowerLevelSupport P D)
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
  have hmass : 0 ≤ S.totalMass := by
    change 0 ≤ ((3*N/4 : ℕ):ℝ) - (((N-1)/4 : ℕ):ℝ)
    exact sub_nonneg.mpr (by exact_mod_cast (show (N-1)/4 ≤ 3*N/4 by omega))
  have hlow := mul_le_mul_of_nonneg_left hmain hmass
  exact (sub_le_sub (by simpa only [mul_left_comm k, mul_assoc] using hlow) herr).trans hfinite

theorem count_gain (s : ℝ) (hs : 2 < s) (hs5 : s < 5/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      (explicitConstant s - ε) * model N ≤ ((hits N).card : ℝ) - credit N (levelFor s N) he := by
  let σ : ℝ := (s/5 + 1/2) / 2
  have hσ : σ < 1/2 := by dsimp [σ]; linarith
  have hsσ : s/5 < σ := by dsimp [σ]; linarith
  let e := Real.exp (-Real.eulerMascheroniConstant)
  have hepos : 0 < e := Real.exp_pos _
  let ρ := (ε/2) / ((1/2 : ℝ) * (5*e))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let k := ExactRoughFifth.sieveFactor s - ρ
  have hk : k * (1/2 : ℝ) * (5*e) = explicitConstant s - ε/2 := by
    have hden : (1/2 : ℝ) * (5*e) ≠ 0 := by positivity
    dsimp only [k]
    calc
      _ = ExactRoughFifth.sieveFactor s * (1/2 : ℝ) * (5*e) -
          ρ * ((1/2 : ℝ) * (5*e)) := by ring
      _ = _ := by rw [exp_cancel_sieveFactor, show ρ * _ = ε/2 from div_mul_cancel₀ _ hden]
  obtain ⟨E, hE, hdist⟩ :=
    explicit_central_prime_distribution σ (by dsimp [σ]; linarith) hσ 2 (by norm_num)
  let lower := fun N : ℕ => k * (centralLength N / N) *
    (Real.log N * sieveDensity N / (2 * twinConstant * divisorCorrection N))
  let error := fun N : ℕ => (E / (2*twinConstant)) / Real.log N
  let F : Filter ℕ := atTop ⊓ 𝓟 {N : ℕ | Even N}
  have hlower : Tendsto lower F (𝓝 (explicitConstant s - ε/2)) := by
    rw [← hk]
    exact ((centralLength_ratio.mono_left inf_le_left).const_mul k).mul density_normalization
  have herr : Tendsto error F (𝓝 0) := by
    simpa only [error, div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.const_mul (E / (2*twinConstant))).comp
      ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left inf_le_left)
  have hfinal : ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      explicitConstant s - ε < lower N - error N := by
    change ∀ᶠ N : ℕ in atTop, N ∈ ({n : ℕ | Even n} : Set ℕ) →
      explicitConstant s - ε < lower N - error N
    refine (eventually_inf_principal (s := {n : ℕ | Even n})).mp ?_
    have h := hlower.sub herr
    rw [sub_zero] at h
    exact h.eventually_const_lt (by linarith only [hε])
  have hros := (levelFor_tendsto (show 0 < s by linarith)).eventually
    (ExactRoughFifth.rosser_main_eventually hs.le (by linarith) hρ)
  filter_upwards [hfinal, hros, hdist, eventually_level_le (show 0 ≤ s by linarith) hsσ,
    cutoff_tendsto.eventually_ge_atTop 2, eventually_support_lt_level (show 1 ≤ s by linarith),
    eventually_ge_atTop 6] with N hf hr hd hlevel hcut hsupport hN he
  let Y := levelFor s N
  have hmain := hr N (cutoff N) he (ceil_level N (by linarith)).symm hcut (cutoff_support N)
  have hsieve := finite_gain N hN he Y hmain
  have hsum := hd Y (GoldbachRoughFifth.primorial N) hlevel (primorial_coprime N).symm
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hsum
  have hsum' : (∑ d ∈ (Icc 1 Y).filter (fun d => d ∣ GoldbachRoughFifth.primorial N),
        |(centralSieve N he).rem d|) ≤ E * N / (Real.log N)^2 := by
    simpa only [centralSieve_rem_bv hN he] using hsum
  have hweighted := (sub_le_sub_left hsum' _).trans
    (hsieve.trans (sub_le_sub (explicit_centralSieve_siftedSum_le_count N hN he) le_rfl))
  change k * centralLength N * sieveDensity N -
    E * N / (Real.log N)^2 ≤ ((hits N).card : ℝ) * Real.log N - gap (centralSieve N he) (lowerRosserWeight (GoldbachRoughFifth.primorial N) Y) at hweighted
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
    _ = M * (explicitConstant s - ε) := by dsimp [M]; ring
    _ ≤ M * (lower N - error N) := mul_le_mul_of_nonneg_left (hf he).le hmpos.le
    _ ≤ k * centralLength N * sieveDensity N - E * N / (Real.log N)^2 := by
      rw [mul_sub, hmL]
      exact sub_le_sub_left hmE _
    _ ≤ _ := by rw [sub_mul _ (credit N _ he), credit, div_mul_cancel₀ _ hl.ne']; exact hweighted


def exponent : ℝ := 2.4999999

theorem coefficient : 1.62186 < 2 * explicitConstant exponent := by
  have h := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 6
  rw [show (1 + (1/5 : ℝ)) / (1 - 1/5) = 3/2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  have hd := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < (3/2)/(exponent-1) by norm_num [exponent])
  rw [Real.log_div (by norm_num) (by norm_num [exponent])] at hd
  unfold explicitConstant
  unfold exponent at *
  linarith only [h,hd]

theorem clean_gain :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      0 ≤ credit N (levelFor exponent N) he ∧
      1.62186 * theta N + credit N (levelFor exponent N) he ≤ Signed.mass N := by
  let d := (2 * explicitConstant exponent - 1.62186)/3
  have hd : 0 < d := by unfold d; linarith [coefficient]
  filter_upwards [count_gain exponent (by norm_num [exponent]) (by norm_num [exponent]) d hd,
    Switch.negligible d hd, eventually_support_lt_level (show 1 ≤ exponent by norm_num [exponent])]
    with N h hb hs he
  refine ⟨credit_nonneg N _ he hs, ?_⟩
  have heq : Signed.mass N + (Switch.bad N).card = (hits N).card := by
    unfold Signed.mass
    exact_mod_cast card_filter_add_card_filter_not (s := hits N) (fun p => Squarefree (N-p))
  specialize h he
  unfold theta at *
  unfold d at *
  linarith only [h,hb,heq]

theorem transfer :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      0.97814 * theta N ≤ credit N (levelFor exponent N) he →
      Signed.moment N ≤ 1.80 * Signed.mass N → Signed.bias N ≤ 0.04 * theta N →
      0.90 * theta N ≤ ((pairs N).card : ℝ) := by
  filter_upwards [clean_gain] with N h he hg ha hb
  exact Signed.target N (by linarith only [(h he).2,hg]) ha hb

end Recovery
end QuarterFifth
#print axioms QuarterFifth.Recovery.clean_gain
#print axioms QuarterFifth.Recovery.transfer
