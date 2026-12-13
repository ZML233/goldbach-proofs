import QuarterSplit

/- Reuse the QuarterHead argument after discounting each band separately. -/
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





theorem discount70 {b B X Y : ℝ} (hb : 0 ≤ b)
    (cap : B ≤ 0.422942212 * b)
    (hi : 0.2625 * b ≤ X) (ht : 0.37508 * b ≤ X+Y) :
    0.83 * B ≤ 0.96 * X + (1- 0.12) * Y := by
  linarith only [hb,cap,hi,ht]

theorem discount72 {b B X Y : ℝ} (hb : 0 ≤ b)
    (cap : B ≤ 0.422942212 * b)
    (hi : 0.2626 * b ≤ X) (ht : 0.3819 * b ≤ X+Y) :
    0.83 * B ≤ 0.96 * X + (1- 0.17) * Y := by
  linarith only [hb,cap,hi,ht]

theorem discount74 {b B X Y : ℝ} (hb : 0 ≤ b)
    (cap : B ≤ 0.422942212 * b)
    (hi : 0.2625 * b ≤ X) (ht : 0.3867 * b ≤ X+Y) :
    0.83 * B ≤ 0.96 * X + (1- 0.19) * Y := by
  linarith only [hb,cap,hi,ht]

def FlexibleBound (S : BoundingSieve) (N D : ℕ) : Prop :=
  let w := lowerRosserWeight S.prodPrimes D
  let a := fun d => loss w d * row S N d
  let b := fun d => loss w d * canonical S d
  let B := canonical S 1 - S.totalMass * S.mainSum w
  ∃ (U V : Finset ℕ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ U ∪ V ⊆ S.prodPrimes.divisors ∧ Disjoint U V ∧
    (∀ d ∈ U ∪ V, 0 < b d) ∧
    0.83 * B ≤ (1-ε) * (∑ d ∈ U, b d) + (1-δ) * (∑ d ∈ V, b d) ∧
    energy U a b ≤ ε^2 * ∑ d ∈ U, b d ∧
    energy V a b ≤ δ^2 * ∑ d ∈ V, b d

theorem flexible_gap (S : BoundingSieve) (N D : ℕ) (hs : ∀ n ∈ S.support, n ≤ N)
    (hd : ∀ p ∈ S.prodPrimes.primeFactors, p < D) (ha : FlexibleBound S N D) :
    let w := lowerRosserWeight S.prodPrimes D
    0.83 * (canonical S 1 - S.totalMass * S.mainSum w) ≤ gap S w := by
  intro w

  let a := fun d => loss w d * row S N d
  let b := fun d => loss w d * canonical S d
  obtain ⟨U,V,ε,δ,heps,hdlt,hu,hdis,hp,hi,eu,ev⟩ := ha
  have h1 := energy_bound U a b (fun d h => hp d (mem_union_left V h))
    heps eu
  have h2 := energy_bound V a b (fun d h => hp d (mem_union_right U h))
    hdlt ev
  rw [exchange S N w hs]
  refine le_trans (b := ∑ d ∈ U ∪ V, a d) ?_ ?_
  · rw [sum_union hdis]
    dsimp [a,b,w] at *
    linarith only [h1,h2,hi]
  apply sum_le_sum_of_subset_of_nonneg hu
  intro d h _
  have hw := lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero hd
  exact mul_nonneg (sub_nonneg.mpr (hw d (Nat.dvd_of_mem_divisors h)))
    (sum_nonneg fun _ _ => S.weights_nonneg _)

theorem finite_flexible (N : ℕ) (hN : 6 ≤ N) (he : Even N) (D : ℕ)
    (hd : ∀ p ∈ (GoldbachRoughFifth.primorial N).primeFactors, p < D)
    (ha : FlexibleBound (centralSieve N he) N D)
    {k : ℝ} (hmain : k * sieveDensity N ≤
        (centralSieve N he).mainSum (lowerRosserWeight (GoldbachRoughFifth.primorial N) D)) :
    (0.83 + 0.17*k) * (centralSieve N he).totalMass * sieveDensity N -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ GoldbachRoughFifth.primorial N), |(centralSieve N he).rem d|) ≤
      (centralSieve N he).siftedSum := by
  let S := centralSieve N he
  let P := GoldbachRoughFifth.primorial N
  let w := lowerRosserWeight P D
  have hs : ∀ n ∈ S.support, n ≤ N := by
    intro n hn
    obtain ⟨p,_,rfl⟩ := mem_image.mp hn
    exact Nat.sub_le .. 
  have hgap := flexible_gap S N D hs hd ha
  have hb1 : canonical S 1 = S.totalMass * sieveDensity N := central_one N he
  have hfinite := retain (S := S) D w (lowerRosserWeight_hasLowerLevelSupport P D)
  change 0.83 * (canonical S 1 - S.totalMass * S.mainSum w) ≤ gap S w at hgap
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
  change (0.83 + 0.17*k) * S.totalMass * sieveDensity N -
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P), |S.rem d|) ≤ S.siftedSum
  change S.totalMass * (k * sieveDensity N) ≤ S.totalMass * S.mainSum w at hlow
  linarith only [hlow,herr,hfinite,hb1,hgap]

theorem count_flexible (s : ℝ) (hs : 2 < s) (hs5 : s < 5/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      FlexibleBound (centralSieve N he) N (levelFor s N) →
      (blend s - ε) * model N ≤ ((hits N).card : ℝ) := by
  let σ : ℝ := (s/5 + 1/2) / 2
  have hσ : σ < 1/2 := by dsimp [σ]; linarith
  have hsσ : s/5 < σ := by dsimp [σ]; linarith
  let e := Real.exp (-Real.eulerMascheroniConstant)
  have hepos : 0 < e := Real.exp_pos _
  let ρ := (ε/2/0.17) / ((1/2 : ℝ) * (5*e))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let k := 0.83 + 0.17 * (ExactRoughFifth.sieveFactor s - ρ)
  have hk : k * (1/2 : ℝ) * (5*e) = blend s - ε/2 := by
    have hden : (1/2 : ℝ) * (5*e) ≠ 0 := by positivity
    unfold blend
    rw [← exp_cancel_sieveFactor]
    dsimp only [k,ρ,e]
    field_simp
    ring
  obtain ⟨E, hE, hdist⟩ :=
    explicit_central_prime_distribution σ (by dsimp [σ]; linarith) hσ 2 (by norm_num)
  let lower := fun N : ℕ => k * (centralLength N / N) *
    (Real.log N * sieveDensity N / (2 * twinConstant * divisorCorrection N))
  let error := fun N : ℕ => (E / (2*twinConstant)) / Real.log N
  let F : Filter ℕ := atTop ⊓ 𝓟 {N : ℕ | Even N}
  have hlower : Tendsto lower F (𝓝 (blend s - ε/2)) := by
    rw [← hk]
    exact ((centralLength_ratio.mono_left inf_le_left).const_mul k).mul density_normalization
  have herr : Tendsto error F (𝓝 0) := by
    simpa only [error, div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.const_mul (E / (2*twinConstant))).comp
      ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left inf_le_left)
  have hfinal : ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      blend s - ε < lower N - error N := by
    change ∀ᶠ N : ℕ in atTop, N ∈ ({n : ℕ | Even n} : Set ℕ) →
      blend s - ε < lower N - error N
    refine (eventually_inf_principal (s := {n : ℕ | Even n})).mp ?_
    have h := hlower.sub herr
    rw [sub_zero] at h
    exact h.eventually_const_lt (by linarith only [hε])
  have hros := (levelFor_tendsto (show 0 < s by linarith)).eventually
    (ExactRoughFifth.rosser_main_eventually hs.le (by linarith) hρ)
  filter_upwards [hfinal, hros, hdist, eventually_level_le (show 0 ≤ s by linarith) hsσ,
    cutoff_tendsto.eventually_ge_atTop 2, eventually_support_lt_level (show 1 ≤ s by linarith),
    eventually_ge_atTop 6] with N hf hr hd hlevel hcut hsupport hN he ha
  let Y := levelFor s N
  have hmain := hr N (cutoff N) he (ceil_level N (by linarith)).symm hcut (cutoff_support N)
  have hsieve := finite_flexible N hN he Y hsupport ha hmain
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
    _ = M * (blend s - ε) := by dsimp [M]; ring
    _ ≤ M * (lower N - error N) := mul_le_mul_of_nonneg_left (hf he).le hmpos.le
    _ ≤ k * centralLength N * sieveDensity N - E * N / (Real.log N)^2 := by
      rw [mul_sub, hmL]
      exact sub_le_sub_left hmE _
    _ ≤ _ := hweighted

theorem clean_flexible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      FlexibleBound (centralSieve N he) N (levelFor exponent N) →
      (2 * blend exponent - ε) * theta N ≤ Signed.mass N := by
  filter_upwards [count_flexible exponent (by norm_num [exponent]) (by norm_num [exponent])
    (ε/3) (by positivity), Switch.negligible (ε/3) (by positivity)] with N h hb he ha
  have heq : Signed.mass N + (Switch.bad N).card = (hits N).card := by
    unfold Signed.mass
    exact_mod_cast card_filter_add_card_filter_not (s := hits N) (fun p => Squarefree (N-p))
  specialize h he ha
  unfold theta at *
  linarith only [h,hb,heq]
theorem flexible_mass :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      FlexibleBound (QuarterFifth.centralSieve N he) N (levelFor exponent N) →
      2.60 * theta N ≤ Signed.mass N := by
  filter_upwards [clean_flexible 0.0005 (by norm_num)] with N h he ha
  have hn : 0 ≤ theta N := by
    have := twinConstant_pos
    have hD : 0 < divisorCorrection N := lt_of_lt_of_le zero_lt_one (one_le_divisorCorrection N)
    unfold theta model
    positivity
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hn) (h he ha)
  unfold blend
  linarith only [gamma_bound,coefficient]

theorem flexible_pairs :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      FlexibleBound (QuarterFifth.centralSieve N he) N (levelFor exponent N) →
      Signed.moment N ≤ 1.80 * Signed.mass N → Signed.bias N ≤ 0.04 * theta N →
      0.90 * theta N ≤ ((QuarterFifth.pairs N).card : ℝ) := by
  filter_upwards [flexible_mass] with N h he ha
  exact Signed.target N (h he ha)
end Recovery
end QuarterFifth
#print axioms QuarterFifth.Recovery.flexible_pairs
#print axioms QuarterFifth.Recovery.discount70
#print axioms QuarterFifth.Recovery.discount72
#print axioms QuarterFifth.Recovery.discount74
