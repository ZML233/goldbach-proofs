import Conjectures.Goldbach.BlueRoughFifthExplicitMass
import Conjectures.Goldbach.RoughFifthBridge

/- Adapted from RoughFifthMass, BlueRoughFifthExplicitMass and RoughFifthBridge,
   goldbach-proofs. Retains the original sieve and density.
   Only the support, endpoint estimates and length factor change. -/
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

def centralPrimes (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ N ≤ 4*p ∧ 4*p ≤ 3*N

def hits (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧
    1 < N-p ∧ N < (N-p).minFac^5


lemma small_prime_not_dvd_target {N p q : ℕ} (hp : p ∈ centralPrimes N)
    (hq : q.Prime) (hsmall : q^5 ≤ N) (hd : q ∣ N-p) : ¬q ∣ N := by
  obtain ⟨hpN,hpprime,hlo,_⟩ := mem_filter.mp hp
  have hle := (mem_range.mp hpN).le
  intro hqN
  have hpdiv : q ∣ p := by simpa [Nat.sub_sub_self hle] using Nat.dvd_sub hqN hd
  have heq := (Nat.prime_dvd_prime_iff_eq hq hpprime).mp hpdiv
  subst q
  have hp2 := hpprime.two_le
  have h4 : 5 ≤ p^4 := by
    have h := Nat.pow_le_pow_left hp2 4
    norm_num at h
    omega
  have hcontra := Nat.mul_le_mul_right p h4
  rw [pow_succ] at hsmall
  omega

lemma hits_eq_coprime (N : ℕ) (hN : 6 ≤ N) :
    hits N = (centralPrimes N).filter (fun p => (N-p).Coprime (GoldbachRoughFifth.primorial N)) := by
  classical
  ext p
  simp only [hits, centralPrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨hpN,hp,hlo,hhi,hgt,hrough⟩
    refine ⟨⟨hpN,hp,hlo,hhi⟩, ?_⟩
    rw [GoldbachRoughFifth.primorial, Nat.coprime_prod_right_iff]
    intro q hq
    obtain ⟨_,hqprime,hsmall,_⟩ := mem_filter.mp hq
    rw [Nat.coprime_comm, hqprime.coprime_iff_not_dvd]
    intro hd
    exact (not_le.mpr hrough) ((Nat.pow_le_pow_left
      (Nat.minFac_le_of_dvd hqprime.two_le hd) 5).trans hsmall)
  · rintro ⟨⟨hpN,hp,hlo,hhi⟩,hc⟩
    have hgt : 1 < N-p := by omega
    refine ⟨hpN,hp,hlo,hhi,hgt,?_⟩
    by_contra! hsmall
    let q := (N-p).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hd : q ∣ N-p := Nat.minFac_dvd _
    have hpC : p ∈ centralPrimes N := mem_filter.mpr ⟨mem_range.mpr hpN,hp,hlo,hhi⟩
    have hqN : q ≤ N := (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le ..)
    have hmem : q ∈ sievingPrimes N := mem_filter.mpr
      ⟨mem_range.mpr (by omega),hq,hsmall,small_prime_not_dvd_target hpC hq hsmall hd⟩
    rw [GoldbachRoughFifth.primorial, Nat.coprime_prod_right_iff] at hc
    exact hq.coprime_iff_not_dvd.mp (hc q hmem).symm hd

def progression (N d : ℕ) : Finset ℕ :=
  (centralPrimes N).filter fun p => p % d = N % d

noncomputable def centralSieve (N : ℕ) (he : Even N) : BoundingSieve where
  support := (centralPrimes N).image (fun p => N-p)
  prodPrimes := GoldbachRoughFifth.primorial N
  prodPrimes_squarefree := primorial_squarefree N
  weights m := Real.log ((N-m : ℕ) : ℝ)
  weights_nonneg m := Real.log_natCast_nonneg _
  totalMass := ((3*N/4 : ℕ):ℝ) - (((N-1)/4 : ℕ):ℝ)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [progressionDensity_prime hp]
    have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have hm : p ∈ sievingPrimes N := by
      rw [← primorial_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,(primorial_squarefree _).ne_zero⟩
    have hne : p ≠ 2 := fun e => (mem_filter.mp hm).2.2.2 (e ▸ even_iff_two_dvd.mp he)
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

private lemma reflect_injective (N : ℕ) :
    Set.InjOn (fun p => N-p) (centralPrimes N) := by
  intro p hp q hq heq
  have hp' := mem_range.mp (mem_filter.mp hp).1
  have hq' := mem_range.mp (mem_filter.mp hq).1
  change N-p = N-q at heq
  omega

theorem centralSieve_multSum (N d : ℕ) (he : Even N) :
    (centralSieve N he).multSum d = mass (fun p => Real.log (p:ℝ)) (progression N d) := by
  change (∑ m ∈ (centralPrimes N).image (fun p => N-p),
    if d ∣ m then Real.log ((N-m : ℕ):ℝ) else 0) = _
  rw [Finset.sum_image (reflect_injective N)]
  unfold mass progression
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpN := (mem_range.mp (mem_filter.mp hp).1).le
  have hmod : p % d = N % d ↔ d ∣ N-p := Nat.modEq_iff_dvd' hpN
  simp only [Nat.sub_sub_self hpN, hmod]

theorem centralSieve_siftedSum (N : ℕ) (hN : 6 ≤ N) (he : Even N) :
    (centralSieve N he).siftedSum = mass (fun p => Real.log (p:ℝ)) (hits N) := by
  change (∑ m ∈ (centralPrimes N).image (fun p => N-p),
    if (GoldbachRoughFifth.primorial N).Coprime m then Real.log ((N-m : ℕ):ℝ) else 0) = _
  rw [Finset.sum_image (reflect_injective N), hits_eq_coprime N hN]
  unfold mass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpN := (mem_range.mp (mem_filter.mp hp).1).le
  rw [Nat.sub_sub_self hpN]
  exact ite_congr (propext Nat.coprime_comm) (fun _ => rfl) (fun _ => rfl)

theorem bvAPMass_central_eq (N d : ℕ) (hN : 6 ≤ N) (w : ℕ → ℝ) :
    (∑ k ∈ (range N).filter (fun k => N ≤ 4*k ∧ 4*k ≤ 3*N ∧ k % d = N % d), w k) =
      bvAPMass w ((N-1)/4) (3*N/4) d N := by
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_filter, mem_range, mem_Ioc]
  grind

theorem centralSieve_rem_bv {N : ℕ} (hN : 6 ≤ N) (he : Even N) (d : ℕ) :
    (centralSieve N he).rem d =
      bvAPMass bvPrimeWeight ((N-1)/4) (3*N/4) d N -
        (((3*N/4 : ℕ):ℝ) - (((N-1)/4 : ℕ):ℝ))/d.totient := by
  rw [BoundingSieve.rem, centralSieve_multSum, ← bvAPMass_central_eq N d hN]
  congr 1
  · unfold mass progression centralPrimes bvPrimeWeight
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hprime : p.Prime <;> by_cases hl : N ≤ 4*p <;> by_cases hr : 4*p ≤ 3*N <;>
      by_cases hmod : p % d = N % d <;> simp [hprime, hl, hr, hmod]
  · change ((d.totient:ℝ))⁻¹ * (((3*N/4:ℕ):ℝ) - (((N-1)/4:ℕ):ℝ)) = _ / _
    rw [div_eq_mul_inv, mul_comm]

theorem finite_lower_for_central (N : ℕ) (hN : 6 ≤ N) (he : Even N) (D : ℕ)
    (hD : ∀ p ∈ (GoldbachRoughFifth.primorial N).primeFactors, p < D)
    {k : ℝ} (hmain : k * sieveDensity N ≤
        (centralSieve N he).mainSum (lowerRosserWeight (GoldbachRoughFifth.primorial N) D)) :
    k * (centralSieve N he).totalMass * sieveDensity N -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ GoldbachRoughFifth.primorial N), |(centralSieve N he).rem d|) ≤
      (centralSieve N he).siftedSum := by
  let S := centralSieve N he
  let P := GoldbachRoughFifth.primorial N
  let w := lowerRosserWeight P D
  have hcert := lowerRosserWeight_certificate (primorial_squarefree N)
    (primorial_squarefree N).ne_zero hD
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D w hcert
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

def centralLength (N : ℕ) : ℝ := ((3*N/4 : ℕ) : ℝ) - (((N-1)/4 : ℕ) : ℝ)

theorem centralLength_ratio : Tendsto (fun N : ℕ => centralLength N / N) atTop (𝓝 (1/2)) := by
  have hzero := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2
  have ha : Tendsto (fun N : ℕ => 1/2 - 2 / (N : ℝ)) atTop (𝓝 (1/2)) := by
    simpa using hzero.const_sub (1/2 : ℝ)
  have hb : Tendsto (fun N : ℕ => 1/2 + 2 / (N : ℝ)) atTop (𝓝 (1/2)) := by
    simpa using hzero.const_add (1/2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)

    have hu : 3 * (N : ℝ) ≤ 4 * ((3*N/4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast (by omega : 3*N ≤ 4*(3*N/4)+4)
    have hl : 4 * (((N-1)/4 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by omega : 4*((N-1)/4) ≤ N)
    apply (le_div_iff₀ hpos).2
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne']
    dsimp [centralLength]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)

    have hu : 4 * ((3*N/4 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      exact_mod_cast (by omega : 4*(3*N/4) ≤ 3*N)
    have hl : (N : ℝ) ≤ 4 * (((N-1)/4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast (by omega : N ≤ 4*((N-1)/4)+4)
    apply (div_le_iff₀ hpos).2
    rw [add_mul, div_mul_cancel₀ _ hpos.ne']
    dsimp [centralLength]
    linarith

noncomputable def explicitConstant (s : ℝ) : ℝ := (10 / (2*s)) * Real.log (s - 1)

theorem exists_parameter (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 2 < s ∧ s < 5/2 ∧ (2 : ℝ) * Real.log (3/2) - ε < explicitConstant s := by
  have hc : ContinuousAt explicitConstant (5/2 : ℝ) := by
    unfold explicitConstant
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (show (2 : ℝ) * (5/2) ≠ 0 by norm_num)).mul
      ((continuousAt_id.sub continuousAt_const).log (show (5/2 : ℝ) - 1 ≠ 0 by norm_num))
  have heq : explicitConstant (5/2 : ℝ) = (2 : ℝ) * Real.log (3/2) := by
    unfold explicitConstant
    norm_num
  have he : ∀ᶠ s in 𝓝[<] (5/2 : ℝ),
      (2 : ℝ) * Real.log (3/2) - ε < explicitConstant s :=
    (show Tendsto explicitConstant (𝓝[<] (5/2 : ℝ)) (𝓝 (explicitConstant (5/2))) from
      hc.mono_left nhdsWithin_le_nhds).eventually_const_lt (by rw [heq]; linarith)
  have h2 : ∀ᶠ s in 𝓝[<] (5/2 : ℝ), (2 : ℝ) < s :=
    (eventually_gt_nhds (by norm_num : (2 : ℝ) < 5/2)).filter_mono nhdsWithin_le_nhds
  have h5 : ∀ᶠ s in 𝓝[<] (5/2 : ℝ), s < 5/2 := self_mem_nhdsWithin
  exact (h2.and (h5.and he)).exists

private theorem explicit_bv_cutoff_eventually {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ < τ) :
    ∀ᶠ x : ℕ in atTop, ∀ N : ℕ, N ≤ 8*x →
      (N : ℝ)^σ ≤ (x : ℝ)^τ := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hστ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((8 : ℝ)^σ)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  intro N hN
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  change (8 : ℝ)^σ ≤ (x : ℝ)^(τ - σ) at hx
  calc
    (N : ℝ)^σ ≤ (8*(x : ℝ))^σ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) hσ
    _ = (8 : ℝ)^σ * (x : ℝ)^σ := Real.mul_rpow (by norm_num) hxpos.le
    _ ≤ (x : ℝ)^(τ - σ) * (x : ℝ)^σ := by gcongr
    _ = (x : ℝ)^τ := by rw [← Real.rpow_add hxpos]; congr 1; ring

private theorem explicit_bv_log_compare {x N : ℕ} (hx : 8 ≤ x) (hN : N ≤ 8*x) (hNgt : 1 < N)
    (A : ℝ) (hA : 0 < A) :
    (Real.log (x : ℝ))^(-A) ≤ 2^A * (Real.log N)^(-A) := by
  have hx4 : 8 ≤ (x : ℝ) := by exact_mod_cast hx
  have hNx : (N : ℝ) ≤ 8*(x : ℝ) := by exact_mod_cast hN
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hxpos : (1 : ℝ) < x := by linarith
  have hlogx := Real.log_pos hxpos
  have hlogN := Real.log_pos hNpos
  have hlogs : Real.log (N : ℝ) ≤ 2*Real.log x := by
    have : (N : ℝ) ≤ (x : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx4) (by linarith : (0:ℝ) ≤ x)]
    exact (Real.log_le_log (by positivity) this).trans_eq (by rw [Real.log_pow]; norm_num)
  rw [Real.rpow_neg hlogx.le, Real.rpow_neg hlogN.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogN _)).mpr
  rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hlogx A)]
  exact (Real.rpow_le_rpow hlogN.le hlogs hA.le).trans_eq (Real.mul_rpow (by norm_num) hlogx.le)

private theorem explicit_bv_prefix_bound {τ : ℝ} {x N D P : ℕ} (hcop : N.Coprime P)
    (hD : (D : ℝ) ≤ (x : ℝ)^τ) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
      |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - ((x : ℝ)/d.totient)|) ≤
    ∑ d ∈ Icc 1 ⌊(x : ℝ)^τ⌋₊, (endpointError x d : ℝ) := by
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  calc
    _ ≤ ∑ d ∈ G, (endpointError x d : ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hi, hdP⟩ := mem_filter.mp hd
      have hdpos : 0 < d := (mem_Icc.mp hi).1
      have hmod : (Nat.mod N d).Coprime d := by
        have hc := hcop.coprime_dvd_right hdP
        unfold Nat.Coprime at *
        exact (Nat.gcd_rec d N).symm.trans ((Nat.gcd_comm d N).trans hc)
      exact endpointClassError_le x (Nat.mod_lt N hdpos) hmod
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact (filter_subset _ _).trans (Icc_subset_Icc_right ((Nat.le_floor_iff (by positivity)).mpr hD))
      · exact fun d _ _ => (endpointError x d).coe_nonneg

theorem explicit_central_prime_distribution (σ : ℝ) (hσ₀ : 0 ≤ σ) (hσ : σ < 1/2) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ D P : ℕ,
      (D : ℝ) ≤ (N : ℝ)^σ → N.Coprime P →
      let u := 3*N/4
      let l := (N-1)/4
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
        |bvAPMass bvPrimeWeight l u d N - ((u : ℝ) - l)/d.totient|) ≤
          C*N/(Real.log N)^A := by
  let τ := (σ + 1/2) / 2
  have hστ : σ < τ := by dsimp [τ]; linarith
  have hτ : τ < 1/2 := by dsimp [τ]; linarith
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf τ A hτ hA
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and (explicit_bv_cutoff_eventually hσ₀ hστ))
  refine ⟨2*M*2^A + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4*T + 40), explicit_bvPrimePower_cost σ A 1 hσ zero_lt_one]
    with N hNL hcost
  intro D P hD hcop
  dsimp only
  let l := (N-1)/4
  let u := 3*N/4
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  let b := fun (x d : ℕ) => |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - (x:ℝ)/d.totient|
  have hlu : l ≤ u := by dsimp [l, u]; omega
  have huN : u ≤ N := by dsimp [u]; omega
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlNp := Real.log_pos hNpos
  have hend (x : ℕ) (hTx : T ≤ x) (h4x : 8 ≤ x) (hNx : N ≤ 8*x) (hxN : x ≤ N) :
      (∑ d ∈ G, b x d) ≤ M*(N:ℝ)*(2^A * (Real.log N)^(-A)) := by
    obtain ⟨hb, hc⟩ := hT x hTx
    apply (explicit_bv_prefix_bound hcop (hD.trans (hc N hNx))).trans
    apply hb.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hxN) hM.le)
      (explicit_bv_log_compare h4x hNx (by omega) A hA) (Real.rpow_nonneg
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))) _) (by positivity)
  have hl := hend l (by dsimp [l]; omega) (by dsimp [l]; omega)
    (by dsimp [l]; omega) (hlu.trans huN)
  have hu := hend u (by dsimp [u]; omega) (by dsimp [u]; omega)
    (by dsimp [u]; omega) huN
  have hpp : ((G.card : ℝ) * (Chebyshev.psi N - Chebyshev.theta N)) ≤
      (1:ℝ)*N/(Real.log N)^A := by
    apply le_trans _ (hcost D hD)
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq
      (by simp [Nat.card_Icc] : (Icc 1 D).card = D) : G.card ≤ D)
  have hs := sum_le_sum (s := G) (fun d _ => bvAPMass_prime_error_from_prefix hlu huN d N
    (fun x => (x : ℝ)/d.totient))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sub_div] at hs
  change (∑ d ∈ G, |bvAPMass bvPrimeWeight l u d N - ((u:ℝ)-l)/d.totient|) ≤ _
  refine hs.trans ((add_le_add (add_le_add hu hl) hpp).trans_eq ?_)
  rw [Real.rpow_neg hlNp.le]
  ring

theorem explicit_centralSieve_siftedSum_le_count (N : ℕ) (hN : 6 ≤ N) (he : Even N) :
    (centralSieve N he).siftedSum ≤ ((hits N).card : ℝ) * Real.log N := by
  rw [centralSieve_siftedSum N hN he]
  calc
    _ ≤ ∑ _p ∈ hits N, Real.log N := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hprime.pos)
        (by exact_mod_cast (mem_range.mp hr).le)
    _ = _ := by simp

theorem exp_cancel_sieveFactor (s : ℝ) :
    ExactRoughFifth.sieveFactor s * (1/2 : ℝ) * (5 * Real.exp (-Real.eulerMascheroniConstant)) =
      explicitConstant s := by
  unfold ExactRoughFifth.sieveFactor explicitConstant
  have h : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) *
          (10 / (2*s) * Real.log (s - 1)) := by ring
    _ = _ := by rw [h, one_mul]


theorem count_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ((2 : ℝ) * Real.log (3/2) - ε) * model N ≤ ((hits N).card : ℝ) := by
  obtain ⟨s, hs, hs5, hnear⟩ := exists_parameter (ε/2) (by positivity)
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
  have hfinal : ∀ᶠ N : ℕ in atTop, Even N →
      (2 : ℝ) * Real.log (3/2) - ε < lower N - error N := by
    change ∀ᶠ N : ℕ in atTop, N ∈ ({n : ℕ | Even n} : Set ℕ) →
      (2 : ℝ) * Real.log (3/2) - ε < lower N - error N
    refine (eventually_inf_principal (s := {n : ℕ | Even n})).mp ?_
    have h := hlower.sub herr
    rw [sub_zero] at h
    exact h.eventually_const_lt (by linarith only [hnear])
  have hros := (levelFor_tendsto (show 0 < s by linarith)).eventually
    (ExactRoughFifth.rosser_main_eventually hs.le (by linarith) hρ)
  filter_upwards [hfinal, hros, hdist, eventually_level_le (show 0 ≤ s by linarith) hsσ,
    cutoff_tendsto.eventually_ge_atTop 2, eventually_support_lt_level (show 1 ≤ s by linarith),
    eventually_ge_atTop 6] with N hf hr hd hlevel hcut hsupport hN he
  let Y := levelFor s N
  have hmain := hr N (cutoff N) he (ceil_level N (by linarith)).symm hcut (cutoff_support N)
  have hsieve := finite_lower_for_central N hN he Y hsupport hmain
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
    _ = M * ((2 : ℝ) * Real.log (3/2) - ε) := by dsimp [M]; ring
    _ ≤ M * (lower N - error N) := mul_le_mul_of_nonneg_left (hf he).le hmpos.le
    _ ≤ k * centralLength N * sieveDensity N - E * N / (Real.log N)^2 := by
      rw [mul_sub, hmL]
      exact sub_le_sub_left hmE _
    _ ≤ _ := hweighted

theorem bridge :
    let C := fun N : ℕ => (Finset.range N).filter (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ 1 < N-p ∧ N < (N-p).minFac^5); ∀ N : ℕ, 2*(((C N).filter (fun p => Nat.Prime (N-p))).card:ℝ) = ((C N).card:ℝ) - (C N).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ)) - 2*(((C N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3)).card:ℝ) := by
  dsimp only
  intro N
  set S : Finset ℕ := (Finset.range N).filter (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ 1 < N-p ∧ N < (N-p).minFac^5) with hSdef
  have hmem : ∀ p ∈ S, Nat.Prime p ∧ p < N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5 := by
    intro p hp
    have hmemS : p ∈ (Finset.range N).filter
        (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ 1 < N-p ∧ N < (N-p).minFac^5) := by
      rw [← hSdef]
      exact hp
    have h := Finset.mem_filter.1 hmemS
    exact ⟨h.2.1, Finset.mem_range.1 h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hpt : ∀ p ∈ S, 2 * (if Nat.Prime (N - p) then (1:ℝ) else 0)
      = (1:ℝ) - ((ArithmeticFunction.liouville (N - p) : ℝ))
        - 2 * (if ArithmeticFunction.cardFactors (N - p) = 3 then (1:ℝ) else 0) := by
    intro p hp
    obtain ⟨hpp, hpN, hm1, hm5⟩ := hmem p hp
    have hp0 : 0 < p := hpp.pos
    have hk1 : 1 ≤ ArithmeticFunction.cardFactors (N - p) :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.2 hm1
    have hk4 : ArithmeticFunction.cardFactors (N - p) ≤ 4 :=
      Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four (N - p) N hm1 (by omega) hm5
    have hP : Nat.Prime (N - p) ↔ ArithmeticFunction.cardFactors (N - p) = 1 :=
      ArithmeticFunction.cardFactors_eq_one_iff_prime.symm
    have hrw : (if Nat.Prime (N - p) then (1:ℝ) else 0)
        = (if ArithmeticFunction.cardFactors (N - p) = 1 then (1:ℝ) else 0) := by
      by_cases h : Nat.Prime (N - p)
      · simp [h, hP.1 h]
      · simp [h]
    have hL : ((ArithmeticFunction.liouville (N - p) : ℝ))
        = (-1:ℝ) ^ ArithmeticFunction.cardFactors (N - p) := by
      rw [ArithmeticFunction.liouville_apply (n := N - p) (by omega : N - p ≠ 0)]
      push_cast
      ring
    rw [hrw, hL]
    interval_cases h : ArithmeticFunction.cardFactors (N - p) <;> norm_num
  have hcard1 : (((S.filter (fun p => Nat.Prime (N - p))).card : ℝ))
      = S.sum (fun p => if Nat.Prime (N - p) then (1:ℝ) else 0) :=
    Finset.natCast_card_filter _ _
  have hcard3 : (((S.filter (fun p => ArithmeticFunction.cardFactors (N - p) = 3)).card : ℝ))
      = S.sum (fun p => if ArithmeticFunction.cardFactors (N - p) = 3 then (1:ℝ) else 0) :=
    Finset.natCast_card_filter _ _
  have hcardS : ((S.card : ℝ)) = S.sum (fun _ => (1:ℝ)) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    rfl
  rw [hcard1, hcard3, hcardS]
  calc
    2 * S.sum (fun p => if Nat.Prime (N - p) then (1:ℝ) else 0)
        = S.sum (fun p => 2 * (if Nat.Prime (N - p) then (1:ℝ) else 0)) := by
          rw [Finset.mul_sum]
    _ = S.sum (fun p => (1:ℝ) - ((ArithmeticFunction.liouville (N - p) : ℝ))
          - 2 * (if ArithmeticFunction.cardFactors (N - p) = 3 then (1:ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact hpt p hp
    _ = (S.sum (fun _ => (1:ℝ))
          - S.sum (fun p => ((ArithmeticFunction.liouville (N - p) : ℝ))))
          - S.sum (fun p => 2 * (if ArithmeticFunction.cardFactors (N - p) = 3 then (1:ℝ) else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = S.sum (fun _ => (1:ℝ))
          - S.sum (fun p => ((ArithmeticFunction.liouville (N - p) : ℝ)))
          - 2 * S.sum (fun p => if ArithmeticFunction.cardFactors (N - p) = 3 then (1:ℝ) else 0) := by
          rw [Finset.mul_sum]


noncomputable def theta (N : ℕ) : ℝ := model N / 2

theorem log_bound : (1.62186 : ℝ) < 4 * Real.log (3/2) := by
  have h := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 5
  rw [show (1 + (1/5 : ℝ)) / (1 - 1/5) = 3/2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem lower_decimal :
    ∀ᶠ N : ℕ in atTop, Even N → 1.62186 * theta N ≤ ((hits N).card : ℝ) := by
  have he : 0 < 2 * Real.log (3/2) - 1.62186/2 := by linarith [log_bound]
  filter_upwards [count_lower _ he] with N h hN
  unfold theta
  apply le_trans _ (h hN)
  exact le_of_eq (by ring)

noncomputable def bias (N : ℕ) : ℝ :=
  (hits N).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ)) +
    2 * (((hits N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3)).card : ℝ)

def pairs (N : ℕ) : Finset ℕ :=
  (centralPrimes N).filter (fun p => (N-p).Prime)

theorem rough_pairs_eq (N : ℕ) :
    (hits N).filter (fun p => (N-p).Prime) = pairs N := by
  ext p
  simp only [pairs, hits, centralPrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨ha,hb,hc,hd,_,_⟩,he⟩
    exact ⟨⟨ha,hb,hc,hd⟩,he⟩
  · rintro ⟨⟨ha,hb,hc,hd⟩,he⟩
    refine ⟨⟨ha,hb,hc,hd,he.one_lt,?_⟩,he⟩
    rw [he.minFac_eq, pow_succ]
    have hpow : 5 ≤ (N-p)^4 := by
      have := Nat.pow_le_pow_left he.two_le 4
      norm_num at this
      omega
    have := Nat.mul_le_mul_right (N-p) hpow
    have := he.two_le
    omega

theorem pair_identity (N : ℕ) :
    2 * ((pairs N).card : ℝ) = ((hits N).card : ℝ) - bias N := by
  rw [← rough_pairs_eq, bias, ← sub_sub]
  exact bridge N

theorem transfer :
    ∀ᶠ N : ℕ in atTop, Even N → bias N ≤ -0.17814 * theta N →
      0.90 * theta N ≤ ((pairs N).card : ℝ) := by
  filter_upwards [lower_decimal] with N h he hb
  linarith only [pair_identity N, h he, hb]

theorem transfer_variable (N : ℕ) (c : ℝ)
    (hc : c * theta N ≤ ((hits N).card : ℝ))
    (hb : bias N ≤ (c - 1.8) * theta N) :
    0.90 * theta N ≤ ((pairs N).card : ℝ) := by
  linarith only [pair_identity N, hc, hb]
end QuarterFifth

#print axioms QuarterFifth.lower_decimal
#print axioms QuarterFifth.pair_identity
#print axioms QuarterFifth.transfer
#print axioms QuarterFifth.transfer_variable
