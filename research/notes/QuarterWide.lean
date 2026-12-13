import QuarterLayers

/- Adapted from goldbach-proofs RoughFifthSemiprimeFirstBand201.Core (Apache-2.0)
   and RoughRefuteSemiprimes in Refute381823bab84c203ff962aeb2.
   Use the closed middle half, the entire (.20,.21] band, and asymptotic
   Mertens. The sole external premise matches RoughFifthSemiprimeFirstBand201.Dep002. -/
namespace QuarterFifth.Wide
open Filter Finset RoughRefuteSemiprimes
open scoped Topology Classical

noncomputable def small (N : ℕ) := (hits N).filter fun p =>
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ N-p = q*r ∧ q^100 ≤ N^21

theorem band_mass :
    ∀ᶠ N : ℕ in atTop, primeRecPrefix ((N:ℝ)^(21/100 : ℝ)) -
      primeRecPrefix ((N:ℝ)^(1/5 : ℝ)) ≤ 0.0488 := by
  have hu : Tendsto (fun N : ℕ => (N:ℝ)^(21/100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun N : ℕ => (N:ℝ)^(1/5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have herr : Tendsto Mertens.E₂p atTop (𝓝 (0 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hlog : Real.log (21/20) < 0.0488 := by
    have h := Real.log_div_le_sum_range_add (x := 1/41) (by norm_num) (by norm_num) 2
    rw [show (1 + (1/41 : ℝ)) / (1 - 1/41) = 21/20 by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  have he := ((herr.comp hu).sub (herr.comp hl)).eventually
    (gt_mem_nhds (show (0:ℝ)-0 < 0.0488 - Real.log (21/20) by linarith))
  filter_upwards [he, eventually_ge_atTop 2] with N h hn
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hpos : (0:ℝ) < N := by linarith
  have hL := Real.log_pos hn'
  have hd : Real.log (Real.log ((N:ℝ)^(21/100 : ℝ))) -
      Real.log (Real.log ((N:ℝ)^(1/5 : ℝ))) = Real.log (21/20) := by
    rw [Real.log_rpow hpos, Real.log_rpow hpos, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  simp only [Function.comp_apply] at h
  unfold primeRecPrefix
  rw [Mertens.sum_prime_div_eq, Mertens.sum_prime_div_eq]
  linarith only [hd,h]

def SieveInput : Prop := (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sstar : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let rho : ℕ → ℝ := fun e => ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ (e : ℕ) (b : ℤ) (σ : ℤ), 1 ≤ e → b ≠ 0 → Nat.Coprime e (Int.natAbs b) → Even (b * (e:ℤ)) → (σ = 1 ∨ σ = -1) →
        (((Finset.range (Nat.floor X + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e:ℤ) * (q:ℤ))))).card : ℝ) ≤ (4 + ε) * Sstar b * rho e * X / (Real.log X)^2)

set_option maxHeartbeats 1500000 in
theorem upper (hSieveInput : SieveInput) :
    ∀ᶠ N : ℕ in atTop, Even N → ((small N).card : ℝ) ≤ 0.472 * theta N := by
  classical
  set C₂ : ℝ := ∏' t : ℕ, if t.Prime ∧ 2 < t then 1 - 1/((t:ℝ)-1)^2 else 1
  have hC₂_nonneg : 0 ≤ C₂ := by
    apply tprod_nonneg
    intro t
    split_ifs with ht
    · have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.2
      have h1 : (1 : ℝ) ≤ ((t : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((t : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    · norm_num
  obtain ⟨X0, hSieve⟩ := hSieveInput (1 / 100 : ℝ) (by norm_num)
  set X0' : ℝ := max 1 X0
  let N₀ : ℕ := max 4 (max (Nat.ceil (Real.exp (10 ^ 7 : ℝ))) (Nat.ceil ((2 * X0') ^ 3)))
  filter_upwards [band_mass, eventually_ge_atTop N₀] with N hband hN hNeven
  have hN_ge4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge_exp : Real.exp (10 ^ 7 : ℝ) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (10 ^ 7 : ℝ)) ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hN_ge_X0 : (2 * X0') ^ 3 ≤ (N : ℝ) := by
    have h1 : Nat.ceil ((2 * X0') ^ 3) ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : (10 ^ 7 : ℝ) ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  set x1 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 5)
  set x2 : ℝ := (N : ℝ) ^ ((21 : ℝ) / 100)
  have hx1_pos : 0 < x1 := Real.rpow_pos_of_pos hN_pos _
  have hx2_pos : 0 < x2 := Real.rpow_pos_of_pos hN_pos _
  have hlog_x1 : Real.log x1 = (1 / 5 : ℝ) * L := by
    dsimp only [x1, L]; rw [Real.log_rpow hN_pos]
  have hlog_x2 : Real.log x2 = (21 / 100 : ℝ) * L := by
    dsimp only [x2, L]; rw [Real.log_rpow hN_pos]
  have hx1_gt15 : (10 : ℝ) ^ (15 : ℕ) < x1 := by
    have hlog10 : Real.log (10 : ℝ) < 3 := by
      have h10 : (10 : ℝ) = 2 * 5 := by norm_num
      have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have h5 : Real.log 5 < 2 := by
        have hlt : (5 : ℝ) < Real.exp 2 := by
          have : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
      rw [h10, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hlog_lt : Real.log ((10 : ℝ) ^ (15 : ℕ)) < Real.log x1 := by
      rw [Real.log_pow, hlog_x1]
      norm_num only [Nat.cast_ofNat]
      linarith
    exact (Real.log_lt_log_iff (by positivity) hx1_pos).mp hlog_lt
  have hx1_le_x2 : x1 ≤ x2 := Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
  have hx2_lt_N3 : x2 < (N : ℝ) / 4 := by
    have hlog_lt : Real.log x2 < Real.log ((N : ℝ) / 4) := by
      rw [hlog_x2, Real.log_div hN_pos.ne' (by norm_num)]
      have hlog3 : Real.log (4 : ℝ) ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith
    exact (Real.log_lt_log_iff hx2_pos (by positivity)).mp hlog_lt
  set C : Finset ℕ := (Finset.range N).filter (fun p => p.Prime ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧
    1 < N-p ∧ N < (N-p).minFac^5)
  set Sbad : Finset ℕ := C.filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
    N-p = q*r ∧ q^100 ≤ N^21)
  set Q : Finset ℕ := (Finset.range (Nat.floor x2 + 1)).filter
    (fun q => q.Prime ∧ x1 < (q : ℝ) ∧ Nat.Coprime q N)
  set inner : ℕ → Finset ℕ := fun q =>
    (Finset.range (Nat.floor ((3 / 4 : ℝ) * (N : ℝ) / (q : ℝ)) + 1)).filter
      (fun r => r.Prime ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1 : ℤ) * (q : ℤ) * (r : ℤ))))
  have hsub : Sbad ⊆ Q.biUnion (fun q => (inner q).image (fun r => N - q*r)) := by
    intro p hp
    simp only [Sbad, C, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hpN, hpPrime, hN3p, h3p2N, h1Np, hminFac⟩, q, r, hqP, hrP, hqr, hNp, hqpow⟩
    have hq_dvd : q ∣ N - p := ⟨r, hNp⟩
    have hmin_le_q : (N-p).minFac ≤ q := Nat.minFac_le_of_dvd hqP.two_le hq_dvd
    have hN_lt_q5 : N < q^5 := hminFac.trans_le (Nat.pow_le_pow_left hmin_le_q 5)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    have hx1_lt_q : x1 < (q : ℝ) := by
      have h1 : (N : ℝ) < (q : ℝ) ^ (5 : ℕ) := by exact_mod_cast hN_lt_q5
      have h2 := Real.rpow_lt_rpow hN_pos.le h1 (by norm_num : (0 : ℝ) < 1/5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le] at h2
      norm_num at h2
      exact h2
    have hq_le_x2 : (q : ℝ) ≤ x2 := by
      have h1 : (q : ℝ) ^ (100 : ℕ) ≤ (N : ℝ) ^ (21 : ℕ) := by exact_mod_cast hqpow
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1/100)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le] at h2
      norm_num at h2
      exact h2
    have hq_cop : Nat.Coprime q N := by
      rw [hqP.coprime_iff_not_dvd]
      intro hqN
      have hq_dvd_p : q ∣ p := by
        have hsum : (N-p)+p=N := Nat.sub_add_cancel hpN.le
        exact (Nat.dvd_add_right hq_dvd).mp (by rwa [hsum])
      have hqp : q=p := (Nat.prime_dvd_prime_iff_eq hqP hpPrime).mp hq_dvd_p
      have hq_lt_N3 := hq_le_x2.trans_lt hx2_lt_N3
      have hp_gt : (N : ℝ)/4 ≤ p := by
        have hh : (N : ℝ) ≤ 4*(p : ℝ) := by exact_mod_cast hN3p
        linarith
      rw [hqp] at hq_lt_N3
      linarith
    have hq_mem : q ∈ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hq_le_x2), hqP, hx1_lt_q, hq_cop⟩
    have hr_mem : r ∈ inner q := by
      simp only [inner, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hrP, ?_⟩
      · apply Nat.lt_succ_of_le
        apply Nat.le_floor
        rw [le_div_iff₀ hq_pos]
        have h1 : (N : ℝ) ≤ 4*(p : ℝ) := by exact_mod_cast hN3p
        have h2 : ((N-p : ℕ) : ℝ) = (N : ℝ)-(p : ℝ) := Nat.cast_sub hpN.le
        have h3 : (q : ℝ)*(r : ℝ) = ((N-p : ℕ) : ℝ) := by exact_mod_cast hNp.symm
        linarith
      · have heq : (N : ℤ)+(-1 : ℤ)*(q : ℤ)*(r : ℤ) = (p : ℤ) := by
          have hc : ((N-p : ℕ) : ℤ) = (q : ℤ)*(r : ℤ) := by exact_mod_cast hNp
          rw [Int.ofNat_sub hpN.le] at hc
          linarith
        rw [heq, Int.toNat_natCast]
        exact hpPrime
    apply Finset.mem_biUnion.mpr
    refine ⟨q, hq_mem, Finset.mem_image.mpr ⟨r, hr_mem, ?_⟩⟩
    rw [← hNp, Nat.sub_sub_self hpN.le]
  have hcard_le : (Sbad.card : ℝ) ≤ ∑ q ∈ Q, ((inner q).card : ℝ) := by
    have hnat : Sbad.card ≤ ∑ q ∈ Q, (inner q).card := by
      calc Sbad.card
          ≤ (Q.biUnion (fun q => (inner q).image (fun r => N-q*r))).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ Q, ((inner q).image (fun r => N-q*r)).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Q, (inner q).card := Finset.sum_le_sum fun q _ => Finset.card_image_le
    exact_mod_cast hnat
  set D_N : ℝ := ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2)
  have hD_nonneg : 0 ≤ D_N := by
    apply Finset.prod_nonneg
    intro t ht
    have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (Finset.mem_filter.mp ht).2
    exact div_nonneg (by linarith) (by linarith)
  set H_N : ℝ := 2*C₂*D_N*(N : ℝ)/L^2
  have hH_nonneg : 0 ≤ H_N := by dsimp only [H_N]; positivity
  have hinner_le : ∀ q ∈ Q, ((inner q).card : ℝ) ≤ (483/100 : ℝ)*H_N*(1/(q : ℝ)) := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨hq_rng,hqP,hx1_q,hq_cop⟩
    have hq_le_x2 : (q : ℝ) ≤ x2 :=
      le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hq_rng) (Nat.floor_le hx2_pos.le)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    set X : ℝ := (3/4 : ℝ)*(N : ℝ)/(q : ℝ)
    have hX_ge_pow : (3/4 : ℝ)*(N : ℝ)^(79/100 : ℝ) ≤ X := by
      dsimp only [X]
      rw [le_div_iff₀ hq_pos]
      have hm : (N : ℝ)^(79/100 : ℝ)*(q : ℝ) ≤ N := by
        calc _ ≤ (N : ℝ)^(79/100 : ℝ)*(N : ℝ)^(21/100 : ℝ) :=
              mul_le_mul_of_nonneg_left hq_le_x2 (by positivity)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith
    have hX_ge_X0 : X0 ≤ X := by
      have hX0'_pos : 0 < X0' := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) (le_max_left _ _)
      have hN13 : 2*X0' ≤ (N : ℝ)^((1 : ℝ)/3) := by
        have h1 := Real.rpow_le_rpow (by positivity) hN_ge_X0 (by norm_num : (0 : ℝ) ≤ 1/3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      have hp : (N : ℝ)^((1 : ℝ)/3) ≤ (N : ℝ)^(79/100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
      have hh : X0 ≤ X0' := le_max_right _ _
      linarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge_pow
    have hlogX_ge : (7899/10000 : ℝ)*L ≤ Real.log X := by
      have h1 := Real.log_le_log (by positivity : 0 < (3/4 : ℝ)*(N : ℝ)^(79/100 : ℝ)) hX_ge_pow
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
      have h34 : (-1:ℝ) < Real.log (3/4) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3), show Real.log (4/3) = -Real.log (3/4) by rw [← Real.log_inv]; norm_num]
      linarith
    have hsieve := hSieve X hX_ge_X0 q (N : ℤ) (-1) hqP.pos
      (by exact_mod_cast (show N≠0 by omega))
      (by rw [Int.natAbs_natCast]; exact hq_cop)
      (by rcases hNeven with ⟨k,hk⟩; refine ⟨(k : ℤ)*(q : ℤ), ?_⟩; rw [hk]; push_cast; ring)
      (Or.inr rfl)
    have hq2 : 2 < q := by
      have hh : (2 : ℝ) < q := lt_trans (by linarith [hx1_gt15]) hx1_q
      exact_mod_cast hh
    have hrho : (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2)) ≤ (10001/10000 : ℝ) := by
      rw [hqP.primeFactors]
      simp only [Finset.filter_singleton, hq2, ite_true, Finset.prod_singleton]
      rw [div_le_iff₀ (by
        have hh : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
        linarith)]
      linarith [hx1_gt15]
    have hrho_nonneg : 0 ≤ ∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2) := by
      apply Finset.prod_nonneg
      intro t ht
      have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (Finset.mem_filter.mp ht).2
      exact div_nonneg (by linarith) (by linarith)
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hlogX_ge
    have hdiv : 1/(Real.log X)^2 ≤ 1/((7899/10000 : ℝ)*L)^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact sq_le_sq' (by linarith) hlogX_ge
    have hsieve_rw : ((inner q).card : ℝ) ≤ (4+1/100 : ℝ)*(2*C₂*D_N)*
      (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2))*X/(Real.log X)^2 := by
      dsimp only [inner,X,D_N,C₂] at hsieve ⊢
      rw [Int.natAbs_natCast] at hsieve
      exact hsieve
    have hstep : ((inner q).card : ℝ) ≤ (4+1/100 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X/((7899/10000 : ℝ)*L)^2 := by
      calc _ ≤ (4+1/100 : ℝ)*(2*C₂*D_N)*
            (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2))*X*(1/(Real.log X)^2) := by
              rw [mul_one_div]; exact hsieve_rw
        _ ≤ (4+1/100 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X*(1/((7899/10000 : ℝ)*L)^2) := by
              gcongr
        _ = _ := by ring
    have heq : (4+1/100 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X/((7899/10000 : ℝ)*L)^2 =
        ((4+1/100 : ℝ)*(10001/10000 : ℝ)*(3/4 : ℝ)/(7899/10000 : ℝ)^2)*(H_N*(1/(q : ℝ))) := by
      dsimp only [X,H_N]
      field_simp [hq_pos.ne',hL_pos.ne']
    rw [heq] at hstep
    have hc : (4+1/100 : ℝ)*(10001/10000 : ℝ)*(3/4 : ℝ)/(7899/10000 : ℝ)^2 ≤ 483/100 := by norm_num
    exact hstep.trans (by nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ H_N*(1/(q : ℝ)) by positivity)])
  have hQ_sum : ∑ q ∈ Q, (1 : ℝ)/(q : ℝ) ≤ (0.0488 : ℝ) := by

    let S := fun x : ℝ => (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime
    have hs : S x1 ⊆ S x2 := Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hx1_le_x2))
    have hsubQ : Q ⊆ S x2 \ S x1 := by
      intro q hq
      obtain ⟨hr,hp,hl,_⟩ := Finset.mem_filter.mp hq
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, Nat.lt_succ_iff.mp (mem_range.mp hr)⟩,hp⟩,?_⟩
      intro ht
      have hlow := (mem_Ioc.mp (mem_filter.mp ht).1).2
      exact (not_le.mpr hl) ((Nat.cast_le.mpr hlow).trans (Nat.floor_le hx1_pos.le))
    change (∑ p ∈ S x2, (1:ℝ)/p) - (∑ p ∈ S x1, (1:ℝ)/p) ≤ 0.0488 at hband
    rw [← sum_sdiff hs, add_sub_cancel_right] at hband
    exact (sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)).trans hband
  have hupper : (Sbad.card : ℝ) ≤ ((483/100 : ℝ)*(0.0488 : ℝ))*H_N := by
    calc _ ≤ ∑ q ∈ Q, ((inner q).card : ℝ) := hcard_le
      _ ≤ ∑ q ∈ Q, (483/100 : ℝ)*H_N*(1/(q : ℝ)) := Finset.sum_le_sum hinner_le
      _ = (483/100 : ℝ)*H_N*(∑ q ∈ Q, (1 : ℝ)/(q : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ (483/100 : ℝ)*H_N*(0.0488 : ℝ) := mul_le_mul_of_nonneg_left hQ_sum (by positivity)
      _ = _ := by ring

  change (Sbad.card : ℝ) ≤ 0.472 * (H_N / 2)
  linarith only [hupper, hH_nonneg]

end QuarterFifth.Wide
#print axioms QuarterFifth.Wide.band_mass
#print axioms QuarterFifth.Wide.upper
