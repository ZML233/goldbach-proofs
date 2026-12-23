import Conjectures.TriangleLogSaving.Fb09.Defs
import Conjectures.TriangleLogSaving.Fb09.Primorial
import Conjectures.TriangleLogSaving.Fb09.Constants
import Conjectures.TriangleLogSaving.Fb09.MertensSharp
import Conjectures.TriangleLogSaving.Fb09.SemiprimeCore
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz

noncomputable section

namespace Fb09

open scoped Classical

private lemma thetaAPCount_eq_thetaAP {y W s : ℕ} (hs : s < W) :
    thetaAPCount y W s = LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP (y : ℝ) W s := by
  rw [thetaAPCount, LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP_eq_sum_Ioc]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast,
    Nat.ModEq, Nat.mod_eq_of_lt hs]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, hmod⟩
    exact ⟨⟨by omega, h2⟩, hp, hmod⟩
  · rintro ⟨⟨h1, h2⟩, hp, hmod⟩
    exact ⟨⟨by omega, h2⟩, hp, hmod⟩

private lemma center_even {k : ℕ} (hk : 1 ≤ k) (h : ℕ) : Even (center k h) := by
  refine ⟨2 ^ (k - 1) + h, ?_⟩
  unfold center X
  have hk1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk1, pow_succ]
  ring

private lemma eventually_X_ge (N₀ : ℕ) : ∀ᶠ k : ℕ in Filter.atTop, N₀ ≤ X k := by
  filter_upwards [Filter.eventually_ge_atTop N₀] with k hk
  exact le_trans hk (le_of_lt Nat.lt_two_pow_self)

private lemma eventually_W_cube_le_X : ∀ᶠ k : ℕ in Filter.atTop, (W k) ^ 3 ≤ X k := by
  filter_upwards [W_le_L_sq, log_pow_le_X_rpow 6 1 one_pos] with k hW hL
  have hW0 : (0 : ℝ) ≤ (W k : ℝ) := Nat.cast_nonneg _
  have h1 : (W k : ℝ) ^ (3 : ℕ) ≤ ((L k) ^ 2) ^ (3 : ℕ) :=
    pow_le_pow_left₀ hW0 hW 3
  have h2 : ((L k) ^ 2) ^ (3 : ℕ) = (L k) ^ (6 : ℝ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h3 : (X k : ℝ) ^ (1 : ℝ) = (X k : ℝ) := Real.rpow_one _
  have h4 : ((W k ^ 3 : ℕ) : ℝ) ≤ (X k : ℝ) := by
    calc ((W k ^ 3 : ℕ) : ℝ)
        = (W k : ℝ) ^ (3 : ℕ) := by push_cast; rfl
      _ ≤ ((L k) ^ 2) ^ (3 : ℕ) := h1
      _ = (L k) ^ (6 : ℝ) := h2
      _ ≤ (X k : ℝ) ^ (1 : ℝ) := hL
      _ = (X k : ℝ) := h3
  exact_mod_cast h4

private lemma eight_mul_sq_pow_quarter_le_X {k : ℕ} (hk : 6 ≤ k) :
    8 * (2 ^ (k / 4)) ^ 2 ≤ X k := by
  unfold X
  have hrew : 8 * (2 ^ (k / 4)) ^ 2 = 2 ^ (3 + (k / 4) * 2) := by
    rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  rw [hrew]
  exact Nat.pow_le_pow_right (by omega) (by omega)

private lemma eight_hundred_le_pow_quarter {k : ℕ} (hk : 40 ≤ k) :
    800 ≤ 2 ^ (k / 4) := by
  have h10 : 2 ^ 10 ≤ 2 ^ (k / 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h800 : 800 ≤ 2 ^ 10 := by norm_num
  omega

private lemma L_div_eight_le_log_pow_quarter {k : ℕ} (hk : 8 ≤ k) :
    L k / 8 ≤ Real.log ((2 ^ (k / 4) : ℕ) : ℝ) := by
  rw [L_eq k, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hnat : k ≤ 8 * (k / 4) := by omega
  have hreal : (k : ℝ) ≤ 8 * ((k / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith only [hreal, hlog2]

private lemma thetaAP_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ y s : ℕ, 2 ^ (k / 4) ≤ y → s < W k → Nat.Coprime s (W k) →
        |thetaAPCount y (W k) s - (y : ℝ) / ((W k).totient : ℝ)| ≤
          ((1 : ℝ) / 10000) * ((y : ℝ) / ((W k).totient : ℝ)) := by
  obtain ⟨C, hC, c, hc, hSW⟩ :=
    LixiangAnalyticNumberTheory.PrimeDistribution.siegelWalfisz_thetaAP
      LixiangAnalyticNumberTheory.PrimeDistribution.siegelWalfisz 3 (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 40, tendsto_L.eventually_ge_atTop 40000, W_le_L_sq,
    exp_neg_sqrt_L_mul_pow_le (c / 3) (by positivity) 2 ((1 / 10000 : ℝ) / C) (by positivity)]
    with k hk hL hWle hexp
  intro y s hy hs hcs
  have hM800 : 800 ≤ 2 ^ (k / 4) := eight_hundred_le_pow_quarter hk
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 2 ≤ y by omega)
  have hW1 : 1 ≤ W k := W_pos k
  have hlogM : L k / 8 ≤ Real.log ((2 ^ (k / 4) : ℕ) : ℝ) :=
    L_div_eight_le_log_pow_quarter (by omega)
  have hMpos : (0 : ℝ) < ((2 ^ (k / 4) : ℕ) : ℝ) := by positivity
  have hlogy : L k / 8 ≤ Real.log (y : ℝ) :=
    le_trans hlogM (Real.log_le_log hMpos (by exact_mod_cast hy))
  have hW_le_log3 : (W k : ℝ) ≤ Real.log (y : ℝ) ^ (3 : ℝ) := by
    have hL512 : 512 ≤ L k := by linarith only [hL]
    have hsq_le_cube : (L k) ^ 2 ≤ (L k / 8) ^ 3 := by
      have hdiff : (L k / 8) ^ 3 - (L k) ^ 2 = (L k) ^ 2 * (L k - 512) / 512 := by ring
      have hnn : 0 ≤ (L k) ^ 2 * (L k - 512) / 512 := by
        have hsub : 0 ≤ L k - 512 := by linarith only [hL512]
        positivity
      linarith only [hdiff, hnn]
    have hcube_le : (L k / 8) ^ (3 : ℕ) ≤ Real.log (y : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by linarith only [hL]) hlogy 3
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans hWle (le_trans hsq_le_cube hcube_le)
  have hsw := hSW (y : ℝ) (W k) s hy2 hW1 hW_le_log3 hcs
  rw [thetaAPCount_eq_thetaAP hs]
  have hsqrt : Real.sqrt (L k) / 3 ≤ Real.sqrt (Real.log (y : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : (Real.sqrt (L k) / 3) ^ 2 = L k / 9 := by
      rw [div_pow, Real.sq_sqrt (by linarith only [hL])]
      norm_num
    linarith only [hsq, hlogy, hL]
  have hexp_le :
      Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) ≤ Real.exp (-(c / 3) * Real.sqrt (L k)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [hc, hsqrt]
  have htot_le : ((W k).totient : ℝ) ≤ (L k) ^ 2 :=
    le_trans (by exact_mod_cast Nat.totient_le (W k)) hWle
  have hexp2 : (L k) ^ 2 * Real.exp (-(c / 3) * Real.sqrt (L k)) ≤ (1 / 10000 : ℝ) / C := by
    have h2 : (L k) ^ (2 : ℝ) = (L k) ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [h2] at hexp
  have hcoef :
      C * ((W k).totient : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) ≤ 1 / 10000 := by
    have h1 :
        ((W k).totient : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) ≤
          (L k) ^ 2 * Real.exp (-(c / 3) * Real.sqrt (L k)) :=
      mul_le_mul htot_le hexp_le (Real.exp_pos _).le (sq_nonneg _)
    have h2 :
        C * (((W k).totient : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))) ≤
          C * ((1 / 10000 : ℝ) / C) :=
      mul_le_mul_of_nonneg_left (le_trans h1 hexp2) hC.le
    have h3 : C * ((1 / 10000 : ℝ) / C) = 1 / 10000 := mul_div_cancel₀ _ hC.ne'
    linarith only [h2, h3]
  have hφpos : (0 : ℝ) < ((W k).totient : ℝ) := Nat.cast_pos.mpr (W_totient_pos k)
  have hypos : (0 : ℝ) < (y : ℝ) := by linarith only [hy2]
  have hstep :
      C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) =
        (C * ((W k).totient : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))) *
          ((y : ℝ) / ((W k).totient : ℝ)) := by
    field_simp [hφpos.ne']
  have hmul := mul_le_mul_of_nonneg_right hcoef (div_nonneg hypos.le hφpos.le)
  linarith only [hsw, hstep, hmul]

private lemma primeAP_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ δAP : ℝ, 0 ≤ δAP ∧ δAP ≤ 1 / 800 ∧ PrimeAPBound (2 ^ (k / 4)) (W k) δAP := by
  filter_upwards [Filter.eventually_ge_atTop 40, tendsto_L.eventually_ge_atTop 40000,
    thetaAP_eventually] with k hk hL htheta
  have hM800 : 800 ≤ 2 ^ (k / 4) := eight_hundred_le_pow_quarter hk
  have hAP :=
    primeAP_of_thetaAP (by omega : 2 ≤ 2 ^ (k / 4)) (W_pos k)
      (by norm_num : (0 : ℝ) ≤ 1 / 10000) htheta
  have hlogM : 5000 ≤ Real.log ((2 ^ (k / 4) : ℕ) : ℝ) := by
    have h1 := L_div_eight_le_log_pow_quarter (by omega : 8 ≤ k)
    linarith only [h1, hL]
  have hlogM_pos : 0 < Real.log ((2 ^ (k / 4) : ℕ) : ℝ) := by linarith only [hlogM]
  refine ⟨_, by positivity, ?_, hAP⟩
  have hdiv : 2 / Real.log ((2 ^ (k / 4) : ℕ) : ℝ) ≤ 2 / 5000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogM
  linarith only [hdiv]

private lemma weightedMertensBound_of_ge {α β ε : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → WeightedMertensBound n α β ε := by
  obtain ⟨N₁, hN₁⟩ := Fb09.Sharp.sum_inv_primes_weighted_log α β hα hαβ hβ ε hε
  refine ⟨max 2 N₁, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  unfold WeightedMertensBound weightedPrimeSum mertensIntegral
  rw [primeRange_eq_Ioc_filter_prime hn2 hβ]
  exact hN₁ n hn1

theorem hitXSet_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.range (H k + 1), ∀ r < W k, Nat.Coprime r (W k) →
        |((hitXSet (center k h) (W k) r).card : ℝ) -
            Real.log (4 / 3) * ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))| ≤
          ((1 : ℝ) / 100) * ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))) := by
  obtain ⟨N₀, hWM⟩ :=
    weightedMertensBound_of_ge (α := 1 / 3) (β := 2 / 5) (ε := 1 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 40, tendsto_L.eventually_ge_atTop 6400,
    eventually_X_ge (max 1024 N₀), eventually_W_cube_le_X, primeAP_eventually]
    with k hk hL hX hW3 hAP
  rcases hAP with ⟨δAP, hδAP0, hδAP, hPrimeAP⟩
  intro h _ r hr hcr
  have hXn : X k ≤ center k h := Nat.le_add_right (X k) (2 * h)
  have hn1024 : 1024 ≤ center k h := le_trans (le_trans (le_max_left _ _) hX) hXn
  have hnN0 : N₀ ≤ center k h := le_trans (le_trans (le_max_right _ _) hX) hXn
  have hlogn : 3200 ≤ Real.log (center k h : ℝ) := by
    have hXpos : (0 : ℝ) < (X k : ℝ) := by
      unfold X
      positivity
    have hle : L k ≤ Real.log (center k h : ℝ) := Real.log_le_log hXpos (by exact_mod_cast hXn)
    linarith only [hL, hle]
  have hres :=
    hitXSet_asymptotic_001 (M := 2 ^ (k / 4))
      (center_even (by omega) h) hn1024 (W_pos k) (le_trans hW3 hXn) hr hcr
      (le_trans (by norm_num) (eight_hundred_le_pow_quarter hk))
      (le_trans (eight_mul_sq_pow_quarter_le_X (by omega)) hXn)
      hlogn hδAP0 (by linarith only [hδAP]) (by norm_num) (by norm_num)
      hPrimeAP (hWM (center k h) hnN0)
  simpa only [mul_div_assoc] using hres

theorem highXSet_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.range (H k + 1), ∀ r < W k, Nat.Coprime r (W k) →
        |((highXSet (center k h) (W k) r).card : ℝ) -
            Real.log (3 / 2) * ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))| ≤
          ((1 : ℝ) / 100) * ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))) := by
  obtain ⟨N₁, hWM1⟩ :=
    weightedMertensBound_of_ge (α := 2 / 5) (β := 499 / 1000) (ε := 1 / 800)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₂, hWM2⟩ :=
    weightedMertensBound_of_ge (α := 499 / 1000) (β := 1 / 2) (ε := 1 / 800)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 40, tendsto_L.eventually_ge_atTop 6400,
    eventually_X_ge (max 1024 (max N₁ N₂)), eventually_W_cube_le_X, primeAP_eventually]
    with k hk hL hX hW3 hAP
  rcases hAP with ⟨δAP, hδAP0, hδAP, hPrimeAP⟩
  intro h _ r hr hcr
  have hXn : X k ≤ center k h := Nat.le_add_right (X k) (2 * h)
  have hn1024 : 1024 ≤ center k h := le_trans (le_trans (le_max_left _ _) hX) hXn
  have hnN1 : N₁ ≤ center k h :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX) hXn
  have hnN2 : N₂ ≤ center k h :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX) hXn
  have hlogn : 6400 ≤ Real.log (center k h : ℝ) := by
    have hXpos : (0 : ℝ) < (X k : ℝ) := by
      unfold X
      positivity
    have hle : L k ≤ Real.log (center k h : ℝ) := Real.log_le_log hXpos (by exact_mod_cast hXn)
    linarith only [hL, hle]
  have hres :=
    highXSet_asymptotic_001 (M := 2 ^ (k / 4))
      (center_even (by omega) h) hn1024 (W_pos k) (le_trans hW3 hXn) hr hcr
      (eight_hundred_le_pow_quarter hk)
      (le_trans (eight_mul_sq_pow_quarter_le_X (by omega)) hXn)
      hlogn hδAP0 hδAP (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hPrimeAP (hWM1 (center k h) hnN1) (hWM2 (center k h) hnN2)
  simpa only [mul_div_assoc] using hres

end Fb09
