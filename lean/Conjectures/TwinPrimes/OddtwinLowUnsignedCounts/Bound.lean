import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseError
import Mathlib
import Conjectures.TwinPrimes.OddtwinLowUnsignedCounts.Single
/- Adapted from the Goldbach project DswLeastPrimeSignedBand, SingleRow and DoubleRow.
The cutoff interval may vary with n within fixed exterior margins. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace SmallL
open DswLeastPrime
noncomputable section
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem target_real_subband_bound_power (p : ℕ) (d u U ε : ℝ)
    (hd0 : 0 < d) (hu : 0 ≤ u) (h4d : 4*d < 1+u) (huU : u < U) (hU : U < 1 / 2)
    (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ rho : Poly → ℝ, (∀ D, |rho D| ≤ 1) →
    ∀ u_l U_r : ℝ, u ≤ u_l → U_r ≤ U →
    |BoxBase.targetRealSum rho d u_l U_r y n a h f| ≤
      (ε * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hu0 : 0 ≤ u := by linarith
  have hd1 : d < 1 := by linarith
  obtain ⟨k_d, hk_d, hdouble⟩ :=
    PeelingBase.double_row_subset_bound (p * 8 + 5) (by omega) d u U (ε / 3) hd0 hu0 huU hU hd2U (by positivity)
  obtain ⟨k_s,hk_s,hsingle⟩ := single_row_subset_bound_power p d u U (ε / 3) hd0 hu0 huU hU h4d (by positivity)
  let k : ℝ := min (min k_d k_s) (1 / 2)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_d : κ < k_d := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_s : κ < k_s := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨N_s,hN_s⟩ := hsingle κ hκ0 hκ_s
  have hκ_half : κ < 1 / 2 := hκk.trans_le (min_le_right _ _)
  obtain ⟨N_d, hN_d⟩ := hdouble κ hκ0 hκ_d
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hc_err : 0 < (ε / 3) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4) := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt ((2 : ℝ) ^ Q * 6 / ((ε / 3) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 4)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max (max N_d N_s) (max N_y 2), fun n hn => ?_⟩
  have hn_d : N_d ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_s : N_s ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf rho hrho u_l U_r hul hUr
  have hy1 : 1 ≤ y := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hk1 : κ ≤ 1 := by linarith
      nlinarith only [hk1, hn0]
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_ge_Y : Y_err ≤ y := by
    have hc : ((Y_err : ℝ) + 1) / κ ≤ (⌈((Y_err : ℝ) + 1) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    have h1 : ((Y_err : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_err : ℝ) + 1) / κ⌉₊ ≤ n by omega))
    have h2 : (Y_err : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith)
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by
      unfold M_Q; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      nlinarith only [h2, h3, Nat.cast_nonneg (α := ℝ) Q]
    exact_mod_cast h4
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
  have hdiff := BoxBase.targetRealSum_sub_relaxed_le rho hrho (u := u_l) (U := U_r) (by omega : 0 < n) hd0 hd1
    (hUr.trans_lt hU) ha hh0 hh_top hQ_div f hf
  have hsub : degRange u_l U_r n ⊆ degRange u U n := by
    intro u' hu'
    obtain ⟨hr, hl1, hr1⟩ := mem_filter.mp hu'
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mem_filter.mpr ⟨hr, by nlinarith only [hl1, hul, hn0], by nlinarith only [hr1, hUr, hn0]⟩
  have hs := hN_s n hn_s a ha h hh0 hh_top f hf rho hrho (degRange u_l U_r n) hsub
  have hrel_eq :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, Weighted.relaxedCell rho d y n a h f v u') =
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u_l U_r n).filter (fun u' => u' ≤ v),
        Weighted.relaxedCell rho d y n a h f v u') +
      ∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u_l U_r n).filter (fun u' => v < u'),
        Weighted.relaxedCell rho d y n a h f v u' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not (degRange u_l U_r n)
      (fun u' => u' ≤ v) (fun u' => Weighted.relaxedCell rho d y n a h f v u')).symm
  have hd_b0 := hN_d n hn_d a ha h hh0 hh_top f hf rho hrho (degRange u_l U_r n) hsub
  have hκ96 : κ ^ (p * 8 + 5 - 5) = (κ ^ p) ^ 8 := by
    rw [← pow_mul, Nat.add_sub_cancel]
  have hd_b :
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u_l U_r n).filter (fun u' => v < u'),
        Weighted.relaxedCell rho d y n a h f v u'| ≤
      ((ε / 3) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    rwa [hκ96] at hd_b0
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hdiff_le :
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y ≤
      ((ε / 3) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
    have hav := avoid_lower_n hy1 hyn h
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith
    have h2 : (2 : ℝ) ^ Q * 6 ≤ ((C_err + 1 : ℕ) : ℝ) * ((ε / 3) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)) := by
      have hc := (div_lt_iff₀ hc_err).mp hC_err
      rw [Nat.cast_add, Nat.cast_one]
      have hge : (C_err : ℝ) ≤ (C_err : ℝ) + 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hge hc_err.le
      linarith
    have hcoef : (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y ≤
        (ε / 3) * ((κ ^ p) ^ 8 * κ ^ 2) * OddGoldbach.avoid y h := by
      rw [Pattern.Degree.tail, mul_one_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (4 * (n : ℝ) ^ 2)
            ≤ (n : ℝ) * (2 : ℝ) ^ Q * (6 * (n : ℝ)) * (4 * (n : ℝ) ^ 2) := by gcongr
        _ = 4 * ((2 : ℝ) ^ Q * 6) * (n : ℝ) ^ 4 := by ring
        _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * ((ε / 3) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4))) * (n : ℝ) ^ 4 := by gcongr
        _ = (ε / 3) * ((κ ^ p) ^ 8 * κ ^ 2) * (euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4) := by ring
        _ ≤ (ε / 3) * ((κ ^ p) ^ 8 * κ ^ 2) * (euler 1) ^ 2 * (𝓺 : ℝ) ^ y := by gcongr
    calc
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y
          = (𝓺 : ℝ) ^ n * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 3) * ((κ ^ p) ^ 8 * κ ^ 2) * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = (𝓺 : ℝ) ^ n * (((ε / 3) * (κ ^ p) ^ 8) * κ ^ 2 * OddGoldbach.avoid y h) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * (((ε / 3) * (κ ^ p) ^ 8) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = ((ε / 3) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have htri : |BoxBase.targetRealSum rho d u_l U_r y n a h f| ≤
      |BoxBase.targetRealSum rho d u_l U_r y n a h f -
        ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, Weighted.relaxedCell rho d y n a h f v u'| +
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, Weighted.relaxedCell rho d y n a h f v u'| := by
    have h1 := abs_sub_le (BoxBase.targetRealSum rho d u_l U_r y n a h f)
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, Weighted.relaxedCell rho d y n a h f v u') 0
    simpa only [sub_zero] using h1

  have hrel := (abs_add_le _ _).trans (add_le_add hs hd_b)
  rw [← hrel_eq] at hrel
  dsimp only [y] at htri hdiff hdiff_le hrel ⊢
  exact htri.trans ((add_le_add (hdiff.trans hdiff_le) hrel).trans_eq (by ring))


set_option maxRecDepth 8192 in
theorem target_bound_8256 (d u U ε : ℝ)
    (hd0 : 0 < d) (hu : 0 ≤ u) (h4d : 4*d < 1+u) (huU : u < U) (hU : U < 1 / 2)
    (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ W : Poly → ℝ, (∀ D, |W D| ≤ 1) →
    |BoxBase.targetRealSum W d u U y n a h f| ≤
      (ε * (κ ^ 1032) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  obtain ⟨k,hk,H⟩ := target_real_subband_bound_power (baseChar:=baseChar) 1032 d u U ε hd0 hu h4d huU hU hd2U hε
  refine ⟨k,hk,fun κ hκ hκk => ?_⟩
  obtain ⟨N,hN⟩ := H κ hκ hκk
  refine ⟨N,fun n hn => ?_⟩
  intro y a ha h hh ht f hf W hW
  exact hN n hn a ha h hh ht f hf W hW u U le_rfl le_rfl
end
end SmallL
