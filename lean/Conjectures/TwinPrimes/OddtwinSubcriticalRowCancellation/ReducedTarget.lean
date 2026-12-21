import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.ReducedSingle
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseError
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseDouble

namespace SubRectClosed

private lemma triangle_real (x y : ℝ) : |x - 0| ≤ |x - y| + |y - 0| := abs_sub_le x y 0

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem target_bound_power (p : ℕ) (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (h4d : 4 * d < 1 + u) (huU : u < U) (hU : U < 1 / 2)
    (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ W : Poly → ℝ, (∀ D, |W D| ≤ 1) →
    |BoxBase.targetRealSum W d u U y n a h f| ≤
      (ε * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd1 : d < 1 := by linarith only [h4d, huU, hU]
  obtain ⟨k₀, hk₀, hdouble⟩ :=
    BoxBase.double_row_subset_bound (p * 8 + 5) (by omega) d u U (ε / 4) hd0 hu0
      huU hU hd2U (by positivity)
  obtain ⟨k₁, hk₁, hsingle⟩ :=
    single_row_subset_bound p d u U (ε / 4) hd0 hu0 huU hU h4d (by positivity)
  refine ⟨min (min k₀ k₁) 1, by positivity, fun κ hκ0 hκk => ?_⟩
  obtain ⟨hκ, hκ1⟩ := lt_min_iff.mp hκk
  obtain ⟨hκa, hκb⟩ := lt_min_iff.mp hκ
  obtain ⟨N₀, hN₀⟩ := hdouble κ hκ0 hκa
  obtain ⟨N₁, hN₁⟩ := hsingle κ hκ0 hκb
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hc_err : 0 < (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4) := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt ((2 : ℝ) ^ Q * 6 / ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 4)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max N₁ (max N₀ (max N_y 1)), fun n hn => ?_⟩
  obtain ⟨hn₁, hn⟩ := max_le_iff.mp hn
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  intro y a ha h hh0 hh_top f hf W hW
  have hy1 : 1 ≤ y := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith only [h2])
  have hyn : y ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) hκ1.le)
  have hy_ge_Y : Y_err ≤ y := by
    have hc := Nat.le_ceil (((Y_err : ℝ) + 1) / κ)
    have hle : ⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    have h1 : ((Y_err : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_err : ℝ) + 1) / κ⌉₊ ≤ n by omega))
    have h2 : (Y_err : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith only [h2])
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith only [hprod, heq]
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by
      linarith only [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by
      unfold M_Q
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      nlinarith only [h2, h3, Nat.cast_nonneg (α := ℝ) Q]
    exact_mod_cast h4
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
  have hdiff := BoxBase.targetRealSum_sub_relaxed_le W hW (u := u) (U := U)
    (by omega : 0 < n) hd0 hd1 hU ha hh0 hh_top hQ_div f hf
  have hdouble_n := hN₀ n hn₀ a ha h hh0 hh_top f hf W hW (degRange u U n) (Finset.Subset.refl _)
  have hκpow : κ ^ (p * 8 + 5 - 5) = (κ ^ p) ^ 8 := by rw [Nat.add_sub_cancel, pow_mul]
  rw [hκpow] at hdouble_n
  have hsingle_n := hN₁ n hn₁ a ha h hh0 hh_top f hf W hW
    (degRange u U n) (Finset.Subset.refl _)
  have hrel :
      |∑ v ∈ primeDegRange d y n, ∑ t ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v t| ≤
      ((ε / 2) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have heq :
        (∑ v ∈ primeDegRange d y n, ∑ t ∈ degRange u U n,
          BoxBase.relaxedCell W d y n a h f v t) =
        (∑ v ∈ primeDegRange d y n, ∑ t ∈ (degRange u U n).filter (fun t => t ≤ v),
          BoxBase.relaxedCell W d y n a h f v t) +
        (∑ v ∈ primeDegRange d y n, ∑ t ∈ (degRange u U n).filter (fun t => v < t),
          BoxBase.relaxedCell W d y n a h f v t) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      simpa only [not_le] using
        (sum_filter_add_sum_filter_not (degRange u U n) (fun t => t ≤ v)
          (BoxBase.relaxedCell W d y n a h f v)).symm
    rw [heq]
    exact (abs_add_le _ _).trans
      ((add_le_add hsingle_n hdouble_n).trans_eq (by ring))
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hdiff_le :
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y ≤
      ((ε / 2) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
    have hav := avoid_lower_n hy1 hyn h
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith only [hn1']
    have h2 : (2 : ℝ) ^ Q * 6 ≤ ((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)) := by
      have hc := (div_lt_iff₀ hc_err).mp hC_err
      rw [Nat.cast_add, Nat.cast_one]
      have hge : (C_err : ℝ) ≤ (C_err : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      exact hc.le.trans (mul_le_mul_of_nonneg_right hge hc_err.le)
    have hcoef : (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y ≤
        (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * OddGoldbach.avoid y h := by
      rw [Pattern.Degree.tail, mul_one_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (4 * (n : ℝ) ^ 2)
            ≤ (n : ℝ) * (2 : ℝ) ^ Q * (6 * (n : ℝ)) * (4 * (n : ℝ) ^ 2) := by gcongr
        _ = 4 * ((2 : ℝ) ^ Q * 6) * (n : ℝ) ^ 4 := by ring
        _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4))) * (n : ℝ) ^ 4 := by gcongr
        _ = (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * (euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4) := by ring
        _ ≤ (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * (euler 1) ^ 2 * (𝓺 : ℝ) ^ y := by gcongr
    calc
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y
          = (𝓺 : ℝ) ^ n * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = (𝓺 : ℝ) ^ n * (((ε / 2) * (κ ^ p) ^ 8) * κ ^ 2 * OddGoldbach.avoid y h) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * (((ε / 2) * (κ ^ p) ^ 8) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = ((ε / 2) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have htri : |BoxBase.targetRealSum W d u U y n a h f| ≤
      |BoxBase.targetRealSum W d u U y n a h f -
        ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v u'| +
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v u'| := by
    have h1 := triangle_real (BoxBase.targetRealSum W d u U y n a h f)
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v u')
    simpa only [sub_zero] using h1
  dsimp only [y] at htri hdiff hdiff_le hrel ⊢
  exact htri.trans ((add_le_add (hdiff.trans hdiff_le) hrel).trans_eq (by ring))

set_option maxRecDepth 8192 in
theorem target_bound_8256 (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (h4d : 4 * d < 1 + u) (huU : u < U) (hU : U < 1 / 2)
    (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ W : Poly → ℝ, (∀ D, |W D| ≤ 1) →
    |BoxBase.targetRealSum W d u U y n a h f| ≤
      (ε * (κ ^ 1032) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h :=
  target_bound_power 1032 d u U ε hd0 hu0 h4d huU hU hd2U hε

end SubRectClosed
