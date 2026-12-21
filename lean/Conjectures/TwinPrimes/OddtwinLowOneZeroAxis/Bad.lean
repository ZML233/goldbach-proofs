import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.AxisDefs

namespace AxisProof

open OddCarrier Polynomial Finset Filter OddGoldbach DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma row_main {κ : ℝ} {n y : ℕ} (hk : 0 < κ) (hl : κ ≤ 1/2)
    (hn : 1 ≤ (n : ℝ)) (hy : 0 < (y : ℝ)) (hny : (κ / 2) * (n : ℝ) ≤ (y : ℝ)) :
    ((n : ℝ) + 1) * ((2 : ℝ)^5 * κ^5) / (y : ℝ) ≤ 128 * κ^3 := by
  have h : ((n : ℝ) + 1) * κ^2 ≤ 4 * (y : ℝ) := by
    calc
      _ ≤ (2 * (n : ℝ)) * κ := by
        have h1 : κ^2 ≤ κ := by nlinarith
        have h2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
        exact mul_le_mul h2 h1 (sq_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  rw [div_le_iff₀ hy]
  calc
    _ = 32 * κ^3 * (((n : ℝ) + 1) * κ^2) := by ring
    _ ≤ 32 * κ^3 * (4 * (y : ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private lemma bad_coef {κ : ℝ} {n y Q R : ℕ} (hk : 0 < κ)
    (hn : 1 ≤ (n : ℝ)) (hy : 1 ≤ y) (hyn : y ≤ n)
    (hR : 24 * (2 : ℝ)^Q ≤ (R : ℝ) * (κ^3 * (euler 1)^2))
    (hexp : (R : ℝ) * (n : ℝ)^3 ≤ (𝓺 : ℝ)^y) (h : Poly) :
    (2 : ℝ)^Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y ≤
      κ^3 * OddGoldbach.avoid y h := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith
  rw [Pattern.Degree.tail, mul_one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avoid_lower_n hy hyn h) (by positivity))
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2 : ℝ)^Q * (6 * (n : ℝ)) * (4 * (n : ℝ)^2) := by gcongr
    _ = (24 * (2 : ℝ)^Q) * (n : ℝ)^3 := by ring
    _ ≤ ((R : ℝ) * (κ^3 * (euler 1)^2)) * (n : ℝ)^3 :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = κ^3 * (euler 1)^2 * ((R : ℝ) * (n : ℝ)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

set_option maxHeartbeats 1000000 in
theorem caps (κ : ℝ) (hk : 0 < κ) (hl : κ ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop,
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
      h - C (1-a) * X^n ∈ vectors n →
      badCap n y a h + ((n : ℝ)+1) * rowCap n y κ h ≤
        200 * κ^3 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h := by
  let Q := ⌊1 / κ⌋₊
  let A := ⌈2 / κ⌉₊
  have he := euler_pos 1
  have hc : 0 < κ^3 * (euler 1)^2 := by positivity
  obtain ⟨R, hR⟩ := exists_nat_gt (24 * (2 : ℝ)^Q / (κ^3 * (euler 1)^2))
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (exp_uniform A R 3)
  filter_upwards [eventually_ge_atTop (max 1 (max A ⌈(Y : ℝ) / κ⌉₊)),
    rpow_tenth_eventually _ hc] with n hn htail
  intro y a ha h hh0 hh
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn1' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : 0 < (n : ℝ) := by linarith
  have hA : 2 / κ ≤ (A : ℝ) := Nat.le_ceil _
  have hnA : 2 / κ ≤ (n : ℝ) :=
    hA.trans (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hny : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := half_kappa_n_le_y hk hnA
  have hy0 : 0 < (y : ℝ) := lt_of_lt_of_le (by positivity) hny
  have hy : 1 ≤ y := Nat.cast_pos.mp hy0
  have hyn : y ≤ n := Nat.floor_le_of_le (by nlinarith : κ * (n : ℝ) ≤ (n : ℝ))
  have hYy : Y ≤ y := by
    have hYn : (Y : ℝ) / κ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    rw [div_le_iff₀ hk, mul_comm] at hYn
    exact Nat.le_floor hYn
  have hnAy : n ≤ A * y := by
    have h1 : (n : ℝ) ≤ (2 / κ) * (y : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      linarith
    exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right hA hy0.le)
  have hexp : (R : ℝ) * (n : ℝ)^3 ≤ (𝓺 : ℝ)^y := by exact_mod_cast hY y hYy n hnAy
  have hcoef := bad_coef hk hn1' hy hyn ((div_lt_iff₀ hc).mp hR).le hexp h
  have hbad : badCap n y a h ≤ κ^3 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h := by
    have hpow : (2 : ℝ)^(n / (y+1)) ≤ (2 : ℝ)^Q :=
      pow_le_pow_right₀ (by norm_num) (floor_div_le_Q hk hn1)
    unfold badCap
    refine (mul_le_mul hpow (bad_pairs_count (y := y) ha hh0 hh) (by positivity)
      (by positivity)).trans ?_
    calc
      _ = (𝓺 : ℝ)^n * ((2 : ℝ)^Q * (3 * ((n : ℝ)+1)) * Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ)^n * (κ^3 * OddGoldbach.avoid y h) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := by ring
  let w := Real.rpow (𝓺 : ℝ) (-((1/20 : ℝ) * Real.rpow (n : ℝ) (1/10 : ℝ)))
  have hw : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htail' : ((n : ℝ)+1) * w ≤ κ^3 * OddGoldbach.avoid y h := by
    have ht : ((n : ℝ) + (n : ℝ)^2) * w ≤ κ^3 * ((euler 1)^2 / (4 * (n : ℝ)^2)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      unfold w
      linarith only [htail]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : (n : ℝ)+1 ≤ (n : ℝ)+(n : ℝ)^2) hw).trans
      (ht.trans (mul_le_mul_of_nonneg_left (avoid_lower_n hy hyn h) (by positivity)))
  have hpos := avoid_positive y h
  have hmain := row_main hk hl hn1' hy0 hny
  have hrow : ((n : ℝ)+1) * rowCap n y κ h ≤
      129 * κ^3 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h := by
    unfold rowCap
    calc
      _ = (((n : ℝ)+1) * ((2 : ℝ)^5 * κ^5) / (y : ℝ)) *
          ((𝓺 : ℝ)^n * OddGoldbach.avoid y h) + (𝓺 : ℝ)^n * (((n : ℝ)+1) * w) := by
        unfold w
        ring
      _ ≤ 128 * κ^3 * ((𝓺 : ℝ)^n * OddGoldbach.avoid y h) +
          (𝓺 : ℝ)^n * (κ^3 * OddGoldbach.avoid y h) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right hmain (by positivity)
        · exact mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = _ := by ring
  linarith only [hbad, hrow, show 0 ≤ κ^3 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h by positivity]

end AxisProof
