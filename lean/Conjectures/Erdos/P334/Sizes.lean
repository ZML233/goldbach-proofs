import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorArithmetic

/- Parameters for the two intervals and the sieve.
   The range and cutoff definitions come from KcTargetThm26BilinearV2.Defs
   and KcTargetThm12Existence.InteriorArithmetic, respectively. -/
namespace PD334
open Filter

structure Sizes (N M B y : ℕ) (δ T upper W H A₀ : ℝ) : Prop where
  m_three : 3 ≤ M
  b_pos : 0 < B
  product_lt : 4 * M * B < N
  ranges : KcThm26.Ranges N (δ / 2) (1 / 64) M B M (2 * M) B (2 * B)
  m_lower : (N : ℝ) ^ (1 - δ) / 32 ≤ (M : ℝ)
  t_pos : 0 < T
  t_le : T ≤ (y : ℝ) + 1
  b_lt : 2 * (B : ℝ) < T
  z_lt : KcSieveInterior.zz (3 / 4) N < T
  log_lt : Real.log (N : ℝ) ^ A₀ < KcSieveInterior.zz (3 / 4) N
  log_two : 2 ≤ Real.log (N : ℝ)
  w_pos : 0 < W
  w_le : W ≤ Real.exp (-(8 * (1 + Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2))))
  relative : Real.log (N : ℝ) ^ (-H) ≤ W / 4
  b_error : (N : ℝ) ^ (δ / 2) ≤ (B : ℝ) * W / 4
  m_error : (N : ℝ) ^ δ * upper * (N : ℝ) ^ (δ / 2) ≤ (M : ℝ) * W / 4

/-- On the logarithmic scale the cutoff lies between any fixed power of the
logarithm and a positive power of the original variable. -/
private lemma sizes_log_window {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    ∀ᶠ L : ℝ in atTop, L ^ A < Real.exp (L ^ (3 / 4 : ℝ)) ∧
      L ^ (3 / 4 : ℝ) < L * t := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).bound
    (by positivity : 0 < 1 / (A + 1))
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
    (eventually_gt_atTop (1 / t))
  filter_upwards [hsmall, hlarge, eventually_gt_atTop (1 : ℝ)] with L hlog hpow hL
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hLL : 0 < Real.log L := Real.log_pos hL
  rw [Real.norm_of_nonneg hLL.le, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
    one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hlog
  constructor
  · rw [Real.rpow_def_of_pos hL0, Real.exp_lt_exp]
    linarith only [hlog, hLL]
  · have hprod := (div_lt_iff₀ ht).mp hpow
    have hp := mul_lt_mul_of_pos_left hprod (Real.rpow_pos_of_pos hL0 (3 / 4))
    rw [mul_one, ← mul_assoc, ← Real.rpow_add hL0,
      show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one] at hp
    exact hp

/-- One power saving covers the logarithmic loss for either interval. -/
private lemma sizes_log_saving {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ (9 : ℝ) ≤ (1 / 128 : ℝ) * x ^ ν := by
  have h := (isLittleO_log_rpow_rpow_atTop 9 hν).bound (by norm_num : (0 : ℝ) < 1 / 128)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) _)] at hx

private lemma sizes_weighted {P X R F L : ℝ} (hP : 0 ≤ P) (hL : 0 < L)
    (hs : L ^ (9 : ℝ) ≤ (1 / 128 : ℝ) * X)
    (hprod : P * X ≤ R) (hf : R / 32 ≤ F) :
    P ≤ F * L ^ (-9 : ℝ) / 4 := by
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
    le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
  linarith only [mul_le_mul_of_nonneg_left hs hP, hprod, hf]

private lemma sizes_density {L H : ℝ} (hL : 2 ≤ L) (hH : 11 ≤ H)
    (hLL : 8 * (1 - Real.log (Real.log 2)) ≤ Real.log L) :
    L ^ (-9 : ℝ) ≤ Real.exp (-(8 * (1 + Real.log L - Real.log (Real.log 2)))) ∧
      L ^ (-H) ≤ L ^ (-9 : ℝ) / 4 := by
  have hL0 : 0 < L := by linarith
  constructor
  · rw [Real.rpow_def_of_pos hL0, Real.exp_le_exp]
    linarith only [hLL]
  · calc
      L ^ (-H) ≤ L ^ ((-9 : ℝ) - 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = L ^ (-9 : ℝ) / L ^ (2 : ℕ) := by rw [Real.rpow_sub hL0, Real.rpow_two]
      _ ≤ L ^ (-9 : ℝ) / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith only [hL])

/-- The two floor losses cost a factor of at most four in the product.
The full intervals satisfy the last condition of Ranges as well. -/
private lemma sizes_ranges {N M B : ℕ} {δ R Y : ℝ}
    (hN : 0 < (N : ℝ)) (hR : 0 ≤ R) (hY : 0 ≤ Y) (hRY : R * Y = (N : ℝ))
    (hm : (N : ℝ) ^ (δ / 2) ≤ (M : ℝ)) (hb : (N : ℝ) ^ (δ / 2) ≤ (B : ℝ))
    (hmlo : R / 32 ≤ (M : ℝ)) (hmhi : (M : ℝ) ≤ R / 16)
    (hblo : Y / 2 ≤ (B : ℝ)) (hbhi : (B : ℝ) ≤ Y) :
    4 * M * B < N ∧ KcThm26.Ranges N (δ / 2) (1 / 64) M B M (2 * M) B (2 * B) := by
  have hlo : 1 / 64 * (N : ℝ) ≤ (M : ℝ) * B := by
    have hp := mul_le_mul hmlo hblo (by positivity) (Nat.cast_nonneg M)
    linarith only [hp, hRY]
  have hhi : (M : ℝ) * B ≤ (N : ℝ) / 16 := by
    have hp := mul_le_mul hmhi hbhi (Nat.cast_nonneg B) (by positivity)
    linarith only [hp, hRY]
  have hfour : 4 * (M : ℝ) * B < (N : ℝ) := by linarith only [hhi, hN]
  refine ⟨by exact_mod_cast hfour, hm, hb, hlo, by linarith only [hhi, hN],
    le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩
  intro m hm' n hn'
  have hmn : (m : ℝ) * n ≤ (2 * (M : ℝ)) * (2 * (B : ℝ)) := by
    exact_mod_cast Nat.mul_le_mul (Finset.mem_Ioc.mp hm').2 (Finset.mem_Ioc.mp hn').2
  linarith only [hhi, hN, hmn]

/-- The threshold on the smaller power also controls both floors. -/
private lemma sizes_floors {X Y R : ℝ} (hX : 32 ≤ X) (hXX : X * X = Y) (hYR : Y ≤ R) :
    let M := ⌊R / 16⌋₊
    let B := ⌊Y⌋₊
    3 ≤ M ∧ 0 < B ∧ X ≤ (M : ℝ) ∧ X ≤ (B : ℝ) ∧ R / 32 ≤ (M : ℝ) ∧ Y / 2 ≤ (B : ℝ) := by
  dsimp only
  have hY : 32 * X ≤ Y := by
    rw [← hXX]
    exact mul_le_mul_of_nonneg_right hX (by linarith)
  have hm : R / 32 ≤ (⌊R / 16⌋₊ : ℝ) := by
    linarith only [Nat.lt_floor_add_one (R / 16), hX, hY, hYR]
  have hb : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by
    linarith only [Nat.lt_floor_add_one Y, hX, hY]
  have hxm : X ≤ (⌊R / 16⌋₊ : ℝ) := by linarith only [hm, hY, hYR]
  have hxb : X ≤ (⌊Y⌋₊ : ℝ) := by linarith only [hb, hY, hX]
  have hm3 : (3 : ℝ) ≤ (⌊R / 16⌋₊ : ℝ) := by linarith only [hX, hxm]
  have hb0 : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by linarith only [hX, hxb]
  exact ⟨by exact_mod_cast hm3, by exact_mod_cast hb0, hxm, hxb, hm, hb⟩

private lemma sizes_at {N : ℕ} {δ ε t H A₀ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 20) (ht : δ + δ / 2 ≤ t) (htε : t ≤ ε)
    (hH : 11 ≤ H) (hN : 1 ≤ (N : ℝ)) (hX : 32 ≤ (N : ℝ) ^ (δ / 2))
    (hL : 2 ≤ Real.log (N : ℝ))
    (hLL : 8 * (1 - Real.log (Real.log 2)) ≤ Real.log (Real.log (N : ℝ)))
    (hs : Real.log (N : ℝ) ^ (9 : ℝ) ≤ (1 / 128 : ℝ) * (N : ℝ) ^ (δ / 2))
    (hz : Real.log (N : ℝ) ^ A₀ < Real.exp (Real.log (N : ℝ) ^ (3 / 4 : ℝ)) ∧
      Real.log (N : ℝ) ^ (3 / 4 : ℝ) < Real.log (N : ℝ) * t) :
    Sizes N ⌊(N : ℝ) ^ (1 - δ) / 16⌋₊ ⌊(N : ℝ) ^ δ⌋₊ ⌊(N : ℝ) ^ ε⌋₊
      δ ((N : ℝ) ^ t) ((N : ℝ) ^ (1 - 9 * δ)) (Real.log (N : ℝ) ^ (-9 : ℝ)) H A₀ := by
  let X := (N : ℝ) ^ (δ / 2)
  let Y := (N : ℝ) ^ δ
  let R := (N : ℝ) ^ (1 - δ)
  let M := ⌊R / 16⌋₊
  let B := ⌊Y⌋₊
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith only [hL]
  have hY : 0 < Y := Real.rpow_pos_of_pos hN0 _
  have hR : 0 < R := Real.rpow_pos_of_pos hN0 _
  have hXX : X * X = Y := by
    dsimp only [X, Y]
    rw [← Real.rpow_add hN0, add_halves]
  have hYR : Y ≤ R := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hδ'])
  have hRY : R * Y = (N : ℝ) := by
    dsimp only [R, Y]
    rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
  obtain ⟨hm3, hb0, hxm, hxb, hmlo, hblo⟩ := sizes_floors hX hXX hYR
  have hmhi : (M : ℝ) ≤ R / 16 := Nat.floor_le (by positivity)
  have hbhi : (B : ℝ) ≤ Y := Nat.floor_le hY.le
  obtain ⟨hfour, hranges⟩ := sizes_ranges hN0 hR.le hY.le hRY hxm hxb hmlo hmhi hblo hbhi
  obtain ⟨hw, hrel⟩ := sizes_density hL hH hLL
  refine ⟨hm3, hb0, hfour, hranges, hmlo, Real.rpow_pos_of_pos hN0 _, ?_, ?_, ?_,
    hz.1, hL, Real.rpow_pos_of_pos hL0 _, hw, hrel, ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hN htε).trans (Nat.lt_floor_add_one _).le
  · calc
      2 * (B : ℝ) ≤ 2 * Y := mul_le_mul_of_nonneg_left hbhi (by norm_num)
      _ < Y * X := by
        rw [mul_comm Y X]
        have h2 : 2 < X := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 32) hX
        exact mul_lt_mul_of_pos_right h2 hY
      _ ≤ (N : ℝ) ^ t := by
        dsimp only [Y, X]
        rw [← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN ht
  · rw [Real.rpow_def_of_pos hN0 t]
    exact Real.exp_lt_exp.mpr hz.2
  · exact sizes_weighted (Real.rpow_nonneg hN0.le _) hL0 hs hXX.le
      (by linarith only [hblo, hY])
  · refine sizes_weighted (by positivity) hL0 hs ?_ hmlo
    dsimp only [R]
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hδ])

/-- Simultaneous parameter estimates for the bilinear ranges and the sieve. -/
theorem eventually_sizes (ε : ℝ) (h : ℕ) (A₀ A₁ : ℝ)
    (hh : 2 ≤ h) (hε : 2 / (h : ℝ) < ε) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) :
    ∀ᶠ N : ℕ in atTop,
      let δ : ℝ := 1 / (10 * (h : ℝ))
      let M : ℕ := ⌊(N : ℝ) ^ (1 - δ) / 16⌋₊
      let B : ℕ := ⌊(N : ℝ) ^ δ⌋₊
      let y : ℕ := ⌊(N : ℝ) ^ ε⌋₊
      let T : ℝ := (N : ℝ) ^ (1 / (h : ℝ))
      let upper : ℝ := (N : ℝ) ^ (1 - 9 * δ)
      let W : ℝ := Real.log (N : ℝ) ^ (-9 : ℝ)
      let H : ℝ := 2 * A₁ + 12
      Sizes N M B y δ T upper W H A₀ := by
  let δ : ℝ := 1 / (10 * (h : ℝ))
  let t : ℝ := 1 / (h : ℝ)
  have hh2 : 2 ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : 0 < (h : ℝ) := by linarith only [hh2]
  have ht : 0 < t := by dsimp only [t]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : δ ≤ 1 / 20 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hh2]
  have hδt : δ + δ / 2 ≤ t := by
    have he : t = 10 * δ := by
      dsimp only [t, δ]
      field_simp
    linarith only [hδ, he]
  have htε : t ≤ ε :=
    (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hh0.le).trans hε.le
  have hν : 0 < δ / 2 := by positivity
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  filter_upwards [hnat.eventually_ge_atTop 1, ((tendsto_rpow_atTop hν).comp hnat).eventually_ge_atTop 32,
    hlog.eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop
      (8 * (1 - Real.log (Real.log 2))), hnat.eventually (sizes_log_saving hν),
    hlog.eventually (sizes_log_window hA₀ ht)] with N hN hX hL hLL hs hz
  exact sizes_at hδ hδ' hδt htε (by linarith only [hA₁] : 11 ≤ 2 * A₁ + 12) hN hX hL hLL hs hz

end PD334
