import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalMeanSlices
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalMeanScale
import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.MeanSieve

/- SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
   Adapted from xiao-qiu-qiu's OddtwinSignedSieveProducts/MeanSieve.lean,
   commit 17e32bd8b4538ac3c0867bbf017eb38c4cfea56f, based on FruitG1.Emp
   and OddtwinFourMarginCell.Emp (Apache 2.0). The gap now scales with
   the distance from one third. -/
namespace PortalMean

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddtwinFourMarginCellProof
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge Conjectures.Goldbach.DswProp26Bridge02

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 8800 in
theorem emp_bound (K : Type) [Field K] [Fintype K] (hq : 3 ≤ Fintype.card K)
    {r a b l e c₁ c₂ : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 19/40)
    (hl : 1/3 < l) (he : e ≤ 19/40)
    (hc₁ : c₁ ∈ Set.Icc (0:ℝ) 1) (hc₂ : c₂ ∈ Set.Icc (0:ℝ) 1)
    (hr : FruitG1.Average.MeanReady K r a b l e) {ε : ℝ} (hε : 0 < ε) :
    ∃ k_e : ℝ, 0 < k_e ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k_e →
      ∀ᶠ n : ℕ in Filter.atTop,
        let y := ⌊κ * (n : ℝ)⌋₊
        ∀ (s : Kˣ) (h : K[X]), h ≠ 0 → h - C (1 - (s : K)) * X ^ n ∈ dswV K n →
          ‖∑ F ∈ dswM K n,
            let G := C (s : K) * F + h
            if dswRough K y (F * G) then
              ((evenMark r n l e c₁ ((normalizedFactors F).map Polynomial.natDegree) : ℝ) : ℂ) *
              ((ZcBox n a b c₂ ((normalizedFactors G).map Polynomial.natDegree) : ℝ) : ℂ)
            else 0‖ ≤
          ε * (Fintype.card K : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
  let q : ℝ := Fintype.card K
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hq_pos : 0 < q := by linarith only [hq3]
  have hq_ge1 : 1 ≤ q := by linarith only [hq3]
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar (F := K) (ringChar K)
  obtain ⟨θ, hθ, hready⟩ := hr
  let ρ : ℝ := min θ (min (l-1/3) 1)
  have hρ_pos : 0 < ρ := lt_min hθ (lt_min (sub_pos.mpr hl) zero_lt_one)
  have hρθ : ρ ≤ θ := min_le_left _ _
  have hρ_one : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hρl : ρ ≤ l-1/3 := (min_le_right _ _).trans (min_le_left _ _)
  let ε₀ : ℝ := ρ / 1600
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨Csig, B, hCsig, hsig_main⟩ :=
    FruitG1.MeanSieve.fixed_deg_signed_upper_bound (K := K) hε₀_pos
  let C_tail : ℝ := 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ))
  let M_tail : ℕ := Nat.ceil (4 * C_tail / ε) + 12
  let γ : ℝ := ρ / 10000
  have hγ_pos : 0 < γ := by positivity
  let k_e : ℝ := (min (min (1 / ((M_tail : ℝ) + 1) ^ 2) ((γ / 20) ^ 2)) (1 / 1000 : ℝ)) / 2
  have hk_pos : 0 < k_e := by positivity
  refine ⟨k_e, hk_pos, fun κ hκ_pos hκ_le => ?_⟩
  have hκ_lt : κ < min (min (1 / ((M_tail : ℝ) + 1) ^ 2) ((γ / 20) ^ 2)) (1 / 1000 : ℝ) := by
    dsimp only [k_e] at hκ_le; linarith only [hκ_pos, hκ_le]
  have hκ_le1 : κ < 1 / 1000 := hκ_lt.trans_le (min_le_right _ _)
  have hκ_M : κ < 1 / ((M_tail : ℝ) + 1) ^ 2 :=
    hκ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_γ : κ < (γ / 20) ^ 2 :=
    hκ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  let K_sieve : ℕ := max 10 ⌊1 / Real.sqrt κ⌋₊
  have hK10 : 10 ≤ K_sieve := le_max_left _ _
  have hK_ge_M : M_tail ≤ K_sieve := by
    have hinv_gt : (M_tail : ℝ) + 1 < 1 / Real.sqrt κ := by
      rw [lt_div_iff₀ hsqrtκ_pos]
      have h1 : Real.sqrt κ < 1 / ((M_tail : ℝ) + 1) := by
        rw [Real.sqrt_lt' (by positivity), div_pow, one_pow]; exact hκ_M
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (M_tail : ℝ) + 1)).mp h1
      linarith only [this]
    exact (Nat.le_floor (by linarith only [hinv_gt] : (M_tail : ℝ) ≤ 1 / Real.sqrt κ)).trans (le_max_right _ _)
  have hK_le_inv : (K_sieve : ℝ) ≤ 1 / Real.sqrt κ := by
    have hinv_ge10 : (10 : ℝ) ≤ 1 / Real.sqrt κ := by
      have : Real.sqrt κ < 1 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith only [hκ_le1]
      rw [le_div_iff₀ hsqrtκ_pos]; linarith only [this]
    have hfl : (⌊1 / Real.sqrt κ⌋₊ : ℝ) ≤ 1 / Real.sqrt κ := Nat.floor_le (by positivity)
    dsimp only [K_sieve]
    rw [Nat.cast_max]
    exact max_le (by exact_mod_cast hinv_ge10) hfl
  have hinv_le_K1 : 1 / Real.sqrt κ ≤ (K_sieve : ℝ) + 1 := by
    have h1 : 1 / Real.sqrt κ < (⌊1 / Real.sqrt κ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊1 / Real.sqrt κ⌋₊ : ℝ) ≤ (K_sieve : ℝ) := by exact_mod_cast le_max_right 10 ⌊1 / Real.sqrt κ⌋₊
    exact h1.le.trans (add_le_add h2 le_rfl)
  have h4K_tail := box_sieve_tail q hκ_pos hε hK_ge_M hinv_le_K1
  let ε₁ : ℝ := min (κ / 8) (ρ / 4000 : ℝ)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  obtain ⟨Cdiv0, _, hdiv0⟩ := card_monicDivisors_le_rpow (F := K) hε₁_pos
  let Cdiv : ℝ := max 1 Cdiv0
  have hCdiv : 1 ≤ Cdiv := le_max_left _ _
  have hdiv : ∀ f : K[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (f.natDegree : ℝ)) :=
    fun f hf => (hdiv0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  let η_target : ℝ := (ε / 4) * (1 / 3 : ℝ) ^ (Fintype.card K + 3)
  have hη_pos : 0 < η_target := by positivity
  obtain ⟨N1, hN1⟩ := poly_mul_q_neg_le_eventually hq3 (A := 4 * Cdiv ^ 2 * q) (by positivity)
    (c := κ / 2) (by positivity) 8 hη_pos
  obtain ⟨N2, hN2⟩ := poly_mul_q_neg_le_eventually hq3 (A := 4 * Cdiv ^ 2 * q) (by positivity)
    (c := (ρ / 800 : ℝ)) (by positivity) 8 hη_pos
  obtain ⟨N3, hN3⟩ := poly_mul_q_neg_le_eventually hq3 (A := 2 * Csig * q) (by positivity)
    (c := ρ / 32) (by positivity) (B + 7) hη_pos
  filter_upwards [Filter.eventually_ge_atTop N1, Filter.eventually_ge_atTop N2,
    Filter.eventually_ge_atTop N3,
    Filter.eventually_ge_atTop (40000 * (Fintype.card K + 10)),
    Filter.eventually_ge_atTop (Nat.ceil (40000 * (q + 10) / ρ)), hready]
    with n hn_N1 hn_N2 hn_N3 hn_q hn_lin hready_n
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_q
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ρq : 40000 * (q + 10) / ρ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_lin)
  have hρn_ge : 40000 * (q + 10) ≤ ρ * (n : ℝ) := by
    exact ((div_le_iff₀ hρ_pos).mp hn_ρq).trans_eq (mul_comm _ _)
  dsimp only
  let y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have hy_ge : κ * (n : ℝ) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
  have hy_le_n : y ≤ n := by
    have h1 : κ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith only [hκ_le1])
    exact Nat.cast_le.mp (hy_le.trans h1)
  have hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hy_le_n) le_rfl
  intro s h hh_ne hh
  have hgood : FruitG1.Reduction.Good n s h := ⟨hh_ne, mem_dswV_iff.mp hh⟩
  have hbi : e < 1 / 2 := by linarith only [he]
  have hbj : b < 1 / 2 := by linarith only [hb]
  rw [affine_slices r hbj s.ne_zero hh]
  have hw : ∀ A : K[X], ‖FruitG1.Average.evenWeight r n A‖ ≤ 1 :=
    FruitG1.Average.norm_evenWeight_le r n
  let Dbox := (Finset.range (n + 1)).filter (fun r : ℕ => ((r : ℝ) / n) ∈ Set.Ico l e)
  let Ebox := (Finset.range (n + 1)).filter (fun r : ℕ => ((r : ℝ) / n) ∈ Set.Ico a b)
  have hdens_lb : (1 / 3 : ℝ) ^ (Fintype.card K + 3) / ((y : ℝ) + 1) ^ 3 ≤ dswDensity K y h := by
    rw [dswDensity_eq_smallPrimes]; exact density_lower_bound hq y h
  have hdens_nn : 0 ≤ dswDensity K y h := le_trans (by positivity) hdens_lb
  have hRHS_lb := box_density_scale hε hq_pos (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (Fintype.card K + 3))
    hn_posR hyn hdens_lb
  let D_max : ℕ := Fintype.card K + (4 * K_sieve + 6) * y
  let gap : ℕ := ⌊ρ/400*(n:ℝ)⌋₊
  have hgap_ge : ρ/400*(n:ℝ)-1 < (gap:ℝ) := Nat.sub_one_lt_floor _
  let S_cut : ℕ := ⌊(ρ / 16) * (n : ℝ)⌋₊
  have hcast : (D_max : ℝ) = q + (4 * (K_sieve : ℝ) + 6) * (y : ℝ) := by
    simp only [D_max, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hγ1 : γ ≤ 1 / 2000 := by
    dsimp only [γ]
    linarith only [hρ_one]
  have hDmax_ρ := box_degree_bound (γ := γ) (ρ := ρ) rfl hγ_pos hγ1
    hκ_pos hκ_γ hK_le_inv hρn_ge hy_le hcast
  have hDmax_4k : (D_max : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) :=
    hDmax_ρ.trans (mul_le_mul_of_nonneg_right (by linarith only [hρ_one]) hn_posR.le)
  have hDmax_gap : (D_max:ℝ) ≤ ρ/4000*n :=
    hDmax_ρ.trans (mul_le_mul_of_nonneg_right (by linarith only [hρ_pos]) hn_posR.le)
  have hS_le : (S_cut : ℝ) ≤ (ρ / 16) * (n : ℝ) := Nat.floor_le (by positivity)
  have hS_ge : (ρ / 16) * (n : ℝ) - 1 < (S_cut : ℝ) := Nat.sub_one_lt_floor _
  have hρn : 0 ≤ ρ * (n : ℝ) := by positivity
  have hS_small : (S_cut : ℝ) ≤ 1 / 16 * (n : ℝ) :=
    hS_le.trans (mul_le_mul_of_nonneg_right (by linarith only [hρ_one]) hn_posR.le)
  -- Both forced divisors and the short convolution factor fit in the same window.
  have hwindow : 2 * (D_max : ℝ) + S_cut ≤ θ * (n : ℝ) := by
    linarith only [hDmax_ρ, hS_le, hρn, mul_le_mul_of_nonneg_right hρθ hn_posR.le]
  have hDθ : (D_max : ℝ) ≤ θ * (n : ℝ) := by
    linarith only [hwindow, Nat.cast_nonneg (α := ℝ) D_max, Nat.cast_nonneg (α := ℝ) S_cut]
  have hSθ : (S_cut : ℝ) ≤ θ * (n : ℝ) := by
    linarith only [hwindow, Nat.cast_nonneg (α := ℝ) D_max]
  have hyθ : (y : ℝ) ≤ θ * (n : ℝ) := by
    have hyD : y ≤ D_max :=
      (Nat.le_mul_of_pos_left y (show 0 < 4 * K_sieve + 6 by omega)).trans (Nat.le_add_left _ _)
    exact (Nat.cast_le.mpr hyD).trans hDθ
  let B_slice : ℝ :=
    ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) +
    2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
    4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) +
    Csig * ((n : ℝ) + 1) ^ B * q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) *
      (q ^ (-θ * (n : ℝ)) + q ^ (-(S_cut : ℝ)))
  have hB_nn : 0 ≤ B_slice := by positivity
  have hslice_bd : ∀ d₁ ∈ Dbox, ∀ d₂ ∈ Ebox,
      ‖((((d₁ : ℝ) / n - c₁ : ℝ) : ℂ) * (((d₂ : ℝ) / n - c₂ : ℝ) : ℂ)) *
          ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              FruitG1.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ)
            else 0‖ ≤ B_slice := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨hd₁r, hd₁lo, hd₁hi⟩ := mem_filter.mp hd₁
    obtain ⟨hd₂r, hd₂lo, hd₂hi⟩ := mem_filter.mp hd₂
    have hd₁_le : d₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd₁r)
    have hd₂_le : d₂ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd₂r)
    have hd₁v : (1/3 + ρ) * (n : ℝ) ≤ (d₁ : ℝ) :=
      (le_div_iff₀ hn_posR).mp (by linarith only [hρl, hd₁lo])
    have hd₁W : (d₁ : ℝ) ≤ 19 / 40 * (n : ℝ) :=
      (div_le_iff₀ hn_posR).mp (hd₁hi.le.trans he)
    have hd₂u : 1 / 3 * (n : ℝ) ≤ (d₂ : ℝ) :=
      (le_div_iff₀ hn_posR).mp (ha.trans hd₂lo)
    have hd₂U : (d₂ : ℝ) ≤ 19 / 40 * (n : ℝ) :=
      (div_le_iff₀ hn_posR).mp (hd₂hi.le.trans hb)
    rw [norm_mul]
    have hw_le1 : ‖((((d₁ : ℝ) / n - c₁ : ℝ) : ℂ) * (((d₂ : ℝ) / n - c₂ : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |(d₁ : ℝ) / n - c₁| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [hl, hd₁lo, hd₁hi, hbi, hc₁.1, hc₁.2]
      have h2 : |(d₂ : ℝ) / n - c₂| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [ha, hd₂lo, hd₂hi, hbj, hc₂.1, hc₂.2]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    refine (mul_le_mul_of_nonneg_right hw_le1 (norm_nonneg _)).trans ?_
    rw [one_mul]
    let R₀ := n - d₁
    let c₀ := n - d₂
    let S_orig : ℂ := ∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
        FruitG1.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ) else 0
    let S_good : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
        FruitG1.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ) else 0
    let S_upper : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h then
        (FruitG1.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ)) *
          (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ) else 0
    have htri : ‖S_orig‖ ≤ ‖S_orig - S_good‖ + ‖S_good - S_upper‖ + ‖S_upper‖ := by
      have h1 : S_orig = (S_orig - S_good) + (S_good - S_upper) + S_upper := by
        rw [add_assoc, sub_add_cancel, sub_add_cancel]
      conv_lhs => rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hP1 : ‖S_orig - S_good‖ ≤ ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) :=
      FruitG1.MeanSieve.drop_squareful_error (FruitG1.Average.evenWeight r n) hw
        hd₁_le hd₂_le s.ne_zero hh_ne hh hCdiv hdiv
    have hP2_le : ‖S_good - S_upper‖ ≤
        ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h then
            eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C)
          else 0 :=
      box_event_error (FruitG1.Average.evenWeight r n) hw h R₀ d₂ c₀ y K_sieve
    obtain ⟨hR₀_y, hD_d₁, hD_d₂, hD_c₀, hgap_c₀, hgap_d₂, hgap_R₀, hgap_half⟩ :=
      gaps hn_q hn_posR hκ_le1 hy_le hρ_pos hρ_one hDmax_ρ hd₁_le hd₂_le hd₁v hd₁W hd₂u hd₂U
    have hP2 : ‖S_good - S_upper‖ ≤
        2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) :=
      hP2_le.trans (fixed_deg_unsigned_tail_bound hq hψ hd₁_le hd₂_le hK10 (le_refl _) hR₀_y
        hD_d₂ hD_c₀ hD_d₁ hgap_c₀ hgap_d₂ hgap_R₀ hgap_half hCdiv hε₁_pos.le hdiv)
    have hSc : S_cut + D_max ≤ n - d₂ := by
      have hsum : (S_cut : ℝ) + D_max + d₂ ≤ (n : ℝ) := by
        linarith only [hS_small, hDmax_4k, hd₂U, hn_posR]
      have hnat : S_cut + D_max + d₂ ≤ n := by exact_mod_cast hsum
      omega
    have hP3 : ‖S_upper‖ ≤
        Csig * ((n : ℝ) + 1) ^ B * q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) *
          (q ^ (-θ * (n : ℝ)) + q ^ (-(S_cut : ℝ))) := by
      refine hsig_main hq (y := y) (d₁ := d₁) (K_sieve := K_sieve) (D_max := D_max)
        hd₂_le (le_refl _) hD_d₂ hSc s.ne_zero hh (FruitG1.Average.evenWeight r n) hw
        (U := q ^ (-θ * (n : ℝ))) (by positivity) ?_
      intro d c hd hd₂d W T hWm hTm hWdeg hTdeg hsum hWsq hhW hTW hA
      have hd' : (d₂ : ℝ) ≤ (d : ℝ) + θ * n := by
        have hcastd : (d₂ : ℝ) ≤ (d : ℝ) + D_max := by exact_mod_cast hd₂d
        exact hcastd.trans (add_le_add le_rfl hDθ)
      have hWθ : (W.natDegree : ℝ) ≤ θ * n := (Nat.cast_le.mpr hWdeg).trans hDθ
      have hTθ : (T.natDegree : ℝ) ≤ θ * n := by
        have hcastT : (T.natDegree : ℝ) ≤ 2 * (D_max : ℝ) + S_cut := by exact_mod_cast hTdeg
        exact hcastT.trans hwindow
      exact hready_n s h hgood d₁ d₂ ⟨hd₁lo, hd₁hi⟩ ⟨hd₂lo, hd₂hi⟩
        y d c hyθ hd hd' W T hWm hTm (hWdeg.trans (hD_d₂.trans hd₂_le)) hWθ hTθ
        hsum hWsq hhW hTW hA
    dsimp only [B_slice]
    simpa only [add_assoc] using htri.trans (add_le_add (add_le_add hP1 hP2) hP3)
  have hDbox_card : (Dbox.card : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : Dbox.card ≤ n + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    exact_mod_cast h1
  have hEbox_card : (Ebox.card : ℝ) ≤ (n : ℝ) + 1 := by
    have hcard : Ebox.card ≤ n + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    exact_mod_cast hcard
  have hsum_le :
      ‖∑ d₁ ∈ Dbox, ∑ d₂ ∈ Ebox,
          ((((d₁ : ℝ) / n - c₁ : ℝ) : ℂ) * (((d₂ : ℝ) / n - c₂ : ℝ) : ℂ)) *
            ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
              if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
                FruitG1.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ)
              else 0‖ ≤
        ((n : ℝ) + 1) ^ 2 * B_slice := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ d₁ ∈ Dbox, ‖∑ d₂ ∈ Ebox, _‖
        ≤ ∑ d₁ ∈ Dbox, ∑ d₂ ∈ Ebox, ‖_‖ := Finset.sum_le_sum fun d₁ _ => norm_sum_le _ _
      _ ≤ ∑ _d₁ ∈ Dbox, ∑ _d₂ ∈ Ebox, B_slice := Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hslice_bd d₁ hd₁ d₂ hd₂
      _ = (Dbox.card : ℝ) * ((Ebox.card : ℝ) * B_slice) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * B_slice) :=
          mul_le_mul hDbox_card (mul_le_mul_of_nonneg_right hEbox_card hB_nn) (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 * B_slice := by rw [sq, mul_assoc]
  have hQ1 := (box_squareful_term (ε₁ := ε₁) hq_ge1 hn_posR hκ_pos hy_ge hy_le_n
    (min_le_left _ _) (hN1 n hn_N1)).trans hRHS_lb
  have hQ2 := box_sieve_term hq_pos hdens_nn hn_pos hκ_pos hy_ge h4K_tail
  have hQ3 := (gap_term (gap := gap) (ε₁ := ε₁) hq_ge1 hyn hDmax_gap hgap_ge
    (min_le_right _ _) (hN2 n hn_N2)).trans hRHS_lb
  have hQ4 := (signed_term (ε₀ := ε₀) (ρ := ρ) (B := B) hq_ge1 hCsig rfl
    hDmax_ρ hS_ge hSθ (hN3 n hn_N3)).trans hRHS_lb
  exact hsum_le.trans (box_four_terms hQ1 hQ2 hQ3 hQ4)

end PortalMean
