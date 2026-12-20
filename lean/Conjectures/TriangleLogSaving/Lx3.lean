import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series59
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series64
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series55
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series58
import Conjectures.TriangleLogSaving.Lx2
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series66

namespace Lx3M1

open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part46f SuperPolyChar2.Part46h1 SuperPolyChar2.Part63
open SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical Topology BigOperators
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ### 1. Low-Low Cofactor Cell Power Bound -/

set_option maxHeartbeats 4000000 in
def compactLowSquareCut (n : ℕ) : ℕ := (Nat.clog 2 n) ^ 2

set_option maxHeartbeats 4000000 in
def compactLowAxisDegree (n i j : ℕ) : ℕ :=
  let b := compactLowSquareCut n
  if (n - i - j + b) % 2 = 1 then b else b + 1

set_option maxHeartbeats 4000000 in
private theorem compactLow_axis_parity (n i j : ℕ) :
    (n - i - j + compactLowAxisDegree n i j) % 2 = 1 ∧
      compactLowSquareCut n ≤ compactLowAxisDegree n i j ∧
      compactLowAxisDegree n i j ≤ compactLowSquareCut n + 1 := by
  unfold compactLowAxisDegree
  dsimp only
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
private theorem compactLow_parameters_eventually (P : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      20000 ≤ n ∧ 12000 * compactLowSquareCut n ≤ n ∧
      (n + 1) ^ P ≤ qK K ^ (compactLowSquareCut n) ∧
      ∀ i j : ℕ,
        let r := compactLowAxisDegree n i j
        0 < r ∧ 500 * r ≤ n ∧ (n - i - j + r) % 2 = 1 ∧
          8 * n ≤ qK K ^ r ∧ (n + 1) ^ P ≤ qK K ^ r := by
  let P₀ := max 2 P
  have hClog := (compactBrun_clog_div 2).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24000))
  filter_upwards [eventually_ge_atTop (20000 : ℕ), eventually_ge_atTop (2 ^ (2 * P₀ + 1) : ℕ),
    compactBrun_clog_atTop.eventually (eventually_ge_atTop (3 : ℕ)), hClog]
    with n hn hHuge hCl ht
  let b := compactLowSquareCut n
  have hnb : 24000 * b ≤ n := by
    clear * - n b ht hn
    have ht' := (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp ht
    have hReal : 24000 * (Nat.clog 2 n : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
    unfold b compactLowSquareCut
    exact_mod_cast hReal
  have hb : 9 ≤ b := by
    unfold b compactLowSquareCut
    exact Nat.pow_le_pow_left hCl 2
  have hp : (n + 1) ^ P₀ ≤ qK K ^ b :=
    compact_axis_clog_square_absorb (two_le_qK (K := K)) hHuge
  have hP : (n + 1) ^ P ≤ qK K ^ b :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)).trans hp
  have hl : 8 * n ≤ (n + 1) ^ P₀ := by
    have hs : 8 ≤ n + 1 := by omega
    have hnn : 8 * n ≤ (n + 1) ^ 2 := (Nat.mul_le_mul_left 8 (Nat.le_succ n)).trans
      (by simpa only [pow_two] using Nat.mul_le_mul_right (n + 1) hs)
    exact hnn.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  refine ⟨hn, (by omega : 12000 * b ≤ n), hP, ?_⟩
  intro i j r
  obtain ⟨hp₀, hrb, hrb'⟩ := compactLow_axis_parity n i j
  have hbr : b ≤ r := hrb
  have hbr' : r ≤ b + 1 := hrb'
  have hm : qK K ^ b ≤ qK K ^ r := Nat.pow_le_pow_right Fintype.card_pos hbr
  refine ⟨?_, ?_, hp₀, hl.trans (hp.trans hm), hP.trans hm⟩
  · clear * - hb hbr
    omega
  · clear * - hn hnb hbr'
    omega

set_option maxHeartbeats 4000000 in
private theorem compactLow_error_power (Cq : ℝ) (hCq : 0 ≤ Cq) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], h ≠ 0 → h.natDegree ≤ n → ∀ i j : ℕ,
        100 * i ≤ 11 * n → 100 * j ≤ 11 * n →
        (compactLowError n (compactLowAxisDegree n i j) Cq h +
          ((i + 1 : ℕ) : ℝ) / (qK K : ℝ) ^ (compactLowSquareCut n + 1) +
          ((j + 1 : ℕ) : ℝ) / (qK K : ℝ) ^ (compactLowSquareCut n + 1)) * (n : ℝ) ^ B ≤ 1 := by
  let q : ℝ := qK K
  let P := 9 + (B + 2) * 2
  have hq : 1 < q := (by norm_num : (1 : ℝ) < 2).trans_le (qK_cast_ge_two (K := K))
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C, hC, hShort⟩ := compactLow_short_rate_exp (K := K)
  have hGateE := compactLow_eventually_poly_exp hq (by norm_num : (0 : ℝ) < 1 / 4000)
    (show 0 ≤ Cq * 64 by positivity) B 4
  have hShortE := compactLow_eventually_poly_exp hq (by norm_num : (0 : ℝ) < 1 / 2048000) hC B 5
  filter_upwards [compactLow_parameters_eventually (K := K) P, hGateE, hShortE]
    with n hparams hGateE hShortE
  obtain ⟨hn, _, hbPow, hAxis⟩ := hparams
  intro h hh hd i j hi hj
  let b := compactLowSquareCut n
  let r := compactLowAxisDegree n i j
  let N : ℝ := (n : ℝ) + 1
  have hN1 : 1 ≤ N := by unfold N; linarith [show (0 : ℝ) ≤ n by positivity]
  obtain ⟨_, hrn, _, _, hrPow⟩ := hAxis i j
  have hrle : r ≤ n := by
    change 500 * r ≤ n at hrn
    clear * - hrn
    omega
  have hQr : N ^ P ≤ q ^ r := by unfold N q; exact_mod_cast hrPow
  have hQb : N ^ (B + 2) ≤ q ^ (b + 1) := by
    have hb' : N ^ P ≤ q ^ b := by unfold N q; exact_mod_cast hbPow
    exact (pow_le_pow_right₀ hN1 (by unfold P; clear * - B; omega)).trans
      (hb'.trans (pow_le_pow_right₀ hq.le (Nat.le_succ b)))
  have hn₁ : 31 ≤ n := (by decide : 31 ≤ 20000).trans hn
  have hii : i ≤ n := by clear * - hi; omega
  have hjj : j ≤ n := by clear * - hj; omega
  have hAX := compactLow_axis_regular_power hq0 hn₁ hrle hQr
  have hSquare := compactLow_square_regular_power hq0 hn₁ hii hjj hQb
  have hGE : (Cq * (64 * N ^ 4) * q ^ (-(1 / 4000 : ℝ) * (n : ℝ))) * (n : ℝ) ^ B ≤ 1 / 4 := by
    simpa only [mul_assoc] using hGateE
  have hSE := (mul_le_mul_of_nonneg_right (hShort hn hh hd)
      (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ B)).trans hShortE
  unfold compactLowError
  change (√(65536 * N ^ 8 * ((r : ℝ) + 1) / q ^ r) + _ + _ + _ + _) * (n : ℝ) ^ B ≤ 1
  simp only [add_mul] at hSquare ⊢
  linarith only [hAX, hGE, hSE, hSquare]

set_option maxHeartbeats 4000000 in
theorem compactLow_cell_power (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
        ∀ i j : ℕ, 100 * i ≤ 11 * n → 100 * j ≤ 11 * n →
          |moveCofactorCell n h i j| / (qK K : ℝ) ^ n * (n : ℝ) ^ B ≤ 1 := by
  obtain ⟨Cq, hCq, hRaw⟩ := compactLow_cell_explicit (K := K)
  filter_upwards [compactLow_parameters_eventually (K := K) (9 + (B + 2) * 2),
    compactLow_error_power (K := K) Cq hCq.le B] with n hPar hE
  intro h hh hd i j hi hj
  obtain ⟨hn, hbcut, _, hR⟩ := hPar
  obtain ⟨hr0, hrn, hParity, hBig, _⟩ := hR i j
  have hdeg : h.natDegree ≤ n := ((natDegree_lt_iff_degree_lt hh).mpr hd).le
  exact (mul_le_mul_of_nonneg_right
    (hRaw (h := h) hn hi hj hr0 hrn hbcut hParity hBig hh hd)
    (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ B)).trans (hE h hh hdeg i j hi hj)

set_option maxHeartbeats 4000000 in
theorem compactLow_cell_power_div (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
        ∀ i j : ℕ, 100 * i ≤ 11 * n → 100 * j ≤ 11 * n →
          |moveCofactorCell n h i j / (qK K : ℝ) ^ n| * (n : ℝ) ^ B ≤ 1 := by
  filter_upwards [compactLow_cell_power (K := K) B] with n hn
  intro h hh hd i j hi hj
  rw [abs_div, abs_of_pos (pow_pos (qK_cast_pos (K := K)) n)]
  exact hn h hh hd i j hi hj

/-! ### 2. Unified Divisor-Pair Error Engine -/

set_option maxHeartbeats 4000000 in
def CornerSupport (n : ℕ) (w v : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ n → j ≤ n → w i ≠ 0 → v j ≠ 0 → n < i + j + n / 2500 →
    499 * n ≤ 1000 * i ∧ 1000 * i ≤ 501 * n ∧
    499 * n ≤ 1000 * j ∧ 1000 * j ≤ 501 * n

set_option maxHeartbeats 4000000 in
theorem divisor_pair_error_exp (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        ∀ w v : ℕ → ℝ, Companion n w → Companion n v → CornerSupport n w v →
          |movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
            (qK K : ℝ) ^ n - idealWeighted n h w v| ≤
              C * ((n : ℝ) + 1) ^ 4 * (qK K : ℝ) ^ (-(7 / 20000 : ℝ) * n) := by
  obtain ⟨C₁, hC₁, hPure⟩ := s94_pure_box_exp (K := K)
  obtain ⟨D, hD, hCell⟩ := s94_cell_of_tag_exp (K := K)
  obtain ⟨C₂, κ, hC₂, hκ, hTag⟩ := s94_corner_tag_input K
  let q : ℝ := qK K
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 2).trans (qK_cast_ge_two (K := K))
  have hq0 : 0 < q := qK_cast_pos (K := K)
  refine ⟨C₁ + D * (1 + C₂), by positivity, ?_⟩
  filter_upwards [hTag] with n hTn
  intro h ha w v hw hv hSupp
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hA0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have hNsq : ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ hA0 (by linarith) 2
  have hPowLe : q ^ (-(77 / 200000 : ℝ) * n) ≤ q ^ (-(7 / 20000 : ℝ) * n) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hP : |weightedBoxError (pureBox n (n / 2500)) n h w v| ≤
      C₁ * ((n : ℝ) + 1) ^ 4 * q ^ (-(7 / 20000 : ℝ) * n) := by
    have hP0 := hPure ha.1 ha.2.1 w v hA0 hA0 (fun i _ => hw.2 i) (fun j _ => hv.2 j)
    calc
      _ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) / 2) * ((n : ℝ) / 2) * C₁ *
            q ^ (-(77 / 200000 : ℝ) * n) := hP0
      _ = C₁ * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) / 2) ^ 2) *
            q ^ (-(77 / 200000 : ℝ) * n) := by ring
      _ ≤ C₁ * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
            q ^ (-(7 / 20000 : ℝ) * n) := by
          apply mul_le_mul _ hPowLe (Real.rpow_nonneg hq0.le _) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hNsq (by positivity)) hC₁.le
      _ = _ := by ring
  let U : ℝ := ((n : ℝ) / 2) ^ 2 * (D * (1 + C₂) * q ^ (-(7 / 20000 : ℝ) * n))
  have hU0 : 0 ≤ U := by unfold U; positivity
  have hC : |weightedBoxError (cornerBox n (n / 2500)) n h w v| ≤
      D * (1 + C₂) * ((n : ℝ) + 1) ^ 4 * q ^ (-(7 / 20000 : ℝ) * n) := by
    let F := cornerBox n (n / 2500)
    have hCardN : F.card ≤ (n + 1) ^ 2 := by
      calc
        _ ≤ (fullBox n).card := card_le_card (filter_subset ..)
        _ = (n + 1) ^ 2 := by simp [fullBox, pow_two]
    have hCard : (F.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hCardN
    change |∑ p ∈ F, w p.1 * v p.2 * errorCell n h p.1 p.2| ≤ _
    calc
      _ ≤ ∑ p ∈ F, |w p.1 * v p.2 * errorCell n h p.1 p.2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ F, U := by
        apply sum_le_sum
        intro p hp
        by_cases hwi : w p.1 = 0
        · simpa only [hwi, zero_mul, abs_zero] using hU0
        by_cases hvj : v p.2 = 0
        · simpa only [hvj, mul_zero, zero_mul, abs_zero] using hU0
        have hf := mem_filter.mp hp
        obtain ⟨hi, hj⟩ := mem_product.mp hf.1
        have hiN : p.1 ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hjN : p.2 ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        obtain ⟨li, ui, lj, uj⟩ := hSupp p.1 p.2 hiN hjN hwi hvj hf.2
        have hErr := hCell ha.1 ha.2.1 hκ hC₂ (hTn h ha p.1 p.2 li ui lj uj)
        rw [abs_mul, abs_mul]
        unfold U
        rw [pow_two]
        exact mul_le_mul (mul_le_mul (hw.2 p.1) (hv.2 p.2) (abs_nonneg _) hA0) hErr
          (abs_nonneg _) (mul_nonneg hA0 hA0)
      _ = (F.card : ℝ) * U := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) ^ 2 * U := mul_le_mul_of_nonneg_right hCard hU0
      _ = D * (1 + C₂) * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) / 2) ^ 2) *
            q ^ (-(7 / 20000 : ℝ) * n) := by unfold U; ring
      _ ≤ D * (1 + C₂) * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
            q ^ (-(7 / 20000 : ℝ) * n) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq0.le _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hNsq (by positivity)) (by positivity)
      _ = _ := by ring
  rw [actual_divisor_error_split ha.2.1 (n / 2500) w v]
  exact ((abs_add_le _ _).trans (add_le_add hP hC)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem divisor_pair_error_small (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        ∀ w v : ℕ → ℝ, Companion n w → Companion n v → CornerSupport n w v →
          |movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
            (qK K : ℝ) ^ n - idealWeighted n h w v| < ε := by
  obtain ⟨C, hC, hExp⟩ := divisor_pair_error_exp K
  have hq : 1 < (qK K : ℝ) := (by norm_num : (1 : ℝ) < 2).trans_le (qK_cast_ge_two (K := K))
  have hDec := compactLow_eventually_poly_exp hq (by norm_num : (0 : ℝ) < 7 / 20000)
    (show 0 ≤ C / (2 * ε) by positivity) 0 4
  filter_upwards [hExp, hDec] with n hEn hDn
  intro h ha w v hw hv hSupp
  have h1 := hEn h ha w v hw hv hSupp
  have h2 : C * ((n : ℝ) + 1) ^ 4 * (qK K : ℝ) ^ (-(7 / 20000 : ℝ) * (n : ℝ)) ≤ ε / 2 := by
    simp only [pow_zero, mul_one] at hDn
    have hmul := mul_le_mul_of_nonneg_left hDn (show 0 ≤ 2 * ε by positivity)
    have hEq : 2 * ε * (C / (2 * ε) * ((n : ℝ) + 1) ^ 4 *
        (qK K : ℝ) ^ (-(7 / 20000 : ℝ) * (n : ℝ))) =
        C * ((n : ℝ) + 1) ^ 4 * (qK K : ℝ) ^ (-(7 / 20000 : ℝ) * (n : ℝ)) := by
      field_simp
    linarith
  linarith

/-! ### 3. Corner Support Lemmas -/

set_option maxHeartbeats 4000000 in
private theorem smooth_weight_nonzero {x : ℝ} {n d : ℕ}
    (h : s86SmoothDegreeWeight x n d ≠ 0) : 2 * d < n := by
  by_contra! hge
  have hz : (n : ℝ) ≤ 2 * d := by exact_mod_cast hge
  exact h (by
    unfold s86SmoothDegreeWeight halfWeight
    rw [max_eq_left (by linarith only [hz] : (n : ℝ) / 2 - d ≤ 0), zero_mul])

set_option maxHeartbeats 4000000 in
private theorem cornerSupport_ww (x : ℝ) (n : ℕ) :
    CornerSupport n (s86SmoothDegreeWeight x n) (s86SmoothDegreeWeight x n) := by
  intro i j _ _ hi hj hcross
  have h1 := smooth_weight_nonzero hi
  have h2 := smooth_weight_nonzero hj
  exact ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
private theorem inCorner_to_bounds {n d : ℕ} (hn : 0 < n) (hc : InCorner n d) :
    499 * n ≤ 1000 * d ∧ 1000 * d ≤ 501 * n := by
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL := (le_div_iff₀ nr).mp hc.1
  have hU := (div_le_iff₀ nr).mp hc.2
  exact ⟨by exact_mod_cast (show (499 : ℝ) * n ≤ 1000 * d by linarith only [hL]),
    by exact_mod_cast (show (1000 : ℝ) * d ≤ 501 * n by linarith only [hU])⟩

set_option maxHeartbeats 4000000 in
private theorem cornerSupport_hw {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n) :
    CornerSupport n (hWeight x n) (s86SmoothDegreeWeight x n) := by
  intro i j hi _ hI hJ hcross
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hIsupp := hWeight_support hx hn hi hI
  have hIlo := (lt_div_iff₀ nr).mp hIsupp.1
  have hIhi := (div_lt_iff₀ nr).mp hIsupp.2
  have hIloN : 4999 * n ≤ 10000 * i := by
    exact_mod_cast (show (4999 : ℝ) * n ≤ 10000 * i by linarith only [hIlo])
  have hIhiN : 10000 * i ≤ 5001 * n := by
    exact_mod_cast (show (10000 : ℝ) * i ≤ 5001 * n by linarith only [hIhi])
  have hJlt := smooth_weight_nonzero hJ
  exact ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
private theorem cornerSupport_hg {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n) :
    CornerSupport n (hWeight x n) (gWeight n) := by
  intro i j hi _ hI hJ hcross
  exfalso
  have hM := pure_crt_margin hx hn hi hI hJ
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlt : (i : ℝ) + j + (n / 2500 : ℕ) < n := by linarith
  have hltN : i + j + n / 2500 < n := by exact_mod_cast hlt
  omega

set_option maxHeartbeats 4000000 in
private theorem cornerSupport_hu {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n) :
    CornerSupport n (hWeight x n) (uWeight x n) := by
  intro i j hi _ hI hJ _
  have h1 := inCorner_to_bounds hn (corner_hWeight hx hn hi hI)
  have h2 := inCorner_to_bounds hn (corner_uWeight hx hn hJ)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

set_option maxHeartbeats 4000000 in
private theorem cornerSupport_hrev {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n) :
    CornerSupport n (hWeight x n) (reverseWeight n (uWeight x n)) := by
  intro i j hi hj hI hJ _
  have h1 := inCorner_to_bounds hn (corner_hWeight hx hn hi hI)
  have h2 := inCorner_to_bounds hn (corner_reverse_uWeight hx hn hj hJ)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

set_option maxHeartbeats 4000000 in
private theorem cornerSupport_hh {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n) :
    CornerSupport n (hWeight x n) (hWeight x n) := by
  intro i j hi hj hI hJ _
  have h1 := inCorner_to_bounds hn (corner_hWeight hx hn hi hI)
  have h2 := inCorner_to_bounds hn (corner_hWeight hx hn hj hJ)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ### 4. Channel-1 Relative Uniform Bound -/

set_option maxHeartbeats 4000000 in
theorem ch1_actual_relative_uniform {x : ℝ} (hx : 12 ≤ x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      dist (movingGatedBracket n h
        (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
        (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) /
        s86MovingScale n h) 1 < ε := by
  intro ε hε
  filter_upwards [ch1_smooth_euler_relative_uniform (K := K) hx (ε / 2) (by positivity),
    divisor_pair_error_small K (show 0 < ε / 18 by positivity)] with n hEul hErr
  intro h ha
  let w := s86SmoothDegreeWeight x n
  let qn : ℝ := (qK K : ℝ) ^ n
  let S : ℝ := movingSingular h
  let B : ℝ := movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w)
  let I : ℝ := idealWeighted n h w w
  have hqn : 0 < qn := pow_pos (qK_cast_pos (K := K)) n
  have hS1 : (1 : ℝ) / 9 ≤ S := movingSingular_ge_ninth ha.2.2
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS1
  have hIdeal : dist (I / S) 1 < ε / 2 := by
    have hE := hEul h ha
    dsimp only at hE
    rw [← ideal_eq_raw ha.1 n w w] at hE
    exact hE
  have hDiff : dist (B / s86MovingScale n h) (I / S) < ε / 2 := by
    have hB := hErr h ha w w (companion_w x n) (companion_w x n) (cornerSupport_ww x n)
    rw [Real.dist_eq]
    have hEq : B / s86MovingScale n h - I / S = (B / qn - I) / S := by
      unfold s86MovingScale
      change B / (qn * S) - I / S = (B / qn - I) / S
      field_simp [hqn.ne', hS0.ne']
    rw [hEq, abs_div, abs_of_pos hS0]
    apply (div_lt_iff₀ hS0).mpr
    have hMul := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ ε / 2 by positivity)
    linarith only [hB, hMul]
  exact (dist_triangle _ (I / S) _).trans_lt ((add_lt_add hDiff hIdeal).trans_eq (add_halves ε))

/-! ### 5. Unified Collar Companion Vanishing, Channel-3, and Divisor Shell Estimate -/

set_option maxHeartbeats 4000000 in
private theorem ideal_H_tail_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 2 * Real.exp (C * (n : ℝ) ^ ((1 : ℝ) / 4)) / (ch2EulerR K) ^ (n / 3))
      atTop (𝓝 0) := by
  let R := ch2EulerR K
  let D := max C 0
  let L := Real.log R / 8
  let v := R ^ ((-(1 : ℝ)) / 8)
  let T (n : ℕ) := Real.exp (C * (n : ℝ) ^ ((1 : ℝ) / 4))
  have hR := ch2_eulerR_pos (K := K)
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hL : 0 < L := div_pos (Real.log_pos hR) (by norm_num)
  have hD : 0 ≤ D := le_max_right ..
  have hv0 : 0 ≤ v := Real.rpow_nonneg hR0.le _
  have hv1 : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg hR (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * v ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_nonneg hv0])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max 12 ⌈(D / L) ^ 2⌉₊)] with n hn
    have hn12 : 12 ≤ n := (le_max_left ..).trans hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hdN : (D / L) ^ 2 ≤ n := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right 12 ⌈(D / L) ^ 2⌉₊).trans hn)
    have hs : D / L ≤ Real.sqrt n := (Real.le_sqrt (div_nonneg hD hL.le) hnR).mpr hdN
    have hd' : D ≤ L * Real.sqrt n := by
      rw [mul_comm L]
      exact (div_le_iff₀ hL).mp hs
    have hex : C * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) * (Real.log R / 8) := by
      calc
        _ ≤ D * (n : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hnR _)
        _ ≤ D * Real.sqrt n := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hD
        _ ≤ (L * Real.sqrt n) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _)
        _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt hnR, mul_comm]
    let B := (R ^ ((1 : ℝ) / 8)) ^ n
    have hU : T n ≤ B := by
      dsimp only [T, B]
      rw [← Real.rpow_mul_natCast hR0.le, Real.rpow_def_of_pos hR0]
      apply Real.exp_le_exp.mpr
      convert hex using 1
      ring
    have hDen : (R ^ ((1 : ℝ) / 4)) ^ n ≤ R ^ (n / 3) := by
      rw [← Real.rpow_mul_natCast hR0.le, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hR.le
      have h : (n : ℝ) ≤ 4 * ((n / 3 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 4 * (n / 3) by omega)
      linarith
    have hV : B / (R ^ ((1 : ℝ) / 4)) ^ n = v ^ n := by
      dsimp only [B, v]
      rw [← div_pow, ← Real.rpow_sub hR0]
      congr 2
      ring
    have hr : T n / R ^ (n / 3) ≤ v ^ n := by
      apply (div_le_div_of_nonneg_right hU (pow_nonneg hR0.le _)).trans
      rw [← hV]
      exact div_le_div_of_nonneg_left (pow_nonneg (Real.rpow_nonneg hR0.le _) _)
        (pow_pos (Real.rpow_pos_of_pos hR0 _) _) hDen
    change (n : ℝ) ^ 2 * T n / R ^ (n / 3) ≤ (n : ℝ) ^ 2 * v ^ n
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)

set_option maxHeartbeats 4000000 in
theorem collar_companion_zero {x : ℝ} (hx : 20000 < x)
    (u : ℕ → ℕ → ℝ)
    (hu : ∀ n : ℕ, 0 < n → Companion n (u n))
    (hsupp : ∀ n : ℕ, 0 < n → CornerSupport n (hWeight x n) (u n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h
        (movingSmoothDivisor n (hWeight x n))
        (movingSmoothDivisor n (u n))| / s86MovingScale n h < ε := by
  have hTail := (ideal_H_tail_tendsto (K := K) (ch1EulerConst K)).eventually
    (gt_mem_nhds (show 0 < ε / 18 by positivity))
  filter_upwards [divisor_pair_error_small K (show 0 < ε / 18 by positivity),
    hTail, eventually_ge_atTop (1 : ℕ)] with n hErr hIdeal hn
  intro h ha
  let qn : ℝ := (qK K : ℝ) ^ n
  let S : ℝ := movingSingular h
  let B : ℝ := movingGatedBracket n h
    (movingSmoothDivisor n (hWeight x n)) (movingSmoothDivisor n (u n))
  let I : ℝ := idealWeighted n h (hWeight x n) (u n)
  have hqn : 0 < qn := pow_pos (qK_cast_pos (K := K)) n
  have hS1 : (1 : ℝ) / 9 ≤ S := movingSingular_ge_ninth ha.2.2
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS1
  have hdeg : h.natDegree ≤ n := ((natDegree_lt_iff_degree_lt ha.1).mpr ha.2.1).le
  have hE1 : |B / qn - I| < ε / 18 :=
    hErr h ha (hWeight x n) (u n) (companion_H hx hn) (hu n hn) (hsupp n hn)
  have hE2 : |I| < ε / 18 :=
    (ideal_H_companion_bound hx hn ha.1 hdeg (u n) (hu n hn)).trans_lt hIdeal
  have hSum : |B / qn| < ε / 9 := by
    have htri := abs_add_le (B / qn - I) I
    rw [sub_add_cancel] at htri
    linarith only [htri, hE1, hE2]
  have hEq : |B| / s86MovingScale n h = |B / qn| / S := by
    unfold s86MovingScale
    change |B| / (qn * S) = |B / qn| / S
    rw [abs_div, abs_of_pos hqn, div_div]
  rw [hEq]
  apply (div_lt_iff₀ hS0).mpr
  have hMul := mul_le_mul_of_nonneg_left hS1 hε.le
  linarith only [hSum, hMul]

set_option maxHeartbeats 4000000 in
private theorem bracket_divisor_collar_eq {x : ℝ} {n : ℕ} (hn : 0 < n) {h : K[X]}
    (hd : h.degree < n) :
    movingGatedBracket n h
      (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n)) =
    movingGatedBracket n h
      (movingSmoothDivisor n (hWeight x n))
      (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) := by
  rw [movingGatedBracket_comm hd]
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  rw [actual_divisor_collar x hn (mem_monic_layer.mpr F.prop)]

set_option maxHeartbeats 4000000 in
theorem ch3_collar_divisor_zero {x : ℝ} (hx : 20000 < x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h
        (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
        (movingSmoothCollar n (s86SmoothDegreeWeight x n))| /
        s86MovingScale n h < ε := by
  intro ε hε
  filter_upwards [collar_companion_zero (K := K) hx
    (fun n => s86SmoothDegreeWeight x n)
    (fun n _ => companion_w x n)
    (fun n hn => cornerSupport_hw hx hn) hε,
    eventually_ge_atTop (1 : ℕ)] with n hBound hn
  intro h ha
  rw [bracket_divisor_collar_eq hn ha.2.1]
  exact hBound h ha

set_option maxHeartbeats 4000000 in
theorem divisor_shell_estimate_gen :
    SuperPolyChar2.Part63.S94Splice.DivisorShellEstimate K := by
  intro x hx ε hε
  have hε7 : 0 < ε / 7 := by positivity
  filter_upwards [
    collar_companion_zero (K := K) hx (fun n => gWeight n)
      (fun _ hn => companion_g hn) (fun _ hn => cornerSupport_hg hx hn) hε7,
    collar_companion_zero (K := K) hx (fun n => uWeight x n)
      (fun _ hn => companion_u x hn) (fun _ hn => cornerSupport_hu hx hn) hε7,
    collar_companion_zero (K := K) hx (fun n => reverseWeight n (uWeight x n))
      (fun _ hn => companion_reverse_u hx hn) (fun _ hn => cornerSupport_hrev hx hn) hε7,
    collar_companion_zero (K := K) hx (fun n => hWeight x n)
      (fun _ hn => companion_H hx hn) (fun _ hn => cornerSupport_hh hx hn) hε7]
    with n h1 h2 h3 h4
  intro h ha
  have hS : 0 < s86MovingScale n h := scale_pos ha
  let A := movingSmoothDivisor (K := K) n (hWeight x n)
  let t1 := movingGatedBracket n h A (movingSmoothDivisor n (gWeight n))
  let t2 := movingGatedBracket n h A (movingSmoothDivisor n (uWeight x n))
  let t3 := movingGatedBracket n h A (movingSmoothDivisor n (reverseWeight n (uWeight x n)))
  let t4 := movingGatedBracket n h A A
  have hb1 : |t1| / s86MovingScale n h < ε / 7 := h1 h ha
  have hb2 : |t2| / s86MovingScale n h < ε / 7 := h2 h ha
  have hb3 : |t3| / s86MovingScale n h < ε / 7 := h3 h ha
  have hb4 : |t4| / s86MovingScale n h < ε / 7 := h4 h ha
  have hTri : |2 * t1 + 2 * t2 - 2 * t3 + t4| ≤ 2 * |t1| + 2 * |t2| + 2 * |t3| + |t4| := by
    have a1 := abs_add_le (2 * t1 + 2 * t2 - 2 * t3) t4
    have a2 : |2 * t1 + 2 * t2 - 2 * t3| ≤ |2 * t1 + 2 * t2| + |2 * t3| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (2 * t1 + 2 * t2) 0 (2 * t3)
    have a3 := abs_add_le (2 * t1) (2 * t2)
    have h2m (u : ℝ) : |2 * u| = 2 * |u| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2m] at a2
    rw [h2m, h2m] at a3
    linarith only [a1, a2, a3]
  change |2 * t1 + 2 * t2 - 2 * t3 + t4| / s86MovingScale n h ≤ ε
  calc
    _ ≤ (2 * |t1| + 2 * |t2| + 2 * |t3| + |t4|) / s86MovingScale n h :=
      div_le_div_of_nonneg_right hTri hS.le
    _ = 2 * (|t1| / s86MovingScale n h) + 2 * (|t2| / s86MovingScale n h) +
          2 * (|t3| / s86MovingScale n h) + |t4| / s86MovingScale n h := by ring
    _ ≤ ε := by linarith only [hb1, hb2, hb3, hb4]

set_option maxHeartbeats 4000000 in
theorem divisor_shell_estimate :
    SuperPolyChar2.Part63.S94Splice.DivisorShellEstimate (ZMod 2) :=
  divisor_shell_estimate_gen (K := ZMod 2)

end
end Lx3M1

namespace Lx3M2

open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part36b1b SuperPolyChar2.Part63
open scoped Classical Topology

noncomputable section

noncomputable local instance lx3M2FintypeDegreeLT (L : Type*) [Field L] [Fintype L] (i : ℕ) :
    Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

noncomputable local instance lx3M2FintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) :
    Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
theorem compact_axis_signed_cross_bound {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {J d l a r k m n v H D z C : ℕ} {ρ : Fin J → ℕ} {h : K[X]}
    (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hh : h.degree < (n : WithBot ℕ)) (hn : 4 ≤ n) (hn' : d + l + a = n)
    (hm : r + 2 * m = a + 1) (hk : r + a = 2 * k + 1) (hz : 16 * n / J ≤ r)
    (hρ : ∀ i, 0 < ρ i ∧ d + r + v < 2 * (J * ρ i) ∧ 3 * ρ i < m ∧ 2 * ρ i < r)
    (ht : (∑ i, ρ i) = d + r + v)
    (hH : 1 ≤ H) (hv : 6 * H + 2 ≤ v) (hpoly : 8 * n ≤ qK K ^ D)
    (hD : (2 * D + 1) * 8 ^ (2 * J + 1) ≤ H)
    (hbH : (Nat.clog 2 n) ^ 2 + 2 * D ≤ H / 3)
    (hsch : ∀ r d u : ℕ, 16 * n / J ≤ r → d + r + v < 2 * (J * u) → 6 * H + 2 ≤ u ∧ 4 * n ≤ qK K ^ u)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ M F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hγ : ∀ M, ∀ E ∈ L M,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C)
    {R t : ℝ} (hR : 0 < R) (ht' : (qK K : ℝ) ^ (z + 1) ≤ t)
    (hτ : ∀ f : K[X], f.Monic → f.natDegree ≤ n → compactDivisorMass f ≤ R)
    (hshort : 2 * z ≤ H) :
    let S := (range ((Nat.clog 2 n) ^ 2 + 1)).filter fun b => 2 * b + l ≤ d
    let W := R ^ C * (n : ℝ) ^ (3 * J)
    let G := t * R ^ (2 * C)
    compactAxisSignedCross ρ S d l a r β tag h ≤
      2 * (W ^ 2 * G ^ 2 * ((qK K : ℝ) ^ D)⁻¹) := by
  intro S W G
  have h0 := hρ j₀
  have hr : 0 < r := by omega
  have hrr : r ≤ a + 1 := by omega
  have hsize : z ≤ n := by
    have h' := (hsch r d _ hz h0.2.1).1
    omega
  have hρ' (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4 * n ≤ qK K ^ ρ i := by
    have hi := hρ i
    exact ⟨hi.1, by omega, (hsch r d _ hz hi.2.1).2⟩
  rw [compactAxisSignedCross, compact_axis_cross_identity ρ S d l β tag h hm hk]
  refine compact_axis_outer_bound ρ S d l a r k m β tag h
    (fun b hb => (mem_filter.mp hb).2) hr (by positivity) ?_
  intro b hb s M u π hπ Q₀ _ Q₁ hQ
  have hb' := (mem_filter.mp hb).2
  have hbs : s.val.natDegree ≤ (Nat.clog 2 n) ^ 2 := by
    rw [s.property.2]
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hd : 2 * s.val.natDegree + (d - 2 * b) = d := by rw [s.property.2]; omega
  let Q : Fin 2 → K[X] := ![Q₀.val, Q₁.val]
  have hQm (i : Fin 2) : IsMonicOfDegree (Q i) (d - 2 * b) := by
    fin_cases i
    · exact ⟨Q₀.property.2, Q₀.property.1⟩
    · exact ⟨Q₁.property.2, Q₁.property.1⟩
  have hne : Q 0 ≠ Q 1 := fun he => (mem_erase.mp hQ).1 (Subtype.ext he.symm)
  have hM : IsMonicOfDegree M.val l := ⟨M.property.2, M.property.1⟩
  obtain ⟨hpm, hpd, hpi⟩ := mem_monicIrredFinsetK.mp hπ
  have hpm' : IsMonicOfDegree π r := ⟨hpd, hpm⟩
  have hG : (∑ E ∈ L M.val, ‖γ M.val E‖) ≤ G := by
    have hE (E) (hE : E ∈ L M.val) : compactDivisorMass E ≤ R :=
      hτ E (hL _ E hE).1 ((hL _ E hE).2.trans hsize)
    refine (compact_axis_short_tag_norm _ γ
      (hτ M.val M.property.1 (by rw [M.property.2]; omega)) hE (hγ M.val)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard := compact_axis_label_card (L M.val) (fun E hE => (hL _ E hE).2)
    exact (show ((L M.val).card : ℝ) ≤ (qK K : ℝ) ^ (z + 1) by exact_mod_cast hcard).trans ht'
  have hW (U : MonicDegK K k) (i) :
      ‖compactAxisFrozen ρ β s.val (Q i) h M.val π a U‖ ≤ W := by
    have hDg : (s.val ^ 2 * Q i).natDegree = d := by
      rw [(s.property.1.pow 2).natDegree_mul (hQm i).monic, natDegree_pow, (hQm i).natDegree_eq, hd]
    have hDm := (s.property.1.pow 2).mul (hQm i).monic
    refine (compact_axis_frozen_norm_le β U s.property.1 (hQm i).monic hM hpm' hh
      hk hrr hn (by rwa [hDg]) hρ').trans ?_
    exact mul_le_mul_of_nonneg_right ((hβ ⟨_, hDm, hDg⟩).trans
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hτ _ hDm (by omega)) _)) (by positivity)
  exact (le_abs_self _).trans (compact_axis_scheduled_pair j₀ hinj s.property.1 hQm hne
    hM hpm' hpi hh (by omega) hd hn' hbs hm hk hz (fun i => (hρ i).2) ht
    hH hv hpoly hD hbH hsch L γ (hTag M.val) (fun E he =>
      ⟨(hL _ E he).1, (Nat.mul_le_mul_left _ (hL _ E he).2).trans hshort⟩)
    (fun U _ => hW U) hG)

set_option maxHeartbeats 4000000 in
theorem compact_axis_long_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d l z : ℕ,
    3 * (Nat.clog 2 n) ^ 2 + l ≤ d → 68 * n ≤ J * (n - 2 * d) → (z : ℝ) + 1 ≤ δ * (n : ℝ) →
    ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
    ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l + (n - d - l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) →
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n - d - l)
      (compactAxisCoupled h α β (compactAxisShortTag L γ)) / (qK K : ℂ) ^ n‖ * (n : ℝ) ^ B ≤ 1 := by
  obtain ⟨R, hR, N₁, hN₁⟩ := compact_axis_pair_params hJ
  obtain ⟨N₂, hN₂⟩ := compact_axis_offdiagonal_uniform K hJ C B
  let p := compactAxisAlphaCut (B + 1 + 1) (2 * C + 2) C
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hq' : (1 : ℝ) < qK K := by exact_mod_cast hq
  obtain ⟨δ, hδ, hδR, habs⟩ := compact_axis_gain_absorb (qK K : ℝ) hq' hR J C (2 * (B + p) + 2)
  obtain ⟨A, hA, hτ⟩ := compact_axis_tau_envelope K hδ
  obtain ⟨N₃, hN₃⟩ := habs A hA
  refine ⟨δ, hδ, max 4 (max N₁ (max N₂ N₃)), ?_⟩
  intro n hn d l z hg hw hz h hne hh α β L γ hα hβ hL hγ
  obtain ⟨hn₀, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁, hn''⟩ := max_le_iff.mp hn'
  obtain ⟨hn₂, hn₃⟩ := max_le_iff.mp hn''
  obtain ⟨v, H, D, hJv, hH, hv, _, hRD, hpoly, hD, hbH, hsch⟩ := hN₁ n hn₁ _ hq
  obtain ⟨r, k, m, hr, _, _, ha, hm, hk, hmon, ht, hρ, hpay⟩ := hN₂ n hn₂ d l v hg hw hJv
  let T : K[X] → K[X] → Finset K[X] := fun M F =>
    if F = 0 then ∅ else (L M).filter (fun E => E ∣ F)
  have hT (M F) : T M F ⊆ monicDivisorsK F := by
    by_cases hf : F = 0
    · simp [T, hf]
    intro E hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact (mem_monicDivisorsK hf).mpr ⟨(hL _ _ (mem_filter.mp hE).1).1, (mem_filter.mp hE).2⟩
  have hTag (M F : K[X]) (hf : F ≠ 0) :
      compactAxisTag T γ M F = compactAxisShortTag L γ M F := by
    simp only [compactAxisTag, T, ite_eq_right hf, compactAxisShortTag]
  have hsame : compactAxisCoupled h α β (compactAxisShortTag L γ) =
      compactAxisCoupled h α β (compactAxisTag T γ) := by
    funext D₀ A₀ M F
    by_cases hf : F = 0
    · simp [compactAxisCoupled, hf, muK_zero]
    · simp only [compactAxisCoupled, hTag M F hf]
  have hγ' (M F) (E) (hE : E ∈ T M F) :
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C := by
    by_cases hf : F = 0
    · simp [T, hf] at hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact hγ _ _ (mem_filter.mp hE).1
  have hshort : 2 * z ≤ H := by
    have hRD' : (n : ℝ) ≤ (R : ℝ) * D := by exact_mod_cast hRD
    have hsz : (2 : ℝ) * (z : ℝ) ≤ D := by
      calc
        (2 : ℝ) * (z : ℝ) ≤ 2 * δ * n := by linarith only [hz]
        _ ≤ 2 * δ * ((R : ℝ) * D) := mul_le_mul_of_nonneg_left hRD' (by positivity)
        _ ≤ D := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hδR
    have hd : 2 * z ≤ D := by exact_mod_cast hsz
    omega
  have hq0 : 0 < (qK K : ℝ) := zero_lt_one.trans hq'
  have hcard : (qK K : ℝ) ^ (z + 1) ≤ (qK K : ℝ) ^ (δ * (n : ℝ)) := by
    rw [← Real.rpow_natCast (qK K : ℝ) (z + 1), Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hq'.le hz
  rw [hsame]
  refine (hpay h hne hh α β T γ hα hβ hT hγ').2 ?_
  exact (compact_axis_signed_cross_bound ⟨0, hJ⟩ hmon.injective hh hn₀ ha hm hk hr hρ ht
    hH hv hpoly hD hbH hsch β _ L γ hTag hL hβ hγ
    (mul_pos hA (Real.rpow_pos_of_pos hq0 _)) hcard (hτ n) hshort).trans
      (hN₃ n hn₃ D hRD)

set_option maxHeartbeats 4000000 in
theorem compact_brun_axis_power (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {δ : ℝ} (hδ : 0 < δ) (B : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
      ∀ d l z : ℕ, 3 * (Nat.clog 2 n) ^ 2 + l ≤ d →
        (d : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) → (z : ℝ) + 1 ≤ η * (n : ℝ) →
        ∀ b : ℝ, CompactBrunAxisShape n h d l z b →
          |b / (qK K : ℝ) ^ n| * (n : ℝ) ^ B ≤ 1 := by
  obtain ⟨J, hJge⟩ := exists_nat_ge (68 / δ)
  have hJ : 0 < J := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < 68 / δ) hJge)
  have hJδ : (68 : ℝ) ≤ δ * J := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hJge
  obtain ⟨η, hη, N, hN⟩ := compact_axis_long_uniform K hJ 2 B
  refine ⟨η, hη, eventually_atTop.mpr ⟨N, fun n hn h hne hh d l z hg hd hz b hb => ?_⟩⟩
  have h2d : 2 * d ≤ n := by
    have h1 : (2 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
      have h0 : 0 ≤ δ * (n : ℝ) := by positivity
      linarith only [hd, h0]
    exact_mod_cast h1
  have hmargin : 68 * n ≤ J * (n - 2 * d) := by
    have hgap : δ * (n : ℝ) ≤ ((n - 2 * d : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2d]
      push_cast
      have h0 : 0 ≤ δ * (n : ℝ) := by positivity
      linarith only [hd, h0]
    exact_mod_cast (show (68 : ℝ) * (n : ℝ) ≤ (J : ℝ) * ((n - 2 * d : ℕ) : ℝ) from
      (mul_le_mul_of_nonneg_right hJδ (by positivity)).trans
        ((by ring : δ * (J : ℝ) * (n : ℝ) = (J : ℝ) * (δ * (n : ℝ))).le.trans
          (mul_le_mul_of_nonneg_left hgap (by positivity))))
  obtain ⟨α, β, L, γ, hα, hβ, hL, hγ, hbeq⟩ := hb
  have hspec := hN n hn d l z hg hmargin hz h hne hh α β L γ hα hβ hL hγ
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast, hbeq]
  exact hspec

set_option maxHeartbeats 4000000 in
private theorem compact_brun_short_cost {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (((24 * Nat.clog 2 n) * (n / (Nat.clog 2 n) ^ 3) : ℕ) : ℝ) + 1 ≤ η * (n : ℝ) := by
  obtain ⟨b, hb⟩ := exists_nat_gt (48 / η)
  filter_upwards [compactBrun_clog_budget, compactBrun_clog_atTop.eventually
    (eventually_ge_atTop b), eventually_ge_atTop b] with n hn hb' hnb
  let u := Nat.clog 2 n
  let L := (24 * u) * (n / u ^ 3)
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 22) hn.2.1
  have hb2 : (b : ℝ) ≤ (u : ℝ) ^ 2 := by
    exact_mod_cast (show b ≤ u ^ 2 from hb'.trans (le_self_pow₀ hu (by decide)))
  have h1 := (div_lt_iff₀ hη).mp (hb.trans_le hb2)
  have h2 := (div_lt_iff₀ hη).mp (hb.trans_le (Nat.cast_le.mpr hnb))
  have h0 : u ^ 2 * L ≤ 24 * n := by
    calc
      _ = 24 * ((n / u ^ 3) * u ^ 3) := by dsimp only [L]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hc : (u : ℝ) ^ 2 * (L : ℝ) ≤ 24 * (n : ℝ) := by exact_mod_cast h0
  have hh : 48 * (L : ℝ) ≤ 24 * ((n : ℝ) * η) := by
    calc
      _ ≤ ((u : ℝ) ^ 2 * η) * (L : ℝ) := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ = (u : ℝ) ^ 2 * (L : ℝ) * η := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hη.le).trans (le_of_eq (by ring))
  change (L : ℝ) + 1 ≤ η * (n : ℝ)
  linarith

set_option maxHeartbeats 4000000 in
private theorem compact_brun_sum6 {S : Finset (ℕ × ℕ)} {n : ℕ} {ε : ℝ}
    (hS : S ⊆ (range (n + 1)) ×ˢ (range (n + 1)))
    (hn : 1 ≤ n) (hεn : 32 < ε * (n : ℝ)) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| * (n : ℝ) ^ 6 ≤ 8 * (n : ℝ)) :
    (n : ℝ) ^ 2 * ∑ p ∈ S, |f p| < ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (S.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have h := card_le_card hS
    rw [card_product, card_range] at h
    have hr : (S.card : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by exact_mod_cast h
    exact hr.trans (by nlinarith)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (n : ℝ) ^ 4)
  calc
    _ = (∑ p ∈ S, |f p|) * (n : ℝ) ^ 6 := by ring
    _ ≤ ∑ _ ∈ S, (8 : ℝ) * (n : ℝ) := by rw [sum_mul]; exact sum_le_sum hf
    _ = (S.card : ℝ) * (8 * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * (n : ℝ) ^ 2 * (8 * (n : ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 32 * (n : ℝ) ^ 3 := by ring
    _ < ε * (n : ℝ) * (n : ℝ) ^ 3 := mul_lt_mul_of_pos_right hεn (by positivity)
    _ = ε * (n : ℝ) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
private theorem compact_brun_four_row {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {δ : ℝ} {n i j u y z : ℕ} {h : K[X]}
    (hδ : 0 < δ) (hn : 1 ≤ n) (hu : 1 ≤ u) (hd : h.degree < (n : WithBot ℕ))
    (hy : 30 * u ^ 4 ≤ y) (hfit : (24 * u) * z ≤ min i j)
    (hδn : (((24 * u) * z : ℕ) : ℝ) + 1 ≤ δ / 2 * (n : ℝ))
    (hi : (i : ℝ) ≤ (1 / 2 - δ) * (n : ℝ)) (hj : (j : ℝ) ≤ (1 / 2 - δ) * (n : ℝ))
    (hij : i ≤ j + 6 * u ^ 4) (hji : j ≤ i + 6 * u ^ 4)
    (hAxis : ∀ d l : ℕ, ∀ b : ℝ, 3 * u ^ 2 + l ≤ d →
      (d : ℝ) ≤ (1 / 2 - δ / 2) * (n : ℝ) →
      CompactBrunAxisShape n h d l ((24 * u) * z) b →
        |b / (qK K : ℝ) ^ n| * (n : ℝ) ^ 6 ≤ 1) :
    |compactBrunFourCells (compactBrunBand K y z) (24 * u) z n i j h / (qK K : ℝ) ^ n| *
      (n : ℝ) ^ 6 ≤ 8 * (n : ℝ) := by
  let I := compactBrunBand K y z
  let R := 24 * u
  let qn := (qK K : ℝ) ^ n
  let s := 2 * (R * z)
  have hu24 : u ^ 2 ≤ u ^ 4 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 4)
  have hIdeg (P : K[X]) (hP : P ∈ I) : P.Monic ∧ y ≤ P.natDegree ∧ P.natDegree ≤ z := by
    obtain ⟨hp, _, hyP, hzP⟩ := mem_compactBrunBand.mp hP
    exact ⟨hp, hyP, hzP⟩
  have hIirred (P : K[X]) (hP : P ∈ I) : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
    obtain ⟨hp, hir, _, hzP⟩ := mem_compactBrunBand.mp hP
    exact ⟨hp, hir, hzP⟩
  have hi2s : 2 * i + 2 * s ≤ n := by
    have h1 : (2 : ℝ) * (i : ℝ) + 2 * (s : ℝ) ≤ (n : ℝ) := by
      have hsR : (s : ℝ) = 2 * (((R * z : ℕ) : ℝ)) := by dsimp only [s]; push_cast; ring
      change (((R * z : ℕ) : ℝ)) + 1 ≤ δ / 2 * (n : ℝ) at hδn
      linarith only [hi, hδn, hsR]
    exact_mod_cast h1
  have hj2s : 2 * j + 2 * s ≤ n := by
    have h1 : (2 : ℝ) * (j : ℝ) + 2 * (s : ℝ) ≤ (n : ℝ) := by
      have hsR : (s : ℝ) = 2 * (((R * z : ℕ) : ℝ)) := by dsimp only [s]; push_cast; ring
      change (((R * z : ℕ) : ℝ)) + 1 ≤ δ / 2 * (n : ℝ) at hδn
      linarith only [hj, hδn, hsR]
    exact_mod_cast h1
  let T (e : ℕ) :=
    (movingGatedBracket n h (compactBrunPlain j) (compactBrunDown I R i e) +
     movingGatedBracket n h (compactBrunShort I R i) (compactBrunDown I R j e) +
     movingGatedBracket n h (compactBrunUp I R i e) (compactBrunShort I R j) +
     movingGatedBracket n h (compactBrunUp I R j e) (compactBrunDouble I R i))
  have hpoint (e : ℕ) : |T e / qn| * (n : ℝ) ^ 6 ≤ 4 := by
    by_cases he : (compactBrunTags I R e).Nonempty
    · obtain ⟨S0, hS0⟩ := he
      obtain ⟨_, hez⟩ := compactBrun_tag_degree hIdeg hS0
      obtain ⟨h1, h2, h3, h4, _, _, hsum⟩ :=
        compactBrun_migration_window hIdeg ⟨S0, hS0⟩ hy hfit le_rfl hi2s hj2s hij hji
      obtain ⟨ha, hb, hc, hf⟩ :=
        compact_axis_four_shapes (i := i) (j := j) hd hIirred hez (by omega)
      have heR : (e : ℝ) ≤ ((R * z : ℕ) : ℝ) := Nat.cast_le.mpr hez
      have hδn' : ((R * z : ℕ) : ℝ) + 1 ≤ δ / 2 * (n : ℝ) := hδn
      have hδ0 : 0 ≤ δ * (n : ℝ) := by positivity
      have hb₁ := hAxis j (i - e) _ (by omega) (by linarith only [hj, hδ0]) ha
      have hb₂ := hAxis i (j - e) _ (by omega) (by linarith only [hi, hδ0]) hb
      have hb₃ := hAxis (i + e) j _ (by omega) (by push_cast; linarith only [hi, heR, hδn']) hc
      have hb₄ := hAxis (j + e) i _ (by omega) (by push_cast; linarith only [hj, heR, hδn']) hf
      have hquad (a b c f : ℝ) (hA : |a| * (n : ℝ) ^ 6 ≤ 1) (hB : |b| * (n : ℝ) ^ 6 ≤ 1)
          (hC : |c| * (n : ℝ) ^ 6 ≤ 1) (hD : |f| * (n : ℝ) ^ 6 ≤ 1) :
          |a + b + c + f| * (n : ℝ) ^ 6 ≤ 4 := by
        have ht : |a + b + c + f| ≤ |a| + |b| + |c| + |f| := by
          linarith only [abs_add_le a b, abs_add_le (a + b) c, abs_add_le (a + b + c) f]
        exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n : ℝ) ^ 6)).trans (by linarith)
      dsimp only [T]
      rw [add_div, add_div, add_div]
      exact hquad _ _ _ _ hb₁ hb₂ hb₃ hb₄
    · have hz0 := not_nonempty_iff_eq_empty.mp he
      simp [T, movingGatedBracket, compactBrunUp, compactBrunDown,
        compactBrunRow, compactBrunTagsOn, hz0]
  change |(∑ e ∈ range (R * z + 1), T e) / qn| * (n : ℝ) ^ 6 ≤ 8 * (n : ℝ)
  rw [sum_div]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (by positivity : 0 ≤ (n : ℝ) ^ 6)) ?_
  rw [sum_mul]
  refine (sum_le_sum (fun e _ => hpoint e)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact_mod_cast (show (R * z + 1) * 4 ≤ 8 * n by omega)

set_option maxHeartbeats 4000000 in
private theorem compact_brun_four_uniform {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
      ∀ S ⊆ compactBrunThinSeam δ n,
        (n : ℝ) ^ 2 * (∑ p ∈ S,
          |compactBrunFourCells (compactBrunBand K (30 * (Nat.clog 2 n) ^ 4) (n / (Nat.clog 2 n) ^ 3))
            (24 * Nat.clog 2 n) (n / (Nat.clog 2 n) ^ 3) n p.1 p.2 h / (qK K : ℝ) ^ n|) < ε := by
  obtain ⟨η, hη, hAxis⟩ := compact_brun_axis_power K (by positivity : 0 < δ / 2) 6
  obtain ⟨b, hb⟩ := exists_nat_gt (32 / ε)
  filter_upwards [hAxis, compact_brun_short_cost hη,
    compact_brun_short_cost (by positivity : 0 < δ / 2),
    compact_brun_short_cost (by norm_num : 0 < (1 / 10 : ℝ)),
    compactBrun_clog_budget, eventually_ge_atTop b] with n hA hηn hδn h10 hlog hb'
  intro h hne hd S hS
  have hεn : 32 < ε * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hb.trans_le (Nat.cast_le.mpr hb'))
  let u := Nat.clog 2 n
  let z := n / u ^ 3
  let L := (24 * u) * z
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 22) hlog.2.1
  have h10' : 10 * L ≤ n := by
    exact_mod_cast (show (10 : ℝ) * (L : ℝ) ≤ n by
      change (L : ℝ) + 1 ≤ (1 / 10 : ℝ) * (n : ℝ) at h10
      linarith)
  refine compact_brun_sum6 (hS.trans (filter_subset _ _)) hlog.1 hεn _ ?_
  intro p hp
  obtain ⟨hi10, hj10, hi, hj, hij, hji⟩ := (mem_filter.mp (hS hp)).2
  have hfit : L ≤ min p.1 p.2 := by omega
  exact compact_brun_four_row (u := u) (z := z) (y := 30 * u ^ 4)
    hδ hlog.1 hu hd le_rfl hfit hδn hi hj hij hji
    (fun d l b hgap hcap hs => hA h hne hd d l L hgap hcap hηn b hs)

set_option maxHeartbeats 4000000 in
theorem compact_brun_thin_uniform {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
      ∀ S ⊆ compactBrunThinSeam δ n,
        (n : ℝ) ^ 2 * (∑ p ∈ S, |moveCofactorCell n h p.1 p.2 / (qK K : ℝ) ^ n|) < ε := by
  have hε' : 0 < ε / 3 := by positivity
  filter_upwards [compactBrunFifth_uniform (K := K) hδ hε',
    compact_brun_four_uniform (K := K) hδ hε',
    compactBrunActualCorrection_uniform (K := K) hε',
    compact_brun_short_cost (by norm_num : 0 < (1 / 10 : ℝ))] with n h5 h4 h0 hsmall
  intro h hne hd S hS
  have hsub := hS.trans (filter_subset _ _)
  have hF := h5 h hne hd S hS
  have hG := h4 h hne hd S hS
  have hC := h0 h hd S hsub
  let u := Nat.clog 2 n
  let z := n / u ^ 3
  let y := 30 * u ^ 4
  have h10 : 10 * ((24 * u) * z) ≤ n := by
    exact_mod_cast (show (10 : ℝ) * (((24 * u) * z : ℕ) : ℝ) ≤ (n : ℝ) by
      dsimp only [z, u]
      linarith only [hsmall])
  have he (p : ℕ × ℕ) (hp : p ∈ S) :
      moveCofactorCell n h p.1 p.2 =
        compactBrunFifth n p.1 p.2 u y z h -
        compactBrunFourCells (compactBrunBand K y z) (24 * u) z n p.1 p.2 h +
        compactBrunActualCorrection n u p.1 p.2 h := by
    obtain ⟨hi10, hj10, _⟩ := (mem_filter.mp (hS hp)).2
    obtain ⟨hi', hj'⟩ := mem_product.mp (hsub hp)
    exact compactBrun_cell_reindex hd (Nat.le_of_lt_succ (mem_range.mp hi'))
      (Nat.le_of_lt_succ (mem_range.mp hj')) (by omega)
  let qn := (qK K : ℝ) ^ n
  calc
    _ ≤ (n : ℝ) ^ 2 * ∑ p ∈ S, (|compactBrunFifth n p.1 p.2 u y z h / qn| +
        |compactBrunFourCells (compactBrunBand K y z) (24 * u) z n p.1 p.2 h / qn| +
        |compactBrunActualCorrection n u p.1 p.2 h / qn|) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun p hp => ?_
      rw [he p hp, add_div, sub_div]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ < ε := by
      rw [sum_add_distrib, sum_add_distrib, mul_add, mul_add]
      exact (add_lt_add (add_lt_add hF hG) hC).trans_le (by linarith)

set_option maxHeartbeats 4000000 in
private theorem moveCofactorCell_eq_plain {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n d e : ℕ} {h : K[X]} (hd : h.degree < (n : WithBot ℕ)) (hdi : d ≤ n) (hei : e ≤ n) :
    moveCofactorCell n h d e =
      movingGatedBracket n h (compactBrunPlain d) (compactBrunPlain e) := by
  unfold moveCofactorCell movingGatedBracket
  refine sum_congr rfl fun F _ => ?_
  by_cases hc : IsCoprime h F.val
  · have hG : (F.val + h).Monic ∧ (F.val + h).natDegree = n := (monicMovingShift hd F).property
    simp only [hc, ite_true, compactBrunRow_mu F.property.1 F.property.2 hdi,
      compactBrunRow_mu hG.1 hG.2 hei]
  · simp [hc]

set_option maxHeartbeats 4000000 in
private theorem moveCofactorCell_comm {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n d e : ℕ} {h : K[X]} (hd : h.degree < (n : WithBot ℕ)) :
    moveCofactorCell n h d e = moveCofactorCell n h e d := by
  unfold moveCofactorCell
  exact movingGatedBracket_comm hd _ _

set_option maxHeartbeats 4000000 in
private def compactActiveBox (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ (range (n + 1))).filter fun p =>
    (p.1 : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) ∧ (p.2 : ℝ) ≤ (1 / 2 - δ) * (n : ℝ)

set_option maxHeartbeats 4000000 in
private def compactBoxOne (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (compactActiveBox δ n).filter fun p => p.2 + 6 * (Nat.clog 2 n) ^ 4 ≤ p.1

set_option maxHeartbeats 4000000 in
private def compactBoxTwo (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (compactActiveBox δ n \ compactBoxOne δ n).filter fun p => p.1 + 6 * (Nat.clog 2 n) ^ 4 ≤ p.2

set_option maxHeartbeats 4000000 in
private def compactBoxMiddle (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (compactActiveBox δ n \ compactBoxOne δ n) \ compactBoxTwo δ n

set_option maxHeartbeats 4000000 in
private def compactBoxThin (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  compactBoxMiddle δ n ∩ compactBrunThinSeam δ n

set_option maxHeartbeats 4000000 in
private def compactBoxLow (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  compactBoxMiddle δ n \ compactBrunThinSeam δ n

set_option maxHeartbeats 4000000 in
private def compactBoxPiece {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (x : ℝ) (n : ℕ) (h : K[X]) (S : Finset (ℕ × ℕ)) : ℝ :=
  (∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
    moveCofactorCell n h p.1 p.2) / s86MovingScale n h

set_option maxHeartbeats 4000000 in
private theorem compact_boxOne_mem {δ : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ compactBoxOne δ n) :
    p.1 ≤ n ∧ p.2 ≤ n ∧ (p.1 : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) ∧
      (p.2 : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) ∧ p.2 + 6 * (Nat.clog 2 n) ^ 4 ≤ p.1 := by
  obtain ⟨hact, hgap⟩ := mem_filter.mp hp
  obtain ⟨hidx, h1, h2⟩ := mem_filter.mp hact
  obtain ⟨hi, hj⟩ := mem_product.mp hidx
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hi), Nat.le_of_lt_succ (mem_range.mp hj), h1, h2, hgap⟩

set_option maxHeartbeats 4000000 in
private theorem compact_boxTwo_mem {δ : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ compactBoxTwo δ n) :
    p.1 ≤ n ∧ p.2 ≤ n ∧ (p.1 : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) ∧
      (p.2 : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) ∧ p.1 + 6 * (Nat.clog 2 n) ^ 4 ≤ p.2 := by
  obtain ⟨hrem, hgap⟩ := mem_filter.mp hp
  obtain ⟨hact, _⟩ := Finset.mem_sdiff.mp hrem
  obtain ⟨hidx, h1, h2⟩ := mem_filter.mp hact
  obtain ⟨hi, hj⟩ := mem_product.mp hidx
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hi), Nat.le_of_lt_succ (mem_range.mp hj), h1, h2, hgap⟩

set_option maxHeartbeats 4000000 in
private theorem compact_boxLow_mem {δ : ℝ} {n : ℕ} (hn : 600 * (Nat.clog 2 n) ^ 4 ≤ n)
    {p : ℕ × ℕ} (hp : p ∈ compactBoxLow δ n) : 100 * p.1 ≤ 11 * n ∧ 100 * p.2 ≤ 11 * n := by
  obtain ⟨hmid, hthin⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hrem, hout₂⟩ := Finset.mem_sdiff.mp hmid
  obtain ⟨hb, hout₁⟩ := Finset.mem_sdiff.mp hrem
  obtain ⟨hidx, ha, hb'⟩ := mem_filter.mp hb
  have hleft : p.1 < p.2 + 6 * (Nat.clog 2 n) ^ 4 :=
    lt_of_not_ge fun h => hout₁ (mem_filter.mpr ⟨hb, h⟩)
  have hright : p.2 < p.1 + 6 * (Nat.clog 2 n) ^ 4 :=
    lt_of_not_ge fun h => hout₂ (mem_filter.mpr ⟨hrem, h⟩)
  have hlow : 10 * p.1 < n ∨ 10 * p.2 < n := by
    by_contra! hc
    exact hthin (mem_filter.mpr ⟨hidx, hc.1, hc.2, ha, hb', hleft.le, hright.le⟩)
  omega

set_option maxHeartbeats 4000000 in
private theorem compact_low_width_eventually :
    ∀ᶠ n : ℕ in atTop, 600 * (Nat.clog 2 n) ^ 4 ≤ n := by
  filter_upwards [eventually_ge_atTop 1,
    (compactBrun_clog_div 4).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 600))] with n hn h
  have ht := (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp h
  exact_mod_cast (show (600 : ℝ) * (Nat.clog 2 n : ℝ) ^ 4 ≤ (n : ℝ) by linarith)

set_option maxHeartbeats 4000000 in
private theorem compact_brun_vanish {x : ℝ} {n i : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hi : ¬ (i : ℝ) ≤ (1 / 2 - 1 / x) * (n : ℝ)) : s86SmoothDegreeWeight x n i = 0 := by
  apply s86SmoothDegreeWeight_zero_of_near
  rw [← le_div_iff₀ hx]
  have hi' : 1 / 2 - 1 / x < (i : ℝ) / n :=
    (lt_div_iff₀ (by positivity)).mpr (lt_of_not_ge hi)
  linarith

set_option maxHeartbeats 4000000 in
private theorem compact_box_split {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {x : ℝ} {n : ℕ} (hx : 0 < x) (hn : 1 ≤ n) {h : K[X]} (hd : h.degree < (n : WithBot ℕ)) :
    movingGatedBracket n h
      (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
      (movingSmoothCofactor n (s86SmoothDegreeWeight x n)) / s86MovingScale n h =
      compactBoxPiece x n h (compactBoxOne (1 / x) n) +
      compactBoxPiece x n h (compactBoxTwo (1 / x) n) +
      compactBoxPiece x n h (compactBoxThin (1 / x) n) +
      compactBoxPiece x n h (compactBoxLow (1 / x) n) := by
  let f := fun p : ℕ × ℕ => s86SmoothDegreeWeight x n p.1 *
    s86SmoothDegreeWeight x n p.2 * moveCofactorCell n h p.1 p.2
  let B := compactActiveBox (1 / x) n
  let A₁ := compactBoxOne (1 / x) n
  let A₂ := compactBoxTwo (1 / x) n
  let M := compactBoxMiddle (1 / x) n
  let T := compactBrunThinSeam (1 / x) n
  have hcut : (∑ p ∈ (range (n + 1)) ×ˢ (range (n + 1)), f p) = ∑ p ∈ B, f p := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hout
    by_cases hi : (p.1 : ℝ) ≤ (1 / 2 - 1 / x) * (n : ℝ)
    · have hj : ¬ (p.2 : ℝ) ≤ (1 / 2 - 1 / x) * (n : ℝ) := fun hj => hout (mem_filter.mpr ⟨hp, hi, hj⟩)
      simp only [f, compact_brun_vanish hx (by omega) hj, mul_zero, zero_mul]
    · simp only [f, compact_brun_vanish hx (by omega) hi, zero_mul]
  have h₁ : A₁ ⊆ B := filter_subset _ _
  have h₂ : A₂ ⊆ B \ A₁ := filter_subset _ _
  have hT : M ∩ T ⊆ M := inter_subset_left
  have hM : M \ (M ∩ T) = M \ T := by ext p; simp only [Finset.mem_sdiff, mem_inter]; tauto
  have h₁' := sum_sdiff (f := f) h₁
  have h₂' := sum_sdiff (f := f) h₂
  have hT' := sum_sdiff (f := f) hT
  change (∑ p ∈ M, f p) + ∑ p ∈ A₂, f p = ∑ p ∈ B \ A₁, f p at h₂'
  rw [hM] at hT'
  rw [s94_cofactor_cells_expansion n hd (s86SmoothDegreeWeight x n)]
  unfold compactBoxPiece
  rw [← add_div, ← add_div, ← add_div]
  apply congrArg (fun a => a / s86MovingScale n h)
  change (∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), f (d, e)) =
    (∑ p ∈ A₁, f p) + (∑ p ∈ A₂, f p) + (∑ p ∈ M ∩ T, f p) + (∑ p ∈ M \ T, f p)
  rw [← sum_product, hcut]
  linarith only [h₁', h₂', hT']

set_option maxHeartbeats 4000000 in
private theorem compact_box_piece_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (x : ℝ) {n : ℕ} {h : K[X]} (ha : MovingPrimePower.Admissible n h) (S : Finset (ℕ × ℕ)) :
    |compactBoxPiece x n h S| ≤
      9 * ((n : ℝ) ^ 2 * ∑ p ∈ S, |moveCofactorCell n h p.1 p.2 / (qK K : ℝ) ^ n|) := by
  have hl := movingSingular_ge_ninth ha.2.2
  have hp : 0 < movingSingular h := by linarith
  let f (p : ℕ × ℕ) := moveCofactorCell n h p.1 p.2 / (qK K : ℝ) ^ n
  let w := s86SmoothDegreeWeight x n
  rw [compactBoxPiece, s86MovingScale, ← div_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |w p.1 * w p.2 * f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n : ℝ) ^ 2 * |f p| := by
      refine sum_le_sum fun p _ => ?_
      have hw (d : ℕ) : w d ≤ (n : ℝ) :=
        (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hw1 := s94_smooth_weight_nonneg x n p.1
      have hw2 := s94_smooth_weight_nonneg x n p.2
      rw [abs_mul, abs_of_nonneg (mul_nonneg hw1 hw2), sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw _) (hw _) hw2 (by positivity)) (abs_nonneg _)
    _ = (n : ℝ) ^ 2 * ∑ p ∈ S, |f p| := (mul_sum ..).symm
    _ ≤ _ := by
      have h0 : (1 : ℝ) ≤ 9 * movingSingular h := by linarith
      have h1 : 0 ≤ (n : ℝ) ^ 2 * ∑ p ∈ S, |f p| :=
        mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right h0 h1]

set_option maxHeartbeats 4000000 in
private theorem compact_box_piece_power {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (x : ℝ) {n : ℕ} {h : K[X]} (hn : 1 ≤ n) (ha : MovingPrimePower.Admissible n h)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ (range (n + 1)) ×ˢ (range (n + 1)))
    (hp : ∀ p ∈ S, |moveCofactorCell n h p.1 p.2 / (qK K : ℝ) ^ n| * (n : ℝ) ^ 5 ≤ 1) :
    |compactBoxPiece x n h S| ≤ 36 / (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hC : (S.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have hc : S.card ≤ (n + 1) * (n + 1) := (card_le_card hS).trans_eq (by simp)
    have hc' : (S.card : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by exact_mod_cast hc
    exact hc'.trans (by nlinarith)
  refine (compact_box_piece_le x ha S).trans ?_
  have hsum : (∑ p ∈ S, |moveCofactorCell n h p.1 p.2 / (qK K : ℝ) ^ n|) ≤
      4 * (n : ℝ) ^ 2 / (n : ℝ) ^ 5 := by
    apply (le_div_iff₀ (pow_pos hn0 _)).mpr
    rw [sum_mul]
    exact (sum_le_sum (fun p hp' => hp p hp')).trans (by simpa using hC)
  calc
    _ ≤ 9 * ((n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 / (n : ℝ) ^ 5)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by norm_num)
    _ = _ := by field_simp; norm_num

set_option maxHeartbeats 4000000 in
theorem compact_cofactor_limit {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hLow : ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
      ∀ i j : ℕ, 100 * i ≤ 11 * n → 100 * j ≤ 11 * n →
        |moveCofactorCell n h i j| / (qK K : ℝ) ^ n * (n : ℝ) ^ 5 ≤ 1) :
    ∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        |movingGatedBracket n h
          (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
          (movingSmoothCofactor n (s86SmoothDegreeWeight x n)) / s86MovingScale n h| < ε := by
  intro x hx ε hε
  let δ := 1 / x
  have hδ : 0 < δ := one_div_pos.mpr hx
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨η, hη, hAxis⟩ := compact_brun_axis_power K hδ 5
  obtain ⟨b, hb⟩ := exists_nat_gt (36 / (ε / 4))
  obtain ⟨bη, hbη⟩ := exists_nat_gt (1 / η)
  filter_upwards [hAxis, hLow, compact_brun_thin_uniform (K := K) hδ (by positivity : 0 < ε / 36),
    compact_low_width_eventually, compactBrun_clog_budget,
    eventually_ge_atTop 2, eventually_ge_atTop b, eventually_ge_atTop bη]
    with n hA hL hT hlow hlog hn hb' hbη'
  intro h ha
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 36 / (n : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hε4).mp (hb.trans_le (Nat.cast_le.mpr hb'))
  have hz0 : (0 : ℝ) + 1 ≤ η * (n : ℝ) := by
    have h1 : 1 < η * (n : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hη).mp (hbη.trans_le (Nat.cast_le.mpr hbη'))
    linarith only [h1]
  have hu : 1 ≤ Nat.clog 2 n := (by decide : 1 ≤ 22).trans hlog.2.1
  have hu24 : (Nat.clog 2 n) ^ 2 ≤ (Nat.clog 2 n) ^ 4 :=
    Nat.pow_le_pow_right hu (by decide : 2 ≤ 4)
  have hActSub : compactActiveBox δ n ⊆ (range (n + 1)) ×ˢ (range (n + 1)) := filter_subset _ _
  have hR₁ : |compactBoxPiece x n h (compactBoxOne δ n)| < ε / 4 := by
    apply lt_of_le_of_lt (compact_box_piece_power x (by omega) ha
      ((filter_subset _ _).trans hActSub) ?_) hs
    intro p hp'
    obtain ⟨hle1, hle2, hc1, hc2, hgap⟩ := compact_boxOne_mem hp'
    have hsum : p.1 + p.2 ≤ n := by
      have hδ0 : 0 ≤ δ * (n : ℝ) := by positivity
      exact_mod_cast (show (p.1 : ℝ) + (p.2 : ℝ) ≤ (n : ℝ) by linarith only [hc1, hc2, hδ0])
    refine hA h ha.1 ha.2.1 p.1 p.2 0 (by omega) hc1 hz0 _ ?_
    rw [moveCofactorCell_eq_plain ha.2.1 hle1 hle2]
    exact compact_axis_plain_shape ha.2.1 hsum
  have hR₂ : |compactBoxPiece x n h (compactBoxTwo δ n)| < ε / 4 := by
    apply lt_of_le_of_lt (compact_box_piece_power x (by omega) ha
      ((filter_subset _ _).trans (sdiff_subset.trans hActSub)) ?_) hs
    intro p hp'
    obtain ⟨hle1, hle2, hc1, hc2, hgap⟩ := compact_boxTwo_mem hp'
    have hsum : p.2 + p.1 ≤ n := by
      have hδ0 : 0 ≤ δ * (n : ℝ) := by positivity
      exact_mod_cast (show (p.2 : ℝ) + (p.1 : ℝ) ≤ (n : ℝ) by linarith only [hc1, hc2, hδ0])
    rw [moveCofactorCell_comm ha.2.1]
    refine hA h ha.1 ha.2.1 p.2 p.1 0 (by omega) hc2 hz0 _ ?_
    rw [moveCofactorCell_eq_plain ha.2.1 hle2 hle1]
    exact compact_axis_plain_shape ha.2.1 hsum
  have hR₃ : |compactBoxPiece x n h (compactBoxThin δ n)| < ε / 4 := by
    refine (compact_box_piece_le x ha _).trans_lt ?_
    have hThin := hT h ha.1 ha.2.1 (compactBoxThin δ n) inter_subset_right
    linarith only [hThin]
  have hR₄ : |compactBoxPiece x n h (compactBoxLow δ n)| < ε / 4 := by
    have hsub : compactBoxLow δ n ⊆ (range (n + 1)) ×ˢ (range (n + 1)) :=
      sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans hActSub))
    apply lt_of_le_of_lt (compact_box_piece_power x (by omega) ha hsub ?_) hs
    intro p hp'
    obtain ⟨hi, hj⟩ := compact_boxLow_mem hlow hp'
    rw [abs_div, abs_of_pos (pow_pos (qK_cast_pos (K := K)) n)]
    exact hL h ha.1 ha.2.1 p.1 p.2 hi hj
  rw [compact_box_split hx (by omega) ha.2.1]
  have h4sum (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    linarith only [abs_add_le a b, abs_add_le (a + b) c, abs_add_le (a + b + c) d]
  exact (h4sum _ _ _ _).trans_lt (by linarith only [hR₁, hR₂, hR₃, hR₄])

end
end Lx3M2

namespace Lx3M3

open Polynomial Finset Filter
open scoped Classical Topology

noncomputable section

abbrev F := ZMod 2
abbrev P := Polynomial F

def Aset (n : ℕ) : Finset P :=
  (LxMean.mon n).filter fun f => f.eval 0 = 1 ∧ f.eval 1 = 0

def Bset (n : ℕ) : Finset P :=
  (Aset n).filter fun f => ∃ i ∈ Finset.Ico 1 n, Irreducible (f + (X : P) ^ i)

def N (n : ℕ) (f : P) : ℕ :=
  ((Finset.Ico 1 n).filter fun i => Irreducible (f + (X : P) ^ i)).card

lemma qK_F : GoldbachF2tExp2CorrAux.Part27a1.qK F = 2 := by
  unfold GoldbachF2tExp2CorrAux.Part27a1.qK F
  exact ZMod.card 2

lemma mem_mon_iff {n : ℕ} (hn : 0 < n) {f : P} :
    f ∈ LxMean.mon n ↔ f.natDegree = n := by
  simp only [LxMean.mon, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact ofFn_natDegree_lt hn a
  · intro hdeg
    have hf : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg
      omega
    have d : IsMonicOfDegree f n := ⟨hdeg, LxMean.monicF hf⟩
    obtain ⟨g, eq, hg⟩ := d.exists_natDegree_lt hn.ne'
    exact ⟨toFn n g, by rw [ofFn_comp_toFn_eq_id_of_natDegree_lt hg, eq]⟩

lemma S_eq_monicIrredFinsetK {n : ℕ} (hn : 0 < n) :
    LxMean.S n = GoldbachF2tExp2CorrAux.Part27a1.monicIrredFinsetK F n := by
  ext f
  rw [LxMean.memS hn, GoldbachF2tExp2CorrAux.Part27a1.mem_monicIrredFinsetK]
  constructor
  · rintro ⟨hi, hd⟩
    exact ⟨LxMean.monicF hi.ne_zero, hd, hi⟩
  · rintro ⟨_, hd, hi⟩
    exact ⟨hi, hd⟩

/-! ### 1. Cardinality of A -/

private def extendVec (m : ℕ) (b : Fin m → F) : Fin (m + 2) → F :=
  Fin.cons 1 (Fin.cons (∑ k : Fin m, b k) b)

private lemma eval_zero_mon_term {m : ℕ} (a : Fin (m + 2) → F) :
    ((X : P) ^ (m + 2) + ofFn (m + 2) a).eval 0 = a 0 := by
  rw [eval_add, eval_pow, eval_X, zero_pow (by omega), zero_add, ← coeff_zero_eq_eval_zero,
    ofFn_coeff_eq_val_of_lt a (by omega)]
  rfl

private lemma eval_one_mon_term {m : ℕ} (a : Fin (m + 2) → F) :
    ((X : P) ^ (m + 2) + ofFn (m + 2) a).eval 1 = 1 + ∑ i : Fin (m + 2), a i := by
  rw [eval_add, eval_pow, eval_X, one_pow, ofFn_eq_sum_monomial]
  change 1 + evalRingHom (1 : F) (∑ i : Fin (m + 2), monomial (i : ℕ) (a i)) = _
  rw [map_sum]
  simp [coe_evalRingHom, eval_monomial]

theorem card_A {n : ℕ} (hn : 2 ≤ n) : (Aset n).card = 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 2 = m := by omega
  rw [hsub]
  let φ : (Fin m → F) → P := fun b => (X : P) ^ (m + 2) + ofFn (m + 2) (extendVec m b)
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ hEq
    have hof : ofFn (m + 2) (extendVec m b₁) = ofFn (m + 2) (extendVec m b₂) := by
      exact add_left_cancel hEq
    have hvec : extendVec m b₁ = extendVec m b₂ := injective_ofFn (m + 2) hof
    ext k
    have hk := congrFun hvec k.succ.succ
    simpa [extendVec] using hk
  have hA_eq : Aset (m + 2) = (Finset.univ : Finset (Fin m → F)).image φ := by
    ext f
    simp only [Aset, mem_filter, LxMean.mon, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, h0, h1⟩
      refine ⟨fun k => a k.succ.succ, ?_⟩
      dsimp only [φ]
      congr 1
      apply congrArg (ofFn (m + 2))
      ext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · rw [eval_zero_mon_term] at h0
        simpa [extendVec] using h0.symm
      · rw [eval_zero_mon_term] at h0
        rw [eval_one_mon_term, Fin.sum_univ_succ, Fin.sum_univ_succ, h0] at h1
        have h11 : (1 : F) + 1 = 0 := by decide
        have hsum : a (0 : Fin (m + 1)).succ + ∑ k : Fin m, a k.succ.succ = 0 := by
          calc
            a (0 : Fin (m + 1)).succ + ∑ k : Fin m, a k.succ.succ
                = 0 + (a (0 : Fin (m + 1)).succ + ∑ k : Fin m, a k.succ.succ) := by rw [zero_add]
            _ = (1 + 1) + (a (0 : Fin (m + 1)).succ + ∑ k : Fin m, a k.succ.succ) := by rw [h11]
            _ = 1 + (1 + (a (0 : Fin (m + 1)).succ + ∑ k : Fin m, a k.succ.succ)) := by ring
            _ = 0 := h1
        have heq := CharTwo.add_eq_zero.mp hsum
        simpa [extendVec] using heq.symm
      · simp [extendVec]
    · rintro ⟨b, rfl⟩
      refine ⟨⟨extendVec m b, rfl⟩, ?_, ?_⟩
      · rw [eval_zero_mon_term]
        simp [extendVec]
      · rw [eval_one_mon_term, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [extendVec, Fin.cons_zero, Fin.cons_succ]
        rw [CharTwo.add_self_eq_zero, add_zero]
        decide
  rw [hA_eq, card_image_of_injective _ hφ_inj, card_univ, Fintype.card_fun, Fintype.card_fin]
  simp [F]

lemma card_A_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (Aset n).card := by
  rw [card_A hn]
  positivity

lemma card_A_real {n : ℕ} (hn : 2 ≤ n) : ((Aset n).card : ℝ) = (2 : ℝ) ^ n / 4 := by
  rw [card_A hn]
  have h : (2 : ℝ) ^ (n - 2) * 4 = (2 : ℝ) ^ n := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_add, Nat.sub_add_cancel hn]
  push_cast
  linarith

/-! ### 2. Lower bound on irreducible count -/

private lemma sum_two_pow_range (m : ℕ) : (∑ d ∈ range m, 2 ^ d) ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    omega

lemma nat_irred_lower {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n ≤ n * (LxMean.S n).card + 2 ^ (n / 2 + 1) := by
  have hform := LxMean.card_formula (by omega : 0 < n)
  rw [← add_sum_erase _ _ (Nat.mem_divisors_self n (by omega))] at hform
  have hsub : n.divisors.erase n ⊆ range (n / 2 + 1) := by
    intro d hd
    obtain ⟨hne, hmem⟩ := mem_erase.mp hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hmem
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp at hk; omega
      · simp at hk; exact absurd hk.symm hne
      · omega
    have h2d : 2 * d ≤ n := by
      calc
        2 * d = d * 2 := Nat.mul_comm 2 d
        _ ≤ d * k := Nat.mul_le_mul_left d hk2
        _ = n := hk.symm
    exact mem_range.mpr (by omega)
  have htail : ∑ d ∈ n.divisors.erase n, d * (LxMean.S d).card ≤ 2 ^ (n / 2 + 1) := by
    calc
      ∑ d ∈ n.divisors.erase n, d * (LxMean.S d).card
          ≤ ∑ d ∈ n.divisors.erase n, 2 ^ d := by
            apply sum_le_sum
            intro d hd
            exact LxMean.card_upper (Nat.pos_of_mem_divisors (mem_of_mem_erase hd))
      _ ≤ ∑ d ∈ range (n / 2 + 1), 2 ^ d :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 ^ (n / 2 + 1) := sum_two_pow_range (n / 2 + 1)
  omega

theorem irred_lower_bound {n : ℕ} (hn : 16 ≤ n) :
    (99 / 100 : ℝ) * (2 : ℝ) ^ n ≤ (n : ℝ) * ((LxMean.S n).card : ℝ) := by
  have hbase := nat_irred_lower (by omega : 1 ≤ n)
  have hpow : 100 * 2 ^ (n / 2 + 1) ≤ 2 ^ n := by
    calc
      100 * 2 ^ (n / 2 + 1) ≤ 2 ^ 7 * 2 ^ (n / 2 + 1) :=
        Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (7 + (n / 2 + 1)) := (pow_add 2 7 _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hnat : 99 * 2 ^ n ≤ 100 * (n * (LxMean.S n).card) := by omega
  have hreal : (99 : ℝ) * (2 : ℝ) ^ n ≤ 100 * ((n : ℝ) * ((LxMean.S n).card : ℝ)) := by
    exact_mod_cast hnat
  linarith

lemma first_moment_lower_bound {n : ℕ} (hn : 200 ≤ n) :
    (99 / 100 : ℝ) * (2 : ℝ) ^ n ≤ ((n - 1 : ℕ) : ℝ) * ((LxMean.S n).card : ℝ) := by
  have hbase := nat_irred_lower (by omega : 1 ≤ n)
  have hup := LxMean.card_upper (by omega : 0 < n)
  have hS : 200 * (LxMean.S n).card ≤ 2 ^ n :=
    (Nat.mul_le_mul_right _ hn).trans hup
  have hpow : 200 * 2 ^ (n / 2 + 1) ≤ 2 ^ n := by
    calc
      200 * 2 ^ (n / 2 + 1) ≤ 2 ^ 8 * 2 ^ (n / 2 + 1) :=
        Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (8 + (n / 2 + 1)) := (pow_add 2 8 _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hsplit : n * (LxMean.S n).card = (n - 1) * (LxMean.S n).card + (LxMean.S n).card := by
    calc
      n * (LxMean.S n).card = ((n - 1) + 1) * (LxMean.S n).card := by
        rw [Nat.sub_add_cancel (by omega)]
      _ = (n - 1) * (LxMean.S n).card + (LxMean.S n).card := by ring
  have hnat : 198 * 2 ^ n ≤ 200 * ((n - 1) * (LxMean.S n).card) := by omega
  have hreal : (198 : ℝ) * (2 : ℝ) ^ n ≤ 200 * (((n - 1 : ℕ) : ℝ) * ((LxMean.S n).card : ℝ)) := by
    exact_mod_cast hnat
  linarith

/-! ### 3. First and second moments -/

lemma irred_eval_ne_zero {p : P} (hp : Irreducible p) (hdeg : 2 ≤ p.natDegree) (c : F) :
    p.eval c ≠ 0 := by
  intro hroot
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hp.isUnit_or_isUnit hq with hu | hu
  · have h0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at h0
    omega
  · have hq0 : q ≠ 0 := hu.ne_zero
    have hxc : (X - C c : P) ≠ 0 := X_sub_C_ne_zero c
    have hd : p.natDegree = (X - C c : P).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hxc hq0]
    rw [natDegree_X_sub_C, natDegree_eq_zero_of_isUnit hu] at hd
    omega

lemma irred_eval_zero_one {p : P} (hp : Irreducible p) (hdeg : 2 ≤ p.natDegree) :
    p.eval 0 = 1 ∧ p.eval 1 = 1 := by
  have hF : ∀ x : F, x ≠ 0 → x = 1 := by decide
  exact ⟨hF _ (irred_eval_ne_zero hp hdeg 0), hF _ (irred_eval_ne_zero hp hdeg 1)⟩

lemma shift_mem_Aset {n i : ℕ} (hn : 2 ≤ n) (hi : i ∈ Finset.Ico 1 n)
    {p : P} (hp : p ∈ LxMean.S n) : p + (X : P) ^ i ∈ Aset n := by
  obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
  obtain ⟨hirr, hdeg⟩ := (LxMean.memS (by omega)).mp hp
  obtain ⟨he0, he1⟩ := irred_eval_zero_one hirr (by omega)
  refine mem_filter.mpr ⟨(mem_mon_iff (by omega)).mpr ?_, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt, hdeg]
    rw [natDegree_X_pow, hdeg]
    exact hin
  · rw [eval_add, eval_pow, eval_X, he0, zero_pow (by omega), add_zero]
  · rw [eval_add, eval_pow, eval_X, he1, one_pow]
    decide

lemma shift_mem_S {n i : ℕ} (hn : 2 ≤ n) (hi : i ∈ Finset.Ico 1 n)
    {f : P} (hf : f ∈ Aset n) (hirr : Irreducible (f + (X : P) ^ i)) :
    f + (X : P) ^ i ∈ LxMean.S n := by
  obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
  have hfmon := (mem_filter.mp hf).1
  have hdeg : f.natDegree = n := (mem_mon_iff (by omega)).mp hfmon
  refine (LxMean.memS (by omega)).mpr ⟨hirr, ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt, hdeg]
  rw [natDegree_X_pow, hdeg]
  exact hin

lemma add_X_pow_cancel (f : P) (i : ℕ) : f + (X : P) ^ i + (X : P) ^ i = f := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma card_filter_Aset_irred {n i : ℕ} (hn : 2 ≤ n) (hi : i ∈ Finset.Ico 1 n) :
    ((Aset n).filter fun f => Irreducible (f + (X : P) ^ i)).card = (LxMean.S n).card := by
  refine Finset.card_nbij' (fun f => f + (X : P) ^ i) (fun p => p + (X : P) ^ i) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfA, hirr⟩ := mem_filter.mp hf
    exact shift_mem_S hn hi hfA hirr
  · intro p hp
    refine mem_filter.mpr ⟨shift_mem_Aset hn hi hp, ?_⟩
    rw [add_X_pow_cancel]
    exact ((LxMean.memS (by omega)).mp hp).1
  · intro f _
    exact add_X_pow_cancel f i
  · intro p _
    exact add_X_pow_cancel p i

theorem first_moment_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ f ∈ Aset n, N n f = (n - 1) * (LxMean.S n).card := by
  calc
    ∑ f ∈ Aset n, N n f
        = ∑ f ∈ Aset n, ∑ i ∈ Finset.Ico 1 n, if Irreducible (f + (X : P) ^ i) then 1 else 0 := by
          apply sum_congr rfl
          intro f _
          rw [N, card_filter]
    _ = ∑ i ∈ Finset.Ico 1 n, ∑ f ∈ Aset n, if Irreducible (f + (X : P) ^ i) then 1 else 0 :=
          sum_comm
    _ = ∑ i ∈ Finset.Ico 1 n, (LxMean.S n).card := by
          apply sum_congr rfl
          intro i hi
          rw [← card_filter, card_filter_Aset_irred hn hi]
    _ = (n - 1) * (LxMean.S n).card := by
          rw [sum_const, Nat.card_Ico, smul_eq_mul]

lemma sum_Ico_sq_symm (n : ℕ) (g : ℕ → ℕ → ℕ) (hsym : ∀ i j, g i j = g j i) :
    (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 n, g i j) =
      (∑ i ∈ Finset.Ico 1 n, g i i) +
        2 * (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n, g i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h1 : 1 ≤ n
    · have hL :
          (∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico 1 (n + 1), g i j) =
            (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 n, g i j) +
              (∑ i ∈ Finset.Ico 1 n, g i n) +
              (∑ j ∈ Finset.Ico 1 n, g n j) + g n n := by
        rw [sum_Ico_succ_top h1]
        have h1' :
            (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 (n + 1), g i j) =
              (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 n, g i j) +
                ∑ i ∈ Finset.Ico 1 n, g i n := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          exact sum_Ico_succ_top h1 (g i)
        rw [h1', sum_Ico_succ_top h1 (g n)]
        ring
      have hsym' : (∑ j ∈ Finset.Ico 1 n, g n j) = ∑ i ∈ Finset.Ico 1 n, g i n :=
        sum_congr rfl (fun j _ => hsym n j)
      have hD :
          (∑ i ∈ Finset.Ico 1 (n + 1), g i i) =
            (∑ i ∈ Finset.Ico 1 n, g i i) + g n n :=
        sum_Ico_succ_top h1 (fun i => g i i)
      have hO :
          (∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico (i + 1) (n + 1), g i j) =
            (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n, g i j) +
              ∑ i ∈ Finset.Ico 1 n, g i n := by
        rw [sum_Ico_succ_top h1]
        simp only [Ico_self, sum_empty, add_zero]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hin : i + 1 ≤ n := by
          have := (mem_Ico.mp hi).2
          omega
        exact sum_Ico_succ_top hin (g i)
      rw [hL, hsym', hD, hO, ih]
      ring
    · have hn0 : n = 0 := by omega
      subst hn0
      simp

lemma card_filter_Aset_pair {n i j : ℕ} (hn : 2 ≤ n) (hi : i ∈ Finset.Ico 1 n) :
    ((Aset n).filter fun f =>
      Irreducible (f + (X : P) ^ i) ∧ Irreducible (f + (X : P) ^ j)).card =
      (SuperPolyChar2.Part63.MovingPrimePower.twins (K := F) n
        ((X : P) ^ i + (X : P) ^ j)).card := by
  refine Finset.card_nbij' (fun f => f + (X : P) ^ i) (fun p => p + (X : P) ^ i) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfA, hiIrr, hjIrr⟩ := mem_filter.mp hf
    have hpS : f + (X : P) ^ i ∈ LxMean.S n := shift_mem_S hn hi hfA hiIrr
    rw [SuperPolyChar2.Part63.MovingPrimePower.twins, ← S_eq_monicIrredFinsetK (by omega)]
    refine mem_filter.mpr ⟨hpS, ?_⟩
    have hshift : f + (X : P) ^ i + ((X : P) ^ i + (X : P) ^ j) = f + (X : P) ^ j := by
      rw [← add_assoc, add_X_pow_cancel]
    rw [hshift]
    exact hjIrr
  · intro p hp
    rw [SuperPolyChar2.Part63.MovingPrimePower.twins, ← S_eq_monicIrredFinsetK (by omega)] at hp
    obtain ⟨hpS, hph⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨shift_mem_Aset hn hi hpS, ?_, ?_⟩
    · rw [add_X_pow_cancel]
      exact ((LxMean.memS (by omega)).mp hpS).1
    · rw [add_assoc]
      exact hph
  · intro f _
    exact add_X_pow_cancel f i
  · intro p _
    exact add_X_pow_cancel p i

theorem second_moment_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ f ∈ Aset n, (N n f) ^ 2 =
      (∑ f ∈ Aset n, N n f) +
        2 * ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n,
          (SuperPolyChar2.Part63.MovingPrimePower.twins (K := F) n
            ((X : P) ^ i + (X : P) ^ j)).card := by
  let g : ℕ → ℕ → ℕ := fun i j =>
    ((Aset n).filter fun f =>
      Irreducible (f + (X : P) ^ i) ∧ Irreducible (f + (X : P) ^ j)).card
  have hsym : ∀ i j, g i j = g j i := by
    intro i j
    dsimp only [g]
    congr 1
    ext f
    simp [and_comm]
  have hsq :
      (∑ f ∈ Aset n, (N n f) ^ 2) =
        ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 n, g i j := by
    calc
      ∑ f ∈ Aset n, (N n f) ^ 2
          = ∑ f ∈ Aset n, ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 n,
              if Irreducible (f + (X : P) ^ i) ∧ Irreducible (f + (X : P) ^ j) then 1 else 0 := by
            apply sum_congr rfl
            intro f _
            rw [sq, N, card_filter, sum_mul_sum]
            apply sum_congr rfl
            intro i _
            apply sum_congr rfl
            intro j _
            by_cases hi : Irreducible (f + (X : P) ^ i) <;>
              by_cases hj : Irreducible (f + (X : P) ^ j) <;> simp [hi, hj]
      _ = ∑ i ∈ Finset.Ico 1 n, ∑ f ∈ Aset n, ∑ j ∈ Finset.Ico 1 n,
            if Irreducible (f + (X : P) ^ i) ∧ Irreducible (f + (X : P) ^ j) then 1 else 0 :=
            sum_comm
      _ = ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 n, g i j := by
            apply sum_congr rfl
            intro i _
            rw [sum_comm]
            apply sum_congr rfl
            intro j _
            rw [← card_filter]
  have hdiag : (∑ i ∈ Finset.Ico 1 n, g i i) = ∑ f ∈ Aset n, N n f := by
    calc
      ∑ i ∈ Finset.Ico 1 n, g i i
          = ∑ i ∈ Finset.Ico 1 n, ((Aset n).filter fun f => Irreducible (f + (X : P) ^ i)).card := by
            apply sum_congr rfl
            intro i _
            dsimp only [g]
            simp only [and_self]
      _ = ∑ i ∈ Finset.Ico 1 n, (LxMean.S n).card := by
            apply sum_congr rfl
            intro i hi
            exact card_filter_Aset_irred hn hi
      _ = (n - 1) * (LxMean.S n).card := by
            rw [sum_const, Nat.card_Ico, smul_eq_mul]
      _ = ∑ f ∈ Aset n, N n f := (first_moment_eq hn).symm
  have hoff :
      (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n, g i j) =
        ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n,
          (SuperPolyChar2.Part63.MovingPrimePower.twins (K := F) n
            ((X : P) ^ i + (X : P) ^ j)).card := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j _
    exact card_filter_Aset_pair hn hi
  rw [hsq, sum_Ico_sq_symm n g hsym, hdiag, hoff]

/-! ### 4 & 5. Admissibility and singular series bound for X^i + X^j -/

lemma X_pow_add_eq_mul {i j : ℕ} (hij : i < j) :
    (X : P) ^ i + (X : P) ^ j = (X : P) ^ i * ((X : P) ^ (j - i) - 1) := by
  rw [CharTwo.sub_eq_add, mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hij.le, add_comm]

lemma X_mul_X_add_one_dvd_X_pow_add {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (X : P) * (X + 1) ∣ (X : P) ^ i + (X : P) ^ j := by
  rw [X_pow_add_eq_mul hij]
  refine mul_dvd_mul (dvd_pow_self (X : P) (by omega)) ?_
  refine ⟨∑ k ∈ range (j - i), (X : P) ^ k, ?_⟩
  rw [← CharTwo.sub_eq_add, mul_comm, geom_sum_mul]

lemma natDegree_X_pow_add {i j : ℕ} (hij : i < j) :
    ((X : P) ^ i + (X : P) ^ j).natDegree = j := by
  rw [natDegree_add_eq_right_of_natDegree_lt]
  · exact natDegree_X_pow j
  · rw [natDegree_X_pow, natDegree_X_pow]
    exact hij

lemma X_pow_add_ne_zero {i j : ℕ} (hij : i < j) :
    (X : P) ^ i + (X : P) ^ j ≠ 0 := by
  intro h0
  have hd := natDegree_X_pow_add hij
  rw [h0, natDegree_zero] at hd
  omega

theorem admissible_X_pow_add {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j < n) :
    SuperPolyChar2.Part63.MovingPrimePower.Admissible (K := F) n ((X : P) ^ i + (X : P) ^ j) := by
  refine ⟨X_pow_add_ne_zero hij, ?_, fun _ => X_mul_X_add_one_dvd_X_pow_add hi hij⟩
  rw [degree_eq_natDegree (X_pow_add_ne_zero hij), natDegree_X_pow_add hij]
  exact_mod_cast hj

lemma movingPrefixProduct_X_pow_add_eq {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    SuperPolyChar2.Part63.movingPrefixProduct (max 18 n) ((X : P) ^ i + (X : P) ^ j) =
      4 * LxMean.B (max 18 n) (j - i) := by
  let h : P := (X : P) ^ i + (X : P) ^ j
  let d : ℕ := max 18 n
  let D₁ : Finset P := {X, X + 1}
  let D₂ : Finset P := ((Finset.Icc 2 d).biUnion LxMean.mon).filter Irreducible
  have hd18 : 18 ≤ d := le_max_left 18 n
  have hX1_deg : (X + 1 : P).natDegree = 1 := by simp
  have hX1_monic : (X + 1 : P).Monic := by
    simpa [C_1] using (monic_X_add_C (1 : F))
  have hX1_irred : Irreducible (X + 1 : P) := by
    apply irreducible_of_degree_eq_one
    rw [degree_eq_natDegree hX1_monic.ne_zero, hX1_deg]
    rfl
  have hpart : SuperPolyChar2.Part63.movingPrimePrefix F d = D₁ ∪ D₂ := by
    ext p
    rw [SuperPolyChar2.Part63.mem_movingPrimePrefix, mem_union, mem_insert, mem_singleton,
      mem_filter, mem_biUnion]
    constructor
    · rintro ⟨pm, pi, pdeg⟩
      have hpos : 1 ≤ p.natDegree := pi.natDegree_pos
      by_cases h1 : p.natDegree = 1
      · left
        have heq := pm.eq_X_add_C h1
        have hcoeff : p.coeff 0 = 0 ∨ p.coeff 0 = 1 := by
          generalize p.coeff 0 = x
          revert x
          decide
        rcases hcoeff with hc | hc
        · left
          rw [heq, hc, C_0, add_zero]
        · right
          rw [heq, hc, C_1]
      · right
        refine ⟨⟨p.natDegree, mem_Icc.mpr ⟨by omega, pdeg⟩, ?_⟩, pi⟩
        exact (mem_mon_iff (by omega)).mpr rfl
    · rintro ((rfl | rfl) | ⟨⟨e, he, hp⟩, pi⟩)
      · exact ⟨monic_X, irreducible_X, by rw [natDegree_X]; omega⟩
      · exact ⟨hX1_monic, hX1_irred, by rw [hX1_deg]; omega⟩
      · obtain ⟨he2, hed⟩ := mem_Icc.mp he
        have hpdeg : p.natDegree = e := (mem_mon_iff (by omega)).mp hp
        exact ⟨LxMean.monicF pi.ne_zero, pi, by omega⟩
  have hdisj : Disjoint D₁ D₂ := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp1 hp2
    have hpdeg : 2 ≤ p.natDegree := by
      obtain ⟨e', he', hp'⟩ := mem_biUnion.mp (mem_filter.mp hp2).1
      have h2e := (mem_Icc.mp he').1
      have hde := (mem_mon_iff (by omega)).mp hp'
      omega
    rcases mem_insert.mp hp1 with rfl | hp1'
    · rw [natDegree_X] at hpdeg; omega
    · rw [mem_singleton.mp hp1', hX1_deg] at hpdeg; omega
  rw [SuperPolyChar2.Part63.movingPrefixProduct, hpart, Finset.prod_union hdisj]
  have hD1 : (∏ p ∈ D₁, SuperPolyChar2.Part63.EulerRelative.sigma
      (SuperPolyChar2.Part63.EulerRelative.size p) (p ∣ h)) = 4 := by
    have hne : (X : P) ≠ X + 1 := by
      intro heq
      have h0 : (0 : P) = 1 := by
        have := congrArg (fun g : P => g - X) heq
        simp at this
      exact zero_ne_one h0
    have hdvd : (X : P) * (X + 1) ∣ h := X_mul_X_add_one_dvd_X_pow_add hi hij
    have hdX : (X : P) ∣ h := dvd_of_mul_right_dvd hdvd
    have hdX1 : (X + 1 : P) ∣ h := dvd_of_mul_left_dvd hdvd
    have hsX : SuperPolyChar2.Part63.EulerRelative.size (X : P) = 2 := by
      rw [SuperPolyChar2.Part63.EulerRelative.size, qK_F, natDegree_X]
      norm_num
    have hsX1 : SuperPolyChar2.Part63.EulerRelative.size (X + 1 : P) = 2 := by
      rw [SuperPolyChar2.Part63.EulerRelative.size, qK_F, hX1_deg]
      norm_num
    rw [Finset.prod_pair hne, hsX, hsX1]
    simp only [SuperPolyChar2.Part63.EulerRelative.sigma, ite_eq_left hdX, ite_eq_left hdX1]
    norm_num
  have hD2 : (∏ p ∈ D₂, SuperPolyChar2.Part63.EulerRelative.sigma
      (SuperPolyChar2.Part63.EulerRelative.size p) (p ∣ h)) = LxMean.B d (j - i) := by
    rw [← LxMean.full_formula d (j - i)]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hmem, pirr⟩ := mem_filter.mp hp
    obtain ⟨e, he, hpmon⟩ := mem_biUnion.mp hmem
    have he2 : 2 ≤ e := (mem_Icc.mp he).1
    have hpdeg : p.natDegree = e := (mem_mon_iff (by omega)).mp hpmon
    have hsz : SuperPolyChar2.Part63.EulerRelative.size p = (2 : ℝ) ^ p.natDegree := by
      rw [SuperPolyChar2.Part63.EulerRelative.size, qK_F]
      norm_num
    have hq4 : (4 : ℝ) ≤ (2 : ℝ) ^ p.natDegree := LxMean.qbig (by omega)
    have hq1 : (2 : ℝ) ^ p.natDegree - 1 ≠ 0 := by linarith
    have hdvd_iff : p ∣ h ↔ p ∣ (X : P) ^ (j - i) - 1 := by
      dsimp only [h]
      rw [X_pow_add_eq_mul hij]
      constructor
      · intro hmul
        rcases pirr.prime.dvd_mul.mp hmul with hXi | hrem
        · have hX : p ∣ (X : P) := pirr.prime.dvd_of_dvd_pow hXi
          have hle := natDegree_le_of_dvd hX X_ne_zero
          rw [natDegree_X, hpdeg] at hle
          omega
        · exact hrem
      · exact fun hdvd => dvd_mul_of_dvd_right hdvd ((X : P) ^ i)
    rw [hsz, SuperPolyChar2.Part63.EulerRelative.sigma, LxMean.realWeight]
    by_cases hdiv : p ∣ (X : P) ^ (j - i) - 1
    · have hdiv' : p ∣ h := hdvd_iff.mpr hdiv
      simp only [ite_eq_left hdiv', ite_eq_left hdiv]
    · have hdiv' : ¬ p ∣ h := fun h' => hdiv (hdvd_iff.mp h')
      simp only [ite_eq_right hdiv', ite_eq_right hdiv]
      field_simp
      ring
  rw [hD1, hD2]

theorem movingSingular_X_pow_add_le {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j < n) :
    SuperPolyChar2.Part63.movingSingular ((X : P) ^ i + (X : P) ^ j) ≤
      4 * LxMean.B (max 18 n) (j - i) := by
  let h : P := (X : P) ^ i + (X : P) ^ j
  let d : ℕ := max 18 n
  have hadm2 : GoldbachF2tExp2CorrAux.Part27a1.qK F = 2 → (X : P) * (X + 1) ∣ h :=
    fun _ => X_mul_X_add_one_dvd_X_pow_add hi hij
  have hbdd : BddBelow (Set.range fun k : ℕ =>
      SuperPolyChar2.Part63.movingPrefixProduct (h.natDegree + k) h) := by
    refine ⟨(1 : ℝ) / 9, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact SuperPolyChar2.Part63.movingPrefixProduct_ge_ninth (h.natDegree + k) hadm2
  have hdeg : h.natDegree = j := natDegree_X_pow_add hij
  have hd_eq : h.natDegree + (d - j) = d := by
    have : j ≤ d := le_trans hj.le (le_max_right 18 n)
    omega
  calc
    SuperPolyChar2.Part63.movingSingular h
        ≤ SuperPolyChar2.Part63.movingPrefixProduct (h.natDegree + (d - j)) h :=
          ciInf_le hbdd (d - j)
    _ = SuperPolyChar2.Part63.movingPrefixProduct d h := by rw [hd_eq]
    _ = 4 * LxMean.B d (j - i) := movingPrefixProduct_X_pow_add_eq hi hij

/-! ### 6. Weighted singular series mean bound -/

lemma B_le_B6_add_sum {d : ℕ} (hd : 6 ≤ d) (h : ℕ) :
    LxMean.B d h ≤ LxMean.B 6 h +
      ∑ j ∈ Finset.Icc 7 d, LxMean.G j ((LxMean.r j).gcd h) / (2 * (2 : ℝ) ^ j) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have hstep := LxMean.increment (j := d + 1) (h := h) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    rw [sum_Icc_succ_top (by omega)]
    linarith

lemma low_nonneg (m : ℕ) : 0 ≤ LxMean.low m := by
  unfold LxMean.low
  exact prod_nonneg fun j hj => LxMean.val_nonneg (mem_Icc.mp hj).1 _ _

lemma sum_Ico_B6_le (m : ℕ) :
    ∑ h ∈ Finset.Ico 1 m, LxMean.B 6 h ≤ ((m : ℝ) + 9765) * (1071 / 1000) := by
  let L : ℕ := 9765 * (m / 9765 + 1)
  have hdiv : 9765 ∣ L := dvd_mul_right 9765 _
  have hmL : m ≤ L := by omega
  have hLm : L ≤ m + 9765 := by omega
  have hsub : Finset.Ico 1 m ⊆ range L := by
    intro h hh
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hh).2 hmL)
  calc
    ∑ h ∈ Finset.Ico 1 m, LxMean.B 6 h
        ≤ ∑ h ∈ Finset.Ico 1 m, LxMean.low ((9765 : ℕ).gcd h) :=
          sum_le_sum fun h _ => LxMean.low_bound h
    _ ≤ ∑ h ∈ range L, LxMean.low ((9765 : ℕ).gcd h) :=
          sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => low_nonneg _
    _ ≤ (L : ℝ) * (1071 / 1000) :=
          LxMean.period_upper (by decide) hdiv LxMean.low _ LxMean.low_total
    _ ≤ ((m : ℝ) + 9765) * (1071 / 1000) := by
          have hcast : (L : ℝ) ≤ (m : ℝ) + 9765 := by exact_mod_cast hLm
          linarith

lemma sum_Ico_G_le {j : ℕ} (hj : 7 ≤ j) (m : ℕ) :
    ∑ h ∈ Finset.Ico 1 m, LxMean.G j ((LxMean.r j).gcd h) ≤
      (m : ℝ) * ((LxMean.D j).card : ℝ) := by
  have hrpos : 0 < LxMean.r j :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < 2))
  have hpt : ∀ h ∈ Finset.Ico 1 m,
      LxMean.G j ((LxMean.r j).gcd h) ≤
        ∑ g ∈ LxMean.D j, if g ∣ h then (g : ℝ) else 0 := by
    intro h _
    unfold LxMean.G
    split_ifs with hle
    · let g₀ := (LxMean.r j).gcd h
      have hg0 : g₀ ∈ LxMean.D j := by
        refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hrpos.ne'⟩, hle⟩
      have hdvd : g₀ ∣ h := Nat.gcd_dvd_right _ _
      calc
        (g₀ : ℝ) = if g₀ ∣ h then (g₀ : ℝ) else 0 := (ite_eq_left hdvd).symm
        _ ≤ ∑ g ∈ LxMean.D j, if g ∣ h then (g : ℝ) else 0 :=
            single_le_sum (f := fun g => if g ∣ h then (g : ℝ) else 0)
              (fun g _ => by split_ifs <;> positivity) hg0
    · exact sum_nonneg fun g _ => by split_ifs <;> positivity
  calc
    ∑ h ∈ Finset.Ico 1 m, LxMean.G j ((LxMean.r j).gcd h)
        ≤ ∑ h ∈ Finset.Ico 1 m, ∑ g ∈ LxMean.D j, if g ∣ h then (g : ℝ) else 0 :=
          sum_le_sum hpt
    _ = ∑ g ∈ LxMean.D j, ∑ h ∈ Finset.Ico 1 m, if g ∣ h then (g : ℝ) else 0 := sum_comm
    _ ≤ ∑ g ∈ LxMean.D j, (m : ℝ) := by
          apply sum_le_sum
          intro g hg
          have hgj : j ≤ g := (mem_filter.mp hg).2
          have hgpos : 0 < g := by omega
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have hcard : ((Finset.Ico 1 m).filter fun h => g ∣ h).card ≤ m / g := by
            have hle_card :
                ((Finset.Ico 1 m).filter fun h => g ∣ h).card ≤ (Finset.Icc 1 (m / g)).card := by
              refine Finset.card_le_card_of_injOn (fun h => h / g) ?_ ?_
              · intro h hh
                obtain ⟨hhI, hdvd⟩ := mem_filter.mp hh
                obtain ⟨h1, hm⟩ := mem_Ico.mp hhI
                refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hm.le⟩
                exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hgpos
              · intro h₁ hh₁ h₂ hh₂ hEq
                dsimp only at hEq
                have hd₁ := (mem_filter.mp hh₁).2
                have hd₂ := (mem_filter.mp hh₂).2
                calc
                  h₁ = g * (h₁ / g) := (Nat.mul_div_cancel' hd₁).symm
                  _ = g * (h₂ / g) := by rw [hEq]
                  _ = h₂ := Nat.mul_div_cancel' hd₂
            simpa [Nat.card_Icc] using hle_card
          have hmul : (((Finset.Ico 1 m).filter fun h => g ∣ h).card : ℝ) * (g : ℝ) ≤ (m : ℝ) := by
            have hnat : ((Finset.Ico 1 m).filter fun h => g ∣ h).card * g ≤ m :=
              (Nat.mul_le_mul_right g hcard).trans (Nat.div_mul_le_self m g)
            exact_mod_cast hnat
          exact hmul
    _ = (m : ℝ) * ((LxMean.D j).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]

lemma sum_E_le {d : ℕ} (hd : 18 ≤ d) :
    ∑ j ∈ Finset.Icc 7 d, LxMean.E j ≤ 3 / 100 := by
  have he := LxMean.sum_error (d - 18)
  rw [Nat.add_sub_of_le hd] at he
  have hpow : (0 : ℝ) ≤ (71 / 100 : ℝ) ^ (d - 18) := by positivity
  linarith

lemma sum_Ico_B_le {d : ℕ} (hd : 18 ≤ d) (m : ℕ) :
    ∑ h ∈ Finset.Ico 1 m, LxMean.B d h ≤
      (1101 / 1000 : ℝ) * (m : ℝ) + 9765 * (1071 / 1000) := by
  have h1 :
      ∑ h ∈ Finset.Ico 1 m, LxMean.B d h ≤
        (∑ h ∈ Finset.Ico 1 m, LxMean.B 6 h) +
          ∑ h ∈ Finset.Ico 1 m,
            ∑ j ∈ Finset.Icc 7 d, LxMean.G j ((LxMean.r j).gcd h) / (2 * (2 : ℝ) ^ j) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun h _ => B_le_B6_add_sum (by omega) h
  have h2 :
      (∑ h ∈ Finset.Ico 1 m,
          ∑ j ∈ Finset.Icc 7 d, LxMean.G j ((LxMean.r j).gcd h) / (2 * (2 : ℝ) ^ j)) ≤
        (m : ℝ) * (3 / 100) := by
    calc
      (∑ h ∈ Finset.Ico 1 m,
          ∑ j ∈ Finset.Icc 7 d, LxMean.G j ((LxMean.r j).gcd h) / (2 * (2 : ℝ) ^ j))
          = ∑ j ∈ Finset.Icc 7 d,
              (∑ h ∈ Finset.Ico 1 m, LxMean.G j ((LxMean.r j).gcd h)) / (2 * (2 : ℝ) ^ j) := by
            rw [sum_comm]
            apply sum_congr rfl
            intro j _
            rw [sum_div]
      _ ≤ ∑ j ∈ Finset.Icc 7 d, (m : ℝ) * LxMean.E j := by
            apply sum_le_sum
            intro j hj
            rw [LxMean.E, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right (sum_Ico_G_le (mem_Icc.mp hj).1 m) (by positivity)
      _ = (m : ℝ) * ∑ j ∈ Finset.Icc 7 d, LxMean.E j := (mul_sum ..).symm
      _ ≤ (m : ℝ) * (3 / 100) := mul_le_mul_of_nonneg_left (sum_E_le hd) (by positivity)
  have h3 := sum_Ico_B6_le m
  linarith

lemma sum_Ico_sub_mul_two (n : ℕ) :
    (∑ i ∈ Finset.Ico 1 n, (n - i)) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h1 : 1 ≤ n
    · rw [sum_Ico_succ_top h1]
      have hshift :
          ∑ i ∈ Finset.Ico 1 n, (n + 1 - i) =
            (∑ i ∈ Finset.Ico 1 n, (n - i)) + (n - 1) := by
        have hstep : ∑ i ∈ Finset.Ico 1 n, (n + 1 - i) = ∑ i ∈ Finset.Ico 1 n, ((n - i) + 1) := by
          apply sum_congr rfl
          intro i hi
          have := (mem_Ico.mp hi).2
          omega
        rw [hstep, sum_add_distrib, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      rw [hshift]
      have htop : n + 1 - n = 1 := by omega
      rw [htop]
      have hmul :
          ((∑ i ∈ Finset.Ico 1 n, (n - i)) + (n - 1) + 1) * 2 =
            (∑ i ∈ Finset.Ico 1 n, (n - i)) * 2 + 2 * n := by omega
      rw [hmul, ih]
      have hnat : n * (n - 1) + 2 * n = (n + 1) * n := by
        cases n with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel]; ring
      simpa using hnat
    · have hn0 : n = 0 := by omega
      subst hn0
      simp

theorem weighted_singular_sum_le {n : ℕ} (hn : 250000 ≤ n) :
    ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n,
      SuperPolyChar2.Part63.movingSingular ((X : P) ^ i + (X : P) ^ j) ≤
        (24 / 10 : ℝ) * (n : ℝ) ^ 2 := by
  let d : ℕ := max 18 n
  have hd : 18 ≤ d := le_max_left 18 n
  have h1 :
      (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n,
        SuperPolyChar2.Part63.movingSingular ((X : P) ^ i + (X : P) ^ j)) ≤
      ∑ i ∈ Finset.Ico 1 n, 4 * ∑ h ∈ Finset.Ico 1 (n - i), LxMean.B d h := by
    apply sum_le_sum
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    calc
      (∑ j ∈ Finset.Ico (i + 1) n,
          SuperPolyChar2.Part63.movingSingular ((X : P) ^ i + (X : P) ^ j))
          ≤ ∑ j ∈ Finset.Ico (i + 1) n, 4 * LxMean.B d (j - i) := by
            apply sum_le_sum
            intro j hj
            obtain ⟨hij, hjn⟩ := mem_Ico.mp hj
            exact movingSingular_X_pow_add_le hi1 (by omega) hjn
      _ = 4 * ∑ j ∈ Finset.Ico (i + 1) n, LxMean.B d (j - i) := (mul_sum ..).symm
      _ = 4 * ∑ h ∈ Finset.Ico 1 (n - i), LxMean.B d h := by
            apply congrArg (4 * ·)
            refine sum_nbij' (fun j => j - i) (fun h => h + i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
            · intro j hj
              obtain ⟨hij, hjn⟩ := mem_Ico.mp hj
              exact mem_Ico.mpr ⟨by omega, by omega⟩
            · intro h hh
              obtain ⟨h1, hni⟩ := mem_Ico.mp hh
              exact mem_Ico.mpr ⟨by omega, by omega⟩
            · intro j hj
              have := (mem_Ico.mp hj).1
              omega
            · intro h _
              omega
  have h2 :
      (∑ i ∈ Finset.Ico 1 n, 4 * ∑ h ∈ Finset.Ico 1 (n - i), LxMean.B d h) ≤
        ∑ i ∈ Finset.Ico 1 n,
          4 * ((1101 / 1000 : ℝ) * ((n - i : ℕ) : ℝ) + 9765 * (1071 / 1000)) := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (sum_Ico_B_le hd (n - i)) (by norm_num)
  have hsum_sub : (∑ i ∈ Finset.Ico 1 n, ((n - i : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 / 2 := by
    have hnat : (∑ i ∈ Finset.Ico 1 n, (n - i)) * 2 ≤ n * n := by
      rw [sum_Ico_sub_mul_two]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hreal : (∑ i ∈ Finset.Ico 1 n, ((n - i : ℕ) : ℝ)) * 2 ≤ (n : ℝ) * (n : ℝ) := by
      exact_mod_cast hnat
    nlinarith
  have hcard : ((Finset.Ico 1 n).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le n 1
  have h3 :
      (∑ i ∈ Finset.Ico 1 n,
          4 * ((1101 / 1000 : ℝ) * ((n - i : ℕ) : ℝ) + 9765 * (1071 / 1000))) ≤
        (24 / 10 : ℝ) * (n : ℝ) ^ 2 := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hnR : (250000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  exact (h1.trans h2).trans h3

/-! ### 7. Main Cauchy-Schwarz theorem -/

theorem lx3_of_uniform_twins
    (htwins : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ h : Polynomial (ZMod 2), SuperPolyChar2.Part63.MovingPrimePower.Admissible n h →
        dist ((n : ℝ) ^ 2 * (SuperPolyChar2.Part63.MovingPrimePower.twins n h).card /
          ((GoldbachF2tExp2CorrAux.Part27a1.qK (ZMod 2) : ℝ) ^ n *
            SuperPolyChar2.Part63.movingSingular h)) 1 < ε) :
    (open scoped Classical in
    let X := (Polynomial.X : Polynomial (ZMod 2))
    let mon := fun n : ℕ => (Finset.univ : Finset (Fin n → ZMod 2)).image fun a =>
     X^n + Polynomial.ofFn n a
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    let A := (mon n).filter fun f => f.eval 0 = 1 ∧ f.eval 1 = 0
    let B := A.filter fun f => ∃ i ∈ Finset.Ico 1 n, Irreducible (f + X^i)
    0 < A.card ∧ (1/3+c)*(A.card:ℝ) ≤ B.card) := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htwins (1 / 24 : ℝ) (by norm_num))
  refine ⟨1 / 4, by norm_num, max 250000 N₀, by omega, ?_⟩
  intro n hn
  have hn250 : 250000 ≤ n := le_trans (le_max_left 250000 N₀) hn
  have hnN0 : N₀ ≤ n := le_trans (le_max_right 250000 N₀) hn
  change 0 < (Aset n).card ∧ (1 / 3 + 1 / 4 : ℝ) * ((Aset n).card : ℝ) ≤ ((Bset n).card : ℝ)
  refine ⟨card_A_pos (by omega), ?_⟩
  let M₁ : ℝ := ∑ f ∈ Aset n, (N n f : ℝ)
  let M₂ : ℝ := ∑ f ∈ Aset n, (N n f : ℝ) ^ 2
  have hsumB : (∑ f ∈ Bset n, (N n f : ℝ)) = M₁ := by
    apply Finset.sum_subset (filter_subset _ _)
    intro f hfA hfB
    have hnot : ¬ ∃ i ∈ Finset.Ico 1 n, Irreducible (f + (X : P) ^ i) := by
      intro hex
      exact hfB (mem_filter.mpr ⟨hfA, hex⟩)
    have hemp : ((Finset.Ico 1 n).filter fun i => Irreducible (f + (X : P) ^ i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hirr
      exact hnot ⟨i, hi, hirr⟩
    simp [N, hemp]
  have hCS : M₁ ^ 2 ≤ ((Bset n).card : ℝ) * M₂ := by
    calc
      M₁ ^ 2 = (∑ f ∈ Bset n, (N n f : ℝ)) ^ 2 := by rw [hsumB]
      _ ≤ ((Bset n).card : ℝ) * ∑ f ∈ Bset n, (N n f : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ((Bset n).card : ℝ) * M₂ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hM1_eq : M₁ = ((n - 1 : ℕ) : ℝ) * ((LxMean.S n).card : ℝ) := by
    dsimp only [M₁]
    exact_mod_cast first_moment_eq (by omega : 2 ≤ n)
  have hM1_lo : (99 / 100 : ℝ) * (2 : ℝ) ^ n ≤ M₁ := by
    rw [hM1_eq]
    exact first_moment_lower_bound (by omega)
  have hM1_hi : M₁ ≤ (2 : ℝ) ^ n := by
    rw [hM1_eq]
    have hnat : (n - 1) * (LxMean.S n).card ≤ 2 ^ n :=
      (Nat.mul_le_mul_right _ (Nat.sub_le n 1)).trans (LxMean.card_upper (by omega))
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have htwin_pt : ∀ i ∈ Finset.Ico 1 n, ∀ j ∈ Finset.Ico (i + 1) n,
      ((SuperPolyChar2.Part63.MovingPrimePower.twins (K := F) n
          ((X : P) ^ i + (X : P) ^ j)).card : ℝ) ≤
        (25 / 24 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) *
          SuperPolyChar2.Part63.movingSingular ((X : P) ^ i + (X : P) ^ j) := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    obtain ⟨hij, hjn⟩ := mem_Ico.mp hj
    let h : P := (X : P) ^ i + (X : P) ^ j
    have hadm : SuperPolyChar2.Part63.MovingPrimePower.Admissible (K := F) n h :=
      admissible_X_pow_add hi1 (by omega) hjn
    have hdist := hN₀ n hnN0 h hadm
    rw [show GoldbachF2tExp2CorrAux.Part27a1.qK (ZMod 2) = 2 from qK_F] at hdist
    push_cast at hdist
    have hs_pos : (0 : ℝ) < SuperPolyChar2.Part63.movingSingular h :=
      (by norm_num : (0 : ℝ) < 1 / 9).trans_le
        (SuperPolyChar2.Part63.movingSingular_ge_ninth hadm.2.2)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n * SuperPolyChar2.Part63.movingSingular h :=
      mul_pos h2_pos hs_pos
    rw [Real.dist_eq, abs_lt] at hdist
    have hlt :
        (n : ℝ) ^ 2 * ((SuperPolyChar2.Part63.MovingPrimePower.twins (K := F) n h).card : ℝ) /
          ((2 : ℝ) ^ n * SuperPolyChar2.Part63.movingSingular h) < 25 / 24 := by
      linarith [hdist.2]
    have hmul := (div_lt_iff₀ hden_pos).mp hlt
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    rw [show (25 / 24 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) * SuperPolyChar2.Part63.movingSingular h =
        (25 / 24 : ℝ) * ((2 : ℝ) ^ n * SuperPolyChar2.Part63.movingSingular h) / (n : ℝ) ^ 2 by ring]
    exact (le_div_iff₀' hn2_pos).mpr hmul.le
  have hM2_eq : M₂ = M₁ + 2 * ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n,
      ((SuperPolyChar2.Part63.MovingPrimePower.twins (K := F) n
        ((X : P) ^ i + (X : P) ^ j)).card : ℝ) := by
    dsimp only [M₂, M₁]
    exact_mod_cast second_moment_eq (by omega : 2 ≤ n)
  have hM2_hi : M₂ ≤ 6 * (2 : ℝ) ^ n := by
    have hsum_twins :
        (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n,
            ((SuperPolyChar2.Part63.MovingPrimePower.twins (K := F) n
              ((X : P) ^ i + (X : P) ^ j)).card : ℝ)) ≤
          (25 / 24 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) *
            ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n,
              SuperPolyChar2.Part63.movingSingular ((X : P) ^ i + (X : P) ^ j) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      exact htwin_pt i hi j hj
    have hsing := weighted_singular_sum_le hn250
    have hfac_nonneg : (0 : ℝ) ≤ (25 / 24 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by positivity
    have hprod :
        (25 / 24 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) *
          (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (i + 1) n,
            SuperPolyChar2.Part63.movingSingular ((X : P) ^ i + (X : P) ^ j)) ≤
          (25 / 24 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) * ((24 / 10 : ℝ) * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsing hfac_nonneg
    have hsimp :
        (25 / 24 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) * ((24 / 10 : ℝ) * (n : ℝ) ^ 2) =
          (5 / 2 : ℝ) * (2 : ℝ) ^ n := by
      have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'
      field_simp
      ring
    rw [hM2_eq]
    linarith
  have hM1sq : ((99 / 100 : ℝ) * (2 : ℝ) ^ n) ^ 2 ≤ M₁ ^ 2 := by
    nlinarith
  have hB_nonneg : (0 : ℝ) ≤ ((Bset n).card : ℝ) := by positivity
  have hBM2 : ((Bset n).card : ℝ) * M₂ ≤ ((Bset n).card : ℝ) * (6 * (2 : ℝ) ^ n) :=
    mul_le_mul_of_nonneg_left hM2_hi hB_nonneg
  have hstep :
      ((9801 / 10000 : ℝ) * (2 : ℝ) ^ n) * (2 : ℝ) ^ n ≤
        (6 * ((Bset n).card : ℝ)) * (2 : ℝ) ^ n := by
    nlinarith
  have hcancel : (9801 / 10000 : ℝ) * (2 : ℝ) ^ n ≤ 6 * ((Bset n).card : ℝ) :=
    le_of_mul_le_mul_right hstep h2_pos
  rw [card_A_real (by omega)]
  linarith

end
end Lx3M3

namespace Lx3Assembly

open Polynomial Filter

private lemma compact_limit_zmod2 :
    ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ h : Polynomial (ZMod 2), SuperPolyChar2.Part63.MovingPrimePower.Admissible n h →
          dist (SuperPolyChar2.Part63.s86MovingCompact x n h /
            SuperPolyChar2.Part63.s86MovingScale n h) 1 < ε := by
  intro x hx ε hε
  have hx12 : (12 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε6 : (0 : ℝ) < ε / 6 := by linarith
  have hCh2 := SuperPolyChar2.Part63.ch2_actual_singular_relative_uniform
    (K := ZMod 2) hx12 (ε / 6) hε6
  have hCh1 := Lx3M1.ch1_actual_relative_uniform (K := ZMod 2) hx12 (ε / 6) hε6
  have hCh3 := Lx3M1.ch3_collar_divisor_zero (K := ZMod 2) hx (ε / 6) hε6
  have hCof := Lx3M2.compact_cofactor_limit (K := ZMod 2)
    (Lx3M1.compactLow_cell_power (K := ZMod 2) 5) x hx0 (ε / 6) hε6
  filter_upwards [hCh2, hCh1, hCh3, hCof, eventually_ge_atTop (1 : ℕ)] with n h2 h1 h3 hc hn
  intro h hadm
  have hS_ge : (1 : ℝ) / 9 ≤ SuperPolyChar2.Part63.movingSingular h :=
    SuperPolyChar2.Part63.movingSingular_ge_ninth hadm.2.2
  have hS_pos : (0 : ℝ) < SuperPolyChar2.Part63.s86MovingScale n h := by
    unfold SuperPolyChar2.Part63.s86MovingScale
    have hq : (0 : ℝ) < (GoldbachF2tExp2CorrAux.Part27a1.qK (ZMod 2) : ℝ) ^ n :=
      pow_pos (GoldbachF2tExp2CorrAux.Part27a1.qK_cast_pos (K := ZMod 2)) n
    exact mul_pos hq (lt_of_lt_of_le (by norm_num) hS_ge)
  have hch := SuperPolyChar2.Part63.s94_smooth_compact_channels (K := ZMod 2) x hn hadm.2.1
  dsimp only at hch
  have h2' := h2 h hadm
  have h1' := h1 h hadm
  have h3' := h3 h hadm
  have hc' := hc h hadm
  rw [Real.dist_eq] at h2' h1' ⊢
  set S := SuperPolyChar2.Part63.s86MovingScale n h
  set A2 := SuperPolyChar2.Part63.movingGatedBracket n h
    (SuperPolyChar2.Part63.movingSmoothDivisor n
      (SuperPolyChar2.Part63.s86SmoothDegreeWeight x n))
    SuperPolyChar2.Part63.movingLambda
  set A1 := SuperPolyChar2.Part63.movingGatedBracket n h
    (SuperPolyChar2.Part63.movingSmoothDivisor n
      (SuperPolyChar2.Part63.s86SmoothDegreeWeight x n))
    (SuperPolyChar2.Part63.movingSmoothDivisor n
      (SuperPolyChar2.Part63.s86SmoothDegreeWeight x n))
  set A3 := SuperPolyChar2.Part63.movingGatedBracket n h
    (SuperPolyChar2.Part63.movingSmoothDivisor n
      (SuperPolyChar2.Part63.s86SmoothDegreeWeight x n))
    (SuperPolyChar2.Part63.movingSmoothCollar n
      (SuperPolyChar2.Part63.s86SmoothDegreeWeight x n))
  set AC := SuperPolyChar2.Part63.movingGatedBracket n h
    (SuperPolyChar2.Part63.movingSmoothCofactor n
      (SuperPolyChar2.Part63.s86SmoothDegreeWeight x n))
    (SuperPolyChar2.Part63.movingSmoothCofactor n
      (SuperPolyChar2.Part63.s86SmoothDegreeWeight x n))
  have h2s : |A2 / S - 1| < ε / 6 := h2'
  have h1s : |A1 / S - 1| < ε / 6 := h1'
  have h3s : |A3 / S| < ε / 6 := by
    rw [abs_div, abs_of_pos hS_pos]
    exact h3'
  have hcs : |AC / S| < ε / 6 := hc'
  have hsplit : SuperPolyChar2.Part63.s86MovingCompact x n h / S - 1 =
      2 * (A2 / S - 1) - (A1 / S - 1) - 2 * (A3 / S) + AC / S := by
    rw [hch]
    field_simp [hS_pos.ne']
    ring
  rw [hsplit]
  have t1 := abs_add_le (2 * (A2 / S - 1) - (A1 / S - 1) - 2 * (A3 / S)) (AC / S)
  have t2 := abs_sub (2 * (A2 / S - 1) - (A1 / S - 1)) (2 * (A3 / S))
  have t3 := abs_sub (2 * (A2 / S - 1)) (A1 / S - 1)
  have hm2 : |2 * (A2 / S - 1)| = 2 * |A2 / S - 1| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm3 : |2 * (A3 / S)| = 2 * |A3 / S| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem s86_moving_estimates_zmod2 :
    SuperPolyChar2.Part63.S86MovingEstimates (ZMod 2) :=
  SuperPolyChar2.Part63.S94Splice.moving_estimates_of_splice
    compact_limit_zmod2
    (SuperPolyChar2.Part63.S94Splice.caseOne_of_tupleFamily
      (SuperPolyChar2.Part63.S86.CaseOne.s86_caseOne_uniform (K := ZMod 2)))
    Lx3M1.divisor_shell_estimate

end Lx3Assembly

theorem Conjectures.TriangleLogSaving.Lx3 : (open scoped Classical in
let X := (Polynomial.X : Polynomial (ZMod 2))
let mon := fun n : ℕ => (Finset.univ : Finset (Fin n → ZMod 2)).image fun a =>
 X^n + Polynomial.ofFn n a
∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
let A := (mon n).filter fun f => f.eval 0 = 1 ∧ f.eval 1 = 0
let B := A.filter fun f => ∃ i ∈ Finset.Ico 1 n, Irreducible (f + X^i)
0 < A.card ∧ (1/3+c)*(A.card:ℝ) ≤ B.card) :=
  Lx3M3.lx3_of_uniform_twins
    (SuperPolyChar2.Part63.MovingPrimePower.uniform_twins_of_gated
      (s := fun _ h => SuperPolyChar2.Part63.movingSingular h)
      (c := (1 : ℝ) / 9) (by norm_num)
      (Filter.Eventually.of_forall fun _ _ hh =>
        SuperPolyChar2.Part63.movingSingular_ge_ninth hh.2.2)
      Lx3Assembly.s86_moving_estimates_zmod2.gated_limit)
