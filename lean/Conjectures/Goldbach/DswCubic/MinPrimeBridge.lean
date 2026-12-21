import Conjectures.Goldbach.DswCubic.MinPrimeLandreau
import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure01
import Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure DswCubicOT.Char3UnsignedAndGrid
open DswCubicOT.ExactIdentities
open Conjectures.Goldbach.DswCubic.ModelDecay
open Conjectures.Goldbach.DswCubic.Prop33Bridge
open Conjectures.Goldbach.DswCubic.MinPrimeLandreau
open OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

namespace Conjectures.Goldbach.DswCubic.MinPrimeBridge

noncomputable section

/-! ## Section 1: High-Power Double-Row Bound (`κ^66`, Uniform over Lower Endpoint `u ∈ [0, U]`) -/

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2000 in
/-- Adaptation of `DswLeastPrime.double_row_total_bound` using `flex_duo_uniform A_duo 140 142`
to achieve `O(κ^66)` decay uniformly over ALL lower endpoints `u ∈ [0, U]`. -/
theorem double_row_kappa66 (F : Type) [Field F] [Fintype F] [CharP F 3]
    (d U : ℝ) (hd0 : 0 < d) (hU0 : 0 < U) (hU : U < 1 / 2) (hd2U : d + 2 * U < 1) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    ∃ B_d : ℝ, 0 < B_d ∧ ∃ k_d : ℝ, 0 < k_d ∧
      ∀ κ : ℝ, 0 < κ → κ < k_d →
      ∃ N_d : ℕ, ∀ n : ℕ, N_d ≤ n →
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ (a : F), a ≠ 0 → ∀ h : F[X], h ≠ 0 →
      h - C (1 - a) * X ^ n ∈ OddGoldbach.vectors n →
      ∀ (u : ℝ), 0 ≤ u → u ≤ U →
      ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
      |∑ v ∈ DswLeastPrime.primeDegRange d y n,
        ∑ u' ∈ (DswLeastPrime.degRange u U n).filter (fun u' => v < u'),
          DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        B_d * κ ^ 66 * (Fintype.card F : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  let gap : ℝ := 1 - d - 2 * U
  have hgap : 0 < gap := by unfold gap; linarith
  let A₀ : ℕ := max 1 ⌈2 / gap⌉₊
  have hA₀ : 0 < A₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hA₀_gap : 2 ≤ gap * (A₀ : ℝ) := by
    have h1 : 2 / gap ≤ (A₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rwa [div_le_iff₀ hgap, mul_comm (A₀ : ℝ) gap] at h1
  let pieces : ℕ := 100 * OddCarrier.𝓹 * A₀
  have hpieces : 0 < pieces := by have := OddCarrier.char_pos; unfold pieces; positivity
  let A_duo : ℕ := 400 * OddCarrier.𝓹 * A₀
  have hA_duo : 0 < A_duo := by have := OddCarrier.char_pos; unfold A_duo; positivity
  obtain ⟨k_duo, hk_duo, hduo_main⟩ := DswLeastPrime.flex_duo_uniform A_duo 140 142 hA_duo
  let C_tri : ℝ := 1001 * Real.exp 9 / OddGoldbach.euler 1
  have hC_tri : 0 < C_tri := by have he1 := OddGoldbach.euler_pos 1; unfold C_tri; positivity
  let K_c : ℝ := (2 : ℝ) ^ 140 + 3
  have hKc_pos : 0 < K_c := by positivity
  let B_d : ℝ := 4 * (pieces : ℝ) * Real.sqrt (K_c * C_tri)
  have hBd_pos : 0 < B_d := by unfold B_d; positivity
  let k_d : ℝ := min (min k_duo (gap / (4 * (8 + (OddCarrier.𝓹 : ℝ))))) (min (1 / 4) (1 - d))
  have hp_pos : (0 : ℝ) < (OddCarrier.𝓹 : ℝ) := by exact_mod_cast OddCarrier.char_pos
  have hd1 : 0 < 1 - d := by linarith
  have hk_d : 0 < k_d := by unfold k_d; positivity
  refine ⟨B_d, hBd_pos, k_d, hk_d, fun κ hκ0 hκk => ?_⟩
  have hκ_duo : κ < k_duo := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_gap : κ < gap / (4 * (8 + (OddCarrier.𝓹 : ℝ))) :=
    hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_4 : κ < 1 / 4 := hκk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_d : κ < 1 - d := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_duo, hN_duo⟩ := hduo_main κ hκ0 hκ_duo
  set Q : ℕ := ⌊1 / κ⌋₊
  have hQ_pos : 1 ≤ Q := Nat.le_floor (by
    have h1 : (1 : ℝ) < 1 / κ := by rw [one_lt_div hκ0]; linarith
    linarith)
  let c₀ : ℝ := C_tri * (OddGoldbach.euler 1) ^ 4 / 16
  have hc₀ : 0 < c₀ := by have he1 := OddGoldbach.euler_pos 1; unfold c₀; positivity
  obtain ⟨C_pow5, hC_pow5⟩ := exists_nat_gt (1 / (c₀ * κ ^ 140))
  obtain ⟨C_near, hC_near⟩ := exists_nat_gt (2 * triFactor 0 / κ ^ 140)
  obtain ⟨C_exp_nat, hC_exp_nat⟩ := exists_nat_gt (9 * ((2 : ℝ) ^ Q) ^ 2 / (c₀ * κ ^ 140))
  let M_Q : ℕ := 2 * (Q + 1)
  have hM_Q : 0 < M_Q := by unfold M_Q; positivity
  obtain ⟨Y_exp, hY_exp⟩ := Filter.eventually_atTop.mp (OddGoldbach.exp_uniform M_Q (C_exp_nat + 1) 8)
  let N_exp_y : ℕ := ⌈((Y_exp : ℝ) + 1) / κ⌉₊ + 1
  let N_gap : ℕ := ⌈16 / gap⌉₊ + 1
  let N_y : ℕ := max (⌈2 / κ⌉₊ + 1) (max N_exp_y N_gap)
  let N_all : ℕ := max (max N_duo (max (C_pow5 + 1) (C_near ^ 2 + 1))) (max N_y 100)
  refine ⟨N_all, fun n hn => ?_⟩
  have hn_duo : N_duo ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_pow5 : C_pow5 + 1 ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_near : C_near ^ 2 + 1 ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn100 : 100 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  dsimp only
  intro a ha h hh0 hh_top u hu0 huU f hf
  set y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hh_deg : h.natDegree ≤ n := by
    have hv := OddGoldbach.mem_vectors.mp hh_top
    have h1 : h = (h - C (1 - a) * X ^ n) + C (1 - a) * X ^ n := by ring
    rw [h1]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · by_cases h0 : h - C (1 - a) * X ^ n = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree h0] at hv
        have hlt : (h - C (1 - a) * X ^ n).natDegree < n := by exact_mod_cast hv
        omega
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    apply DswLeastPrime.half_kappa_n_le_y hκ0
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
  have hy1 : 1 ≤ y := by
    have h1 : 2 / κ ≤ (n : ℝ) := by
      have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
      have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
      exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ_div : n / (y + 1) ≤ Q := DswLeastPrime.floor_div_le_Q hκ0 hn1
  have hy_ge_Y : Y_exp ≤ y := by
    have hc : ((Y_exp : ℝ) + 1) / κ ≤ (⌈((Y_exp : ℝ) + 1) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : N_exp_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
    have h1 : ((Y_exp : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_exp : ℝ) + 1) / κ⌉₊ ≤ n by dsimp only [N_exp_y] at hle; omega))
    have h2 : (Y_exp : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith)
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by unfold M_Q; push_cast; nlinarith
    exact_mod_cast h4
  have hav_low : c₀ * κ ^ 140 / (n : ℝ) ^ 7 ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 140 := by
    have hav := DswLeastPrime.avoid_lower_n hy1 hyn h
    have hsq : ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 ≤ (OddGoldbach.avoid y h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hav 2
    have hy3 : (y : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hy_pos.le (by exact_mod_cast hyn) 3
    calc
      c₀ * κ ^ 140 / (n : ℝ) ^ 7
        = C_tri * ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 / (n : ℝ) ^ 3 * κ ^ 140 := by unfold c₀; field_simp; ring
      _ ≤ C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 140 := by
          have h1 : C_tri * ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 / (n : ℝ) ^ 3 ≤
              C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_tri.le) (by positivity)).trans
              (div_le_div_of_nonneg_left (mul_nonneg hC_tri.le (sq_nonneg _)) (by positivity) hy3)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have htau_absorb : 1 / (n : ℝ) ^ 142 ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 140 := by
    refine le_trans ?_ hav_low
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 / (c₀ * κ ^ 140) ≤ (n : ℝ) :=
      hC_pow5.le.trans (by exact_mod_cast (show C_pow5 ≤ n by omega))
    have h2 : (1 : ℝ) ≤ c₀ * κ ^ 140 * (n : ℝ) := by rwa [div_le_iff₀ (by positivity), mul_comm (n : ℝ)] at h1
    have h3 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 141 := pow_le_pow_right₀ (by exact_mod_cast hn1) (by decide)
    have h4 : (n : ℝ) ^ 142 = (n : ℝ) ^ 141 * (n : ℝ) := by ring
    rw [h4]
    nlinarith [pow_nonneg hn_pos.le 7, pow_nonneg hn_pos.le 141]
  have hrej_absorb : (1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 / (OddCarrier.𝓺 : ℝ) ^ y ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 140 := by
    refine le_trans ?_ hav_low
    have hexp_n : ((C_exp_nat + 1 : ℕ) : ℝ) * (n : ℝ) ^ 8 ≤ (OddCarrier.𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_exp y hy_ge_Y n hn_le_MQ
    have h1 : 1 + 8 * (n : ℝ) ≤ 9 * (n : ℝ) := by
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h2 : 9 * ((2 : ℝ) ^ Q) ^ 2 ≤ ((C_exp_nat + 1 : ℕ) : ℝ) * (c₀ * κ ^ 140) := by
      have hc := (div_lt_iff₀ (by positivity : 0 < c₀ * κ ^ 140)).mp hC_exp_nat
      exact hc.le.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 * (n : ℝ) ^ 7
        ≤ (9 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 * (n : ℝ) ^ 7 := by gcongr
      _ = (9 * ((2 : ℝ) ^ Q) ^ 2) * (n : ℝ) ^ 8 := by ring
      _ ≤ (((C_exp_nat + 1 : ℕ) : ℝ) * (c₀ * κ ^ 140)) * (n : ℝ) ^ 8 := by gcongr
      _ = c₀ * κ ^ 140 * (((C_exp_nat + 1 : ℕ) : ℝ) * (n : ℝ) ^ 8) := by ring
      _ ≤ c₀ * κ ^ 140 * (OddCarrier.𝓺 : ℝ) ^ y := by gcongr
  have hnear_absorb : 2 * (Nat.sqrt n : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ 140 := by
    have h1 : 2 * triFactor 0 / κ ^ 140 ≤ (Nat.sqrt n : ℝ) :=
      hC_near.le.trans (by exact_mod_cast Nat.le_sqrt'.mpr (by omega : C_near ^ 2 ≤ n))
    have h2 : 2 * triFactor 0 ≤ (Nat.sqrt n : ℝ) * κ ^ 140 := by rwa [div_le_iff₀ (by positivity)] at h1
    have h3 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n), pow_nonneg hκ0.le 140]
  let part_A (u' : ℕ) : ℕ := u' / (n / pieces + 1)
  have hpart_range : ∀ u' ≤ n, part_A u' ∈ Finset.range pieces := fun u' hu' =>
    Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hu'.trans_lt (Nat.lt_mul_div_succ _ hpieces)))
  have hpart_diam : ∀ u' w', part_A u' = part_A w' → w' ≤ u' + n / pieces := by
    intro u' w' hp
    let k_step := n / pieces + 1
    have h₀ := Nat.mod_add_div u' k_step
    have h₁ := Nat.mod_add_div w' k_step
    have h₂ : w' % k_step < n / pieces + 1 := Nat.mod_lt w' (Nat.succ_pos (n / pieces))
    have heq : u' / k_step = w' / k_step := hp
    rw [heq] at h₀; omega
  have hband_bound : ∀ v ∈ DswLeastPrime.primeDegRange d y n, ∀ i ∈ Finset.range pieces,
      let U_band := ((DswLeastPrime.degRange u U n).filter fun u' => v < u').filter fun u' => part_A u' = i
      |∑ u' ∈ U_band, DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        Real.sqrt (K_c * C_tri) * κ ^ 70 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by
    intro v hv i _
    set U_band := ((DswLeastPrime.degRange u U n).filter fun u' => v < u').filter fun u' => part_A u' = i
    have hvy : y < v := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (Finset.mem_filter.mp hv).2
    have hvn : v < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2
    have hy_le_nv : y ≤ n - v := by
      have h1 : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
      have h3 : y + v ≤ n := by exact_mod_cast (show (y : ℝ) + (v : ℝ) ≤ (n : ℝ) by nlinarith)
      omega
    have hU_card : (U_band.card : ℝ) ≤ (n : ℝ) := by
      have hsub : U_band ⊆ Finset.Icc 1 n := by
        intro u' hu'
        have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hu').1
        have hu'lt : u' < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
        exact Finset.mem_Icc.mpr ⟨by have := h1.2; omega, by omega⟩
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
    have hpair_ordered : ∀ w' ∈ U_band, ∀ u' ∈ U_band, u' ≤ w' →
        |DswLeastPrime.pairA a y v w' u' (n - v) n h| ≤
          (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (((2 : ℝ) ^ 140 + 2) * κ ^ 140 + if w' < u' + Nat.sqrt n then triFactor 0 else 0) := by
      intro w' hw' u' hu' huw
      have hw'_info := Finset.mem_filter.mp (Finset.mem_filter.mp hw').1
      have hu'_info := Finset.mem_filter.mp (Finset.mem_filter.mp hu').1
      have hvu' : v < u' := hu'_info.2
      have hvw' : v < w' := hw'_info.2
      have hw'U : (w' : ℝ) ≤ U * (n : ℝ) := (Finset.mem_filter.mp hw'_info.1).2.2
      have hu'U : (u' : ℝ) ≤ U * (n : ℝ) := (Finset.mem_filter.mp hu'_info.1).2.2
      have hdiam : w' ≤ u' + n / pieces :=
        hpart_diam u' w' ((Finset.mem_filter.mp hu').2.trans (Finset.mem_filter.mp hw').2.symm)
      have hsum_lt : v + u' + w' < n := by
        have h1 : (v : ℝ) + (u' : ℝ) + (w' : ℝ) < (n : ℝ) := by
          have : (v : ℝ) + (u' : ℝ) + (w' : ℝ) < (d + 2 * U) * (n : ℝ) := by linarith
          nlinarith
        exact_mod_cast h1
      set m : ℕ := n - v - u' - w'
      have hm_eq : v + u' + w' + m = n := by omega
      have hm_gap_real : gap * (n : ℝ) ≤ (m : ℝ) := by
        have h1 : (v : ℝ) + (u' : ℝ) + (w' : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
        unfold gap; linarith
      have hm_room : n / A₀ ≤ m := by
        have hdiv : (A₀ : ℝ) * ((n / A₀ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n A₀
        have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
        exact_mod_cast (show ((n / A₀ : ℕ) : ℝ) ≤ (m : ℝ) by nlinarith [hA₀_gap, hm_gap_real, hdiv])
      have hm_duo : (OddCarrier.𝓹 - 1) * (w' - u') + 30 * (OddCarrier.𝓹 * (n / A_duo)) ≤ m := by
        have hgen : ∀ c : ℕ, c * (OddCarrier.𝓹 * (n / (c * OddCarrier.𝓹 * A₀))) ≤ n / A₀ := by
          intro c
          rw [← mul_assoc, Nat.mul_comm (c * OddCarrier.𝓹) A₀, ← Nat.div_div_eq_div_mul]
          exact Nat.mul_div_le _ _
        have h1 := hgen 100
        have h2 := hgen 400
        have hdiam' : w' - u' ≤ n / (100 * OddCarrier.𝓹 * A₀) := by dsimp only [pieces] at hdiam; omega
        have h3 : (OddCarrier.𝓹 - 1) * (w' - u') ≤ OddCarrier.𝓹 * (n / (100 * OddCarrier.𝓹 * A₀)) :=
          Nat.mul_le_mul (Nat.sub_le OddCarrier.𝓹 1) hdiam'
        have h4 : 30 * (OddCarrier.𝓹 * (n / A_duo)) = 30 * (OddCarrier.𝓹 * (n / (400 * OddCarrier.𝓹 * A₀))) := rfl
        omega
      have g_size : Slice.Size v w' u' (n - v) (n - w') (n - u') m :=
        ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      have hrej := DswLeastPrime.reject_total_A (h₁ := n - w') (h₂ := n - u') (w' := w') (u' := u')
        ha hh0 hh_deg hvy (by omega : v + (n - v) ≤ n) hy_le_nv hQ_div
      have hrej_norm :
          (1 + 8 * (n : ℝ)) * (OddCarrier.𝓺 : ℝ) ^ (2 * v + (n - v) - y) * ((2 : ℝ) ^ Q) ^ 2 ≤
          (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 140) := by
        have hpow : (OddCarrier.𝓺 : ℝ) ^ (2 * v + (n - v) - y) * (OddCarrier.𝓺 : ℝ) ^ y = (OddCarrier.𝓺 : ℝ) ^ (n + v) := by
          rw [← pow_add, show 2 * v + (n - v) - y + y = n + v by omega]
        have hqpos : (0 : ℝ) < (OddCarrier.𝓺 : ℝ) ^ y := by positivity
        have heq : (1 + 8 * (n : ℝ)) * (OddCarrier.𝓺 : ℝ) ^ (2 * v + (n - v) - y) * ((2 : ℝ) ^ Q) ^ 2 =
            (OddCarrier.𝓺 : ℝ) ^ (n + v) * ((1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 / (OddCarrier.𝓺 : ℝ) ^ y) := by
          rw [← hpow]; field_simp
        rw [heq]; exact mul_le_mul_of_nonneg_left hrej_absorb (by positivity)
      have hbase_le : |DswLeastPrime.pairA a y v w' u' (n - v) n h| ≤
          (∑ q ∈ (Slice.rows y v w' u' h).filter (DswLeastPrime.usableA a y v w' u' (n - v) (n - w') (n - u') h),
            DswLeastPrime.lineA a y (n - w') (n - u') (n - v) h q) +
          (∑ q ∈ (Slice.rows y v w' u' h).filter (fun q => ¬ DswLeastPrime.usableA a y v w' u' (n - v) (n - w') (n - u') h q),
            DswLeastPrime.lineA a y (n - w') (n - u') (n - v) h q) := by
        refine (DswLeastPrime.pairA_bound a y v w' u' (n - v) n h).trans ?_
        rw [← Finset.sum_filter_add_sum_filter_not (Slice.rows y v w' u' h)
          (DswLeastPrime.usableA a y v w' u' (n - v) (n - w') (n - u') h)]
      have hm_pow : m + 2 * v + u' + w' = n + v := by omega
      by_cases hfar : u' + Nat.sqrt n ≤ w'
      · have hnotnear : ¬ w' < u' + Nat.sqrt n := by omega
        rw [ite_eq_right hnotnear, add_zero]
        have hest : DuoEstimate v u' w' m (n - w') (n - u') y y ((2 : ℝ) ^ 140 * κ ^ 140) (1 / (n : ℝ) ^ 142) :=
          hN_duo n hn_duo v u' w' m (n - w') (n - u')
            (by omega) hfar hm_eq hm_duo (by omega) (by omega) (by omega) (by omega)
        have hret := DswLeastPrime.retained_total_A (h := h) ha g_size hy1 hvy (by omega) (by omega) hest (by positivity)
        rw [hm_pow] at hret
        have htot :
            |DswLeastPrime.pairA a y v w' u' (n - v) n h| ≤
            (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * ((2 : ℝ) ^ 140 * κ ^ 140) +
              1 / (n : ℝ) ^ 142) +
            (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 140) := by
          linarith [hbase_le, hret, hrej, hrej_norm]
        refine htot.trans ?_
        have hqnn : (0 : ℝ) ≤ (OddCarrier.𝓺 : ℝ) ^ (n + v) := by positivity
        nlinarith [htau_absorb]
      · have hnear : w' < u' + Nat.sqrt n := by omega
        rw [ite_eq_left hnear]
        have hm_near : 3 + 8 * y + OddCarrier.𝓹 * y ≤ m := by
          have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
          have h1 : (16 : ℝ) / gap ≤ (n : ℝ) := by
            have hc : 16 / gap ≤ (⌈16 / gap⌉₊ : ℝ) := Nat.le_ceil _
            have hle : N_gap ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_y
            exact hc.trans (by exact_mod_cast (show ⌈16 / gap⌉₊ ≤ n by dsimp only [N_gap] at hle; omega))
          have h3 : (3 : ℝ) ≤ (gap / 4) * (n : ℝ) := by
            have h1' : (16 : ℝ) ≤ gap * (n : ℝ) := by rwa [div_le_iff₀ hgap, mul_comm] at h1
            linarith
          have h4 : (8 + (OddCarrier.𝓹 : ℝ)) * (y : ℝ) ≤ (gap / 4) * (n : ℝ) := by
            have hk' : (8 + (OddCarrier.𝓹 : ℝ)) * κ ≤ gap / 4 := by
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (8 + (OddCarrier.𝓹 : ℝ)))).mp hκ_gap
              linarith
            nlinarith
          exact_mod_cast (show (3 : ℝ) + 8 * (y : ℝ) + (OddCarrier.𝓹 : ℝ) * (y : ℝ) ≤ (m : ℝ) by nlinarith [hm_gap_real])
        have hest : DuoEstimate v u' w' m (n - w') (n - u') y y (triFactor 0) 0 :=
          Slice.near_estimate (v := v) (u := u') (w := w') (h₁ := n - w') (h₂ := n - u') hy1 hm_near
        have hret := DswLeastPrime.retained_total_A (h := h) ha g_size hy1 hvy (by omega) (by omega) hest (triFactor_pos 0).le
        rw [hm_pow, add_zero] at hret
        have htot :
            |DswLeastPrime.pairA a y v w' u' (n - v) n h| ≤
            (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * triFactor 0) +
            (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 140) := by
          linarith [hbase_le, hret, hrej, hrej_norm]
        refine htot.trans ?_
        have hnn : (0 : ℝ) ≤ (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) := by positivity
        nlinarith [pow_nonneg hκ0.le 140]
    have hpair_both : ∀ w' ∈ U_band, ∀ u' ∈ U_band,
        |DswLeastPrime.pairA a y v w' u' (n - v) n h| ≤
          (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (((2 : ℝ) ^ 140 + 2) * κ ^ 140 + if Slice.Near n w' u' then triFactor 0 else 0) := by
      intro w' hw' u' hu'
      rcases le_total u' w' with hle | hle
      · refine (hpair_ordered w' hw' u' hu' hle).trans ?_
        have hiff : w' < u' + Nat.sqrt n ↔ Slice.Near n w' u' := by unfold Slice.Near; omega
        simp only [hiff, le_refl]
      · rw [DswLeastPrime.pairA_swap]
        refine (hpair_ordered u' hu' w' hw' hle).trans ?_
        have hiff : u' < w' + Nat.sqrt n ↔ Slice.Near n w' u' := by unfold Slice.Near; omega
        simp only [hiff, le_refl]
    have hrow_sum : ∀ w' ∈ U_band,
        (∑ u' ∈ U_band, |DswLeastPrime.pairA a y v w' u' (n - v) n h|) ≤
          (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (K_c * (n : ℝ) * κ ^ 140) := by
      intro w' hw'
      refine (Finset.sum_le_sum fun u' hu' => hpair_both w' hw' u' hu').trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hnear_c : ((U_band.filter (Slice.Near n w')).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
        have hsub : U_band.filter (Slice.Near n w') ⊆ Finset.Ico (w' - Nat.sqrt n) (w' + Nat.sqrt n) := by
          intro u' hu'
          have hnr := (Finset.mem_filter.mp hu').2
          unfold Slice.Near at hnr; exact Finset.mem_Ico.mpr (by omega)
        have hle : (U_band.filter (Slice.Near n w')).card ≤ 2 * Nat.sqrt n :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
        exact_mod_cast hle
      have h1 : (U_band.card : ℝ) * (((2 : ℝ) ^ 140 + 2) * κ ^ 140) ≤ (n : ℝ) * (((2 : ℝ) ^ 140 + 2) * κ ^ 140) :=
        mul_le_mul_of_nonneg_right hU_card (by positivity)
      have h2 : ((U_band.filter (Slice.Near n w')).card : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ 140 :=
        (mul_le_mul_of_nonneg_right hnear_c (triFactor_pos 0).le).trans hnear_absorb
      dsimp only [K_c]; linarith
    have hdouble_sum :
        (∑ w' ∈ U_band, ∑ u' ∈ U_band, |DswLeastPrime.pairA a y v w' u' (n - v) n h|) ≤
          (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (K_c * (n : ℝ) ^ 2 * κ ^ 140) := by
      refine (Finset.sum_le_sum hrow_sum).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hnn : 0 ≤ (OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
          (K_c * (n : ℝ) * κ ^ 140) := by positivity
      exact (mul_le_mul_of_nonneg_right hU_card hnn).trans_eq (by ring)
    have hsupp := Slice.support_size (e := n - v) (by omega : 0 < y) (by omega : 0 < n - v)
    have hsq_le :
        |∑ u' ∈ U_band, DswLeastPrime.relaxedCell d y n a h f v u'| ^ 2 ≤
          (Real.sqrt (K_c * C_tri) * κ ^ 70 * ((n : ℝ) / (y : ℝ) ^ 2) *
            (OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) ^ 2 := by
      refine (DswLeastPrime.square_bound_A hvy U_band hf).trans ?_
      have hpow : (OddCarrier.𝓺 : ℝ) ^ (n - v) * (OddCarrier.𝓺 : ℝ) ^ (n + v) = ((OddCarrier.𝓺 : ℝ) ^ n) ^ 2 := by
        rw [← pow_add, sq, ← pow_add, show n - v + (n + v) = n + n by omega]
      refine (mul_le_mul hsupp hdouble_sum
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
      have hsqrt_sq : (Real.sqrt (K_c * C_tri)) ^ 2 = K_c * C_tri := Real.sq_sqrt (by positivity)
      apply le_of_eq
      calc
        (OddCarrier.𝓺 : ℝ) ^ (n - v) / (y : ℝ) *
            ((OddCarrier.𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
              (K_c * (n : ℝ) ^ 2 * κ ^ 140))
          = (K_c * C_tri) * κ ^ 140 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 4) *
              ((OddCarrier.𝓺 : ℝ) ^ (n - v) * (OddCarrier.𝓺 : ℝ) ^ (n + v)) * (OddGoldbach.avoid y h) ^ 2 := by ring
        _ = (Real.sqrt (K_c * C_tri)) ^ 2 * κ ^ 140 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 4) *
              ((OddCarrier.𝓺 : ℝ) ^ n) ^ 2 * (OddGoldbach.avoid y h) ^ 2 := by rw [hsqrt_sq, hpow]
        _ = (Real.sqrt (K_c * C_tri) * κ ^ 70 * ((n : ℝ) / (y : ℝ) ^ 2) *
              (OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (by positivity)) (by positivity)) (by positivity)) (OddGoldbach.avoid_positive y h).le)
  have hV_sum : ∀ v ∈ DswLeastPrime.primeDegRange d y n,
      |∑ u' ∈ (DswLeastPrime.degRange u U n).filter (fun u' => v < u'), DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        (pieces : ℝ) * (Real.sqrt (K_c * C_tri) * κ ^ 70 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
    intro v hv
    have hmaps : ∀ u' ∈ (DswLeastPrime.degRange u U n).filter (fun u' => v < u'), part_A u' ∈ Finset.range pieces :=
      fun u' hu' => hpart_range u' (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu').1).1))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi => hband_bound v hv i hi).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hV_card : ((DswLeastPrime.primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : DswLeastPrime.primeDegRange d y n ⊆ Finset.range n := fun v hv =>
      Finset.mem_range.mpr (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range n)
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by rw [div_le_div_iff₀ hy_pos hκ0]; linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    rw [← div_pow]; exact (pow_le_pow_left₀ (by positivity) hny 2).trans_eq (by ring)
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ hκ0.le (DswLeastPrime.kappa_le_y_succ_div hκ0 hn1) 2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hV_sum).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (pieces : ℝ) * (Real.sqrt (K_c * C_tri) * κ ^ 70 * ((n : ℝ) / (y : ℝ) ^ 2) *
      (OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (by positivity)) (by positivity)) (by positivity)) (OddGoldbach.avoid_positive y h).le)
  calc
    ((DswLeastPrime.primeDegRange d y n).card : ℝ) *
        ((pieces : ℝ) * (Real.sqrt (K_c * C_tri) * κ ^ 70 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h))
      ≤ (n : ℝ) * ((pieces : ℝ) * (Real.sqrt (K_c * C_tri) * κ ^ 70 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h)) := mul_le_mul_of_nonneg_right hV_card hnn
    _ = ((pieces : ℝ) * Real.sqrt (K_c * C_tri) * κ ^ 70 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) *
          ((OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
    _ ≤ ((pieces : ℝ) * Real.sqrt (K_c * C_tri) * κ ^ 70 * (4 / κ ^ 2)) *
          ((OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
          have ha0 := (OddGoldbach.avoid_positive y h).le; gcongr
    _ = B_d * κ ^ 66 * κ ^ 2 * ((OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
          dsimp only [B_d]; field_simp [hκ0.ne']
    _ ≤ B_d * κ ^ 66 * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * ((OddCarrier.𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
          have ha0 := (OddGoldbach.avoid_positive y h).le; gcongr
    _ = B_d * κ ^ 66 * (Fintype.card F : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
          have hq : (OddCarrier.𝓺 : ℝ) = (Fintype.card F : ℝ) := rfl
          rw [hq]; ring

/-! ## Section 2: Exact Discrete Abel Summation for `ZRawType n (Set.Ioc u U) id` -/

private theorem abel_weighted_ZRaw_eq (F : Type) [Field F] [Fintype F] [CharP F 3]
    {n : ℕ} (hn : 0 < n) {u U : ℝ} (hu0 : 0 ≤ u) (hU : U < 1 / 2)
    {G : F[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (hGsq : Squarefree G) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    let u_lo : ℕ := ⌊u * (n : ℝ)⌋₊ + 1
    let u_hi : ℕ := ⌊U * (n : ℝ)⌋₊
    ZRawType n (Set.Ioc u U) id (factorDegreeType G) =
      if u_lo ≤ u_hi then
        ((u_lo : ℝ) / (n : ℝ)) * DswLeastPrime.Z_real ((u_lo : ℝ) / (n : ℝ)) U n G +
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (u_lo + 1) u_hi,
          DswLeastPrime.Z_real ((k : ℝ) / (n : ℝ)) U n G
      else 0 := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let u_lo : ℕ := ⌊u * (n : ℝ)⌋₊ + 1
  let u_hi : ℕ := ⌊U * (n : ℝ)⌋₊
  have hIoc_iff : ∀ d : ℕ, ((d : ℝ) / (n : ℝ) ∈ Set.Ioc u U) ↔ (u_lo ≤ d ∧ d ≤ u_hi) := fun d => by
    simp only [Set.mem_Ioc, lt_div_iff₀ hnR, div_le_iff₀ hnR]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr h1),
             Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      have hlo : u * (n : ℝ) < (u_lo : ℝ) := by dsimp only [u_lo]; push_cast; exact Nat.lt_floor_add_one _
      have hUn_nn : 0 ≤ U * (n : ℝ) := by
        by_contra hlt
        push Not at hlt
        have hu0' : u_hi = 0 := Nat.floor_eq_zero.mpr (by linarith)
        dsimp only [u_lo] at h1
        omega
      have hhi : (u_hi : ℝ) ≤ U * (n : ℝ) := Nat.floor_le hUn_nn
      have h1' : (u_lo : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
      have h2' : (d : ℝ) ≤ (u_hi : ℝ) := by exact_mod_cast h2
      exact ⟨lt_of_lt_of_le hlo h1', h2'.trans hhi⟩
  have hZreal_eq : ∀ k : ℕ, u_lo ≤ k → k ≤ u_hi →
      DswLeastPrime.Z_real ((k : ℝ) / (n : ℝ)) U n G =
        ∑ D ∈ (squarefreeMonicDivisors G).filter (fun D => k ≤ D.natDegree ∧ D.natDegree ≤ u_hi),
          (-1 : ℝ) ^ (normalizedFactors (G / D)).card := by
    intro k hkl hkh
    unfold DswLeastPrime.Z_real
    refine Finset.sum_congr ?_ fun D hD => ?_
    · ext D
      simp only [Finset.mem_filter, mem_squarefreeMonicDivisors hGsq, div_mul_cancel₀ _ hnR.ne']
      constructor
      · rintro ⟨hDu, hDG, hkD, hDU⟩
        have hDu' : D.Monic ∧ D.natDegree ≤ n := by
          obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hDu
          have hDj' := mem_dswM_iff_M.mp hDj
          exact ⟨hDj'.1, by rw [hDj'.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
        exact ⟨⟨hDu'.1, hDG⟩, by exact_mod_cast hkD, Nat.le_floor hDU⟩
      · rintro ⟨⟨hDm, hDG⟩, hkD, hDU⟩
        have hDle : D.natDegree ≤ n := (Polynomial.natDegree_le_of_dvd hDG hGm.ne_zero).trans_eq hGd
        have hDu : D ∈ DswCartierPellet.dswUpto n :=
          Finset.mem_biUnion.mpr ⟨D.natDegree, Finset.mem_range.mpr (by omega),
            mem_dswM_iff_M.mpr ⟨hDm, rfl⟩⟩
        have hU0 : 0 ≤ U * (n : ℝ) := by
          by_contra hlt; push Not at hlt
          have h0 : u_hi = 0 := Nat.floor_eq_zero.mpr (by linarith); dsimp only [u_lo] at hkl; omega
        have hDU' : (D.natDegree : ℝ) ≤ U * (n : ℝ) :=
          (by exact_mod_cast hDU : (D.natDegree : ℝ) ≤ (u_hi : ℝ)).trans (Nat.floor_le hU0)
        exact ⟨hDu, hDG, by exact_mod_cast hkD, hDU'⟩
    · have hDU : D.natDegree ≤ u_hi := (Finset.mem_filter.mp hD).2.2
      have hU0 : 0 ≤ U * (n : ℝ) := by
        by_contra hlt; push Not at hlt
        have h0 : u_hi = 0 := Nat.floor_eq_zero.mpr (by linarith); dsimp only [u_lo] at hkl; omega
      have h2ne : 2 * D.natDegree ≠ n := by
        intro h2
        have h1 : (D.natDegree : ℝ) ≤ U * (n : ℝ) :=
          (by exact_mod_cast hDU : (D.natDegree : ℝ) ≤ (u_hi : ℝ)).trans (Nat.floor_le hU0)
        have h2' : 2 * (D.natDegree : ℝ) = (n : ℝ) := by exact_mod_cast h2
        nlinarith
      rw [ite_eq_right h2ne, one_mul]
  rw [ZRawType_factorDegreeType_eq hGm hGsq]
  simp_rw [hIoc_iff, id_eq]
  rw [← Finset.sum_filter]
  by_cases hle : u_lo ≤ u_hi
  · rw [ite_eq_left hle, hZreal_eq u_lo le_rfl hle]
    have hsum_k :
        ∑ k ∈ Finset.Icc (u_lo + 1) u_hi, DswLeastPrime.Z_real ((k : ℝ) / (n : ℝ)) U n G =
        ∑ D ∈ (squarefreeMonicDivisors G).filter (fun D => u_lo ≤ D.natDegree ∧ D.natDegree ≤ u_hi),
          (((D.natDegree - u_lo : ℕ) : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (G / D)).card := by
      have hcongr : ∑ k ∈ Finset.Icc (u_lo + 1) u_hi, DswLeastPrime.Z_real ((k : ℝ) / (n : ℝ)) U n G =
          ∑ k ∈ Finset.Icc (u_lo + 1) u_hi,
            ∑ D ∈ (squarefreeMonicDivisors G).filter (fun D => u_lo ≤ D.natDegree ∧ D.natDegree ≤ u_hi),
              if k ≤ D.natDegree then (-1 : ℝ) ^ (normalizedFactors (G / D)).card else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        rw [hZreal_eq k (by omega) hk2, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext D
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hD, hkD, hDhi⟩; exact ⟨⟨hD, by omega, hDhi⟩, hkD⟩
        · rintro ⟨⟨hD, _, hDhi⟩, hkD⟩; exact ⟨hD, hkD, hDhi⟩
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun D hD => ?_
      obtain ⟨hDlo, hDhi⟩ := (Finset.mem_filter.mp hD).2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc (u_lo + 1) u_hi).filter fun k => k ≤ D.natDegree).card = D.natDegree - u_lo := by
        have heq : (Finset.Icc (u_lo + 1) u_hi).filter (fun k => k ≤ D.natDegree) = Finset.Icc (u_lo + 1) D.natDegree := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      rw [hcard]
    rw [hsum_k, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hDlo : u_lo ≤ D.natDegree := (Finset.mem_filter.mp hD).2.1
    have hsub : ((D.natDegree - u_lo : ℕ) : ℝ) = (D.natDegree : ℝ) - (u_lo : ℝ) := Nat.cast_sub hDlo
    rw [hsub]; ring
  · rw [ite_eq_right hle]
    refine Finset.sum_eq_zero fun D hD => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hD).2
    omega

/-! ## Section 3: Master Minimal-Prime Deletion Vanishing & Field #11 Proof -/

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2000 in
/-- Master vanishing theorem for any minimal-prime residual `t_min` supported on `∃ j ∈ m, j < d * n`
paired against `ZRawType n (Set.Ioc u U) id` in characteristic 3! -/
theorem vanishes_min_deleted_of_params (F : Type) [Field F] [Fintype F] [CharP F 3]
    (t_min : ConcreteChar3MarkTag) (d u U δ : ℝ)
    (ht_supp : ∀ n m, 0 < n → tagWeight n t_min m ≠ 0 → ∃ j ∈ m, (j : ℝ) < d * (n : ℝ))
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2) (hδ : 0 < δ)
    (h5d : 5 * d + δ ≤ 2) (hdU : d + U + δ ≤ 1) (hd2U : d + 2 * U < 1) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (tagWeight n t_min) (ZRawType n (Set.Ioc u U) id)) := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  have hq3_nat : 3 ≤ Fintype.card F := char3_two_lt_card F
  have hq2 : 2 < Fintype.card F := by omega
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq3_nat
  have hqpos : 0 < q := by linarith
  let C_dens : ℝ := 3 * (Real.exp (2 * q)) ^ 2
  have hCdens_pos : 0 < C_dens := by positivity
  -- 1. Model decay (`L = 3`, `ζ = 1/2`): `|modelMeasure (ZRaw)| ≤ C_mod * κ^3`, `|modelMeasure (t_min)| ≤ 20 / κ^2`.
  have hI_top : ∀ t ∈ Set.Ioc u U, t ≤ 1 - (1 / 2 : ℝ) := fun t ht => by linarith [ht.2]
  have hf_id : ∀ t ∈ Set.Ioc u U, |id t| ≤ 1 := fun t ht => by
    rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C_mod, hCmod_pos, κ_mod, hκmod_pos, hmod_bd⟩ :=
    abs_modelMeasure_ZRawType_le (by norm_num : (0 : ℝ) < 1 / 2) (Set.Ioc u U) id hI_top hf_id 3
  -- 2. Single-row (`κ^64`) & Double-row (`κ^66`) high-power engines!
  obtain ⟨B_s, hBs_pos, k_s, hks_pos, hsingle⟩ :=
    cubic_single_row_kappa64 F d U δ hd0 (by linarith) hU hδ h5d hdU
  obtain ⟨B_d, hBd_pos, k_d, hkd_pos, hdouble⟩ :=
    double_row_kappa66 F d U hd0 (by linarith) hU hd2U
  -- 3. Combine constants!
  let C_land : ℝ := 14 * 256 * (1 + rate 2 0) * (2 : ℝ) ^ 46 * C_dens
  have hCland_pos : 0 < C_land := by have := (positive_rate 0).le; positivity
  let C_trunc : ℝ := 28 * C_dens * (B_s + B_d + 1)
  have hCtrunc_pos : 0 < C_trunc := by positivity
  let C_tot : ℝ := 20 * C_mod + C_land + C_trunc + 1
  have hCtot_pos : 0 < C_tot := by positivity
  intro ε hε
  let κ₀ : ℝ := min (min (k_s / 2) (k_d / 2)) (min (min κ_mod (1 / 200)) (ε / C_tot))
  have hκ₀_pos : 0 < κ₀ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min hκmod_pos (by norm_num)) (by positivity))
  refine ⟨κ₀, hκ₀_pos, fun κ hκ0 hκle => ?_⟩
  have hκ_s : κ < k_s := lt_of_le_of_lt (hκle.trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith)
  have hκ_d : κ < k_d := lt_of_le_of_lt (hκle.trans ((min_le_left _ _).trans (min_le_right _ _))) (by linarith)
  have hκ_mod : κ ≤ κ_mod := hκle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hκ_200 : κ ≤ 1 / 200 := hκle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hκ_ε : κ ≤ ε / C_tot := hκle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ_lt1 : κ < 1 := by linarith
  -- Truncation cutoff `K := ⌈80 * log(1 / κ)⌉₊`
  let K : ℕ := ⌈80 * Real.log (1 / κ)⌉₊
  let M_K : ℝ := 12 + 2 * (2 : ℝ) ^ K
  have hMK_pos : 0 < M_K := by positivity
  have hlog_inv_pos : 0 < Real.log (1 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith)
  have h2_negK : ((2 : ℝ) ^ K)⁻¹ ≤ κ ^ 55 := by
    have hK_ge : 80 * Real.log (1 / κ) ≤ (K : ℝ) := Nat.le_ceil _
    have hlog2 : (55 / 80 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h55 : 55 * Real.log (1 / κ) ≤ (K : ℝ) * Real.log 2 := by nlinarith
    have hexp : Real.exp (55 * Real.log (1 / κ)) ≤ Real.exp ((K : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr h55
    have hL : Real.exp (55 * Real.log (1 / κ)) = (κ ^ 55)⁻¹ := by
      rw [show (55 : ℝ) * Real.log (1 / κ) = ((55 : ℕ) : ℝ) * Real.log (1 / κ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow]
    have hR : Real.exp ((K : ℝ) * Real.log 2) = (2 : ℝ) ^ K := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hL, hR] at hexp
    exact (inv_anti₀ (by positivity) hexp).trans_eq (inv_inv _)
  have hMK_le : M_K ≤ 28 / κ ^ 56 := by
    have hK_le : (K : ℝ) ≤ 80 * Real.log (1 / κ) + 1 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 80 * Real.log (1 / κ)); linarith
    have hlog2 : Real.log 2 ≤ 56 / 80 := by linarith [Real.log_two_lt_d9]
    have h2K : (2 : ℝ) ^ K ≤ 2 / κ ^ 56 := by
      have h1 : (K : ℝ) * Real.log 2 ≤ 56 * Real.log (1 / κ) + Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hK_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hexp := Real.exp_le_exp.mpr h1
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_add, Real.exp_log (by norm_num),
        show (56 : ℝ) * Real.log (1 / κ) = ((56 : ℕ) : ℝ) * Real.log (1 / κ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow, ← div_eq_inv_mul] at hexp
      exact hexp
    have h12 : (12 : ℝ) ≤ 12 * (2 : ℝ) ^ K := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      linarith
    calc
      M_K = 12 + 2 * (2 : ℝ) ^ K := rfl
      _ ≤ 14 * (2 : ℝ) ^ K := by linarith
      _ ≤ 14 * (2 / κ ^ 56) := mul_le_mul_of_nonneg_left h2K (by norm_num)
      _ = 28 / κ ^ 56 := by ring
  -- Obtain `N_s, N_d`, plus exponential thresholds for `targetRealSum_sub_relaxed_le` and `roughDensity_le_const_mul_singularSeries`!
  obtain ⟨N_s, hN_s⟩ := hsingle κ hκ0 hκ_s
  obtain ⟨N_d, hN_d⟩ := hdouble κ hκ0 hκ_d
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hQ_pos : 1 ≤ Q := Nat.le_floor (by
    have h1 : (1 : ℝ) < 1 / κ := by rw [one_lt_div hκ0]; linarith
    linarith)
  have hM_Q : 0 < M_Q := by unfold M_Q; positivity
  have hc_err : 0 < κ ^ 66 * ((OddGoldbach.euler 1) ^ 2 / 4) := by have := OddGoldbach.euler_pos 1; positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt ((2 : ℝ) ^ Q * 6 / (κ ^ 66 * ((OddGoldbach.euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (OddGoldbach.exp_uniform M_Q (C_err + 1) 4)
  -- Smallness threshold `(16 + 2 / κ) / q^(y + 1) ≤ 1`
  have hev_sm : ∀ᶠ n : ℕ in atTop, (16 + 2 / κ) / q ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hlim : Filter.Tendsto (fun n : ℕ => (16 + 2 / κ) * q ^ (-(κ * (n : ℝ)))) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ => (16 + 2 / κ) * (1 / (κ * (n : ℝ)))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
        set x : ℝ := κ * (n : ℝ)
        have hxpos : 0 < x := mul_pos hκ0 (by exact_mod_cast (show 0 < n by omega))
        have hq_ge : Real.exp x ≤ q ^ x := by
          rw [show Real.exp x = (Real.exp 1) ^ x by rw [← Real.exp_mul, one_mul]]
          exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 hxpos.le
        have h1 : q ^ (-x) ≤ Real.exp (-x) := by
          rw [Real.rpow_neg hqpos.le, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos x) hq_ge
        have h2 : Real.exp (-x) ≤ 1 / x := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ hxpos (by linarith [Real.add_one_le_exp x])
        exact h1.trans h2
      · have h1 : (fun n : ℕ => (16 + 2 / κ) * (1 / (κ * (n : ℝ)))) = fun n : ℕ => ((16 + 2 / κ) / κ) * (n : ℝ)⁻¹ := by
          ext n; ring
        rw [h1]
        have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((16 + 2 / κ) / κ)
        rw [mul_zero] at h0; exact h0
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hln hn1
    set y := roughCutoff κ n
    have hy_eq : y = ⌊κ * (n : ℝ)⌋₊ := roughCutoff_eq_floor (by linarith) (by omega)
    have hqpow : q ^ (κ * (n : ℝ)) ≤ q ^ (y + 1) := by
      rw [← Real.rpow_natCast q (y + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hy_eq]; push_cast; exact (Nat.lt_floor_add_one _).le)
    calc
      (16 + 2 / κ) / q ^ (y + 1) = (16 + 2 / κ) * (q ^ (y + 1))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (16 + 2 / κ) * q ^ (-(κ * (n : ℝ))) := by
          rw [Real.rpow_neg hqpos.le]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hqpow) (by positivity)
      _ ≤ 1 := hln.le
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 2)
  let N_all : ℕ := max (max N_s N_d) (max N_y 100)
  filter_upwards [hmod_bd κ hκ0 hκ_mod, hev_sm, eventually_ge_atTop N_all] with n hMI hsm hn
  have hn_s : N_s ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_d : N_d ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn100 : 100 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hnpos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  set y : ℕ := roughCutoff κ n
  have hy_eq : y = ⌊κ * (n : ℝ)⌋₊ := roughCutoff_eq_floor (by linarith) hnpos
  have hy1 : 1 ≤ y := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 2 ≤ n := (le_max_right _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    rw [hy_eq]; exact Nat.le_floor (by push_cast; linarith)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    have hlt : κ * (n : ℝ) - 1 < (y : ℝ) := by rw [hy_eq]; exact Nat.sub_one_lt_floor _
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 2 ≤ n := (le_max_right _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    linarith
  have hy_le_κn : (y : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
  have hyn : y ≤ n := by rw [hy_eq]; exact Nat.floor_le_of_le (by nlinarith)
  have hny_le : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by rw [div_le_div_iff₀ hy_pos hκ0]; linarith
  have hny1_le : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    rw [div_le_div_iff₀ (by positivity) hκ0, one_mul, mul_comm]; exact hlt.le
  have hsmall_y : 3 + 8 * y ≤ n / 9 := by
    have hy_le : (y : ℝ) ≤ (n : ℝ) / 200 := hy_le_κn.trans (by nlinarith)
    have h1 : 200 * y ≤ n := by exact_mod_cast (show (200 : ℝ) * (y : ℝ) ≤ (n : ℝ) by linarith)
    omega
  have hy_ge_Y : Y_err ≤ y := by
    have hc : ((Y_err : ℝ) + 1) / κ ≤ (⌈((Y_err : ℝ) + 1) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    have h1 : ((Y_err : ℝ) + 1) / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈((Y_err : ℝ) + 1) / κ⌉₊ ≤ n by omega))
    have h2 : (Y_err : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    rw [hy_eq]; exact Nat.le_floor (by linarith)
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    exact_mod_cast (show (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) by unfold M_Q; push_cast; nlinarith)
  have hQ_div : n / (y + 1) ≤ Q := by rw [hy_eq]; exact DswLeastPrime.floor_div_le_Q hκ0 (by omega)
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow, hy_eq]; exact pow_le_pow_left₀ hκ0.le (DswLeastPrime.kappa_le_y_succ_div hκ0 (by omega)) 2
  intro slope h hh
  have hSh_pos : 0 < singularSeries F h := singularSeries_pos F hq2 hh.1
  have hdens_bd := roughDensity_le_const_mul_singularSeries hq3_nat hκ0 hκ_lt1 hnpos hh hsm
  have havoid_eq : OddGoldbach.avoid y h = roughDensity F y h := by
    unfold OddGoldbach.avoid roughDensity
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext P; simp only [OddGoldbach.mem_primeSet, DswCubicOT.AsymmetricRough.mem_smallPrimes]
  have havoid_pos : 0 < OddGoldbach.avoid y h := OddGoldbach.avoid_positive y h
  -- Model term: `|modelMeasure (t_min) * modelMeasure (ZRaw)| ≤ 20 * C_mod * κ`
  have hmod_prod : |modelMeasure κ n (tagWeight n t_min) * modelMeasure κ n (ZRawType n (Set.Ioc u U) id)| ≤
      20 * C_mod * κ := by
    have ht_le : |modelMeasure κ n (tagWeight n t_min)| ≤ 20 / κ ^ 2 := by
      have h1 : |modelMeasure κ n (tagWeight n t_min)| ≤ modelMeasure κ n (fun m => |tagWeight n t_min m|) := by
        unfold modelMeasure
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [abs_mul, abs_of_nonneg (by unfold lambdaWeight; exact mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts))]
      exact h1.trans (modelMeasure_abs_tagWeight_le hκ0 hκ_lt1 hnpos t_min)
    rw [abs_mul]
    calc
      |modelMeasure κ n (tagWeight n t_min)| * |modelMeasure κ n (ZRawType n (Set.Ioc u U) id)|
        ≤ (20 / κ ^ 2) * (C_mod * κ ^ 3) := mul_le_mul ht_le hMI (abs_nonneg _) (by positivity)
      _ = 20 * C_mod * κ := by field_simp [hκ0.ne']
  -- Split empirical term into `f_hi` (`ω(F) > K`) + `f_lo` (`ω(F) ≤ K`)!
  let fac : ℝ := (n : ℝ) ^ 2 / (q ^ n * singularSeries F h)
  have hfac_nn : 0 ≤ fac := by positivity
  have hfac_dens : fac * (q ^ n * roughDensity F y h) ≤ C_dens / κ ^ 2 := by
    have h1 : fac * (q ^ n * roughDensity F y h) = (n : ℝ) ^ 2 / singularSeries F h * roughDensity F y h := by
      dsimp only [fac]; field_simp [hqpos.ne', hSh_pos.ne']
    rw [h1]
    calc
      (n : ℝ) ^ 2 / singularSeries F h * roughDensity F y h
        ≤ (n : ℝ) ^ 2 / singularSeries F h * (C_dens * singularSeries F h / ((y : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hdens_bd (by positivity)
      _ = C_dens * ((n : ℝ) / ((y : ℝ) + 1)) ^ 2 := by
          have hy1' : (y : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hSh_pos.ne', hy1']
      _ ≤ C_dens * (1 / κ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hny1_le 2) hCdens_pos.le
      _ = C_dens / κ ^ 2 := by rw [div_pow, one_pow]; ring
  have hfac_dens_y : fac * (q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) ≤ C_dens := by
    rw [havoid_eq]
    have h1 : fac * (q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * roughDensity F y h) =
        ((y : ℝ) + 1) ^ 2 / singularSeries F h * roughDensity F y h := by
      dsimp only [fac]; field_simp [hqpos.ne', hSh_pos.ne', hnR_pos.ne']
    rw [h1]
    calc
      ((y : ℝ) + 1) ^ 2 / singularSeries F h * roughDensity F y h
        ≤ ((y : ℝ) + 1) ^ 2 / singularSeries F h * (C_dens * singularSeries F h / ((y : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hdens_bd (by positivity)
      _ = C_dens := by
          have hy1' : (y : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hSh_pos.ne', hy1']
  let f_hi : Multiset ℕ → ℝ := fun m => if K < m.card then tagWeight n t_min m else 0
  let f_tilde : Multiset ℕ → ℝ := fun m =>
    if m.card ≤ K ∧ |tagWeight n t_min m| ≤ M_K then tagWeight n t_min m / M_K else 0
  have hftilde_le : ∀ m, |f_tilde m| ≤ 1 := fun m => by
    dsimp only [f_tilde]
    split_ifs with h
    · rw [abs_div, abs_of_pos hMK_pos]; exact (div_le_one hMK_pos).mpr h.2
    · norm_num
  have hdecomp :
      pairSum n y y slope h (fun X Y => tagWeight n t_min (factorDegreeType X) *
        ZRawType n (Set.Ioc u U) id (factorDegreeType Y)) =
      pairSum n y y slope h (fun X Y => f_hi (factorDegreeType X) *
        ZRawType n (Set.Ioc u U) id (factorDegreeType Y)) +
      M_K * pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
        ZRawType n (Set.Ioc u U) id (factorDegreeType Y)) := by
    unfold pairSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    by_cases hr : A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
        Squarefree (A.1 * DswCubicOT.affine F slope h A.1)
    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
      have hsum_X : (factorDegreeType A.1).sum = n := by
        have hprod := prod_normalizedFactors_eq A.2.1.ne_zero
        have hdeg := congrArg Polynomial.natDegree hprod
        rw [A.2.1.normalize_eq_self] at hdeg
        have hms_monic : ∀ (m : Multiset F[X]), (∀ P ∈ m, P.Monic) → m.prod.Monic := fun m hm => by
          induction m using Multiset.induction_on with
          | empty => exact Polynomial.monic_one
          | cons P s ih =>
            rw [Multiset.prod_cons]
            exact (hm P (Multiset.mem_cons_self _ _)).mul (ih fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))
        have hl : ∀ (m : Multiset F[X]), (∀ P ∈ m, P.Monic) →
            m.prod.natDegree = (m.map Polynomial.natDegree).sum := fun m hm => by
          induction m using Multiset.induction_on with
          | empty => simp
          | cons P s ih =>
            have hPm := hm P (Multiset.mem_cons_self _ _)
            have hsm : s.prod.Monic := hms_monic s (fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))
            rw [Multiset.prod_cons, hPm.natDegree_mul hsm, Multiset.map_cons, Multiset.sum_cons,
              ih (fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))]
        have h1 : (factorDegreeType A.1).sum = (normalizedFactors A.1).prod.natDegree :=
          (hl (normalizedFactors A.1) fun P hP => ((Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp hP).2.1).symm
        exact h1.trans (hdeg.trans A.2.2)
      have hpos_X : ∀ j ∈ factorDegreeType A.1, 0 < j := fun j hj => by
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hj
        exact ((Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp hP).1.natDegree_pos
      have hbd_X := abs_tagWeight_le_two_pow hnpos t_min hsum_X hpos_X
      by_cases hK : K < (factorDegreeType A.1).card
      · have hnot : ¬ (factorDegreeType A.1).card ≤ K := by omega
        dsimp only [f_hi, f_tilde]
        rw [ite_eq_left hK, ite_eq_right (fun h' => hnot h'.1), zero_mul, mul_zero, add_zero]
      · have hleK : (factorDegreeType A.1).card ≤ K := by omega
        have hMK_bd : |tagWeight n t_min (factorDegreeType A.1)| ≤ M_K :=
          hbd_X.trans (by
            dsimp only [M_K]
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hleK; linarith)
        dsimp only [f_hi, f_tilde]
        rw [ite_eq_right hK, zero_mul, zero_add, ite_eq_left ⟨hleK, hMK_bd⟩]
        field_simp [hMK_pos.ne']
    · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr]; ring
  -- Piece 1 (Tail `f_hi`): bound using `landreau_four_pow_bound`!
  have hTail_bd : fac * |pairSum n y y slope h (fun X Y => f_hi (factorDegreeType X) *
      ZRawType n (Set.Ioc u U) id (factorDegreeType Y))| ≤ C_land * κ := by
    have hpt : ∀ A : DswCubicOT.M F n,
        |(if A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
            Squarefree (A.1 * DswCubicOT.affine F slope h A.1) then
          f_hi (factorDegreeType A.1) * ZRawType n (Set.Ioc u U) id (factorDegreeType (DswCubicOT.affine F slope h A.1))
        else 0)| ≤
        (14 * ((2 : ℝ) ^ K)⁻¹) *
          (if A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
              Squarefree (A.1 * DswCubicOT.affine F slope h A.1) then
            (4 : ℝ) ^ (normalizedFactors A.1).card * (4 : ℝ) ^ (normalizedFactors (DswCubicOT.affine F slope h A.1)).card
          else 0) := by
      intro A
      by_cases hr : A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
          Squarefree (A.1 * DswCubicOT.affine F slope h A.1)
      · rw [ite_eq_left hr, ite_eq_left hr, abs_mul]
        have hYsq : Squarefree (DswCubicOT.affine F slope h A.1) := hr.2.2.squarefree_of_dvd (dvd_mul_left _ _)
        have hYm := (DswCubicOT.affine_mem_M_iff F hh).mpr A.2
        have hZ_bd : |ZRawType n (Set.Ioc u U) id (factorDegreeType (DswCubicOT.affine F slope h A.1))| ≤
            (4 : ℝ) ^ (normalizedFactors (DswCubicOT.affine F slope h A.1)).card := by
          rw [ZRawType_factorDegreeType_eq hYm.1 hYsq]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun D _ => show _ ≤ (1 : ℝ) by
            split_ifs with hI
            · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; exact hf_id _ hI
            · norm_num).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (squarefreeMonicDivisors (DswCubicOT.affine F slope h A.1)).card ≤
              2 ^ (normalizedFactors (DswCubicOT.affine F slope h A.1)).card := by
            calc
              (squarefreeMonicDivisors _).card ≤ ((normalizedFactors _).toFinset.powerset).card := Finset.card_image_le
              _ = 2 ^ (normalizedFactors _).toFinset.card := Finset.card_powerset _
              _ ≤ 2 ^ (normalizedFactors _).card := Nat.pow_le_pow_right (by decide) (Multiset.toFinset_card_le _)
          exact (by exact_mod_cast hcard : _ ≤ (2 : ℝ) ^ (normalizedFactors _).card).trans
            (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) _)
        dsimp only [f_hi]
        by_cases hK : K < (factorDegreeType A.1).card
        · rw [ite_eq_left hK]
          have hcard_eq : (factorDegreeType A.1).card = (normalizedFactors A.1).card := Multiset.card_map ..
          have hsum_X : (factorDegreeType A.1).sum = n := by
            have hprod := prod_normalizedFactors_eq A.2.1.ne_zero
            have hdeg := congrArg Polynomial.natDegree hprod
            rw [A.2.1.normalize_eq_self] at hdeg
            have hms_monic : ∀ (m : Multiset F[X]), (∀ P ∈ m, P.Monic) → m.prod.Monic := fun m hm => by
              induction m using Multiset.induction_on with
              | empty => exact Polynomial.monic_one
              | cons P s ih =>
                rw [Multiset.prod_cons]
                exact (hm P (Multiset.mem_cons_self _ _)).mul (ih fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))
            have hl : ∀ (m : Multiset F[X]), (∀ P ∈ m, P.Monic) →
                m.prod.natDegree = (m.map Polynomial.natDegree).sum := fun m hm => by
              induction m using Multiset.induction_on with
              | empty => simp
              | cons P s ih =>
                have hPm := hm P (Multiset.mem_cons_self _ _)
                have hsm : s.prod.Monic := hms_monic s (fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))
                rw [Multiset.prod_cons, hPm.natDegree_mul hsm, Multiset.map_cons, Multiset.sum_cons,
                  ih (fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))]
            have h1 : (factorDegreeType A.1).sum = (normalizedFactors A.1).prod.natDegree :=
              (hl (normalizedFactors A.1) fun P hP => ((Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp hP).2.1).symm
            exact h1.trans (hdeg.trans A.2.2)
          have hpos_X : ∀ j ∈ factorDegreeType A.1, 0 < j := fun j hj => by
            obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hj
            exact ((Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp hP).1.natDegree_pos
          have htw := abs_tagWeight_le_two_pow hnpos t_min hsum_X hpos_X
          rw [hcard_eq] at htw hK
          have h2_ge : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (normalizedFactors A.1).card :=
            pow_le_pow_right₀ (by norm_num) hK.le
          have h14 : |tagWeight n t_min (factorDegreeType A.1)| ≤
              14 * ((2 : ℝ) ^ K)⁻¹ * (4 : ℝ) ^ (normalizedFactors A.1).card := by
            have h12 : (12 : ℝ) ≤ 12 * (2 : ℝ) ^ (normalizedFactors A.1).card := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (normalizedFactors A.1).card := one_le_pow₀ (by norm_num); linarith
            have h14_2 : |tagWeight n t_min (factorDegreeType A.1)| ≤ 14 * (2 : ℝ) ^ (normalizedFactors A.1).card := by linarith
            have hmul : (2 : ℝ) ^ (normalizedFactors A.1).card ≤ ((2 : ℝ) ^ K)⁻¹ * (4 : ℝ) ^ (normalizedFactors A.1).card := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc]
              have hinv : (1 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ (normalizedFactors A.1).card := by
                rw [inv_mul_eq_div, one_le_div (by positivity)]; exact h2_ge
              nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (normalizedFactors A.1).card by positivity]
            nlinarith
          calc
            |tagWeight n t_min (factorDegreeType A.1)| * |ZRawType n (Set.Ioc u U) id _|
              ≤ (14 * ((2 : ℝ) ^ K)⁻¹ * (4 : ℝ) ^ (normalizedFactors A.1).card) *
                  (4 : ℝ) ^ (normalizedFactors (DswCubicOT.affine F slope h A.1)).card :=
                mul_le_mul h14 hZ_bd (abs_nonneg _) (by positivity)
            _ = _ := by ring
        · rw [ite_eq_right hK, abs_zero, zero_mul]; positivity
      · rw [ite_eq_right hr, ite_eq_right hr, abs_zero, mul_zero]
    have hsum_le : |pairSum n y y slope h (fun X Y => f_hi (factorDegreeType X) *
        ZRawType n (Set.Ioc u U) id (factorDegreeType Y))| ≤
        (14 * ((2 : ℝ) ^ K)⁻¹) * (256 * (1 + rate 2 0) * q ^ n * roughDensity F y h * ((n : ℝ) / (y : ℝ)) ^ (46 : ℕ)) := by
      unfold pairSum
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun A _ => hpt A).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (landreau_four_pow_bound F hy1 hyn hsmall_y hh) (by positivity)
    have hny46 : ((n : ℝ) / (y : ℝ)) ^ (46 : ℕ) ≤ (2 : ℝ) ^ 46 / κ ^ 46 := by
      calc ((n : ℝ) / (y : ℝ)) ^ (46 : ℕ) ≤ (2 / κ) ^ (46 : ℕ) := pow_le_pow_left₀ (by positivity) hny_le 46
        _ = (2 : ℝ) ^ 46 / κ ^ 46 := div_pow 2 κ 46
    calc
      fac * |pairSum n y y slope h (fun X Y => f_hi (factorDegreeType X) *
          ZRawType n (Set.Ioc u U) id (factorDegreeType Y))|
        ≤ fac * ((14 * ((2 : ℝ) ^ K)⁻¹) * (256 * (1 + rate 2 0) * q ^ n * roughDensity F y h * ((n : ℝ) / (y : ℝ)) ^ (46 : ℕ))) :=
            mul_le_mul_of_nonneg_left hsum_le hfac_nn
      _ = (14 * 256 * (1 + rate 2 0)) * ((2 : ℝ) ^ K)⁻¹ * ((n : ℝ) / (y : ℝ)) ^ (46 : ℕ) * (fac * (q ^ n * roughDensity F y h)) := by ring
      _ ≤ (14 * 256 * (1 + rate 2 0)) * κ ^ 55 * ((2 : ℝ) ^ 46 / κ ^ 46) * (C_dens / κ ^ 2) := by
            have hr0 := (positive_rate 0).le
            have h1 := mul_le_mul_of_nonneg_left h2_negK (by positivity : 0 ≤ 14 * 256 * (1 + rate 2 0))
            have h2 := mul_le_mul h1 hny46 (by positivity) (by positivity)
            have hdens_nn : 0 ≤ fac * (q ^ n * roughDensity F y h) :=
              mul_nonneg hfac_nn (mul_nonneg (by positivity) (havoid_eq ▸ havoid_pos.le))
            exact mul_le_mul h2 hfac_dens hdens_nn (by positivity)
      _ = C_land * κ ^ 7 := by dsimp only [C_land]; field_simp [hκ0.ne']
      _ ≤ C_land * κ := by
            have hκ7 : κ ^ 7 ≤ κ := by
              calc κ ^ 7 = κ * κ ^ 6 := by ring
                _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hκ0.le hκ_lt1.le) hκ0.le
                _ = κ := mul_one κ
            exact mul_le_mul_of_nonneg_left hκ7 hCland_pos.le
  -- Piece 2 (Truncated `M_K * f_tilde`): Abel summation + `targetRealSum_sub_relaxed_le` + `hN_s` + `hN_d`!
  have hTrunc_bd : fac * |M_K * pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
      ZRawType n (Set.Ioc u U) id (factorDegreeType Y))| ≤ C_trunc * κ := by
    have hh_top : h - C (1 - (slope : F)) * X ^ n ∈ OddGoldbach.vectors n := by
      rw [OddGoldbach.mem_vectors]
      simpa [DswCubicOT.V, Polynomial.mem_degreeLT] using hh.2
    -- Bound `|targetRealSum d u' U y n slope h f_tilde|` uniformly for ALL `u' ∈ [0, U]`!
    have htarget_unif : ∀ u' : ℝ, 0 ≤ u' → u' ≤ U →
        |DswLeastPrime.targetRealSum d u' U y n (slope : F) h f_tilde| ≤
          (B_s + B_d + 1) * κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      intro u' hu'0 hu'U
      have hdiff := DswLeastPrime.targetRealSum_sub_relaxed_le (u := u') (U := U) hnpos hd0 (by linarith) hU
        slope.ne_zero hh.1 hh_top hQ_div f_tilde hftilde_le
      have hsplit_rel :
          (∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ DswLeastPrime.degRange u' U n,
            DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w) =
          (∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ (DswLeastPrime.degRange u' U n).filter (fun w => w ≤ v),
            DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w) +
          (∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ (DswLeastPrime.degRange u' U n).filter (fun w => v < w),
            DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have heq : (DswLeastPrime.degRange u' U n).filter (fun w => ¬ w ≤ v) =
            (DswLeastPrime.degRange u' U n).filter (fun w => v < w) := by ext w; simp only [Finset.mem_filter, not_le]
        rw [← heq, Finset.sum_filter_add_sum_filter_not]
      have hs := hN_s n hn_s (slope : F) slope.ne_zero h hh.1 hh_top u' hu'0 hu'U f_tilde hftilde_le
      have hd_b := hN_d n hn_d (slope : F) slope.ne_zero h hh.1 hh_top u' hu'0 hu'U f_tilde hftilde_le
      rw [← hy_eq] at hs hd_b
      have hdiff_le :
          (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * q ^ n * OddGoldbach.Pattern.Degree.tail y ≤
          κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
        have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 ≤ q ^ y := by
          dsimp only [q]
          exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
        have hav := DswLeastPrime.avoid_lower_n hy1 hyn h
        have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
          linarith
        have h2 : (2 : ℝ) ^ Q * 6 ≤ ((C_err + 1 : ℕ) : ℝ) * (κ ^ 66 * ((OddGoldbach.euler 1) ^ 2 / 4)) := by
          have hc := (div_lt_iff₀ hc_err).mp hC_err
          exact hc.le.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hc_err.le)
        have hcoef : (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * OddGoldbach.Pattern.Degree.tail y ≤
            κ ^ 66 * OddGoldbach.avoid y h := by
          rw [OddGoldbach.Pattern.Degree.tail, mul_one_div]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (4 * (n : ℝ) ^ 2)
              ≤ (n : ℝ) * (2 : ℝ) ^ Q * (6 * (n : ℝ)) * (4 * (n : ℝ) ^ 2) := by gcongr
            _ = 4 * ((2 : ℝ) ^ Q * 6) * (n : ℝ) ^ 4 := by ring
            _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * (κ ^ 66 * ((OddGoldbach.euler 1) ^ 2 / 4))) * (n : ℝ) ^ 4 := by gcongr
            _ = κ ^ 66 * (OddGoldbach.euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4) := by ring
            _ ≤ κ ^ 66 * (OddGoldbach.euler 1) ^ 2 * q ^ y := by gcongr
        calc
          (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * q ^ n * OddGoldbach.Pattern.Degree.tail y
            = q ^ n * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * OddGoldbach.Pattern.Degree.tail y) := by ring
          _ ≤ q ^ n * (κ ^ 66 * OddGoldbach.avoid y h) := mul_le_mul_of_nonneg_left hcoef (by positivity)
          _ = κ ^ 64 * q ^ n * κ ^ 2 * OddGoldbach.avoid y h := by ring
          _ ≤ κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
              have ha0 := havoid_pos.le; gcongr
      have hd_le : B_d * κ ^ 66 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h ≤
          B_d * κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
        have hκ2 : κ ^ 66 ≤ κ ^ 64 := by
          calc κ ^ 66 = κ ^ 64 * κ ^ 2 := by ring
            _ ≤ κ ^ 64 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hκ0.le hκ_lt1.le) (by positivity)
            _ = κ ^ 64 := mul_one _
        have ha0 := havoid_pos.le; gcongr
      have htri := abs_sub_le (DswLeastPrime.targetRealSum d u' U y n (slope : F) h f_tilde)
        (∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ DswLeastPrime.degRange u' U n,
          DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w) 0
      simp only [sub_zero] at htri
      have habs_add : |∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ DswLeastPrime.degRange u' U n,
          DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w| ≤
          |∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ (DswLeastPrime.degRange u' U n).filter (fun w => w ≤ v),
            DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w| +
          |∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ (DswLeastPrime.degRange u' U n).filter (fun w => v < w),
            DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w| := by
        rw [hsplit_rel]; exact abs_add_le _ _
      change |∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ (DswLeastPrime.degRange u' U n).filter (fun w => w ≤ v),
            DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w| ≤
          B_s * κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h at hs
      change |∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ (DswLeastPrime.degRange u' U n).filter (fun w => v < w),
            DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w| ≤
          B_d * κ ^ 66 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h at hd_b
      change |DswLeastPrime.targetRealSum d u' U y n (slope : F) h f_tilde -
          ∑ v ∈ DswLeastPrime.primeDegRange d y n, ∑ w ∈ DswLeastPrime.degRange u' U n,
            DswLeastPrime.relaxedCell d y n (slope : F) h f_tilde v w| ≤
          (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * q ^ n * OddGoldbach.Pattern.Degree.tail y at hdiff
      change _ ≤ (B_s + B_d + 1) * κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h
      linarith [htri, habs_add, hdiff, hdiff_le, hs, hd_b, hd_le]
    -- Rewrite `pairSum f_tilde ZRaw` via `abel_weighted_ZRaw_eq` into a convex combination of `targetRealSum`!
    let u_lo : ℕ := ⌊u * (n : ℝ)⌋₊ + 1
    let u_hi : ℕ := ⌊U * (n : ℝ)⌋₊
    have hpair_eq_target : ∀ u' : ℝ,
        pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
          DswLeastPrime.Z_real u' U n Y) =
        DswLeastPrime.targetRealSum d u' U y n (slope : F) h f_tilde := by
      intro u'
      unfold pairSum DswLeastPrime.targetRealSum
      refine Finset.sum_bij (fun (A : DswCubicOT.M F n) _ => A.1)
        (fun A _ => OddGoldbach.mem_monics.mpr A.2)
        (fun A₁ _ A₂ _ he => Subtype.ext he)
        (fun X hX => ⟨⟨X, OddGoldbach.mem_monics.mp hX⟩, Finset.mem_univ _, rfl⟩)
        (fun A _ => ?_)
      dsimp only [DswLeastPrime.dswG]
      have hG_eq : DswCubicOT.affine F slope h A.1 = C (slope : F) * A.1 + h := rfl
      rw [hG_eq]
      have hrough_iff :
          (A.1 ∈ DswCubicOT.Rough F n y ∧ C (slope : F) * A.1 + h ∈ DswCubicOT.Rough F n y ∧
            Squarefree (A.1 * (C (slope : F) * A.1 + h))) ↔
          DswCartierPellet.dswRough y (A.1 * (C (slope : F) * A.1 + h)) := by
        have hYm := (DswCubicOT.affine_mem_M_iff F hh).mpr A.2
        constructor
        · rintro ⟨hXr, hYr, hsq⟩
          refine ⟨hsq, fun P hPu hPi hdvd => ?_⟩
          obtain ⟨k, hk, hPm_img⟩ := Finset.mem_biUnion.mp hPu
          have hPm := mem_dswM_iff_M.mp hPm_img
          have hPd : P.natDegree ≤ y := by rw [hPm.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases hPi.prime.dvd_mul.mp hdvd with hPX | hPY
          · exact not_lt.mpr hPd (hXr.2.2 P ⟨hPm.1, hPi⟩ hPX)
          · exact not_lt.mpr hPd (hYr.2.2 P ⟨hPm.1, hPi⟩ hPY)
        · rintro ⟨hsq, hav⟩
          refine ⟨⟨A.2, hsq.squarefree_of_dvd (dvd_mul_right _ _), fun P ⟨hPm, hPi⟩ hPX => lt_of_not_ge fun hPd =>
              hav P (Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr (by omega),
                mem_dswM_iff_M.mpr ⟨hPm, rfl⟩⟩) hPi (dvd_mul_of_dvd_left hPX _)⟩,
            ⟨hYm, hsq.squarefree_of_dvd (dvd_mul_left _ _), fun P ⟨hPm, hPi⟩ hPY => lt_of_not_ge fun hPd =>
              hav P (Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr (by omega),
                mem_dswM_iff_M.mpr ⟨hPm, rfl⟩⟩) hPi (dvd_mul_of_dvd_right hPY _)⟩,
            hsq⟩
      split_ifs with hr hboth hboth
      · rfl
      · have hsupp : ¬ (∃ j ∈ factorDegreeType A.1, (j : ℝ) < d * (n : ℝ)) :=
          fun h => hboth ⟨hrough_iff.mp hr, h⟩
        have hf0 : f_tilde (factorDegreeType A.1) = 0 := by
          dsimp only [f_tilde]
          split_ifs with hc
          · have htw0 : tagWeight n t_min (factorDegreeType A.1) = 0 := by
              by_contra hne; exact hsupp (ht_supp n _ hnpos hne)
            rw [htw0, zero_div]
          · rfl
        rw [hf0, zero_mul]
      · exfalso; exact hr (hrough_iff.mpr hboth.1)
      · rfl
    have hpair_abel :
        |pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
          ZRawType n (Set.Ioc u U) id (factorDegreeType Y))| ≤
        (B_s + B_d + 1) * κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      have heq_abel :
          pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
            ZRawType n (Set.Ioc u U) id (factorDegreeType Y)) =
          if u_lo ≤ u_hi then
            ((u_lo : ℝ) / (n : ℝ)) * DswLeastPrime.targetRealSum d ((u_lo : ℝ) / (n : ℝ)) U y n (slope : F) h f_tilde +
            (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (u_lo + 1) u_hi,
              DswLeastPrime.targetRealSum d ((k : ℝ) / (n : ℝ)) U y n (slope : F) h f_tilde
          else 0 := by
        have hstep :
            pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
              ZRawType n (Set.Ioc u U) id (factorDegreeType Y)) =
            if u_lo ≤ u_hi then
              ((u_lo : ℝ) / (n : ℝ)) * pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
                DswLeastPrime.Z_real ((u_lo : ℝ) / (n : ℝ)) U n Y) +
              (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (u_lo + 1) u_hi,
                pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
                  DswLeastPrime.Z_real ((k : ℝ) / (n : ℝ)) U n Y)
            else 0 := by
          split_ifs with hle
          · unfold pairSum
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hr : A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
                Squarefree (A.1 * DswCubicOT.affine F slope h A.1)
            · rw [ite_eq_left hr, ite_eq_left hr]
              simp_rw [ite_eq_left hr]
              have hYm := (DswCubicOT.affine_mem_M_iff F hh).mpr A.2
              have hYsq : Squarefree (DswCubicOT.affine F slope h A.1) := hr.2.2.squarefree_of_dvd (dvd_mul_left _ _)
              rw [abel_weighted_ZRaw_eq F hnpos hu0 hU hYm.1 hYm.2 hYsq, ite_eq_left hle]
              dsimp only [u_lo, u_hi]
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              ring
            · rw [ite_eq_right hr, ite_eq_right hr, mul_zero, zero_add]
              exact (Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hr, mul_zero]).symm
          · unfold pairSum
            refine Finset.sum_eq_zero fun A _ => ?_
            dsimp only
            by_cases hr : A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
                Squarefree (A.1 * DswCubicOT.affine F slope h A.1)
            · rw [ite_eq_left hr]
              have hYm := (DswCubicOT.affine_mem_M_iff F hh).mpr A.2
              have hYsq : Squarefree (DswCubicOT.affine F slope h A.1) := hr.2.2.squarefree_of_dvd (dvd_mul_left _ _)
              rw [abel_weighted_ZRaw_eq F hnpos hu0 hU hYm.1 hYm.2 hYsq, ite_eq_right hle, mul_zero]
            · rw [ite_eq_right hr]
        rw [hstep]
        split_ifs
        · rw [hpair_eq_target]; congr 2; refine Finset.sum_congr rfl fun k _ => hpair_eq_target _
        · rfl
      rw [heq_abel]
      by_cases hle : u_lo ≤ u_hi
      · rw [ite_eq_left hle]
        set B_val : ℝ := (B_s + B_d + 1) * κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h
        have hB_nn : 0 ≤ B_val := by have ha0 := havoid_pos.le; positivity
        have hk_le_U : ∀ k : ℕ, k ≤ u_hi → (k : ℝ) / (n : ℝ) ≤ U := fun k hk => by
          rw [div_le_iff₀ hnR_pos]
          exact (by exact_mod_cast hk : (k : ℝ) ≤ (u_hi : ℝ)).trans (Nat.floor_le (by linarith [mul_pos (by linarith : 0 < U) hnR_pos]))
        have h1 : |((u_lo : ℝ) / (n : ℝ)) * DswLeastPrime.targetRealSum d ((u_lo : ℝ) / (n : ℝ)) U y n (slope : F) h f_tilde| ≤
            ((u_lo : ℝ) / (n : ℝ)) * B_val := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (htarget_unif _ (by positivity) (hk_le_U u_lo hle)) (by positivity)
        have h2 : |(1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (u_lo + 1) u_hi,
            DswLeastPrime.targetRealSum d ((k : ℝ) / (n : ℝ)) U y n (slope : F) h f_tilde| ≤
            (((u_hi - u_lo : ℕ) : ℝ) / (n : ℝ)) * B_val := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine ((mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k hk => htarget_unif _ (by positivity) (hk_le_U k (Finset.mem_Icc.mp hk).2))) (by positivity)).trans_eq ?_)
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show u_hi + 1 - (u_lo + 1) = u_hi - u_lo by omega]; ring
        have hsum_coeff : (u_lo : ℝ) / (n : ℝ) + ((u_hi - u_lo : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          rw [Nat.cast_sub hle, show (u_lo : ℝ) / (n : ℝ) + ((u_hi : ℝ) - (u_lo : ℝ)) / (n : ℝ) = (u_hi : ℝ) / (n : ℝ) by ring]
          exact (hk_le_U u_hi le_rfl).trans (by linarith)
        calc
          |_ + _| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ ((u_lo : ℝ) / (n : ℝ)) * B_val + (((u_hi - u_lo : ℕ) : ℝ) / (n : ℝ)) * B_val := add_le_add h1 h2
          _ = ((u_lo : ℝ) / (n : ℝ) + ((u_hi - u_lo : ℕ) : ℝ) / (n : ℝ)) * B_val := by ring
          _ ≤ 1 * B_val := mul_le_mul_of_nonneg_right hsum_coeff hB_nn
          _ = B_val := one_mul _
      · rw [ite_eq_right hle, abs_zero]; have ha0 := havoid_pos.le; positivity
    rw [abs_mul, abs_of_pos hMK_pos]
    calc
      fac * (M_K * |pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
          ZRawType n (Set.Ioc u U) id (factorDegreeType Y))|)
        = M_K * (fac * |pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
          ZRawType n (Set.Ioc u U) id (factorDegreeType Y))|) := by ring
      _ ≤ (28 / κ ^ 56) * ((B_s + B_d + 1) * κ ^ 64 * (fac * (q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h))) := by
          have h1 : fac * |pairSum n y y slope h (fun X Y => f_tilde (factorDegreeType X) *
              ZRawType n (Set.Ioc u U) id (factorDegreeType Y))| ≤
              (B_s + B_d + 1) * κ ^ 64 * (fac * (q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h)) := by
            have := mul_le_mul_of_nonneg_left hpair_abel hfac_nn
            linarith
          exact mul_le_mul hMK_le h1 (by positivity) (by positivity)
      _ ≤ (28 / κ ^ 56) * ((B_s + B_d + 1) * κ ^ 64 * C_dens) := by gcongr
      _ = C_trunc * κ ^ 8 := by dsimp only [C_trunc]; field_simp [hκ0.ne']
      _ ≤ C_trunc * κ := by
          have hκ8 : κ ^ 8 ≤ κ := by
            calc κ ^ 8 = κ * κ ^ 7 := by ring
              _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hκ0.le hκ_lt1.le) hκ0.le
              _ = κ := mul_one κ
          exact mul_le_mul_of_nonneg_left hκ8 hCtrunc_pos.le
  -- Combine Model + Tail + Truncated (`≤ C_tot * κ ≤ ε`)!
  unfold directedRoughDiscrepancy empiricalPairMeasure
  refine (abs_sub _ _).trans ?_
  have hemp : |fac * pairSum n y y slope h (fun X Y => tagWeight n t_min (factorDegreeType X) *
      ZRawType n (Set.Ioc u U) id (factorDegreeType Y))| ≤ C_land * κ + C_trunc * κ := by
    rw [abs_mul, abs_of_nonneg hfac_nn, hdecomp]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hfac_nn).trans ?_
    rw [mul_add]
    exact add_le_add hTail_bd hTrunc_bd
  have hCκ : C_tot * κ ≤ ε := by
    have := (le_div_iff₀ hCtot_pos).mp hκ_ε; linarith
  change |fac * _| + |modelMeasure κ n (tagWeight n t_min) * modelMeasure κ n (ZRawType n (Set.Ioc u U) id)| ≤ ε
  linarith [hemp, hmod_prod, hCκ, hκ0]

/-- **Complete Field #11 (`char3_min_prime_deletion`) Proof** for BOTH `minDeleted1a` and `minDeleted1b`! -/
theorem char3_min_prime_deletion_proof (F : Type) [Field F] [Fintype F] [CharP F 3] :
    (∀ δ : ℚ, 0 < δ →
      (∀ u : ℚ, 0 ≤ u → u ≤ 17 / 50 →
        0 ≤ u ∧ d₁ + 2 * u ≤ 1 - δ ∧ 5 * d₁ - u ≤ 2 - δ ∧ δ ≤ 1 - u - d₁) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        tagDDir F κ n slope h .minDeleted1a .signedZL1a)) ∧
    (∀ δ : ℚ, 0 < δ →
      (∀ u : ℚ, 17 / 50 ≤ u → u ≤ 10 / 27 →
        0 ≤ u ∧ d₂ + 2 * u ≤ 1 - δ ∧ 5 * d₂ - u ≤ 2 - δ ∧ δ ≤ 1 - u - d₂) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        tagDDir F κ n slope h .minDeleted1b .signedZL1b)) := by
  have hsupp_aux : ∀ (d : ℝ) (n : ℕ) (m : Multiset ℕ), 0 < n →
      (∃ i : ↥(partLabels m), partWeight n m i < d) → ∃ j ∈ m, (j : ℝ) < d * (n : ℝ) := by
    intro d n m hn ⟨i, hi⟩
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨i.1.1, (mem_partLabels.mp i.2).1, ?_⟩
    unfold partWeight at hi
    exact (div_lt_iff₀ hnR).mp hi
  constructor
  · intro _ _ _
    have h1 := vanishes_min_deleted_of_params F .minDeleted1a (61 / 200) 0 (17 / 50) (1 / 10)
      (fun n m hn hne => by
        apply hsupp_aux (61 / 200) n m hn
        by_contra hno
        apply hne
        change minDeleted1aType n m = 0
        unfold minDeleted1aType; rw [ite_eq_right hno])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    refine vanishes_congr' (fun κ n slope h => ?_) h1
    change directedRoughDiscrepancy F κ n slope h _ (char3ZL1aType n) = _
    rw [char3ZL1aType_eq_ZRawType n]
  · intro _ _ _
    have h2 := vanishes_min_deleted_of_params F .minDeleted1b (41 / 162) (17 / 50) (10 / 27) (1 / 10)
      (fun n m hn hne => by
        apply hsupp_aux (41 / 162) n m hn
        by_contra hno
        apply hne
        change minDeleted1bType n m = 0
        unfold minDeleted1bType; rw [ite_eq_right hno])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    refine vanishes_congr' (fun κ n slope h => ?_) h2
    change directedRoughDiscrepancy F κ n slope h _ (char3ZL1bType n) = _
    rw [char3ZL1bType_eq_ZRawType n]

end

end Conjectures.Goldbach.DswCubic.MinPrimeBridge
