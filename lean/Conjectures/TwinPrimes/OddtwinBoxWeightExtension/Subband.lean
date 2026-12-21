import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import Conjectures.Goldbach.DswLeastPrimeSignedBand.SingleRow
import Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow


/-!
Uniform estimates for signed degree subbands. The two contributions
are separated by the order of the prime and mark degrees.
-/

section DoubleRowSubband

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace BoxWeightSubband

noncomputable section

set_option maxHeartbeats 1000000 in
theorem double_row_subset_bound (B_half : ℕ) (hB : 5 ≤ B_half) (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ U_sub : Finset ℕ, U_sub ⊆ degRange u U n →
    |∑ v ∈ primeDegRange d y n,
      ∑ u' ∈ U_sub.filter (fun u' => v < u'),
        relaxedCell d y n a h f v u'| ≤
      (ε * κ ^ (B_half - 5)) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  let B : ℕ := 2 * B_half
  let gap : ℝ := 1 - d - 2 * U
  have hgap : 0 < gap := by unfold gap; linarith
  let A₀ : ℕ := max 1 ⌈2 / gap⌉₊
  have hA₀ : 0 < A₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hA₀_gap : 2 ≤ gap * (A₀ : ℝ) := by
    have h1 : 2 / gap ≤ (A₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rwa [div_le_iff₀ hgap, mul_comm (A₀ : ℝ) gap] at h1
  let pieces : ℕ := 100 * 𝓹 * A₀
  have hpieces : 0 < pieces := by
    have := char_pos
    unfold pieces
    positivity
  let A_duo : ℕ := 400 * 𝓹 * A₀
  have hA_duo : 0 < A_duo := by
    have := char_pos
    unfold A_duo
    positivity
  obtain ⟨k_duo, hk_duo, hduo_main⟩ := flex_duo_uniform A_duo B 12 hA_duo
  let C_tri : ℝ := 1001 * Real.exp 9 / euler 1
  have hC_tri : 0 < C_tri := by
    have he1 := euler_pos 1
    unfold C_tri
    positivity
  let C_duo : ℝ := (2 : ℝ) ^ B + 2
  let C_tot : ℝ := (2 : ℝ) ^ B + 3
  have hC_duo_pos : 0 < C_duo := by unfold C_duo; positivity
  have hC_tot_pos : 0 < C_tot := by unfold C_tot; positivity
  let C_root : ℝ := 4 * (pieces : ℝ) * Real.sqrt (C_tot * C_tri)
  have hC_root_nn : 0 ≤ C_root := by unfold C_root; positivity
  let k : ℝ := min (min k_duo (gap / (4 * (8 + (𝓹 : ℝ)))))
    (min (min (1 / 4) (1 - d)) (ε / (C_root + 1)))
  have hp_pos : (0 : ℝ) < (𝓹 : ℝ) := by exact_mod_cast char_pos
  have hd1 : 0 < 1 - d := by linarith
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_duo : κ < k_duo := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_gap : κ < gap / (4 * (8 + (𝓹 : ℝ))) :=
    hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_4 : κ < 1 / 4 :=
    hκk.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hκ_d : κ < 1 - d :=
    hκk.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hκ_ε : κ < ε / (C_root + 1) := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_duo, hN_duo⟩ := hduo_main κ hκ0 hκ_duo
  set Q : ℕ := ⌊1 / κ⌋₊
  have hQ_pos : 1 ≤ Q := by
    apply Nat.le_floor
    have h1 : (1 : ℝ) < 1 / κ := by rw [one_lt_div hκ0]; linarith
    linarith
  let c₀ : ℝ := C_tri * (euler 1) ^ 4 / 16
  have hc₀ : 0 < c₀ := by
    have he1 := euler_pos 1
    unfold c₀
    positivity
  obtain ⟨C_pow5, hC_pow5⟩ := exists_nat_gt (1 / (c₀ * κ ^ B))
  obtain ⟨C_near, hC_near⟩ := exists_nat_gt (2 * triFactor 0 / κ ^ B)
  obtain ⟨C_exp_nat, hC_exp_nat⟩ := exists_nat_gt (9 * ((2 : ℝ) ^ Q) ^ 2 / (c₀ * κ ^ B))
  let M_Q : ℕ := 2 * (Q + 1)
  have hM_Q : 0 < M_Q := by unfold M_Q; positivity
  obtain ⟨Y_exp, hY_exp⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_exp_nat + 1) 8)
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
  intro y a ha h hh0 hh_top f hf U_sub hU_sub
  have hh_deg : h.natDegree ≤ n := h_natDegree_le hh_top
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    apply half_kappa_n_le_y hκ0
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
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hk1 : κ ≤ 1 := by linarith
      nlinarith only [hk1, hn0]
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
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
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by
      unfold M_Q; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      nlinarith only [h2, h3, Nat.cast_nonneg (α := ℝ) Q]
    exact_mod_cast h4
  have hav_low : c₀ * κ ^ B / (n : ℝ) ^ 7 ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ B := by
    have hav := avoid_lower_n hy1 hyn h
    have hsq : ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 ≤ (OddGoldbach.avoid y h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hav 2
    have hy3 : (y : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hy_pos.le (by exact_mod_cast hyn) 3
    calc
      c₀ * κ ^ B / (n : ℝ) ^ 7
          = C_tri * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 / (n : ℝ) ^ 3 * κ ^ B := by
            unfold c₀; field_simp; ring
      _ ≤ C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ B := by
            have h1 : C_tri * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 / (n : ℝ) ^ 3 ≤
                C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 := by
              refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_tri.le)
                (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left (mul_nonneg hC_tri.le (sq_nonneg _)) (by positivity) hy3
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have htau_absorb : 1 / (n : ℝ) ^ 12 ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ B := by
    refine le_trans ?_ hav_low
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 / (c₀ * κ ^ B) ≤ (n : ℝ) :=
      hC_pow5.le.trans (by exact_mod_cast (show C_pow5 ≤ n by omega))
    have h2 : (1 : ℝ) ≤ c₀ * κ ^ B * (n : ℝ) := by
      rwa [div_le_iff₀ (by positivity), mul_comm (n : ℝ)] at h1
    have h3 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 11 :=
      pow_le_pow_right₀ (by exact_mod_cast hn1) (by decide)
    have h4 : (n : ℝ) ^ 12 = (n : ℝ) ^ 11 * (n : ℝ) := by ring
    rw [h4]
    nlinarith only [h2, h3, pow_nonneg hn_pos.le 7, pow_nonneg hn_pos.le 11]
  have hrej_absorb : (1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 / (𝓺 : ℝ) ^ y ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ B := by
    refine le_trans ?_ hav_low
    have hexp_n : ((C_exp_nat + 1 : ℕ) : ℝ) * (n : ℝ) ^ 8 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_exp y hy_ge_Y n hn_le_MQ
    have h1 : 1 + 8 * (n : ℝ) ≤ 9 * (n : ℝ) := by
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h2 : 9 * ((2 : ℝ) ^ Q) ^ 2 ≤ ((C_exp_nat + 1 : ℕ) : ℝ) * (c₀ * κ ^ B) := by
      have hc := (div_lt_iff₀ (by positivity : 0 < c₀ * κ ^ B)).mp hC_exp_nat
      rw [Nat.cast_add, Nat.cast_one]
      have hpos : 0 < c₀ * κ ^ B := by positivity
      nlinarith only [hc, hpos]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 * (n : ℝ) ^ 7
          ≤ (9 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 * (n : ℝ) ^ 7 := by gcongr
      _ = (9 * ((2 : ℝ) ^ Q) ^ 2) * (n : ℝ) ^ 8 := by ring
      _ ≤ (((C_exp_nat + 1 : ℕ) : ℝ) * (c₀ * κ ^ B)) * (n : ℝ) ^ 8 := by gcongr
      _ = c₀ * κ ^ B * (((C_exp_nat + 1 : ℕ) : ℝ) * (n : ℝ) ^ 8) := by ring
      _ ≤ c₀ * κ ^ B * (𝓺 : ℝ) ^ y := by gcongr
  have hnear_absorb : 2 * (Nat.sqrt n : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ B := by
    have h1 : 2 * triFactor 0 / κ ^ B ≤ (Nat.sqrt n : ℝ) := by
      have hsq : C_near ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
      exact hC_near.le.trans (by exact_mod_cast hsq)
    have h2 : 2 * triFactor 0 ≤ (Nat.sqrt n : ℝ) * κ ^ B := by
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have h3 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
    calc
      2 * (Nat.sqrt n : ℝ) * triFactor 0
          = (Nat.sqrt n : ℝ) * (2 * triFactor 0) := by ring
      _ ≤ (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) * κ ^ B) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) * κ ^ B := by ring
      _ ≤ (n : ℝ) * κ ^ B := mul_le_mul_of_nonneg_right h3 (pow_nonneg hκ0.le B)
  let part_A (u' : ℕ) : ℕ := u' / (n / pieces + 1)
  have hpart_range : ∀ u' ≤ n, part_A u' ∈ range pieces := fun u' hu' =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (hu'.trans_lt (Nat.lt_mul_div_succ _ hpieces)))
  have hpart_diam : ∀ u' w', part_A u' = part_A w' → w' ≤ u' + n / pieces := by
    intro u' w' hp
    let k_step := n / pieces + 1
    have h₀ := Nat.mod_add_div u' k_step
    have h₁ := Nat.mod_add_div w' k_step
    have h₂ : Nat.mod w' k_step < n / pieces + 1 := Nat.mod_lt w' (Nat.succ_pos (n / pieces))
    have heq : u' / k_step = w' / k_step := hp
    change Nat.mod u' k_step + k_step * (u' / k_step) = u' at h₀
    change Nat.mod w' k_step + k_step * (w' / k_step) = w' at h₁
    rw [heq] at h₀
    omega
  have hband_bound : ∀ v ∈ primeDegRange d y n, ∀ i ∈ range pieces,
      let U_band := (U_sub.filter fun u' => v < u').filter fun u' => part_A u' = i
      |∑ u' ∈ U_band, relaxedCell d y n a h f v u'| ≤
        Real.sqrt (C_tot * C_tri) * κ ^ B_half * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by
    intro v hv i _
    set U_band := (U_sub.filter fun u' => v < u').filter fun u' => part_A u' = i
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hvn : v < n := (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hy_le_nv : y ≤ n - v := by
      have h1 : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : (y : ℝ) + (v : ℝ) ≤ (n : ℝ) := by nlinarith only [h1, hvd, hκ_d, hn_pos]
      have h3 : y + v ≤ n := by exact_mod_cast h2
      omega
    have hU_card : (U_band.card : ℝ) ≤ (n : ℝ) := by
      have hsub : U_band ⊆ Icc 1 n := by
        intro u' hu'
        have h1 := mem_filter.mp (mem_filter.mp hu').1
        have hu'lt : u' < n + 1 := mem_range.mp (mem_filter.mp (hU_sub h1.1)).1
        have hvu' : v < u' := h1.2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      exact_mod_cast (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
    have hpair_ordered : ∀ w' ∈ U_band, ∀ u' ∈ U_band, u' ≤ w' →
        |pairA a y v w' u' (n - v) n h| ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            ((C_duo * κ ^ B) + if w' < u' + Nat.sqrt n then triFactor 0 else 0) := by
      intro w' hw' u' hu' huw
      have hw'_info := mem_filter.mp (mem_filter.mp hw').1
      have hu'_info := mem_filter.mp (mem_filter.mp hu').1
      have hvu' : v < u' := hu'_info.2
      have hvw' : v < w' := hw'_info.2
      have hw'U : (w' : ℝ) ≤ U * (n : ℝ) := (mem_filter.mp (hU_sub hw'_info.1)).2.2
      have hu'U : (u' : ℝ) ≤ U * (n : ℝ) := (mem_filter.mp (hU_sub hu'_info.1)).2.2
      have hdiam : w' ≤ u' + n / pieces :=
        hpart_diam u' w' ((mem_filter.mp hu').2.trans (mem_filter.mp hw').2.symm)
      have hsum_lt : v + u' + w' < n := by
        have h1 : (v : ℝ) + (u' : ℝ) + (w' : ℝ) < (n : ℝ) := by
          have : (v : ℝ) + (u' : ℝ) + (w' : ℝ) < (d + 2 * U) * (n : ℝ) := by linarith only [hvd, hu'U, hw'U]
          nlinarith only [this, hd2U, hn_pos]
        exact_mod_cast h1
      set m : ℕ := n - v - u' - w'
      have hm_eq : v + u' + w' + m = n := by omega
      have hm_gap_real : gap * (n : ℝ) ≤ (m : ℝ) := by
        have h1 : (v : ℝ) + (u' : ℝ) + (w' : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
        unfold gap
        linarith
      have hm_room : n / A₀ ≤ m := by
        have hdiv : (A₀ : ℝ) * ((n / A₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.mul_div_le n A₀
        have h1 : ((n / A₀ : ℕ) : ℝ) ≤ (m : ℝ) := by
          have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
          nlinarith only [hA₀_gap, hm_gap_real, hdiv, hA0_pos, hgap, hn_pos]
        exact_mod_cast h1
      have hm_duo : (𝓹 - 1) * (w' - u') + 30 * (𝓹 * (n / A_duo)) ≤ m := by
        have hgen : ∀ c : ℕ, c * (𝓹 * (n / (c * 𝓹 * A₀))) ≤ n / A₀ := by
          intro c
          rw [← mul_assoc, Nat.mul_comm (c * 𝓹) A₀, ← Nat.div_div_eq_div_mul]
          exact Nat.mul_div_le _ _
        have h1 := hgen 100
        have h2 := hgen 400
        have hdiam' : w' - u' ≤ n / (100 * 𝓹 * A₀) := by
          dsimp only [pieces] at hdiam
          omega
        have h3 : (𝓹 - 1) * (w' - u') ≤ 𝓹 * (n / (100 * 𝓹 * A₀)) :=
          Nat.mul_le_mul (Nat.sub_le 𝓹 1) hdiam'
        have h4 : 30 * (𝓹 * (n / A_duo)) = 30 * (𝓹 * (n / (400 * 𝓹 * A₀))) := rfl
        omega
      have g_size : Slice.Size v w' u' (n - v) (n - w') (n - u') m :=
        ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      have hrej := reject_total_A (h₁ := n - w') (h₂ := n - u') (w' := w') (u' := u')
        ha hh0 hh_deg hvy (by omega : v + (n - v) ≤ n) hy_le_nv hQ_div
      have hrej_norm :
          (1 + 8 * (n : ℝ)) * (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * ((2 : ℝ) ^ Q) ^ 2 ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ B) := by
        have hpow : (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * (𝓺 : ℝ) ^ y = (𝓺 : ℝ) ^ (n + v) := by
          rw [← pow_add, show 2 * v + (n - v) - y + y = n + v by omega]
        have hqpos : (0 : ℝ) < (𝓺 : ℝ) ^ y := by positivity
        have heq : (1 + 8 * (n : ℝ)) * (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * ((2 : ℝ) ^ Q) ^ 2 =
            (𝓺 : ℝ) ^ (n + v) * ((1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 / (𝓺 : ℝ) ^ y) := by
          rw [← hpow]
          field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left hrej_absorb (by positivity)
      have hbase_le : |pairA a y v w' u' (n - v) n h| ≤
          (∑ q ∈ (Slice.rows y v w' u' h).filter (usableA a y v w' u' (n - v) (n - w') (n - u') h),
            lineA a y (n - w') (n - u') (n - v) h q) +
          (∑ q ∈ (Slice.rows y v w' u' h).filter (fun q => ¬ usableA a y v w' u' (n - v) (n - w') (n - u') h q),
            lineA a y (n - w') (n - u') (n - v) h q) := by
        refine (pairA_bound a y v w' u' (n - v) n h).trans ?_
        rw [← sum_filter_add_sum_filter_not (Slice.rows y v w' u' h)
          (usableA a y v w' u' (n - v) (n - w') (n - u') h)]
      have hm_pow : m + 2 * v + u' + w' = n + v := by omega
      by_cases hfar : u' + Nat.sqrt n ≤ w'
      · have hnotnear : ¬ w' < u' + Nat.sqrt n := by omega
        rw [ite_eq_right hnotnear, add_zero]
        have hest : DuoEstimate v u' w' m (n - w') (n - u') y y ((2 : ℝ) ^ B * κ ^ B) (1 / (n : ℝ) ^ 12) :=
          hN_duo n hn_duo v u' w' m (n - w') (n - u')
            (by omega) hfar hm_eq hm_duo (by omega) (by omega) (by omega) (by omega)
        have hret := retained_total_A (h := h) ha g_size hy1 hvy (by omega) (by omega) hest (by positivity)
        rw [hm_pow] at hret
        have htot :
            |pairA a y v w' u' (n - v) n h| ≤
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * ((2 : ℝ) ^ B * κ ^ B) +
              1 / (n : ℝ) ^ 12) +
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ B) := by
          linarith [hbase_le, hret, hrej, hrej_norm]
        refine htot.trans ?_
        have hqnn : (0 : ℝ) ≤ (𝓺 : ℝ) ^ (n + v) := by positivity
        have hmul_tau : (𝓺 : ℝ) ^ (n + v) * (1 / (n : ℝ) ^ 12) ≤
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ B) :=
          mul_le_mul_of_nonneg_left htau_absorb hqnn
        unfold C_duo
        linarith only [hmul_tau]
      · have hnear : w' < u' + Nat.sqrt n := by omega
        rw [ite_eq_left hnear]
        have hm_near : 3 + 8 * y + 𝓹 * y ≤ m := by
          have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
          have h1 : (16 : ℝ) / gap ≤ (n : ℝ) := by
            have hc : 16 / gap ≤ (⌈16 / gap⌉₊ : ℝ) := Nat.le_ceil _
            have hle : N_gap ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_y
            exact hc.trans (by exact_mod_cast (show ⌈16 / gap⌉₊ ≤ n by dsimp only [N_gap] at hle; omega))
          have h3 : (3 : ℝ) ≤ (gap / 4) * (n : ℝ) := by
            have h1' : (16 : ℝ) ≤ gap * (n : ℝ) := by rwa [div_le_iff₀ hgap, mul_comm] at h1
            linarith only [h1']
          have h4 : (8 + (𝓹 : ℝ)) * (y : ℝ) ≤ (gap / 4) * (n : ℝ) := by
            have hk' : (8 + (𝓹 : ℝ)) * κ ≤ gap / 4 := by
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (8 + (𝓹 : ℝ)))).mp hκ_gap
              linarith only [this]
            nlinarith only [hy_le, hk', hp_pos, hn_pos]
          have h5 : (3 : ℝ) + 8 * (y : ℝ) + (𝓹 : ℝ) * (y : ℝ) ≤ (m : ℝ) := by
            nlinarith only [hm_gap_real, h3, h4, hgap, hn_pos]
          exact_mod_cast h5
        have hest : DuoEstimate v u' w' m (n - w') (n - u') y y (triFactor 0) 0 :=
          Slice.near_estimate (v := v) (u := u') (w := w') (h₁ := n - w') (h₂ := n - u') hy1 hm_near
        have hret := retained_total_A (h := h) ha g_size hy1 hvy (by omega) (by omega) hest (triFactor_pos 0).le
        rw [hm_pow, add_zero] at hret
        have htot :
            |pairA a y v w' u' (n - v) n h| ≤
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * triFactor 0) +
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ B) := by
          linarith only [hbase_le, hret, hrej, hrej_norm]
        refine htot.trans ?_
        have hnn : (0 : ℝ) ≤ (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) := by positivity
        have h1le : (1 : ℝ) ≤ C_duo := by unfold C_duo; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B]
        have hκB_nn : 0 ≤ κ ^ B := pow_nonneg hκ0.le B
        have hstep : κ ^ B ≤ C_duo * κ ^ B := by nlinarith only [h1le, hκB_nn]
        have hmul := mul_le_mul_of_nonneg_left hstep hnn
        linarith only [hmul]
    have hpair_both : ∀ w' ∈ U_band, ∀ u' ∈ U_band,
        |pairA a y v w' u' (n - v) n h| ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            ((C_duo * κ ^ B) + if Slice.Near n w' u' then triFactor 0 else 0) := by
      intro w' hw' u' hu'
      rcases le_total u' w' with hle | hle
      · refine (hpair_ordered w' hw' u' hu' hle).trans ?_
        have hiff : w' < u' + Nat.sqrt n ↔ Slice.Near n w' u' := by
          unfold Slice.Near; omega
        simp only [hiff, le_refl]
      · rw [pairA_swap]
        refine (hpair_ordered u' hu' w' hw' hle).trans ?_
        have hiff : u' < w' + Nat.sqrt n ↔ Slice.Near n w' u' := by
          unfold Slice.Near; omega
        simp only [hiff, le_refl]
    have hrow_sum : ∀ w' ∈ U_band,
        (∑ u' ∈ U_band, |pairA a y v w' u' (n - v) n h|) ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (C_tot * (n : ℝ) * κ ^ B) := by
      intro w' hw'
      refine (sum_le_sum fun u' hu' => hpair_both w' hw' u' hu').trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      have hnear_c : ((U_band.filter (Slice.Near n w')).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
        have hsub : U_band.filter (Slice.Near n w') ⊆
            Ico (w' - Nat.sqrt n) (w' + Nat.sqrt n) := by
          intro u' hu'
          have hnr := (mem_filter.mp hu').2
          unfold Slice.Near at hnr
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        have hnat : (U_band.filter (Slice.Near n w')).card ≤ 2 * Nat.sqrt n := by
          refine (card_le_card hsub).trans ?_
          rw [Nat.card_Ico]; omega
        exact_mod_cast hnat
      have h1 : (U_band.card : ℝ) * (C_duo * κ ^ B) ≤ (n : ℝ) * (C_duo * κ ^ B) :=
        mul_le_mul_of_nonneg_right hU_card (by positivity)
      have h2 : ((U_band.filter (Slice.Near n w')).card : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ B :=
        (mul_le_mul_of_nonneg_right hnear_c (triFactor_pos 0).le).trans hnear_absorb
      have hct : (n : ℝ) * (C_duo * κ ^ B) + (n : ℝ) * κ ^ B = C_tot * (n : ℝ) * κ ^ B := by
        unfold C_duo C_tot; ring
      linarith only [h1, h2, hct]
    have hdouble_sum :
        (∑ w' ∈ U_band, ∑ u' ∈ U_band, |pairA a y v w' u' (n - v) n h|) ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (C_tot * (n : ℝ) ^ 2 * κ ^ B) := by
      refine (sum_le_sum hrow_sum).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hnn : 0 ≤ (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
          (C_tot * (n : ℝ) * κ ^ B) := by positivity
      exact (mul_le_mul_of_nonneg_right hU_card hnn).trans_eq (by ring)
    have hsupp := Slice.support_size (e := n - v) (by omega : 0 < y) (by omega : 0 < n - v)
    have hsq_le :
        |∑ u' ∈ U_band, relaxedCell d y n a h f v u'| ^ 2 ≤
          (Real.sqrt (C_tot * C_tri) * κ ^ B_half * ((n : ℝ) / (y : ℝ) ^ 2) *
            (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) ^ 2 := by
      refine (square_bound_A hvy U_band hf).trans ?_
      have hpow : (𝓺 : ℝ) ^ (n - v) * (𝓺 : ℝ) ^ (n + v) = ((𝓺 : ℝ) ^ n) ^ 2 := by
        rw [← pow_add, sq, ← pow_add, show n - v + (n + v) = n + n by omega]
      have hκB : κ ^ B = (κ ^ B_half) ^ 2 := by
        dsimp only [B]; rw [mul_comm, pow_mul]
      refine (mul_le_mul hsupp hdouble_sum
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
      have hsqrt_sq : (Real.sqrt (C_tot * C_tri)) ^ 2 = C_tot * C_tri :=
        Real.sq_sqrt (by positivity)
      apply le_of_eq
      calc
        (𝓺 : ℝ) ^ (n - v) / (y : ℝ) *
            ((𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
              (C_tot * (n : ℝ) ^ 2 * κ ^ B))
            = (C_tot * C_tri) * κ ^ B * ((n : ℝ) ^ 2 / (y : ℝ) ^ 4) *
                ((𝓺 : ℝ) ^ (n - v) * (𝓺 : ℝ) ^ (n + v)) * (OddGoldbach.avoid y h) ^ 2 := by ring
        _ = (Real.sqrt (C_tot * C_tri)) ^ 2 * (κ ^ B_half) ^ 2 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 4) *
                ((𝓺 : ℝ) ^ n) ^ 2 * (OddGoldbach.avoid y h) ^ 2 := by rw [hsqrt_sq, hpow, hκB]
        _ = (Real.sqrt (C_tot * C_tri) * κ ^ B_half * ((n : ℝ) / (y : ℝ) ^ 2) *
                (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (by positivity)) (by positivity)) (by positivity)) (avoid_positive y h).le)
  have hV_sum : ∀ v ∈ primeDegRange d y n,
      |∑ u' ∈ U_sub.filter (fun u' => v < u'), relaxedCell d y n a h f v u'| ≤
        (pieces : ℝ) * (Real.sqrt (C_tot * C_tri) * κ ^ B_half * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
    intro v hv
    have hmaps : ∀ u' ∈ U_sub.filter (fun u' => v < u'), part_A u' ∈ range pieces :=
      fun u' hu' => hpart_range u' (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hU_sub (mem_filter.mp hu').1)).1))
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i hi => hband_bound v hv i hi).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hV_card : ((primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    calc
      (n : ℝ) ^ 2 / (y : ℝ) ^ 2 = ((n : ℝ) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      _ ≤ (2 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hny 2
      _ = 4 / κ ^ 2 := by ring
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hV_sum).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (pieces : ℝ) * (Real.sqrt (C_tot * C_tri) * κ ^ B_half * ((n : ℝ) / (y : ℝ) ^ 2) *
      (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (by positivity)) (by positivity)) (by positivity)) (avoid_positive y h).le)
  have hCκ : C_root * κ ≤ ε := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < C_root + 1)).mp hκ_ε
    nlinarith only [h1, hκ0]
  have hκ_split : κ ^ B_half = κ * κ ^ (B_half - 5) * κ ^ 2 * κ ^ 2 := by
    have hsum : 1 + (B_half - 5) + 2 + 2 = B_half := by omega
    conv_lhs => rw [← hsum]
    rw [pow_add, pow_add, pow_add, pow_one]
  calc
    ((primeDegRange d y n).card : ℝ) *
        ((pieces : ℝ) * (Real.sqrt (C_tot * C_tri) * κ ^ B_half * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h))
        ≤ (n : ℝ) * ((pieces : ℝ) * (Real.sqrt (C_tot * C_tri) * κ ^ B_half * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h)) := mul_le_mul_of_nonneg_right hV_card hnn
    _ = ((pieces : ℝ) * Real.sqrt (C_tot * C_tri) * κ ^ B_half * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) *
          ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
    _ ≤ ((pieces : ℝ) * Real.sqrt (C_tot * C_tri) * κ ^ B_half * (4 / κ ^ 2)) *
          ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ = (C_root * κ) * κ ^ (B_half - 5) * κ ^ 2 * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            rw [hκ_split]
            unfold C_root
            field_simp
    _ ≤ ε * κ ^ (B_half - 5) * κ ^ 2 * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ ≤ ε * κ ^ (B_half - 5) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ = (ε * κ ^ (B_half - 5)) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring

section SingleRowSubband

open OddGoldbach.Pick SuperPolyChar2.Part52JointBinBound

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem single_row_subset_bound_power (p : ℕ) (d u U ε₀ : ℝ)
    (hd0 : 0 < d) (hu0 : 0 < u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hε₀ : 0 < ε₀) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ U_sub : Finset ℕ, U_sub ⊆ degRange u U n →
    |∑ v ∈ primeDegRange d y n,
      ∑ u' ∈ U_sub.filter (fun u' => u' ≤ v),
        relaxedCell d y n a h f v u'| ≤
      (ε₀ * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd_lt : d < 3 / 8 := by linarith
  let δ : ℝ := 1 + u - 4 * d
  have hδ : 0 < δ := by unfold δ; linarith
  let T : ℕ := p * 8
  let B : ℕ := T + 5
  obtain ⟨k_row, hk_row, hrow_main⟩ := dsw_realRow_all_odd δ hδ B
  let εs : ℝ := ε₀ / (2 : ℝ) ^ T
  have hεs : 0 < εs := by unfold εs; positivity
  let k : ℝ := min (min k_row (1 / 40)) (min 1 (εs / 1000))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_row : κ < k_row := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_40 : κ < 1 / 40 := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_1 : κ ≤ 1 := hκk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_ε : κ < εs / 1000 := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_row, hN_row⟩ := hrow_main κ hκ0 hκ_row
  let ε : ℝ := ε₀ * (κ ^ p) ^ 8
  have hε : 0 < ε := by unfold ε; positivity
  have hC_exp : 0 < (ε / 4) * κ ^ 2 * (euler 1) ^ 2 := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨N_exp, hN_exp⟩ := Filter.eventually_atTop.mp (rpow_tenth_eventually _ hC_exp)
  let N_near : ℕ := ⌈((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2⌉₊ + 1
  let N_y : ℕ := max (⌈4 / κ ^ 2⌉₊ + 1) (max (⌈2 / κ⌉₊ + 1) 100)
  refine ⟨max (max N_row N_exp) (max N_near N_y), fun n hn => ?_⟩
  have hn_row : N_row ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_exp : N_exp ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_near : N_near ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn100 : 100 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_y
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf U_sub hU_sub
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    apply half_kappa_n_le_y hκ0
    have h1 : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ⌈2 / κ⌉₊ + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
    exact h1.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
  have hy1 : 1 ≤ y := by
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by
      have h1 : 2 / κ ≤ (n : ℝ) := by
        have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : ⌈2 / κ⌉₊ + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
        exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
      rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_sq_ge : n ≤ y ^ 2 := by
    have h4 : 4 / κ ^ 2 ≤ (n : ℝ) := by
      have hc : 4 / κ ^ 2 ≤ (⌈4 / κ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ⌈4 / κ ^ 2⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
      exact hc.trans (by exact_mod_cast (show ⌈4 / κ ^ 2⌉₊ ≤ n by omega))
    have h1 : (4 : ℝ) ≤ κ ^ 2 * (n : ℝ) := by rwa [div_le_iff₀ (by positivity), mul_comm] at h4
    have h2 : (n : ℝ) ≤ ((κ / 2) * (n : ℝ)) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have h3 : (n : ℝ) ≤ (y : ℝ) ^ 2 := h2.trans (pow_le_pow_left₀ (by positivity) hy_half 2)
    exact_mod_cast h3
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    calc
      (n : ℝ) ^ 2 / (y : ℝ) ^ 2 = ((n : ℝ) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      _ ≤ (2 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hny 2
      _ = 4 / κ ^ 2 := by ring
  have hcell_near : ∀ v ∈ primeDegRange d y n,
      ∀ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2,
      |relaxedCell d y n a h f v u'| ≤
        (1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by
    intro v hv u' hu'
    obtain ⟨hu'1, hnotfar⟩ := mem_filter.mp hu'
    obtain ⟨hu'deg, huv⟩ := mem_filter.mp hu'1
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hu'pos : 0 < u' := by
      by_contra h0
      have hu0' : u' = 0 := by omega
      apply hnotfar
      rw [hu0', Nat.sub_zero]
      exact hy_sq_ge.trans (Nat.pow_le_pow_left (by omega) 2)
    have huv_le : u' + v ≤ n := by
      have h1 : (2 * v : ℝ) < (n : ℝ) := by nlinarith
      have h2 : 2 * v < n := by exact_mod_cast h1
      omega
    have hm_sift : 3 + 8 * y ≤ n - u' - v := by
      have h1 : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : (3 : ℝ) + 8 * (y : ℝ) ≤ (n : ℝ) - (u' : ℝ) - (v : ℝ) := by
        have huvr : (u' : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
        have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        nlinarith
      have h3 : ((3 + 8 * y + u' + v : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      have h4 : 3 + 8 * y + u' + v ≤ n := by exact_mod_cast h3
      omega
    have hch : ∀ r : Poly × Poly, ∃ p1 p2 : Poly,
        r ∈ activeA y n v u' a h → (p1, p2) ∈ originA a h r.1 r.2 (n - v) (n - u') := by
      intro r
      by_cases hr : r ∈ activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (mem_filter.mp hr).2
        exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [relaxedCell_eq_activeA ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r ∈ activeA y n v u' a h,
        |∑ x ∈ vectors (n - u' - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then shareW d n f v A * OddGoldbach.μ C_val else 0| ≤
        (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0) := by
      intro r hr
      obtain ⟨hE, hD⟩ := mem_product.mp (mem_filter.mp hr).1
      exact near_inner_bound ha hy1 hm_sift (Pick.prime_rough (mem_filter.mp hE).1 hvy)
        (Slice.marks_rough hD) (mem_filter.mp (hAC r hr)).2 (shareW_abs_le hf v)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard_R : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2 := by
      have hsub : activeA y n v u' a h ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := filter_subset _ _
      have hnat : (activeA y n v u' a h).card ≤ (Slice.outer v h).card * (Slice.marks y u' h).card :=
        (card_le_card hsub).trans_eq (card_product _ _)
      have hE_c : ((Slice.outer v h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
        have h1 : ((Slice.outer v h).card : ℝ) ≤ ((primes v).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card (filter_subset _ _))
        have h2 := duo_primes (by omega : 0 < v)
        have h3 : (𝓺 : ℝ) ^ v / (v : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le)
        exact h1.trans (h2.trans h3)
      have hD_c := Slice.marks_size h (by omega : 0 < y) hu'pos
      have hcast : ((activeA y n v u' a h).card : ℝ) ≤
          ((Slice.outer v h).card : ℝ) * ((Slice.marks y u' h).card : ℝ) := by exact_mod_cast hnat
      refine hcast.trans ((mul_le_mul hE_c hD_c (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
      rw [pow_add]
      ring
    have hpow : (𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
      rw [← pow_add, show v + u' + (n - u' - v) = n by omega]
    have hnn : 0 ≤ (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0) :=
      mul_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le)
        (add_nonneg zero_le_one (positive_rate 0).le)
    refine (mul_le_mul_of_nonneg_right hcard_R hnn).trans_eq ?_
    rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_assoc, hpow]
    ring
  have hcell_far : ∀ v ∈ primeDegRange d y n,
      ∀ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter fun u' => n ≤ (v - u') ^ 2,
      |relaxedCell d y n a h f v u'| ≤
        (if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
         else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
    intro v hv u' hu'
    obtain ⟨hu'1, hfar⟩ := mem_filter.mp hu'
    obtain ⟨hu'deg, huv⟩ := mem_filter.mp hu'1
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hu'lo : u * (n : ℝ) ≤ (u' : ℝ) := (mem_filter.mp (hU_sub hu'deg)).2.1
    have h2v : 2 * v ≤ n := by
      have h1 : (2 * v : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast h1.le
    have huv_le : u' + v ≤ n := by omega
    have h4v : 4 * (v : ℝ) + δ * (n : ℝ) ≤ (n : ℝ) + (u' : ℝ) := by
      unfold δ
      nlinarith
    have hch : ∀ r : Poly × Poly, ∃ p1 p2 : Poly,
        r ∈ activeA y n v u' a h → (p1, p2) ∈ originA a h r.1 r.2 (n - v) (n - u') := by
      intro r
      by_cases hr : r ∈ activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (mem_filter.mp hr).2
        exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [relaxedCell_eq_activeA ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hR_hyp : ∀ r ∈ activeA y n v u' a h,
        r.1 ∈ monics v ∧ r.2 ∈ monics u' ∧ Squarefree r.1 ∧ Squarefree r.2 ∧
        OddGoldbach.rough y r.1 ∧ OddGoldbach.rough y r.2 ∧
        IsCoprime r.1 h ∧ IsCoprime r.2 h ∧ IsCoprime r.1 r.2 := by
      intro r hr
      obtain ⟨hE, hD⟩ := mem_product.mp (mem_filter.mp hr).1
      have hEp := mem_primes.mp (mem_filter.mp hE).1
      have hDm := Pattern.Degree.mem_modelSet.mp (mem_filter.mp hD).1
      refine ⟨mem_monics.mpr ⟨hEp.1, hEp.2.2⟩, mem_monics.mpr ⟨hDm.1, hDm.2.1⟩,
        hEp.2.1.squarefree,
        (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr hDm.2.2.2,
        Pick.prime_rough (mem_filter.mp hE).1 hvy, hDm.2.2.1,
        (mem_filter.mp hE).2, (mem_filter.mp hD).2,
        coprime_of_originA hE (mem_filter.mp (hAC r hr)).2⟩
    have hAC_hyp : ∀ r ∈ activeA y n v u' a h,
        A₀ r ∈ monics (n - v) ∧ C₀ r ∈ monics (n - u') ∧
        r.2 * C₀ r = C a * r.1 * A₀ r + h := by
      intro r hr
      obtain ⟨hm, he⟩ := mem_filter.mp (hAC r hr)
      obtain ⟨h1, h2⟩ := mem_product.mp hm
      exact ⟨h1, h2, he⟩
    have hrow := hN_row n hn_row a ha h hh0 hh_top u' v huv h2v hfar h4v
      (activeA y n v u' a h) hR_hyp A₀ C₀ hAC_hyp (shareW d n f v) (shareW_abs_le hf v)
    refine hrow.trans ?_
    refine add_le_add ?_ le_rfl
    have hE_c : ((Slice.outer v h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
      have h1 : ((Slice.outer v h).card : ℝ) ≤ ((primes v).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      have h2 := duo_primes (by omega : 0 < v)
      have h3 : (𝓺 : ℝ) ^ v / (v : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le)
      exact h1.trans (h2.trans h3)
    have hsub : activeA y n v u' a h ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := filter_subset _ _
    have hnat : (activeA y n v u' a h).card ≤ (Slice.outer v h).card * (Slice.marks y u' h).card :=
      (card_le_card hsub).trans_eq (card_product _ _)
    have hcast : ((activeA y n v u' a h).card : ℝ) ≤
        ((Slice.outer v h).card : ℝ) * ((Slice.marks y u' h).card : ℝ) := by exact_mod_cast hnat
    have hpow : (𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
      rw [← pow_add, show v + u' + (n - u' - v) = n by omega]
    by_cases hu0' : u' = 0
    · rw [ite_eq_left hu0']
      have hD0 : ((Slice.marks y u' h).card : ℝ) ≤ 1 := by
        have hsub0 : Slice.marks y u' h ⊆ monics 0 := fun D hD =>
          mem_monics.mpr (hu0' ▸ Slice.marks_monic hD)
        have hc0 : (Slice.marks y u' h).card ≤ 1 := (card_le_card hsub0).trans_eq (by rw [card_monics, pow_zero])
        exact_mod_cast hc0
      have hR0 : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
        refine hcast.trans ((mul_le_mul hE_c hD0 (Nat.cast_nonneg _) (by positivity)).trans_eq (mul_one _))
      have hpow0 : (𝓺 : ℝ) ^ v * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
        rw [← pow_add, show v + (n - u' - v) = n by omega]
      calc
        (2 : ℝ) ^ B * κ ^ B * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
            ≤ (2 : ℝ) ^ B * κ ^ B * ((𝓺 : ℝ) ^ v / (y : ℝ)) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (2 : ℝ) ^ B * κ ^ B * ((𝓺 : ℝ) ^ v * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) := by ring
        _ = (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) := by rw [hpow0]
    · rw [ite_eq_right hu0']
      have hD_c := Slice.marks_size h (by omega : 0 < y) (Nat.pos_of_ne_zero hu0')
      have hR1 : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2 := by
        refine hcast.trans ((mul_le_mul hE_c hD_c (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
        rw [pow_add]; ring
      calc
        (2 : ℝ) ^ B * κ ^ B * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
            ≤ (2 : ℝ) ^ B * κ ^ B * ((𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (2 : ℝ) ^ B * κ ^ B * ((𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by ring
        _ = (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by rw [hpow]
  have hsplit :
      |∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ U_sub.filter (fun u' => u' ≤ v), relaxedCell d y n a h f v u'| ≤
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) +
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_filter_add_sum_filter_not (U_sub.filter fun u' => u' ≤ v)
      (fun u' => n ≤ (v - u') ^ 2), add_comm]
    exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
  have hV_card : ((primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  have hnear_tot :
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hinner : ∀ v ∈ primeDegRange d y n,
        (∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) ≤
        ((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
      intro v hv
      refine (sum_le_sum fun u' hu' => hcell_near v hv u' hu').trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hsub : ((U_sub.filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2) ⊆
          Icc (v - Nat.sqrt n) v := by
        intro u' hu'
        obtain ⟨hu'1, hnf⟩ := mem_filter.mp hu'
        have huv : u' ≤ v := (mem_filter.mp hu'1).2
        have hlt : v - u' ≤ Nat.sqrt n := by
          by_contra hgt
          apply hnf
          have h1 : Nat.sqrt n + 1 ≤ v - u' := by omega
          exact (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left h1 2)
        exact mem_Icc.mpr ⟨by omega, huv⟩
      have hcard : (((U_sub.filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2).card : ℝ) ≤
          (Nat.sqrt n : ℝ) + 1 := by
        have hnat : ((U_sub.filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2).card ≤
            Nat.sqrt n + 1 := by
          refine (card_le_card hsub).trans ?_
          rw [Nat.card_Icc]
          omega
        exact_mod_cast hnat
      have hnn : 0 ≤ (1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (positive_rate 0).le) (by positivity))
          (avoid_positive y h).le) (by positivity)
      exact mul_le_mul_of_nonneg_right hcard hnn
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcoeff : (n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2 ≤
        (ε / 2) * κ ^ 2 := by
      have hsq : (Nat.sqrt n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le n
        have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
          exact_mod_cast hn1
        linarith
      have hrtn : (1 + rate 2 0) * 16 / (ε * κ ^ 4) ≤ Real.sqrt (n : ℝ) := by
        have hr0 := (positive_rate 0).le
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        have hc : ((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2 ≤ (N_near : ℝ) := by
          dsimp only [N_near]
          push_cast
          linarith [Nat.le_ceil (((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2)]
        exact hc.trans (by exact_mod_cast hn_near)
      have hdiv_sq : (n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2 ≤
          4 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by
        have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc
          (n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2
              = ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) / Real.sqrt (n : ℝ) := by
                field_simp
                nlinarith [hrt_sq]
          _ ≤ (4 / κ ^ 2) / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hn2y2 hrt_pos.le
          _ = 4 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by rw [div_div]
      have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc
        (n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2
            ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) * (1 + rate 2 0) / (y : ℝ) ^ 2 := by
              have hr0 := (positive_rate 0).le
              gcongr
        _ = 2 * (1 + rate 2 0) * ((n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2) := by ring
        _ ≤ 2 * (1 + rate 2 0) * (4 / (κ ^ 2 * Real.sqrt (n : ℝ))) := by
              have hr0 := (positive_rate 0).le
              gcongr
        _ = 8 * (1 + rate 2 0) / (κ ^ 2 * Real.sqrt (n : ℝ)) := by ring
        _ ≤ (ε / 2) * κ ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              have hmul := (div_le_iff₀ (by positivity : 0 < ε * κ ^ 4)).mp hrtn
              linarith [show (ε / 2) * κ ^ 2 * (κ ^ 2 * Real.sqrt (n : ℝ)) =
                (Real.sqrt (n : ℝ) * (ε * κ ^ 4)) / 2 by ring]
    have hnn1 : 0 ≤ ((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) :=
      mul_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg
        (add_nonneg zero_le_one (positive_rate 0).le) (by positivity)) (avoid_positive y h).le) (by positivity))
    calc
      ((primeDegRange d y n).card : ℝ) *
          (((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2))
          ≤ (n : ℝ) * (((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hV_card hnn1
      _ = ((n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
      _ ≤ ((ε / 2) * κ ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by positivity) (avoid_positive y h).le)
      _ ≤ ((ε / 2) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have hfar_tot :
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hinner : ∀ v ∈ primeDegRange d y n,
        (∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) ≤
        (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
        (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
      intro v hv
      set S := (U_sub.filter fun u' => u' ≤ v).filter fun u' => n ≤ (v - u') ^ 2
      refine (sum_le_sum fun u' hu' => hcell_far v hv u' hu').trans ?_
      rw [sum_add_distrib]
      have hpart1 :
          (∑ u' ∈ S,
            if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
            else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
          (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
        rw [← sum_filter_add_sum_filter_not S (fun u' => u' = 0)]
        have h0_le :
            (∑ u' ∈ S.filter (fun u' => u' = 0),
              if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
            (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) := by
          have hc0 : (S.filter (fun u' => u' = 0)).card ≤ 1 :=
            card_le_one.mpr fun x hx z hz => (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
          have hsum0 : (∑ u' ∈ S.filter (fun u' => u' = 0),
              if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) =
              ((S.filter (fun u' => u' = 0)).card : ℝ) *
                ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun u' hu' => ite_eq_left (mem_filter.mp hu').2
          rw [hsum0]
          exact mul_le_of_le_one_left (div_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le) hy_pos.le)
            (by exact_mod_cast hc0)
        have hpos_le :
            (∑ u' ∈ S.filter (fun u' => ¬ u' = 0),
              if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
            (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
          have hsub : S.filter (fun u' => ¬ u' = 0) ⊆ Icc 1 n := by
            intro u' hu'
            obtain ⟨hu'S, hne0⟩ := mem_filter.mp hu'
            have hu'r : u' < n + 1 := mem_range.mp (mem_filter.mp (hU_sub (mem_filter.mp (mem_filter.mp hu'S).1).1)).1
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have hc1 : ((S.filter (fun u' => ¬ u' = 0)).card : ℝ) ≤ (n : ℝ) := by
            have hnat : (S.filter (fun u' => ¬ u' = 0)).card ≤ n := (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
            exact_mod_cast hnat
          have hsum1 : (∑ u' ∈ S.filter (fun u' => ¬ u' = 0),
              if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) =
              ((S.filter (fun u' => ¬ u' = 0)).card : ℝ) *
                ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun u' hu' => ite_eq_right (mem_filter.mp hu').2
          rw [hsum1]
          exact mul_le_mul_of_nonneg_right hc1
            (div_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le) (by positivity))
        exact add_le_add h0_le hpos_le
      have hpart2 :
          (∑ _u' ∈ S,
            (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) ≤
          ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
        rw [sum_const, nsmul_eq_mul]
        have hScard : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
          have hsub : S ⊆ range (n + 1) := fun u' hu' =>
            (mem_filter.mp (hU_sub (mem_filter.mp (mem_filter.mp hu').1).1)).1
          exact_mod_cast (card_le_card hsub).trans_eq (card_range (n + 1))
        exact mul_le_mul_of_nonneg_right hScard (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact add_le_add hpart1 hpart2
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hsum_nn : 0 ≤ (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
        (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
      have ha0 := (avoid_positive y h).le
      have hrpow0 : 0 ≤ Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    refine (mul_le_mul_of_nonneg_right hV_card hsum_nn).trans ?_
    have hmain_part :
        (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)) ≤
        (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      have hκ43 : κ ^ 4 ≤ κ ^ 3 := by nlinarith [pow_nonneg hκ0.le 3]
      have hcoef : (2 : ℝ) ^ B * κ ^ B * ((n : ℝ) / (y : ℝ)) +
          (2 : ℝ) ^ B * κ ^ B * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ (ε / 4) * κ ^ 2 := by
        have hbase : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ)) +
            (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ (εs / 4) * κ ^ 2 := by
          have h1 : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ)) ≤ 64 * κ ^ 4 := by
            calc
              (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ))
                  ≤ (2 : ℝ) ^ 5 * κ ^ 5 * (2 / κ) := by gcongr
              _ = 64 * κ ^ 4 := by field_simp; ring
          have h2 : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ 128 * κ ^ 3 := by
            calc
              (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)
                  ≤ (2 : ℝ) ^ 5 * κ ^ 5 * (4 / κ ^ 2) := by gcongr
              _ = 128 * κ ^ 3 := by field_simp; ring
          have h3 : 192 * κ ^ 3 ≤ (εs / 4) * κ ^ 2 := by
            have hk2 : 0 ≤ κ ^ 2 := by positivity
            nlinarith [hκ_ε]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hbase
          (show 0 ≤ (2 : ℝ) ^ T * κ ^ T by positivity)
        have hscale : (2 : ℝ) ^ T * εs = ε₀ := by
          exact mul_div_cancel₀ ε₀ (pow_ne_zero T (by norm_num : (2 : ℝ) ≠ 0))
        refine le_trans ?_ (hmul.trans_eq ?_)
        · apply le_of_eq
          rw [show B = T + 5 from rfl, pow_add, pow_add]
          ring
        · dsimp only [ε]
          rw [show (κ ^ p) ^ 8 = κ ^ T from (pow_mul κ p 8).symm, ← hscale]
          ring
      calc
        (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2))
            = ((2 : ℝ) ^ B * κ ^ B * ((n : ℝ) / (y : ℝ)) +
                (2 : ℝ) ^ B * κ ^ B * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
        _ ≤ ((ε / 4) * κ ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg (by positivity) (avoid_positive y h).le)
        _ ≤ ((ε / 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
    have hexp_part :
        (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))))) ≤
        (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      have hav := avoid_lower_n hy1 hyn h
      have hexp := hN_exp n hn_exp
      have hcoef : ((n : ℝ) + (n : ℝ) ^ 2) *
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
          (ε / 4) * κ ^ 2 * OddGoldbach.avoid y h := by
        have h1 : ((n : ℝ) + (n : ℝ) ^ 2) *
            Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
            (ε / 4) * κ ^ 2 * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)]
          linarith [hexp]
        exact h1.trans (mul_le_mul_of_nonneg_left hav (by positivity))
      calc
        (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))))
            = (𝓺 : ℝ) ^ n * (((n : ℝ) + (n : ℝ) ^ 2) *
                Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by ring
        _ ≤ (𝓺 : ℝ) ^ n * ((ε / 4) * κ ^ 2 * OddGoldbach.avoid y h) :=
              mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ ≤ (𝓺 : ℝ) ^ n * ((ε / 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
    linarith [hmain_part, hexp_part]
  change _ ≤ ε * _ * _ * _
  linarith only [hsplit, hnear_tot, hfar_tot]

set_option maxRecDepth 8192 in
theorem single_row_subset_bound_4128 (d u U ε₀ : ℝ)
    (hd0 : 0 < d) (hu0 : 0 < u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hε₀ : 0 < ε₀) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ U_sub : Finset ℕ, U_sub ⊆ degRange u U n →
    |∑ v ∈ primeDegRange d y n,
      ∑ u' ∈ U_sub.filter (fun u' => u' ≤ v),
        relaxedCell d y n a h f v u'| ≤
      (ε₀ * (κ ^ 516) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h :=
  single_row_subset_bound_power 516 d u U ε₀ hd0 hu0 huU hU h4d hε₀

end SingleRowSubband

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem target_real_subband_bound_power (p : ℕ) (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 < u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ u_l U_r : ℝ, u ≤ u_l → U_r ≤ U →
    |targetRealSum d u_l U_r y n a h f| ≤
      (ε * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd1 : d < 1 := by linarith
  obtain ⟨k_d, hk_d, hdouble⟩ :=
    double_row_subset_bound (p * 8 + 5) (by omega) d u U (ε / 4) hd0 hu0.le huU hU hd2U (by positivity)
  obtain ⟨k_s, hk_s, hsingle⟩ :=
    single_row_subset_bound_power p d u U (ε / 4) hd0 hu0 huU hU h4d (by positivity)
  let k : ℝ := min (min k_d k_s) (1 / 2)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_d : κ < k_d := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_s : κ < k_s := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_half : κ < 1 / 2 := hκk.trans_le (min_le_right _ _)
  obtain ⟨N_d, hN_d⟩ := hdouble κ hκ0 hκ_d
  obtain ⟨N_s, hN_s⟩ := hsingle κ hκ0 hκ_s
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hc_err : 0 < (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4) := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt ((2 : ℝ) ^ Q * 6 / ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 4)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max (max N_d N_s) (max N_y 2), fun n hn => ?_⟩
  have hn_d : N_d ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_s : N_s ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf u_l U_r hul hUr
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
  have hdiff := targetRealSum_sub_relaxed_le (u := u_l) (U := U_r) (by omega : 0 < n) hd0 hd1
    (hUr.trans_lt hU) ha hh0 hh_top hQ_div f hf
  have hsub : degRange u_l U_r n ⊆ degRange u U n := by
    intro u' hu'
    obtain ⟨hr, hl1, hr1⟩ := mem_filter.mp hu'
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mem_filter.mpr ⟨hr, by nlinarith only [hl1, hul, hn0], by nlinarith only [hr1, hUr, hn0]⟩
  have hrel_eq :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, relaxedCell d y n a h f v u') =
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u_l U_r n).filter (fun u' => u' ≤ v),
        relaxedCell d y n a h f v u') +
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u_l U_r n).filter (fun u' => v < u'),
        relaxedCell d y n a h f v u') := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have heq : (degRange u_l U_r n).filter (fun u' => ¬ u' ≤ v) =
        (degRange u_l U_r n).filter (fun u' => v < u') := by
      ext u'
      simp only [mem_filter, not_le]
    rw [← heq, sum_filter_add_sum_filter_not]
  have hd_b := hN_d n hn_d a ha h hh0 hh_top f hf (degRange u_l U_r n) hsub
  have hs_b := hN_s n hn_s a ha h hh0 hh_top f hf (degRange u_l U_r n) hsub
  have hκpow : κ ^ (p * 8 + 5 - 5) = (κ ^ p) ^ 8 := by rw [Nat.add_sub_cancel, pow_mul]
  rw [hκpow] at hd_b
  have hrel :
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, relaxedCell d y n a h f v u'| ≤
      ((ε / 2) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    rw [hrel_eq]
    refine (abs_add_le _ _).trans ((add_le_add hs_b hd_b).trans_eq ?_)
    ring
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
    have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith
    have h2 : (2 : ℝ) ^ Q * 6 ≤ ((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)) := by
      have hc := (div_lt_iff₀ hc_err).mp hC_err
      rw [Nat.cast_add, Nat.cast_one]
      have hge : (C_err : ℝ) ≤ (C_err : ℝ) + 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hge hc_err.le
      linarith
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
  have htri : |targetRealSum d u_l U_r y n a h f| ≤
      |targetRealSum d u_l U_r y n a h f -
        ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, relaxedCell d y n a h f v u'| +
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, relaxedCell d y n a h f v u'| := by
    have h1 := abs_sub_le (targetRealSum d u_l U_r y n a h f)
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u_l U_r n, relaxedCell d y n a h f v u') 0
    simpa only [sub_zero] using h1
  dsimp only [y] at htri hdiff hdiff_le hrel ⊢
  linarith only [htri, hdiff, hdiff_le, hrel]

set_option maxRecDepth 8192 in
theorem target_real_subband_bound_4128 (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 < u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ u_l U_r : ℝ, u ≤ u_l → U_r ≤ U →
    |targetRealSum d u_l U_r y n a h f| ≤
      (ε * (κ ^ 516) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h :=
  target_real_subband_bound_power 516 d u U ε hd0 hu0 huU hU h4d hd2U hε

end

end BoxWeightSubband

end DoubleRowSubband
