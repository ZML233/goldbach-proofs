import Conjectures.Goldbach.DswCartierPelletOddRows.ScaleClosure
import Conjectures.Goldbach.DswCubicCartierWideRows.Part07
import Conjectures.Goldbach.DswCubicCartierWideRows.Part06
import Conjectures.Goldbach.FfsumOdd.GateRatios
import Conjectures.Goldbach.FfsumOdd.Inserted
import Conjectures.Goldbach.FfsumOdd.DirectionMean
import Conjectures.Goldbach.FfsumOdd.Supply

section
/- FirstRegion179 -/
/- Adapted from the published DswCartierPelletOddRows.ScaleClosure,
   CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
   Retain only the first region, using fixed explicit constants.
   This path does not call Wide.range_data. -/
section

open OddCarrier Polynomial Finset
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswCartierPellet

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

set_option maxHeartbeats 2000000 in
theorem first_region :
    ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L → ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ dswV n →
    ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
    let m := n - u - v
    ((𝓹 : ℝ) - 1) * (v - u : ℕ) + δ * n ≤ (m : ℝ) →
    ∀ R : Finset (Poly × Poly),
    (∀ r ∈ R, r.1 ∈ dswM v ∧ r.2 ∈ dswM u ∧ dswRough y (r.1 * r.2) ∧ IsCoprime (r.1 * r.2) h) →
    ∀ A₀ C₀ : Poly × Poly → Poly,
    (∀ r ∈ R, A₀ r ∈ dswM (n - v) ∧ C₀ r ∈ dswM (n - u) ∧
      r.2 * C₀ r = Polynomial.C a * r.1 * A₀ r + h) →
    ∀ b : Poly → Poly → ℂ, (∀ A J, ‖b A J‖ ≤ 1) →
    ∀ χ : Poly × Poly → Poly → ℂ,
    (∀ r ∈ R, (∀ x ∈ dswV m, ‖χ r x‖ = 1) ∧
      ∀ x ∈ dswV m, ∀ z ∈ dswV m, χ r (x + z) = χ r x * χ r z) →
    (∑ r ∈ R, ‖∑ x ∈ dswV m,
      let A := A₀ r + r.2 * x
      let C := C₀ r + Polynomial.C a * r.1 * x
      if dswRough y (A * C) then b A r.2 * dswMu C * χ r x else 0‖) / (𝓺 : ℝ) ^ n ≤
      (2 : ℝ) ^ L * κ ^ L * R.card * dswDensity y h / (𝓺 : ℝ) ^ (u + v) +
      Real.rpow (𝓺 : ℝ) (-((1/20:ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
  intro δ hδ L _
  let A_coarse : ℕ := max 1 ⌈(20000 * (𝓹 : ℝ)) / δ⌉₊
  have hA : 0 < A_coarse := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hA_δ : 20000 * (𝓹 : ℝ) ≤ δ * (A_coarse : ℝ) := by
    have hceil : (20000 * (𝓹 : ℝ)) / δ ≤ (A_coarse : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rwa [div_le_iff₀ hδ, mul_comm (A_coarse : ℝ) δ] at hceil
  let K_cost : ℕ := 16 * A_coarse
  have hK : 0 < K_cost := by unfold K_cost; positivity
  let C_price : ℕ := Cost.marginalPrice K_cost
  obtain ⟨Q_rate, hQ_rate⟩ := Filter.eventually_atTop.mp (rate_enough C_price L hA)
  let Q_min : ℕ := max 3 (max (K_cost * (Cost.baseLength K_cost + 1)) Q_rate)
  refine ⟨1 / ((Q_min + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro κ hκ0 hκk
  set Q : ℕ := ⌊1 / κ⌋₊
  have hQ_ge : Q_min ≤ Q := by
    have hlt : ((Q_min + 1 : ℕ) : ℝ) < 1 / κ := by
      rw [lt_div_iff₀ hκ0]
      have hk' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((Q_min + 1 : ℕ) : ℝ))).mp hκk
      linarith
    exact (Nat.le_succ Q_min).trans (Nat.le_floor hlt.le)
  have hQ3 : 3 ≤ Q := (le_max_left 3 _).trans hQ_ge
  have hQ_rate_le : Q_rate ≤ Q :=
    ((le_max_right _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hQ_kbase : Cost.baseLength K_cost + 1 ≤ Q / K_cost := by
    rw [Nat.le_div_iff_mul_le hK, mul_comm]
    exact ((le_max_left _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hk0 : 1 ≤ Q / (16 * A_coarse) := by
    change 1 ≤ Q / K_cost
    omega
  have hk1 : Cost.baseLength (16 * A_coarse) ≤ Q / (16 * A_coarse) := by
    change Cost.baseLength K_cost ≤ Q / K_cost
    omega
  have hQ_inv_le : 1 / (Q : ℝ) ^ L ≤ (2 : ℝ) ^ L * κ ^ L := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
    have h2 : 1 / κ ≤ 2 * (Q : ℝ) := by linarith
    have h3 : 1 / (Q : ℝ) ≤ 2 * κ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Q)]
      have h2' := (div_le_iff₀ hκ0).mp h2
      linarith
    calc
      1 / (Q : ℝ) ^ L = (1 / (Q : ℝ)) ^ L := (one_div_pow (Q : ℝ) L).symm
      _ ≤ (2 * κ) ^ L := pow_le_pow_left₀ (by positivity) h3 L
      _ = (2 : ℝ) ^ L * κ ^ L := mul_pow 2 κ L
  have h_rate_Q : factorCap C_price Q * (rate 2 (Q / (16 * A_coarse)) + rate 2 (Q / (16 * A_coarse))) ≤
      (2 : ℝ) ^ L * κ ^ L :=
    (hQ_rate Q hQ_rate_le).trans hQ_inv_le
  obtain ⟨j, hj⟩ := exists_flat (4 * A_coarse + 3) (rankFactor A_coarse) (Q / K_cost)
    (by unfold rankFactor; positivity) (positive_rate (Q / K_cost))
  let M_inv : ℕ := max ⌈1 / δ⌉₊ ⌈1 / κ⌉₊ + 1
  have h_ev : ∀ᶠ n : ℕ in atTop,
      FlexScale n A_coarse Q (fourth n) (Q / (16 * A_coarse))
        (⌊κ * (n : ℝ)⌋₊ / 5000) ⌊κ * (n : ℝ)⌋₊ (n / A_coarse) (16 * A_coarse) j ∧
      160000 * Q ≤ ⌊κ * (n : ℝ)⌋₊ / 5000 ∧
      (∀ {p_mult q_modes : ℝ} {f v s r h m T t y n_crit U M_cut : ℕ},
        0 ≤ p_mult → p_mult ≤ factorCap C_price Q → 0 ≤ q_modes →
        q_modes ≤ (𝓺 : ℝ) ^ Pick.width j →
        fourth n ≤ U → fourth n ≤ M_cut →
        f ≤ 8 * n → v ≤ 8 * n → s ≤ 8 * n → r ≤ 8 * n → h ≤ 8 * n → m ≤ 8 * n →
        T ≤ 8 * n → t ≤ 8 * n → y ≤ 8 * n → n_crit ≤ 8 * n →
        residueCost f v s r h m T t (fourth n) y n_crit p_mult q_modes +
          1 / (𝓺 : ℝ) ^ (14 * U) + (n : ℝ) / (𝓺 : ℝ) ^ M_cut ≤
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) ∧
      M_inv * (fourth n) ^ 2 ≤ n := by
    have ht : Tendsto (fun n : ℕ => ⌊κ * (n : ℝ)⌋₊ / 5000) atTop atTop :=
      (div_to_top 5000 (by decide)).comp (tendsto_floor_mul_atTop hκ0)
    filter_upwards [
      flex_scales hA hκ0 hQ3 hk0 hk1 j,
      ht.eventually (eventually_ge_atTop (160000 * Q)),
      exp_error_eventually (factorCap C_price Q) ((𝓺 : ℝ) ^ Pick.width j)
        (factor_nonneg _ _) (by positivity),
      fourth_small M_inv] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨p_scale, hQ_wide, h_err, h_min_inv⟩ := hN n hn
  intro y a ha h hh0 hh_top u v huv h2v hsep m hbranch R hR A₀ C₀ hAC b hb χ hχ
  rw [dswV_eq_vectors] at hh_top
  have hh_deg : h.natDegree ≤ n := h_natDegree_le hh_top
  have h_coarse_δ : 10000 * ((𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ)) ≤ δ * (n : ℝ) := by
    have hdiv : (A_coarse : ℝ) * ((n / A_coarse : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n A_coarse
    have hmul := mul_le_mul_of_nonneg_right hA_δ (Nat.cast_nonneg (n / A_coarse))
    nlinarith
  have h_coarse_30 : 30 * ((𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ)) ≤ δ * (n : ℝ) := by
    have hp0 : (0 : ℝ) ≤ (𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ) := by positivity
    linarith
  have hp_ge : (1 : ℝ) ≤ (𝓹 : ℝ) := by exact_mod_cast char_pos
  have hδn_le_m : δ * (n : ℝ) ≤ (m : ℝ) :=
    le_trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp_ge)
      (Nat.cast_nonneg _))) hbranch
  have first_space : (𝓹 - 1) * (v - u) + 30 * (𝓹 * (n / A_coarse)) ≤ m := by
    have hi : (𝓹 : ℝ) - 1 = ((𝓹 - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub char_pos, Nat.cast_one]
    rw [hi] at hbranch
    exact_mod_cast (add_le_add_right h_coarse_30 (((𝓹 - 1 : ℕ) : ℝ) * (v - u : ℕ))).trans hbranch
  have h_fourth_cut : fourth n ≤ min m (y + 1) := by
    have hb1 : 1 ≤ fourth n := p_scale.start
    have hfn_le : M_inv * fourth n ≤ n := by
      have hsq : fourth n ≤ (fourth n) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      exact (Nat.mul_le_mul_left M_inv hsq).trans h_min_inv
    have hfn_real : (M_inv : ℝ) * (fourth n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfn_le
    have hM_δ : (1 : ℝ) ≤ δ * (M_inv : ℝ) := by
      have hc : 1 / δ ≤ (M_inv : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ _)))
      rw [div_le_iff₀ hδ, mul_comm] at hc
      exact hc
    have hM_κ : (1 : ℝ) ≤ κ * (M_inv : ℝ) := by
      have hc : 1 / κ ≤ (M_inv : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (Nat.le_succ _)))
      rw [div_le_iff₀ hκ0, mul_comm] at hc
      exact hc
    have hfm : fourth n ≤ m := by
      have hr : (fourth n : ℝ) ≤ (m : ℝ) := by
        calc
          (fourth n : ℝ) ≤ (δ * (M_inv : ℝ)) * (fourth n : ℝ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) hM_δ
          _ = δ * ((M_inv : ℝ) * (fourth n : ℝ)) := by ring
          _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hfn_real hδ.le
          _ ≤ (m : ℝ) := hδn_le_m
      exact_mod_cast hr
    have hfy : fourth n ≤ y + 1 := by
      have hy1 : κ * (n : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by
        have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one (κ * (n : ℝ))
        push_cast
        linarith
      have hr : (fourth n : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by
        calc
          (fourth n : ℝ) ≤ (κ * (M_inv : ℝ)) * (fourth n : ℝ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) hM_κ
          _ = κ * ((M_inv : ℝ) * (fourth n : ℝ)) := by ring
          _ ≤ κ * (n : ℝ) := mul_le_mul_of_nonneg_left hfn_real hκ0.le
          _ ≤ ((y + 1 : ℕ) : ℝ) := hy1
      exact_mod_cast hr
    exact le_min hfm hfy
  have hsqrt_sep : u + Nat.sqrt n ≤ v := by
    have hsq : Nat.sqrt n ≤ v - u := by
      by_contra hlt
      have hs := Nat.sqrt_le n
      nlinarith
    omega
  have g_area : RowArea n u v m (u + m) (n - u) h.natDegree :=
    ⟨hh_deg, by omega, by omega, le_rfl, Nat.le_succ _, by omega, by omega, hsqrt_sep⟩
  have hex_params : ∃ (z : ℕ) (D₀ : Fin z → ℕ),
      ∃ params : RowParameters D₀ u v m (n - u) y h.natDegree,
        params.scale ≤ (2 : ℝ) ^ L * κ ^ L ∧
        params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
          (n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1)) ≤
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
    have hr := first_space
    · have g_reg : Region n A_coarse u v m (u + m) (n - u) h.natDegree :=
        ⟨g_area.target, g_area.exterior, g_area.free, g_area.left, g_area.left',
          g_area.right, g_area.right', g_area.separated, hr⟩
      obtain ⟨s, c_len, d, n_crit, w⟩ := choose_lengths g_reg p_scale.coarse p_scale.positive
      obtain ⟨z, D₀, hd, q⟩ := p_scale.choose_slots g_area w
      have hRare := q.rare_total
        (by have := p_scale.sparse; have := p_scale.cutoff; have := w.offset; omega)
        (fixedMod_monic j) rfl (fun _ he hk hr' => p_scale.supplies g_area w he hk hr')
      let params := FlexScale.params hd q hj p_scale g_area w hRare
      have hM : params.multiplier ≤ factorCap C_price Q := p_scale.cap w
      refine ⟨z, D₀, params, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right hM
          (add_nonneg (positive_rate _).le (positive_rate _).le)).trans h_rate_Q
      · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := p_scale.maximums g_area w
        have hy_max := p_scale.ymax
        exact h_err params.multiplier_nonneg hM (Nat.cast_nonneg _)
          (p_scale.power_bound w) p_scale.height h_fourth_cut
          (by omega) (by omega) h₃ h₄ h₀ (by omega) h₁ h₂ (by omega) w.max
  obtain ⟨z, D₀, params, h_scale_le, h_err_le⟩ := hex_params
  have h_valid : ∀ r ∈ R,
      GenValid r.1 r.2 h (C (-a) * A₀ r) (C₀ r) u v m (n - u) y := by
    intro r hr_mem
    obtain ⟨hr1, hr2, hrough_r, hcop_r⟩ := hR r hr_mem
    obtain ⟨hA0, hC0, heq_r⟩ := hAC r hr_mem
    rw [dswM_eq_monics, mem_monics] at hr1 hr2 hA0 hC0
    rw [dswRough_iff, squarefree_mul_iff] at hrough_r
    obtain ⟨⟨hrel_EJ, hsqE, hsqJ⟩, hrough_EJ⟩ := hrough_r
    have hrE : OddGoldbach.rough y r.1 :=
      fun P hP hd => hrough_EJ P hP (dvd_mul_of_dvd_left hd r.2)
    have hrJ : OddGoldbach.rough y r.2 :=
      fun P hP hd => hrough_EJ P hP (dvd_mul_of_dvd_right hd r.1)
    obtain ⟨hcopE, hcopJ⟩ := IsCoprime.mul_left_iff.mp hcop_r
    have hum : n - v = u + m := by omega
    rw [hum] at hA0
    refine ⟨hr1, hr2, scaled_monic_mem_vectors_succ (-a) hA0, hC0, ?_,
      hsqE, hsqJ, hrE, hrJ, hcopE, hcopJ, hrel_EJ.isCoprime⟩
    rw [C_neg]
    linear_combination heq_r
  have h_row_bound : ∀ r : Poly × Poly, ∃ ξ_r : Frequency,
      r ∈ R →
      ‖∑ x ∈ vectors m,
        let A := A₀ r + r.2 * x
        let C_val := C₀ r + C a * r.1 * x
        if dswRough y (A * C_val) then b A r.2 * dswMu C_val * χ r x else 0‖ ≤
      realRow r.1 r.2 h (C (-a) * A₀ r) (C₀ r) m y (weightOf a b r.2) ξ_r +
        (n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1)) := by
    intro r
    by_cases hr_mem : r ∈ R
    · have hv_r := h_valid r hr_mem
      have heq_r := (hAC r hr_mem).2.2
      obtain ⟨hχ1, hχ2⟩ := hχ r hr_mem
      rw [dswV_eq_vectors] at hχ1 hχ2
      obtain ⟨ξ_r, hξ_r⟩ := row_sum_le_realRow ha hh0 hh_deg hv_r.left hv_r.right
        hv_r.re hv_r.rj hv_r.invJ hv_r.second g_area.right heq_r b hb (χ r) hχ1 hχ2
      exact ⟨ξ_r, fun _ => hξ_r⟩
    · exact ⟨0, fun hm_abs => (hr_mem hm_abs).elim⟩
  choose ξ hξ using h_row_bound
  rw [dswV_eq_vectors, dswDensity_eq_avoid]
  have hsum_rows : (∑ r ∈ R, ‖∑ x ∈ vectors m,
      let A := A₀ r + r.2 * x
      let C_val := C₀ r + C a * r.1 * x
      if dswRough y (A * C_val) then b A r.2 * dswMu C_val * χ r x else 0‖) ≤
      (∑ r ∈ R, onPair h (fun r => C (-a) * A₀ r) C₀ m y (weightOf a b) ξ r) +
        (R.card : ℝ) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) := by
    refine (sum_le_sum fun r hr_mem => hξ r hr_mem).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    rfl
  have h_est := gen_estimate params g_area.right h_scale_le (le_refl _)
    hh0 rfl h_valid (fun J X => weightOf_norm_le a b hb J X) ξ
  have hR_card : (R.card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u) := by
    have hsub := genValid_grid h_valid
    have hnat : R.card ≤ 𝓺 ^ (v + u) := by
      refine (card_le_card hsub).trans_eq ?_
      rw [card_product, card_monics, card_monics, ← pow_add]
    exact_mod_cast hnat
  have h_nc_err : (R.card : ℝ) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) ≤
      (𝓺 : ℝ) ^ n * ((n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1))) := by
    have h_mvu : v + u + (m - min m (y + 1)) + min m (y + 1) = n := by
      have hmin : min m (y + 1) ≤ m := min_le_left _ _
      omega
    have h1 : (R.card : ℝ) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) ≤
        (𝓺 : ℝ) ^ (v + u) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) :=
      mul_le_mul_of_nonneg_right hR_card (by positivity)
    refine h1.trans_eq ?_
    have hpow : (𝓺 : ℝ) ^ (v + u) * (𝓺 : ℝ) ^ (m - min m (y + 1)) *
        (𝓺 : ℝ) ^ (min m (y + 1)) = (𝓺 : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, h_mvu]
    have hq_ne : ((𝓺 : ℝ) ^ (min m (y + 1))) ≠ 0 := by positivity
    apply mul_right_cancel₀ hq_ne
    calc
      (𝓺 : ℝ) ^ (v + u) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) * (𝓺 : ℝ) ^ (min m (y + 1))
          = (n : ℝ) * ((𝓺 : ℝ) ^ (v + u) * (𝓺 : ℝ) ^ (m - min m (y + 1)) * (𝓺 : ℝ) ^ (min m (y + 1))) := by ring
      _ = (n : ℝ) * (𝓺 : ℝ) ^ n := by rw [hpow]
      _ = (𝓺 : ℝ) ^ n * ((n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1)) * (𝓺 : ℝ) ^ (min m (y + 1))) := by
          rw [div_mul_cancel₀ _ hq_ne]
          ring
      _ = (𝓺 : ℝ) ^ n * ((n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1))) * (𝓺 : ℝ) ^ (min m (y + 1)) := by ring
  have h_mvu_n : m + v + u = n := by omega
  rw [h_mvu_n] at h_est
  have h_total_num : (∑ r ∈ R, ‖∑ x ∈ vectors m,
      let A := A₀ r + r.2 * x
      let C_val := C₀ r + C a * r.1 * x
      if dswRough y (A * C_val) then b A r.2 * dswMu C_val * χ r x else 0‖) ≤
      (R.card : ℝ) * ((𝓺 : ℝ) ^ m * avoid y h * ((2 : ℝ) ^ L * κ ^ L)) +
      (𝓺 : ℝ) ^ n * (params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
        (n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1))) := by
    linarith [hsum_rows, h_est, h_nc_err]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (𝓺 : ℝ) ^ n)]
  refine h_total_num.trans ?_
  have h_main_eq : (2 : ℝ) ^ L * κ ^ L * (R.card : ℝ) * avoid y h /
      (𝓺 : ℝ) ^ (u + v) * (𝓺 : ℝ) ^ n =
      (R.card : ℝ) * ((𝓺 : ℝ) ^ m * avoid y h * ((2 : ℝ) ^ L * κ ^ L)) := by
    have hqn : (𝓺 : ℝ) ^ n = (𝓺 : ℝ) ^ (u + v) * (𝓺 : ℝ) ^ m := by
      rw [← pow_add, show u + v + m = n by omega]
    have hquv : ((𝓺 : ℝ) ^ (u + v)) ≠ 0 := by positivity
    rw [hqn, ← mul_assoc _ ((𝓺 : ℝ) ^ (u + v)), div_mul_cancel₀ _ hquv]
    ring
  have h_err_mul : (𝓺 : ℝ) ^ n * (params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
      (n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1))) ≤
      Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) * (𝓺 : ℝ) ^ n := by
    rw [mul_comm ((𝓺 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_right h_err_le (by positivity)
  rw [add_mul, h_main_eq]
  linarith [h_err_mul]

end
end DswCartierPellet

end
end

section
/- Bridge180 -/
open OddCarrier Polynomial Finset
open scoped Classical
namespace CubicRows
noncomputable section

theorem first_space {p u v m n a : ℕ} {δ : ℝ} (hp : 1 ≤ p)
    (h₁ : 30*((p:ℝ)*(a:ℝ)) ≤ δ*n)
    (h₂ : ((p:ℝ)-1)*((v-u:ℕ):ℝ)+δ*n ≤ (m:ℝ)) :
    (p-1)*(v-u)+30*(p*a) ≤ m := by
  have hi : (p:ℝ)-1 = ((p-1:ℕ):ℝ) := by rw [Nat.cast_sub hp,Nat.cast_one]
  rw [hi] at h₂
  exact_mod_cast (add_le_add_right h₁ (((p-1:ℕ):ℝ)*(v-u:ℕ))).trans h₂


abbrev cubicData (K : Type) [field : Field K] [ft : Fintype K] [CharP K 3] :
    OddCarrier.Data 3 where
  K := K
  field := field
  ft := ft
  odd := by
    obtain ⟨d, _, hd⟩ := FiniteField.card K 3
    rw [hd]
    exact (by decide : Odd 3).pow
  characteristic := ringChar.eq K 3

open DswCartierPellet OddGoldbach

theorem short_rows
    (K : Type) [Field K] [Fintype K] [CharP K 3] : narrowReady K := by
  let ctx : OddCarrier.Data 3 := cubicData K
  intro δ hd L hl
  obtain ⟨k,hk,h⟩ := DswCartierPellet.first_region (ctx:=ctx) δ hd L hl
  refine ⟨k,hk,?_⟩
  intro κ hp hk'
  obtain ⟨N,hN⟩ := h κ hp hk'
  refine ⟨N,?_⟩
  intro n hn u v hu hv hs hr
  unfold rowClaim
  intro m y c hc F hf ht R A C₀ hrow b hb χ hχ
  have hd' : ((𝓹:ℝ)-1)*((v-u:ℕ):ℝ)+δ*n ≤ (m:ℝ) := by
    rw [show 𝓹 = 3 from ctx.characteristic]
    norm_num
    exact hr
  have h₁ : ∀ z ∈ R, z.1 ∈ dswM v ∧ z.2 ∈ dswM u ∧
      dswRough y (z.1*z.2) ∧ IsCoprime (z.1*z.2) F := by
    intro z hz
    have H := hrow z hz
    exact ⟨H.first,H.second,H.small,H.unit⟩
  have h₂ : ∀ z ∈ R, A z ∈ dswM (n-v) ∧ C₀ z ∈ dswM (n-u) ∧
      z.2*C₀ z = C c*z.1*A z + F := by
    intro z hz
    have H := hrow z hz
    rw [show n-v=u+m by omega,show n-u=v+m by omega]
    exact ⟨H.left,H.right,H.solve⟩
  have h₃ := hN n hn c hc F hf ht u v hu hv hs hd' R h₁ A C₀ h₂ b hb χ hχ
  have hsum : (∑ r ∈ R, ‖∑ x ∈ dswV m,
      let a := A r + r.2*x
      let t := C₀ r + Polynomial.C c*r.1*x
      if dswRough y (a*t) then b a r.2 * dswMu t * χ r x else 0‖) =
      ∑ r ∈ R, ‖frozenRow m y c r.1 r.2 (A r) (C₀ r) b (χ r)‖ := by
    refine Finset.sum_congr rfl fun r _ => congrArg norm ?_
    unfold frozenRow
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    by_cases hx : dswRough y ((A r+r.2*x)*(C₀ r+Polynomial.C c*r.1*x))
    · have hc : clean y ((A r+r.2*x)*(C₀ r+Polynomial.C c*r.1*x)) := hx
      rw [ite_eq_left hx,ite_eq_left hc]
      rfl
    · have hc : ¬clean y ((A r+r.2*x)*(C₀ r+Polynomial.C c*r.1*x)) := hx
      rw [ite_eq_right hx,ite_eq_right hc]
  rw [←hsum]
  exact h₃

end
end CubicRows

namespace CubicRows
theorem transfer_estimates (h : ∀ [_ctx : OddCarrier.Data 3], analytic 𝓚)
    (K : Type) [Field K] [Fintype K] [CharP K 3] : analytic K := by
  let ctx := cubicData K
  exact h (_ctx:=ctx)
end CubicRows
end

section
/- Official178 -/
open OddCarrier OddGoldbach OddGoldbach.Critical Polynomial Finset
open scoped Classical
namespace CubicRows
noncomputable section
variable [ctx : OddCarrier.Data 3]
  {B P Y Z z M x : Poly} {w d l b y L n : ℕ}

theorem char_three : 𝓹 = 3 := ctx.characteristic

theorem boxes_eq (w : ℕ) : V 𝓚 w = vectors w := by
  ext x
  rw [memV,mem_vectors]

theorem small_eq (y : ℕ) : smallPrimes 𝓚 y = primeSet y := by
  ext p
  rw [small_mem,mem_primeSet]

theorem sieve_rough (h : sift y B) : rough y B := by
  intro p hp
  rw [← small_eq] at hp
  exact h p (mem_filter.mp hp).1 (mem_filter.mp hp).2

theorem shape_line (h : Shape B P Y Z w d l) : SmoothLine B P Y Z w d l := by
  refine ⟨h.base,h.mult,h.num,h.sqBase,h.sqMult,h.disjoint,h.coprime,h.separate,
    h.critical,h.nz,h.smooth,h.budget,?_⟩
  rw [char_three]
  exact h.room

theorem mob_eq {X : Poly} (hx : X ≠ 0) : signMob X = (OddGoldbach.μ X : ℂ) := by
  by_cases h : Squarefree X
  · simp [signMob,signRaw,h,OddGoldbach.μ,(UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hx).mp h]
  · simp [signMob,h,OddGoldbach.μ,(UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hx).not.mp h]

theorem sign_eq (h : Shape B P Y Z w d l) (hz : z ∈ V 𝓚 w)
    (hn : M.natDegree+n ≤ w) (hx : x ∈ V 𝓚 n) :
    plainSign B P Y (z+M*x) = rowSign (B*P^(𝓹-1)) Y z M x := by
  have ht : (z+M*x).degree < w := by
    apply (degree_add_le _ _).trans_lt
    refine max_lt (V_small hz) ?_
    by_cases he : x = 0
    · simp [he]
    have h₁ := V_small hx
    rw [degree_eq_natDegree he] at h₁
    have h₂ : x.natDegree < n := by exact_mod_cast h₁
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (natDegree_mul_le.trans_lt (by omega : M.natDegree+x.natDegree < w)))
  have hne : Y - B*P^2*(z+M*x)^3 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hu : z+M*x ≠ 0 := by
      intro hh
      exact h.num.ne_zero (by simpa [hh] using he)
    rw [degree_eq_natDegree hu] at ht
    have hv : (z+M*x).natDegree < w := by exact_mod_cast ht
    have hh := congrArg natDegree he
    rw [natDegree_mul (h.base.mul (h.mult.pow 2)).ne_zero (pow_ne_zero _ hu),natDegree_pow] at hh
    have := h.room
    omega
  unfold plainSign rowSign
  rw [char_three]
  exact mob_eq hne

theorem screen_eq (y L : ℕ) (w : Finset Poly → ℝ) (F X : Poly) :
    screenWeight y L w F X = testWeight y L w (fun _ => True) (fun _ => True) F X := by
  simp [screenWeight,screenSets,small_eq,testWeight]

theorem bridge_pellet  (w d l b : ℕ) :
    PelletInput additive w d l b := by
  intro B B' P Y Y' Z Z' h h' z hz M hm n hn hd hw q hq hi hdv hsq hunit hsep hb f
  have ht := SmoothLine.cancel (shape_line h) (shape_line h') (boxes_eq w ▸ hz) hm hn hd hw
    ((OddGoldbach.mem_factors h.nz).mpr ⟨hq,hi,hdv⟩) hsq hunit hsep hb f
  rw [← boxes_eq] at ht
  apply le_trans _ ht
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [sign_eq h hz hn hx,sign_eq h' hz hn hx]
  rfl

theorem bridge_dual  (hy : 1 ≤ y) (hc : 2*L ≤ w)
    {coeff : Finset Poly → ℝ} (hw : ∀ T, |coeff T| ≤ 1) (F : Poly) :
    doubleScreen F (screenWeight y L coeff F) y w (2*L) (screenCost y) := by
  intro E E' X U he he' f β hβ hf
  have hcl : ClassBound w (2*L) f β := by
    unfold ClassBound
    simp_rw [← boxes_eq]
    exact hf
  have ht := ClassBound.screens hcl hβ hy hc (sieve_rough he) (sieve_rough he') hw
    (fun _ => True) (fun _ => True) F X X
  rw [← boxes_eq,char_three,mul_assoc] at ht
  simp only [gateWeight,screen_swap,screen_eq]
  exact ht

end
end CubicRows
end

section
/- OfficialScreen178 -/
open OddCarrier OddGoldbach OddGoldbach.Critical Polynomial Finset
open SuperPolyChar2.Part52JointBinBound
open scoped Classical
namespace CubicRows
noncomputable section
variable [ctx : OddCarrier.Data 3] {y k m : ℕ}

theorem rough_sieve {B : Poly} (h : rough y B) : sift y B := by
  intro p hp hi
  apply h p
  rw [←small_eq]
  exact mem_filter.mpr ⟨hp,hi⟩

theorem direct_pass (y : ℕ) (F X : Poly) : direct y F X = Trunc.pass y F X := by
  have he (P : Poly) : sift y P ↔ rough y P := ⟨sieve_rough,rough_sieve⟩
  simp only [direct,Trunc.pass,he]

theorem density_avoid (y : ℕ) (F : Poly) :
    (∏ p ∈ (upTo 𝓚 y).filter Irreducible,
      (1 - (if p ∣ F then 1 else 2 : ℝ) / (Fintype.card 𝓚:ℝ)^p.natDegree)) = OddGoldbach.avoid y F := by
  rw [←show smallPrimes 𝓚 y = (upTo 𝓚 y).filter Irreducible from rfl,small_eq]
  rfl

theorem bridge_screen (F : Poly) (coeff : ℕ → ℕ → Finset Poly → ℝ)
    (he : ∀ A B : Poly, rough y B →
      (∑ x ∈ vectors m, |testWeight y (3+4*(k+2)*y) (coeff y k) (fun _ => True)
        (fun _ => True) F (A+B*x) - Trunc.pass y F (A+B*x)|) ≤ (𝓺:ℝ)^m * OddGoldbach.avoid y F * rate 2 k) :
    ScreenBound y m F (screenWeight y (3+4*(k+2)*y) (coeff y k) F) (OddGoldbach.avoid y F * rate 2 k) := by
  intro A B hb
  rw [boxes_eq,←mul_assoc]
  simp_rw [screen_eq,direct_pass]
  exact he A B (sieve_rough hb)


end
end CubicRows
end

section
/- OfficialRank178 -/
open OddCarrier OddGoldbach OddGoldbach.Critical Polynomial Finset
open scoped Classical
namespace CubicRows
noncomputable section
variable [ctx : OddCarrier.Data 3] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sift_set_eq (m y : ℕ) (F A B : Poly) : sieveSet m y F A B = sifted m y F A B := by
  have he (P : Poly) : sift y P ↔ rough y P := ⟨sieve_rough,rough_sieve⟩
  simp only [sieveSet,sifted,he,boxes_eq]

theorem primes_equal (s : ℕ) : primes 𝓚 s = OddGoldbach.primes s := by
  ext P
  rw [prime_mem,mem_primes]

theorem slots_equal (D : ι → ℕ) : allSlots 𝓚 D = slots D := by
  ext x
  simp only [allSlots,Fintype.mem_piFinset,prime_mem,mem_slots]

theorem directions_equal (s : ℕ) (D : ι → ℕ) :
    primes 𝓚 s ×ˢ allSlots 𝓚 D = directions s D := by
  rw [primes_equal,slots_equal,directions]

theorem live_equal (s w : ℕ) (D : ι → ℕ) (f : Frequency) :
    fullLive s w D f = live (directions s D) direction w f := by
  ext a
  simp only [fullLive,directions_equal,live,mem_filter,compatible,direction,slotProduct,
    char_three,boxes_eq]

theorem rank_equal (w l : ℕ) (f : Frequency) :
    probe (dualScan w f) 1 l = probeRank f 1 l w := by
  have he : onBox (dualScan w f) 1 l = OddGoldbach.Critical.probe f 1 l w := by
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro t
    change f (1*z.val*expand 𝓚 3 t.val) = f (1*z.val*expand 𝓚 𝓹 t.val)
    rw [char_three]
  rw [probe,probeRank,he]

theorem modes_equal (m : ℕ) : modeSet 𝓚 m = modes m := by
  ext f
  simp only [modeSet,modes,mem_image,mem_univ,true_and]
  rfl

theorem synth_equal (T : Finset Frequency) (g : Frequency → ℂ) (x : Poly) :
    synth T (tone additive) g x = wave T g x := rfl

open SuperPolyChar2.Part52JointBinBound

theorem official_size {m y l c k : ℕ} (h : Room m y l c k) (F A B : Poly) (hb : sift y B) :
    ((sieveSet m y F A B).card:ℝ) ≤ (𝓺:ℝ)^m * OddGoldbach.avoid y F * (1+rate 2 k) := by
  rw [sift_set_eq]
  exact h.card_le F A (sieve_rough hb)

theorem official_energy {m y l c k j : ℕ} (h : Room m y l c k)
    (F A B : Poly) (hb : sift y B)
    (T : Finset Frequency) (ht : T ⊆ modeSet 𝓚 m)
    (hr : ∀ f ∈ T, probe (dualScan c f) 1 l ≤ j) (g : Frequency → ℂ) :
    ∑ x ∈ sieveSet m y F A B, ‖synth T (tone additive) g x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖g f‖^2) *
      (OddGoldbach.avoid y F * (2*(j:ℝ)+1)^2 * sieveFactor k) := by
  rw [modes_equal] at ht
  simp_rw [rank_equal] at hr
  rw [sift_set_eq]
  exact band_energy h F A (sieve_rough hb) ht hr g

theorem official_directions {s c a b r : ℕ} {D : ι → ℕ} (hd : ∑ i, D i = r)
    (h : DirectionSize s c a b D) (f : Frequency) :
    ((fullLive s c D f).card:ℝ) ≤
      (directionFactor a * rankBase b ^ (probe (dualScan c f) 1 (s+2*r)))^2 *
      (primes 𝓚 s ×ˢ allSlots 𝓚 D).card := by
  have e := direction_rate h f
  rw [hd,char_three] at e
  rw [live_equal,rank_equal,directions_equal]
  exact e

end
end CubicRows
end

section
/- OfficialPrime178 -/
open OddCarrier OddGoldbach Polynomial Finset FqMonicThree.Jet FqMonicThree.TrueL
open scoped Classical
namespace CubicRows
noncomputable section
variable {p : ℕ} [ctx : OddCarrier.Data p] {E I D : Poly} {j k a d h H U : ℕ}

def topDigits (j : ℕ) : Upper 𝓚 (unitsAt 𝓚 j) j where
  digit := high j
  mul := fun hf hg => high_mul _ hf hg
  agree := by
    intro A B hA hB he hj
    exact (high_eq (show monicAt A.natDegree A from ⟨hA,rfl⟩)
      (show monicAt A.natDegree B from ⟨hB,he.symm⟩) hj).trans mem_vectors

theorem top_ray (χ : DoubleRay E I j →* ℂˣ) (d : ℕ) :
    moment (eligible E I d) (rayOf (topDigits j) E I) χ =
      ∑ P ∈ OddGoldbach.primes d, ray (χ.comp (splitRay E I j)) P := by
  have eq : primes 𝓚 d = OddGoldbach.primes d := by
    ext P
    rw [prime_mem,mem_primes]
  rw [moment,eligible,eq,sum_filter]
  refine sum_congr rfl fun P hP => ?_
  have hm := (mem_primes.mp hP).1
  by_cases hc : IsCoprime P (E*I)
  · have hpp := And.intro hm hc
    obtain ⟨h₁,h₂,h₃⟩ := split_eval hpp j
    have hkey : splitRay E I j (mixedRayAt 𝓚 j (E*I) ⟨P,hpp⟩) =
        key (topDigits j) hc :=
      Prod.ext (Units.ext h₁) (Prod.ext (Units.ext h₂) h₃)
    rw [ite_eq_left hc,rayOf,dite_eq_left hc,ray,rayWeight,dite_eq_left hpp,MonoidHom.comp_apply,hkey]
  · rw [ite_eq_right hc,ray,rayWeight,dite_eq_right (fun h => hc h.2)]

theorem official_prime (he : E.Monic) (hi : I.Monic) (hc : IsCoprime E I)
    (h : enough E I d) (j : ℕ) : PrimeInput (topDigits j) E I d := by
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro χ hχ
  have hn : χ.comp (splitRay E I j) ≠ 1 := by
    intro h₁
    apply hχ
    apply MonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := split_onto hc j x
    exact DFunLike.congr_fun h₁ z
  rw [top_ray]
  exact hayes_primes (he.mul hi) h.1 hn

def abstractBox {K S : Type} [Field K] [Fintype K] [CommGroup S] {j : ℕ}
    (u : Upper K S j) (B I : K[X]) (h : ℕ) (w : AdjoinRoot I × S) (f : K[X] → Prop) :=
    (M K h).filter fun L =>
      AdjoinRoot.mk I L = w.1 ∧ u.digit L = w.2 ∧ f (wr B L)

theorem abstract_mem {K S : Type} [Field K] [Fintype K] [CommGroup S] {j : ℕ}
    (u : Upper K S j) (B I : K[X]) (h : ℕ) (w : AdjoinRoot I × S) (f : K[X] → Prop) (L : K[X]) :
    L ∈ abstractBox u B I h w f ↔
      L ∈ M K h ∧ AdjoinRoot.mk I L = w.1 ∧ u.digit L = w.2 ∧ f (wr B L) := Finset.mem_filter

theorem box_sample (hd : Irreducible D) (u : BoxData I j) :
    boxMass (topDigits j) (E*D) I h u (smoothUnit E D a) =
      (sampleIn (E*D) (100*a) h u).card := by
  obtain ⟨u,v⟩ := u
  change (abstractBox (topDigits j) (E*D) I h (u,v) (smoothUnit E D a)).card = _
  unfold sampleIn
  apply congrArg Finset.card
  ext A
  rw [abstract_mem,Finset.mem_filter,memM,mem_box]
  simp only [monicAt,digits,Prod.mk.injEq,smoothUnit,regularSample,
    topDigits,OddGoldbach.wronskian,Polynomial.wronskian,wr,smoothAt]
  have hn : IsCoprime (E*D) (wr (E*D) A) → wr (E*D) A ≠ 0 := by
    intro hc he
    exact hd.not_isUnit (hc.of_mul_left_right.isUnit_of_dvd (by rw [he];exact dvd_zero D))
  unfold wr at hn
  tauto

theorem official_box (hd : Irreducible D) (hh : h=E.natDegree+I.natDegree+k+j)
    (hH : 0 < H) (hs : Pick.supply (E*D) I (100*a) h j H U) (u : BoxData I j) :
    ((U:ℝ)/H) * (𝓺:ℝ)^(E.natDegree+k) ≤
      boxMass (topDigits j) (E*D) I h u (smoothUnit E D a) := by
  have hu := hs u
  rw [show h-j-I.natDegree=E.natDegree+k by omega] at hu
  rw [box_sample hd,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (H:ℝ)]
  exact_mod_cast hu
end
end CubicRows
end

section
/- Lib180 -/
/- Integration of published FfsumOdd estimates. Requires the original imported modules. -/
open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Pick Polynomial Finset Filter
open FqMonicThree.Jet FqMonicThree.TrueL
open SuperPolyChar2.Part52JointBinBound
open scoped Classical
namespace CubicRows
noncomputable section
variable [ctx : OddCarrier.Data 3]

theorem price_positive (d : ℕ) : 1 ≤ Cost.marginalPrice d := by
  change 0 < Cost.marginalPrice d
  unfold Cost.marginalPrice Cost.markedPrice Windows.price
  positivity

theorem sample_box {d Q y v s x a h j : ℕ} (hd : 1 ≤ d)
    (hU : Cost.Large (16*d) (160000*Q) (y/5000))
    (h₁ : sampleSize v s x ≤ 160000*Q*(y/5000))
    (h₂ : sampleSize v s x ≤ (16*d)*x) (h₃ : sampleSize v s x ≤ (16*d)*(100*a))
    (h₄ : ((fixedMod j)^𝓹).natDegree+j ≤ y/5000) (h₅ : Cost.baseLength (16*d)*(y/5000) ≤ x)
    (h₆ : 3 ∣ x) (h₇ : ((fixedMod j)^𝓹).natDegree+h+j=s+x+1) (h₈ : y < s)
    (E : Poly) (he : E ∈ M 𝓚 v) (hc : clean y E)
    (A : Poly) (ha : A ∈ eligible E ((fixedMod j)^𝓹) s)
    (w : BoxData ((fixedMod j)^𝓹) j) :
    mass (Cost.marginalPrice (16*d)) (sampleSize v s x) y * (𝓺:ℝ)^(v+h) ≤
      boxMass (topDigits j) (E*A) ((fixedMod j)^𝓹)
        (v+((fixedMod j)^𝓹).natDegree+h+j) w (smoothUnit E A a) := by
  have hh : Cost.Scope (16*d) (160000*Q) (sampleSize v s x) x j (fixedMod j).natDegree
      y (100*a) (y/5000) := by
    rw [natDegree_pow] at h₄
    exact ⟨h₁,h₂,h₃,by omega,h₅,Nat.mul_div_le _ _⟩
  have hdv : 𝓹 ∣ x := by rw [char_three];exact h₆
  have he' := memM.mp he
  have ha' := mem_filter.mp ha
  rw [primes_equal] at ha'
  have hp := (mem_primes.mp ha'.1).2.1
  have hs := Pick.supplies (v:=v) (s:=s) (h:=v+((fixedMod j)^𝓹).natDegree+h+j)
    (r:=0) (by omega : 0 < 16*d) hU hh rfl hdv h₈
    (show monicAt v E from he') hc.1 (fixedMod_monic j) (sieve_rough hc.2)
    (by omega)
  have hpay := hs A ha'.1 ha'.2.of_mul_right_left
  have hprice : 0 < Cost.marginalPrice (16*d)*sampleSize v s x :=
    Nat.mul_pos (price_positive _) (by unfold sampleSize;omega)
  have hz := official_box (E:=E) (a:=a) (k:=h) hp
    (by rw [he'.2,Nat.add_zero]) hprice hpay w
  rw [he'.2] at hz
  exact hz

theorem frequency_count (t : ℕ) (ht : 0 < t) :
    𝓺^t ≤ 3*t*(primes 𝓚 t).card := by
  rw [primes_equal]
  exact_mod_cast prime_count_lower ht

theorem universal_fixed (j : ℕ) (Z : Poly) (hz : Z ≠ 0) (hd : Z.natDegree < j) :
    Z ∣ (fixedMod j)^𝓹 := by
  have h : Z ∈ vectors (j+1) := by
    rw [mem_vectors,degree_eq_natDegree hz]
    exact_mod_cast show Z.natDegree < j+1 by omega
  exact (dvd_pow_self Z (by rw [char_three];decide)).trans ((fixedMod_universal j).2 Z h hz)

theorem top_size (j : ℕ) : Fintype.card (unitsAt 𝓚 j) ≤ 𝓺^j := by
  exact le_of_eq (by simpa only [Nat.card_eq_fintype_card] using cardinalAt 𝓚 j)

set_option maxHeartbeats 2000000 in
theorem cubic_estimates : analytic 𝓚 := by
  intro d hd
  let P := Cost.marginalPrice (16*d)
  let base := Cost.baseLength (16*d)
  refine ⟨P,base,price_positive _,rate 2,fun l _ => rate_enough P l hd,?_⟩
  intro Q _ _
  let k := coarse d Q
  let X₀ := max (2^(2*d)) 2800
  have hθ := rankBase_bounds (show 0 < X₀ by unfold X₀;omega)
  obtain ⟨J,hJ⟩ := select_bands (2*d) (1+rate 2 k) (sieveFactor k)
    (directionFactor (2*d)) (directionFactor_nonneg _) hθ.1.le hθ.2 (positive_rate k)
  let j := 3*(J+1)
  let I := (fixedMod j)^𝓹
  have hM := fixedMod_monic j
  have hm := hM.pow 𝓹
  have hdensity (y : ℕ) (F : Poly) : density y F = OddGoldbach.avoid y F := density_avoid y F
  have hroom (m y l w : ℕ) (hy : 1 ≤ y) (hl : sieveLen k y ≤ l) (hw : y ≤ w)
      (hm : l+3*y ≤ m) : OddGoldbach.Critical.Room m y l w k :=
    ⟨hy,hl,hw,by rw [char_three];exact hm⟩
  refine ⟨J,unitsAt 𝓚 j,inferInstance,inferInstance,topDigits j,additive,I,⟨{
    B := directionFactor (2*d)
    θ := rankBase X₀
    H := sieveFactor k
    E₀ := euler 1
    coeff := fun y => Trunc.coeff y k
    ready := Cost.Large (16*d) (160000*Q)
    ready_top := Cost.eventually_large _ _
    primitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive 𝓚
    monic := hm
    derivative_eq := derivative_flat _
    coprime := ?_
    universal := universal_fixed j
    size := top_size j
    count := frequency_count
    hayes := fun _ he hc _ h => official_prime he hm hc h j
    box := fun _ _ _ _ _ _ => sample_box hd
    divs := fun c n => divisor_count c n
    weight := fun y => Trunc.abs_coeff y k
    density_pos := fun y _ F => (hdensity y F).symm ▸ (avoid_positive y F).le
    eps_pos := (positive_rate _).le
    screen := ?_
    pellet := fun _ _ _ => bridge_pellet _ _ _ _
    double := fun _ _ hy hw F => bridge_dual hy hw (Trunc.abs_coeff _ k) F
    h_pos := (sieveFactor_pos _).le
    b_pos := directionFactor_nonneg _
    theta_pos := hθ.1.le
    card := ?_
    energy := ?_
    direction := ?_
    tail := hJ
  }⟩⟩
  · intro y hy E he
    have hr := rough_mono (sieve_rough he.2) hy
    exact ((fixedMod_smooth j).coprime hM hr).pow_right
  · intro y hy F
    rw [hdensity]
    exact bridge_screen (k:=k) F Trunc.coeff
      (fun A B hb => Trunc.weight_error F A hy le_rfl hb)
  · intro m y l w hy hl hw hlen F A G hG
    rw [hdensity]
    exact official_size (hroom m y l w hy hl hw hlen) F A G hG
  · intro m y l w hy hl hw hlen F A G hG t T hT hb g
    rw [hdensity]
    exact official_energy (hroom m y l w hy hl hw hlen) F A G hG T hT hb g
  · intro b hb p r s w hs he hx
    apply official_directions (a:=2*d) (b:=X₀) he
    refine ⟨hs,by rw [Fintype.card_fin];exact hb,le_max_left _ _,?_,fun t => (hx t).2.2⟩
    intro t
    rw [char_three]
    exact ⟨(hx t).1,(hx t).2.1⟩

end
end CubicRows
end

theorem Conjectures.Goldbach.DswCubicCartierWideRows : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], p = 3 →
    let q : ℝ := Fintype.card K
    let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
    let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
    let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
      ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
    let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
    let density := fun (y : ℕ) (h : Polynomial K) =>
      ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L → ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
    let m := n - u - v
    δ * n ≤ (m : ℝ) → 5 * (v : ℝ) + δ * n ≤ 2 * (n : ℝ) + u →
    ∀ R : Finset (Polynomial K × Polynomial K),
    (∀ r ∈ R, r.1 ∈ M v ∧ r.2 ∈ M u ∧ rough y (r.1 * r.2) ∧ IsCoprime (r.1 * r.2) h) →
    ∀ A₀ C₀ : Polynomial K × Polynomial K → Polynomial K,
    (∀ r ∈ R, A₀ r ∈ M (n - v) ∧ C₀ r ∈ M (n - u) ∧
      r.2 * C₀ r = Polynomial.C a * r.1 * A₀ r + h) →
    ∀ b : Polynomial K → Polynomial K → ℂ, (∀ A J, ‖b A J‖ ≤ 1) →
    ∀ χ : Polynomial K × Polynomial K → Polynomial K → ℂ,
    (∀ r ∈ R, (∀ x ∈ V m, ‖χ r x‖ = 1) ∧
      ∀ x ∈ V m, ∀ z ∈ V m, χ r (x + z) = χ r x * χ r z) →
    (∑ r ∈ R, ‖∑ x ∈ V m,
      let A := A₀ r + r.2 * x
      let C := C₀ r + Polynomial.C a * r.1 * x
      if rough y (A * C) then b A r.2 * mu C * χ r x else 0‖) / q ^ n ≤
      B * κ ^ L * R.card * density y h / q ^ (u + v) +
      Real.rpow q (-(c * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
  exact CubicRows.finish_with_estimates CubicRows.short_rows (CubicRows.transfer_estimates CubicRows.cubic_estimates)
