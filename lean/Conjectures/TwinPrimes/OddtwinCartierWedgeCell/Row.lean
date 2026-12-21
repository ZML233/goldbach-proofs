import Conjectures.Goldbach.DswLeastPrimeSignedBand.SingleRow

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound
set_option maxHeartbeats 2000000 in
theorem dsw_realRow_cartier (δ : ℝ) (hδ : 0 < δ) (L : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
    let m := n - u - v
    ((𝓹 - 1 : ℕ) : ℝ) * ((v - u : ℕ) : ℝ) + δ * (n : ℝ) ≤ (m : ℝ) →
    ∀ R : Finset (Poly × Poly),
    (∀ r ∈ R, r.1 ∈ monics v ∧ r.2 ∈ monics u ∧
      Squarefree r.1 ∧ Squarefree r.2 ∧ OddGoldbach.rough y r.1 ∧ OddGoldbach.rough y r.2 ∧
      IsCoprime r.1 h ∧ IsCoprime r.2 h ∧ IsCoprime r.1 r.2) →
    ∀ A₀ C₀ : Poly × Poly → Poly,
    (∀ r ∈ R, A₀ r ∈ monics (n - v) ∧ C₀ r ∈ monics (n - u) ∧
      r.2 * C₀ r = C a * r.1 * A₀ r + h) →
    ∀ b : Poly → ℝ, (∀ X, |b X| ≤ 1) →
    (∑ r ∈ R,
      |∑ x ∈ vectors m,
        let A := A₀ r + r.2 * x
        let C_val := C₀ r + C a * r.1 * x
        if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
        then b A * OddGoldbach.μ C_val else 0|) ≤
      (2 : ℝ) ^ L * κ ^ L * (R.card : ℝ) * (𝓺 : ℝ) ^ m * OddGoldbach.avoid y h +
      (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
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
  have hk0 : 1 ≤ Q / (16 * A_coarse) := by change 1 ≤ Q / K_cost; omega
  have hk1 : Cost.baseLength (16 * A_coarse) ≤ Q / (16 * A_coarse) := by
    change Cost.baseLength K_cost ≤ Q / K_cost; omega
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
      (2 : ℝ) ^ L * κ ^ L := (hQ_rate Q hQ_rate_le).trans hQ_inv_le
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
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨p_scale, hQ_wide, h_err, _⟩ := hN n hn
  intro y a ha h hh0 hh_top u v huv h2v hsep m h4v R hR A₀ C₀ hAC b hb
  have hh_deg : h.natDegree ≤ n := h_natDegree_le hh_top
  have h_coarse_δ : 10000 * ((𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ)) ≤ δ * (n : ℝ) := by
    have hdiv : (A_coarse : ℝ) * ((n / A_coarse : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n A_coarse
    have hmul := mul_le_mul_of_nonneg_right hA_δ (Nat.cast_nonneg (n / A_coarse))
    nlinarith
  have h_coarse_30 : 30 * ((𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ)) ≤ δ * (n : ℝ) := by
    have hp0 : (0 : ℝ) ≤ (𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ) := by positivity
    linarith
  have hm_eq_real : (m : ℝ) + (u : ℝ) + (v : ℝ) = (n : ℝ) := by
    exact_mod_cast (show m + u + v = n by omega)
  have hvu_real : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub huv
  have hsqrt_sep : u + Nat.sqrt n ≤ v := by
    have hsq : Nat.sqrt n ≤ v - u := by
      by_contra hlt
      have hs := Nat.sqrt_le n
      nlinarith
    omega
  have g_area : RowArea n u v m (u + m) (n - u) h.natDegree :=
    ⟨hh_deg, by omega, by omega, le_rfl, Nat.le_succ _, by omega, by omega, hsqrt_sep⟩
  have hex_params : ∃ (z : ℕ) (D₀ : Fin z → ℕ)
      (params : RowParameters D₀ u v m (n - u) y h.natDegree),
      params.scale ≤ (2 : ℝ) ^ L * κ ^ L ∧
      params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) ≤
        Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
    rcases le_or_gt ((𝓹 - 1) * (v - u) + 30 * (𝓹 * (n / A_coarse))) m with hr | hr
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
        have hstep : params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
            (n : ℝ) / (𝓺 : ℝ) ^ fourth n ≤
            Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) :=
          h_err params.multiplier_nonneg hM (Nat.cast_nonneg _)
            (p_scale.power_bound w) p_scale.height le_rfl
            (by omega) (by omega) h₃ h₄ h₀ (by omega) h₁ h₂ (by omega) w.max
        have hnn : (0 : ℝ) ≤ (n : ℝ) / (𝓺 : ℝ) ^ fourth n := by positivity
        linarith
    · exfalso
      have hru : (m : ℝ) < (((𝓹 - 1) * (v - u) + 30 * (𝓹 * (n / A_coarse)) : ℕ) : ℝ) := by
        exact_mod_cast hr
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hru
      linarith only [hru, h_coarse_30, h4v]
  obtain ⟨z, D₀, params, h_scale_le, h_err_le⟩ := hex_params
  have h_valid : ∀ r ∈ R,
      GenValid r.1 r.2 h (C (-a) * A₀ r) (C₀ r) u v m (n - u) y := by
    intro r hr_mem
    obtain ⟨hr1, hr2, hsq1, hsq2, hre, hrj, hcop1, hcop2, hsep12⟩ := hR r hr_mem
    obtain ⟨hA0, hC0, heq_r⟩ := hAC r hr_mem
    rw [mem_monics] at hr1 hr2 hA0 hC0
    have hum : n - v = u + m := by omega
    rw [hum] at hA0
    refine ⟨hr1, hr2, scaled_monic_mem_vectors_succ (-a) hA0, hC0, ?_,
      hsq1, hsq2, hre, hrj, hcop1, hcop2, hsep12⟩
    rw [C_neg]
    linear_combination heq_r
  have hsum_eq :
      (∑ r ∈ R,
        |∑ x ∈ vectors m,
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then b A * OddGoldbach.μ C_val else 0|) =
      ∑ r ∈ R, onPair h (fun r => C (-a) * A₀ r) C₀ m y
        (fun _ X => (b (C (-a⁻¹) * X) : ℂ)) (fun _ => 0) r := by
    refine sum_congr rfl fun r hr => ?_
    have hv_r := h_valid r hr
    exact realRow_eq_inner_sum ha hv_r.left hv_r.re hv_r.rj hv_r.second g_area.right (hAC r hr).2.2 b
  rw [hsum_eq]
  have hw_le : ∀ (_ X : Poly), ‖(b (C (-a⁻¹) * X) : ℂ)‖ ≤ 1 := fun _ X => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb _
  have h_est := gen_estimate params g_area.right h_scale_le h_err_le
    hh0 rfl h_valid hw_le (fun _ => 0)
  have hmvu : m + v + u = n := by omega
  rw [hmvu] at h_est
  refine h_est.trans_eq ?_
  ring


end
end DswLeastPrime
end
