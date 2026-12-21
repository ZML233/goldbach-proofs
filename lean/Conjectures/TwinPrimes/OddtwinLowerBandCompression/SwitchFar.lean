import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure05

/- Adapted from DswCubicOT.Char3UnsignedClosure.vanishesUniformly_unsignedMark_of_bounded.
   Keep the fixed-cutoff estimate separate from the choice of the shrinking gap. -/
open scoped Classical Polynomial
open Polynomial Finset Filter
open DswCubicOT DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ClosureAssembly
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure

namespace LowerRectSelected

private theorem decay_eight {C r ε : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      C / κ ^ 8 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ)) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => x ^ 8 * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
  have h2 : Tendsto (fun x : ℝ => (C * 4 * (3 : ℝ) ^ 11 / r ^ 8) * (x ^ 8 * Real.exp (-x)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using h1.const_mul (C * 4 * (3 : ℝ) ^ 11 / r ^ 8)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h2).2 ε hε)
  let M' : ℝ := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨r / M', div_pos hr hM'pos, fun κ hκ0 hκle => ?_⟩
  have hgeM : M ≤ r / κ := by
    have h1' : M' ≤ r / κ := (le_div_iff₀ hκ0).mpr (by
      have := (le_div_iff₀ hM'pos).mp hκle; linarith)
    exact (le_max_left M 1).trans h1'
  have hboundM := hM (r / κ) hgeM
  -- Show `1 / 4^⌊r/κ⌋ ≤ 4 * exp(-(r/κ))` via `exp 1 ≤ 3 < 4`.
  have hfour_inv : ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹ ≤ 4 * Real.exp (-(r / κ)) := by
    have hlt : r / κ - 1 < (Nat.floor (r / κ) : ℝ) := by
      have := Nat.lt_floor_add_one (r / κ); linarith
    have hexp_le : Real.exp (r / κ) ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) := by
      calc
        Real.exp (r / κ) = Real.exp 1 * Real.exp (r / κ - 1) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 4 * Real.exp ((Nat.floor (r / κ) : ℕ) : ℝ) :=
            mul_le_mul (by linarith [Real.exp_one_lt_three])
              (Real.exp_le_exp.mpr hlt.le) (Real.exp_pos _).le (by norm_num)
        _ = 4 * (Real.exp 1) ^ Nat.floor (r / κ) := by
            rw [← Real.exp_nat_mul, mul_one]
        _ ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) _) (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith
  have hEq : (C * 4 * (3 : ℝ) ^ 11 / r ^ 8) * ((r / κ) ^ 8 * Real.exp (-(r / κ))) =
      C / κ ^ 8 * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) := by
    rw [div_pow]; field_simp [hr.ne', hκ0.ne']
  calc
    C / κ ^ 8 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ))
      = C / κ ^ 8 * ((3 : ℝ) ^ 11 * ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹) := by ring
    _ ≤ C / κ ^ 8 * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfour_inv (by positivity)) (by positivity)
    _ = (C * 4 * (3 : ℝ) ^ 11 / r ^ 8) * ((r / κ) ^ 8 * Real.exp (-(r / κ))) := hEq.symm
    _ ≤ ε := hboundM.le

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem fixed_bound {F : Type} [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F)
    {c M_φ C₁ C₂ : ℝ} (hc0 : 0 ≤ c) (hc_half : c < 1 / 2)
    (hMφ : 0 ≤ M_φ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (φ : ℝ → ℝ) (hφ : ∀ t, |φ t| ≤ M_φ)
    (g : ℕ → Multiset ℕ → ℝ)
    (hg : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |g n m| ≤ C₁ + C₂ * (2 : ℝ) ^ m.card)
    {κ ε : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hε : 0 < ε)
    (hκ_γ : κ ≤ (1/2 - c) / 144)
    (hκ_lead : 42 * Real.exp (2 * (Fintype.card F : ℝ)) * M_φ * (C₁ + 3 * C₂) / κ ^ 4 *
      ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (((1/2 - c) / 16) / κ)) ≤ ε / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
      |directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n)| ≤ ε := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_gt1 : 1 < Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 < q := by norm_num; linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hS1pos : 0 < singularSeries F 1 := singularSeries_pos F (by omega) one_ne_zero
  let γ : ℝ := 1 / 2 - c
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  change κ ≤ γ / 144 at hκ_γ
  let C_lead : ℝ := 42 * Real.exp (2 * q) * M_φ * (C₁ + 3 * C₂)
  set K : ℕ := Nat.floor (γ / (16 * κ))
  set R : ℕ := Nat.floor (1 / κ)
  have hK8 : 8 ≤ K := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have h4K6_le : ((4 * K + 6 : ℕ) : ℝ) * κ ≤ (7 / 24 : ℝ) * γ := by
    have hKle : (K : ℝ) ≤ γ / (16 * κ) := Nat.floor_le (by positivity)
    have h1 : (4 * (K : ℝ)) * κ ≤ γ / 4 := by
      have := mul_le_mul_of_nonneg_right hKle (show 0 ≤ 4 * κ by positivity)
      calc
        4 * (K : ℝ) * κ = (K : ℝ) * (4 * κ) := by ring
        _ ≤ (γ / (16 * κ)) * (4 * κ) := this
        _ = γ / 4 := by field_simp [hκ0.ne']; ring
    push_cast
    nlinarith
  have hlead_bd : 2 * ((21 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((C₁ + 3 * C₂) / κ ^ 2) *
      ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) ≤ ε / 2 := by
    have hKeq : K = Nat.floor ((γ / 16) / κ) := by
      dsimp only [K]; congr 1; ring
    rw [hKeq]
    calc
      2 * ((21 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((C₁ + 3 * C₂) / κ ^ 2) *
          ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor ((γ / 16) / κ)))
        = C_lead / κ ^ 4 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor ((γ / 16) / κ)) := by
            dsimp only [C_lead]; ring
      _ ≤ ε / 2 := hκ_lead
  let M_g : ℝ := C₁ + C₂ * (2 : ℝ) ^ R
  have hMg0 : 0 ≤ M_g := by positivity
  let M_mod_bd : ℝ := (C₁ + 3 * C₂) / κ ^ 2
  have hMmod0 : 0 ≤ M_mod_bd := by positivity
  have hev_n1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hev_δ1 : ∀ᶠ n : ℕ in atTop,
      (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hd := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ q + 2 by positivity)
      zero_lt_one 2
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt.le)
    have hn2 : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      nlinarith
    calc
      (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)
        ≤ (q + 2) * (n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ)) :=
          div_le_div₀ (by positivity) hn2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow
      _ = (q + 2) * ((n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ))) := by ring
      _ ≤ 1 := hdn
  have hev_S_small : ∀ᶠ n : ℕ in atTop,
      (16 + 2 / κ) / q ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (show 0 ≤ 16 + 2 / κ by positivity) zero_lt_one 0
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    calc
      (16 + 2 / κ) / q ^ (roughCutoff κ n + 1)
        ≤ (16 + 2 / κ) / q ^ (κ * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hqpos _) hpow
      _ = (16 + 2 / κ) * ((n : ℝ) ^ 0 / q ^ (κ * (n : ℝ))) := by simp [div_eq_mul_inv]
      _ ≤ 1 := hdn
  have hev_R_small : ∀ᶠ n : ℕ in atTop,
      (R : ℝ) / q ^ (roughCutoff κ n + 1) ≤ 1 / 2 := by
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (Nat.cast_nonneg R) (by norm_num : (0 : ℝ) < 1 / 2) 0
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    calc
      (R : ℝ) / q ^ (roughCutoff κ n + 1)
        ≤ (R : ℝ) / q ^ (κ * (n : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg R) (Real.rpow_pos_of_pos hqpos _) hpow
      _ = (R : ℝ) * ((n : ℝ) ^ 0 / q ^ (κ * (n : ℝ))) := by simp [div_eq_mul_inv]
      _ ≤ 1 / 2 := hdn
  have hev_err2 : ∀ᶠ n : ℕ in atTop,
      M_φ * M_mod_bd *
        ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
          ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)))) ≤ ε / 12 := by
    let C_b2 : ℝ := M_φ * M_mod_bd * (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (R : ℝ) * (q + 2)
    have hd := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ C_b2 by positivity)
      (show 0 < ε / 12 by linarith) 5
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hy_le : (roughCutoff κ n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (roughCutoff κ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (roughCutoff_lt hn).le
      linarith
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt.le)
    have h1 : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2 ≤
        (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3 := by
      have hsq : ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      have hA : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) ≤
          (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 := by
        have hnum : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 108 * 4 * (n : ℝ) ^ 3 := by nlinarith
        calc
          _ ≤ (108 * 4 * (n : ℝ) ^ 3) / (κ * singularSeries F 1) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 := by ring
      have hB : 3 / κ ^ 2 ≤ (3 / κ ^ 2) * (n : ℝ) ^ 3 := by
        have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
        nlinarith [show 0 ≤ 3 / κ ^ 2 by positivity]
      calc
        108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2
          ≤ (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 + (3 / κ ^ 2) * (n : ℝ) ^ 3 := add_le_add hA hB
        _ = (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3 := by ring
    have h2 : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc
      M_φ * M_mod_bd *
          ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
            ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1))))
        ≤ M_φ * M_mod_bd *
            (((108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3) *
              ((R : ℝ) * (((q + 2) * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (κ * (n : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 (mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) h2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow)
            (Nat.cast_nonneg R)) (by positivity) (by positivity)) (by positivity)
      _ = C_b2 * ((n : ℝ) ^ 5 / (Real.sqrt q) ^ (κ * (n : ℝ))) := by dsimp only [C_b2]; ring
      _ ≤ ε / 12 := hdn
  have hev_err3 : ∀ᶠ n : ℕ in atTop,
      M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
      M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
      M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
        q ^ (roughCutoff κ n + 1)) ≤ ε / 12 := by
    let C_b3 : ℝ :=
      M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1 +
      M_φ * M_mod_bd * (2 : ℝ) ^ R +
      M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (show 0 ≤ C_b3 by positivity) (show 0 < ε / 12 by linarith) 3
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have hnum_le :
        (M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1) * (n : ℝ) ^ 3 +
        (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 +
        (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1 ≤
        C_b3 * (n : ℝ) ^ 3 := by
      have ha : (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 ≤
          (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hb : (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1 ≤
          (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      dsimp only [C_b3]; linarith
    calc
      M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1))
        = ((M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1) * (n : ℝ) ^ 3 +
            (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 +
            (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1) /
          q ^ (roughCutoff κ n + 1) := by ring
      _ ≤ (C_b3 * (n : ℝ) ^ 3) / q ^ (κ * (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos hqpos _) hpow
      _ = C_b3 * ((n : ℝ) ^ 3 / q ^ (κ * (n : ℝ))) := by ring
      _ ≤ ε / 12 := hdn
  have hev_err4 : ∀ᶠ n : ℕ in atTop,
      (8 * M_φ * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
          q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n) ≤
        ε / 12 := by
    let C_b4 : ℝ := (8 * M_φ * M_g / singularSeries F 1) * (2 : ℝ) ^ R * (1 + q) ^ R
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith)
      (show 0 < (17 / 24 : ℝ) * γ by positivity) (show 0 ≤ C_b4 by positivity)
      (show 0 < ε / 12 by linarith) (2 * R + 2)
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hD0_le : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hy_le : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
    have hDmax_le : (((4 * K + 6) * roughCutoff κ n : ℕ) : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
      push_cast
      calc
        ((4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ))
          ≤ (4 * (K : ℝ) + 6) * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = ((4 * K + 6 : ℕ) : ℝ) * κ * (n : ℝ) := by push_cast; ring
        _ ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := mul_le_mul_of_nonneg_right h4K6_le (Nat.cast_nonneg n)
    have hq_ratio :
        q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n ≤
        (q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ)))⁻¹ := by
      have hsq_rpow : (Real.sqrt q) ^ n = q ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
      rw [hsq_rpow, ← Real.rpow_natCast q (Nat.floor (c * (n : ℝ))),
        ← Real.rpow_natCast q ((4 * K + 6) * roughCutoff κ n), ← Real.rpow_natCast q n,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_sub hqpos, ← Real.rpow_neg hqpos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      dsimp only [γ] at hDmax_le ⊢
      linarith
    have hpoly_le : (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R ≤
        (2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2) := by
      have h1 : (n + 1 : ℝ) ^ R ≤ (2 * (n : ℝ)) ^ R := pow_le_pow_left₀ (by positivity) (by linarith) R
      have h2 : ((n : ℝ) + q) ^ R ≤ ((1 + q) * (n : ℝ)) ^ R :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) R
      calc
        (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R
          ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ)) ^ R * ((1 + q) * (n : ℝ)) ^ R :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ R * (1 + q) ^ R * ((n : ℝ) ^ 2 * (n : ℝ) ^ R * (n : ℝ) ^ R) := by
            rw [mul_pow, mul_pow]; ring
        _ = (2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2) := by
            congr 1; rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      (8 * M_φ * M_g / singularSeries F 1) *
          ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
            q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n)
        = (8 * M_φ * M_g / singularSeries F 1) *
            (((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R) *
              (q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n)) := by ring
      _ ≤ (8 * M_φ * M_g / singularSeries F 1) *
            (((2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2)) *
              (q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ)))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpoly_le hq_ratio (by positivity) (by positivity)) (by positivity)
      _ = C_b4 * ((n : ℝ) ^ (2 * R + 2) / q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ))) := by
          dsimp only [C_b4]; rw [div_eq_mul_inv]; ring
      _ ≤ ε / 12 := hdn
  filter_upwards [hev_n1, hev_δ1, hev_S_small, hev_R_small, hev_err2, hev_err3, hev_err4] with
    n hn hδ1 hS_small hR_small herr2 herr3 herr4 slope h hh
  have hn_pos : 0 < n := by omega
  have hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n := by
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn_pos
    have hD0_le : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hy_le : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
    have hR : ((Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h1 : (4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
        calc
          (4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ)
            ≤ (4 * (K : ℝ) + 6) * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_left hy_le (by positivity)
          _ = ((4 * K + 6 : ℕ) : ℝ) * κ * (n : ℝ) := by push_cast; ring
          _ ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := mul_le_mul_of_nonneg_right h4K6_le (Nat.cast_nonneg n)
      dsimp only [γ] at h1
      nlinarith
    exact_mod_cast hR
  let gPos (m : Multiset ℕ) : ℝ := if m.sum = n ∧ ∀ d ∈ m, 0 < d then max (g n m) 0 else 0
  let gNeg (m : Multiset ℕ) : ℝ := if m.sum = n ∧ ∀ d ∈ m, 0 < d then max (-g n m) 0 else 0
  have hsplit_g : ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) → g n m = gPos m + (-1) * gNeg m :=
    fun m hsum hpos => by
    dsimp only [gPos, gNeg]
    rw [ite_eq_left ⟨hsum, hpos⟩, ite_eq_left ⟨hsum, hpos⟩]
    rcases le_total 0 (g n m) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  have hdisc_split :
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n) =
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gPos -
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gNeg := by
    have hcongr : directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n) =
        directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (fun m => gPos m + (-1) * gNeg m) :=
      directedRoughDiscrepancy_congr_right F fun _ m hsum hgt =>
        hsplit_g m hsum fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)
    rw [hcongr, directedRoughDiscrepancy_add_right, directedRoughDiscrepancy_const_mul_right]
    ring
  have hhalf_bd : ∀ hfun : Multiset ℕ → ℝ,
      (∀ m, 0 ≤ hfun m) → (∀ m, hfun m ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) →
      |directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) hfun| ≤ ε / 2 := by
    intro hfun hf0 hf_ub
    have hfB : ∀ m ∈ roughPartitions n (roughCutoff κ n), hfun m.parts ≤ M_g := fun m hm => by
      have hcard_m : m.parts.card ≤ R := by
        have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn_pos
        have hmul : m.parts.card * (roughCutoff κ n + 1) ≤ n := by
          have h1 : m.parts.card * (roughCutoff κ n + 1) = (m.parts.map fun _ => roughCutoff κ n + 1).sum := by simp
          have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, roughCutoff κ n + 1 ≤ d) →
              (s.map fun _ => roughCutoff κ n + 1).sum ≤ s.sum := by
            intro s
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              intro h'
              rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
              exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
                (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
          exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
        have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
        have hmulR : (m.parts.card : ℝ) * ((roughCutoff κ n : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
          rw [le_div_iff₀ hκ0]
          have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
          nlinarith
        exact (Nat.le_floor_iff (by positivity)).mpr hc
      refine (hf_ub m.parts).trans ?_
      dsimp only [M_g]
      have hpow : (2 : ℝ) ^ m.parts.card ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hcard_m
      linarith [mul_le_mul_of_nonneg_left hpow hC₂]
    have hmod_le : modelMeasure κ n hfun ≤ M_mod_bd := by
      have h1 : modelMeasure κ n hfun ≤ C₁ * modelMeasure κ n (fun _ => 1) +
          C₂ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) := by
        unfold modelMeasure
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have hlw : 0 ≤ lambdaWeight n m :=
          mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)
        have h2 := mul_le_mul_of_nonneg_left (hf_ub m.parts) hlw
        linarith
      have hm1 := modelMeasure_one_le hκ0 hκ1 hn_pos
      have hm2 := modelMeasure_two_pow_le hκ0 hκ1 hn_pos
      have hκ_inv : 1 / κ ≤ 1 / κ ^ 2 := by
        rw [div_le_div_iff₀ hκ0 (pow_pos hκ0 2)]; nlinarith
      have h2κ : 2 / κ + 1 / κ ^ 2 ≤ 3 / κ ^ 2 := by
        have hA : 2 / κ = 2 * (1 / κ) := by ring
        have hB : 3 / κ ^ 2 = 2 * (1 / κ ^ 2) + 1 / κ ^ 2 := by ring
        linarith
      have hC1_bd : C₁ * modelMeasure κ n (fun _ => 1) ≤ C₁ * (1 / κ ^ 2) :=
        mul_le_mul_of_nonneg_left (hm1.trans hκ_inv) hC₁
      have hC2_bd : C₂ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) ≤ C₂ * (3 / κ ^ 2) :=
        mul_le_mul_of_nonneg_left (hm2.trans h2κ) hC₂
      have hEq : C₁ * (1 / κ ^ 2) + C₂ * (3 / κ ^ 2) = (C₁ + 3 * C₂) / κ ^ 2 := by ring
      dsimp only [M_mod_bd]; linarith
    have hmain := abs_directedRoughDiscrepancy_unsignedMark_nonneg_le hq hκ0 hκ1 hn_pos hK8 hh
      hc0 (by linarith) hMφ hφ hf0 hMg0 hfB hdeg_room hδ1 hS_small hR_small
    have hB1 : (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * modelMeasure κ n hfun * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ≤
        ε / 4 := by
      have h1 : (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * modelMeasure κ n hfun * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ≤
          (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_mod_bd * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le (by positivity)) (by positivity)
      linarith
    have hB2 : M_φ * modelMeasure κ n hfun *
        ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
          ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)))) ≤ ε / 12 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)).trans herr2
    have hB3 :
        M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_φ * modelMeasure κ n hfun * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_φ * modelMeasure κ n hfun * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) ≤ ε / 12 := by
      have ha : M_φ * modelMeasure κ n hfun * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) ≤
          M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)
      have hb : M_φ * modelMeasure κ n hfun * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) ≤
          M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)
      linarith
    linarith
  have hP := hhalf_bd gPos (fun m => by dsimp only [gPos]; split_ifs; exact le_max_right _ _; exact le_rfl)
    fun m => by
      dsimp only [gPos]; split_ifs with hsp
      · exact max_le ((le_abs_self _).trans (hg n hn_pos m hsp.1 hsp.2)) (by positivity)
      · positivity
  have hN := hhalf_bd gNeg (fun m => by dsimp only [gNeg]; split_ifs; exact le_max_right _ _; exact le_rfl)
    fun m => by
      dsimp only [gNeg]; split_ifs with hsp
      · exact max_le ((neg_le_abs _).trans (hg n hn_pos m hsp.1 hsp.2)) (by positivity)
      · positivity
  rw [hdisc_split]
  have htri := abs_sub (directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gPos)
    (directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gNeg)
  linarith

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem far {F : Type} [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F)
    (φ : ℝ → ℝ) (hφ : ∀ t, |φ t| ≤ 1)
    (g : ℝ → ℕ → Multiset ℕ → ℝ)
    (hg : ∀ κ n m, |g κ n m| ≤ (2 : ℝ) ^ m.card) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F (κ ^ 512) n slope h
        (unsignedMarkType n (1/2 - κ ^ 256) φ) (g κ n)) := by
  intro ε hε
  let C : ℝ := 42 * Real.exp (2 * (Fintype.card F : ℝ)) * 1 * (0 + 3 * 1)
  obtain ⟨k, hk, H⟩ := decay_eight (C := C) (r := 1/16) (by unfold C; positivity)
    (by norm_num) (show 0 < ε/2 by linarith)
  refine ⟨min k (1/144), lt_min hk (by norm_num), fun κ hκ hκle => ?_⟩
  obtain ⟨hκk, hκsmall⟩ := le_min_iff.mp hκle
  have hx : 0 < κ ^ 256 := pow_pos hκ 256
  have hxκ : κ ^ 256 ≤ κ := pow_le_of_le_one hκ.le (by linarith) (by decide : 256 ≠ 0)
  have h512 : κ ^ 512 = (κ ^ 256) ^ 2 := (pow_mul κ 256 2)
  dsimp only
  rw [h512]
  clear h512
  generalize κ ^ 256 = x at hx hxκ ⊢
  have hxsmall : x ≤ 1/144 := hxκ.trans hκsmall
  refine fixed_bound hq (M_φ := 1) (C₁ := 0) (C₂ := 1) (c := 1/2 - x)
    (by linarith) (by linarith) zero_le_one le_rfl zero_le_one φ hφ (g κ)
    (fun n _ m _ _ => by simpa only [zero_add, one_mul] using hg κ n m)
    (κ := x^2) (by positivity) (by nlinarith) hε (by nlinarith) ?_
  have he : ((1 / 2 - (1 / 2 - x)) / 16) / x ^ 2 = (1 / 16) / x := by
    field_simp <;> ring
  rw [he, ← pow_mul]
  exact H x hx (hxκ.trans hκk)

end LowerRectSelected
