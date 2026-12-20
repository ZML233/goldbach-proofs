import Conjectures.BrownianBuriedPoints.Avoidance.Wirtinger
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingCarlemanStrip

open MeasureTheory Set Filter Topology Real
open Conjectures.BrownianBuriedPoints.AvoidanceCarleman
open scoped Real

noncomputable section


set_option maxHeartbeats 800000 in
/-- Main Carleman decay theorem: for `C²` subharmonic `g` supported in a bounded open strip `W ⊆ (0, l) × ℝ`
with slice measures `≤ L(x) ≤ 4π` and `∫_0^l L(x) dx ≤ 2π l + 1`, we have
`g(1, y₀) ≤ 5000 * exp(-l / 2)` for every `y₀ : ℝ`. -/
theorem carleman_strip_bound_general {l M : ℝ} (hl : 10 ≤ l) (hM : 1 ≤ M)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M)
    {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_nn : ∀ x, 0 ≤ L x) (hL_le : ∀ x, L x ≤ 4 * Real.pi)
    (hL_slice : ∀ x ∈ Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W} ≤ ENNReal.ofReal (L x))
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_nn : ∀ x y, 0 ≤ g (x, y)) (hg_le1 : ∀ x y, g (x, y) ≤ 1)
    (hg_sub : ∀ x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4), ∀ y, 0 ≤ lap g x y)
    (hg_zero_left : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 4 ∧ ∀ x ≤ ε₀, ∀ y, g (x, y) = 0)
    (hg_supp : ∀ x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4), tsupport (fun y => g (x, y)) ⊆ {y : ℝ | (x, y) ∈ W})
    (y₀ : ℝ) :
    g (1, y₀) ≤ 1024 * Real.exp (-∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (L t + 1 / l)) := by
  have hl_pos : 0 < l := by linarith
  -- Regularized width `L̃(x) = L(x) + 1 / l` so `0 < 1/l ≤ L̃(x) ≤ 4π + 1` everywhere
  let Lt : ℝ → ℝ := fun x => L x + 1 / l
  have hLt_pos : ∀ x, 0 < Lt x := fun x => by
    dsimp [Lt]; linarith [hL_nn x, show (0 : ℝ) < 1 / l by positivity]
  have hLt_ge : ∀ x, 1 / l ≤ Lt x := fun x => by dsimp [Lt]; linarith [hL_nn x]
  have hLt_le : ∀ x, Lt x ≤ 4 * Real.pi + 1 := fun x => by
    dsimp [Lt]
    have : 1 / l ≤ 1 := by rw [div_le_one hl_pos]; linarith
    linarith [hL_le x]
  -- Define slice energy e(x) = ∫_{-M}^M (dx g)^2 + (dy g)^2 dy and cumulative energy E(t) = ∫_0^t e(x) dx
  let e : ℝ → ℝ := fun x => ∫ y in (-M : ℝ)..M, (dx g x y ^ 2 + dy g x y ^ 2)
  let E : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, e x
  have hcont_dx : Continuous (fun p : ℝ × ℝ => dx g p.1 p.2) := (contDiff_dx hg).continuous
  have hcont_dy : Continuous (fun p : ℝ × ℝ => dy g p.1 p.2) := (contDiff_dy hg).continuous
  have hcont_e : Continuous e := by
    have hcont_ig : Continuous (fun p : ℝ × ℝ => dx g p.1 p.2 ^ 2 + dy g p.1 p.2 ^ 2) :=
      (hcont_dx.pow 2).add (hcont_dy.pow 2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_ig (-M) M
  have he_nn : ∀ x, 0 ≤ e x := fun x =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ => by positivity
  have hE_deriv : ∀ t, HasDerivAt E (e t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hcont_e.intervalIntegrable 0 t)
      (hcont_e.stronglyMeasurableAtFilter _ _) hcont_e.continuousAt
  -- Vanishing of g and derivatives at x = 0 and y = ±M
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hg_left⟩ := hg_zero_left
  have hg_zero_x0 : ∀ y, g (0, y) = 0 ∧ dx g 0 y = 0 := by
    intro y
    have hev : (fun u => g (u, y)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [gt_mem_nhds hε₀_pos] with u hu
      exact hg_left u hu.le y
    exact ⟨hev.eq_of_nhds, by simpa [dx] using hev.deriv.eq_of_nhds⟩
  have hg_zero_yM : ∀ x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4),
      g (x, -M) = 0 ∧ g (x, M) = 0 ∧ dy g x (-M) = 0 ∧ dy g x M = 0 := by
    intro x hx
    have hnot1 : -M ∉ tsupport (fun y => g (x, y)) := fun h => by
      have := (hW_sub (hg_supp x hx h)).2; linarith [this.1]
    have hnot2 : M ∉ tsupport (fun y => g (x, y)) := fun h => by
      have := (hW_sub (hg_supp x hx h)).2; linarith [this.2]
    have hev1 : (fun y => g (x, y)) =ᶠ[𝓝 (-M)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot1
    have hev2 : (fun y => g (x, y)) =ᶠ[𝓝 M] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot2
    exact ⟨hev1.eq_of_nhds, hev2.eq_of_nhds,
      by simpa [dy] using hev1.deriv.eq_of_nhds, by simpa [dy] using hev2.deriv.eq_of_nhds⟩
  have hg_zero_yM_all : ∀ x ∈ Set.Icc (0 : ℝ) (l - 3 / 2),
      g (x, -M) = 0 ∧ g (x, M) = 0 ∧ dy g x (-M) = 0 ∧ dy g x M = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      have h1 : ∀ y, g (0, y) = 0 := fun y => (hg_zero_x0 y).1
      have h2 : ∀ y, dy g 0 y = 0 := fun y => by
        have : (fun v => g (0, v)) = 0 := funext h1
        simp [dy, this]
      exact ⟨h1 (-M), h1 M, h2 (-M), h2 M⟩
    · exact hg_zero_yM x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), by linarith [hx.2]⟩
  -- Step A: Energy boundary inequality: for t ∈ (0, l - 3/2], E(t) ≤ ∫_{-M}^M g(t, y) * dx g(t, y) dy
  have hE_le_bdry : ∀ t ∈ Set.Ioc (0 : ℝ) (l - 3 / 2),
      E t ≤ ∫ y in (-M : ℝ)..M, g (t, y) * dx g t y := by
    intro t ht
    -- For each y ∈ [-M, M], ∫_0^t (g * dxx g + (dx g)^2) dx = g(t,y) * dx g(t,y)
    have hx_ibp : ∀ y, ∫ x in (0 : ℝ)..t, (g (x, y) * dxx g x y + dx g x y ^ 2) =
        g (t, y) * dx g t y := by
      intro y
      have hderiv : ∀ x, HasDerivAt (fun u => g (u, y) * dx g u y)
          (g (x, y) * dxx g x y + dx g x y ^ 2) x := by
        intro x
        have h1 : HasDerivAt (fun u => g (u, y)) (dx g x y) x :=
          ((contDiff_slice_x hg y).differentiable (by norm_num) x).hasDerivAt
        have h2 : HasDerivAt (fun u => dx g u y) (dxx g x y) x :=
          (((contDiff_dx hg).comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x).hasDerivAt
        convert h1.mul h2 using 1; ring
      have hcont : Continuous (fun x => g (x, y) * dxx g x y + dx g x y ^ 2) :=
        ((hg.continuous.comp (continuous_id.prodMk continuous_const)).mul
          ((continuous_dxx hg).comp (continuous_id.prodMk continuous_const))).add
          ((hcont_dx.comp (continuous_id.prodMk continuous_const)).pow 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hcont.intervalIntegrable 0 t)
      rw [hftc, (hg_zero_x0 y).1, zero_mul, sub_zero]
    -- For each x ∈ [0, t], ∫_{-M}^M (g * dyy g + (dy g)^2) dy = 0
    have hy_ibp : ∀ x ∈ Set.Icc (0 : ℝ) t,
        ∫ y in (-M : ℝ)..M, (g (x, y) * dyy g x y + dy g x y ^ 2) = 0 := by
      intro x hx
      have hderiv : ∀ y, HasDerivAt (fun v => g (x, v) * dy g x v)
          (g (x, y) * dyy g x y + dy g x y ^ 2) y := by
        intro y
        have h1 : HasDerivAt (fun v => g (x, v)) (dy g x y) y :=
          ((contDiff_slice_y hg x).differentiable (by norm_num) y).hasDerivAt
        have h2 : HasDerivAt (fun v => dy g x v) (dyy g x y) y :=
          (((contDiff_dy hg).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y).hasDerivAt
        convert h1.mul h2 using 1; ring
      have hcont : Continuous (fun y => g (x, y) * dyy g x y + dy g x y ^ 2) :=
        ((hg.continuous.comp (continuous_const.prodMk continuous_id)).mul
          ((continuous_dyy hg).comp (continuous_const.prodMk continuous_id))).add
          ((hcont_dy.comp (continuous_const.prodMk continuous_id)).pow 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
        (hcont.intervalIntegrable (-M) M)
      have hbd := hg_zero_yM_all x ⟨hx.1, hx.2.trans ht.2⟩
      rw [hftc, hbd.1, hbd.2.1, zero_mul, zero_mul, sub_self]
    -- Fubini on [0, t] × [-M, M]
    have hcont_A : Continuous (fun p : ℝ × ℝ => g p * dxx g p.1 p.2 + dx g p.1 p.2 ^ 2) :=
      (hg.continuous.mul (continuous_dxx hg)).add (hcont_dx.pow 2)
    have hcont_B : Continuous (fun p : ℝ × ℝ => g p * dyy g p.1 p.2 + dy g p.1 p.2 ^ 2) :=
      (hg.continuous.mul (continuous_dyy hg)).add (hcont_dy.pow 2)
    have hfub : ∫ x in (0 : ℝ)..t, ∫ y in (-M : ℝ)..M, (g (x, y) * dxx g x y + dx g x y ^ 2) =
        ∫ y in (-M : ℝ)..M, ∫ x in (0 : ℝ)..t, (g (x, y) * dxx g x y + dx g x y ^ 2) :=
      intervalIntegral_swap_continuous hcont_A ht.1.le (by linarith)
    have hsum : ∫ x in (0 : ℝ)..t, ∫ y in (-M : ℝ)..M,
          (g (x, y) * lap g x y + (dx g x y ^ 2 + dy g x y ^ 2)) =
        ∫ y in (-M : ℝ)..M, g (t, y) * dx g t y := by
      have hrew : ∀ x y, g (x, y) * lap g x y + (dx g x y ^ 2 + dy g x y ^ 2) =
          (g (x, y) * dxx g x y + dx g x y ^ 2) + (g (x, y) * dyy g x y + dy g x y ^ 2) := by
        intro x y; dsimp [lap]; ring
      simp_rw [hrew]
      have hadd_y : ∀ x, ∫ y in (-M : ℝ)..M,
            ((g (x, y) * dxx g x y + dx g x y ^ 2) + (g (x, y) * dyy g x y + dy g x y ^ 2)) =
          (∫ y in (-M : ℝ)..M, (g (x, y) * dxx g x y + dx g x y ^ 2)) +
          (∫ y in (-M : ℝ)..M, (g (x, y) * dyy g x y + dy g x y ^ 2)) := fun x =>
        intervalIntegral.integral_add
          ((hcont_A.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
          ((hcont_B.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      simp_rw [hadd_y]
      rw [intervalIntegral.integral_add
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_A (-M) M).intervalIntegrable _ _)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_B (-M) M).intervalIntegrable _ _)]
      have hzero_B : ∫ x in (0 : ℝ)..t, ∫ y in (-M : ℝ)..M, (g (x, y) * dyy g x y + dy g x y ^ 2) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
          rw [Set.uIcc_of_le ht.1.le] at hx; exact hy_ibp x hx]
        simp
      rw [hzero_B, add_zero, hfub]
      simp_rw [hx_ibp]
    -- Since g * lap g ≥ 0 on (0, t) × [-M, M], E(t) ≤ RHS
    rw [← hsum]
    refine intervalIntegral.integral_mono_on ht.1.le (hcont_e.intervalIntegrable _ _) ?_ ?_
    · have hcont_tot : Continuous (fun p : ℝ × ℝ =>
          g p * lap g p.1 p.2 + (dx g p.1 p.2 ^ 2 + dy g p.1 p.2 ^ 2)) :=
        (hg.continuous.mul ((continuous_dxx hg).add (continuous_dyy hg))).add
          ((hcont_dx.pow 2).add (hcont_dy.pow 2))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_tot (-M) M).intervalIntegrable _ _
    · intro x hx
      refine intervalIntegral.integral_mono_on (by linarith)
        (((hcont_dx.comp (continuous_const.prodMk continuous_id)).pow 2 |>.add
          ((hcont_dy.comp (continuous_const.prodMk continuous_id)).pow 2)).intervalIntegrable _ _)
        (((hg.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (((continuous_dxx hg).comp (continuous_const.prodMk continuous_id)).add
           ((continuous_dyy hg).comp (continuous_const.prodMk continuous_id))) |>.add
          (((hcont_dx.comp (continuous_const.prodMk continuous_id)).pow 2).add
           ((hcont_dy.comp (continuous_const.prodMk continuous_id)).pow 2))).intervalIntegrable _ _) ?_
      intro y _
      by_cases hx0 : x = 0
      · subst hx0; simp [(hg_zero_x0 y).1]
      · have hxl : x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4) :=
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), by linarith [hx.2, ht.2]⟩
        linarith [mul_nonneg (hg_nn x y) (hg_sub x hxl y)]
  -- Step B: Carleman differential inequality: for t ∈ (0, l - 3/2], 2π E(t) ≤ Lt(t) * e(t)
  have hCarl_ode : ∀ t ∈ Set.Ioc (0 : ℝ) (l - 3 / 2), 2 * Real.pi * E t ≤ Lt t * e t := by
    intro t ht
    have htl : t ∈ Set.Ioo (0 : ℝ) (l - 5 / 4) := ⟨ht.1, by linarith [ht.2]⟩
    have hU_open : IsOpen {y : ℝ | (t, y) ∈ W} :=
      hW_open.preimage (continuous_const.prodMk continuous_id)
    have hU_sub : {y : ℝ | (t, y) ∈ W} ⊆ Set.Ioo (-M) M := fun y hy => (hW_sub hy).2
    have hU_bdd : Bornology.IsBounded {y : ℝ | (t, y) ∈ W} :=
      Metric.isBounded_Ioo (-M) M |>.subset hU_sub
    have hvol : volume {y : ℝ | (t, y) ∈ W} ≤ ENNReal.ofReal (Lt t) :=
      (hL_slice t ⟨ht.1, by linarith [ht.2]⟩).trans
        (ENNReal.ofReal_le_ofReal (by dsimp [Lt]; linarith [show (0 : ℝ) < 1 / l by positivity]))
    have hwirt := wirtinger_open hU_open hU_bdd (hLt_pos t) hvol
      ((contDiff_slice_y hg t).of_le (by norm_num)) (hg_supp t htl) (by linarith) hU_sub
    -- AM-GM: g(t,y) * dx g(t,y) ≤ (π / (2 Lt)) g^2 + (Lt / (2π)) (dx g)^2
    have hpt : ∀ y, g (t, y) * dx g t y ≤
        (Real.pi / (2 * Lt t)) * g (t, y) ^ 2 + (Lt t / (2 * Real.pi)) * dx g t y ^ 2 := by
      intro y
      have hpos1 : 0 < Real.pi / Lt t := div_pos Real.pi_pos (hLt_pos t)
      have hsq : 0 ≤ (Real.sqrt (Real.pi / Lt t) * g (t, y) -
          Real.sqrt (Lt t / Real.pi) * dx g t y) ^ 2 := sq_nonneg _
      have hmul_sq : Real.sqrt (Real.pi / Lt t) * Real.sqrt (Lt t / Real.pi) = 1 := by
        rw [← Real.sqrt_mul hpos1.le]
        have : Real.pi / Lt t * (Lt t / Real.pi) = 1 := by
          field_simp [Real.pi_ne_zero, (hLt_pos t).ne']
        rw [this, Real.sqrt_one]
      have hs1 : Real.sqrt (Real.pi / Lt t) ^ 2 = Real.pi / Lt t := Real.sq_sqrt hpos1.le
      have hs2 : Real.sqrt (Lt t / Real.pi) ^ 2 = Lt t / Real.pi :=
        Real.sq_sqrt (div_nonneg (hLt_pos t).le Real.pi_pos.le)
      have hexp : (Real.sqrt (Real.pi / Lt t) * g (t, y) - Real.sqrt (Lt t / Real.pi) * dx g t y) ^ 2 =
          (Real.pi / Lt t) * g (t, y) ^ 2 - 2 * (g (t, y) * dx g t y) +
          (Lt t / Real.pi) * dx g t y ^ 2 := by
        linear_combination g (t, y) ^ 2 * hs1 + dx g t y ^ 2 * hs2 - 2 * g (t, y) * dx g t y * hmul_sq
      have h2 : 0 ≤ (Real.pi / Lt t) * g (t, y) ^ 2 - 2 * (g (t, y) * dx g t y) +
          (Lt t / Real.pi) * dx g t y ^ 2 := by linarith [hsq, hexp]
      have h3 : (Real.pi / Lt t) * g (t, y) ^ 2 = 2 * ((Real.pi / (2 * Lt t)) * g (t, y) ^ 2) := by ring
      have h4 : (Lt t / Real.pi) * dx g t y ^ 2 = 2 * ((Lt t / (2 * Real.pi)) * dx g t y ^ 2) := by ring
      linarith [h2, h3, h4]
    have hcont_g2 : Continuous (fun y => g (t, y) ^ 2) :=
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
    have hcont_dx2 : Continuous (fun y => dx g t y ^ 2) :=
      (hcont_dx.comp (continuous_const.prodMk continuous_id)).pow 2
    have hcont_dy2 : Continuous (fun y => dy g t y ^ 2) :=
      (hcont_dy.comp (continuous_const.prodMk continuous_id)).pow 2
    have hbd_int : ∫ y in (-M : ℝ)..M, g (t, y) * dx g t y ≤
        (Real.pi / (2 * Lt t)) * (∫ y in (-M : ℝ)..M, g (t, y) ^ 2) +
        (Lt t / (2 * Real.pi)) * (∫ y in (-M : ℝ)..M, dx g t y ^ 2) := by
      calc ∫ y in (-M : ℝ)..M, g (t, y) * dx g t y
          ≤ ∫ y in (-M : ℝ)..M, ((Real.pi / (2 * Lt t)) * g (t, y) ^ 2 +
              (Lt t / (2 * Real.pi)) * dx g t y ^ 2) :=
            intervalIntegral.integral_mono_on (by linarith)
              (((hg.continuous.comp (continuous_const.prodMk continuous_id)).mul
                (hcont_dx.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
              ((continuous_const.mul hcont_g2 |>.add (continuous_const.mul hcont_dx2)).intervalIntegrable _ _)
              fun y _ => hpt y
        _ = (Real.pi / (2 * Lt t)) * (∫ y in (-M : ℝ)..M, g (t, y) ^ 2) +
            (Lt t / (2 * Real.pi)) * (∫ y in (-M : ℝ)..M, dx g t y ^ 2) := by
          have hi1 : IntervalIntegrable (fun y => (Real.pi / (2 * Lt t)) * g (t, y) ^ 2) volume (-M) M :=
            (hcont_g2.intervalIntegrable _ _).const_mul _
          have hi2 : IntervalIntegrable (fun y => (Lt t / (2 * Real.pi)) * dx g t y ^ 2) volume (-M) M :=
            (hcont_dx2.intervalIntegrable _ _).const_mul _
          rw [intervalIntegral.integral_add hi1 hi2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcomb : E t ≤ (Lt t / (2 * Real.pi)) * e t := by
      have hwirt' : (Real.pi / (2 * Lt t)) * (∫ y in (-M : ℝ)..M, g (t, y) ^ 2) ≤
          (Lt t / (2 * Real.pi)) * (∫ y in (-M : ℝ)..M, dy g t y ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hwirt (show 0 ≤ Real.pi / (2 * Lt t) by
          exact div_nonneg Real.pi_pos.le (mul_nonneg (by norm_num) (hLt_pos t).le))
        have hcoef : Real.pi / (2 * Lt t) * (Lt t / Real.pi) ^ 2 = Lt t / (2 * Real.pi) := by
          field_simp [Real.pi_ne_zero, (hLt_pos t).ne']
        have hdy_eq : (fun y => deriv (fun v => g (t, v)) y ^ 2) = fun y => dy g t y ^ 2 := rfl
        rw [hdy_eq, ← mul_assoc, hcoef] at hmul
        exact hmul
      have he_eq : e t = (∫ y in (-M : ℝ)..M, dx g t y ^ 2) + (∫ y in (-M : ℝ)..M, dy g t y ^ 2) :=
        intervalIntegral.integral_add (hcont_dx2.intervalIntegrable _ _) (hcont_dy2.intervalIntegrable _ _)
      calc E t ≤ ∫ y in (-M : ℝ)..M, g (t, y) * dx g t y := hE_le_bdry t ht
        _ ≤ (Real.pi / (2 * Lt t)) * (∫ y in (-M : ℝ)..M, g (t, y) ^ 2) +
            (Lt t / (2 * Real.pi)) * (∫ y in (-M : ℝ)..M, dx g t y ^ 2) := hbd_int
        _ ≤ (Lt t / (2 * Real.pi)) * (∫ y in (-M : ℝ)..M, dy g t y ^ 2) +
            (Lt t / (2 * Real.pi)) * (∫ y in (-M : ℝ)..M, dx g t y ^ 2) := by linarith
        _ = (Lt t / (2 * Real.pi)) * e t := by rw [he_eq]; ring
    have := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 * Real.pi by positivity)
    have hcancel : 2 * Real.pi * (Lt t / (2 * Real.pi) * e t) = Lt t * e t := by
      field_simp [Real.pi_ne_zero]
    linarith
  -- Step C: Caccioppoli upper bound `E(l - 5/2) ≤ 64 * π`
  have hCacc : E (l - 5 / 2) ≤ 64 * Real.pi := by
    let a : ℝ := l - 5 / 2
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have ha1_lt : a + 1 < l - 5 / 4 := by dsimp [a]; linarith
    let χ : ℝ → ℝ := hcut a
    let χ' : ℝ → ℝ := hcutDeriv a
    -- For every y, ∫_0^{a+1} (χ^2 g dxx g + (χ^2 g)' dx g) dx = 0
    have hx_cacc : ∀ y,
        ∫ x in (0 : ℝ)..(a + 1),
          (χ x ^ 2 * g (x, y) * dxx g x y +
           (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) = 0 := by
      intro y
      have hderiv : ∀ x, HasDerivAt (fun u => χ u ^ 2 * g (u, y) * dx g u y)
          (χ x ^ 2 * g (x, y) * dxx g x y +
           (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) x := by
        intro x
        have hχ : HasDerivAt χ (χ' x) x := hasDerivAt_hcut a x
        have hχ2 : HasDerivAt (fun u => χ u ^ 2) (2 * χ x * χ' x) x := by
          simpa [mul_comm, mul_assoc, mul_left_comm] using hχ.fun_pow 2
        have hg1 : HasDerivAt (fun u => g (u, y)) (dx g x y) x :=
          ((contDiff_slice_x hg y).differentiable (by norm_num) x).hasDerivAt
        have hg2 : HasDerivAt (fun u => dx g u y) (dxx g x y) x :=
          (((contDiff_dx hg).comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x).hasDerivAt
        convert (hχ2.fun_mul hg1).fun_mul hg2 using 1; ring
      have hcont_χ : Continuous χ :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hcut a x).continuousAt
      have hcont_χ' : Continuous χ' := continuous_hcutDeriv a
      have hcont : Continuous (fun x => χ x ^ 2 * g (x, y) * dxx g x y +
           (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) := by
        have h1 : Continuous (fun x => g (x, y)) := hg.continuous.comp (continuous_id.prodMk continuous_const)
        have h2 : Continuous (fun x => dx g x y) := hcont_dx.comp (continuous_id.prodMk continuous_const)
        have h3 : Continuous (fun x => dxx g x y) := (continuous_dxx hg).comp (continuous_id.prodMk continuous_const)
        fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hcont.intervalIntegrable 0 (a + 1))
      rw [hftc]
      simp [χ, hcut_eq_zero_of_ge le_rfl, (hg_zero_x0 y).1]
    -- For every x ∈ [0, a + 1], ∫_{-M}^M χ(x)^2 * (g dyy g + (dy g)^2) dy = 0
    have hy_cacc : ∀ x ∈ Set.Icc (0 : ℝ) (a + 1),
        ∫ y in (-M : ℝ)..M, χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2) = 0 := by
      intro x hx
      rw [intervalIntegral.integral_const_mul]
      have hderiv : ∀ y, HasDerivAt (fun v => g (x, v) * dy g x v)
          (g (x, y) * dyy g x y + dy g x y ^ 2) y := by
        intro y
        have h1 : HasDerivAt (fun v => g (x, v)) (dy g x y) y :=
          ((contDiff_slice_y hg x).differentiable (by norm_num) y).hasDerivAt
        have h2 : HasDerivAt (fun v => dy g x v) (dyy g x y) y :=
          (((contDiff_dy hg).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y).hasDerivAt
        convert h1.mul h2 using 1; ring
      have hcont : Continuous (fun y => g (x, y) * dyy g x y + dy g x y ^ 2) :=
        ((hg.continuous.comp (continuous_const.prodMk continuous_id)).mul
          ((continuous_dyy hg).comp (continuous_const.prodMk continuous_id))).add
          ((hcont_dy.comp (continuous_const.prodMk continuous_id)).pow 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
        (hcont.intervalIntegrable (-M) M)
      have hbd := hg_zero_yM_all x ⟨hx.1, by dsimp [a] at hx; linarith [hx.2]⟩
      rw [hftc, hbd.1, hbd.2.1]; simp
    have hcont_χ : Continuous χ := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hcut a x).continuousAt
    have hcont_χ' : Continuous χ' := continuous_hcutDeriv a
    have hcont_P : Continuous (fun p : ℝ × ℝ =>
        χ p.1 ^ 2 * g p * dxx g p.1 p.2 +
        (2 * χ p.1 * χ' p.1 * g p + χ p.1 ^ 2 * dx g p.1 p.2) * dx g p.1 p.2) := by
      have h1 := hg.continuous
      have h2 := continuous_dxx hg
      fun_prop
    have hcont_Q : Continuous (fun p : ℝ × ℝ =>
        χ p.1 ^ 2 * (g p * dyy g p.1 p.2 + dy g p.1 p.2 ^ 2)) := by
      have h1 := hg.continuous
      have h2 := continuous_dyy hg
      fun_prop
    have hfub : ∫ x in (0 : ℝ)..(a + 1), ∫ y in (-M : ℝ)..M,
          (χ x ^ 2 * g (x, y) * dxx g x y +
           (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) = 0 := by
      rw [intervalIntegral_swap_continuous hcont_P (by linarith) (by linarith)]
      simp_rw [hx_cacc]; simp
    have hzeroQ : ∫ x in (0 : ℝ)..(a + 1), ∫ y in (-M : ℝ)..M,
          χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx; exact hy_cacc x hx]
      simp
    -- Pointwise inequality: (1/2) χ^2 (dx^2 + dy^2) ≤ (P + Q) + 2 (χ')^2 g^2 (using χ^2 g lap g ≥ 0)
    have hpt_cacc : ∀ x ∈ Set.Icc (0 : ℝ) (a + 1), ∀ y,
        (1 / 2 : ℝ) * χ x ^ 2 * (dx g x y ^ 2 + dy g x y ^ 2) ≤
          (χ x ^ 2 * g (x, y) * dxx g x y +
           (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) +
          χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2) +
          2 * (χ' x * g (x, y)) ^ 2 := by
      intro x hx y
      have hlap_nn : 0 ≤ χ x ^ 2 * g (x, y) * lap g x y := by
        by_cases hx0 : x = 0
        · subst hx0; simp [(hg_zero_x0 y).1]
        · exact mul_nonneg (mul_nonneg (sq_nonneg _) (hg_nn x y))
            (hg_sub x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), by linarith [hx.2, ha1_lt]⟩ y)
      have hsq : 0 ≤ (χ x * dx g x y / Real.sqrt 2 + Real.sqrt 2 * χ' x * g (x, y)) ^ 2 := sq_nonneg _
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsub_id : (χ x ^ 2 * g (x, y) * dxx g x y +
           (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) +
          χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2) +
          2 * (χ' x * g (x, y)) ^ 2 -
          (1 / 2 : ℝ) * χ x ^ 2 * (dx g x y ^ 2 + dy g x y ^ 2) =
          χ x ^ 2 * g (x, y) * lap g x y +
          (1 / 2 : ℝ) * χ x ^ 2 * dy g x y ^ 2 +
          ((1 / 2 : ℝ) * (χ x * dx g x y) ^ 2 + 2 * χ x * χ' x * g (x, y) * dx g x y +
           2 * (χ' x * g (x, y)) ^ 2) := by dsimp [lap]; ring
      have hquad : 0 ≤ (1 / 2 : ℝ) * (χ x * dx g x y) ^ 2 + 2 * χ x * χ' x * g (x, y) * dx g x y +
          2 * (χ' x * g (x, y)) ^ 2 := by
        have : (1 / 2 : ℝ) * (χ x * dx g x y) ^ 2 + 2 * χ x * χ' x * g (x, y) * dx g x y +
            2 * (χ' x * g (x, y)) ^ 2 =
            (1 / 2 : ℝ) * (χ x * dx g x y + 2 * χ' x * g (x, y)) ^ 2 := by ring
        rw [this]; positivity
      linarith [hlap_nn, hquad, show 0 ≤ (1 / 2 : ℝ) * χ x ^ 2 * dy g x y ^ 2 by positivity]
    -- Integrate hpt_cacc over [0, a + 1] × [-M, M]
    have hcont_L : Continuous (fun p : ℝ × ℝ => (1 / 2 : ℝ) * χ p.1 ^ 2 * (dx g p.1 p.2 ^ 2 + dy g p.1 p.2 ^ 2)) := by
      fun_prop
    have hcont_R3 : Continuous (fun p : ℝ × ℝ => 2 * (χ' p.1 * g p) ^ 2) := by
      have := hg.continuous; fun_prop
    have hint_cacc : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(a + 1), χ x ^ 2 * e x ≤
        ∫ x in (0 : ℝ)..(a + 1), ∫ y in (-M : ℝ)..M, 2 * (χ' x * g (x, y)) ^ 2 := by
      have h1 : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(a + 1), χ x ^ 2 * e x =
          ∫ x in (0 : ℝ)..(a + 1), ∫ y in (-M : ℝ)..M,
            (1 / 2 : ℝ) * χ x ^ 2 * (dx g x y ^ 2 + dy g x y ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext x
        dsimp [e]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1; ext y; ring
      rw [h1]
      have hmono_int : ∫ x in (0 : ℝ)..(a + 1), ∫ y in (-M : ℝ)..M,
            (1 / 2 : ℝ) * χ x ^ 2 * (dx g x y ^ 2 + dy g x y ^ 2) ≤
          ∫ x in (0 : ℝ)..(a + 1), ∫ y in (-M : ℝ)..M,
            ((χ x ^ 2 * g (x, y) * dxx g x y +
              (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) +
             χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2) +
             2 * (χ' x * g (x, y)) ^ 2) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_L (-M) M).intervalIntegrable _ _)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            ((hcont_P.add hcont_Q).add hcont_R3) (-M) M).intervalIntegrable _ _) ?_
        intro x hx
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hcont_L.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
          ((((hcont_P.add hcont_Q).add hcont_R3).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) ?_
        intro y _
        exact hpt_cacc x hx y
      refine hmono_int.trans_eq ?_
      have hsplit_y : ∀ x, ∫ y in (-M : ℝ)..M,
            ((χ x ^ 2 * g (x, y) * dxx g x y +
              (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) +
             χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2) +
             2 * (χ' x * g (x, y)) ^ 2) =
          (∫ y in (-M : ℝ)..M, (χ x ^ 2 * g (x, y) * dxx g x y +
              (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y)) +
          (∫ y in (-M : ℝ)..M, χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2)) +
          (∫ y in (-M : ℝ)..M, 2 * (χ' x * g (x, y)) ^ 2) := by
        intro x
        have hiP : IntervalIntegrable (fun y => χ x ^ 2 * g (x, y) * dxx g x y +
            (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y) volume (-M) M :=
          (hcont_P.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hiQ : IntervalIntegrable (fun y => χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2)) volume (-M) M :=
          (hcont_Q.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hiR : IntervalIntegrable (fun y => 2 * (χ' x * g (x, y)) ^ 2) volume (-M) M :=
          (hcont_R3.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add (hiP.add hiQ) hiR, intervalIntegral.integral_add hiP hiQ]
      simp_rw [hsplit_y]
      have hIP : IntervalIntegrable (fun x => ∫ y in (-M : ℝ)..M,
          (χ x ^ 2 * g (x, y) * dxx g x y + (2 * χ x * χ' x * g (x, y) + χ x ^ 2 * dx g x y) * dx g x y))
          volume 0 (a + 1) :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_P (-M) M).intervalIntegrable _ _
      have hIQ : IntervalIntegrable (fun x => ∫ y in (-M : ℝ)..M,
          χ x ^ 2 * (g (x, y) * dyy g x y + dy g x y ^ 2)) volume 0 (a + 1) :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_Q (-M) M).intervalIntegrable _ _
      have hIR : IntervalIntegrable (fun x => ∫ y in (-M : ℝ)..M,
          2 * (χ' x * g (x, y)) ^ 2) volume 0 (a + 1) :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_R3 (-M) M).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hIP.add hIQ) hIR, intervalIntegral.integral_add hIP hIQ,
        hfub, hzeroQ, add_zero, zero_add]
    -- Bound LHS from below by (1/2) E(a)
    have hE_le_chi : E a ≤ ∫ x in (0 : ℝ)..(a + 1), χ x ^ 2 * e x := by
      have h1 : E a = ∫ x in (0 : ℝ)..a, χ x ^ 2 * e x := by
        dsimp [E]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le ha_pos.le] at hx
        simp [χ, hcut_eq_one_of_le hx.2]
      have hi1 : IntervalIntegrable (fun x => χ x ^ 2 * e x) volume 0 a :=
        ((hcont_χ.pow 2).mul hcont_e).intervalIntegrable 0 a
      have hi2 : IntervalIntegrable (fun x => χ x ^ 2 * e x) volume a (a + 1) :=
        ((hcont_χ.pow 2).mul hcont_e).intervalIntegrable a (a + 1)
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hnn2 : 0 ≤ ∫ x in a..(a + 1), χ x ^ 2 * e x :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ => mul_nonneg (sq_nonneg _) (he_nn x)
      linarith
    -- Bound RHS from above: for x ≤ a, χ'(x) = 0; for x ∈ (a, a+1], ∫_{-M}^M 2 (χ' g)^2 ≤ 8 * 4π = 32π
    have hRHS_le : ∫ x in (0 : ℝ)..(a + 1), ∫ y in (-M : ℝ)..M, 2 * (χ' x * g (x, y)) ^ 2 ≤ 32 * Real.pi := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_R3 (-M) M).intervalIntegrable 0 a)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_R3 (-M) M).intervalIntegrable a (a + 1))]
      have h0a : ∫ x in (0 : ℝ)..a, ∫ y in (-M : ℝ)..M, 2 * (χ' x * g (x, y)) ^ 2 = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
          rw [Set.uIcc_of_le ha_pos.le] at hx
          have : χ' x = 0 := by simp [χ', hcutDeriv, hx.2]
          simp [this]]
        simp
      rw [h0a, zero_add]
      have hslice_le : ∀ x ∈ Set.Icc a (a + 1),
          ∫ y in (-M : ℝ)..M, 2 * (χ' x * g (x, y)) ^ 2 ≤ 32 * Real.pi := by
        intro x hx
        have hxl : x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4) := ⟨by linarith [hx.1], by linarith [hx.2, ha1_lt]⟩
        set Sx : Set ℝ := {y : ℝ | (x, y) ∈ W}
        have hSx_open : IsOpen Sx := hW_open.preimage (continuous_const.prodMk continuous_id)
        have hSx_vol : volume Sx ≤ ENNReal.ofReal (4 * Real.pi) :=
          (hL_slice x ⟨hxl.1, by linarith [hxl.2]⟩).trans (ENNReal.ofReal_le_ofReal (hL_le x))
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hpt_le : ∀ y ∈ Set.Ioc (-M) M,
            2 * (χ' x * g (x, y)) ^ 2 ≤ Sx.indicator (fun _ => (8 : ℝ)) y := by
          intro y _
          by_cases hy : y ∈ Sx
          · rw [Set.indicator_of_mem hy]
            have h1 : |χ' x| ≤ 2 := abs_hcutDeriv_le_two a x
            have h2 : |g (x, y)| ≤ 1 := by rw [abs_of_nonneg (hg_nn x y)]; exact hg_le1 x y
            have h3 : (χ' x) ^ 2 ≤ 4 := by
              have hsq : |χ' x| ^ 2 = (χ' x) ^ 2 := sq_abs (χ' x)
              nlinarith [h1, abs_nonneg (χ' x), hsq]
            have h4 : g (x, y) ^ 2 ≤ 1 := by nlinarith [hg_nn x y, hg_le1 x y]
            have h5 : (χ' x * g (x, y)) ^ 2 = (χ' x) ^ 2 * g (x, y) ^ 2 := mul_pow _ _ 2
            nlinarith [sq_nonneg (χ' x), sq_nonneg (g (x, y)), h3, h4, h5]
          · rw [Set.indicator_of_notMem hy]
            have hnot : y ∉ tsupport (fun v => g (x, v)) := fun h => hy (hg_supp x hxl h)
            have hg0 : g (x, y) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
            simp [hg0]
        have hint_ind : IntegrableOn (Sx.indicator (fun _ => (8 : ℝ))) (Set.Ioc (-M) M) volume :=
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator hSx_open.measurableSet
        calc ∫ y in Set.Ioc (-M) M, 2 * (χ' x * g (x, y)) ^ 2
            ≤ ∫ y in Set.Ioc (-M) M, Sx.indicator (fun _ => (8 : ℝ)) y :=
              setIntegral_mono_on
                ((hcont_R3.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
                hint_ind measurableSet_Ioc hpt_le
          _ ≤ ∫ y : ℝ, Sx.indicator (fun _ => (8 : ℝ)) y := by
              refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun y =>
                Set.indicator_nonneg (fun _ _ => by norm_num) y)
              have hfin : volume Sx < ⊤ := hSx_vol.trans_lt ENNReal.ofReal_lt_top
              exact (integrableOn_const hfin.ne).integrable_indicator hSx_open.measurableSet
          _ = 8 * (volume Sx).toReal := by
              rw [integral_indicator hSx_open.measurableSet, setIntegral_const, smul_eq_mul,
                Measure.real, mul_comm]
          _ ≤ 8 * (4 * Real.pi) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact (ENNReal.toReal_le_toReal (hSx_vol.trans_lt ENNReal.ofReal_lt_top).ne
                ENNReal.ofReal_ne_top).mpr hSx_vol |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
          _ = 32 * Real.pi := by ring
      calc ∫ x in a..(a + 1), ∫ y in (-M : ℝ)..M, 2 * (χ' x * g (x, y)) ^ 2
          ≤ ∫ x in a..(a + 1), (32 * Real.pi : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith)
              ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_R3 (-M) M).intervalIntegrable _ _)
              intervalIntegrable_const hslice_le
        _ = 32 * Real.pi := by simp
    linarith
  -- Step D: Bound `g (1, y₀)` by `(128 / √π) * √(E (3/2))` via subharmonic mean value + Wirtinger
  have hg1_le_E : g (1, y₀) ≤ (128 / Real.sqrt Real.pi) * Real.sqrt (E (3 / 2)) := by
    have hsmv := subharmonic_mean_value_disk hg (x₀ := 1) (y₀ := y₀) (r := 1 / 2) (by norm_num)
      (fun x y hxy => by
        have hx1 : |x - 1| ≤ 1 / 2 := by nlinarith [sq_abs (x - 1), sq_nonneg (y - y₀)]
        exact hg_sub x ⟨by linarith [(abs_le.mp hx1).1], by linarith [(abs_le.mp hx1).2]⟩ y)
      hg_nn
    -- For every x ∈ [1/2, 3/2], ∫_{y₀-1/2}^{y₀+1/2} g(x,y) dy ≤ ∫_{-M}^M g(x,y) dy ≤ 8 √(π * e x)
    have hslice_g : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        ∫ y in (y₀ - 1 / 2)..(y₀ + 1 / 2), g (x, y) ≤ 8 * Real.sqrt (Real.pi * e x) := by
      intro x hx
      have hxl : x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      set Sx : Set ℝ := {y : ℝ | (x, y) ∈ W}
      have hSx_open : IsOpen Sx := hW_open.preimage (continuous_const.prodMk continuous_id)
      have hSx_sub : Sx ⊆ Set.Ioo (-M) M := fun y hy => (hW_sub hy).2
      have hSx_bdd : Bornology.IsBounded Sx := (Metric.isBounded_Ioo (-M) M).subset hSx_sub
      have hSx_vol : volume Sx ≤ ENNReal.ofReal (4 * Real.pi) :=
        (hL_slice x ⟨hxl.1, by linarith [hxl.2]⟩).trans (ENNReal.ofReal_le_ofReal (hL_le x))
      have hwirt := wirtinger_open hSx_open hSx_bdd (by positivity : (0 : ℝ) < 4 * Real.pi)
        hSx_vol ((contDiff_slice_y hg x).of_le (by norm_num)) (hg_supp x hxl) (by linarith) hSx_sub
      -- First: ∫_{y₀-1/2}^{y₀+1/2} g(x,y) dy ≤ ∫_{-M}^M g(x,y) dy
      have hg_sub_M : ∫ y in (y₀ - 1 / 2)..(y₀ + 1 / 2), g (x, y) ≤ ∫ y in (-M : ℝ)..M, g (x, y) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        have hcont_gy : Continuous (fun y => g (x, y)) :=
          hg.continuous.comp (continuous_const.prodMk continuous_id)
        have h_eq_Sx : ∫ y in Set.Ioc (-M) M, g (x, y) = ∫ y in Sx, g (x, y) := by
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (f := fun y => g (x, y))
            measurableSet_Ioc.nullMeasurableSet
            (hSx_sub.trans Set.Ioo_subset_Ioc_self) ?_
          filter_upwards with y hy
          have hnot : y ∉ tsupport (fun v => g (x, v)) := fun h => hy.2 (hg_supp x hxl h)
          exact (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
        have h_eq_int : ∫ y in Set.Ioc (y₀ - 1 / 2) (y₀ + 1 / 2), g (x, y) =
            ∫ y in Set.Ioc (y₀ - 1 / 2) (y₀ + 1 / 2) ∩ Sx, g (x, y) := by
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (f := fun y => g (x, y))
            measurableSet_Ioc.nullMeasurableSet Set.inter_subset_left ?_
          filter_upwards with y ⟨hy1, hy2⟩
          have hnot : y ∉ Sx := fun h => hy2 ⟨hy1, h⟩
          have hnot2 : y ∉ tsupport (fun v => g (x, v)) := fun h => hnot (hg_supp x hxl h)
          exact (notMem_tsupport_iff_eventuallyEq.mp hnot2).eq_of_nhds
        rw [h_eq_Sx, h_eq_int]
        refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun y => hg_nn x y)
          (Filter.Eventually.of_forall Set.inter_subset_right)
        exact (hcont_gy.integrableOn_Ioc (a := -M) (b := M)).mono_set
          (hSx_sub.trans Set.Ioo_subset_Ioc_self)
      -- Second: Cauchy-Schwarz on Sx: (∫_Sx g)^2 ≤ (volume Sx).toReal * ∫_Sx g^2 ≤ 4π * ∫_{-M}^M g^2
      have hcs : ∫ y in (-M : ℝ)..M, g (x, y) ≤
          Real.sqrt (4 * Real.pi) * Real.sqrt (∫ y in (-M : ℝ)..M, g (x, y) ^ 2) := by
        -- AM-GM with parameter c > 0, or directly: for all c > 0, g ≤ (c/2) 1_Sx + (1/(2c)) g^2
        set I2 : ℝ := ∫ y in (-M : ℝ)..M, g (x, y) ^ 2
        have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg (by linarith) fun y _ => sq_nonneg _
        by_cases hI2_0 : I2 = 0
        · have hzero : ∫ y in (-M : ℝ)..M, g (x, y) = 0 := by
            have hcont_gy : Continuous (fun y => g (x, y)) :=
              hg.continuous.comp (continuous_const.prodMk continuous_id)
            have h0 : ∀ y ∈ Set.Icc (-M) M, g (x, y) ^ 2 = 0 := by
              intro y hy
              by_contra hne
              have hpos : 0 < g (x, y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
              have hlt : 0 < ∫ v in (-M : ℝ)..M, g (x, v) ^ 2 :=
                intervalIntegral.integral_pos (by linarith) (hcont_gy.pow 2).continuousOn
                  (fun v _ => sq_nonneg _) ⟨y, hy, hpos⟩
              linarith
            rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => by
              rw [Set.uIcc_of_le (by linarith)] at hy
              exact sq_eq_zero_iff.mp (h0 y hy)]
            simp
          rw [hzero]; positivity
        · have hI2_pos : 0 < I2 := lt_of_le_of_ne hI2_nn (Ne.symm hI2_0)
          set c : ℝ := Real.sqrt (I2 / (4 * Real.pi))
          have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
          have hpt : ∀ y ∈ Set.Ioc (-M) M,
              g (x, y) ≤ Sx.indicator (fun _ => c / 2) y + (1 / (2 * c)) * g (x, y) ^ 2 := by
            intro y _
            by_cases hy : y ∈ Sx
            · rw [Set.indicator_of_mem hy]
              have hsq : 0 ≤ (Real.sqrt c - g (x, y) / Real.sqrt c) ^ 2 := sq_nonneg _
              have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
              have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
              have hdiv_sq : (g (x, y) / Real.sqrt c) ^ 2 = g (x, y) ^ 2 / c := by
                rw [div_pow, hsqc]
              have hcross : Real.sqrt c * (g (x, y) / Real.sqrt c) = g (x, y) :=
                mul_div_cancel₀ _ hne
              have hexp : 0 ≤ c - 2 * g (x, y) + g (x, y) ^ 2 / c := by
                nlinarith [hsq, hsqc, hdiv_sq, hcross]
              have hdiv2 : g (x, y) ^ 2 / c / 2 = 1 / (2 * c) * g (x, y) ^ 2 := by ring
              linarith
            · rw [Set.indicator_of_notMem hy]
              have hnot : y ∉ tsupport (fun v => g (x, v)) := fun h => hy (hg_supp x hxl h)
              have hg0 : g (x, y) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
              simp [hg0]
          rw [intervalIntegral.integral_of_le (by linarith)]
          have hcont_gy : Continuous (fun y => g (x, y)) :=
            hg.continuous.comp (continuous_const.prodMk continuous_id)
          have hint_ind : IntegrableOn (Sx.indicator (fun _ => c / 2)) (Set.Ioc (-M) M) volume :=
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator hSx_open.measurableSet
          have hint_g2 : IntegrableOn (fun y => 1 / (2 * c) * g (x, y) ^ 2) (Set.Ioc (-M) M) volume :=
            (hcont_gy.pow 2).integrableOn_Ioc.const_mul (1 / (2 * c))
          have hstep1 := setIntegral_mono_on hcont_gy.integrableOn_Ioc
            (hint_ind.add hint_g2) measurableSet_Ioc hpt
          simp only [Pi.add_apply] at hstep1
          rw [integral_add hint_ind hint_g2, integral_const_mul] at hstep1
          have hstep2 : ∫ y in Set.Ioc (-M) M, Sx.indicator (fun _ => c / 2) y ≤ (c / 2) * (4 * Real.pi) := by
            calc ∫ y in Set.Ioc (-M) M, Sx.indicator (fun _ => c / 2) y
                ≤ ∫ y : ℝ, Sx.indicator (fun _ => c / 2) y := by
                  refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun y =>
                    Set.indicator_nonneg (fun _ _ => by positivity) y)
                  have hfin : volume Sx < ⊤ := hSx_vol.trans_lt ENNReal.ofReal_lt_top
                  exact (integrableOn_const hfin.ne).integrable_indicator hSx_open.measurableSet
              _ = (c / 2) * (volume Sx).toReal := by
                  rw [integral_indicator hSx_open.measurableSet, setIntegral_const, smul_eq_mul,
                    Measure.real, mul_comm]
              _ ≤ (c / 2) * (4 * Real.pi) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact (ENNReal.toReal_le_toReal (hSx_vol.trans_lt ENNReal.ofReal_lt_top).ne
                    ENNReal.ofReal_ne_top).mpr hSx_vol |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
          have hI2_eq : ∫ y in Set.Ioc (-M) M, g (x, y) ^ 2 = I2 :=
            (intervalIntegral.integral_of_le (by linarith)).symm
          rw [hI2_eq] at hstep1
          have halg : (c / 2) * (4 * Real.pi) + 1 / (2 * c) * I2 =
              Real.sqrt (4 * Real.pi) * Real.sqrt I2 := by
            dsimp [c]
            rw [Real.sqrt_div hI2_nn]
            have hsp : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsI : Real.sqrt I2 ≠ 0 := (Real.sqrt_pos.mpr hI2_pos).ne'
            field_simp [hsp, hsI]
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 4 * Real.pi by positivity), Real.sq_sqrt hI2_nn]
          linarith
      -- Third: by Wirtinger, ∫_{-M}^M g^2 ≤ (4π / π)^2 ∫_{-M}^M (dy g)^2 = 16 * ∫ (dy g)^2 ≤ 16 * e x
      have hdy_le_e : ∫ y in (-M : ℝ)..M, (deriv (fun v => g (x, v)) y) ^ 2 ≤ e x := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hcont_dy.comp (continuous_const.prodMk continuous_id)).pow 2 |>.intervalIntegrable _ _)
          (((hcont_dx.comp (continuous_const.prodMk continuous_id)).pow 2 |>.add
            ((hcont_dy.comp (continuous_const.prodMk continuous_id)).pow 2)).intervalIntegrable _ _) ?_
        intro y _
        dsimp [dy]; linarith [sq_nonneg (dx g x y)]
      have hg2_le : ∫ y in (-M : ℝ)..M, g (x, y) ^ 2 ≤ 16 * e x := by
        have hcoef : (4 * Real.pi / Real.pi) ^ 2 = 16 := by field_simp [Real.pi_ne_zero]; norm_num
        rw [hcoef] at hwirt
        exact hwirt.trans (mul_le_mul_of_nonneg_left hdy_le_e (by norm_num))
      calc ∫ y in (y₀ - 1 / 2)..(y₀ + 1 / 2), g (x, y)
          ≤ ∫ y in (-M : ℝ)..M, g (x, y) := hg_sub_M
        _ ≤ Real.sqrt (4 * Real.pi) * Real.sqrt (∫ y in (-M : ℝ)..M, g (x, y) ^ 2) := hcs
        _ ≤ Real.sqrt (4 * Real.pi) * Real.sqrt (16 * e x) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg2_le) (Real.sqrt_nonneg _)
        _ = 8 * Real.sqrt (Real.pi * e x) := by
            rw [← Real.sqrt_mul (by positivity)]
            have : 4 * Real.pi * (16 * e x) = 64 * (Real.pi * e x) := by ring
            rw [this, Real.sqrt_mul (by norm_num)]
            have : Real.sqrt 64 = 8 := by
              rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [this]
    -- Integrate over x ∈ [1/2, 3/2] (length 1) and apply Cauchy-Schwarz: ∫ √e ≤ √(∫ e) ≤ √(E(3/2))
    have hE32_nn : 0 ≤ E (3 / 2) := intervalIntegral.integral_nonneg (by norm_num) fun x _ => he_nn x
    have hint_sqrt : ∫ x in (1 / 2 : ℝ)..(3 / 2), Real.sqrt (Real.pi * e x) ≤
        Real.sqrt Real.pi * Real.sqrt (E (3 / 2)) := by
      have hrew : ∀ x, Real.sqrt (Real.pi * e x) = Real.sqrt Real.pi * Real.sqrt (e x) :=
        fun x => Real.sqrt_mul Real.pi_pos.le (e x)
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      by_cases hE0 : E (3 / 2) = 0
      · have he0 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), e x = 0 := by
          intro x hx
          by_contra hne
          have hpos : 0 < e x := lt_of_le_of_ne (he_nn x) (Ne.symm hne)
          have hlt : 0 < E (3 / 2) :=
            intervalIntegral.integral_pos (by norm_num) hcont_e.continuousOn
              (fun u _ => he_nn u) ⟨x, ⟨by linarith [hx.1], hx.2⟩, hpos⟩
          linarith
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
          rw [Set.uIcc_of_le (by norm_num)] at hx
          simp [he0 x hx]]
        simp
      · have hEpos : 0 < E (3 / 2) := lt_of_le_of_ne hE32_nn (Ne.symm hE0)
        set c : ℝ := Real.sqrt (E (3 / 2))
        have hc_pos : 0 < c := Real.sqrt_pos.mpr hEpos
        have hpt : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), Real.sqrt (e x) ≤ c / 2 + e x / (2 * c) := by
          intro x _
          have : 0 ≤ (c - Real.sqrt (e x)) ^ 2 := sq_nonneg _
          have hsq : Real.sqrt (e x) ^ 2 = e x := Real.sq_sqrt (he_nn x)
          have : 2 * c * Real.sqrt (e x) ≤ c ^ 2 + e x := by nlinarith
          have := div_le_div_of_nonneg_right this (show 0 ≤ 2 * c by positivity)
          calc Real.sqrt (e x) = (2 * c * Real.sqrt (e x)) / (2 * c) := by field_simp [hc_pos.ne']
            _ ≤ (c ^ 2 + e x) / (2 * c) := this
            _ = c / 2 + e x / (2 * c) := by field_simp [hc_pos.ne']
        have h1 : ∫ x in (1 / 2 : ℝ)..(3 / 2), Real.sqrt (e x) ≤
            ∫ x in (1 / 2 : ℝ)..(3 / 2), (c / 2 + e x / (2 * c)) :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((Real.continuous_sqrt.comp hcont_e).intervalIntegrable _ _)
            ((continuous_const.add (hcont_e.div_const (2 * c))).intervalIntegrable _ _) hpt
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hcont_e.div_const (2 * c)).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_div] at h1
        have h2 : ∫ x in (1 / 2 : ℝ)..(3 / 2), e x ≤ E (3 / 2) := by
          dsimp [E]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hcont_e.intervalIntegrable 0 (1 / 2)) (hcont_e.intervalIntegrable (1 / 2) (3 / 2))]
          have : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), e x :=
            intervalIntegral.integral_nonneg (by norm_num) fun x _ => he_nn x
          linarith
        have h3 : (∫ x in (1 / 2 : ℝ)..(3 / 2), e x) / (2 * c) ≤ E (3 / 2) / (2 * c) :=
          div_le_div_of_nonneg_right h2 (by positivity)
        have h4 : E (3 / 2) / (2 * c) = c / 2 := by
          dsimp [c]; field_simp [hc_pos.ne']; rw [Real.sq_sqrt hE32_nn]
        norm_num at h1
        linarith
    have hcont_inner : Continuous (fun x => ∫ y in (y₀ - 1 / 2)..(y₀ + 1 / 2), g (x, y)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun x y => g (x, y)) from hg.continuous) _ _
    have hdouble : ∫ x in (1 / 2 : ℝ)..(3 / 2), ∫ y in (y₀ - 1 / 2)..(y₀ + 1 / 2), g (x, y) ≤
        8 * Real.sqrt Real.pi * Real.sqrt (E (3 / 2)) := by
      calc ∫ x in (1 / 2 : ℝ)..(3 / 2), ∫ y in (y₀ - 1 / 2)..(y₀ + 1 / 2), g (x, y)
          ≤ ∫ x in (1 / 2 : ℝ)..(3 / 2), 8 * Real.sqrt (Real.pi * e x) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hcont_inner.intervalIntegrable _ _)
              ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul hcont_e))).intervalIntegrable _ _)
              hslice_g
        _ = 8 * ∫ x in (1 / 2 : ℝ)..(3 / 2), Real.sqrt (Real.pi * e x) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ 8 * (Real.sqrt Real.pi * Real.sqrt (E (3 / 2))) :=
            mul_le_mul_of_nonneg_left hint_sqrt (by norm_num)
        _ = 8 * Real.sqrt Real.pi * Real.sqrt (E (3 / 2)) := by ring
    have hnorm_smv : (4 / (Real.pi * (1 / 2 : ℝ) ^ 2)) = 16 / Real.pi := by ring
    rw [hnorm_smv, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hsmv
    calc g (1, y₀)
        ≤ (16 / Real.pi) * (8 * Real.sqrt Real.pi * Real.sqrt (E (3 / 2))) :=
          hsmv.trans (mul_le_mul_of_nonneg_left hdouble (by positivity))
      _ = (128 / Real.sqrt Real.pi) * Real.sqrt (E (3 / 2)) := by
          have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [Real.pi_ne_zero, hsp]
          rw [Real.sq_sqrt Real.pi_pos.le]
          ring
  -- Step E: Integrate the Carleman ODE on [3/2, l - 5/2] and finish!
  by_cases hE0 : E (3 / 2) = 0
  · rw [hE0, Real.sqrt_zero, mul_zero] at hg1_le_E
    exact hg1_le_E.trans (by positivity)
  · have hE32_nn : 0 ≤ E (3 / 2) := intervalIntegral.integral_nonneg (by norm_num) fun x _ => he_nn x
    have hE32_pos : 0 < E (3 / 2) := lt_of_le_of_ne hE32_nn (Ne.symm hE0)
    have hE_ge : ∀ t ∈ Set.Icc (3 / 2 : ℝ) (l - 5 / 2), E (3 / 2) ≤ E t := by
      intro t ht
      dsimp [E]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_e.intervalIntegrable 0 (3 / 2)) (hcont_e.intervalIntegrable (3 / 2) t)]
      have : 0 ≤ ∫ x in (3 / 2 : ℝ)..t, e x :=
        intervalIntegral.integral_nonneg ht.1 fun x _ => he_nn x
      linarith
    have hE_pos : ∀ t ∈ Set.Icc (3 / 2 : ℝ) (l - 5 / 2), 0 < E t :=
      fun t ht => hE32_pos.trans_le (hE_ge t ht)
    -- FTC for log ∘ E on [3/2, l - 5/2]
    have hlog_deriv : ∀ t ∈ Set.Icc (3 / 2 : ℝ) (l - 5 / 2),
        HasDerivAt (fun s => Real.log (E s)) (e t / E t) t :=
      fun t ht => (hE_deriv t).log (hE_pos t ht).ne'
    have hcont_ratio : ContinuousOn (fun t => e t / E t) (Set.Icc (3 / 2 : ℝ) (l - 5 / 2)) :=
      hcont_e.continuousOn.div
        (continuous_iff_continuousAt.mpr fun t => (hE_deriv t).continuousAt).continuousOn
        (fun t ht => (hE_pos t ht).ne')
    have hftc_log := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by rw [Set.uIcc_of_le (by linarith)] at ht; exact hlog_deriv t ht)
      (hcont_ratio.intervalIntegrable_of_Icc (by linarith))
    -- Lower bound ∫_{3/2}^{l-5/2} (2π / Lt t) dt via Cauchy-Schwarz
    have hLt_inv_int : IntervalIntegrable (fun t => 2 * Real.pi / Lt t) volume (3 / 2) (l - 5 / 2) := by
      have hmeas : Measurable (fun t => 2 * Real.pi / Lt t) :=
        measurable_const.div (hL_meas.add measurable_const)
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := 2 * Real.pi * l))
        hmeas.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (hLt_pos t).le)]
      calc 2 * Real.pi / Lt t ≤ 2 * Real.pi / (1 / l) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (hLt_ge t)
        _ = 2 * Real.pi * l := by field_simp
    have hode_int : ∫ t in (3 / 2 : ℝ)..(l - 5 / 2), 2 * Real.pi / Lt t ≤
        Real.log (E (l - 5 / 2)) - Real.log (E (3 / 2)) := by
      rw [← hftc_log]
      refine intervalIntegral.integral_mono_on (by linarith) hLt_inv_int
        (hcont_ratio.intervalIntegrable_of_Icc (by linarith)) ?_
      intro t ht
      have h1 := hCarl_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [div_le_div_iff₀ (hLt_pos t) (hE_pos t ht)]
      linarith
    -- Exponentiate `hode_int` directly to obtain the sharp Carleman integral bound!
    set I_carl : ℝ := ∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / Lt t
    have h2I : ∫ t in (3 / 2 : ℝ)..(l - 5 / 2), 2 * Real.pi / Lt t = 2 * I_carl := by
      dsimp [I_carl]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [h2I] at hode_int
    have hE32_le : E (3 / 2) ≤ 64 * Real.pi * Real.exp (-2 * I_carl) := by
      have h1 : Real.log (E (3 / 2)) ≤ Real.log (E (l - 5 / 2)) - 2 * I_carl := by linarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hE32_pos, Real.exp_sub, Real.exp_log (hE_pos (l - 5 / 2) ⟨by linarith, le_rfl⟩)] at h2
      have h3 : E (l - 5 / 2) / Real.exp (2 * I_carl) = E (l - 5 / 2) * Real.exp (-2 * I_carl) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hCacc (Real.exp_pos _).le)
    have hsqrt_E : Real.sqrt (E (3 / 2)) ≤ 8 * Real.sqrt Real.pi * Real.exp (-I_carl) := by
      calc Real.sqrt (E (3 / 2))
          ≤ Real.sqrt (64 * Real.pi * Real.exp (-2 * I_carl)) := Real.sqrt_le_sqrt hE32_le
        _ = Real.sqrt (64 * Real.pi) * Real.sqrt (Real.exp (-2 * I_carl)) :=
            Real.sqrt_mul (by positivity) _
        _ = 8 * Real.sqrt Real.pi * Real.exp (-I_carl) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              ← Real.exp_half (-2 * I_carl)]
            congr 2; ring
    calc g (1, y₀)
        ≤ (128 / Real.sqrt Real.pi) * Real.sqrt (E (3 / 2)) := hg1_le_E
      _ ≤ (128 / Real.sqrt Real.pi) * (8 * Real.sqrt Real.pi * Real.exp (-I_carl)) :=
          mul_le_mul_of_nonneg_left hsqrt_E (by positivity)
      _ = 1024 * Real.exp (-I_carl) := by
          have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hsp]; ring


/-- Chain rule for `lap (psi δ ∘ u)` at an interior point `p ∈ U` where `u` is `C²` and harmonic. -/
private lemma lap_psi_comp_nonneg {δ : ℝ} (hδ : 0 < δ) {u : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    {x y : ℝ} (hp : (x, y) ∈ U)
    (hu_c2 : ∀ q ∈ U, ContDiffAt ℝ 2 u q)
    (hu_harm : lap u x y = 0) :
    0 ≤ lap (fun q => psi δ (u q)) x y := by
  have h1d : ∀ (f : ℝ → ℝ) (x₀ : ℝ),
      (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 f x) →
      deriv (fun x => deriv (fun x' => psi δ (f x')) x) x₀ =
        psiDeriv2 δ (f x₀) * (deriv f x₀) ^ 2 +
        psiDeriv δ (f x₀) * deriv (fun x => deriv f x) x₀ := by
    intro f x₀ hf_ev
    have hf_ev_diff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
      hf_ev.mono fun x hx => hx.differentiableAt (by norm_num)
    have hderiv1 : ∀ᶠ x in 𝓝 x₀,
        deriv (fun x' => psi δ (f x')) x = psiDeriv δ (f x) * deriv f x := by
      filter_upwards [hf_ev_diff] with x hx
      exact ((hasDerivAt_psi hδ (f x)).comp x hx.hasDerivAt).deriv
    have hfx₀ : ContDiffAt ℝ 2 f x₀ := hf_ev.self_of_nhds
    have hdiff_f : HasDerivAt f (deriv f x₀) x₀ := (hfx₀.differentiableAt (by norm_num)).hasDerivAt
    have hdiff_df : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ := by
      have hc1 : ContDiffAt ℝ 1 (deriv f) x₀ := by
        have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x₀ :=
          hfx₀.fderiv_right (m := 1) (by norm_num)
        have heq : deriv f = fun x => fderiv ℝ f x 1 := by
          ext x
          by_cases hd : DifferentiableAt ℝ f x
          · exact (hd.hasFDerivAt.hasDerivAt).deriv
          · rw [deriv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd]; simp
        rw [heq]
        exact hfd.clm_apply contDiffAt_const
      exact (hc1.differentiableAt (by norm_num)).hasDerivAt
    have hprod : HasDerivAt (fun x => psiDeriv δ (f x) * deriv f x)
        ((psiDeriv2 δ (f x₀) * deriv f x₀) * deriv f x₀ +
          psiDeriv δ (f x₀) * deriv (deriv f) x₀) x₀ :=
      ((hasDerivAt_psiDeriv hδ (f x₀)).comp x₀ hdiff_f).mul hdiff_df
    have hEq := hprod.congr_of_eventuallyEq hderiv1
    simpa [sq, mul_assoc] using hEq.deriv
  have hx_ev : ∀ᶠ x' in 𝓝 x, ContDiffAt ℝ 2 (fun x'' => u (x'', y)) x' := by
    have hmem : (fun x' : ℝ => (x', y)) ⁻¹' U ∈ 𝓝 x :=
      (hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
    filter_upwards [hmem] with x' hx'
    exact (hu_c2 (x', y) hx').comp x' (contDiffAt_id.prodMk contDiffAt_const)
  have hy_ev : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 2 (fun y'' => u (x, y'')) y' := by
    have hmem : (fun y' : ℝ => (x, y')) ⁻¹' U ∈ 𝓝 y :=
      (hU_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
    filter_upwards [hmem] with y' hy'
    exact (hu_c2 (x, y') hy').comp y' (contDiffAt_const.prodMk contDiffAt_id)
  have hxx : dxx (fun q => psi δ (u q)) x y =
      psiDeriv2 δ (u (x, y)) * (dx u x y) ^ 2 + psiDeriv δ (u (x, y)) * dxx u x y :=
    h1d (fun x' => u (x', y)) x hx_ev
  have hyy : dyy (fun q => psi δ (u q)) x y =
      psiDeriv2 δ (u (x, y)) * (dy u x y) ^ 2 + psiDeriv δ (u (x, y)) * dyy u x y :=
    h1d (fun y' => u (x, y')) y hy_ev
  have hlap : lap (fun q => psi δ (u q)) x y =
      psiDeriv2 δ (u (x, y)) * ((dx u x y) ^ 2 + (dy u x y) ^ 2) +
      psiDeriv δ (u (x, y)) * lap u x y := by
    dsimp [lap] at hu_harm ⊢
    rw [hxx, hyy]
    ring
  rw [hlap, hu_harm, mul_zero, add_zero]
  exact mul_nonneg (psiDeriv2_nonneg hδ) (by positivity)

/-- Locality of the 2D Laplacian `lap` for arbitrary functions. -/
private lemma lap_eq_of_eventuallyEq {f₁ f₂ : ℝ × ℝ → ℝ} {x y : ℝ}
    (h : f₁ =ᶠ[𝓝 (x, y)] f₂) : lap f₁ x y = lap f₂ x y := by
  have hevx : (fun x' => dx f₁ x' y) =ᶠ[𝓝 x] (fun x' => dx f₂ x' y) := by
    have hnh : (fun x' : ℝ => (x', y)) ⁻¹' {q | f₁ q = f₂ q} ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually h
    rcases mem_nhds_iff.mp hnh with ⟨V, hVsub, hVopen, hxV⟩
    filter_upwards [hVopen.mem_nhds hxV] with x' hx'
    have hloc : (fun u' => f₁ (u', y)) =ᶠ[𝓝 x'] (fun u' => f₂ (u', y)) :=
      Filter.mem_of_superset (hVopen.mem_nhds hx') fun u' hu' => hVsub hu'
    exact hloc.deriv_eq
  have hevy : (fun y' => dy f₁ x y') =ᶠ[𝓝 y] (fun y' => dy f₂ x y') := by
    have hnh : (fun y' : ℝ => (x, y')) ⁻¹' {q | f₁ q = f₂ q} ∈ 𝓝 y :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually h
    rcases mem_nhds_iff.mp hnh with ⟨V, hVsub, hVopen, hyV⟩
    filter_upwards [hVopen.mem_nhds hyV] with y' hy'
    have hloc : (fun v' => f₁ (x, v')) =ᶠ[𝓝 y'] (fun v' => f₂ (x, v')) :=
      Filter.mem_of_superset (hVopen.mem_nhds hy') fun v' hv' => hVsub hv'
    exact hloc.deriv_eq
  dsimp only [lap, dxx, dyy]
  rw [hevx.deriv_eq, hevy.deriv_eq]

private lemma lap_zero_fun (x y : ℝ) : lap (0 : ℝ × ℝ → ℝ) x y = 0 := by
  have hx : ∀ x', dx (0 : ℝ × ℝ → ℝ) x' y = 0 := fun x' => by
    change deriv (fun _ => (0 : ℝ)) x' = 0; simp
  have hy : ∀ y', dy (0 : ℝ × ℝ → ℝ) x y' = 0 := fun y' => by
    change deriv (fun _ => (0 : ℝ)) y' = 0; simp
  dsimp only [lap, dxx, dyy]
  simp_rw [hx, hy]
  simp


/-- Direct sharp Carleman decay bound for any `[0, 1]`-valued `C²` harmonic function `u` on an open
subdomain `U ⊆ W ⊆ (0, l) × (-M, M)` that vanishes uniformly near `∂U ∩ {x ≤ l - 1}`:
for every `(1, y₀) ∈ U`, `u (1, y₀) ≤ 1024 * exp (-∫_{3/2}^{l-5/2} π / (L t + 1/l) dt)`. -/
theorem carleman_harmonic_exit_bound_general {l M : ℝ} (hl : 10 ≤ l) (hM : 1 ≤ M)
    {W U : Set (ℝ × ℝ)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M)
    (hU_open : IsOpen U) (hU_sub_W : U ⊆ W)
    {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_nn : ∀ x, 0 ≤ L x) (hL_le : ∀ x, L x ≤ 4 * Real.pi)
    (hL_slice : ∀ x ∈ Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W} ≤ ENNReal.ofReal (L x))
    {u : ℝ × ℝ → ℝ}
    (hu_bd : ∀ p, 0 ≤ u p ∧ u p ≤ 1)
    (hu_c2 : ∀ p ∈ U, ContDiffAt ℝ 2 u p)
    (hu_harm : ∀ p ∈ U,
      deriv (fun x => deriv (fun x' => u (x', p.2)) x) p.1 +
      deriv (fun y => deriv (fun y' => u (p.1, y')) y) p.2 = 0)
    (hu_vanish : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ p ∈ U, p.1 ≤ l - 1 → Metric.infDist p Uᶜ < η → u p ≤ δ)
    {y₀ : ℝ} (hy₀ : (1, y₀) ∈ U) :
    u (1, y₀) ≤ 1024 * Real.exp (-∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (L t + 1 / l)) := by
  classical
  -- Smooth `C^∞` cutoff `b : ℝ → ℝ` with `b = 1` on `[-(l-5/4), l-5/4]` and `b = 0` outside `(-(l-9/8), l-9/8)`
  let b : ContDiffBump (0 : ℝ) := ⟨l - 5 / 4, l - 9 / 8, by linarith, by linarith⟩
  -- For every `δ ∈ (0, 1/4)`, prove `u (1, y₀) - 2 * δ ≤ 100000 * exp(-l / 2)`
  have hbound_δ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      u (1, y₀) - 2 * δ ≤ 1024 * Real.exp (-∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (L t + 1 / l)) := by
    intro δ hδ _hδ4
    obtain ⟨η, hη_pos, hη_bd⟩ := hu_vanish (δ / 2) (half_pos hδ)
    let g₀ : ℝ × ℝ → ℝ := fun p => if p ∈ U then psi δ (u p) else 0
    let g : ℝ × ℝ → ℝ := fun p => b p.1 * g₀ p
    have hg₀_zero_near : ∀ p : ℝ × ℝ, p.1 < l - 1 → p ∉ U → g₀ =ᶠ[𝓝 p] 0 := by
      intro p hpx hpU
      set r : ℝ := min η ((l - 1) - p.1)
      have hr_pos : 0 < r := lt_min hη_pos (by linarith)
      filter_upwards [Metric.ball_mem_nhds p hr_pos] with q hq
      dsimp only [g₀, Pi.zero_apply]
      split_ifs with hqU
      · have hqx : q.1 ≤ l - 1 := by
          have hd : dist q p < r := Metric.mem_ball.mp hq
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
          have h1 : |q.1 - p.1| < (l - 1) - p.1 :=
            ((le_max_left _ _).trans_lt hd).trans_le (min_le_right _ _)
          linarith [(abs_lt.mp h1).2]
        have hinf : Metric.infDist q Uᶜ < η := by
          have hd : dist q p < η := (Metric.mem_ball.mp hq).trans_le (min_le_left _ _)
          exact (Metric.infDist_le_dist_of_mem hpU).trans_lt hd
        have hu_le : u q ≤ δ / 2 := hη_bd q hqU hqx hinf
        exact psi_eq_zero_of_le (by linarith)
      · rfl
    have hg₀_c2 : ∀ p : ℝ × ℝ, p.1 < l - 1 → ContDiffAt ℝ 2 g₀ p := by
      intro p hpx
      by_cases hpU : p ∈ U
      · have hev : g₀ =ᶠ[𝓝 p] fun q => psi δ (u q) := by
          filter_upwards [hU_open.mem_nhds hpU] with q hq
          simp [g₀, hq]
        exact (((contDiff_psi hδ).contDiffAt).comp p (hu_c2 p hpU)).congr_of_eventuallyEq hev
      · exact contDiffAt_const.congr_of_eventuallyEq (hg₀_zero_near p hpx hpU)
    have hg_c2 : ContDiff ℝ 2 g := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hpx : p.1 < l - 1
      · have hb_c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => b q.1) p :=
          ((b.contDiff (n := 2)).comp contDiff_fst).contDiffAt
        exact hb_c2.mul (hg₀_c2 p hpx)
      · have hgt : l - 9 / 8 < p.1 := by linarith
        have hev : g =ᶠ[𝓝 p] 0 := by
          have hopen : IsOpen {q : ℝ × ℝ | l - 9 / 8 < q.1} :=
            isOpen_Ioi.preimage continuous_fst
          filter_upwards [hopen.mem_nhds hgt] with q hq
          have hdist : b.rOut ≤ dist q.1 0 := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < q.1)]
            exact hq.le
          simp [g, b.zero_of_le_dist hdist]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg_nn : ∀ x y, 0 ≤ g (x, y) := fun x y => by
      refine mul_nonneg b.nonneg ?_
      dsimp [g₀]; split_ifs
      · exact psi_nonneg hδ
      · exact le_rfl
    have hg_le1 : ∀ x y, g (x, y) ≤ 1 := fun x y => by
      have hg₀_le1 : g₀ (x, y) ≤ 1 := by
        dsimp [g₀]; split_ifs
        · exact (psi_le_self_of_nonneg hδ (hu_bd (x, y)).1).trans (hu_bd (x, y)).2
        · norm_num
      have hg₀_nn : 0 ≤ g₀ (x, y) := by
        dsimp [g₀]; split_ifs
        · exact psi_nonneg hδ
        · exact le_rfl
      calc b x * g₀ (x, y) ≤ 1 * 1 := mul_le_mul b.le_one hg₀_le1 hg₀_nn zero_le_one
        _ = 1 := one_mul 1
    have hg_eq_g₀_on : ∀ x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4), ∀ y : ℝ,
        g =ᶠ[𝓝 (x, y)] g₀ := by
      intro x hx y
      have hx_ball : x ∈ Metric.ball (0 : ℝ) b.rIn := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact hx.2
      have hb1 : ∀ᶠ t in 𝓝 x, b t = 1 := b.eventuallyEq_one_of_mem_ball hx_ball
      have hb1' : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, y), b q.1 = 1 :=
        (continuous_fst.continuousAt (x := (x, y))).eventually hb1
      filter_upwards [hb1'] with q hq
      simp [g, hq]
    have hg_sub : ∀ x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4), ∀ y, 0 ≤ lap g x y := by
      intro x hx y
      have hev_g : g =ᶠ[𝓝 (x, y)] g₀ := hg_eq_g₀_on x hx y
      by_cases hmem : (x, y) ∈ U
      · have hev_psi : g =ᶠ[𝓝 (x, y)] fun q => psi δ (u q) := by
          filter_upwards [hev_g, hU_open.mem_nhds hmem] with q hq1 hq2
          rw [hq1]; simp [g₀, hq2]
        rw [lap_eq_of_eventuallyEq hev_psi]
        have hharm : lap u x y = 0 := by
          unfold lap dxx dyy dx dy
          exact hu_harm (x, y) hmem
        exact lap_psi_comp_nonneg hδ hU_open hmem hu_c2 hharm
      · have hev0 : g =ᶠ[𝓝 (x, y)] 0 :=
          hev_g.trans (hg₀_zero_near (x, y) (by linarith [hx.2]) hmem)
        rw [lap_eq_of_eventuallyEq hev0, lap_zero_fun]
    have hg_zero_left : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 4 ∧ ∀ x ≤ ε₀, ∀ y, g (x, y) = 0 := by
      set ε₀ : ℝ := min (η / 2) (1 / 8)
      refine ⟨ε₀, lt_min (half_pos hη_pos) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), fun x hx y => ?_⟩
      dsimp only [g, g₀]
      split_ifs with hmem
      · have hx_pos : 0 < x := (hW_sub (hU_sub_W hmem)).1.1
        have hnotU : (0, y) ∉ U := fun h0 => by linarith [(hW_sub (hU_sub_W h0)).1.1]
        have hinf : Metric.infDist (x, y) Uᶜ < η := by
          have hd : dist (x, y) (0, y) = x := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
              abs_of_pos hx_pos, max_eq_left hx_pos.le]
          have hle := Metric.infDist_le_dist_of_mem (s := Uᶜ) (x := (x, y)) hnotU
          linarith [min_le_left (η / 2) (1 / 8)]
        have hx_le : x ≤ l - 1 := by linarith [min_le_right (η / 2) (1 / 8)]
        have hu_le : u (x, y) ≤ δ / 2 := hη_bd (x, y) hmem hx_le hinf
        rw [psi_eq_zero_of_le (by linarith), mul_zero]
      · rw [mul_zero]
    have hg_supp : ∀ x ∈ Set.Ioo (0 : ℝ) (l - 5 / 4),
        tsupport (fun y => g (x, y)) ⊆ {y : ℝ | (x, y) ∈ W} := by
      intro x hx y hy
      by_contra hnotW
      have hnotU : (x, y) ∉ U := fun hU => hnotW (hU_sub_W hU)
      have hev0 : g =ᶠ[𝓝 (x, y)] 0 :=
        (hg_eq_g₀_on x hx y).trans (hg₀_zero_near (x, y) (by linarith [hx.2]) hnotU)
      have hevy : (fun y' => g (x, y')) =ᶠ[𝓝 y] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hev0
      exact (notMem_tsupport_iff_eventuallyEq.mpr hevy) hy
    have hcarl := carleman_strip_bound_general hl hM hW_open hW_sub hL_meas hL_nn hL_le hL_slice
      hg_c2 hg_nn hg_le1 hg_sub hg_zero_left hg_supp y₀
    have hg1 : g (1, y₀) = psi δ (u (1, y₀)) := by
      have hb1 : b 1 = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos zero_lt_one]
        dsimp [b]; linarith)
      simp [g, g₀, hb1, hy₀]
    rw [hg1] at hcarl
    linarith [sub_two_mul_le_psi (t := u (1, y₀)) hδ]
  -- Let `δ → 0+`
  by_contra hgt
  push Not at hgt
  set δ : ℝ := min ((u (1, y₀) - 1024 * Real.exp (-∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (L t + 1 / l))) / 4) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have h1 := hbound_δ δ hδ_pos hδ_lt
  linarith [min_le_left ((u (1, y₀) - 1024 * Real.exp (-∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (L t + 1 / l))) / 4) (1 / 8)]

end

end Conjectures.BrownianBuriedPoints.LandingCarlemanStrip
