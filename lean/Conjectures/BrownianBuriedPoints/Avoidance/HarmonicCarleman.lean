import Conjectures.BrownianBuriedPoints.Avoidance.Carleman

namespace Conjectures.BrownianBuriedPoints.AvoidanceCarleman

open MeasureTheory Set Filter Topology Real
open scoped Real

noncomputable section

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

/-- Direct Carleman decay bound for any `[0, 1]`-valued `C²` harmonic function `u` on an open
subdomain `U ⊆ W ∩ ((0, l - 1/2) × ℝ)` that vanishes uniformly near `∂U ∩ {x ≤ l - 1}`:
for every `(1, y₀) ∈ U`, `u (1, y₀) ≤ 100000 * Real.exp (-l / 2)`. -/
theorem carleman_harmonic_exit_bound {l M : ℝ} (hl : 10 ≤ l) (hM : 1 ≤ M)
    {W U : Set (ℝ × ℝ)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M)
    (hU_open : IsOpen U) (hU_sub_W : U ⊆ W)
    (hW_slice : ∀ x ∈ Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W} ≤ ENNReal.ofReal (4 * Real.pi))
    (hW_int : ∫ x in (0 : ℝ)..l, (volume {y : ℝ | (x, y) ∈ W}).toReal ≤ 2 * Real.pi * l + 1)
    {u : ℝ × ℝ → ℝ}
    (hu_bd : ∀ p, 0 ≤ u p ∧ u p ≤ 1)
    (hu_c2 : ∀ p ∈ U, ContDiffAt ℝ 2 u p)
    (hu_harm : ∀ p ∈ U,
      deriv (fun x => deriv (fun x' => u (x', p.2)) x) p.1 +
      deriv (fun y => deriv (fun y' => u (p.1, y')) y) p.2 = 0)
    (hu_vanish : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ p ∈ U, p.1 ≤ l - 1 → Metric.infDist p Uᶜ < η → u p ≤ δ)
    {y₀ : ℝ} (hy₀ : (1, y₀) ∈ U) :
    u (1, y₀) ≤ 100000 * Real.exp (-l / 2) := by
  classical
  have hl_pos : 0 < l := by linarith
  -- Construct measurable slice-width function `L(x)` for `W`
  let L : ℝ → ℝ := fun x => if x ∈ Set.Ioo (0 : ℝ) l then (volume {y : ℝ | (x, y) ∈ W}).toReal else 0
  have hL_meas : Measurable L := by
    have hm1 : Measurable (fun x : ℝ => (volume {y : ℝ | (x, y) ∈ W}).toReal) :=
      (measurable_measure_prodMk_left hW_open.measurableSet).ennreal_toReal
    exact Measurable.ite measurableSet_Ioo hm1 measurable_const
  have hL_nn : ∀ x, 0 ≤ L x := fun x => by
    dsimp [L]; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hL_le : ∀ x, L x ≤ 4 * Real.pi := fun x => by
    dsimp [L]; split_ifs with hx
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hW_slice x hx)
    · positivity
  have hL_slice : ∀ x ∈ Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W} ≤ ENNReal.ofReal (L x) := by
    intro x hx
    dsimp [L]; simp only [hx, ↓reduceIte]
    have hfin : volume {y : ℝ | (x, y) ∈ W} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hW_slice x hx)
    rw [ENNReal.ofReal_toReal hfin]
  have hL_int : ∫ x in (0 : ℝ)..l, L x ≤ 2 * Real.pi * l + 1 := by
    rw [intervalIntegral.integral_of_le hl_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have heq : ∫ x in Set.Ioo (0 : ℝ) l, L x =
        ∫ x in Set.Ioo (0 : ℝ) l, (volume {y : ℝ | (x, y) ∈ W}).toReal := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      dsimp [L]; simp only [hx, ↓reduceIte]
    rw [heq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl_pos.le]
    exact hW_int
  -- Smooth `C^∞` cutoff `b : ℝ → ℝ` with `b = 1` on `[-(l-5/4), l-5/4]` and `b = 0` outside `(-(l-9/8), l-9/8)`
  let b : ContDiffBump (0 : ℝ) := ⟨l - 5 / 4, l - 9 / 8, by linarith, by linarith⟩
  -- For every `δ ∈ (0, 1/4)`, prove `u (1, y₀) - 2 * δ ≤ 100000 * exp(-l / 2)`
  have hbound_δ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      u (1, y₀) - 2 * δ ≤ 100000 * Real.exp (-l / 2) := by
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
    have hcarl := carleman_strip_bound hl hM hW_open hW_sub hL_meas hL_nn hL_le hL_slice hL_int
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
  set δ : ℝ := min ((u (1, y₀) - 100000 * Real.exp (-l / 2)) / 4) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have h1 := hbound_δ δ hδ_pos hδ_lt
  linarith [min_le_left ((u (1, y₀) - 100000 * Real.exp (-l / 2)) / 4) (1 / 8)]

end

end Conjectures.BrownianBuriedPoints.AvoidanceCarleman
