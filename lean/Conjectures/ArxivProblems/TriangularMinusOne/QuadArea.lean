import Conjectures.ArxivProblems.TriangularMinusOne.QuadAreaBase

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Lemma 9.1 (`quad`, `(eq:Q2)`) endpoint reduction and main quadrilateral area bound,
following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real

/-! ### Reduction to endpoints for `(eq:Q5)` (lines 2625–2676) -/

/-- Endpoint expression `Qred c d a t = 100 b (sin c + m(d,a) sin a) - 200 - (5/3)(c - 60) + t(a + ψ_d + c/2 - 150)`. -/
noncomputable def Qred (c d a t : ℝ) : ℝ :=
  100 * bConst * (sind c + mFun d a * sind a) - 200 - (5 / 3) * (c - 60) +
  t * (a + arcsind (sind a / d) + c / 2 - 150)

/-- `Qred c d a t` is monotone increasing in `d` for `d ≥ d₀ = 2 sind(c/2) > 1` (`c ∈ (60, 120]`, `a ∈ [c/2, min c (180-c)]`). -/
private lemma Qred_mono_d {c a t d₁ d₂ : ℝ} (hc60 : 60 < c) (hc120 : c ≤ 120)
    (ha_lo : c / 2 ≤ a) (ha_hi : a ≤ min c (180 - c))
    (ht0 : 0 ≤ t) (ht23 : t ≤ 2 / 3)
    (hd1 : 2 * sind (c / 2) ≤ d₁) (hd12 : d₁ ≤ d₂) :
    Qred c d₁ a t ≤ Qred c d₂ a t := by
  have ha30 : 30 < a := by linarith
  have ha90 : a ≤ 90 := by
    have h1 : a ≤ c := le_trans ha_hi (min_le_left _ _)
    have h2 : a ≤ 180 - c := le_trans ha_hi (min_le_right _ _)
    linarith
  have hd0_gt1 : 1 < 2 * sind (c / 2) := by
    have h30 : sind 30 < sind (c / 2) := by
      unfold sind; exact Real.strictMonoOn_sin ⟨by unfold deg; nlinarith [Real.pi_pos], by unfold deg; nlinarith [Real.pi_pos]⟩
        ⟨by unfold deg; nlinarith [Real.pi_pos], by unfold deg; nlinarith [Real.pi_pos]⟩
        (by unfold deg; nlinarith [Real.pi_pos])
    rw [show sind 30 = 1 / 2 by unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]] at h30
    linarith
  have hsa_pos : 0 < sind a := by
    unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
  have hsa_le1 : sind a ≤ 1 := Real.sin_le_one _
  have hmono : MonotoneOn (fun d => Qred c d a t) (Set.Icc d₁ d₂) := by
    have hd : ∀ d ∈ Set.Icc d₁ d₂,
        HasDerivAt (fun x => Qred c x a t)
          ((sind a / Real.sqrt (d ^ 2 - (sind a) ^ 2)) *
            (100 * bConst * d - t * (180 / Real.pi) / d)) d := by
      intro d hd
      have hd_gt1 : 1 < d := by linarith [hd.1]
      have hdiff : 0 < d ^ 2 - (sind a) ^ 2 := by nlinarith
      have hrt : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - (sind a) ^ 2))
          (d / Real.sqrt (d ^ 2 - (sind a) ^ 2)) d := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - (sind a) ^ 2) (2 * d) d := by
          convert (hasDerivAt_pow 2 d).sub (hasDerivAt_const d ((sind a) ^ 2)) using 1; ring
        convert h1.sqrt (ne_of_gt hdiff) using 1
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hdiff)]
      have hm_d : HasDerivAt (fun x => 100 * bConst * (sind c + mFun x a * sind a))
          (100 * bConst * sind a * d / Real.sqrt (d ^ 2 - (sind a) ^ 2)) d := by
        unfold mFun
        have h1 := ((hasDerivAt_const d (cosd a)).add hrt).mul_const (sind a)
        have h2 := ((hasDerivAt_const d (sind c)).add h1).const_mul (100 * bConst)
        convert h2 using 1; ring
      have harg_gt : -1 < sind a / d := by have : 0 < sind a / d := div_pos hsa_pos (by linarith); linarith
      have harg_lt : sind a / d < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hdiv_d : HasDerivAt (fun x : ℝ => sind a / x) (-(sind a) / d ^ 2) d := by
        have h := (hasDerivAt_inv ((by linarith : d ≠ 0))).const_mul (sind a)
        convert h using 1
        · ext x; ring
        · ring
      have harc_d : HasDerivAt (fun x => arcsind (sind a / x))
          (-(180 / Real.pi) * sind a / (d * Real.sqrt (d ^ 2 - (sind a) ^ 2))) d := by
        have h1 := (((Real.hasDerivAt_arcsin (ne_of_gt harg_gt) (ne_of_lt harg_lt)).comp d hdiv_d).mul_const 180).div_const Real.pi
        convert h1 using 1
        · ext x; dsimp only [arcsind, Function.comp_apply]
        · have hrad : Real.sqrt (1 - (sind a / d) ^ 2) = Real.sqrt (d ^ 2 - (sind a) ^ 2) / d := by
            rw [div_pow, show 1 - (sind a) ^ 2 / d ^ 2 = (d ^ 2 - (sind a) ^ 2) / d ^ 2 by field_simp [(by linarith : d ≠ 0)],
              Real.sqrt_div (le_of_lt hdiff), Real.sqrt_sq (by linarith)]
          rw [hrad]
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          have hrne : Real.sqrt (d ^ 2 - (sind a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff)
          field_simp [hpi, hrne, (by linarith : d ≠ 0)]
      unfold Qred
      have hlin := (((hasDerivAt_const d a).add harc_d).add (hasDerivAt_const d (c / 2))).sub (hasDerivAt_const d 150)
      have hfull := ((hm_d.sub (hasDerivAt_const d 200)).sub (hasDerivAt_const d ((5 / 3) * (c - 60)))).add (hlin.const_mul t)
      convert hfull using 1
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hrne : Real.sqrt (d ^ 2 - (sind a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff)
      field_simp [hpi, hrne, (by linarith : d ≠ 0)]; ring
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc d₁ d₂)
      (fun d hd' => (hd d hd').continuousAt.continuousWithinAt)
      (fun d hd' => (hd d (interior_subset hd')).hasDerivWithinAt)
    intro d hd'; rw [interior_Icc] at hd'
    have hd_gt1 : 1 < d := by linarith [hd'.1]
    have hdiff : 0 < d ^ 2 - (sind a) ^ 2 := by nlinarith
    apply mul_nonneg (div_nonneg (le_of_lt hsa_pos) (Real.sqrt_nonneg _))
    have hb := bConst_bounds.1; have hpi := pi_gt_314159
    have h180 : t * (180 / Real.pi) / d ≤ (2 / 3) * (180 / 3.14159) / 1 := by
      have h1 : t * (180 / Real.pi) ≤ (2 / 3) * (180 / 3.14159) := by
        have hpi' : 180 / Real.pi ≤ 180 / 3.14159 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi)
        nlinarith
      exact le_trans (div_le_div_of_nonneg_right h1 (by linarith))
        (div_le_div_of_nonneg_left (by norm_num) zero_lt_one (le_of_lt hd_gt1))
    nlinarith
  exact hmono ⟨le_rfl, hd12⟩ ⟨hd12, le_rfl⟩ hd12

set_option maxHeartbeats 800000 in
/-- Concavity of `a ↦ Qred c (2 sind(c/2)) a t` on `[c/2, min c (180 - c)]` for fixed `c ∈ (60, 120]` and `t ≥ 0`. -/
private lemma Qred_concave_a {c t : ℝ} (hc60 : 60 < c) (hc120 : c ≤ 120) (ht0 : 0 ≤ t) :
    ConcaveOn ℝ (Set.Icc (c / 2) (min c (180 - c))) (fun a => Qred c (2 * sind (c / 2)) a t) := by
  set d₀ := 2 * sind (c / 2)
  have hd0_sq : d₀ ^ 2 = 2 - 2 * cosd c := by
    dsimp only [d₀]; unfold sind cosd deg
    rw [show c * Real.pi / 180 = 2 * (c / 2 * Real.pi / 180) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (c / 2 * Real.pi / 180); nlinarith
  have hd0_gt1 : 1 < d₀ := by
    dsimp only [d₀]
    have h30 : sind 30 < sind (c / 2) := by
      unfold sind; exact Real.strictMonoOn_sin ⟨by unfold deg; nlinarith [Real.pi_pos], by unfold deg; nlinarith [Real.pi_pos]⟩
        ⟨by unfold deg; nlinarith [Real.pi_pos], by unfold deg; nlinarith [Real.pi_pos]⟩
        (by unfold deg; nlinarith [Real.pi_pos])
    rw [show sind 30 = 1 / 2 by unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]] at h30
    linarith
  set I := Set.Icc (c / 2) (min c (180 - c))
  have hI_sub : ∀ a ∈ I, 30 < a ∧ a ≤ 90 ∧ a ≤ c ∧ a ≤ 180 - c := by
    intro a ha
    have h1 : a ≤ c := le_trans ha.2 (min_le_left _ _)
    have h2 : a ≤ 180 - c := le_trans ha.2 (min_le_right _ _)
    exact ⟨by linarith [ha.1], by linarith, h1, h2⟩
  -- Part 1: a ↦ arcsind(sind a / d₀) is concave on I!
  have harc_conc : ConcaveOn ℝ I (fun a => arcsind (sind a / d₀)) := by
    have hd : ∀ a ∈ I, HasDerivAt (fun x => arcsind (sind x / d₀))
        (cosd a / Real.sqrt (d₀ ^ 2 - (sind a) ^ 2)) a := by
      intro a ha
      have ⟨ha30, ha90, _, _⟩ := hI_sub a ha
      have hs_le1 : sind a ≤ 1 := Real.sin_le_one _
      have hs0 : 0 ≤ sind a := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
      have hdiff : 0 < d₀ ^ 2 - (sind a) ^ 2 := by nlinarith
      have harg_lt : sind a / d₀ < 1 := by rw [div_lt_one (by linarith)]; linarith
      have harg_gt : -1 < sind a / d₀ := by have : 0 ≤ sind a / d₀ := div_nonneg hs0 (by linarith); linarith
      have h1 := (((Real.hasDerivAt_arcsin (ne_of_gt harg_gt) (ne_of_lt harg_lt)).comp a
        ((hasDerivAt_sind a).div_const d₀)).mul_const 180).div_const Real.pi
      convert h1 using 1
      · ext x; dsimp only [arcsind, Function.comp_apply]
      · have hrad : Real.sqrt (1 - (sind a / d₀) ^ 2) = Real.sqrt (d₀ ^ 2 - (sind a) ^ 2) / d₀ := by
          rw [div_pow, show 1 - (sind a) ^ 2 / d₀ ^ 2 = (d₀ ^ 2 - (sind a) ^ 2) / d₀ ^ 2 by field_simp [(by linarith : d₀ ≠ 0)],
            Real.sqrt_div (le_of_lt hdiff), Real.sqrt_sq (by linarith)]
        rw [hrad]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hrne : Real.sqrt (d₀ ^ 2 - (sind a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff)
        field_simp [hpi, hrne, (by linarith : d₀ ≠ 0)]
    apply concaveOn_of_hasDerivWithinAt_anti (convex_Icc _ _)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
    -- Show a ↦ cosd a / √(d₀^2 - (sind a)^2) is antitone on I: square it!
    -- (cos^2 a) / (d₀^2 - sin^2 a) = (1 - s^2) / ((d₀^2 - 1) + (1 - s^2)) = 1 - (d₀^2 - 1) / (d₀^2 - s^2),
    -- which strictly decreases as s = sind a increases on [30, 90]!
    intro x hx y hy hxy; rw [interior_Icc] at hx hy
    have ⟨hx30, hx90, _, _⟩ := hI_sub x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have ⟨hy30, hy90, _, _⟩ := hI_sub y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hcx0 : 0 ≤ cosd x := by unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith, by have := Real.pi_pos; nlinarith⟩
    have hcy0 : 0 ≤ cosd y := by unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith, by have := Real.pi_pos; nlinarith⟩
    have hsx_le_sy : sind x ≤ sind y := by
      unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ x), Real.pi_pos])
        (deg_le_pi_div_two hy90) (by unfold deg; nlinarith [Real.pi_pos])
    have hsx0 : 0 ≤ sind x := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
    have hpx : (sind x) ^ 2 + (cosd x) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
    have hpy : (sind y) ^ 2 + (cosd y) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
    have hdx : 0 < d₀ ^ 2 - (sind x) ^ 2 := by nlinarith [Real.sin_le_one (deg x)]
    have hdy : 0 < d₀ ^ 2 - (sind y) ^ 2 := by nlinarith [Real.sin_le_one (deg y)]
    have hsq_le : (cosd y / Real.sqrt (d₀ ^ 2 - (sind y) ^ 2)) ^ 2 ≤
        (cosd x / Real.sqrt (d₀ ^ 2 - (sind x) ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hdy), Real.sq_sqrt (le_of_lt hdx),
        div_le_div_iff₀ hdy hdx]
      rw [show (cosd x) ^ 2 = 1 - (sind x) ^ 2 by linarith only [hpx],
          show (cosd y) ^ 2 = 1 - (sind y) ^ 2 by linarith only [hpy]]
      have hsq : (sind x) ^ 2 ≤ (sind y) ^ 2 := by nlinarith only [hsx0, hsx_le_sy]
      have hd1 : 1 < d₀ ^ 2 := by nlinarith only [hd0_gt1]
      nlinarith only [hsq, hd1]
    have hnn1 : 0 ≤ cosd x / Real.sqrt (d₀ ^ 2 - (sind x) ^ 2) := div_nonneg hcx0 (Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ cosd y / Real.sqrt (d₀ ^ 2 - (sind y) ^ 2) := div_nonneg hcy0 (Real.sqrt_nonneg _)
    nlinarith only [hsq_le, hnn1, hnn2]
  -- Part 2: a ↦ mFun d₀ a * sind a is concave on I (lines 2635–2643)!
  have hm_conc : ConcaveOn ℝ I (fun a => mFun d₀ a * sind a) := by
    set lam := Real.pi / 180
    set g := fun a : ℝ => sind a * cosd a + sind a * Real.sqrt (d₀ ^ 2 - (sind a) ^ 2)
    set g' := fun a : ℝ => lam * ((cosd a) ^ 2 - (sind a) ^ 2 +
      cosd a * (d₀ ^ 2 - 2 * (sind a) ^ 2) / Real.sqrt (d₀ ^ 2 - (sind a) ^ 2))
    have hge : ∀ a, mFun d₀ a * sind a = g a := by intro a; unfold mFun; dsimp only [g]; ring
    have hd1 : ∀ a ∈ I, HasDerivAt g (g' a) a := by
      intro a ha
      have ⟨ha30, ha90, _, _⟩ := hI_sub a ha
      have hdiff : 0 < d₀ ^ 2 - (sind a) ^ 2 := by
        have hs1 : sind a ≤ 1 := Real.sin_le_one _; have hs_neg : -1 ≤ sind a := Real.neg_one_le_sin _
        nlinarith only [hd0_gt1, hs1, hs_neg]
      have h1 : HasDerivAt (fun x => sind x * cosd x) (lam * ((cosd a) ^ 2 - (sind a) ^ 2)) a := by
        convert (hasDerivAt_sind a).mul (hasDerivAt_cosd a) using 1; dsimp only [lam]; ring
      have hrt : HasDerivAt (fun x => Real.sqrt (d₀ ^ 2 - (sind x) ^ 2))
          (-lam * sind a * cosd a / Real.sqrt (d₀ ^ 2 - (sind a) ^ 2)) a := by
        have hsub : HasDerivAt (fun x => d₀ ^ 2 - (sind x) ^ 2) (-2 * lam * sind a * cosd a) a := by
          have hp := (hasDerivAt_sind a).pow 2
          convert (hasDerivAt_const a (d₀ ^ 2)).sub hp using 1; dsimp only [lam]; ring
        convert hsub.sqrt (ne_of_gt hdiff) using 1
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hdiff)]
      have h2 := (hasDerivAt_sind a).mul hrt
      convert h1.add h2 using 1
      dsimp only [g', lam]
      have hsq : (Real.sqrt (d₀ ^ 2 - (sind a) ^ 2)) ^ 2 = d₀ ^ 2 - (sind a) ^ 2 := Real.sq_sqrt (le_of_lt hdiff)
      have hrne : Real.sqrt (d₀ ^ 2 - (sind a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff)
      field_simp [hrne]; rw [hsq]; ring
    have hd2 : ∀ a ∈ Set.Ioo (c / 2) (min c (180 - c)), HasDerivAt g'
        (lam ^ 2 * (-4 * sind a * cosd a +
          sind a * (2 * (sind a) ^ 2 - d₀ ^ 2) / Real.sqrt (d₀ ^ 2 - (sind a) ^ 2) +
          sind a * (2 * (sind a) ^ 2 - 3 * d₀ ^ 2) * (cosd a) ^ 2 / (Real.sqrt (d₀ ^ 2 - (sind a) ^ 2)) ^ 3)) a := by
      intro a ha
      have ⟨ha30, ha90, _, _⟩ := hI_sub a ⟨le_of_lt ha.1, le_of_lt ha.2⟩
      have hdiff : 0 < d₀ ^ 2 - (sind a) ^ 2 := by
        have hs1 : sind a ≤ 1 := Real.sin_le_one _; have hs_neg : -1 ≤ sind a := Real.neg_one_le_sin _
        nlinarith only [hd0_gt1, hs1, hs_neg]
      have hrt : HasDerivAt (fun x => Real.sqrt (d₀ ^ 2 - (sind x) ^ 2))
          (-lam * sind a * cosd a / Real.sqrt (d₀ ^ 2 - (sind a) ^ 2)) a := by
        have hsub : HasDerivAt (fun x => d₀ ^ 2 - (sind x) ^ 2) (-2 * lam * sind a * cosd a) a := by
          convert (hasDerivAt_const a (d₀ ^ 2)).sub ((hasDerivAt_sind a).pow 2) using 1; dsimp only [lam]; ring
        convert hsub.sqrt (ne_of_gt hdiff) using 1
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hdiff)]
      have h1 : HasDerivAt (fun x => (cosd x) ^ 2 - (sind x) ^ 2) (-4 * lam * sind a * cosd a) a := by
        convert ((hasDerivAt_cosd a).pow 2).sub ((hasDerivAt_sind a).pow 2) using 1; dsimp only [lam]; ring
      have hnum : HasDerivAt (fun x => cosd x * (d₀ ^ 2 - 2 * (sind x) ^ 2))
          (-lam * sind a * (d₀ ^ 2 - 2 * (sind a) ^ 2) - 4 * lam * sind a * (cosd a) ^ 2) a := by
        have hf := (hasDerivAt_const a (d₀ ^ 2)).sub (((hasDerivAt_sind a).pow 2).const_mul 2)
        convert (hasDerivAt_cosd a).mul hf using 1
        simp only [Pi.sub_apply, Pi.pow_apply]; dsimp only [lam]; ring
      have hq := hnum.div hrt (ne_of_gt (Real.sqrt_pos.mpr hdiff))
      have hfull := (h1.add hq).const_mul lam
      convert hfull using 1
      set R := Real.sqrt (d₀ ^ 2 - (sind a) ^ 2)
      have hR2 : R ^ 2 = d₀ ^ 2 - (sind a) ^ 2 := Real.sq_sqrt (le_of_lt hdiff)
      have hR3 : R ^ 3 = (d₀ ^ 2 - (sind a) ^ 2) * R := by rw [pow_succ, hR2]
      have hRne : R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff)
      rw [hR3, hR2]
      field_simp [hRne, ne_of_gt hdiff]
      rw [hR2]; ring
    have hconc_g : ConcaveOn ℝ I g := by
      apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
        (fun a ha => (hd1 a ha).continuousAt.continuousWithinAt)
        (fun a ha => (hd1 a (interior_subset ha)).hasDerivWithinAt)
        (fun a ha => by rw [interior_Icc] at ha; exact (hd2 a ha).hasDerivWithinAt)
      intro a ha; rw [interior_Icc] at ha
      have ⟨ha30, ha90, hac, _⟩ := hI_sub a ⟨le_of_lt ha.1, le_of_lt ha.2⟩
      set s := sind a
      set w := d₀ ^ 2 - s ^ 2
      have hs0 : 0 ≤ s := by unfold s sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, ha30]) (by nlinarith only [Real.pi_pos, ha90])
      have hc0 : 0 ≤ cosd a := by unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith only [Real.pi_pos, ha30], by nlinarith only [Real.pi_pos, ha90]⟩
      have hs1 : s ≤ 1 := Real.sin_le_one _
      have hw : 0 < w := by dsimp only [w]; nlinarith only [hd0_gt1, hs0, hs1]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam)
      -- Last term ≤ 0 since 2 s^2 - 3 d₀^2 ≤ 0:
      have hlast : s * (2 * s ^ 2 - 3 * d₀ ^ 2) * (cosd a) ^ 2 / (Real.sqrt w) ^ 3 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        have h1 : 2 * s ^ 2 - 3 * d₀ ^ 2 ≤ 0 := by nlinarith only [hd0_gt1, hs0, hs1]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs0 h1) (sq_nonneg _)
      -- First + middle ≤ 0:
      have hmid : -4 * s * cosd a + s * (2 * s ^ 2 - d₀ ^ 2) / Real.sqrt w ≤ 0 := by
        by_cases hpos : 2 * s ^ 2 - d₀ ^ 2 ≤ 0
        · have h1 : s * (2 * s ^ 2 - d₀ ^ 2) / Real.sqrt w ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs0 hpos) (Real.sqrt_nonneg w)
          nlinarith only [hs0, hc0, h1]
        · push Not at hpos
          -- Since d₀^2 = 2 - 2 cos c < 2 s^2 ≤ 2, cos c > 0 (c < 90), and a ≤ c ⇒ cos c ≤ cos a!
          have hcosc_pos : 0 < cosd c := by nlinarith only [hd0_sq, hpos, hs0, hs1]
          have hc90 : c ≤ 90 := by
            by_contra hgt; push Not at hgt
            have hcn : cosd c ≤ 0 := by
              unfold cosd deg
              have h := Real.cos_nonneg_of_mem_Icc (x := Real.pi - c * Real.pi / 180)
                ⟨by nlinarith only [Real.pi_pos, hc120], by nlinarith only [Real.pi_pos, hgt]⟩
              rw [Real.cos_pi_sub] at h; linarith only [h]
            linarith only [hcosc_pos, hcn]
          have hcos_le : cosd c ≤ cosd a := by
            unfold cosd; exact cos_antitone_Icc (a := deg a) (b := deg c) (deg_nonneg (by linarith only [ha30]))
              (by unfold deg; nlinarith only [Real.pi_pos, hc90]) (by unfold deg; nlinarith only [Real.pi_pos, hac])
          have hs_le_sc : s ≤ sind c := by
            unfold s sind; exact sin_monotone_Icc (a := deg a) (b := deg c) (by unfold deg; nlinarith only [Real.pi_pos, ha30])
              (deg_le_pi_div_two hc90) (by unfold deg; nlinarith only [Real.pi_pos, hac])
          have hpyth_c : (sind c) ^ 2 + (cosd c) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
          have hnum_le : 2 * s ^ 2 - d₀ ^ 2 ≤ 2 * cosd c * (1 - cosd c) := by
            nlinarith only [hd0_sq, hpyth_c, hs0, hs_le_sc]
          have hw_ge : (1 - cosd c) ^ 2 ≤ w := by
            dsimp only [w]; nlinarith only [hd0_sq, hpyth_c, hs0, hs_le_sc]
          have h1c_nn : 0 ≤ 1 - cosd c := by unfold cosd; linarith only [Real.cos_le_one (deg c)]
          have hrt_ge : 1 - cosd c ≤ Real.sqrt w := by
            rw [← Real.sqrt_sq h1c_nn]; exact Real.sqrt_le_sqrt hw_ge
          have hquot : (2 * s ^ 2 - d₀ ^ 2) / Real.sqrt w ≤ 2 * cosd c := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hw)]
            nlinarith only [hnum_le, hrt_ge, hcosc_pos]
          have hmul : s * ((2 * s ^ 2 - d₀ ^ 2) / Real.sqrt w) ≤ s * (2 * cosd a) := by
            nlinarith only [hs0, hquot, hcos_le]
          rw [mul_div_assoc'] at hmul; nlinarith only [hmul, hs0, hc0]
      linarith only [hlast, hmid]
    simpa only [hge] using hconc_g
  -- Combine hm_conc and harc_conc into Qred:
  refine ⟨convex_Icc _ _, fun x hx y hy t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
  have hm := hm_conc.2 hx hy ht₁ ht₂ ht12
  have ha := harc_conc.2 hx hy ht₁ ht₂ ht12
  unfold Qred; simp only [smul_eq_mul] at hm ha ⊢
  have hb := bConst_pos
  have hlin : t₁ * (100 * bConst * sind c - 200 - 5 / 3 * (c - 60) + t * (c / 2 - 150)) +
      t₂ * (100 * bConst * sind c - 200 - 5 / 3 * (c - 60) + t * (c / 2 - 150)) =
      100 * bConst * sind c - 200 - 5 / 3 * (c - 60) + t * (c / 2 - 150) := by
    linear_combination (100 * bConst * sind c - 200 - 5 / 3 * (c - 60) + t * (c / 2 - 150)) * ht12
  have h1 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 100 * bConst)
  have h2 := mul_le_mul_of_nonneg_left ha ht0
  linarith

set_option maxHeartbeats 800000 in
/-- Endpoint checks for `Qred c (2 sind(c/2)) a t` at all 5 endpoints (lines 2649–2675). -/
private lemma Qred_endpoints_123 {c : ℝ} (hc60 : 60 < c) (hc120 : c ≤ 120) :
    0 ≤ Qred c (2 * sind (c / 2)) (c / 2) 0 ∧
    0 ≤ Qred c (2 * sind (c / 2)) 60 0 ∧
    0 ≤ Qred c (2 * sind (c / 2)) 60 (2 / 3) := by
  have hd0_sq : ∀ x : ℝ, (2 * sind (x / 2)) ^ 2 = 2 - 2 * cosd x := by
    intro x; unfold sind cosd deg
    rw [show x * Real.pi / 180 = 2 * (x / 2 * Real.pi / 180) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (x / 2 * Real.pi / 180); nlinarith
  have hsin60 : sind 60 = Real.sqrt 3 / 2 := by
    unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hcos60 : cosd 60 = 1 / 2 := by
    unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hsin30 : sind 30 = 1 / 2 := by
    unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hcos30 : cosd 30 = Real.sqrt 3 / 2 := by
    unfold cosd deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hsin120 : sind 120 = Real.sqrt 3 / 2 := by rw [show (120 : ℝ) = 180 - 60 by norm_num, sind_180_sub, hsin60]
  have hcos120 : cosd 120 = -(1 / 2 : ℝ) := by
    unfold cosd deg; rw [show (120 : ℝ) * Real.pi / 180 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hb3 : bConst * (Real.sqrt 3 / 2) = 1 := by
    unfold bConst; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  -- (1) a = c/2, t = 0:
  have hp1 : 0 ≤ Qred c (2 * sind (c / 2)) (c / 2) 0 := by
    have heq : ∀ x ∈ Set.Icc (60 : ℝ) 120,
        Qred x (2 * sind (x / 2)) (x / 2) 0 =
        100 * bConst * ((3 / 2) * sind x + (Real.sqrt 3 / 2) * (1 - cosd x)) - 200 - (5 / 3) * (x - 60) := by
      intro x hx; unfold Qred mFun
      have hs0 : 0 ≤ sind (x / 2) := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith [hx.1]) (by have := Real.pi_pos; nlinarith [hx.2])
      have hrt : Real.sqrt ((2 * sind (x / 2)) ^ 2 - (sind (x / 2)) ^ 2) = Real.sqrt 3 * sind (x / 2) := by
        rw [show (2 * sind (x / 2)) ^ 2 - (sind (x / 2)) ^ 2 = (Real.sqrt 3 * sind (x / 2)) ^ 2 by
          have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith, Real.sqrt_sq (by positivity)]
      have hsin_x : sind x = 2 * sind (x / 2) * cosd (x / 2) := by
        unfold sind cosd deg; rw [show x * Real.pi / 180 = 2 * (x / 2 * Real.pi / 180) by ring, Real.sin_two_mul]
      have hcos_x : 1 - cosd x = 2 * (sind (x / 2)) ^ 2 := by linarith [hd0_sq x]
      rw [hrt, zero_mul, add_zero]
      have h1 : sind x + (cosd (x / 2) + Real.sqrt 3 * sind (x / 2)) * sind (x / 2) =
          (3 / 2) * sind x + (Real.sqrt 3 / 2) * (1 - cosd x) := by linear_combination -(1 / 2) * hsin_x - (Real.sqrt 3 / 2) * hcos_x
      rw [h1]
    set F1 := fun x => 100 * bConst * ((3 / 2) * sind x + (Real.sqrt 3 / 2) * (1 - cosd x)) - 200 - (5 / 3) * (x - 60)
    have hconc : ConcaveOn ℝ (Set.Icc (60 : ℝ) 120) F1 := by
      set lam := Real.pi / 180
      have hd1 : ∀ x, HasDerivAt F1 (100 * bConst * lam * ((3 / 2) * cosd x + (Real.sqrt 3 / 2) * sind x) - 5 / 3) x := by
        intro x; dsimp only [F1]
        have h1 := ((hasDerivAt_sind x).const_mul (3 / 2)).add (((hasDerivAt_const x 1).sub (hasDerivAt_cosd x)).const_mul (Real.sqrt 3 / 2))
        have h2 := ((hasDerivAt_id' x).sub (hasDerivAt_const x 60)).const_mul (5 / 3)
        convert ((h1.const_mul (100 * bConst)).sub (hasDerivAt_const x 200)).sub h2 using 1; dsimp only [lam]; ring
      have hd2 : ∀ x, HasDerivAt (fun y => 100 * bConst * lam * ((3 / 2) * cosd y + (Real.sqrt 3 / 2) * sind y) - 5 / 3)
          (100 * bConst * lam ^ 2 * (-(3 / 2) * sind x + (Real.sqrt 3 / 2) * cosd x)) x := by
        intro x
        have h1 := ((hasDerivAt_cosd x).const_mul (3 / 2)).add ((hasDerivAt_sind x).const_mul (Real.sqrt 3 / 2))
        convert (h1.const_mul (100 * bConst * lam)).sub (hasDerivAt_const x (5 / 3)) using 1; dsimp only [lam]; ring
      apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 60 120)
        (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
        (fun x _ => (hd1 x).hasDerivWithinAt) (fun x _ => (hd2 x).hasDerivWithinAt)
      intro x hx; rw [interior_Icc] at hx
      have hs_ge : Real.sqrt 3 / 2 ≤ sind x := by
        by_cases h90 : x ≤ 90
        · rw [← hsin60]; unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos]) (deg_le_pi_div_two h90) (by unfold deg; nlinarith [Real.pi_pos, hx.1])
        · push Not at h90; rw [← sind_180_sub x, ← hsin60]; unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos]) (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos, hx.2])
      have hc_le : cosd x ≤ 1 / 2 := by
        rw [← hcos60]; unfold cosd; exact cos_antitone_Icc (deg_nonneg (t := 60) (by norm_num))
          (by unfold deg; nlinarith [Real.pi_pos, hx.2]) (by unfold deg; nlinarith [Real.pi_pos, hx.1])
      have hneg : -(3 / 2) * sind x + (Real.sqrt 3 / 2) * cosd x ≤ 0 := by nlinarith [Real.sqrt_nonneg 3]
      exact mul_nonpos_of_nonneg_of_nonpos (by have := bConst_pos; positivity) hneg
    have h60 : F1 60 = 0 := by dsimp only [F1]; rw [hsin60, hcos60]; nlinarith [hb3]
    have h120 : F1 120 = 0 := by dsimp only [F1]; rw [hsin120, hcos120]; nlinarith [hb3]
    rw [heq c ⟨le_of_lt hc60, hc120⟩]
    exact concaveOn_ge_of_endpoints (f := F1) hconc ⟨le_of_lt hc60, hc120⟩ (by linarith) (by linarith)
  -- (2) & (3) a = 60, t = 0 and t = 2/3: D(x) = 100(b sin x + 1/2 + √(5/4 - 2 cos x) - 2) - (5/3)(x - 60)
  set Dfun := fun x : ℝ => 100 * (bConst * sind x + 1 / 2 + Real.sqrt (5 / 4 - 2 * cosd x) - 2) - (5 / 3) * (x - 60)
  have hQ60_eq : ∀ x ∈ Set.Icc (60 : ℝ) 120, Qred x (2 * sind (x / 2)) 60 0 = Dfun x := by
    intro x _; unfold Qred mFun; dsimp only [Dfun]
    rw [hsin60, hcos60, hd0_sq x, show (2 - 2 * cosd x) - (Real.sqrt 3 / 2) ^ 2 = 5 / 4 - 2 * cosd x by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring]
    have h1 : 100 * bConst * (sind x + (1 / 2 + Real.sqrt (5 / 4 - 2 * cosd x)) * (Real.sqrt 3 / 2)) =
        100 * (bConst * sind x + (1 / 2 + Real.sqrt (5 / 4 - 2 * cosd x)) * (bConst * (Real.sqrt 3 / 2))) := by ring
    rw [h1, hb3, mul_one]; ring
  have hD_conc : ConcaveOn ℝ (Set.Icc (60 : ℝ) 120) Dfun := by
    set lam := Real.pi / 180
    have hrad_pos : ∀ x ∈ Set.Icc (60 : ℝ) 120, 0 < 5 / 4 - 2 * cosd x := by
      intro x hx
      have hc : cosd x ≤ 1 / 2 := by
        rw [← hcos60]; unfold cosd; exact cos_antitone_Icc (deg_nonneg (t := 60) (by norm_num))
          (by unfold deg; nlinarith [Real.pi_pos, hx.2]) (by unfold deg; nlinarith [Real.pi_pos, hx.1])
      linarith
    have hd1 : ∀ x ∈ Set.Icc (60 : ℝ) 120, HasDerivAt Dfun
        (100 * lam * (bConst * cosd x + sind x / Real.sqrt (5 / 4 - 2 * cosd x)) - 5 / 3) x := by
      intro x hx; dsimp only [Dfun]
      have hpos := hrad_pos x hx
      have hrt : HasDerivAt (fun y => Real.sqrt (5 / 4 - 2 * cosd y))
          (lam * sind x / Real.sqrt (5 / 4 - 2 * cosd x)) x := by
        have h1 : HasDerivAt (fun y => 5 / 4 - 2 * cosd y) (2 * lam * sind x) x := by
          convert (hasDerivAt_const x (5 / 4 : ℝ)).sub ((hasDerivAt_cosd x).const_mul 2) using 1; dsimp only [lam]; ring
        convert h1.sqrt (ne_of_gt hpos) using 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
      have hsum := (((((hasDerivAt_sind x).const_mul bConst).add (hasDerivAt_const x (1 / 2 : ℝ))).add hrt).sub (hasDerivAt_const x 2)).const_mul 100
      have hlin := ((hasDerivAt_id' x).sub (hasDerivAt_const x 60)).const_mul (5 / 3)
      convert hsum.sub hlin using 1; dsimp only [lam]; ring
    have hd2 : ∀ x ∈ Set.Ioo (60 : ℝ) 120,
        HasDerivAt (fun y => 100 * lam * (bConst * cosd y + sind y / Real.sqrt (5 / 4 - 2 * cosd y)) - 5 / 3)
          (100 * lam ^ 2 * (-bConst * sind x + ((5 / 4) * cosd x - (cosd x) ^ 2 - 1) / (Real.sqrt (5 / 4 - 2 * cosd x)) ^ 3)) x := by
      intro x hx
      have hpos := hrad_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hrt : HasDerivAt (fun y => Real.sqrt (5 / 4 - 2 * cosd y))
          (lam * sind x / Real.sqrt (5 / 4 - 2 * cosd x)) x := by
        have h1 : HasDerivAt (fun y => 5 / 4 - 2 * cosd y) (2 * lam * sind x) x := by
          convert (hasDerivAt_const x (5 / 4 : ℝ)).sub ((hasDerivAt_cosd x).const_mul 2) using 1; dsimp only [lam]; ring
        convert h1.sqrt (ne_of_gt hpos) using 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
      have hq := (hasDerivAt_sind x).div hrt (ne_of_gt (Real.sqrt_pos.mpr hpos))
      have hfull := (((hasDerivAt_cosd x).const_mul bConst).add hq).const_mul (100 * lam)
      convert hfull.sub (hasDerivAt_const x (5 / 3 : ℝ)) using 1
      set R := Real.sqrt (5 / 4 - 2 * cosd x)
      have hR2 : R ^ 2 = 5 / 4 - 2 * cosd x := Real.sq_sqrt (le_of_lt hpos)
      have hR3 : R ^ 3 = (5 / 4 - 2 * cosd x) * R := by rw [pow_succ, hR2]
      have hpyth : (sind x) ^ 2 + (cosd x) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
      have hRne : R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      dsimp only [lam]
      rw [hR3, hR2]
      field_simp [hRne, ne_of_gt hpos]
      rw [hR2, show (sind x) ^ 2 = 1 - (cosd x) ^ 2 by linarith only [hpyth]]; ring
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 60 120)
      (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd1 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact (hd2 x hx).hasDerivWithinAt)
    intro x hx; rw [interior_Icc] at hx
    have hpos := hrad_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have hs0 : 0 ≤ sind x := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith [hx.1]) (by have := Real.pi_pos; nlinarith [hx.2])
    have hquad : (5 / 4) * cosd x - (cosd x) ^ 2 - 1 ≤ 0 := by nlinarith [sq_nonneg (cosd x - 5 / 8)]
    have hdiv : ((5 / 4) * cosd x - (cosd x) ^ 2 - 1) / (Real.sqrt (5 / 4 - 2 * cosd x)) ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hquad (by positivity)
    nlinarith [bConst_pos]
  have hD60 : Dfun 60 = 0 := by
    dsimp only [Dfun]; rw [hsin60, hcos60, hb3, show (5 / 4 : ℝ) - 2 * (1 / 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hD120 : Dfun 120 = 0 := by
    dsimp only [Dfun]; rw [hsin120, hcos120, hb3, show (5 / 4 : ℝ) - 2 * -(1 / 2) = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hp2 : 0 ≤ Qred c (2 * sind (c / 2)) 60 0 := by
    rw [hQ60_eq c ⟨le_of_lt hc60, hc120⟩]
    exact concaveOn_ge_of_endpoints hD_conc ⟨le_of_lt hc60, hc120⟩ (by linarith) (by linarith)
  have hp3 : 0 ≤ Qred c (2 * sind (c / 2)) 60 (2 / 3) := by
    have hrel : Qred c (2 * sind (c / 2)) 60 (2 / 3) =
        Dfun c + (2 / 3) * (arcsind (sind 60 / (2 * sind (c / 2))) + c / 2 - 90) := by
      have h1 := hQ60_eq c ⟨le_of_lt hc60, hc120⟩
      unfold Qred at h1 ⊢; linarith
    rw [hrel]
    -- Bound u(x) = arcsind(sind 60 / (2 sind(x/2))) on [60, 120]: u(60) = 60, u(120) = 30, -3/2 ≤ u'(x) ≤ 0!
    set ufn := fun x => arcsind (sind 60 / (2 * sind (x / 2)))
    have hu_60 : ufn 60 = 60 := by
      dsimp only [ufn]; rw [show (60 / 2 : ℝ) = 30 by norm_num, hsin30, hsin60, mul_one_div,
        show (2 : ℝ) / 2 = 1 by norm_num, div_one]
      unfold arcsind
      rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]; norm_num
    have hu_120 : ufn 120 = 30 := by
      dsimp only [ufn]; rw [show (120 / 2 : ℝ) = 60 by norm_num, hsin60]
      have : Real.sqrt 3 / 2 / (2 * (Real.sqrt 3 / 2)) = 1 / 2 := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
      rw [this, arcsind_half]
    have hu_ge30 : 30 ≤ ufn c := by
      rw [← hu_120]; dsimp only [ufn]; unfold arcsind
      apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
      have hs : sind (c / 2) ≤ sind (120 / 2) := by
        unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ c / 2), Real.pi_pos])
          (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
      have hspos : 0 < sind (c / 2) := by unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
      have hle : sind 60 / (2 * sind (120 / 2)) ≤ sind 60 / (2 * sind (c / 2)) :=
        div_le_div_of_nonneg_left (by rw [hsin60]; positivity) (by linarith) (by linarith)
      have := Real.arcsin_le_arcsin hle; linarith
    have hu_ge_aff : 60 - (3 / 2) * (c - 60) ≤ ufn c := by
      have hmono : MonotoneOn (fun x => ufn x + (3 / 2) * (x - 60)) (Set.Icc 60 120) := by
        have hd : ∀ x ∈ Set.Ioo (60 : ℝ) 120,
            HasDerivAt (fun y => ufn y + (3 / 2) * (y - 60))
              (3 / 2 - sind 60 * cosd (x / 2) / ((2 * sind (x / 2)) * Real.sqrt ((2 * sind (x / 2)) ^ 2 - (sind 60) ^ 2))) x := by
          intro x hx
          set d := 2 * sind (x / 2)
          have hd_gt1 : 1 < d := by
            dsimp only [d]; rw [show (1 : ℝ) = 2 * sind 30 by rw [hsin30]; norm_num]
            have hstrict := Real.strictMonoOn_sin (a := deg 30) (b := deg (x / 2))
              ⟨by unfold deg; nlinarith only [Real.pi_pos], by unfold deg; nlinarith only [Real.pi_pos]⟩
              ⟨by unfold deg; nlinarith only [Real.pi_pos, hx.1], by unfold deg; nlinarith only [Real.pi_pos, hx.2]⟩
              (by unfold deg; nlinarith only [Real.pi_pos, hx.1])
            unfold sind; linarith only [hstrict]
          have hdiff : 0 < d ^ 2 - (sind 60) ^ 2 := by rw [hsin60, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith only [hd_gt1]
          have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by convert (hasDerivAt_id' x).div_const 2 using 1
          have hd_d : HasDerivAt (fun y => 2 * sind (y / 2)) ((Real.pi / 180) * cosd (x / 2)) x := by
            convert ((hasDerivAt_sind (x / 2)).comp x hhalf).const_mul 2 using 1
            · ext y; dsimp only [Function.comp_apply]
            · ring
          have hdiv_d := (hasDerivAt_const x (sind 60)).div hd_d ((by linarith only [hd_gt1] : d ≠ 0))
          have harg_gt : -1 < sind 60 / d := by
            have hpos : 0 < sind 60 / d := by rw [hsin60]; positivity
            linarith only [hpos]
          have harg_lt : sind 60 / d < 1 := by rw [div_lt_one (by linarith only [hd_gt1]), hsin60]; linarith only [sqrt3_lt, hd_gt1]
          have harc := (((Real.hasDerivAt_arcsin (ne_of_gt harg_gt) (ne_of_lt harg_lt)).comp x hdiv_d).mul_const 180).div_const Real.pi
          have hlin := ((hasDerivAt_id' x).sub (hasDerivAt_const x 60)).const_mul (3 / 2)
          convert harc.add hlin using 1
          · ext y; simp only [ufn, arcsind, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
          · have hrad : Real.sqrt (1 - (sind 60 / d) ^ 2) = Real.sqrt (d ^ 2 - (sind 60) ^ 2) / d := by
              rw [div_pow, show 1 - (sind 60) ^ 2 / d ^ 2 = (d ^ 2 - (sind 60) ^ 2) / d ^ 2 by field_simp [(by linarith only [hd_gt1] : d ≠ 0)],
                Real.sqrt_div (le_of_lt hdiff), Real.sqrt_sq (by linarith only [hd_gt1])]
            rw [hrad]
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            have hrne : Real.sqrt (d ^ 2 - (sind 60) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff)
            have hs_ne : sind (x / 2) ≠ 0 := by dsimp only [d] at hd_gt1; linarith only [hd_gt1]
            dsimp only [d] at hrne ⊢
            field_simp [hpi, hrne, hs_ne]; ring
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 60 120)
        · have hcont : ContinuousOn (fun y => sind 60 / (2 * sind (y / 2))) (Set.Icc 60 120) := by
            unfold sind deg
            apply ContinuousOn.div continuousOn_const
              (continuousOn_const.mul (Real.continuous_sin.comp (((continuous_id.div_const _).mul continuous_const).div_const _)).continuousOn)
            intro y hy
            have hspos : 0 < Real.sin (y / 2 * Real.pi / 180) :=
              sin_pos_of_Ioo (by nlinarith only [Real.pi_pos, hy.1]) (by nlinarith only [Real.pi_pos, hy.2])
            simp only [Pi.mul_apply, Function.comp_apply, id_eq]
            linarith only [hspos]
          dsimp only [ufn]; unfold arcsind
          exact (((Real.continuous_arcsin.comp_continuousOn hcont).mul continuousOn_const).div_const Real.pi).add
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        · intro x hx; rw [interior_Icc] at hx; exact (hd x hx).hasDerivWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hd_ge1 : 1 ≤ 2 * sind (x / 2) := by
            rw [show (1 : ℝ) = 2 * sind 30 by rw [hsin30]; norm_num]
            unfold sind; have hm := sin_monotone_Icc (a := deg 30) (b := deg (x / 2))
              (by unfold deg; nlinarith only [Real.pi_pos])
              (deg_le_pi_div_two (t := x / 2) (by linarith only [hx.2])) (by unfold deg; nlinarith only [Real.pi_pos, hx.1])
            linarith only [hm]
          have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt ((2 * sind (x / 2)) ^ 2 - (sind 60) ^ 2) := by
            have hq : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [hq]
            apply Real.sqrt_le_sqrt
            rw [hsin60, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith only [hd_ge1]
          have hc_le : cosd (x / 2) ≤ Real.sqrt 3 / 2 := by
            rw [← hcos30]; unfold cosd; exact cos_antitone_Icc (a := deg 30) (b := deg (x / 2))
              (deg_nonneg (t := 30) (by norm_num))
              (by unfold deg; nlinarith only [Real.pi_pos, hx.2]) (by unfold deg; nlinarith only [Real.pi_pos, hx.1])
          have hnum : sind 60 * cosd (x / 2) ≤ 3 / 4 := by
            rw [hsin60]; have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            have hc0 : 0 ≤ cosd (x / 2) := by unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith only [Real.pi_pos, hx.1], by nlinarith only [Real.pi_pos, hx.2]⟩
            nlinarith only [Real.sqrt_nonneg 3, hsq3, hc_le, hc0]
          have hden : (1 / 2 : ℝ) ≤ (2 * sind (x / 2)) * Real.sqrt ((2 * sind (x / 2)) ^ 2 - (sind 60) ^ 2) := by
            nlinarith only [hd_ge1, hrt_ge]
          have hdiv : sind 60 * cosd (x / 2) / ((2 * sind (x / 2)) * Real.sqrt ((2 * sind (x / 2)) ^ 2 - (sind 60) ^ 2)) ≤ 3 / 2 := by
            rw [div_le_iff₀ (by linarith only [hden])]; linarith only [hnum, hden]
          linarith only [hdiv]
      have hval := hmono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hc60, hc120⟩ (le_of_lt hc60)
      dsimp only at hval; rw [hu_60] at hval; linarith
    -- Dfun 80 > 20 > 40/3:
    have hD80 : (40 / 3 : ℝ) ≤ Dfun 80 := by
      dsimp only [Dfun]
      have hs80 := sind_80_gt; have hc80 := cosd_80_lt; have hb := bConst_bounds.1
      have hrt : (0.94 : ℝ) < Real.sqrt (5 / 4 - 2 * cosd 80) := sqrt_gt_of_sq_lt (by norm_num) (by linarith)
      nlinarith
    by_cases hc80 : c ≤ 80
    · have hconc' : ConcaveOn ℝ (Set.Icc (60 : ℝ) 80) (fun x => Dfun x - (2 / 3) * (x - 60)) :=
        (hD_conc.subset (Set.Icc_subset_Icc le_rfl (by norm_num)) (convex_Icc 60 80)).sub
          ⟨convex_Icc 60 80, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith only [hab]⟩
      have h : (0 : ℝ) ≤ Dfun c - (2 / 3) * (c - 60) :=
        concaveOn_ge_of_endpoints (f := fun x => Dfun x - (2 / 3) * (x - 60)) hconc' ⟨le_of_lt hc60, hc80⟩
          (by linarith only [hD60]) (by linarith only [hD80])
      linarith only [h, hu_ge_aff]
    · push Not at hc80
      have hconc' : ConcaveOn ℝ (Set.Icc (80 : ℝ) 120) (fun x => Dfun x - (120 - x) / 3) :=
        (hD_conc.subset (Set.Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc 80 120)).sub
          ⟨convex_Icc 80 120, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith only [hab]⟩
      have h : (0 : ℝ) ≤ Dfun c - (120 - c) / 3 :=
        concaveOn_ge_of_endpoints (f := fun x => Dfun x - (120 - x) / 3) hconc' ⟨le_of_lt hc80, hc120⟩
          (by linarith only [hD80]) (by linarith only [hD120])
      linarith only [h, hu_ge30]
  exact ⟨hp1, hp2, hp3⟩

set_option maxHeartbeats 800000 in
private lemma Qred_endpoints_45 {c : ℝ} (hc60 : 60 < c) (hc120 : c ≤ 120) :
    (c ≤ 90 → 0 ≤ Qred c (2 * sind (c / 2)) c (2 / 3)) ∧
    (90 ≤ c → 0 ≤ Qred c (2 * sind (c / 2)) (180 - c) (2 / 3)) := by
  have hd0_sq : ∀ x : ℝ, (2 * sind (x / 2)) ^ 2 = 2 - 2 * cosd x := by
    intro x; unfold sind cosd deg
    rw [show x * Real.pi / 180 = 2 * (x / 2 * Real.pi / 180) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (x / 2 * Real.pi / 180); nlinarith
  have hsin60 : sind 60 = Real.sqrt 3 / 2 := by
    unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hsin120 : sind 120 = Real.sqrt 3 / 2 := by rw [show (120 : ℝ) = 180 - 60 by norm_num, sind_180_sub, hsin60]
  have hb3 : bConst * (Real.sqrt 3 / 2) = 1 := by
    unfold bConst; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  -- (4) a = c (60 < c ≤ 90), t = 2/3:
  have hp4 : c ≤ 90 → 0 ≤ Qred c (2 * sind (c / 2)) c (2 / 3) := by
    intro hc90
    unfold Qred mFun
    have hpyth_c : (sind c) ^ 2 + (cosd c) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
    have hrt : Real.sqrt ((2 * sind (c / 2)) ^ 2 - (sind c) ^ 2) = 1 - cosd c := by
      rw [hd0_sq c, show 2 - 2 * cosd c - (sind c) ^ 2 = (1 - cosd c) ^ 2 by nlinarith only [hpyth_c],
        Real.sqrt_sq (by unfold cosd; linarith only [Real.cos_le_one (deg c)])]
    have hs_div : sind c / (2 * sind (c / 2)) = cosd (c / 2) := by
      have hs2 : sind c = 2 * sind (c / 2) * cosd (c / 2) := by
        unfold sind cosd deg; rw [show c * Real.pi / 180 = 2 * (c / 2 * Real.pi / 180) by ring, Real.sin_two_mul]
      have hpos : 0 < sind (c / 2) := by unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
      rw [hs2]; field_simp [ne_of_gt hpos]
    have harc : arcsind (sind c / (2 * sind (c / 2))) = 90 - c / 2 := by
      rw [hs_div]
      have hcs : cosd (c / 2) = sind (90 - c / 2) := by
        unfold cosd sind deg; rw [show (90 - c / 2) * Real.pi / 180 = Real.pi / 2 - c / 2 * Real.pi / 180 by ring, Real.sin_pi_div_two_sub]
      rw [hcs]; unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    rw [hrt, harc]
    linarith [two_hundred_b_sin_ge (le_of_lt hc60) hc90]
  -- (5) a = 180 - c (90 ≤ c ≤ 120), t = 2/3:
  have hp5 : 90 ≤ c → 0 ≤ Qred c (2 * sind (c / 2)) (180 - c) (2 / 3) := by
    intro hc90
    have heq : ∀ x ∈ Set.Icc (90 : ℝ) 120,
        Qred x (2 * sind (x / 2)) (180 - x) (2 / 3) =
        100 * bConst * (2 * sind x - sind (2 * x)) - 200 - (5 / 3) * (x - 60) + (2 / 3) * (120 - x) := by
      intro x hx; unfold Qred mFun
      have hsin180 : sind (180 - x) = sind x := sind_180_sub x
      have hcos180 : cosd (180 - x) = -cosd x := by
        unfold cosd deg; rw [show (180 - x) * Real.pi / 180 = Real.pi - x * Real.pi / 180 by ring, Real.cos_pi_sub]
      have hpyth_x : (sind x) ^ 2 + (cosd x) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
      have hrt : Real.sqrt ((2 * sind (x / 2)) ^ 2 - (sind x) ^ 2) = 1 - cosd x := by
        rw [hd0_sq x, show 2 - 2 * cosd x - (sind x) ^ 2 = (1 - cosd x) ^ 2 by nlinarith only [hpyth_x],
          Real.sqrt_sq (by unfold cosd; linarith only [Real.cos_le_one (deg x)])]
      have hs_div : sind x / (2 * sind (x / 2)) = cosd (x / 2) := by
        have hs2 : sind x = 2 * sind (x / 2) * cosd (x / 2) := by
          unfold sind cosd deg; rw [show x * Real.pi / 180 = 2 * (x / 2 * Real.pi / 180) by ring, Real.sin_two_mul]
        have hpos : 0 < sind (x / 2) := by unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [hx.1]) (by have := Real.pi_pos; nlinarith [hx.2])
        rw [hs2]; field_simp [ne_of_gt hpos]
      have harc : arcsind (sind x / (2 * sind (x / 2))) = 90 - x / 2 := by
        rw [hs_div]
        have hcs : cosd (x / 2) = sind (90 - x / 2) := by
          unfold cosd sind deg; rw [show (90 - x / 2) * Real.pi / 180 = Real.pi / 2 - x / 2 * Real.pi / 180 by ring, Real.sin_pi_div_two_sub]
        rw [hcs]; unfold arcsind sind deg
        rw [Real.arcsin_sin (by nlinarith [Real.pi_pos, hx.1, hx.2]) (by nlinarith [Real.pi_pos, hx.1, hx.2])]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
      have hsin2 : sind (2 * x) = 2 * sind x * cosd x := by
        unfold sind cosd deg; rw [show (2 * x) * Real.pi / 180 = 2 * (x * Real.pi / 180) by ring, Real.sin_two_mul]
      rw [hsin180, hcos180, hrt, harc, hsin2]; ring
    set F5 := fun x => 100 * bConst * (2 * sind x - sind (2 * x)) - 200 - (5 / 3) * (x - 60) + (2 / 3) * (120 - x)
    have hconc : ConcaveOn ℝ (Set.Icc (90 : ℝ) 120) F5 := by
      set lam := Real.pi / 180
      have hd1 : ∀ x, HasDerivAt F5 (100 * bConst * lam * (2 * cosd x - 2 * cosd (2 * x)) - 7 / 3) x := by
        intro x; dsimp only [F5]
        have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by convert (hasDerivAt_id' x).const_mul 2 using 1; norm_num
        have h1 := ((hasDerivAt_sind x).const_mul 2).sub ((hasDerivAt_sind (2 * x)).comp x h2)
        have h3 := ((hasDerivAt_id' x).sub (hasDerivAt_const x 60)).const_mul (5 / 3)
        have h4 := ((hasDerivAt_const x 120).sub (hasDerivAt_id' x)).const_mul (2 / 3)
        convert (((h1.const_mul (100 * bConst)).sub (hasDerivAt_const x 200)).sub h3).add h4 using 1
        · ext y; dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
        · dsimp only [lam]; ring
      have hd2 : ∀ x, HasDerivAt (fun y => 100 * bConst * lam * (2 * cosd y - 2 * cosd (2 * y)) - 7 / 3)
          (100 * bConst * lam ^ 2 * (-2 * sind x + 4 * sind (2 * x))) x := by
        intro x
        have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by convert (hasDerivAt_id' x).const_mul 2 using 1; norm_num
        have h1 := ((hasDerivAt_cosd x).const_mul 2).sub (((hasDerivAt_cosd (2 * x)).comp x h2).const_mul 2)
        convert (h1.const_mul (100 * bConst * lam)).sub (hasDerivAt_const x (7 / 3)) using 1
        · ext y; dsimp only [Function.comp_apply, Pi.sub_apply]
        · dsimp only [lam]; ring
      apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 90 120)
        (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
        (fun x _ => (hd1 x).hasDerivWithinAt) (fun x _ => (hd2 x).hasDerivWithinAt)
      intro x hx; rw [interior_Icc] at hx
      apply mul_nonpos_of_nonneg_of_nonpos (by have := bConst_pos; positivity)
      have hsin2 : sind (2 * x) = 2 * sind x * cosd x := by
        unfold sind cosd deg; rw [show (2 * x) * Real.pi / 180 = 2 * (x * Real.pi / 180) by ring, Real.sin_two_mul]
      have hs0 : 0 ≤ sind x := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith [hx.1]) (by have := Real.pi_pos; nlinarith [hx.2])
      have hc0 : cosd x ≤ 0 := by
        unfold cosd deg
        have h := Real.cos_nonneg_of_mem_Icc (x := Real.pi - x * Real.pi / 180) ⟨by nlinarith [Real.pi_pos, hx.2], by nlinarith [Real.pi_pos, hx.1]⟩
        rw [Real.cos_pi_sub] at h; linarith
      nlinarith [hsin2]
    have h90 : 0 ≤ F5 90 := by
      dsimp only [F5]
      rw [show sind 90 = 1 by unfold sind deg; rw [show (90 : ℝ) * Real.pi / 180 = Real.pi / 2 by ring, Real.sin_pi_div_two],
        show sind (2 * 90) = 0 by unfold sind deg; rw [show (2 * 90 : ℝ) * Real.pi / 180 = Real.pi by ring, Real.sin_pi]]
      linarith [bConst_bounds.1]
    have h120 : 0 ≤ F5 120 := by
      dsimp only [F5]
      have h240 : sind (2 * 120) = -(Real.sqrt 3 / 2) := by
        unfold sind deg
        rw [show (2 * 120 : ℝ) * Real.pi / 180 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
      rw [hsin120, h240]; nlinarith [hb3]
    rw [heq c ⟨hc90, hc120⟩]
    exact concaveOn_ge_of_endpoints (f := F5) hconc ⟨hc90, hc120⟩ h90 h120
  exact ⟨hp4, hp5⟩

private lemma Qred_ge_zero {c d a t : ℝ} (hc60 : 60 < c) (hc120 : c ≤ 120)
    (ha_ge_c2 : c / 2 ≤ a) (ha_le_min : a ≤ min c (180 - c))
    (ht_eq : t = if 60 < a then 2 / 3 else 0) (hd_ge_d0 : 2 * sind (c / 2) ≤ d) :
    0 ≤ Qred c d a t := by
  have ht0 : 0 ≤ t := by rw [ht_eq]; split_ifs <;> norm_num
  have ht23 : t ≤ 2 / 3 := by rw [ht_eq]; split_ifs <;> norm_num
  apply le_trans _ (Qred_mono_d hc60 hc120 ha_ge_c2 ha_le_min ht0 ht23 le_rfl hd_ge_d0)
  have hconc := Qred_concave_a hc60 hc120 ht0
  have ⟨he1, he2, he3⟩ := Qred_endpoints_123 hc60 hc120
  have ⟨he4, he5⟩ := Qred_endpoints_45 hc60 hc120
  have h60_in : (60 : ℝ) ∈ Set.Icc (c / 2) (min c (180 - c)) :=
    ⟨by linarith only [hc120], le_min (le_of_lt hc60) (by linarith only [hc120])⟩
  by_cases ha60 : a ≤ 60
  · have ht_0 : t = 0 := by rw [ht_eq]; simp only [not_lt.mpr ha60, ↓reduceIte]
    rw [ht_0] at hconc ⊢
    have hsub := hconc.subset (Set.Icc_subset_Icc le_rfl h60_in.2) (convex_Icc _ _)
    exact concaveOn_ge_of_endpoints (f := fun x => Qred c (2 * sind (c / 2)) x 0) hsub ⟨ha_ge_c2, ha60⟩ he1 he2
  · push Not at ha60
    have ht_23 : t = 2 / 3 := by rw [ht_eq]; simp only [ha60, ↓reduceIte]
    rw [ht_23] at hconc ⊢
    have hsub := hconc.subset (Set.Icc_subset_Icc h60_in.1 le_rfl) (convex_Icc _ _)
    apply concaveOn_ge_of_endpoints (f := fun x => Qred c (2 * sind (c / 2)) x (2 / 3)) hsub ⟨le_of_lt ha60, ha_le_min⟩ he3
    by_cases hc90 : c ≤ 90
    · rw [min_eq_left (by linarith only [hc90])]; exact he4 hc90
    · push Not at hc90; rw [min_eq_right (by linarith only [hc90])]; exact he5 (le_of_lt hc90)

/-! ### Main Theorem: Lemma 9.1 (`quad`, `(eq:Q2)`) -/

private lemma cosd_72_lt : cosd 72 < 0.31 := by
  have h1 := (deg_bounds (t := 72) (by norm_num)).1
  have h2 := (cos_sin_taylor_alternating 3).1 (72 * 3.14159 / 180) (by norm_num)
  have hm := cos_antitone_Icc (by norm_num) (by linarith [deg_le_pi_div_two (t := 72) (by norm_num), Real.pi_pos]) (le_of_lt h1)
  have hval : cosTaylor 6 (72 * 3.14159 / 180) < 0.31 := by norm_num [cosTaylor, Nat.factorial]
  unfold cosd; linarith

set_option maxHeartbeats 800000 in
/-- Lemma 9.1 (`quad`, `(eq:Q2)`): for two triangles `ABD` (sides `u, v, d`) and `BCD` (sides `r, s, d`)
sharing Delaunay edge `BD` (`a + c ≤ 180`), with all sides `≥ 1` and both circumradii `< 1`,
`100 * (B_{ABD} - 1 + B_{BCD} - 1) ≥ (5/3)(c - 60) + t(φ + β - 120) + p_{AB} - H(u^2) + p_{BC} + p_{CD}`. -/
theorem quad_bound {u v r s d : ℝ}
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (hd1 : 1 ≤ d)
    (hu2 : u < 2) (hv2 : v < 2) (hr2 : r < 2) (hs2 : s < 2) (hd2 : d < 2)
    (hh1 : 0 < heronExpr (u ^ 2) (v ^ 2) (d ^ 2))
    (hh2 : 0 < heronExpr (r ^ 2) (s ^ 2) (d ^ 2))
    (hR1 : u ^ 2 * v ^ 2 * d ^ 2 < heronExpr (u ^ 2) (v ^ 2) (d ^ 2))
    (_hR2 : r ^ 2 * s ^ 2 * d ^ 2 < heronExpr (r ^ 2) (s ^ 2) (d ^ 2))
    (hψ30 : 30 < angTri (u ^ 2) (v ^ 2) (d ^ 2))
    (hφ30 : 30 < angTri (v ^ 2) (d ^ 2) (u ^ 2))
    (ha30 : 30 < angTri (d ^ 2) (u ^ 2) (v ^ 2))
    (hδ30 : 30 < angTri (r ^ 2) (s ^ 2) (d ^ 2))
    (hβ30 : 30 < angTri (s ^ 2) (d ^ 2) (r ^ 2))
    (hc30 : 30 < angTri (d ^ 2) (r ^ 2) (s ^ 2))
    (hdel : angTri (d ^ 2) (u ^ 2) (v ^ 2) + angTri (d ^ 2) (r ^ 2) (s ^ 2) ≤ 180) :
    let ψ := angTri (u ^ 2) (v ^ 2) (d ^ 2)
    let φ := angTri (v ^ 2) (d ^ 2) (u ^ 2)
    let a := angTri (d ^ 2) (u ^ 2) (v ^ 2)
    let δ := angTri (r ^ 2) (s ^ 2) (d ^ 2)
    let β := angTri (s ^ 2) (d ^ 2) (r ^ 2)
    let c := angTri (d ^ 2) (r ^ 2) (s ^ 2)
    let t : ℝ := if 60 < min a c then 2 / 3 else 0
    (5 / 3 : ℝ) * (c - 60) + t * (φ + β - 120) +
      pFun (u ^ 2) ψ - Hfun (u ^ 2) + pFun (r ^ 2) δ + pFun (s ^ 2) β ≤
      100 * (Btri (u ^ 2) (v ^ 2) (d ^ 2) - 1 + (Btri (r ^ 2) (s ^ 2) (d ^ 2) - 1)) := by
  dsimp only
  set ψ := angTri (u ^ 2) (v ^ 2) (d ^ 2)
  set φ := angTri (v ^ 2) (d ^ 2) (u ^ 2)
  set a := angTri (d ^ 2) (u ^ 2) (v ^ 2)
  set δ := angTri (r ^ 2) (s ^ 2) (d ^ 2)
  set β := angTri (s ^ 2) (d ^ 2) (r ^ 2)
  set c := angTri (d ^ 2) (r ^ 2) (s ^ 2)
  set t : ℝ := if 60 < min a c then 2 / 3 else 0
  have hu2_1 : 1 ≤ u ^ 2 := by nlinarith
  have hv2_1 : 1 ≤ v ^ 2 := by nlinarith
  have hr2_1 : 1 ≤ r ^ 2 := by nlinarith
  have hs2_1 : 1 ≤ s ^ 2 := by nlinarith
  have hd2_1 : 1 ≤ d ^ 2 := by nlinarith
  have hu2_4 : u ^ 2 < 4 := by nlinarith
  have hv2_4 : v ^ 2 < 4 := by nlinarith
  have hr2_4 : r ^ 2 < 4 := by nlinarith
  have hs2_4 : s ^ 2 < 4 := by nlinarith
  have hd2_4 : d ^ 2 < 4 := by nlinarith
  have hsum1 := angTri_sum_eq_180 (by positivity) (by positivity) (by positivity) hh1
  have hsum2 := angTri_sum_eq_180 (by positivity) (by positivity) (by positivity) hh2
  have ha120 : a < 120 := by linarith
  have hc120 : c < 120 := by linarith
  have hHu0 : 0 ≤ Hfun (u ^ 2) := Hfun_nonneg hu2_1
  -- Case 1: c ≤ 60
  by_cases hc60 : c ≤ 60
  · have ht0 : t = 0 := by dsimp only [t]; simp only [show ¬(60 < min a c) by intro h; linarith [lt_of_lt_of_le h (min_le_right a c)], ↓reduceIte]
    have hfb2 := facebound_abstract (a₀ := 0) (a₁ := 0) (a₂ := 0) hr2_1 hs2_1 hd2_1 hr2_4 hs2_4 hd2_4 hh2
      hδ30 hβ30 hc30 (by norm_num) (by norm_num) (by norm_num)
    dsimp only at hfb2
    have hHr0 := Hfun_nonneg hr2_1; have hHs0 := Hfun_nonneg hs2_1; have hHd0 := Hfun_nonneg hd2_1
    have hp_d : 0 ≤ pFun (d ^ 2) c := by unfold pFun; simp only [not_lt.mpr (by linarith only [hc60] : c ≤ 90), ↓reduceIte]; exact gPlus_nonneg _
    norm_num at hfb2
    have h1 := single_p_le_100_ex hu2_1 hv2_1 hd2_1 hu2_4 hv2_4 hd2_4 hh1 hψ30 hφ30 ha30 hR1
    rw [ht0]; linarith only [hfb2, h1, hHr0, hHs0, hHd0, hp_d, hHu0, hc60]
  · push Not at hc60
    -- Case 2: c > 60 and c ≤ a
    by_cases hca : c ≤ a
    · have ht23 : t = 2 / 3 := by dsimp only [t]; simp only [lt_min (by linarith only [hc60, hca] : 60 < a) hc60, ↓reduceIte]
      have hc90 : c ≤ 90 := by linarith only [hca, hdel]
      have hQ4_2 := eq_Q4_bound hr2_1 hs2_1 hh2 (le_of_lt hc60) (le_of_lt hc120)
        (le_of_lt hδ30) (le_of_lt hβ30) (by norm_num : (0 : ℝ) ≤ 2 / 3) le_rfl
      have hQ4_1 := eq_Q4_bound hu2_1 hv2_1 hh1 (by linarith only [hc60, hca]) (le_of_lt ha120)
        (le_of_lt hψ30) (le_of_lt hφ30) (by norm_num : (0 : ℝ) ≤ 2 / 3) le_rfl
      dsimp only at hQ4_1 hQ4_2
      have hp_v : 0 ≤ pFun (v ^ 2) φ := by
        unfold pFun; simp only [not_lt.mpr (by linarith only [hsum1, hψ30, hc60, hca] : φ ≤ 90), ↓reduceIte]; exact gPlus_nonneg _
      have hsin_ge : sind c ≤ sind a := by
        by_cases ha90 : a ≤ 90
        · unfold sind; exact sin_monotone_Icc (a := deg c) (b := deg a) (by unfold deg; nlinarith only [Real.pi_pos, hc60])
            (deg_le_pi_div_two ha90) (by unfold deg; nlinarith only [Real.pi_pos, hca])
        · push Not at ha90; rw [← sind_180_sub a]; unfold sind
          exact sin_monotone_Icc (a := deg c) (b := deg (180 - a)) (by unfold deg; nlinarith only [Real.pi_pos, hc60])
            (deg_le_pi_div_two (by linarith only [ha90])) (by unfold deg; nlinarith only [Real.pi_pos, hdel])
      have h200 := two_hundred_b_sin_ge (le_of_lt hc60) hc90
      rw [ht23]; nlinarith only [bConst_pos, hQ4_1, hQ4_2, hp_v, hsin_ge, h200, hHu0, hca, hc60]
    · -- Case 3: c > 60 and a < c (so a ≤ min c (180 - c) ≤ 90)
      push Not at hca
      have ha_le_min : a ≤ min c (180 - c) := le_min (le_of_lt hca) (by linarith)
      have ha90 : a ≤ 90 := by linarith
      have ht_eq : t = if 60 < a then 2 / 3 else 0 := by
        dsimp only [t]
        by_cases ha60 : 60 < a
        · simp only [lt_min ha60 hc60, ha60, ↓reduceIte]
        · simp only [show ¬(60 < min a c) from fun h => ha60 (lt_of_lt_of_le h (min_le_left _ _)), ha60, ↓reduceIte]
      have ht0 : 0 ≤ t := by rw [ht_eq]; split_ifs <;> norm_num
      have ht23 : t ≤ 2 / 3 := by rw [ht_eq]; split_ifs <;> norm_num
      -- d ≥ d₀ = 2 sind(c/2) and a ≥ c/2!
      have hd_ge_d0 : 2 * sind (c / 2) ≤ d := by
        have hcos := cosd_angTri (x := d ^ 2) (y := r ^ 2) (z := s ^ 2) (by positivity) (by positivity)
          (by rw [heronExpr_cyc]; exact le_of_lt hh2)
        have hrt : Real.sqrt (r ^ 2 * s ^ 2) = r * s := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
        rw [hrt] at hcos
        have hcos_half : cosd c = 1 - 2 * (sind (c / 2)) ^ 2 := by
          unfold cosd sind deg; rw [show c * Real.pi / 180 = 2 * (c / 2 * Real.pi / 180) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (c / 2 * Real.pi / 180)]
        have hd_id : d ^ 2 = (r - s) ^ 2 + 4 * (r * s) * (sind (c / 2)) ^ 2 := by
          have h1 : r ^ 2 + s ^ 2 - d ^ 2 = 2 * (r * s) * cosd c := by
            change cosd c = (r ^ 2 + s ^ 2 - d ^ 2) / (2 * (r * s)) at hcos
            have := (eq_div_iff (by positivity : 2 * (r * s) ≠ 0)).mp hcos; linarith
          rw [hcos_half] at h1; nlinarith only [h1]
        have hsq : (2 * sind (c / 2)) ^ 2 ≤ d ^ 2 := by
          have hrs1 : 1 ≤ r * s := by nlinarith only [hr1, hs1]
          nlinarith only [hd_id, hrs1, sq_nonneg (r - s), sq_nonneg (sind (c / 2))]
        have hs0 : 0 ≤ 2 * sind (c / 2) := by
          unfold sind deg
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := c / 2 * Real.pi / 180)
            (by nlinarith only [Real.pi_pos, hc60]) (by nlinarith only [Real.pi_pos, hc120])
          linarith only [hnn]
        nlinarith only [hsq, hs0, hd1]
      have ha_ge_c2 : c / 2 ≤ a := by
        -- From R1 < 1: sind a = √(heron1) / (2 u v) > d / 2 ≥ sind (c/2), and both c/2, a ≤ 90!
        have hs_gt : d / 2 < sind a := by
          have hs := sind_angTri (x := d ^ 2) (y := u ^ 2) (z := v ^ 2) (by positivity) (by positivity)
            (by rw [heronExpr_cyc]; exact le_of_lt hh1)
          rw [show heronExpr (d ^ 2) (u ^ 2) (v ^ 2) = heronExpr (u ^ 2) (v ^ 2) (d ^ 2) by unfold heronExpr; ring] at hs
          change sind a = _ at hs; rw [hs]
          have hrt_gt := Real.sqrt_lt_sqrt (by positivity) hR1
          have h1 : Real.sqrt (u ^ 2 * v ^ 2 * d ^ 2) = d * Real.sqrt (u ^ 2 * v ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith only [hd1])]; ring
          rw [h1] at hrt_gt
          rw [div_lt_div_iff₀ (by norm_num) (by positivity : 0 < 2 * Real.sqrt (u ^ 2 * v ^ 2))]
          linarith only [hrt_gt]
        by_contra hlt; push Not at hlt
        have hm : sind a ≤ sind (c / 2) := by
          unfold sind; exact sin_monotone_Icc (a := deg a) (b := deg (c / 2))
            (by unfold deg; nlinarith only [Real.pi_pos, ha30])
            (deg_le_pi_div_two (by linarith only [hc120])) (by unfold deg; nlinarith only [Real.pi_pos, hlt])
        linarith only [hs_gt, hm, hd_ge_d0]
      -- Apply eq_Q4_bound to BCD:
      have hQ4 := eq_Q4_bound hr2_1 hs2_1 hh2 (le_of_lt hc60) (le_of_lt hc120)
        (le_of_lt hδ30) (le_of_lt hβ30) ht0 ht23
      dsimp only at hQ4
      -- Express B_{ABD} = bConst * u * v * sind a and φ = 180 - a - ψ:
      have hB1 : Btri (u ^ 2) (v ^ 2) (d ^ 2) = bConst * (u * v) * sind a := by
        rw [Btri_eq_bConst_mul_sind (by positivity) (by positivity) (le_of_lt hh1),
          show Real.sqrt (u ^ 2 * v ^ 2) = u * v by rw [← mul_pow, Real.sqrt_sq (by positivity)]]
      -- Reduce to (eq:Q5): 100 b (sin c + u v sin a) - 200 - (5/3)(c - 60) + t(a + ψ + c/2 - 150) ≥ P_{AB}!
      set Pab := max 0 (pFun (u ^ 2) ψ - Hfun (u ^ 2))
      suffices hQ5 : Pab ≤ 100 * bConst * (sind c + u * v * sind a) - 200 - (5 / 3) * (c - 60) +
          t * (a + ψ + c / 2 - 150) by
        have hP1 : pFun (u ^ 2) ψ - Hfun (u ^ 2) ≤ Pab := le_max_right _ _
        have hφ_eq : φ = 180 - a - ψ := by linarith
        have hcomb : t * (φ + β - 120) = t * (β - 60) + t * (c - 60) / 2 - t * (a + ψ + c / 2 - 150) := by
          rw [hφ_eq]; ring
        rw [hB1]
        linarith
      -- Check if 72 ≤ a and Pab > 0 (direct proof of eq:Q5, lines 2613–2623):
      by_cases h72P : 72 ≤ a ∧ 0 < pFun (u ^ 2) ψ - Hfun (u ^ 2)
      · rcases h72P with ⟨ha72, hP_pos⟩
        have hP_eq : Pab = pFun (u ^ 2) ψ - Hfun (u ^ 2) := max_eq_right (le_of_lt hP_pos)
        have ⟨hρ0, hρ1, hu_rt, _, _⟩ := eq_Q6_bounds hu1 (le_of_lt hψ30) (by linarith) hP_pos
        have ht23' : t = 2 / 3 := by rw [ht_eq]; simp only [show (60 : ℝ) < a by linarith, ↓reduceIte]
        have hc72 : 72 ≤ c := by linarith
        have hc108 : c ≤ 108 := by linarith
        -- ψ > 49 (since u > 1.527 ⇒ sind ψ > u/2 > 0.7635 > 0.7548 > sind 49!):
        have hψ49 : 49 < ψ := by
          have hs := sind_angTri (x := u ^ 2) (y := v ^ 2) (z := d ^ 2) (by positivity) (by positivity) (le_of_lt hh1)
          change sind ψ = _ at hs
          have hsinψ_gt : u / 2 < sind ψ := by
            rw [hs]
            have hrt_gt := Real.sqrt_lt_sqrt (by positivity) hR1
            have h1 : Real.sqrt (u ^ 2 * v ^ 2 * d ^ 2) = u * Real.sqrt (v ^ 2 * d ^ 2) := by
              rw [mul_assoc, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq (by linarith)]
            rw [h1] at hrt_gt
            rw [div_lt_div_iff₀ (by norm_num) (by positivity : 0 < 2 * Real.sqrt (v ^ 2 * d ^ 2))]
            linarith
          have hu_gt : (1.527 : ℝ) < u := by
            have := sqrt_gt_of_sq_lt (a := 1.527) (x := (7 + 2 * ((pFun (u ^ 2) ψ - Hfun (u ^ 2)) / 30)) / 3)
              (by norm_num) (by linarith)
            linarith
          have hgt : sind 49 < sind ψ := by linarith [sind_49_lt]
          by_contra hle; push Not at hle
          have hm : sind ψ ≤ sind 49 := by
            unfold sind; exact sin_monotone_Icc (a := deg ψ) (b := deg 49)
              (by unfold deg; nlinarith only [Real.pi_pos, hψ30])
              (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith only [Real.pi_pos, hle])
          linarith only [hgt, hm]
        -- 100 b u v sin a - Pab ≥ 109.8 u - 30 ρ > 160!
        have h160 : (160 : ℝ) < 100 * bConst * (u * v * sind a) - Pab := by
          have hsa : (0.951 : ℝ) < sind a := by
            have h1 : sind 72 ≤ sind a := by
              unfold sind; exact sin_monotone_Icc (a := deg 72) (b := deg a)
                (by unfold deg; nlinarith only [Real.pi_pos])
                (deg_le_pi_div_two ha90) (by unfold deg; nlinarith only [Real.pi_pos, ha72])
            linarith only [h1, sind_72_gt]
          have h109 : 109.8 * u ≤ 100 * bConst * (u * v * sind a) := by
            have hb := bConst_bounds.1
            have h1 : 109.8 ≤ 100 * bConst * sind a := by nlinarith only [hb, hsa]
            have huv : u ≤ u * v := by nlinarith only [hu1, hv1]
            nlinarith only [h1, huv, hu1]
          set ρ := (pFun (u ^ 2) ψ - Hfun (u ^ 2)) / 30
          -- 109.8 √((7 + 2 ρ)/3) - 30 ρ > 160 ⇔ 109.8^2 (7 + 2 ρ)/3 > (160 + 30 ρ)^2!
          have hsq : (160 + 30 * ρ) ^ 2 < (109.8 * Real.sqrt ((7 + 2 * ρ) / 3)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith only [hρ0])]; nlinarith only [hρ0, hρ1]
          have hlin : 160 + 30 * ρ < 109.8 * Real.sqrt ((7 + 2 * ρ) / 3) := by
            nlinarith only [hsq, hρ0, Real.sqrt_nonneg ((7 + 2 * ρ) / 3)]
          rw [hP_eq]; dsimp only [ρ] at hlin hu_rt
          nlinarith only [h109, hlin, hu_rt]
        -- Right side needed: 200 + (5/3)(c - 60) - 100 b sin c - (2/3)(72 + 49 + c/2 - 150) ≤ its value at c = 108 < 154!
        have h154 : 200 + (5 / 3) * (c - 60) - 100 * bConst * sind c - (2 / 3) * (72 + 49 + c / 2 - 150) < 154 := by
          -- Derivative w.r.t. c is 4/3 - 100 b (π/180) cos c: on [72, 108], cos c ≤ cos 72 < 0.31 < 1.33 / 2.02, so strictly increasing!
          have hmono : MonotoneOn (fun x => (4 / 3) * x - 100 * bConst * sind x) (Set.Icc 72 108) := by
            have hd : ∀ x, HasDerivAt (fun y => (4 / 3) * y - 100 * bConst * sind y)
                (4 / 3 - 100 * bConst * (Real.pi / 180) * cosd x) x := by
              intro x; convert ((hasDerivAt_id' x).const_mul (4 / 3)).sub ((hasDerivAt_sind x).const_mul (100 * bConst)) using 1; ring
            apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 72 108)
              (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
            intro x hx; rw [interior_Icc] at hx
            have hc72 : cosd x ≤ cosd 72 := by
              unfold cosd; exact cos_antitone_Icc (a := deg 72) (b := deg x) (deg_nonneg (t := 72) (by norm_num))
                (by unfold deg; nlinarith only [Real.pi_pos, hx.2]) (by unfold deg; nlinarith only [Real.pi_pos, hx.1])
            have hc72_lt := cosd_72_lt
            have hcoef : 100 * bConst * (Real.pi / 180) < 2.02 := by
              have hb := bConst_bounds.2; have hpi := pi_lt_314160
              nlinarith only [hb, hpi, bConst_pos, Real.pi_pos]
            have hprod : 100 * bConst * (Real.pi / 180) * cosd x ≤ 2.02 * 0.31 := by
              have hnn : 0 ≤ 100 * bConst * (Real.pi / 180) := by have := bConst_pos; have := Real.pi_pos; positivity
              by_cases hc0 : 0 ≤ cosd x
              · nlinarith only [hcoef, hc72, hc72_lt, hc0, hnn]
              · nlinarith only [hnn, hc0]
            linarith only [hprod]
          have hle108 := hmono ⟨hc72, hc108⟩ ⟨by norm_num, le_rfl⟩ hc108
          dsimp only at hle108
          have hs108 := sind_108_gt; have hb := bConst_bounds.1
          nlinarith only [hle108, hs108, hb]
        rw [ht23']; linarith
      · -- Remaining case: either Pab = 0 or a < 72 (apply eq_Q7_bound), reducing (eq:Q5) to Qred c d a t ≥ 0!
        have hQ5_red : Pab ≤ 100 * bConst * sind a * (u * v - mFun d a) + t * (ψ - arcsind (sind a / d)) := by
          by_cases hP_pos : 0 < pFun (u ^ 2) ψ - Hfun (u ^ 2)
          · have ha72 : a ≤ 72 := by by_contra hgt; push Not at hgt; exact h72P ⟨le_of_lt hgt, hP_pos⟩
            have hP_eq : Pab = pFun (u ^ 2) ψ - Hfun (u ^ 2) := max_eq_right (le_of_lt hP_pos)
            rw [hP_eq]
            exact eq_Q7_bound hu1 hv1 hd1 hh1 hR1 (le_of_lt ha30) ha72 hψ30 hφ30 ht_eq hP_pos
          · have hP0 : Pab = 0 := max_eq_left (not_lt.mp hP_pos)
            rw [hP0]
            have hcos_law : d ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * cosd a := by
              have hcos := cosd_angTri (x := d ^ 2) (y := u ^ 2) (z := v ^ 2) (by positivity) (by positivity)
                (by rw [heronExpr_cyc]; exact le_of_lt hh1)
              have hrt : Real.sqrt (u ^ 2 * v ^ 2) = u * v := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
              rw [hrt] at hcos; change cosd a = _ at hcos
              have := (eq_div_iff (by positivity : 2 * (u * v) ≠ 0)).mp hcos; linarith
            have ⟨_, hm_le, _⟩ := eq_Q3_identity hu1 hv1 (by linarith) (by linarith) ha90 hcos_law
            have hsin_ratio : sind ψ / u = sind a / d := by
              have hs1 := sind_angTri (x := u ^ 2) (y := v ^ 2) (z := d ^ 2) (by positivity) (by positivity) (le_of_lt hh1)
              have hs2 := sind_angTri (x := d ^ 2) (y := u ^ 2) (z := v ^ 2) (by positivity) (by positivity)
                (by rw [heronExpr_cyc]; exact le_of_lt hh1)
              rw [show heronExpr (d ^ 2) (u ^ 2) (v ^ 2) = heronExpr (u ^ 2) (v ^ 2) (d ^ 2) by unfold heronExpr; ring] at hs2
              have hrt1 : Real.sqrt (v ^ 2 * d ^ 2) = v * d := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
              have hrt2 : Real.sqrt (u ^ 2 * v ^ 2) = u * v := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
              rw [hrt1] at hs1; rw [hrt2] at hs2
              change sind ψ = _ at hs1; change sind a = _ at hs2
              rw [hs1, hs2]; field_simp [(by linarith : u ≠ 0), (by linarith : v ≠ 0), (by linarith : d ≠ 0)]
            have hψ_ge : arcsind (sind a / d) ≤ ψ := by
              rw [← hsin_ratio]
              by_cases hψ90 : ψ ≤ 90
              · have hψ_arc : ψ = arcsind (sind ψ) := by
                  unfold arcsind sind deg
                  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos, hψ30]) (by nlinarith only [Real.pi_pos, hψ90])]
                  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
                conv_rhs => rw [hψ_arc]
                unfold arcsind
                apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
                have hs0 : 0 ≤ sind ψ := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hψ30]) (by nlinarith only [Real.pi_pos, hψ90])
                have harc := Real.arcsin_le_arcsin (div_le_self hs0 hu1); linarith only [harc]
              · have hle90 : arcsind (sind ψ / u) ≤ 90 := by
                  unfold arcsind; have hpi2 := Real.arcsin_le_pi_div_two (sind ψ / u)
                  rw [div_le_iff₀ Real.pi_pos]; linarith only [hpi2]
                linarith only [hle90, hψ90]
            have hsa0 : 0 ≤ sind a := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, ha30]) (by nlinarith only [Real.pi_pos, ha90])
            have h1 : 0 ≤ 100 * bConst * sind a * (u * v - mFun d a) := by
              have hb := bConst_pos; have hba : 0 ≤ 100 * bConst * sind a := by nlinarith only [hb, hsa0]
              nlinarith only [hba, hm_le]
            have h2 : 0 ≤ t * (ψ - arcsind (sind a / d)) := mul_nonneg ht0 (by linarith only [hψ_ge])
            linarith only [h1, h2]
        -- Now prove 0 ≤ Qred c d a t using Qred_ge_zero!
        have hQ_ge0 : 0 ≤ Qred c d a t :=
          Qred_ge_zero hc60 (le_of_lt hc120) ha_ge_c2 ha_le_min ht_eq hd_ge_d0
        unfold Qred at hQ_ge0
        linarith only [hQ5_red, hQ_ge0]

end Conjectures.ArxivProblems.TriangularMinusOneAux
