import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Conjectures.ArxivProblems.TriangularMinusOne.CentralArea

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Lemma 9.1 (`quad`, `(eq:Q2)`) for the Erdős–Oler conjecture proof:
quadrilateral area and edge-correction bound across a shared Delaunay diagonal,
following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real

/-! ### Preliminary helpers for Lemma 9.1 -/

/-- Every triangle with sides `≥ 1` and all angles `> 30°` has normalized area `B ≥ 1`. -/
lemma Btri_ge_one {x y z : ℝ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hh : 0 < heronExpr x y z)
    (hα30 : 30 < angTri x y z) (hβ30 : 30 < angTri y z x) (hγ30 : 30 < angTri z x y) :
    1 ≤ Btri x y z := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hsin_ge : ∀ θ : ℝ, 60 ≤ θ → θ ≤ 120 → Real.sqrt 3 / 2 ≤ sind θ := by
    intro θ h60 h120
    have h60s : sind 60 = Real.sqrt 3 / 2 := by
      unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
    by_cases h90 : θ ≤ 90
    · rw [← h60s]; unfold sind
      exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
        (deg_le_pi_div_two h90) (by unfold deg; nlinarith [Real.pi_pos])
    · push Not at h90; rw [← sind_180_sub θ, ← h60s]; unfold sind
      exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
        (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
  have haux : ∀ u v w : ℝ, 1 ≤ u → 1 ≤ v → 0 < heronExpr u v w →
      60 ≤ angTri w u v → angTri w u v ≤ 120 → 1 ≤ Btri u v w := by
    intro u v w hu1 hv1 hhw hg60 hg120
    rw [Btri_eq_bConst_mul_sind (by linarith) (by linarith) (le_of_lt hhw)]
    have hrt1 : 1 ≤ Real.sqrt (u * v) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hs := hsin_ge (angTri w u v) hg60 hg120
    have hb3 : bConst * (Real.sqrt 3 / 2) = 1 := by
      unfold bConst; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    have h1 : Real.sqrt 3 / 2 ≤ Real.sqrt (u * v) * sind (angTri w u v) := by nlinarith [Real.sqrt_nonneg 3]
    nlinarith [bConst_pos]
  by_cases h1 : 60 ≤ angTri z x y
  · exact haux x y z hx1 hy1 hh h1 (by linarith)
  · by_cases h2 : 60 ≤ angTri y z x
    · rw [Btri_cyc x y z, Btri_cyc y z x]
      exact haux z x y hz1 hx1 (by rw [heronExpr_cyc]; exact hh) h2 (by linarith)
    · rw [Btri_cyc x y z]
      exact haux y z x hy1 hz1 (by rw [← heronExpr_cyc]; exact hh) (by linarith) (by linarith)

/-- `200 * (bConst * sind c - 1) ≥ c - 60` on `[60, 90]`. -/
lemma two_hundred_b_sin_ge {c : ℝ} (hc60 : 60 ≤ c) (hc90 : c ≤ 90) :
    c - 60 ≤ 200 * (bConst * sind c - 1) := by
  have hconc : ConcaveOn ℝ (Set.Icc (60 : ℝ) 90) (fun t => 200 * (bConst * sind t - 1) - (t - 60)) := by
    have hd : ∀ t, HasDerivAt (fun u => 200 * (bConst * sind u - 1) - (u - 60))
        (200 * bConst * (Real.pi / 180) * cosd t - 1) t := by
      intro t
      have h1 := (((hasDerivAt_sind t).const_mul bConst).sub (hasDerivAt_const t 1)).const_mul 200
      have h2 := (hasDerivAt_id' t).sub (hasDerivAt_const t 60)
      convert h1.sub h2 using 1; ring
    apply concaveOn_of_hasDerivWithinAt_anti (convex_Icc 60 90)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro a ha b hb hab; rw [interior_Icc] at ha hb
    have hc := cos_antitone_Icc (a := deg a) (b := deg b) (deg_nonneg (by linarith [ha.1]))
      (by unfold deg; nlinarith [Real.pi_pos, hb.2]) (by unfold deg; nlinarith [Real.pi_pos])
    dsimp only; unfold cosd
    have hpos : 0 < 200 * bConst * (Real.pi / 180) := by
      have := bConst_pos; have := Real.pi_pos; positivity
    nlinarith only [hc, hpos]
  have h60 : 0 ≤ 200 * (bConst * sind 60 - 1) - (60 - 60) := by
    have hs : sind 60 = Real.sqrt 3 / 2 := by
      unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
    rw [hs]; unfold bConst; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]; norm_num
  have h90 : 0 ≤ 200 * (bConst * sind 90 - 1) - (90 - 60) := by
    have hs : sind 90 = 1 := by
      unfold sind deg; rw [show (90 : ℝ) * Real.pi / 180 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hs]; linarith [bConst_bounds.1]
  linarith [concaveOn_ge_of_endpoints hconc ⟨hc60, hc90⟩ h60 h90]

/-- Single-triangle bound used for `c ≤ 60`: `p(u^2, ψ) ≤ 100 * (B_{ABD} - 1)` when `R < 1`
(expressed algebraically as `u2 * v2 * d2 < heronExpr u2 v2 d2`). -/
lemma single_p_le_100_ex {u2 v2 d2 : ℝ}
    (hu1 : 1 ≤ u2) (hv1 : 1 ≤ v2) (hd1 : 1 ≤ d2)
    (hu4 : u2 < 4) (hv4 : v2 < 4) (hd4 : d2 < 4)
    (hh : 0 < heronExpr u2 v2 d2)
    (hψ30 : 30 < angTri u2 v2 d2) (hφ30 : 30 < angTri v2 d2 u2) (ha30 : 30 < angTri d2 u2 v2)
    (hR : u2 * v2 * d2 < heronExpr u2 v2 d2) :
    pFun u2 (angTri u2 v2 d2) ≤ 100 * (Btri u2 v2 d2 - 1) := by
  set ψ := angTri u2 v2 d2
  set φ := angTri v2 d2 u2
  set a := angTri d2 u2 v2
  have hsum := angTri_sum_eq_180 (by linarith) (by linarith) (by linarith) hh
  have hB1 := Btri_ge_one hu1 hv1 hd1 hh hψ30 hφ30 ha30
  by_cases hp0 : pFun u2 ψ ≤ 0
  · linarith
  · push Not at hp0
    have hψ90 : ψ ≤ 90 := by
      by_contra hgt; push Not at hgt
      unfold pFun at hp0; simp only [hgt, ↓reduceIte] at hp0
      linarith [gPlus_nonneg (ψ - 90)]
    have hu2_gt2 : 2 < u2 := by
      by_contra hle; push Not at hle
      have := pFun_eq_zero_of_le_two hle hψ90; linarith
    by_cases hnonobt : φ ≤ 90 ∧ a ≤ 90
    · have hfb := facebound_abstract (a₀ := 0) (a₁ := 0) (a₂ := 0) hu1 hv1 hd1 hu4 hv4 hd4 hh
        hψ30 hφ30 ha30 (by norm_num) (by norm_num) (by norm_num)
      dsimp only at hfb
      have hH1 := Hfun_nonneg hu1; have hH2 := Hfun_nonneg hv1; have hH3 := Hfun_nonneg hd1
      have hp2 : 0 ≤ pFun v2 φ := by unfold pFun; simp only [not_lt.mpr hnonobt.1, ↓reduceIte]; exact gPlus_nonneg _
      have hp3 : 0 ≤ pFun d2 a := by unfold pFun; simp only [not_lt.mpr hnonobt.2, ↓reduceIte]; exact gPlus_nonneg _
      norm_num at hfb
      dsimp only [ψ, φ, a] at *
      linarith
    · -- Obtuse at φ or a; from R < 1 and u2 > 2 we get sind ψ > √2/2 so ψ > 45°, obtuse angle < 105°!
      have hψ45 : 45 < ψ := by
        have hsinψ := sind_angTri (x := u2) (y := v2) (z := d2) (by linarith) (by linarith) (le_of_lt hh)
        have hgt : Real.sqrt 2 / 2 < sind ψ := by
          rw [hsinψ]
          have hrt_gt : Real.sqrt (u2 * v2 * d2) < Real.sqrt (heronExpr u2 v2 d2) :=
            Real.sqrt_lt_sqrt (by positivity) hR
          have hmul : Real.sqrt (u2 * v2 * d2) = Real.sqrt u2 * Real.sqrt (v2 * d2) := by
            rw [mul_assoc, Real.sqrt_mul (by linarith)]
          have hden : 0 < 2 * Real.sqrt (v2 * d2) := by positivity
          have h1 : Real.sqrt u2 / 2 < Real.sqrt (heronExpr u2 v2 d2) / (2 * Real.sqrt (v2 * d2)) := by
            rw [div_lt_div_iff₀ (by norm_num) hden]
            rw [hmul] at hrt_gt; linarith
          have h2 : Real.sqrt 2 < Real.sqrt u2 := Real.sqrt_lt_sqrt (by norm_num) hu2_gt2
          linarith
        by_contra hle; push Not at hle
        have hm : sind ψ ≤ sind 45 := by
          unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (angTri_bounds u2 v2 d2).1, Real.pi_pos])
            (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
        have h45s : sind 45 = Real.sqrt 2 / 2 := by
          unfold sind deg; rw [show (45 : ℝ) * Real.pi / 180 = Real.pi / 4 by ring, Real.sin_pi_div_four]
        linarith
      have hs105 : (0.96 : ℝ) < sind 105 := by
        rw [show (105 : ℝ) = 180 - 75 by norm_num, sind_180_sub]
        unfold sind deg
        rw [show (75 : ℝ) * Real.pi / 180 = Real.pi / 4 + Real.pi / 6 by ring, Real.sin_add,
          Real.sin_pi_div_four, Real.cos_pi_div_six, Real.cos_pi_div_four, Real.sin_pi_div_six]
        have h2 := sqrt2_gt; have h3 := sqrt3_gt; nlinarith
      have hB_gt : (1.55 : ℝ) < Btri u2 v2 d2 := by
        have hobt_case : ∀ {s1 s2 s3 : ℝ}, 2 < s1 → 1 ≤ s2 → 0 < heronExpr s1 s2 s3 →
            90 < angTri s3 s1 s2 → angTri s3 s1 s2 < 105 → (1.55 : ℝ) < Btri s1 s2 s3 := by
          intro s1 s2 s3 hs1 hs2 hhs h90 h105
          rw [Btri_eq_bConst_mul_sind (by linarith) (by linarith) (le_of_lt hhs)]
          have hrt : Real.sqrt 2 < Real.sqrt (s1 * s2) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
          have hsin_ge : sind 105 ≤ sind (angTri s3 s1 s2) := by
            rw [← sind_180_sub 105, ← sind_180_sub (angTri s3 s1 s2)]; unfold sind
            exact sin_monotone_Icc (by unfold deg; nlinarith [Real.pi_pos])
              (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
          have hb := bConst_bounds.1; have h2 := sqrt2_gt
          have hprod : 1.1546 * 1.4142 * 0.96 < bConst * Real.sqrt (s1 * s2) * sind (angTri s3 s1 s2) := by
            have h1 : 1.1546 * 1.4142 < bConst * Real.sqrt (s1 * s2) := by nlinarith
            nlinarith
          linarith
        by_cases hφ90 : 90 < φ
        · have hB_eq : Btri u2 v2 d2 = Btri u2 d2 v2 := by
            unfold Btri heronExpr; congr 1; congr 1; ring
          rw [hB_eq]
          exact hobt_case hu2_gt2 hd1 (by unfold heronExpr at hh ⊢; linarith)
            (by rw [angTri_swap]; exact hφ90) (by rw [angTri_swap]; linarith)
        · have ha90 : 90 < a := by
            by_contra ha_le; exact hnonobt ⟨not_lt.mp hφ90, not_lt.mp ha_le⟩
          exact hobt_case hu2_gt2 hv1 hh ha90 (by linarith)
      have hp_le45 : pFun u2 ψ ≤ 45 := by
        have habs := abs_pFun_le (x := u2) (θ := ψ) (le_of_lt hψ30) (by linarith) (fun h => by linarith)
        have hm : min 1 (max 0 (u2 - 2)) ≤ 1 := min_le_left _ _
        linarith [le_abs_self (pFun u2 ψ)]
      linarith

/-- `m(d, a) = cosd a + √(d^2 - (sind a)^2)`. -/
noncomputable def mFun (d a : ℝ) : ℝ := cosd a + Real.sqrt (d ^ 2 - (sind a) ^ 2)

/-- `(eq:Q3)`: for a triangle with sides `u, v, d` and angle `a = ∠BAD` opposite `d` (`a ≤ 90°`),
`u * v ≥ mFun d a` and `u * v - mFun d a = (u^2 - 1)(v^2 - 1) / (u * v + mFun d a - 2 cosd a)`. -/
lemma eq_Q3_identity {u v d a : ℝ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (_hd : 0 < d)
    (ha0 : 0 ≤ a) (ha90 : a ≤ 90)
    (hcos_law : d ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * cosd a) :
    0 ≤ d ^ 2 - (sind a) ^ 2 ∧
    mFun d a ≤ u * v ∧
    u * v - mFun d a = (u ^ 2 - 1) * (v ^ 2 - 1) / (u * v + mFun d a - 2 * cosd a) := by
  have hpyth : (sind a) ^ 2 + (cosd a) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
  have hsq_id : (u * v - cosd a) ^ 2 = (d ^ 2 - (sind a) ^ 2) + (u ^ 2 - 1) * (v ^ 2 - 1) := by
    nlinarith [hcos_law, hpyth]
  have hc_le1 : cosd a ≤ 1 := Real.cos_le_one _
  have hc0 : 0 ≤ cosd a := by
    unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith, by have := Real.pi_pos; nlinarith⟩
  have huv_ge : 0 ≤ u * v - cosd a := by nlinarith
  have hd_ge_s : 0 ≤ d ^ 2 - (sind a) ^ 2 := by
    have hid : d ^ 2 - (sind a) ^ 2 =
        (u - v) ^ 2 + 2 * (u * v - 1) * (1 - cosd a) + (1 - cosd a) ^ 2 := by
      nlinarith [hcos_law, hpyth]
    rw [hid]
    have h1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
    have huv1 : 1 ≤ u * v := by nlinarith
    have h2 : 0 ≤ 2 * (u * v - 1) * (1 - cosd a) := by nlinarith
    have h3 : 0 ≤ (1 - cosd a) ^ 2 := sq_nonneg _
    linarith
  have hprod0 : 0 ≤ (u ^ 2 - 1) * (v ^ 2 - 1) := mul_nonneg (by nlinarith) (by nlinarith)
  have hrt_le : Real.sqrt (d ^ 2 - (sind a) ^ 2) ≤ u * v - cosd a := by
    rw [← Real.sqrt_sq huv_ge]; exact Real.sqrt_le_sqrt (by linarith)
  have hm_le : mFun d a ≤ u * v := by unfold mFun; linarith
  refine ⟨hd_ge_s, hm_le, ?_⟩
  by_cases hden0 : u * v + mFun d a - 2 * cosd a = 0
  · unfold mFun at hden0 ⊢
    rw [hden0, div_zero]
    linarith [Real.sqrt_nonneg (d ^ 2 - (sind a) ^ 2)]
  · unfold mFun at hden0 ⊢
    rw [eq_div_iff hden0]
    have hsq := Real.sq_sqrt hd_ge_s
    nlinarith [hsq_id, hsq]

/-! ### Edge correction `(eq:Q6)` and `(eq:Q7)` -/

/-- `(eq:Q6)`: if `P_{AB} = (p(u^2, ψ) - H(u^2))_+ > 0`, setting `ρ = P_{AB} / 30` gives
`0 < ρ ≤ 1`, `u ≥ √((7 + 2 ρ)/3) ≥ 1.527 + 0.204 ρ`, and `ψ ≤ 78 - 18 ρ`. -/
lemma eq_Q6_bounds {u ψ : ℝ} (hu1 : 1 ≤ u) (hψ30 : 30 ≤ ψ) (hψ120 : ψ ≤ 120)
    (hP_pos : 0 < pFun (u ^ 2) ψ - Hfun (u ^ 2)) :
    let P := pFun (u ^ 2) ψ - Hfun (u ^ 2)
    let ρ := P / 30
    0 < ρ ∧ ρ ≤ 1 ∧
    Real.sqrt ((7 + 2 * ρ) / 3) ≤ u ∧
    1.527 + 0.204 * ρ ≤ Real.sqrt ((7 + 2 * ρ) / 3) ∧
    ψ ≤ 78 - 18 * ρ := by
  dsimp only
  set P := pFun (u ^ 2) ψ - Hfun (u ^ 2)
  set ρ := P / 30
  have hψ90 : ψ ≤ 90 := by
    by_contra hgt; push Not at hgt
    have hp : pFun (u ^ 2) ψ ≤ 0 := by unfold pFun; simp only [hgt, ↓reduceIte]; linarith [gPlus_nonneg (ψ - 90)]
    have hH : 0 ≤ Hfun (u ^ 2) := Hfun_nonneg (by nlinarith)
    linarith
  have hu2_gt2 : 2 < u ^ 2 := by
    by_contra hle; push Not at hle
    have hp := pFun_eq_zero_of_le_two hle hψ90
    have hH : 0 ≤ Hfun (u ^ 2) := Hfun_nonneg (by nlinarith)
    linarith
  have hH15 : Hfun (u ^ 2) = 15 := Hfun_of_ge_two (le_of_lt hu2_gt2)
  have habs := abs_pFun_le (x := u ^ 2) (θ := ψ) hψ30 hψ120 (fun h => by linarith)
  have hp_le : pFun (u ^ 2) ψ ≤ 45 * min 1 (max 0 (u ^ 2 - 2)) :=
    le_trans (le_abs_self _) habs
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_le1 : ρ ≤ 1 := by
    have hm : min 1 (max 0 (u ^ 2 - 2)) ≤ 1 := min_le_left _ _
    dsimp only [ρ, P]; linarith
  have hu2_ge : (7 + 2 * ρ) / 3 ≤ u ^ 2 := by
    have hm : min 1 (max 0 (u ^ 2 - 2)) ≤ u ^ 2 - 2 := by
      rw [max_eq_right (by linarith)]; exact min_le_right _ _
    dsimp only [ρ, P] at *
    linarith
  have hu_ge_rt : Real.sqrt ((7 + 2 * ρ) / 3) ≤ u := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ u)]; exact Real.sqrt_le_sqrt hu2_ge
  have hrt_lin : 1.527 + 0.204 * ρ ≤ Real.sqrt ((7 + 2 * ρ) / 3) := by
    have hsq : (1.527 + 0.204 * ρ) ^ 2 ≤ (7 + 2 * ρ) / 3 := by nlinarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1.527 + 0.204 * ρ)]
    exact Real.sqrt_le_sqrt hsq
  have hψ_le : ψ ≤ 78 - 18 * ρ := by
    have hp_val : pFun (u ^ 2) ψ = 15 + 30 * ρ := by dsimp only [ρ, P]; linarith
    by_cases h60 : ψ ≤ 60
    · linarith
    · push Not at h60
      -- Now t = 90 - ψ ∈ [0, 30) and gPlus t ≥ 15 + 30 ρ > 15!
      set t := 90 - ψ
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht30 : t ≤ 30 := by dsimp only [t]; linarith
      have hgt_ge : 15 + 30 * ρ ≤ gPlus t := by
        unfold pFun at hp_val; simp only [not_lt.mpr hψ90, ↓reduceIte] at hp_val
        set v := min 1 (max 0 (u ^ 2 - 2))
        have hv0 : 0 ≤ v := le_min (by norm_num) (le_max_left _ _)
        have hv1 : v ≤ 1 := min_le_left _ _
        have hm := gPlus_monotone_Icc ⟨le_min ht0 (arcsind_half_bounds hv0 hv1).1,
          le_trans (min_le_left _ _) ht30⟩ ⟨ht0, ht30⟩ (min_le_left _ _)
        linarith
      have hg12 : gFun 12 < 15 := by
        unfold gFun; have hb := bConst_bounds.1; have hc12 := cosd_12_gt; nlinarith
      have hgt_eq : gPlus t = gFun t := by
        unfold gPlus at hgt_ge ⊢
        by_contra hne
        have : gFun t ≤ 0 := by
          by_contra hpos; push Not at hpos; exact hne (max_eq_right (le_of_lt hpos))
        rw [max_eq_left this] at hgt_ge; linarith
      rw [hgt_eq] at hgt_ge
      have ht12 : 12 ≤ t := by
        by_contra hlt; push Not at hlt
        have hm := gFun_monotone_Icc ⟨ht0, ht30⟩ ⟨by norm_num, by norm_num⟩ (le_of_lt hlt)
        linarith
      -- Convexity of gFun on [12, 30]:
      have hcvx := gFun_convex_Icc.2 (x := (12 : ℝ)) (y := (30 : ℝ)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
        (div_nonneg (by linarith : 0 ≤ 30 - t) (by norm_num : (0 : ℝ) ≤ 18))
        (div_nonneg (by linarith : 0 ≤ t - 12) (by norm_num : (0 : ℝ) ≤ 18))
        (by ring)
      have hcomb : ((30 - t) / 18) • (12 : ℝ) + ((t - 12) / 18) • (30 : ℝ) = t := by
        simp only [smul_eq_mul]; ring
      rw [hcomb, gFun_thirty] at hcvx
      simp only [smul_eq_mul] at hcvx
      have hlin : gFun t ≤ ((30 - t) / 18) * 15 + ((t - 12) / 18) * 45 := by nlinarith
      dsimp only [t] at hlin; linarith
  exact ⟨hρ_pos, hρ_le1, hu_ge_rt, hrt_lin, hψ_le⟩

set_option maxHeartbeats 800000 in
/-- Elementary tangent bound `tand(12 + 18 ρ) ≥ 0.21 + 0.314 ρ` for `ρ ∈ [0, 1]`. -/
private lemma cotd_ge_linear_of_Q6 {ψ ρ : ℝ} (hψ0 : 0 < ψ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hψ_le : ψ ≤ 78 - 18 * ρ) :
    0.21 + 0.314 * ρ ≤ cotd ψ := by
  have h1 : cotd (78 - 18 * ρ) ≤ cotd ψ := by
    unfold cotd
    have hsin1 : 0 < sind ψ := by
      unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
    have hsin2 : 0 < sind (78 - 18 * ρ) := by
      unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
    have hcos_le : cosd (78 - 18 * ρ) ≤ cosd ψ := by
      unfold cosd; exact cos_antitone_Icc (deg_nonneg (le_of_lt hψ0))
        (by linarith [deg_le_pi_div_two (by linarith : 78 - 18 * ρ ≤ 90), Real.pi_pos])
        (by unfold deg; nlinarith [Real.pi_pos])
    have hsin_le : sind ψ ≤ sind (78 - 18 * ρ) := by
      unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (le_of_lt hψ0), Real.pi_pos])
        (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
    have hcos0 : 0 ≤ cosd (78 - 18 * ρ) := by
      unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith, by have := Real.pi_pos; nlinarith⟩
    rw [div_le_div_iff₀ hsin2 hsin1]; nlinarith
  have h2 : cotd (78 - 18 * ρ) = sind (12 + 18 * ρ) / cosd (12 + 18 * ρ) := by
    unfold cotd cosd sind deg
    rw [show (78 - 18 * ρ) * Real.pi / 180 = Real.pi / 2 - (12 + 18 * ρ) * Real.pi / 180 by ring,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  -- Derivative of r ↦ sind(12 + 18 r) / cosd(12 + 18 r) - (0.21 + 0.314 r) is (π/10)/cos^2 - 0.314 > 0!
  have hmono : MonotoneOn (fun r => sind (12 + 18 * r) / cosd (12 + 18 * r) - (0.21 + 0.314 * r))
      (Set.Icc 0 1) := by
    have hd : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => sind (12 + 18 * s) / cosd (12 + 18 * s) - (0.21 + 0.314 * s))
          ((Real.pi / 10) / (cosd (12 + 18 * r)) ^ 2 - 0.314) r := by
      intro r hr
      have hc_pos : 0 < cosd (12 + 18 * r) := by
        unfold cosd deg; exact Real.cos_pos_of_mem_Ioo ⟨by have := Real.pi_pos; nlinarith [hr.1],
          by have := Real.pi_pos; nlinarith [hr.2]⟩
      have haff : HasDerivAt (fun s : ℝ => 12 + 18 * s) 18 r := by
        convert (hasDerivAt_const r (12 : ℝ)).add ((hasDerivAt_id' r).const_mul 18) using 1; norm_num
      have hs := (hasDerivAt_sind (12 + 18 * r)).comp r haff
      have hc := (hasDerivAt_cosd (12 + 18 * r)).comp r haff
      have hq := hs.div hc (ne_of_gt hc_pos)
      have hlin : HasDerivAt (fun s : ℝ => 0.21 + 0.314 * s) 0.314 r := by
        convert (hasDerivAt_const r (0.21 : ℝ)).add ((hasDerivAt_id' r).const_mul 0.314) using 1; norm_num
      convert hq.sub hlin using 1
      · ext s; simp only [Function.comp_apply, Pi.div_apply, Pi.sub_apply]
      · simp only [Function.comp_apply]
        have hpyth : (sind (12 + 18 * r)) ^ 2 + (cosd (12 + 18 * r)) ^ 2 = 1 := by
          unfold sind cosd; exact Real.sin_sq_add_cos_sq _
        congr 1; congr 1
        rw [show Real.pi / 10 = (Real.pi / 10) * ((sind (12 + 18 * r)) ^ 2 + (cosd (12 + 18 * r)) ^ 2) by
          rw [hpyth, mul_one]]
        ring
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
    intro r hr; rw [interior_Icc] at hr
    have hc_pos : 0 < cosd (12 + 18 * r) := by
      unfold cosd deg; exact Real.cos_pos_of_mem_Ioo ⟨by have := Real.pi_pos; nlinarith [hr.1],
        by have := Real.pi_pos; nlinarith [hr.2]⟩
    have hc_le1 : cosd (12 + 18 * r) ≤ 1 := Real.cos_le_one _
    have hsq_le : (cosd (12 + 18 * r)) ^ 2 ≤ 1 := by nlinarith
    have hdiv : Real.pi / 10 ≤ (Real.pi / 10) / (cosd (12 + 18 * r)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hc_pos)]; nlinarith [Real.pi_pos]
    linarith [pi_gt_314159]
  have hat0 : 0 ≤ sind 12 / cosd 12 - 0.21 := by
    have hs12 : (0.207 : ℝ) < sind 12 := by
      have h1 := (deg_bounds (t := 12) (by norm_num)).1
      have h2 := sin_ge_S3 (x := 12 * 3.14159 / 180) (by norm_num)
      have hm := sin_monotone_Icc (by linarith [Real.pi_pos]) (deg_le_pi_div_two (t := 12) (by norm_num)) (le_of_lt h1)
      unfold sind; linarith
    have hc12 : cosd 12 ≤ 0.98 := by
      have h1 := (deg_bounds (t := 12) (by norm_num)).1
      have h2 := (cos_sin_taylor_alternating 1).1 (12 * 3.14159 / 180) (by norm_num)
      have hm := cos_antitone_Icc (by norm_num) (by linarith [deg_le_pi_div_two (t := 12) (by norm_num), Real.pi_pos]) (le_of_lt h1)
      have hval : cosTaylor 2 (12 * 3.14159 / 180) < 0.98 := by norm_num [cosTaylor, Nat.factorial]
      unfold cosd; linarith
    have hc_pos : 0 < cosd 12 := by linarith [cosd_12_gt]
    rw [sub_nonneg, le_div_iff₀ hc_pos]; nlinarith
  have hval := hmono ⟨le_rfl, by norm_num⟩ ⟨hρ0, hρ1⟩ hρ0
  simp only [mul_zero, add_zero] at hval
  linarith

private lemma sind_35_gt : (0.57 : ℝ) < sind 35 := by
  have h1 := (deg_bounds (t := 35) (by norm_num)).1
  have h2 := sin_ge_S3 (x := 35 * 3.14159 / 180) (by norm_num)
  have hm := sin_monotone_Icc (by linarith [Real.pi_pos]) (deg_le_pi_div_two (t := 35) (by norm_num)) (le_of_lt h1)
  unfold sind; linarith

private lemma cotd_69_gt : (0.375 : ℝ) < cotd 69 := by
  have h1 : cotd 69 = sind 21 / cosd 21 := by
    unfold cotd cosd sind deg
    rw [show (69 : ℝ) * Real.pi / 180 = Real.pi / 2 - 21 * Real.pi / 180 by ring,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  rw [h1]
  have hs21 : (0.354 : ℝ) < sind 21 := by
    have h1' := (deg_bounds (t := 21) (by norm_num)).1
    have h2' := sin_ge_S3 (x := 21 * 3.14159 / 180) (by norm_num)
    have hm := sin_monotone_Icc (by linarith [Real.pi_pos]) (deg_le_pi_div_two (t := 21) (by norm_num)) (le_of_lt h1')
    unfold sind; linarith
  have hc21 : cosd 21 < 0.94 := by
    have h1' := (deg_bounds (t := 21) (by norm_num)).1
    have h2' := (cos_sin_taylor_alternating 1).1 (21 * 3.14159 / 180) (by norm_num)
    have hm := cos_antitone_Icc (by norm_num) (by linarith [deg_le_pi_div_two (t := 21) (by norm_num), Real.pi_pos]) (le_of_lt h1')
    have hval : cosTaylor 2 (21 * 3.14159 / 180) < 0.94 := by norm_num [cosTaylor, Nat.factorial]
    unfold cosd; linarith
  have hc_pos : 0 < cosd 21 := by
    unfold cosd deg; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [lt_div_iff₀ hc_pos]; nlinarith only [hs21, hc21]

set_option maxHeartbeats 800000 in
/-- `(eq:Q7)` for `30 ≤ a ≤ 72` and `P_{AB} > 0`:
`100 bConst sind a * (u * v - mFun d a) + t * (ψ - arcsind(sind a / d)) ≥ P_{AB}`. -/
lemma eq_Q7_bound {u v d t : ℝ}
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hd1 : 1 ≤ d)
    (hh : 0 < heronExpr (u ^ 2) (v ^ 2) (d ^ 2))
    (hR : u ^ 2 * v ^ 2 * d ^ 2 < heronExpr (u ^ 2) (v ^ 2) (d ^ 2))
    (ha30 : 30 ≤ angTri (d ^ 2) (u ^ 2) (v ^ 2))
    (ha72 : angTri (d ^ 2) (u ^ 2) (v ^ 2) ≤ 72)
    (hψ30 : 30 < angTri (u ^ 2) (v ^ 2) (d ^ 2))
    (hφ30 : 30 < angTri (v ^ 2) (d ^ 2) (u ^ 2))
    (ht_def : t = if 60 < angTri (d ^ 2) (u ^ 2) (v ^ 2) then 2 / 3 else 0)
    (hP_pos : 0 < pFun (u ^ 2) (angTri (u ^ 2) (v ^ 2) (d ^ 2)) - Hfun (u ^ 2)) :
    let a := angTri (d ^ 2) (u ^ 2) (v ^ 2)
    let ψ := angTri (u ^ 2) (v ^ 2) (d ^ 2)
    let ψd := arcsind (sind a / d)
    let P := pFun (u ^ 2) ψ - Hfun (u ^ 2)
    P ≤ 100 * bConst * sind a * (u * v - mFun d a) + t * (ψ - ψd) := by
  dsimp only
  set a := angTri (d ^ 2) (u ^ 2) (v ^ 2)
  set ψ := angTri (u ^ 2) (v ^ 2) (d ^ 2)
  set φ := angTri (v ^ 2) (d ^ 2) (u ^ 2)
  set ψd := arcsind (sind a / d)
  set P := pFun (u ^ 2) ψ - Hfun (u ^ 2)
  set ρ := P / 30
  have hsum := angTri_sum_eq_180 (by positivity) (by positivity) (by positivity) hh
  have ⟨hρ0, hρ1, hu_rt, hu_lin, hψ_le⟩ := eq_Q6_bounds hu1 (le_of_lt hψ30) (by linarith) hP_pos
  have hρ0' : 0 < ρ := hρ0
  have hρ1' : ρ ≤ 1 := hρ1
  have hu_ge : 1.527 + 0.204 * ρ ≤ u := le_trans hu_lin hu_rt
  have hu1527 : (1.527 : ℝ) ≤ u := by linarith
  have hψ_le' : ψ ≤ 78 - 18 * ρ := hψ_le
  have hcos_law : d ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * cosd a := by
    have hcos := cosd_angTri (x := d ^ 2) (y := u ^ 2) (z := v ^ 2) (by positivity) (by positivity)
      (by rw [heronExpr_cyc]; exact le_of_lt hh)
    have hrt : Real.sqrt (u ^ 2 * v ^ 2) = u * v := by
      rw [← mul_pow, Real.sqrt_sq (by positivity)]
    rw [hrt] at hcos
    have hden : 2 * (u * v) ≠ 0 := by positivity
    change cosd a = (u ^ 2 + v ^ 2 - d ^ 2) / (2 * (u * v)) at hcos
    have := (eq_div_iff hden).mp hcos; linarith
  have ⟨hd_ge_s, hm_le, hQ3⟩ := eq_Q3_identity hu1 hv1 (by linarith) (by linarith) (by linarith) hcos_law
  -- Sine rule identities: sind a / d = sind ψ / u and v / u = cosd a + sind a * cotd ψ
  have hsin_ratio : sind ψ / u = sind a / d := by
    have hs1 := sind_angTri (x := u ^ 2) (y := v ^ 2) (z := d ^ 2) (by positivity) (by positivity) (le_of_lt hh)
    have hs2 := sind_angTri (x := d ^ 2) (y := u ^ 2) (z := v ^ 2) (by positivity) (by positivity)
      (by rw [heronExpr_cyc]; exact le_of_lt hh)
    rw [show heronExpr (d ^ 2) (u ^ 2) (v ^ 2) = heronExpr (u ^ 2) (v ^ 2) (d ^ 2) by unfold heronExpr; ring] at hs2
    have hrt1 : Real.sqrt (v ^ 2 * d ^ 2) = v * d := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
    have hrt2 : Real.sqrt (u ^ 2 * v ^ 2) = u * v := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
    rw [hrt1] at hs1; rw [hrt2] at hs2
    change sind ψ = _ at hs1; change sind a = _ at hs2
    rw [hs1, hs2]; field_simp [(by linarith : u ≠ 0), (by linarith : v ≠ 0), (by linarith : d ≠ 0)]
  have hvu_cot : v / u = cosd a + sind a * cotd ψ := by
    have hs_v : sind φ / v = sind ψ / u := by
      have hs1 := sind_angTri (x := v ^ 2) (y := d ^ 2) (z := u ^ 2) (by positivity) (by positivity)
        (by rw [← heronExpr_cyc]; exact le_of_lt hh)
      have hs2 := sind_angTri (x := u ^ 2) (y := v ^ 2) (z := d ^ 2) (by positivity) (by positivity) (le_of_lt hh)
      rw [← heronExpr_cyc] at hs1
      have hrt1 : Real.sqrt (d ^ 2 * u ^ 2) = d * u := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
      have hrt2 : Real.sqrt (v ^ 2 * d ^ 2) = v * d := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
      rw [hrt1] at hs1; rw [hrt2] at hs2
      change sind φ = _ at hs1; change sind ψ = _ at hs2
      rw [hs1, hs2]; field_simp [(by linarith : u ≠ 0), (by linarith : v ≠ 0), (by linarith : d ≠ 0)]
    have hsinφ : sind φ = sind a * cosd ψ + cosd a * sind ψ := by
      have h1 : φ = 180 - (a + ψ) := by linarith
      rw [h1, sind_180_sub]
      unfold sind cosd deg
      rw [show (a + ψ) * Real.pi / 180 = a * Real.pi / 180 + ψ * Real.pi / 180 by ring, Real.sin_add]
    have hsψ_pos : 0 < sind ψ := by
      unfold sind deg; exact sin_pos_of_Ioo (by nlinarith only [Real.pi_pos, hψ30]) (by nlinarith only [Real.pi_pos, hψ_le', hρ0'])
    unfold cotd
    have h1 : v / u = sind φ / sind ψ := by
      field_simp [(by linarith : u ≠ 0), (by linarith : v ≠ 0), ne_of_gt hsψ_pos] at hs_v ⊢; linarith
    rw [h1, hsinφ]; field_simp [ne_of_gt hsψ_pos]; ring
  -- Lower bound on first summand: 50 bConst sind a (u - 1/u)(v - 1/v) ≤ 100 bConst sind a (u v - m)
  have hfirst_lb : 50 * bConst * sind a * (u - 1 / u) * (v - 1 / v) ≤
      100 * bConst * sind a * (u * v - mFun d a) := by
    have hc0 : 0 ≤ cosd a := by
      unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith only [Real.pi_pos, ha30], by nlinarith only [Real.pi_pos, ha72]⟩
    have hs0 : 0 ≤ sind a := by
      unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, ha30]) (by nlinarith only [Real.pi_pos, ha72])
    have hden_pos : 0 < u * v + mFun d a - 2 * cosd a := by
      unfold mFun
      have h1 : 1.5 < u := by linarith
      have h2 : cosd a ≤ 1 := Real.cos_le_one _
      have hrt0 : 0 ≤ Real.sqrt (d ^ 2 - (sind a) ^ 2) := Real.sqrt_nonneg _
      nlinarith only [h1, hv1, h2, hrt0]
    have hden_le : u * v + mFun d a - 2 * cosd a ≤ 2 * (u * v) := by linarith
    have hquot : (u ^ 2 - 1) * (v ^ 2 - 1) / (2 * (u * v)) ≤ u * v - mFun d a := by
      rw [hQ3]
      exact div_le_div_of_nonneg_left (mul_nonneg (by nlinarith only [hu1]) (by nlinarith only [hv1])) hden_pos hden_le
    have hfac : (u ^ 2 - 1) * (v ^ 2 - 1) / (2 * (u * v)) = (1 / 2) * ((u - 1 / u) * (v - 1 / v)) := by
      field_simp [(by linarith : u ≠ 0), (by linarith : v ≠ 0)]
    rw [hfac] at hquot
    have hcoef : 0 ≤ 100 * bConst * sind a := by have := bConst_pos; positivity
    nlinarith only [hquot, hcoef]
  have hu_sub_inv : (0.87 : ℝ) ≤ u - 1 / u := by
    have hinv : 1 / u ≤ 1 / 1.527 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hu1527
    linarith
  have hcot_lb : 0.21 + 0.314 * ρ ≤ cotd ψ := cotd_ge_linear_of_Q6 (by linarith) (le_of_lt hρ0') hρ1' hψ_le'
  -- Also ψ ≥ ψd always (since sind ψd = sind a / d = sind ψ / u ≤ sind ψ and ψ ≤ 78 ≤ 90):
  have hψd_eq : ψd = arcsind (sind ψ / u) := by dsimp only [ψd]; rw [hsin_ratio]
  have hψ_ge_ψd : ψd ≤ ψ := by
    rw [hψd_eq]
    have hψ_arc : ψ = arcsind (sind ψ) := by
      unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos, hψ30]) (by nlinarith only [Real.pi_pos, hψ_le', hρ0'])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
    conv_rhs => rw [hψ_arc]
    unfold arcsind
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    have hle : sind ψ / u ≤ sind ψ := div_le_self
      (by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hψ30]) (by nlinarith only [Real.pi_pos, hψ_le', hρ0']))
      hu1
    have := Real.arcsin_le_arcsin hle; linarith
  have ht0 : 0 ≤ t := by rw [ht_def]; split_ifs <;> norm_num
  -- Split on a ≤ 45, 45 < a ≤ 60, 60 < a ≤ 72:
  by_cases ha45 : a ≤ 45
  · have hvu_lb : 0.85 + 0.22 * ρ ≤ v / u := by
      have hC0 : 0 ≤ 0.21 + 0.314 * ρ := by linarith
      have hs0 : 0 ≤ sind a := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, ha30]) (by nlinarith only [Real.pi_pos, ha72])
      have hstep : cosd a + sind a * (0.21 + 0.314 * ρ) ≤ v / u := by rw [hvu_cot]; nlinarith only [hs0, hcot_lb]
      have hconc : ConcaveOn ℝ (Set.Icc (30 : ℝ) 45) (fun x => cosd x + sind x * (0.21 + 0.314 * ρ)) := by
        have hd1 : ∀ x, HasDerivAt (fun y => cosd y + sind y * (0.21 + 0.314 * ρ))
            ((Real.pi / 180) * ((0.21 + 0.314 * ρ) * cosd x - sind x)) x := by
          intro x; convert (hasDerivAt_cosd x).add ((hasDerivAt_sind x).mul_const (0.21 + 0.314 * ρ)) using 1; ring
        apply concaveOn_of_hasDerivWithinAt_anti (convex_Icc 30 45)
          (fun x _ => (hd1 x).continuousAt.continuousWithinAt) (fun x _ => (hd1 x).hasDerivWithinAt)
        intro x hx y hy hxy; rw [interior_Icc] at hx hy
        have hc := cos_antitone_Icc (a := deg x) (b := deg y) (deg_nonneg (by linarith [hx.1]))
          (by unfold deg; nlinarith only [Real.pi_pos, hy.2]) (by unfold deg; nlinarith only [Real.pi_pos, hxy])
        have hs := sin_monotone_Icc (a := deg x) (b := deg y) (by unfold deg; nlinarith only [Real.pi_pos, hx.1])
          (deg_le_pi_div_two (by linarith [hy.2])) (by unfold deg; nlinarith only [Real.pi_pos, hxy])
        dsimp only; unfold cosd sind
        have hpi : 0 < Real.pi / 180 := by have := Real.pi_pos; positivity
        have hsub : (0.21 + 0.314 * ρ) * Real.cos (deg y) - Real.sin (deg y) ≤
            (0.21 + 0.314 * ρ) * Real.cos (deg x) - Real.sin (deg x) := by nlinarith only [hC0, hc, hs]
        nlinarith only [hpi, hsub]
      have hat30 : 0.85 + 0.22 * ρ ≤ cosd 30 + sind 30 * (0.21 + 0.314 * ρ) := by
        rw [show cosd 30 = Real.sqrt 3 / 2 by unfold cosd deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.cos_pi_div_six],
          show sind 30 = 1 / 2 by unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]]
        linarith [sqrt3_gt, hρ1']
      have hat45 : 0.85 + 0.22 * ρ ≤ cosd 45 + sind 45 * (0.21 + 0.314 * ρ) := by
        rw [show cosd 45 = Real.sqrt 2 / 2 by unfold cosd deg; rw [show (45 : ℝ) * Real.pi / 180 = Real.pi / 4 by ring, Real.cos_pi_div_four],
          show sind 45 = Real.sqrt 2 / 2 by unfold sind deg; rw [show (45 : ℝ) * Real.pi / 180 = Real.pi / 4 by ring, Real.sin_pi_div_four]]
        have h2 := sqrt2_gt; nlinarith only [h2, hρ0', hρ1']
      exact le_trans (concaveOn_ge_of_endpoints (f := fun x => cosd x + sind x * (0.21 + 0.314 * ρ)) hconc ⟨ha30, ha45⟩ hat30 hat45) hstep
    have hv_lb : 1.29 + 0.50 * ρ ≤ v := by
      have h1 : (1.527 + 0.204 * ρ) * (0.85 + 0.22 * ρ) ≤ u * (v / u) :=
        mul_le_mul hu_ge hvu_lb (by linarith) (by linarith)
      rw [mul_div_cancel₀ _ ((by linarith : u ≠ 0))] at h1
      nlinarith only [h1, hρ0', hρ1']
    have hv_inv : 1.29 + 0.50 * ρ - 1 / (1.29 + 0.50 * ρ) ≤ v - 1 / v := by
      have h1 : 1 / v ≤ 1 / (1.29 + 0.50 * ρ) := div_le_div_of_nonneg_left zero_le_one (by linarith) hv_lb
      linarith
    have hsa_ge : (1 / 2 : ℝ) ≤ sind a := by
      rw [show (1 / 2 : ℝ) = sind 30 by unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]]
      unfold sind; exact sin_monotone_Icc (a := deg 30) (b := deg a) (by unfold deg; nlinarith only [Real.pi_pos])
        (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, ha30])
    have hpoly : 30 * ρ ≤ 25.1 * (1.29 + 0.50 * ρ - 1 / (1.29 + 0.50 * ρ)) := by
      have hden : 0 < 1.29 + 0.50 * ρ := by linarith
      have h1 : 1.29 + 0.50 * ρ - 1 / (1.29 + 0.50 * ρ) =
          ((1.29 + 0.50 * ρ) ^ 2 - 1) / (1.29 + 0.50 * ρ) := by field_simp [ne_of_gt hden]
      rw [h1, show (25.1 : ℝ) * (((1.29 + 0.50 * ρ) ^ 2 - 1) / (1.29 + 0.50 * ρ)) =
          (25.1 * ((1.29 + 0.50 * ρ) ^ 2 - 1)) / (1.29 + 0.50 * ρ) by ring, le_div_iff₀ hden]
      nlinarith only [hρ0', hρ1']
    have hcoef : 25.1 ≤ 50 * bConst * sind a * (u - 1 / u) := by
      have hb := bConst_bounds.1
      have h1 : 25 * bConst ≤ 50 * bConst * sind a := by nlinarith only [bConst_pos, hsa_ge]
      nlinarith only [hb, h1, hu_sub_inv]
    have hnn : 0 ≤ 1.29 + 0.50 * ρ - 1 / (1.29 + 0.50 * ρ) := by
      have hinv : 1 / (1.29 + 0.50 * ρ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hprod : 30 * ρ ≤ 50 * bConst * sind a * (u - 1 / u) * (v - 1 / v) := by
      nlinarith only [hpoly, hcoef, hv_inv, hnn]
    have hP_eq : P = 30 * ρ := by dsimp only [ρ]; ring
    nlinarith only [hprod, hfirst_lb, hP_eq, ht0, hψ_ge_ψd]
  · push Not at ha45
    by_cases ha60 : a ≤ 60
    · -- 45 < a ≤ 60: v/u ≥ 0.68 + 0.27 ρ, v ≥ 1.038 + 0.55 ρ
      have hvu_lb : 0.68 + 0.27 * ρ ≤ v / u := by
        have hC0 : 0 ≤ 0.21 + 0.314 * ρ := by linarith
        have hs0 : 0 ≤ sind a := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, ha30]) (by nlinarith only [Real.pi_pos, ha72])
        have hstep : cosd a + sind a * (0.21 + 0.314 * ρ) ≤ v / u := by rw [hvu_cot]; nlinarith only [hs0, hcot_lb]
        have hconc : ConcaveOn ℝ (Set.Icc (45 : ℝ) 60) (fun x => cosd x + sind x * (0.21 + 0.314 * ρ)) := by
          have hd1 : ∀ x, HasDerivAt (fun y => cosd y + sind y * (0.21 + 0.314 * ρ))
              ((Real.pi / 180) * ((0.21 + 0.314 * ρ) * cosd x - sind x)) x := by
            intro x; convert (hasDerivAt_cosd x).add ((hasDerivAt_sind x).mul_const (0.21 + 0.314 * ρ)) using 1; ring
          apply concaveOn_of_hasDerivWithinAt_anti (convex_Icc 45 60)
            (fun x _ => (hd1 x).continuousAt.continuousWithinAt) (fun x _ => (hd1 x).hasDerivWithinAt)
          intro x hx y hy hxy; rw [interior_Icc] at hx hy
          have hc := cos_antitone_Icc (a := deg x) (b := deg y) (deg_nonneg (by linarith [hx.1]))
            (by unfold deg; nlinarith only [Real.pi_pos, hy.2]) (by unfold deg; nlinarith only [Real.pi_pos, hxy])
          have hs := sin_monotone_Icc (a := deg x) (b := deg y) (by unfold deg; nlinarith only [Real.pi_pos, hx.1])
            (deg_le_pi_div_two (by linarith [hy.2])) (by unfold deg; nlinarith only [Real.pi_pos, hxy])
          dsimp only; unfold cosd sind
          have hpi : 0 < Real.pi / 180 := by have := Real.pi_pos; positivity
          have hsub : (0.21 + 0.314 * ρ) * Real.cos (deg y) - Real.sin (deg y) ≤
              (0.21 + 0.314 * ρ) * Real.cos (deg x) - Real.sin (deg x) := by nlinarith only [hC0, hc, hs]
          nlinarith only [hpi, hsub]
        have hat45 : 0.68 + 0.27 * ρ ≤ cosd 45 + sind 45 * (0.21 + 0.314 * ρ) := by
          rw [show cosd 45 = Real.sqrt 2 / 2 by unfold cosd deg; rw [show (45 : ℝ) * Real.pi / 180 = Real.pi / 4 by ring, Real.cos_pi_div_four],
            show sind 45 = Real.sqrt 2 / 2 by unfold sind deg; rw [show (45 : ℝ) * Real.pi / 180 = Real.pi / 4 by ring, Real.sin_pi_div_four]]
          have h2 := sqrt2_gt; nlinarith only [h2, hρ0', hρ1']
        have hat60 : 0.68 + 0.27 * ρ ≤ cosd 60 + sind 60 * (0.21 + 0.314 * ρ) := by
          rw [show cosd 60 = 1 / 2 by unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three],
            show sind 60 = Real.sqrt 3 / 2 by unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]]
          have h3 := sqrt3_gt; nlinarith only [h3, hρ0', hρ1']
        exact le_trans (concaveOn_ge_of_endpoints (f := fun x => cosd x + sind x * (0.21 + 0.314 * ρ)) hconc ⟨le_of_lt ha45, ha60⟩ hat45 hat60) hstep
      have hv_lb : 1.038 + 0.55 * ρ ≤ v := by
        have h1 : (1.527 + 0.204 * ρ) * (0.68 + 0.27 * ρ) ≤ u * (v / u) :=
          mul_le_mul hu_ge hvu_lb (by linarith) (by linarith)
        rw [mul_div_cancel₀ _ ((by linarith : u ≠ 0))] at h1
        nlinarith only [h1, hρ0', hρ1']
      have hv_inv : 1.038 + 0.55 * ρ - 1 / (1.038 + 0.55 * ρ) ≤ v - 1 / v := by
        have h1 : 1 / v ≤ 1 / (1.038 + 0.55 * ρ) := div_le_div_of_nonneg_left zero_le_one (by linarith) hv_lb
        linarith
      have hsa_ge : Real.sqrt 2 / 2 ≤ sind a := by
        rw [show Real.sqrt 2 / 2 = sind 45 by unfold sind deg; rw [show (45 : ℝ) * Real.pi / 180 = Real.pi / 4 by ring, Real.sin_pi_div_four]]
        unfold sind; exact sin_monotone_Icc (a := deg 45) (b := deg a) (by unfold deg; nlinarith only [Real.pi_pos])
          (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, ha45])
      have hpoly : 30 * ρ ≤ 35.5 * (1.038 + 0.55 * ρ - 1 / (1.038 + 0.55 * ρ)) := by
        have hden : 0 < 1.038 + 0.55 * ρ := by linarith
        have h1 : 1.038 + 0.55 * ρ - 1 / (1.038 + 0.55 * ρ) =
            ((1.038 + 0.55 * ρ) ^ 2 - 1) / (1.038 + 0.55 * ρ) := by field_simp [ne_of_gt hden]
        rw [h1, show (35.5 : ℝ) * (((1.038 + 0.55 * ρ) ^ 2 - 1) / (1.038 + 0.55 * ρ)) =
            (35.5 * ((1.038 + 0.55 * ρ) ^ 2 - 1)) / (1.038 + 0.55 * ρ) by ring, le_div_iff₀ hden]
        nlinarith only [hρ0', hρ1']
      have hcoef : 35.5 ≤ 50 * bConst * sind a * (u - 1 / u) := by
        have hb := bConst_bounds.1; have h2 := sqrt2_gt
        have h1 : 35.5 ≤ 25 * bConst * Real.sqrt 2 * 0.87 := by
          have ha' : 25 * 1.1546 * 1.4142 ≤ 25 * bConst * Real.sqrt 2 := by nlinarith only [hb, h2]
          nlinarith only [ha']
        have h2' : 25 * bConst * Real.sqrt 2 ≤ 50 * bConst * sind a := by nlinarith only [bConst_pos, hsa_ge]
        nlinarith only [h1, h2', hu_sub_inv]
      have hnn : 0 ≤ 1.038 + 0.55 * ρ - 1 / (1.038 + 0.55 * ρ) := by
        have hinv : 1 / (1.038 + 0.55 * ρ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hprod : 30 * ρ ≤ 50 * bConst * sind a * (u - 1 / u) * (v - 1 / v) := by
        nlinarith only [hpoly, hcoef, hv_inv, hnn]
      have hP_eq : P = 30 * ρ := by dsimp only [ρ]; ring
      nlinarith only [hprod, hfirst_lb, hP_eq, ht0, hψ_ge_ψd]
    · -- 60 < a ≤ 72: here t = 2/3!
      push Not at ha60
      have ht_eq : t = 2 / 3 := by rw [ht_def]; simp only [ha60, ↓reduceIte]
      have hsa_ge : Real.sqrt 3 / 2 ≤ sind a := by
        rw [show Real.sqrt 3 / 2 = sind 60 by unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]]
        unfold sind; exact sin_monotone_Icc (a := deg 60) (b := deg a) (by unfold deg; nlinarith only [Real.pi_pos])
          (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos, ha60])
      have h50_ge : (50 : ℝ) ≤ 50 * bConst * sind a := by
        have hb3 : bConst * (Real.sqrt 3 / 2) = 1 := by
          unfold bConst; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
        nlinarith only [bConst_pos, hb3, hsa_ge]
      -- Monotonicity of z ↦ z - arcsind(sind z / u) on [0, 90] (since u > 1):
      have hdiff_mono : MonotoneOn (fun z => z - arcsind (sind z / u)) (Set.Icc 0 90) := by
        have hd : ∀ z ∈ Set.Ioo (0 : ℝ) 90,
            HasDerivAt (fun w => w - arcsind (sind w / u))
              (1 - cosd z / Real.sqrt (u ^ 2 - (sind z) ^ 2)) z := by
          intro z hz
          have hu_gt1 : 1 < u := by linarith
          have hs_le1 : sind z ≤ 1 := Real.sin_le_one _
          have hs_nn : 0 ≤ sind z := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hz.1]) (by nlinarith only [Real.pi_pos, hz.2])
          have harg_lt : sind z / u < 1 := by rw [div_lt_one (by linarith)]; linarith
          have harg_gt : -1 < sind z / u := by have : 0 ≤ sind z / u := div_nonneg hs_nn (by linarith); linarith
          have h2 := (((Real.hasDerivAt_arcsin (ne_of_gt harg_gt) (ne_of_lt harg_lt)).comp z
            ((hasDerivAt_sind z).div_const u)).mul_const 180).div_const Real.pi
          convert (hasDerivAt_id' z).sub h2 using 1
          · ext w; dsimp only [arcsind, Function.comp_apply, Pi.sub_apply]
          · have hdiffz : 0 < u ^ 2 - (sind z) ^ 2 := by nlinarith only [hu_gt1, hs_le1, hs_nn]
            have hrad : Real.sqrt (1 - (sind z / u) ^ 2) = Real.sqrt (u ^ 2 - (sind z) ^ 2) / u := by
              rw [div_pow, show 1 - (sind z) ^ 2 / u ^ 2 = (u ^ 2 - (sind z) ^ 2) / u ^ 2 by field_simp [(by linarith : u ≠ 0)],
                Real.sqrt_div (le_of_lt hdiffz), Real.sqrt_sq (by linarith)]
            rw [hrad]
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            have hrne : Real.sqrt (u ^ 2 - (sind z) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiffz)
            field_simp [hpi, hrne, (by linarith : u ≠ 0)]
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 90)
        · unfold arcsind sind deg
          exact (continuous_id.sub
            (((Real.continuous_arcsin.comp ((Real.continuous_sin.comp ((continuous_id.mul continuous_const).div_const _)).div_const _)).mul
              continuous_const).div_const _)).continuousOn
        · intro z hz; rw [interior_Icc] at hz; exact (hd z hz).hasDerivWithinAt
        · intro z hz; rw [interior_Icc] at hz
          have hpyth : (sind z) ^ 2 + (cosd z) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
          have hc0 : 0 ≤ cosd z := by unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith only [Real.pi_pos, hz.1], by nlinarith only [Real.pi_pos, hz.2]⟩
          have hdiffz : 0 < u ^ 2 - (sind z) ^ 2 := by nlinarith only [hu1527, hpyth, sq_nonneg (cosd z)]
          have hle : cosd z ≤ Real.sqrt (u ^ 2 - (sind z) ^ 2) := by
            rw [← Real.sqrt_sq hc0]; exact Real.sqrt_le_sqrt (by nlinarith only [hu1527, hpyth])
          rw [sub_nonneg, div_le_one (Real.sqrt_pos.mpr hdiffz)]; exact hle
      by_cases hv13 : 1.3 ≤ v
      · -- v ≥ 1.3: first term ≥ 50 * 0.87 * (1.3 - 1/1.3) > 23, second term > (2/3)*19 > 12 => sum > 35 > 30!
        have hv_inv : (0.53 : ℝ) < v - 1 / v := by
          have h1 : 1 / v ≤ 1 / 1.3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hv13
          linarith
        have h1st : (23 : ℝ) < 100 * bConst * sind a * (u * v - mFun d a) := by
          have h1 : 50 * 0.87 * 0.53 < 50 * bConst * sind a * (u - 1 / u) * (v - 1 / v) := by
            have ha' : 50 * 0.87 ≤ 50 * bConst * sind a * (u - 1 / u) := by nlinarith only [h50_ge, hu_sub_inv]
            nlinarith only [ha', hv_inv]
          linarith [hfirst_lb]
        -- From R < 1: sind ψ = √(heron) / (2 v d) > u / 2!
        have hsinψ_gt : u / 2 < sind ψ := by
          have hs := sind_angTri (x := u ^ 2) (y := v ^ 2) (z := d ^ 2) (by positivity) (by positivity) (le_of_lt hh)
          change sind ψ = _ at hs; rw [hs]
          have hrt_gt : Real.sqrt (u ^ 2 * v ^ 2 * d ^ 2) < Real.sqrt (heronExpr (u ^ 2) (v ^ 2) (d ^ 2)) :=
            Real.sqrt_lt_sqrt (by positivity) hR
          have h1 : Real.sqrt (u ^ 2 * v ^ 2 * d ^ 2) = u * Real.sqrt (v ^ 2 * d ^ 2) := by
            rw [mul_assoc, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq (by linarith)]
          rw [h1] at hrt_gt
          rw [div_lt_div_iff₀ (by norm_num) (by positivity : 0 < 2 * Real.sqrt (v ^ 2 * d ^ 2))]
          linarith
        have hψ_gt_arc : arcsind (u / 2) ≤ ψ := by
          have hψ_arc : ψ = arcsind (sind ψ) := by
            unfold arcsind sind deg
            rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos, hψ30]) (by nlinarith only [Real.pi_pos, hψ_le', hρ0'])]
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
          rw [hψ_arc]; unfold arcsind
          apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
          have := Real.arcsin_le_arcsin (le_of_lt hsinψ_gt); linarith
        have hu_lt2 : u / 2 ≤ 1 := by
          have hs1 : sind ψ ≤ 1 := Real.sin_le_one _; linarith
        have harc_ge49 : (49 : ℝ) < arcsind (u / 2) := by
          have h49 : sind 49 < u / 2 := by linarith [sind_49_lt, hu1527]
          have h49_eq : (49 : ℝ) = arcsind (sind 49) := by
            unfold arcsind sind deg
            rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos]) (by nlinarith only [Real.pi_pos])]
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
          rw [h49_eq]; unfold arcsind
          apply div_lt_div_of_pos_right _ Real.pi_pos
          have hlt' := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) h49 hu_lt2
          change Real.arcsin (sind 49) < Real.arcsin (u / 2) at hlt'
          linarith only [hlt']
        have harc_le90 : arcsind (u / 2) ≤ 90 := by
          unfold arcsind; rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.arcsin_le_pi_div_two (u / 2)]
        have hval := hdiff_mono ⟨by linarith only [harc_ge49], harc_le90⟩
          ⟨by linarith only [hψ30], by linarith only [hψ_le', hρ0']⟩ hψ_gt_arc
        dsimp only at hval
        have hs_arc : sind (arcsind (u / 2)) = u / 2 := by
          unfold sind arcsind deg
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          rw [show Real.arcsin (u / 2) * 180 / Real.pi * Real.pi / 180 = Real.arcsin (u / 2) by field_simp [hpi]]
          exact Real.sin_arcsin (by linarith only [hu1527]) hu_lt2
        rw [hs_arc, show u / 2 / u = 1 / 2 by field_simp [(by linarith only [hu1527] : u ≠ 0)], arcsind_half] at hval
        rw [hψd_eq, ht_eq]
        have hP30 : P ≤ 30 := by dsimp only [ρ] at hρ1'; linarith only [hρ1']
        linarith only [h1st, harc_ge49, hval, hP30]
      · -- v < 1.3: show ψ ≥ 60, t(ψ - ψd) > 16, P ≤ 15 + 72.5(v - 1), first term ≥ 76(v - 1)!
        push Not at hv13
        have hψ_ge60 : 60 ≤ ψ := by
          by_contra hlt; push Not at hlt
          have hcot_gt : 1 / Real.sqrt 3 ≤ cotd ψ := by
            have h60 : cotd 60 = 1 / Real.sqrt 3 := by
              unfold cotd cosd sind deg
              rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three, Real.sin_pi_div_three]
              field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
            rw [← h60]; unfold cotd
            have hs1 : 0 < sind ψ := by unfold sind deg; exact sin_pos_of_Ioo (by nlinarith only [Real.pi_pos, hψ30]) (by nlinarith only [Real.pi_pos, hlt])
            have hs2 : 0 < sind 60 := by unfold sind deg; exact sin_pos_of_Ioo (by nlinarith only [Real.pi_pos]) (by nlinarith only [Real.pi_pos])
            have hc_le : cosd 60 ≤ cosd ψ := by
              unfold cosd; exact cos_antitone_Icc (a := deg ψ) (b := deg 60) (deg_nonneg (by linarith)) (by unfold deg; nlinarith only [Real.pi_pos]) (by unfold deg; nlinarith only [Real.pi_pos, hlt])
            have hs_le : sind ψ ≤ sind 60 := by
              unfold sind; exact sin_monotone_Icc (a := deg ψ) (b := deg 60) (by unfold deg; nlinarith only [Real.pi_pos, hψ30]) (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith only [Real.pi_pos, hlt])
            have hc0 : 0 ≤ cosd 60 := by unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
            rw [div_le_div_iff₀ hs2 hs1]; nlinarith only [hc_le, hs_le, hc0, hs1]
          -- Concavity of a ↦ cosd a + sind a / √3 on [60, 72]: min at 72 is > 0.309 + 0.951/1.73206 > 0.858!
          have hcs_ge : (0.858 : ℝ) < cosd a + sind a * (1 / Real.sqrt 3) := by
            have hconc : ConcaveOn ℝ (Set.Icc (60 : ℝ) 72) (fun x => cosd x + sind x * (1 / Real.sqrt 3)) := by
              have hd1 : ∀ x, HasDerivAt (fun y => cosd y + sind y * (1 / Real.sqrt 3))
                  ((Real.pi / 180) * ((1 / Real.sqrt 3) * cosd x - sind x)) x := by
                intro x; convert (hasDerivAt_cosd x).add ((hasDerivAt_sind x).mul_const (1 / Real.sqrt 3)) using 1; ring
              apply concaveOn_of_hasDerivWithinAt_anti (convex_Icc 60 72)
                (fun x _ => (hd1 x).continuousAt.continuousWithinAt) (fun x _ => (hd1 x).hasDerivWithinAt)
              intro x hx y hy hxy; rw [interior_Icc] at hx hy
              have hc := cos_antitone_Icc (a := deg x) (b := deg y) (deg_nonneg (by linarith [hx.1]))
                (by unfold deg; nlinarith only [Real.pi_pos, hy.2]) (by unfold deg; nlinarith only [Real.pi_pos, hxy])
              have hs := sin_monotone_Icc (a := deg x) (b := deg y) (by unfold deg; nlinarith only [Real.pi_pos, hx.1])
                (deg_le_pi_div_two (by linarith [hy.2])) (by unfold deg; nlinarith only [Real.pi_pos, hxy])
              dsimp only; unfold cosd sind
              have hinv0 : 0 ≤ 1 / Real.sqrt 3 := by positivity
              have hpi : 0 < Real.pi / 180 := by have := Real.pi_pos; positivity
              have hsub : (1 / Real.sqrt 3) * Real.cos (deg y) - Real.sin (deg y) ≤
                  (1 / Real.sqrt 3) * Real.cos (deg x) - Real.sin (deg x) := by nlinarith only [hinv0, hc, hs]
              nlinarith only [hpi, hsub]
            have hat60 : (0.85801 : ℝ) ≤ cosd 60 + sind 60 * (1 / Real.sqrt 3) := by
              rw [show cosd 60 = 1 / 2 by unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three],
                show sind 60 = Real.sqrt 3 / 2 by unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]]
              have hsq : Real.sqrt 3 / 2 * (1 / Real.sqrt 3) = 1 / 2 := by field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
              linarith only [hsq]
            have hat72b : (0.85801 : ℝ) ≤ cosd 72 + sind 72 * (1 / Real.sqrt 3) := by
              have hc72 := cosd_72_gt; have hs72 := sind_72_gt; have h3 := sqrt3_lt
              have hinv : (0.5773 : ℝ) < 1 / Real.sqrt 3 := by
                rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]; linarith only [h3]
              nlinarith only [hc72, hs72, hinv]
            have hres : (0.85801 : ℝ) ≤ cosd a + sind a * (1 / Real.sqrt 3) :=
              concaveOn_ge_of_endpoints (f := fun x => cosd x + sind x * (1 / Real.sqrt 3)) hconc ⟨le_of_lt ha60, ha72⟩ hat60 hat72b
            linarith only [hres]
          have hvu_gt : (0.858 : ℝ) < v / u := by
            have hs0 : 0 ≤ sind a := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, ha60]) (by nlinarith only [Real.pi_pos, ha72])
            rw [hvu_cot]; nlinarith only [hcs_ge, hcot_gt, hs0]
          have hv_gt : (1.31 : ℝ) < v := by
            have h1 : 1.527 * 0.858 < u * (v / u) := by nlinarith only [hu1527, hvu_gt]
            rw [mul_div_cancel₀ _ ((by linarith only [hu1527] : u ≠ 0))] at h1; linarith only [h1]
          linarith only [hv_gt, hv13]
        -- Hence t(ψ - ψd) ≥ (2/3)(60 - arcsind(sind 60 / 1.527)) > 16!
        have h2nd : (16 : ℝ) < t * (ψ - ψd) := by
          have hval := hdiff_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hψ_ge60], by linarith only [hψ_le', hρ0']⟩ hψ_ge60
          dsimp only at hval
          rw [hψd_eq, ht_eq]
          have harc_lt : arcsind (sind 60 / u) < 35 := by
            apply arcsind_lt_of_lt_sind (by
              have hnn : 0 ≤ sind 60 / u := div_nonneg (by unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]; positivity) (by linarith only [hu1527])
              linarith only [hnn]) (by norm_num)
            have hs35 := sind_35_gt
            have hs60 : sind 60 = Real.sqrt 3 / 2 := by
              unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
            rw [hs60, div_lt_iff₀ (by linarith only [hu1527] : 0 < u)]
            have h3 := sqrt3_lt; nlinarith only [h3, hs35, hu1527]
          linarith only [hval, harc_lt]
        -- Bound P = 30 ρ ≤ 15 + 72.5 (v - 1) via ψ ≥ 69 - 43.5 (v - 1)!
        -- Check cotd ψ = (v / u - cosd a) / sind a:
        -- Actually even cleaner: cotd 69 - cotd ψ = (1/u - cosd a)/sind a - (v/u - cosd a)/sind a?
        -- WAIT: at v = 1: cotd ψ = (1/u - cosd a) / sind a ≤ (1/1.527 - cosd 72) / sind 72 = (0.65488 - 0.309) / 0.951 = 0.3637!
        -- And cotd 69 = tand 21 < 0.3839!
        -- Wait: cotd ψ = (v / u - cosd a) / sind a = (1/u - cosd a) / sind a + (v - 1) / (u * sind a)!
        -- Let ψ₀ = arccot((1/u - cosd a) / sind a) ∈ (69, 90):
        -- Actually for ALL ψ ∈ [60, 78]: d/dψ (-cotd ψ) = (π/180) / (sind ψ)^2 ≥ (π/180) / 1 = π/180!
        -- SO (69 - ψ) * (π / 180) ≤ cotd ψ - cotd 69!!
        -- Wait: CHECK THAT!!
        -- By Mean Value Theorem on cotd between ψ and 69:
        -- Since -cotd'(z) = (π / 180) / (sind z)^2 ≥ π / 180,
        -- if ψ < 69 then (69 - ψ) * (π / 180) ≤ cotd ψ - cotd 69!
        -- Therefore: 69 - ψ ≤ (180 / π) * (cotd ψ - cotd 69)
        --   = (180 / π) * ((v/u - cosd a)/sind a - cotd 69)
        --   = (180 / π) * ((1/u - cosd a)/sind a - cotd 69) + (180 / (π * u * sind a)) * (v - 1)!
        -- Since (1/u - cosd a)/sind a ≤ (1/1.527 - cosd 72)/sind 72 < 0.364 < 0.383 < cotd 69,
        -- the first term is NEGATIVE!!
        -- And 180 / (π * u * sind a) ≤ 180 / (3.14159 * 1.527 * (√3/2)) < 43.35 < 43.5!!
        -- HENCE 69 - ψ ≤ 43.5 * (v - 1) ALWAYS!! (And trivially if ψ ≥ 69!)
        -- Then from eq:Q6 (ψ ≤ 78 - 18 ρ), 18 ρ ≤ 78 - ψ = 9 + (69 - ψ) ≤ 9 + 43.5 (v - 1),
        -- multiply by 5/3: 30 ρ = P ≤ 15 + 72.5 (v - 1)!!
        have hψ_lb : 69 - 43.5 * (v - 1) ≤ ψ := by
          by_cases h69 : 69 ≤ ψ
          · linarith
          · push Not at h69
            -- Mean Value Theorem for z ↦ cotd z + (π/180) z on [ψ, 69] (antitone!):
            have hanti : AntitoneOn (fun z => cotd z + (Real.pi / 180) * z) (Set.Icc ψ 69) := by
              have hd : ∀ z ∈ Set.Icc ψ 69,
                  HasDerivAt (fun w => cotd w + (Real.pi / 180) * w)
                    ((Real.pi / 180) * (1 - 1 / (sind z) ^ 2)) z := by
                intro z hz
                have hs_pos : 0 < sind z := by
                  unfold sind deg; exact sin_pos_of_Ioo (by nlinarith only [Real.pi_pos, hz.1, hψ_ge60])
                    (by nlinarith only [Real.pi_pos, hz.2])
                have hcot_d : HasDerivAt cotd (-(Real.pi / 180) / (sind z) ^ 2) z := by
                  unfold cotd
                  have hq := (hasDerivAt_cosd z).div (hasDerivAt_sind z) (ne_of_gt hs_pos)
                  convert hq using 1
                  have hpyth : (sind z) ^ 2 + (cosd z) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
                  congr 1
                  conv_lhs => rw [show -(Real.pi / 180) = -(Real.pi / 180) * ((sind z) ^ 2 + (cosd z) ^ 2) by rw [hpyth, mul_one]]
                  ring
                convert hcot_d.add ((hasDerivAt_id' z).const_mul (Real.pi / 180)) using 1; ring
              apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ψ 69)
                (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
                (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
              intro z hz; rw [interior_Icc] at hz
              have hs_pos : 0 < sind z := by
                unfold sind deg; exact sin_pos_of_Ioo (by nlinarith only [Real.pi_pos, hz.1, hψ_ge60])
                  (by nlinarith only [Real.pi_pos, hz.2])
              have hs_le1 : sind z ≤ 1 := Real.sin_le_one _
              have hge1 : 1 ≤ 1 / (sind z) ^ 2 := by rw [one_le_div (sq_pos_of_pos hs_pos)]; nlinarith only [hs_pos, hs_le1]
              nlinarith only [Real.pi_pos, hge1]
            have hmvt := hanti ⟨le_rfl, le_of_lt h69⟩ ⟨le_of_lt h69, le_rfl⟩ (le_of_lt h69)
            dsimp only at hmvt
            have hcot69 := cotd_69_gt
            have hbase_le : (1 / u - cosd a) / sind a < 0.375 := by
              have hmono_a : MonotoneOn (fun x => (1 / u - cosd x) / sind x) (Set.Icc 60 72) := by
                have hd : ∀ x ∈ Set.Icc (60 : ℝ) 72,
                    HasDerivAt (fun y => (1 / u - cosd y) / sind y)
                      ((Real.pi / 180) * (1 - cosd x / u) / (sind x) ^ 2) x := by
                  intro x hx
                  have hs_pos : 0 < sind x := by
                    unfold sind deg; exact sin_pos_of_Ioo (by nlinarith only [Real.pi_pos, hx.1]) (by nlinarith only [Real.pi_pos, hx.2])
                  have hq := ((hasDerivAt_const x (1 / u)).sub (hasDerivAt_cosd x)).div (hasDerivAt_sind x) (ne_of_gt hs_pos)
                  convert hq using 1
                  have hpyth : (sind x) ^ 2 + (cosd x) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
                  congr 1
                  simp only [Pi.sub_apply]
                  conv_lhs => rw [show (1 : ℝ) - cosd x / u = (sind x) ^ 2 + (cosd x) ^ 2 - cosd x / u by rw [hpyth]]
                  ring
                apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 60 72)
                  (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
                  (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
                intro x hx; rw [interior_Icc] at hx
                apply div_nonneg _ (sq_nonneg _)
                have hc_le1 : cosd x ≤ 1 := Real.cos_le_one _
                have hdiv : cosd x / u ≤ 1 := by rw [div_le_one (by linarith only [hu1527])]; linarith only [hc_le1, hu1527]
                nlinarith only [Real.pi_pos, hdiv]
              have hle72 := hmono_a ⟨le_of_lt ha60, ha72⟩ ⟨by norm_num, le_rfl⟩ ha72
              dsimp only at hle72
              have hinv_u : 1 / u ≤ 1 / 1.527 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hu1527
              have hc72 := cosd_72_gt; have hs72 := sind_72_gt
              have h72 : (1 / u - cosd 72) / sind 72 < 0.375 := by
                rw [div_lt_iff₀ (by linarith only [hs72])]; nlinarith only [hinv_u, hc72, hs72]
              linarith only [hle72, h72]
            have hcot_eq : cotd ψ = (1 / u - cosd a) / sind a + (v - 1) / (u * sind a) := by
              have hsa_pos : 0 < sind a := by linarith only [hsa_ge, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
              have h1 : sind a * cotd ψ = v / u - cosd a := by linarith only [hvu_cot]
              have h2 : cotd ψ = (v / u - cosd a) / sind a := by
                rw [eq_div_iff (ne_of_gt hsa_pos)]; linarith only [h1]
              rw [h2]; field_simp [ne_of_gt hsa_pos, (by linarith only [hu1527] : u ≠ 0)]; ring
            have hslope : (180 / Real.pi) * (1 / (u * sind a)) ≤ 43.5 := by
              have hpi := pi_gt_314159; have h3 := sqrt3_gt
              have hden : 1.527 * (1.73205 / 2) < u * sind a := by nlinarith only [hu1527, hsa_ge, h3]
              have h1 : (180 / Real.pi) * (1 / (u * sind a)) = 180 / (Real.pi * (u * sind a)) := by ring
              rw [h1, div_le_iff₀ (by nlinarith only [Real.pi_pos, hden])]
              nlinarith only [hpi, hden]
            have hdiff_cot : cotd ψ - cotd 69 ≤ (v - 1) / (u * sind a) := by linarith only [hcot_eq, hbase_le, hcot69]
            have hmul_pi : (69 - ψ) ≤ (180 / Real.pi) * (cotd ψ - cotd 69) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
              have hscale : (Real.pi / 180) * (69 - ψ) ≤ cotd ψ - cotd 69 := by linarith only [hmvt]
              nlinarith only [hscale]
            have hfinal : (180 / Real.pi) * ((v - 1) / (u * sind a)) =
                ((180 / Real.pi) * (1 / (u * sind a))) * (v - 1) := by ring
            have h180pos : 0 ≤ 180 / Real.pi := by have := Real.pi_pos; positivity
            nlinarith only [hmul_pi, hdiff_cot, hfinal, hslope, h180pos, hv1]
        have hP_ub : P ≤ 15 + 72.5 * (v - 1) := by
          have hP_eq : P = 30 * ρ := by dsimp only [ρ]; ring
          linarith only [hψ_le', hψ_lb, hP_eq]
        have h1st_lb : 76 * (v - 1) ≤ 100 * bConst * sind a * (u * v - mFun d a) := by
          have hv_fac : v - 1 / v = (v - 1) * (1 + 1 / v) := by field_simp [(by linarith only [hv1] : v ≠ 0)]; ring
          have h1v : 1 + 1 / 1.3 ≤ 1 + 1 / v := by
            have hinv := div_le_div_of_nonneg_left zero_le_one (by linarith only [hv1]) (le_of_lt hv13)
            linarith only [hinv]
          have h50 : (50 : ℝ) * 0.87 * (1 + 1 / 1.3) > 76 := by norm_num
          have hstep : 50 * 0.87 * (1 + 1 / 1.3) * (v - 1) ≤
              50 * bConst * sind a * (u - 1 / u) * (v - 1 / v) := by
            rw [hv_fac]
            have h1 : 50 * 0.87 ≤ 50 * bConst * sind a * (u - 1 / u) := by nlinarith only [h50_ge, hu_sub_inv]
            have h2 : (1 + 1 / 1.3) * (v - 1) ≤ (v - 1) * (1 + 1 / v) := by nlinarith only [h1v, hv1]
            nlinarith only [h1, h2, hv1]
          nlinarith only [h50, hstep, hfirst_lb, hv1]
        linarith only [hP_ub, h1st_lb, h2nd, hv1]

end Conjectures.ArxivProblems.TriangularMinusOneAux
