import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Conjectures.ArxivProblems.TriangularMinusOne.NumericBounds

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Foundations for Lemma 3.2 (facebound) and Appendix E of the Erdős–Oler conjecture proof:
definitions of H, g, g_+, p; convexity & monotonicity; Delaunay pairing (p + p' ≥ 0);
boundary edge bound; linear-program vertex reduction (eq:W5); and obtuse/right-triangle
cases (eq:W6). Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real

/-! ### Core functions H, b, g, g_+, p (Section 3) -/

noncomputable def Hfun (x : ℝ) : ℝ := 15 * min (x - 1) 1

noncomputable def bConst : ℝ := 2 / Real.sqrt 3

noncomputable def gFun (t : ℝ) : ℝ := 115 + t - 100 * bConst * cosd t

noncomputable def gPlus (t : ℝ) : ℝ := max 0 (gFun t)

noncomputable def pFun (x θ : ℝ) : ℝ :=
  if 90 < θ then -gPlus (θ - 90)
  else gPlus (min (90 - θ) (arcsind (min 1 (max 0 (x - 2)) / 2)))

lemma bConst_pos : 0 < bConst := by
  unfold bConst; positivity

lemma bConst_bounds : (1.1546 : ℝ) < bConst ∧ bConst < (1.1548 : ℝ) := by
  unfold bConst
  have h1 := sqrt3_gt
  have h2 := sqrt3_lt
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

lemma Hfun_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Hfun x := by
  unfold Hfun
  have h : 0 ≤ min (x - 1) 1 := le_min (by linarith) (by norm_num)
  linarith

lemma Hfun_le_15 (x : ℝ) : Hfun x ≤ 15 := by
  unfold Hfun
  have h : min (x - 1) 1 ≤ 1 := min_le_right _ _
  linarith

lemma Hfun_of_le_two {x : ℝ} (hx : x ≤ 2) : Hfun x = 15 * (x - 1) := by
  unfold Hfun; rw [min_eq_left (by linarith)]

lemma Hfun_of_ge_two {x : ℝ} (hx : 2 ≤ x) : Hfun x = 15 := by
  unfold Hfun; rw [min_eq_right (by linarith)]; ring

/-! ### Convexity/concavity from monotone/antitone derivative -/

lemma convexOn_of_hasDerivWithinAt_mono {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f D)
    (hf' : ∀ x ∈ interior D, HasDerivWithinAt f (f' x) (interior D) x)
    (hmono : MonotoneOn f' (interior D)) : ConvexOn ℝ D f := by
  have hdiff : DifferentiableOn ℝ f (interior D) := fun x hx => (hf' x hx).differentiableWithinAt
  have heq : ∀ x ∈ interior D, deriv f x = f' x := fun x hx =>
    ((hf' x hx).hasDerivAt (isOpen_interior.mem_nhds hx)).deriv
  exact MonotoneOn.convexOn_of_deriv hD hf hdiff (fun x hx y hy hxy => by
    rw [heq x hx, heq y hy]; exact hmono hx hy hxy)

lemma concaveOn_of_hasDerivWithinAt_anti {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f D)
    (hf' : ∀ x ∈ interior D, HasDerivWithinAt f (f' x) (interior D) x)
    (hanti : AntitoneOn f' (interior D)) : ConcaveOn ℝ D f := by
  have hdiff : DifferentiableOn ℝ f (interior D) := fun x hx => (hf' x hx).differentiableWithinAt
  have heq : ∀ x ∈ interior D, deriv f x = f' x := fun x hx =>
    ((hf' x hx).hasDerivAt (isOpen_interior.mem_nhds hx)).deriv
  exact AntitoneOn.concaveOn_of_deriv hD hf hdiff (fun x hx y hy hxy => by
    rw [heq x hx, heq y hy]; exact hanti hx hy hxy)

/-! ### Derivatives, monotonicity, and convexity of g and g_+ on [0, 30] -/

lemma hasDerivAt_deg (t : ℝ) : HasDerivAt deg (Real.pi / 180) t := by
  unfold deg
  simpa using ((hasDerivAt_id' t).mul_const Real.pi).div_const 180

lemma hasDerivAt_cosd (t : ℝ) : HasDerivAt cosd (-(Real.pi / 180) * sind t) t := by
  have h := (Real.hasDerivAt_cos (deg t)).comp t (hasDerivAt_deg t)
  have heq : (Real.cos ∘ deg) = cosd := rfl
  rw [heq] at h
  convert h using 1
  unfold sind; ring

lemma hasDerivAt_sind (t : ℝ) : HasDerivAt sind ((Real.pi / 180) * cosd t) t := by
  have h := (Real.hasDerivAt_sin (deg t)).comp t (hasDerivAt_deg t)
  have heq : (Real.sin ∘ deg) = sind := rfl
  rw [heq] at h
  convert h using 1
  unfold cosd; ring

lemma hasDerivAt_gFun (t : ℝ) :
    HasDerivAt gFun (1 + 100 * bConst * (Real.pi / 180) * sind t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 115 + s) (0 + 1) t :=
    (hasDerivAt_const t (115 : ℝ)).add (hasDerivAt_id' t)
  have h2 := (hasDerivAt_cosd t).const_mul (100 * bConst)
  have h3 : HasDerivAt gFun ((0 + 1) - 100 * bConst * (-(Real.pi / 180) * sind t)) t :=
    h1.sub h2
  convert h3 using 1
  ring

lemma hasDerivAt_gFun' (t : ℝ) :
    HasDerivAt (fun s => 1 + 100 * bConst * (Real.pi / 180) * sind s)
      (100 * bConst * (Real.pi / 180) ^ 2 * cosd t) t := by
  have h := (hasDerivAt_sind t).const_mul (100 * bConst * (Real.pi / 180))
  convert (hasDerivAt_const t (1 : ℝ)).add h using 1
  ring

lemma gFun_zero_neg : gFun 0 < 0 := by
  unfold gFun cosd deg
  simp only [zero_mul, zero_div, Real.cos_zero, mul_one, add_zero]
  have hb := bConst_bounds.1
  linarith

lemma gPlus_zero : gPlus 0 = 0 := by
  unfold gPlus
  exact max_eq_left (le_of_lt gFun_zero_neg)

lemma gFun_thirty : gFun 30 = 45 := by
  unfold gFun bConst cosd deg
  have h30 : (30 : ℝ) * Real.pi / 180 = Real.pi / 6 := by ring
  rw [h30, Real.cos_pi_div_six]
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  ring

lemma gPlus_thirty : gPlus 30 = 45 := by
  unfold gPlus; rw [gFun_thirty]; norm_num

lemma gFun_monotone_Icc : MonotoneOn gFun (Set.Icc 0 30) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 30)
    (fun y _ => (hasDerivAt_gFun y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_gFun y).hasDerivWithinAt)
  intro y hy
  rw [interior_Icc] at hy
  have hsin : 0 ≤ sind y := by
    unfold sind deg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have := Real.pi_pos; nlinarith [hy.1]
    · have := Real.pi_pos; nlinarith [hy.2]
  have hb := bConst_pos
  have hpi := Real.pi_pos
  have hterm : 0 ≤ 100 * bConst * (Real.pi / 180) * sind y := by positivity
  linarith

lemma gPlus_monotone_Icc : MonotoneOn gPlus (Set.Icc 0 30) := by
  intro x hx y hy hxy
  unfold gPlus
  exact max_le_max le_rfl (gFun_monotone_Icc hx hy hxy)

lemma gFun_convex_Icc : ConvexOn ℝ (Set.Icc 0 30) gFun := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 30)
    (fun y _ => (hasDerivAt_gFun y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_gFun y).hasDerivWithinAt)
    (fun y _ => (hasDerivAt_gFun' y).hasDerivWithinAt)
  intro y hy
  rw [interior_Icc] at hy
  have hcos : 0 ≤ cosd y := by
    unfold cosd deg
    apply Real.cos_nonneg_of_mem_Icc
    have hpi := Real.pi_pos
    constructor <;> nlinarith [hy.1, hy.2]
  have hb := bConst_pos
  have hpi := Real.pi_pos
  positivity

lemma gPlus_convex_Icc : ConvexOn ℝ (Set.Icc 0 30) gPlus := by
  refine ⟨convex_Icc 0 30, fun x hx y hy a b ha hb hab => ?_⟩
  unfold gPlus
  apply max_le
  · have h1 : 0 ≤ max 0 (gFun x) := le_max_left _ _
    have h2 : 0 ≤ max 0 (gFun y) := le_max_left _ _
    simp only [smul_eq_mul]
    nlinarith
  · have hcvx := gFun_convex_Icc.2 hx hy ha hb hab
    have h1 : gFun x ≤ max 0 (gFun x) := le_max_right _ _
    have h2 : gFun y ≤ max 0 (gFun y) := le_max_right _ _
    simp only [smul_eq_mul] at hcvx ⊢
    nlinarith

lemma gPlus_nonneg (t : ℝ) : 0 ≤ gPlus t := le_max_left _ _

lemma gPlus_le_45 {t : ℝ} (ht0 : 0 ≤ t) (ht30 : t ≤ 30) : gPlus t ≤ 45 := by
  calc gPlus t ≤ gPlus 30 := gPlus_monotone_Icc ⟨ht0, ht30⟩ ⟨by norm_num, le_rfl⟩ ht30
    _ = 45 := gPlus_thirty

/-! ### Convexity of `v ↦ g_+(arcsind(v/2))` on `[0, 1]` and bounds on `p` -/

lemma arcsind_zero : arcsind 0 = 0 := by
  unfold arcsind; simp

lemma arcsind_half : arcsind (1 / 2 : ℝ) = 30 := by
  unfold arcsind
  have h : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [h]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  norm_num

lemma arcsind_half_bounds {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ arcsind (v / 2) ∧ arcsind (v / 2) ≤ 30 := by
  have hpi := Real.pi_pos
  constructor
  · unfold arcsind
    have : 0 ≤ Real.arcsin (v / 2) := Real.arcsin_nonneg.mpr (by linarith)
    positivity
  · rw [← arcsind_half]
    unfold arcsind
    have hmono : Real.arcsin (v / 2) ≤ Real.arcsin (1 / 2) :=
      Real.arcsin_le_arcsin (by linarith)
    have : Real.arcsin (v / 2) * 180 ≤ Real.arcsin (1 / 2) * 180 := by linarith
    exact div_le_div_of_nonneg_right this (le_of_lt hpi)

/-- `gFun (arcsind (v / 2))` is convex on `[0, 1]` because its composition of convex increasing
`gFun` with convex `arcsind(v/2)` (which has second derivative `> 0` on `(0, 1)`). -/
lemma arcsind_half_convex_Icc : ConvexOn ℝ (Set.Icc 0 1) (fun v => arcsind (v / 2)) := by
  -- First derivative: (180 / (2π)) * (1 - (v/2)^2)^(-1/2)
  -- Since (v/2)^2 is increasing on [0, 1], 1 - (v/2)^2 is positive and decreasing,
  -- so its inverse sqrt is increasing on (0, 1)!
  have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => arcsind (s / 2))
        ((90 / Real.pi) / Real.sqrt (1 - (v / 2) ^ 2)) v := by
    intro v hv
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) v := by
      simpa using (hasDerivAt_id' v).div_const 2
    have h2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (v / 2) ^ 2)) (v / 2) :=
      Real.hasDerivAt_arcsin (by linarith [hv.1]) (by linarith [hv.2])
    have h3 := ((h2.comp v h1).mul_const 180).div_const Real.pi
    have heq : (fun x => (Real.arcsin ∘ fun s : ℝ => s / 2) x * 180 / Real.pi) =
        (fun s => arcsind (s / 2)) := rfl
    rw [heq] at h3
    convert h3 using 1
    ring
  apply convexOn_of_hasDerivWithinAt_mono (convex_Icc 0 1)
  · intro v hv
    unfold arcsind
    exact (((Real.continuous_arcsin.comp (continuous_id.div_const 2)).mul continuous_const).div_const
      Real.pi).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    exact (hderiv v hv).hasDerivWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    have hpi := Real.pi_pos
    have h90 : 0 < 90 / Real.pi := by positivity
    have hx_pos : 0 < 1 - (x / 2) ^ 2 := by nlinarith [hx.1, hx.2]
    have hy_pos : 0 < 1 - (y / 2) ^ 2 := by nlinarith [hy.1, hy.2]
    have hle : 1 - (y / 2) ^ 2 ≤ 1 - (x / 2) ^ 2 := by nlinarith [hx.1, hy.2]
    have hsq : Real.sqrt (1 - (y / 2) ^ 2) ≤ Real.sqrt (1 - (x / 2) ^ 2) := Real.sqrt_le_sqrt hle
    exact div_le_div_of_nonneg_left (le_of_lt h90) (Real.sqrt_pos.mpr hy_pos) hsq

lemma gPlus_arcsind_half_convex_Icc :
    ConvexOn ℝ (Set.Icc 0 1) (fun v => gPlus (arcsind (v / 2))) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := arcsind_half_convex_Icc.2 hx hy ha hb hab
  have hax := arcsind_half_bounds hx.1 hx.2
  have hay := arcsind_half_bounds hy.1 hy.2
  have hcomb_mem : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  have hac := arcsind_half_bounds hcomb_mem.1 hcomb_mem.2
  have hlin_mem : a • arcsind (x / 2) + b • arcsind (y / 2) ∈ Set.Icc (0 : ℝ) 30 :=
    convex_Icc 0 30 hax hay ha hb hab
  calc gPlus (arcsind ((a • x + b • y) / 2))
      ≤ gPlus (a • arcsind (x / 2) + b • arcsind (y / 2)) :=
        gPlus_monotone_Icc hac hlin_mem h1
    _ ≤ a • gPlus (arcsind (x / 2)) + b • gPlus (arcsind (y / 2)) :=
        gPlus_convex_Icc.2 hax hay ha hb hab

lemma gPlus_arcsind_half_le_45_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    gPlus (arcsind (v / 2)) ≤ 45 * v := by
  have hcvx := gPlus_arcsind_half_convex_Icc.2
    (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    (by linarith : 0 ≤ 1 - v) hv0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_div, arcsind_zero, gPlus_zero,
    arcsind_half, gPlus_thirty] at hcvx
  linarith

lemma pFun_eq_zero_of_le_two {x θ : ℝ} (hx : x ≤ 2) (hθ : θ ≤ 90) : pFun x θ = 0 := by
  unfold pFun
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hθ))]
  have hmax : max 0 (x - 2) = 0 := max_eq_left (by linarith)
  rw [hmax, min_eq_right (by norm_num : (0 : ℝ) ≤ 1), zero_div, arcsind_zero]
  have hmin : min (90 - θ) 0 = 0 := min_eq_right (by linarith)
  rw [hmin, gPlus_zero]

/-- If `θ > 90` and `x ≥ 2 + 2 sind (θ - 90)` (which holds by law of cosines when sides `≥ 1`),
then `|p(x, θ)| ≤ 45 * min 1 (max 0 (x - 2))`. -/
lemma abs_pFun_le {x θ : ℝ} (hθ30 : 30 ≤ θ) (hθ120 : θ ≤ 120)
    (hobt : 90 < θ → 2 + 2 * sind (θ - 90) ≤ x) :
    |pFun x θ| ≤ 45 * min 1 (max 0 (x - 2)) := by
  set v := min 1 (max 0 (x - 2))
  have hv0 : 0 ≤ v := le_min (by norm_num) (le_max_left _ _)
  have hv1 : v ≤ 1 := min_le_left _ _
  unfold pFun
  split_ifs with h90
  · rw [abs_neg, abs_of_nonneg (gPlus_nonneg _)]
    have ht0 : 0 ≤ θ - 90 := by linarith
    have ht30 : θ - 90 ≤ 30 := by linarith
    have hs_le : sind (θ - 90) ≤ 1 / 2 := by
      have h1 : sind (θ - 90) ≤ sind 30 := by
        unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg ht0, Real.pi_pos])
          (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
      have h30 : sind 30 = 1 / 2 := by
        unfold sind deg
        rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
      linarith
    have h2s_le_v : 2 * sind (θ - 90) ≤ v := by
      apply le_min (by linarith)
      exact le_trans (by linarith [hobt h90]) (le_max_right 0 (x - 2))
    have hth_eq : θ - 90 = arcsind (sind (θ - 90)) := by
      unfold arcsind sind deg
      have h1 : -(Real.pi / 2) ≤ (θ - 90) * Real.pi / 180 := by nlinarith [Real.pi_pos]
      have h2 : (θ - 90) * Real.pi / 180 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      rw [Real.arcsin_sin h1 h2]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi]
    have hle_arc : θ - 90 ≤ arcsind (v / 2) := by
      rw [hth_eq]
      unfold arcsind
      have hpi := Real.pi_pos
      apply div_le_div_of_nonneg_right _ (le_of_lt hpi)
      have hm : Real.arcsin (sind (θ - 90)) ≤ Real.arcsin (v / 2) :=
        Real.arcsin_le_arcsin (by linarith)
      linarith
    calc gPlus (θ - 90) ≤ gPlus (arcsind (v / 2)) :=
          gPlus_monotone_Icc ⟨ht0, ht30⟩ (arcsind_half_bounds hv0 hv1) hle_arc
      _ ≤ 45 * v := gPlus_arcsind_half_le_45_mul hv0 hv1
  · rw [abs_of_nonneg (gPlus_nonneg _)]
    have hle : min (90 - θ) (arcsind (v / 2)) ≤ arcsind (v / 2) := min_le_right _ _
    have hmin0 : 0 ≤ min (90 - θ) (arcsind (v / 2)) :=
      le_min (by linarith) (arcsind_half_bounds hv0 hv1).1
    have hmin30 : min (90 - θ) (arcsind (v / 2)) ≤ 30 :=
      le_trans hle (arcsind_half_bounds hv0 hv1).2
    calc gPlus (min (90 - θ) (arcsind (v / 2)))
        ≤ gPlus (arcsind (v / 2)) := gPlus_monotone_Icc ⟨hmin0, hmin30⟩ (arcsind_half_bounds hv0 hv1) hle
      _ ≤ 45 * v := gPlus_arcsind_half_le_45_mul hv0 hv1

/-- Delaunay interior edge pairing: if `θ₁ + θ₂ ≤ 180` and obtuse edges satisfy `x ≥ 2 + 2 sind (θ - 90)`,
then `p(x, θ₁) + p(x, θ₂) ≥ 0`. -/
lemma pFun_pair_nonneg {x θ₁ θ₂ : ℝ} (hsum : θ₁ + θ₂ ≤ 180)
    (_h1 : 30 ≤ θ₁) (_h2 : 30 ≤ θ₂) (h1' : θ₁ ≤ 120) (h2' : θ₂ ≤ 120)
    (hobt1 : 90 < θ₁ → 2 + 2 * sind (θ₁ - 90) ≤ x)
    (hobt2 : 90 < θ₂ → 2 + 2 * sind (θ₂ - 90) ≤ x) :
    0 ≤ pFun x θ₁ + pFun x θ₂ := by
  have haux : ∀ {a b : ℝ}, 90 < a → a ≤ 120 → a + b ≤ 180 →
      2 + 2 * sind (a - 90) ≤ x → 0 ≤ pFun x a + pFun x b := by
    intro a b ha90 ha120 hab hxa
    have hb90 : ¬ (90 < b) := by linarith
    unfold pFun
    simp only [ha90, hb90, ↓reduceIte]
    have ht0 : 0 ≤ a - 90 := by linarith
    have ht30 : a - 90 ≤ 30 := by linarith
    have hle1 : a - 90 ≤ 90 - b := by linarith
    set v := min 1 (max 0 (x - 2))
    have hv0 : 0 ≤ v := le_min (by norm_num) (le_max_left _ _)
    have hv1 : v ≤ 1 := min_le_left _ _
    have hs_le : sind (a - 90) ≤ 1 / 2 := by
      have h1' : sind (a - 90) ≤ sind 30 := by
        unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg ht0, Real.pi_pos])
          (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
      have h30 : sind 30 = 1 / 2 := by
        unfold sind deg
        rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
      linarith
    have h2s_le_v : 2 * sind (a - 90) ≤ v :=
      le_min (by linarith) (le_trans (by linarith) (le_max_right 0 (x - 2)))
    have hth_eq : a - 90 = arcsind (sind (a - 90)) := by
      unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi]
    have hle2 : a - 90 ≤ arcsind (v / 2) := by
      rw [hth_eq]; unfold arcsind
      have hpi := Real.pi_pos
      apply div_le_div_of_nonneg_right _ (le_of_lt hpi)
      have := Real.arcsin_le_arcsin (by linarith : sind (a - 90) ≤ v / 2)
      linarith
    have hle_min : a - 90 ≤ min (90 - b) (arcsind (v / 2)) := le_min hle1 hle2
    have hm_le30 : min (90 - b) (arcsind (v / 2)) ≤ 30 :=
      le_trans (min_le_right _ _) (arcsind_half_bounds hv0 hv1).2
    have hmono := gPlus_monotone_Icc ⟨ht0, ht30⟩ ⟨by linarith, hm_le30⟩ hle_min
    linarith
  by_cases ha : 90 < θ₁
  · exact haux ha h1' hsum (hobt1 ha)
  · by_cases hb : 90 < θ₂
    · rw [add_comm]
      exact haux hb h2' (by linarith) (hobt2 hb)
    · unfold pFun
      simp only [ha, hb, ↓reduceIte]
      linarith [gPlus_nonneg (min (90 - θ₁) (arcsind (min 1 (max 0 (x - 2)) / 2))),
                gPlus_nonneg (min (90 - θ₂) (arcsind (min 1 (max 0 (x - 2)) / 2)))]

/-- Boundary edge loss bound (Proof of Lemma 3.1 & eq:Q1):
`H(x) + 45 * min 1 (max 0 (x - 2)) ≤ 100 * (√x - 1)` for all `x ≥ 1`. -/
lemma boundary_loss_le {x : ℝ} (hx : 1 ≤ x) :
    Hfun x + 45 * min 1 (max 0 (x - 2)) ≤ 100 * (Real.sqrt x - 1) := by
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsqx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
  by_cases h2 : x ≤ 2
  · rw [Hfun_of_le_two h2, max_eq_left (by linarith), min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    -- Need 15(x - 1) ≤ 100(√x - 1) ⇔ 15(√x + 1)(√x - 1) ≤ 100(√x - 1), and √x ≤ √2 < 2 so 15(√x + 1) ≤ 45 ≤ 100!
    have hsx_ge1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
    have hsx_le2 : Real.sqrt x ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [hsqx, hsx_ge1, hsx_le2]
  · push Not at h2
    rw [Hfun_of_ge_two (le_of_lt h2), max_eq_right (by linarith)]
    by_cases h3 : x ≤ 3
    · rw [min_eq_right (by linarith)]
      -- Need 15 + 45(x - 2) = 45 x - 75 ≤ 100(√x - 1) ⇔ 45 x + 25 ≤ 100 √x!
      -- Check: 100 √x - (45 x + 25) = 100 s - 45 s^2 - 25 = -45(s - √2)(s - √3) + ...
      -- Actually factor: 100 s - 45 s^2 - 25 = 5 (20 s - 9 s^2 - 5)
      -- At s = √2: 20√2 - 18 - 5 = 20√2 - 23 > 20*1.4142 - 23 = 5.284 > 0!
      -- At s = √3: 20√3 - 27 - 5 = 20√3 - 32 > 20*1.73205 - 32 = 2.641 > 0!
      -- Since 20 s - 9 s^2 - 5 is concave in s, it's ≥ min(f(√2), f(√3)) > 0 on [√2, √3]!
      have hs2 : Real.sqrt 2 ≤ Real.sqrt x := Real.sqrt_le_sqrt (le_of_lt h2)
      have hs3 : Real.sqrt x ≤ Real.sqrt 3 := Real.sqrt_le_sqrt h3
      have h2gt := sqrt2_gt
      have h3lt := sqrt3_lt
      -- Even simpler: (Real.sqrt x - 1.41) * (1.74 - Real.sqrt x) ≥ 0 ⇒ s^2 ≤ 3.15 s - 2.4534
      -- ⇒ 45 s^2 + 25 ≤ 141.75 s - 85.403; wait at s=1.41: 45*1.9881+25=114.46 < 141!
      -- Direct: (s - 1.4) * (1.75 - s) ≥ 0 ⇒ s^2 ≤ 3.15 s - 2.45 ⇒ 9 s^2 + 5 ≤ 28.35 s - 17.05
      -- Need 9 s^2 + 5 ≤ 20 s; check (9 s - 10)^2 ≤ 55!
      -- Since 1.4142 < s < 1.7321, 9s - 10 ∈ (2.72, 5.59), so (9s - 10)^2 < 5.6^2 = 31.36 < 55!!
      have hmid : (9 * Real.sqrt x - 10) ^ 2 ≤ 55 := by
        have hlo : 0 ≤ 9 * Real.sqrt x - 10 := by linarith
        have hhi : 9 * Real.sqrt x - 10 ≤ 6 := by linarith
        nlinarith
      nlinarith [hsqx, hmid]
    · push Not at h3
      rw [min_eq_left (by linarith)]
      -- Need 15 + 45 = 60 ≤ 100(√x - 1) ⇔ 1.6 ≤ √x ⇔ 2.56 ≤ x, immediate from 3 < x!
      have h16 : (1.6 : ℝ) ≤ Real.sqrt x := by
        have := sqrt_gt_of_sq_lt (a := 1.6) (x := x) (by norm_num) (by linarith)
        exact le_of_lt this
      linarith

lemma abs_pFun_le_62_sub_one {x θ : ℝ} (hx : 1 ≤ x) (hθ30 : 30 ≤ θ) (hθ120 : θ ≤ 120)
    (hobt : 90 < θ → 2 + 2 * sind (θ - 90) ≤ x) :
    |pFun x θ| ≤ 62 * (Real.sqrt x - 1) := by
  have h1 := abs_pFun_le hθ30 hθ120 hobt
  have hsqx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
  by_cases h2 : x ≤ 2
  · rw [max_eq_left (by linarith), min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at h1
    have hs1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
    linarith
  · push Not at h2
    rw [max_eq_right (by linarith)] at h1
    by_cases h3 : x ≤ 3
    · rw [min_eq_right (by linarith)] at h1
      -- Need 45(x - 2) ≤ 62(√x - 1) ⇔ 45 s^2 - 62 s - 28 ≤ 0 on [√2, √3]!
      -- At s = √3: 45*3 - 62*1.73205 - 28 = 135 - 107.387 - 28 = -0.387 < 0!
      -- At s = √2: 45*2 - 62*1.4142 - 28 = 90 - 87.68 - 28 = -25.68 < 0!
      -- Convex in s, so max on [√2, √3] is at endpoints! Check (s - √2)*(s - √3) ≤ 0:
      have hs2 : Real.sqrt 2 ≤ Real.sqrt x := Real.sqrt_le_sqrt (le_of_lt h2)
      have hs3 : Real.sqrt x ≤ Real.sqrt 3 := Real.sqrt_le_sqrt h3
      have hprod : (Real.sqrt x - Real.sqrt 2) * (Real.sqrt x - Real.sqrt 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2gt := sqrt2_gt
      have h3gt := sqrt3_gt
      have h2lt := sqrt2_lt
      have h3lt := sqrt3_lt
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      -- 45 s^2 ≤ 45 (√2 + √3) s - 45 √2 √3; check against 62 s + 28 at √2 and √3:
      -- Direct: let s = √x. Since 45*1.73206 < 77.943 and ... wait: 45*s^2 - 62*s - 28:
      -- 45*(s - 1.4)*(s - 1.733) = 45*s^2 - 140.985*s + 109.179 ≤ 0!
      -- Compare: (45 s^2 - 62 s - 28) - 45(s - √2)(s - √3)
      --   = (45(√2 + √3) - 62) s - (28 + 45 √6)
      -- Since 45(√2 + √3) - 62 > 0, max at s = √3:
      --   45(√6 + 3) - 62√3 - 28 - 45√6 = 107 - 62√3 < 107 - 62*1.73205 = -0.3871 < 0!!
      have hlin : (45 * (Real.sqrt 2 + Real.sqrt 3) - 62) * Real.sqrt x -
          (28 + 45 * (Real.sqrt 2 * Real.sqrt 3)) ≤ 0 := by
        have hc : 0 ≤ 45 * (Real.sqrt 2 + Real.sqrt 3) - 62 := by linarith
        calc (45 * (Real.sqrt 2 + Real.sqrt 3) - 62) * Real.sqrt x -
              (28 + 45 * (Real.sqrt 2 * Real.sqrt 3))
            ≤ (45 * (Real.sqrt 2 + Real.sqrt 3) - 62) * Real.sqrt 3 -
              (28 + 45 * (Real.sqrt 2 * Real.sqrt 3)) := by nlinarith
          _ = 45 * (Real.sqrt 3) ^ 2 - 62 * Real.sqrt 3 - 28 := by ring
          _ ≤ 0 := by nlinarith [hsq3, h3gt]
      nlinarith [hsqx, hprod, hlin]
    · push Not at h3
      rw [min_eq_left (by linarith)] at h1
      -- Need 45 ≤ 62(√x - 1) ⇔ 107/62 ≤ √x, and 107/62 < 1.726 < 1.73205 < √3 < √x!
      have hs3 : Real.sqrt 3 ≤ Real.sqrt x := Real.sqrt_le_sqrt (le_of_lt h3)
      linarith [sqrt3_gt]

/-! ### Linear-program vertex reduction (eq:W5) -/

/-- Exact vertex maximum bound (eq:W5) for `L - H_Σ` over all face-admissible weights. -/
lemma face_weight_vertex_bound
    (θ₀ θ₁ θ₂ H₀ H₁ H₂ a₀ a₁ a₂ M : ℝ)
    (hsum : θ₀ + θ₁ + θ₂ = 180)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2)
    (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2)
    (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2)
    (hM0 : 0 ≤ M)
    (h01 : (2 / 3 : ℝ) * (θ₀ - θ₁) - 2 * H₀ ≤ M)
    (h02 : (2 / 3 : ℝ) * (θ₀ - θ₂) - 2 * H₀ ≤ M)
    (h10 : (2 / 3 : ℝ) * (θ₁ - θ₀) - 2 * H₁ ≤ M)
    (h12 : (2 / 3 : ℝ) * (θ₁ - θ₂) - 2 * H₁ ≤ M)
    (h20 : (2 / 3 : ℝ) * (θ₂ - θ₀) - 2 * H₂ ≤ M)
    (h21 : (2 / 3 : ℝ) * (θ₂ - θ₁) - 2 * H₂ ≤ M)
    (hJ0 : 2 * (60 - θ₀) - 2 * (H₁ + H₂) ≤ M)
    (hJ1 : 2 * (60 - θ₁) - 2 * (H₀ + H₂) ≤ M)
    (hJ2 : 2 * (60 - θ₂) - 2 * (H₀ + H₁) ≤ M) :
    let q₀ := a₁ + a₂ - 2 * a₀
    let q₁ := a₂ + a₀ - 2 * a₁
    let q₂ := a₀ + a₁ - 2 * a₂
    let Q := a₀ * (60 - θ₀) + a₁ * (60 - θ₁) + a₂ * (60 - θ₂)
    Q - max 0 q₀ * H₀ - max 0 q₁ * H₁ - max 0 q₂ * H₂ ≤ M := by
  dsimp only
  set q₀ := a₁ + a₂ - 2 * a₀
  set q₁ := a₂ + a₀ - 2 * a₁
  set q₂ := a₀ + a₁ - 2 * a₂
  have hqsum : q₀ + q₁ + q₂ = 0 := by ring
  have hQ : a₀ * (60 - θ₀) + a₁ * (60 - θ₁) + a₂ * (60 - θ₂) =
      (q₀ * θ₀ + q₁ * θ₁ + q₂ * θ₂) / 3 := by
    have h1 : a₀ * (60 - θ₀) + a₁ * (60 - θ₁) + a₂ * (60 - θ₂) -
        (q₀ * θ₀ + q₁ * θ₁ + q₂ * θ₂) / 3 =
        (a₀ + a₁ + a₂) * (180 - (θ₀ + θ₁ + θ₂)) / 3 := by ring
    rw [hsum] at h1
    linarith
  rw [hQ]
  -- Helper: when qA ≥ 0, qB ≥ 0, qC ≤ 0 with qA, qB ≤ 2 and qA + qB + qC = 0:
  -- Expression is qA/2 * (2/3 (θA - θC) - 2 HA) + qB/2 * (2/3 (θB - θC) - 2 HB)
  -- No! Even better: split into convex combination of (0,0), (2,0), (0,2), (2,2)!
  -- Notice for (2,2,-4): (2 θA + 2 θB - 4 θC)/3 - 2 HA - 2 HB = 2(60 - θC) - 2(HA + HB)!!
  have htwo_pos : ∀ {u v w tu tv tw Hu Hv Hw : ℝ},
      tu + tv + tw = 180 → u + v + w = 0 →
      0 ≤ u → u ≤ 2 → 0 ≤ v → v ≤ 2 → w ≤ 0 →
      0 ≤ M →
      (2 / 3 : ℝ) * (tu - tw) - 2 * Hu ≤ M →
      (2 / 3 : ℝ) * (tv - tw) - 2 * Hv ≤ M →
      2 * (60 - tw) - 2 * (Hu + Hv) ≤ M →
      (u * tu + v * tv + w * tw) / 3 - max 0 u * Hu - max 0 v * Hv - max 0 w * Hw ≤ M := by
    intro u v w tu tv tw Hu Hv Hw hts hqs hu0 hu2 hv0 hv2 hw0 h0 hA hB hAB
    rw [max_eq_right hu0, max_eq_right hv0, max_eq_left hw0, zero_mul, sub_zero]
    -- Write f(u, v) = (u/2)*A + (v/2)*B where A = 2/3(tu-tw) - 2 Hu, B = 2/3(tv-tw) - 2 Hv!
    -- Notice A + B = 2/3(tu + tv - 2 tw) - 2(Hu + Hv) = 2/3(180 - 3 tw) - 2(Hu + Hv) = 2(60 - tw) - 2(Hu + Hv)!!
    -- Since u/2 ∈ [0, 1] and v/2 ∈ [0, 1], f(u, v) is a convex combination of 0, A, B, A+B!!
    set A := (2 / 3 : ℝ) * (tu - tw) - 2 * Hu
    set B := (2 / 3 : ℝ) * (tv - tw) - 2 * Hv
    have hAB_eq : A + B = 2 * (60 - tw) - 2 * (Hu + Hv) := by
      dsimp only [A, B]; linarith
    have hf : (u * tu + v * tv + w * tw) / 3 - u * Hu - v * Hv = (u / 2) * A + (v / 2) * B := by
      dsimp only [A, B]
      have hw : w = -(u + v) := by linarith
      rw [hw]; ring
    rw [hf]
    -- Since u/2, v/2 ∈ [0, 1], (u/2) A + (v/2) B = (1 - u/2)(1 - v/2)*0 + (u/2)(1 - v/2)*A + (1 - u/2)(v/2)*B + (u/2)(v/2)*(A + B) ≤ M!
    have hcomb : (u / 2) * A + (v / 2) * B =
        (1 - u / 2) * (1 - v / 2) * 0 + (u / 2) * (1 - v / 2) * A +
        (1 - u / 2) * (v / 2) * B + (u / 2) * (v / 2) * (A + B) := by ring
    rw [hcomb]
    have h1 : 0 ≤ (1 - u / 2) * (1 - v / 2) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (u / 2) * (1 - v / 2) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (1 - u / 2) * (v / 2) := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ (u / 2) * (v / 2) := mul_nonneg (by linarith) (by linarith)
    have hm1 : (1 - u / 2) * (1 - v / 2) * 0 ≤ (1 - u / 2) * (1 - v / 2) * M :=
      mul_le_mul_of_nonneg_left h0 h1
    have hm2 : (u / 2) * (1 - v / 2) * A ≤ (u / 2) * (1 - v / 2) * M :=
      mul_le_mul_of_nonneg_left hA h2
    have hm3 : (1 - u / 2) * (v / 2) * B ≤ (1 - u / 2) * (v / 2) * M :=
      mul_le_mul_of_nonneg_left hB h3
    have hm4 : (u / 2) * (v / 2) * (A + B) ≤ (u / 2) * (v / 2) * M :=
      mul_le_mul_of_nonneg_left (by linarith) h4
    have hsum1 : (1 - u / 2) * (1 - v / 2) * M + (u / 2) * (1 - v / 2) * M +
        (1 - u / 2) * (v / 2) * M + (u / 2) * (v / 2) * M = M := by ring
    linarith
  have hone_pos : ∀ {u v w tu tv tw Hu Hv Hw : ℝ},
      u + v + w = 0 →
      0 ≤ u → u ≤ 2 → v ≤ 0 → w ≤ 0 →
      0 ≤ M →
      (2 / 3 : ℝ) * (tu - tv) - 2 * Hu ≤ M →
      (2 / 3 : ℝ) * (tu - tw) - 2 * Hu ≤ M →
      (u * tu + v * tv + w * tw) / 3 - max 0 u * Hu - max 0 v * Hv - max 0 w * Hw ≤ M := by
    intro u v w tu tv tw Hu Hv Hw hqs hu0 hu2 hv0 hw0 h0 hAv hAw
    rw [max_eq_right hu0, max_eq_left hv0, max_eq_left hw0, zero_mul, zero_mul, sub_zero, sub_zero]
    -- u = (-v) + (-w) with -v ≥ 0, -w ≥ 0, (-v) + (-w) = u ≤ 2!
    -- f = (-v/2) * (2/3 (tu - tv) - 2 Hu) + (-w/2) * (2/3 (tu - tw) - 2 Hu) + (1 - u/2) * 0 ≤ M!
    have hf : (u * tu + v * tv + w * tw) / 3 - u * Hu =
        (-v / 2) * ((2 / 3 : ℝ) * (tu - tv) - 2 * Hu) +
        (-w / 2) * ((2 / 3 : ℝ) * (tu - tw) - 2 * Hu) +
        (1 - u / 2) * 0 := by
      have hu : u = -v - w := by linarith
      rw [hu]; ring
    rw [hf]
    nlinarith
  -- Case split on signs of q₀, q₁, q₂:
  by_cases s0 : 0 ≤ q₀
  · by_cases s1 : 0 ≤ q₁
    · have s2 : q₂ ≤ 0 := by linarith
      exact htwo_pos hsum hqsum s0 hq0 s1 hq1 s2 hM0 h02 h12 hJ2
    · push Not at s1
      by_cases s2 : 0 ≤ q₂
      · have h := htwo_pos (u := q₀) (v := q₂) (w := q₁) (tu := θ₀) (tv := θ₂) (tw := θ₁)
          (Hu := H₀) (Hv := H₂) (Hw := H₁) (by linarith) (by linarith) s0 hq0 s2 hq2 (le_of_lt s1)
          hM0 h01 h21 (by linarith [hJ1])
        linarith
      · push Not at s2
        exact hone_pos hqsum s0 hq0 (le_of_lt s1) (le_of_lt s2) hM0 h01 h02
  · push Not at s0
    by_cases s1 : 0 ≤ q₁
    · by_cases s2 : 0 ≤ q₂
      · have h := htwo_pos (u := q₁) (v := q₂) (w := q₀) (tu := θ₁) (tv := θ₂) (tw := θ₀)
          (Hu := H₁) (Hv := H₂) (Hw := H₀) (by linarith) (by linarith) s1 hq1 s2 hq2 (le_of_lt s0)
          hM0 h10 h20 (by linarith [hJ0])
        linarith
      · push Not at s2
        have h := hone_pos (u := q₁) (v := q₀) (w := q₂) (tu := θ₁) (tv := θ₀) (tw := θ₂)
          (Hu := H₁) (Hv := H₀) (Hw := H₂) (by linarith) s1 hq1 (le_of_lt s0) (le_of_lt s2)
          hM0 h10 h12
        linarith
    · push Not at s1
      have s2 : 0 ≤ q₂ := by linarith
      have h := hone_pos (u := q₂) (v := q₀) (w := q₁) (tu := θ₂) (tv := θ₀) (tw := θ₁)
        (Hu := H₂) (Hv := H₀) (Hw := H₁) (by linarith) s2 hq2 (le_of_lt s0) (le_of_lt s1)
        hM0 h20 h21
      linarith

end Conjectures.ArxivProblems.TriangularMinusOneAux
