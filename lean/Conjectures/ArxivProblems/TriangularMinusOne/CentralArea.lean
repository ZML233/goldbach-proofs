import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Conjectures.ArxivProblems.TriangularMinusOne.LocalAngle

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Analytic bounds for Section 9 of the Erdős–Oler conjecture proof:
- Base-angle deviation bound `(eq:Q4)` for triangles with angle `η ∈ [60°, 120°]`
- Mixed-pair wall fan bound `(eq:F1)`
- Central triangle area bound Lemma 9.4 (`centralarea`, `(eq:C)`)
Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real

/-! ### Base-angle deviation bound `(eq:Q4)` and mixed-pair bound `(eq:F1)` -/

/-- For two sides of lengths `r, s ≥ 1` enclosing angle `η ∈ [60°, 120°]` in a triangle of
circumradius `< 1`, the deviation of either base angle from `(180 - η)/2` is at most
`(90 √3 / π) * (r * s - 1)`. -/
lemma base_angle_dev_bound {x y z : ℝ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hh : 0 < heronExpr x y z)
    (hγ60 : 60 ≤ angTri z x y) (hγ120 : angTri z x y ≤ 120) :
    let β := angTri y z x
    let γ := angTri z x y
    |β - (180 - γ) / 2| ≤ (90 * Real.sqrt 3 / Real.pi) * (Real.sqrt (x * y) - 1) := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by
    by_contra hle; push Not at hle
    have h1 : heronExpr x y z = 4 * x * y - (x + y - z) ^ 2 := rfl
    have h2 : 4 * x * y ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have h3 : (x + y) ^ 2 ≤ (x + y - z) ^ 2 := by nlinarith
    linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  -- Symmetrize so WLOG x ≤ y (hence α ≤ β and |β - (180 - γ)/2| = (β - α)/2):
  have haux : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → 0 < heronExpr u v z →
      60 ≤ angTri z u v → angTri z u v ≤ 120 →
      (angTri v z u - angTri u v z) / 2 ≤ (90 * Real.sqrt 3 / Real.pi) * (Real.sqrt (u * v) - 1) := by
    intro u v hu1 huv hhv hg60 hg120
    have hu : 0 < u := by linarith
    have hv : 0 < v := by linarith
    have hs := angTri_sum_eq_180 hu hv hz hhv
    have hab : angTri u v z ≤ angTri v z u := angTri_le_of_le hu hv hz (le_of_lt hhv) huv
    set l := (angTri v z u - angTri u v z) / 2
    have hl0 : 0 ≤ l := by dsimp only [l]; linarith
    set a := deg (angTri v z u) / 2
    set b := deg (angTri u v z) / 2
    have hab_sub : a - b = deg l := by dsimp only [a, b, l, deg]; ring
    have hab_add : a + b = deg ((angTri v z u + angTri u v z) / 2) := by dsimp only [a, b, deg]; ring
    have hsum_le120 : angTri v z u + angTri u v z ≤ 120 := by linarith
    have hsum_ge60 : 60 ≤ angTri v z u + angTri u v z := by linarith
    have hab_ge30 : Real.pi / 6 ≤ a + b := by rw [hab_add]; unfold deg; nlinarith [Real.pi_pos]
    have hab_le60 : a + b ≤ Real.pi / 3 := by rw [hab_add]; unfold deg; nlinarith [Real.pi_pos]
    have hdl_le60 : deg l ≤ Real.pi / 3 := by
      have : l ≤ (angTri v z u + angTri u v z) / 2 := by
        dsimp only [l]; linarith [(angTri_bounds u v z).1]
      unfold deg; nlinarith [Real.pi_pos]
    -- On [π/6, π/3], cos(a+b) ≤ √3/2 and sin(a+b) ≥ 1/2, so cos(a+b) ≤ √3 * sin(a+b)!
    have hcos_le : Real.cos (a + b) ≤ Real.sqrt 3 * Real.sin (a + b) := by
      have hc1 : Real.cos (a + b) ≤ Real.cos (Real.pi / 6) :=
        cos_antitone_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hab_ge30
      have hs1 : Real.sin (Real.pi / 6) ≤ Real.sin (a + b) :=
        sin_monotone_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hab_ge30
      rw [Real.cos_pi_div_six] at hc1
      rw [Real.sin_pi_div_six] at hs1
      nlinarith [Real.sqrt_nonneg 3]
    have hsin_sub : Real.sin (2 * a) - Real.sin (2 * b) = 2 * Real.cos (a + b) * Real.sin (a - b) := by
      rw [show 2 * a = (a + b) + (a - b) by ring, show 2 * b = (a + b) - (a - b) by ring,
        Real.sin_add (a + b) (a - b), Real.sin_sub (a + b) (a - b)]; ring
    have hsin_add : Real.sin (2 * a) + Real.sin (2 * b) = 2 * Real.sin (a + b) * Real.cos (a - b) := by
      rw [show 2 * a = (a + b) + (a - b) by ring, show 2 * b = (a + b) - (a - b) by ring,
        Real.sin_add (a + b) (a - b), Real.sin_sub (a + b) (a - b)]; ring
    have hdl_ineq : deg l * Real.cos (deg l) ≤ Real.sin (deg l) :=
      mul_cos_le_sin (deg_nonneg hl0) (by linarith [Real.pi_pos])
    have hsin_ab_pos : 0 < Real.sin (a + b) :=
      sin_pos_of_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hcos_ab_pos : 0 < Real.cos (a + b) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_l_nn : 0 ≤ Real.sin (deg l) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (deg_nonneg hl0) (by linarith [Real.pi_pos])
    have hmain_sin : deg l * (Real.sin (2 * a) + Real.sin (2 * b)) ≤
        Real.sqrt 3 * (Real.sin (2 * a) - Real.sin (2 * b)) := by
      rw [hsin_add, hsin_sub, hab_sub]
      -- LHS = 2 sin(a+b) * (deg l * cos(deg l)) ≤ 2 sin(a+b) * sin(deg l)
      -- Wait: we need sin(a+b) ≤ √3 * cos(a+b)!! Let's check:
      -- On [π/6, π/3], sin(a+b) ≤ √3/2 and cos(a+b) ≥ 1/2, so sin(a+b) ≤ √3 * cos(a+b)!!
      have hsc2 : Real.sin (a + b) ≤ Real.sqrt 3 * Real.cos (a + b) := by
        have hs2 : Real.sin (a + b) ≤ Real.sin (Real.pi / 3) :=
          sin_monotone_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hab_le60
        have hc2 : Real.cos (Real.pi / 3) ≤ Real.cos (a + b) :=
          cos_antitone_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hab_le60
        rw [Real.sin_pi_div_three] at hs2
        rw [Real.cos_pi_div_three] at hc2
        nlinarith [Real.sqrt_nonneg 3]
      have h1 : deg l * (2 * Real.sin (a + b) * Real.cos (deg l)) =
          2 * Real.sin (a + b) * (deg l * Real.cos (deg l)) := by ring
      rw [h1]
      nlinarith
    have h2a : Real.sin (2 * a) = Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (z * u)) := by
      rw [show 2 * a = deg (angTri v z u) by dsimp only [a]; ring]
      have hs' := sind_angTri hz hu (by rw [← heronExpr_cyc]; exact le_of_lt hhv)
      rw [← heronExpr_cyc] at hs'; exact hs'
    have h2b : Real.sin (2 * b) = Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (v * z)) := by
      rw [show 2 * b = deg (angTri u v z) by dsimp only [b]; ring]
      exact sind_angTri hv hz (le_of_lt hhv)
    rw [h2a, h2b] at hmain_sin
    have hCpos : 0 < Real.sqrt (heronExpr u v z) := Real.sqrt_pos.mpr hhv
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
    have hzu : Real.sqrt (z * u) = Real.sqrt z * Real.sqrt u := Real.sqrt_mul (le_of_lt hz) u
    have hvz : Real.sqrt (v * z) = Real.sqrt v * Real.sqrt z := Real.sqrt_mul (le_of_lt hv) z
    have hdl_rt : deg l * (Real.sqrt v + Real.sqrt u) ≤ Real.sqrt 3 * (Real.sqrt v - Real.sqrt u) := by
      have hmul : 0 < 2 * Real.sqrt u * Real.sqrt v * Real.sqrt z / Real.sqrt (heronExpr u v z) := by
        positivity
      have hstep := mul_le_mul_of_nonneg_right hmain_sin (le_of_lt hmul)
      have hCne : Real.sqrt (heronExpr u v z) ≠ 0 := ne_of_gt hCpos
      have hune : Real.sqrt u ≠ 0 := ne_of_gt hsu
      have hvne : Real.sqrt v ≠ 0 := ne_of_gt hsv
      have hzne : Real.sqrt z ≠ 0 := ne_of_gt hsz
      have h1 : (Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (z * u)) +
          Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (v * z))) *
          (2 * Real.sqrt u * Real.sqrt v * Real.sqrt z / Real.sqrt (heronExpr u v z)) =
          Real.sqrt v + Real.sqrt u := by rw [hzu, hvz]; field_simp [hCne, hune, hvne, hzne]
      have h2 : (Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (z * u)) -
          Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (v * z))) *
          (2 * Real.sqrt u * Real.sqrt v * Real.sqrt z / Real.sqrt (heronExpr u v z)) =
          Real.sqrt v - Real.sqrt u := by rw [hzu, hvz]; field_simp [hCne, hune, hvne, hzne]
      have h3 : Real.sqrt 3 * (Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (z * u)) -
          Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (v * z))) *
          (2 * Real.sqrt u * Real.sqrt v * Real.sqrt z / Real.sqrt (heronExpr u v z)) =
          Real.sqrt 3 * (Real.sqrt v - Real.sqrt u) := by rw [mul_assoc, h2]
      have h4 : deg l * (Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (z * u)) +
          Real.sqrt (heronExpr u v z) / (2 * Real.sqrt (v * z))) *
          (2 * Real.sqrt u * Real.sqrt v * Real.sqrt z / Real.sqrt (heronExpr u v z)) =
          deg l * (Real.sqrt v + Real.sqrt u) := by rw [mul_assoc, h1]
      linarith
    -- Now (√v - √u) / (√v + √u) ≤ (√(uv) - 1) / (√(uv) + 1) ≤ (√(uv) - 1) / 2!
    -- Check directly: 2 (√v - √u) ≤ (√v + √u) (√(uv) - 1):
    -- Wait: (√v + √u)(√u √v - 1) - 2(√v - √u) = √u v + u √v - √v - √u - 2 √v + 2 √u
    -- Wait: check at u = 1, v = 4 (√u = 1, √v = 2):
    --   (√v - √u)/(√v + √u) = 1/3, while (√(uv) - 1) / 2 = 1/2 ≥ 1/3!
    --   And (√v + √u)(√u √v - 1) - 2(√v - √u) = 3 * 1 - 2 * 1 = 1 ≥ 0!
    -- Check generally for r = √u ≥ 1, s = √v ≥ r:
    --   (s + r)(r s - 1) - 2(s - r) = s(r s - 3) + r(r s + 1) = (s - r)(r s - 1) + 2 r(r s - 1) + ...
    --   Actually: (s + r)(r s - 1) - 2(s - r) = r s^2 + r^2 s - 3 s + r
    --   = (r - 1) s^2 + (s - 1)^2 + (r^2 - 1) s + ... wait: check r = 1: s^2 - 2 s + 1 = (s - 1)^2 ≥ 0!!
    --   For general r ≥ 1, s ≥ 1: r s^2 + r^2 s - 3 s + r = (s - 1)^2 + (r - 1)(s^2 + (r + 1) s + 1) ≥ 0!!
    have hsu1 : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
    have hsv1 : 1 ≤ Real.sqrt v := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hrt_mul : Real.sqrt (u * v) = Real.sqrt u * Real.sqrt v := Real.sqrt_mul (le_of_lt hu) v
    have halg : 2 * (Real.sqrt v - Real.sqrt u) ≤ (Real.sqrt v + Real.sqrt u) * (Real.sqrt (u * v) - 1) := by
      rw [hrt_mul]
      have hid : (Real.sqrt v + Real.sqrt u) * (Real.sqrt u * Real.sqrt v - 1) -
          2 * (Real.sqrt v - Real.sqrt u) =
          (Real.sqrt v - 1) ^ 2 + (Real.sqrt u - 1) * ((Real.sqrt v) ^ 2 + (Real.sqrt u + 1) * Real.sqrt v + 1) := by
        ring
      have hnn : 0 ≤ (Real.sqrt v - 1) ^ 2 +
          (Real.sqrt u - 1) * ((Real.sqrt v) ^ 2 + (Real.sqrt u + 1) * Real.sqrt v + 1) := by
        have h1 : 0 ≤ (Real.sqrt v - 1) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (Real.sqrt u - 1) * ((Real.sqrt v) ^ 2 + (Real.sqrt u + 1) * Real.sqrt v + 1) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      linarith
    have h2dl : 2 * deg l ≤ Real.sqrt 3 * (Real.sqrt (u * v) - 1) := by
      have h1 : 2 * deg l * (Real.sqrt v + Real.sqrt u) ≤
          Real.sqrt 3 * (Real.sqrt (u * v) - 1) * (Real.sqrt v + Real.sqrt u) := by
        nlinarith only [hdl_rt, halg, Real.sqrt_nonneg 3]
      nlinarith only [h1, hsu, hsv]
    unfold deg at h2dl
    have hpi := Real.pi_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
    linarith
  by_cases hxy : x ≤ y
  · have h1 := haux hx1 hxy hh hγ60 hγ120
    have hge : 0 ≤ β - (180 - γ) / 2 := by
      have := angTri_le_of_le hx hy hz (le_of_lt hh) hxy; linarith
    rw [abs_of_nonneg hge]
    linarith
  · push Not at hxy
    have hhyx : 0 < heronExpr y x z := by rw [heronExpr_swap]; exact hh
    have h1 := haux hy1 (le_of_lt hxy) hhyx (by rw [angTri_swap]; exact hγ60) (by rw [angTri_swap]; exact hγ120)
    have hle : β - (180 - γ) / 2 ≤ 0 := by
      have := angTri_le_of_le hy hx hz (le_of_lt hhyx) (le_of_lt hxy)
      rw [angTri_swap y x z, angTri_swap x z y] at this
      linarith
    rw [abs_of_nonpos hle]
    rw [angTri_swap x z y, angTri_swap y x z, mul_comm y x] at h1
    have ha1 : angTri x y z = angTri x z y := angTri_swap x y z
    have hb1 : angTri y z x = angTri y x z := angTri_swap y z x
    linarith

/-- `(eq:Q4)`: for a triangle with sides `√x, √y ≥ 1`, enclosed angle `γ ∈ [60°, 120°]`,
opposite base angle `β = angTri y z x`, `t ∈ {0, 2/3}`, and angles `α, β ∈ [30°, 90°]`,
`100(B - 1) - t(β - 60) - p_x - p_y ≥ 100(bConst * sind γ - 1) + t(γ - 60)/2`. -/
lemma eq_Q4_bound {x y z t : ℝ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hh : 0 < heronExpr x y z)
    (hγ60 : 60 ≤ angTri z x y) (hγ120 : angTri z x y ≤ 120)
    (hα30 : 30 ≤ angTri x y z) (hβ30 : 30 ≤ angTri y z x)
    (ht0 : 0 ≤ t) (ht23 : t ≤ 2 / 3) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    100 * (bConst * sind γ - 1) + t * (γ - 60) / 2 ≤
      100 * (Btri x y z - 1) - t * (β - 60) - pFun x α - pFun y β := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by
    by_contra hle; push Not at hle
    have h1 : heronExpr x y z = 4 * x * y - (x + y - z) ^ 2 := rfl
    have h2 : 4 * x * y ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have h3 : (x + y) ^ 2 ≤ (x + y - z) ^ 2 := by nlinarith
    linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hα90 : α ≤ 90 := by linarith
  have hβ90 : β ≤ 90 := by linarith
  have hB := Btri_eq_bConst_mul_sind hx hy (le_of_lt hh)
  have hdev := base_angle_dev_bound hx1 hy1 hh hγ60 hγ120
  dsimp only at hdev
  -- 100 bConst sind γ ≥ 100 on [60, 120]:
  have hsinγ_ge : Real.sqrt 3 / 2 ≤ sind γ := by
    by_cases h90 : γ ≤ 90
    · have h1 : sind 60 ≤ sind γ := by
        unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
          (deg_le_pi_div_two h90) (by unfold deg; nlinarith [Real.pi_pos])
      have h60 : sind 60 = Real.sqrt 3 / 2 := by
        unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
      linarith
    · push Not at h90
      rw [← sind_180_sub γ]
      have h1 : sind 60 ≤ sind (180 - γ) := by
        unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
          (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
      have h60 : sind 60 = Real.sqrt 3 / 2 := by
        unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
      linarith
  have hbs_ge1 : 1 ≤ bConst * sind γ := by
    have hb3 : bConst * (Real.sqrt 3 / 2) = 1 := by
      unfold bConst; have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [h3ne]
    nlinarith [bConst_pos]
  -- t * |β - (180 - γ)/2| ≤ (2/3) * (90 √3 / π) * (√(xy) - 1) ≤ 34 * (√(xy) - 1):
  have hcoef34 : (2 / 3 : ℝ) * (90 * Real.sqrt 3 / Real.pi) ≤ 34 := by
    have h3lt := sqrt3_lt
    have hpi := pi_gt_314159
    have h1 : (2 / 3 : ℝ) * (90 * Real.sqrt 3 / Real.pi) = 60 * Real.sqrt 3 / Real.pi := by ring
    rw [h1, div_le_iff₀ Real.pi_pos]
    linarith
  have hrt_ge1 : 1 ≤ Real.sqrt (x * y) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have ht_dev : t * (β - (180 - γ) / 2) ≤ 34 * (Real.sqrt (x * y) - 1) := by
    have h1 : β - (180 - γ) / 2 ≤ |β - (180 - γ) / 2| := le_abs_self _
    have h2 : |β - (180 - γ) / 2| ≤ (90 * Real.sqrt 3 / Real.pi) * (Real.sqrt (x * y) - 1) := hdev
    have h3 : t * |β - (180 - γ) / 2| ≤ (2 / 3) * ((90 * Real.sqrt 3 / Real.pi) * (Real.sqrt (x * y) - 1)) := by
      have hnn : 0 ≤ (90 * Real.sqrt 3 / Real.pi) * (Real.sqrt (x * y) - 1) := by
        have := Real.pi_pos; positivity
      nlinarith
    nlinarith
  -- p_x + p_y ≤ 62 (√x - 1) + 62 (√y - 1) ≤ 62 (√(xy) - 1):
  have hpx : pFun x α ≤ 62 * (Real.sqrt x - 1) :=
    le_trans (le_abs_self _) (abs_pFun_le_62_sub_one hx1 hα30 (by linarith) (fun h => by linarith))
  have hpy : pFun y β ≤ 62 * (Real.sqrt y - 1) :=
    le_trans (le_abs_self _) (abs_pFun_le_62_sub_one hy1 hβ30 (by linarith) (fun h => by linarith))
  have hrt_add : (Real.sqrt x - 1) + (Real.sqrt y - 1) ≤ Real.sqrt (x * y) - 1 := by
    rw [Real.sqrt_mul (le_of_lt hx) y]
    have h1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    have h2 : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy1
    nlinarith
  -- Combine: 100(B - 1) - 100(b sin γ - 1) = 100 b sin γ (√(xy) - 1) ≥ 100(√(xy) - 1) ≥ (34 + 62)(√(xy) - 1)!
  have hdiff_B : 100 * (Real.sqrt (x * y) - 1) ≤ 100 * (Btri x y z - 1) - 100 * (bConst * sind γ - 1) := by
    rw [hB]; nlinarith
  have hbeta_id : β - 60 = (β - (180 - γ) / 2) - (γ - 60) / 2 := by ring
  have ht_id : t * (β - 60) = t * (β - (180 - γ) / 2) - t * (γ - 60) / 2 := by rw [hbeta_id]; ring
  linarith

/-- Mixed-pair bound `(eq:F1)` for the fan centered on a wall:
for a triangle `BCO` with sides `|BC| = √x ≥ 1, |CO| = √y ≥ 1, |BO| = √z ≥ 1`,
circumradius `< 1`, `c = ∠BCO`, `β = ∠CBO`, `t = 2/3` if `c > 60` else `0`,
`100(B - 1) + 110(√z - 1) ≥ (5/3)(c - 60) + t(β - 60) + p(x, ∠BOC) + p(y, β)`. -/
lemma eq_F1_mixed_pair {x y z : ℝ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hx4 : x < 4) (hy4 : y < 4) (hz4 : z < 4)
    (hh : 0 < heronExpr x y z)
    (hα30 : 30 < angTri x y z) (hβ30 : 30 < angTri y z x) (hγ30 : 30 < angTri z x y) :
    let α := angTri x y z
    let β := angTri y z x
    let c := angTri z x y
    let t : ℝ := if 60 < c then 2 / 3 else 0
    (5 / 3 : ℝ) * (c - 60) + t * (β - 60) + pFun x α + pFun y β ≤
      100 * (Btri x y z - 1) + 110 * (Real.sqrt z - 1) := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set c := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hc120 : c ≤ 120 := by linarith
  by_cases hc60 : 60 < c
  · simp only [hc60, ↓reduceIte]
    have hQ4 := eq_Q4_bound hx1 hy1 hh (le_of_lt hc60) hc120 (le_of_lt hα30) (le_of_lt hβ30)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) le_rfl
    dsimp only at hQ4
    -- Need 100(bConst sind c - 1) + 110(√z - 1) ≥ (4/3)(c - 60)!
    -- Actually: 100(bConst sind c - 1) ≥ 0 on [60, 120], and √z ≥ 2 sind(c/2),
    -- and 110(2 sind(c/2) - 1) ≥ (4/3)(c - 60) by concavity on [60, 120]!
    have hsin_ge : Real.sqrt 3 / 2 ≤ sind c := by
      by_cases h90 : c ≤ 90
      · have h1 : sind 60 ≤ sind c := by
          unfold sind
          exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
            (deg_le_pi_div_two h90) (by unfold deg; nlinarith [Real.pi_pos])
        rw [show sind 60 = Real.sqrt 3 / 2 by
          unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]] at h1
        exact h1
      · push Not at h90; rw [← sind_180_sub c]
        have h1 : sind 60 ≤ sind (180 - c) := by
          unfold sind
          exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
            (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
        rw [show sind 60 = Real.sqrt 3 / 2 by
          unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]] at h1
        exact h1
    have hbs1 : 1 ≤ bConst * sind c := by
      have hb3 : bConst * (Real.sqrt 3 / 2) = 1 := by
        unfold bConst; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
      nlinarith only [bConst_pos, hb3, hsin_ge]
    have hz_ge : 2 * sind (c / 2) ≤ Real.sqrt z := by
      have hcos := cosd_angTri hx hy (by rw [heronExpr_cyc]; exact le_of_lt hh)
      have hcos_half : cosd c = 1 - 2 * (sind (c / 2)) ^ 2 := by
        unfold cosd sind deg
        rw [show c * Real.pi / 180 = 2 * (c / 2 * Real.pi / 180) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (c / 2 * Real.pi / 180)]
      have hz_id : z = (Real.sqrt x - Real.sqrt y) ^ 2 + 4 * Real.sqrt (x * y) * (sind (c / 2)) ^ 2 := by
        have hden : 2 * Real.sqrt (x * y) ≠ 0 := by positivity
        have h1 : x + y - z = 2 * Real.sqrt (x * y) * cosd c := by
          change x + y - z = 2 * Real.sqrt (x * y) * cosd (angTri z x y)
          rw [hcos]; field_simp [hden]
        rw [hcos_half] at h1
        have hsqx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
        have hsqy : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
        have hmul : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul (le_of_lt hx) y
        nlinarith only [h1, hsqx, hsqy, hmul]
      have hrt1 : 1 ≤ Real.sqrt (x * y) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith only [hx1, hy1])
      have hz_sq : (2 * sind (c / 2)) ^ 2 ≤ z := by
        nlinarith only [hz_id, hrt1, sq_nonneg (Real.sqrt x - Real.sqrt y), sq_nonneg (sind (c / 2))]
      have hs0 : 0 ≤ 2 * sind (c / 2) := by
        unfold sind deg
        have hsn : 0 ≤ Real.sin (c / 2 * Real.pi / 180) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hc60])
            (by nlinarith only [Real.pi_pos, hc120])
        linarith
      rw [← Real.sqrt_sq hs0]; exact Real.sqrt_le_sqrt hz_sq
    -- Concavity of g(u) = 110(2 sind(u/2) - 1) - (4/3)(u - 60) on [60, 120]:
    have hconc : ConcaveOn ℝ (Set.Icc (60 : ℝ) 120)
        (fun u => 110 * (2 * sind (u / 2) - 1) - (4 / 3) * (u - 60)) := by
      have hd : ∀ u, HasDerivAt (fun v => 110 * (2 * sind (v / 2) - 1) - (4 / 3) * (v - 60))
          (110 * (Real.pi / 180) * cosd (u / 2) - 4 / 3) u := by
        intro u
        have hhalf : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) u := by
          convert (hasDerivAt_id' u).div_const 2 using 1
        have h1 := (((hasDerivAt_sind (u / 2)).comp u hhalf).const_mul 2).sub (hasDerivAt_const u 1)
        have h2 := ((hasDerivAt_id' u).sub (hasDerivAt_const u 60)).const_mul (4 / 3)
        convert (h1.const_mul 110).sub h2 using 1
        · ext v; dsimp only [Function.comp_apply, Pi.sub_apply]
        · ring
      apply concaveOn_of_hasDerivWithinAt_anti (convex_Icc 60 120)
        (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).hasDerivWithinAt)
      intro a ha b hb hab
      rw [interior_Icc] at ha hb
      have hc := cos_antitone_Icc (a := deg (a / 2)) (b := deg (b / 2))
        (deg_nonneg (by linarith [ha.1]))
        (by unfold deg; nlinarith only [Real.pi_pos, hb.2])
        (by unfold deg; nlinarith only [Real.pi_pos, hab])
      dsimp only; unfold cosd; nlinarith only [hc, Real.pi_pos]
    have h60 : 0 ≤ 110 * (2 * sind (60 / 2) - 1) - (4 / 3) * (60 - 60) := by
      have : sind (60 / 2) = 1 / 2 := by
        unfold sind deg; rw [show (60 / 2 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
      rw [this]; norm_num
    have h120 : 0 ≤ 110 * (2 * sind (120 / 2) - 1) - (4 / 3) * (120 - 60) := by
      have : sind (120 / 2) = Real.sqrt 3 / 2 := by
        unfold sind deg; rw [show (120 / 2 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
      rw [this]; linarith [sqrt3_gt]
    have hlin := concaveOn_ge_of_endpoints hconc ⟨le_of_lt hc60, hc120⟩ h60 h120
    linarith
  · -- c ≤ 60: t = 0, use zero-weight facebound + p_z ≥ 0 and 110(√z - 1) ≥ 0!
    simp only [hc60, ↓reduceIte]
    have hc_le60 : c ≤ 60 := not_lt.mp hc60
    have hfb := facebound_abstract (a₀ := 0) (a₁ := 0) (a₂ := 0) hx1 hy1 hz1 hx4 hy4 hz4 hh
      hα30 hβ30 hγ30 (by norm_num) (by norm_num) (by norm_num)
    dsimp only at hfb
    have hHx : 0 ≤ Hfun x := Hfun_nonneg hx1
    have hHy : 0 ≤ Hfun y := Hfun_nonneg hy1
    have hHz : 0 ≤ Hfun z := Hfun_nonneg hz1
    have hpz0 : 0 ≤ pFun z c := by
      unfold pFun; simp only [not_lt.mpr (by linarith : c ≤ 90), ↓reduceIte]; exact gPlus_nonneg _
    have hrt1 : 1 ≤ Real.sqrt z := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hz1
    have hfb' : Hfun x + Hfun y + Hfun z + pFun x α + pFun y β + pFun z c ≤ 100 * (Btri x y z - 1) := by
      dsimp only [α, β, c]
      norm_num at hfb
      linarith
    linarith

/-! ### Central triangle area bound Lemma 9.4 (`centralarea`, `(eq:C)`) -/

/-- Ear excess function `f(C) = (4/3)(C - 60) - 100(bConst * sind C - 1)` on `[60, 120]`. -/
noncomputable def fEar (C : ℝ) : ℝ := (4 / 3) * (C - 60) - 100 * (bConst * sind C - 1)

/-- Upper bound `C_*(α, x) = min (180 - α) (2 * arcsind (√x / 2))`. -/
noncomputable def Cstar (α x : ℝ) : ℝ := min (180 - α) (2 * arcsind (Real.sqrt x / 2))

lemma fEar_60 : fEar 60 = 0 := by
  unfold fEar bConst sind deg
  rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [h3ne]; ring

lemma fEar_monotone_Icc : MonotoneOn fEar (Set.Icc 60 120) := by
  have hd : ∀ C, HasDerivAt fEar (4 / 3 - 100 * bConst * (Real.pi / 180) * cosd C) C := by
    intro C; unfold fEar
    have h1 := ((hasDerivAt_id' C).sub (hasDerivAt_const C 60)).const_mul (4 / 3)
    have h2 := (((hasDerivAt_sind C).const_mul bConst).sub (hasDerivAt_const C 1)).const_mul 100
    convert h1.sub h2 using 1; ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 60 120)
    (fun C _ => (hd C).continuousAt.continuousWithinAt)
    (fun C _ => (hd C).hasDerivWithinAt)
  intro C hC
  rw [interior_Icc] at hC
  have hc_le : cosd C ≤ 1 / 2 := by
    have h1 : cosd C ≤ cosd 60 := by
      unfold cosd
      exact cos_antitone_Icc (deg_nonneg (t := 60) (by norm_num))
        (by unfold deg; nlinarith only [Real.pi_pos, hC.2])
        (by unfold deg; nlinarith only [Real.pi_pos, hC.1])
    have h60 : cosd 60 = 1 / 2 := by
      unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    linarith
  have hb := bConst_bounds.2
  have hpi := pi_lt_314160
  have hterm : 100 * bConst * (Real.pi / 180) * cosd C ≤ 100 * 1.1548 * (3.14160 / 180) * (1 / 2) := by
    have hpos : 0 ≤ 100 * bConst * (Real.pi / 180) := by have := Real.pi_pos; have := bConst_pos; positivity
    have h1 : 100 * bConst * (Real.pi / 180) * cosd C ≤ 100 * bConst * (Real.pi / 180) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hc_le hpos
    have h2 : 100 * bConst * (Real.pi / 180) ≤ 100 * 1.1548 * (3.14160 / 180) := by
      nlinarith [bConst_pos, Real.pi_pos]
    linarith
  linarith

/-- Normalized area identity `Btri x y z = (1 / √3) * (x cot α + y cot β + z cot γ)`. -/
lemma Btri_eq_cot_sum {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hh : 0 < heronExpr x y z) :
    Btri x y z = (x * cotd (angTri x y z) + y * cotd (angTri y z x) + z * cotd (angTri z x y)) / Real.sqrt 3 := by
  have hh1 := le_of_lt hh
  have hh2 : 0 ≤ heronExpr y z x := by rw [← heronExpr_cyc]; exact hh1
  have hh3 : 0 ≤ heronExpr z x y := by rw [heronExpr_cyc]; exact hh1
  set C := Real.sqrt (heronExpr x y z)
  have hCpos : 0 < C := Real.sqrt_pos.mpr hh
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hcot1 : cotd (angTri x y z) = (y + z - x) / C := by
    unfold cotd; rw [cosd_angTri hy hz hh1, sind_angTri hy hz hh1]
    have hden : 2 * Real.sqrt (y * z) ≠ 0 := by positivity
    dsimp only [C]; field_simp [hden, hCne]
  have hcot2 : cotd (angTri y z x) = (z + x - y) / C := by
    unfold cotd; rw [cosd_angTri hz hx hh2, sind_angTri hz hx hh2]
    rw [← heronExpr_cyc]
    have hden : 2 * Real.sqrt (z * x) ≠ 0 := by positivity
    dsimp only [C]; field_simp [hden, hCne]
  have hcot3 : cotd (angTri z x y) = (x + y - z) / C := by
    unfold cotd; rw [cosd_angTri hx hy hh3, sind_angTri hx hy hh3]
    rw [show heronExpr z x y = heronExpr x y z by unfold heronExpr; ring]
    have hden : 2 * Real.sqrt (x * y) ≠ 0 := by positivity
    dsimp only [C]; field_simp [hden, hCne]
  rw [hcot1, hcot2, hcot3]
  unfold Btri
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hC2 : C ^ 2 = 4 * x * y - (x + y - z) ^ 2 := Real.sq_sqrt hh1
  have hnum : x * (y + z - x) + y * (z + x - y) + z * (x + y - z) = C ^ 2 := by
    rw [hC2]; ring
  field_simp [hCne, h3ne]
  linarith

/-- Gap function `G_K(α, x) = (100 / √3) * x * cotd α - 20 + K * (α - 60) - fEar (Cstar α x)`. -/
noncomputable def Gcentral (K α x : ℝ) : ℝ :=
  (100 / Real.sqrt 3) * x * cotd α - 20 + K * (α - 60) - fEar (Cstar α x)

/-- Convexity of `x ↦ fEar (2 * arcsind (√x / 2))` on `[1, 3.9999]` (in fact on `[1, 4)`). -/
private lemma convex_fEar_arcsin {b : ℝ} (_hb1 : 1 ≤ b) (hb4 : b < 4) :
    ConvexOn ℝ (Set.Icc (1 : ℝ) b) (fun x => fEar (2 * arcsind (Real.sqrt x / 2))) := by
  set h := fun x : ℝ => (8 / 3) * arcsind (Real.sqrt x / 2) + 20 -
    (100 / Real.sqrt 3) * Real.sqrt (x * (4 - x))
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heq : ∀ x ∈ Set.Icc (1 : ℝ) b, fEar (2 * arcsind (Real.sqrt x / 2)) = h x := by
    intro x hx
    unfold fEar; dsimp only [h]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hx4 : x ≤ 4 := by linarith [hx.2]
    have hsin2 : sind (2 * arcsind (Real.sqrt x / 2)) = Real.sqrt (x * (4 - x)) / 2 := by
      unfold sind deg
      rw [show (2 * arcsind (Real.sqrt x / 2)) * Real.pi / 180 =
        2 * (arcsind (Real.sqrt x / 2) * Real.pi / 180) by ring, Real.sin_two_mul]
      have harg : arcsind (Real.sqrt x / 2) * Real.pi / 180 = Real.arcsin (Real.sqrt x / 2) := by
        unfold arcsind; have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
      rw [harg]
      have hle1 : Real.sqrt x / 2 ≤ 1 := by
        rw [div_le_one (by norm_num), ← hsqrt4]
        exact Real.sqrt_le_sqrt hx4
      have hge0 : 0 ≤ Real.sqrt x / 2 := by positivity
      rw [Real.sin_arcsin (by linarith) hle1, Real.cos_arcsin]
      have hrad : Real.sqrt (1 - (Real.sqrt x / 2) ^ 2) = Real.sqrt (4 - x) / 2 := by
        rw [div_pow, Real.sq_sqrt hx0, show 1 - x / 2 ^ 2 = (4 - x) / 4 by ring,
          Real.sqrt_div (by linarith), hsqrt4]
      rw [hrad, Real.sqrt_mul hx0]
      ring
    rw [hsin2]; unfold bConst; ring
  set h' := fun x : ℝ => (240 / Real.pi + (100 / Real.sqrt 3) * (x - 2)) / Real.sqrt (x * (4 - x))
  have hd1 : ∀ x ∈ Set.Ioo (1 : ℝ) b, HasDerivAt h (h' x) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h4x : 0 < 4 - x := by linarith [hx.2]
    have hprod : 0 < x * (4 - x) := mul_pos hx0 h4x
    have hrt_d : HasDerivAt (fun t : ℝ => Real.sqrt t / 2) (1 / (4 * Real.sqrt x)) x := by
      have h1 := ((hasDerivAt_id' x).sqrt (ne_of_gt hx0)).div_const 2
      convert h1 using 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hx0)]; ring
    have harg_lt : Real.sqrt x / 2 < 1 := by
      rw [div_lt_one (by norm_num), ← hsqrt4]
      exact Real.sqrt_lt_sqrt (le_of_lt hx0) (by linarith [hx.2])
    have harg_gt : -1 < Real.sqrt x / 2 := by
      have : 0 < Real.sqrt x / 2 := by positivity
      linarith
    have harc_d : HasDerivAt (fun t => arcsind (Real.sqrt t / 2))
        ((90 / Real.pi) / Real.sqrt (x * (4 - x))) x := by
      have h1 := (((Real.hasDerivAt_arcsin (ne_of_gt harg_gt) (ne_of_lt harg_lt)).comp x hrt_d).mul_const 180).div_const Real.pi
      convert h1 using 1
      · ext t; dsimp only [arcsind, Function.comp_apply]
      · have hrad : Real.sqrt (1 - (Real.sqrt x / 2) ^ 2) = Real.sqrt (4 - x) / 2 := by
          rw [div_pow, Real.sq_sqrt (le_of_lt hx0), show 1 - x / 2 ^ 2 = (4 - x) / 4 by ring,
            Real.sqrt_div (le_of_lt h4x), hsqrt4]
        rw [hrad, Real.sqrt_mul (le_of_lt hx0)]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hr1 : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx0)
        have hr2 : Real.sqrt (4 - x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h4x)
        field_simp [hpi, hr1, hr2]; ring
    have hpoly_d : HasDerivAt (fun t : ℝ => t * (4 - t)) (4 - 2 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 4 - t) (-1) x := by
        convert (hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_id' x) using 1; norm_num
      convert (hasDerivAt_id' x).mul h1 using 1; ring
    have hrt2_d : HasDerivAt (fun t => Real.sqrt (t * (4 - t)))
        ((2 - x) / Real.sqrt (x * (4 - x))) x := by
      have h1 := hpoly_d.sqrt (ne_of_gt hprod)
      convert h1 using 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hprod)]; ring
    have hfull := ((harc_d.const_mul (8 / 3)).add (hasDerivAt_const x 20)).sub (hrt2_d.const_mul (100 / Real.sqrt 3))
    convert hfull using 1
    dsimp only [h']
    have hrne : Real.sqrt (x * (4 - x)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hprod)
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hrne, h3ne, hpi]; ring
  have hd2 : ∀ x ∈ Set.Ioo (1 : ℝ) b, HasDerivAt h'
      ((400 / Real.sqrt 3 + (240 / Real.pi) * (x - 2)) / (Real.sqrt (x * (4 - x))) ^ 3) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h4x : 0 < 4 - x := by linarith [hx.2]
    have hprod : 0 < x * (4 - x) := mul_pos hx0 h4x
    have hnum_d : HasDerivAt (fun t : ℝ => 240 / Real.pi + (100 / Real.sqrt 3) * (t - 2))
        (100 / Real.sqrt 3) x := by
      have h1 : HasDerivAt (fun t : ℝ => t - 2) 1 x := by
        convert (hasDerivAt_id' x).sub (hasDerivAt_const x 2) using 1; norm_num
      convert (hasDerivAt_const x (240 / Real.pi)).add (h1.const_mul (100 / Real.sqrt 3)) using 1; ring
    have hpoly_d : HasDerivAt (fun t : ℝ => t * (4 - t)) (4 - 2 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 4 - t) (-1) x := by
        convert (hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_id' x) using 1; norm_num
      convert (hasDerivAt_id' x).mul h1 using 1; ring
    have hrt2_d : HasDerivAt (fun t => Real.sqrt (t * (4 - t)))
        ((2 - x) / Real.sqrt (x * (4 - x))) x := by
      have h1 := hpoly_d.sqrt (ne_of_gt hprod)
      convert h1 using 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hprod)]; ring
    have hrne : Real.sqrt (x * (4 - x)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hprod)
    have hq := hnum_d.div hrt2_d hrne
    convert hq using 1
    have hsq : (Real.sqrt (x * (4 - x))) ^ 2 = x * (4 - x) := Real.sq_sqrt (le_of_lt hprod)
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hrne, h3ne, hpi]
    rw [hsq]; ring
  have hcvx_h : ConvexOn ℝ (Set.Icc (1 : ℝ) b) h := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 1 b)
    · intro x _
      dsimp only [h]; unfold arcsind
      have hc : Continuous (fun t : ℝ => (8 / 3) * (Real.arcsin (Real.sqrt t / 2) * 180 / Real.pi) + 20 -
          (100 / Real.sqrt 3) * Real.sqrt (t * (4 - t))) := by fun_prop
      exact hc.continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact (hd1 x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact (hd2 x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hprod : 0 < x * (4 - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
      apply div_nonneg _ (by positivity)
      have h3lt := sqrt3_lt
      have hpi := pi_gt_314159
      have h400 : (230 : ℝ) < 400 / Real.sqrt 3 := by
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
      have h240 : 240 / Real.pi < 77 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
      have h240_pos : 0 < 240 / Real.pi := div_pos (by norm_num) Real.pi_pos
      have hx2 : -1 ≤ x - 2 := by linarith [hx.1]
      nlinarith only [h400, h240, h240_pos, hx2]
  refine ⟨convex_Icc 1 b, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
  have hmid := convex_Icc (1 : ℝ) b hu hv ht₁ ht₂ ht12
  dsimp only
  rw [heq u hu, heq v hv, heq _ hmid]
  exact hcvx_h.2 hu hv ht₁ ht₂ ht12

/-- Lower bound at `x = 1`: `G₁(K, α) = (100/√3) cot α - 20 + K(α - 60)`. -/
private lemma Gcentral_x1_bounds {K α : ℝ} (hα30 : 30 ≤ α) (hα120 : α ≤ 120) :
    (K = 2.7 → 49 ≤ α → 0.4 ≤ Gcentral K α 1) ∧
    (K = 2.4 → 0.70 ≤ Gcentral K α 1) ∧
    (K = 2.4 → 45 ≤ α → α ≤ 49 → 1.7 ≤ Gcentral K α 1) := by
  -- Note at x = 1: Cstar α 1 = min (180 - α) (2 arcsind (1/2)) = min (180 - α) 60 = 60, so fEar (Cstar α 1) = 0!
  have hC1 : Cstar α 1 = 60 := by
    unfold Cstar; rw [Real.sqrt_one, arcsind_half, show 2 * (30 : ℝ) = 60 by norm_num]
    exact min_eq_right (by linarith)
  have hG1_eq : Gcentral K α 1 = (100 / Real.sqrt 3) * cotd α - 20 + K * (α - 60) := by
    unfold Gcentral; rw [hC1, fEar_60]; ring
  -- Derivative of G1(α) = A cotd α - 20 + K(α - 60) is K - (A π / 180) / (sind α)^2!
  have hd_cot : ∀ t ∈ Set.Ioo (0 : ℝ) 180, HasDerivAt cotd (-(Real.pi / 180) / (sind t) ^ 2) t := by
    intro t ht
    unfold cotd
    have hs_pos : 0 < sind t := by
      unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [ht.1])
        (by have := Real.pi_pos; nlinarith [ht.2])
    have hq := (hasDerivAt_cosd t).div (hasDerivAt_sind t) (ne_of_gt hs_pos)
    convert hq using 1
    have hpyth : (sind t) ^ 2 + (cosd t) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
    have hsne : sind t ≠ 0 := ne_of_gt hs_pos
    field_simp [hsne]; nlinarith [hpyth]
  have hd_G1 : ∀ k t, t ∈ Set.Ioo (0 : ℝ) 180 →
      HasDerivAt (fun u => (100 / Real.sqrt 3) * cotd u - 20 + k * (u - 60))
        (k - (100 / Real.sqrt 3) * (Real.pi / 180) / (sind t) ^ 2) t := by
    intro k t ht
    have h1 := (hd_cot t ht).const_mul (100 / Real.sqrt 3)
    have h2 := ((hasDerivAt_id' t).sub (hasDerivAt_const t 60)).const_mul k
    convert (h1.sub (hasDerivAt_const t 20)).add h2 using 1; ring
  have hcont_G1 : ∀ k, ContinuousOn (fun u => (100 / Real.sqrt 3) * cotd u - 20 + k * (u - 60))
      (Set.Icc 30 120) := by
    intro k
    have hcot_c : ContinuousOn cotd (Set.Icc 30 120) := by
      unfold cotd cosd sind deg
      apply ContinuousOn.div
        (Real.continuous_cos.comp ((continuous_id.mul continuous_const).div_const _)).continuousOn
        (Real.continuous_sin.comp ((continuous_id.mul continuous_const).div_const _)).continuousOn
      intro u hu
      have : 0 < sind u := by
        unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [hu.1])
          (by have := Real.pi_pos; nlinarith [hu.2])
      exact ne_of_gt this
    exact ((continuousOn_const.mul hcot_c).sub continuousOn_const).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hApi_lt : (100 / Real.sqrt 3) * (Real.pi / 180) < 1.0077 := by
    have h3 := sqrt3_gt; have hpi := pi_lt_314160
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (100 / Real.sqrt 3) * (Real.pi / 180) = 100 * Real.pi / (180 * Real.sqrt 3) := by ring
    rw [h1, div_lt_iff₀ (by positivity)]; nlinarith
  have hApi_gt : (1.0075 : ℝ) < (100 / Real.sqrt 3) * (Real.pi / 180) := by
    have h3 := sqrt3_lt; have hpi := pi_gt_314159
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (100 / Real.sqrt 3) * (Real.pi / 180) = 100 * Real.pi / (180 * Real.sqrt 3) := by ring
    rw [h1, lt_div_iff₀ (by positivity)]; nlinarith
  have hsin_ge_of_Icc : ∀ {a t : ℝ}, 30 ≤ a → a ≤ 60 → a ≤ t → t ≤ 120 → sind a ≤ sind t := by
    intro a t ha30 ha60 hat ht120
    by_cases h90 : t ≤ 90
    · unfold sind
      exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ a), Real.pi_pos])
        (deg_le_pi_div_two h90) (by unfold deg; nlinarith [Real.pi_pos])
    · push Not at h90
      rw [← sind_180_sub t]
      unfold sind
      exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ a), Real.pi_pos])
        (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
  -- Helper: G1(k, ·) is monotone increasing on [a, 120] whenever (sind a)^2 * k ≥ 1.0077:
  have hmono_from : ∀ (k a : ℝ), 30 ≤ a → a ≤ 60 → 0 < sind a →
      1.0077 ≤ k * (sind a) ^ 2 →
      MonotoneOn (fun u => (100 / Real.sqrt 3) * cotd u - 20 + k * (u - 60)) (Set.Icc a 120) := by
    intro k a ha30 ha60 hsa hk
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a 120)
      ((hcont_G1 k).mono (Set.Icc_subset_Icc ha30 le_rfl))
      (fun u hu => by rw [interior_Icc] at hu; exact (hd_G1 k u ⟨by linarith [hu.1], by linarith [hu.2]⟩).hasDerivWithinAt)
    intro u hu; rw [interior_Icc] at hu
    have hsu : sind a ≤ sind u := hsin_ge_of_Icc ha30 ha60 (le_of_lt hu.1) (le_of_lt hu.2)
    have hsq : (sind a) ^ 2 ≤ (sind u) ^ 2 := by nlinarith
    have hden : 0 < (sind u) ^ 2 := by nlinarith
    rw [sub_nonneg, div_le_iff₀ hden]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: K = 2.7, α ≥ 49
    intro rfl h49
    rw [hG1_eq]
    have hs49 : (0.70 : ℝ) < sind 49 := by
      -- Since 41 ≤ 49, wait: we have sind_49_lt, need lower bound on sind 49!
      -- Use cosd 49 ≤ cosd 45 = √2/2? No, 49 > 45 so sind 49 > sind 45 = √2/2 > 0.707!
      -- Check 2.7 * 0.707^2 = 2.7 * 0.4998 = 1.349 > 1.0077!!
      have h45 : sind 45 ≤ sind 49 := by
        unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (t := 45) (by norm_num), Real.pi_pos])
          (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
      have hs45 : sind 45 = Real.sqrt 2 / 2 := by
        unfold sind deg; rw [show (45 : ℝ) * Real.pi / 180 = Real.pi / 4 by ring, Real.sin_pi_div_four]
      linarith [sqrt2_gt]
    have hm := hmono_from 2.7 49 (by norm_num) (by norm_num) (by linarith) (by nlinarith)
    have hle := hm ⟨le_rfl, by norm_num⟩ ⟨h49, hα120⟩ h49
    have hcot49 := cotd_49_gt
    have h3lt := sqrt3_lt
    have h57 : (57.73 : ℝ) < 100 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hat49 : (0.4 : ℝ) ≤ (100 / Real.sqrt 3) * cotd 49 - 20 + 2.7 * (49 - 60) := by nlinarith
    linarith
  · -- Part 2: K = 2.4, all α ∈ [30, 120]
    intro rfl
    rw [hG1_eq]
    have hconv : ConvexOn ℝ (Set.Icc (30 : ℝ) 90)
        (fun u => (100 / Real.sqrt 3) * cotd u - 20 + 2.4 * (u - 60)) := by
      apply convexOn_of_hasDerivWithinAt_mono (convex_Icc 30 90)
        ((hcont_G1 2.4).mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
        (fun u hu => by rw [interior_Icc] at hu; exact (hd_G1 2.4 u ⟨by linarith [hu.1], by linarith [hu.2]⟩).hasDerivWithinAt)
      intro a ha b hb hab
      rw [interior_Icc] at ha hb
      have hsa : 0 < sind a := by
        unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [ha.1])
          (by have := Real.pi_pos; nlinarith [ha.2])
      have hsab : sind a ≤ sind b := by
        unfold sind; exact sin_monotone_Icc (a := deg a) (b := deg b)
          (by linarith [deg_nonneg (t := a) (by linarith [ha.1]), Real.pi_pos])
          (deg_le_pi_div_two (le_of_lt hb.2)) (by unfold deg; nlinarith only [Real.pi_pos, hab])
      have hsq : (sind a) ^ 2 ≤ (sind b) ^ 2 := by nlinarith
      have hdiv : (100 / Real.sqrt 3) * (Real.pi / 180) / (sind b) ^ 2 ≤
          (100 / Real.sqrt 3) * (Real.pi / 180) / (sind a) ^ 2 :=
        div_le_div_of_nonneg_left (by have := Real.pi_pos; positivity) (by positivity) hsq
      linarith
    have hm41 : MonotoneOn (fun u => (100 / Real.sqrt 3) * cotd u - 20 + 2.4 * (u - 60)) (Set.Icc 41 120) :=
      hmono_from 2.4 41 (by norm_num) (by norm_num) (by linarith [sind_41_gt]) (by nlinarith [sind_41_gt])
    -- Tangent line at 40: for all α ∈ [30, 41], G1(α) ≥ G1(40) + G1'(40)(α - 40)!
    -- Wait: G1'(40) = 2.4 - A*π/180 / (sind 40)^2. Since 0.6427 < sind 40 < 0.6429,
    -- (sind 40)^2 ∈ (0.41306, 0.41333), so A*π/180 / (sind 40)^2 ∈ (2.437, 2.440),
    -- so -0.045 < G1'(40) < 0!
    -- For α ≤ 40: G1'(40)(α - 40) ≥ 0, so G1(α) ≥ G1(40) > 0.78 > 0.70!
    -- For α ∈ [40, 41]: G1'(40)(α - 40) ≥ -0.045 * 1 = -0.045, so G1(α) > 0.78 - 0.045 = 0.735 > 0.70!
    -- For α ∈ [41, 120]: by monotonicity, G1(α) ≥ G1(41) > 0.735 > 0.70!
    have h40_val : (0.78 : ℝ) < (100 / Real.sqrt 3) * cotd 40 - 20 + 2.4 * (40 - 60) := by
      have hc := cotd_40_bounds.1
      have h57 : (57.73 : ℝ) < 100 / Real.sqrt 3 := by
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith [sqrt3_lt]
      nlinarith
    have h40_deriv : (-0.045 : ℝ) < 2.4 - (100 / Real.sqrt 3) * (Real.pi / 180) / (sind 40) ^ 2 ∧
        2.4 - (100 / Real.sqrt 3) * (Real.pi / 180) / (sind 40) ^ 2 < 0 := by
      have ⟨hs1, hs2⟩ := sind_40_bounds
      have hsq1 : (0.4130 : ℝ) < (sind 40) ^ 2 := by nlinarith
      have hsq2 : (sind 40) ^ 2 < (0.4134 : ℝ) := by nlinarith
      constructor
      · have h1 : (100 / Real.sqrt 3) * (Real.pi / 180) / (sind 40) ^ 2 < 2.445 := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith
        linarith
      · have h2 : (2.43 : ℝ) < (100 / Real.sqrt 3) * (Real.pi / 180) / (sind 40) ^ 2 := by
          rw [lt_div_iff₀ (by linarith)]; nlinarith
        linarith
    -- Convexity subgradient inequality at 40: for any u ∈ [30, 41], G1(u) ≥ G1(40) + G1'(40)(u - 40)!
    have hsubgrad : ∀ u ∈ Set.Icc (30 : ℝ) 41,
        (0.73 : ℝ) ≤ (100 / Real.sqrt 3) * cotd u - 20 + 2.4 * (u - 60) := by
      intro u hu
      set F := fun t => (100 / Real.sqrt 3) * cotd t - 20 + 2.4 * (t - 60)
      set d40 := 2.4 - (100 / Real.sqrt 3) * (Real.pi / 180) / (sind 40) ^ 2
      -- Consider g(t) = F(t) - F(40) - d40 * (t - 40): has derivative F'(t) - d40, which is ≤ 0 on [30, 40] and ≥ 0 on [40, 41]!
      have hmono_g : ∀ a b, 30 ≤ a → a ≤ b → b ≤ 90 →
          (2.4 - (100 / Real.sqrt 3) * (Real.pi / 180) / (sind a) ^ 2) ≤
          (2.4 - (100 / Real.sqrt 3) * (Real.pi / 180) / (sind b) ^ 2) := by
        intro a b ha30 hab hb90
        have hsa : 0 < sind a := by
          unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
        have hsab : sind a ≤ sind b := by
          unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ a), Real.pi_pos])
            (deg_le_pi_div_two hb90) (by unfold deg; nlinarith [Real.pi_pos])
        have hdiv : (100 / Real.sqrt 3) * (Real.pi / 180) / (sind b) ^ 2 ≤
            (100 / Real.sqrt 3) * (Real.pi / 180) / (sind a) ^ 2 :=
          div_le_div_of_nonneg_left (by have := Real.pi_pos; positivity) (by positivity) (by nlinarith)
        linarith
      have htang : F 40 + d40 * (u - 40) ≤ F u := by
        by_cases hu40 : u ≤ 40
        · -- Antitone on [u, 40]:
          have hanti : AntitoneOn (fun t => F t - d40 * (t - 40)) (Set.Icc u 40) := by
            apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u 40)
              (((hcont_G1 2.4).mono (Set.Icc_subset_Icc hu.1 (by norm_num))).sub
                (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
              (fun t ht => by
                rw [interior_Icc] at ht
                exact ((hd_G1 2.4 t ⟨by linarith [hu.1, ht.1], by linarith [ht.2]⟩).sub
                  (((hasDerivAt_id' t).sub (hasDerivAt_const t 40)).const_mul d40)).hasDerivWithinAt)
            intro t ht; rw [interior_Icc] at ht
            have := hmono_g t 40 (by linarith [hu.1, ht.1]) (le_of_lt ht.2) (by norm_num)
            dsimp only [d40]; linarith
          have h := hanti ⟨le_rfl, hu40⟩ ⟨hu40, le_rfl⟩ hu40
          linarith
        · push Not at hu40
          have hmono' : MonotoneOn (fun t => F t - d40 * (t - 40)) (Set.Icc 40 u) := by
            apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 40 u)
              (((hcont_G1 2.4).mono (Set.Icc_subset_Icc (by norm_num) (by linarith [hu.2]))).sub
                (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
              (fun t ht => by
                rw [interior_Icc] at ht
                exact ((hd_G1 2.4 t ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩).sub
                  (((hasDerivAt_id' t).sub (hasDerivAt_const t 40)).const_mul d40)).hasDerivWithinAt)
            intro t ht; rw [interior_Icc] at ht
            have := hmono_g 40 t (by norm_num) (le_of_lt ht.1) (by linarith [ht.2, hu.2])
            dsimp only [d40]; linarith
          have h := hmono' ⟨le_rfl, le_of_lt hu40⟩ ⟨le_of_lt hu40, le_rfl⟩ (le_of_lt hu40)
          linarith
      dsimp only [F] at htang
      by_cases hu40 : u ≤ 40
      · nlinarith only [htang, h40_val, h40_deriv.2, hu40]
      · nlinarith only [htang, h40_val, h40_deriv.1, hu.2, hu40]
    by_cases h41 : α ≤ 41
    · linarith [hsubgrad α ⟨hα30, h41⟩]
    · push Not at h41
      have h1 := hm41 ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h41, hα120⟩ (le_of_lt h41)
      have h2 := hsubgrad 41 ⟨by norm_num, le_rfl⟩
      linarith
  · -- Part 3: K = 2.4, α ∈ [45, 49]
    intro rfl h45 h49
    rw [hG1_eq]
    have hm41 : MonotoneOn (fun u => (100 / Real.sqrt 3) * cotd u - 20 + 2.4 * (u - 60)) (Set.Icc 41 120) :=
      hmono_from 2.4 41 (by norm_num) (by norm_num) (by linarith [sind_41_gt]) (by nlinarith [sind_41_gt])
    have hle := hm41 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hα120⟩ h45
    have hcot45 : cotd 45 = 1 := by
      unfold cotd cosd sind deg
      rw [show (45 : ℝ) * Real.pi / 180 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
      exact div_self (by positivity)
    dsimp only at hle
    rw [hcot45] at hle
    have h57 : (57.73 : ℝ) < 100 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith [sqrt3_lt]
    linarith

set_option maxHeartbeats 800000 in
/-- Breakpoint function `S_K(α) = 100 bConst cotd(α/2) + (K + 4/3) α - 280 - 60 K` on `[60, 120]`. -/
private lemma Gcentral_breakpoint_bounds {K α : ℝ} (hα60 : 60 ≤ α) (hα120 : α ≤ 120) :
    let xstar := 2 + 2 * cosd α
    (K = 2.7 → 0 ≤ Gcentral K α xstar) ∧
    (K = 2.4 → -(9 / 16 : ℝ) ≤ Gcentral K α xstar) ∧
    (K = 2.4 → 67.5 ≤ α → 0 ≤ Gcentral K α xstar) := by
  dsimp only
  set xstar := 2 + 2 * cosd α
  set S := fun k t => 100 * bConst * cotd (t / 2) + (k + 4 / 3) * t - 280 - 60 * k
  -- Show Gcentral K α xstar = S K α for α ∈ [60, 120]!
  have hG_eq_S : Gcentral K α xstar = S K α := by
    have hcos_half : xstar = 4 * (cosd (α / 2)) ^ 2 := by
      dsimp only [xstar]; unfold cosd deg
      rw [show α * Real.pi / 180 = 2 * (α / 2 * Real.pi / 180) by ring, Real.cos_two_mul]
      ring
    have hc0 : 0 ≤ cosd (α / 2) := by
      unfold cosd deg
      exact Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith, by have := Real.pi_pos; nlinarith⟩
    have hrt : Real.sqrt xstar / 2 = cosd (α / 2) := by
      rw [hcos_half, show 4 * (cosd (α / 2)) ^ 2 = (2 * cosd (α / 2)) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]; ring
    have harc : 2 * arcsind (Real.sqrt xstar / 2) = 180 - α := by
      rw [hrt]
      have hcs : cosd (α / 2) = sind (90 - α / 2) := by
        unfold cosd sind deg
        rw [show (90 - α / 2) * Real.pi / 180 = Real.pi / 2 - α / 2 * Real.pi / 180 by ring,
          Real.sin_pi_div_two_sub]
      rw [hcs]; unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]; ring
    have hCeq : Cstar α xstar = 180 - α := by unfold Cstar; rw [harc, min_self]
    unfold Gcentral fEar; rw [hCeq, sind_180_sub]
    -- Trig identity: (1 + cos α) cot α + sin α = cot(α / 2)!
    have htrig : (1 + cosd α) * cotd α + sind α = cotd (α / 2) := by
      unfold cotd
      have hs_pos : 0 < sind α := by
        unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
      have hs2_pos : 0 < sind (α / 2) := by
        unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
      have hsin2 : sind α = 2 * sind (α / 2) * cosd (α / 2) := by
        unfold sind cosd deg
        rw [show α * Real.pi / 180 = 2 * (α / 2 * Real.pi / 180) by ring, Real.sin_two_mul]
      have hcos2 : 1 + cosd α = 2 * (cosd (α / 2)) ^ 2 := by
        unfold cosd deg
        rw [show α * Real.pi / 180 = 2 * (α / 2 * Real.pi / 180) by ring, Real.cos_two_mul]; ring
      have hpyth : (sind α) ^ 2 + (cosd α) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
      field_simp [ne_of_gt hs_pos, ne_of_gt hs2_pos]
      have hnum : cosd α * (1 + cosd α) + (sind α) ^ 2 = 2 * (cosd (α / 2)) ^ 2 := by
        linarith [hpyth, hcos2]
      have hnum' : (cosd α * (1 + cosd α) + (sind α) ^ 2) * sind (α / 2) =
          sind α * cosd (α / 2) := by
        rw [hnum, hsin2]; ring
      linarith [hnum']
    dsimp only [S, xstar, bConst]
    have h1 : (100 / Real.sqrt 3) * (2 + 2 * cosd α) * cotd α + 100 * (2 / Real.sqrt 3 * sind α) =
        100 * (2 / Real.sqrt 3) * ((1 + cosd α) * cotd α + sind α) := by ring
    rw [htrig] at h1
    linarith
  rw [hG_eq_S]
  -- Derivatives of S k t on [60, 120]:
  -- S' = (k + 4/3) - 50 bConst (π/180) / (sind (t/2))^2
  -- S'' = 50 bConst (π/180)^2 * cosd(t/2) / (sind (t/2))^3 > 0!
  have hd_S : ∀ k t, t ∈ Set.Ioo (30 : ℝ) 150 →
      HasDerivAt (S k) ((k + 4 / 3) - 50 * bConst * (Real.pi / 180) / (sind (t / 2)) ^ 2) t := by
    intro k t ht
    dsimp only [S]; unfold cotd
    have hs_pos : 0 < sind (t / 2) := by
      unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [ht.1])
        (by have := Real.pi_pos; nlinarith [ht.2])
    have hhalf : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by convert (hasDerivAt_id' t).div_const 2 using 1
    have hcos_d := (hasDerivAt_cosd (t / 2)).comp t hhalf
    have hsin_d := (hasDerivAt_sind (t / 2)).comp t hhalf
    have hcot_d := hcos_d.div hsin_d (ne_of_gt hs_pos)
    have hfull := (((hcot_d.const_mul (100 * bConst)).add ((hasDerivAt_id' t).const_mul (k + 4 / 3))).sub
      (hasDerivAt_const t 280)).sub (hasDerivAt_const t (60 * k))
    convert hfull using 1
    · ext u; dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
    · have hpyth : (sind (t / 2)) ^ 2 + (cosd (t / 2)) ^ 2 = 1 := by
        unfold sind cosd; exact Real.sin_sq_add_cos_sq _
      dsimp only [Function.comp_apply]
      field_simp [ne_of_gt hs_pos]; linear_combination 300 * bConst * Real.pi * hpyth
  have hS_60 : ∀ k, S k 60 = 0 := by
    intro k; dsimp only [S, bConst, cotd, cosd, sind, deg]
    rw [show (60 / 2 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    field_simp [h3ne]; ring
  have hcont_S : ∀ k, ContinuousOn (S k) (Set.Icc 60 120) := by
    intro k; dsimp only [S]; unfold cotd
    have hcot : ContinuousOn (fun t => cosd (t / 2) / sind (t / 2)) (Set.Icc 60 120) := by
      unfold cosd sind deg
      apply ContinuousOn.div
        (Real.continuous_cos.comp (((continuous_id.div_const _).mul continuous_const).div_const _)).continuousOn
        (Real.continuous_sin.comp (((continuous_id.div_const _).mul continuous_const).div_const _)).continuousOn
      intro t ht
      have : 0 < sind (t / 2) := by
        unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [ht.1])
          (by have := Real.pi_pos; nlinarith [ht.2])
      exact ne_of_gt this
    exact (((continuousOn_const.mul hcot).add (continuousOn_const.mul continuousOn_id)).sub
      continuousOn_const).sub continuousOn_const
  -- S' at 60: (k + 4/3) - 200 bConst (π/180) = (k + 4/3) - 400 π / (180 √3)
  -- Since 400 π / (180 √3) = 200 π / (90 √3):
  -- Upper bound: 200 * 3.14160 / (90 * 1.73205) = 628.32 / 155.8845 < 4.0308 < 4.0333 = 2.7 + 4/3!
  -- Lower bound: 200 * 3.14159 / (90 * 1.73206) > 4.0306!
  have hconst_ub : 50 * bConst * (Real.pi / 180) / (1 / 2 : ℝ) ^ 2 < 4.031 := by
    unfold bConst
    have h1 : 50 * (2 / Real.sqrt 3) * (Real.pi / 180) / (1 / 2 : ℝ) ^ 2 =
        400 * Real.pi / (180 * Real.sqrt 3) := by ring
    rw [h1, div_lt_iff₀ (by positivity)]
    linarith [pi_lt_314160, sqrt3_gt]
  have hS_d_mono : ∀ k a b, 60 ≤ a → a ≤ b → b ≤ 120 →
      (k + 4 / 3) - 50 * bConst * (Real.pi / 180) / (sind (a / 2)) ^ 2 ≤
      (k + 4 / 3) - 50 * bConst * (Real.pi / 180) / (sind (b / 2)) ^ 2 := by
    intro k a b ha60 hab hb120
    have hsa : 0 < sind (a / 2) := by
      unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
    have hsab : sind (a / 2) ≤ sind (b / 2) := by
      unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ a / 2), Real.pi_pos])
        (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
    have hdiv := div_le_div_of_nonneg_left (a := 50 * bConst * (Real.pi / 180))
      (by have := bConst_pos; have := Real.pi_pos; positivity)
      (by positivity : 0 < (sind (a / 2)) ^ 2) (by nlinarith : (sind (a / 2)) ^ 2 ≤ (sind (b / 2)) ^ 2)
    linarith
  have hs30 : sind (60 / 2) = 1 / 2 := by
    unfold sind deg; rw [show (60 / 2 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  -- Second derivative bound for S 2.4 on [60, 67.5]: S''(t) ≥ 0.08!
  have hS24_quad : ∀ t ∈ Set.Icc (60 : ℝ) 67.5,
      -0.3 * (t - 60) + 0.04 * (t - 60) ^ 2 ≤ S 2.4 t := by
    set q := fun t : ℝ => S 2.4 t - (-0.3 * (t - 60) + 0.04 * (t - 60) ^ 2)
    have hq_d1 : ∀ t ∈ Set.Ioo (30 : ℝ) 150, HasDerivAt q
        (((2.4 + 4 / 3) - 50 * bConst * (Real.pi / 180) / (sind (t / 2)) ^ 2) - (-0.3 + 0.08 * (t - 60))) t := by
      intro t ht
      have h1 := hd_S 2.4 t ht
      have h2 : HasDerivAt (fun u : ℝ => -0.3 * (u - 60) + 0.04 * (u - 60) ^ 2)
          (-0.3 + 0.08 * (t - 60)) t := by
        have ha := ((hasDerivAt_id' t).sub (hasDerivAt_const t 60)).const_mul (-0.3)
        have hb := (((hasDerivAt_id' t).sub (hasDerivAt_const t 60)).pow 2).const_mul 0.04
        convert ha.add hb using 1; dsimp only [Pi.sub_apply]; ring
      exact h1.sub h2
    -- Show q'(t) ≥ 0 on [60, 67.5] by showing q'(60) > 0 and q''(t) ≥ 0 on [60, 67.5]!
    have hq'_ge0 : ∀ t ∈ Set.Icc (60 : ℝ) 67.5,
        0 ≤ ((2.4 + 4 / 3) - 50 * bConst * (Real.pi / 180) / (sind (t / 2)) ^ 2) - (-0.3 + 0.08 * (t - 60)) := by
      set r := fun t : ℝ => ((2.4 + 4 / 3) - 50 * bConst * (Real.pi / 180) / (sind (t / 2)) ^ 2) -
        (-0.3 + 0.08 * (t - 60))
      have hr_d : ∀ t ∈ Set.Ioo (60 : ℝ) 67.5, HasDerivAt r
          (50 * bConst * (Real.pi / 180) ^ 2 * cosd (t / 2) / (sind (t / 2)) ^ 3 - 0.08) t := by
        intro t ht
        have hs_pos : 0 < sind (t / 2) := by
          unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [ht.1])
            (by have := Real.pi_pos; nlinarith [ht.2])
        have hhalf : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by convert (hasDerivAt_id' t).div_const 2 using 1
        have hsin2 : HasDerivAt (fun u : ℝ => (sind (u / 2)) ^ 2)
            ((Real.pi / 180) * sind (t / 2) * cosd (t / 2)) t := by
          have h := ((hasDerivAt_sind (t / 2)).comp t hhalf).pow 2
          convert h using 1
          · ext u; dsimp only [Function.comp_apply, Pi.pow_apply]
          · dsimp only [Function.comp_apply]; ring
        have hinv := (hasDerivAt_const t (50 * bConst * (Real.pi / 180))).div hsin2 (ne_of_gt (sq_pos_of_pos hs_pos))
        have hlin : HasDerivAt (fun u : ℝ => -0.3 + 0.08 * (u - 60)) 0.08 t := by
          convert (hasDerivAt_const t (-0.3 : ℝ)).add (((hasDerivAt_id' t).sub (hasDerivAt_const t 60)).const_mul 0.08) using 1
          ring
        have hfull := ((hasDerivAt_const t (2.4 + 4 / 3 : ℝ)).sub hinv).sub hlin
        convert hfull using 1
        have hsne : sind (t / 2) ≠ 0 := ne_of_gt hs_pos
        field_simp [hsne]; ring
      have hr_mono : MonotoneOn r (Set.Icc 60 67.5) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 60 67.5)
        · have hs_cont : ContinuousOn (fun t => 50 * bConst * (Real.pi / 180) / (sind (t / 2)) ^ 2) (Set.Icc 60 67.5) := by
            unfold sind deg
            apply ContinuousOn.div continuousOn_const
              (((Real.continuous_sin.comp (((continuous_id.div_const _).mul continuous_const).div_const _)).pow 2).continuousOn)
            intro t ht
            have : 0 < sind (t / 2) := by
              unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [ht.1])
                (by have := Real.pi_pos; nlinarith [ht.2])
            exact ne_of_gt (sq_pos_of_pos this)
          exact (continuousOn_const.sub hs_cont).sub
            (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        · intro t ht; rw [interior_Icc] at ht; exact (hr_d t ht).hasDerivWithinAt
        · intro t ht; rw [interior_Icc] at ht
          -- sind (t/2) ≤ sind 33.75 < 0.56, cotd (t/2) ≥ cotd 33.75 > 1.45!
          have hs_le : sind (t / 2) < 0.56 := by
            have h1 : sind (t / 2) ≤ sind 33.75 := by
              unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith [ht.1] : 0 ≤ t / 2), Real.pi_pos])
                (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos, ht.2])
            linarith [sind_33_75_lt]
          have hs_pos : 0 < sind (t / 2) := by
            unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith [ht.1])
              (by have := Real.pi_pos; nlinarith [ht.2])
          have hc_gt : (0.83 : ℝ) < cosd (t / 2) := by
            have h1 : cosd 33.75 ≤ cosd (t / 2) := by
              unfold cosd; exact cos_antitone_Icc (deg_nonneg (by linarith [ht.1] : 0 ≤ t / 2))
                (by linarith [deg_le_pi_div_two (t := 33.75) (by norm_num), Real.pi_pos])
                (by unfold deg; nlinarith [Real.pi_pos, ht.2])
            linarith [cosd_33_75_gt]
          -- 50 * bConst * (π/180)^2 * cosd(t/2) / (sind(t/2))^3 ≥ 50 * 1.1546 * (3.14159/180)^2 * 0.83 / 0.56^3 > 0.083 > 0.08!
          have hnum : (0.0145 : ℝ) < 50 * bConst * (Real.pi / 180) ^ 2 * cosd (t / 2) := by
            have hb := bConst_bounds.1
            have hpi := pi_gt_314159
            have h1 : (0.000304 : ℝ) < (Real.pi / 180) ^ 2 := by nlinarith
            have h2 : (0.0175 : ℝ) < 50 * bConst * (Real.pi / 180) ^ 2 := by nlinarith
            nlinarith
          have hsq_s : (sind (t / 2)) ^ 2 < 0.3136 := by nlinarith only [hs_pos, hs_le]
          have hden : (sind (t / 2)) ^ 3 < 0.176 := by nlinarith only [hsq_s, hs_pos, hs_le]
          have hdiv : (0.08 : ℝ) < 50 * bConst * (Real.pi / 180) ^ 2 * cosd (t / 2) / (sind (t / 2)) ^ 3 := by
            rw [lt_div_iff₀ (by positivity)]; nlinarith
          linarith
      intro t ht
      have h0 : 0 ≤ r 60 := by
        dsimp only [r]; rw [hs30]; linarith
      exact le_trans h0 (hr_mono ⟨le_rfl, by norm_num⟩ ht ht.1)
    have hq_mono : MonotoneOn q (Set.Icc 60 67.5) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 60 67.5)
        (((hcont_S 2.4).mono (Set.Icc_subset_Icc le_rfl (by norm_num))).sub
          ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
            (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))))
        (fun t ht => by rw [interior_Icc] at ht; exact (hq_d1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
      intro t ht; rw [interior_Icc] at ht; exact hq'_ge0 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    intro t ht
    have h0 : q 60 = 0 := by dsimp only [q]; rw [hS_60]; ring
    have h := hq_mono ⟨le_rfl, by norm_num⟩ ht ht.1
    rw [h0] at h; dsimp only [q] at h; linarith
  -- Also S' 2.4 (67.5) ≥ 0.3 > 0!
  have hS24_d675 : 0 ≤ (2.4 + 4 / 3) - 50 * bConst * (Real.pi / 180) / (sind (67.5 / 2)) ^ 2 := by
    have h1 : (67.5 / 2 : ℝ) = 33.75 := by norm_num
    rw [h1]
    have hs_ge : (0.55 : ℝ) < sind 33.75 := by
      have h := (deg_bounds (t := 33.75) (by norm_num)).1
      have hm := sin_monotone_Icc (by linarith [Real.pi_pos]) (deg_le_pi_div_two (t := 33.75) (by norm_num)) (le_of_lt h)
      have ht := sin_ge_S3 (x := 33.75 * 3.14159 / 180) (by norm_num)
      unfold sind; linarith
    have hsq : (0.3025 : ℝ) < (sind 33.75) ^ 2 := by nlinarith
    have hnum : 50 * bConst * (Real.pi / 180) < 1.008 := by
      have hb := bConst_bounds.2; have hpi := pi_lt_314160
      nlinarith only [hb, hpi, bConst_pos, Real.pi_pos]
    have hdiv : 50 * bConst * (Real.pi / 180) / (sind 33.75) ^ 2 < 3.4 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- K = 2.7: S 2.7 is increasing on [60, 120] and vanishes at 60!
    intro rfl
    have hm : MonotoneOn (S 2.7) (Set.Icc 60 120) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 60 120) (hcont_S 2.7)
        (fun t ht => by rw [interior_Icc] at ht; exact (hd_S 2.7 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
      intro t ht; rw [interior_Icc] at ht
      have h1 := hS_d_mono 2.7 60 t le_rfl (le_of_lt ht.1) (le_of_lt ht.2)
      rw [hs30] at h1; linarith
    have h := hm ⟨le_rfl, by norm_num⟩ ⟨hα60, hα120⟩ hα60
    rw [hS_60] at h; exact h
  · -- K = 2.4: ≥ -9/16 on [60, 120]
    intro rfl
    by_cases h67 : α ≤ 67.5
    · have hq := hS24_quad α ⟨hα60, h67⟩
      have hsq : 0 ≤ (0.2 * (α - 60) - 3 / 4) ^ 2 := sq_nonneg _
      linarith
    · push Not at h67
      have hm : MonotoneOn (S 2.4) (Set.Icc 67.5 120) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 67.5 120)
          ((hcont_S 2.4).mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
          (fun t ht => by rw [interior_Icc] at ht; exact (hd_S 2.4 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
        intro t ht; rw [interior_Icc] at ht
        exact le_trans hS24_d675 (hS_d_mono 2.4 67.5 t (by norm_num) (le_of_lt ht.1) (le_of_lt ht.2))
      have h1 := hm ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h67, hα120⟩ (le_of_lt h67)
      have h2 := hS24_quad 67.5 ⟨by norm_num, le_rfl⟩
      linarith
  · -- K = 2.4, α ≥ 67.5: ≥ 0
    intro rfl h67
    have hm : MonotoneOn (S 2.4) (Set.Icc 67.5 120) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 67.5 120)
        ((hcont_S 2.4).mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
        (fun t ht => by rw [interior_Icc] at ht; exact (hd_S 2.4 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
      intro t ht; rw [interior_Icc] at ht
      exact le_trans hS24_d675 (hS_d_mono 2.4 67.5 t (by norm_num) (le_of_lt ht.1) (le_of_lt ht.2))
    have h1 := hm ⟨le_rfl, by norm_num⟩ ⟨h67, hα120⟩ h67
    have h2 := hS24_quad 67.5 ⟨by norm_num, le_rfl⟩
    linarith

set_option maxHeartbeats 800000 in
/-- Upper endpoint `x = 4 (sind α)^2` bounds for `Gcentral K α x` on `[30, 60]` and `[90, 120]`. -/
private lemma Gcentral_upper_bounds {K α : ℝ} (hα30 : 30 ≤ α) (hα120 : α ≤ 120)
    (hK : K = 2.4 ∨ K = 2.7) :
    (α ≤ 60 → (K = 2.7 → 49 ≤ α → 0 ≤ Gcentral K α (4 * (sind α) ^ 2)) ∧
              (K = 2.4 → (α ≤ 49 → 8 ≤ Gcentral K α (4 * (sind α) ^ 2)) ∧
                         0 ≤ Gcentral K α (4 * (sind α) ^ 2))) ∧
    (90 ≤ α → 0 ≤ Gcentral K α (4 * (sind α) ^ 2)) := by
  have hs0 : 0 ≤ sind α := by
    unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith)
      (by have := Real.pi_pos; nlinarith)
  have hrt : Real.sqrt (4 * (sind α) ^ 2) / 2 = sind α := by
    rw [show 4 * (sind α) ^ 2 = (2 * sind α) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
  constructor
  · -- Case α ∈ [30, 60]: Cstar = 2 α, G = 200 bConst sind (2 α) - 40 + K (α - 60) - (8/3) α!
    intro hα60
    have hG_eq : Gcentral K α (4 * (sind α) ^ 2) =
        200 * bConst * sind (2 * α) - 40 + K * (α - 60) - (8 / 3) * α := by
      have harc : 2 * arcsind (Real.sqrt (4 * (sind α) ^ 2) / 2) = 2 * α := by
        rw [hrt]; unfold arcsind sind deg
        rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
      have hC : Cstar α (4 * (sind α) ^ 2) = 2 * α := by
        unfold Cstar; rw [harc]; exact min_eq_right (by linarith)
      unfold Gcentral fEar; rw [hC]
      have hsin2 : sind (2 * α) = 2 * sind α * cosd α := by
        unfold sind cosd deg
        rw [show (2 * α) * Real.pi / 180 = 2 * (α * Real.pi / 180) by ring, Real.sin_two_mul]
      have hcot : 4 * (sind α) ^ 2 * cotd α = 2 * sind (2 * α) := by
        unfold cotd
        have hs_pos : 0 < sind α := by
          unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
        field_simp [ne_of_gt hs_pos]; linarith [hsin2]
      have hterm : (100 / Real.sqrt 3) * (4 * (sind α) ^ 2) * cotd α = 100 * bConst * sind (2 * α) := by
        unfold bConst; rw [mul_assoc, hcot]; ring
      linarith
    have hconc : ∀ k, ConcaveOn ℝ (Set.Icc (30 : ℝ) 60)
        (fun t => 200 * bConst * sind (2 * t) - 40 + k * (t - 60) - (8 / 3) * t) := by
      intro k
      have hd : ∀ t, HasDerivAt (fun u => 200 * bConst * sind (2 * u) - 40 + k * (u - 60) - (8 / 3) * u)
          (400 * bConst * (Real.pi / 180) * cosd (2 * t) + k - 8 / 3) t := by
        intro t
        have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by convert (hasDerivAt_id' t).const_mul 2 using 1; norm_num
        have h1 := (((hasDerivAt_sind (2 * t)).comp t h2).const_mul (200 * bConst)).sub (hasDerivAt_const t 40)
        have h3 := ((hasDerivAt_id' t).sub (hasDerivAt_const t 60)).const_mul k
        have h4 := (hasDerivAt_id' t).const_mul (8 / 3)
        convert (h1.add h3).sub h4 using 1
        · ext u; dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
        · ring
      apply concaveOn_of_hasDerivWithinAt_anti (convex_Icc 30 60)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt)
      intro a ha b hb hab
      rw [interior_Icc] at ha hb
      have hc := cos_antitone_Icc (a := deg (2 * a)) (b := deg (2 * b))
        (deg_nonneg (by linarith [ha.1]))
        (by unfold deg; nlinarith only [Real.pi_pos, hb.2])
        (by unfold deg; nlinarith only [Real.pi_pos, hab])
      have hcoef : 0 < 400 * bConst * (Real.pi / 180) :=
        mul_pos (mul_pos (by norm_num) bConst_pos) (div_pos Real.pi_pos (by norm_num))
      dsimp only; unfold cosd; nlinarith only [hc, hcoef]
    have hat60 : ∀ k, 200 * bConst * sind (2 * 60) - 40 + k * (60 - 60) - (8 / 3) * 60 = 0 := by
      intro k
      have h120 : sind (2 * 60) = Real.sqrt 3 / 2 := by
        rw [show (2 * 60 : ℝ) = 180 - 60 by norm_num, sind_180_sub]
        unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
      rw [h120]; unfold bConst
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]; ring
    have hat49_27 : 0 ≤ 200 * bConst * sind (2 * 49) - 40 + 2.7 * (49 - 60) - (8 / 3) * 49 := by
      rw [show (2 * 49 : ℝ) = 98 by norm_num]
      nlinarith only [bConst_bounds.1, sind_98_gt]
    have hat49_24 : 8 ≤ 200 * bConst * sind (2 * 49) - 40 + 2.4 * (49 - 60) - (8 / 3) * 49 := by
      rw [show (2 * 49 : ℝ) = 98 by norm_num]
      nlinarith only [bConst_bounds.1, sind_98_gt]
    have hat30_24 : 8 ≤ 200 * bConst * sind (2 * 30) - 40 + 2.4 * (30 - 60) - (8 / 3) * 30 := by
      have h60 : sind (2 * 30) = Real.sqrt 3 / 2 := by
        unfold sind deg; rw [show (2 * 30 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
      rw [h60]; unfold bConst
      have h1 : 200 * (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 200 := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
      linarith
    rw [hG_eq]
    refine ⟨?_, ?_⟩
    · intro rfl h49
      exact concaveOn_ge_of_endpoints
        (f := fun t => 200 * bConst * sind (2 * t) - 40 + 2.7 * (t - 60) - (8 / 3) * t)
        ((hconc 2.7).subset (Set.Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc 49 60))
        ⟨h49, hα60⟩ hat49_27 (by linarith [hat60 2.7])
    · intro rfl
      refine ⟨fun h49 => ?_, ?_⟩
      · exact concaveOn_ge_of_endpoints
          (f := fun t => 200 * bConst * sind (2 * t) - 40 + 2.4 * (t - 60) - (8 / 3) * t)
          ((hconc 2.4).subset (Set.Icc_subset_Icc le_rfl (by norm_num)) (convex_Icc 30 49))
          ⟨hα30, h49⟩ hat30_24 hat49_24
      · exact concaveOn_ge_of_endpoints
          (f := fun t => 200 * bConst * sind (2 * t) - 40 + 2.4 * (t - 60) - (8 / 3) * t)
          (hconc 2.4) ⟨hα30, hα60⟩ (by linarith) (by linarith [hat60 2.4])
  · -- Case α ∈ [90, 120]: Cstar = 180 - α, G ≥ 200 cosd α + (K + 4/3) α - 180 - 60 K ≥ 0!
    intro hα90
    have hC : Cstar α (4 * (sind α) ^ 2) = 180 - α := by
      unfold Cstar; rw [hrt]
      have harc : 2 * arcsind (sind α) = 2 * (180 - α) := by
        rw [← sind_180_sub α]; unfold arcsind sind deg
        rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]
      rw [harc]; exact min_eq_left (by linarith)
    unfold Gcentral fEar; rw [hC, sind_180_sub]
    have hsin2 : sind (2 * α) = 2 * sind α * cosd α := by
      unfold sind cosd deg
      rw [show (2 * α) * Real.pi / 180 = 2 * (α * Real.pi / 180) by ring, Real.sin_two_mul]
    have hcot : 4 * (sind α) ^ 2 * cotd α = 2 * sind (2 * α) := by
      unfold cotd
      have hs_pos : 0 < sind α := by
        unfold sind deg; exact sin_pos_of_Ioo (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
      field_simp [ne_of_gt hs_pos]; linarith [hsin2]
    have hterm : (100 / Real.sqrt 3) * (4 * (sind α) ^ 2) * cotd α = 100 * bConst * sind (2 * α) := by
      unfold bConst; rw [mul_assoc, hcot]; ring
    have hG_simp : (100 / Real.sqrt 3) * (4 * (sind α) ^ 2) * cotd α - 20 + K * (α - 60) -
        ((4 / 3) * (180 - α - 60) - 100 * (bConst * sind α - 1)) =
        100 * bConst * sind α * (1 + 2 * cosd α) + (K + 4 / 3) * α - 280 - 60 * K := by
      rw [hterm, hsin2]; ring
    rw [hG_simp]
    -- Since α ∈ [90, 120], sind α ≥ √3/2 and cosd α ≥ -1/2 (so 1 + 2 cosd α ≥ 0)!
    have hsin_ge : Real.sqrt 3 / 2 ≤ sind α := by
      rw [← sind_180_sub α]
      have h1 : sind 60 ≤ sind (180 - α) := by
        unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
          (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
      rw [show sind 60 = Real.sqrt 3 / 2 by
        unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]] at h1
      exact h1
    have hcos_ge : -(1 / 2 : ℝ) ≤ cosd α := by
      have h1 : cosd 120 ≤ cosd α := by
        unfold cosd; exact cos_antitone_Icc (deg_nonneg (by linarith))
          (by unfold deg; nlinarith only [Real.pi_pos]) (by unfold deg; nlinarith only [Real.pi_pos, hα120])
      have h120 : cosd 120 = -(1 / 2 : ℝ) := by
        unfold cosd deg
        rw [show (120 : ℝ) * Real.pi / 180 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      linarith
    have hbs_ge1 : 1 ≤ bConst * sind α := by
      have hb3 : bConst * (Real.sqrt 3 / 2) = 1 := by
        unfold bConst; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
      nlinarith only [bConst_pos, hb3, hsin_ge]
    have hlb : 200 * cosd α + (K + 4 / 3) * α - 180 - 60 * K ≤
        100 * bConst * sind α * (1 + 2 * cosd α) + (K + 4 / 3) * α - 280 - 60 * K := by
      nlinarith only [hbs_ge1, hcos_ge]
    -- Show L(t) = 200 cosd t + (K + 4/3) t - 180 - 60 K is ≥ 0 at 90 and increasing on [90, 120]!
    have hmono : MonotoneOn (fun t => 200 * cosd t + (K + 4 / 3) * t - 180 - 60 * K) (Set.Icc 90 120) := by
      have hd : ∀ t, HasDerivAt (fun u => 200 * cosd u + (K + 4 / 3) * u - 180 - 60 * K)
          ((K + 4 / 3) - 200 * (Real.pi / 180) * sind t) t := by
        intro t
        have h1 := ((hasDerivAt_cosd t).const_mul 200).add ((hasDerivAt_id' t).const_mul (K + 4 / 3))
        convert (h1.sub (hasDerivAt_const t 180)).sub (hasDerivAt_const t (60 * K)) using 1; ring
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 90 120)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt)
      intro t _
      have hs1 : sind t ≤ 1 := Real.sin_le_one _
      have h200 : 200 * (Real.pi / 180) < 3.5 := by linarith [pi_lt_314160]
      have hK_ge : (2.4 : ℝ) ≤ K := by rcases hK with rfl | rfl <;> norm_num
      have hmul : 200 * (Real.pi / 180) * sind t ≤ 200 * (Real.pi / 180) * 1 :=
        mul_le_mul_of_nonneg_left hs1 (by have := Real.pi_pos; positivity)
      linarith
    have hat90 : 0 ≤ 200 * cosd 90 + (K + 4 / 3) * 90 - 180 - 60 * K := by
      have hc90 : cosd 90 = 0 := by
        unfold cosd deg; rw [show (90 : ℝ) * Real.pi / 180 = Real.pi / 2 by ring, Real.cos_pi_div_two]
      rw [hc90]; rcases hK with rfl | rfl <;> norm_num
    have hval := hmono ⟨le_rfl, by norm_num⟩ ⟨hα90, hα120⟩ hα90
    linarith

/-- Pointwise lower bound on `Gcentral K α x` for `1 ≤ x ≤ 4 (sind α)^2`, combining endpoints and breakpoint. -/
private lemma Gcentral_pointwise {K α x : ℝ} (hα30 : 30 < α) (hα120 : α < 120)
    (hx1 : 1 ≤ x) (hx_ub : x ≤ 4 * (sind α) ^ 2) (hK : K = 2.4 ∨ K = 2.7) :
    (K = 2.7 → 49 ≤ α → 0 ≤ Gcentral K α x) ∧
    (K = 2.4 → -(9 / 16 : ℝ) ≤ Gcentral K α x) ∧
    (K = 2.4 → α ≤ 45 → 0.70 ≤ Gcentral K α x) ∧
    (K = 2.4 → 45 ≤ α → α ≤ 49 → 1.7 ≤ Gcentral K α x) ∧
    (K = 2.4 → 67.5 ≤ α → 0 ≤ Gcentral K α x) := by
  have hx1_b := Gcentral_x1_bounds (K := K) (le_of_lt hα30) (le_of_lt hα120)
  have hup_b := Gcentral_upper_bounds (K := K) (le_of_lt hα30) (le_of_lt hα120) hK
  -- Helper: concavity of x ↦ Gcentral K α x on [1, b] whenever b < 4 and 2 arcsind(√b/2) ≤ 180 - α
  have hconc_below : ∀ {b : ℝ}, 1 ≤ b → b < 4 →
      (∀ t ∈ Set.Icc (1 : ℝ) b, Cstar α t = 2 * arcsind (Real.sqrt t / 2)) →
      ConcaveOn ℝ (Set.Icc (1 : ℝ) b) (fun t => Gcentral K α t) := by
    intro b hb1 hb4 hCeq
    have hcvx := convex_fEar_arcsin hb1 hb4
    refine ⟨convex_Icc 1 b, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    have hmid := convex_Icc (1 : ℝ) b hu hv ht₁ ht₂ ht12
    have hf := hcvx.2 hu hv ht₁ ht₂ ht12
    unfold Gcentral
    dsimp only
    rw [hCeq u hu, hCeq v hv, hCeq _ hmid]
    simp only [smul_eq_mul] at hf ⊢
    have hlin : t₁ * (-20 + K * (α - 60)) + t₂ * (-20 + K * (α - 60)) = -20 + K * (α - 60) := by
      linear_combination (-20 + K * (α - 60)) * ht12
    linarith
  -- Helper: above breakpoint xstar = 2 + 2 cosd α (when α ≥ 60), Gcentral is affine in x!
  have haff_above : ∀ {a b : ℝ}, 60 ≤ α → 2 + 2 * cosd α ≤ a → a ≤ b → b ≤ 4 →
      (∀ t ∈ Set.Icc a b, Cstar α t = 180 - α) →
      ConcaveOn ℝ (Set.Icc a b) (fun t => Gcentral K α t) := by
    intro a b _ _ _ _ hCeq
    refine ⟨convex_Icc a b, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    have hmid := convex_Icc a b hu hv ht₁ ht₂ ht12
    unfold Gcentral; dsimp only; rw [hCeq u hu, hCeq v hv, hCeq _ hmid]
    simp only [smul_eq_mul]
    have hlin : t₁ * (-20 + K * (α - 60) - fEar (180 - α)) +
        t₂ * (-20 + K * (α - 60) - fEar (180 - α)) = -20 + K * (α - 60) - fEar (180 - α) := by
      linear_combination (-20 + K * (α - 60) - fEar (180 - α)) * ht12
    linarith
  have hC_below_le60 : α ≤ 60 → ∀ t ∈ Set.Icc (1 : ℝ) (4 * (sind α) ^ 2),
      Cstar α t = 2 * arcsind (Real.sqrt t / 2) := by
    intro hα60 t ht
    unfold Cstar; apply min_eq_right
    have hs60 : sind α ≤ Real.sqrt 3 / 2 := by
      have h1 : sind α ≤ sind 60 := by
        unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ α), Real.pi_pos])
          (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
      rw [show sind 60 = Real.sqrt 3 / 2 by
        unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]] at h1
      exact h1
    have hle3 : t ≤ 3 := by
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs0 : 0 ≤ sind α := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
      nlinarith [ht.2]
    have harc120 : 2 * arcsind (Real.sqrt t / 2) ≤ 120 := by
      have h1 : Real.sqrt t / 2 ≤ Real.sqrt 3 / 2 := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hle3) (by norm_num)
      have h60 : arcsind (Real.sqrt 3 / 2) = 60 := by
        unfold arcsind
        rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]; norm_num
      have hle : arcsind (Real.sqrt t / 2) ≤ arcsind (Real.sqrt 3 / 2) := by
        unfold arcsind; apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
        have := Real.arcsin_le_arcsin h1; linarith
      linarith
    linarith
  have hge60_setup : 60 ≤ α →
      let xstar := 2 + 2 * cosd α
      1 ≤ xstar ∧ xstar ≤ 4 * (sind α) ^ 2 ∧ xstar < 4 ∧
      (∀ t ∈ Set.Icc (1 : ℝ) xstar, Cstar α t = 2 * arcsind (Real.sqrt t / 2)) ∧
      (∀ t ∈ Set.Icc xstar (4 * (sind α) ^ 2), Cstar α t = 180 - α) := by
    intro hα60
    dsimp only
    set xstar := 2 + 2 * cosd α
    have hc_ge : -(1 / 2 : ℝ) ≤ cosd α := by
      have h1 : cosd 120 ≤ cosd α := by
        unfold cosd; exact cos_antitone_Icc (deg_nonneg (by linarith))
          (by unfold deg; nlinarith only [Real.pi_pos]) (by unfold deg; nlinarith only [Real.pi_pos, hα120])
      rw [show cosd 120 = -(1 / 2 : ℝ) by
        unfold cosd deg; rw [show (120 : ℝ) * Real.pi / 180 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]] at h1
      exact h1
    have hc_le : cosd α ≤ 1 / 2 := by
      have h1 : cosd α ≤ cosd 60 := by
        unfold cosd; exact cos_antitone_Icc (deg_nonneg (t := 60) (by norm_num))
          (by unfold deg; nlinarith only [Real.pi_pos, hα120]) (by unfold deg; nlinarith only [Real.pi_pos, hα60])
      rw [show cosd 60 = 1 / 2 by
        unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three]] at h1
      exact h1
    have hpyth : (sind α) ^ 2 + (cosd α) ^ 2 = 1 := by unfold sind cosd; exact Real.sin_sq_add_cos_sq _
    have hxs1 : 1 ≤ xstar := by dsimp only [xstar]; linarith
    have hxs_le : xstar ≤ 4 * (sind α) ^ 2 := by
      -- 4 sin^2 α - (2 + 2 cos α) = 4(1 - cos^2 α) - 2 - 2 cos α = 2(1 - cos α)(1 + 2 cos α) ≥ 0!
      dsimp only [xstar]; nlinarith [hpyth, Real.cos_le_one (deg α)]
    have hxs4 : xstar < 4 := by dsimp only [xstar]; linarith
    have harc_xs : 2 * arcsind (Real.sqrt xstar / 2) = 180 - α := by
      have hcos_half : xstar = 4 * (cosd (α / 2)) ^ 2 := by
        dsimp only [xstar]; unfold cosd deg
        rw [show α * Real.pi / 180 = 2 * (α / 2 * Real.pi / 180) by ring, Real.cos_two_mul]; ring
      have hc0 : 0 ≤ cosd (α / 2) := by
        unfold cosd deg
        exact Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith, by have := Real.pi_pos; nlinarith⟩
      have hrt : Real.sqrt xstar / 2 = cosd (α / 2) := by
        rw [hcos_half, show 4 * (cosd (α / 2)) ^ 2 = (2 * cosd (α / 2)) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]; ring
      rw [hrt]
      have hcs : cosd (α / 2) = sind (90 - α / 2) := by
        unfold cosd sind deg
        rw [show (90 - α / 2) * Real.pi / 180 = Real.pi / 2 - α / 2 * Real.pi / 180 by ring, Real.sin_pi_div_two_sub]
      rw [hcs]; unfold arcsind sind deg
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos; field_simp [hpi]; ring
    refine ⟨hxs1, hxs_le, hxs4, ?_, ?_⟩
    · intro t ht; unfold Cstar; apply min_eq_right
      rw [← harc_xs]; unfold arcsind
      have hm := Real.arcsin_le_arcsin (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (by norm_num : (0 : ℝ) ≤ 2))
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 180)) (le_of_lt Real.pi_pos)
      linarith
    · intro t ht; unfold Cstar; apply min_eq_left
      rw [← harc_xs]; unfold arcsind
      have hm := Real.arcsin_le_arcsin (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht.1) (by norm_num : (0 : ℝ) ≤ 2))
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 180)) (le_of_lt Real.pi_pos)
      linarith
  -- Helper: for α ∈ [60, 120], any lower bound M ≤ min(G(1), G(xstar)) and (α ≥ 90 → M ≤ G(4 sin^2 α)) holds for all x!
  have hge60_interp : ∀ M : ℝ, 60 ≤ α →
      M ≤ Gcentral K α 1 → M ≤ Gcentral K α (2 + 2 * cosd α) →
      (90 ≤ α → M ≤ Gcentral K α (4 * (sind α) ^ 2)) →
      M ≤ Gcentral K α x := by
    intro M hα60 h1 hxs h90
    have ⟨hxs1, hxs_le, hxs4, hC1, hC2⟩ := hge60_setup hα60
    by_cases hle : x ≤ 2 + 2 * cosd α
    · exact concaveOn_ge_of_endpoints (hconc_below hxs1 hxs4 hC1) ⟨hx1, hle⟩ h1 hxs
    · push Not at hle
      by_cases hα90 : α ≤ 90
      · -- On [60, 90], cotd α ≥ 0, and above xstar, Gcentral is affine with positive slope (100/√3) cotd α!
        have hcot0 : 0 ≤ cotd α := by
          unfold cotd
          apply div_nonneg
          · unfold cosd deg; exact Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith, by have := Real.pi_pos; nlinarith⟩
          · unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
        have hCx := hC2 x ⟨le_of_lt hle, hx_ub⟩
        have hCxs := hC2 (2 + 2 * cosd α) ⟨le_rfl, hxs_le⟩
        unfold Gcentral at hxs ⊢; rw [hCx]; rw [hCxs] at hxs
        have : 0 ≤ (100 / Real.sqrt 3) * (x - (2 + 2 * cosd α)) * cotd α := by positivity
        linarith
      · push Not at hα90
        have h4 : 4 * (sind α) ^ 2 ≤ 4 := by
          have hs1 : sind α ≤ 1 := Real.sin_le_one (deg α)
          have h0 : 0 ≤ sind α := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
          nlinarith only [hs1, h0]
        exact concaveOn_ge_of_endpoints (haff_above hα60 le_rfl hxs_le h4 hC2) ⟨le_of_lt hle, hx_ub⟩
          hxs (h90 (le_of_lt hα90))
  -- Now prove all 5 conclusions!
  have h4s_lt4 : α ≤ 60 → 4 * (sind α) ^ 2 < 4 := by
    intro hα60
    have hs : sind α ≤ Real.sqrt 3 / 2 := by
      have h1 : sind α ≤ sind 60 := by
        unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ α), Real.pi_pos])
          (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
      rw [show sind 60 = Real.sqrt 3 / 2 by
        unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]] at h1
      exact h1
    have hs0 : 0 ≤ sind α := by unfold sind deg; exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h4s_ge1 : 1 ≤ 4 * (sind α) ^ 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) K = 2.7, α ≥ 49 => G ≥ 0
    intro rfl h49
    by_cases hα60 : α ≤ 60
    · exact concaveOn_ge_of_endpoints (hconc_below h4s_ge1 (h4s_lt4 hα60) (hC_below_le60 hα60))
        ⟨hx1, hx_ub⟩ (by linarith [hx1_b.1 rfl h49]) ((hup_b.1 hα60).1 rfl h49)
    · push Not at hα60
      have hbp := Gcentral_breakpoint_bounds (K := 2.7) (le_of_lt hα60) (le_of_lt hα120)
      exact hge60_interp 0 (le_of_lt hα60) (by linarith [hx1_b.1 rfl h49]) (hbp.1 rfl) hup_b.2
  · -- (2) K = 2.4 => G ≥ -9/16
    intro rfl
    by_cases hα60 : α ≤ 60
    · exact concaveOn_ge_of_endpoints (hconc_below h4s_ge1 (h4s_lt4 hα60) (hC_below_le60 hα60))
        ⟨hx1, hx_ub⟩ (by linarith [hx1_b.2.1 rfl]) (by linarith [((hup_b.1 hα60).2 rfl).2])
    · push Not at hα60
      have hbp := Gcentral_breakpoint_bounds (K := 2.4) (le_of_lt hα60) (le_of_lt hα120)
      exact hge60_interp (-(9 / 16)) (le_of_lt hα60) (by linarith [hx1_b.2.1 rfl]) (hbp.2.1 rfl)
        (fun h90 => by linarith [hup_b.2 h90])
  · -- (3) K = 2.4, α ≤ 45 => G ≥ 0.70
    intro rfl h45
    exact concaveOn_ge_of_endpoints (hconc_below h4s_ge1 (h4s_lt4 (by linarith)) (hC_below_le60 (by linarith)))
      ⟨hx1, hx_ub⟩ (hx1_b.2.1 rfl) (by linarith [((hup_b.1 (by linarith)).2 rfl).1 (by linarith)])
  · -- (4) K = 2.4, 45 ≤ α ≤ 49 => G ≥ 1.7
    intro rfl h45 h49
    exact concaveOn_ge_of_endpoints (hconc_below h4s_ge1 (h4s_lt4 (by linarith)) (hC_below_le60 (by linarith)))
      ⟨hx1, hx_ub⟩ (hx1_b.2.2 rfl h45 h49) (by linarith [((hup_b.1 (by linarith)).2 rfl).1 h49])
  · -- (5) K = 2.4, α ≥ 67.5 => G ≥ 0
    intro rfl h67
    have hbp := Gcentral_breakpoint_bounds (K := 2.4) (by linarith) (le_of_lt hα120)
    exact hge60_interp 0 (by linarith) (by linarith [hx1_b.2.1 rfl]) (hbp.2.2 rfl h67) hup_b.2

/-- Lemma 9.4 (`centralarea`, `(eq:C)`): for any central triangle with squared side lengths
`x₁, x₂, x₃ ≥ 1` and circumradius `< 1` (so `xᵢ ≤ 4 (sind αᵢ)^2` and `30 < αᵢ < 120`),
`fEar (Cstar α₁ x₁) + fEar (Cstar α₂ x₂) + fEar (Cstar α₃ x₃) ≤ 100 * (Btri x₁ x₂ x₃ - 1) + 40`. -/
theorem centralarea_bound {x₁ x₂ x₃ : ℝ}
    (hx1 : 1 ≤ x₁) (hx2 : 1 ≤ x₂) (hx3 : 1 ≤ x₃)
    (hh : 0 < heronExpr x₁ x₂ x₃)
    (hα1 : 30 < angTri x₁ x₂ x₃) (hα2 : 30 < angTri x₂ x₃ x₁) (hα3 : 30 < angTri x₃ x₁ x₂)
    (hub1 : x₁ ≤ 4 * (sind (angTri x₁ x₂ x₃)) ^ 2)
    (hub2 : x₂ ≤ 4 * (sind (angTri x₂ x₃ x₁)) ^ 2)
    (hub3 : x₃ ≤ 4 * (sind (angTri x₃ x₁ x₂)) ^ 2) :
    let α₁ := angTri x₁ x₂ x₃
    let α₂ := angTri x₂ x₃ x₁
    let α₃ := angTri x₃ x₁ x₂
    fEar (Cstar α₁ x₁) + fEar (Cstar α₂ x₂) + fEar (Cstar α₃ x₃) ≤
      100 * (Btri x₁ x₂ x₃ - 1) + 40 := by
  dsimp only
  set α₁ := angTri x₁ x₂ x₃
  set α₂ := angTri x₂ x₃ x₁
  set α₃ := angTri x₃ x₁ x₂
  have hsum := angTri_sum_eq_180 (by linarith) (by linarith) (by linarith) hh
  have hB := Btri_eq_cot_sum (by linarith) (by linarith) (by linarith) hh
  -- Notice: Gcentral K α₁ x₁ + Gcentral K α₂ x₂ + Gcentral K α₃ x₃
  --   = 100 B - 60 - (fEar C*1 + fEar C*2 + fEar C*3) = (100(B - 1) + 40) - ∑ fEar C*i!
  have hG_sum : ∀ K, Gcentral K α₁ x₁ + Gcentral K α₂ x₂ + Gcentral K α₃ x₃ =
      100 * (Btri x₁ x₂ x₃ - 1) + 40 -
      (fEar (Cstar α₁ x₁) + fEar (Cstar α₂ x₂) + fEar (Cstar α₃ x₃)) := by
    intro K; unfold Gcentral; rw [hB]
    have hK0 : K * (α₁ - 60) + K * (α₂ - 60) + K * (α₃ - 60) = 0 := by
      have : (α₁ - 60) + (α₂ - 60) + (α₃ - 60) = 0 := by linarith
      linear_combination K * this
    have hcot : (100 / Real.sqrt 3) * x₁ * cotd α₁ + (100 / Real.sqrt 3) * x₂ * cotd α₂ +
        (100 / Real.sqrt 3) * x₃ * cotd α₃ =
        100 * ((x₁ * cotd α₁ + x₂ * cotd α₂ + x₃ * cotd α₃) / Real.sqrt 3) := by ring
    linarith
  have h120_1 : α₁ < 120 := by linarith
  have h120_2 : α₂ < 120 := by linarith
  have h120_3 : α₃ < 120 := by linarith
  -- Choose K = 2.7 if min(α₁, α₂, α₃) ≥ 49, else K = 2.4!
  by_cases h49 : 49 ≤ α₁ ∧ 49 ≤ α₂ ∧ 49 ≤ α₃
  · have g1 := (Gcentral_pointwise hα1 h120_1 hx1 hub1 (Or.inr rfl)).1 rfl h49.1
    have g2 := (Gcentral_pointwise hα2 h120_2 hx2 hub2 (Or.inr rfl)).1 rfl h49.2.1
    have g3 := (Gcentral_pointwise hα3 h120_3 hx3 hub3 (Or.inr rfl)).1 rfl h49.2.2
    linarith [hG_sum 2.7]
  · -- At least one angle < 49; use K = 2.4!
    have gp1 := Gcentral_pointwise (K := 2.4) hα1 h120_1 hx1 hub1 (Or.inl rfl)
    have gp2 := Gcentral_pointwise (K := 2.4) hα2 h120_2 hx2 hub2 (Or.inl rfl)
    have gp3 := Gcentral_pointwise (K := 2.4) hα3 h120_3 hx3 hub3 (Or.inl rfl)
    have hlow1 := gp1.2.1 rfl
    have hlow2 := gp2.2.1 rfl
    have hlow3 := gp3.2.1 rfl
    have hpos_sum : 0 ≤ Gcentral 2.4 α₁ x₁ + Gcentral 2.4 α₂ x₂ + Gcentral 2.4 α₃ x₃ := by
      -- Subcase A: some angle ≤ 45 => largest angle ≥ (180 - 45)/2 = 67.5 (G ≥ 0), smallest gives ≥ 0.70, middle ≥ -9/16!
      by_cases h45 : α₁ ≤ 45 ∨ α₂ ≤ 45 ∨ α₃ ≤ 45
      · rcases h45 with h1 | h2 | h3
        · have g1 := gp1.2.2.1 rfl h1
          by_cases h23 : α₂ ≤ α₃
          · have g3 := gp3.2.2.2.2 rfl (by linarith); linarith
          · have g2 := gp2.2.2.2.2 rfl (by linarith); linarith
        · have g2 := gp2.2.2.1 rfl h2
          by_cases h13 : α₁ ≤ α₃
          · have g3 := gp3.2.2.2.2 rfl (by linarith); linarith
          · have g1 := gp1.2.2.2.2 rfl (by linarith); linarith
        · have g3 := gp3.2.2.1 rfl h3
          by_cases h12 : α₁ ≤ α₂
          · have g2 := gp2.2.2.2.2 rfl (by linarith); linarith
          · have g1 := gp1.2.2.2.2 rfl (by linarith); linarith
      · -- Subcase B: all angles > 45 and at least one < 49 => that angle ∈ (45, 49) gives ≥ 1.7, others ≥ -9/16!
        push Not at h45
        have hlt49 : α₁ < 49 ∨ α₂ < 49 ∨ α₃ < 49 := by
          by_contra hall; push Not at hall; exact h49 ⟨hall.1, hall.2.1, hall.2.2⟩
        rcases hlt49 with h1 | h2 | h3
        · have g1 := gp1.2.2.2.1 rfl (le_of_lt h45.1) (le_of_lt h1); linarith
        · have g2 := gp2.2.2.2.1 rfl (le_of_lt h45.2.1) (le_of_lt h2); linarith
        · have g3 := gp3.2.2.2.1 rfl (le_of_lt h45.2.2) (le_of_lt h3); linarith
    linarith [hG_sum 2.4]

end Conjectures.ArxivProblems.TriangularMinusOneAux
