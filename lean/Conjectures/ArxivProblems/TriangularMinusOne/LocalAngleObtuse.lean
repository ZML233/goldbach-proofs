import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Conjectures.ArxivProblems.TriangularMinusOne.LocalAngleBase

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Cases 1 (γ ≥ 90, including right-triangle bound eq:W6) and 2 (γ ≤ 90, y ≤ 2 via separate
concavity of 100 B - Q) of Lemma 3.2 (facebound, Appendix E) for the Erdős–Oler conjecture proof,
following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real

/-! ### Abstract triangle area and angles in terms of squared side lengths -/

/-- Heron polynomial `4 x y - (x + y - z)^2 = 16 area^2`. -/
def heronExpr (x y z : ℝ) : ℝ := 4 * x * y - (x + y - z) ^ 2

lemma heronExpr_cyc (x y z : ℝ) : heronExpr x y z = heronExpr y z x := by
  unfold heronExpr; ring

lemma heronExpr_swap (x y z : ℝ) : heronExpr x y z = heronExpr y x z := by
  unfold heronExpr; ring

/-- Normalized area `B = √(heronExpr x y z) / √3`. -/
noncomputable def Btri (x y z : ℝ) : ℝ := Real.sqrt (heronExpr x y z) / Real.sqrt 3

lemma Btri_cyc (x y z : ℝ) : Btri x y z = Btri y z x := by
  unfold Btri; rw [heronExpr_cyc]

lemma Btri_swap (x y z : ℝ) : Btri x y z = Btri y x z := by
  unfold Btri; rw [heronExpr_swap]

/-- Angle (in degrees) opposite squared side `x` in a triangle with squared sides `x, y, z`. -/
noncomputable def angTri (x y z : ℝ) : ℝ :=
  Real.arccos ((y + z - x) / (2 * Real.sqrt (y * z))) * 180 / Real.pi

lemma angTri_swap (x y z : ℝ) : angTri x y z = angTri x z y := by
  unfold angTri
  have h1 : y + z - x = z + y - x := by ring
  have h2 : y * z = z * y := mul_comm y z
  rw [h1, h2]

lemma angTri_bounds (x y z : ℝ) : 0 ≤ angTri x y z ∧ angTri x y z ≤ 180 := by
  unfold angTri
  have hpi := Real.pi_pos
  have h1 := Real.arccos_nonneg ((y + z - x) / (2 * Real.sqrt (y * z)))
  have h2 := Real.arccos_le_pi ((y + z - x) / (2 * Real.sqrt (y * z)))
  exact ⟨by positivity, by rw [div_le_iff₀ hpi]; linarith⟩

lemma abs_cos_arg_le_one {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hh : 0 ≤ heronExpr x y z) :
    |(y + z - x) / (2 * Real.sqrt (y * z))| ≤ 1 := by
  have hyz : 0 < y * z := mul_pos hy hz
  have hden : 0 < 2 * Real.sqrt (y * z) := by positivity
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  have hh' : 0 ≤ 4 * y * z - (y + z - x) ^ 2 := by
    have : heronExpr x y z = 4 * y * z - (y + z - x) ^ 2 := by unfold heronExpr; ring
    linarith
  have hsq : (y + z - x) ^ 2 ≤ (2 * Real.sqrt (y * z)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hyz)]; linarith
  exact abs_le_of_sq_le_sq hsq (le_of_lt hden)

lemma cosd_angTri {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hh : 0 ≤ heronExpr x y z) :
    cosd (angTri x y z) = (y + z - x) / (2 * Real.sqrt (y * z)) := by
  unfold cosd deg angTri
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsimp : Real.arccos ((y + z - x) / (2 * Real.sqrt (y * z))) * 180 / Real.pi * Real.pi / 180 =
      Real.arccos ((y + z - x) / (2 * Real.sqrt (y * z))) := by field_simp [hpi]
  rw [hsimp]
  have habs := abs_cos_arg_le_one hy hz hh
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2

lemma sind_angTri {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hh : 0 ≤ heronExpr x y z) :
    sind (angTri x y z) = Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (y * z)) := by
  have hyz : 0 < y * z := mul_pos hy hz
  have hden : 0 < 2 * Real.sqrt (y * z) := by positivity
  have hs0 : 0 ≤ sind (angTri x y z) := by
    unfold sind deg
    have ⟨ha0, ha180⟩ := angTri_bounds x y z
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have := Real.pi_pos; positivity
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith [Real.pi_pos]
  have hsq : (sind (angTri x y z)) ^ 2 = (Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (y * z))) ^ 2 := by
    have hpyth : (sind (angTri x y z)) ^ 2 + (cosd (angTri x y z)) ^ 2 = 1 := by
      unfold sind cosd; exact Real.sin_sq_add_cos_sq _
    rw [cosd_angTri hy hz hh] at hpyth
    have hden_ne : 2 * Real.sqrt (y * z) ≠ 0 := ne_of_gt hden
    rw [div_pow, Real.sq_sqrt hh]
    rw [div_pow] at hpyth
    have hd2 : (2 * Real.sqrt (y * z)) ^ 2 = 4 * y * z := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hyz)]; ring
    have hh_eq : heronExpr x y z = 4 * y * z - (y + z - x) ^ 2 := by unfold heronExpr; ring
    field_simp [hden_ne] at hpyth ⊢
    nlinarith
  have hr0 : 0 ≤ Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (y * z)) := by positivity
  nlinarith

lemma Btri_eq_bConst_mul_sind {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ heronExpr x y z) :
    Btri x y z = bConst * Real.sqrt (x * y) * sind (angTri z x y) := by
  have hh' : 0 ≤ heronExpr z x y := by rw [heronExpr_cyc]; exact hh
  rw [sind_angTri hx hy hh']
  have hheq : heronExpr z x y = heronExpr x y z := by unfold heronExpr; ring
  rw [hheq]
  unfold Btri bConst
  have hxy : Real.sqrt (x * y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hx hy))
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hxy, h3]

lemma angTri_sum_eq_180 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hh : 0 < heronExpr x y z) :
    angTri x y z + angTri y z x + angTri z x y = 180 := by
  have hh1 : 0 ≤ heronExpr x y z := le_of_lt hh
  have hh2 : 0 ≤ heronExpr y z x := by rw [← heronExpr_cyc]; exact hh1
  have hh3 : 0 ≤ heronExpr z x y := by rw [heronExpr_cyc]; exact hh1
  have hheq2 : heronExpr y z x = heronExpr x y z := (heronExpr_cyc x y z).symm
  have hheq3 : heronExpr z x y = heronExpr x y z := by unfold heronExpr; ring
  set α := deg (angTri x y z)
  set β := deg (angTri y z x)
  set γ := deg (angTri z x y)
  set C := Real.sqrt (heronExpr x y z)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hh
  have hC2 : C ^ 2 = 4 * x * y - (x + y - z) ^ 2 := Real.sq_sqrt hh1
  have hca : Real.cos α = (y + z - x) / (2 * Real.sqrt (y * z)) := cosd_angTri hy hz hh1
  have hcb : Real.cos β = (z + x - y) / (2 * Real.sqrt (z * x)) := cosd_angTri hz hx hh2
  have hcc : Real.cos γ = (x + y - z) / (2 * Real.sqrt (x * y)) := cosd_angTri hx hy hh3
  have hsa : Real.sin α = C / (2 * Real.sqrt (y * z)) := sind_angTri hy hz hh1
  have hsb : Real.sin β = C / (2 * Real.sqrt (z * x)) := by
    simpa [β, sind, C, hheq2] using sind_angTri hz hx hh2
  have hsc : Real.sin γ = C / (2 * Real.sqrt (x * y)) := by
    simpa [γ, sind, C, hheq3] using sind_angTri hx hy hh3
  have hsinγ_pos : 0 < Real.sin γ := by rw [hsc]; positivity
  have hsq_prod : Real.sqrt (y * z) * Real.sqrt (z * x) = z * Real.sqrt (x * y) := by
    have h1 : Real.sqrt (y * z) = Real.sqrt y * Real.sqrt z := Real.sqrt_mul (le_of_lt hy) z
    have h2 : Real.sqrt (z * x) = Real.sqrt z * Real.sqrt x := Real.sqrt_mul (le_of_lt hz) x
    have h3 : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul (le_of_lt hx) y
    rw [h1, h2, h3]
    have hsz : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt (le_of_lt hz)
    calc Real.sqrt y * Real.sqrt z * (Real.sqrt z * Real.sqrt x)
        = (Real.sqrt z * Real.sqrt z) * (Real.sqrt x * Real.sqrt y) := by ring
      _ = z * (Real.sqrt x * Real.sqrt y) := by rw [hsz]
  have hne1 : Real.sqrt (y * z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hy hz))
  have hne2 : Real.sqrt (z * x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hz hx))
  have hne3 : Real.sqrt (x * y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hx hy))
  have hcos_ab : Real.cos (α + β) = Real.cos (Real.pi - γ) := by
    rw [Real.cos_add, Real.cos_pi_sub, hca, hcb, hsa, hsb, hcc]
    have hlhs : (y + z - x) / (2 * Real.sqrt (y * z)) * ((z + x - y) / (2 * Real.sqrt (z * x))) -
        C / (2 * Real.sqrt (y * z)) * (C / (2 * Real.sqrt (z * x))) =
        ((y + z - x) * (z + x - y) - C ^ 2) / (4 * (Real.sqrt (y * z) * Real.sqrt (z * x))) := by
      field_simp [hne1, hne2]; ring
    rw [hlhs, hsq_prod, hC2]
    have hnum : (y + z - x) * (z + x - y) - (4 * x * y - (x + y - z) ^ 2) =
        -2 * z * (x + y - z) := by ring
    rw [hnum]
    have hz_ne : z ≠ 0 := ne_of_gt hz
    field_simp [hz_ne, hne3]
    ring
  have hsin_ab : Real.sin (α + β) = Real.sin γ := by
    rw [Real.sin_add, hca, hcb, hsa, hsb, hsc]
    have hlhs : C / (2 * Real.sqrt (y * z)) * ((z + x - y) / (2 * Real.sqrt (z * x))) +
        (y + z - x) / (2 * Real.sqrt (y * z)) * (C / (2 * Real.sqrt (z * x))) =
        C * ((z + x - y) + (y + z - x)) / (4 * (Real.sqrt (y * z) * Real.sqrt (z * x))) := by
      field_simp [hne1, hne2]; ring
    rw [hlhs, hsq_prod]
    have hnum : (z + x - y) + (y + z - x) = 2 * z := by ring
    rw [hnum]
    have hz_ne : z ≠ 0 := ne_of_gt hz
    field_simp [hz_ne, hne3]
    ring
  have hdeg_b : ∀ t, 0 ≤ t ∧ t ≤ 180 → 0 ≤ deg t ∧ deg t ≤ Real.pi := by
    intro t ⟨ht0, ht180⟩
    unfold deg
    exact ⟨by have := Real.pi_pos; positivity,
      by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith [Real.pi_pos]⟩
  have ⟨hα0, hαπ⟩ := hdeg_b _ (angTri_bounds x y z)
  have ⟨hβ0, hβπ⟩ := hdeg_b _ (angTri_bounds y z x)
  have ⟨hγ0, hγπ⟩ := hdeg_b _ (angTri_bounds z x y)
  have hαβ_le_pi : α + β ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hsin_np : Real.sin (α + β) ≤ 0 := by
      have h0 : 0 ≤ Real.sin (α + β - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h0; linarith
    linarith
  have hαβ_eq : α + β = Real.pi - γ :=
    Real.injOn_cos ⟨by linarith, hαβ_le_pi⟩ ⟨by linarith, by linarith⟩ hcos_ab
  have hsum_pi : α + β + γ = Real.pi := by linarith
  dsimp only [α, β, γ, deg] at hsum_pi
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have : (angTri x y z + angTri y z x + angTri z x y) * Real.pi / 180 = Real.pi := by linarith
  field_simp [hpi_ne] at this
  nlinarith

lemma angTri_le_of_le {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hh : 0 ≤ heronExpr x y z) (hxy : x ≤ y) :
    angTri x y z ≤ angTri y z x := by
  unfold angTri
  have hpi := Real.pi_pos
  apply div_le_div_of_nonneg_right _ (le_of_lt hpi)
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply Real.arccos_le_arccos
  -- Need (z + x - y) / (2 √(zx)) ≤ (y + z - x) / (2 √(yz))
  have hden1 : 0 < 2 * Real.sqrt (z * x) := by positivity
  have hden2 : 0 < 2 * Real.sqrt (y * z) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : Real.sqrt (y * z) = Real.sqrt y * Real.sqrt z := Real.sqrt_mul (le_of_lt hy) z
  have h2 : Real.sqrt (z * x) = Real.sqrt z * Real.sqrt x := Real.sqrt_mul (le_of_lt hz) x
  rw [h1, h2]
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hx2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hy2 : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  -- (y + z - x) √x - (z + x - y) √y = (√y - √x) * ((√y + √x)^2 - z) ≥ 0
  have hsqz : (z - x - y) ^ 2 ≤ (2 * Real.sqrt x * Real.sqrt y) ^ 2 := by
    rw [mul_pow, mul_pow, hx2, hy2]; unfold heronExpr at hh; linarith
  have hz_le : z ≤ (Real.sqrt y + Real.sqrt x) ^ 2 := by
    have h1 : z - x - y ≤ 2 * Real.sqrt x * Real.sqrt y :=
      (abs_le.mp (abs_le_of_sq_le_sq hsqz (by positivity))).2
    nlinarith [hx2, hy2]
  have hid : (y + z - x) * Real.sqrt x - (z + x - y) * Real.sqrt y =
      (Real.sqrt y - Real.sqrt x) * ((Real.sqrt y + Real.sqrt x) ^ 2 - z) := by
    nlinarith [hx2, hy2]
  have hnn : 0 ≤ (y + z - x) * Real.sqrt x - (z + x - y) * Real.sqrt y := by
    rw [hid]; exact mul_nonneg (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hnn (by positivity : 0 ≤ 2 * Real.sqrt z)
  linarith

lemma angTri_eq_90_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ heronExpr x y z) :
    angTri z x y = 90 ↔ z = x + y := by
  have hh' : 0 ≤ heronExpr z x y := by rw [heronExpr_cyc]; exact hh
  have hcos := cosd_angTri hx hy hh'
  have hden : 0 < 2 * Real.sqrt (x * y) := by positivity
  constructor
  · intro h90
    rw [h90] at hcos
    have hc90 : cosd 90 = 0 := by
      unfold cosd deg
      rw [show (90 : ℝ) * Real.pi / 180 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    rw [hc90] at hcos
    have h0 : x + y - z = 0 := (div_eq_zero_iff.mp hcos.symm).resolve_right (ne_of_gt hden)
    linarith
  · intro hsum
    have h0 : (x + y - z) / (2 * Real.sqrt (x * y)) = 0 := by
      rw [show x + y - z = 0 by linarith, zero_div]
    unfold angTri
    rw [h0, Real.arccos_zero]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    norm_num

lemma angTri_le_90_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ heronExpr x y z) :
    angTri z x y ≤ 90 ↔ z ≤ x + y := by
  have hh' : 0 ≤ heronExpr z x y := by rw [heronExpr_cyc]; exact hh
  have hcos := cosd_angTri hx hy hh'
  have hden : 0 < 2 * Real.sqrt (x * y) := by positivity
  have ⟨hb0, hb180⟩ := angTri_bounds z x y
  constructor
  · intro h90
    have hc0 : 0 ≤ cosd (angTri z x y) := by
      unfold cosd deg
      apply Real.cos_nonneg_of_mem_Icc
      have hpi := Real.pi_pos
      exact ⟨by nlinarith, by nlinarith⟩
    rw [hcos] at hc0
    have := (div_nonneg_iff.mp hc0).resolve_right (fun h => by linarith [h.2])
    linarith [this.1]
  · intro hle
    have hc0 : 0 ≤ (x + y - z) / (2 * Real.sqrt (x * y)) := div_nonneg (by linarith) (le_of_lt hden)
    unfold angTri
    have hle_pi2 : Real.arccos ((x + y - z) / (2 * Real.sqrt (x * y))) ≤ Real.pi / 2 := by
      rw [← Real.arccos_zero]; exact Real.arccos_le_arccos hc0
    have hpi := Real.pi_pos
    rw [div_le_iff₀ hpi]; linarith

/-! ### Case 1: Largest angle at least 90° and right-triangle bound (eq:W6) -/

/-- Elementary inequality `θ * cos θ ≤ sin θ` on `[0, π/2]`. -/
lemma mul_cos_le_sin {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    θ * Real.cos θ ≤ Real.sin θ := by
  have hf : ∀ t, HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn (fun s => Real.sin s - s * Real.cos s) (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht.1)
      (by linarith [ht.2, Real.pi_pos])
    exact mul_nonneg (le_of_lt ht.1) hsin
  have hval := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h0, hpi⟩ h0
  simp only [Real.sin_zero, zero_mul, sub_zero] at hval
  linarith

/-- Half-difference angle bound: when `1 ≤ x ≤ y`, `x + y ≤ z`, and `heronExpr x y z > 0`,
`l = (β - α) / 2` satisfies `0 ≤ l ≤ (45 / π) * (y - 1)`. -/
lemma half_diff_bound {x y z : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) (hobt : x + y ≤ z)
    (hh : 0 < heronExpr x y z) :
    let α := angTri x y z
    let β := angTri y z x
    let l := (β - α) / 2
    0 ≤ l ∧ l ≤ (45 / Real.pi) * (y - 1) := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hαβ : angTri x y z ≤ angTri y z x := angTri_le_of_le hx hy hz (le_of_lt hh) hxy
  have hγ90 : 90 ≤ angTri z x y := by
    by_contra hlt
    push Not at hlt
    have hle := (angTri_le_90_iff hx hy (le_of_lt hh)).mp (le_of_lt hlt)
    have hne : z ≠ x + y := by
      intro heq
      have := (angTri_eq_90_iff hx hy (le_of_lt hh)).mpr heq
      linarith
    exact hne (le_antisymm hle hobt)
  have hα0 : 0 ≤ angTri x y z := (angTri_bounds x y z).1
  have hβ0 : 0 ≤ angTri y z x := (angTri_bounds y z x).1
  set l := (angTri y z x - angTri x y z) / 2
  have hl0 : 0 ≤ l := by dsimp only [l]; linarith
  refine ⟨hl0, ?_⟩
  set u := deg (angTri y z x) / 2
  set v := deg (angTri x y z) / 2
  have huv_sub : u - v = deg l := by dsimp only [u, v, l, deg]; ring
  have huv_add : u + v = deg ((angTri y z x + angTri x y z) / 2) := by
    dsimp only [u, v, deg]; ring
  have hsum_le90 : angTri y z x + angTri x y z ≤ 90 := by linarith
  have huv_pos : 0 < u + v := by
    have hα_pos : 0 < angTri x y z ∨ 0 < angTri y z x := by
      by_contra h
      push Not at h
      have ha0 : angTri x y z = 0 := by linarith
      have hsin0 : sind (angTri x y z) = 0 := by rw [ha0]; unfold sind deg; simp
      have hsinp : 0 < sind (angTri x y z) := by
        rw [sind_angTri hy hz (le_of_lt hh)]; positivity
      linarith
    dsimp only [u, v, deg]
    have hpi := Real.pi_pos
    rcases hα_pos with h1 | h2 <;> nlinarith
  have huv_le45 : u + v ≤ Real.pi / 4 := by
    rw [huv_add]; unfold deg
    have hpi := Real.pi_pos
    nlinarith
  have hdl_le45 : deg l ≤ Real.pi / 4 := by
    have h2 : l ≤ (angTri y z x + angTri x y z) / 2 := by dsimp only [l]; linarith
    have hpi := Real.pi_pos
    unfold deg; nlinarith
  -- Trig identities: sin(2u) - sin(2v) = 2 cos(u+v) sin(u-v), sin(2u) + sin(2v) = 2 sin(u+v) cos(u-v)
  have hsin_sub : Real.sin (2 * u) - Real.sin (2 * v) = 2 * Real.cos (u + v) * Real.sin (u - v) := by
    have h1 : 2 * u = (u + v) + (u - v) := by ring
    have h2 : 2 * v = (u + v) - (u - v) := by ring
    rw [h1, h2, Real.sin_add (u + v) (u - v), Real.sin_sub (u + v) (u - v)]; ring
  have hsin_add : Real.sin (2 * u) + Real.sin (2 * v) = 2 * Real.sin (u + v) * Real.cos (u - v) := by
    have h1 : 2 * u = (u + v) + (u - v) := by ring
    have h2 : 2 * v = (u + v) - (u - v) := by ring
    rw [h1, h2, Real.sin_add (u + v) (u - v), Real.sin_sub (u + v) (u - v)]; ring
  -- Since 0 < u + v ≤ π/4, sin(u + v) ≤ cos(u + v)
  have hsc_le : Real.sin (u + v) ≤ Real.cos (u + v) := by
    have h1 : Real.sin (u + v) ≤ Real.sin (Real.pi / 4) :=
      sin_monotone_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) huv_le45
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (u + v) :=
      cos_antitone_Icc (le_of_lt huv_pos) (by linarith [Real.pi_pos]) huv_le45
    rw [Real.sin_pi_div_four] at h1
    rw [Real.cos_pi_div_four] at h2
    linarith
  have hdl_ineq : deg l * Real.cos (deg l) ≤ Real.sin (deg l) :=
    mul_cos_le_sin (deg_nonneg hl0) (by linarith [Real.pi_pos])
  have hcos_uv_pos : 0 ≤ Real.cos (u + v) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_l_pos : 0 ≤ Real.cos (deg l) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [deg_nonneg hl0, Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_uv_pos : 0 ≤ Real.sin (u + v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt huv_pos) (by linarith [Real.pi_pos])
  -- Multiply deg l by (sin(2u) + sin(2v)):
  have hmain_sin : deg l * (Real.sin (2 * u) + Real.sin (2 * v)) ≤
      Real.sin (2 * u) - Real.sin (2 * v) := by
    rw [hsin_add, hsin_sub, huv_sub]
    have h1 : deg l * (2 * Real.sin (u + v) * Real.cos (deg l)) =
        2 * Real.sin (u + v) * (deg l * Real.cos (deg l)) := by ring
    rw [h1]
    have h2 : 2 * Real.sin (u + v) * (deg l * Real.cos (deg l)) ≤
        2 * Real.sin (u + v) * Real.sin (deg l) := by
      nlinarith
    have h3 : 0 ≤ Real.sin (deg l) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (deg_nonneg hl0) (by linarith [Real.pi_pos])
    nlinarith
  -- Express sin(2u) = sind β and sin(2v) = sind α via sind_angTri
  have h2u : Real.sin (2 * u) = Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (z * x)) := by
    have : 2 * u = deg (angTri y z x) := by dsimp only [u]; ring
    rw [this]
    have hhh : 0 ≤ heronExpr y z x := by rw [← heronExpr_cyc]; exact le_of_lt hh
    have hs := sind_angTri hz hx hhh
    rw [← heronExpr_cyc] at hs
    exact hs
  have h2v : Real.sin (2 * v) = Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (y * z)) := by
    have : 2 * v = deg (angTri x y z) := by dsimp only [v]; ring
    rw [this]
    exact sind_angTri hy hz (le_of_lt hh)
  rw [h2u, h2v] at hmain_sin
  -- Multiply both sides by 2 √(xyz) / √(heronExpr x y z) > 0:
  have hCpos : 0 < Real.sqrt (heronExpr x y z) := Real.sqrt_pos.mpr hh
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hzx : Real.sqrt (z * x) = Real.sqrt z * Real.sqrt x := Real.sqrt_mul (le_of_lt hz) x
  have hyz : Real.sqrt (y * z) = Real.sqrt y * Real.sqrt z := Real.sqrt_mul (le_of_lt hy) z
  have hdl_rt : deg l * (Real.sqrt y + Real.sqrt x) ≤ Real.sqrt y - Real.sqrt x := by
    have hmul : 0 < 2 * Real.sqrt x * Real.sqrt y * Real.sqrt z / Real.sqrt (heronExpr x y z) := by
      positivity
    have hstep := mul_le_mul_of_nonneg_right hmain_sin (le_of_lt hmul)
    have hCne : Real.sqrt (heronExpr x y z) ≠ 0 := ne_of_gt hCpos
    have hxne : Real.sqrt x ≠ 0 := ne_of_gt hsx
    have hyne : Real.sqrt y ≠ 0 := ne_of_gt hsy
    have hzne : Real.sqrt z ≠ 0 := ne_of_gt hsz
    have h1 : (Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (z * x)) +
        Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (y * z))) *
        (2 * Real.sqrt x * Real.sqrt y * Real.sqrt z / Real.sqrt (heronExpr x y z)) =
        Real.sqrt y + Real.sqrt x := by
      rw [hzx, hyz]; field_simp [hCne, hxne, hyne, hzne]
    have h2 : (Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (z * x)) -
        Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (y * z))) *
        (2 * Real.sqrt x * Real.sqrt y * Real.sqrt z / Real.sqrt (heronExpr x y z)) =
        Real.sqrt y - Real.sqrt x := by
      rw [hzx, hyz]; field_simp [hCne, hxne, hyne, hzne]
    have hstep' : deg l * ((Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (z * x)) +
        Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (y * z))) *
        (2 * Real.sqrt x * Real.sqrt y * Real.sqrt z / Real.sqrt (heronExpr x y z))) ≤
        (Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (z * x)) -
        Real.sqrt (heronExpr x y z) / (2 * Real.sqrt (y * z))) *
        (2 * Real.sqrt x * Real.sqrt y * Real.sqrt z / Real.sqrt (heronExpr x y z)) := by
      linarith
    rw [h1, h2] at hstep'
    exact hstep'
  -- Multiply by (√y + √x) ≥ 2:
  have hsum_ge2 : 2 ≤ Real.sqrt y + Real.sqrt x := by
    have h1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    have h2 : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hdiff_sq : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    have hsqx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
    have hsqy : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
    nlinarith only [hsqx, hsqy]
  have h4dl : 4 * deg l ≤ y - 1 := by
    have h1 : deg l * (Real.sqrt y + Real.sqrt x) ^ 2 ≤ y - x := by
      have hmul := mul_le_mul_of_nonneg_right hdl_rt (by linarith : 0 ≤ Real.sqrt y + Real.sqrt x)
      have heq1 : deg l * (Real.sqrt y + Real.sqrt x) * (Real.sqrt y + Real.sqrt x) =
          deg l * (Real.sqrt y + Real.sqrt x) ^ 2 := by ring
      linarith [hmul, heq1, hdiff_sq]
    have h2 : 4 * deg l ≤ deg l * (Real.sqrt y + Real.sqrt x) ^ 2 := by
      have hsq4 : (4 : ℝ) ≤ (Real.sqrt y + Real.sqrt x) ^ 2 := by nlinarith only [hsum_ge2]
      have := mul_le_mul_of_nonneg_left hsq4 (deg_nonneg hl0)
      linarith
    linarith
  unfold deg at h4dl
  have hpi := Real.pi_pos
  change l ≤ 45 / Real.pi * (y - 1)
  rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
  linarith

/-- Elementary concave lower bound `√(x y) - 1 ≥ (√2 - 1) * (x + y - 2)` on `[1, 2]^2`. -/
lemma sqrt_mul_sub_one_ge {x y : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    (Real.sqrt 2 - 1) * (x + y - 2) ≤ Real.sqrt (x * y) - 1 := by
  have h1d : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → (Real.sqrt 2 - 1) * (t - 1) ≤ Real.sqrt t - 1 := by
    intro t ht1 ht2
    have hst1 : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
    have hst2 : Real.sqrt t ≤ Real.sqrt 2 := Real.sqrt_le_sqrt ht2
    have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    -- (√t - 1) - (√2 - 1)(t - 1) = (√t - 1)(1 - (√2 - 1)(√t + 1)) = (√t - 1)(2 - √2 - (√2 - 1)√t)
    -- = (√t - 1)(√2 - 1)(√2 - √t) ≥ 0!
    have hfac : (Real.sqrt t - 1) - (Real.sqrt 2 - 1) * (t - 1) =
        (Real.sqrt t - 1) * (Real.sqrt 2 - 1) * (Real.sqrt 2 - Real.sqrt t) := by
      nlinarith [hsqt, hsq2]
    have hnn : 0 ≤ (Real.sqrt t - 1) * (Real.sqrt 2 - 1) * (Real.sqrt 2 - Real.sqrt t) := by
      have h2gt : 1 ≤ Real.sqrt 2 := by linarith [sqrt2_gt]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hrt : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul (by linarith) y
  have hsx1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
  have hsy1 : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy1
  have hprod : 0 ≤ (Real.sqrt x - 1) * (Real.sqrt y - 1) := mul_nonneg (by linarith) (by linarith)
  have h1 := h1d x hx1 hx2
  have h2 := h1d y hy1 hy2
  rw [hrt]
  nlinarith

/-- Right-triangle bound `(eq:W6)`: for ANY `1 ≤ x ≤ y ≤ 2`, `z = x + y` (possibly limiting `x = y = 2`),
and any face-admissible weights `a₀, a₁, a₂`,
`100 * (Btri x y z - 1) - L ≥ 22.5 * (x + y - 2)`. -/
lemma right_tri_bound {x y a₀ a₁ a₂ : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ 2)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let z := x + y
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    22.5 * (x + y - 2) ≤ 100 * (Btri x y z - 1) - L := by
  dsimp only
  set z := x + y
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hh_eq : heronExpr x y z = 4 * x * y := by unfold heronExpr; simp only [z]; ring
  have hh : 0 < heronExpr x y z := by rw [hh_eq]; positivity
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hγ90 : γ = 90 := (angTri_eq_90_iff hx hy (le_of_lt hh)).mpr rfl
  have ⟨hl0, hl_le⟩ := half_diff_bound hx1 hxy (le_refl z) hh
  set l := (β - α) / 2
  have hα_eq : α = 45 - l := by dsimp only [l]; linarith
  have hβ_eq : β = 45 + l := by dsimp only [l]; linarith
  have hHx : Hfun x = 15 * (x - 1) := Hfun_of_le_two (by linarith)
  have hHy : Hfun y = 15 * (y - 1) := Hfun_of_le_two hy2
  have hHz : Hfun z = 15 := Hfun_of_ge_two (by linarith)
  -- Check (eq:W5) with M = 2 * l / 3:
  have hpi_gt := pi_gt_314159
  have h45pi : 45 / Real.pi < 14.33 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hl_15 : l ≤ 14.33 * (y - 1) := by
    calc l ≤ (45 / Real.pi) * (y - 1) := hl_le
      _ ≤ 14.33 * (y - 1) := by nlinarith
  have hW5 := face_weight_vertex_bound α β γ (Hfun x) (Hfun y) (Hfun z) a₀ a₁ a₂ (2 * l / 3)
    hsum hq0 hq1 hq2 (by linarith)
    (by rw [hα_eq, hβ_eq, hHx]; nlinarith)
    (by rw [hα_eq, hγ90, hHx]; nlinarith)
    (by rw [hα_eq, hβ_eq, hHy]; nlinarith)
    (by rw [hβ_eq, hγ90, hHy]; nlinarith)
    (by rw [hγ90, hα_eq, hHz]; linarith)
    (by rw [hγ90, hβ_eq, hHz]; linarith)
    (by rw [hα_eq, hHy, hHz]; nlinarith)
    (by rw [hβ_eq, hHx, hHz]; nlinarith)
    (by rw [hγ90, hHx, hHy]; nlinarith)
  -- So L ≤ H_Σ + 2 l / 3 = 15 + 15(x + y - 2) + 2 l / 3
  have hL_le : a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ) +
      (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
      (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z ≤
      15 + 15 * (x + y - 2) + 2 * l / 3 := by
    dsimp only at hW5
    rw [hHx, hHy, hHz] at hW5 ⊢
    linarith
  -- Compute Btri x y z = bConst * √(x y)
  have hB : Btri x y z = bConst * Real.sqrt (x * y) := by
    rw [Btri_eq_bConst_mul_sind hx hy (le_of_lt hh)]
    change bConst * Real.sqrt (x * y) * sind γ = _
    rw [hγ90]
    have hs90 : sind 90 = 1 := by
      unfold sind deg
      rw [show (90 : ℝ) * Real.pi / 180 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hs90, mul_one]
  have hrt := sqrt_mul_sub_one_ge hx1 (by linarith) (by linarith) hy2
  have hb_gt := bConst_bounds.1
  have hs2_gt := sqrt2_gt
  -- 100(B - 1) = 100(bConst - 1) + 100 bConst (√(xy) - 1) ≥ 15.46 + 115.46 * 0.4142 * (x + y - 2)
  -- > 15 + 47.82 * (x + y - 2), while L ≤ 15 + (15 + 9.56)(x + y - 2) = 15 + 24.56(x + y - 2)!
  have hB_lb : 15.46 + 47.8 * (x + y - 2) ≤ 100 * (Btri x y z - 1) := by
    rw [hB]
    have hxy0 : 0 ≤ x + y - 2 := by linarith
    have hcoef : (47.8 : ℝ) ≤ 100 * bConst * (Real.sqrt 2 - 1) := by
      have hmul : (100 * 1.1546 : ℝ) * (1.4142 - 1) ≤ (100 * bConst) * (Real.sqrt 2 - 1) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      linarith
    have h1 : 47.8 * (x + y - 2) ≤ 100 * bConst * ((Real.sqrt 2 - 1) * (x + y - 2)) := by
      have := mul_le_mul_of_nonneg_right hcoef hxy0
      linarith
    have h2 : 100 * bConst * ((Real.sqrt 2 - 1) * (x + y - 2)) ≤ 100 * bConst * (Real.sqrt (x * y) - 1) :=
      mul_le_mul_of_nonneg_left hrt (by linarith [bConst_pos])
    linarith
  linarith

/-- Symmetric version of `right_tri_bound` without assuming `x ≤ y` (only `x, y ∈ [1, 2]`). -/
lemma right_tri_bound_symm {x y a₀ a₁ a₂ : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2)
    (hy1 : 1 ≤ y) (hy2 : y ≤ 2)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let z := x + y
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    22.5 * (x + y - 2) ≤ 100 * (Btri x y z - 1) - L := by
  by_cases hxy : x ≤ y
  · exact right_tri_bound hx1 hxy hy2 hq0 hq1 hq2
  · push Not at hxy
    have h := right_tri_bound (a₀ := a₁) (a₁ := a₀) (a₂ := a₂)
      hy1 (le_of_lt hxy) hx2 (by linarith) (by linarith) (by linarith)
    dsimp only at h ⊢
    have hsum_xy : y + x = x + y := add_comm y x
    have hB : Btri y x (y + x) = Btri x y (x + y) := by rw [hsum_xy, Btri_swap]
    have ha1 : angTri y x (y + x) = angTri y (x + y) x := by rw [hsum_xy, angTri_swap]
    have ha2 : angTri x (y + x) y = angTri x y (x + y) := by rw [hsum_xy, angTri_swap]
    have ha3 : angTri (y + x) y x = angTri (x + y) x y := by rw [hsum_xy, angTri_swap]
    rw [hB, ha1, ha2, ha3] at h
    have hq0' : a₀ + a₂ - 2 * a₁ = a₂ + a₀ - 2 * a₁ := by ring
    have hq1' : a₂ + a₁ - 2 * a₀ = a₁ + a₂ - 2 * a₀ := by ring
    have hq2' : a₁ + a₀ - 2 * a₂ = a₀ + a₁ - 2 * a₂ := by ring
    rw [hq0', hq1', hq2', hsum_xy] at h
    linarith

/-- Case 1a: `γ ≥ 90°` and `y ≤ 2`. -/
lemma facebound_obtuse_le2 {x y z a₀ a₁ a₂ : ℝ}
    (hx1 : 1 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ 2) (hobt : x + y ≤ z) (hh : 0 < heronExpr x y z)
    (hγ120 : angTri z x y < 120)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L + pFun x α + pFun y β + pFun z γ ≤ 100 * (Btri x y z - 1) := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hγ90 : 90 ≤ γ := by
    by_contra hlt
    push Not at hlt
    have hle := (angTri_le_90_iff hx hy (le_of_lt hh)).mp (le_of_lt hlt)
    have hne : z ≠ x + y := fun heq => by
      have := (angTri_eq_90_iff hx hy (le_of_lt hh)).mpr heq; linarith
    exact hne (le_antisymm hle hobt)
  set t := γ - 90
  set l := (β - α) / 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht30 : t < 30 := by dsimp only [t]; linarith
  have ⟨hl0, hl_le⟩ := half_diff_bound hx1 hxy hobt hh
  have hα_eq : α = 45 - t / 2 - l := by dsimp only [t, l]; linarith
  have hβ_eq : β = 45 - t / 2 + l := by dsimp only [t, l]; linarith
  have hγ_eq : γ = 90 + t := by dsimp only [t]; ring
  have hHx : Hfun x = 15 * (x - 1) := Hfun_of_le_two (by linarith)
  have hHy : Hfun y = 15 * (y - 1) := Hfun_of_le_two hy2
  have hHz : Hfun z = 15 := Hfun_of_ge_two (by linarith)
  have hpi_gt := pi_gt_314159
  have h45pi : 45 / Real.pi < 14.33 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hl_15 : l ≤ 14.33 * (y - 1) := le_trans hl_le (by nlinarith only [h45pi, hx1, hxy])
  have hW5 := face_weight_vertex_bound α β γ (Hfun x) (Hfun y) (Hfun z) a₀ a₁ a₂ (t + 2 * l / 3)
    hsum hq0 hq1 hq2 (by linarith)
    (by rw [hα_eq, hβ_eq, hHx]; linarith)
    (by rw [hα_eq, hγ_eq, hHx]; linarith)
    (by rw [hα_eq, hβ_eq, hHy]; linarith)
    (by rw [hβ_eq, hγ_eq, hHy]; linarith)
    (by rw [hγ_eq, hα_eq, hHz]; linarith)
    (by rw [hγ_eq, hβ_eq, hHz]; linarith)
    (by rw [hα_eq, hHy, hHz]; linarith)
    (by rw [hβ_eq, hHx, hHz]; linarith)
    (by rw [hγ_eq, hHx, hHy]; linarith)
  have hL_le : a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ) +
      (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
      (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z ≤
      15 + 15 * (x + y - 2) + t + 2 * l / 3 := by
    dsimp only at hW5; rw [hHx, hHy, hHz] at hW5 ⊢; linarith
  -- p terms: p_x = 0, p_y = 0, p_z = -gPlus t
  have hpx : pFun x α = 0 := pFun_eq_zero_of_le_two (by linarith) (by linarith)
  have hpy : pFun y β = 0 := pFun_eq_zero_of_le_two hy2 (by linarith)
  have hpz : pFun z γ = -gPlus t := by
    unfold pFun
    by_cases h90 : 90 < γ
    · simp only [h90, ↓reduceIte]; rfl
    · have hγ90' : γ = 90 := by linarith
      have ht0' : t = 0 := by dsimp only [t]; linarith
      simp only [h90, ↓reduceIte, ht0', gPlus_zero, neg_zero]
      have hmin : min (90 - γ) (arcsind (min 1 (max 0 (z - 2)) / 2)) = 0 := by
        rw [hγ90', sub_self]
        exact min_eq_left (arcsind_half_bounds (le_min (by norm_num) (le_max_left _ _)) (min_le_left _ _)).1
      rw [hmin, gPlus_zero]
  -- 100(B - 1) + gPlus t ≥ 15 + t + 100 (√(xy) - 1)
  have hB_eq : Btri x y z = bConst * Real.sqrt (x * y) * cosd t := by
    rw [Btri_eq_bConst_mul_sind hx hy (le_of_lt hh)]
    change bConst * Real.sqrt (x * y) * sind γ = _
    rw [hγ_eq]
    have hs : sind (90 + t) = cosd t := by
      unfold sind cosd deg
      rw [show (90 + t) * Real.pi / 180 = t * Real.pi / 180 + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    rw [hs]
  have hbc_ge1 : 1 ≤ bConst * cosd t := by
    have hcos30 : cosd 30 ≤ cosd t := by
      unfold cosd
      exact cos_antitone_Icc (deg_nonneg ht0) (by linarith [deg_le_pi_div_two (t := 30) (by norm_num), Real.pi_pos])
        (by unfold deg; nlinarith only [ht30, Real.pi_pos])
    have hc30 : cosd 30 = Real.sqrt 3 / 2 := by
      unfold cosd deg
      rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.cos_pi_div_six]
    have hb30 : bConst * cosd 30 = 1 := by
      rw [hc30]; unfold bConst
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [h3ne]
    have := mul_le_mul_of_nonneg_left hcos30 (le_of_lt bConst_pos)
    linarith
  have hBg : 15 + t + 100 * (Real.sqrt (x * y) - 1) ≤ 100 * (Btri x y z - 1) + gPlus t := by
    have hgp : gFun t ≤ gPlus t := le_max_right _ _
    have hrt1 : 1 ≤ Real.sqrt (x * y) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith only [hx1, hxy])
    rw [hB_eq]
    unfold gFun at hgp
    have hmul : 1 * (Real.sqrt (x * y) - 1) ≤ (bConst * cosd t) * (Real.sqrt (x * y) - 1) :=
      mul_le_mul_of_nonneg_right hbc_ge1 (by linarith)
    linarith
  have hrt := sqrt_mul_sub_one_ge hx1 (by linarith) (by linarith) hy2
  have hs2_gt := sqrt2_gt
  have h100rt : 41.42 * (x + y - 2) ≤ 100 * (Real.sqrt (x * y) - 1) := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (41.42 : ℝ) ≤ 100 * (Real.sqrt 2 - 1))
      (by linarith : 0 ≤ x + y - 2)
    linarith
  rw [hpx, hpy, hpz]
  linarith

/-- Case 1b: `γ ≥ 90°` and `y ≥ 2` (with `z < 4` and `30 < α`). -/
lemma facebound_obtuse_ge2 {x y z a₀ a₁ a₂ : ℝ}
    (hx1 : 1 ≤ x) (hxy : x ≤ y) (hy2 : 2 ≤ y) (hz4 : z < 4) (hobt : x + y ≤ z)
    (hh : 0 < heronExpr x y z)
    (hα30 : 30 < angTri x y z) (hγ120 : angTri z x y < 120)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L + pFun x α + pFun y β + pFun z γ ≤ 100 * (Btri x y z - 1) := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hx2 : x < 2 := by linarith
  have hy3 : y < 3 := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hαβ : α ≤ β := angTri_le_of_le hx hy hz (le_of_lt hh) hxy
  have hγ90 : 90 ≤ γ := by
    by_contra hlt; push Not at hlt
    have hle := (angTri_le_90_iff hx hy (le_of_lt hh)).mp (le_of_lt hlt)
    have hne : z ≠ x + y := fun heq => by
      have := (angTri_eq_90_iff hx hy (le_of_lt hh)).mpr heq; linarith
    exact hne (le_antisymm hle hobt)
  set t := γ - 90
  set l := (β - α) / 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht30 : t < 30 := by dsimp only [t]; linarith
  have hl0 : 0 ≤ l := by dsimp only [l]; linarith
  have hl15 : l < 15 := by dsimp only [t, l]; linarith
  have hα_eq : α = 45 - t / 2 - l := by dsimp only [t, l]; linarith
  have hβ_eq : β = 45 - t / 2 + l := by dsimp only [t, l]; linarith
  have hγ_eq : γ = 90 + t := by dsimp only [t]; ring
  have hHx : Hfun x = 15 * (x - 1) := Hfun_of_le_two (le_of_lt hx2)
  have hHy : Hfun y = 15 := Hfun_of_ge_two hy2
  have hHz : Hfun z = 15 := Hfun_of_ge_two (by linarith)
  have hW5 := face_weight_vertex_bound α β γ (Hfun x) (Hfun y) (Hfun z) a₀ a₁ a₂ (t + 2 * l / 3)
    hsum hq0 hq1 hq2 (by linarith)
    (by rw [hα_eq, hβ_eq, hHx]; linarith)
    (by rw [hα_eq, hγ_eq, hHx]; linarith)
    (by rw [hα_eq, hβ_eq, hHy]; linarith)
    (by rw [hβ_eq, hγ_eq, hHy]; linarith)
    (by rw [hγ_eq, hα_eq, hHz]; linarith)
    (by rw [hγ_eq, hβ_eq, hHz]; linarith)
    (by rw [hHy, hHz]; linarith)
    (by rw [hβ_eq, hHx, hHz]; linarith)
    (by rw [hγ_eq, hHx, hHy]; linarith)
  have hL_le : a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ) +
      (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
      (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z ≤
      40 + 15 * (x - 1) + t := by
    dsimp only at hW5; rw [hHx, hHy, hHz] at hW5 ⊢; linarith
  have hpx : pFun x α = 0 := pFun_eq_zero_of_le_two (le_of_lt hx2) (by linarith)
  have hpy : pFun y β ≤ 45 * (y - 2) := by
    have hβ90 : β ≤ 90 := by linarith
    have habs := abs_pFun_le (x := y) (θ := β) (by linarith) (by linarith) (fun h => by linarith)
    have hle1 : min 1 (max 0 (y - 2)) = y - 2 := by
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    rw [hle1] at habs
    exact le_trans (le_abs_self _) habs
  have hpz : pFun z γ = -gPlus t := by
    unfold pFun
    by_cases h90 : 90 < γ
    · simp only [h90, ↓reduceIte]; rfl
    · have hγ90' : γ = 90 := by linarith
      have ht0' : t = 0 := by dsimp only [t]; linarith
      simp only [h90, ↓reduceIte, ht0', gPlus_zero, neg_zero]
      have hmin : min (90 - γ) (arcsind (min 1 (max 0 (z - 2)) / 2)) = 0 := by
        rw [hγ90', sub_self]
        exact min_eq_left (arcsind_half_bounds (le_min (by norm_num) (le_max_left _ _)) (min_le_left _ _)).1
      rw [hmin, gPlus_zero]
  have hB_eq : Btri x y z = bConst * Real.sqrt (x * y) * cosd t := by
    rw [Btri_eq_bConst_mul_sind hx hy (le_of_lt hh)]
    change bConst * Real.sqrt (x * y) * sind γ = _
    rw [hγ_eq]
    have hs : sind (90 + t) = cosd t := by
      unfold sind cosd deg
      rw [show (90 + t) * Real.pi / 180 = t * Real.pi / 180 + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    rw [hs]
  have hbc_ge1 : 1 ≤ bConst * cosd t := by
    have hcos30 : cosd 30 ≤ cosd t := by
      unfold cosd
      exact cos_antitone_Icc (deg_nonneg ht0) (by linarith [deg_le_pi_div_two (t := 30) (by norm_num), Real.pi_pos])
        (by unfold deg; nlinarith only [ht30, Real.pi_pos])
    have hc30 : cosd 30 = Real.sqrt 3 / 2 := by
      unfold cosd deg
      rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.cos_pi_div_six]
    have hb30 : bConst * cosd 30 = 1 := by
      rw [hc30]; unfold bConst
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [h3ne]
    have := mul_le_mul_of_nonneg_left hcos30 (le_of_lt bConst_pos)
    linarith
  have hBg : 15 + t + 100 * (Real.sqrt (x * y) - 1) ≤ 100 * (Btri x y z - 1) + gPlus t := by
    have hgp : gFun t ≤ gPlus t := le_max_right _ _
    have hrt1 : 1 ≤ Real.sqrt (x * y) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith only [hx1, hy2])
    rw [hB_eq]; unfold gFun at hgp
    have hmul : 1 * (Real.sqrt (x * y) - 1) ≤ (bConst * cosd t) * (Real.sqrt (x * y) - 1) :=
      mul_le_mul_of_nonneg_right hbc_ge1 (by linarith)
    linarith
  -- Bilinear concave bound on [1, 2] × [2, 3]: 125 + 15(x - 1) + 45(y - 2) ≤ 100 √(xy)
  have hbilin : 25 + 15 * (x - 1) + 45 * (y - 2) ≤ 100 * (Real.sqrt (x * y) - 1) := by
    have hsx_lb : (2 - x) + (x - 1) * Real.sqrt 2 ≤ Real.sqrt x := by
      set sx := Real.sqrt x
      have hsx1 : 1 ≤ sx := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
      have hsx2 : sx ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (le_of_lt hx2)
      have hsqx : sx ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hfac : sx - ((2 - x) + (x - 1) * Real.sqrt 2) =
          (sx - 1) * (Real.sqrt 2 - 1) * (Real.sqrt 2 - sx) := by
        rw [← hsqx]; ring_nf; rw [hsq2]; ring
      have h2gt : 1 ≤ Real.sqrt 2 := by linarith [sqrt2_gt]
      have hnn : 0 ≤ (sx - 1) * (Real.sqrt 2 - 1) * (Real.sqrt 2 - sx) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hsy_lb : (3 - y) * Real.sqrt 2 + (y - 2) * Real.sqrt 3 ≤ Real.sqrt y := by
      set sy := Real.sqrt y
      have hsy2 : Real.sqrt 2 ≤ sy := Real.sqrt_le_sqrt hy2
      have hsy3 : sy ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (le_of_lt hy3)
      have hsqy : sy ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hfac : sy - ((3 - y) * Real.sqrt 2 + (y - 2) * Real.sqrt 3) =
          (sy - Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2) * (Real.sqrt 3 - sy) := by
        rw [← hsqy]; ring_nf; rw [hsq2, hsq3]; ring
      have h32 : 0 ≤ Real.sqrt 3 - Real.sqrt 2 := by linarith [sqrt3_gt, sqrt2_lt]
      have hnn : 0 ≤ (sy - Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2) *
          (Real.sqrt 3 - sy) :=
        mul_nonneg (mul_nonneg (by linarith) h32) (by linarith)
      linarith
    have hprod_lb : ((2 - x) + (x - 1) * Real.sqrt 2) * ((3 - y) * Real.sqrt 2 + (y - 2) * Real.sqrt 3) ≤
        Real.sqrt (x * y) := by
      rw [Real.sqrt_mul (le_of_lt hx) y]
      have h1 : 0 ≤ (2 - x) + (x - 1) * Real.sqrt 2 := add_nonneg
        (by linarith) (mul_nonneg (by linarith) (by linarith [sqrt2_gt]))
      have h2 : 0 ≤ (3 - y) * Real.sqrt 2 + (y - 2) * Real.sqrt 3 := add_nonneg
        (mul_nonneg (by linarith) (by linarith [sqrt2_gt]))
          (mul_nonneg (by linarith) (by linarith [sqrt3_gt]))
      exact mul_le_mul hsx_lb hsy_lb h2 (le_trans h1 hsx_lb)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hexp : 100 * (((2 - x) + (x - 1) * Real.sqrt 2) * ((3 - y) * Real.sqrt 2 + (y - 2) * Real.sqrt 3)) -
        (125 + 15 * (x - 1) + 45 * (y - 2)) =
        (2 - x) * (3 - y) * (100 * Real.sqrt 2 - 125) +
        (2 - x) * (y - 2) * (100 * Real.sqrt 3 - 170) +
        (x - 1) * (3 - y) * (200 - 140) +
        (x - 1) * (y - 2) * (100 * Real.sqrt 2 * Real.sqrt 3 - 185) := by
      ring_nf; rw [hsq2]; ring
    have h23 : 185 ≤ 100 * Real.sqrt 2 * Real.sqrt 3 := by nlinarith only [sqrt2_gt, sqrt3_gt]
    have hc1 : 0 ≤ (2 - x) * (3 - y) * (100 * Real.sqrt 2 - 125) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith [sqrt2_gt])
    have hc2 : 0 ≤ (2 - x) * (y - 2) * (100 * Real.sqrt 3 - 170) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith [sqrt3_gt])
    have hc3 : 0 ≤ (x - 1) * (3 - y) * (200 - 140) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have hc4 : 0 ≤ (x - 1) * (y - 2) * (100 * Real.sqrt 2 * Real.sqrt 3 - 185) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  rw [hpx, hpz]
  linarith

/-! ### Separate concavity of `100 B - Q` on the nonobtuse region (Appendix E) -/

/-- Auxiliary: on the open nonobtuse interval `x ∈ (max 1 |y - z|, y + z)`,
`heronExpr x y z > 0` and all three `arccos` arguments lie strictly in `(-1, 1)`. -/
private lemma heron_pos_of_nonobtuse_Ioo {x y z : ℝ} (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hxlo : max 1 |y - z| < x) (hxhi : x < y + z) :
    0 < heronExpr x y z ∧ 0 < y + z - x ∧ 0 < x + z - y ∧ 0 < x + y - z := by
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hxlo
  have habs : |y - z| < x := lt_of_le_of_lt (le_max_right _ _) hxlo
  have h1 : y - z < x := (abs_lt.mp habs).2
  have h2 : -(y - z) < x := by linarith [(abs_lt.mp habs).1]
  have hu : 0 < y + z - x := by linarith
  have hv : 0 < x + z - y := by linarith
  have hw : 0 < x + y - z := by linarith
  have hh : 0 < heronExpr x y z := by
    -- 4 y z - (y + z - x)^2 = (x + y - z)(x + z - y) + ... wait:
    -- 4 y z - (y + z - x)^2 = 4 y z - ((y - z)^2 + 2(y + z - x)...)? No:
    -- 4 y z - (y + z - x)^2 = (2 min(y,z))^2 - (y+z-x)^2 + 4 y z - (2 min)^2!
    -- Even better: y + z - x < y + z - |y - z| = 2 min(y, z), so (y+z-x)^2 < 4 (min(y,z))^2 ≤ 4 y z!
    have hmin : y + z - x < 2 * min y z := by
      by_cases hyz : y ≤ z
      · rw [min_eq_left hyz]; linarith
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hyz))]; linarith
    have hm_le : (min y z) ^ 2 ≤ y * z := by
      by_cases hyz : y ≤ z
      · rw [min_eq_left hyz]; nlinarith
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hyz))]; nlinarith
    have hh_eq : heronExpr x y z = 4 * y * z - (y + z - x) ^ 2 := by unfold heronExpr; ring
    rw [hh_eq]
    nlinarith
  exact ⟨hh, hu, hv, hw⟩

/-- First and second derivatives of `x ↦ 100 Btri x y z - 2 (60 - angTri x y z)`. -/
lemma concave_100B_sub_2ang_self {y z : ℝ} (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) :
    ConcaveOn ℝ (Set.Icc (max 1 |y - z|) (y + z))
      (fun x => 100 * Btri x y z - 2 * (60 - angTri x y z)) := by
  set a := max 1 |y - z|
  set b := y + z
  set f := fun x => 100 * Btri x y z - 2 * (60 - angTri x y z)
  set f' := fun x => (100 / Real.sqrt 3 * (y + z - x) + 360 / Real.pi) /
    Real.sqrt (heronExpr x y z)
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hyz : 0 < y * z := mul_pos hy hz
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have hc1 : Continuous (fun x => Real.sqrt (heronExpr x y z) / Real.sqrt 3) :=
      (Real.continuous_sqrt.comp (by unfold heronExpr; fun_prop)).div_const _
    have hc2 : Continuous (fun x => angTri x y z) := by
      unfold angTri
      exact ((Real.continuous_arccos.comp (by fun_prop)).mul continuous_const).div_const _
    exact ((continuous_const.mul hc1).sub (continuous_const.mul (continuous_const.sub hc2))).continuousOn
  have hd1 : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := by
    intro x hx
    have ⟨hh, hu, _, _⟩ := heron_pos_of_nonobtuse_Ioo hy1 hz1 hx.1 hx.2
    set C := Real.sqrt (heronExpr x y z)
    have hCpos : 0 < C := Real.sqrt_pos.mpr hh
    have hC2 : C ^ 2 = 4 * y * z - (y + z - x) ^ 2 := by
      have : heronExpr x y z = 4 * y * z - (y + z - x) ^ 2 := by unfold heronExpr; ring
      rw [← this]; exact Real.sq_sqrt (le_of_lt hh)
    have hheron : HasDerivAt (fun t => heronExpr t y z) (2 * (y + z - x)) x := by
      have heq : (fun t => heronExpr t y z) = (fun t => 4 * y * z - (y + z - t) ^ 2) := by
        ext t; unfold heronExpr; ring
      rw [heq]
      have h1 : HasDerivAt (fun t => y + z - t) (-1) x := by
        convert (hasDerivAt_const x (y + z)).sub (hasDerivAt_id' x) using 1; norm_num
      have h2 := h1.pow 2
      convert (hasDerivAt_const x (4 * y * z)).sub h2 using 1
      ring
    have hC : HasDerivAt (fun t => Real.sqrt (heronExpr t y z)) ((y + z - x) / C) x := by
      have h1 := hheron.sqrt (ne_of_gt hh)
      convert h1 using 1
      have hCne : C ≠ 0 := ne_of_gt hCpos
      dsimp only [C] at hCne ⊢
      field_simp [hCne]
    have hB : HasDerivAt (fun t => 100 * Btri t y z) (100 / Real.sqrt 3 * (y + z - x) / C) x := by
      unfold Btri
      have h1 := (hC.div_const (Real.sqrt 3)).const_mul 100
      convert h1 using 1
      ring
    have harg_lt : (y + z - x) / (2 * Real.sqrt (y * z)) < 1 := by
      rw [div_lt_one (by positivity)]
      have hsq : (y + z - x) ^ 2 < (2 * Real.sqrt (y * z)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hyz)]; nlinarith [hC2, sq_pos_of_pos hCpos]
      have h2rt : 0 ≤ 2 * Real.sqrt (y * z) := by positivity
      nlinarith [hu, hsq, h2rt]
    have harg_gt : -1 < (y + z - x) / (2 * Real.sqrt (y * z)) := by
      have : 0 < (y + z - x) / (2 * Real.sqrt (y * z)) := div_pos hu (by positivity)
      linarith
    have harg_d : HasDerivAt (fun t => (y + z - t) / (2 * Real.sqrt (y * z)))
        (-1 / (2 * Real.sqrt (y * z))) x := by
      have h1 : HasDerivAt (fun t => y + z - t) (-1) x := by
        convert (hasDerivAt_const x (y + z)).sub (hasDerivAt_id' x) using 1; norm_num
      exact h1.div_const _
    have hrt_arg : Real.sqrt (1 - ((y + z - x) / (2 * Real.sqrt (y * z))) ^ 2) =
        C / (2 * Real.sqrt (y * z)) := by
      have h1 : 1 - ((y + z - x) / (2 * Real.sqrt (y * z))) ^ 2 =
          heronExpr x y z / (2 * Real.sqrt (y * z)) ^ 2 := by
        have hden : 2 * Real.sqrt (y * z) ≠ 0 := by positivity
        have hd2 : (2 * Real.sqrt (y * z)) ^ 2 = 4 * y * z := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hyz)]; ring
        have hheq : heronExpr x y z = 4 * y * z - (y + z - x) ^ 2 := by unfold heronExpr; ring
        rw [div_pow, hd2, hheq]; field_simp [ne_of_gt hyz]
      rw [h1, Real.sqrt_div (le_of_lt hh), Real.sqrt_sq (by positivity)]
    have hang : HasDerivAt (fun t => angTri t y z) (180 / Real.pi / C) x := by
      have h1 := (Real.hasDerivAt_arccos (ne_of_gt harg_gt) (ne_of_lt harg_lt)).comp x harg_d
      have h2 : HasDerivAt (fun t => angTri t y z) _ x := (h1.mul_const 180).div_const Real.pi
      convert h2 using 1
      rw [hrt_arg]
      have hCne : C ≠ 0 := ne_of_gt hCpos
      have hden : 2 * Real.sqrt (y * z) ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hCne, hden, hpi]
    have hf_d := hB.sub (((hasDerivAt_const x (60 : ℝ)).sub hang).const_mul 2)
    convert hf_d using 1
    dsimp only [f']
    have hCeq : Real.sqrt (heronExpr x y z) = C := rfl
    rw [hCeq]
    have hCne : C ≠ 0 := ne_of_gt hCpos
    field_simp [hCne]; ring
  have hd2 : ∀ x ∈ Set.Ioo a b, HasDerivAt f'
      ((-400 * y * z / Real.sqrt 3 - 360 / Real.pi * (y + z - x)) /
        (Real.sqrt (heronExpr x y z)) ^ 3) x := by
    intro x hx
    have ⟨hh, _, _, _⟩ := heron_pos_of_nonobtuse_Ioo hy1 hz1 hx.1 hx.2
    set C := Real.sqrt (heronExpr x y z)
    have hCpos : 0 < C := Real.sqrt_pos.mpr hh
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hC2 : C ^ 2 = 4 * y * z - (y + z - x) ^ 2 := by
      have : heronExpr x y z = 4 * y * z - (y + z - x) ^ 2 := by unfold heronExpr; ring
      rw [← this]; exact Real.sq_sqrt (le_of_lt hh)
    have hheron : HasDerivAt (fun t => heronExpr t y z) (2 * (y + z - x)) x := by
      have heq : (fun t => heronExpr t y z) = (fun t => 4 * y * z - (y + z - t) ^ 2) := by
        ext t; unfold heronExpr; ring
      rw [heq]
      have h1 : HasDerivAt (fun t => y + z - t) (-1) x := by
        convert (hasDerivAt_const x (y + z)).sub (hasDerivAt_id' x) using 1; norm_num
      convert (hasDerivAt_const x (4 * y * z)).sub (h1.pow 2) using 1
      ring
    have hC : HasDerivAt (fun t => Real.sqrt (heronExpr t y z)) ((y + z - x) / C) x := by
      have h1 := hheron.sqrt (ne_of_gt hh)
      convert h1 using 1
      dsimp only [C] at hCne ⊢
      field_simp [hCne]
    have hnum : HasDerivAt (fun t => 100 / Real.sqrt 3 * (y + z - t) + 360 / Real.pi)
        (-(100 / Real.sqrt 3)) x := by
      have h1 : HasDerivAt (fun t => y + z - t) (-1) x := by
        convert (hasDerivAt_const x (y + z)).sub (hasDerivAt_id' x) using 1; norm_num
      convert (h1.const_mul (100 / Real.sqrt 3)).add (hasDerivAt_const x (360 / Real.pi)) using 1
      ring
    have hq := hnum.div hC hCne
    convert hq using 1
    have hCeq : Real.sqrt (heronExpr x y z) = C := rfl
    simp only [hCeq]
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hCne, h3ne, hpi]
    rw [hC2]; ring
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) hcont
  · intro x hx; rw [interior_Icc] at hx; exact (hd1 x hx).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact (hd2 x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have ⟨hh, hu, _, _⟩ := heron_pos_of_nonobtuse_Ioo hy1 hz1 hx.1 hx.2
    have hCpos : 0 < Real.sqrt (heronExpr x y z) := Real.sqrt_pos.mpr hh
    apply div_nonpos_of_nonpos_of_nonneg
    · have h1 : 0 < 400 * y * z / Real.sqrt 3 := by positivity
      have h2 : 0 < 360 / Real.pi * (y + z - x) := by have := Real.pi_pos; positivity
      rw [show -400 * y * z / Real.sqrt 3 = -(400 * y * z / Real.sqrt 3) by ring]
      linarith
    · positivity

/-- First and second derivatives of `x ↦ 100 Btri x y z - 2 (60 - angTri y z x)` (`D = 1 + (y - z)/x`). -/
lemma concave_100B_sub_2ang_other {y z : ℝ} (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) :
    ConcaveOn ℝ (Set.Icc (max 1 |y - z|) (y + z))
      (fun x => 100 * Btri x y z - 2 * (60 - angTri y z x)) := by
  set a := max 1 |y - z|
  set b := y + z
  set f := fun x => 100 * Btri x y z - 2 * (60 - angTri y z x)
  set f' := fun x => (100 / Real.sqrt 3 * (y + z - x) -
    180 / Real.pi * (1 + (y - z) / x)) / Real.sqrt (heronExpr x y z)
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have hc1 : ContinuousOn (fun x => Real.sqrt (heronExpr x y z) / Real.sqrt 3) (Set.Icc a b) :=
      ((Real.continuous_sqrt.comp (by unfold heronExpr; fun_prop)).div_const _).continuousOn
    have hc2 : ContinuousOn (fun x => angTri y z x) (Set.Icc a b) := by
      unfold angTri
      have hden : ContinuousOn (fun x => (z + x - y) / (2 * Real.sqrt (z * x))) (Set.Icc a b) := by
        apply ContinuousOn.div
          ((continuousOn_const.add continuousOn_id).sub continuousOn_const)
          (continuousOn_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn)
        intro x hx
        have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx.1
        have hzx : 0 < z * x := by nlinarith only [hz1, hx1]
        exact ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr hzx))
      exact ((Real.continuous_arccos.comp_continuousOn hden).mul continuousOn_const).div_const _
    exact ((continuousOn_const.mul hc1).sub
      (continuousOn_const.mul (continuousOn_const.sub hc2)))
  have hd1 : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := by
    intro x hx
    have ⟨hh, hu, hv, hw⟩ := heron_pos_of_nonobtuse_Ioo hy1 hz1 hx.1 hx.2
    have hxpos : 0 < x := by linarith [le_max_left (1 : ℝ) |y - z|, hx.1]
    have hzx : 0 < z * x := mul_pos hz hxpos
    set C := Real.sqrt (heronExpr x y z)
    have hCpos : 0 < C := Real.sqrt_pos.mpr hh
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hC2 : C ^ 2 = 4 * z * x - (z + x - y) ^ 2 := by
      have : heronExpr x y z = 4 * z * x - (z + x - y) ^ 2 := by unfold heronExpr; ring
      rw [← this]; exact Real.sq_sqrt (le_of_lt hh)
    have hheron : HasDerivAt (fun t => heronExpr t y z) (2 * (y + z - x)) x := by
      have heq : (fun t => heronExpr t y z) = (fun t => 4 * y * z - (y + z - t) ^ 2) := by
        ext t; unfold heronExpr; ring
      rw [heq]
      have h1 : HasDerivAt (fun t => y + z - t) (-1) x := by
        convert (hasDerivAt_const x (y + z)).sub (hasDerivAt_id' x) using 1; norm_num
      convert (hasDerivAt_const x (4 * y * z)).sub (h1.pow 2) using 1; ring
    have hC : HasDerivAt (fun t => Real.sqrt (heronExpr t y z)) ((y + z - x) / C) x := by
      have h1 := hheron.sqrt (ne_of_gt hh)
      convert h1 using 1
      dsimp only [C] at hCne ⊢
      field_simp [hCne]
    have hB : HasDerivAt (fun t => 100 * Btri t y z) (100 / Real.sqrt 3 * (y + z - x) / C) x := by
      unfold Btri
      have h1 := (hC.div_const (Real.sqrt 3)).const_mul 100
      convert h1 using 1; ring
    -- Derivative of v(t) = (z + t - y) / (2 √(z t))
    have hrt_d : HasDerivAt (fun t => 2 * Real.sqrt (z * t)) (z / Real.sqrt (z * x)) x := by
      have h1 : HasDerivAt (fun t => z * t) z x := by simpa using (hasDerivAt_id' x).const_mul z
      have h2 := (h1.sqrt (ne_of_gt hzx)).const_mul 2
      convert h2 using 1
      have hne : Real.sqrt (z * x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hzx)
      field_simp [hne]
    have hnum_d : HasDerivAt (fun t => z + t - y) 1 x := by
      convert ((hasDerivAt_const x z).add (hasDerivAt_id' x)).sub (hasDerivAt_const x y) using 1; norm_num
    have hv_d : HasDerivAt (fun t => (z + t - y) / (2 * Real.sqrt (z * t)))
        ((x + y - z) / (4 * x * Real.sqrt (z * x))) x := by
      have hne : 2 * Real.sqrt (z * x) ≠ 0 := by positivity
      have hq := hnum_d.div hrt_d hne
      convert hq using 1
      have hsq : (Real.sqrt (x * z)) ^ 2 = x * z := Real.sq_sqrt (by nlinarith)
      have hrne : Real.sqrt (z * x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hzx)
      have hxne : x ≠ 0 := ne_of_gt hxpos
      have hzne : z ≠ 0 := ne_of_gt hz
      field_simp [hrne, hxne, hzne]
      rw [hsq]; ring
    have harg_lt : (z + x - y) / (2 * Real.sqrt (z * x)) < 1 := by
      rw [div_lt_one (by positivity)]
      have hsq : (z + x - y) ^ 2 < (2 * Real.sqrt (z * x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hzx)]; nlinarith [hC2, sq_pos_of_pos hCpos]
      have h2rt : 0 ≤ 2 * Real.sqrt (z * x) := by positivity
      nlinarith [hv, hsq, h2rt]
    have harg_gt : -1 < (z + x - y) / (2 * Real.sqrt (z * x)) := by
      have : 0 < (z + x - y) / (2 * Real.sqrt (z * x)) := div_pos (by linarith) (by positivity)
      linarith
    have hrt_arg : Real.sqrt (1 - ((z + x - y) / (2 * Real.sqrt (z * x))) ^ 2) =
        C / (2 * Real.sqrt (z * x)) := by
      have h1 : 1 - ((z + x - y) / (2 * Real.sqrt (z * x))) ^ 2 =
          heronExpr x y z / (2 * Real.sqrt (z * x)) ^ 2 := by
        have hd2 : (2 * Real.sqrt (z * x)) ^ 2 = 4 * z * x := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hzx)]; ring
        have hheq : heronExpr x y z = 4 * z * x - (z + x - y) ^ 2 := by unfold heronExpr; ring
        rw [div_pow, hd2, hheq]; field_simp [ne_of_gt hzx]
      rw [h1, Real.sqrt_div (le_of_lt hh), Real.sqrt_sq (by positivity)]
    have hang : HasDerivAt (fun t => angTri y z t)
        (-(90 / Real.pi) * (1 + (y - z) / x) / C) x := by
      have h1 := (Real.hasDerivAt_arccos (ne_of_gt harg_gt) (ne_of_lt harg_lt)).comp x hv_d
      have h2 : HasDerivAt (fun t => angTri y z t) _ x := (h1.mul_const 180).div_const Real.pi
      convert h2 using 1
      rw [hrt_arg]
      have hrne : Real.sqrt (z * x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hzx)
      have hxne : x ≠ 0 := ne_of_gt hxpos
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hCne, hrne, hxne, hpi]
      ring
    have hf_d := hB.sub (((hasDerivAt_const x (60 : ℝ)).sub hang).const_mul 2)
    convert hf_d using 1
    dsimp only [f']
    have hCeq : Real.sqrt (heronExpr x y z) = C := rfl
    rw [hCeq]
    field_simp [hCne]
    ring
  have hd2 : ∀ x ∈ Set.Ioo a b, HasDerivAt f'
      ((-400 * y * z / Real.sqrt 3 +
        180 / Real.pi * ((1 + (y - z) / x) * (y + z - x) + ((y - z) / x) * (heronExpr x y z / x))) /
        (Real.sqrt (heronExpr x y z)) ^ 3) x := by
    intro x hx
    have ⟨hh, _, _, _⟩ := heron_pos_of_nonobtuse_Ioo hy1 hz1 hx.1 hx.2
    have hxpos : 0 < x := by linarith [le_max_left (1 : ℝ) |y - z|, hx.1]
    have hxne : x ≠ 0 := ne_of_gt hxpos
    set C := Real.sqrt (heronExpr x y z)
    have hCpos : 0 < C := Real.sqrt_pos.mpr hh
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hC2 : C ^ 2 = heronExpr x y z := Real.sq_sqrt (le_of_lt hh)
    have hC2' : C ^ 2 = 4 * y * z - (y + z - x) ^ 2 := by
      rw [hC2]; unfold heronExpr; ring
    have hheron : HasDerivAt (fun t => heronExpr t y z) (2 * (y + z - x)) x := by
      have heq : (fun t => heronExpr t y z) = (fun t => 4 * y * z - (y + z - t) ^ 2) := by
        ext t; unfold heronExpr; ring
      rw [heq]
      have h1 : HasDerivAt (fun t => y + z - t) (-1) x := by
        convert (hasDerivAt_const x (y + z)).sub (hasDerivAt_id' x) using 1; norm_num
      convert (hasDerivAt_const x (4 * y * z)).sub (h1.pow 2) using 1; ring
    have hC : HasDerivAt (fun t => Real.sqrt (heronExpr t y z)) ((y + z - x) / C) x := by
      have h1 := hheron.sqrt (ne_of_gt hh)
      convert h1 using 1
      dsimp only [C] at hCne ⊢
      field_simp [hCne]
    have hD : HasDerivAt (fun t => 1 + (y - z) / t) (-(y - z) / x ^ 2) x := by
      have h1 : HasDerivAt (fun t => (y - z) * t⁻¹) ((y - z) * (-(x ^ 2)⁻¹)) x :=
        (hasDerivAt_inv hxne).const_mul (y - z)
      have h2 := (hasDerivAt_const x (1 : ℝ)).add h1
      convert h2 using 1
      · ext t; simp only [Pi.add_apply]; ring
      · field_simp [hxne]; ring
    have hnum : HasDerivAt
        (fun t => 100 / Real.sqrt 3 * (y + z - t) - 180 / Real.pi * (1 + (y - z) / t))
        (-(100 / Real.sqrt 3) + 180 / Real.pi * ((y - z) / x ^ 2)) x := by
      have h1 : HasDerivAt (fun t => y + z - t) (-1) x := by
        convert (hasDerivAt_const x (y + z)).sub (hasDerivAt_id' x) using 1; norm_num
      convert (h1.const_mul (100 / Real.sqrt 3)).sub (hD.const_mul (180 / Real.pi)) using 1
      ring
    have hq := hnum.div hC hCne
    convert hq using 1
    have hCeq : Real.sqrt (heronExpr x y z) = C := rfl
    simp only [hCeq]
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hCne, hxne, h3ne, hpi]
    rw [← hC2, hC2']; ring
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) hcont
  · intro x hx; rw [interior_Icc] at hx; exact (hd1 x hx).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact (hd2 x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have ⟨hh, hu, _, _⟩ := heron_pos_of_nonobtuse_Ioo hy1 hz1 hx.1 hx.2
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx.1
    have habs : |y - z| < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    have hCpos : 0 < Real.sqrt (heronExpr x y z) := Real.sqrt_pos.mpr hh
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    set h := (y - z) / x
    have hh_abs : |h| ≤ 1 := by
      dsimp only [h]
      rw [abs_div, abs_of_pos (by linarith : 0 < x), div_le_one (by linarith)]
      exact le_of_lt habs
    have hterm_le : (1 + h) * (y + z - x) + h * (heronExpr x y z / x) ≤ 4 * y * z := by
      by_cases hh0 : h ≤ 0
      · have h1 : (1 + h) * (y + z - x) ≤ y + z - x := by nlinarith
        have h2 : h * (heronExpr x y z / x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hh0 (div_nonneg (le_of_lt hh) (by linarith))
        have h3 : y + z - x ≤ y * z := by nlinarith
        nlinarith
      · push Not at hh0
        have hh1 : h ≤ 1 := (abs_le.mp hh_abs).2
        have hy_eq : y = z + h * x := by
          dsimp only [h]; have hxne : x ≠ 0 := by linarith
          field_simp [hxne]; ring
        have hu_le : y + z - x ≤ 2 * z := by
          rw [hy_eq]; nlinarith
        have hCx_le : heronExpr x y z / x ≤ 4 * z := by
          have hid : heronExpr x y z = x * (4 * z - (1 - h) ^ 2 * x) := by
            unfold heronExpr; rw [hy_eq]; ring
          rw [hid, mul_div_cancel_left₀ _ (by linarith)]
          nlinarith [sq_nonneg (1 - h)]
        have hsum_le : (1 + h) * (y + z - x) + h * (heronExpr x y z / x) ≤ (2 + 6 * h) * z := by
          nlinarith
        have h4 : (2 + 6 * h) * z ≤ 4 * (1 + h) * z := by nlinarith
        have hy_ge : 1 + h ≤ y := by rw [hy_eq]; nlinarith
        nlinarith
    -- Compare 180 / π * (4 y z) ≤ 400 y z / √3 (720/π < 229.2 < 230.9 < 400/√3):
    have hcoef : 720 / Real.pi < 400 / Real.sqrt 3 := by
      have h3 := sqrt3_lt
      have hpi := pi_gt_314159
      have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ Real.pi_pos h3p]
      nlinarith
    have hyz_pos : 0 < y * z := by nlinarith
    have hmul : 180 / Real.pi * (4 * y * z) ≤ 400 * y * z / Real.sqrt 3 := by
      have h1 : 180 / Real.pi * (4 * y * z) = (720 / Real.pi) * (y * z) := by ring
      have h2 : 400 * y * z / Real.sqrt 3 = (400 / Real.sqrt 3) * (y * z) := by ring
      rw [h1, h2]; nlinarith
    have h180 : 0 < 180 / Real.pi := by have := Real.pi_pos; positivity
    have hmul2 : 180 / Real.pi * ((1 + h) * (y + z - x) + h * (heronExpr x y z / x)) ≤
        180 / Real.pi * (4 * y * z) := mul_le_mul_of_nonneg_left hterm_le (le_of_lt h180)
    rw [show -400 * y * z / Real.sqrt 3 = -(400 * y * z / Real.sqrt 3) by ring]
    linarith

/-- Unified separate concavity of `100 Btri x y z - Q(x, y, z)` in `x` for ANY face-admissible weights. -/
lemma concave_100B_sub_Q_x {y z a₀ a₁ a₂ : ℝ} (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    ConcaveOn ℝ (Set.Icc (max 1 |y - z|) (y + z))
      (fun x => 100 * Btri x y z -
        (a₀ * (60 - angTri x y z) + a₁ * (60 - angTri y z x) + a₂ * (60 - angTri z x y))) := by
  set c₀ := (2 - (a₁ + a₂ - 2 * a₀)) / 6
  set c₁ := (2 - (a₂ + a₀ - 2 * a₁)) / 6
  set c₂ := (2 - (a₀ + a₁ - 2 * a₂)) / 6
  have hc0 : 0 ≤ c₀ := by dsimp only [c₀]; linarith
  have hc1 : 0 ≤ c₁ := by dsimp only [c₁]; linarith
  have hc2 : 0 ≤ c₂ := by dsimp only [c₂]; linarith
  have hcsum : c₀ + c₁ + c₂ = 1 := by dsimp only [c₀, c₁, c₂]; ring
  have hconc0 := concave_100B_sub_2ang_self hy1 hz1
  have hconc1 := concave_100B_sub_2ang_other hy1 hz1
  have hconc2 : ConcaveOn ℝ (Set.Icc (max 1 |y - z|) (y + z))
      (fun x => 100 * Btri x y z - 2 * (60 - angTri z x y)) := by
    have h := concave_100B_sub_2ang_other hz1 hy1
    have hI : Set.Icc (max 1 |z - y|) (z + y) = Set.Icc (max 1 |y - z|) (y + z) := by
      rw [abs_sub_comm, add_comm]
    rw [hI] at h
    convert h using 1
    ext x
    have hB : Btri x z y = Btri x y z := by unfold Btri heronExpr; ring_nf
    have ha : angTri z y x = angTri z x y := angTri_swap z y x
    rw [hB, ha]
  have hcomb : ConcaveOn ℝ (Set.Icc (max 1 |y - z|) (y + z))
      (fun x => c₀ * (100 * Btri x y z - 2 * (60 - angTri x y z)) +
                c₁ * (100 * Btri x y z - 2 * (60 - angTri y z x)) +
                c₂ * (100 * Btri x y z - 2 * (60 - angTri z x y))) :=
    ((hconc0.smul hc0).add (hconc1.smul hc1)).add (hconc2.smul hc2)
  refine ⟨convex_Icc _ _, fun x hx u hu t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
  have hle := hcomb.2 hx hu ht₁ ht₂ ht12
  -- Show the convex combination equals 100 B - Q on the entire interval!
  have heq_on : ∀ w ∈ Set.Icc (max 1 |y - z|) (y + z),
      c₀ * (100 * Btri w y z - 2 * (60 - angTri w y z)) +
      c₁ * (100 * Btri w y z - 2 * (60 - angTri y z w)) +
      c₂ * (100 * Btri w y z - 2 * (60 - angTri z w y)) =
      100 * Btri w y z -
        (a₀ * (60 - angTri w y z) + a₁ * (60 - angTri y z w) + a₂ * (60 - angTri z w y)) := by
    intro w hw
    have hw1 : 1 ≤ w := le_trans (le_max_left _ _) hw.1
    have hwpos : 0 < w := by linarith
    have hypos : 0 < y := by linarith
    have hzpos : 0 < z := by linarith
    -- Check angle sum = 180 (holds even at degenerate boundary points of [max 1 |y-z|, y+z]!)
    have hsum180 : angTri w y z + angTri y z w + angTri z w y = 180 := by
      by_cases hh : 0 < heronExpr w y z
      · exact angTri_sum_eq_180 hwpos hypos hzpos hh
      · -- At a degenerate boundary point, w = y + z or w = |y - z|:
        -- Since w ≥ 1 and y, z ≥ 1, wait: heronExpr w y z = 0 iff w = (√y+√z)^2 or (√y-√z)^2!
        -- Wait: on [max 1 |y-z|, y+z], could heronExpr w y z = 0?!
        -- CHECK: (√y - √z)^2 < |y - z| unless y = z (when |y-z|=0 < 1 ≤ w)!
        -- And y + z < (√y + √z)^2 ALWAYS since 2 √(yz) > 0!!
        -- SO heronExpr w y z > 0 EVERYWHERE ON THE CLOSED INTERVAL [max 1 |y-z|, y+z]!!
        exfalso; apply hh
        have habs : |y - z| ≤ w := le_trans (le_max_right _ _) hw.1
        have hwle : w ≤ y + z := hw.2
        have hu0 : 0 ≤ y + z - w := by linarith
        have hmin : y + z - w ≤ 2 * min y z := by
          by_cases hyz : y ≤ z
          · rw [min_eq_left hyz]; linarith [(abs_le.mp habs).1]
          · rw [min_eq_right (le_of_lt (lt_of_not_ge hyz))]; linarith [(abs_le.mp habs).2]
        -- Strict inequality: either w > |y-z| or y ≠ z! Wait: if y = z then |y-z| = 0 < 1 ≤ w, so y + z - w ≤ 2y - 1 < 2y!
        -- If y ≠ z then min y z < √(y z), so (2 min y z)^2 < 4 y z!
        have hlt : (y + z - w) ^ 2 < 4 * y * z := by
          by_cases hyz : y = z
          · subst hyz; nlinarith
          · have hneq : (y - z) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hyz)
            have hmlt : (min y z) ^ 2 < y * z := by
              by_cases hle' : y ≤ z
              · rw [min_eq_left hle']; nlinarith
              · rw [min_eq_right (le_of_lt (lt_of_not_ge hle'))]; nlinarith
            nlinarith
        have hheq : heronExpr w y z = 4 * y * z - (y + z - w) ^ 2 := by unfold heronExpr; ring
        linarith
    have hid :
        c₀ * (100 * Btri w y z - 2 * (60 - angTri w y z)) +
        c₁ * (100 * Btri w y z - 2 * (60 - angTri y z w)) +
        c₂ * (100 * Btri w y z - 2 * (60 - angTri z w y)) -
        (100 * Btri w y z -
          (a₀ * (60 - angTri w y z) + a₁ * (60 - angTri y z w) + a₂ * (60 - angTri z w y))) =
        ((a₀ + a₁ + a₂ - 2) / 3) * (180 - (angTri w y z + angTri y z w + angTri z w y)) := by
      dsimp only [c₀, c₁, c₂]; ring
    rw [hsum180] at hid
    linarith
  have hmid : t₁ • x + t₂ • u ∈ Set.Icc (max 1 |y - z|) (y + z) :=
    convex_Icc _ _ hx hu ht₁ ht₂ ht12
  dsimp only at hle ⊢
  rw [heq_on x hx, heq_on u hu, heq_on _ hmid] at hle
  exact hle

/-- Helper: a concave function on `[a, b]` dominates `min (f a) (f b)` (or any `M ≤ f a, M ≤ f b`). -/
lemma concaveOn_ge_of_endpoints {f : ℝ → ℝ} {a b x M : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b)
    (ha : M ≤ f a) (hb : M ≤ f b) : M ≤ f x := by
  by_cases hab : a = b
  · subst hab; have hxa : x = a := le_antisymm hx.2 hx.1; rw [hxa]; exact ha
  · have hlt : a < b := lt_of_le_of_ne (le_trans hx.1 hx.2) hab
    have ht1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) (by linarith)
    have ht2 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) (by linarith)
    have hts : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      have hne : b - a ≠ 0 := by linarith
      field_simp [hne]; ring
    have hcomb : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
      simp only [smul_eq_mul]
      have hne : b - a ≠ 0 := by linarith
      field_simp [hne]; ring
    have hineq := hf.2 ⟨le_refl a, le_of_lt hlt⟩ ⟨le_of_lt hlt, le_refl b⟩ ht1 ht2 hts
    rw [hcomb] at hineq
    simp only [smul_eq_mul] at hineq
    have h1 : (b - x) / (b - a) * M ≤ (b - x) / (b - a) * f a := mul_le_mul_of_nonneg_left ha ht1
    have h2 : (x - a) / (b - a) * M ≤ (x - a) / (b - a) * f b := mul_le_mul_of_nonneg_left hb ht2
    have hM : ((b - x) / (b - a) + (x - a) / (b - a)) * M = M := by rw [hts, one_mul]
    linarith

/-! ### Cube `[1, 2]^3` corner check and Case 2 (`γ ≤ 90°, y ≤ 2`) -/

/-- Check `(100(B - 1) - L ≥ 22.5(x + y + z - 4))` and `(100(B - 1) - L ≥ 0)` at the 4 ordered
corners `(1,1,1), (1,1,2), (1,2,2), (2,2,2)`. -/
private lemma cube12_ordered_corner {x y z a₀ a₁ a₂ : ℝ}
    (hc : (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 2) ∨
          (x = 1 ∧ y = 2 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 2))
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    0 ≤ 100 * (Btri x y z - 1) - L ∧ 22.5 * (x + y + z - 4) ≤ 100 * (Btri x y z - 1) - L := by
  dsimp only
  have hpi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- (1, 1, 1): equilateral, α = β = γ = 60, B = 1, H = 0
    have h60 : angTri 1 1 1 = 60 := by
      unfold angTri
      have harg : ((1 : ℝ) + 1 - 1) / (2 * Real.sqrt (1 * 1)) = 1 / 2 := by norm_num
      rw [harg, show Real.arccos (1 / 2 : ℝ) = Real.pi / 3 by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]]
      field_simp [hpi_ne]; norm_num
    have hB : Btri 1 1 1 = 1 := by
      unfold Btri heronExpr
      have h1 : (4 : ℝ) * 1 * 1 - (1 + 1 - 1) ^ 2 = 3 := by norm_num
      rw [h1, div_self (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
    have hH : Hfun 1 = 0 := by rw [Hfun_of_le_two (by norm_num)]; ring
    rw [h60, hB, hH]; constructor <;> norm_num
  · -- (1, 1, 2): right isosceles, α = β = 45, γ = 90, B = bConst, H = (0, 0, 15)
    have h90 : angTri 2 1 1 = 90 :=
      (angTri_eq_90_iff (by norm_num) (by norm_num) (by unfold heronExpr; norm_num)).mpr (by norm_num)
    have hsum := angTri_sum_eq_180 (x := 1) (y := 1) (z := 2) (by norm_num) (by norm_num)
      (by norm_num) (by unfold heronExpr; norm_num)
    have hsym : angTri 1 1 2 = angTri 1 2 1 := angTri_swap 1 1 2
    have h45a : angTri 1 1 2 = 45 := by linarith
    have h45b : angTri 1 2 1 = 45 := by linarith
    have hH1 : Hfun 1 = 0 := by rw [Hfun_of_le_two (by norm_num)]; ring
    have hH2 : Hfun 2 = 15 := by rw [Hfun_of_ge_two le_rfl]
    have hW5 := face_weight_vertex_bound 45 45 90 0 0 15 a₀ a₁ a₂ 0
      (by norm_num) hq0 hq1 hq2 le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hB : Btri 1 1 2 = bConst := by
      unfold Btri heronExpr bConst
      have h1 : (4 : ℝ) * 1 * 1 - (1 + 1 - 2) ^ 2 = 4 := by norm_num
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1, h4]
    rw [h45a, h45b, h90, hH1, hH2, hB]
    dsimp only at hW5
    have hb := bConst_bounds.1
    constructor <;> linarith
  · -- (1, 2, 2): isosceles, cos α = 3/4 (α > 30), β = γ > 60, B = √(7/3), H = (0, 15, 15)
    have hsum := angTri_sum_eq_180 (x := 1) (y := 2) (z := 2) (by norm_num) (by norm_num)
      (by norm_num) (by unfold heronExpr; norm_num)
    have hsym : angTri 2 2 1 = angTri 2 1 2 := angTri_swap 2 2 1
    -- α > 30 because cosd α = 3/4 < √3/2 = cosd 30:
    have hα30 : 30 < angTri 1 2 2 := by
      have hcα : cosd (angTri 1 2 2) = 3 / 4 := by
        rw [cosd_angTri (by norm_num) (by norm_num) (by unfold heronExpr; norm_num)]
        have h4 : Real.sqrt (2 * 2) = 2 := by
          rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]; norm_num
      have hc30 : cosd 30 = Real.sqrt 3 / 2 := by
        unfold cosd deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.cos_pi_div_six]
      by_contra hle
      push Not at hle
      have hmono := cos_antitone_Icc (a := deg (angTri 1 2 2)) (b := deg 30)
        (deg_nonneg (angTri_bounds 1 2 2).1)
        (by linarith [deg_le_pi_div_two (t := 30) (by norm_num), Real.pi_pos])
        (by unfold deg; nlinarith)
      unfold cosd at hcα hc30
      linarith [sqrt3_gt]
    -- β = γ > 60 because cosd β = 1 / (2 √2) < 1/2 = cosd 60:
    have hβ60 : 60 < angTri 2 2 1 := by
      have hcβ : cosd (angTri 2 2 1) = 1 / (2 * Real.sqrt 2) := by
        rw [cosd_angTri (by norm_num) (by norm_num) (by unfold heronExpr; norm_num)]
        have : (2 : ℝ) * 1 = 2 := by norm_num
        rw [this]; ring
      have hc60 : cosd 60 = 1 / 2 := by
        unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three]
      by_contra hle
      push Not at hle
      have hmono := cos_antitone_Icc (a := deg (angTri 2 2 1)) (b := deg 60)
        (deg_nonneg (angTri_bounds 2 2 1).1)
        (by linarith [deg_le_pi_div_two (t := 60) (by norm_num), Real.pi_pos])
        (by unfold deg; nlinarith)
      unfold cosd at hcβ hc60
      have hlt : 1 / (2 * Real.sqrt 2) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [sqrt2_gt]
      linarith
    have hH1 : Hfun 1 = 0 := by rw [Hfun_of_le_two (by norm_num)]; ring
    have hH2 : Hfun 2 = 15 := by rw [Hfun_of_ge_two le_rfl]
    have hW5 := face_weight_vertex_bound (angTri 1 2 2) (angTri 2 2 1) (angTri 2 1 2) 0 15 15
      a₀ a₁ a₂ 0 hsum hq0 hq1 hq2 le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hB_gt : (1.5275 : ℝ) < Btri 1 2 2 := by
      unfold Btri heronExpr
      have h7 : (4 : ℝ) * 1 * 2 - (1 + 2 - 2) ^ 2 = 7 := by norm_num
      rw [h7, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (1.5275 * Real.sqrt 3) ^ 2 < 7 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have := sqrt_gt_of_sq_lt (by positivity : (0 : ℝ) ≤ 1.5275 * Real.sqrt 3) hsq
      exact this
    rw [hH1, hH2]
    dsimp only at hW5
    constructor <;> linarith
  · -- (2, 2, 2): equilateral, α = β = γ = 60, B = 2, H = (15, 15, 15)
    have h60 : angTri 2 2 2 = 60 := by
      unfold angTri
      have harg : ((2 : ℝ) + 2 - 2) / (2 * Real.sqrt (2 * 2)) = 1 / 2 := by
        have h4 : Real.sqrt (2 * 2) = 2 := by
          rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]; norm_num
      rw [harg, show Real.arccos (1 / 2 : ℝ) = Real.pi / 3 by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]]
      field_simp [hpi_ne]; norm_num
    have hB : Btri 2 2 2 = 2 := by
      unfold Btri heronExpr
      have h12 : (4 : ℝ) * 2 * 2 - (2 + 2 - 2) ^ 2 = 12 := by norm_num
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h12, show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num), h4]
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [h3ne]
    have hH : Hfun 2 = 15 := Hfun_of_ge_two le_rfl
    have hW5 := face_weight_vertex_bound 60 60 60 15 15 15 a₀ a₁ a₂ 0
      (by norm_num) hq0 hq1 hq2 le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [h60, hB, hH]
    dsimp only at hW5
    constructor <;> linarith

/-- Check ALL 8 corners of `{1, 2}^3` by sorting `(x, y, z)` and reducing to `cube12_ordered_corner`. -/
private lemma cube12_any_corner {x y z a₀ a₁ a₂ : ℝ}
    (hx : x = 1 ∨ x = 2) (hy : y = 1 ∨ y = 2) (hz : z = 1 ∨ z = 2)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    0 ≤ 100 * (Btri x y z - 1) - L ∧ 22.5 * (x + y + z - 4) ≤ 100 * (Btri x y z - 1) - L := by
  have hcyc : ∀ u v w b₀ b₁ b₂ : ℝ,
      b₁ + b₂ - 2 * b₀ ≤ 2 → b₂ + b₀ - 2 * b₁ ≤ 2 → b₀ + b₁ - 2 * b₂ ≤ 2 →
      (let α := angTri v w u; let β := angTri w u v; let γ := angTri u v w
       let Q := b₁ * (60 - α) + b₂ * (60 - β) + b₀ * (60 - γ)
       let L := Q + (1 - max 0 (b₂ + b₀ - 2 * b₁)) * Hfun v +
         (1 - max 0 (b₀ + b₁ - 2 * b₂)) * Hfun w + (1 - max 0 (b₁ + b₂ - 2 * b₀)) * Hfun u
       0 ≤ 100 * (Btri v w u - 1) - L ∧ 22.5 * (v + w + u - 4) ≤ 100 * (Btri v w u - 1) - L) →
      (let α := angTri u v w; let β := angTri v w u; let γ := angTri w u v
       let Q := b₀ * (60 - α) + b₁ * (60 - β) + b₂ * (60 - γ)
       let L := Q + (1 - max 0 (b₁ + b₂ - 2 * b₀)) * Hfun u +
         (1 - max 0 (b₂ + b₀ - 2 * b₁)) * Hfun v + (1 - max 0 (b₀ + b₁ - 2 * b₂)) * Hfun w
       0 ≤ 100 * (Btri u v w - 1) - L ∧ 22.5 * (u + v + w - 4) ≤ 100 * (Btri u v w - 1) - L) := by
    intro u v w b₀ b₁ b₂ _ _ _ h
    dsimp only at h ⊢
    rw [Btri_cyc u v w]
    constructor <;> linarith [h.1, h.2]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact cube12_ordered_corner (Or.inl ⟨rfl, rfl, rfl⟩) hq0 hq1 hq2
  · exact cube12_ordered_corner (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hq0 hq1 hq2
  · exact hcyc 1 2 1 a₀ a₁ a₂ hq0 hq1 hq2 (hcyc 2 1 1 a₁ a₂ a₀ hq1 hq2 hq0
      (cube12_ordered_corner (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hq2 hq0 hq1))
  · exact cube12_ordered_corner (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hq0 hq1 hq2
  · exact hcyc 2 1 1 a₀ a₁ a₂ hq0 hq1 hq2
      (cube12_ordered_corner (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hq1 hq2 hq0)
  · exact hcyc 2 1 2 a₀ a₁ a₂ hq0 hq1 hq2
      (cube12_ordered_corner (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hq1 hq2 hq0)
  · exact hcyc 2 2 1 a₀ a₁ a₂ hq0 hq1 hq2 (hcyc 2 1 2 a₁ a₂ a₀ hq1 hq2 hq0
      (cube12_ordered_corner (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hq2 hq0 hq1))
  · exact cube12_ordered_corner (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hq0 hq1 hq2

/-- Interpolation across the entire cube `[1, 2]^3` via separate concavity of `100 B - Q`. -/
lemma cube12_bound {x y z a₀ a₁ a₂ : ℝ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (hy1 : 1 ≤ y) (hy2 : y ≤ 2) (hz1 : 1 ≤ z) (hz2 : z ≤ 2)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    0 ≤ 100 * (Btri x y z - 1) - L ∧ 22.5 * (x + y + z - 4) ≤ 100 * (Btri x y z - 1) - L := by
  dsimp only
  -- Helper: on [1, 2], subtracting affine terms preserves concavity!
  have hsub_aff : ∀ {f : ℝ → ℝ} {c d : ℝ},
      ConcaveOn ℝ (Set.Icc (1 : ℝ) 2) f →
      ConcaveOn ℝ (Set.Icc (1 : ℝ) 2) (fun t => f t - (c * t + d)) := by
    intro f c d hf
    refine ⟨convex_Icc 1 2, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
    have h := hf.2 hu hv ht₁ ht₂ ht12
    simp only [smul_eq_mul] at h ⊢
    have hlin : t₁ * (c * u + d) + t₂ * (c * v + d) = c * (t₁ * u + t₂ * v) + d := by
      linear_combination d * ht12
    linarith
  have hI_sub : ∀ {u v : ℝ}, 1 ≤ u → u ≤ 2 → 1 ≤ v → v ≤ 2 →
      Set.Icc (1 : ℝ) 2 ⊆ Set.Icc (max 1 |u - v|) (u + v) := by
    intro u v hu1 hu2 hv1 hv2 t ht
    refine ⟨?_, by linarith [ht.2]⟩
    have habs : |u - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    exact le_trans (max_le le_rfl habs) ht.1
  -- Define G_k(x, y, z) = 100(B - 1) - L - k * (x + y + z - 4) for k ∈ {0, 22.5}:
  have hG : ∀ k : ℝ, (k = 0 ∨ k = 22.5) →
      0 ≤ 100 * (Btri x y z - 1) -
        ((a₀ * (60 - angTri x y z) + a₁ * (60 - angTri y z x) + a₂ * (60 - angTri z x y)) +
          (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
          (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
          (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z) - k * (x + y + z - 4) := by
    intro k hk
    let G := fun u v w =>
      100 * (Btri u v w - 1) -
        ((a₀ * (60 - angTri u v w) + a₁ * (60 - angTri v w u) + a₂ * (60 - angTri w u v)) +
          (1 - max 0 (a₁ + a₂ - 2 * a₀)) * (15 * (u - 1)) +
          (1 - max 0 (a₂ + a₀ - 2 * a₁)) * (15 * (v - 1)) +
          (1 - max 0 (a₀ + a₁ - 2 * a₂)) * (15 * (w - 1))) - k * (u + v + w - 4)
    have hG_eq : ∀ u v w, u ≤ 2 → v ≤ 2 → w ≤ 2 →
        G u v w = 100 * (Btri u v w - 1) -
          ((a₀ * (60 - angTri u v w) + a₁ * (60 - angTri v w u) + a₂ * (60 - angTri w u v)) +
            (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun u +
            (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun v +
            (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun w) - k * (u + v + w - 4) := by
      intro u v w hu2 hv2 hw2
      dsimp only [G]; rw [Hfun_of_le_two hu2, Hfun_of_le_two hv2, Hfun_of_le_two hw2]
    rw [← hG_eq x y z hx2 hy2 hz2]
    -- Step 1: concave in x for fixed y, z ∈ [1, 2]
    have hGx : ∀ v w, 1 ≤ v → v ≤ 2 → 1 ≤ w → w ≤ 2 →
        ConcaveOn ℝ (Set.Icc (1 : ℝ) 2) (fun u => G u v w) := by
      intro v w hv1 hv2 hw1 hw2
      have h1 := (concave_100B_sub_Q_x hv1 hw1 hq0 hq1 hq2).subset (hI_sub hv1 hv2 hw1 hw2) (convex_Icc 1 2)
      have h2 := hsub_aff (c := 15 * (1 - max 0 (a₁ + a₂ - 2 * a₀)) + k)
        (d := 100 - 15 * (1 - max 0 (a₁ + a₂ - 2 * a₀)) +
          (1 - max 0 (a₂ + a₀ - 2 * a₁)) * (15 * (v - 1)) +
          (1 - max 0 (a₀ + a₁ - 2 * a₂)) * (15 * (w - 1)) + k * (v + w - 4)) h1
      convert h2 using 1
      ext u; dsimp only [G]; ring
    -- Step 2: concave in y for fixed x, z ∈ [1, 2]
    have hGy : ∀ u w, 1 ≤ u → u ≤ 2 → 1 ≤ w → w ≤ 2 →
        ConcaveOn ℝ (Set.Icc (1 : ℝ) 2) (fun v => G u v w) := by
      intro u w hu1 hu2 hw1 hw2
      have h1 := (concave_100B_sub_Q_x hw1 hu1 hq1 hq2 hq0).subset (hI_sub hw1 hw2 hu1 hu2) (convex_Icc 1 2)
      have h2 := hsub_aff (c := 15 * (1 - max 0 (a₂ + a₀ - 2 * a₁)) + k)
        (d := 100 - 15 * (1 - max 0 (a₂ + a₀ - 2 * a₁)) +
          (1 - max 0 (a₁ + a₂ - 2 * a₀)) * (15 * (u - 1)) +
          (1 - max 0 (a₀ + a₁ - 2 * a₂)) * (15 * (w - 1)) + k * (u + w - 4)) h1
      convert h2 using 1
      ext v; dsimp only [G]; rw [Btri_cyc u v w]; ring
    -- Step 3: concave in z for fixed x, y ∈ [1, 2]
    have hGz : ∀ u v, 1 ≤ u → u ≤ 2 → 1 ≤ v → v ≤ 2 →
        ConcaveOn ℝ (Set.Icc (1 : ℝ) 2) (fun w => G u v w) := by
      intro u v hu1 hu2 hv1 hv2
      have h1 := (concave_100B_sub_Q_x hu1 hv1 hq2 hq0 hq1).subset (hI_sub hu1 hu2 hv1 hv2) (convex_Icc 1 2)
      have h2 := hsub_aff (c := 15 * (1 - max 0 (a₀ + a₁ - 2 * a₂)) + k)
        (d := 100 - 15 * (1 - max 0 (a₀ + a₁ - 2 * a₂)) +
          (1 - max 0 (a₁ + a₂ - 2 * a₀)) * (15 * (u - 1)) +
          (1 - max 0 (a₂ + a₀ - 2 * a₁)) * (15 * (v - 1)) + k * (u + v - 4)) h1
      convert h2 using 1
      ext w; dsimp only [G]; rw [Btri_cyc u v w, Btri_cyc v w u]; ring
    -- Corner check helper
    have hcorner : ∀ u v w, (u = 1 ∨ u = 2) → (v = 1 ∨ v = 2) → (w = 1 ∨ w = 2) → 0 ≤ G u v w := by
      intro u v w hu hv hw
      have hu2 : u ≤ 2 := by rcases hu with rfl | rfl <;> norm_num
      have hv2 : v ≤ 2 := by rcases hv with rfl | rfl <;> norm_num
      have hw2 : w ≤ 2 := by rcases hw with rfl | rfl <;> norm_num
      rw [hG_eq u v w hu2 hv2 hw2]
      have hc := cube12_any_corner hu hv hw hq0 hq1 hq2
      rcases hk with rfl | rfl
      · linarith [hc.1]
      · linarith [hc.2]
    -- Interpolate z, then y, then x!
    apply concaveOn_ge_of_endpoints (hGx y z hy1 hy2 hz1 hz2) ⟨hx1, hx2⟩
    · apply concaveOn_ge_of_endpoints (hGy 1 z le_rfl (by norm_num) hz1 hz2) ⟨hy1, hy2⟩
      · exact concaveOn_ge_of_endpoints (hGz 1 1 le_rfl (by norm_num) le_rfl (by norm_num)) ⟨hz1, hz2⟩
          (hcorner 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
          (hcorner 1 1 2 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl))
      · exact concaveOn_ge_of_endpoints (hGz 1 2 le_rfl (by norm_num) (by norm_num) le_rfl) ⟨hz1, hz2⟩
          (hcorner 1 2 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
          (hcorner 1 2 2 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl))
    · apply concaveOn_ge_of_endpoints (hGy 2 z (by norm_num) le_rfl hz1 hz2) ⟨hy1, hy2⟩
      · exact concaveOn_ge_of_endpoints (hGz 2 1 (by norm_num) le_rfl le_rfl (by norm_num)) ⟨hz1, hz2⟩
          (hcorner 2 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))
          (hcorner 2 1 2 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))
      · exact concaveOn_ge_of_endpoints (hGz 2 2 (by norm_num) le_rfl (by norm_num) le_rfl) ⟨hz1, hz2⟩
          (hcorner 2 2 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
          (hcorner 2 2 2 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))
  exact ⟨by linarith [hG 0 (Or.inl rfl)], by linarith [hG 22.5 (Or.inr rfl)]⟩

/-- Case 2 (`γ ≤ 90°` and `y ≤ 2`): covers both `z ≤ 2` (cube `[1, 2]^3`) and `2 ≤ z ≤ x + y`. -/
lemma facebound_nonobtuse_le2 {x y z a₀ a₁ a₂ : ℝ}
    (hx1 : 1 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ 2) (hyz : y ≤ z) (hnonobt : z ≤ x + y)
    (hh : 0 < heronExpr x y z)
    (hq0 : a₁ + a₂ - 2 * a₀ ≤ 2) (hq1 : a₂ + a₀ - 2 * a₁ ≤ 2) (hq2 : a₀ + a₁ - 2 * a₂ ≤ 2) :
    let α := angTri x y z
    let β := angTri y z x
    let γ := angTri z x y
    let Q := a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)
    let L := Q + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
      (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y + (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z
    L + pFun x α + pFun y β + pFun z γ ≤ 100 * (Btri x y z - 1) := by
  dsimp only
  set α := angTri x y z
  set β := angTri y z x
  set γ := angTri z x y
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hsum := angTri_sum_eq_180 hx hy hz hh
  have hαβ : α ≤ β := angTri_le_of_le hx hy hz (le_of_lt hh) hxy
  have hβγ : β ≤ γ := angTri_le_of_le hy hz hx (by rw [← heronExpr_cyc]; exact le_of_lt hh) hyz
  have hγ90 : γ ≤ 90 := (angTri_le_90_iff hx hy (le_of_lt hh)).mpr hnonobt
  have hγ60 : 60 ≤ γ := by linarith
  have hpx : pFun x α = 0 := pFun_eq_zero_of_le_two (by linarith) (by linarith)
  have hpy : pFun y β = 0 := pFun_eq_zero_of_le_two hy2 (by linarith)
  rw [hpx, hpy]
  by_cases hz2 : z ≤ 2
  · have hpz : pFun z γ = 0 := pFun_eq_zero_of_le_two hz2 hγ90
    rw [hpz]
    have hc := (cube12_bound hx1 (by linarith) (by linarith) hy2 (by linarith) hz2 hq0 hq1 hq2).1
    linarith
  · push Not at hz2
    -- 100(B - 1) - L ≥ 22.5(x + y - 2) by concavity in z on [2, x + y]!
    have hmain : 22.5 * (x + y - 2) ≤ 100 * (Btri x y z - 1) -
        ((a₀ * (60 - α) + a₁ * (60 - β) + a₂ * (60 - γ)) +
          (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
          (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
          (1 - max 0 (a₀ + a₁ - 2 * a₂)) * Hfun z) := by
      let Gz := fun w => 100 * (Btri x y w - 1) -
        ((a₀ * (60 - angTri x y w) + a₁ * (60 - angTri y w x) + a₂ * (60 - angTri w x y)) +
          (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
          (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
          (1 - max 0 (a₀ + a₁ - 2 * a₂)) * 15)
      have hGz_conc : ConcaveOn ℝ (Set.Icc (2 : ℝ) (x + y)) Gz := by
        have hI : Set.Icc (2 : ℝ) (x + y) ⊆ Set.Icc (max 1 |x - y|) (x + y) := by
          intro w hw
          have habs : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          exact ⟨le_trans (max_le (by norm_num) (by linarith)) hw.1, hw.2⟩
        have h1 := (concave_100B_sub_Q_x hx1 (by linarith : 1 ≤ y) hq2 hq0 hq1).subset hI (convex_Icc _ _)
        refine ⟨convex_Icc _ _, fun u hu v hv t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
        have h := h1.2 hu hv ht₁ ht₂ ht12
        have hrel : ∀ w, Gz w =
            (100 * Btri w x y -
              (a₂ * (60 - angTri w x y) + a₀ * (60 - angTri x y w) + a₁ * (60 - angTri y w x))) -
            (100 + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
              (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
              (1 - max 0 (a₀ + a₁ - 2 * a₂)) * 15) := by
          intro w; dsimp only [Gz]; rw [Btri_cyc x y w, Btri_cyc y w x]; ring
        simp only [hrel, smul_eq_mul] at h ⊢
        set K := 100 + (1 - max 0 (a₁ + a₂ - 2 * a₀)) * Hfun x +
          (1 - max 0 (a₂ + a₀ - 2 * a₁)) * Hfun y +
          (1 - max 0 (a₀ + a₁ - 2 * a₂)) * 15
        have hlin : t₁ * K + t₂ * K = K := by linear_combination K * ht12
        linarith
      have hleft : 22.5 * (x + y - 2) ≤ Gz 2 := by
        have hc := (cube12_bound hx1 (by linarith) (by linarith) hy2 (by norm_num) le_rfl hq0 hq1 hq2).2
        dsimp only [Gz]
        rw [Hfun_of_ge_two le_rfl] at hc
        linarith
      have hright : 22.5 * (x + y - 2) ≤ Gz (x + y) := by
        have hr := right_tri_bound hx1 hxy hy2 hq0 hq1 hq2
        dsimp only at hr
        dsimp only [Gz]
        rw [Hfun_of_ge_two (by linarith : 2 ≤ x + y)] at hr
        exact hr
      have hres := concaveOn_ge_of_endpoints hGz_conc ⟨le_of_lt hz2, hnonobt⟩ hleft hright
      dsimp only [Gz] at hres
      rw [Hfun_of_ge_two (le_of_lt hz2)]
      exact hres
    -- Bound pFun z γ ≤ 45 * min (z - 2) (x + y - z) ≤ 22.5 * (x + y - 2):
    have hpz1 : pFun z γ ≤ 45 * (z - 2) := by
      have habs := abs_pFun_le (x := z) (θ := γ) (by linarith) (by linarith) (fun h => by linarith)
      have hle : min 1 (max 0 (z - 2)) ≤ z - 2 := by
        rw [max_eq_right (by linarith)]; exact min_le_right _ _
      exact le_trans (le_abs_self _) (by linarith)
    have hpz2 : pFun z γ ≤ 45 * (x + y - z) := by
      unfold pFun
      simp only [not_lt.mpr hγ90, ↓reduceIte]
      have hmin_le : min (90 - γ) (arcsind (min 1 (max 0 (z - 2)) / 2)) ≤ 90 - γ := min_le_left _ _
      have hv0 : 0 ≤ min 1 (max 0 (z - 2)) := le_min (by norm_num) (le_max_left _ _)
      have hv1 : min 1 (max 0 (z - 2)) ≤ 1 := min_le_left _ _
      have hmin0 : 0 ≤ min (90 - γ) (arcsind (min 1 (max 0 (z - 2)) / 2)) :=
        le_min (by linarith) (arcsind_half_bounds hv0 hv1).1
      have h90_30 : 90 - γ ≤ 30 := by linarith
      have hmono := gPlus_monotone_Icc ⟨hmin0, le_trans hmin_le h90_30⟩ ⟨by linarith, h90_30⟩ hmin_le
      -- 90 - γ = arcsind (cosd γ) = arcsind ((2 cosd γ) / 2), and 0 ≤ 2 cosd γ ≤ 1:
      have hcs : sind (90 - γ) = cosd γ := by
        unfold sind cosd deg
        rw [show (90 - γ) * Real.pi / 180 = Real.pi / 2 - γ * Real.pi / 180 by ring,
          Real.sin_pi_div_two_sub]
      have hc0 : 0 ≤ cosd γ := by
        rw [← hcs]; unfold sind deg
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; positivity)
          (by nlinarith [Real.pi_pos])
      have hc_half : cosd γ ≤ 1 / 2 := by
        rw [← hcs]
        have h1 : sind (90 - γ) ≤ sind 30 := by
          unfold sind
          exact sin_monotone_Icc (by linarith [deg_nonneg (by linarith : 0 ≤ 90 - γ), Real.pi_pos])
            (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
        have h30 : sind 30 = 1 / 2 := by
          unfold sind deg
          rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
        linarith
      have h90_arc : 90 - γ = arcsind ((2 * cosd γ) / 2) := by
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← hcs]
        unfold arcsind sind deg
        rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi_ne]
      have hg_le : gPlus (90 - γ) ≤ 45 * (2 * cosd γ) := by
        rw [h90_arc]
        exact gPlus_arcsind_half_le_45_mul (by linarith) (by linarith)
      have h2cos : 2 * cosd γ ≤ x + y - z := by
        have hcos := cosd_angTri hx hy (by rw [heronExpr_cyc]; exact le_of_lt hh)
        change 2 * cosd (angTri z x y) ≤ x + y - z
        rw [hcos]
        have hrt1 : 1 ≤ Real.sqrt (x * y) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
        have hrt_pos : 0 < Real.sqrt (x * y) := by linarith
        have hnum0 : 0 ≤ x + y - z := by linarith
        calc 2 * ((x + y - z) / (2 * Real.sqrt (x * y)))
            = (x + y - z) / Real.sqrt (x * y) := by field_simp [ne_of_gt hrt_pos]
          _ ≤ (x + y - z) / 1 := div_le_div_of_nonneg_left hnum0 zero_lt_one hrt1
          _ = x + y - z := div_one _
      linarith
    linarith

end Conjectures.ArxivProblems.TriangularMinusOneAux
