import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Conjectures.ArxivProblems.TriangularMinusOne.NumericBounds

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Planar Euclidean geometry, equilateral triangle standardization, base cases k = 2, 3,
and Davis's corner-occupation theorem (Theorem 2.3) for the Erdős–Oler conjecture proof,
following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y) : EuclideanSpace ℝ (Fin 2)`. -/
def mkPt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

@[simp] lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

lemma pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Squared Euclidean distance in `ℝ²`. -/
def distSq (p q : Pt) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

lemma distSq_eq_dist_sq (p q : Pt) : distSq p q = (dist p q) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, distSq]

lemma distSq_nonneg (p q : Pt) : 0 ≤ distSq p q := by
  unfold distSq; positivity

lemma distSq_symm (p q : Pt) : distSq p q = distSq q p := by
  unfold distSq; ring

lemma distSq_ge_one_iff {p q : Pt} : 1 ≤ dist p q ↔ 1 ≤ distSq p q := by
  rw [distSq_eq_dist_sq]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith [dist_nonneg (x := p) (y := q)]

/-- Signed doubled area `(b - a) × (c - a)` of triangle `abc`. -/
def cross2 (a b c : Pt) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Dot product `(a - b) · (c - b)` at vertex `b`. -/
def dotAt (a b c : Pt) : ℝ :=
  (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1)

/-- Unsigned Euclidean area of triangle `abc`. -/
noncomputable def triArea (a b c : Pt) : ℝ := |cross2 a b c| / 2

/-- Normalized area `B_f = 4 area(f) / √3` in units of one unit equilateral triangle. -/
noncomputable def normArea (a b c : Pt) : ℝ := 4 * triArea a b c / Real.sqrt 3

/-- Polynomial Heron's identity (3.1): `16 A^2 = 4 y z - (y + z - x)^2`. -/
lemma heron_sq (a b c : Pt) :
    16 * (triArea a b c) ^ 2 =
      4 * distSq b a * distSq b c - (distSq b a + distSq b c - distSq a c) ^ 2 := by
  unfold triArea cross2 distSq
  rw [div_pow, sq_abs]
  ring

lemma two_dotAt_eq (a b c : Pt) :
    2 * dotAt a b c = distSq b a + distSq b c - distSq a c := by
  unfold dotAt distSq; ring

lemma lagrange_cross_dot (a b c : Pt) :
    (cross2 b a c) ^ 2 + (dotAt a b c) ^ 2 = distSq b a * distSq b c := by
  unfold cross2 dotAt distSq; ring

/-! ### Angles in degrees, law of cosines, sine rule, circumradius -/

/-- Angle `∠abc` in degrees, lying in `[0, 180]`. -/
noncomputable def angleDeg (a b c : Pt) : ℝ :=
  Real.arccos (dotAt a b c / (dist b a * dist b c)) * 180 / Real.pi

lemma angleDeg_bounds (a b c : Pt) : 0 ≤ angleDeg a b c ∧ angleDeg a b c ≤ 180 := by
  unfold angleDeg
  have hpi := Real.pi_pos
  have h1 := Real.arccos_nonneg (dotAt a b c / (dist b a * dist b c))
  have h2 := Real.arccos_le_pi (dotAt a b c / (dist b a * dist b c))
  constructor
  · positivity
  · rw [div_le_iff₀ hpi]; linarith

lemma abs_dotAt_div_le_one {a b c : Pt} (hba : a ≠ b) (hbc : c ≠ b) :
    |dotAt a b c / (dist b a * dist b c)| ≤ 1 := by
  have h1 : 0 < dist b a := dist_pos.mpr (Ne.symm hba)
  have h2 : 0 < dist b c := dist_pos.mpr (Ne.symm hbc)
  have hden : 0 < dist b a * dist b c := mul_pos h1 h2
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  have hlag := lagrange_cross_dot a b c
  rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hlag
  have hsq : (dotAt a b c) ^ 2 ≤ (dist b a * dist b c) ^ 2 := by
    nlinarith [sq_nonneg (cross2 b a c)]
  exact abs_le_of_sq_le_sq hsq (le_of_lt hden)

lemma cosd_angleDeg {a b c : Pt} (hba : a ≠ b) (hbc : c ≠ b) :
    cosd (angleDeg a b c) = dotAt a b c / (dist b a * dist b c) := by
  unfold cosd deg angleDeg
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsimp : Real.arccos (dotAt a b c / (dist b a * dist b c)) * 180 / Real.pi * Real.pi / 180 =
      Real.arccos (dotAt a b c / (dist b a * dist b c)) := by
    field_simp [hpi]
  rw [hsimp]
  have habs := abs_dotAt_div_le_one hba hbc
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2

lemma law_of_cosines {a b c : Pt} (hba : a ≠ b) (hbc : c ≠ b) :
    distSq a c = distSq b a + distSq b c - 2 * dist b a * dist b c * cosd (angleDeg a b c) := by
  rw [cosd_angleDeg hba hbc]
  have h1 : dist b a ≠ 0 := ne_of_gt (dist_pos.mpr (Ne.symm hba))
  have h2 : dist b c ≠ 0 := ne_of_gt (dist_pos.mpr (Ne.symm hbc))
  have hdot := two_dotAt_eq a b c
  field_simp [h1, h2]
  linarith

lemma sind_angleDeg {a b c : Pt} (hba : a ≠ b) (hbc : c ≠ b) :
    sind (angleDeg a b c) = |cross2 b a c| / (dist b a * dist b c) := by
  have h1 : 0 < dist b a := dist_pos.mpr (Ne.symm hba)
  have h2 : 0 < dist b c := dist_pos.mpr (Ne.symm hbc)
  have hden : 0 < dist b a * dist b c := mul_pos h1 h2
  have hs_nonneg : 0 ≤ sind (angleDeg a b c) := by
    unfold sind deg
    have ⟨ha0, ha180⟩ := angleDeg_bounds a b c
    have hpi := Real.pi_pos
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith
  have hsq : (sind (angleDeg a b c)) ^ 2 = (|cross2 b a c| / (dist b a * dist b c)) ^ 2 := by
    have hpyth : (sind (angleDeg a b c)) ^ 2 + (cosd (angleDeg a b c)) ^ 2 = 1 := by
      unfold sind cosd; exact Real.sin_sq_add_cos_sq _
    rw [cosd_angleDeg hba hbc] at hpyth
    have hlag := lagrange_cross_dot a b c
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hlag
    have hden_ne : dist b a * dist b c ≠ 0 := ne_of_gt hden
    rw [div_pow, sq_abs]
    field_simp [hden_ne] at hpyth ⊢
    nlinarith
  have hnonneg2 : 0 ≤ |cross2 b a c| / (dist b a * dist b c) := by positivity
  nlinarith

lemma triArea_eq_half_mul_sind {a b c : Pt} (hba : a ≠ b) (hbc : c ≠ b) :
    2 * triArea a b c = dist b a * dist b c * sind (angleDeg a b c) := by
  rw [sind_angleDeg hba hbc]
  have h1 : dist b a ≠ 0 := ne_of_gt (dist_pos.mpr (Ne.symm hba))
  have h2 : dist b c ≠ 0 := ne_of_gt (dist_pos.mpr (Ne.symm hbc))
  have hcr : |cross2 a b c| = |cross2 b a c| := by
    have h : cross2 a b c = -cross2 b a c := by unfold cross2; ring
    rw [h, abs_neg]
  unfold triArea
  rw [hcr]
  field_simp [h1, h2]

/-- Circumradius `R = |ab||bc||ca| / (4 area(abc))` for a nondegenerate triangle. -/
noncomputable def circumradius (a b c : Pt) : ℝ :=
  dist a b * dist b c * dist c a / (4 * triArea a b c)

lemma law_of_sines {a b c : Pt} (harea : cross2 a b c ≠ 0) :
    dist a c = 2 * circumradius a b c * sind (angleDeg a b c) := by
  have hba : a ≠ b := by
    intro h; subst h; apply harea; unfold cross2; ring
  have hbc : c ≠ b := by
    intro h; subst h; apply harea; unfold cross2; ring
  have hA : 0 < triArea a b c := by
    unfold triArea; exact div_pos (abs_pos.mpr harea) (by norm_num)
  have htri := triArea_eq_half_mul_sind hba hbc
  unfold circumradius
  have hA_ne : triArea a b c ≠ 0 := ne_of_gt hA
  rw [dist_comm a b, dist_comm c a]
  field_simp [hA_ne]
  calc dist a c * 4 * triArea a b c
      = dist a c * 2 * (2 * triArea a b c) := by ring
    _ = dist a c * 2 * (dist b a * dist b c * sind (angleDeg a b c)) := by rw [htri]
    _ = dist a c * 2 * dist b a * dist b c * sind (angleDeg a b c) := by ring

lemma angleDeg_symm (a b c : Pt) : angleDeg a b c = angleDeg c b a := by
  unfold angleDeg
  have hdot : dotAt a b c = dotAt c b a := by unfold dotAt; ring
  rw [hdot, mul_comm (dist b a) (dist b c)]

lemma angleDeg_sum_eq_180 {a b c : Pt} (harea : cross2 a b c ≠ 0) :
    angleDeg b a c + angleDeg a b c + angleDeg a c b = 180 := by
  have hab : a ≠ b := by intro h; subst h; apply harea; unfold cross2; ring
  have hac : a ≠ c := by intro h; subst h; apply harea; unfold cross2; ring
  have hbc : b ≠ c := by intro h; subst h; apply harea; unfold cross2; ring
  have hdab : 0 < dist a b := dist_pos.mpr hab
  have hdac : 0 < dist a c := dist_pos.mpr hac
  have hdbc : 0 < dist b c := dist_pos.mpr hbc
  have hba_eq : dist b a = dist a b := dist_comm b a
  have hca_eq : dist c a = dist a c := dist_comm c a
  have hcb_eq : dist c b = dist b c := dist_comm c b
  set α := deg (angleDeg b a c)
  set β := deg (angleDeg a b c)
  set γ := deg (angleDeg a c b)
  have hpi := Real.pi_pos
  have hcr_pos : 0 < |cross2 a b c| := abs_pos.mpr harea
  have hcr_bac : |cross2 b a c| = |cross2 a b c| := by
    have : cross2 b a c = -cross2 a b c := by unfold cross2; ring
    rw [this, abs_neg]
  have hcr_cab : |cross2 c a b| = |cross2 a b c| := by
    have : cross2 c a b = cross2 a b c := by unfold cross2; ring
    rw [this]
  have hca : Real.cos α = dotAt b a c / (dist a b * dist a c) := by
    simpa [α, cosd] using cosd_angleDeg hab.symm hac.symm
  have hcb : Real.cos β = dotAt a b c / (dist a b * dist b c) := by
    simpa [β, cosd, hba_eq] using cosd_angleDeg hab hbc.symm
  have hcc : Real.cos γ = dotAt a c b / (dist a c * dist b c) := by
    simpa [γ, cosd, hca_eq, hcb_eq] using cosd_angleDeg hac hbc
  have hsa : Real.sin α = |cross2 a b c| / (dist a b * dist a c) := by
    simpa [α, sind] using sind_angleDeg hab.symm hac.symm
  have hsb : Real.sin β = |cross2 a b c| / (dist a b * dist b c) := by
    simpa [β, sind, hba_eq, hcr_bac] using sind_angleDeg hab hbc.symm
  have hsc : Real.sin γ = |cross2 a b c| / (dist a c * dist b c) := by
    simpa [γ, sind, hca_eq, hcb_eq, hcr_cab] using sind_angleDeg hac hbc
  have hsinγ_pos : 0 < Real.sin γ := by rw [hsc]; positivity
  -- Algebraic identities for cos(α+β) and sin(α+β)
  have hcos_id : dotAt b a c * dotAt a b c - (cross2 a b c) ^ 2 = -(distSq a b * dotAt a c b) := by
    unfold dotAt cross2 distSq; ring
  have hsin_id : dotAt a b c + dotAt b a c = distSq a b := by
    unfold dotAt distSq; ring
  have hcos_ab : Real.cos (α + β) = Real.cos (Real.pi - γ) := by
    rw [Real.cos_add, Real.cos_pi_sub, hca, hcb, hsa, hsb, hcc]
    have h1 : dist a b ≠ 0 := ne_of_gt hdab
    have h2 : dist a c ≠ 0 := ne_of_gt hdac
    have h3 : dist b c ≠ 0 := ne_of_gt hdbc
    have hsq := distSq_eq_dist_sq a b
    field_simp [h1, h2, h3]
    rw [sq_abs, ← hsq]
    linarith [hcos_id]
  have hsin_ab : Real.sin (α + β) = Real.sin γ := by
    rw [Real.sin_add, hca, hcb, hsa, hsb, hsc]
    have h1 : dist a b ≠ 0 := ne_of_gt hdab
    have h2 : dist a c ≠ 0 := ne_of_gt hdac
    have h3 : dist b c ≠ 0 := ne_of_gt hdbc
    have hsq := distSq_eq_dist_sq a b
    field_simp [h1, h2, h3]
    nlinarith [hsin_id, hsq]
  have hdeg_bounds : ∀ x, 0 ≤ x ∧ x ≤ 180 → 0 ≤ deg x ∧ deg x ≤ Real.pi := by
    intro x ⟨hx0, hx180⟩
    unfold deg
    exact ⟨by positivity, by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith⟩
  have ⟨hα0, hαπ⟩ := hdeg_bounds _ (angleDeg_bounds b a c)
  have ⟨hβ0, hβπ⟩ := hdeg_bounds _ (angleDeg_bounds a b c)
  have ⟨hγ0, hγπ⟩ := hdeg_bounds _ (angleDeg_bounds a c b)
  have hαβ_le_pi : α + β ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hle2 : α + β ≤ 2 * Real.pi := by linarith
    have hsin_nonpos : Real.sin (α + β) ≤ 0 := by
      have hsub : α + β - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have h0 : 0 ≤ Real.sin (α + β - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hsub.1 hsub.2
      rw [Real.sin_sub_pi] at h0
      linarith
    linarith
  have hαβ_eq : α + β = Real.pi - γ := by
    apply Real.injOn_cos
    · exact ⟨by linarith, hαβ_le_pi⟩
    · exact ⟨by linarith, by linarith⟩
    · exact hcos_ab
  have hsum_pi : α + β + γ = Real.pi := by linarith
  dsimp only [α, β, γ, deg] at hsum_pi
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have : (angleDeg b a c + angleDeg a b c + angleDeg a c b) * Real.pi / 180 = Real.pi := by
    linarith
  field_simp [hpi_ne] at this
  nlinarith

/-! ### Standard equilateral triangle and planar isometry -/

noncomputable def stdV0 (_s : ℝ) : Pt := mkPt 0 0
noncomputable def stdV1 (s : ℝ) : Pt := mkPt s 0
noncomputable def stdV2 (s : ℝ) : Pt := mkPt (s / 2) (s * Real.sqrt 3 / 2)

/-- The standard closed equilateral triangle of side `s` with vertices `(0,0)`, `(s,0)`, `(s/2, s√3/2)`. -/
def stdTri (s : ℝ) : Set Pt :=
  {p : Pt | 0 ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * p 0 ∧ p 1 ≤ Real.sqrt 3 * (s - p 0)}

lemma stdV0_mem_stdTri {s : ℝ} (hs : 0 ≤ s) : stdV0 s ∈ stdTri s := by
  refine ⟨by simp [stdV0], by simp [stdV0], ?_⟩
  simp only [stdV0, mkPt_zero, mkPt_one, sub_zero]
  positivity

lemma stdV1_mem_stdTri {s : ℝ} (hs : 0 ≤ s) : stdV1 s ∈ stdTri s := by
  refine ⟨by simp [stdV1], ?_, by simp [stdV1]⟩
  simp only [stdV1, mkPt_zero, mkPt_one]
  positivity

lemma stdV2_mem_stdTri {s : ℝ} (hs : 0 ≤ s) : stdV2 s ∈ stdTri s := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [stdV2, mkPt_one]; positivity
  · simp only [stdV2, mkPt_zero, mkPt_one]; linarith
  · simp only [stdV2, mkPt_zero, mkPt_one]; linarith

lemma convex_stdTri (s : ℝ) : Convex ℝ (stdTri s) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  have h0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := rfl
  have h1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; nlinarith
  · rw [h0, h1]; nlinarith
  · rw [h0, h1]; nlinarith

lemma stdTri_eq_convexHull {s : ℝ} (hs : 0 < s) :
    stdTri s = convexHull ℝ ({stdV0 s, stdV1 s, stdV2 s} : Set Pt) := by
  apply Set.Subset.antisymm
  · intro p ⟨hp1, hp2, hp3⟩
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    let c2 : ℝ := 2 * p 1 / (s * Real.sqrt 3)
    let c1 : ℝ := p 0 / s - p 1 / (s * Real.sqrt 3)
    let c0 : ℝ := 1 - c1 - c2
    have hc2 : 0 ≤ c2 := by positivity
    have hc1 : 0 ≤ c1 := by
      dsimp only [c1]
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) hs]
      nlinarith
    have hc0 : 0 ≤ c0 := by
      dsimp only [c0, c1, c2]
      have hsub : 1 - (p 0 / s - p 1 / (s * Real.sqrt 3)) - 2 * p 1 / (s * Real.sqrt 3) =
          (Real.sqrt 3 * (s - p 0) - p 1) / (s * Real.sqrt 3) := by
        field_simp [ne_of_gt hs, ne_of_gt hsq3]; ring
      rw [hsub]
      exact div_nonneg (by linarith) (by positivity)
    have hsum : c0 + c1 + c2 = 1 := by dsimp only [c0]; ring
    have hp_eq : p = c0 • stdV0 s + c1 • stdV1 s + c2 • stdV2 s := by
      apply pt_ext
      · change p 0 = c0 * 0 + c1 * s + c2 * (s / 2)
        dsimp only [c1, c2]
        field_simp [ne_of_gt hs, ne_of_gt hsq3]; ring
      · change p 1 = c0 * 0 + c1 * 0 + c2 * (s * Real.sqrt 3 / 2)
        dsimp only [c2]
        field_simp [ne_of_gt hs, ne_of_gt hsq3]; ring
    rw [hp_eq]
    have hcvx := convex_convexHull ℝ ({stdV0 s, stdV1 s, stdV2 s} : Set Pt)
    have hv0 : stdV0 s ∈ convexHull ℝ ({stdV0 s, stdV1 s, stdV2 s} : Set Pt) :=
      subset_convexHull _ _ (by simp)
    have hv1 : stdV1 s ∈ convexHull ℝ ({stdV0 s, stdV1 s, stdV2 s} : Set Pt) :=
      subset_convexHull _ _ (by simp)
    have hv2 : stdV2 s ∈ convexHull ℝ ({stdV0 s, stdV1 s, stdV2 s} : Set Pt) :=
      subset_convexHull _ _ (by simp)
    by_cases h01 : c0 + c1 = 0
    · have hc0' : c0 = 0 := by linarith
      have hc1' : c1 = 0 := by linarith
      have hc2' : c2 = 1 := by linarith
      simp [hc0', hc1', hc2', hv2]
    · have h01pos : 0 < c0 + c1 := lt_of_le_of_ne (by linarith) (Ne.symm h01)
      have h01mem : (c0 / (c0 + c1)) • stdV0 s + (c1 / (c0 + c1)) • stdV1 s ∈
          convexHull ℝ ({stdV0 s, stdV1 s, stdV2 s} : Set Pt) :=
        hcvx hv0 hv1 (by positivity) (by positivity) (by field_simp [h01])
      have hcomb := hcvx h01mem hv2 (le_of_lt h01pos) hc2 (by linarith)
      have heq : (c0 + c1) • ((c0 / (c0 + c1)) • stdV0 s + (c1 / (c0 + c1)) • stdV1 s) + c2 • stdV2 s =
          c0 • stdV0 s + c1 • stdV1 s + c2 • stdV2 s := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01, mul_div_cancel₀ _ h01]
      rwa [← heq]
  · apply convexHull_min _ (convex_stdTri s)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact stdV0_mem_stdTri (le_of_lt hs)
    · exact stdV1_mem_stdTri (le_of_lt hs)
    · exact stdV2_mem_stdTri (le_of_lt hs)

/-- Any two points in `stdTri s` (`s ≥ 0`) have distance at most `s`. -/
lemma stdTri_dist_le {s : ℝ} (hs : 0 ≤ s) {p q : Pt} (hp : p ∈ stdTri s) (hq : q ∈ stdTri s) :
    dist p q ≤ s := by
  have hsq : distSq p q ≤ s ^ 2 := by
    rcases hp with ⟨hp1, hp2, hp3⟩
    rcases hq with ⟨hq1, hq2, hq3⟩
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    -- Let dx = p 0 - q 0, dy = p 1 - q 1.
    -- Notice: |dy| ≤ max(p 1, q 1) ≤ √3 * s / 2, and from the 3 side inequalities:
    -- 0 ≤ p 1 ≤ √3 * p 0 and 0 ≤ q 1 ≤ √3 * (s - q 0) give:
    --   √3 * (p 0 - q 0) + (p 1 + q 1) ≤ √3 * s ...
    -- Even cleaner: 3 * (p 0 - q 0)^2 + 3 * (p 1 - q 1)^2 ≤ 3 * s^2!
    -- Check:
    --   Case 1: p 0 ≥ q 0. Then p 0 - q 0 ≤ s - (p 1 + q 1) / √3 (since √3 p 0 ≤ √3 s - p 1 and √3 q 0 ≥ q 1).
    --   And |p 1 - q 1| ≤ p 1 + q 1 (since p 1, q 1 ≥ 0), and p 1 + q 1 ≤ √3 * s.
    --   Wait: (s - t/√3)^2 + t^2 = s^2 - 2 s t/√3 + 4/3 t^2 ≤ s^2 iff t ≤ √3 s / 2!
    --   Wait: if p 1 = q 1 = √3 s / 2 then t = √3 s, while |p 1 - q 1| = 0!
    --   Better bound: |p 1 - q 1| ≤ max(p 1, q 1) ≤ min(p 1 + q 1, √3 s / 2)!
    --   Specifically:
    --     (a) 0 ≤ p 0 - q 0: √3 * (p 0 - q 0) + p 1 + q 1 ≤ √3 * s  (add hp3 and hq2!)
    --         Also |p 1 - q 1| ≤ max(p 1, q 1) ≤ p 1 + q 1.
    --         And wait: if p 1 ≥ q 1, then p 1 - q 1 ≤ p 1 ≤ √3 * (s - p 0) and p 1 ≤ √3 * p 0,
    --         and √3 * (p 0 - q 0) ≤ √3 * s - p 1 - q 1 ≤ √3 * s - (p 1 - q 1)!
    --         Check quadratic: let u = p 0 - q 0 ≥ 0, v = |p 1 - q 1| ≥ 0.
    --         We have: √3 * u + v ≤ √3 * s  AND  v ≤ √3 * s / 2  (since p 1, q 1 ∈ [0, √3 s / 2])!
    --         In the trapezoid {u ≥ 0, v ≥ 0, √3 u + v ≤ √3 s, v ≤ √3 s / 2},
    --         u^2 + v^2 ≤ (s - v/√3)^2 + v^2 = s^2 + (4/3) v (v - √3 s / 2) ≤ s^2!!
    have hpy : p 1 ≤ Real.sqrt 3 * s / 2 := by linarith
    have hqy : q 1 ≤ Real.sqrt 3 * s / 2 := by linarith
    have hv_le : |p 1 - q 1| ≤ Real.sqrt 3 * s / 2 := by
      rw [abs_le]; constructor <;> linarith
    have huv : Real.sqrt 3 * |p 0 - q 0| + |p 1 - q 1| ≤ Real.sqrt 3 * s := by
      rw [abs_le] at *
      by_cases hdx : 0 ≤ p 0 - q 0
      · rw [abs_of_nonneg hdx]
        by_cases hdy : 0 ≤ p 1 - q 1
        · rw [abs_of_nonneg hdy]; linarith
        · rw [abs_of_neg (lt_of_not_ge hdy)]; linarith
      · rw [abs_of_neg (lt_of_not_ge hdx)]
        by_cases hdy : 0 ≤ p 1 - q 1
        · rw [abs_of_nonneg hdy]; linarith
        · rw [abs_of_neg (lt_of_not_ge hdy)]; linarith
    set u := |p 0 - q 0|
    set v := |p 1 - q 1|
    have hu0 : 0 ≤ u := abs_nonneg _
    have hv0 : 0 ≤ v := abs_nonneg _
    have h3u : (Real.sqrt 3 * u) ^ 2 ≤ (Real.sqrt 3 * s - v) ^ 2 := by
      have h1 : 0 ≤ Real.sqrt 3 * u := by positivity
      nlinarith
    have h3 : 3 * (u ^ 2 + v ^ 2) ≤ 3 * s ^ 2 := by
      have h3u' : 3 * u ^ 2 ≤ 3 * s ^ 2 - 2 * Real.sqrt 3 * s * v + v ^ 2 := by
        nlinarith [h3u, hsq3]
      nlinarith [hv0, hv_le, hsq3]
    unfold distSq
    have hu2 : (p 0 - q 0) ^ 2 = u ^ 2 := (sq_abs _).symm
    have hv2 : (p 1 - q 1) ^ 2 = v ^ 2 := (sq_abs _).symm
    linarith
  rw [distSq_eq_dist_sq] at hsq
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- Explicit planar isometry mapping any equilateral triple `V` of side `s > 0` to `stdTri s`. -/
lemma exists_isometry_to_stdTri {V : Finset Pt} {s : ℝ} (hs : 0 < s)
    (hcard : V.card = 3)
    (hpair : (V : Set Pt).Pairwise (fun x y => dist x y = s)) :
    ∃ f : Pt → Pt,
      (∀ x y : Pt, dist (f x) (f y) = dist x y) ∧
      (∀ p ∈ convexHull ℝ (V : Set Pt), f p ∈ stdTri s) := by
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hda : dist a b = s := hpair (by simp) (by simp) hab
  have hdb : dist b c = s := hpair (by simp) (by simp) hbc
  have hdc : dist a c = s := hpair (by simp) (by simp) hac
  -- Orthonormal basis e1 = (b - a) / s, e2 = (-e1.y, e1.x) or its negative so (c - a) · e2 > 0
  let u0 : ℝ := (b 0 - a 0) / s
  let u1 : ℝ := (b 1 - a 1) / s
  have hu_norm : u0 ^ 2 + u1 ^ 2 = 1 := by
    have h := distSq_eq_dist_sq a b
    rw [hda] at h
    unfold distSq at h
    dsimp only [u0, u1]
    field_simp [ne_of_gt hs]
    linarith
  let cx : ℝ := (c 0 - a 0) * u0 + (c 1 - a 1) * u1
  let cy : ℝ := -(c 0 - a 0) * u1 + (c 1 - a 1) * u0
  have hcx : cx = s / 2 := by
    have h1 := distSq_eq_dist_sq a c; rw [hdc] at h1
    have h2 := distSq_eq_dist_sq b c; rw [hdb] at h2
    have h3 := distSq_eq_dist_sq a b; rw [hda] at h3
    unfold distSq at h1 h2 h3
    dsimp only [cx, u0, u1]
    field_simp [ne_of_gt hs]
    linarith
  have hcy_sq : cy ^ 2 = 3 * s ^ 2 / 4 := by
    have h1 := distSq_eq_dist_sq a c; rw [hdc] at h1
    unfold distSq at h1
    have hrot : cx ^ 2 + cy ^ 2 = ((c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2) * (u0 ^ 2 + u1 ^ 2) := by
      dsimp only [cx, cy]; ring
    rw [hu_norm, mul_one, hcx] at hrot
    nlinarith
  let sg : ℝ := if 0 ≤ cy then 1 else -1
  have hsg2 : sg ^ 2 = 1 := by dsimp only [sg]; split_ifs <;> norm_num
  have hsg_cy : sg * cy = s * Real.sqrt 3 / 2 := by
    have hpos : 0 ≤ sg * cy := by
      dsimp only [sg]; split_ifs with h <;> linarith
    have hsq : (sg * cy) ^ 2 = (s * Real.sqrt 3 / 2) ^ 2 := by
      calc (sg * cy) ^ 2 = sg ^ 2 * cy ^ 2 := by ring
        _ = 1 * (3 * s ^ 2 / 4) := by rw [hsg2, hcy_sq]
        _ = (s * Real.sqrt 3 / 2) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have hpos2 : 0 ≤ s * Real.sqrt 3 / 2 := by positivity
    nlinarith
  let f : Pt → Pt := fun p =>
    mkPt ((p 0 - a 0) * u0 + (p 1 - a 1) * u1)
         (sg * (-(p 0 - a 0) * u1 + (p 1 - a 1) * u0))
  refine ⟨f, ?_, ?_⟩
  · intro x y
    have hsq : distSq (f x) (f y) = distSq x y := by
      unfold distSq f
      simp only [mkPt_zero, mkPt_one]
      have hcalc :
          (((x 0 - a 0) * u0 + (x 1 - a 1) * u1) - ((y 0 - a 0) * u0 + (y 1 - a 1) * u1)) ^ 2 +
          (sg * (-(x 0 - a 0) * u1 + (x 1 - a 1) * u0) -
            sg * (-(y 0 - a 0) * u1 + (y 1 - a 1) * u0)) ^ 2 =
          ((x 0 - y 0) * u0 + (x 1 - y 1) * u1) ^ 2 +
          sg ^ 2 * (-(x 0 - y 0) * u1 + (x 1 - y 1) * u0) ^ 2 := by ring
      rw [hcalc, hsg2, one_mul]
      have hnorm : ((x 0 - y 0) * u0 + (x 1 - y 1) * u1) ^ 2 +
          (-(x 0 - y 0) * u1 + (x 1 - y 1) * u0) ^ 2 =
          ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * (u0 ^ 2 + u1 ^ 2) := by ring
      rw [hnorm, hu_norm, mul_one]
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hsq
    nlinarith [dist_nonneg (x := f x) (y := f y), dist_nonneg (x := x) (y := y)]
  · -- Show f maps {a, b, c} to {stdV0 s, stdV1 s, stdV2 s} and preserves affine combinations
    have hfa : f a = stdV0 s := by
      apply pt_ext <;> simp [f, stdV0]
    have hfb : f b = stdV1 s := by
      apply pt_ext
      · simp only [f, stdV1, mkPt_zero]
        dsimp only [u0, u1]
        have h := distSq_eq_dist_sq a b; rw [hda] at h; unfold distSq at h
        field_simp [ne_of_gt hs]; linarith
      · simp only [f, stdV1, mkPt_one]
        dsimp only [u0, u1]; ring
    have hfc : f c = stdV2 s := by
      apply pt_ext
      · simp only [f, stdV2, mkPt_zero]; exact hcx
      · simp only [f, stdV2, mkPt_one]; exact hsg_cy
    -- Preimage of stdTri s under f is convex and contains {a, b, c}
    have hconv_pre : Convex ℝ (f ⁻¹' stdTri s) := by
      intro x hx y hy t1 t2 ht1 ht2 ht12
      have haff : f (t1 • x + t2 • y) = t1 • f x + t2 • f y := by
        apply pt_ext
        · change ((t1 * x 0 + t2 * y 0) - a 0) * u0 + ((t1 * x 1 + t2 * y 1) - a 1) * u1 =
              t1 * ((x 0 - a 0) * u0 + (x 1 - a 1) * u1) +
              t2 * ((y 0 - a 0) * u0 + (y 1 - a 1) * u1)
          have ha0 : a 0 = (t1 + t2) * a 0 := by rw [ht12, one_mul]
          have ha1 : a 1 = (t1 + t2) * a 1 := by rw [ht12, one_mul]
          calc ((t1 * x 0 + t2 * y 0) - a 0) * u0 + ((t1 * x 1 + t2 * y 1) - a 1) * u1
              = ((t1 * x 0 + t2 * y 0) - (t1 + t2) * a 0) * u0 +
                ((t1 * x 1 + t2 * y 1) - (t1 + t2) * a 1) * u1 := by rw [← ha0, ← ha1]
            _ = t1 * ((x 0 - a 0) * u0 + (x 1 - a 1) * u1) +
                t2 * ((y 0 - a 0) * u0 + (y 1 - a 1) * u1) := by ring
        · change sg * (-((t1 * x 0 + t2 * y 0) - a 0) * u1 + ((t1 * x 1 + t2 * y 1) - a 1) * u0) =
              t1 * (sg * (-(x 0 - a 0) * u1 + (x 1 - a 1) * u0)) +
              t2 * (sg * (-(y 0 - a 0) * u1 + (y 1 - a 1) * u0))
          have ha0 : a 0 = (t1 + t2) * a 0 := by rw [ht12, one_mul]
          have ha1 : a 1 = (t1 + t2) * a 1 := by rw [ht12, one_mul]
          calc sg * (-((t1 * x 0 + t2 * y 0) - a 0) * u1 + ((t1 * x 1 + t2 * y 1) - a 1) * u0)
              = sg * (-((t1 * x 0 + t2 * y 0) - (t1 + t2) * a 0) * u1 +
                ((t1 * x 1 + t2 * y 1) - (t1 + t2) * a 1) * u0) := by rw [← ha0, ← ha1]
            _ = t1 * (sg * (-(x 0 - a 0) * u1 + (x 1 - a 1) * u0)) +
                t2 * (sg * (-(y 0 - a 0) * u1 + (y 1 - a 1) * u0)) := by ring
      change f (t1 • x + t2 • y) ∈ stdTri s
      rw [haff]
      exact convex_stdTri s hx hy ht1 ht2 ht12
    have hsub : convexHull ℝ (({a, b, c} : Finset Pt) : Set Pt) ⊆ f ⁻¹' stdTri s := by
      apply convexHull_min _ hconv_pre
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      change f x ∈ stdTri s
      rcases hx with rfl | rfl | rfl
      · rw [hfa]; exact stdV0_mem_stdTri (le_of_lt hs)
      · rw [hfb]; exact stdV1_mem_stdTri (le_of_lt hs)
      · rw [hfc]; exact stdV2_mem_stdTri (le_of_lt hs)
    exact fun p hp => hsub hp

/-! ### Base cases k = 2 and k = 3 of the Erdős–Oler conjecture -/

/-- Diameter bound: any equilateral triangle containing 2 unit-separated points has `s ≥ 1`. -/
lemma side_ge_one_of_two_pts {P : Finset Pt} {s : ℝ}
    (hcard : 2 ≤ P.card)
    (hsep : (P : Set Pt).Pairwise (fun x y => 1 ≤ dist x y))
    (hV : ∃ V : Finset Pt, V.card = 3 ∧ (V : Set Pt).Pairwise (fun x y => dist x y = s) ∧
      (P : Set Pt) ⊆ convexHull ℝ (V : Set Pt)) : 1 ≤ s := by
  rcases hV with ⟨V, hVcard, hVpair, hPsub⟩
  have h1lt : 1 < P.card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨x, hx, y, hy, hxy⟩
  have hdist : 1 ≤ dist x y := hsep hx hy hxy
  by_cases hs : s ≤ 0
  · -- If s ≤ 0, pairwise dist = s implies s = 0 and all points of V coincide, contradicting V.card = 3
    rcases Finset.card_eq_three.mp hVcard with ⟨a, b, c, hab, _, _, rfl⟩
    have h0 : dist a b = s := hVpair (by simp) (by simp) hab
    have hpos : 0 < dist a b := dist_pos.mpr hab
    linarith
  · push Not at hs
    rcases exists_isometry_to_stdTri hs hVcard hVpair with ⟨f, hf_iso, hf_tri⟩
    have hfx : f x ∈ stdTri s := hf_tri x (hPsub hx)
    have hfy : f y ∈ stdTri s := hf_tri y (hPsub hy)
    have hle : dist (f x) (f y) ≤ s := stdTri_dist_le (le_of_lt hs) hfx hfy
    rw [hf_iso] at hle
    linarith

/-- Base case `k = 3`: 5 unit-separated points in `stdTri s` force `2 ≤ s`. -/
lemma stdTri_five_pts_side_ge_two {P : Finset Pt} {s : ℝ} (hs : 0 < s)
    (hcard : P.card = 5)
    (hsep : (P : Set Pt).Pairwise (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri s) : 2 ≤ s := by
  by_contra hlt
  push Not at hlt
  -- Partition stdTri s into 4 subtriangles of diameter s / 2 < 1:
  --   T0 (top):    y ≥ √3 s / 4
  --   T1 (left):   y ≤ √3 s / 4 ∧ y ≤ √3 (s/2 - x)
  --   T2 (right):  y ≤ √3 s / 4 ∧ y ≤ √3 (x - s/2)
  --   T3 (middle): y ≤ √3 s / 4 ∧ y ≥ √3 (s/2 - x) ∧ y ≥ √3 (x - s/2)
  let bucket : Pt → Fin 4 := fun p =>
    if Real.sqrt 3 * s / 4 ≤ p 1 then 0
    else if p 1 ≤ Real.sqrt 3 * (s / 2 - p 0) then 1
    else if p 1 ≤ Real.sqrt 3 * (p 0 - s / 2) then 2
    else 3
  -- Each bucket has diameter ≤ s / 2 < 1, so bucket is injective on P
  have hinj : Set.InjOn bucket (P : Set Pt) := by
    intro p hp q hq heq
    by_contra hne
    have hdist1 : 1 ≤ dist p q := hsep hp hq hne
    have hpt := hsub hp
    have hqt := hsub hq
    have hdiam : dist p q ≤ s / 2 := by
      have htrans : ∀ (dx dy : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
          mkPt (p 0 - dx) (sgn * (p 1 - dy)) ∈ stdTri (s / 2) →
          mkPt (q 0 - dx) (sgn * (q 1 - dy)) ∈ stdTri (s / 2) →
          dist p q ≤ s / 2 := by
        intro dx dy sgn hsgn hp' hq'
        have hle := stdTri_dist_le (by linarith : 0 ≤ s / 2) hp' hq'
        have hd_eq : dist (mkPt (p 0 - dx) (sgn * (p 1 - dy))) (mkPt (q 0 - dx) (sgn * (q 1 - dy))) =
            dist p q := by
          have hsq : distSq (mkPt (p 0 - dx) (sgn * (p 1 - dy)))
              (mkPt (q 0 - dx) (sgn * (q 1 - dy))) = distSq p q := by
            unfold distSq; simp only [mkPt_zero, mkPt_one]
            rcases hsgn with rfl | rfl <;> ring
          rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hsq
          nlinarith [dist_nonneg (x := p) (y := q),
            dist_nonneg (x := mkPt (p 0 - dx) (sgn * (p 1 - dy)))
              (y := mkPt (q 0 - dx) (sgn * (q 1 - dy)))]
        linarith
      rcases hpt with ⟨hp1, hp2, hp3⟩
      rcases hqt with ⟨hq1, hq2, hq3⟩
      dsimp only [bucket] at heq
      split_ifs at heq <;> try contradiction
      · -- Both in T0 (top): shift by (s/4, √3 s / 4)
        exact htrans (s / 4) (Real.sqrt 3 * s / 4) 1 (Or.inl rfl)
          ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
          ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
      · -- Both in T1 (bottom-left): shift by (0, 0)
        exact htrans 0 0 1 (Or.inl rfl)
          ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
          ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
      · -- Both in T2 (bottom-right): shift by (s/2, 0)
        exact htrans (s / 2) 0 1 (Or.inl rfl)
          ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
          ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
      · -- Both in T3 (middle inverted): reflect vertically around y = √3 s / 4, shift x by s/4
        push Not at *
        exact htrans (s / 4) (Real.sqrt 3 * s / 4) (-1) (Or.inr rfl)
          ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
          ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
    linarith
  have hle4 : P.card ≤ (Finset.univ : Finset (Fin 4)).card :=
    Finset.card_le_card_of_injOn bucket (fun _ _ => Finset.mem_univ _) hinj
  simp only [Finset.card_univ, Fintype.card_fin] at hle4
  omega

/-! ### Davis's Corner-Occupation Move (Theorem 2.3) -/

/-- Moving a nearest point (or arbitrary non-corner if vacant) to `v0 = (0, 0)` of `stdTri s`. -/
private lemma corner_move_v0 {P : Finset Pt} {s : ℝ} (hs : 1 ≤ s)
    (hcard3 : 3 ≤ P.card)
    (hsep : (P : Set Pt).Pairwise (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri s) :
    ∃ P' : Finset Pt, P'.card = P.card ∧
      (P' : Set Pt).Pairwise (fun x y => 1 ≤ dist x y) ∧
      (P' : Set Pt) ⊆ stdTri s ∧
      stdV0 s ∈ P' ∧
      (stdV1 s ∈ P → stdV1 s ∈ P') ∧
      (stdV2 s ∈ P → stdV2 s ∈ P') := by
  by_cases hv0 : stdV0 s ∈ P
  · exact ⟨P, rfl, hsep, hsub, hv0, id, id⟩
  by_cases hnear : ∃ p ∈ P, dist (stdV0 s) p < 1
  · have hne : P.Nonempty := by rcases hnear with ⟨p, hp, _⟩; exact ⟨p, hp⟩
    obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image P (fun p => dist (stdV0 s) p) hne
    have hOA_lt : dist (stdV0 s) A < 1 := by
      rcases hnear with ⟨p, hp, hp1⟩
      exact lt_of_le_of_lt (hA_min p hp) hp1
    have hA_ne_v1 : A ≠ stdV1 s := by
      intro h; subst h
      have hd : dist (stdV0 s) (stdV1 s) = s := by
        have hsq : distSq (stdV0 s) (stdV1 s) = s ^ 2 := by
          unfold distSq stdV0 stdV1; simp
        rw [distSq_eq_dist_sq] at hsq
        nlinarith [dist_nonneg (x := stdV0 s) (y := stdV1 s)]
      linarith
    have hA_ne_v2 : A ≠ stdV2 s := by
      intro h; subst h
      have hd : dist (stdV0 s) (stdV2 s) = s := by
        have hsq : distSq (stdV0 s) (stdV2 s) = s ^ 2 := by
          unfold distSq stdV0 stdV2; simp
          have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith
        rw [distSq_eq_dist_sq] at hsq
        nlinarith [dist_nonneg (x := stdV0 s) (y := stdV2 s)]
      linarith
    have hOB_ge : ∀ B ∈ P, B ≠ A → 1 ≤ dist (stdV0 s) B := by
      intro B hB hBA
      have hOA_le_OB : dist (stdV0 s) A ≤ dist (stdV0 s) B := hA_min B hB
      have hAB_ge : 1 ≤ distSq A B := distSq_ge_one_iff.mp (hsep hA_mem hB (Ne.symm hBA))
      rcases hsub hA_mem with ⟨hAy0, hAyx, _⟩
      rcases hsub hB with ⟨hBy0, hByx, _⟩
      have hAx0 : 0 ≤ A 0 := by
        have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith
      have hBx0 : 0 ≤ B 0 := by
        have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith
      have hdot_ge : dist (stdV0 s) A * dist (stdV0 s) B ≤ 2 * (A 0 * B 0 + A 1 * B 1) := by
        have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hcross_le : (A 0 * B 1 - A 1 * B 0) ^ 2 ≤ 3 * (A 0 * B 0 + A 1 * B 1) ^ 2 := by
          have h1 : A 0 * B 1 ≤ Real.sqrt 3 * (A 0 * B 0) := by nlinarith
          have h2 : A 1 * B 0 ≤ Real.sqrt 3 * (A 0 * B 0) := by nlinarith
          have h3 : 0 ≤ A 0 * B 1 := by nlinarith
          have h4 : 0 ≤ A 1 * B 0 := by nlinarith
          have h5 : 0 ≤ A 1 * B 1 := by nlinarith
          have habs1 : -(Real.sqrt 3 * (A 0 * B 0 + A 1 * B 1)) ≤ A 0 * B 1 - A 1 * B 0 := by
            nlinarith
          have habs2 : A 0 * B 1 - A 1 * B 0 ≤ Real.sqrt 3 * (A 0 * B 0 + A 1 * B 1) := by
            nlinarith
          have hsq' : (A 0 * B 1 - A 1 * B 0) ^ 2 ≤ (Real.sqrt 3 * (A 0 * B 0 + A 1 * B 1)) ^ 2 := by
            nlinarith
          rw [mul_pow, hsq3] at hsq'
          exact hsq'
        have h4 : (dist (stdV0 s) A * dist (stdV0 s) B) ^ 2 ≤ (2 * (A 0 * B 0 + A 1 * B 1)) ^ 2 := by
          have hA2 : (dist (stdV0 s) A) ^ 2 = A 0 ^ 2 + A 1 ^ 2 := by
            rw [← distSq_eq_dist_sq]; unfold distSq stdV0; simp
          have hB2 : (dist (stdV0 s) B) ^ 2 = B 0 ^ 2 + B 1 ^ 2 := by
            rw [← distSq_eq_dist_sq]; unfold distSq stdV0; simp
          rw [mul_pow, hA2, hB2]
          nlinarith [hcross_le]
        have hdot0 : 0 ≤ A 0 * B 0 + A 1 * B 1 := add_nonneg
          (mul_nonneg hAx0 hBx0) (mul_nonneg hAy0 hBy0)
        nlinarith [dist_nonneg (x := stdV0 s) (y := A), dist_nonneg (x := stdV0 s) (y := B)]
      have hAB_le_OB : distSq A B ≤ distSq (stdV0 s) B := by
        have hAB_exp : distSq A B = distSq (stdV0 s) A + distSq (stdV0 s) B -
            2 * (A 0 * B 0 + A 1 * B 1) := by
          unfold distSq stdV0; simp; ring
        simp only [distSq_eq_dist_sq] at hAB_exp ⊢
        nlinarith [dist_nonneg (x := stdV0 s) (y := A), dist_nonneg (x := stdV0 s) (y := B)]
      exact distSq_ge_one_iff.mpr (le_trans hAB_ge hAB_le_OB)
    let P' := insert (stdV0 s) (P.erase A)
    refine ⟨P', ?_, ?_, ?_, Finset.mem_insert_self _ _, ?_, ?_⟩
    · have hnot : stdV0 s ∉ P.erase A := fun h => hv0 (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hA_mem]
      have hpos : 1 ≤ P.card := Finset.card_pos.mpr hne
      omega
    · intro x hx y hy hxy
      simp only [P', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | ⟨hxP, hxA⟩
      · rcases hy with rfl | ⟨hyP, hyA⟩
        · exact absurd rfl hxy
        · exact hOB_ge y hyP hyA
      · rcases hy with rfl | ⟨hyP, hyA⟩
        · rw [dist_comm]; exact hOB_ge x hxP hxA
        · exact hsep hxP hyP hxy
    · intro x hx
      simp only [P', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx
      rcases hx with rfl | ⟨hxP, _⟩
      · exact stdV0_mem_stdTri (by linarith)
      · exact hsub hxP
    · intro hv1
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hA_ne_v1.symm, hv1⟩)
    · intro hv2
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hA_ne_v2.symm, hv2⟩)
  · -- No point of P is within < 1 of stdV0 s; pick any A ∈ P \ {stdV1 s, stdV2 s}
    push Not at hnear
    have hrem : (P \ ({stdV1 s, stdV2 s} : Finset Pt)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub2 : P ⊆ ({stdV1 s, stdV2 s} : Finset Pt) := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle2 : P.card ≤ 2 := le_trans (Finset.card_le_card hsub2) (Finset.card_le_two)
      omega
    rcases hrem with ⟨A, hA_sdiff⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hA_sdiff
    rcases hA_sdiff with ⟨hA_mem, hA_ne_v1, hA_ne_v2⟩
    let P' := insert (stdV0 s) (P.erase A)
    refine ⟨P', ?_, ?_, ?_, Finset.mem_insert_self _ _, ?_, ?_⟩
    · have hnot : stdV0 s ∉ P.erase A := fun h => hv0 (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hA_mem]
      omega
    · intro x hx y hy hxy
      simp only [P', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | ⟨hxP, _⟩
      · rcases hy with rfl | ⟨hyP, _⟩
        · exact absurd rfl hxy
        · exact hnear y hyP
      · rcases hy with rfl | ⟨hyP, _⟩
        · rw [dist_comm]; exact hnear x hxP
        · exact hsep hxP hyP hxy
    · intro x hx
      simp only [P', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx
      rcases hx with rfl | ⟨hxP, _⟩
      · exact stdV0_mem_stdTri (by linarith)
      · exact hsub hxP
    · intro hv1
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hA_ne_v1, hv1⟩)
    · intro hv2
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hA_ne_v2, hv2⟩)

/-- 120-degree counter-clockwise rotation of `stdTri s` sending `v0 ↦ v1 ↦ v2 ↦ v0`. -/
noncomputable def rot120 (s : ℝ) (p : Pt) : Pt :=
  mkPt (s - p 0 / 2 - Real.sqrt 3 / 2 * p 1) (Real.sqrt 3 / 2 * p 0 - p 1 / 2)

lemma rot120_v0 (s : ℝ) : rot120 s (stdV0 s) = stdV1 s := by
  apply pt_ext <;> simp [rot120, stdV0, stdV1]

lemma rot120_v1 (s : ℝ) : rot120 s (stdV1 s) = stdV2 s := by
  apply pt_ext <;> simp [rot120, stdV1, stdV2] <;> ring

lemma rot120_v2 (s : ℝ) : rot120 s (stdV2 s) = stdV0 s := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply pt_ext
  · simp only [rot120, stdV2, stdV0, mkPt_zero, mkPt_one]
    ring_nf; rw [hsq3]; ring
  · simp only [rot120, stdV2, stdV0, mkPt_zero, mkPt_one]
    ring

lemma rot120_cube (s : ℝ) (p : Pt) : rot120 s (rot120 s (rot120 s p)) = p := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcb3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  apply pt_ext <;> (simp only [rot120, mkPt_zero, mkPt_one]; ring_nf; rw [hcb3, hsq3]; ring)

lemma rot120_dist (s : ℝ) (p q : Pt) : dist (rot120 s p) (rot120 s q) = dist p q := by
  have hsq : distSq (rot120 s p) (rot120 s q) = distSq p q := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold distSq rot120; simp only [mkPt_zero, mkPt_one]
    ring_nf; rw [hsq3]; ring
  rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hsq
  nlinarith [dist_nonneg (x := rot120 s p) (y := rot120 s q), dist_nonneg (x := p) (y := q)]

lemma rot120_inj (s : ℝ) : Function.Injective (rot120 s) := by
  intro p q h
  have := congrArg (fun x => rot120 s (rot120 s x)) h
  simpa [rot120_cube] using this

lemma rot120_mem_stdTri {s : ℝ} {p : Pt} (hp : p ∈ stdTri s) : rot120 s p ∈ stdTri s := by
  rcases hp with ⟨h1, h2, h3⟩
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rot120, mkPt_zero, mkPt_one] <;> nlinarith

private lemma image_rot120_props {s : ℝ} {P : Finset Pt}
    (hsep : (P : Set Pt).Pairwise (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri s) :
    (P.image (rot120 s)).card = P.card ∧
    ((P.image (rot120 s) : Finset Pt) : Set Pt).Pairwise (fun x y => 1 ≤ dist x y) ∧
    ((P.image (rot120 s) : Finset Pt) : Set Pt) ⊆ stdTri s := by
  refine ⟨Finset.card_image_of_injective P (rot120_inj s), ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    rw [rot120_dist]
    exact hsep ha hb (fun h => hxy (congrArg (rot120 s) h))
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact rot120_mem_stdTri (hsub ha)

/-- Theorem 2.3 (Davis): Any unit-separated set `P` of `≥ 3` points in `stdTri s` (`s ≥ 1`)
can be replaced by one of the same cardinality containing all three vertices of `stdTri s`. -/
theorem corners_occupied {P : Finset Pt} {s : ℝ} (hs : 1 ≤ s)
    (hcard3 : 3 ≤ P.card)
    (hsep : (P : Set Pt).Pairwise (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri s) :
    ∃ P' : Finset Pt, P'.card = P.card ∧
      (P' : Set Pt).Pairwise (fun x y => 1 ≤ dist x y) ∧
      (P' : Set Pt) ⊆ stdTri s ∧
      stdV0 s ∈ P' ∧ stdV1 s ∈ P' ∧ stdV2 s ∈ P' := by
  -- Step 1: occupy v0
  obtain ⟨P1, hc1, hs1, hsub1, h1v0, _, _⟩ := corner_move_v0 hs hcard3 hsep hsub
  -- Step 2: rotate once (v0 -> v1), occupy v0 (getting v0, v1), rotate twice back (getting v2, v0)
  have ⟨hr1c, hr1s, hr1sub⟩ := image_rot120_props hs1 hsub1
  obtain ⟨Q2, hc2, hs2, hsub2, h2v0, h2v1, _⟩ :=
    corner_move_v0 hs (by omega) hr1s hr1sub
  have hv1_R1 : stdV1 s ∈ P1.image (rot120 s) :=
    Finset.mem_image.mpr ⟨stdV0 s, h1v0, rot120_v0 s⟩
  have hQ2_v1 : stdV1 s ∈ Q2 := h2v1 hv1_R1
  -- Step 3: rotate Q2 once (v0 -> v1, v1 -> v2), occupy v0 (getting v0, v1, v2)!
  have ⟨hr2c, hr2s, hr2sub⟩ := image_rot120_props hs2 hsub2
  obtain ⟨Q3, hc3, hs3, hsub3, h3v0, h3v1, h3v2⟩ :=
    corner_move_v0 hs (by omega) hr2s hr2sub
  have hv1_R2 : stdV1 s ∈ Q2.image (rot120 s) :=
    Finset.mem_image.mpr ⟨stdV0 s, h2v0, rot120_v0 s⟩
  have hv2_R2 : stdV2 s ∈ Q2.image (rot120 s) :=
    Finset.mem_image.mpr ⟨stdV1 s, hQ2_v1, rot120_v1 s⟩
  exact ⟨Q3, by omega, hs3, hsub3, h3v0, h3v1 hv1_R2, h3v2 hv2_R2⟩

end Conjectures.ArxivProblems.TriangularMinusOneAux
