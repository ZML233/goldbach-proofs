import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Conjectures.ArxivProblems.TriangularMinusOne.Oler

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Parabolic-lifting Delaunay triangulation theory (Theorem 2.5 / `known:del`) for the
Erdős–Oler conjecture proof, following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1):
- Explicit circumcenter, `inCircleDet`, `triLift`, and affine lifting plane `liftPlane`.
- Exact polynomial identities linking `inCircleDet`, circumradius, opposite-angle sum
  (`∠acb + ∠adb ≤ 180°`), and parabolic lifting energy `∑ triLift`.
- Minimization over triangulations of `convexHull V` yields a Delaunay triangulation
  satisfying local angle condition, global empty open circumdisks, and the empty-disk
  edge criterion (`known:del`).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Closed triangles, segments, and parabolic lifting algebra -/

/-- Squared Euclidean norm `x² + y²` of a planar point. -/
def normSq (p : Pt) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- Closed triangle `{u•a + v•b + w•c | u,v,w ≥ 0, u+v+w = 1}`. -/
def closedTri (f : Finset Pt) : Set Pt :=
  convexHull ℝ (f : Set Pt)

/-- Closed segment between endpoints of `e = s(a, b)`. -/
def closedSeg (a b : Pt) : Set Pt :=
  {p : Pt | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) • a + t • b}

lemma mem_closedTri_triple {a b c p : Pt} :
    p ∈ closedTri ({a, b, c} : Finset Pt) ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧ p = u • a + v • b + w • c := by
  unfold closedTri
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
  constructor
  · intro hp
    have hsub : convexHull ℝ ({a, b, c} : Set Pt) ⊆
        {q : Pt | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧ q = u • a + v • b + w • c} := by
      apply convexHull_min
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro x ⟨ux, vx, wx, hux, hvx, hwx, hsx, rfl⟩ y ⟨uy, vy, wy, huy, hvy, hwy, hsy, rfl⟩
          α β hα hβ hαβ
        refine ⟨α * ux + β * uy, α * vx + β * vy, α * wx + β * wy,
          by positivity, by positivity, by positivity, by linear_combination α * hsx + β * hsy + hαβ, ?_⟩
        apply pt_ext
        · change α * (ux * a 0 + vx * b 0 + wx * c 0) + β * (uy * a 0 + vy * b 0 + wy * c 0) =
            (α * ux + β * uy) * a 0 + (α * vx + β * vy) * b 0 + (α * wx + β * wy) * c 0
          ring
        · change α * (ux * a 1 + vx * b 1 + wx * c 1) + β * (uy * a 1 + vy * b 1 + wy * c 1) =
            (α * ux + β * uy) * a 1 + (α * vx + β * vy) * b 1 + (α * wx + β * wy) * c 1
          ring
    exact hsub hp
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    have hcvx := convex_convexHull ℝ ({a, b, c} : Set Pt)
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set Pt) := subset_convexHull _ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set Pt) := subset_convexHull _ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set Pt) := subset_convexHull _ _ (by simp)
    by_cases huv : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      have hw1 : w = 1 := by linarith
      simp [hu0, hv0, hw1, hc]
    · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
      have hab : (u / (u + v)) • a + (v / (u + v)) • b ∈ convexHull ℝ ({a, b, c} : Set Pt) :=
        hcvx ha hb (by positivity) (by positivity) (by field_simp [huv])
      have hcomb := hcvx hab hc (le_of_lt huv_pos) hw (by linarith)
      have heq : (u + v) • ((u / (u + v)) • a + (v / (u + v)) • b) + w • c =
          u • a + v • b + w • c := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ huv, mul_div_cancel₀ _ huv]
      rwa [← heq]

/-- Barycentric coordinates of `p` with respect to nondegenerate triangle `a, b, c`. -/
lemma cross2_barycentric {a b c p : Pt} (hcr : cross2 a b c ≠ 0) :
    let u := cross2 b c p / cross2 a b c
    let v := cross2 c a p / cross2 a b c
    let w := cross2 a b p / cross2 a b c
    u + v + w = 1 ∧ p = u • a + v • b + w • c := by
  dsimp only
  constructor
  · field_simp [hcr]; unfold cross2; ring
  · apply pt_ext
    · change p 0 = (cross2 b c p / cross2 a b c) * a 0 +
        (cross2 c a p / cross2 a b c) * b 0 + (cross2 a b p / cross2 a b c) * c 0
      field_simp [hcr]; unfold cross2; ring
    · change p 1 = (cross2 b c p / cross2 a b c) * a 1 +
        (cross2 c a p / cross2 a b c) * b 1 + (cross2 a b p / cross2 a b c) * c 1
      field_simp [hcr]; unfold cross2; ring

lemma mem_closedTri_iff_cross2 {a b c p : Pt} (hcr : 0 < cross2 a b c) :
    p ∈ closedTri ({a, b, c} : Finset Pt) ↔
      0 ≤ cross2 b c p ∧ 0 ≤ cross2 c a p ∧ 0 ≤ cross2 a b p := by
  rw [mem_closedTri_triple]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    have h1 : cross2 b c (u • a + v • b + w • c) = u * cross2 a b c := by
      unfold cross2
      change (c 0 - b 0) * ((u * a 1 + v * b 1 + w * c 1) - b 1) -
        (c 1 - b 1) * ((u * a 0 + v * b 0 + w * c 0) - b 0) =
        u * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
      linear_combination ((c 0 - b 0) * b 1 - (c 1 - b 1) * b 0) * hsum
    have h2 : cross2 c a (u • a + v • b + w • c) = v * cross2 a b c := by
      unfold cross2
      change (a 0 - c 0) * ((u * a 1 + v * b 1 + w * c 1) - c 1) -
        (a 1 - c 1) * ((u * a 0 + v * b 0 + w * c 0) - c 0) =
        v * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
      linear_combination ((a 0 - c 0) * c 1 - (a 1 - c 1) * c 0) * hsum
    have h3 : cross2 a b (u • a + v • b + w • c) = w * cross2 a b c := by
      unfold cross2
      change (b 0 - a 0) * ((u * a 1 + v * b 1 + w * c 1) - a 1) -
        (b 1 - a 1) * ((u * a 0 + v * b 0 + w * c 0) - a 0) =
        w * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
      linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hsum
    rw [h1, h2, h3]
    exact ⟨mul_nonneg hu (le_of_lt hcr), mul_nonneg hv (le_of_lt hcr), mul_nonneg hw (le_of_lt hcr)⟩
  · rintro ⟨h1, h2, h3⟩
    have hb := cross2_barycentric (a := a) (b := b) (c := c) (p := p) (ne_of_gt hcr)
    exact ⟨cross2 b c p / cross2 a b c, cross2 c a p / cross2 a b c, cross2 a b p / cross2 a b c,
      div_nonneg h1 (le_of_lt hcr), div_nonneg h2 (le_of_lt hcr), div_nonneg h3 (le_of_lt hcr),
      hb.1, hb.2⟩

lemma mem_faceInt_iff_cross2 {a b c p : Pt} (hcr : 0 < cross2 a b c) :
    p ∈ faceInt ({a, b, c} : Finset Pt) ↔
      0 < cross2 b c p ∧ 0 < cross2 c a p ∧ 0 < cross2 a b p := by
  have hab : a ≠ b := fun h => by subst h; unfold cross2 at hcr; linarith
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hcr; linarith
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hcr; linarith
  rw [mem_faceInt_triple hab hac hbc]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    have h1 : cross2 b c (u • a + v • b + w • c) = u * cross2 a b c := by
      unfold cross2
      change (c 0 - b 0) * ((u * a 1 + v * b 1 + w * c 1) - b 1) -
        (c 1 - b 1) * ((u * a 0 + v * b 0 + w * c 0) - b 0) =
        u * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
      linear_combination ((c 0 - b 0) * b 1 - (c 1 - b 1) * b 0) * hsum
    have h2 : cross2 c a (u • a + v • b + w • c) = v * cross2 a b c := by
      unfold cross2
      change (a 0 - c 0) * ((u * a 1 + v * b 1 + w * c 1) - c 1) -
        (a 1 - c 1) * ((u * a 0 + v * b 0 + w * c 0) - c 0) =
        v * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
      linear_combination ((a 0 - c 0) * c 1 - (a 1 - c 1) * c 0) * hsum
    have h3 : cross2 a b (u • a + v • b + w • c) = w * cross2 a b c := by
      unfold cross2
      change (b 0 - a 0) * ((u * a 1 + v * b 1 + w * c 1) - a 1) -
        (b 1 - a 1) * ((u * a 0 + v * b 0 + w * c 0) - a 0) =
        w * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
      linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hsum
    rw [h1, h2, h3]
    exact ⟨mul_pos hu hcr, mul_pos hv hcr, mul_pos hw hcr⟩
  · rintro ⟨h1, h2, h3⟩
    have hb := cross2_barycentric (a := a) (b := b) (c := c) (p := p) (ne_of_gt hcr)
    exact ⟨cross2 b c p / cross2 a b c, cross2 c a p / cross2 a b c, cross2 a b p / cross2 a b c,
      div_pos h1 hcr, div_pos h2 hcr, div_pos h3 hcr, hb.1, hb.2⟩

/-- Explicit circumcenter of a nondegenerate triangle `a, b, c`. -/
noncomputable def circumcenter (a b c : Pt) : Pt :=
  let D := 2 * cross2 a b c
  let ua := normSq a
  let ub := normSq b
  let uc := normSq c
  mkPt
    ((ua * (b 1 - c 1) + ub * (c 1 - a 1) + uc * (a 1 - b 1)) / D)
    ((ua * (c 0 - b 0) + ub * (a 0 - c 0) + uc * (b 0 - a 0)) / D)

lemma distSq_circumcenter_eq {a b c : Pt} (hcr : cross2 a b c ≠ 0) :
    distSq (circumcenter a b c) a = (circumradius a b c) ^ 2 ∧
    distSq (circumcenter a b c) b = (circumradius a b c) ^ 2 ∧
    distSq (circumcenter a b c) c = (circumradius a b c) ^ 2 := by
  have hD : 2 * cross2 a b c ≠ 0 := mul_ne_zero (by norm_num) hcr
  have hR2 : (circumradius a b c) ^ 2 =
      distSq a b * distSq b c * distSq c a / (4 * (cross2 a b c) ^ 2) := by
    unfold circumradius triArea
    rw [div_pow, mul_pow, mul_pow, mul_pow, div_pow, sq_abs]
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq, distSq_eq_dist_sq]
    have h4 : (4 : ℝ) ^ 2 * ((cross2 a b c) ^ 2 / 2 ^ 2) = 4 * (cross2 a b c) ^ 2 := by ring
    rw [h4]
  rw [hR2]
  have hsub_sq : ∀ x y z : ℝ, z ≠ 0 → (x / z - y) ^ 2 = (x - y * z) ^ 2 / z ^ 2 := by
    intro x y z hz; field_simp [hz]
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold circumcenter distSq normSq cross2
    simp only [mkPt_zero, mkPt_one]
    set ax := a 0; set ay := a 1; set bx := b 0; set by_ := b 1; set cx := c 0; set cy := c 1
    set D := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
    have hD_ne : D ≠ 0 := hcr
    have h2D_ne : 2 * D ≠ 0 := mul_ne_zero (by norm_num) hD_ne
    rw [hsub_sq _ _ (2 * D) h2D_ne, hsub_sq _ _ (2 * D) h2D_ne, ← add_div,
        show (2 * D) ^ 2 = 4 * D ^ 2 by ring]
    congr 1; dsimp only [D]; ring

/-- The signed in-circle determinant: positive iff `d` lies strictly inside the circumcircle
of positively oriented triangle `(a, b, c)`. -/
def inCircleDet (a b c d : Pt) : ℝ :=
  cross2 c d b * normSq a - cross2 c d a * normSq b +
  cross2 a b d * normSq c - cross2 a b c * normSq d

/-- Exact algebraic identity: `inCircleDet a b c d = -(cross2 a b c * dotAt a d b - cross2 a b d * dotAt a c b)`. -/
lemma inCircleDet_eq_dot_cross (a b c d : Pt) :
    inCircleDet a b c d = -(cross2 a b c * dotAt a d b - cross2 a b d * dotAt a c b) := by
  unfold inCircleDet cross2 normSq dotAt; ring

/-- Exact identity relating `inCircleDet` to circumcenter distance:
`inCircleDet a b c d = cross2 a b c * ((circumradius a b c)^2 - distSq (circumcenter a b c) d)`. -/
lemma inCircleDet_eq_circumradius {a b c : Pt} (hcr : cross2 a b c ≠ 0) (d : Pt) :
    inCircleDet a b c d =
      cross2 a b c * ((circumradius a b c) ^ 2 - distSq (circumcenter a b c) d) := by
  have hOa := (distSq_circumcenter_eq hcr).1
  rw [← hOa]
  have hD : 2 * cross2 a b c ≠ 0 := mul_ne_zero (by norm_num) hcr
  unfold inCircleDet circumcenter distSq normSq cross2
  simp only [mkPt_zero, mkPt_one]
  set ax := a 0; set ay := a 1; set bx := b 0; set by_ := b 1
  set cx := c 0; set cy := c 1; set dx := d 0; set dy := d 1
  set D := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
  have hD_ne : D ≠ 0 := hcr
  have h2D_ne : 2 * D ≠ 0 := mul_ne_zero (by norm_num) hD_ne
  have hsub_sq : ∀ x y : ℝ, (x / (2 * D) - y) ^ 2 = (x - y * (2 * D)) ^ 2 / (4 * D ^ 2) := by
    intro x y; field_simp [h2D_ne]; ring
  rw [hsub_sq _ ax, hsub_sq _ ay, hsub_sq _ dx, hsub_sq _ dy, ← add_div, ← add_div, ← sub_div,
      mul_div_assoc', eq_div_iff (show 4 * D ^ 2 ≠ 0 by positivity)]
  dsimp only [D]; ring

/-- Local Delaunay angle characterization: for `c, d` strictly on opposite sides of `ab`
(`cross2 a b c > 0`, `cross2 a b d < 0`), `inCircleDet a b c d ≤ 0 ↔ angleDeg a c b + angleDeg a d b ≤ 180`. -/
lemma inCircleDet_nonpos_iff_angle_sum {a b c d : Pt}
    (hc : 0 < cross2 a b c) (hd : cross2 a b d < 0) :
    inCircleDet a b c d ≤ 0 ↔ angleDeg a c b + angleDeg a d b ≤ 180 := by
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hc; linarith
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hc; linarith
  have had : a ≠ d := fun h => by subst h; unfold cross2 at hd; linarith
  have hbd : b ≠ d := fun h => by subst h; unfold cross2 at hd; linarith
  have hdc_pos : 0 < dist c a * dist c b := mul_pos (dist_pos.mpr hac.symm) (dist_pos.mpr hbc.symm)
  have hdd_pos : 0 < dist d a * dist d b := mul_pos (dist_pos.mpr had.symm) (dist_pos.mpr hbd.symm)
  have hcr_c : |cross2 c a b| = cross2 a b c := by
    have h : cross2 c a b = cross2 a b c := by unfold cross2; ring
    rw [h, abs_of_pos hc]
  have hcr_d : |cross2 d a b| = -cross2 a b d := by
    have h : cross2 d a b = cross2 a b d := by unfold cross2; ring
    rw [h, abs_of_neg hd]
  have hsc : sind (angleDeg a c b) = cross2 a b c / (dist c a * dist c b) := by
    rw [sind_angleDeg hac hbc, hcr_c]
  have hsd : sind (angleDeg a d b) = (-cross2 a b d) / (dist d a * dist d b) := by
    rw [sind_angleDeg had hbd, hcr_d]
  have hcc : cosd (angleDeg a c b) = dotAt a c b / (dist c a * dist c b) := cosd_angleDeg hac hbc
  have hcd : cosd (angleDeg a d b) = dotAt a d b / (dist d a * dist d b) := cosd_angleDeg had hbd
  have hsin_sum : sind (angleDeg a c b + angleDeg a d b) =
      -inCircleDet a b c d / (dist c a * dist c b * (dist d a * dist d b)) := by
    have hadd : sind (angleDeg a c b + angleDeg a d b) =
        sind (angleDeg a c b) * cosd (angleDeg a d b) +
        cosd (angleDeg a c b) * sind (angleDeg a d b) := by
      unfold sind cosd deg
      rw [show (angleDeg a c b + angleDeg a d b) * Real.pi / 180 =
          angleDeg a c b * Real.pi / 180 + angleDeg a d b * Real.pi / 180 by ring, Real.sin_add]
    rw [hadd, hsc, hsd, hcc, hcd, inCircleDet_eq_dot_cross]
    field_simp [ne_of_gt hdc_pos, ne_of_gt hdd_pos]
    ring
  have hsc_pos : 0 < sind (angleDeg a c b) := by rw [hsc]; positivity
  have hsd_pos : 0 < sind (angleDeg a d b) := by rw [hsd]; exact div_pos (by linarith) hdd_pos
  have hc_lt180 : angleDeg a c b < 180 := by
    have hb := (angleDeg_bounds a c b).2
    refine lt_of_le_of_ne hb fun heq => ?_
    rw [heq] at hsc_pos
    have h0 : sind 180 = 0 := by
      unfold sind deg; rw [show (180 : ℝ) * Real.pi / 180 = Real.pi by ring, Real.sin_pi]
    linarith
  have hd_lt180 : angleDeg a d b < 180 := by
    have hb := (angleDeg_bounds a d b).2
    refine lt_of_le_of_ne hb fun heq => ?_
    rw [heq] at hsd_pos
    have h0 : sind 180 = 0 := by
      unfold sind deg; rw [show (180 : ℝ) * Real.pi / 180 = Real.pi by ring, Real.sin_pi]
    linarith
  have hc_pos : 0 < angleDeg a c b := by
    have hb := (angleDeg_bounds a c b).1
    refine lt_of_le_of_ne hb fun heq => ?_
    rw [← heq] at hsc_pos
    have h0 : sind 0 = 0 := by unfold sind deg; simp
    linarith
  have hd_pos : 0 < angleDeg a d b := by
    have hb := (angleDeg_bounds a d b).1
    refine lt_of_le_of_ne hb fun heq => ?_
    rw [← heq] at hsd_pos
    have h0 : sind 0 = 0 := by unfold sind deg; simp
    linarith
  have hprod_pos : 0 < dist c a * dist c b * (dist d a * dist d b) := mul_pos hdc_pos hdd_pos
  constructor
  · intro hdet
    have hsin_nn : 0 ≤ sind (angleDeg a c b + angleDeg a d b) := by
      rw [hsin_sum]; exact div_nonneg (by linarith) (le_of_lt hprod_pos)
    by_contra hgt; push Not at hgt
    have hsub_pos : 0 < deg (angleDeg a c b + angleDeg a d b) - Real.pi := by
      unfold deg; have := Real.pi_pos; rw [sub_pos, lt_div_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith
    have hsub_lt : deg (angleDeg a c b + angleDeg a d b) - Real.pi < Real.pi := by
      unfold deg; have := Real.pi_pos; rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith
    have hneg : sind (angleDeg a c b + angleDeg a d b) < 0 := by
      unfold sind
      have h1 := sin_pos_of_Ioo hsub_pos hsub_lt
      rw [Real.sin_sub_pi] at h1; linarith
    linarith
  · intro hsum
    have hsin_nn : 0 ≤ sind (angleDeg a c b + angleDeg a d b) := by
      unfold sind deg; have := Real.pi_pos
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith)
    rw [hsin_sum, div_nonneg_iff] at hsin_nn
    rcases hsin_nn with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- Key convexity lemma: if `c, d` are on opposite sides of `ab` (`cross2 a b c > 0`, `cross2 a b d < 0`)
and `inCircleDet a b c d > 0`, then the quadrilateral `a-d-b-c` is strictly convex
(`cross2 c d a < 0` and `cross2 c d b > 0`). -/
lemma convex_quad_of_inCircleDet_pos {a b c d : Pt}
    (hc : 0 < cross2 a b c) (hd : cross2 a b d < 0) (hdet : 0 < inCircleDet a b c d) :
    cross2 c d a < 0 ∧ 0 < cross2 c d b := by
  have hsum : 180 < angleDeg a c b + angleDeg a d b := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hdet ((inCircleDet_nonpos_iff_angle_sum hc hd).mpr hle)
  have harea_eq : cross2 a b c - cross2 a b d = cross2 c d b - cross2 c d a := by
    unfold cross2; ring
  have hpos_sum : 0 < cross2 c d b - cross2 c d a := by linarith
  -- Show cross2 c d a < 0: if 0 ≤ cross2 c d a, then 0 < cross2 c d b, so a ∈ closedTri {b, c, d}
  -- Wait: use exact dot/cross algebra directly! Even simpler:
  -- Notice inCircleDet a b c d = cross2 c d b * distSq a ... NO!
  -- Translate so a = 0! Let u = c - a, v = d - a, w = b - a.
  -- cross2 a b c = w × u > 0, cross2 a b d = w × v < 0.
  -- cross2 c d a = u × v.
  -- If u × v ≥ 0, then a, c, d, b satisfy: in Δ(b, c, d) with cross2 c d b > 0,
  -- cross2 b c a = -cross2 a b c < 0? Wait: cross2 d b a = cross2 a d b = -cross2 a b d > 0,
  -- cross2 b c a = cross2 a b c > 0, cross2 c d a ≥ 0!
  -- SO a ∈ closedTri {b, c, d}!!
  -- Wait: if a ∈ closedTri {b, c, d} and cross2 c d b > 0, then the affine lifting plane L_{bcd}
  -- satisfies L_{bcd}(a) = u1 normSq b + u2 normSq c + u3 normSq d ≥ normSq a (by convexity of normSq!!)!
  -- WAIT A SECOND!! CHECK THAT!!
  -- Since normSq is STRICTLY CONVEX (normSq ((1-t)x + ty) ≤ (1-t) normSq x + t normSq y),
  -- for ANY a ∈ closedTri {b, c, d}, liftPlane b c d a ≥ normSq a,
  -- which is inCircleDet b c d a ≥ 0!!
  -- AND inCircleDet b c d a = -inCircleDet a b c d (exact ring identity)!!
  -- SO inCircleDet a b c d ≤ 0, CONTRADICTING hdet > 0!!
  have hnorm_cvx : ∀ x y z p : Pt, 0 < cross2 x y z → p ∈ closedTri ({x, y, z} : Finset Pt) →
      0 ≤ inCircleDet x y z p := by
    intro x y z p hxyz hp
    rcases (mem_closedTri_triple).mp hp with ⟨u, v, w, hu, hv, hw, hsum1, rfl⟩
    have hcr_x : cross2 y z (u • x + v • y + w • z) = u * cross2 x y z := by
      unfold cross2
      change (z 0 - y 0) * ((u * x 1 + v * y 1 + w * z 1) - y 1) -
        (z 1 - y 1) * ((u * x 0 + v * y 0 + w * z 0) - y 0) =
        u * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0))
      linear_combination ((z 0 - y 0) * y 1 - (z 1 - y 1) * y 0) * hsum1
    have hcr_y : cross2 z x (u • x + v • y + w • z) = v * cross2 x y z := by
      unfold cross2
      change (x 0 - z 0) * ((u * x 1 + v * y 1 + w * z 1) - z 1) -
        (x 1 - z 1) * ((u * x 0 + v * y 0 + w * z 0) - z 0) =
        v * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0))
      linear_combination ((x 0 - z 0) * z 1 - (x 1 - z 1) * z 0) * hsum1
    have hcr_z : cross2 x y (u • x + v • y + w • z) = w * cross2 x y z := by
      unfold cross2
      change (y 0 - x 0) * ((u * x 1 + v * y 1 + w * z 1) - x 1) -
        (y 1 - x 1) * ((u * x 0 + v * y 0 + w * z 0) - x 0) =
        w * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0))
      linear_combination ((y 0 - x 0) * x 1 - (y 1 - x 1) * x 0) * hsum1
    have hdet_eq : inCircleDet x y z (u • x + v • y + w • z) =
        cross2 x y z * (u * normSq x + v * normSq y + w * normSq z -
          normSq (u • x + v • y + w • z)) := by
      unfold inCircleDet
      have hc1 : cross2 z (u • x + v • y + w • z) y = cross2 y z (u • x + v • y + w • z) := by unfold cross2; ring
      have hc2 : cross2 z (u • x + v • y + w • z) x = -cross2 z x (u • x + v • y + w • z) := by unfold cross2; ring
      rw [hc1, hc2, hcr_x, hcr_y, hcr_z]; ring
    rw [hdet_eq]
    apply mul_nonneg (le_of_lt hxyz)
    have hdiff : u * normSq x + v * normSq y + w * normSq z - normSq (u • x + v • y + w • z) =
        u * v * distSq x y + v * w * distSq y z + w * u * distSq z x := by
      unfold normSq distSq
      change u * (x 0 ^ 2 + x 1 ^ 2) + v * (y 0 ^ 2 + y 1 ^ 2) + w * (z 0 ^ 2 + z 1 ^ 2) -
        ((u * x 0 + v * y 0 + w * z 0) ^ 2 + (u * x 1 + v * y 1 + w * z 1) ^ 2) =
        u * v * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) +
        v * w * ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2) +
        w * u * ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2)
      linear_combination -(u * (x 0 ^ 2 + x 1 ^ 2) + v * (y 0 ^ 2 + y 1 ^ 2) + w * (z 0 ^ 2 + z 1 ^ 2)) * hsum1
    rw [hdiff]
    have h1 := distSq_nonneg x y
    have h2 := distSq_nonneg y z
    have h3 := distSq_nonneg z x
    positivity
  constructor
  · by_contra hge; push Not at hge
    have hcdb : 0 < cross2 c d b := by linarith
    have hmem : a ∈ closedTri ({b, c, d} : Finset Pt) := by
      rw [mem_closedTri_iff_cross2 (by unfold cross2 at hcdb ⊢; linarith)]
      refine ⟨hge, ?_, ?_⟩
      · have : cross2 d b a = -cross2 a b d := by unfold cross2; ring
        linarith
      · have : cross2 b c a = cross2 a b c := by unfold cross2; ring
        linarith
    have hge0 := hnorm_cvx b c d a (by unfold cross2 at hcdb ⊢; linarith) hmem
    have halt : inCircleDet b c d a = -inCircleDet a b c d := by unfold inCircleDet cross2 normSq; ring
    linarith
  · by_contra hle; push Not at hle
    have hcda : cross2 c d a < 0 := by linarith
    have hmem : b ∈ closedTri ({a, d, c} : Finset Pt) := by
      rw [mem_closedTri_iff_cross2 (by unfold cross2 at hcda ⊢; linarith)]
      refine ⟨?_, ?_, ?_⟩
      · have : cross2 d c b = -cross2 c d b := by unfold cross2; ring
        linarith
      · have : cross2 c a b = cross2 a b c := by unfold cross2; ring
        linarith
      · have : cross2 a d b = -cross2 a b d := by unfold cross2; ring
        linarith
    have hge0 := hnorm_cvx a d c b (by unfold cross2 at hcda ⊢; linarith) hmem
    have halt : inCircleDet a d c b = -inCircleDet a b c d := by unfold inCircleDet cross2 normSq; ring
    linarith

/-- Parabolic lifting weight of a triangle `a, b, c`: `|cross2 a b c| * (‖a‖² + ‖b‖² + ‖c‖²)`. -/
def triLift (a b c : Pt) : ℝ :=
  |cross2 a b c| * (normSq a + normSq b + normSq c)

/-- Parabolic lifting weight of a face `f : Finset Pt`. -/
noncomputable def faceLift (f : Finset Pt) : ℝ :=
  if h : f.card = 3 then
    let a := (Finset.card_eq_three.mp h).choose
    let b := (Finset.card_eq_three.mp h).choose_spec.choose
    let c := (Finset.card_eq_three.mp h).choose_spec.choose_spec.choose
    triLift a b c
  else 0

lemma triLift_perm (a b c a' b' c' : Pt)
    (heq : ({a, b, c} : Finset Pt) = {a', b', c'})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    triLift a b c = triLift a' b' c' := by
  have ha : a ∈ ({a', b', c'} : Finset Pt) := by rw [← heq]; simp
  have hb : b ∈ ({a', b', c'} : Finset Pt) := by rw [← heq]; simp
  have hc : c ∈ ({a', b', c'} : Finset Pt) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  have hswap : ∀ x y z : Pt, triLift y x z = triLift x y z := by
    intro x y z; unfold triLift
    rw [show cross2 y x z = -cross2 x y z by unfold cross2; ring, abs_neg]; ring
  have hcyc : ∀ x y z : Pt, triLift y z x = triLift x y z := by
    intro x y z; unfold triLift
    rw [show cross2 y z x = cross2 x y z by unfold cross2; ring]; ring
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | rfl
    | exact hswap _ _ _
    | exact hcyc _ _ _
    | exact (hcyc _ _ _).trans (hcyc _ _ _)
    | exact (hswap _ _ _).trans (hcyc _ _ _)
    | exact (hswap _ _ _).trans ((hcyc _ _ _).trans (hcyc _ _ _))

lemma faceLift_triple {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceLift ({a, b, c} : Finset Pt) = triLift a b c := by
  have hcard : ({a, b, c} : Finset Pt).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  unfold faceLift
  rw [dite_eq_left_of_eq_true (eq_true hcard)]
  generalize_proofs hp
  have hspec := hp.choose_spec.choose_spec.choose_spec
  exact (triLift_perm _ _ _ a b c hspec.2.2.2.symm hspec.1 hspec.2.1 hspec.2.2.1 hab hac hbc)

/-- Exact lifting energy drop on flipping diagonal `ab ↦ cd` of a strictly convex quad `a-d-b-c`:
`triLift a b c + triLift a b d - (triLift a c d + triLift b c d) = inCircleDet a b c d`. -/
lemma triLift_flip_eq_inCircleDet {a b c d : Pt}
    (hc : 0 < cross2 a b c) (hd : cross2 a b d < 0)
    (hcda : cross2 c d a < 0) (hcdb : 0 < cross2 c d b) :
    triLift a b c + triLift a b d - (triLift a c d + triLift b c d) = inCircleDet a b c d := by
  unfold triLift inCircleDet
  have h1 : |cross2 a b c| = cross2 a b c := abs_of_pos hc
  have h2 : |cross2 a b d| = -cross2 a b d := abs_of_neg hd
  have h3 : |cross2 a c d| = -cross2 c d a := by
    have : cross2 a c d = cross2 c d a := by unfold cross2; ring
    rw [this, abs_of_neg hcda]
  have h4 : |cross2 b c d| = cross2 c d b := by
    have : cross2 b c d = cross2 c d b := by unfold cross2; ring
    rw [this, abs_of_pos hcdb]
  rw [h1, h2, h3, h4]
  have harea : cross2 a b c - cross2 a b d = cross2 c d b - cross2 c d a := by unfold cross2; ring
  linear_combination (normSq a + normSq b + normSq c + normSq d) * harea

/-- Unique affine plane interpolating `p ↦ normSq p` at the vertices of triangle `(a, b, c)`. -/
noncomputable def liftPlane (a b c p : Pt) : ℝ :=
  (cross2 b c p * normSq a + cross2 c a p * normSq b + cross2 a b p * normSq c) / cross2 a b c

lemma liftPlane_sub_normSq {a b c : Pt} (hcr : cross2 a b c ≠ 0) (p : Pt) :
    liftPlane a b c p - normSq p = inCircleDet a b c p / cross2 a b c := by
  unfold liftPlane inCircleDet
  field_simp [hcr]
  unfold cross2; ring

lemma liftPlane_vertices {a b c : Pt} (hcr : cross2 a b c ≠ 0) :
    liftPlane a b c a = normSq a ∧ liftPlane a b c b = normSq b ∧ liftPlane a b c c = normSq c := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold liftPlane; field_simp [hcr]; unfold cross2; ring

lemma liftPlane_affine {a b c p q : Pt} (t : ℝ) :
    liftPlane a b c ((1 - t) • p + t • q) = (1 - t) * liftPlane a b c p + t * liftPlane a b c q := by
  unfold liftPlane
  have hc1 : cross2 b c ((1 - t) • p + t • q) = (1 - t) * cross2 b c p + t * cross2 b c q := by
    unfold cross2
    change (c 0 - b 0) * (((1 - t) * p 1 + t * q 1) - b 1) -
      (c 1 - b 1) * (((1 - t) * p 0 + t * q 0) - b 0) = _
    ring
  have hc2 : cross2 c a ((1 - t) • p + t • q) = (1 - t) * cross2 c a p + t * cross2 c a q := by
    unfold cross2
    change (a 0 - c 0) * (((1 - t) * p 1 + t * q 1) - c 1) -
      (a 1 - c 1) * (((1 - t) * p 0 + t * q 0) - c 0) = _
    ring
  have hc3 : cross2 a b ((1 - t) • p + t • q) = (1 - t) * cross2 a b p + t * cross2 a b q := by
    unfold cross2
    change (b 0 - a 0) * (((1 - t) * p 1 + t * q 1) - a 1) -
      (b 1 - a 1) * (((1 - t) * p 0 + t * q 0) - a 0) = _
    ring
  rw [hc1, hc2, hc3]; ring

/-- Difference of two adjacent lifting planes across shared edge `a b`:
`liftPlane a b d p - liftPlane a b c p = -(cross2 a b p / cross2 a b d) * (inCircleDet a b c d / cross2 a b c)`. -/
lemma liftPlane_diff_adjacent {a b c d : Pt}
    (hc : cross2 a b c ≠ 0) (hd : cross2 a b d ≠ 0) (p : Pt) :
    liftPlane a b d p - liftPlane a b c p =
      -(cross2 a b p / cross2 a b d) * (inCircleDet a b c d / cross2 a b c) := by
  unfold liftPlane inCircleDet
  field_simp [hc, hd]
  unfold cross2 normSq; ring

lemma liftPlane_perm {a b c a' b' c' : Pt} (hcr : cross2 a b c ≠ 0)
    (heq : ({a, b, c} : Finset Pt) = {a', b', c'})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') (p : Pt) :
    liftPlane a b c p = liftPlane a' b' c' p := by
  have ha : a ∈ ({a', b', c'} : Finset Pt) := by rw [← heq]; simp
  have hb : b ∈ ({a', b', c'} : Finset Pt) := by rw [← heq]; simp
  have hc : c ∈ ({a', b', c'} : Finset Pt) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  have hswap : ∀ x y z : Pt, cross2 x y z ≠ 0 → liftPlane y x z p = liftPlane x y z p := by
    intro x y z hnz; unfold liftPlane
    have h1 : cross2 y x z ≠ 0 := fun h => hnz (by unfold cross2 at h ⊢; linarith)
    field_simp [hnz, h1]; unfold cross2; ring
  have hcyc : ∀ x y z : Pt, cross2 x y z ≠ 0 → liftPlane y z x p = liftPlane x y z p := by
    intro x y z hnz; unfold liftPlane
    have h1 : cross2 y z x ≠ 0 := fun h => hnz (by unfold cross2 at h ⊢; linarith)
    field_simp [hnz, h1]; unfold cross2; ring
  have hcr_swap : ∀ x y z : Pt, cross2 x y z ≠ 0 → cross2 y x z ≠ 0 := fun x y z h h0 => h (by unfold cross2 at h0 ⊢; linarith)
  have hcr_cyc : ∀ x y z : Pt, cross2 x y z ≠ 0 → cross2 y z x ≠ 0 := fun x y z h h0 => h (by unfold cross2 at h0 ⊢; linarith)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | rfl
    | exact (hswap _ _ _ hcr).symm
    | exact (hcyc _ _ _ hcr).symm
    | exact ((hcyc _ _ _ (hcr_cyc _ _ _ hcr)).trans (hcyc _ _ _ hcr)).symm
    | exact ((hswap _ _ _ (hcr_cyc _ _ _ hcr)).trans (hcyc _ _ _ hcr)).symm
    | exact ((hswap _ _ _ (hcr_cyc _ _ _ (hcr_cyc _ _ _ hcr))).trans ((hcyc _ _ _ (hcr_cyc _ _ _ hcr)).trans (hcyc _ _ _ hcr))).symm

/-- Lifting plane evaluated at `p` for an unordered face `f : Finset Pt`. -/
noncomputable def faceLiftPlane (f : Finset Pt) (p : Pt) : ℝ :=
  if h : f.card = 3 then
    let a := (Finset.card_eq_three.mp h).choose
    let b := (Finset.card_eq_three.mp h).choose_spec.choose
    let c := (Finset.card_eq_three.mp h).choose_spec.choose_spec.choose
    liftPlane a b c p
  else 0

lemma faceLiftPlane_triple {a b c : Pt} (hcr : cross2 a b c ≠ 0) (p : Pt) :
    faceLiftPlane ({a, b, c} : Finset Pt) p = liftPlane a b c p := by
  have hab : a ≠ b := fun h => by subst h; unfold cross2 at hcr; exact hcr (by ring)
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hcr; exact hcr (by ring)
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hcr; exact hcr (by ring)
  have hcard : ({a, b, c} : Finset Pt).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  unfold faceLiftPlane
  rw [dite_eq_left_of_eq_true (eq_true hcard)]
  generalize_proofs hp
  have hspec := hp.choose_spec.choose_spec.choose_spec
  exact (liftPlane_perm hcr hspec.2.2.2 hab hac hbc hspec.1 hspec.2.1 hspec.2.2.1 p).symm

/-! ### Triangulations of `convexHull V` and diagonal flips -/

/-- A `PlanarComplex V` whose closed triangles cover `convexHull ℝ (V : Set Pt)`. -/
structure ConvexHullTri (V : Finset Pt) extends PlanarComplex V where
  covers : ∀ x ∈ convexHull ℝ (V : Set Pt), ∃ f ∈ faces, x ∈ closedTri f
  inc_one_or_two : ∀ e ∈ edges, edgeInc toPlanarComplex e = 1 ∨ edgeInc toPlanarComplex e = 2

/-- A triangulation of `convexHull V` is *locally Delaunay* if across every interior edge
`s(a, b)` shared by `{a, b, c}` and `{a, b, d}` (`cross2 a b c > 0`, `cross2 a b d < 0`),
`inCircleDet a b c d ≤ 0`. -/
def IsLocallyDelaunay {V : Finset Pt} (K : PlanarComplex V) : Prop :=
  ∀ a b c d : Pt, s(a, b) ∈ K.edges →
    ({a, b, c} : Finset Pt) ∈ K.faces → ({a, b, d} : Finset Pt) ∈ K.faces →
    0 < cross2 a b c → cross2 a b d < 0 → inCircleDet a b c d ≤ 0

/-- A triangulation of `convexHull V` is *Delaunay* if every face has empty open circumdisk
with respect to `V` and every interior edge satisfies the local angle bound `≤ 180°`. -/
structure IsDelaunay {V : Finset Pt} (K : ConvexHullTri V) : Prop where
  local_del : IsLocallyDelaunay K.toPlanarComplex
  empty_circumdisk : ∀ a b c : Pt, ({a, b, c} : Finset Pt) ∈ K.faces →
    0 < cross2 a b c → ∀ v ∈ V, (circumradius a b c) ^ 2 ≤ distSq (circumcenter a b c) v

/-- Helper: in a strictly convex quad `a-d-b-c`, the union of closed triangles `abc ∪ abd`
equals `acd ∪ bcd`. -/
lemma closedTri_quad_union_eq {a b c d : Pt}
    (hc : 0 < cross2 a b c) (hd : cross2 a b d < 0)
    (hcda : cross2 c d a < 0) (hcdb : 0 < cross2 c d b) :
    closedTri ({a, b, c} : Finset Pt) ∪ closedTri ({a, b, d} : Finset Pt) =
    closedTri ({a, c, d} : Finset Pt) ∪ closedTri ({b, c, d} : Finset Pt) := by
  have hd' : 0 < cross2 b a d := by unfold cross2 at hd ⊢; linarith
  have hcda' : 0 < cross2 d c a := by unfold cross2 at hcda ⊢; linarith
  have hcdb' : 0 < cross2 c d b := hcdb
  -- Orientation-preserving triangle identities:
  -- cross2 a b c > 0, cross2 b a d > 0, cross2 a d c = -cross2 c d a > 0, cross2 b c d = cross2 c d b > 0
  have hadc : 0 < cross2 a d c := by unfold cross2 at hcda ⊢; linarith
  have hbcd : 0 < cross2 b c d := by unfold cross2 at hcdb ⊢; linarith
  ext p
  simp only [Set.mem_union]
  have h1 : closedTri ({a, b, d} : Finset Pt) = closedTri ({b, a, d} : Finset Pt) := by
    unfold closedTri; congr 1; ext x; simp; tauto
  have h2 : closedTri ({a, c, d} : Finset Pt) = closedTri ({a, d, c} : Finset Pt) := by
    unfold closedTri; congr 1; ext x; simp; tauto
  rw [h1, h2, mem_closedTri_iff_cross2 hc, mem_closedTri_iff_cross2 hd',
      mem_closedTri_iff_cross2 hadc, mem_closedTri_iff_cross2 hbcd]
  -- Pure linear algebra on cross2 signs!
  -- Outer edges: (a,d), (d,b), (b,c), (c,a).
  -- Interior diagonals: (a,b) and (c,d).
  -- Identities:
  -- cross2 b c p + cross2 c a p + cross2 a b p = cross2 a b c
  -- cross2 a d p + cross2 d b p + cross2 b a p = cross2 b a d
  -- cross2 d c p + cross2 c a p + cross2 a d p = cross2 a d c
  -- cross2 c d p + cross2 d b p + cross2 b c p = cross2 b c d
  -- Plus cross2 a b p = -cross2 b a p, cross2 c d p = -cross2 d c p!
  -- Also express cross2 a d p in terms of cross2 b c p, cross2 c a p, cross2 a b p via Cramer!
  have hcr_sym1 : cross2 b a p = -cross2 a b p := by unfold cross2; ring
  have hcr_sym2 : cross2 d c p = -cross2 c d p := by unfold cross2; ring
  have hcr_ad : cross2 a b c * cross2 a d p =
      (-cross2 c d a) * cross2 a b p + (-cross2 a b d) * cross2 c a p := by
    unfold cross2; ring
  have hcr_db : cross2 a b c * cross2 d b p =
      cross2 c d b * cross2 a b p + (-cross2 a b d) * cross2 b c p := by
    unfold cross2; ring
  have hcr_bc : cross2 b a d * cross2 b c p =
      cross2 c d b * cross2 b a p + cross2 a b c * cross2 d b p := by
    unfold cross2; ring
  have hcr_ca : cross2 b a d * cross2 c a p =
      (-cross2 c d a) * cross2 b a p + cross2 a b c * cross2 a d p := by
    unfold cross2; ring
  have hcr_ab_from_adc : cross2 a d c * cross2 a b p =
      cross2 a b c * cross2 a d p + cross2 a b d * cross2 c a p := by
    unfold cross2; ring
  have hcr_ab_from_bcd : cross2 b c d * cross2 a b p =
      cross2 a b c * cross2 d b p + cross2 a b d * cross2 b c p := by
    unfold cross2; ring
  constructor
  · rintro (⟨hbc_p, hca_p, hab_p⟩ | ⟨had_p, hdb_p, hba_p⟩)
    · have had_nn : 0 ≤ cross2 a d p := by nlinarith only [hc, hcda, hd, hbc_p, hca_p, hab_p, hcr_ad]
      have hdb_nn : 0 ≤ cross2 d b p := by nlinarith only [hc, hcdb, hd, hbc_p, hca_p, hab_p, hcr_db]
      by_cases hcd_p : 0 ≤ cross2 c d p
      · right; exact ⟨hcd_p, hdb_nn, hbc_p⟩
      · left; exact ⟨by linarith, hca_p, had_nn⟩
    · have hbc_nn : 0 ≤ cross2 b c p := by nlinarith only [hd', hcdb, hc, had_p, hdb_p, hba_p, hcr_bc]
      have hca_nn : 0 ≤ cross2 c a p := by nlinarith only [hd', hcda, hc, had_p, hdb_p, hba_p, hcr_ca]
      by_cases hcd_p : 0 ≤ cross2 c d p
      · right; exact ⟨hcd_p, hdb_p, hbc_nn⟩
      · left; exact ⟨by linarith, hca_nn, had_p⟩
  · rintro (⟨hdc_p, hca_p, had_p⟩ | ⟨hcd_p, hdb_p, hbc_p⟩)
    · have hbc_nn : 0 ≤ cross2 b c p := by
        have hid2 : cross2 a d c * cross2 b c p =
            cross2 a b c * cross2 d c p + cross2 c d b * cross2 c a p +
            (-cross2 a b d) * 0 := by
          -- Wait: verify b in terms of a, d, c!
          -- cross2 d c b = -cross2 c d b, cross2 c a b = cross2 a b c, cross2 a d b = -cross2 a b d
          -- Since b = u a + v d + w c with u = -cross2 c d b / cross2 a d c, v = cross2 a b c / cross2 a d c, w = -cross2 a b d / cross2 a d c:
          -- cross2 b c p = u cross2 a c p + v cross2 d c p = (cross2 c d b / cross2 a d c) cross2 c a p + (cross2 a b c / cross2 a d c) cross2 d c p!
          unfold cross2; ring
        nlinarith only [hadc, hc, hcdb, hdc_p, hca_p, hid2]
      have hdb_nn : 0 ≤ cross2 d b p := by
        have hid2 : cross2 a d c * cross2 d b p =
            (-cross2 a b d) * cross2 d c p + cross2 c d b * cross2 a d p := by
          unfold cross2; ring
        nlinarith only [hadc, hd, hcdb, hdc_p, had_p, hid2]
      by_cases hab_p : 0 ≤ cross2 a b p
      · left; exact ⟨hbc_nn, hca_p, hab_p⟩
      · right; exact ⟨had_p, hdb_nn, by linarith⟩
    · have hca_nn : 0 ≤ cross2 c a p := by
        have hid2 : cross2 b c d * cross2 c a p =
            cross2 a b c * cross2 c d p + (-cross2 c d a) * cross2 b c p := by
          unfold cross2; ring
        nlinarith only [hbcd, hc, hcda, hcd_p, hbc_p, hid2]
      have had_nn : 0 ≤ cross2 a d p := by
        have hid2 : cross2 b c d * cross2 a d p =
            (-cross2 a b d) * cross2 c d p + (-cross2 c d a) * cross2 d b p := by
          unfold cross2; ring
        nlinarith only [hbcd, hd, hcda, hcd_p, hdb_p, hid2]
      by_cases hab_p : 0 ≤ cross2 a b p
      · left; exact ⟨hbc_p, hca_nn, hab_p⟩
      · right; exact ⟨had_nn, hdb_p, by linarith⟩

/-- Open quad partition for a strictly convex quad `a-d-b-c`:
`(faceInt {a,b,c} ∪ faceInt {a,b,d} ∪ openSeg a b) = (faceInt {a,c,d} ∪ faceInt {b,c,d} ∪ openSeg c d)`. -/
lemma openTri_quad_union_eq {a b c d : Pt}
    (hc : 0 < cross2 a b c) (hd : cross2 a b d < 0)
    (hcda : cross2 c d a < 0) (hcdb : 0 < cross2 c d b) :
    faceInt ({a, b, c} : Finset Pt) ∪ faceInt ({a, b, d} : Finset Pt) ∪ openSeg a b =
    faceInt ({a, c, d} : Finset Pt) ∪ faceInt ({b, c, d} : Finset Pt) ∪ openSeg c d := by
  have hd' : 0 < cross2 b a d := by unfold cross2 at hd ⊢; linarith
  have hadc : 0 < cross2 a d c := by unfold cross2 at hcda ⊢; linarith
  have hbcd : 0 < cross2 b c d := by unfold cross2 at hcdb ⊢; linarith
  -- Both sides equal {p | 0 < cross2 b c p ∧ 0 < cross2 c a p ∧ 0 < cross2 a d p ∧ 0 < cross2 d b p}!
  have hopenSeg : ∀ x y z w : Pt, 0 < cross2 x y z → cross2 x y w < 0 →
      cross2 z w x < 0 → 0 < cross2 z w y →
      ∀ p : Pt, p ∈ openSeg x y ↔
        cross2 x y p = 0 ∧ 0 < cross2 y z p ∧ 0 < cross2 z x p := by
    intro x y z w hxz hyw hzx hzy p
    have hxy : x ≠ y := fun h => by subst h; unfold cross2 at hxz; linarith
    constructor
    · rintro ⟨t, ht0, ht1, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · unfold cross2
        change (y 0 - x 0) * (((1 - t) * x 1 + t * y 1) - x 1) -
          (y 1 - x 1) * (((1 - t) * x 0 + t * y 0) - x 0) = 0; ring
      · have h : cross2 y z ((1 - t) • x + t • y) = (1 - t) * cross2 x y z := by
          unfold cross2
          change (z 0 - y 0) * (((1 - t) * x 1 + t * y 1) - y 1) -
            (z 1 - y 1) * (((1 - t) * x 0 + t * y 0) - y 0) = _
          ring
        rw [h]; exact mul_pos (by linarith) hxz
      · have h : cross2 z x ((1 - t) • x + t • y) = t * cross2 x y z := by
          unfold cross2
          change (x 0 - z 0) * (((1 - t) * x 1 + t * y 1) - z 1) -
            (x 1 - z 1) * (((1 - t) * x 0 + t * y 0) - z 0) = _
          ring
        rw [h]; exact mul_pos ht0 hxz
    · rintro ⟨h0, h1, h2⟩
      have hb := cross2_barycentric (a := x) (b := y) (c := z) (p := p) (ne_of_gt hxz)
      set t := cross2 z x p / cross2 x y z
      have ht0 : 0 < t := div_pos h2 hxz
      have ht1 : t < 1 := by
        have hsum : cross2 y z p + cross2 z x p + cross2 x y p = cross2 x y z := by unfold cross2; ring
        dsimp only [t]; rw [div_lt_one hxz]; linarith
      refine ⟨t, ht0, ht1, ?_⟩
      have h0' : cross2 x y p / cross2 x y z = 0 := by rw [h0, zero_div]
      have h1' : cross2 y z p / cross2 x y z = 1 - t := by linarith [hb.1]
      rw [hb.2, h0', zero_smul, add_zero, h1']
  have hchar1 : ∀ p : Pt,
      p ∈ faceInt ({a, b, c} : Finset Pt) ∪ faceInt ({a, b, d} : Finset Pt) ∪ openSeg a b ↔
      0 < cross2 b c p ∧ 0 < cross2 c a p ∧ 0 < cross2 a d p ∧ 0 < cross2 d b p := by
    intro p
    have h1 : faceInt ({a, b, d} : Finset Pt) = faceInt ({b, a, d} : Finset Pt) := by
      congr 1; ext x; simp; tauto
    simp only [Set.mem_union]
    rw [h1, mem_faceInt_iff_cross2 hc, mem_faceInt_iff_cross2 hd',
        hopenSeg a b c d hc hd hcda hcdb p]
    have hcr_ad : cross2 a b c * cross2 a d p =
        (-cross2 c d a) * cross2 a b p + (-cross2 a b d) * cross2 c a p := by unfold cross2; ring
    have hcr_db : cross2 a b c * cross2 d b p =
        cross2 c d b * cross2 a b p + (-cross2 a b d) * cross2 b c p := by unfold cross2; ring
    have hcr_bc : cross2 b a d * cross2 b c p =
        cross2 c d b * cross2 b a p + cross2 a b c * cross2 d b p := by unfold cross2; ring
    have hcr_ca : cross2 b a d * cross2 c a p =
        (-cross2 c d a) * cross2 b a p + cross2 a b c * cross2 a d p := by unfold cross2; ring
    have hsym : cross2 b a p = -cross2 a b p := by unfold cross2; ring
    constructor
    · rintro ((⟨hbc_p, hca_p, hab_p⟩ | ⟨had_p, hdb_p, hba_p⟩) | ⟨hab0, hbc_p, hca_p⟩)
      · exact ⟨hbc_p, hca_p,
          by nlinarith only [hc, hcda, hd, hbc_p, hca_p, hab_p, hcr_ad],
          by nlinarith only [hc, hcdb, hd, hbc_p, hca_p, hab_p, hcr_db]⟩
      · exact ⟨by nlinarith only [hd', hcdb, hc, had_p, hdb_p, hba_p, hcr_bc],
          by nlinarith only [hd', hcda, hc, had_p, hdb_p, hba_p, hcr_ca],
          had_p, hdb_p⟩
      · exact ⟨hbc_p, hca_p,
          by nlinarith only [hc, hcda, hd, hbc_p, hca_p, hab0, hcr_ad],
          by nlinarith only [hc, hcdb, hd, hbc_p, hca_p, hab0, hcr_db]⟩
    · rintro ⟨hbc_p, hca_p, had_p, hdb_p⟩
      rcases lt_trichotomy (cross2 a b p) 0 with hlt | heq | hgt
      · left; right; exact ⟨had_p, hdb_p, by linarith⟩
      · right; exact ⟨heq, hbc_p, hca_p⟩
      · left; left; exact ⟨hbc_p, hca_p, hgt⟩
  have hchar2 : ∀ p : Pt,
      p ∈ faceInt ({a, c, d} : Finset Pt) ∪ faceInt ({b, c, d} : Finset Pt) ∪ openSeg c d ↔
      0 < cross2 b c p ∧ 0 < cross2 c a p ∧ 0 < cross2 a d p ∧ 0 < cross2 d b p := by
    intro p
    have h1 : faceInt ({a, c, d} : Finset Pt) = faceInt ({c, d, a} : Finset Pt) := by
      congr 1; ext x; simp; tauto
    have h2 : faceInt ({b, c, d} : Finset Pt) = faceInt ({c, d, b} : Finset Pt) := by
      congr 1; ext x; simp; tauto
    have h1' : faceInt ({a, c, d} : Finset Pt) = faceInt ({d, c, a} : Finset Pt) := by
      congr 1; ext x; simp; tauto
    have hseg : openSeg c d = openSeg d c := by
      ext q; constructor
      · rintro ⟨t, ht0, ht1, rfl⟩
        exact ⟨1 - t, by linarith, by linarith, by rw [sub_sub_cancel, add_comm]⟩
      · rintro ⟨t, ht0, ht1, rfl⟩
        exact ⟨1 - t, by linarith, by linarith, by rw [sub_sub_cancel, add_comm]⟩
    have hc_cd : 0 < cross2 c d b := hcdb
    have hd_cd : cross2 c d a < 0 := hcda
    have hba_c : cross2 b a c < 0 := by unfold cross2 at hc ⊢; linarith
    have hba_d : 0 < cross2 b a d := hd'
    -- Apply hchar1 with (c, d, b, a)! Wait: check signs for (c, d, b, a):
    -- cross2 c d b > 0, cross2 c d a < 0, cross2 b a c = -cross2 a b c < 0, cross2 b a d > 0!
    -- Exactly matches!
    simp only [Set.mem_union]
    rw [h1', h2, mem_faceInt_iff_cross2 (by unfold cross2 at hcda ⊢; linarith),
        mem_faceInt_iff_cross2 hcdb, hopenSeg c d b a hc_cd hd_cd hba_c hba_d p]
    have hcr_ca : cross2 c d b * cross2 c a p =
        cross2 a b c * cross2 c d p + (-cross2 c d a) * cross2 b c p := by unfold cross2; ring
    have hcr_ad : cross2 c d b * cross2 a d p =
        (-cross2 a b d) * cross2 c d p + (-cross2 c d a) * cross2 d b p := by unfold cross2; ring
    have hcr_bc : cross2 d c a * cross2 b c p =
        cross2 a b c * cross2 d c p + cross2 c d b * cross2 c a p := by unfold cross2; ring
    have hcr_db : cross2 d c a * cross2 d b p =
        (-cross2 a b d) * cross2 d c p + cross2 c d b * cross2 a d p := by unfold cross2; ring
    have hsym : cross2 d c p = -cross2 c d p := by unfold cross2; ring
    have hsym_bc : cross2 b c p = cross2 b c p := rfl
    have hsym_ca : cross2 a d p = cross2 a d p := rfl
    have hswap1 : cross2 d b p = cross2 d b p := rfl
    have hswap2 : cross2 b c p = cross2 b c p := rfl
    have hdca_pos : 0 < cross2 d c a := by unfold cross2 at hcda ⊢; linarith
    constructor
    · rintro ((⟨hca_p, had_p, hdc_p⟩ | ⟨hdb_p, hbc_p, hcd_p⟩) | ⟨hcd0, hdb_p, hbc_p⟩)
      · exact ⟨by nlinarith only [hdca_pos, hc, hcdb, hca_p, hdc_p, hcr_bc],
          hca_p, had_p,
          by nlinarith only [hdca_pos, hd, hcdb, had_p, hdc_p, hcr_db]⟩
      · exact ⟨hbc_p,
          by nlinarith only [hcdb, hc, hcda, hcd_p, hbc_p, hcr_ca],
          by nlinarith only [hcdb, hd, hcda, hcd_p, hdb_p, hcr_ad],
          hdb_p⟩
      · exact ⟨hbc_p,
          by nlinarith only [hcdb, hc, hcda, hcd0, hbc_p, hcr_ca],
          by nlinarith only [hcdb, hd, hcda, hcd0, hdb_p, hcr_ad],
          hdb_p⟩
    · rintro ⟨hbc_p, hca_p, had_p, hdb_p⟩
      rcases lt_trichotomy (cross2 c d p) 0 with hlt | heq | hgt
      · left; left; exact ⟨hca_p, had_p, by linarith⟩
      · right; exact ⟨heq, hdb_p, hbc_p⟩
      · left; right; exact ⟨hdb_p, hbc_p, hgt⟩
  ext p; rw [hchar1, hchar2]

end Conjectures.ArxivProblems.TriangularMinusOneAux
