import Conjectures.ArxivProblems.TriangularMinusOne.Delaunay

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Point insertion into triangulated planar disks (`DiskTri`) and star-shaped polygon
triangulation for the Erdős–Oler conjecture proof (Section 2 of G. Wang, J. Yue,
and X. Zeng, arXiv:2612.21789v1):
- Splitting a face (`p ∈ faceInt f`), an interior edge (`p ∈ openSeg e`, `inc = 2`),
  or a boundary edge (`p ∈ openSeg e`, `inc = 1`) preserves Euler's formula, covered
  region, total normalized area, and boundary perimeter.
- Inductive insertion of any finite point set `W ⊆ region` into a `DiskTri V`.
- Zero-topology triangulation of any strictly star-shaped polygon around a center `M`.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Triangulated planar disks (`DiskTri`) -/

/-- A `PlanarComplex V` triangulating a closed planar region `region` with every edge
having incidence `1` (boundary) or `2` (interior) and satisfying Euler's disk relation
`|F| + |B| = 2|V| - 2`. -/
structure DiskTri (V : Finset Pt) extends PlanarComplex V where
  region : Set Pt
  covers : ∀ x : Pt, x ∈ region ↔ ∃ f ∈ faces, x ∈ closedTri f
  inc_one_or_two : ∀ e ∈ edges, edgeInc toPlanarComplex e = 1 ∨ edgeInc toPlanarComplex e = 2
  euler : (faces.card : ℝ) +
    ((edges.filter (fun e => edgeInc toPlanarComplex e = 1)).card : ℝ) =
    2 * (V.card : ℝ) - 2

/-- Boundary edges of a `DiskTri`. -/
noncomputable def DiskTri.bdryEdges {V : Finset Pt} (K : DiskTri V) : Finset (Sym2 Pt) :=
  K.edges.filter (fun e => edgeInc K.toPlanarComplex e = 1)

/-- Total normalized area `∑ f ∈ F, B_f` of a `DiskTri`. -/
noncomputable def DiskTri.totalNormArea {V : Finset Pt} (K : DiskTri V) : ℝ :=
  ∑ f ∈ K.faces, faceNormArea f

/-- Total boundary perimeter `∑ e ∈ B, |e|` of a `DiskTri`. -/
noncomputable def DiskTri.totalPerim {V : Finset Pt} (K : DiskTri V) : ℝ :=
  ∑ e ∈ K.bdryEdges, edgeLen e

/-- Convert a `DiskTri V` whose region is `convexHull ℝ (V : Set Pt)` into a `ConvexHullTri V`. -/
def DiskTri.toConvexHullTri {V : Finset Pt} (K : DiskTri V)
    (hreg : K.region = convexHull ℝ (V : Set Pt)) : ConvexHullTri V where
  toPlanarComplex := K.toPlanarComplex
  covers := fun x hx => (K.covers x).mp (hreg ▸ hx)
  inc_one_or_two := K.inc_one_or_two

/-- Every `DiskTri V` on a unit-separated set `V` satisfies Oler's inequality. -/
lemma DiskTri.oler_bound {V : Finset Pt} (K : DiskTri V)
    (hsep : Set.Pairwise (V : Set Pt) (fun x y => 1 ≤ dist x y)) :
    (V.card : ℝ) ≤ (1 / 2) * K.totalNormArea + (1 / 2) * K.totalPerim + 1 :=
  oler_disk_bound hsep K.toPlanarComplex K.inc_one_or_two K.euler

/-! ### Elementary triangle subdivision partitions -/

/-- Barycentric decomposition of a closed triangle into vertices, open edges, and open interior. -/
lemma closedTri_decomp_cases {a b c p : Pt} (hcr : 0 < cross2 a b c)
    (hp : p ∈ closedTri ({a, b, c} : Finset Pt)) :
    p = a ∨ p = b ∨ p = c ∨ p ∈ openSeg a b ∨ p ∈ openSeg b c ∨ p ∈ openSeg c a ∨
    p ∈ faceInt ({a, b, c} : Finset Pt) := by
  have hab : a ≠ b := fun h => by subst h; unfold cross2 at hcr; linarith
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hcr; linarith
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hcr; linarith
  rcases mem_closedTri_triple.mp hp with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  by_cases hu0 : u = 0
  · by_cases hv0 : v = 0
    · have hw1 : w = 1 := by linarith
      right; right; left; simp [hu0, hv0, hw1]
    · by_cases hw0 : w = 0
      · have hv1 : v = 1 := by linarith
        right; left; simp [hu0, hv1, hw0]
      · right; right; right; right; left
        exact ⟨w, lt_of_le_of_ne hw (Ne.symm hw0), by linarith [lt_of_le_of_ne hv (Ne.symm hv0)],
          by simp [hu0, show v = 1 - w by linarith]⟩
  · by_cases hv0 : v = 0
    · by_cases hw0 : w = 0
      · have hu1 : u = 1 := by linarith
        left; simp [hu1, hv0, hw0]
      · right; right; right; right; right; left
        refine ⟨u, lt_of_le_of_ne hu (Ne.symm hu0), by linarith [lt_of_le_of_ne hw (Ne.symm hw0)], ?_⟩
        apply pt_ext
        · change u * a 0 + v * b 0 + w * c 0 = (1 - u) * c 0 + u * a 0
          rw [hv0, show w = 1 - u by linarith]; ring
        · change u * a 1 + v * b 1 + w * c 1 = (1 - u) * c 1 + u * a 1
          rw [hv0, show w = 1 - u by linarith]; ring
    · by_cases hw0 : w = 0
      · right; right; right; left
        exact ⟨v, lt_of_le_of_ne hv (Ne.symm hv0), by linarith [lt_of_le_of_ne hu (Ne.symm hu0)],
          by simp [hw0, show u = 1 - v by linarith]⟩
      · right; right; right; right; right; right
        exact (mem_faceInt_triple hab hac hbc).mpr
          ⟨u, v, w, lt_of_le_of_ne hu (Ne.symm hu0), lt_of_le_of_ne hv (Ne.symm hv0),
           lt_of_le_of_ne hw (Ne.symm hw0), hsum, rfl⟩

/-- Characterizing `openSeg a b` via `cross2` relative to a third noncollinear point `c`. -/
lemma mem_openSeg_iff_cross2 {a b c p : Pt} (hcr : 0 < cross2 a b c) :
    p ∈ openSeg a b ↔ cross2 a b p = 0 ∧ 0 < cross2 b c p ∧ 0 < cross2 c a p := by
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold cross2
      change (b 0 - a 0) * (((1 - t) * a 1 + t * b 1) - a 1) -
        (b 1 - a 1) * (((1 - t) * a 0 + t * b 0) - a 0) = 0; ring
    · have h : cross2 b c ((1 - t) • a + t • b) = (1 - t) * cross2 a b c := by
        unfold cross2
        change (c 0 - b 0) * (((1 - t) * a 1 + t * b 1) - b 1) -
          (c 1 - b 1) * (((1 - t) * a 0 + t * b 0) - b 0) = _
        ring
      rw [h]; exact mul_pos (by linarith) hcr
    · have h : cross2 c a ((1 - t) • a + t • b) = t * cross2 a b c := by
        unfold cross2
        change (a 0 - c 0) * (((1 - t) * a 1 + t * b 1) - c 1) -
          (a 1 - c 1) * (((1 - t) * a 0 + t * b 0) - c 0) = _
        ring
      rw [h]; exact mul_pos ht0 hcr
  · rintro ⟨h0, h1, h2⟩
    have hb := cross2_barycentric (a := a) (b := b) (c := c) (p := p) (ne_of_gt hcr)
    set t := cross2 c a p / cross2 a b c
    have ht0 : 0 < t := div_pos h2 hcr
    have ht1 : t < 1 := by
      have hsum : cross2 b c p + cross2 c a p + cross2 a b p = cross2 a b c := by unfold cross2; ring
      dsimp only [t]; rw [div_lt_one hcr]; linarith
    refine ⟨t, ht0, ht1, ?_⟩
    have h0' : cross2 a b p / cross2 a b c = 0 := by rw [h0, zero_div]
    have h1' : cross2 b c p / cross2 a b c = 1 - t := by linarith [hb.1]
    rw [hb.2, h0', zero_smul, add_zero, h1']

/-- Subdivision of a triangle `{a, b, c}` by an interior point `p ∈ faceInt {a, b, c}`:
1. Closed union: `closedTri {a,b,c} = closedTri {a,b,p} ∪ closedTri {b,c,p} ∪ closedTri {c,a,p}`.
2. Open partition: `faceInt {a,b,c} = {p} ∪ faceInt {a,b,p} ∪ faceInt {b,c,p} ∪ faceInt {c,a,p} ∪ openSeg a p ∪ openSeg b p ∪ openSeg c p`.
3. Disjointness among the 7 pieces. -/
lemma tri_split_interior {a b c p : Pt} (hcr : 0 < cross2 a b c)
    (hp : p ∈ faceInt ({a, b, c} : Finset Pt)) :
    (0 < cross2 a b p ∧ 0 < cross2 b c p ∧ 0 < cross2 c a p) ∧
    (closedTri ({a, b, c} : Finset Pt) =
      closedTri ({a, b, p} : Finset Pt) ∪ closedTri ({b, c, p} : Finset Pt) ∪ closedTri ({c, a, p} : Finset Pt)) ∧
    (faceInt ({a, b, c} : Finset Pt) =
      ({p} : Set Pt) ∪ faceInt ({a, b, p} : Finset Pt) ∪ faceInt ({b, c, p} : Finset Pt) ∪
        faceInt ({c, a, p} : Finset Pt) ∪ openSeg a p ∪ openSeg b p ∪ openSeg c p) := by
  have ⟨hp_bc, hp_ca, hp_ab⟩ := (mem_faceInt_iff_cross2 hcr).mp hp
  have hsum_p : cross2 b c p + cross2 c a p + cross2 a b p = cross2 a b c := by unfold cross2; ring
  -- Key linear relation for any q:
  -- cross2 b c p * cross2 a p q + cross2 c a p * cross2 b p q + cross2 a b p * cross2 c p q = 0!
  have hrel : ∀ q : Pt,
      cross2 b c p * cross2 a p q + cross2 c a p * cross2 b p q + cross2 a b p * cross2 c p q = 0 := by
    intro q; unfold cross2; ring
  have hq_bc : ∀ q : Pt, cross2 a b c * cross2 b c q =
      cross2 b c p * cross2 b c q + cross2 c a p * cross2 b c q + cross2 a b p * cross2 b c q := by
    intro q; linear_combination -cross2 b c q * hsum_p
  -- Useful Cramer identities for cross2 of outer edges in terms of cross2 a p q, cross2 b p q, cross2 c p q:
  have hid_ab : ∀ q : Pt, cross2 a b p * cross2 c a q =
      cross2 a b p * cross2 c a q := fun _ => rfl
  have hsym : ∀ x y q : Pt, cross2 x y q = -cross2 y x q := fun x y q => by unfold cross2; ring
  -- Express outer edges via inner spokes when q lies in one of the 3 subtriangles:
  have hsub_in_abc : ∀ q : Pt,
      (0 ≤ cross2 b p q ∧ 0 ≤ cross2 p a q ∧ 0 ≤ cross2 a b q →
        0 ≤ cross2 b c q ∧ 0 ≤ cross2 c a q) ∧
      (0 ≤ cross2 c p q ∧ 0 ≤ cross2 p b q ∧ 0 ≤ cross2 b c q →
        0 ≤ cross2 c a q ∧ 0 ≤ cross2 a b q) ∧
      (0 ≤ cross2 a p q ∧ 0 ≤ cross2 p c q ∧ 0 ≤ cross2 c a q →
        0 ≤ cross2 a b q ∧ 0 ≤ cross2 b c q) := by
    intro q
    have hc1 : cross2 a b p * cross2 b c q = cross2 b c p * cross2 a b q + cross2 a b c * cross2 b p q := by
      unfold cross2; ring
    have hc2 : cross2 a b p * cross2 c a q = cross2 c a p * cross2 a b q + cross2 a b c * cross2 p a q := by
      unfold cross2; ring
    have hc3 : cross2 b c p * cross2 c a q = cross2 c a p * cross2 b c q + cross2 a b c * cross2 c p q := by
      unfold cross2; ring
    have hc4 : cross2 b c p * cross2 a b q = cross2 a b p * cross2 b c q + cross2 a b c * cross2 p b q := by
      unfold cross2; ring
    have hc5 : cross2 c a p * cross2 a b q = cross2 a b p * cross2 c a q + cross2 a b c * cross2 a p q := by
      unfold cross2; ring
    have hc6 : cross2 c a p * cross2 b c q = cross2 b c p * cross2 c a q + cross2 a b c * cross2 p c q := by
      unfold cross2; ring
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by nlinarith only [hp_ab, hp_bc, hcr, h1, h3, hc1],
             by nlinarith only [hp_ab, hp_ca, hcr, h2, h3, hc2]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by nlinarith only [hp_bc, hp_ca, hcr, h1, h3, hc3],
             by nlinarith only [hp_bc, hp_ab, hcr, h2, h3, hc4]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by nlinarith only [hp_ca, hp_ab, hcr, h1, h3, hc5],
             by nlinarith only [hp_ca, hp_bc, hcr, h2, h3, hc6]⟩
  refine ⟨⟨hp_ab, hp_bc, hp_ca⟩, ?_, ?_⟩
  · -- Closed union equality:
    ext q
    simp only [Set.mem_union]
    rw [mem_closedTri_iff_cross2 hcr, mem_closedTri_iff_cross2 hp_ab,
        mem_closedTri_iff_cross2 hp_bc, mem_closedTri_iff_cross2 hp_ca]
    constructor
    · rintro ⟨hq_bc, hq_ca, hq_ab⟩
      -- Look at signs of cross2 a p q, cross2 b p q, cross2 c p q:
      by_cases h1 : 0 ≤ cross2 b p q ∧ cross2 a p q ≤ 0
      · left; left; exact ⟨h1.1, by linarith [hsym p a q], hq_ab⟩
      · by_cases h2 : 0 ≤ cross2 c p q ∧ cross2 b p q ≤ 0
        · left; right; exact ⟨h2.1, by linarith [hsym p b q], hq_bc⟩
        · right
          have h3 : 0 ≤ cross2 a p q ∧ cross2 c p q ≤ 0 := by
            have hr := hrel q
            by_cases ha : 0 ≤ cross2 a p q
            · by_cases hc' : cross2 c p q ≤ 0
              · exact ⟨ha, hc'⟩
              · push Not at hc'
                have hb : cross2 b p q < 0 := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha, hc']
                exact absurd ⟨le_of_lt hc', le_of_lt hb⟩ h2
            · push Not at ha
              by_cases hb : 0 ≤ cross2 b p q
              · exact absurd ⟨hb, le_of_lt ha⟩ h1
              · push Not at hb
                have hc' : 0 < cross2 c p q := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha, hb]
                exact absurd ⟨le_of_lt hc', le_of_lt hb⟩ h2
          exact ⟨h3.1, by linarith [hsym p c q], hq_ca⟩
    · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
      · have ⟨ha, hb⟩ := (hsub_in_abc q).1 ⟨h1, h2, h3⟩; exact ⟨ha, hb, h3⟩
      · have ⟨ha, hb⟩ := (hsub_in_abc q).2.1 ⟨h1, h2, h3⟩; exact ⟨h3, ha, hb⟩
      · have ⟨ha, hb⟩ := (hsub_in_abc q).2.2 ⟨h1, h2, h3⟩; exact ⟨hb, h3, ha⟩
  · -- Open partition equality:
    ext q
    simp only [Set.mem_union, Set.mem_singleton_iff]
    rw [mem_faceInt_iff_cross2 hcr, mem_faceInt_iff_cross2 hp_ab,
        mem_faceInt_iff_cross2 hp_bc, mem_faceInt_iff_cross2 hp_ca,
        mem_openSeg_iff_cross2 (by unfold cross2 at hp_ca ⊢; linarith : 0 < cross2 a p c),
        mem_openSeg_iff_cross2 (by unfold cross2 at hp_ab ⊢; linarith : 0 < cross2 b p a),
        mem_openSeg_iff_cross2 (by unfold cross2 at hp_bc ⊢; linarith : 0 < cross2 c p b)]
    have hcr_ap_q : cross2 a p q = -cross2 p a q := hsym a p q
    have hcr_bp_q : cross2 b p q = -cross2 p b q := hsym b p q
    have hcr_cp_q : cross2 c p q = -cross2 p c q := hsym c p q
    have hpc_q : cross2 p c q = -cross2 c p q := hsym p c q
    have hpa_q : cross2 p a q = -cross2 a p q := hsym p a q
    have hpb_q : cross2 p b q = -cross2 b p q := hsym p b q
    have hc1 : cross2 a b p * cross2 b c q = cross2 b c p * cross2 a b q + cross2 a b c * cross2 b p q := by unfold cross2; ring
    have hc2 : cross2 a b p * cross2 c a q = cross2 c a p * cross2 a b q + cross2 a b c * cross2 p a q := by unfold cross2; ring
    have hc3 : cross2 b c p * cross2 c a q = cross2 c a p * cross2 b c q + cross2 a b c * cross2 c p q := by unfold cross2; ring
    have hc4 : cross2 b c p * cross2 a b q = cross2 a b p * cross2 b c q + cross2 a b c * cross2 p b q := by unfold cross2; ring
    have hc5 : cross2 c a p * cross2 a b q = cross2 a b p * cross2 c a q + cross2 a b c * cross2 a p q := by unfold cross2; ring
    have hc6 : cross2 c a p * cross2 b c q = cross2 b c p * cross2 c a q + cross2 a b c * cross2 p c q := by unfold cross2; ring
    constructor
    · rintro ⟨hq_bc, hq_ca, hq_ab⟩
      have hr := hrel q
      rcases lt_trichotomy (cross2 a p q) 0 with ha_lt | ha_eq | ha_gt
      · rcases lt_trichotomy (cross2 b p q) 0 with hb_lt | hb_eq | hb_gt
        · have hc_gt : 0 < cross2 c p q := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha_lt, hb_lt]
          left; left; left; left; right; exact ⟨hc_gt, by linarith, hq_bc⟩
        · have hc_gt : 0 < cross2 c p q := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha_lt, hb_eq]
          left; right; exact ⟨hb_eq, by linarith, hq_ab⟩
        · left; left; left; left; left; right; exact ⟨hb_gt, by linarith, hq_ab⟩
      · rcases lt_trichotomy (cross2 b p q) 0 with hb_lt | hb_eq | hb_gt
        · have hc_gt : 0 < cross2 c p q := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha_eq, hb_lt]
          left; left; left; left; right; exact ⟨hc_gt, by linarith, hq_bc⟩
        · have hc_eq : cross2 c p q = 0 := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha_eq, hb_eq]
          -- All 3 cross2 a p q, cross2 b p q, cross2 c p q vanish ⇒ q = p!
          left; left; left; left; left; left
          have hqp : q = p := by
            have hdx : (q 0 - p 0) * cross2 a b p = (a 0 - p 0) * cross2 b p q - (b 0 - p 0) * cross2 a p q := by
              unfold cross2; ring
            have hdy : (q 1 - p 1) * cross2 a b p = (a 1 - p 1) * cross2 b p q - (b 1 - p 1) * cross2 a p q := by
              unfold cross2; ring
            rw [ha_eq, hb_eq] at hdx hdy
            have hx0 : q 0 - p 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (ne_of_gt hp_ab)
            have hy0 : q 1 - p 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (ne_of_gt hp_ab)
            exact pt_ext (by linarith) (by linarith)
          exact hqp
        · have hc_lt : cross2 c p q < 0 := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha_eq, hb_gt]
          left; left; right; exact ⟨ha_eq, by linarith, hq_ca⟩
      · rcases lt_trichotomy (cross2 c p q) 0 with hc_lt | hc_eq | hc_gt
        · left; left; left; right; exact ⟨ha_gt, by linarith, hq_ca⟩
        · have hb_lt : cross2 b p q < 0 := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha_gt, hc_eq]
          right; exact ⟨hc_eq, by linarith, hq_bc⟩
        · have hb_lt : cross2 b p q < 0 := by nlinarith only [hr, hp_bc, hp_ca, hp_ab, ha_gt, hc_gt]
          left; left; left; left; right; exact ⟨hc_gt, by linarith, hq_bc⟩
    · rintro ((((((rfl | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
      · exact ⟨hp_bc, hp_ca, hp_ab⟩
      · exact ⟨by nlinarith only [hp_ab, hp_bc, hcr, h1, h3, hc1],
               by nlinarith only [hp_ab, hp_ca, hcr, h2, h3, hc2], h3⟩
      · exact ⟨h3, by nlinarith only [hp_bc, hp_ca, hcr, h1, h3, hc3],
               by nlinarith only [hp_bc, hp_ab, hcr, h2, h3, hc4]⟩
      · exact ⟨by nlinarith only [hp_ca, hp_bc, hcr, h2, h3, hc6], h3,
               by nlinarith only [hp_ca, hp_ab, hcr, h1, h3, hc5]⟩
      · exact ⟨by nlinarith only [hp_ca, hp_bc, hcr, h2, h3, hc6], h3,
               by nlinarith only [hp_ca, hp_ab, hcr, h1, h3, hc5]⟩
      · exact ⟨by nlinarith only [hp_ab, hp_bc, hcr, h1, h3, hc1],
               by nlinarith only [hp_ab, hp_ca, hcr, h2, h3, hc2], h3⟩
      · exact ⟨h3, by nlinarith only [hp_bc, hp_ca, hcr, h1, h3, hc3],
               by nlinarith only [hp_bc, hp_ab, hcr, h2, h3, hc4]⟩

/-- Subdivision of a triangle `{a, b, c}` by a point `p ∈ openSeg a b`:
1. `0 < cross2 a p c`, `0 < cross2 p b c`, `cross2 a p c + cross2 p b c = cross2 a b c`.
2. `closedTri {a, b, c} = closedTri {a, p, c} ∪ closedTri {p, b, c}`.
3. `faceInt {a, b, c} = faceInt {a, p, c} ∪ faceInt {p, b, c} ∪ openSeg p c`.
4. `openSeg a b = {p} ∪ openSeg a p ∪ openSeg p b`. -/
lemma tri_split_edge {a b c p : Pt} (hcr : 0 < cross2 a b c) (hp : p ∈ openSeg a b) :
    (0 < cross2 a p c ∧ 0 < cross2 p b c ∧ cross2 a p c + cross2 p b c = cross2 a b c) ∧
    (closedTri ({a, b, c} : Finset Pt) =
      closedTri ({a, p, c} : Finset Pt) ∪ closedTri ({p, b, c} : Finset Pt)) ∧
    (faceInt ({a, b, c} : Finset Pt) =
      faceInt ({a, p, c} : Finset Pt) ∪ faceInt ({p, b, c} : Finset Pt) ∪ openSeg p c) ∧
    (openSeg a b = ({p} : Set Pt) ∪ openSeg a p ∪ openSeg p b) := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  set p := (1 - t) • a + t • b
  have hcr1 : cross2 a p c = t * cross2 a b c := by
    unfold cross2; dsimp only [p]
    change (((1 - t) * a 0 + t * b 0) - a 0) * (c 1 - a 1) -
      (((1 - t) * a 1 + t * b 1) - a 1) * (c 0 - a 0) = _
    ring
  have hcr2 : cross2 p b c = (1 - t) * cross2 a b c := by
    unfold cross2; dsimp only [p]
    change (b 0 - ((1 - t) * a 0 + t * b 0)) * (c 1 - ((1 - t) * a 1 + t * b 1)) -
      (b 1 - ((1 - t) * a 1 + t * b 1)) * (c 0 - ((1 - t) * a 0 + t * b 0)) = _
    ring
  have hpos1 : 0 < cross2 a p c := by rw [hcr1]; exact mul_pos ht0 hcr
  have hpos2 : 0 < cross2 p b c := by rw [hcr2]; exact mul_pos (by linarith) hcr
  have hsum_cr : cross2 a p c + cross2 p b c = cross2 a b c := by rw [hcr1, hcr2]; ring
  have h_ap : ∀ q : Pt, cross2 a p q = t * cross2 a b q := by
    intro q; unfold cross2; dsimp only [p]
    change (((1 - t) * a 0 + t * b 0) - a 0) * (q 1 - a 1) -
      (((1 - t) * a 1 + t * b 1) - a 1) * (q 0 - a 0) = _
    ring
  have h_pb : ∀ q : Pt, cross2 p b q = (1 - t) * cross2 a b q := by
    intro q; unfold cross2; dsimp only [p]
    change (b 0 - ((1 - t) * a 0 + t * b 0)) * (q 1 - ((1 - t) * a 1 + t * b 1)) -
      (b 1 - ((1 - t) * a 1 + t * b 1)) * (q 0 - ((1 - t) * a 0 + t * b 0)) = _
    ring
  have h_pc : ∀ q : Pt, cross2 p c q = (1 - t) * cross2 a c q + t * cross2 b c q := by
    intro q; unfold cross2; dsimp only [p]
    change (c 0 - ((1 - t) * a 0 + t * b 0)) * (q 1 - ((1 - t) * a 1 + t * b 1)) -
      (c 1 - ((1 - t) * a 1 + t * b 1)) * (q 0 - ((1 - t) * a 0 + t * b 0)) = _
    ring
  have hsym_ca : ∀ q : Pt, cross2 c a q = -cross2 a c q := fun q => by unfold cross2; ring
  have hsym_cp : ∀ q : Pt, cross2 c p q = -cross2 p c q := fun q => by unfold cross2; ring
  refine ⟨⟨hpos1, hpos2, hsum_cr⟩, ?_, ?_, ?_⟩
  · -- Closed union:
    ext q; simp only [Set.mem_union]
    rw [mem_closedTri_iff_cross2 hcr, mem_closedTri_iff_cross2 hpos1, mem_closedTri_iff_cross2 hpos2]
    constructor
    · rintro ⟨hbc, hca, hab⟩
      by_cases hpc : 0 ≤ cross2 p c q
      · left; exact ⟨hpc, hca, by rw [h_ap]; exact mul_nonneg (le_of_lt ht0) hab⟩
      · right; exact ⟨hbc, by linarith [hsym_cp q], by rw [h_pb]; exact mul_nonneg (by linarith) hab⟩
    · rintro (⟨hpc, hca, hap⟩ | ⟨hbc, hcp, hpb⟩)
      · have hab : 0 ≤ cross2 a b q := by rw [h_ap] at hap; nlinarith only [ht0, hap]
        have hbc : 0 ≤ cross2 b c q := by
          have h1 := h_pc q; have h2 := hsym_ca q; nlinarith only [ht0, ht1, hpc, hca, h1, h2]
        exact ⟨hbc, hca, hab⟩
      · have hab : 0 ≤ cross2 a b q := by rw [h_pb] at hpb; nlinarith only [ht1, hpb]
        have hca : 0 ≤ cross2 c a q := by
          have h1 := h_pc q; have h2 := hsym_ca q; have h3 := hsym_cp q
          nlinarith only [ht0, ht1, hbc, hcp, h1, h2, h3]
        exact ⟨hbc, hca, hab⟩
  · -- Open partition:
    ext q; simp only [Set.mem_union]
    rw [mem_faceInt_iff_cross2 hcr, mem_faceInt_iff_cross2 hpos1, mem_faceInt_iff_cross2 hpos2,
        mem_openSeg_iff_cross2 (by unfold cross2 at hpos1 ⊢; linarith : 0 < cross2 p c a)]
    constructor
    · rintro ⟨hbc, hca, hab⟩
      rcases lt_trichotomy (cross2 p c q) 0 with hlt | heq | hgt
      · left; right; exact ⟨hbc, by linarith [hsym_cp q], by rw [h_pb]; exact mul_pos (by linarith) hab⟩
      · right; exact ⟨heq, hca, by rw [h_ap]; exact mul_pos ht0 hab⟩
      · left; left; exact ⟨hgt, hca, by rw [h_ap]; exact mul_pos ht0 hab⟩
    · rintro ((⟨hpc, hca, hap⟩ | ⟨hbc, hcp, hpb⟩) | ⟨hpc0, hca, hap⟩)
      · have hab : 0 < cross2 a b q := by rw [h_ap] at hap; nlinarith only [ht0, hap]
        have hbc : 0 < cross2 b c q := by
          have h1 := h_pc q; have h2 := hsym_ca q; nlinarith only [ht0, ht1, hpc, hca, h1, h2]
        exact ⟨hbc, hca, hab⟩
      · have hab : 0 < cross2 a b q := by rw [h_pb] at hpb; nlinarith only [ht1, hpb]
        have hca : 0 < cross2 c a q := by
          have h1 := h_pc q; have h2 := hsym_ca q; have h3 := hsym_cp q
          nlinarith only [ht0, ht1, hbc, hcp, h1, h2, h3]
        exact ⟨hbc, hca, hab⟩
      · have hab : 0 < cross2 a b q := by rw [h_ap] at hap; nlinarith only [ht0, hap]
        have hbc : 0 < cross2 b c q := by
          have h1 := h_pc q; have h2 := hsym_ca q; nlinarith only [ht0, ht1, hpc0, hca, h1, h2]
        exact ⟨hbc, hca, hab⟩
  · -- Open segment partition:
    ext q; simp only [Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs0, hs1, rfl⟩
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · left; right
        refine ⟨s / t, div_pos hs0 ht0, (div_lt_one ht0).mpr hlt, ?_⟩
        apply pt_ext
        · change (1 - s) * a 0 + s * b 0 = (1 - s / t) * a 0 + (s / t) * ((1 - t) * a 0 + t * b 0)
          field_simp [ne_of_gt ht0]; ring
        · change (1 - s) * a 1 + s * b 1 = (1 - s / t) * a 1 + (s / t) * ((1 - t) * a 1 + t * b 1)
          field_simp [ne_of_gt ht0]; ring
      · left; left; rfl
      · right
        refine ⟨(s - t) / (1 - t), div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
        apply pt_ext
        · change (1 - s) * a 0 + s * b 0 =
            (1 - (s - t) / (1 - t)) * ((1 - t) * a 0 + t * b 0) + ((s - t) / (1 - t)) * b 0
          field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
        · change (1 - s) * a 1 + s * b 1 =
            (1 - (s - t) / (1 - t)) * ((1 - t) * a 1 + t * b 1) + ((s - t) / (1 - t)) * b 1
          field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
    · rintro ((rfl | ⟨u, hu0, hu1, rfl⟩) | ⟨u, hu0, hu1, rfl⟩)
      · exact ⟨t, ht0, ht1, rfl⟩
      · refine ⟨u * t, mul_pos hu0 ht0, by nlinarith only [hu0, hu1, ht0, ht1], ?_⟩
        apply pt_ext
        · change (1 - u) * a 0 + u * ((1 - t) * a 0 + t * b 0) = (1 - u * t) * a 0 + (u * t) * b 0; ring
        · change (1 - u) * a 1 + u * ((1 - t) * a 1 + t * b 1) = (1 - u * t) * a 1 + (u * t) * b 1; ring
      · refine ⟨t + u * (1 - t), by nlinarith only [hu0, ht0, ht1], by nlinarith only [hu0, hu1, ht0, ht1], ?_⟩
        apply pt_ext
        · change (1 - u) * ((1 - t) * a 0 + t * b 0) + u * b 0 =
            (1 - (t + u * (1 - t))) * a 0 + (t + u * (1 - t)) * b 0; ring
        · change (1 - u) * ((1 - t) * a 1 + t * b 1) + u * b 1 =
            (1 - (t + u * (1 - t))) * a 1 + (t + u * (1 - t)) * b 1; ring

/-! ### Inserting a single point `p ∉ V` into a `DiskTri V` -/

/-- Helper: `faceNormArea {a, b, c} = normArea a b c`. -/
lemma faceNormArea_triple' {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceNormArea ({a, b, c} : Finset Pt) = normArea a b c := by
  have hcard : ({a, b, c} : Finset Pt).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  unfold faceNormArea
  rw [dite_eq_left_of_eq_true (eq_true hcard)]
  generalize_proofs hp
  have hspec := hp.choose_spec.choose_spec.choose_spec
  have hperm : ∀ x y z x' y' z' : Pt, ({x, y, z} : Finset Pt) = {x', y', z'} →
      x ≠ y → x ≠ z → y ≠ z → x' ≠ y' → x' ≠ z' → y' ≠ z' → normArea x y z = normArea x' y' z' := by
    intro x y z x' y' z' h e1 e2 e3 f1 f2 f3
    have hx : x ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hy : y ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hz : z ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    unfold normArea triArea
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first
      | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3
      | rfl
      | (congr 2; congr 1; unfold cross2; ring; done)
      | (congr 2; rw [← abs_neg]; congr 1; unfold cross2; ring)
  exact hperm _ _ _ a b c hspec.2.2.2.symm hspec.1 hspec.2.1 hspec.2.2.1 hab hac hbc

set_option maxHeartbeats 800000 in
/-- Insert a point `p ∉ V` lying strictly in `faceInt {a, b, c}` (`{a, b, c} ∈ K.faces`),
preserving `region`, `bdryEdges`, `totalNormArea`, `totalPerim`, and `euler`. -/
lemma insert_point_faceInt {V : Finset Pt} (K : DiskTri V) {p a b c : Pt}
    (hpV : p ∉ V) (hf : ({a, b, c} : Finset Pt) ∈ K.faces)
    (hcr : 0 < cross2 a b c) (hp_int : p ∈ faceInt ({a, b, c} : Finset Pt)) :
    ∃ K' : DiskTri (insert p V),
      K'.region = K.region ∧
      K'.bdryEdges = K.bdryEdges ∧
      K'.totalNormArea = K.totalNormArea ∧
      K'.totalPerim = K.totalPerim := by
  have ⟨⟨hp_ab, hp_bc, hp_ca⟩, hcl_eq, hop_eq⟩ := tri_split_interior hcr hp_int
  have hab : a ≠ b := fun h => by subst h; unfold cross2 at hcr; linarith
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hcr; linarith
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hcr; linarith
  have haV : a ∈ V := K.faces_sub _ hf (by simp)
  have hbV : b ∈ V := K.faces_sub _ hf (by simp)
  have hcV : c ∈ V := K.faces_sub _ hf (by simp)
  have hap : a ≠ p := fun h => hpV (h ▸ haV)
  have hbp : b ≠ p := fun h => hpV (h ▸ hbV)
  have hcp : c ≠ p := fun h => hpV (h ▸ hcV)
  have hAB_e : s(a, b) ∈ K.edges := K.faces_edges _ hf a (by simp) b (by simp) hab
  have hBC_e : s(b, c) ∈ K.edges := K.faces_edges _ hf b (by simp) c (by simp) hbc
  have hCA_e : s(c, a) ∈ K.edges := K.faces_edges _ hf c (by simp) a (by simp) hac.symm
  -- None of the new edges/faces are in K:
  have hp_not_e : ∀ x : Pt, s(x, p) ∉ K.edges := fun x h => hpV (K.edges_sub _ h p (Sym2.mem_mk_right x p))
  have hp_not_f : ∀ x y : Pt, ({x, y, p} : Finset Pt) ∉ K.faces := fun x y h => hpV (K.faces_sub _ h (by simp))
  -- Disjointness helper for any set S disjoint from faceInt {a, b, c}:
  have hsub_disj : ∀ {S : Set Pt}, Disjoint S (faceInt {a, b, c}) →
      p ∉ S ∧ Disjoint S (faceInt {a, b, p}) ∧ Disjoint S (faceInt {b, c, p}) ∧
      Disjoint S (faceInt {c, a, p}) ∧ Disjoint S (openSeg a p) ∧
      Disjoint S (openSeg b p) ∧ Disjoint S (openSeg c p) := by
    intro S hS
    rw [hop_eq] at hS
    refine ⟨fun hpS => Set.disjoint_left.mp hS hpS (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))),
      hS.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))),
      hS.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
      hS.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))),
      hS.mono_right (fun _ h => Or.inl (Or.inl (Or.inr h))),
      hS.mono_right (fun _ h => Or.inl (Or.inr h)),
      hS.mono_right (fun _ h => Or.inr h)⟩
  -- Pairwise disjointness among {p}, 3 openSegs, and 3 faceInts (using cross2 signs!):
  have hdisj_ap_abp : Disjoint (openSeg a p) (faceInt {a, b, p}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hp_ab).mp hq
    have h0 : cross2 p a ((1 - t) • a + t • p) = 0 := by
      unfold cross2; change (a 0 - p 0) * (((1 - t) * a 1 + t * p 1) - p 1) -
        (a 1 - p 1) * (((1 - t) * a 0 + t * p 0) - p 0) = 0; ring
    linarith [h.2.1]
  have hdisj_bp_abp : Disjoint (openSeg b p) (faceInt {a, b, p}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hp_ab).mp hq
    have h0 : cross2 b p ((1 - t) • b + t • p) = 0 := by
      unfold cross2; change (p 0 - b 0) * (((1 - t) * b 1 + t * p 1) - b 1) -
        (p 1 - b 1) * (((1 - t) * b 0 + t * p 0) - b 0) = 0; ring
    linarith [h.1]
  have hdisj_cp_abp : Disjoint (openSeg c p) (faceInt {a, b, p}) := by
    rw [Set.disjoint_left]; intro q hq1 hq2
    have h1 := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_bc ⊢; linarith : 0 < cross2 c p b)).mp hq1
    have h2 := (mem_faceInt_iff_cross2 hp_ab).mp hq2
    have hr : cross2 b c p * cross2 a p q + cross2 c a p * cross2 b p q + cross2 a b p * cross2 c p q = 0 := by
      unfold cross2; ring
    have hsym : cross2 a p q = -cross2 p a q := by unfold cross2; ring
    have hcp0 : cross2 c p q = 0 := h1.1
    -- cross2 a p q < 0, cross2 b p q > 0, cross2 c p q = 0 ⇒ cross2 p b q < 0, contradicting h1.2.1!
    have hpb : cross2 p b q = -cross2 b p q := by unfold cross2; ring
    linarith [h1.2.1, h2.1]
  have hdisj_bp_bcp : Disjoint (openSeg b p) (faceInt {b, c, p}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hp_bc).mp hq
    have h0 : cross2 p b ((1 - t) • b + t • p) = 0 := by
      unfold cross2; change (b 0 - p 0) * (((1 - t) * b 1 + t * p 1) - p 1) -
        (b 1 - p 1) * (((1 - t) * b 0 + t * p 0) - p 0) = 0; ring
    linarith [h.2.1]
  have hdisj_cp_bcp : Disjoint (openSeg c p) (faceInt {b, c, p}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hp_bc).mp hq
    have h0 : cross2 c p ((1 - t) • c + t • p) = 0 := by
      unfold cross2; change (p 0 - c 0) * (((1 - t) * c 1 + t * p 1) - c 1) -
        (p 1 - c 1) * (((1 - t) * c 0 + t * p 0) - c 0) = 0; ring
    linarith [h.1]
  have hdisj_ap_bcp : Disjoint (openSeg a p) (faceInt {b, c, p}) := by
    rw [Set.disjoint_left]; intro q hq1 hq2
    have h1 := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_ca ⊢; linarith : 0 < cross2 a p c)).mp hq1
    have h2 := (mem_faceInt_iff_cross2 hp_bc).mp hq2
    have hpc : cross2 p c q = -cross2 c p q := by unfold cross2; ring
    linarith [h1.2.1, h2.1]
  have hdisj_cp_cap : Disjoint (openSeg c p) (faceInt {c, a, p}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hp_ca).mp hq
    have h0 : cross2 p c ((1 - t) • c + t • p) = 0 := by
      unfold cross2; change (c 0 - p 0) * (((1 - t) * c 1 + t * p 1) - p 1) -
        (c 1 - p 1) * (((1 - t) * c 0 + t * p 0) - p 0) = 0; ring
    linarith [h.2.1]
  have hdisj_ap_cap : Disjoint (openSeg a p) (faceInt {c, a, p}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hp_ca).mp hq
    have h0 : cross2 a p ((1 - t) * a 0 + t * p 0 |> fun _ => (1 - t) • a + t • p) = 0 := by
      unfold cross2; change (p 0 - a 0) * (((1 - t) * a 1 + t * p 1) - a 1) -
        (p 1 - a 1) * (((1 - t) * a 0 + t * p 0) - a 0) = 0; ring
    linarith [h.1]
  have hdisj_bp_cap : Disjoint (openSeg b p) (faceInt {c, a, p}) := by
    rw [Set.disjoint_left]; intro q hq1 hq2
    have h1 := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_ab ⊢; linarith : 0 < cross2 b p a)).mp hq1
    have h2 := (mem_faceInt_iff_cross2 hp_ca).mp hq2
    have hpa : cross2 p a q = -cross2 a p q := by unfold cross2; ring
    linarith [h1.2.1, h2.1]
  have hdisj_abp_bcp : Disjoint (faceInt {a, b, p}) (faceInt {b, c, p}) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_faceInt_iff_cross2 hp_ab).mp h1
    have h2' := (mem_faceInt_iff_cross2 hp_bc).mp h2
    have hsym : cross2 b p q = -cross2 p b q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hdisj_bcp_cap : Disjoint (faceInt {b, c, p}) (faceInt {c, a, p}) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_faceInt_iff_cross2 hp_bc).mp h1
    have h2' := (mem_faceInt_iff_cross2 hp_ca).mp h2
    have hsym : cross2 c p q = -cross2 p c q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hdisj_cap_abp : Disjoint (faceInt {c, a, p}) (faceInt {a, b, p}) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_faceInt_iff_cross2 hp_ca).mp h1
    have h2' := (mem_faceInt_iff_cross2 hp_ab).mp h2
    have hsym : cross2 a p q = -cross2 p a q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hdisj_ap_bp : Disjoint (openSeg a p) (openSeg b p) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_ca ⊢; linarith : 0 < cross2 a p c)).mp h1
    have h2' := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_ab ⊢; linarith : 0 < cross2 b p a)).mp h2
    have hpa : cross2 p a q = -cross2 a p q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hdisj_bp_cp : Disjoint (openSeg b p) (openSeg c p) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_ab ⊢; linarith : 0 < cross2 b p a)).mp h1
    have h2' := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_bc ⊢; linarith : 0 < cross2 c p b)).mp h2
    have hpb : cross2 p b q = -cross2 b p q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hdisj_cp_ap : Disjoint (openSeg c p) (openSeg a p) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_bc ⊢; linarith : 0 < cross2 c p b)).mp h1
    have h2' := (mem_openSeg_iff_cross2 (by unfold cross2 at hp_ca ⊢; linarith : 0 < cross2 a p c)).mp h2
    have hpc : cross2 p c q = -cross2 c p q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hp_not_seg : ∀ x : Pt, x ≠ p → p ∉ openSeg x p := by
    rintro x hxp ⟨t, ht0, ht1, heq⟩
    apply hxp; apply pt_ext
    · have h0 := congrArg (fun q : Pt => q 0) heq; change p 0 = (1 - t) * x 0 + t * p 0 at h0; nlinarith only [h0, ht1]
    · have h1 := congrArg (fun q : Pt => q 1) heq; change p 1 = (1 - t) * x 1 + t * p 1 at h1; nlinarith only [h1, ht1]
  have hp_not_fint : ∀ x y : Pt, 0 < cross2 x y p → p ∉ faceInt ({x, y, p} : Finset Pt) := by
    intro x y hxy hmem
    have h := (mem_faceInt_iff_cross2 hxy).mp hmem
    have h0 : cross2 y p p = 0 := by unfold cross2; ring
    linarith [h.1]
  have hcr_perm : ∀ {x y z x' y' z' : Pt}, ({x, y, z} : Finset Pt) = {x', y', z'} →
      x ≠ y → x ≠ z → y ≠ z → x' ≠ y' → x' ≠ z' → y' ≠ z' →
      cross2 x' y' z' ≠ 0 → cross2 x y z ≠ 0 := by
    intro x y z x' y' z' h e1 e2 e3 f1 f2 f3 hnz
    have hx : x ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hy : y ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hz : z ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3
            | exact absurd rfl f1 | exact absurd rfl f2 | exact absurd rfl f3
            | (intro h0; apply hnz; unfold cross2 at h0 ⊢; linarith)
  set F_rem := K.faces.erase {a, b, c}
  have hK0_ex : ∃ K0 : PlanarComplex (insert p V),
      K0.edges = insert s(a, p) (insert s(b, p) (insert s(c, p) K.edges)) ∧
      K0.faces = insert {a, b, p} (insert {b, c, p} (insert {c, a, p} F_rem)) := by
    refine ⟨{
      edges := insert s(a, p) (insert s(b, p) (insert s(c, p) K.edges))
      faces := insert {a, b, p} (insert {b, c, p} (insert {c, a, p} F_rem))
      edges_sub := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | h1
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [haV]
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hbV]
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hcV]
            · intro v hv; exact Finset.mem_insert_of_mem (K.edges_sub e h3 v hv)
      edges_nodiag := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | h1; · exact hap
        rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hbp
        rcases Finset.mem_insert.mp h2 with rfl | h3; · exact hcp
        exact K.edges_nodiag e h3
      faces_card := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · rw [Finset.card_insert_of_notMem (by simp [hab, hap]), Finset.card_insert_of_notMem (by simp [hbp]), Finset.card_singleton]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · rw [Finset.card_insert_of_notMem (by simp [hbc, hbp]), Finset.card_insert_of_notMem (by simp [hcp]), Finset.card_singleton]
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · rw [Finset.card_insert_of_notMem (by simp [hac.symm, hcp]), Finset.card_insert_of_notMem (by simp [hap]), Finset.card_singleton]
        exact K.faces_card g (Finset.mem_of_mem_erase h3)
      faces_sub := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [haV, hbV]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [hbV, hcV]
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [hcV, haV]
        intro v hv; exact Finset.mem_insert_of_mem (K.faces_sub g (Finset.mem_of_mem_erase h3) hv)
      faces_edges := fun g hg u hu v hv huv => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hAB_e))
          · exact Finset.mem_insert_self _ _
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hAB_e))
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact absurd rfl huv
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBC_e))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBC_e))
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact absurd rfl huv
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hCA_e))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hCA_e))
          · exact absurd rfl huv
          · exact Finset.mem_insert_self _ _
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · exact absurd rfl huv
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (K.faces_edges g (Finset.mem_of_mem_erase h3) u hu v hv huv)))
      faces_nondeg := fun x y z hg hxy hxz hyz => by
        rcases Finset.mem_insert.mp hg with heq | h1
        · exact hcr_perm heq hxy hxz hyz hab hap hbp (ne_of_gt hp_ab)
        rcases Finset.mem_insert.mp h1 with heq | h2
        · exact hcr_perm heq hxy hxz hyz hbc hbp hcp (ne_of_gt hp_bc)
        rcases Finset.mem_insert.mp h2 with heq | h3
        · exact hcr_perm heq hxy hxz hyz hac.symm hcp hap (ne_of_gt hp_ca)
        exact K.faces_nondeg x y z (Finset.mem_of_mem_erase h3) hxy hxz hyz
      disj_v_e := fun v hv e he => by
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · rcases Finset.mem_insert.mp he with rfl | h1; · exact hp_not_seg a hap
          rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hp_not_seg b hbp
          rcases Finset.mem_insert.mp h2 with rfl | h3; · exact hp_not_seg c hcp
          exact (hsub_disj (K.disj_e_f e h3 _ hf)).1
        · rcases Finset.mem_insert.mp he with rfl | h1
          · exact fun hmem => K.disj_v_f v hvV _ hf (by rw [hop_eq]; exact Or.inl (Or.inl (Or.inr hmem)))
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact fun hmem => K.disj_v_f v hvV _ hf (by rw [hop_eq]; exact Or.inl (Or.inr hmem))
          rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact fun hmem => K.disj_v_f v hvV _ hf (by rw [hop_eq]; exact Or.inr hmem)
          exact K.disj_v_e v hvV e h3
      disj_v_f := fun v hv g hg => by
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · rcases Finset.mem_insert.mp hg with rfl | h1; · exact hp_not_fint a b hp_ab
          rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hp_not_fint b c hp_bc
          rcases Finset.mem_insert.mp h2 with rfl | h3; · exact hp_not_fint c a hp_ca
          exact (hsub_disj (K.disj_f_f g (Finset.mem_of_mem_erase h3) _ hf (Finset.ne_of_mem_erase h3))).1
        · rcases Finset.mem_insert.mp hg with rfl | h1
          · exact fun hmem => K.disj_v_f v hvV _ hf (by rw [hop_eq]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem))))))
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact fun hmem => K.disj_v_f v hvV _ hf (by rw [hop_eq]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem)))))
          rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact fun hmem => K.disj_v_f v hvV _ hf (by rw [hop_eq]; exact Or.inl (Or.inl (Or.inl (Or.inr hmem))))
          exact K.disj_v_f v hvV g (Finset.mem_of_mem_erase h3)
      disj_e_e := fun e₁ h1 e₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp h2a with rfl | h2b; · exact hdisj_ap_bp
          rcases Finset.mem_insert.mp h2b with rfl | h2c; · exact hdisj_cp_ap.symm
          exact (hsub_disj (K.disj_e_f e₂ h2c _ hf)).2.2.2.2.1.symm
        · rcases Finset.mem_insert.mp h1a with rfl | h1b; · exact hdisj_ap_bp.symm
          rcases Finset.mem_insert.mp h1b with rfl | h1c; · exact hdisj_cp_ap
          exact (hsub_disj (K.disj_e_f e₁ h1c _ hf)).2.2.2.2.1
        · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact absurd rfl hne
          · rcases Finset.mem_insert.mp h2b with rfl | h2c; · exact hdisj_bp_cp
            exact (hsub_disj (K.disj_e_f e₂ h2c _ hf)).2.2.2.2.2.1.symm
          · rcases Finset.mem_insert.mp h1b with rfl | h1c; · exact hdisj_bp_cp.symm
            exact (hsub_disj (K.disj_e_f e₁ h1c _ hf)).2.2.2.2.2.1
          · rcases Finset.mem_insert.mp h1b with rfl | h1c <;> rcases Finset.mem_insert.mp h2b with rfl | h2c
            · exact absurd rfl hne
            · exact (hsub_disj (K.disj_e_f e₂ h2c _ hf)).2.2.2.2.2.2.symm
            · exact (hsub_disj (K.disj_e_f e₁ h1c _ hf)).2.2.2.2.2.2
            · exact K.disj_e_e e₁ h1c e₂ h2c hne
      disj_e_f := fun e he g hg => by
        rcases Finset.mem_insert.mp he with rfl | he1
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact hdisj_ap_abp
          rcases Finset.mem_insert.mp hg1 with rfl | hg2; · exact hdisj_ap_bcp
          rcases Finset.mem_insert.mp hg2 with rfl | hg3; · exact hdisj_ap_cap
          exact (hsub_disj (K.disj_f_f g (Finset.mem_of_mem_erase hg3) _ hf (Finset.ne_of_mem_erase hg3))).2.2.2.2.1.symm
        rcases Finset.mem_insert.mp he1 with rfl | he2
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact hdisj_bp_abp
          rcases Finset.mem_insert.mp hg1 with rfl | hg2; · exact hdisj_bp_bcp
          rcases Finset.mem_insert.mp hg2 with rfl | hg3; · exact hdisj_bp_cap
          exact (hsub_disj (K.disj_f_f g (Finset.mem_of_mem_erase hg3) _ hf (Finset.ne_of_mem_erase hg3))).2.2.2.2.2.1.symm
        rcases Finset.mem_insert.mp he2 with rfl | he3
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact hdisj_cp_abp
          rcases Finset.mem_insert.mp hg1 with rfl | hg2; · exact hdisj_cp_bcp
          rcases Finset.mem_insert.mp hg2 with rfl | hg3; · exact hdisj_cp_cap
          exact (hsub_disj (K.disj_f_f g (Finset.mem_of_mem_erase hg3) _ hf (Finset.ne_of_mem_erase hg3))).2.2.2.2.2.2.symm
        · rcases Finset.mem_insert.mp hg with rfl | hg1
          · exact (hsub_disj (K.disj_e_f e he3 _ hf)).2.1
          rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · exact (hsub_disj (K.disj_e_f e he3 _ hf)).2.2.1
          rcases Finset.mem_insert.mp hg2 with rfl | hg3
          · exact (hsub_disj (K.disj_e_f e he3 _ hf)).2.2.2.1
          exact K.disj_e_f e he3 g (Finset.mem_of_mem_erase hg3)
      disj_f_f := fun g₁ h1 g₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp h2a with rfl | h2b; · exact hdisj_abp_bcp
          rcases Finset.mem_insert.mp h2b with rfl | h2c; · exact hdisj_cap_abp.symm
          exact (hsub_disj (K.disj_f_f g₂ (Finset.mem_of_mem_erase h2c) _ hf (Finset.ne_of_mem_erase h2c))).2.1.symm
        · rcases Finset.mem_insert.mp h1a with rfl | h1b; · exact hdisj_abp_bcp.symm
          rcases Finset.mem_insert.mp h1b with rfl | h1c; · exact hdisj_cap_abp
          exact (hsub_disj (K.disj_f_f g₁ (Finset.mem_of_mem_erase h1c) _ hf (Finset.ne_of_mem_erase h1c))).2.1
        · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact absurd rfl hne
          · rcases Finset.mem_insert.mp h2b with rfl | h2c; · exact hdisj_bcp_cap
            exact (hsub_disj (K.disj_f_f g₂ (Finset.mem_of_mem_erase h2c) _ hf (Finset.ne_of_mem_erase h2c))).2.2.1.symm
          · rcases Finset.mem_insert.mp h1b with rfl | h1c; · exact hdisj_bcp_cap.symm
            exact (hsub_disj (K.disj_f_f g₁ (Finset.mem_of_mem_erase h1c) _ hf (Finset.ne_of_mem_erase h1c))).2.2.1
          · rcases Finset.mem_insert.mp h1b with rfl | h1c <;> rcases Finset.mem_insert.mp h2b with rfl | h2c
            · exact absurd rfl hne
            · exact (hsub_disj (K.disj_f_f g₂ (Finset.mem_of_mem_erase h2c) _ hf (Finset.ne_of_mem_erase h2c))).2.2.2.1.symm
            · exact (hsub_disj (K.disj_f_f g₁ (Finset.mem_of_mem_erase h1c) _ hf (Finset.ne_of_mem_erase h1c))).2.2.2.1
            · exact K.disj_f_f g₁ (Finset.mem_of_mem_erase h1c) g₂ (Finset.mem_of_mem_erase h2c) hne }, rfl, rfl⟩
  obtain ⟨K0, hK0_edges, hK0_faces⟩ := hK0_ex
  -- Distinctness of the 3 new faces:
  have hf_ne12 : ({a, b, p} : Finset Pt) ≠ {b, c, p} := by
    intro h; have ha : a ∈ ({b, c, p} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> [exact hab rfl; exact hac rfl; exact hap rfl]
  have hf_ne13 : ({a, b, p} : Finset Pt) ≠ {c, a, p} := by
    intro h; have hb : b ∈ ({c, a, p} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> [exact hbc rfl; exact hab rfl; exact hbp rfl]
  have hf_ne23 : ({b, c, p} : Finset Pt) ≠ {c, a, p} := by
    intro h; have hb : b ∈ ({c, a, p} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> [exact hbc rfl; exact hab rfl; exact hbp rfl]
  -- Check covering:
  have hcov : ∀ x : Pt, x ∈ K.region ↔ ∃ g ∈ K0.faces, x ∈ closedTri g := by
    intro x; rw [K.covers x, hK0_faces]
    constructor
    · rintro ⟨g, hg, hgx⟩
      by_cases hgf : g = {a, b, c}
      · subst hgf; rw [hcl_eq] at hgx
        rcases hgx with (h1 | h2) | h3
        · exact ⟨{a, b, p}, Finset.mem_insert_self _ _, h1⟩
        · exact ⟨{b, c, p}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h2⟩
        · exact ⟨{c, a, p}, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h3⟩
      · exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hgf, hg⟩))), hgx⟩
    · rintro ⟨g, hg, hgx⟩
      rcases Finset.mem_insert.mp hg with rfl | h1
      · exact ⟨{a, b, c}, hf, by rw [hcl_eq]; exact Or.inl (Or.inl hgx)⟩
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact ⟨{a, b, c}, hf, by rw [hcl_eq]; exact Or.inl (Or.inr hgx)⟩
      rcases Finset.mem_insert.mp h2 with rfl | h3
      · exact ⟨{a, b, c}, hf, by rw [hcl_eq]; exact Or.inr hgx⟩
      exact ⟨g, Finset.mem_of_mem_erase h3, hgx⟩
  -- Edge incidences: new edges have inc = 2, old edges keep exact same inc!
  have hinc_new : edgeInc K0 s(a, p) = 2 ∧ edgeInc K0 s(b, p) = 2 ∧ edgeInc K0 s(c, p) = 2 := by
    refine ⟨?_, ?_, ?_⟩
    · have h : incFaces K0 s(a, p) = {{a, b, p}, {c, a, p}} := by
        ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | hg, hall⟩
          · exact Or.inl rfl
          · exfalso; have ha := hall a (Sym2.mem_mk_left a p)
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl <;> [exact hab rfl; exact hac rfl; exact hap rfl]
          · exact Or.inr rfl
          · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase hg) (hall p (Sym2.mem_mk_right a p)))
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
      unfold edgeInc; rw [h, Finset.card_pair hf_ne13]
    · have h : incFaces K0 s(b, p) = {{a, b, p}, {b, c, p}} := by
        ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | hg, hall⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; have hb := hall b (Sym2.mem_mk_left b p)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl <;> [exact hbc rfl; exact hab rfl; exact hbp rfl]
          · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase hg) (hall p (Sym2.mem_mk_right b p)))
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          · exact ⟨Or.inr (Or.inl rfl), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
      unfold edgeInc; rw [h, Finset.card_pair hf_ne12]
    · have h : incFaces K0 s(c, p) = {{b, c, p}, {c, a, p}} := by
        ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | hg, hall⟩
          · exfalso; have hc := hall c (Sym2.mem_mk_left c p)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl <;> [exact hac rfl; exact hbc rfl; exact hcp rfl]
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase hg) (hall p (Sym2.mem_mk_right c p)))
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
      unfold edgeInc; rw [h, Finset.card_pair hf_ne23]
  have hinc_old : ∀ e ∈ K.edges, edgeInc K0 e = edgeInc K.toPlanarComplex e := by
    intro e he
    have hp_not_in_e : p ∉ e := fun h => hpV (K.edges_sub e he p h)
    have hfilt_K : incFaces K.toPlanarComplex e =
        (F_rem.filter (fun g => ∀ v ∈ e, v ∈ g)) ∪
        (({({a, b, c} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)) := by
      ext g; simp only [incFaces, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, F_rem, Finset.mem_erase]
      by_cases hgf : g = {a, b, c} <;> simp [hgf, hf]
    have hfilt_K0 : incFaces K0 e =
        (F_rem.filter (fun g => ∀ v ∈ e, v ∈ g)) ∪
        (({({a, b, p} : Finset Pt), {b, c, p}, {c, a, p}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)) := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hdisj_K : Disjoint (F_rem.filter (fun g => ∀ v ∈ e, v ∈ g))
        (({({a, b, c} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      simp only [Finset.mem_filter, Finset.mem_singleton, F_rem, Finset.mem_erase] at h1 h2
      exact h1.1.1 h2.1
    have hdisj_K0 : Disjoint (F_rem.filter (fun g => ∀ v ∈ e, v ∈ g))
        (({({a, b, p} : Finset Pt), {b, c, p}, {c, a, p}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, F_rem, Finset.mem_erase] at h1 h2
      rcases h2.1 with rfl | rfl | rfl <;> exact hp_not_f _ _ h1.1.2
    have hcard_eq : (({({a, b, p} : Finset Pt), {b, c, p}, {c, a, p}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)).card =
        (({({a, b, c} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)).card := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := fun h => K.edges_nodiag s(u, v) he (by subst h; rfl)
        have hup : u ≠ p := fun h => hp_not_in_e (h ▸ Sym2.mem_mk_left u v)
        have hvp : v ≠ p := fun h => hp_not_in_e (h ▸ Sym2.mem_mk_right u v)
        have hsub_ab : (∀ w ∈ s(u, v), w ∈ ({a, b, p} : Finset Pt)) ↔ s(u, v) = s(a, b) := by
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, hup, hvp, or_false]
          constructor
          · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> first | exact absurd rfl huv | simp
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        have hsub_bc : (∀ w ∈ s(u, v), w ∈ ({b, c, p} : Finset Pt)) ↔ s(u, v) = s(b, c) := by
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, hup, hvp, or_false]
          constructor
          · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> first | exact absurd rfl huv | simp
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        have hsub_ca : (∀ w ∈ s(u, v), w ∈ ({c, a, p} : Finset Pt)) ↔ s(u, v) = s(c, a) := by
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, hup, hvp, or_false]
          constructor
          · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> first | exact absurd rfl huv | simp
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        have hsub_abc : (∀ w ∈ s(u, v), w ∈ ({a, b, c} : Finset Pt)) ↔
            s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) ∨ s(u, v) = s(c, a) := by
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | exact absurd rfl huv | simp
          · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp
        have hne1 : s(a, b) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact hac h]
        have hne2 : s(a, b) ≠ s(c, a) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hac h; exact hbc h]
        have hne3 : s(b, c) ≠ s(c, a) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hbc h; exact hab h.symm]
        by_cases h1 : s(u, v) = s(a, b)
        · have hL : (({({a, b, p} : Finset Pt), {b, c, p}, {c, a, p}} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{a, b, p}} := by
            ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hw⟩
              · rfl
              · exact absurd (h1.symm.trans (hsub_bc.mp hw)) hne1
              · exact absurd (h1.symm.trans (hsub_ca.mp hw)) hne2
            · rintro rfl; exact ⟨Or.inl rfl, hsub_ab.mpr h1⟩
          have hR : (({({a, b, c} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{a, b, c}} := by
            ext g; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hsub_abc.mpr (Or.inl h1)⟩⟩
          rw [hL, hR]; simp
        · by_cases h2 : s(u, v) = s(b, c)
          · have hL : (({({a, b, p} : Finset Pt), {b, c, p}, {c, a, p}} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{b, c, p}} := by
              ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hw⟩
                · exact absurd (h2.symm.trans (hsub_ab.mp hw)) hne1.symm
                · rfl
                · exact absurd (h2.symm.trans (hsub_ca.mp hw)) hne3
              · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hsub_bc.mpr h2⟩
            have hR : (({({a, b, c} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{a, b, c}} := by
              ext g; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hsub_abc.mpr (Or.inr (Or.inl h2))⟩⟩
            rw [hL, hR]; simp
          · by_cases h3 : s(u, v) = s(c, a)
            · have hL : (({({a, b, p} : Finset Pt), {b, c, p}, {c, a, p}} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{c, a, p}} := by
                ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hw⟩
                  · exact absurd (h3.symm.trans (hsub_ab.mp hw)) hne2.symm
                  · exact absurd (h3.symm.trans (hsub_bc.mp hw)) hne3.symm
                  · rfl
                · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hsub_ca.mpr h3⟩
              have hR : (({({a, b, c} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{a, b, c}} := by
                ext g; simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hsub_abc.mpr (Or.inr (Or.inr h3))⟩⟩
              rw [hL, hR]; simp
            · have hL : (({({a, b, p} : Finset Pt), {b, c, p}, {c, a, p}} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = ∅ := by
                ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                rintro (rfl | rfl | rfl) hw
                · exact h1 (hsub_ab.mp hw)
                · exact h2 (hsub_bc.mp hw)
                · exact h3 (hsub_ca.mp hw)
              have hR : (({({a, b, c} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = ∅ := by
                ext g; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                rintro rfl hw
                rcases hsub_abc.mp hw with h | h | h <;> [exact h1 h; exact h2 h; exact h3 h]
              rw [hL, hR]
    unfold edgeInc
    rw [hfilt_K0, hfilt_K, Finset.card_union_of_disjoint hdisj_K0,
        Finset.card_union_of_disjoint hdisj_K, hcard_eq]
  have hinc : ∀ e ∈ K0.edges, edgeInc K0 e = 1 ∨ edgeInc K0 e = 2 := by
    intro e he
    rw [hK0_edges] at he
    rcases Finset.mem_insert.mp he with rfl | h1; · exact Or.inr hinc_new.1
    rcases Finset.mem_insert.mp h1 with rfl | h2; · exact Or.inr hinc_new.2.1
    rcases Finset.mem_insert.mp h2 with rfl | h3; · exact Or.inr hinc_new.2.2
    rw [hinc_old e h3]; exact K.inc_one_or_two e h3
  have hbdry_eq : K0.edges.filter (fun e => edgeInc K0 e = 1) = K.bdryEdges := by
    ext e; simp only [DiskTri.bdryEdges, Finset.mem_filter, hK0_edges]
    constructor
    · rintro ⟨he, h1⟩
      rcases Finset.mem_insert.mp he with rfl | ha; · omega
      rcases Finset.mem_insert.mp ha with rfl | hb; · omega
      rcases Finset.mem_insert.mp hb with rfl | hc; · omega
      exact ⟨hc, by rwa [← hinc_old e hc]⟩
    · rintro ⟨he, h1⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)),
        by rwa [hinc_old e he]⟩
  have hF_card : K0.faces.card = K.faces.card + 2 := by
    rw [hK0_faces]
    have h1 : ({c, a, p} : Finset Pt) ∉ F_rem := fun h => hp_not_f c a (Finset.mem_of_mem_erase h)
    have h2 : ({b, c, p} : Finset Pt) ∉ insert {c, a, p} F_rem := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hf_ne23, fun h => hp_not_f b c (Finset.mem_of_mem_erase h)⟩
    have h3 : ({a, b, p} : Finset Pt) ∉ insert {b, c, p} (insert {c, a, p} F_rem) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hf_ne12, hf_ne13, fun h => hp_not_f a b (Finset.mem_of_mem_erase h)⟩
    rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h1]
    have hcer : F_rem.card + 1 = K.faces.card := Finset.card_erase_add_one hf
    omega
  have heuler : (K0.faces.card : ℝ) + ((K0.edges.filter (fun e => edgeInc K0 e = 1)).card : ℝ) =
      2 * ((insert p V).card : ℝ) - 2 := by
    rw [hF_card, hbdry_eq, Finset.card_insert_of_notMem hpV]
    have he := K.euler
    unfold DiskTri.bdryEdges
    push_cast; linarith
  let K' : DiskTri (insert p V) := ⟨K0, K.region, hcov, hinc, heuler⟩
  refine ⟨K', rfl, hbdry_eq, ?_, ?_⟩
  · -- Total normalized area preserved:
    unfold DiskTri.totalNormArea
    change ∑ g ∈ K0.faces, faceNormArea g = ∑ g ∈ K.faces, faceNormArea g
    rw [hK0_faces]
    have h1 : ({c, a, p} : Finset Pt) ∉ F_rem := fun h => hp_not_f c a (Finset.mem_of_mem_erase h)
    have h2 : ({b, c, p} : Finset Pt) ∉ insert {c, a, p} F_rem := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hf_ne23, fun h => hp_not_f b c (Finset.mem_of_mem_erase h)⟩
    have h3 : ({a, b, p} : Finset Pt) ∉ insert {b, c, p} (insert {c, a, p} F_rem) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hf_ne12, hf_ne13, fun h => hp_not_f a b (Finset.mem_of_mem_erase h)⟩
    rw [Finset.sum_insert h3, Finset.sum_insert h2, Finset.sum_insert h1,
        ← Finset.add_sum_erase K.faces faceNormArea hf]
    rw [faceNormArea_triple' hab hap hbp, faceNormArea_triple' hbc hbp hcp,
        faceNormArea_triple' hac.symm hcp hap, faceNormArea_triple' hab hac hbc]
    have hadd : normArea a b p + normArea b c p + normArea c a p = normArea a b c := by
      unfold normArea triArea
      rw [abs_of_pos hp_ab, abs_of_pos hp_bc, abs_of_pos hp_ca, abs_of_pos hcr]
      have hsum_c : cross2 a b p + cross2 b c p + cross2 c a p = cross2 a b c := by unfold cross2; ring
      rw [← hsum_c]; ring
    linarith
  · unfold DiskTri.totalPerim; rw [show K'.bdryEdges = K.bdryEdges from hbdry_eq]

end Conjectures.ArxivProblems.TriangularMinusOneAux
