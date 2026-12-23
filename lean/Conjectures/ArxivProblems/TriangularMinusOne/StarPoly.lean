import Conjectures.ArxivProblems.TriangularMinusOne.StarPolyEar

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Zero-topology triangulation of strictly star-shaped polygons (`triangulate_star_poly`) for
Section 2 of G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-- Transport a `DiskTri V₁` along a vertex-set equality `V₁ = V₂`, preserving all fields. -/
private lemma transport_diskTri {V₁ V₂ : Finset Pt} (hV : V₁ = V₂) (K : DiskTri V₁) :
    ∃ K' : DiskTri V₂,
      K'.bdryEdges = K.bdryEdges ∧
      K'.region = K.region ∧
      K'.totalNormArea = K.totalNormArea ∧
      K'.totalPerim = K.totalPerim := by
  subst hV
  exact ⟨K, rfl, rfl, rfl, rfl⟩

private lemma closedTri_swap12 (a b c : Pt) :
    closedTri ({a, b, c} : Finset Pt) = closedTri ({b, a, c} : Finset Pt) := by
  unfold closedTri; congr 1; ext q; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma closedTri_swap23 (a b c : Pt) :
    closedTri ({a, b, c} : Finset Pt) = closedTri ({a, c, b} : Finset Pt) := by
  unfold closedTri; congr 1; ext q; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma closedTri_cyc (a b c : Pt) :
    closedTri ({a, b, c} : Finset Pt) = closedTri ({c, a, b} : Finset Pt) := by
  unfold closedTri; congr 1; ext q; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Abstract 4-gon region identity: if `M` sees all four CCW sides of `(v0, v1, v2, v3)` positively
and the diagonal `v0 v2` splits the quad into two CCW triangles, then the union of the two fan
triangles equals the union of the four star triangles around `M`. -/
private lemma quad4_region_eq {M v0 v1 v2 v3 : Pt}
    (hc0 : (0 : ℝ) < cross2 M v0 v1) (hc1 : (0 : ℝ) < cross2 M v1 v2)
    (hc2 : (0 : ℝ) < cross2 M v2 v3) (hc3 : (0 : ℝ) < cross2 M v3 v0)
    (hf012 : (0 : ℝ) < cross2 v0 v1 v2) (hf023 : (0 : ℝ) < cross2 v0 v2 v3) :
    closedTri ({v0, v1, v2} : Finset Pt) ∪ closedTri ({v0, v2, v3} : Finset Pt) =
      closedTri ({M, v0, v1} : Finset Pt) ∪ closedTri ({M, v1, v2} : Finset Pt) ∪
      closedTri ({M, v2, v3} : Finset Pt) ∪ closedTri ({M, v3, v0} : Finset Pt) := by
  rcases lt_trichotomy (cross2 v0 v2 M) 0 with hlt | heq | hgt
  · have hM1 : M ∈ faceInt ({v0, v1, v2} : Finset Pt) := by
      rw [mem_faceInt_iff_cross2 hf012]
      exact ⟨by unfold cross2 at hc1 ⊢; linarith, by unfold cross2 at hlt ⊢; linarith,
        by unfold cross2 at hc0 ⊢; linarith⟩
    have hsp := (tri_split_interior hf012 hM1).2.1
    have hq := closedTri_quad_union_eq (a := v0) (b := v2) (c := v3) (d := M)
      (by unfold cross2 at hf023 ⊢; linarith) hlt
      (by unfold cross2 at hc3 ⊢; linarith) (by unfold cross2 at hc2 ⊢; linarith)
    rw [hsp, closedTri_cyc v0 v1 M, closedTri_cyc v1 v2 M, closedTri_swap12 v2 v0 M]
    rw [closedTri_swap12 v0 v3 M, closedTri_cyc v3 v0 M, closedTri_cyc v2 v3 M] at hq
    ext x; simp only [Set.mem_union]
    have hq' : (x ∈ closedTri ({v0, v2, v3} : Finset Pt) ∨ x ∈ closedTri ({v0, v2, M} : Finset Pt)) ↔
        (x ∈ closedTri ({M, v3, v0} : Finset Pt) ∨ x ∈ closedTri ({M, v2, v3} : Finset Pt)) :=
      eq_iff_iff.mp (by simpa only [Set.mem_union] using congrArg (fun S : Set Pt => x ∈ S) hq)
    constructor
    · rintro (((h1 | h2) | h3) | h4)
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · rcases hq'.mp (Or.inr h3) with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rcases hq'.mp (Or.inl h4) with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
    · rintro (((h1 | h2) | h3) | h4)
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · rcases hq'.mpr (Or.inr h3) with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rcases hq'.mpr (Or.inl h4) with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
  · have hMseg : M ∈ openSeg v0 v2 := by
      rw [mem_openSeg_iff_cross2 hf023]
      exact ⟨heq, by unfold cross2 at hc2 ⊢; linarith, by unfold cross2 at hc3 ⊢; linarith⟩
    have hMseg_rev : M ∈ openSeg v2 v0 := by
      rcases hMseg with ⟨t, ht0, ht1, hMeq⟩
      exact ⟨1 - t, by linarith, by linarith, by
        rw [hMeq]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)⟩
    have hsp1 := (tri_split_edge (a := v2) (b := v0) (c := v1) (p := M)
      (by unfold cross2 at hf012 ⊢; linarith) hMseg_rev).2.1
    have hsp2 := (tri_split_edge (a := v0) (b := v2) (c := v3) (p := M) hf023 hMseg).2.1
    rw [closedTri_cyc v0 v1 v2, hsp1, hsp2, closedTri_swap12 v2 M v1, closedTri_swap23 M v2 v1,
        closedTri_swap12 v0 M v3, closedTri_swap23 M v0 v3]
    ext x; simp only [Set.mem_union]; tauto
  · have hM2 : M ∈ faceInt ({v0, v2, v3} : Finset Pt) := by
      rw [mem_faceInt_iff_cross2 hf023]
      exact ⟨by unfold cross2 at hc2 ⊢; linarith, by unfold cross2 at hc3 ⊢; linarith, hgt⟩
    have hsp := (tri_split_interior hf023 hM2).2.1
    have hq := closedTri_quad_union_eq (a := v2) (b := v0) (c := v1) (d := M)
      (by unfold cross2 at hf012 ⊢; linarith) (by unfold cross2 at hgt ⊢; linarith)
      (by unfold cross2 at hc1 ⊢; linarith) (by unfold cross2 at hc0 ⊢; linarith)
    rw [hsp, closedTri_swap12 v0 v2 M, closedTri_cyc v2 v3 M, closedTri_cyc v3 v0 M]
    rw [closedTri_cyc v2 v0 v1, closedTri_cyc v1 v2 v0, closedTri_swap12 v2 v1 M,
        closedTri_cyc v1 v2 M, closedTri_cyc v0 v1 M] at hq
    ext x; simp only [Set.mem_union]
    have hq' : (x ∈ closedTri ({v0, v1, v2} : Finset Pt) ∨ x ∈ closedTri ({v2, v0, M} : Finset Pt)) ↔
        (x ∈ closedTri ({M, v1, v2} : Finset Pt) ∨ x ∈ closedTri ({M, v0, v1} : Finset Pt)) :=
      eq_iff_iff.mp (by simpa only [Set.mem_union] using congrArg (fun S : Set Pt => x ∈ S) hq)
    constructor
    · rintro (h0 | ((h1 | h2) | h3))
      · rcases hq'.mp (Or.inl h0) with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl h))
      · rcases hq'.mp (Or.inr h1) with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    · rintro (((h0 | h1) | h2) | h3)
      · rcases hq'.mpr (Or.inr h0) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
      · rcases hq'.mpr (Or.inl h1) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h2))
      · exact Or.inr (Or.inr h3)

/-- Base case `Q.length = 3` of `triangulate_star_poly`. -/
private lemma starPoly_tri_base3 {M : Pt} {Q : List Pt} (hs : StarPoly M Q) (hm3 : Q.length = 3) :
    ∃ K : DiskTri Q.toFinset,
      K.bdryEdges = polyEdgeSet Q ∧
      K.region = starRegion M Q ∧
      (∀ v ∈ Q.toFinset, v ∈ K.region) ∧
      K.totalNormArea = 4 * polySignedArea Q / Real.sqrt 3 ∧
      K.totalPerim = polyPerim Q := by
  have h3 : 3 ≤ Q.length := hs.len_ge
  have hc0 : (0 : ℝ) < cross2 M (Q[0]'(by omega)) (Q[1]'(by omega)) := by
    have h := hs.ccw ⟨0, by omega⟩
    have hn : (nextFin (⟨0, by omega⟩ : Fin Q.length)).val = 1 := by dsimp only [nextFin]; rw [hm3]
    rwa [show Q[nextFin (⟨0, by omega⟩ : Fin Q.length)] = Q[1]'(by omega) from list_get_eq hn] at h
  have hc1 : (0 : ℝ) < cross2 M (Q[1]'(by omega)) (Q[2]'(by omega)) := by
    have h := hs.ccw ⟨1, by omega⟩
    have hn : (nextFin (⟨1, by omega⟩ : Fin Q.length)).val = 2 := by dsimp only [nextFin]; rw [hm3]
    rwa [show Q[nextFin (⟨1, by omega⟩ : Fin Q.length)] = Q[2]'(by omega) from list_get_eq hn] at h
  have hc2 : (0 : ℝ) < cross2 M (Q[2]'(by omega)) (Q[0]'(by omega)) := by
    have h := hs.ccw ⟨2, by omega⟩
    have hn : (nextFin (⟨2, by omega⟩ : Fin Q.length)).val = 0 := by dsimp only [nextFin]; rw [hm3]
    rwa [show Q[nextFin (⟨2, by omega⟩ : Fin Q.length)] = Q[0]'(by omega) from list_get_eq hn] at h
  have hcr012 : (0 : ℝ) < cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[2]'(by omega)) := by
    have h : cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[2]'(by omega)) =
        cross2 M (Q[0]'(by omega)) (Q[1]'(by omega)) +
        cross2 M (Q[1]'(by omega)) (Q[2]'(by omega)) +
        cross2 M (Q[2]'(by omega)) (Q[0]'(by omega)) := by unfold cross2; ring
    linarith
  obtain ⟨K, hbd, hreg, hVr, harea, hper⟩ := fan_triangulate_from_v0 h3 hs.nodup (fun i j hi hij hj => by
    have : i = 1 ∧ j = 2 := by omega
    rcases this with ⟨rfl, rfl⟩; exact hcr012)
  refine ⟨K, hbd, ?_, hVr, harea, hper⟩
  rw [hreg]
  have hM_int : M ∈ faceInt ({Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega)} : Finset Pt) := by
    rw [mem_faceInt_iff_cross2 hcr012]
    refine ⟨?_, ?_, ?_⟩
    · have : cross2 (Q[1]'(by omega)) (Q[2]'(by omega)) M = cross2 M (Q[1]'(by omega)) (Q[2]'(by omega)) := by
        unfold cross2; ring
      linarith
    · have : cross2 (Q[2]'(by omega)) (Q[0]'(by omega)) M = cross2 M (Q[2]'(by omega)) (Q[0]'(by omega)) := by
        unfold cross2; ring
      linarith
    · have : cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) M = cross2 M (Q[0]'(by omega)) (Q[1]'(by omega)) := by
        unfold cross2; ring
      linarith
  have hsplit := (tri_split_interior hcr012 hM_int).2.1
  ext x; simp only [starRegion, Set.mem_iUnion]
  have hL : (∃ i : Fin (Q.length - 2), x ∈ closedTri ({Q[0], Q[i.val + 1]'(by omega), Q[i.val + 2]'(by omega)} : Finset Pt)) ↔
      x ∈ closedTri ({Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega)} : Finset Pt) := by
    constructor
    · rintro ⟨i, hi⟩; have hi0 : i.val = 0 := by omega
      rw [show Q[i.val + 1]'(by omega) = Q[1]'(by omega) from list_get_eq (by omega),
          show Q[i.val + 2]'(by omega) = Q[2]'(by omega) from list_get_eq (by omega)] at hi
      exact hi
    · intro hx; exact ⟨⟨0, by omega⟩, hx⟩
  rw [hL, hsplit]
  simp only [Set.mem_union]
  have hswap : ∀ a b : Pt, closedTri ({a, b, M} : Finset Pt) = closedTri ({M, a, b} : Finset Pt) := fun a b => by
    unfold closedTri; congr 1; ext y; simp; tauto
  rw [hswap, hswap, hswap]
  constructor
  · rintro ((h0 | h1) | h2)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hn : (nextFin (⟨0, by omega⟩ : Fin Q.length)).val = 1 := by dsimp only [nextFin]; rw [hm3]
      rwa [show Q[nextFin (⟨0, by omega⟩ : Fin Q.length)] = Q[1]'(by omega) from list_get_eq hn]
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have hn : (nextFin (⟨1, by omega⟩ : Fin Q.length)).val = 2 := by dsimp only [nextFin]; rw [hm3]
      rwa [show Q[nextFin (⟨1, by omega⟩ : Fin Q.length)] = Q[2]'(by omega) from list_get_eq hn]
    · refine ⟨⟨2, by omega⟩, ?_⟩
      have hn : (nextFin (⟨2, by omega⟩ : Fin Q.length)).val = 0 := by dsimp only [nextFin]; rw [hm3]
      rwa [show Q[nextFin (⟨2, by omega⟩ : Fin Q.length)] = Q[0]'(by omega) from list_get_eq hn]
  · rintro ⟨i, hi⟩
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · left; left
      have hn : (nextFin i).val = 1 := by dsimp only [nextFin]; rw [h0, hm3]
      rwa [show Q[i] = Q[0]'(by omega) from list_get_eq h0,
           show Q[nextFin i] = Q[1]'(by omega) from list_get_eq hn] at hi
    · left; right
      have hn : (nextFin i).val = 2 := by dsimp only [nextFin]; rw [h1, hm3]
      rwa [show Q[i] = Q[1]'(by omega) from list_get_eq h1,
           show Q[nextFin i] = Q[2]'(by omega) from list_get_eq hn] at hi
    · right
      have hn : (nextFin i).val = 0 := by dsimp only [nextFin]; rw [h2, hm3]
      rwa [show Q[i] = Q[2]'(by omega) from list_get_eq h2,
           show Q[nextFin i] = Q[0]'(by omega) from list_get_eq hn] at hi

/-- Quad-fan case (`R.length = 4`) on an already-rotated list `R`. -/
private lemma starPoly_tri_quad4_raw {M : Pt} {R : List Pt} (hsR : StarPoly M R) (hRlen : R.length = 4)
    (hfan : ∀ (i j : ℕ) (_ : 1 ≤ i) (_ : i < j) (hj : j < R.length),
      (0 : ℝ) < cross2 (R[0]'(by omega)) (R[i]'(by omega)) (R[j]'hj)) :
    ∃ K : DiskTri R.toFinset,
      K.bdryEdges = polyEdgeSet R ∧
      K.region = starRegion M R ∧
      (∀ v ∈ R.toFinset, v ∈ K.region) ∧
      K.totalNormArea = 4 * polySignedArea R / Real.sqrt 3 ∧
      K.totalPerim = polyPerim R := by
  obtain ⟨K, hbd, hreg, hVr, harea, hper⟩ := fan_triangulate_from_v0 hsR.len_ge hsR.nodup hfan
  refine ⟨K, hbd, ?_, hVr, harea, hper⟩
  rw [hreg]
  have hc0 : (0 : ℝ) < cross2 M (R[0]'(by omega)) (R[1]'(by omega)) := by
    have h := hsR.ccw ⟨0, by omega⟩
    have hn : (nextFin (⟨0, by omega⟩ : Fin R.length)).val = 1 := by dsimp only [nextFin]; rw [hRlen]
    rwa [show R[nextFin (⟨0, by omega⟩ : Fin R.length)] = R[1]'(by omega) from list_get_eq hn] at h
  have hc1 : (0 : ℝ) < cross2 M (R[1]'(by omega)) (R[2]'(by omega)) := by
    have h := hsR.ccw ⟨1, by omega⟩
    have hn : (nextFin (⟨1, by omega⟩ : Fin R.length)).val = 2 := by dsimp only [nextFin]; rw [hRlen]
    rwa [show R[nextFin (⟨1, by omega⟩ : Fin R.length)] = R[2]'(by omega) from list_get_eq hn] at h
  have hc2 : (0 : ℝ) < cross2 M (R[2]'(by omega)) (R[3]'(by omega)) := by
    have h := hsR.ccw ⟨2, by omega⟩
    have hn : (nextFin (⟨2, by omega⟩ : Fin R.length)).val = 3 := by dsimp only [nextFin]; rw [hRlen]
    rwa [show R[nextFin (⟨2, by omega⟩ : Fin R.length)] = R[3]'(by omega) from list_get_eq hn] at h
  have hc3 : (0 : ℝ) < cross2 M (R[3]'(by omega)) (R[0]'(by omega)) := by
    have h := hsR.ccw ⟨3, by omega⟩
    have hn : (nextFin (⟨3, by omega⟩ : Fin R.length)).val = 0 := by dsimp only [nextFin]; rw [hRlen]
    rwa [show R[nextFin (⟨3, by omega⟩ : Fin R.length)] = R[0]'(by omega) from list_get_eq hn] at h
  have hf012 : (0 : ℝ) < cross2 (R[0]'(by omega)) (R[1]'(by omega)) (R[2]'(by omega)) :=
    hfan 1 2 le_rfl (by omega) (by omega)
  have hf023 : (0 : ℝ) < cross2 (R[0]'(by omega)) (R[2]'(by omega)) (R[3]'(by omega)) :=
    hfan 2 3 (by omega) (by omega) (by omega)
  let v0 := R[0]'(by omega)
  let v1 := R[1]'(by omega)
  let v2 := R[2]'(by omega)
  let v3 := R[3]'(by omega)
  have hL_eq : (⋃ i : Fin (R.length - 2), closedTri ({R[0], R[i.val + 1]'(by omega), R[i.val + 2]'(by omega)} : Finset Pt)) =
      closedTri ({v0, v1, v2} : Finset Pt) ∪ closedTri ({v0, v2, v3} : Finset Pt) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      have hic : i.val = 0 ∨ i.val = 1 := by omega
      rcases hic with h0 | h1
      · left
        rwa [show R[i.val + 1]'(by omega) = v1 from list_get_eq (by omega),
             show R[i.val + 2]'(by omega) = v2 from list_get_eq (by omega)] at hi
      · right
        rwa [show R[i.val + 1]'(by omega) = v2 from list_get_eq (by omega),
             show R[i.val + 2]'(by omega) = v3 from list_get_eq (by omega)] at hi
    · rintro (h | h)
      · exact ⟨⟨0, by omega⟩, h⟩
      · exact ⟨⟨1, by omega⟩, h⟩
  have hR_eq : starRegion M R =
      closedTri ({M, v0, v1} : Finset Pt) ∪ closedTri ({M, v1, v2} : Finset Pt) ∪
      closedTri ({M, v2, v3} : Finset Pt) ∪ closedTri ({M, v3, v0} : Finset Pt) := by
    ext x; simp only [starRegion, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      have hic : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hic with h0 | h1 | h2 | h3
      · left; left; left
        have hn : (nextFin i).val = 1 := by dsimp only [nextFin]; rw [h0, hRlen]
        rwa [show R[i] = v0 from list_get_eq h0, show R[nextFin i] = v1 from list_get_eq hn] at hi
      · left; left; right
        have hn : (nextFin i).val = 2 := by dsimp only [nextFin]; rw [h1, hRlen]
        rwa [show R[i] = v1 from list_get_eq h1, show R[nextFin i] = v2 from list_get_eq hn] at hi
      · left; right
        have hn : (nextFin i).val = 3 := by dsimp only [nextFin]; rw [h2, hRlen]
        rwa [show R[i] = v2 from list_get_eq h2, show R[nextFin i] = v3 from list_get_eq hn] at hi
      · right
        have hn : (nextFin i).val = 0 := by dsimp only [nextFin]; rw [h3, hRlen]
        rwa [show R[i] = v3 from list_get_eq h3, show R[nextFin i] = v0 from list_get_eq hn] at hi
    · rintro (((h0 | h1) | h2) | h3)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have hn : (nextFin (⟨0, by omega⟩ : Fin R.length)).val = 1 := by dsimp only [nextFin]; rw [hRlen]
        rwa [show R[nextFin (⟨0, by omega⟩ : Fin R.length)] = v1 from list_get_eq hn]
      · refine ⟨⟨1, by omega⟩, ?_⟩
        have hn : (nextFin (⟨1, by omega⟩ : Fin R.length)).val = 2 := by dsimp only [nextFin]; rw [hRlen]
        rwa [show R[nextFin (⟨1, by omega⟩ : Fin R.length)] = v2 from list_get_eq hn]
      · refine ⟨⟨2, by omega⟩, ?_⟩
        have hn : (nextFin (⟨2, by omega⟩ : Fin R.length)).val = 3 := by dsimp only [nextFin]; rw [hRlen]
        rwa [show R[nextFin (⟨2, by omega⟩ : Fin R.length)] = v3 from list_get_eq hn]
      · refine ⟨⟨3, by omega⟩, ?_⟩
        have hn : (nextFin (⟨3, by omega⟩ : Fin R.length)).val = 0 := by dsimp only [nextFin]; rw [hRlen]
        rwa [show R[nextFin (⟨3, by omega⟩ : Fin R.length)] = v0 from list_get_eq hn]
  rw [hL_eq, hR_eq]
  exact quad4_region_eq hc0 hc1 hc2 hc3 hf012 hf023

set_option maxHeartbeats 800000 in
/-- Deleting the last vertex `p = R[m - 1]` from a star-shaped polygon `R` (when `R[m-2], p, R[0]`
is an ear or collinear boundary point) yields a smaller star-shaped polygon `R' = R.take (m - 1)`
together with exact edge-set, perimeter, and signed-area relations. -/
private lemma starPoly_ear_subpoly {M : Pt} {R : List Pt} (hsR : StarPoly M R) (h4 : 4 ≤ R.length)
    (hcrM' : (0 : ℝ) < cross2 M (R[R.length - 2]'(by omega)) (R[0]'(by omega)))
    (hcrE' : (0 : ℝ) ≤ cross2 (R[R.length - 2]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega))) :
    let m := R.length
    let a := R[m - 2]'(by omega)
    let p := R[m - 1]'(by omega)
    let b := R[0]'(by omega)
    let R' := R.take (m - 1)
    StarPoly M R' ∧
    p ∉ R'.toFinset ∧
    insert p R'.toFinset = R.toFinset ∧
    s(a, b) ∈ polyEdgeSet R' ∧
    insert s(a, p) (insert s(p, b) ((polyEdgeSet R').erase s(a, b))) = polyEdgeSet R ∧
    polyPerim R = polyPerim R' - dist a b + dist a p + dist p b ∧
    2 * polySignedArea R = 2 * polySignedArea R' + cross2 a p b := by
  intro m a p b R'
  have hR'len : R'.length = m - 1 := by dsimp only [R']; rw [List.length_take]; omega
  have hR'get : ∀ (j : ℕ) (hj : j < R'.length), R'[j] = R[j]'(by omega) := fun _ _ => List.getElem_take
  have hR'getF : ∀ j : Fin R'.length, R'[j] = R[j.val]'(by omega) := fun _ => List.getElem_take
  have hR'nod : R'.Nodup := hsR.nodup.take
  have hcrM'' : (0 : ℝ) < cross2 M a b := hcrM'
  have hcrE'' : (0 : ℝ) ≤ cross2 a p b := hcrE'
  have hcr_Ma : (0 : ℝ) < cross2 M a p := by
    have h := hsR.ccw ⟨m - 2, by omega⟩
    have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
      dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    rwa [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn] at h
  have hcr_Mb : (0 : ℝ) < cross2 M p b := by
    have h := hsR.ccw ⟨m - 1, by omega⟩
    have hn : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
      dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
    rwa [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn] at h
  have hp_not_R' : p ∉ R'.toFinset := by
    intro hmem
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hmem)
    rw [hR'get j hj] at hjeq
    have hinj : (⟨j, by omega⟩ : Fin R.length) = ⟨m - 1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hsR.nodup) hjeq
    simp only [Fin.mk.injEq] at hinj; omega
  have hR'to : insert p R'.toFinset = R.toFinset := by
    ext x; simp only [Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro (rfl | hx)
      · exact List.getElem_mem _
      · exact List.mem_of_mem_take hx
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      by_cases hjl : j = m - 1
      · left; exact list_get_eq hjl
      · right; have hj' : j < R'.length := by omega
        rw [← hR'get j hj']; exact List.getElem_mem _
  have hcone_union : ∀ q : Pt,
      (0 ≤ cross2 M a q ∧ 0 ≤ cross2 M q b) ↔
      (0 ≤ cross2 M a q ∧ 0 ≤ cross2 M q p) ∨ (0 ≤ cross2 M p q ∧ 0 ≤ cross2 M q b) := by
    intro q
    have hsym : cross2 M q p = -cross2 M p q := by unfold cross2; ring
    have hid_a : cross2 M p b * cross2 M a q =
        cross2 M a p * cross2 M q b + cross2 M a b * cross2 M p q := by unfold cross2; ring
    have hid_b : cross2 M a p * cross2 M q b =
        cross2 M p b * cross2 M a q + cross2 M a b * cross2 M q p := by unfold cross2; ring
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hpq : 0 ≤ cross2 M p q
      · exact Or.inr ⟨hpq, h2⟩
      · exact Or.inl ⟨h1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by nlinarith only [hid_b, hcr_Ma, hcr_Mb, hcrM'', h1, h2]⟩
      · exact ⟨by nlinarith only [hid_a, hcr_Ma, hcr_Mb, hcrM'', h1, h2], h2⟩
  have htri_sub : faceInt ({M, a, b} : Finset Pt) ⊆
      faceInt ({M, a, p} : Finset Pt) ∪ faceInt ({M, p, b} : Finset Pt) ∪ openSeg M p := by
    intro q hq
    have h := (mem_faceInt_iff_cross2 hcrM'').mp hq
    have hid_ap : cross2 M a b * cross2 a p q =
        cross2 M a p * cross2 a b q + cross2 a p b * cross2 M a q := by unfold cross2; ring
    have hid_pb : cross2 M a b * cross2 p b q =
        cross2 M p b * cross2 a b q + cross2 a p b * cross2 M q b := by unfold cross2; ring
    have hqb_pos : 0 < cross2 M q b := by
      have hsw : cross2 M q b = cross2 b M q := by unfold cross2; ring
      linarith [h.2.1]
    have hqa_pos : 0 < cross2 M a q := h.2.2
    have hqab_pos : 0 < cross2 a b q := h.1
    have hapq_pos : 0 < cross2 a p q := by nlinarith only [hid_ap, hcrM'', hcr_Ma, hqab_pos, hcrE'', hqa_pos]
    have hpbq_pos : 0 < cross2 p b q := by nlinarith only [hid_pb, hcrM'', hcr_Mb, hqab_pos, hcrE'', hqb_pos]
    simp only [Set.mem_union]
    rcases lt_trichotomy (cross2 M p q) 0 with hlt | heq | hgt
    · left; left; rw [mem_faceInt_iff_cross2 hcr_Ma]
      refine ⟨hapq_pos, ?_, hqa_pos⟩
      have hsw : cross2 p M q = -cross2 M p q := by unfold cross2; ring
      linarith
    · right
      rw [mem_openSeg_iff_cross2 hcr_Mb]
      exact ⟨heq, hpbq_pos, h.2.1⟩
    · left; right; rw [mem_faceInt_iff_cross2 hcr_Mb]
      exact ⟨hpbq_pos, h.2.1, hgt⟩
  have hsR' : StarPoly M R' :=
    { len_ge := by omega
      nodup := hR'nod
      ccw := fun j => by
        rw [hR'getF j, hR'getF (nextFin j)]
        by_cases hjl : j.val = m - 2
        · have hn : (nextFin j).val = 0 := by
            dsimp only [nextFin]; rw [hjl, hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
          rw [show R[j.val]'(by omega) = a from list_get_eq hjl,
              show R[(nextFin j).val]'(by omega) = b from list_get_eq hn]
          exact hcrM''
        · have hjlt := j.isLt
          have hn : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have h := hsR.ccw ⟨j.val, by omega⟩
          have hnR : (nextFin (⟨j.val, by omega⟩ : Fin R.length)).val = j.val + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          rw [show R[nextFin (⟨j.val, by omega⟩ : Fin R.length)] = R[j.val + 1]'(by omega) from list_get_eq hnR] at h
          rwa [show R[(nextFin j).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn]
      disj_ray := fun j₁ j₂ hne => by
        rw [hR'getF j₁, hR'getF j₂]
        exact hsR.disj_ray ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ (fun h => hne (Fin.ext (by simpa only [Fin.mk.injEq] using h)))
      disj_ray_tri := fun j₁ j₂ => by
        rw [hR'getF j₁, hR'getF j₂, hR'getF (nextFin j₂)]
        by_cases hjl : j₂.val = m - 2
        · have hn : (nextFin j₂).val = 0 := by
            dsimp only [nextFin]; rw [hjl, hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
          rw [show R[j₂.val]'(by omega) = a from list_get_eq hjl,
              show R[(nextFin j₂).val]'(by omega) = b from list_get_eq hn]
          have hd1 := hsR.disj_ray_tri ⟨j₁.val, by omega⟩ ⟨m - 2, by omega⟩
          have hd2 := hsR.disj_ray_tri ⟨j₁.val, by omega⟩ ⟨m - 1, by omega⟩
          have hd3 := hsR.disj_ray ⟨j₁.val, by omega⟩ ⟨m - 1, by omega⟩ (fun h => by simp only [Fin.mk.injEq] at h; omega)
          have hn1 : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
            dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hn2 : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
            dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
          rw [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn1] at hd1
          rw [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn2] at hd2
          exact ((hd1.union_right hd2).union_right hd3).mono_right htri_sub
        · have hjlt := j₂.isLt
          have hn : (nextFin j₂).val = j₂.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have h := hsR.disj_ray_tri ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
          have hnR : (nextFin (⟨j₂.val, by omega⟩ : Fin R.length)).val = j₂.val + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          rw [show R[nextFin (⟨j₂.val, by omega⟩ : Fin R.length)] = R[j₂.val + 1]'(by omega) from list_get_eq hnR] at h
          rwa [show R[(nextFin j₂).val]'(by omega) = R[j₂.val + 1]'(by omega) from list_get_eq hn]
      disj_tri := fun j₁ j₂ hne => by
        rw [hR'getF j₁, hR'getF (nextFin j₁), hR'getF j₂, hR'getF (nextFin j₂)]
        have hdisj_ab : ∀ (j : ℕ) (hj : j < m - 2),
            Disjoint (faceInt ({M, R[j]'(by omega), R[j + 1]'(by omega)} : Finset Pt))
              (faceInt ({M, a, b} : Finset Pt)) := by
          intro j hj
          have hd1 := hsR.disj_tri ⟨j, by omega⟩ ⟨m - 2, by omega⟩ (fun h => by simp only [Fin.mk.injEq] at h; omega)
          have hd2 := hsR.disj_tri ⟨j, by omega⟩ ⟨m - 1, by omega⟩ (fun h => by simp only [Fin.mk.injEq] at h; omega)
          have hd3 := (hsR.disj_ray_tri ⟨m - 1, by omega⟩ ⟨j, by omega⟩).symm
          have hnj : (nextFin (⟨j, by omega⟩ : Fin R.length)).val = j + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have hn1 : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
            dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hn2 : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
            dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
          rw [show R[nextFin (⟨j, by omega⟩ : Fin R.length)] = R[j + 1]'(by omega) from list_get_eq hnj,
              show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn1] at hd1
          rw [show R[nextFin (⟨j, by omega⟩ : Fin R.length)] = R[j + 1]'(by omega) from list_get_eq hnj,
              show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn2] at hd2
          rw [show R[nextFin (⟨j, by omega⟩ : Fin R.length)] = R[j + 1]'(by omega) from list_get_eq hnj] at hd3
          exact ((hd1.union_right hd2).union_right hd3).mono_right htri_sub
        by_cases hj1 : j₁.val = m - 2
        · have hj2 : j₂.val < m - 2 := by have := j₂.isLt; omega
          have hn1 : (nextFin j₁).val = 0 := by
            dsimp only [nextFin]; rw [hj1, hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
          have hn2 : (nextFin j₂).val = j₂.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          rw [show R[j₁.val]'(by omega) = a from list_get_eq hj1,
              show R[(nextFin j₁).val]'(by omega) = b from list_get_eq hn1,
              show R[(nextFin j₂).val]'(by omega) = R[j₂.val + 1]'(by omega) from list_get_eq hn2]
          exact (hdisj_ab j₂.val hj2).symm
        · by_cases hj2 : j₂.val = m - 2
          · have hj1' : j₁.val < m - 2 := by have := j₁.isLt; omega
            have hn1 : (nextFin j₁).val = j₁.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have hn2 : (nextFin j₂).val = 0 := by
              dsimp only [nextFin]; rw [hj2, hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
            rw [show R[j₂.val]'(by omega) = a from list_get_eq hj2,
                show R[(nextFin j₁).val]'(by omega) = R[j₁.val + 1]'(by omega) from list_get_eq hn1,
                show R[(nextFin j₂).val]'(by omega) = b from list_get_eq hn2]
            exact hdisj_ab j₁.val hj1'
          · have h1lt := j₁.isLt; have h2lt := j₂.isLt
            have hn1 : (nextFin j₁).val = j₁.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have hn2 : (nextFin j₂).val = j₂.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have h := hsR.disj_tri ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ (fun h => hne (Fin.ext (by simpa only [Fin.mk.injEq] using h)))
            have hn1R : (nextFin (⟨j₁.val, by omega⟩ : Fin R.length)).val = j₁.val + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have hn2R : (nextFin (⟨j₂.val, by omega⟩ : Fin R.length)).val = j₂.val + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rw [show R[nextFin (⟨j₁.val, by omega⟩ : Fin R.length)] = R[j₁.val + 1]'(by omega) from list_get_eq hn1R,
                show R[nextFin (⟨j₂.val, by omega⟩ : Fin R.length)] = R[j₂.val + 1]'(by omega) from list_get_eq hn2R] at h
            rwa [show R[(nextFin j₁).val]'(by omega) = R[j₁.val + 1]'(by omega) from list_get_eq hn1,
                 show R[(nextFin j₂).val]'(by omega) = R[j₂.val + 1]'(by omega) from list_get_eq hn2]
      cover_rays := fun q => by
        obtain ⟨j, h1, h2⟩ := hsR.cover_rays q
        by_cases hj : j.val < m - 2
        · refine ⟨⟨j.val, by omega⟩, ?_, ?_⟩
          · rw [hR'getF]; exact h1
          · have hn : (nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val = j.val + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have hnR : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rw [hR'getF, show R[(nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn]
            rwa [show R[nextFin j] = R[j.val + 1]'(by omega) from list_get_eq hnR] at h2
        · refine ⟨⟨m - 2, by omega⟩, ?_⟩
          have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val = 0 := by
            dsimp only [nextFin]; rw [hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
          rw [hR'getF, hR'getF, show R[(nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val]'(by omega) = b from list_get_eq hn]
          have hcase : j.val = m - 2 ∨ j.val = m - 1 := by have := j.isLt; omega
          rcases hcase with hjm2 | hjm1
          · have hnR : (nextFin j).val = m - 1 := by
              dsimp only [nextFin]; rw [hjm2, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
            rw [show R[j] = a from list_get_eq hjm2] at h1
            rw [show R[nextFin j] = p from list_get_eq hnR] at h2
            exact (hcone_union q).mpr (Or.inl ⟨h1, h2⟩)
          · have hnR : (nextFin j).val = 0 := by
              dsimp only [nextFin]; rw [hjm1, show m - 1 + 1 = R.length by omega, Nat.mod_self]
            rw [show R[j] = p from list_get_eq hjm1] at h1
            rw [show R[nextFin j] = b from list_get_eq hnR] at h2
            exact (hcone_union q).mpr (Or.inr ⟨h1, h2⟩) }
  have hab_in : s(a, b) ∈ polyEdgeSet R' := by
    refine Finset.mem_image.mpr ⟨⟨m - 2, by omega⟩, Finset.mem_univ _, ?_⟩
    have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val = 0 := by
      dsimp only [nextFin]; rw [hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
    rw [hR'getF, hR'getF, show R[(nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val]'(by omega) = b from list_get_eq hn]
  have hpolyE_eq : insert s(a, p) (insert s(p, b) ((polyEdgeSet R').erase s(a, b))) = polyEdgeSet R := by
    ext e; simp only [Finset.mem_insert, Finset.mem_erase, polyEdgeSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨hne_ab, j, rfl⟩)
      · refine ⟨⟨m - 2, by omega⟩, ?_⟩
        have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
          dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn]; rfl
      · refine ⟨⟨m - 1, by omega⟩, ?_⟩
        have hn : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
          dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
        rw [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn]; rfl
      · have hjl : j.val ≠ m - 2 := by
          intro heq; apply hne_ab
          have hn : (nextFin j).val = 0 := by
            dsimp only [nextFin]; rw [heq, hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
          rw [hR'getF, hR'getF, show R[j.val]'(by omega) = a from list_get_eq heq,
              show R[(nextFin j).val]'(by omega) = b from list_get_eq hn]
        have hjlt := j.isLt
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        have hn : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        have hnR : (nextFin (⟨j.val, by omega⟩ : Fin R.length)).val = j.val + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        rw [hR'getF, hR'getF, show R[(nextFin j).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn,
            show R[nextFin (⟨j.val, by omega⟩ : Fin R.length)] = R[j.val + 1]'(by omega) from list_get_eq hnR]; rfl
    · rintro ⟨j, rfl⟩
      by_cases hj2 : j.val = m - 2
      · left
        have hnR : (nextFin j).val = m - 1 := by
          dsimp only [nextFin]; rw [hj2, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [show R[j] = a from list_get_eq hj2, show R[nextFin j] = p from list_get_eq hnR]
      · by_cases hj1 : j.val = m - 1
        · right; left
          have hnR : (nextFin j).val = 0 := by
            dsimp only [nextFin]; rw [hj1, show m - 1 + 1 = R.length by omega, Nat.mod_self]
          rw [show R[j] = p from list_get_eq hj1, show R[nextFin j] = b from list_get_eq hnR]
        · right; right
          have hjlt : j.val < m - 2 := by have := j.isLt; omega
          have hnR : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have hn : (nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val = j.val + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨?_, ⟨j.val, by omega⟩, by
            rw [hR'getF, hR'getF,
                show R[(nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn,
                show R[nextFin j] = R[j.val + 1]'(by omega) from list_get_eq hnR]; rfl⟩
          intro heq
          have hinj : (⟨j.val, by omega⟩ : Fin R'.length) = ⟨m - 2, by omega⟩ :=
            polyEdgeSet_inj (by omega) hR'nod (by
              dsimp only
              rw [hR'getF, hR'getF, hR'getF, hR'getF]
              have hnm : (nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val = 0 := by
                dsimp only [nextFin]; rw [hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
              rw [show R[(nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn,
                  show R[(nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val]'(by omega) = b from list_get_eq hnm]
              rwa [show R[nextFin j] = R[j.val + 1]'(by omega) from list_get_eq hnR] at heq)
          simp only [Fin.mk.injEq] at hinj; omega
  have hper_rel : polyPerim R = polyPerim R' - dist a b + dist a p + dist p b := by
    have h1 := sum_polyEdgeSet_len hsR.len_ge hsR.nodup
    have h2 := sum_polyEdgeSet_len hsR'.len_ge hR'nod
    rw [← h1, ← h2, ← hpolyE_eq]
    have hne_ap_pb : s(a, p) ≠ s(p, b) := by
      intro h; rw [Sym2.eq_iff] at h
      have hap : a ≠ p := fun heq => by rw [heq] at hcr_Ma; unfold cross2 at hcr_Ma; linarith
      have hab : a ≠ b := fun heq => by rw [heq] at hcrM''; unfold cross2 at hcrM''; linarith
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hap h; exact hab h]
    have hap_not : s(a, p) ∉ (polyEdgeSet R').erase s(a, b) := fun h => by
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase h) with ⟨j, _, hj⟩
      have hp_in : p ∈ s(R'[j], R'[nextFin j]) := by rw [hj]; simp
      rw [Sym2.mem_iff] at hp_in
      rcases hp_in with h | h <;> exact hp_not_R' (List.mem_toFinset.mpr (h ▸ List.getElem_mem _))
    have hpb_not : s(p, b) ∉ (polyEdgeSet R').erase s(a, b) := fun h => by
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase h) with ⟨j, _, hj⟩
      have hp_in : p ∈ s(R'[j], R'[nextFin j]) := by rw [hj]; simp
      rw [Sym2.mem_iff] at hp_in
      rcases hp_in with h | h <;> exact hp_not_R' (List.mem_toFinset.mpr (h ▸ List.getElem_mem _))
    rw [Finset.sum_insert (by simp [hne_ap_pb, hap_not]), Finset.sum_insert hpb_not]
    have her := Finset.add_sum_erase (polyEdgeSet R') edgeLen hab_in
    have he1 : edgeLen s(a, b) = dist a b := rfl
    have he2 : edgeLen s(a, p) = dist a p := rfl
    have he3 : edgeLen s(p, b) = dist p b := rfl
    linarith
  have harea_rel : 2 * polySignedArea R = 2 * polySignedArea R' + cross2 a p b := by
    rw [← sum_cross2_eq_two_polySignedArea M R, ← sum_cross2_eq_two_polySignedArea M R']
    let f : ℕ → ℝ := fun k => if h : k + 1 < R.length then cross2 M (R[k]'(by omega)) (R[k + 1]'h) else 0
    have hL : ∑ j : Fin R.length, cross2 M R[j] R[nextFin j] =
        (∑ k ∈ Finset.range (m - 2), f k) + cross2 M a p + cross2 M p b := by
      have hR_rg : ∑ j : Fin R.length, cross2 M R[j] R[nextFin j] =
          ∑ k ∈ Finset.range R.length, (if h : k < R.length then cross2 M R[k] R[nextFin ⟨k, h⟩] else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < R.length then cross2 M R[k] R[nextFin ⟨k, h⟩] else 0) R.length]
        refine Finset.sum_congr rfl fun j _ => by rw [dite_eq_left_of_eq_true (eq_true j.isLt)]; rfl
      rw [hR_rg]
      have h1 : R.length = (m - 1) + 1 := by omega
      have h2 : m - 1 = (m - 2) + 1 := by omega
      have hm1 : m - 1 < R.length := by omega
      have hm2 : m - 2 < R.length := by omega
      conv_lhs => arg 1; rw [h1]
      rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hm1)]
      conv_lhs => arg 1; arg 1; rw [h2]
      rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hm2)]
      have hn1 : (nextFin (⟨m - 1, hm1⟩ : Fin R.length)).val = 0 := by
        dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
      have hn2 : (nextFin (⟨m - 2, hm2⟩ : Fin R.length)).val = m - 1 := by
        dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [show R[nextFin (⟨m - 1, hm1⟩ : Fin R.length)] = b from list_get_eq hn1,
          show R[nextFin (⟨m - 2, hm2⟩ : Fin R.length)] = p from list_get_eq hn2]
      have hsum_eq : ∑ x ∈ Finset.range (m - 2), (if h : x < R.length then cross2 M R[x] R[nextFin ⟨x, h⟩] else 0) =
          ∑ k ∈ Finset.range (m - 2), f k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m - 2 := Finset.mem_range.mp hk
        have hkl : k < R.length := by omega
        have hk1 : k + 1 < R.length := by omega
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hkl), dite_eq_left_of_eq_true (eq_true hk1)]
        have hn : (nextFin (⟨k, hkl⟩ : Fin R.length)).val = k + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        rw [show R[nextFin (⟨k, hkl⟩ : Fin R.length)] = R[k + 1]'hk1 from list_get_eq hn]
      rw [hsum_eq]
    have hR'sum : ∑ j : Fin R'.length, cross2 M R'[j] R'[nextFin j] =
        (∑ k ∈ Finset.range (m - 2), f k) + cross2 M a b := by
      have hR'_rg : ∑ j : Fin R'.length, cross2 M R'[j] R'[nextFin j] =
          ∑ k ∈ Finset.range R'.length, (if h : k < R'.length then cross2 M R'[k] R'[nextFin ⟨k, h⟩] else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < R'.length then cross2 M R'[k] R'[nextFin ⟨k, h⟩] else 0) R'.length]
        refine Finset.sum_congr rfl fun j _ => by rw [dite_eq_left_of_eq_true (eq_true j.isLt)]; rfl
      rw [hR'_rg]
      have h1 : R'.length = (m - 2) + 1 := by omega
      have hm2' : m - 2 < R'.length := by omega
      conv_lhs => arg 1; rw [h1]
      rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hm2')]
      have hn2 : (nextFin (⟨m - 2, hm2'⟩ : Fin R'.length)).val = 0 := by
        dsimp only [nextFin]; rw [hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
      rw [show R'[nextFin (⟨m - 2, hm2'⟩ : Fin R'.length)] = R'[0]'(by omega) from list_get_eq hn2,
          hR'get (m - 2) hm2', hR'get 0 (by omega)]
      have hsum_eq : ∑ x ∈ Finset.range (m - 2), (if h : x < R'.length then cross2 M R'[x] R'[nextFin ⟨x, h⟩] else 0) =
          ∑ k ∈ Finset.range (m - 2), f k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m - 2 := Finset.mem_range.mp hk
        have hkl : k < R'.length := by omega
        have hk1 : k + 1 < R.length := by omega
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hkl), dite_eq_left_of_eq_true (eq_true hk1)]
        have hn : (nextFin (⟨k, hkl⟩ : Fin R'.length)).val = k + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        rw [show R'[nextFin (⟨k, hkl⟩ : Fin R'.length)] = R'[k + 1]'(by omega) from list_get_eq hn,
            hR'get k hkl, hR'get (k + 1) (by omega)]
      rw [hsum_eq]
    have hquad : cross2 M a p + cross2 M p b = cross2 M a b + cross2 a p b := by unfold cross2; ring
    linarith
  exact ⟨hsR', hp_not_R', hR'to, hab_in, hpolyE_eq, hper_rel, harea_rel⟩

/-- Strictly convex ear disjointness: `p`, `openSeg a p`, `openSeg p b`, and `faceInt {a, p, b}`
are all disjoint from `starRegion M (R.take (R.length - 1))`. -/
private lemma starPoly_ear_disjoint {M : Pt} {R : List Pt} (hsR : StarPoly M R) (h4 : 4 ≤ R.length)
    (hcrM' : (0 : ℝ) < cross2 M (R[R.length - 2]'(by omega)) (R[0]'(by omega)))
    (hcr_pos : (0 : ℝ) < cross2 (R[R.length - 2]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega))) :
    let m := R.length
    let a := R[m - 2]'(by omega)
    let p := R[m - 1]'(by omega)
    let b := R[0]'(by omega)
    let R' := R.take (m - 1)
    p ∉ starRegion M R' ∧
    Disjoint (openSeg a p) (starRegion M R') ∧
    Disjoint (openSeg p b) (starRegion M R') ∧
    Disjoint (faceInt ({a, p, b} : Finset Pt)) (starRegion M R') := by
  intro m a p b R'
  have hR'len : R'.length = m - 1 := by dsimp only [R']; rw [List.length_take]; omega
  have hR'getF : ∀ j : Fin R'.length, R'[j] = R[j.val]'(by omega) := fun _ => List.getElem_take
  have hcrM'' : (0 : ℝ) < cross2 M a b := hcrM'
  have hcr_pos' : (0 : ℝ) < cross2 a p b := hcr_pos
  have hcr_Ma : (0 : ℝ) < cross2 M a p := by
    have h := hsR.ccw ⟨m - 2, by omega⟩
    have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
      dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    rwa [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn] at h
  have hcr_Mb : (0 : ℝ) < cross2 M p b := by
    have h := hsR.ccw ⟨m - 1, by omega⟩
    have hn : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
      dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
    rwa [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn] at h
  have hnot_in_star : ∀ q : Pt, 0 < cross2 M a q → 0 < cross2 M q b → cross2 a b q < 0 →
      q ∉ starRegion M R' := by
    intro q hqa hqb hqab hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
    rw [hR'getF j, hR'getF (nextFin j)] at hj
    by_cases hjl : j.val = m - 2
    · have hn : (nextFin j).val = 0 := by
        dsimp only [nextFin]; rw [hjl, hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
      rw [show R[j.val]'(by omega) = a from list_get_eq hjl,
          show R[(nextFin j).val]'(by omega) = b from list_get_eq hn] at hj
      have h := (mem_closedTri_iff_cross2 hcrM'').mp hj
      linarith [h.1]
    · have hjlt := j.isLt
      have hn : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
      rw [show R[(nextFin j).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn] at hj
      have hcrj : (0 : ℝ) < cross2 M (R[j.val]'(by omega)) (R[j.val + 1]'(by omega)) := by
        have h := hsR.ccw ⟨j.val, by omega⟩
        have hnR : (nextFin (⟨j.val, by omega⟩ : Fin R.length)).val = j.val + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        rwa [show R[nextFin (⟨j.val, by omega⟩ : Fin R.length)] = R[j.val + 1]'(by omega) from list_get_eq hnR] at h
      have hq_cone_j := (mem_closedTri_iff_cross2 hcrj).mp hj
      have hscale_in : ∀ (u v : Pt), 0 < cross2 M u v →
          0 ≤ cross2 M u q → 0 ≤ cross2 M q v →
          ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
            (1 - ε) • M + ε • q ∈ openSeg M u ∨
            (1 - ε) • M + ε • q ∈ openSeg M v ∨
            (1 - ε) • M + ε • q ∈ faceInt ({M, u, v} : Finset Pt) := by
        intro u v huv h1 h2
        set α := cross2 M q v / cross2 M u v
        set β := cross2 M u q / cross2 M u v
        have hα : 0 ≤ α := div_nonneg h2 (le_of_lt huv)
        have hβ : 0 ≤ β := div_nonneg h1 (le_of_lt huv)
        have hlin0 : q 0 - M 0 = α * (u 0 - M 0) + β * (v 0 - M 0) := by
          dsimp only [α, β]; field_simp [ne_of_gt huv]; unfold cross2; ring
        have hlin1 : q 1 - M 1 = α * (u 1 - M 1) + β * (v 1 - M 1) := by
          dsimp only [α, β]; field_simp [ne_of_gt huv]; unfold cross2; ring
        have hαβ_pos : 0 < α + β := by
          by_contra hle; push Not at hle
          have hα0 : α = 0 := by linarith
          have hβ0 : β = 0 := by linarith
          rw [hα0, hβ0] at hlin0 hlin1
          have hqM : q = M := pt_ext (by linarith) (by linarith)
          rw [hqM] at hqa; unfold cross2 at hqa; linarith
        refine ⟨1 / (2 * (1 + α + β)), by positivity, fun ε hε0 hεd => ?_⟩
        have hsum_lt : ε * (α + β) < 1 := by
          have h2' : ε * (2 * (1 + α + β)) < 1 := (lt_div_iff₀ (by linarith)).mp hεd
          nlinarith only [h2', hε0, hα, hβ]
        rcases eq_or_lt_of_le hα with hα0 | hα_pos
        · right; left
          have hβ_pos : 0 < β := by linarith
          refine ⟨ε * β, mul_pos hε0 hβ_pos, by nlinarith only [hsum_lt, hε0, hα], ?_⟩
          apply pt_ext
          · change (1 - ε) * M 0 + ε * q 0 = (1 - ε * β) * M 0 + (ε * β) * v 0
            rw [← hα0] at hlin0; linear_combination ε * hlin0
          · change (1 - ε) * M 1 + ε * q 1 = (1 - ε * β) * M 1 + (ε * β) * v 1
            rw [← hα0] at hlin1; linear_combination ε * hlin1
        · rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
          · left
            refine ⟨ε * α, mul_pos hε0 hα_pos, by nlinarith only [hsum_lt, hε0, hβ], ?_⟩
            apply pt_ext
            · change (1 - ε) * M 0 + ε * q 0 = (1 - ε * α) * M 0 + (ε * α) * u 0
              rw [← hβ0] at hlin0; linear_combination ε * hlin0
            · change (1 - ε) * M 1 + ε * q 1 = (1 - ε * α) * M 1 + (ε * α) * u 1
              rw [← hβ0] at hlin1; linear_combination ε * hlin1
          · right; right
            have hne1 : M ≠ u := fun h => by rw [h] at huv; unfold cross2 at huv; linarith
            have hne2 : M ≠ v := fun h => by rw [h] at huv; unfold cross2 at huv; linarith
            have hne3 : u ≠ v := fun h => by rw [h] at huv; unfold cross2 at huv; linarith
            rw [mem_faceInt_triple hne1 hne2 hne3]
            refine ⟨1 - ε * α - ε * β, ε * α, ε * β, by linarith, mul_pos hε0 hα_pos, mul_pos hε0 hβ_pos, by ring, ?_⟩
            apply pt_ext
            · change (1 - ε) * M 0 + ε * q 0 = (1 - ε * α - ε * β) * M 0 + (ε * α) * u 0 + (ε * β) * v 0
              linear_combination ε * hlin0
            · change (1 - ε) * M 1 + ε * q 1 = (1 - ε * α - ε * β) * M 1 + (ε * α) * u 1 + (ε * β) * v 1
              linear_combination ε * hlin1
      have hj1 : 0 ≤ cross2 M (R[j.val]'(by omega)) q := hq_cone_j.2.2
      have hj2 : 0 ≤ cross2 M q (R[j.val + 1]'(by omega)) := by
        have : cross2 M q (R[j.val + 1]'(by omega)) = cross2 (R[j.val + 1]'(by omega)) M q := by unfold cross2; ring
        linarith [hq_cone_j.2.1]
      obtain ⟨δ1, hδ1, hsc1⟩ := hscale_in (R[j.val]'(by omega)) (R[j.val + 1]'(by omega)) hcrj hj1 hj2
      rcases lt_trichotomy (cross2 M p q) 0 with hlt | heq | hgt
      · have hqp_pos : 0 < cross2 M q p := by unfold cross2 at hlt ⊢; linarith
        obtain ⟨δ2, hδ2, hsc2⟩ := hscale_in a p hcr_Ma (le_of_lt hqa) (le_of_lt hqp_pos)
        set ε := min δ1 δ2 / 2
        have hε0 : 0 < ε := by positivity
        have hε1 : ε < δ1 := by dsimp only [ε]; linarith [min_le_left δ1 δ2]
        have hε2 : ε < δ2 := by dsimp only [ε]; linarith [min_le_right δ1 δ2]
        let q' := (1 - ε) • M + ε • q
        have hq'_in2 : q' ∈ faceInt ({M, a, p} : Finset Pt) := by
          rcases hsc2 ε hε0 hε2 with hA | hB | hC
          · rcases hA with ⟨t, _, _, ht⟩
            have h0 : cross2 M a q' = 0 := by
              dsimp only [q']; rw [ht]; unfold cross2; change (a 0 - M 0) * (((1 - t) * M 1 + t * a 1) - M 1) -
                (a 1 - M 1) * (((1 - t) * M 0 + t * a 0) - M 0) = 0; ring
            have h1 : cross2 M a q' = ε * cross2 M a q := by
              dsimp only [q']; unfold cross2; change (a 0 - M 0) * (((1 - ε) * M 1 + ε * q 1) - M 1) -
                (a 1 - M 1) * (((1 - ε) * M 0 + ε * q 0) - M 0) = _; ring
            nlinarith only [h0, h1, hε0, hqa]
          · rcases hB with ⟨t, _, _, ht⟩
            have h0 : cross2 M q' p = 0 := by
              dsimp only [q']; rw [ht]; unfold cross2; change (((1 - t) * M 0 + t * p 0) - M 0) * (p 1 - M 1) -
                (((1 - t) * M 1 + t * p 1) - M 1) * (p 0 - M 0) = 0; ring
            have h1 : cross2 M q' p = ε * cross2 M q p := by
              dsimp only [q']; unfold cross2; change (((1 - ε) * M 0 + ε * q 0) - M 0) * (p 1 - M 1) -
                (((1 - ε) * M 1 + ε * q 1) - M 1) * (p 0 - M 0) = _; ring
            nlinarith only [h0, h1, hε0, hqp_pos]
          · exact hC
        have hn_m2 : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
          dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        have hn_j : (nextFin (⟨j.val, by omega⟩ : Fin R.length)).val = j.val + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        rcases hsc1 ε hε0 hε1 with hA | hB | hC
        · have hd := hsR.disj_ray_tri ⟨j.val, by omega⟩ ⟨m - 2, by omega⟩
          rw [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn_m2] at hd
          exact Set.disjoint_left.mp hd hA hq'_in2
        · have hd := hsR.disj_ray_tri ⟨j.val + 1, by omega⟩ ⟨m - 2, by omega⟩
          rw [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn_m2] at hd
          exact Set.disjoint_left.mp hd hB hq'_in2
        · have hd := hsR.disj_tri ⟨j.val, by omega⟩ ⟨m - 2, by omega⟩ (fun h => by simp only [Fin.mk.injEq] at h; omega)
          rw [show R[nextFin (⟨j.val, by omega⟩ : Fin R.length)] = R[j.val + 1]'(by omega) from list_get_eq hn_j,
              show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn_m2] at hd
          exact Set.disjoint_left.mp hd hC hq'_in2
      · obtain ⟨δ2, hδ2, hsc2⟩ := hscale_in p b hcr_Mb (by linarith) (le_of_lt hqb)
        set ε := min δ1 δ2 / 2
        have hε0 : 0 < ε := by positivity
        have hε1 : ε < δ1 := by dsimp only [ε]; linarith [min_le_left δ1 δ2]
        have hε2 : ε < δ2 := by dsimp only [ε]; linarith [min_le_right δ1 δ2]
        let q' := (1 - ε) • M + ε • q
        have hq'_in2 : q' ∈ openSeg M p := by
          rcases hsc2 ε hε0 hε2 with hA | hB | hC
          · exact hA
          · rcases hB with ⟨t, _, _, ht⟩
            have h0 : cross2 M q' b = 0 := by
              dsimp only [q']; rw [ht]; unfold cross2; change (((1 - t) * M 0 + t * b 0) - M 0) * (b 1 - M 1) -
                (((1 - t) * M 1 + t * b 1) - M 1) * (b 0 - M 0) = 0; ring
            have h1 : cross2 M q' b = ε * cross2 M q b := by
              dsimp only [q']; unfold cross2; change (((1 - ε) * M 0 + ε * q 0) - M 0) * (b 1 - M 1) -
                (((1 - ε) * M 1 + ε * q 1) - M 1) * (b 0 - M 0) = _; ring
            nlinarith only [h0, h1, hε0, hqb]
          · have h := (mem_faceInt_iff_cross2 hcr_Mb).mp hC
            have h1 : cross2 M p q' = ε * cross2 M p q := by
              dsimp only [q']; unfold cross2; change (p 0 - M 0) * (((1 - ε) * M 1 + ε * q 1) - M 1) -
                (p 1 - M 1) * (((1 - ε) * M 0 + ε * q 0) - M 0) = _; ring
            rw [heq, mul_zero] at h1; linarith [h.2.2]
        have hn_j : (nextFin (⟨j.val, by omega⟩ : Fin R.length)).val = j.val + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        rcases hsc1 ε hε0 hε1 with hA | hB | hC
        · exact Set.disjoint_left.mp (hsR.disj_ray ⟨j.val, by omega⟩ ⟨m - 1, by omega⟩
            (fun h => by simp only [Fin.mk.injEq] at h; omega)) hA hq'_in2
        · exact Set.disjoint_left.mp (hsR.disj_ray ⟨j.val + 1, by omega⟩ ⟨m - 1, by omega⟩
            (fun h => by simp only [Fin.mk.injEq] at h; omega)) hB hq'_in2
        · have hd := hsR.disj_ray_tri ⟨m - 1, by omega⟩ ⟨j.val, by omega⟩
          rw [show R[nextFin (⟨j.val, by omega⟩ : Fin R.length)] = R[j.val + 1]'(by omega) from list_get_eq hn_j] at hd
          exact Set.disjoint_left.mp hd hq'_in2 hC
      · obtain ⟨δ2, hδ2, hsc2⟩ := hscale_in p b hcr_Mb (le_of_lt hgt) (le_of_lt hqb)
        set ε := min δ1 δ2 / 2
        have hε0 : 0 < ε := by positivity
        have hε1 : ε < δ1 := by dsimp only [ε]; linarith [min_le_left δ1 δ2]
        have hε2 : ε < δ2 := by dsimp only [ε]; linarith [min_le_right δ1 δ2]
        let q' := (1 - ε) • M + ε • q
        have hq'_in2 : q' ∈ faceInt ({M, p, b} : Finset Pt) := by
          rcases hsc2 ε hε0 hε2 with hA | hB | hC
          · rcases hA with ⟨t, _, _, ht⟩
            have h0 : cross2 M p q' = 0 := by
              dsimp only [q']; rw [ht]; unfold cross2; change (p 0 - M 0) * (((1 - t) * M 1 + t * p 1) - M 1) -
                (p 1 - M 1) * (((1 - t) * M 0 + t * p 0) - M 0) = 0; ring
            have h1 : cross2 M p q' = ε * cross2 M p q := by
              dsimp only [q']; unfold cross2; change (p 0 - M 0) * (((1 - ε) * M 1 + ε * q 1) - M 1) -
                (p 1 - M 1) * (((1 - ε) * M 0 + ε * q 0) - M 0) = _; ring
            nlinarith only [h0, h1, hε0, hgt]
          · rcases hB with ⟨t, _, _, ht⟩
            have h0 : cross2 M q' b = 0 := by
              dsimp only [q']; rw [ht]; unfold cross2; change (((1 - t) * M 0 + t * b 0) - M 0) * (b 1 - M 1) -
                (((1 - t) * M 1 + t * b 1) - M 1) * (b 0 - M 0) = 0; ring
            have h1 : cross2 M q' b = ε * cross2 M q b := by
              dsimp only [q']; unfold cross2; change (((1 - ε) * M 0 + ε * q 0) - M 0) * (b 1 - M 1) -
                (((1 - ε) * M 1 + ε * q 1) - M 1) * (b 0 - M 0) = _; ring
            nlinarith only [h0, h1, hε0, hqb]
          · exact hC
        have hn_m1 : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
          dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
        have hn_j : (nextFin (⟨j.val, by omega⟩ : Fin R.length)).val = j.val + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        rcases hsc1 ε hε0 hε1 with hA | hB | hC
        · have hd := hsR.disj_ray_tri ⟨j.val, by omega⟩ ⟨m - 1, by omega⟩
          rw [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn_m1] at hd
          exact Set.disjoint_left.mp hd hA hq'_in2
        · have hd := hsR.disj_ray_tri ⟨j.val + 1, by omega⟩ ⟨m - 1, by omega⟩
          rw [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn_m1] at hd
          exact Set.disjoint_left.mp hd hB hq'_in2
        · have hd := hsR.disj_tri ⟨j.val, by omega⟩ ⟨m - 1, by omega⟩ (fun h => by simp only [Fin.mk.injEq] at h; omega)
          rw [show R[nextFin (⟨j.val, by omega⟩ : Fin R.length)] = R[j.val + 1]'(by omega) from list_get_eq hn_j,
              show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn_m1] at hd
          exact Set.disjoint_left.mp hd hC hq'_in2
  refine ⟨hnot_in_star p hcr_Ma hcr_Mb (by unfold cross2 at hcr_pos' ⊢; linarith), ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro q ⟨t, ht0, ht1, rfl⟩
    apply hnot_in_star
    · have : cross2 M a ((1 - t) • a + t • p) = t * cross2 M a p := by
        unfold cross2; change (a 0 - M 0) * (((1 - t) * a 1 + t * p 1) - M 1) -
          (a 1 - M 1) * (((1 - t) * a 0 + t * p 0) - M 0) = _; ring
      rw [this]; exact mul_pos ht0 hcr_Ma
    · have : cross2 M ((1 - t) • a + t • p) b = (1 - t) * cross2 M a b + t * cross2 M p b := by
        unfold cross2; change (((1 - t) * a 0 + t * p 0) - M 0) * (b 1 - M 1) -
          (((1 - t) * a 1 + t * p 1) - M 1) * (b 0 - M 0) = _; ring
      rw [this]; nlinarith only [ht0, ht1, hcrM'', hcr_Mb]
    · have : cross2 a b ((1 - t) • a + t • p) = -t * cross2 a p b := by
        unfold cross2; change (b 0 - a 0) * (((1 - t) * a 1 + t * p 1) - a 1) -
          (b 1 - a 1) * (((1 - t) * a 0 + t * p 0) - a 0) = _; ring
      rw [this]; nlinarith only [ht0, hcr_pos']
  · rw [Set.disjoint_left]; rintro q ⟨t, ht0, ht1, rfl⟩
    apply hnot_in_star
    · have : cross2 M a ((1 - t) • p + t • b) = (1 - t) * cross2 M a p + t * cross2 M a b := by
        unfold cross2; change (a 0 - M 0) * (((1 - t) * p 1 + t * b 1) - M 1) -
          (a 1 - M 1) * (((1 - t) * p 0 + t * b 0) - M 0) = _; ring
      rw [this]; nlinarith only [ht0, ht1, hcr_Ma, hcrM'']
    · have : cross2 M ((1 - t) • p + t • b) b = (1 - t) * cross2 M p b := by
        unfold cross2; change (((1 - t) * p 0 + t * b 0) - M 0) * (b 1 - M 1) -
          (((1 - t) * p 1 + t * b 1) - M 1) * (b 0 - M 0) = _; ring
      rw [this]; exact mul_pos (by linarith) hcr_Mb
    · have : cross2 a b ((1 - t) • p + t • b) = -(1 - t) * cross2 a p b := by
        unfold cross2; change (b 0 - a 0) * (((1 - t) * p 1 + t * b 1) - a 1) -
          (b 1 - a 1) * (((1 - t) * p 0 + t * b 0) - a 0) = _; ring
      rw [this]; nlinarith only [ht1, hcr_pos']
  · rw [Set.disjoint_left]; intro q hq
    have hap : a ≠ p := fun h => by rw [h] at hcr_pos'; unfold cross2 at hcr_pos'; linarith
    have hab : a ≠ b := fun h => by rw [h] at hcr_pos'; unfold cross2 at hcr_pos'; linarith
    have hpb : p ≠ b := fun h => by rw [h] at hcr_pos'; unfold cross2 at hcr_pos'; linarith
    rcases (mem_faceInt_triple hap hab hpb).mp hq with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    apply hnot_in_star
    · have : cross2 M a (α • a + β • p + γ • b) = β * cross2 M a p + γ * cross2 M a b := by
        unfold cross2; change (a 0 - M 0) * ((α * a 1 + β * p 1 + γ * b 1) - M 1) -
          (a 1 - M 1) * ((α * a 0 + β * p 0 + γ * b 0) - M 0) = _
        linear_combination ((a 0 - M 0) * M 1 - (a 1 - M 1) * M 0) * hsum
      rw [this]; nlinarith only [hβ, hγ, hcr_Ma, hcrM'']
    · have : cross2 M (α • a + β • p + γ • b) b = α * cross2 M a b + β * cross2 M p b := by
        unfold cross2; change ((α * a 0 + β * p 0 + γ * b 0) - M 0) * (b 1 - M 1) -
          ((α * a 1 + β * p 1 + γ * b 1) - M 1) * (b 0 - M 0) = _
        linear_combination (M 0 * (b 1 - M 1) - M 1 * (b 0 - M 0)) * hsum
      rw [this]; nlinarith only [hα, hβ, hcrM'', hcr_Mb]
    · have : cross2 a b (α • a + β • p + γ • b) = -β * cross2 a p b := by
        unfold cross2; change (b 0 - a 0) * ((α * a 1 + β * p 1 + γ * b 1) - a 1) -
          (b 1 - a 1) * ((α * a 0 + β * p 0 + γ * b 0) - a 0) = _
        linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hsum
      rw [this]; nlinarith only [hβ, hcr_pos']

set_option maxHeartbeats 800000 in
/-- Inductive ear-gluing step on an already-rotated list `R` (`4 ≤ R.length`), given a
triangulation `K'` of `R' = R.take (R.length - 1)`. -/
private lemma starPoly_ear_step {M : Pt} {R : List Pt} (hsR : StarPoly M R) (h4 : 4 ≤ R.length)
    (hcrM' : (0 : ℝ) < cross2 M (R[R.length - 2]'(by omega)) (R[0]'(by omega)))
    (hcrE' : (0 : ℝ) ≤ cross2 (R[R.length - 2]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)))
    (K' : DiskTri (R.take (R.length - 1)).toFinset)
    (hbdK' : K'.bdryEdges = polyEdgeSet (R.take (R.length - 1)))
    (hregK' : K'.region = starRegion M (R.take (R.length - 1)))
    (hVrK' : ∀ v ∈ (R.take (R.length - 1)).toFinset, v ∈ K'.region)
    (hareaK' : K'.totalNormArea = 4 * polySignedArea (R.take (R.length - 1)) / Real.sqrt 3)
    (hperK' : K'.totalPerim = polyPerim (R.take (R.length - 1))) :
    ∃ K : DiskTri R.toFinset,
      K.bdryEdges = polyEdgeSet R ∧
      K.region = starRegion M R ∧
      (∀ v ∈ R.toFinset, v ∈ K.region) ∧
      K.totalNormArea = 4 * polySignedArea R / Real.sqrt 3 ∧
      K.totalPerim = polyPerim R := by
  let m := R.length
  let a := R[m - 2]'(by omega)
  let p := R[m - 1]'(by omega)
  let b := R[0]'(by omega)
  let R' := R.take (m - 1)
  have hR'len : R'.length = m - 1 := by dsimp only [R']; rw [List.length_take]; omega
  have hR'getF : ∀ j : Fin R'.length, R'[j] = R[j.val]'(by omega) := fun _ => List.getElem_take
  have hcrM'' : (0 : ℝ) < cross2 M a b := hcrM'
  have hcrE'' : (0 : ℝ) ≤ cross2 a p b := hcrE'
  have hcr_Ma : (0 : ℝ) < cross2 M a p := by
    have h := hsR.ccw ⟨m - 2, by omega⟩
    have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
      dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    rwa [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hn] at h
  have hcr_Mb : (0 : ℝ) < cross2 M p b := by
    have h := hsR.ccw ⟨m - 1, by omega⟩
    have hn : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
      dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
    rwa [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hn] at h
  obtain ⟨_, hp_not_R', hR'to, hab_in, hpolyE_eq, hper_rel, harea_rel⟩ :=
    starPoly_ear_subpoly hsR h4 hcrM' hcrE'
  have hab_in_bd : s(a, b) ∈ K'.bdryEdges := hbdK' ▸ hab_in
  rcases eq_or_lt_of_le hcrE'' with hcr0 | hcr_pos
  · -- Collinear case: cross2 a p b = 0 ⇒ p ∈ openSeg a b!
    have hp_seg : p ∈ openSeg a b := by
      rw [mem_openSeg_iff_cross2 (by unfold cross2 at hcrM'' ⊢; linarith : 0 < cross2 a b M)]
      refine ⟨by unfold cross2 at hcr0 ⊢; linarith, ?_, hcr_Ma⟩
      have : cross2 b M p = cross2 M p b := by unfold cross2; ring
      linarith
    have hhe : s(a, b) ∈ K'.edges := (Finset.mem_filter.mp hab_in_bd).1
    obtain ⟨K1, hreg1, harea1, hper1, _, hbd1_fn⟩ := insert_point_openSeg K' hp_not_R' hhe hp_seg
    have hreg_eq : starRegion M R' = starRegion M R := by
      have hcl_eq := (tri_split_edge (by unfold cross2 at hcrM'' ⊢; linarith : 0 < cross2 a b M) hp_seg).2.1
      have hswap : ∀ x y : Pt, closedTri ({x, y, M} : Finset Pt) = closedTri ({M, x, y} : Finset Pt) := fun x y => by
        unfold closedTri; congr 1; ext q; simp; tauto
      rw [hswap, hswap, hswap] at hcl_eq
      ext x; simp only [starRegion, Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        rw [hR'getF j, hR'getF (nextFin j)] at hj
        by_cases hjl : j.val = m - 2
        · have hn : (nextFin j).val = 0 := by
            dsimp only [nextFin]; rw [hjl, hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
          rw [show R[j.val]'(by omega) = a from list_get_eq hjl,
              show R[(nextFin j).val]'(by omega) = b from list_get_eq hn, hcl_eq] at hj
          rcases hj with hA | hB
          · refine ⟨⟨m - 2, by omega⟩, ?_⟩
            have hnR : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
              dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
            rwa [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hnR]
          · refine ⟨⟨m - 1, by omega⟩, ?_⟩
            have hnR : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
              dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
            rwa [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hnR]
        · have hjlt := j.isLt
          refine ⟨⟨j.val, by omega⟩, ?_⟩
          have hn : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have hnR : (nextFin (⟨j.val, by omega⟩ : Fin R.length)).val = j.val + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          rw [show R[(nextFin j).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn] at hj
          rwa [show R[nextFin (⟨j.val, by omega⟩ : Fin R.length)] = R[j.val + 1]'(by omega) from list_get_eq hnR]
      · rintro ⟨j, hj⟩
        by_cases hj2 : j.val = m - 2
        · refine ⟨⟨m - 2, by omega⟩, ?_⟩
          have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val = 0 := by
            dsimp only [nextFin]; rw [hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
          have hnR : (nextFin j).val = m - 1 := by
            dsimp only [nextFin]; rw [hj2, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [hR'getF, hR'getF,
              show R[(nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val]'(by omega) = b from list_get_eq hn, hcl_eq]
          left; rwa [show R[j] = a from list_get_eq hj2, show R[nextFin j] = p from list_get_eq hnR] at hj
        · by_cases hj1 : j.val = m - 1
          · refine ⟨⟨m - 2, by omega⟩, ?_⟩
            have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val = 0 := by
              dsimp only [nextFin]; rw [hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
            have hnR : (nextFin j).val = 0 := by
              dsimp only [nextFin]; rw [hj1, show m - 1 + 1 = R.length by omega, Nat.mod_self]
            rw [hR'getF, hR'getF,
                show R[(nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val]'(by omega) = b from list_get_eq hn, hcl_eq]
            right; rwa [show R[j] = p from list_get_eq hj1, show R[nextFin j] = b from list_get_eq hnR] at hj
          · have hjlt := j.isLt
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            have hn : (nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val = j.val + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have hnR : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rw [hR'getF, hR'getF,
                show R[(nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn]
            rwa [show R[nextFin j] = R[j.val + 1]'(by omega) from list_get_eq hnR] at hj
    have hbd1 : K1.bdryEdges = insert s(a, p) (insert s(p, b) (K'.bdryEdges.erase s(a, b))) :=
      hbd1_fn (Finset.mem_filter.mp hab_in_bd).2
    have hVr1 : ∀ v ∈ insert p R'.toFinset, v ∈ K1.region := by
      intro v hv
      rw [hreg1, hregK', hreg_eq]
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · refine Set.mem_iUnion.mpr ⟨⟨m - 1, by omega⟩, ?_⟩
        exact subset_convexHull ℝ _ (by simp [p])
      · rw [← hreg_eq, ← hregK']; exact hVrK' v hv'
    have hdist_add : dist a p + dist p b = dist a b := by
      rcases hp_seg with ⟨t, ht0, ht1, hp_eq⟩
      rw [hp_eq]
      have hd1 : dist a ((1 - t) • a + t • b) = t * dist a b := by
        have hdiff : ((1 - t) • a + t • b) - a = t • (b - a) := by
          apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht0), ← dist_eq_norm, dist_comm]
      have hd2 : dist ((1 - t) • a + t • b) b = (1 - t) * dist a b := by
        have hdiff : b - ((1 - t) • a + t • b) = (1 - t) • (b - a) := by
          apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm]
      linarith
    obtain ⟨Kout, hbdO, hregO, hareaO, hperO⟩ := transport_diskTri hR'to K1
    refine ⟨Kout, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbdO, hbd1, hbdK', hpolyE_eq]
    · rw [hregO, hreg1, hregK', hreg_eq]
    · intro v hv; rw [hregO]; exact hVr1 v (hR'to.symm ▸ hv)
    · rw [hareaO, harea1, hareaK']
      have hcr0' : cross2 a p b = 0 := hcr0.symm
      rw [hcr0', add_zero] at harea_rel
      have hpa : polySignedArea R = polySignedArea R' := by linarith
      rw [hpa]
    · rw [hperO, hper1, hperK']; linarith
  · -- Strictly convex ear case: 0 < cross2 a p b!
    have hdisj_ear := starPoly_ear_disjoint hsR h4 hcrM' hcr_pos
    obtain ⟨K1, hreg1, hVr1, hbd1, harea1, hper1⟩ := glue_ear_diskTri K' hp_not_R' hab_in_bd hcr_pos
      hVrK' (hregK' ▸ hdisj_ear.1) (hregK' ▸ hdisj_ear.2.1) (hregK' ▸ hdisj_ear.2.2.1) (hregK' ▸ hdisj_ear.2.2.2)
    have hreg_eq : starRegion M R' ∪ closedTri ({a, p, b} : Finset Pt) = starRegion M R := by
      have hq_eq := closedTri_quad_union_eq (a := a) (b := b) (c := M) (d := p)
        (by unfold cross2 at hcrM'' ⊢; linarith) (by unfold cross2 at hcr_pos ⊢; linarith)
        (by unfold cross2 at hcr_Ma ⊢; linarith) (by unfold cross2 at hcr_Mb ⊢; linarith)
      rw [closedTri_cyc a b M, closedTri_swap23 a b p, closedTri_swap12 a M p,
          closedTri_swap12 b M p, closedTri_swap23 M b p] at hq_eq
      ext x; simp only [Set.mem_union, starRegion, Set.mem_iUnion]
      constructor
      · rintro (⟨j, hj⟩ | hx)
        · rw [hR'getF j, hR'getF (nextFin j)] at hj
          by_cases hjl : j.val = m - 2
          · have hn : (nextFin j).val = 0 := by
              dsimp only [nextFin]; rw [hjl, hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
            rw [show R[j.val]'(by omega) = a from list_get_eq hjl,
                show R[(nextFin j).val]'(by omega) = b from list_get_eq hn] at hj
            have hu : x ∈ closedTri ({M, a, p} : Finset Pt) ∪ closedTri ({M, p, b} : Finset Pt) := by
              rw [← hq_eq]; exact Or.inl hj
            rcases hu with hA | hB
            · refine ⟨⟨m - 2, by omega⟩, ?_⟩
              have hnR : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
                dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
              rwa [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hnR]
            · refine ⟨⟨m - 1, by omega⟩, ?_⟩
              have hnR : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
                dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
              rwa [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hnR]
          · have hjlt := j.isLt
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            have hn : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have hnR : (nextFin (⟨j.val, by omega⟩ : Fin R.length)).val = j.val + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rw [show R[(nextFin j).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn] at hj
            rwa [show R[nextFin (⟨j.val, by omega⟩ : Fin R.length)] = R[j.val + 1]'(by omega) from list_get_eq hnR]
        · have hu : x ∈ closedTri ({M, a, p} : Finset Pt) ∪ closedTri ({M, p, b} : Finset Pt) := by
            rw [← hq_eq]; exact Or.inr hx
          rcases hu with hA | hB
          · refine ⟨⟨m - 2, by omega⟩, ?_⟩
            have hnR : (nextFin (⟨m - 2, by omega⟩ : Fin R.length)).val = m - 1 := by
              dsimp only [nextFin]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
            rwa [show R[nextFin (⟨m - 2, by omega⟩ : Fin R.length)] = p from list_get_eq hnR]
          · refine ⟨⟨m - 1, by omega⟩, ?_⟩
            have hnR : (nextFin (⟨m - 1, by omega⟩ : Fin R.length)).val = 0 := by
              dsimp only [nextFin]; rw [show m - 1 + 1 = R.length by omega, Nat.mod_self]
            rwa [show R[nextFin (⟨m - 1, by omega⟩ : Fin R.length)] = b from list_get_eq hnR]
      · rintro ⟨j, hj⟩
        by_cases hj2 : j.val = m - 2
        · have hnR : (nextFin j).val = m - 1 := by
            dsimp only [nextFin]; rw [hj2, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [show R[j] = a from list_get_eq hj2, show R[nextFin j] = p from list_get_eq hnR] at hj
          have hu : x ∈ closedTri ({M, a, b} : Finset Pt) ∪ closedTri ({a, p, b} : Finset Pt) := by
            rw [hq_eq]; exact Or.inl hj
          rcases hu with hA | hB
          · left; refine ⟨⟨m - 2, by omega⟩, ?_⟩
            have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val = 0 := by
              dsimp only [nextFin]; rw [hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
            rw [hR'getF, hR'getF,
                show R[(nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val]'(by omega) = b from list_get_eq hn]
            exact hA
          · exact Or.inr hB
        · by_cases hj1 : j.val = m - 1
          · have hnR : (nextFin j).val = 0 := by
              dsimp only [nextFin]; rw [hj1, show m - 1 + 1 = R.length by omega, Nat.mod_self]
            rw [show R[j] = p from list_get_eq hj1, show R[nextFin j] = b from list_get_eq hnR] at hj
            have hu : x ∈ closedTri ({M, a, b} : Finset Pt) ∪ closedTri ({a, p, b} : Finset Pt) := by
              rw [hq_eq]; exact Or.inr hj
            rcases hu with hA | hB
            · left; refine ⟨⟨m - 2, by omega⟩, ?_⟩
              have hn : (nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val = 0 := by
                dsimp only [nextFin]; rw [hR'len, show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
              rw [hR'getF, hR'getF,
                  show R[(nextFin (⟨m - 2, by omega⟩ : Fin R'.length)).val]'(by omega) = b from list_get_eq hn]
              exact hA
            · exact Or.inr hB
          · have hjlt := j.isLt
            left; refine ⟨⟨j.val, by omega⟩, ?_⟩
            have hn : (nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val = j.val + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have hnR : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rw [hR'getF, hR'getF,
                show R[(nextFin (⟨j.val, by omega⟩ : Fin R'.length)).val]'(by omega) = R[j.val + 1]'(by omega) from list_get_eq hn]
            rwa [show R[nextFin j] = R[j.val + 1]'(by omega) from list_get_eq hnR] at hj
    obtain ⟨Kout, hbdO, hregO, hareaO, hperO⟩ := transport_diskTri hR'to K1
    refine ⟨Kout, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbdO, hbd1, hbdK', hpolyE_eq]
    · rw [hregO, hreg1, hregK', hreg_eq]
    · intro v hv; rw [hregO]; exact hVr1 v (hR'to.symm ▸ hv)
    · rw [hareaO, harea1, hareaK']
      unfold normArea triArea; rw [abs_of_pos hcr_pos]
      have h3pos : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
      field_simp [h3pos]; linarith
    · rw [hperO, hper1, hperK', ← hper_rel]

/-- Main theorem of `StarPoly`: ANY strictly star-shaped polygon `P` about `M` has a
`DiskTri P.toFinset` whose boundary edges are `polyEdgeSet P`, region is `starRegion M P`,
total normalized area is `4 * polySignedArea P / √3`, and total perimeter is `polyPerim P`! -/
theorem triangulate_star_poly {M : Pt} {P : List Pt} (hstar : StarPoly M P) :
    ∃ K : DiskTri P.toFinset,
      K.bdryEdges = polyEdgeSet P ∧
      K.region = starRegion M P ∧
      (∀ v ∈ P.toFinset, v ∈ K.region) ∧
      K.totalNormArea = 4 * polySignedArea P / Real.sqrt 3 ∧
      K.totalPerim = polyPerim P := by
  suffices ∀ n : ℕ, ∀ Q : List Pt, Q.length = n → StarPoly M Q →
      ∃ K : DiskTri Q.toFinset,
        K.bdryEdges = polyEdgeSet Q ∧
        K.region = starRegion M Q ∧
        (∀ v ∈ Q.toFinset, v ∈ K.region) ∧
        K.totalNormArea = 4 * polySignedArea Q / Real.sqrt 3 ∧
        K.totalPerim = polyPerim Q by
    exact this P.length P rfl hstar
  intro n
  induction n with
  | zero => intro Q hlen hs; have := hs.len_ge; omega
  | succ n ih =>
    intro Q hlen hs
    have h3 : 3 ≤ Q.length := hs.len_ge
    by_cases hm3 : Q.length = 3
    · exact starPoly_tri_base3 hs hm3
    · have h4 : 4 ≤ Q.length := by omega
      rcases starPoly_ear_or_quad hs h4 with ⟨i_ear, hcrM, hcrE⟩ | ⟨hm4, k, hfan⟩
      · -- Rotate Q so the ear vertex i_ear becomes the LAST vertex (index m - 1).
        have hinv := rotateList_invariants M Q (i_ear.val + 1) hs
        rcases hinv with ⟨hsR, htoR, hbdR, hareaR, hperR, hregR⟩
        have hRlen : (rotateList Q (i_ear.val + 1)).length = Q.length := rotateList_length Q (i_ear.val + 1)
        have h4R : 4 ≤ (rotateList Q (i_ear.val + 1)).length := by omega
        have hRm1 : (rotateList Q (i_ear.val + 1))[(rotateList Q (i_ear.val + 1)).length - 1]'(by omega) = Q[i_ear] := by
          rw [rotateList_getElem]; apply list_get_eq
          have hi := i_ear.isLt
          rw [show (rotateList Q (i_ear.val + 1)).length - 1 + (i_ear.val + 1) = i_ear.val + Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hRm2 : (rotateList Q (i_ear.val + 1))[(rotateList Q (i_ear.val + 1)).length - 2]'(by omega) = Q[prevFin i_ear] := by
          rw [rotateList_getElem]; apply list_get_eq; dsimp only [prevFin]
          rw [show (rotateList Q (i_ear.val + 1)).length - 2 + (i_ear.val + 1) = i_ear.val + Q.length - 1 by omega]
        have hR0 : (rotateList Q (i_ear.val + 1))[0]'(by omega) = Q[nextFin i_ear] := by
          rw [rotateList_getElem]; apply list_get_eq; dsimp only [nextFin]; simp
        have hcrM' : (0 : ℝ) < cross2 M
            ((rotateList Q (i_ear.val + 1))[(rotateList Q (i_ear.val + 1)).length - 2]'(by omega))
            ((rotateList Q (i_ear.val + 1))[0]'(by omega)) := by
          rw [hRm2, hR0]; exact hcrM
        have hcrE' : (0 : ℝ) ≤ cross2
            ((rotateList Q (i_ear.val + 1))[(rotateList Q (i_ear.val + 1)).length - 2]'(by omega))
            ((rotateList Q (i_ear.val + 1))[(rotateList Q (i_ear.val + 1)).length - 1]'(by omega))
            ((rotateList Q (i_ear.val + 1))[0]'(by omega)) := by
          rw [hRm2, hRm1, hR0]; exact hcrE
        have hsR' := (starPoly_ear_subpoly hsR h4R hcrM' hcrE').1
        have hR'len : ((rotateList Q (i_ear.val + 1)).take ((rotateList Q (i_ear.val + 1)).length - 1)).length = n := by
          rw [List.length_take]; omega
        obtain ⟨K', hbdK', hregK', hVrK', hareaK', hperK'⟩ := ih _ hR'len hsR'
        obtain ⟨KR, hbdKR, hregKR, hVrKR, hareaKR, hperKR⟩ :=
          starPoly_ear_step hsR h4R hcrM' hcrE' K' hbdK' hregK' hVrK' hareaK' hperK'
        obtain ⟨Kout, hbdO, hregO, hareaO, hperO⟩ := transport_diskTri htoR KR
        refine ⟨Kout, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hbdO, hbdKR, hbdR]
        · rw [hregO, hregKR, hregR]
        · intro v hv; rw [hregO]; exact hVrKR v (htoR.symm ▸ hv)
        · rw [hareaO, hareaKR, hareaR]
        · rw [hperO, hperKR, hperR]
      · have hinv := rotateList_invariants M Q k hs
        rcases hinv with ⟨hsR, htoR, hbdR, hareaR, hperR, hregR⟩
        have hRlen : (rotateList Q k).length = 4 := by rw [rotateList_length]; exact hm4
        obtain ⟨KR, hbdKR, hregKR, hVrKR, hareaKR, hperKR⟩ := starPoly_tri_quad4_raw hsR hRlen hfan
        obtain ⟨Kout, hbdO, hregO, hareaO, hperO⟩ := transport_diskTri htoR KR
        refine ⟨Kout, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hbdO, hbdKR, hbdR]
        · rw [hregO, hregKR, hregR]
        · intro v hv; rw [hregO]; exact hVrKR v (htoR.symm ▸ hv)
        · rw [hareaO, hareaKR, hareaR]
        · rw [hperO, hperKR, hperR]

end Conjectures.ArxivProblems.TriangularMinusOneAux
