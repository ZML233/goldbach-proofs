import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Conjectures.ArxivProblems.TriangularMinusOne.BoundaryDiskContainer

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.2 (Parts 1–3) of the Erdős–Oler conjecture proof (G. Wang, J. Yue, and X. Zeng,
arXiv:2612.21789v1):
- Empty unit circle for every horizontal boundary link (`empty_unit_circle_of_horiz_link`),
  forcing every boundary link of `C.Q` into any Delaunay triangulation `K_del` of `C.V`
  via `empty_disk_edge_in_delaunay` (`known:del`).
- Zero-topology affine dichotomy (`faceInt_starRegion_dichotomy`) restricting `K_del` to
  the physical subcomplex `K_phys` covering `starRegion C.M C.Q` with boundary `polyEdgeSet C.Q`,
  interior edge incidence `2`, and boundary edge incidence `1` (strictly CCW inward faces).
- Green's theorem (`∑_{f ∈ K_phys.faces} faceNormArea f = 4 * polySignedArea C.Q / √3`).
- Davis's circumradius theorem (`circumradius < 1` for every physical face) and the resulting
  pure-algebra bound `1 ≤ faceNormArea f`.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Part 1: Empty unit circle for every horizontal boundary link -/

set_option maxHeartbeats 400000 in
/-- Zero-trig empty unit circle lemma: for two unit-separated points `A, B ∈ S` with
`A 0 < B 0`, `dist A B < √3`, `0 ≤ A 1, B 1 < 1/2`, all points of `S` in `y ≥ 0`, and no point
of `S` in the open strip `A 0 < x < B 0, y < 1/2`, the lower unit circle through `A` and `B`
strictly excludes every other point `p ∈ S \ {A, B}`. -/
lemma empty_unit_circle_of_horiz_link {S : Finset Pt} {A B : Pt}
    (hA : A ∈ S) (hB : B ∈ S)
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hAx : A 0 < B 0)
    (hAy0 : 0 ≤ A 1) (hAy : A 1 < 1 / 2)
    (hBy0 : 0 ≤ B 1) (hBy : B 1 < 1 / 2)
    (hAB_lt : dist A B < Real.sqrt 3)
    (hSy : ∀ p ∈ S, 0 ≤ p 1)
    (hno_between : ∀ p ∈ S, p 1 < 1 / 2 → p 0 ≤ A 0 ∨ B 0 ≤ p 0) :
    ∃ O : Pt, distSq O A = 1 ∧ distSq O B = 1 ∧
      ∀ p ∈ S, p ≠ A → p ≠ B → 1 < distSq O p := by
  have hAB : A ≠ B := fun h => by rw [h] at hAx; exact lt_irrefl _ hAx
  set g := B 0 - A 0
  set z := B 1 - A 1
  set d := dist A B
  have hg_pos : 0 < g := by dsimp only [g]; linarith
  have hd_ge1 : 1 ≤ d := hsep hA hB hAB
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd_sq_lt3 : d ^ 2 < 3 := by
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [hAB_lt, h3, hd_pos]
  have hpyth : g ^ 2 + z ^ 2 = d ^ 2 := by
    have h := distSq_eq_dist_sq A B; unfold distSq at h; dsimp only [g, z, d]; linarith
  have hz_sq_lt : z ^ 2 < 1 / 4 := by
    have h1 : -1 / 2 < z := by dsimp only [z]; linarith
    have h2 : z < 1 / 2 := by dsimp only [z]; linarith
    nlinarith
  have hg_sq_gt : 3 / 4 < g ^ 2 := by nlinarith
  have hrad_gt : 1 / 4 < 1 - d ^ 2 / 4 := by linarith
  set h := Real.sqrt (1 - d ^ 2 / 4)
  have hh_sq : h ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith)
  have hh_gt_half : 1 / 2 < h := by nlinarith [hh_sq, hrad_gt, hh_pos]
  let O : Pt := mkPt ((A 0 + B 0) / 2 + h * z / d) ((A 1 + B 1) / 2 - h * g / d)
  have hOA : distSq O A = 1 := by
    unfold distSq; simp only [O, mkPt_zero, mkPt_one]
    have hx : (A 0 + B 0) / 2 + h * z / d - A 0 = g / 2 + h * z / d := by dsimp only [g]; ring
    have hy : (A 1 + B 1) / 2 - h * g / d - A 1 = z / 2 - h * g / d := by dsimp only [z]; ring
    rw [hx, hy]; field_simp [hd_ne]
    linear_combination (d ^ 2 + 4 * h ^ 2) * hpyth + 4 * d ^ 2 * hh_sq
  have hOB : distSq O B = 1 := by
    unfold distSq; simp only [O, mkPt_zero, mkPt_one]
    have hx : (A 0 + B 0) / 2 + h * z / d - B 0 = -g / 2 + h * z / d := by dsimp only [g]; ring
    have hy : (A 1 + B 1) / 2 - h * g / d - B 1 = -z / 2 - h * g / d := by dsimp only [z]; ring
    rw [hx, hy]; field_simp [hd_ne]
    linear_combination (d ^ 2 + 4 * h ^ 2) * hpyth + 4 * d ^ 2 * hh_sq
  have hdg_gt : 4 * h ^ 2 * z ^ 2 < d ^ 2 * g ^ 2 := by
    have h1 : 4 * h ^ 2 = 4 - d ^ 2 := by linarith
    have h2 : 4 - d ^ 2 ≤ 3 := by nlinarith
    have h3' : 4 * h ^ 2 * z ^ 2 < 3 / 4 := by nlinarith [sq_nonneg z, hz_sq_lt, h1, h2]
    have h4' : 3 / 4 < d ^ 2 * g ^ 2 := by nlinarith [hd_ge1, hg_sq_gt]
    linarith
  have hA0_lt_O0 : A 0 < O 0 := by
    simp only [O, mkPt_zero]
    have h1 : (A 0 + B 0) / 2 + h * z / d - A 0 = (d * g + 2 * h * z) / (2 * d) := by
      dsimp only [g]; field_simp [hd_ne]; ring
    have h2 : 0 < d * g + 2 * h * z := by nlinarith only [hdg_gt, mul_pos hd_pos hg_pos]
    have h3' : 0 < (d * g + 2 * h * z) / (2 * d) := div_pos h2 (by positivity)
    linarith only [h1, h3']
  have hO0_lt_B0 : O 0 < B 0 := by
    simp only [O, mkPt_zero]
    have h1 : B 0 - ((A 0 + B 0) / 2 + h * z / d) = (d * g - 2 * h * z) / (2 * d) := by
      dsimp only [g]; field_simp [hd_ne]; ring
    have h2 : 0 < d * g - 2 * h * z := by nlinarith only [hdg_gt, mul_pos hd_pos hg_pos]
    have h3' : 0 < (d * g - 2 * h * z) / (2 * d) := div_pos h2 (by positivity)
    linarith only [h1, h3']
  have hdz_lt : d ^ 2 * z ^ 2 < 4 * h ^ 2 * g ^ 2 := by
    have hdiff : 4 * h ^ 2 * g ^ 2 - d ^ 2 * z ^ 2 = d ^ 2 * (4 - d ^ 2) - 4 * z ^ 2 := by
      linear_combination (4 * g ^ 2) * hh_sq + (4 - d ^ 2) * hpyth
    have hd_sq_ge1 : 1 ≤ d ^ 2 := by nlinarith only [hd_ge1]
    have hd_bnd : 3 ≤ d ^ 2 * (4 - d ^ 2) := by nlinarith only [hd_sq_ge1, hd_sq_lt3]
    linarith only [hdiff, hd_bnd, hz_sq_lt]
  have hO1_lt_A1 : O 1 < A 1 := by
    simp only [O, mkPt_one]
    have h1 : A 1 - ((A 1 + B 1) / 2 - h * g / d) = (2 * h * g - d * z) / (2 * d) := by
      dsimp only [z]; field_simp [hd_ne]; ring
    have h2 : 0 < 2 * h * g - d * z := by nlinarith only [hdz_lt, mul_pos hh_pos hg_pos]
    have h3' : 0 < (2 * h * g - d * z) / (2 * d) := div_pos h2 (by positivity)
    linarith only [h1, h3']
  have hO1_lt_B1 : O 1 < B 1 := by
    simp only [O, mkPt_one]
    have h1 : B 1 - ((A 1 + B 1) / 2 - h * g / d) = (2 * h * g + d * z) / (2 * d) := by
      dsimp only [z]; field_simp [hd_ne]; ring
    have h2 : 0 < 2 * h * g + d * z := by nlinarith only [hdz_lt, mul_pos hh_pos hg_pos]
    have h3' : 0 < (2 * h * g + d * z) / (2 * d) := div_pos h2 (by positivity)
    linarith only [h1, h3']
  refine ⟨O, hOA, hOB, fun p hp hpA hpB => ?_⟩
  have hp1_nn : 0 ≤ p 1 := hSy p hp
  have hdAp : 1 ≤ distSq A p := distSq_ge_one_iff.mp (hsep hA hp hpA.symm)
  have hdBp : 1 ≤ distSq B p := distSq_ge_one_iff.mp (hsep hB hp hpB.symm)
  by_cases hleA : p 0 ≤ A 0
  · set α := O 0 - A 0; set β := A 1 - O 1
    set u := A 0 - p 0; set v := A 1 - p 1
    have hα : 0 < α := by dsimp only [α]; linarith only [hA0_lt_O0]
    have hβ : 0 < β := by dsimp only [β]; linarith only [hO1_lt_A1]
    have hαβ : α ^ 2 + β ^ 2 = 1 := by
      unfold distSq at hOA; dsimp only [α, β]; linear_combination hOA
    have hβ1 : β < 1 := by nlinarith only [hα, hβ, hαβ]
    have hu : 0 ≤ u := by dsimp only [u]; linarith only [hleA]
    have hv : v < 1 / 2 := by dsimp only [v]; linarith only [hAy, hp1_nn]
    have huv : 1 ≤ u ^ 2 + v ^ 2 := by unfold distSq at hdAp; dsimp only [u, v]; linarith only [hdAp]
    have hexp : distSq O p - 1 = (u ^ 2 + v ^ 2) + 2 * α * u - 2 * β * v := by
      unfold distSq; dsimp only [α, β, u, v]; linear_combination hαβ
    have h2βv : 2 * β * v < 1 := by nlinarith only [hβ, hβ1, hv]
    nlinarith only [hexp, huv, hα, hu, h2βv]
  · push Not at hleA
    by_cases hgeB : B 0 ≤ p 0
    · set α := B 0 - O 0; set β := B 1 - O 1
      set u := p 0 - B 0; set v := B 1 - p 1
      have hα : 0 < α := by dsimp only [α]; linarith only [hO0_lt_B0]
      have hβ : 0 < β := by dsimp only [β]; linarith only [hO1_lt_B1]
      have hαβ : α ^ 2 + β ^ 2 = 1 := by
        unfold distSq at hOB; dsimp only [α, β]; linear_combination hOB
      have hβ1 : β < 1 := by nlinarith only [hα, hβ, hαβ]
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hgeB]
      have hv : v < 1 / 2 := by dsimp only [v]; linarith only [hBy, hp1_nn]
      have huv : 1 ≤ u ^ 2 + v ^ 2 := by unfold distSq at hdBp; dsimp only [u, v]; linarith only [hdBp]
      have hexp : distSq O p - 1 = (u ^ 2 + v ^ 2) + 2 * α * u - 2 * β * v := by
        unfold distSq; dsimp only [α, β, u, v]; linear_combination hαβ
      have h2βv : 2 * β * v < 1 := by nlinarith only [hβ, hβ1, hv]
      nlinarith only [hexp, huv, hα, hu, h2βv]
    · push Not at hgeB
      have hp1_ge : 1 / 2 ≤ p 1 := by
        by_contra hlt; push Not at hlt
        rcases hno_between p hp hlt with h1 | h2
        · linarith only [h1, hleA]
        · linarith only [h2, hgeB]
      set px := ((p 0 - O 0) * g + (p 1 - O 1) * z) / d
      set py := (-(p 0 - O 0) * z + (p 1 - O 1) * g) / d
      have hnorm : px ^ 2 + py ^ 2 = distSq O p := by
        unfold distSq; dsimp only [px, py]; field_simp [hd_ne]
        linear_combination ((p 0 - O 0) ^ 2 + (p 1 - O 1) ^ 2) * hpyth
      have hpy_sub : d * (py - h) = (B 0 - p 0) * (p 1 - A 1) + (p 0 - A 0) * (p 1 - B 1) := by
        dsimp only [py]; simp only [O, mkPt_zero, mkPt_one]
        field_simp [hd_ne]; dsimp only [g, z]
        linear_combination (h * 2) * hpyth
      have hpy_gt_h : h < py := by
        have hpos : 0 < (B 0 - p 0) * (p 1 - A 1) + (p 0 - A 0) * (p 1 - B 1) := by
          nlinarith only [hgeB, hleA, hp1_ge, hAy, hBy]
        nlinarith only [hpy_sub, hd_pos, hpos]
      have hpy_pos : 0 < py := by linarith only [hpy_gt_h, hh_pos]
      have hdAp_eq : distSq A p = (px + d / 2) ^ 2 + (py - h) ^ 2 := by
        have hOA0 : O 0 - A 0 = g / 2 + h * z / d := by simp only [O, mkPt_zero, g]; ring
        have hOA1 : O 1 - A 1 = z / 2 - h * g / d := by simp only [O, mkPt_one, z]; ring
        have h1 : d * (px + d / 2) = (p 0 - A 0) * g + (p 1 - A 1) * z := by
          have hpx' : d * px = (p 0 - O 0) * g + (p 1 - O 1) * z := mul_div_cancel₀ _ hd_ne
          have hsub : (p 0 - O 0) * g + (p 1 - O 1) * z =
              (p 0 - A 0) * g + (p 1 - A 1) * z - (g ^ 2 + z ^ 2) / 2 := by
            rw [show p 0 - O 0 = (p 0 - A 0) - (O 0 - A 0) by ring,
                show p 1 - O 1 = (p 1 - A 1) - (O 1 - A 1) by ring, hOA0, hOA1]; ring
          linear_combination hpx' + hsub - (1 / 2) * hpyth
        have h2 : d * (py - h) = -(p 0 - A 0) * z + (p 1 - A 1) * g := by
          have hpy' : d * py = -(p 0 - O 0) * z + (p 1 - O 1) * g := mul_div_cancel₀ _ hd_ne
          have hsub : -(p 0 - O 0) * z + (p 1 - O 1) * g =
              -(p 0 - A 0) * z + (p 1 - A 1) * g + h * (g ^ 2 + z ^ 2) / d := by
            rw [show p 0 - O 0 = (p 0 - A 0) - (O 0 - A 0) by ring,
                show p 1 - O 1 = (p 1 - A 1) - (O 1 - A 1) by ring, hOA0, hOA1]; ring
          rw [mul_sub, hpy', hsub, hpyth]; field_simp [hd_ne]; ring
        have h3' : ((p 0 - A 0) * g + (p 1 - A 1) * z) ^ 2 +
            (-(p 0 - A 0) * z + (p 1 - A 1) * g) ^ 2 = distSq A p * d ^ 2 := by
          unfold distSq; dsimp only [g, z]; linear_combination ((A 0 - p 0) ^ 2 + (A 1 - p 1) ^ 2) * hpyth
        rw [← h1, ← h2] at h3'
        have h4' : d ^ 2 * ((px + d / 2) ^ 2 + (py - h) ^ 2) = d ^ 2 * distSq A p := by
          linear_combination h3'
        exact (mul_left_cancel₀ (pow_ne_zero 2 hd_ne) h4').symm
      have hdBp_eq : distSq B p = (px - d / 2) ^ 2 + (py - h) ^ 2 := by
        have hOB0 : O 0 - B 0 = -g / 2 + h * z / d := by simp only [O, mkPt_zero, g]; ring
        have hOB1 : O 1 - B 1 = -z / 2 - h * g / d := by simp only [O, mkPt_one, z]; ring
        have h1 : d * (px - d / 2) = (p 0 - B 0) * g + (p 1 - B 1) * z := by
          have hpx' : d * px = (p 0 - O 0) * g + (p 1 - O 1) * z := mul_div_cancel₀ _ hd_ne
          have hsub : (p 0 - O 0) * g + (p 1 - O 1) * z =
              (p 0 - B 0) * g + (p 1 - B 1) * z + (g ^ 2 + z ^ 2) / 2 := by
            rw [show p 0 - O 0 = (p 0 - B 0) - (O 0 - B 0) by ring,
                show p 1 - O 1 = (p 1 - B 1) - (O 1 - B 1) by ring, hOB0, hOB1]; ring
          linear_combination hpx' + hsub + (1 / 2) * hpyth
        have h2 : d * (py - h) = -(p 0 - B 0) * z + (p 1 - B 1) * g := by
          have hpy' : d * py = -(p 0 - O 0) * z + (p 1 - O 1) * g := mul_div_cancel₀ _ hd_ne
          have hsub : -(p 0 - O 0) * z + (p 1 - O 1) * g =
              -(p 0 - B 0) * z + (p 1 - B 1) * g + h * (g ^ 2 + z ^ 2) / d := by
            rw [show p 0 - O 0 = (p 0 - B 0) - (O 0 - B 0) by ring,
                show p 1 - O 1 = (p 1 - B 1) - (O 1 - B 1) by ring, hOB0, hOB1]; ring
          rw [mul_sub, hpy', hsub, hpyth]; field_simp [hd_ne]; ring
        have h3' : ((p 0 - B 0) * g + (p 1 - B 1) * z) ^ 2 +
            (-(p 0 - B 0) * z + (p 1 - B 1) * g) ^ 2 = distSq B p * d ^ 2 := by
          unfold distSq; dsimp only [g, z]; linear_combination ((B 0 - p 0) ^ 2 + (B 1 - p 1) ^ 2) * hpyth
        rw [← h1, ← h2] at h3'
        have h4' : d ^ 2 * ((px - d / 2) ^ 2 + (py - h) ^ 2) = d ^ 2 * distSq B p := by
          linear_combination h3'
        exact (mul_left_cancel₀ (pow_ne_zero 2 hd_ne) h4').symm
      by_contra hle1; push Not at hle1
      have hpy_le1 : py ≤ 1 := by nlinarith only [hnorm, sq_nonneg px, hpy_pos, hle1]
      have hpx_lo : -1 ≤ px := by nlinarith only [hnorm, sq_nonneg py, hle1]
      have hpx_hi : px ≤ 1 := by nlinarith only [hnorm, sq_nonneg py, hle1]
      have hpy_term : py ^ 2 - 2 * h * py < 0 := by nlinarith only [hpy_pos, hpy_le1, hh_gt_half]
      rcases le_total px 0 with hpx0 | hpx0
      · have hpx_term : px ^ 2 + d * px ≤ 0 := by nlinarith only [hpx_lo, hpx0, hd_ge1]
        have hsum : distSq A p = 1 + (px ^ 2 + d * px) + (py ^ 2 - 2 * h * py) := by
          rw [hdAp_eq]; linear_combination hh_sq
        linarith only [hsum, hpx_term, hpy_term, hdAp]
      · have hpx_term : px ^ 2 - d * px ≤ 0 := by nlinarith only [hpx_hi, hpx0, hd_ge1]
        have hsum : distSq B p = 1 + (px ^ 2 - d * px) + (py ^ 2 - 2 * h * py) := by
          rw [hdBp_eq]; linear_combination hh_sq
        linarith only [hsum, hpx_term, hpy_term, hdBp]

/-- Every boundary edge `s(C.Q[i], C.Q[nextFin i])` of `C.Q` belongs to ANY Delaunay
triangulation `K_del` of `C.V`. -/
lemma container_boundary_edges_in_delaunay (C : ContainerData)
    {K_del : ConvexHullTri C.V} (hdel : IsDelaunay K_del) :
    polyEdgeSet C.Q ⊆ K_del.edges := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  have hk_pos : 0 < C.k := by have := C.hk; omega
  set r := i.val / C.k
  set j := i.val % C.k
  have hr : r < C.C.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← C.hQ_len]; exact i.isLt)
  have hj : j < C.k := Nat.mod_lt i.val hk_pos
  have hr1 : (r + 1) % C.C.length < C.C.length :=
    Nat.mod_lt _ (by rw [C.hC_len]; cases C.isRhom <;> simp)
  have hQ_pos : 0 < C.Q.length := by rw [C.hQ_len, C.hC_len]; cases C.isRhom <;> simp <;> omega
  have hi_eq : r * C.k + j = i.val := by have := Nat.div_add_mod i.val C.k; dsimp only [r, j]; linarith
  have hA_eq : C.Q[r * C.k + j]'(by rw [hi_eq]; exact i.isLt) = C.Q[i] := list_get_eq hi_eq
  have hB_eq : C.Q[(r * C.k + j + 1) % C.Q.length]'(Nat.mod_lt _ hQ_pos) = C.Q[nextFin i] :=
    list_get_eq (by dsimp only [nextFin]; rw [hi_eq])
  let U := C.C[r]'hr
  let W := C.C[(r + 1) % C.C.length]'hr1
  let f := toHoriz U W C.ℓ
  have hdUW : distSq U W = C.ℓ ^ 2 := C.hside_len r hr
  have hch := C.hside_chain_x_lt r hr j hj
  dsimp only at hch
  rw [hA_eq, hB_eq] at hch
  rcases hch with ⟨_, hAx, _, hAy0, hAy, hBy0, hBy, hno⟩
  set S' := C.V.image f
  have hQiV : C.Q[i] ∈ C.V := C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem _))
  have hQnV : C.Q[nextFin i] ∈ C.V := C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem _))
  have hS'_sep : Set.Pairwise (S' : Set Pt) (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    simp only [S', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    rw [toHoriz_dist C.hℓ_pos hdUW]
    exact C.hsep ha hb (fun h => hxy (congrArg f h))
  have hAB_lt : dist (f C.Q[i]) (f C.Q[nextFin i]) < Real.sqrt 3 := by
    rw [toHoriz_dist C.hℓ_pos hdUW]; exact C.hlink_lt_sqrt3 i
  obtain ⟨O', hO'A, hO'B, hO'strict⟩ := empty_unit_circle_of_horiz_link
    (Finset.mem_image_of_mem f hQiV) (Finset.mem_image_of_mem f hQnV)
    hS'_sep hAx hAy0 hAy hBy0 hBy hAB_lt
    (fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact C.hside_y_nn r hr p hp)
    (fun q hq hqy => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hno p hp hqy)
  let O := fromHoriz U W C.ℓ O'
  have hdist_pull : ∀ v : Pt, distSq O v = distSq O' (f v) := fun v => by
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq]
    congr 1; rw [← toHoriz_dist C.hℓ_pos hdUW, show toHoriz U W C.ℓ O = O' from toHoriz_fromHoriz C.hℓ_pos hdUW O']
  have hne : C.Q[i] ≠ C.Q[nextFin i] := fun h => by
    have := congrArg (fun p : Pt => (f p) 0) h; linarith
  exact empty_disk_edge_in_delaunay hdel hQiV hQnV hne (r := 1)
    (by rw [hdist_pull, one_pow]; exact hO'A)
    (by rw [hdist_pull, one_pow]; exact hO'B)
    (fun v hv hv1 hv2 => by
      rw [hdist_pull, one_pow]
      exact hO'strict (f v) (Finset.mem_image_of_mem f hv)
        (fun h => hv1 (toHoriz_inj C.hℓ_pos hdUW h))
        (fun h => hv2 (toHoriz_inj C.hℓ_pos hdUW h)))

/-! ### Part 2: Zero-topology star-region affine geometry and face-interior dichotomy -/

private lemma convex_faceInt (f : Finset Pt) : Convex ℝ (faceInt f) := by
  rintro x ⟨wx, hwx, hsx, rfl⟩ y ⟨wy, hwy, hsy, rfl⟩ a b ha hb hab
  refine ⟨fun v => a * wx v + b * wy v, fun v hv => ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      dsimp only; rw [zero_mul, zero_add, hb1, one_mul]; exact hwy v hv
    · have := mul_pos ha' (hwx v hv); have := mul_nonneg hb (le_of_lt (hwy v hv)); linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsx, hsy]; linarith
  · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

private lemma cross2_affine_step (a b x d : Pt) (t : ℝ) :
    cross2 a b (x + t • d) = cross2 a b x + t * ((b 0 - a 0) * d 1 - (b 1 - a 1) * d 0) := by
  unfold cross2
  change (b 0 - a 0) * ((x 1 + t * d 1) - a 1) - (b 1 - a 1) * ((x 0 + t * d 0) - a 0) = _
  ring

lemma cross2_seg_interp (a b p q : Pt) (t : ℝ) :
    cross2 a b ((1 - t) • p + t • q) = (1 - t) * cross2 a b p + t * cross2 a b q := by
  unfold cross2
  change (b 0 - a 0) * (((1 - t) * p 1 + t * q 1) - a 1) -
    (b 1 - a 1) * (((1 - t) * p 0 + t * q 0) - a 0) = _
  ring

private lemma fin_pigeonhole_inf {m : ℕ} (s : ℕ → Fin m) :
    ∃ i : Fin m, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ s n = i := by
  by_contra h; push Not at h
  choose N hN using h
  let M := Finset.univ.sup N
  have hle : N (s M) ≤ M := Finset.le_sup (Finset.mem_univ (s M))
  exact hN (s M) M hle rfl

private lemma finset_pigeonhole_inf {α : Type*} (S : Finset α) (f : ℕ → α) (hf : ∀ n, f n ∈ S) :
    ∃ a ∈ S, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n = a := by
  by_contra h; push Not at h
  have hN : ∀ a : S, ∃ N : ℕ, ∀ n, N ≤ n → f n ≠ a.val := fun a => h a.val a.property
  choose N hN using hN
  let M := (Finset.univ : Finset S).sup N
  have hmem : (⟨f M, hf M⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
  have hle : N ⟨f M, hf M⟩ ≤ M := Finset.le_sup hmem
  exact hN ⟨f M, hf M⟩ M hle rfl

/-- In a `StarPoly M Q`, any point strictly inside the open cone of sector `i` cannot lie in the
closed sector triangle of any other `j ≠ i`. -/
lemma starPoly_unique_sector {M : Pt} {Q : List Pt} (hstar : StarPoly M Q)
    {i j : Fin Q.length} (hne : j ≠ i) {p : Pt}
    (h1 : 0 < cross2 M Q[i] p) (h2 : 0 < cross2 M p Q[nextFin i]) :
    p ∉ closedTri ({M, Q[j], Q[nextFin j]} : Finset Pt) := by
  intro hpj
  have hcr_i := hstar.ccw i
  have hcr_j := hstar.ccw j
  have hsum_pos : 0 < cross2 M Q[i] p + cross2 M p Q[nextFin i] := by linarith
  set t := min (1 / 2 : ℝ) (cross2 M Q[i] Q[nextFin i] / (2 * (cross2 M Q[i] p + cross2 M p Q[nextFin i])))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hcr_i (by linarith))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_bnd : t * (cross2 M Q[i] p + cross2 M p Q[nextFin i]) ≤ cross2 M Q[i] Q[nextFin i] / 2 := by
    have hle := min_le_right (1 / 2 : ℝ) (cross2 M Q[i] Q[nextFin i] / (2 * (cross2 M Q[i] p + cross2 M p Q[nextFin i])))
    have hpos2 : 0 < 2 * (cross2 M Q[i] p + cross2 M p Q[nextFin i]) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos2)
    rw [div_mul_cancel₀ _ (ne_of_gt hpos2)] at hmul
    linarith
  set q := (1 - t) • M + t • p
  have hq_int_i : q ∈ faceInt ({M, Q[i], Q[nextFin i]} : Finset Pt) := by
    rw [mem_faceInt_iff_cross2 hcr_i]
    have hc1 : cross2 M Q[i] q = t * cross2 M Q[i] p := by
      dsimp only [q]; rw [cross2_seg_interp]; unfold cross2; ring
    have hc2 : cross2 Q[nextFin i] M q = t * cross2 M p Q[nextFin i] := by
      dsimp only [q]; rw [cross2_seg_interp]; unfold cross2; ring
    have hc3 : cross2 Q[i] Q[nextFin i] q =
        cross2 M Q[i] Q[nextFin i] - t * (cross2 M Q[i] p + cross2 M p Q[nextFin i]) := by
      dsimp only [q]; rw [cross2_seg_interp]; unfold cross2; ring
    exact ⟨by linarith, by rw [hc2]; exact mul_pos ht0 h2, by rw [hc1]; exact mul_pos ht0 h1⟩
  -- Since `M, p ∈ closedTri {M, Q[j], Q[nextFin j]}` and `0 < t < 1`, `q` has positive barycentric weight on `M`!
  rcases mem_closedTri_triple.mp hpj with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  have hq_bar : q = ((1 - t) + t * u) • M + (t * v) • Q[j] + (t * w) • Q[nextFin j] := by
    dsimp only [q]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hu' : 0 < (1 - t) + t * u := by nlinarith
  have hv' : 0 ≤ t * v := mul_nonneg (le_of_lt ht0) hv
  have hw' : 0 ≤ t * w := mul_nonneg (le_of_lt ht0) hw
  have hsum' : ((1 - t) + t * u) + t * v + t * w = 1 := by linear_combination t * hsum
  have hq_ne_M : q ≠ M := fun h => by
    have h1' := ((mem_faceInt_iff_cross2 hcr_i).mp hq_int_i).2.2
    rw [h] at h1'; unfold cross2 at h1'; linarith
  by_cases hv0 : t * v = 0
  · by_cases hw0 : t * w = 0
    · have hu1 : (1 - t) + t * u = 1 := by linarith
      apply hq_ne_M; rw [hq_bar, hu1, hv0, hw0]; simp
    · have hw_pos : 0 < t * w := lt_of_le_of_ne hw' (Ne.symm hw0)
      have hq_ray : q ∈ openSeg M Q[nextFin j] :=
        ⟨t * w, hw_pos, by linarith, by rw [hq_bar, hv0, zero_smul, add_zero, show (1 - t) + t * u = 1 - t * w by linarith]⟩
      exact Set.disjoint_left.mp (hstar.disj_ray_tri (nextFin j) i) hq_ray hq_int_i
  · have hv_pos : 0 < t * v := lt_of_le_of_ne hv' (Ne.symm hv0)
    by_cases hw0 : t * w = 0
    · have hq_ray : q ∈ openSeg M Q[j] :=
        ⟨t * v, hv_pos, by linarith, by rw [hq_bar, hw0, zero_smul, add_zero, show (1 - t) + t * u = 1 - t * v by linarith]⟩
      exact Set.disjoint_left.mp (hstar.disj_ray_tri j i) hq_ray hq_int_i
    · have hw_pos : 0 < t * w := lt_of_le_of_ne hw' (Ne.symm hw0)
      have hM_ne_j : M ≠ Q[j] := fun h => by rw [← h] at hcr_j; unfold cross2 at hcr_j; linarith
      have hM_ne_jn : M ≠ Q[nextFin j] := fun h => by rw [← h] at hcr_j; unfold cross2 at hcr_j; linarith
      have hj_ne_jn : Q[j] ≠ Q[nextFin j] := fun h => by rw [h] at hcr_j; unfold cross2 at hcr_j; linarith
      have hq_int_j : q ∈ faceInt ({M, Q[j], Q[nextFin j]} : Finset Pt) :=
        (mem_faceInt_triple hM_ne_j hM_ne_jn hj_ne_jn).mpr ⟨_, _, _, hu', hv_pos, hw_pos, hsum', hq_bar⟩
      exact Set.disjoint_left.mp (hstar.disj_tri j i hne) hq_int_j hq_int_i

/-- `closedTri {a, b, c}` is sequentially closed under Euclidean convergence. -/
private lemma closedTri_of_tendsto {a b c x : Pt} (hcr : 0 < cross2 a b c)
    (z : ℕ → Pt) (hz : ∀ n, z n ∈ closedTri ({a, b, c} : Finset Pt))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, dist (z n) x < ε) :
    x ∈ closedTri ({a, b, c} : Finset Pt) := by
  have hstep : ∀ u v : Pt, (∀ n, 0 ≤ cross2 u v (z n)) → 0 ≤ cross2 u v x := by
    intro u v hnn
    by_contra hneg; push Not at hneg
    set L := |v 0 - u 0| + |v 1 - u 1| + 1
    have hL : 0 < L := by dsimp only [L]; linarith [abs_nonneg (v 0 - u 0), abs_nonneg (v 1 - u 1)]
    obtain ⟨n, hn⟩ := hlim ((-cross2 u v x) / L) (div_pos (by linarith) hL)
    have hdx : |z n 0 - x 0| ≤ dist (z n) x := by
      have h := distSq_eq_dist_sq (z n) x; unfold distSq at h
      have h1 : (z n 0 - x 0) ^ 2 ≤ (dist (z n) x) ^ 2 := by nlinarith [sq_nonneg (z n 1 - x 1)]
      exact abs_le_of_sq_le_sq h1 dist_nonneg
    have hdy : |z n 1 - x 1| ≤ dist (z n) x := by
      have h := distSq_eq_dist_sq (z n) x; unfold distSq at h
      have h1 : (z n 1 - x 1) ^ 2 ≤ (dist (z n) x) ^ 2 := by nlinarith [sq_nonneg (z n 0 - x 0)]
      exact abs_le_of_sq_le_sq h1 dist_nonneg
    have hdiff : cross2 u v (z n) - cross2 u v x =
        (v 0 - u 0) * (z n 1 - x 1) - (v 1 - u 1) * (z n 0 - x 0) := by unfold cross2; ring
    have habs : cross2 u v (z n) - cross2 u v x ≤ L * dist (z n) x := by
      have h1 : (v 0 - u 0) * (z n 1 - x 1) ≤ |v 0 - u 0| * |z n 1 - x 1| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : -(v 1 - u 1) * (z n 0 - x 0) ≤ |v 1 - u 1| * |z n 0 - x 0| := by
        have := le_abs_self (-(v 1 - u 1) * (z n 0 - x 0)); rw [abs_mul, abs_neg] at this; exact this
      dsimp only [L]
      nlinarith [abs_nonneg (v 0 - u 0), abs_nonneg (v 1 - u 1), dist_nonneg (x := z n) (y := x)]
    have hmul : L * dist (z n) x < -cross2 u v x := by
      have := mul_lt_mul_of_pos_left hn hL; rwa [mul_div_cancel₀ _ (ne_of_gt hL)] at this
    linarith [hnn n]
  rw [mem_closedTri_iff_cross2 hcr]
  exact ⟨hstep b c (fun n => ((mem_closedTri_iff_cross2 hcr).mp (hz n)).1),
         hstep c a (fun n => ((mem_closedTri_iff_cross2 hcr).mp (hz n)).2.1),
         hstep a b (fun n => ((mem_closedTri_iff_cross2 hcr).mp (hz n)).2.2)⟩

/-- `starRegion M Q` is sequentially closed under Euclidean convergence. -/
lemma starRegion_of_tendsto {M : Pt} {Q : List Pt} (hstar : StarPoly M Q)
    (z : ℕ → Pt) (hz : ∀ n, z n ∈ starRegion M Q) (x : Pt)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ dist (z n) x < ε) :
    x ∈ starRegion M Q := by
  -- Extract sector index for each n:
  have hsec : ∀ n, ∃ i : Fin Q.length, z n ∈ closedTri ({M, Q[i], Q[nextFin i]} : Finset Pt) :=
    fun n => Set.mem_iUnion.mp (hz n)
  choose s hs using hsec
  -- Wait: need infinitely many n with BOTH `s n = i` AND `dist (z n) x < ε`!
  -- Build a decreasing subsequence `z (k n)` with `dist (z (k n)) x < 1 / (n + 1)` first!
  have hsub : ∀ n : ℕ, ∃ m : ℕ, dist (z m) x < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨m, _, hm⟩ := hlim (1 / ((n : ℝ) + 1)) (by positivity) 0; exact ⟨m, hm⟩
  choose idx hidx using hsub
  obtain ⟨i, hi_inf⟩ := fin_pigeonhole_inf (fun n => s (idx n))
  refine Set.mem_iUnion.mpr ⟨i, closedTri_of_tendsto (hstar.ccw i) (fun n => ?_) ?_ ?_⟩
  · -- Subsequence of indices `m_n ≥ n` with `s (idx m_n) = i`
    exact z (idx (hi_inf n).choose)
  · intro n
    have hmem := hs (idx (hi_inf n).choose)
    rwa [(hi_inf n).choose_spec.2] at hmem
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, lt_trans (hidx (hi_inf N).choose) ?_⟩
    have hge : (N : ℝ) ≤ ((hi_inf N).choose : ℝ) := by exact_mod_cast (hi_inf N).choose_spec.1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((hi_inf N).choose : ℝ) + 1)]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith

/-- Any point `x ∈ starRegion M Q` that does not lie on any closed boundary edge `Q[i] Q[nextFin i]`
remains inside `starRegion M Q` along small steps `x + δ • d` in EVERY direction `d`. -/
lemma starRegion_step_away_from_bdry {M : Pt} {Q : List Pt} (hstar : StarPoly M Q)
    {x : Pt} (hx : x ∈ starRegion M Q)
    (hnot_v : ∀ i : Fin Q.length, x ≠ Q[i])
    (hnot_e : ∀ i : Fin Q.length, x ∉ openSeg Q[i] Q[nextFin i]) (d : Pt) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → x + δ • d ∈ starRegion M Q := by
  have hnext_prev : ∀ j : Fin Q.length, nextFin (prevFin j) = j := fun j => by
    apply Fin.ext; dsimp only [nextFin, prevFin]; have hm := hstar.len_ge; have hj := j.isLt
    by_cases h0 : j.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show Q.length - 1 < Q.length by omega),
          show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self]
    · rw [show j.val + Q.length - 1 = (j.val - 1) + Q.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show j.val - 1 < Q.length by omega), show j.val - 1 + 1 = j.val by omega,
          Nat.mod_eq_of_lt hj]
  have hopen_pos : ∀ a b : Pt, 0 < cross2 a b x →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → 0 ≤ cross2 a b (x + δ • d) := by
    intro a b hpos
    set slope := (b 0 - a 0) * d 1 - (b 1 - a 1) * d 0
    refine ⟨cross2 a b x / (|slope| + 1), div_pos hpos (by linarith [abs_nonneg slope]), fun δ hδ0 hδle => ?_⟩
    rw [cross2_affine_step]
    have h1 : -|slope| ≤ slope := neg_abs_le slope
    have h2 : δ * |slope| ≤ δ * (|slope| + 1) := by nlinarith
    have h3 : δ * (|slope| + 1) ≤ cross2 a b x := by
      have := mul_le_mul_of_nonneg_right hδle (by linarith [abs_nonneg slope] : 0 ≤ |slope| + 1)
      rwa [div_mul_cancel₀ _ (by linarith [abs_nonneg slope] : |slope| + 1 ≠ 0)] at this
    nlinarith
  have hray_step : ∀ j : Fin Q.length, x ∈ openSeg M Q[j] →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → x + δ • d ∈ starRegion M Q := by
    intro j ⟨s, hs0, hs1, hx_eq⟩
    have hcr_j := hstar.ccw j
    have hcr_p : 0 < cross2 M Q[prevFin j] Q[j] := by
      have h := hstar.ccw (prevFin j); simpa only [hnext_prev] using h
    have hcr_Mjx : cross2 M Q[j] x = 0 := by rw [hx_eq, cross2_seg_interp]; unfold cross2; ring
    have hslope_eq : ∀ δ : ℝ, cross2 M Q[j] (x + δ • d) = δ * ((Q[j] 0 - M 0) * d 1 - (Q[j] 1 - M 1) * d 0) := by
      intro δ; rw [cross2_affine_step, hcr_Mjx, zero_add]
    rcases le_total 0 ((Q[j] 0 - M 0) * d 1 - (Q[j] 1 - M 1) * d 0) with hge | hle
    · -- Step into sector j:
      have h1 : 0 < cross2 Q[j] Q[nextFin j] x := by
        rw [hx_eq, cross2_seg_interp]
        have : cross2 Q[j] Q[nextFin j] M = cross2 M Q[j] Q[nextFin j] := by unfold cross2; ring
        have : cross2 Q[j] Q[nextFin j] Q[j] = 0 := by unfold cross2; ring
        nlinarith
      have h2 : 0 < cross2 Q[nextFin j] M x := by
        rw [hx_eq, cross2_seg_interp]
        have : cross2 Q[nextFin j] M M = 0 := by unfold cross2; ring
        have : cross2 Q[nextFin j] M Q[j] = cross2 M Q[j] Q[nextFin j] := by unfold cross2; ring
        nlinarith
      obtain ⟨δ₁, hδ1, hP1⟩ := hopen_pos Q[j] Q[nextFin j] h1
      obtain ⟨δ₂, hδ2, hP2⟩ := hopen_pos Q[nextFin j] M h2
      refine ⟨min δ₁ δ₂, lt_min hδ1 hδ2, fun δ hδ0 hδle => Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
      rw [mem_closedTri_iff_cross2 hcr_j]
      exact ⟨hP1 δ (le_of_lt hδ0) (le_trans hδle (min_le_left _ _)),
             hP2 δ (le_of_lt hδ0) (le_trans hδle (min_le_right _ _)),
             by rw [hslope_eq]; exact mul_nonneg (le_of_lt hδ0) hge⟩
    · -- Step into sector prevFin j:
      set p := prevFin j
      have h1 : 0 < cross2 Q[p] Q[j] x := by
        rw [hx_eq, cross2_seg_interp]
        have : cross2 Q[p] Q[j] M = cross2 M Q[p] Q[j] := by unfold cross2; ring
        have : cross2 Q[p] Q[j] Q[j] = 0 := by unfold cross2; ring
        nlinarith
      have h2 : 0 < cross2 M Q[p] x := by
        rw [hx_eq, cross2_seg_interp]
        have : cross2 M Q[p] M = 0 := by unfold cross2; ring
        nlinarith
      obtain ⟨δ₁, hδ1, hP1⟩ := hopen_pos Q[p] Q[j] h1
      obtain ⟨δ₂, hδ2, hP2⟩ := hopen_pos M Q[p] h2
      refine ⟨min δ₁ δ₂, lt_min hδ1 hδ2, fun δ hδ0 hδle => Set.mem_iUnion.mpr ⟨p, ?_⟩⟩
      have hnp : nextFin p = j := hnext_prev j
      simp only [hnp]; rw [mem_closedTri_iff_cross2 hcr_p]
      refine ⟨hP1 δ (le_of_lt hδ0) (le_trans hδle (min_le_left _ _)), ?_,
              hP2 δ (le_of_lt hδ0) (le_trans hδle (min_le_right _ _))⟩
      have hanti : cross2 Q[j] M (x + δ • d) = -cross2 M Q[j] (x + δ • d) := by unfold cross2; ring
      rw [hanti, hslope_eq]; nlinarith
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  have hcr_i := hstar.ccw i
  rcases closedTri_decomp_cases hcr_i hxi with hxM | hEq1 | hEq2 | hRay1 | hEdge | hRay2 | hInt
  · -- x = M: use hstar.cover_rays (M + d)
    obtain ⟨j, hj1, hj2⟩ := hstar.cover_rays (M + d)
    have hcr_j := hstar.ccw j
    have h0 : 0 < cross2 Q[j] Q[nextFin j] x := by
      rw [hxM]
      have : cross2 Q[j] Q[nextFin j] M = cross2 M Q[j] Q[nextFin j] := by unfold cross2; ring
      linarith
    obtain ⟨δ₁, hδ1, hP1⟩ := hopen_pos Q[j] Q[nextFin j] h0
    refine ⟨δ₁, hδ1, fun δ hδ0 hδle => Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    rw [mem_closedTri_iff_cross2 hcr_j]
    have hM1 : cross2 M Q[j] (x + δ • d) = δ * cross2 M Q[j] (M + d) := by
      rw [hxM]; unfold cross2
      change (Q[j] 0 - M 0) * ((M 1 + δ * d 1) - M 1) - (Q[j] 1 - M 1) * ((M 0 + δ * d 0) - M 0) =
        δ * ((Q[j] 0 - M 0) * ((M 1 + d 1) - M 1) - (Q[j] 1 - M 1) * ((M 0 + d 0) - M 0)); ring
    have hM2 : cross2 Q[nextFin j] M (x + δ • d) = δ * cross2 M (M + d) Q[nextFin j] := by
      rw [hxM]; unfold cross2
      change (M 0 - Q[nextFin j] 0) * ((M 1 + δ * d 1) - Q[nextFin j] 1) -
        (M 1 - Q[nextFin j] 1) * ((M 0 + δ * d 0) - Q[nextFin j] 0) =
        δ * (((M 0 + d 0) - M 0) * (Q[nextFin j] 1 - M 1) - ((M 1 + d 1) - M 1) * (Q[nextFin j] 0 - M 0)); ring
    exact ⟨hP1 δ (le_of_lt hδ0) hδle, by rw [hM2]; exact mul_nonneg (le_of_lt hδ0) hj2,
           by rw [hM1]; exact mul_nonneg (le_of_lt hδ0) hj1⟩
  · exact absurd hEq1 (hnot_v i)
  · exact absurd hEq2 (hnot_v (nextFin i))
  · exact hray_step i hRay1
  · exact absurd hEdge (hnot_e i)
  · exact hray_step (nextFin i) (openSeg_symm Q[nextFin i] M ▸ hRay2)
  · have ⟨h1, h2, h3⟩ := (mem_faceInt_iff_cross2 hcr_i).mp hInt
    obtain ⟨δ₁, hδ1, hP1⟩ := hopen_pos Q[i] Q[nextFin i] h1
    obtain ⟨δ₂, hδ2, hP2⟩ := hopen_pos Q[nextFin i] M h2
    obtain ⟨δ₃, hδ3, hP3⟩ := hopen_pos M Q[i] h3
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ1 (lt_min hδ2 hδ3), fun δ hδ0 hδle => Set.mem_iUnion.mpr ⟨i, ?_⟩⟩
    rw [mem_closedTri_iff_cross2 hcr_i]
    exact ⟨hP1 δ (le_of_lt hδ0) (le_trans hδle (min_le_left _ _)),
           hP2 δ (le_of_lt hδ0) (le_trans hδle (le_trans (min_le_right _ _) (min_le_left _ _))),
           hP3 δ (le_of_lt hδ0) (le_trans hδle (le_trans (min_le_right _ _) (min_le_right _ _)))⟩

/-- Face-interior dichotomy: if `f ∈ K_del.faces` and `polyEdgeSet C.Q ⊆ K_del.edges`, then
either `faceInt f ⊆ starRegion C.M C.Q` or `Disjoint (faceInt f) (starRegion C.M C.Q)`. -/
lemma faceInt_starRegion_dichotomy (C : ContainerData)
    {K_del : ConvexHullTri C.V} (hbd_in : polyEdgeSet C.Q ⊆ K_del.edges)
    {f : Finset Pt} (hf : f ∈ K_del.faces)
    {p q : Pt} (hp : p ∈ faceInt f) (hp_in : p ∈ starRegion C.M C.Q) (hq : q ∈ faceInt f) :
    q ∈ starRegion C.M C.Q := by
  by_contra hq_out
  let γ : ℝ → Pt := fun t => (1 - t) • p + t • q
  have hγ_int : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → γ t ∈ faceInt f := fun t ht0 ht1 =>
    convex_faceInt f hp hq (by linarith) ht0 (by linarith)
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ γ t ∈ starRegion C.M C.Q}
  have h0T : (0 : ℝ) ∈ T := ⟨le_rfl, by norm_num, by simpa [γ] using hp_in⟩
  have hbdd : BddAbove T := ⟨1, fun _ ht => ht.2.1⟩
  set tStar := sSup T
  have htStar_ge0 : 0 ≤ tStar := le_csSup hbdd h0T
  have htStar_le1 : tStar ≤ 1 := csSup_le ⟨0, h0T⟩ (fun _ ht => ht.2.1)
  have htStar_in : γ tStar ∈ starRegion C.M C.Q := by
    by_cases h0 : tStar = 0
    · rw [h0]; simpa [γ] using hp_in
    · have hpos : 0 < tStar := lt_of_le_of_ne htStar_ge0 (Ne.symm h0)
      have hex : ∀ n : ℕ, ∃ t ∈ T, tStar - 1 / ((n : ℝ) + 1) < t ∧ t ≤ tStar := fun n => by
        have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨t, htT, hlt⟩ := (lt_csSup_iff hbdd ⟨0, h0T⟩).mp (sub_lt_self tStar hpos_n)
        exact ⟨t, htT, hlt, le_csSup hbdd htT⟩
      choose tn htnT htn_lo htn_hi using hex
      refine starRegion_of_tendsto C.hstar (fun n => γ (tn n)) (fun n => (htnT n).2.2) (γ tStar) ?_
      intro ε hε N
      set D := dist p q + 1
      have hD : 0 < D := by dsimp only [D]; linarith [dist_nonneg (x := p) (y := q)]
      obtain ⟨M, hM⟩ := exists_nat_gt (D / ε)
      refine ⟨max N M, le_max_left _ _, ?_⟩
      set n := max N M
      have hdist_eq : dist (γ (tn n)) (γ tStar) = (tStar - tn n) * dist p q := by
        have hsub : γ (tn n) - γ tStar = (tStar - tn n) • (p - q) := by
          dsimp only [γ]; apply pt_ext <;> (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [htn_hi n]), ← dist_eq_norm]
      rw [hdist_eq]
      have hdiff_lt : tStar - tn n < 1 / ((n : ℝ) + 1) := by linarith [htn_lo n]
      have hn_ge : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N M
      have h1 : D < ε * ((n : ℝ) + 1) := by
        have := (div_lt_iff₀ hε).mp hM; nlinarith
      have h2 : (tStar - tn n) * dist p q ≤ (tStar - tn n) * D :=
        mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) (by linarith [htn_hi n])
      have h3 : (tStar - tn n) * D < (1 / ((n : ℝ) + 1)) * D := mul_lt_mul_of_pos_right hdiff_lt hD
      have h4 : (1 / ((n : ℝ) + 1)) * D < ε := by
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
      linarith
  have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_le1 fun h1 => hq_out (by simpa [γ, h1] using htStar_in)
  have hx_int : γ tStar ∈ faceInt f := hγ_int tStar htStar_ge0 htStar_le1
  have hnot_v : ∀ i : Fin C.Q.length, γ tStar ≠ C.Q[i] := fun i heq =>
    K_del.disj_v_f C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem _))) f hf (heq ▸ hx_int)
  have hnot_e : ∀ i : Fin C.Q.length, γ tStar ∉ openSeg C.Q[i] C.Q[nextFin i] := fun i hmem =>
    Set.disjoint_left.mp (K_del.disj_e_f s(C.Q[i], C.Q[nextFin i])
      (hbd_in (Finset.mem_image_of_mem _ (Finset.mem_univ i))) f hf) hmem hx_int
  obtain ⟨δ₀, hδ0, hstep⟩ := starRegion_step_away_from_bdry C.hstar htStar_in hnot_v hnot_e (q - p)
  set δ := min δ₀ (1 - tStar)
  have hδ_pos : 0 < δ := lt_min hδ0 (by linarith)
  have hγ_step : γ (tStar + δ) = γ tStar + δ • (q - p) := by
    dsimp only [γ]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hmemT : tStar + δ ∈ T := ⟨by linarith, by linarith [min_le_right δ₀ (1 - tStar)],
    by rw [hγ_step]; exact hstep δ hδ_pos (min_le_left _ _)⟩
  linarith [le_csSup hbdd hmemT]

/-! ### Part 3: Building the physical complex `K_phys`, `covers`, `edgeInc`, and Green's theorem -/

/-- Any nondegenerate open triangle contains a point avoiding finitely many points and finitely many lines. -/
lemma exists_avoid_lines_in_faceInt {a b c : Pt} (hcr : cross2 a b c ≠ 0)
    (V : Finset Pt) (E : Finset (Pt × Pt)) (hE : ∀ p ∈ E, p.1 ≠ p.2) :
    ∃ z ∈ faceInt ({a, b, c} : Finset Pt), z ∉ V ∧ ∀ p ∈ E, cross2 p.1 p.2 z ≠ 0 := by
  have hab : a ≠ b := fun h => hcr (by subst h; unfold cross2; ring)
  have hac : a ≠ c := fun h => hcr (by subst h; unfold cross2; ring)
  have hbc : b ≠ c := fun h => hcr (by subst h; unfold cross2; ring)
  let g : ℝ → ℝ → Pt := fun s t => (1 - s - t) • a + s • b + t • c
  have hlin : ∀ (u v : Pt) (s t : ℝ),
      cross2 u v (g s t) = cross2 u v a + s * (cross2 u v b - cross2 u v a) +
        t * (cross2 u v c - cross2 u v a) := by
    intro u v s t; dsimp only [g]; unfold cross2
    change (v 0 - u 0) * (((1 - s - t) * a 1 + s * b 1 + t * c 1) - u 1) -
      (v 1 - u 1) * (((1 - s - t) * a 0 + s * b 0 + t * c 0) - u 0) = _
    ring
  have hnot_both_zero : ∀ p ∈ E,
      cross2 p.1 p.2 b - cross2 p.1 p.2 a ≠ 0 ∨ cross2 p.1 p.2 c - cross2 p.1 p.2 a ≠ 0 := by
    intro ⟨u, v⟩ hp; by_contra h; push Not at h
    have h1 : (v 0 - u 0) * (b 1 - a 1) - (v 1 - u 1) * (b 0 - a 0) = 0 := by
      unfold cross2 at h; linarith [h.1]
    have h2 : (v 0 - u 0) * (c 1 - a 1) - (v 1 - u 1) * (c 0 - a 0) = 0 := by
      unfold cross2 at h; linarith [h.2]
    have hx : (v 0 - u 0) * cross2 a b c = 0 := by unfold cross2; linear_combination -(c 0 - a 0) * h1 + (b 0 - a 0) * h2
    have hy : (v 1 - u 1) * cross2 a b c = 0 := by unfold cross2; linear_combination -(c 1 - a 1) * h1 + (b 1 - a 1) * h2
    have hvx : v 0 = u 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hcr)
    have hvy : v 1 = u 1 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hcr)
    exact hE (u, v) hp (pt_ext hvx.symm hvy.symm)
  let badS : Finset ℝ := E.image fun p => -(cross2 p.1 p.2 a) / (cross2 p.1 p.2 b - cross2 p.1 p.2 a)
  have hIoo_inf : (Set.Ioo (0 : ℝ) (1 / 2)).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨s₀, hs₀_mem, hs₀_not⟩ := (hIoo_inf.sdiff badS.finite_toSet).nonempty
  have hs₀_not' : s₀ ∉ badS := hs₀_not
  let badT_E : Finset ℝ := E.image fun p =>
    -(cross2 p.1 p.2 a + s₀ * (cross2 p.1 p.2 b - cross2 p.1 p.2 a)) / (cross2 p.1 p.2 c - cross2 p.1 p.2 a)
  let badT_V : Finset ℝ := V.image fun v =>
    if c 0 ≠ a 0 then (v 0 - (1 - s₀) * a 0 - s₀ * b 0) / (c 0 - a 0)
    else (v 1 - (1 - s₀) * a 1 - s₀ * b 1) / (c 1 - a 1)
  obtain ⟨t₀, ht₀_mem, ht₀_not⟩ := (hIoo_inf.sdiff (badT_E ∪ badT_V).finite_toSet).nonempty
  have ht₀_notE : t₀ ∉ badT_E := fun h => ht₀_not (Finset.mem_union_left _ h)
  have ht₀_notV : t₀ ∉ badT_V := fun h => ht₀_not (Finset.mem_union_right _ h)
  refine ⟨g s₀ t₀, (mem_faceInt_triple hab hac hbc).mpr
    ⟨1 - s₀ - t₀, s₀, t₀, by linarith [hs₀_mem.2, ht₀_mem.2], hs₀_mem.1, ht₀_mem.1, by ring, rfl⟩, ?_, ?_⟩
  · intro hv; apply ht₀_notV
    refine Finset.mem_image.mpr ⟨g s₀ t₀, hv, ?_⟩
    by_cases hcx : c 0 ≠ a 0
    · rw [if_pos hcx]
      have hne : c 0 - a 0 ≠ 0 := sub_ne_zero.mpr hcx
      dsimp only [g]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hne]; ring
    · push Not at hcx
      have hcy : c 1 ≠ a 1 := fun h => hac (pt_ext hcx.symm h.symm)
      rw [if_neg (not_not.mpr hcx)]
      have hne : c 1 - a 1 ≠ 0 := sub_ne_zero.mpr hcy
      dsimp only [g]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hne]; ring
  · intro p hp hzero
    rw [hlin] at hzero
    by_cases hC : cross2 p.1 p.2 c - cross2 p.1 p.2 a = 0
    · have hB : cross2 p.1 p.2 b - cross2 p.1 p.2 a ≠ 0 := (hnot_both_zero p hp).resolve_right (not_not.mpr hC)
      rw [hC, mul_zero, add_zero] at hzero
      apply hs₀_not'
      refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
      field_simp [hB]; linarith
    · apply ht₀_notE
      refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
      field_simp [hC]; linarith

/-- If the midpoint of an edge `s(a, b) ∈ K.edges` lies in `closedTri f` for a face `f ∈ K.faces`,
then `s(a, b)` must be an edge of `f` (`a ∈ f ∧ b ∈ f`). -/
lemma edge_mem_face_of_midpoint_mem {V : Finset Pt} (K : PlanarComplex V)
    {a b : Pt} (he : s(a, b) ∈ K.edges) {f : Finset Pt} (hf : f ∈ K.faces)
    (hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ closedTri f) :
    a ∈ f ∧ b ∈ f := by
  have hm_open : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ openSeg a b :=
    ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp (K.faces_card f hf)
  have hcr := K.faces_nondeg u v w hf huv huw hvw
  obtain ⟨x, y, z, hfeq, hcr'⟩ : ∃ x y z : Pt, ({u, v, w} : Finset Pt) = {x, y, z} ∧ 0 < cross2 x y z := by
    rcases lt_or_gt_of_ne hcr with hneg | hpos
    · exact ⟨u, w, v, by ext q; simp; tauto, by unfold cross2 at hneg ⊢; linarith⟩
    · exact ⟨u, v, w, rfl, hpos⟩
  rw [hfeq] at hf hm ⊢
  have hxy : x ≠ y := fun h => by subst h; unfold cross2 at hcr'; linarith
  have hxz : x ≠ z := fun h => by subst h; unfold cross2 at hcr'; linarith
  have hyz : y ≠ z := fun h => by subst h; unfold cross2 at hcr'; linarith
  have hne_v : ∀ q ∈ ({x, y, z} : Finset Pt), (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ≠ q := fun q hq hEq =>
    K.disj_v_e q (K.faces_sub _ hf hq) s(a, b) he (hEq ▸ hm_open)
  have hedge_eq : ∀ p₁ p₂ : Pt, p₁ ∈ ({x, y, z} : Finset Pt) → p₂ ∈ ({x, y, z} : Finset Pt) →
      p₁ ≠ p₂ → (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ openSeg p₁ p₂ → a ∈ ({x, y, z} : Finset Pt) ∧ b ∈ ({x, y, z} : Finset Pt) := by
    intro p₁ p₂ hp1 hp2 hne hseg
    have he2 : s(p₁, p₂) ∈ K.edges := K.faces_edges _ hf p₁ hp1 p₂ hp2 hne
    have heq_e : s(a, b) = s(p₁, p₂) := by
      by_contra hne_e
      exact Set.disjoint_left.mp (K.disj_e_e s(a, b) he s(p₁, p₂) he2 hne_e) hm_open hseg
    rw [Sym2.eq_iff] at heq_e
    rcases heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  rcases closedTri_decomp_cases hcr' hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact absurd h1 (hne_v x (by simp))
  · exact absurd h2 (hne_v y (by simp))
  · exact absurd h3 (hne_v z (by simp))
  · exact hedge_eq x y (by simp) (by simp) hxy h4
  · exact hedge_eq y z (by simp) (by simp) hyz h5
  · exact hedge_eq z x (by simp) (by simp) hxz.symm h6
  · exact absurd h7 (fun h => Set.disjoint_left.mp (K.disj_e_f s(a, b) he _ hf) hm_open h)

/-- Signed 2D determinant `p 0 * q 1 - p 1 * q 0` for Green's theorem. -/
def det2 (p q : Pt) : ℝ := p 0 * q 1 - p 1 * q 0

private lemma det2_anticomm (p q : Pt) : det2 p q = -det2 q p := by unfold det2; ring

/-- Oriented boundary contribution of edge `e = s(u, v)` in face `f`: `+det2 u v` if the
third vertex `w` of `f` lies to the left (`cross2 u v w > 0`), `-det2 u v` if `cross2 u v w < 0`,
and `0` otherwise. -/
noncomputable def faceEdgeSignedDet (f : Finset Pt) (e : Sym2 Pt) : ℝ :=
  if h : (f.filter (fun w => w ∉ e)).card = 1 then
    let w := (Finset.card_eq_one.mp h).choose
    Sym2.lift ⟨fun u v => if 0 < cross2 u v w then det2 u v else if cross2 u v w < 0 then det2 v u else 0,
      fun u v => by
        have hswap : cross2 v u w = -cross2 u v w := by unfold cross2; ring
        rcases lt_trichotomy (cross2 u v w) 0 with hlt | heq | hgt
        · have h1 : ¬ (0 < cross2 u v w) := by linarith
          have h2 : 0 < cross2 v u w := by linarith
          simp [h1, hlt, h2]
        · have h1 : ¬ (0 < cross2 u v w) := by linarith
          have h2 : ¬ (cross2 u v w < 0) := by linarith
          have h3 : ¬ (0 < cross2 v u w) := by linarith
          have h4 : ¬ (cross2 v u w < 0) := by linarith
          simp [h1, h2, h3, h4]
        · have h1 : ¬ (0 < cross2 v u w) := by linarith
          have h2 : cross2 v u w < 0 := by linarith
          simp [hgt, h1, h2]⟩ e
  else 0

lemma faceEdgeSignedDet_triple {a b c : Pt} (hcr : cross2 a b c ≠ 0) :
    faceEdgeSignedDet ({a, b, c} : Finset Pt) s(a, b) =
      (if 0 < cross2 a b c then det2 a b else det2 b a) := by
  have hab : a ≠ b := fun h => hcr (by subst h; unfold cross2; ring)
  have hac : a ≠ c := fun h => hcr (by subst h; unfold cross2; ring)
  have hbc : b ≠ c := fun h => hcr (by subst h; unfold cross2; ring)
  have hfilt : ({a, b, c} : Finset Pt).filter (fun w => w ∉ s(a, b)) = {c} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨rfl | rfl | rfl, h1, h2⟩
      · exact absurd rfl h1
      · exact absurd rfl h2
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hac.symm, hbc.symm⟩
  have hcard1 : (({a, b, c} : Finset Pt).filter (fun w => w ∉ s(a, b))).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  unfold faceEdgeSignedDet
  rw [dite_eq_left_of_eq_true (eq_true hcard1)]
  have hw : (Finset.card_eq_one.mp hcard1).choose = c := by
    have hspec := (Finset.card_eq_one.mp hcard1).choose_spec
    have hc_in : c ∈ ({(Finset.card_eq_one.mp hcard1).choose} : Finset Pt) := by
      rw [← hspec, hfilt]; simp
    exact (Finset.mem_singleton.mp hc_in).symm
  simp only [hw, Sym2.lift_mk]
  rcases lt_or_gt_of_ne hcr with hlt | hgt
  · have h1 : ¬ (0 < cross2 a b c) := by linarith
    simp [h1, hlt]
  · simp [hgt]

/-- Approach lemma: along `z_n = (1 - 1/(n+2)) • x + (1/(n+2)) • y₀` where `y₀` avoids every ray
from `x` through `V \ {x}`, infinitely many `z_n` lie in the open interior of a single face `f ∈ K.faces`,
and `x ∈ closedTri f`. -/
lemma segment_hits_faceInt_eventually {V : Finset Pt} (K : ConvexHullTri V)
    {x y₀ : Pt} (hx : x ∈ convexHull ℝ (V : Set Pt)) (hy₀ : y₀ ∈ convexHull ℝ (V : Set Pt))
    (hne : y₀ ≠ x) (havoid : ∀ v ∈ V, v ≠ x → cross2 x v y₀ ≠ 0) :
    ∃ f ∈ K.faces, x ∈ closedTri f ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (1 - 1 / ((n : ℝ) + 2)) • x + (1 / ((n : ℝ) + 2)) • y₀ ∈ faceInt f := by
  let z : ℕ → Pt := fun n => (1 - 1 / ((n : ℝ) + 2)) • x + (1 / ((n : ℝ) + 2)) • y₀
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 2) := fun n => by positivity
  have hε_lt1 : ∀ n : ℕ, 1 / ((n : ℝ) + 2) < 1 := fun n => by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz_conv : ∀ n : ℕ, z n ∈ convexHull ℝ (V : Set Pt) := fun n =>
    convex_convexHull ℝ (V : Set Pt) hx hy₀ (by linarith [hε_lt1 n]) (le_of_lt (hε_pos n)) (by ring)
  have hz_not_V : ∀ n : ℕ, ∀ v ∈ V, z n ≠ v := by
    intro n v hv heq
    by_cases hvx : v = x
    · subst hvx; apply hne
      have hsub : (1 / ((n : ℝ) + 2)) • (y₀ - v) = 0 := by
        apply pt_ext
        · have h := congrArg (fun p : Pt => p 0) heq
          simp only [z, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply] at h ⊢
          linarith
        · have h := congrArg (fun p : Pt => p 1) heq
          simp only [z, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply] at h ⊢
          linarith
      have h0 := (smul_eq_zero.mp hsub).resolve_left (ne_of_gt (hε_pos n))
      exact sub_eq_zero.mp h0
    · apply havoid v hv hvx
      rw [← heq]; dsimp only [z]
      have h1 : cross2 x x y₀ = 0 := by unfold cross2; ring
      have h2 : cross2 x y₀ y₀ = 0 := by unfold cross2; ring
      have h3 : cross2 x ((1 - 1 / ((n : ℝ) + 2)) • x + (1 / ((n : ℝ) + 2)) • y₀) y₀ =
          (1 - 1 / ((n : ℝ) + 2)) * cross2 x x y₀ + (1 / ((n : ℝ) + 2)) * cross2 x y₀ y₀ := by
        unfold cross2
        change (((1 - 1 / ((n : ℝ) + 2)) * x 0 + (1 / ((n : ℝ) + 2)) * y₀ 0) - x 0) * (y₀ 1 - x 1) -
          (((1 - 1 / ((n : ℝ) + 2)) * x 1 + (1 / ((n : ℝ) + 2)) * y₀ 1) - x 1) * (y₀ 0 - x 0) = _
        ring
      rw [h3, h1, h2]; ring
  have hbad_edge : ∀ e ∈ K.edges, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → z n ∉ edgeInt e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => by subst h; exact K.edges_nodiag s(u, u) he rfl
      have huV : u ∈ V := K.edges_sub s(u, v) he u (Sym2.mem_mk_left u v)
      have hvV : v ∈ V := K.edges_sub s(u, v) he v (Sym2.mem_mk_right u v)
      have hnot_both0 : ¬ (cross2 u v x = 0 ∧ cross2 u v y₀ = 0) := by
        rintro ⟨h1, h2⟩
        have hcol : ∀ w : Pt, w ∈ ({u, v} : Finset Pt) → w ≠ x → cross2 x w y₀ = 0 := by
          intro w hw hwx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          have hux : (v 0 - u 0) * (x 1 - u 1) = (v 1 - u 1) * (x 0 - u 0) := by unfold cross2 at h1; linarith
          have huy : (v 0 - u 0) * (y₀ 1 - u 1) = (v 1 - u 1) * (y₀ 0 - u 0) := by unfold cross2 at h2; linarith
          by_cases hv0 : v 0 - u 0 ≠ 0
          · rcases hw with hwu | hwv
            · rw [hwu]
              have hmul : (v 0 - u 0) * cross2 x u y₀ = 0 := by
                unfold cross2; linear_combination (y₀ 0 - u 0) * hux - (x 0 - u 0) * huy
              exact (mul_eq_zero.mp hmul).resolve_left hv0
            · rw [hwv]
              have hmul : (v 0 - u 0) * cross2 x v y₀ = 0 := by
                unfold cross2; linear_combination (y₀ 0 - v 0) * hux - (x 0 - v 0) * huy
              exact (mul_eq_zero.mp hmul).resolve_left hv0
          · push Not at hv0
            have hv1 : v 1 - u 1 ≠ 0 := fun h => huv (pt_ext (sub_eq_zero.mp hv0).symm (sub_eq_zero.mp h).symm)
            rcases hw with hwu | hwv
            · rw [hwu]
              have hmul : (v 1 - u 1) * cross2 x u y₀ = 0 := by
                unfold cross2; linear_combination (y₀ 1 - u 1) * hux - (x 1 - u 1) * huy
              exact (mul_eq_zero.mp hmul).resolve_left hv1
            · rw [hwv]
              have hmul : (v 1 - u 1) * cross2 x v y₀ = 0 := by
                unfold cross2; linear_combination (y₀ 1 - v 1) * hux - (x 1 - v 1) * huy
              exact (mul_eq_zero.mp hmul).resolve_left hv1
        by_cases hux : u = x
        · exact havoid v hvV (hux ▸ huv.symm) (hcol v (by simp) (hux ▸ huv.symm))
        · exact havoid u huV hux (hcol u (by simp) hux)
      -- At most one n has cross2 u v (z n) = 0!
      by_cases hex : ∃ n₀ : ℕ, cross2 u v (z n₀) = 0
      · obtain ⟨n₀, hn₀⟩ := hex
        refine ⟨n₀ + 1, fun n hn hmem => ?_⟩
        have hzn0 : cross2 u v (z n) = 0 := by
          rcases hmem with ⟨t, _, _, hEq⟩
          rw [hEq, cross2_seg_interp]; unfold cross2; ring
        have h1 : (1 - 1 / ((n₀ : ℝ) + 2)) * cross2 u v x + (1 / ((n₀ : ℝ) + 2)) * cross2 u v y₀ = 0 := by
          simpa [z, cross2_seg_interp] using hn₀
        have h2 : (1 - 1 / ((n : ℝ) + 2)) * cross2 u v x + (1 / ((n : ℝ) + 2)) * cross2 u v y₀ = 0 := by
          simpa [z, cross2_seg_interp] using hzn0
        have hdiff_ne : 1 / ((n : ℝ) + 2) - 1 / ((n₀ : ℝ) + 2) ≠ 0 := by
          have hlt : ((n₀ : ℝ) + 2) < ((n : ℝ) + 2) := by exact_mod_cast (show n₀ + 2 < n + 2 by omega)
          have hdiv : 1 / ((n : ℝ) + 2) < 1 / ((n₀ : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) hlt
          linarith
        have hsub : (1 / ((n : ℝ) + 2) - 1 / ((n₀ : ℝ) + 2)) * (cross2 u v y₀ - cross2 u v x) = 0 := by linarith
        have heq_xy : cross2 u v y₀ = cross2 u v x := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hdiff_ne)
        rw [heq_xy] at h1
        have hx0 : cross2 u v x = 0 := by linarith
        exact hnot_both0 ⟨hx0, heq_xy.trans hx0⟩
      · push Not at hex
        refine ⟨0, fun n _ hmem => hex n ?_⟩
        rcases hmem with ⟨t, _, _, hEq⟩
        rw [hEq, cross2_seg_interp]; unfold cross2; ring
  have hN_all : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ e ∈ K.edges, z n ∉ edgeInt e := by
    have hch : ∀ e : K.edges, ∃ N : ℕ, ∀ n, N ≤ n → z n ∉ edgeInt e.val := fun e => hbad_edge e.val e.property
    choose Ne hNe using hch
    refine ⟨(Finset.univ : Finset K.edges).sup Ne, fun n hn e he => ?_⟩
    exact hNe ⟨e, he⟩ n (le_trans (Finset.le_sup (Finset.mem_univ (⟨e, he⟩ : K.edges))) hn)
  obtain ⟨N₀, hN₀⟩ := hN_all
  have hface_n : ∀ n : ℕ, ∃ f ∈ K.faces, z (n + N₀) ∈ faceInt f := fun n => by
    obtain ⟨f, hf, hmem⟩ := K.covers (z (n + N₀)) (hz_conv (n + N₀))
    obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card f hf)
    have hcr := K.faces_nondeg a b c (hfeq ▸ hf) hab hac hbc
    obtain ⟨u, v, w, hfeq', hcr'⟩ : ∃ u v w : Pt, f = {u, v, w} ∧ 0 < cross2 u v w := by
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · exact ⟨a, c, b, by rw [hfeq]; ext q; simp; tauto, by unfold cross2 at hneg ⊢; linarith⟩
      · exact ⟨a, b, c, hfeq, hpos⟩
    have huv : u ≠ v := fun h => by subst h; unfold cross2 at hcr'; linarith
    have huw : u ≠ w := fun h => by subst h; unfold cross2 at hcr'; linarith
    have hvw : v ≠ w := fun h => by subst h; unfold cross2 at hcr'; linarith
    refine ⟨f, hf, ?_⟩
    rw [hfeq'] at hf hmem ⊢
    rcases closedTri_decomp_cases hcr' hmem with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact absurd h1 (hz_not_V _ u (K.faces_sub _ hf (by simp)))
    · exact absurd h2 (hz_not_V _ v (K.faces_sub _ hf (by simp)))
    · exact absurd h3 (hz_not_V _ w (K.faces_sub _ hf (by simp)))
    · exact absurd h4 (hN₀ _ (by omega) s(u, v) (K.faces_edges _ hf u (by simp) v (by simp) huv))
    · exact absurd h5 (hN₀ _ (by omega) s(v, w) (K.faces_edges _ hf v (by simp) w (by simp) hvw))
    · exact absurd h6 (hN₀ _ (by omega) s(w, u) (K.faces_edges _ hf w (by simp) u (by simp) huw.symm))
    · exact h7
  choose fn hfn_mem hfn_int using hface_n
  obtain ⟨f, hf, hf_inf⟩ := finset_pigeonhole_inf K.faces fn hfn_mem
  have hx_in_f : x ∈ closedTri f := by
    obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card f hf)
    have hcr := K.faces_nondeg a b c (hfeq ▸ hf) hab hac hbc
    obtain ⟨u, v, w, hfeq', hcr'⟩ : ∃ u v w : Pt, f = {u, v, w} ∧ 0 < cross2 u v w := by
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · exact ⟨a, c, b, by rw [hfeq]; ext q; simp; tauto, by unfold cross2 at hneg ⊢; linarith⟩
      · exact ⟨a, b, c, hfeq, hpos⟩
    rw [hfeq']
    refine closedTri_of_tendsto hcr' (fun m => z ((hf_inf m).choose + N₀)) (fun m => ?_) (fun ε hε => ?_)
    · have hint : z ((hf_inf m).choose + N₀) ∈ faceInt ({u, v, w} : Finset Pt) := by
        have hmem' : z ((hf_inf m).choose + N₀) ∈ faceInt f := by
          have hmem := hfn_int (hf_inf m).choose
          rwa [(hf_inf m).choose_spec.2] at hmem
        rw [← hfeq']; exact hmem'
      have huv : u ≠ v := fun h => by subst h; unfold cross2 at hcr'; linarith
      have huw : u ≠ w := fun h => by subst h; unfold cross2 at hcr'; linarith
      have hvw : v ≠ w := fun h => by subst h; unfold cross2 at hcr'; linarith
      rcases (mem_faceInt_triple huv huw hvw).mp hint with ⟨α, β, γ, hα, hβ, hγ, hs, hEq⟩
      exact mem_closedTri_triple.mpr ⟨α, β, γ, le_of_lt hα, le_of_lt hβ, le_of_lt hγ, hs, hEq⟩
    · set D := dist y₀ x + 1
      have hD : 0 < D := by dsimp only [D]; linarith [dist_nonneg (x := y₀) (y := x)]
      obtain ⟨M, hM⟩ := exists_nat_gt (D / ε)
      refine ⟨M, ?_⟩
      set k := (hf_inf M).choose + N₀
      have hk_ge : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (hf_inf M).choose_spec.1 (Nat.le_add_right _ N₀)
      have hsub : z k - x = (1 / ((k : ℝ) + 2)) • (y₀ - x) := by
        dsimp only [z]; apply pt_ext <;> (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (hε_pos k), ← dist_eq_norm]
      have h1 : D < ε * ((k : ℝ) + 2) := by have := (div_lt_iff₀ hε).mp hM; nlinarith
      have h2 : (1 / ((k : ℝ) + 2)) * dist y₀ x ≤ (1 / ((k : ℝ) + 2)) * D :=
        mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) (le_of_lt (hε_pos k))
      have h3 : (1 / ((k : ℝ) + 2)) * D < ε := by
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; linarith
      linarith
  refine ⟨f, hf, hx_in_f, fun N => ?_⟩
  obtain ⟨m, hm_ge, hm_eq⟩ := hf_inf N
  exact ⟨m + N₀, by omega, hm_eq ▸ hfn_int m⟩

/-! ### Part 4: Davis's circumradius theorem (`R < 1`) and `1 ≤ faceNormArea f` -/

/-- Unordered circumradius of a 3-vertex face `f : Finset Pt`. -/
noncomputable def faceCircumradius (f : Finset Pt) : ℝ :=
  if h : f.card = 3 then
    let a := (Finset.card_eq_three.mp h).choose
    let b := (Finset.card_eq_three.mp h).choose_spec.choose
    let c := (Finset.card_eq_three.mp h).choose_spec.choose_spec.choose
    circumradius a b c
  else 0

lemma circumradius_perm {a b c a' b' c' : Pt}
    (h : ({a, b, c} : Finset Pt) = {a', b', c'})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c') :
    circumradius a b c = circumradius a' b' c' := by
  have hperm : ∀ x y z : Pt, circumradius x y z = circumradius y z x ∧ circumradius x y z = circumradius y x z := by
    intro x y z; unfold circumradius triArea
    have h1 : cross2 x y z = cross2 y z x := by unfold cross2; ring
    have h2 : cross2 x y z = -cross2 y x z := by unfold cross2; ring
    exact ⟨by rw [h1]; ring, by rw [h2, abs_neg, dist_comm y x, dist_comm x z, dist_comm z y]; ring⟩
  have ha' : a' ∈ ({a, b, c} : Finset Pt) := by rw [h]; simp
  have hb' : b' ∈ ({a, b, c} : Finset Pt) := by rw [h]; simp
  have hc' : c' ∈ ({a, b, c} : Finset Pt) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb' hc'
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
    first
    | exact absurd rfl ha'b' | exact absurd rfl ha'c' | exact absurd rfl hb'c' | rfl
    | exact (hperm _ _ _).1 | exact (hperm _ _ _).2
    | exact ((hperm _ _ _).1).trans (hperm _ _ _).1
    | exact ((hperm _ _ _).1).trans (hperm _ _ _).2
    | exact ((hperm _ _ _).2).trans (hperm _ _ _).1

lemma faceCircumradius_triple {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceCircumradius ({a, b, c} : Finset Pt) = circumradius a b c := by
  have hcard : ({a, b, c} : Finset Pt).card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  unfold faceCircumradius; simp only [hcard, ↓reduceDIte]
  have hspec := (Finset.card_eq_three.mp hcard).choose_spec.choose_spec.choose_spec
  exact circumradius_perm hspec.2.2.2.symm hspec.1 hspec.2.1 hspec.2.2.1 hab hac hbc

/-- Exact algebraic identity: `2 * cross2 a b c * cross2 a b (circumcenter a b c) = distSq a b * dotAt a c b`. -/
private lemma cross2_circumcenter_eq_dotAt {a b c : Pt} (hcr : cross2 a b c ≠ 0) :
    2 * cross2 a b c * cross2 a b (circumcenter a b c) = distSq a b * dotAt a c b := by
  set D := 2 * cross2 a b c
  have hD : D ≠ 0 := mul_ne_zero (by norm_num) hcr
  unfold circumcenter; dsimp only
  change D * cross2 a b (mkPt ((normSq a * (b 1 - c 1) + normSq b * (c 1 - a 1) + normSq c * (a 1 - b 1)) / D)
    ((normSq a * (c 0 - b 0) + normSq b * (a 0 - c 0) + normSq c * (b 0 - a 0)) / D)) = _
  unfold cross2; simp only [mkPt_zero, mkPt_one]
  field_simp [hD]
  dsimp only [D]; unfold cross2 dotAt distSq normSq; ring

/-- If the circumcenter of `{a, b, c}` lies outside `closedTri {a, b, c}`, then at least one angle is obtuse. -/
lemma exists_obtuse_of_circumcenter_not_mem {a b c : Pt} (hcr : 0 < cross2 a b c)
    (hnot : circumcenter a b c ∉ closedTri ({a, b, c} : Finset Pt)) :
    dotAt a c b < 0 ∨ dotAt b a c < 0 ∨ dotAt c b a < 0 := by
  rw [mem_closedTri_iff_cross2 hcr] at hnot
  have hne : cross2 a b c ≠ 0 := ne_of_gt hcr
  have hcyc1 : cross2 b c a = cross2 a b c := by unfold cross2; ring
  have hcyc2 : cross2 c a b = cross2 a b c := by unfold cross2; ring
  have hO1 : circumcenter b c a = circumcenter a b c := by
    unfold circumcenter; rw [hcyc1]; apply pt_ext <;> (simp only [mkPt_zero, mkPt_one]; ring)
  have hO2 : circumcenter c a b = circumcenter a b c := by
    unfold circumcenter; rw [hcyc2]; apply pt_ext <;> (simp only [mkPt_zero, mkPt_one]; ring)
  have hid1 : 2 * cross2 a b c * cross2 a b (circumcenter a b c) = distSq a b * dotAt a c b :=
    cross2_circumcenter_eq_dotAt hne
  have hid2 : 2 * cross2 a b c * cross2 b c (circumcenter a b c) = distSq b c * dotAt b a c := by
    have := cross2_circumcenter_eq_dotAt (a := b) (b := c) (c := a) (hcyc1.symm ▸ hne)
    rwa [hcyc1, hO1] at this
  have hid3 : 2 * cross2 a b c * cross2 c a (circumcenter a b c) = distSq c a * dotAt c b a := by
    have := cross2_circumcenter_eq_dotAt (a := c) (b := a) (c := b) (hcyc2.symm ▸ hne)
    rwa [hcyc2, hO2] at this
  have hab : 0 < distSq a b := by
    rw [distSq_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr fun h => by subst h; unfold cross2 at hcr; linarith)
  have hbc : 0 < distSq b c := by
    rw [distSq_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr fun h => by subst h; unfold cross2 at hcr; linarith)
  have hca : 0 < distSq c a := by
    rw [distSq_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr fun h => by subst h; unfold cross2 at hcr; linarith)
  by_contra h; push Not at h
  apply hnot
  exact ⟨by nlinarith [hid2, hbc, h.2.1], by nlinarith [hid3, hca, h.2.2], by nlinarith [hid1, hab, h.1]⟩

/-- Pure-algebra bound: an obtuse unit-separated triangle with `circumradius ≥ 1` has longest edge `≥ √3`. -/
lemma dist_ge_sqrt3_of_obtuse_circumradius_ge_one {a b c : Pt} (hcr : cross2 a b c ≠ 0)
    (hca : 1 ≤ dist c a) (hcb : 1 ≤ dist c b)
    (hobt : dotAt a c b < 0) (hR : 1 ≤ circumradius a b c) :
    Real.sqrt 3 ≤ dist a b := by
  have hu : 1 ≤ distSq c a := distSq_ge_one_iff.mp hca
  have hv : 1 ≤ distSq c b := distSq_ge_one_iff.mp hcb
  set u := distSq c a; set v := distSq c b; set w := distSq a b
  have ht_eq : w - u - v = -2 * dotAt a c b := by
    have := two_dotAt_eq a c b; dsimp only [u, v, w]; linarith
  have ht_pos : 0 < w - u - v := by linarith
  have hden_eq : 4 * (cross2 a b c) ^ 2 = 4 * u * v - (w - u - v) ^ 2 := by
    have hh := heron_sq a c b
    have hcr_eq : |cross2 a b c| = |cross2 a c b| := by
      have : cross2 a b c = -cross2 a c b := by unfold cross2; ring
      rw [this, abs_neg]
    unfold triArea at hh; rw [div_pow, sq_abs] at hh
    have h4 : 16 * ((cross2 a c b) ^ 2 / 2 ^ 2) = 4 * (cross2 a b c) ^ 2 := by
      have : cross2 a b c = -cross2 a c b := by unfold cross2; ring
      rw [this]; ring
    dsimp only [u, v, w]; linarith
  have hden_pos : 0 < 4 * (cross2 a b c) ^ 2 := by positivity
  have hR2 : (circumradius a b c) ^ 2 = u * v * w / (4 * (cross2 a b c) ^ 2) := by
    unfold circumradius triArea
    rw [div_pow, mul_pow, mul_pow, mul_pow, div_pow, sq_abs]
    have h1 : (dist a b) ^ 2 = w := (distSq_eq_dist_sq a b).symm
    have h2 : (dist b c) ^ 2 = v := by rw [dist_comm]; exact (distSq_eq_dist_sq c b).symm
    have h3 : (dist c a) ^ 2 = u := (distSq_eq_dist_sq c a).symm
    rw [h1, h2, h3]; field_simp [ne_of_gt hden_pos]; ring
  have hR2_ge1 : 1 ≤ u * v * w / (4 * (cross2 a b c) ^ 2) := by
    rw [← hR2]; nlinarith
  have hmul : 4 * u * v - (w - u - v) ^ 2 ≤ u * v * w := by
    rw [← hden_eq]; exact (one_le_div hden_pos).mp hR2_ge1
  have hw_ge3 : 3 ≤ w := by
    by_contra hlt; push Not at hlt
    have ht_lt1 : w - u - v < 1 := by linarith
    have ht_sq : (w - u - v) ^ 2 < 1 := by nlinarith
    have huv : 1 ≤ u * v := by nlinarith
    have h4w : 1 < 4 - w := by linarith
    have hgt : 1 < u * v * (4 - w) := by nlinarith
    nlinarith
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdsq : (dist a b) ^ 2 = w := (distSq_eq_dist_sq a b).symm
  nlinarith [dist_nonneg (x := a) (y := b), Real.sqrt_nonneg 3]

/-- Pure-algebra proof: any unit-separated triangle with `circumradius < 1` satisfies `1 ≤ normArea`. -/
lemma normArea_ge_one_of_circumradius_lt_one {a b c : Pt} (hcr : cross2 a b c ≠ 0)
    (hab : 1 ≤ dist a b) (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a)
    (hR : circumradius a b c < 1) :
    1 ≤ normArea a b c := by
  have hR_pos : 0 < circumradius a b c := by
    unfold circumradius triArea
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (mul_pos (by norm_num) (div_pos (abs_pos.mpr hcr) (by norm_num)))
  have hden_pos : 0 < 4 * (cross2 a b c) ^ 2 := by positivity
  have hR2_lt1 : distSq a b * distSq b c * distSq c a < 4 * (cross2 a b c) ^ 2 := by
    have hR2 : (circumradius a b c) ^ 2 = distSq a b * distSq b c * distSq c a / (4 * (cross2 a b c) ^ 2) := by
      unfold circumradius triArea
      rw [div_pow, mul_pow, mul_pow, mul_pow, div_pow, sq_abs,
          ← distSq_eq_dist_sq a b, ← distSq_eq_dist_sq b c, ← distSq_eq_dist_sq c a]
      field_simp [ne_of_gt hden_pos]; ring
    have hlt : (circumradius a b c) ^ 2 < 1 := by nlinarith
    rw [hR2, div_lt_one hden_pos] at hlt; exact hlt
  have hsorted : ∀ u v w A : ℝ, 1 ≤ u → u ≤ v → v ≤ w →
      A = 4 * u * v - (u + v - w) ^ 2 → u * v * w < A → 3 ≤ A := by
    intro u v w A hu huv hvw hA hlt
    by_contra hA3; push Not at hA3
    have huv1 : 1 ≤ u * v := by nlinarith
    have hprod_ge : w ≤ u * v * w := by nlinarith
    have hw3 : w < 3 := by linarith
    rcases le_or_gt w (u + v) with hle | hgt
    · have hsq : (u + v - w) ^ 2 ≤ u * v := by nlinarith
      nlinarith
    · have ht1 : w - u - v < 1 := by linarith
      have hsq : (u + v - w) ^ 2 < 1 := by nlinarith
      nlinarith
  have h1 : 1 ≤ distSq a b := distSq_ge_one_iff.mp hab
  have h2 : 1 ≤ distSq b c := distSq_ge_one_iff.mp hbc
  have h3 : 1 ≤ distSq c a := distSq_ge_one_iff.mp hca
  have hA_eq : ∀ x y z : Pt, 4 * (cross2 a b c) ^ 2 =
      4 * distSq x y * distSq y z - (distSq x y + distSq y z - distSq z x) ^ 2 →
      1 ≤ distSq x y → distSq x y ≤ distSq y z → distSq y z ≤ distSq z x →
      distSq x y * distSq y z * distSq z x = distSq a b * distSq b c * distSq c a →
      3 ≤ 4 * (cross2 a b c) ^ 2 := fun x y z hA hx hxy hyz hprod =>
    hsorted _ _ _ _ hx hxy hyz hA (hprod.symm ▸ hR2_lt1)
  have hheron_sym : ∀ u v w : ℝ,
      4 * u * v - (u + v - w) ^ 2 = 4 * v * w - (v + w - u) ^ 2 ∧
      4 * u * v - (u + v - w) ^ 2 = 4 * w * u - (w + u - v) ^ 2 := fun u v w => ⟨by ring, by ring⟩
  have hbase : 4 * (cross2 a b c) ^ 2 =
      4 * distSq a b * distSq b c - (distSq a b + distSq b c - distSq c a) ^ 2 := by
    have hh := heron_sq a b c; unfold triArea at hh; rw [div_pow, sq_abs] at hh
    have hd1 : distSq b a = distSq a b := by unfold distSq; ring
    have hd2 : distSq a c = distSq c a := by unfold distSq; ring
    rw [hd1, hd2] at hh; linarith
  have hA3 : 3 ≤ 4 * (cross2 a b c) ^ 2 := by
    set x := distSq a b; set y := distSq b c; set z := distSq c a
    rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;> rcases le_total x z with hxz | hzx
    · exact hsorted x y z _ h1 hxy hyz hbase hR2_lt1
    · exact hsorted x y z _ h1 hxy hyz hbase hR2_lt1
    · exact hsorted x z y _ h1 hxz hzy (by rw [hbase]; ring) (by linarith)
    · exact hsorted z x y _ h3 hzx hxy (by rw [hbase]; ring) (by linarith)
    · exact hsorted y x z _ h2 hyx hxz (by rw [hbase]; ring) (by linarith)
    · exact hsorted y z x _ h2 hyz hzx (by rw [hbase]; ring) (by linarith)
    · exact hsorted z y x _ h3 hzy hyx (by rw [hbase]; ring) (by linarith)
    · exact hsorted z y x _ h3 hzy hyx (by rw [hbase]; ring) (by linarith)
  unfold normArea triArea
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show 4 * (|cross2 a b c| / 2) / Real.sqrt 3 = 2 * |cross2 a b c| / Real.sqrt 3 by ring,
      one_le_div hsq3]
  have hsq_le : (Real.sqrt 3) ^ 2 ≤ (2 * |cross2 a b c|) ^ 2 := by
    rw [hsq3_2, mul_pow, sq_abs]; linarith
  nlinarith [abs_nonneg (cross2 a b c), hsq3]

end Conjectures.ArxivProblems.TriangularMinusOneAux
