import Conjectures.ArxivProblems.TriangularMinusOne.PolyFan

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Strictly star-shaped polygon invariants, cyclic rotation, and existence of an ear/collinear
vertex (for `m ≥ 5`) or quad fan vertex (for `m = 4`) (`starPoly_ear_or_quad`) for Section 2
of G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Strictly star-shaped polygon triangulation (`triangulate_star_poly`) -/

/-- A cyclic simple polygon `P` is strictly star-shaped about center `M` if all `m ≥ 3`
fan triangles `{M, P[i], P[i+1]}` are strictly CCW, have pairwise disjoint open rays and open
interiors, and their closed cones cover every direction from `M`. -/
structure StarPoly (M : Pt) (P : List Pt) : Prop where
  len_ge : 3 ≤ P.length
  nodup : P.Nodup
  ccw : ∀ i : Fin P.length, 0 < cross2 M P[i] P[nextFin i]
  disj_ray : ∀ i j : Fin P.length, i ≠ j → Disjoint (openSeg M P[i]) (openSeg M P[j])
  disj_ray_tri : ∀ i j : Fin P.length,
    Disjoint (openSeg M P[i]) (faceInt ({M, P[j], P[nextFin j]} : Finset Pt))
  disj_tri : ∀ i j : Fin P.length, i ≠ j →
    Disjoint (faceInt ({M, P[i], P[nextFin i]} : Finset Pt))
             (faceInt ({M, P[j], P[nextFin j]} : Finset Pt))
  cover_rays : ∀ p : Pt, ∃ i : Fin P.length,
    0 ≤ cross2 M P[i] p ∧ 0 ≤ cross2 M p P[nextFin i]

/-- Closed region of a star-shaped polygon `P` about `M`. -/
noncomputable def starRegion (M : Pt) (P : List Pt) : Set Pt :=
  ⋃ i : Fin P.length, closedTri ({M, P[i], P[nextFin i]} : Finset Pt)

/-- Every point on a ray from `M` falls in at least one closed cone, so for every nonzero
vector `u`, at least one vertex `P[i]` has `⟨u, P[i] - M⟩ > 0`. -/
lemma starPoly_exists_pos_dot {M : Pt} {P : List Pt} (hstar : StarPoly M P)
    (u : Pt) (hu : u ≠ 0) :
    ∃ i : Fin P.length, 0 < (u 0 * (P[i] 0 - M 0) + u 1 * (P[i] 1 - M 1)) := by
  obtain ⟨i, h1, h2⟩ := hstar.cover_rays (M + u)
  have hcr := hstar.ccw i
  -- Express u = α (P[i] - M) + β (P[nextFin i] - M) with α = cross2 M (M+u) P[nextFin i] / hcr ≥ 0,
  -- β = cross2 M P[i] (M+u) / hcr ≥ 0!
  set α := cross2 M (M + u) P[nextFin i] / cross2 M P[i] P[nextFin i]
  set β := cross2 M P[i] (M + u) / cross2 M P[i] P[nextFin i]
  have hα : 0 ≤ α := div_nonneg h2 (le_of_lt hcr)
  have hβ : 0 ≤ β := div_nonneg h1 (le_of_lt hcr)
  have hu0 : u 0 = α * (P[i] 0 - M 0) + β * (P[nextFin i] 0 - M 0) := by
    dsimp only [α, β]; field_simp [ne_of_gt hcr]; unfold cross2
    change u 0 * ((P[i] 0 - M 0) * (P[nextFin i] 1 - M 1) - (P[i] 1 - M 1) * (P[nextFin i] 0 - M 0)) =
      (((M 0 + u 0) - M 0) * (P[nextFin i] 1 - M 1) - ((M 1 + u 1) - M 1) * (P[nextFin i] 0 - M 0)) * (P[i] 0 - M 0) +
      ((P[i] 0 - M 0) * ((M 1 + u 1) - M 1) - (P[i] 1 - M 1) * ((M 0 + u 0) - M 0)) * (P[nextFin i] 0 - M 0)
    ring
  have hu1 : u 1 = α * (P[i] 1 - M 1) + β * (P[nextFin i] 1 - M 1) := by
    dsimp only [α, β]; field_simp [ne_of_gt hcr]; unfold cross2
    change u 1 * ((P[i] 0 - M 0) * (P[nextFin i] 1 - M 1) - (P[i] 1 - M 1) * (P[nextFin i] 0 - M 0)) =
      (((M 0 + u 0) - M 0) * (P[nextFin i] 1 - M 1) - ((M 1 + u 1) - M 1) * (P[nextFin i] 0 - M 0)) * (P[i] 1 - M 1) +
      ((P[i] 0 - M 0) * ((M 1 + u 1) - M 1) - (P[i] 1 - M 1) * ((M 0 + u 0) - M 0)) * (P[nextFin i] 1 - M 1)
    ring
  have hnorm_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1' : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact hu (pt_ext h0 h1')
  have hdot : u 0 ^ 2 + u 1 ^ 2 =
      α * (u 0 * (P[i] 0 - M 0) + u 1 * (P[i] 1 - M 1)) +
      β * (u 0 * (P[nextFin i] 0 - M 0) + u 1 * (P[nextFin i] 1 - M 1)) := by
    linear_combination u 0 * hu0 + u 1 * hu1
  by_cases ha : 0 < u 0 * (P[i] 0 - M 0) + u 1 * (P[i] 1 - M 1)
  · exact ⟨i, ha⟩
  · push Not at ha
    refine ⟨nextFin i, ?_⟩
    by_contra hb; push Not at hb
    nlinarith only [hnorm_pos, hdot, hα, hβ, ha, hb]

/-- For ANY two vectors `v₁, v₂ : Pt`, there exists a nonzero vector `u : Pt` with
`⟨u, v₁⟩ ≤ 0` and `⟨u, v₂⟩ ≤ 0`. -/
lemma exists_neg_dot_two (v₁ v₂ : Pt) :
    ∃ u : Pt, u ≠ 0 ∧ (u 0 * v₁ 0 + u 1 * v₁ 1 ≤ 0) ∧ (u 0 * v₂ 0 + u 1 * v₂ 1 ≤ 0) := by
  by_cases hv1 : v₁ = 0
  · subst hv1
    by_cases hv2 : v₂ = 0
    · subst hv2; exact ⟨mkPt 1 0, fun h => by have := congrArg (fun p : Pt => p 0) h; norm_num at this,
        by simp, by simp⟩
    · refine ⟨-v₂, neg_ne_zero.mpr hv2, by simp, ?_⟩
      change (-v₂ 0) * v₂ 0 + (-v₂ 1) * v₂ 1 ≤ 0; nlinarith [sq_nonneg (v₂ 0), sq_nonneg (v₂ 1)]
  · by_cases hv2 : v₂ = 0
    · subst hv2
      refine ⟨-v₁, neg_ne_zero.mpr hv1, ?_, by simp⟩
      change (-v₁ 0) * v₁ 0 + (-v₁ 1) * v₁ 1 ≤ 0; nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)]
    · set r1 := Real.sqrt (v₁ 0 ^ 2 + v₁ 1 ^ 2)
      set r2 := Real.sqrt (v₂ 0 ^ 2 + v₂ 1 ^ 2)
      have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by
        by_contra hle; push Not at hle
        exact hv1 (pt_ext (by change v₁ 0 = 0; nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)])
          (by change v₁ 1 = 0; nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)])))
      have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by
        by_contra hle; push Not at hle
        exact hv2 (pt_ext (by change v₂ 0 = 0; nlinarith [sq_nonneg (v₂ 0), sq_nonneg (v₂ 1)])
          (by change v₂ 1 = 0; nlinarith [sq_nonneg (v₂ 0), sq_nonneg (v₂ 1)])))
      have hsq1 : r1 ^ 2 = v₁ 0 ^ 2 + v₁ 1 ^ 2 := Real.sq_sqrt (by positivity)
      have hsq2 : r2 ^ 2 = v₂ 0 ^ 2 + v₂ 1 ^ 2 := Real.sq_sqrt (by positivity)
      let s : Pt := mkPt (-(r2 * v₁ 0 + r1 * v₂ 0)) (-(r2 * v₁ 1 + r1 * v₂ 1))
      by_cases hs : s = 0
      · -- v₁ and v₂ are antiparallel: take perpendicular vector (-v₁ 1, v₁ 0)!
        let u : Pt := mkPt (-v₁ 1) (v₁ 0)
        have hu_nz : u ≠ 0 := fun h => hv1 (pt_ext
          (by have := congrArg (fun p : Pt => p 1) h; change v₁ 0 = 0 at this; exact this)
          (by have := congrArg (fun p : Pt => p 0) h; change -v₁ 1 = 0 at this; change v₁ 1 = 0; linarith))
        have hs0 : r2 * v₁ 0 + r1 * v₂ 0 = 0 := by
          have := congrArg (fun p : Pt => p 0) hs; change -(r2 * v₁ 0 + r1 * v₂ 0) = 0 at this; linarith
        have hs1 : r2 * v₁ 1 + r1 * v₂ 1 = 0 := by
          have := congrArg (fun p : Pt => p 1) hs; change -(r2 * v₁ 1 + r1 * v₂ 1) = 0 at this; linarith
        refine ⟨u, hu_nz, ?_, ?_⟩
        · simp only [u, mkPt_zero, mkPt_one]; linarith
        · simp only [u, mkPt_zero, mkPt_one]
          have h0 : r1 * (-v₁ 1 * v₂ 0 + v₁ 0 * v₂ 1) = 0 := by linear_combination -v₁ 1 * hs0 + v₁ 0 * hs1
          linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt hr1_pos)]
      · -- Cauchy-Schwarz: ⟨v₁, v₂⟩ ≥ -r1 * r2, so ⟨s, v₁⟩ ≤ 0 and ⟨s, v₂⟩ ≤ 0!
        have hcs : (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) ^ 2 ≤ (r1 * r2) ^ 2 := by
          rw [mul_pow, hsq1, hsq2]; nlinarith [sq_nonneg (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)]
        have hdot_ge : -(r1 * r2) ≤ v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 := by
          have hmul : 0 < r1 * r2 := mul_pos hr1_pos hr2_pos
          nlinarith only [hcs, hmul]
        refine ⟨s, hs, ?_, ?_⟩
        · simp only [s, mkPt_zero, mkPt_one]
          have : -(r2 * v₁ 0 + r1 * v₂ 0) * v₁ 0 + -(r2 * v₁ 1 + r1 * v₂ 1) * v₁ 1 =
              -r1 * (r1 * r2 + (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1)) := by linear_combination r2 * hsq1
          rw [this]; nlinarith only [hr1_pos, hdot_ge]
        · simp only [s, mkPt_zero, mkPt_one]
          have : -(r2 * v₁ 0 + r1 * v₂ 0) * v₂ 0 + -(r2 * v₁ 1 + r1 * v₂ 1) * v₂ 1 =
              -r2 * (r1 * r2 + (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1)) := by linear_combination r1 * hsq2
          rw [this]; nlinarith only [hr2_pos, hdot_ge]

/-- Cyclic rotation of a list `P` starting at index `k`. -/
def rotateList (P : List Pt) (k : ℕ) : List Pt :=
  P.drop (k % P.length) ++ P.take (k % P.length)

lemma rotateList_length (P : List Pt) (k : ℕ) : (rotateList P k).length = P.length := by
  unfold rotateList
  by_cases h0 : P.length = 0
  · simp [List.length_eq_zero_iff.mp h0]
  · have hlt : k % P.length < P.length := Nat.mod_lt k (Nat.pos_of_ne_zero h0)
    rw [List.length_append, List.length_drop, List.length_take, Nat.min_eq_left (le_of_lt hlt)]; omega

lemma rotateList_getElem (P : List Pt) (k i : ℕ) (hi : i < (rotateList P k).length) :
    (rotateList P k)[i] = P[(i + k) % P.length]'(Nat.mod_lt _ (by rw [rotateList_length] at hi; omega)) := by
  have hi' : i < P.length := by rw [rotateList_length] at hi; exact hi
  have hm : 0 < P.length := by omega
  set r := k % P.length
  have hr : r < P.length := Nat.mod_lt k hm
  have h1 : (i + k) % P.length = (i + r) % P.length :=
    calc (i + k) % P.length
        = (i % P.length + k % P.length) % P.length := Nat.add_mod _ _ _
      _ = (i % P.length + r % P.length) % P.length := by rw [Nat.mod_eq_of_lt hr]
      _ = (i + r) % P.length := (Nat.add_mod _ _ _).symm
  have hlen_drop : (P.drop r).length = P.length - r := List.length_drop
  unfold rotateList at hi ⊢
  by_cases h : i < P.length - r
  · rw [List.getElem_append_left (by rw [hlen_drop]; exact h), List.getElem_drop]
    apply list_get_eq
    have hmod1 : (i + r) % P.length = i + r := Nat.mod_eq_of_lt (by omega)
    rw [h1, hmod1]; dsimp only [r]; omega
  · rw [List.getElem_append_right (by rw [hlen_drop]; omega), List.getElem_take]
    apply list_get_eq
    have h2 : i + r = (i - (P.length - r)) + P.length := by omega
    have hmod2 : (i - (P.length - r)) % P.length = i - (P.length - r) := Nat.mod_eq_of_lt (by omega)
    rw [List.length_drop, h1, h2, Nat.add_mod_right, hmod2]

/-- Helper: cyclic rotation preserves `toFinset`, `polyEdgeSet`, `polySignedArea`, `polyPerim`,
`StarPoly M`, and `starRegion M`. -/
lemma rotateList_invariants (M : Pt) (P : List Pt) (k : ℕ) (hstar : StarPoly M P) :
    let Q := rotateList P k
    StarPoly M Q ∧ Q.toFinset = P.toFinset ∧ polyEdgeSet Q = polyEdgeSet P ∧
    polySignedArea Q = polySignedArea P ∧ polyPerim Q = polyPerim P ∧
    starRegion M Q = starRegion M P := by
  dsimp only
  set Q := rotateList P k
  have hlen : Q.length = P.length := rotateList_length P k
  have hm : 0 < P.length := by have := hstar.len_ge; omega
  let e : Fin Q.length ≃ Fin P.length :=
    { toFun := fun i => ⟨(i.val + k) % P.length, Nat.mod_lt _ hm⟩
      invFun := fun j => ⟨(j.val + P.length - k % P.length) % P.length, by rw [hlen]; exact Nat.mod_lt _ hm⟩
      left_inv := fun i => by
        ext; dsimp only
        have hi : i.val < P.length := hlen ▸ i.isLt
        have h1 : ((i.val + k) % P.length + P.length - k % P.length) % P.length =
            (i.val + k % P.length + P.length - k % P.length) % P.length := by
          have hr := Nat.mod_lt k hm
          by_cases hc : i.val + k % P.length < P.length
          · have hmod : (i.val + k) % P.length = i.val + k % P.length := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hc]
            rw [hmod]
          · have hmod : (i.val + k) % P.length = i.val + k % P.length - P.length := by
              have hstep : (i.val + k) % P.length = (i.val + k % P.length) % P.length := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
              rw [hstep]
              conv_lhs => rw [show i.val + k % P.length = (i.val + k % P.length - P.length) + P.length by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show i.val + k % P.length - P.length + P.length - k % P.length = i.val by omega,
                show i.val + k % P.length + P.length - k % P.length = i.val + P.length by omega,
                Nat.add_mod_right]
        rw [h1, show i.val + k % P.length + P.length - k % P.length = i.val + P.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        ext; dsimp only
        have hj : j.val < P.length := j.isLt
        have hr := Nat.mod_lt k hm
        have hsum : j.val + P.length - k % P.length + k % P.length = j.val + P.length := by omega
        calc ((j.val + P.length - k % P.length) % P.length + k) % P.length
            = ((j.val + P.length - k % P.length) % P.length + k % P.length) % P.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (j.val + P.length - k % P.length + k % P.length) % P.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = j.val := by rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  have hQget : ∀ i : Fin Q.length, Q[i] = P[e i] := fun i => rotateList_getElem P k i.val i.isLt
  have hQnext : ∀ i : Fin Q.length, e (nextFin i) = nextFin (e i) := by
    intro i; ext; dsimp only [e, Equiv.coe_fn_mk, nextFin]
    generalize i.val = iv
    rw [hlen, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show iv + 1 + k = iv + k + 1 by omega]
    calc (iv + k + 1) % P.length
        = ((iv + k) % P.length + 1 % P.length) % P.length := Nat.add_mod _ _ _
      _ = ((iv + k) % P.length % P.length + 1 % P.length) % P.length := by rw [Nat.mod_mod]
      _ = ((iv + k) % P.length + 1) % P.length := (Nat.add_mod _ _ _).symm
  have hQget_next : ∀ i : Fin Q.length, Q[nextFin i] = P[nextFin (e i)] :=
    fun i => (hQget (nextFin i)).trans (list_get_eq (congrArg Fin.val (hQnext i)))
  have hQget_symm : ∀ j : Fin P.length, Q[e.symm j] = P[j] :=
    fun j => (hQget (e.symm j)).trans (list_get_eq (congrArg Fin.val (e.apply_symm_apply j)))
  have hQget_symm_next : ∀ j : Fin P.length, Q[nextFin (e.symm j)] = P[nextFin j] :=
    fun j => (hQget_next (e.symm j)).trans (list_get_eq (congrArg Fin.val (congrArg nextFin (e.apply_symm_apply j))))
  have hnodQ : Q.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    exact e.injective ((List.nodup_iff_injective_getElem.mp hstar.nodup) (by
      change P[e i] = P[e j]; rw [← hQget i, ← hQget j]; exact hij))
  have hstarQ : StarPoly M Q :=
    { len_ge := hlen.symm ▸ hstar.len_ge
      nodup := hnodQ
      ccw := fun i => by rw [hQget i, hQget_next i]; exact hstar.ccw (e i)
      disj_ray := fun i j hij => by rw [hQget i, hQget j]; exact hstar.disj_ray (e i) (e j) (fun h => hij (e.injective h))
      disj_ray_tri := fun i j => by rw [hQget i, hQget j, hQget_next j]; exact hstar.disj_ray_tri (e i) (e j)
      disj_tri := fun i j hij => by
        rw [hQget i, hQget_next i, hQget j, hQget_next j]
        exact hstar.disj_tri (e i) (e j) (fun h => hij (e.injective h))
      cover_rays := fun p => by
        obtain ⟨j, hj1, hj2⟩ := hstar.cover_rays p
        refine ⟨e.symm j, ?_, ?_⟩
        · rw [hQget_symm j]; exact hj1
        · rw [hQget_symm_next j]; exact hj2 }
  refine ⟨hstarQ, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [List.mem_toFinset]
    constructor
    · intro hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hQi : Q[i] = P[e ⟨i, hi⟩] := hQget ⟨i, hi⟩
      rw [hQi]; exact List.getElem_mem _
    · intro hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hPj : P[j] = Q[e.symm ⟨j, hj⟩] := (hQget_symm ⟨j, hj⟩).symm
      rw [hPj]; exact List.getElem_mem _
  · ext ed; simp only [polyEdgeSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, by rw [hQget i, hQget_next i]⟩
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, by rw [hQget_symm j, hQget_symm_next j]⟩
  · unfold polySignedArea; congr 1
    apply Fintype.sum_equiv e
    intro i; rw [hQget i, hQget_next i]
  · unfold polyPerim
    apply Fintype.sum_equiv e
    intro i; rw [hQget i, hQget_next i]
  · ext x; simp only [starRegion, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; refine ⟨e i, ?_⟩; rwa [← hQget i, ← hQget_next i]
    · rintro ⟨j, hj⟩; refine ⟨e.symm j, ?_⟩; rwa [hQget_symm j, hQget_symm_next j]

set_option maxHeartbeats 800000 in
/-- For any `StarPoly M P` with `5 ≤ P.length`, at most `2` vertices can have a reflex
two-step cone `cross2 M P[prevFin i] P[nextFin i] ≤ 0`. -/
private lemma starPoly_bad_le_two_of_five {M : Pt} {P : List Pt} (hstar : StarPoly M P)
    (hm5 : 5 ≤ P.length) :
    (Finset.univ.filter (fun i : Fin P.length => cross2 M P[prevFin i] P[nextFin i] ≤ 0)).card ≤ 2 := by
  by_contra hlt; push Not at hlt
  set m := P.length
  let B : Finset (Fin m) := Finset.univ.filter (fun i => cross2 M P[prevFin i] P[nextFin i] ≤ 0)
  have hB_ge3 : 3 ≤ B.card := hlt
  obtain ⟨a, haB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  set Q := rotateList P a.val
  have hQlen : Q.length = m := rotateList_length P a.val
  have hstarQ : StarPoly M Q := (rotateList_invariants M P a.val hstar).1
  let BQ : Finset (Fin Q.length) := Finset.univ.filter (fun i => cross2 M Q[prevFin i] Q[nextFin i] ≤ 0)
  have hBQ_card : 3 ≤ BQ.card := by
    have hcard_eq : BQ.card = B.card := by
      let e : Fin Q.length ≃ Fin m :=
        { toFun := fun i => ⟨(i.val + a.val) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun j => ⟨(j.val + m - a.val) % m, by rw [hQlen]; exact Nat.mod_lt _ (by omega)⟩
          left_inv := fun i => by
            ext; dsimp only; have hi : i.val < m := hQlen ▸ i.isLt; have ha' := a.isLt
            by_cases hc : i.val + a.val < m
            · rw [Nat.mod_eq_of_lt hc, show i.val + a.val + m - a.val = i.val + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have hlt' : i.val + a.val - m < m := by omega
              rw [show i.val + a.val = (i.val + a.val - m) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt hlt', show i.val + a.val - m + m - a.val = i.val by omega,
                  Nat.mod_eq_of_lt hi]
          right_inv := fun j => by
            ext; dsimp only; have hj := j.isLt; have ha' := a.isLt
            by_cases hc : j.val + m - a.val < m
            · rw [Nat.mod_eq_of_lt hc, show j.val + m - a.val + a.val = j.val + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            · have hlt' : j.val - a.val < m := by omega
              rw [show j.val + m - a.val = (j.val - a.val) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt hlt', show j.val - a.val + a.val = j.val by omega,
                  Nat.mod_eq_of_lt hj] }
      have hQget : ∀ i : Fin Q.length, Q[i] = P[e i] := fun i => rotateList_getElem P a.val i.val i.isLt
      have hQp : ∀ i : Fin Q.length, e (prevFin i) = prevFin (e i) := by
        intro i; ext; dsimp only [e, Equiv.coe_fn_mk, prevFin]
        have hi : i.val < m := hQlen ▸ i.isLt; have ha' := a.isLt
        generalize i.val = iv at hi ⊢; rw [hQlen]
        have h1 : (iv + m - 1) % m + a.val ≡ iv + m - 1 + a.val [MOD m] := Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        have h2 : (iv + a.val) % m + m - 1 ≡ iv + a.val + m - 1 [MOD m] := by
          have := Nat.ModEq.add_right (m - 1) (Nat.mod_modEq (iv + a.val) m)
          have hadd : (iv + a.val) % m + (m - 1) = (iv + a.val) % m + m - 1 := by omega
          have hadd2 : iv + a.val + (m - 1) = iv + a.val + m - 1 := by omega
          rwa [hadd, hadd2] at this
        have h3 : iv + m - 1 + a.val = iv + a.val + m - 1 := by omega
        exact h1.trans (h3 ▸ h2.symm)
      have hQn : ∀ i : Fin Q.length, e (nextFin i) = nextFin (e i) := by
        intro i; ext; dsimp only [e, Equiv.coe_fn_mk, nextFin]
        generalize i.val = iv; rw [hQlen]
        have h1 : (iv + 1) % m + a.val ≡ iv + 1 + a.val [MOD m] := Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        have h2 : (iv + a.val) % m + 1 ≡ iv + a.val + 1 [MOD m] := Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        have h3 : iv + 1 + a.val = iv + a.val + 1 := by omega
        exact h1.trans (h3 ▸ h2.symm)
      have hQget_prev : ∀ i : Fin Q.length, Q[prevFin i] = P[prevFin (e i)] :=
        fun i => (hQget (prevFin i)).trans (list_get_eq (congrArg Fin.val (hQp i)))
      have hQget_next : ∀ i : Fin Q.length, Q[nextFin i] = P[nextFin (e i)] :=
        fun i => (hQget (nextFin i)).trans (list_get_eq (congrArg Fin.val (hQn i)))
      refine Finset.card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro i hi
        have hle := (Finset.mem_filter.mp hi).2
        rw [hQget_prev i, hQget_next i] at hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      · intro j hj
        refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
        rw [hQget_prev (e.symm j), hQget_next (e.symm j),
            show P[prevFin (e (e.symm j))] = P[prevFin j] from list_get_eq (congrArg Fin.val (congrArg prevFin (e.apply_symm_apply j))),
            show P[nextFin (e (e.symm j))] = P[nextFin j] from list_get_eq (congrArg Fin.val (congrArg nextFin (e.apply_symm_apply j)))]
        exact (Finset.mem_filter.mp hj).2
    omega
  have h0_BQ : (⟨0, by omega⟩ : Fin Q.length) ∈ BQ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 : Q[prevFin (⟨0, by omega⟩ : Fin Q.length)] = P[prevFin a] := by
      change (rotateList P a.val)[(prevFin (⟨0, by omega⟩ : Fin Q.length)).val] = P[prevFin a]
      rw [rotateList_getElem]; apply list_get_eq; dsimp only [prevFin]; rw [hQlen]
      have ha' := a.isLt
      have h0m : (0 + m - 1) % m = m - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h0m, show m - 1 + a.val = a.val + m - 1 by omega]
    have h2 : Q[nextFin (⟨0, by omega⟩ : Fin Q.length)] = P[nextFin a] := by
      change (rotateList P a.val)[(nextFin (⟨0, by omega⟩ : Fin Q.length)).val] = P[nextFin a]
      rw [rotateList_getElem]; apply list_get_eq; dsimp only [nextFin]; rw [hQlen]
      have h01 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h01, show 1 + a.val = a.val + 1 by omega]
    rw [h1, h2]; exact (Finset.mem_filter.mp haB).2
  have hcr_m1_1 : cross2 M (Q[m - 1]'(by omega)) (Q[1]'(by omega)) ≤ (0 : ℝ) := by
    have h := (Finset.mem_filter.mp h0_BQ).2
    have hp : (prevFin (⟨0, by omega⟩ : Fin Q.length)).val = m - 1 := by
      dsimp only [prevFin]; rw [hQlen, zero_add, Nat.mod_eq_of_lt (by omega)]
    have hn : (nextFin (⟨0, by omega⟩ : Fin Q.length)).val = 1 := by
      dsimp only [nextFin]; rw [hQlen, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [show Q[prevFin (⟨0, by omega⟩ : Fin Q.length)] = Q[m - 1]'(by omega) from list_get_eq hp,
        show Q[nextFin (⟨0, by omega⟩ : Fin Q.length)] = Q[1]'(by omega) from list_get_eq hn] at h
    exact h
  have hcr_m1_0 : (0 : ℝ) < cross2 M (Q[m - 1]'(by omega)) (Q[0]'(by omega)) := by
    have h := hstarQ.ccw ⟨m - 1, by omega⟩
    have hn : (nextFin (⟨m - 1, by omega⟩ : Fin Q.length)).val = 0 := by
      dsimp only [nextFin]; rw [hQlen, show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [show Q[nextFin (⟨m - 1, by omega⟩ : Fin Q.length)] = Q[0]'(by omega) from list_get_eq hn] at h
    exact h
  have hcr_0_1 : (0 : ℝ) < cross2 M (Q[0]'(by omega)) (Q[1]'(by omega)) := by
    have h := hstarQ.ccw ⟨0, by omega⟩
    have hn : (nextFin (⟨0, by omega⟩ : Fin Q.length)).val = 1 := by
      dsimp only [nextFin]; rw [hQlen, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [show Q[nextFin (⟨0, by omega⟩ : Fin Q.length)] = Q[1]'(by omega) from list_get_eq hn] at h
    exact h
  have hnot_in_cone : ∀ (j k : ℕ) (hj : j < m) (hk : k < m),
      j ≠ k → j ≠ (k + 1) % m →
      ¬((0 : ℝ) ≤ cross2 M (Q[k]'(by omega)) (Q[j]'(by omega)) ∧
        (0 : ℝ) ≤ cross2 M (Q[j]'(by omega)) (Q[(k + 1) % m]'(hQlen.symm ▸ Nat.mod_lt _ (by omega)))) := by
    intro j k hj hk hjk hjkn ⟨h1, h2⟩
    have hk1 : (k + 1) % m < m := Nat.mod_lt _ (by omega)
    have hcrk : (0 : ℝ) < cross2 M (Q[k]'(by omega)) (Q[(k + 1) % m]'(by omega)) := by
      have h := hstarQ.ccw ⟨k, by omega⟩
      have hn : (nextFin (⟨k, by omega⟩ : Fin Q.length)).val = (k + 1) % m := by dsimp only [nextFin]; rw [hQlen]
      rw [show Q[nextFin (⟨k, by omega⟩ : Fin Q.length)] = Q[(k + 1) % m]'(by omega) from list_get_eq hn] at h
      exact h
    set α := cross2 M (Q[j]'(by omega)) (Q[(k + 1) % m]'(by omega)) / cross2 M (Q[k]'(by omega)) (Q[(k + 1) % m]'(by omega))
    set β := cross2 M (Q[k]'(by omega)) (Q[j]'(by omega)) / cross2 M (Q[k]'(by omega)) (Q[(k + 1) % m]'(by omega))
    have hα : 0 ≤ α := div_nonneg h2 (le_of_lt hcrk)
    have hβ : 0 ≤ β := div_nonneg h1 (le_of_lt hcrk)
    have hlin0 : (Q[j]'(by omega)) 0 - M 0 = α * ((Q[k]'(by omega)) 0 - M 0) + β * ((Q[(k + 1) % m]'(by omega)) 0 - M 0) := by
      dsimp only [α, β]; field_simp [ne_of_gt hcrk]; unfold cross2; ring
    have hlin1 : (Q[j]'(by omega)) 1 - M 1 = α * ((Q[k]'(by omega)) 1 - M 1) + β * ((Q[(k + 1) % m]'(by omega)) 1 - M 1) := by
      dsimp only [α, β]; field_simp [ne_of_gt hcrk]; unfold cross2; ring
    have hαβ_pos : 0 < α + β := by
      by_contra hle; push Not at hle
      have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      rw [hα0, hβ0] at hlin0 hlin1
      have hQM : Q[j]'(by omega) = M := pt_ext (by linarith) (by linarith)
      have hcc := hstarQ.ccw ⟨j, by omega⟩
      rw [show Q[(⟨j, by omega⟩ : Fin Q.length)] = Q[j]'(by omega) from rfl, hQM] at hcc
      unfold cross2 at hcc; linarith
    set t := 1 / (2 * (1 + α + β))
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
    let q : Pt := (1 - t) • M + t • (Q[j]'(by omega))
    have hq_ray : q ∈ openSeg M (Q[j]'(by omega)) := ⟨t, ht0, ht1, rfl⟩
    rcases eq_or_lt_of_le hα with hα0 | hα_pos
    · have hβ_pos : 0 < β := by linarith
      have hq_ray2 : q ∈ openSeg M (Q[(k + 1) % m]'(by omega)) := by
        refine ⟨t * β, mul_pos ht0 hβ_pos, ?_, ?_⟩
        · dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
        · apply pt_ext
          · change (1 - t) * M 0 + t * (Q[j]'(by omega)) 0 = (1 - t * β) * M 0 + (t * β) * (Q[(k + 1) % m]'(by omega)) 0
            rw [← hα0] at hlin0; linear_combination t * hlin0
          · change (1 - t) * M 1 + t * (Q[j]'(by omega)) 1 = (1 - t * β) * M 1 + (t * β) * (Q[(k + 1) % m]'(by omega)) 1
            rw [← hα0] at hlin1; linear_combination t * hlin1
      have hne_idx : (⟨j, by omega⟩ : Fin Q.length) ≠ ⟨(k + 1) % m, by omega⟩ := fun h => hjkn (congrArg Fin.val h)
      exact Set.disjoint_left.mp (hstarQ.disj_ray _ _ hne_idx) hq_ray hq_ray2
    · rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
      · have hq_ray2 : q ∈ openSeg M (Q[k]'(by omega)) := by
          refine ⟨t * α, mul_pos ht0 hα_pos, ?_, ?_⟩
          · dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
          · apply pt_ext
            · change (1 - t) * M 0 + t * (Q[j]'(by omega)) 0 = (1 - t * α) * M 0 + (t * α) * (Q[k]'(by omega)) 0
              rw [← hβ0] at hlin0; linear_combination t * hlin0
            · change (1 - t) * M 1 + t * (Q[j]'(by omega)) 1 = (1 - t * α) * M 1 + (t * α) * (Q[k]'(by omega)) 1
              rw [← hβ0] at hlin1; linear_combination t * hlin1
        have hne_idx : (⟨j, by omega⟩ : Fin Q.length) ≠ ⟨k, by omega⟩ := fun h => hjk (congrArg Fin.val h)
        exact Set.disjoint_left.mp (hstarQ.disj_ray _ _ hne_idx) hq_ray hq_ray2
      · have hq_tri : q ∈ faceInt ({M, Q[k]'(by omega), Q[(k + 1) % m]'(by omega)} : Finset Pt) := by
          have hne1 : M ≠ Q[k]'(by omega) := fun h => by rw [h] at hcrk; unfold cross2 at hcrk; linarith
          have hne2 : M ≠ Q[(k + 1) % m]'(by omega) := fun h => by rw [h] at hcrk; unfold cross2 at hcrk; linarith
          have hne3 : Q[k]'(by omega) ≠ Q[(k + 1) % m]'(by omega) := fun h => by rw [h] at hcrk; unfold cross2 at hcrk; linarith
          rw [mem_faceInt_triple hne1 hne2 hne3]
          have hsum_lt : t * α + t * β < 1 := by
            dsimp only [t]; rw [← mul_add, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
          refine ⟨1 - t * α - t * β, t * α, t * β, by linarith, mul_pos ht0 hα_pos, mul_pos ht0 hβ_pos, by ring, ?_⟩
          apply pt_ext
          · change (1 - t) * M 0 + t * (Q[j]'(by omega)) 0 =
              (1 - t * α - t * β) * M 0 + (t * α) * (Q[k]'(by omega)) 0 + (t * β) * (Q[(k + 1) % m]'(by omega)) 0
            linear_combination t * hlin0
          · change (1 - t) * M 1 + t * (Q[j]'(by omega)) 1 =
              (1 - t * α - t * β) * M 1 + (t * α) * (Q[k]'(by omega)) 1 + (t * β) * (Q[(k + 1) % m]'(by omega)) 1
            linear_combination t * hlin1
        have htri := hstarQ.disj_ray_tri ⟨j, by omega⟩ ⟨k, by omega⟩
        have hn : (nextFin (⟨k, by omega⟩ : Fin Q.length)).val = (k + 1) % m := by dsimp only [nextFin]; rw [hQlen]
        rw [show Q[nextFin (⟨k, by omega⟩ : Fin Q.length)] = Q[(k + 1) % m]'(by omega) from list_get_eq hn] at htri
        exact Set.disjoint_left.mp htri hq_ray hq_tri
  have hin_K0 : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjm : j ≤ m - 2),
      (0 : ℝ) < cross2 M (Q[1]'(by omega)) (Q[j]'(by omega)) ∧
      (0 : ℝ) < cross2 M (Q[j]'(by omega)) (Q[m - 1]'(by omega)) := by
    intro j hj2 hjm
    have hnot0 := hnot_in_cone j 0 (by omega) (by omega) (by omega) (by rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
    have hnotm1 := hnot_in_cone j (m - 1) (by omega) (by omega) (by omega) (by rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega)
    rw [show Q[(0 + 1) % m]'(hQlen.symm ▸ Nat.mod_lt _ (by omega)) = Q[1]'(by omega) from
      list_get_eq (by rw [zero_add, Nat.mod_eq_of_lt (by omega)])] at hnot0
    rw [show Q[(m - 1 + 1) % m]'(hQlen.symm ▸ Nat.mod_lt _ (by omega)) = Q[0]'(by omega) from
      list_get_eq (by rw [show m - 1 + 1 = m by omega, Nat.mod_self])] at hnotm1
    have hid1 : cross2 M (Q[m - 1]'(by omega)) (Q[0]'(by omega)) * cross2 M (Q[1]'(by omega)) (Q[j]'(by omega)) =
        cross2 M (Q[0]'(by omega)) (Q[1]'(by omega)) * cross2 M (Q[j]'(by omega)) (Q[m - 1]'(by omega)) +
        (-cross2 M (Q[m - 1]'(by omega)) (Q[1]'(by omega))) * cross2 M (Q[j]'(by omega)) (Q[0]'(by omega)) := by
      unfold cross2; ring
    have hsym_0j : cross2 M (Q[j]'(by omega)) (Q[0]'(by omega)) = -cross2 M (Q[0]'(by omega)) (Q[j]'(by omega)) := by unfold cross2; ring
    have hsym_1j : cross2 M (Q[1]'(by omega)) (Q[j]'(by omega)) = -cross2 M (Q[j]'(by omega)) (Q[1]'(by omega)) := by unfold cross2; ring
    have hsym_m1j : cross2 M (Q[j]'(by omega)) (Q[m - 1]'(by omega)) = -cross2 M (Q[m - 1]'(by omega)) (Q[j]'(by omega)) := by unfold cross2; ring
    by_cases h0j : (0 : ℝ) ≤ cross2 M (Q[0]'(by omega)) (Q[j]'(by omega))
    · have h1j_pos : (0 : ℝ) < cross2 M (Q[1]'(by omega)) (Q[j]'(by omega)) := by
        by_contra hle; push Not at hle; exact hnot0 ⟨h0j, by linarith⟩
      have hjm1_pos : (0 : ℝ) < cross2 M (Q[j]'(by omega)) (Q[m - 1]'(by omega)) := by
        nlinarith only [hid1, hcr_m1_0, hcr_0_1, hcr_m1_1, h1j_pos, h0j, hsym_0j]
      exact ⟨h1j_pos, hjm1_pos⟩
    · push Not at h0j
      have hjm1_pos : (0 : ℝ) < cross2 M (Q[j]'(by omega)) (Q[m - 1]'(by omega)) := by
        by_contra hle; push Not at hle; exact hnotm1 ⟨by linarith, by linarith⟩
      have h1j_pos : (0 : ℝ) < cross2 M (Q[1]'(by omega)) (Q[j]'(by omega)) := by
        nlinarith only [hid1, hcr_m1_0, hcr_0_1, hcr_m1_1, hjm1_pos, h0j, hsym_0j]
      exact ⟨h1j_pos, hjm1_pos⟩
  have hK0_order : ∀ (i j : ℕ) (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m - 1),
      ¬(i = 1 ∧ j = m - 1) → (0 : ℝ) < cross2 M (Q[i]'(by omega)) (Q[j]'(by omega)) := by
    suffices ∀ d : ℕ, ∀ (i j : ℕ) (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m - 1),
        j - i = d → ¬(i = 1 ∧ j = m - 1) → (0 : ℝ) < cross2 M (Q[i]'(by omega)) (Q[j]'(by omega)) by
      intro i j hi1 hij hjm hne; exact this (j - i) i j hi1 hij hjm rfl hne
    intro d
    induction d with
    | zero => intro i j _ hij _ hd; omega
    | succ d ih =>
      intro i j hi1 hij hjm hd hne
      by_cases hd0 : d = 0
      · have hj_eq : j = i + 1 := by omega
        subst hj_eq
        have h := hstarQ.ccw ⟨i, by omega⟩
        have hn : (nextFin (⟨i, by omega⟩ : Fin Q.length)).val = i + 1 := by
          dsimp only [nextFin]; rw [hQlen]; exact Nat.mod_eq_of_lt (by omega)
        rw [show Q[nextFin (⟨i, by omega⟩ : Fin Q.length)] = Q[i + 1]'(by omega) from list_get_eq hn] at h
        exact h
      · by_cases hjl : j = m - 1
        · subst hjl; exact (hin_K0 i (by omega) (by omega)).2
        · by_cases hi1' : i = 1
          · subst hi1'; exact (hin_K0 j (by omega) (by omega)).1
          · have hall_k : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hki : k ≤ i), (0 : ℝ) < cross2 M (Q[k]'(by omega)) (Q[j]'(by omega)) := by
              intro k hk1 hki
              induction k with
              | zero => omega
              | succ k ihk =>
                by_cases hk0 : k = 0
                · subst hk0; exact (hin_K0 j (by omega) (by omega)).1
                · have hprev : (0 : ℝ) < cross2 M (Q[k]'(by omega)) (Q[j]'(by omega)) := ihk (by omega) (by omega)
                  have hnot := hnot_in_cone j k (by omega) (by omega) (by omega)
                    (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  rw [show Q[(k + 1) % m]'(hQlen.symm ▸ Nat.mod_lt _ (by omega)) = Q[k + 1]'(by omega) from
                    list_get_eq (Nat.mod_eq_of_lt (by omega))] at hnot
                  by_contra hle; push Not at hle
                  have hsym : cross2 M (Q[j]'(by omega)) (Q[k + 1]'(by omega)) = -cross2 M (Q[k + 1]'(by omega)) (Q[j]'(by omega)) := by
                    unfold cross2; ring
                  exact hnot ⟨le_of_lt hprev, by linarith⟩
            exact hall_k i hi1 le_rfl
  have hnotBQ_mid : ∀ b : Fin Q.length, 2 ≤ b.val → b.val ≤ m - 2 → b ∉ BQ := by
    intro b hb2 hbm hbBQ
    have hle := (Finset.mem_filter.mp hbBQ).2
    have hp : (prevFin b).val = b.val - 1 := by
      dsimp only [prevFin]
      generalize b.val = bv at hb2 hbm ⊢
      rw [hQlen, show bv + m - 1 = (bv - 1) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hn : (nextFin b).val = b.val + 1 := by
      dsimp only [nextFin]
      generalize b.val = bv at hb2 hbm ⊢
      rw [hQlen, Nat.mod_eq_of_lt (by omega)]
    rw [show Q[prevFin b] = Q[b.val - 1]'(by omega) from list_get_eq hp,
        show Q[nextFin b] = Q[b.val + 1]'(by omega) from list_get_eq hn] at hle
    have hpos := hK0_order (b.val - 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega)
    linarith
  have hBQ_sub : BQ ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨m - 1, by omega⟩} := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    by_contra hnot; push Not at hnot
    have hblt : b.val < m := hQlen ▸ b.isLt
    exact hnotBQ_mid b (by omega) (by omega) hb
  have h1_BQ : (⟨1, by omega⟩ : Fin Q.length) ∈ BQ := by
    by_contra hnot1
    have hsub2 : BQ ⊆ {⟨0, by omega⟩, ⟨m - 1, by omega⟩} := by
      intro b hb
      have h3 := hBQ_sub hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
      rcases h3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hb hnot1
      · exact Or.inr rfl
    have hcard := Finset.card_le_card hsub2
    have hle2 : ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin Q.length)).card ≤ 2 := Finset.card_le_two
    omega
  have hm1_BQ : (⟨m - 1, by omega⟩ : Fin Q.length) ∈ BQ := by
    by_contra hnotm1
    have hsub2 : BQ ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      intro b hb
      have h3 := hBQ_sub hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
      rcases h3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hb hnotm1
    have hcard := Finset.card_le_card hsub2
    have hle2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin Q.length)).card ≤ 2 := Finset.card_le_two
    omega
  have h02_le : cross2 M (Q[0]'(by omega)) (Q[2]'(by omega)) ≤ (0 : ℝ) := by
    have h := (Finset.mem_filter.mp h1_BQ).2
    have hp : (prevFin (⟨1, by omega⟩ : Fin Q.length)).val = 0 := by
      dsimp only [prevFin]; rw [hQlen, show 1 + m - 1 = 0 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hn : (nextFin (⟨1, by omega⟩ : Fin Q.length)).val = 2 := by
      dsimp only [nextFin]; rw [hQlen, Nat.mod_eq_of_lt (by omega)]
    rw [show Q[prevFin (⟨1, by omega⟩ : Fin Q.length)] = Q[0]'(by omega) from list_get_eq hp,
        show Q[nextFin (⟨1, by omega⟩ : Fin Q.length)] = Q[2]'(by omega) from list_get_eq hn] at h
    exact h
  have hm20_le : cross2 M (Q[m - 2]'(by omega)) (Q[0]'(by omega)) ≤ (0 : ℝ) := by
    have h := (Finset.mem_filter.mp hm1_BQ).2
    have hp : (prevFin (⟨m - 1, by omega⟩ : Fin Q.length)).val = m - 2 := by
      dsimp only [prevFin]; rw [hQlen, show m - 1 + m - 1 = (m - 2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hn : (nextFin (⟨m - 1, by omega⟩ : Fin Q.length)).val = 0 := by
      dsimp only [nextFin]; rw [hQlen, show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [show Q[prevFin (⟨m - 1, by omega⟩ : Fin Q.length)] = Q[m - 2]'(by omega) from list_get_eq hp,
        show Q[nextFin (⟨m - 1, by omega⟩ : Fin Q.length)] = Q[0]'(by omega) from list_get_eq hn] at h
    exact h
  have h2_m2 : (0 : ℝ) < cross2 M (Q[2]'(by omega)) (Q[m - 2]'(by omega)) :=
    hK0_order 2 (m - 2) (by omega) (by omega) (by omega) (by omega)
  have h2_m1 : (0 : ℝ) < cross2 M (Q[2]'(by omega)) (Q[m - 1]'(by omega)) := (hin_K0 2 le_rfl (by omega)).2
  have hm2_m1 : (0 : ℝ) < cross2 M (Q[m - 2]'(by omega)) (Q[m - 1]'(by omega)) := (hin_K0 (m - 2) (by omega) le_rfl).2
  have hid_final : cross2 M (Q[2]'(by omega)) (Q[m - 1]'(by omega)) * cross2 M (Q[0]'(by omega)) (Q[m - 2]'(by omega)) =
      cross2 M (Q[0]'(by omega)) (Q[m - 1]'(by omega)) * cross2 M (Q[2]'(by omega)) (Q[m - 2]'(by omega)) +
      cross2 M (Q[0]'(by omega)) (Q[2]'(by omega)) * cross2 M (Q[m - 2]'(by omega)) (Q[m - 1]'(by omega)) := by
    unfold cross2; ring
  have hsym1 : cross2 M (Q[0]'(by omega)) (Q[m - 1]'(by omega)) = -cross2 M (Q[m - 1]'(by omega)) (Q[0]'(by omega)) := by
    unfold cross2; ring
  have hsym2 : cross2 M (Q[0]'(by omega)) (Q[m - 2]'(by omega)) = -cross2 M (Q[m - 2]'(by omega)) (Q[0]'(by omega)) := by
    unfold cross2; ring
  nlinarith only [hid_final, hsym1, hsym2, h2_m1, h2_m2, hm2_m1, hcr_m1_0, h02_le, hm20_le]

set_option maxHeartbeats 800000 in
/-- Key existence theorem: for any `StarPoly M P` with `4 ≤ P.length`, EITHER there is a valid
ear/collinear vertex `i` (`0 < cross2 M P[prevFin i] P[nextFin i]` and `0 ≤ cross2 P[prevFin i] P[i] P[nextFin i]`),
OR `P.length = 4` and some cyclic rotation satisfies `∀ 1 ≤ i < j < 4, 0 < cross2 Q[0] Q[i] Q[j]`. -/
lemma starPoly_ear_or_quad {M : Pt} {P : List Pt} (hstar : StarPoly M P) (h4 : 4 ≤ P.length) :
    (∃ i : Fin P.length, 0 < cross2 M P[prevFin i] P[nextFin i] ∧
      0 ≤ cross2 P[prevFin i] P[i] P[nextFin i]) ∨
    (P.length = 4 ∧ ∃ k : ℕ, ∀ (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < (rotateList P k).length),
      (0 : ℝ) < cross2 (rotateList P k)[0] (rotateList P k)[i] (rotateList P k)[j]) := by
  by_cases hear : ∃ i : Fin P.length, 0 < cross2 M P[prevFin i] P[nextFin i] ∧
      0 ≤ cross2 P[prevFin i] P[i] P[nextFin i]
  · exact Or.inl hear
  push Not at hear
  -- Every vertex i ∉ B = {i | cross2 M P[prevFin i] P[nextFin i] ≤ 0} lies in faceInt {M, P[prevFin i], P[nextFin i]}!
  set m := P.length
  let B : Finset (Fin m) := Finset.univ.filter (fun i => cross2 M P[prevFin i] P[nextFin i] ≤ 0)
  have hnotB_int : ∀ i : Fin m, i ∉ B →
      P[i] ∈ faceInt ({M, P[prevFin i], P[nextFin i]} : Finset Pt) := by
    intro i hi
    have hpos : 0 < cross2 M P[prevFin i] P[nextFin i] := by
      by_contra hle; push Not at hle; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hneg : cross2 P[prevFin i] P[i] P[nextFin i] < 0 := hear i hpos
    rw [mem_faceInt_iff_cross2 hpos]
    have h1 : cross2 P[prevFin i] P[nextFin i] P[i] = -cross2 P[prevFin i] P[i] P[nextFin i] := by unfold cross2; ring
    have h2 : cross2 P[nextFin i] M P[i] = cross2 M P[i] P[nextFin i] := by unfold cross2; ring
    have h3 : cross2 M P[prevFin i] P[i] = cross2 M P[prevFin i] P[nextFin (prevFin i)] := by
      have hnp : (nextFin (prevFin i)).val = i.val := by
        dsimp only [nextFin, prevFin]
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
        · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show i.val - 1 < m by omega),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      rw [show P[nextFin (prevFin i)] = P[i] from list_get_eq hnp]
    exact ⟨by linarith, by rw [h2]; exact hstar.ccw i, by rw [h3]; exact hstar.ccw (prevFin i)⟩
  -- Hence for any nonzero vector u, a maximizer of k ↦ ⟨u, P[k] - M⟩ MUST belong to B!
  have hB_ge3 : 3 ≤ B.card := by
    by_contra hle; push Not at hle
    have hle2 : B.card ≤ 2 := by omega
    -- Pick v₁, v₂ covering all elements of B (using 0 if B has < 2 elements):
    obtain ⟨v₁, v₂, hBsub⟩ : ∃ v₁ v₂ : Pt, ∀ i ∈ B, P[i] - M = v₁ ∨ P[i] - M = v₂ := by
      rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
      · by_cases hne : B.Nonempty
        · obtain ⟨a, ha⟩ := hne
          have heq : B = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => by
            by_contra hba
            have hcard2 : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, Ne.symm hba⟩
            omega⟩
          exact ⟨P[a] - M, 0, fun i hi => Or.inl (by rw [heq, Finset.mem_singleton] at hi; rw [hi])⟩
        · exact ⟨0, 0, fun i hi => absurd ⟨i, hi⟩ hne⟩
      · obtain ⟨a, b, _, hBeq⟩ := Finset.card_eq_two.mp h2
        exact ⟨P[a] - M, P[b] - M, fun i hi => by
          rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl⟩
    obtain ⟨u, hu_nz, hu1, hu2⟩ := exists_neg_dot_two v₁ v₂
    let fdot : Fin m → ℝ := fun k => u 0 * (P[k] 0 - M 0) + u 1 * (P[k] 1 - M 1)
    obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) fdot
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, hj₀_pos⟩ := starPoly_exists_pos_dot hstar u hu_nz
    have hj_pos : 0 < fdot j := lt_of_lt_of_le hj₀_pos (hj_max j₀ (Finset.mem_univ _))
    have hj_notB : j ∉ B := by
      intro hjB
      rcases hBsub j hjB with h | h
      · have : fdot j = u 0 * v₁ 0 + u 1 * v₁ 1 := by
          dsimp only [fdot]; rw [← h]; rfl
        linarith
      · have : fdot j = u 0 * v₂ 0 + u 1 * v₂ 1 := by
          dsimp only [fdot]; rw [← h]; rfl
        linarith
    have hint := hnotB_int j hj_notB
    have hcr_j : 0 < cross2 M P[prevFin j] P[nextFin j] := by
      by_contra hle'; push Not at hle'; exact hj_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩)
    have hne1 : M ≠ P[prevFin j] := fun h => by rw [h] at hcr_j; unfold cross2 at hcr_j; linarith
    have hne2 : M ≠ P[nextFin j] := fun h => by rw [h] at hcr_j; unfold cross2 at hcr_j; linarith
    have hne3 : P[prevFin j] ≠ P[nextFin j] := fun h => by rw [h] at hcr_j; unfold cross2 at hcr_j; linarith
    rcases (mem_faceInt_triple hne1 hne2 hne3).mp hint with ⟨α, β, γ, hα, hβ, hγ, hsum, hPeq⟩
    have hf_eq : fdot j = β * fdot (prevFin j) + γ * fdot (nextFin j) := by
      dsimp only [fdot]
      have h0 := congrArg (fun q : Pt => q 0) hPeq
      have h1 := congrArg (fun q : Pt => q 1) hPeq
      change P[j] 0 = α * M 0 + β * P[prevFin j] 0 + γ * P[nextFin j] 0 at h0
      change P[j] 1 = α * M 1 + β * P[prevFin j] 1 + γ * P[nextFin j] 1 at h1
      linear_combination u 0 * h0 + u 1 * h1 + (u 0 * M 0 + u 1 * M 1) * hsum
    have hle_prev : fdot (prevFin j) ≤ fdot j := hj_max (prevFin j) (Finset.mem_univ _)
    have hle_next : fdot (nextFin j) ≤ fdot j := hj_max (nextFin j) (Finset.mem_univ _)
    nlinarith only [hf_eq, hα, hβ, hγ, hsum, hj_pos, hle_prev, hle_next]
  -- Now handle m = 4 vs m ≥ 5!
  by_cases hm4 : m = 4
  · right; refine ⟨hm4, ?_⟩
    -- Either |B| = 4 (all 4 in B, so M lies on BOTH diagonals → rotate by 0!)
    -- or |B| = 3 (unique vertex r ∉ B → rotate by (r + 2) % 4 so Q[2] = P[r] ∉ B)!
    by_cases hB4 : B.card = 4
    · refine ⟨0, fun i j hi hij hj => ?_⟩
      have hQeq : ∀ t : ℕ, (ht : t < (rotateList P 0).length) → (rotateList P 0)[t] = P[t]'(by rw [rotateList_length] at ht; exact ht) := by
        intro t ht; rw [rotateList_getElem]; simp [Nat.mod_eq_of_lt (by rw [rotateList_length] at ht; exact ht)]
      rw [hQeq 0 (by omega), hQeq i (by omega), hQeq j hj]
      have hallB : ∀ k : Fin m, cross2 M P[prevFin k] P[nextFin k] ≤ 0 := by
        intro k
        have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B (by rw [Fintype.card_fin]; omega)
        have hkB : k ∈ B := hBuniv.symm ▸ Finset.mem_univ k
        exact (Finset.mem_filter.mp hkB).2
      have h02_le := hallB ⟨1, by omega⟩
      have h20_le := hallB ⟨3, by omega⟩
      have h02_0 : cross2 M P[0] P[2] = 0 := by
        have hp1 : (prevFin (⟨1, by omega⟩ : Fin P.length)).val = 0 := by dsimp only [prevFin]; rw [show P.length = 4 from hm4]
        have hn1 : (nextFin (⟨1, by omega⟩ : Fin P.length)).val = 2 := by dsimp only [nextFin]; rw [show P.length = 4 from hm4]
        have hp3 : (prevFin (⟨3, by omega⟩ : Fin P.length)).val = 2 := by dsimp only [prevFin]; rw [show P.length = 4 from hm4]
        have hn3 : (nextFin (⟨3, by omega⟩ : Fin P.length)).val = 0 := by dsimp only [nextFin]; rw [show P.length = 4 from hm4]
        rw [show P[prevFin (⟨1, by omega⟩ : Fin P.length)] = P[0] from list_get_eq hp1,
            show P[nextFin (⟨1, by omega⟩ : Fin P.length)] = P[2] from list_get_eq hn1] at h02_le
        rw [show P[prevFin (⟨3, by omega⟩ : Fin P.length)] = P[2] from list_get_eq hp3,
            show P[nextFin (⟨3, by omega⟩ : Fin P.length)] = P[0] from list_get_eq hn3] at h20_le
        have hsym : cross2 M P[2] P[0] = -cross2 M P[0] P[2] := by unfold cross2; ring
        linarith
      have h13_0 : cross2 M P[1] P[3] = 0 := by
        have h13 := hallB ⟨2, by omega⟩
        have h31 := hallB ⟨0, by omega⟩
        have hp2 : (prevFin (⟨2, by omega⟩ : Fin P.length)).val = 1 := by dsimp only [prevFin]; rw [show P.length = 4 from hm4]
        have hn2 : (nextFin (⟨2, by omega⟩ : Fin P.length)).val = 3 := by dsimp only [nextFin]; rw [show P.length = 4 from hm4]
        have hp0 : (prevFin (⟨0, by omega⟩ : Fin P.length)).val = 3 := by dsimp only [prevFin]; rw [show P.length = 4 from hm4]
        have hn0 : (nextFin (⟨0, by omega⟩ : Fin P.length)).val = 1 := by dsimp only [nextFin]; rw [show P.length = 4 from hm4]
        rw [show P[prevFin (⟨2, by omega⟩ : Fin P.length)] = P[1] from list_get_eq hp2,
            show P[nextFin (⟨2, by omega⟩ : Fin P.length)] = P[3] from list_get_eq hn2] at h13
        rw [show P[prevFin (⟨0, by omega⟩ : Fin P.length)] = P[3] from list_get_eq hp0,
            show P[nextFin (⟨0, by omega⟩ : Fin P.length)] = P[1] from list_get_eq hn0] at h31
        have hsym : cross2 M P[3] P[1] = -cross2 M P[1] P[3] := by unfold cross2; ring
        linarith
      have hc0 := hstar.ccw ⟨0, by omega⟩
      have hc1 := hstar.ccw ⟨1, by omega⟩
      have hc2 := hstar.ccw ⟨2, by omega⟩
      have hc3 := hstar.ccw ⟨3, by omega⟩
      have hn0 : (nextFin (⟨0, by omega⟩ : Fin P.length)).val = 1 := by dsimp only [nextFin]; rw [show P.length = 4 from hm4]
      have hn1 : (nextFin (⟨1, by omega⟩ : Fin P.length)).val = 2 := by dsimp only [nextFin]; rw [show P.length = 4 from hm4]
      have hn2 : (nextFin (⟨2, by omega⟩ : Fin P.length)).val = 3 := by dsimp only [nextFin]; rw [show P.length = 4 from hm4]
      have hn3 : (nextFin (⟨3, by omega⟩ : Fin P.length)).val = 0 := by dsimp only [nextFin]; rw [show P.length = 4 from hm4]
      rw [show P[nextFin (⟨0, by omega⟩ : Fin P.length)] = P[1]'(by omega) from list_get_eq hn0] at hc0
      rw [show P[nextFin (⟨1, by omega⟩ : Fin P.length)] = P[2]'(by omega) from list_get_eq hn1] at hc1
      rw [show P[nextFin (⟨2, by omega⟩ : Fin P.length)] = P[3]'(by omega) from list_get_eq hn2] at hc2
      rw [show P[nextFin (⟨3, by omega⟩ : Fin P.length)] = P[0]'(by omega) from list_get_eq hn3] at hc3
      change (0 : ℝ) < cross2 M (P[0]'(by omega)) (P[1]'(by omega)) at hc0
      change (0 : ℝ) < cross2 M (P[1]'(by omega)) (P[2]'(by omega)) at hc1
      change (0 : ℝ) < cross2 M (P[2]'(by omega)) (P[3]'(by omega)) at hc2
      change (0 : ℝ) < cross2 M (P[3]'(by omega)) (P[0]'(by omega)) at hc3
      -- Exact identities: cross2 P[0] P[1] P[2] = cross2 M P[0] P[1] + cross2 M P[1] P[2] + cross2 M P[2] P[0]
      have h012 : cross2 P[0] P[1] P[2] = cross2 M P[0] P[1] + cross2 M P[1] P[2] - cross2 M P[0] P[2] := by unfold cross2; ring
      have h023 : cross2 P[0] P[2] P[3] = cross2 M P[0] P[2] + cross2 M P[2] P[3] + cross2 M P[3] P[0] := by unfold cross2; ring
      have h013 : cross2 P[0] P[1] P[3] = cross2 M P[0] P[1] + cross2 M P[1] P[3] + cross2 M P[3] P[0] := by unfold cross2; ring
      rw [rotateList_length] at hj
      have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    · -- |B| = 3: there is a unique r ∉ B! Rotate so r becomes index 2!
      have hex_notB : ∃ r : Fin m, r ∉ B := by
        by_contra hall; push Not at hall
        have : B = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hB4; omega
      obtain ⟨r, hr⟩ := hex_notB
      refine ⟨(r.val + 2) % 4, ?_⟩
      set Q := rotateList P ((r.val + 2) % 4)
      have hQlen : Q.length = 4 := by rw [rotateList_length]; exact hm4
      have hstarQ : StarPoly M Q := (rotateList_invariants M P ((r.val + 2) % 4) hstar).1
      -- Check Q[2] = P[r], Q[1] = P[prevFin r], Q[3] = P[nextFin r]!
      have hQ2 : Q[2]'(by omega) = P[r] := by
        rw [rotateList_getElem]; apply list_get_eq; rw [show P.length = 4 from hm4]; omega
      have hQ1 : Q[1]'(by omega) = P[prevFin r] := by
        rw [rotateList_getElem]; apply list_get_eq; dsimp only [prevFin]
        have hr_lt : r.val < 4 := hm4 ▸ r.isLt
        generalize r.val = rv at hr_lt ⊢
        rw [show P.length = 4 from hm4, hm4]; omega
      have hQ3 : Q[3]'(by omega) = P[nextFin r] := by
        rw [rotateList_getElem]; apply list_get_eq; dsimp only [nextFin]
        have hr_lt : r.val < 4 := hm4 ▸ r.isLt
        generalize r.val = rv at hr_lt ⊢
        rw [show P.length = 4 from hm4, hm4]; omega
      have hcr13 : (0 : ℝ) < cross2 M (Q[1]'(by omega)) (Q[3]'(by omega)) := by
        rw [hQ1, hQ3]; by_contra hle; push Not at hle; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hQ2_int : Q[2]'(by omega) ∈ faceInt ({M, Q[1]'(by omega), Q[3]'(by omega)} : Finset Pt) := by
        rw [hQ2, hQ1, hQ3]; exact hnotB_int r hr
      have hc0 : (0 : ℝ) < cross2 M (Q[0]'(by omega)) (Q[1]'(by omega)) := by
        have h := hstarQ.ccw ⟨0, by omega⟩
        have hn : (nextFin (⟨0, by omega⟩ : Fin Q.length)).val = 1 := by dsimp only [nextFin]; rw [hQlen]
        rwa [show Q[nextFin (⟨0, by omega⟩ : Fin Q.length)] = Q[1]'(by omega) from list_get_eq hn] at h
      have hc3 : (0 : ℝ) < cross2 M (Q[3]'(by omega)) (Q[0]'(by omega)) := by
        have h := hstarQ.ccw ⟨3, by omega⟩
        have hn : (nextFin (⟨3, by omega⟩ : Fin Q.length)).val = 0 := by dsimp only [nextFin]; rw [hQlen]
        rwa [show Q[nextFin (⟨3, by omega⟩ : Fin Q.length)] = Q[0]'(by omega) from list_get_eq hn] at h
      have h013 : (0 : ℝ) < cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[3]'(by omega)) := by
        have h : cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[3]'(by omega)) =
            cross2 M (Q[0]'(by omega)) (Q[1]'(by omega)) +
            cross2 M (Q[1]'(by omega)) (Q[3]'(by omega)) +
            cross2 M (Q[3]'(by omega)) (Q[0]'(by omega)) := by unfold cross2; ring
        linarith
      have hne1 : M ≠ Q[1]'(by omega) := fun h => by rw [h] at hcr13; unfold cross2 at hcr13; linarith
      have hne2 : M ≠ Q[3]'(by omega) := fun h => by rw [h] at hcr13; unfold cross2 at hcr13; linarith
      have hne3 : Q[1]'(by omega) ≠ Q[3]'(by omega) := fun h => by rw [h] at hcr13; unfold cross2 at hcr13; linarith
      rcases (mem_faceInt_triple hne1 hne2 hne3).mp hQ2_int with ⟨α, β, γ, hα, hβ, hγ, hsum, hQ2eq⟩
      have h012 : (0 : ℝ) < cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[2]'(by omega)) := by
        have hlin : cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[2]'(by omega)) =
            α * cross2 M (Q[0]'(by omega)) (Q[1]'(by omega)) +
            γ * cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[3]'(by omega)) := by
          have h0 := congrArg (fun q : Pt => q 0) hQ2eq
          have h1 := congrArg (fun q : Pt => q 1) hQ2eq
          unfold cross2
          change ((Q[1]'(by omega)) 0 - (Q[0]'(by omega)) 0) * ((Q[2]'(by omega)) 1 - (Q[0]'(by omega)) 1) -
            ((Q[1]'(by omega)) 1 - (Q[0]'(by omega)) 1) * ((Q[2]'(by omega)) 0 - (Q[0]'(by omega)) 0) = _
          change (Q[2]'(by omega)) 0 = α * M 0 + β * (Q[1]'(by omega)) 0 + γ * (Q[3]'(by omega)) 0 at h0
          change (Q[2]'(by omega)) 1 = α * M 1 + β * (Q[1]'(by omega)) 1 + γ * (Q[3]'(by omega)) 1 at h1
          linear_combination ((Q[1]'(by omega)) 0 - (Q[0]'(by omega)) 0) * h1 -
            ((Q[1]'(by omega)) 1 - (Q[0]'(by omega)) 1) * h0 +
            ((Q[1]'(by omega)) 0 * (Q[0]'(by omega)) 1 - (Q[1]'(by omega)) 1 * (Q[0]'(by omega)) 0) * hsum
        nlinarith only [hlin, hα, hγ, hc0, h013]
      have h023 : (0 : ℝ) < cross2 (Q[0]'(by omega)) (Q[2]'(by omega)) (Q[3]'(by omega)) := by
        have hlin : cross2 (Q[0]'(by omega)) (Q[2]'(by omega)) (Q[3]'(by omega)) =
            α * cross2 M (Q[3]'(by omega)) (Q[0]'(by omega)) +
            β * cross2 (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[3]'(by omega)) := by
          have h0 := congrArg (fun q : Pt => q 0) hQ2eq
          have h1 := congrArg (fun q : Pt => q 1) hQ2eq
          unfold cross2
          change ((Q[2]'(by omega)) 0 - (Q[0]'(by omega)) 0) * ((Q[3]'(by omega)) 1 - (Q[0]'(by omega)) 1) -
            ((Q[2]'(by omega)) 1 - (Q[0]'(by omega)) 1) * ((Q[3]'(by omega)) 0 - (Q[0]'(by omega)) 0) = _
          change (Q[2]'(by omega)) 0 = α * M 0 + β * (Q[1]'(by omega)) 0 + γ * (Q[3]'(by omega)) 0 at h0
          change (Q[2]'(by omega)) 1 = α * M 1 + β * (Q[1]'(by omega)) 1 + γ * (Q[3]'(by omega)) 1 at h1
          linear_combination ((Q[3]'(by omega)) 1 - (Q[0]'(by omega)) 1) * h0 -
            ((Q[3]'(by omega)) 0 - (Q[0]'(by omega)) 0) * h1 +
            ((Q[0]'(by omega)) 0 * (Q[3]'(by omega)) 1 - (Q[0]'(by omega)) 1 * (Q[3]'(by omega)) 0) * hsum
        nlinarith only [hlin, hα, hβ, hc3, h013]
      intro i j hi hij hj
      have hj4 : j < 4 := by rw [rotateList_length, show P.length = 4 from hm4] at hj; exact hj
      have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · exfalso
    have hle2 : B.card ≤ 2 := starPoly_bad_le_two_of_five hstar (by omega : 5 ≤ P.length)
    omega

end Conjectures.ArxivProblems.TriangularMinusOneAux
