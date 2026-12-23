import Conjectures.ArxivProblems.TriangularMinusOne.StarPoly

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Strictly CCW convex polygons (`ConvexPoly`), half-plane characterization of their convex
hull, inductive convex hull polygon construction (`exists_convex_hull_poly`), and full
existence of Delaunay triangulations (`exists_delaunay_triangulation`) for any finite
noncollinear planar point set, supporting Section 2 of G. Wang, J. Yue, and X. Zeng
(arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Strictly CCW convex polygons (`ConvexPoly`) -/

/-- A cyclic list `P` of at least 3 distinct planar points in strictly counterclockwise
convex position: every ordered triple `i < j < k` satisfies `0 < cross2 P[i] P[j] P[k]`. -/
structure ConvexPoly (P : List Pt) : Prop where
  len_ge : 3 ≤ P.length
  nodup : P.Nodup
  ccw_triples : ∀ (i j k : Fin P.length), i.val < j.val → j.val < k.val →
    0 < cross2 P[i] P[j] P[k]

/-- Every non-endpoint vertex of a `ConvexPoly` lies strictly to the left of every directed edge. -/
lemma ConvexPoly.strict_left {P : List Pt} (hP : ConvexPoly P)
    (i j : Fin P.length) (hji : j ≠ i) (hjn : j ≠ nextFin i) :
    0 < cross2 P[i] P[nextFin i] P[j] := by
  have hm := hP.len_ge
  by_cases hi : i.val + 1 < P.length
  · have hn : (nextFin i).val = i.val + 1 := by
      dsimp only [nextFin]; exact Nat.mod_eq_of_lt hi
    have hj_ne_i : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hj_ne_n : j.val ≠ i.val + 1 := fun h => hjn (Fin.ext (by omega))
    by_cases hlt : j.val < i.val
    · have h := hP.ccw_triples j i (nextFin i) hlt (by omega)
      have hcyc : cross2 P[i] P[nextFin i] P[j] = cross2 P[j] P[i] P[nextFin i] := by
        unfold cross2; ring
      linarith
    · have h := hP.ccw_triples i (nextFin i) j (by omega) (by omega)
      exact h
  · have hi_eq : i.val = P.length - 1 := by have := i.isLt; omega
    have hn : (nextFin i).val = 0 := by
      dsimp only [nextFin]
      rw [show i.val + 1 = P.length by omega, Nat.mod_self]
    have hj_ne_i : j.val ≠ P.length - 1 := fun h => hji (Fin.ext (by omega))
    have hj_ne_0 : j.val ≠ 0 := fun h => hjn (Fin.ext (by omega))
    have h := hP.ccw_triples (nextFin i) j i (by omega) (by have := j.isLt; omega)
    have hcyc : cross2 P[i] P[nextFin i] P[j] = cross2 P[nextFin i] P[j] P[i] := by
      unfold cross2; ring
    linarith

private lemma rotateList_getElem_fin (P : List Pt) (k : ℕ)
    (i : Fin (rotateList P k).length) :
    (rotateList P k)[i] = P[(i.val + k) % P.length]'(Nat.mod_lt _ (by have hlen := rotateList_length P k; have := i.isLt; omega)) :=
  rotateList_getElem P k i.val i.isLt

/-- Cyclic rotation preserves `ConvexPoly`. -/
lemma ConvexPoly.rotate {P : List Pt} (hP : ConvexPoly P) (k : ℕ) :
    ConvexPoly (rotateList P k) := by
  have hlen : (rotateList P k).length = P.length := rotateList_length P k
  have hm := hP.len_ge
  refine ⟨by rw [hlen]; exact hm, ?_, ?_⟩
  · -- Nodup via rotateList_getElem
    rw [List.nodup_iff_injective_getElem]
    intro a b heq
    dsimp only at heq
    rw [rotateList_getElem, rotateList_getElem] at heq
    have hget_fin : (⟨(a.val + k) % P.length, Nat.mod_lt _ (by omega)⟩ : Fin P.length) =
        ⟨(b.val + k) % P.length, Nat.mod_lt _ (by omega)⟩ :=
      (List.nodup_iff_injective_getElem.mp hP.nodup) heq
    have hget : (a.val + k) % P.length = (b.val + k) % P.length := congrArg Fin.val hget_fin
    have hlt_a : a.val < P.length := by rw [← hlen]; exact a.isLt
    have hlt_b : b.val < P.length := by rw [← hlen]; exact b.isLt
    set r := k % P.length
    have hmod_a : (a.val + k) % P.length = (a.val + r) % P.length :=
      Nat.ModEq.add_left a.val (Nat.mod_modEq k P.length).symm
    have hmod_b : (b.val + k) % P.length = (b.val + r) % P.length :=
      Nat.ModEq.add_left b.val (Nat.mod_modEq k P.length).symm
    have hkm : r < P.length := Nat.mod_lt _ (by omega)
    rw [hmod_a, hmod_b] at hget
    apply Fin.ext
    by_cases ha1 : a.val + r < P.length <;> by_cases hb1 : b.val + r < P.length
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hget; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (show P.length ≤ b.val + r by omega),
          Nat.mod_eq_of_lt (show b.val + r - P.length < P.length by omega)] at hget; omega
    · rw [Nat.mod_eq_sub_mod (show P.length ≤ a.val + r by omega),
          Nat.mod_eq_of_lt (show a.val + r - P.length < P.length by omega),
          Nat.mod_eq_of_lt hb1] at hget; omega
    · rw [Nat.mod_eq_sub_mod (show P.length ≤ a.val + r by omega),
          Nat.mod_eq_of_lt (show a.val + r - P.length < P.length by omega),
          Nat.mod_eq_sub_mod (show P.length ≤ b.val + r by omega),
          Nat.mod_eq_of_lt (show b.val + r - P.length < P.length by omega)] at hget; omega
  · intro i j l hij hjl
    rw [rotateList_getElem_fin P k i, rotateList_getElem_fin P k j, rotateList_getElem_fin P k l]
    let m := P.length
    let r := k % m
    have hr : r < m := Nat.mod_lt _ (by omega)
    have hi : i.val < m := by have := i.isLt; omega
    have hj : j.val < m := by have := j.isLt; omega
    have hl : l.val < m := by have := l.isLt; omega
    have hma : (i.val + k) % m = (i.val + r) % m := Nat.ModEq.add_left i.val (Nat.mod_modEq k m).symm
    have hmb : (j.val + k) % m = (j.val + r) % m := Nat.ModEq.add_left j.val (Nat.mod_modEq k m).symm
    have hmc : (l.val + k) % m = (l.val + r) % m := Nat.ModEq.add_left l.val (Nat.mod_modEq k m).symm
    set a : Fin m := ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩
    set b : Fin m := ⟨(j.val + k) % m, Nat.mod_lt _ (by omega)⟩
    set c : Fin m := ⟨(l.val + k) % m, Nat.mod_lt _ (by omega)⟩
    change 0 < cross2 P[a] P[b] P[c]
    by_cases h1 : l.val + r < m
    · have ha : a.val = i.val + r := by dsimp only [a]; rw [hma, Nat.mod_eq_of_lt (by omega)]
      have hb : b.val = j.val + r := by dsimp only [b]; rw [hmb, Nat.mod_eq_of_lt (by omega)]
      have hc : c.val = l.val + r := by dsimp only [c]; rw [hmc, Nat.mod_eq_of_lt (by omega)]
      exact hP.ccw_triples a b c (by omega) (by omega)
    · by_cases h2 : j.val + r < m
      · have ha : a.val = i.val + r := by dsimp only [a]; rw [hma, Nat.mod_eq_of_lt (by omega)]
        have hb : b.val = j.val + r := by dsimp only [b]; rw [hmb, Nat.mod_eq_of_lt (by omega)]
        have hc : c.val = l.val + r - m := by
          dsimp only [c]; rw [hmc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h := hP.ccw_triples c a b (by omega) (by omega)
        have hcyc : cross2 P[a] P[b] P[c] = cross2 P[c] P[a] P[b] := by unfold cross2; ring
        linarith
      · by_cases h3 : i.val + r < m
        · have ha : a.val = i.val + r := by dsimp only [a]; rw [hma, Nat.mod_eq_of_lt (by omega)]
          have hb : b.val = j.val + r - m := by
            dsimp only [b]; rw [hmb, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hc : c.val = l.val + r - m := by
            dsimp only [c]; rw [hmc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have h := hP.ccw_triples b c a (by omega) (by omega)
          have hcyc : cross2 P[a] P[b] P[c] = cross2 P[b] P[c] P[a] := by unfold cross2; ring
          linarith
        · have ha : a.val = i.val + r - m := by
            dsimp only [a]; rw [hma, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hb : b.val = j.val + r - m := by
            dsimp only [b]; rw [hmb, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hc : c.val = l.val + r - m := by
            dsimp only [c]; rw [hmc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          exact hP.ccw_triples a b c (by omega) (by omega)

/-- The signed area of any `ConvexPoly` is strictly positive. -/
lemma ConvexPoly.area_pos {P : List Pt} (hP : ConvexPoly P) : 0 < polySignedArea P := by
  have hm := hP.len_ge
  have hsum := sum_cross2_eq_two_polySignedArea (P[0]'(by omega)) P
  have hnn : ∀ i : Fin P.length, (0 : ℝ) ≤ cross2 (P[0]'(by omega)) P[i] P[nextFin i] := by
    intro i
    by_cases h0 : i.val = 0
    · rw [show P[i] = P[0]'(by omega) from list_get_eq h0]; unfold cross2; linarith
    · by_cases hlast : i.val = P.length - 1
      · have hn : (nextFin i).val = 0 := by
          dsimp only [nextFin]; rw [show i.val + 1 = P.length by omega, Nat.mod_self]
        rw [show P[nextFin i] = P[0]'(by omega) from list_get_eq hn]; unfold cross2; linarith
      · have hn : (nextFin i).val = i.val + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
        exact le_of_lt (hP.ccw_triples ⟨0, by omega⟩ i (nextFin i) (show (0 : ℕ) < i.val by omega) (by omega))
  let i1 : Fin P.length := ⟨1, by omega⟩
  have hpos1 : (0 : ℝ) < cross2 (P[0]'(by omega)) P[i1] P[nextFin i1] := by
    have hn : (nextFin i1).val = 2 := by
      dsimp only [nextFin, i1]; exact Nat.mod_eq_of_lt (by omega)
    exact hP.ccw_triples ⟨0, by omega⟩ i1 (nextFin i1) (show (0 : ℕ) < 1 by omega)
      (show (1 : ℕ) < (nextFin i1).val by rw [hn]; omega)
  have hge := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i1)
  linarith

/-- Half-plane characterization of the convex hull of a `ConvexPoly`, together with its
fan triangulation from `P[0]`. -/
lemma ConvexPoly.fan_union_eq_convexHull {P : List Pt} (hP : ConvexPoly P) :
    (⋃ i : Fin (P.length - 2),
      closedTri ({P[0]'(by have := hP.len_ge; omega),
        P[i.val + 1]'(by omega), P[i.val + 2]'(by omega)} : Finset Pt)) =
    convexHull ℝ (P.toFinset : Set Pt) := by
  have hm := hP.len_ge
  ext x; constructor
  · rintro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    have hsub : (({P[0]'(by omega), P[i.val + 1]'(by omega), P[i.val + 2]'(by omega)} : Finset Pt) : Set Pt) ⊆
        (P.toFinset : Set Pt) := by
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
    exact convexHull_mono hsub hi
  · intro hx
    -- Show `x` satisfies `0 ≤ cross2 P[i] P[nextFin i] x` for all `i`, then locate its fan sector!
    have hhalf : ∀ i : Fin P.length, 0 ≤ cross2 P[i] P[nextFin i] x := by
      intro i
      have hsub : convexHull ℝ (P.toFinset : Set Pt) ⊆ {q : Pt | 0 ≤ cross2 P[i] P[nextFin i] q} := by
        apply convexHull_min
        · intro v hv
          rw [Finset.mem_coe, List.mem_toFinset] at hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          by_cases hji : (⟨j, hj⟩ : Fin P.length) = i
          · subst hji; change 0 ≤ cross2 P[j] P[nextFin ⟨j, hj⟩] P[j]; unfold cross2; linarith
          · by_cases hjn : (⟨j, hj⟩ : Fin P.length) = nextFin i
            · change (0 : ℝ) ≤ cross2 P[i] P[nextFin i] (P[j]'hj)
              rw [show P[j]'hj = P[nextFin i] from list_get_eq (congrArg Fin.val hjn)]
              unfold cross2; linarith
            · exact le_of_lt (hP.strict_left i ⟨j, hj⟩ hji hjn)
        · rintro u hu v hv α β hα hβ hαβ
          change (0 : ℝ) ≤ cross2 P[i] P[nextFin i] u at hu
          change (0 : ℝ) ≤ cross2 P[i] P[nextFin i] v at hv
          change (0 : ℝ) ≤ cross2 P[i] P[nextFin i] (α • u + β • v)
          have hlin : cross2 P[i] P[nextFin i] (α • u + β • v) =
              α * cross2 P[i] P[nextFin i] u + β * cross2 P[i] P[nextFin i] v := by
            unfold cross2
            change (P[nextFin i] 0 - P[i] 0) * ((α * u 1 + β * v 1) - P[i] 1) -
              (P[nextFin i] 1 - P[i] 1) * ((α * u 0 + β * v 0) - P[i] 0) = _
            linear_combination ((P[nextFin i] 0 - P[i] 0) * P[i] 1 -
              (P[nextFin i] 1 - P[i] 1) * P[i] 0) * hαβ
          rw [hlin]; nlinarith only [hα, hβ, hu, hv]
      exact hsub hx
    -- Now prove by induction on `k` (1 ≤ k ≤ P.length - 1) that if `cross2 P[0] P[k] x ≤ 0`
    -- (always true for `k = P.length - 1`!), then `x` lies in one of the first `k - 1` fan triangles!
    have hfan_ind : ∀ k : ℕ, (hk : k < P.length) → 2 ≤ k →
        cross2 (P[0]'(by omega)) (P[k]'hk) x ≤ 0 →
        ∃ j : Fin (P.length - 2),
          x ∈ closedTri ({P[0]'(by omega), P[j.val + 1]'(by omega), P[j.val + 2]'(by omega)} : Finset Pt) := by
      intro k
      induction k with
      | zero => intro _ h2; omega
      | succ k ih =>
        intro hk h2 hle
        by_cases hk1 : k = 1
        · have h01 : (0 : ℝ) ≤ cross2 (P[0]'(by omega)) (P[1]'(by omega)) x := by
            have h := hhalf ⟨0, by omega⟩
            have hn : (nextFin (⟨0, by omega⟩ : Fin P.length)).val = 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rwa [show P[nextFin (⟨0, by omega⟩ : Fin P.length)] = P[1]'(by omega) from list_get_eq hn] at h
          have h12 : (0 : ℝ) ≤ cross2 (P[1]'(by omega)) (P[2]'(by omega)) x := by
            have h := hhalf ⟨1, by omega⟩
            have hn : (nextFin (⟨1, by omega⟩ : Fin P.length)).val = 2 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rwa [show P[nextFin (⟨1, by omega⟩ : Fin P.length)] = P[2]'(by omega) from list_get_eq hn] at h
          have h20 : (0 : ℝ) ≤ cross2 (P[2]'(by omega)) (P[0]'(by omega)) x := by
            have : cross2 (P[2]'(by omega)) (P[0]'(by omega)) x = -cross2 (P[0]'(by omega)) (P[2]'(by omega)) x := by
              unfold cross2; ring
            subst hk1; linarith
          have hcr := hP.ccw_triples ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (show (0 : ℕ) < 1 by omega) (show (1 : ℕ) < 2 by omega)
          exact ⟨⟨0, by omega⟩, (mem_closedTri_iff_cross2 hcr).mpr ⟨h12, h20, h01⟩⟩
        · by_cases hprev : cross2 (P[0]'(by omega)) (P[k]'(by omega)) x ≤ 0
          · exact ih (by omega) (by omega) hprev
          · push Not at hprev
            have hkk1 : (0 : ℝ) ≤ cross2 (P[k]'(by omega)) (P[k + 1]'hk) x := by
              have h := hhalf ⟨k, by omega⟩
              have hn : (nextFin (⟨k, by omega⟩ : Fin P.length)).val = k + 1 := by
                dsimp only [nextFin]; exact Nat.mod_eq_of_lt hk
              rwa [show P[nextFin (⟨k, by omega⟩ : Fin P.length)] = P[k + 1]'hk from list_get_eq hn] at h
            have hcr := hP.ccw_triples ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩
              (show (0 : ℕ) < k by omega) (show k < k + 1 by omega)
            have h20 : (0 : ℝ) ≤ cross2 (P[k + 1]'hk) (P[0]'(by omega)) x := by
              have : cross2 (P[k + 1]'hk) (P[0]'(by omega)) x = -cross2 (P[0]'(by omega)) (P[k + 1]'hk) x := by
                unfold cross2; ring
              linarith
            refine ⟨⟨k - 1, by omega⟩, ?_⟩
            rw [show P[k - 1 + 1]'(by omega) = P[k]'(by omega) from list_get_eq (by omega),
                show P[k - 1 + 2]'(by omega) = P[k + 1]'hk from list_get_eq (by omega)]
            exact (mem_closedTri_iff_cross2 hcr).mpr ⟨hkk1, h20, le_of_lt hprev⟩
    have hlast : cross2 (P[0]'(by omega)) (P[P.length - 1]'(by omega)) x ≤ 0 := by
      have h := hhalf ⟨P.length - 1, by omega⟩
      have hn : (nextFin (⟨P.length - 1, by omega⟩ : Fin P.length)).val = 0 := by
        dsimp only [nextFin]; rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
      have h' : (0 : ℝ) ≤ cross2 (P[P.length - 1]'(by omega)) (P[0]'(by omega)) x := by
        rwa [show P[nextFin (⟨P.length - 1, by omega⟩ : Fin P.length)] = P[0]'(by omega) from list_get_eq hn] at h
      have hsym : cross2 (P[0]'(by omega)) (P[P.length - 1]'(by omega)) x =
          -cross2 (P[P.length - 1]'(by omega)) (P[0]'(by omega)) x := by unfold cross2; ring
      linarith
    obtain ⟨j, hjmem⟩ := hfan_ind (P.length - 1) (by omega) (by omega) hlast
    exact Set.mem_iUnion.mpr ⟨j, hjmem⟩

/-- Exact half-plane characterization: `x ∈ convexHull ℝ (P.toFinset)` iff `x` lies in the
closed left half-plane of every directed edge of `P`. -/
lemma ConvexPoly.mem_convexHull_iff {P : List Pt} (hP : ConvexPoly P) (x : Pt) :
    x ∈ convexHull ℝ (P.toFinset : Set Pt) ↔ ∀ i : Fin P.length, 0 ≤ cross2 P[i] P[nextFin i] x := by
  have hm := hP.len_ge
  constructor
  · intro hx i
    have hsub : convexHull ℝ (P.toFinset : Set Pt) ⊆ {q : Pt | 0 ≤ cross2 P[i] P[nextFin i] q} := by
      apply convexHull_min
      · intro v hv
        rw [Finset.mem_coe, List.mem_toFinset] at hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        by_cases hji : (⟨j, hj⟩ : Fin P.length) = i
        · subst hji; change 0 ≤ cross2 P[j] P[nextFin ⟨j, hj⟩] P[j]; unfold cross2; linarith
        · by_cases hjn : (⟨j, hj⟩ : Fin P.length) = nextFin i
          · change (0 : ℝ) ≤ cross2 P[i] P[nextFin i] (P[j]'hj)
            rw [show P[j]'hj = P[nextFin i] from list_get_eq (congrArg Fin.val hjn)]
            unfold cross2; linarith
          · exact le_of_lt (hP.strict_left i ⟨j, hj⟩ hji hjn)
      · rintro u hu v hv α β hα hβ hαβ
        change (0 : ℝ) ≤ cross2 P[i] P[nextFin i] u at hu
        change (0 : ℝ) ≤ cross2 P[i] P[nextFin i] v at hv
        change (0 : ℝ) ≤ cross2 P[i] P[nextFin i] (α • u + β • v)
        have hlin : cross2 P[i] P[nextFin i] (α • u + β • v) =
            α * cross2 P[i] P[nextFin i] u + β * cross2 P[i] P[nextFin i] v := by
          unfold cross2
          change (P[nextFin i] 0 - P[i] 0) * ((α * u 1 + β * v 1) - P[i] 1) -
            (P[nextFin i] 1 - P[i] 1) * ((α * u 0 + β * v 0) - P[i] 0) = _
          linear_combination ((P[nextFin i] 0 - P[i] 0) * P[i] 1 -
            (P[nextFin i] 1 - P[i] 1) * P[i] 0) * hαβ
        rw [hlin]; nlinarith only [hα, hβ, hu, hv]
    exact hsub hx
  · intro hhalf
    rw [← hP.fan_union_eq_convexHull]
    -- Same fan-sector lookup using only `hhalf`!
    have hfan_ind : ∀ k : ℕ, (hk : k < P.length) → 2 ≤ k →
        cross2 (P[0]'(by omega)) (P[k]'hk) x ≤ 0 →
        ∃ j : Fin (P.length - 2),
          x ∈ closedTri ({P[0]'(by omega), P[j.val + 1]'(by omega), P[j.val + 2]'(by omega)} : Finset Pt) := by
      intro k
      induction k with
      | zero => intro _ h2; omega
      | succ k ih =>
        intro hk h2 hle
        by_cases hk1 : k = 1
        · have h01 : (0 : ℝ) ≤ cross2 (P[0]'(by omega)) (P[1]'(by omega)) x := by
            have h := hhalf ⟨0, by omega⟩
            have hn : (nextFin (⟨0, by omega⟩ : Fin P.length)).val = 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rwa [show P[nextFin (⟨0, by omega⟩ : Fin P.length)] = P[1]'(by omega) from list_get_eq hn] at h
          have h12 : (0 : ℝ) ≤ cross2 (P[1]'(by omega)) (P[2]'(by omega)) x := by
            have h := hhalf ⟨1, by omega⟩
            have hn : (nextFin (⟨1, by omega⟩ : Fin P.length)).val = 2 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rwa [show P[nextFin (⟨1, by omega⟩ : Fin P.length)] = P[2]'(by omega) from list_get_eq hn] at h
          have h20 : (0 : ℝ) ≤ cross2 (P[2]'(by omega)) (P[0]'(by omega)) x := by
            have : cross2 (P[2]'(by omega)) (P[0]'(by omega)) x = -cross2 (P[0]'(by omega)) (P[2]'(by omega)) x := by
              unfold cross2; ring
            subst hk1; linarith
          have hcr := hP.ccw_triples ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (show (0 : ℕ) < 1 by omega) (show (1 : ℕ) < 2 by omega)
          exact ⟨⟨0, by omega⟩, (mem_closedTri_iff_cross2 hcr).mpr ⟨h12, h20, h01⟩⟩
        · by_cases hprev : cross2 (P[0]'(by omega)) (P[k]'(by omega)) x ≤ 0
          · exact ih (by omega) (by omega) hprev
          · push Not at hprev
            have hkk1 : (0 : ℝ) ≤ cross2 (P[k]'(by omega)) (P[k + 1]'hk) x := by
              have h := hhalf ⟨k, by omega⟩
              have hn : (nextFin (⟨k, by omega⟩ : Fin P.length)).val = k + 1 := by
                dsimp only [nextFin]; exact Nat.mod_eq_of_lt hk
              rwa [show P[nextFin (⟨k, by omega⟩ : Fin P.length)] = P[k + 1]'hk from list_get_eq hn] at h
            have hcr := hP.ccw_triples ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩
              (show (0 : ℕ) < k by omega) (show k < k + 1 by omega)
            have h20 : (0 : ℝ) ≤ cross2 (P[k + 1]'hk) (P[0]'(by omega)) x := by
              have : cross2 (P[k + 1]'hk) (P[0]'(by omega)) x = -cross2 (P[0]'(by omega)) (P[k + 1]'hk) x := by
                unfold cross2; ring
              linarith
            refine ⟨⟨k - 1, by omega⟩, ?_⟩
            rw [show P[k - 1 + 1]'(by omega) = P[k]'(by omega) from list_get_eq (by omega),
                show P[k - 1 + 2]'(by omega) = P[k + 1]'hk from list_get_eq (by omega)]
            exact (mem_closedTri_iff_cross2 hcr).mpr ⟨hkk1, h20, le_of_lt hprev⟩
    have hlast : cross2 (P[0]'(by omega)) (P[P.length - 1]'(by omega)) x ≤ 0 := by
      have h := hhalf ⟨P.length - 1, by omega⟩
      have hn : (nextFin (⟨P.length - 1, by omega⟩ : Fin P.length)).val = 0 := by
        dsimp only [nextFin]; rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
      have h' : (0 : ℝ) ≤ cross2 (P[P.length - 1]'(by omega)) (P[0]'(by omega)) x := by
        rwa [show P[nextFin (⟨P.length - 1, by omega⟩ : Fin P.length)] = P[0]'(by omega) from list_get_eq hn] at h
      have hsym : cross2 (P[0]'(by omega)) (P[P.length - 1]'(by omega)) x =
          -cross2 (P[P.length - 1]'(by omega)) (P[0]'(by omega)) x := by unfold cross2; ring
      linarith
    obtain ⟨j, hjmem⟩ := hfan_ind (P.length - 1) (by omega) (by omega) hlast
    exact Set.mem_iUnion.mpr ⟨j, hjmem⟩

/-- Every `ConvexPoly P` immediately has a `DiskTri P.toFinset` covering
`convexHull ℝ (P.toFinset : Set Pt)` with exact boundary edges, normalized area, and perimeter! -/
theorem ConvexPoly.toDiskTri {P : List Pt} (hP : ConvexPoly P) :
    ∃ K : DiskTri P.toFinset,
      K.bdryEdges = polyEdgeSet P ∧
      K.region = convexHull ℝ (P.toFinset : Set Pt) ∧
      K.totalNormArea = 4 * polySignedArea P / Real.sqrt 3 ∧
      K.totalPerim = polyPerim P := by
  have hm := hP.len_ge
  have hfan : ∀ (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < P.length),
      0 < cross2 (P[0]'(by omega)) (P[i]'(by omega)) (P[j]'hj) :=
    fun i j hi hij hj => hP.ccw_triples ⟨0, by omega⟩ ⟨i, by omega⟩ ⟨j, hj⟩ (show (0 : ℕ) < i by omega) hij
  obtain ⟨K, hbd, hreg, _, harea, hper⟩ := fan_triangulate_from_v0 hP.len_ge hP.nodup hfan
  exact ⟨K, hbd, hreg.trans hP.fan_union_eq_convexHull, harea, hper⟩

/-! ### Inductive construction of the convex hull polygon (`exists_convex_hull_poly`) -/

private noncomputable def perpDepth (dx dy : ℝ) (p v : Pt) : ℝ :=
  dx * (v 1 - p 1) - dy * (v 0 - p 0)

private noncomputable def perpHoriz (dx dy : ℝ) (p v : Pt) : ℝ :=
  dx * (v 0 - p 0) + dy * (v 1 - p 1)

private noncomputable def perpSlope (dx dy : ℝ) (p v : Pt) : ℝ :=
  perpHoriz dx dy p v / perpDepth dx dy p v

private lemma perpSlope_cross (dx dy : ℝ) (p u v : Pt)
    (hdu : perpDepth dx dy p u ≠ 0) (hdv : perpDepth dx dy p v ≠ 0) :
    (dx ^ 2 + dy ^ 2) * cross2 p u v =
      perpDepth dx dy p u * perpDepth dx dy p v * (perpSlope dx dy p u - perpSlope dx dy p v) := by
  unfold perpSlope; field_simp [hdu, hdv]; unfold perpHoriz perpDepth cross2; ring

set_option maxHeartbeats 800000 in
/-- Helper for `convexPoly_insert_point` on an already-rotated `ConvexPoly R` where `R[0]`
maximizes slope and `R[s]` minimizes slope (breaking ties by maximum depth). -/
private lemma convexPoly_insert_rotated {R : List Pt} (hR : ConvexPoly R) {p : Pt}
    (hp : p ∉ convexHull ℝ (R.toFinset : Set Pt)) {s : ℕ} (hs_pos : 1 ≤ s) (hs_lt : s < R.length)
    {dx dy : ℝ} (hAB_pos : 0 < dx ^ 2 + dy ^ 2)
    (hR_dep : ∀ i : Fin R.length, (0 : ℝ) < perpDepth dx dy p R[i])
    (hR_slope_le0 : ∀ j : Fin R.length,
      perpSlope dx dy p R[j] ≤ perpSlope dx dy p (R[0]'(by omega)))
    (hR_slope_ges : ∀ j : Fin R.length,
      perpSlope dx dy p (R[s]'hs_lt) ≤ perpSlope dx dy p R[j])
    (hR_dep_max0 : ∀ j : Fin R.length,
      perpSlope dx dy p R[j] = perpSlope dx dy p (R[0]'(by omega)) →
      perpDepth dx dy p R[j] ≤ perpDepth dx dy p (R[0]'(by omega)))
    (hR_dep_maxs : ∀ j : Fin R.length,
      perpSlope dx dy p R[j] = perpSlope dx dy p (R[s]'hs_lt) →
      perpDepth dx dy p R[j] ≤ perpDepth dx dy p (R[s]'hs_lt))
    (hR_0s : (0 : ℝ) < cross2 p (R[0]'(by omega)) (R[s]'hs_lt)) :
    ∃ Q : List Pt, ConvexPoly Q ∧ Q.toFinset ⊆ insert p R.toFinset ∧
      convexHull ℝ (Q.toFinset : Set Pt) = convexHull ℝ ((insert p R.toFinset : Finset Pt) : Set Pt) := by
  let depth : Pt → ℝ := perpDepth dx dy p
  let horiz : Pt → ℝ := perpHoriz dx dy p
  let slope : Pt → ℝ := perpSlope dx dy p
  have hR_slope_cross : ∀ i j : Fin R.length,
      (dx ^ 2 + dy ^ 2) * cross2 p R[i] R[j] = depth R[i] * depth R[j] * (slope R[i] - slope R[j]) :=
    fun i j => perpSlope_cross dx dy p R[i] R[j] (ne_of_gt (hR_dep i)) (ne_of_gt (hR_dep j))
  have hcol_seg : ∀ u v : Pt, 0 < depth u → 0 < depth v → slope u = slope v →
      u = (1 - depth u / depth v) • p + (depth u / depth v) • v := by
    intro u v hdu hdv hsl
    have hdv_ne : depth v ≠ 0 := ne_of_gt hdv
    have hdu_ne : depth u ≠ 0 := ne_of_gt hdu
    have hhor : horiz u * depth v = horiz v * depth u := by
      dsimp only [slope, horiz, depth] at hsl ⊢; unfold perpSlope at hsl
      exact (div_eq_div_iff hdu_ne hdv_ne).mp hsl
    set t := depth u / depth v
    set X := u 0 - ((1 - t) * p 0 + t * v 0)
    set Y := u 1 - ((1 - t) * p 1 + t * v 1)
    have h1 : dx * X + dy * Y = 0 := by
      have hhor' : horiz u = t * horiz v := by dsimp only [t]; field_simp [hdv_ne]; linarith
      dsimp only [horiz] at hhor'; unfold perpHoriz at hhor'; dsimp only [X, Y]; linear_combination hhor'
    have h2 : dx * Y - dy * X = 0 := by
      have hdep' : depth u = t * depth v := by dsimp only [t]; field_simp [hdv_ne]
      dsimp only [depth] at hdep'; unfold perpDepth at hdep'; dsimp only [X, Y]; linear_combination hdep'
    have hsq : (dx ^ 2 + dy ^ 2) * (X ^ 2 + Y ^ 2) = 0 := by
      have hid : (dx ^ 2 + dy ^ 2) * (X ^ 2 + Y ^ 2) = (dx * X + dy * Y) ^ 2 + (dx * Y - dy * X) ^ 2 := by ring
      rw [hid, h1, h2]; ring
    have hsum0 : X ^ 2 + Y ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hAB_pos)
    have hX0 : X = 0 := by nlinarith only [hsum0, sq_nonneg X, sq_nonneg Y]
    have hY0 : Y = 0 := by nlinarith only [hsum0, sq_nonneg X, sq_nonneg Y]
    apply pt_ext
    · change u 0 = (1 - t) * p 0 + t * v 0; dsimp only [X] at hX0; linarith
    · change u 1 = (1 - t) * p 1 + t * v 1; dsimp only [Y] at hY0; linarith
  have hstrict_0 : ∀ u : ℕ, (hu : u < R.length) → 0 < u → u ≤ s →
      (0 : ℝ) < cross2 p (R[0]'(by omega)) (R[u]'hu) := by
    intro u hu hu0 hus
    by_cases huse : u = s
    · subst huse; exact hR_0s
    · have hle := hR_slope_le0 ⟨u, hu⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hdep := hR_dep_max0 ⟨u, hu⟩ heq
        have hseg := hcol_seg (R[u]'hu) (R[0]'(by omega)) (hR_dep ⟨u, hu⟩) (hR_dep ⟨0, by omega⟩) heq
        set t := depth (R[u]'hu) / depth (R[0]'(by omega))
        have ht1 : t ≤ 1 := (div_le_one (hR_dep ⟨0, by omega⟩)).mpr hdep
        have hcr_u : cross2 (R[0]'(by omega)) (R[s]'hs_lt) (R[u]'hu) =
            ((1 : ℝ) - t) * cross2 (R[0]'(by omega)) (R[s]'hs_lt) p := by
          rw [hseg]; unfold cross2
          change ((R[s]'hs_lt) 0 - (R[0]'(by omega)) 0) * (((1 - t) * p 1 + t * (R[0]'(by omega)) 1) - (R[0]'(by omega)) 1) -
            ((R[s]'hs_lt) 1 - (R[0]'(by omega)) 1) * (((1 - t) * p 0 + t * (R[0]'(by omega)) 0) - (R[0]'(by omega)) 0) = _
          ring
        have hpos_p : (0 : ℝ) < cross2 (R[0]'(by omega)) (R[s]'hs_lt) p := by
          have : cross2 (R[0]'(by omega)) (R[s]'hs_lt) p = cross2 p (R[0]'(by omega)) (R[s]'hs_lt) := by
            unfold cross2; ring
          linarith
        have hneg_u : cross2 (R[0]'(by omega)) (R[s]'hs_lt) (R[u]'hu) < (0 : ℝ) := by
          have h : (0 : ℝ) < cross2 (R[0]'(by omega)) (R[u]'hu) (R[s]'hs_lt) :=
            hR.ccw_triples ⟨0, by omega⟩ ⟨u, hu⟩ ⟨s, hs_lt⟩ hu0 (show u < s by omega)
          have hsym : cross2 (R[0]'(by omega)) (R[s]'hs_lt) (R[u]'hu) =
              -cross2 (R[0]'(by omega)) (R[u]'hu) (R[s]'hs_lt) := by unfold cross2; ring
          linarith
        nlinarith only [hcr_u, ht1, hpos_p, hneg_u]
      · have h : (dx ^ 2 + dy ^ 2) * cross2 p (R[0]'(by omega)) (R[u]'hu) =
            depth (R[0]'(by omega)) * depth (R[u]'hu) * (slope (R[0]'(by omega)) - slope (R[u]'hu)) :=
          hR_slope_cross ⟨0, by omega⟩ ⟨u, hu⟩
        have hd0 : (0 : ℝ) < depth (R[0]'(by omega)) := hR_dep ⟨0, by omega⟩
        have hdu : (0 : ℝ) < depth (R[u]'hu) := hR_dep ⟨u, hu⟩
        have hlt' : slope (R[u]'hu) < slope (R[0]'(by omega)) := hlt
        have hpos : 0 < depth (R[0]'(by omega)) * depth (R[u]'hu) * (slope (R[0]'(by omega)) - slope (R[u]'hu)) :=
          mul_pos (mul_pos hd0 hdu) (sub_pos.mpr hlt')
        nlinarith only [h, hAB_pos, hpos]
  have hstrict_s : ∀ u : ℕ, (hu : u < R.length) → u < s →
      (0 : ℝ) < cross2 p (R[u]'hu) (R[s]'hs_lt) := by
    intro u hu hus
    by_cases hu0 : u = 0
    · subst hu0; exact hR_0s
    · have hle := hR_slope_ges ⟨u, hu⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hdep := hR_dep_maxs ⟨u, hu⟩ heq.symm
        have hseg := hcol_seg (R[u]'hu) (R[s]'hs_lt) (hR_dep ⟨u, hu⟩) (hR_dep ⟨s, hs_lt⟩) heq.symm
        set t := depth (R[u]'hu) / depth (R[s]'hs_lt)
        have ht1 : t ≤ 1 := (div_le_one (hR_dep ⟨s, hs_lt⟩)).mpr hdep
        have hcr_u : cross2 (R[0]'(by omega)) (R[s]'hs_lt) (R[u]'hu) =
            ((1 : ℝ) - t) * cross2 (R[0]'(by omega)) (R[s]'hs_lt) p := by
          rw [hseg]; unfold cross2
          change ((R[s]'hs_lt) 0 - (R[0]'(by omega)) 0) * (((1 - t) * p 1 + t * (R[s]'hs_lt) 1) - (R[0]'(by omega)) 1) -
            ((R[s]'hs_lt) 1 - (R[0]'(by omega)) 1) * (((1 - t) * p 0 + t * (R[s]'hs_lt) 0) - (R[0]'(by omega)) 0) = _
          ring
        have hpos_p : (0 : ℝ) < cross2 (R[0]'(by omega)) (R[s]'hs_lt) p := by
          have : cross2 (R[0]'(by omega)) (R[s]'hs_lt) p = cross2 p (R[0]'(by omega)) (R[s]'hs_lt) := by
            unfold cross2; ring
          linarith
        have hneg_u : cross2 (R[0]'(by omega)) (R[s]'hs_lt) (R[u]'hu) < (0 : ℝ) := by
          have h : (0 : ℝ) < cross2 (R[0]'(by omega)) (R[u]'hu) (R[s]'hs_lt) :=
            hR.ccw_triples ⟨0, by omega⟩ ⟨u, hu⟩ ⟨s, hs_lt⟩ (show (0 : ℕ) < u by omega) hus
          have hsym : cross2 (R[0]'(by omega)) (R[s]'hs_lt) (R[u]'hu) =
              -cross2 (R[0]'(by omega)) (R[u]'hu) (R[s]'hs_lt) := by unfold cross2; ring
          linarith
        nlinarith only [hcr_u, ht1, hpos_p, hneg_u]
      · have h : (dx ^ 2 + dy ^ 2) * cross2 p (R[u]'hu) (R[s]'hs_lt) =
            depth (R[u]'hu) * depth (R[s]'hs_lt) * (slope (R[u]'hu) - slope (R[s]'hs_lt)) :=
          hR_slope_cross ⟨u, hu⟩ ⟨s, hs_lt⟩
        have hdu : (0 : ℝ) < depth (R[u]'hu) := hR_dep ⟨u, hu⟩
        have hds : (0 : ℝ) < depth (R[s]'hs_lt) := hR_dep ⟨s, hs_lt⟩
        have hlt' : slope (R[s]'hs_lt) < slope (R[u]'hu) := hlt
        have hpos : 0 < depth (R[u]'hu) * depth (R[s]'hs_lt) * (slope (R[u]'hu) - slope (R[s]'hs_lt)) :=
          mul_pos (mul_pos hdu hds) (sub_pos.mpr hlt')
        nlinarith only [h, hAB_pos, hpos]
  have hstrict_uv : ∀ u v : ℕ, (hu : u < R.length) → (hv : v < R.length) → u < v → v ≤ s →
      (0 : ℝ) < cross2 (R[u]'hu) (R[v]'hv) p := by
    intro u v hu hv huv hvs
    by_cases hu0 : u = 0
    · subst hu0
      have h := hstrict_0 v hv huv hvs
      have hcyc : cross2 (R[0]'hu) (R[v]'hv) p = cross2 p (R[0]'hu) (R[v]'hv) := by unfold cross2; ring
      linarith
    · by_cases hvs' : v = s
      · subst hvs'
        have h := hstrict_s u hu huv
        have hcyc : cross2 (R[u]'hu) (R[v]'hv) p = cross2 p (R[u]'hu) (R[v]'hv) := by unfold cross2; ring
        linarith
      · by_contra hle; push Not at hle
        have h0u : 0 < cross2 p (R[0]'(by omega)) (R[u]'hu) := hstrict_0 u hu (by omega) (by omega)
        have hus : 0 < cross2 p (R[u]'hu) (R[s]'hs_lt) := hstrict_s u hu (by omega)
        have h0uv : (0 : ℝ) < cross2 (R[0]'(by omega)) (R[u]'hu) (R[v]'hv) :=
          hR.ccw_triples ⟨0, by omega⟩ ⟨u, hu⟩ ⟨v, hv⟩ (show (0 : ℕ) < u by omega) huv
        have h0us : (0 : ℝ) < cross2 (R[0]'(by omega)) (R[u]'hu) (R[s]'hs_lt) :=
          hR.ccw_triples ⟨0, by omega⟩ ⟨u, hu⟩ ⟨s, hs_lt⟩ (show (0 : ℕ) < u by omega) (show u < s by omega)
        have huvs : (0 : ℝ) < cross2 (R[u]'hu) (R[v]'hv) (R[s]'hs_lt) :=
          hR.ccw_triples ⟨u, hu⟩ ⟨v, hv⟩ ⟨s, hs_lt⟩ huv (show v < s by omega)
        have hplucker : cross2 p (R[0]'(by omega)) (R[u]'hu) * cross2 (R[u]'hu) (R[s]'hs_lt) (R[v]'hv) =
            cross2 (R[0]'(by omega)) (R[u]'hu) (R[v]'hv) * cross2 p (R[u]'hu) (R[s]'hs_lt) +
            (-cross2 (R[u]'hu) (R[v]'hv) p) * cross2 (R[0]'(by omega)) (R[u]'hu) (R[s]'hs_lt) := by
          unfold cross2; ring
        have hsym : cross2 (R[u]'hu) (R[s]'hs_lt) (R[v]'hv) =
            -cross2 (R[u]'hu) (R[v]'hv) (R[s]'hs_lt) := by unfold cross2; ring
        nlinarith only [hplucker, hsym, h0u, hus, h0uv, h0us, huvs, hle]
  let Q : List Pt := R.take (s + 1) ++ [p]
  have hQlen : Q.length = s + 2 := by
    dsimp only [Q]; rw [List.length_append, List.length_take, List.length_singleton]; omega
  have hQget_lt : ∀ (i : ℕ) (hi : i < Q.length) (his : i ≤ s), Q[i]'hi = R[i]'(by omega) := by
    intro i hi his
    dsimp only [Q]
    have htlen : (R.take (s + 1)).length = s + 1 := by rw [List.length_take]; omega
    rw [List.getElem_append_left (by omega), List.getElem_take]
  have hQgetF_lt : ∀ (i : Fin Q.length) (his : i.val ≤ s), Q[i] = R[i.val]'(by omega) :=
    fun i his => hQget_lt i.val i.isLt his
  have hQget_last : ∀ (hi : s + 1 < Q.length), Q[s + 1]'hi = p := by
    intro hi; dsimp only [Q]
    have htlen : (R.take (s + 1)).length = s + 1 := by rw [List.length_take]; omega
    rw [List.getElem_append_right (by omega)]
    simp only [htlen, Nat.sub_self, List.getElem_cons_zero]
  have hp_not_R : p ∉ R := fun h => hp (subset_convexHull ℝ _ (List.mem_toFinset.mpr h))
  have hQ_cvx : ConvexPoly Q := by
    refine ⟨by omega, ?_, ?_⟩
    · dsimp only [Q]
      rw [List.nodup_append]
      refine ⟨hR.nodup.sublist (List.take_sublist _ _), List.nodup_singleton p, ?_⟩
      intro x hx y hy heq
      rw [List.mem_singleton] at hy; subst hy; subst heq
      exact hp_not_R (List.mem_of_mem_take hx)
    · intro i j l hij hjl
      have hl_lt : l.val < s + 2 := by have := l.isLt; omega
      by_cases hls : l.val ≤ s
      · rw [hQgetF_lt i (by omega), hQgetF_lt j (by omega), hQgetF_lt l hls]
        exact hR.ccw_triples ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ hij hjl
      · have hl_eq : l.val = s + 1 := by omega
        have hQ_l : Q[l] = p := by
          rw [show Q[l] = Q[s + 1]'(by omega) from list_get_eq hl_eq, hQget_last]
        rw [hQgetF_lt i (by omega), hQgetF_lt j (by omega), hQ_l]
        exact hstrict_uv i.val j.val (by omega) (by omega) hij (by omega)
  have hQsub : Q.toFinset ⊆ insert p R.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx
    dsimp only [Q] at hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_of_mem_take hx))
    · exact Finset.mem_insert_self _ _
  refine ⟨Q, hQ_cvx, hQsub, ?_⟩
  apply Set.Subset.antisymm
  · exact convexHull_mono (by intro x hx; exact hQsub hx)
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    rw [Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | hxR
    · exact subset_convexHull ℝ _ (List.mem_toFinset.mpr (by dsimp only [Q]; simp))
    · rw [List.mem_toFinset] at hxR
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxR
      by_cases hks : k ≤ s
      · exact subset_convexHull ℝ _ (List.mem_toFinset.mpr (by
          have : R[k]'hk = Q[k]'(by omega) := (hQget_lt k (by omega) hks).symm
          rw [this]; exact List.getElem_mem _))
      · rw [hQ_cvx.mem_convexHull_iff]
        intro e
        by_cases hes : e.val < s
        · have hn : (nextFin e).val = e.val + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          rw [hQgetF_lt e (by omega), hQgetF_lt (nextFin e) (by omega),
              show R[(nextFin e).val]'(by omega) = R[e.val + 1]'(by omega) from list_get_eq hn]
          exact le_of_lt (hR.ccw_triples ⟨e.val, by omega⟩ ⟨e.val + 1, by omega⟩ ⟨k, hk⟩
            (show e.val < e.val + 1 by omega) (show e.val + 1 < k by omega))
        · by_cases heq : e.val = s
          · have hn : (nextFin e).val = s + 1 := by
              dsimp only [nextFin]; rw [heq]; exact Nat.mod_eq_of_lt (by omega)
            have h1 : Q[e] = R[s]'hs_lt := by
              rw [hQgetF_lt e (by omega)]; exact list_get_eq heq
            have h2 : Q[nextFin e] = p := by
              rw [show Q[nextFin e] = Q[s + 1]'(by omega) from list_get_eq hn, hQget_last]
            rw [h1, h2]
            have hcyc : cross2 (R[s]'hs_lt) p (R[k]'hk) = cross2 p (R[k]'hk) (R[s]'hs_lt) := by
              unfold cross2; ring
            rw [hcyc]
            have hsc : (dx ^ 2 + dy ^ 2) * cross2 p (R[k]'hk) (R[s]'hs_lt) =
                depth (R[k]'hk) * depth (R[s]'hs_lt) * (slope (R[k]'hk) - slope (R[s]'hs_lt)) :=
              hR_slope_cross ⟨k, hk⟩ ⟨s, hs_lt⟩
            have hle : slope (R[s]'hs_lt) ≤ slope (R[k]'hk) := hR_slope_ges ⟨k, hk⟩
            have hdk : (0 : ℝ) < depth (R[k]'hk) := hR_dep ⟨k, hk⟩
            have hds : (0 : ℝ) < depth (R[s]'hs_lt) := hR_dep ⟨s, hs_lt⟩
            have hnn : 0 ≤ depth (R[k]'hk) * depth (R[s]'hs_lt) * (slope (R[k]'hk) - slope (R[s]'hs_lt)) :=
              mul_nonneg (mul_nonneg (le_of_lt hdk) (le_of_lt hds)) (sub_nonneg.mpr hle)
            nlinarith only [hsc, hAB_pos, hnn]
          · have he_last : e.val = s + 1 := by have := e.isLt; omega
            have hn : (nextFin e).val = 0 := by
              dsimp only [nextFin]; rw [show e.val + 1 = Q.length by omega, Nat.mod_self]
            have h1 : Q[e] = p := by
              rw [show Q[e] = Q[s + 1]'(by omega) from list_get_eq he_last, hQget_last]
            have h2 : Q[nextFin e] = R[0]'(by omega) := by
              rw [hQgetF_lt (nextFin e) (by omega)]; exact list_get_eq hn
            rw [h1, h2]
            have hsc : (dx ^ 2 + dy ^ 2) * cross2 p (R[0]'(by omega)) (R[k]'hk) =
                depth (R[0]'(by omega)) * depth (R[k]'hk) * (slope (R[0]'(by omega)) - slope (R[k]'hk)) :=
              hR_slope_cross ⟨0, by omega⟩ ⟨k, hk⟩
            have hle : slope (R[k]'hk) ≤ slope (R[0]'(by omega)) := hR_slope_le0 ⟨k, hk⟩
            have hd0 : (0 : ℝ) < depth (R[0]'(by omega)) := hR_dep ⟨0, by omega⟩
            have hdk : (0 : ℝ) < depth (R[k]'hk) := hR_dep ⟨k, hk⟩
            have hnn : 0 ≤ depth (R[0]'(by omega)) * depth (R[k]'hk) * (slope (R[0]'(by omega)) - slope (R[k]'hk)) :=
              mul_nonneg (mul_nonneg (le_of_lt hd0) (le_of_lt hdk)) (sub_nonneg.mpr hle)
            nlinarith only [hsc, hAB_pos, hnn]

set_option maxHeartbeats 800000 in
/-- Adding a single point `p ∉ convexHull ℝ (P.toFinset : Set Pt)` to a `ConvexPoly P` produces
a new `ConvexPoly Q` with `Q.toFinset ⊆ insert p P.toFinset` and
`convexHull ℝ (Q.toFinset : Set Pt) = convexHull ℝ ((insert p P.toFinset : Finset Pt) : Set Pt)`. -/
lemma convexPoly_insert_point {P : List Pt} (hP : ConvexPoly P) {p : Pt}
    (hp : p ∉ convexHull ℝ (P.toFinset : Set Pt)) :
    ∃ Q : List Pt, ConvexPoly Q ∧ Q.toFinset ⊆ insert p P.toFinset ∧
      convexHull ℝ (Q.toFinset : Set Pt) = convexHull ℝ ((insert p P.toFinset : Finset Pt) : Set Pt) := by
  have hm := hP.len_ge
  -- Since p ∉ convexHull P, some edge k satisfies cross2 P[k] P[nextFin k] p < 0!
  have hex_neg : ∃ k : Fin P.length, cross2 P[k] P[nextFin k] p < 0 := by
    by_contra hall
    push Not at hall
    exact hp ((hP.mem_convexHull_iff p).mpr hall)
  obtain ⟨k₀, hk₀⟩ := hex_neg
  -- Define directed edge vector d = P[nextFin k₀] - P[k₀] and inward normal n = (-d₁, d₀).
  set A := P[k₀]
  set B := P[nextFin k₀]
  set dx : ℝ := B 0 - A 0
  set dy : ℝ := B 1 - A 1
  have hAB_pos : 0 < dx ^ 2 + dy ^ 2 := by
    have hnz : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h; push Not at h
      have h0 : cross2 A B p = 0 := by unfold cross2; dsimp only [dx, dy] at h; rw [h.1, h.2]; ring
      linarith
    rcases hnz with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg dy]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg dx]
  -- Depth `h(v) = cross2 A B v - cross2 A B p > 0` for EVERY vertex v of P!
  let depth : Pt → ℝ := perpDepth dx dy p
  let horiz : Pt → ℝ := perpHoriz dx dy p
  let slope : Pt → ℝ := perpSlope dx dy p
  have hdepth_pos : ∀ i : Fin P.length, (0 : ℝ) < depth P[i] := by
    intro i
    have hid : depth P[i] = cross2 A B P[i] - cross2 A B p := by
      dsimp only [depth, dx, dy]; unfold perpDepth cross2; ring
    rw [hid]
    by_cases h1 : i = k₀
    · subst h1; have : cross2 A B A = 0 := by unfold cross2; ring
      linarith
    · by_cases h2 : i = nextFin k₀
      · rw [h2]; have : cross2 A B B = 0 := by unfold cross2; ring
        linarith
      · linarith [hP.strict_left k₀ i h1 h2]
  have hslope_cross : ∀ i j : Fin P.length,
      (dx ^ 2 + dy ^ 2) * cross2 p P[i] P[j] =
        depth P[i] * depth P[j] * (slope P[i] - slope P[j]) :=
    fun i j => perpSlope_cross dx dy p P[i] P[j] (ne_of_gt (hdepth_pos i)) (ne_of_gt (hdepth_pos j))
  -- Pick `i_max` maximizing `slope` (and among ties, MAXIMIZING `depth`!),
  -- and `i_min` minimizing `slope` (and among ties, MAXIMIZING `depth`!).
  -- Since `cross2 p u v > 0 ↔ slope u > slope v`:
  -- `i_max` has `cross2 p P[i_max] P[j] ≥ 0` for all `j`,
  -- `i_min` has `cross2 p P[j] P[i_min] ≥ 0` for all `j`!
  have huniv_ne : (Finset.univ : Finset (Fin P.length)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0_tmp, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin P.length => slope P[i]) huniv_ne
  set S_max := Finset.univ.filter (fun i : Fin P.length => slope P[i] = slope P[i0_tmp])
  have hSmax_ne : S_max.Nonempty := ⟨i0_tmp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i_max, himax_mem, himax_dep⟩ := Finset.exists_max_image S_max (fun i : Fin P.length => depth P[i]) hSmax_ne
  have himax_slope : ∀ j : Fin P.length, slope P[j] ≤ slope P[i_max] := by
    intro j; rw [(Finset.mem_filter.mp himax_mem).2]; exact hi0_max j (Finset.mem_univ _)
  obtain ⟨i1_tmp, _, hi1_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin P.length => slope P[i]) huniv_ne
  set S_min := Finset.univ.filter (fun i : Fin P.length => slope P[i] = slope P[i1_tmp])
  have hSmin_ne : S_min.Nonempty := ⟨i1_tmp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i_min, himin_mem, himin_dep⟩ := Finset.exists_max_image S_min (fun i : Fin P.length => depth P[i]) hSmin_ne
  have himin_slope : ∀ j : Fin P.length, slope P[i_min] ≤ slope P[j] := by
    intro j; rw [(Finset.mem_filter.mp himin_mem).2]; exact hi1_min j (Finset.mem_univ _)
  -- Note `slope P[i_min] < slope P[i_max]`! Otherwise all vertices are collinear with `p`, contradicting `ConvexPoly`!
  have hslope_lt : slope P[i_min] < slope P[i_max] := by
    by_contra hle; push Not at hle
    have hall_eq : ∀ j : Fin P.length, slope P[j] = slope P[i_max] := fun j =>
      le_antisymm (himax_slope j) (le_trans hle (himin_slope j))
    have hcr01 : cross2 p (P[0]'(by omega)) (P[1]'(by omega)) = 0 := by
      have h := hslope_cross ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [hall_eq ⟨0, by omega⟩, hall_eq ⟨1, by omega⟩, sub_self, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hAB_pos)
    have hcr02 : cross2 p (P[0]'(by omega)) (P[2]'(by omega)) = 0 := by
      have h := hslope_cross ⟨0, by omega⟩ ⟨2, by omega⟩
      rw [hall_eq ⟨0, by omega⟩, hall_eq ⟨2, by omega⟩, sub_self, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hAB_pos)
    have hcr12 : cross2 p (P[1]'(by omega)) (P[2]'(by omega)) = 0 := by
      have h := hslope_cross ⟨1, by omega⟩ ⟨2, by omega⟩
      rw [hall_eq ⟨1, by omega⟩, hall_eq ⟨2, by omega⟩, sub_self, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hAB_pos)
    have htri : cross2 (P[0]'(by omega)) (P[1]'(by omega)) (P[2]'(by omega)) =
        cross2 p (P[0]'(by omega)) (P[1]'(by omega)) +
        cross2 p (P[1]'(by omega)) (P[2]'(by omega)) -
        cross2 p (P[0]'(by omega)) (P[2]'(by omega)) := by unfold cross2; ring
    have h012 : (0 : ℝ) < cross2 (P[0]'(by omega)) (P[1]'(by omega)) (P[2]'(by omega)) :=
      hP.ccw_triples ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (show (0 : ℕ) < 1 by omega) (show (1 : ℕ) < 2 by omega)
    linarith [h012]
  have hi_ne : i_max ≠ i_min := fun h => by rw [h] at hslope_lt; exact lt_irrefl _ hslope_lt
  -- Rotate `P` by `i_max.val` so that `R[0] = P[i_max]` and `R[s] = P[i_min]` for some `1 ≤ s < P.length`!
  let R := rotateList P i_max.val
  have hR : ConvexPoly R := hP.rotate i_max.val
  have hRlen : R.length = P.length := rotateList_length P i_max.val
  have hRto : R.toFinset = P.toFinset := by
    ext x; simp only [List.mem_toFinset]
    constructor
    · intro hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [rotateList_getElem]; exact List.getElem_mem _
    · intro hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      let t := (j + P.length - i_max.val) % P.length
      have ht : t < R.length := by rw [hRlen]; exact Nat.mod_lt _ (by omega)
      have hget : R[t]'ht = P[j]'hj := by
        rw [rotateList_getElem]
        apply list_get_eq
        have h1 : (t + i_max.val) % P.length = (j + P.length - i_max.val + i_max.val) % P.length := by
          dsimp only [t]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show j + P.length - i_max.val + i_max.val = j + P.length by have := i_max.isLt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [← hget]; exact List.getElem_mem ht
  -- Find the index `s` of `P[i_min]` in `R`:
  let m := P.length
  let s := (i_min.val + m - i_max.val) % m
  have hs_lt : s < m := Nat.mod_lt _ (by omega)
  have hs_pos : 1 ≤ s := by
    by_contra hs0; have h0 : s = 0 := by omega
    have hget : (s + i_max.val) % m = i_min.val := by
      have h1 : (s + i_max.val) % m = (i_min.val + m - i_max.val + i_max.val) % m := by
        dsimp only [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show i_min.val + m - i_max.val + i_max.val = i_min.val + m by have := i_max.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i_min.isLt]
    rw [h0, zero_add, Nat.mod_eq_of_lt i_max.isLt] at hget
    exact hi_ne (Fin.ext hget)
  have hR0 : R[0]'(by omega) = P[i_max] := by
    rw [rotateList_getElem]; apply list_get_eq; rw [zero_add, Nat.mod_eq_of_lt i_max.isLt]
  have hRs : R[s]'(by omega) = P[i_min] := by
    rw [rotateList_getElem]; apply list_get_eq
    have h1 : (s + i_max.val) % m = (i_min.val + m - i_max.val + i_max.val) % m := by
      dsimp only [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show i_min.val + m - i_max.val + i_max.val = i_min.val + m by have := i_max.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i_min.isLt]
  -- Transfer slope & depth properties to `R`:
  have hR_dep : ∀ i : Fin R.length, 0 < depth R[i] := fun i => by
    rw [rotateList_getElem_fin P i_max.val i]
    exact hdepth_pos ⟨(i.val + i_max.val) % m, Nat.mod_lt _ (by omega)⟩
  have hR_slope_cross : ∀ i j : Fin R.length,
      (dx ^ 2 + dy ^ 2) * cross2 p R[i] R[j] = depth R[i] * depth R[j] * (slope R[i] - slope R[j]) := fun i j => by
    rw [rotateList_getElem_fin P i_max.val i, rotateList_getElem_fin P i_max.val j]
    exact hslope_cross ⟨(i.val + i_max.val) % m, Nat.mod_lt _ (by omega)⟩
      ⟨(j.val + i_max.val) % m, Nat.mod_lt _ (by omega)⟩
  have hR_slope_le0 : ∀ j : Fin R.length, slope R[j] ≤ slope (R[0]'(by omega)) := fun j => by
    rw [hR0, rotateList_getElem_fin P i_max.val j]
    exact himax_slope ⟨(j.val + i_max.val) % m, Nat.mod_lt _ (by omega)⟩
  have hR_slope_ges : ∀ j : Fin R.length, slope (R[s]'(by omega)) ≤ slope R[j] := fun j => by
    rw [hRs, rotateList_getElem_fin P i_max.val j]
    exact himin_slope ⟨(j.val + i_max.val) % m, Nat.mod_lt _ (by omega)⟩
  have hR_dep_max0 : ∀ j : Fin R.length, slope R[j] = slope (R[0]'(by omega)) →
      depth R[j] ≤ depth (R[0]'(by omega)) := by
    intro j heq; rw [hR0, rotateList_getElem_fin P i_max.val j] at heq ⊢
    exact himax_dep ⟨(j.val + i_max.val) % m, Nat.mod_lt _ (by omega)⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans (Finset.mem_filter.mp himax_mem).2⟩)
  have hR_dep_maxs : ∀ j : Fin R.length, slope R[j] = slope (R[s]'(by omega)) →
      depth R[j] ≤ depth (R[s]'(by omega)) := by
    intro j heq; rw [hRs, rotateList_getElem_fin P i_max.val j] at heq ⊢
    exact himin_dep ⟨(j.val + i_max.val) % m, Nat.mod_lt _ (by omega)⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans (Finset.mem_filter.mp himin_mem).2⟩)
  have hR_0s : (0 : ℝ) < cross2 p (R[0]'(by omega)) (R[s]'(by omega)) := by
    have h := hslope_cross i_max i_min
    have hd0 : (0 : ℝ) < depth P[i_max] := hdepth_pos i_max
    have hds : (0 : ℝ) < depth P[i_min] := hdepth_pos i_min
    have hpos : 0 < depth P[i_max] * depth P[i_min] * (slope P[i_max] - slope P[i_min]) :=
      mul_pos (mul_pos hd0 hds) (sub_pos.mpr hslope_lt)
    rw [hR0, hRs]
    nlinarith only [h, hAB_pos, hpos]
  have hpR : p ∉ convexHull ℝ (R.toFinset : Set Pt) := by rwa [hRto]
  have hs_ltR : s < R.length := by rw [hRlen]; exact hs_lt
  obtain ⟨Q, hQ, hQsub, hQhull⟩ := convexPoly_insert_rotated hR hpR hs_pos hs_ltR hAB_pos
    hR_dep hR_slope_le0 hR_slope_ges hR_dep_max0 hR_dep_maxs hR_0s
  rw [hRto] at hQsub hQhull
  exact ⟨Q, hQ, hQsub, hQhull⟩

/-- Every finite noncollinear planar point set `S : Finset Pt` has a strictly CCW convex
hull polygon `P` with `P.toFinset ⊆ S` and `convexHull ℝ (P.toFinset : Set Pt) = convexHull ℝ (S : Set Pt)`. -/
theorem exists_convex_hull_poly {S : Finset Pt}
    (hnc : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, cross2 a b c ≠ 0) :
    ∃ P : List Pt, ConvexPoly P ∧ P.toFinset ⊆ S ∧
      convexHull ℝ (P.toFinset : Set Pt) = convexHull ℝ (S : Set Pt) := by
  obtain ⟨a, haS, b, hbS, c, hcS, hcr⟩ := hnc
  -- Orient `(a, b, c)` CCW into a base 3-gon `P₀`:
  obtain ⟨u, v, w, huS, hvS, hwS, hcr0⟩ :
      ∃ u v w : Pt, u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ 0 < cross2 u v w := by
    rcases lt_or_gt_of_ne hcr with hneg | hpos
    · exact ⟨a, c, b, haS, hcS, hbS, by unfold cross2 at hneg ⊢; linarith⟩
    · exact ⟨a, b, c, haS, hbS, hcS, hpos⟩
  have huv : u ≠ v := fun h => by subst h; unfold cross2 at hcr0; linarith
  have huw : u ≠ w := fun h => by subst h; unfold cross2 at hcr0; linarith
  have hvw : v ≠ w := fun h => by subst h; unfold cross2 at hcr0; linarith
  let P₀ : List Pt := [u, v, w]
  have hP₀ : ConvexPoly P₀ := by
    refine ⟨by simp [P₀], by simp [P₀, huv, huw, hvw], ?_⟩
    intro i j k hij hjk
    have hlen0 : P₀.length = 3 := rfl
    have hklt : k.val < 3 := hlen0 ▸ k.isLt
    have hi : i.val = 0 := by omega
    have hj : j.val = 1 := by omega
    have hk : k.val = 2 := by omega
    have h1 : P₀[i] = u := by simp [P₀, hi]
    have h2 : P₀[j] = v := by simp [P₀, hj]
    have h3 : P₀[k] = w := by simp [P₀, hk]
    rw [h1, h2, h3]; exact hcr0
  have hP₀_sub : P₀.toFinset ⊆ S := by
    intro x hx; simp only [P₀, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  -- Inductively absorb the remaining points `T = S \ P₀.toFinset`!
  suffices hstep : ∀ T : Finset Pt, ∀ P : List Pt, ConvexPoly P → P.toFinset ⊆ S → T ⊆ S →
      ∃ Q : List Pt, ConvexPoly Q ∧ Q.toFinset ⊆ S ∧
        convexHull ℝ (Q.toFinset : Set Pt) = convexHull ℝ ((P.toFinset ∪ T : Finset Pt) : Set Pt) by
    obtain ⟨Q, hQ, hQsub, hQhull⟩ := hstep (S \ P₀.toFinset) P₀ hP₀ hP₀_sub Finset.sdiff_subset
    have hunion : P₀.toFinset ∪ (S \ P₀.toFinset) = S := Finset.union_sdiff_of_subset hP₀_sub
    rw [hunion] at hQhull
    exact ⟨Q, hQ, hQsub, hQhull⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro P hP hPsub _
    exact ⟨P, hP, hPsub, by simp⟩
  | @insert p T hpT ih =>
    intro P hP hPsub hTsub
    have hpS : p ∈ S := hTsub (Finset.mem_insert_self _ _)
    have hTsub' : T ⊆ S := Finset.Subset.trans (Finset.subset_insert _ _) hTsub
    obtain ⟨Q1, hQ1, hQ1sub, hQ1hull⟩ := ih P hP hPsub hTsub'
    have hset_eq : ((P.toFinset ∪ insert p T : Finset Pt) : Set Pt) =
        insert p ((P.toFinset ∪ T : Finset Pt) : Set Pt) := by
      ext x; simp only [Finset.coe_union, Finset.coe_insert, Set.mem_union, Set.mem_insert_iff]; tauto
    by_cases hp_in : p ∈ convexHull ℝ (Q1.toFinset : Set Pt)
    · refine ⟨Q1, hQ1, hQ1sub, ?_⟩
      rw [hset_eq]
      apply Set.Subset.antisymm
      · rw [hQ1hull]; exact convexHull_mono (Set.subset_insert _ _)
      · apply convexHull_min _ (convex_convexHull ℝ _)
        rintro x (rfl | hx)
        · exact hp_in
        · rw [hQ1hull]; exact subset_convexHull ℝ _ hx
    · obtain ⟨Q2, hQ2, hQ2sub, hQ2hull⟩ := convexPoly_insert_point hQ1 hp_in
      refine ⟨Q2, hQ2, Finset.Subset.trans hQ2sub (Finset.insert_subset hpS hQ1sub), ?_⟩
      rw [hQ2hull, hset_eq]
      apply Set.Subset.antisymm
      · apply convexHull_min _ (convex_convexHull ℝ _)
        rintro x hx
        rw [Finset.mem_coe, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · have h1 : x ∈ convexHull ℝ ((P.toFinset ∪ T : Finset Pt) : Set Pt) := by
            rw [← hQ1hull]; exact subset_convexHull ℝ _ hx
          exact convexHull_mono (Set.subset_insert _ _) h1
      · apply convexHull_min _ (convex_convexHull ℝ _)
        rintro x (rfl | hx)
        · exact subset_convexHull ℝ _ (by simp)
        · have h1 : x ∈ convexHull ℝ (Q1.toFinset : Set Pt) := by
            rw [hQ1hull]; exact subset_convexHull ℝ _ hx
          exact convexHull_mono (by intro y hy; exact Finset.mem_insert_of_mem hy) h1

/-! ### Full existence of Delaunay triangulations (`exists_delaunay_triangulation`) -/

/-- Every finite noncollinear planar point set `S : Finset Pt` has a Delaunay triangulation
of its convex hull with vertex set `S` (first part of `known:del`). -/
theorem exists_delaunay_triangulation {S : Finset Pt}
    (hnc : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, cross2 a b c ≠ 0) :
    ∃ K : ConvexHullTri S, IsDelaunay K := by
  obtain ⟨P, hP, hPsub, hPhull⟩ := exists_convex_hull_poly hnc
  obtain ⟨K₀, _, hreg₀, _, _⟩ := hP.toDiskTri
  have hSreg : ∀ p ∈ S, p ∈ K₀.region := fun p hp => by
    rw [hreg₀, hPhull]; exact subset_convexHull ℝ _ hp
  obtain ⟨K₁, hreg₁, _, _, _⟩ := insert_finset_into_diskTri K₀ hPsub hSreg
  have hK₁_hull : K₁.region = convexHull ℝ (S : Set Pt) := hreg₁.trans (hreg₀.trans hPhull)
  let K_init : ConvexHullTri S := K₁.toConvexHullTri hK₁_hull
  exact exists_delaunay_of_convexHullTri K_init

end Conjectures.ArxivProblems.TriangularMinusOneAux
