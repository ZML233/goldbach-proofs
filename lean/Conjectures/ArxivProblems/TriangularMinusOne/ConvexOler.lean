import Conjectures.ArxivProblems.TriangularMinusOne.ConvexHullPoly

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Half-plane clipping of convex polygons, monotonicity of polygon area and perimeter under
convex containment, Oler's theorem for arbitrary convex polygons (`convex_oler_poly`,
Theorem 2.2 / `known:convex`), and explicit instantiations for `stdTri ℓ`, `stdRhom ℓ`,
and `stdHex ℓ`, supporting Section 2 of G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Polygon rotation invariance, uniqueness, and diameter-vs-perimeter -/

private lemma ico_zero_eq_range (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext k; simp

/-- Cyclic rotation preserves `polySignedArea`. -/
lemma polySignedArea_rotate (P : List Pt) (k : ℕ) :
    polySignedArea (rotateList P k) = polySignedArea P := by
  by_cases hm0 : P.length = 0
  · have hlen : (rotateList P k).length = 0 := by rw [rotateList_length, hm0]
    unfold polySignedArea
    have h1 : ∀ f : Fin (rotateList P k).length → ℝ, ∑ i, f i = 0 := fun f =>
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    have h2 : ∀ f : Fin P.length → ℝ, ∑ i, f i = 0 := fun f =>
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    rw [h1, h2]
  · set m := P.length
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hlen : (rotateList P k).length = m := rotateList_length P k
    let r := k % m
    have hkm : r < m := Nat.mod_lt _ hm
    unfold polySignedArea; congr 1
    let e : Fin (rotateList P k).length ≃ Fin m := {
      toFun := fun i => ⟨(i.val + k) % m, Nat.mod_lt _ hm⟩
      invFun := fun j => ⟨(j.val + m - r) % m, by rw [hlen]; exact Nat.mod_lt _ hm⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        have hi : i.val < m := by have := i.isLt; omega
        have h1 : (i.val + k) % m = (i.val + r) % m := by
          dsimp only [r]; rw [Nat.add_mod, Nat.add_mod i.val (k % m), Nat.mod_mod]
        rw [h1]
        by_cases h : i.val + r < m
        · rw [Nat.mod_eq_of_lt h, show i.val + r + m - r = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hmod : (i.val + r) % m = i.val + r - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show i.val + r - m + m - r = i.val by omega, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        apply Fin.ext; dsimp only
        have hj : j.val < m := j.isLt
        have h1 : ((j.val + m - r) % m + k) % m = (j.val + m - r + r) % m := by
          have hmr : r % m = k % m := Nat.mod_mod k m
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (j.val + m - r) r, hmr]
        rw [h1, show j.val + m - r + r = j.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    }
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have h1 : (rotateList P k)[i] = P[e i] := rotateList_getElem P k i.val i.isLt
    have h2 : (rotateList P k)[nextFin i] = P[nextFin (e i)] := by
      simp only [Fin.getElem_fin]
      rw [rotateList_getElem]
      apply list_get_eq
      change ((i.val + 1) % (rotateList P k).length + k) % m = ((i.val + k) % m + 1) % m
      rw [congrArg ((i.val + 1) % ·) hlen]
      have hA : ((i.val + 1) % m + k) % m = (i.val + 1 + k) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hB : ((i.val + k) % m + 1) % m = (i.val + k + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hA, hB, show i.val + 1 + k = i.val + k + 1 by omega]
    rw [h1, h2]

/-- Cyclic rotation preserves `polyPerim`. -/
lemma polyPerim_rotate (P : List Pt) (k : ℕ) :
    polyPerim (rotateList P k) = polyPerim P := by
  by_cases hm0 : P.length = 0
  · have hlen : (rotateList P k).length = 0 := by rw [rotateList_length, hm0]
    unfold polyPerim
    have h1 : ∀ f : Fin (rotateList P k).length → ℝ, ∑ i, f i = 0 := fun f =>
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    have h2 : ∀ f : Fin P.length → ℝ, ∑ i, f i = 0 := fun f =>
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    rw [h1, h2]
  · set m := P.length
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hlen : (rotateList P k).length = m := rotateList_length P k
    let r := k % m
    have hkm : r < m := Nat.mod_lt _ hm
    unfold polyPerim
    let e : Fin (rotateList P k).length ≃ Fin m := {
      toFun := fun i => ⟨(i.val + k) % m, Nat.mod_lt _ hm⟩
      invFun := fun j => ⟨(j.val + m - r) % m, by rw [hlen]; exact Nat.mod_lt _ hm⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        have hi : i.val < m := by have := i.isLt; omega
        have h1 : (i.val + k) % m = (i.val + r) % m := by
          dsimp only [r]; rw [Nat.add_mod, Nat.add_mod i.val (k % m), Nat.mod_mod]
        rw [h1]
        by_cases h : i.val + r < m
        · rw [Nat.mod_eq_of_lt h, show i.val + r + m - r = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hmod : (i.val + r) % m = i.val + r - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show i.val + r - m + m - r = i.val by omega, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        apply Fin.ext; dsimp only
        have hj : j.val < m := j.isLt
        have h1 : ((j.val + m - r) % m + k) % m = (j.val + m - r + r) % m := by
          have hmr : r % m = k % m := Nat.mod_mod k m
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (j.val + m - r) r, hmr]
        rw [h1, show j.val + m - r + r = j.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    }
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have h1 : (rotateList P k)[i] = P[e i] := rotateList_getElem P k i.val i.isLt
    have h2 : (rotateList P k)[nextFin i] = P[nextFin (e i)] := by
      simp only [Fin.getElem_fin]
      rw [rotateList_getElem]
      apply list_get_eq
      change ((i.val + 1) % (rotateList P k).length + k) % m = ((i.val + k) % m + 1) % m
      rw [congrArg ((i.val + 1) % ·) hlen]
      have hA : ((i.val + 1) % m + k) % m = (i.val + 1 + k) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hB : ((i.val + k) % m + 1) % m = (i.val + k + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hA, hB, show i.val + 1 + k = i.val + k + 1 by omega]
    rw [h1, h2]

/-- Cyclic rotation preserves `toFinset`. -/
lemma rotateList_toFinset (P : List Pt) (k : ℕ) : (rotateList P k).toFinset = P.toFinset := by
  by_cases hm0 : P.length = 0
  · have h1 : P = [] := List.eq_nil_of_length_eq_zero hm0
    have h2 : rotateList P k = [] := List.eq_nil_of_length_eq_zero (by rw [rotateList_length, hm0])
    rw [h2, h1]
  · set m := P.length
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hlen : (rotateList P k).length = m := rotateList_length P k
    ext x; simp only [List.mem_toFinset]
    constructor
    · intro hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [rotateList_getElem]; exact List.getElem_mem _
    · intro hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      let r := k % m
      have hkm : r < m := Nat.mod_lt _ hm
      set t := (j + m - r) % m
      have ht : t < (rotateList P k).length := by rw [hlen]; exact Nat.mod_lt _ hm
      have hget : (rotateList P k)[t]'ht = P[j]'hj := by
        rw [rotateList_getElem]; congr 1
        have h1 : (t + k) % m = (j + m - r + r) % m :=
          Nat.ModEq.trans (Nat.ModEq.add_right k (Nat.mod_modEq (j + m - r) m))
            (Nat.ModEq.add_left (j + m - r) (Nat.mod_modEq k m).symm)
        rw [h1, show j + m - r + r = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [← hget]; exact List.getElem_mem ht

/-- Every vertex of a `ConvexPoly P` is uniquely minimized on `convexHull P` by the sum of
its two incident edge functionals, hence belongs to `Q.toFinset` for any `ConvexPoly Q` with
the same convex hull. -/
lemma ConvexPoly.toFinset_eq_of_same_hull {P Q : List Pt} (hP : ConvexPoly P) (hQ : ConvexPoly Q)
    (hhull : convexHull ℝ (P.toFinset : Set Pt) = convexHull ℝ (Q.toFinset : Set Pt)) :
    P.toFinset = Q.toFinset := by
  have hsub : ∀ {A B : List Pt}, ConvexPoly A → ConvexPoly B →
      convexHull ℝ (A.toFinset : Set Pt) = convexHull ℝ (B.toFinset : Set Pt) →
      A.toFinset ⊆ B.toFinset := by
    intro A B hA hB heq v hv
    by_contra hvB
    rw [List.mem_toFinset] at hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hm := hA.len_ge
    let idx : Fin A.length := ⟨i, hi⟩
    have hnp : nextFin (prevFin idx) = idx := by
      apply Fin.ext; dsimp only [nextFin, prevFin, idx]
      by_cases h0 : i = 0
      · rw [h0, show 0 + A.length - 1 = A.length - 1 by omega,
            Nat.mod_eq_of_lt (show A.length - 1 < A.length by omega),
            show A.length - 1 + 1 = A.length by omega, Nat.mod_self]
      · rw [show i + A.length - 1 = (i - 1) + A.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i - 1 < A.length by omega),
            show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
    have hcr_pos : 0 < cross2 A[prevFin idx] A[idx] A[nextFin idx] := by
      have h1 := hA.strict_left (prevFin idx) (nextFin idx)
        (by
          intro h; have hv' := congrArg Fin.val h; dsimp only [nextFin, prevFin, idx] at hv'
          by_cases h0 : i = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv'; omega
          · by_cases hl : i + 1 < A.length
            · rw [Nat.mod_eq_of_lt hl, show i + A.length - 1 = (i - 1) + A.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv'; omega
            · rw [show i + 1 = A.length by omega, Nat.mod_self,
                  show i + A.length - 1 = (i - 1) + A.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv'; omega)
        (by
          rw [hnp]; intro h; have hv' := congrArg Fin.val h; dsimp only [nextFin, idx] at hv'
          by_cases hl : i + 1 < A.length
          · rw [Nat.mod_eq_of_lt hl] at hv'; omega
          · rw [show i + 1 = A.length by omega, Nat.mod_self] at hv'; omega)
      simpa only [hnp] using h1
    -- Linear functional `f(x) = cross2 A[prev] A[i] x + cross2 A[i] A[next] x` is strictly positive
    -- on `convexHull A \ {A[i]}` and vanishes at `A[i]`!
    let f : Pt → ℝ := fun x => cross2 A[prevFin idx] A[idx] x + cross2 A[idx] A[nextFin idx] x
    have hf_pos : ∀ x ∈ B.toFinset, 0 < f x := by
      intro x hx
      have hx_ne : x ≠ A[idx] := fun h => hvB (h ▸ hx)
      have hxA : x ∈ convexHull ℝ (A.toFinset : Set Pt) := by
        rw [heq]; exact subset_convexHull ℝ _ hx
      have h1 : 0 ≤ cross2 A[prevFin idx] A[idx] x := by
        have h := (hA.mem_convexHull_iff x).mp hxA (prevFin idx)
        simpa only [hnp] using h
      have h2 : 0 ≤ cross2 A[idx] A[nextFin idx] x := (hA.mem_convexHull_iff x).mp hxA idx
      by_contra hle; push Not at hle
      have hc1 : cross2 A[prevFin idx] A[idx] x = 0 := by dsimp only [f] at hle; linarith
      have hc2 : cross2 A[idx] A[nextFin idx] x = 0 := by dsimp only [f] at hle; linarith
      apply hx_ne; apply pt_ext
      · have hid : cross2 A[prevFin idx] A[idx] A[nextFin idx] * (x 0 - A[idx] 0) =
            (A[nextFin idx] 0 - A[idx] 0) * cross2 A[prevFin idx] A[idx] x -
            (A[idx] 0 - A[prevFin idx] 0) * cross2 A[idx] A[nextFin idx] x := by unfold cross2; ring
        rw [hc1, hc2, mul_zero, mul_zero, sub_self] at hid
        have h0 := (mul_eq_zero.mp hid).resolve_left (ne_of_gt hcr_pos)
        linarith
      · have hid : cross2 A[prevFin idx] A[idx] A[nextFin idx] * (x 1 - A[idx] 1) =
            (A[nextFin idx] 1 - A[idx] 1) * cross2 A[prevFin idx] A[idx] x -
            (A[idx] 1 - A[prevFin idx] 1) * cross2 A[idx] A[nextFin idx] x := by unfold cross2; ring
        rw [hc1, hc2, mul_zero, mul_zero, sub_self] at hid
        have h0 := (mul_eq_zero.mp hid).resolve_left (ne_of_gt hcr_pos)
        linarith
    have hconv_pos : Convex ℝ {q : Pt | 0 < f q} := by
      rintro u hu v hv α β hα hβ hαβ
      change 0 < f u at hu
      change 0 < f v at hv
      change 0 < f (α • u + β • v)
      have hlin : f (α • u + β • v) = α * f u + β * f v := by
        dsimp only [f]; unfold cross2
        change ((A[idx] 0 - A[prevFin idx] 0) * ((α * u 1 + β * v 1) - A[prevFin idx] 1) -
            (A[idx] 1 - A[prevFin idx] 1) * ((α * u 0 + β * v 0) - A[prevFin idx] 0)) +
          ((A[nextFin idx] 0 - A[idx] 0) * ((α * u 1 + β * v 1) - A[idx] 1) -
            (A[nextFin idx] 1 - A[idx] 1) * ((α * u 0 + β * v 0) - A[idx] 0)) = _
        linear_combination (((A[idx] 0 - A[prevFin idx] 0) * A[prevFin idx] 1 -
            (A[idx] 1 - A[prevFin idx] 1) * A[prevFin idx] 0) +
          ((A[nextFin idx] 0 - A[idx] 0) * A[idx] 1 -
            (A[nextFin idx] 1 - A[idx] 1) * A[idx] 0)) * hαβ
      rw [hlin]
      by_cases hα0 : α = 0
      · subst hα0; rw [zero_add] at hαβ; subst hαβ; linarith
      · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        nlinarith only [hαp, hβ, hu, hv]
    have hAi_in : A[idx] ∈ convexHull ℝ (B.toFinset : Set Pt) := by
      rw [← heq]; exact subset_convexHull ℝ _ (List.mem_toFinset.mpr (List.getElem_mem hi))
    have hgt : 0 < f A[idx] := convexHull_min (fun x hx => hf_pos x hx) hconv_pos hAi_in
    have hf0 : f A[idx] = 0 := by dsimp only [f]; unfold cross2; ring
    linarith
  exact Finset.Subset.antisymm (hsub hP hQ hhull) (hsub hQ hP hhull.symm)

/-- Two `ConvexPoly`s with the same convex hull are cyclic rotations of each other, hence have
identical signed area and perimeter! -/
lemma ConvexPoly.eq_area_perim_of_same_hull {P Q : List Pt} (hP : ConvexPoly P) (hQ : ConvexPoly Q)
    (hhull : convexHull ℝ (P.toFinset : Set Pt) = convexHull ℝ (Q.toFinset : Set Pt)) :
    polySignedArea P = polySignedArea Q ∧ polyPerim P = polyPerim Q := by
  have hV : P.toFinset = Q.toFinset := hP.toFinset_eq_of_same_hull hQ hhull
  have hlen : P.length = Q.length := by
    have h1 : P.toFinset.card = P.length := List.toFinset_card_of_nodup hP.nodup
    have h2 : Q.toFinset.card = Q.length := List.toFinset_card_of_nodup hQ.nodup
    rw [← h1, hV, h2]
  have hm := hP.len_ge
  have hP0_in_Q : P[0]'(by omega) ∈ Q :=
    List.mem_toFinset.mp (hV ▸ List.mem_toFinset.mpr (List.getElem_mem _))
  obtain ⟨k, hk, hQk⟩ := List.getElem_of_mem hP0_in_Q
  let R := rotateList Q k
  have hR : ConvexPoly R := hQ.rotate k
  have hRlen : R.length = P.length := by rw [rotateList_length, hlen]
  have hRto : R.toFinset = P.toFinset := (rotateList_toFinset Q k).trans hV.symm
  have hR0 : R[0]'(by omega) = P[0]'(by omega) := by
    rw [rotateList_getElem]; simpa only [zero_add, Nat.mod_eq_of_lt hk] using hQk
  -- Prove by induction on `i < P.length` that `R[i] = P[i]`!
  have hR_eq : ∀ i : ℕ, (hi : i < P.length) → R[i]'(by omega) = P[i]'hi := by
    intro i
    induction i with
    | zero => intro _; exact hR0
    | succ i ih =>
      intro hi
      have hprev : R[i]'(by omega) = P[i]'(by omega) := ih (by omega)
      by_contra hne
      have hRi1_in_P : R[i + 1]'(by omega) ∈ P :=
        List.mem_toFinset.mp (hRto ▸ List.mem_toFinset.mpr (List.getElem_mem _))
      obtain ⟨j, hj, hPj⟩ := List.getElem_of_mem hRi1_in_P
      have hPi1_in_R : P[i + 1]'hi ∈ R :=
        List.mem_toFinset.mp (hRto.symm ▸ List.mem_toFinset.mpr (List.getElem_mem _))
      obtain ⟨l, hl, hRl⟩ := List.getElem_of_mem hPi1_in_R
      have hnP : (nextFin ⟨i, by omega⟩ : Fin P.length).val = i + 1 := by
        dsimp only [nextFin]; exact Nat.mod_eq_of_lt hi
      have hnR : (nextFin ⟨i, by omega⟩ : Fin R.length).val = i + 1 := by
        dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
      have hj_ne_i : (⟨j, hj⟩ : Fin P.length) ≠ ⟨i, by omega⟩ := fun h => by
        have hji : j = i := congrArg Fin.val h
        have h1 : R[i + 1]'(by omega) = R[i]'(by omega) := by rw [← hPj, hprev]; exact list_get_eq hji
        have hinj : (⟨i + 1, by omega⟩ : Fin R.length) = ⟨i, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hR.nodup) h1
        have := congrArg Fin.val hinj; dsimp only at this; omega
      have hj_ne_n : (⟨j, hj⟩ : Fin P.length) ≠ nextFin ⟨i, by omega⟩ := fun h => by
        have hji : j = i + 1 := by have := congrArg Fin.val h; dsimp only at this; rw [hnP] at this; exact this
        exact hne (by rw [← hPj]; exact list_get_eq hji)
      have hl_ne_i : (⟨l, hl⟩ : Fin R.length) ≠ ⟨i, by omega⟩ := fun h => by
        have hli : l = i := congrArg Fin.val h
        have h1 : P[i + 1]'hi = P[i]'(by omega) := by rw [← hRl, ← hprev]; exact list_get_eq hli
        have hinj : (⟨i + 1, hi⟩ : Fin P.length) = ⟨i, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hP.nodup) h1
        have := congrArg Fin.val hinj; dsimp only at this; omega
      have hl_ne_n : (⟨l, hl⟩ : Fin R.length) ≠ nextFin ⟨i, by omega⟩ := fun h => by
        have hli : l = i + 1 := by have := congrArg Fin.val h; dsimp only at this; rw [hnR] at this; exact this
        exact hne (by rw [← hRl]; exact list_get_eq hli.symm)
      have hc1 : 0 < cross2 (P[i]'(by omega)) (P[i + 1]'hi) (R[i + 1]'(by omega)) := by
        have h := hP.strict_left ⟨i, by omega⟩ ⟨j, hj⟩ hj_ne_i hj_ne_n
        rw [show P[nextFin (⟨i, by omega⟩ : Fin P.length)] = P[i + 1]'hi from list_get_eq hnP] at h
        change 0 < cross2 (P[i]'(by omega)) (P[i + 1]'hi) (P[j]'hj) at h
        rwa [hPj] at h
      have hc2 : 0 < cross2 (R[i]'(by omega)) (R[i + 1]'(by omega)) (P[i + 1]'hi) := by
        have h := hR.strict_left ⟨i, by omega⟩ ⟨l, hl⟩ hl_ne_i hl_ne_n
        rw [show R[nextFin (⟨i, by omega⟩ : Fin R.length)] = R[i + 1]'(by omega) from list_get_eq hnR] at h
        change 0 < cross2 (R[i]'(by omega)) (R[i + 1]'(by omega)) (R[l]'hl) at h
        rwa [hRl] at h
      rw [hprev] at hc2
      have hsym : cross2 (P[i]'(by omega)) (R[i + 1]'(by omega)) (P[i + 1]'hi) =
          -cross2 (P[i]'(by omega)) (P[i + 1]'hi) (R[i + 1]'(by omega)) := by unfold cross2; ring
      linarith
  have hPR : R = P := List.ext_getElem hRlen fun i hi _ => hR_eq i (by omega)
  exact ⟨by rw [← hPR, polySignedArea_rotate], by rw [← hPR, polyPerim_rotate]⟩

/-- Any two points in the convex hull of a `ConvexPoly P` have distance at most `polyPerim P / 2`. -/
lemma ConvexPoly.dist_le_half_perim {P : List Pt} (hP : ConvexPoly P)
    {x y : Pt} (hx : x ∈ convexHull ℝ (P.toFinset : Set Pt))
    (hy : y ∈ convexHull ℝ (P.toFinset : Set Pt)) :
    2 * dist x y ≤ polyPerim P := by
  have hm := hP.len_ge
  -- Clean non-dependent helper:
  let edgeD : ℕ → ℝ := fun t => if h : t < P.length then dist (P[t]'h) (P[nextFin ⟨t, h⟩]) else 0
  have hper_range : polyPerim P = ∑ t ∈ Finset.range P.length, edgeD t := by
    unfold polyPerim
    rw [← Fin.sum_univ_eq_sum_range edgeD P.length]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [edgeD]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; rfl
  have harc : ∀ (a b : ℕ), (hab : a ≤ b) → (hb : b < P.length) →
      dist (P[a]'(by omega)) (P[b]'hb) ≤ ∑ t ∈ Finset.Ico a b, edgeD t := by
    intro a b hab
    induction b with
    | zero =>
      intro hb; have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      intro hb
      by_cases hle : a ≤ b
      · have h1 := ih hle (by omega)
        have htri := dist_triangle (P[a]'(by omega)) (P[b]'(by omega)) (P[b + 1]'hb)
        have hico : ∑ t ∈ Finset.Ico a (b + 1), edgeD t =
            (∑ t ∈ Finset.Ico a b, edgeD t) + edgeD b := by
          rw [Finset.sum_Ico_succ_top hle]
        have hed : edgeD b = dist (P[b]'(by omega)) (P[b + 1]'hb) := by
          dsimp only [edgeD]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          have hn : (nextFin ⟨b, by omega⟩ : Fin P.length).val = b + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt hb
          rw [show P[nextFin (⟨b, by omega⟩ : Fin P.length)] = P[b + 1]'hb from list_get_eq hn]
        linarith
      · have heq : a = b + 1 := by omega
        subst heq; simp
  have hv_dist : ∀ (i j : Fin P.length), 2 * dist P[i] P[j] ≤ polyPerim P := by
    intro i j
    wlog hij : i.val ≤ j.val generalizing i j
    · rw [dist_comm]; exact this j i (by omega)
    -- Arc 1: `i → ... → j` (sum over `Ico i j`)
    have h1 : dist P[i] P[j] ≤ ∑ t ∈ Finset.Ico i.val j.val, edgeD t := harc i.val j.val hij j.isLt
    -- Arc 2: `j → ... → m-1 → 0 → ... → i` (sum over `Ico j (m-1)` + edge `m-1` + `Ico 0 i`)
    have h2a : dist P[j] (P[P.length - 1]'(by omega)) ≤ ∑ t ∈ Finset.Ico j.val (P.length - 1), edgeD t :=
      harc j.val (P.length - 1) (by have := j.isLt; omega) (by omega)
    have h2b : dist (P[0]'(by omega)) P[i] ≤ ∑ t ∈ Finset.Ico 0 i.val, edgeD t :=
      harc 0 i.val (Nat.zero_le _) i.isLt
    have h2c : edgeD (P.length - 1) = dist (P[P.length - 1]'(by omega)) (P[0]'(by omega)) := by
      dsimp only [edgeD]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      have hn : (nextFin ⟨P.length - 1, by omega⟩ : Fin P.length).val = 0 := by
        dsimp only [nextFin]; rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
      rw [show P[nextFin (⟨P.length - 1, by omega⟩ : Fin P.length)] = P[0]'(by omega) from list_get_eq hn]
    have htri2 : dist P[j] P[i] ≤ dist P[j] (P[P.length - 1]'(by omega)) +
        dist (P[P.length - 1]'(by omega)) (P[0]'(by omega)) + dist (P[0]'(by omega)) P[i] := by
      linarith [dist_triangle P[j] (P[P.length - 1]'(by omega)) (P[0]'(by omega)),
                dist_triangle P[j] (P[0]'(by omega)) P[i]]
    -- Split `range m = Ico 0 i ∪ Ico i j ∪ Ico j (m-1) ∪ {m-1}`:
    have hsplit : ∑ t ∈ Finset.range P.length, edgeD t =
        (∑ t ∈ Finset.Ico 0 i.val, edgeD t) + (∑ t ∈ Finset.Ico i.val j.val, edgeD t) +
        (∑ t ∈ Finset.Ico j.val (P.length - 1), edgeD t) + edgeD (P.length - 1) := by
      rw [← ico_zero_eq_range]
      have hA := Finset.sum_Ico_consecutive edgeD (Nat.zero_le i.val) hij
      have hB := Finset.sum_Ico_consecutive edgeD (Nat.zero_le j.val) (show j.val ≤ P.length - 1 by have := j.isLt; omega)
      have hC := Finset.sum_Ico_succ_top (f := edgeD) (Nat.zero_le (P.length - 1))
      rw [show P.length - 1 + 1 = P.length by omega] at hC
      linarith
    rw [dist_comm P[j] P[i]] at htri2
    rw [hper_range, hsplit]; linarith
  -- Lift from vertex pairs to all `x, y ∈ convexHull P` using convexity of `closedBall`!
  have hvy : ∀ i : Fin P.length, dist P[i] y ≤ polyPerim P / 2 := by
    intro i
    have hsub : convexHull ℝ (P.toFinset : Set Pt) ⊆ Metric.closedBall P[i] (polyPerim P / 2) := by
      apply convexHull_min _ (convex_closedBall P[i] (polyPerim P / 2))
      intro v hv
      rw [Finset.mem_coe, List.mem_toFinset] at hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      rw [Metric.mem_closedBall, dist_comm]
      have hdj := hv_dist i ⟨j, hj⟩
      change 2 * dist P[i] (P[j]'hj) ≤ polyPerim P at hdj
      linarith
    have h := hsub hy
    rw [Metric.mem_closedBall, dist_comm] at h; exact h
  have hxy : dist x y ≤ polyPerim P / 2 := by
    have hsub : convexHull ℝ (P.toFinset : Set Pt) ⊆ Metric.closedBall y (polyPerim P / 2) := by
      apply convexHull_min _ (convex_closedBall y (polyPerim P / 2))
      intro v hv
      rw [Finset.mem_coe, List.mem_toFinset] at hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      rw [Metric.mem_closedBall]; exact hvy ⟨i, hi⟩
    have h := hsub hx
    rw [Metric.mem_closedBall] at h; exact h
  linarith

/-! ### Half-plane clipping of a `ConvexPoly` -/

private lemma cross2_conv_first (a b p q : Pt) (t : ℝ) :
    cross2 (((1 : ℝ) - t) • a + t • b) p q =
      ((1 : ℝ) - t) * cross2 a p q + t * cross2 b p q := by
  unfold cross2
  change (p 0 - (((1 : ℝ) - t) * a 0 + t * b 0)) * (q 1 - (((1 : ℝ) - t) * a 1 + t * b 1)) -
    (p 1 - (((1 : ℝ) - t) * a 1 + t * b 1)) * (q 0 - (((1 : ℝ) - t) * a 0 + t * b 0)) = _
  ring

private lemma cross2_conv_third (p q a b : Pt) (t : ℝ) :
    cross2 p q (((1 : ℝ) - t) • a + t • b) =
      ((1 : ℝ) - t) * cross2 p q a + t * cross2 p q b := by
  unfold cross2
  change (q 0 - p 0) * ((((1 : ℝ) - t) * a 1 + t * b 1) - p 1) -
    (q 1 - p 1) * ((((1 : ℝ) - t) * a 0 + t * b 0) - p 0) = _
  ring

private noncomputable def clippedList (R : List Pt) (A B u v : Pt) (s : ℕ) (h0 : 0 < R.length)
    (hs : s < R.length) : List Pt :=
  (if (0 : ℝ) < cross2 A B (R[0]'h0) then [v] else []) ++
  R.take (s + 1) ++
  (if (0 : ℝ) < cross2 A B (R[s]'hs) then [u] else [])

set_option maxHeartbeats 800000 in
/-- Part 1 of rotated half-plane clipping: `ConvexPoly P'` and `convexHull P' = convexHull R ∩ H`. -/
private lemma clip_rot_hull_cvx {R : List Pt} (hR : ConvexPoly R) {A B u v : Pt} {s : ℕ}
    {t₁ t₂ : ℝ} (hs_lt : s < R.length - 1)
    (hR0_nn : (0 : ℝ) ≤ cross2 A B (R[0]'(by have := hR.len_ge; omega)))
    (hs_nn : (0 : ℝ) ≤ cross2 A B (R[s]'(by have := hR.len_ge; omega)))
    (hall_le_s : ∀ (i : ℕ) (hi : i < R.length), i ≤ s → (0 : ℝ) ≤ cross2 A B (R[i]'hi))
    (hmid_pos : ∀ (i : ℕ) (hi : i < R.length), 0 < i → i < s → (0 : ℝ) < cross2 A B (R[i]'hi))
    (hu_eq : u = ((1 : ℝ) - t₁) • (R[s]'(by have := hR.len_ge; omega)) + t₁ • (R[s + 1]'(by have := hR.len_ge; omega)))
    (hv_eq : v = ((1 : ℝ) - t₂) • (R[R.length - 1]'(by have := hR.len_ge; omega)) + t₂ • (R[0]'(by have := hR.len_ge; omega)))
    (ht1_0 : (0 : ℝ) ≤ t₁) (ht1_1 : t₁ < 1) (ht2_0 : (0 : ℝ) < t₂) (ht2_1 : t₂ ≤ 1)
    (hu_h : cross2 A B u = 0) (hv_h : cross2 A B v = 0)
    (hv_eq_R0 : cross2 A B (R[0]'(by have := hR.len_ge; omega)) = 0 → v = R[0]'(by have := hR.len_ge; omega))
    (hu_eq_Rs : cross2 A B (R[s]'(by have := hR.len_ge; omega)) = 0 → u = R[s]'(by have := hR.len_ge; omega))
    (ht1_pos_of : (0 : ℝ) < cross2 A B (R[s]'(by have := hR.len_ge; omega)) → (0 : ℝ) < t₁)
    (ht2_lt_of : (0 : ℝ) < cross2 A B (R[0]'(by have := hR.len_ge; omega)) → t₂ < 1)
    (huv_pos_of : ∀ q : Pt, (0 : ℝ) < cross2 A B q → (0 : ℝ) < cross2 u v q)
    (huv_nn_of : ∀ q : Pt, (0 : ℝ) ≤ cross2 A B q → (0 : ℝ) ≤ cross2 u v q)
    (hP'len_ge3 : 3 ≤ (clippedList R A B u v s (by have := hR.len_ge; omega) (by have := hR.len_ge; omega)).length) :
    let P' := clippedList R A B u v s (by have := hR.len_ge; omega) (by have := hR.len_ge; omega)
    ConvexPoly P' ∧
      convexHull ℝ (P'.toFinset : Set Pt) =
        convexHull ℝ (R.toFinset : Set Pt) ∩ {x : Pt | 0 ≤ cross2 A B x} := by
  have hm := hR.len_ge
  have hccw : ∀ (a b c : ℕ) (ha : a < R.length) (hb : b < R.length) (hc : c < R.length),
      a < b → b < c → (0 : ℝ) < cross2 (R[a]'ha) (R[b]'hb) (R[c]'hc) :=
    fun a b c ha hb hc hab hbc => hR.ccw_triples ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
  let head_v : List Pt := if (0 : ℝ) < cross2 A B (R[0]'(by omega)) then [v] else []
  let tail_u : List Pt := if (0 : ℝ) < cross2 A B (R[s]'(by omega)) then [u] else []
  let P' : List Pt := head_v ++ R.take (s + 1) ++ tail_u
  change ConvexPoly P' ∧ _
  have hP'ge3 : 3 ≤ P'.length := hP'len_ge3
  have hhv_len : head_v.length = if (0 : ℝ) < cross2 A B (R[0]'(by omega)) then 1 else 0 := by
    dsimp only [head_v]; split_ifs <;> rfl
  have htu_len : tail_u.length = if (0 : ℝ) < cross2 A B (R[s]'(by omega)) then 1 else 0 := by
    dsimp only [tail_u]; split_ifs <;> rfl
  have htake_len : (R.take (s + 1)).length = s + 1 := by rw [List.length_take]; omega
  have hP'len : P'.length = head_v.length + (s + 1) + tail_u.length := by
    dsimp only [P']; rw [List.length_append, List.length_append, htake_len]
  have hP'0 : P'[0]'(by omega) = v := by
    dsimp only [P', head_v]
    by_cases h0 : (0 : ℝ) < cross2 A B (R[0]'(by omega))
    · simp only [h0, ↓reduceIte, List.cons_append, List.nil_append, List.getElem_cons_zero]
    · simp only [h0, ↓reduceIte, List.nil_append]
      rw [List.getElem_append_left (by omega), List.getElem_take]
      exact (hv_eq_R0 (by linarith)).symm
  have hP'last : P'[P'.length - 1]'(by omega) = u := by
    by_cases hs' : (0 : ℝ) < cross2 A B (R[s]'(by omega))
    · have htu1 : tail_u.length = 1 := by rw [htu_len]; simp only [hs', ↓reduceIte]
      have h1 : (head_v ++ R.take (s + 1)).length = P'.length - 1 := by
        rw [List.length_append, htake_len, hP'len, htu1]; omega
      have h2 : P'[P'.length - 1]'(by omega) = tail_u[P'.length - 1 - (head_v ++ R.take (s + 1)).length]'(by omega) :=
        List.getElem_append_right (by omega)
      rw [h2]; simp only [h1, Nat.sub_self, tail_u, hs', ↓reduceIte, List.getElem_cons_zero]
    · have htu0 : tail_u.length = 0 := by rw [htu_len]; simp only [hs', ↓reduceIte]
      have h1 : P'.length - 1 = head_v.length + s := by omega
      have hlt : P'.length - 1 < (head_v ++ R.take (s + 1)).length := by
        rw [hP'len, List.length_append, htake_len]; omega
      have h2 : P'[P'.length - 1]'(by omega) = (head_v ++ R.take (s + 1))[P'.length - 1]'hlt :=
        List.getElem_append_left hlt
      rw [h2, List.getElem_append_right (by omega), List.getElem_take]
      rw [show R[P'.length - 1 - head_v.length]'(by omega) = R[s]'(by omega) from list_get_eq (by omega)]
      exact (hu_eq_Rs (by linarith)).symm
  have hP'mid : ∀ (k : ℕ) (hk : k < P'.length)
      (hlo : head_v.length ≤ k) (hhi : k < head_v.length + (s + 1)),
      P'[k]'hk = R[k - head_v.length]'(by omega) := by
    intro k hk hlo hhi
    have hlt : k < (head_v ++ R.take (s + 1)).length := by rw [List.length_append, htake_len]; omega
    have h2 : P'[k]'hk = (head_v ++ R.take (s + 1))[k]'hlt := List.getElem_append_left hlt
    rw [h2, List.getElem_append_right hlo, List.getElem_take]
  have hP'ccw : ∀ (a b c : Fin P'.length), a.val < b.val → b.val < c.val → (0 : ℝ) < cross2 P'[a] P'[b] P'[c] := by
    intro a b c hab hbc
    have htu_le1 : tail_u.length ≤ 1 := by rw [htu_len]; split_ifs <;> omega
    have hhv_le1 : head_v.length ≤ 1 := by rw [hhv_len]; split_ifs <;> omega
    have hc_lt : c.val < P'.length := c.isLt
    have hb_lo : head_v.length ≤ b.val := by omega
    have hb_hi : b.val < head_v.length + (s + 1) := by omega
    have hPb : P'[b] = R[b.val - head_v.length]'(by omega) := hP'mid b.val b.isLt hb_lo hb_hi
    have hhb_pos : (0 : ℝ) < cross2 A B P'[b] := by
      rw [hPb]
      set ib := b.val - head_v.length
      by_cases hi0 : ib = 0
      · have hhv1 : head_v.length = 1 := by omega
        have h0p : (0 : ℝ) < cross2 A B (R[0]'(by omega)) := by
          by_cases hc : (0 : ℝ) < cross2 A B (R[0]'(by omega))
          · exact hc
          · exfalso; rw [hhv_len] at hhv1; simp only [hc, ↓reduceIte] at hhv1; omega
        rw [show R[ib]'(by omega) = R[0]'(by omega) from list_get_eq hi0]; exact h0p
      · by_cases his : ib = s
        · have htu1 : tail_u.length = 1 := by omega
          have hsp : (0 : ℝ) < cross2 A B (R[s]'(by omega)) := by
            by_cases hc : (0 : ℝ) < cross2 A B (R[s]'(by omega))
            · exact hc
            · exfalso; rw [htu_len] at htu1; simp only [hc, ↓reduceIte] at htu1; omega
          rw [show R[ib]'(by omega) = R[s]'(by omega) from list_get_eq his]; exact hsp
        · exact hmid_pos ib (by omega) (by omega) (by omega)
    by_cases ha_v : a.val < head_v.length
    · have ha0 : a.val = 0 := by omega
      have hPa : P'[a] = v := (list_get_eq ha0).trans hP'0
      have ht2_lt : t₂ < 1 := ht2_lt_of (by
        by_cases hc : (0 : ℝ) < cross2 A B (R[0]'(by omega))
        · exact hc
        · exfalso; rw [hhv_len] at ha_v; simp only [hc, ↓reduceIte] at ha_v; omega)
      by_cases hc_u : head_v.length + (s + 1) ≤ c.val
      · have hcl : c.val = P'.length - 1 := by omega
        have hPc : P'[c] = u := (list_get_eq hcl).trans hP'last
        rw [hPa, hPc]
        have hcyc : cross2 v P'[b] u = cross2 u v P'[b] := by unfold cross2; ring
        rw [hcyc]; exact huv_pos_of P'[b] hhb_pos
      · have hPc : P'[c] = R[c.val - head_v.length]'(by omega) := hP'mid c.val c.isLt (by omega) (by omega)
        rw [hPa, hPb, hPc]
        have hlin : cross2 v (R[b.val - head_v.length]'(by omega)) (R[c.val - head_v.length]'(by omega)) =
            ((1 : ℝ) - t₂) * cross2 (R[R.length - 1]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[c.val - head_v.length]'(by omega)) +
            t₂ * cross2 (R[0]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[c.val - head_v.length]'(by omega)) := by
          have h1 := congrArg (fun w => cross2 w (R[b.val - head_v.length]'(by omega)) (R[c.val - head_v.length]'(by omega))) hv_eq
          exact h1.trans (cross2_conv_first _ _ _ _ t₂)
        have h1 : (0 : ℝ) < cross2 (R[R.length - 1]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[c.val - head_v.length]'(by omega)) := by
          have h' := hccw (b.val - head_v.length) (c.val - head_v.length) (R.length - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hcyc : cross2 (R[R.length - 1]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[c.val - head_v.length]'(by omega)) =
              cross2 (R[b.val - head_v.length]'(by omega)) (R[c.val - head_v.length]'(by omega)) (R[R.length - 1]'(by omega)) := by unfold cross2; ring
          linarith
        have h2 : (0 : ℝ) ≤ cross2 (R[0]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[c.val - head_v.length]'(by omega)) := by
          by_cases hib0 : b.val - head_v.length = 0
          · rw [show R[b.val - head_v.length]'(by omega) = R[0]'(by omega) from list_get_eq hib0]; unfold cross2; linarith
          · exact le_of_lt (hccw 0 (b.val - head_v.length) (c.val - head_v.length) (by omega) (by omega) (by omega) (by omega) (by omega))
        rw [hlin]; nlinarith only [ht2_0, ht2_lt, h1, h2]
    · have hPa : P'[a] = R[a.val - head_v.length]'(by omega) := hP'mid a.val a.isLt (by omega) (by omega)
      by_cases hc_u : head_v.length + (s + 1) ≤ c.val
      · have hcl : c.val = P'.length - 1 := by omega
        have hPc : P'[c] = u := (list_get_eq hcl).trans hP'last
        have ht1_pos : (0 : ℝ) < t₁ := ht1_pos_of (by
          by_cases hc : (0 : ℝ) < cross2 A B (R[s]'(by omega))
          · exact hc
          · exfalso; have h1 : tail_u.length = 0 := by rw [htu_len]; simp only [hc, ↓reduceIte]
            omega)
        rw [hPa, hPb, hPc]
        have hlin : cross2 (R[a.val - head_v.length]'(by omega)) (R[b.val - head_v.length]'(by omega)) u =
            ((1 : ℝ) - t₁) * cross2 (R[a.val - head_v.length]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[s]'(by omega)) +
            t₁ * cross2 (R[a.val - head_v.length]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[s + 1]'(by omega)) := by
          have h1 := congrArg (fun w => cross2 (R[a.val - head_v.length]'(by omega)) (R[b.val - head_v.length]'(by omega)) w) hu_eq
          exact h1.trans (cross2_conv_third _ _ _ _ t₁)
        have h1 : (0 : ℝ) ≤ cross2 (R[a.val - head_v.length]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[s]'(by omega)) := by
          by_cases hibs : b.val - head_v.length = s
          · rw [show R[b.val - head_v.length]'(by omega) = R[s]'(by omega) from list_get_eq hibs]; unfold cross2; linarith
          · exact le_of_lt (hccw (a.val - head_v.length) (b.val - head_v.length) s (by omega) (by omega) (by omega) (by omega) (by omega))
        have h2 : (0 : ℝ) < cross2 (R[a.val - head_v.length]'(by omega)) (R[b.val - head_v.length]'(by omega)) (R[s + 1]'(by omega)) :=
          hccw (a.val - head_v.length) (b.val - head_v.length) (s + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hlin]; nlinarith only [ht1_pos, ht1_1, h1, h2]
      · have hPc : P'[c] = R[c.val - head_v.length]'(by omega) := hP'mid c.val c.isLt (by omega) (by omega)
        rw [hPa, hPb, hPc]
        exact hccw (a.val - head_v.length) (b.val - head_v.length) (c.val - head_v.length) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hP'_nodup : P'.Nodup := by
    have haux : ∀ (i j : Fin P'.length), i.val < j.val → P'[i] = P'[j] → False := by
      intro i j hlt heq'
      by_cases h1 : j.val + 1 < P'.length
      · have h' := hP'ccw i j ⟨j.val + 1, h1⟩ hlt (show j.val < j.val + 1 by omega)
        rw [heq'] at h'; unfold cross2 at h'; linarith
      · by_cases h2 : 0 < i.val
        · have h' := hP'ccw ⟨0, by omega⟩ i j h2 hlt
          rw [heq'] at h'; unfold cross2 at h'; linarith
        · have h' := hP'ccw i ⟨1, by omega⟩ j (show i.val < 1 by omega) (show 1 < j.val by have := j.isLt; omega)
          rw [heq'] at h'; unfold cross2 at h'; linarith
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    apply Fin.ext
    by_contra hval_ne
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact haux i j hlt heq
    · exact haux j i hgt heq.symm
  have hP'_cvx : ConvexPoly P' := ⟨hP'ge3, hP'_nodup, hP'ccw⟩
  have hH_cvx : Convex ℝ {x : Pt | 0 ≤ cross2 A B x} := by
    rintro x hx y hy α β hα hβ hαβ
    change (0 : ℝ) ≤ cross2 A B x at hx; change (0 : ℝ) ≤ cross2 A B y at hy
    change (0 : ℝ) ≤ cross2 A B (α • x + β • y)
    have hlin : cross2 A B (α • x + β • y) = α * cross2 A B x + β * cross2 A B y := by
      unfold cross2
      change (B 0 - A 0) * ((α * x 1 + β * y 1) - A 1) - (B 1 - A 1) * ((α * x 0 + β * y 0) - A 0) = _
      linear_combination ((B 0 - A 0) * A 1 - (B 1 - A 1) * A 0) * hαβ
    rw [hlin]; nlinarith only [hα, hβ, hx, hy]
  have hP'_hull : convexHull ℝ (P'.toFinset : Set Pt) =
      convexHull ℝ (R.toFinset : Set Pt) ∩ {x : Pt | 0 ≤ cross2 A B x} := by
    apply Set.Subset.antisymm
    · apply convexHull_min _ ((convex_convexHull ℝ _).inter hH_cvx)
      intro x hx
      rw [Finset.mem_coe, List.mem_toFinset] at hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hhv_le1 : head_v.length ≤ 1 := by rw [hhv_len]; split_ifs <;> omega
      have htu_le1 : tail_u.length ≤ 1 := by rw [htu_len]; split_ifs <;> omega
      by_cases hkv : k < head_v.length
      · have hk0 : k = 0 := by omega
        have heq : P'[k]'hk = v := (list_get_eq hk0).trans hP'0
        rw [heq]
        refine ⟨?_, by change (0 : ℝ) ≤ cross2 A B v; linarith⟩
        rw [hv_eq]
        exact convex_convexHull ℝ _
          (subset_convexHull ℝ _ (List.mem_toFinset.mpr (List.getElem_mem (n := R.length - 1) (by omega))))
          (subset_convexHull ℝ _ (List.mem_toFinset.mpr (List.getElem_mem (n := 0) (by omega))))
          (by linarith) (le_of_lt ht2_0) (by ring)
      · by_cases hku : head_v.length + (s + 1) ≤ k
        · have hkl : k = P'.length - 1 := by omega
          have heq : P'[k]'hk = u := (list_get_eq hkl).trans hP'last
          rw [heq]
          refine ⟨?_, by change (0 : ℝ) ≤ cross2 A B u; linarith⟩
          rw [hu_eq]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ _ (List.mem_toFinset.mpr (List.getElem_mem (n := s) (by omega))))
            (subset_convexHull ℝ _ (List.mem_toFinset.mpr (List.getElem_mem (n := s + 1) (by omega))))
            (by linarith) ht1_0 (by ring)
        · rw [hP'mid k hk (by omega) (by omega)]
          exact ⟨subset_convexHull ℝ _ (List.mem_toFinset.mpr (List.getElem_mem (n := k - head_v.length) (by omega))),
            hall_le_s (k - head_v.length) (by omega) (by omega)⟩
    · intro x ⟨hxR, hxH⟩
      rw [hP'_cvx.mem_convexHull_iff]
      intro e
      have hhv_le1 : head_v.length ≤ 1 := by rw [hhv_len]; split_ifs <;> omega
      have htu_le1 : tail_u.length ≤ 1 := by rw [htu_len]; split_ifs <;> omega
      have he_lt : e.val < P'.length := e.isLt
      by_cases hel : e.val = P'.length - 1
      · have hn : (nextFin e).val = 0 := by
          dsimp only [nextFin]; rw [show e.val + 1 = P'.length by omega, Nat.mod_self]
        have h1 : P'[e] = u := (list_get_eq hel).trans hP'last
        have h2 : P'[nextFin e] = v := (list_get_eq hn).trans hP'0
        rw [h1, h2]; exact huv_nn_of x hxH
      · have hn : (nextFin e).val = e.val + 1 := by
          dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
        by_cases hev : e.val < head_v.length
        · have he0 : e.val = 0 := by omega
          have h1 : P'[e] = v := (list_get_eq he0).trans hP'0
          have h2 : P'[nextFin e] = R[0]'(by omega) :=
            (hP'mid (nextFin e).val (nextFin e).isLt (by omega) (by omega)).trans (list_get_eq (by omega))
          rw [h1, h2]
          have hlin : cross2 v (R[0]'(by omega)) x = ((1 : ℝ) - t₂) * cross2 (R[R.length - 1]'(by omega)) (R[0]'(by omega)) x := by
            have h1 := congrArg (fun w => cross2 w (R[0]'(by omega)) x) hv_eq
            rw [cross2_conv_first] at h1
            have h0 : cross2 (R[0]'(by omega)) (R[0]'(by omega)) x = 0 := by unfold cross2; ring
            rw [h0, mul_zero, add_zero] at h1; exact h1
          have hRm := (hR.mem_convexHull_iff x).mp hxR ⟨R.length - 1, by omega⟩
          have hnm : (nextFin ⟨R.length - 1, by omega⟩ : Fin R.length).val = 0 := by
            dsimp only [nextFin]; rw [show R.length - 1 + 1 = R.length by omega, Nat.mod_self]
          rw [show R[nextFin (⟨R.length - 1, by omega⟩ : Fin R.length)] = R[0]'(by omega) from list_get_eq hnm] at hRm
          change (0 : ℝ) ≤ cross2 (R[R.length - 1]'(by omega)) (R[0]'(by omega)) x at hRm
          rw [hlin]; nlinarith only [ht2_1, hRm]
        · by_cases heu : head_v.length + s ≤ e.val
          · have hes : e.val = head_v.length + s := by omega
            have h1 : P'[e] = R[s]'(by omega) :=
              (hP'mid e.val e.isLt (by omega) (by omega)).trans (list_get_eq (by omega))
            have h2 : P'[nextFin e] = u := by
              have hlast : (nextFin e).val = P'.length - 1 := by omega
              exact (list_get_eq hlast).trans hP'last
            rw [h1, h2]
            have hlin : cross2 (R[s]'(by omega)) u x = t₁ * cross2 (R[s]'(by omega)) (R[s + 1]'(by omega)) x := by
              have h1 := congrArg (fun w => cross2 (R[s]'(by omega)) w x) hu_eq
              have hcyc1 : ∀ w, cross2 (R[s]'(by omega)) w x = cross2 x (R[s]'(by omega)) w := fun w => by unfold cross2; ring
              rw [hcyc1 u, hcyc1 _, cross2_conv_third] at h1
              have h0 : cross2 x (R[s]'(by omega)) (R[s]'(by omega)) = 0 := by unfold cross2; ring
              rw [h0, mul_zero, zero_add] at h1
              have hcyc2 : cross2 x (R[s]'(by omega)) (R[s + 1]'(by omega)) =
                  cross2 (R[s]'(by omega)) (R[s + 1]'(by omega)) x := by unfold cross2; ring
              rw [hcyc2, ← hcyc1 u] at h1; exact h1
            have hRs' := (hR.mem_convexHull_iff x).mp hxR ⟨s, by omega⟩
            have hns : (nextFin (⟨s, by omega⟩ : Fin R.length)).val = s + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rw [show R[nextFin (⟨s, by omega⟩ : Fin R.length)] = R[s + 1]'(by omega) from list_get_eq hns] at hRs'
            change (0 : ℝ) ≤ cross2 (R[s]'(by omega)) (R[s + 1]'(by omega)) x at hRs'
            rw [hlin]; nlinarith only [ht1_0, hRs']
          · have h1 : P'[e] = R[e.val - head_v.length]'(by omega) := hP'mid e.val e.isLt (by omega) (by omega)
            have h2 : P'[nextFin e] = R[e.val - head_v.length + 1]'(by omega) :=
              (hP'mid (nextFin e).val (nextFin e).isLt (by omega) (by omega)).trans (list_get_eq (by omega))
            rw [h1, h2]
            have hRe := (hR.mem_convexHull_iff x).mp hxR ⟨e.val - head_v.length, by omega⟩
            have hne' : (nextFin ⟨e.val - head_v.length, by omega⟩ : Fin R.length).val = e.val - head_v.length + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            rw [show R[nextFin (⟨e.val - head_v.length, by omega⟩ : Fin R.length)] =
              R[e.val - head_v.length + 1]'(by omega) from list_get_eq hne'] at hRe
            exact hRe
  exact ⟨hP'_cvx, hP'_hull⟩

set_option maxHeartbeats 800000 in
/-- Part 2 of rotated half-plane clipping: `polySignedArea P' ≤ polySignedArea R` and
`polyPerim P' ≤ polyPerim R`. -/
private lemma clip_rot_area_perim {R : List Pt} (hR : ConvexPoly R) {A B u v : Pt} {s : ℕ}
    {t₁ t₂ : ℝ} (hs_lt : s < R.length - 1)
    (hR0_nn : (0 : ℝ) ≤ cross2 A B (R[0]'(by have := hR.len_ge; omega)))
    (hs_nn : (0 : ℝ) ≤ cross2 A B (R[s]'(by have := hR.len_ge; omega)))
    (hu_eq : u = ((1 : ℝ) - t₁) • (R[s]'(by have := hR.len_ge; omega)) + t₁ • (R[s + 1]'(by have := hR.len_ge; omega)))
    (hv_eq : v = ((1 : ℝ) - t₂) • (R[R.length - 1]'(by have := hR.len_ge; omega)) + t₂ • (R[0]'(by have := hR.len_ge; omega)))
    (ht1_0 : (0 : ℝ) ≤ t₁) (ht1_1 : t₁ < 1) (ht2_0 : (0 : ℝ) < t₂) (ht2_1 : t₂ ≤ 1)
    (hv_eq_R0 : cross2 A B (R[0]'(by have := hR.len_ge; omega)) = 0 → v = R[0]'(by have := hR.len_ge; omega))
    (hu_eq_Rs : cross2 A B (R[s]'(by have := hR.len_ge; omega)) = 0 → u = R[s]'(by have := hR.len_ge; omega))
    (hP'len_ge3 : 3 ≤ (clippedList R A B u v s (by have := hR.len_ge; omega) (by have := hR.len_ge; omega)).length) :
    let P' := clippedList R A B u v s (by have := hR.len_ge; omega) (by have := hR.len_ge; omega)
    polySignedArea P' ≤ polySignedArea R ∧ polyPerim P' ≤ polyPerim R := by
  have hm := hR.len_ge
  have hccw : ∀ (a b c : ℕ) (ha : a < R.length) (hb : b < R.length) (hc : c < R.length),
      a < b → b < c → (0 : ℝ) < cross2 (R[a]'ha) (R[b]'hb) (R[c]'hc) :=
    fun a b c ha hb hc hab hbc => hR.ccw_triples ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
  let head_v : List Pt := if (0 : ℝ) < cross2 A B (R[0]'(by omega)) then [v] else []
  let tail_u : List Pt := if (0 : ℝ) < cross2 A B (R[s]'(by omega)) then [u] else []
  let P' : List Pt := head_v ++ R.take (s + 1) ++ tail_u
  change polySignedArea P' ≤ polySignedArea R ∧ polyPerim P' ≤ polyPerim R
  have hP'ge3 : 3 ≤ P'.length := hP'len_ge3
  have hhv_len : head_v.length = if (0 : ℝ) < cross2 A B (R[0]'(by omega)) then 1 else 0 := by
    dsimp only [head_v]; split_ifs <;> rfl
  have htu_len : tail_u.length = if (0 : ℝ) < cross2 A B (R[s]'(by omega)) then 1 else 0 := by
    dsimp only [tail_u]; split_ifs <;> rfl
  have htake_len : (R.take (s + 1)).length = s + 1 := by rw [List.length_take]; omega
  have hP'len : P'.length = head_v.length + (s + 1) + tail_u.length := by
    dsimp only [P']; rw [List.length_append, List.length_append, htake_len]
  have hP'0 : P'[0]'(by omega) = v := by
    dsimp only [P', head_v]
    by_cases h0 : (0 : ℝ) < cross2 A B (R[0]'(by omega))
    · simp only [h0, ↓reduceIte, List.cons_append, List.nil_append, List.getElem_cons_zero]
    · simp only [h0, ↓reduceIte, List.nil_append]
      rw [List.getElem_append_left (by omega), List.getElem_take]
      exact (hv_eq_R0 (by linarith)).symm
  have hP'last : P'[P'.length - 1]'(by omega) = u := by
    by_cases hs' : (0 : ℝ) < cross2 A B (R[s]'(by omega))
    · have htu1 : tail_u.length = 1 := by rw [htu_len]; simp only [hs', ↓reduceIte]
      have h1 : (head_v ++ R.take (s + 1)).length = P'.length - 1 := by
        rw [List.length_append, htake_len, hP'len, htu1]; omega
      have h2 : P'[P'.length - 1]'(by omega) = tail_u[P'.length - 1 - (head_v ++ R.take (s + 1)).length]'(by omega) :=
        List.getElem_append_right (by omega)
      rw [h2]; simp only [h1, Nat.sub_self, tail_u, hs', ↓reduceIte, List.getElem_cons_zero]
    · have htu0 : tail_u.length = 0 := by rw [htu_len]; simp only [hs', ↓reduceIte]
      have h1 : P'.length - 1 = head_v.length + s := by omega
      have hlt : P'.length - 1 < (head_v ++ R.take (s + 1)).length := by
        rw [hP'len, List.length_append, htake_len]; omega
      have h2 : P'[P'.length - 1]'(by omega) = (head_v ++ R.take (s + 1))[P'.length - 1]'hlt :=
        List.getElem_append_left hlt
      rw [h2, List.getElem_append_right (by omega), List.getElem_take]
      rw [show R[P'.length - 1 - head_v.length]'(by omega) = R[s]'(by omega) from list_get_eq (by omega)]
      exact (hu_eq_Rs (by linarith)).symm
  have hP'mid : ∀ (k : ℕ) (hk : k < P'.length)
      (hlo : head_v.length ≤ k) (hhi : k < head_v.length + (s + 1)),
      P'[k]'hk = R[k - head_v.length]'(by omega) := by
    intro k hk hlo hhi
    have hlt : k < (head_v ++ R.take (s + 1)).length := by rw [List.length_append, htake_len]; omega
    have h2 : P'[k]'hk = (head_v ++ R.take (s + 1))[k]'hlt := List.getElem_append_left hlt
    rw [h2, List.getElem_append_right hlo, List.getElem_take]
  have harea_le : polySignedArea P' ≤ polySignedArea R := by
    rw [← mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
    rw [← sum_cross2_eq_two_polySignedArea u P', ← sum_cross2_eq_two_polySignedArea u R]
    let fR : ℕ → ℝ := fun k => if hk : k < R.length then cross2 u (R[k]'hk) (R[nextFin ⟨k, hk⟩]) else 0
    let fP : ℕ → ℝ := fun k => if hk : k < P'.length then cross2 u (P'[k]'hk) (P'[nextFin ⟨k, hk⟩]) else 0
    have hsumR : ∑ i : Fin R.length, cross2 u R[i] R[nextFin i] =
        (∑ k ∈ Finset.Ico 0 s, fR k) + fR s + (∑ k ∈ Finset.Ico (s + 1) (R.length - 1), fR k) + fR (R.length - 1) := by
      have hconv : ∑ i : Fin R.length, cross2 u R[i] R[nextFin i] = ∑ k ∈ Finset.range R.length, fR k := by
        rw [← Fin.sum_univ_eq_sum_range fR R.length]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [fR]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; rfl
      rw [hconv, ← ico_zero_eq_range]
      have h1 := Finset.sum_Ico_consecutive fR (Nat.zero_le s) (show s ≤ R.length - 1 by omega)
      have h2 := Finset.sum_Ico_succ_top (f := fR) (Nat.zero_le (R.length - 1))
      rw [show R.length - 1 + 1 = R.length by omega] at h2
      have h3 := Finset.sum_Ico_consecutive fR (Nat.le_succ s) (show s + 1 ≤ R.length - 1 by omega)
      have h4 : ∑ k ∈ Finset.Ico s (s + 1), fR k = fR s := by
        rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      linarith
    have hsumP : ∑ i : Fin P'.length, cross2 u P'[i] P'[nextFin i] =
        (∑ k ∈ Finset.Ico 0 s, fR k) + cross2 u v (R[0]'(by omega)) := by
      have hconv : ∑ i : Fin P'.length, cross2 u P'[i] P'[nextFin i] = ∑ k ∈ Finset.range P'.length, fP k := by
        rw [← Fin.sum_univ_eq_sum_range fP P'.length]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [fP]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; rfl
      rw [hconv, ← ico_zero_eq_range]
      have hsplit1 := Finset.sum_Ico_consecutive fP (Nat.zero_le head_v.length) (show head_v.length ≤ head_v.length + s by omega)
      have hsplit2 := Finset.sum_Ico_consecutive fP (Nat.zero_le (head_v.length + s)) (show head_v.length + s ≤ P'.length by omega)
      have hhead : ∑ k ∈ Finset.Ico 0 head_v.length, fP k = cross2 u v (R[0]'(by omega)) := by
        by_cases h0 : (0 : ℝ) < cross2 A B (R[0]'(by omega))
        · have hl1 : head_v.length = 1 := by rw [hhv_len]; simp only [h0, ↓reduceIte]
          rw [hl1, ico_zero_eq_range, Finset.sum_range_one]
          dsimp only [fP]; rw [dite_eq_left_of_eq_true (eq_true (by omega)), hP'0]
          have hn : (nextFin (⟨0, by omega⟩ : Fin P'.length)).val = 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have h1 : P'[nextFin (⟨0, by omega⟩ : Fin P'.length)] = R[0]'(by omega) :=
            (hP'mid (nextFin (⟨0, by omega⟩ : Fin P'.length)).val (nextFin (⟨0, by omega⟩ : Fin P'.length)).isLt
              (by omega) (by omega)).trans (list_get_eq (by omega))
          rw [h1]
        · have hl0 : head_v.length = 0 := by rw [hhv_len]; simp only [h0, ↓reduceIte]
          rw [hl0, Finset.Ico_self, Finset.sum_empty, hv_eq_R0 (by linarith)]
          unfold cross2; ring
      have hmid : ∑ k ∈ Finset.Ico head_v.length (head_v.length + s), fP k = ∑ k ∈ Finset.Ico 0 s, fR k := by
        refine Finset.sum_nbij (fun k => k - head_v.length) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro a ha b hb heq; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at heq; omega
        · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
          exact ⟨k + head_v.length, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk
          dsimp only [fP, fR]; rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
          have hnP : (nextFin (⟨k, by omega⟩ : Fin P'.length)).val = k + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have hnR : (nextFin (⟨k - head_v.length, by omega⟩ : Fin R.length)).val = k - head_v.length + 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have h1 : P'[k]'(by omega) = R[k - head_v.length]'(by omega) := hP'mid k (by omega) hk.1 (by omega)
          have h2 : P'[nextFin (⟨k, by omega⟩ : Fin P'.length)] = R[nextFin (⟨k - head_v.length, by omega⟩ : Fin R.length)] :=
            (hP'mid (nextFin (⟨k, by omega⟩ : Fin P'.length)).val (nextFin (⟨k, by omega⟩ : Fin P'.length)).isLt
              (by omega) (by omega)).trans (list_get_eq (by omega))
          rw [h1, h2]
      have htail : ∑ k ∈ Finset.Ico (head_v.length + s) P'.length, fP k = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_Ico] at hk
        dsimp only [fP]; rw [dite_eq_left_of_eq_true (eq_true hk.2)]
        by_cases hkl : k = P'.length - 1
        · have h1 : P'[k]'hk.2 = u := (list_get_eq hkl).trans hP'last
          rw [h1]; unfold cross2; ring
        · have hn : (nextFin ⟨k, hk.2⟩ : Fin P'.length).val = P'.length - 1 := by
            dsimp only [nextFin]
            have : k + 1 = P'.length - 1 := by rw [hP'len, htu_len] at hk hkl ⊢; split_ifs at hk hkl ⊢ <;> omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have h2 : P'[nextFin ⟨k, hk.2⟩] = u := (list_get_eq hn).trans hP'last
          rw [h2]; unfold cross2; ring
      linarith
    have hfR_s : fR s = 0 := by
      dsimp only [fR]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      have hn : (nextFin (⟨s, by omega⟩ : Fin R.length)).val = s + 1 := by
        dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
      rw [show R[nextFin (⟨s, by omega⟩ : Fin R.length)] = R[s + 1]'(by omega) from list_get_eq hn]
      have h1 := congrArg (fun w => cross2 w (R[s]'(by omega)) (R[s + 1]'(by omega))) hu_eq
      rw [cross2_conv_first] at h1
      have h0a : cross2 (R[s]'(by omega)) (R[s]'(by omega)) (R[s + 1]'(by omega)) = 0 := by unfold cross2; ring
      have h0b : cross2 (R[s + 1]'(by omega)) (R[s]'(by omega)) (R[s + 1]'(by omega)) = 0 := by unfold cross2; ring
      rw [h0a, h0b, mul_zero, mul_zero, add_zero] at h1; exact h1
    have hmid_nn : 0 ≤ ∑ k ∈ Finset.Ico (s + 1) (R.length - 1), fR k := by
      apply Finset.sum_nonneg; intro k hk
      rw [Finset.mem_Ico] at hk
      dsimp only [fR]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      have hn : (nextFin (⟨k, by omega⟩ : Fin R.length)).val = k + 1 := by
        dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
      rw [show R[nextFin (⟨k, by omega⟩ : Fin R.length)] = R[k + 1]'(by omega) from list_get_eq hn]
      have hlin : cross2 u (R[k]'(by omega)) (R[k + 1]'(by omega)) =
          ((1 : ℝ) - t₁) * cross2 (R[s]'(by omega)) (R[k]'(by omega)) (R[k + 1]'(by omega)) +
          t₁ * cross2 (R[s + 1]'(by omega)) (R[k]'(by omega)) (R[k + 1]'(by omega)) :=
        (congrArg (fun w => cross2 w (R[k]'(by omega)) (R[k + 1]'(by omega))) hu_eq).trans (cross2_conv_first _ _ _ _ t₁)
      have h1 : (0 : ℝ) < cross2 (R[s]'(by omega)) (R[k]'(by omega)) (R[k + 1]'(by omega)) :=
        hccw s k (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h2 : (0 : ℝ) ≤ cross2 (R[s + 1]'(by omega)) (R[k]'(by omega)) (R[k + 1]'(by omega)) := by
        by_cases hk1 : k = s + 1
        · rw [show R[k]'(by omega) = R[s + 1]'(by omega) from list_get_eq hk1]; unfold cross2; linarith
        · exact le_of_lt (hccw (s + 1) k (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [hlin]; nlinarith only [ht1_0, ht1_1, h1, h2]
    have hlast_ge : cross2 u v (R[0]'(by omega)) ≤ fR (R.length - 1) := by
      dsimp only [fR]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      have hn : (nextFin (⟨R.length - 1, by omega⟩ : Fin R.length)).val = 0 := by
        dsimp only [nextFin]; rw [show R.length - 1 + 1 = R.length by omega, Nat.mod_self]
      rw [show R[nextFin (⟨R.length - 1, by omega⟩ : Fin R.length)] = R[0]'(by omega) from list_get_eq hn]
      have hdiff : cross2 u (R[R.length - 1]'(by omega)) (R[0]'(by omega)) - cross2 u v (R[0]'(by omega)) =
          t₂ * (((1 : ℝ) - t₁) * cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) +
          t₁ * cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega))) := by
        have hv1 : cross2 u v (R[0]'(by omega)) = ((1 : ℝ) - t₂) * cross2 u (R[R.length - 1]'(by omega)) (R[0]'(by omega)) := by
          have h1 := congrArg (fun w => cross2 u w (R[0]'(by omega))) hv_eq
          have hcyc : ∀ w, cross2 u w (R[0]'(by omega)) = cross2 (R[0]'(by omega)) u w := fun w => by unfold cross2; ring
          rw [hcyc v, hcyc _, cross2_conv_third] at h1
          have h0 : cross2 (R[0]'(by omega)) u (R[0]'(by omega)) = 0 := by unfold cross2; ring
          rw [h0, mul_zero, add_zero, ← hcyc v, ← hcyc (R[R.length - 1]'(by omega))] at h1; exact h1
        have hu1 : cross2 u (R[R.length - 1]'(by omega)) (R[0]'(by omega)) =
            ((1 : ℝ) - t₁) * cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) +
            t₁ * cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) :=
          (congrArg (fun w => cross2 w (R[R.length - 1]'(by omega)) (R[0]'(by omega))) hu_eq).trans (cross2_conv_first _ _ _ _ t₁)
        rw [hv1, hu1]; ring
      have h1 : (0 : ℝ) ≤ cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) := by
        by_cases hs0 : s = 0
        · rw [show R[s]'(by omega) = R[0]'(by omega) from list_get_eq hs0]; unfold cross2; linarith
        · have h' := hccw 0 s (R.length - 1) (by omega) (by omega) (by omega) (by omega) hs_lt
          have hcyc : cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) =
              cross2 (R[0]'(by omega)) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) := by unfold cross2; ring
          linarith
      have h2 : (0 : ℝ) ≤ cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) := by
        by_cases hs1m : s + 1 = R.length - 1
        · rw [show R[s + 1]'(by omega) = R[R.length - 1]'(by omega) from list_get_eq hs1m]; unfold cross2; linarith
        · have h' := hccw 0 (s + 1) (R.length - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hcyc : cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) =
              cross2 (R[0]'(by omega)) (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) := by unfold cross2; ring
          linarith
      have hinner : (0 : ℝ) ≤ ((1 : ℝ) - t₁) * cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) +
          t₁ * cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) := add_nonneg
        (mul_nonneg (by linarith) h1) (mul_nonneg ht1_0 h2)
      have hprod : (0 : ℝ) ≤ t₂ * (((1 : ℝ) - t₁) * cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega)) +
          t₁ * cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[0]'(by omega))) :=
        mul_nonneg (le_of_lt ht2_0) hinner
      linarith
    linarith
  have hper_le : polyPerim P' ≤ polyPerim R := by
    let gR : ℕ → ℝ := fun k => if hk : k < R.length then dist (R[k]'hk) (R[nextFin ⟨k, hk⟩]) else 0
    let gP : ℕ → ℝ := fun k => if hk : k < P'.length then dist (P'[k]'hk) (P'[nextFin ⟨k, hk⟩]) else 0
    have hsumR : polyPerim R =
        (∑ k ∈ Finset.Ico 0 s, gR k) + gR s + (∑ k ∈ Finset.Ico (s + 1) (R.length - 1), gR k) + gR (R.length - 1) := by
      unfold polyPerim
      have hconv : ∑ i : Fin R.length, dist R[i] R[nextFin i] = ∑ k ∈ Finset.range R.length, gR k := by
        rw [← Fin.sum_univ_eq_sum_range gR R.length]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [gR]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; rfl
      rw [hconv, ← ico_zero_eq_range]
      have h1 := Finset.sum_Ico_consecutive gR (Nat.zero_le s) (show s ≤ R.length - 1 by omega)
      have h2 := Finset.sum_Ico_succ_top (f := gR) (Nat.zero_le (R.length - 1))
      rw [show R.length - 1 + 1 = R.length by omega] at h2
      have h3 := Finset.sum_Ico_consecutive gR (Nat.le_succ s) (show s + 1 ≤ R.length - 1 by omega)
      have h4 : ∑ k ∈ Finset.Ico s (s + 1), gR k = gR s := by
        rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      linarith
    have hsumP : polyPerim P' =
        dist v (R[0]'(by omega)) + (∑ k ∈ Finset.Ico 0 s, gR k) + dist (R[s]'(by omega)) u + dist u v := by
      unfold polyPerim
      have hconv : ∑ i : Fin P'.length, dist P'[i] P'[nextFin i] = ∑ k ∈ Finset.range P'.length, gP k := by
        rw [← Fin.sum_univ_eq_sum_range gP P'.length]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [gP]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; rfl
      rw [hconv, ← ico_zero_eq_range]
      have hsplit1 := Finset.sum_Ico_consecutive gP (Nat.zero_le head_v.length) (show head_v.length ≤ head_v.length + s by omega)
      have hsplit2 := Finset.sum_Ico_consecutive gP (Nat.zero_le (head_v.length + s)) (show head_v.length + s ≤ P'.length by omega)
      have hhead : ∑ k ∈ Finset.Ico 0 head_v.length, gP k = dist v (R[0]'(by omega)) := by
        by_cases h0 : (0 : ℝ) < cross2 A B (R[0]'(by omega))
        · have hl1 : head_v.length = 1 := by rw [hhv_len]; simp only [h0, ↓reduceIte]
          rw [hl1, ico_zero_eq_range, Finset.sum_range_one]
          dsimp only [gP]; rw [dite_eq_left_of_eq_true (eq_true (by omega)), hP'0]
          have hn : (nextFin (⟨0, by omega⟩ : Fin P'.length)).val = 1 := by
            dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have h1 : P'[nextFin (⟨0, by omega⟩ : Fin P'.length)] = R[0]'(by omega) :=
            (hP'mid (nextFin (⟨0, by omega⟩ : Fin P'.length)).val (nextFin (⟨0, by omega⟩ : Fin P'.length)).isLt
              (by omega) (by omega)).trans (list_get_eq (by omega))
          rw [h1]
        · have hl0 : head_v.length = 0 := by rw [hhv_len]; simp only [h0, ↓reduceIte]
          rw [hl0, Finset.Ico_self, Finset.sum_empty, hv_eq_R0 (by linarith), dist_self]
      have hmid : ∑ k ∈ Finset.Ico head_v.length (head_v.length + s), gP k = ∑ k ∈ Finset.Ico 0 s, gR k := by
        refine Finset.sum_nbij (fun k => k - head_v.length) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro a ha b hb heq; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at heq; omega
        · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
          exact ⟨k + head_v.length, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk
          dsimp only [gP, gR]; rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
          have h1 : P'[k]'(by omega) = R[k - head_v.length]'(by omega) := hP'mid k (by omega) hk.1 (by omega)
          have h2 : P'[nextFin (⟨k, by omega⟩ : Fin P'.length)] = R[nextFin (⟨k - head_v.length, by omega⟩ : Fin R.length)] := by
            have hnP : (nextFin (⟨k, by omega⟩ : Fin P'.length)).val = k + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            have hnR : (nextFin (⟨k - head_v.length, by omega⟩ : Fin R.length)).val = k - head_v.length + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            exact (hP'mid (nextFin (⟨k, by omega⟩ : Fin P'.length)).val (nextFin (⟨k, by omega⟩ : Fin P'.length)).isLt
              (by omega) (by omega)).trans (list_get_eq (by omega))
          rw [h1, h2]
      have htail : ∑ k ∈ Finset.Ico (head_v.length + s) P'.length, gP k = dist (R[s]'(by omega)) u + dist u v := by
        by_cases hs' : (0 : ℝ) < cross2 A B (R[s]'(by omega))
        · have htu1 : tail_u.length = 1 := by rw [htu_len]; simp only [hs', ↓reduceIte]
          have hl1 : P'.length = head_v.length + s + 2 := by omega
          rw [hl1, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
          dsimp only [gP]; rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
          have h1 : P'[head_v.length + s]'(by omega) = R[s]'(by omega) :=
            (hP'mid (head_v.length + s) (by omega) (by omega) (by omega)).trans (list_get_eq (by omega))
          have h2 : P'[nextFin (⟨head_v.length + s, by omega⟩ : Fin P'.length)] = u := by
            have hn : (nextFin (⟨head_v.length + s, by omega⟩ : Fin P'.length)).val = P'.length - 1 := by
              dsimp only [nextFin]; rw [hl1, show head_v.length + s + 1 = head_v.length + s + 2 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            exact (list_get_eq hn).trans hP'last
          have h3 : P'[head_v.length + s + 1]'(by omega) = u := (list_get_eq (by omega)).trans hP'last
          have h4 : P'[nextFin (⟨head_v.length + s + 1, by omega⟩ : Fin P'.length)] = v := by
            have hn : (nextFin (⟨head_v.length + s + 1, by omega⟩ : Fin P'.length)).val = 0 := by
              dsimp only [nextFin]; rw [show head_v.length + s + 1 + 1 = P'.length by omega, Nat.mod_self]
            exact (list_get_eq hn).trans hP'0
          rw [h1, h2, h3, h4]
        · have htu0 : tail_u.length = 0 := by rw [htu_len]; simp only [hs', ↓reduceIte]
          have hl0 : P'.length = head_v.length + s + 1 := by omega
          rw [hl0, Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
          dsimp only [gP]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          have h1 : P'[head_v.length + s]'(by omega) = u := (list_get_eq (by omega)).trans hP'last
          have h2 : P'[nextFin (⟨head_v.length + s, by omega⟩ : Fin P'.length)] = v := by
            have hn : (nextFin (⟨head_v.length + s, by omega⟩ : Fin P'.length)).val = 0 := by
              dsimp only [nextFin]; rw [show head_v.length + s + 1 = P'.length by omega, Nat.mod_self]
            exact (list_get_eq hn).trans hP'0
          rw [h1, h2, hu_eq_Rs (by linarith), dist_self, zero_add]
      linarith
    have hseg_u : dist (R[s]'(by omega)) u + dist u (R[s + 1]'(by omega)) = gR s := by
      dsimp only [gR]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      have hn : (nextFin ⟨s, by omega⟩ : Fin R.length).val = s + 1 := by
        dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
      rw [show R[nextFin (⟨s, by omega⟩ : Fin R.length)] = R[s + 1]'(by omega) from list_get_eq hn]
      have hd1 : dist (R[s]'(by omega)) u = t₁ * dist (R[s]'(by omega)) (R[s + 1]'(by omega)) := by
        have hdiff : u - R[s]'(by omega) = t₁ • (R[s + 1]'(by omega) - R[s]'(by omega)) := by
          rw [hu_eq]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht1_0, ← dist_eq_norm, dist_comm]
      have hd2 : dist u (R[s + 1]'(by omega)) = ((1 : ℝ) - t₁) * dist (R[s]'(by omega)) (R[s + 1]'(by omega)) := by
        have hdiff : R[s + 1]'(by omega) - u = ((1 : ℝ) - t₁) • (R[s + 1]'(by omega) - R[s]'(by omega)) := by
          rw [hu_eq]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm]
      linarith
    have hseg_v : dist (R[R.length - 1]'(by omega)) v + dist v (R[0]'(by omega)) = gR (R.length - 1) := by
      dsimp only [gR]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      have hn : (nextFin ⟨R.length - 1, by omega⟩ : Fin R.length).val = 0 := by
        dsimp only [nextFin]; rw [show R.length - 1 + 1 = R.length by omega, Nat.mod_self]
      rw [show R[nextFin (⟨R.length - 1, by omega⟩ : Fin R.length)] = R[0]'(by omega) from list_get_eq hn]
      have hd1 : dist (R[R.length - 1]'(by omega)) v = t₂ * dist (R[R.length - 1]'(by omega)) (R[0]'(by omega)) := by
        have hdiff : v - R[R.length - 1]'(by omega) = t₂ • (R[0]'(by omega) - R[R.length - 1]'(by omega)) := by
          rw [hv_eq]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht2_0), ← dist_eq_norm, dist_comm]
      have hd2 : dist v (R[0]'(by omega)) = ((1 : ℝ) - t₂) * dist (R[R.length - 1]'(by omega)) (R[0]'(by omega)) := by
        have hdiff : R[0]'(by omega) - v = ((1 : ℝ) - t₂) • (R[0]'(by omega) - R[R.length - 1]'(by omega)) := by
          rw [hv_eq]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm]
      linarith
    have harc_cap : ∀ (b : ℕ), (hsb : s + 1 ≤ b) → (hb : b < R.length) →
        dist (R[s + 1]'(by omega)) (R[b]'hb) ≤ ∑ k ∈ Finset.Ico (s + 1) b, gR k := by
      intro b hsb
      induction b with
      | zero => omega
      | succ b ih =>
        intro hb
        by_cases hle : s + 1 ≤ b
        · have h1 := ih hle (by omega)
          have htri := dist_triangle (R[s + 1]'(by omega)) (R[b]'(by omega)) (R[b + 1]'hb)
          rw [Finset.sum_Ico_succ_top hle]
          have hg : gR b = dist (R[b]'(by omega)) (R[b + 1]'hb) := by
            dsimp only [gR]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
            have hn : (nextFin ⟨b, by omega⟩ : Fin R.length).val = b + 1 := by
              dsimp only [nextFin]; exact Nat.mod_eq_of_lt hb
            rw [show R[nextFin (⟨b, by omega⟩ : Fin R.length)] = R[b + 1]'hb from list_get_eq hn]
          linarith
        · have h1 : R[b + 1]'hb = R[s + 1]'(by omega) := list_get_eq (by omega)
          have h2 : Finset.Ico (s + 1) (b + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          rw [h1, h2, dist_self, Finset.sum_empty]
    have hcap := harc_cap (R.length - 1) (by omega) (by omega)
    have htri_uv : dist u v ≤ dist u (R[s + 1]'(by omega)) +
        dist (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) + dist (R[R.length - 1]'(by omega)) v := by
      linarith [dist_triangle u (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)),
                dist_triangle u (R[R.length - 1]'(by omega)) v]
    linarith
  exact ⟨harea_le, hper_le⟩

set_option maxHeartbeats 800000 in
/-- Core half-plane clipping on a pre-rotated `ConvexPoly R` with `0 ≤ cross2 A B R[0]`,
`cross2 A B R[m - 1] < 0`, and some vertex with `0 < cross2 A B R[j]`. -/
private lemma clip_convexPoly_halfplane_rotated {R : List Pt} (hR : ConvexPoly R)
    {A B : Pt}
    (hR0_nn : (0 : ℝ) ≤ cross2 A B (R[0]'(by have := hR.len_ge; omega)))
    (hRm1_neg : cross2 A B (R[R.length - 1]'(by have := hR.len_ge; omega)) < (0 : ℝ))
    (hex_Rpos_raw : ∃ j : Fin R.length, (0 : ℝ) < cross2 A B R[j]) :
    ∃ P' : List Pt, ConvexPoly P' ∧
      convexHull ℝ (P'.toFinset : Set Pt) =
        convexHull ℝ (R.toFinset : Set Pt) ∩ {x : Pt | 0 ≤ cross2 A B x} ∧
      polySignedArea P' ≤ polySignedArea R ∧
      polyPerim P' ≤ polyPerim R := by
  have hm := hR.len_ge
  have hccw : ∀ (a b c : ℕ) (ha : a < R.length) (hb : b < R.length) (hc : c < R.length),
      a < b → b < c → (0 : ℝ) < cross2 (R[a]'ha) (R[b]'hb) (R[c]'hc) :=
    fun a b c ha hb hc hab hbc => hR.ccw_triples ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
  let h : Pt → ℝ := fun x => cross2 A B x
  have h_aff : ∀ (u v : Pt) (t : ℝ), h ((1 - t) • u + t • v) = (1 - t) * h u + t * h v := by
    intro u v t; dsimp only [h]; unfold cross2
    change (B 0 - A 0) * (((1 - t) * u 1 + t * v 1) - A 1) -
      (B 1 - A 1) * (((1 - t) * u 0 + t * v 0) - A 0) = _
    ring
  have hno_alt : ∀ (a b c d : ℕ) (ha' : a < R.length) (hb' : b < R.length) (hc' : c < R.length) (hd' : d < R.length),
      a < b → b < c → c < d →
      (0 : ℝ) ≤ h (R[a]'ha') → h (R[b]'hb') < 0 → (0 : ℝ) ≤ h (R[c]'hc') → h (R[d]'hd') < 0 → False := by
    intro a b c d ha' hb' hc' hd' hab hbc hcd ha hb hc hd
    have h1 := hccw a c d ha' hc' hd' (by omega) hcd
    have h2 := hccw a b c ha' hb' hc' hab hbc
    have h3 := hccw b c d hb' hc' hd' hbc hcd
    have h4 := hccw a b d ha' hb' hd' hab (by omega)
    set s1 := cross2 (R[b]'hb') (R[c]'hc') (R[d]'hd') /
      (cross2 (R[b]'hb') (R[c]'hc') (R[d]'hd') + cross2 (R[a]'ha') (R[b]'hb') (R[d]'hd'))
    set s2 := cross2 (R[a]'ha') (R[c]'hc') (R[d]'hd') /
      (cross2 (R[a]'ha') (R[c]'hc') (R[d]'hd') + cross2 (R[a]'ha') (R[b]'hb') (R[c]'hc'))
    have hs1_0 : 0 < s1 := div_pos h3 (by linarith)
    have hs1_1 : s1 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hs2_0 : 0 < s2 := div_pos h1 (by linarith)
    have hs2_1 : s2 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hO_eq : (1 - s1) • (R[c]'hc') + s1 • (R[a]'ha') = (1 - s2) • (R[d]'hd') + s2 • (R[b]'hb') := by
      have hd1 : cross2 (R[b]'hb') (R[c]'hc') (R[d]'hd') + cross2 (R[a]'ha') (R[b]'hb') (R[d]'hd') ≠ 0 := by linarith
      have hd2 : cross2 (R[a]'ha') (R[c]'hc') (R[d]'hd') + cross2 (R[a]'ha') (R[b]'hb') (R[c]'hc') ≠ 0 := by linarith
      apply pt_ext
      · change (1 - s1) * (R[c]'hc') 0 + s1 * (R[a]'ha') 0 = (1 - s2) * (R[d]'hd') 0 + s2 * (R[b]'hb') 0
        dsimp only [s1, s2]; field_simp [hd1, hd2]; unfold cross2; ring
      · change (1 - s1) * (R[c]'hc') 1 + s1 * (R[a]'ha') 1 = (1 - s2) * (R[d]'hd') 1 + s2 * (R[b]'hb') 1
        dsimp only [s1, s2]; field_simp [hd1, hd2]; unfold cross2; ring
    have hO1 : (0 : ℝ) ≤ h ((1 - s1) • (R[c]'hc') + s1 • (R[a]'ha')) := by rw [h_aff]; nlinarith only [hs1_0, hs1_1, ha, hc]
    have hO2 : h ((1 - s2) • (R[d]'hd') + s2 • (R[b]'hb')) < 0 := by rw [h_aff]; nlinarith only [hs2_0, hs2_1, hb, hd]
    rw [hO_eq] at hO1; linarith
  have hSnn_ne : (Finset.univ.filter (fun i : Fin R.length => (0 : ℝ) ≤ h R[i])).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR0_nn⟩⟩
  obtain ⟨s_fin, hs_mem, hs_max⟩ := Finset.exists_max_image _ (fun i : Fin R.length => i.val) hSnn_ne
  set s := s_fin.val
  have hs_nn : (0 : ℝ) ≤ h (R[s]'(by omega)) := (Finset.mem_filter.mp hs_mem).2
  have hs_lt : s < R.length - 1 := by
    have := s_fin.isLt
    by_contra hge; have heq : s = R.length - 1 := by omega
    have : h (R[s]'(by omega)) < 0 := by
      rw [show R[s]'(by omega) = R[R.length - 1]'(by omega) from list_get_eq heq]; exact hRm1_neg
    linarith
  have hall_le_s : ∀ (i : ℕ) (hi : i < R.length), i ≤ s → (0 : ℝ) ≤ h (R[i]'hi) := by
    intro i hi his
    by_contra hneg; push Not at hneg
    have hi0 : 0 < i := by
      by_contra h0; have heq : i = 0 := by omega
      have : (0 : ℝ) ≤ h (R[i]'hi) := by rw [show R[i]'hi = R[0]'(by omega) from list_get_eq heq]; exact hR0_nn
      linarith
    have his' : i < s := by
      by_contra hge; have heq : i = s := by omega
      have : (0 : ℝ) ≤ h (R[i]'hi) := by rw [show R[i]'hi = R[s]'(by omega) from list_get_eq heq]; exact hs_nn
      linarith
    exact hno_alt 0 i s (R.length - 1) (by omega) hi (by omega) (by omega) hi0 his' hs_lt hR0_nn hneg hs_nn hRm1_neg
  have hall_gt_s : ∀ (i : ℕ) (hi : i < R.length), s < i → h (R[i]'hi) < 0 := by
    intro i hi his
    by_contra hnn; push Not at hnn
    have hle := hs_max ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnn⟩)
    dsimp only at hle; omega
  have hmid_pos : ∀ (i : ℕ) (hi : i < R.length), 0 < i → i < s → (0 : ℝ) < h (R[i]'hi) := by
    intro i hi hi0 his
    have h1 := hccw 0 i s (by omega) hi (by omega) hi0 his
    have h2 := hccw 0 s (R.length - 1) (by omega) (by omega) (by omega) (by omega) hs_lt
    have h3 := hccw i s (R.length - 1) hi (by omega) (by omega) his hs_lt
    have h4 := hccw 0 i (R.length - 1) (by omega) hi (by omega) hi0 (by omega)
    set t1 := cross2 (R[i]'hi) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) /
      (cross2 (R[i]'hi) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) + cross2 (R[0]'(by omega)) (R[i]'hi) (R[R.length - 1]'(by omega)))
    set t2 := cross2 (R[0]'(by omega)) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) /
      (cross2 (R[0]'(by omega)) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) + cross2 (R[0]'(by omega)) (R[i]'hi) (R[s]'(by omega)))
    have ht1_0 : 0 < t1 := div_pos h3 (by linarith)
    have ht1_1 : t1 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have ht2_0 : 0 < t2 := div_pos h2 (by linarith)
    have ht2_1 : t2 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hO_eq : (1 - t1) • (R[s]'(by omega)) + t1 • (R[0]'(by omega)) =
        (1 - t2) • (R[R.length - 1]'(by omega)) + t2 • (R[i]'hi) := by
      have hd1 : cross2 (R[i]'hi) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) +
          cross2 (R[0]'(by omega)) (R[i]'hi) (R[R.length - 1]'(by omega)) ≠ 0 := by linarith
      have hd2 : cross2 (R[0]'(by omega)) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) +
          cross2 (R[0]'(by omega)) (R[i]'hi) (R[s]'(by omega)) ≠ 0 := by linarith
      apply pt_ext
      · change (1 - t1) * (R[s]'(by omega)) 0 + t1 * (R[0]'(by omega)) 0 =
            (1 - t2) * (R[R.length - 1]'(by omega)) 0 + t2 * (R[i]'hi) 0
        dsimp only [t1, t2]; field_simp [hd1, hd2]; unfold cross2; ring
      · change (1 - t1) * (R[s]'(by omega)) 1 + t1 * (R[0]'(by omega)) 1 =
            (1 - t2) * (R[R.length - 1]'(by omega)) 1 + t2 * (R[i]'hi) 1
        dsimp only [t1, t2]; field_simp [hd1, hd2]; unfold cross2; ring
    have hO1 : (0 : ℝ) ≤ h ((1 - t1) • (R[s]'(by omega)) + t1 • (R[0]'(by omega))) := by
      rw [h_aff]; nlinarith only [ht1_0, ht1_1, hR0_nn, hs_nn]
    rw [hO_eq, h_aff] at hO1
    nlinarith only [hO1, ht2_0, ht2_1, hRm1_neg]
  obtain ⟨⟨j₀, hj₀_lt⟩, hj₀_pos_raw⟩ := hex_Rpos_raw
  have hj₀_pos : (0 : ℝ) < h (R[j₀]'hj₀_lt) := hj₀_pos_raw
  have hj₀_le : j₀ ≤ s := by
    by_contra hgt; linarith [hall_gt_s j₀ hj₀_lt (by omega)]
  have hs1_neg : h (R[s + 1]'(by omega)) < 0 := hall_gt_s (s + 1) (by omega) (by omega)
  let t₁ : ℝ := h (R[s]'(by omega)) / (h (R[s]'(by omega)) - h (R[s + 1]'(by omega)))
  let u : Pt := (1 - t₁) • (R[s]'(by omega)) + t₁ • (R[s + 1]'(by omega))
  have ht1_0 : (0 : ℝ) ≤ t₁ := div_nonneg hs_nn (by linarith)
  have ht1_1 : t₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hu_h : h u = 0 := by
    dsimp only [u]; rw [h_aff]; dsimp only [t₁]
    have hne : h (R[s]'(by omega)) - h (R[s + 1]'(by omega)) ≠ 0 := by linarith
    field_simp [hne]; ring
  let t₂ : ℝ := (-h (R[R.length - 1]'(by omega))) / (h (R[0]'(by omega)) - h (R[R.length - 1]'(by omega)))
  let v : Pt := (1 - t₂) • (R[R.length - 1]'(by omega)) + t₂ • (R[0]'(by omega))
  have ht2_0 : (0 : ℝ) < t₂ := div_pos (by linarith) (by linarith)
  have ht2_1 : t₂ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hv_h : h v = 0 := by
    dsimp only [v]; rw [h_aff]; dsimp only [t₂]
    have hne : h (R[0]'(by omega)) - h (R[R.length - 1]'(by omega)) ≠ 0 := by linarith
    field_simp [hne]; ring
  have huv_pos_j₀ : (0 : ℝ) < cross2 u v (R[j₀]'hj₀_lt) := by
    have hlin : cross2 u v (R[j₀]'hj₀_lt) =
        ((1 : ℝ) - t₁) * ((1 : ℝ) - t₂) * cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) +
        ((1 : ℝ) - t₁) * t₂ * cross2 (R[s]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) +
        t₁ * ((1 : ℝ) - t₂) * cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) +
        t₁ * t₂ * cross2 (R[s + 1]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) := by
      dsimp only [u, v]; unfold cross2
      change ((((1 : ℝ) - t₂) * (R[R.length - 1]'(by omega)) 0 + t₂ * (R[0]'(by omega)) 0) -
          (((1 : ℝ) - t₁) * (R[s]'(by omega)) 0 + t₁ * (R[s + 1]'(by omega)) 0)) *
          ((R[j₀]'hj₀_lt) 1 - (((1 : ℝ) - t₁) * (R[s]'(by omega)) 1 + t₁ * (R[s + 1]'(by omega)) 1)) -
        ((((1 : ℝ) - t₂) * (R[R.length - 1]'(by omega)) 1 + t₂ * (R[0]'(by omega)) 1) -
          (((1 : ℝ) - t₁) * (R[s]'(by omega)) 1 + t₁ * (R[s + 1]'(by omega)) 1)) *
          ((R[j₀]'hj₀_lt) 0 - (((1 : ℝ) - t₁) * (R[s]'(by omega)) 0 + t₁ * (R[s + 1]'(by omega)) 0)) = _
      ring
    have hc1 : (0 : ℝ) ≤ cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) := by
      by_cases hjs : j₀ = s
      · rw [show R[j₀]'hj₀_lt = R[s]'(by omega) from list_get_eq hjs]; unfold cross2; linarith
      · have h' := hccw j₀ s (R.length - 1) hj₀_lt (by omega) (by omega) (by omega) hs_lt
        have hcyc : cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) =
            cross2 (R[j₀]'hj₀_lt) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) := by unfold cross2; ring
        linarith
    have hc2 : (0 : ℝ) ≤ cross2 (R[s]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) := by
      by_cases hj0 : j₀ = 0
      · rw [show R[j₀]'hj₀_lt = R[0]'(by omega) from list_get_eq hj0]; unfold cross2; linarith
      · by_cases hjs : j₀ = s
        · rw [show R[j₀]'hj₀_lt = R[s]'(by omega) from list_get_eq hjs]; unfold cross2; linarith
        · have h' := hccw 0 j₀ s (by omega) hj₀_lt (by omega) (by omega) (by omega)
          have hcyc : cross2 (R[s]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) =
              cross2 (R[0]'(by omega)) (R[j₀]'hj₀_lt) (R[s]'(by omega)) := by unfold cross2; ring
          linarith
    have hc3 : (0 : ℝ) ≤ cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) := by
      by_cases hs1m : s + 1 = R.length - 1
      · rw [show R[s + 1]'(by omega) = R[R.length - 1]'(by omega) from list_get_eq hs1m]; unfold cross2; linarith
      · have h' := hccw j₀ (s + 1) (R.length - 1) hj₀_lt (by omega) (by omega) (by omega) (by omega)
        have hcyc : cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) =
            cross2 (R[j₀]'hj₀_lt) (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) := by unfold cross2; ring
        linarith
    have hc4 : (0 : ℝ) ≤ cross2 (R[s + 1]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) := by
      by_cases hj0 : j₀ = 0
      · rw [show R[j₀]'hj₀_lt = R[0]'(by omega) from list_get_eq hj0]; unfold cross2; linarith
      · have h' := hccw 0 j₀ (s + 1) (by omega) hj₀_lt (by omega) (by omega) (by omega)
        have hcyc : cross2 (R[s + 1]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) =
            cross2 (R[0]'(by omega)) (R[j₀]'hj₀_lt) (R[s + 1]'(by omega)) := by unfold cross2; ring
        linarith
    have hnn1 : (0 : ℝ) ≤ ((1 : ℝ) - t₁) * ((1 : ℝ) - t₂) * cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc1
    have hnn2 : (0 : ℝ) ≤ ((1 : ℝ) - t₁) * t₂ * cross2 (R[s]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) :=
      mul_nonneg (mul_nonneg (by linarith) (le_of_lt ht2_0)) hc2
    have hnn3 : (0 : ℝ) ≤ t₁ * ((1 : ℝ) - t₂) * cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) :=
      mul_nonneg (mul_nonneg ht1_0 (by linarith)) hc3
    have hnn4 : (0 : ℝ) ≤ t₁ * t₂ * cross2 (R[s + 1]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) :=
      mul_nonneg (mul_nonneg ht1_0 (le_of_lt ht2_0)) hc4
    rw [hlin]
    by_cases hj0 : j₀ = 0
    · have ht2_lt : t₂ < 1 := by
        have h0p : (0 : ℝ) < h (R[0]'(by omega)) := by
          rw [← show R[j₀]'hj₀_lt = R[0]'(by omega) from list_get_eq hj0]; exact hj₀_pos
        dsimp only [t₂]; rw [div_lt_one (by linarith)]; linarith
      by_cases hs0 : s = 0
      · have ht1_pos : (0 : ℝ) < t₁ := by
          have hsp : (0 : ℝ) < h (R[s]'(by omega)) := by
            rw [← show R[j₀]'hj₀_lt = R[s]'(by omega) from list_get_eq (by omega)]; exact hj₀_pos
          exact div_pos hsp (by linarith)
        have hc3_pos : (0 : ℝ) < cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) := by
          have h' := hccw j₀ (s + 1) (R.length - 1) hj₀_lt (by omega) (by omega) (by omega) (by omega)
          have hcyc : cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) =
              cross2 (R[j₀]'hj₀_lt) (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) := by unfold cross2; ring
          linarith
        have hpos3 : (0 : ℝ) < t₁ * ((1 : ℝ) - t₂) * cross2 (R[s + 1]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) :=
          mul_pos (mul_pos ht1_pos (by linarith)) hc3_pos
        linarith
      · have hc1_pos : (0 : ℝ) < cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) := by
          have h' := hccw j₀ s (R.length - 1) hj₀_lt (by omega) (by omega) (by omega) hs_lt
          have hcyc : cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) =
              cross2 (R[j₀]'hj₀_lt) (R[s]'(by omega)) (R[R.length - 1]'(by omega)) := by unfold cross2; ring
          linarith
        have hpos1 : (0 : ℝ) < ((1 : ℝ) - t₁) * ((1 : ℝ) - t₂) * cross2 (R[s]'(by omega)) (R[R.length - 1]'(by omega)) (R[j₀]'hj₀_lt) :=
          mul_pos (mul_pos (by linarith) (by linarith)) hc1_pos
        linarith
    · by_cases hjs : j₀ = s
      · have ht1_pos : (0 : ℝ) < t₁ := by
          have hsp : (0 : ℝ) < h (R[s]'(by omega)) := by
            rw [← show R[j₀]'hj₀_lt = R[s]'(by omega) from list_get_eq hjs]; exact hj₀_pos
          exact div_pos hsp (by linarith)
        have hc4_pos : (0 : ℝ) < cross2 (R[s + 1]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) := by
          have h' := hccw 0 j₀ (s + 1) (by omega) hj₀_lt (by omega) (by omega) (by omega)
          have hcyc : cross2 (R[s + 1]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) =
              cross2 (R[0]'(by omega)) (R[j₀]'hj₀_lt) (R[s + 1]'(by omega)) := by unfold cross2; ring
          linarith
        have hpos4 : (0 : ℝ) < t₁ * t₂ * cross2 (R[s + 1]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) :=
          mul_pos (mul_pos ht1_pos ht2_0) hc4_pos
        linarith
      · have hc2_pos : (0 : ℝ) < cross2 (R[s]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) := by
          have h' := hccw 0 j₀ s (by omega) hj₀_lt (by omega) (by omega) (by omega)
          have hcyc : cross2 (R[s]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) =
              cross2 (R[0]'(by omega)) (R[j₀]'hj₀_lt) (R[s]'(by omega)) := by unfold cross2; ring
          linarith
        have hpos2 : (0 : ℝ) < ((1 : ℝ) - t₁) * t₂ * cross2 (R[s]'(by omega)) (R[0]'(by omega)) (R[j₀]'hj₀_lt) :=
          mul_pos (mul_pos (by linarith) ht2_0) hc2_pos
        linarith
  have huv_prop : ∀ q : Pt, cross2 u v q * h (R[j₀]'hj₀_lt) = cross2 u v (R[j₀]'hj₀_lt) * h q := by
    intro q
    have hAB_pos : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : B 0 - A 0 = 0 := by nlinarith only [hle, sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
      have h1 : B 1 - A 1 = 0 := by nlinarith only [hle, sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
      have : h (R[j₀]'hj₀_lt) = 0 := by dsimp only [h]; unfold cross2; rw [h0, h1]; ring
      linarith
    have hx : (B 0 - A 0) * (cross2 u v q * h (R[j₀]'hj₀_lt) - cross2 u v (R[j₀]'hj₀_lt) * h q) = 0 := by
      have h1 : (B 0 - A 0) * cross2 u v q = (v 0 - u 0) * (h q - h u) - (q 0 - u 0) * (h v - h u) := by
        dsimp only [h]; unfold cross2; ring
      have h2 : (B 0 - A 0) * cross2 u v (R[j₀]'hj₀_lt) = (v 0 - u 0) * (h (R[j₀]'hj₀_lt) - h u) - ((R[j₀]'hj₀_lt) 0 - u 0) * (h v - h u) := by
        dsimp only [h]; unfold cross2; ring
      rw [hu_h, hv_h] at h1 h2
      linear_combination h (R[j₀]'hj₀_lt) * h1 - h q * h2
    have hy : (B 1 - A 1) * (cross2 u v q * h (R[j₀]'hj₀_lt) - cross2 u v (R[j₀]'hj₀_lt) * h q) = 0 := by
      have h1 : (B 1 - A 1) * cross2 u v q = (v 1 - u 1) * (h q - h u) - (q 1 - u 1) * (h v - h u) := by
        dsimp only [h]; unfold cross2; ring
      have h2 : (B 1 - A 1) * cross2 u v (R[j₀]'hj₀_lt) = (v 1 - u 1) * (h (R[j₀]'hj₀_lt) - h u) - ((R[j₀]'hj₀_lt) 1 - u 1) * (h v - h u) := by
        dsimp only [h]; unfold cross2; ring
      rw [hu_h, hv_h] at h1 h2
      linear_combination h (R[j₀]'hj₀_lt) * h1 - h q * h2
    have hsq : ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * (cross2 u v q * h (R[j₀]'hj₀_lt) - cross2 u v (R[j₀]'hj₀_lt) * h q) = 0 := by
      linear_combination (B 0 - A 0) * hx + (B 1 - A 1) * hy
    have h0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hAB_pos)
    linarith
  have hv_eq_R0 : cross2 A B (R[0]'(by omega)) = 0 → v = R[0]'(by omega) := by
    intro h0; dsimp only [v, t₂, h]; rw [h0, zero_sub, div_self (by linarith)]; simp
  have hu_eq_Rs : cross2 A B (R[s]'(by omega)) = 0 → u = R[s]'(by omega) := by
    intro h0; dsimp only [u, t₁, h]; rw [h0, zero_div]; simp
  have ht1_pos_of : (0 : ℝ) < cross2 A B (R[s]'(by omega)) → (0 : ℝ) < t₁ := fun hsp =>
    div_pos hsp (by linarith)
  have ht2_lt_of : (0 : ℝ) < cross2 A B (R[0]'(by omega)) → t₂ < 1 := fun h0p => by
    dsimp only [t₂, h]; rw [div_lt_one (by linarith)]; linarith
  have huv_pos_of : ∀ q : Pt, (0 : ℝ) < cross2 A B q → (0 : ℝ) < cross2 u v q := fun q hq => by
    have hp := huv_prop q; nlinarith only [hp, hj₀_pos, huv_pos_j₀, hq]
  have huv_nn_of : ∀ q : Pt, (0 : ℝ) ≤ cross2 A B q → (0 : ℝ) ≤ cross2 u v q := fun q hq => by
    have hp := huv_prop q; nlinarith only [hp, hj₀_pos, huv_pos_j₀, hq]
  have hP'len_ge3 : 3 ≤ (clippedList R A B u v s (by omega) (by omega)).length := by
    unfold clippedList
    rw [List.length_append, List.length_append, List.length_take]
    by_cases hs0 : s = 0
    · have hj00 : j₀ = 0 := by omega
      have h0p : (0 : ℝ) < cross2 A B (R[0]'(by omega)) := by
        rw [← show R[j₀]'hj₀_lt = R[0]'(by omega) from list_get_eq hj00]; exact hj₀_pos
      have hsp : (0 : ℝ) < cross2 A B (R[s]'(by omega)) := by
        rw [show R[s]'(by omega) = R[0]'(by omega) from list_get_eq hs0]; exact h0p
      simp only [h0p, hsp, ↓reduceIte, List.length_singleton]; omega
    · by_cases hs1 : s = 1
      · have hjc : j₀ = 0 ∨ j₀ = 1 := by omega
        rcases hjc with h0 | h1
        · have h0p : (0 : ℝ) < cross2 A B (R[0]'(by omega)) := by
            rw [← show R[j₀]'hj₀_lt = R[0]'(by omega) from list_get_eq h0]; exact hj₀_pos
          simp only [h0p, ↓reduceIte, List.length_singleton]; split_ifs <;> simp <;> omega
        · have hsp : (0 : ℝ) < cross2 A B (R[s]'(by omega)) := by
            rw [← show R[j₀]'hj₀_lt = R[s]'(by omega) from list_get_eq (by omega)]; exact hj₀_pos
          simp only [hsp, ↓reduceIte, List.length_singleton]; split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
  have ⟨hP'_cvx, hP'_hull⟩ := clip_rot_hull_cvx hR hs_lt hR0_nn hs_nn hall_le_s hmid_pos
    rfl rfl ht1_0 ht1_1 ht2_0 ht2_1 hu_h hv_h hv_eq_R0 hu_eq_Rs ht1_pos_of ht2_lt_of
    huv_pos_of huv_nn_of hP'len_ge3
  have ⟨harea_le, hper_le⟩ := clip_rot_area_perim hR hs_lt hR0_nn hs_nn
    rfl rfl ht1_0 ht1_1 ht2_0 ht2_1 hv_eq_R0 hu_eq_Rs hP'len_ge3
  exact ⟨clippedList R A B u v s (by omega) (by omega), hP'_cvx, hP'_hull, harea_le, hper_le⟩

/-- Clipping a `ConvexPoly P` to a closed half-plane `H = {x | 0 ≤ cross2 A B x}` (containing a
`ConvexPoly Q ⊆ convexHull P ∩ H`) yields a `ConvexPoly P'` with
`convexHull P' = convexHull P ∩ H`, `polySignedArea P' ≤ polySignedArea P`, and
`polyPerim P' ≤ polyPerim P`! -/
lemma clip_convexPoly_halfplane {P Q : List Pt} (hP : ConvexPoly P) (hQ : ConvexPoly Q)
    {A B : Pt}
    (hQsub : (Q.toFinset : Set Pt) ⊆ convexHull ℝ (P.toFinset : Set Pt) ∩ {x : Pt | 0 ≤ cross2 A B x}) :
    ∃ P' : List Pt, ConvexPoly P' ∧
      convexHull ℝ (P'.toFinset : Set Pt) =
        convexHull ℝ (P.toFinset : Set Pt) ∩ {x : Pt | 0 ≤ cross2 A B x} ∧
      polySignedArea P' ≤ polySignedArea P ∧
      polyPerim P' ≤ polyPerim P := by
  have hm := hP.len_ge
  let h : Pt → ℝ := fun x => cross2 A B x
  have h_aff : ∀ (u v : Pt) (t : ℝ), h ((1 - t) • u + t • v) = (1 - t) * h u + t * h v := by
    intro u v t; dsimp only [h]; unfold cross2
    change (B 0 - A 0) * (((1 - t) * u 1 + t * v 1) - A 1) -
      (B 1 - A 1) * (((1 - t) * u 0 + t * v 0) - A 0) = _
    ring
  have hH_cvx : Convex ℝ {x : Pt | 0 ≤ h x} := by
    rintro u hu v hv α β hα hβ hαβ
    change 0 ≤ h u at hu; change 0 ≤ h v at hv
    change 0 ≤ h (α • u + β • v)
    have : α = 1 - β := by linarith
    subst this; rw [h_aff]; nlinarith only [hα, hβ, hu, hv]
  by_cases hall : ∀ i : Fin P.length, 0 ≤ h P[i]
  · refine ⟨P, hP, ?_, le_rfl, le_rfl⟩
    apply Set.Subset.antisymm
    · exact Set.subset_inter Set.Subset.rfl (convexHull_min (fun x hx => by
        rw [Finset.mem_coe, List.mem_toFinset] at hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact hall ⟨i, hi⟩) hH_cvx)
    · exact Set.inter_subset_left
  push Not at hall
  obtain ⟨i_neg, hineg⟩ := hall
  have hex_pos : ∃ j : Fin P.length, 0 < h P[j] := by
    by_contra hnopos; push Not at hnopos
    have hP_le0 : convexHull ℝ (P.toFinset : Set Pt) ⊆ {x : Pt | h x ≤ 0} := by
      apply convexHull_min
      · intro x hx; rw [Finset.mem_coe, List.mem_toFinset] at hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact hnopos ⟨j, hj⟩
      · rintro u hu v hv α β hα hβ hαβ
        change h u ≤ 0 at hu; change h v ≤ 0 at hv
        change h (α • u + β • v) ≤ 0
        have : α = 1 - β := by linarith
        subst this; rw [h_aff]; nlinarith only [hα, hβ, hu, hv]
    have hQ0 : ∀ j : Fin Q.length, h Q[j] = 0 := fun j => by
      have hmem := hQsub (List.mem_toFinset.mpr (List.getElem_mem j.isLt))
      exact le_antisymm (hP_le0 hmem.1) hmem.2
    have hAB_ne : A ≠ B := fun heq => by
      subst heq; have : h P[i_neg] = 0 := by dsimp only [h]; unfold cross2; ring
      linarith
    have hmQ := hQ.len_ge
    set q0 := Q[0]'(by omega); set q1 := Q[1]'(by omega); set q2 := Q[2]'(by omega)
    have hq0 : h q0 = 0 := hQ0 ⟨0, by omega⟩
    have hq1 : h q1 = 0 := hQ0 ⟨1, by omega⟩
    have hq2 : h q2 = 0 := hQ0 ⟨2, by omega⟩
    have hcrQ : 0 < cross2 q0 q1 q2 :=
      hQ.ccw_triples ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (show (0 : ℕ) < 1 by omega) (show (1 : ℕ) < 2 by omega)
    have hzero : ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * cross2 q0 q1 q2 = 0 := by
      have hx : (B 0 - A 0) * cross2 q0 q1 q2 =
          (q1 0 - q0 0) * (h q2 - h q0) - (q2 0 - q0 0) * (h q1 - h q0) := by
        dsimp only [h]; unfold cross2; ring
      have hy : (B 1 - A 1) * cross2 q0 q1 q2 =
          (q1 1 - q0 1) * (h q2 - h q0) - (q2 1 - q0 1) * (h q1 - h q0) := by
        dsimp only [h]; unfold cross2; ring
      rw [hq0, hq1, hq2, sub_self, mul_zero, mul_zero, sub_self] at hx hy
      linear_combination (B 0 - A 0) * hx + (B 1 - A 1) * hy
    have hAB_pos : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
      by_contra hle; push Not at hle
      apply hAB_ne; apply pt_ext
      · nlinarith only [hle, sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
      · nlinarith only [hle, sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
    nlinarith only [hzero, hAB_pos, hcrQ]
  obtain ⟨j_pos, hjpos⟩ := hex_pos
  have hex_trans : ∃ t : Fin P.length, h P[t] < 0 ∧ 0 ≤ h P[nextFin t] := by
    by_contra hnone; push Not at hnone
    have hall_neg : ∀ r : ℕ, h (P[(i_neg.val + r) % P.length]'(Nat.mod_lt _ (by omega))) < 0 := by
      intro r; induction r with
      | zero =>
        rw [show P[(i_neg.val + 0) % P.length]'(Nat.mod_lt _ (by omega)) = P[i_neg] from
          list_get_eq (by rw [add_zero, Nat.mod_eq_of_lt i_neg.isLt])]
        exact hineg
      | succ r ih =>
        have hstep := hnone ⟨(i_neg.val + r) % P.length, Nat.mod_lt _ (by omega)⟩ ih
        have hn : (nextFin ⟨(i_neg.val + r) % P.length, Nat.mod_lt _ (by omega)⟩ : Fin P.length).val =
            (i_neg.val + (r + 1)) % P.length := by
          dsimp only [nextFin]
          rw [Nat.ModEq.add_right 1 (Nat.mod_modEq (i_neg.val + r) P.length),
              show i_neg.val + r + 1 = i_neg.val + (r + 1) by omega]
        rw [show P[(i_neg.val + (r + 1)) % P.length]'(Nat.mod_lt _ (by omega)) =
          P[nextFin ⟨(i_neg.val + r) % P.length, Nat.mod_lt _ (by omega)⟩] from list_get_eq hn.symm]
        exact hstep
    have h' := hall_neg ((j_pos.val + P.length - i_neg.val) % P.length)
    have hid : (i_neg.val + (j_pos.val + P.length - i_neg.val) % P.length) % P.length = j_pos.val := by
      rw [Nat.ModEq.add_left i_neg.val (Nat.mod_modEq (j_pos.val + P.length - i_neg.val) P.length),
          show i_neg.val + (j_pos.val + P.length - i_neg.val) = j_pos.val + P.length by have := i_neg.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j_pos.isLt]
    rw [show P[(i_neg.val + (j_pos.val + P.length - i_neg.val) % P.length) % P.length]'(Nat.mod_lt _ (by omega)) =
      P[j_pos] from list_get_eq hid] at h'
    linarith
  obtain ⟨t₀, ht₀_neg, ht₀_nn⟩ := hex_trans
  have hR : ConvexPoly (rotateList P (nextFin t₀).val) := hP.rotate (nextFin t₀).val
  have hRlen : (rotateList P (nextFin t₀).val).length = P.length := rotateList_length P (nextFin t₀).val
  have hRto : (rotateList P (nextFin t₀).val).toFinset = P.toFinset := rotateList_toFinset P (nextFin t₀).val
  have hRarea : polySignedArea (rotateList P (nextFin t₀).val) = polySignedArea P := polySignedArea_rotate P (nextFin t₀).val
  have hRper : polyPerim (rotateList P (nextFin t₀).val) = polyPerim P := polyPerim_rotate P (nextFin t₀).val
  have hR0_nn : 0 ≤ cross2 A B ((rotateList P (nextFin t₀).val)[0]'(by omega)) := by
    rw [rotateList_getElem]
    rw [show P[(0 + (nextFin t₀).val) % P.length]'_ = P[nextFin t₀] from
      list_get_eq (by rw [zero_add, Nat.mod_eq_of_lt (nextFin t₀).isLt])]
    exact ht₀_nn
  have hRm1_neg : cross2 A B ((rotateList P (nextFin t₀).val)[(rotateList P (nextFin t₀).val).length - 1]'(by omega)) < 0 := by
    rw [rotateList_getElem]
    have hid : ((rotateList P (nextFin t₀).val).length - 1 + (nextFin t₀).val) % P.length = t₀.val := by
      rw [hRlen]; dsimp only [nextFin]
      rw [Nat.ModEq.add_left (P.length - 1) (Nat.mod_modEq (t₀.val + 1) P.length),
          show P.length - 1 + (t₀.val + 1) = t₀.val + P.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
    rw [show P[((rotateList P (nextFin t₀).val).length - 1 + (nextFin t₀).val) % P.length]'_ = P[t₀] from
      list_get_eq hid]
    exact ht₀_neg
  have hex_Rpos : ∃ j : Fin (rotateList P (nextFin t₀).val).length, 0 < cross2 A B (rotateList P (nextFin t₀).val)[j] := by
    have hjp_in : P[j_pos] ∈ rotateList P (nextFin t₀).val :=
      List.mem_toFinset.mp (hRto.symm ▸ List.mem_toFinset.mpr (List.getElem_mem _))
    obtain ⟨j, hj, hRj⟩ := List.getElem_of_mem hjp_in
    exact ⟨⟨j, hj⟩, by change 0 < cross2 A B ((rotateList P (nextFin t₀).val)[j]'hj); rw [hRj]; exact hjpos⟩
  obtain ⟨P', hP'_cvx, hP'_hull, harea_le, hper_le⟩ :=
    clip_convexPoly_halfplane_rotated hR hR0_nn hRm1_neg hex_Rpos
  exact ⟨P', hP'_cvx, by rw [hP'_hull, hRto], by linarith, by linarith⟩

/-- Monotonicity of area and perimeter for nested `ConvexPoly`s: if `Q ⊆ convexHull P`, then
`polySignedArea Q ≤ polySignedArea P` and `polyPerim Q ≤ polyPerim P`! -/
theorem convexPoly_mono_area_perim {P Q : List Pt} (hP : ConvexPoly P) (hQ : ConvexPoly Q)
    (hsub : (Q.toFinset : Set Pt) ⊆ convexHull ℝ (P.toFinset : Set Pt)) :
    polySignedArea Q ≤ polySignedArea P ∧ polyPerim Q ≤ polyPerim P := by
  -- Clip `P` iteratively by the first `r` half-planes of `Q` (`r = 0, ..., Q.length`)!
  have hclip : ∀ r : ℕ, r ≤ Q.length →
      ∃ R : List Pt, ConvexPoly R ∧
        convexHull ℝ (R.toFinset : Set Pt) =
          convexHull ℝ (P.toFinset : Set Pt) ∩
            {x : Pt | ∀ (i : Fin Q.length), i.val < r → 0 ≤ cross2 Q[i] Q[nextFin i] x} ∧
        polySignedArea R ≤ polySignedArea P ∧
        polyPerim R ≤ polyPerim P := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨P, hP, ?_, le_rfl, le_rfl⟩
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.not_lt_zero, IsEmpty.forall_iff,
        implies_true, and_true]
    | succ r ih =>
      intro hr
      obtain ⟨R, hR, hRhull, hRarea, hRper⟩ := ih (by omega)
      let ri : Fin Q.length := ⟨r, by omega⟩
      have hQ_in : (Q.toFinset : Set Pt) ⊆
          convexHull ℝ (R.toFinset : Set Pt) ∩ {x : Pt | 0 ≤ cross2 Q[ri] Q[nextFin ri] x} := by
        intro x hx
        have hxQ : x ∈ convexHull ℝ (Q.toFinset : Set Pt) := subset_convexHull ℝ _ hx
        have hxH : ∀ i : Fin Q.length, 0 ≤ cross2 Q[i] Q[nextFin i] x := (hQ.mem_convexHull_iff x).mp hxQ
        refine ⟨?_, hxH ri⟩
        rw [hRhull]
        exact ⟨hsub hx, fun i _ => hxH i⟩
      obtain ⟨R', hR', hR'hull, hR'area, hR'per⟩ := clip_convexPoly_halfplane hR hQ hQ_in
      refine ⟨R', hR', ?_, le_trans hR'area hRarea, le_trans hR'per hRper⟩
      rw [hR'hull, hRhull]
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hxP, hlt⟩, hcur⟩
        refine ⟨hxP, fun i hi => ?_⟩
        by_cases heq : i.val = r
        · have : i = ri := Fin.ext heq; simpa only [this] using hcur
        · exact hlt i (by omega)
      · rintro ⟨hxP, hall⟩
        exact ⟨⟨hxP, fun i hi => hall i (by omega)⟩, hall ri (show ri.val < r + 1 by dsimp only [ri]; omega)⟩
  obtain ⟨R, hR, hRhull, hRarea, hRper⟩ := hclip Q.length le_rfl
  have hRQ_hull : convexHull ℝ (R.toFinset : Set Pt) = convexHull ℝ (Q.toFinset : Set Pt) := by
    rw [hRhull]
    apply Set.Subset.antisymm
    · intro x ⟨_, hx⟩
      exact (hQ.mem_convexHull_iff x).mpr (fun i => hx i i.isLt)
    · intro x hx
      exact ⟨convexHull_min hsub (convex_convexHull ℝ _) hx,
        fun i _ => (hQ.mem_convexHull_iff x).mp hx i⟩
  have ⟨hAe, hPe⟩ := hR.eq_area_perim_of_same_hull hQ hRQ_hull
  exact ⟨by linarith, by linarith⟩

/-! ### Oler's Theorem for Convex Polygons (Theorem 2.2 / `known:convex`) -/

/-- Theorem 2.2 (`known:convex`): for ANY `ConvexPoly P` and ANY finite unit-separated point
set `S ⊆ convexHull P`,
`(S.card : ℝ) ≤ (2 / √3) * polySignedArea P + (1 / 2) * polyPerim P + 1`! -/
theorem convex_oler_poly {P : List Pt} (hP : ConvexPoly P) {S : Finset Pt}
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hS : (S : Set Pt) ⊆ convexHull ℝ (P.toFinset : Set Pt)) :
    (S.card : ℝ) ≤ (2 / Real.sqrt 3) * polySignedArea P + (1 / 2) * polyPerim P + 1 := by
  have hApos := hP.area_pos
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hPnn : 0 ≤ polyPerim P := Finset.sum_nonneg fun _ _ => dist_nonneg
  by_cases hnc : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, cross2 a b c ≠ 0
  · -- Noncollinear case: triangulate `convexHull S`, apply `DiskTri.oler_bound`, and clip `P` down to `Q`!
    obtain ⟨Q, hQ, hQsub, hQhull⟩ := exists_convex_hull_poly hnc
    obtain ⟨K₀, _, hreg₀, harea₀, hper₀⟩ := hQ.toDiskTri
    have hSreg : ∀ p ∈ S, p ∈ K₀.region := fun p hp => by
      rw [hreg₀, hQhull]; exact subset_convexHull ℝ _ hp
    obtain ⟨K₁, _, harea₁, hper₁, _⟩ := insert_finset_into_diskTri K₀ hQsub hSreg
    have holer := K₁.oler_bound hsep
    rw [harea₁, hper₁, harea₀, hper₀] at holer
    have hQ_in_P : (Q.toFinset : Set Pt) ⊆ convexHull ℝ (P.toFinset : Set Pt) :=
      Set.Subset.trans (by intro x hx; exact hQsub hx) hS
    have ⟨hAmono, hPmono⟩ := convexPoly_mono_area_perim hP hQ hQ_in_P
    have hcoeff : (1 / 2 : ℝ) * (4 * polySignedArea Q / Real.sqrt 3) = (2 / Real.sqrt 3) * polySignedArea Q := by ring
    rw [hcoeff] at holer
    have h23 : 0 < 2 / Real.sqrt 3 := by positivity
    nlinarith only [holer, hAmono, hPmono, h23]
  · -- Collinear case: sort `S` along the line, get `S.card - 1 ≤ dist p_min p_max ≤ polyPerim P / 2`!
    push Not at hnc
    by_cases hcard : S.card ≤ 1
    · have hc1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      have hterm : 0 ≤ (2 / Real.sqrt 3) * polySignedArea P := by positivity
      linarith
    · push Not at hcard
      obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp hcard
      have hba_pos : 0 < dist a b := dist_pos.mpr hab
      -- Project `S` onto unit direction `u = (b - a) / dist a b`:
      let proj : Pt → ℝ := fun x =>
        ((b 0 - a 0) * (x 0 - a 0) + (b 1 - a 1) * (x 1 - a 1)) / dist a b
      -- For collinear points `x, y ∈ S`, `|proj x - proj y| = dist x y`!
      have hproj_dist : ∀ x ∈ S, ∀ y ∈ S, |proj x - proj y| = dist x y := by
        intro x hx y hy
        have hcx := hnc a haS b hbS x hx
        have hcy := hnc a haS b hbS y hy
        have hd_ne : dist a b ≠ 0 := ne_of_gt hba_pos
        have hsq_ab : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = (dist a b) ^ 2 := by
          rw [← distSq_eq_dist_sq]; unfold distSq; ring
        have hsq_xy : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (dist x y) ^ 2 := by
          rw [← distSq_eq_dist_sq]; unfold distSq; ring
        have hsq_proj : (proj x - proj y) ^ 2 = (dist x y) ^ 2 := by
          have hid : ((b 0 - a 0) * (x 0 - y 0) + (b 1 - a 1) * (x 1 - y 1)) ^ 2 +
              (cross2 a b x - cross2 a b y) ^ 2 =
              ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
            unfold cross2; ring
          rw [hcx, hcy, sub_self, zero_pow (by norm_num), add_zero, hsq_ab, hsq_xy] at hid
          dsimp only [proj]
          rw [show ((b 0 - a 0) * (x 0 - a 0) + (b 1 - a 1) * (x 1 - a 1)) / dist a b -
              ((b 0 - a 0) * (y 0 - a 0) + (b 1 - a 1) * (y 1 - a 1)) / dist a b =
              ((b 0 - a 0) * (x 0 - y 0) + (b 1 - a 1) * (x 1 - y 1)) / dist a b by ring]
          rw [div_pow, hid, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd_ne)]
        have h1 : |proj x - proj y| ^ 2 = (dist x y) ^ 2 := by rw [sq_abs, hsq_proj]
        have h2 : |proj x - proj y| = dist x y ∨ |proj x - proj y| = -dist x y := sq_eq_sq_iff_eq_or_eq_neg.mp h1
        rcases h2 with h | h
        · exact h
        · have := abs_nonneg (proj x - proj y); have := dist_nonneg (x := x) (y := y); linarith
      -- Sort `T := S.image proj : Finset ℝ` by `(· ≤ ·)`:
      have hinj_proj : Set.InjOn proj (S : Set Pt) := by
        intro x hx y hy hxy
        have hd0 : dist x y = 0 := by rw [← hproj_dist x hx y hy, hxy, sub_self, abs_zero]
        exact dist_eq_zero.mp hd0
      let T : Finset ℝ := S.image proj
      have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj_proj
      let L : List ℝ := T.sort (· ≤ ·)
      have hLlen : L.length = S.card := (Finset.length_sort _).trans hTcard
      have hLmem : ∀ t, t ∈ L ↔ t ∈ T := fun t => Finset.mem_sort _
      have hLnod : L.Nodup := Finset.sort_nodup _ _
      have hLpair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      -- Every consecutive step increases `L` by at least 1!
      have hstep : ∀ i : ℕ, (hi : i + 1 < L.length) → L[i]'(by omega) + 1 ≤ L[i + 1]'hi := by
        intro i hi
        have hle : L[i]'(by omega) ≤ L[i + 1]'hi :=
          List.pairwise_iff_getElem.mp hLpair i (i + 1) (by omega) hi (by omega)
        have hne : L[i]'(by omega) ≠ L[i + 1]'hi := fun h => by
          have hinj : (⟨i, by omega⟩ : Fin L.length) = ⟨i + 1, hi⟩ :=
            (List.nodup_iff_injective_getElem.mp hLnod) h
          have := congrArg Fin.val hinj; dsimp only at this; omega
        obtain ⟨xi, hxiS, hxi⟩ := Finset.mem_image.mp ((hLmem _).mp (List.getElem_mem (n := i) (by omega)))
        obtain ⟨xj, hxjS, hxj⟩ := Finset.mem_image.mp ((hLmem _).mp (List.getElem_mem (n := i + 1) hi))
        have hne_pt : xi ≠ xj := fun heq => hne (by rw [← hxi, ← hxj, heq])
        have hd1 : 1 ≤ dist xi xj := hsep hxiS hxjS hne_pt
        have heq := hproj_dist xi hxiS xj hxjS
        rw [hxi, hxj, abs_of_nonpos (by linarith)] at heq; linarith
      have htele : ∀ k : ℕ, (hk : k < L.length) → L[0]'(by omega) + (k : ℝ) ≤ L[k]'hk := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk; have h1 := ih (by omega); have h2 := hstep k hk; push_cast; linarith
      have hspan := htele (L.length - 1) (by omega)
      obtain ⟨x0, hx0S, hx0⟩ := Finset.mem_image.mp ((hLmem _).mp (List.getElem_mem (n := 0) (by omega)))
      obtain ⟨x1, hx1S, hx1⟩ := Finset.mem_image.mp ((hLmem _).mp (List.getElem_mem (n := L.length - 1) (by omega)))
      have hdist_end : (S.card : ℝ) - 1 ≤ dist x0 x1 := by
        have heq := hproj_dist x0 hx0S x1 hx1S
        have hle : L[0]'(by omega) ≤ L[L.length - 1]'(by omega) := by
          have hnn : (0 : ℝ) ≤ ((L.length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        rw [hx0, hx1, abs_of_nonpos (by linarith)] at heq
        have hcast : ((L.length - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
          rw [hLlen, Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hdiam := hP.dist_le_half_perim (hS hx0S) (hS hx1S)
      have hterm : 0 ≤ (2 / Real.sqrt 3) * polySignedArea P := by positivity
      linarith

/-! ### Explicit standard containers: `stdTri ℓ`, `stdRhom ℓ`, `stdHex ℓ` -/

/-- CCW vertex list of the standard equilateral triangle of side `ℓ`. -/
noncomputable def stdTriPoly (ℓ : ℝ) : List Pt :=
  [stdV0 ℓ, stdV1 ℓ, stdV2 ℓ]

/-- CCW vertex list of the standard 60°–120° rhombus formed by reflecting `stdTri ℓ` across `y = 0`. -/
noncomputable def stdRhomPoly (ℓ : ℝ) : List Pt :=
  [mkPt 0 0, mkPt (ℓ / 2) (-ℓ * Real.sqrt 3 / 2), mkPt ℓ 0, mkPt (ℓ / 2) (ℓ * Real.sqrt 3 / 2)]

/-- Standard closed 60°–120° rhombus of side `ℓ`. -/
noncomputable def stdRhom (ℓ : ℝ) : Set Pt := convexHull ℝ ((stdRhomPoly ℓ).toFinset : Set Pt)

/-- CCW vertex list of the standard regular hexagon of side `ℓ` centered at `(0, 0)`. -/
noncomputable def stdHexPoly (ℓ : ℝ) : List Pt :=
  [mkPt ℓ 0, mkPt (ℓ / 2) (ℓ * Real.sqrt 3 / 2), mkPt (-ℓ / 2) (ℓ * Real.sqrt 3 / 2),
   mkPt (-ℓ) 0, mkPt (-ℓ / 2) (-ℓ * Real.sqrt 3 / 2), mkPt (ℓ / 2) (-ℓ * Real.sqrt 3 / 2)]

/-- Standard closed regular hexagon of side `ℓ` centered at `(0, 0)`. -/
noncomputable def stdHex (ℓ : ℝ) : Set Pt := convexHull ℝ ((stdHexPoly ℓ).toFinset : Set Pt)

/-- Helper: `dist (mkPt x1 y1) (mkPt x2 y2) = Real.sqrt ((x1 - x2)^2 + (y1 - y2)^2)`. -/
lemma dist_mkPt (x1 y1 x2 y2 : ℝ) :
    dist (mkPt x1 y1) (mkPt x2 y2) = Real.sqrt ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, ← distSq_eq_dist_sq]
  unfold distSq; simp only [mkPt_zero, mkPt_one]

/-- Helper: `cross2 (mkPt x1 y1) (mkPt x2 y2) (mkPt x3 y3)`. -/
lemma cross2_mkPt (x1 y1 x2 y2 x3 y3 : ℝ) :
    cross2 (mkPt x1 y1) (mkPt x2 y2) (mkPt x3 y3) =
      (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) := by
  unfold cross2; simp only [mkPt_zero, mkPt_one]

/-- Oler's theorem for `stdTri ℓ`: `2 * S.card ≤ ℓ^2 + 3 * ℓ + 2` (i.e. `S.card ≤ ℓ^2/2 + 3ℓ/2 + 1`). -/
theorem convex_oler_stdTri {ℓ : ℝ} (hℓ : 0 < ℓ) {S : Finset Pt}
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hS : (S : Set Pt) ⊆ stdTri ℓ) :
    (S.card : ℝ) ≤ ℓ ^ 2 / 2 + 3 * ℓ / 2 + 1 := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 * ℓ ^ 2 := by positivity
  have hP : ConvexPoly (stdTriPoly ℓ) := by
    refine ⟨by simp [stdTriPoly], ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro a b heq
      apply Fin.ext
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      simp only [stdTriPoly, List.length_cons, List.length_nil] at ha hb
      have h0 := congrArg (fun p : Pt => p 0) heq
      have h1 := congrArg (fun p : Pt => p 1) heq
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
        first | rfl | (simp only [stdTriPoly, stdV0, stdV1, stdV2, List.getElem_cons_zero,
          List.getElem_cons_succ, mkPt_zero, mkPt_one] at h0 h1; nlinarith)
    · intro i j k hij hjk
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
      simp only [stdTriPoly, List.length_cons, List.length_nil] at hi hj hk
      dsimp only at hij hjk
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      have hk2 : k = 2 := by omega
      subst hi0 hj1 hk2
      change 0 < cross2 (stdTriPoly ℓ)[0] (stdTriPoly ℓ)[1] (stdTriPoly ℓ)[2]
      simp only [stdTriPoly, stdV0, stdV1, stdV2, List.getElem_cons_zero, List.getElem_cons_succ, cross2_mkPt]
      ring_nf at hpos3 ⊢; linarith
  have hhull : convexHull ℝ ((stdTriPoly ℓ).toFinset : Set Pt) = stdTri ℓ := by
    rw [stdTri_eq_convexHull hℓ]; congr 1; ext x; simp [stdTriPoly]
  have harea : polySignedArea (stdTriPoly ℓ) = ℓ ^ 2 * Real.sqrt 3 / 4 := by
    unfold polySignedArea
    have hsum : ∑ i : Fin (stdTriPoly ℓ).length,
        ((stdTriPoly ℓ)[i] 0 * (stdTriPoly ℓ)[nextFin i] 1 -
         (stdTriPoly ℓ)[i] 1 * (stdTriPoly ℓ)[nextFin i] 0) =
      ∑ i : Fin 3,
        (((stdTriPoly ℓ)[i.val]'i.isLt) 0 *
         ((stdTriPoly ℓ)[(i.val + 1) % 3]'(Nat.mod_lt _ (by omega))) 1 -
         ((stdTriPoly ℓ)[i.val]'i.isLt) 1 *
         ((stdTriPoly ℓ)[(i.val + 1) % 3]'(Nat.mod_lt _ (by omega))) 0) := rfl
    rw [hsum, Fin.sum_univ_three]
    simp only [stdTriPoly, stdV0, stdV1, stdV2, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceAdd, Nat.reduceMod, List.getElem_cons_zero, List.getElem_cons_succ, mkPt_zero, mkPt_one]
    ring
  have hper : polyPerim (stdTriPoly ℓ) = 3 * ℓ := by
    unfold polyPerim
    have hsum : ∑ i : Fin (stdTriPoly ℓ).length, dist (stdTriPoly ℓ)[i] (stdTriPoly ℓ)[nextFin i] =
      ∑ i : Fin 3, dist ((stdTriPoly ℓ)[i.val]'i.isLt)
        ((stdTriPoly ℓ)[(i.val + 1) % 3]'(Nat.mod_lt _ (by omega))) := rfl
    rw [hsum, Fin.sum_univ_three]
    simp only [stdTriPoly, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceAdd, Nat.reduceMod, List.getElem_cons_zero, List.getElem_cons_succ]
    have hd01 : dist (stdV0 ℓ) (stdV1 ℓ) = ℓ := by
      unfold stdV0 stdV1; rw [dist_mkPt]
      have : (0 - ℓ) ^ 2 + (0 - 0) ^ 2 = ℓ ^ 2 := by ring
      rw [this, Real.sqrt_sq (le_of_lt hℓ)]
    have hd12 : dist (stdV1 ℓ) (stdV2 ℓ) = ℓ := by
      unfold stdV1 stdV2; rw [dist_mkPt]
      have : (ℓ - ℓ / 2) ^ 2 + (0 - ℓ * Real.sqrt 3 / 2) ^ 2 = ℓ ^ 2 := by nlinarith [hsq3_sq]
      rw [this, Real.sqrt_sq (le_of_lt hℓ)]
    have hd20 : dist (stdV2 ℓ) (stdV0 ℓ) = ℓ := by
      unfold stdV2 stdV0; rw [dist_mkPt]
      have : (ℓ / 2 - 0) ^ 2 + (ℓ * Real.sqrt 3 / 2 - 0) ^ 2 = ℓ ^ 2 := by nlinarith [hsq3_sq]
      rw [this, Real.sqrt_sq (le_of_lt hℓ)]
    linarith
  have h := convex_oler_poly hP hsep (by rwa [hhull])
  rw [harea, hper] at h
  have hsimpl : (2 / Real.sqrt 3) * (ℓ ^ 2 * Real.sqrt 3 / 4) = ℓ ^ 2 / 2 := by
    field_simp [ne_of_gt hsq3]; ring
  linarith

/-- Oler's theorem for `stdRhom ℓ`: `S.card ≤ ℓ^2 + 2 * ℓ + 1`. -/
theorem convex_oler_stdRhom {ℓ : ℝ} (hℓ : 0 < ℓ) {S : Finset Pt}
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hS : (S : Set Pt) ⊆ stdRhom ℓ) :
    (S.card : ℝ) ≤ ℓ ^ 2 + 2 * ℓ + 1 := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 * ℓ ^ 2 := by positivity
  have hP : ConvexPoly (stdRhomPoly ℓ) := by
    refine ⟨by simp [stdRhomPoly], ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro a b heq
      apply Fin.ext
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      simp only [stdRhomPoly, List.length_cons, List.length_nil] at ha hb
      have h0 := congrArg (fun p : Pt => p 0) heq
      have h1 := congrArg (fun p : Pt => p 1) heq
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [stdRhomPoly, List.getElem_cons_zero, List.getElem_cons_succ,
          mkPt_zero, mkPt_one] at h0 h1; nlinarith)
    · intro i j k hij hjk
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
      simp only [stdRhomPoly, List.length_cons, List.length_nil] at hi hj hk
      dsimp only at hij hjk
      have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
          (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (simp only [Fin.getElem_fin];
         simp only [stdRhomPoly, List.getElem_cons_zero, List.getElem_cons_succ, cross2_mkPt];
         ring_nf at hpos3 ⊢; linarith)
  have harea : polySignedArea (stdRhomPoly ℓ) = ℓ ^ 2 * Real.sqrt 3 / 2 := by
    unfold polySignedArea
    have hsum : ∑ i : Fin (stdRhomPoly ℓ).length,
        ((stdRhomPoly ℓ)[i] 0 * (stdRhomPoly ℓ)[nextFin i] 1 -
         (stdRhomPoly ℓ)[i] 1 * (stdRhomPoly ℓ)[nextFin i] 0) =
      ∑ i : Fin 4,
        (((stdRhomPoly ℓ)[i.val]'i.isLt) 0 *
         ((stdRhomPoly ℓ)[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega))) 1 -
         ((stdRhomPoly ℓ)[i.val]'i.isLt) 1 *
         ((stdRhomPoly ℓ)[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega))) 0) := rfl
    rw [hsum, Fin.sum_univ_four]
    simp only [stdRhomPoly, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.reduceAdd, Nat.reduceMod,
      List.getElem_cons_zero, List.getElem_cons_succ, mkPt_zero, mkPt_one]
    ring
  have hper : polyPerim (stdRhomPoly ℓ) = 4 * ℓ := by
    unfold polyPerim
    have hsum : ∑ i : Fin (stdRhomPoly ℓ).length, dist (stdRhomPoly ℓ)[i] (stdRhomPoly ℓ)[nextFin i] =
      ∑ i : Fin 4, dist ((stdRhomPoly ℓ)[i.val]'i.isLt)
        ((stdRhomPoly ℓ)[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega))) := rfl
    rw [hsum, Fin.sum_univ_four]
    simp only [stdRhomPoly, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.reduceAdd, Nat.reduceMod,
      List.getElem_cons_zero, List.getElem_cons_succ]
    have hd : ∀ a b c d : ℝ, (a - c) ^ 2 + (b - d) ^ 2 = ℓ ^ 2 → dist (mkPt a b) (mkPt c d) = ℓ := by
      intro a b c d heq; rw [dist_mkPt, heq, Real.sqrt_sq (le_of_lt hℓ)]
    rw [hd _ _ _ _ (by nlinarith [hsq3_sq]), hd _ _ _ _ (by nlinarith [hsq3_sq]),
        hd _ _ _ _ (by nlinarith [hsq3_sq]), hd _ _ _ _ (by nlinarith [hsq3_sq])]; ring
  have h := convex_oler_poly hP hsep hS
  rw [harea, hper] at h
  have hsimpl : (2 / Real.sqrt 3) * (ℓ ^ 2 * Real.sqrt 3 / 2) = ℓ ^ 2 := by
    field_simp [ne_of_gt hsq3]
  linarith

/-- Oler's theorem for `stdHex ℓ`: `S.card ≤ 3 * ℓ^2 + 3 * ℓ + 1`. -/
theorem convex_oler_stdHex {ℓ : ℝ} (hℓ : 0 < ℓ) {S : Finset Pt}
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hS : (S : Set Pt) ⊆ stdHex ℓ) :
    (S.card : ℝ) ≤ 3 * ℓ ^ 2 + 3 * ℓ + 1 := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 * ℓ ^ 2 := by positivity
  have hP : ConvexPoly (stdHexPoly ℓ) := by
    refine ⟨by simp [stdHexPoly], ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro a b heq
      apply Fin.ext
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      simp only [stdHexPoly, List.length_cons, List.length_nil] at ha hb
      have h0 := congrArg (fun p : Pt => p 0) heq
      have h1 := congrArg (fun p : Pt => p 1) heq
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
      rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [stdHexPoly, List.getElem_cons_zero, List.getElem_cons_succ, mkPt_zero, mkPt_one] at h0 h1; nlinarith)
    · intro i j k hij hjk
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
      simp only [stdHexPoly, List.length_cons, List.length_nil] at hi hj hk
      dsimp only at hij hjk
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have hk' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl | rfl <;>
        first
        | omega
        | (simp only [Fin.getElem_fin];
           simp only [stdHexPoly, List.getElem_cons_zero, List.getElem_cons_succ, cross2_mkPt];
           ring_nf at hpos3 ⊢; linarith)
  have harea : polySignedArea (stdHexPoly ℓ) = 3 * ℓ ^ 2 * Real.sqrt 3 / 2 := by
    unfold polySignedArea
    have hsum : ∑ i : Fin (stdHexPoly ℓ).length,
        ((stdHexPoly ℓ)[i] 0 * (stdHexPoly ℓ)[nextFin i] 1 -
         (stdHexPoly ℓ)[i] 1 * (stdHexPoly ℓ)[nextFin i] 0) =
      ∑ i : Fin 6,
        (((stdHexPoly ℓ)[i.val]'i.isLt) 0 *
         ((stdHexPoly ℓ)[(i.val + 1) % 6]'(Nat.mod_lt _ (by omega))) 1 -
         ((stdHexPoly ℓ)[i.val]'i.isLt) 1 *
         ((stdHexPoly ℓ)[(i.val + 1) % 6]'(Nat.mod_lt _ (by omega))) 0) := rfl
    rw [hsum, Fin.sum_univ_six]
    simp only [stdHexPoly, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
      show ((5 : Fin 6) : ℕ) = 5 from rfl, Nat.reduceAdd, Nat.reduceMod,
      List.getElem_cons_zero, List.getElem_cons_succ, mkPt_zero, mkPt_one]
    ring
  have hper : polyPerim (stdHexPoly ℓ) = 6 * ℓ := by
    unfold polyPerim
    have hsum : ∑ i : Fin (stdHexPoly ℓ).length, dist (stdHexPoly ℓ)[i] (stdHexPoly ℓ)[nextFin i] =
      ∑ i : Fin 6, dist ((stdHexPoly ℓ)[i.val]'i.isLt)
        ((stdHexPoly ℓ)[(i.val + 1) % 6]'(Nat.mod_lt _ (by omega))) := rfl
    rw [hsum, Fin.sum_univ_six]
    simp only [stdHexPoly, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
      show ((5 : Fin 6) : ℕ) = 5 from rfl, Nat.reduceAdd, Nat.reduceMod,
      List.getElem_cons_zero, List.getElem_cons_succ]
    have hd : ∀ a b c d : ℝ, (a - c) ^ 2 + (b - d) ^ 2 = ℓ ^ 2 → dist (mkPt a b) (mkPt c d) = ℓ := by
      intro a b c d heq; rw [dist_mkPt, heq, Real.sqrt_sq (le_of_lt hℓ)]
    rw [hd _ _ _ _ (by nlinarith [hsq3_sq]), hd _ _ _ _ (by nlinarith [hsq3_sq]),
        hd _ _ _ _ (by nlinarith [hsq3_sq]), hd _ _ _ _ (by nlinarith [hsq3_sq]),
        hd _ _ _ _ (by nlinarith [hsq3_sq]), hd _ _ _ _ (by nlinarith [hsq3_sq])]; ring
  have h := convex_oler_poly hP hsep hS
  rw [harea, hper] at h
  have hsimpl : (2 / Real.sqrt 3) * (3 * ℓ ^ 2 * Real.sqrt 3 / 2) = 3 * ℓ ^ 2 := by
    field_simp [ne_of_gt hsq3]
  linarith

end Conjectures.ArxivProblems.TriangularMinusOneAux
