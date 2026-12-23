import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoBase

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.1 (`ExcessTwoStep`):
- `single_arm_contour_impossible`: no `HomotopyDiskPlane` has exactly 2 exceptional vertices.
- `shortest_path_to_finset`: shortest dart path from a vertex `v ∉ S` to a nonempty vertex finset `S`.
- **Lemma 6.1 (`lemma_concentrated`)**: for `P = 2` with `deg ≥ 4` and `< 4` exceptional vertices,
  the exceptional vertices are uniquely `(8, 5, 5)` with both `deg 5` vertices adjacent to the
  `deg 8` vertex and exactly 4 steps apart in its cyclic link!

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.1.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section SectionSixOneMain

variable {D V : Type*}

/-! ### Part 1: Shortest path to a nonempty finset -/

/-- Shortest dart path from `v ∉ S` to a nonempty `S : Finset V`, hitting `S` only at its endpoint. -/
lemma shortest_path_to_finset (G : HomotopyDiskPlane D V) {S : Finset V} (hS : S.Nonempty)
    {v : V} (hv : v ∉ S) :
    ∃ (w : V) (_ : w ∈ S) (R : List D),
      IsShortestDartPath G.T v w R ∧ ∀ e ∈ R, G.T.vert e ∉ S := by
  have hex : ∀ x ∈ S, ∃ P : List D, IsShortestDartPath G.T v x P := fun x hx =>
    exists_shortest_path_of_homotopy G (fun h => hv (h ▸ hx))
  let distS (x : V) : ℕ := if h : x ∈ S then (hex x h).choose.length else 0
  obtain ⟨w, hwS, hwmin⟩ := Finset.exists_min_image S distS hS
  let R := (hex w hwS).choose
  have hR : IsShortestDartPath G.T v w R := (hex w hwS).choose_spec
  refine ⟨w, hwS, R, hR, fun e he heS => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  by_cases hi0 : i = 0
  · subst hi0; apply hv
    have h0 : G.T.vert (R[0]'hi) = v := hR.2.1
    rwa [← h0]
  · set L := R.take i
    have hLlen : L.length = i := by simp [L]; omega
    have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hLlen; omega
    have hLpath : DartPath G.T L := ⟨hLne, fun ⟨t, ht⟩ => by
      dsimp only; simp only [L, List.getElem_take]; exact hR.1.2 ⟨t, by omega⟩⟩
    have hLs : dartPathStart G.T L hLne = v := by
      unfold dartPathStart; rw [← hR.2.1]; unfold dartPathStart; simp [L]
    have hLe : dartPathEnd G.T L hLne = G.T.vert (R[i]'hi) := by
      unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take]
      have hlen : (R.take i).length - 1 = i - 1 := by rw [List.length_take]; omega
      simp only [hlen]; have h1 := hR.1.2 ⟨i - 1, by omega⟩; dsimp only at h1
      exact h1.trans (by congr 2; omega)
    have hle_min := hwmin (G.T.vert (R[i]'hi)) heS
    simp only [distS, heS, hwS, ↓reduceDIte] at hle_min
    have hshort_u := (hex (G.T.vert (R[i]'hi)) heS).choose_spec.2.2.2 L hLpath hLs hLe
    change R.length ≤ _ at hle_min
    omega

/-! ### Part 2: Impossibility of `≤ 2` exceptional vertices -/

/-- No `HomotopyDiskPlane` has all exceptional (`deg ≠ 6`) vertices contained in a 2-element set
`{O, w}` (with `O ≠ w`). In particular, `(8, 4)` and `(7, 5)` are impossible! -/
theorem single_arm_contour_impossible (G : HomotopyDiskPlane D V)
    (O w : V) (hOw : O ≠ w)
    (honly : ∀ v : V, G.deg v ≠ 6 → v = O ∨ v = w) : False := by
  set T := G.T
  obtain ⟨P, hS⟩ := exists_shortest_path_of_homotopy G hOw
  have hP := hS.1
  have hPs : dartPathStart T P hP.1 = O := hS.2.1
  have hPe : dartPathEnd T P hP.1 = w := hS.2.2.1
  obtain ⟨hP_nod, hP_no_end⟩ := isShortestDartPath_simple hOw hS
  have hP_reg : ∀ i : Fin (P.length - 1), G.deg (T.vert (P[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne
    rcases honly _ hne with hO | hw
    · have hinj := List.nodup_iff_injective_getElem.mp hP_nod
      have := congrArg Fin.val (hinj (a₁ := ⟨i.val + 1, by simp; omega⟩)
        (a₂ := ⟨0, by simp [List.length_pos_of_ne_nil hP.1]⟩) (by simpa [dartPathStart] using hO.trans hPs.symm))
      dsimp only at this; omega
    · exact hP_no_end _ (List.getElem_mem _) hw
  set d₀ := P[0]'(List.length_pos_of_ne_nil hP.1)
  set Cut : Finset D := P.toFinset ∪ P.toFinset.image T.twin
  set V_T : Finset V := (P.map T.vert).toFinset ∪ {w}
  have hP_ne_tw : ∀ e ∈ P, T.twin e ∉ P := by
    intro e he htw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem htw
    have h1 : T.vert (P[j]'hj) = T.head (P[i]'hi) := by rw [hjeq]; rfl
    have h2 : T.head (P[j]'hj) = T.vert (P[i]'hi) := by rw [hjeq]; unfold DartTri.head; rw [T.twin_invol]
    by_cases hil : i + 1 < P.length
    · rw [hP.2 ⟨i, by omega⟩] at h1
      have hinj := List.nodup_iff_injective_getElem.mp hP_nod
      have hj_eq : j = i + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩)
        (a₂ := ⟨i + 1, by simp [hil]⟩) (by simpa using h1))
      by_cases hjl : j + 1 < P.length
      · rw [hP.2 ⟨j, by omega⟩] at h2
        have := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨i, by simp [hi]⟩) (by simpa using h2))
        dsimp only at this; omega
      · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at h2
        change dartPathEnd T P hP.1 = _ at h2; rw [hPe] at h2
        exact hP_no_end _ (List.getElem_mem hi) h2.symm
    · rw [show P[i]'hi = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at h1
      change _ = dartPathEnd T P hP.1 at h1; rw [hPe] at h1
      exact hP_no_end _ (List.getElem_mem hj) h1
  -- `Cut` is a forest:
  have hforest : IsForestDarts T Cut := by
    let idx (k : ℕ) : V := if h : k < P.length then T.vert (P[k]'h) else w
    have hidx_inj : ∀ a b, a ≤ P.length → b ≤ P.length → idx a = idx b → a = b := by
      intro a b ha hb heq
      by_cases hal : a < P.length <;> by_cases hbl : b < P.length
      · simp only [idx, hal, hbl, ↓reduceDIte] at heq
        have hinj := List.nodup_iff_injective_getElem.mp hP_nod
        exact congrArg Fin.val (hinj (a₁ := ⟨a, by simp [hal]⟩) (a₂ := ⟨b, by simp [hbl]⟩) (by simpa using heq))
      · simp only [idx, hal, hbl, ↓reduceDIte] at heq; exact absurd heq (hP_no_end _ (List.getElem_mem hal))
      · simp only [idx, hal, hbl, ↓reduceDIte] at heq; exact absurd heq.symm (hP_no_end _ (List.getElem_mem hbl))
      · omega
    have hhead : ∀ k (hk : k < P.length), T.head (P[k]'hk) = idx (k + 1) := fun k hk => by
      dsimp only [idx]; by_cases hlt : k + 1 < P.length
      · simp only [hlt, ↓reduceDIte]; exact hP.2 ⟨k, by omega⟩
      · simp only [hlt, ↓reduceDIte]
        rw [show P[k]'hk = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]; exact hPe
    have hstep : ∀ d ∈ Cut, ∃ (k : ℕ) (hk : k < P.length),
        ((T.vert d = idx k ∧ T.head d = idx (k + 1) ∧ d = P[k]'hk) ∨
         (T.vert d = idx (k + 1) ∧ T.head d = idx k ∧ d = T.twin (P[k]'hk))) := by
      intro d hd; rcases Finset.mem_union.mp hd with ha | hb
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
        exact ⟨k, hk, Or.inl ⟨by simp [idx, hk], hhead k hk, rfl⟩⟩
      · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
        exact ⟨k, hk, Or.inr ⟨hhead k hk, by unfold DartTri.head; rw [T.twin_invol]; simp [idx, hk], rfl⟩⟩
    intro L hLne hLin hLch hLnb
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
    have hk_ex : ∀ i : Fin L.length, ∃ k ≤ P.length, idx k = T.vert L[i] := fun i => by
      obtain ⟨k, hk, h | h⟩ := hstep L[i] (hLin _ (List.getElem_mem _))
      · exact ⟨k, by omega, h.1.symm⟩
      · exact ⟨k + 1, by omega, h.1.symm⟩
    let K : Fin L.length → ℕ := fun i => (hk_ex i).choose
    have hK_le : ∀ i, K i ≤ P.length := fun i => (hk_ex i).choose_spec.1
    have hK_v : ∀ i, idx (K i) = T.vert L[i] := fun i => (hk_ex i).choose_spec.2
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L.length)) K ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
    let iprev : Fin L.length := ⟨(imax.val + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
    have hnext_iprev : (iprev.val + 1) % L.length = imax.val := by
      dsimp only [iprev]; have hlt := imax.isLt
      by_cases h0 : imax.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length),
            Nat.sub_add_cancel hLpos, Nat.mod_self]
      · rw [show imax.val + L.length - 1 = (imax.val - 1) + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : imax.val - 1 < L.length),
            Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hlt]
    have hL_eq : L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ hLpos) = L[imax] := by congr 1
    let inext : Fin L.length := ⟨(imax.val + 1) % L.length, Nat.mod_lt _ hLpos⟩
    obtain ⟨k1, hk1, h1 | h1⟩ := hstep L[iprev] (hLin _ (List.getElem_mem _))
    · have heq1 : k1 + 1 = K imax := hidx_inj _ _ (by omega) (hK_le imax)
        (h1.2.1.symm.trans ((hLch iprev).trans (by rw [hL_eq, ← hK_v imax])))
      obtain ⟨k2, hk2, h2 | h2⟩ := hstep L[imax] (hLin _ (List.getElem_mem _))
      · have heq2 : k2 = K imax := hidx_inj _ _ (by omega) (hK_le imax) (h2.1.symm.trans (hK_v imax).symm)
        have hhead_nx : idx (k2 + 1) = idx (K inext) := h2.2.1.symm.trans ((hLch imax).trans (hK_v inext).symm)
        have := hidx_inj _ _ (by omega) (hK_le inext) hhead_nx
        have := himax inext (Finset.mem_univ _); omega
      · have heq2 : k2 + 1 = K imax := hidx_inj _ _ (by omega) (hK_le imax) (h2.1.symm.trans (hK_v imax).symm)
        have hk12 : k1 = k2 := by omega
        exact hLnb iprev (hL_eq.trans (by rw [h1.2.2, h2.2.2]; congr 2; exact hk12.symm))
    · have heq1 : k1 + 1 = K iprev := hidx_inj _ _ (by omega) (hK_le iprev) (h1.1.symm.trans (hK_v iprev).symm)
      have heq1' : k1 = K imax := hidx_inj _ _ (by omega) (hK_le imax)
        (h1.2.1.symm.trans ((hLch iprev).trans (by rw [hL_eq, ← hK_v imax])))
      have := himax iprev (Finset.mem_univ _); omega
  have hCut_tw : ∀ d ∈ Cut, T.twin d ∈ Cut := fun d hd => by
    rcases Finset.mem_union.mp hd with ha | hb
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
  have hCut_V : ∀ d ∈ Cut, T.vert d ∈ V_T := fun d hd => by
    rcases Finset.mem_union.mp hd with ha | hb
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp ha)))
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      change T.head (P[k]'hk) ∈ V_T
      by_cases hkl : k + 1 < P.length
      · rw [hP.2 ⟨k, by omega⟩]
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hkl)))
      · rw [show P[k]'hk = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
        change dartPathEnd T P hP.1 ∈ V_T; rw [hPe]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hVT_conn : ∀ α : V → ℤ, (∀ d ∈ Cut, α (T.head d) = α (T.vert d)) → ∃ c : ℤ, ∀ v ∈ V_T, α v = c := by
    intro α hα; refine ⟨α O, fun v hv => ?_⟩
    have hwalk : ∀ k (hk : k < P.length), α (T.vert (P[k]'hk)) = α O := by
      intro k; induction k with
      | zero => intro _; exact congrArg α hPs
      | succ m ih =>
        intro hm
        have hstep := hα (P[m]'(by omega)) (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)))
        rw [hP.2 ⟨m, by omega⟩] at hstep; exact hstep.trans (ih (by omega))
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he; exact hwalk k hk
    · rw [Finset.mem_singleton.mp h2, ← hPe]; unfold dartPathEnd
      rw [List.getLast_eq_getElem]
      have hstep := hα (P[P.length - 1]'(by have := List.length_pos_of_ne_nil hP.1; omega))
        (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)))
      exact hstep.trans (hwalk _ _)
  have hO_in : O ∈ V_T := Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d₀, List.getElem_mem _, hPs⟩))
  have hw_in : w ∈ V_T := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hVT_exc : ∀ v : V, G.deg v ≠ 6 → v ∈ V_T := fun v hv => by
    rcases honly v hv with rfl | rfl <;> assumption
  let vertDarts (v : V) : Finset D := (Finset.range (G.deg v)).image (fun i => T.rotV^[i] (G.exists_dart v).choose)
  set F_star : Finset D := Cut ∪ V_T.biUnion vertDarts ∪ (V_T.biUnion vertDarts).image T.twin
  have hVT_ne : ∀ v ∈ V_T, ∃ d ∈ F_star, T.vert d = v := fun v hv =>
    ⟨(G.exists_dart v).choose, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (G.deg_pos v), rfl⟩⟩)),
      (G.exists_dart v).choose_spec⟩
  obtain ⟨R, DiskD, bdryFrame, frame, hR2, hF0sub, hD_nf, hcard, hfr_nf, hfr_tw, _, hsh⟩ :=
    single_tree_contour_area G F_star Cut V_T hCut_tw hCut_V
      (Finset.subset_union_left.trans Finset.subset_union_left) hVT_conn hVT_exc hVT_ne hforest
  have hVT_int : ∀ v ∈ V_T, ∀ x : D, T.vert x = v → x ∈ DiskD ∧ T.twin x ∈ DiskD := by
    intro v hv x hvx
    obtain ⟨k, hk, hkeq⟩ := G.rotV_trans (G.exists_dart v).choose x ((G.exists_dart v).choose_spec.trans hvx.symm)
    rw [(G.exists_dart v).choose_spec] at hk
    have hxin : x ∈ V_T.biUnion vertDarts :=
      Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hkeq⟩⟩
    exact ⟨hF0sub (Finset.mem_union_left _ (Finset.mem_union_right _ hxin)),
           hF0sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxin))⟩
  have hCut_at_O : ∀ x ∈ Cut, T.vert x = O → x = d₀ := by
    intro x hx hvO; rcases Finset.mem_union.mp hx with ha | hb
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
      have hinj := List.nodup_iff_injective_getElem.mp hP_nod
      have hi0 : i = 0 := congrArg Fin.val (hinj (a₁ := ⟨i, by simp [hi]⟩)
        (a₂ := ⟨0, by simp [List.length_pos_of_ne_nil hP.1]⟩) (by simpa [dartPathStart] using hvO.trans hPs.symm))
      dsimp only [d₀]; congr 1
    · exfalso; rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      change T.head (P[i]'hi) = O at hvO
      by_cases hil : i + 1 < P.length
      · rw [hP.2 ⟨i, by omega⟩] at hvO
        have hinj := List.nodup_iff_injective_getElem.mp hP_nod
        have := congrArg Fin.val (hinj (a₁ := ⟨i + 1, by simp [hil]⟩)
          (a₂ := ⟨0, by simp [List.length_pos_of_ne_nil hP.1]⟩) (by simpa [dartPathStart] using hvO.trans hPs.symm))
        dsimp only at this; omega
      · rw [show P[i]'hi = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hvO
        change dartPathEnd T P hP.1 = O at hvO; rw [hPe] at hvO; exact hOw hvO.symm
  have hP_int_only : ∀ i : Fin (P.length - 1), ∀ x : D, T.vert x = T.vert (P[i.val + 1]'(by omega)) → x ∈ Cut →
      x = T.twin (P[i.val]'(by omega)) ∨ x = P[i.val + 1]'(by omega) := by
    intro i x hvx hxC; rcases Finset.mem_union.mp hxC with ha | hb
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
      have hinj := List.nodup_iff_injective_getElem.mp hP_nod
      have hjeq : j = i.val + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩)
        (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hvx))
      right; congr 1
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      by_cases hjl : j + 1 < P.length
      · change T.head (P[j]'hj) = _ at hvx; rw [hP.2 ⟨j, by omega⟩] at hvx
        have hinj := List.nodup_iff_injective_getElem.mp hP_nod
        have hjeq : j + 1 = i.val + 1 := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hjl]⟩)
          (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hvx))
        left; congr 2; omega
      · exfalso; change T.head (P[j]'hj) = _ at hvx
        rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hvx
        change dartPathEnd T P hP.1 = _ at hvx; rw [hPe] at hvx
        exact hP_no_end _ (List.getElem_mem _) hvx.symm
  have hP_end_only : ∀ x : D, T.vert x = w → x ∈ Cut → x = T.twin (P.getLast hP.1) := by
    intro x hvx hxC; rcases Finset.mem_union.mp hxC with ha | hb
    · exact absurd hvx (hP_no_end x (List.mem_toFinset.mp ha))
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      by_cases hjl : j + 1 < P.length
      · exfalso; change T.head (P[j]'hj) = w at hvx; rw [hP.2 ⟨j, by omega⟩] at hvx
        exact hP_no_end _ (List.getElem_mem hjl) hvx
      · congr 1; rw [List.getLast_eq_getElem]; congr 1; omega
  have hArm := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hP hP_reg
    (fun e he => hVT_int _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem he))) e rfl)
    (fun i x hx => hVT_int _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))) x hx)
    (fun x hx => hVT_int w hw_in x (hx.trans hPe))
    hP_int_only (fun x hx => hP_end_only x (hx.trans hPe))
  -- Step `G.deg O - 1` times around `O` from `T.nextF (T.twin d₀)` back to `d₀`:
  have hd0_v : G.T.vert d₀ = O := hPs
  have hstep_O : (frame d₀).1 = (stepTwin (frame (T.twin d₀))).1 := by
    have hnf_eq : T.nextF (T.twin d₀) = T.rotVInv d₀ := rfl
    have hdeg_pos : 1 ≤ G.deg O := G.deg_pos O
    have hreach : T.rotVInv^[G.deg O - 1] (T.nextF (T.twin d₀)) = d₀ := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (G.deg O - 1) d₀,
          show (G.deg O - 1).succ = G.deg O by omega, ← hd0_v]
      exact rotVInv_pow_deg G.toPlaneTri d₀
    have huncut : ∀ m < G.deg O - 1, T.rotVInv^[m] (T.nextF (T.twin d₀)) ∈ DiskD ∧
        T.twin (T.rotVInv^[m] (T.nextF (T.twin d₀))) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF (T.twin d₀)) ∉ Cut := by
      intro m hm
      have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin d₀))) = O := by
        rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]; exact hPs
      have ⟨h1, h2⟩ := hVT_int O hO_in _ hv
      refine ⟨h1, h2, fun hcut => ?_⟩
      have heq := hCut_at_O _ hcut hv
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m d₀] at heq
      exact rotVInv_inj_lt G.toPlaneTri d₀ (by omega) (by rw [hd0_v]; omega) heq
    have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin d₀)) (G.deg O - 1) huncut
    rw [hreach, hfr_nf (T.twin d₀) (hVT_int O hO_in d₀ hPs).2] at hst
    exact hst.1
  -- Hence `a - rotEis k_w a = (0, 0)`, so `eCross a (rotEis k_w a) = 0`, contradicting `hsh = -2`!
  set p₀ := (frame d₀).1
  set a := ∑ i : Fin P.length, unitVec (pathDirs G.toPlaneTri P hP hP_reg (frame d₀).2 i)
  set kw := -Fin.ofNat 6 (G.deg w)
  have hfixed : eSub a (rotEis kw a) = (0, 0) := by
    have hb0 := hArm.2.2.1 ⟨0, List.length_pos_of_ne_nil hP.1⟩; dsimp only at hb0; rw [hPe] at hb0
    have h1 := hstep_O
    rw [hb0, EisIso.applyFrame_stepTwin, stepTwin_invol] at h1
    unfold EisIso.applyFrame at h1; dsimp only at h1
    have hjump : ∀ (p Δ : Eis) (k : Fin 6),
        (EisIso.rotAround (eAdd p Δ) k).apply p = eAdd p (eSub Δ (rotEis k Δ)) := by
      intro ⟨px, py⟩ ⟨dx, dy⟩ k; fin_cases k <;> (ext <;> simp [EisIso.rotAround_apply, eAdd, eSub, rotEis] <;> ring)
    have h1' : p₀ = (EisIso.rotAround (eAdd p₀ a) kw).apply p₀ := h1
    rw [hjump p₀ a kw] at h1'
    generalize p₀ = pp at h1'; generalize eSub a (rotEis kw a) = dd at h1' ⊢
    rcases pp with ⟨px, py⟩; rcases dd with ⟨dx, dy⟩
    have hx := congrArg Prod.fst h1'; have hy := congrArg Prod.snd h1'
    simp only [eAdd] at hx hy; exact Prod.ext (by omega) (by omega)
  have hP_nod_d : P.Nodup := List.Nodup.of_map T.vert hP_nod
  have hd : Disjoint P.toFinset (P.toFinset.image T.twin) := Finset.disjoint_left.mpr fun d h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
    exact hP_ne_tw e (List.mem_toFinset.mp he) (List.mem_toFinset.mp h1)
  have himg : P.toFinset.image T.twin = (P.map T.twin).toFinset := by ext x; simp
  rw [Finset.sum_union hd, List.sum_toFinset _ hP_nod_d, himg,
      List.sum_toFinset _ (hP_nod_d.map fun a b h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)] at hsh
  have ha_sh := hArm.2.2.2; rw [hPe] at ha_sh; rw [ha_sh] at hsh
  have hsimp : ∀ (p Δ : Eis) (k : Fin 6),
      eCross (eAdd p Δ) (eSub (rotEis k (eSub p (eAdd p Δ))) (eSub p (eAdd p Δ))) =
        eCross p (eSub Δ (rotEis k Δ)) - eCross Δ (rotEis k Δ) := by
    intro ⟨px, py⟩ ⟨dx, dy⟩ k; fin_cases k <;> (simp [eAdd, eSub, rotEis, eCross]; ring)
  rw [hsimp p₀ a kw, hfixed] at hsh
  have hrot_eq : rotEis kw a = a := by
    generalize a = aa at hfixed ⊢; generalize rotEis kw aa = rr at hfixed ⊢
    rcases aa with ⟨ax, ay⟩; rcases rr with ⟨rx, ry⟩
    have hx := congrArg Prod.fst hfixed; have hy := congrArg Prod.snd hfixed
    simp only [eSub] at hx hy; exact Prod.ext (by omega) (by omega)
  have hcr0 : eCross a (rotEis kw a) = 0 := by rw [hrot_eq]; rcases a with ⟨ax, ay⟩; simp [eCross]; ring
  have hcrp0 : eCross p₀ (0, 0) = 0 := by rcases p₀ with ⟨px, py⟩; simp [eCross]
  omega

/-! ### Part 3: Eisenstein helper identities for `deg ∈ {4, 5, 7, 8}` -/

lemma eCross_rotEis_one (a : Eis) : eCross a (rotEis 1 a) = eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eCross, rotEis, eNormSq]; ring

lemma eCross_rotEis_two (a : Eis) : eCross a (rotEis 2 a) = eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eCross, rotEis, eNormSq]; ring

lemma eCross_rotEis_four (a : Eis) : eCross a (rotEis 4 a) = -eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eCross, rotEis, eNormSq]; ring

lemma eCross_rotEis_five (a : Eis) : eCross a (rotEis 5 a) = -eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eCross, rotEis, eNormSq]; ring

lemma eNormSq_sub_rotEis_one (a : Eis) : eNormSq (eSub a (rotEis 1 a)) = eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eSub, rotEis, eNormSq]; ring

lemma eNormSq_sub_rotEis_two (a : Eis) : eNormSq (eSub a (rotEis 2 a)) = 3 * eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eSub, rotEis, eNormSq]; ring

lemma eNormSq_sub_rotEis_four (a : Eis) : eNormSq (eSub a (rotEis 4 a)) = 3 * eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eSub, rotEis, eNormSq]; ring

lemma eNormSq_sub_rotEis_five (a : Eis) : eNormSq (eSub a (rotEis 5 a)) = eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eSub, rotEis, eNormSq]; ring

lemma rotEis_one_eq (x y : ℤ) : rotEis 1 (x, y) = (-y, x + y) := rfl
lemma rotEis_two_eq (x y : ℤ) : rotEis 2 (x, y) = (-x - y, x) := rfl
lemma rotEis_four_eq (x y : ℤ) : rotEis 4 (x, y) = (y, -x - y) := rfl
lemma rotEis_five_eq (x y : ℤ) : rotEis 5 (x, y) = (x + y, -x) := rfl

/-- Key algebraic identity for a 3-arm star `(deg 8, deg 5, deg 5)` centered at a regular vertex:
the shoelace LHS equals `-2 * eNormSq (eSub a₂ a₁)`! -/
lemma three_star_855_shoelace_id (a₁ a₂ a₃ : Eis)
    (hsum : eAdd (eAdd (eSub a₁ (rotEis 4 a₁)) (rotEis 4 (eSub a₂ (rotEis 1 a₂))))
                 (rotEis 5 (eSub a₃ (rotEis 1 a₃))) = (0, 0)) :
    -eCross a₁ (rotEis 4 a₁) - eCross a₂ (rotEis 1 a₂) - eCross a₃ (rotEis 1 a₃) +
      eCross (eSub a₁ (rotEis 4 a₁)) (rotEis 4 (eSub a₂ (rotEis 1 a₂))) =
      -2 * eNormSq (eSub a₂ a₁) := by
  rcases a₁ with ⟨x1, y1⟩; rcases a₂ with ⟨x2, y2⟩; rcases a₃ with ⟨x3, y3⟩
  have hx := congrArg Prod.fst hsum; have hy := congrArg Prod.snd hsum
  simp only [eAdd, eSub, rotEis_one_eq, rotEis_four_eq, rotEis_five_eq] at hx hy
  have hy3 : y3 = -(x1 - y1 - x2) := by omega
  have hx3 : x3 = (x1 + 2 * y1 - y2) - y3 := by omega
  simp only [eCross, eSub, eNormSq, rotEis_one_eq, rotEis_four_eq, hx3, hy3]; ring

/-- Same identity when the two `deg 5` leaves appear in the reversed order `(deg 8, deg 5, deg 5)`:
`eSub a₃ a₁ = rotEis 4 (eSub a₂ a₁)`, so `eNormSq (eSub a₃ a₁) = eNormSq (eSub a₂ a₁)`! -/
lemma three_star_855_rev_normSq (a₁ a₂ a₃ : Eis)
    (hsum : eAdd (eAdd (eSub a₁ (rotEis 4 a₁)) (rotEis 4 (eSub a₃ (rotEis 1 a₃))))
                 (rotEis 5 (eSub a₂ (rotEis 1 a₂))) = (0, 0)) :
    eNormSq (eSub a₃ a₁) = eNormSq (eSub a₂ a₁) := by
  rcases a₁ with ⟨x1, y1⟩; rcases a₂ with ⟨x2, y2⟩; rcases a₃ with ⟨x3, y3⟩
  have hx := congrArg Prod.fst hsum; have hy := congrArg Prod.snd hsum
  simp only [eAdd, eSub, rotEis_one_eq, rotEis_four_eq, rotEis_five_eq] at hx hy
  have hx3 : x3 = x1 - y1 + y2 := by omega
  have hy3 : y3 = x1 + 2 * y1 - x2 - y2 := by omega
  simp only [eSub, eNormSq, hx3, hy3]; ring

/-! ### Part 4: Lemma 6.1 (`concentrated`) -/

/-- Helper: impossible configuration `(7, 7, 4)` on any `HomotopyDiskPlane`. -/
lemma impossible_774 (G : HomotopyDiskPlane D V) (u v w : V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hdu : G.deg u = 7) (hdv : G.deg v = 7) (hdw : G.deg w = 4)
    (honly : ∀ x : V, G.deg x ≠ 6 → x = u ∨ x = v ∨ x = w) : False := by
  -- Pick shortest path `Q` from `w` to `{u, v}` (WLOG `u`), then shortest path `R` from `v` to `V(Q)`:
  have hS : ({u, v} : Finset V).Nonempty := ⟨u, by simp⟩
  have hw_not : w ∉ ({u, v} : Finset V) := by simp [huw.symm, hvw.symm]
  obtain ⟨t, htS, Q, hQ_s, hQ_not⟩ := shortest_path_to_finset G hS hw_not
  -- WLOG `t = u` (otherwise swap `u` and `v`):
  suffices hmain : ∀ (u₁ u₂ : V), u₁ ≠ u₂ → u₁ ≠ w → u₂ ≠ w → G.deg u₁ = 7 → G.deg u₂ = 7 →
      (∀ x : V, G.deg x ≠ 6 → x = u₁ ∨ x = u₂ ∨ x = w) →
      ∀ (Q : List D), IsShortestDartPath G.T w u₁ Q → (∀ e ∈ Q, G.T.vert e ∉ ({u₁, u₂} : Finset V)) → False by
    rcases Finset.mem_insert.mp htS with ht1 | ht2
    · rw [ht1] at hQ_s
      exact hmain u v huv huw hvw hdu hdv honly Q hQ_s hQ_not
    · rw [Finset.mem_singleton.mp ht2] at hQ_s
      exact hmain v u huv.symm hvw huw hdv hdu (fun x hx => by rcases honly x hx with h | h | h <;> tauto) Q hQ_s
        (fun e he hm => hQ_not e he (by simpa [Finset.pair_comm] using hm))
  clear huv huw hvw hdu hdv honly hS hw_not t htS Q hQ_s hQ_not u v
  intro u v huv huw hvw hdu hdv honly Q hQ_s hQ_not
  obtain ⟨hQ_nod, hQ_no_end⟩ := isShortestDartPath_simple huw.symm hQ_s
  have hQ_reg : ∀ i : Fin (Q.length - 1), G.deg (G.T.vert (Q[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne
    rcases honly _ hne with hu' | hv' | hw'
    · exact hQ_no_end _ (List.getElem_mem _) hu'
    · exact hQ_not _ (List.getElem_mem _) (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hv'))
    · have hinj := List.nodup_iff_injective_getElem.mp hQ_nod
      have := congrArg Fin.val (hinj (a₁ := ⟨i.val + 1, by simp; omega⟩)
        (a₂ := ⟨0, by simp [List.length_pos_of_ne_nil hQ_s.1.1]⟩) (by simpa [dartPathStart] using hw'.trans hQ_s.2.1.symm))
      dsimp only at this; omega
  set S_Q : Finset V := (Q.map G.T.vert).toFinset ∪ {u}
  have hSQ_ne : S_Q.Nonempty := ⟨u, by simp [S_Q]⟩
  have hv_not : v ∉ S_Q := by
    intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨e, he, hve⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      exact hQ_not e he (by simp [hve])
    · exact huv (Finset.mem_singleton.mp h2).symm
  obtain ⟨z, hzSQ, R, hR_s, hR_not⟩ := shortest_path_to_finset G hSQ_ne hv_not
  set P₃ := dartPathRev G.T R
  have hP3_s : IsShortestDartPath G.T z v P₃ := dartPathRev_isShortest hR_s
  have hP3_disj : ∀ x ∈ (P₃.map G.T.vert).tail, x ∉ S_Q := by
    intro x hx; rw [dartPathRev_tail_mem hR_s.1] at hx
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx
    simp only [List.length_tail, List.length_map] at hj
    rw [List.getElem_tail, List.getElem_map] at hjeq
    rw [← hjeq]; exact hR_not _ (List.getElem_mem (by omega))
  have hzv : z ≠ v := fun h => hv_not (h ▸ hzSQ)
  obtain ⟨hP3_nod, hP3_no_end⟩ := isShortestDartPath_simple hzv hP3_s
  have hP3_reg : ∀ i : Fin (P₃.length - 1), G.deg (G.T.vert (P₃[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne
    have hmem_t : G.T.vert (P₃[i.val + 1]'(by omega)) ∈ (P₃.map G.T.vert).tail := by
      have hl : i.val < (P₃.map G.T.vert).tail.length := by simp
      have : (P₃.map G.T.vert).tail[i.val]'hl = G.T.vert (P₃[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
      rw [← this]; exact List.getElem_mem hl
    rcases honly _ hne with hu' | hv' | hw'
    · exact hP3_disj _ hmem_t (by simp [S_Q, hu'])
    · exact hP3_no_end _ (List.getElem_mem _) hv'
    · exact hP3_disj _ hmem_t (Finset.mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨Q[0]'(List.length_pos_of_ne_nil hQ_s.1.1), List.getElem_mem _, hQ_s.2.1.trans hw'.symm⟩)))
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ_s.1.1
  have hP3pos : 0 < P₃.length := List.length_pos_of_ne_nil hP3_s.1.1
  -- Case split on `z ∈ S_Q`: `z = w`, `z = u`, or `z` is an interior vertex of `Q`!
  by_cases hzw : z = w
  · have hP3_s' : IsShortestDartPath G.T w v P₃ := hzw ▸ hP3_s
    have hinit_ne : Q[0]'hQpos ≠ P₃[0]'hP3pos := by
      intro heq
      have hhead : G.T.head (Q[0]'hQpos) = G.T.head (P₃[0]'hP3pos) := congrArg G.T.head heq
      by_cases hQ1 : Q.length = 1
      · have hQe : G.T.head (Q[0]'hQpos) = u := by
          rw [← hQ_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
        rw [hQe] at hhead
        by_cases hP31 : P₃.length = 1
        · have hPe : G.T.head (P₃[0]'hP3pos) = v := by
            rw [← hP3_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
          exact huv (hhead.trans hPe)
        · rw [hP3_s.1.2 ⟨0, by omega⟩] at hhead
          have ht : G.T.vert (P₃[1]'(by omega)) ∈ (P₃.map G.T.vert).tail := by
            have hl : 0 < (P₃.map G.T.vert).tail.length := by simp; omega
            have : (P₃.map G.T.vert).tail[0]'hl = G.T.vert (P₃[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
            rw [← this]; exact List.getElem_mem hl
          exact hP3_disj _ ht (by rw [← hhead]; simp [S_Q])
      · rw [hQ_s.1.2 ⟨0, by omega⟩] at hhead
        by_cases hP31 : P₃.length = 1
        · have hPe : G.T.head (P₃[0]'hP3pos) = v := by
            rw [← hP3_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
          exact hQ_not (Q[1]'(by omega)) (List.getElem_mem (by omega)) (by rw [hhead, hPe]; simp)
        · rw [hP3_s.1.2 ⟨0, by omega⟩] at hhead
          have ht : G.T.vert (P₃[1]'(by omega)) ∈ (P₃.map G.T.vert).tail := by
            have hl : 0 < (P₃.map G.T.vert).tail.length := by simp; omega
            have : (P₃.map G.T.vert).tail[0]'hl = G.T.vert (P₃[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
            rw [← this]; exact List.getElem_mem hl
          exact hP3_disj _ ht (Finset.mem_union_left _ (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨Q[1]'(by omega), List.getElem_mem (by omega), hhead⟩)))
    have h2 := two_star_contour_eq G w u v huw.symm hvw.symm huv
      (fun x hx => by rcases honly x hx with h | h | h <;> tauto)
      Q P₃ hQ_s.1 hP3_s'.1 hQ_s.2.1 hQ_s.2.2.1 hP3_s'.2.1 hP3_s'.2.2.1
      hQ_nod hP3_nod hQ_no_end hP3_no_end hQ_reg hP3_reg
      (fun x hx => ⟨fun hx3 => hP3_disj x hx3 (by
        rcases hx with ht | rfl
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail ht))
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)),
        fun hxv => by
          rcases hx with ht | rfl
          · exact hv_not (Finset.mem_union_left _ (List.mem_toFinset.mpr (hxv ▸ List.mem_of_mem_tail ht)))
          · exact huv hxv⟩)
      hinit_ne
    obtain ⟨r12, dir1, _, _, _, _, _, hsh⟩ := h2
    simp only [hdu, hdv] at hsh
    change -eCross _ (rotEis 5 _) - eCross _ (rotEis 5 _) = -2 at hsh
    rw [eCross_rotEis_five, eCross_rotEis_five] at hsh
    have hnn1 : 0 ≤ eNormSq (∑ i : Fin Q.length, unitVec (pathDirs G.toPlaneTri Q hQ_s.1 hQ_reg dir1 i)) := eNormSq_nonneg _
    have hnn2 : 0 ≤ eNormSq (∑ i : Fin P₃.length, unitVec (pathDirs G.toPlaneTri P₃ hP3_s'.1 hP3_reg (dir1 + -Fin.ofNat 6 7 - Fin.ofNat 6 r12) i)) := eNormSq_nonneg _
    omega
  · by_cases hzu : z = u
    · have hP3_s' : IsShortestDartPath G.T u v P₃ := hzu ▸ hP3_s
      set Qr := dartPathRev G.T Q
      have hQr_s : IsShortestDartPath G.T u w Qr := dartPathRev_isShortest hQ_s
      have hQrpos : 0 < Qr.length := List.length_pos_of_ne_nil hQr_s.1.1
      obtain ⟨hQr_nod, hQr_no_end⟩ := isShortestDartPath_simple huw hQr_s
      have hQr_reg : ∀ i : Fin (Qr.length - 1), G.deg (G.T.vert (Qr[i.val + 1]'(by omega))) = 6 := by
        intro i
        have hmem_t : G.T.vert (Qr[i.val + 1]'(by omega)) ∈ (Q.map G.T.vert).tail := by
          rw [← dartPathRev_tail_mem hQ_s.1]
          have hl : i.val < (Qr.map G.T.vert).tail.length := by simp
          have : (Qr.map G.T.vert).tail[i.val]'hl = G.T.vert (Qr[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
          rw [← this]; exact List.getElem_mem hl
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem_t
        simp only [List.length_tail, List.length_map] at hj
        rw [List.getElem_tail, List.getElem_map] at hjeq
        rw [← hjeq]; exact hQ_reg ⟨j, hj⟩
      have hinit_ne : Qr[0]'hQrpos ≠ P₃[0]'hP3pos := by
        intro heq
        have hhead : G.T.head (Qr[0]'hQrpos) = G.T.head (P₃[0]'hP3pos) := congrArg G.T.head heq
        by_cases hQ1 : Qr.length = 1
        · have hQe : G.T.head (Qr[0]'hQrpos) = w := by
            rw [← hQr_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
          rw [hQe] at hhead
          by_cases hP31 : P₃.length = 1
          · have hPe : G.T.head (P₃[0]'hP3pos) = v := by
              rw [← hP3_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
            exact hvw (hhead.trans hPe).symm
          · rw [hP3_s.1.2 ⟨0, by omega⟩] at hhead
            have ht : G.T.vert (P₃[1]'(by omega)) ∈ (P₃.map G.T.vert).tail := by
              have hl : 0 < (P₃.map G.T.vert).tail.length := by simp; omega
              have : (P₃.map G.T.vert).tail[0]'hl = G.T.vert (P₃[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
              rw [← this]; exact List.getElem_mem hl
            exact hP3_disj _ ht (by
              rw [← hhead]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨Q[0]'hQpos, List.getElem_mem _, hQ_s.2.1⟩)))
        · rw [hQr_s.1.2 ⟨0, by omega⟩] at hhead
          have hmem_sq : G.T.vert (Qr[1]'(by omega)) ∈ S_Q := by
            have ht : G.T.vert (Qr[1]'(by omega)) ∈ (Q.map G.T.vert).tail := by
              rw [← dartPathRev_tail_mem hQ_s.1]
              have hl : 0 < (Qr.map G.T.vert).tail.length := by simp; omega
              have : (Qr.map G.T.vert).tail[0]'hl = G.T.vert (Qr[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
              rw [← this]; exact List.getElem_mem hl
            exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail ht))
          by_cases hP31 : P₃.length = 1
          · have hPe : G.T.head (P₃[0]'hP3pos) = v := by
              rw [← hP3_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
            rw [hPe] at hhead; exact hv_not (hhead ▸ hmem_sq)
          · rw [hP3_s.1.2 ⟨0, by omega⟩] at hhead
            have ht : G.T.vert (P₃[1]'(by omega)) ∈ (P₃.map G.T.vert).tail := by
              have hl : 0 < (P₃.map G.T.vert).tail.length := by simp; omega
              have : (P₃.map G.T.vert).tail[0]'hl = G.T.vert (P₃[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
              rw [← this]; exact List.getElem_mem hl
            exact hP3_disj _ ht (hhead ▸ hmem_sq)
      have h2 := two_star_contour_eq G u w v huw huv hvw.symm
        (fun x hx => by rcases honly x hx with h | h | h <;> tauto)
        Qr P₃ hQr_s.1 hP3_s'.1 hQr_s.2.1 hQr_s.2.2.1 hP3_s'.2.1 hP3_s'.2.2.1
        hQr_nod hP3_nod hQr_no_end hP3_no_end hQr_reg hP3_reg
        (fun x hx => ⟨fun hx3 => hP3_disj x hx3 (by
          rcases hx with ht | rfl
          · rw [dartPathRev_tail_mem hQ_s.1] at ht
            exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail ht))
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨Q[0]'hQpos, List.getElem_mem _, hQ_s.2.1⟩))),
          fun hxv => by
            rcases hx with ht | rfl
            · rw [dartPathRev_tail_mem hQ_s.1] at ht
              exact hv_not (Finset.mem_union_left _ (List.mem_toFinset.mpr (hxv ▸ List.mem_of_mem_tail ht)))
            · exact hvw hxv.symm⟩)
        hinit_ne
      obtain ⟨r12, dir1, _, _, _, _, hnorm, hsh⟩ := h2
      simp only [hdw, hdv] at hnorm hsh
      change eNormSq (eSub _ (rotEis 2 _)) = eNormSq (eSub _ (rotEis 5 _)) at hnorm
      change -eCross _ (rotEis 2 _) - eCross _ (rotEis 5 _) = -2 at hsh
      rw [eNormSq_sub_rotEis_two, eNormSq_sub_rotEis_five] at hnorm
      rw [eCross_rotEis_two, eCross_rotEis_five] at hsh
      have hnn1 : 0 ≤ eNormSq (∑ i : Fin Qr.length, unitVec (pathDirs G.toPlaneTri Qr hQr_s.1 hQr_reg dir1 i)) := eNormSq_nonneg _
      omega
    · -- `z` is an interior vertex of `Q` (`deg z = 6`): split `Q` at `z` and apply `three_star_contour_eq`!
      have hz_in_Q : z ∈ Q.map G.T.vert := by
        rcases Finset.mem_union.mp hzSQ with h1 | h2
        · exact List.mem_toFinset.mp h1
        · exact absurd (Finset.mem_singleton.mp h2) hzu
      obtain ⟨e, heQ, hze⟩ := List.mem_map.mp hz_in_Q
      obtain ⟨m, hmlt, rfl⟩ := List.getElem_of_mem heQ
      have hm0 : 0 < m := by
        by_contra h0; push Not at h0
        have hm0' : m = 0 := by omega
        subst hm0'; exact hzw (hze.symm.trans hQ_s.2.1)
      have hdeg_z : G.deg z = 6 := by
        have hpeq : Q[m]'hmlt = Q[m - 1 + 1]'(by omega) := by congr 1; omega
        rw [← hze, hpeq]; exact hQ_reg ⟨m - 1, by omega⟩
      -- Split `Q` at `m`: `A₁ = dartPathRev (Q.take m)` (from `z` to `w`), `A₂ = Q.drop m` (from `z` to `u`), `A₃ = P₃` (from `z` to `v`)!
      have hQ1_s : IsShortestDartPath G.T w z (Q.take m) := by
        have hsub := isShortestDartPath_sub hQ_s (a := 0) (b := m) (by omega) (by omega)
        simp only [List.drop_zero, Nat.sub_zero] at hsub
        have h0 : G.T.vert (Q[0]'hQpos) = w := hQ_s.2.1
        have hm1 : G.T.head (Q[m - 1]'(by omega)) = z := by
          have h1 := hQ_s.1.2 ⟨m - 1, by omega⟩; dsimp only at h1
          exact (h1.trans (by congr 2; omega)).trans hze
        rwa [h0, hm1] at hsub
      set A₁ := dartPathRev G.T (Q.take m)
      have hA1_s : IsShortestDartPath G.T z w A₁ := dartPathRev_isShortest hQ1_s
      set A₂ := Q.drop m
      have hA2_s : IsShortestDartPath G.T z u A₂ := by
        have hsub := isShortestDartPath_sub hQ_s (a := m) (b := Q.length) (by omega) le_rfl
        have hdrop : (Q.drop m).take (Q.length - m) = Q.drop m := by
          rw [List.take_of_length_le]; rw [List.length_drop]
        rw [hdrop] at hsub
        have hlast : G.T.head (Q[Q.length - 1]'(by omega)) = u := by
          rw [← hQ_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]
        rwa [hze, hlast] at hsub
      -- Wait: in `774` at `z (deg 6)` with leaves `w (deg 4), u (deg 7), v (deg 7)`:
      -- `k_w = 2, k_u = 5, k_v = 5`!
      -- Check the algebraic identity for `(4, 7, 7)`!
      -- `-eCross a₁ (rotEis 2 a₁) - eCross a₂ (rotEis 5 a₂) - eCross a₃ (rotEis 5 a₃) + eCross c₁ c₂`:
      -- Let's check: `-eNormSq a₁ + eNormSq a₂ + eNormSq a₃ + eCross c₁ c₂`!
      -- With `c₁ = (1 - ζ²) a₁`, `c₂ = ζ² (1 - ζ⁵) a₂ = ζ² · ζ a₂ = ζ³ a₂ = -a₂`, `c₃ = ζ (1 - ζ⁵) a₃ = ζ² a₃`,
      -- `c₁ + c₂ + c₃ = 0` => `eNormSq a₃ = eNormSq (c₁ + c₂)`!
      -- And `-eNormSq a₁ + eNormSq a₂ + eNormSq (c₁ + c₂) + eCross c₁ c₂` = `+2 * eNormSq (a₂ - a₁)`!!
      -- Since `2 * eNormSq (a₂ - a₁) ≥ 0 > -2`, **IMPOSSIBLE**!!
      obtain ⟨hA1_nod, hA1_no_end⟩ := isShortestDartPath_simple hzw hA1_s
      obtain ⟨hA2_nod, hA2_no_end⟩ := isShortestDartPath_simple hzu hA2_s
      have hA1_reg : ∀ i : Fin (A₁.length - 1), G.deg (G.T.vert (A₁[i.val + 1]'(by omega))) = 6 := by
        intro i
        have hmem_t : G.T.vert (A₁[i.val + 1]'(by omega)) ∈ ((Q.take m).map G.T.vert).tail := by
          rw [← dartPathRev_tail_mem hQ1_s.1]
          have hl : i.val < (A₁.map G.T.vert).tail.length := by simp
          have : (A₁.map G.T.vert).tail[i.val]'hl = G.T.vert (A₁[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
          rw [← this]; exact List.getElem_mem hl
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem_t
        simp only [List.length_tail, List.length_map, List.length_take] at hj
        rw [List.getElem_tail, List.getElem_map, List.getElem_take] at hjeq
        rw [← hjeq]; exact hQ_reg ⟨j, by omega⟩
      have hA2_reg : ∀ i : Fin (A₂.length - 1), G.deg (G.T.vert (A₂[i.val + 1]'(by omega))) = 6 := by
        intro i
        have hlenA2 : A₂.length = Q.length - m := List.length_drop
        have hi := i.isLt
        dsimp only [A₂]; rw [List.getElem_drop]
        have hpeq : Q[m + (i.val + 1)]'(by omega) = Q[(m + i.val) + 1]'(by omega) := by congr 1
        rw [hpeq]; exact hQ_reg ⟨m + i.val, by omega⟩
      have hA1_sub : ∀ x, x ∈ (A₁.map G.T.vert).tail ∨ x = w → ∃ (k : ℕ) (_ : k < m), G.T.vert (Q[k]'(by omega)) = x := by
        intro x hx; rcases hx with ht | rfl
        · rw [dartPathRev_tail_mem hQ1_s.1] at ht
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ht
          simp only [List.length_tail, List.length_map, List.length_take] at hj
          rw [List.getElem_tail, List.getElem_map, List.getElem_take] at hjeq
          exact ⟨j + 1, by omega, hjeq⟩
        · exact ⟨0, hm0, hQ_s.2.1⟩
      have hA2_sub : ∀ x, x ∈ (A₂.map G.T.vert).tail ∨ x = u → (∃ (k : ℕ) (hk : k < Q.length), m < k ∧ G.T.vert (Q[k]'hk) = x) ∨ x = u := by
        intro x hx; rcases hx with ht | rfl
        · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ht
          simp only [List.length_tail, List.length_map, A₂, List.length_drop] at hj
          rw [List.getElem_tail, List.getElem_map, List.getElem_drop] at hjeq
          exact Or.inl ⟨m + (j + 1), by omega, by omega, hjeq⟩
        · exact Or.inr rfl
      have hdisj12 : ∀ x, x ∈ (A₁.map G.T.vert).tail ∨ x = w → x ∉ (A₂.map G.T.vert).tail ∧ x ≠ u := by
        intro x hx; obtain ⟨k1, hk1, hq1⟩ := hA1_sub x hx
        constructor
        · intro hx2
          rcases hA2_sub x (Or.inl hx2) with ⟨k2, hk2l, hk2, hq2⟩ | rfl
          · have hinj := List.nodup_iff_injective_getElem.mp hQ_nod
            have := congrArg Fin.val (hinj (a₁ := ⟨k1, by simp; omega⟩) (a₂ := ⟨k2, by simp [hk2l]⟩) (by simpa using hq1.trans hq2.symm))
            dsimp only at this; omega
          · exact hQ_no_end _ (List.getElem_mem (by omega)) hq1
        · intro hxu; exact hQ_no_end _ (List.getElem_mem (by omega)) (hq1.trans hxu)
      have hdisj13 : ∀ x, x ∈ (A₁.map G.T.vert).tail ∨ x = w → x ∉ (P₃.map G.T.vert).tail ∧ x ≠ v := by
        intro x hx; obtain ⟨k1, hk1, hq1⟩ := hA1_sub x hx
        have hsq : x ∈ S_Q := Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨Q[k1]'(by omega), List.getElem_mem _, hq1⟩))
        exact ⟨fun h3 => hP3_disj x h3 hsq, fun hxv => hv_not (hxv ▸ hsq)⟩
      have hdisj23 : ∀ x, x ∈ (A₂.map G.T.vert).tail ∨ x = u → x ∉ (P₃.map G.T.vert).tail ∧ x ≠ v := by
        intro x hx
        have hsq : x ∈ S_Q := by
          rcases hA2_sub x hx with ⟨k2, hk2l, _, hq2⟩ | rfl
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨Q[k2]'hk2l, List.getElem_mem _, hq2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        exact ⟨fun h3 => hP3_disj x h3 hsq, fun hxv => hv_not (hxv ▸ hsq)⟩
      -- Get CW gaps `r₁₂, r₁₃` around `z` (`deg z = 6`):
      set d₁ := A₁[0]'(List.length_pos_of_ne_nil hA1_s.1.1)
      set d₂ := A₂[0]'(List.length_pos_of_ne_nil hA2_s.1.1)
      set d₃ := P₃[0]'(List.length_pos_of_ne_nil hP3_s.1.1)
      obtain ⟨r₁₂, hr12_lt, hr12_eq⟩ := rotVInv_trans G.toPlaneTri d₁ d₂ (hA1_s.2.1.trans hA2_s.2.1.symm)
      obtain ⟨r₁₃, hr13_lt, hr13_eq⟩ := rotVInv_trans G.toPlaneTri d₁ d₃ (hA1_s.2.1.trans hP3_s.2.1.symm)
      have hd1_v : G.T.vert d₁ = z := hA1_s.2.1
      rw [hd1_v] at hr12_lt hr13_lt
      have hne_init : ∀ {Pa Pb : List D} (hPa : DartPath G.T Pa) (hPb : DartPath G.T Pb) (va vb : V),
          dartPathEnd G.T Pa hPa.1 = va → dartPathEnd G.T Pb hPb.1 = vb →
          (∀ x, x ∈ (Pa.map G.T.vert).tail ∨ x = va → x ∉ (Pb.map G.T.vert).tail ∧ x ≠ vb) →
          Pa[0]'(List.length_pos_of_ne_nil hPa.1) ≠ Pb[0]'(List.length_pos_of_ne_nil hPb.1) := by
        intro Pa Pb hPa hPb va vb hea heb hd heq
        have hPapos : 0 < Pa.length := List.length_pos_of_ne_nil hPa.1
        have hPbpos : 0 < Pb.length := List.length_pos_of_ne_nil hPb.1
        have hh := congrArg G.T.head heq
        have ha_in : G.T.head (Pa[0]'hPapos) ∈ (Pa.map G.T.vert).tail ∨
            G.T.head (Pa[0]'hPapos) = va := by
          by_cases h1 : Pa.length = 1
          · right; rw [← hea]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
          · left; rw [hPa.2 ⟨0, by omega⟩]
            have hl : 0 < (Pa.map G.T.vert).tail.length := by simp; omega
            have : (Pa.map G.T.vert).tail[0]'hl = G.T.vert (Pa[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
            rw [← this]; exact List.getElem_mem hl
        have hb_in : G.T.head (Pb[0]'hPbpos) ∈ (Pb.map G.T.vert).tail ∨
            G.T.head (Pb[0]'hPbpos) = vb := by
          by_cases h1 : Pb.length = 1
          · right; rw [← heb]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
          · left; rw [hPb.2 ⟨0, by omega⟩]
            have hl : 0 < (Pb.map G.T.vert).tail.length := by simp; omega
            have : (Pb.map G.T.vert).tail[0]'hl = G.T.vert (Pb[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
            rw [← this]; exact List.getElem_mem hl
        rw [← hh] at hb_in
        rcases hb_in with h | h
        · exact (hd _ ha_in).1 h
        · exact (hd _ ha_in).2 h
      have hne12 : d₁ ≠ d₂ := hne_init hA1_s.1 hA2_s.1 w u hA1_s.2.2.1 hA2_s.2.2.1 hdisj12
      have hne13 : d₁ ≠ d₃ := hne_init hA1_s.1 hP3_s.1 w v hA1_s.2.2.1 hP3_s.2.2.1 hdisj13
      have hne23 : d₂ ≠ d₃ := hne_init hA2_s.1 hP3_s.1 u v hA2_s.2.2.1 hP3_s.2.2.1 hdisj23
      have hr12_pos : 0 < r₁₂ := by
        by_contra h0; push Not at h0; have hz : r₁₂ = 0 := by omega
        rw [hz, Function.iterate_zero, id_eq] at hr12_eq; exact hne12 hr12_eq
      have hr13_pos : 0 < r₁₃ := by
        by_contra h0; push Not at h0; have hz : r₁₃ = 0 := by omega
        rw [hz, Function.iterate_zero, id_eq] at hr13_eq; exact hne13 hr13_eq
      have hr12_ne_13 : r₁₂ ≠ r₁₃ := fun h => hne23 (hr12_eq.symm.trans (h ▸ hr13_eq))
      have halg_477 : ∀ (a₁ a₂ a₃ : Eis),
          eAdd (eAdd (eSub a₁ (rotEis 2 a₁)) (rotEis 2 (eSub a₂ (rotEis 5 a₂))))
               (rotEis 1 (eSub a₃ (rotEis 5 a₃))) = (0, 0) →
          -eCross a₁ (rotEis 2 a₁) - eCross a₂ (rotEis 5 a₂) - eCross a₃ (rotEis 5 a₃) +
            eCross (eSub a₁ (rotEis 2 a₁)) (rotEis 2 (eSub a₂ (rotEis 5 a₂))) =
            2 * eNormSq (eSub a₂ a₁) := by
        intro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨x3, y3⟩ hsum
        have hx := congrArg Prod.fst hsum; have hy := congrArg Prod.snd hsum
        simp only [eAdd, eSub, rotEis_one_eq, rotEis_two_eq, rotEis_five_eq] at hx hy
        have hx3 : x3 = x1 - y1 + y2 := by omega
        have hy3 : y3 = (2 * x1 + y1 - x2) - x3 := by omega
        simp only [eCross, eSub, eNormSq, rotEis_two_eq, rotEis_five_eq, hx3, hy3]; ring
      rcases lt_or_gt_of_ne hr12_ne_13 with hlt | hgt
      · obtain ⟨hsum, hsh⟩ := three_star_contour_eq G z w u v hzw hzu hzv huw.symm hvw.symm huv
          (fun x hx => by rcases honly x hx with h | h | h <;> tauto)
          A₁ A₂ P₃ hA1_s.1 hA2_s.1 hP3_s.1 hA1_s.2.1 hA1_s.2.2.1 hA2_s.2.1 hA2_s.2.2.1 hP3_s.2.1 hP3_s.2.2.1
          hA1_nod hA2_nod hP3_nod hA1_no_end hA2_no_end hP3_no_end hA1_reg hA2_reg hP3_reg
          hdisj12 hdisj13 hdisj23 r₁₂ r₁₃ hr12_pos hlt hr13_lt hr12_eq hr13_eq
        simp only [hdw, hdu, hdv] at hsum hsh
        have heq := halg_477 _ _ _ hsum
        change -eCross _ (rotEis 2 _) - eCross _ (rotEis 5 _) - eCross _ (rotEis 5 _) +
          eCross (eSub _ (rotEis 2 _)) (rotEis 2 (eSub _ (rotEis 5 _))) = -2 at hsh
        rw [heq] at hsh
        have hnn := eNormSq_nonneg (eSub (∑ i : Fin A₂.length, unitVec (pathDirs G.toPlaneTri A₂ hA2_s.1 hA2_reg (-Fin.ofNat 6 r₁₂) i))
          (∑ i : Fin A₁.length, unitVec (pathDirs G.toPlaneTri A₁ hA1_s.1 hA1_reg 0 i)))
        omega
      · have hdisj32 : ∀ x, x ∈ (P₃.map G.T.vert).tail ∨ x = v → x ∉ (A₂.map G.T.vert).tail ∧ x ≠ u := by
          intro x hx; constructor
          · intro hx2
            rcases hx with ht | hxv
            · exact (hdisj23 x (Or.inl hx2)).1 ht
            · exact (hdisj23 x (Or.inl hx2)).2 hxv
          · intro hxu
            rcases hx with ht | hxv
            · exact (hdisj23 u (Or.inr rfl)).1 (hxu ▸ ht)
            · exact huv (hxu.symm.trans hxv)
        obtain ⟨hsum, hsh⟩ := three_star_contour_eq G z w v u hzw hzv hzu hvw.symm huw.symm huv.symm
          (fun x hx => by rcases honly x hx with h | h | h <;> tauto)
          A₁ P₃ A₂ hA1_s.1 hP3_s.1 hA2_s.1 hA1_s.2.1 hA1_s.2.2.1 hP3_s.2.1 hP3_s.2.2.1 hA2_s.2.1 hA2_s.2.2.1
          hA1_nod hP3_nod hA2_nod hA1_no_end hP3_no_end hA2_no_end hA1_reg hP3_reg hA2_reg
          hdisj13 hdisj12 hdisj32 r₁₃ r₁₂ hr13_pos hgt hr12_lt hr13_eq hr12_eq
        simp only [hdw, hdu, hdv] at hsum hsh
        have heq := halg_477 _ _ _ hsum
        change -eCross _ (rotEis 2 _) - eCross _ (rotEis 5 _) - eCross _ (rotEis 5 _) +
          eCross (eSub _ (rotEis 2 _)) (rotEis 2 (eSub _ (rotEis 5 _))) = -2 at hsh
        rw [heq] at hsh
        have hnn := eNormSq_nonneg (eSub (∑ i : Fin P₃.length, unitVec (pathDirs G.toPlaneTri P₃ hP3_s.1 hP3_reg (-Fin.ofNat 6 r₁₃) i))
          (∑ i : Fin A₁.length, unitVec (pathDirs G.toPlaneTri A₁ hA1_s.1 hA1_reg 0 i)))
        omega

end SectionSixOneMain

end Conjectures.ArxivProblems.TriangularMinusOneAux
