import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoNopair

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.2 (`ExcessTwoPath4`):
- `four_vert_path_contour_eq`: master contour holonomy & shoelace theorem for a 4-vertex
  path-tree `v₁ --(P₁)-- u₁ --(e)-- u₂ --(P₂)-- v₂` on any `HomotopyDiskPlane D V` with
  all exceptional vertices in `{v₁, u₁, u₂, v₂}`!

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.2.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section FourVertPathContour

variable {D V : Type*}

private lemma path4_shoelace_alg (pp s1 se se' s2 : Eis)
    (h : eAdd (eAdd s1 (eAdd se (eNeg se'))) s2 = (0, 0)) :
    eCross pp s1 + eCross (eAdd (eAdd pp s1) se) s2 +
      (eCross (eAdd pp s1) se + eCross (eAdd (eAdd (eAdd pp s1) se) s2) (eNeg se')) =
    -eCross se se' + eCross (eAdd se se') s2 := by
  rcases pp with ⟨px, py⟩; rcases s1 with ⟨s1x, s1y⟩; rcases se with ⟨sex, sey⟩
  rcases se' with ⟨se'x, se'y⟩; rcases s2 with ⟨s2x, s2y⟩
  have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
  simp only [eAdd, eNeg] at hx hy
  have hs1x : s1x = -(sex - se'x + s2x) := by omega
  have hs1y : s1y = -(sey - se'y + s2y) := by omega
  simp only [eAdd, eNeg, eCross, hs1x, hs1y]; ring

set_option maxHeartbeats 800000 in
/-- **Master 4-Vertex Path Contour Theorem**: on any `HomotopyDiskPlane D V` whose exceptional
vertices are contained in `{u₁, u₂, v₁, v₂}` (4 pairwise distinct vertices), given:
- a simple regular-interior dart path `P₁` from `u₁` to `v₁`,
- a single dart `e` from `u₁` to `u₂`,
- a simple regular-interior dart path `P₂` from `u₂` to `v₂`,
such that `P₁` and `P₂` are vertex-disjoint (including endpoints `v₁, v₂` and `u₁, u₂`),
let `r₁` be the CW (`rotVInv`) gap at `u₁` from `P₁[0]` to `e`, and `r₂` be the CW gap at `u₂`
from `T.twin e` to `P₂[0]`. Setting:
- `k₁ := -Fin.ofNat 6 (G.deg v₁)`, `k₂ := -Fin.ofNat 6 (G.deg v₂)`, `k_u2 := -Fin.ofNat 6 (G.deg u₂)`,
  `k_e := k₂ + k_u2`,
- `θ_e := -Fin.ofNat 6 r₁`, `θ₂ := θ_e + 3 - Fin.ofNat 6 r₂`,
- `a₁ := disp(P₁, 0)`, `e_vec := unitVec θ_e`, `a₂ := disp(P₂, θ₂)`,
- `c₁ := eSub a₁ (rotEis k₁ a₁)`, `c_e := rotEis k₁ (eSub e_vec (rotEis k_e e_vec))`,
  `c₂ := rotEis k₁ (eSub a₂ (rotEis k₂ a₂))`,
we have:
1. **`c₁ + c_e + c₂ = (0, 0)`**, and
2. **`-eCross a₁ (rotEis k₁ a₁) - eCross a₂ (rotEis k₂ a₂) - eCross e_vec (rotEis k_e e_vec) + eCross (eAdd e_vec (rotEis k_e e_vec)) (eSub a₂ (rotEis k₂ a₂)) = -2`**! -/
theorem four_vert_path_contour_eq (G : HomotopyDiskPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (honly : ∀ v : V, G.deg v ≠ 6 → v = u₁ ∨ v = u₂ ∨ v = v₁ ∨ v = v₂)
    (P₁ P₂ : List D) (hP₁ : DartPath G.T P₁) (hP₂ : DartPath G.T P₂)
    (hP₁_s : dartPathStart G.T P₁ hP₁.1 = u₁) (hP₁_e : dartPathEnd G.T P₁ hP₁.1 = v₁)
    (hP₂_s : dartPathStart G.T P₂ hP₂.1 = u₂) (hP₂_e : dartPathEnd G.T P₂ hP₂.1 = v₂)
    (hP₁_nod : (P₁.map G.T.vert).Nodup) (hP₂_nod : (P₂.map G.T.vert).Nodup)
    (hP₁_no_end : ∀ d ∈ P₁, G.T.vert d ≠ v₁) (hP₂_no_end : ∀ d ∈ P₂, G.T.vert d ≠ v₂)
    (hP₁_reg : ∀ i : Fin (P₁.length - 1), G.deg (G.T.vert (P₁[i.val + 1]'(by omega))) = 6)
    (hP₂_reg : ∀ i : Fin (P₂.length - 1), G.deg (G.T.vert (P₂[i.val + 1]'(by omega))) = 6)
    (hdisj : ∀ x, (x ∈ P₁.map G.T.vert ∨ x = v₁) → x ∉ P₂.map G.T.vert ∧ x ≠ v₂)
    (e : D) (hev : G.T.vert e = u₁) (heh : G.T.head e = u₂)
    (r₁ r₂ : ℕ) (hr1_pos : 0 < r₁) (hr1_lt : r₁ < G.deg u₁)
    (hr2_pos : 0 < r₂) (hr2_lt : r₂ < G.deg u₂)
    (hrot1 : G.T.rotVInv^[r₁] (P₁[0]'(List.length_pos_of_ne_nil hP₁.1)) = e)
    (hrot2 : G.T.rotVInv^[r₂] (G.T.twin e) = P₂[0]'(List.length_pos_of_ne_nil hP₂.1)) :
    let k₁ := -Fin.ofNat 6 (G.deg v₁)
    let k₂ := -Fin.ofNat 6 (G.deg v₂)
    let k_u2 := -Fin.ofNat 6 (G.deg u₂)
    let k_e := k₂ + k_u2
    let θ_e : Fin 6 := -Fin.ofNat 6 r₁
    let θ₂ : Fin 6 := θ_e + 3 - Fin.ofNat 6 r₂
    let a₁ := ∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg 0 i)
    let e_vec := unitVec θ_e
    let a₂ := ∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg θ₂ i)
    let c₁ := eSub a₁ (rotEis k₁ a₁)
    let c_e := rotEis k₁ (eSub e_vec (rotEis k_e e_vec))
    let c₂ := rotEis k₁ (eSub a₂ (rotEis k₂ a₂))
    eAdd (eAdd c₁ c_e) c₂ = (0, 0) ∧
    -eCross a₁ (rotEis k₁ a₁) - eCross a₂ (rotEis k₂ a₂) - eCross e_vec (rotEis k_e e_vec) +
      eCross (eAdd e_vec (rotEis k_e e_vec)) (eSub a₂ (rotEis k₂ a₂)) = -2 := by
  set T := G.T
  set d₁ := P₁[0]'(List.length_pos_of_ne_nil hP₁.1)
  set d₂ := P₂[0]'(List.length_pos_of_ne_nil hP₂.1)
  have hP1pos : 0 < P₁.length := List.length_pos_of_ne_nil hP₁.1
  have hP2pos : 0 < P₂.length := List.length_pos_of_ne_nil hP₂.1
  -- Build the single concatenated path `Q := dartPathRev P₁ ++ [e] ++ P₂` from `v₁` to `v₂`!
  -- Wait: `Cut` is literally `Q.toFinset ∪ Q.toFinset.image T.twin`!
  -- Using `Q` as a SINGLE simple dart path from `v₁` to `v₂` makes `IsForestDarts`, `hCut_tw`, `hCut_V`,
  -- `hVT_conn`, `hP_ne_tw`, `hCut_at_u1`, `hCut_at_u2` COMPLETELY TRIVIAL (just 1 simple path `Q`)!
  set P₁r := dartPathRev T P₁
  obtain ⟨hP1r, hP1r_s, hP1r_e⟩ := dartPathRev_isDartPath hP₁
  rw [hP₁_e] at hP1r_s; rw [hP₁_s] at hP1r_e
  have hE : DartPath T [e] := ⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ => by simp at hi⟩
  have hEs : dartPathStart T [e] hE.1 = u₁ := hev
  have hEe : dartPathEnd T [e] hE.1 = u₂ := heh
  obtain ⟨hQ1, hQ1_s, hQ1_e⟩ := dartPath_append hP1r hE (hP1r_e.trans hEs.symm)
  obtain ⟨hQ, hQ_s, hQ_e⟩ := dartPath_append hQ1 hP₂ ((hQ1_e.trans hEe).trans hP₂_s.symm)
  set Q := (P₁r ++ [e]) ++ P₂
  have hQ_len : Q.length = P₁.length + 1 + P₂.length := by
    simp only [Q, List.length_append, List.length_singleton, P₁r, dartPathRev_length]
  have hP1r_len : P₁r.length = P₁.length := dartPathRev_length T P₁
  -- Vertex list of `Q` is `[v₁, ...(P₁ tail reversed)..., u₁, u₂, ...(P₂ tail)...]` with end `v₂`:
  have hQ_vert_in : ∀ (k : ℕ) (hk : k < Q.length),
      (k < P₁.length → T.vert (Q[k]'hk) ∈ (P₁.map T.vert).tail ∨ T.vert (Q[k]'hk) = v₁) ∧
      (k = P₁.length → T.vert (Q[k]'hk) = u₁) ∧
      (P₁.length < k → T.vert (Q[k]'hk) ∈ P₂.map T.vert) := by
    intro k hk; refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
    · have h1 : Q[k]'hk = P₁r[k]'(by omega) := by
        dsimp only [Q]; rw [List.getElem_append_left (by simp [hP1r_len]; omega), List.getElem_append_left (by omega)]
      rw [h1]; dsimp only [P₁r]; rw [dartPathRev_getElem]
      change T.head (P₁[P₁.length - 1 - k]'(by omega)) ∈ _ ∨ _
      by_cases hk0 : k = 0
      · right; rw [show P₁[P₁.length - 1 - k]'(by omega) = P₁.getLast hP₁.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
        exact hP₁_e
      · left; rw [hP₁.2 ⟨P₁.length - 1 - k, by omega⟩]
        have hl : P₁.length - 1 - k < (P₁.map T.vert).tail.length := by simp; omega
        have : (P₁.map T.vert).tail[P₁.length - 1 - k]'hl = T.vert (P₁[P₁.length - 1 - k + 1]'(by omega)) := by
          rw [List.getElem_tail, List.getElem_map]
        rw [← this]; exact List.getElem_mem hl
    · have h1 : Q[k]'hk = e := by
        dsimp only [Q]; rw [List.getElem_append_left (by simp [hP1r_len]; omega),
          List.getElem_append_right (by omega)]
        simp [hP1r_len, heq]
      rw [h1]; exact hev
    · have h1 : Q[k]'hk = P₂[k - (P₁.length + 1)]'(by omega) := by
        dsimp only [Q]; rw [List.getElem_append_right (by simp [hP1r_len]; omega)]
        congr 1; simp [hP1r_len]
      rw [h1]; exact List.mem_map_of_mem (List.getElem_mem _)
  have hQ_nod : (Q.map T.vert).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map] at heq
    suffices ∀ i j (hi : i < Q.length) (hj : j < Q.length), i < j → T.vert (Q[i]'hi) = T.vert (Q[j]'hj) → False by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact this a b ha hb h heq
      · exact this b a hb ha h heq.symm
    intro i j hi hj hlt hij
    by_cases hi1 : i < P₁.length
    · have hvi := (hQ_vert_in i hi).1 hi1
      by_cases hj1 : j < P₁.length
      · have hqi : Q[i]'hi = T.twin (P₁[P₁.length - 1 - i]'(by omega)) := by
          dsimp only [Q]; rw [List.getElem_append_left (by simp [hP1r_len]; omega), List.getElem_append_left (by omega)]
          exact dartPathRev_getElem T P₁ _
        have hqj : Q[j]'hj = T.twin (P₁[P₁.length - 1 - j]'(by omega)) := by
          dsimp only [Q]; rw [List.getElem_append_left (by simp [hP1r_len]; omega), List.getElem_append_left (by omega)]
          exact dartPathRev_getElem T P₁ _
        rw [hqi, hqj] at hij
        change T.head (P₁[P₁.length - 1 - i]'(by omega)) = T.head (P₁[P₁.length - 1 - j]'(by omega)) at hij
        rw [hP₁.2 ⟨P₁.length - 1 - j, by omega⟩] at hij
        by_cases hi0 : i = 0
        · rw [show P₁[P₁.length - 1 - i]'(by omega) = P₁.getLast hP₁.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hij
          change dartPathEnd T P₁ hP₁.1 = _ at hij; rw [hP₁_e] at hij
          exact hP₁_no_end _ (List.getElem_mem _) hij.symm
        · rw [hP₁.2 ⟨P₁.length - 1 - i, by omega⟩] at hij
          have hinj := List.nodup_iff_injective_getElem.mp hP₁_nod
          have := congrArg Fin.val (hinj (a₁ := ⟨P₁.length - 1 - i + 1, by simp; omega⟩)
            (a₂ := ⟨P₁.length - 1 - j + 1, by simp; omega⟩) (by simpa using hij))
          dsimp only at this; omega
      · by_cases hje : j = P₁.length
        · rw [(hQ_vert_in j hj).2.1 hje] at hij
          rcases hvi with ht | hv1
          · obtain ⟨t, htlt, hteq⟩ := List.getElem_of_mem ht
            simp only [List.length_tail, List.length_map] at htlt
            rw [List.getElem_tail, List.getElem_map] at hteq
            have hinj := List.nodup_iff_injective_getElem.mp hP₁_nod
            have := congrArg Fin.val (hinj (a₁ := ⟨t + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hP1pos]⟩)
              (by simpa [dartPathStart] using hteq.trans (hij.trans hP₁_s.symm)))
            dsimp only at this; omega
          · exact hu1v1 (hij.symm.trans hv1)
        · have hvj := (hQ_vert_in j hj).2.2 (by omega)
          have hvi' : T.vert (Q[i]'hi) ∈ P₁.map T.vert ∨ T.vert (Q[i]'hi) = v₁ := by
            rcases hvi with ht | h; exact Or.inl (List.mem_of_mem_tail ht); exact Or.inr h
          exact (hdisj _ hvi').1 (hij ▸ hvj)
    · by_cases hie : i = P₁.length
      · have hvi := (hQ_vert_in i hi).2.1 hie
        have hvj := (hQ_vert_in j hj).2.2 (by omega)
        have hu1_in : u₁ ∈ P₁.map T.vert := List.mem_map.mpr ⟨d₁, List.getElem_mem hP1pos, hP₁_s⟩
        exact (hdisj u₁ (Or.inl hu1_in)).1 ((hvi.symm.trans hij) ▸ hvj)
      · have hqi : Q[i]'hi = P₂[i - (P₁.length + 1)]'(by omega) := by
          dsimp only [Q]; rw [List.getElem_append_right (by simp [hP1r_len]; omega)]; congr 1; simp [hP1r_len]
        have hqj : Q[j]'hj = P₂[j - (P₁.length + 1)]'(by omega) := by
          dsimp only [Q]; rw [List.getElem_append_right (by simp [hP1r_len]; omega)]; congr 1; simp [hP1r_len]
        rw [hqi, hqj] at hij
        have hinj := List.nodup_iff_injective_getElem.mp hP₂_nod
        have := congrArg Fin.val (hinj (a₁ := ⟨i - (P₁.length + 1), by simp; omega⟩)
          (a₂ := ⟨j - (P₁.length + 1), by simp; omega⟩) (by simpa using hij))
        dsimp only at this; omega
  have hQ_no_end : ∀ d ∈ Q, T.vert d ≠ v₂ := by
    intro d hd hdv2; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    by_cases hk1 : k < P₁.length
    · have hvk := (hQ_vert_in k hk).1 hk1
      have hvk' : T.vert (Q[k]'hk) ∈ P₁.map T.vert ∨ T.vert (Q[k]'hk) = v₁ := by
        rcases hvk with ht | h; exact Or.inl (List.mem_of_mem_tail ht); exact Or.inr h
      exact (hdisj _ hvk').2 hdv2
    · by_cases hke : k = P₁.length
      · exact hu1v2 ((hQ_vert_in k hk).2.1 hke |>.symm.trans hdv2)
      · have hqk : Q[k]'hk = P₂[k - (P₁.length + 1)]'(by omega) := by
          dsimp only [Q]; rw [List.getElem_append_right (by simp [hP1r_len]; omega)]; congr 1; simp [hP1r_len]
        rw [hqk] at hdv2; exact hP₂_no_end _ (List.getElem_mem _) hdv2
  -- Build `Cut = Q.toFinset ∪ Q.toFinset.image T.twin` and `V_T = (Q.map T.vert).toFinset ∪ {v₂}`:
  set Cut : Finset D := Q.toFinset ∪ Q.toFinset.image T.twin
  set V_T : Finset V := (Q.map T.vert).toFinset ∪ {v₂}
  have hQ_ne_tw : ∀ d ∈ Q, T.twin d ∉ Q := by
    intro d hd htw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd; obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem htw
    have h1 : T.vert (Q[j]'hj) = T.head (Q[i]'hi) := by rw [hjeq]; rfl
    have h2 : T.head (Q[j]'hj) = T.vert (Q[i]'hi) := by rw [hjeq]; unfold DartTri.head; rw [T.twin_invol]
    by_cases hil : i + 1 < Q.length
    · rw [hQ.2 ⟨i, by omega⟩] at h1
      have hinj := List.nodup_iff_injective_getElem.mp hQ_nod
      have hje : j = i + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i + 1, by simp [hil]⟩) (by simpa using h1))
      by_cases hjl : j + 1 < Q.length
      · rw [hQ.2 ⟨j, by omega⟩] at h2
        have := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨i, by simp [hi]⟩) (by simpa using h2))
        dsimp only at this; omega
      · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at h2
        change dartPathEnd T Q hQ.1 = _ at h2; rw [hQ_e, hP₂_e] at h2
        exact hQ_no_end _ (List.getElem_mem hi) h2.symm
    · rw [show Q[i]'hi = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at h1
      change _ = dartPathEnd T Q hQ.1 at h1; rw [hQ_e, hP₂_e] at h1
      exact hQ_no_end _ (List.getElem_mem hj) h1
  have hforest : IsForestDarts T Cut := by
    let idx (k : ℕ) : V := if h : k < Q.length then T.vert (Q[k]'h) else v₂
    have hidx_inj : ∀ a b, a ≤ Q.length → b ≤ Q.length → idx a = idx b → a = b := by
      intro a b ha hb heq
      by_cases hal : a < Q.length <;> by_cases hbl : b < Q.length
      · simp only [idx, hal, hbl, ↓reduceDIte] at heq
        have hinj := List.nodup_iff_injective_getElem.mp hQ_nod
        exact congrArg Fin.val (hinj (a₁ := ⟨a, by simp [hal]⟩) (a₂ := ⟨b, by simp [hbl]⟩) (by simpa using heq))
      · simp only [idx, hal, hbl, ↓reduceDIte] at heq; exact absurd heq (hQ_no_end _ (List.getElem_mem hal))
      · simp only [idx, hal, hbl, ↓reduceDIte] at heq; exact absurd heq.symm (hQ_no_end _ (List.getElem_mem hbl))
      · omega
    have hhead : ∀ k (hk : k < Q.length), T.head (Q[k]'hk) = idx (k + 1) := fun k hk => by
      dsimp only [idx]; by_cases hlt : k + 1 < Q.length
      · simp only [hlt, ↓reduceDIte]; exact hQ.2 ⟨k, by omega⟩
      · simp only [hlt, ↓reduceDIte]
        rw [show Q[k]'hk = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]; exact hQ_e.trans hP₂_e
    have hstep : ∀ d ∈ Cut, ∃ (k : ℕ) (hk : k < Q.length),
        ((T.vert d = idx k ∧ T.head d = idx (k + 1) ∧ d = Q[k]'hk) ∨
         (T.vert d = idx (k + 1) ∧ T.head d = idx k ∧ d = T.twin (Q[k]'hk))) := by
      intro d hd; rcases Finset.mem_union.mp hd with ha | hb
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
        exact ⟨k, hk, Or.inl ⟨by simp [idx, hk], hhead k hk, rfl⟩⟩
      · rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
        exact ⟨k, hk, Or.inr ⟨hhead k hk, by unfold DartTri.head; rw [T.twin_invol]; simp [idx, hk], rfl⟩⟩
    intro L hLne hLin hLch hLnb
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
    have hk_ex : ∀ i : Fin L.length, ∃ k ≤ Q.length, idx k = T.vert L[i] := fun i => by
      obtain ⟨k, hk, h | h⟩ := hstep L[i] (hLin _ (List.getElem_mem _))
      · exact ⟨k, by omega, h.1.symm⟩
      · exact ⟨k + 1, by omega, h.1.symm⟩
    let K : Fin L.length → ℕ := fun i => (hk_ex i).choose
    have hK_le : ∀ i, K i ≤ Q.length := fun i => (hk_ex i).choose_spec.1
    have hK_v : ∀ i, idx (K i) = T.vert L[i] := fun i => (hk_ex i).choose_spec.2
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L.length)) K ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
    let iprev : Fin L.length := ⟨(imax.val + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
    have hnext_iprev : (iprev.val + 1) % L.length = imax.val := by
      dsimp only [iprev]; have hlt := imax.isLt
      by_cases h0 : imax.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length), Nat.sub_add_cancel hLpos, Nat.mod_self]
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
    · rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ hx
  have hCut_V : ∀ d ∈ Cut, T.vert d ∈ V_T := fun d hd => by
    rcases Finset.mem_union.mp hd with ha | hb
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp ha)))
    · rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      change T.head (Q[k]'hk) ∈ V_T
      by_cases hkl : k + 1 < Q.length
      · rw [hQ.2 ⟨k, by omega⟩]
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hkl)))
      · rw [show Q[k]'hk = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
        change dartPathEnd T Q hQ.1 ∈ V_T; rw [hQ_e, hP₂_e]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hVT_conn : ∀ α : V → ℤ, (∀ d ∈ Cut, α (T.head d) = α (T.vert d)) → ∃ c : ℤ, ∀ v ∈ V_T, α v = c := by
    intro α hα; refine ⟨α v₁, fun v hv => ?_⟩
    have hwalk : ∀ k (hk : k < Q.length), α (T.vert (Q[k]'hk)) = α v₁ := by
      intro k; induction k with
      | zero => intro _; exact congrArg α (hQ_s.trans (hQ1_s.trans hP1r_s))
      | succ m ih =>
        intro hm
        have hstep := hα (Q[m]'(by omega)) (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)))
        rw [hQ.2 ⟨m, by omega⟩] at hstep; exact hstep.trans (ih (by omega))
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact hwalk k hk
    · rw [Finset.mem_singleton.mp h2, ← hP₂_e, ← hQ_e]; unfold dartPathEnd
      rw [List.getLast_eq_getElem]
      have hstep := hα (Q[Q.length - 1]'(by have := List.length_pos_of_ne_nil hQ.1; omega))
        (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)))
      exact hstep.trans (hwalk _ _)
  have hv1_in : v₁ ∈ V_T := Finset.mem_union_left _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨Q[0]'(List.length_pos_of_ne_nil hQ.1), List.getElem_mem _, hQ_s.trans (hQ1_s.trans hP1r_s)⟩))
  have hu1_in : u₁ ∈ V_T := Finset.mem_union_left _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨Q[P₁.length]'(by omega), List.getElem_mem _, (hQ_vert_in P₁.length (by omega)).2.1 rfl⟩))
  have hu2_in : u₂ ∈ V_T := Finset.mem_union_left _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨Q[P₁.length + 1]'(by omega), List.getElem_mem _, by
      dsimp only [Q]; rw [List.getElem_append_right (by simp [hP1r_len])]; simp [hP1r_len]; exact hP₂_s⟩))
  have hv2_in : v₂ ∈ V_T := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hVT_exc : ∀ v : V, G.deg v ≠ 6 → v ∈ V_T := fun v hv => by
    rcases honly v hv with rfl | rfl | rfl | rfl <;> assumption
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
  -- Characterize darts in `Cut` at any vertex `Q[k]` (`0 ≤ k < Q.length`) or at `v₂`:
  have hCut_at_Q : ∀ (k : ℕ) (hk : k < Q.length) (x : D), T.vert x = T.vert (Q[k]'hk) → x ∈ Cut →
      x = Q[k]'hk ∨ (0 < k ∧ x = T.twin (Q[k - 1]'(by omega))) := by
    intro k hk x hvx hxC; rcases Finset.mem_union.mp hxC with ha | hb
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
      have hinj := List.nodup_iff_injective_getElem.mp hQ_nod
      have hjeq : j = k := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨k, by simp [hk]⟩) (by simpa using hvx))
      left; congr 1
    · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
      by_cases hjl : j + 1 < Q.length
      · change T.head (Q[j]'hj) = _ at hvx; rw [hQ.2 ⟨j, by omega⟩] at hvx
        have hinj := List.nodup_iff_injective_getElem.mp hQ_nod
        have hjeq : j + 1 = k := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨k, by simp [hk]⟩) (by simpa using hvx))
        right; refine ⟨by omega, by congr 2; omega⟩
      · exfalso; change T.head (Q[j]'hj) = _ at hvx
        rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hvx
        change dartPathEnd T Q hQ.1 = _ at hvx; rw [hQ_e, hP₂_e] at hvx
        exact hQ_no_end _ (List.getElem_mem hk) hvx.symm
  -- Note `Q[P₁.length - 1] = T.twin d₁`, `Q[P₁.length] = e`, `Q[P₁.length + 1] = d₂`!
  have hQ_m1 : Q[P₁.length - 1]'(by omega) = T.twin d₁ := by
    dsimp only [Q]; rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega), List.getElem_append_left (by omega)]
    rw [dartPathRev_getElem]; congr 2; omega
  have hQ_m0 : Q[P₁.length]'(by omega) = e := by
    dsimp only [Q]; rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega), List.getElem_append_right (by omega)]
    simp [hP1r_len]
  have hQ_p1 : Q[P₁.length + 1]'(by omega) = d₂ := by
    dsimp only [Q]; rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega)]; simp [hP1r_len]; rfl
  have hCut_at_u1 : ∀ x ∈ Cut, T.vert x = u₁ → x = d₁ ∨ x = e := by
    intro x hx hvx
    have hv' : T.vert x = T.vert (Q[P₁.length]'(by omega)) := hvx.trans (by rw [hQ_m0]; exact hev.symm)
    rcases hCut_at_Q P₁.length (by omega) x hv' hx with h | ⟨_, h⟩
    · right; rwa [hQ_m0] at h
    · left; rw [hQ_m1, T.twin_invol] at h; exact h
  have hCut_at_u2 : ∀ x ∈ Cut, T.vert x = u₂ → x = T.twin e ∨ x = d₂ := by
    intro x hx hvx
    have hv' : T.vert x = T.vert (Q[P₁.length + 1]'(by omega)) := hvx.trans (by rw [hQ_p1]; exact hP₂_s.symm)
    rcases hCut_at_Q (P₁.length + 1) (by omega) x hv' hx with h | ⟨_, h⟩
    · right; rwa [hQ_p1] at h
    · left
      have hq_idx : Q[P₁.length + 1 - 1]'(by omega) = Q[P₁.length]'(by omega) := by congr 1
      rw [hq_idx, hQ_m0] at h; exact h
  -- Apply `single_arm_frame_and_shoelace` to `P₁` and `P₂`:
  have hP1_sub_VT : ∀ x ∈ P₁, T.vert x ∈ V_T := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    by_cases hj0 : j = 0
    · subst hj0; rw [show T.vert (P₁[0]'hj) = u₁ from hP₁_s]; exact hu1_in
    · have hk : P₁.length - j < P₁.length := by omega
      have hq : T.vert (Q[P₁.length - j]'(by omega)) = T.vert (P₁[j]'hj) := by
        dsimp only [Q]; rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega), List.getElem_append_left (by omega)]
        rw [dartPathRev_getElem]
        change T.head (P₁[P₁.length - 1 - (P₁.length - j)]'(by omega)) = _
        have h1 := hP₁.2 ⟨j - 1, by omega⟩; dsimp only at h1
        exact (by congr 2; omega : T.head (P₁[P₁.length - 1 - (P₁.length - j)]'(by omega)) = T.head (P₁[j - 1]'(by omega))).trans
          (h1.trans (by congr 2; omega))
      rw [← hq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))
  have hP2_sub_VT : ∀ x ∈ P₂, T.vert x ∈ V_T := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hq : Q[P₁.length + 1 + j]'(by omega) = P₂[j]'hj := by
      dsimp only [Q]; rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton, hP1r_len]; omega
    rw [← hq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))
  have hP1_int_only : ∀ i : Fin (P₁.length - 1), ∀ x : D, T.vert x = T.vert (P₁[i.val + 1]'(by omega)) → x ∈ Cut →
      x = T.twin (P₁[i.val]'(by omega)) ∨ x = P₁[i.val + 1]'(by omega) := by
    intro i x hvx hxC
    have hk : P₁.length - (i.val + 1) < Q.length := by omega
    have hqk_v : T.vert (Q[P₁.length - (i.val + 1)]'hk) = T.vert (P₁[i.val + 1]'(by omega)) := by
      dsimp only [Q]; rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega), List.getElem_append_left (by omega)]
      rw [dartPathRev_getElem]
      change T.head (P₁[P₁.length - 1 - (P₁.length - (i.val + 1))]'(by omega)) = _
      have h1 := hP₁.2 i
      exact (by congr 2; omega : T.head (P₁[P₁.length - 1 - (P₁.length - (i.val + 1))]'(by omega)) = T.head (P₁[i.val]'(by omega))).trans h1
    rcases hCut_at_Q (P₁.length - (i.val + 1)) hk x (hvx.trans hqk_v.symm) hxC with h | ⟨_, h⟩
    · left; rw [h]; dsimp only [Q]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega), List.getElem_append_left (by omega)]
      rw [dartPathRev_getElem]; congr 2; omega
    · right; rw [h]; dsimp only [Q]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega), List.getElem_append_left (by omega)]
      rw [dartPathRev_getElem, T.twin_invol]; congr 1; omega
  have hP1_end_only : ∀ x : D, T.vert x = v₁ → x ∈ Cut → x = T.twin (P₁.getLast hP₁.1) := by
    intro x hvx hxC
    have hq0_v : T.vert (Q[0]'(by omega)) = v₁ := hQ_s.trans (hQ1_s.trans hP1r_s)
    rcases hCut_at_Q 0 (by omega) x (hvx.trans hq0_v.symm) hxC with h | ⟨h0, _⟩
    · rw [h]; dsimp only [Q]; rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega), List.getElem_append_left (by omega)]
      rw [dartPathRev_getElem, List.getLast_eq_getElem]; congr 2
    · omega
  have hP2_int_only : ∀ i : Fin (P₂.length - 1), ∀ x : D, T.vert x = T.vert (P₂[i.val + 1]'(by omega)) → x ∈ Cut →
      x = T.twin (P₂[i.val]'(by omega)) ∨ x = P₂[i.val + 1]'(by omega) := by
    intro i x hvx hxC
    have hq_eq : ∀ j (hj : j < P₂.length), Q[P₁.length + 1 + j]'(by omega) = P₂[j]'hj := fun j hj => by
      dsimp only [Q]; rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hP1r_len]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton, hP1r_len]; omega
    rcases hCut_at_Q (P₁.length + 1 + (i.val + 1)) (by omega) x (by rw [hq_eq]; exact hvx) hxC with h | ⟨_, h⟩
    · right; rw [hq_eq] at h; exact h
    · left
      have hq_idx : Q[P₁.length + 1 + (i.val + 1) - 1]'(by omega) = Q[P₁.length + 1 + i.val]'(by omega) := by congr 1
      rw [hq_idx, hq_eq] at h; exact h
  have hP2_end_only : ∀ x : D, T.vert x = v₂ → x ∈ Cut → x = T.twin (P₂.getLast hP₂.1) := by
    intro x hvx hxC; rcases Finset.mem_union.mp hxC with ha | hb
    · exact absurd hvx (hQ_no_end x (List.mem_toFinset.mp ha))
    · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
      by_cases hjl : j + 1 < Q.length
      · exfalso; change T.head (Q[j]'hj) = v₂ at hvx; rw [hQ.2 ⟨j, by omega⟩] at hvx
        exact hQ_no_end _ (List.getElem_mem hjl) hvx
      · congr 1
        have hj_eq : j = P₁.length + 1 + (P₂.length - 1) := by omega
        rw [List.getLast_eq_getElem]
        dsimp only [Q]; rw [List.getElem_append_right (by simp [hP1r_len]; omega)]; congr 1; simp [hP1r_len]; omega
  have hArm1 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hP₁ hP₁_reg
    (fun x hx => hVT_int _ (hP1_sub_VT x hx) x rfl)
    (fun i x hx => hVT_int _ (hP1_sub_VT _ (List.getElem_mem _)) x hx)
    (fun x hx => hVT_int v₁ hv1_in x (hx.trans hP₁_e))
    hP1_int_only (fun x hx => hP1_end_only x (hx.trans hP₁_e))
  have hArm2 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hP₂ hP₂_reg
    (fun x hx => hVT_int _ (hP2_sub_VT x hx) x rfl)
    (fun i x hx => hVT_int _ (hP2_sub_VT _ (List.getElem_mem _)) x hx)
    (fun x hx => hVT_int v₂ hv2_in x (hx.trans hP₂_e))
    hP2_int_only (fun x hx => hP2_end_only x (hx.trans hP₂_e))
  -- Step `rotVInv` around `u₁` (from `twin d₁` to `e` and from `twin e` to `d₁`) and around `u₂` (from `e` to `d₂` and from `twin d₂` to `twin e`):
  have hrot_step : ∀ (u : V) (hu : u ∈ V_T) (da db : D) (r : ℕ),
      T.vert da = u → T.vert db = u → (∀ x ∈ Cut, T.vert x = u → x = da ∨ x = db) →
      0 < r → r < G.deg u → T.rotVInv^[r] da = db →
      (frame db).1 = (stepTwin (frame (T.twin da))).1 ∧
      (frame db).2 = (stepTwin (frame (T.twin da))).2 - Fin.ofNat 6 r := by
    intro u hu da db r hva hvb honly_u hr0 hrlt hreq
    have hnf_eq : T.nextF (T.twin da) = T.rotVInv da := rfl
    have hreach : T.rotVInv^[r - 1] (T.nextF (T.twin da)) = db := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (r - 1) da, show (r - 1).succ = r by omega]; exact hreq
    have huncut : ∀ m < r - 1, T.rotVInv^[m] (T.nextF (T.twin da)) ∈ DiskD ∧
        T.twin (T.rotVInv^[m] (T.nextF (T.twin da))) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF (T.twin da)) ∉ Cut := by
      intro m hm
      have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin da))) = u := by
        rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]; exact hva
      have ⟨h1, h2⟩ := hVT_int u hu _ hv
      refine ⟨h1, h2, fun hcut => ?_⟩
      have hidx : T.rotVInv^[m] (T.nextF (T.twin da)) = T.rotVInv^[m + 1] da := by
        rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m da]
      rcases honly_u _ hcut hv with heq | heq
      · rw [hidx] at heq; exact rotVInv_inj_lt G.toPlaneTri da (by omega) (by rw [hva]; omega) heq
      · rw [hidx, ← hreq] at heq
        have hcancel : ∀ n : ℕ, ∀ x : D, T.rotV^[n] (T.rotVInv^[n] x) = x := fun n => by
          induction n with | zero => intro _; rfl | succ t iht =>
            intro x; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, iht]
        have h1' := congrArg (T.rotV^[m + 1]) heq
        have hsp : T.rotVInv^[r] da = T.rotVInv^[m + 1] (T.rotVInv^[r - (m + 1)] da) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hsp, hcancel, hcancel] at h1'
        exact rotVInv_inj_lt G.toPlaneTri da (by omega) (by rw [hva]; omega) h1'.symm
    have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin da)) (r - 1) huncut
    rw [hreach, hfr_nf (T.twin da) (hVT_int u hu da hva).2] at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2]; unfold stepNextF stepTwin; dsimp only
    have hfin : (2 : Fin 6) - Fin.ofNat 6 (r - 1) = 3 - Fin.ofNat 6 r := by
      have h1 : Fin.ofNat 6 r = Fin.ofNat 6 (r - 1) + 1 := by ext; simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]; omega
      rw [h1]; generalize Fin.ofNat 6 (r - 1) = x; fin_cases x <;> decide
    rw [add_sub_assoc, hfin, ← add_sub_assoc]
  have hd1_v : T.vert d₁ = u₁ := hP₁_s
  have hd2_v : T.vert d₂ = u₂ := hP₂_s
  have hrot1_back : T.rotVInv^[G.deg u₁ - r₁] e = d₁ := by
    rw [← hrot1, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hr1_lt), ← hd1_v]
    exact rotVInv_pow_deg G.toPlaneTri d₁
  have hrot2_back : T.rotVInv^[G.deg u₂ - r₂] d₂ = T.twin e := by
    rw [← hrot2, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hr2_lt)]
    have hte_v : T.vert (T.twin e) = u₂ := heh
    rw [← hte_v]; exact rotVInv_pow_deg G.toPlaneTri (T.twin e)
  have hs_u1_fwd := hrot_step u₁ hu1_in d₁ e r₁ hd1_v hev hCut_at_u1 hr1_pos hr1_lt hrot1
  have hs_u1_bwd := hrot_step u₁ hu1_in e d₁ (G.deg u₁ - r₁) hev hd1_v
    (fun x hx hvx => (hCut_at_u1 x hx hvx).symm) (by omega) (by omega) hrot1_back
  have hs_u2_fwd := hrot_step u₂ hu2_in (T.twin e) d₂ r₂ heh hd2_v hCut_at_u2 hr2_pos hr2_lt hrot2
  have hs_u2_bwd := hrot_step u₂ hu2_in d₂ (T.twin e) (G.deg u₂ - r₂) hd2_v heh
    (fun x hx hvx => (hCut_at_u2 x hx hvx).symm) (by omega) (by omega) hrot2_back
  -- Express everything in terms of `α := (frame d₁).2`, `p₁ := (frame d₁).1`:
  set α := (frame d₁).2
  set p₁ := (frame d₁).1
  set k₁ := -Fin.ofNat 6 (G.deg v₁)
  set k₂ := -Fin.ofNat 6 (G.deg v₂)
  set k_u2 := -Fin.ofNat 6 (G.deg u₂)
  set k_e := k₂ + k_u2
  set θ_e : Fin 6 := -Fin.ofNat 6 r₁
  set θ₂ : Fin 6 := θ_e + 3 - Fin.ofNat 6 r₂
  set a₁ := ∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg 0 i)
  set e_vec := unitVec θ_e
  set a₂ := ∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg θ₂ i)
  set c₁ := eSub a₁ (rotEis k₁ a₁)
  set c_e := rotEis k₁ (eSub e_vec (rotEis k_e e_vec))
  set c₂ := rotEis k₁ (eSub a₂ (rotEis k₂ a₂))
  have hrot_eSub : ∀ (m : Fin 6) (u v : Eis), rotEis m (eSub u v) = eSub (rotEis m u) (rotEis m v) := by
    intro m ⟨u1, u2⟩ ⟨v1, v2⟩; fin_cases m <;> (ext <;> simp [eSub, rotEis] <;> ring)
  have hrot_sub_comm : ∀ (m k : Fin 6) (a : Eis),
      eSub (rotEis m a) (rotEis k (rotEis m a)) = rotEis m (eSub a (rotEis k a)) := by
    intro m k a; rw [hrot_eSub, rotEis_add, add_comm k m, ← rotEis_add]
  have hjump : ∀ (p Δ : Eis) (k : Fin 6),
      (EisIso.rotAround (eAdd p Δ) k).apply p = eAdd p (eSub Δ (rotEis k Δ)) := by
    intro ⟨px, py⟩ ⟨dx, dy⟩ k; fin_cases k <;> (ext <;> simp [EisIso.rotAround_apply, eAdd, eSub, rotEis] <;> ring)
  have hΔ1 : (∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg (frame d₁).2 i)) = rotEis α a₁ := by
    have h := sum_unitVec_pathDirs_shift G.toPlaneTri P₁ hP₁ hP₁_reg α 0; rwa [add_zero] at h
  -- Frame of `e`:
  have hfe_dir : (frame e).2 = α + k₁ + θ_e := by
    have hb0 := hArm1.2.2.1 ⟨0, hP1pos⟩; dsimp only at hb0; rw [hP₁_e] at hb0
    rw [hs_u1_fwd.2, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]
    unfold EisIso.applyFrame EisIso.rotAround; dsimp only
    change k₁ + α - Fin.ofNat 6 r₁ = α + k₁ + -Fin.ofNat 6 r₁; abel
  have hfe_pos : (frame e).1 = eAdd p₁ (rotEis α c₁) := by
    have hb0 := hArm1.2.2.1 ⟨0, hP1pos⟩; dsimp only at hb0; rw [hP₁_e, hΔ1] at hb0
    rw [hs_u1_fwd.1, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]; unfold EisIso.applyFrame; dsimp only
    rw [hjump p₁ (rotEis α a₁) k₁, hrot_sub_comm]
  -- Frame of `d₂`:
  have hfd2_dir : (frame d₂).2 = (α + k₁) + θ₂ := by
    rw [hs_u2_fwd.2, T.twin_invol]; unfold stepTwin; dsimp only; rw [hfe_dir]; dsimp only [θ₂]; abel
  have hfd2_pos : (frame d₂).1 = eAdd (frame e).1 (rotEis (α + k₁) e_vec) := by
    rw [hs_u2_fwd.1, T.twin_invol]; unfold stepTwin; dsimp only; rw [hfe_dir, ← unitVec_add]
  have hΔ2 : (∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg (frame d₂).2 i)) = rotEis (α + k₁) a₂ := by
    rw [hfd2_dir]; exact sum_unitVec_pathDirs_shift G.toPlaneTri P₂ hP₂ hP₂_reg (α + k₁) θ₂
  -- Frame of `twin e`:
  have hfte_dir : (frame (T.twin e)).2 = (α + k₁ + k_e) + (θ_e + 3) := by
    have hb0 := hArm2.2.2.1 ⟨0, hP2pos⟩; dsimp only at hb0; rw [hP₂_e] at hb0
    rw [hs_u2_bwd.2, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]
    unfold EisIso.applyFrame EisIso.rotAround; dsimp only; rw [hfd2_dir]
    have hdiff : Fin.ofNat 6 (G.deg u₂) = Fin.ofNat 6 r₂ + Fin.ofNat 6 (G.deg u₂ - r₂) := by
      ext; simp only [Fin.val_ofNat, Fin.val_add]; omega
    change k₂ + (α + k₁ + (θ_e + 3 - Fin.ofNat 6 r₂)) - Fin.ofNat 6 (G.deg u₂ - r₂) =
      α + k₁ + (k₂ + -Fin.ofNat 6 (G.deg u₂)) + (θ_e + 3)
    rw [hdiff]; abel
  have hfte_pos : (frame (T.twin e)).1 = eAdd (frame d₂).1 (rotEis α c₂) := by
    have hb0 := hArm2.2.2.1 ⟨0, hP2pos⟩; dsimp only at hb0; rw [hP₂_e, hΔ2] at hb0
    rw [hs_u2_bwd.1, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]; unfold EisIso.applyFrame; dsimp only
    rw [hjump (frame d₂).1 (rotEis (α + k₁) a₂) k₂, hrot_sub_comm, ← rotEis_add]
  -- Closure at `u₁`: `p₁ = (stepTwin (frame (twin e))).1 = (frame (twin e)).1 + unitVec (frame (twin e)).2`!
  have hunit_add3 : ∀ d : Fin 6, unitVec (d + 3) = eNeg (unitVec d) := fun d => by fin_cases d <;> rfl
  have hp1_close : p₁ = eAdd (frame (T.twin e)).1 (eNeg (rotEis (α + k₁ + k_e) e_vec)) := by
    have h1 := hs_u1_bwd.1; unfold stepTwin at h1; dsimp only at h1
    rw [hfte_dir, ← unitVec_add, hunit_add3] at h1
    have hneg_rot : ∀ (m : Fin 6) (u : Eis), rotEis m (eNeg u) = eNeg (rotEis m u) := fun m ⟨x, y⟩ => by
      fin_cases m <;> (ext <;> simp [rotEis, eNeg] <;> ring)
    rw [hneg_rot] at h1; exact h1
  have hsum_rot : rotEis α (eAdd (eAdd c₁ c_e) c₂) = (0, 0) := by
    have h1 := hp1_close
    rw [hfte_pos, hfd2_pos, hfe_pos] at h1
    have hce_eq : rotEis α c_e = eAdd (rotEis (α + k₁) e_vec) (eNeg (rotEis (α + k₁ + k_e) e_vec)) := by
      dsimp only [c_e]; rw [rotEis_add, hrot_eSub, rotEis_add]
      generalize rotEis (α + k₁) e_vec = u; generalize rotEis (α + k₁ + k_e) e_vec = v
      rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩; ext <;> simp [eSub, eAdd, eNeg] <;> ring
    have h2 : eAdd p₁ (rotEis α (eAdd (eAdd c₁ c_e) c₂)) = p₁ := by
      rw [rotEis_eAdd, rotEis_eAdd, hce_eq]
      generalize p₁ = pp at h1 ⊢; generalize rotEis α c₁ = s1 at h1 ⊢
      generalize rotEis (α + k₁) e_vec = se at h1 ⊢
      generalize rotEis (α + k₁ + k_e) e_vec = se' at h1 ⊢
      generalize rotEis α c₂ = s2 at h1 ⊢
      rcases pp with ⟨px, py⟩; rcases s1 with ⟨s1x, s1y⟩; rcases se with ⟨sex, sey⟩
      rcases se' with ⟨se'x, se'y⟩; rcases s2 with ⟨s2x, s2y⟩
      have hx := congrArg Prod.fst h1; have hy := congrArg Prod.snd h1
      simp only [eAdd, eNeg] at hx hy ⊢; ext <;> omega
    generalize p₁ = pp at h2; generalize rotEis α (eAdd (eAdd c₁ c_e) c₂) = ss at h2 ⊢
    rcases pp with ⟨px, py⟩; rcases ss with ⟨sx, sy⟩
    have hx := congrArg Prod.fst h2; have hy := congrArg Prod.snd h2
    simp only [eAdd] at hx hy; exact Prod.ext (by omega) (by omega)
  have hsum_c : eAdd (eAdd c₁ c_e) c₂ = (0, 0) := by
    have h := congrArg (rotEis (-α)) hsum_rot
    rw [rotEis_add, neg_add_cancel, rotEis_zero] at h
    rw [h]; generalize α = α0; fin_cases α0 <;> rfl
  -- Shoelace evaluation: split `∑_{Cut} dartShoelace (frame d)` into `P₁` + `{e, twin e}` + `P₂`!
  have hQ_nod_d : Q.Nodup := List.Nodup.of_map T.vert hQ_nod
  have hd_disj : Disjoint Q.toFinset (Q.toFinset.image T.twin) := Finset.disjoint_left.mpr fun d h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
    exact hQ_ne_tw x (List.mem_toFinset.mp hx) (List.mem_toFinset.mp h1)
  have himg : Q.toFinset.image T.twin = (Q.map T.twin).toFinset := by ext x; simp
  rw [Finset.sum_union hd_disj, List.sum_toFinset _ hQ_nod_d, himg,
      List.sum_toFinset _ (hQ_nod_d.map fun a b h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)] at hsh
  have hP1r_sum : (P₁r.map (fun d => dartShoelace (frame d))).sum = ((P₁.map T.twin).map (fun d => dartShoelace (frame d))).sum := by
    dsimp only [P₁r, dartPathRev]; rw [List.map_reverse, List.map_reverse, List.sum_reverse]
  have hP1r_tw_sum : ((P₁r.map T.twin).map (fun d => dartShoelace (frame d))).sum = (P₁.map (fun d => dartShoelace (frame d))).sum := by
    have htw : P₁r.map T.twin = P₁.reverse := by
      dsimp only [P₁r, dartPathRev]; rw [List.map_map]
      have : T.twin ∘ T.twin = id := funext T.twin_invol
      rw [this, List.map_id]
    rw [htw, List.map_reverse, List.sum_reverse]
  have hQ_split : (Q.map (fun d => dartShoelace (frame d))).sum + ((Q.map T.twin).map (fun d => dartShoelace (frame d))).sum =
      ((P₁.map (fun d => dartShoelace (frame d))).sum + ((P₁.map T.twin).map (fun d => dartShoelace (frame d))).sum) +
      ((P₂.map (fun d => dartShoelace (frame d))).sum + ((P₂.map T.twin).map (fun d => dartShoelace (frame d))).sum) +
      (dartShoelace (frame e) + dartShoelace (frame (T.twin e))) := by
    dsimp only [Q]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hP1r_sum, hP1r_tw_sum]; ring
  rw [hQ_split] at hsh
  have ha1_sh := hArm1.2.2.2; rw [hP₁_e, hΔ1] at ha1_sh
  have ha2_sh := hArm2.2.2.2; rw [hP₂_e, hΔ2] at ha2_sh
  rw [ha1_sh, ha2_sh] at hsh
  have hsimp_term : ∀ (p Δ : Eis) (k : Fin 6),
      eCross (eAdd p Δ) (eSub (rotEis k (eSub p (eAdd p Δ))) (eSub p (eAdd p Δ))) =
        eCross p (eSub Δ (rotEis k Δ)) - eCross Δ (rotEis k Δ) := by
    intro ⟨px, py⟩ ⟨dx, dy⟩ k; fin_cases k <;> (simp [eAdd, eSub, rotEis, eCross]; ring)
  have hcr_rot : ∀ (m k : Fin 6) (a : Eis), eCross (rotEis m a) (rotEis k (rotEis m a)) = eCross a (rotEis k a) := by
    intro m k a; rw [rotEis_add, add_comm k m, ← rotEis_add, eCross_rotEis]
  rw [hsimp_term p₁ (rotEis α a₁) k₁, hsimp_term (frame d₂).1 (rotEis (α + k₁) a₂) k₂,
      hcr_rot, hcr_rot, hrot_sub_comm, hrot_sub_comm, ← rotEis_add] at hsh
  -- Evaluate `dartShoelace (frame e) + dartShoelace (frame (T.twin e))`!
  have hsh_e : dartShoelace (frame e) + dartShoelace (frame (T.twin e)) =
      eCross (frame e).1 (rotEis (α + k₁) e_vec) + eCross (frame (T.twin e)).1 (eNeg (rotEis (α + k₁ + k_e) e_vec)) := by
    have hcr_add : ∀ p v : Eis, eCross p (eAdd p v) = eCross p v := fun ⟨px, py⟩ ⟨vx, vy⟩ => by
      simp [eCross, eAdd]; ring
    unfold dartShoelace; rw [hfe_dir, hfte_dir, ← unitVec_add, ← unitVec_add, hunit_add3]
    have hneg_rot : ∀ (m : Fin 6) (u : Eis), rotEis m (eNeg u) = eNeg (rotEis m u) := fun m ⟨x, y⟩ => by
      fin_cases m <;> (ext <;> simp [rotEis, eNeg] <;> ring)
    rw [hneg_rot, hcr_add, hcr_add]
  rw [hsh_e, hfte_pos, hfd2_pos, hfe_pos] at hsh
  -- Simplify the remaining cross-product sum using `hsum_rot`:
  have hfinal :
      eCross p₁ (rotEis α c₁) +
      eCross (eAdd (eAdd p₁ (rotEis α c₁)) (rotEis (α + k₁) e_vec)) (rotEis α c₂) +
      (eCross (eAdd p₁ (rotEis α c₁)) (rotEis (α + k₁) e_vec) +
       eCross (eAdd (eAdd (eAdd p₁ (rotEis α c₁)) (rotEis (α + k₁) e_vec)) (rotEis α c₂)) (eNeg (rotEis (α + k₁ + k_e) e_vec))) =
      -eCross e_vec (rotEis k_e e_vec) + eCross (eAdd e_vec (rotEis k_e e_vec)) (eSub a₂ (rotEis k₂ a₂)) := by
    -- Factor out `rotEis (α + k₁)` from the RHS!
    have hrhs : -eCross e_vec (rotEis k_e e_vec) + eCross (eAdd e_vec (rotEis k_e e_vec)) (eSub a₂ (rotEis k₂ a₂)) =
        -eCross (rotEis (α + k₁) e_vec) (rotEis (α + k₁ + k_e) e_vec) +
        eCross (eAdd (rotEis (α + k₁) e_vec) (rotEis (α + k₁ + k_e) e_vec)) (rotEis α c₂) := by
      have h1 : eCross (rotEis (α + k₁) e_vec) (rotEis (α + k₁ + k_e) e_vec) = eCross e_vec (rotEis k_e e_vec) := by
        have hsplit : rotEis (α + k₁ + k_e) e_vec = rotEis (α + k₁) (rotEis k_e e_vec) := (rotEis_add _ _ _).symm
        rw [hsplit, eCross_rotEis]
      have h2 : eCross (eAdd (rotEis (α + k₁) e_vec) (rotEis (α + k₁ + k_e) e_vec)) (rotEis α c₂) =
          eCross (eAdd e_vec (rotEis k_e e_vec)) (eSub a₂ (rotEis k₂ a₂)) := by
        have h3 : rotEis (α + k₁ + k_e) e_vec = rotEis (α + k₁) (rotEis k_e e_vec) := by rw [rotEis_add]
        have h4 : rotEis α c₂ = rotEis (α + k₁) (eSub a₂ (rotEis k₂ a₂)) := by dsimp only [c₂]; rw [rotEis_add]
        rw [h3, h4, ← rotEis_eAdd, eCross_rotEis]
      rw [h1, h2]
    rw [hrhs]
    have hce_eq : rotEis α c_e = eAdd (rotEis (α + k₁) e_vec) (eNeg (rotEis (α + k₁ + k_e) e_vec)) := by
      dsimp only [c_e]; rw [rotEis_add, hrot_eSub, rotEis_add]
      generalize rotEis (α + k₁) e_vec = u; generalize rotEis (α + k₁ + k_e) e_vec = v
      rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩; ext <;> simp [eSub, eAdd, eNeg] <;> ring
    have hsum' := hsum_rot; rw [rotEis_eAdd, rotEis_eAdd, hce_eq] at hsum'
    exact path4_shoelace_alg p₁ (rotEis α c₁) (rotEis (α + k₁) e_vec) (rotEis (α + k₁ + k_e) e_vec) (rotEis α c₂) hsum'
  refine ⟨hsum_c, ?_⟩
  linarith

end FourVertPathContour

end Conjectures.ArxivProblems.TriangularMinusOneAux
