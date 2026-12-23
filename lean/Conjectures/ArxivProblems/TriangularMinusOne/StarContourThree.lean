import Conjectures.ArxivProblems.TriangularMinusOne.StarContourBase

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Master 3-arm discrete rooted planar tree Euler-tour holonomy & shoelace theorem
(	hree_star_contour_eq) for Sections 6–8 of the Erdős–Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section RootedTreeContour

variable {D V : Type*}

set_option maxHeartbeats 800000 in
/-- **Master 3-Arm Star Contour Theorem** (Lemma 6.2 `pairs`, Lemma 6.3 `nopair`, Lemma 8.1 `nine`):
for ANY `G : HomotopyDiskPlane D V` with 4 exceptional vertices `{O, v₁, v₂, v₃}` and three simple
vertex-disjoint (except at `O`) regular-interior dart paths `P₁, P₂, P₃` from `O` to `v₁, v₂, v₃`
whose initial darts `d₁, d₂, d₃` appear in strict cyclic `rotVInv` (CW) order around `O`
(`0 < r₁₂ < r₁₃ < deg O`), there exist `dir₁, dir₂, dir₃ : Fin 6` such that:
1. `dir₂ = dir₁ - Fin.ofNat 6 r₁₂`? Even better: the exact CW gaps `r₁₂, r₂₃, r₃₁` satisfy
   `dir₂ = dir₁ + k₁ - Fin.ofNat 6 r₁₂` and `dir₃ = dir₁ + k₁ + k₂ - Fin.ofNat 6 r₁₃`!
   Equivalently, in the **unrotated local frame at `O`** (`θ₁ = 0`, `θ₂ = -Fin.ofNat 6 r₁₂`,
   `θ₃ = -Fin.ofNat 6 r₁₃`), letting `a_i` be the developed displacement of `P_i` starting at `θ_i`,
   and `c₁ = a₁ - rotEis k₁ a₁`, `c₂ = rotEis k₁ (a₂ - rotEis k₂ a₂)`,
   `c₃ = rotEis (k₁ + k₂) (a₃ - rotEis k₃ a₃)`:
   - **`c₁ + c₂ + c₃ = (0, 0)`**, and
   - **`-eCross a₁ (rotEis k₁ a₁) - eCross a₂ (rotEis k₂ a₂) - eCross a₃ (rotEis k₃ a₃) + eCross c₁ c₂ = -2`**! -/
theorem three_star_contour_eq (G : HomotopyDiskPlane D V)
    (O v₁ v₂ v₃ : V)
    (hOv1 : O ≠ v₁) (hOv2 : O ≠ v₂) (hOv3 : O ≠ v₃)
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (honly : ∀ v : V, G.deg v ≠ 6 → v = O ∨ v = v₁ ∨ v = v₂ ∨ v = v₃)
    (P₁ P₂ P₃ : List D) (hP₁ : DartPath G.T P₁) (hP₂ : DartPath G.T P₂) (hP₃ : DartPath G.T P₃)
    (hP₁_s : dartPathStart G.T P₁ hP₁.1 = O) (hP₁_e : dartPathEnd G.T P₁ hP₁.1 = v₁)
    (hP₂_s : dartPathStart G.T P₂ hP₂.1 = O) (hP₂_e : dartPathEnd G.T P₂ hP₂.1 = v₂)
    (hP₃_s : dartPathStart G.T P₃ hP₃.1 = O) (hP₃_e : dartPathEnd G.T P₃ hP₃.1 = v₃)
    (hP₁_nod : (P₁.map G.T.vert).Nodup) (hP₂_nod : (P₂.map G.T.vert).Nodup) (hP₃_nod : (P₃.map G.T.vert).Nodup)
    (hP₁_no_end : ∀ e ∈ P₁, G.T.vert e ≠ v₁) (hP₂_no_end : ∀ e ∈ P₂, G.T.vert e ≠ v₂) (hP₃_no_end : ∀ e ∈ P₃, G.T.vert e ≠ v₃)
    (hP₁_reg : ∀ i : Fin (P₁.length - 1), G.deg (G.T.vert (P₁[i.val + 1]'(by omega))) = 6)
    (hP₂_reg : ∀ i : Fin (P₂.length - 1), G.deg (G.T.vert (P₂[i.val + 1]'(by omega))) = 6)
    (hP₃_reg : ∀ i : Fin (P₃.length - 1), G.deg (G.T.vert (P₃[i.val + 1]'(by omega))) = 6)
    (hdisj12 : ∀ x, x ∈ (P₁.map G.T.vert).tail ∨ x = v₁ → x ∉ (P₂.map G.T.vert).tail ∧ x ≠ v₂)
    (hdisj13 : ∀ x, x ∈ (P₁.map G.T.vert).tail ∨ x = v₁ → x ∉ (P₃.map G.T.vert).tail ∧ x ≠ v₃)
    (hdisj23 : ∀ x, x ∈ (P₂.map G.T.vert).tail ∨ x = v₂ → x ∉ (P₃.map G.T.vert).tail ∧ x ≠ v₃)
    (r₁₂ r₁₃ : ℕ) (hr1 : 0 < r₁₂) (hr2 : r₁₂ < r₁₃) (hr3 : r₁₃ < G.deg O)
    (hrot12 : G.T.rotVInv^[r₁₂] (P₁[0]'(List.length_pos_of_ne_nil hP₁.1)) = P₂[0]'(List.length_pos_of_ne_nil hP₂.1))
    (hrot13 : G.T.rotVInv^[r₁₃] (P₁[0]'(List.length_pos_of_ne_nil hP₁.1)) = P₃[0]'(List.length_pos_of_ne_nil hP₃.1)) :
    let θ₁ : Fin 6 := 0
    let θ₂ : Fin 6 := -Fin.ofNat 6 r₁₂
    let θ₃ : Fin 6 := -Fin.ofNat 6 r₁₃
    let a₁ := ∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg θ₁ i)
    let a₂ := ∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg θ₂ i)
    let a₃ := ∑ i : Fin P₃.length, unitVec (pathDirs G.toPlaneTri P₃ hP₃ hP₃_reg θ₃ i)
    let k₁ := -Fin.ofNat 6 (G.deg v₁)
    let k₂ := -Fin.ofNat 6 (G.deg v₂)
    let k₃ := -Fin.ofNat 6 (G.deg v₃)
    let c₁ := eSub a₁ (rotEis k₁ a₁)
    let c₂ := rotEis k₁ (eSub a₂ (rotEis k₂ a₂))
    let c₃ := rotEis (k₁ + k₂) (eSub a₃ (rotEis k₃ a₃))
    eAdd (eAdd c₁ c₂) c₃ = (0, 0) ∧
    -eCross a₁ (rotEis k₁ a₁) - eCross a₂ (rotEis k₂ a₂) - eCross a₃ (rotEis k₃ a₃) + eCross c₁ c₂ = -2 := by
  dsimp only
  set T := G.T
  set d₁ := P₁[0]'(List.length_pos_of_ne_nil hP₁.1)
  set d₂ := P₂[0]'(List.length_pos_of_ne_nil hP₂.1)
  set d₃ := P₃[0]'(List.length_pos_of_ne_nil hP₃.1)
  -- Helper: `pathDirs` is equivariant under adding a constant shift to `dir₀`:
  have hpathDirs_add : ∀ (P : List D) (hP : DartPath T P)
      (hreg : ∀ i : Fin (P.length - 1), G.deg (T.vert (P[i.val + 1]'(by omega))) = 6)
      (α β : Fin 6) (i : Fin P.length),
      pathDirs G.toPlaneTri P hP hreg (α + β) i = α + pathDirs G.toPlaneTri P hP hreg β i := by
    intro P hP hreg α β ⟨i, hi⟩
    induction i with
    | zero => rfl
    | succ m ih => rw [pathDirs_succ, pathDirs_succ, ih (by omega)]; abel
  have hsum_rot : ∀ (P : List D) (hP : DartPath T P)
      (hreg : ∀ i : Fin (P.length - 1), G.deg (T.vert (P[i.val + 1]'(by omega))) = 6)
      (α β : Fin 6),
      (∑ i : Fin P.length, unitVec (pathDirs G.toPlaneTri P hP hreg (α + β) i)) =
        rotEis α (∑ i : Fin P.length, unitVec (pathDirs G.toPlaneTri P hP hreg β i)) := by
    intro P hP hreg α β
    have hadd : ∀ u v : Eis, rotEis α (u + v) = rotEis α u + rotEis α v := fun u v => rotEis_eAdd α u v
    have hzero : rotEis α (0, 0) = (0, 0) := by fin_cases α <;> rfl
    have hsum_lin : ∀ (S : Finset (Fin P.length)) (f : Fin P.length → Eis),
        rotEis α (∑ i ∈ S, f i) = ∑ i ∈ S, rotEis α (f i) := fun S f => by
      induction S using Finset.induction_on with
      | empty => exact hzero
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    rw [hsum_lin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpathDirs_add, unitVec_add]
  -- Vertex helpers for `P₁, P₂, P₃`:
  have hP_verts : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (v : V) (he : dartPathEnd T P hP.1 = v),
      ∀ e ∈ P, (T.vert e = O ∨ T.vert e ∈ (P.map T.vert).tail) ∧
               (T.head e ∈ (P.map T.vert).tail ∨ T.head e = v) := by
    intro P hP hs v he e hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    constructor
    · by_cases hi0 : i = 0
      · left; subst hi0; exact hs
      · right; have hl : i - 1 < (P.map T.vert).tail.length := by simp; omega
        have : (P.map T.vert).tail[i - 1]'hl = T.vert (P[i]'hi) := by rw [List.getElem_tail, List.getElem_map]; congr 2; omega
        rw [← this]; exact List.getElem_mem hl
    · by_cases hil : i + 1 < P.length
      · left; rw [hP.2 ⟨i, by omega⟩]
        have hl : i < (P.map T.vert).tail.length := by simp; omega
        have : (P.map T.vert).tail[i]'hl = T.vert (P[i + 1]'hil) := by rw [List.getElem_tail, List.getElem_map]
        rw [← this]; exact List.getElem_mem hl
      · right; rw [show P[i]'hi = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]; exact he
  have hO_nt : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (hn : (P.map T.vert).Nodup),
      ∀ x ∈ (P.map T.vert).tail, x ≠ O := fun P hP hs hn x hx heq => by
    rw [heq] at hx; cases hPl : P with
    | nil => exact hP.1 hPl
    | cons a as =>
      rw [hPl, List.map_cons, List.tail_cons] at hx; rw [hPl, List.map_cons, List.nodup_cons] at hn
      exact hn.1 ((by simpa [dartPathStart, hPl] using hs : T.vert a = O) ▸ hx)
  have hO_nt1 := hO_nt P₁ hP₁ hP₁_s hP₁_nod
  have hO_nt2 := hO_nt P₂ hP₂ hP₂_s hP₂_nod
  have hO_nt3 := hO_nt P₃ hP₃ hP₃_s hP₃_nod
  let C₁ : Finset D := P₁.toFinset ∪ P₁.toFinset.image T.twin
  let C₂ : Finset D := P₂.toFinset ∪ P₂.toFinset.image T.twin
  let C₃ : Finset D := P₃.toFinset ∪ P₃.toFinset.image T.twin
  let Cut : Finset D := C₁ ∪ C₂ ∪ C₃
  let V_T : Finset V := ((P₁.map T.vert).toFinset ∪ {v₁}) ∪ ((P₂.map T.vert).toFinset ∪ {v₂}) ∪ ((P₃.map T.vert).toFinset ∪ {v₃})
  -- Acyclicity of a 3-star `Cut = C₁ ∪ C₂ ∪ C₃`: use depth `dep : V → ℕ` from root `O` (`0` at `O`, `k + 1` at step `k + 1` on any arm)!
  -- At a vertex maximizing `dep` in a closed non-backtracking walk `L`, `dep` is `≥ 1`, so it lies strictly inside ONE arm `P_a` (`a ∈ {1, 2, 3}`),
  -- where the ONLY edge lowering `dep` is the unique parent edge of that arm → BOTH incoming and outgoing darts MUST use that edge → backtracking!!
  have hforest : IsForestDarts T Cut := by
    let armOf (P : List D) (hP : DartPath T P) (ve : V) (k : ℕ) : V :=
      if hk : k < P.length then T.vert (P[k]'hk) else ve
    have harm_inj : ∀ (P : List D) (hP : DartPath T P) (ve : V) (hn : (P.map T.vert).Nodup) (hne : ∀ e ∈ P, T.vert e ≠ ve),
        ∀ i j, i ≤ P.length → j ≤ P.length → armOf P hP ve i = armOf P hP ve j → i = j := by
      intro P hP ve hn hne i j hi hj h; dsimp only [armOf] at h
      by_cases h1 : i < P.length <;> by_cases h2 : j < P.length
      · simp only [h1, h2, ↓reduceDIte] at h
        have hinj := List.nodup_iff_injective_getElem.mp hn
        exact congrArg Fin.val (hinj (a₁ := ⟨i, by simp [h1]⟩) (a₂ := ⟨j, by simp [h2]⟩) (by simpa using h))
      · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h (hne _ (List.getElem_mem h1))
      · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h.symm (hne _ (List.getElem_mem h2))
      · omega
    have hmem_arm : ∀ (P : List D) (hP : DartPath T P) (ve : V) (k : ℕ), 1 ≤ k → k ≤ P.length →
        armOf P hP ve k ∈ (P.map T.vert).tail ∨ armOf P hP ve k = ve := fun P hP ve k hk1 hk2 => by
      dsimp only [armOf]; by_cases hlt : k < P.length
      · simp only [hlt, ↓reduceDIte]; left
        have hl : k - 1 < (P.map T.vert).tail.length := by simp; omega
        have : (P.map T.vert).tail[k - 1]'hl = T.vert (P[k]'hlt) := by rw [List.getElem_tail, List.getElem_map]; congr 2; omega
        rw [← this]; exact List.getElem_mem hl
      · simp only [hlt, ↓reduceDIte]; exact Or.inr trivial
    -- Every `d ∈ Cut` has a unique `(arm ∈ {1,2,3}, k, dir ∈ {out, in})`:
    have hstep_arm : ∀ (P : List D) (hP : DartPath T P) (ve : V) (he : dartPathEnd T P hP.1 = ve),
        ∀ d ∈ P.toFinset ∪ P.toFinset.image T.twin,
        ∃ (k : ℕ) (hk : k < P.length),
          (T.vert d = armOf P hP ve k ∧ T.head d = armOf P hP ve (k + 1) ∧ d = P[k]'hk) ∨
          (T.vert d = armOf P hP ve (k + 1) ∧ T.head d = armOf P hP ve k ∧ d = T.twin (P[k]'hk)) := by
      intro P hP ve he d hd
      have hhd : ∀ k (hk : k < P.length), T.head (P[k]'hk) = armOf P hP ve (k + 1) := fun k hk => by
        dsimp only [armOf]; by_cases hlt : k + 1 < P.length
        · simp only [hlt, ↓reduceDIte]; exact hP.2 ⟨k, by omega⟩
        · simp only [hlt, ↓reduceDIte]; rw [show P[k]'hk = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]; exact he
      rcases Finset.mem_union.mp hd with ha | hb
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
        exact ⟨k, hk, Or.inl ⟨by simp [armOf, hk], hhd k hk, rfl⟩⟩
      · rcases Finset.mem_image.mp hb with ⟨e, hmem, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hmem)
        exact ⟨k, hk, Or.inr ⟨hhd k hk, by unfold DartTri.head; rw [T.twin_invol]; simp [armOf, hk], rfl⟩⟩
    -- Depth function `dep : V → ℕ` on `V_T`: `0` for `O`, `k` for `armOf P_a k` (`k ≥ 1`)!
    have hdep_ex : ∀ d ∈ Cut, ∃ dep : ℕ,
        (dep = 0 ∧ T.vert d = O) ∨
        (1 ≤ dep ∧ dep ≤ P₁.length ∧ T.vert d = armOf P₁ hP₁ v₁ dep) ∨
        (1 ≤ dep ∧ dep ≤ P₂.length ∧ T.vert d = armOf P₂ hP₂ v₂ dep) ∨
        (1 ≤ dep ∧ dep ≤ P₃.length ∧ T.vert d = armOf P₃ hP₃ v₃ dep) := by
      intro d hd
      rcases Finset.mem_union.mp hd with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨k, hk, ⟨hv, _, _⟩ | ⟨hv, _, _⟩⟩ := hstep_arm P₁ hP₁ v₁ hP₁_e d h1
          · by_cases hk0 : k = 0
            · exact ⟨0, Or.inl ⟨rfl, hv.trans (by subst hk0; simpa [armOf, hk, dartPathStart] using hP₁_s)⟩⟩
            · exact ⟨k, Or.inr (Or.inl ⟨by omega, by omega, hv⟩)⟩
          · exact ⟨k + 1, Or.inr (Or.inl ⟨by omega, by omega, hv⟩)⟩
        · obtain ⟨k, hk, ⟨hv, _, _⟩ | ⟨hv, _, _⟩⟩ := hstep_arm P₂ hP₂ v₂ hP₂_e d h2
          · by_cases hk0 : k = 0
            · exact ⟨0, Or.inl ⟨rfl, hv.trans (by subst hk0; simpa [armOf, hk, dartPathStart] using hP₂_s)⟩⟩
            · exact ⟨k, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hv⟩))⟩
          · exact ⟨k + 1, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hv⟩))⟩
      · obtain ⟨k, hk, ⟨hv, _, _⟩ | ⟨hv, _, _⟩⟩ := hstep_arm P₃ hP₃ v₃ hP₃_e d h3
        · by_cases hk0 : k = 0
          · exact ⟨0, Or.inl ⟨rfl, hv.trans (by subst hk0; simpa [armOf, hk, dartPathStart] using hP₃_s)⟩⟩
          · exact ⟨k, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hv⟩))⟩
        · exact ⟨k + 1, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hv⟩))⟩
    -- Notice: the 4 cases `(O, arm1 ≥ 1, arm2 ≥ 1, arm3 ≥ 1)` are PAIRWISE DISJOINT, and `dep` is uniquely determined!
    -- Even better: define `depV (v : V) : ℕ` directly via `if ∃ k, 1 ≤ k ∧ k ≤ P₁.length ∧ v = armOf P₁ k then ...`!
    let depV (v : V) : ℕ :=
      if h1 : ∃ k, 1 ≤ k ∧ k ≤ P₁.length ∧ v = armOf P₁ hP₁ v₁ k then h1.choose
      else if h2 : ∃ k, 1 ≤ k ∧ k ≤ P₂.length ∧ v = armOf P₂ hP₂ v₂ k then h2.choose
      else if h3 : ∃ k, 1 ≤ k ∧ k ≤ P₃.length ∧ v = armOf P₃ hP₃ v₃ k then h3.choose
      else 0
    have hdep_O : depV O = 0 := by
      have hn1 : ¬ ∃ k, 1 ≤ k ∧ k ≤ P₁.length ∧ O = armOf P₁ hP₁ v₁ k := by
        rintro ⟨k, hk1, hk2, heq⟩; rcases hmem_arm P₁ hP₁ v₁ k hk1 hk2 with h | h
        · exact hO_nt1 O (heq ▸ h) rfl
        · exact hOv1 (heq.trans h)
      have hn2 : ¬ ∃ k, 1 ≤ k ∧ k ≤ P₂.length ∧ O = armOf P₂ hP₂ v₂ k := by
        rintro ⟨k, hk1, hk2, heq⟩; rcases hmem_arm P₂ hP₂ v₂ k hk1 hk2 with h | h
        · exact hO_nt2 O (heq ▸ h) rfl
        · exact hOv2 (heq.trans h)
      have hn3 : ¬ ∃ k, 1 ≤ k ∧ k ≤ P₃.length ∧ O = armOf P₃ hP₃ v₃ k := by
        rintro ⟨k, hk1, hk2, heq⟩; rcases hmem_arm P₃ hP₃ v₃ k hk1 hk2 with h | h
        · exact hO_nt3 O (heq ▸ h) rfl
        · exact hOv3 (heq.trans h)
      simp [depV, hn1, hn2, hn3]
    have hdep_1 : ∀ k, 1 ≤ k → k ≤ P₁.length → depV (armOf P₁ hP₁ v₁ k) = k := fun k hk1 hk2 => by
      have hex : ∃ j, 1 ≤ j ∧ j ≤ P₁.length ∧ armOf P₁ hP₁ v₁ k = armOf P₁ hP₁ v₁ j := ⟨k, hk1, hk2, rfl⟩
      dsimp only [depV]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact (harm_inj P₁ hP₁ v₁ hP₁_nod hP₁_no_end k hex.choose (by omega) hex.choose_spec.2.1 hex.choose_spec.2.2).symm
    have hdep_2 : ∀ k, 1 ≤ k → k ≤ P₂.length → depV (armOf P₂ hP₂ v₂ k) = k := fun k hk1 hk2 => by
      have hm2 := hmem_arm P₂ hP₂ v₂ k hk1 hk2
      have hn1 : ¬ ∃ j, 1 ≤ j ∧ j ≤ P₁.length ∧ armOf P₂ hP₂ v₂ k = armOf P₁ hP₁ v₁ j := by
        rintro ⟨j, hj1, hj2, heq⟩; have hm1 := hmem_arm P₁ hP₁ v₁ j hj1 hj2
        have hd := hdisj12 _ hm1; rw [← heq] at hd; rcases hm2 with h | h <;> [exact hd.1 h; exact hd.2 h]
      have hex : ∃ j, 1 ≤ j ∧ j ≤ P₂.length ∧ armOf P₂ hP₂ v₂ k = armOf P₂ hP₂ v₂ j := ⟨k, hk1, hk2, rfl⟩
      dsimp only [depV]; rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true hex)]
      exact (harm_inj P₂ hP₂ v₂ hP₂_nod hP₂_no_end k hex.choose (by omega) hex.choose_spec.2.1 hex.choose_spec.2.2).symm
    have hdep_3 : ∀ k, 1 ≤ k → k ≤ P₃.length → depV (armOf P₃ hP₃ v₃ k) = k := fun k hk1 hk2 => by
      have hm3 := hmem_arm P₃ hP₃ v₃ k hk1 hk2
      have hn1 : ¬ ∃ j, 1 ≤ j ∧ j ≤ P₁.length ∧ armOf P₃ hP₃ v₃ k = armOf P₁ hP₁ v₁ j := by
        rintro ⟨j, hj1, hj2, heq⟩; have hm1 := hmem_arm P₁ hP₁ v₁ j hj1 hj2
        have hd := hdisj13 _ hm1; rw [← heq] at hd; rcases hm3 with h | h <;> [exact hd.1 h; exact hd.2 h]
      have hn2 : ¬ ∃ j, 1 ≤ j ∧ j ≤ P₂.length ∧ armOf P₃ hP₃ v₃ k = armOf P₂ hP₂ v₂ j := by
        rintro ⟨j, hj1, hj2, heq⟩; have hm2 := hmem_arm P₂ hP₂ v₂ j hj1 hj2
        have hd := hdisj23 _ hm2; rw [← heq] at hd; rcases hm3 with h | h <;> [exact hd.1 h; exact hd.2 h]
      have hex : ∃ j, 1 ≤ j ∧ j ≤ P₃.length ∧ armOf P₃ hP₃ v₃ k = armOf P₃ hP₃ v₃ j := ⟨k, hk1, hk2, rfl⟩
      dsimp only [depV]
      rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_right_of_eq_false (eq_false hn2),
          dite_eq_left_of_eq_true (eq_true hex)]
      exact (harm_inj P₃ hP₃ v₃ hP₃_nod hP₃_no_end k hex.choose (by omega) hex.choose_spec.2.1 hex.choose_spec.2.2).symm
    have hdep_edge : ∀ d ∈ Cut, depV (T.head d) = depV (T.vert d) + 1 ∨ depV (T.vert d) = depV (T.head d) + 1 := by
      intro d hd
      have h0_arm : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (ve : V),
          depV (armOf P hP ve 0) = 0 := fun P hP hs ve => by
        rw [show armOf P hP ve 0 = O by simp [armOf, List.length_pos_of_ne_nil hP.1]; exact hs]; exact hdep_O
      rcases Finset.mem_union.mp hd with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨k, hk, ⟨hv, hh, _⟩ | ⟨hv, hh, _⟩⟩ := hstep_arm P₁ hP₁ v₁ hP₁_e d h1
          · left; rw [hv, hh, hdep_1 (k + 1) (by omega) (by omega)]
            by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₁ hP₁ hP₁_s v₁]
            · rw [hdep_1 k (by omega) (by omega)]
          · right; rw [hv, hh, hdep_1 (k + 1) (by omega) (by omega)]
            by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₁ hP₁ hP₁_s v₁]
            · rw [hdep_1 k (by omega) (by omega)]
        · obtain ⟨k, hk, ⟨hv, hh, _⟩ | ⟨hv, hh, _⟩⟩ := hstep_arm P₂ hP₂ v₂ hP₂_e d h2
          · left; rw [hv, hh, hdep_2 (k + 1) (by omega) (by omega)]
            by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₂ hP₂ hP₂_s v₂]
            · rw [hdep_2 k (by omega) (by omega)]
          · right; rw [hv, hh, hdep_2 (k + 1) (by omega) (by omega)]
            by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₂ hP₂ hP₂_s v₂]
            · rw [hdep_2 k (by omega) (by omega)]
      · obtain ⟨k, hk, ⟨hv, hh, _⟩ | ⟨hv, hh, _⟩⟩ := hstep_arm P₃ hP₃ v₃ hP₃_e d h3
        · left; rw [hv, hh, hdep_3 (k + 1) (by omega) (by omega)]
          by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₃ hP₃ hP₃_s v₃]
          · rw [hdep_3 k (by omega) (by omega)]
        · right; rw [hv, hh, hdep_3 (k + 1) (by omega) (by omega)]
          by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₃ hP₃ hP₃_s v₃]
          · rw [hdep_3 k (by omega) (by omega)]
    -- Unique downward dart from any vertex of `depV ≥ 1`!
    have huniq_down : ∀ d₁ d₂ : D, d₁ ∈ Cut → d₂ ∈ Cut →
        T.vert d₁ = T.vert d₂ → depV (T.head d₁) < depV (T.vert d₁) → depV (T.head d₂) < depV (T.vert d₂) →
        d₁ = d₂ := by
      intro a b ha hb hveq hda hdb
      -- Extract arm & step for any downward dart `d ∈ Cut`:
      have hdown : ∀ d ∈ Cut, depV (T.head d) < depV (T.vert d) →
          (∃ (k : ℕ) (hk : k < P₁.length), T.vert d = armOf P₁ hP₁ v₁ (k + 1) ∧ d = T.twin (P₁[k]'hk)) ∨
          (∃ (k : ℕ) (hk : k < P₂.length), T.vert d = armOf P₂ hP₂ v₂ (k + 1) ∧ d = T.twin (P₂[k]'hk)) ∨
          (∃ (k : ℕ) (hk : k < P₃.length), T.vert d = armOf P₃ hP₃ v₃ (k + 1) ∧ d = T.twin (P₃[k]'hk)) := by
        intro d hd hlt
        have h0_arm : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (ve : V),
            depV (armOf P hP ve 0) = 0 := fun P hP hs ve => by
          rw [show armOf P hP ve 0 = O by simp [armOf, List.length_pos_of_ne_nil hP.1]; exact hs]; exact hdep_O
        rcases Finset.mem_union.mp hd with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨k, hk, ⟨hv, hh, _⟩ | ⟨hv, _, hdeq⟩⟩ := hstep_arm P₁ hP₁ v₁ hP₁_e d h1
            · exfalso; rw [hv, hh, hdep_1 (k + 1) (by omega) (by omega)] at hlt
              by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₁ hP₁ hP₁_s v₁] at hlt; omega
              · rw [hdep_1 k (by omega) (by omega)] at hlt; omega
            · exact Or.inl ⟨k, hk, hv, hdeq⟩
          · obtain ⟨k, hk, ⟨hv, hh, _⟩ | ⟨hv, _, hdeq⟩⟩ := hstep_arm P₂ hP₂ v₂ hP₂_e d h2
            · exfalso; rw [hv, hh, hdep_2 (k + 1) (by omega) (by omega)] at hlt
              by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₂ hP₂ hP₂_s v₂] at hlt; omega
              · rw [hdep_2 k (by omega) (by omega)] at hlt; omega
            · exact Or.inr (Or.inl ⟨k, hk, hv, hdeq⟩)
        · obtain ⟨k, hk, ⟨hv, hh, _⟩ | ⟨hv, _, hdeq⟩⟩ := hstep_arm P₃ hP₃ v₃ hP₃_e d h3
          · exfalso; rw [hv, hh, hdep_3 (k + 1) (by omega) (by omega)] at hlt
            by_cases hk0 : k = 0; · subst hk0; rw [h0_arm P₃ hP₃ hP₃_s v₃] at hlt; omega
            · rw [hdep_3 k (by omega) (by omega)] at hlt; omega
          · exact Or.inr (Or.inr ⟨k, hk, hv, hdeq⟩)
      rcases hdown a ha hda with ⟨k1, hk1, hv1, rfl⟩ | ⟨k1, hk1, hv1, rfl⟩ | ⟨k1, hk1, hv1, rfl⟩ <;>
        rcases hdown b hb hdb with ⟨k2, hk2, hv2, rfl⟩ | ⟨k2, hk2, hv2, rfl⟩ | ⟨k2, hk2, hv2, rfl⟩
      · have := harm_inj P₁ hP₁ v₁ hP₁_nod hP₁_no_end (k1 + 1) (k2 + 1) (by omega) (by omega) (hv1.symm.trans (hveq.trans hv2))
        congr 2; omega
      · exfalso; have h1 := hmem_arm P₁ hP₁ v₁ (k1 + 1) (by omega) (by omega)
        have h2 := hmem_arm P₂ hP₂ v₂ (k2 + 1) (by omega) (by omega)
        have hd := hdisj12 _ h1; rw [hv1.symm.trans (hveq.trans hv2)] at hd; rcases h2 with h | h <;> [exact hd.1 h; exact hd.2 h]
      · exfalso; have h1 := hmem_arm P₁ hP₁ v₁ (k1 + 1) (by omega) (by omega)
        have h2 := hmem_arm P₃ hP₃ v₃ (k2 + 1) (by omega) (by omega)
        have hd := hdisj13 _ h1; rw [hv1.symm.trans (hveq.trans hv2)] at hd; rcases h2 with h | h <;> [exact hd.1 h; exact hd.2 h]
      · exfalso; have h1 := hmem_arm P₁ hP₁ v₁ (k2 + 1) (by omega) (by omega)
        have h2 := hmem_arm P₂ hP₂ v₂ (k1 + 1) (by omega) (by omega)
        have hd := hdisj12 _ h1; rw [hv2.symm.trans (hveq.symm.trans hv1)] at hd; rcases h2 with h | h <;> [exact hd.1 h; exact hd.2 h]
      · have := harm_inj P₂ hP₂ v₂ hP₂_nod hP₂_no_end (k1 + 1) (k2 + 1) (by omega) (by omega) (hv1.symm.trans (hveq.trans hv2))
        congr 2; omega
      · exfalso; have h1 := hmem_arm P₂ hP₂ v₂ (k1 + 1) (by omega) (by omega)
        have h2 := hmem_arm P₃ hP₃ v₃ (k2 + 1) (by omega) (by omega)
        have hd := hdisj23 _ h1; rw [hv1.symm.trans (hveq.trans hv2)] at hd; rcases h2 with h | h <;> [exact hd.1 h; exact hd.2 h]
      · exfalso; have h1 := hmem_arm P₁ hP₁ v₁ (k2 + 1) (by omega) (by omega)
        have h2 := hmem_arm P₃ hP₃ v₃ (k1 + 1) (by omega) (by omega)
        have hd := hdisj13 _ h1; rw [hv2.symm.trans (hveq.symm.trans hv1)] at hd; rcases h2 with h | h <;> [exact hd.1 h; exact hd.2 h]
      · exfalso; have h1 := hmem_arm P₂ hP₂ v₂ (k2 + 1) (by omega) (by omega)
        have h2 := hmem_arm P₃ hP₃ v₃ (k1 + 1) (by omega) (by omega)
        have hd := hdisj23 _ h1; rw [hv2.symm.trans (hveq.symm.trans hv1)] at hd; rcases h2 with h | h <;> [exact hd.1 h; exact hd.2 h]
      · have := harm_inj P₃ hP₃ v₃ hP₃_nod hP₃_no_end (k1 + 1) (k2 + 1) (by omega) (by omega) (hv1.symm.trans (hveq.trans hv2))
        congr 2; omega
    -- Now kill any closed non-backtracking walk `L` in `Cut` at a maximizer of `depV (T.vert L[i])`!
    intro L hLne hLin hLch hLnb
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L.length))
      (fun i => depV (T.vert L[i])) ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
    let iprev : Fin L.length := ⟨(imax.val + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
    have hnext_iprev : (iprev.val + 1) % L.length = imax.val := by
      dsimp only [iprev]; have hlt := imax.isLt
      by_cases h0 : imax.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length),
            Nat.sub_add_cancel (by omega : 1 ≤ L.length), Nat.mod_self]
      · rw [show imax.val + L.length - 1 = (imax.val - 1) + L.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : imax.val - 1 < L.length),
            Nat.sub_add_cancel (by omega : 1 ≤ imax.val), Nat.mod_eq_of_lt hlt]
    let inext : Fin L.length := ⟨(imax.val + 1) % L.length, Nat.mod_lt _ hLpos⟩
    have hle_prev : depV (T.vert L[iprev]) ≤ depV (T.vert L[imax]) := himax iprev (Finset.mem_univ _)
    have hle_next : depV (T.vert L[inext]) ≤ depV (T.vert L[imax]) := himax inext (Finset.mem_univ _)
    have hhd_prev : T.head L[iprev] = T.vert L[imax] := by
      have := hLch iprev; rwa [show L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ _) = L[imax] from by congr 1] at this
    have hhd_max : T.head L[imax] = T.vert L[inext] := hLch imax
    have hcut_tw : ∀ d ∈ Cut, T.twin d ∈ Cut := fun d hd => by
      rcases Finset.mem_union.mp hd with h12 | h3
      · apply Finset.mem_union_left
        rcases Finset.mem_union.mp h12 with h1 | h2
        · apply Finset.mem_union_left; rcases Finset.mem_union.mp h1 with h | h
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
          · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
        · apply Finset.mem_union_right; rcases Finset.mem_union.mp h2 with h | h
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
          · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
      · apply Finset.mem_union_right; rcases Finset.mem_union.mp h3 with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
        · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
    have htw_prev_in : T.twin L[iprev] ∈ Cut := hcut_tw _ (hLin _ (List.getElem_mem _))
    have hmax_in : L[imax] ∈ Cut := hLin _ (List.getElem_mem _)
    have hdep_prev : depV (T.head (T.twin L[iprev])) < depV (T.vert (T.twin L[iprev])) := by
      have h1 := hdep_edge L[iprev] (hLin _ (List.getElem_mem _))
      have hh : T.head (T.twin L[iprev]) = T.vert L[iprev] := by unfold DartTri.head; rw [T.twin_invol]
      change depV (T.head (T.twin L[iprev])) < depV (T.head L[iprev])
      rw [hh, hhd_prev]; rw [hhd_prev] at h1; omega
    have hdep_max : depV (T.head L[imax]) < depV (T.vert L[imax]) := by
      have h1 := hdep_edge L[imax] hmax_in
      rw [hhd_max] at h1 ⊢; omega
    have heq := huniq_down L[imax] (T.twin L[iprev]) hmax_in htw_prev_in hhd_prev.symm hdep_max hdep_prev
    exact hLnb iprev (by rwa [show L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ _) = L[imax] from by congr 1])
  -- Invoke `single_tree_contour_area` with `F_star`!
  have hCut_tw : ∀ d ∈ Cut, T.twin d ∈ Cut := fun d hd => by
    rcases Finset.mem_union.mp hd with h12 | h3
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp h12 with h1 | h2
      · apply Finset.mem_union_left; rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
        · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
      · apply Finset.mem_union_right; rcases Finset.mem_union.mp h2 with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
        · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
    · apply Finset.mem_union_right; rcases Finset.mem_union.mp h3 with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
  have hCut_V : ∀ d ∈ Cut, T.vert d ∈ V_T := fun d hd => by
    have hsub_arm : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (ve : V) (he : dartPathEnd T P hP.1 = ve),
        ∀ x ∈ P.toFinset ∪ P.toFinset.image T.twin, T.vert x ∈ (P.map T.vert).toFinset ∪ {ve} := by
      intro P hP hs ve he x hx; rcases Finset.mem_union.mp hx with ha | hb
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp ha)))
      · rcases Finset.mem_image.mp hb with ⟨e, hmem, rfl⟩
        rcases (hP_verts P hP hs ve he e (List.mem_toFinset.mp hmem)).2 with ht | hv
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail ht))
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hv)
    rcases Finset.mem_union.mp hd with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsub_arm P₁ hP₁ hP₁_s v₁ hP₁_e d h1))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsub_arm P₂ hP₂ hP₂_s v₂ hP₂_e d h2))
    · exact Finset.mem_union_right _ (hsub_arm P₃ hP₃ hP₃_s v₃ hP₃_e d h3)
  have hVT_conn : ∀ α : V → ℤ, (∀ d ∈ Cut, α (T.head d) = α (T.vert d)) → ∃ c : ℤ, ∀ v ∈ V_T, α v = c := by
    intro α hα; refine ⟨α O, fun v hv => ?_⟩
    have hpc : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (ve : V)
        (he : dartPathEnd T P hP.1 = ve) (hsub : ∀ e ∈ P, e ∈ Cut),
        ∀ w ∈ (P.map T.vert).toFinset ∪ {ve}, α w = α O := by
      intro P hP hs ve he hsub
      have hind : ∀ i : ℕ, (hi : i < P.length) → α (T.vert (P[i]'hi)) = α O := by
        intro i; induction i with
        | zero => intro _; rw [show T.vert (P[0]'_) = O from hs]
        | succ m ihm => intro hm; rw [← hP.2 ⟨m, by omega⟩, hα _ (hsub _ (List.getElem_mem (by omega))), ihm (by omega)]
      intro w hw; rcases Finset.mem_union.mp hw with ha | hb
      · rcases List.mem_map.mp (List.mem_toFinset.mp ha) with ⟨e, hmem, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem; exact hind i hi
      · rw [Finset.mem_singleton.mp hb, ← he]; unfold dartPathEnd
        rw [hα _ (hsub _ (List.getLast_mem hP.1)), List.getLast_eq_getElem]
        exact hind (P.length - 1) (by have := List.length_pos_of_ne_nil hP.1; omega)
    rcases Finset.mem_union.mp hv with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hpc P₁ hP₁ hP₁_s v₁ hP₁_e (fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))) v h1
      · exact hpc P₂ hP₂ hP₂_s v₂ hP₂_e (fun e he => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))) v h2
    · exact hpc P₃ hP₃ hP₃_s v₃ hP₃_e (fun e he => Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he))) v h3
  have hO_in : O ∈ V_T := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d₁, List.getElem_mem _, hP₁_s⟩))))
  have hv1_in : v₁ ∈ V_T := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hv2_in : v₂ ∈ V_T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hv3_in : v₃ ∈ V_T := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hVT_exc : ∀ v : V, G.deg v ≠ 6 → v ∈ V_T := fun v hv => by
    rcases honly v hv with rfl | rfl | rfl | rfl <;> assumption
  let vertDarts (v : V) : Finset D := (Finset.range (G.deg v)).image (fun i => T.rotV^[i] (G.exists_dart v).choose)
  let F_star : Finset D := Cut ∪ V_T.biUnion vertDarts ∪ (V_T.biUnion vertDarts).image T.twin
  have hVT_ne : ∀ v ∈ V_T, ∃ d ∈ F_star, T.vert d = v := fun v hv =>
    ⟨(G.exists_dart v).choose,
     Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv,
       Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (G.deg_pos v), rfl⟩⟩)),
     (G.exists_dart v).choose_spec⟩
  obtain ⟨R, DiskD, bdryFrame, frame, hR2, hF0sub, hD_nf, hcard, hfr_nf, hfr_tw, _, hsh⟩ :=
    single_tree_contour_area G F_star Cut V_T hCut_tw hCut_V
      (Finset.subset_union_left.trans Finset.subset_union_left) hVT_conn hVT_exc hVT_ne hforest
  have hVT_int : ∀ v ∈ V_T, ∀ x : D, T.vert x = v → x ∈ DiskD ∧ T.twin x ∈ DiskD := by
    intro v hv x hx
    have hmem : x ∈ vertDarts v := by
      dsimp only [vertDarts]; have hd0 := (G.exists_dart v).choose_spec
      obtain ⟨k, hk, hkeq⟩ := G.rotV_trans (G.exists_dart v).choose x (hd0.trans hx.symm)
      rw [hd0] at hk; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hkeq⟩
    have hbi : x ∈ V_T.biUnion vertDarts := Finset.mem_biUnion.mpr ⟨v, hv, hmem⟩
    exact ⟨hF0sub (Finset.mem_union_left _ (Finset.mem_union_right _ hbi)),
           hF0sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbi))⟩
  -- Pairwise disjointness of `C₁, C₂, C₃` and no-twin-in-same-arm:
  have hdisj_C : ∀ {Pa Pb : List D} (hPa : DartPath T Pa) (hPb : DartPath T Pb)
      (hsa : dartPathStart T Pa hPa.1 = O) (hsb : dartPathStart T Pb hPb.1 = O)
      (va vb : V) (hea : dartPathEnd T Pa hPa.1 = va) (heb : dartPathEnd T Pb hPb.1 = vb)
      (hOva : O ≠ va) (hOnta : ∀ x ∈ (Pa.map T.vert).tail, x ≠ O)
      (hdisj : ∀ x, x ∈ (Pa.map T.vert).tail ∨ x = va → x ∉ (Pb.map T.vert).tail ∧ x ≠ vb),
      Disjoint (Pa.toFinset ∪ Pa.toFinset.image T.twin) (Pb.toFinset ∪ Pb.toFinset.image T.twin) := by
    intro Pa Pb hPa hPb hsa hsb va vb hea heb hOva hOnta hdisj
    rw [Finset.disjoint_left]; intro d h1 h2
    have h1_nonO : ∃ w, (w = T.vert d ∨ w = T.head d) ∧ (w ∈ (Pa.map T.vert).tail ∨ w = va) := by
      rcases Finset.mem_union.mp h1 with ha | hb
      · exact ⟨T.head d, Or.inr rfl, (hP_verts Pa hPa hsa va hea d (List.mem_toFinset.mp ha)).2⟩
      · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        exact ⟨T.head e, Or.inl rfl, (hP_verts Pa hPa hsa va hea e (List.mem_toFinset.mp he)).2⟩
    have h2_in : ∀ w, (w = T.vert d ∨ w = T.head d) → w = O ∨ w ∈ (Pb.map T.vert).tail ∨ w = vb := by
      intro w hw; rcases Finset.mem_union.mp h2 with ha | hb
      · have hv := hP_verts Pb hPb hsb vb heb d (List.mem_toFinset.mp ha)
        rcases hw with rfl | rfl
        · rcases hv.1 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr hv.2
      · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        have hv := hP_verts Pb hPb hsb vb heb e (List.mem_toFinset.mp he)
        rcases hw with rfl | rfl
        · exact Or.inr hv.2
        · have hh : T.head (T.twin e) = T.vert e := by unfold DartTri.head; rw [T.twin_invol]
          rw [hh]; rcases hv.1 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
    obtain ⟨w, hwe, hw1⟩ := h1_nonO
    rcases h2_in w hwe with hwO | hw2 | hwvb
    · rw [hwO] at hw1
      rcases hw1 with ht | hveq
      · exact hOnta O ht rfl
      · exact hOva hveq
    · exact (hdisj w hw1).1 hw2
    · rw [hwvb] at hw1; exact (hdisj vb hw1).2 rfl
  have hdisj_C12 : Disjoint C₁ C₂ := hdisj_C hP₁ hP₂ hP₁_s hP₂_s v₁ v₂ hP₁_e hP₂_e hOv1 hO_nt1 hdisj12
  have hdisj_C13 : Disjoint C₁ C₃ := hdisj_C hP₁ hP₃ hP₁_s hP₃_s v₁ v₃ hP₁_e hP₃_e hOv1 hO_nt1 hdisj13
  have hdisj_C23 : Disjoint C₂ C₃ := hdisj_C hP₂ hP₃ hP₂_s hP₃_s v₂ v₃ hP₂_e hP₃_e hOv2 hO_nt2 hdisj23
  -- Helper for `P_ne_tw` and `int_only`/`end_only`:
  have hP_ne_tw : ∀ (P : List D) (hP : DartPath T P) (ve : V) (he : dartPathEnd T P hP.1 = ve)
      (hn : (P.map T.vert).Nodup) (hne : ∀ e ∈ P, T.vert e ≠ ve), ∀ e ∈ P, T.twin e ∉ P := by
    intro P hP ve he hn hne e hmem htw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem; obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem htw
    have h1 : T.vert P[j] = T.head P[i] := by rw [hjeq]; rfl
    have h2 : T.head P[j] = T.vert P[i] := by rw [hjeq]; unfold DartTri.head; rw [T.twin_invol]
    by_cases hij : i + 1 < P.length
    · rw [hP.2 ⟨i, by omega⟩] at h1
      have hinj := List.nodup_iff_injective_getElem.mp hn
      have hj_eq : j = i + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i + 1, by simp [hij]⟩) (by simpa using h1))
      by_cases hj2 : j + 1 < P.length
      · rw [hP.2 ⟨j, by omega⟩] at h2
        have : j + 1 = i := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hj2]⟩) (a₂ := ⟨i, by simp [hi]⟩) (by simpa using h2))
        omega
      · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at h2
        exact hne _ (List.getElem_mem hi) (h2.symm.trans he)
    · rw [show P[i]'hi = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at h1
      exact hne _ (List.getElem_mem hj) (h1.trans he)
  have hCut_at_O : ∀ x ∈ Cut, T.vert x = O → x = d₁ ∨ x = d₂ ∨ x = d₃ := by
    intro x hx hvO
    have hat : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (ve : V)
        (he : dartPathEnd T P hP.1 = ve) (hn : (P.map T.vert).Nodup) (hOv : O ≠ ve)
        (hOnt : ∀ y ∈ (P.map T.vert).tail, y ≠ O),
        x ∈ P.toFinset ∪ P.toFinset.image T.twin → x = P[0]'(List.length_pos_of_ne_nil hP.1) := by
      intro P hP hs ve he hn hOv hOnt hmem
      rcases Finset.mem_union.mp hmem with ha | hb
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
        have hinj := List.nodup_iff_injective_getElem.mp hn
        have hi0 : i = 0 := congrArg Fin.val (hinj (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨0, by simp [List.length_pos_of_ne_nil hP.1]⟩)
          (by simpa [dartPathStart] using hvO.trans hs.symm))
        congr 1
      · exfalso; rcases Finset.mem_image.mp hb with ⟨e, hme, rfl⟩
        rcases (hP_verts P hP hs ve he e (List.mem_toFinset.mp hme)).2 with ht | hv
        · exact hOnt O (hvO ▸ ht) rfl
        · exact hOv (hvO.symm.trans hv)
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Or.inl (hat P₁ hP₁ hP₁_s v₁ hP₁_e hP₁_nod hOv1 hO_nt1 h1)
      · exact Or.inr (Or.inl (hat P₂ hP₂ hP₂_s v₂ hP₂_e hP₂_nod hOv2 hO_nt2 h2))
    · exact Or.inr (Or.inr (hat P₃ hP₃ hP₃_s v₃ hP₃_e hP₃_nod hOv3 hO_nt3 h3))
  -- Generic `int_only` and `end_only` for arm `Pa` given `x ∈ Ca`:
  have hArm_only : ∀ (Pa : List D) (hPa : DartPath T Pa) (va : V) (hea : dartPathEnd T Pa hPa.1 = va)
      (hna : (Pa.map T.vert).Nodup) (hnea : ∀ e ∈ Pa, T.vert e ≠ va),
      (∀ i : Fin (Pa.length - 1), ∀ x ∈ Pa.toFinset ∪ Pa.toFinset.image T.twin,
        T.vert x = T.vert (Pa[i.val + 1]'(by omega)) →
        x = T.twin (Pa[i.val]'(by omega)) ∨ x = Pa[i.val + 1]'(by omega)) ∧
      (∀ x ∈ Pa.toFinset ∪ Pa.toFinset.image T.twin, T.vert x = va → x = T.twin (Pa.getLast hPa.1)) := by
    intro Pa hPa va hea hna hnea; constructor
    · intro i x hx hvx; rcases Finset.mem_union.mp hx with ha | hb
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
        have hinj := List.nodup_iff_injective_getElem.mp hna
        have hjeq : j = i.val + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hvx))
        right; congr 1
      · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
        by_cases hjl : j + 1 < Pa.length
        · change T.head (Pa[j]'hj) = _ at hvx; rw [hPa.2 ⟨j, by omega⟩] at hvx
          have hinj := List.nodup_iff_injective_getElem.mp hna
          have hjeq : j + 1 = i.val + 1 := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hvx))
          left; congr 2; omega
        · exfalso; change T.head (Pa[j]'hj) = _ at hvx
          rw [show Pa[j]'hj = Pa.getLast hPa.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hvx
          change dartPathEnd T Pa hPa.1 = _ at hvx; rw [hea] at hvx
          exact hnea _ (List.getElem_mem _) hvx.symm
    · intro x hx hvx; rcases Finset.mem_union.mp hx with ha | hb
      · exact absurd hvx (hnea x (List.mem_toFinset.mp ha))
      · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
        by_cases hjl : j + 1 < Pa.length
        · exfalso; change T.head (Pa[j]'hj) = va at hvx; rw [hPa.2 ⟨j, by omega⟩] at hvx
          exact hnea _ (List.getElem_mem hjl) hvx
        · congr 1; rw [List.getLast_eq_getElem]; congr 1; omega
  -- Helper: if `T.vert x ∈ (Pa.map T.vert).tail ∨ T.vert x = va` then `x ∉ Cb` for any disjoint arm `Pb`:
  have hnot_other : ∀ {Pa Pb : List D} (hPb : DartPath T Pb) (hsb : dartPathStart T Pb hPb.1 = O)
      (va vb : V) (heb : dartPathEnd T Pb hPb.1 = vb) (hOva : O ≠ va)
      (hOnta : ∀ y ∈ (Pa.map T.vert).tail, y ≠ O)
      (hdisj : ∀ y, y ∈ (Pa.map T.vert).tail ∨ y = va → y ∉ (Pb.map T.vert).tail ∧ y ≠ vb),
      ∀ x : D, (T.vert x ∈ (Pa.map T.vert).tail ∨ T.vert x = va) →
        x ∉ Pb.toFinset ∪ Pb.toFinset.image T.twin := by
    intro Pa Pb hPb hsb va vb heb hOva hOnta hdisj x hx hmem
    have hbv : T.vert x = O ∨ T.vert x ∈ (Pb.map T.vert).tail ∨ T.vert x = vb := by
      rcases Finset.mem_union.mp hmem with ha | hb
      · rcases (hP_verts Pb hPb hsb vb heb x (List.mem_toFinset.mp ha)).1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        exact Or.inr (hP_verts Pb hPb hsb vb heb e (List.mem_toFinset.mp he)).2
    rcases hbv with hO | ht | hv
    · rcases hx with h | h
      · exact hOnta _ h hO
      · exact hOva (hO.symm.trans h)
    · exact (hdisj _ hx).1 ht
    · exact (hdisj _ hx).2 hv
  have htail_mem : ∀ (P : List D) (i : Fin (P.length - 1)), T.vert (P[i.val + 1]'(by omega)) ∈ (P.map T.vert).tail := fun P i => by
    have hl : i.val < (P.map T.vert).tail.length := by simp
    have : (P.map T.vert).tail[i.val]'hl = T.vert (P[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
    rw [← this]; exact List.getElem_mem hl
  -- Apply `single_arm_frame_and_shoelace` to `P₁, P₂, P₃`!
  have hArm1 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hP₁ hP₁_reg
    (fun e he => hVT_int _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem he))))) e rfl)
    (fun i x hx => hVT_int _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))))) x hx)
    (fun x hx => hVT_int v₁ hv1_in x (hx.trans hP₁_e))
    (fun i x hvx hxC => (hArm_only P₁ hP₁ v₁ hP₁_e hP₁_nod hP₁_no_end).1 i x
      (((Finset.mem_union.mp hxC).resolve_right (hnot_other hP₃ hP₃_s v₁ v₃ hP₃_e hOv1 hO_nt1 hdisj13 x (Or.inl (hvx ▸ htail_mem P₁ i)))) |> Finset.mem_union.mp |>.resolve_right
        (hnot_other hP₂ hP₂_s v₁ v₂ hP₂_e hOv1 hO_nt1 hdisj12 x (Or.inl (hvx ▸ htail_mem P₁ i)))) hvx)
    (fun x hvx hxC => (hArm_only P₁ hP₁ v₁ hP₁_e hP₁_nod hP₁_no_end).2 x
      (((Finset.mem_union.mp hxC).resolve_right (hnot_other hP₃ hP₃_s v₁ v₃ hP₃_e hOv1 hO_nt1 hdisj13 x (Or.inr (hvx.trans hP₁_e)))) |> Finset.mem_union.mp |>.resolve_right
        (hnot_other hP₂ hP₂_s v₁ v₂ hP₂_e hOv1 hO_nt1 hdisj12 x (Or.inr (hvx.trans hP₁_e)))) (hvx.trans hP₁_e))
  have hdisj21 : ∀ y, y ∈ (P₂.map T.vert).tail ∨ y = v₂ → y ∉ (P₁.map T.vert).tail ∧ y ≠ v₁ := fun y hy =>
    ⟨fun h => by have hd := hdisj12 y (Or.inl h); rcases hy with h' | h' <;> [exact hd.1 h'; exact hd.2 h'],
     fun h => by have hd := hdisj12 y (Or.inr h); rcases hy with h' | h' <;> [exact hd.1 h'; exact hd.2 h']⟩
  have hdisj31 : ∀ y, y ∈ (P₃.map T.vert).tail ∨ y = v₃ → y ∉ (P₁.map T.vert).tail ∧ y ≠ v₁ := fun y hy =>
    ⟨fun h => by have hd := hdisj13 y (Or.inl h); rcases hy with h' | h' <;> [exact hd.1 h'; exact hd.2 h'],
     fun h => by have hd := hdisj13 y (Or.inr h); rcases hy with h' | h' <;> [exact hd.1 h'; exact hd.2 h']⟩
  have hdisj32 : ∀ y, y ∈ (P₃.map T.vert).tail ∨ y = v₃ → y ∉ (P₂.map T.vert).tail ∧ y ≠ v₂ := fun y hy =>
    ⟨fun h => by have hd := hdisj23 y (Or.inl h); rcases hy with h' | h' <;> [exact hd.1 h'; exact hd.2 h'],
     fun h => by have hd := hdisj23 y (Or.inr h); rcases hy with h' | h' <;> [exact hd.1 h'; exact hd.2 h']⟩
  have hArm2 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hP₂ hP₂_reg
    (fun e he => hVT_int _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem he))))) e rfl)
    (fun i x hx => hVT_int _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))))) x hx)
    (fun x hx => hVT_int v₂ hv2_in x (hx.trans hP₂_e))
    (fun i x hvx hxC => (hArm_only P₂ hP₂ v₂ hP₂_e hP₂_nod hP₂_no_end).1 i x
      (((Finset.mem_union.mp hxC).resolve_right (hnot_other hP₃ hP₃_s v₂ v₃ hP₃_e hOv2 hO_nt2 hdisj23 x (Or.inl (hvx ▸ htail_mem P₂ i)))) |> Finset.mem_union.mp |>.resolve_left
        (hnot_other hP₁ hP₁_s v₂ v₁ hP₁_e hOv2 hO_nt2 hdisj21 x (Or.inl (hvx ▸ htail_mem P₂ i)))) hvx)
    (fun x hvx hxC => (hArm_only P₂ hP₂ v₂ hP₂_e hP₂_nod hP₂_no_end).2 x
      (((Finset.mem_union.mp hxC).resolve_right (hnot_other hP₃ hP₃_s v₂ v₃ hP₃_e hOv2 hO_nt2 hdisj23 x (Or.inr (hvx.trans hP₂_e)))) |> Finset.mem_union.mp |>.resolve_left
        (hnot_other hP₁ hP₁_s v₂ v₁ hP₁_e hOv2 hO_nt2 hdisj21 x (Or.inr (hvx.trans hP₂_e)))) (hvx.trans hP₂_e))
  have hArm3 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hP₃ hP₃_reg
    (fun e he => hVT_int _ (Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem he)))) e rfl)
    (fun i x hx => hVT_int _ (Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))))) x hx)
    (fun x hx => hVT_int v₃ hv3_in x (hx.trans hP₃_e))
    (fun i x hvx hxC => (hArm_only P₃ hP₃ v₃ hP₃_e hP₃_nod hP₃_no_end).1 i x
      ((Finset.mem_union.mp hxC).resolve_left fun h12 => by
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hnot_other hP₁ hP₁_s v₃ v₁ hP₁_e hOv3 hO_nt3 hdisj31 x (Or.inl (hvx ▸ htail_mem P₃ i)) h1
        · exact hnot_other hP₂ hP₂_s v₃ v₂ hP₂_e hOv3 hO_nt3 hdisj32 x (Or.inl (hvx ▸ htail_mem P₃ i)) h2) hvx)
    (fun x hvx hxC => (hArm_only P₃ hP₃ v₃ hP₃_e hP₃_nod hP₃_no_end).2 x
      ((Finset.mem_union.mp hxC).resolve_left fun h12 => by
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hnot_other hP₁ hP₁_s v₃ v₁ hP₁_e hOv3 hO_nt3 hdisj31 x (Or.inr (hvx.trans hP₃_e)) h1
        · exact hnot_other hP₂ hP₂_s v₃ v₂ hP₂_e hOv3 hO_nt3 hdisj32 x (Or.inr (hvx.trans hP₃_e)) h2) (hvx.trans hP₃_e))
  -- Step `T.rotVInv` around `O` across the 3 uncut sectors `(0, r₁₂)`, `(r₁₂, r₁₃)`, `(r₁₃, deg O)`!
  have hrot_sector : ∀ (da db : D) (a b : ℕ), a < b → b ≤ G.deg O →
      T.rotVInv^[a] d₁ = da → T.rotVInv^[b] d₁ = db →
      (∀ t, a < t → t < b → t ≠ r₁₂ ∧ t ≠ r₁₃) →
      (frame db).1 = (stepTwin (frame (T.twin da))).1 ∧
      (frame db).2 = (stepTwin (frame (T.twin da))).2 - Fin.ofNat 6 (b - a) := by
    intro da db a b hab hble ha hb hno
    have hva : T.vert da = O := by rw [← ha, vert_rotVInv_iter]; exact hP₁_s
    have hnf_eq : T.nextF (T.twin da) = T.rotVInv da := rfl
    have hreach : T.rotVInv^[b - a - 1] (T.nextF (T.twin da)) = db := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (b - a - 1) da,
          show (b - a - 1).succ = b - a by omega,
          ← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hab)]; exact hb
    have huncut : ∀ m < b - a - 1, T.rotVInv^[m] (T.nextF (T.twin da)) ∈ DiskD ∧
        T.twin (T.rotVInv^[m] (T.nextF (T.twin da))) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF (T.twin da)) ∉ Cut := by
      intro m hm
      have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin da))) = O := by
        rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]; exact hva
      have ⟨h1, h2⟩ := hVT_int O hO_in _ hv
      refine ⟨h1, h2, fun hcut => ?_⟩
      have hidx : T.rotVInv^[m] (T.nextF (T.twin da)) = T.rotVInv^[a + m + 1] d₁ := by
        rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m da, ← ha, ← Function.iterate_add_apply]; congr 1; omega
      have hcancel : ∀ n : ℕ, ∀ x : D, T.rotV^[n] (T.rotVInv^[n] x) = x := fun n => by
        induction n with | zero => intro _; rfl | succ t iht =>
          intro x; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, iht]
      have hd1_v : G.T.vert d₁ = O := hP₁_s
      rcases hCut_at_O _ hcut hv with heq | heq | heq
      · rw [hidx] at heq; exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) heq
      · rw [hidx, ← hrot12] at heq
        have hne := (hno (a + m + 1) (by omega) (by omega)).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1' := congrArg (T.rotV^[a + m + 1]) heq
          have hsp : T.rotVInv^[r₁₂] d₁ = T.rotVInv^[a + m + 1] (T.rotVInv^[r₁₂ - (a + m + 1)] d₁) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
          rw [hsp, hcancel, hcancel] at h1'
          exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) h1'.symm
        · have h1' := congrArg (T.rotV^[r₁₂]) heq
          have hsp : T.rotVInv^[a + m + 1] d₁ = T.rotVInv^[r₁₂] (T.rotVInv^[a + m + 1 - r₁₂] d₁) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
          rw [hsp, hcancel, hcancel] at h1'
          exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) h1'
      · rw [hidx, ← hrot13] at heq
        have hne := (hno (a + m + 1) (by omega) (by omega)).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1' := congrArg (T.rotV^[a + m + 1]) heq
          have hsp : T.rotVInv^[r₁₃] d₁ = T.rotVInv^[a + m + 1] (T.rotVInv^[r₁₃ - (a + m + 1)] d₁) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
          rw [hsp, hcancel, hcancel] at h1'
          exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) h1'.symm
        · have h1' := congrArg (T.rotV^[r₁₃]) heq
          have hsp : T.rotVInv^[a + m + 1] d₁ = T.rotVInv^[r₁₃] (T.rotVInv^[a + m + 1 - r₁₃] d₁) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
          rw [hsp, hcancel, hcancel] at h1'
          exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) h1'
    have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin da)) (b - a - 1) huncut
    rw [hreach, hfr_nf (T.twin da) (hVT_int O hO_in da hva).2] at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2]; unfold stepNextF stepTwin; dsimp only
    have hfin : (2 : Fin 6) - Fin.ofNat 6 (b - a - 1) = 3 - Fin.ofNat 6 (b - a) := by
      have h1 : Fin.ofNat 6 (b - a) = Fin.ofNat 6 (b - a - 1) + 1 := by
        ext; simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]; omega
      rw [h1]; generalize Fin.ofNat 6 (b - a - 1) = x; fin_cases x <;> decide
    rw [add_sub_assoc, hfin, ← add_sub_assoc]
  have hs12 := hrot_sector d₁ d₂ 0 r₁₂ hr1 (by omega) rfl hrot12 (fun t h1 h2 => ⟨by omega, by omega⟩)
  have hs23 := hrot_sector d₂ d₃ r₁₂ r₁₃ hr2 (by omega) hrot12 hrot13 (fun t h1 h2 => ⟨by omega, by omega⟩)
  have hs31 := hrot_sector d₃ d₁ r₁₃ (G.deg O) hr3 le_rfl hrot13
    (by rw [← hP₁_s]; exact rotVInv_pow_deg G.toPlaneTri d₁) (fun t h1 h2 => ⟨by omega, by omega⟩)
  -- Express `frame d₂`, `frame d₃`, `frame d₁` in terms of `α := (frame d₁).2`, `p₁ := (frame d₁).1`, and `a₁, a₂, a₃`:
  set α := (frame d₁).2
  set p₁ := (frame d₁).1; set p₂ := (frame d₂).1; set p₃ := (frame d₃).1
  set k₁ := -Fin.ofNat 6 (G.deg v₁); set k₂ := -Fin.ofNat 6 (G.deg v₂); set k₃ := -Fin.ofNat 6 (G.deg v₃)
  set a₁ := ∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg 0 i)
  set a₂ := ∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg (-Fin.ofNat 6 r₁₂) i)
  set a₃ := ∑ i : Fin P₃.length, unitVec (pathDirs G.toPlaneTri P₃ hP₃ hP₃_reg (-Fin.ofNat 6 r₁₃) i)
  -- `dir₂ = (α + k₁) + (-Fin.ofNat 6 r₁₂)` and `dir₃ = (α + k₁ + k₂) + (-Fin.ofNat 6 r₁₃)`:
  have hdir2 : (frame d₂).2 = (α + k₁) + (-Fin.ofNat 6 r₁₂) := by
    have hb0 := hArm1.2.2.1 ⟨0, List.length_pos_of_ne_nil hP₁.1⟩; dsimp only at hb0; rw [hP₁_e] at hb0
    rw [hs12.2, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]; unfold EisIso.applyFrame EisIso.rotAround; dsimp only
    rw [Nat.sub_zero]; change k₁ + α - Fin.ofNat 6 r₁₂ = (α + k₁) + (-Fin.ofNat 6 r₁₂); abel
  have hdir3 : (frame d₃).2 = (α + k₁ + k₂) + (-Fin.ofNat 6 r₁₃) := by
    have hb0 := hArm2.2.2.1 ⟨0, List.length_pos_of_ne_nil hP₂.1⟩; dsimp only at hb0; rw [hP₂_e] at hb0
    rw [hs23.2, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]; unfold EisIso.applyFrame EisIso.rotAround; dsimp only
    rw [hdir2]
    have hdiff : Fin.ofNat 6 r₁₃ = Fin.ofNat 6 r₁₂ + Fin.ofNat 6 (r₁₃ - r₁₂) := by
      ext; simp only [Fin.val_ofNat, Fin.val_add]; omega
    rw [hdiff]; change k₂ + (α + k₁ + -Fin.ofNat 6 r₁₂) - Fin.ofNat 6 (r₁₃ - r₁₂) = (α + k₁ + k₂) + -(Fin.ofNat 6 r₁₂ + Fin.ofNat 6 (r₁₃ - r₁₂)); abel
  -- Actual displacements `Δ₁ = rotEis α a₁`, `Δ₂ = rotEis (α + k₁) a₂`, `Δ₃ = rotEis (α + k₁ + k₂) a₃`!
  have hΔ1 : (∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg (frame d₁).2 i)) = rotEis α a₁ := by
    have h := hsum_rot P₁ hP₁ hP₁_reg α 0; rwa [add_zero] at h
  have hΔ2 : (∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg (frame d₂).2 i)) = rotEis (α + k₁) a₂ := by
    rw [hdir2]; exact hsum_rot P₂ hP₂ hP₂_reg (α + k₁) (-Fin.ofNat 6 r₁₂)
  have hΔ3 : (∑ i : Fin P₃.length, unitVec (pathDirs G.toPlaneTri P₃ hP₃ hP₃_reg (frame d₃).2 i)) = rotEis (α + k₁ + k₂) a₃ := by
    rw [hdir3]; exact hsum_rot P₃ hP₃ hP₃_reg (α + k₁ + k₂) (-Fin.ofNat 6 r₁₃)
  -- Helper: `(stepTwin (frame (twin d_i))).1 = p_i + (Δ_i - rotEis k_i Δ_i)`!
  have hjump : ∀ (p Δ : Eis) (k : Fin 6),
      (EisIso.rotAround (eAdd p Δ) k).apply p = eAdd p (eSub Δ (rotEis k Δ)) := by
    intro ⟨px, py⟩ ⟨dx, dy⟩ k; fin_cases k <;> (ext <;> simp [EisIso.rotAround_apply, eAdd, eSub, rotEis] <;> ring)
  set c₁ := eSub a₁ (rotEis k₁ a₁)
  set c₂ := rotEis k₁ (eSub a₂ (rotEis k₂ a₂))
  set c₃ := rotEis (k₁ + k₂) (eSub a₃ (rotEis k₃ a₃))
  have hrot_eSub : ∀ (m : Fin 6) (u v : Eis), rotEis m (eSub u v) = eSub (rotEis m u) (rotEis m v) := by
    intro m ⟨u1, u2⟩ ⟨v1, v2⟩; fin_cases m <;> (ext <;> simp [eSub, rotEis] <;> ring)
  have hrot_sub_comm : ∀ (m k : Fin 6) (a : Eis),
      eSub (rotEis m a) (rotEis k (rotEis m a)) = rotEis m (eSub a (rotEis k a)) := by
    intro m k a; rw [hrot_eSub, rotEis_add, add_comm k m, ← rotEis_add]
  have hp2_eq : p₂ = eAdd p₁ (rotEis α c₁) := by
    have hb0 := hArm1.2.2.1 ⟨0, List.length_pos_of_ne_nil hP₁.1⟩; dsimp only at hb0; rw [hP₁_e, hΔ1] at hb0
    rw [hs12.1, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]; unfold EisIso.applyFrame; dsimp only
    rw [hjump p₁ (rotEis α a₁) k₁, hrot_sub_comm]
  have hp3_eq : p₃ = eAdd p₂ (rotEis α c₂) := by
    have hb0 := hArm2.2.2.1 ⟨0, List.length_pos_of_ne_nil hP₂.1⟩; dsimp only at hb0; rw [hP₂_e, hΔ2] at hb0
    rw [hs23.1, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]; unfold EisIso.applyFrame; dsimp only
    rw [hjump p₂ (rotEis (α + k₁) a₂) k₂, hrot_sub_comm, ← rotEis_add]
  have hp1_eq : p₁ = eAdd p₃ (rotEis α c₃) := by
    have hb0 := hArm3.2.2.1 ⟨0, List.length_pos_of_ne_nil hP₃.1⟩; dsimp only at hb0; rw [hP₃_e, hΔ3] at hb0
    rw [hs31.1, hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]; unfold EisIso.applyFrame; dsimp only
    rw [hjump p₃ (rotEis (α + k₁ + k₂) a₃) k₃, hrot_sub_comm, add_assoc α k₁ k₂, ← rotEis_add]
  -- Closure `c₁ + c₂ + c₃ = (0, 0)`!
  have hsum_rot_c : rotEis α (eAdd (eAdd c₁ c₂) c₃) = (0, 0) := by
    have h1 := hp1_eq; rw [hp3_eq, hp2_eq, eAdd_assoc, eAdd_assoc, ← rotEis_eAdd, ← rotEis_eAdd, ← eAdd_assoc] at h1
    generalize p₁ = pp at h1
    generalize rotEis α (eAdd (eAdd c₁ c₂) c₃) = ss at h1 ⊢
    rcases pp with ⟨x1, y1⟩; rcases ss with ⟨sx, sy⟩
    have hx := congrArg Prod.fst h1; have hy := congrArg Prod.snd h1
    simp only [eAdd] at hx hy; exact Prod.ext (by omega) (by omega)
  have hsum_c : eAdd (eAdd c₁ c₂) c₃ = (0, 0) := by
    have h := congrArg (rotEis (-α)) hsum_rot_c
    rw [rotEis_add, neg_add_cancel, rotEis_zero] at h
    rw [h]; generalize α = α0; fin_cases α0 <;> rfl
  -- Shoelace evaluation `-2 = ∑_{Cut} = Arm1 + Arm2 + Arm3`!
  have hsum_arm : ∀ (P : List D) (hP : DartPath T P) (ve : V) (he : dartPathEnd T P hP.1 = ve)
      (hn : (P.map T.vert).Nodup) (hne : ∀ e ∈ P, T.vert e ≠ ve),
      ∑ d ∈ P.toFinset ∪ P.toFinset.image T.twin, dartShoelace (frame d) =
        (P.map (fun e => dartShoelace (frame e))).sum + ((P.map T.twin).map (fun e => dartShoelace (frame e))).sum := by
    intro P hP ve he hn hne
    have hnd : P.Nodup := List.Nodup.of_map T.vert hn
    have hd : Disjoint P.toFinset (P.toFinset.image T.twin) := Finset.disjoint_left.mpr fun d h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨e, hme, rfl⟩
      exact hP_ne_tw P hP ve he hn hne e (List.mem_toFinset.mp hme) (List.mem_toFinset.mp h1)
    have himg : P.toFinset.image T.twin = (P.map T.twin).toFinset := by ext x; simp
    rw [Finset.sum_union hd, List.sum_toFinset _ hnd, himg,
        List.sum_toFinset _ (hnd.map fun a b h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)]
  have hdisj_12_3 : Disjoint (C₁ ∪ C₂) C₃ := Finset.disjoint_union_left.mpr ⟨hdisj_C13, hdisj_C23⟩
  rw [Finset.sum_union hdisj_12_3, Finset.sum_union hdisj_C12,
      hsum_arm P₁ hP₁ v₁ hP₁_e hP₁_nod hP₁_no_end,
      hsum_arm P₂ hP₂ v₂ hP₂_e hP₂_nod hP₂_no_end,
      hsum_arm P₃ hP₃ v₃ hP₃_e hP₃_nod hP₃_no_end] at hsh
  have ha1_sh := hArm1.2.2.2; rw [hP₁_e, hΔ1] at ha1_sh
  have ha2_sh := hArm2.2.2.2; rw [hP₂_e, hΔ2] at ha2_sh
  have ha3_sh := hArm3.2.2.2; rw [hP₃_e, hΔ3] at ha3_sh
  rw [ha1_sh, ha2_sh, ha3_sh] at hsh
  have hsimp_term : ∀ (p Δ : Eis) (k : Fin 6),
      eCross (eAdd p Δ) (eSub (rotEis k (eSub p (eAdd p Δ))) (eSub p (eAdd p Δ))) =
        eCross p (eSub Δ (rotEis k Δ)) - eCross Δ (rotEis k Δ) := by
    intro ⟨px, py⟩ ⟨dx, dy⟩ k; fin_cases k <;> (simp [eAdd, eSub, rotEis, eCross]; ring)
  rw [hsimp_term p₁ (rotEis α a₁) k₁, hsimp_term p₂ (rotEis (α + k₁) a₂) k₂,
      hsimp_term p₃ (rotEis (α + k₁ + k₂) a₃) k₃] at hsh
  -- Rewrite `eCross (rotEis m a) (rotEis k (rotEis m a)) = eCross a (rotEis k a)` and `eSub (rotEis m a) (rotEis k (rotEis m a)) = rotEis α c_i`:
  have hcr_rot : ∀ (m k : Fin 6) (a : Eis), eCross (rotEis m a) (rotEis k (rotEis m a)) = eCross a (rotEis k a) := by
    intro m k a; rw [rotEis_add, add_comm k m, ← rotEis_add, eCross_rotEis]
  have hs1 : eSub (rotEis α a₁) (rotEis k₁ (rotEis α a₁)) = rotEis α c₁ := by
    rw [hrot_sub_comm]
  have hs2 : eSub (rotEis (α + k₁) a₂) (rotEis k₂ (rotEis (α + k₁) a₂)) = rotEis α c₂ := by
    rw [hrot_sub_comm, ← rotEis_add]
  have hs3 : eSub (rotEis (α + k₁ + k₂) a₃) (rotEis k₃ (rotEis (α + k₁ + k₂) a₃)) = rotEis α c₃ := by
    rw [hrot_sub_comm, add_assoc α k₁ k₂, ← rotEis_add]
  rw [hcr_rot, hcr_rot, hcr_rot, hs1, hs2, hs3, hp3_eq, hp2_eq] at hsh
  have hpoly : eCross p₁ (rotEis α c₁) + eCross (eAdd p₁ (rotEis α c₁)) (rotEis α c₂) +
      eCross (eAdd (eAdd p₁ (rotEis α c₁)) (rotEis α c₂)) (rotEis α c₃) = eCross c₁ c₂ := by
    have hcr_eq : eCross (rotEis α c₁) (rotEis α c₂) = eCross c₁ c₂ := eCross_rotEis α c₁ c₂
    rw [← hcr_eq]
    have hrc3 : rotEis α c₃ = eNeg (eAdd (rotEis α c₁) (rotEis α c₂)) := by
      have h := hsum_rot_c; rw [rotEis_eAdd, rotEis_eAdd] at h
      generalize rotEis α c₁ = u1 at h ⊢; generalize rotEis α c₂ = u2 at h ⊢; generalize rotEis α c₃ = u3 at h ⊢
      rcases u1 with ⟨x1, y1⟩; rcases u2 with ⟨x2, y2⟩; rcases u3 with ⟨x3, y3⟩
      have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
      simp only [eAdd] at hx hy; ext <;> simp only [eAdd, eNeg] <;> omega
    rw [hrc3]
    generalize p₁ = pp; generalize rotEis α c₁ = u1; generalize rotEis α c₂ = u2
    rcases pp with ⟨px, py⟩; rcases u1 with ⟨x1, y1⟩; rcases u2 with ⟨x2, y2⟩
    simp [eAdd, eNeg, eCross]; ring
  exact ⟨hsum_c, by linarith⟩

end RootedTreeContour

end Conjectures.ArxivProblems.TriangularMinusOneAux
