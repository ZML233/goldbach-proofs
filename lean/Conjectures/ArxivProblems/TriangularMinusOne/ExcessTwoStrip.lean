import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoPairs2

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.3 (`ExcessTwoStrip`):
- `dipole_path_contour_eq`: master contour holonomy & shoelace theorem for a dipole-capped
  regular-interior path `y₁ --(e₁)-- x₁ --(M)-- x₂ --(e₂)-- y₂` on any `HomotopyDiskPlane`.
- `no_shorter_75_path`, `no_shorter_55_path`: rule out shorter cross-paths between `{u₁, v₁}`
  and `{u₂, v₂}`.
- **Lemma 6.4 (`lemma_strip`)**: on any `HomotopyDiskPlane` with `(7, 7, 5, 5)` exceptional
  vertices `{u₁, u₂, v₁, v₂}` and edges `e₁ : u₁ → v₁`, `e₂ : u₂ → v₂`, every shortest dart path
  `P` from `u₁` to `u₂` avoids `{v₁, v₂}`, is completely straight (`rotV^[3]`), and enters/exits
  at exact CW gaps `(r₁, r₂) ∈ {(5, 2), (2, 5)}`!

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.3.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessTwoStrip

variable {D V : Type*}

/-! ### Part 1: Lightweight `Fin 6` / `unitVec` helpers -/

private lemma sfin6_eq (d : Fin 6) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
  fin_cases d <;> decide

private lemma srot_eSub (m : Fin 6) (u v : Eis) :
    rotEis m (eSub u v) = eSub (rotEis m u) (rotEis m v) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  rcases sfin6_eq m with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext <;> simp [eSub, rotEis] <;> ring)

private lemma srot_neg (m : Fin 6) (u : Eis) : rotEis m (eNeg u) = eNeg (rotEis m u) := by
  rcases u with ⟨x, y⟩
  rcases sfin6_eq m with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext <;> simp [rotEis, eNeg] <;> omega)

private lemma srot_sub_comm (m k : Fin 6) (a : Eis) :
    eSub (rotEis m a) (rotEis k (rotEis m a)) = rotEis m (eSub a (rotEis k a)) := by
  rw [srot_eSub, rotEis_add, add_comm k m, ← rotEis_add]

private lemma sunit_add3 (d : Fin 6) : unitVec (d + 3) = eNeg (unitVec d) := by
  rcases sfin6_eq d with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma scr_add (p v : Eis) : eCross p (eAdd p v) = eCross p v := by
  rcases p with ⟨px, py⟩; rcases v with ⟨vx, vy⟩; simp [eCross, eAdd]; ring

private lemma seAdd_cancel_zero (p a b : Eis) (h : p = eAdd (eAdd p a) b) : eAdd a b = (0, 0) := by
  rcases p with ⟨px, py⟩; rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
  have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
  simp only [eAdd] at hx hy ⊢; exact Prod.ext (by omega) (by omega)

private lemma seAdd_step_assoc (p t u : Eis) : eAdd (eAdd p t) u = eAdd (eAdd p u) t := by
  rcases p with ⟨px, py⟩; rcases t with ⟨tx, ty⟩; rcases u with ⟨ux, uy⟩
  ext <;> simp [eAdd] <;> ring

private lemma shneg_cr (p u v : Eis) :
    eCross p u + eCross (eAdd p u) (eNeg v) = eCross p (eSub u v) - eCross u v := by
  rcases p with ⟨px, py⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp [eCross, eAdd, eNeg, eSub]; ring

private lemma scr_rot (m k : Fin 6) (a : Eis) :
    eCross (rotEis m a) (rotEis k (rotEis m a)) = eCross a (rotEis k a) := by
  rw [rotEis_add, add_comm k m, ← rotEis_add, eCross_rotEis]

private lemma sjump (p Δ : Eis) (k : Fin 6) :
    (EisIso.rotAround (eAdd p Δ) k).apply p = eAdd p (eSub Δ (rotEis k Δ)) := by
  rcases p with ⟨px, py⟩; rcases Δ with ⟨dx, dy⟩
  rcases sfin6_eq k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext <;> simp [EisIso.rotAround_apply, eAdd, eSub, rotEis] <;> ring)

private lemma srot_cancel {T : DartTri D V} :
    ∀ n : ℕ, ∀ x : D, T.rotV^[n] (T.rotVInv^[n] x) = x
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV,
        T.rotV_rotVInv, srot_cancel n x]

private lemma ssum_eCross_right {ι : Type*} (s : Finset ι) (f : ι → Eis) (t : Eis) :
    ∑ i ∈ s, eCross (f i) t = eCross (∑ i ∈ s, f i) t := by
  induction s using Finset.induction_on with
  | empty => simp [eCross]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    rcases f a with ⟨ax, ay⟩; rcases ∑ i ∈ s, f i with ⟨sx, sy⟩; rcases t with ⟨tx, ty⟩
    simp [eCross]; ring

/-! ### Part 2: Master Dipole-Path Contour Theorem (`dipole_path_contour_eq`) -/

set_option maxHeartbeats 800000 in
/-- **Dipole-Path Contour Theorem**: on any `HomotopyDiskPlane D V` whose exceptional vertices
are contained in `{x₁, x₂, y₁, y₂}` (4 pairwise distinct vertices) with
`(deg x₁, deg y₁), (deg x₂, deg y₂) ∈ {(7, 5), (5, 7)}`, given:
- `e₁ : x₁ → y₁` and `e₂ : x₂ → y₂`,
- a simple regular-interior dart path `M` from `x₁` to `x₂` avoiding `{y₁, y₂}`,
- CW gap `r₁` (`0 < r₁ < deg x₁`) with `rotVInv^[r₁] e₁ = M[0]`,
- CW gap `r₂` (`0 < r₂ < deg x₂`) with `rotVInv^[r₂] (twin M.getLast) = e₂`,
the holonomy vector sum vanishes and the shoelace sum equals `-2`! -/
theorem dipole_path_contour_eq (G : HomotopyDiskPlane D V)
    (x₁ x₂ y₁ y₂ : V)
    (hx12 : x₁ ≠ x₂) (hx1y1 : x₁ ≠ y₁) (hx1y2 : x₁ ≠ y₂)
    (hx2y1 : x₂ ≠ y₁) (hx2y2 : x₂ ≠ y₂) (hy12 : y₁ ≠ y₂)
    (hdp1 : (G.deg x₁ = 7 ∧ G.deg y₁ = 5) ∨ (G.deg x₁ = 5 ∧ G.deg y₁ = 7))
    (hdp2 : (G.deg x₂ = 7 ∧ G.deg y₂ = 5) ∨ (G.deg x₂ = 5 ∧ G.deg y₂ = 7))
    (honly : ∀ v : V, G.deg v ≠ 6 → v = x₁ ∨ v = x₂ ∨ v = y₁ ∨ v = y₂)
    (e₁ e₂ : D) (he1v : G.T.vert e₁ = x₁) (he1h : G.T.head e₁ = y₁)
    (he2v : G.T.vert e₂ = x₂) (he2h : G.T.head e₂ = y₂)
    (M : List D) (hM : DartPath G.T M)
    (hM_s : dartPathStart G.T M hM.1 = x₁) (hM_e : dartPathEnd G.T M hM.1 = x₂)
    (hM_nod : (M.map G.T.vert).Nodup) (hM_no_end : ∀ d ∈ M, G.T.vert d ≠ x₂)
    (hM_reg : ∀ i : Fin (M.length - 1), G.deg (G.T.vert (M[i.val + 1]'(by omega))) = 6)
    (hM_no_y : ∀ d ∈ M, G.T.vert d ≠ y₁ ∧ G.T.vert d ≠ y₂)
    (r₁ r₂ : ℕ) (hr1_pos : 0 < r₁) (hr1_lt : r₁ < G.deg x₁)
    (hr2_pos : 0 < r₂) (hr2_lt : r₂ < G.deg x₂)
    (hrot1 : G.T.rotVInv^[r₁] e₁ = M[0]'(List.length_pos_of_ne_nil hM.1))
    (hrot2 : G.T.rotVInv^[r₂] (G.T.twin (M.getLast hM.1)) = e₂) :
    let k₁ := -Fin.ofNat 6 (G.deg y₁)
    let k₂ := -Fin.ofNat 6 (G.deg y₂)
    let θ_M : Fin 6 := -Fin.ofNat 6 r₁
    let θ_end : Fin 6 := pathDirs G.toPlaneTri M hM hM_reg θ_M ⟨M.length - 1, by
      have := List.length_pos_of_ne_nil hM.1; omega⟩
    let θ₂ : Fin 6 := θ_end + 3 - Fin.ofNat 6 r₂
    let a_M := ∑ i : Fin M.length, unitVec (pathDirs G.toPlaneTri M hM hM_reg θ_M i)
    let t₁ := eSub (unitVec 0) (rotEis k₁ (unitVec 0))
    let t₂ := eSub (unitVec θ₂) (rotEis k₂ (unitVec θ₂))
    eAdd t₁ (rotEis k₁ t₂) = (0, 0) ∧
    -eCross (unitVec 0) (rotEis k₁ (unitVec 0)) - eCross (unitVec θ₂) (rotEis k₂ (unitVec θ₂)) +
      2 * eCross a_M t₂ = -2 := by
  set T := G.T
  have hMpos : 0 < M.length := List.length_pos_of_ne_nil hM.1
  set d₀ := M[0]'hMpos
  set dL := M.getLast hM.1
  -- Build tree path `Q = [twin e₁] ++ M ++ [e₂]` from `y₁` to `y₂`:
  have hte1_dp : DartPath T [T.twin e₁] := ⟨List.cons_ne_nil _ _, fun i => by have := i.isLt; simp at this⟩
  have he2_dp : DartPath T [e₂] := ⟨List.cons_ne_nil _ _, fun i => by have := i.isLt; simp at this⟩
  obtain ⟨hQ1, hQ1_s, hQ1_e⟩ := dartPath_append hte1_dp hM (by
    change T.head (T.twin e₁) = dartPathStart T M hM.1
    unfold DartTri.head; rw [T.twin_invol]; exact he1v.trans hM_s.symm)
  obtain ⟨hQ, hQ_s, hQ_e⟩ := dartPath_append hQ1 he2_dp (hQ1_e.trans (hM_e.trans he2v.symm))
  set Q := ([T.twin e₁] ++ M) ++ [e₂]
  have hQ_len : Q.length = M.length + 2 := by simp [Q]
  have hQ_0 : Q[0]'(by omega) = T.twin e₁ := by simp [Q]
  have hQ_mid : ∀ j (hj : j < M.length), Q[j + 1]'(by omega) = M[j]'hj := fun j hj => by
    dsimp only [Q]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    congr 1
  have hQ_last : Q[M.length + 1]'(by omega) = e₂ := by
    dsimp only [Q]; rw [List.getElem_append_right (by simp)]; simp
  have hQ_nod : (Q.map T.vert).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hij
    suffices hlt : ∀ a b (ha : a < Q.length) (hb : b < Q.length), a < b → T.vert (Q[a]'ha) = T.vert (Q[b]'hb) → False by
      apply Fin.ext; by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt i j hi hj h hij
      · exact hlt j i hj hi h hij.symm
    intro a b ha hb hab heq
    by_cases ha0 : a = 0
    · subst ha0; rw [hQ_0] at heq
      have hvy : T.vert (T.twin e₁) = y₁ := he1h
      by_cases hbm : b ≤ M.length
      · have hb' := hQ_mid (b - 1) (by omega)
        have hbq : Q[b]'hb = M[b - 1]'(by omega) := by
          have : (b - 1) + 1 = b := by omega
          simpa [this] using hb'
        rw [hbq] at heq
        exact (hM_no_y _ (List.getElem_mem _)).1 (heq.symm.trans hvy)
      · have hbe : b = M.length + 1 := by omega
        subst hbe; rw [hQ_last] at heq
        exact hx2y1 (he2v.symm.trans (heq.symm.trans hvy))
    · by_cases hbm : b ≤ M.length
      · have hqa : Q[a]'ha = M[a - 1]'(by omega) := by
          have : (a - 1) + 1 = a := by omega
          simpa [this] using hQ_mid (a - 1) (by omega)
        have hqb : Q[b]'hb = M[b - 1]'(by omega) := by
          have : (b - 1) + 1 = b := by omega
          simpa [this] using hQ_mid (b - 1) (by omega)
        rw [hqa, hqb] at heq
        have hinj := List.nodup_iff_injective_getElem.mp hM_nod
        have := congrArg Fin.val (hinj (a₁ := ⟨a - 1, by simp; omega⟩)
          (a₂ := ⟨b - 1, by simp; omega⟩) (by simpa using heq))
        dsimp only at this; omega
      · have hbe : b = M.length + 1 := by omega
        subst hbe; rw [hQ_last] at heq
        have hqa : Q[a]'ha = M[a - 1]'(by omega) := by
          have : (a - 1) + 1 = a := by omega
          simpa [this] using hQ_mid (a - 1) (by omega)
        rw [hqa] at heq
        exact hM_no_end _ (List.getElem_mem _) (heq.trans he2v)
  have hQ_no_end : ∀ d ∈ Q, T.vert d ≠ y₂ := by
    intro d hd hdy2; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    by_cases hk0 : k = 0
    · subst hk0; rw [hQ_0] at hdy2; exact hy12 (he1h.symm.trans hdy2)
    · by_cases hkm : k ≤ M.length
      · have hqk : Q[k]'hk = M[k - 1]'(by omega) := by
          have : (k - 1) + 1 = k := by omega
          simpa [this] using hQ_mid (k - 1) (by omega)
        rw [hqk] at hdy2; exact (hM_no_y _ (List.getElem_mem _)).2 hdy2
      · have hke : k = M.length + 1 := by omega
        subst hke; rw [hQ_last] at hdy2; exact hx2y2 (he2v.symm.trans hdy2)
  set Cut : Finset D := Q.toFinset ∪ Q.toFinset.image T.twin
  set V_T : Finset V := (Q.map T.vert).toFinset ∪ {y₂}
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
        change dartPathEnd T Q hQ.1 = _ at h2; rw [hQ_e] at h2
        exact hQ_no_end _ (List.getElem_mem hi) (h2.symm.trans he2h)
    · rw [show Q[i]'hi = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at h1
      change _ = dartPathEnd T Q hQ.1 at h1; rw [hQ_e] at h1
      exact hQ_no_end _ (List.getElem_mem hj) (h1.trans he2h)
  have hforest : IsForestDarts T Cut := by
    let idx (k : ℕ) : V := if h : k < Q.length then T.vert (Q[k]'h) else y₂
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
        rw [show Q[k]'hk = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
        exact hQ_e.trans he2h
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
        change dartPathEnd T Q hQ.1 ∈ V_T; rw [hQ_e]
        exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he2h)
  have hVT_conn : ∀ α : V → ℤ, (∀ d ∈ Cut, α (T.head d) = α (T.vert d)) → ∃ c : ℤ, ∀ v ∈ V_T, α v = c := by
    intro α hα; refine ⟨α y₁, fun v hv => ?_⟩
    have hwalk : ∀ k (hk : k < Q.length), α (T.vert (Q[k]'hk)) = α y₁ := by
      intro k; induction k with
      | zero => intro _; rw [hQ_0]; exact congrArg α he1h
      | succ m ih =>
        intro hm
        have hstep := hα (Q[m]'(by omega)) (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)))
        rw [hQ.2 ⟨m, by omega⟩] at hstep; exact hstep.trans (ih (by omega))
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact hwalk k hk
    · rw [Finset.mem_singleton.mp h2, ← he2h, show T.head e₂ = dartPathEnd T Q hQ.1 from hQ_e.symm]
      unfold dartPathEnd; rw [List.getLast_eq_getElem]
      have hstep := hα (Q[Q.length - 1]'(by omega)) (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)))
      exact hstep.trans (hwalk _ _)
  have hy1_in : y₁ ∈ V_T := Finset.mem_union_left _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨Q[0]'(by omega), List.getElem_mem _, by rw [hQ_0]; exact he1h⟩))
  have hx1_in : x₁ ∈ V_T := Finset.mem_union_left _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨Q[1]'(by omega), List.getElem_mem _, by rw [hQ_mid 0 hMpos]; exact hM_s⟩))
  have hx2_in : x₂ ∈ V_T := Finset.mem_union_left _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨Q[M.length + 1]'(by omega), List.getElem_mem _, by rw [hQ_last]; exact he2v⟩))
  have hy2_in : y₂ ∈ V_T := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hVT_exc : ∀ v : V, G.deg v ≠ 6 → v ∈ V_T := fun v hv => by
    rcases honly v hv with rfl | rfl | rfl | rfl <;> assumption
  let vertDarts (v : V) : Finset D := (Finset.range (G.deg v)).image (fun i => T.rotV^[i] (G.exists_dart v).choose)
  set F_star : Finset D := Cut ∪ V_T.biUnion vertDarts ∪ (V_T.biUnion vertDarts).image T.twin
  have hVT_ne : ∀ v ∈ V_T, ∃ d ∈ F_star, T.vert d = v := fun v hv =>
    ⟨(G.exists_dart v).choose, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (G.deg_pos v), rfl⟩⟩)),
      (G.exists_dart v).choose_spec⟩
  obtain ⟨_, DiskD, _, frame, _, hF0sub, hD_nf, _, hfr_nf, hfr_tw, _, hsh⟩ :=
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
        change dartPathEnd T Q hQ.1 = _ at hvx; rw [hQ_e] at hvx
        exact hQ_no_end _ (List.getElem_mem hk) (hvx.symm.trans he2h)
  have hCut_x1 : ∀ x ∈ Cut, T.vert x = x₁ → x = e₁ ∨ x = d₀ := by
    intro x hx hvx
    have hv' : T.vert x = T.vert (Q[1]'(by omega)) := hvx.trans (by rw [hQ_mid 0 hMpos]; exact hM_s.symm)
    rcases hCut_at_Q 1 (by omega) x hv' hx with h | ⟨_, h⟩
    · right; rwa [hQ_mid 0 hMpos] at h
    · left; change x = T.twin (Q[0]'(by omega)) at h; rw [hQ_0, T.twin_invol] at h; exact h
  have hCut_x2 : ∀ x ∈ Cut, T.vert x = x₂ → x = T.twin dL ∨ x = e₂ := by
    intro x hx hvx
    have hv' : T.vert x = T.vert (Q[M.length + 1]'(by omega)) := hvx.trans (by rw [hQ_last]; exact he2v.symm)
    rcases hCut_at_Q (M.length + 1) (by omega) x hv' hx with h | ⟨_, h⟩
    · right; rwa [hQ_last] at h
    · left
      have hqm : Q[M.length + 1 - 1]'(by omega) = dL := by
        dsimp only [dL]; rw [List.getLast_eq_getElem]
        have := hQ_mid (M.length - 1) (by omega)
        have hidx : (M.length - 1) + 1 = M.length + 1 - 1 := by omega
        simpa [hidx] using this
      rwa [hqm] at h
  have hCut_y1 : ∀ x : D, T.vert x = y₁ → x ∈ Cut → x = T.twin e₁ := by
    intro x hvx hxC
    rcases hCut_at_Q 0 (by omega) x (hvx.trans (by rw [hQ_0]; exact he1h.symm)) hxC with h | ⟨h0, _⟩
    · rwa [hQ_0] at h
    · omega
  have hCut_y2 : ∀ x : D, T.vert x = y₂ → x ∈ Cut → x = T.twin e₂ := by
    intro x hvx hxC; rcases Finset.mem_union.mp hxC with ha | hb
    · exact absurd hvx (hQ_no_end x (List.mem_toFinset.mp ha))
    · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
      by_cases hjl : j + 1 < Q.length
      · exfalso; change T.head (Q[j]'hj) = y₂ at hvx; rw [hQ.2 ⟨j, by omega⟩] at hvx
        exact hQ_no_end _ (List.getElem_mem hjl) hvx
      · congr 1
        have : j = M.length + 1 := by omega
        subst this; exact hQ_last
  have hM_sub_VT : ∀ x ∈ M, T.vert x ∈ V_T := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [← hQ_mid j hj]
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))
  have hM_int_only : ∀ i : Fin (M.length - 1), ∀ x : D, T.vert x = T.vert (M[i.val + 1]'(by omega)) → x ∈ Cut →
      x = T.twin (M[i.val]'(by omega)) ∨ x = M[i.val + 1]'(by omega) := by
    intro i x hvx hxC
    rcases hCut_at_Q (i.val + 2) (by omega) x (by rw [hQ_mid (i.val + 1) (by omega)]; exact hvx) hxC with h | ⟨_, h⟩
    · right; rwa [hQ_mid (i.val + 1) (by omega)] at h
    · left
      have hqm : Q[i.val + 2 - 1]'(by omega) = M[i.val]'(by omega) := hQ_mid i.val (by omega)
      rwa [hqm] at h
  -- Endpoint arm frames for `[e₁]` and `[e₂]`:
  have hdp1_e1 : DartPath T [e₁] := ⟨List.cons_ne_nil _ _, fun i => by have := i.isLt; simp at this⟩
  have hreg1_e1 : ∀ i : Fin ([e₁].length - 1), G.deg (T.vert ([e₁][i.val + 1]'(by omega))) = 6 :=
    fun i => by have := i.isLt; simp at this
  have hreg2_e2 : ∀ i : Fin ([e₂].length - 1), G.deg (T.vert ([e₂][i.val + 1]'(by omega))) = 6 :=
    fun i => by have := i.isLt; simp at this
  have hArm1 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hdp1_e1 hreg1_e1
    (fun e he => by simp at he; rw [he]; exact hVT_int x₁ hx1_in e₁ he1v)
    (fun i => by have := i.isLt; simp at this)
    (fun z hz => hVT_int y₁ hy1_in z (hz.trans he1h))
    (fun i => by have := i.isLt; simp at this)
    (fun z hz hc => hCut_y1 z (hz.trans he1h) hc)
  have hArm2 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw he2_dp hreg2_e2
    (fun e he => by simp at he; rw [he]; exact hVT_int x₂ hx2_in e₂ he2v)
    (fun i => by have := i.isLt; simp at this)
    (fun z hz => hVT_int y₂ hy2_in z (hz.trans he2h))
    (fun i => by have := i.isLt; simp at this)
    (fun z hz hc => hCut_y2 z (hz.trans he2h) hc)
  -- Helper for `rotVInv` gap between two cut darts at a vertex `u ∈ V_T`:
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
        have h1' := congrArg (T.rotV^[m + 1]) heq
        have hsp : T.rotVInv^[r] da = T.rotVInv^[m + 1] (T.rotVInv^[r - (m + 1)] da) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hsp, srot_cancel, srot_cancel] at h1'
        exact rotVInv_inj_lt G.toPlaneTri da (by omega) (by rw [hva]; omega) h1'.symm
    have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin da)) (r - 1) huncut
    rw [hreach, hfr_nf (T.twin da) (hVT_int u hu da hva).2] at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2]; unfold stepNextF stepTwin; dsimp only
    have hfin : (2 : Fin 6) - Fin.ofNat 6 (r - 1) = 3 - Fin.ofNat 6 r := by
      have h1 : Fin.ofNat 6 r = Fin.ofNat 6 (r - 1) + 1 := by
        ext; simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]; omega
      rw [h1]; generalize Fin.ofNat 6 (r - 1) = x; rcases sfin6_eq x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [add_sub_assoc, hfin, ← add_sub_assoc]
  -- Set up angles and translations:
  set p₁ := (frame e₁).1
  set α := (frame e₁).2
  set k₁ := -Fin.ofNat 6 (G.deg y₁)
  set k₂ := -Fin.ofNat 6 (G.deg y₂)
  set θ_M : Fin 6 := -Fin.ofNat 6 r₁
  set θ_end : Fin 6 := pathDirs G.toPlaneTri M hM hM_reg θ_M ⟨M.length - 1, by omega⟩
  set θ₂ : Fin 6 := θ_end + 3 - Fin.ofNat 6 r₂
  set a_M := ∑ i : Fin M.length, unitVec (pathDirs G.toPlaneTri M hM hM_reg θ_M i)
  set t₁ := eSub (unitVec 0) (rotEis k₁ (unitVec 0))
  set t₂ := eSub (unitVec θ₂) (rotEis k₂ (unitVec θ₂))
  have hk2_sum : k₂ + (-Fin.ofNat 6 (G.deg x₂)) = 0 := by
    rcases hdp2 with ⟨h7, h5⟩ | ⟨h5, h7⟩
    · change -Fin.ofNat 6 (G.deg y₂) + -Fin.ofNat 6 (G.deg x₂) = 0; rw [h5, h7]; decide
    · change -Fin.ofNat 6 (G.deg y₂) + -Fin.ofNat 6 (G.deg x₂) = 0; rw [h7, h5]; decide
  -- Frame of `twin e₁` and `M[0]`:
  have htw_e1 : frame (T.twin e₁) = (eAdd p₁ (unitVec α), α + 3 + k₁) := by
    have hb0 := hArm1.2.2.1 ⟨0, by simp⟩; dsimp only at hb0
    have hΔ1 : (∑ i : Fin ([e₁] : List D).length, unitVec (pathDirs G.toPlaneTri [e₁] hdp1_e1 hreg1_e1 α i)) = unitVec α := by
      change (∑ i : Fin 1, _) = _; rw [Fin.sum_univ_one]; rfl
    change frame (T.twin e₁) = (EisIso.rotAround (eAdd p₁ (∑ i : Fin ([e₁] : List D).length,
      unitVec (pathDirs G.toPlaneTri [e₁] hdp1_e1 hreg1_e1 α i))) (-Fin.ofNat 6 (dartPathEnd T [e₁] hdp1_e1.1 |> G.deg))).applyFrame (stepTwin (frame e₁)) at hb0
    rw [hΔ1] at hb0
    have hend1 : dartPathEnd T [e₁] hdp1_e1.1 = y₁ := he1h
    rw [hend1] at hb0
    apply Prod.ext
    · rw [hb0]; unfold EisIso.applyFrame stepTwin; dsimp only
      exact EisIso.rotAround_apply_self _ _
    · rw [hb0]; unfold EisIso.applyFrame EisIso.rotAround stepTwin; dsimp only
      change k₁ + (α + 3) = α + 3 + k₁; abel
  have hd0_v : T.vert d₀ = x₁ := hM_s
  have hsd0 := hrot_step x₁ hx1_in e₁ d₀ r₁ he1v hd0_v hCut_x1 hr1_pos hr1_lt hrot1
  have hfd0_pos : (frame d₀).1 = eAdd p₁ (rotEis α t₁) := by
    rw [hsd0.1, htw_e1]; unfold stepTwin; dsimp only
    have hrot_u : ∀ (m : Fin 6), unitVec m = rotEis m (unitVec 0) := fun m => by
      have := unitVec_add m 0; rwa [add_zero] at this
    have hu1 : unitVec α = rotEis α (unitVec 0) := hrot_u α
    have hu2 : unitVec (α + 3 + k₁) = eNeg (rotEis α (rotEis k₁ (unitVec 0))) := by
      rw [show α + 3 + k₁ = (α + k₁) + 3 by abel, sunit_add3, hrot_u (α + k₁), rotEis_add]
    rw [hu1, hu2]; dsimp only [t₁]; rw [srot_eSub]
    generalize p₁ = pp; generalize rotEis α (unitVec 0) = uu
    generalize rotEis α (rotEis k₁ (unitVec 0)) = vv
    rcases pp with ⟨px, py⟩; rcases uu with ⟨ux, uy⟩; rcases vv with ⟨vx, vy⟩
    ext <;> simp [eAdd, eSub, eNeg] <;> ring
  have hfd0_dir : (frame d₀).2 = α + k₁ + θ_M := by
    rw [hsd0.2, htw_e1]; unfold stepTwin; dsimp only [θ_M]
    rw [show α + 3 + k₁ + 3 - Fin.ofNat 6 r₁ = α + k₁ + -Fin.ofNat 6 r₁ + (3 + 3) by abel,
        show (3 + 3 : Fin 6) = 0 by decide, add_zero]
  -- Forward step along `M`:
  have hstep_fwd : ∀ i : Fin (M.length - 1),
      (frame (M[i.val + 1]'(by omega))).1 = eAdd (frame (M[i.val]'(by omega))).1 (unitVec (frame (M[i.val]'(by omega))).2) ∧
      (frame (M[i.val + 1]'(by omega))).2 = (frame (M[i.val]'(by omega))).2 + 3 +
        regRotIdx G.toPlaneTri (M[i.val]'(by omega)) (M[i.val + 1]'(by omega)) (hM.2 i) (hM_reg i) := by
    intro i
    set a := M[i.val]'(by omega); set b := M[i.val + 1]'(by omega)
    set kk := regRotIdx G.toPlaneTri a b (hM.2 i) (hM_reg i)
    have hk_spec : T.rotV^[kk.val] (T.twin a) = b := regRotIdx_spec G.toPlaneTri a b (hM.2 i) (hM_reg i)
    have hdeg6 : G.deg (T.vert b) = 6 := hM_reg i
    have hdeg_tw6 : G.deg (T.vert (T.twin a)) = 6 := by change G.deg (T.head a) = 6; rw [hM.2 i]; exact hdeg6
    have hpow6 : T.rotVInv^[6] (T.twin a) = T.twin a := by rw [← hdeg_tw6]; exact rotVInv_pow_deg G.toPlaneTri (T.twin a)
    let r_f : ℕ := if kk.val = 0 then 5 else 5 - kk.val
    have hnf_eq : T.nextF a = T.rotVInv (T.twin a) := by unfold DartTri.rotVInv; rw [T.twin_invol]
    have hreach_b : T.rotVInv^[r_f] (T.nextF a) = b := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv r_f (T.twin a)]
      by_cases hk0 : kk.val = 0
      · have : r_f = 5 := ite_eq_left hk0
        rw [this, hpow6]; rw [hk0, Function.iterate_zero, id_eq] at hk_spec; exact hk_spec
      · have : r_f.succ = 6 - kk.val := by dsimp only [r_f]; rw [ite_eq_right hk0]; omega
        rw [this, ← hk_spec]
        have := srot_cancel (T := T) kk.val (T.rotVInv^[6 - kk.val] (T.twin a))
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt kk.isLt), hpow6] at this
        exact this.symm
    have huncut_f : ∀ m < r_f,
        T.rotVInv^[m] (T.nextF a) ∈ DiskD ∧
        T.twin (T.rotVInv^[m] (T.nextF a)) ∈ DiskD ∧
        T.rotVInv^[m] (T.nextF a) ∉ Cut := by
      intro m hm
      have hidx : T.rotVInv^[m] (T.nextF a) = T.rotVInv^[m + 1] (T.twin a) := by
        rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m (T.twin a)]
      have hv : T.vert (T.rotVInv^[m] (T.nextF a)) = T.vert b := by
        rw [hidx, vert_rotVInv_iter]; exact hM.2 i
      have ⟨h1, h2⟩ := hVT_int _ (hM_sub_VT b (List.getElem_mem _)) _ hv
      refine ⟨h1, h2, fun hc => ?_⟩
      rcases hM_int_only i _ hv hc with hta | hb'
      · rw [hidx] at hta
        exact rotVInv_inj_lt G.toPlaneTri (T.twin a) (by omega)
          (by rw [hdeg_tw6]; dsimp only [r_f] at hm; split_ifs at hm <;> omega) hta
      · rw [hidx] at hb'
        have hlt_k : m + 1 < 6 - kk.val := by dsimp only [r_f] at hm; split_ifs at hm <;> omega
        have hsum : T.rotVInv^[6 - kk.val] (T.twin a) = b := by
          rw [← hk_spec]
          have := srot_cancel (T := T) kk.val (T.rotVInv^[6 - kk.val] (T.twin a))
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt kk.isLt), hpow6] at this
          exact this.symm
        change T.rotVInv^[m + 1] (T.twin a) = b at hb'
        rw [← hsum] at hb'
        have hdiff := congrArg (T.rotV^[m + 1]) hb'
        have hsp : T.rotVInv^[6 - kk.val] (T.twin a) =
            T.rotVInv^[m + 1] (T.rotVInv^[6 - kk.val - (m + 1)] (T.twin a)) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]
        rw [hsp, srot_cancel, srot_cancel] at hdiff
        exact rotVInv_inj_lt G.toPlaneTri (T.twin a) (by omega) (by rw [hdeg_tw6]; omega) hdiff.symm
    have hsf := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF a) r_f huncut_f
    rw [hreach_b, hfr_nf a (hVT_int _ (hM_sub_VT a (List.getElem_mem _)) a rfl).1] at hsf
    refine ⟨hsf.1, ?_⟩
    rw [hsf.2]; unfold stepNextF; dsimp only
    have hfin : (2 : Fin 6) - Fin.ofNat 6 r_f = 3 + kk := by
      dsimp only [r_f]; rcases sfin6_eq kk with hk | hk | hk | hk | hk | hk <;> rw [hk] <;> decide
    rw [add_sub_assoc, hfin, ← add_assoc]
  have hM_dir : ∀ i : Fin M.length, (frame (M[i.val]'i.isLt)).2 = α + k₁ + pathDirs G.toPlaneTri M hM hM_reg θ_M i := by
    rintro ⟨n, hn⟩; induction n with
    | zero => exact hfd0_dir
    | succ r ih =>
      rw [(hstep_fwd ⟨r, by omega⟩).2, ih (by omega), pathDirs_succ]; abel
  have hM_pos : ∀ i : Fin M.length,
      (frame (M[i.val]'i.isLt)).1 = eAdd (frame d₀).1
        (∑ j ∈ (Finset.univ : Finset (Fin M.length)).filter (fun j => j.val < i.val),
          unitVec (frame (M[j.val]'j.isLt)).2) := by
    rintro ⟨n, hn⟩; induction n with
    | zero =>
      have : (Finset.univ : Finset (Fin M.length)).filter (fun j => j.val < 0) = ∅ := by ext j; simp
      rw [this, Finset.sum_empty]; exact (eAdd_zero _).symm
    | succ r ih =>
      rw [(hstep_fwd ⟨r, by omega⟩).1, ih (by omega)]
      have hset : (Finset.univ : Finset (Fin M.length)).filter (fun j => j.val < r + 1) =
          insert ⟨r, by omega⟩ ((Finset.univ : Finset (Fin M.length)).filter (fun j => j.val < r)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp), eAdd_assoc]
      exact congrArg (eAdd _) (add_comm _ _)
  have hM_last_pos : (stepTwin (frame dL)).1 = eAdd (eAdd p₁ (rotEis α t₁)) (rotEis (α + k₁) a_M) := by
    have hL_idx : dL = M[M.length - 1]'(by omega) := List.getLast_eq_getElem hM.1
    rw [hL_idx]; unfold stepTwin; dsimp only
    rw [hM_pos ⟨M.length - 1, by omega⟩, hfd0_pos, eAdd_assoc]
    have hsum_all : eAdd (∑ j ∈ (Finset.univ : Finset (Fin M.length)).filter (fun j => j.val < M.length - 1),
          unitVec (frame (M[j.val]'j.isLt)).2) (unitVec (frame (M[M.length - 1]'(by omega))).2) =
        ∑ j : Fin M.length, unitVec (frame (M[j.val]'j.isLt)).2 := by
      have hset : (Finset.univ : Finset (Fin M.length)) =
          insert ⟨M.length - 1, by omega⟩ ((Finset.univ : Finset (Fin M.length)).filter (fun j => j.val < M.length - 1)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff]
        exact ⟨fun _ => by have := j.isLt; omega, fun _ => trivial⟩
      conv_rhs => rw [hset, Finset.sum_insert (by simp)]
      exact add_comm _ _
    rw [hsum_all]
    congr 1
    have hshf : (∑ j : Fin M.length, unitVec (frame (M[j.val]'j.isLt)).2) =
        ∑ j : Fin M.length, unitVec (pathDirs G.toPlaneTri M hM hM_reg (α + k₁ + θ_M) j) :=
      Finset.sum_congr rfl fun j _ => by
        rw [hM_dir j]
        have hpd := pathDirs_shift G.toPlaneTri M hM hM_reg (α + k₁) θ_M j
        change unitVec (α + k₁ + pathDirs G.toPlaneTri M hM hM_reg θ_M j) = _
        rw [hpd]
    rw [hshf, sum_unitVec_pathDirs_shift]
  have hM_last_dir : (frame dL).2 = α + k₁ + θ_end := by
    dsimp only [dL]; rw [List.getLast_eq_getElem hM.1]; exact hM_dir ⟨M.length - 1, by omega⟩
  -- Frame of `e₂`, `twin e₂`, and `twin dL`:
  have hs_e2 := hrot_step x₂ hx2_in (T.twin dL) e₂ r₂ hM_e he2v
    (fun x hx hvx => hCut_x2 x hx hvx) hr2_pos hr2_lt hrot2
  have hfe2_pos : (frame e₂).1 = eAdd (eAdd p₁ (rotEis α t₁)) (rotEis (α + k₁) a_M) := by
    rw [hs_e2.1, T.twin_invol, hM_last_pos]
  have hfe2_dir : (frame e₂).2 = α + k₁ + θ₂ := by
    rw [hs_e2.2, T.twin_invol]; unfold stepTwin; dsimp only [θ₂]; rw [hM_last_dir]; abel
  set T₂ := rotEis (α + k₁) t₂
  have htw_e2 : frame (T.twin e₂) = (eAdd (frame e₂).1 (unitVec (frame e₂).2), (frame e₂).2 + 3 + k₂) := by
    have hb0 := hArm2.2.2.1 ⟨0, by simp⟩; dsimp only at hb0
    have hΔ2 : (∑ i : Fin ([e₂] : List D).length, unitVec (pathDirs G.toPlaneTri [e₂] he2_dp hreg2_e2 (frame e₂).2 i)) = unitVec (frame e₂).2 := by
      change (∑ i : Fin 1, _) = _; rw [Fin.sum_univ_one]; rfl
    change frame (T.twin e₂) = (EisIso.rotAround (eAdd (frame e₂).1 (∑ i : Fin ([e₂] : List D).length,
      unitVec (pathDirs G.toPlaneTri [e₂] he2_dp hreg2_e2 (frame e₂).2 i))) (-Fin.ofNat 6 (dartPathEnd T [e₂] he2_dp.1 |> G.deg))).applyFrame (stepTwin (frame e₂)) at hb0
    rw [hΔ2] at hb0
    have hend2 : dartPathEnd T [e₂] he2_dp.1 = y₂ := he2h
    rw [hend2] at hb0
    apply Prod.ext
    · rw [hb0]; unfold EisIso.applyFrame stepTwin; dsimp only; exact EisIso.rotAround_apply_self _ _
    · rw [hb0]; unfold EisIso.applyFrame EisIso.rotAround stepTwin; dsimp only
      change k₂ + ((frame e₂).2 + 3) = (frame e₂).2 + 3 + k₂; abel
  have hrot2_back : T.rotVInv^[G.deg x₂ - r₂] e₂ = T.twin dL := by
    rw [← hrot2, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hr2_lt)]
    have hv : T.vert (T.twin dL) = x₂ := hM_e
    rw [← hv]; exact rotVInv_pow_deg G.toPlaneTri (T.twin dL)
  have hs_e2_bwd := hrot_step x₂ hx2_in e₂ (T.twin dL) (G.deg x₂ - r₂) he2v hM_e
    (fun x hx hvx => (hCut_x2 x hx hvx).symm) (by omega) (by omega) hrot2_back
  have hbase_tw : (frame (T.twin dL)).1 = eAdd (stepTwin (frame dL)).1 T₂ ∧
      (frame (T.twin dL)).2 = (stepTwin (frame dL)).2 := by
    refine ⟨?_, ?_⟩
    · rw [hs_e2_bwd.1, htw_e2]
      change eAdd (eAdd (frame e₂).1 (unitVec (frame e₂).2)) (unitVec ((frame e₂).2 + 3 + k₂)) =
        eAdd (stepTwin (frame dL)).1 T₂
      have hu1 : unitVec (frame e₂).2 = rotEis (α + k₁) (unitVec θ₂) := by
        rw [hfe2_dir, unitVec_add]
      have hu2 : unitVec ((frame e₂).2 + 3 + k₂) = eNeg (rotEis (α + k₁) (rotEis k₂ (unitVec θ₂))) := by
        rw [hfe2_dir, show α + k₁ + θ₂ + 3 + k₂ = (α + k₁) + (k₂ + θ₂) + 3 by abel, sunit_add3]
        apply congrArg eNeg
        rw [← unitVec_add (α + k₁) (k₂ + θ₂), ← unitVec_add k₂ θ₂]
      have hpos_eq : (frame e₂).1 = (stepTwin (frame dL)).1 := by
        rw [hfe2_pos, ← hM_last_pos]
      rw [hpos_eq, hu1, hu2]; dsimp only [T₂, t₂]; rw [srot_eSub]
      generalize (stepTwin (frame dL)).1 = pp
      generalize rotEis (α + k₁) (unitVec θ₂) = uu
      generalize rotEis (α + k₁) (rotEis k₂ (unitVec θ₂)) = vv
      rcases pp with ⟨px, py⟩; rcases uu with ⟨ux, uy⟩; rcases vv with ⟨vx, vy⟩
      ext <;> simp [eAdd, eSub, eNeg] <;> ring
    · rw [hs_e2_bwd.2, htw_e2]; unfold stepTwin; dsimp only
      rw [hfe2_dir, hM_last_dir]
      have hnat : Fin.ofNat 6 (G.deg x₂ - r₂) = Fin.ofNat 6 (G.deg x₂) - Fin.ofNat 6 r₂ := by
        ext; simp only [Fin.val_ofNat, Fin.val_sub]; omega
      rw [hnat]
      dsimp only [θ₂]
      calc α + k₁ + (θ_end + 3 - Fin.ofNat 6 r₂) + 3 + k₂ + 3 - (Fin.ofNat 6 (G.deg x₂) - Fin.ofNat 6 r₂)
          = α + k₁ + θ_end + 3 + (k₂ + -Fin.ofNat 6 (G.deg x₂)) + (3 + 3) := by abel
        _ = α + k₁ + θ_end + 3 := by rw [hk2_sum, add_zero, show (3 + 3 : Fin 6) = 0 by decide, add_zero]
  -- Propagate pure translation `T₂` backwards along `M`:
  have hbank_all : ∀ k : ℕ, (hk : k < M.length) →
      (frame (T.twin (M[M.length - 1 - k]'(by omega)))).1 = eAdd (stepTwin (frame (M[M.length - 1 - k]'(by omega)))).1 T₂ ∧
      (frame (T.twin (M[M.length - 1 - k]'(by omega)))).2 = (stepTwin (frame (M[M.length - 1 - k]'(by omega)))).2 := by
    intro k; induction k with
    | zero =>
      intro _; have : M[M.length - 1 - 0]'(by omega) = dL := by dsimp only [dL]; rw [List.getLast_eq_getElem]; congr 1
      rw [this]; exact hbase_tw
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set i : ℕ := M.length - 1 - (k + 1)
      have hi : i + 1 < M.length := by omega
      have heq_n : M.length - 1 - k = i + 1 := by omega
      have ih1 : (frame (T.twin (M[i + 1]'hi))).1 = eAdd (stepTwin (frame (M[i + 1]'hi))).1 T₂ := by simpa [heq_n] using ih'.1
      have ih2 : (frame (T.twin (M[i + 1]'hi))).2 = (stepTwin (frame (M[i + 1]'hi))).2 := by simpa [heq_n] using ih'.2
      set a := M[i]'(by omega); set b := M[i + 1]'hi
      have hjoin : T.head a = T.vert b := hM.2 ⟨i, by omega⟩
      have hdeg6 : G.deg (T.vert b) = 6 := hM_reg ⟨i, by omega⟩
      have hdeg_tw6 : G.deg (T.vert (T.twin a)) = 6 := by change G.deg (T.head a) = 6; rwa [hjoin]
      set kk := regRotIdx G.toPlaneTri a b hjoin hdeg6
      have hk_spec : T.rotV^[kk.val] (T.twin a) = b := regRotIdx_spec G.toPlaneTri a b hjoin hdeg6
      have hstep_i := hstep_fwd ⟨i, by omega⟩
      have hnf_eq : T.nextF (T.twin b) = T.rotVInv b := rfl
      by_cases hk0 : kk.val = 0
      · rw [hk0, Function.iterate_zero, id_eq] at hk_spec
        have hreach : T.rotVInv^[5] (T.nextF (T.twin b)) = T.twin a := by
          rw [hnf_eq, ← hk_spec, ← Function.iterate_succ_apply T.rotVInv 5 (T.twin a)]
          change T.rotVInv^[6] (T.twin a) = T.twin a; rw [← hdeg_tw6]; exact rotVInv_pow_deg G.toPlaneTri (T.twin a)
        have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin b)) 5 (fun m hm => by
          have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin b))) = T.vert b := by
            rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]
          have ⟨h1, h2⟩ := hVT_int _ (hM_sub_VT b (List.getElem_mem _)) _ hv
          refine ⟨h1, h2, fun hc => ?_⟩
          have hidx : T.rotVInv^[m] (T.nextF (T.twin b)) = T.rotVInv^[m + 1] (T.twin a) := by
            rw [hnf_eq, ← hk_spec, ← Function.iterate_succ_apply T.rotVInv m (T.twin a)]
          rcases hM_int_only ⟨i, by omega⟩ _ hv hc with hta | hb'
          · rw [hidx] at hta; exact rotVInv_inj_lt G.toPlaneTri (T.twin a) (by omega) (by rw [hdeg_tw6]; omega) hta
          · change _ = b at hb'; rw [hidx, ← hk_spec] at hb'
            exact rotVInv_inj_lt G.toPlaneTri (T.twin a) (by omega) (by rw [hdeg_tw6]; omega) hb')
        rw [hreach, hfr_nf (T.twin b) (hVT_int _ (hM_sub_VT b (List.getElem_mem _)) _ rfl).2] at hst
        have hpos_b : (stepNextF (stepTwin (frame b))).1 = (frame b).1 := by
          unfold stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
        refine ⟨?_, ?_⟩
        · rw [hst.1]; unfold stepNextF; dsimp only; rw [ih1, ih2]
          rw [seAdd_step_assoc]
          exact congrArg (fun x => eAdd x T₂) (hpos_b.trans hstep_i.1)
        · rw [hst.2]; unfold stepNextF; dsimp only; rw [ih2]; unfold stepTwin; dsimp only; rw [hstep_i.2]
          have hk0' : kk = 0 := Fin.ext hk0
          have hstep_d : (frame b).2 = (frame a).2 + 3 := by
            have h := hstep_i.2; rw [show regRotIdx G.toPlaneTri a b hjoin hdeg6 = kk from rfl, hk0', add_zero] at h; exact h
          rw [← hstep_i.2, hstep_d]
          change ((frame a).2 + 3 + 3 + 2) - Fin.ofNat 6 5 = (frame a).2 + 3
          generalize (frame a).2 = d; rcases sfin6_eq d with hd | hd | hd | hd | hd | hd <;> rw [hd] <;> decide
      · have hreach : T.rotVInv^[kk.val - 1] (T.nextF (T.twin b)) = T.twin a := by
          rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (kk.val - 1) b,
              show (kk.val - 1).succ = kk.val by omega, ← hk_spec]
          have hc : ∀ n : ℕ, ∀ x : D, T.rotVInv^[n] (T.rotV^[n] x) = x := fun n => by
            induction n with | zero => intro _; rfl | succ m ihm =>
              intro x; rw [Function.iterate_succ_apply' T.rotV, Function.iterate_succ_apply T.rotVInv, T.rotVInv_rotV, ihm]
          exact hc kk.val (T.twin a)
        have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin b)) (kk.val - 1) (fun m hm => by
          have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin b))) = T.vert b := by
            rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]
          have ⟨h1, h2⟩ := hVT_int _ (hM_sub_VT b (List.getElem_mem _)) _ hv
          refine ⟨h1, h2, fun hc => ?_⟩
          have hidx : T.rotVInv^[m] (T.nextF (T.twin b)) = T.rotVInv^[m + 1] b := by
            rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m b]
          rcases hM_int_only ⟨i, by omega⟩ _ hv hc with hta | hb'
          · change _ = T.twin a at hta
            rw [hidx, ← hreach, hnf_eq, ← Function.iterate_succ_apply T.rotVInv (kk.val - 1) b,
                show (kk.val - 1).succ = kk.val by omega] at hta
            have h1' := congrArg (T.rotV^[m + 1]) hta
            have hsp : T.rotVInv^[kk.val] b = T.rotVInv^[m + 1] (T.rotVInv^[kk.val - (m + 1)] b) := by
              rw [← Function.iterate_add_apply]; congr 1; omega
            rw [hsp, srot_cancel, srot_cancel] at h1'
            exact rotVInv_inj_lt G.toPlaneTri b (by omega) (by rw [hdeg6]; omega) h1'.symm
          · rw [hidx] at hb'; exact rotVInv_inj_lt G.toPlaneTri b (by omega) (by rw [hdeg6]; omega) hb')
        rw [hreach, hfr_nf (T.twin b) (hVT_int _ (hM_sub_VT b (List.getElem_mem _)) _ rfl).2] at hst
        have hpos_b : (stepNextF (stepTwin (frame b))).1 = (frame b).1 := by
          unfold stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
        refine ⟨?_, ?_⟩
        · rw [hst.1]; unfold stepNextF; dsimp only; rw [ih1, ih2]
          rw [seAdd_step_assoc]
          exact congrArg (fun x => eAdd x T₂) (hpos_b.trans hstep_i.1)
        · rw [hst.2]; unfold stepNextF; dsimp only; rw [ih2]; unfold stepTwin; dsimp only; rw [hstep_i.2]
          have hfin : kk + 3 + 2 - Fin.ofNat 6 (kk.val - 1) = 0 := by
            rcases sfin6_eq kk with hk | hk | hk | hk | hk | hk
            · exact absurd (congrArg Fin.val hk) hk0
            all_goals (rw [hk]; decide)
          calc (frame a).2 + 3 + kk + 3 + 2 - Fin.ofNat 6 (kk.val - 1)
              = (frame a).2 + 3 + (kk + 3 + 2 - Fin.ofNat 6 (kk.val - 1)) := by abel
            _ = (frame a).2 + 3 := by rw [hfin, add_zero]
  have htw_M : ∀ i : Fin M.length,
      (frame (T.twin (M[i.val]'i.isLt))).1 = eAdd (stepTwin (frame (M[i.val]'i.isLt))).1 T₂ ∧
      (frame (T.twin (M[i.val]'i.isLt))).2 = (stepTwin (frame (M[i.val]'i.isLt))).2 := fun i => by
    have h := hbank_all (M.length - 1 - i.val) (by omega)
    have hidx : M.length - 1 - (M.length - 1 - i.val) = i.val := by omega
    simpa [hidx] using h
  -- Closure at `x₁`: `t₁ + rotEis k₁ t₂ = (0, 0)`!
  have hrot1_back : T.rotVInv^[G.deg x₁ - r₁] d₀ = e₁ := by
    rw [← hrot1, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hr1_lt), ← he1v]
    exact rotVInv_pow_deg G.toPlaneTri e₁
  have hsd0_bwd := hrot_step x₁ hx1_in d₀ e₁ (G.deg x₁ - r₁) hd0_v he1v
    (fun x hx hvx => (hCut_x1 x hx hvx).symm) (by omega) (by omega) hrot1_back
  have hsum_rot : eAdd (rotEis α t₁) T₂ = (0, 0) := by
    have h1 := hsd0_bwd.1
    have ht0 := (htw_M ⟨0, hMpos⟩).1
    have ht0_dir := (htw_M ⟨0, hMpos⟩).2
    dsimp only at ht0 ht0_dir
    have hd0_eq : M[0]'hMpos = d₀ := rfl
    rw [hd0_eq] at ht0 ht0_dir
    have h1' : p₁ = eAdd (eAdd p₁ (rotEis α t₁)) T₂ := by
      have hst_eq : (stepTwin (frame (T.twin d₀))).1 = eAdd (frame d₀).1 T₂ := by
        unfold stepTwin; dsimp only; rw [ht0, ht0_dir]
        unfold stepTwin; dsimp only
        have hstep_cancel : ∀ (p q u v : Eis), eAdd u v = (0, 0) →
            eAdd (eAdd (eAdd p u) q) v = eAdd p q := fun ⟨px, py⟩ ⟨qx, qy⟩ ⟨ux, uy⟩ ⟨vx, vy⟩ huv => by
          simp only [eAdd, Prod.mk.injEq] at huv ⊢; omega
        exact hstep_cancel _ _ _ _ (unitVec_opp _)
      change p₁ = _ at h1
      conv_lhs => rw [h1, hst_eq, hfd0_pos]
    exact seAdd_cancel_zero p₁ (rotEis α t₁) T₂ h1'
  have hsum_t : eAdd t₁ (rotEis k₁ t₂) = (0, 0) := by
    have h1 : rotEis α (eAdd t₁ (rotEis k₁ t₂)) = (0, 0) := by
      rw [rotEis_eAdd, rotEis_add]; exact hsum_rot
    have h2 := congrArg (rotEis (-α)) h1
    rw [rotEis_add, neg_add_cancel, rotEis_zero] at h2
    rw [h2]; generalize α = α0; rcases sfin6_eq α0 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- Shoelace evaluation: split `Cut` into `{e₁, twin e₁}`, `{e₂, twin e₂}`, and `M` + `M.map twin`!
  have hQ_nod_d : Q.Nodup := List.Nodup.of_map T.vert hQ_nod
  have hd_disj : Disjoint Q.toFinset (Q.toFinset.image T.twin) := Finset.disjoint_left.mpr fun d h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
    exact hQ_ne_tw x (List.mem_toFinset.mp hx) (List.mem_toFinset.mp h1)
  have himg : Q.toFinset.image T.twin = (Q.map T.twin).toFinset := by ext x; simp
  rw [Finset.sum_union hd_disj, List.sum_toFinset _ hQ_nod_d, himg,
      List.sum_toFinset _ (hQ_nod_d.map fun a b h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)] at hsh
  have hQ_split : (Q.map (fun d => dartShoelace (frame d))).sum + ((Q.map T.twin).map (fun d => dartShoelace (frame d))).sum =
      (dartShoelace (frame e₁) + dartShoelace (frame (T.twin e₁))) +
      (dartShoelace (frame e₂) + dartShoelace (frame (T.twin e₂))) +
      ((M.map (fun d => dartShoelace (frame d))).sum + ((M.map T.twin).map (fun d => dartShoelace (frame d))).sum) := by
    dsimp only [Q]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, T.twin_invol]
    ring
  rw [hQ_split] at hsh
  have hsh_e1 : dartShoelace (frame e₁) + dartShoelace (frame (T.twin e₁)) =
      eCross p₁ (rotEis α t₁) - eCross (unitVec 0) (rotEis k₁ (unitVec 0)) := by
    unfold dartShoelace; rw [htw_e1, scr_add, scr_add]
    have hrot_u : ∀ (m : Fin 6), unitVec m = rotEis m (unitVec 0) := fun m => by
      have := unitVec_add m 0; rwa [add_zero] at this
    have h1 : unitVec α = rotEis α (unitVec 0) := hrot_u α
    have h2 : unitVec (α + 3 + k₁) = eNeg (rotEis α (rotEis k₁ (unitVec 0))) := by
      rw [show α + 3 + k₁ = (α + k₁) + 3 by abel, sunit_add3, hrot_u (α + k₁), rotEis_add]
    rw [h1, h2]; dsimp only [t₁]; rw [srot_eSub]
    have hcr : eCross (rotEis α (unitVec 0)) (rotEis α (rotEis k₁ (unitVec 0))) =
        eCross (unitVec 0) (rotEis k₁ (unitVec 0)) := eCross_rotEis _ _ _
    rw [shneg_cr, hcr]
  have hsh_e2 : dartShoelace (frame e₂) + dartShoelace (frame (T.twin e₂)) =
      eCross (frame e₂).1 T₂ - eCross (unitVec θ₂) (rotEis k₂ (unitVec θ₂)) := by
    unfold dartShoelace; rw [htw_e2, scr_add, scr_add]
    have h1 : unitVec (frame e₂).2 = rotEis (α + k₁) (unitVec θ₂) := by rw [hfe2_dir, unitVec_add]
    have h2 : unitVec ((frame e₂).2 + 3 + k₂) = eNeg (rotEis (α + k₁) (rotEis k₂ (unitVec θ₂))) := by
      rw [hfe2_dir, show α + k₁ + θ₂ + 3 + k₂ = (α + k₁) + (k₂ + θ₂) + 3 by abel, sunit_add3]
      apply congrArg eNeg
      rw [← unitVec_add (α + k₁) (k₂ + θ₂), ← unitVec_add k₂ θ₂]
    rw [h1, h2]; dsimp only [T₂, t₂]; rw [srot_eSub]
    have hcr : eCross (rotEis (α + k₁) (unitVec θ₂)) (rotEis (α + k₁) (rotEis k₂ (unitVec θ₂))) =
        eCross (unitVec θ₂) (rotEis k₂ (unitVec θ₂)) := eCross_rotEis _ _ _
    rw [shneg_cr, hcr]
  have hsh_M : (M.map (fun d => dartShoelace (frame d))).sum + ((M.map T.twin).map (fun d => dartShoelace (frame d))).sum =
      eCross a_M t₂ := by
    have hzip : ∀ L : List D, (L.map (fun d => dartShoelace (frame d))).sum +
        ((L.map T.twin).map (fun d => dartShoelace (frame d))).sum =
        ∑ i : Fin L.length, (dartShoelace (frame (L[i.val]'i.isLt)) + dartShoelace (frame (T.twin (L[i.val]'i.isLt)))) := by
      intro L
      have h1 : (L.map (fun d => dartShoelace (frame d))).sum = ∑ i : Fin L.length, dartShoelace (frame (L[i.val]'i.isLt)) := by
        rw [← Fin.sum_univ_getElem (l := L.map (fun d => dartShoelace (frame d)))]
        refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ (fun i => by simp)
      have h2 : ((L.map T.twin).map (fun d => dartShoelace (frame d))).sum =
          ∑ i : Fin L.length, dartShoelace (frame (T.twin (L[i.val]'i.isLt))) := by
        rw [← Fin.sum_univ_getElem (l := (L.map T.twin).map (fun d => dartShoelace (frame d)))]
        refine Fintype.sum_equiv (finCongr (by simp)) _ _ (fun i => by simp)
      rw [h1, h2, ← Finset.sum_add_distrib]
    rw [hzip M]
    have hterm : ∀ i : Fin M.length,
        dartShoelace (frame (M[i.val]'i.isLt)) + dartShoelace (frame (T.twin (M[i.val]'i.isLt))) =
        eCross (unitVec (frame (M[i.val]'i.isLt)).2) T₂ := by
      intro i
      have ht := htw_M i
      unfold dartShoelace
      rw [ht.1, ht.2, scr_add, scr_add]
      unfold stepTwin; dsimp only
      rw [sunit_add3]
      generalize (frame (M[i.val]'i.isLt)).1 = pp
      generalize unitVec (frame (M[i.val]'i.isLt)).2 = uu
      generalize T₂ = tt
      rcases pp with ⟨px, py⟩; rcases uu with ⟨ux, uy⟩; rcases tt with ⟨tx, ty⟩
      simp [eAdd, eNeg, eCross]; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ssum_eCross_right]
    have hshf : (∑ i : Fin M.length, unitVec (frame (M[i.val]'i.isLt)).2) = rotEis (α + k₁) a_M := by
      have h1 : (∑ i : Fin M.length, unitVec (frame (M[i.val]'i.isLt)).2) =
          ∑ i : Fin M.length, unitVec (pathDirs G.toPlaneTri M hM hM_reg (α + k₁ + θ_M) i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [hM_dir i]
          have hpd := pathDirs_shift G.toPlaneTri M hM hM_reg (α + k₁) θ_M i
          change unitVec (α + k₁ + pathDirs G.toPlaneTri M hM hM_reg θ_M i) = _
          rw [hpd]
      rw [h1, sum_unitVec_pathDirs_shift]
    rw [hshf]; dsimp only [T₂]; exact eCross_rotEis _ _ _
  have hcross_cancel : eCross p₁ (rotEis α t₁) + eCross (frame e₂).1 T₂ = eCross a_M t₂ := by
    rw [hfe2_pos]
    have h4 : eCross (rotEis (α + k₁) a_M) T₂ = eCross a_M t₂ := by
      dsimp only [T₂]; exact eCross_rotEis _ _ _
    generalize p₁ = pp; generalize rotEis α t₁ = tt1 at hsum_rot ⊢
    generalize rotEis (α + k₁) a_M = mm at h4 ⊢; generalize T₂ = tt2 at hsum_rot h4 ⊢
    rcases pp with ⟨px, py⟩; rcases tt1 with ⟨ax, ay⟩; rcases mm with ⟨mx, my⟩; rcases tt2 with ⟨bx, by'⟩
    have hx := congrArg Prod.fst hsum_rot; have hy := congrArg Prod.snd hsum_rot
    simp only [eAdd] at hx hy
    have hbx : bx = -ax := by omega
    have hby : by' = -ay := by omega
    simp only [eAdd, eCross, hbx, hby] at h4 ⊢; linarith
  rw [hsh_e1, hsh_e2, hsh_M] at hsh
  refine ⟨hsum_t, ?_⟩
  linarith

/-! ### Part 3: Adjacent darts at a vertex imply neighbor adjacency -/

lemma adj_of_rotVInv_step (G : PlaneTri D V) {x : V} {d₁ d₂ : D}
    (hv1 : G.T.vert d₁ = x) (hr : G.T.rotVInv d₁ = d₂) :
    G.adj (G.T.head d₁) (G.T.head d₂) := by
  have hd2 : G.T.nextF (G.T.twin d₁) = d₂ := hr
  refine G.adj_symm ⟨G.T.nextF d₂, ?_, ?_⟩
  · exact G.T.vert_nextF d₂
  · unfold DartTri.head
    rw [← G.T.vert_nextF (G.T.nextF d₂), ← hd2, G.T.nextF_cube]

lemma adj_of_rotVInv_gap_one_or_last (G : PlaneTri D V) {x : V} {d₁ d₂ : D} {r : ℕ}
    (hv1 : G.T.vert d₁ = x) (hv2 : G.T.vert d₂ = x)
    (hr_eq : G.T.rotVInv^[r] d₁ = d₂)
    (h1 : r = 1 ∨ r = G.deg x - 1) :
    G.adj (G.T.head d₁) (G.T.head d₂) := by
  rcases h1 with rfl | rfl
  · exact adj_of_rotVInv_step G hv1 hr_eq
  · have hstep : G.T.rotVInv d₂ = d₁ := by
      rw [← hr_eq, ← Function.iterate_succ_apply' G.T.rotVInv (G.deg x - 1) d₁]
      have hpos := G.deg_pos x
      rw [show (G.deg x - 1).succ = G.deg (G.T.vert d₁) by rw [hv1]; omega]
      exact rotVInv_pow_deg G d₁
    exact G.adj_symm (adj_of_rotVInv_step G hv2 hstep)

/-! ### Part 4: Cone sum helpers for `shortest_reg_path_two_dirs` -/

private lemma sum_two_dirs_coords {L : ℕ} (k₀ k₁ : Fin 6) (d : Fin L → Fin 6)
    (hd : ∀ i : Fin L, d i = k₀ ∨ d i = k₁) (hne : k₀ ≠ k₁) (hL : 0 < L) (hd0 : d ⟨0, hL⟩ = k₀) :
    ∃ p q : ℕ, 1 ≤ p ∧ p + q = L ∧
      (∑ i : Fin L, unitVec (d i)) = ((p : ℤ) • unitVec k₀) + ((q : ℤ) • unitVec k₁) ∧
      (d ⟨L - 1, by omega⟩ = k₀ ∨ (1 ≤ q ∧ d ⟨L - 1, by omega⟩ = k₁)) := by
  let S0 := (Finset.univ : Finset (Fin L)).filter (fun i => d i = k₀)
  let S1 := (Finset.univ : Finset (Fin L)).filter (fun i => d i ≠ k₀)
  have hsplit : S0.card + S1.card = L := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L))) (p := fun i => d i = k₀)
    simpa [S0, S1] using h
  have hp1 : 1 ≤ S0.card := Finset.card_pos.mpr ⟨⟨0, hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩⟩
  have hsum : ∑ i : Fin L, unitVec (d i) = ((S0.card : ℤ) • unitVec k₀) + ((S1.card : ℤ) • unitVec k₁) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i = k₀)]
    have h0 : ∑ i ∈ S0, unitVec (d i) = (S0.card : ℤ) • unitVec k₀ := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const]
      ext <;> simp [nsmul_eq_mul]
    have h1 : ∑ i ∈ S1, unitVec (d i) = (S1.card : ℤ) • unitVec k₁ := by
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [(hd i).resolve_left (Finset.mem_filter.mp hi).2]), Finset.sum_const]
      ext <;> simp [nsmul_eq_mul]
    exact congrArg₂ (· + ·) h0 h1
  refine ⟨S0.card, S1.card, hp1, hsplit, hsum, ?_⟩
  rcases hd ⟨L - 1, by omega⟩ with h | h
  · exact Or.inl h
  · right
    refine ⟨Finset.card_pos.mpr ⟨⟨L - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; exact hne.symm⟩⟩, h⟩

private lemma two_dirs_fst_eq_zero {θ_M : Fin 6} {L : ℕ} (hL : 0 < L) (d : Fin L → Fin 6)
    (hd0 : d ⟨0, hL⟩ = θ_M)
    (hcone : (∀ i : Fin L, d i = θ_M ∨ d i = θ_M + 1) ∨ (∀ i : Fin L, d i = θ_M ∨ d i = θ_M - 1))
    (hx0 : (∑ i : Fin L, unitVec (d i)).1 = 0) :
    (θ_M = 1 ∨ θ_M = 4) ∧ (∀ i : Fin L, d i = θ_M) := by
  have hcheck : ∀ (k₁ : Fin 6), (k₁ = θ_M + 1 ∨ k₁ = θ_M - 1) →
      (∀ i : Fin L, d i = θ_M ∨ d i = k₁) →
      (θ_M = 1 ∨ θ_M = 4) ∧ (∀ i : Fin L, d i = θ_M) := by
    intro k₁ hk1 hall
    have hne : θ_M ≠ k₁ := by
      rcases sfin6_eq θ_M with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hk1 with rfl | rfl <;> decide
    obtain ⟨p, q, hp1, _, hsum, _⟩ := sum_two_dirs_coords θ_M k₁ d hall hne hL hd0
    have hxf : (p : ℤ) * (unitVec θ_M).1 + (q : ℤ) * (unitVec k₁).1 = 0 := by
      have := congrArg Prod.fst hsum; rw [hx0] at this; simpa [eAdd] using this.symm
    have hpair : (θ_M = 1 ∨ θ_M = 4) ∧ q = 0 := by
      rcases sfin6_eq θ_M with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hk1 with rfl | rfl <;>
        norm_num [unitVec, rotEis] at hxf <;> omega
    refine ⟨hpair.1, fun i => ?_⟩
    by_contra hne_i
    have hi1 : d i = k₁ := (hall i).resolve_left hne_i
    have hpos_q : 0 < q := by
      -- Contradict `q = 0` via the sum formula:
      let S1 := (Finset.univ : Finset (Fin L)).filter (fun j => d j ≠ θ_M)
      have hcard_pos : 0 < S1.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩⟩
      -- Redo with direct filter sum:
      have hsum_x : (∑ j : Fin L, unitVec (d j)).1 =
          (((Finset.univ : Finset (Fin L)).filter (fun j => d j = θ_M)).card : ℤ) * (unitVec θ_M).1 +
          (S1.card : ℤ) * (unitVec k₁).1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => d j = θ_M)]
        have h0 : ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => d j = θ_M), unitVec (d j) =
            (((Finset.univ : Finset (Fin L)).filter (fun j => d j = θ_M)).card : ℤ) • unitVec θ_M := by
          rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const]
          ext <;> simp [nsmul_eq_mul]
        have h1 : ∑ j ∈ S1, unitVec (d j) = (S1.card : ℤ) • unitVec k₁ := by
          rw [Finset.sum_congr rfl (fun j hj => by rw [(hall j).resolve_left (Finset.mem_filter.mp hj).2]), Finset.sum_const]
          ext <;> simp [nsmul_eq_mul]
        rw [h0, h1]; rfl
      rw [hx0] at hsum_x
      have hθ14 := hpair.1
      have hux : (unitVec θ_M).1 = 0 := by rcases hθ14 with rfl | rfl <;> rfl
      have hk1x : (unitVec k₁).1 ≠ 0 := by
        rcases hθ14 with rfl | rfl <;> rcases hk1 with rfl | rfl <;> decide
      rw [hux, mul_zero, zero_add] at hsum_x
      have hsc0 : (S1.card : ℤ) = 0 := (mul_eq_zero.mp hsum_x.symm).resolve_right hk1x
      omega
    exact absurd hpair.2 (by omega)
  rcases hcone with h | h
  · exact hcheck (θ_M + 1) (Or.inl rfl) h
  · exact hcheck (θ_M - 1) (Or.inr rfl) h

/-! ### Part 5: Excluding shorter `(7, 5)` and `(5, 5)` cross-paths -/

private lemma alg_dipole_77 (θ₂ : Fin 6)
    (h1 : eAdd (eSub (unitVec 0) (rotEis 1 (unitVec 0)))
      (rotEis 1 (eSub (unitVec θ₂) (rotEis 1 (unitVec θ₂)))) = (0, 0)) :
    θ₂ = 2 := by
  revert h1; rcases sfin6_eq θ₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma alg_dipole_75 (θ₂ : Fin 6)
    (h1 : eAdd (eSub (unitVec 0) (rotEis 1 (unitVec 0)))
      (rotEis 1 (eSub (unitVec θ₂) (rotEis 5 (unitVec θ₂)))) = (0, 0)) :
    θ₂ = 0 := by
  revert h1; rcases sfin6_eq θ₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma alg_dipole_55 (θ₂ : Fin 6)
    (h1 : eAdd (eSub (unitVec 0) (rotEis 5 (unitVec 0)))
      (rotEis 5 (eSub (unitVec θ₂) (rotEis 5 (unitVec θ₂)))) = (0, 0)) :
    θ₂ = 4 := by
  revert h1; rcases sfin6_eq θ₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Helper: rule out a shorter path from `u₁` (deg 7) to `v₂` (deg 5) avoiding `{v₁, u₂}`. -/
private lemma no_shorter_75_path (G : HomotopyDiskPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (e₁ e₂ : D) (he1v : G.T.vert e₁ = u₁) (he1h : G.T.head e₁ = v₁)
    (he2v : G.T.vert e₂ = u₂) (he2h : G.T.head e₂ = v₂)
    (M : List D) (hM : IsShortestDartPath G.T u₁ v₂ M)
    (hM_avoid : ∀ d ∈ M, G.T.vert d ≠ v₁ ∧ G.T.vert d ≠ u₂)
    (hshorter : ∀ Q : List D, ∀ hQ : DartPath G.T Q,
      dartPathStart G.T Q hQ.1 = u₁ → dartPathEnd G.T Q hQ.1 = u₂ → M.length < Q.length) :
    False := by
  set T := G.T
  have hMpos : 0 < M.length := List.length_pos_of_ne_nil hM.1.1
  obtain ⟨hM_nod, hM_no_end⟩ := isShortestDartPath_simple hu1v2 hM
  have hM_reg : ∀ i : Fin (M.length - 1), G.deg (T.vert (M[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne
    rcases honly _ hne with h | h | h | h
    · have hinj := List.nodup_iff_injective_getElem.mp hM_nod
      have := congrArg Fin.val (hinj (a₁ := ⟨i.val + 1, by simp; omega⟩)
        (a₂ := ⟨0, by simp [hMpos]⟩) (by simpa [dartPathStart] using h.trans hM.2.1.symm))
      dsimp only at this; omega
    · exact (hM_avoid _ (List.getElem_mem _)).2 h
    · exact (hM_avoid _ (List.getElem_mem _)).1 h
    · exact hM_no_end _ (List.getElem_mem _) h
  obtain ⟨r₁, hr1_lt, hr1_eq⟩ := rotVInv_trans G.toPlaneTri e₁ (M[0]'hMpos) (he1v.trans hM.2.1.symm)
  rw [he1v] at hr1_lt
  have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h => by
    subst h; simp only [Function.iterate_zero, id_eq] at hr1_eq
    have : T.head (M[0]'hMpos) = v₁ := by rw [← hr1_eq, he1h]
    by_cases h1 : M.length = 1
    · have hend : T.head (M[0]'hMpos) = v₂ := by
        rw [← hM.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
      exact hv12 (this.symm.trans hend)
    · have hjoin := hM.1.2 ⟨0, by omega⟩; dsimp only at hjoin
      exact (hM_avoid _ (List.getElem_mem (by omega : 1 < M.length))).1 (hjoin.symm.trans this)
  obtain ⟨r₂, hr2_lt, hr2_eq⟩ := rotVInv_trans G.toPlaneTri (T.twin (M.getLast hM.1.1)) (T.twin e₂)
    (by change dartPathEnd T M hM.1.1 = T.head e₂; exact hM.2.2.1.trans he2h.symm)
  have hte2_v : T.vert (T.twin e₂) = v₂ := he2h
  have htm_v : T.vert (T.twin (M.getLast hM.1.1)) = v₂ := hM.2.2.1
  rw [htm_v] at hr2_lt
  have hr2_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h => by
    subst h; simp only [Function.iterate_zero, id_eq] at hr2_eq
    have : T.vert (M.getLast hM.1.1) = u₂ := by
      have h1 := congrArg T.head hr2_eq; unfold DartTri.head at h1
      rw [T.twin_invol, T.twin_invol] at h1; exact h1.trans he2v
    exact (hM_avoid _ (List.getLast_mem hM.1.1)).2 this
  have hcont := dipole_path_contour_eq G u₁ v₂ v₁ u₂
    hu1v2 hu1v1 hu12 hv12.symm hu2v2.symm hu2v1.symm
    (Or.inl ⟨hdu1, hdv1⟩) (Or.inr ⟨hdv2, hdu2⟩)
    (fun w hw => by rcases honly w hw with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h))
    e₁ (T.twin e₂) he1v he1h he2h (by unfold DartTri.head; rw [T.twin_invol]; exact he2v)
    M hM.1 hM.2.1 hM.2.2.1 hM_nod hM_no_end hM_reg hM_avoid
    r₁ r₂ hr1_pos (by omega) hr2_pos (by omega) hr1_eq hr2_eq
  dsimp only at hcont
  have hk1 : -Fin.ofNat 6 (G.deg v₁) = 1 := by rw [hdv1]; decide
  have hk2 : -Fin.ofNat 6 (G.deg u₂) = 5 := by rw [hdu2]; decide
  rw [hk1, hk2] at hcont
  set θ_M : Fin 6 := -Fin.ofNat 6 r₁
  set d := pathDirs G.toPlaneTri M hM.1 hM_reg θ_M
  set θ_end : Fin 6 := d ⟨M.length - 1, by omega⟩
  set θ₂ : Fin 6 := θ_end + 3 - Fin.ofNat 6 r₂
  set a_M := ∑ i : Fin M.length, unitVec (d i)
  have hθ2 : θ₂ = 0 := alg_dipole_75 θ₂ hcont.1
  have hsh := hcont.2
  rw [hθ2] at hsh
  have ha_x : a_M.1 = -1 := by
    have hcr1 : eCross (unitVec 0) (rotEis 1 (unitVec 0)) = 1 := by decide
    have hcr2 : eCross (unitVec 0) (rotEis 5 (unitVec 0)) = -1 := by decide
    have ht2 : eSub (unitVec 0) (rotEis 5 (unitVec 0)) = (0, 1) := by decide
    rw [hcr1, hcr2, ht2] at hsh
    rcases a_M with ⟨ax, ay⟩; simp only [eCross] at hsh; omega
  have hr2_range : r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 := by omega
  have hθend_vals : θ_end = 1 ∨ θ_end = 4 → r₂ = 1 ∨ r₂ = 4 := by
    intro h
    rcases h with h | h <;> rcases hr2_range with rfl | rfl | rfl | rfl <;>
      dsimp only [θ₂] at hθ2 <;> rw [h] at hθ2 <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hθ2 (by decide)
  have htwo := shortest_reg_path_two_dirs hu1v2 hM hM_reg θ_M
  have hcone : (∀ i : Fin M.length, d i = θ_M ∨ d i = θ_M + 1) ∨
               (∀ i : Fin M.length, d i = θ_M ∨ d i = θ_M - 1) := by
    rcases htwo with h | h
    · left; exact h
    · right; intro i; exact (h i).symm
  have hd0 : d ⟨0, hMpos⟩ = θ_M := rfl
  have hr2_14 : r₂ = 1 ∨ r₂ = 4 := by
    have hcheck : ∀ (k₁ : Fin 6), (k₁ = θ_M + 1 ∨ k₁ = θ_M - 1) →
        (∀ i : Fin M.length, d i = θ_M ∨ d i = k₁) → r₂ = 1 ∨ r₂ = 4 := by
      intro k₁ hk1 hall
      have hne : θ_M ≠ k₁ := by
        rcases sfin6_eq θ_M with hm | hm | hm | hm | hm | hm <;>
          rcases hk1 with hk | hk <;> rw [hm] at hk <;> rw [hm, hk] <;> decide
      obtain ⟨p, q, hp1, hlen_pq, hsum, hend⟩ := sum_two_dirs_coords θ_M k₁ d hall hne hMpos hd0
      have hxf : (p : ℤ) * (unitVec θ_M).1 + (q : ℤ) * (unitVec k₁).1 = -1 := by
        have := congrArg Prod.fst hsum; rw [ha_x] at this; simpa [eAdd] using this.symm
      have hvalid_end : θ_end = 1 ∨ θ_end = 4 := by
        rcases hend with he | ⟨hq1, he⟩
        · have he_val : θ_end = θ_M := he
          rcases sfin6_eq θ_M with hm | hm | hm | hm | hm | hm <;>
            rcases hk1 with hk | hk <;> rw [hm] at hk hxf he_val <;> rw [hk] at hxf <;>
            norm_num [unitVec, rotEis] at hxf <;>
            first
            | (exfalso; dsimp only [θ₂] at hθ2; rw [he_val] at hθ2; rcases hr2_range with rfl | rfl | rfl | rfl <;> exact absurd hθ2 (by decide))
            | exact Or.inl he_val
            | exact Or.inr he_val
            | omega
        · have he_val : θ_end = k₁ := he
          rcases sfin6_eq θ_M with hm | hm | hm | hm | hm | hm <;>
            rcases hk1 with hk | hk <;> rw [hm] at hk hxf <;> rw [hk] at hxf he_val <;>
            norm_num [unitVec, rotEis] at hxf <;>
            first
            | (exfalso; dsimp only [θ₂] at hθ2; rw [he_val] at hθ2; rcases hr2_range with rfl | rfl | rfl | rfl <;> exact absurd hθ2 (by decide))
            | exact Or.inl he_val
            | exact Or.inr he_val
            | omega
      exact hθend_vals hvalid_end
    rcases hcone with h | h
    · exact hcheck (θ_M + 1) (Or.inl rfl) h
    · exact hcheck (θ_M - 1) (Or.inr rfl) h
  have hadj : G.toPlaneTri.adj (T.vert (M.getLast hM.1.1)) u₂ := by
    have h1 := adj_of_rotVInv_gap_one_or_last G.toPlaneTri htm_v hte2_v hr2_eq
      (by rcases hr2_14 with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hh1 : T.head (T.twin (M.getLast hM.1.1)) = T.vert (M.getLast hM.1.1) := by
      unfold DartTri.head; rw [T.twin_invol]
    have hh2 : T.head (T.twin e₂) = u₂ := by unfold DartTri.head; rw [T.twin_invol]; exact he2v
    rwa [hh1, hh2] at h1
  obtain ⟨e_last, hel_v, hel_h⟩ := hadj
  set Q := M.dropLast ++ [e_last]
  have hQne : Q ≠ [] := by simp [Q]
  have hQlen : Q.length = M.length := by simp [Q]; omega
  have hQdp : DartPath T Q := by
    refine ⟨hQne, fun ⟨i, hi⟩ => ?_⟩; dsimp only
    by_cases hlt : i + 1 < M.dropLast.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt,
          List.getElem_dropLast, List.getElem_dropLast]
      exact hM.1.2 ⟨i, by rw [List.length_dropLast] at hlt; omega⟩
    · have hi_eq : i + 1 = M.dropLast.length := by rw [hQlen] at hi; rw [List.length_dropLast] at hlt ⊢; omega
      have hdl : M.length - 1 = M.dropLast.length := by rw [List.length_dropLast]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), List.getElem_dropLast]
      have hz : i + 1 - M.dropLast.length = 0 := by omega
      simp only [hz, List.getElem_singleton]
      rw [hel_v]
      have h1 := hM.1.2 ⟨i, by omega⟩; dsimp only at h1
      have hgl : M.getLast hM.1.1 = M[i + 1]'(by omega) := by
        rw [List.getLast_eq_getElem hM.1.1]; congr 1; omega
      exact h1.trans (congrArg T.vert hgl.symm)
  have hQs : dartPathStart T Q hQne = u₁ := by
    unfold dartPathStart
    by_cases h1 : M.length = 1
    · have hdl : M.dropLast = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega)
      simp only [Q, hdl, List.nil_append, List.getElem_singleton]
      rw [hel_v]
      have hgl : M.getLast hM.1.1 = M[0]'hMpos := by rw [List.getLast_eq_getElem hM.1.1]; congr 1; omega
      rw [hgl]; exact hM.2.1
    · rw [List.getElem_append_left (by rw [List.length_dropLast]; omega), List.getElem_dropLast]; exact hM.2.1
  have hQe : dartPathEnd T Q hQne = u₂ := by
    unfold dartPathEnd; have : Q.getLast hQne = e_last := List.getLast_append_singleton (l := M.dropLast) (a := e_last); rw [this]; exact hel_h
  have := hshorter Q hQdp hQs hQe
  omega

/-- Helper: rule out a shorter path from `v₁` (deg 5) to `v₂` (deg 5) avoiding `{u₁, u₂}`. -/
private lemma no_shorter_55_path (G : HomotopyDiskPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (e₁ e₂ : D) (he1v : G.T.vert e₁ = u₁) (he1h : G.T.head e₁ = v₁)
    (he2v : G.T.vert e₂ = u₂) (he2h : G.T.head e₂ = v₂)
    (M : List D) (hM : IsShortestDartPath G.T v₁ v₂ M)
    (hM_avoid : ∀ d ∈ M, G.T.vert d ≠ u₁ ∧ G.T.vert d ≠ u₂)
    (hshorter : ∀ Q : List D, ∀ hQ : DartPath G.T Q,
      dartPathStart G.T Q hQ.1 = u₁ → dartPathEnd G.T Q hQ.1 = u₂ → M.length < Q.length) :
    False := by
  set T := G.T
  have hMpos : 0 < M.length := List.length_pos_of_ne_nil hM.1.1
  obtain ⟨hM_nod, hM_no_end⟩ := isShortestDartPath_simple hv12 hM
  have hM_reg : ∀ i : Fin (M.length - 1), G.deg (T.vert (M[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne
    rcases honly _ hne with h | h | h | h
    · exact (hM_avoid _ (List.getElem_mem _)).1 h
    · exact (hM_avoid _ (List.getElem_mem _)).2 h
    · have hinj := List.nodup_iff_injective_getElem.mp hM_nod
      have := congrArg Fin.val (hinj (a₁ := ⟨i.val + 1, by simp; omega⟩)
        (a₂ := ⟨0, by simp [hMpos]⟩) (by simpa [dartPathStart] using h.trans hM.2.1.symm))
      dsimp only at this; omega
    · exact hM_no_end _ (List.getElem_mem _) h
  obtain ⟨r₁, hr1_lt, hr1_eq⟩ := rotVInv_trans G.toPlaneTri (T.twin e₁) (M[0]'hMpos)
    (by change T.head e₁ = _; exact he1h.trans hM.2.1.symm)
  have hte1_v : T.vert (T.twin e₁) = v₁ := he1h
  rw [hte1_v] at hr1_lt
  have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h => by
    subst h; simp only [Function.iterate_zero, id_eq] at hr1_eq
    have : T.head (M[0]'hMpos) = u₁ := by
      have h1 := congrArg T.head hr1_eq; unfold DartTri.head at h1
      rw [T.twin_invol] at h1; exact h1.symm.trans he1v
    by_cases h1 : M.length = 1
    · have hend : T.head (M[0]'hMpos) = v₂ := by
        rw [← hM.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
      exact hu1v2 (this.symm.trans hend)
    · have hjoin := hM.1.2 ⟨0, by omega⟩; dsimp only at hjoin
      exact (hM_avoid _ (List.getElem_mem (by omega : 1 < M.length))).1 (hjoin.symm.trans this)
  obtain ⟨r₂, hr2_lt, hr2_eq⟩ := rotVInv_trans G.toPlaneTri (T.twin (M.getLast hM.1.1)) (T.twin e₂)
    (by change dartPathEnd T M hM.1.1 = T.head e₂; exact hM.2.2.1.trans he2h.symm)
  have hte2_v : T.vert (T.twin e₂) = v₂ := he2h
  have htm_v : T.vert (T.twin (M.getLast hM.1.1)) = v₂ := hM.2.2.1
  rw [htm_v] at hr2_lt
  have hr2_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h => by
    subst h; simp only [Function.iterate_zero, id_eq] at hr2_eq
    have : T.vert (M.getLast hM.1.1) = u₂ := by
      have h1 := congrArg T.head hr2_eq; unfold DartTri.head at h1
      rw [T.twin_invol, T.twin_invol] at h1; exact h1.trans he2v
    exact (hM_avoid _ (List.getLast_mem hM.1.1)).2 this
  have hcont := dipole_path_contour_eq G v₁ v₂ u₁ u₂
    hv12 hu1v1.symm hu2v1.symm hu1v2.symm hu2v2.symm hu12
    (Or.inr ⟨hdv1, hdu1⟩) (Or.inr ⟨hdv2, hdu2⟩)
    (fun w hw => by rcases honly w hw with h | h | h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h))
    (T.twin e₁) (T.twin e₂) he1h (by unfold DartTri.head; rw [T.twin_invol]; exact he1v)
    he2h (by unfold DartTri.head; rw [T.twin_invol]; exact he2v)
    M hM.1 hM.2.1 hM.2.2.1 hM_nod hM_no_end hM_reg hM_avoid
    r₁ r₂ hr1_pos (by omega) hr2_pos (by omega) hr1_eq hr2_eq
  dsimp only at hcont
  have hk1 : -Fin.ofNat 6 (G.deg u₁) = 5 := by rw [hdu1]; decide
  have hk2 : -Fin.ofNat 6 (G.deg u₂) = 5 := by rw [hdu2]; decide
  rw [hk1, hk2] at hcont
  set θ_M : Fin 6 := -Fin.ofNat 6 r₁
  set d := pathDirs G.toPlaneTri M hM.1 hM_reg θ_M
  set θ_end : Fin 6 := d ⟨M.length - 1, by omega⟩
  set θ₂ : Fin 6 := θ_end + 3 - Fin.ofNat 6 r₂
  set a_M := ∑ i : Fin M.length, unitVec (d i)
  have hθ2 : θ₂ = 4 := alg_dipole_55 θ₂ hcont.1
  have hsh := hcont.2
  rw [hθ2] at hsh
  have ha_sum : a_M.1 + a_M.2 = 2 := by
    have hcr1 : eCross (unitVec 0) (rotEis 5 (unitVec 0)) = -1 := by decide
    have hcr2 : eCross (unitVec 4) (rotEis 5 (unitVec 4)) = -1 := by decide
    have ht2 : eSub (unitVec 4) (rotEis 5 (unitVec 4)) = (1, -1) := by decide
    rw [hcr1, hcr2, ht2] at hsh
    rcases a_M with ⟨ax, ay⟩; simp only [eCross] at hsh; omega
  have hr1_range : r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4 := by omega
  have hr2_range : r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 := by omega
  have hθM_vals : θ_M = 2 ∨ θ_M = 3 ∨ θ_M = 4 ∨ θ_M = 5 := by
    dsimp only [θ_M]; rcases hr1_range with rfl | rfl | rfl | rfl <;> decide
  have hθend_vals : θ_end = 2 ∨ θ_end = 3 ∨ θ_end = 4 ∨ θ_end = 5 := by
    dsimp only [θ₂] at hθ2
    rcases sfin6_eq θ_end with he | he | he | he | he | he <;>
      rcases hr2_range with rfl | rfl | rfl | rfl <;> rw [he] at hθ2 ⊢ <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
            | exact Or.inr (Or.inr (Or.inr rfl)) | exact absurd hθ2 (by decide)
  have htwo := shortest_reg_path_two_dirs hv12 hM hM_reg θ_M
  have hcone : (∀ i : Fin M.length, d i = θ_M ∨ d i = θ_M + 1) ∨
               (∀ i : Fin M.length, d i = θ_M ∨ d i = θ_M - 1) := by
    rcases htwo with h | h; exact Or.inl h; exact Or.inr fun i => (h i).symm
  have hd0 : d ⟨0, hMpos⟩ = θ_M := rfl
  have hres : (r₁ = 1 ∨ r₁ = 4) ∧ (r₂ = 1 ∨ r₂ = 4) ∧ 3 ≤ M.length := by
    have hcheck : ∀ (k₁ : Fin 6), (k₁ = θ_M + 1 ∨ k₁ = θ_M - 1) →
        (∀ i : Fin M.length, d i = θ_M ∨ d i = k₁) →
        (r₁ = 1 ∨ r₁ = 4) ∧ (r₂ = 1 ∨ r₂ = 4) ∧ 3 ≤ M.length := by
      intro k₁ hk1 hall
      have hne : θ_M ≠ k₁ := by
        rcases sfin6_eq θ_M with hm | hm | hm | hm | hm | hm <;>
          rcases hk1 with hk | hk <;> rw [hm] at hk <;> rw [hm, hk] <;> decide
      obtain ⟨p, q, hp1, hlen_pq, hsum, hend⟩ := sum_two_dirs_coords θ_M k₁ d hall hne hMpos hd0
      have hsf : (p : ℤ) * ((unitVec θ_M).1 + (unitVec θ_M).2) +
                 (q : ℤ) * ((unitVec k₁).1 + (unitVec k₁).2) = 2 := by
        have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
        have hadd := congrArg₂ (· + ·) h1 h2
        have ha' : (∑ i : Fin M.length, unitVec (d i)).1 + (∑ i : Fin M.length, unitVec (d i)).2 = 2 := ha_sum
        rw [ha'] at hadd
        change 2 = ((p : ℤ) * (unitVec θ_M).1 + (q : ℤ) * (unitVec k₁).1) +
               ((p : ℤ) * (unitVec θ_M).2 + (q : ℤ) * (unitVec k₁).2) at hadd
        linarith
      have hpair : (θ_M = 2 ∧ k₁ = 1) ∨ (θ_M = 5 ∧ k₁ = 0) := by
        rcases hθM_vals with h | h | h | h <;> rcases hk1 with hk | hk <;>
          rw [h] at hk hsf <;> rw [hk] at hsf <;> norm_num [unitVec, rotEis] at hsf <;>
          first | (left; exact ⟨h, hk⟩) | (right; exact ⟨h, hk⟩) | omega
      have hlen3 : 3 ≤ M.length := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hsf <;>
          norm_num [unitVec, rotEis] at hsf <;> omega
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hr1_4 : r₁ = 4 := by dsimp only [θ_M] at h1; rcases hr1_range with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd h1 (by decide)
        have he2 : θ_end = 2 := by
          rcases hend with he | ⟨_, he⟩
          · exact he.trans h1
          · exfalso
            have hx : θ_end = 1 := he.trans h2
            rcases hθend_vals with hy | hy | hy | hy <;> (rw [hx] at hy; exact absurd hy (by decide))
        have hr2_1 : r₂ = 1 := by dsimp only [θ₂] at hθ2; rw [he2] at hθ2; rcases hr2_range with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hθ2 (by decide)
        exact ⟨Or.inr hr1_4, Or.inl hr2_1, hlen3⟩
      · have hr1_1 : r₁ = 1 := by dsimp only [θ_M] at h1; rcases hr1_range with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd h1 (by decide)
        have he5 : θ_end = 5 := by
          rcases hend with he | ⟨_, he⟩
          · exact he.trans h1
          · exfalso
            have hx : θ_end = 0 := he.trans h2
            rcases hθend_vals with hy | hy | hy | hy <;> (rw [hx] at hy; exact absurd hy (by decide))
        have hr2_4 : r₂ = 4 := by dsimp only [θ₂] at hθ2; rw [he5] at hθ2; rcases hr2_range with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hθ2 (by decide)
        exact ⟨Or.inl hr1_1, Or.inr hr2_4, hlen3⟩
    rcases hcone with h | h
    · exact hcheck (θ_M + 1) (Or.inl rfl) h
    · exact hcheck (θ_M - 1) (Or.inr rfl) h
  obtain ⟨hr1_14, hr2_14, hlen3⟩ := hres
  have hadj1 : G.toPlaneTri.adj u₁ (T.head (M[0]'hMpos)) := by
    have h1 := adj_of_rotVInv_gap_one_or_last G.toPlaneTri hte1_v hM.2.1 hr1_eq
      (by rcases hr1_14 with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hh1 : T.head (T.twin e₁) = u₁ := by unfold DartTri.head; rw [T.twin_invol]; exact he1v
    rwa [hh1] at h1
  have hadj2 : G.toPlaneTri.adj (T.vert (M.getLast hM.1.1)) u₂ := by
    have h1 := adj_of_rotVInv_gap_one_or_last G.toPlaneTri htm_v hte2_v hr2_eq
      (by rcases hr2_14 with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hh1 : T.head (T.twin (M.getLast hM.1.1)) = T.vert (M.getLast hM.1.1) := by
      unfold DartTri.head; rw [T.twin_invol]
    have hh2 : T.head (T.twin e₂) = u₂ := by unfold DartTri.head; rw [T.twin_invol]; exact he2v
    rwa [hh1, hh2] at h1
  obtain ⟨ef, hef_v, hef_h⟩ := hadj1
  obtain ⟨el, hel_v, hel_h⟩ := hadj2
  set mid := M.tail.dropLast
  have hmid_len : mid.length = M.length - 2 := by
    simp only [mid, List.length_dropLast, List.length_tail]; omega
  set Q := ef :: (mid ++ [el])
  have hQne : Q ≠ [] := List.cons_ne_nil _ _
  have hQlen : Q.length = M.length := by simp [Q, hmid_len]; omega
  have hmid_get : ∀ j (hj : j < mid.length), mid[j]'hj = M[j + 1]'(by omega) := fun j hj => by
    simp [mid, List.getElem_dropLast, List.getElem_tail]
  have hQdp : DartPath T Q := by
    refine ⟨hQne, fun ⟨i, hi⟩ => ?_⟩; dsimp only
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Q, List.getElem_cons_zero, List.getElem_cons_succ, zero_add]
      rw [List.getElem_append_left (by omega), hmid_get 0 (by omega), hef_h]
      exact hM.1.2 ⟨0, by omega⟩
    · have hi1 : i - 1 < mid.length := by rw [hQlen] at hi; omega
      have hleft : Q[i]'(by omega) = mid[i - 1]'hi1 := by
        have hstep : Q[i]'(by omega) = (ef :: (mid ++ [el]))[(i - 1) + 1]'(by simp; omega) := by
          congr 1; omega
        rw [hstep, List.getElem_cons_succ, List.getElem_append_left hi1]
      rw [hleft, hmid_get (i - 1) hi1]
      by_cases hn : i < mid.length
      · have hright : Q[i + 1]'(by omega) = mid[i]'hn := by
          dsimp only [Q]; rw [List.getElem_cons_succ, List.getElem_append_left hn]
        rw [hright, hmid_get i hn]
        have hidx : M[i - 1 + 1]'(by omega) = M[i]'(by omega) := by congr 1; omega
        rw [hidx]
        exact hM.1.2 ⟨i, by rw [hQlen] at hi; omega⟩
      · have hright : Q[i + 1]'(by omega) = el := by
          dsimp only [Q]; rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
          have hz : i - mid.length = 0 := by omega
          simp only [hz, List.getElem_singleton]
        rw [hright, hel_v]
        have hidx : M[i - 1 + 1]'(by omega) = M[i]'(by omega) := by congr 1; omega
        rw [hidx]
        have h1 := hM.1.2 ⟨i, by omega⟩; dsimp only at h1
        have hgl : M.getLast hM.1.1 = M[i + 1]'(by omega) := by
          rw [List.getLast_eq_getElem hM.1.1]; congr 1; omega
        rw [hgl]; exact h1
  have hQs : dartPathStart T Q hQne = u₁ := hef_v
  have hQe : dartPathEnd T Q hQne = u₂ := by
    unfold dartPathEnd
    have : Q.getLast hQne = el := by simp only [Q, ← List.cons_append, List.getLast_append_singleton]
    rw [this]; exact hel_h
  have := hshorter Q hQdp hQs hQe
  omega

/-! ### Part 6: Main Theorem — Lemma 6.4 (`lemma_strip`) -/

/-- **Lemma 6.4 (`strip`)** of Wang–Yue–Zeng (arXiv:2612.21789v1):
on a `HomotopyDiskPlane` whose exceptional vertices are exactly four distinct vertices
`{u₁, u₂, v₁, v₂}` of degrees `(7, 7, 5, 5)` with `e₁ : u₁ → v₁` and `e₂ : u₂ → v₂`,
every shortest dart path `P` from `u₁` to `u₂` avoids `{v₁, v₂}`, has all internal vertices
of degree `6`, is completely straight (`rotV^[3]`), and has exact CW gaps `(r₁, r₂) ∈ {(5, 2), (2, 5)}`! -/
theorem lemma_strip (G : HomotopyDiskPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (e₁ e₂ : D) (he1v : G.T.vert e₁ = u₁) (he1h : G.T.head e₁ = v₁)
    (he2v : G.T.vert e₂ = u₂) (he2h : G.T.head e₂ = v₂)
    (P : List D) (hP : IsShortestDartPath G.T u₁ u₂ P) :
    (∀ d ∈ P, G.T.vert d ≠ v₁ ∧ G.T.vert d ≠ v₂) ∧
    (∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6) ∧
    (∀ i : Fin (P.length - 1), G.T.rotV^[3] (G.T.twin (P[i.val]'(by omega))) = P[i.val + 1]'(by omega)) ∧
    ((G.T.rotVInv^[5] e₁ = P[0]'(List.length_pos_of_ne_nil hP.1.1) ∧
      G.T.rotVInv^[2] (G.T.twin (P.getLast hP.1.1)) = e₂) ∨
     (G.T.rotVInv^[2] e₁ = P[0]'(List.length_pos_of_ne_nil hP.1.1) ∧
      G.T.rotVInv^[5] (G.T.twin (P.getLast hP.1.1)) = e₂)) := by
  set T := G.T
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP.1.1
  obtain ⟨hP_nod, hP_no_end⟩ := isShortestDartPath_simple hu12 hP
  -- Step 1: `P` avoids both `v₁` and `v₂`!
  have hno_v12 : ∀ d ∈ P, T.vert d ≠ v₁ ∧ T.vert d ≠ v₂ := by
    by_cases hv1 : ∃ d ∈ P, T.vert d = v₁ <;> by_cases hv2 : ∃ d ∈ P, T.vert d = v₂
    · exfalso
      obtain ⟨d1, hd1, hdv1'⟩ := hv1; obtain ⟨d2, hd2, hdv2'⟩ := hv2
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hd1
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hd2
      have hne12 : i1 ≠ i2 := fun h => hv12 (hdv1'.symm.trans (by subst h; exact hdv2'))
      rcases lt_or_gt_of_ne hne12 with hlt | hgt
      · have hsub := isShortestDartPath_sub hP hlt (by omega : i2 ≤ P.length)
        have hend : T.head (P[i2 - 1]'(by omega)) = v₂ := by
          have h1 := hP.1.2 ⟨i2 - 1, by omega⟩; dsimp only at h1
          exact h1.trans (by simpa [show i2 - 1 + 1 = i2 by omega] using hdv2')
        rw [hdv1', hend] at hsub
        have hsub_len : ((P.drop i1).take (i2 - i1)).length = i2 - i1 := by simp; omega
        have hi1_pos : 0 < i1 := Nat.pos_of_ne_zero fun h => hu1v1 (hP.2.1.symm.trans (by subst h; exact hdv1'))
        exact no_shorter_55_path G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
          hdu1 hdu2 hdv1 hdv2 honly e₁ e₂ he1v he1h he2v he2h _ hsub
          (fun d hd => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
            simp only [List.getElem_take, List.getElem_drop]
            refine ⟨fun h => ?_, fun h => hP_no_end _ (List.getElem_mem _) h⟩
            have hinj := List.nodup_iff_injective_getElem.mp hP_nod
            have := congrArg Fin.val (hinj (a₁ := ⟨i1 + j, by simp; omega⟩)
              (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa [dartPathStart] using h.trans hP.2.1.symm))
            dsimp only at this; omega)
          (fun Q hQ hQs hQe => by have := hP.2.2.2 Q hQ hQs hQe; rw [hsub_len]; omega)
      · have hsub := isShortestDartPath_sub hP hgt (by omega : i1 ≤ P.length)
        have hend : T.head (P[i1 - 1]'(by omega)) = v₁ := by
          have h1 := hP.1.2 ⟨i1 - 1, by omega⟩; dsimp only at h1
          exact h1.trans (by simpa [show i1 - 1 + 1 = i1 by omega] using hdv1')
        rw [hdv2', hend] at hsub
        have hsub_len : ((P.drop i2).take (i1 - i2)).length = i1 - i2 := by simp; omega
        have hi2_pos : 0 < i2 := Nat.pos_of_ne_zero fun h => hu1v2 (hP.2.1.symm.trans (by subst h; exact hdv2'))
        have hrev_dp : ∀ (Q : List D) (hQ : DartPath T Q),
            ∃ hR : DartPath T (dartPathRev T Q),
              dartPathStart T (dartPathRev T Q) hR.1 = dartPathEnd T Q hQ.1 ∧
              dartPathEnd T (dartPathRev T Q) hR.1 = dartPathStart T Q hQ.1 := fun Q hQ => by
          have hR : DartPath T (dartPathRev T Q) := by
            refine ⟨by simp [dartPathRev, hQ.1], fun ⟨j, hj⟩ => ?_⟩
            dsimp only; rw [dartPathRev_getElem, dartPathRev_getElem]
            rw [dartPathRev_length] at hj
            have h1 := hQ.2 ⟨Q.length - 1 - (j + 1), by omega⟩; dsimp only at h1
            unfold DartTri.head; rw [T.twin_invol]; change T.vert _ = T.head _
            have hidx_eq : Q.length - 1 - j = Q.length - 1 - (j + 1) + 1 := by omega
            exact (congrArg T.vert (by congr 1)).trans h1.symm
          refine ⟨hR, ?_, ?_⟩
          · unfold dartPathStart; rw [dartPathRev_getElem]; simp only [Nat.sub_zero]
            unfold dartPathEnd; rw [List.getLast_eq_getElem hQ.1]; rfl
          · unfold dartPathEnd; rw [List.getLast_eq_getElem hR.1, dartPathRev_getElem]
            have hzero : Q.length - 1 - ((dartPathRev T Q).length - 1) = 0 := by rw [dartPathRev_length]; omega
            simp only [hzero]; unfold DartTri.head; rw [T.twin_invol]; rfl
        exact no_shorter_55_path G u₂ u₁ v₂ v₁ hu12.symm hu2v2 hu2v1 hu1v2 hu1v1 hv12.symm
          hdu2 hdu1 hdv2 hdv1 (fun w hw => by rcases honly w hw with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
          e₂ e₁ he2v he2h he1v he1h ((P.drop i2).take (i1 - i2)) hsub
          (fun d hd => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
            simp only [List.getElem_take, List.getElem_drop]
            refine ⟨fun h => hP_no_end _ (List.getElem_mem _) h, fun h => ?_⟩
            have hinj := List.nodup_iff_injective_getElem.mp hP_nod
            have := congrArg Fin.val (hinj (a₁ := ⟨i2 + j, by simp; omega⟩)
              (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa [dartPathStart] using h.trans hP.2.1.symm))
            dsimp only at this; omega)
          (fun Q hQ hQs hQe => by
            obtain ⟨hRQ, hRQs, hRQe⟩ := hrev_dp Q hQ
            have := hP.2.2.2 (dartPathRev T Q) hRQ (hRQs.trans hQe) (hRQe.trans hQs)
            rw [dartPathRev_length] at this; rw [hsub_len]; omega)
    · exfalso
      obtain ⟨d1, hd1, hdv1'⟩ := hv1
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hd1
      have hi1_pos : 0 < i1 := Nat.pos_of_ne_zero fun h => hu1v1 (hP.2.1.symm.trans (by subst h; exact hdv1'))
      have hsub := isShortestDartPath_sub hP (by omega : i1 < P.length) le_rfl
      have hend : T.head (P[P.length - 1]'(by omega)) = u₂ := by rw [← hP.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem hP.1.1]
      rw [hdv1', hend] at hsub
      have hsub_len : ((P.drop i1).take (P.length - i1)).length = P.length - i1 := by simp
      exact no_shorter_75_path G u₂ u₁ v₂ v₁ hu12.symm hu2v2 hu2v1 hu1v2 hu1v1 hv12.symm
        hdu2 hdu1 hdv2 hdv1 (fun w hw => by rcases honly w hw with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
        e₂ e₁ he2v he2h he1v he1h (dartPathRev T ((P.drop i1).take (P.length - i1))) (dartPathRev_isShortest hsub)
        (fun d hd => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
          rw [dartPathRev_getElem]
          rw [dartPathRev_length] at hj
          set m := ((P.drop i1).take (P.length - i1)).length - 1 - j
          have hget : ((P.drop i1).take (P.length - i1))[m]'(by omega) = P[i1 + m]'(by omega) := by simp
          rw [hget]
          by_cases hlast : i1 + m + 1 < P.length
          · have hh : T.head (P[i1 + m]'(by omega)) = T.vert (P[i1 + m + 1]'hlast) := hP.1.2 ⟨i1 + m, by omega⟩
            refine ⟨fun h => hv2 ⟨_, List.getElem_mem hlast, hh.symm.trans h⟩, fun h => ?_⟩
            have hinj := List.nodup_iff_injective_getElem.mp hP_nod
            have := congrArg Fin.val (hinj (a₁ := ⟨i1 + m + 1, by simp; omega⟩)
              (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa [dartPathStart] using (hh.symm.trans h).trans hP.2.1.symm))
            dsimp only at this; omega
          · have hh : T.head (P[i1 + m]'(by omega)) = u₂ := by
              rw [← hP.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
            exact ⟨fun h => hu2v2 (hh.symm.trans h), fun h => hu12 (hh.symm.trans h).symm⟩)
        (fun Q hQ hQs hQe => by
          have hrev : DartPath T (dartPathRev T Q) := by
            refine ⟨by simp [dartPathRev, hQ.1], fun ⟨j, hj⟩ => ?_⟩
            dsimp only; rw [dartPathRev_getElem, dartPathRev_getElem]
            rw [dartPathRev_length] at hj
            have h1 := hQ.2 ⟨Q.length - 1 - (j + 1), by omega⟩; dsimp only at h1
            unfold DartTri.head; rw [T.twin_invol]; change T.vert _ = T.head _
            exact (congrArg T.vert (by congr 1; omega)).trans h1.symm
          have hRQs : dartPathStart T (dartPathRev T Q) hrev.1 = u₁ := by
            unfold dartPathStart; rw [dartPathRev_getElem]; simp only [Nat.sub_zero]
            have : T.vert (T.twin (Q[Q.length - 1]'(by have := List.length_pos_of_ne_nil hQ.1; omega))) = dartPathEnd T Q hQ.1 := by
              unfold dartPathEnd; rw [List.getLast_eq_getElem hQ.1]; rfl
            rw [this]; exact hQe
          have hRQe : dartPathEnd T (dartPathRev T Q) hrev.1 = u₂ := by
            unfold dartPathEnd; rw [List.getLast_eq_getElem hrev.1, dartPathRev_getElem]
            have hzero : Q.length - 1 - ((dartPathRev T Q).length - 1) = 0 := by rw [dartPathRev_length]; omega
            simp only [hzero]; unfold DartTri.head; rw [T.twin_invol]; exact hQs
          have := hP.2.2.2 (dartPathRev T Q) hrev hRQs hRQe
          rw [dartPathRev_length] at this ⊢; rw [hsub_len]; omega)
    · exfalso
      obtain ⟨d2, hd2, hdv2'⟩ := hv2
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hd2
      have hi2_pos : 0 < i2 := Nat.pos_of_ne_zero fun h => hu1v2 (hP.2.1.symm.trans (by subst h; exact hdv2'))
      have hsub := isShortestDartPath_sub hP hi2_pos (by omega : i2 ≤ P.length)
      have hst : T.vert (P[0]'hPpos) = u₁ := hP.2.1
      have hend : T.head (P[i2 - 1]'(by omega)) = v₂ := by
        have h1 := hP.1.2 ⟨i2 - 1, by omega⟩; dsimp only at h1
        exact h1.trans (by simpa [show i2 - 1 + 1 = i2 by omega] using hdv2')
      rw [hst, hend] at hsub
      have hsub_len : ((P.drop 0).take (i2 - 0)).length = i2 := by simp; omega
      exact no_shorter_75_path G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
        hdu1 hdu2 hdv1 hdv2 honly e₁ e₂ he1v he1h he2v he2h _ hsub
        (fun d hd => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
          simp only [List.getElem_take, List.getElem_drop, zero_add]
          exact ⟨fun h => hv1 ⟨_, List.getElem_mem _, h⟩, fun h => hP_no_end _ (List.getElem_mem _) h⟩)
        (fun Q hQ hQs hQe => by have := hP.2.2.2 Q hQ hQs hQe; rw [hsub_len]; omega)
    · intro d hd
      exact ⟨fun h => hv1 ⟨d, hd, h⟩, fun h => hv2 ⟨d, hd, h⟩⟩
  -- Step 2: all interior vertices of `P` have degree `6`!
  have hP_reg : ∀ i : Fin (P.length - 1), G.deg (T.vert (P[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne
    rcases honly _ hne with h | h | h | h
    · have hinj := List.nodup_iff_injective_getElem.mp hP_nod
      have := congrArg Fin.val (hinj (a₁ := ⟨i.val + 1, by simp; omega⟩)
        (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa [dartPathStart] using h.trans hP.2.1.symm))
      dsimp only at this; omega
    · exact hP_no_end _ (List.getElem_mem _) h
    · exact (hno_v12 _ (List.getElem_mem _)).1 h
    · exact (hno_v12 _ (List.getElem_mem _)).2 h
  -- Step 3: apply `dipole_path_contour_eq` to `e₁, P, e₂`!
  obtain ⟨r₁, hr1_lt, hr1_eq⟩ := rotVInv_trans G.toPlaneTri e₁ (P[0]'hPpos) (he1v.trans hP.2.1.symm)
  rw [he1v] at hr1_lt
  have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h => by
    subst h; simp only [Function.iterate_zero, id_eq] at hr1_eq
    have : T.head (P[0]'hPpos) = v₁ := by rw [← hr1_eq, he1h]
    by_cases h1 : P.length = 1
    · have hend : T.head (P[0]'hPpos) = u₂ := by
        rw [← hP.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
      exact hu2v1 (hend.symm.trans this)
    · have hjoin := hP.1.2 ⟨0, by omega⟩; dsimp only at hjoin
      exact (hno_v12 _ (List.getElem_mem (by omega : 1 < P.length))).1 (hjoin.symm.trans this)
  obtain ⟨r₂, hr2_lt, hr2_eq⟩ := rotVInv_trans G.toPlaneTri (T.twin (P.getLast hP.1.1)) e₂
    (hP.2.2.1.trans he2v.symm)
  have htl_v : T.vert (T.twin (P.getLast hP.1.1)) = u₂ := hP.2.2.1
  rw [htl_v] at hr2_lt
  have hr2_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h => by
    subst h; simp only [Function.iterate_zero, id_eq] at hr2_eq
    have : T.vert (P.getLast hP.1.1) = v₂ := by
      have h1 := congrArg T.head hr2_eq; unfold DartTri.head at h1
      rw [T.twin_invol] at h1; exact h1.trans he2h
    exact (hno_v12 _ (List.getLast_mem hP.1.1)).2 this
  have hcont := dipole_path_contour_eq G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
    (Or.inl ⟨hdu1, hdv1⟩) (Or.inl ⟨hdu2, hdv2⟩) honly e₁ e₂ he1v he1h he2v he2h
    P hP.1 hP.2.1 hP.2.2.1 hP_nod hP_no_end hP_reg hno_v12 r₁ r₂ hr1_pos (by omega) hr2_pos (by omega) hr1_eq hr2_eq
  dsimp only at hcont
  have hk1 : -Fin.ofNat 6 (G.deg v₁) = 1 := by rw [hdv1]; decide
  have hk2 : -Fin.ofNat 6 (G.deg v₂) = 1 := by rw [hdv2]; decide
  rw [hk1, hk2] at hcont
  set θ_M : Fin 6 := -Fin.ofNat 6 r₁
  set d := pathDirs G.toPlaneTri P hP.1 hP_reg θ_M
  set θ_end : Fin 6 := d ⟨P.length - 1, by omega⟩
  set θ₂ : Fin 6 := θ_end + 3 - Fin.ofNat 6 r₂
  set a_M := ∑ i : Fin P.length, unitVec (d i)
  have hθ2 : θ₂ = 2 := alg_dipole_77 θ₂ hcont.1
  have hsh := hcont.2
  rw [hθ2] at hsh
  have ha_x : a_M.1 = 0 := by
    have hcr1 : eCross (unitVec 0) (rotEis 1 (unitVec 0)) = 1 := by decide
    have hcr2 : eCross (unitVec 2) (rotEis 1 (unitVec 2)) = 1 := by decide
    have ht2 : eSub (unitVec 2) (rotEis 1 (unitVec 2)) = (0, 1) := by decide
    rw [hcr1, hcr2, ht2] at hsh
    rcases a_M with ⟨ax, ay⟩; simp only [eCross] at hsh; omega
  have htwo := shortest_reg_path_two_dirs hu12 hP hP_reg θ_M
  have hcone : (∀ i : Fin P.length, d i = θ_M ∨ d i = θ_M + 1) ∨
               (∀ i : Fin P.length, d i = θ_M ∨ d i = θ_M - 1) := by
    rcases htwo with h | h; exact Or.inl h; exact Or.inr fun i => (h i).symm
  obtain ⟨hθ14, hall_eq⟩ := two_dirs_fst_eq_zero hPpos d rfl hcone ha_x
  have hstraight : ∀ i : Fin (P.length - 1), T.rotV^[3] (T.twin (P[i.val]'(by omega))) = P[i.val + 1]'(by omega) := by
    intro i
    have hsucc := pathDirs_succ G.toPlaneTri P hP.1 hP_reg θ_M i.val (by omega)
    change d ⟨i.val + 1, by omega⟩ = d ⟨i.val, by omega⟩ + 3 + regRotIdx G.toPlaneTri _ _ (hP.1.2 i) (hP_reg i) at hsucc
    rw [hall_eq ⟨i.val + 1, by omega⟩, hall_eq ⟨i.val, by omega⟩] at hsucc
    have hidx3 : (regRotIdx G.toPlaneTri (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hP.1.2 i) (hP_reg i)).val = 3 := by
      set x := regRotIdx G.toPlaneTri (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hP.1.2 i) (hP_reg i)
      change θ_M = θ_M + 3 + x at hsucc
      rcases sfin6_eq θ_M with hθ | hθ | hθ | hθ | hθ | hθ <;>
        rcases sfin6_eq x with hx | hx | hx | hx | hx | hx <;>
        rw [hθ, hx] at hsucc <;> first | exact hx ▸ rfl | exact absurd hsucc (by decide)
    have hsp := regRotIdx_spec G.toPlaneTri (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hP.1.2 i) (hP_reg i)
    rwa [hidx3] at hsp
  have hθ_end_eq : θ_end = θ_M := hall_eq ⟨P.length - 1, by omega⟩
  have hr1_range : r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4 ∨ r₁ = 5 ∨ r₁ = 6 := by omega
  have hr2_range : r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 ∨ r₂ = 5 ∨ r₂ = 6 := by omega
  refine ⟨hno_v12, hP_reg, hstraight, ?_⟩
  rcases hθ14 with h1 | h4
  · left
    have hr1_5 : r₁ = 5 := by change -Fin.ofNat 6 r₁ = 1 at h1; rcases hr1_range with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd h1 (by decide)
    have hr2_2 : r₂ = 2 := by
      have h1' : θ_end = 1 := hθ_end_eq.trans h1
      change θ_end + 3 - Fin.ofNat 6 r₂ = 2 at hθ2; rw [h1'] at hθ2
      rcases hr2_range with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hθ2 (by decide)
    exact ⟨hr1_5 ▸ hr1_eq, hr2_2 ▸ hr2_eq⟩
  · right
    have hr1_2 : r₁ = 2 := by change -Fin.ofNat 6 r₁ = 4 at h4; rcases hr1_range with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd h4 (by decide)
    have hr2_5 : r₂ = 5 := by
      have h4' : θ_end = 4 := hθ_end_eq.trans h4
      change θ_end + 3 - Fin.ofNat 6 r₂ = 2 at hθ2; rw [h4'] at hθ2
      rcases hr2_range with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hθ2 (by decide)
    exact ⟨hr1_2 ▸ hr1_eq, hr2_5 ▸ hr2_eq⟩

end ExcessTwoStrip

end Conjectures.ArxivProblems.TriangularMinusOneAux
