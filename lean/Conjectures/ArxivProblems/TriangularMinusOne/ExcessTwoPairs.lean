import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoPath4

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.2 (`ExcessTwoPairs`):
- `no_deg7755_with_single_75_and_77`: rules out a `(7, 7, 5, 5)` `HomotopyDiskPlane`
  with edges `u₁ ~ x` and `u₁ ~ u₂` and no other edges in `{u₁, u₂, x, y}`.
- **Lemma 6.3 (`lemma_nopair`)**: on any `PhysPlane` + `HomotopyDiskPlane` with 4
  exceptional vertices of degrees `(7, 7, 5, 5)`, there is at least one `(7, 5)` edge!

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.2.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessTwoPairs

variable {D V : Type*}

/-! ### Part 1: Standalone Eisenstein algebra helpers for the 3 contour cases -/

private lemma case1a_alg (r_u : Fin 6) (a₃ : Eis)
    (hhol : eAdd (eAdd (eSub (unitVec 0) (rotEis 1 (unitVec 0)))
        (rotEis 1 (eSub (unitVec (-r_u)) (rotEis 5 (unitVec (-r_u))))))
        (rotEis (1 + 5) (eSub a₃ (rotEis 1 a₃))) = (0, 0))
    (hsh : -eCross (unitVec 0) (rotEis 1 (unitVec 0)) - eCross (unitVec (-r_u)) (rotEis 5 (unitVec (-r_u))) -
        eCross a₃ (rotEis 1 a₃) +
        eCross (eSub (unitVec 0) (rotEis 1 (unitVec 0)))
          (rotEis 1 (eSub (unitVec (-r_u)) (rotEis 5 (unitVec (-r_u))))) = -2)
    (hn : 3 ≤ eNormSq a₃) :
    r_u = 2 ∧ a₃ = (-1, -1) := by
  rcases a₃ with ⟨x, y⟩
  have hr : r_u = 0 ∨ r_u = 1 ∨ r_u = 2 ∨ r_u = 3 ∨ r_u = 4 ∨ r_u = 5 := by fin_cases r_u <;> decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (-(0 : Fin 6) : Fin 6) = 0 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(1 : Fin 6) : Fin 6) = 5 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(2 : Fin 6) : Fin 6) = 4 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub] at hx hy
    exact ⟨rfl, Prod.ext (by omega) (by omega)⟩
  · rw [show (-(3 : Fin 6) : Fin 6) = 3 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(4 : Fin 6) : Fin 6) = 2 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(5 : Fin 6) : Fin 6) = 1 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith

private lemma case1b_alg (r_u : Fin 6) (a₂ : Eis)
    (hhol : eAdd (eAdd (eSub (unitVec 0) (rotEis 1 (unitVec 0)))
        (rotEis 1 (eSub a₂ (rotEis 1 a₂))))
        (rotEis (1 + 1) (eSub (unitVec (-r_u)) (rotEis 5 (unitVec (-r_u))))) = (0, 0))
    (hsh : -eCross (unitVec 0) (rotEis 1 (unitVec 0)) - eCross a₂ (rotEis 1 a₂) -
        eCross (unitVec (-r_u)) (rotEis 5 (unitVec (-r_u))) +
        eCross (eSub (unitVec 0) (rotEis 1 (unitVec 0)))
          (rotEis 1 (eSub a₂ (rotEis 1 a₂))) = -2)
    (hn : 3 ≤ eNormSq a₂) :
    r_u = 5 ∧ a₂ = (-1, 2) := by
  rcases a₂ with ⟨x, y⟩
  have hr : r_u = 0 ∨ r_u = 1 ∨ r_u = 2 ∨ r_u = 3 ∨ r_u = 4 ∨ r_u = 5 := by fin_cases r_u <;> decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (-(0 : Fin 6) : Fin 6) = 0 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(1 : Fin 6) : Fin 6) = 5 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(2 : Fin 6) : Fin 6) = 4 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(3 : Fin 6) : Fin 6) = 3 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(4 : Fin 6) : Fin 6) = 2 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn
    nlinarith
  · rw [show (-(5 : Fin 6) : Fin 6) = 1 by decide] at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub] at hx hy
    exact ⟨rfl, Prod.ext (by omega) (by omega)⟩

private lemma case2_alg (a₁ e_vec a₂ : Eis) (h1 : eNormSq a₁ = 1)
    (hhol : eAdd (eAdd (eSub a₁ (rotEis 1 a₁))
        (rotEis 1 (eSub e_vec (rotEis (1 + 5) e_vec))))
        (rotEis 1 (eSub a₂ (rotEis 1 a₂))) = (0, 0)) :
    eNormSq a₂ = 1 := by
  rcases a₁ with ⟨x₁, y₁⟩; rcases a₂ with ⟨x₂, y₂⟩
  have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
  simp [rotEis, eAdd, eSub] at hx hy
  have hx2 : x₂ = -(x₁ + y₁) := by omega
  have hy2 : y₂ = x₁ := by omega
  subst hx2; subst hy2
  simp only [eNormSq] at h1 ⊢
  linarith

private lemma case3_alg (θ_e : Fin 6) (a₂ : Eis)
    (hhol : eAdd (eAdd (eSub (unitVec 0) (rotEis 5 (unitVec 0)))
        (rotEis 5 (eSub (unitVec θ_e) (rotEis (1 + 1) (unitVec θ_e)))))
        (rotEis 5 (eSub a₂ (rotEis 1 a₂))) = (0, 0))
    (hsh : -eCross (unitVec 0) (rotEis 5 (unitVec 0)) - eCross a₂ (rotEis 1 a₂) -
        eCross (unitVec θ_e) (rotEis (1 + 1) (unitVec θ_e)) +
        eCross (eAdd (unitVec θ_e) (rotEis (1 + 1) (unitVec θ_e))) (eSub a₂ (rotEis 1 a₂)) = -2)
    (hn : 3 ≤ eNormSq a₂) :
    (θ_e = 1 ∧ a₂ = (2, -2)) ∨ (θ_e = 4 ∧ a₂ = (0, 2)) := by
  rcases a₂ with ⟨x, y⟩
  fin_cases θ_e
  · dsimp only at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub] at hx hy
    have hx' : x = 0 := by omega
    have hy' : y = -1 := by omega
    subst hx'; subst hy'; norm_num [eNormSq] at hn
  · dsimp only at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub] at hx hy
    exact Or.inl ⟨rfl, Prod.ext (by omega) (by omega)⟩
  · dsimp only at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub] at hx hy
    have hx' : x = 3 := by omega
    have hy' : y = -1 := by omega
    subst hx'; subst hy'; norm_num [unitVec, rotEis, eAdd, eSub, eCross] at hsh
  · dsimp only at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub] at hx hy
    have hx' : x = 2 := by omega
    have hy' : y = 1 := by omega
    subst hx'; subst hy'; norm_num [unitVec, rotEis, eAdd, eSub, eCross] at hsh
  · dsimp only at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub] at hx hy
    exact Or.inr ⟨rfl, Prod.ext (by omega) (by omega)⟩
  · dsimp only at hhol hsh
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub] at hx hy
    have hx' : x = -1 := by omega
    have hy' : y = 1 := by omega
    subst hx'; subst hy'; norm_num [eNormSq] at hn

private lemma unitVec_add_neg1_neg1 {d₀ d₁ : Fin 6}
    (h : eAdd (unitVec d₀) (unitVec d₁) = (-1, -1)) :
    (d₀ = 3 ∧ d₁ = 4) ∨ (d₀ = 4 ∧ d₁ = 3) := by
  fin_cases d₀ <;> fin_cases d₁ <;> simp [unitVec, rotEis, eAdd] at h ⊢

private lemma unitVec_add_neg1_2 {d₀ d₁ : Fin 6}
    (h : eAdd (unitVec d₀) (unitVec d₁) = (-1, 2)) :
    (d₀ = 1 ∧ d₁ = 2) ∨ (d₀ = 2 ∧ d₁ = 1) := by
  fin_cases d₀ <;> fin_cases d₁ <;> simp [unitVec, rotEis, eAdd] at h ⊢

private lemma unitVec_add_2_neg2 {d₀ d₁ : Fin 6}
    (h : eAdd (unitVec d₀) (unitVec d₁) = (2, -2)) :
    d₀ = 5 ∧ d₁ = 5 := by
  fin_cases d₀ <;> fin_cases d₁ <;> simp [unitVec, rotEis, eAdd] at h ⊢

private lemma unitVec_add_0_2 {d₀ d₁ : Fin 6}
    (h : eAdd (unitVec d₀) (unitVec d₁) = (0, 2)) :
    d₀ = 1 ∧ d₁ = 1 := by
  fin_cases d₀ <;> fin_cases d₁ <;> simp [unitVec, rotEis, eAdd] at h ⊢

/-! ### Part 2: Length-2 adjacency helpers for Case 1a and Case 1b -/

private lemma rotV_four_eq_inv_two' (G : PlaneTri D V) (d : D) (hdeg : G.deg (G.T.vert d) = 6) :
    G.T.rotV^[4] d = G.T.rotVInv (G.T.rotVInv d) := by
  have h6 : G.T.rotV^[6] d = d := hdeg ▸ G.rotV_pow_deg d
  have h5 : G.T.rotV^[5] d = G.T.rotVInv d := by
    have hstep : G.T.rotV (G.T.rotV^[5] d) = d := by
      rw [← Function.iterate_succ_apply' G.T.rotV 5 d]; exact h6
    have := congrArg G.T.rotVInv hstep; rwa [G.T.rotVInv_rotV] at this
  have hstep : G.T.rotV (G.T.rotV^[4] d) = G.T.rotVInv d := by
    rw [← Function.iterate_succ_apply' G.T.rotV 4 d]; exact h5
  have := congrArg G.T.rotVInv hstep; rwa [G.T.rotVInv_rotV] at this

private lemma adj_of_case1a_len2 (G : PlaneTri D V) {u₂ y : V} {d_u d₀ d₁ : D}
    (hdu : G.T.head d_u = u₂)
    (hjoin : G.T.head d₀ = G.T.vert d₁) (hd1h : G.T.head d₁ = y)
    (hdeg : G.deg (G.T.vert d₁) = 6)
    (hrot_u : G.T.rotVInv d_u = d₀)
    (hidx : regRotIdx G d₀ d₁ hjoin hdeg = 4) :
    G.adj y u₂ := by
  set T := G.T
  have hdeg_tw : G.deg (T.vert (T.twin d₀)) = 6 := by
    change G.deg (T.head d₀) = 6; rwa [hjoin]
  have hsp := regRotIdx_spec G d₀ d₁ hjoin hdeg
  rw [hidx, show (4 : Fin 6).val = 4 by rfl, rotV_four_eq_inv_two' G (T.twin d₀) hdeg_tw] at hsp
  have hnf_eq : T.rotVInv (T.twin d₀) = T.nextF d₀ := by
    unfold DartTri.rotVInv; rw [T.twin_invol]
  rw [hnf_eq] at hsp
  have hd1_eq : d₁ = T.nextF (T.twin (T.nextF d₀)) := hsp.symm
  have hhd_nf : T.head (T.nextF d₀) = u₂ := by
    have hd0_eq : T.nextF (T.twin d_u) = d₀ := hrot_u
    unfold DartTri.head; rw [← T.vert_nextF, ← hd0_eq]
    have h1 : T.nextF (T.nextF (T.nextF (T.twin d_u))) = T.twin d_u := T.nextF_cube (T.twin d_u)
    rw [h1]; exact hdu
  refine ⟨T.nextF d₁, ?_, ?_⟩
  · rw [T.vert_nextF]; exact hd1h
  · unfold DartTri.head; rw [← T.vert_nextF, hd1_eq, T.nextF_cube]; exact hhd_nf

private lemma adj_of_case1b_len2 (G : PlaneTri D V) {u₂ y : V} {d_u d₀ d₁ : D}
    (hdu : G.T.head d_u = u₂)
    (hjoin : G.T.head d₀ = G.T.vert d₁) (hd1h : G.T.head d₁ = y)
    (hdeg : G.deg (G.T.vert d₁) = 6)
    (hrot_u : G.T.rotVInv d₀ = d_u)
    (hidx : regRotIdx G d₀ d₁ hjoin hdeg = 2) :
    G.adj y u₂ := by
  set T := G.T
  have hsp := regRotIdx_spec G d₀ d₁ hjoin hdeg
  rw [hidx, show (2 : Fin 6).val = 2 by rfl] at hsp
  change T.rotV (T.rotV (T.twin d₀)) = d₁ at hsp
  set q := T.rotV (T.twin d₀)
  have hq_eq : q = T.twin (T.prevF (T.twin d₀)) := rfl
  have hpf_eq : T.prevF (T.twin d₀) = T.nextF d_u := by
    have h1 : T.nextF (T.twin d₀) = d_u := hrot_u
    unfold DartTri.prevF; rw [h1]
  have hq_h : T.head q = u₂ := by
    rw [hq_eq]; unfold DartTri.head; rw [T.twin_invol, hpf_eq, T.vert_nextF]; exact hdu
  have hnf_tw_d1 : T.nextF (T.twin d₁) = q := by
    change T.rotVInv d₁ = q; rw [← hsp, T.rotVInv_rotV]
  have hq_nf_v : T.vert (T.nextF q) = u₂ := (T.vert_nextF q).trans hq_h
  have hq_nf_h : T.head (T.nextF q) = y := by
    have h1 : T.nextF q = T.nextF (T.nextF (T.twin d₁)) := by rw [hnf_tw_d1]
    unfold DartTri.head; rw [← T.vert_nextF, h1, T.nextF_cube]; exact hd1h
  exact G.adj_symm ⟨T.nextF q, hq_nf_v, hq_nf_h⟩

/-! ### Part 3: Ruling out `(7, 7, 5, 5)` with only one `(7, 5)` and one `(7, 7)` edge -/

private lemma fin_ofNat6_eq_of_lt7 {r : ℕ} (hr1 : 0 < r) (hr2 : r < 7) {c : Fin 6}
    (h : Fin.ofNat 6 r = c) :
    (c = 1 ∧ r = 1) ∨ (c = 2 ∧ r = 2) ∨ (c = 3 ∧ r = 3) ∨
    (c = 4 ∧ r = 4) ∨ (c = 5 ∧ r = 5) ∨ (c = 0 ∧ r = 6) := by
  have hval := congrArg Fin.val h
  simp only [Fin.val_ofNat] at hval
  have hc : c.val < 6 := c.isLt
  have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨Fin.ext (by omega), rfl⟩
  · right; left; exact ⟨Fin.ext (by omega), rfl⟩
  · right; right; left; exact ⟨Fin.ext (by omega), rfl⟩
  · right; right; right; left; exact ⟨Fin.ext (by omega), rfl⟩
  · right; right; right; right; left; exact ⟨Fin.ext (by omega), rfl⟩
  · right; right; right; right; right; exact ⟨Fin.ext (by omega), rfl⟩

/-- On any `HomotopyDiskPlane` with 4 pairwise distinct exceptional vertices `(u₁, u₂, x, y)`
of degrees `(7, 7, 5, 5)`, it is IMPOSSIBLE that `u₁ ~ x`, `u₁ ~ u₂`, and all other pairs
among `{u₁, u₂, x, y}` are nonadjacent! -/
theorem no_deg7755_with_single_75_and_77 (G : HomotopyDiskPlane D V)
    (u₁ u₂ x y : V)
    (hu12 : u₁ ≠ u₂) (hu1x : u₁ ≠ x) (hu1y : u₁ ≠ y)
    (hu2x : u₂ ≠ x) (hu2y : u₂ ≠ y) (hxy : x ≠ y)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdx : G.deg x = 5) (hdy : G.deg y = 5)
    (honly : ∀ v : V, G.deg v ≠ 6 → v = u₁ ∨ v = u₂ ∨ v = x ∨ v = y)
    (h1x : G.toPlaneTri.adj u₁ x) (h12 : G.toPlaneTri.adj u₁ u₂)
    (hno_2x : ¬ G.toPlaneTri.adj u₂ x)
    (hno_y1 : ¬ G.toPlaneTri.adj y u₁)
    (hno_y2 : ¬ G.toPlaneTri.adj y u₂)
    (hno_yx : ¬ G.toPlaneTri.adj y x) :
    False := by
  set T := G.T
  obtain ⟨d_x, hdx_v, hdx_h⟩ := h1x
  obtain ⟨d_u, hdu_v, hdu_h⟩ := h12
  let S : Finset V := {u₁, u₂, x}
  have hy_notS : y ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hu1y.symm, hu2y.symm, hxy.symm⟩
  obtain ⟨z, hzS, R, hRshort, hR_avoid⟩ := shortest_path_to_finset G ⟨u₁, by simp [S]⟩ hy_notS
  let P := dartPathRev T R
  have hPshort : IsShortestDartPath T z y P := dartPathRev_isShortest hRshort
  have hz_ne_y : z ≠ y := fun h => hy_notS (h ▸ hzS)
  obtain ⟨hP_nod, hP_no_end⟩ := isShortestDartPath_simple hz_ne_y hPshort
  have hP := hPshort.1
  have hP_s : dartPathStart T P hP.1 = z := hPshort.2.1
  have hP_e : dartPathEnd T P hP.1 = y := hPshort.2.2.1
  have hP_pos : 0 < P.length := List.length_pos_of_ne_nil hP.1
  set d_P := P[0]'hP_pos
  have hP_head_notS : T.vert (P[0]'hP_pos) ∈ S ∧ (1 < P.length → T.head (P[0]'hP_pos) ∉ S) := by
    refine ⟨by change dartPathStart T P hP.1 ∈ S; rw [hP_s]; exact hzS, fun hlt => ?_⟩
    have hch := hP.2 ⟨0, by omega⟩; dsimp only at hch
    rw [hch]
    have hmem : P[1]'hlt ∈ dartPathRev T R := List.getElem_mem hlt
    rw [dartPathRev_getElem] at hmem
    -- Easier: `P.map T.vert`'s tail equals `R.map T.vert`'s tail, all avoided in `S`!
    have ht : T.vert (P[1]'hlt) ∈ (P.map T.vert).tail := by
      have hl : 0 < (P.map T.vert).tail.length := by simp; omega
      have h0 : (P.map T.vert).tail[0]'hl = T.vert (P[1]'hlt) := by simp
      rw [← h0]; exact List.getElem_mem hl
    rw [dartPathRev_tail_mem hRshort.1] at ht
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ht
    rw [List.getElem_tail, List.getElem_map] at hjeq
    rw [← hjeq]; exact hR_avoid _ (List.getElem_mem (by simp at hj; omega))
  have hP_tail_notS : ∀ w ∈ (P.map T.vert).tail, w ∉ S := by
    intro w hw
    rw [dartPathRev_tail_mem hRshort.1] at hw
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hw
    rw [List.getElem_tail, List.getElem_map] at hjeq
    rw [← hjeq]; exact hR_avoid _ (List.getElem_mem (by simp at hj; omega))
  have hP_reg : ∀ i : Fin (P.length - 1), G.deg (T.vert (P[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    have hw_tail : T.vert (P[i.val + 1]'(by omega)) ∈ (P.map T.vert).tail := by
      have hl : i.val < (P.map T.vert).tail.length := by simp
      have h0 : (P.map T.vert).tail[i.val]'hl = T.vert (P[i.val + 1]'(by omega)) := by
        rw [List.getElem_tail, List.getElem_map]
      rw [← h0]; exact List.getElem_mem hl
    have hnotS := hP_tail_notS _ hw_tail
    rcases honly _ hne6 with h | h | h | h
    · exact hnotS (by simp [S, h])
    · exact hnotS (by simp [S, h])
    · exact hnotS (by simp [S, h])
    · exact hP_no_end _ (List.getElem_mem _) h
  have hno_yz : ¬ G.toPlaneTri.adj y z := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl | rfl; exact hno_y1; exact hno_y2; exact hno_yx
  have hP_len_ge2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by omega
    have hv0 : T.vert (P[0]'hP_pos) = z := hP_s
    have hh0 : T.head (P[0]'hP_pos) = y := by
      have he := hP_e; unfold dartPathEnd at he; rw [List.getLast_eq_getElem] at he
      exact (by congr 2; omega : T.head (P[0]'hP_pos) = T.head (P[P.length - 1]'(by omega))).trans he
    exact hno_yz (G.toPlaneTri.adj_symm ⟨P[0]'hP_pos, hv0, hh0⟩)
  have hd_P_h_notS : T.head d_P ∉ S := hP_head_notS.2 (by omega)
  have hd_P_v : T.vert d_P = z := hP_s
  have h_sing_nod : ∀ d : D, ([d].map T.vert).Nodup := fun _ => List.nodup_singleton _
  have h_sing_reg : ∀ d : D, ∀ i : Fin ([d].length - 1), G.deg (T.vert ([d][i.val + 1]'(by omega))) = 6 :=
    fun _ i => by have := i.isLt; simp at this
  have h_sing_dp : ∀ d : D, DartPath T [d] := fun _ => ⟨List.cons_ne_nil _ _, fun i => by have := i.isLt; simp at this⟩
  have h_rotVInv_trans : ∀ (a b : D), T.vert a = T.vert b →
      ∃ r : ℕ, r < G.deg (T.vert a) ∧ T.rotVInv^[r] a = b := by
    intro a b hab
    obtain ⟨r, hr, hrb⟩ := G.rotV_trans b a hab.symm
    have hcancel : ∀ n (w : D), T.rotVInv^[n] (T.rotV^[n] w) = w := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro w; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.rotVInv_rotV, ih]
    refine ⟨r, hab ▸ hr, ?_⟩
    rw [← hrb, hcancel]
  have hsing_sum : ∀ (d : D) (θ : Fin 6),
      (∑ i : Fin ([d] : List D).length, unitVec (pathDirs G.toPlaneTri [d] (h_sing_dp d) (h_sing_reg d) θ i)) =
      unitVec θ := fun d θ => by
    change (∑ i : Fin 1, unitVec (pathDirs G.toPlaneTri [d] (h_sing_dp d) (h_sing_reg d) θ i)) = unitVec θ
    rw [Fin.sum_univ_one]; rfl
  have hP_norm_ge3 : ∀ θ : Fin 6,
      3 ≤ eNormSq (∑ i : Fin P.length, unitVec (pathDirs G.toPlaneTri P hP hP_reg θ i)) :=
    fun θ => (shortest_reg_path_eNormSq hz_ne_y hPshort hP_reg θ).2.2.1 hP_len_ge2
  have hP_len_eq2 : ∀ θ : Fin 6,
      eNormSq (∑ i : Fin P.length, unitVec (pathDirs G.toPlaneTri P hP hP_reg θ i)) ≤ 4 →
      P.length = 2 :=
    fun θ h4 => by
      have hle := (shortest_reg_path_eNormSq hz_ne_y hPshort hP_reg θ).2.2.2.2 h4
      omega
  have hP_len2_sum : ∀ (hL2 : P.length = 2) (θ : Fin 6),
      let d₀ := P[0]'(by omega)
      let d₁ := P[1]'(by omega)
      let hjoin := hP.2 ⟨0, by omega⟩
      let hdeg1 := hP_reg ⟨0, by omega⟩
      (∑ i : Fin P.length, unitVec (pathDirs G.toPlaneTri P hP hP_reg θ i)) =
        eAdd (unitVec θ) (unitVec (θ + 3 + regRotIdx G.toPlaneTri d₀ d₁ hjoin hdeg1)) := by
    intro hL2 θ
    have hsum := Fin.sum_univ_castSucc (n := 1)
      (f := fun i : Fin 2 => unitVec (pathDirs G.toPlaneTri P hP hP_reg θ ⟨i.val, by omega⟩))
    have hcast : (∑ i : Fin P.length, unitVec (pathDirs G.toPlaneTri P hP hP_reg θ i)) =
        ∑ i : Fin 2, unitVec (pathDirs G.toPlaneTri P hP hP_reg θ ⟨i.val, by omega⟩) :=
      Fintype.sum_equiv (finCongr hL2) _ _ (fun _ => rfl)
    rw [hcast, Fin.sum_univ_two]
    change eAdd (unitVec (pathDirs G.toPlaneTri P hP hP_reg θ ⟨0, by omega⟩))
      (unitVec (pathDirs G.toPlaneTri P hP hP_reg θ ⟨1, by omega⟩)) = _
    rw [pathDirs_zero, pathDirs_succ]; rfl
  have hsing_no_end : ∀ (d : D) (v : V), T.vert d ≠ v → ∀ e ∈ ([d] : List D), T.vert e ≠ v :=
    fun d v h e he => by simp at he; rwa [he]
  have hP_tail_notS_of_mem : ∀ j (hj : j < P.length), 0 < j → T.vert (P[j]'hj) ∉ S := fun j hj hjpos => by
    have ht : T.vert (P[j]'hj) ∈ (P.map T.vert).tail := by
      have hl : j - 1 < (P.map T.vert).tail.length := by simp; omega
      have h0 : (P.map T.vert).tail[j - 1]'hl = T.vert (P[j]'hj) := by
        rw [List.getElem_tail, List.getElem_map]; congr 2; omega
      rw [← h0]; exact List.getElem_mem hl
    exact hP_tail_notS _ ht
  have hneg_ofNat_cases : ∀ (r : ℕ) (hr : 0 < r) (hr7 : r < 7),
      (r = 1 ∧ (-Fin.ofNat 6 r : Fin 6) = 5) ∨
      (r = 2 ∧ (-Fin.ofNat 6 r : Fin 6) = 4) ∨
      (r = 3 ∧ (-Fin.ofNat 6 r : Fin 6) = 3) ∨
      (r = 4 ∧ (-Fin.ofNat 6 r : Fin 6) = 2) ∨
      (r = 5 ∧ (-Fin.ofNat 6 r : Fin 6) = 1) ∨
      (r = 6 ∧ (-Fin.ofNat 6 r : Fin 6) = 0) := fun r hr hr7 => by
    have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h_get_last : ∀ (hL2 : P.length = 2), T.head (P[1]'(by omega)) = y := fun hL2 => by
    have he := hP_e; unfold dartPathEnd at he; rw [List.getLast_eq_getElem] at he
    have : T.head (P[1]'(by omega)) = T.head (P[P.length - 1]'(by omega)) := by congr 2; omega
    exact this.trans he
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
  rcases hzS with hz_eq | hz_eq | hz_eq
  · -- Case 1: `z = u₁` (use `three_star_contour_eq`!)
    rw [hz_eq] at hP_s hd_P_v hz_ne_y hPshort
    have hdu_x_ne : d_u ≠ d_x := fun h => hu2x (by rw [← hdu_h, h, hdx_h])
    have hdP_x_ne : d_P ≠ d_x := fun h => hd_P_h_notS (by rw [h, hdx_h]; simp [S])
    have hdP_u_ne : d_P ≠ d_u := fun h => hd_P_h_notS (by rw [h, hdu_h]; simp [S])
    obtain ⟨r_u, hru_lt, hru_eq⟩ := h_rotVInv_trans d_x d_u (hdx_v.trans hdu_v.symm)
    obtain ⟨r_P, hrP_lt, hrP_eq⟩ := h_rotVInv_trans d_x d_P (hdx_v.trans hd_P_v.symm)
    rw [hdx_v, hdu1] at hru_lt hrP_lt
    have hru_pos : 0 < r_u := Nat.pos_of_ne_zero fun h => hdu_x_ne (by rw [h] at hru_eq; exact hru_eq.symm)
    have hrP_pos : 0 < r_P := Nat.pos_of_ne_zero fun h => hdP_x_ne (by rw [h] at hrP_eq; exact hrP_eq.symm)
    have hru_ne_P : r_u ≠ r_P := fun h => hdP_u_ne (by rw [← hrP_eq, ← h, hru_eq])
    rcases lt_or_gt_of_ne hru_ne_P with hlt | hgt
    · -- Case 1a: `0 < r_u < r_P < 7`, star `(u₁, x, u₂, y)`!
      have hct := three_star_contour_eq G u₁ x u₂ y hu1x hu12 hu1y hu2x.symm hxy hu2y
        (fun v hv => by rcases honly v hv with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))
        [d_x] [d_u] P (h_sing_dp d_x) (h_sing_dp d_u) hP
        hdx_v hdx_h hdu_v hdu_h hP_s hP_e
        (h_sing_nod d_x) (h_sing_nod d_u) hP_nod
        (hsing_no_end d_x x (hdx_v.symm ▸ hu1x))
        (hsing_no_end d_u u₂ (hdu_v.symm ▸ hu12))
        hP_no_end
        (h_sing_reg d_x) (h_sing_reg d_u) hP_reg
        (by intro w hw; simp at hw; subst hw; exact ⟨by simp, hu2x.symm⟩)
        (by intro w hw; simp at hw; subst hw; exact ⟨fun ht => hP_tail_notS _ ht (by simp [S]), hxy⟩)
        (by intro w hw; simp at hw; subst hw; exact ⟨fun ht => hP_tail_notS _ ht (by simp [S]), hu2y⟩)
        r_u r_P hru_pos hlt (by rw [hdu1]; exact hrP_lt) hru_eq hrP_eq
      dsimp only at hct
      rw [hsing_sum d_x 0, hsing_sum d_u (-Fin.ofNat 6 r_u)] at hct
      have hk1 : -Fin.ofNat 6 (G.deg x) = (1 : Fin 6) := by rw [hdx]; decide
      have hk2 : -Fin.ofNat 6 (G.deg u₂) = (5 : Fin 6) := by rw [hdu2]; decide
      have hk3 : -Fin.ofNat 6 (G.deg y) = (1 : Fin 6) := by rw [hdy]; decide
      rw [hk1, hk2, hk3] at hct
      obtain ⟨hru_fin, ha3_eq⟩ := case1a_alg (Fin.ofNat 6 r_u) _ hct.1 hct.2 (hP_norm_ge3 (-Fin.ofNat 6 r_P))
      have hru2 : r_u = 2 := by
        rcases fin_ofNat6_eq_of_lt7 hru_pos hru_lt hru_fin with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · exact h
        · cases h
        · cases h
        · cases h
        · cases h
      have hL2 : P.length = 2 := hP_len_eq2 (-Fin.ofNat 6 r_P) (by rw [ha3_eq]; norm_num [eNormSq])
      have hsum2 := hP_len2_sum hL2 (-Fin.ofNat 6 r_P)
      dsimp only at hsum2
      rw [hsum2] at ha3_eq
      have hcases := unitVec_add_neg1_neg1 ha3_eq
      have hθ_cases := hneg_ofNat_cases r_P hrP_pos hrP_lt
      rcases hθ_cases with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
      · omega
      · omega
      · have hidx : regRotIdx G.toPlaneTri (P[0]'(by omega)) (P[1]'(by omega)) (hP.2 ⟨0, by omega⟩) (hP_reg ⟨0, by omega⟩) = 4 := by
          rcases hcases with ⟨_, h⟩ | ⟨h, _⟩
          · rw [hθ] at h
            generalize regRotIdx G.toPlaneTri (P[0]'(by omega)) (P[1]'(by omega)) (hP.2 ⟨0, by omega⟩) (hP_reg ⟨0, by omega⟩) = rr at h ⊢
            fin_cases rr <;> simp_all
          · rw [hθ] at h; cases h
        have hrot_u : T.rotVInv d_u = P[0]'(by omega) := by
          rw [← hru_eq, hru2, ← Function.iterate_succ_apply' T.rotVInv 2 d_x]; exact hrP_eq
        exact hno_y2 (adj_of_case1a_len2 G.toPlaneTri hdu_h (hP.2 ⟨0, by omega⟩) (h_get_last hL2) (hP_reg ⟨0, by omega⟩) hrot_u hidx)
      · rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [hθ] at h; cases h)
      · rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [hθ] at h; cases h)
      · rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [hθ] at h; cases h)
    · -- Case 1b: `0 < r_P < r_u < 7`, star `(u₁, x, y, u₂)`!
      have hct := three_star_contour_eq G u₁ x y u₂ hu1x hu1y hu12 hxy hu2x.symm hu2y.symm
        (fun v hv => by rcases honly v hv with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
        [d_x] P [d_u] (h_sing_dp d_x) hP (h_sing_dp d_u)
        hdx_v hdx_h hP_s hP_e hdu_v hdu_h
        (h_sing_nod d_x) hP_nod (h_sing_nod d_u)
        (hsing_no_end d_x x (hdx_v.symm ▸ hu1x))
        hP_no_end
        (hsing_no_end d_u u₂ (hdu_v.symm ▸ hu12))
        (h_sing_reg d_x) hP_reg (h_sing_reg d_u)
        (by intro w hw; simp at hw; subst hw; exact ⟨fun ht => hP_tail_notS _ ht (by simp [S]), hxy⟩)
        (by intro w hw; simp at hw; subst hw; exact ⟨by simp, hu2x.symm⟩)
        (by intro w hw; rcases hw with ht | rfl
            · exact ⟨by simp, fun h => hP_tail_notS _ ht (by simp [S, h])⟩
            · exact ⟨by simp, hu2y.symm⟩)
        r_P r_u hrP_pos hgt (by rw [hdu1]; exact hru_lt) hrP_eq hru_eq
      dsimp only at hct
      rw [hsing_sum d_x 0, hsing_sum d_u (-Fin.ofNat 6 r_u)] at hct
      have hk1 : -Fin.ofNat 6 (G.deg x) = (1 : Fin 6) := by rw [hdx]; decide
      have hk2 : -Fin.ofNat 6 (G.deg y) = (1 : Fin 6) := by rw [hdy]; decide
      have hk3 : -Fin.ofNat 6 (G.deg u₂) = (5 : Fin 6) := by rw [hdu2]; decide
      rw [hk1, hk2, hk3] at hct
      obtain ⟨hru_fin, ha2_eq⟩ := case1b_alg (Fin.ofNat 6 r_u) _ hct.1 hct.2 (hP_norm_ge3 (-Fin.ofNat 6 r_P))
      have hru5 : r_u = 5 := by
        rcases fin_ofNat6_eq_of_lt7 hru_pos hru_lt hru_fin with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · exact h
        · cases h
      have hL2 : P.length = 2 := hP_len_eq2 (-Fin.ofNat 6 r_P) (by rw [ha2_eq]; norm_num [eNormSq])
      have hsum2 := hP_len2_sum hL2 (-Fin.ofNat 6 r_P)
      dsimp only at hsum2
      rw [hsum2] at ha2_eq
      have hcases := unitVec_add_neg1_2 ha2_eq
      have hθ_cases := hneg_ofNat_cases r_P hrP_pos hrP_lt
      rcases hθ_cases with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
      · rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [hθ] at h; cases h)
      · rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [hθ] at h; cases h)
      · rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [hθ] at h; cases h)
      · have hidx : regRotIdx G.toPlaneTri (P[0]'(by omega)) (P[1]'(by omega)) (hP.2 ⟨0, by omega⟩) (hP_reg ⟨0, by omega⟩) = 2 := by
          rcases hcases with ⟨h, _⟩ | ⟨_, h⟩
          · rw [hθ] at h; cases h
          · rw [hθ] at h
            generalize regRotIdx G.toPlaneTri (P[0]'(by omega)) (P[1]'(by omega)) (hP.2 ⟨0, by omega⟩) (hP_reg ⟨0, by omega⟩) = rr at h ⊢
            fin_cases rr <;> simp_all
        have hrot_u : T.rotVInv (P[0]'(by omega)) = d_u := by
          rw [show (P[0]'(by omega)) = d_P from rfl, ← hrP_eq,
              ← Function.iterate_succ_apply' T.rotVInv 4 d_x,
              show (4 : ℕ).succ = r_u by omega]
          exact hru_eq
        exact hno_y2 (adj_of_case1b_len2 G.toPlaneTri hdu_h (hP.2 ⟨0, by omega⟩) (h_get_last hL2) (hP_reg ⟨0, by omega⟩) hrot_u hidx)
      · omega
      · omega
  · -- Case 2: `z = u₂` (use `four_vert_path_contour_eq` on `x - u₁ - u₂ -- y`!)
    rw [hz_eq] at hP_s hd_P_v hz_ne_y hPshort
    have hdu_x_ne : d_u ≠ d_x := fun h => hu2x (by rw [← hdu_h, h, hdx_h])
    have hdP_tw_ne : d_P ≠ T.twin d_u := fun h => hd_P_h_notS (by rw [h]; unfold DartTri.head; rw [T.twin_invol, hdu_v]; simp [S])
    obtain ⟨r₁, hr1_lt, hr1_eq⟩ := h_rotVInv_trans d_x d_u (hdx_v.trans hdu_v.symm)
    obtain ⟨r₂, hr2_lt, hr2_eq⟩ := h_rotVInv_trans (T.twin d_u) d_P (hdu_h.trans hd_P_v.symm)
    rw [hdx_v, hdu1] at hr1_lt
    change r₂ < G.deg (T.head d_u) at hr2_lt; rw [hdu_h, hdu2] at hr2_lt
    have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h => hdu_x_ne (by rw [h] at hr1_eq; exact hr1_eq.symm)
    have hr2_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h => hdP_tw_ne (by rw [h] at hr2_eq; exact hr2_eq.symm)
    have hct := four_vert_path_contour_eq G u₁ u₂ x y hu12 hu1x hu1y hu2x hu2y hxy
      honly [d_x] P (h_sing_dp d_x) hP hdx_v hdx_h hP_s hP_e
      (h_sing_nod d_x) hP_nod
      (hsing_no_end d_x x (hdx_v.symm ▸ hu1x)) hP_no_end
      (h_sing_reg d_x) hP_reg
      (by intro w hw; simp only [List.map_cons, List.map_nil, List.mem_singleton, hdx_v] at hw
          rcases hw with hw1 | hw2
          · rw [hw1]; refine ⟨fun hm => ?_, hu1y⟩
            obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
            have hj' : j < P.length := by simpa using hj
            have hjeq' : T.vert (P[j]'hj') = u₁ := by simpa using hjeq
            by_cases hj0 : j = 0
            · subst hj0; exact hu12 (hjeq'.symm.trans hP_s)
            · exact hP_tail_notS_of_mem j hj' (by omega) (by rw [hjeq']; simp [S])
          · rw [hw2]; refine ⟨fun hm => ?_, hxy⟩
            obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
            have hj' : j < P.length := by simpa using hj
            have hjeq' : T.vert (P[j]'hj') = x := by simpa using hjeq
            by_cases hj0 : j = 0
            · subst hj0; exact hu2x (hP_s.symm.trans hjeq')
            · exact hP_tail_notS_of_mem j hj' (by omega) (by rw [hjeq']; simp [S]))
      d_u hdu_v hdu_h r₁ r₂ hr1_pos (by rw [hdu1]; exact hr1_lt) hr2_pos (by rw [hdu2]; exact hr2_lt) hr1_eq hr2_eq
    dsimp only at hct
    rw [hsing_sum d_x 0] at hct
    have hk1 : -Fin.ofNat 6 (G.deg x) = (1 : Fin 6) := by rw [hdx]; decide
    have hk2 : -Fin.ofNat 6 (G.deg y) = (1 : Fin 6) := by rw [hdy]; decide
    have hk_u2 : -Fin.ofNat 6 (G.deg u₂) = (5 : Fin 6) := by rw [hdu2]; decide
    rw [hk1, hk2, hk_u2] at hct
    have hn1 : eNormSq (unitVec 0) = 1 := by norm_num [unitVec, rotEis, eNormSq]
    have hnorm2 := case2_alg (unitVec 0) _ _ hn1 hct.1
    have hge3 := hP_norm_ge3 (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂)
    omega
  · -- Case 3: `z = x` (use `four_vert_path_contour_eq` on `u₂ - u₁ - x -- y`!)
    rw [hz_eq] at hP_s hd_P_v hz_ne_y hPshort
    have hdx_u_ne : d_x ≠ d_u := fun h => hu2x (by rw [← hdu_h, ← h, hdx_h])
    have hdP_tw_ne : d_P ≠ T.twin d_x := fun h => hd_P_h_notS (by rw [h]; unfold DartTri.head; rw [T.twin_invol, hdx_v]; simp [S])
    obtain ⟨r₁, hr1_lt, hr1_eq⟩ := h_rotVInv_trans d_u d_x (hdu_v.trans hdx_v.symm)
    obtain ⟨r₂, hr2_lt, hr2_eq⟩ := h_rotVInv_trans (T.twin d_x) d_P (hdx_h.trans hd_P_v.symm)
    rw [hdu_v, hdu1] at hr1_lt
    change r₂ < G.deg (T.head d_x) at hr2_lt; rw [hdx_h, hdx] at hr2_lt
    have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h => hdx_u_ne (by rw [h] at hr1_eq; exact hr1_eq.symm)
    have hr2_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h => hdP_tw_ne (by rw [h] at hr2_eq; exact hr2_eq.symm)
    have hct := four_vert_path_contour_eq G u₁ x u₂ y hu1x hu12 hu1y hu2x.symm hxy hu2y
      (fun v hv => by rcases honly v hv with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))
      [d_u] P (h_sing_dp d_u) hP hdu_v hdu_h hP_s hP_e
      (h_sing_nod d_u) hP_nod
      (hsing_no_end d_u u₂ (hdu_v.symm ▸ hu12)) hP_no_end
      (h_sing_reg d_u) hP_reg
      (by intro w hw; simp only [List.map_cons, List.map_nil, List.mem_singleton, hdu_v] at hw
          rcases hw with hw1 | hw2
          · rw [hw1]; refine ⟨fun hm => ?_, hu1y⟩
            obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
            have hj' : j < P.length := by simpa using hj
            have hjeq' : T.vert (P[j]'hj') = u₁ := by simpa using hjeq
            by_cases hj0 : j = 0
            · subst hj0; exact hu1x (hjeq'.symm.trans hP_s)
            · exact hP_tail_notS_of_mem j hj' (by omega) (by rw [hjeq']; simp [S])
          · rw [hw2]; refine ⟨fun hm => ?_, hu2y⟩
            obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
            have hj' : j < P.length := by simpa using hj
            have hjeq' : T.vert (P[j]'hj') = u₂ := by simpa using hjeq
            by_cases hj0 : j = 0
            · subst hj0; exact hu2x (hjeq'.symm.trans hP_s)
            · exact hP_tail_notS_of_mem j hj' (by omega) (by rw [hjeq']; simp [S]))
      d_x hdx_v hdx_h r₁ r₂ hr1_pos (by rw [hdu1]; exact hr1_lt) hr2_pos (by rw [hdx]; exact hr2_lt) hr1_eq hr2_eq
    dsimp only at hct
    rw [hsing_sum d_u 0] at hct
    have hk1 : -Fin.ofNat 6 (G.deg u₂) = (5 : Fin 6) := by rw [hdu2]; decide
    have hk2 : -Fin.ofNat 6 (G.deg y) = (1 : Fin 6) := by rw [hdy]; decide
    have hk_x : -Fin.ofNat 6 (G.deg x) = (1 : Fin 6) := by rw [hdx]; decide
    rw [hk1, hk2, hk_x] at hct
    have hcases3 := case3_alg (-Fin.ofNat 6 r₁) _ hct.1 hct.2 (hP_norm_ge3 (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂))
    have hr2_vals : r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 := by omega
    rcases hcases3 with ⟨hθ, ha2⟩ | ⟨hθ, ha2⟩
    · have hL2 : P.length = 2 := hP_len_eq2 _ (by rw [ha2]; norm_num [eNormSq])
      have hsum2 := hP_len2_sum hL2 (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂)
      dsimp only at hsum2; rw [hsum2] at ha2
      have h5 := (unitVec_add_2_neg2 ha2).1
      rw [hθ] at h5
      rcases hr2_vals with rfl | rfl | rfl | rfl <;> exact absurd h5 (by decide)
    · have hL2 : P.length = 2 := hP_len_eq2 _ (by rw [ha2]; norm_num [eNormSq])
      have hsum2 := hP_len2_sum hL2 (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂)
      dsimp only at hsum2; rw [hsum2] at ha2
      have h1 := (unitVec_add_0_2 ha2).1
      rw [hθ] at h1
      rcases hr2_vals with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)

/-! ### Part 4: Lemma 6.3 (`nopair`) -/

/-- **Lemma 6.3 (`nopair`)**: on any `HomotopyDiskPlane` with underlying `PhysPlane` having
4 pairwise distinct exceptional vertices `(u₁, u₂, v₁, v₂)` of degrees `(7, 7, 5, 5)`,
there MUST exist an edge between `{u₁, u₂}` and `{v₁, v₂}`! -/
theorem lemma_nopair (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂) :
    ∃ u ∈ ({u₁, u₂} : Finset V), ∃ v ∈ ({v₁, v₂} : Finset V), G.toPlaneTri.adj u v := by
  by_contra hno_ex
  push Not at hno_ex
  have hdeg_eq : ∀ w : V, G_p.deg w = G.deg w := fun w => by
    rw [PlaneTri.deg, PlaneTri.deg, hG]
  have hno_pair_p : ∀ u ∈ ({u₁, u₂} : Finset V), ∀ v ∈ ({v₁, v₂} : Finset V), ¬ G_p.toPlaneTri.adj u v := by
    intro u hu v hv; rw [← hG]; exact hno_ex u hu v hv
  obtain ⟨h12_p, d_xy, hL, hR, hor, hnx12, hny12, hnx1y1, hnx2y2, hnx1y2, hnx2y1⟩ :=
    nopair_weight_reduction G_p u₁ u₂ v₁ v₂ hu12 hv12
      (by rwa [hdeg_eq]) (by rwa [hdeg_eq]) (by rwa [hdeg_eq]) (by rwa [hdeg_eq])
      (fun w hw => honly w (by rwa [← hdeg_eq])) hno_pair_p
  set x := G_p.T.vert d_xy
  set y := G_p.T.head d_xy
  have hdeg4_p : ∀ w : V, 4 ≤ G_p.deg w := fun w => by
    by_cases h6 : G_p.deg w = 6; · omega
    rcases honly w (by rwa [← hdeg_eq]) with rfl | rfl | rfl | rfl <;> (rw [hdeg_eq]; omega)
  have hxy : x ≠ y := G_p.no_loop d_xy
  have hxv1 : x ≠ v₁ := fun h => by
    have ha := G_p.toPlaneTri.adj_vert_oppLeft d_xy; rcases ha with ⟨e, h1, h2⟩
    rw [hL] at h2; exact G_p.no_loop e (h1.trans (h.trans h2.symm))
  have hxv2 : x ≠ v₂ := fun h => by
    have ha := G_p.toPlaneTri.adj_vert_oppRight d_xy; rcases ha with ⟨e, h1, h2⟩
    rw [hR] at h2; exact G_p.no_loop e (h1.trans (h.trans h2.symm))
  have hyv1 : y ≠ v₁ := fun h => by
    have ha := G_p.toPlaneTri.adj_head_oppLeft d_xy; rcases ha with ⟨e, h1, h2⟩
    rw [hL] at h2; exact G_p.no_loop e (h1.trans (h.trans h2.symm))
  have hyv2 : y ≠ v₂ := fun h => by
    have ha := G_p.toPlaneTri.adj_head_oppRight d_xy; rcases ha with ⟨e, h1, h2⟩
    rw [hR] at h2; exact G_p.no_loop e (h1.trans (h.trans h2.symm))
  have hno_v12 : ¬ G_p.toPlaneTri.adj v₁ v₂ := by
    have := G_p.toSimplePlaneTri.not_adj_oppLeft_oppRight hdeg4_p d_xy; rwa [hL, hR] at this
  have hxv1_adj : G_p.toPlaneTri.adj x v₁ := by have := G_p.toPlaneTri.adj_vert_oppLeft d_xy; rwa [hL] at this
  have hyv1_adj : G_p.toPlaneTri.adj y v₁ := by have := G_p.toPlaneTri.adj_head_oppLeft d_xy; rwa [hL] at this
  have hxu1 : x ≠ u₁ := fun h => hno_pair_p u₁ (by simp) v₁ (by simp) (h ▸ hxv1_adj)
  have hxu2 : x ≠ u₂ := fun h => hno_pair_p u₂ (by simp) v₁ (by simp) (h ▸ hxv1_adj)
  have hyu1 : y ≠ u₁ := fun h => hno_pair_p u₁ (by simp) v₁ (by simp) (h ▸ hyv1_adj)
  have hyu2 : y ≠ u₂ := fun h => hno_pair_p u₂ (by simp) v₁ (by simp) (h ▸ hyv1_adj)
  have hdx6 : G_p.deg x = 6 := by
    by_contra hne; rcases honly x (by rwa [← hdeg_eq]) with h | h | h | h
    · exact hxu1 h
    · exact hxu2 h
    · exact hxv1 h
    · exact hxv2 h
  have hdy6 : G_p.deg y = 6 := by
    by_contra hne; rcases honly y (by rwa [← hdeg_eq]) with h | h | h | h
    · exact hyu1 h
    · exact hyu2 h
    · exact hyv1 h
    · exact hyv2 h
  have hu1v1 : u₁ ≠ v₁ := fun h => by rw [h, hdv1] at hdu1; omega
  have hu1v2 : u₁ ≠ v₂ := fun h => by rw [h, hdv2] at hdu1; omega
  have hu2v1 : u₂ ≠ v₁ := fun h => by rw [h, hdv1] at hdu2; omega
  have hu2v2 : u₂ ≠ v₂ := fun h => by rw [h, hdv2] at hdu2; omega
  -- Transport `d_xy` and flip facts to `G`:
  have hT_eq : G.T = G_p.T := congrArg PlaneTri.T hG
  have hL_G : G.toPlaneTri.oppLeft d_xy = v₁ := by rw [hG]; exact hL
  have hR_G : G.toPlaneTri.oppRight d_xy = v₂ := by rw [hG]; exact hR
  have hx_G : G.T.vert d_xy = x := by rw [hT_eq]
  have hy_G : G.T.head d_xy = y := by rw [hT_eq]
  have hdisj : G.T.twin d_xy ≠ G.T.nextF d_xy ∧ G.T.twin d_xy ≠ G.T.prevF d_xy :=
    ⟨fun h => hxv1 (by
        have h2 := congrArg G.T.head h; unfold DartTri.head at h2
        rw [G.T.twin_invol, ← G.T.vert_nextF] at h2
        exact hx_G.symm.trans (h2.trans hL_G)),
     fun h => hyv1 (by
        have h2 := congrArg G.T.vert h
        have hv1 : G.T.vert (G.T.prevF d_xy) = v₁ := hL_G
        rw [hv1] at h2; exact hy_G.symm.trans h2)⟩
  have hXY' : G.T.vert d_xy ≠ G.T.head d_xy := by rw [hx_G, hy_G]; exact hxy
  have hXU' : G.T.vert d_xy ≠ G.T.vert (G.T.prevF d_xy) := by
    change G.T.vert d_xy ≠ G.toPlaneTri.oppLeft d_xy; rw [hx_G, hL_G]; exact hxv1
  have hXW' : G.T.vert d_xy ≠ G.T.vert (G.T.prevF (G.T.twin d_xy)) := by
    change G.T.vert d_xy ≠ G.toPlaneTri.oppRight d_xy; rw [hx_G, hR_G]; exact hxv2
  have hYU' : G.T.head d_xy ≠ G.T.vert (G.T.prevF d_xy) := by
    change G.T.head d_xy ≠ G.toPlaneTri.oppLeft d_xy; rw [hy_G, hL_G]; exact hyv1
  have hYW' : G.T.head d_xy ≠ G.T.vert (G.T.prevF (G.T.twin d_xy)) := by
    change G.T.head d_xy ≠ G.toPlaneTri.oppRight d_xy; rw [hy_G, hR_G]; exact hyv2
  have hUW' : G.T.vert (G.T.prevF d_xy) ≠ G.T.vert (G.T.prevF (G.T.twin d_xy)) := by
    change G.toPlaneTri.oppLeft d_xy ≠ G.toPlaneTri.oppRight d_xy; rw [hL_G, hR_G]; exact hv12
  let G' := G.flip d_xy hdisj hXY' hXU' hXW' hYU' hYW' hUW'
  have hsimp := flip_preserves_simple_and_sigma G.toPlaneTri
    (fun w => by rw [hG]; exact hdeg4_p w)
    (fun d => by rw [hT_eq]; exact G_p.no_loop d)
    (fun d₁ d₂ h1 h2 => by rw [hT_eq] at h1 h2; exact G_p.no_parallel d₁ d₂ h1 h2)
    d_xy hXY' hXU' hXW' hYU' hYW' hUW'
    (by rw [hL_G, hR_G, hG]; exact hno_v12)
    (by rw [hx_G, hG, hdx6]; omega) (by rw [hy_G, hG, hdy6]; omega)
  dsimp only at hsimp
  have hdeg_eq_flip : ∀ w, G'.deg w = (G.toPlaneTri.flip d_xy hdisj hXY' hXU' hXW' hYU' hYW' hUW').deg w :=
    fun _ => rfl
  have hdeg_x' : G'.deg x = 5 := by
    rw [hdeg_eq_flip, ← hx_G, hsimp.2.2.2.1, hx_G, hG, hdx6]
  have hdeg_y' : G'.deg y = 5 := by
    rw [hdeg_eq_flip, ← hy_G, hsimp.2.2.2.2.1, hy_G, hG, hdy6]
  have hdeg_v1' : G'.deg v₁ = 6 := by
    rw [hdeg_eq_flip, ← hL_G, hsimp.2.2.2.2.2.1, hL_G, hdv1]
  have hdeg_v2' : G'.deg v₂ = 6 := by
    rw [hdeg_eq_flip, ← hR_G, hsimp.2.2.2.2.2.2.1, hR_G, hdv2]
  have hdeg_other' : ∀ w : V, w ≠ x → w ≠ y → w ≠ v₁ → w ≠ v₂ → G'.deg w = G.deg w := fun w h1 h2 h3 h4 =>
    hsimp.2.2.2.2.2.2.2.1 w (by rwa [hx_G]) (by rwa [hy_G]) (by rwa [hL_G]) (by rwa [hR_G])
  have hdeg_u1' : G'.deg u₁ = 7 := (hdeg_other' u₁ hxu1.symm hyu1.symm hu1v1 hu1v2).trans hdu1
  have hdeg_u2' : G'.deg u₂ = 7 := (hdeg_other' u₂ hxu2.symm hyu2.symm hu2v1 hu2v2).trans hdu2
  have honly' : ∀ w : V, G'.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = x ∨ w = y := by
    intro w hw
    by_cases hx' : w = x; · exact Or.inr (Or.inr (Or.inl hx'))
    by_cases hy' : w = y; · exact Or.inr (Or.inr (Or.inr hy'))
    by_cases hv1' : w = v₁; · exact absurd (hv1' ▸ hdeg_v1') hw
    by_cases hv2' : w = v₂; · exact absurd (hv2' ▸ hdeg_v2') hw
    rw [hdeg_other' w hx' hy' hv1' hv2'] at hw
    rcases honly w hw with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h hv1'
    · exact absurd h hv2'
  -- Exact adjacency comparison between `G'` and `G_p`:
  have hT'_tw : ∀ d, G'.T.twin d = G.T.twin d := fun _ => rfl
  have hT'_vert : ∀ d, G'.T.vert d = if d = d_xy then v₂ else if d = G.T.twin d_xy then v₁ else G.T.vert d := fun d => by
    change (if d = d_xy then G.toPlaneTri.oppRight d_xy else if d = G.T.twin d_xy then G.toPlaneTri.oppLeft d_xy else G.T.vert d) = _
    rw [hL_G, hR_G]
  have hd_ne_tw : G.T.twin d_xy ≠ d_xy := fun he =>
    hxy (by rw [← hx_G, ← hy_G]; exact congrArg G.T.vert he.symm)
  have hadj_iff : ∀ a b : V, a ≠ v₁ → a ≠ v₂ → b ≠ v₁ → b ≠ v₂ → ¬ (a = x ∧ b = y) → ¬ (a = y ∧ b = x) →
      (G'.toPlaneTri.adj a b ↔ G_p.toPlaneTri.adj a b) := by
    intro a b ha1 ha2 hb1 hb2 hne1 hne2
    have hnot_tw : ∀ d : D, G'.T.vert d = a → G'.T.head d = b → d ≠ d_xy ∧ d ≠ G.T.twin d_xy := by
      intro d hv _
      refine ⟨fun h => ha2 (by rw [← hv, h, hT'_vert, ite_eq_left rfl]),
              fun h => ha1 (by rw [← hv, h, hT'_vert, ite_eq_right hd_ne_tw, ite_eq_left rfl])⟩
    constructor
    · rintro ⟨d, hv, hh⟩
      obtain ⟨h1, h2⟩ := hnot_tw d hv hh
      have htw_ne : G.T.twin d ≠ d_xy ∧ G.T.twin d ≠ G.T.twin d_xy :=
        ⟨fun h => h2 (by rw [← h, G.T.twin_invol]),
         fun h => h1 (by have := congrArg G.T.twin h; rwa [G.T.twin_invol, G.T.twin_invol] at this)⟩
      rw [hT'_vert, ite_eq_right h1, ite_eq_right h2] at hv
      unfold DartTri.head at hh; rw [hT'_tw, hT'_vert, ite_eq_right htw_ne.1, ite_eq_right htw_ne.2] at hh
      exact ⟨d, by rw [← hT_eq]; exact hv, by rw [← hT_eq]; exact hh⟩
    · rintro ⟨d, hv, hh⟩
      rw [← hT_eq] at hv hh
      have h1 : d ≠ d_xy := fun h => hne1 ⟨by rw [← hv, h, hx_G], by rw [← hh, h, hy_G]⟩
      have h2 : d ≠ G.T.twin d_xy := fun h => hne2 ⟨by rw [← hv, h]; exact hy_G,
        by rw [← hh, h]; unfold DartTri.head; rw [G.T.twin_invol]; exact hx_G⟩
      have htw_ne : G.T.twin d ≠ d_xy ∧ G.T.twin d ≠ G.T.twin d_xy :=
        ⟨fun h => h2 (by rw [← h, G.T.twin_invol]),
         fun h => h1 (by have := congrArg G.T.twin h; rwa [G.T.twin_invol, G.T.twin_invol] at this)⟩
      exact ⟨d, by rw [hT'_vert, ite_eq_right h1, ite_eq_right h2]; exact hv,
        by unfold DartTri.head; rw [hT'_tw, hT'_vert, ite_eq_right htw_ne.1, ite_eq_right htw_ne.2]; exact hh⟩
  have hno_yx' : ¬ G'.toPlaneTri.adj y x := by
    rintro ⟨d, hv, hh⟩
    have h1 : d ≠ d_xy := fun h => hyv2 (by rw [← hv, h, hT'_vert, ite_eq_left rfl])
    have h2 : d ≠ G.T.twin d_xy := fun h => hyv1 (by
      rw [← hv, h, hT'_vert, ite_eq_right hd_ne_tw, ite_eq_left rfl])
    have htw_ne : G.T.twin d ≠ d_xy ∧ G.T.twin d ≠ G.T.twin d_xy :=
      ⟨fun h => h2 (by rw [← h, G.T.twin_invol]),
       fun h => h1 (by have := congrArg G.T.twin h; rwa [G.T.twin_invol, G.T.twin_invol] at this)⟩
    rw [hT'_vert, ite_eq_right h1, ite_eq_right h2, hT_eq] at hv
    unfold DartTri.head at hh; rw [hT'_tw, hT'_vert, ite_eq_right htw_ne.1, ite_eq_right htw_ne.2, hT_eq] at hh
    have hdeq : d = G_p.T.twin d_xy := G_p.no_parallel d (G_p.T.twin d_xy) hv (hh.trans (by unfold DartTri.head; rw [G_p.T.twin_invol]))
    exact h2 (by rw [hdeq, hT_eq])
  have hno_xy' : ¬ G'.toPlaneTri.adj x y := fun h => hno_yx' (G'.toPlaneTri.adj_symm h)
  have h12' : G'.toPlaneTri.adj u₁ u₂ :=
    (hadj_iff u₁ u₂ hu1v1 hu1v2 hu2v1 hu2v2 (fun h => hxu1 h.1.symm) (fun h => hyu1 h.1.symm)).mpr h12_p
  have h21' : G'.toPlaneTri.adj u₂ u₁ := G'.toPlaneTri.adj_symm h12'
  have hxu1_iff := hadj_iff x u₁ hxv1 hxv2 hu1v1 hu1v2 (fun h => hyu1 h.2.symm) (fun h => hxy h.1)
  have hxu2_iff := hadj_iff x u₂ hxv1 hxv2 hu2v1 hu2v2 (fun h => hyu2 h.2.symm) (fun h => hxy h.1)
  have hyu1_iff := hadj_iff y u₁ hyv1 hyv2 hu1v1 hu1v2 (fun h => hxy h.1.symm) (fun h => hxu1 h.2.symm)
  have hyu2_iff := hadj_iff y u₂ hyv1 hyv2 hu2v1 hu2v2 (fun h => hxy h.1.symm) (fun h => hxu2 h.2.symm)
  rcases hor with h | h | h | h
  · exact no_deg7755_with_single_75_and_77 G' u₁ u₂ x y
      hu12 hxu1.symm hyu1.symm hxu2.symm hyu2.symm hxy
      hdeg_u1' hdeg_u2' hdeg_x' hdeg_y' honly'
      (G'.toPlaneTri.adj_symm (hxu1_iff.mpr h)) h12'
      (fun hc => hnx12 ⟨h, hxu2_iff.mp (G'.toPlaneTri.adj_symm hc)⟩)
      (fun hc => hnx1y1 ⟨h, hyu1_iff.mp hc⟩)
      (fun hc => hnx1y2 ⟨h, hyu2_iff.mp hc⟩)
      hno_yx'
  · exact no_deg7755_with_single_75_and_77 G' u₂ u₁ x y
      hu12.symm hxu2.symm hyu2.symm hxu1.symm hyu1.symm hxy
      hdeg_u2' hdeg_u1' hdeg_x' hdeg_y' (fun w hw => by rcases honly' w hw with a | a | a | a; exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inr (Or.inr a)))
      (G'.toPlaneTri.adj_symm (hxu2_iff.mpr h)) h21'
      (fun hc => hnx12 ⟨hxu1_iff.mp (G'.toPlaneTri.adj_symm hc), h⟩)
      (fun hc => hnx2y2 ⟨h, hyu2_iff.mp hc⟩)
      (fun hc => hnx2y1 ⟨h, hyu1_iff.mp hc⟩)
      hno_yx'
  · exact no_deg7755_with_single_75_and_77 G' u₁ u₂ y x
      hu12 hyu1.symm hxu1.symm hyu2.symm hxu2.symm hxy.symm
      hdeg_u1' hdeg_u2' hdeg_y' hdeg_x' (fun w hw => by rcases honly' w hw with a | a | a | a; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr (Or.inr a)); exact Or.inr (Or.inr (Or.inl a)))
      (G'.toPlaneTri.adj_symm (hyu1_iff.mpr h)) h12'
      (fun hc => hny12 ⟨h, hyu2_iff.mp (G'.toPlaneTri.adj_symm hc)⟩)
      (fun hc => hnx1y1 ⟨hxu1_iff.mp hc, h⟩)
      (fun hc => hnx2y1 ⟨hxu2_iff.mp hc, h⟩)
      hno_xy'
  · exact no_deg7755_with_single_75_and_77 G' u₂ u₁ y x
      hu12.symm hyu2.symm hxu2.symm hyu1.symm hxu1.symm hxy.symm
      hdeg_u2' hdeg_u1' hdeg_y' hdeg_x' (fun w hw => by rcases honly' w hw with a | a | a | a; exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inr a)); exact Or.inr (Or.inr (Or.inl a)))
      (G'.toPlaneTri.adj_symm (hyu2_iff.mpr h)) h21'
      (fun hc => hny12 ⟨hyu1_iff.mp (G'.toPlaneTri.adj_symm hc), h⟩)
      (fun hc => hnx2y2 ⟨hxu2_iff.mp hc, h⟩)
      (fun hc => hnx1y2 ⟨hxu1_iff.mp hc, h⟩)
      hno_xy'

end ExcessTwoPairs

end Conjectures.ArxivProblems.TriangularMinusOneAux
