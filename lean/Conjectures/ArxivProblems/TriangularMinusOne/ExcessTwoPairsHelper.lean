import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoPairs

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.2 helpers (`ExcessTwoPairsHelper`):
- `dipole_branch_pure_translation`: a `(7, 5)` or `(5, 7)` dipole leaf attached to a
  regular-interior dart path induces a pure lattice translation of unit norm² `1`!
- `pairs_case1_disjoint`: in Lemma 6.2 (`pairs`), if a shortest path `P` from `u₂` to `v₂`
  avoids `{u₁, v₁}`, then `adj u₂ v₂`!
- `adj_of_parallel_strip_cw` / `adj_of_parallel_strip_ccw`: parallel regular strips
  between straight shortest paths imply endpoint adjacency!

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.2.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessTwoPairsHelper

variable {D V : Type*}

/-! ### Part 1: Unit translation across a `(7, 5)` / `(5, 7)` dipole branch -/

private lemma eNormSq_dipole_t (d : Fin 6) (k : Fin 6) (hk : k = 1 ∨ k = 5) :
    eNormSq (eSub (unitVec d) (rotEis k (unitVec d))) = 1 := by
  rcases hk with rfl | rfl <;> fin_cases d <;> norm_num [unitVec, rotEis, eSub, eNormSq]

/-- A single `(7, 5)` or `(5, 7)` edge `e_x : x → x'` attached at the end of a simple
regular-interior dart path `Q : w → x` produces a pure lattice translation `t : Eis` of
`eNormSq t = 1` between the two sides of `Q[0]`! -/
lemma dipole_branch_pure_translation (G : PlaneTri D V)
    {DiskD Cut : Finset D} {frame : D → DevFrame}
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hCut_tw : ∀ d ∈ Cut, G.T.twin d ∈ Cut)
    (hfr_nf : ∀ d ∈ DiskD, frame (G.T.nextF d) = stepNextF (frame d))
    (hfr_tw : ∀ d ∈ DiskD, G.T.twin d ∈ DiskD → d ∉ Cut → frame (G.T.twin d) = stepTwin (frame d))
    (Q : List D) (hQ : DartPath G.T Q)
    (hQ_reg : ∀ i : Fin (Q.length - 1), G.deg (G.T.vert (Q[i.val + 1]'(by omega))) = 6)
    (e_x : D) (hex_v : G.T.vert e_x = dartPathEnd G.T Q hQ.1)
    (hdeg_sum : (G.deg (G.T.vert e_x) = 7 ∧ G.deg (G.T.head e_x) = 5) ∨
                (G.deg (G.T.vert e_x) = 5 ∧ G.deg (G.T.head e_x) = 7))
    (hQ_in : ∀ e ∈ Q, e ∈ DiskD ∧ G.T.twin e ∈ DiskD)
    (hex_in : e_x ∈ DiskD ∧ G.T.twin e_x ∈ DiskD)
    (hex_cut : e_x ∈ Cut)
    (hQ_vert_int : ∀ i : Fin (Q.length - 1), ∀ z : D,
      G.T.vert z = G.T.vert (Q[i.val + 1]'(by omega)) → z ∈ DiskD ∧ G.T.twin z ∈ DiskD)
    (hx_int : ∀ z : D, G.T.vert z = G.T.vert e_x → z ∈ DiskD ∧ G.T.twin z ∈ DiskD)
    (hx'_int : ∀ z : D, G.T.vert z = G.T.head e_x → z ∈ DiskD ∧ G.T.twin z ∈ DiskD)
    (hQ_int_only : ∀ i : Fin (Q.length - 1), ∀ z : D,
      G.T.vert z = G.T.vert (Q[i.val + 1]'(by omega)) → z ∈ Cut →
      z = G.T.twin (Q[i.val]'(by omega)) ∨ z = Q[i.val + 1]'(by omega))
    (hx_only : ∀ z : D, G.T.vert z = G.T.vert e_x → z ∈ Cut →
      z = G.T.twin (Q.getLast hQ.1) ∨ z = e_x)
    (hx'_only : ∀ z : D, G.T.vert z = G.T.head e_x → z ∈ Cut → z = G.T.twin e_x)
    (hlast_ne_ex : G.T.twin (Q.getLast hQ.1) ≠ e_x) :
    ∃ t : Eis, eNormSq t = 1 ∧
      (frame (G.T.twin (Q[0]'(List.length_pos_of_ne_nil hQ.1)))).1 =
        eAdd (stepTwin (frame (Q[0]'(List.length_pos_of_ne_nil hQ.1)))).1 t ∧
      (frame (G.T.twin (Q[0]'(List.length_pos_of_ne_nil hQ.1)))).2 =
        (stepTwin (frame (Q[0]'(List.length_pos_of_ne_nil hQ.1)))).2 := by
  set T := G.T
  set x := T.vert e_x
  set x' := T.head e_x
  set kx : Fin 6 := -Fin.ofNat 6 (G.deg x)
  set kx' : Fin 6 := -Fin.ofNat 6 (G.deg x')
  have hkx'_cases : kx' = 1 ∨ kx' = 5 := by
    rcases hdeg_sum with ⟨_, h5⟩ | ⟨_, h7⟩
    · left; change -Fin.ofNat 6 (G.deg x') = 1; rw [h5]; decide
    · right; change -Fin.ofNat 6 (G.deg x') = 5; rw [h7]; decide
  have hkx_add : kx + kx' = 0 := by
    rcases hdeg_sum with ⟨h7, h5⟩ | ⟨h5, h7⟩
    · change -Fin.ofNat 6 (G.deg x) + -Fin.ofNat 6 (G.deg x') = 0; rw [h7, h5]; decide
    · change -Fin.ofNat 6 (G.deg x) + -Fin.ofNat 6 (G.deg x') = 0; rw [h5, h7]; decide
  have hkx_val : Fin.ofNat 6 (G.deg x) = kx' := by
    have : kx + kx' = 0 := hkx_add
    change -Fin.ofNat 6 (G.deg x) + kx' = 0 at this
    have h := congrArg (fun a => Fin.ofNat 6 (G.deg x) + a) this
    simpa [← add_assoc] using h.symm
  -- Step 1: apply `single_arm_frame_and_shoelace` to `[e_x]`:
  have hdp_ex : DartPath T [e_x] := ⟨List.cons_ne_nil _ _, fun i => by have := i.isLt; simp at this⟩
  have hreg_ex : ∀ i : Fin ([e_x].length - 1), G.deg (T.vert ([e_x][i.val + 1]'(by omega))) = 6 :=
    fun i => by have := i.isLt; simp at this
  have hArm := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hdp_ex hreg_ex
    (fun e he => by simp at he; rwa [he])
    (fun i => by have := i.isLt; simp at this)
    (fun z hz => hx'_int z hz)
    (fun i => by have := i.isLt; simp at this)
    (fun z hz hc => hx'_only z hz hc)
  have htw_ex := hArm.2.2.1 ⟨0, by simp⟩
  dsimp only at htw_ex
  have hΔ_ex : (∑ i : Fin ([e_x] : List D).length, unitVec (pathDirs G [e_x] hdp_ex hreg_ex (frame e_x).2 i)) =
      unitVec (frame e_x).2 := by
    change (∑ i : Fin 1, _) = _; rw [Fin.sum_univ_one]; rfl
  change frame (T.twin e_x) =
    (EisIso.rotAround (eAdd (frame e_x).1 (∑ i : Fin ([e_x] : List D).length,
      unitVec (pathDirs G [e_x] hdp_ex hreg_ex (frame e_x).2 i))) kx').applyFrame (stepTwin (frame e_x)) at htw_ex
  rw [hΔ_ex] at htw_ex
  -- Step 2: step around `x` from `twin Q.getLast` to `e_x` and from `twin e_x` back to `twin Q.getLast`:
  set qL := Q.getLast hQ.1
  have hqL_h : T.vert (T.twin qL) = x := hex_v.symm
  obtain ⟨r, hr_lt, hr_eq⟩ := rotVInv_trans G (T.twin qL) e_x hqL_h
  rw [hqL_h] at hr_lt
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hlast_ne_ex (by rw [h] at hr_eq; exact hr_eq)
  have hdegx_pos : 0 < G.deg x := by rcases hdeg_sum with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hnf_eq : ∀ d : D, T.nextF d = T.rotVInv (T.twin d) := fun d => by
    unfold DartTri.rotVInv; rw [T.twin_invol]
  -- Actually compute Step 2 cleanly with `rotVInv_frame_steps` directly:
  have hst1 := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF qL) (r - 1) (fun m hm => by
    have hidx : T.rotVInv^[m] (T.nextF qL) = T.rotVInv^[m + 1] (T.twin qL) := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m (T.twin qL)]
    have hv : T.vert (T.rotVInv^[m] (T.nextF qL)) = x := by rw [hidx, vert_rotVInv_iter, hqL_h]
    refine ⟨(hx_int _ hv).1, (hx_int _ hv).2, fun hc => ?_⟩
    rcases hx_only _ hv hc with h1 | h2
    · rw [hidx] at h1
      exact rotVInv_inj_lt G (T.twin qL) (by omega) (by rw [hqL_h]; omega) h1
    · rw [hidx, ← hr_eq] at h2
      have hdiff : T.rotVInv^[r - (m + 1)] (T.rotVInv^[m + 1] (T.twin qL)) = T.rotVInv^[m + 1] (T.twin qL) := by
        have : r - (m + 1) + (m + 1) = r := by omega
        rw [← Function.iterate_add_apply, this, h2]
      exact rotVInv_inj_lt G (T.rotVInv^[m + 1] (T.twin qL)) (by omega) (by rw [vert_rotVInv_iter, hqL_h]; omega) hdiff)
  have hreach1 : T.rotVInv^[r - 1] (T.nextF qL) = e_x := by
    rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (r - 1) (T.twin qL),
        show (r - 1).succ = r by omega, hr_eq]
  rw [hreach1] at hst1
  have hfr_nf_qL : frame (T.nextF qL) = stepNextF (frame qL) := hfr_nf qL (hQ_in qL (List.getLast_mem hQ.1)).1
  have hst1_pos : (frame e_x).1 = (stepTwin (frame qL)).1 := by
    rw [hst1.1, hfr_nf_qL]; rfl
  have hst1_dir : (frame e_x).2 = (stepTwin (frame qL)).2 - Fin.ofNat 6 r := by
    rw [hst1.2, hfr_nf_qL]; unfold stepNextF stepTwin; dsimp only
    have : Fin.ofNat 6 (r - 1) + 1 = Fin.ofNat 6 r := by
      ext; simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]; omega
    rw [← this, show (2 : Fin 6) = 3 - 1 by decide]; abel
  have hst2 := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin e_x)) (G.deg x - r - 1) (fun m hm => by
    have hidx : T.rotVInv^[m] (T.nextF (T.twin e_x)) = T.rotVInv^[r + m + 1] (T.twin qL) := by
      rw [hnf_eq, T.twin_invol, ← hr_eq, ← Function.iterate_succ_apply T.rotVInv m, ← Function.iterate_add_apply]
      rw [show m.succ + r = r + m + 1 by omega]
    have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin e_x))) = x := by rw [hidx, vert_rotVInv_iter, hqL_h]
    refine ⟨(hx_int _ hv).1, (hx_int _ hv).2, fun hc => ?_⟩
    rcases hx_only _ hv hc with h1 | h2
    · rw [hidx] at h1
      exact rotVInv_inj_lt G (T.twin qL) (by omega) (by rw [hqL_h]; omega) h1
    · rw [hidx, ← hr_eq] at h2
      have hsub : T.rotVInv^[m + 1] (T.rotVInv^[r] (T.twin qL)) = T.rotVInv^[r] (T.twin qL) := by
        rw [← Function.iterate_add_apply, show m + 1 + r = r + m + 1 by omega, h2]
      exact rotVInv_inj_lt G (T.rotVInv^[r] (T.twin qL)) (by omega) (by rw [vert_rotVInv_iter, hqL_h]; omega) hsub)
  have hreach2 : T.rotVInv^[G.deg x - r - 1] (T.nextF (T.twin e_x)) = T.twin qL := by
    rw [hnf_eq, T.twin_invol, ← hr_eq, ← Function.iterate_succ_apply T.rotVInv,
        ← Function.iterate_add_apply, show (G.deg x - r - 1).succ + r = G.deg (T.vert (T.twin qL)) by rw [hqL_h]; omega]
    exact rotVInv_pow_deg G (T.twin qL)
  rw [hreach2] at hst2
  have hfr_nf_tex : frame (T.nextF (T.twin e_x)) = stepNextF (frame (T.twin e_x)) := hfr_nf _ hex_in.2
  have hqL_tw_pos : (frame (T.twin qL)).1 = (stepTwin (frame (T.twin e_x))).1 := by
    rw [hst2.1, hfr_nf_tex]; rfl
  have hqL_tw_dir : (frame (T.twin qL)).2 = (stepTwin (frame (T.twin e_x))).2 - Fin.ofNat 6 (G.deg x - r) := by
    rw [hst2.2, hfr_nf_tex]; unfold stepNextF stepTwin; dsimp only
    have : Fin.ofNat 6 (G.deg x - r - 1) + 1 = Fin.ofNat 6 (G.deg x - r) := by
      ext; simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]; omega
    rw [← this, show (2 : Fin 6) = 3 - 1 by decide]; abel
  -- Compute `t := eSub (unitVec (frame e_x).2) (rotEis kx' (unitVec (frame e_x).2))`:
  set t : Eis := eSub (unitVec (frame e_x).2) (rotEis kx' (unitVec (frame e_x).2))
  refine ⟨t, eNormSq_dipole_t (frame e_x).2 kx' hkx'_cases, ?_⟩
  have hbase : (frame (T.twin qL)).1 = eAdd (stepTwin (frame qL)).1 t ∧
      (frame (T.twin qL)).2 = (stepTwin (frame qL)).2 := by
    refine ⟨?_, ?_⟩
    · rw [hqL_tw_pos, htw_ex, EisIso.applyFrame_stepTwin, stepTwin_invol]
      unfold EisIso.applyFrame EisIso.rotAround EisIso.apply; dsimp only
      rw [hst1_pos]
      dsimp only [t]
      generalize (stepTwin (frame qL)).1 = pp; generalize unitVec (frame e_x).2 = uu; generalize kx' = k0
      rcases pp with ⟨px, py⟩; rcases uu with ⟨ux, uy⟩
      fin_cases k0 <;> (ext <;> simp [eAdd, eSub, rotEis] <;> ring)
    · rw [hqL_tw_dir, htw_ex, EisIso.applyFrame_stepTwin, stepTwin_invol]
      unfold EisIso.applyFrame EisIso.rotAround; dsimp only
      rw [hst1_dir]
      have hnat : Fin.ofNat 6 (G.deg x - r) = Fin.ofNat 6 (G.deg x) - Fin.ofNat 6 r := by
        ext; simp only [Fin.val_ofNat, Fin.val_sub]; omega
      rw [hnat, hkx_val]; abel
  have hprop : ∀ k : ℕ, (hk : k < Q.length) →
      (frame (T.twin (Q[Q.length - 1 - k]'(by omega)))).1 = eAdd (stepTwin (frame (Q[Q.length - 1 - k]'(by omega)))).1 t ∧
      (frame (T.twin (Q[Q.length - 1 - k]'(by omega)))).2 = (stepTwin (frame (Q[Q.length - 1 - k]'(by omega)))).2 := by
    intro k; induction k with
    | zero =>
      intro hk
      have heq : Q[Q.length - 1 - 0]'(by omega) = qL := by dsimp only [qL]; rw [List.getLast_eq_getElem]; congr 1
      rw [heq]; exact hbase
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set i : ℕ := Q.length - 1 - (k + 1)
      have hi : i + 1 < Q.length := by omega
      have heq_next : Q.length - 1 - k = i + 1 := by omega
      have ih1 : (frame (T.twin (Q[i + 1]'hi))).1 = eAdd (stepTwin (frame (Q[i + 1]'hi))).1 t := by
        simpa [heq_next] using ih'.1
      have ih2 : (frame (T.twin (Q[i + 1]'hi))).2 = (stepTwin (frame (Q[i + 1]'hi))).2 := by
        simpa [heq_next] using ih'.2
      set e₁ := Q[i]'(by omega); set e₂ := Q[i + 1]'hi
      have hjoin : T.head e₁ = T.vert e₂ := hQ.2 ⟨i, by omega⟩
      have hdeg6 : G.deg (T.vert e₂) = 6 := hQ_reg ⟨i, by omega⟩
      have hdeg_tw6 : G.deg (T.vert (T.twin e₁)) = 6 := by change G.deg (T.head e₁) = 6; rwa [hjoin]
      set kk := regRotIdx G e₁ e₂ hjoin hdeg6
      have hk_spec : T.rotV^[kk.val] (T.twin e₁) = e₂ := regRotIdx_spec G e₁ e₂ hjoin hdeg6
      have hpow6_e1 : T.rotVInv^[6] (T.twin e₁) = T.twin e₁ := by rw [← hdeg_tw6]; exact rotVInv_pow_deg G (T.twin e₁)
      have hfwd : (frame e₂).1 = (stepTwin (frame e₁)).1 ∧ (frame e₂).2 = (frame e₁).2 + 3 + kk := by
        let r_f : ℕ := if kk.val = 0 then 5 else 5 - kk.val
        have hsf := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF e₁) r_f (fun m hm => by
          have hidx : T.rotVInv^[m] (T.nextF e₁) = T.rotVInv^[m + 1] (T.twin e₁) := by
            rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m (T.twin e₁)]
          have hv : T.vert (T.rotVInv^[m] (T.nextF e₁)) = T.vert e₂ := by
            rw [hidx, vert_rotVInv_iter]; exact hjoin
          refine ⟨(hQ_vert_int ⟨i, by omega⟩ _ hv).1, (hQ_vert_int ⟨i, by omega⟩ _ hv).2, fun hc => ?_⟩
          rcases hQ_int_only ⟨i, by omega⟩ _ hv hc with h1 | h2
          · rw [hidx] at h1
            exact rotVInv_inj_lt G (T.twin e₁) (by omega) (by rw [hdeg_tw6]; dsimp only [r_f] at hm; split_ifs at hm <;> omega) h1
          · rw [hidx] at h2
            have hne : m + 1 < 6 - kk.val := by dsimp only [r_f] at hm; split_ifs at hm <;> omega
            have hsum : T.rotVInv^[6 - kk.val] (T.twin e₁) = e₂ := by
              rw [← hk_spec]
              have hc2 : ∀ n : ℕ, ∀ w : D, T.rotV^[n] (T.rotVInv^[n] w) = w := fun n => by
                induction n with | zero => intro _; rfl | succ nn ihn =>
                  intro w; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, ihn]
              have := hc2 kk.val (T.rotVInv^[6 - kk.val] (T.twin e₁))
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt kk.isLt), hpow6_e1] at this
              exact this.symm
            change T.rotVInv^[m + 1] (T.twin e₁) = e₂ at h2
            rw [← hsum] at h2
            have hdiff := congrArg (T.rotV^[m + 1]) h2
            have hc3 : ∀ n : ℕ, ∀ w : D, T.rotV^[n] (T.rotVInv^[n] w) = w := fun n => by
              induction n with | zero => intro _; rfl | succ nn ihn =>
                intro w; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, ihn]
            have hsplit : T.rotVInv^[6 - kk.val] (T.twin e₁) = T.rotVInv^[m + 1] (T.rotVInv^[6 - kk.val - (m + 1)] (T.twin e₁)) := by
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]
            rw [hsplit, hc3, hc3] at hdiff
            exact rotVInv_inj_lt G (T.twin e₁) (by omega) (by rw [hdeg_tw6]; omega) hdiff.symm)
        have hreach_f : T.rotVInv^[r_f] (T.nextF e₁) = e₂ := by
          rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv r_f (T.twin e₁)]
          by_cases hk0 : kk.val = 0
          · have : r_f = 5 := if_pos hk0
            rw [this, hpow6_e1]; rw [hk0, Function.iterate_zero, id_eq] at hk_spec; exact hk_spec
          · have : r_f.succ = 6 - kk.val := by dsimp only [r_f]; rw [if_neg hk0]; omega
            rw [this, ← hk_spec]
            have hc3 : ∀ n : ℕ, ∀ w : D, T.rotV^[n] (T.rotVInv^[n] w) = w := fun n => by
              induction n with | zero => intro _; rfl | succ nn ihn =>
                intro w; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, ihn]
            have := hc3 kk.val (T.rotVInv^[6 - kk.val] (T.twin e₁))
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt kk.isLt), hpow6_e1] at this
            exact this.symm
        rw [hreach_f] at hsf
        have hfnf := hfr_nf e₁ (hQ_in e₁ (List.getElem_mem _)).1
        refine ⟨by rw [hsf.1, hfnf]; rfl, ?_⟩
        rw [hsf.2, hfnf]; unfold stepNextF; dsimp only
        have : (2 : Fin 6) - Fin.ofNat 6 r_f = 3 + kk := by
          dsimp only [r_f]; generalize kk = k0; fin_cases k0 <;> decide
        calc (frame e₁).2 + 2 - Fin.ofNat 6 r_f = (frame e₁).2 + (2 - Fin.ofNat 6 r_f) := by abel
          _ = (frame e₁).2 + (3 + kk) := by rw [this]
          _ = (frame e₁).2 + 3 + kk := by abel
      let r_b : ℕ := if kk.val = 0 then 5 else kk.val - 1
      have hsb := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin e₂)) r_b (fun m hm => by
        have hidx : T.rotVInv^[m] (T.nextF (T.twin e₂)) = T.rotVInv^[m + 1] e₂ := by
          rw [hnf_eq, T.twin_invol, ← Function.iterate_succ_apply T.rotVInv m e₂]
        have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin e₂))) = T.vert e₂ := by
          rw [hidx, vert_rotVInv_iter]
        refine ⟨(hQ_vert_int ⟨i, by omega⟩ _ hv).1, (hQ_vert_int ⟨i, by omega⟩ _ hv).2, fun hc => ?_⟩
        have hrot_back : T.rotVInv^[kk.val] e₂ = T.twin e₁ := by
          rw [← hk_spec]
          have hc4 : ∀ n : ℕ, ∀ w : D, T.rotVInv^[n] (T.rotV^[n] w) = w := fun n => by
            induction n with | zero => intro _; rfl | succ nn ihn =>
              intro w; rw [Function.iterate_succ_apply' T.rotV, Function.iterate_succ_apply T.rotVInv, T.rotVInv_rotV, ihn]
          exact hc4 kk.val (T.twin e₁)
        rcases hQ_int_only ⟨i, by omega⟩ _ hv hc with h1 | h2
        · by_cases hk0 : kk.val = 0
          · rw [hk0, Function.iterate_zero, id_eq] at hrot_back
            rw [hidx, ← hrot_back] at h1
            exact rotVInv_inj_lt G e₂ (by omega) (by rw [hdeg6]; dsimp only [r_b] at hm; rw [ite_eq_left hk0] at hm; omega) h1
          · rw [hidx, ← hrot_back] at h1
            have hm_lt : m + 1 < kk.val := by dsimp only [r_b] at hm; rw [ite_eq_right hk0] at hm; omega
            have hdiff := congrArg (T.rotV^[m + 1]) h1
            have hc3 : ∀ n : ℕ, ∀ w : D, T.rotV^[n] (T.rotVInv^[n] w) = w := fun n => by
              induction n with | zero => intro _; rfl | succ nn ihn =>
                intro w; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, ihn]
            have hsplit : T.rotVInv^[kk.val] e₂ = T.rotVInv^[m + 1] (T.rotVInv^[kk.val - (m + 1)] e₂) := by
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]
            rw [hsplit, hc3, hc3] at hdiff
            exact rotVInv_inj_lt G e₂ (by omega) (by rw [hdeg6]; omega) hdiff.symm
        · rw [hidx] at h2
          exact rotVInv_inj_lt G e₂ (by omega) (by rw [hdeg6]; dsimp only [r_b] at hm; split_ifs at hm <;> omega) h2)
      have hreach_b : T.rotVInv^[r_b] (T.nextF (T.twin e₂)) = T.twin e₁ := by
        rw [hnf_eq, T.twin_invol, ← Function.iterate_succ_apply T.rotVInv r_b e₂]
        have hrot_back : T.rotVInv^[kk.val] e₂ = T.twin e₁ := by
          rw [← hk_spec]
          have hc4 : ∀ n : ℕ, ∀ w : D, T.rotVInv^[n] (T.rotV^[n] w) = w := fun n => by
            induction n with | zero => intro _; rfl | succ nn ihn =>
              intro w; rw [Function.iterate_succ_apply' T.rotV, Function.iterate_succ_apply T.rotVInv, T.rotVInv_rotV, ihn]
          exact hc4 kk.val (T.twin e₁)
        by_cases hk0 : kk.val = 0
        · have : r_b = 5 := ite_eq_left hk0
          have hpow6_e2 : T.rotVInv^[6] e₂ = e₂ := by rw [← hdeg6]; exact rotVInv_pow_deg G e₂
          rw [this, hpow6_e2]; rw [hk0, Function.iterate_zero, id_eq] at hrot_back; exact hrot_back
        · have : r_b.succ = kk.val := by dsimp only [r_b]; rw [ite_eq_right hk0]; omega
          rw [this]; exact hrot_back
      rw [hreach_b] at hsb
      have hfnf_b := hfr_nf (T.twin e₂) (hQ_in e₂ (List.getElem_mem _)).2
      have hst_e2 : stepTwin (frame (T.twin e₂)) = (eAdd (frame e₂).1 t, (frame e₂).2) := by
        refine Prod.ext ?_ ?_
        · unfold stepTwin; dsimp only; rw [ih1, ih2]; unfold stepTwin; dsimp only
          have hcancel : eAdd (unitVec (frame e₂).2) (unitVec ((frame e₂).2 + 3)) = (0, 0) :=
            unitVec_opp (frame e₂).2
          generalize (frame e₂).1 = pp; generalize t = tt
          generalize unitVec (frame e₂).2 = u at hcancel ⊢
          generalize unitVec ((frame e₂).2 + 3) = v at hcancel ⊢
          rcases pp with ⟨px, py⟩; rcases tt with ⟨tx, ty⟩
          rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
          have hx0 := congrArg Prod.fst hcancel; have hy0 := congrArg Prod.snd hcancel
          simp only [eAdd] at hx0 hy0 ⊢; exact Prod.ext (by omega) (by omega)
        · unfold stepTwin; dsimp only; rw [ih2]; unfold stepTwin; dsimp only; abel
      refine ⟨?_, ?_⟩
      · rw [hsb.1, hfnf_b]; unfold stepNextF; dsimp only
        change (stepTwin (frame (T.twin e₂))).1 = _
        rw [hst_e2, hfwd.1]
      · rw [hsb.2, hfnf_b]; unfold stepNextF; dsimp only
        rw [ih2]; unfold stepTwin; dsimp only
        rw [hfwd.2]
        have h5 : (5 : Fin 6) - Fin.ofNat 6 r_b = -kk := by
          dsimp only [r_b]; generalize kk = k0; fin_cases k0 <;> decide
        calc (frame e₁).2 + 3 + kk + 3 + 2 - Fin.ofNat 6 r_b
            = (frame e₁).2 + 3 + (kk + (5 - Fin.ofNat 6 r_b)) := by
                have hnum : (3 : Fin 6) + 2 = 5 := by decide
                calc (frame e₁).2 + 3 + kk + 3 + 2 - Fin.ofNat 6 r_b
                    = (frame e₁).2 + 3 + (kk + ((3 + 2) - Fin.ofNat 6 r_b)) := by abel
                  _ = (frame e₁).2 + 3 + (kk + (5 - Fin.ofNat 6 r_b)) := by rw [hnum]
          _ = (frame e₁).2 + 3 + (kk + -kk) := by rw [h5]
          _ = (frame e₁).2 + 3 := by abel
  have h0 := hprop (Q.length - 1) (by have := List.length_pos_of_ne_nil hQ.1; omega)
  have hidx0 : Q.length - 1 - (Q.length - 1) = 0 := by omega
  simpa [hidx0] using h0

/-! ### Part 2: Parallel strip adjacency lemmas (CW and CCW) -/

private lemma rotV_three_eq_inv_three' (G : PlaneTri D V) (d : D) (hdeg : G.deg (G.T.vert d) = 6) :
    G.T.rotV^[3] d = G.T.rotVInv (G.T.rotVInv (G.T.rotVInv d)) := by
  have h6 : G.T.rotV^[6] d = d := hdeg ▸ G.rotV_pow_deg d
  have h5 : G.T.rotV^[5] d = G.T.rotVInv d := by
    have hs : G.T.rotV (G.T.rotV^[5] d) = d := by rw [← Function.iterate_succ_apply' G.T.rotV 5 d]; exact h6
    have := congrArg G.T.rotVInv hs; rwa [G.T.rotVInv_rotV] at this
  have h4 : G.T.rotV^[4] d = G.T.rotVInv (G.T.rotVInv d) := by
    have hs : G.T.rotV (G.T.rotV^[4] d) = G.T.rotVInv d := by rw [← Function.iterate_succ_apply' G.T.rotV 4 d]; exact h5
    have := congrArg G.T.rotVInv hs; rwa [G.T.rotVInv_rotV] at this
  have hs : G.T.rotV (G.T.rotV^[3] d) = G.T.rotVInv (G.T.rotVInv d) := by
    rw [← Function.iterate_succ_apply' G.T.rotV 3 d]; exact h4
  have := congrArg G.T.rotVInv hs; rwa [G.T.rotVInv_rotV] at this

private lemma rotV_four_eq_inv_two'' (G : PlaneTri D V) (d : D) (hdeg : G.deg (G.T.vert d) = 6) :
    G.T.rotV^[4] d = G.T.rotVInv (G.T.rotVInv d) := by
  have h6 : G.T.rotV^[6] d = d := hdeg ▸ G.rotV_pow_deg d
  have h5 : G.T.rotV^[5] d = G.T.rotVInv d := by
    have hs : G.T.rotV (G.T.rotV^[5] d) = d := by rw [← Function.iterate_succ_apply' G.T.rotV 5 d]; exact h6
    have := congrArg G.T.rotVInv hs; rwa [G.T.rotVInv_rotV] at this
  have hs : G.T.rotV (G.T.rotV^[4] d) = G.T.rotVInv d := by rw [← Function.iterate_succ_apply' G.T.rotV 4 d]; exact h5
  have := congrArg G.T.rotVInv hs; rwa [G.T.rotVInv_rotV] at this

/-- One step of a CW parallel regular strip:
given `rotVInv a = d` and `rotV^[4] (twin d) = b` (with `deg (head d) = 6`),
the dart `e := twin (nextF b)` goes `head a → head b`, `rotVInv e = a'` (if `rotV^[3] (twin a) = a'`),
and `rotV^[4] (twin e) = b'` (if `rotV^[3] (twin b) = b'`). -/
private lemma strip_step_cw (G : PlaneTri D V) {a d b : D}
    (hdeg_d : G.deg (G.T.head d) = 6)
    (hrot_ad : G.T.rotVInv a = d)
    (hrot_db : G.T.rotV^[4] (G.T.twin d) = b) :
    let e := G.T.twin (G.T.nextF b)
    G.T.vert e = G.T.head a ∧ G.T.head e = G.T.head b ∧
    (∀ a', G.deg (G.T.head a) = 6 → G.T.rotV^[3] (G.T.twin a) = a' → G.T.rotVInv a' = e) ∧
    (∀ b', G.deg (G.T.head b) = 6 → G.T.rotV^[3] (G.T.twin b) = b' → G.T.rotV^[4] (G.T.twin e) = b') := by
  set T := G.T
  dsimp only
  set e := T.twin (T.nextF b)
  have hdeg_twd : G.deg (T.vert (T.twin d)) = 6 := hdeg_d
  have hb_eq : b = T.nextF (T.twin (T.nextF d)) := by
    have h1 := rotV_four_eq_inv_two'' G (T.twin d) hdeg_twd
    rw [hrot_db] at h1
    have hnf : T.rotVInv (T.twin d) = T.nextF d := by unfold DartTri.rotVInv; rw [T.twin_invol]
    rw [hnf] at h1; exact h1
  have hnf_b : T.nextF b = T.nextF (T.nextF (T.twin (T.nextF d))) := by rw [hb_eq]
  have hhd_nfd : T.head (T.nextF d) = T.head a := by
    have hd_eq : T.nextF (T.twin a) = d := hrot_ad
    unfold DartTri.head; rw [← T.vert_nextF, ← hd_eq, T.nextF_cube]
  have he_v : T.vert e = T.head a := by
    dsimp only [e]; change T.head (T.nextF b) = T.head a
    unfold DartTri.head; rw [← T.vert_nextF, hnf_b, T.nextF_cube]; exact hhd_nfd
  have he_h : T.head e = T.head b := by
    dsimp only [e]; unfold DartTri.head; rw [T.twin_invol, T.vert_nextF]
  refine ⟨he_v, he_h, ?_, ?_⟩
  · intro a' _ ha'
    have hstep1 : T.rotV (T.twin a) = T.twin (T.nextF d) := by
      unfold DartTri.rotV DartTri.prevF
      change T.twin (T.nextF (T.rotVInv a)) = T.twin (T.nextF d); rw [hrot_ad]
    have hstep2 : T.rotV (T.twin (T.nextF d)) = e := by
      unfold DartTri.rotV; dsimp only [e]; congr 1
      unfold DartTri.prevF; rw [← hb_eq]
    have ha'_eq : a' = T.rotV e := by
      rw [← ha']; change T.rotV (T.rotV (T.rotV (T.twin a))) = T.rotV e
      rw [hstep1, hstep2]
    rw [ha'_eq, T.rotVInv_rotV]
  · intro b' _ hb'
    have htw_e : T.twin e = T.nextF b := T.twin_invol _
    have h1 : T.rotV (T.twin e) = T.twin b := by
      rw [htw_e]; unfold DartTri.rotV; rw [T.prevF_nextF]
    change T.rotV (T.rotV (T.rotV (T.rotV (T.twin e)))) = b'
    rw [h1]; exact hb'

/-- **CW Parallel Strip Adjacency Theorem**: if `A` and `B` are straight shortest-like
regular-interior dart paths with `B.length = A.length + 1`, `rotVInv A[0] = B[0]`, and `B`
makes one CW `+1` turn (`regRotIdx = 4`) at step `0`, then `adj (end B) (end A)`! -/
theorem adj_of_parallel_strip_cw (G : PlaneTri D V) (A B : List D)
    (hA : DartPath G.T A) (hB : DartPath G.T B)
    (hA_reg : ∀ i : Fin (A.length - 1), G.deg (G.T.vert (A[i.val + 1]'(by omega))) = 6)
    (hB_reg : ∀ i : Fin (B.length - 1), G.deg (G.T.vert (B[i.val + 1]'(by omega))) = 6)
    (hB_len : B.length = A.length + 1)
    (hrot0 : G.T.rotVInv (A[0]'(List.length_pos_of_ne_nil hA.1)) = B[0]'(List.length_pos_of_ne_nil hB.1))
    (hA_straight : ∀ i : Fin (A.length - 1),
      regRotIdx G (A[i.val]'(by omega)) (A[i.val + 1]'(by omega)) (hA.2 i) (hA_reg i) = 3)
    (hB_turn0 : regRotIdx G (B[0]'(List.length_pos_of_ne_nil hB.1)) (B[1]'(by rw [hB_len]; have := List.length_pos_of_ne_nil hA.1; omega))
      (hB.2 ⟨0, by rw [hB_len]; have := List.length_pos_of_ne_nil hA.1; omega⟩)
      (hB_reg ⟨0, by rw [hB_len]; have := List.length_pos_of_ne_nil hA.1; omega⟩) = 4)
    (hB_straight : ∀ i : Fin (A.length - 1),
      regRotIdx G (B[i.val + 1]'(by omega)) (B[i.val + 2]'(by omega))
        (hB.2 ⟨i.val + 1, by omega⟩) (hB_reg ⟨i.val + 1, by omega⟩) = 3) :
    G.adj (dartPathEnd G.T B hB.1) (dartPathEnd G.T A hA.1) := by
  have hinv : ∀ t : ℕ, (ht : t < A.length) →
      ∃ d : D, G.deg (G.T.head d) = 6 ∧ G.T.rotVInv (A[t]'ht) = d ∧
        G.T.rotV^[4] (G.T.twin d) = B[t + 1]'(by omega) := by
    intro t; induction t with
    | zero =>
      intro ht
      refine ⟨B[0]'(by omega), ?_, hrot0, ?_⟩
      · rw [hB.2 ⟨0, by omega⟩]; exact hB_reg ⟨0, by omega⟩
      · have hsp := regRotIdx_spec G (B[0]'(by omega)) (B[1]'(by omega)) (hB.2 ⟨0, by omega⟩) (hB_reg ⟨0, by omega⟩)
        rw [hB_turn0, show (4 : Fin 6).val = 4 by rfl] at hsp; exact hsp
    | succ t ih =>
      intro ht
      obtain ⟨d, hdeg_d, hrot_ad, hrot_db⟩ := ih (by omega)
      have hst := strip_step_cw G hdeg_d hrot_ad hrot_db
      set e := G.T.twin (G.T.nextF (B[t + 1]'(by omega)))
      have hdeg_a : G.deg (G.T.head (A[t]'(by omega))) = 6 := by
        rw [hA.2 ⟨t, by omega⟩]; exact hA_reg ⟨t, by omega⟩
      have hdeg_b : G.deg (G.T.head (B[t + 1]'(by omega))) = 6 := by
        rw [hB.2 ⟨t + 1, by omega⟩]; exact hB_reg ⟨t + 1, by omega⟩
      have ha_sp := regRotIdx_spec G (A[t]'(by omega)) (A[t + 1]'ht) (hA.2 ⟨t, by omega⟩) (hA_reg ⟨t, by omega⟩)
      rw [hA_straight ⟨t, by omega⟩, show (3 : Fin 6).val = 3 by rfl] at ha_sp
      have hb_sp := regRotIdx_spec G (B[t + 1]'(by omega)) (B[t + 2]'(by omega))
        (hB.2 ⟨t + 1, by omega⟩) (hB_reg ⟨t + 1, by omega⟩)
      rw [hB_straight ⟨t, by omega⟩, show (3 : Fin 6).val = 3 by rfl] at hb_sp
      refine ⟨e, ?_, hst.2.2.1 _ hdeg_a ha_sp, hst.2.2.2 _ hdeg_b hb_sp⟩
      rw [hst.2.1]; exact hdeg_b
  have hApos : 0 < A.length := List.length_pos_of_ne_nil hA.1
  obtain ⟨d, hdeg_d, hrot_ad, hrot_db⟩ := hinv (A.length - 1) (by omega)
  have hst := strip_step_cw G hdeg_d hrot_ad hrot_db
  refine ⟨G.T.twin (G.T.twin (G.T.nextF (B[A.length - 1 + 1]'(by omega)))), ?_, ?_⟩
  · change G.T.head (G.T.twin (G.T.nextF (B[A.length - 1 + 1]'(by omega)))) = dartPathEnd G.T B hB.1
    rw [hst.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
  · unfold DartTri.head; rw [G.T.twin_invol]
    rw [hst.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]

/-- One step of a CCW parallel regular strip (exact mirror of `strip_step_cw`). -/
private lemma strip_step_ccw (G : PlaneTri D V) {a d b : D}
    (_hdeg_d : G.deg (G.T.head d) = 6)
    (hrot_da : G.T.rotVInv d = a)
    (hrot_db : G.T.rotV^[2] (G.T.twin d) = b) :
    let q := G.T.rotV (G.T.twin d)
    let e := G.T.nextF q
    G.T.vert e = G.T.head a ∧ G.T.head e = G.T.head b ∧
    (∀ a', G.deg (G.T.head a) = 6 → G.T.rotV^[3] (G.T.twin a) = a' → G.T.rotVInv e = a') ∧
    (∀ b', G.deg (G.T.head b) = 6 → G.T.rotV^[3] (G.T.twin b) = b' → G.T.rotV^[2] (G.T.twin e) = b') := by
  set T := G.T
  dsimp only
  set q := T.rotV (T.twin d)
  set e := T.nextF q
  have hpf_twd : T.prevF (T.twin d) = T.nextF a := by
    have ha_eq : T.nextF (T.twin d) = a := hrot_da
    unfold DartTri.prevF; rw [ha_eq]
  have hq_eq : q = T.twin (T.prevF (T.twin d)) := rfl
  have hq_h : T.head q = T.head a := by
    rw [hq_eq]; unfold DartTri.head; rw [T.twin_invol, hpf_twd, T.vert_nextF]
  have hnf_twb : T.nextF (T.twin b) = q := by
    change T.rotVInv b = q; rw [← hrot_db]; exact T.rotVInv_rotV q
  have he_v : T.vert e = T.head a := (T.vert_nextF q).trans hq_h
  have he_h : T.head e = T.head b := by
    dsimp only [e]; unfold DartTri.head
    rw [← T.vert_nextF, show T.nextF q = T.nextF (T.nextF (T.twin b)) by rw [hnf_twb], T.nextF_cube]
  refine ⟨he_v, he_h, ?_, ?_⟩
  · intro a' hdeg_a ha'
    have h1 := rotV_three_eq_inv_three' G (T.twin a) hdeg_a
    rw [ha'] at h1
    have hrot1 : T.rotVInv (T.twin a) = T.nextF a := by unfold DartTri.rotVInv; rw [T.twin_invol]
    have hrot2 : T.rotVInv (T.nextF a) = e := by
      unfold DartTri.rotVInv; rw [← hpf_twd, ← hq_eq]
    rw [h1, hrot1, hrot2]
  · intro b' _ hb'
    have hstep_b : T.rotV (T.twin b) = T.twin e := by
      unfold DartTri.rotV; unfold DartTri.prevF; rw [hnf_twb]
    rw [← hb']; change T.rotV (T.rotV (T.twin e)) = T.rotV (T.rotV (T.rotV (T.twin b)))
    rw [hstep_b]

/-- **CCW Parallel Strip Adjacency Theorem** (exact mirror of `adj_of_parallel_strip_cw`). -/
theorem adj_of_parallel_strip_ccw (G : PlaneTri D V) (A B : List D)
    (hA : DartPath G.T A) (hB : DartPath G.T B)
    (hA_reg : ∀ i : Fin (A.length - 1), G.deg (G.T.vert (A[i.val + 1]'(by omega))) = 6)
    (hB_reg : ∀ i : Fin (B.length - 1), G.deg (G.T.vert (B[i.val + 1]'(by omega))) = 6)
    (hB_len : B.length = A.length + 1)
    (hrot0 : G.T.rotVInv (B[0]'(List.length_pos_of_ne_nil hB.1)) = A[0]'(List.length_pos_of_ne_nil hA.1))
    (hA_straight : ∀ i : Fin (A.length - 1),
      regRotIdx G (A[i.val]'(by omega)) (A[i.val + 1]'(by omega)) (hA.2 i) (hA_reg i) = 3)
    (hB_turn0 : regRotIdx G (B[0]'(List.length_pos_of_ne_nil hB.1)) (B[1]'(by rw [hB_len]; have := List.length_pos_of_ne_nil hA.1; omega))
      (hB.2 ⟨0, by rw [hB_len]; have := List.length_pos_of_ne_nil hA.1; omega⟩)
      (hB_reg ⟨0, by rw [hB_len]; have := List.length_pos_of_ne_nil hA.1; omega⟩) = 2)
    (hB_straight : ∀ i : Fin (A.length - 1),
      regRotIdx G (B[i.val + 1]'(by omega)) (B[i.val + 2]'(by omega))
        (hB.2 ⟨i.val + 1, by omega⟩) (hB_reg ⟨i.val + 1, by omega⟩) = 3) :
    G.adj (dartPathEnd G.T B hB.1) (dartPathEnd G.T A hA.1) := by
  have hinv : ∀ t : ℕ, (ht : t < A.length) →
      ∃ d : D, G.deg (G.T.head d) = 6 ∧ G.T.rotVInv d = A[t]'ht ∧
        G.T.rotV^[2] (G.T.twin d) = B[t + 1]'(by omega) := by
    intro t; induction t with
    | zero =>
      intro ht
      refine ⟨B[0]'(by omega), ?_, hrot0, ?_⟩
      · rw [hB.2 ⟨0, by omega⟩]; exact hB_reg ⟨0, by omega⟩
      · have hsp := regRotIdx_spec G (B[0]'(by omega)) (B[1]'(by omega)) (hB.2 ⟨0, by omega⟩) (hB_reg ⟨0, by omega⟩)
        rw [hB_turn0, show (2 : Fin 6).val = 2 by rfl] at hsp; exact hsp
    | succ t ih =>
      intro ht
      obtain ⟨d, hdeg_d, hrot_da, hrot_db⟩ := ih (by omega)
      have hst := strip_step_ccw G hdeg_d hrot_da hrot_db
      set e := G.T.nextF (G.T.rotV (G.T.twin d))
      have hdeg_a : G.deg (G.T.head (A[t]'(by omega))) = 6 := by
        rw [hA.2 ⟨t, by omega⟩]; exact hA_reg ⟨t, by omega⟩
      have hdeg_b : G.deg (G.T.head (B[t + 1]'(by omega))) = 6 := by
        rw [hB.2 ⟨t + 1, by omega⟩]; exact hB_reg ⟨t + 1, by omega⟩
      have ha_sp := regRotIdx_spec G (A[t]'(by omega)) (A[t + 1]'ht) (hA.2 ⟨t, by omega⟩) (hA_reg ⟨t, by omega⟩)
      rw [hA_straight ⟨t, by omega⟩, show (3 : Fin 6).val = 3 by rfl] at ha_sp
      have hb_sp := regRotIdx_spec G (B[t + 1]'(by omega)) (B[t + 2]'(by omega))
        (hB.2 ⟨t + 1, by omega⟩) (hB_reg ⟨t + 1, by omega⟩)
      rw [hB_straight ⟨t, by omega⟩, show (3 : Fin 6).val = 3 by rfl] at hb_sp
      refine ⟨e, ?_, hst.2.2.1 _ hdeg_a ha_sp, hst.2.2.2 _ hdeg_b hb_sp⟩
      rw [hst.2.1]; exact hdeg_b
  have hApos : 0 < A.length := List.length_pos_of_ne_nil hA.1
  obtain ⟨d, hdeg_d, hrot_da, hrot_db⟩ := hinv (A.length - 1) (by omega)
  have hst := strip_step_ccw G hdeg_d hrot_da hrot_db
  refine G.adj_symm ⟨G.T.nextF (G.T.rotV (G.T.twin d)), ?_, ?_⟩
  · rw [hst.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]
  · rw [hst.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega

end ExcessTwoPairsHelper

end Conjectures.ArxivProblems.TriangularMinusOneAux
