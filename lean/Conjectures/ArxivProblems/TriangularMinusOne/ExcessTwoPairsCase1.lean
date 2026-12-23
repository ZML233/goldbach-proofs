import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoPairsHelper

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.2 (`ExcessTwoPairsCase1`):
- `pairs_case1_disjoint`: in Lemma 6.2 (`pairs`), if a shortest path `P` from `u₂` to `v₂`
  avoids the `(7, 5)` pair `{u₁, v₁}`, then `adj u₂ v₂`!

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.2.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessTwoPairsCase1

variable {D V : Type*}

/-! ### Part 1: Standalone Eisenstein algebra & CW-gap stepping helpers -/

private lemma eNormSq_eSub_rotEis1 (a : Eis) : eNormSq (eSub a (rotEis 1 a)) = eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eSub, rotEis, eNormSq]; ring

private lemma eNormSq_eSub_rotEis5 (a : Eis) : eNormSq (eSub a (rotEis 5 a)) = eNormSq a := by
  rcases a with ⟨x, y⟩; simp [eSub, rotEis, eNormSq]; ring

private lemma eNormSq_of_eAdd_eq_zero {u v : Eis} (h : eAdd u v = (0, 0)) : eNormSq u = eNormSq v := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
  simp only [eAdd] at hx hy
  have h1 : ux = -vx := by omega
  have h2 : uy = -vy := by omega
  subst h1; subst h2; simp [eNormSq]

private lemma pairs_case1_alg_end (α : Fin 6) (p Δ t : Eis) (k : Fin 6) (hk : k = 1 ∨ k = 5)
    (h : p = eAdd (eAdd p (rotEis α (eSub Δ (rotEis k Δ)))) t) (ht : eNormSq t = 1) :
    eNormSq Δ = 1 := by
  have h0 : eAdd (rotEis α (eSub Δ (rotEis k Δ))) t = (0, 0) := by
    generalize rotEis α (eSub Δ (rotEis k Δ)) = u at h ⊢
    rcases p with ⟨px, py⟩; rcases u with ⟨ux, uy⟩; rcases t with ⟨tx, ty⟩
    have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
    simp only [eAdd] at hx hy ⊢; exact Prod.ext (by omega) (by omega)
  have h1 := eNormSq_of_eAdd_eq_zero h0
  rw [ht, eNormSq_rotEis] at h1
  rcases hk with rfl | rfl
  · rwa [eNormSq_eSub_rotEis1] at h1
  · rwa [eNormSq_eSub_rotEis5] at h1

private lemma pairs_case1_alg_mid (α : Fin 6) (p a₁ a₂ t : Eis)
    (h : p = eAdd (eAdd (eAdd p (rotEis α (eSub a₁ (rotEis 5 a₁))))
      (rotEis (α + 5) (eSub a₂ (rotEis 1 a₂)))) t) (ht : eNormSq t = 1) :
    eNormSq (eSub a₂ a₁) = 1 := by
  have h0 : eAdd (rotEis α (eAdd (eSub a₁ (rotEis 5 a₁))
      (rotEis 5 (eSub a₂ (rotEis 1 a₂))))) t = (0, 0) := by
    rw [rotEis_eAdd, rotEis_add]
    generalize rotEis α (eSub a₁ (rotEis 5 a₁)) = u at h ⊢
    generalize rotEis (α + 5) (eSub a₂ (rotEis 1 a₂)) = v at h ⊢
    rcases p with ⟨px, py⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩; rcases t with ⟨tx, ty⟩
    have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
    simp only [eAdd] at hx hy ⊢; exact Prod.ext (by omega) (by omega)
  have h1 := eNormSq_of_eAdd_eq_zero h0
  rw [ht, eNormSq_rotEis] at h1
  have hcomb : eNormSq (eAdd (eSub a₁ (rotEis 5 a₁)) (rotEis 5 (eSub a₂ (rotEis 1 a₂)))) =
      eNormSq (eSub a₂ a₁) := by
    rcases a₁ with ⟨x1, y1⟩; rcases a₂ with ⟨x2, y2⟩
    simp [eAdd, eSub, rotEis, eNormSq]; ring
  rwa [hcomb] at h1

private lemma frame_step_cw_gap (G : PlaneTri D V) {DiskD Cut : Finset D} {frame : D → DevFrame}
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hCut_tw : ∀ d ∈ Cut, G.T.twin d ∈ Cut)
    (hfr_nf : ∀ d ∈ DiskD, frame (G.T.nextF d) = stepNextF (frame d))
    (hfr_tw : ∀ d ∈ DiskD, G.T.twin d ∈ DiskD → d ∉ Cut → frame (G.T.twin d) = stepTwin (frame d))
    {d₁ d₂ : D} {r : ℕ} (hr0 : 0 < r) (hr_lt : r < G.deg (G.T.vert (G.T.twin d₁)))
    (hreach : G.T.rotVInv^[r] (G.T.twin d₁) = d₂)
    (hd1_in : d₁ ∈ DiskD)
    (hv_int : ∀ z : D, G.T.vert z = G.T.vert (G.T.twin d₁) → z ∈ DiskD ∧ G.T.twin z ∈ DiskD)
    (huncut : ∀ m, 0 < m → m < r → G.T.rotVInv^[m] (G.T.twin d₁) ∉ Cut) :
    (frame d₂).1 = (stepTwin (frame d₁)).1 ∧
    (frame d₂).2 = (stepTwin (frame d₁)).2 - Fin.ofNat 6 r := by
  set T := G.T
  have hnf_eq : T.nextF d₁ = T.rotVInv (T.twin d₁) := by unfold DartTri.rotVInv; rw [T.twin_invol]
  have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF d₁) (r - 1) (fun m hm => by
    have hidx : T.rotVInv^[m] (T.nextF d₁) = T.rotVInv^[m + 1] (T.twin d₁) := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m (T.twin d₁)]
    have hv : T.vert (T.rotVInv^[m] (T.nextF d₁)) = T.vert (T.twin d₁) := by rw [hidx, vert_rotVInv_iter]
    exact ⟨(hv_int _ hv).1, (hv_int _ hv).2, by rw [hidx]; exact huncut (m + 1) (by omega) (by omega)⟩)
  have hr_eq : T.rotVInv^[r - 1] (T.nextF d₁) = d₂ := by
    rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (r - 1) (T.twin d₁),
        show (r - 1).succ = r by omega, hreach]
  rw [hr_eq] at hst
  have hfnf := hfr_nf d₁ hd1_in
  refine ⟨by rw [hst.1, hfnf]; rfl, ?_⟩
  rw [hst.2, hfnf]; unfold stepNextF stepTwin; dsimp only
  have hnat : Fin.ofNat 6 (r - 1) + 1 = Fin.ofNat 6 r := by
    ext; simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]; omega
  rw [← hnat, show (2 : Fin 6) = 3 - 1 by decide]; abel

/-! ### Part 2: Global shortest path from a 2-element set to a nonempty finset -/

private lemma shortest_path_from_pair_to_finset (G : HomotopyDiskPlane D V) {S : Finset V}
    (hS : S.Nonempty) {a b : V} (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) :
    ∃ (x x' w : V) (Q : List D),
      ((x = a ∧ x' = b) ∨ (x = b ∧ x' = a)) ∧
      w ∈ S ∧ IsShortestDartPath G.T x w Q ∧
      (∀ e ∈ Q, G.T.vert e ∉ S) ∧ (∀ e ∈ Q, G.T.vert e ≠ x') := by
  have hex : ∀ (p : V × V), p ∈ ({a, b} : Finset V) ×ˢ S →
      ∃ Q : List D, IsShortestDartPath G.T p.1 p.2 Q := fun p hp => by
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    refine exists_shortest_path_of_homotopy G fun heq => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 <;> [exact ha (h1 ▸ heq ▸ h2); exact hb (h1 ▸ heq ▸ h2)]
  let dist (p : V × V) : ℕ :=
    if h : p ∈ ({a, b} : Finset V) ×ˢ S then (hex p h).choose.length else 0
  have hne : (({a, b} : Finset V) ×ˢ S).Nonempty := ⟨(a, hS.choose), Finset.mem_product.mpr ⟨by simp, hS.choose_spec⟩⟩
  obtain ⟨⟨x, w⟩, hxw, hmin⟩ := Finset.exists_min_image (({a, b} : Finset V) ×ˢ S) dist hne
  rcases Finset.mem_product.mp hxw with ⟨hx_in, hw_in⟩
  let Q := (hex (x, w) hxw).choose
  have hQ : IsShortestDartPath G.T x w Q := (hex (x, w) hxw).choose_spec
  let x' := if x = a then b else a
  have hpair : (x = a ∧ x' = b) ∨ (x = b ∧ x' = a) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with rfl | rfl
    · left; exact ⟨rfl, ite_eq_left rfl⟩
    · right; exact ⟨rfl, ite_eq_right hab.symm⟩
  have hmin_len : ∀ (y : V), y ∈ ({a, b} : Finset V) → ∀ (z : V), z ∈ S →
      ∀ (R : List D), ∀ hR : DartPath G.T R, dartPathStart G.T R hR.1 = y → dartPathEnd G.T R hR.1 = z →
      Q.length ≤ R.length := by
    intro y hy z hz R hR hRs hRe
    have hyz : (y, z) ∈ ({a, b} : Finset V) ×ˢ S := Finset.mem_product.mpr ⟨hy, hz⟩
    have hle := hmin (y, z) hyz
    simp only [dist, hyz, hxw, ↓reduceDIte] at hle
    exact hle.trans ((hex (y, z) hyz).choose_spec.2.2.2 R hR hRs hRe)
  refine ⟨x, x', w, Q, hpair, hw_in, hQ, ?_, ?_⟩
  · intro e he heS
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    by_cases hj0 : j = 0
    · subst hj0
      have hxS : x ∈ S := by rw [← hQ.2.1]; exact heS
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ha hxS; exact hb hxS
    · set L := Q.take j
      have hLlen : L.length = j := by simp [L]; omega
      have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hLlen; omega
      have hLdp : DartPath G.T L := ⟨hLne, fun ⟨t, ht⟩ => by
        dsimp only; simp only [L, List.getElem_take]; exact hQ.1.2 ⟨t, by omega⟩⟩
      have hLs : dartPathStart G.T L hLne = x := by unfold dartPathStart; rw [← hQ.2.1]; unfold dartPathStart; simp [L]
      have hLe : dartPathEnd G.T L hLne = G.T.vert (Q[j]'hj) := by
        unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take]
        have hlen : (Q.take j).length - 1 = j - 1 := by rw [List.length_take]; omega
        simp only [hlen]; have h1 := hQ.1.2 ⟨j - 1, by omega⟩; dsimp only at h1
        exact h1.trans (by congr 2; omega)
      have hle := hmin_len x hx_in (G.T.vert (Q[j]'hj)) heS L hLdp hLs hLe
      omega
  · intro e he hve
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by
      subst h; have : x = x' := hQ.2.1.symm.trans hve
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (h1.symm.trans (this.trans h2))
      · exact hab (h2.symm.trans (this.symm.trans h1))
    set R := Q.drop j
    have hRlen : R.length = Q.length - j := List.length_drop
    have hRne : R ≠ [] := by intro h; rw [h, List.length_nil] at hRlen; omega
    have hRdp : DartPath G.T R := ⟨hRne, fun ⟨t, ht⟩ => by
      dsimp only; simp only [R, List.getElem_drop]
      have : j + (t + 1) = (j + t) + 1 := by omega
      simp only [this]; exact hQ.1.2 ⟨j + t, by omega⟩⟩
    have hRs : dartPathStart G.T R hRne = x' := by unfold dartPathStart; simp [R, hve]
    have hRe : dartPathEnd G.T R hRne = w := by
      unfold dartPathEnd; rw [← hQ.2.2.1]; unfold dartPathEnd
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp only [R, List.getElem_drop]; congr 2; rw [List.length_drop]; omega
    have hx'_in : x' ∈ ({a, b} : Finset V) := by
      rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> simp
    have hle := hmin_len x' hx'_in w hw_in R hRdp hRs hRe
    omega

/-- Helper: when a pure-translation branch `q0` (with unit vector `t`, `eNormSq t = 1`) meets a
single arm `R : w → z` (`G.deg w + G.deg z = 12`, `G.deg z ∈ {5, 7}`) at `w`, the developed
displacement `Δ_R` of `R` has `eNormSq Δ_R = 1`! -/
private lemma end_branch_eNormSq_one (G : PlaneTri D V) {DiskD Cut : Finset D} {frame : D → DevFrame}
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hCut_tw : ∀ d ∈ Cut, G.T.twin d ∈ Cut)
    (hfr_nf : ∀ d ∈ DiskD, frame (G.T.nextF d) = stepNextF (frame d))
    (hfr_tw : ∀ d ∈ DiskD, G.T.twin d ∈ DiskD → d ∉ Cut → frame (G.T.twin d) = stepTwin (frame d))
    {w z : V} {R : List D} (hR : DartPath G.T R)
    (hR_s : dartPathStart G.T R hR.1 = w) (hR_e : dartPathEnd G.T R hR.1 = z)
    (hR_reg : ∀ i : Fin (R.length - 1), G.deg (G.T.vert (R[i.val + 1]'(by omega))) = 6)
    (hR_in : ∀ e ∈ R, e ∈ DiskD ∧ G.T.twin e ∈ DiskD)
    (hR_vert_int : ∀ i : Fin (R.length - 1), ∀ d : D,
      G.T.vert d = G.T.vert (R[i.val + 1]'(by omega)) → d ∈ DiskD ∧ G.T.twin d ∈ DiskD)
    (hw_int : ∀ d : D, G.T.vert d = w → d ∈ DiskD ∧ G.T.twin d ∈ DiskD)
    (hz_int : ∀ d : D, G.T.vert d = z → d ∈ DiskD ∧ G.T.twin d ∈ DiskD)
    (hR_int_only : ∀ i : Fin (R.length - 1), ∀ d : D,
      G.T.vert d = G.T.vert (R[i.val + 1]'(by omega)) → d ∈ Cut →
      d = G.T.twin (R[i.val]'(by omega)) ∨ d = R[i.val + 1]'(by omega))
    {q0 : D}
    (hw_only : ∀ d : D, d ∈ Cut → G.T.vert d = w → d = q0 ∨ d = R[0]'(List.length_pos_of_ne_nil hR.1))
    (hz_only : ∀ d : D, G.T.vert d = z → d ∈ Cut → d = G.T.twin (R.getLast hR.1))
    (hq0_v : G.T.vert q0 = w) (hq0_in : q0 ∈ DiskD ∧ G.T.twin q0 ∈ DiskD)
    (hq0_ne_r0 : q0 ≠ R[0]'(List.length_pos_of_ne_nil hR.1))
    (hdeg_pair : (G.deg w = 7 ∧ G.deg z = 5) ∨ (G.deg w = 5 ∧ G.deg z = 7))
    {t : Eis} (ht_norm : eNormSq t = 1)
    (ht_pos : (frame (G.T.twin q0)).1 = eAdd (stepTwin (frame q0)).1 t)
    (ht_dir : (frame (G.T.twin q0)).2 = (stepTwin (frame q0)).2) :
    eNormSq (∑ i : Fin R.length, unitVec (pathDirs G R hR hR_reg (frame (R[0]'(List.length_pos_of_ne_nil hR.1))).2 i)) = 1 := by
  set T := G.T
  set r0 := R[0]'(List.length_pos_of_ne_nil hR.1)
  have hArm := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hR hR_reg hR_in hR_vert_int
    (fun d hd => hz_int d (hd.trans hR_e)) hR_int_only (fun d hd hc => hz_only d (hd.trans hR_e) hc)
  have htw_r0 := hArm.2.2.1 ⟨0, List.length_pos_of_ne_nil hR.1⟩
  dsimp only at htw_r0
  set Δ := ∑ i : Fin R.length, unitVec (pathDirs G R hR hR_reg (frame r0).2 i)
  set kz : Fin 6 := -Fin.ofNat 6 (G.deg z)
  have hkz : kz = 1 ∨ kz = 5 := by
    rcases hdeg_pair with ⟨_, h5⟩ | ⟨_, h7⟩
    · left; change -Fin.ofNat 6 (G.deg z) = 1; rw [h5]; decide
    · right; change -Fin.ofNat 6 (G.deg z) = 5; rw [h7]; decide
  have hdeg_pos : 0 < G.deg w := by rcases hdeg_pair with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨r, hr_lt, hr_eq⟩ := rotVInv_trans G q0 r0 (hq0_v.trans hR_s.symm)
  rw [hq0_v] at hr_lt
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hq0_ne_r0 (by rw [h] at hr_eq; exact hr_eq)
  have hst1 := frame_step_cw_gap G hD_nf hCut_tw hfr_nf hfr_tw (d₁ := T.twin q0) (d₂ := r0) (r := r)
    hr_pos (by rw [T.twin_invol, hq0_v]; exact hr_lt) (by rwa [T.twin_invol]) hq0_in.2
    (fun d hd => hw_int d (hd.trans (by rw [T.twin_invol, hq0_v])))
    (fun k hk1 hk2 hc => by
      rw [T.twin_invol] at hc
      have hv : T.vert (T.rotVInv^[k] q0) = w := by rw [vert_rotVInv_iter, hq0_v]
      rcases hw_only _ hc hv with h1 | h2
      · exact rotVInv_inj_lt G q0 hk1 (by rw [hq0_v]; exact lt_trans hk2 hr_lt) h1
      · rw [← hr_eq] at h2
        have hd : T.rotVInv^[r - k] (T.rotVInv^[k] q0) = T.rotVInv^[k] q0 := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hk2), h2]
        exact rotVInv_inj_lt G (T.rotVInv^[k] q0) (by omega) (by rw [vert_rotVInv_iter, hq0_v]; omega) hd)
  have hr0_v : T.vert r0 = w := hR_s
  have hst2 := frame_step_cw_gap G hD_nf hCut_tw hfr_nf hfr_tw (d₁ := T.twin r0) (d₂ := q0) (r := G.deg w - r)
    (by omega) (by rw [T.twin_invol, hr0_v]; omega)
    (by rw [T.twin_invol, ← hr_eq, ← Function.iterate_add_apply,
            show G.deg w - r + r = G.deg (T.vert q0) by rw [hq0_v]; omega]
        exact rotVInv_pow_deg G q0)
    (hR_in r0 (List.getElem_mem _)).2
    (fun d hd => hw_int d (hd.trans (by rw [T.twin_invol, hr0_v])))
    (fun k hk1 hk2 hc => by
      rw [T.twin_invol] at hc
      have hv : T.vert (T.rotVInv^[k] r0) = w := by rw [vert_rotVInv_iter, hr0_v]
      rcases hw_only _ hc hv with h1 | h2
      · rw [← hr_eq, ← Function.iterate_add_apply] at h1
        exact rotVInv_inj_lt G q0 (by omega) (by rw [hq0_v]; omega) h1
      · exact rotVInv_inj_lt G r0 hk1 (by rw [hr0_v]; omega) h2)
  have hfr0_pos : (frame r0).1 = eAdd (frame q0).1 t := by
    have hst_q0 : stepTwin (frame (T.twin q0)) = (eAdd (frame q0).1 t, (frame q0).2) := by
      refine Prod.ext ?_ (by unfold stepTwin; dsimp only; rw [ht_dir]; unfold stepTwin; dsimp only; abel)
      unfold stepTwin; dsimp only; rw [ht_pos, ht_dir]; unfold stepTwin; dsimp only
      have hc := unitVec_opp (frame q0).2
      generalize (frame q0).1 = p; generalize t = tt
      generalize unitVec (frame q0).2 = u at hc ⊢
      generalize unitVec ((frame q0).2 + 3) = v at hc ⊢
      rcases p with ⟨px, py⟩; rcases tt with ⟨tx, ty⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
      have hx := congrArg Prod.fst hc; have hy := congrArg Prod.snd hc
      simp only [eAdd] at hx hy ⊢; exact Prod.ext (by omega) (by omega)
    rw [hst1.1, hst_q0]
  have hst_r0_eq : (stepTwin (frame (T.twin r0))).1 = eAdd (frame r0).1 (eSub Δ (rotEis kz Δ)) := by
    rw [htw_r0, ← EisIso.applyFrame_stepTwin, stepTwin_invol]
    unfold EisIso.applyFrame EisIso.rotAround EisIso.apply; dsimp only
    rw [hR_e, show (-Fin.ofNat 6 (G.deg z)) = kz from rfl]
    generalize (frame r0).1 = p; generalize Δ = d0
    rcases p with ⟨px, py⟩; rcases d0 with ⟨dx, dy⟩
    rcases hkz with hk | hk <;> (rw [hk]; ext <;> simp [eAdd, eSub, rotEis] <;> ring)
  have hclose : (frame q0).1 = eAdd (eAdd (frame q0).1 (eSub Δ (rotEis kz Δ))) t := by
    conv_lhs => rw [hst2.1, hst_r0_eq, hfr0_pos]
    generalize (frame q0).1 = p; generalize t = tt; generalize eSub Δ (rotEis kz Δ) = ee
    rcases p with ⟨px, py⟩; rcases tt with ⟨tx, ty⟩; rcases ee with ⟨ex, ey⟩
    ext <;> simp [eAdd] <;> ring
  exact pairs_case1_alg_end 0 (frame q0).1 Δ t kz hkz (by simpa [rotEis] using hclose) ht_norm

/-! ### Part 3: Main Case 1 theorem for Lemma 6.2 (`pairs`) -/

set_option maxHeartbeats 800000 in
/-- **Case 1 of Lemma 6.2 (`pairs`)**: on a `HomotopyDiskPlane` with `(7, 7, 5, 5)`
exceptional vertices `{u₁, u₂, v₁, v₂}` and edge `u₁ ~ v₁`, if a shortest path `P` from
`u₂` to `v₂` avoids `{u₁, v₁}`, then `u₂ ~ v₂`! -/
theorem pairs_case1_disjoint (G : HomotopyDiskPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (hpair1 : G.toPlaneTri.adj u₁ v₁)
    (P : List D) (hPshort : IsShortestDartPath G.T u₂ v₂ P)
    (hu1_notP : u₁ ∉ (P.map G.T.vert).toFinset ∪ {v₂})
    (hv1_notP : v₁ ∉ (P.map G.T.vert).toFinset ∪ {v₂}) :
    G.toPlaneTri.adj u₂ v₂ := by
  set T := G.T
  set V_P : Finset V := (P.map T.vert).toFinset ∪ {v₂}
  have hVP_ne : V_P.Nonempty := ⟨v₂, by simp [V_P]⟩
  obtain ⟨hP_nod, hP_no_end⟩ := isShortestDartPath_simple hu2v2 hPshort
  have hP := hPshort.1
  have hP_s : dartPathStart T P hP.1 = u₂ := hPshort.2.1
  have hP_e : dartPathEnd T P hP.1 = v₂ := hPshort.2.2.1
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP.1
  have hP_reg : ∀ i : Fin (P.length - 1), G.deg (T.vert (P[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    have hin : T.vert (P[i.val + 1]'(by omega)) ∈ V_P :=
      Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))
    rcases honly _ hne6 with h | h | h | h
    · exact hu1_notP (h ▸ hin)
    · have hinj := List.nodup_iff_injective_getElem.mp hP_nod
      have := congrArg Fin.val (hinj (a₁ := ⟨i.val + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hPpos]⟩)
        (by simpa [dartPathStart] using h.trans hP_s.symm))
      dsimp only at this; omega
    · exact hv1_notP (h ▸ hin)
    · exact hP_no_end _ (List.getElem_mem _) h
  -- Global shortest path from `{u₁, v₁}` to `V_P`:
  obtain ⟨e_pair, hep_v, hep_h⟩ := hpair1
  obtain ⟨x, x', w, Q_fwd, hxx'_set, hw_VP, hQfwd, hQfwd_av, hQfwd_nox'⟩ :=
    shortest_path_from_pair_to_finset G hVP_ne hu1v1 hu1_notP hv1_notP
  set e_x : D := if x = u₁ then e_pair else T.twin e_pair
  have hex_v : T.vert e_x = x := by
    dsimp only [e_x]; rcases hxx'_set with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [ite_eq_left rfl]; exact hep_v
    · rw [ite_eq_right hu1v1.symm]; exact hep_h
  have hex_h : T.head e_x = x' := by
    dsimp only [e_x]; rcases hxx'_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_left rfl]; exact hep_h
    · rw [ite_eq_right hu1v1.symm]; unfold DartTri.head; rw [T.twin_invol]; exact hep_v
  have hdeg_xx' : (G.deg x = 7 ∧ G.deg x' = 5) ∨ (G.deg x = 5 ∧ G.deg x' = 7) := by
    rcases hxx'_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hdu1, hdv1⟩
    · exact Or.inr ⟨hdv1, hdu1⟩
  set Q := dartPathRev T Q_fwd
  have hQshort : IsShortestDartPath T w x Q := dartPathRev_isShortest hQfwd
  have hwx : w ≠ x := fun h => by
    rcases hxx'_set with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hu1_notP (h ▸ hw_VP); exact hv1_notP (h ▸ hw_VP)
  have hx_ne_x' : x ≠ x' := by rcases hxx'_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1v1; exact hu1v1.symm
  have hx'_notVP : x' ∉ V_P := by rcases hxx'_set with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hv1_notP; exact hu1_notP
  obtain ⟨hQ_nod, hQ_no_end⟩ := isShortestDartPath_simple hwx hQshort
  have hQ := hQshort.1
  have hQ_s : dartPathStart T Q hQ.1 = w := hQshort.2.1
  have hQ_e : dartPathEnd T Q hQ.1 = x := hQshort.2.2.1
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.1
  have hQ_tail_notVP : ∀ v ∈ (Q.map T.vert).tail, v ∉ V_P := by
    intro v hv; rw [dartPathRev_tail_mem hQfwd.1] at hv
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hv
    rw [List.getElem_tail, List.getElem_map] at hjeq
    rw [← hjeq]; exact hQfwd_av _ (List.getElem_mem (by simp at hj; omega))
  have hQ_nox' : ∀ e ∈ Q, T.vert e ≠ x' := by
    intro e he hve
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    by_cases hj0 : j = 0
    · subst hj0; exact hx'_notVP (by rw [← hve, show T.vert (Q[0]'hj) = w from hQ_s]; exact hw_VP)
    · have ht : x' ∈ (Q.map T.vert).tail := by
        have hl : j - 1 < (Q.map T.vert).tail.length := by simp; omega
        have h0 : (Q.map T.vert).tail[j - 1]'hl = T.vert (Q[j]'hj) := by
          rw [List.getElem_tail, List.getElem_map]; congr 2; omega
        rw [← hve, ← h0]; exact List.getElem_mem hl
      rw [dartPathRev_tail_mem hQfwd.1] at ht
      obtain ⟨t, ht', hteq⟩ := List.getElem_of_mem ht
      rw [List.getElem_tail, List.getElem_map] at hteq
      exact hQfwd_nox' _ (List.getElem_mem (by simp at ht'; omega)) hteq
  have hQ_reg : ∀ i : Fin (Q.length - 1), G.deg (T.vert (Q[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    have ht : T.vert (Q[i.val + 1]'(by omega)) ∈ (Q.map T.vert).tail := by
      have hl : i.val < (Q.map T.vert).tail.length := by simp
      have h0 : (Q.map T.vert).tail[i.val]'hl = T.vert (Q[i.val + 1]'(by omega)) := by
        rw [List.getElem_tail, List.getElem_map]
      rw [← h0]; exact List.getElem_mem hl
    have hnotVP := hQ_tail_notVP _ ht
    rcases honly _ hne6 with h | h | h | h
    · rcases hxx'_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hQ_no_end _ (List.getElem_mem _) h
      · exact hQ_nox' _ (List.getElem_mem _) h
    · exact hnotVP (by rw [h, ← hP_s]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hPpos))))
    · rcases hxx'_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hQ_nox' _ (List.getElem_mem _) h
      · exact hQ_no_end _ (List.getElem_mem _) h
    · exact hnotVP (by rw [h]; simp [V_P])
  -- Locate `m ≤ P.length` with `m = P.length` if `w = v₂`, else `T.vert P[m] = w`!
  obtain ⟨m, hm_le, hm_spec⟩ : ∃ m : ℕ, m ≤ P.length ∧
      (∀ hm : m < P.length, T.vert (P[m]'hm) = w) ∧ (m = P.length → w = v₂) := by
    rcases Finset.mem_union.mp hw_VP with h1 | h2
    · obtain ⟨e, he, hve⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact ⟨j, le_of_lt hj, fun _ => hve, fun h => by omega⟩
    · exact ⟨P.length, le_rfl, fun h => by omega, fun _ => Finset.mem_singleton.mp h2⟩
  -- Build the cut tree `Cut = Cut_edges ∪ Cut_edges.image T.twin`, `V_T = {x'} ∪ (Q.map T.vert).toFinset ∪ V_P`!
  set Cut_edges : Finset D := ({e_x} ∪ Q.toFinset) ∪ P.toFinset
  set Cut : Finset D := Cut_edges ∪ Cut_edges.image T.twin
  set V_T : Finset V := ({x', x} ∪ (Q.map T.vert).toFinset) ∪ V_P
  have hQ_disj_VP : ∀ j (hj : j < Q.length), 0 < j → T.vert (Q[j]'hj) ∉ V_P := fun j hj hj0 => by
    have ht : T.vert (Q[j]'hj) ∈ (Q.map T.vert).tail := by
      have hl : j - 1 < (Q.map T.vert).tail.length := by simp; omega
      have h0 : (Q.map T.vert).tail[j - 1]'hl = T.vert (Q[j]'hj) := by
        rw [List.getElem_tail, List.getElem_map]; congr 2; omega
      rw [← h0]; exact List.getElem_mem hl
    exact hQ_tail_notVP _ ht
  have hx_notVP : x ∉ V_P := by
    rcases hxx'_set with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hu1_notP; exact hv1_notP
  -- Unique parent depth function `depth : V → ℕ` rooted at `w`:
  let depth (v : V) : ℕ :=
    if v = x' then Q.length + 1
    else if v = x then Q.length
    else if h : ∃ j : Fin Q.length, T.vert (Q[j.val]'j.isLt) = v then (Classical.choose h).val
    else if v = v₂ then P.length - m
    else if h2 : ∃ j : Fin P.length, T.vert (P[j.val]'j.isLt) = v then Int.natAbs ((Classical.choose h2).val - (m : ℤ))
    else 0
  have hd_x' : depth x' = Q.length + 1 := by simp [depth]
  have hd_x : depth x = Q.length := by simp [depth, hx_ne_x']
  have hd_Q : ∀ j (hj : j < Q.length), depth (T.vert (Q[j]'hj)) = j := by
    intro j hj
    have h1 : T.vert (Q[j]'hj) ≠ x' := hQ_nox' _ (List.getElem_mem hj)
    have h2 : T.vert (Q[j]'hj) ≠ x := hQ_no_end _ (List.getElem_mem hj)
    have hex : ∃ t : Fin Q.length, T.vert (Q[t.val]'t.isLt) = T.vert (Q[j]'hj) := ⟨⟨j, hj⟩, rfl⟩
    simp only [depth, h1, h2, hex, ↓reduceIte, ↓reduceDIte]
    have hsp := Classical.choose_spec hex
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQ_nod)
      (a₁ := ⟨(Classical.choose hex).val, by simp⟩) (a₂ := ⟨j, by simp [hj]⟩) (by simpa using hsp))
  have hd_v2 : depth v₂ = P.length - m := by
    have h1 : v₂ ≠ x' := fun h => hx'_notVP (by rw [← h]; simp [V_P])
    have h2 : v₂ ≠ x := fun h => hx_notVP (by rw [← h]; simp [V_P])
    by_cases hmv : m = P.length
    · have : w = v₂ := hm_spec.2 hmv
      have hex : ∃ j : Fin Q.length, T.vert (Q[j.val]'j.isLt) = v₂ := ⟨⟨0, hQpos⟩, hQ_s.trans this⟩
      simp only [depth, h1, h2, hex, ↓reduceIte, ↓reduceDIte]
      have hsp := Classical.choose_spec hex
      have h0 : (Classical.choose hex).val = 0 := congrArg Fin.val
        ((List.nodup_iff_injective_getElem.mp hQ_nod)
          (a₁ := ⟨(Classical.choose hex).val, by simp⟩) (a₂ := ⟨0, by simp [hQpos]⟩)
          (by simpa [dartPathStart] using hsp.trans (hQ_s.trans this).symm))
      rw [h0, hmv]; omega
    · have hnw : v₂ ≠ w := fun h => hP_no_end _ (List.getElem_mem (by omega)) ((hm_spec.1 (by omega)).trans h.symm)
      have hnQ' : ¬ ∃ j : Fin Q.length, T.vert (Q[j.val]'j.isLt) = v₂ := by
        rintro ⟨⟨j, hj⟩, heq⟩
        by_cases hj0 : j = 0
        · subst hj0; exact hnw (heq.symm.trans hQ_s)
        · exact hQ_disj_VP j hj (by omega) (by rw [heq]; simp [V_P])
      simp only [depth, h1, h2, hnQ', ↓reduceIte, ↓reduceDIte]
  have hd_P : ∀ j (hj : j < P.length), depth (T.vert (P[j]'hj)) = Int.natAbs ((j : ℤ) - (m : ℤ)) := by
    intro j hj
    have hin : T.vert (P[j]'hj) ∈ V_P := Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    have h1 : T.vert (P[j]'hj) ≠ x' := fun h => hx'_notVP (h ▸ hin)
    have h2 : T.vert (P[j]'hj) ≠ x := fun h => hx_notVP (h ▸ hin)
    have h4 : T.vert (P[j]'hj) ≠ v₂ := hP_no_end _ (List.getElem_mem hj)
    by_cases hjm : j = m
    · subst hjm
      have hvw : T.vert (P[j]'hj) = w := hm_spec.1 hj
      rw [hvw, ← hQ_s]; change depth (T.vert (Q[0]'hQpos)) = _; rw [hd_Q 0 hQpos]; simp
    · have hnQ : ¬ ∃ t : Fin Q.length, T.vert (Q[t.val]'t.isLt) = T.vert (P[j]'hj) := by
        rintro ⟨⟨t, ht⟩, heq⟩
        by_cases ht0 : t = 0
        · subst ht0
          have hw_eq : T.vert (P[j]'hj) = w := heq.symm.trans hQ_s
          have hm_lt : m < P.length := by
            by_contra hge; have heqm : m = P.length := by omega
            exact h4 (hw_eq.trans (hm_spec.2 heqm))
          exact hjm (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
            (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨m, by simp [hm_lt]⟩)
            (by simpa using hw_eq.trans (hm_spec.1 hm_lt).symm)))
        · exact hQ_disj_VP t ht (by omega) (by rw [heq]; exact hin)
      have hex2 : ∃ t : Fin P.length, T.vert (P[t.val]'t.isLt) = T.vert (P[j]'hj) := ⟨⟨j, hj⟩, rfl⟩
      simp only [depth, h1, h2, hnQ, h4, hex2, ↓reduceIte, ↓reduceDIte]
      have hsp := Classical.choose_spec hex2
      have hteq : (Classical.choose hex2).val = j := congrArg Fin.val
        ((List.nodup_iff_injective_getElem.mp hP_nod)
          (a₁ := ⟨(Classical.choose hex2).val, by simp⟩) (a₂ := ⟨j, by simp [hj]⟩)
          (by simpa using hsp))
      rw [hteq]
  -- Every dart in `Cut` strictly changes `depth` by `±1`, and every vertex has at most 1 parent dart!
  have hforest : IsForestDarts T Cut := by
    have hparent : ∀ (d₁ d₂ : D), d₁ ∈ Cut → d₂ ∈ Cut →
        T.vert d₁ = T.vert d₂ →
        depth (T.head d₁) < depth (T.vert d₁) →
        depth (T.head d₂) < depth (T.vert d₂) → d₁ = d₂ := by
      have hmem_parent : ∀ d ∈ Cut, depth (T.head d) < depth (T.vert d) →
          (d = T.twin e_x) ∨
          (∃ j, ∃ hj : j < Q.length, d = T.twin (Q[j]'hj)) ∨
          (∃ j, ∃ hj : j < P.length, (m ≤ j ∧ d = T.twin (P[j]'hj)) ∨ (j < m ∧ d = P[j]'hj)) := by
        intro d hd hlt
        rcases Finset.mem_union.mp hd with ha | hb
        · rcases Finset.mem_union.mp ha with ha1 | hp
          · rcases Finset.mem_union.mp ha1 with hx' | hq
            · have hdeq : d = e_x := Finset.mem_singleton.mp hx'
              rw [hdeq, hex_v, hex_h, hd_x, hd_x'] at hlt; omega
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq)
              have hhd : depth (T.head (Q[j]'hj)) = j + 1 := by
                by_cases hjl : j + 1 < Q.length
                · rw [hQ.2 ⟨j, by omega⟩]; exact hd_Q (j + 1) hjl
                · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
                  change depth (dartPathEnd T Q hQ.1) = _; rw [hQ_e, hd_x]; omega
              rw [hhd, hd_Q j hj] at hlt; omega
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
            have hhd : depth (T.head (P[j]'hj)) = Int.natAbs (((j : ℤ) + 1) - (m : ℤ)) := by
              by_cases hjl : j + 1 < P.length
              · rw [hP.2 ⟨j, by omega⟩]; simpa using hd_P (j + 1) hjl
              · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
                change depth (dartPathEnd T P hP.1) = _; rw [hP_e, hd_v2]; omega
            rw [hhd, hd_P j hj] at hlt
            exact Or.inr (Or.inr ⟨j, hj, Or.inr ⟨by omega, rfl⟩⟩)
        · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
          rcases Finset.mem_union.mp hy with ha1 | hp
          · rcases Finset.mem_union.mp ha1 with hx' | hq
            · rw [Finset.mem_singleton.mp hx']; exact Or.inl rfl
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq)
              exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
            have hhv : T.vert (T.twin (P[j]'hj)) = T.head (P[j]'hj) := rfl
            have hhh : T.head (T.twin (P[j]'hj)) = T.vert (P[j]'hj) := by unfold DartTri.head; rw [T.twin_invol]
            have hvd : depth (T.head (P[j]'hj)) = Int.natAbs (((j : ℤ) + 1) - (m : ℤ)) := by
              by_cases hjl : j + 1 < P.length
              · rw [hP.2 ⟨j, by omega⟩]; simpa using hd_P (j + 1) hjl
              · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
                change depth (dartPathEnd T P hP.1) = _; rw [hP_e, hd_v2]; omega
            rw [hhh, hhv, hd_P j hj, hvd] at hlt
            exact Or.inr (Or.inr ⟨j, hj, Or.inl ⟨by omega, rfl⟩⟩)
      intro d₁ d₂ hd1 hd2 hv hlt1 hlt2
      have h1 := hmem_parent d₁ hd1 hlt1
      have h2 := hmem_parent d₂ hd2 hlt2
      have hv_ne_x' : ∀ j (hj : j < Q.length), T.vert (T.twin (Q[j]'hj)) ≠ x' := fun j hj => by
        change T.head (Q[j]'hj) ≠ x'
        by_cases hjl : j + 1 < Q.length
        · rw [hQ.2 ⟨j, by omega⟩]; exact hQ_nox' _ (List.getElem_mem hjl)
        · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
          change dartPathEnd T Q hQ.1 ≠ x'; rw [hQ_e]; exact hx_ne_x'
      have hv_P_ne_x' : ∀ j (hj : j < P.length), T.vert (P[j]'hj) ≠ x' := fun j hj h =>
        hx'_notVP (h ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj))))
      have hv_P_tw_ne_x' : ∀ j (hj : j < P.length), T.vert (T.twin (P[j]'hj)) ≠ x' := fun j hj => by
        change T.head (P[j]'hj) ≠ x'
        by_cases hjl : j + 1 < P.length
        · rw [hP.2 ⟨j, by omega⟩]; exact hv_P_ne_x' (j + 1) hjl
        · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
          change dartPathEnd T P hP.1 ≠ x'; rw [hP_e]; exact fun h => hx'_notVP (by rw [← h]; simp [V_P])
      have hv_Q_tw_in : ∀ j (hj : j < Q.length), T.vert (T.twin (Q[j]'hj)) ∉ V_P := fun j hj => by
        change T.head (Q[j]'hj) ∉ V_P
        by_cases hjl : j + 1 < Q.length
        · rw [hQ.2 ⟨j, by omega⟩]; exact hQ_disj_VP (j + 1) hjl (by omega)
        · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
          change dartPathEnd T Q hQ.1 ∉ V_P; rw [hQ_e]; exact hx_notVP
      have hv_P_tw_in : ∀ j (hj : j < P.length), T.vert (T.twin (P[j]'hj)) ∈ V_P := fun j hj => by
        change T.head (P[j]'hj) ∈ V_P
        by_cases hjl : j + 1 < P.length
        · rw [hP.2 ⟨j, by omega⟩]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hjl)))
        · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
          change dartPathEnd T P hP.1 ∈ V_P; rw [hP_e]; simp [V_P]
      have hQ_tw_depth : ∀ j (hj : j < Q.length), depth (T.vert (T.twin (Q[j]'hj))) = j + 1 := fun j hj => by
        change depth (T.head (Q[j]'hj)) = j + 1
        by_cases hjl : j + 1 < Q.length
        · rw [hQ.2 ⟨j, by omega⟩]; exact hd_Q (j + 1) hjl
        · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
          change depth (dartPathEnd T Q hQ.1) = _; rw [hQ_e, hd_x]; omega
      have hP_tw_depth : ∀ j (hj : j < P.length), depth (T.vert (T.twin (P[j]'hj))) = Int.natAbs (((j : ℤ) + 1) - (m : ℤ)) := fun j hj => by
        change depth (T.head (P[j]'hj)) = _
        by_cases hjl : j + 1 < P.length
        · rw [hP.2 ⟨j, by omega⟩]; simpa using hd_P (j + 1) hjl
        · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
          change depth (dartPathEnd T P hP.1) = _; rw [hP_e, hd_v2]; omega
      have htx'_v : T.vert (T.twin e_x) = x' := hex_h
      rcases h1 with rfl | ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, ⟨hm1, rfl⟩ | ⟨hm1, rfl⟩⟩ <;>
      rcases h2 with rfl | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, ⟨hm2, rfl⟩ | ⟨hm2, rfl⟩⟩
      · rfl
      · exact absurd (hv.symm.trans htx'_v) (hv_ne_x' j₂ hj₂)
      · exact absurd (hv.symm.trans htx'_v) (hv_P_tw_ne_x' j₂ hj₂)
      · exact absurd (hv.symm.trans htx'_v) (hv_P_ne_x' j₂ hj₂)
      · exact absurd (hv.trans htx'_v) (hv_ne_x' j₁ hj₁)
      · have hd := congrArg depth hv; rw [hQ_tw_depth j₁ hj₁, hQ_tw_depth j₂ hj₂] at hd
        have : j₁ = j₂ := by omega
        subst this; rfl
      · exact absurd (hv ▸ hv_P_tw_in j₂ hj₂) (hv_Q_tw_in j₁ hj₁)
      · exact absurd (hv ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj₂)))) (hv_Q_tw_in j₁ hj₁)
      · exact absurd (hv.trans htx'_v) (hv_P_tw_ne_x' j₁ hj₁)
      · exact absurd (hv.symm ▸ hv_P_tw_in j₁ hj₁) (hv_Q_tw_in j₂ hj₂)
      · have hd := congrArg depth hv; rw [hP_tw_depth j₁ hj₁, hP_tw_depth j₂ hj₂] at hd
        have : j₁ = j₂ := by omega
        subst this; rfl
      · exfalso
        have hv' : T.head (P[j₁]'hj₁) = T.vert (P[j₂]'hj₂) := hv
        by_cases hlt : j₁ + 1 < P.length
        · rw [hP.2 ⟨j₁, by omega⟩] at hv'
          have hinj := List.nodup_iff_injective_getElem.mp hP_nod
          have heq := congrArg Fin.val (hinj (a₁ := ⟨j₁ + 1, by simp [hlt]⟩) (a₂ := ⟨j₂, by simp [hj₂]⟩) (by simpa using hv'))
          dsimp only at heq; omega
        · rw [show P[j₁]'hj₁ = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hv'
          change dartPathEnd T P hP.1 = _ at hv'; rw [hP_e] at hv'
          exact hP_no_end _ (List.getElem_mem hj₂) hv'.symm
      · exact absurd (hv.trans htx'_v) (hv_P_ne_x' j₁ hj₁)
      · exact absurd (hv.symm ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj₁)))) (hv_Q_tw_in j₂ hj₂)
      · exfalso
        have hv' : T.head (P[j₂]'hj₂) = T.vert (P[j₁]'hj₁) := hv.symm
        by_cases hlt : j₂ + 1 < P.length
        · rw [hP.2 ⟨j₂, by omega⟩] at hv'
          have hinj := List.nodup_iff_injective_getElem.mp hP_nod
          have heq := congrArg Fin.val (hinj (a₁ := ⟨j₂ + 1, by simp [hlt]⟩) (a₂ := ⟨j₁, by simp [hj₁]⟩) (by simpa using hv'))
          dsimp only at heq; omega
        · rw [show P[j₂]'hj₂ = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hv'
          change dartPathEnd T P hP.1 = _ at hv'; rw [hP_e] at hv'
          exact hP_no_end _ (List.getElem_mem hj₁) hv'.symm
      · have hd := congrArg depth hv; rw [hd_P j₁ hj₁, hd_P j₂ hj₂] at hd
        have : j₁ = j₂ := by omega
        subst this; rfl
    have hstep_ne : ∀ d ∈ Cut, depth (T.head d) = depth (T.vert d) + 1 ∨ depth (T.vert d) = depth (T.head d) + 1 := by
      intro d hd
      have hfwd_ne : ∀ d0 ∈ Cut_edges, depth (T.head d0) = depth (T.vert d0) + 1 ∨ depth (T.vert d0) = depth (T.head d0) + 1 := by
        intro d0 hd0
        rcases Finset.mem_union.mp hd0 with ha1 | hp
        · rcases Finset.mem_union.mp ha1 with hx' | hq
          · rw [Finset.mem_singleton.mp hx', hex_v, hex_h, hd_x, hd_x']; left; rfl
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq)
            left; rw [hd_Q j hj]
            by_cases hjl : j + 1 < Q.length
            · rw [hQ.2 ⟨j, by omega⟩]; exact hd_Q (j + 1) hjl
            · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
              change depth (dartPathEnd T Q hQ.1) = _; rw [hQ_e, hd_x]; omega
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
          rw [hd_P j hj]
          have hhd : depth (T.head (P[j]'hj)) = Int.natAbs (((j : ℤ) + 1) - (m : ℤ)) := by
            by_cases hjl : j + 1 < P.length
            · rw [hP.2 ⟨j, by omega⟩]; simpa using hd_P (j + 1) hjl
            · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
              change depth (dartPathEnd T P hP.1) = _; rw [hP_e, hd_v2]; omega
          rw [hhd]; omega
      rcases Finset.mem_union.mp hd with ha | hb
      · exact hfwd_ne d ha
      · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        unfold DartTri.head; rw [T.twin_invol]
        rcases hfwd_ne y hy with h | h
        · right; exact h
        · left; exact h
    intro L hLlen hLin hLch hLnb
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLlen
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L.length))
      (fun i => depth (T.vert L[i])) ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
    let iprev : Fin L.length := ⟨(imax.val + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
    let inext : Fin L.length := ⟨(imax.val + 1) % L.length, Nat.mod_lt _ hLpos⟩
    have hprev_succ : (iprev.val + 1) % L.length = imax.val := by
      dsimp only [iprev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt imax.isLt]
    have hch_prev : T.head L[iprev] = T.vert L[imax] := by
      have h := hLch iprev; simpa [hprev_succ] using h
    have hch_max : T.head L[imax] = T.vert L[inext] := hLch imax
    have hd_prev_lt : depth (T.vert L[iprev]) < depth (T.vert L[imax]) := by
      have hle := himax iprev (Finset.mem_univ _)
      rcases hstep_ne L[iprev] (hLin _ (List.getElem_mem _)) with h | h <;> (rw [hch_prev] at h; omega)
    have hd_next_lt : depth (T.vert L[inext]) < depth (T.vert L[imax]) := by
      have hle := himax inext (Finset.mem_univ _)
      rcases hstep_ne L[imax] (hLin _ (List.getElem_mem _)) with h | h <;> (rw [hch_max] at h; omega)
    have htw_in : T.twin L[iprev] ∈ Cut := by
      have hd := hLin _ (List.getElem_mem iprev.isLt)
      rcases Finset.mem_union.mp hd with ha | hb
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
      · rcases Finset.mem_image.mp hb with ⟨y, hy, hy_eq⟩
        rw [show L[iprev] = T.twin y from hy_eq.symm, T.twin_invol]; exact Finset.mem_union_left _ hy
    have heq := hparent L[imax] (T.twin L[iprev]) (hLin _ (List.getElem_mem _)) htw_in
      hch_prev.symm (by rwa [hch_max])
      (by unfold DartTri.head; rw [T.twin_invol]; change depth (T.vert L[iprev]) < depth (T.head L[iprev]); rwa [hch_prev])
    have hnb := hLnb iprev
    simp only [hprev_succ] at hnb
    exact hnb heq
  -- Apply `single_tree_contour_area`!
  have hCut_tw : ∀ d ∈ Cut, T.twin d ∈ Cut := fun d hd => by
    rcases Finset.mem_union.mp hd with ha | hb
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
    · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ hy
  have hCut_V : ∀ d ∈ Cut, T.vert d ∈ V_T := by
    have hf : ∀ d ∈ Cut_edges, T.vert d ∈ V_T ∧ T.head d ∈ V_T := by
      intro d hd
      rcases Finset.mem_union.mp hd with ha1 | hp
      · rcases Finset.mem_union.mp ha1 with hx' | hq
        · rw [Finset.mem_singleton.mp hx', hex_v, hex_h]
          exact ⟨by simp [V_T], by simp [V_T]⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq)
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))), ?_⟩
          by_cases hjl : j + 1 < Q.length
          · rw [hQ.2 ⟨j, by omega⟩]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hjl))))
          · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
            change dartPathEnd T Q hQ.1 ∈ V_T; rw [hQ_e]; exact by simp [V_T]
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
        refine ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))), ?_⟩
        by_cases hjl : j + 1 < P.length
        · rw [hP.2 ⟨j, by omega⟩]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hjl))))
        · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
          change dartPathEnd T P hP.1 ∈ V_T; rw [hP_e]; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    intro d hd
    rcases Finset.mem_union.mp hd with ha | hb
    · exact (hf d ha).1
    · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩; exact (hf y hy).2
  have hVT_conn : ∀ α : V → ℤ, (∀ d ∈ Cut, α (T.head d) = α (T.vert d)) → ∃ c : ℤ, ∀ v ∈ V_T, α v = c := by
    intro α hα; refine ⟨α w, fun v hv => ?_⟩
    have hwalkQ : ∀ j (hj : j < Q.length), α (T.vert (Q[j]'hj)) = α w := by
      intro j; induction j with
      | zero => intro _; exact congrArg α hQ_s
      | succ j ih =>
        intro hj
        have hstep := hα (Q[j]'(by omega)) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)))))
        rw [hQ.2 ⟨j, by omega⟩] at hstep; exact hstep.trans (ih (by omega))
    have hα_x : α x = α w := by
      rw [← hQ_e]; unfold dartPathEnd; rw [List.getLast_eq_getElem]
      have hstep := hα (Q[Q.length - 1]'(by omega)) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)))))
      exact hstep.trans (hwalkQ _ _)
    have hα_x' : α x' = α w := by
      have hstep := hα e_x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))))
      rw [hex_v, hex_h] at hstep; exact hstep.trans hα_x
    have hwalkP : ∀ j (hj : j < P.length), α (T.vert (P[j]'hj)) = α u₂ := by
      intro j; induction j with
      | zero => intro _; exact congrArg α hP_s
      | succ j ih =>
        intro hj
        have hstep := hα (P[j]'(by omega)) (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))))
        rw [hP.2 ⟨j, by omega⟩] at hstep; exact hstep.trans (ih (by omega))
    have hα_v2 : α v₂ = α u₂ := by
      rw [← hP_e]; unfold dartPathEnd; rw [List.getLast_eq_getElem]
      have hstep := hα (P[P.length - 1]'(by omega)) (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))))
      exact hstep.trans (hwalkP _ _)
    have hα_u2 : α u₂ = α w := by
      by_cases hm : m < P.length
      · have := hwalkP m hm; rw [hm_spec.1 hm] at this; exact this.symm
      · have := hα_v2; rw [← hm_spec.2 (by omega)] at this; exact this.symm
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_union.mp h1 with h1a | h1b
      · rcases Finset.mem_insert.mp h1a with rfl | h1c
        · exact hα_x'
        · rw [Finset.mem_singleton.mp h1c]; exact hα_x
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1b)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; exact hwalkQ j hj
    · rcases Finset.mem_union.mp h2 with h2a | h2b
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2a)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; exact (hwalkP j hj).trans hα_u2
      · rw [Finset.mem_singleton.mp h2b]; exact hα_v2.trans hα_u2
  have hx_in_VT : x ∈ V_T := by simp [V_T]
  have hx'_in_VT : x' ∈ V_T := by simp [V_T]
  have hu2_in_VT : u₂ ∈ V_T := by
    rw [← hP_s]; exact Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hPpos))))
  have hv2_in_VT : v₂ ∈ V_T := by simp [V_T, V_P]
  have hVT_exc : ∀ v : V, G.deg v ≠ 6 → v ∈ V_T := fun v hv => by
    rcases honly v hv with rfl | rfl | rfl | rfl
    · rcases hxx'_set with ⟨h1, _⟩ | ⟨_, h2⟩; rwa [← h1]; rwa [← h2]
    · exact hu2_in_VT
    · rcases hxx'_set with ⟨_, h2⟩ | ⟨h1, _⟩; rwa [← h2]; rwa [← h1]
    · exact hv2_in_VT
  let vertDarts (v : V) : Finset D := (Finset.range (G.deg v)).image (fun i => T.rotV^[i] (G.exists_dart v).choose)
  set F_star : Finset D := Cut ∪ V_T.biUnion vertDarts ∪ (V_T.biUnion vertDarts).image T.twin
  have hVT_ne : ∀ v ∈ V_T, ∃ d ∈ F_star, T.vert d = v := fun v hv =>
    ⟨(G.exists_dart v).choose, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (G.deg_pos v), rfl⟩⟩)),
      (G.exists_dart v).choose_spec⟩
  have hCut_sub_F0 : Cut ⊆ F_star := fun _ hd => Finset.mem_union_left _ (Finset.mem_union_left _ hd)
  obtain ⟨_, DiskD, _, frame, _, hF0sub, hD_nf, _, hfr_nf, hfr_tw, _, _⟩ :=
    single_tree_contour_area G F_star Cut V_T hCut_tw hCut_V hCut_sub_F0 hVT_conn hVT_exc hVT_ne hforest
  have hmem_F0_int : ∀ v ∈ V_T, ∀ z : D, T.vert z = v → z ∈ DiskD ∧ T.twin z ∈ DiskD := fun v hv z hz => by
    obtain ⟨k, hk, hkeq⟩ := G.rotV_trans (G.exists_dart v).choose z ((G.exists_dart v).choose_spec.trans hz.symm)
    rw [(G.exists_dart v).choose_spec] at hk
    have hzin : z ∈ V_T.biUnion vertDarts :=
      Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hkeq⟩⟩
    exact ⟨hF0sub (Finset.mem_union_left _ (Finset.mem_union_right _ hzin)),
           hF0sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hzin))⟩
  have hCut_in_Disk : ∀ d ∈ Cut, d ∈ DiskD ∧ T.twin d ∈ DiskD := fun d hd =>
    hmem_F0_int (T.vert d) (hCut_V d hd) d rfl
  have hCut_at : ∀ z ∈ Cut,
      (z = e_x ∧ T.vert z = x) ∨ (z = T.twin e_x ∧ T.vert z = x') ∨
      (∃ j, ∃ hj : j < Q.length, z = Q[j]'hj) ∨
      (∃ j, ∃ hj : j < Q.length, z = T.twin (Q[j]'hj)) ∨
      (∃ j, ∃ hj : j < P.length, z = P[j]'hj) ∨
      (∃ j, ∃ hj : j < P.length, z = T.twin (P[j]'hj)) := by
    intro z hz
    rcases Finset.mem_union.mp hz with ha | hb
    · rcases Finset.mem_union.mp ha with ha1 | hp
      · rcases Finset.mem_union.mp ha1 with hx | hq
        · left; have := Finset.mem_singleton.mp hx; exact ⟨this, by rw [this]; exact hex_v⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq); exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))
    · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      rcases Finset.mem_union.mp hy with ha1 | hp
      · rcases Finset.mem_union.mp ha1 with hx | hq
        · right; left; have := Finset.mem_singleton.mp hx; exact ⟨by rw [this], by rw [this]; exact hex_h⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq); exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))))
  have hQ_tw_in_VP : ∀ j (hj : j < Q.length), T.vert (T.twin (Q[j]'hj)) ∉ V_P := fun j hj => by
    change T.head (Q[j]'hj) ∉ V_P
    by_cases hjl : j + 1 < Q.length
    · rw [hQ.2 ⟨j, by omega⟩]; exact hQ_disj_VP (j + 1) hjl (by omega)
    · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
      change dartPathEnd T Q hQ.1 ∉ V_P; rw [hQ_e]; exact hx_notVP
  have hP_tw_in_VP : ∀ j (hj : j < P.length), T.vert (T.twin (P[j]'hj)) ∈ V_P := fun j hj => by
    change T.head (P[j]'hj) ∈ V_P
    by_cases hjl : j + 1 < P.length
    · rw [hP.2 ⟨j, by omega⟩]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hjl)))
    · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]
      change dartPathEnd T P hP.1 ∈ V_P; rw [hP_e]; simp [V_P]
  have hQ_in_Cut : ∀ d ∈ Q, d ∈ Cut := fun d hd =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hd)))
  have hP_in_Cut : ∀ d ∈ P, d ∈ Cut := fun d hd =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hd))
  have hex_in_Cut : e_x ∈ Cut :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  obtain ⟨t, ht_norm, ht_pos, ht_dir⟩ := dipole_branch_pure_translation G.toPlaneTri
    hD_nf hCut_tw hfr_nf hfr_tw Q hQ hQ_reg e_x (by rw [hex_v, hQ_e])
    (by rwa [hex_v, hex_h])
    (fun e he => hCut_in_Disk e (hQ_in_Cut e he))
    (hCut_in_Disk e_x hex_in_Cut)
    hex_in_Cut
    (fun i z hz => hmem_F0_int _ (hCut_V _ (hQ_in_Cut _ (List.getElem_mem _))) z hz)
    (fun z hz => hmem_F0_int x hx_in_VT z (hz.trans hex_v))
    (fun z hz => hmem_F0_int x' hx'_in_VT z (hz.trans hex_h))
    (fun i z hz hc => by
      have hv_ne_x : T.vert (Q[i.val + 1]'(by omega)) ≠ x := hQ_no_end _ (List.getElem_mem _)
      have hv_ne_x' : T.vert (Q[i.val + 1]'(by omega)) ≠ x' := hQ_nox' _ (List.getElem_mem _)
      have hv_notVP : T.vert (Q[i.val + 1]'(by omega)) ∉ V_P := hQ_disj_VP (i.val + 1) (by omega) (by omega)
      rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact absurd (hz.symm.trans hx') hv_ne_x
      · exact absurd (hz.symm.trans hx') hv_ne_x'
      · right; have heq := (List.nodup_iff_injective_getElem.mp hQ_nod)
          (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hz)
        congr 1; exact congrArg Fin.val heq
      · left
        have hhd_eq : T.head (Q[j]'hj) = T.vert (Q[i.val + 1]'(by omega)) := hz
        have hjl : j + 1 < Q.length := by
          by_contra hge; rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd_eq
          exact hv_ne_x (hhd_eq.symm.trans hQ_e)
        rw [hQ.2 ⟨j, by omega⟩] at hhd_eq
        have heq := (List.nodup_iff_injective_getElem.mp hQ_nod)
          (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hhd_eq)
        have : j = i.val := by have := congrArg Fin.val heq; dsimp only at this; omega
        congr 2
      · exact absurd (hz ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))) hv_notVP
      · exact absurd (hz ▸ hP_tw_in_VP j hj) hv_notVP)
    (fun z hz hc => by
      rw [hex_v] at hz
      rcases hCut_at z hc with ⟨rfl, _⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inr rfl
      · exact absurd (hz.symm.trans hx') hx_ne_x'
      · exact absurd hz (hQ_no_end _ (List.getElem_mem hj))
      · left
        have hhd : T.head (Q[j]'hj) = x := hz
        by_cases hjl : j + 1 < Q.length
        · rw [hQ.2 ⟨j, by omega⟩] at hhd; exact absurd hhd (hQ_no_end _ (List.getElem_mem hjl))
        · congr 1; rw [List.getLast_eq_getElem]; congr 1; omega
      · exact absurd (hz ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))) hx_notVP
      · exact absurd (hz ▸ hP_tw_in_VP j hj) hx_notVP)
    (fun z hz hc => by
      rw [hex_h] at hz
      rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨rfl, _⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact absurd (hz.symm.trans hx') hx_ne_x'.symm
      · rfl
      · exact absurd hz (hQ_nox' _ (List.getElem_mem hj))
      · have hhd : T.head (Q[j]'hj) = x' := hz
        by_cases hjl : j + 1 < Q.length
        · rw [hQ.2 ⟨j, by omega⟩] at hhd; exact absurd hhd (hQ_nox' _ (List.getElem_mem hjl))
        · rw [show Q[j]'hj = Q.getLast hQ.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
          exact absurd (hhd.symm.trans hQ_e) hx_ne_x'.symm
      · exact absurd (hz ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))) hx'_notVP
      · exact absurd (hz ▸ hP_tw_in_VP j hj) hx'_notVP)
    (fun h => hx_ne_x' (by
      have := congrArg T.head h; unfold DartTri.head at this; rw [T.twin_invol] at this
      exact absurd (this.trans hex_h) (hQ_nox' _ (List.getLast_mem hQ.1))))
  set q0 := Q[0]'hQpos
  have hq0_v : T.vert q0 = w := hQ_s
  have hQ_s0 : T.vert (Q[0]'hQpos) = w := hQ_s
  have hP_s0 : T.vert (P[0]'hPpos) = u₂ := hP_s
  have hCut_at_Q0 : ∀ z ∈ Cut, T.vert z = w →
      z = q0 ∨ (∃ j, ∃ hj : j < P.length, z = P[j]'hj) ∨ (∃ j, ∃ hj : j < P.length, z = T.twin (P[j]'hj)) := by
    intro z hz hvz
    rcases hCut_at z hz with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact absurd (hvz.symm.trans hx') hwx
    · exact absurd (hvz.symm.trans hx') (fun h => hx'_notVP (h ▸ hw_VP))
    · left; have heq := (List.nodup_iff_injective_getElem.mp hQ_nod)
        (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨0, by simp [hQpos]⟩) (by simpa using hvz.trans hQ_s0.symm)
      congr 1; exact congrArg Fin.val heq
    · exact absurd (hvz ▸ hw_VP) (hQ_tw_in_VP j hj)
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  by_cases hm0 : m = 0
  · -- Case 1a: `w = u₂`!
    have hwu2 : w = u₂ := (hm_spec.1 (by omega)).symm.trans (by simpa [hm0] using hP_s0)
    have hnorm1 := end_branch_eNormSq_one G.toPlaneTri hD_nf hCut_tw hfr_nf hfr_tw hP hP_s hP_e hP_reg
      (fun e he => hCut_in_Disk e (hP_in_Cut e he))
      (fun i z hz => hmem_F0_int _ (hCut_V _ (hP_in_Cut _ (List.getElem_mem _))) z hz)
      (fun z hz => hmem_F0_int u₂ hu2_in_VT z hz)
      (fun z hz => hmem_F0_int v₂ hv2_in_VT z hz)
      (fun i z hz hc => by
        have hv_ne_w : T.vert (P[i.val + 1]'(by omega)) ≠ w := by
          rw [hwu2]; intro h
          have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
            (a₁ := ⟨i.val + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using h.trans hP_s0.symm)
          have := congrArg Fin.val heq; dsimp only at this; omega
        have hin : T.vert (P[i.val + 1]'(by omega)) ∈ V_P :=
          Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))
        rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact absurd (hz.symm.trans hx') (fun h => hx_notVP (h ▸ hin))
        · exact absurd (hz.symm.trans hx') (fun h => hx'_notVP (h ▸ hin))
        · by_cases hj0 : j = 0
          · subst hj0; exact absurd (hz.symm.trans hQ_s) hv_ne_w
          · exact absurd (hz ▸ hin) (hQ_disj_VP j hj (by omega))
        · exact absurd (hz ▸ hin) (hQ_tw_in_VP j hj)
        · right; have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
            (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hz)
          congr 1; exact congrArg Fin.val heq
        · left; have hhd : T.head (P[j]'hj) = T.vert (P[i.val + 1]'(by omega)) := hz
          have hjl : j + 1 < P.length := by
            by_contra hge; rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
            exact hP_no_end _ (List.getElem_mem _) (hhd.symm.trans hP_e)
          rw [hP.2 ⟨j, by omega⟩] at hhd
          have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
            (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hhd)
          have : j = i.val := by have := congrArg Fin.val heq; dsimp only at this; omega
          congr 2)
      (fun z hc hvz => by
        rcases hCut_at_Q0 z hc (hvz.trans hwu2.symm) with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact Or.inl rfl
        · right; have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
            (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using hvz.trans hP_s0.symm)
          congr 1; exact congrArg Fin.val heq
        · exfalso; have hhd : T.head (P[j]'hj) = u₂ := hvz
          by_cases hjl : j + 1 < P.length
          · rw [hP.2 ⟨j, by omega⟩] at hhd
            have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using hhd.trans hP_s0.symm)
            have := congrArg Fin.val heq; dsimp only at this; omega
          · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
            exact hu2v2 (hhd.symm.trans hP_e))
      (fun z hz hc => by
        rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact absurd (hz.symm.trans hx') (fun h => hx_notVP (by rw [← h]; simp [V_P]))
        · exact absurd (hz.symm.trans hx') (fun h => hx'_notVP (by rw [← h]; simp [V_P]))
        · by_cases hj0 : j = 0
          · subst hj0; exact absurd ((hz.symm.trans hQ_s).trans hwu2) hu2v2.symm
          · exact absurd (by rw [hz]; simp [V_P]) (hQ_disj_VP j hj (by omega))
        · exact absurd (by rw [hz]; simp [V_P]) (hQ_tw_in_VP j hj)
        · exact absurd hz (hP_no_end _ (List.getElem_mem hj))
        · have hhd : T.head (P[j]'hj) = v₂ := hz
          by_cases hjl : j + 1 < P.length
          · rw [hP.2 ⟨j, by omega⟩] at hhd; exact absurd hhd (hP_no_end _ (List.getElem_mem hjl))
          · congr 1; rw [List.getLast_eq_getElem]; congr 1; omega)
      (hq0_v.trans hwu2) (hCut_in_Disk _ (hQ_in_Cut _ (List.getElem_mem hQpos)))
      (fun h => hQ_tw_in_VP 0 hQpos (by change T.vert (T.twin q0) ∈ V_P; rw [h]; exact hP_tw_in_VP 0 hPpos))
      (Or.inl ⟨hdu2, hdv2⟩) ht_norm ht_pos ht_dir
    have hL1 := (shortest_reg_path_eNormSq hu2v2 hPshort hP_reg _).1.mp hnorm1
    have hv0 : T.vert (P[0]'hPpos) = u₂ := hP_s
    have hh0 : T.head (P[0]'hPpos) = v₂ := by
      have he := hP_e; unfold dartPathEnd at he; rw [List.getLast_eq_getElem] at he
      exact (by congr 2; omega : T.head (P[0]'hPpos) = T.head (P[P.length - 1]'(by omega))).trans he
    exact ⟨P[0]'hPpos, hv0, hh0⟩
  · by_cases hmv : m = P.length
    · -- Case 1b: `w = v₂`!
      have hwv2 : w = v₂ := hm_spec.2 hmv
      set Pr := dartPathRev T P
      have hPr_short : IsShortestDartPath T v₂ u₂ Pr := dartPathRev_isShortest hPshort
      obtain ⟨hPr_nod, hPr_no_end⟩ := isShortestDartPath_simple hu2v2.symm hPr_short
      have hPr := hPr_short.1
      have hPr_s : dartPathStart T Pr hPr.1 = v₂ := hPr_short.2.1
      have hPr_e : dartPathEnd T Pr hPr.1 = u₂ := hPr_short.2.2.1
      have hPr_len : Pr.length = P.length := dartPathRev_length T P
      have hPr_reg : ∀ i : Fin (Pr.length - 1), G.deg (T.vert (Pr[i.val + 1]'(by omega))) = 6 := by
        intro i; by_contra hne6
        have ht : T.vert (Pr[i.val + 1]'(by omega)) ∈ (Pr.map T.vert).tail := by
          have hl : i.val < (Pr.map T.vert).tail.length := by simp
          have h0 : (Pr.map T.vert).tail[i.val]'hl = T.vert (Pr[i.val + 1]'(by omega)) := by
            rw [List.getElem_tail, List.getElem_map]
          rw [← h0]; exact List.getElem_mem hl
        rw [dartPathRev_tail_mem hP] at ht
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ht
        rw [List.getElem_tail, List.getElem_map] at hjeq
        have := hP_reg ⟨j, by simp at hj; omega⟩; rw [hjeq] at this; exact hne6 this
      have hPr_in : ∀ e ∈ Pr, e ∈ DiskD ∧ T.twin e ∈ DiskD := fun e he => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        have hjP : P.length - 1 - j < P.length := by rw [hPr_len] at hj; omega
        rw [dartPathRev_getElem]; have h := hCut_in_Disk _ (hP_in_Cut _ (List.getElem_mem hjP))
        exact ⟨h.2, by rw [T.twin_invol]; exact h.1⟩
      have hPr_vert_int : ∀ i : Fin (Pr.length - 1), ∀ d : D,
          T.vert d = T.vert (Pr[i.val + 1]'(by omega)) → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
        intro i d hd
        have ht : T.vert (Pr[i.val + 1]'(by omega)) ∈ (Pr.map T.vert).tail := by
          have hl : i.val < (Pr.map T.vert).tail.length := by simp
          have h0 : (Pr.map T.vert).tail[i.val]'hl = T.vert (Pr[i.val + 1]'(by omega)) := by
            rw [List.getElem_tail, List.getElem_map]
          rw [← h0]; exact List.getElem_mem hl
        rw [dartPathRev_tail_mem hP] at ht
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ht
        rw [List.getElem_tail, List.getElem_map] at hjeq
        exact hmem_F0_int _ (hCut_V _ (hP_in_Cut _ (List.getElem_mem (by simp at hj; omega)))) d (hd.trans hjeq.symm)
      have hnorm1 := end_branch_eNormSq_one G.toPlaneTri hD_nf hCut_tw hfr_nf hfr_tw hPr hPr_s hPr_e hPr_reg
        hPr_in hPr_vert_int (fun d hd => hmem_F0_int v₂ hv2_in_VT d hd)
        (fun d hd => hmem_F0_int u₂ hu2_in_VT d hd)
        (fun i z hz hc => by
          have hvi : T.vert (Pr[i.val + 1]'(by omega)) = T.vert (P[P.length - 1 - i.val]'(by omega)) := by
            rw [dartPathRev_getElem]
            change T.head (P[P.length - 1 - (i.val + 1)]'_) = _
            have h1 := hP.2 ⟨P.length - 1 - (i.val + 1), by omega⟩; dsimp only at h1
            exact h1.trans (by congr 2; omega)
          have hv_idx : P.length - 1 - i.val < P.length := by omega
          have hin : T.vert (Pr[i.val + 1]'(by omega)) ∈ V_P := by
            rw [hvi]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hv_idx)))
          have hv_ne_w : T.vert (Pr[i.val + 1]'(by omega)) ≠ w := by
            rw [hwv2, hvi]; exact hP_no_end _ (List.getElem_mem hv_idx)
          rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact absurd (hz.symm.trans hx') (fun h => hx_notVP (by rwa [← h]))
          · exact absurd (hz.symm.trans hx') (fun h => hx'_notVP (by rwa [← h]))
          · by_cases hj0 : j = 0
            · subst hj0; exact absurd (hz.symm.trans hQ_s) hv_ne_w
            · exact absurd (hz ▸ hin) (hQ_disj_VP j hj (by omega))
          · exact absurd (hz ▸ hin) (hQ_tw_in_VP j hj)
          · left; rw [hvi] at hz
            have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨P.length - 1 - i.val, by simp [hv_idx]⟩) (by simpa using hz)
            have hj_eq : j = P.length - 1 - i.val := congrArg Fin.val heq
            rw [dartPathRev_getElem, T.twin_invol]; congr 1
          · right; rw [hvi] at hz
            have hhd : T.head (P[j]'hj) = T.vert (P[P.length - 1 - i.val]'hv_idx) := hz
            have hjl : j + 1 < P.length := by
              by_contra hge; rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
              exact hP_no_end _ (List.getElem_mem hv_idx) (hhd.symm.trans hP_e)
            rw [hP.2 ⟨j, by omega⟩] at hhd
            have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨P.length - 1 - i.val, by simp [hv_idx]⟩) (by simpa using hhd)
            have hj_eq : j = P.length - 1 - (i.val + 1) := by have := congrArg Fin.val heq; dsimp only at this; omega
            rw [dartPathRev_getElem]; congr 2)
        (fun z hc hvz => by
          rcases hCut_at_Q0 z hc (hvz.trans hwv2.symm) with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact Or.inl rfl
          · exact absurd hvz (hP_no_end _ (List.getElem_mem hj))
          · right; have hhd : T.head (P[j]'hj) = v₂ := hvz
            by_cases hjl : j + 1 < P.length
            · rw [hP.2 ⟨j, by omega⟩] at hhd; exact absurd hhd (hP_no_end _ (List.getElem_mem hjl))
            · rw [dartPathRev_getElem]; congr 2; omega)
        (fun z hz hc => by
          have hu2_VP : u₂ ∈ V_P := by
            rw [← hP_s]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hPpos)))
          rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact absurd (hz.symm.trans hx') (fun h => hx_notVP (h ▸ hu2_VP))
          · exact absurd (hz.symm.trans hx') (fun h => hx'_notVP (h ▸ hu2_VP))
          · by_cases hj0 : j = 0
            · subst hj0; exact absurd ((hz.symm.trans hQ_s).trans hwv2) hu2v2
            · exact absurd (hz ▸ hu2_VP) (hQ_disj_VP j hj (by omega))
          · exact absurd (hz ▸ hu2_VP) (hQ_tw_in_VP j hj)
          · have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using hz.trans hP_s0.symm)
            have hj0 : j = 0 := congrArg Fin.val heq
            rw [List.getLast_eq_getElem, dartPathRev_getElem, T.twin_invol]; congr 1; omega
          · exfalso; have hhd : T.head (P[j]'hj) = u₂ := hz
            by_cases hjl : j + 1 < P.length
            · rw [hP.2 ⟨j, by omega⟩] at hhd
              have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
                (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using hhd.trans hP_s0.symm)
              have := congrArg Fin.val heq; dsimp only at this; omega
            · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
              exact hu2v2 (hhd.symm.trans hP_e))
        (hq0_v.trans hwv2) (hCut_in_Disk _ (hQ_in_Cut _ (List.getElem_mem hQpos)))
        (fun h => hQ_tw_in_VP 0 hQpos (by change T.vert (T.twin q0) ∈ V_P; rw [h, dartPathRev_getElem, T.twin_invol]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))))
        (Or.inr ⟨hdv2, hdu2⟩) ht_norm ht_pos ht_dir
      have hL1 := (shortest_reg_path_eNormSq hu2v2.symm hPr_short hPr_reg _).1.mp hnorm1
      rw [hPr_len] at hL1
      have hv0 : T.vert (P[0]'hPpos) = u₂ := hP_s
      have hh0 : T.head (P[0]'hPpos) = v₂ := by
        have he := hP_e; unfold dartPathEnd at he; rw [List.getLast_eq_getElem] at he
        exact (by congr 2; omega : T.head (P[0]'hPpos) = T.head (P[P.length - 1]'(by omega))).trans he
      exact ⟨P[0]'hPpos, hv0, hh0⟩
    · -- Case 1c: `0 < m < P.length` (`w` interior to `P`, `deg w = 6`)!
      have hm_pos : 0 < m := by omega
      have hm_lt : m < P.length := by omega
      have hwm : T.vert (P[m]'hm_lt) = w := hm_spec.1 hm_lt
      have hdeg_w6 : G.deg w = 6 := by rw [← hwm]; exact (by simpa [Nat.sub_add_cancel hm_pos] using hP_reg ⟨m - 1, by omega⟩)
      have hu2_VP : u₂ ∈ V_P := by
        rw [← hP_s]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hPpos)))
      set A₁ := dartPathRev T (P.take m)
      set A₂ := P.drop m
      have hlen_t : (P.take m).length = m := by simp [List.length_take, Nat.min_eq_left (le_of_lt hm_lt)]
      have hA1_len : A₁.length = m := by simp [A₁, dartPathRev_length, hlen_t]
      have hA2_len : A₂.length = P.length - m := List.length_drop
      have hT1_dp : DartPath T (P.take m) := ⟨by intro h; have := congrArg List.length h; simp [hlen_t] at this; omega, fun ⟨i, hi⟩ => by
        dsimp only; simp only [List.getElem_take]; exact hP.2 ⟨i, by rw [hlen_t] at hi; omega⟩⟩
      obtain ⟨hA₁, hA₁_s, hA₁_e⟩ := dartPathRev_isDartPath hT1_dp
      have hA₁_s' : dartPathStart T A₁ hA₁.1 = w := hA₁_s.trans (by
        unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [List.getElem_take]
        have h1 := hP.2 ⟨m - 1, by omega⟩; dsimp only at h1
        have hidx : (P.take m).length - 1 = m - 1 := by rw [hlen_t]
        calc T.head (P[(P.take m).length - 1]'(by rw [hlen_t]; omega))
            = T.head (P[m - 1]'(by omega)) := by congr 2
          _ = T.vert (P[m - 1 + 1]'(by omega)) := h1
          _ = T.vert (P[m]'hm_lt) := by congr 2; omega
          _ = w := hwm)
      have hA₁_e' : dartPathEnd T A₁ hA₁.1 = u₂ := hA₁_e.trans (by unfold dartPathStart; simp only [List.getElem_take]; exact hP_s)
      have hA₂ : DartPath T A₂ := ⟨by intro h; have := congrArg List.length h; simp [A₂] at this; omega, fun ⟨i, hi⟩ => by
        dsimp only; simp only [A₂, List.getElem_drop]
        have : m + (i + 1) = (m + i) + 1 := by omega
        simp only [this]; exact hP.2 ⟨m + i, by omega⟩⟩
      have hA₂_s' : dartPathStart T A₂ hA₂.1 = w := by unfold dartPathStart; simp [A₂, hwm]
      have hA₂_e' : dartPathEnd T A₂ hA₂.1 = v₂ := by
        unfold dartPathEnd; rw [← hP_e]; unfold dartPathEnd
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp only [A₂, List.getElem_drop]
        congr 2; rw [List.length_drop]; omega
      have hA₁_reg : ∀ i : Fin (A₁.length - 1), G.deg (T.vert (A₁[i.val + 1]'(by omega))) = 6 := by
        intro i; dsimp only [A₁]; rw [dartPathRev_getElem]
        change G.deg (T.head ((P.take m)[(P.take m).length - 1 - (i.val + 1)]'_)) = 6
        simp only [List.getElem_take, hlen_t]
        have h1 := hP.2 ⟨m - 1 - (i.val + 1), by omega⟩; dsimp only at h1
        rw [h1]; exact hP_reg ⟨m - 1 - (i.val + 1), by omega⟩
      have hA₂_reg : ∀ i : Fin (A₂.length - 1), G.deg (T.vert (A₂[i.val + 1]'(by omega))) = 6 := by
        intro i; simp only [A₂, List.getElem_drop]
        have := hP_reg ⟨m + i.val, by omega⟩
        simpa [Nat.add_assoc] using this
      set a1_0 := A₁[0]'(by omega)
      set a2_0 := A₂[0]'(by omega)
      have ha2_v : T.vert a2_0 = w := hA₂_s'
      have hCut_at_w : ∀ z ∈ Cut, T.vert z = w → z = q0 ∨ z = a1_0 ∨ z = a2_0 := by
        intro z hz hvz
        rcases hCut_at_Q0 z hz hvz with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact Or.inl rfl
        · right; right
          have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
            (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨m, by simp [hm_lt]⟩) (by simpa using hvz.trans hwm.symm)
          have hjm : j = m := congrArg Fin.val heq
          dsimp only [a2_0, A₂]; simp only [List.getElem_drop]; congr 1
        · right; left
          have hhd : T.head (P[j]'hj) = w := hvz
          have hjl : j + 1 < P.length := by
            by_contra hge; rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
            exact hP_no_end _ (List.getElem_mem hm_lt) (hwm.trans (hhd.symm.trans hP_e))
          rw [hP.2 ⟨j, by omega⟩] at hhd
          have heq := (List.nodup_iff_injective_getElem.mp hP_nod)
            (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨m, by simp [hm_lt]⟩) (by simpa using hhd.trans hwm.symm)
          have hjm : j = m - 1 := by have := congrArg Fin.val heq; dsimp only at this; omega
          dsimp only [a1_0, A₁]; rw [dartPathRev_getElem, List.getElem_take]; congr 2; simp; omega
      have ha1_ne_a2 : a1_0 ≠ a2_0 := fun h => by
        have hv1 := congrArg T.head h
        have h1 : T.head a1_0 = T.vert (P[m - 1]'(by omega)) := by
          dsimp only [a1_0, A₁]; rw [dartPathRev_getElem, List.getElem_take]; unfold DartTri.head; rw [T.twin_invol]; congr 2; simp; omega
        have h2 : T.head a2_0 = (if h : m + 1 < P.length then T.vert (P[m + 1]'h) else v₂) := by
          dsimp only [a2_0, A₂]; simp only [List.getElem_drop]
          by_cases hm1 : m + 1 < P.length
          · rw [dite_eq_left hm1]; exact hP.2 ⟨m, by omega⟩
          · rw [dite_eq_right hm1, show P[m + 0]'(by omega) = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]; exact hP_e
        rw [h1, h2] at hv1
        by_cases hm1 : m + 1 < P.length
        · rw [dite_eq_left hm1] at hv1
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
            (a₁ := ⟨m - 1, by simp; omega⟩) (a₂ := ⟨m + 1, by simp [hm1]⟩) (by simpa using hv1))
          dsimp only at this; omega
        · rw [dite_eq_right hm1] at hv1; exact hP_no_end _ (List.getElem_mem _) hv1
      have hq0_ne_a1 : q0 ≠ a1_0 := fun h => hQ_tw_in_VP 0 hQpos (by
        change T.vert (T.twin q0) ∈ V_P
        rw [h]; dsimp only [a1_0, A₁]; rw [dartPathRev_getElem, List.getElem_take, T.twin_invol]
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))))
      have hq0_ne_a2 : q0 ≠ a2_0 := fun h => hQ_tw_in_VP 0 hQpos (by
        change T.vert (T.twin q0) ∈ V_P
        rw [h]; dsimp only [a2_0, A₂]; simp only [List.getElem_drop]; exact hP_tw_in_VP m hm_lt)
      obtain ⟨r2, hr2_lt, hr2_eq⟩ := rotVInv_trans G.toPlaneTri a1_0 a2_0 (hA₁_s'.trans hA₂_s'.symm)
      obtain ⟨rQ, hrQ_lt, hrQ_eq⟩ := rotVInv_trans G.toPlaneTri a1_0 q0 (hA₁_s'.trans hq0_v.symm)
      have ha1_v : T.vert a1_0 = w := hA₁_s'
      rw [ha1_v, hdeg_w6] at hr2_lt hrQ_lt
      have hr2_pos : 0 < r2 := Nat.pos_of_ne_zero fun h => ha1_ne_a2 (by rw [h] at hr2_eq; exact hr2_eq)
      have hrQ_pos : 0 < rQ := Nat.pos_of_ne_zero fun h => hq0_ne_a1 (by rw [h] at hrQ_eq; exact hrQ_eq.symm)
      have hr2_ne_rQ : r2 ≠ rQ := fun h => hq0_ne_a2 (by rw [← hrQ_eq, ← h, hr2_eq])
      have hArm1 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hA₁ hA₁_reg
        (fun e he => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hjP : m - 1 - j < P.length := by rw [hA1_len] at hj; omega
          rw [dartPathRev_getElem, List.getElem_take]; simp only [hlen_t]
          have h := hCut_in_Disk _ (hP_in_Cut _ (List.getElem_mem hjP))
          exact ⟨h.2, by rw [T.twin_invol]; exact h.1⟩)
        (fun i z hz => by
          rw [dartPathRev_getElem, List.getElem_take] at hz; simp only [hlen_t] at hz
          have h1 := hP.2 ⟨m - 1 - (i.val + 1), by omega⟩; dsimp only at h1
          exact hmem_F0_int _ (hCut_V _ (hP_in_Cut _ (List.getElem_mem _))) z (hz.trans h1))
        (fun z hz => hmem_F0_int u₂ hu2_in_VT z (hz.trans hA₁_e'))
        (fun i z hz hc => by
          rw [dartPathRev_getElem, List.getElem_take] at hz; simp only [hlen_t] at hz
          have hv_idx : m - 1 - i.val < P.length := by omega
          have h1 := hP.2 ⟨m - 1 - (i.val + 1), by omega⟩; dsimp only at h1
          have hi_lt : i.val + 1 < m := by
            have h1 : i.val < m - 1 := Nat.lt_of_lt_of_eq i.isLt (congrArg (· - 1) hA1_len)
            omega
          have hidx_eq : m - 1 - (i.val + 1) + 1 = m - 1 - i.val := by omega
          have hvi : T.vert z = T.vert (P[m - 1 - i.val]'hv_idx) := by
            calc T.vert z = T.head (P[m - 1 - (i.val + 1)]'(by omega)) := hz
              _ = T.vert (P[m - 1 - (i.val + 1) + 1]'(by omega)) := h1
              _ = T.vert (P[m - 1 - i.val]'hv_idx) := by congr 2
          have hP_VP : T.vert (P[m - 1 - i.val]'hv_idx) ∈ V_P :=
            Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hv_idx)))
          have hin : T.vert z ∈ V_P := hvi ▸ hP_VP
          have hne_w : T.vert z ≠ w := fun hw' => by
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨m - 1 - i.val, by simp [hv_idx]⟩) (a₂ := ⟨m, by simp [hm_lt]⟩) (by simpa using hvi.symm.trans (hw'.trans hwm.symm)))
            dsimp only at this; omega
          rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact absurd (hvi.symm.trans hx') (fun h => hx_notVP (by rwa [← h]))
          · exact absurd (hvi.symm.trans hx') (fun h => hx'_notVP (by rwa [← h]))
          · by_cases hj0 : j = 0
            · subst hj0; exact absurd hQ_s hne_w
            · exact absurd hin (hQ_disj_VP j hj (by omega))
          · exact absurd hin (hQ_tw_in_VP j hj)
          · left; have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨m - 1 - i.val, by simp [hv_idx]⟩) (by simpa using hvi))
            dsimp only at this; rw [dartPathRev_getElem, List.getElem_take, T.twin_invol]; congr 1; omega
          · right; have hhd : T.head (P[j]'hj) = T.vert (P[m - 1 - i.val]'hv_idx) := hvi
            have hjl : j + 1 < P.length := by
              by_contra hge; rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
              exact hP_no_end _ (List.getElem_mem hv_idx) (hhd.symm.trans hP_e)
            rw [hP.2 ⟨j, by omega⟩] at hhd
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨m - 1 - i.val, by simp [hv_idx]⟩) (by simpa using hhd))
            dsimp only at this; rw [dartPathRev_getElem, List.getElem_take]; congr 2; omega)
        (fun z hz hc => by
          rw [hA₁_e'] at hz
          rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact absurd (hz.symm.trans hx') (fun h => hx_notVP (h ▸ hu2_VP))
          · exact absurd (hz.symm.trans hx') (fun h => hx'_notVP (h ▸ hu2_VP))
          · by_cases hj0 : j = 0
            · subst hj0; exact absurd ((hz.symm.trans hQ_s).trans hwm.symm) (fun h => by
                have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
                  (a₁ := ⟨m, by simp [hm_lt]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using h.symm.trans hP_s0.symm))
                dsimp only at this; omega)
            · exact absurd (hz ▸ hu2_VP) (hQ_disj_VP j hj (by omega))
          · exact absurd (hz ▸ hu2_VP) (hQ_tw_in_VP j hj)
          · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using hz.trans hP_s0.symm))
            dsimp only at this
            have hj0 : j = 0 := this
            rw [List.getLast_eq_getElem, dartPathRev_getElem, List.getElem_take, T.twin_invol]
            have : (P.take m).length - 1 - (A₁.length - 1) = j := by rw [hlen_t, hA1_len]; omega
            congr 1; exact this.symm
          · exfalso; have hhd : T.head (P[j]'hj) = u₂ := hz
            by_cases hjl : j + 1 < P.length
            · rw [hP.2 ⟨j, by omega⟩] at hhd
              have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
                (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using hhd.trans hP_s0.symm))
              dsimp only at this; omega
            · rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
              exact hu2v2 (hhd.symm.trans hP_e))
      have hArm2 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hA₂ hA₂_reg
        (fun e he => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          simp only [A₂, List.getElem_drop]; exact hCut_in_Disk _ (hP_in_Cut _ (List.getElem_mem _)))
        (fun i z hz => by
          simp only [A₂, List.getElem_drop] at hz
          exact hmem_F0_int _ (hCut_V _ (hP_in_Cut _ (List.getElem_mem _))) z hz)
        (fun z hz => hmem_F0_int v₂ hv2_in_VT z (hz.trans hA₂_e'))
        (fun i z hz hc => by
          simp only [A₂, List.getElem_drop] at hz ⊢
          have hin : T.vert z ∈ V_P := hz ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))
          have hne_w : T.vert z ≠ w := fun hw' => by
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨m + (i.val + 1), by simp; omega⟩) (a₂ := ⟨m, by simp [hm_lt]⟩) (by simpa using hz.symm.trans (hw'.trans hwm.symm)))
            dsimp only at this; omega
          have hP_VP : G.T.vert (P[m + (i.val + 1)]'(by omega)) ∈ V_P :=
            Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)))
          rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact absurd (hz.symm.trans hx') (fun h => hx_notVP (by rw [← h]; exact hP_VP))
          · exact absurd (hz.symm.trans hx') (fun h => hx'_notVP (by rw [← h]; exact hP_VP))
          · by_cases hj0 : j = 0
            · subst hj0; exact absurd hQ_s hne_w
            · exact absurd hin (hQ_disj_VP j hj (by omega))
          · exact absurd hin (hQ_tw_in_VP j hj)
          · right; have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨m + (i.val + 1), by simp; omega⟩) (by simpa using hz))
            dsimp only at this; congr 1
          · left; have hhd : T.head (P[j]'hj) = T.vert (P[m + (i.val + 1)]'(by omega)) := hz
            have hjl : j + 1 < P.length := by
              by_contra hge; rw [show P[j]'hj = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hhd
              exact hP_no_end _ (List.getElem_mem _) (hhd.symm.trans hP_e)
            rw [hP.2 ⟨j, by omega⟩] at hhd
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
              (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨m + (i.val + 1), by simp; omega⟩) (by simpa using hhd))
            dsimp only at this; congr 2; omega)
        (fun z hz hc => by
          rw [hA₂_e'] at hz
          rcases hCut_at z hc with ⟨_, hx'⟩ | ⟨_, hx'⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact absurd (hz.symm.trans hx') (fun h => hx_notVP (by rw [← h]; simp [V_P]))
          · exact absurd (hz.symm.trans hx') (fun h => hx'_notVP (by rw [← h]; simp [V_P]))
          · by_cases hj0 : j = 0
            · subst hj0; exact absurd ((hz.symm.trans hQ_s).trans hwm.symm) (hP_no_end _ (List.getElem_mem hm_lt)).symm
            · exact absurd (by rw [hz]; simp [V_P]) (hQ_disj_VP j hj (by omega))
          · exact absurd (by rw [hz]; simp [V_P]) (hQ_tw_in_VP j hj)
          · exact absurd hz (hP_no_end _ (List.getElem_mem hj))
          · have hhd : T.head (P[j]'hj) = v₂ := hz
            by_cases hjl : j + 1 < P.length
            · rw [hP.2 ⟨j, by omega⟩] at hhd; exact absurd hhd (hP_no_end _ (List.getElem_mem hjl))
            · rw [List.getLast_eq_getElem]; dsimp only [A₂]; simp only [List.getElem_drop]; congr 2; rw [List.length_drop]; omega)
      obtain ⟨dir₀, hdisp_eq⟩ := path_split_disp_eq G.toPlaneTri P hP hP_reg hm_pos hm_lt hA₁ hA₁_reg hA₂ hA₂_reg hr2_pos hr2_lt hr2_eq
      set α := (frame a1_0).2
      set a₁ := ∑ i : Fin A₁.length, unitVec (pathDirs G.toPlaneTri A₁ hA₁ hA₁_reg 0 i)
      set a₂ := ∑ i : Fin A₂.length, unitVec (pathDirs G.toPlaneTri A₂ hA₂ hA₂_reg (-Fin.ofNat 6 r2) i)
      have hΔ1 : (∑ i : Fin A₁.length, unitVec (pathDirs G.toPlaneTri A₁ hA₁ hA₁_reg α i)) = rotEis α a₁ := by
        simpa using sum_unitVec_pathDirs_shift G.toPlaneTri A₁ hA₁ hA₁_reg α 0
      have hst_tw_a1 : (stepTwin (frame (T.twin a1_0))).1 = eAdd (frame a1_0).1 (rotEis α (eSub a₁ (rotEis 5 a₁))) ∧
          (stepTwin (frame (T.twin a1_0))).2 = α + 5 := by
        have ht0 := hArm1.2.2.1 ⟨0, by rw [hA1_len]; exact hm_pos⟩; dsimp only at ht0
        rw [hA₁_e', hdu2, hΔ1] at ht0
        have hk5 : (-Fin.ofNat 6 7 : Fin 6) = 5 := by decide
        rw [ht0, ← EisIso.applyFrame_stepTwin, stepTwin_invol, hk5]
        unfold EisIso.applyFrame EisIso.rotAround EisIso.apply; dsimp only
        refine ⟨?_, add_comm _ _⟩
        have hrot_s : ∀ (m : Fin 6) (u : Eis), rotEis m (eSub u (rotEis 5 u)) = eSub (rotEis m u) (rotEis 5 (rotEis m u)) :=
          fun m ⟨x, y⟩ => by fin_cases m <;> (ext <;> simp [rotEis, eSub] <;> ring)
        rw [hrot_s]
        generalize (frame a1_0).1 = p; generalize rotEis α a₁ = d0
        rcases p with ⟨px, py⟩; rcases d0 with ⟨dx, dy⟩
        ext <;> simp [eAdd, eSub, rotEis] <;> ring
      have hst_tw_a2 : ∀ (p2 : Eis), (frame a2_0).1 = p2 → (frame a2_0).2 = (α + 5) - Fin.ofNat 6 r2 →
          (stepTwin (frame (T.twin a2_0))).1 = eAdd p2 (rotEis (α + 5) (eSub a₂ (rotEis 1 a₂))) ∧
          (stepTwin (frame (T.twin a2_0))).2 = α - Fin.ofNat 6 r2 := by
        intro p2 hp2 hd2
        have ht0 := hArm2.2.2.1 ⟨0, by omega⟩; dsimp only at ht0
        have hΔ2 : (∑ i : Fin A₂.length, unitVec (pathDirs G.toPlaneTri A₂ hA₂ hA₂_reg (frame a2_0).2 i)) = rotEis (α + 5) a₂ := by
          rw [hd2, show (α + 5) - Fin.ofNat 6 r2 = (α + 5) + (-Fin.ofNat 6 r2) by abel]
          exact sum_unitVec_pathDirs_shift G.toPlaneTri A₂ hA₂ hA₂_reg (α + 5) (-Fin.ofNat 6 r2)
        rw [hA₂_e', hdv2, hΔ2, hp2] at ht0
        have hk1 : (-Fin.ofNat 6 5 : Fin 6) = 1 := by decide
        rw [ht0, ← EisIso.applyFrame_stepTwin, stepTwin_invol, hk1]
        unfold EisIso.applyFrame EisIso.rotAround EisIso.apply; dsimp only
        refine ⟨?_, by rw [hd2, show 1 + (α + 5 - Fin.ofNat 6 r2) = α - Fin.ofNat 6 r2 + (1 + 5) by abel, show (1 + 5 : Fin 6) = 0 by decide, add_zero]⟩
        have hrot_s : ∀ (m : Fin 6) (u : Eis), rotEis m (eSub u (rotEis 1 u)) = eSub (rotEis m u) (rotEis 1 (rotEis m u)) :=
          fun m ⟨x, y⟩ => by fin_cases m <;> (ext <;> simp [rotEis, eSub] <;> ring)
        rw [hrot_s, show A₂[0] = a2_0 from rfl, hp2]
        generalize p2 = p; generalize rotEis (α + 5) a₂ = d0
        rcases p with ⟨px, py⟩; rcases d0 with ⟨dx, dy⟩
        ext <;> simp [eAdd, eSub, rotEis] <;> ring
      have hst_tw_q0 : stepTwin (frame (T.twin q0)) = (eAdd (frame q0).1 t, (frame q0).2) := by
        refine Prod.ext ?_ (by unfold stepTwin; dsimp only; rw [ht_dir]; unfold stepTwin; dsimp only; abel)
        unfold stepTwin; dsimp only; rw [ht_pos, ht_dir]; unfold stepTwin; dsimp only
        have hc := unitVec_opp (frame q0).2
        generalize (frame q0).1 = p; generalize t = tt
        generalize unitVec (frame q0).2 = u at hc ⊢
        generalize unitVec ((frame q0).2 + 3) = v at hc ⊢
        rcases p with ⟨px, py⟩; rcases tt with ⟨tx, ty⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
        have hx := congrArg Prod.fst hc; have hy := congrArg Prod.snd hc
        simp only [eAdd] at hx hy ⊢; exact Prod.ext (by omega) (by omega)
      have ha1_in_D := hCut_in_Disk a1_0 (by dsimp only [a1_0, A₁]; rw [dartPathRev_getElem, List.getElem_take]; exact hCut_tw _ (hP_in_Cut _ (List.getElem_mem _)))
      have ha2_in_D := hCut_in_Disk a2_0 (by dsimp only [a2_0, A₂]; simp only [List.getElem_drop]; exact hP_in_Cut _ (List.getElem_mem _))
      have hq0_in_D := hCut_in_Disk q0 (hQ_in_Cut _ (List.getElem_mem hQpos))
      have hw_int : ∀ z : D, T.vert z = w → z ∈ DiskD ∧ T.twin z ∈ DiskD :=
        fun z hz => hmem_F0_int w (hwm ▸ Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hm_lt))))) z hz
      have hnorm_diff : eNormSq (eSub a₂ a₁) = 1 := by
        rcases lt_or_gt_of_ne hr2_ne_rQ with hlt | hgt
        · -- Order `a1_0, a2_0, q0`!
          have hs1 := frame_step_cw_gap G.toPlaneTri hD_nf hCut_tw hfr_nf hfr_tw (d₁ := T.twin a1_0) (d₂ := a2_0) (r := r2)
            hr2_pos (by rw [T.twin_invol, ha1_v, hdeg_w6]; exact hr2_lt) (by rwa [T.twin_invol]) ha1_in_D.2
            (fun z hz => hw_int z (hz.trans (by rw [T.twin_invol, ha1_v])))
            (fun k hk1 hk2 hc => by
              rw [T.twin_invol] at hc
              rcases hCut_at_w _ hc (by rw [vert_rotVInv_iter, ha1_v]) with h1 | h2 | h3
              · rw [← hrQ_eq] at h1
                have hd : T.rotVInv^[rQ - k] (T.rotVInv^[k] a1_0) = T.rotVInv^[k] a1_0 := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), h1]
                exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd
              · exact rotVInv_inj_lt G.toPlaneTri a1_0 hk1 (by rw [ha1_v, hdeg_w6]; omega) h2
              · rw [← hr2_eq] at h3
                have hd : T.rotVInv^[r2 - k] (T.rotVInv^[k] a1_0) = T.rotVInv^[k] a1_0 := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), h3]
                exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd)
          have hs2 := frame_step_cw_gap G.toPlaneTri hD_nf hCut_tw hfr_nf hfr_tw (d₁ := T.twin a2_0) (d₂ := q0) (r := rQ - r2)
            (by omega) (by rw [T.twin_invol, ha2_v, hdeg_w6]; omega)
            (by rw [T.twin_invol, ← hr2_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hrQ_eq]) ha2_in_D.2
            (fun z hz => hw_int z (hz.trans (by rw [T.twin_invol, ha2_v])))
            (fun k hk1 hk2 hc => by
              rw [T.twin_invol] at hc
              rw [← hr2_eq, ← Function.iterate_add_apply] at hc
              rcases hCut_at_w _ hc (by rw [vert_rotVInv_iter, ha1_v]) with h1 | h2 | h3
              · rw [← hrQ_eq] at h1
                have hd : T.rotVInv^[rQ - (k + r2)] (T.rotVInv^[k + r2] a1_0) = T.rotVInv^[k + r2] a1_0 := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), h1]
                exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd
              · exact rotVInv_inj_lt G.toPlaneTri a1_0 (by omega) (by rw [ha1_v, hdeg_w6]; omega) h2
              · rw [← hr2_eq] at h3
                have hd : T.rotVInv^[k] (T.rotVInv^[r2] a1_0) = T.rotVInv^[r2] a1_0 := by
                  rw [← Function.iterate_add_apply, h3]
                exact rotVInv_inj_lt G.toPlaneTri _ hk1 (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd)
          have hs3 := frame_step_cw_gap G.toPlaneTri hD_nf hCut_tw hfr_nf hfr_tw (d₁ := T.twin q0) (d₂ := a1_0) (r := 6 - rQ)
            (by omega) (by rw [T.twin_invol, hq0_v, hdeg_w6]; omega)
            (by rw [T.twin_invol, ← hrQ_eq, ← Function.iterate_add_apply,
                    show 6 - rQ + rQ = G.deg (T.vert a1_0) by rw [ha1_v, hdeg_w6]; omega]
                exact rotVInv_pow_deg G.toPlaneTri a1_0) hq0_in_D.2
            (fun z hz => hw_int z (hz.trans (by rw [T.twin_invol, hq0_v])))
            (fun k hk1 hk2 hc => by
              rw [T.twin_invol] at hc
              rw [← hrQ_eq, ← Function.iterate_add_apply] at hc
              rcases hCut_at_w _ hc (by rw [vert_rotVInv_iter, ha1_v]) with h1 | h2 | h3
              · rw [← hrQ_eq] at h1
                have hd : T.rotVInv^[k] (T.rotVInv^[rQ] a1_0) = T.rotVInv^[rQ] a1_0 := by
                  rw [← Function.iterate_add_apply, h1]
                exact rotVInv_inj_lt G.toPlaneTri _ hk1 (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd
              · exact rotVInv_inj_lt G.toPlaneTri a1_0 (by omega) (by rw [ha1_v, hdeg_w6]; omega) h2
              · rw [← hr2_eq] at h3
                have hd : T.rotVInv^[k + rQ - r2] (T.rotVInv^[r2] a1_0) = T.rotVInv^[r2] a1_0 := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), h3]
                exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd)
          have h2 := hst_tw_a2 (frame a2_0).1 rfl (by rw [hs1.2, hst_tw_a1.2])
          have hclose : (frame a1_0).1 = eAdd (eAdd (eAdd (frame a1_0).1 (rotEis α (eSub a₁ (rotEis 5 a₁))))
              (rotEis (α + 5) (eSub a₂ (rotEis 1 a₂)))) t := by
            conv_lhs => rw [hs3.1, hst_tw_q0, hs2.1, h2.1, hs1.1, hst_tw_a1.1]
          exact pairs_case1_alg_mid α (frame a1_0).1 a₁ a₂ t hclose ht_norm
        · -- Order `a1_0, q0, a2_0`!
          have hs1 := frame_step_cw_gap G.toPlaneTri hD_nf hCut_tw hfr_nf hfr_tw (d₁ := T.twin a1_0) (d₂ := q0) (r := rQ)
            hrQ_pos (by rw [T.twin_invol, ha1_v, hdeg_w6]; exact hrQ_lt) (by rwa [T.twin_invol]) ha1_in_D.2
            (fun z hz => hw_int z (hz.trans (by rw [T.twin_invol, ha1_v])))
            (fun k hk1 hk2 hc => by
              rw [T.twin_invol] at hc
              rcases hCut_at_w _ hc (by rw [vert_rotVInv_iter, ha1_v]) with h1 | h2 | h3
              · rw [← hrQ_eq] at h1
                have hd : T.rotVInv^[rQ - k] (T.rotVInv^[k] a1_0) = T.rotVInv^[k] a1_0 := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), h1]
                exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd
              · exact rotVInv_inj_lt G.toPlaneTri a1_0 hk1 (by rw [ha1_v, hdeg_w6]; omega) h2
              · rw [← hr2_eq] at h3
                have hd : T.rotVInv^[r2 - k] (T.rotVInv^[k] a1_0) = T.rotVInv^[k] a1_0 := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), h3]
                exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd)
          have hs2 := frame_step_cw_gap G.toPlaneTri hD_nf hCut_tw hfr_nf hfr_tw (d₁ := T.twin q0) (d₂ := a2_0) (r := r2 - rQ)
            (by omega) (by rw [T.twin_invol, hq0_v, hdeg_w6]; omega)
            (by rw [T.twin_invol, ← hrQ_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hr2_eq]) hq0_in_D.2
            (fun z hz => hw_int z (hz.trans (by rw [T.twin_invol, hq0_v])))
            (fun k hk1 hk2 hc => by
              rw [T.twin_invol] at hc
              rw [← hrQ_eq, ← Function.iterate_add_apply] at hc
              rcases hCut_at_w _ hc (by rw [vert_rotVInv_iter, ha1_v]) with h1 | h2 | h3
              · rw [← hrQ_eq] at h1
                have hd : T.rotVInv^[k] (T.rotVInv^[rQ] a1_0) = T.rotVInv^[rQ] a1_0 := by
                  rw [← Function.iterate_add_apply, h1]
                exact rotVInv_inj_lt G.toPlaneTri _ hk1 (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd
              · exact rotVInv_inj_lt G.toPlaneTri a1_0 (by omega) (by rw [ha1_v, hdeg_w6]; omega) h2
              · rw [← hr2_eq] at h3
                have hd : T.rotVInv^[r2 - (k + rQ)] (T.rotVInv^[k + rQ] a1_0) = T.rotVInv^[k + rQ] a1_0 := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), h3]
                exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd)
          have hs3 := frame_step_cw_gap G.toPlaneTri hD_nf hCut_tw hfr_nf hfr_tw (d₁ := T.twin a2_0) (d₂ := a1_0) (r := 6 - r2)
            (by omega) (by rw [T.twin_invol, ha2_v, hdeg_w6]; omega)
            (by rw [T.twin_invol, ← hr2_eq, ← Function.iterate_add_apply,
                    show 6 - r2 + r2 = G.deg (T.vert a1_0) by rw [ha1_v, hdeg_w6]; omega]
                exact rotVInv_pow_deg G.toPlaneTri a1_0) ha2_in_D.2
            (fun z hz => hw_int z (hz.trans (by rw [T.twin_invol, ha2_v])))
            (fun k hk1 hk2 hc => by
              rw [T.twin_invol] at hc
              rw [← hr2_eq, ← Function.iterate_add_apply] at hc
              rcases hCut_at_w _ hc (by rw [vert_rotVInv_iter, ha1_v]) with h1 | h2 | h3
              · rw [← hrQ_eq] at h1
                have hd : T.rotVInv^[k + r2 - rQ] (T.rotVInv^[rQ] a1_0) = T.rotVInv^[rQ] a1_0 := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), h1]
                exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd
              · exact rotVInv_inj_lt G.toPlaneTri a1_0 (by omega) (by rw [ha1_v, hdeg_w6]; omega) h2
              · rw [← hr2_eq] at h3
                have hd : T.rotVInv^[k] (T.rotVInv^[r2] a1_0) = T.rotVInv^[r2] a1_0 := by
                  rw [← Function.iterate_add_apply, h3]
                exact rotVInv_inj_lt G.toPlaneTri _ hk1 (by rw [vert_rotVInv_iter, ha1_v, hdeg_w6]; omega) hd)
          have h2 := hst_tw_a2 (frame a2_0).1 rfl (by
            rw [hs2.2, congrArg Prod.snd hst_tw_q0, hs1.2, hst_tw_a1.2]
            have hnat : Fin.ofNat 6 (r2 - rQ) = Fin.ofNat 6 r2 - Fin.ofNat 6 rQ := by
              ext; simp only [Fin.val_ofNat, Fin.val_sub]; omega
            rw [hnat]; abel)
          have hclose : (frame a1_0).1 = eAdd (eAdd (eAdd (frame a1_0).1 (rotEis α (eSub a₁ (rotEis 5 a₁))))
              (rotEis (α + 5) (eSub a₂ (rotEis 1 a₂)))) t := by
            conv_lhs => rw [hs3.1, h2.1, hs2.1, hst_tw_q0, hs1.1, hst_tw_a1.1]
            generalize (frame a1_0).1 = p; generalize rotEis α (eSub a₁ (rotEis 5 a₁)) = u
            generalize rotEis (α + 5) (eSub a₂ (rotEis 1 a₂)) = v; generalize t = tt
            rcases p with ⟨px, py⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩; rcases tt with ⟨tx, ty⟩
            ext <;> simp [eAdd] <;> ring
          exact pairs_case1_alg_mid α (frame a1_0).1 a₁ a₂ t hclose ht_norm
      rw [← hdisp_eq] at hnorm_diff
      have hL1 := (shortest_reg_path_eNormSq hu2v2 hPshort hP_reg dir₀).1.mp hnorm_diff
      omega

end ExcessTwoPairsCase1

end Conjectures.ArxivProblems.TriangularMinusOneAux
