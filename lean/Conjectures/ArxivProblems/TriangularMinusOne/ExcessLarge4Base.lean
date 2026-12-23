import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4Deg8

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.3c (ExcessLarge4Base):
- `no_P4_C4`: rules out `C_4` on `totalP = 4` (via `rule_square` + `no_P4_crit_matching` / `flip_one_crit` + `no_homotopy_7755_tri`).
- `no_P4_K13`: rules out `K_{1,3}` on `totalP = 4` (via `rule_star` + `link7_of_deg7`).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7.3.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge4Base

variable {D V : Type*}

/-- **No `C_4` on `totalP = 4`**: `rule_square` gives `≥ 2` critical edges; opposite pairs die via
`no_P4_crit_matching`, and adjacent pairs flip to a `7-7-5-5` homotopy plane with a facial
`(c, d, M)` triangle, killed by `no_homotopy_7755_tri`. -/
theorem no_P4_C4 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (hnod : ([a, b, c, d] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c)
    (hcd : G_p.toPlaneTri.adj c d) (hda : G_p.toPlaneTri.adj d a)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_bd : ¬ G_p.toPlaneTri.adj b d) : False := by
  have hP4_le : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hdeg4 : ∀ v : V, 4 ≤ G_p.deg v := G_p.deg_ge_four
  have hn := hnod
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
  have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
  have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
  have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
  have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
  have h_cd : c ≠ d := hn.2.2.1
  have hsq : 2 ≤ (Finset.univ.filter (fun i : Fin 4 =>
      match i.val with
      | 0 => G_p.isCriticalEdge a b | 1 => G_p.isCriticalEdge b c
      | 2 => G_p.isCriticalEdge c d | _ => G_p.isCriticalEdge d a)).card :=
    G_p.rule_square hP4_le (by omega) (by omega) (by omega) (by omega)
      h_ab h_ac h_ad h_bc h_bd h_cd hab hbc hcd hda
  have hopp_ne : ∀ e : D, G_p.toPlaneTri.oppLeft e ≠ G_p.toPlaneTri.oppRight e := fun e heq => by
    have hv1 : G_p.T.vert (G_p.T.rotV e) = G_p.T.vert e := G_p.T.vert_rotV e
    have hv2 : G_p.T.vert (G_p.T.rotVInv e) = G_p.T.vert e := by
      unfold DartTri.rotVInv; rw [G_p.T.vert_nextF, G_p.T.twin_invol]
    have hh1 : G_p.T.head (G_p.T.rotV e) = G_p.toPlaneTri.oppLeft e := by
      unfold DartTri.head DartTri.rotV PlaneTri.oppLeft; rw [G_p.T.twin_invol]
    have hh2 : G_p.T.head (G_p.T.rotVInv e) = G_p.toPlaneTri.oppRight e := by
      unfold DartTri.head DartTri.rotVInv PlaneTri.oppRight DartTri.prevF
      rw [← G_p.T.vert_nextF]
    have hpar : G_p.T.rotV e = G_p.T.rotVInv e :=
      G_p.no_parallel (G_p.T.rotV e) (G_p.T.rotVInv e) (hv1.trans hv2.symm)
        (hh1.trans (heq.trans hh2.symm))
    have hrot2 : G_p.T.rotV^[2] e = e := by
      change G_p.T.rotV (G_p.T.rotV e) = e
      rw [hpar, G_p.T.rotV_rotVInv]
    exact G_p.rotV_inj_lt e 2 (by omega) (by have := hdeg4 (G_p.T.vert e); omega) hrot2
  have hkill_opp : ∀ {x1 y1 x2 y2 : V},
      x1 ≠ x2 → x1 ≠ y2 → y1 ≠ x2 → y1 ≠ y2 →
      G_p.isCriticalEdge x1 y1 → G_p.isCriticalEdge x2 y2 → False := by
    intro x1 y1 x2 y2 h11 h12 h21 h22 hc1 hc2
    obtain ⟨d1, h1v, h1h, h1p1, h1p2, h1l, h1r⟩ := crit_dart G_p hc1
    obtain ⟨d2, h2v, h2h, h2p1, h2p2, h2l, h2r⟩ := crit_dart G_p hc2
    refine no_P4_crit_matching G G_p hG hP4 (d1 := d1) (d2 := d2) ⟨?_, ?_⟩
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨h1v ▸ h1p1, h1h ▸ h1p2, h1l, h1r⟩
      · exact ⟨h2v ▸ h2p1, h2h ▸ h2p2, h2l, h2r⟩
    · exact List.Pairwise.cons (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        rw [h1v, h1h, h2v, h2h]; exact ⟨h11, h12, h21, h22⟩)
        (List.Pairwise.cons (by simp) List.Pairwise.nil)
  have hkill_adj : ∀ {x y z t : V},
      x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t →
      G_p.deg x = 7 → G_p.deg y = 7 → G_p.deg z = 7 → G_p.deg t = 7 →
      G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z →
      G_p.toPlaneTri.adj z t → G_p.toPlaneTri.adj t x →
      ¬ G_p.toPlaneTri.adj x z → ¬ G_p.toPlaneTri.adj y t →
      G_p.isCriticalEdge x y → G_p.isCriticalEdge y z → False := by
    intro x y z t hxy hxz hxt hyz hyt hzt hdx hdy hdz hdt h_xy h_yz h_zt h_tx h_nxz h_nyt hcr1 hcr2
    have hchord : G_p.toPlaneTri.isChordless [x, y, z, t] :=
      isChordless_four_of_pos G_p hP4_le (by omega) (by omega) (by omega) (by omega)
        hxy hxz hxt hyz hyt hzt h_xy h_yz h_zt h_tx
    obtain ⟨M, hM_not, hM4, hM_adj, _⟩ := (G_p.lemma_cycles_4_5 hchord).1 rfl
    have hM_ne_x : M ≠ x := fun h => hM_not (by simp [h])
    have hM_ne_y : M ≠ y := fun h => hM_not (by simp [h])
    have hM_ne_z : M ≠ z := fun h => hM_not (by simp [h])
    have hM_ne_t : M ≠ t := fun h => hM_not (by simp [h])
    have hMx : G_p.toPlaneTri.adj M x := hM_adj x (by simp)
    have hMy : G_p.toPlaneTri.adj M y := hM_adj y (by simp)
    have hMz : G_p.toPlaneTri.adj M z := hM_adj z (by simp)
    have hMt : G_p.toPlaneTri.adj M t := hM_adj t (by simp)
    have hbf_xyM := G_p.three_cycle_facial x y M h_xy (G_p.toPlaneTri.adj_symm hMy) hMx
    have hbf_yzM := G_p.three_cycle_facial y z M h_yz (G_p.toPlaneTri.adj_symm hMz) hMy
    have hbf_ztM := G_p.three_cycle_facial z t M h_zt (G_p.toPlaneTri.adj_symm hMt) hMz
    obtain ⟨d1, h1v, h1h, h1px, h1py, h1L, h1R⟩ := crit_dart G_p hcr1
    obtain ⟨d2, h2v, h2h, h2py, h2pz, h2L, h2R⟩ := crit_dart G_p hcr2
    have hM_opp1 : G_p.toPlaneTri.oppLeft d1 = M ∨ G_p.toPlaneTri.oppRight d1 = M :=
      (G_p.boundsFace_adj_and_opp hbf_xyM).2.2.2.1 d1 (Or.inl ⟨h1v, h1h⟩)
    have hM_opp2 : G_p.toPlaneTri.oppLeft d2 = M ∨ G_p.toPlaneTri.oppRight d2 = M :=
      (G_p.boundsFace_adj_and_opp hbf_yzM).2.2.2.1 d2 (Or.inl ⟨h2v, h2h⟩)
    let w1 : V := if G_p.toPlaneTri.oppLeft d1 = M then G_p.toPlaneTri.oppRight d1
      else G_p.toPlaneTri.oppLeft d1
    let w2 : V := if G_p.toPlaneTri.oppLeft d2 = M then G_p.toPlaneTri.oppRight d2
      else G_p.toPlaneTri.oppLeft d2
    have hw1_ne_M : w1 ≠ M := by
      dsimp only [w1]; split_ifs with h
      · exact fun heq => hopp_ne d1 (h.trans heq.symm)
      · exact h
    have hw2_ne_M : w2 ≠ M := by
      dsimp only [w2]; split_ifs with h
      · exact fun heq => hopp_ne d2 (h.trans heq.symm)
      · exact h
    have hw1_lt : G_p.deg w1 < 6 := by dsimp only [w1]; split_ifs <;> assumption
    have hw2_lt : G_p.deg w2 < 6 := by dsimp only [w2]; split_ifs <;> assumption
    have hw1_adj : G_p.toPlaneTri.adj x w1 ∧ G_p.toPlaneTri.adj y w1 := by
      have haL : G_p.toPlaneTri.adj x (G_p.toPlaneTri.oppLeft d1) ∧
          G_p.toPlaneTri.adj y (G_p.toPlaneTri.oppLeft d1) :=
        ⟨h1v ▸ G_p.toPlaneTri.adj_vert_oppLeft d1, h1h ▸ G_p.toPlaneTri.adj_head_oppLeft d1⟩
      have haR : G_p.toPlaneTri.adj x (G_p.toPlaneTri.oppRight d1) ∧
          G_p.toPlaneTri.adj y (G_p.toPlaneTri.oppRight d1) := by
        have hbfR : G_p.toPlaneTri.boundsFace x y (G_p.toPlaneTri.oppRight d1) :=
          Or.inr ⟨G_p.T.twin d1, h1h, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact h1v, rfl⟩
        have ha := G_p.boundsFace_adj_and_opp hbfR
        exact ⟨ha.2.1, ha.2.2.1⟩
      dsimp only [w1]; split_ifs; exact haR; exact haL
    have hw2_adj : G_p.toPlaneTri.adj y w2 ∧ G_p.toPlaneTri.adj z w2 := by
      have haL : G_p.toPlaneTri.adj y (G_p.toPlaneTri.oppLeft d2) ∧
          G_p.toPlaneTri.adj z (G_p.toPlaneTri.oppLeft d2) :=
        ⟨h2v ▸ G_p.toPlaneTri.adj_vert_oppLeft d2, h2h ▸ G_p.toPlaneTri.adj_head_oppLeft d2⟩
      have haR : G_p.toPlaneTri.adj y (G_p.toPlaneTri.oppRight d2) ∧
          G_p.toPlaneTri.adj z (G_p.toPlaneTri.oppRight d2) := by
        have hbfR : G_p.toPlaneTri.boundsFace y z (G_p.toPlaneTri.oppRight d2) :=
          Or.inr ⟨G_p.T.twin d2, h2h, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact h2v, rfl⟩
        have ha := G_p.boundsFace_adj_and_opp hbfR
        exact ⟨ha.2.1, ha.2.2.1⟩
      dsimp only [w2]; split_ifs; exact haR; exact haL
    have hw1_not : w1 ≠ x ∧ w1 ≠ y ∧ w1 ≠ z ∧ w1 ≠ t :=
      ⟨fun h => by rw [h] at hw1_lt; omega, fun h => by rw [h] at hw1_lt; omega,
       fun h => by rw [h] at hw1_lt; omega, fun h => by rw [h] at hw1_lt; omega⟩
    have hw2_not : w2 ≠ x ∧ w2 ≠ y ∧ w2 ≠ z ∧ w2 ≠ t :=
      ⟨fun h => by rw [h] at hw2_lt; omega, fun h => by rw [h] at hw2_lt; omega,
       fun h => by rw [h] at hw2_lt; omega, fun h => by rw [h] at hw2_lt; omega⟩
    have hw1_ne_w2 : w1 ≠ w2 := fun heq => by
      obtain ⟨dx, hdx⟩ := G_p.exists_dart x
      let Nx : Finset V := (Finset.range (G_p.deg x)).image (fun i => G_p.T.head (G_p.T.rotV^[i] dx))
      have hNx_iff : ∀ u : V, u ∈ Nx ↔ G_p.toPlaneTri.adj x u := fun u => by
        constructor
        · intro hu
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          refine ⟨G_p.T.rotV^[i] dx, ?_, rfl⟩
          have hv_iter : ∀ n : ℕ, G_p.T.vert (G_p.T.rotV^[n] dx) = x := fun n => by
            induction n with
            | zero => exact hdx
            | succ n ih =>
              rw [Function.iterate_succ_apply', G_p.T.vert_rotV, ih]
          exact hv_iter i
        · rintro ⟨e, he1, he2⟩
          obtain ⟨k, hk, hkeq⟩ := G_p.rotV_trans dx e (hdx.trans he1.symm)
          rw [hdx] at hk
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [hkeq, he2]⟩
      let S : Finset V := Nx.filter (fun u => G_p.toPlaneTri.adj z u)
      have hcard_le := (G_p.lemma_common_neighbors hxz h_nxz S
        (fun u => by simp [S, hNx_iff])).1
      have hsub : ({y, t, M, w1} : Finset V) ⊆ S := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [S, Finset.mem_filter, hNx_iff]
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨h_xy, G_p.toPlaneTri.adj_symm h_yz⟩
        · exact ⟨G_p.toPlaneTri.adj_symm h_tx, h_zt⟩
        · exact ⟨G_p.toPlaneTri.adj_symm hMx, G_p.toPlaneTri.adj_symm hMz⟩
        · exact ⟨hw1_adj.1, heq ▸ hw2_adj.2⟩
      have hcard4 : ({y, t, M, w1} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hyt, hM_ne_y.symm, hw1_not.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hM_ne_t.symm, hw1_not.2.2.2.symm]),
            Finset.card_insert_of_notMem (by simp [hw1_ne_M.symm]),
            Finset.card_singleton]
      have := Finset.card_le_card hsub; omega
    -- Degree accounting: totalN = 4, negExc M = 2, negExc w1 ≥ 1, negExc w2 ≥ 1
    have hmem_supp : ∀ v : V, G_p.deg v ≠ 6 → v ∈ G_p.suppV := fun v hv => by
      by_contra h
      have h0 := G_p.toPlaneTri.defc_eq_zero_of_notMem h
      unfold PlaneTri.defc at h0; omega
    have hN4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
    have hM2 : G_p.toPlaneTri.negExc M = 2 := by unfold PlaneTri.negExc; omega
    have h1_ge : 1 ≤ G_p.toPlaneTri.negExc w1 := by unfold PlaneTri.negExc; omega
    have h2_ge : 1 ≤ G_p.toPlaneTri.negExc w2 := by unfold PlaneTri.negExc; omega
    have hsum3_le : ∑ v ∈ ({M, w1, w2} : Finset V), G_p.toPlaneTri.negExc v ≤ 4 := by
      rw [← hN4]; unfold PlaneTri.totalN
      refine Finset.sum_le_sum_of_subset (fun v hv => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h
      · rw [h]; exact hmem_supp M (by omega)
      · rw [h]; exact hmem_supp w1 (by omega)
      · rw [h]; exact hmem_supp w2 (by omega)
    have hsum3_val : ∑ v ∈ ({M, w1, w2} : Finset V), G_p.toPlaneTri.negExc v =
        G_p.toPlaneTri.negExc M + G_p.toPlaneTri.negExc w1 + G_p.toPlaneTri.negExc w2 := by
      rw [Finset.sum_insert (by simp [hw1_ne_M.symm, hw2_ne_M.symm]),
          Finset.sum_insert (by simp [hw1_ne_w2]), Finset.sum_singleton]; ring
    have hsum3_raw : G_p.toPlaneTri.negExc M + G_p.toPlaneTri.negExc w1 + G_p.toPlaneTri.negExc w2 ≤ 4 := by
      rw [← hsum3_val]; exact hsum3_le
    have hw1_5 : G_p.deg w1 = 5 := by
      have hM' : 6 - G_p.deg M = 2 := hM2
      have h1' : 1 ≤ 6 - G_p.deg w1 := h1_ge
      have h2' : 1 ≤ 6 - G_p.deg w2 := h2_ge
      have hsum' : (6 - G_p.deg M) + (6 - G_p.deg w1) + (6 - G_p.deg w2) ≤ 4 := hsum3_raw
      omega
    have hw2_5 : G_p.deg w2 = 5 := by
      have hM' : 6 - G_p.deg M = 2 := hM2
      have h1' : 1 ≤ 6 - G_p.deg w1 := h1_ge
      have h2' : 1 ≤ 6 - G_p.deg w2 := h2_ge
      have hsum' : (6 - G_p.deg M) + (6 - G_p.deg w1) + (6 - G_p.deg w2) ≤ 4 := hsum3_raw
      omega
    have hneg_only : ∀ v : V, G_p.deg v < 6 → v = M ∨ v = w1 ∨ v = w2 := fun v hv => by
      by_contra hno; push Not at hno
      have h4_le : ∑ u ∈ ({v, M, w1, w2} : Finset V), G_p.toPlaneTri.negExc u ≤ 4 := by
        rw [← hN4]; unfold PlaneTri.totalN
        refine Finset.sum_le_sum_of_subset (fun u hu => ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h | h
        · rw [h]; exact hmem_supp v (by omega)
        · rw [h]; exact hmem_supp M (by omega)
        · rw [h]; exact hmem_supp w1 (by omega)
        · rw [h]; exact hmem_supp w2 (by omega)
      rw [Finset.sum_insert (by simp [hno.1, hno.2.1, hno.2.2]), hsum3_val] at h4_le
      have hv_ge : 1 ≤ G_p.toPlaneTri.negExc v := by unfold PlaneTri.negExc; omega
      omega
    have hpos_only : ∀ v : V, 6 < G_p.deg v → v = x ∨ v = y ∨ v = z ∨ v = t := fun v hv => by
      by_contra hno; push Not at hno
      have h5_le : ∑ u ∈ ({v, x, y, z, t} : Finset V), G_p.toPlaneTri.posExc u ≤ 4 := by
        rw [← hP4]; unfold PlaneTri.totalP
        refine Finset.sum_le_sum_of_subset (fun u hu => ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h | h | h
        · rw [h]; exact hmem_supp v (by omega)
        · rw [h]; exact hmem_supp x (by omega)
        · rw [h]; exact hmem_supp y (by omega)
        · rw [h]; exact hmem_supp z (by omega)
        · rw [h]; exact hmem_supp t (by omega)
      rw [Finset.sum_insert (by simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]),
          Finset.sum_insert (by simp [hxy, hxz, hxt]),
          Finset.sum_insert (by simp [hyz, hyt]),
          Finset.sum_insert (by simp [hzt]), Finset.sum_singleton] at h5_le
      unfold PlaneTri.posExc at h5_le; omega
    -- Flip d1 (`x-y`) → `G'` has `z(7), t(7), M(5), w2(5)` and facial triangle `(z, t, M)`!
    obtain ⟨G', _, _, hdeg'_eq, hout, _, _, _, _⟩ :=
      flip_one_crit G G_p hG hP4 (d := d1) ⟨h1v ▸ h1px, h1h ▸ h1py, h1L, h1R⟩
    have hpair_d1 : (G_p.toPlaneTri.oppLeft d1 = M ∧ G_p.toPlaneTri.oppRight d1 = w1) ∨
        (G_p.toPlaneTri.oppLeft d1 = w1 ∧ G_p.toPlaneTri.oppRight d1 = M) := by
      dsimp only [w1]
      rcases hM_opp1 with hL | hR
      · left; exact ⟨hL, by simp [hL]⟩
      · right
        have hne : G_p.toPlaneTri.oppLeft d1 ≠ M := fun h => hopp_ne d1 (h.trans hR.symm)
        exact ⟨by simp [hne], hR⟩
    have hdeg'_calc : ∀ v : V, (G'.deg v : ℤ) = (G_p.deg v : ℤ) -
        (if v = x ∨ v = y then 1 else 0) + (if v = M ∨ v = w1 then 1 else 0) := fun v => by
      have h := hdeg'_eq v; rw [h1v, h1h] at h
      have hor : (v = G_p.toPlaneTri.oppLeft d1 ∨ v = G_p.toPlaneTri.oppRight d1) ↔
          (v = M ∨ v = w1) := by
        rcases hpair_d1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, or_comm]
      simpa only [hor] using h
    have hdz' : G'.deg z = 7 := by
      have h := hdeg'_calc z
      simp [hxz.symm, hyz.symm, hM_ne_z.symm, hw1_not.2.2.1.symm, hdz] at h; omega
    have hdt' : G'.deg t = 7 := by
      have h := hdeg'_calc t
      simp [hxt.symm, hyt.symm, hM_ne_t.symm, hw1_not.2.2.2.symm, hdt] at h; omega
    have hdM' : G'.deg M = 5 := by
      have h := hdeg'_calc M
      simp [hM_ne_x, hM_ne_y, hM4] at h; omega
    have hdw2' : G'.deg w2 = 5 := by
      have h := hdeg'_calc w2
      simp [hw2_not.1, hw2_not.2.1, hw2_ne_M, hw1_ne_w2.symm, hw2_5] at h; omega
    have honly' : ∀ v : V, G'.deg v ≠ 6 → v = z ∨ v = t ∨ v = M ∨ v = w2 := fun v hv => by
      have h := hdeg'_calc v
      by_cases hx' : v = x
      · subst hx'; simp [hM_ne_x.symm, hw1_not.1.symm, hdx] at h; omega
      by_cases hy' : v = y
      · subst hy'; simp [hM_ne_y.symm, hw1_not.2.1.symm, hdy] at h; omega
      by_cases hw1' : v = w1
      · subst hw1'; simp [hw1_not.1, hw1_not.2.1, hw1_5] at h; omega
      by_cases hM' : v = M
      · exact Or.inr (Or.inr (Or.inl hM'))
      by_cases hz' : v = z
      · exact Or.inl hz'
      by_cases ht' : v = t
      · exact Or.inr (Or.inl ht')
      by_cases hw2' : v = w2
      · exact Or.inr (Or.inr (Or.inr hw2'))
      have h6 : G_p.deg v = 6 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases hneg_only v hlt with rfl | rfl | rfl <;> contradiction
        · rcases hpos_only v hgt with rfl | rfl | rfl | rfl <;> contradiction
      simp [hx', hy', hM', hw1', h6] at h; omega
    -- Transport `boundsFace z t M` across `flip_one_crit` (all darts in face `{z, t, M}` avoid `{x, y}`).
    have hnot_dia : ∀ e : D, G_p.T.vert e ≠ x → G_p.T.vert e ≠ y →
        G_p.T.head e ≠ x → G_p.T.head e ≠ y → e ∉ dartDia G_p.T d1 := by
      intro e hvx hvy hhx hhy hmem
      simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hvx h1v
      · exact hvy (by rw [G_p.T.vert_nextF]; exact h1h)
      · exact hhx (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact h1v)
      · exact hvy h1h
      · exact hvx (by rw [G_p.T.vert_nextF, G_p.T.twin_invol]; exact h1v)
      · exact hhy (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact h1h)
    have hbf_ztM' : G'.toPlaneTri.boundsFace z t M := by
      have htrans_face : ∀ {p q : V}, p ≠ x → p ≠ y → q ≠ x → q ≠ y →
          G_p.toPlaneTri.isFace p q M → G'.toPlaneTri.isFace p q M := by
        intro p q hpx hpy hqx hqy ⟨e, hpe, hqe, hMe⟩
        have he_out : e ∉ dartDia G_p.T d1 :=
          hnot_dia e (hpe ▸ hpx) (hpe ▸ hpy) (hqe ▸ hqx) (hqe ▸ hqy)
        have hpf_out : G_p.T.prevF e ∉ dartDia G_p.T d1 :=
          hnot_dia (G_p.T.prevF e)
            (by change G_p.toPlaneTri.oppLeft e ≠ x; rw [hMe]; exact hM_ne_x)
            (by change G_p.toPlaneTri.oppLeft e ≠ y; rw [hMe]; exact hM_ne_y)
            (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF, hpe]; exact hpx)
            (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF, hpe]; exact hpy)
        refine ⟨e, (hout e he_out).2.2.2.1.trans hpe, (hout e he_out).2.2.2.2.trans hqe, ?_⟩
        unfold PlaneTri.oppLeft
        rw [(hout e he_out).2.2.1, (hout (G_p.T.prevF e) hpf_out).2.2.2.1]
        exact hMe
      rcases hbf_ztM with h1 | h2
      · exact Or.inl (htrans_face hxz.symm hyz.symm hxt.symm hyt.symm h1)
      · exact Or.inr (htrans_face hxt.symm hyt.symm hxz.symm hyz.symm h2)
    exact no_homotopy_7755_tri G' hzt hM_ne_z.symm hw2_not.2.2.1.symm
      hM_ne_t.symm hw2_not.2.2.2.symm hw2_ne_M.symm
      hdz' hdt' hdM' hdw2' honly' hbf_ztM'
  -- Case split on the ≥ 2 critical edges in the 4-cycle `[a, b, c, d]`.
  let cr : Fin 4 → Prop := fun i =>
    match i.val with
    | 0 => G_p.isCriticalEdge a b | 1 => G_p.isCriticalEdge b c
    | 2 => G_p.isCriticalEdge c d | _ => G_p.isCriticalEdge d a
  by_cases h02 : cr 0 ∧ cr 2
  · exact hkill_opp h_ac h_ad h_bc h_bd h02.1 h02.2
  by_cases h13 : cr 1 ∧ cr 3
  · exact hkill_opp h_bd h_ab.symm h_cd h_ac.symm h13.1 h13.2
  by_cases h01 : cr 0 ∧ cr 1
  · exact hkill_adj h_ab h_ac h_ad h_bc h_bd h_cd hdeg7.1 hdeg7.2.1 hdeg7.2.2.1 hdeg7.2.2.2
      hab hbc hcd hda hno_ac hno_bd h01.1 h01.2
  by_cases h12 : cr 1 ∧ cr 2
  · exact hkill_adj h_bc h_bd h_ab.symm h_cd h_ac.symm h_ad.symm hdeg7.2.1 hdeg7.2.2.1 hdeg7.2.2.2 hdeg7.1
      hbc hcd hda hab hno_bd (fun h => hno_ac (G_p.toPlaneTri.adj_symm h)) h12.1 h12.2
  by_cases h23 : cr 2 ∧ cr 3
  · exact hkill_adj h_cd h_ac.symm h_bc.symm h_ad.symm h_bd.symm h_ab hdeg7.2.2.1 hdeg7.2.2.2 hdeg7.1 hdeg7.2.1
      hcd hda hab hbc (fun h => hno_ac (G_p.toPlaneTri.adj_symm h)) (fun h => hno_bd (G_p.toPlaneTri.adj_symm h)) h23.1 h23.2
  by_cases h30 : cr 3 ∧ cr 0
  · exact hkill_adj h_ad.symm h_bd.symm h_cd.symm h_ab h_ac h_bc hdeg7.2.2.2 hdeg7.1 hdeg7.2.1 hdeg7.2.2.1
      hda hab hbc hcd (fun h => hno_bd (G_p.toPlaneTri.adj_symm h)) hno_ac h30.1 h30.2
  have hle1 : (Finset.univ.filter cr).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    have hi' : cr i := (Finset.mem_filter.mp hi).2
    have hj' : cr j := (Finset.mem_filter.mp hj).2
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd ⟨hi', hj'⟩ h01
    · exact absurd ⟨hi', hj'⟩ h02
    · exact absurd ⟨hj', hi'⟩ h30
    · exact absurd ⟨hj', hi'⟩ h01
    · rfl
    · exact absurd ⟨hi', hj'⟩ h12
    · exact absurd ⟨hi', hj'⟩ h13
    · exact absurd ⟨hj', hi'⟩ h02
    · exact absurd ⟨hj', hi'⟩ h12
    · rfl
    · exact absurd ⟨hi', hj'⟩ h23
    · exact absurd ⟨hi', hj'⟩ h30
    · exact absurd ⟨hj', hi'⟩ h13
    · exact absurd ⟨hj', hi'⟩ h23
    · rfl
  change 2 ≤ (Finset.univ.filter cr).card at hsq
  omega

set_option maxHeartbeats 1200000 in
/-- **No `K_{1,3}` on `totalP = 4`**: `c ~ {a, b, d}` (all `deg 7`, `{a, b, d}` independent). -/
theorem no_P4_K13 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {c a b d : V} (hnod : ([c, a, b, d] : List V).Nodup)
    (hdeg7 : G_p.deg c = 7 ∧ G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg d = 7)
    (hPeq : G_p.posVerts = {c, a, b, d})
    (hca : G_p.toPlaneTri.adj c a) (hcb : G_p.toPlaneTri.adj c b) (hcd : G_p.toPlaneTri.adj c d)
    (hno_ab : ¬ G_p.toPlaneTri.adj a b) (hno_ad : ¬ G_p.toPlaneTri.adj a d) (hno_bd : ¬ G_p.toPlaneTri.adj b d) :
    False := by
  have hP4_le : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hdeg4 := G_p.deg_ge_four
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ca : c ≠ a := by tauto
  have h_cb : c ≠ b := by tauto
  have h_cd : c ≠ d := by tauto
  have h_ab : a ≠ b := by tauto
  have h_ad : a ≠ d := by tauto
  have h_bd : b ≠ d := by tauto
  have hstar : 2 ≤ (({a, b, d} : Finset V).filter (fun x => G_p.isCriticalEdge c x)).card :=
    G_p.rule_star hP4_le (c := c) (by omega) (L := {a, b, d})
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega)
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      (by
        rw [Finset.sum_insert (by simp [h_ab, h_ad]),
            Finset.sum_insert (by simp [h_bd]), Finset.sum_singleton]
        unfold PlaneTri.defc; omega)
  obtain ⟨f, hfv, hf_rot, hf_inj, hf_adj, hf_opp, hf_iff⟩ := link7_of_deg7 G_p hdeg7.1
  -- `{a, b, d}` is an independent set of size 3 in `C_7` → up to rotation, `{f 0, f 2, f 4}`!
  obtain ⟨ia, hia⟩ := (hf_iff a).mp hca
  obtain ⟨ib, hib⟩ := (hf_iff b).mp hcb
  obtain ⟨id_, hid⟩ := (hf_iff d).mp hcd
  have hno_step : ∀ i j : Fin 7, G_p.T.head (f i) ∈ ({a, b, d} : Finset V) →
      G_p.T.head (f j) ∈ ({a, b, d} : Finset V) → j ≠ i + 1 := by
    intro i j hi hj heq
    have hadj_ij : G_p.toPlaneTri.adj (G_p.T.head (f i)) (G_p.T.head (f j)) := heq ▸ hf_adj i
    have hne : G_p.T.head (f i) ≠ G_p.T.head (f j) := hf_inj.ne (by rw [heq]; fin_cases i <;> decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with h1 | h1 | h1 <;> rcases hj with h2 | h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2] at hadj_ij; exact hno_ab hadj_ij
    · rw [h1, h2] at hadj_ij; exact hno_ad hadj_ij
    · rw [h1, h2] at hadj_ij; exact hno_ab (G_p.toPlaneTri.adj_symm hadj_ij)
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2] at hadj_ij; exact hno_bd hadj_ij
    · rw [h1, h2] at hadj_ij; exact hno_ad (G_p.toPlaneTri.adj_symm hadj_ij)
    · rw [h1, h2] at hadj_ij; exact hno_bd (G_p.toPlaneTri.adj_symm hadj_ij)
    · exact hne (h1.trans h2.symm)
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin 7,
      ({G_p.T.head (f r0), G_p.T.head (f (r0 + 2)), G_p.T.head (f (r0 + 4))} : Finset V) = {a, b, d} := by
    have hS : ({ia, ib, id_} : Finset (Fin 7)).card = 3 := by
      have h1 : ia ≠ ib := fun h => h_ab (hia.symm.trans (h ▸ hib))
      have h2 : ia ≠ id_ := fun h => h_ad (hia.symm.trans (h ▸ hid))
      have h3 : ib ≠ id_ := fun h => h_bd (hib.symm.trans (h ▸ hid))
      simp [h1, h2, h3]
    have hfind : ∃ r0 : Fin 7, r0 ∈ ({ia, ib, id_} : Finset (Fin 7)) ∧
        r0 + 2 ∈ ({ia, ib, id_} : Finset (Fin 7)) ∧ r0 + 4 ∈ ({ia, ib, id_} : Finset (Fin 7)) := by
      have h12 : ib ≠ ia + 1 ∧ ia ≠ ib + 1 := ⟨fun h => hno_step ia ib (by simp [hia]) (by simp [hib]) h,
        fun h => hno_step ib ia (by simp [hib]) (by simp [hia]) h⟩
      have h13 : id_ ≠ ia + 1 ∧ ia ≠ id_ + 1 := ⟨fun h => hno_step ia id_ (by simp [hia]) (by simp [hid]) h,
        fun h => hno_step id_ ia (by simp [hid]) (by simp [hia]) h⟩
      have h23 : id_ ≠ ib + 1 ∧ ib ≠ id_ + 1 := ⟨fun h => hno_step ib id_ (by simp [hib]) (by simp [hid]) h,
        fun h => hno_step id_ ib (by simp [hid]) (by simp [hib]) h⟩
      have hne12 : ia ≠ ib := fun h => h_ab (hia.symm.trans (h ▸ hib))
      have hne13 : ia ≠ id_ := fun h => h_ad (hia.symm.trans (h ▸ hid))
      have hne23 : ib ≠ id_ := fun h => h_bd (hib.symm.trans (h ▸ hid))
      have hdec : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
          j ≠ i + 1 → i ≠ j + 1 → k ≠ i + 1 → i ≠ k + 1 → k ≠ j + 1 → j ≠ k + 1 →
          ∃ r : Fin 7, (r = i ∨ r = j ∨ r = k) ∧ (r + 2 = i ∨ r + 2 = j ∨ r + 2 = k) ∧
            (r + 4 = i ∨ r + 4 = j ∨ r + 4 = k) := by decide
      obtain ⟨r0, h0, h2, h4⟩ := hdec ia ib id_ hne12 hne13 hne23 h12.1 h12.2 h13.1 h13.2 h23.1 h23.2
      exact ⟨r0, by simpa only [Finset.mem_insert, Finset.mem_singleton] using h0,
        by simpa only [Finset.mem_insert, Finset.mem_singleton] using h2,
        by simpa only [Finset.mem_insert, Finset.mem_singleton] using h4⟩
    obtain ⟨r0, h0, h2, h4⟩ := hfind
    refine ⟨r0, ?_⟩
    have hsub : ({G_p.T.head (f r0), G_p.T.head (f (r0 + 2)), G_p.T.head (f (r0 + 4))} : Finset V) ⊆ {a, b, d} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx h0 h2 h4 ⊢
      rcases hx with rfl | rfl | rfl
      · rcases h0 with rfl | rfl | rfl <;> simp [hia, hib, hid]
      · rcases h2 with rfl | rfl | rfl <;> simp [hia, hib, hid]
      · rcases h4 with rfl | rfl | rfl <;> simp [hia, hib, hid]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have hc3_l : ({G_p.T.head (f r0), G_p.T.head (f (r0 + 2)), G_p.T.head (f (r0 + 4))} : Finset V).card = 3 := by
      simp [hf_inj.ne (by fin_cases r0 <;> decide : r0 ≠ r0 + 2),
        hf_inj.ne (by fin_cases r0 <;> decide : r0 ≠ r0 + 4),
        hf_inj.ne (by fin_cases r0 <;> decide : r0 + 2 ≠ r0 + 4)]
    have hc3_r : ({a, b, d} : Finset V).card ≤ 3 := Finset.card_le_three
    omega
  let v : Fin 7 → V := fun i => G_p.T.head (f (r0 + i))
  let df : Fin 7 → D := fun i => f (r0 + i)
  have hv_inj : Function.Injective v := fun i j hij => by
    have := hf_inj hij; exact add_left_cancel this
  have hv_adj : ∀ i : Fin 7, G_p.toPlaneTri.adj (v i) (v (i + 1)) := fun i => by
    dsimp only [v]; rw [show r0 + (i + 1) = r0 + i + 1 from (add_assoc r0 i 1).symm]; exact hf_adj (r0 + i)
  have hv_opp : ∀ i : Fin 7, G_p.toPlaneTri.oppLeft (df i) = v (i - 1) ∧ G_p.toPlaneTri.oppRight (df i) = v (i + 1) := fun i => by
    have h := hf_opp (r0 + i)
    dsimp only [df, v]; rw [show r0 + (i - 1) = r0 + i - 1 from (add_sub_assoc r0 i 1).symm,
      show r0 + (i + 1) = r0 + i + 1 from (add_assoc r0 i 1).symm]; exact h
  have hv_opp0 : G_p.toPlaneTri.oppLeft (df 0) = v 6 ∧ G_p.toPlaneTri.oppRight (df 0) = v 1 := by
    simpa only [show (0 : Fin 7) - 1 = 6 by decide, show (0 : Fin 7) + 1 = 1 by decide] using hv_opp 0
  have hv_opp2 : G_p.toPlaneTri.oppLeft (df 2) = v 1 ∧ G_p.toPlaneTri.oppRight (df 2) = v 3 := by
    simpa only [show (2 : Fin 7) - 1 = 1 by decide, show (2 : Fin 7) + 1 = 3 by decide] using hv_opp 2
  have hv_opp4 : G_p.toPlaneTri.oppLeft (df 4) = v 3 ∧ G_p.toPlaneTri.oppRight (df 4) = v 5 := by
    simpa only [show (4 : Fin 7) - 1 = 3 by decide, show (4 : Fin 7) + 1 = 5 by decide] using hv_opp 4
  have hv_deg7 : ∀ i ∈ ({0, 2, 4} : Finset (Fin 7)), G_p.deg (v i) = 7 := fun i hi => by
    have hm : v i ∈ ({a, b, d} : Finset V) := by
      rw [← hr0]; simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl
      · left; simp [v]
      · right; left; simp [v]
      · right; right; simp [v]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> (rw [h]; first | exact hdeg7.2.1 | exact hdeg7.2.2.1 | exact hdeg7.2.2.2)
  have hv_ne_c : ∀ i : Fin 7, v i ≠ c := fun i h => by
    have hadj : G_p.toPlaneTri.adj c (v i) := ⟨df i, hfv (r0 + i), rfl⟩
    rw [h] at hadj
    rcases hadj with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
  have hcrit_ge2 : 2 ≤ (({0, 2, 4} : Finset (Fin 7)).filter (fun i => G_p.isCriticalEdge c (v i))).card := by
    have hbij : (({0, 2, 4} : Finset (Fin 7)).filter (fun i => G_p.isCriticalEdge c (v i))).card =
        (({a, b, d} : Finset V).filter (fun x => G_p.isCriticalEdge c x)).card := by
      refine Finset.card_bij (fun i _ => v i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter] at hi ⊢
        refine ⟨?_, hi.2⟩; rw [← hr0]; simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi.1 with rfl | rfl | rfl <;> simp [v]
      · intro i _ j _ hij; exact hv_inj hij
      · intro x hx; simp only [Finset.mem_filter] at hx
        have hxm := hx.1; rw [← hr0] at hxm; simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
        rcases hxm with rfl | rfl | rfl
        · exact ⟨0, by simp [v, hx.2], by simp [v]⟩
        · exact ⟨2, by simp [v, hx.2], by simp [v]⟩
        · exact ⟨4, by simp [v, hx.2], by simp [v]⟩
    rw [hbij]; exact hstar
  have hcrit_pair : (G_p.isCriticalEdge c (v 0) ∧ G_p.isCriticalEdge c (v 4)) ∨
      (G_p.isCriticalEdge c (v 0) ∧ G_p.isCriticalEdge c (v 2)) ∨
      (G_p.isCriticalEdge c (v 2) ∧ G_p.isCriticalEdge c (v 4)) := by
    by_contra hn; push Not at hn
    by_cases h0 : G_p.isCriticalEdge c (v 0)
    · have hsub : ({0, 2, 4} : Finset (Fin 7)).filter (fun i => G_p.isCriticalEdge c (v i)) ⊆ {0} := fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi.1 with rfl | rfl | rfl; rfl; exact absurd hi.2 (hn.2.1 h0); exact absurd hi.2 (hn.1 h0)
      have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
    · by_cases h2 : G_p.isCriticalEdge c (v 2)
      · have hsub : ({0, 2, 4} : Finset (Fin 7)).filter (fun i => G_p.isCriticalEdge c (v i)) ⊆ {2} := fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi.1 with rfl | rfl | rfl; exact absurd hi.2 h0; rfl; exact absurd hi.2 (hn.2.2 h2)
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
      · have hsub : ({0, 2, 4} : Finset (Fin 7)).filter (fun i => G_p.isCriticalEdge c (v i)) ⊆ {4} := fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi.1 with rfl | rfl | rfl; exact absurd hi.2 h0; exact absurd hi.2 h2; rfl
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  have hcrit_opp : ∀ i : Fin 7, G_p.isCriticalEdge c (v i) → G_p.deg (v (i - 1)) < 6 ∧ G_p.deg (v (i + 1)) < 6 := by
    intro i hc_i
    obtain ⟨d', hdv, hdh, _, _, hdl, hdr⟩ := crit_dart G_p hc_i
    have heq : d' = df i := G_p.no_parallel d' (df i) (hdv.trans (hfv (r0 + i)).symm) hdh
    rw [heq] at hdl hdr
    exact ⟨(hv_opp i).1 ▸ hdl, (hv_opp i).2 ▸ hdr⟩
  have hPeq_v : G_p.posVerts = {c, v 0, v 2, v 4} := by
    rw [hPeq, ← hr0]; ext x; simp [v]
  -- Helper: if `deg (v 6), deg (v 1), deg (v 3) < 6`, handle flip on `df 0` and `df 2`!
  have hkill_02 : G_p.isCriticalEdge c (v 0) → G_p.isCriticalEdge c (v 2) → False := by
    intro hc0 hc2
    have ⟨hd6, hd1⟩ := hcrit_opp 0 hc0
    have ⟨_, hd3⟩ := hcrit_opp 2 hc2
    change G_p.deg (v (0 - 1)) < 6 at hd6; rw [show (0 : Fin 7) - 1 = 6 by decide] at hd6
    change G_p.deg (v (0 + 1)) < 6 at hd1; rw [show (0 : Fin 7) + 1 = 1 by decide] at hd1
    change G_p.deg (v (2 + 1)) < 6 at hd3; rw [show (2 : Fin 7) + 1 = 3 by decide] at hd3
    have hd_full0 : 6 < G_p.deg (G_p.T.vert (df 0)) ∧ 6 < G_p.deg (G_p.T.head (df 0)) ∧
        G_p.deg (G_p.toPlaneTri.oppLeft (df 0)) < 6 ∧ G_p.deg (G_p.toPlaneTri.oppRight (df 0)) < 6 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfv]; omega
      · change 6 < G_p.deg (v 0); rw [hv_deg7 0 (by simp)]; omega
      · rw [hv_opp0.1]; exact hd6
      · rw [hv_opp0.2]; exact hd1
    have hd_full2 : 6 < G_p.deg (G_p.T.vert (df 2)) ∧ 6 < G_p.deg (G_p.T.head (df 2)) ∧
        G_p.deg (G_p.toPlaneTri.oppLeft (df 2)) < 6 ∧ G_p.deg (G_p.toPlaneTri.oppRight (df 2)) < 6 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfv]; omega
      · change 6 < G_p.deg (v 2); rw [hv_deg7 2 (by simp)]; omega
      · rw [hv_opp2.1]; exact hd1
      · rw [hv_opp2.2]; exact hd3
    have hflip0_kill_3 : G_p.deg (v 1) = 5 → G_p.deg (v 3) = 5 → False := fun h1_5 h3_5 => by
      obtain ⟨G', hP'2, hdeg'4, hdeg'_eq, _, _, hadj_gen, _⟩ := flip_one_crit G G_p hG hP4 hd_full0
      have hv_in : G'.deg (v 2) = 7 ∧ G'.deg (v 4) = 7 ∧ G'.deg (v 3) = 5 := by
        have hv0 : G_p.T.vert (df 0) = c := hfv _
        have hh0 : G_p.T.head (df 0) = v 0 := rfl
        have hoL0 : G_p.toPlaneTri.oppLeft (df 0) = v 6 := hv_opp0.1
        have hoR0 : G_p.toPlaneTri.oppRight (df 0) = v 1 := hv_opp0.2
        refine ⟨?_, ?_, ?_⟩
        · have := hdeg'_eq (v 2); rw [hv0, hh0, hoL0, hoR0] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (2 : Fin 7) ≠ 0), hv_inj.ne (by decide : (2 : Fin 7) ≠ 6),
            hv_inj.ne (by decide : (2 : Fin 7) ≠ 1), hv_deg7 2 (by simp)] at this; omega
        · have := hdeg'_eq (v 4); rw [hv0, hh0, hoL0, hoR0] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (4 : Fin 7) ≠ 0), hv_inj.ne (by decide : (4 : Fin 7) ≠ 6),
            hv_inj.ne (by decide : (4 : Fin 7) ≠ 1), hv_deg7 4 (by simp)] at this; omega
        · have := hdeg'_eq (v 3); rw [hv0, hh0, hoL0, hoR0] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (3 : Fin 7) ≠ 0), hv_inj.ne (by decide : (3 : Fin 7) ≠ 6),
            hv_inj.ne (by decide : (3 : Fin 7) ≠ 1), h3_5] at this; omega
      have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
      have hdeg'v6 : G'.deg (v 6) ≤ 6 := by
        have := hdeg'_eq (v 6); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
        have h6c : v 6 ≠ c := hv_ne_c 6
        have h60 : v 6 ≠ v 0 := hv_inj.ne (by decide : (6 : Fin 7) ≠ 0)
        simp only [h6c, h60, show (0 : Fin 7) - 1 = 6 by decide, show (0 : Fin 7) + 1 = 1 by decide,
          true_or, or_self, ite_true, ite_false] at this
        omega
      -- If `deg (v 6) = 4`, then `deg' (v 6) = 5` and `v 6 ~ v 5`? Wait: check `deg (v 6) = 4` separately!
      by_cases h6_5 : G_p.deg (v 6) = 5
      · -- Flip `df 2` instead if needed, or find 4th `deg 5` vertex `w`!
        have hw_ex : ∃ w : V, w ≠ v 6 ∧ w ≠ v 1 ∧ w ≠ v 3 ∧ G_p.deg w = 5 := by
          have hN4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
          have hS_sub : ({v 6, v 1, v 3} : Finset V) ⊆ G_p.suppV := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> (by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega)
          have hrem := Finset.sum_sdiff hS_sub (f := G_p.toPlaneTri.negExc)
          have hc_s : ∑ x ∈ ({v 6, v 1, v 3} : Finset V), G_p.toPlaneTri.negExc x = 3 := by
            rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (6 : Fin 7) ≠ 1), hv_inj.ne (by decide : (6 : Fin 7) ≠ 3)]),
              Finset.sum_insert (by simp [hv_inj.ne (by decide : (1 : Fin 7) ≠ 3)]), Finset.sum_singleton]
            unfold PlaneTri.negExc; omega
          change _ + _ = G_p.toPlaneTri.totalN at hrem; rw [hc_s, hN4] at hrem
          obtain ⟨w, hw_mem, hw_neg⟩ : ∃ w ∈ G_p.suppV \ {v 6, v 1, v 3}, G_p.toPlaneTri.negExc w = 1 := by
            by_contra hno; push Not at hno
            have h0 : ∑ x ∈ G_p.suppV \ {v 6, v 1, v 3}, G_p.toPlaneTri.negExc x = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have := Finset.single_le_sum (f := G_p.toPlaneTri.negExc) (fun _ _ => Nat.zero_le _) hx
                have := hno x hx; omega
            omega
          have hw_not := (Finset.mem_sdiff.mp hw_mem).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
          refine ⟨w, hw_not.1, hw_not.2.1, hw_not.2.2, ?_⟩
          have := hdeg4 w; unfold PlaneTri.negExc at hw_neg; omega
        obtain ⟨w, hw6, hw1, hw3, hw5⟩ := hw_ex
        -- By `lemma_signed {v 0, v 2, v 4} {w}`, `w` is adjacent to `v 0`, `v 2`, or `v 4`!
        have hw_adj : G_p.toPlaneTri.adj w (v 0) ∨ G_p.toPlaneTri.adj w (v 2) ∨ G_p.toPlaneTri.adj w (v 4) := by
          by_contra hn; push Not at hn
          have hI_ind : ∀ x ∈ ({v 0, v 2, v 4} : Finset V), ∀ y ∈ ({v 0, v 2, v 4} : Finset V), ¬ G_p.toPlaneTri.adj x y := by
            have hdec_ne : ∀ i j : Fin 7, i ∈ ({0, 2, 4} : Finset (Fin 7)) → j ∈ ({0, 2, 4} : Finset (Fin 7)) → i ≠ j → i - 1 ≠ j ∧ i + 1 ≠ j := by decide
            have hno_v : ∀ i j : Fin 7, i ∈ ({0, 2, 4} : Finset (Fin 7)) → j ∈ ({0, 2, 4} : Finset (Fin 7)) → i ≠ j → ¬ G_p.toPlaneTri.adj (v i) (v j) := fun i j hi hj hij ha => by
              have hbf3 := G_p.three_cycle_facial c (v i) (v j) ⟨df i, hfv _, rfl⟩ ha (G_p.toPlaneTri.adj_symm ⟨df j, hfv _, rfl⟩)
              rcases (G_p.boundsFace_adj_and_opp hbf3).2.2.2.1 (df i) (Or.inl ⟨hfv _, rfl⟩) with hL | hR
              · rw [(hv_opp i).1] at hL; exact (hdec_ne i j hi hj hij).1 (hv_inj hL)
              · rw [(hv_opp i).2] at hR; exact (hdec_ne i j hi hj hij).2 (hv_inj hR)
            intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
            · exact hno_v 0 2 (by simp) (by simp) (by decide)
            · exact hno_v 0 4 (by simp) (by simp) (by decide)
            · exact hno_v 2 0 (by simp) (by simp) (by decide)
            · rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
            · exact hno_v 2 4 (by simp) (by simp) (by decide)
            · exact hno_v 4 0 (by simp) (by simp) (by decide)
            · exact hno_v 4 2 (by simp) (by simp) (by decide)
            · rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
          have hdisj_I : Disjoint ({v 0, v 2, v 4} : Finset V) {w} := Finset.disjoint_singleton_right.mpr fun hm => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · have := hv_deg7 0 (by simp); rw [← h] at this; omega
            · have := hv_deg7 2 (by simp); rw [← h] at this; omega
            · have := hv_deg7 4 (by simp); rw [← h] at this; omega
          have hs := G_p.lemma_signed {v 0, v 2, v 4} {w} hdisj_I hI_ind
            (by intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; subst hy
                rcases hx with rfl | rfl | rfl
                · exact fun h => hn.1 (G_p.toPlaneTri.adj_symm h)
                · exact fun h => hn.2.1 (G_p.toPlaneTri.adj_symm h)
                · exact fun h => hn.2.2 (G_p.toPlaneTri.adj_symm h))
            (by intro e ⟨h1, h2⟩
                rw [Finset.mem_singleton] at h1 h2
                have hv1 : G_p.T.vert (G_p.T.rotV e) = G_p.T.vert e := G_p.T.vert_rotV e
                have hv2 : G_p.T.vert (G_p.T.rotVInv e) = G_p.T.vert e := by
                  unfold DartTri.rotVInv; rw [G_p.T.vert_nextF, G_p.T.twin_invol]
                have hh1 : G_p.T.head (G_p.T.rotV e) = G_p.toPlaneTri.oppLeft e := by
                  unfold DartTri.head DartTri.rotV PlaneTri.oppLeft; rw [G_p.T.twin_invol]
                have hh2 : G_p.T.head (G_p.T.rotVInv e) = G_p.toPlaneTri.oppRight e := by
                  unfold DartTri.head DartTri.rotVInv PlaneTri.oppRight DartTri.prevF
                  rw [← G_p.T.vert_nextF]
                have hpar : G_p.T.rotV e = G_p.T.rotVInv e :=
                  G_p.no_parallel _ _ (hv1.trans hv2.symm) (hh1.trans ((h1.trans h2.symm).trans hh2.symm))
                have hrot2 : G_p.T.rotV^[2] e = e := by
                  change G_p.T.rotV (G_p.T.rotV e) = e; rw [hpar, G_p.T.rotV_rotVInv]
                exact G_p.rotV_inj_lt e 2 (by omega) (by have := hdeg4 (G_p.T.vert e); omega) hrot2)
          rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 2), hv_inj.ne (by decide : (0 : Fin 7) ≠ 4)]),
            Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 4)]), Finset.sum_singleton,
            Finset.sum_singleton] at hs
          unfold PlaneTri.defc at hs
          rw [hv_deg7 0 (by simp), hv_deg7 2 (by simp), hv_deg7 4 (by simp), hw5] at hs
          norm_num at hs
        have honly_G' : ∀ x : V, G'.deg x ≠ 6 → x = v 2 ∨ x = v 4 ∨ x = v 3 ∨ x = w := fun x hx => by
          by_contra hno; push Not at hno
          have hdeg'w : G'.deg w = 5 := by
            have := hdeg'_eq w; rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
            have hwc : w ≠ c := fun h => by rw [h, hdeg7.1] at hw5; omega
            have hw0 : w ≠ v 0 := fun h => by have := hv_deg7 0 (by simp); rw [← h] at this; omega
            simp [hwc, hw0, hw6, hw1, hw5] at this; omega
          have hx_s : x ∈ G'.suppV := by by_contra h; exact hx (G'.deg_eq_six_of_notMem x h)
          by_cases hgt : 6 < G'.deg x
          · have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
            have h4s : v 4 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
            have hsub3 : ({v 2, v 4, x} : Finset V) ⊆ G'.suppV := fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
            have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub3
            rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 4), Ne.symm hno.1]),
              Finset.sum_insert (by simp [Ne.symm hno.2.1]), Finset.sum_singleton] at hs
            change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
          · have h3s : v 3 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
            have hws : w ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
            have hsub3 : ({v 3, w, x} : Finset V) ⊆ G'.suppV := fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
            have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub3
            rw [Finset.sum_insert (by simp [hw3.symm, Ne.symm hno.2.2.1]),
              Finset.sum_insert (by simp [Ne.symm hno.2.2.2]), Finset.sum_singleton] at hs
            change _ ≤ G'.toPlaneTri.totalN at hs; rw [hN2] at hs; unfold PlaneTri.negExc at hs; omega
        have hdeg'w : G'.deg w = 5 := by
          have := hdeg'_eq w; rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
          have hwc : w ≠ c := fun h => by rw [h, hdeg7.1] at hw5; omega
          have hw0 : w ≠ v 0 := fun h => by have := hv_deg7 0 (by simp); rw [← h] at this; omega
          simp [hwc, hw0, hw6, hw1, hw5] at this; omega
        have hwc : w ≠ c := fun h => by rw [h, hdeg7.1] at hw5; omega
        have hw0 : w ≠ v 0 := fun h => by have := hv_deg7 0 (by simp); rw [← h] at this; omega
        have hw2 : w ≠ v 2 := fun h => by have := hv_deg7 2 (by simp); rw [← h] at this; omega
        have hw4 : w ≠ v 4 := fun h => by have := hv_deg7 4 (by simp); rw [← h] at this; omega
        rcases hw_adj with hw_v0 | hw_v2 | hw_v4
        · -- `w ~ v 0`: flip `df 2` instead! Then `v 0 (7)` is adjacent to BOTH `v 6 (5)` and `w (5)` → `star_7_55_7`!
          obtain ⟨G2, hP2', hdeg2_4, hdeg2_eq, _, _, hadj2_gen, _⟩ := flip_one_crit G G_p hG hP4 hd_full2
          have hv2_c : G_p.T.vert (df 2) = c := hfv _
          have hh2_v : G_p.T.head (df 2) = v 2 := rfl
          have hoL2 : G_p.toPlaneTri.oppLeft (df 2) = v 1 := hv_opp2.1
          have hoR2 : G_p.toPlaneTri.oppRight (df 2) = v 3 := hv_opp2.2
          have hd2_v0 : G2.deg (v 0) = 7 := by
            have := hdeg2_eq (v 0); rw [hv2_c, hh2_v, hoL2, hoR2] at this
            simp [hv_ne_c, hv_inj.ne (by decide : (0 : Fin 7) ≠ 2), hv_inj.ne (by decide : (0 : Fin 7) ≠ 1),
              hv_inj.ne (by decide : (0 : Fin 7) ≠ 3), hv_deg7 0 (by simp)] at this; omega
          have hd2_v4 : G2.deg (v 4) = 7 := by
            have := hdeg2_eq (v 4); rw [hv2_c, hh2_v, hoL2, hoR2] at this
            simp [hv_ne_c, hv_inj.ne (by decide : (4 : Fin 7) ≠ 2), hv_inj.ne (by decide : (4 : Fin 7) ≠ 1),
              hv_inj.ne (by decide : (4 : Fin 7) ≠ 3), hv_deg7 4 (by simp)] at this; omega
          have hd2_v6 : G2.deg (v 6) = 5 := by
            have := hdeg2_eq (v 6); rw [hv2_c, hh2_v, hoL2, hoR2] at this
            simp [hv_ne_c, hv_inj.ne (by decide : (6 : Fin 7) ≠ 2), hv_inj.ne (by decide : (6 : Fin 7) ≠ 1),
              hv_inj.ne (by decide : (6 : Fin 7) ≠ 3), h6_5] at this; omega
          have hd2_w : G2.deg w = 5 := by
            have := hdeg2_eq w; rw [hv2_c, hh2_v, hoL2, hoR2] at this
            simp [hwc, hw2, hw1, hw3, hw5] at this; omega
          have honly2 : ∀ x : V, G2.deg x ≠ 6 → x = v 0 ∨ x = v 6 ∨ x = w ∨ x = v 4 := fun x hx => by
            by_contra hno; push Not at hno
            have hx_s : x ∈ G2.suppV := by by_contra h; exact hx (G2.deg_eq_six_of_notMem x h)
            by_cases hgt : 6 < G2.deg x
            · have h0s : v 0 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
              have h4s : v 4 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
              have hsub3 : ({v 0, v 4, x} : Finset V) ⊆ G2.suppV := fun y hy => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
              have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.posExc) hsub3
              rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 4), Ne.symm hno.1]),
                Finset.sum_insert (by simp [Ne.symm hno.2.2.2]), Finset.sum_singleton] at hs
              change _ ≤ G2.toPlaneTri.totalP at hs; rw [hP2'] at hs; unfold PlaneTri.posExc at hs; omega
            · have h6s : v 6 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
              have hws : w ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
              have hsub3 : ({v 6, w, x} : Finset V) ⊆ G2.suppV := fun y hy => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
              have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.negExc) hsub3
              rw [Finset.sum_insert (by simp [hw6.symm, Ne.symm hno.2.1]),
                Finset.sum_insert (by simp [Ne.symm hno.2.2.1]), Finset.sum_singleton] at hs
              have hN2 : G2.toPlaneTri.totalN = 2 := G2.toPlaneTri.totalP_eq_totalN.symm.trans hP2'
              change _ ≤ G2.toPlaneTri.totalN at hs; rw [hN2] at hs; unfold PlaneTri.negExc at hs; omega
          have h06_G2 : G2.toPlaneTri.adj (v 0) (v 6) :=
            hadj2_gen _ _ (Or.inl (hv2_c ▸ hv_ne_c 0)) (Or.inr (hv2_c ▸ hv_ne_c 6)) (G_p.toPlaneTri.adj_symm (hv_adj 6))
          have h0w_G2 : G2.toPlaneTri.adj (v 0) w :=
            hadj2_gen _ _ (Or.inl (hv2_c ▸ hv_ne_c 0)) (Or.inr (hv2_c ▸ hwc)) (G_p.toPlaneTri.adj_symm hw_v0)
          exact no_homotopy_7755_star_7_55_7 G2 (hv_inj.ne (by decide : (0 : Fin 7) ≠ 6)) hw0.symm
            (hv_inj.ne (by decide : (0 : Fin 7) ≠ 4)) hw6.symm (hv_inj.ne (by decide : (6 : Fin 7) ≠ 4)) hw4
            hd2_v0 hd2_v6 hd2_w hd2_v4 honly2 h06_G2 h0w_G2
        · -- `w ~ v 2`: in `G'`, `v 2 (7)` is adjacent to BOTH `v 3 (5)` and `w (5)` → `star_7_55_7`!
          have h23_G' : G'.toPlaneTri.adj (v 2) (v 3) :=
            hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 2)) (Or.inr (hfv _ ▸ hv_ne_c 3)) (hv_adj 2)
          have h2w_G' : G'.toPlaneTri.adj (v 2) w :=
            hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 2)) (Or.inr (hfv _ ▸ hwc)) (G_p.toPlaneTri.adj_symm hw_v2)
          exact no_homotopy_7755_star_7_55_7 G' (hv_inj.ne (by decide : (2 : Fin 7) ≠ 3)) hw2.symm
            (hv_inj.ne (by decide : (2 : Fin 7) ≠ 4)) hw3.symm (hv_inj.ne (by decide : (3 : Fin 7) ≠ 4)) hw4
            hv_in.1 hv_in.2.2 hdeg'w hv_in.2.1 (fun x hx => by rcases honly_G' x hx with rfl|rfl|rfl|rfl <;> tauto) h23_G' h2w_G'
        · -- `w ~ v 4`: in `G'`, `v 4 (7)` is adjacent to BOTH `v 3 (5)` and `w (5)` → `star_7_55_7`!
          have h43_G' : G'.toPlaneTri.adj (v 4) (v 3) :=
            hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 4)) (Or.inr (hfv _ ▸ hv_ne_c 3)) (G_p.toPlaneTri.adj_symm (hv_adj 3))
          have h4w_G' : G'.toPlaneTri.adj (v 4) w :=
            hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 4)) (Or.inr (hfv _ ▸ hwc)) (G_p.toPlaneTri.adj_symm hw_v4)
          exact no_homotopy_7755_star_7_55_7 G' (hv_inj.ne (by decide : (4 : Fin 7) ≠ 3)) hw4.symm
            (hv_inj.ne (by decide : (4 : Fin 7) ≠ 2)) hw3.symm (hv_inj.ne (by decide : (3 : Fin 7) ≠ 2)) hw2
            hv_in.2.1 hv_in.2.2 hdeg'w hv_in.1 (fun x hx => by rcases honly_G' x hx with rfl|rfl|rfl|rfl <;> tauto) h43_G' h4w_G'
      · -- `deg (v 6) = 4`: flip `df 2` → only 3 exceptional vertices `{v 0, v 4, v 6}` → `lemma_concentrated`!
        have h6_4 : G_p.deg (v 6) = 4 := by have := hdeg4 (v 6); omega
        obtain ⟨G2, hP2', hdeg2_4, hdeg2_eq, _, _, _, _⟩ := flip_one_crit G G_p hG hP4 hd_full2
        have hd2_v0 : G2.deg (v 0) = 7 := by
          have := hdeg2_eq (v 0); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (0 : Fin 7) ≠ 2), hv_inj.ne (by decide : (0 : Fin 7) ≠ 1),
            hv_inj.ne (by decide : (0 : Fin 7) ≠ 3), hv_deg7 0 (by simp)] at this; omega
        have hd2_v4 : G2.deg (v 4) = 7 := by
          have := hdeg2_eq (v 4); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (4 : Fin 7) ≠ 2), hv_inj.ne (by decide : (4 : Fin 7) ≠ 1),
            hv_inj.ne (by decide : (4 : Fin 7) ≠ 3), hv_deg7 4 (by simp)] at this; omega
        have hd2_v6 : G2.deg (v 6) = 4 := by
          have := hdeg2_eq (v 6); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (6 : Fin 7) ≠ 2), hv_inj.ne (by decide : (6 : Fin 7) ≠ 1),
            hv_inj.ne (by decide : (6 : Fin 7) ≠ 3), h6_4] at this; omega
        have hcard3 : (G2.suppV.filter (fun x => G2.deg x ≠ 6)).card < 4 := by
          have hsub : G2.suppV.filter (fun x => G2.deg x ≠ 6) ⊆ {v 0, v 4, v 6} := by
            intro x hx; have hne := (Finset.mem_filter.mp hx).2
            by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hx_s : x ∈ G2.suppV := (Finset.mem_filter.mp hx).1
            by_cases hgt : 6 < G2.deg x
            · have h0s : v 0 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
              have h4s : v 4 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
              have hsub3 : ({v 0, v 4, x} : Finset V) ⊆ G2.suppV := fun y hy => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
              have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.posExc) hsub3
              rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 4), Ne.symm hnot.1]),
                Finset.sum_insert (by simp [Ne.symm hnot.2.1]), Finset.sum_singleton] at hs
              change _ ≤ G2.toPlaneTri.totalP at hs; rw [hP2'] at hs; unfold PlaneTri.posExc at hs; omega
            · have h6s : v 6 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
              have hsub2 : ({v 6, x} : Finset V) ⊆ G2.suppV := fun y hy => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption
              have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.negExc) hsub2
              rw [Finset.sum_pair (Ne.symm hnot.2.2)] at hs
              have hN2 : G2.toPlaneTri.totalN = 2 := G2.toPlaneTri.totalP_eq_totalN.symm.trans hP2'
              have hN2 : G2.toPlaneTri.totalN = 2 := G2.toPlaneTri.totalP_eq_totalN.symm.trans hP2'
              change _ ≤ G2.toPlaneTri.totalN at hs; rw [hN2] at hs; unfold PlaneTri.negExc at hs; omega
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_le_of_lt Finset.card_le_three (by omega))
        obtain ⟨O, _, _, _, _, _, hO8, _, _, _, _⟩ := lemma_concentrated G2 hdeg2_4 hP2' hcard3
        have h0s : v 0 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
        have h4s : v 4 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
        have hOs : O ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
        have hO_mem : O = v 0 ∨ O = v 4 := by
          by_contra hno; push Not at hno
          have hsub3 : ({O, v 0, v 4} : Finset V) ⊆ G2.suppV := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
          have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.posExc) hsub3
          rw [Finset.sum_insert (by simp [hno.1, hno.2]), Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 4)]),
            Finset.sum_singleton] at hs
          change _ ≤ G2.toPlaneTri.totalP at hs; rw [hP2'] at hs; unfold PlaneTri.posExc at hs; omega
        rcases hO_mem with rfl | rfl <;> omega
    by_cases h1_4 : G_p.deg (v 1) = 4
    · -- Flip `df 0` → `v 1 (5) — v 2 (7) — v 3 (5) — v 4 (7)`! Wait: `deg (v 3) ≤ 5` and `totalN = 4`!
      have hN4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
      have h1s : v 1 ∈ G_p.suppV := by by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega
      have h3s : v 3 ∈ G_p.suppV := by by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega
      have h6s : v 6 ∈ G_p.suppV := by by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega
      have hsub3 : ({v 1, v 3, v 6} : Finset V) ⊆ G_p.suppV := fun y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
      have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.negExc) hsub3
      rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (1 : Fin 7) ≠ 3), hv_inj.ne (by decide : (1 : Fin 7) ≠ 6)]),
        Finset.sum_insert (by simp [hv_inj.ne (by decide : (3 : Fin 7) ≠ 6)]), Finset.sum_singleton] at hs
      change _ ≤ G_p.toPlaneTri.totalN at hs; rw [hN4] at hs; unfold PlaneTri.negExc at hs
      have h3_5 : G_p.deg (v 3) = 5 := by have := hdeg4 (v 3); omega
      have h6_5 : G_p.deg (v 6) = 5 := by have := hdeg4 (v 6); omega
      obtain ⟨G', hP'2, hdeg'4, hdeg'_eq, _, _, hadj_gen, _⟩ := flip_one_crit G G_p hG hP4 hd_full0
      have hd'_2 : G'.deg (v 2) = 7 := by
        have := hdeg'_eq (v 2); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
        simp [hv_ne_c, hv_inj.ne (by decide : (2 : Fin 7) ≠ 0), hv_inj.ne (by decide : (2 : Fin 7) ≠ 6),
          hv_inj.ne (by decide : (2 : Fin 7) ≠ 1), hv_deg7 2 (by simp)] at this; omega
      have hd'_4 : G'.deg (v 4) = 7 := by
        have := hdeg'_eq (v 4); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
        simp [hv_ne_c, hv_inj.ne (by decide : (4 : Fin 7) ≠ 0), hv_inj.ne (by decide : (4 : Fin 7) ≠ 6),
          hv_inj.ne (by decide : (4 : Fin 7) ≠ 1), hv_deg7 4 (by simp)] at this; omega
      have hd'_1 : G'.deg (v 1) = 5 := by
        have := hdeg'_eq (v 1); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
        simp [hv_ne_c, hv_inj.ne (by decide : (1 : Fin 7) ≠ 0), hv_inj.ne (by decide : (1 : Fin 7) ≠ 6), h1_4] at this; omega
      have hd'_3 : G'.deg (v 3) = 5 := by
        have := hdeg'_eq (v 3); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
        simp [hv_ne_c, hv_inj.ne (by decide : (3 : Fin 7) ≠ 0), hv_inj.ne (by decide : (3 : Fin 7) ≠ 6),
          hv_inj.ne (by decide : (3 : Fin 7) ≠ 1), h3_5] at this; omega
      have honly' : ∀ x : V, G'.deg x ≠ 6 → x = v 2 ∨ x = v 3 ∨ x = v 1 ∨ x = v 4 := fun x hx => by
        by_contra hno; push Not at hno
        have hxs : x ∈ G'.suppV := by by_contra h; exact hx (G'.deg_eq_six_of_notMem _ h)
        by_cases hgt : 6 < G'.deg x
        · have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
          have h4s : v 4 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
          have hsub' : ({v 2, v 4, x} : Finset V) ⊆ G'.suppV := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
          have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub'
          rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 4), Ne.symm hno.1]),
            Finset.sum_insert (by simp [Ne.symm hno.2.2.2]), Finset.sum_singleton] at hs'
          change _ ≤ G'.toPlaneTri.totalP at hs'; rw [hP'2] at hs'; unfold PlaneTri.posExc at hs'; omega
        · have h1s' : v 1 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
          have h3s' : v 3 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
          have hsub' : ({v 1, v 3, x} : Finset V) ⊆ G'.suppV := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
          have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub'
          rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (1 : Fin 7) ≠ 3), Ne.symm hno.2.2.1]),
            Finset.sum_insert (by simp [Ne.symm hno.2.1]), Finset.sum_singleton] at hs'
          have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
          change _ ≤ G'.toPlaneTri.totalN at hs'; rw [hN2] at hs'; unfold PlaneTri.negExc at hs'; omega
      exact no_homotopy_7755_path5757 G'
        (hv_inj.ne (by decide : (2 : Fin 7) ≠ 3)) (hv_inj.ne (by decide : (2 : Fin 7) ≠ 1))
        (hv_inj.ne (by decide : (2 : Fin 7) ≠ 4)) (hv_inj.ne (by decide : (3 : Fin 7) ≠ 1))
        (hv_inj.ne (by decide : (3 : Fin 7) ≠ 4)) (hv_inj.ne (by decide : (1 : Fin 7) ≠ 4))
        hd'_2 hd'_3 hd'_1 hd'_4 honly'
        (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 2)) (Or.inr (hfv _ ▸ hv_ne_c 1)) (G_p.toPlaneTri.adj_symm (hv_adj 1)))
        (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 2)) (Or.inr (hfv _ ▸ hv_ne_c 3)) (hv_adj 2))
        (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 3)) (Or.inr (hfv _ ▸ hv_ne_c 4)) (hv_adj 3))
    · have h1_5 : G_p.deg (v 1) = 5 := by have := hdeg4 (v 1); omega
      by_cases h3_4 : G_p.deg (v 3) = 4
      · -- Flip `df 0` → `v 3` stays `deg 4` → `lemma_concentrated` contradiction!
        obtain ⟨G', hP'2, hdeg'4, hdeg'_eq, _, _, _, _⟩ := flip_one_crit G G_p hG hP4 hd_full0
        have hd'_2 : G'.deg (v 2) = 7 := by
          have := hdeg'_eq (v 2); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (2 : Fin 7) ≠ 0), hv_inj.ne (by decide : (2 : Fin 7) ≠ 6),
            hv_inj.ne (by decide : (2 : Fin 7) ≠ 1), hv_deg7 2 (by simp)] at this; omega
        have hd'_4 : G'.deg (v 4) = 7 := by
          have := hdeg'_eq (v 4); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (4 : Fin 7) ≠ 0), hv_inj.ne (by decide : (4 : Fin 7) ≠ 6),
            hv_inj.ne (by decide : (4 : Fin 7) ≠ 1), hv_deg7 4 (by simp)] at this; omega
        have hd'_3 : G'.deg (v 3) = 4 := by
          have := hdeg'_eq (v 3); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (3 : Fin 7) ≠ 0), hv_inj.ne (by decide : (3 : Fin 7) ≠ 6),
            hv_inj.ne (by decide : (3 : Fin 7) ≠ 1), h3_4] at this; omega
        have hcard3 : (G'.suppV.filter (fun x => G'.deg x ≠ 6)).card < 4 := by
          have hsub : G'.suppV.filter (fun x => G'.deg x ≠ 6) ⊆ {v 2, v 4, v 3} := by
            intro x hx; have hne := (Finset.mem_filter.mp hx).2
            by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hxs : x ∈ G'.suppV := (Finset.mem_filter.mp hx).1
            by_cases hgt : 6 < G'.deg x
            · have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
              have h4s : v 4 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
              have hsub3 : ({v 2, v 4, x} : Finset V) ⊆ G'.suppV := fun y hy => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
              have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub3
              rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 4), Ne.symm hnot.1]),
                Finset.sum_insert (by simp [Ne.symm hnot.2.1]), Finset.sum_singleton] at hs
              change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
            · have h3s : v 3 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
              have hsub2 : ({v 3, x} : Finset V) ⊆ G'.suppV := fun y hy => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption
              have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub2
              rw [Finset.sum_pair (Ne.symm hnot.2.2)] at hs
              have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
              change _ ≤ G'.toPlaneTri.totalN at hs; rw [hN2] at hs; unfold PlaneTri.negExc at hs; omega
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_le_of_lt Finset.card_le_three (by omega))
        obtain ⟨O, _, _, _, _, _, hO8, _, _, _, _⟩ := lemma_concentrated G' hdeg'4 hP'2 hcard3
        have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
        have h4s : v 4 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
        have hOs : O ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
        have hO_mem : O = v 2 ∨ O = v 4 := by
          by_contra hno; push Not at hno
          have hsub3 : ({O, v 2, v 4} : Finset V) ⊆ G'.suppV := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
          have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub3
          rw [Finset.sum_insert (by simp [hno.1, hno.2]), Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 4)]),
            Finset.sum_singleton] at hs
          change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
        rcases hO_mem with rfl | rfl <;> omega
      · exact hflip0_kill_3 h1_5 (by have := hdeg4 (v 3); omega)
  rcases hcrit_pair with ⟨hc0, hc4⟩ | ⟨hc0, hc2⟩ | ⟨hc2, hc4⟩
  · -- `c-v 0` and `c-v 4` critical: `v 6, v 1, v 3, v 5` all `< 6` → since `totalN = 4`, ALL FOUR have `deg = 5`!
    -- Flip `c-v 0` → `v 5 (5) — v 4 (7) — v 3 (5) — v 2 (7)` killed by `no_homotopy_7755_path5757`!
    have ⟨hd6, hd1⟩ := hcrit_opp 0 hc0
    have ⟨hd3, hd5⟩ := hcrit_opp 4 hc4
    change G_p.deg (v (0 - 1)) < 6 at hd6; rw [show (0 : Fin 7) - 1 = 6 by decide] at hd6
    change G_p.deg (v (0 + 1)) < 6 at hd1; rw [show (0 : Fin 7) + 1 = 1 by decide] at hd1
    change G_p.deg (v (4 - 1)) < 6 at hd3; rw [show (4 : Fin 7) - 1 = 3 by decide] at hd3
    change G_p.deg (v (4 + 1)) < 6 at hd5; rw [show (4 : Fin 7) + 1 = 5 by decide] at hd5
    have hN4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
    have hS_sub : ({v 6, v 1, v 3, v 5} : Finset V) ⊆ G_p.suppV := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> (by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega)
    have hsum4 := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.negExc) hS_sub
    rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (6 : Fin 7) ≠ 1), hv_inj.ne (by decide : (6 : Fin 7) ≠ 3), hv_inj.ne (by decide : (6 : Fin 7) ≠ 5)]),
      Finset.sum_insert (by simp [hv_inj.ne (by decide : (1 : Fin 7) ≠ 3), hv_inj.ne (by decide : (1 : Fin 7) ≠ 5)]),
      Finset.sum_insert (by simp [hv_inj.ne (by decide : (3 : Fin 7) ≠ 5)]), Finset.sum_singleton] at hsum4
    change _ ≤ G_p.toPlaneTri.totalN at hsum4
    unfold PlaneTri.negExc at hsum4
    have h6_5 : G_p.deg (v 6) = 5 := by have := hdeg4 (v 6); omega
    have h1_5 : G_p.deg (v 1) = 5 := by have := hdeg4 (v 1); omega
    have h3_5 : G_p.deg (v 3) = 5 := by have := hdeg4 (v 3); omega
    have h5_5 : G_p.deg (v 5) = 5 := by have := hdeg4 (v 5); omega
    have hd_full0 : 6 < G_p.deg (G_p.T.vert (df 0)) ∧ 6 < G_p.deg (G_p.T.head (df 0)) ∧
        G_p.deg (G_p.toPlaneTri.oppLeft (df 0)) < 6 ∧ G_p.deg (G_p.toPlaneTri.oppRight (df 0)) < 6 :=
      ⟨by rw [hfv]; omega, by change 6 < G_p.deg (v 0); rw [hv_deg7 0 (by simp)]; omega,
       by rw [hv_opp0.1]; exact hd6, by rw [hv_opp0.2]; exact hd1⟩
    obtain ⟨G', hP'2, _, hdeg'_eq, _, _, hadj_gen, _⟩ := flip_one_crit G G_p hG hP4 hd_full0
    have hd'_2 : G'.deg (v 2) = 7 := by
      have := hdeg'_eq (v 2); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
      simp [hv_ne_c, hv_inj.ne (by decide : (2 : Fin 7) ≠ 0), hv_inj.ne (by decide : (2 : Fin 7) ≠ 6),
        hv_inj.ne (by decide : (2 : Fin 7) ≠ 1), hv_deg7 2 (by simp)] at this; omega
    have hd'_4 : G'.deg (v 4) = 7 := by
      have := hdeg'_eq (v 4); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
      simp [hv_ne_c, hv_inj.ne (by decide : (4 : Fin 7) ≠ 0), hv_inj.ne (by decide : (4 : Fin 7) ≠ 6),
        hv_inj.ne (by decide : (4 : Fin 7) ≠ 1), hv_deg7 4 (by simp)] at this; omega
    have hd'_3 : G'.deg (v 3) = 5 := by
      have := hdeg'_eq (v 3); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
      simp [hv_ne_c, hv_inj.ne (by decide : (3 : Fin 7) ≠ 0), hv_inj.ne (by decide : (3 : Fin 7) ≠ 6),
        hv_inj.ne (by decide : (3 : Fin 7) ≠ 1), h3_5] at this; omega
    have hd'_5 : G'.deg (v 5) = 5 := by
      have := hdeg'_eq (v 5); rw [hfv, show G_p.T.head (df 0) = v 0 from rfl, hv_opp0.1, hv_opp0.2] at this
      simp [hv_ne_c, hv_inj.ne (by decide : (5 : Fin 7) ≠ 0), hv_inj.ne (by decide : (5 : Fin 7) ≠ 6),
        hv_inj.ne (by decide : (5 : Fin 7) ≠ 1), h5_5] at this; omega
    have honly' : ∀ x : V, G'.deg x ≠ 6 → x = v 4 ∨ x = v 3 ∨ x = v 5 ∨ x = v 2 := fun x hx => by
      by_contra hno; push Not at hno
      have hxs : x ∈ G'.suppV := by by_contra h; exact hx (G'.deg_eq_six_of_notMem _ h)
      by_cases hgt : 6 < G'.deg x
      · have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
        have h4s : v 4 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
        have hsub' : ({v 2, v 4, x} : Finset V) ⊆ G'.suppV := fun y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
        have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub'
        rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 4), Ne.symm hno.2.2.2]),
          Finset.sum_insert (by simp [Ne.symm hno.1]), Finset.sum_singleton] at hs'
        change _ ≤ G'.toPlaneTri.totalP at hs'; rw [hP'2] at hs'; unfold PlaneTri.posExc at hs'; omega
      · have h3s : v 3 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
        have h5s : v 5 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
        have hsub' : ({v 3, v 5, x} : Finset V) ⊆ G'.suppV := fun y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
        have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub'
        rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (3 : Fin 7) ≠ 5), Ne.symm hno.2.1]),
          Finset.sum_insert (by simp [Ne.symm hno.2.2.1]), Finset.sum_singleton] at hs'
        have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
        change _ ≤ G'.toPlaneTri.totalN at hs'; rw [hN2] at hs'; unfold PlaneTri.negExc at hs'; omega
    exact no_homotopy_7755_path5757 G'
      (hv_inj.ne (by decide : (4 : Fin 7) ≠ 3)) (hv_inj.ne (by decide : (4 : Fin 7) ≠ 5))
      (hv_inj.ne (by decide : (4 : Fin 7) ≠ 2)) (hv_inj.ne (by decide : (3 : Fin 7) ≠ 5))
      (hv_inj.ne (by decide : (3 : Fin 7) ≠ 2)) (hv_inj.ne (by decide : (5 : Fin 7) ≠ 2))
      hd'_4 hd'_3 hd'_5 hd'_2 honly'
      (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 4)) (Or.inr (hfv _ ▸ hv_ne_c 5)) (hv_adj 4))
      (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 4)) (Or.inr (hfv _ ▸ hv_ne_c 3)) (G_p.toPlaneTri.adj_symm (hv_adj 3)))
      (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 3)) (Or.inr (hfv _ ▸ hv_ne_c 2)) (G_p.toPlaneTri.adj_symm (hv_adj 2)))
  · exact hkill_02 hc0 hc2
  · -- Symmetric `c-v 2` and `c-v 4` critical: reflect the 7-link `i ↦ 4 - i`!
    have hkill_24 : G_p.isCriticalEdge c (v 2) → G_p.isCriticalEdge c (v 4) → False := fun hc2' hc4' => by
      have ⟨hd1, hd3⟩ := hcrit_opp 2 hc2'
      have ⟨_, hd5⟩ := hcrit_opp 4 hc4'
      change G_p.deg (v (2 - 1)) < 6 at hd1; rw [show (2 : Fin 7) - 1 = 1 by decide] at hd1
      change G_p.deg (v (2 + 1)) < 6 at hd3; rw [show (2 : Fin 7) + 1 = 3 by decide] at hd3
      change G_p.deg (v (4 + 1)) < 6 at hd5; rw [show (4 : Fin 7) + 1 = 5 by decide] at hd5
      have hd_full4 : 6 < G_p.deg (G_p.T.vert (df 4)) ∧ 6 < G_p.deg (G_p.T.head (df 4)) ∧
          G_p.deg (G_p.toPlaneTri.oppLeft (df 4)) < 6 ∧ G_p.deg (G_p.toPlaneTri.oppRight (df 4)) < 6 :=
        ⟨by rw [hfv]; omega, by change 6 < G_p.deg (v 4); rw [hv_deg7 4 (by simp)]; omega,
         by rw [hv_opp4.1]; exact hd3, by rw [hv_opp4.2]; exact hd5⟩
      have hd_full2 : 6 < G_p.deg (G_p.T.vert (df 2)) ∧ 6 < G_p.deg (G_p.T.head (df 2)) ∧
          G_p.deg (G_p.toPlaneTri.oppLeft (df 2)) < 6 ∧ G_p.deg (G_p.toPlaneTri.oppRight (df 2)) < 6 :=
        ⟨by rw [hfv]; omega, by change 6 < G_p.deg (v 2); rw [hv_deg7 2 (by simp)]; omega,
         by rw [hv_opp2.1]; exact hd1, by rw [hv_opp2.2]; exact hd3⟩
      -- Reuse exact same argument with `df 4` and `df 2` (swapping `(0, 6, 1)` ↔ `(4, 5, 3)` and `2 ↔ 2`):
      by_cases h3_4 : G_p.deg (v 3) = 4
      · have hN4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
        have h1s : v 1 ∈ G_p.suppV := by by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega
        have h3s : v 3 ∈ G_p.suppV := by by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega
        have h5s : v 5 ∈ G_p.suppV := by by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega
        have hsub3 : ({v 1, v 3, v 5} : Finset V) ⊆ G_p.suppV := fun y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
        have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.negExc) hsub3
        rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (1 : Fin 7) ≠ 3), hv_inj.ne (by decide : (1 : Fin 7) ≠ 5)]),
          Finset.sum_insert (by simp [hv_inj.ne (by decide : (3 : Fin 7) ≠ 5)]), Finset.sum_singleton] at hs
        change _ ≤ G_p.toPlaneTri.totalN at hs; rw [hN4] at hs; unfold PlaneTri.negExc at hs
        have h1_5 : G_p.deg (v 1) = 5 := by have := hdeg4 (v 1); omega
        obtain ⟨G', hP'2, _, hdeg'_eq, _, _, hadj_gen, _⟩ := flip_one_crit G G_p hG hP4 hd_full4
        have hd'_2 : G'.deg (v 2) = 7 := by
          have := hdeg'_eq (v 2); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (2 : Fin 7) ≠ 4), hv_inj.ne (by decide : (2 : Fin 7) ≠ 3),
            hv_inj.ne (by decide : (2 : Fin 7) ≠ 5), hv_deg7 2 (by simp)] at this; omega
        have hd'_0 : G'.deg (v 0) = 7 := by
          have := hdeg'_eq (v 0); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (0 : Fin 7) ≠ 4), hv_inj.ne (by decide : (0 : Fin 7) ≠ 3),
            hv_inj.ne (by decide : (0 : Fin 7) ≠ 5), hv_deg7 0 (by simp)] at this; omega
        have hd'_3 : G'.deg (v 3) = 5 := by
          have := hdeg'_eq (v 3); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (3 : Fin 7) ≠ 4), hv_inj.ne (by decide : (3 : Fin 7) ≠ 5), h3_4] at this; omega
        have hd'_1 : G'.deg (v 1) = 5 := by
          have := hdeg'_eq (v 1); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
          simp [hv_ne_c, hv_inj.ne (by decide : (1 : Fin 7) ≠ 4), hv_inj.ne (by decide : (1 : Fin 7) ≠ 3),
            hv_inj.ne (by decide : (1 : Fin 7) ≠ 5), h1_5] at this; omega
        have honly' : ∀ x : V, G'.deg x ≠ 6 → x = v 2 ∨ x = v 1 ∨ x = v 3 ∨ x = v 0 := fun x hx => by
          by_contra hno; push Not at hno
          have hxs : x ∈ G'.suppV := by by_contra h; exact hx (G'.deg_eq_six_of_notMem _ h)
          by_cases hgt : 6 < G'.deg x
          · have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
            have h0s : v 0 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
            have hsub' : ({v 2, v 0, x} : Finset V) ⊆ G'.suppV := fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
            have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub'
            rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 0), Ne.symm hno.1]),
              Finset.sum_insert (by simp [Ne.symm hno.2.2.2]), Finset.sum_singleton] at hs'
            change _ ≤ G'.toPlaneTri.totalP at hs'; rw [hP'2] at hs'; unfold PlaneTri.posExc at hs'; omega
          · have h1s' : v 1 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
            have h3s' : v 3 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
            have hsub' : ({v 1, v 3, x} : Finset V) ⊆ G'.suppV := fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
            have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub'
            rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (1 : Fin 7) ≠ 3), Ne.symm hno.2.1]),
              Finset.sum_insert (by simp [Ne.symm hno.2.2.1]), Finset.sum_singleton] at hs'
            have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
            change _ ≤ G'.toPlaneTri.totalN at hs'; rw [hN2] at hs'; unfold PlaneTri.negExc at hs'; omega
        exact no_homotopy_7755_path5757 G'
          (hv_inj.ne (by decide : (2 : Fin 7) ≠ 1)) (hv_inj.ne (by decide : (2 : Fin 7) ≠ 3))
          (hv_inj.ne (by decide : (2 : Fin 7) ≠ 0)) (hv_inj.ne (by decide : (1 : Fin 7) ≠ 3))
          (hv_inj.ne (by decide : (1 : Fin 7) ≠ 0)) (hv_inj.ne (by decide : (3 : Fin 7) ≠ 0))
          hd'_2 hd'_1 hd'_3 hd'_0 honly'
          (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 2)) (Or.inr (hfv _ ▸ hv_ne_c 3)) (hv_adj 2))
          (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 2)) (Or.inr (hfv _ ▸ hv_ne_c 1)) (G_p.toPlaneTri.adj_symm (hv_adj 1)))
          (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 1)) (Or.inr (hfv _ ▸ hv_ne_c 0)) (G_p.toPlaneTri.adj_symm (hv_adj 0)))
      · have h3_5 : G_p.deg (v 3) = 5 := by have := hdeg4 (v 3); omega
        by_cases h1_4 : G_p.deg (v 1) = 4
        · obtain ⟨G', hP'2, hdeg'4, hdeg'_eq, _, _, _, _⟩ := flip_one_crit G G_p hG hP4 hd_full4
          have hd'_2 : G'.deg (v 2) = 7 := by
            have := hdeg'_eq (v 2); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
            simp [hv_ne_c, hv_inj.ne (by decide : (2 : Fin 7) ≠ 4), hv_inj.ne (by decide : (2 : Fin 7) ≠ 3),
              hv_inj.ne (by decide : (2 : Fin 7) ≠ 5), hv_deg7 2 (by simp)] at this; omega
          have hd'_0 : G'.deg (v 0) = 7 := by
            have := hdeg'_eq (v 0); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
            simp [hv_ne_c, hv_inj.ne (by decide : (0 : Fin 7) ≠ 4), hv_inj.ne (by decide : (0 : Fin 7) ≠ 3),
              hv_inj.ne (by decide : (0 : Fin 7) ≠ 5), hv_deg7 0 (by simp)] at this; omega
          have hd'_1 : G'.deg (v 1) = 4 := by
            have := hdeg'_eq (v 1); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
            simp [hv_ne_c, hv_inj.ne (by decide : (1 : Fin 7) ≠ 4), hv_inj.ne (by decide : (1 : Fin 7) ≠ 3),
              hv_inj.ne (by decide : (1 : Fin 7) ≠ 5), h1_4] at this; omega
          have hcard3 : (G'.suppV.filter (fun x => G'.deg x ≠ 6)).card < 4 := by
            have hsub : G'.suppV.filter (fun x => G'.deg x ≠ 6) ⊆ {v 2, v 0, v 1} := by
              intro x hx; have hne := (Finset.mem_filter.mp hx).2
              by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              have hxs : x ∈ G'.suppV := (Finset.mem_filter.mp hx).1
              by_cases hgt : 6 < G'.deg x
              · have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                have h0s : v 0 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                have hsub3 : ({v 2, v 0, x} : Finset V) ⊆ G'.suppV := fun y hy => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
                have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub3
                rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 0), Ne.symm hnot.1]),
                  Finset.sum_insert (by simp [Ne.symm hnot.2.1]), Finset.sum_singleton] at hs
                change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
              · have h1s : v 1 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                have hsub2 : ({v 1, x} : Finset V) ⊆ G'.suppV := fun y hy => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption
                have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub2
                rw [Finset.sum_pair (Ne.symm hnot.2.2)] at hs
                have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
                change _ ≤ G'.toPlaneTri.totalN at hs; rw [hN2] at hs; unfold PlaneTri.negExc at hs; omega
            exact lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_le_of_lt Finset.card_le_three (by omega))
          obtain ⟨O, _, _, _, _, _, hO8, _, _, _, _⟩ := lemma_concentrated G' hdeg'4 hP'2 hcard3
          have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
          have h0s : v 0 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
          have hOs : O ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
          have hO_mem : O = v 2 ∨ O = v 0 := by
            by_contra hno; push Not at hno
            have hsub3 : ({O, v 2, v 0} : Finset V) ⊆ G'.suppV := fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
            have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub3
            rw [Finset.sum_insert (by simp [hno.1, hno.2]), Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 0)]),
              Finset.sum_singleton] at hs
            change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
          rcases hO_mem with rfl | rfl <;> omega
        · have h1_5 : G_p.deg (v 1) = 5 := by have := hdeg4 (v 1); omega
          by_cases h5_4 : G_p.deg (v 5) = 4
          · obtain ⟨G2, hP2', hdeg2_4, hdeg2_eq, _, _, _, _⟩ := flip_one_crit G G_p hG hP4 hd_full2
            have hd2_v0 : G2.deg (v 0) = 7 := by
              have := hdeg2_eq (v 0); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
              simp [hv_ne_c, hv_inj.ne (by decide : (0 : Fin 7) ≠ 2), hv_inj.ne (by decide : (0 : Fin 7) ≠ 1),
                hv_inj.ne (by decide : (0 : Fin 7) ≠ 3), hv_deg7 0 (by simp)] at this; omega
            have hd2_v4 : G2.deg (v 4) = 7 := by
              have := hdeg2_eq (v 4); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
              simp [hv_ne_c, hv_inj.ne (by decide : (4 : Fin 7) ≠ 2), hv_inj.ne (by decide : (4 : Fin 7) ≠ 1),
                hv_inj.ne (by decide : (4 : Fin 7) ≠ 3), hv_deg7 4 (by simp)] at this; omega
            have hd2_v5 : G2.deg (v 5) = 4 := by
              have := hdeg2_eq (v 5); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
              simp [hv_ne_c, hv_inj.ne (by decide : (5 : Fin 7) ≠ 2), hv_inj.ne (by decide : (5 : Fin 7) ≠ 1),
                hv_inj.ne (by decide : (5 : Fin 7) ≠ 3), h5_4] at this; omega
            have hcard3 : (G2.suppV.filter (fun x => G2.deg x ≠ 6)).card < 4 := by
              have hsub : G2.suppV.filter (fun x => G2.deg x ≠ 6) ⊆ {v 0, v 4, v 5} := by
                intro x hx; have hne := (Finset.mem_filter.mp hx).2
                by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                have hxs : x ∈ G2.suppV := (Finset.mem_filter.mp hx).1
                by_cases hgt : 6 < G2.deg x
                · have h0s : v 0 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
                  have h4s : v 4 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
                  have hsub3 : ({v 0, v 4, x} : Finset V) ⊆ G2.suppV := fun y hy => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
                  have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.posExc) hsub3
                  rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 4), Ne.symm hnot.1]),
                    Finset.sum_insert (by simp [Ne.symm hnot.2.1]), Finset.sum_singleton] at hs
                  change _ ≤ G2.toPlaneTri.totalP at hs; rw [hP2'] at hs; unfold PlaneTri.posExc at hs; omega
                · have h5s : v 5 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
                  have hsub2 : ({v 5, x} : Finset V) ⊆ G2.suppV := fun y hy => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption
                  have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.negExc) hsub2
                  rw [Finset.sum_pair (Ne.symm hnot.2.2)] at hs
                  have hN2 : G2.toPlaneTri.totalN = 2 := G2.toPlaneTri.totalP_eq_totalN.symm.trans hP2'
                  change _ ≤ G2.toPlaneTri.totalN at hs; rw [hN2] at hs; unfold PlaneTri.negExc at hs; omega
              exact lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_le_of_lt Finset.card_le_three (by omega))
            obtain ⟨O, _, _, _, _, _, hO8, _, _, _, _⟩ := lemma_concentrated G2 hdeg2_4 hP2' hcard3
            have h0s : v 0 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
            have h4s : v 4 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
            have hOs : O ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
            have hO_mem : O = v 0 ∨ O = v 4 := by
              by_contra hno; push Not at hno
              have hsub3 : ({O, v 0, v 4} : Finset V) ⊆ G2.suppV := fun y hy => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
              have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.posExc) hsub3
              rw [Finset.sum_insert (by simp [hno.1, hno.2]), Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 4)]),
                Finset.sum_singleton] at hs
              change _ ≤ G2.toPlaneTri.totalP at hs; rw [hP2'] at hs; unfold PlaneTri.posExc at hs; omega
            rcases hO_mem with rfl | rfl <;> omega
          · have h5_5 : G_p.deg (v 5) = 5 := by have := hdeg4 (v 5); omega
            -- Unique 4th `deg 5` vertex `w ∉ {v 5, v 3, v 1}`!
            have hw_ex : ∃ w : V, w ≠ v 5 ∧ w ≠ v 3 ∧ w ≠ v 1 ∧ G_p.deg w = 5 := by
              have hN4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
              have hS_sub : ({v 5, v 3, v 1} : Finset V) ⊆ G_p.suppV := fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl|rfl|rfl <;> (by_contra h; have := G_p.deg_eq_six_of_notMem _ h; omega)
              have hrem := Finset.sum_sdiff hS_sub (f := G_p.toPlaneTri.negExc)
              have hc_s : ∑ x ∈ ({v 5, v 3, v 1} : Finset V), G_p.toPlaneTri.negExc x = 3 := by
                rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (5 : Fin 7) ≠ 3), hv_inj.ne (by decide : (5 : Fin 7) ≠ 1)]),
                  Finset.sum_insert (by simp [hv_inj.ne (by decide : (3 : Fin 7) ≠ 1)]), Finset.sum_singleton]
                unfold PlaneTri.negExc; omega
              change _ + _ = G_p.toPlaneTri.totalN at hrem; rw [hc_s, hN4] at hrem
              obtain ⟨w, hw_mem, hw_neg⟩ : ∃ w ∈ G_p.suppV \ {v 5, v 3, v 1}, G_p.toPlaneTri.negExc w = 1 := by
                by_contra hno; push Not at hno
                have h0 : ∑ x ∈ G_p.suppV \ {v 5, v 3, v 1}, G_p.toPlaneTri.negExc x = 0 :=
                  Finset.sum_eq_zero fun x hx => by
                    have := Finset.single_le_sum (f := G_p.toPlaneTri.negExc) (fun _ _ => Nat.zero_le _) hx
                    have := hno x hx; omega
                omega
              have hw_not := (Finset.mem_sdiff.mp hw_mem).2
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
              refine ⟨w, hw_not.1, hw_not.2.1, hw_not.2.2, ?_⟩
              have := hdeg4 w; unfold PlaneTri.negExc at hw_neg; omega
            obtain ⟨w, hw5', hw3', hw1', hw5⟩ := hw_ex
            have hwc : w ≠ c := fun h => by rw [h, hdeg7.1] at hw5; omega
            have hw0 : w ≠ v 0 := fun h => by have := hv_deg7 0 (by simp); rw [← h] at this; omega
            have hw2 : w ≠ v 2 := fun h => by have := hv_deg7 2 (by simp); rw [← h] at this; omega
            have hw4 : w ≠ v 4 := fun h => by have := hv_deg7 4 (by simp); rw [← h] at this; omega
            have hw_adj : G_p.toPlaneTri.adj w (v 0) ∨ G_p.toPlaneTri.adj w (v 2) ∨ G_p.toPlaneTri.adj w (v 4) := by
              by_contra hn; push Not at hn
              have hdec_ne : ∀ i j : Fin 7, i ∈ ({0, 2, 4} : Finset (Fin 7)) → j ∈ ({0, 2, 4} : Finset (Fin 7)) → i ≠ j → i - 1 ≠ j ∧ i + 1 ≠ j := by decide
              have hno_v : ∀ i j : Fin 7, i ∈ ({0, 2, 4} : Finset (Fin 7)) → j ∈ ({0, 2, 4} : Finset (Fin 7)) → i ≠ j → ¬ G_p.toPlaneTri.adj (v i) (v j) := fun i j hi hj hij ha => by
                have hbf3 := G_p.three_cycle_facial c (v i) (v j) ⟨df i, hfv _, rfl⟩ ha (G_p.toPlaneTri.adj_symm ⟨df j, hfv _, rfl⟩)
                rcases (G_p.boundsFace_adj_and_opp hbf3).2.2.2.1 (df i) (Or.inl ⟨hfv _, rfl⟩) with hL | hR
                · rw [(hv_opp i).1] at hL; exact (hdec_ne i j hi hj hij).1 (hv_inj hL)
                · rw [(hv_opp i).2] at hR; exact (hdec_ne i j hi hj hij).2 (hv_inj hR)
              have hs := G_p.lemma_signed {v 0, v 2, v 4} {w}
                (Finset.disjoint_singleton_right.mpr fun hm => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h | h
                  · have := hv_deg7 0 (by simp); rw [← h] at this; omega
                  · have := hv_deg7 2 (by simp); rw [← h] at this; omega
                  · have := hv_deg7 4 (by simp); rw [← h] at this; omega)
                (fun x hx y hy => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
                  all_goals first
                    | (rintro ⟨e,e1,e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
                    | exact hno_v _ _ (by simp) (by simp) (by decide))
                (by intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; subst hy
                    rcases hx with rfl|rfl|rfl
                    · exact fun h => hn.1 (G_p.toPlaneTri.adj_symm h)
                    · exact fun h => hn.2.1 (G_p.toPlaneTri.adj_symm h)
                    · exact fun h => hn.2.2 (G_p.toPlaneTri.adj_symm h))
                (by intro e ⟨h1, h2⟩
                    rw [Finset.mem_singleton] at h1 h2
                    have hv1 : G_p.T.vert (G_p.T.rotV e) = G_p.T.vert e := G_p.T.vert_rotV e
                    have hv2 : G_p.T.vert (G_p.T.rotVInv e) = G_p.T.vert e := by
                      unfold DartTri.rotVInv; rw [G_p.T.vert_nextF, G_p.T.twin_invol]
                    have hh1 : G_p.T.head (G_p.T.rotV e) = G_p.toPlaneTri.oppLeft e := by
                      unfold DartTri.head DartTri.rotV PlaneTri.oppLeft; rw [G_p.T.twin_invol]
                    have hh2 : G_p.T.head (G_p.T.rotVInv e) = G_p.toPlaneTri.oppRight e := by
                      unfold DartTri.head DartTri.rotVInv PlaneTri.oppRight DartTri.prevF
                      rw [← G_p.T.vert_nextF]
                    have hpar : G_p.T.rotV e = G_p.T.rotVInv e :=
                      G_p.no_parallel _ _ (hv1.trans hv2.symm) (hh1.trans ((h1.trans h2.symm).trans hh2.symm))
                    have hrot2 : G_p.T.rotV^[2] e = e := by
                      change G_p.T.rotV (G_p.T.rotV e) = e; rw [hpar, G_p.T.rotV_rotVInv]
                    exact G_p.rotV_inj_lt e 2 (by omega) (by have := hdeg4 (G_p.T.vert e); omega) hrot2)
              rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 2), hv_inj.ne (by decide : (0 : Fin 7) ≠ 4)]),
                Finset.sum_insert (by simp [hv_inj.ne (by decide : (2 : Fin 7) ≠ 4)]), Finset.sum_singleton,
                Finset.sum_singleton] at hs
              unfold PlaneTri.defc at hs
              rw [hv_deg7 0 (by simp), hv_deg7 2 (by simp), hv_deg7 4 (by simp), hw5] at hs
              norm_num at hs
            rcases hw_adj with hw_v0 | hw_v2 | hw_v4
            · obtain ⟨G', hP'2, _, hdeg'_eq, _, _, hadj_gen, _⟩ := flip_one_crit G G_p hG hP4 hd_full4
              have hd'_0 : G'.deg (v 0) = 7 := by
                have := hdeg'_eq (v 0); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (0 : Fin 7) ≠ 4), hv_inj.ne (by decide : (0 : Fin 7) ≠ 3),
                  hv_inj.ne (by decide : (0 : Fin 7) ≠ 5), hv_deg7 0 (by simp)] at this; omega
              have hd'_2 : G'.deg (v 2) = 7 := by
                have := hdeg'_eq (v 2); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (2 : Fin 7) ≠ 4), hv_inj.ne (by decide : (2 : Fin 7) ≠ 3),
                  hv_inj.ne (by decide : (2 : Fin 7) ≠ 5), hv_deg7 2 (by simp)] at this; omega
              have hd'_1 : G'.deg (v 1) = 5 := by
                have := hdeg'_eq (v 1); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (1 : Fin 7) ≠ 4), hv_inj.ne (by decide : (1 : Fin 7) ≠ 3),
                  hv_inj.ne (by decide : (1 : Fin 7) ≠ 5), h1_5] at this; omega
              have hd'_w : G'.deg w = 5 := by
                have := hdeg'_eq w; rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
                simp [hwc, hw4, hw3', hw5', hw5] at this; omega
              have honly' : ∀ x : V, G'.deg x ≠ 6 → x = v 0 ∨ x = v 1 ∨ x = w ∨ x = v 2 := fun x hx => by
                by_contra hno; push Not at hno
                have hxs : x ∈ G'.suppV := by by_contra h; exact hx (G'.deg_eq_six_of_notMem _ h)
                by_cases hgt : 6 < G'.deg x
                · have h0s : v 0 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                  have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                  have hsub' : ({v 0, v 2, x} : Finset V) ⊆ G'.suppV := fun y hy => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
                  have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub'
                  rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 2), Ne.symm hno.1]),
                    Finset.sum_insert (by simp [Ne.symm hno.2.2.2]), Finset.sum_singleton] at hs'
                  change _ ≤ G'.toPlaneTri.totalP at hs'; rw [hP'2] at hs'; unfold PlaneTri.posExc at hs'; omega
                · have h1s' : v 1 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                  have hws : w ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                  have hsub' : ({v 1, w, x} : Finset V) ⊆ G'.suppV := fun y hy => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
                  have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub'
                  rw [Finset.sum_insert (by simp [hw1'.symm, Ne.symm hno.2.1]),
                    Finset.sum_insert (by simp [Ne.symm hno.2.2.1]), Finset.sum_singleton] at hs'
                  have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
                  change _ ≤ G'.toPlaneTri.totalN at hs'; rw [hN2] at hs'; unfold PlaneTri.negExc at hs'; omega
              exact no_homotopy_7755_star_7_55_7 G' (hv_inj.ne (by decide : (0 : Fin 7) ≠ 1)) hw0.symm
                (hv_inj.ne (by decide : (0 : Fin 7) ≠ 2)) hw1'.symm (hv_inj.ne (by decide : (1 : Fin 7) ≠ 2)) hw2
                hd'_0 hd'_1 hd'_w hd'_2 honly'
                (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 0)) (Or.inr (hfv _ ▸ hv_ne_c 1)) (hv_adj 0))
                (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 0)) (Or.inr (hfv _ ▸ hwc)) (G_p.toPlaneTri.adj_symm hw_v0))
            · obtain ⟨G', hP'2, _, hdeg'_eq, _, _, hadj_gen, _⟩ := flip_one_crit G G_p hG hP4 hd_full4
              have hd'_0 : G'.deg (v 0) = 7 := by
                have := hdeg'_eq (v 0); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (0 : Fin 7) ≠ 4), hv_inj.ne (by decide : (0 : Fin 7) ≠ 3),
                  hv_inj.ne (by decide : (0 : Fin 7) ≠ 5), hv_deg7 0 (by simp)] at this; omega
              have hd'_2 : G'.deg (v 2) = 7 := by
                have := hdeg'_eq (v 2); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (2 : Fin 7) ≠ 4), hv_inj.ne (by decide : (2 : Fin 7) ≠ 3),
                  hv_inj.ne (by decide : (2 : Fin 7) ≠ 5), hv_deg7 2 (by simp)] at this; omega
              have hd'_1 : G'.deg (v 1) = 5 := by
                have := hdeg'_eq (v 1); rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (1 : Fin 7) ≠ 4), hv_inj.ne (by decide : (1 : Fin 7) ≠ 3),
                  hv_inj.ne (by decide : (1 : Fin 7) ≠ 5), h1_5] at this; omega
              have hd'_w : G'.deg w = 5 := by
                have := hdeg'_eq w; rw [hfv, show G_p.T.head (df 4) = v 4 from rfl, hv_opp4.1, hv_opp4.2] at this
                simp [hwc, hw4, hw3', hw5', hw5] at this; omega
              have honly' : ∀ x : V, G'.deg x ≠ 6 → x = v 2 ∨ x = v 1 ∨ x = w ∨ x = v 0 := fun x hx => by
                by_contra hno; push Not at hno
                have hxs : x ∈ G'.suppV := by by_contra h; exact hx (G'.deg_eq_six_of_notMem _ h)
                by_cases hgt : 6 < G'.deg x
                · have h0s : v 0 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                  have h2s : v 2 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                  have hsub' : ({v 0, v 2, x} : Finset V) ⊆ G'.suppV := fun y hy => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
                  have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub'
                  rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 2), Ne.symm hno.2.2.2]),
                    Finset.sum_insert (by simp [Ne.symm hno.1]), Finset.sum_singleton] at hs'
                  change _ ≤ G'.toPlaneTri.totalP at hs'; rw [hP'2] at hs'; unfold PlaneTri.posExc at hs'; omega
                · have h1s' : v 1 ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                  have hws : w ∈ G'.suppV := by by_contra h; have := G'.deg_eq_six_of_notMem _ h; omega
                  have hsub' : ({v 1, w, x} : Finset V) ⊆ G'.suppV := fun y hy => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
                  have hs' := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub'
                  rw [Finset.sum_insert (by simp [hw1'.symm, Ne.symm hno.2.1]),
                    Finset.sum_insert (by simp [Ne.symm hno.2.2.1]), Finset.sum_singleton] at hs'
                  have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
                  change _ ≤ G'.toPlaneTri.totalN at hs'; rw [hN2] at hs'; unfold PlaneTri.negExc at hs'; omega
              exact no_homotopy_7755_star_7_55_7 G' (hv_inj.ne (by decide : (2 : Fin 7) ≠ 1)) hw2.symm
                (hv_inj.ne (by decide : (2 : Fin 7) ≠ 0)) hw1'.symm (hv_inj.ne (by decide : (1 : Fin 7) ≠ 0)) hw0
                hd'_2 hd'_1 hd'_w hd'_0 honly'
                (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 2)) (Or.inr (hfv _ ▸ hv_ne_c 1)) (G_p.toPlaneTri.adj_symm (hv_adj 1)))
                (hadj_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 2)) (Or.inr (hfv _ ▸ hwc)) (G_p.toPlaneTri.adj_symm hw_v2))
            · obtain ⟨G2, hP2', _, hdeg2_eq, _, _, hadj2_gen, _⟩ := flip_one_crit G G_p hG hP4 hd_full2
              have hd2_v0 : G2.deg (v 0) = 7 := by
                have := hdeg2_eq (v 0); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (0 : Fin 7) ≠ 2), hv_inj.ne (by decide : (0 : Fin 7) ≠ 1),
                  hv_inj.ne (by decide : (0 : Fin 7) ≠ 3), hv_deg7 0 (by simp)] at this; omega
              have hd2_v4 : G2.deg (v 4) = 7 := by
                have := hdeg2_eq (v 4); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (4 : Fin 7) ≠ 2), hv_inj.ne (by decide : (4 : Fin 7) ≠ 1),
                  hv_inj.ne (by decide : (4 : Fin 7) ≠ 3), hv_deg7 4 (by simp)] at this; omega
              have hd2_v5 : G2.deg (v 5) = 5 := by
                have := hdeg2_eq (v 5); rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
                simp [hv_ne_c, hv_inj.ne (by decide : (5 : Fin 7) ≠ 2), hv_inj.ne (by decide : (5 : Fin 7) ≠ 1),
                  hv_inj.ne (by decide : (5 : Fin 7) ≠ 3), h5_5] at this; omega
              have hd2_w : G2.deg w = 5 := by
                have := hdeg2_eq w; rw [hfv, show G_p.T.head (df 2) = v 2 from rfl, hv_opp2.1, hv_opp2.2] at this
                simp [hwc, hw2, hw1', hw3', hw5] at this; omega
              have honly2 : ∀ x : V, G2.deg x ≠ 6 → x = v 4 ∨ x = v 5 ∨ x = w ∨ x = v 0 := fun x hx => by
                by_contra hno; push Not at hno
                have hxs : x ∈ G2.suppV := by by_contra h; exact hx (G2.deg_eq_six_of_notMem _ h)
                by_cases hgt : 6 < G2.deg x
                · have h0s : v 0 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
                  have h4s : v 4 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
                  have hsub3 : ({v 0, v 4, x} : Finset V) ⊆ G2.suppV := fun y hy => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
                  have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.posExc) hsub3
                  rw [Finset.sum_insert (by simp [hv_inj.ne (by decide : (0 : Fin 7) ≠ 4), Ne.symm hno.2.2.2]),
                    Finset.sum_insert (by simp [Ne.symm hno.1]), Finset.sum_singleton] at hs
                  change _ ≤ G2.toPlaneTri.totalP at hs; rw [hP2'] at hs; unfold PlaneTri.posExc at hs; omega
                · have h5s : v 5 ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
                  have hws : w ∈ G2.suppV := by by_contra h; have := G2.deg_eq_six_of_notMem _ h; omega
                  have hsub3 : ({v 5, w, x} : Finset V) ⊆ G2.suppV := fun y hy => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
                  have hs := Finset.sum_le_sum_of_subset (f := G2.toPlaneTri.negExc) hsub3
                  rw [Finset.sum_insert (by simp [hw5'.symm, Ne.symm hno.2.1]),
                    Finset.sum_insert (by simp [Ne.symm hno.2.2.1]), Finset.sum_singleton] at hs
                  have hN2 : G2.toPlaneTri.totalN = 2 := G2.toPlaneTri.totalP_eq_totalN.symm.trans hP2'
                  change _ ≤ G2.toPlaneTri.totalN at hs; rw [hN2] at hs; unfold PlaneTri.negExc at hs; omega
              exact no_homotopy_7755_star_7_55_7 G2 (hv_inj.ne (by decide : (4 : Fin 7) ≠ 5)) hw4.symm
                (hv_inj.ne (by decide : (4 : Fin 7) ≠ 0)) hw5'.symm (hv_inj.ne (by decide : (5 : Fin 7) ≠ 0)) hw0
                hd2_v4 hd2_v5 hd2_w hd2_v0 honly2
                (hadj2_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 4)) (Or.inr (hfv _ ▸ hv_ne_c 5)) (hv_adj 4))
                (hadj2_gen _ _ (Or.inl (hfv _ ▸ hv_ne_c 4)) (Or.inr (hfv _ ▸ hwc)) (G_p.toPlaneTri.adj_symm hw_v4))
    exact hkill_24 hc2 hc4

end ExcessLarge4Base

end Conjectures.ArxivProblems.TriangularMinusOneAux
