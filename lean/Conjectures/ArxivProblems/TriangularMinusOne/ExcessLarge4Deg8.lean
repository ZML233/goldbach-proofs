import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4Flip

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.3b (`ExcessLarge4Deg8`):
- `no_P4_deg8`: on `totalP = 4`, no vertex can have degree `8`.

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7.3.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge4Deg8

variable {D V : Type*}

set_option maxHeartbeats 2000000 in
/-- On `totalP = 4`, no vertex has degree `8` (and hence all positive vertices have degree `7`). -/
theorem no_P4_deg8 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {c : V} (hc8 : G_p.deg c = 8) : False := by
  have hP4_le : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hbounds := G_p.cor_bounds.2.2.2 hP4_le
  have hdeg4 : ∀ v : V, 4 ≤ G_p.deg v := G_p.deg_ge_four
  have hdia_pos : ∀ {e d : D},
      (6 < G_p.deg (G_p.T.vert e) ∧ 6 < G_p.deg (G_p.T.head e) ∧
        G_p.deg (G_p.toPlaneTri.oppLeft e) < 6 ∧ G_p.deg (G_p.toPlaneTri.oppRight e) < 6) →
      d ∈ dartDia G_p.T e →
      6 < G_p.deg (G_p.T.head d) → G_p.T.head d = G_p.T.vert e ∨ G_p.T.head d = G_p.T.head e := by
    intro e d he hd hgt
    simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · have : G_p.T.head (G_p.T.nextF e) = G_p.toPlaneTri.oppLeft e := by
        unfold DartTri.head PlaneTri.oppLeft; rw [← G_p.T.vert_nextF]; rfl
      rw [this] at hgt; omega
    · have : G_p.T.head (G_p.T.prevF e) = G_p.T.vert e := by
        unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]
      exact Or.inl this
    · have : G_p.T.head (G_p.T.twin e) = G_p.T.vert e := by
        unfold DartTri.head; rw [G_p.T.twin_invol]
      exact Or.inl this
    · have : G_p.T.head (G_p.T.nextF (G_p.T.twin e)) = G_p.toPlaneTri.oppRight e := by
        unfold DartTri.head PlaneTri.oppRight; rw [← G_p.T.vert_nextF]; rfl
      rw [this] at hgt; omega
    · have : G_p.T.head (G_p.T.prevF (G_p.T.twin e)) = G_p.T.head e := by
        unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]
      exact Or.inr this
  have hcP : c ∈ G_p.posVerts := G_p.mem_posVerts_iff.mpr (by omega)
  have hother_deg7 : ∀ v ∈ G_p.posVerts, v ≠ c → G_p.deg v = 7 := fun v hv hne => by
    have hgt := G_p.mem_posVerts_iff.mp hv
    have hle := hbounds.2.1 c v hne.symm (by unfold PlaneTri.defc; rw [hc8]; norm_num)
    unfold PlaneTri.defc at hle; omega
  have hpos_rest : (G_p.posVerts.erase c).card = 2 := by
    have hsum := G_p.sum_defc_posVerts_eq_totalP
    rw [← Finset.add_sum_erase _ _ hcP, hP4] at hsum
    have hcd : G_p.toPlaneTri.defc c = 2 := by unfold PlaneTri.defc; rw [hc8]; norm_num
    have hcongr : ∑ v ∈ G_p.posVerts.erase c, G_p.toPlaneTri.defc v =
        ∑ _v ∈ G_p.posVerts.erase c, (1 : ℤ) :=
      Finset.sum_congr rfl fun v hv => by
        unfold PlaneTri.defc
        rw [hother_deg7 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)]; norm_num
    rw [hcd, hcongr] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum; omega
  obtain ⟨a, b, hab, hrest_eq⟩ := Finset.card_eq_two.mp hpos_rest
  have haE : a ∈ G_p.posVerts.erase c := by rw [hrest_eq]; simp
  have hbE : b ∈ G_p.posVerts.erase c := by rw [hrest_eq]; simp
  have haP := Finset.mem_of_mem_erase haE
  have hbP := Finset.mem_of_mem_erase hbE
  have hca_ne : c ≠ a := (Finset.ne_of_mem_erase haE).symm
  have hcb_ne : c ≠ b := (Finset.ne_of_mem_erase hbE).symm
  have hda7 : G_p.deg a = 7 := hother_deg7 a haP hca_ne.symm
  have hdb7 : G_p.deg b = 7 := hother_deg7 b hbP hcb_ne.symm
  have hPeq : G_p.posVerts = {c, a, b} := by rw [← Finset.insert_erase hcP, hrest_eq]
  have hno_tri : ∀ x y z : V, x ∈ G_p.posVerts → y ∈ G_p.posVerts → z ∈ G_p.posVerts →
      G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → ¬ G_p.toPlaneTri.adj z x :=
    fun x y z hx hy hz => hbounds.2.2 x y z
      (by have := G_p.mem_posVerts_iff.mp hx; unfold PlaneTri.defc; omega)
      (by have := G_p.mem_posVerts_iff.mp hy; unfold PlaneTri.defc; omega)
      (by have := G_p.mem_posVerts_iff.mp hz; unfold PlaneTri.defc; omega)
  have hE_ge2 : 2 ≤ (inducedEdges G_p.toPlaneTri G_p.posVerts).card := by
    have hb := inducedEdges_lower G_p G_p.posVerts
    rw [G_p.sum_defc_posVerts_eq_totalP, hP4] at hb; omega
  -- Helper: any edge `p-q` among `{p, q, r} = posVerts` forming a `P_3` is critical.
  have hcrit_of_P3 : ∀ {p q r : V},
      G_p.posVerts = {p, q, r} → p ≠ q → p ≠ r → q ≠ r →
      6 < G_p.deg p → 6 < G_p.deg q → 6 < G_p.deg r →
      G_p.toPlaneTri.adj p q →
      ((G_p.toPlaneTri.adj p r ∧ ¬ G_p.toPlaneTri.adj q r) ∨
       (G_p.toPlaneTri.adj q r ∧ ¬ G_p.toPlaneTri.adj p r)) →
      G_p.isCriticalEdge p q := by
    intro p q r hP3 hpq hpr hqr hpp hpq' hpr' hadjpq hrest
    by_contra hnc
    obtain ⟨z, hz6, hbfz⟩ := G_p.noncritical_has_witness hP4_le hpp hpq' hadjpq hnc
    have ⟨_, hpz, hqz, _⟩ := G_p.boundsFace_adj_and_opp hbfz
    have hz_not : z ∉ G_p.posVerts := fun h => by
      rw [hP3] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> omega
    let X : Finset V := insert z G_p.posVerts
    have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 4 := by
      dsimp only [X]; rw [Finset.sum_insert hz_not, G_p.sum_defc_posVerts_eq_totalP, hP4]
      unfold PlaneTri.defc; rw [hz6]; norm_num
    let Eu : Finset (Sym2 V) := if G_p.toPlaneTri.adj p r then {s(p, r)} else {s(q, r)}
    have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
      rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
      have hX_in : z ∈ X ∧ p ∈ X ∧ q ∈ X ∧ r ∈ X := by simp [X, hP3]
      have hno_zpq : (G_p.T.vert d' = p ∨ G_p.T.vert d' = q ∨ G_p.T.vert d' = z) →
          (G_p.T.head d' = p ∨ G_p.T.head d' = q ∨ G_p.T.head d' = z) → False :=
        fun h1 h2 => no_unsupp_tri3 G_p hX_in.2.1 hX_in.2.2.1 hX_in.1 hadjpq hqz hpz h1 h2 hneL hneR
      simp only [X, hP3, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
      rcases hd1 with h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) (G_p.no_loop d')
      · exact (hno_zpq (Or.inr (Or.inr h1)) (Or.inl h2)).elim
      · exact (hno_zpq (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))).elim
      · rcases hrest with ⟨hpr_a, _⟩ | ⟨hqr_a, _⟩
        · exact (no_unsupp_tri3 G_p hX_in.1 hX_in.2.1 hX_in.2.2.2 (G_p.toPlaneTri.adj_symm hpz) hpr_a
            ⟨d', h1, h2⟩ (Or.inl h1) (Or.inr (Or.inr h2)) hneL hneR).elim
        · exact (no_unsupp_tri3 G_p hX_in.1 hX_in.2.2.1 hX_in.2.2.2 (G_p.toPlaneTri.adj_symm hqz) hqr_a
            ⟨d', h1, h2⟩ (Or.inl h1) (Or.inr (Or.inr h2)) hneL hneR).elim
      · exact (hno_zpq (Or.inl h1) (Or.inr (Or.inr h2))).elim
      · exact absurd (h1.trans h2.symm) (G_p.no_loop d')
      · exact (hno_zpq (Or.inl h1) (Or.inr (Or.inl h2))).elim
      · rcases hrest with ⟨hpr_a, _⟩ | ⟨_, hno_pr⟩
        · rw [h1, h2]; simp [Eu, hpr_a]
        · exact (hno_pr ⟨d', h1, h2⟩).elim
      · exact (hno_zpq (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))).elim
      · exact (hno_zpq (Or.inr (Or.inl h1)) (Or.inl h2)).elim
      · exact absurd (h1.trans h2.symm) (G_p.no_loop d')
      · rcases hrest with ⟨_, hno_qr⟩ | ⟨_, hno_pr⟩
        · exact (hno_qr ⟨d', h1, h2⟩).elim
        · rw [h1, h2]; simp [Eu, hno_pr]
      · rcases hrest with ⟨hpr_a, _⟩ | ⟨hqr_a, _⟩
        · exact (no_unsupp_tri3 G_p hX_in.1 hX_in.2.1 hX_in.2.2.2 (G_p.toPlaneTri.adj_symm hpz) hpr_a
            (G_p.toPlaneTri.adj_symm ⟨d', h1, h2⟩) (Or.inr (Or.inr h1)) (Or.inl h2) hneL hneR).elim
        · exact (no_unsupp_tri3 G_p hX_in.1 hX_in.2.2.1 hX_in.2.2.2 (G_p.toPlaneTri.adj_symm hqz) hqr_a
            (G_p.toPlaneTri.adj_symm ⟨d', h1, h2⟩) (Or.inr (Or.inr h1)) (Or.inl h2) hneL hneR).elim
      · rcases hrest with ⟨hpr_a, _⟩ | ⟨_, hno_pr⟩
        · rw [h1, h2]; simp [Eu, hpr_a, Sym2.eq_swap]
        · exact (hno_pr (G_p.toPlaneTri.adj_symm ⟨d', h1, h2⟩)).elim
      · rcases hrest with ⟨_, hno_qr⟩ | ⟨_, hno_pr⟩
        · exact (hno_qr (G_p.toPlaneTri.adj_symm ⟨d', h1, h2⟩)).elim
        · rw [h1, h2]; simp [Eu, hno_pr, Sym2.eq_swap]
      · exact absurd (h1.trans h2.symm) (G_p.no_loop d')
    have hEu1 : Eu.card = 1 := by dsimp only [Eu]; split_ifs <;> exact Finset.card_singleton _
    omega
  -- Helper: rule out Case A1 (`c ~ a, c ~ b, ¬ a ~ b`).
  have hkill_A1 : G_p.toPlaneTri.adj c a → G_p.toPlaneTri.adj c b → ¬ G_p.toPlaneTri.adj a b → False := by
    intro hca hcb hno_ab
    have hc_ca : G_p.isCriticalEdge c a :=
      hcrit_of_P3 hPeq hca_ne hcb_ne hab (by omega) (by omega) (by omega) hca
        (Or.inl ⟨hcb, hno_ab⟩)
    have hc_cb : G_p.isCriticalEdge c b :=
      hcrit_of_P3 (by rw [hPeq]; ext x; simp; tauto) hcb_ne hca_ne hab.symm
        (by omega) (by omega) (by omega) hcb (Or.inl ⟨hca, fun h => hno_ab (G_p.toPlaneTri.adj_symm h)⟩)
    obtain ⟨dca, hdca_v, hdca_h, hc_d_full⟩ := crit_dart G_p hc_ca
    obtain ⟨dcb, hdcb_v, hdcb_h, hdcb_c⟩ := crit_dart G_p hc_cb
    obtain ⟨G', hP'2, hdeg'4, hdeg'_eq, hpres, _, _, _, _⟩ := flip_one_crit G G_p hG hP4 hc_d_full
    have hdeg'c : G'.deg c = 7 := by
      have := hdeg'_eq c; rw [hdca_v, hdca_h] at this
      have hnL : c ≠ G_p.toPlaneTri.oppLeft dca := fun h => by rw [← h, hc8] at hc_d_full; omega
      have hnR : c ≠ G_p.toPlaneTri.oppRight dca := fun h => by rw [← h, hc8] at hc_d_full; omega
      simp [hnL, hnR] at this; omega
    have hdeg'b : G'.deg b = 7 := by
      have := hdeg'_eq b; rw [hdca_v, hdca_h] at this
      have hnL : b ≠ G_p.toPlaneTri.oppLeft dca := fun h => by rw [← h, hdb7] at hc_d_full; omega
      have hnR : b ≠ G_p.toPlaneTri.oppRight dca := fun h => by rw [← h, hdb7] at hc_d_full; omega
      simp [hcb_ne.symm, hab.symm, hnL, hnR] at this; omega
    obtain ⟨f, hfv, _, hf_inj, _, hf_opp, hf_iff⟩ := link8_of_deg8 G_p hc8
    obtain ⟨ia, hia⟩ := (hf_iff a).mp hca
    obtain ⟨ib, hib⟩ := (hf_iff b).mp hcb
    have hdca_eq : dca = f ia := G_p.no_parallel dca (f ia) (hdca_v.trans (hfv ia).symm) (hdca_h.trans hia.symm)
    have hdcb_eq : dcb = f ib := G_p.no_parallel dcb (f ib) (hdcb_v.trans (hfv ib).symm) (hdcb_h.trans hib.symm)
    have hia_ne_ib : ia ≠ ib := fun h => hab (hia.symm.trans (h ▸ hib))
    have hpick_w : ∃ w : V, G'.toPlaneTri.boundsFace c b w ∧
        w ≠ G_p.toPlaneTri.oppLeft dca ∧ w ≠ G_p.toPlaneTri.oppRight dca ∧ G_p.deg w < 6 := by
      have hoLa : G_p.toPlaneTri.oppLeft dca = G_p.T.head (f (ia - 1)) := by rw [hdca_eq]; exact (hf_opp ia).1
      have hoRa : G_p.toPlaneTri.oppRight dca = G_p.T.head (f (ia + 1)) := by rw [hdca_eq]; exact (hf_opp ia).2
      have hoLb : G_p.toPlaneTri.oppLeft dcb = G_p.T.head (f (ib - 1)) := by rw [hdcb_eq]; exact (hf_opp ib).1
      have hoRb : G_p.toPlaneTri.oppRight dcb = G_p.T.head (f (ib + 1)) := by rw [hdcb_eq]; exact (hf_opp ib).2
      have hcb_out : dcb ∉ dartDia G_p.T dca := fun hmem => by
        rcases hdia_pos hc_d_full hmem (by rw [hdcb_h]; omega) with hh | hh
        · exact hcb_ne (hdca_v.symm.trans (hh.symm.trans hdcb_h))
        · exact hab.symm (hdcb_h.symm.trans (hh.trans hdca_h))
      have hcb_in_G' : G'.T.vert dcb = c ∧ G'.T.head dcb = b := by
        have hp := hpres dcb hcb_out; exact ⟨hp.2.2.2.1.trans hdcb_v, hp.2.2.2.2.trans hdcb_h⟩
      have hor_ne : (ib - 1 ≠ ia - 1 ∧ ib - 1 ≠ ia + 1) ∨ (ib + 1 ≠ ia - 1 ∧ ib + 1 ≠ ia + 1) := by
        fin_cases ia <;> fin_cases ib <;>
          first | exact absurd rfl hia_ne_ib | exact Or.inl ⟨by decide, by decide⟩ | exact Or.inr ⟨by decide, by decide⟩
      rcases hor_ne with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
      · refine ⟨G_p.toPlaneTri.oppLeft dcb, ?_,
          by rw [hoLb, hoLa]; exact hf_inj.ne hn1, by rw [hoLb, hoRa]; exact hf_inj.ne hn2, hdcb_c.2.2.1⟩
        have hp_dcb := hpres dcb hcb_out
        have hp_pf : G'.T.vert (G'.T.prevF dcb) = G_p.toPlaneTri.oppLeft dcb := by
          rw [hp_dcb.2.2.1]
          have hpf_out : G_p.T.prevF dcb ∉ dartDia G_p.T dca := fun hmem => by
            have hh_pf : G_p.T.head (G_p.T.prevF dcb) = c := by
              unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hdcb_v
            have hv_pf : G_p.T.vert (G_p.T.prevF dcb) = G_p.toPlaneTri.oppLeft dcb := rfl
            simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h'|h'|h'|h'|h'|h'
            · exact hca_ne (hh_pf.symm.trans (by rw [h', hdca_h]))
            · have hv := congrArg G_p.T.vert h'; rw [hv_pf, G_p.T.vert_nextF] at hv
              have : G_p.deg a < 6 := by rw [← hdca_h]; rw [hv] at hdcb_c; exact hdcb_c.2.2.1
              omega
            · have hv := congrArg G_p.T.vert h'; rw [hv_pf] at hv
              have hv' : G_p.toPlaneTri.oppLeft dcb = G_p.toPlaneTri.oppLeft dca := hv
              exact absurd hv' (by rw [hoLb, hoLa]; exact hf_inj.ne hn1)
            · have hv := congrArg G_p.T.vert h'; rw [hv_pf] at hv
              have : G_p.deg a < 6 := by
                have hv_tw : G_p.T.vert (G_p.T.twin dca) = a := hdca_h
                rw [hv_tw] at hv; rw [← hv]; exact hdcb_c.2.2.1
              omega
            · have hv := congrArg G_p.T.vert h'; rw [hv_pf, G_p.T.vert_nextF] at hv
              have : G_p.deg c < 6 := by
                have hh_tw : G_p.T.vert (G_p.T.twin (G_p.T.twin dca)) = c := by rw [G_p.T.twin_invol]; exact hdca_v
                rw [hh_tw] at hv; rw [← hv]; exact hdcb_c.2.2.1
              omega
            · have hv := congrArg G_p.T.vert h'; rw [hv_pf] at hv
              have hv' : G_p.toPlaneTri.oppLeft dcb = G_p.toPlaneTri.oppRight dca := hv
              exact absurd hv' (by rw [hoLb, hoRa]; exact hf_inj.ne hn2)
          exact (hpres (G_p.T.prevF dcb) hpf_out).2.2.2.1
        exact Or.inl ⟨dcb, hcb_in_G'.1, hcb_in_G'.2, hp_pf⟩
      · refine ⟨G_p.toPlaneTri.oppRight dcb, ?_,
          by rw [hoRb, hoLa]; exact hf_inj.ne hn1, by rw [hoRb, hoRa]; exact hf_inj.ne hn2, hdcb_c.2.2.2⟩
        have hp_tdcb : G_p.T.twin dcb ∉ dartDia G_p.T dca := fun hmem => by
          have hv_tw : G_p.T.vert (G_p.T.twin dcb) = b := hdcb_h
          simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h'|h'|h'|h'|h'|h'
          · have hv := congrArg G_p.T.vert h'; rw [hv_tw, hdca_v] at hv; exact hcb_ne hv.symm
          · have hv := congrArg G_p.T.vert h'; rw [hv_tw, G_p.T.vert_nextF] at hv
            have : G_p.T.head dca = b := hv.symm
            exact hab (hdca_h.symm.trans this)
          · have hv := congrArg G_p.T.vert h'; rw [hv_tw] at hv
            have : G_p.deg b < 6 := by rw [hv]; exact hc_d_full.2.2.1
            omega
          · have hv := congrArg G_p.T.vert h'; rw [hv_tw] at hv; exact hab (hdca_h.symm.trans hv.symm)
          · have hv := congrArg G_p.T.vert h'; rw [hv_tw, G_p.T.vert_nextF] at hv
            have hh_tw : G_p.T.head (G_p.T.twin dca) = c := by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hdca_v
            exact hcb_ne (hh_tw.symm.trans hv.symm)
          · have hv := congrArg G_p.T.vert h'; rw [hv_tw] at hv
            have : G_p.deg b < 6 := by rw [hv]; exact hc_d_full.2.2.2
            omega
        have hp_dcb := hpres dcb hcb_out
        have hp_pf : G'.T.vert (G'.T.prevF (G'.T.twin dcb)) = G_p.toPlaneTri.oppRight dcb := by
          rw [hp_dcb.1, (hpres (G_p.T.twin dcb) hp_tdcb).2.2.1]
          have hpf_out : G_p.T.prevF (G_p.T.twin dcb) ∉ dartDia G_p.T dca := fun hmem => by
            have hh_pf : G_p.T.head (G_p.T.prevF (G_p.T.twin dcb)) = b := by
              unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hdcb_h
            rcases hdia_pos hc_d_full hmem (by rw [hh_pf]; omega) with hh | hh
            · exact hcb_ne (hdca_v.symm.trans (hh.symm.trans hh_pf))
            · exact hab.symm (hh_pf.symm.trans (hh.trans hdca_h))
          exact (hpres (G_p.T.prevF (G_p.T.twin dcb)) hpf_out).2.2.2.1
        refine Or.inr ⟨G'.T.twin dcb, ?_, ?_, hp_pf⟩
        · change G'.T.head dcb = b; exact hcb_in_G'.2
        · unfold DartTri.head; rw [G'.T.twin_invol]; exact hcb_in_G'.1
    obtain ⟨w, hbf_w, hw_neL, hw_neR, hw_lt6⟩ := hpick_w
    have hw_deg'_le5 : G'.deg w ≤ 5 := by
      have := hdeg'_eq w; rw [hdca_v, hdca_h] at this
      have hwc : w ≠ c := fun h => by rw [h, hc8] at hw_lt6; omega
      have hwa : w ≠ a := fun h => by rw [h, hda7] at hw_lt6; omega
      simp [hwc, hwa, hw_neL, hw_neR] at this; omega
    have hw_ge4 := hdeg'4 w
    have hwc_ne : c ≠ w := fun h => by rw [← h, hdeg'c] at hw_deg'_le5; omega
    have hwb_ne : b ≠ w := fun h => by rw [← h, hdeg'b] at hw_deg'_le5; omega
    by_cases hw4 : G'.deg w = 4
    · have hcard3 : (G'.suppV.filter (fun v => G'.deg v ≠ 6)).card < 4 := by
        have hsub : G'.suppV.filter (fun v => G'.deg v ≠ 6) ⊆ {c, b, w} := by
          intro v hv; have hne := (Finset.mem_filter.mp hv).2
          by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hc_s : c ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem c h] at hdeg'c; omega)
          have hb_s : b ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem b h] at hdeg'b; omega)
          have hw_s : w ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem w h] at hw4; omega)
          have hv_s : v ∈ G'.suppV := (Finset.mem_filter.mp hv).1
          by_cases hgt : 6 < G'.deg v
          · have hsub3 : ({c, b, v} : Finset V) ⊆ G'.suppV := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
            have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub3
            rw [Finset.sum_insert (by simp [hcb_ne, Ne.symm hnot.1]), Finset.sum_insert (by simp [Ne.symm hnot.2.1]),
              Finset.sum_singleton] at hs
            change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
          · have hlt6 : G'.deg v < 6 := by omega
            have hsub2 : ({w, v} : Finset V) ⊆ G'.suppV := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub2
            rw [Finset.sum_pair (Ne.symm hnot.2.2)] at hs
            change _ ≤ G'.toPlaneTri.totalN at hs; rw [← G'.toPlaneTri.totalP_eq_totalN, hP'2] at hs
            unfold PlaneTri.negExc at hs; omega
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_le_of_lt Finset.card_le_three (by omega))
      obtain ⟨O, _, _, _, _, _, hO8, _, _, hO_iff, _⟩ := lemma_concentrated G' hdeg'4 hP'2 hcard3
      have hO_mem : O = c ∨ O = b ∨ O = w := by
        by_contra hno; push Not at hno
        have hc_s : c ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem c h] at hdeg'c; omega)
        have hb_s : b ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem b h] at hdeg'b; omega)
        have hO_s : O ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem O h] at hO8; omega)
        have hsub3 : ({O, c, b} : Finset V) ⊆ G'.suppV := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
        have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub3
        rw [Finset.sum_insert (by simp [hno.1, hno.2.1]), Finset.sum_insert (by simp [hcb_ne]),
          Finset.sum_singleton] at hs
        change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
      rcases hO_mem with rfl | rfl | rfl <;> omega
    · have hw5 : G'.deg w = 5 := by omega
      have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
      have hw_s : w ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem w h] at hw5; omega)
      have hremN : ∑ v ∈ G'.suppV.erase w, G'.toPlaneTri.negExc v = 1 := by
        have h := hN2; unfold PlaneTri.totalN at h; rw [← Finset.add_sum_erase _ _ hw_s] at h
        have : G'.toPlaneTri.negExc w = 1 := by unfold PlaneTri.negExc; omega
        omega
      obtain ⟨w2, hw2_mem, hw2_neg⟩ : ∃ w2 ∈ G'.suppV.erase w, G'.toPlaneTri.negExc w2 = 1 := by
        by_contra hn; push Not at hn
        have h0 : ∑ v ∈ G'.suppV.erase w, G'.toPlaneTri.negExc v = 0 :=
          Finset.sum_eq_zero fun v hv => by
            have := hn v hv
            have hle := Finset.single_le_sum (f := G'.toPlaneTri.negExc) (fun _ _ => Nat.zero_le _) hv
            omega
        omega
      have hw2_ne_w : w ≠ w2 := (Finset.ne_of_mem_erase hw2_mem).symm
      have hdw2_5 : G'.deg w2 = 5 := by have := hdeg'4 w2; unfold PlaneTri.negExc at hw2_neg; omega
      have hcw2 : c ≠ w2 := fun h => by rw [← h, hdeg'c] at hdw2_5; omega
      have hbw2 : b ≠ w2 := fun h => by rw [← h, hdeg'b] at hdw2_5; omega
      have honly' : ∀ v : V, G'.deg v ≠ 6 → v = c ∨ v = b ∨ v = w ∨ v = w2 := by
        intro v hv; by_contra hnot; push Not at hnot
        have hv_s : v ∈ G'.suppV := by by_contra h; exact hv (G'.deg_eq_six_of_notMem v h)
        by_cases hgt : 6 < G'.deg v
        · have hc_s : c ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem c h] at hdeg'c; omega)
          have hb_s : b ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem b h] at hdeg'b; omega)
          have hsub3 : ({c, b, v} : Finset V) ⊆ G'.suppV := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub3
          rw [Finset.sum_insert (by simp [hcb_ne, Ne.symm hnot.1]), Finset.sum_insert (by simp [Ne.symm hnot.2.1]),
            Finset.sum_singleton] at hs
          change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
        · have hlt : G'.deg v < 6 := by omega
          have hw2_s := Finset.mem_of_mem_erase hw2_mem
          have hsub3 : ({w, w2, v} : Finset V) ⊆ G'.suppV := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub3
          rw [Finset.sum_insert (by simp [hw2_ne_w, Ne.symm hnot.2.2.1]), Finset.sum_insert (by simp [Ne.symm hnot.2.2.2]),
            Finset.sum_singleton] at hs
          change _ ≤ G'.toPlaneTri.totalN at hs; rw [hN2] at hs; unfold PlaneTri.negExc at hs; omega
      exact no_homotopy_7755_tri G' hcb_ne hwc_ne hcw2 hwb_ne hbw2 hw2_ne_w hdeg'c hdeg'b hw5 hdw2_5 honly' hbf_w
  -- Helper: rule out Case A2 (`c ~ p, p ~ q, ¬ c ~ q`) via Fan `(8, 5, 5)` + weight table (`m = 3`).
  have hkill_A2 : ∀ (p q : V),
      c ≠ p → c ≠ q → p ≠ q → G_p.deg p = 7 → G_p.deg q = 7 →
      G_p.posVerts = {c, p, q} →
      G_p.toPlaneTri.adj c p → G_p.toPlaneTri.adj p q → ¬ G_p.toPlaneTri.adj c q → False := by
    intro p q hcp hcq hpq hdp7 hdq7 hPpq hcp_a hpq_a hno_cq
    have hc_pq : G_p.isCriticalEdge p q :=
      hcrit_of_P3 (by rw [hPpq]; ext x; simp; tauto) hpq hcp.symm hcq.symm
        (by omega) (by omega) (by omega) hpq_a
        (Or.inl ⟨G_p.toPlaneTri.adj_symm hcp_a, fun h => hno_cq (G_p.toPlaneTri.adj_symm h)⟩)
    have hc_cp : G_p.isCriticalEdge c p :=
      hcrit_of_P3 hPpq hcp hcq hpq (by omega) (by omega) (by omega) hcp_a (Or.inr ⟨hpq_a, hno_cq⟩)
    obtain ⟨dpq, hdpq_v, hdpq_h, hd_full⟩ := crit_dart G_p hc_pq
    obtain ⟨dcp, hdcp_v, hdcp_h, hdcp_c⟩ := crit_dart G_p hc_cp
    obtain ⟨G', hP'2, hdeg'4, hdeg'_eq, hpres, hG'_vert, _, _, _⟩ := flip_one_crit G G_p hG hP4 hd_full
    have hdeg'c : G'.deg c = 8 := by
      have := hdeg'_eq c; rw [hdpq_v, hdpq_h] at this
      have hnL : c ≠ G_p.toPlaneTri.oppLeft dpq := fun h => by rw [← h, hc8] at hd_full; omega
      have hnR : c ≠ G_p.toPlaneTri.oppRight dpq := fun h => by rw [← h, hc8] at hd_full; omega
      simp [hcp, hcq, hnL, hnR] at this; omega
    have hcard3 : (G'.suppV.filter (fun v => G'.deg v ≠ 6)).card < 4 := by
      by_contra hge; push Not at hge
      have hsub_P : G'.suppV.filter (fun v => 6 < G'.deg v) ⊆ {c} := by
        intro v hv; have hgt := (Finset.mem_filter.mp hv).2
        by_contra hne; simp only [Finset.mem_singleton] at hne
        have hc_s : c ∈ G'.suppV := by by_contra h; exact (by rw [G'.deg_eq_six_of_notMem c h] at hdeg'c; omega)
        have hv_s : v ∈ G'.suppV := (Finset.mem_filter.mp hv).1
        have hsub2 : ({c, v} : Finset V) ⊆ G'.suppV := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub2
        rw [Finset.sum_pair (Ne.symm hne)] at hs
        change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
      have hN2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
      have hN_le : (G'.suppV.filter (fun v => G'.deg v < 6)).card ≤ 2 := by
        have h1 : ∑ _v ∈ G'.suppV.filter (fun v => G'.deg v < 6), 1 ≤
            ∑ v ∈ G'.suppV.filter (fun v => G'.deg v < 6), G'.toPlaneTri.negExc v :=
          Finset.sum_le_sum fun v hv => by have := (Finset.mem_filter.mp hv).2; unfold PlaneTri.negExc; omega
        have h2 : ∑ v ∈ G'.suppV.filter (fun v => G'.deg v < 6), G'.toPlaneTri.negExc v ≤ G'.toPlaneTri.totalN :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1; omega
      have hU_sub : G'.suppV.filter (fun v => G'.deg v ≠ 6) ⊆
          G'.suppV.filter (fun v => 6 < G'.deg v) ∪ G'.suppV.filter (fun v => G'.deg v < 6) := by
        intro v hv; have := Finset.mem_filter.mp hv
        by_cases hlt : 6 < G'.deg v
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨this.1, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨this.1, by omega⟩)
      have h1 := Finset.card_le_card hU_sub
      have h2 := Finset.card_union_le (G'.suppV.filter (fun v => 6 < G'.deg v)) (G'.suppV.filter (fun v => G'.deg v < 6))
      have h3 := Finset.card_le_card hsub_P; rw [Finset.card_singleton] at h3
      omega
    obtain ⟨O, v₁, v₂, hOv1, hOv2, hv12, hO8, hv1_5, hv2_5, hO_iff, d1', d2', hd1'v, hd1'h, hd2'v, hd2'h, hrot4⟩ :=
      lemma_concentrated G' hdeg'4 hP'2 hcard3
    have hOc : O = c := by
      rcases (hO_iff c).mp (by omega) with h | h | h
      · exact h.symm
      · rw [h, hv1_5] at hdeg'c; omega
      · rw [h, hv2_5] at hdeg'c; omega
    rw [hOc] at hOv1 hOv2 hO8 hO_iff hd1'v hd2'v; clear hOc O
    -- Any dart starting at `c` (in `G_p` or `G'`) is outside `dartDia G_p.T dpq`.
    have hc_dart_out : ∀ e : D, G_p.T.vert e = c → e ∉ dartDia G_p.T dpq := fun e hev hmem => by
      simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcp (hev.symm.trans hdpq_v)
      · exact hcq (hev.symm.trans ((G_p.T.vert_nextF dpq).trans hdpq_h))
      · have hlt : G_p.deg c < 6 := by rw [← hev]; exact hd_full.2.2.1
        omega
      · exact hcq (hev.symm.trans hdpq_h)
      · exact hcp (hev.symm.trans ((G_p.T.vert_nextF _).trans (by change G_p.T.vert (G_p.T.twin (G_p.T.twin dpq)) = p; rw [G_p.T.twin_invol]; exact hdpq_v)))
      · have hlt : G_p.deg c < 6 := by rw [← hev]; exact hd_full.2.2.2
        omega
    have hc_dart_out' : ∀ e : D, G'.T.vert e = c → e ∉ dartDia G_p.T dpq := fun e hev hmem => by
      rw [hG'_vert e] at hev
      have htw_ne : G_p.T.twin dpq ≠ dpq := fun h => G_p.no_loop dpq (congrArg G_p.T.vert h).symm
      by_cases he0 : e = dpq
      · simp only [he0, ↓reduceIte] at hev
        have : G_p.deg c < 6 := by rw [← hev]; exact hd_full.2.2.2
        omega
      · by_cases he1 : e = G_p.T.twin dpq
        · simp only [he1, htw_ne, ↓reduceIte] at hev
          have : G_p.deg c < 6 := by rw [← hev]; exact hd_full.2.2.1
          omega
        · simp only [he0, he1, ↓reduceIte] at hev
          exact hc_dart_out e hev hmem
    have hrotVInv_c : ∀ e : D, G_p.T.vert e = c → G'.T.rotVInv e = G_p.T.rotVInv e := fun e hev => by
      have hp := hpres e (hc_dart_out e hev)
      have htw_out : G_p.T.twin e ∉ dartDia G_p.T dpq := fun hmem => by
        have hhead : G_p.T.head (G_p.T.twin e) = c := by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hev
        simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h'|h'|h'|h'|h'|h'
        · exact hcq (hhead.symm.trans (by rw [h', hdpq_h]))
        · have hc_eq : c = G_p.toPlaneTri.oppLeft dpq := hhead.symm.trans (by rw [h']; unfold DartTri.head PlaneTri.oppLeft; rw [← G_p.T.vert_nextF]; rfl)
          have : G_p.deg c < 6 := hc_eq ▸ hd_full.2.2.1; omega
        · exact hcp (hhead.symm.trans (by rw [h']; unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hdpq_v))
        · exact hcp (hhead.symm.trans (by rw [h']; unfold DartTri.head; rw [G_p.T.twin_invol]; exact hdpq_v))
        · have hc_eq : c = G_p.toPlaneTri.oppRight dpq := hhead.symm.trans (by rw [h']; unfold DartTri.head PlaneTri.oppRight; rw [← G_p.T.vert_nextF]; rfl)
          have : G_p.deg c < 6 := hc_eq ▸ hd_full.2.2.2; omega
        · exact hcq (hhead.symm.trans (by rw [h']; unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hdpq_h))
      unfold DartTri.rotVInv; rw [hp.1, (hpres (G_p.T.twin e) htw_out).2.1]
    obtain ⟨f, hfv, hf_rot, hf_inj, _, hf_opp, hf_iff⟩ := link8_of_deg8 G_p hc8
    obtain ⟨ip, hip⟩ := (hf_iff p).mp hcp_a
    have hdcp_eq : dcp = f ip := G_p.no_parallel dcp (f ip) (hdcp_v.trans (hfv ip).symm) (hdcp_h.trans hip.symm)
    have hoLp : G_p.toPlaneTri.oppLeft dcp = G_p.T.head (f (ip - 1)) := by rw [hdcp_eq]; exact (hf_opp ip).1
    have hoRp : G_p.toPlaneTri.oppRight dcp = G_p.T.head (f (ip + 1)) := by rw [hdcp_eq]; exact (hf_opp ip).2
    have hne_opp_lr : G_p.toPlaneTri.oppLeft dcp ≠ G_p.toPlaneTri.oppRight dcp :=
      G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 dcp
    have hd1_out := hc_dart_out' d1' hd1'v
    have hd2_out := hc_dart_out' d2' hd2'v
    have hv1_in : G_p.toPlaneTri.adj c v₁ := by
      have hp := hpres d1' hd1_out; exact ⟨d1', hp.2.2.2.1.symm.trans hd1'v, hp.2.2.2.2.symm.trans hd1'h⟩
    have hv2_in : G_p.toPlaneTri.adj c v₂ := by
      have hp := hpres d2' hd2_out; exact ⟨d2', hp.2.2.2.1.symm.trans hd2'v, hp.2.2.2.2.symm.trans hd2'h⟩
    obtain ⟨iv1, hiv1⟩ := (hf_iff v₁).mp hv1_in
    obtain ⟨iv2, hiv2⟩ := (hf_iff v₂).mp hv2_in
    have hgap4 : iv2 = iv1 + 4 := by
      have hiter : ∀ k : ℕ, G'.T.rotVInv^[k] (f iv1) = f (iv1 + Fin.ofNat 8 k) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, hrotVInv_c _ (hfv _), hf_rot]
          congr 1; apply Fin.ext; simp [Fin.val_add, Fin.val_ofNat]; omega
      have hd1_eq : d1' = f iv1 := by
        have hp := hpres d1' hd1_out
        exact G_p.no_parallel d1' (f iv1) ((hp.2.2.2.1.symm.trans hd1'v).trans (hfv iv1).symm)
          ((hp.2.2.2.2.symm.trans hd1'h).trans hiv1.symm)
      have hd2_eq : d2' = f iv2 := by
        have hp := hpres d2' hd2_out
        exact G_p.no_parallel d2' (f iv2) ((hp.2.2.2.1.symm.trans hd2'v).trans (hfv iv2).symm)
          ((hp.2.2.2.2.symm.trans hd2'h).trans hiv2.symm)
      rw [hd1_eq, hd2_eq, hiter 4] at hrot4
      exact (hf_inj (congrArg G_p.T.head hrot4)).symm
    have hnot_both_v : ¬ ((ip - 1 = iv1 ∨ ip - 1 = iv2) ∧ (ip + 1 = iv1 ∨ ip + 1 = iv2)) := by
      rw [hgap4]; fin_cases ip <;> fin_cases iv1 <;> decide
    -- If both `oppLeft dcp` and `oppRight dcp` are in `{oppLeft dpq, oppRight dpq}`,
    -- `[c, oppL dcp, q, oppR dcp]` is a chordless 4-cycle whose `deg 4` interior vertex `M`
    -- is NOT raised by flipping `dpq`, giving `G'.deg M = 4`, contradiction!
    have hnot_both_raised : ¬ ((G_p.toPlaneTri.oppLeft dcp = G_p.toPlaneTri.oppLeft dpq ∨
        G_p.toPlaneTri.oppLeft dcp = G_p.toPlaneTri.oppRight dpq) ∧
        (G_p.toPlaneTri.oppRight dcp = G_p.toPlaneTri.oppLeft dpq ∨
        G_p.toPlaneTri.oppRight dcp = G_p.toPlaneTri.oppRight dpq)) := by
      rintro ⟨hl, hr⟩
      have hqL : G_p.toPlaneTri.adj q (G_p.toPlaneTri.oppLeft dcp) := by
        rcases hl with h | h <;> rw [h]
        · exact hdpq_h ▸ G_p.toPlaneTri.adj_head_oppLeft dpq
        · exact hdpq_h ▸ G_p.toPlaneTri.adj_head_oppRight dpq
      have hqR : G_p.toPlaneTri.adj q (G_p.toPlaneTri.oppRight dcp) := by
        rcases hr with h | h <;> rw [h]
        · exact hdpq_h ▸ G_p.toPlaneTri.adj_head_oppLeft dpq
        · exact hdpq_h ▸ G_p.toPlaneTri.adj_head_oppRight dpq
      have hcL : G_p.toPlaneTri.adj c (G_p.toPlaneTri.oppLeft dcp) :=
        hdcp_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dcp
      have hcR : G_p.toPlaneTri.adj c (G_p.toPlaneTri.oppRight dcp) :=
        hdcp_v ▸ G_p.toPlaneTri.adj_vert_oppRight dcp
      have hnoLR : ¬ G_p.toPlaneTri.adj (G_p.toPlaneTri.oppLeft dcp) (G_p.toPlaneTri.oppRight dcp) := fun hadj => by
        have hbf3 := G_p.three_cycle_facial c _ _ hcL hadj (G_p.toPlaneTri.adj_symm hcR)
        rcases hbf3 with ⟨d', h1', h2', h3'⟩ | ⟨d', h1', h2', h3'⟩
        · have hd'_eq : d' = f (ip - 1) := G_p.no_parallel d' (f (ip - 1))
            (h1'.trans (hfv (ip - 1)).symm) (h2'.trans hoLp)
          have heq : G_p.T.head (f (ip - 1 - 1)) = G_p.T.head (f (ip + 1)) := by
            rw [← (hf_opp (ip - 1)).1, ← hd'_eq, h3', hoRp]
          have := hf_inj heq; exact absurd this (by fin_cases ip <;> decide)
        · have hd'_eq : G_p.T.twin d' = f (ip - 1) := G_p.no_parallel (G_p.T.twin d') (f (ip - 1))
            (h2'.trans (hfv (ip - 1)).symm) (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact h1'.trans hoLp)
          have heq : G_p.T.head (f (ip - 1 + 1)) = G_p.T.head (f (ip + 1)) := by
            rw [← (hf_opp (ip - 1)).2, ← hd'_eq]; unfold PlaneTri.oppRight; rw [G_p.T.twin_invol]; exact h3'.trans hoRp
          have := hf_inj heq; exact absurd this (by fin_cases ip <;> decide)
      have hcL_ne : c ≠ G_p.toPlaneTri.oppLeft dcp := fun h => by rw [← h, hc8] at hdcp_c; omega
      have hcR_ne : c ≠ G_p.toPlaneTri.oppRight dcp := fun h => by rw [← h, hc8] at hdcp_c; omega
      have hqL_ne : G_p.toPlaneTri.oppLeft dcp ≠ q := fun h => by rw [h, hdq7] at hdcp_c; omega
      have hqR_ne : q ≠ G_p.toPlaneTri.oppRight dcp := fun h => by rw [← h, hdq7] at hdcp_c; omega
      have hC4 : G_p.toPlaneTri.isChordless [c, G_p.toPlaneTri.oppLeft dcp, q, G_p.toPlaneTri.oppRight dcp] := by
        refine ⟨by simp, by simp [hcL_ne, hcq, hcR_ne, hqL_ne, hne_opp_lr, hqR_ne], ?_, ?_⟩
        · intro ⟨k, hk⟩; have : k < 4 := hk
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
          · exact hcL
          · exact G_p.toPlaneTri.adj_symm hqL
          · exact hqR
          · simp only [List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm hcR
        · intro ⟨k, hk⟩ ⟨l, hl⟩ h1' h2'
          have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
          have ha' : (k + 1) % 4 ≠ l := h1'; have hb' : (l + 1) % 4 ≠ k := h2'
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
            rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
          all_goals first
            | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
            | exact absurd rfl ha' | exact absurd rfl hb'
            | exact hno_cq | exact fun h => hno_cq (G_p.toPlaneTri.adj_symm h)
            | exact hnoLR | exact fun h => hnoLR (G_p.toPlaneTri.adj_symm h)
      obtain ⟨M, hM_mem, hM4, _, _⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
      have hM_notin : M ∉ [c, G_p.toPlaneTri.oppLeft dcp, q, G_p.toPlaneTri.oppRight dcp] :=
        fun h => hM_mem (List.mem_toFinset.mpr h)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hM_notin
      have hM_eq_pair : ({G_p.toPlaneTri.oppLeft dcp, G_p.toPlaneTri.oppRight dcp} : Finset V) =
          {G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} := by
        have hsub : ({G_p.toPlaneTri.oppLeft dcp, G_p.toPlaneTri.oppRight dcp} : Finset V) ⊆
            {G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> assumption
        have hne_pq : G_p.toPlaneTri.oppLeft dpq ≠ G_p.toPlaneTri.oppRight dpq :=
          G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 dpq
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_opp_lr, Finset.card_pair hne_pq])
      have hM_not_dpq : M ≠ G_p.toPlaneTri.oppLeft dpq ∧ M ≠ G_p.toPlaneTri.oppRight dpq := by
        constructor <;> intro hm
        · have : M ∈ ({G_p.toPlaneTri.oppLeft dcp, G_p.toPlaneTri.oppRight dcp} : Finset V) := by
            rw [hM_eq_pair, hm]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h; exact hM_notin.2.1 h; exact hM_notin.2.2.2 h
        · have : M ∈ ({G_p.toPlaneTri.oppLeft dcp, G_p.toPlaneTri.oppRight dcp} : Finset V) := by
            rw [hM_eq_pair, hm]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h; exact hM_notin.2.1 h; exact hM_notin.2.2.2 h
      have hM_deg' : G'.deg M = 4 := by
        have := hdeg'_eq M; rw [hdpq_v, hdpq_h] at this
        have hMp : M ≠ p := fun h => by rw [h, hdp7] at hM4; omega
        have hMq : M ≠ q := fun h => by rw [h, hdq7] at hM4; omega
        simp [hMp, hMq, hM_not_dpq.1, hM_not_dpq.2, hM4] at this; omega
      rcases (hO_iff M).mp (by omega) with rfl | rfl | rfl <;> omega
    -- `G_p` has NO `deg 4` vertex!
    have hno4_G : ∀ v : V, G_p.deg v ≠ 4 := fun v hv4 => by
      have h1 := hdeg'_eq v; rw [hdpq_v, hdpq_h] at h1
      have hvc : v ≠ c := fun h => by rw [h, hc8] at hv4; omega
      have hvp : v ≠ p := fun h => by rw [h, hdp7] at hv4; omega
      have hvq : v ≠ q := fun h => by rw [h, hdq7] at hv4; omega
      simp only [hvp, hvq, or_self, ↓reduceIte, sub_zero] at h1
      have hraised : v = G_p.toPlaneTri.oppLeft dpq ∨ v = G_p.toPlaneTri.oppRight dpq := by
        by_contra hn; simp only [hn, ↓reduceIte, add_zero] at h1
        rcases (hO_iff v).mp (by omega) with rfl | rfl | rfl <;> omega
      have hdeg'v : G'.deg v = 5 := by simp only [hraised, ↓reduceIte] at h1; omega
      have hv_eq : v = v₁ ∨ v = v₂ := by
        rcases (hO_iff v).mp (by omega) with h | h | h
        · exact absurd h hvc
        · exact Or.inl h
        · exact Or.inr h
      have hcv : G_p.toPlaneTri.adj c v := by rcases hv_eq with rfl | rfl <;> assumption
      have hpv : G_p.toPlaneTri.adj p v := by
        rcases hraised with rfl | rfl
        · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dpq
        · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppRight dpq
      have hbf3 := G_p.three_cycle_facial c p v hcp_a hpv (G_p.toPlaneTri.adj_symm hcv)
      have hmem_lr : v = G_p.toPlaneTri.oppLeft dcp ∨ v = G_p.toPlaneTri.oppRight dcp := by
        rcases hbf3 with ⟨d', h1', h2', h3'⟩ | ⟨d', h1', h2', h3'⟩
        · exact Or.inl (by rw [G_p.no_parallel dcp d' (hdcp_v.trans h1'.symm) (hdcp_h.trans h2'.symm)]; exact h3'.symm)
        · have htw_eq : dcp = G_p.T.twin d' := G_p.no_parallel dcp (G_p.T.twin d')
            (hdcp_v.trans h2'.symm) (hdcp_h.trans (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact h1'.symm))
          refine Or.inr ?_
          rw [htw_eq]; unfold PlaneTri.oppRight; rw [G_p.T.twin_invol]; exact h3'.symm
      have hother_not_raised : ∀ (u : V),
          (u = G_p.toPlaneTri.oppLeft dcp ∨ u = G_p.toPlaneTri.oppRight dcp) →
          u ≠ v → u = v₁ ∨ u = v₂ := fun u hu huv => by
        have hu_not_r : ¬ (u = G_p.toPlaneTri.oppLeft dpq ∨ u = G_p.toPlaneTri.oppRight dpq) := fun hur => by
          rcases hmem_lr with rfl | rfl <;> rcases hu with rfl | rfl
          · exact huv rfl
          · exact hnot_both_raised ⟨hraised, hur⟩
          · exact hnot_both_raised ⟨hur, hraised⟩
          · exact huv rfl
        have hu_lt6 : G_p.deg u < 6 := by rcases hu with rfl | rfl; exact hdcp_c.2.2.1; exact hdcp_c.2.2.2
        have hup : u ≠ p := fun h => by rw [h, hdp7] at hu_lt6; omega
        have huq : u ≠ q := fun h => by rw [h, hdq7] at hu_lt6; omega
        have huc : u ≠ c := fun h => by rw [h, hc8] at hu_lt6; omega
        have hdu' : G'.deg u = G_p.deg u := by
          have := hdeg'_eq u; rw [hdpq_v, hdpq_h] at this
          rw [if_neg (not_or.mpr ⟨hup, huq⟩), if_neg hu_not_r] at this; omega
        rcases (hO_iff u).mp (by omega) with h | h | h
        · exact absurd h huc
        · exact Or.inl h
        · exact Or.inr h
      have hL_in := hother_not_raised (G_p.toPlaneTri.oppLeft dcp) (Or.inl rfl)
      have hR_in := hother_not_raised (G_p.toPlaneTri.oppRight dcp) (Or.inr rfl)
      have hm1 : ip - 1 = iv1 ∨ ip - 1 = iv2 := by
        have hv_or : G_p.toPlaneTri.oppLeft dcp = v₁ ∨ G_p.toPlaneTri.oppLeft dcp = v₂ := by
          by_cases he : G_p.toPlaneTri.oppLeft dcp = v
          · rwa [he]
          · exact hL_in he
        rcases hv_or with h | h
        · exact Or.inl (hf_inj (hoLp.symm.trans (h.trans hiv1.symm)))
        · exact Or.inr (hf_inj (hoLp.symm.trans (h.trans hiv2.symm)))
      have hm2 : ip + 1 = iv1 ∨ ip + 1 = iv2 := by
        have hv_or : G_p.toPlaneTri.oppRight dcp = v₁ ∨ G_p.toPlaneTri.oppRight dcp = v₂ := by
          by_cases he : G_p.toPlaneTri.oppRight dcp = v
          · rwa [he]
          · exact hR_in he
        rcases hv_or with h | h
        · exact Or.inl (hf_inj (hoRp.symm.trans (h.trans hiv1.symm)))
        · exact Or.inr (hf_inj (hoRp.symm.trans (h.trans hiv2.symm)))
      exact hnot_both_v ⟨hm1, hm2⟩
    have hdeg_oL : G_p.deg (G_p.toPlaneTri.oppLeft dcp) = 5 := by
      have := hno4_G (G_p.toPlaneTri.oppLeft dcp); have := hdeg4 (G_p.toPlaneTri.oppLeft dcp); have := hdcp_c.2.2.1; omega
    have hdeg_oR : G_p.deg (G_p.toPlaneTri.oppRight dcp) = 5 := by
      have := hno4_G (G_p.toPlaneTri.oppRight dcp); have := hdeg4 (G_p.toPlaneTri.oppRight dcp); have := hdcp_c.2.2.2; omega
    have hraised_one : (G_p.toPlaneTri.oppLeft dcp = G_p.toPlaneTri.oppLeft dpq ∨
        G_p.toPlaneTri.oppLeft dcp = G_p.toPlaneTri.oppRight dpq) ∨
        (G_p.toPlaneTri.oppRight dcp = G_p.toPlaneTri.oppLeft dpq ∨
        G_p.toPlaneTri.oppRight dcp = G_p.toPlaneTri.oppRight dpq) := by
      by_contra hn; push Not at hn
      have h1 : G'.deg (G_p.toPlaneTri.oppLeft dcp) = 5 := by
        have := hdeg'_eq (G_p.toPlaneTri.oppLeft dcp); rw [hdpq_v, hdpq_h] at this
        have hnp : G_p.toPlaneTri.oppLeft dcp ≠ p := fun h => by rw [h, hdp7] at hdeg_oL; omega
        have hnq : G_p.toPlaneTri.oppLeft dcp ≠ q := fun h => by rw [h, hdq7] at hdeg_oL; omega
        simp [hnp, hnq, hn.1.1, hn.1.2, hdeg_oL] at this; omega
      have h2 : G'.deg (G_p.toPlaneTri.oppRight dcp) = 5 := by
        have := hdeg'_eq (G_p.toPlaneTri.oppRight dcp); rw [hdpq_v, hdpq_h] at this
        have hnp : G_p.toPlaneTri.oppRight dcp ≠ p := fun h => by rw [h, hdp7] at hdeg_oR; omega
        have hnq : G_p.toPlaneTri.oppRight dcp ≠ q := fun h => by rw [h, hdq7] at hdeg_oR; omega
        simp [hnp, hnq, hn.2.1, hn.2.2, hdeg_oR] at this; omega
      have hm1 : ip - 1 = iv1 ∨ ip - 1 = iv2 := by
        rcases (hO_iff _).mp (by rw [h1]; omega) with h | h | h
        · rw [h, hc8] at hdeg_oL; omega
        · exact Or.inl (hf_inj (hoLp.symm.trans (h.trans hiv1.symm)))
        · exact Or.inr (hf_inj (hoLp.symm.trans (h.trans hiv2.symm)))
      have hm2 : ip + 1 = iv1 ∨ ip + 1 = iv2 := by
        rcases (hO_iff _).mp (by rw [h2]; omega) with h | h | h
        · rw [h, hc8] at hdeg_oR; omega
        · exact Or.inl (hf_inj (hoRp.symm.trans (h.trans hiv1.symm)))
        · exact Or.inr (hf_inj (hoRp.symm.trans (h.trans hiv2.symm)))
      exact hnot_both_v ⟨hm1, hm2⟩
    -- Main weight-table contradiction at scale `m = 3`.
    have hfin_A2 : ∀ (x1 x2 u2 u3 u4 v2' u6 y : V),
        (x1 = G_p.T.head (f (ip - 1)) ∧ x2 = G_p.T.head (f (ip + 1)) ∧ u2 = G_p.T.head (f (ip + 2)) ∧
         u3 = G_p.T.head (f (ip + 3)) ∧ u4 = G_p.T.head (f (ip + 4)) ∧ v2' = G_p.T.head (f (ip + 5)) ∧
         u6 = G_p.T.head (f (ip + 6)) ∨
         x1 = G_p.T.head (f (ip + 1)) ∧ x2 = G_p.T.head (f (ip - 1)) ∧ u2 = G_p.T.head (f (ip - 2)) ∧
         u3 = G_p.T.head (f (ip - 3)) ∧ u4 = G_p.T.head (f (ip - 4)) ∧ v2' = G_p.T.head (f (ip - 5)) ∧
         u6 = G_p.T.head (f (ip - 6))) →
        ({x1, y} : Finset V) = {G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} →
        G_p.deg x1 = 5 → G_p.deg x2 = 5 → G_p.deg y = 5 → G_p.deg v2' = 5 →
        (∀ v : V, G_p.deg v ≠ 6 → v = c ∨ v = p ∨ v = q ∨ v = x1 ∨ v = x2 ∨ v = y ∨ v = v2') →
        False := by
      intro x1 x2 u2 u3 u4 v2' u6 y hring hxy_eq hdx1 hdx2 hdy hdv2' hall_exc
      have hno_pu : ∀ u ∈ ({u2, u3, u4, v2', u6} : Finset V), ¬ G_p.toPlaneTri.adj p u := by
        intro u hu hpu
        have hcu : G_p.toPlaneTri.adj c u := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hring with ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩ <;>
            rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact ⟨f (ip + 2), hfv _, rfl⟩
          · exact ⟨f (ip + 3), hfv _, rfl⟩
          · exact ⟨f (ip + 4), hfv _, rfl⟩
          · exact ⟨f (ip + 5), hfv _, rfl⟩
          · exact ⟨f (ip + 6), hfv _, rfl⟩
          · exact ⟨f (ip - 2), hfv _, rfl⟩
          · exact ⟨f (ip - 3), hfv _, rfl⟩
          · exact ⟨f (ip - 4), hfv _, rfl⟩
          · exact ⟨f (ip - 5), hfv _, rfl⟩
          · exact ⟨f (ip - 6), hfv _, rfl⟩
        have hbf3 := G_p.three_cycle_facial c p u hcp_a hpu (G_p.toPlaneTri.adj_symm hcu)
        have hia_opp : u = G_p.T.head (f (ip - 1)) ∨ u = G_p.T.head (f (ip + 1)) := by
          rw [← hoLp, ← hoRp]
          rcases hbf3 with ⟨d', h1', h2', h3'⟩ | ⟨d', h1', h2', h3'⟩
          · exact Or.inl (by rw [G_p.no_parallel dcp d' (hdcp_v.trans h1'.symm) (hdcp_h.trans h2'.symm)]; exact h3'.symm)
          · have htw_eq : dcp = G_p.T.twin d' := G_p.no_parallel dcp (G_p.T.twin d')
              (hdcp_v.trans h2'.symm) (hdcp_h.trans (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact h1'.symm))
            exact Or.inr (by rw [htw_eq]; unfold PlaneTri.oppRight; rw [G_p.T.twin_invol]; exact h3'.symm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hring with ⟨_, _, h2, h3, h4, h5, h6⟩ | ⟨_, _, h2, h3, h4, h5, h6⟩ <;>
          rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          rcases hia_opp with h | h <;>
          (first | rw [h2] at h | rw [h3] at h | rw [h4] at h | rw [h5] at h | rw [h6] at h) <;>
          exact absurd (hf_inj h) (by fin_cases ip <;> decide)
      have hno_x1u : ∀ u ∈ ({u2, u3} : Finset V), ¬ G_p.toPlaneTri.adj x1 u := by
        intro u hu hx1u
        have hcx1 : G_p.toPlaneTri.adj c x1 := by
          rcases hring with ⟨rfl,_,_,_,_,_,_⟩ | ⟨rfl,_,_,_,_,_,_⟩
          · exact ⟨f (ip - 1), hfv _, rfl⟩
          · exact ⟨f (ip + 1), hfv _, rfl⟩
        have hcu : G_p.toPlaneTri.adj c u := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hring with ⟨_,_,rfl,rfl,_,_,_⟩ | ⟨_,_,rfl,rfl,_,_,_⟩ <;> rcases hu with rfl | rfl
          · exact ⟨f (ip + 2), hfv _, rfl⟩
          · exact ⟨f (ip + 3), hfv _, rfl⟩
          · exact ⟨f (ip - 2), hfv _, rfl⟩
          · exact ⟨f (ip - 3), hfv _, rfl⟩
        obtain ⟨ix1, hix1⟩ := (hf_iff x1).mp hcx1
        have hbf3 := G_p.three_cycle_facial c x1 u hcx1 hx1u (G_p.toPlaneTri.adj_symm hcu)
        have hix1_opp : u = G_p.T.head (f (ix1 - 1)) ∨ u = G_p.T.head (f (ix1 + 1)) := by
          rcases hbf3 with ⟨d', h1', h2', h3'⟩ | ⟨d', h1', h2', h3'⟩
          · have hd'_eq : d' = f ix1 := G_p.no_parallel d' (f ix1) (h1'.trans (hfv ix1).symm) (h2'.trans hix1.symm)
            exact Or.inl (by rw [← (hf_opp ix1).1, ← hd'_eq]; exact h3'.symm)
          · have hd'_eq : f ix1 = G_p.T.twin d' := G_p.no_parallel (f ix1) (G_p.T.twin d')
              ((hfv ix1).trans h2'.symm) (hix1.trans (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact h1'.symm))
            refine Or.inr ?_
            rw [← (hf_opp ix1).2, hd'_eq]; unfold PlaneTri.oppRight; rw [G_p.T.twin_invol]; exact h3'.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hring with ⟨hx1',_,h2,h3,_,_,_⟩ | ⟨hx1',_,h2,h3,_,_,_⟩
        · have hx1_eq : ix1 = ip - 1 := hf_inj (hix1.trans hx1')
          rw [hx1_eq] at hix1_opp
          rcases hu with rfl | rfl <;> rcases hix1_opp with h | h <;>
            (first | rw [h2] at h | rw [h3] at h) <;> exact absurd (hf_inj h) (by fin_cases ip <;> decide)
        · have hx1_eq : ix1 = ip + 1 := hf_inj (hix1.trans hx1')
          rw [hx1_eq] at hix1_opp
          rcases hu with rfl | rfl <;> rcases hix1_opp with h | h <;>
            (first | rw [h2] at h | rw [h3] at h) <;> exact absurd (hf_inj h) (by fin_cases ip <;> decide)
      have hstep_b : ∀ u ∈ ({u2, u3, u4, v2'} : Finset V), ¬ G_p.toPlaneTri.adj q u := by
        intro u hu hqu
        have hcu : G_p.toPlaneTri.adj c u := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hring with ⟨_, _, rfl, rfl, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, rfl, rfl, _⟩ <;>
            rcases hu with rfl | rfl | rfl | rfl
          · exact ⟨f (ip + 2), hfv _, rfl⟩
          · exact ⟨f (ip + 3), hfv _, rfl⟩
          · exact ⟨f (ip + 4), hfv _, rfl⟩
          · exact ⟨f (ip + 5), hfv _, rfl⟩
          · exact ⟨f (ip - 2), hfv _, rfl⟩
          · exact ⟨f (ip - 3), hfv _, rfl⟩
          · exact ⟨f (ip - 4), hfv _, rfl⟩
          · exact ⟨f (ip - 5), hfv _, rfl⟩
        have hno_pu' : ¬ G_p.toPlaneTri.adj p u := hno_pu u (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
        have hcu_ne : c ≠ u := fun h => by
          subst h; rcases hcu with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        have hpu_ne : p ≠ u := fun h => by
          subst h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hring with ⟨_, _, h2, h3, h4, h5, _⟩ | ⟨_, _, h2, h3, h4, h5, _⟩ <;>
            rcases hu with rfl | rfl | rfl | rfl
          · exact absurd (hf_inj (hip.trans h2)) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (hip.trans h3)) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (hip.trans h4)) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (hip.trans h5)) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (hip.trans h2)) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (hip.trans h3)) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (hip.trans h4)) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (hip.trans h5)) (by fin_cases ip <;> decide)
        have hqu_ne : q ≠ u := fun h => hno_cq (h ▸ hcu)
        have hC4 : G_p.toPlaneTri.isChordless [c, p, q, u] := by
          refine ⟨by simp, by simp [hcp, hcq, hcu_ne, hpq, hpu_ne, hqu_ne], ?_, ?_⟩
          · intro ⟨k, hk⟩; have : k < 4 := hk
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
            · exact hcp_a
            · exact hpq_a
            · exact hqu
            · simp only [List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm hcu
          · intro ⟨k, hk⟩ ⟨l, hl⟩ h1' h2'
            have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
            have ha' : (k + 1) % 4 ≠ l := h1'; have hb' : (l + 1) % 4 ≠ k := h2'
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
              rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
            all_goals first
              | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
              | exact absurd rfl ha' | exact absurd rfl hb'
              | exact hno_cq | exact fun h => hno_cq (G_p.toPlaneTri.adj_symm h)
              | exact hno_pu' | exact fun h => hno_pu' (G_p.toPlaneTri.adj_symm h)
        obtain ⟨M, _, hM4, _, _⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
        exact hno4_G M hM4
      have hpy : G_p.toPlaneTri.adj p y := by
        have hym : y ∈ ({G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} : Finset V) := by
          rw [← hxy_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hym
        rcases hym with rfl | rfl
        · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dpq
        · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppRight dpq
      have hpx1 : G_p.toPlaneTri.adj p x1 := by
        have hm : x1 ∈ ({G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} : Finset V) := by
          rw [← hxy_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dpq
        · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppRight dpq
      have hqx1 : G_p.toPlaneTri.adj q x1 := by
        have hm : x1 ∈ ({G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} : Finset V) := by
          rw [← hxy_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hdpq_h ▸ G_p.toPlaneTri.adj_head_oppLeft dpq
        · exact hdpq_h ▸ G_p.toPlaneTri.adj_head_oppRight dpq
      have hmem_ne : ∀ u : V, (u = u2 ∨ u = u3 ∨ u = u4 ∨ u = u6) →
          u ≠ c ∧ u ≠ p ∧ u ≠ q ∧ u ≠ x1 ∧ u ≠ x2 ∧ u ≠ y ∧ u ≠ v2' := by
        intro u hu
        have hcu : G_p.toPlaneTri.adj c u := by
          rcases hring with ⟨_,_,rfl,rfl,rfl,_,rfl⟩|⟨_,_,rfl,rfl,rfl,_,rfl⟩ <;>
            rcases hu with rfl|rfl|rfl|rfl
          · exact ⟨f (ip + 2), hfv _, rfl⟩
          · exact ⟨f (ip + 3), hfv _, rfl⟩
          · exact ⟨f (ip + 4), hfv _, rfl⟩
          · exact ⟨f (ip + 6), hfv _, rfl⟩
          · exact ⟨f (ip - 2), hfv _, rfl⟩
          · exact ⟨f (ip - 3), hfv _, rfl⟩
          · exact ⟨f (ip - 4), hfv _, rfl⟩
          · exact ⟨f (ip - 6), hfv _, rfl⟩
        refine ⟨fun h => by subst h; rcases hcu with ⟨e,e1,e2⟩; exact G_p.no_loop e (e1.trans e2.symm),
          ?_, fun h => hno_cq (h ▸ hcu), ?_, ?_, ?_, ?_⟩
        · rcases hring with ⟨_,_,h2,h3,h4,_,h6⟩|⟨_,_,h2,h3,h4,_,h6⟩ <;>
            rcases hu with rfl|rfl|rfl|rfl <;> intro heq
          · exact absurd (hf_inj (h2.symm.trans (heq.trans hip.symm))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h3.symm.trans (heq.trans hip.symm))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h4.symm.trans (heq.trans hip.symm))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h6.symm.trans (heq.trans hip.symm))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h2.symm.trans (heq.trans hip.symm))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h3.symm.trans (heq.trans hip.symm))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h4.symm.trans (heq.trans hip.symm))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h6.symm.trans (heq.trans hip.symm))) (by fin_cases ip <;> decide)
        · rcases hring with ⟨hx1',_,h2,h3,h4,_,h6⟩|⟨hx1',_,h2,h3,h4,_,h6⟩ <;>
            rcases hu with rfl|rfl|rfl|rfl <;> intro heq
          · exact absurd (hf_inj (h2.symm.trans (heq.trans hx1'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h3.symm.trans (heq.trans hx1'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h4.symm.trans (heq.trans hx1'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h6.symm.trans (heq.trans hx1'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h2.symm.trans (heq.trans hx1'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h3.symm.trans (heq.trans hx1'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h4.symm.trans (heq.trans hx1'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h6.symm.trans (heq.trans hx1'))) (by fin_cases ip <;> decide)
        · rcases hring with ⟨_,hx2',h2,h3,h4,_,h6⟩|⟨_,hx2',h2,h3,h4,_,h6⟩ <;>
            rcases hu with rfl|rfl|rfl|rfl <;> intro heq
          · exact absurd (hf_inj (h2.symm.trans (heq.trans hx2'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h3.symm.trans (heq.trans hx2'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h4.symm.trans (heq.trans hx2'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h6.symm.trans (heq.trans hx2'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h2.symm.trans (heq.trans hx2'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h3.symm.trans (heq.trans hx2'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h4.symm.trans (heq.trans hx2'))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h6.symm.trans (heq.trans hx2'))) (by fin_cases ip <;> decide)
        · intro heq; subst heq
          refine hno_pu u ?_ hpy
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hu with rfl|rfl|rfl|rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · rcases hring with ⟨_,_,h2,h3,h4,hv2'',h6⟩|⟨_,_,h2,h3,h4,hv2'',h6⟩ <;>
            rcases hu with rfl|rfl|rfl|rfl <;> intro heq
          · exact absurd (hf_inj (h2.symm.trans (heq.trans hv2''))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h3.symm.trans (heq.trans hv2''))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h4.symm.trans (heq.trans hv2''))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h6.symm.trans (heq.trans hv2''))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h2.symm.trans (heq.trans hv2''))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h3.symm.trans (heq.trans hv2''))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h4.symm.trans (heq.trans hv2''))) (by fin_cases ip <;> decide)
          · exact absurd (hf_inj (h6.symm.trans (heq.trans hv2''))) (by fin_cases ip <;> decide)
      have h_ring_deg : G_p.deg u2 = 6 ∧ G_p.deg u3 = 6 ∧ G_p.deg u4 = 6 ∧ G_p.deg u6 = 6 := by
        have hdeg_of_ne : ∀ u : V, (u = u2 ∨ u = u3 ∨ u = u4 ∨ u = u6) → G_p.deg u = 6 := fun u hu => by
          by_contra hne; have hne' := hmem_ne u hu
          rcases hall_exc u hne with rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact hne'.1 rfl
          · exact hne'.2.1 rfl
          · exact hne'.2.2.1 rfl
          · exact hne'.2.2.2.1 rfl
          · exact hne'.2.2.2.2.1 rfl
          · exact hne'.2.2.2.2.2.1 rfl
          · exact hne'.2.2.2.2.2.2 rfl
        exact ⟨hdeg_of_ne u2 (Or.inl rfl), hdeg_of_ne u3 (Or.inr (Or.inl rfl)),
          hdeg_of_ne u4 (Or.inr (Or.inr (Or.inl rfl))), hdeg_of_ne u6 (Or.inr (Or.inr (Or.inr rfl)))⟩
      -- Pairwise distinctness of `{c, p, q, x1, x2, y, v2'}`!
      have h_c_ne : c ≠ x1 ∧ c ≠ x2 ∧ c ≠ y ∧ c ≠ v2' :=
        ⟨fun h => by rw [← h, hc8] at hdx1; omega, fun h => by rw [← h, hc8] at hdx2; omega,
         fun h => by rw [← h, hc8] at hdy; omega, fun h => by rw [← h, hc8] at hdv2'; omega⟩
      have h_p_ne : p ≠ x1 ∧ p ≠ x2 ∧ p ≠ y ∧ p ≠ v2' :=
        ⟨fun h => by rw [← h, hdp7] at hdx1; omega, fun h => by rw [← h, hdp7] at hdx2; omega,
         fun h => by rw [← h, hdp7] at hdy; omega, fun h => by rw [← h, hdp7] at hdv2'; omega⟩
      have h_q_ne : q ≠ x1 ∧ q ≠ x2 ∧ q ≠ y ∧ q ≠ v2' :=
        ⟨fun h => by rw [← h, hdq7] at hdx1; omega, fun h => by rw [← h, hdq7] at hdx2; omega,
         fun h => by rw [← h, hdq7] at hdy; omega, fun h => by rw [← h, hdq7] at hdv2'; omega⟩
      have hx1_ne_y : x1 ≠ y := fun h => by
        have hne_pq : G_p.toPlaneTri.oppLeft dpq ≠ G_p.toPlaneTri.oppRight dpq :=
          G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 dpq
        have hc2 := congrArg Finset.card hxy_eq
        rw [h, Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hne_pq] at hc2; omega
      have hx1_ne_x2 : x1 ≠ x2 := by
        rcases hring with ⟨h1',h2',_,_,_,_,_⟩|⟨h1',h2',_,_,_,_,_⟩ <;> rw [h1', h2'] <;>
          exact hf_inj.ne (by fin_cases ip <;> decide)
      have hx1_ne_v2 : x1 ≠ v2' := by
        rcases hring with ⟨h1',_,_,_,_,h5',_⟩|⟨h1',_,_,_,_,h5',_⟩ <;> rw [h1', h5'] <;>
          exact hf_inj.ne (by fin_cases ip <;> decide)
      have hx2_ne_v2 : x2 ≠ v2' := by
        rcases hring with ⟨_,h2',_,_,_,h5',_⟩|⟨_,h2',_,_,_,h5',_⟩ <;> rw [h2', h5'] <;>
          exact hf_inj.ne (by fin_cases ip <;> decide)
      have hy_ne_x2 : y ≠ x2 := fun h => by
        subst h
        have hy_r : y = G_p.toPlaneTri.oppLeft dpq ∨ y = G_p.toPlaneTri.oppRight dpq := by
          have hm : y ∈ ({G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} : Finset V) := by
            rw [← hxy_eq]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
        have hx1_r : x1 = G_p.toPlaneTri.oppLeft dpq ∨ x1 = G_p.toPlaneTri.oppRight dpq := by
          have hm : x1 ∈ ({G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} : Finset V) := by
            rw [← hxy_eq]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
        rcases hring with ⟨hx1',hx2',_,_,_,_,_⟩|⟨hx1',hx2',_,_,_,_,_⟩
        · exact hnot_both_raised ⟨by rw [hoLp, ← hx1']; exact hx1_r, by rw [hoRp, ← hx2']; exact hy_r⟩
        · exact hnot_both_raised ⟨by rw [hoLp, ← hx2']; exact hy_r, by rw [hoRp, ← hx1']; exact hx1_r⟩
      have hy_ne_v2 : y ≠ v2' := fun h => by
        subst h; exact hno_pu y (by simp) hpy
      -- Weight function at scale `m = 3`:
      let wN : V → ℕ := fun v =>
        if v = c then 4
        else if v = q then 3
        else if v = p ∨ v = x1 ∨ v = u2 ∨ v = u3 then 2
        else if v = x2 ∨ v = u4 ∨ v = u6 ∨ (G_p.toPlaneTri.adj q v ∧ v ≠ y) then 1
        else 0
      have hwN_le4 : ∀ v : V, wN v ≤ 4 := fun v => by dsimp only [wN]; split_ifs <;> omega
      have hwN_le3_of_ne_c : ∀ v : V, v ≠ c → wN v ≤ 3 := fun v hv => by
        dsimp only [wN]; simp only [hv, ↓reduceIte]; split_ifs <;> omega
      have hwN_c : wN c = 4 := by simp [wN]
      have hwN_q : wN q = 3 := by simp [wN, hcq.symm]
      have hwN_p : wN p = 2 := by simp [wN, hcp.symm, hpq]
      have hwN_x1 : wN x1 = 2 := by simp [wN, h_c_ne.1.symm, h_q_ne.1.symm]
      have hwN_u2 : wN u2 = 2 := by
        have h := hmem_ne u2 (Or.inl rfl); simp [wN, h.1, h.2.2.1]
      have hwN_u3 : wN u3 = 2 := by
        have h := hmem_ne u3 (Or.inr (Or.inl rfl)); simp [wN, h.1, h.2.2.1]
      have h_ne_pair : ∀ u : V, (u = u2 ∨ u = u3 ∨ u = u4 ∨ u = u6) → u ≠ p ∧ u ≠ x1 ∧ u ≠ u2 ∨ True :=
        fun _ _ => Or.inr trivial
      have hwN_y : wN y = 0 := by
        have hno_u : y ≠ u2 ∧ y ≠ u3 ∧ y ≠ u4 ∧ y ≠ u6 :=
          ⟨(hmem_ne u2 (Or.inl rfl)).2.2.2.2.2.1.symm, (hmem_ne u3 (Or.inr (Or.inl rfl))).2.2.2.2.2.1.symm,
           (hmem_ne u4 (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.2.2.1.symm,
           (hmem_ne u6 (Or.inr (Or.inr (Or.inr rfl)))).2.2.2.2.2.1.symm⟩
        simp [wN, h_c_ne.2.2.1.symm, h_q_ne.2.2.1.symm, h_p_ne.2.2.1.symm, hx1_ne_y.symm, hy_ne_x2, hno_u.1, hno_u.2.1, hno_u.2.2.1, hno_u.2.2.2]
      have hwN_x2 : wN x2 = 1 := by
        have hno_u : x2 ≠ u2 ∧ x2 ≠ u3 :=
          ⟨(hmem_ne u2 (Or.inl rfl)).2.2.2.2.1.symm, (hmem_ne u3 (Or.inr (Or.inl rfl))).2.2.2.2.1.symm⟩
        simp [wN, h_c_ne.2.1.symm, h_q_ne.2.1.symm, h_p_ne.2.1.symm, hx1_ne_x2.symm, hno_u.1, hno_u.2]
      have hwN_u4 : wN u4 = 1 := by
        have h := hmem_ne u4 (Or.inr (Or.inr (Or.inl rfl)))
        have h42 : u4 ≠ u2 := by rcases hring with ⟨_,_,h2,_,h4,_,_⟩|⟨_,_,h2,_,h4,_,_⟩ <;> rw [h2, h4] <;> exact hf_inj.ne (by fin_cases ip <;> decide)
        have h43 : u4 ≠ u3 := by rcases hring with ⟨_,_,_,h3,h4,_,_⟩|⟨_,_,_,h3,h4,_,_⟩ <;> rw [h3, h4] <;> exact hf_inj.ne (by fin_cases ip <;> decide)
        simp [wN, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h42, h43]
      have hwN_u6 : wN u6 = 1 := by
        have h := hmem_ne u6 (Or.inr (Or.inr (Or.inr rfl)))
        have h62 : u6 ≠ u2 := by rcases hring with ⟨_,_,h2,_,_,_,h6⟩|⟨_,_,h2,_,_,_,h6⟩ <;> rw [h2, h6] <;> exact hf_inj.ne (by fin_cases ip <;> decide)
        have h63 : u6 ≠ u3 := by rcases hring with ⟨_,_,_,h3,_,_,h6⟩|⟨_,_,_,h3,_,_,h6⟩ <;> rw [h3, h6] <;> exact hf_inj.ne (by fin_cases ip <;> decide)
        simp [wN, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h62, h63]
      have hwN_v2' : wN v2' = 0 := by
        have hno_u : v2' ≠ u2 ∧ v2' ≠ u3 ∧ v2' ≠ u4 ∧ v2' ≠ u6 :=
          ⟨(hmem_ne u2 (Or.inl rfl)).2.2.2.2.2.2.symm, (hmem_ne u3 (Or.inr (Or.inl rfl))).2.2.2.2.2.2.symm,
           (hmem_ne u4 (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.2.2.2.symm,
           (hmem_ne u6 (Or.inr (Or.inr (Or.inr rfl)))).2.2.2.2.2.2.symm⟩
        have hnqv2 : ¬ G_p.toPlaneTri.adj q v2' := hstep_b v2' (by simp)
        simp [wN, h_c_ne.2.2.2.symm, h_q_ne.2.2.2.symm, h_p_ne.2.2.2.symm, hx1_ne_v2.symm, hx2_ne_v2.symm, hno_u.1, hno_u.2.1, hno_u.2.2.1, hno_u.2.2.2, hnqv2]
      obtain ⟨tab, hT, hface, hwall⟩ : ∃ tab : Fin 8 → ℕ,
          (∀ k : Fin 8, wN (G_p.T.head (f k)) = tab (k - ip)) ∧
          (∀ o : Fin 8, 4 + tab o ≤ 3 + tab (o - 1) + tab (o + 1)) ∧
          (∀ o : Fin 8, 2 ≤ tab o + tab (o - 3)) := by
        rcases hring with ⟨hx1',hx2',hu2',hu3',hu4',hv2'',hu6'⟩ | ⟨hx1',hx2',hu2',hu3',hu4',hv2'',hu6'⟩
        · refine ⟨![2,1,2,2,1,0,1,2], ?_, by decide, by decide⟩
          intro k
          obtain ⟨o, rfl⟩ : ∃ o, k = ip + o := ⟨k - ip, by abel⟩
          have e : ip + o - ip = o := by abel
          rw [e]; clear e
          fin_cases o
          · show wN (G_p.T.head (f (ip + 0))) = 2
            rw [add_zero, hip, hwN_p]
          · show wN (G_p.T.head (f (ip + 1))) = 1
            rw [← hx2', hwN_x2]
          · show wN (G_p.T.head (f (ip + 2))) = 2
            rw [← hu2', hwN_u2]
          · show wN (G_p.T.head (f (ip + 3))) = 2
            rw [← hu3', hwN_u3]
          · show wN (G_p.T.head (f (ip + 4))) = 1
            rw [← hu4', hwN_u4]
          · show wN (G_p.T.head (f (ip + 5))) = 0
            rw [← hv2'', hwN_v2']
          · show wN (G_p.T.head (f (ip + 6))) = 1
            rw [← hu6', hwN_u6]
          · show wN (G_p.T.head (f (ip + 7))) = 2
            rw [show ip + 7 = ip - 1 by fin_cases ip <;> decide, ← hx1', hwN_x1]
        · refine ⟨![2,2,1,0,1,2,2,1], ?_, by decide, by decide⟩
          intro k
          obtain ⟨o, rfl⟩ : ∃ o, k = ip + o := ⟨k - ip, by abel⟩
          have e : ip + o - ip = o := by abel
          rw [e]; clear e
          fin_cases o
          · show wN (G_p.T.head (f (ip + 0))) = 2
            rw [add_zero, hip, hwN_p]
          · show wN (G_p.T.head (f (ip + 1))) = 2
            rw [← hx1', hwN_x1]
          · show wN (G_p.T.head (f (ip + 2))) = 1
            rw [show ip + 2 = ip - 6 by fin_cases ip <;> decide, ← hu6', hwN_u6]
          · show wN (G_p.T.head (f (ip + 3))) = 0
            rw [show ip + 3 = ip - 5 by fin_cases ip <;> decide, ← hv2'', hwN_v2']
          · show wN (G_p.T.head (f (ip + 4))) = 1
            rw [show ip + 4 = ip - 4 by fin_cases ip <;> decide, ← hu4', hwN_u4]
          · show wN (G_p.T.head (f (ip + 5))) = 2
            rw [show ip + 5 = ip - 3 by fin_cases ip <;> decide, ← hu3', hwN_u3]
          · show wN (G_p.T.head (f (ip + 6))) = 2
            rw [show ip + 6 = ip - 2 by fin_cases ip <;> decide, ← hu2', hwN_u2]
          · show wN (G_p.T.head (f (ip + 7))) = 1
            rw [show ip + 7 = ip - 1 by fin_cases ip <;> decide, ← hx2', hwN_x2]
      have hlt := G_p.weight_lt_scaled (by norm_num : (0 : ℝ) < 3) (fun v => (wN v : ℝ))
        (fun d => by
          unfold PlaneTri.faceExpr
          have h3 : G_p.T.vert d ≠ c ∨ G_p.T.head d ≠ q := by
            by_contra h; push Not at h; exact hno_cq ⟨d, h.1, h.2⟩
          have h3' : G_p.T.vert d ≠ q ∨ G_p.T.head d ≠ c := by
            by_contra h; push Not at h; exact hno_cq (G_p.toPlaneTri.adj_symm ⟨d, h.1, h.2⟩)
          have hsum6 : wN (G_p.T.vert d) + wN (G_p.T.head d) ≤ 6 := by
            by_cases hvc : G_p.T.vert d = c
            · have hhq : G_p.T.head d ≠ q := h3.resolve_left (not_not.mpr hvc)
              have hhc : G_p.T.head d ≠ c := hvc ▸ (G_p.no_loop d).symm
              have : wN (G_p.T.head d) ≤ 2 := by dsimp only [wN]; simp [hhc, hhq]; split_ifs <;> omega
              have := hwN_le4 (G_p.T.vert d); omega
            · by_cases hhc : G_p.T.head d = c
              · have hvq : G_p.T.vert d ≠ q := h3'.resolve_right (not_not.mpr hhc)
                have : wN (G_p.T.vert d) ≤ 2 := by dsimp only [wN]; simp [hvc, hvq]; split_ifs <;> omega
                have := hwN_le4 (G_p.T.head d); omega
              · have := hwN_le3_of_ne_c _ hvc; have := hwN_le3_of_ne_c _ hhc; omega
          have hsum6R : (wN (G_p.T.vert d) : ℝ) + (wN (G_p.T.head d) : ℝ) ≤ 6 := by exact_mod_cast hsum6
          linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppLeft d))])
        (fun d => by
          unfold PlaneTri.edgeExpr
          by_cases hsum3 : wN (G_p.T.vert d) + wN (G_p.T.head d) ≤ 3
          · have : (wN (G_p.T.vert d) : ℝ) + (wN (G_p.T.head d) : ℝ) ≤ 3 := by exact_mod_cast hsum3
            linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppLeft d)),
              Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppRight d))]
          · push Not at hsum3
            have hcheck_c : ∀ {e : D} {x : V}, G_p.T.vert e = c → G_p.T.head e = x →
                (wN c : ℝ) + (wN x : ℝ) - (wN (G_p.toPlaneTri.oppLeft e) : ℝ) - (wN (G_p.toPlaneTri.oppRight e) : ℝ) ≤ 3 := by
              intro e x hdv hdh
              obtain ⟨ix, hix⟩ := (hf_iff x).mp ⟨e, hdv, hdh⟩
              have hd_eq : e = f ix := G_p.no_parallel e (f ix) (hdv.trans (hfv ix).symm) (hdh.trans hix.symm)
              rw [hd_eq, (hf_opp ix).1, (hf_opp ix).2, ← hix]
              have hnat : wN c + wN (G_p.T.head (f ix)) ≤
                  3 + wN (G_p.T.head (f (ix - 1))) + wN (G_p.T.head (f (ix + 1))) := by
                rw [hwN_c, hT ix, hT (ix - 1), hT (ix + 1)]
                have e1 : ix - 1 - ip = (ix - ip) - 1 := by abel
                have e2 : ix + 1 - ip = (ix - ip) + 1 := by abel
                rw [e1, e2]; exact hface _
              exact_mod_cast (by omega : (wN c : ℤ) + wN (G_p.T.head (f ix)) - wN (G_p.T.head (f (ix - 1))) - wN (G_p.T.head (f (ix + 1))) ≤ 3)
            have hcheck_q : ∀ {e : D} {x : V}, G_p.T.vert e = q → G_p.T.head e = x →
                (wN q : ℝ) + (wN x : ℝ) - (wN (G_p.toPlaneTri.oppLeft e) : ℝ) - (wN (G_p.toPlaneTri.oppRight e) : ℝ) ≤ 3 := by
              intro e x hdv hdh
              have hqx : G_p.toPlaneTri.adj q x := ⟨e, hdv, hdh⟩
              have hxq : x ≠ q := fun h => G_p.no_loop e (hdv.trans (h.symm.trans hdh.symm))
              have hxc : x ≠ c := fun h => hno_cq (h ▸ G_p.toPlaneTri.adj_symm hqx)
              have h1L : G_p.toPlaneTri.adj q (G_p.toPlaneTri.oppLeft e) := hdv ▸ G_p.toPlaneTri.adj_vert_oppLeft e
              have h1R : G_p.toPlaneTri.adj q (G_p.toPlaneTri.oppRight e) := hdv ▸ G_p.toPlaneTri.adj_vert_oppRight e
              have hneLR' : G_p.toPlaneTri.oppLeft e ≠ G_p.toPlaneTri.oppRight e := G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 e
              have hw_ge1_of_ney : ∀ z, G_p.toPlaneTri.adj q z → z ≠ y → 1 ≤ wN z := fun z hqz hzy => by
                dsimp only [wN]
                by_cases h1 : z = c
                · rw [if_pos h1]; norm_num
                · rw [if_neg h1]
                  by_cases h2 : z = q
                  · rw [if_pos h2]; norm_num
                  · rw [if_neg h2]
                    by_cases h3 : z = p ∨ z = x1 ∨ z = u2 ∨ z = u3
                    · rw [if_pos h3]; norm_num
                    · rw [if_neg h3, if_pos (Or.inr (Or.inr (Or.inr ⟨hqz, hzy⟩)))]
              by_cases hxp : x = p
              · rw [hxp, hwN_q, hwN_p]
                have hbf3 := G_p.three_cycle_facial q p x1 (G_p.toPlaneTri.adj_symm hpq_a) hpx1 (G_p.toPlaneTri.adj_symm hqx1)
                have hx1_opp : G_p.toPlaneTri.oppLeft e = x1 ∨ G_p.toPlaneTri.oppRight e = x1 := by
                  rcases hbf3 with ⟨d', h1', h2', h3'⟩ | ⟨d', h1', h2', h3'⟩
                  · exact Or.inl (by rw [G_p.no_parallel e d' (hdv.trans h1'.symm) (hdh.trans (hxp.trans h2'.symm))]; first | exact h3' | exact h3'.symm)
                  · have htw_eq : e = G_p.T.twin d' := G_p.no_parallel e (G_p.T.twin d')
                      (hdv.trans h2'.symm) (hdh.trans (hxp.trans (by change p = G_p.T.vert (G_p.T.twin (G_p.T.twin d')); rw [G_p.T.twin_invol]; exact h1'.symm)))
                    exact Or.inr (by rw [htw_eq]; unfold PlaneTri.oppRight; rw [G_p.T.twin_invol]; first | exact h3' | exact h3'.symm)
                rcases hx1_opp with h | h <;> rw [h, hwN_x1] <;> push_cast <;>
                  linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppLeft e)), Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppRight e))]
              · by_cases hxx1 : x = x1
                · rw [hxx1, hwN_q, hwN_x1]
                  have hbf3 := G_p.three_cycle_facial q x1 p hqx1 (G_p.toPlaneTri.adj_symm hpx1) hpq_a
                  have hp_opp : G_p.toPlaneTri.oppLeft e = p ∨ G_p.toPlaneTri.oppRight e = p := by
                    rcases hbf3 with ⟨d', h1', h2', h3'⟩ | ⟨d', h1', h2', h3'⟩
                    · exact Or.inl (by rw [G_p.no_parallel e d' (hdv.trans h1'.symm) (hdh.trans (hxx1.trans h2'.symm))]; first | exact h3' | exact h3'.symm)
                    · have htw_eq : e = G_p.T.twin d' := G_p.no_parallel e (G_p.T.twin d')
                        (hdv.trans h2'.symm) (hdh.trans (hxx1.trans (by change x1 = G_p.T.vert (G_p.T.twin (G_p.T.twin d')); rw [G_p.T.twin_invol]; exact h1'.symm)))
                      exact Or.inr (by rw [htw_eq]; unfold PlaneTri.oppRight; rw [G_p.T.twin_invol]; first | exact h3' | exact h3'.symm)
                  rcases hp_opp with h | h <;> rw [h, hwN_p] <;> push_cast <;>
                    linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppLeft e)), Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppRight e))]
                · by_cases hxy' : x = y
                  · rw [hxy', hwN_q, hwN_y]; push_cast
                    linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppLeft e)), Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppRight e))]
                  · have hxu2 : x ≠ u2 := fun h => hstep_b x (by simp [h]) hqx
                    have hxu3 : x ≠ u3 := fun h => hstep_b x (by simp [h]) hqx
                    have hxw : wN x = 1 := by dsimp only [wN]; simp [hxc, hxq, hxp, hxx1, hxu2, hxu3, hqx, hxy']
                    rw [hwN_q, hxw]; push_cast
                    have h1_one : 1 ≤ wN (G_p.toPlaneTri.oppLeft e) ∨ 1 ≤ wN (G_p.toPlaneTri.oppRight e) := by
                      by_cases hL : G_p.toPlaneTri.oppLeft e = y
                      · exact Or.inr (hw_ge1_of_ney _ h1R (fun h => hneLR' (hL.trans h.symm)))
                      · exact Or.inl (hw_ge1_of_ney _ h1L hL)
                    rcases h1_one with h | h
                    · have h1r : (1 : ℝ) ≤ (wN (G_p.toPlaneTri.oppLeft e) : ℝ) := by exact_mod_cast h
                      linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppRight e))]
                    · have h1r : (1 : ℝ) ≤ (wN (G_p.toPlaneTri.oppRight e) : ℝ) := by exact_mod_cast h
                      linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppLeft e))]
            by_cases hvc : G_p.T.vert d = c
            · rw [hvc]; exact hcheck_c hvc rfl
            by_cases hhc : G_p.T.head d = c
            · have htw := hcheck_c (e := G_p.T.twin d) (x := G_p.T.vert d) hhc (by unfold DartTri.head; rw [G_p.T.twin_invol])
              have ho1 : G_p.toPlaneTri.oppLeft (G_p.T.twin d) = G_p.toPlaneTri.oppRight d := rfl
              have ho2 : G_p.toPlaneTri.oppRight (G_p.T.twin d) = G_p.toPlaneTri.oppLeft d := by
                unfold PlaneTri.oppRight PlaneTri.oppLeft; rw [G_p.T.twin_invol]
              rw [ho1, ho2] at htw; rw [hhc]; linarith
            by_cases hvq : G_p.T.vert d = q
            · rw [hvq]; exact hcheck_q hvq rfl
            by_cases hhq : G_p.T.head d = q
            · have htw := hcheck_q (e := G_p.T.twin d) (x := G_p.T.vert d) hhq (by unfold DartTri.head; rw [G_p.T.twin_invol])
              have ho1 : G_p.toPlaneTri.oppLeft (G_p.T.twin d) = G_p.toPlaneTri.oppRight d := rfl
              have ho2 : G_p.toPlaneTri.oppRight (G_p.T.twin d) = G_p.toPlaneTri.oppLeft d := by
                unfold PlaneTri.oppRight PlaneTri.oppLeft; rw [G_p.T.twin_invol]
              rw [ho1, ho2] at htw; rw [hhq]; linarith
            have hle_v : wN (G_p.T.vert d) ≤ 2 := by dsimp only [wN]; simp [hvc, hvq]; split_ifs <;> omega
            have hle_h : wN (G_p.T.head d) ≤ 2 := by dsimp only [wN]; simp [hhc, hhq]; split_ifs <;> omega
            have hmem2 : ∀ z : V, wN z = 2 → z = p ∨ z = x1 ∨ z = u2 ∨ z = u3 := fun z hz => by
              dsimp only [wN] at hz
              by_cases h1 : z = c; · rw [if_pos h1] at hz; omega
              by_cases h2 : z = q; · rw [if_neg h1, if_pos h2] at hz; omega
              rw [if_neg h1, if_neg h2] at hz
              split_ifs at hz with h3; · exact h3
              · omega
            have hv2m := hmem2 (G_p.T.vert d) (by omega)
            have hh2m := hmem2 (G_p.T.head d) (by omega)
            have hc_opp_of_adj : ∀ {i j : Fin 8}, G_p.T.head (f i) = G_p.T.vert d → G_p.T.head (f j) = G_p.T.head d →
                (j = i + 1 ∨ i = j + 1) → G_p.toPlaneTri.oppLeft d = c ∨ G_p.toPlaneTri.oppRight d = c := by
              intro i j hi hj hadj_ij
              rcases hadj_ij with rfl | rfl
              · have hnf_eq : G_p.T.nextF (f (i + 1)) = G_p.T.twin d :=
                  G_p.no_parallel _ _ ((G_p.T.vert_nextF _).trans hj)
                    (by
                      have h1 : G_p.T.head (G_p.T.nextF (f (i + 1))) = G_p.toPlaneTri.oppLeft (f (i + 1)) := by
                        unfold DartTri.head PlaneTri.oppLeft; rw [← G_p.T.vert_nextF]; rfl
                      rw [h1, (hf_opp (i + 1)).1, show i + 1 - 1 = i by fin_cases i <;> decide]
                      change G_p.T.head (f i) = G_p.T.vert (G_p.T.twin (G_p.T.twin d))
                      rw [G_p.T.twin_invol]; exact hi)
                refine Or.inr ?_
                unfold PlaneTri.oppRight; rw [← hnf_eq, G_p.T.prevF_nextF]; exact hfv (i + 1)
              · have hnf_eq : G_p.T.nextF (f (j + 1)) = d :=
                  G_p.no_parallel _ _ ((G_p.T.vert_nextF _).trans hi)
                    (by
                      have h1 : G_p.T.head (G_p.T.nextF (f (j + 1))) = G_p.toPlaneTri.oppLeft (f (j + 1)) := by
                        unfold DartTri.head PlaneTri.oppLeft; rw [← G_p.T.vert_nextF]; rfl
                      rw [h1, (hf_opp (j + 1)).1, show j + 1 - 1 = j by fin_cases j <;> decide]
                      exact hj)
                refine Or.inl ?_
                unfold PlaneTri.oppLeft; rw [← hnf_eq, G_p.T.prevF_nextF]; exact hfv (j + 1)
            have hclose_c : (G_p.toPlaneTri.oppLeft d = c ∨ G_p.toPlaneTri.oppRight d = c) →
                (wN (G_p.T.vert d) : ℝ) + (wN (G_p.T.head d) : ℝ) -
                  (wN (G_p.toPlaneTri.oppLeft d) : ℝ) - (wN (G_p.toPlaneTri.oppRight d) : ℝ) ≤ 3 := fun hc_o => by
              rcases hc_o with ho | ho <;> rw [ho, hwN_c] <;> push_cast
              · have hvR : (wN (G_p.T.vert d) : ℝ) ≤ 2 := by exact_mod_cast hle_v
                have hhR : (wN (G_p.T.head d) : ℝ) ≤ 2 := by exact_mod_cast hle_h
                linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppRight d))]
              · have hvR : (wN (G_p.T.vert d) : ℝ) ≤ 2 := by exact_mod_cast hle_v
                have hhR : (wN (G_p.T.head d) : ℝ) ≤ 2 := by exact_mod_cast hle_h
                linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.toPlaneTri.oppLeft d))]
            rcases hring with ⟨hx1',_,hu2',hu3',_,_,_⟩ | ⟨hx1',_,hu2',hu3',_,_,_⟩
            · rcases hv2m with hv'|hv'|hv'|hv' <;> rcases hh2m with hh'|hh'|hh'|hh'
              · exact (G_p.no_loop d (hv'.trans hh'.symm)).elim
              · exact hclose_c (hc_opp_of_adj (hip.trans hv'.symm) (hx1'.symm.trans hh'.symm) (Or.inr (by fin_cases ip <;> decide)))
              · exact (hno_pu u2 (by simp) ⟨d, hv', hh'⟩).elim
              · exact (hno_pu u3 (by simp) ⟨d, hv', hh'⟩).elim
              · exact hclose_c (hc_opp_of_adj (hx1'.symm.trans hv'.symm) (hip.trans hh'.symm) (Or.inl (by fin_cases ip <;> decide)))
              · exact (G_p.no_loop d (hv'.trans hh'.symm)).elim
              · exact (hno_x1u u2 (by simp) ⟨d, hv', hh'⟩).elim
              · exact (hno_x1u u3 (by simp) ⟨d, hv', hh'⟩).elim
              · exact (hno_pu u2 (by simp) (G_p.toPlaneTri.adj_symm ⟨d, hv', hh'⟩)).elim
              · exact (hno_x1u u2 (by simp) (G_p.toPlaneTri.adj_symm ⟨d, hv', hh'⟩)).elim
              · exact (G_p.no_loop d (hv'.trans hh'.symm)).elim
              · exact hclose_c (hc_opp_of_adj (hu2'.symm.trans hv'.symm) (hu3'.symm.trans hh'.symm) (Or.inl (by fin_cases ip <;> decide)))
              · exact (hno_pu u3 (by simp) (G_p.toPlaneTri.adj_symm ⟨d, hv', hh'⟩)).elim
              · exact (hno_x1u u3 (by simp) (G_p.toPlaneTri.adj_symm ⟨d, hv', hh'⟩)).elim
              · exact hclose_c (hc_opp_of_adj (hu3'.symm.trans hv'.symm) (hu2'.symm.trans hh'.symm) (Or.inr (by fin_cases ip <;> decide)))
              · exact (G_p.no_loop d (hv'.trans hh'.symm)).elim
            · rcases hv2m with hv'|hv'|hv'|hv' <;> rcases hh2m with hh'|hh'|hh'|hh'
              · exact (G_p.no_loop d (hv'.trans hh'.symm)).elim
              · exact hclose_c (hc_opp_of_adj (hip.trans hv'.symm) (hx1'.symm.trans hh'.symm) (Or.inl (by fin_cases ip <;> decide)))
              · exact (hno_pu u2 (by simp) ⟨d, hv', hh'⟩).elim
              · exact (hno_pu u3 (by simp) ⟨d, hv', hh'⟩).elim
              · exact hclose_c (hc_opp_of_adj (hx1'.symm.trans hv'.symm) (hip.trans hh'.symm) (Or.inr (by fin_cases ip <;> decide)))
              · exact (G_p.no_loop d (hv'.trans hh'.symm)).elim
              · exact (hno_x1u u2 (by simp) ⟨d, hv', hh'⟩).elim
              · exact (hno_x1u u3 (by simp) ⟨d, hv', hh'⟩).elim
              · exact (hno_pu u2 (by simp) (G_p.toPlaneTri.adj_symm ⟨d, hv', hh'⟩)).elim
              · exact (hno_x1u u2 (by simp) (G_p.toPlaneTri.adj_symm ⟨d, hv', hh'⟩)).elim
              · exact (G_p.no_loop d (hv'.trans hh'.symm)).elim
              · exact hclose_c (hc_opp_of_adj (hu2'.symm.trans hv'.symm) (hu3'.symm.trans hh'.symm) (Or.inr (by fin_cases ip <;> decide)))
              · exact (hno_pu u3 (by simp) (G_p.toPlaneTri.adj_symm ⟨d, hv', hh'⟩)).elim
              · exact (hno_x1u u3 (by simp) (G_p.toPlaneTri.adj_symm ⟨d, hv', hh'⟩)).elim
              · exact hclose_c (hc_opp_of_adj (hu3'.symm.trans hv'.symm) (hu2'.symm.trans hh'.symm) (Or.inl (by fin_cases ip <;> decide)))
              · exact (G_p.no_loop d (hv'.trans hh'.symm)).elim)
        (fun v hv => by
          by_cases hvc : v = c
          · subst v
            obtain ⟨dv, hdv, hwp, hwn, _, _⟩ := G_p.wall_three_sectors c hv
            obtain ⟨iw, hiw⟩ := (hf_iff (G_p.wPrev c)).mp ⟨dv, hdv, hwp⟩
            have hd_eq : dv = f iw := G_p.no_parallel dv (f iw) (hdv.trans (hfv iw).symm) (hwp.trans hiw.symm)
            have hwn_eq : G_p.wNext c = G_p.T.head (f (iw - 3)) := by
              rw [← hwn, hd_eq]; congr 2
              have h1 : G_p.T.rotV (f iw) = f (iw - 1) := by
                have hstep : G_p.T.rotVInv (f (iw - 1)) = f iw := by rw [hf_rot]; simp
                have := congrArg G_p.T.rotV hstep
                rw [G_p.T.rotV_rotVInv] at this; exact this.symm
              have h2 : G_p.T.rotV (f (iw - 1)) = f (iw - 2) := by
                have hstep : G_p.T.rotVInv (f (iw - 2)) = f (iw - 1) := by rw [hf_rot]; congr 1; abel
                have := congrArg G_p.T.rotV hstep
                rw [G_p.T.rotV_rotVInv] at this; exact this.symm
              have h3 : G_p.T.rotV (f (iw - 2)) = f (iw - 3) := by
                have hstep : G_p.T.rotVInv (f (iw - 3)) = f (iw - 2) := by rw [hf_rot]; congr 1; abel
                have := congrArg G_p.T.rotV hstep
                rw [G_p.T.rotV_rotVInv] at this; exact this.symm
              simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; rw [h1, h2, h3]
            have hdrop : 2 ≤ wN (G_p.wPrev c) + wN (G_p.wNext c) := by
              rw [← hiw, hwn_eq]
              rw [hT iw, hT (iw - 3)]
              have e : iw - 3 - ip = (iw - ip) - 3 := by abel
              rw [e]; exact hwall _
            rw [hwN_c]; push_cast
            have h1 : (wN (G_p.wNext c) : ℝ) ≤ 4 := by exact_mod_cast hwN_le4 _
            have h2 : (wN (G_p.wPrev c) : ℝ) ≤ 4 := by exact_mod_cast hwN_le4 _
            have hsum2 : (2 : ℝ) ≤ (wN (G_p.wPrev c) : ℝ) + (wN (G_p.wNext c) : ℝ) := by exact_mod_cast hdrop
            rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
          · have hv3 : (wN v : ℝ) ≤ 3 := by exact_mod_cast hwN_le3_of_ne_c v hvc
            have h1 : max (0 : ℝ) ((wN v : ℝ) - (wN (G_p.wNext v) : ℝ)) ≤ 3 :=
              max_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.wNext v))])
            have h2 : max (0 : ℝ) ((wN v : ℝ) - (wN (G_p.wPrev v) : ℝ)) ≤ 3 :=
              max_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (wN (G_p.wPrev v))])
            linarith)
      have hsig10 : G_p.toPlaneTri.sigma (fun v => (wN v : ℝ)) = 10 := by
        let T7 : Finset V := {c, p, q, x1, x2, y, v2'}
        rw [G_p.toPlaneTri.sigma_eq_sum_of_supp_sub _ (Finset.subset_union_left (s₁ := G_p.suppV) (s₂ := T7))]
        rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := G_p.suppV) (s₂ := T7))]
        · dsimp only [T7]
          rw [Finset.sum_insert (by simp [hcp, hcq, h_c_ne.1, h_c_ne.2.1, h_c_ne.2.2.1, h_c_ne.2.2.2]),
            Finset.sum_insert (by simp [hpq, h_p_ne.1, h_p_ne.2.1, h_p_ne.2.2.1, h_p_ne.2.2.2]),
            Finset.sum_insert (by simp [h_q_ne.1, h_q_ne.2.1, h_q_ne.2.2.1, h_q_ne.2.2.2]),
            Finset.sum_insert (by simp [hx1_ne_x2, hx1_ne_y, hx1_ne_v2]),
            Finset.sum_insert (by simp [hy_ne_x2.symm, hx2_ne_v2]),
            Finset.sum_insert (by simp [hy_ne_v2]),
            Finset.sum_singleton]
          rw [hwN_c, hwN_p, hwN_q, hwN_x1, hwN_x2, hwN_y, hwN_v2']
          unfold PlaneTri.defc; rw [hc8, hdp7, hdq7, hdx1, hdx2, hdy, hdv2']; norm_num
        · intro v _ hv
          have hv6 : G_p.deg v = 6 := by
            by_contra hne; exact hv (by dsimp only [T7]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hall_exc v hne)
          unfold PlaneTri.defc; rw [hv6]; norm_num
      linarith
    -- Instantiate `hfin_A2` from `hraised_one` and `hnot_both_raised`!
    have hsum_neg4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
    have hmk_y : ∀ x1 : V, (x1 = G_p.toPlaneTri.oppLeft dpq ∨ x1 = G_p.toPlaneTri.oppRight dpq) →
        ∃ y : V, ({x1, y} : Finset V) = {G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} ∧
          y ≠ x1 ∧ G_p.deg y = 5 := fun x1 hx1 => by
      have hne_pq : G_p.toPlaneTri.oppLeft dpq ≠ G_p.toPlaneTri.oppRight dpq :=
        G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 dpq
      rcases hx1 with rfl | rfl
      · exact ⟨G_p.toPlaneTri.oppRight dpq, rfl, hne_pq.symm,
          by have := hno4_G (G_p.toPlaneTri.oppRight dpq); have := hdeg4 (G_p.toPlaneTri.oppRight dpq); have := hd_full.2.2.2; omega⟩
      · exact ⟨G_p.toPlaneTri.oppLeft dpq, Finset.pair_comm _ _, hne_pq,
          by have := hno4_G (G_p.toPlaneTri.oppLeft dpq); have := hdeg4 (G_p.toPlaneTri.oppLeft dpq); have := hd_full.2.2.1; omega⟩
    have hfinish_dir : ∀ (x1 x2 u2 u3 u4 v2' u6 : V),
        (x1 = G_p.T.head (f (ip - 1)) ∧ x2 = G_p.T.head (f (ip + 1)) ∧ u2 = G_p.T.head (f (ip + 2)) ∧
         u3 = G_p.T.head (f (ip + 3)) ∧ u4 = G_p.T.head (f (ip + 4)) ∧ v2' = G_p.T.head (f (ip + 5)) ∧
         u6 = G_p.T.head (f (ip + 6)) ∨
         x1 = G_p.T.head (f (ip + 1)) ∧ x2 = G_p.T.head (f (ip - 1)) ∧ u2 = G_p.T.head (f (ip - 2)) ∧
         u3 = G_p.T.head (f (ip - 3)) ∧ u4 = G_p.T.head (f (ip - 4)) ∧ v2' = G_p.T.head (f (ip - 5)) ∧
         u6 = G_p.T.head (f (ip - 6))) →
        (x1 = G_p.toPlaneTri.oppLeft dpq ∨ x1 = G_p.toPlaneTri.oppRight dpq) →
        ¬ (x2 = G_p.toPlaneTri.oppLeft dpq ∨ x2 = G_p.toPlaneTri.oppRight dpq) →
        G_p.deg x1 = 5 → G_p.deg x2 = 5 → False := by
      intro x1 x2 u2 u3 u4 v2' u6 hring hx1_r hx2_nr hdx1 hdx2
      obtain ⟨y, hxy_eq, hyx1, hdy⟩ := hmk_y x1 hx1_r
      have hdx2' : G'.deg x2 = 5 := by
        have := hdeg'_eq x2; rw [hdpq_v, hdpq_h] at this
        have hnp : x2 ≠ p := fun h => by rw [h, hdp7] at hdx2; omega
        have hnq : x2 ≠ q := fun h => by rw [h, hdq7] at hdx2; omega
        simp only [hnp, hnq, or_self, ↓reduceIte, sub_zero, hx2_nr, add_zero] at this; omega
      have hdeg_v2' : G_p.deg v2' = 5 := by
        have hv1_or_v2 : ∀ (w1 w2 : V), w1 = v₁ ∨ w1 = v₂ → (w1 = x2) →
            (w1 = G_p.T.head (f (ip + 1)) ∧ w2 = G_p.T.head (f (ip + 5)) ∨
             w1 = G_p.T.head (f (ip - 1)) ∧ w2 = G_p.T.head (f (ip - 5))) → w2 = v₁ ∨ w2 = v₂ := by
          intro w1 w2 hw1 _ hpair
          rcases hw1 with hw1_eq | hw1_eq
          · right; rw [← hiv2, hgap4]; rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [h2']; congr 2; have : iv1 = ip + 1 := hf_inj (hiv1.trans (hw1_eq.symm.trans h1'))
              rw [this]; fin_cases ip <;> decide
            · rw [h2']; congr 2; have : iv1 = ip - 1 := hf_inj (hiv1.trans (hw1_eq.symm.trans h1'))
              rw [this]; fin_cases ip <;> decide
          · left; rw [← hiv1]; rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [h2']; congr 2; have h2i : iv2 = ip + 1 := hf_inj (hiv2.trans (hw1_eq.symm.trans h1'))
              rw [hgap4] at h2i; fin_cases ip <;> fin_cases iv1 <;> first | decide | (exfalso; exact absurd h2i (by decide))
            · rw [h2']; congr 2; have h2i : iv2 = ip - 1 := hf_inj (hiv2.trans (hw1_eq.symm.trans h1'))
              rw [hgap4] at h2i; fin_cases ip <;> fin_cases iv1 <;> first | decide | (exfalso; exact absurd h2i (by decide))
        have hx2_v : x2 = v₁ ∨ x2 = v₂ := by
          rcases (hO_iff x2).mp (by omega) with h | h | h
          · rw [h, hc8] at hdx2; omega
          · exact Or.inl h
          · exact Or.inr h
        have hv2'_v : v2' = v₁ ∨ v2' = v₂ := by
          rcases hring with ⟨_,hx2',_,_,_,hv2'',_⟩|⟨_,hx2',_,_,_,hv2'',_⟩
          · exact hv1_or_v2 x2 v2' hx2_v rfl (Or.inl ⟨hx2', hv2''⟩)
          · exact hv1_or_v2 x2 v2' hx2_v rfl (Or.inr ⟨hx2', hv2''⟩)
        have hdv2'_G' : G'.deg v2' = 5 := by rcases hv2'_v with h | h <;> rw [h] <;> assumption
        have hv2'_nr : ¬ (v2' = G_p.toPlaneTri.oppLeft dpq ∨ v2' = G_p.toPlaneTri.oppRight dpq) := fun hvr => by
          have hm : v2' ∈ ({x1, y} : Finset V) := by rw [hxy_eq]; simpa only [Finset.mem_insert, Finset.mem_singleton] using hvr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · rcases hring with ⟨h1',_,_,_,_,h5',_⟩|⟨h1',_,_,_,_,h5',_⟩ <;> exact absurd (hf_inj (h5'.symm.trans (h.trans h1'))) (by fin_cases ip <;> decide)
          · have hpy : G_p.toPlaneTri.adj p y := by
              have : y ∈ ({G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} : Finset V) := by rw [← hxy_eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dpq
              · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppRight dpq
            have hcv2 : G_p.toPlaneTri.adj c v2' := by
              rcases hring with ⟨_,_,_,_,_,rfl,_⟩|⟨_,_,_,_,_,rfl,_⟩ <;> exact ⟨f _, hfv _, rfl⟩
            have hbf3 := G_p.three_cycle_facial c p v2' hcp_a (h ▸ hpy) (G_p.toPlaneTri.adj_symm hcv2)
            have hia_opp : v2' = G_p.T.head (f (ip - 1)) ∨ v2' = G_p.T.head (f (ip + 1)) := by
              rw [← hoLp, ← hoRp]
              rcases hbf3 with ⟨d', h1', h2', h3'⟩ | ⟨d', h1', h2', h3'⟩
              · exact Or.inl (by rw [G_p.no_parallel dcp d' (hdcp_v.trans h1'.symm) (hdcp_h.trans h2'.symm)]; exact h3'.symm)
              · have htw_eq : dcp = G_p.T.twin d' := G_p.no_parallel dcp (G_p.T.twin d')
                  (hdcp_v.trans h2'.symm) (hdcp_h.trans (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact h1'.symm))
                exact Or.inr (by rw [htw_eq]; unfold PlaneTri.oppRight; rw [G_p.T.twin_invol]; exact h3'.symm)
            rcases hring with ⟨_,_,_,_,_,h5',_⟩|⟨_,_,_,_,_,h5',_⟩ <;> rcases hia_opp with h'|h' <;>
              exact absurd (hf_inj (h5'.symm.trans h')) (by fin_cases ip <;> decide)
        have := hdeg'_eq v2'; rw [hdpq_v, hdpq_h] at this
        have hnp : v2' ≠ p := fun h => by
          rw [h] at hdv2'_G'; have hp' := hdeg'_eq p; rw [hdpq_v, hdpq_h] at hp'
          have hnL : p ≠ G_p.toPlaneTri.oppLeft dpq := fun e => by rw [← e, hdp7] at hd_full; omega
          have hnR : p ≠ G_p.toPlaneTri.oppRight dpq := fun e => by rw [← e, hdp7] at hd_full; omega
          simp only [true_or, ↓reduceIte, hnL, hnR, or_self, add_zero, hdp7] at hp'; omega
        have hnq : v2' ≠ q := fun h => by
          rw [h] at hdv2'_G'; have hq' := hdeg'_eq q; rw [hdpq_v, hdpq_h] at hq'
          have hnL : q ≠ G_p.toPlaneTri.oppLeft dpq := fun e => by rw [← e, hdq7] at hd_full; omega
          have hnR : q ≠ G_p.toPlaneTri.oppRight dpq := fun e => by rw [← e, hdq7] at hd_full; omega
          simp only [or_true, ↓reduceIte, hnL, hnR, or_self, add_zero, hdq7] at hq'; omega
        simp only [hnp, hnq, or_self, ↓reduceIte, sub_zero, hv2'_nr, add_zero] at this; omega
      have hdistinct4 : ([x1, x2, y, v2'] : List V).Nodup := by
        have hx1_x2 : x1 ≠ x2 := fun h => by
          rcases hring with ⟨h1',h2',_,_,_,_,_⟩|⟨h1',h2',_,_,_,_,_⟩ <;>
            exact absurd (hf_inj (h1'.symm.trans (h.trans h2'))) (by fin_cases ip <;> decide)
        have hx1_v2 : x1 ≠ v2' := fun h => by
          rcases hring with ⟨h1',_,_,_,_,h5',_⟩|⟨h1',_,_,_,_,h5',_⟩ <;>
            exact absurd (hf_inj (h1'.symm.trans (h.trans h5'))) (by fin_cases ip <;> decide)
        have hx2_v2 : x2 ≠ v2' := fun h => by
          rcases hring with ⟨_,h2',_,_,_,h5',_⟩|⟨_,h2',_,_,_,h5',_⟩ <;>
            exact absurd (hf_inj (h2'.symm.trans (h.trans h5'))) (by fin_cases ip <;> decide)
        have hy_x2 : y ≠ x2 := fun h => hx2_nr (by
          have : y ∈ ({G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} : Finset V) := by rw [← hxy_eq]; simp
          rw [h] at this; simpa only [Finset.mem_insert, Finset.mem_singleton] using this)
        have hy_v2 : y ≠ v2' := fun h => by
          have hpy : G_p.toPlaneTri.adj p y := by
            have : y ∈ ({G_p.toPlaneTri.oppLeft dpq, G_p.toPlaneTri.oppRight dpq} : Finset V) := by rw [← hxy_eq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dpq
            · exact hdpq_v ▸ G_p.toPlaneTri.adj_vert_oppRight dpq
          subst h
          have hcy : G_p.toPlaneTri.adj c y := by
            rcases hring with ⟨_,_,_,_,_,rfl,_⟩|⟨_,_,_,_,_,rfl,_⟩ <;> exact (hf_iff _).mpr ⟨_, rfl⟩
          have hbf3 := G_p.three_cycle_facial c p y hcp_a hpy (G_p.toPlaneTri.adj_symm hcy)
          have hia_opp : y = G_p.T.head (f (ip - 1)) ∨ y = G_p.T.head (f (ip + 1)) := by
            rw [← hoLp, ← hoRp]
            rcases hbf3 with ⟨d', h1', h2', h3'⟩ | ⟨d', h1', h2', h3'⟩
            · exact Or.inl (by rw [G_p.no_parallel dcp d' (hdcp_v.trans h1'.symm) (hdcp_h.trans h2'.symm)]; exact h3'.symm)
            · have htw_eq : dcp = G_p.T.twin d' := G_p.no_parallel dcp (G_p.T.twin d')
                (hdcp_v.trans h2'.symm) (hdcp_h.trans (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact h1'.symm))
              exact Or.inr (by rw [htw_eq]; unfold PlaneTri.oppRight; rw [G_p.T.twin_invol]; exact h3'.symm)
          rcases hring with ⟨_,_,_,_,_,h5',_⟩|⟨_,_,_,_,_,h5',_⟩ <;> rcases hia_opp with h'|h' <;>
            exact absurd (hf_inj (h5'.symm.trans h')) (by fin_cases ip <;> decide)
        simp [hx1_x2, hyx1.symm, hx1_v2, hy_x2.symm, hx2_v2, hy_v2]
      have hall_exc : ∀ v : V, G_p.deg v ≠ 6 → v = c ∨ v = p ∨ v = q ∨ v = x1 ∨ v = x2 ∨ v = y ∨ v = v2' := by
        intro v hv; by_contra hnot; push Not at hnot
        by_cases hgt : 6 < G_p.deg v
        · have hvP : v ∈ G_p.posVerts := G_p.mem_posVerts_iff.mpr hgt
          rw [hPpq] at hvP; simp only [Finset.mem_insert, Finset.mem_singleton] at hvP
          rcases hvP with rfl | rfl | rfl; exact hnot.1 rfl; exact hnot.2.1 rfl; exact hnot.2.2.1 rfl
        · have hlt : G_p.deg v < 6 := by omega
          have hmem_s : ∀ z : V, G_p.deg z = 5 → z ∈ G_p.suppV := fun z hz => by
            by_contra h; exact (by rw [G_p.deg_eq_six_of_notMem z h] at hz; omega)
          have hsub5 : ({x1, x2, y, v2', v} : Finset V) ⊆ G_p.suppV := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact hmem_s _ hdx1
            · exact hmem_s _ hdx2
            · exact hmem_s _ hdy
            · exact hmem_s _ hdeg_v2'
            · by_contra h; exact hv (G_p.deg_eq_six_of_notMem z h)
          have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.negExc) hsub5
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hdistinct4
          rw [Finset.sum_insert (by simp [hdistinct4.1, Ne.symm hnot.2.2.2.1]),
            Finset.sum_insert (by simp [hdistinct4.2.1, Ne.symm hnot.2.2.2.2.1]),
            Finset.sum_insert (by simp [hdistinct4.2.2.1, Ne.symm hnot.2.2.2.2.2.1]),
            Finset.sum_insert (by simp [Ne.symm hnot.2.2.2.2.2.2]),
            Finset.sum_singleton] at hs
          change _ ≤ G_p.toPlaneTri.totalN at hs; rw [hsum_neg4] at hs; unfold PlaneTri.negExc at hs; omega
      exact hfin_A2 x1 x2 u2 u3 u4 v2' u6 y hring hxy_eq hdx1 hdx2 hdy hdeg_v2' hall_exc
    rcases hraised_one with hl | hr
    · exact hfinish_dir _ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (hoLp ▸ hl) (fun hr' => hnot_both_raised ⟨hl, hoRp.symm ▸ hr'⟩)
        (hoLp ▸ hdeg_oL) (hoRp ▸ hdeg_oR)
    · exact hfinish_dir _ _ _ _ _ _ _ (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (hoRp ▸ hr) (fun hl' => hnot_both_raised ⟨hoLp.symm ▸ hl', hr⟩)
        (hoRp ▸ hdeg_oR) (hoLp ▸ hdeg_oL)
  -- Dispatch the 2-edge triangle-free connected possibilities on `{c, a, b}`!
  by_cases hca : G_p.toPlaneTri.adj c a <;> by_cases hcb : G_p.toPlaneTri.adj c b <;>
    by_cases hab_a : G_p.toPlaneTri.adj a b
  · exact hno_tri c a b hcP haP hbP hca hab_a (G_p.toPlaneTri.adj_symm hcb)
  · exact hkill_A1 hca hcb hab_a
  · exact hkill_A2 a b hca_ne hcb_ne hab hda7 hdb7 hPeq hca hab_a hcb
  · have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ {s(c, a)} := fun e' he' => by
      rcases (mem_inducedEdges_iff _ _).mp he' with ⟨x, hx, y, hy, hxy, ha, rfl⟩
      rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact (hcb ha).elim | exact (hcb (G_p.toPlaneTri.adj_symm ha)).elim
        | exact (hab_a ha).elim | exact (hab_a (G_p.toPlaneTri.adj_symm ha)).elim
        | simp [Sym2.eq_swap]
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  · exact hkill_A2 b a hcb_ne hca_ne hab.symm hdb7 hda7 (by rw [hPeq]; ext x; simp; tauto)
      hcb (G_p.toPlaneTri.adj_symm hab_a) hca
  · have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ {s(c, b)} := fun e' he' => by
      rcases (mem_inducedEdges_iff _ _).mp he' with ⟨x, hx, y, hy, hxy, ha, rfl⟩
      rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact (hca ha).elim | exact (hca (G_p.toPlaneTri.adj_symm ha)).elim
        | exact (hab_a ha).elim | exact (hab_a (G_p.toPlaneTri.adj_symm ha)).elim
        | simp [Sym2.eq_swap]
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  · have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ {s(a, b)} := fun e' he' => by
      rcases (mem_inducedEdges_iff _ _).mp he' with ⟨x, hx, y, hy, hxy, ha, rfl⟩
      rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact (hca ha).elim | exact (hca (G_p.toPlaneTri.adj_symm ha)).elim
        | exact (hcb ha).elim | exact (hcb (G_p.toPlaneTri.adj_symm ha)).elim
        | simp [Sym2.eq_swap]
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  · have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ ∅ := fun e' he' => by
      rcases (mem_inducedEdges_iff _ _).mp he' with ⟨x, hx, y, hy, hxy, ha, rfl⟩
      rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact (hca ha).elim | exact (hca (G_p.toPlaneTri.adj_symm ha)).elim
        | exact (hcb ha).elim | exact (hcb (G_p.toPlaneTri.adj_symm ha)).elim
        | exact (hab_a ha).elim | exact (hab_a (G_p.toPlaneTri.adj_symm ha)).elim
    have := Finset.card_le_card hsub; rw [Finset.card_empty] at this; omega

end ExcessLarge4Deg8

end Conjectures.ArxivProblems.TriangularMinusOneAux
