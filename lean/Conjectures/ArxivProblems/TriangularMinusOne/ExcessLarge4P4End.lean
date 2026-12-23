import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P4EndK2

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.3f (`ExcessLarge4P4End`):
- `p4_kill_end_crit`: rules out an end critical edge `a-b` on an induced `P_4` (`a - b - c - d`)
  with `totalP = 4` (all positive vertices `deg 7`).
- `no_P4_P4`: rules out induced `P_4` (`a - b - c - d`) on `totalP = 4`.

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7.3.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge4P4End

variable {D V : Type*}

/-! ### Part 2: `p4_kill_end_crit` and `no_P4_P4` -/

private lemma bf_213 (G : PlaneTri D V) {u v w : V} (h : G.boundsFace u v w) : G.boundsFace v u w := boundsFace_symm G h
private lemma bf_231 (G : PlaneTri D V) {u v w : V} (h : G.boundsFace u v w) : G.boundsFace v w u := boundsFace_rot G h
private lemma bf_312 (G : PlaneTri D V) {u v w : V} (h : G.boundsFace u v w) : G.boundsFace w u v := boundsFace_rot2 G h
private lemma bf_132 (G : PlaneTri D V) {u v w : V} (h : G.boundsFace u v w) : G.boundsFace u w v := boundsFace_symm G (boundsFace_rot2 G h)
private lemma bf_321 (G : PlaneTri D V) {u v w : V} (h : G.boundsFace u v w) : G.boundsFace w v u := boundsFace_symm G (boundsFace_rot G h)

set_option maxHeartbeats 1200000 in
/-- Step 3 of `no_P4_P4`: if an end edge `a-b` of an induced `P_4` (`a - b - c - d`) on
`totalP = 4` is critical, contradiction. -/
private lemma p4_kill_end_crit (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (hnod : ([a, b, c, d] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c) (hcd : G_p.toPlaneTri.adj c d)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d)
    (hno_bd : ¬ G_p.toPlaneTri.adj b d)
    (hc_ab : G_p.isCriticalEdge a b) : False := by
  have hdeg4 : ∀ x : V, 4 ≤ G_p.deg x := G_p.deg_ge_four
  have hN4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
  have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
  have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
  have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
  have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
  have h_cd : c ≠ d := hn.2.2.1
  have hpos_only : ∀ x : V, 6 < G_p.deg x → x = a ∨ x = b ∨ x = c ∨ x = d := fun x hx => by
    by_contra hno; push Not at hno
    have hsub : ({x, a, b, c, d} : Finset V) ⊆ G_p.suppV := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h | h <;> rw [h] <;> exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
    have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.posExc) hsub
    rw [Finset.sum_insert (by simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]),
        Finset.sum_insert (by simp [h_ab, h_ac, h_ad]),
        Finset.sum_insert (by simp [h_bc, h_bd]),
        Finset.sum_pair h_cd] at hs
    change _ ≤ G_p.toPlaneTri.totalP at hs; rw [hP4] at hs; unfold PlaneTri.posExc at hs; omega
  have hdeg6_of_ge6_not_abcd : ∀ x : V, 6 ≤ G_p.deg x →
      x ≠ a → x ≠ b → x ≠ c → x ≠ d → G_p.deg x = 6 := fun x hge ha hb hc hd => by
    by_contra hne; rcases hpos_only x (by omega) with rfl | rfl | rfl | rfl <;> contradiction
  obtain ⟨dab, hab_v, hab_h, hpa, hpb, hLa, hRa⟩ := crit_dart G_p hc_ab
  set oL := G_p.toPlaneTri.oppLeft dab
  set oR := G_p.toPlaneTri.oppRight dab
  have hoLR_ne : oL ≠ oR := G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 dab
  have hoLR_nadj : ¬ G_p.toPlaneTri.adj oL oR :=
    G_p.toSimplePlaneTri.not_adj_oppLeft_oppRight hdeg4 dab
  have hne_abcd_neg : ∀ x : V, G_p.deg x < 6 → x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := fun x hx =>
    ⟨fun h => by rw [h] at hx; omega, fun h => by rw [h] at hx; omega,
     fun h => by rw [h] at hx; omega, fun h => by rw [h] at hx; omega⟩
  have hnoL := hne_abcd_neg oL hLa
  have hnoR := hne_abcd_neg oR hRa
  -- Flip `a-b` -> `G'`.
  obtain ⟨G', hG'_P2, hG'_deg4, hG'_deg, hG'_out, hG'_adj, hG'_nadj, hG'_tw, hG'_v⟩ :=
    flip_one_crit_ext G G_p hG hP4 (d := dab) ⟨hpa, hpb, hLa, hRa⟩
  rw [hab_v, hab_h] at hG'_adj
  have hG'_d_eq : ∀ x : V, (G'.deg x : ℤ) = (G_p.deg x : ℤ) -
      (if x = a ∨ x = b then 1 else 0) + (if x = oL ∨ x = oR then 1 else 0) := fun x => by
    have h1 := hG'_deg x; rw [hab_v, hab_h] at h1; exact h1
  have hG'_c : G'.deg c = 7 := by
    have h1 := hG'_d_eq c
    simp only [h_ac.symm, h_bc.symm, hnoL.2.2.1.symm, hnoR.2.2.1.symm, or_self, ite_false] at h1; omega
  have hG'_d : G'.deg d = 7 := by
    have h1 := hG'_d_eq d
    simp only [h_ad.symm, h_bd.symm, hnoL.2.2.2.symm, hnoR.2.2.2.symm, or_self, ite_false] at h1; omega
  have hG'_deg5 := no_deg4_after_flip G' hG'_P2 hG'_deg4 h_cd hG'_c hG'_d
  have hrot_iter_G' : ∀ (n : ℕ) (e : D), G_p.T.vert e ≠ a → G_p.T.vert e ≠ b →
      G_p.T.vert e ≠ oL → G_p.T.vert e ≠ oR → G'.T.rotVInv^[n] e = G_p.T.rotVInv^[n] e :=
    fun n e h1 h2 h3 h4 => flip_rotVInv_iter_eq G_p G' hG'_out hG'_tw n e
      (by rwa [hab_v]) (by rwa [hab_h]) h3 h4
  have hhead_G' : ∀ e : D, G_p.T.vert e ≠ a → G_p.T.vert e ≠ b → G'.T.head e = G_p.T.head e := fun e h1 h2 => by
    unfold DartTri.head; rw [hG'_tw e, hG'_v (G_p.T.twin e)]
    have ht1 : G_p.T.twin e ≠ dab := fun h => h2 (by
      have := congrArg G_p.T.head h; unfold DartTri.head at this; rw [G_p.T.twin_invol] at this; exact this.trans hab_h)
    have ht2 : G_p.T.twin e ≠ G_p.T.twin dab := fun h => h1 (by
      have := congrArg G_p.T.head h; unfold DartTri.head at this; rw [G_p.T.twin_invol, G_p.T.twin_invol] at this; exact this.trans hab_v)
    simp [ht1, ht2]
  have hvert_G' : ∀ e : D, G_p.T.vert e ≠ a → G_p.T.vert e ≠ b → G'.T.vert e = G_p.T.vert e := fun e h1 h2 => by
    rw [hG'_v e]
    simp [show e ≠ dab from fun h => h1 (h ▸ hab_v), show e ≠ G_p.T.twin dab from fun h => h2 (h ▸ hab_h)]
  -- Case split on whether `c-d` has a negative opposite `U`.
  obtain ⟨dcd, hdcd_v, hdcd_h⟩ := hcd
  have hcd_adj : G_p.toPlaneTri.adj c d := ⟨dcd, hdcd_v, hdcd_h⟩
  set U₁ := G_p.toPlaneTri.oppLeft dcd
  set U₂ := G_p.toPlaneTri.oppRight dcd
  have hU12_ne : U₁ ≠ U₂ := G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 dcd
  have hU12_nadj : ¬ G_p.toPlaneTri.adj U₁ U₂ :=
    G_p.toSimplePlaneTri.not_adj_oppLeft_oppRight hdeg4 dcd
  have hbf_U1 : G_p.toPlaneTri.boundsFace c d U₁ := Or.inl ⟨dcd, hdcd_v, hdcd_h, rfl⟩
  have hbf_U2 : G_p.toPlaneTri.boundsFace c d U₂ := Or.inr ⟨G_p.T.twin dcd, hdcd_h,
    by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hdcd_v, rfl⟩
  have hU_not_ab : ∀ U : V, G_p.toPlaneTri.boundsFace c d U → U ≠ a ∧ U ≠ b := fun U hbf =>
    let ⟨_, hcu, hdu⟩ := boundsFace_adj_pair G_p.toPlaneTri hbf
    ⟨fun h => hno_ac (h ▸ G_p.toPlaneTri.adj_symm hcu),
     fun h => hno_bd (h ▸ G_p.toPlaneTri.adj_symm hdu)⟩
  -- Subcase A: `c-d` has a negative opposite `U` (`deg U < 6`).
  have hkill_neg_opp : ∀ U V' : V, U ≠ V' → G_p.deg U < 6 →
      G_p.toPlaneTri.boundsFace c d U → G_p.toPlaneTri.boundsFace c d V' →
      ¬ G_p.toPlaneTri.adj U V' → False := by
    intro U V' hUV' hU_lt hbfU hbfV' hno_UV'
    have hUn := hne_abcd_neg U hU_lt
    -- If `G'.deg U = 5`, `no_homotopy_7755_tri G'` kills it immediately!
    by_cases hU5' : G'.deg U = 5
    · obtain ⟨v2, hv2c, hv2d, hv2U, hv2_5, honly'⟩ :=
        second_deg5_of_flip G' hG'_P2 hG'_deg5 h_cd hG'_c hG'_d hU5'
      have hbf' : G'.toPlaneTri.boundsFace c d U :=
        transport_boundsFace_flip G_p G' hab_v hab_h hG'_out
          h_ac.symm h_bc.symm h_ad.symm h_bd.symm hUn.1 hUn.2.1 hbfU
      exact no_homotopy_7755_tri G' h_cd hUn.2.2.1.symm hv2c.symm hUn.2.2.2.symm hv2d.symm hv2U.symm
        hG'_c hG'_d hU5' hv2_5 honly' hbf'
    -- Therefore `G'.deg U = 6`, so `U ∈ {oL, oR}` and `G_p.deg U = 5`.
    have hU_in : U = oL ∨ U = oR := by
      have h1 := hG'_d_eq U
      simp only [hUn.1, hUn.2.1, or_self, ite_false] at h1
      have h2 := hG'_deg5 U
      by_contra hno; push Not at hno
      simp only [hno.1, hno.2, or_self, ite_false] at h1; omega
    have hU5 : G_p.deg U = 5 := by
      have h1 := hG'_d_eq U
      simp only [hUn.1, hUn.2.1, or_self, ite_false, hU_in, ite_true] at h1
      have h2 := hG'_deg5 U; omega
    -- Rule out `V' ∈ {oL, oR}` via `lemma_common_neighbors` on `a, c`.
    have hV'_not_oLR : V' ≠ oL ∧ V' ≠ oR := by
      have hkill_both : (U = oL ∧ V' = oR) ∨ (U = oR ∧ V' = oL) → False := fun hboth => by
        obtain ⟨Sac, hSac⟩ := exists_nbr_finset' G_p a
        let S := Sac.filter (G_p.toPlaneTri.adj c)
        have hS_iff : ∀ x : V, x ∈ S ↔ G_p.toPlaneTri.adj a x ∧ G_p.toPlaneTri.adj c x := fun x => by
          simp only [S, Finset.mem_filter, hSac]
        have hsub : ({b, oL, oR} : Finset V) ⊆ S := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [hS_iff]; rcases hx with h | h | h <;> rw [h]
          · exact ⟨hab, G_p.toPlaneTri.adj_symm hbc⟩
          · exact ⟨hab_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dab,
              by rcases hboth with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact (boundsFace_adj_pair G_p.toPlaneTri (h1 ▸ hbfU)).2.1; exact (boundsFace_adj_pair G_p.toPlaneTri (h2 ▸ hbfV')).2.1]⟩
          · exact ⟨hab_v ▸ G_p.toPlaneTri.adj_vert_oppRight dab,
              by rcases hboth with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact (boundsFace_adj_pair G_p.toPlaneTri (h2 ▸ hbfV')).2.1; exact (boundsFace_adj_pair G_p.toPlaneTri (h1 ▸ hbfU)).2.1]⟩
        obtain ⟨hle3, _, h3⟩ := G_p.lemma_common_neighbors h_ac hno_ac S hS_iff
        have hcard3 : S.card = 3 := le_antisymm hle3 (by
          have := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem (by simp [hnoL.2.1.symm, hnoR.2.1.symm]), Finset.card_pair hoLR_ne] at this)
        have hSeq : S = {b, oL, oR} := (Finset.eq_of_subset_of_card_le hsub (by
          rw [hcard3, Finset.card_insert_of_notMem (by simp [hnoL.2.1.symm, hnoR.2.1.symm]), Finset.card_pair hoLR_ne])).symm
        obtain ⟨u', m, v', hS_eq, hmu', hmv', huv', hm4, hm1, hm2, _⟩ := h3 hcard3
        have hm_in : m ∈ ({b, oL, oR} : Finset V) := by rw [← hSeq, hS_eq]; simp
        have hu_in : u' ∈ ({b, oL, oR} : Finset V) := by rw [← hSeq, hS_eq]; simp
        have hv_in : v' ∈ ({b, oL, oR} : Finset V) := by rw [← hSeq, hS_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in hu_in hv_in
        rcases hm_in with rfl | rfl | rfl
        · omega
        · have : u' = oR ∨ v' = oR := by
            rcases hu_in with rfl | rfl | rfl
            · rcases hv_in with rfl | rfl | rfl
              · exact (huv' rfl).elim
              · exact (hmv' rfl).elim
              · exact Or.inr rfl
            · exact (hmu' rfl).elim
            · exact Or.inl rfl
          rcases this with rfl | rfl
          · exact hoLR_nadj (G_p.toPlaneTri.adj_symm hm1)
          · exact hoLR_nadj hm2
        · have : u' = oL ∨ v' = oL := by
            rcases hu_in with rfl | rfl | rfl
            · rcases hv_in with rfl | rfl | rfl
              · exact (huv' rfl).elim
              · exact Or.inr rfl
              · exact (hmv' rfl).elim
            · exact Or.inl rfl
            · exact (hmu' rfl).elim
          rcases this with rfl | rfl
          · exact hoLR_nadj hm1
          · exact hoLR_nadj (G_p.toPlaneTri.adj_symm hm2)
      constructor
      · intro h; rcases hU_in with h1 | h1
        · exact hUV' (h1.trans h.symm)
        · exact hkill_both (Or.inr ⟨h1, h⟩)
      · intro h; rcases hU_in with h1 | h1
        · exact hkill_both (Or.inl ⟨h1, h⟩)
        · exact hUV' (h1.trans h.symm)
    -- Therefore `G_p.deg V' = 6` (if `< 6`, same `no_homotopy_7755_tri` forces `V' ∈ {oL, oR}`).
    have hV'_ge6 : 6 ≤ G_p.deg V' := by
      by_contra hlt; push Not at hlt
      have hV'n := hne_abcd_neg V' hlt
      by_cases hV5' : G'.deg V' = 5
      · obtain ⟨v2, hv2c, hv2d, hv2V, hv2_5, honly'⟩ :=
          second_deg5_of_flip G' hG'_P2 hG'_deg5 h_cd hG'_c hG'_d hV5'
        have hbf' : G'.toPlaneTri.boundsFace c d V' :=
          transport_boundsFace_flip G_p G' hab_v hab_h hG'_out
            h_ac.symm h_bc.symm h_ad.symm h_bd.symm hV'n.1 hV'n.2.1 hbfV'
        exact no_homotopy_7755_tri G' h_cd hV'n.2.2.1.symm hv2c.symm hV'n.2.2.2.symm hv2d.symm hv2V.symm
          hG'_c hG'_d hV5' hv2_5 honly' hbf'
      · have h1 := hG'_d_eq V'
        simp only [hV'n.1, hV'n.2.1, hV'_not_oLR.1, hV'_not_oLR.2, or_self, ite_false] at h1
        have := hG'_deg5 V'; omega
    have hV'_ab := hU_not_ab V' hbfV'
    have hV'_cd : V' ≠ c ∧ V' ≠ d := by
      obtain ⟨_, hcV, hdV⟩ := boundsFace_adj_pair G_p.toPlaneTri hbfV'
      exact ⟨fun h => by subst h; obtain ⟨e, h1, h2⟩ := hcV; exact G_p.no_loop e (h1.trans h2.symm),
             fun h => by subst h; obtain ⟨e, h1, h2⟩ := hdV; exact G_p.no_loop e (h1.trans h2.symm)⟩
    have hV'6 : G_p.deg V' = 6 := hdeg6_of_ge6_not_abcd V' hV'_ge6 hV'_ab.1 hV'_ab.2 hV'_cd.1 hV'_cd.2
    -- Around `U` (`deg 5`), the 5-cycle must be `(a, b, c, d, z)`!
    have hbf_abU : G_p.toPlaneTri.boundsFace a b U := by
      rcases hU_in with h1 | h1
      · exact Or.inl ⟨dab, hab_v, hab_h, h1.symm⟩
      · exact Or.inr ⟨G_p.T.twin dab, hab_h, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hab_v, h1.symm⟩
    obtain ⟨u5, hu5_inj, hu5_0, hu5_1, hu5_bf, hu5_iff, hu5_adj⟩ :=
      link5_unord_of_deg5 G_p hU5 (boundsFace_rot2 G_p.toPlaneTri hbf_abU)
    have hUc := (boundsFace_adj_pair G_p.toPlaneTri hbfU).2.1
    have hUd := (boundsFace_adj_pair G_p.toPlaneTri hbfU).2.2
    obtain ⟨kc, hkc⟩ := (hu5_iff c).mp (G_p.toPlaneTri.adj_symm hUc)
    obtain ⟨kd, hkd⟩ := (hu5_iff d).mp (G_p.toPlaneTri.adj_symm hUd)
    have hkc_ne : kc ≠ 0 ∧ kc ≠ 1 :=
      ⟨fun h => h_ac (hu5_0.symm.trans (h ▸ hkc)), fun h => h_bc (hu5_1.symm.trans (h ▸ hkc))⟩
    have hkd_ne : kd ≠ 0 ∧ kd ≠ 1 :=
      ⟨fun h => h_ad (hu5_0.symm.trans (h ▸ hkd)), fun h => h_bd (hu5_1.symm.trans (h ▸ hkd))⟩
    have hkcd_adj : kd = kc + 1 ∨ kd = kc + 4 :=
      (hu5_adj kc kd).mp (by rw [hkc, hkd]; exact ⟨dcd, hdcd_v, hdcd_h⟩)
    have hkc2 : kc = 2 := by
      have hno_ad' : kd ≠ 4 := fun h => hno_ad (by rw [← hu5_0, ← hkd, h]; exact (hu5_adj 0 4).mpr (Or.inr (by decide)))
      have hno_ac' : kc ≠ 4 := fun h => hno_ac (by rw [← hu5_0, ← hkc, h]; exact (hu5_adj 0 4).mpr (Or.inr (by decide)))
      have hno_bd' : kd ≠ 2 := fun h => hno_bd (by rw [← hu5_1, ← hkd, h]; exact (hu5_adj 1 2).mpr (Or.inl (by decide)))
      exact (by decide : ∀ x y : Fin 5, (x ≠ 0 ∧ x ≠ 1) → (y ≠ 0 ∧ y ≠ 1) →
        (y = x + 1 ∨ y = x + 4) → y ≠ 4 → x ≠ 4 → y ≠ 2 → x = 2) kc kd hkc_ne hkd_ne hkcd_adj hno_ad' hno_ac' hno_bd'
    have hkd3 : kd = 3 := by
      have hno_ad' : kd ≠ 4 := fun h => hno_ad (by rw [← hu5_0, ← hkd, h]; exact (hu5_adj 0 4).mpr (Or.inr (by decide)))
      have hno_bd' : kd ≠ 2 := fun h => hno_bd (by rw [← hu5_1, ← hkd, h]; exact (hu5_adj 1 2).mpr (Or.inl (by decide)))
      subst hkc2
      exact (by decide : ∀ y : Fin 5, (y ≠ 0 ∧ y ≠ 1) →
        (y = 2 + 1 ∨ y = 2 + 4) → y ≠ 4 → y ≠ 2 → y = 3) kd hkd_ne hkcd_adj hno_ad' hno_bd'
    have hu5_2 : u5 2 = c := hkc2 ▸ hkc
    have hu5_3 : u5 3 = d := hkd3 ▸ hkd
    have hbf_bcU : G_p.toPlaneTri.boundsFace b c U := by
      have h' := hu5_bf 1; change G_p.toPlaneTri.boundsFace U (u5 1) (u5 2) at h'
      rw [hu5_1, hu5_2] at h'; exact boundsFace_rot G_p.toPlaneTri h'
    set z := u5 4
    have hz_adj_a : G_p.toPlaneTri.adj a z := by
      rw [← hu5_0]; exact (hu5_adj 0 4).mpr (Or.inr (by decide))
    have hz_adj_d : G_p.toPlaneTri.adj d z := by
      rw [← hu5_3]; exact (hu5_adj 3 4).mpr (Or.inl (by decide))
    have hz_adj_U : G_p.toPlaneTri.adj U z := (hu5_iff z).mpr ⟨4, rfl⟩
    have hz_ne_U : z ≠ U := fun h => by subst h; obtain ⟨e, h1, h2⟩ := hz_adj_U; exact G_p.no_loop e (h1.trans h2.symm)
    have hz_ne_V' : z ≠ V' := fun h => hno_UV' (h ▸ hz_adj_U)
    -- Case split on `G_p.isCriticalEdge b c`.
    by_cases hc_bc : G_p.isCriticalEdge b c
    · -- Subcase A2: `isCriticalEdge b c` -> `lemma_pairs G'` + `lemma_strip G'` on `[dcd]`!
      obtain ⟨dbc, hbc_v, hbc_h, _, _, hbcL, hbcR⟩ := crit_dart G_p hc_bc
      have hU_in_bc := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hbc_v, hbc_h]; exact hbf_bcU)
      obtain ⟨o2, ho2_ne_U, hbf_bco2⟩ := exists_other_opp G_p.toPlaneTri hbc hbf_bcU hdeg4 G_p.toSimplePlaneTri rfl
      have ho2_in_bc := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hbc_v, hbc_h]; exact hbf_bco2)
      have ho2_lt : G_p.deg o2 < 6 := by rcases ho2_in_bc with h | h <;> rw [h] <;> assumption
      have ho2_n := hne_abcd_neg o2 ho2_lt
      have ho2_not_oLR : o2 ≠ oL ∧ o2 ≠ oR := by
        have hkill_o2 : (U = oL ∧ o2 = oR) ∨ (U = oR ∧ o2 = oL) → False := fun hboth => by
          obtain ⟨Sac, hSac⟩ := exists_nbr_finset' G_p a
          let S := Sac.filter (G_p.toPlaneTri.adj c)
          have hS_iff : ∀ x : V, x ∈ S ↔ G_p.toPlaneTri.adj a x ∧ G_p.toPlaneTri.adj c x := fun x => by
            simp only [S, Finset.mem_filter, hSac]
          have hsub : ({b, oL, oR} : Finset V) ⊆ S := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [hS_iff]; rcases hx with h | h | h <;> rw [h]
            · exact ⟨hab, G_p.toPlaneTri.adj_symm hbc⟩
            · exact ⟨hab_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dab,
                by rcases hboth with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact (boundsFace_adj_pair G_p.toPlaneTri (h1 ▸ hbf_bcU)).2.2; exact (boundsFace_adj_pair G_p.toPlaneTri (h2 ▸ hbf_bco2)).2.2]⟩
            · exact ⟨hab_v ▸ G_p.toPlaneTri.adj_vert_oppRight dab,
                by rcases hboth with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact (boundsFace_adj_pair G_p.toPlaneTri (h2 ▸ hbf_bco2)).2.2; exact (boundsFace_adj_pair G_p.toPlaneTri (h1 ▸ hbf_bcU)).2.2]⟩
          obtain ⟨hle3, _, h3⟩ := G_p.lemma_common_neighbors h_ac hno_ac S hS_iff
          have hcard3 : S.card = 3 := le_antisymm hle3 (by
            have := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem (by simp [hnoL.2.1.symm, hnoR.2.1.symm]), Finset.card_pair hoLR_ne] at this)
          have hSeq : S = {b, oL, oR} := (Finset.eq_of_subset_of_card_le hsub (by
            rw [hcard3, Finset.card_insert_of_notMem (by simp [hnoL.2.1.symm, hnoR.2.1.symm]), Finset.card_pair hoLR_ne])).symm
          obtain ⟨u', m, v', hS_eq, hmu', hmv', huv', hm4, hm1, hm2, _⟩ := h3 hcard3
          have hm_in : m ∈ ({b, oL, oR} : Finset V) := by rw [← hSeq, hS_eq]; simp
          have hu_in : u' ∈ ({b, oL, oR} : Finset V) := by rw [← hSeq, hS_eq]; simp
          have hv_in : v' ∈ ({b, oL, oR} : Finset V) := by rw [← hSeq, hS_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in hu_in hv_in
          rcases hm_in with rfl | rfl | rfl
          · omega
          · have : u' = oR ∨ v' = oR := by
              rcases hu_in with rfl | rfl | rfl
              · rcases hv_in with rfl | rfl | rfl
                · exact (huv' rfl).elim
                · exact (hmv' rfl).elim
                · exact Or.inr rfl
              · exact (hmu' rfl).elim
              · exact Or.inl rfl
            rcases this with rfl | rfl
            · exact hoLR_nadj (G_p.toPlaneTri.adj_symm hm1)
            · exact hoLR_nadj hm2
          · have : u' = oL ∨ v' = oL := by
              rcases hu_in with rfl | rfl | rfl
              · rcases hv_in with rfl | rfl | rfl
                · exact (huv' rfl).elim
                · exact Or.inr rfl
                · exact (hmv' rfl).elim
              · exact Or.inl rfl
              · exact (hmu' rfl).elim
            rcases this with rfl | rfl
            · exact hoLR_nadj hm1
            · exact hoLR_nadj (G_p.toPlaneTri.adj_symm hm2)
        constructor
        · intro h; rcases hU_in with h1 | h1
          · exact ho2_ne_U (h.trans h1.symm)
          · exact hkill_o2 (Or.inr ⟨h1, h⟩)
        · intro h; rcases hU_in with h1 | h1
          · exact hkill_o2 (Or.inl ⟨h1, h⟩)
          · exact ho2_ne_U (h.trans h1.symm)
      have hG'_o2_5 : G'.deg o2 = 5 := by
        have h1 := hG'_d_eq o2
        simp only [ho2_n.1, ho2_n.2.1, ho2_not_oLR.1, ho2_not_oLR.2, or_self, ite_false] at h1
        have := hG'_deg5 o2; omega
      obtain ⟨w2, hw2c, hw2d, hw2o2, hw2_5, honly'⟩ :=
        second_deg5_of_flip G' hG'_P2 hG'_deg5 h_cd hG'_c hG'_d hG'_o2_5
      have hc_o2 : G_p.toPlaneTri.adj c o2 := (boundsFace_adj_pair G_p.toPlaneTri hbf_bco2).2.2
      have hG'_co2 : G'.toPlaneTri.adj c o2 := hG'_adj c o2 (Or.inl h_ac.symm) (Or.inl h_bc.symm) hc_o2
      have hG'_dw2 : G'.toPlaneTri.adj d w2 :=
        lemma_pairs G' c d o2 w2 h_cd ho2_n.2.2.1.symm hw2c.symm ho2_n.2.2.2.symm hw2d.symm hw2o2.symm
          hG'_c hG'_d hG'_o2_5 hw2_5 honly' hG'_co2
      obtain ⟨e_co2, heco2_v, heco2_h⟩ := hc_o2
      obtain ⟨e_dw2, hedw2_v, hedw2_h⟩ := hG'_dw2
      have hP_cd : IsShortestDartPath G'.T c d [dcd] :=
        ⟨⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩,
         by change G'.T.vert dcd = c; rw [hvert_G' dcd (hdcd_v ▸ h_ac.symm) (hdcd_v ▸ h_bc.symm)]; exact hdcd_v,
         by change G'.T.head dcd = d; rw [hhead_G' dcd (hdcd_v ▸ h_ac.symm) (hdcd_v ▸ h_bc.symm)]; exact hdcd_h,
         fun Q hQ _ _ => by have := List.length_pos_of_ne_nil hQ.1; simp; omega⟩
      have hstrip := (lemma_strip G' c d o2 w2 h_cd ho2_n.2.2.1.symm hw2c.symm
        ho2_n.2.2.2.symm hw2d.symm hw2o2.symm
        hG'_c hG'_d hG'_o2_5 hw2_5 honly' e_co2 e_dw2
        (by rw [hvert_G' e_co2 (heco2_v ▸ h_ac.symm) (heco2_v ▸ h_bc.symm)]; exact heco2_v)
        (by rw [hhead_G' e_co2 (heco2_v ▸ h_ac.symm) (heco2_v ▸ h_bc.symm)]; exact heco2_h)
        hedw2_v hedw2_h [dcd] hP_cd).2.2.2
      have hrot_2_or_5 : G_p.T.rotVInv^[5] e_co2 = dcd ∨ G_p.T.rotVInv^[2] e_co2 = dcd := by
        rcases hstrip with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; rwa [hrot_iter_G' 5 e_co2 (heco2_v ▸ h_ac.symm) (heco2_v ▸ h_bc.symm)
            (heco2_v ▸ hnoL.2.2.1.symm) (heco2_v ▸ hnoR.2.2.1.symm)] at h1
        · right; rwa [hrot_iter_G' 2 e_co2 (heco2_v ▸ h_ac.symm) (heco2_v ▸ h_bc.symm)
            (heco2_v ▸ hnoL.2.2.1.symm) (heco2_v ▸ hnoR.2.2.1.symm)] at h1
      -- Around `c` (`deg 7`), `d - U - b - o2` are 4 consecutive neighbors -> gap is `3` or `4`!
      obtain ⟨kU, hkU, hUeq⟩ := rotVInv_trans G_p.toPlaneTri e_co2 (G_p.T.rotVInv^[0] e_co2) rfl
      have hconsec : ∀ {x y : V} (ex ey : D), G_p.T.vert ex = c → G_p.T.head ex = x →
          G_p.T.vert ey = c → G_p.T.head ey = y → G_p.toPlaneTri.boundsFace c x y →
          G_p.T.rotVInv ex = ey ∨ G_p.T.rotVInv ey = ex := by
        intro x y ex ey hvx hhx hvy hhy hbf
        obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G_p.toPlaneTri ex ey (hvx.trans hvy.symm)
        rw [hvx, hdeg7.2.2.1] at hk
        have h0_bf : G_p.toPlaneTri.boundsFace c (nbr7 G_p.T ex 0) y := by
          unfold nbr7; simpa [hhx] using hbf
        have := nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hvx (i := 0) h0_bf
        rcases this with hy | hy
        · left
          have h1 : G_p.T.head (G_p.T.rotVInv ex) = y := by unfold nbr7 at hy; simpa using hy.symm
          exact G_p.no_parallel _ _ (by rw [show G_p.T.vert (G_p.T.rotVInv ex) = G_p.T.vert ex from vert_rotVInv_iter G_p.T 1 ex, hvx, hvy]) (h1.trans hhy.symm)
        · right
          have h1 : G_p.T.head (G_p.T.rotVInv^[6] ex) = y := by unfold nbr7 at hy; simpa using hy.symm
          have h6 : G_p.T.rotVInv^[6] ex = ey :=
            G_p.no_parallel _ _ (by rw [vert_rotVInv_iter, hvx, hvy]) (h1.trans hhy.symm)
          rw [← h6, ← Function.iterate_succ_apply' G_p.T.rotVInv 6 ex]
          show G_p.T.rotVInv^[7] ex = ex
          rw [show 7 = G_p.deg (G_p.T.vert ex) by rw [hvx, hdeg7.2.2.1]]
          exact rotVInv_pow_deg G_p.toPlaneTri ex
      obtain ⟨e_cb, hecb_v, hecb_h⟩ := G_p.toPlaneTri.adj_symm hbc
      obtain ⟨e_cU, hecU_v, hecU_h⟩ := hUc
      have hs1 := hconsec e_co2 e_cb heco2_v heco2_h hecb_v hecb_h (bf_231 G_p.toPlaneTri hbf_bco2)
      have hs2 := hconsec e_cb e_cU hecb_v hecb_h hecU_v hecU_h (bf_132 G_p.toPlaneTri (bf_231 G_p.toPlaneTri hbf_bcU))
      have hs3 := hconsec e_cU dcd hecU_v hecU_h hdcd_v hdcd_h (bf_132 G_p.toPlaneTri hbfU)
      have hrot_inj : ∀ {e1 e2 : D}, G_p.T.rotVInv e1 = G_p.T.rotVInv e2 → e1 = e2 := fun h => by
        have := congrArg G_p.T.rotV h; rwa [G_p.T.rotV_rotVInv, G_p.T.rotV_rotVInv] at this
      have hgap34 : G_p.T.rotVInv^[3] e_co2 = dcd ∨ G_p.T.rotVInv^[4] e_co2 = dcd := by
        rcases hs1 with h1 | h1
        · have h2 : G_p.T.rotVInv e_cb = e_cU := hs2.elim id fun h =>
            (ho2_ne_U (heco2_h.symm.trans ((congrArg G_p.T.head (hrot_inj (h1.trans h.symm))).trans hecU_h))).elim
          have h3 : G_p.T.rotVInv e_cU = dcd := hs3.elim id fun h =>
            (h_bd (hecb_h.symm.trans ((congrArg G_p.T.head (hrot_inj (h2.trans h.symm))).trans hdcd_h))).elim
          left; change G_p.T.rotVInv (G_p.T.rotVInv (G_p.T.rotVInv e_co2)) = dcd
          rw [h1, h2, h3]
        · have h2 : G_p.T.rotVInv e_cU = e_cb := hs2.elim (fun h =>
            (ho2_ne_U (heco2_h.symm.trans ((congrArg G_p.T.head (h1.symm.trans h)).trans hecU_h))).elim) id
          have h3 : G_p.T.rotVInv dcd = e_cU := hs3.elim (fun h =>
            (h_bd (hecb_h.symm.trans ((congrArg G_p.T.head (h2.symm.trans h)).trans hdcd_h))).elim) id
          right
          have h3d : G_p.T.rotVInv^[3] dcd = e_co2 := by
            change G_p.T.rotVInv (G_p.T.rotVInv (G_p.T.rotVInv dcd)) = e_co2
            rw [h3, h2, h1]
          rw [← h3d, ← Function.iterate_add_apply]
          show G_p.T.rotVInv^[7] dcd = dcd
          rw [show 7 = G_p.deg (G_p.T.vert dcd) by rw [hdcd_v, hdeg7.2.2.1]]
          exact rotVInv_pow_deg G_p.toPlaneTri dcd
      have hd7c : G_p.deg (G_p.T.vert e_co2) = 7 := by rw [heco2_v]; exact hdeg7.2.2.1
      rcases hrot_2_or_5 with hrot | hrot <;> rcases hgap34 with hg | hg
      · have := fin7_rot_neg_eq G_p.T (by omega : 5 < 7) (by omega : 3 < 7) (fun _ _ => trivial) G_p.toPlaneTri rfl hd7c hrot hg; omega
      · have := fin7_rot_neg_eq G_p.T (by omega : 5 < 7) (by omega : 4 < 7) (fun _ _ => trivial) G_p.toPlaneTri rfl hd7c hrot hg; omega
      · have := fin7_rot_neg_eq G_p.T (by omega : 2 < 7) (by omega : 3 < 7) (fun _ _ => trivial) G_p.toPlaneTri rfl hd7c hrot hg; omega
      · have := fin7_rot_neg_eq G_p.T (by omega : 2 < 7) (by omega : 4 < 7) (fun _ _ => trivial) G_p.toPlaneTri rfl hd7c hrot hg; omega
    · -- Subcase A1: `¬ isCriticalEdge b c` -> witness `W` (`deg 6`), `lemma_binary_edges`, `deg4_disj_face3_impossible`!
      have hW_ex : ∃ W : V, W ≠ U ∧ 6 ≤ G_p.deg W ∧ G_p.toPlaneTri.boundsFace b c W := by
        have hbf_sym : G_p.toPlaneTri.boundsFace b c U := hbf_bcU
        obtain ⟨W, hW_ne, hbf_W⟩ := exists_other_opp G_p.toPlaneTri hbc hbf_sym hdeg4 G_p.toSimplePlaneTri rfl
        have hge : 6 ≤ G_p.deg W := by
          by_contra hlt; push Not at hlt
          exact hc_bc (by
            obtain ⟨e, h1, h2⟩ := hbc
            have h1o := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [h1, h2]; exact hbf_sym)
            have h2o := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [h1, h2]; exact hbf_W)
            have hne := G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 e
            refine ⟨e, h1, h2, by omega, by omega, ?_, ?_⟩
            · rcases h1o with ho1 | ho1
              · rw [← ho1]; exact hU_lt
              · rcases h2o with ho2 | ho2
                · rw [← ho2]; exact hlt
                · exact absurd (ho1.trans ho2.symm) hW_ne.symm
            · rcases h1o with ho1 | ho1
              · rcases h2o with ho2 | ho2
                · exact absurd (ho1.trans ho2.symm) hW_ne.symm
                · rw [← ho2]; exact hlt
              · rw [← ho1]; exact hU_lt)
        exact ⟨W, hW_ne, hge, hbf_W⟩
      obtain ⟨W, hW_ne_U, hW_ge6, hbf_bcW⟩ := hW_ex
      have hW_abcd : W ≠ a ∧ W ≠ b ∧ W ≠ c ∧ W ≠ d := by
        obtain ⟨_, hbW, hcW⟩ := boundsFace_adj_pair G_p.toPlaneTri hbf_bcW
        exact ⟨fun h => hno_ac (h ▸ G_p.toPlaneTri.adj_symm hcW),
               fun h => by subst h; obtain ⟨e, h1, h2⟩ := hbW; exact G_p.no_loop e (h1.trans h2.symm),
               fun h => by subst h; obtain ⟨e, h1, h2⟩ := hcW; exact G_p.no_loop e (h1.trans h2.symm),
               fun h => hno_bd (h ▸ hbW)⟩
      have hW6 : G_p.deg W = 6 := hdeg6_of_ge6_not_abcd W hW_ge6 hW_abcd.1 hW_abcd.2.1 hW_abcd.2.2.1 hW_abcd.2.2.2
      have hW_ne_V' : W ≠ V' := fun h => by
        subst h
        obtain ⟨_, hbW, _⟩ := boundsFace_adj_pair G_p.toPlaneTri hbf_bcW
        obtain ⟨_, _, hdW⟩ := boundsFace_adj_pair G_p.toPlaneTri hbfV'
        obtain ⟨Sbd, hSbd⟩ := exists_nbr_finset' G_p b
        let S := Sbd.filter (G_p.toPlaneTri.adj d)
        have hS_iff : ∀ x : V, x ∈ S ↔ G_p.toPlaneTri.adj b x ∧ G_p.toPlaneTri.adj d x := fun x => by
          simp only [S, Finset.mem_filter, hSbd]
        have hsub : ({c, U, W} : Finset V) ⊆ S := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [hS_iff]; rcases hx with h | h | h <;> rw [h]
          · exact ⟨hbc, G_p.toPlaneTri.adj_symm hcd_adj⟩
          · exact ⟨(boundsFace_adj_pair G_p.toPlaneTri hbf_bcU).2.1, hUd⟩
          · exact ⟨hbW, hdW⟩
        obtain ⟨hle3, _, h3⟩ := G_p.lemma_common_neighbors h_bd hno_bd S hS_iff
        have hcard3 : S.card = 3 := le_antisymm hle3 (by
          have := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem (by simp [hUn.2.2.1.symm, hW_abcd.2.2.1.symm]), Finset.card_pair hW_ne_U.symm] at this)
        have hSeq : S = {c, U, W} := (Finset.eq_of_subset_of_card_le hsub (by
          rw [hcard3, Finset.card_insert_of_notMem (by simp [hUn.2.2.1.symm, hW_abcd.2.2.1.symm]), Finset.card_pair hW_ne_U.symm])).symm
        obtain ⟨_, m, _, hS_eq, _, _, _, hm4, _, _, _⟩ := h3 hcard3
        have hm_in : m ∈ ({c, U, W} : Finset V) := by rw [← hSeq, hS_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
        rcases hm_in with rfl | rfl | rfl <;> omega
      have hno_Wa : ¬ G_p.toPlaneTri.adj W a := fun h => by
        have hWb := (boundsFace_adj_pair G_p.toPlaneTri hbf_bcW).2.1
        rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hab_v hab_h (G_p.toPlaneTri.adj_symm h) hWb with ho | ho
        · change W = oL at ho; rw [ho] at hW6; omega
        · change W = oR at ho; rw [ho] at hW6; omega
      have hno_Wd : ¬ G_p.toPlaneTri.adj W d := fun h => by
        have hWc := (boundsFace_adj_pair G_p.toPlaneTri hbf_bcW).2.2
        have hcd_o := G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hdcd_v hdcd_h hWc (G_p.toPlaneTri.adj_symm h)
        have hU_in_cd := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hdcd_v, hdcd_h]; exact hbfU)
        have hV'_in_cd := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hdcd_v, hdcd_h]; exact hbfV')
        rcases hU_in_cd with hu1 | hu1 <;> rcases hV'_in_cd with hv1 | hv1 <;> rcases hcd_o with hw1 | hw1 <;>
          first
          | exact absurd (hu1.trans hv1.symm) hUV'
          | exact absurd (hw1.trans hu1.symm) hW_ne_U
          | exact absurd (hw1.trans hv1.symm) hW_ne_V'
      have hno_V'b : ¬ G_p.toPlaneTri.adj V' b := fun h => by
        have hV'c := (boundsFace_adj_pair G_p.toPlaneTri hbfV').2.1
        obtain ⟨ebc, hebc_v, hebc_h⟩ := hbc
        have hbco := G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hebc_v hebc_h
          (G_p.toPlaneTri.adj_symm h) hV'c
        have hU_in_bc := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hebc_v, hebc_h]; exact hbf_bcU)
        have hW_in_bc := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hebc_v, hebc_h]; exact hbf_bcW)
        have hne_bc := G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 ebc
        rcases hU_in_bc with hu1 | hu1 <;> rcases hW_in_bc with hw1 | hw1 <;> rcases hbco with hv1 | hv1
        · exact hW_ne_U (hw1.trans hu1.symm)
        · exact hW_ne_U (hw1.trans hu1.symm)
        · exact hUV' (hu1.trans hv1.symm)
        · exact hW_ne_V' (hw1.trans hv1.symm)
        · exact hW_ne_V' (hw1.trans hv1.symm)
        · exact hUV' (hu1.trans hv1.symm)
        · exact hW_ne_U (hw1.trans hu1.symm)
        · exact hW_ne_U (hw1.trans hu1.symm)
      have hno_WV' : ¬ G_p.toPlaneTri.adj W V' := fun hWV' => by
        obtain ⟨ecU, hecU_v, hecU_h⟩ := hUc
        have h0 : nbr7 G_p.T ecU 0 = U := by unfold nbr7; simpa using hecU_h
        have hb_pos := nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecU_v (i := 0) (by rw [h0]; exact bf_231 G_p.toPlaneTri hbf_bcU)
        have hd_pos := nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecU_v (i := 0) (by rw [h0]; exact bf_132 G_p.toPlaneTri hbfU)
        simp only [zero_add] at hb_pos hd_pos
        have hW_ne_0 : W ≠ nbr7 G_p.T ecU 0 := h0 ▸ hW_ne_U
        have hV'_ne_0 : V' ≠ nbr7 G_p.T ecU 0 := h0 ▸ hUV'.symm
        rcases hb_pos with hb1 | hb6 <;> rcases hd_pos with hd1 | hd6
        · exact h_bd (hb1.trans hd1.symm)
        · have hW2 : W = nbr7 G_p.T ecU 2 := by
            rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecU_v (i := 1)
              (by rw [← hb1]; exact bf_213 G_p.toPlaneTri hbf_bcW) with h | h
            · exact h
            · exact (hW_ne_0 h).elim
          have hV'5 : V' = nbr7 G_p.T ecU 5 := by
            rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecU_v (i := 6)
              (by rw [← hd6]; exact hbfV') with h | h
            · exact (hV'_ne_0 h).elim
            · exact h
          rw [hW2, hV'5] at hWV'
          exact (by decide : ¬((5 : Fin 7) = 2 + 1 ∨ (5 : Fin 7) = 2 + 6))
            ((nbr7_adj_iff G_p.toSimplePlaneTri hdeg7.2.2.1 hecU_v 2 5).mp hWV')
        · have hW5 : W = nbr7 G_p.T ecU 5 := by
            rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecU_v (i := 6)
              (by rw [← hb6]; exact bf_213 G_p.toPlaneTri hbf_bcW) with h | h
            · exact (hW_ne_0 h).elim
            · exact h
          have hV'2 : V' = nbr7 G_p.T ecU 2 := by
            rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecU_v (i := 1)
              (by rw [← hd1]; exact hbfV') with h | h
            · exact h
            · exact (hV'_ne_0 h).elim
          rw [hW5, hV'2] at hWV'
          exact (by decide : ¬((2 : Fin 7) = 5 + 1 ∨ (2 : Fin 7) = 5 + 6))
            ((nbr7_adj_iff G_p.toSimplePlaneTri hdeg7.2.2.1 hecU_v 5 2).mp hWV')
        · exact h_bd (hb6.trans hd6.symm)
      -- `lemma_binary_edges` on `{a, b, c, d, W, V'}` forces `a ~ V'`!
      have haV' : G_p.toPlaneTri.adj a V' := by
        by_contra hno_aV'
        let X : Finset V := {a, b, c, d, W, V'}
        have hbin := G_p.lemma_binary_edges X {s(a, b)} (fun e he => by
          rcases he with ⟨hv, hh, hL, hR⟩
          have hsupp : ∀ {x y t : V}, x ∈ X → y ∈ X → t ∈ X →
              G_p.T.vert e = x → G_p.T.head e = y → G_p.toPlaneTri.boundsFace x y t → False := by
            intro x y t _ _ ht hvx hhy hbf
            have := opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hvx, hhy]; exact hbf)
            rcases this with ho | ho <;> [exact hL (ho ▸ ht); exact hR (ho ▸ ht)]
          have hadj_e : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv hh ⊢
          rcases hv with hv | hv | hv | hv | hv | hv <;> rcases hh with hh | hh | hh | hh | hh | hh <;>
            rw [hv, hh] at hadj_e
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · simp [hv, hh]
          · exact (hno_ac hadj_e).elim
          · exact (hno_ad hadj_e).elim
          · exact (hno_Wa (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hno_aV' hadj_e).elim
          · simp [hv, hh, Sym2.eq_swap]
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh hbf_bcW).elim
          · exact (hno_bd hadj_e).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_132 G_p.toPlaneTri hbf_bcW)).elim
          · exact (hno_V'b (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hno_ac (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_213 G_p.toPlaneTri hbf_bcW)).elim
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh hbfV').elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_231 G_p.toPlaneTri hbf_bcW)).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_132 G_p.toPlaneTri hbfV')).elim
          · exact (hno_ad (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hno_bd (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_213 G_p.toPlaneTri hbfV')).elim
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · exact (hno_Wd (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_231 G_p.toPlaneTri hbfV')).elim
          · exact (hno_Wa hadj_e).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_312 G_p.toPlaneTri hbf_bcW)).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_321 G_p.toPlaneTri hbf_bcW)).elim
          · exact (hno_Wd hadj_e).elim
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · exact (hno_WV' hadj_e).elim
          · exact (hno_aV' (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hno_V'b hadj_e).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_312 G_p.toPlaneTri hbfV')).elim
          · exact (hsupp (by simp [X]) (by simp [X]) (by simp [X]) hv hh (bf_321 G_p.toPlaneTri hbfV')).elim
          · exact (hno_WV' (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim)
        have hsum : ∑ x ∈ X, G_p.toPlaneTri.defc x = 4 := by
          dsimp only [X]
          rw [Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hW_abcd.1.symm, hV'_ab.1.symm]),
              Finset.sum_insert (by simp [h_bc, h_bd, hW_abcd.2.1.symm, hV'_ab.2.symm]),
              Finset.sum_insert (by simp [h_cd, hW_abcd.2.2.1.symm, hV'_cd.1.symm]),
              Finset.sum_insert (by simp [hW_abcd.2.2.2.symm, hV'_cd.2.symm]),
              Finset.sum_pair hW_ne_V']
          unfold PlaneTri.defc; omega
        rw [hsum, Finset.card_singleton] at hbin; omega
      -- Now `{U, z, V'} ⊆ S_{ad}` forces `deg z = 4` with neighbors `{a, d, U, V'}`!
      obtain ⟨Sad, hSad⟩ := exists_nbr_finset' G_p a
      let S := Sad.filter (G_p.toPlaneTri.adj d)
      have hS_iff : ∀ x : V, x ∈ S ↔ G_p.toPlaneTri.adj a x ∧ G_p.toPlaneTri.adj d x := fun x => by
        simp only [S, Finset.mem_filter, hSad]
      have hUa : G_p.toPlaneTri.adj a U := (boundsFace_adj_pair G_p.toPlaneTri hbf_abU).2.1
      have hsub : ({U, z, V'} : Finset V) ⊆ S := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [hS_iff]; rcases hx with h | h | h <;> rw [h]
        · exact ⟨hUa, hUd⟩
        · exact ⟨hz_adj_a, hz_adj_d⟩
        · exact ⟨haV', (boundsFace_adj_pair G_p.toPlaneTri hbfV').2.2⟩
      obtain ⟨hle3, _, h3⟩ := G_p.lemma_common_neighbors h_ad hno_ad S hS_iff
      have hcard3 : S.card = 3 := le_antisymm hle3 (by
        have := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem (by simp [hz_ne_U.symm, hUV']), Finset.card_pair hz_ne_V'] at this)
      have hSeq : S = {U, z, V'} := (Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard3, Finset.card_insert_of_notMem (by simp [hz_ne_U.symm, hUV']), Finset.card_pair hz_ne_V'])).symm
      obtain ⟨u', m, v', hS_eq, hmu', hmv', huv', hm4, hm1, hm2, hno_uv⟩ := h3 hcard3
      have hm_in : m ∈ ({U, z, V'} : Finset V) := by rw [← hSeq, hS_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      have hm_eq_z : m = z := by
        rcases hm_in with rfl | rfl | rfl
        · omega
        · rfl
        · omega
      subst hm_eq_z
      have hz_adj_V' : G_p.toPlaneTri.adj z V' := by
        have hU_in_s : U ∈ ({u', z, v'} : Finset V) := by rw [← hS_eq, hSeq]; simp
        have hV'_in_s : V' ∈ ({u', z, v'} : Finset V) := by rw [← hS_eq, hSeq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hU_in_s hV'_in_s
        rcases hV'_in_s with rfl | h | rfl
        · exact G_p.toPlaneTri.adj_symm hm1
        · exact (hz_ne_V' h.symm).elim
        · exact hm2
      -- All 4 neighbors of `z` are `{a, d, U, V'}`; kill via `deg4_disj_face3_impossible (b, c, W, z)`!
      let Nz4 : Finset V := {a, d, U, V'}
      have hz_n_sub : ∀ x : V, G_p.toPlaneTri.adj z x → x ∈ Nz4 := by
        intro x hzx
        by_contra hx_not
        obtain ⟨Nz, hNz⟩ := exists_nbr_finset' G_p z
        have hsub_nz : insert x Nz4 ⊆ Nz := fun y hy => by
          rw [hNz]; simp only [Finset.mem_insert, Nz4, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact hzx
          · exact G_p.toPlaneTri.adj_symm hz_adj_a
          · exact G_p.toPlaneTri.adj_symm hz_adj_d
          · exact G_p.toPlaneTri.adj_symm hz_adj_U
          · exact hz_adj_V'
        have hcard5 : (insert x Nz4).card = 5 := by
          rw [Finset.card_insert_of_notMem hx_not]
          dsimp only [Nz4]
          rw [Finset.card_insert_of_notMem (by simp [h_ad, hUn.1.symm, hV'_ab.1.symm]),
              Finset.card_insert_of_notMem (by simp [hUn.2.2.2.symm, hV'_cd.2.symm]),
              Finset.card_pair hUV']
        have hle := card_nbrs_le_deg' G_p (v := z) (S := insert x Nz4) (fun y hy => (hNz y).mp (hsub_nz hy))
        omega
      have hz_ne_b : z ≠ b := fun h => by rw [h] at hm4; omega
      have hz_ne_c : z ≠ c := fun h => by rw [h] at hm4; omega
      have hz_ne_W : z ≠ W := fun h => by rw [h] at hm4; omega
      exact deg4_disj_face3_impossible G_p h_bc hW_abcd.2.1.symm hW_abcd.2.2.1.symm
        (by omega) (by omega) hW6 hm4 hbf_bcW
        (fun h => by have := hz_n_sub b h; simp [Nz4, h_ab.symm, h_bd, hUn.2.1.symm, hV'_ab.2.symm] at this)
        (fun h => by have := hz_n_sub c h; simp [Nz4, h_ac.symm, h_cd, hUn.2.2.1.symm, hV'_cd.1.symm] at this)
        (fun h => by have := hz_n_sub W h; simp [Nz4, hW_abcd.1, hW_abcd.2.2.2, hW_ne_U, hW_ne_V'] at this)
  by_cases hU1_lt : G_p.deg U₁ < 6
  · exact hkill_neg_opp U₁ U₂ hU12_ne hU1_lt hbf_U1 hbf_U2 hU12_nadj
  by_cases hU2_lt : G_p.deg U₂ < 6
  · exact hkill_neg_opp U₂ U₁ hU12_ne.symm hU2_lt hbf_U2 hbf_U1 (fun h => hU12_nadj (G_p.toPlaneTri.adj_symm h))
  -- Subcase B: both opposites `U₁, U₂` of `c-d` have `deg = 6`!
  have hU1_ab := hU_not_ab U₁ hbf_U1
  have hU2_ab := hU_not_ab U₂ hbf_U2
  have hU1_cd : U₁ ≠ c ∧ U₁ ≠ d := by
    obtain ⟨_, h1, h2⟩ := boundsFace_adj_pair G_p.toPlaneTri hbf_U1
    exact ⟨fun h => by subst h; obtain ⟨e, e1, e2⟩ := h1; exact G_p.no_loop e (e1.trans e2.symm),
           fun h => by subst h; obtain ⟨e, e1, e2⟩ := h2; exact G_p.no_loop e (e1.trans e2.symm)⟩
  have hU2_cd : U₂ ≠ c ∧ U₂ ≠ d := by
    obtain ⟨_, h1, h2⟩ := boundsFace_adj_pair G_p.toPlaneTri hbf_U2
    exact ⟨fun h => by subst h; obtain ⟨e, e1, e2⟩ := h1; exact G_p.no_loop e (e1.trans e2.symm),
           fun h => by subst h; obtain ⟨e, e1, e2⟩ := h2; exact G_p.no_loop e (e1.trans e2.symm)⟩
  have hU16 : G_p.deg U₁ = 6 := hdeg6_of_ge6_not_abcd U₁ (by omega) hU1_ab.1 hU1_ab.2 hU1_cd.1 hU1_cd.2
  have hU26 : G_p.deg U₂ = 6 := hdeg6_of_ge6_not_abcd U₂ (by omega) hU2_ab.1 hU2_ab.2 hU2_cd.1 hU2_cd.2
  have hcd_all6 : ∀ U : V, G_p.toPlaneTri.boundsFace c d U → G_p.deg U = 6 := fun U hbf => by
    rcases opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hdcd_v, hdcd_h]; exact hbf) with h | h <;>
      rw [h] <;> assumption
  by_cases hc_bc : G_p.isCriticalEdge b c
  · -- Subcase B2: `isCriticalEdge a b` AND `isCriticalEdge b c`!
    obtain ⟨f, hfv, hf_rot, hf_inj, hf_adj, hf_opp, hf_iff⟩ := link7_of_deg7 G_p hdeg7.2.1
    obtain ⟨ia, hia⟩ := (hf_iff a).mp (G_p.toPlaneTri.adj_symm hab)
    let g : Fin 7 → D := fun i => f (ia + i)
    have hgv : ∀ i : Fin 7, G_p.T.vert (g i) = b := fun i => hfv (ia + i)
    have hg_inj : Function.Injective (fun i : Fin 7 => G_p.T.head (g i)) := fun i j h => add_left_cancel
      (hf_inj h)
    have hg0 : G_p.T.head (g 0) = a := by simpa [g] using hia
    have hg_opp : ∀ i : Fin 7, G_p.toPlaneTri.oppLeft (g i) = G_p.T.head (g (i - 1)) ∧
        G_p.toPlaneTri.oppRight (g i) = G_p.T.head (g (i + 1)) := fun i => by
      simpa [g, add_sub_assoc, add_assoc] using hf_opp (ia + i)
    have hg_adj_iff : ∀ i j : Fin 7,
        G_p.toPlaneTri.adj (G_p.T.head (g i)) (G_p.T.head (g j)) ↔ j = i + 1 ∨ j = i + 6 := fun i j => by
      constructor
      · intro hij
        have hor := G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp (hgv i) rfl ⟨g j, hgv j, rfl⟩ hij
        rcases hor with h | h
        · right; exact hg_inj (h.trans (by rw [(hg_opp i).1]; congr 2; fin_cases i <;> decide))
        · left; exact hg_inj (h.trans (hg_opp i).2)
      · rintro (rfl | rfl)
        · rw [← (hg_opp i).2]; exact G_p.toPlaneTri.adj_head_oppRight _
        · rw [show i + 6 = i - 1 by fin_cases i <;> decide, ← (hg_opp i).1]; exact G_p.toPlaneTri.adj_head_oppLeft _
    have hg_bf : ∀ i : Fin 7, G_p.toPlaneTri.boundsFace b (G_p.T.head (g i)) (G_p.T.head (g (i + 1))) :=
      fun i => Or.inr ⟨G_p.T.twin (g i), rfl, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hgv i, (hg_opp i).2⟩
    obtain ⟨kc, hkc⟩ := (hf_iff c).mp hbc
    set k : Fin 7 := kc - ia
    have hgk : G_p.T.head (g k) = c := by simpa [g, k, add_sub_cancel] using hkc
    have hk_ne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 6 :=
      ⟨fun h => h_ac (hg0.symm.trans (by rwa [h] at hgk)),
       fun h => hno_ac (by rw [← hg0, ← hgk, h]; exact (hg_adj_iff 0 1).mpr (Or.inl (by decide))),
       fun h => hno_ac (by rw [← hg0, ← hgk, h]; exact (hg_adj_iff 0 6).mpr (Or.inr (by decide)))⟩
    have hkill_k34 : (k = 3 ∨ k = 4) → False := fun hk34 => by
      have hneg_4 : G_p.deg (G_p.T.head (g 6)) < 6 ∧ G_p.deg (G_p.T.head (g 1)) < 6 ∧
          G_p.deg (G_p.T.head (g (k - 1))) < 6 ∧ G_p.deg (G_p.T.head (g (k + 1))) < 6 := by
        have hab_t : G_p.T.vert (G_p.T.twin (g 0)) = a := hg0
        have hab_h' : G_p.T.head (G_p.T.twin (g 0)) = b := by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hgv 0
        have hab_eq : G_p.T.twin (g 0) = dab := G_p.no_parallel _ _ (hab_t.trans hab_v.symm) (hab_h'.trans hab_h.symm)
        have h1L : G_p.toPlaneTri.oppLeft (g 0) = G_p.T.head (g 6) := by
          rw [(hg_opp 0).1]; congr 2
        have h1R : G_p.toPlaneTri.oppRight (g 0) = G_p.T.head (g 1) := (hg_opp 0).2
        have hp_lt : G_p.deg (G_p.T.head (g 6)) < 6 := by
          rw [← h1L, ← oppRight_twin G_p.toPlaneTri (g 0), hab_eq]; exact hRa
        have ho_lt : G_p.deg (G_p.T.head (g 1)) < 6 := by
          rw [← h1R, ← oppLeft_twin G_p.toPlaneTri (g 0), hab_eq]; exact hLa
        obtain ⟨dbc, hbc_v, hbc_h, _, _, hbcL, hbcR⟩ := crit_dart G_p hc_bc
        have hbc_eq : g k = dbc := G_p.no_parallel _ _ ((hgv k).trans hbc_v.symm) (hgk.trans hbc_h.symm)
        exact ⟨hp_lt, ho_lt, by rw [← (hg_opp k).1, hbc_eq]; exact hbcL, by rw [← (hg_opp k).2, hbc_eq]; exact hbcR⟩
      let p1 := G_p.T.head (g 6); let p2 := G_p.T.head (g 1)
      let q1 := G_p.T.head (g (k - 1)); let q2 := G_p.T.head (g (k + 1))
      have hne4 : p1 ≠ p2 ∧ p1 ≠ q1 ∧ p1 ≠ q2 ∧ p2 ≠ q1 ∧ p2 ≠ q2 ∧ q1 ≠ q2 := by
        have hd3 : (6 : Fin 7) ≠ 1 ∧ (6 : Fin 7) ≠ 3 - 1 ∧ (6 : Fin 7) ≠ 3 + 1 ∧
            (1 : Fin 7) ≠ 3 - 1 ∧ (1 : Fin 7) ≠ 3 + 1 ∧ (3 - 1 : Fin 7) ≠ 3 + 1 := by decide
        have hd4 : (6 : Fin 7) ≠ 1 ∧ (6 : Fin 7) ≠ 4 - 1 ∧ (6 : Fin 7) ≠ 4 + 1 ∧
            (1 : Fin 7) ≠ 4 - 1 ∧ (1 : Fin 7) ≠ 4 + 1 ∧ (4 - 1 : Fin 7) ≠ 4 + 1 := by decide
        rcases hk34 with hk3 | hk4
        · refine ⟨fun h => hd3.1 (hg_inj h), fun h => hd3.2.1 (hk3 ▸ hg_inj h), fun h => hd3.2.2.1 (hk3 ▸ hg_inj h),
            fun h => hd3.2.2.2.1 (hk3 ▸ hg_inj h), fun h => hd3.2.2.2.2.1 (hk3 ▸ hg_inj h), fun h => hd3.2.2.2.2.2 (hk3 ▸ hg_inj h)⟩
        · refine ⟨fun h => hd4.1 (hg_inj h), fun h => hd4.2.1 (hk4 ▸ hg_inj h), fun h => hd4.2.2.1 (hk4 ▸ hg_inj h),
            fun h => hd4.2.2.2.1 (hk4 ▸ hg_inj h), fun h => hd4.2.2.2.2.1 (hk4 ▸ hg_inj h), fun h => hd4.2.2.2.2.2 (hk4 ▸ hg_inj h)⟩
      have hall5 : G_p.deg p1 = 5 ∧ G_p.deg p2 = 5 ∧ G_p.deg q1 = 5 ∧ G_p.deg q2 = 5 := by
        have hp1_lt : G_p.deg p1 < 6 := hneg_4.1
        have hp2_lt : G_p.deg p2 < 6 := hneg_4.2.1
        have hq1_lt : G_p.deg q1 < 6 := hneg_4.2.2.1
        have hq2_lt : G_p.deg q2 < 6 := hneg_4.2.2.2
        have hsub4 : ({p1, p2, q1, q2} : Finset V) ⊆ G_p.suppV := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h
          · rw [h]; exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
          · rw [h]; exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
          · rw [h]; exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
          · rw [h]; exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
        have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.negExc) hsub4
        rw [Finset.sum_insert (by simp [hne4.1, hne4.2.1, hne4.2.2.1]),
            Finset.sum_insert (by simp [hne4.2.2.2.1, hne4.2.2.2.2.1]),
            Finset.sum_pair hne4.2.2.2.2.2] at hs
        change _ ≤ G_p.toPlaneTri.totalN at hs; rw [hN4] at hs
        have := hdeg4 p1; have := hdeg4 p2; have := hdeg4 q1; have := hdeg4 q2
        dsimp only [PlaneTri.negExc] at hs
        omega
      have hq_not_oLR : q1 ≠ oL ∧ q1 ≠ oR ∧ q2 ≠ oL ∧ q2 ≠ oR := by
        have hab_eq : G_p.T.twin (g 0) = dab := G_p.no_parallel _ _
          ((show G_p.T.vert (G_p.T.twin (g 0)) = a from hg0).trans hab_v.symm)
          ((show G_p.T.head (G_p.T.twin (g 0)) = b by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hgv 0).trans hab_h.symm)
        have h1L : oR = p1 := by
          change G_p.toPlaneTri.oppRight dab = _; rw [← hab_eq, oppRight_twin]
          rw [(hg_opp 0).1]; congr 2
        have h1R : oL = p2 := by
          change G_p.toPlaneTri.oppLeft dab = _; rw [← hab_eq, oppLeft_twin]
          exact (hg_opp 0).2
        rw [h1L, h1R]
        exact ⟨hne4.2.2.2.1.symm, hne4.2.1.symm, hne4.2.2.2.2.1.symm, hne4.2.2.1.symm⟩
      have hq_n1 := hne_abcd_neg q1 hneg_4.2.2.1
      have hq_n2 := hne_abcd_neg q2 hneg_4.2.2.2
      have hG'_q1 : G'.deg q1 = 5 := by
        have h1 := hG'_d_eq q1
        simp only [hq_n1.1, hq_n1.2.1, hq_not_oLR.1, hq_not_oLR.2.1, or_self, ite_false] at h1; omega
      have hG'_q2 : G'.deg q2 = 5 := by
        have h1 := hG'_d_eq q2
        simp only [hq_n2.1, hq_n2.2.1, hq_not_oLR.2.2.1, hq_not_oLR.2.2.2, or_self, ite_false] at h1; omega
      obtain ⟨v2, _, _, hv2q1, _, honly'⟩ := second_deg5_of_flip G' hG'_P2 hG'_deg5 h_cd hG'_c hG'_d hG'_q1
      have hv2_eq : v2 = q2 := by
        rcases honly' q2 (by omega) with h | h | h | h
        · exact (hq_n2.2.2.1 h).elim
        · exact (hq_n2.2.2.2 h).elim
        · exact (hne4.2.2.2.2.2.symm h).elim
        · exact h.symm
      rw [hv2_eq] at honly'
      have hc_q1 : G_p.toPlaneTri.adj c q1 := by
        have hsub : k - 1 = k + 6 := (by decide : ∀ x : Fin 7, x - 1 = x + 6) k
        have := (hg_adj_iff k (k - 1)).mpr (Or.inr hsub); rwa [hgk] at this
      have hc_q2 : G_p.toPlaneTri.adj c q2 := by
        have := (hg_adj_iff k (k + 1)).mpr (Or.inl rfl); rwa [hgk] at this
      exact no_homotopy_7755_star_7_55_7 G' hq_n1.2.2.1.symm hq_n2.2.2.1.symm h_cd
        hne4.2.2.2.2.2 hq_n1.2.2.2 hq_n2.2.2.2 hG'_c hG'_q1 hG'_q2 hG'_d
        (fun x hx => by
          rcases honly' x hx with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h)))
        (hG'_adj c q1 (Or.inl h_ac.symm) (Or.inl h_bc.symm) hc_q1)
        (hG'_adj c q2 (Or.inl h_ac.symm) (Or.inl h_bc.symm) hc_q2)
    rcases fin7_gap_cases k hk_ne with hk2 | hk3 | hk4 | hk5
    · -- `k = 2`
      have hgk2 : G_p.T.head (g 2) = c := hk2 ▸ hgk
      have hab_eq : G_p.T.twin (g 0) = dab := G_p.no_parallel _ _
        ((show G_p.T.vert (G_p.T.twin (g 0)) = a from hg0).trans hab_v.symm)
        ((show G_p.T.head (G_p.T.twin (g 0)) = b by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hgv 0).trans hab_h.symm)
      obtain ⟨dbc, hbc_v, hbc_h, _, _, hbcL, hbcR⟩ := crit_dart G_p hc_bc
      have hbc_eq : g 2 = dbc := G_p.no_parallel _ _ ((hgv 2).trans hbc_v.symm) (hgk2.trans hbc_h.symm)
      exact p4_end_k2_contra G G_p hG hP4 hnod hdeg7 hab hbc hcd_adj hno_ac hno_ad hno_bd hcd_all6
        (fun i => G_p.T.head (g i)) hg_inj hg0 hgk2
        (fun i => ⟨g i, hgv i, rfl⟩) hg_adj_iff hg_bf
        (G_p.T.twin (g 0)) (g 2) hg0
        (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hgv 0)
        (Or.inr ⟨(hg_opp 0).2, by rw [oppRight_twin, (hg_opp 0).1]; congr 2⟩)
        (hgv 2) hgk2
        (Or.inl ⟨(hg_opp 2).1, (hg_opp 2).2⟩)
        (by change G_p.deg (G_p.T.head (g (0 - 1))) < 6; rw [← (hg_opp 0).1, ← oppRight_twin G_p.toPlaneTri (g 0), hab_eq]; exact hRa)
        (by rw [show (1 : Fin 7) = 0 + 1 by decide, ← (hg_opp 0).2, ← oppLeft_twin G_p.toPlaneTri (g 0), hab_eq]; exact hLa)
        (by rw [show (3 : Fin 7) = 2 + 1 by decide, ← (hg_opp 2).2, hbc_eq]; exact hbcR)
    · exact hkill_k34 (Or.inl hk3)
    · exact hkill_k34 (Or.inr hk4)
    · -- `k = 5`: reverse the cyclic order around `b`!
      have hgk5 : G_p.T.head (g 5) = c := hk5 ▸ hgk
      have hab_eq : G_p.T.twin (g 0) = dab := G_p.no_parallel _ _
        ((show G_p.T.vert (G_p.T.twin (g 0)) = a from hg0).trans hab_v.symm)
        ((show G_p.T.head (G_p.T.twin (g 0)) = b by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hgv 0).trans hab_h.symm)
      obtain ⟨dbc, hbc_v, hbc_h, _, _, hbcL, hbcR⟩ := crit_dart G_p hc_bc
      have hbc_eq : g 5 = dbc := G_p.no_parallel _ _ ((hgv 5).trans hbc_v.symm) (hgk5.trans hbc_h.symm)
      exact p4_end_k2_contra G G_p hG hP4 hnod hdeg7 hab hbc hcd_adj hno_ac hno_ad hno_bd hcd_all6
        (fun i => G_p.T.head (g (-i))) (fun i j h => neg_inj.mp (hg_inj h))
        (by simpa using hg0) (by simpa [show -(2 : Fin 7) = 5 by decide] using hgk5)
        (fun i => ⟨g (-i), hgv (-i), rfl⟩)
        (fun i j => by
          rw [hg_adj_iff]
          exact (by decide : ∀ a b : Fin 7, (-b = -a + 1 ∨ -b = -a + 6) ↔ (b = a + 1 ∨ b = a + 6)) i j)
        (fun i => by
          have h := hg_bf (-(i + 1))
          have heq : -(i + 1 : Fin 7) + 1 = -i := (by decide : ∀ x : Fin 7, -(x + 1) + 1 = -x) i
          rw [heq] at h; exact bf_132 G_p.toPlaneTri h)
        (G_p.T.twin (g 0)) (g 5) hg0
        (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hgv 0)
        (Or.inl ⟨by rw [show -(6 : Fin 7) = 1 by decide, oppLeft_twin]; exact (hg_opp 0).2,
                 by rw [show -(1 : Fin 7) = 6 by decide, oppRight_twin, (hg_opp 0).1]; congr 2⟩)
        (hgv 5) hgk5
        (Or.inr ⟨by rw [show -(3 : Fin 7) = 4 by decide]; exact (hg_opp 5).1,
                 by rw [show -(1 : Fin 7) = 6 by decide]; exact (hg_opp 5).2⟩)
        (by rw [show -(6 : Fin 7) = 1 by decide, show (1 : Fin 7) = 0 + 1 by decide, ← (hg_opp 0).2, ← oppLeft_twin G_p.toPlaneTri (g 0), hab_eq]; exact hLa)
        (by rw [show -(1 : Fin 7) = 6 by decide, show (6 : Fin 7) = 0 - 1 by decide, ← (hg_opp 0).1, ← oppRight_twin G_p.toPlaneTri (g 0), hab_eq]; exact hRa)
        (by rw [show -(3 : Fin 7) = 4 by decide, show (4 : Fin 7) = 5 - 1 by decide, ← (hg_opp 5).1, hbc_eq]; exact hbcL)
  · -- Subcase B1: `¬ isCriticalEdge b c` -> witness `W` (`deg 6`), `lemma_binary_edges` on `{a,b,c,d,W,U₁}` and `{a,b,c,d,W,U₂}`!
    have hW_ex : ∃ W : V, 6 ≤ G_p.deg W ∧ G_p.toPlaneTri.boundsFace b c W := by
      obtain ⟨ebc, hebc_v, hebc_h⟩ := hbc
      by_cases hL : 6 ≤ G_p.deg (G_p.toPlaneTri.oppLeft ebc)
      · exact ⟨G_p.toPlaneTri.oppLeft ebc, hL, Or.inl ⟨ebc, hebc_v, hebc_h, rfl⟩⟩
      · have hR : 6 ≤ G_p.deg (G_p.toPlaneTri.oppRight ebc) := by
          by_contra hlt; push Not at hlt
          exact hc_bc ⟨ebc, hebc_v, hebc_h, by omega, by omega, by omega, hlt⟩
        exact ⟨G_p.toPlaneTri.oppRight ebc, hR, Or.inr ⟨G_p.T.twin ebc, hebc_h,
          by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hebc_v, rfl⟩⟩
    obtain ⟨W, hW_ge6, hbf_bcW⟩ := hW_ex
    have hW_abcd : W ≠ a ∧ W ≠ b ∧ W ≠ c ∧ W ≠ d := by
      obtain ⟨_, hbW, hcW⟩ := boundsFace_adj_pair G_p.toPlaneTri hbf_bcW
      exact ⟨fun h => hno_ac (h ▸ G_p.toPlaneTri.adj_symm hcW),
             fun h => by subst h; obtain ⟨e, e1, e2⟩ := hbW; exact G_p.no_loop e (e1.trans e2.symm),
             fun h => by subst h; obtain ⟨e, e1, e2⟩ := hcW; exact G_p.no_loop e (e1.trans e2.symm),
             fun h => hno_bd (h ▸ hbW)⟩
    have hW6 : G_p.deg W = 6 := hdeg6_of_ge6_not_abcd W hW_ge6 hW_abcd.1 hW_abcd.2.1 hW_abcd.2.2.1 hW_abcd.2.2.2
    have hno_Wa : ¬ G_p.toPlaneTri.adj W a := fun h => by
      have hWb := (boundsFace_adj_pair G_p.toPlaneTri hbf_bcW).2.1
      rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hab_v hab_h (G_p.toPlaneTri.adj_symm h) hWb with ho | ho
      · change W = oL at ho; rw [ho] at hW6; omega
      · change W = oR at ho; rw [ho] at hW6; omega
    -- Helper: if `W ≠ Uᵢ` and `¬ adj W d`, `lemma_binary_edges` on `{a,b,c,d,W,Uᵢ}` forces `a ~ Uᵢ`!
    have hforce_aU : ∀ U : V, U ≠ W → G_p.toPlaneTri.boundsFace c d U →
        ¬ G_p.toPlaneTri.adj W d → G_p.toPlaneTri.adj a U := by
      intro U hUW hbfU hno_Wd
      have hU_ab := hU_not_ab U hbfU
      have hU_cd : U ≠ c ∧ U ≠ d := by
        obtain ⟨_, h1, h2⟩ := boundsFace_adj_pair G_p.toPlaneTri hbfU
        exact ⟨fun h => by subst h; obtain ⟨e, e1, e2⟩ := h1; exact G_p.no_loop e (e1.trans e2.symm),
               fun h => by subst h; obtain ⟨e, e1, e2⟩ := h2; exact G_p.no_loop e (e1.trans e2.symm)⟩
      have hU6 : G_p.deg U = 6 := hcd_all6 U hbfU
      by_contra hno_aU
      let X : Finset V := {a, b, c, d, W, U}
      have hbin := G_p.lemma_binary_edges X {s(a, b)} (fun e he => by
        rcases he with ⟨hv, hh, hL, hR⟩
        have hsupp : ∀ {x y t : V}, t ∈ X →
            G_p.T.vert e = x → G_p.T.head e = y → G_p.toPlaneTri.boundsFace x y t → False := by
          intro x y t ht hvx hhy hbf
          rcases opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hvx, hhy]; exact hbf) with ho | ho <;>
            [exact hL (ho ▸ ht); exact hR (ho ▸ ht)]
        have hadj_e : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv hh ⊢
        rcases hv with hv | hv | hv | hv | hv | hv <;> rcases hh with hh | hh | hh | hh | hh | hh <;>
          rw [hv, hh] at hadj_e
        · exact (G_p.no_loop e (hv.trans hh.symm)).elim
        · simp [hv, hh]
        · exact (hno_ac hadj_e).elim
        · exact (hno_ad hadj_e).elim
        · exact (hno_Wa (G_p.toPlaneTri.adj_symm hadj_e)).elim
        · exact (hno_aU hadj_e).elim
        · simp [hv, hh, Sym2.eq_swap]
        · exact (G_p.no_loop e (hv.trans hh.symm)).elim
        · exact (hsupp (by simp [X]) hv hh hbf_bcW).elim
        · exact (hno_bd hadj_e).elim
        · exact (hsupp (by simp [X]) hv hh (bf_132 G_p.toPlaneTri hbf_bcW)).elim
        · exact (hsupp (t := c) (by simp [X]) hv hh (by
            obtain ⟨ebc, e1, e2⟩ := hbc
            have := G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp e1 e2
              hadj_e (boundsFace_adj_pair G_p.toPlaneTri hbfU).2.1
            rcases this with ho | ho
            · exact bf_132 G_p.toPlaneTri (Or.inl ⟨ebc, e1, e2, ho.symm⟩)
            · exact bf_132 G_p.toPlaneTri (Or.inr ⟨G_p.T.twin ebc, e2, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact e1, by rw [oppLeft_twin]; exact ho.symm⟩))).elim
        · exact (hno_ac (G_p.toPlaneTri.adj_symm hadj_e)).elim
        · exact (hsupp (by simp [X]) hv hh (bf_213 G_p.toPlaneTri hbf_bcW)).elim
        · exact (G_p.no_loop e (hv.trans hh.symm)).elim
        · exact (hsupp (by simp [X]) hv hh hbfU).elim
        · exact (hsupp (by simp [X]) hv hh (bf_231 G_p.toPlaneTri hbf_bcW)).elim
        · exact (hsupp (by simp [X]) hv hh (bf_132 G_p.toPlaneTri hbfU)).elim
        · exact (hno_ad (G_p.toPlaneTri.adj_symm hadj_e)).elim
        · exact (hno_bd (G_p.toPlaneTri.adj_symm hadj_e)).elim
        · exact (hsupp (by simp [X]) hv hh (bf_213 G_p.toPlaneTri hbfU)).elim
        · exact (G_p.no_loop e (hv.trans hh.symm)).elim
        · exact (hno_Wd (G_p.toPlaneTri.adj_symm hadj_e)).elim
        · exact (hsupp (by simp [X]) hv hh (bf_231 G_p.toPlaneTri hbfU)).elim
        · exact (hno_Wa hadj_e).elim
        · exact (hsupp (by simp [X]) hv hh (bf_312 G_p.toPlaneTri hbf_bcW)).elim
        · exact (hsupp (by simp [X]) hv hh (bf_321 G_p.toPlaneTri hbf_bcW)).elim
        · exact (hno_Wd hadj_e).elim
        · exact (G_p.no_loop e (hv.trans hh.symm)).elim
        · exact (hsupp (t := c) (by simp [X]) hv hh (by
            obtain ⟨ecU, ecU_v, ecU_h⟩ := (boundsFace_adj_pair G_p.toPlaneTri hbfU).2.1
            have := G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp ecU_v ecU_h
              (boundsFace_adj_pair G_p.toPlaneTri hbf_bcW).2.2 (G_p.toPlaneTri.adj_symm hadj_e)
            rcases this with ho | ho
            · exact bf_321 G_p.toPlaneTri (Or.inl ⟨ecU, ecU_v, ecU_h, ho.symm⟩)
            · exact bf_321 G_p.toPlaneTri (Or.inr ⟨G_p.T.twin ecU, ecU_h, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact ecU_v, by rw [oppLeft_twin]; exact ho.symm⟩))).elim
        · exact (hno_aU (G_p.toPlaneTri.adj_symm hadj_e)).elim
        · exact (hsupp (t := c) (by simp [X]) hv hh (by
            obtain ⟨ebc, e1, e2⟩ := hbc
            have := G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp e1 e2
              (G_p.toPlaneTri.adj_symm hadj_e) (boundsFace_adj_pair G_p.toPlaneTri hbfU).2.1
            rcases this with ho | ho
            · exact bf_312 G_p.toPlaneTri (Or.inl ⟨ebc, e1, e2, ho.symm⟩)
            · exact bf_312 G_p.toPlaneTri (Or.inr ⟨G_p.T.twin ebc, e2, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact e1, by rw [oppLeft_twin]; exact ho.symm⟩))).elim
        · exact (hsupp (by simp [X]) hv hh (bf_312 G_p.toPlaneTri hbfU)).elim
        · exact (hsupp (by simp [X]) hv hh (bf_321 G_p.toPlaneTri hbfU)).elim
        · exact (hsupp (t := c) (by simp [X]) hv hh (by
            obtain ⟨ecU, ecU_v, ecU_h⟩ := (boundsFace_adj_pair G_p.toPlaneTri hbfU).2.1
            have := G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp ecU_v ecU_h
              (boundsFace_adj_pair G_p.toPlaneTri hbf_bcW).2.2 hadj_e
            rcases this with ho | ho
            · exact bf_231 G_p.toPlaneTri (Or.inl ⟨ecU, ecU_v, ecU_h, ho.symm⟩)
            · exact bf_231 G_p.toPlaneTri (Or.inr ⟨G_p.T.twin ecU, ecU_h, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact ecU_v, by rw [oppLeft_twin]; exact ho.symm⟩))).elim
        · exact (G_p.no_loop e (hv.trans hh.symm)).elim)
      have hsum : ∑ x ∈ X, G_p.toPlaneTri.defc x = 4 := by
        dsimp only [X]
        rw [Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hW_abcd.1.symm, hU_ab.1.symm]),
            Finset.sum_insert (by simp [h_bc, h_bd, hW_abcd.2.1.symm, hU_ab.2.symm]),
            Finset.sum_insert (by simp [h_cd, hW_abcd.2.2.1.symm, hU_cd.1.symm]),
            Finset.sum_insert (by simp [hW_abcd.2.2.2.symm, hU_cd.2.symm]),
            Finset.sum_pair hUW.symm]
        unfold PlaneTri.defc; omega
      rw [hsum, Finset.card_singleton] at hbin; omega
    -- Subcase B1a: `W = U₁` or `W = U₂` (kill via `[a, b, c, U_other]` + 5-cycle around `c`!).
    have hkill_W_eq : ∀ {Ui Uo : V}, Ui ≠ Uo → W = Ui →
        G_p.toPlaneTri.boundsFace c d Ui → G_p.toPlaneTri.boundsFace c d Uo →
        ¬ G_p.toPlaneTri.adj Ui Uo → False := by
      intro Ui Uo hio hWi hbfi hbfo hno_io
      subst hWi
      have hUo_ab := hU_not_ab Uo hbfo
      have hUo_cd : Uo ≠ c ∧ Uo ≠ d := by
        obtain ⟨_, h1, h2⟩ := boundsFace_adj_pair G_p.toPlaneTri hbfo
        exact ⟨fun h => by subst h; obtain ⟨e, e1, e2⟩ := h1; exact G_p.no_loop e (e1.trans e2.symm),
               fun h => by subst h; obtain ⟨e, e1, e2⟩ := h2; exact G_p.no_loop e (e1.trans e2.symm)⟩
      have hUo6 : G_p.deg Uo = 6 := hcd_all6 Uo hbfo
      have hno_bUo : ¬ G_p.toPlaneTri.adj b Uo := fun hbUo => by
        obtain ⟨ecW, hecW_v, hecW_h⟩ := (boundsFace_adj_pair G_p.toPlaneTri hbf_bcW).2.2
        have h0 : nbr7 G_p.T ecW 0 = W := by unfold nbr7; simpa using hecW_h
        have hb_p := nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v (i := 0) (by rw [h0]; exact bf_231 G_p.toPlaneTri hbf_bcW)
        have hd_p := nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v (i := 0) (by rw [h0]; exact bf_132 G_p.toPlaneTri hbfi)
        simp only [zero_add] at hb_p hd_p
        obtain ⟨iUo, hiUo⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v Uo).mp (boundsFace_adj_pair G_p.toPlaneTri hbfo).2.1
        rcases hb_p with hb1 | hb6 <;> rcases hd_p with hd1 | hd6
        · exact h_bd (hb1.trans hd1.symm)
        · have hUo5 : iUo = 5 := by
            rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v (i := 6) (by rw [← hd6]; exact hbfo) with h | h
            · exact (hio (h0.symm.trans h.symm)).elim
            · exact nbr7_inj G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v (hiUo.trans h)
          rw [hb1, ← hiUo, hUo5] at hbUo
          exact (by decide : ¬((5 : Fin 7) = 1 + 1 ∨ (5 : Fin 7) = 1 + 6))
            ((nbr7_adj_iff G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v 1 5).mp hbUo)
        · have hUo2 : iUo = 2 := by
            rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v (i := 1) (by rw [← hd1]; exact hbfo) with h | h
            · exact nbr7_inj G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v (hiUo.trans h)
            · exact (hio (h0.symm.trans h.symm)).elim
          rw [hb6, ← hiUo, hUo2] at hbUo
          exact (by decide : ¬((2 : Fin 7) = 6 + 1 ∨ (2 : Fin 7) = 6 + 6))
            ((nbr7_adj_iff G_p.toSimplePlaneTri hdeg7.2.2.1 hecW_v 6 2).mp hbUo)
        · exact h_bd (hb6.trans hd6.symm)
      have haUo : G_p.toPlaneTri.adj a Uo := by
        -- `lemma_binary_edges` on `{a, b, c, d, W, Uo}` with `Eu = {s(a, b)}` (all other edges supported!).
        by_contra hno_aUo
        let X : Finset V := {a, b, c, d, W, Uo}
        have hbin := G_p.lemma_binary_edges X {s(a, b)} (fun e he => by
          rcases he with ⟨hv, hh, hL, hR⟩
          have hsupp : ∀ {x y t : V}, t ∈ X →
              G_p.T.vert e = x → G_p.T.head e = y → G_p.toPlaneTri.boundsFace x y t → False := by
            intro x y t ht hvx hhy hbf
            rcases opp_pair_eq_of_boundsFace G_p.toSimplePlaneTri (by rw [hvx, hhy]; exact hbf) with ho | ho <;>
              [exact hL (ho ▸ ht); exact hR (ho ▸ ht)]
          have hadj_e : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv hh ⊢
          rcases hv with hv | hv | hv | hv | hv | hv <;> rcases hh with hh | hh | hh | hh | hh | hh <;>
            rw [hv, hh] at hadj_e
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · simp [hv, hh]
          · exact (hno_ac hadj_e).elim
          · exact (hno_ad hadj_e).elim
          · exact (hno_Wa (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hno_aUo hadj_e).elim
          · simp [hv, hh, Sym2.eq_swap]
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · exact (hsupp (by simp [X]) hv hh hbf_bcW).elim
          · exact (hno_bd hadj_e).elim
          · exact (hsupp (by simp [X]) hv hh (bf_132 G_p.toPlaneTri hbf_bcW)).elim
          · exact (hno_bUo hadj_e).elim
          · exact (hno_ac (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_213 G_p.toPlaneTri hbf_bcW)).elim
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · exact (hsupp (by simp [X]) hv hh hbfo).elim
          · exact (hsupp (by simp [X]) hv hh (bf_231 G_p.toPlaneTri hbf_bcW)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_132 G_p.toPlaneTri hbfo)).elim
          · exact (hno_ad (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hno_bd (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_213 G_p.toPlaneTri hbfo)).elim
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_231 G_p.toPlaneTri hbfi)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_231 G_p.toPlaneTri hbfo)).elim
          · exact (hno_Wa hadj_e).elim
          · exact (hsupp (by simp [X]) hv hh (bf_312 G_p.toPlaneTri hbf_bcW)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_321 G_p.toPlaneTri hbf_bcW)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_321 G_p.toPlaneTri hbfi)).elim
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim
          · exact (hno_io hadj_e).elim
          · exact (hno_aUo (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hno_bUo (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_312 G_p.toPlaneTri hbfo)).elim
          · exact (hsupp (by simp [X]) hv hh (bf_321 G_p.toPlaneTri hbfo)).elim
          · exact (hno_io (G_p.toPlaneTri.adj_symm hadj_e)).elim
          · exact (G_p.no_loop e (hv.trans hh.symm)).elim)
        have hsum : ∑ x ∈ X, G_p.toPlaneTri.defc x = 4 := by
          dsimp only [X]
          rw [Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hW_abcd.1.symm, hUo_ab.1.symm]),
              Finset.sum_insert (by simp [h_bc, h_bd, hW_abcd.2.1.symm, hUo_ab.2.symm]),
              Finset.sum_insert (by simp [h_cd, hW_abcd.2.2.1.symm, hUo_cd.1.symm]),
              Finset.sum_insert (by simp [hW_abcd.2.2.2.symm, hUo_cd.2.symm]),
              Finset.sum_pair hio]
          unfold PlaneTri.defc; omega
        rw [hsum, Finset.card_singleton] at hbin; omega
      -- Chordless 4-cycle `[a, b, c, Uo]` encloses `M` (`deg 4`), giving 5-cycle `M-b-W-d-Uo-M` in `c`'s 7-link!
      let C4 : List V := [a, b, c, Uo]
      have hC4_len : C4.length = 4 := rfl
      have hC4_is : G_p.toPlaneTri.isChordless C4 := by
        refine ⟨by simp [C4], by simp [C4, h_ab, h_ac, hUo_ab.1.symm, h_bc, hUo_ab.2.symm, hUo_cd.1.symm], ?_, ?_⟩
        · intro ⟨i, hi⟩; have hi4 : i < 4 := hi; interval_cases i
          · exact hab
          · exact hbc
          · exact (boundsFace_adj_pair G_p.toPlaneTri hbfo).2.1
          · simpa [C4] using G_p.toPlaneTri.adj_symm haUo
        · intro ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 hij
          have hi4 : i < 4 := hi; have hj4 : j < 4 := hj
          simp only [hC4_len] at h1 h2
          interval_cases i <;> interval_cases j <;> simp only [C4, List.getElem_cons_zero, List.getElem_cons_succ] at hij h1 h2
          · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
          · exact h1 (by omega)
          · exact hno_ac hij
          · exact h2 (by omega)
          · exact h2 (by omega)
          · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
          · exact h1 (by omega)
          · exact hno_bUo hij
          · exact hno_ac (G_p.toPlaneTri.adj_symm hij)
          · exact h2 (by omega)
          · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
          · exact h1 (by omega)
          · exact h1 (by omega)
          · exact hno_bUo (G_p.toPlaneTri.adj_symm hij)
          · exact h2 (by omega)
          · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
      obtain ⟨M, hM_not, hM4, hM_adj, hM_only⟩ := (G_p.lemma_cycles_4_5 hC4_is).1 rfl
      have hM_a := hM_adj a (by simp [C4])
      have hM_b := hM_adj b (by simp [C4])
      have hM_c := hM_adj c (by simp [C4])
      have hM_Uo := hM_adj Uo (by simp [C4])
      have hM_ne_abcd : M ≠ a ∧ M ≠ b ∧ M ≠ c ∧ M ≠ d :=
        ⟨fun h => by rw [h] at hM4; omega, fun h => by rw [h] at hM4; omega,
         fun h => by rw [h] at hM4; omega, fun h => by rw [h] at hM4; omega⟩
      have hM_ne_W : M ≠ W := fun h => by rw [h] at hM4; omega
      have hM_ne_Uo : M ≠ Uo := fun h => by rw [h] at hM4; omega
      -- Around `c` (`deg 7`), `M` is adj to `b` and `Uo`, `W` is adj to `b` and `d`, `Uo` is adj to `d`!
      obtain ⟨ecM, hecM_v, hecM_h⟩ := G_p.toPlaneTri.adj_symm hM_c
      have h0 : nbr7 G_p.T ecM 0 = M := by unfold nbr7; simpa using hecM_h
      have hbcM_bf : G_p.toPlaneTri.boundsFace b c M := by
        obtain ⟨ebc, e1, e2⟩ := hbc
        rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp e1 e2 (G_p.toPlaneTri.adj_symm hM_b) (G_p.toPlaneTri.adj_symm hM_c) with ho | ho
        · exact Or.inl ⟨ebc, e1, e2, ho.symm⟩
        · exact Or.inr ⟨G_p.T.twin ebc, e2, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact e1, ho.symm⟩
      have hcUoM_bf : G_p.toPlaneTri.boundsFace c Uo M := by
        obtain ⟨ecUo, e1, e2⟩ := (boundsFace_adj_pair G_p.toPlaneTri hbfo).2.1
        rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp e1 e2 (G_p.toPlaneTri.adj_symm hM_c) (G_p.toPlaneTri.adj_symm hM_Uo) with ho | ho
        · exact Or.inl ⟨ecUo, e1, e2, ho.symm⟩
        · exact Or.inr ⟨G_p.T.twin ecUo, e2, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact e1, ho.symm⟩
      have hb_pos := nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (i := 0) (by rw [h0]; exact bf_231 G_p.toPlaneTri hbcM_bf)
      have hUo_pos := nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (i := 0) (by rw [h0]; exact bf_132 G_p.toPlaneTri hcUoM_bf)
      simp only [zero_add] at hb_pos hUo_pos
      have hW_ne_0 : W ≠ nbr7 G_p.T ecM 0 := h0 ▸ hM_ne_W.symm
      rcases hb_pos with hb1 | hb6 <;> rcases hUo_pos with hUo1 | hUo6
      · exact hUo_ab.2 (hUo1.trans hb1.symm)
      · have hW2 : W = nbr7 G_p.T ecM 2 := by
          rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (i := 1) (by rw [← hb1]; exact bf_213 G_p.toPlaneTri hbf_bcW) with h | h
          · exact h
          · exact (hW_ne_0 h).elim
        have hd3 : d = nbr7 G_p.T ecM 3 := by
          rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (i := 2) (by rw [← hW2]; exact bf_132 G_p.toPlaneTri hbfi) with h | h
          · exact h
          · exact (h_bd (hb1.trans h.symm)).elim
        have hUo4 : Uo = nbr7 G_p.T ecM 4 := by
          rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (i := 3) (by rw [← hd3]; exact hbfo) with h | h
          · exact h
          · exact (hio (hW2.trans h.symm)).elim
        exact (by decide : (4 : Fin 7) ≠ 6) (nbr7_inj G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (hUo4.symm.trans hUo6))
      · have hW5 : W = nbr7 G_p.T ecM 5 := by
          rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (i := 6) (by rw [← hb6]; exact bf_213 G_p.toPlaneTri hbf_bcW) with h | h
          · exact (hW_ne_0 h).elim
          · exact h
        have hd4 : d = nbr7 G_p.T ecM 4 := by
          rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (i := 5) (by rw [← hW5]; exact bf_132 G_p.toPlaneTri hbfi) with h | h
          · exact (h_bd (hb6.trans h.symm)).elim
          · exact h
        have hUo3 : Uo = nbr7 G_p.T ecM 3 := by
          rcases nbr7_of_boundsFace G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (i := 4) (by rw [← hd4]; exact hbfo) with h | h
          · exact (hio (hW5.trans h.symm)).elim
          · exact h
        exact (by decide : (3 : Fin 7) ≠ 1) (nbr7_inj G_p.toSimplePlaneTri hdeg7.2.2.1 hecM_v (hUo3.symm.trans hUo1))
      · exact hUo_ab.2 (hUo6.trans hb6.symm)
    by_cases hWU1 : W = U₁
    · exact hkill_W_eq hU12_ne hWU1 hbf_U1 hbf_U2 hU12_nadj
    by_cases hWU2 : W = U₂
    · exact hkill_W_eq hU12_ne.symm hWU2 hbf_U2 hbf_U1 (fun h => hU12_nadj (G_p.toPlaneTri.adj_symm h))
    -- Now `W ≠ U₁` and `W ≠ U₂`.
    have hno_Wd : ¬ G_p.toPlaneTri.adj W d := fun h => by
      have hWc := (boundsFace_adj_pair G_p.toPlaneTri hbf_bcW).2.2
      rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hdcd_v hdcd_h hWc (G_p.toPlaneTri.adj_symm h) with hw | hw
      · exact hWU1 hw
      · exact hWU2 hw
    have haU1 := hforce_aU U₁ (Ne.symm hWU1) hbf_U1 hno_Wd
    have haU2 := hforce_aU U₂ (Ne.symm hWU2) hbf_U2 hno_Wd
    -- `{b, U₁, U₂} ⊆ S_{ac}` (degrees `7, 6, 6`) contradicts `lemma_common_neighbors` on `a, c`!
    obtain ⟨Sac, hSac⟩ := exists_nbr_finset' G_p a
    let S := Sac.filter (G_p.toPlaneTri.adj c)
    have hS_iff : ∀ x : V, x ∈ S ↔ G_p.toPlaneTri.adj a x ∧ G_p.toPlaneTri.adj c x := fun x => by
      simp only [S, Finset.mem_filter, hSac]
    have hsub : ({b, U₁, U₂} : Finset V) ⊆ S := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hS_iff]; rcases hx with h | h | h <;> rw [h]
      · exact ⟨hab, G_p.toPlaneTri.adj_symm hbc⟩
      · exact ⟨haU1, (boundsFace_adj_pair G_p.toPlaneTri hbf_U1).2.1⟩
      · exact ⟨haU2, (boundsFace_adj_pair G_p.toPlaneTri hbf_U2).2.1⟩
    obtain ⟨hle3, _, h3⟩ := G_p.lemma_common_neighbors h_ac hno_ac S hS_iff
    have hcard3 : S.card = 3 := le_antisymm hle3 (by
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (by simp [hU1_ab.2.symm, hU2_ab.2.symm]), Finset.card_pair hU12_ne] at this)
    have hSeq : S = {b, U₁, U₂} := (Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard3, Finset.card_insert_of_notMem (by simp [hU1_ab.2.symm, hU2_ab.2.symm]), Finset.card_pair hU12_ne])).symm
    obtain ⟨_, m, _, hS_eq, _, _, _, hm4, _, _, _⟩ := h3 hcard3
    have hm_in : m ∈ ({b, U₁, U₂} : Finset V) := by rw [← hSeq, hS_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
    rcases hm_in with rfl | rfl | rfl <;> omega

/-- **Section 7.3 (`no_P4_P4`)**: on a `HomotopyDiskPlane` with underlying `PhysPlane` and
`totalP = 4`, the positive vertices cannot induce `P_4` (`a - b - c - d`). -/
theorem no_P4_P4 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (hnod : ([a, b, c, d] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c) (hcd : G_p.toPlaneTri.adj c d)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d)
    (hno_bd : ¬ G_p.toPlaneTri.adj b d) : False := by
  have hcrit := p4_has_crit_edge G_p hP4 hnod hdeg7 hab hbc hcd hno_ac hno_ad hno_bd
  by_cases h1 : G_p.isCriticalEdge a b
  · exact p4_kill_end_crit G G_p hG hP4 hnod hdeg7 hab hbc hcd hno_ac hno_ad hno_bd h1
  by_cases h3 : G_p.isCriticalEdge c d
  · have hnod_rev : ([d, c, b, a] : List V).Nodup := by
      simpa [List.reverse_cons] using List.nodup_reverse.mpr hnod
    have hcrit_dc : G_p.isCriticalEdge d c := by
      obtain ⟨e, hv, hh, hp1, hp2, hL, hR⟩ := crit_dart G_p h3
      exact ⟨G_p.T.twin e, hh, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hv, hh ▸ hp2, hv ▸ hp1, by rw [oppLeft_twin]; exact hR, by rw [oppRight_twin]; exact hL⟩
    exact p4_kill_end_crit G G_p hG hP4 hnod_rev
      ⟨hdeg7.2.2.2, hdeg7.2.2.1, hdeg7.2.1, hdeg7.1⟩
      (G_p.toPlaneTri.adj_symm hcd) (G_p.toPlaneTri.adj_symm hbc) (G_p.toPlaneTri.adj_symm hab)
      (fun h => hno_bd (G_p.toPlaneTri.adj_symm h))
      (fun h => hno_ad (G_p.toPlaneTri.adj_symm h))
      (fun h => hno_ac (G_p.toPlaneTri.adj_symm h))
      hcrit_dc
  · have h2 : G_p.isCriticalEdge b c := by
      rcases hcrit with h | h | h
      · exact (h1 h).elim
      · exact h
      · exact (h3 h).elim
    exact p4_kill_mid_only G G_p hG hP4 hnod hdeg7 hab hbc hcd hno_ac hno_ad hno_bd h1 h3 h2

end ExcessLarge4P4End

end Conjectures.ArxivProblems.TriangularMinusOneAux
