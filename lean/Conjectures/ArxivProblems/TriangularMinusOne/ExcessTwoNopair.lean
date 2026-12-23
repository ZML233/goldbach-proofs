import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoConcentrated

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.2 (`ExcessTwoNopair`):
- Helper lemmas on `SimplePlaneTri` (`oppLeft_ne_oppRight`, `no_K4_of_deg_ge_four`,
  `no_chordless_four_cycle_of_deg_ge_five`).
- Core weight-inequality reduction for **Lemma 6.3 (`nopair`)**: on any `PhysPlane` with
  exceptional vertices `{u₁, u₂, v₁, v₂}` of degrees `(7, 7, 5, 5)` and NO `(7, 5)` edge,
  we MUST have `adj u₁ u₂`, an edge `x ~ y` with `{oppLeft, oppRight} = {v₁, v₂}`, and at least
  one edge between `{x, y}` and `{u₁, u₂}` (and never a 4-cycle `[u₁, u₂, y, x]`).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.2.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessTwoNopair

variable {D V : Type*}

lemma PlaneTri.adj_vert_oppLeft (G : PlaneTri D V) (d : D) : G.adj (G.T.vert d) (G.oppLeft d) :=
  G.adj_symm ⟨G.T.prevF d, rfl, by unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]⟩

lemma PlaneTri.adj_head_oppLeft (G : PlaneTri D V) (d : D) : G.adj (G.T.head d) (G.oppLeft d) :=
  ⟨G.T.nextF d, G.T.vert_nextF d, by unfold DartTri.head PlaneTri.oppLeft; rw [← G.T.vert_nextF]; rfl⟩

lemma PlaneTri.adj_vert_oppRight (G : PlaneTri D V) (d : D) : G.adj (G.T.vert d) (G.oppRight d) :=
  ⟨G.T.nextF (G.T.twin d), by rw [G.T.vert_nextF]; exact congrArg G.T.vert (G.T.twin_invol d),
   by unfold DartTri.head PlaneTri.oppRight; rw [← G.T.vert_nextF]; rfl⟩

lemma PlaneTri.adj_head_oppRight (G : PlaneTri D V) (d : D) : G.adj (G.T.head d) (G.oppRight d) :=
  G.adj_symm ⟨G.T.prevF (G.T.twin d), rfl, by unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]⟩

/-- On a `SimplePlaneTri` with `deg ≥ 4`, the left and right opposite vertices of any dart `d`
are distinct (`oppLeft d ≠ oppRight d`). -/
lemma SimplePlaneTri.oppLeft_ne_oppRight (G : SimplePlaneTri D V)
    (hdeg4 : ∀ v : V, 4 ≤ G.deg v) (d : D) :
    G.toPlaneTri.oppLeft d ≠ G.toPlaneTri.oppRight d := by
  intro heq
  -- `T.nextF d` goes `head d → oppLeft d`, and `T.twin (T.prevF (T.twin d))` goes `head d → oppRight d`!
  have h1v : G.T.vert (G.T.nextF d) = G.T.head d := G.T.vert_nextF d
  have h1h : G.T.head (G.T.nextF d) = G.toPlaneTri.oppLeft d := by
    unfold DartTri.head PlaneTri.oppLeft; rw [← G.T.vert_nextF]; rfl
  have h2v : G.T.vert (G.T.twin (G.T.prevF (G.T.twin d))) = G.T.head d := by
    change G.T.head (G.T.prevF (G.T.twin d)) = G.T.head d
    unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]
  have h2h : G.T.head (G.T.twin (G.T.prevF (G.T.twin d))) = G.toPlaneTri.oppRight d := by
    unfold DartTri.head PlaneTri.oppRight; rw [G.T.twin_invol]
  have hdeq : G.T.nextF d = G.T.twin (G.T.prevF (G.T.twin d)) :=
    G.no_parallel _ _ (h1v.trans h2v.symm) (h1h.trans (heq.trans h2h.symm))
  -- Hence `rotV^[2] (twin d) = twin d`, contradicting `deg (head d) ≥ 4`!
  have hrot1 : G.T.rotV (G.T.twin d) = G.T.nextF d := hdeq.symm
  have hrot2 : G.T.rotV^[2] (G.T.twin d) = G.T.twin d := by
    change G.T.rotV (G.T.rotV (G.T.twin d)) = G.T.twin d
    rw [hrot1]; unfold DartTri.rotV; rw [G.T.prevF_nextF]
  have hlt : 2 < G.deg (G.T.vert (G.T.twin d)) := by have := hdeg4 (G.T.vert (G.T.twin d)); omega
  exact G.rotV_inj_lt (G.T.twin d) 2 (by omega) hlt hrot2

/-- On a `SimplePlaneTri` with `deg ≥ 4`, if `u ~ v` and `w` is adjacent to both `u` and `v`,
then `w` is one of the two opposite vertices of the dart `d` from `u` to `v`! -/
lemma SimplePlaneTri.common_nbr_of_adj_eq_opp (G : SimplePlaneTri D V)
    {u v w : V} {d : D} (hdv : G.T.vert d = u) (hdh : G.T.head d = v)
    (huw : G.toPlaneTri.adj u w) (hvw : G.toPlaneTri.adj v w) :
    w = G.toPlaneTri.oppLeft d ∨ w = G.toPlaneTri.oppRight d := by
  have hbf := G.three_cycle_facial u v w ⟨d, hdv, hdh⟩ hvw (G.toPlaneTri.adj_symm huw)
  rcases hbf with ⟨e, he1, he2, he3⟩ | ⟨e, he1, he2, he3⟩
  · have hde : e = d := G.no_parallel e d (he1.trans hdv.symm) (he2.trans hdh.symm)
    subst hde; exact Or.inl he3.symm
  · have hde : e = G.T.twin d :=
      G.no_parallel e (G.T.twin d) (he1.trans hdh.symm) (he2.trans (by unfold DartTri.head; rw [G.T.twin_invol]; exact hdv.symm))
    subst hde; exact Or.inr he3.symm

/-- On a `SimplePlaneTri` with `deg ≥ 4`, no 4 vertices can form a `K_4` (in particular, if
`oppLeft d = a` and `oppRight d = b`, then `¬ adj a b`). -/
lemma SimplePlaneTri.not_adj_oppLeft_oppRight (G : SimplePlaneTri D V)
    (hdeg4 : ∀ v : V, 4 ≤ G.deg v) (d : D) :
    ¬ G.toPlaneTri.adj (G.toPlaneTri.oppLeft d) (G.toPlaneTri.oppRight d) := by
  intro hab
  set x := G.T.vert d; set y := G.T.head d
  set a := G.toPlaneTri.oppLeft d; set b := G.toPlaneTri.oppRight d
  have hxa : G.toPlaneTri.adj x a := G.toPlaneTri.adj_vert_oppLeft d
  have hya : G.toPlaneTri.adj y a := G.toPlaneTri.adj_head_oppLeft d
  have hxb : G.toPlaneTri.adj x b := G.toPlaneTri.adj_vert_oppRight d
  have hyb : G.toPlaneTri.adj y b := G.toPlaneTri.adj_head_oppRight d
  set e_xa := G.T.twin (G.T.prevF d)
  have he_xa_v : G.T.vert e_xa = x := by
    change G.T.head (G.T.prevF d) = x; unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]
  have he_xa_h : G.T.head e_xa = a := by unfold DartTri.head; rw [G.T.twin_invol]; rfl
  have hrot_d : G.T.rotV d = e_xa := rfl
  have hrot_inv_d : G.T.rotVInv d = G.T.nextF (G.T.twin d) := rfl
  have hxb_v : G.T.vert (G.T.nextF (G.T.twin d)) = x := by
    rw [G.T.vert_nextF]; exact congrArg G.T.vert (G.T.twin_invol d)
  have hxb_h : G.T.head (G.T.nextF (G.T.twin d)) = b := by
    change G.T.vert (G.T.twin (G.T.nextF (G.T.twin d))) = G.T.vert (G.T.prevF (G.T.twin d))
    rw [← G.T.vert_nextF]; rfl
  have hba_opp : b = G.toPlaneTri.oppLeft e_xa ∨ b = G.toPlaneTri.oppRight e_xa :=
    G.common_nbr_of_adj_eq_opp he_xa_v he_xa_h hxb hab
  have hoppR_exa : G.toPlaneTri.oppRight e_xa = y := by
    unfold PlaneTri.oppRight; dsimp only [e_xa]; rw [G.T.twin_invol]
    have : G.T.prevF (G.T.prevF d) = G.T.nextF d := by
      have h := G.T.nextF_cube d; rw [← G.T.prevF_nextF (G.T.nextF d), ← G.T.prevF_nextF (G.T.nextF (G.T.nextF d)), h]
    rw [this]; exact G.T.vert_nextF d
  have hby : b ≠ y := fun h => by
    rcases hyb with ⟨e, he1, he2⟩; exact G.no_loop e (he1.trans (h.symm.trans he2.symm))
  have hoppL_exa : G.toPlaneTri.oppLeft e_xa = b := by
    rcases hba_opp with h | h
    · exact h.symm
    · exact absurd (h.trans hoppR_exa) hby
  have hrot2 : G.T.rotV e_xa = G.T.nextF (G.T.twin d) := by
    refine G.no_parallel _ _ ?_ ?_
    · rw [hxb_v]; unfold DartTri.rotV; change G.T.head (G.T.prevF e_xa) = x
      unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]; exact he_xa_v
    · rw [hxb_h]; unfold DartTri.rotV DartTri.head; rw [G.T.twin_invol]; exact hoppL_exa
  have hrot3 : G.T.rotV^[3] d = d := by
    change G.T.rotV (G.T.rotV (G.T.rotV d)) = d
    rw [hrot_d, hrot2, ← hrot_inv_d, G.T.rotV_rotVInv]
  exact G.rotV_inj_lt d 3 (by omega) (by have := hdeg4 (G.T.vert d); omega) hrot3

/-- On a `PhysPlane` with NO `deg 4` vertex, there is NO chordless 4-cycle! -/
lemma PhysPlane.no_chordless_four_cycle_of_deg_ge_five (G : PhysPlane D V)
    (hdeg5 : ∀ v : V, 5 ≤ G.deg v) {a b c d : V}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.toPlaneTri.adj a b) (hbc : G.toPlaneTri.adj b c)
    (hcd : G.toPlaneTri.adj c d) (hda : G.toPlaneTri.adj d a)
    (hno_ac : ¬ G.toPlaneTri.adj a c) (hno_bd : ¬ G.toPlaneTri.adj b d) : False := by
  let C : List V := [a, b, c, d]
  have hC : G.toPlaneTri.isChordless C := by
    refine ⟨by simp [C], by simp [C, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne], ?_, ?_⟩
    · rintro ⟨i, hi⟩; have hi4 : i < 4 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hab
      · exact hbc
      · exact hcd
      · have h0 : (3 + 1) % C.length = 0 := by simp [C]
        simp only [h0]; exact hda
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ h1 h2
      have hi4 : i < 4 := hi; have hj4 : j < 4 := hj
      have h1' : (i + 1) % 4 ≠ j := h1; have h2' : (j + 1) % 4 ≠ i := h2
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl h1'
      all_goals try exact absurd rfl h2'
      all_goals try exact fun h => by rcases h with ⟨e, he1, he2⟩; exact G.no_loop e (he1.trans he2.symm)
      · exact hno_ac
      · exact hno_bd
      · exact fun h => hno_ac (G.toPlaneTri.adj_symm h)
      · exact fun h => hno_bd (G.toPlaneTri.adj_symm h)
  obtain ⟨u, _, hu4, _, _⟩ := (G.lemma_cycles_4_5 hC).1 (by simp [C])
  have := hdeg5 u; omega

/-- Helper: on a `PhysPlane` with `deg ≥ 5`, two non-adjacent vertices `v₁ ≠ v₂` have AT MOST 2
darts `d` with `{oppLeft d, oppRight d} = {v₁, v₂}`! -/
lemma PhysPlane.opp_darts_card_le_two (G : PhysPlane D V)
    (hdeg5 : ∀ v : V, 5 ≤ G.deg v) {v₁ v₂ : V} (hv12 : v₁ ≠ v₂) :
    ∃ F : Finset D, F.card ≤ 2 ∧ (∀ d ∈ F, G.T.twin d ∈ F) ∧
      ∀ d : D, (G.toPlaneTri.oppLeft d = v₁ ∨ G.toPlaneTri.oppLeft d = v₂) →
        (G.toPlaneTri.oppRight d = v₁ ∨ G.toPlaneTri.oppRight d = v₂) → d ∈ F := by
  have hdeg4 : ∀ v : V, 4 ≤ G.deg v := fun v => by have := hdeg5 v; omega
  by_cases hex : ∃ d₀ : D,
      (G.toPlaneTri.oppLeft d₀ = v₁ ∨ G.toPlaneTri.oppLeft d₀ = v₂) ∧
      (G.toPlaneTri.oppRight d₀ = v₁ ∨ G.toPlaneTri.oppRight d₀ = v₂)
  · obtain ⟨d₀, hL0, hR0⟩ := hex
    have hne_opp : G.toPlaneTri.oppLeft d₀ ≠ G.toPlaneTri.oppRight d₀ := G.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 d₀
    have hno_adj : ¬ G.toPlaneTri.adj v₁ v₂ := by
      have h := G.toSimplePlaneTri.not_adj_oppLeft_oppRight hdeg4 d₀
      rcases hL0 with h1 | h1 <;> rcases hR0 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_opp
      · rwa [h1, h2] at h
      · rw [h1, h2] at h; exact fun hadj => h (G.toPlaneTri.adj_symm hadj)
      · exact absurd (h1.trans h2.symm) hne_opp
    refine ⟨{d₀, G.T.twin d₀}, Finset.card_le_two, fun d hd => ?_, fun d hLd hRd => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (G.T.twin_invol d₀)
    · -- Show `{vert d, head d} = {vert d₀, head d₀}` via `lemma_common_neighbors`!
      have hadj_opp : ∀ e : D,
          (G.toPlaneTri.oppLeft e = v₁ ∨ G.toPlaneTri.oppLeft e = v₂) →
          (G.toPlaneTri.oppRight e = v₁ ∨ G.toPlaneTri.oppRight e = v₂) →
          G.toPlaneTri.adj v₁ (G.T.vert e) ∧ G.toPlaneTri.adj v₂ (G.T.vert e) ∧
          G.toPlaneTri.adj v₁ (G.T.head e) ∧ G.toPlaneTri.adj v₂ (G.T.head e) := by
        intro e hLe hRe
        have hne_e := G.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 e
        have hveL : G.toPlaneTri.adj (G.toPlaneTri.oppLeft e) (G.T.vert e) := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft e)
        have hheL : G.toPlaneTri.adj (G.toPlaneTri.oppLeft e) (G.T.head e) := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppLeft e)
        have hveR : G.toPlaneTri.adj (G.toPlaneTri.oppRight e) (G.T.vert e) := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppRight e)
        have hheR : G.toPlaneTri.adj (G.toPlaneTri.oppRight e) (G.T.head e) := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppRight e)
        rcases hLe with h1 | h1 <;> rcases hRe with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_e
        · rw [h1] at hveL hheL; rw [h2] at hveR hheR; exact ⟨hveL, hveR, hheL, hheR⟩
        · rw [h1] at hveL hheL; rw [h2] at hveR hheR; exact ⟨hveR, hveL, hheR, hheL⟩
        · exact absurd (h1.trans h2.symm) hne_e
      have h0 := hadj_opp d₀ hL0 hR0
      have hd' := hadj_opp d hLd hRd
      -- Build the finite set `S` of common neighbors of `v₁, v₂` using `rotV` around `v₁`:
      let nbrs1 : Finset V := (Finset.range (G.deg v₁)).image (fun i => G.T.head (G.T.rotV^[i] (G.exists_dart v₁).choose))
      let S : Finset V := nbrs1.filter (fun w => G.toPlaneTri.adj v₂ w)
      have hS_iff : ∀ w : V, w ∈ S ↔ G.toPlaneTri.adj v₁ w ∧ G.toPlaneTri.adj v₂ w := by
        intro w; simp only [S, nbrs1, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨i, _, rfl⟩, h2⟩
          refine ⟨⟨G.T.rotV^[i] (G.exists_dart v₁).choose, ?_, rfl⟩, h2⟩
          have hv_iter : ∀ n : ℕ, G.T.vert (G.T.rotV^[n] (G.exists_dart v₁).choose) = v₁ := fun n => by
            induction n with | zero => exact (G.exists_dart v₁).choose_spec | succ m ih =>
              rw [Function.iterate_succ_apply']; unfold DartTri.rotV; change G.T.head (G.T.prevF _) = v₁
              unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]; exact ih
          exact hv_iter i
        · rintro ⟨⟨e, he1, he2⟩, h2⟩
          obtain ⟨i, hi, hieq⟩ := G.rotV_trans (G.exists_dart v₁).choose e ((G.exists_dart v₁).choose_spec.trans he1.symm)
          rw [(G.exists_dart v₁).choose_spec] at hi
          exact ⟨⟨i, hi, by rw [hieq]; exact he2⟩, h2⟩
      obtain ⟨hS3, _, hScard3⟩ := G.lemma_common_neighbors hv12 hno_adj S hS_iff
      have hS_le2 : S.card ≤ 2 := by
        by_contra hgt; have h3 : S.card = 3 := by omega
        obtain ⟨_, m, _, _, _, _, _, hm4, _, _, _⟩ := hScard3 h3
        have := hdeg5 m; omega
      have hne0 : G.T.vert d₀ ≠ G.T.head d₀ := G.no_loop d₀
      have hsub0 : ({G.T.vert d₀, G.T.head d₀} : Finset V) ⊆ S := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [hS_iff]; rcases hw with rfl | rfl; exact ⟨h0.1, h0.2.1⟩; exact ⟨h0.2.2.1, h0.2.2.2⟩
      have hSeq : S = {G.T.vert d₀, G.T.head d₀} :=
        (Finset.eq_of_subset_of_card_le hsub0 (by rw [Finset.card_pair hne0]; exact hS_le2)).symm
      have hv_in : G.T.vert d ∈ ({G.T.vert d₀, G.T.head d₀} : Finset V) := by
        rw [← hSeq, hS_iff]; exact ⟨hd'.1, hd'.2.1⟩
      have hh_in : G.T.head d ∈ ({G.T.vert d₀, G.T.head d₀} : Finset V) := by
        rw [← hSeq, hS_iff]; exact ⟨hd'.2.2.1, hd'.2.2.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in hh_in ⊢
      rcases hv_in with hv1 | hv2 <;> rcases hh_in with hh1 | hh2
      · exact absurd (hv1.trans hh1.symm) (G.no_loop d)
      · exact Or.inl (G.no_parallel d d₀ hv1 hh2)
      · exact Or.inr (G.no_parallel d (G.T.twin d₀) hv2 (hh1.trans (by unfold DartTri.head; rw [G.T.twin_invol])))
      · exact absurd (hv2.trans hh2.symm) (G.no_loop d)
  · refine ⟨∅, by simp, by simp, fun d hL hR => absurd ⟨d, hL, hR⟩ hex⟩

set_option maxHeartbeats 600000 in
/-- **Core Weight Reduction for Lemma 6.3 (`nopair`)**: on any `PhysPlane` with 4 exceptional
vertices `{u₁, u₂, v₁, v₂}` of degrees `(7, 7, 5, 5)` and NO `(7, 5)` edge:
1. `u₁ ~ u₂` MUST be adjacent;
2. There MUST exist a dart `d_xy` with `oppLeft d_xy = v₁`, `oppRight d_xy = v₂` (so `x = vert d_xy`,
   `y = head d_xy` are regular `deg 6` vertices);
3. At least one of `{x, y}` is adjacent to `{u₁, u₂}`;
4. Neither `x` nor `y` is adjacent to BOTH `u₁, u₂`, neither `u₁` nor `u₂` is adjacent to BOTH `x, y`,
   and `(adj x u₁ ∧ adj y u₂)` (resp. `(adj x u₂ ∧ adj y u₁)`) is IMPOSSIBLE! -/
theorem nopair_weight_reduction (G : PhysPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (hno_pair : ∀ u ∈ ({u₁, u₂} : Finset V), ∀ v ∈ ({v₁, v₂} : Finset V), ¬ G.toPlaneTri.adj u v) :
    G.toPlaneTri.adj u₁ u₂ ∧
    ∃ d_xy : D,
      G.toPlaneTri.oppLeft d_xy = v₁ ∧ G.toPlaneTri.oppRight d_xy = v₂ ∧
      let x := G.T.vert d_xy
      let y := G.T.head d_xy
      (G.toPlaneTri.adj x u₁ ∨ G.toPlaneTri.adj x u₂ ∨ G.toPlaneTri.adj y u₁ ∨ G.toPlaneTri.adj y u₂) ∧
      ¬ (G.toPlaneTri.adj x u₁ ∧ G.toPlaneTri.adj x u₂) ∧
      ¬ (G.toPlaneTri.adj y u₁ ∧ G.toPlaneTri.adj y u₂) ∧
      ¬ (G.toPlaneTri.adj x u₁ ∧ G.toPlaneTri.adj y u₁) ∧
      ¬ (G.toPlaneTri.adj x u₂ ∧ G.toPlaneTri.adj y u₂) ∧
      ¬ (G.toPlaneTri.adj x u₁ ∧ G.toPlaneTri.adj y u₂) ∧
      ¬ (G.toPlaneTri.adj x u₂ ∧ G.toPlaneTri.adj y u₁) := by
  have hdeg5 : ∀ w : V, 5 ≤ G.deg w := fun w => by
    by_cases h6 : G.deg w = 6; · omega
    rcases honly w h6 with rfl | rfl | rfl | rfl <;> omega
  have hdeg4 : ∀ w : V, 4 ≤ G.deg w := fun w => by have := hdeg5 w; omega
  have huv_ne : ∀ u ∈ ({u₁, u₂} : Finset V), ∀ v ∈ ({v₁, v₂} : Finset V), u ≠ v := by
    intro u hu v hv heq; subst heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with h | h <;> (try rw [h] at hdu1) <;> (try rw [h] at hdu2) <;> omega
  -- Step 1: apply `weight_ineq` with `a = (1, 1, -1, -1)`!
  -- If `¬ adj u₁ u₂` OR `¬ (∃ d_xy, oppLeft d_xy = v₁ ∧ oppRight d_xy = v₂)`, then `F_bad.card ≤ 2`, contradiction!
  let a0 : V → ℝ := fun w => if w = u₁ ∨ w = u₂ then 1 else if w = v₁ ∨ w = v₂ then -1 else 0
  have ha0_sigma : G.toPlaneTri.sigma a0 = 4 := by
    let S4 : Finset V := {u₁, u₂, v₁, v₂}
    have hsum_eq : G.toPlaneTri.sigma a0 = ∑ w ∈ S4, a0 w * (G.toPlaneTri.defc w : ℝ) := by
      rw [G.toPlaneTri.sigma_eq_sum_of_supp_sub a0 (Finset.subset_union_left (s₂ := S4))]
      symm; refine Finset.sum_subset Finset.subset_union_right fun w _ hnot => ?_
      have h6 : G.deg w = 6 := by
        by_contra hne; rcases honly w hne with rfl | rfl | rfl | rfl <;> exact hnot (by simp [S4])
      simp [PlaneTri.defc, h6]
    rw [hsum_eq]
    have h1 : u₁ ∉ ({u₂, v₁, v₂} : Finset V) := by
      simp [hu12, huv_ne u₁ (by simp) v₁ (by simp), huv_ne u₁ (by simp) v₂ (by simp)]
    have h2 : u₂ ∉ ({v₁, v₂} : Finset V) := by
      simp [huv_ne u₂ (by simp) v₁ (by simp), huv_ne u₂ (by simp) v₂ (by simp)]
    have h3 : v₁ ∉ ({v₂} : Finset V) := by simp [hv12]
    simp only [S4, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    have hu1_v1 : u₁ ≠ v₁ := huv_ne u₁ (by simp) v₁ (by simp)
    have hu1_v2 : u₁ ≠ v₂ := huv_ne u₁ (by simp) v₂ (by simp)
    have hu2_v1 : u₂ ≠ v₁ := huv_ne u₂ (by simp) v₁ (by simp)
    have hu2_v2 : u₂ ≠ v₂ := huv_ne u₂ (by simp) v₂ (by simp)
    simp only [a0, PlaneTri.defc, hdu1, hdu2, hdv1, hdv2, hu1_v1.symm, hu1_v2.symm, hu2_v1.symm, hu2_v2.symm,
      true_or, or_true, false_or, or_false, ↓reduceIte]
    norm_num
  have ha0_face : ∀ d : D, G.toPlaneTri.faceExpr a0 d ≤ 2 := by
    intro d; unfold PlaneTri.faceExpr
    set p := G.T.vert d; set q := G.T.head d; set r := G.toPlaneTri.oppLeft d
    have hpq : G.toPlaneTri.adj p q := ⟨d, rfl, rfl⟩
    have hqr : G.toPlaneTri.adj q r := G.toPlaneTri.adj_head_oppLeft d
    have hrp : G.toPlaneTri.adj r p := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft d)
    have hno : ∀ x y : V, G.toPlaneTri.adj x y → (x = u₁ ∨ x = u₂) → ¬ (y = v₁ ∨ y = v₂) := fun x y hadj hx hy =>
      hno_pair x (by rcases hx with rfl | rfl <;> simp) y (by rcases hy with rfl | rfl <;> simp) hadj
    dsimp only [a0]
    by_cases hp : p = u₁ ∨ p = u₂
    · have hq := hno p q hpq hp; have hr := hno p r (G.toPlaneTri.adj_symm hrp) hp
      simp only [hp, hq, hr, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases hq : q = u₁ ∨ q = u₂
      · have hpv := hno q p (G.toPlaneTri.adj_symm hpq) hq; have hr := hno q r hqr hq
        simp only [hp, hq, hpv, hr, ↓reduceIte]; split_ifs <;> norm_num
      · by_cases hr : r = u₁ ∨ r = u₂
        · have hpv := hno r p hrp hr; have hqv := hno r q (G.toPlaneTri.adj_symm hqr) hr
          simp only [hp, hq, hr, hpv, hqv, ↓reduceIte]; norm_num
        · simp only [hp, hq, hr, ↓reduceIte]; split_ifs <;> norm_num
  have ha0_wall : ∀ w ∈ G.wallV, max 0 (a0 w - a0 (G.wNext w)) + max 0 (a0 w - a0 (G.wPrev w)) ≤ 12 / 5 := by
    intro w hw
    obtain ⟨dw, hdw_v, hdw_p, hdw_n, _, _⟩ := G.wall_three_sectors w hw
    have hadj_p : G.toPlaneTri.adj w (G.wPrev w) := ⟨dw, hdw_v, hdw_p⟩
    have hadj_n : G.toPlaneTri.adj w (G.wNext w) := by
      refine ⟨G.T.rotV^[3] dw, ?_, hdw_n⟩
      have hv_iter : ∀ n : ℕ, G.T.vert (G.T.rotV^[n] dw) = w := fun n => by
        induction n with | zero => exact hdw_v | succ m ih =>
          rw [Function.iterate_succ_apply']; unfold DartTri.rotV; change G.T.head (G.T.prevF _) = w
          unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]; exact ih
      exact hv_iter 3
    dsimp only [a0]
    by_cases hwu : w = u₁ ∨ w = u₂
    · have hnp : ¬ (G.wPrev w = v₁ ∨ G.wPrev w = v₂) := fun h =>
        hno_pair w (by rcases hwu with rfl | rfl <;> simp) (G.wPrev w) (by rcases h with h | h <;> simp [h]) hadj_p
      have hnn : ¬ (G.wNext w = v₁ ∨ G.wNext w = v₂) := fun h =>
        hno_pair w (by rcases hwu with rfl | rfl <;> simp) (G.wNext w) (by rcases h with h | h <;> simp [h]) hadj_n
      simp only [hwu, hnp, hnn, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hwu, ↓reduceIte]; split_ifs <;> norm_num
  have ha0_edge_bad : ∀ d : D, ¬ (G.toPlaneTri.edgeExpr a0 d ≤ 1) →
      ((G.T.vert d = u₁ ∧ G.T.head d = u₂) ∨ (G.T.vert d = u₂ ∧ G.T.head d = u₁)) ∨
      ((G.toPlaneTri.oppLeft d = v₁ ∨ G.toPlaneTri.oppLeft d = v₂) ∧
       (G.toPlaneTri.oppRight d = v₁ ∨ G.toPlaneTri.oppRight d = v₂)) := by
    intro d hbad; by_contra hnot; push Not at hnot
    apply hbad; unfold PlaneTri.edgeExpr
    set p := G.T.vert d; set q := G.T.head d; set l := G.toPlaneTri.oppLeft d; set r := G.toPlaneTri.oppRight d
    have hpq : G.toPlaneTri.adj p q := ⟨d, rfl, rfl⟩
    have hpl : G.toPlaneTri.adj p l := G.toPlaneTri.adj_vert_oppLeft d
    have hql : G.toPlaneTri.adj q l := G.toPlaneTri.adj_head_oppLeft d
    have hpr : G.toPlaneTri.adj p r := G.toPlaneTri.adj_vert_oppRight d
    have hqr : G.toPlaneTri.adj q r := G.toPlaneTri.adj_head_oppRight d
    have hno : ∀ x y : V, G.toPlaneTri.adj x y → (x = u₁ ∨ x = u₂) → ¬ (y = v₁ ∨ y = v₂) := fun x y hadj hx hy =>
      hno_pair x (by rcases hx with rfl | rfl <;> simp) y (by rcases hy with rfl | rfl <;> simp) hadj
    dsimp only [a0]
    by_cases hp : p = u₁ ∨ p = u₂
    · have hq : ¬ (q = u₁ ∨ q = u₂) := by
        intro hq; rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
        · exact G.no_loop d (hp1.trans hq1.symm)
        · exact hnot.1.1 hp1 hq2
        · exact hnot.1.2 hp2 hq1
        · exact G.no_loop d (hp2.trans hq2.symm)
      have hqv := hno p q hpq hp; have hlv := hno p l hpl hp; have hrv := hno p r hpr hp
      simp only [hp, hq, hqv, hlv, hrv, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases hq : q = u₁ ∨ q = u₂
      · have hpv := hno q p (G.toPlaneTri.adj_symm hpq) hq; have hlv := hno q l hql hq; have hrv := hno q r hqr hq
        simp only [hp, hq, hpv, hlv, hrv, ↓reduceIte]; split_ifs <;> norm_num
      · by_cases hlv : l = v₁ ∨ l = v₂
        · have hrv : ¬ (r = v₁ ∨ r = v₂) := fun h => by
            have ⟨h1, h2⟩ := hnot.2 hlv; rcases h with h | h; exact h1 h; exact h2 h
          simp only [hp, hq, hlv, hrv, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hp, hq, hlv, ↓reduceIte]; split_ifs <;> norm_num
  -- Hence BOTH `adj u₁ u₂` AND `∃ d_xy, oppLeft d_xy = v₁ ∧ oppRight d_xy = v₂` MUST hold!
  obtain ⟨F_opp, hFopp_card, hFopp_tw, hFopp_cov⟩ := G.opp_darts_card_le_two hdeg5 hv12
  have hadj12 : G.toPlaneTri.adj u₁ u₂ := by
    by_contra hno12
    have hedge : ∀ d : D, d ∉ F_opp → G.toPlaneTri.edgeExpr a0 d ≤ 1 := by
      intro d hd; by_contra hbad
      rcases ha0_edge_bad d hbad with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact hno12 ⟨d, h1, h2⟩
      · exact hno12 (G.toPlaneTri.adj_symm ⟨d, h1, h2⟩)
      · exact hd (hFopp_cov d h1 h2)
    have hineq := G.weight_ineq a0 F_opp hFopp_tw ha0_face hedge ha0_wall
    rw [ha0_sigma] at hineq
    have hle : (F_opp.card : ℝ) ≤ 2 := by exact_mod_cast hFopp_card
    linarith
  obtain ⟨e12, he12_v, he12_h⟩ := hadj12
  have hex_opp : ∃ d_xy : D, G.toPlaneTri.oppLeft d_xy = v₁ ∧ G.toPlaneTri.oppRight d_xy = v₂ := by
    by_contra hno_opp
    let F12 : Finset D := {e12, G.T.twin e12}
    have hF12_tw : ∀ d ∈ F12, G.T.twin d ∈ F12 := fun d hd => by
      simp only [F12, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl; exact Or.inr rfl; exact Or.inl (G.T.twin_invol e12)
    have hedge : ∀ d : D, d ∉ F12 → G.toPlaneTri.edgeExpr a0 d ≤ 1 := by
      intro d hd; by_contra hbad
      rcases ha0_edge_bad d hbad with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact hd (Finset.mem_insert.mpr (Or.inl (G.no_parallel d e12 (h1.trans he12_v.symm) (h2.trans he12_h.symm))))
      · exact hd (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (G.no_parallel d (G.T.twin e12) (h1.trans he12_h.symm) (h2.trans (by unfold DartTri.head; rw [G.T.twin_invol]; exact he12_v.symm)))))
      · have hne_opp := G.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 d
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hne_opp (h1.trans h2.symm)
        · exact hno_opp ⟨d, h1, h2⟩
        · refine hno_opp ⟨G.T.twin d, ?_, ?_⟩
          · exact h2
          · unfold PlaneTri.oppRight; rw [G.T.twin_invol]; exact h1
        · exact hne_opp (h1.trans h2.symm)
    have hineq := G.weight_ineq a0 F12 hF12_tw ha0_face hedge ha0_wall
    rw [ha0_sigma] at hineq
    have hle : (F12.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_two : F12.card ≤ 2)
    linarith
  obtain ⟨d_xy, hL_xy, hR_xy⟩ := hex_opp
  set x := G.T.vert d_xy; set y := G.T.head d_xy
  have hxy_adj : G.toPlaneTri.adj x y := ⟨d_xy, rfl, rfl⟩
  have hxy_ne : x ≠ y := G.no_loop d_xy
  have hxv1 : G.toPlaneTri.adj x v₁ := hL_xy ▸ G.toPlaneTri.adj_vert_oppLeft d_xy
  have hxv2 : G.toPlaneTri.adj x v₂ := hR_xy ▸ G.toPlaneTri.adj_vert_oppRight d_xy
  have hyv1 : G.toPlaneTri.adj y v₁ := hL_xy ▸ G.toPlaneTri.adj_head_oppLeft d_xy
  have hyv2 : G.toPlaneTri.adj y v₂ := hR_xy ▸ G.toPlaneTri.adj_head_oppRight d_xy
  -- `x, y` are distinct from `{u₁, u₂, v₁, v₂}` and have `deg x = deg y = 6`:
  have hxu1 : x ≠ u₁ := fun h => hno_pair u₁ (by simp) v₁ (by simp) (h ▸ hxv1)
  have hxu2 : x ≠ u₂ := fun h => hno_pair u₂ (by simp) v₁ (by simp) (h ▸ hxv1)
  have hxv1_ne : x ≠ v₁ := fun h => by rcases hxv1 with ⟨e, h1, h2⟩; exact G.no_loop e (h1.trans (h.trans h2.symm))
  have hxv2_ne : x ≠ v₂ := fun h => by rcases hxv2 with ⟨e, h1, h2⟩; exact G.no_loop e (h1.trans (h.trans h2.symm))
  have hyu1 : y ≠ u₁ := fun h => hno_pair u₁ (by simp) v₁ (by simp) (h ▸ hyv1)
  have hyu2 : y ≠ u₂ := fun h => hno_pair u₂ (by simp) v₁ (by simp) (h ▸ hyv1)
  have hyv1_ne : y ≠ v₁ := fun h => by rcases hyv1 with ⟨e, h1, h2⟩; exact G.no_loop e (h1.trans (h.trans h2.symm))
  have hyv2_ne : y ≠ v₂ := fun h => by rcases hyv2 with ⟨e, h1, h2⟩; exact G.no_loop e (h1.trans (h.trans h2.symm))
  have hdx : G.deg x = 6 := by by_contra h; rcases honly x h with h | h | h | h <;> contradiction
  have hdy : G.deg y = 6 := by by_contra h; rcases honly y h with h | h | h | h <;> contradiction
  -- Neither `u₁` nor `u₂` is adjacent to BOTH `x` and `y` (by `common_nbr_of_adj_eq_opp` on `d_xy`):
  have hno_u1_xy : ¬ (G.toPlaneTri.adj x u₁ ∧ G.toPlaneTri.adj y u₁) := fun ⟨h1, h2⟩ => by
    rcases G.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d_xy) rfl rfl h1 h2 with h | h
    · exact huv_ne u₁ (by simp) v₁ (by simp) (h.trans hL_xy)
    · exact huv_ne u₁ (by simp) v₂ (by simp) (h.trans hR_xy)
  have hno_u2_xy : ¬ (G.toPlaneTri.adj x u₂ ∧ G.toPlaneTri.adj y u₂) := fun ⟨h1, h2⟩ => by
    rcases G.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d_xy) rfl rfl h1 h2 with h | h
    · exact huv_ne u₂ (by simp) v₁ (by simp) (h.trans hL_xy)
    · exact huv_ne u₂ (by simp) v₂ (by simp) (h.trans hR_xy)
  -- Neither `x` nor `y` is adjacent to BOTH `u₁` and `u₂` (around `x` of `deg 6`, `v₁-y-v₂` leaves at most 1 non-nbr of `{v₁, v₂}`):
  have hno_both_u : ∀ (z : V) (dz : D) (va vb : V), G.deg z = 6 → G.T.vert dz = z →
      va ∈ ({v₁, v₂} : Finset V) → vb ∈ ({v₁, v₂} : Finset V) →
      G.toPlaneTri.oppLeft dz = va → G.toPlaneTri.oppRight dz = vb →
      ¬ (G.toPlaneTri.adj z u₁ ∧ G.toPlaneTri.adj z u₂) := by
    intro z dz va vb hdz hdz_v hva hvb hdzL hdzR ⟨hzu1, hzu2⟩
    have hget : ∀ u : V, (u = u₁ ∨ u = u₂) → G.toPlaneTri.adj z u → u = G.T.head (G.T.rotV^[3] dz) := by
      intro u hu ⟨e, he1, he2⟩
      obtain ⟨i, hi, hieq⟩ := G.rotV_trans dz e (hdz_v.trans he1.symm)
      rw [hdz_v, hdz] at hi
      have h0_va : G.T.head (G.T.rotV dz) = va := by
        unfold DartTri.rotV DartTri.head; rw [G.T.twin_invol]; exact hdzL
      have h5_vb : G.T.head (G.T.rotV^[5] dz) = vb := by
        have h6 : G.T.rotV^[6] dz = dz := by rw [← hdz, ← hdz_v]; exact G.rotV_pow_deg dz
        have hstep : G.T.rotV (G.T.rotV^[5] dz) = dz := h6
        have hinv : G.T.rotV^[5] dz = G.T.rotVInv dz := by
          have := congrArg G.T.rotVInv hstep; rwa [G.T.rotVInv_rotV] at this
        rw [hinv]; unfold DartTri.rotVInv DartTri.head; rw [← G.T.vert_nextF]; exact hdzR
      have hadj_consec : ∀ k : ℕ, G.toPlaneTri.adj (G.T.head (G.T.rotV^[k] dz)) (G.T.head (G.T.rotV^[k + 1] dz)) := by
        intro k
        set ek := G.T.rotV^[k] dz
        refine ⟨G.T.nextF ek, G.T.vert_nextF ek, ?_⟩
        rw [Function.iterate_succ_apply']
        unfold DartTri.rotV DartTri.head; rw [G.T.twin_invol, ← G.T.vert_nextF]; rfl
      have hno_u_v : ∀ v ∈ ({v₁, v₂} : Finset V), ¬ G.toPlaneTri.adj u v := fun v hv =>
        hno_pair u (by rcases hu with rfl | rfl <;> simp) v hv
      have hu_ne_v : ∀ v ∈ ({v₁, v₂} : Finset V), u ≠ v := fun v hv =>
        huv_ne u (by rcases hu with rfl | rfl <;> simp) v hv
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; rw [Function.iterate_zero, id_eq] at hieq
        have h01 := hadj_consec 0
        change G.toPlaneTri.adj (G.T.head dz) (G.T.head (G.T.rotV dz)) at h01
        rw [h0_va, hieq, he2] at h01; exact hno_u_v va hva h01
      · exfalso; rw [Function.iterate_one] at hieq; rw [← he2, ← hieq, h0_va] at hu_ne_v
        exact hu_ne_v va hva rfl
      · exfalso
        have h12 := hadj_consec 1
        change G.toPlaneTri.adj (G.T.head (G.T.rotV dz)) (G.T.head (G.T.rotV^[2] dz)) at h12
        rw [h0_va, hieq, he2] at h12; exact hno_u_v va hva (G.toPlaneTri.adj_symm h12)
      · rw [← he2, ← hieq]
      · exfalso
        have h45 := hadj_consec 4
        rw [h5_vb, hieq, he2] at h45; exact hno_u_v vb hvb h45
      · exfalso; rw [← he2, ← hieq, h5_vb] at hu_ne_v
        exact hu_ne_v vb hvb rfl
    exact hu12 ((hget u₁ (Or.inl rfl) hzu1).trans (hget u₂ (Or.inr rfl) hzu2).symm)
  have hno_x_u12 : ¬ (G.toPlaneTri.adj x u₁ ∧ G.toPlaneTri.adj x u₂) :=
    hno_both_u x d_xy v₁ v₂ hdx rfl (by simp) (by simp) hL_xy hR_xy
  have hno_y_u12 : ¬ (G.toPlaneTri.adj y u₁ ∧ G.toPlaneTri.adj y u₂) :=
    hno_both_u y (G.T.twin d_xy) v₂ v₁ hdy rfl (by simp) (by simp) hR_xy (by unfold PlaneTri.oppRight; rw [G.T.twin_invol]; exact hL_xy)
  -- Neither `(x ~ u₁ ∧ y ~ u₂)` nor `(x ~ u₂ ∧ y ~ u₁)` (would form a chordless 4-cycle `[u₁, u₂, y, x]`!):
  have hno_cross1 : ¬ (G.toPlaneTri.adj x u₁ ∧ G.toPlaneTri.adj y u₂) := fun ⟨h1, h2⟩ =>
    G.no_chordless_four_cycle_of_deg_ge_five hdeg5 hu12 hyu1.symm hxu1.symm hyu2.symm hxu2.symm hxy_ne.symm
      ⟨e12, he12_v, he12_h⟩ (G.toPlaneTri.adj_symm h2) (G.toPlaneTri.adj_symm hxy_adj) h1
      (fun h => hno_u1_xy ⟨h1, G.toPlaneTri.adj_symm h⟩) (fun h => hno_u2_xy ⟨G.toPlaneTri.adj_symm h, h2⟩)
  have hno_cross2 : ¬ (G.toPlaneTri.adj x u₂ ∧ G.toPlaneTri.adj y u₁) := fun ⟨h1, h2⟩ =>
    G.no_chordless_four_cycle_of_deg_ge_five hdeg5 hu12.symm hyu2.symm hxu2.symm hyu1.symm hxu1.symm hxy_ne.symm
      (G.toPlaneTri.adj_symm ⟨e12, he12_v, he12_h⟩) (G.toPlaneTri.adj_symm h2) (G.toPlaneTri.adj_symm hxy_adj) h1
      (fun h => hno_u2_xy ⟨h1, G.toPlaneTri.adj_symm h⟩) (fun h => hno_u1_xy ⟨G.toPlaneTri.adj_symm h, h2⟩)
  -- Finally, if NO edge connects `{x, y}` to `{u₁, u₂}`, `a1` with `a1(x) = a1(y) = -1/2` gives `240 < 230`!
  have hex_edge : G.toPlaneTri.adj x u₁ ∨ G.toPlaneTri.adj x u₂ ∨ G.toPlaneTri.adj y u₁ ∨ G.toPlaneTri.adj y u₂ := by
    by_contra hno_xy_u; push Not at hno_xy_u
    let a1 : V → ℝ := fun w =>
      if w = u₁ ∨ w = u₂ then 1 else if w = v₁ ∨ w = v₂ then -1 else if w = x ∨ w = y then -1 / 2 else 0
    have ha1_sigma : G.toPlaneTri.sigma a1 = 4 := by
      let S4 : Finset V := {u₁, u₂, v₁, v₂}
      have hsum_eq : G.toPlaneTri.sigma a1 = ∑ w ∈ S4, a1 w * (G.toPlaneTri.defc w : ℝ) := by
        rw [G.toPlaneTri.sigma_eq_sum_of_supp_sub a1 (Finset.subset_union_left (s₂ := S4))]
        symm; refine Finset.sum_subset Finset.subset_union_right fun w _ hnot => ?_
        have h6 : G.deg w = 6 := by
          by_contra hne; rcases honly w hne with rfl | rfl | rfl | rfl <;> exact hnot (by simp [S4])
        simp [PlaneTri.defc, h6]
      rw [hsum_eq]
      have h1 : u₁ ∉ ({u₂, v₁, v₂} : Finset V) := by
        simp [hu12, huv_ne u₁ (by simp) v₁ (by simp), huv_ne u₁ (by simp) v₂ (by simp)]
      have h2 : u₂ ∉ ({v₁, v₂} : Finset V) := by
        simp [huv_ne u₂ (by simp) v₁ (by simp), huv_ne u₂ (by simp) v₂ (by simp)]
      have h3 : v₁ ∉ ({v₂} : Finset V) := by simp [hv12]
      simp only [S4, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      have hu1_v1 : u₁ ≠ v₁ := huv_ne u₁ (by simp) v₁ (by simp)
      have hu1_v2 : u₁ ≠ v₂ := huv_ne u₁ (by simp) v₂ (by simp)
      have hu2_v1 : u₂ ≠ v₁ := huv_ne u₂ (by simp) v₁ (by simp)
      have hu2_v2 : u₂ ≠ v₂ := huv_ne u₂ (by simp) v₂ (by simp)
      simp only [a1, PlaneTri.defc, hdu1, hdu2, hdv1, hdv2, hu1_v1.symm, hu1_v2.symm, hu2_v1.symm, hu2_v2.symm,
        true_or, or_true, false_or, or_false, ↓reduceIte]
      norm_num
    have hno_u_vxy : ∀ u w : V, G.toPlaneTri.adj u w → (u = u₁ ∨ u = u₂) → ¬ (w = v₁ ∨ w = v₂) ∧ ¬ (w = x ∨ w = y) := by
      intro u w hadj hu; constructor
      · intro hw; exact hno_pair u (by rcases hu with rfl | rfl <;> simp) w (by rcases hw with rfl | rfl <;> simp) hadj
      · intro hw; rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
        · exact hno_xy_u.1 (G.toPlaneTri.adj_symm hadj)
        · exact hno_xy_u.2.2.1 (G.toPlaneTri.adj_symm hadj)
        · exact hno_xy_u.2.1 (G.toPlaneTri.adj_symm hadj)
        · exact hno_xy_u.2.2.2 (G.toPlaneTri.adj_symm hadj)
    have ha1_face : ∀ d : D, G.toPlaneTri.faceExpr a1 d ≤ 2 := by
      intro d; unfold PlaneTri.faceExpr
      set p := G.T.vert d; set q := G.T.head d; set r := G.toPlaneTri.oppLeft d
      have hpq : G.toPlaneTri.adj p q := ⟨d, rfl, rfl⟩
      have hqr : G.toPlaneTri.adj q r := G.toPlaneTri.adj_head_oppLeft d
      have hrp : G.toPlaneTri.adj r p := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft d)
      dsimp only [a1]
      by_cases hp : p = u₁ ∨ p = u₂
      · obtain ⟨hq1, hq2⟩ := hno_u_vxy p q hpq hp
        obtain ⟨hr1, hr2⟩ := hno_u_vxy p r (G.toPlaneTri.adj_symm hrp) hp
        simp only [hp, hq1, hq2, hr1, hr2, ↓reduceIte]; split_ifs <;> norm_num
      · by_cases hq : q = u₁ ∨ q = u₂
        · obtain ⟨hp1, hp2⟩ := hno_u_vxy q p (G.toPlaneTri.adj_symm hpq) hq
          obtain ⟨hr1, hr2⟩ := hno_u_vxy q r hqr hq
          simp only [hp, hq, hp1, hp2, hr1, hr2, ↓reduceIte]; split_ifs <;> norm_num
        · by_cases hr : r = u₁ ∨ r = u₂
          · obtain ⟨hp1, hp2⟩ := hno_u_vxy r p hrp hr
            obtain ⟨hq1, hq2⟩ := hno_u_vxy r q (G.toPlaneTri.adj_symm hqr) hr
            simp only [hp, hq, hr, hp1, hp2, hq1, hq2, ↓reduceIte]; norm_num
          · simp only [hp, hq, hr, ↓reduceIte]; split_ifs <;> norm_num
    have ha1_wall : ∀ w ∈ G.wallV, max 0 (a1 w - a1 (G.wNext w)) + max 0 (a1 w - a1 (G.wPrev w)) ≤ 12 / 5 := by
      intro w hw
      obtain ⟨dw, hdw_v, hdw_p, hdw_n, _, _⟩ := G.wall_three_sectors w hw
      have hadj_p : G.toPlaneTri.adj w (G.wPrev w) := ⟨dw, hdw_v, hdw_p⟩
      have hadj_n : G.toPlaneTri.adj w (G.wNext w) := by
        refine ⟨G.T.rotV^[3] dw, ?_, hdw_n⟩
        have hv_iter : ∀ n : ℕ, G.T.vert (G.T.rotV^[n] dw) = w := fun n => by
          induction n with | zero => exact hdw_v | succ m ih =>
            rw [Function.iterate_succ_apply']; unfold DartTri.rotV; change G.T.head (G.T.prevF _) = w
            unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]; exact ih
        exact hv_iter 3
      dsimp only [a1]
      by_cases hwu : w = u₁ ∨ w = u₂
      · obtain ⟨hp1, hp2⟩ := hno_u_vxy w (G.wPrev w) hadj_p hwu
        obtain ⟨hn1, hn2⟩ := hno_u_vxy w (G.wNext w) hadj_n hwu
        simp only [hwu, hp1, hp2, hn1, hn2, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hwu, ↓reduceIte]; split_ifs <;> norm_num
    let F12 : Finset D := {e12, G.T.twin e12}
    have hF12_tw : ∀ d ∈ F12, G.T.twin d ∈ F12 := fun d hd => by
      simp only [F12, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl; exact Or.inr rfl; exact Or.inl (G.T.twin_invol e12)
    -- Every dart `d` with `{oppLeft d, oppRight d} = {v₁, v₂}` is `d_xy` or `twin d_xy`!
    have hopp_eq_xy : ∀ d : D,
        (G.toPlaneTri.oppLeft d = v₁ ∨ G.toPlaneTri.oppLeft d = v₂) →
        (G.toPlaneTri.oppRight d = v₁ ∨ G.toPlaneTri.oppRight d = v₂) →
        (G.T.vert d = x ∧ G.T.head d = y) ∨ (G.T.vert d = y ∧ G.T.head d = x) := by
      intro d hL hR
      have h1 := hFopp_cov d_xy (Or.inl hL_xy) (Or.inr hR_xy)
      have h2 := hFopp_cov d hL hR
      have hne_dxy : d_xy ≠ G.T.twin d_xy := fun h => G.no_loop d_xy (congrArg G.T.vert h)
      have hsub : ({d_xy, G.T.twin d_xy} : Finset D) ⊆ F_opp := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl; exact h1; exact hFopp_tw d_xy h1
      have hFeq : F_opp = {d_xy, G.T.twin d_xy} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_dxy]; exact hFopp_card)).symm
      rw [hFeq] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, by unfold DartTri.head; rw [G.T.twin_invol]⟩
    -- Every dart `d` with `{oppLeft d, oppRight d} = {v_i, x}` (or `{v_i, y}`) has the other of `{x, y}` as an endpoint!
    have hopp_vx : ∀ d : D, ∀ vi ∈ ({v₁, v₂} : Finset V), ∀ z ∈ ({x, y} : Finset V),
        ((G.toPlaneTri.oppLeft d = vi ∧ G.toPlaneTri.oppRight d = z) ∨
         (G.toPlaneTri.oppLeft d = z ∧ G.toPlaneTri.oppRight d = vi)) →
        (G.T.vert d = x ∨ G.T.vert d = y) ∨ (G.T.head d = x ∨ G.T.head d = y) := by
      intro d vi hvi z hz hor
      -- `vi ~ z` is an edge whose opposite vertices include the other of `{x, y}` AND both `vert d, head d`!
      have h_opps : ∀ (e : D), G.T.vert e = z → G.T.head e = vi →
          (G.T.vert d = G.toPlaneTri.oppLeft e ∨ G.T.vert d = G.toPlaneTri.oppRight e) ∧
          (G.T.head d = G.toPlaneTri.oppLeft e ∨ G.T.head d = G.toPlaneTri.oppRight e) := by
        intro e he1 he2
        have hvd_L : G.toPlaneTri.adj (G.toPlaneTri.oppLeft d) (G.T.vert d) := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft d)
        have hhd_L : G.toPlaneTri.adj (G.toPlaneTri.oppLeft d) (G.T.head d) := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppLeft d)
        have hvd_R : G.toPlaneTri.adj (G.toPlaneTri.oppRight d) (G.T.vert d) := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppRight d)
        have hhd_R : G.toPlaneTri.adj (G.toPlaneTri.oppRight d) (G.T.head d) := G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppRight d)
        have hzv : G.toPlaneTri.adj z (G.T.vert d) ∧ G.toPlaneTri.adj vi (G.T.vert d) ∧
            G.toPlaneTri.adj z (G.T.head d) ∧ G.toPlaneTri.adj vi (G.T.head d) := by
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1] at hvd_L hhd_L; rw [h2] at hvd_R hhd_R; exact ⟨hvd_R, hvd_L, hhd_R, hhd_L⟩
          · rw [h1] at hvd_L hhd_L; rw [h2] at hvd_R hhd_R; exact ⟨hvd_L, hvd_R, hhd_L, hhd_R⟩
        exact ⟨G.toSimplePlaneTri.common_nbr_of_adj_eq_opp he1 he2 hzv.1 hzv.2.1,
               G.toSimplePlaneTri.common_nbr_of_adj_eq_opp he1 he2 hzv.2.2.1 hzv.2.2.2⟩
      have hne_d : G.T.vert d ≠ G.T.head d := G.no_loop d
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvi hz
      rcases hvi with rfl | rfl <;> rcases hz with rfl | rfl
      · obtain ⟨e, he1, he2⟩ := hxv1
        have hy_opp := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp he1 he2 hxy_adj (G.toPlaneTri.adj_symm hyv1)
        obtain ⟨h1, h2⟩ := h_opps e he1 he2
        rcases hy_opp with hy | hy <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        all_goals try exact absurd (h1.trans h2.symm) hne_d
        all_goals try exact Or.inl (Or.inr (h1.trans hy.symm))
        all_goals try exact Or.inr (Or.inr (h2.trans hy.symm))
      · obtain ⟨e, he1, he2⟩ := hyv1
        have hx_opp := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp he1 he2 (G.toPlaneTri.adj_symm hxy_adj) (G.toPlaneTri.adj_symm hxv1)
        obtain ⟨h1, h2⟩ := h_opps e he1 he2
        rcases hx_opp with hx | hx <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        all_goals try exact absurd (h1.trans h2.symm) hne_d
        all_goals try exact Or.inl (Or.inl (h1.trans hx.symm))
        all_goals try exact Or.inr (Or.inl (h2.trans hx.symm))
      · obtain ⟨e, he1, he2⟩ := hxv2
        have hy_opp := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp he1 he2 hxy_adj (G.toPlaneTri.adj_symm hyv2)
        obtain ⟨h1, h2⟩ := h_opps e he1 he2
        rcases hy_opp with hy | hy <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        all_goals try exact absurd (h1.trans h2.symm) hne_d
        all_goals try exact Or.inl (Or.inr (h1.trans hy.symm))
        all_goals try exact Or.inr (Or.inr (h2.trans hy.symm))
      · obtain ⟨e, he1, he2⟩ := hyv2
        have hx_opp := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp he1 he2 (G.toPlaneTri.adj_symm hxy_adj) (G.toPlaneTri.adj_symm hxv2)
        obtain ⟨h1, h2⟩ := h_opps e he1 he2
        rcases hx_opp with hx | hx <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        all_goals try exact absurd (h1.trans h2.symm) hne_d
        all_goals try exact Or.inl (Or.inl (h1.trans hx.symm))
        all_goals try exact Or.inr (Or.inl (h2.trans hx.symm))
    have ha1_edge : ∀ d : D, d ∉ F12 → G.toPlaneTri.edgeExpr a1 d ≤ 1 := by
      intro d hd; unfold PlaneTri.edgeExpr
      set p := G.T.vert d; set q := G.T.head d; set l := G.toPlaneTri.oppLeft d; set r := G.toPlaneTri.oppRight d
      have hpq : G.toPlaneTri.adj p q := ⟨d, rfl, rfl⟩
      have hpl : G.toPlaneTri.adj p l := G.toPlaneTri.adj_vert_oppLeft d
      have hql : G.toPlaneTri.adj q l := G.toPlaneTri.adj_head_oppLeft d
      have hpr : G.toPlaneTri.adj p r := G.toPlaneTri.adj_vert_oppRight d
      have hqr : G.toPlaneTri.adj q r := G.toPlaneTri.adj_head_oppRight d
      have ha1_le0 : ∀ w : V, ¬ (w = u₁ ∨ w = u₂) → a1 w ≤ 0 := fun w hw => by
        dsimp only [a1]; simp only [hw, ↓reduceIte]; split_ifs <;> norm_num
      have ha1_ge_mhalf : ∀ w : V, ¬ (w = v₁ ∨ w = v₂) → -(1 / 2 : ℝ) ≤ a1 w := fun w hw => by
        dsimp only [a1]; by_cases hu : w = u₁ ∨ w = u₂
        · simp only [hu, ↓reduceIte]; norm_num
        · simp only [hu, hw, ↓reduceIte]; split_ifs <;> norm_num
      have ha1_ge0 : ∀ w : V, ¬ (w = v₁ ∨ w = v₂) → ¬ (w = x ∨ w = y) → 0 ≤ a1 w := fun w hw1 hw2 => by
        dsimp only [a1]; by_cases hu : w = u₁ ∨ w = u₂
        · simp only [hu, ↓reduceIte]; norm_num
        · simp only [hu, hw1, hw2, ↓reduceIte]; norm_num
      have ha1_eq_mhalf : ∀ w : V, (w = x ∨ w = y) → a1 w = -(1 / 2 : ℝ) := fun w hw => by
        have h1 : ¬ (w = u₁ ∨ w = u₂) := by rcases hw with rfl | rfl <;> simp [hxu1, hxu2, hyu1, hyu2]
        have h2 : ¬ (w = v₁ ∨ w = v₂) := by rcases hw with rfl | rfl <;> simp [hxv1_ne, hxv2_ne, hyv1_ne, hyv2_ne]
        dsimp only [a1]; simp only [h1, h2, hw, ↓reduceIte]; norm_num
      have ha1_eq_m1 : ∀ w : V, (w = v₁ ∨ w = v₂) → a1 w = -1 := fun w hw => by
        have h1 : ¬ (w = u₁ ∨ w = u₂) := fun hu =>
          huv_ne w (by rcases hu with h | h <;> simp [h]) w (by rcases hw with h | h <;> simp [h]) rfl
        dsimp only [a1]; simp only [h1, hw, ↓reduceIte]
      have ha1_ge_m1 : ∀ w : V, -(1 : ℝ) ≤ a1 w := fun w => by
        dsimp only [a1]; split_ifs <;> norm_num
      by_cases hp : p = u₁ ∨ p = u₂
      · have hq : ¬ (q = u₁ ∨ q = u₂) := by
          intro hq; rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
          · exact G.no_loop d (hp1.trans hq1.symm)
          · exact hd (Finset.mem_insert.mpr (Or.inl (G.no_parallel d e12 (hp1.trans he12_v.symm) (hq2.trans he12_h.symm))))
          · exact hd (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
              (G.no_parallel d (G.T.twin e12) (hp2.trans he12_h.symm) (hq1.trans (by unfold DartTri.head; rw [G.T.twin_invol]; exact he12_v.symm)))))
          · exact G.no_loop d (hp2.trans hq2.symm)
        obtain ⟨hq1, hq2⟩ := hno_u_vxy p q hpq hp
        obtain ⟨hl1, hl2⟩ := hno_u_vxy p l hpl hp
        obtain ⟨hr1, hr2⟩ := hno_u_vxy p r hpr hp
        have hap : a1 p = 1 := by dsimp only [a1]; simp only [hp, ↓reduceIte]
        have haq : a1 q ≤ 0 := ha1_le0 q hq
        have hal : 0 ≤ a1 l := ha1_ge0 l hl1 hl2
        have har : 0 ≤ a1 r := ha1_ge0 r hr1 hr2
        linarith
      · by_cases hq : q = u₁ ∨ q = u₂
        · obtain ⟨hp1, hp2⟩ := hno_u_vxy q p (G.toPlaneTri.adj_symm hpq) hq
          obtain ⟨hl1, hl2⟩ := hno_u_vxy q l hql hq
          obtain ⟨hr1, hr2⟩ := hno_u_vxy q r hqr hq
          have hap : a1 p ≤ 0 := ha1_le0 p hp
          have haq : a1 q = 1 := by dsimp only [a1]; simp only [hq, ↓reduceIte]
          have hal : 0 ≤ a1 l := ha1_ge0 l hl1 hl2
          have har : 0 ≤ a1 r := ha1_ge0 r hr1 hr2
          linarith
        · have hap0 : a1 p ≤ 0 := ha1_le0 p hp
          have haq0 : a1 q ≤ 0 := ha1_le0 q hq
          by_cases hlv : l = v₁ ∨ l = v₂
          · by_cases hrv : r = v₁ ∨ r = v₂
            · have hxy' := hopp_eq_xy d hlv hrv
              have hpx : p = x ∨ p = y := by rcases hxy' with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1
              have hqx : q = x ∨ q = y := by rcases hxy' with ⟨_, h2⟩ | ⟨_, h2⟩; exact Or.inr h2; exact Or.inl h2
              rw [ha1_eq_mhalf p hpx, ha1_eq_mhalf q hqx, ha1_eq_m1 l hlv, ha1_eq_m1 r hrv]; norm_num
            · by_cases hrx : r = x ∨ r = y
              · have h_end := hopp_vx d l (by rcases hlv with h | h <;> simp [h]) r (by rcases hrx with h | h <;> simp [h]) (Or.inl ⟨rfl, rfl⟩)
                have hal := ha1_eq_m1 l hlv
                have har := ha1_eq_mhalf r hrx
                rcases h_end with hpx | hqx
                · have := ha1_eq_mhalf p hpx; linarith
                · have := ha1_eq_mhalf q hqx; linarith
              · have hal := ha1_ge_m1 l; have har := ha1_ge0 r hrv hrx; linarith
          · by_cases hrv : r = v₁ ∨ r = v₂
            · by_cases hlx : l = x ∨ l = y
              · have h_end := hopp_vx d r (by rcases hrv with h | h <;> simp [h]) l (by rcases hlx with h | h <;> simp [h]) (Or.inr ⟨rfl, rfl⟩)
                have har := ha1_eq_m1 r hrv
                have hal := ha1_eq_mhalf l hlx
                rcases h_end with hpx | hqx
                · have := ha1_eq_mhalf p hpx; linarith
                · have := ha1_eq_mhalf q hqx; linarith
              · have har := ha1_ge_m1 r; have hal := ha1_ge0 l hlv hlx; linarith
            · have hal := ha1_ge_mhalf l hlv; have har := ha1_ge_mhalf r hrv; linarith
    have hineq := G.weight_ineq a1 F12 hF12_tw ha1_face ha1_edge ha1_wall
    rw [ha1_sigma] at hineq
    have hle : (F12.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_two : F12.card ≤ 2)
    linarith
  exact ⟨⟨e12, he12_v, he12_h⟩, d_xy, hL_xy, hR_xy, hex_edge, hno_x_u12, hno_y_u12, hno_u1_xy, hno_u2_xy, hno_cross1, hno_cross2⟩

end ExcessTwoNopair

end Conjectures.ArxivProblems.TriangularMinusOneAux
