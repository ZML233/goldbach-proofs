import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4TwoK2

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.3e (`ExcessLarge4P4`):
- `no_nonadj_pair_disj_7755`: reusable weight-inequality helper (`deg ≥ 5`, no edges between
  nonadjacent `{u₁, u₂}` of `deg > 6` and `{v₁, v₂}` of `deg < 6`).
- `no_P4_P4`: rules out induced `P_4` (`a - b - c - d`) on `totalP = 4` (all positive vertices `deg 7`).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7.3.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge4P4

variable {D V : Type*}

/-- Weight-inequality helper: on a `PhysPlane` with `deg ≥ 5`, there cannot exist 4 distinct
vertices `u₁, u₂` (`deg > 6`, nonadjacent) and `v₁, v₂` (`deg < 6`) with no edges between
`{u₁, u₂}` and `{v₁, v₂}`. -/
lemma no_nonadj_pair_disj_7755 (G : PhysPlane D V)
    (hdeg5 : ∀ v : V, 5 ≤ G.deg v)
    {u₁ u₂ v₁ v₂ : V} (hu12 : u₁ ≠ u₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : 6 < G.deg u₁) (hdu2 : 6 < G.deg u₂) (hdv1 : G.deg v₁ < 6) (hdv2 : G.deg v₂ < 6)
    (hno12 : ¬ G.toPlaneTri.adj u₁ u₂)
    (hno_11 : ¬ G.toPlaneTri.adj u₁ v₁) (hno_12 : ¬ G.toPlaneTri.adj u₁ v₂)
    (hno_21 : ¬ G.toPlaneTri.adj u₂ v₁) (hno_22 : ¬ G.toPlaneTri.adj u₂ v₂) : False := by
  obtain ⟨F, hF_card, hF_twin, hF_cov⟩ := G.opp_darts_card_le_two hdeg5 hv12
  have hu_ne_v : ∀ u v, (u = u₁ ∨ u = u₂) → (v = v₁ ∨ v = v₂) → u ≠ v := by
    intro u v hu hv h; subst h
    rcases hu with rfl | rfl <;> rcases hv with h | h <;> (try rw [h] at hdu1) <;> (try rw [h] at hdu2) <;> omega
  have hno_uv : ∀ u v, (u = u₁ ∨ u = u₂) → (v = v₁ ∨ v = v₂) → ¬ G.toPlaneTri.adj u v := by
    intro u v hu hv; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hno_11
    · exact hno_12
    · exact hno_21
    · exact hno_22
  let a : V → ℝ := fun w => if w = u₁ ∨ w = u₂ then 1 else if w = v₁ ∨ w = v₂ then -1 else 0
  have ha_ge : ∀ w, ¬ (w = v₁ ∨ w = v₂) → 0 ≤ a w := fun w hw => by
    dsimp only [a]; split_ifs <;> norm_num
  have ha_le : ∀ w, a w ≤ 1 := fun w => by dsimp only [a]; split_ifs <;> norm_num
  have ha_bounds : ∀ w, -1 ≤ a w ∧ a w ≤ 1 := fun w => by dsimp only [a]; split_ifs <;> norm_num
  have hw_ineq := G.weight_ineq a F hF_twin
    (fun e => by
      unfold PlaneTri.faceExpr
      by_cases hL : G.toPlaneTri.oppLeft e = v₁ ∨ G.toPlaneTri.oppLeft e = v₂
      · have hvn : ¬ (G.T.vert e = u₁ ∨ G.T.vert e = u₂) := fun hv =>
          hno_uv _ _ hv hL (G.toPlaneTri.adj_vert_oppLeft e)
        have hhn : ¬ (G.T.head e = u₁ ∨ G.T.head e = u₂) := fun hh =>
          hno_uv _ _ hh hL (G.toPlaneTri.adj_head_oppLeft e)
        have hv0 : a (G.T.vert e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hvn]; split_ifs <;> norm_num
        have hh0 : a (G.T.head e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hhn]; split_ifs <;> norm_num
        linarith [(ha_bounds (G.toPlaneTri.oppLeft e)).1]
      · linarith [ha_le (G.T.vert e), ha_le (G.T.head e), ha_ge _ hL])
    (fun e hnotF => by
      unfold PlaneTri.edgeExpr
      by_cases hv : G.T.vert e = u₁ ∨ G.T.vert e = u₂
      · have hhn : ¬ (G.T.head e = u₁ ∨ G.T.head e = u₂) := fun hh => by
          have hadj : G.toPlaneTri.adj (G.T.vert e) (G.T.head e) := ⟨e, rfl, rfl⟩
          rcases hv with h1 | h1 <;> rcases hh with h2 | h2
          · exact G.no_loop e (h1.trans h2.symm)
          · rw [h1, h2] at hadj; exact hno12 hadj
          · rw [h1, h2] at hadj; exact hno12 (G.toPlaneTri.adj_symm hadj)
          · exact G.no_loop e (h1.trans h2.symm)
        have hLn : ¬ (G.toPlaneTri.oppLeft e = v₁ ∨ G.toPlaneTri.oppLeft e = v₂) := fun hL =>
          hno_uv _ _ hv hL (G.toPlaneTri.adj_vert_oppLeft e)
        have hRn : ¬ (G.toPlaneTri.oppRight e = v₁ ∨ G.toPlaneTri.oppRight e = v₂) := fun hR =>
          hno_uv _ _ hv hR (G.toPlaneTri.adj_vert_oppRight e)
        have hh0 : a (G.T.head e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hhn]; split_ifs <;> norm_num
        linarith [ha_le (G.T.vert e), ha_ge _ hLn, ha_ge _ hRn]
      · by_cases hh : G.T.head e = u₁ ∨ G.T.head e = u₂
        · have hLn : ¬ (G.toPlaneTri.oppLeft e = v₁ ∨ G.toPlaneTri.oppLeft e = v₂) := fun hL =>
            hno_uv _ _ hh hL (G.toPlaneTri.adj_head_oppLeft e)
          have hRn : ¬ (G.toPlaneTri.oppRight e = v₁ ∨ G.toPlaneTri.oppRight e = v₂) := fun hR =>
            hno_uv _ _ hh hR (G.toPlaneTri.adj_head_oppRight e)
          have hv0 : a (G.T.vert e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hv]; split_ifs <;> norm_num
          linarith [ha_le (G.T.head e), ha_ge _ hLn, ha_ge _ hRn]
        · have hv0 : a (G.T.vert e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hv]; split_ifs <;> norm_num
          have hh0 : a (G.T.head e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hh]; split_ifs <;> norm_num
          by_cases hL : G.toPlaneTri.oppLeft e = v₁ ∨ G.toPlaneTri.oppLeft e = v₂
          · have hRn : ¬ (G.toPlaneTri.oppRight e = v₁ ∨ G.toPlaneTri.oppRight e = v₂) := fun hR =>
              hnotF (hF_cov e hL hR)
            linarith [(ha_bounds (G.toPlaneTri.oppLeft e)).1, ha_ge _ hRn]
          · linarith [ha_ge _ hL, (ha_bounds (G.toPlaneTri.oppRight e)).1])
    (fun v hv => by
      obtain ⟨e, hev, hwp, hwn, _, _⟩ := G.wall_three_sectors v hv
      have hv_iter : ∀ n : ℕ, G.T.vert (G.T.rotV^[n] e) = v := fun n => by
        induction n with
        | zero => exact hev
        | succ n ih => rw [Function.iterate_succ_apply', G.T.vert_rotV, ih]
      have hadj_wp : G.toPlaneTri.adj v (G.wPrev v) := ⟨e, hev, hwp⟩
      have hadj_wn : G.toPlaneTri.adj v (G.wNext v) := ⟨G.T.rotV^[3] e, hv_iter 3, hwn⟩
      by_cases hvin : v = u₁ ∨ v = u₂
      · have hwpn : ¬ (G.wPrev v = v₁ ∨ G.wPrev v = v₂) := fun h => hno_uv _ _ hvin h hadj_wp
        have hwnn : ¬ (G.wNext v = v₁ ∨ G.wNext v = v₂) := fun h => hno_uv _ _ hvin h hadj_wn
        have h1 : a v - a (G.wNext v) ≤ 1 := by linarith [ha_le v, ha_ge _ hwnn]
        have h2 : a v - a (G.wPrev v) ≤ 1 := by linarith [ha_le v, ha_ge _ hwpn]
        linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) h1, max_le (by norm_num : (0 : ℝ) ≤ 1) h2]
      · have hv0 : a v ≤ 0 := by dsimp only [a]; rw [ite_eq_right hvin]; split_ifs <;> norm_num
        have h1 : a v - a (G.wNext v) ≤ 1 := by linarith [(ha_bounds (G.wNext v)).1]
        have h2 : a v - a (G.wPrev v) ≤ 1 := by linarith [(ha_bounds (G.wPrev v)).1]
        linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) h1, max_le (by norm_num : (0 : ℝ) ≤ 1) h2])
  have hmem_supp : ∀ w : V, G.deg w ≠ 6 → w ∈ G.suppV := fun w hw => by
    by_contra h; have h0 := G.toPlaneTri.defc_eq_zero_of_notMem h; unfold PlaneTri.defc at h0; omega
  have hsigma : 4 ≤ G.toPlaneTri.sigma a := by
    let S4 : Finset V := {u₁, u₂, v₁, v₂}
    have hS4_sub : S4 ⊆ G.suppV := fun w hw => by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h
      · rw [h]; exact hmem_supp u₁ (by omega)
      · rw [h]; exact hmem_supp u₂ (by omega)
      · rw [h]; exact hmem_supp v₁ (by omega)
      · rw [h]; exact hmem_supp v₂ (by omega)
    have hsum_eq : G.toPlaneTri.sigma a = ∑ w ∈ S4, a w * (G.toPlaneTri.defc w : ℝ) := by
      unfold PlaneTri.sigma; symm
      refine Finset.sum_subset hS4_sub fun w _ hnot => ?_
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have : a w = 0 := by dsimp only [a]; simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
      rw [this]; ring
    have h1v1 : u₁ ≠ v₁ := hu_ne_v u₁ v₁ (Or.inl rfl) (Or.inl rfl)
    have h1v2 : u₁ ≠ v₂ := hu_ne_v u₁ v₂ (Or.inl rfl) (Or.inr rfl)
    have h2v1 : u₂ ≠ v₁ := hu_ne_v u₂ v₁ (Or.inr rfl) (Or.inl rfl)
    have h2v2 : u₂ ≠ v₂ := hu_ne_v u₂ v₂ (Or.inr rfl) (Or.inr rfl)
    rw [hsum_eq, Finset.sum_insert (by simp [hu12, h1v1, h1v2]),
        Finset.sum_insert (by simp [h2v1, h2v2]),
        Finset.sum_insert (by simp [hv12]), Finset.sum_singleton]
    have ha1 : a u₁ = 1 := by dsimp only [a]; simp
    have ha2 : a u₂ = 1 := by dsimp only [a]; simp
    have ha3 : a v₁ = -1 := by dsimp only [a]; simp [h1v1.symm, h2v1.symm]
    have ha4 : a v₂ = -1 := by dsimp only [a]; simp [h1v2.symm, h2v2.symm]
    rw [ha1, ha2, ha3, ha4]; unfold PlaneTri.defc
    have h1 : (1 : ℝ) ≤ (G.deg u₁ : ℝ) - 6 := by exact_mod_cast (show (1 : ℤ) ≤ (G.deg u₁ : ℤ) - 6 by omega)
    have h2 : (1 : ℝ) ≤ (G.deg u₂ : ℝ) - 6 := by exact_mod_cast (show (1 : ℤ) ≤ (G.deg u₂ : ℤ) - 6 by omega)
    have h3 : (G.deg v₁ : ℝ) - 6 ≤ -1 := by exact_mod_cast (show (G.deg v₁ : ℤ) - 6 ≤ -1 by omega)
    have h4 : (G.deg v₂ : ℝ) - 6 ≤ -1 := by exact_mod_cast (show (G.deg v₂ : ℤ) - 6 ≤ -1 by omega)
    push_cast; linarith
  have hFc : (F.card : ℝ) ≤ 2 := by exact_mod_cast hF_card
  linarith

/-! ### Reusable local helpers for `no_P4_P4` -/

lemma mem_suppV_of_ne6 (G : PlaneTri D V) {v : V} (hv : G.deg v ≠ 6) : v ∈ G.suppV := by
  by_contra h; have h0 := G.defc_eq_zero_of_notMem h; unfold PlaneTri.defc at h0; omega

lemma exists_nbr_finset' (G : PhysPlane D V) (v : V) :
    ∃ Nv : Finset V, ∀ u : V, u ∈ Nv ↔ G.toPlaneTri.adj v u := by
  obtain ⟨dv, hdv⟩ := G.exists_dart v
  refine ⟨(Finset.range (G.deg v)).image (fun i => G.T.head (G.T.rotV^[i] dv)), fun u => ?_⟩
  constructor
  · intro hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hv_iter : ∀ n : ℕ, G.T.vert (G.T.rotV^[n] dv) = v := fun n => by
      induction n with
      | zero => exact hdv
      | succ n ih => rw [Function.iterate_succ_apply', G.T.vert_rotV, ih]
    exact ⟨G.T.rotV^[i] dv, hv_iter i, rfl⟩
  · rintro ⟨e, he1, he2⟩
    obtain ⟨k, hk, hkeq⟩ := G.rotV_trans dv e (hdv.trans he1.symm)
    rw [hdv] at hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [hkeq, he2]⟩

lemma card_nbrs_le_deg' (G : PhysPlane D V) {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.toPlaneTri.adj v u) : S.card ≤ G.deg v := by
  obtain ⟨Nv, hNv⟩ := exists_nbr_finset' G v
  have hsub : S ⊆ Nv := fun u hu => (hNv u).mpr (hS u hu)
  obtain ⟨dv, hdv⟩ := G.exists_dart v
  let Nv' : Finset V := (Finset.range (G.deg v)).image (fun i => G.T.head (G.T.rotV^[i] dv))
  have hsub' : S ⊆ Nv' := fun u hu => by
    obtain ⟨e, he1, he2⟩ := hS u hu
    obtain ⟨k, hk, hkeq⟩ := G.rotV_trans dv e (hdv.trans he1.symm)
    rw [hdv] at hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [hkeq, he2]⟩
  calc S.card ≤ Nv'.card := Finset.card_le_card hsub'
    _ ≤ (Finset.range (G.deg v)).card := Finset.card_image_le
    _ = G.deg v := Finset.card_range _

lemma no_deg4_after_flip (G' : HomotopyDiskPlane D V)
    (hP'2 : G'.toPlaneTri.totalP = 2) (hdeg'4 : ∀ v : V, 4 ≤ G'.deg v)
    {c d : V} (hcd : c ≠ d) (hdc : G'.deg c = 7) (hdd : G'.deg d = 7) :
    ∀ v : V, 5 ≤ G'.deg v := by
  have hN'2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
  have hpos_only : ∀ v : V, 6 < G'.deg v → v = c ∨ v = d := fun v hv => by
    by_contra hno; push Not at hno
    have hsub : ({v, c, d} : Finset V) ⊆ G'.suppV := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
    have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub
    rw [Finset.sum_insert (by simp [hno.1, hno.2]), Finset.sum_pair hcd] at hs
    change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
  intro v; by_contra hlt; push Not at hlt
  have hv4 : G'.deg v = 4 := by have := hdeg'4 v; omega
  have hsub_exc : G'.suppV.filter (fun u => G'.deg u ≠ 6) ⊆ {c, d, v} := fun u hu => by
    have hne6 := (Finset.mem_filter.mp hu).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hgt : 6 < G'.deg u
    · rcases hpos_only u hgt with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · by_contra hno; push Not at hno
      have hsub2 : ({v, u} : Finset V) ⊆ G'.suppV := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h
        · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
        · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
      have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub2
      rw [Finset.sum_pair (Ne.symm hno.2.2)] at hs
      change _ ≤ G'.toPlaneTri.totalN at hs; rw [hN'2] at hs; unfold PlaneTri.negExc at hs; omega
  have hcard3 : (G'.suppV.filter (fun u => G'.deg u ≠ 6)).card < 4 :=
    lt_of_le_of_lt (Finset.card_le_card hsub_exc) (lt_of_le_of_lt Finset.card_le_three (by omega))
  obtain ⟨O, _, _, _, _, _, hO8, _, _, _, _⟩ := lemma_concentrated G' hdeg'4 hP'2 hcard3
  rcases hpos_only O (by omega) with rfl | rfl <;> omega

lemma second_deg5_of_flip (G' : HomotopyDiskPlane D V)
    (hP'2 : G'.toPlaneTri.totalP = 2) (hdeg'5 : ∀ v : V, 5 ≤ G'.deg v)
    {c d v₁ : V} (hcd : c ≠ d) (hdc : G'.deg c = 7) (hdd : G'.deg d = 7) (hdv1 : G'.deg v₁ = 5) :
    ∃ v₂ : V, v₂ ≠ c ∧ v₂ ≠ d ∧ v₂ ≠ v₁ ∧ G'.deg v₂ = 5 ∧
      (∀ w : V, G'.deg w ≠ 6 → w = c ∨ w = d ∨ w = v₁ ∨ w = v₂) := by
  have hN'2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
  have hpos_only : ∀ v : V, 6 < G'.deg v → v = c ∨ v = d := fun v hv => by
    by_contra hno; push Not at hno
    have hsub : ({v, c, d} : Finset V) ⊆ G'.suppV := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
    have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub
    rw [Finset.sum_insert (by simp [hno.1, hno.2]), Finset.sum_pair hcd] at hs
    change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
  have hsub1 : ({v₁} : Finset V) ⊆ G'.suppV := fun x hx => by
    rw [Finset.mem_singleton.mp hx]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
  have hrem := Finset.sum_sdiff hsub1 (f := G'.toPlaneTri.negExc)
  have hv1s : ∑ x ∈ ({v₁} : Finset V), G'.toPlaneTri.negExc x = 1 := by
    rw [Finset.sum_singleton]; unfold PlaneTri.negExc; omega
  change _ + _ = G'.toPlaneTri.totalN at hrem; rw [hv1s, hN'2] at hrem
  obtain ⟨v₂, hv2_mem, hv2_pos⟩ : ∃ v₂ ∈ G'.suppV \ {v₁}, 0 < G'.toPlaneTri.negExc v₂ := by
    by_contra hno; push Not at hno
    have h0 : ∑ x ∈ G'.suppV \ {v₁}, G'.toPlaneTri.negExc x = 0 :=
      Finset.sum_eq_zero fun x hx => by have := hno x hx; omega
    omega
  have hv21 : v₂ ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv2_mem).2 (Finset.mem_singleton.mpr h)
  have hv2_5 : G'.deg v₂ = 5 := by have := hdeg'5 v₂; unfold PlaneTri.negExc at hv2_pos; omega
  refine ⟨v₂, fun h => by rw [h] at hv2_5; omega, fun h => by rw [h] at hv2_5; omega, hv21, hv2_5, ?_⟩
  intro w hw
  by_cases hgt : 6 < G'.deg w
  · rcases hpos_only w hgt with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_contra hno; push Not at hno
    have hsub3 : ({v₁, v₂, w} : Finset V) ⊆ G'.suppV := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
      · rw [h]; exact mem_suppV_of_ne6 G'.toPlaneTri (by omega)
    have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub3
    rw [Finset.sum_insert (by simp [hv21.symm, Ne.symm hno.2.2.1]),
        Finset.sum_insert (by simp [Ne.symm hno.2.2.2]), Finset.sum_singleton] at hs
    change _ ≤ G'.toPlaneTri.totalN at hs; rw [hN'2] at hs; unfold PlaneTri.negExc at hs; omega

lemma transport_boundsFace_flip (G_p : PhysPlane D V) (G' : HomotopyDiskPlane D V)
    {d0 : D} {x y p q U : V} (hx : G_p.T.vert d0 = x) (hy : G_p.T.head d0 = y)
    (hout : ∀ e : D, e ∉ dartDia G_p.T d0 →
      G'.T.twin e = G_p.T.twin e ∧ G'.T.nextF e = G_p.T.nextF e ∧
      G'.T.prevF e = G_p.T.prevF e ∧ G'.T.vert e = G_p.T.vert e ∧ G'.T.head e = G_p.T.head e)
    (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) (hUx : U ≠ x) (hUy : U ≠ y)
    (hbf : G_p.toPlaneTri.boundsFace p q U) : G'.toPlaneTri.boundsFace p q U := by
  have hnot_dia : ∀ e : D, G_p.T.vert e ≠ x → G_p.T.vert e ≠ y →
      G_p.T.head e ≠ x → G_p.T.head e ≠ y → e ∉ dartDia G_p.T d0 := by
    intro e hvx hvy hhx hhy hmem
    simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hvx hx
    · exact hvy (by rw [G_p.T.vert_nextF]; exact hy)
    · exact hhx (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hx)
    · exact hvy hy
    · exact hvx (by rw [G_p.T.vert_nextF, G_p.T.twin_invol]; exact hx)
    · exact hhy (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hy)
  have htf : ∀ {r s : V}, r ≠ x → r ≠ y → s ≠ x → s ≠ y →
      G_p.toPlaneTri.isFace r s U → G'.toPlaneTri.isFace r s U := by
    intro r s hrx hry hsx hsy ⟨e, hre, hse, hUe⟩
    have he_out : e ∉ dartDia G_p.T d0 := hnot_dia e (hre ▸ hrx) (hre ▸ hry) (hse ▸ hsx) (hse ▸ hsy)
    have hpf_out : G_p.T.prevF e ∉ dartDia G_p.T d0 :=
      hnot_dia (G_p.T.prevF e)
        (by change G_p.toPlaneTri.oppLeft e ≠ x; rw [hUe]; exact hUx)
        (by change G_p.toPlaneTri.oppLeft e ≠ y; rw [hUe]; exact hUy)
        (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF, hre]; exact hrx)
        (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF, hre]; exact hry)
    refine ⟨e, (hout e he_out).2.2.2.1.trans hre, (hout e he_out).2.2.2.2.trans hse, ?_⟩
    unfold PlaneTri.oppLeft
    rw [(hout e he_out).2.2.1, (hout (G_p.T.prevF e) hpf_out).2.2.2.1]
    exact hUe
  rcases hbf with h1 | h2
  · exact Or.inl (htf hpx hpy hqx hqy h1)
  · exact Or.inr (htf hqx hqy hpx hpy h2)

/-- Step 1 of `no_P4_P4`: an induced `P_4` (`a - b - c - d`) on `totalP = 4` has at least one
critical edge. -/
lemma p4_has_crit_edge (G_p : PhysPlane D V) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (hnod : ([a, b, c, d] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c) (hcd : G_p.toPlaneTri.adj c d)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d)
    (hno_bd : ¬ G_p.toPlaneTri.adj b d) :
    G_p.isCriticalEdge a b ∨ G_p.isCriticalEdge b c ∨ G_p.isCriticalEdge c d := by
  by_contra hnc; push Not at hnc
  have hP4_le : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
  have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
  have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
  have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
  have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
  have h_cd : c ≠ d := hn.2.2.1
  obtain ⟨U, hU6, hbfU⟩ := G_p.noncritical_has_witness hP4_le (by omega) (by omega) hab hnc.1
  obtain ⟨W, hW6, hbfW⟩ := G_p.noncritical_has_witness hP4_le (by omega) (by omega) hbc hnc.2.1
  obtain ⟨V', hV6, hbfV⟩ := G_p.noncritical_has_witness hP4_le (by omega) (by omega) hcd hnc.2.2
  have hUa := G_p.boundsFace_adj_and_opp hbfU
  have hWb := G_p.boundsFace_adj_and_opp hbfW
  have hVc := G_p.boundsFace_adj_and_opp hbfV
  have hU_n4 : U ≠ a ∧ U ≠ b ∧ U ≠ c ∧ U ≠ d :=
    ⟨fun h => by rw [h] at hU6; omega, fun h => by rw [h] at hU6; omega,
     fun h => by rw [h] at hU6; omega, fun h => by rw [h] at hU6; omega⟩
  have hW_n4 : W ≠ a ∧ W ≠ b ∧ W ≠ c ∧ W ≠ d :=
    ⟨fun h => by rw [h] at hW6; omega, fun h => by rw [h] at hW6; omega,
     fun h => by rw [h] at hW6; omega, fun h => by rw [h] at hW6; omega⟩
  have hV_n4 : V' ≠ a ∧ V' ≠ b ∧ V' ≠ c ∧ V' ≠ d :=
    ⟨fun h => by rw [h] at hV6; omega, fun h => by rw [h] at hV6; omega,
     fun h => by rw [h] at hV6; omega, fun h => by rw [h] at hV6; omega⟩
  -- Clean exact proof: `W ≁ a` via `lemma_binary_edges {a, b, c, d, W}` (`Eu ⊆ {s(c, d)}`)!
  have hW_na : ¬ G_p.toPlaneTri.adj W a := fun hWa => by
    let X : Finset V := {a, b, c, d, W}
    have hmX : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ W ∈ X := by simp [X]
    have hbin := G_p.lemma_binary_edges X {s(c, d)} (fun e he => by
      rcases he with ⟨hve, hhe, hneL, hneR⟩
      simp only [Finset.mem_singleton]
      by_cases hcd_e : (G_p.T.vert e = c ∧ G_p.T.head e = d) ∨ (G_p.T.vert e = d ∧ G_p.T.head e = c)
      · rcases hcd_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
      · exfalso
        have hno_abW : (G_p.T.vert e = a ∨ G_p.T.vert e = b ∨ G_p.T.vert e = W) →
            (G_p.T.head e = a ∨ G_p.T.head e = b ∨ G_p.T.head e = W) → False := fun h1 h2 =>
          no_unsupp_tri3 G_p hmX.1 hmX.2.1 hmX.2.2.2.2 hab hWb.2.1 (G_p.toPlaneTri.adj_symm hWa) h1 h2 hneL hneR
        have hno_bcW : (G_p.T.vert e = b ∨ G_p.T.vert e = c ∨ G_p.T.vert e = W) →
            (G_p.T.head e = b ∨ G_p.T.head e = c ∨ G_p.T.head e = W) → False := fun h1 h2 =>
          no_unsupp_tri3 G_p hmX.2.1 hmX.2.2.1 hmX.2.2.2.2 hbc hWb.2.2.1 hWb.2.1 h1 h2 hneL hneR
        have hadj : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hve hhe
        by_cases hWd : G_p.toPlaneTri.adj W d
        · have hno_cdW : (G_p.T.vert e = c ∨ G_p.T.vert e = d ∨ G_p.T.vert e = W) →
              (G_p.T.head e = c ∨ G_p.T.head e = d ∨ G_p.T.head e = W) → False := fun h1 h2 =>
            no_unsupp_tri3 G_p hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2 hcd (G_p.toPlaneTri.adj_symm hWd) hWb.2.2.1 h1 h2 hneL hneR
          rcases hve with h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2
          · exact G_p.no_loop e (h1.trans h2.symm)
          · exact hno_abW (Or.inl h1) (Or.inr (Or.inl h2))
          · rw [h1, h2] at hadj; exact hno_ac hadj
          · rw [h1, h2] at hadj; exact hno_ad hadj
          · exact hno_abW (Or.inl h1) (Or.inr (Or.inr h2))
          · exact hno_abW (Or.inr (Or.inl h1)) (Or.inl h2)
          · exact G_p.no_loop e (h1.trans h2.symm)
          · exact hno_bcW (Or.inl h1) (Or.inr (Or.inl h2))
          · rw [h1, h2] at hadj; exact hno_bd hadj
          · exact hno_bcW (Or.inl h1) (Or.inr (Or.inr h2))
          · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
          · exact hno_bcW (Or.inr (Or.inl h1)) (Or.inl h2)
          · exact G_p.no_loop e (h1.trans h2.symm)
          · exact hno_cdW (Or.inl h1) (Or.inr (Or.inl h2))
          · exact hno_cdW (Or.inl h1) (Or.inr (Or.inr h2))
          · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
          · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
          · exact hno_cdW (Or.inr (Or.inl h1)) (Or.inl h2)
          · exact G_p.no_loop e (h1.trans h2.symm)
          · exact hno_cdW (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
          · exact hno_abW (Or.inr (Or.inr h1)) (Or.inl h2)
          · exact hno_abW (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
          · exact hno_bcW (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
          · exact hno_cdW (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
          · exact G_p.no_loop e (h1.trans h2.symm)
        · rcases hve with h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2
          · exact G_p.no_loop e (h1.trans h2.symm)
          · exact hno_abW (Or.inl h1) (Or.inr (Or.inl h2))
          · rw [h1, h2] at hadj; exact hno_ac hadj
          · rw [h1, h2] at hadj; exact hno_ad hadj
          · exact hno_abW (Or.inl h1) (Or.inr (Or.inr h2))
          · exact hno_abW (Or.inr (Or.inl h1)) (Or.inl h2)
          · exact G_p.no_loop e (h1.trans h2.symm)
          · exact hno_bcW (Or.inl h1) (Or.inr (Or.inl h2))
          · rw [h1, h2] at hadj; exact hno_bd hadj
          · exact hno_bcW (Or.inl h1) (Or.inr (Or.inr h2))
          · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
          · exact hno_bcW (Or.inr (Or.inl h1)) (Or.inl h2)
          · exact G_p.no_loop e (h1.trans h2.symm)
          · exact hcd_e (Or.inl ⟨h1, h2⟩)
          · exact hno_bcW (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
          · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
          · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
          · exact hcd_e (Or.inr ⟨h1, h2⟩)
          · exact G_p.no_loop e (h1.trans h2.symm)
          · rw [h1, h2] at hadj; exact hWd (G_p.toPlaneTri.adj_symm hadj)
          · exact hno_abW (Or.inr (Or.inr h1)) (Or.inl h2)
          · exact hno_abW (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
          · exact hno_bcW (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
          · rw [h1, h2] at hadj; exact hWd hadj
          · exact G_p.no_loop e (h1.trans h2.symm))
    rw [Finset.card_singleton,
        Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hW_n4.1.symm]),
        Finset.sum_insert (by simp [h_bc, h_bd, hW_n4.2.1.symm]),
        Finset.sum_insert (by simp [h_cd, hW_n4.2.2.1.symm]),
        Finset.sum_insert (by simp [hW_n4.2.2.2.symm]), Finset.sum_singleton] at hbin
    unfold PlaneTri.defc at hbin; omega
  -- Helper: if `W ~ a` (or `W ~ d`), `lemma_binary_edges {a, b, c, d, W}` with `Eu ⊆ {s(a, b), s(c, d)}` gives contradiction!
  -- Wait: if `W ~ a` AND `W ~ d`, `Eu = ∅`; if `W ~ a` only, `Eu = {s(c, d)}`; if `W ~ d` only, `Eu = {s(a, b)}`.
  -- So in ALL cases `W ≁ a` and `W ≁ d`!
  have hW_nd : ¬ G_p.toPlaneTri.adj W d := fun hWd => by
    let X : Finset V := {a, b, c, d, W}
    have hmX : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ W ∈ X := by simp [X]
    have hbin := G_p.lemma_binary_edges X {s(a, b)} (fun e he => by
      rcases he with ⟨hve, hhe, hneL, hneR⟩
      simp only [Finset.mem_singleton]
      by_cases hab_e : (G_p.T.vert e = a ∧ G_p.T.head e = b) ∨ (G_p.T.vert e = b ∧ G_p.T.head e = a)
      · rcases hab_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
      · exfalso
        have hno_bcW : (G_p.T.vert e = b ∨ G_p.T.vert e = c ∨ G_p.T.vert e = W) →
            (G_p.T.head e = b ∨ G_p.T.head e = c ∨ G_p.T.head e = W) → False := fun h1 h2 =>
          no_unsupp_tri3 G_p hmX.2.1 hmX.2.2.1 hmX.2.2.2.2 hbc hWb.2.2.1 hWb.2.1 h1 h2 hneL hneR
        have hno_cdW : (G_p.T.vert e = c ∨ G_p.T.vert e = d ∨ G_p.T.vert e = W) →
            (G_p.T.head e = c ∨ G_p.T.head e = d ∨ G_p.T.head e = W) → False := fun h1 h2 =>
          no_unsupp_tri3 G_p hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2 hcd (G_p.toPlaneTri.adj_symm hWd) hWb.2.2.1 h1 h2 hneL hneR
        have hadj : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hve hhe
        rcases hve with h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hab_e (Or.inl ⟨h1, h2⟩)
        · rw [h1, h2] at hadj; exact hno_ac hadj
        · rw [h1, h2] at hadj; exact hno_ad hadj
        · rw [h1, h2] at hadj; exact hW_na (G_p.toPlaneTri.adj_symm hadj)
        · exact hab_e (Or.inr ⟨h1, h2⟩)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hno_bcW (Or.inl h1) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hno_bd hadj
        · exact hno_bcW (Or.inl h1) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
        · exact hno_bcW (Or.inr (Or.inl h1)) (Or.inl h2)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hno_cdW (Or.inl h1) (Or.inr (Or.inl h2))
        · exact hno_cdW (Or.inl h1) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
        · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
        · exact hno_cdW (Or.inr (Or.inl h1)) (Or.inl h2)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hno_cdW (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hW_na hadj
        · exact hno_bcW (Or.inr (Or.inr h1)) (Or.inl h2)
        · exact hno_bcW (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · exact hno_cdW (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · exact G_p.no_loop e (h1.trans h2.symm))
    rw [Finset.card_singleton,
        Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hW_n4.1.symm]),
        Finset.sum_insert (by simp [h_bc, h_bd, hW_n4.2.1.symm]),
        Finset.sum_insert (by simp [h_cd, hW_n4.2.2.1.symm]),
        Finset.sum_insert (by simp [hW_n4.2.2.2.symm]), Finset.sum_singleton] at hbin
    unfold PlaneTri.defc at hbin; omega
  -- Helper: `U ≁ c` and `U ~ d` (Wait: `U` can satisfy `U ~ c`? No, if `U ~ c`, then `U ∈ {oL, oR}` of `b-c`, which could happen? Wait: `lemma_binary_edges {a,b,c,d,W,U}` handles BOTH `U ~ c` and `U ≁ c`!)
  -- In fact, `U` supports `a-b`, `W` supports `b-c`, `V'` supports `c-d`!
  -- Show `U ~ d` (and `V' ~ a`):
  have hU_d : G_p.toPlaneTri.adj U d := by
    by_contra hno_Ud
    have hU_ne_W : U ≠ W := fun h => by subst h; exact hW_na (G_p.toPlaneTri.adj_symm hUa.2.1)
    let X : Finset V := {a, b, c, d, W, U}
    have hmX : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ W ∈ X ∧ U ∈ X := by simp [X]
    have hbin := G_p.lemma_binary_edges X {s(c, d)} (fun e he => by
      rcases he with ⟨hve, hhe, hneL, hneR⟩
      simp only [Finset.mem_singleton]
      by_cases hcd_e : (G_p.T.vert e = c ∧ G_p.T.head e = d) ∨ (G_p.T.vert e = d ∧ G_p.T.head e = c)
      · rcases hcd_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
      · exfalso
        have hno_tri : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X →
            G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q r → G_p.toPlaneTri.adj p r →
            (G_p.T.vert e = p ∨ G_p.T.vert e = q ∨ G_p.T.vert e = r) →
            (G_p.T.head e = p ∨ G_p.T.head e = q ∨ G_p.T.head e = r) → False :=
          fun hp hq hr hpq hqr hpr h1 h2 => no_unsupp_tri3 G_p hp hq hr hpq hqr hpr h1 h2 hneL hneR
        have hadj : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hve hhe
        rcases hve with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2 | h2
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hno_ac hadj
        · rw [h1, h2] at hadj; exact hno_ad hadj
        · rw [h1, h2] at hadj; exact hW_na (G_p.toPlaneTri.adj_symm hadj)
        · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
        · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hno_bd hadj
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
        · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hcd_e (Or.inl ⟨h1, h2⟩)
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2 hbc hadj hUa.2.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
        · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
        · exact hcd_e (Or.inr ⟨h1, h2⟩)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · rw [h1, h2] at hadj; exact hW_nd (G_p.toPlaneTri.adj_symm hadj)
        · rw [h1, h2] at hadj; exact hno_Ud (G_p.toPlaneTri.adj_symm hadj)
        · rw [h1, h2] at hadj; exact hW_na hadj
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hW_nd hadj
        · exact G_p.no_loop e (h1.trans h2.symm)
        · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2 hWb.2.1 hadj hUa.2.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
        · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
        · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2 hbc (G_p.toPlaneTri.adj_symm hadj) hUa.2.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hno_Ud hadj
        · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2 hWb.2.1 (G_p.toPlaneTri.adj_symm hadj) hUa.2.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · exact G_p.no_loop e (h1.trans h2.symm))
    rw [Finset.card_singleton,
        Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hW_n4.1.symm, hU_n4.1.symm]),
        Finset.sum_insert (by simp [h_bc, h_bd, hW_n4.2.1.symm, hU_n4.2.1.symm]),
        Finset.sum_insert (by simp [h_cd, hW_n4.2.2.1.symm, hU_n4.2.2.1.symm]),
        Finset.sum_insert (by simp [hW_n4.2.2.2.symm, hU_n4.2.2.2.symm]),
        Finset.sum_insert (by simp [hU_ne_W.symm]), Finset.sum_singleton] at hbin
    unfold PlaneTri.defc at hbin; omega
  have hV_a : G_p.toPlaneTri.adj V' a := by
    by_contra hno_Va
    have hV_ne_W : V' ≠ W := fun h => by subst h; exact hW_nd (G_p.toPlaneTri.adj_symm hVc.2.2.1)
    let X : Finset V := {a, b, c, d, W, V'}
    have hmX : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ W ∈ X ∧ V' ∈ X := by simp [X]
    have hbin := G_p.lemma_binary_edges X {s(a, b)} (fun e he => by
      rcases he with ⟨hve, hhe, hneL, hneR⟩
      simp only [Finset.mem_singleton]
      by_cases hab_e : (G_p.T.vert e = a ∧ G_p.T.head e = b) ∨ (G_p.T.vert e = b ∧ G_p.T.head e = a)
      · rcases hab_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
      · exfalso
        have hno_tri : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X →
            G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q r → G_p.toPlaneTri.adj p r →
            (G_p.T.vert e = p ∨ G_p.T.vert e = q ∨ G_p.T.vert e = r) →
            (G_p.T.head e = p ∨ G_p.T.head e = q ∨ G_p.T.head e = r) → False :=
          fun hp hq hr hpq hqr hpr h1 h2 => no_unsupp_tri3 G_p hp hq hr hpq hqr hpr h1 h2 hneL hneR
        have hadj : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hve hhe
        rcases hve with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2 | h2
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hab_e (Or.inl ⟨h1, h2⟩)
        · rw [h1, h2] at hadj; exact hno_ac hadj
        · rw [h1, h2] at hadj; exact hno_ad hadj
        · rw [h1, h2] at hadj; exact hW_na (G_p.toPlaneTri.adj_symm hadj)
        · rw [h1, h2] at hadj; exact hno_Va (G_p.toPlaneTri.adj_symm hadj)
        · exact hab_e (Or.inr ⟨h1, h2⟩)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hno_bd hadj
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2 hbc hVc.2.1 hadj (Or.inl h1) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
        · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
        · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
        · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
        · exact G_p.no_loop e (h1.trans h2.symm)
        · rw [h1, h2] at hadj; exact hW_nd (G_p.toPlaneTri.adj_symm hadj)
        · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hW_na hadj
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
        · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hW_nd hadj
        · exact G_p.no_loop e (h1.trans h2.symm)
        · rw [h1, h2] at hadj; exact hno_tri hmX.2.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2 hWb.2.2.1 hadj hVc.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
        · rw [h1, h2] at hadj; exact hno_Va hadj
        · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2 hbc hVc.2.1 (G_p.toPlaneTri.adj_symm hadj) (Or.inr (Or.inr h1)) (Or.inl h2)
        · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
        · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · rw [h1, h2] at hadj; exact hno_tri hmX.2.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2 hWb.2.2.1 (G_p.toPlaneTri.adj_symm hadj) hVc.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
        · exact G_p.no_loop e (h1.trans h2.symm))
    rw [Finset.card_singleton,
        Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hW_n4.1.symm, hV_n4.1.symm]),
        Finset.sum_insert (by simp [h_bc, h_bd, hW_n4.2.1.symm, hV_n4.2.1.symm]),
        Finset.sum_insert (by simp [h_cd, hW_n4.2.2.1.symm, hV_n4.2.2.1.symm]),
        Finset.sum_insert (by simp [hW_n4.2.2.2.symm, hV_n4.2.2.2.symm]),
        Finset.sum_insert (by simp [hV_ne_W.symm]), Finset.sum_singleton] at hbin
    unfold PlaneTri.defc at hbin; omega
  have hU_ne_V : U ≠ V' := fun h => by
    subst h
    let X : Finset V := {a, b, c, d, U}
    have hmX : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ U ∈ X := by simp [X]
    have hbin := G_p.lemma_binary_edges X ∅ (fun e he => by
      rcases he with ⟨hve, hhe, hneL, hneR⟩
      exfalso
      have hno_tri : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X →
          G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q r → G_p.toPlaneTri.adj p r →
          (G_p.T.vert e = p ∨ G_p.T.vert e = q ∨ G_p.T.vert e = r) →
          (G_p.T.head e = p ∨ G_p.T.head e = q ∨ G_p.T.head e = r) → False :=
        fun hp hq hr hpq hqr hpr h1 h2 => no_unsupp_tri3 G_p hp hq hr hpq hqr hpr h1 h2 hneL hneR
      have hadj : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hve hhe
      rcases hve with h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_ac hadj
      · rw [h1, h2] at hadj; exact hno_ad hadj
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2 hbc hVc.2.1 hUa.2.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_bd hadj
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2 hbc hVc.2.1 hUa.2.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
      · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · exact G_p.no_loop e (h1.trans h2.symm))
    rw [Finset.card_empty,
        Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hU_n4.1.symm]),
        Finset.sum_insert (by simp [h_bc, h_bd, hU_n4.2.1.symm]),
        Finset.sum_insert (by simp [h_cd, hU_n4.2.2.1.symm]),
        Finset.sum_insert (by simp [hU_n4.2.2.2.symm]), Finset.sum_singleton] at hbin
    unfold PlaneTri.defc at hbin; omega
  have hU_ne_W : U ≠ W := fun h => by subst h; exact hW_na (G_p.toPlaneTri.adj_symm hUa.2.1)
  have hV_ne_W : V' ≠ W := fun h => by subst h; exact hW_nd (G_p.toPlaneTri.adj_symm hVc.2.2.1)
  -- Common neighbors of `a, d` contain `{U, V'}`!
  obtain ⟨Na, hNa_iff⟩ := exists_nbr_finset' G_p a
  let Sad : Finset V := Na.filter (fun w => G_p.toPlaneTri.adj d w)
  have hSad_iff : ∀ w, w ∈ Sad ↔ G_p.toPlaneTri.adj a w ∧ G_p.toPlaneTri.adj d w := fun w => by simp [Sad, hNa_iff]
  have hU_in : U ∈ Sad := (hSad_iff U).mpr ⟨hUa.2.1, G_p.toPlaneTri.adj_symm hU_d⟩
  have hV_in : V' ∈ Sad := (hSad_iff V').mpr ⟨G_p.toPlaneTri.adj_symm hV_a, hVc.2.2.1⟩
  have hcard_ge2 : 2 ≤ Sad.card := by
    have hsub : ({U, V'} : Finset V) ⊆ Sad := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hU_ne_V] at this
  have hcn := G_p.lemma_common_neighbors h_ad hno_ad Sad hSad_iff
  by_cases h2 : Sad.card = 2
  · obtain ⟨u, hu, v, hv, huv, h_uv⟩ := hcn.2.1 h2
    have hsub : Sad ⊆ {U, V'} := fun w hw => by
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h3 : ({w, U, V'} : Finset V) ⊆ Sad := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc3 := Finset.card_le_card h3
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hU_ne_V] at hc3; omega
    have hUV : G_p.toPlaneTri.adj U V' := by
      have hu' := hsub hu; have hv' := hsub hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact absurd rfl huv
      · exact h_uv
      · exact G_p.toPlaneTri.adj_symm h_uv
      · exact absurd rfl huv
    -- Mark `{a, b, c, d, U, V', W}`: ZERO unsupported edges!
    let X : Finset V := {a, b, c, d, U, V', W}
    have hmX : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ U ∈ X ∧ V' ∈ X ∧ W ∈ X := by simp [X]
    have hbin := G_p.lemma_binary_edges X ∅ (fun e he => by
      rcases he with ⟨hve, hhe, hneL, hneR⟩
      exfalso
      have hno_tri : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X →
          G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q r → G_p.toPlaneTri.adj p r →
          (G_p.T.vert e = p ∨ G_p.T.vert e = q ∨ G_p.T.vert e = r) →
          (G_p.T.head e = p ∨ G_p.T.head e = q ∨ G_p.T.head e = r) → False :=
        fun hp hq hr hpq hqr hpr h1 h2 => no_unsupp_tri3 G_p hp hq hr hpq hqr hpr h1 h2 hneL hneR
      have hadj : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hve hhe
      rcases hve with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hUa.2.2.1 hUa.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_ac hadj
      · rw [h1, h2] at hadj; exact hno_ad hadj
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hUa.2.2.1 hUa.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
      · exact hno_tri hmX.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.1 hUa.2.1 hUV (G_p.toPlaneTri.adj_symm hV_a) (Or.inl h1) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hW_na (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2.2 hbc hWb.2.2.1 hWb.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_bd hadj
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2.1 hbc hVc.2.1 hadj (Or.inl h1) (Or.inr (Or.inr h2))
      · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2.2 hbc hWb.2.2.1 hWb.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2.2 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2.1 hcd hVc.2.2.1 hVc.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc hadj hUa.2.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2.1 hcd hVc.2.2.1 hVc.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
      · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2.2 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
      · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2.1 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.2.2.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.1 (G_p.toPlaneTri.adj_symm hU_d) hUV hVc.2.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2.1 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hW_nd (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hUa.2.2.1 hUa.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.1 hbc (G_p.toPlaneTri.adj_symm hadj) hUa.2.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · exact hno_tri hmX.2.2.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.1 (G_p.toPlaneTri.adj_symm hU_d) hUV hVc.2.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.2.2.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.1 (G_p.toPlaneTri.adj_symm hU_d) hUV hVc.2.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.2 hUa.2.2.1 hadj hWb.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · exact hno_tri hmX.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.1 hUa.2.1 hUV (G_p.toPlaneTri.adj_symm hV_a) (Or.inr (Or.inr h1)) (Or.inl h2)
      · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2.1 hbc hVc.2.1 (G_p.toPlaneTri.adj_symm hadj) (Or.inr (Or.inr h1)) (Or.inl h2)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2.1 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2.1 hcd hVc.2.2.1 hVc.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · exact hno_tri hmX.2.2.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.1 (G_p.toPlaneTri.adj_symm hU_d) hUV hVc.2.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · exact G_p.no_loop e (h1.trans h2.symm)
      · rw [h1, h2] at hadj; exact hno_tri hmX.2.2.1 hmX.2.2.2.2.2.1 hmX.2.2.2.2.2.2 hVc.2.1 hadj hWb.2.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hW_na hadj
      · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2.2 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
      · exact hno_tri hmX.2.1 hmX.2.2.1 hmX.2.2.2.2.2.2 hbc hWb.2.2.1 hWb.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hW_nd hadj
      · rw [h1, h2] at hadj; exact hno_tri hmX.2.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.2 hUa.2.2.1 (G_p.toPlaneTri.adj_symm hadj) hWb.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_tri hmX.2.2.1 hmX.2.2.2.2.2.1 hmX.2.2.2.2.2.2 hVc.2.1 (G_p.toPlaneTri.adj_symm hadj) hWb.2.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · exact G_p.no_loop e (h1.trans h2.symm))
    -- Note `a - V'` branch above: use `hno_tri hmX.1 hmX.2.2.2.2.1 hmX.2.2.2.2.2.1 hUa.2.1 hUV (G_p.toPlaneTri.adj_symm hV_a)`!
    rw [Finset.card_empty,
        Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hU_n4.1.symm, hV_n4.1.symm, hW_n4.1.symm]),
        Finset.sum_insert (by simp [h_bc, h_bd, hU_n4.2.1.symm, hV_n4.2.1.symm, hW_n4.2.1.symm]),
        Finset.sum_insert (by simp [h_cd, hU_n4.2.2.1.symm, hV_n4.2.2.1.symm, hW_n4.2.2.1.symm]),
        Finset.sum_insert (by simp [hU_n4.2.2.2.symm, hV_n4.2.2.2.symm, hW_n4.2.2.2.symm]),
        Finset.sum_insert (by simp [hU_ne_V, hU_ne_W]),
        Finset.sum_insert (by simp [hV_ne_W]), Finset.sum_singleton] at hbin
    unfold PlaneTri.defc at hbin; omega
  · have hcard3 : Sad.card = 3 := by omega
    obtain ⟨u, M, v, hSad_eq, _, _, huv, hM4, huM, hMv, _⟩ := hcn.2.2 hcard3
    have hM_in : M ∈ Sad := by rw [hSad_eq]; simp
    have hu_in : u ∈ Sad := by rw [hSad_eq]; simp
    have hv_in : v ∈ Sad := by rw [hSad_eq]; simp
    have hMa : G_p.toPlaneTri.adj M a := G_p.toPlaneTri.adj_symm ((hSad_iff M).mp hM_in).1
    have hMd : G_p.toPlaneTri.adj M d := G_p.toPlaneTri.adj_symm ((hSad_iff M).mp hM_in).2
    have hua : G_p.toPlaneTri.adj a u := ((hSad_iff u).mp hu_in).1
    have hud : G_p.toPlaneTri.adj d u := ((hSad_iff u).mp hu_in).2
    have hva : G_p.toPlaneTri.adj a v := ((hSad_iff v).mp hv_in).1
    have hvd : G_p.toPlaneTri.adj d v := ((hSad_iff v).mp hv_in).2
    have hu_na : u ≠ a := fun h => by subst h; rcases hua with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
    have hu_nd : u ≠ d := fun h => by subst h; rcases hud with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
    have hv_na : v ≠ a := fun h => by subst h; rcases hva with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
    have hv_nd : v ≠ d := fun h => by subst h; rcases hvd with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
    have hM_only : ∀ w, G_p.toPlaneTri.adj M w → w = a ∨ w = d ∨ w = u ∨ w = v := fun w hw => by
      by_contra hno; push Not at hno
      have h5 : ({w, a, d, u, v} : Finset V).card ≤ G_p.deg M :=
        card_nbrs_le_deg' G_p fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact hw
          · exact hMa
          · exact hMd
          · exact G_p.toPlaneTri.adj_symm huM
          · exact hMv
      rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]),
          Finset.card_insert_of_notMem (by simp [h_ad, hu_na.symm, hv_na.symm]),
          Finset.card_insert_of_notMem (by simp [hu_nd.symm, hv_nd.symm]),
          Finset.card_pair huv] at h5
      omega
    have hMb_no : ¬ G_p.toPlaneTri.adj M b := fun h => by
      rcases hM_only b h with rfl | rfl | rfl | rfl
      · exact h_ab rfl
      · exact h_bd rfl
      · exact hno_bd (G_p.toPlaneTri.adj_symm hud)
      · exact hno_bd (G_p.toPlaneTri.adj_symm hvd)
    have hMc_no : ¬ G_p.toPlaneTri.adj M c := fun h => by
      rcases hM_only c h with rfl | rfl | rfl | rfl
      · exact h_ac rfl
      · exact h_cd rfl
      · exact hno_ac hua
      · exact hno_ac hva
    have hMW_no : ¬ G_p.toPlaneTri.adj M W := fun h => by
      rcases hM_only W h with h' | h' | h' | h'
      · exact hW_n4.1 h'
      · exact hW_n4.2.2.2 h'
      · rw [← h'] at hua; exact hW_na (G_p.toPlaneTri.adj_symm hua)
      · rw [← h'] at hva; exact hW_na (G_p.toPlaneTri.adj_symm hva)
    exact deg4_disj_face3_impossible G_p h_bc hW_n4.2.1.symm hW_n4.2.2.1.symm
      (by omega) (by omega) hW6 hM4 hbfW hMb_no hMc_no hMW_no

/-- Extended `flip_one_crit`: also exports `G'.T.twin = G_p.T.twin` and non-adjacency preservation
for every pair `{x, y} ≠ {oppLeft d, oppRight d}`. -/
lemma flip_one_crit_ext (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {d : D}
    (hd : 6 < G_p.deg (G_p.T.vert d) ∧ 6 < G_p.deg (G_p.T.head d) ∧
      G_p.deg (G_p.toPlaneTri.oppLeft d) < 6 ∧ G_p.deg (G_p.toPlaneTri.oppRight d) < 6) :
    ∃ G' : HomotopyDiskPlane D V,
      G'.toPlaneTri.totalP = 2 ∧
      (∀ v : V, 4 ≤ G'.deg v) ∧
      (∀ v : V, (G'.deg v : ℤ) = (G_p.deg v : ℤ) -
        (if v = G_p.T.vert d ∨ v = G_p.T.head d then 1 else 0) +
        (if v = G_p.toPlaneTri.oppLeft d ∨ v = G_p.toPlaneTri.oppRight d then 1 else 0)) ∧
      (∀ e : D, e ∉ dartDia G_p.T d →
        G'.T.twin e = G_p.T.twin e ∧ G'.T.nextF e = G_p.T.nextF e ∧
        G'.T.prevF e = G_p.T.prevF e ∧ G'.T.vert e = G_p.T.vert e ∧
        G'.T.head e = G_p.T.head e) ∧
      (∀ x y : V, (x ≠ G_p.T.vert d ∨ y ≠ G_p.T.head d) →
        (x ≠ G_p.T.head d ∨ y ≠ G_p.T.vert d) →
        G_p.toPlaneTri.adj x y → G'.toPlaneTri.adj x y) ∧
      (∀ x y : V, (x ≠ G_p.toPlaneTri.oppLeft d ∨ y ≠ G_p.toPlaneTri.oppRight d) →
        (x ≠ G_p.toPlaneTri.oppRight d ∨ y ≠ G_p.toPlaneTri.oppLeft d) →
        ¬ G_p.toPlaneTri.adj x y → ¬ G'.toPlaneTri.adj x y) ∧
      (∀ e : D, G'.T.twin e = G_p.T.twin e) ∧
      (∀ e : D, G'.T.vert e =
        if e = d then G_p.toPlaneTri.oppRight d
        else if e = G_p.T.twin d then G_p.toPlaneTri.oppLeft d
        else G_p.T.vert e) := by
  have hdeg4 : ∀ v : V, 4 ≤ G_p.deg v := G_p.deg_ge_four
  have hT : G.T = G_p.T := congrArg PlaneTri.T hG
  have hdeg_eq : ∀ v : V, G.deg v = G_p.deg v := fun v => congrFun (congrArg PlaneTri.deg hG) v
  have hdisj : G.T.twin d ≠ G.T.nextF d ∧ G.T.twin d ≠ G.T.prevF d := by
    rw [hT]; refine ⟨fun h => ?_, fun h => ?_⟩
    · have hv := congrArg G_p.T.head h
      have hh1 : G_p.T.head (G_p.T.twin d) = G_p.T.vert d := by
        unfold DartTri.head; rw [G_p.T.twin_invol]
      have hh2 : G_p.T.head (G_p.T.nextF d) = G_p.toPlaneTri.oppLeft d := by
        unfold DartTri.head PlaneTri.oppLeft; rw [← G_p.T.vert_nextF]; rfl
      rw [hh1, hh2] at hv; rw [hv] at hd; omega
    · have hv := congrArg G_p.T.vert h
      change G_p.T.head d = G_p.toPlaneTri.oppLeft d at hv; rw [hv] at hd; omega
  have hneLR : G_p.toPlaneTri.oppLeft d ≠ G_p.toPlaneTri.oppRight d :=
    G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 d
  have hXY : G.T.vert d ≠ G.T.head d := by rw [hT]; exact G_p.no_loop d
  have hXU : G.T.vert d ≠ G.T.vert (G.T.prevF d) := by
    rw [hT]; intro h; change G_p.T.vert d = G_p.toPlaneTri.oppLeft d at h; rw [h] at hd; omega
  have hXV : G.T.vert d ≠ G.T.vert (G.T.prevF (G.T.twin d)) := by
    rw [hT]; intro h; change G_p.T.vert d = G_p.toPlaneTri.oppRight d at h; rw [h] at hd; omega
  have hYU : G.T.head d ≠ G.T.vert (G.T.prevF d) := by
    rw [hT]; intro h; change G_p.T.head d = G_p.toPlaneTri.oppLeft d at h; rw [h] at hd; omega
  have hYV : G.T.head d ≠ G.T.vert (G.T.prevF (G.T.twin d)) := by
    rw [hT]; intro h; change G_p.T.head d = G_p.toPlaneTri.oppRight d at h; rw [h] at hd; omega
  have hUV : G.T.vert (G.T.prevF d) ≠ G.T.vert (G.T.prevF (G.T.twin d)) := by rw [hT]; exact hneLR
  let G' := G.flip d hdisj hXY hXU hXV hYU hYV hUV
  have hG'_twin : ∀ e : D, G'.T.twin e = G_p.T.twin e := fun e => by
    change G.T.twin e = G_p.T.twin e; rw [hT]
  have hG'_vert : ∀ e : D, G'.T.vert e =
      if e = d then G_p.toPlaneTri.oppRight d
      else if e = G_p.T.twin d then G_p.toPlaneTri.oppLeft d
      else G_p.T.vert e := fun e => by
    change (G.T.flip d hdisj).vert e = _
    rw [flip_vert_eq G.T d hdisj e, hT]; rfl
  have hG'_head : ∀ e : D, G'.T.head e =
      if G_p.T.twin e = d then G_p.toPlaneTri.oppRight d
      else if e = d then G_p.toPlaneTri.oppLeft d
      else G_p.T.head e := fun e => by
    unfold DartTri.head; rw [hG'_twin e, hG'_vert (G_p.T.twin e)]
    by_cases h1 : G_p.T.twin e = d
    · simp [h1]
    · by_cases h2 : e = d
      · subst h2; simp [h1]
      · have hne : G_p.T.twin e ≠ G_p.T.twin d := fun h => h2 (by rw [← G_p.T.twin_invol e, h, G_p.T.twin_invol])
        simp [h1, h2, hne]
  have hG'_deg : ∀ v : V, (G'.deg v : ℤ) = (G_p.deg v : ℤ) -
      (if v = G_p.T.vert d ∨ v = G_p.T.head d then 1 else 0) +
      (if v = G_p.toPlaneTri.oppLeft d ∨ v = G_p.toPlaneTri.oppRight d then 1 else 0) := by
    intro v
    change ((if v = G.T.vert d then G.deg (G.T.vert d) - 1
      else if v = G.T.head d then G.deg (G.T.head d) - 1
      else if v = G.toPlaneTri.oppLeft d then G.deg (G.toPlaneTri.oppLeft d) + 1
      else if v = G.toPlaneTri.oppRight d then G.deg (G.toPlaneTri.oppRight d) + 1
      else G.deg v : ℕ) : ℤ) = _
    have hoL : G.toPlaneTri.oppLeft d = G_p.toPlaneTri.oppLeft d := by rw [hG]
    have hoR : G.toPlaneTri.oppRight d = G_p.toPlaneTri.oppRight d := by rw [hG]
    rw [hT, hoL, hoR, hdeg_eq, hdeg_eq, hdeg_eq, hdeg_eq, hdeg_eq]
    by_cases h1 : v = G_p.T.vert d
    · subst h1
      have hnL : G_p.T.vert d ≠ G_p.toPlaneTri.oppLeft d := fun h => by rw [h] at hd; omega
      have hnR : G_p.T.vert d ≠ G_p.toPlaneTri.oppRight d := fun h => by rw [h] at hd; omega
      simp [hnL, hnR]; omega
    by_cases h2 : v = G_p.T.head d
    · subst h2
      have hnL : G_p.T.head d ≠ G_p.toPlaneTri.oppLeft d := fun h => by rw [h] at hd; omega
      have hnR : G_p.T.head d ≠ G_p.toPlaneTri.oppRight d := fun h => by rw [h] at hd; omega
      simp [h1, hnL, hnR]; omega
    by_cases h3 : v = G_p.toPlaneTri.oppLeft d
    · subst h3; simp [h1, h2]
    by_cases h4 : v = G_p.toPlaneTri.oppRight d
    · subst h4; simp [h1, h2, h3]
    · simp [h1, h2, h3, h4]
  refine ⟨G', ?_, ?_, hG'_deg, ?_, ?_, ?_, hG'_twin, hG'_vert⟩
  · -- `totalP = 2`: reuse `flip_one_crit` degree formula on `G'`? Compute directly from `hG'_deg`!
    obtain ⟨G0, hP0, _, hdeg0, _, _, _, _, _⟩ := flip_one_crit G G_p hG hP4 hd
    have hdeq : ∀ v, G'.deg v = G0.deg v := fun v => by
      have h1 := hG'_deg v; have h2 := hdeg0 v; omega
    unfold PlaneTri.totalP
    have hS : G'.toPlaneTri.suppV ∪ G0.toPlaneTri.suppV = G0.toPlaneTri.suppV ∪ G'.toPlaneTri.suppV := Finset.union_comm _ _
    have hs1 : ∑ v ∈ G'.toPlaneTri.suppV, G'.toPlaneTri.posExc v =
        ∑ v ∈ G'.toPlaneTri.suppV ∪ G0.toPlaneTri.suppV, G'.toPlaneTri.posExc v :=
      Finset.sum_subset Finset.subset_union_left fun v _ hnot => by
        have h6 := G'.deg_eq_six_of_notMem v hnot; unfold PlaneTri.posExc; omega
    have hs2 : ∑ v ∈ G0.toPlaneTri.suppV, G0.toPlaneTri.posExc v =
        ∑ v ∈ G'.toPlaneTri.suppV ∪ G0.toPlaneTri.suppV, G0.toPlaneTri.posExc v :=
      Finset.sum_subset Finset.subset_union_right fun v _ hnot => by
        have h6 := G0.deg_eq_six_of_notMem v hnot; unfold PlaneTri.posExc; omega
    rw [hs1, show (∑ v ∈ G'.toPlaneTri.suppV ∪ G0.toPlaneTri.suppV, G'.toPlaneTri.posExc v) =
        ∑ v ∈ G'.toPlaneTri.suppV ∪ G0.toPlaneTri.suppV, G0.toPlaneTri.posExc v from
      Finset.sum_congr rfl fun v _ => by unfold PlaneTri.posExc; rw [hdeq v], ← hs2]
    exact hP0
  · intro v; have h := hG'_deg v; have h4 := hdeg4 v
    by_cases hv1 : v = G_p.T.vert d
    · rw [hv1] at h ⊢; have := hd.1; split_ifs at h <;> omega
    by_cases hv2 : v = G_p.T.head d
    · rw [hv2] at h ⊢; have := hd.2.1; split_ifs at h <;> omega
    · simp only [hv1, hv2, or_self, ite_false, sub_zero] at h; split_ifs at h <;> omega
  · intro e he
    have he' : e ∉ dartDia G.T d := by rwa [hT]
    have hfo := flip_outside_eq G.T d hdisj he'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change G.T.twin e = G_p.T.twin e; rw [hT]
    · change (G.T.flip d hdisj).nextF e = G_p.T.nextF e; rw [hfo.2.1, hT]
    · change (G.T.flip d hdisj).prevF e = G_p.T.prevF e; rw [hfo.2.2.1, hT]
    · change (G.T.flip d hdisj).vert e = G_p.T.vert e; rw [hfo.2.2.2.1, hT]
    · unfold DartTri.head; rw [hG'_twin e, hG'_vert (G_p.T.twin e)]
      have hne1 : G_p.T.twin e ≠ d := fun h => he (by
        have := congrArg G_p.T.twin h; rw [G_p.T.twin_invol] at this
        rw [this]; simp [dartDia])
      have hne2 : G_p.T.twin e ≠ G_p.T.twin d := fun h => he (by
        have := congrArg G_p.T.twin h; rw [G_p.T.twin_invol, G_p.T.twin_invol] at this
        rw [this]; simp [dartDia])
      simp [hne1, hne2]
  · intro x y h1 h2 ⟨e, hev, heh⟩
    have hne1 : e ≠ d := by
      intro h; rw [h] at hev heh
      rcases h1 with h1 | h1
      · exact h1 hev.symm
      · exact h1 heh.symm
    have hne2 : e ≠ G_p.T.twin d := by
      intro h; rw [h] at hev heh
      have htv : G_p.T.vert (G_p.T.twin d) = G_p.T.head d := rfl
      have hth : G_p.T.head (G_p.T.twin d) = G_p.T.vert d := by unfold DartTri.head; rw [G_p.T.twin_invol]
      rcases h2 with h2 | h2
      · exact h2 (hev.symm.trans htv)
      · exact h2 (heh.symm.trans hth)
    have htw_ne : G_p.T.twin e ≠ d := fun h => hne2 (by rw [← G_p.T.twin_invol e, h])
    refine ⟨e, ?_, ?_⟩
    · rw [hG'_vert e]; simp [hne1, hne2, hev]
    · rw [hG'_head e]; simp [htw_ne, hne1, heh]
  · intro x y h1 h2 hno ⟨e, hev, heh⟩
    by_cases he1 : e = d
    · have hv1 := hG'_vert d; have hh1 := hG'_head d
      rw [he1] at hev heh; rw [hv1] at hev; rw [hh1] at heh
      have htw : G_p.T.twin d ≠ d := G_p.T.twin_ne d
      simp [htw] at hev heh
      rcases h2 with h | h
      · exact h hev.symm
      · exact h heh.symm
    by_cases he2 : e = G_p.T.twin d
    · have hv2 := hG'_vert (G_p.T.twin d); have hh2 := hG'_head (G_p.T.twin d)
      rw [he2] at hev heh; rw [hv2] at hev; rw [hh2] at heh
      have htw : G_p.T.twin d ≠ d := G_p.T.twin_ne d
      have hti : G_p.T.twin (G_p.T.twin d) = d := G_p.T.twin_invol d
      simp [htw, hti] at hev heh
      rcases h1 with h | h
      · exact h hev.symm
      · exact h heh.symm
    · have htw_ne : G_p.T.twin e ≠ d := fun h => he2 (by rw [← G_p.T.twin_invol e, h])
      rw [hG'_vert e] at hev; simp [he1, he2] at hev
      rw [hG'_head e] at heh; simp [htw_ne, he1] at heh
      exact hno ⟨e, hev, heh⟩

/-- Step 2 of `no_P4_P4`: if only the middle edge `b-c` of `a - b - c - d` is critical, contradiction
via `lemma_binary_edges`, `lemma_cycles_4_5`, `flip_one_crit`, `lemma_pairs`, and `lemma_strip`. -/
lemma p4_kill_mid_only (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (hnod : ([a, b, c, d] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c) (hcd : G_p.toPlaneTri.adj c d)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d)
    (hno_bd : ¬ G_p.toPlaneTri.adj b d)
    (hnc_ab : ¬ G_p.isCriticalEdge a b) (hnc_cd : ¬ G_p.isCriticalEdge c d)
    (hc_bc : G_p.isCriticalEdge b c) : False := by
  have hP4_le : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hdeg4 : ∀ v : V, 4 ≤ G_p.deg v := G_p.deg_ge_four
  have hkill_U1d : ∀ {a b c d U1 : V},
      ([a, b, c, d] : List V).Nodup →
      (G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7) →
      G_p.toPlaneTri.adj a b → G_p.toPlaneTri.adj b c → G_p.toPlaneTri.adj c d →
      ¬ G_p.toPlaneTri.adj a c → ¬ G_p.toPlaneTri.adj a d → ¬ G_p.toPlaneTri.adj b d →
      G_p.isCriticalEdge b c → G_p.deg U1 = 6 → G_p.toPlaneTri.boundsFace a b U1 →
      G_p.toPlaneTri.adj U1 d → False := by
    intro a b c d U1 hnod hdeg7 hab hbc hcd hno_ac hno_ad hno_bd hc_bc hU1_6 hbfU1 hU1d
    have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
    have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
    have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
    have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
    have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
    have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
    have h_cd : c ≠ d := hn.2.2.1
    obtain ⟨dbc, hbv, hbh, hpb, hpc, hbL, hbR⟩ := crit_dart G_p hc_bc
    set oL := G_p.toPlaneTri.oppLeft dbc
    set oR := G_p.toPlaneTri.oppRight dbc
    have hU1a := G_p.boundsFace_adj_and_opp hbfU1
    have hU1_n4 : U1 ≠ a ∧ U1 ≠ b ∧ U1 ≠ c ∧ U1 ≠ d :=
      ⟨fun h => by rw [h] at hU1_6; omega, fun h => by rw [h] at hU1_6; omega,
       fun h => by rw [h] at hU1_6; omega, fun h => by rw [h] at hU1_6; omega⟩
    have hU1_nc : ¬ G_p.toPlaneTri.adj U1 c := fun h => by
      rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hbv hbh
        hU1a.2.2.1 (G_p.toPlaneTri.adj_symm h) with hL | hR
      · exact absurd (hL ▸ hU1_6 : G_p.deg (G_p.toPlaneTri.oppLeft dbc) = 6) (ne_of_lt hbL)
      · exact absurd (hR ▸ hU1_6 : G_p.deg (G_p.toPlaneTri.oppRight dbc) = 6) (ne_of_lt hbR)
    have hC4 : G_p.toPlaneTri.isChordless [b, c, d, U1] := by
      refine ⟨by simp, by simp [h_bc, h_bd, hU1_n4.2.1.symm, h_cd, hU1_n4.2.2.1.symm, hU1_n4.2.2.2.symm], ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact hbc
        · exact hcd
        · exact G_p.toPlaneTri.adj_symm hU1d
        · simp only [List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm hU1a.2.2.1
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
          | exact absurd rfl h1' | exact absurd rfl h2'
          | exact hno_bd | exact hno_bd ∘ G_p.toPlaneTri.adj_symm
          | exact hU1_nc | exact hU1_nc ∘ G_p.toPlaneTri.adj_symm
    obtain ⟨M, hM_not, hM4, hM_adj, hM_only⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
    have hM_n4 : M ≠ a ∧ M ≠ b ∧ M ≠ c ∧ M ≠ d ∧ M ≠ U1 :=
      ⟨fun h => by rw [h] at hM4; omega, fun h => hM_not (by simp [h]),
       fun h => hM_not (by simp [h]), fun h => hM_not (by simp [h]),
       fun h => hM_not (by simp [h])⟩
    have hM_na : ¬ G_p.toPlaneTri.adj M a := fun h => by
      have hm := hM_only a h
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h' | h' | h' | h'
      · exact h_ab h'
      · exact h_ac h'
      · exact h_ad h'
      · exact hU1_n4.1 h'.symm
    have hM_opp : M = oL ∨ M = oR :=
      G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hbv hbh
        (G_p.toPlaneTri.adj_symm (hM_adj b (by simp))) (G_p.toPlaneTri.adj_symm (hM_adj c (by simp)))
    have hbf_U1dM : G_p.toPlaneTri.boundsFace U1 d M :=
      G_p.three_cycle_facial U1 d M hU1d (G_p.toPlaneTri.adj_symm (hM_adj d (by simp))) (hM_adj U1 (by simp))
    -- Flip `b-c` → `G'` with `(a:7, d:7, M:5, w₂:5)`!
    obtain ⟨G', hP'2, hdeg'4, hdeg'_eq, hout, hadj_gen, hno_adj_gen, htwin_eq, hveq⟩ :=
      flip_one_crit_ext G G_p hG hP4 (d := dbc) ⟨hbv ▸ hpb, hbh ▸ hpc, hbL, hbR⟩
    have hdeg'_calc : ∀ v, (G'.deg v : ℤ) = (G_p.deg v : ℤ) -
        (if v = b ∨ v = c then 1 else 0) + (if v = oL ∨ v = oR then 1 else 0) := fun v => by
      have h := hdeg'_eq v; rw [hbv, hbh] at h; exact h
    have hoL_n4 : oL ≠ a ∧ oL ≠ b ∧ oL ≠ c ∧ oL ≠ d :=
      ⟨fun h => by rw [h] at hbL; omega, fun h => by rw [h] at hbL; omega,
       fun h => by rw [h] at hbL; omega, fun h => by rw [h] at hbL; omega⟩
    have hoR_n4 : oR ≠ a ∧ oR ≠ b ∧ oR ≠ c ∧ oR ≠ d :=
      ⟨fun h => by rw [h] at hbR; omega, fun h => by rw [h] at hbR; omega,
       fun h => by rw [h] at hbR; omega, fun h => by rw [h] at hbR; omega⟩
    have hd'a : G'.deg a = 7 := by
      have h := hdeg'_calc a; simp [h_ab, h_ac, hoL_n4.1.symm, hoR_n4.1.symm, hdeg7.1] at h; omega
    have hd'd : G'.deg d = 7 := by
      have h := hdeg'_calc d; simp [h_bd.symm, h_cd.symm, hoL_n4.2.2.2.symm, hoR_n4.2.2.2.symm, hdeg7.2.2.2] at h; omega
    have hdeg'5 := no_deg4_after_flip G' hP'2 hdeg'4 h_ad hd'a hd'd
    have hd'M : G'.deg M = 5 := by
      have h := hdeg'_calc M
      rw [ite_eq_right (by rintro (h' | h'); exact hM_n4.2.1 h'; exact hM_n4.2.2.1 h'),
          ite_eq_left hM_opp, hM4] at h; omega
    obtain ⟨w2, hw2a, hw2d, hw2M, hw2_5, honly'⟩ := second_deg5_of_flip G' hP'2 hdeg'5 h_ad hd'a hd'd hd'M
    have hdM' : G'.toPlaneTri.adj d M :=
      hadj_gen d M (Or.inl (hbv ▸ h_bd.symm)) (Or.inr (hbv ▸ hM_n4.2.1)) (G_p.toPlaneTri.adj_symm (hM_adj d (by simp)))
    have haw2' : G'.toPlaneTri.adj a w2 :=
      lemma_pairs G' d a M w2 h_ad.symm hM_n4.2.2.2.1.symm hw2d.symm hM_n4.1.symm hw2a.symm hw2M.symm
        hd'd hd'a hd'M hw2_5
        (fun w hw => by rcases honly' w hw with rfl | rfl | rfl | rfl <;> tauto) hdM'
    -- `a ≁ d` in `G'` (since flipping `b-c` only adds `oL-oR`, and `oL, oR ∉ {a, d}`)!
    have hno_ad' : ¬ G'.toPlaneTri.adj a d :=
      hno_adj_gen a d (Or.inl hoL_n4.1.symm) (Or.inl hoR_n4.1.symm) hno_ad
    -- Take `e_Ud` and `e_dM` directly from `G_p` (both preserved identically in `G'` since they avoid `{b, c}`!)
    obtain ⟨e_aU, haUv_p, haUh_p⟩ := hU1a.2.1
    obtain ⟨e_Ud, hUdv_p, hUdh_p⟩ := hU1d
    obtain ⟨e_dM, hdMv_p, hdMh_p⟩ := G_p.toPlaneTri.adj_symm (hM_adj d (by simp))
    have hnot_dia_bc : ∀ e : D, G_p.T.vert e ≠ b → G_p.T.vert e ≠ c →
        G_p.T.head e ≠ b → G_p.T.head e ≠ c → e ∉ dartDia G_p.T dbc := by
      intro e hvb hvc hhb hhc hmem
      simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hvb hbv
      · exact hvc (by rw [G_p.T.vert_nextF]; exact hbh)
      · exact hhb (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hbv)
      · exact hvc hbh
      · exact hvb (by rw [G_p.T.vert_nextF, G_p.T.twin_invol]; exact hbv)
      · exact hhc (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hbh)
    have haU_out := hout e_aU (hnot_dia_bc e_aU (haUv_p ▸ h_ab) (haUv_p ▸ h_ac) (haUh_p ▸ hU1_n4.2.1) (haUh_p ▸ hU1_n4.2.2.1))
    have hUd_out := hout e_Ud (hnot_dia_bc e_Ud (hUdv_p ▸ hU1_n4.2.1) (hUdv_p ▸ hU1_n4.2.2.1) (hUdh_p ▸ h_bd.symm) (hUdh_p ▸ h_cd.symm))
    have hdM_out := hout e_dM (hnot_dia_bc e_dM (hdMv_p ▸ h_bd.symm) (hdMv_p ▸ h_cd.symm) (hdMh_p ▸ hM_n4.2.1) (hdMh_p ▸ hM_n4.2.2.1))
    have haUv : G'.T.vert e_aU = a := haU_out.2.2.2.1.trans haUv_p
    have haUh : G'.T.head e_aU = U1 := haU_out.2.2.2.2.trans haUh_p
    have hUdv : G'.T.vert e_Ud = U1 := hUd_out.2.2.2.1.trans hUdv_p
    have hUdh : G'.T.head e_Ud = d := hUd_out.2.2.2.2.trans hUdh_p
    have hdMv : G'.T.vert e_dM = d := hdM_out.2.2.2.1.trans hdMv_p
    have hdMh : G'.T.head e_dM = M := hdM_out.2.2.2.2.trans hdMh_p
    obtain ⟨e_aw2, haw2v, haw2h⟩ := haw2'
    have hP_path : DartPath G'.T [e_aU, e_Ud] := by
      refine ⟨by simp, ?_⟩
      intro ⟨i, hi⟩; simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this; exact haUh.trans hUdv.symm
    have hP_short : IsShortestDartPath G'.T a d [e_aU, e_Ud] := by
      refine ⟨hP_path, haUv, hUdh, fun Q hQ hQs hQe => ?_⟩
      by_contra hlt; push Not at hlt
      simp only [List.length_cons, List.length_nil] at hlt
      have hQ1 : Q.length = 1 := by have := List.length_pos_of_ne_nil hQ.1; omega
      obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp hQ1
      exact hno_ad' ⟨e, hQs, hQe⟩
    have honly_iff : ∀ w : V, G'.deg w ≠ 6 ↔ w = a ∨ w = d ∨ w = w2 ∨ w = M := fun w => by
      constructor
      · intro hw; rcases honly' w hw with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | rfl | rfl | rfl) <;> omega
    have hstrip := lemma_strip G' a d w2 M h_ad hw2a.symm hM_n4.1.symm hw2d.symm hM_n4.2.2.2.1.symm hw2M
      hd'a hd'd hw2_5 hd'M (fun w hw => (honly_iff w).mp hw) e_aw2 e_dM haw2v haw2h hdMv hdMh [e_aU, e_Ud] hP_short
    have hrot_d_eq : ∀ e : D, G_p.T.vert e = d →
        G'.T.vert e = d ∧ G'.T.rotVInv e = G_p.T.rotVInv e := by
      intro e hed
      have htw_out : G_p.T.twin e ∉ dartDia G_p.T dbc := by
        intro hmem
        simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hhd : G_p.T.head (G_p.T.twin e) = d := by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hed
        rcases hmem with h | h | h | h | h | h
        · rw [h] at hhd; exact h_cd.symm (hhd.symm.trans hbh)
        · rw [h] at hhd
          have h1 : G_p.T.head (G_p.T.nextF dbc) = oL := by
            change G_p.T.vert (G_p.T.twin (G_p.T.nextF dbc)) = G_p.T.vert (G_p.T.prevF dbc)
            rw [← G_p.T.vert_nextF]; rfl
          exact hoL_n4.2.2.2 (h1.symm.trans hhd)
        · rw [h] at hhd; exact h_bd.symm (hhd.symm.trans (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hbv))
        · rw [h] at hhd; exact h_bd.symm (hhd.symm.trans (by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hbv))
        · rw [h] at hhd
          have h1 : G_p.T.head (G_p.T.nextF (G_p.T.twin dbc)) = oR := by
            change G_p.T.vert (G_p.T.twin (G_p.T.nextF (G_p.T.twin dbc))) = G_p.T.vert (G_p.T.prevF (G_p.T.twin dbc))
            rw [← G_p.T.vert_nextF]; rfl
          exact hoR_n4.2.2.2 (h1.symm.trans hhd)
        · rw [h] at hhd; exact h_cd.symm (hhd.symm.trans (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact hbh))
      have he_out : e ∉ dartDia G_p.T dbc := by
        intro hmem
        simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h
        · rw [h] at hed; exact h_bd.symm (hed.symm.trans hbv)
        · rw [h] at hed; exact h_cd.symm (hed.symm.trans (by rw [G_p.T.vert_nextF]; exact hbh))
        · exact hoL_n4.2.2.2 (by change G_p.T.vert (G_p.T.prevF dbc) = d; rw [← h]; exact hed)
        · rw [h] at hed; exact h_cd.symm (hed.symm.trans hbh)
        · rw [h] at hed; exact h_bd.symm (hed.symm.trans (by rw [G_p.T.vert_nextF, G_p.T.twin_invol]; exact hbv))
        · exact hoR_n4.2.2.2 (by change G_p.T.vert (G_p.T.prevF (G_p.T.twin dbc)) = d; rw [← h]; exact hed)
      refine ⟨(hout e he_out).2.2.2.1.trans hed, ?_⟩
      unfold DartTri.rotVInv
      rw [htwin_eq e, (hout (G_p.T.twin e) htw_out).2.1]
    have hiter_eq : ∀ n e, G_p.T.vert e = d → G'.T.rotVInv^[n] e = G_p.T.rotVInv^[n] e := by
      intro n e hed; induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hv_n : G_p.T.vert (G_p.T.rotVInv^[n] e) = d := by
          clear ih; induction n with
          | zero => exact hed
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            unfold DartTri.rotVInv; rw [G_p.T.vert_nextF, G_p.T.twin_invol]; exact ihm
        exact (hrot_d_eq _ hv_n).2
    have htw_eq_e : G'.T.twin e_Ud = G_p.T.twin e_Ud := htwin_eq e_Ud
    have htw_v_p : G_p.T.vert (G_p.T.twin e_Ud) = d := hUdh_p
    have htw_h_p : G_p.T.head (G_p.T.twin e_Ud) = U1 := by
      unfold DartTri.head; rw [G_p.T.twin_invol]; exact hUdv_p
    have hstrip_gap := hstrip.2.2.2
    have hget_last : ([e_aU, e_Ud] : List D).getLast (by simp) = e_Ud := rfl
    rw [hget_last] at hstrip_gap
    have hcontra : ∀ (j k : ℕ), 0 < k → k < 7 → G_p.T.rotVInv^[j] (G_p.T.twin e_Ud) =
        G_p.T.rotVInv^[j + k] (G_p.T.twin e_Ud) → False := fun j k hk0 hk7 heq => by
      have hin : ∀ n x, G_p.T.rotV^[n] (G_p.T.rotVInv^[n] x) = x := fun n x => by
        induction n generalizing x with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', G_p.T.rotV_rotVInv, ih]
      have h1 : G_p.T.rotVInv^[k] (G_p.T.twin e_Ud) = G_p.T.twin e_Ud := by
        have := congrArg (G_p.T.rotV^[j]) heq
        rw [hin j _, Function.iterate_add_apply, hin j _] at this
        exact this.symm
      have h2 : G_p.T.rotV^[k] (G_p.T.twin e_Ud) = G_p.T.twin e_Ud := by
        have := congrArg (G_p.T.rotV^[k]) h1; rw [hin k _] at this; exact this.symm
      exact G_p.rotV_inj_lt (G_p.T.twin e_Ud) k hk0 (by rw [htw_v_p, hdeg7.2.2.2]; exact hk7) h2
    have hM_opp_p : G_p.toPlaneTri.oppLeft (G_p.T.twin e_Ud) = M ∨ G_p.toPlaneTri.oppRight (G_p.T.twin e_Ud) = M := by
      have hbf_rev : G_p.toPlaneTri.boundsFace d U1 M := by
        rcases hbf_U1dM with h1 | h2; exact Or.inr h1; exact Or.inl h2
      exact (G_p.boundsFace_adj_and_opp hbf_rev).2.2.2.1 (G_p.T.twin e_Ud) (Or.inl ⟨htw_v_p, htw_h_p⟩)
    have hgap_16 : G_p.T.rotVInv^[6] (G_p.T.twin e_Ud) = e_dM ∨ G_p.T.rotVInv^[1] (G_p.T.twin e_Ud) = e_dM := by
      have hin : ∀ n x, G_p.T.rotVInv^[n] (G_p.T.rotV^[n] x) = x := fun n x => by
        induction n generalizing x with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', G_p.T.rotVInv_rotV, ih]
      have h7 : G_p.T.rotVInv^[7] (G_p.T.twin e_Ud) = G_p.T.twin e_Ud := by
        have := G_p.rotV_pow_deg (G_p.T.twin e_Ud); rw [htw_v_p, hdeg7.2.2.2] at this
        have := congrArg (G_p.T.rotVInv^[7]) this; rw [hin 7 _] at this; exact this.symm
      rcases hM_opp_p with hL | hR
      · left
        have hrot_h : G_p.T.head (G_p.T.rotV (G_p.T.twin e_Ud)) = M := by
          unfold DartTri.head DartTri.rotV; rw [G_p.T.twin_invol]; exact hL
        have heq_r : G_p.T.rotV (G_p.T.twin e_Ud) = e_dM :=
          G_p.no_parallel _ _ ((G_p.T.vert_rotV _).trans (htw_v_p.trans hdMv_p.symm)) (hrot_h.trans hdMh_p.symm)
        rw [← heq_r]
        have h2 : G_p.T.rotVInv^[6] (G_p.T.twin e_Ud) = G_p.T.rotV (G_p.T.rotVInv^[7] (G_p.T.twin e_Ud)) := by
          rw [show G_p.T.rotVInv^[7] (G_p.T.twin e_Ud) = G_p.T.rotVInv (G_p.T.rotVInv^[6] (G_p.T.twin e_Ud)) from
            Function.iterate_succ_apply' _ 6 _, G_p.T.rotV_rotVInv]
        rw [h2, h7]
      · right
        have hrot_h : G_p.T.head (G_p.T.rotVInv (G_p.T.twin e_Ud)) = M := by
          unfold DartTri.head DartTri.rotVInv
          unfold PlaneTri.oppRight DartTri.prevF at hR
          rw [← G_p.T.vert_nextF]; exact hR
        have hv1 : G_p.T.vert (G_p.T.rotVInv (G_p.T.twin e_Ud)) = d := by
          unfold DartTri.rotVInv; rw [G_p.T.vert_nextF, G_p.T.twin_invol]; exact htw_v_p
        exact G_p.no_parallel _ _ (hv1.trans hdMv_p.symm) (hrot_h.trans hdMh_p.symm)
    rcases hstrip_gap with ⟨_, h2⟩ | ⟨_, h5⟩ <;> rcases hgap_16 with h6 | h1
    · rw [htw_eq_e, hiter_eq 2 _ htw_v_p] at h2; exact hcontra 2 4 (by omega) (by omega) (h2.trans h6.symm)
    · rw [htw_eq_e, hiter_eq 2 _ htw_v_p] at h2; exact hcontra 1 1 (by omega) (by omega) (h1.trans h2.symm)
    · rw [htw_eq_e, hiter_eq 5 _ htw_v_p] at h5; exact hcontra 5 1 (by omega) (by omega) (h5.trans h6.symm)
    · rw [htw_eq_e, hiter_eq 5 _ htw_v_p] at h5; exact hcontra 1 4 (by omega) (by omega) (h1.trans h5.symm)
  -- Obtain witnesses `U₁` for `a-b` and `V₁` for `c-d`!
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
  have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
  have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
  have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
  have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
  have h_cd : c ≠ d := hn.2.2.1
  obtain ⟨U1, hU1_6, hbfU1⟩ := G_p.noncritical_has_witness hP4_le (by omega) (by omega) hab hnc_ab
  obtain ⟨V1, hV1_6, hbfV1⟩ := G_p.noncritical_has_witness hP4_le (by omega) (by omega) hcd hnc_cd
  have hU1a := G_p.boundsFace_adj_and_opp hbfU1
  have hV1c := G_p.boundsFace_adj_and_opp hbfV1
  have hU1_n4 : U1 ≠ a ∧ U1 ≠ b ∧ U1 ≠ c ∧ U1 ≠ d :=
    ⟨fun h => by rw [h] at hU1_6; omega, fun h => by rw [h] at hU1_6; omega,
     fun h => by rw [h] at hU1_6; omega, fun h => by rw [h] at hU1_6; omega⟩
  have hV1_n4 : V1 ≠ a ∧ V1 ≠ b ∧ V1 ≠ c ∧ V1 ≠ d :=
    ⟨fun h => by rw [h] at hV1_6; omega, fun h => by rw [h] at hV1_6; omega,
     fun h => by rw [h] at hV1_6; omega, fun h => by rw [h] at hV1_6; omega⟩
  obtain ⟨dbc, hbv, hbh, _, _, hbL, hbR⟩ := crit_dart G_p hc_bc
  have hU1_nc : ¬ G_p.toPlaneTri.adj U1 c := fun h => by
    rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hbv hbh
      hU1a.2.2.1 (G_p.toPlaneTri.adj_symm h) with hL | hR
    · exact absurd (hL ▸ hU1_6 : G_p.deg (G_p.toPlaneTri.oppLeft dbc) = 6) (ne_of_lt hbL)
    · exact absurd (hR ▸ hU1_6 : G_p.deg (G_p.toPlaneTri.oppRight dbc) = 6) (ne_of_lt hbR)
  have hV1_nb : ¬ G_p.toPlaneTri.adj V1 b := fun h => by
    rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hbv hbh
      (G_p.toPlaneTri.adj_symm h) hV1c.2.1 with hL | hR
    · exact absurd (hL ▸ hV1_6 : G_p.deg (G_p.toPlaneTri.oppLeft dbc) = 6) (ne_of_lt hbL)
    · exact absurd (hR ▸ hV1_6 : G_p.deg (G_p.toPlaneTri.oppRight dbc) = 6) (ne_of_lt hbR)
  have hU1_ne_V1 : U1 ≠ V1 := fun h => by subst h; exact hV1_nb (G_p.toPlaneTri.adj_symm hU1a.2.2.1)
  have hno_U1V1 : ¬ G_p.toPlaneTri.adj U1 V1 := fun hUV => by
    have hC4 : G_p.toPlaneTri.isChordless [b, c, V1, U1] := by
      refine ⟨by simp, by simp [h_bc, hV1_n4.2.1.symm, hU1_n4.2.1.symm, hV1_n4.2.2.1.symm, hU1_n4.2.2.1.symm, hU1_ne_V1.symm], ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact hbc
        · exact hV1c.2.1
        · exact G_p.toPlaneTri.adj_symm hUV
        · simp only [List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm hU1a.2.2.1
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
          | exact absurd rfl h1' | exact absurd rfl h2'
          | exact hV1_nb | exact hV1_nb ∘ G_p.toPlaneTri.adj_symm
          | exact hU1_nc | exact hU1_nc ∘ G_p.toPlaneTri.adj_symm
    obtain ⟨M, _, hM4, _, hM_only⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
    refine G_p.deg4_disj_two_pos_impossible (by omega) (by omega) h_ad hno_ad hM4 ?_ ?_
    · intro h; have hm := hM_only a h; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h' | h' | h' | h'
      · exact h_ab h'
      · exact h_ac h'
      · exact hV1_n4.1 h'.symm
      · exact hU1_n4.1 h'.symm
    · intro h; have hm := hM_only d h; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h' | h' | h' | h'
      · exact h_bd.symm h'
      · exact h_cd.symm h'
      · exact hV1_n4.2.2.2 h'.symm
      · exact hU1_n4.2.2.2 h'.symm
  by_cases hU1d : G_p.toPlaneTri.adj U1 d
  · exact hkill_U1d hnod hdeg7 hab hbc hcd hno_ac hno_ad hno_bd hc_bc hU1_6 hbfU1 hU1d
  by_cases hV1a : G_p.toPlaneTri.adj V1 a
  · have hbfV1' : G_p.toPlaneTri.boundsFace d c V1 := by
      rcases hbfV1 with h1 | h2; exact Or.inr h1; exact Or.inl h2
    exact hkill_U1d (by simp [h_cd.symm, h_bd.symm, h_ad.symm, h_bc.symm, h_ac.symm, h_ab.symm])
      ⟨hdeg7.2.2.2, hdeg7.2.2.1, hdeg7.2.1, hdeg7.1⟩
      (G_p.toPlaneTri.adj_symm hcd) (G_p.toPlaneTri.adj_symm hbc) (G_p.toPlaneTri.adj_symm hab)
      (fun h => hno_bd (G_p.toPlaneTri.adj_symm h)) (fun h => hno_ad (G_p.toPlaneTri.adj_symm h))
      (fun h => hno_ac (G_p.toPlaneTri.adj_symm h)) (G_p.isCriticalEdge_symm hc_bc) hV1_6 hbfV1' hV1a
  -- Neither `U₁ ~ d` nor `V₁ ~ a` → `{a, b, c, d, U₁, V₁}` has only `{s(b, c)}` unsupported!
  let X : Finset V := {a, b, c, d, U1, V1}
  have hmX : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ U1 ∈ X ∧ V1 ∈ X := by simp [X]
  have hbin := G_p.lemma_binary_edges X {s(b, c)} (fun e he => by
    rcases he with ⟨hve, hhe, hneL, hneR⟩
    simp only [Finset.mem_singleton]
    by_cases hbc_e : (G_p.T.vert e = b ∧ G_p.T.head e = c) ∨ (G_p.T.vert e = c ∧ G_p.T.head e = b)
    · rcases hbc_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact Sym2.eq_swap
    · exfalso
      have hno_tri : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X →
          G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q r → G_p.toPlaneTri.adj p r →
          (G_p.T.vert e = p ∨ G_p.T.vert e = q ∨ G_p.T.vert e = r) →
          (G_p.T.head e = p ∨ G_p.T.head e = q ∨ G_p.T.head e = r) → False :=
        fun hp hq hr hpq hqr hpr h1 h2 => no_unsupp_tri3 G_p hp hq hr hpq hqr hpr h1 h2 hneL hneR
      have hadj : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hve hhe
      rcases hve with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2 | h2
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hU1a.2.2.1 hU1a.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_ac hadj
      · rw [h1, h2] at hadj; exact hno_ad hadj
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hU1a.2.2.1 hU1a.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hV1a (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hU1a.2.2.1 hU1a.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hbc_e (Or.inl ⟨h1, h2⟩)
      · rw [h1, h2] at hadj; exact hno_bd hadj
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hU1a.2.2.1 hU1a.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hV1_nb (G_p.toPlaneTri.adj_symm hadj)
      · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
      · exact hbc_e (Or.inr ⟨h1, h2⟩)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hV1c.2.2.1 hV1c.2.1 (Or.inl h1) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hU1_nc (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hV1c.2.2.1 hV1c.2.1 (Or.inl h1) (Or.inr (Or.inr h2))
      · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
      · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hV1c.2.2.1 hV1c.2.1 (Or.inr (Or.inl h1)) (Or.inl h2)
      · exact G_p.no_loop e (h1.trans h2.symm)
      · rw [h1, h2] at hadj; exact hU1d (G_p.toPlaneTri.adj_symm hadj)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hV1c.2.2.1 hV1c.2.1 (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hU1a.2.2.1 hU1a.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
      · exact hno_tri hmX.1 hmX.2.1 hmX.2.2.2.2.1 hab hU1a.2.2.1 hU1a.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hU1_nc hadj
      · rw [h1, h2] at hadj; exact hU1d hadj
      · exact G_p.no_loop e (h1.trans h2.symm)
      · rw [h1, h2] at hadj; exact hno_U1V1 hadj
      · rw [h1, h2] at hadj; exact hV1a hadj
      · rw [h1, h2] at hadj; exact hV1_nb hadj
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hV1c.2.2.1 hV1c.2.1 (Or.inr (Or.inr h1)) (Or.inl h2)
      · exact hno_tri hmX.2.2.1 hmX.2.2.2.1 hmX.2.2.2.2.2 hcd hV1c.2.2.1 hV1c.2.1 (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
      · rw [h1, h2] at hadj; exact hno_U1V1 (G_p.toPlaneTri.adj_symm hadj)
      · exact G_p.no_loop e (h1.trans h2.symm))
  rw [Finset.card_singleton,
      Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hU1_n4.1.symm, hV1_n4.1.symm]),
      Finset.sum_insert (by simp [h_bc, h_bd, hU1_n4.2.1.symm, hV1_n4.2.1.symm]),
      Finset.sum_insert (by simp [h_cd, hU1_n4.2.2.1.symm, hV1_n4.2.2.1.symm]),
      Finset.sum_insert (by simp [hU1_n4.2.2.2.symm, hV1_n4.2.2.2.symm]),
      Finset.sum_insert (by simp [hU1_ne_V1]), Finset.sum_singleton] at hbin
  unfold PlaneTri.defc at hbin; omega

end ExcessLarge4P4

end Conjectures.ArxivProblems.TriangularMinusOneAux
