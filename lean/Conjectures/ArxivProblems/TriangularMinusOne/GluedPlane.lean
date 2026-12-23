import Conjectures.ArxivProblems.TriangularMinusOne.GluedPlaneEnclosure

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.3 (Part 5: Master `GluedPlane` assembly — `glued_three_cycle_facial`,
`glued_common_nbr_enclosure`, `gluedSimplePlaneTri`, `gluedPhysPlane`,
exterior-vertex neighbor bound, and `glued_plane_of_counterexample`) of the
Erdős–Oler conjecture proof (G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Part 1: Every 3-cycle in `gluedPlaneTri P` is facial (`glued_three_cycle_facial`) -/

theorem glued_three_cycle_facial {C : ContainerData} (P : PhysicalComplex C)
    (u v w : GluedVert C)
    (huv : (gluedPlaneTri P).adj u v) (hvw : (gluedPlaneTri P).adj v w)
    (hwu : (gluedPlaneTri P).adj w u) :
    (gluedPlaneTri P).boundsFace u v w := by
  let G := gluedHomotopyDiskPlane P
  have hne_uv : u ≠ v := fun h => by subst h; rcases huv with ⟨d, h1, h2⟩; exact glued_no_loop P d (h1.trans h2.symm)
  have hne_vw : v ≠ w := fun h => by subst h; rcases hvw with ⟨d, h1, h2⟩; exact glued_no_loop P d (h1.trans h2.symm)
  have hne_wu : w ≠ u := fun h => by subst h; rcases hwu with ⟨d, h1, h2⟩; exact glued_no_loop P d (h1.trans h2.symm)
  let L : List (GluedVert C) := [u, v, w]
  have hL3 : 3 ≤ L.length := by simp [L]
  have hLnod : L.Nodup := by simp [L, hne_uv, hne_vw, hne_wu.symm]
  have hLadj : ∀ i : Fin L.length,
      G.toPlaneTri.adj L[i] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))) := by
    rintro ⟨k, hk⟩; have hk3 : k < 3 := hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact huv
    · exact hvw
    · have h0 : (2 + 1) % L.length = 0 := by simp [L]
      simp only [h0]; exact hwu
  have hLchord : ∀ i j : Fin L.length,
      (i.val + 1) % L.length ≠ j.val → (j.val + 1) % L.length ≠ i.val →
      ¬ G.toPlaneTri.adj L[i] L[j] := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 ⟨d, hd1, hd2⟩
    have ha3 : a < 3 := ha; have hb3 : b < 3 := hb
    have h1' : (a + 1) % 3 ≠ b := h1; have h2' : (b + 1) % 3 ≠ a := h2
    have hab : a = b := by omega
    subst hab; exact glued_no_loop P d (hd1.trans hd2.symm)
  obtain ⟨intV, e_i, hdisj, hclosed, hopp, heuler, _, ht1, ht2, ht3, _, hfac⟩ :=
    cycle_enclosure_of_homotopy G (glued_no_loop P) (glued_no_parallel P) L hL3 hLnod hLadj hLchord
  -- Apply `glued_weight_ineq` to `a x = if x ∈ intV then -1 else 0` (`F_bad = ∅`)!
  let a : GluedVert C → ℝ := fun x => if x ∈ intV then -1 else 0
  have hface : ∀ d : GluedDart C P, (gluedPlaneTri P).faceExpr a d ≤ 2 := by
    intro d; unfold PlaneTri.faceExpr; dsimp only [a]; split_ifs <;> norm_num
  have hedge : ∀ d : GluedDart C P, d ∉ (∅ : Finset (GluedDart C P)) →
      (gluedPlaneTri P).edgeExpr a d ≤ 1 := by
    intro d _; unfold PlaneTri.edgeExpr; dsimp only [a]
    by_cases hL : (gluedPlaneTri P).oppLeft d ∈ intV <;>
      by_cases hR : (gluedPlaneTri P).oppRight d ∈ intV
    · rcases hopp d hL hR with (hv | hh) | ⟨i, j, hvi, hhj, h1, h2⟩
      · change (gluedPlaneTri P).T.vert d ∈ intV at hv
        simp only [hL, hR, hv, ↓reduceIte]; split_ifs <;> norm_num
      · change (gluedPlaneTri P).T.head d ∈ intV at hh
        simp only [hL, hR, hh, ↓reduceIte]; split_ifs <;> norm_num
      · exfalso; have hi3 : i.val < 3 := i.isLt; have hj3 : j.val < 3 := j.isLt
        have h1' : (i.val + 1) % 3 ≠ j.val := h1; have h2' : (j.val + 1) % 3 ≠ i.val := h2
        have hij : i = j := Fin.ext (by omega)
        subst hij; exact glued_no_loop P d (hvi.symm.trans hhj)
    · simp only [hL, hR, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hL, hR, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hL, hR, ↓reduceIte]; split_ifs <;> norm_num
  have hwall : ∀ v ∈ gluedWallV C,
      max 0 (a v - a (gluedWNext C v)) + max 0 (a v - a (gluedWPrev C v)) ≤ 12 / 5 := by
    intro x _; dsimp only [a]; split_ifs <;> norm_num
  have hwt := glued_weight_ineq P a ∅ (by simp) hface hedge hwall
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hwt
  have hsig_eq : (gluedPlaneTri P).sigma a = ∑ x ∈ intV, ((6 : ℝ) - (gluedDeg P x : ℝ)) := by
    have hsub : (gluedPlaneTri P).suppV ⊆ (gluedPlaneTri P).suppV ∪ intV := Finset.subset_union_left
    rw [(gluedPlaneTri P).sigma_eq_sum_of_supp_sub a hsub]
    have hsub2 : intV ⊆ (gluedPlaneTri P).suppV ∪ intV := Finset.subset_union_right
    rw [← Finset.sum_subset hsub2 (fun x _ hx => by simp only [a, hx, ↓reduceIte, zero_mul])]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [a, hx, ↓reduceIte]; unfold PlaneTri.defc; push_cast; change -1 * ((gluedDeg P x : ℝ) - 6) = _; ring
  have hsig_int : ∑ x ∈ intV, ((6 : ℤ) - (gluedDeg P x : ℤ)) = 3 * (intV.card : ℤ) - (e_i : ℤ) := by
    have hlen : (L.length : ℤ) = 3 := by simp [L]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (intV.card : ℤ) * 6 - ∑ x ∈ intV, (G.deg x : ℤ) = _
    rw [heuler, hlen]; ring
  have hsig_r : (gluedPlaneTri P).sigma a = ((3 * (intV.card : ℤ) - (e_i : ℤ)) : ℝ) := by
    rw [hsig_eq]
    have hcast : ∑ x ∈ intV, ((6 : ℝ) - (gluedDeg P x : ℝ)) =
        ((∑ x ∈ intV, ((6 : ℤ) - (gluedDeg P x : ℤ)) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, hsig_int]; push_cast; rfl
  have hle3 : 3 * (intV.card : ℤ) - (e_i : ℤ) ≤ 3 := by
    have hlt : ((3 * (intV.card : ℤ) - (e_i : ℤ) : ℤ) : ℝ) < 4 := by
      push_cast; rw [hsig_r] at hwt; push_cast at hwt; linarith
    have hlt' : (3 * (intV.card : ℤ) - (e_i : ℤ)) < 4 := by exact_mod_cast hlt
    omega
  have ht0 : intV.card = 0 := by
    by_cases hge3 : 3 ≤ intV.card
    · have := ht3 hge3; omega
    · by_cases h2 : intV.card = 2
      · have := (ht2 h2).1; omega
      · by_cases h1 : intV.card = 1
        · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
          have hei0 := ht1 (Finset.card_singleton z)
          simp only [Finset.sum_singleton, Finset.card_singleton, hei0] at heuler
          have hdz := glued_deg_ge_four P z
          have hlen : (L.length : ℤ) = 3 := by simp [L]
          change (G.deg z : ℤ) = _ at heuler; rw [hlen] at heuler
          change 4 ≤ G.deg z at hdz; omega
        · omega
  exact hfac ht0 (by simp [L])

/-! ### Part 2: Planar `K_{2, r}` common-neighbor enclosure (`glued_common_nbr_enclosure`) -/

section CommonNbrHelpers

variable {D V : Type*}

/-- Helper: propagate membership in a neighbor-closed set `intV` (disjoint from `C`) along ANY
dual walk `w` whose crossed edges never have BOTH endpoints in `C`! -/
private lemma prop_intV_along_dualWalk (G : PlaneTri D V) (S C_e : Finset D)
    (Cset intV : Finset V)
    (hclosed : ∀ a ∈ intV, ∀ w : V, G.adj a w → w ∈ intV ∨ w ∈ Cset)
    (hno_CC : ∀ d ∈ C_e, G.T.vert d ∉ Cset ∨ G.T.head d ∉ Cset) :
    ∀ (d : D) (w : List DartStep), DualWalkValid G.T S C_e d w →
      ∀ (u v : V),
        (u = G.T.vert d ∨ u = G.T.head d ∨ u = G.T.vert (G.T.prevF d)) → u ∈ intV →
        (v = G.T.vert (walkDart G.T d w) ∨ v = G.T.head (walkDart G.T d w) ∨
          v = G.T.vert (G.T.prevF (walkDart G.T d w))) → v ∉ Cset →
        v ∈ intV := by
  have hface_step : ∀ (x : D) (a b : V),
      (a = G.T.vert x ∨ a = G.T.head x ∨ a = G.T.vert (G.T.prevF x)) → a ∈ intV →
      (b = G.T.vert x ∨ b = G.T.head x ∨ b = G.T.vert (G.T.prevF x)) → b ∉ Cset →
      b ∈ intV := by
    intro x a b ha hai hb hbn
    have hadj_vh : G.adj (G.T.vert x) (G.T.head x) := ⟨x, rfl, rfl⟩
    have hadj_hp : G.adj (G.T.head x) (G.T.vert (G.T.prevF x)) :=
      ⟨G.T.nextF x, G.T.vert_nextF x, by unfold DartTri.head; rw [← G.T.vert_nextF]; rfl⟩
    have hadj_pv : G.adj (G.T.vert (G.T.prevF x)) (G.T.vert x) :=
      ⟨G.T.prevF x, rfl, by unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact hai
      | exact (hclosed _ hai _ hadj_vh).resolve_right hbn
      | exact (hclosed _ hai _ (G.adj_symm hadj_vh)).resolve_right hbn
      | exact (hclosed _ hai _ hadj_hp).resolve_right hbn
      | exact (hclosed _ hai _ (G.adj_symm hadj_hp)).resolve_right hbn
      | exact (hclosed _ hai _ hadj_pv).resolve_right hbn
      | exact (hclosed _ hai _ (G.adj_symm hadj_pv)).resolve_right hbn
  intro d w; induction w generalizing d with
  | nil => intro _ u v hu hui hv hvn; exact hface_step d u v hu hui hv hvn
  | cons st ss ih =>
    intro hvw u v hu hui hv hvn
    cases st with
    | nextF =>
      simp only [walkDart, stepDart] at hv ⊢
      have hu' : u = G.T.vert (G.T.nextF d) ∨ u = G.T.head (G.T.nextF d) ∨
          u = G.T.vert (G.T.prevF (G.T.nextF d)) := by
        rw [G.T.vert_nextF, G.T.prevF_nextF]
        have hh : G.T.head (G.T.nextF d) = G.T.vert (G.T.prevF d) := by
          unfold DartTri.head; rw [← G.T.vert_nextF]; rfl
        rw [hh]; tauto
      exact ih (G.T.nextF d) hvw.2 u v hu' hui hv hvn
    | prevF =>
      simp only [walkDart, stepDart] at hv ⊢
      have hu' : u = G.T.vert (G.T.prevF d) ∨ u = G.T.head (G.T.prevF d) ∨
          u = G.T.vert (G.T.prevF (G.T.prevF d)) := by
        have hh : G.T.head (G.T.prevF d) = G.T.vert d := by
          unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]
        have hp : G.T.vert (G.T.prevF (G.T.prevF d)) = G.T.head d := by
          have : G.T.prevF (G.T.prevF d) = G.T.nextF d := by unfold DartTri.prevF; rw [G.T.nextF_cube]
          rw [this, G.T.vert_nextF]; rfl
        rw [hh, hp]; tauto
      exact ih (G.T.prevF d) hvw.2 u v hu' hui hv hvn
    | twin =>
      simp only [walkDart, stepDart] at hv ⊢
      rcases hno_CC d hvw.1 with hnv | hnh
      · have hvi : G.T.vert d ∈ intV := hface_step d u (G.T.vert d) hu hui (Or.inl rfl) hnv
        have hvh : G.T.vert d = G.T.head (G.T.twin d) := by unfold DartTri.head; rw [G.T.twin_invol]
        exact ih (G.T.twin d) hvw.2 (G.T.vert d) v (Or.inr (Or.inl hvh)) hvi hv hvn
      · have hhi : G.T.head d ∈ intV := hface_step d u (G.T.head d) hu hui (Or.inr (Or.inl rfl)) hnh
        exact ih (G.T.twin d) hvw.2 (G.T.head d) v (Or.inl rfl) hhi hv hvn

/-- Packaged Jordan-cut data for a 4-cycle `[x, u, y, v]` inside a fixed enclosing disk `DiskD`. -/
private structure JordanCut4 {D V : Type*} (T : DartTri D V) (DiskD : Finset D) (d_bd : D)
    (x u y v : V) where
  S_in : Finset D
  Φ : D → ℤ
  s : ℤ
  hs : s = 1 ∨ s = -1
  hsub : S_in ⊆ DiskD
  hne : S_in.Nonempty
  hbd : d_bd ∉ S_in
  hnf : ∀ d ∈ S_in, T.nextF d ∈ S_in
  hΦ_nf : ∀ d ∈ DiskD, Φ (T.nextF d) = Φ d
  hΦ_tw : ∀ d ∈ DiskD, T.twin d ∈ DiskD → Φ (T.twin d) = Φ d +
    (if ∃ i : Fin ([x, u, y, v] : List V).length, T.vert d = ([x, u, y, v] : List V)[i] ∧
        T.head d = ([x, u, y, v] : List V)[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega)) then 1
     else if ∃ i : Fin ([x, u, y, v] : List V).length, T.head d = ([x, u, y, v] : List V)[i] ∧
        T.vert d = ([x, u, y, v] : List V)[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega)) then -1
     else 0)
  hΦ_bd : Φ d_bd = 0
  hΦ_val : ∀ d ∈ DiskD, Φ d = 0 ∨ Φ d = s
  hS_eq : S_in = DiskD.filter (fun d => Φ d ≠ 0)
  hB_cyc : ∀ d ∈ S_in, T.twin d ∉ S_in →
    ∃ i : Fin ([x, u, y, v] : List V).length,
      (T.vert d = ([x, u, y, v] : List V)[i] ∧
        T.head d = ([x, u, y, v] : List V)[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega))) ∨
      (T.head d = ([x, u, y, v] : List V)[i] ∧
        T.vert d = ([x, u, y, v] : List V)[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega)))
  hB_card : (S_in.filter (fun d => T.twin d ∉ S_in)).card = 4
  hL_sub : ([x, u, y, v] : List V).toFinset ⊆ S_in.image T.vert
  hint_full : ∀ a ∈ (S_in.image T.vert) \ ([x, u, y, v] : List V).toFinset,
    ∀ d : D, T.vert d = a → d ∈ S_in ∧ T.twin d ∈ S_in
  hdual : ∀ d₁ ∈ S_in, ∀ d₂ ∈ S_in, DualReach T S_in (S_in.filter (fun z => T.twin z ∈ S_in)) d₁ d₂

end CommonNbrHelpers

set_option maxHeartbeats 800000 in
theorem glued_common_nbr_enclosure {C : ContainerData} (P : PhysicalComplex C)
    (x y : GluedVert C) (S : Finset (GluedVert C))
    (hxy : x ≠ y) (hno : ¬ (gluedPlaneTri P).adj x y)
    (hS : ∀ w ∈ S, (gluedPlaneTri P).adj x w ∧ (gluedPlaneTri P).adj y w)
    (hS2 : 2 ≤ S.card) :
    (S.card = 2 ∧ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (gluedPlaneTri P).adj u v) ∨
    (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ (gluedPlaneTri P).adj u v ∧
      ∀ (intV : Finset (GluedVert C)) (e_i : ℕ),
        Disjoint intV ([x, u, y, v] : List (GluedVert C)).toFinset →
        (∀ a ∈ intV, ∀ w : GluedVert C, (gluedPlaneTri P).adj a w →
          w ∈ intV ∨ w ∈ ([x, u, y, v] : List (GluedVert C)).toFinset) →
        (∑ a ∈ intV, ((gluedPlaneTri P).deg a : ℤ) = 3 * (intV.card : ℤ) + 4 - 3 + (e_i : ℤ)) →
        S \ {u, v} ⊆ intV) := by
  let G := gluedHomotopyDiskPlane P
  set T := G.T
  have hno_loop : ∀ d : GluedDart C P, T.vert d ≠ T.head d := glued_no_loop P
  have hno_par : ∀ d₁ d₂ : GluedDart C P, T.vert d₁ = T.vert d₂ → T.head d₁ = T.head d₂ → d₁ = d₂ :=
    glued_no_parallel P
  have hne_x : ∀ w ∈ S, x ≠ w := fun w hw h => by
    subst h; rcases (hS x hw).1 with ⟨d, h1, h2⟩; exact hno_loop d (h1.trans h2.symm)
  have hne_y : ∀ w ∈ S, y ≠ w := fun w hw h => by
    subst h; rcases (hS y hw).2 with ⟨d, h1, h2⟩; exact hno_loop d (h1.trans h2.symm)
  -- Fix ONE large enclosing disk `DiskD` containing all darts incident to `{x, y} ∪ S`:
  let F₀ : Finset (GluedDart C P) := S.attach.biUnion fun w => {(hS w.1 w.2).1.choose, (hS w.1 w.2).2.choose}
  obtain ⟨_, DiskD, _, d_bd, _, _, hD_nf, _, hF0_int, _, hH1, hD_conn,
    _, hd_bd_B, _, _, _, _, _, _, hcollar⟩ := G.large_disk_h1 F₀
  have hcollar' :
      let B_big := DiskD.filter (fun z => T.twin z ∉ DiskD)
      let C_all := DiskD.filter (fun z => T.twin z ∈ DiskD)
      let V_bd := B_big.image T.vert
      ∀ b ∈ B_big, ∃ w : List DartStep,
        DualWalkValid T
          (DiskD.filter (fun d => T.vert d ∈ V_bd ∨ T.head d ∈ V_bd ∨ T.vert (T.prevF d) ∈ V_bd))
          (C_all.filter (fun d => T.vert d ∈ V_bd ∨ T.head d ∈ V_bd)) d_bd w ∧
        walkDart T d_bd w = b := fun b hb => let ⟨w, hv, hw, _⟩ := hcollar b hb; ⟨w, hv, hw⟩
  have hS_int : ∀ w ∈ S, ∀ d : GluedDart C P, T.vert d = w → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
    intro w hw d hd
    have hmem : (hS w hw).1.choose ∈ F₀ :=
      Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, by simp⟩
    exact hF0_int _ hmem d (Or.inr (hd.trans (hS w hw).1.choose_spec.2.symm))
  have hxy_int : ∀ d : GluedDart C P, (T.vert d = x ∨ T.vert d = y) → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    intro d hd; rcases hd with h | h
    · have hmem : (hS w₀ hw₀).1.choose ∈ F₀ :=
        Finset.mem_biUnion.mpr ⟨⟨w₀, hw₀⟩, Finset.mem_attach _ _, by simp⟩
      exact hF0_int _ hmem d (Or.inl (h.trans (hS w₀ hw₀).1.choose_spec.1.symm))
    · have hmem : (hS w₀ hw₀).2.choose ∈ F₀ :=
        Finset.mem_biUnion.mpr ⟨⟨w₀, hw₀⟩, Finset.mem_attach _ _, by simp⟩
      exact hF0_int _ hmem d (Or.inl (h.trans (hS w₀ hw₀).2.choose_spec.1.symm))
  -- Build the Jordan cut `JordanCut4 T DiskD d_bd x u y v` for every distinct pair `u, v ∈ S`:
  have hjordan : ∀ (u v : GluedVert C), u ∈ S → v ∈ S → u ≠ v →
      Nonempty (JordanCut4 T DiskD d_bd x u y v) := by
    intro u v hu hv huv
    let L : List (GluedVert C) := [x, u, y, v]
    have hL3 : 3 ≤ L.length := by simp [L]
    have hLnod : L.Nodup := by
      simp [L, hxy, hne_x u hu, hne_x v hv, (hne_y u hu).symm, hne_y v hv, huv]
    have hLadj : ∀ i : Fin L.length,
        G.toPlaneTri.adj L[i] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))) := by
      rintro ⟨k, hk⟩; have hk4 : k < 4 := hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · exact (hS u hu).1
      · exact G.toPlaneTri.adj_symm (hS u hu).2
      · exact (hS v hv).2
      · have h0 : (3 + 1) % L.length = 0 := by simp [L]
        simp only [h0]; exact G.toPlaneTri.adj_symm (hS v hv).1
    have hLint : ∀ i : Fin L.length, ∀ d : GluedDart C P, T.vert d = L[i] → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
      rintro ⟨k, hk⟩ d hd; have hk4 : k < 4 := hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · exact hxy_int d (Or.inl hd)
      · exact hS_int u hu d hd
      · exact hxy_int d (Or.inr hd)
      · exact hS_int v hv d hd
    obtain ⟨S_in, Φ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ :=
      jordan_disk_in_disk G hno_loop hno_par DiskD d_bd hD_nf hH1 hD_conn hd_bd_B hcollar'
        L hL3 hLnod hLadj hLint
    exact ⟨⟨S_in, Φ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩⟩
  -- Explicit cut jump `ψ4 u v d` for `[x, u, y, v]`:
  let ψ4 (u v : GluedVert C) (d : GluedDart C P) : ℤ :=
    let L : List (GluedVert C) := [x, u, y, v]
    if ∃ i : Fin L.length, T.vert d = L[i] ∧ T.head d = L[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega)) then 1
    else if ∃ i : Fin L.length, T.head d = L[i] ∧ T.vert d = L[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega)) then -1
    else 0
  have hψ4_val : ∀ (u v : GluedVert C), u ∈ S → v ∈ S → u ≠ v → ∀ d : GluedDart C P,
      ψ4 u v d =
        (if T.vert d = x ∧ T.head d = u then 1 else 0) +
        (if T.vert d = u ∧ T.head d = y then 1 else 0) +
        (if T.vert d = y ∧ T.head d = v then 1 else 0) +
        (if T.vert d = v ∧ T.head d = x then 1 else 0) -
        (if T.vert d = u ∧ T.head d = x then 1 else 0) -
        (if T.vert d = y ∧ T.head d = u then 1 else 0) -
        (if T.vert d = v ∧ T.head d = y then 1 else 0) -
        (if T.vert d = x ∧ T.head d = v then 1 else 0) := by
    intro u v hu hv huv d
    have hxu := hne_x u hu; have hxv := hne_x v hv
    have hyu := hne_y u hu; have hyv := hne_y v hv
    have hfwd : (∃ i : Fin ([x, u, y, v] : List (GluedVert C)).length,
        T.vert d = ([x, u, y, v] : List (GluedVert C))[i] ∧
        T.head d = ([x, u, y, v] : List (GluedVert C))[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega))) ↔
        (T.vert d = x ∧ T.head d = u) ∨ (T.vert d = u ∧ T.head d = y) ∨
        (T.vert d = y ∧ T.head d = v) ∨ (T.vert d = v ∧ T.head d = x) := by
      constructor
      · rintro ⟨⟨k, hk⟩, h1, h2⟩; have hk4 : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · left; exact ⟨h1, h2⟩
        · right; left; exact ⟨h1, h2⟩
        · right; right; left; exact ⟨h1, h2⟩
        · right; right; right; exact ⟨h1, by simpa using h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨0, by simp⟩, h1, h2⟩
        · exact ⟨⟨1, by simp⟩, h1, h2⟩
        · exact ⟨⟨2, by simp⟩, h1, h2⟩
        · exact ⟨⟨3, by simp⟩, h1, by simpa using h2⟩
    have hbwd : (∃ i : Fin ([x, u, y, v] : List (GluedVert C)).length,
        T.head d = ([x, u, y, v] : List (GluedVert C))[i] ∧
        T.vert d = ([x, u, y, v] : List (GluedVert C))[(i.val + 1) % 4]'(Nat.mod_lt _ (by omega))) ↔
        (T.vert d = u ∧ T.head d = x) ∨ (T.vert d = y ∧ T.head d = u) ∨
        (T.vert d = v ∧ T.head d = y) ∨ (T.vert d = x ∧ T.head d = v) := by
      constructor
      · rintro ⟨⟨k, hk⟩, h1, h2⟩; have hk4 : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · left; exact ⟨h2, h1⟩
        · right; left; exact ⟨h2, h1⟩
        · right; right; left; exact ⟨h2, h1⟩
        · right; right; right; exact ⟨by simpa using h2, h1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨0, by simp⟩, h2, h1⟩
        · exact ⟨⟨1, by simp⟩, h2, h1⟩
        · exact ⟨⟨2, by simp⟩, h2, h1⟩
        · exact ⟨⟨3, by simp⟩, h2, by simpa using h1⟩
    dsimp only [ψ4]
    simp only [hfwd, hbwd]
    by_cases hvx : T.vert d = x
    · rw [hvx]
      by_cases hhu : T.head d = u
      · rw [hhu]; simp [huv, hxu, hxu.symm, hxv, hxy, hyu, hyv]
      · by_cases hhv : T.head d = v
        · rw [hhv]; simp [huv, huv.symm, hxu, hxv, hxv.symm, hxy, hyu, hyv]
        · simp [hhu, hhv, hxu, hxv, hxy]
    · by_cases hvu : T.vert d = u
      · rw [hvu]
        by_cases hhy : T.head d = y
        · rw [hhy]; simp [huv, hxu, hxu.symm, hxv, hxy, hxy.symm, hyu, hyu.symm, hyv]
        · by_cases hhx : T.head d = x
          · rw [hhx]; simp [huv, hxu, hxu.symm, hxv, hxy, hyu, hyu.symm, hyv]
          · simp [hhy, hhx, hxu.symm, huv, hyu.symm]
      · by_cases hvy : T.vert d = y
        · rw [hvy]
          by_cases hhv : T.head d = v
          · rw [hhv]; simp [huv, huv.symm, hxu, hxv, hxy, hxy.symm, hyu, hyv, hyv.symm]
          · by_cases hhu : T.head d = u
            · rw [hhu]; simp [huv, huv.symm, hxu, hxv, hxy, hxy.symm, hyu, hyv]
            · simp [hhv, hhu, hxy.symm, hyu, hyv]
        · by_cases hvv : T.vert d = v
          · rw [hvv]
            by_cases hhx : T.head d = x
            · rw [hhx]; simp [huv, huv.symm, hxu, hxv, hxv.symm, hxy, hyu, hyv, hyv.symm]
            · by_cases hhy : T.head d = y
              · rw [hhy]; simp [huv, huv.symm, hxu, hxv, hxv.symm, hxy, hxy.symm, hyu, hyv, hyv.symm]
              · simp [hhx, hhy, hxv.symm, huv.symm, hyv.symm]
          · simp [hvx, hvu, hvy, hvv]
  have hψ4_add : ∀ (u v w : GluedVert C), u ∈ S → v ∈ S → w ∈ S →
      u ≠ v → u ≠ w → w ≠ v → ∀ d : GluedDart C P, ψ4 u w d + ψ4 w v d = ψ4 u v d := by
    intro u v w hu hv hw huv huw hwv d
    rw [hψ4_val u w hu hw huw d, hψ4_val w v hw hv hwv d, hψ4_val u v hu hv huv d]; ring
  -- Choose canonical `cut u v : JordanCut4 T DiskD d_bd x u y v` for every `(u, v) ∈ Pairs`:
  let Pairs : Finset (GluedVert C × GluedVert C) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  have hPairs_ne : Pairs.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  let cut {a b : GluedVert C} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
      JordanCut4 T DiskD d_bd x a y b :=
    Classical.choice (hjordan a b ha hb hab)
  let cutCard (p : GluedVert C × GluedVert C) : ℕ :=
    if h : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 then (cut h.1 h.2.1 h.2.2).S_in.card else 0
  have hcutCard : ∀ {a b : GluedVert C} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b),
      cutCard (a, b) = (cut ha hb hab).S_in.card := fun ha hb hab => by
    dsimp only [cutCard]; rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hb, hab⟩)]
  -- Cocycle additivity `(cut hu hw).Φ + (cut hw hv).Φ = (cut hu hv).Φ` on `DiskD`!
  have hPhi_add : ∀ {u v w : GluedVert C} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v),
      ∀ d ∈ DiskD, (cut hu hw huw).Φ d + (cut hw hv hwv).Φ d = (cut hu hv huv).Φ d := by
    intro u v w hu hv hw huv huw hwv
    set c1 := cut hu hw huw
    set c2 := cut hw hv hwv
    set c3 := cut hu hv huv
    refine dual_potential_unique T DiskD hD_nf hD_conn
      (fun d => c1.Φ d + c2.Φ d) c3.Φ (ψ4 u v) d_bd (Finset.mem_filter.mp hd_bd_B).1 ?_ ?_ ?_ ?_ ?_
    · rw [c1.hΦ_bd, c2.hΦ_bd, c3.hΦ_bd]; ring
    · intro d hd; rw [c1.hΦ_nf d hd, c2.hΦ_nf d hd]
    · intro d hd; exact c3.hΦ_nf d hd
    · intro d hd htw
      rw [c1.hΦ_tw d hd htw, c2.hΦ_tw d hd htw]
      have ha := hψ4_add u v w hu hv hw huv huw hwv d
      change _ + ψ4 u w d + (_ + ψ4 w v d) = _; linarith
    · intro d hd htw; exact c3.hΦ_tw d hd htw
  -- Pick `p_max ∈ Pairs` maximizing `cutCard p`!
  obtain ⟨p_max, hp_mem, hmax⟩ := Finset.exists_max_image Pairs cutCard hPairs_ne
  rcases p_max with ⟨u, v⟩
  rcases Finset.mem_filter.mp hp_mem with ⟨huv_prod, huv_ne⟩
  rcases Finset.mem_product.mp huv_prod with ⟨huS, hvS⟩
  set c_uv := cut huS hvS huv_ne
  set S_uv := c_uv.S_in
  -- Key claim: EVERY `w ∈ S \ {u, v}` lies in `(S_uv.image T.vert) \ {x, u, y, v}`!
  have hw_in_intV0 : ∀ w ∈ S \ {u, v}, w ∈ (S_uv.image T.vert) \ ([x, u, y, v] : List (GluedVert C)).toFinset := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwS, hwn⟩
    have huw : u ≠ w := fun h => hwn (by simp [h])
    have hwv : w ≠ v := fun h => hwn (by simp [h])
    set c1 := cut huS hwS huw
    set c2 := cut hwS hvS hwv
    have hle1 : c1.S_in.card ≤ S_uv.card := by
      have := hmax (u, w) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hwS⟩, huw⟩)
      rwa [hcutCard huS hwS huw, hcutCard huS hvS huv_ne] at this
    have hle2 : c2.S_in.card ≤ S_uv.card := by
      have := hmax (w, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwS, hvS⟩, hwv⟩)
      rwa [hcutCard hwS hvS hwv, hcutCard huS hvS huv_ne] at this
    -- Show `c1.s = c2.s`, hence `c1.S_in ⊆ S_uv`!
    have hsgn_eq : c1.s = c2.s := by
      by_contra hne
      have hopp : c2.s = -c1.s := by rcases c1.hs with h1 | h1 <;> rcases c2.hs with h2 | h2 <;> omega
      by_cases hsame : c_uv.s = c1.s
      · -- `S_uv ⊂ c1.S_in` strictly (omits `d2 ∈ c2.S_in`)!
        have hsub : S_uv ⊆ c1.S_in := by
          intro d hd
          have hdD : d ∈ DiskD := c_uv.hsub hd
          have hP3 : c_uv.Φ d ≠ 0 := by
            have hd' := hd; rw [show S_uv = c_uv.S_in from rfl, c_uv.hS_eq] at hd'
            exact (Finset.mem_filter.mp hd').2
          have hadd := hPhi_add huS hvS hwS huv_ne huw hwv d hdD
          change c1.Φ d + c2.Φ d = c_uv.Φ d at hadd
          have hv1 := c1.hΦ_val d hdD
          have hv2 := c2.hΦ_val d hdD
          have hv3 := c_uv.hΦ_val d hdD
          have h1nz : c1.Φ d ≠ 0 := by rcases c1.hs with h | h <;> omega
          rw [c1.hS_eq]; exact Finset.mem_filter.mpr ⟨hdD, h1nz⟩
        obtain ⟨d2, hd2⟩ := c2.hne
        have hd2D : d2 ∈ DiskD := c2.hsub hd2
        have hP2nz : c2.Φ d2 ≠ 0 := by
          have hd2' := hd2; rw [c2.hS_eq] at hd2'; exact (Finset.mem_filter.mp hd2').2
        have hadd := hPhi_add huS hvS hwS huv_ne huw hwv d2 hd2D
        change c1.Φ d2 + c2.Φ d2 = c_uv.Φ d2 at hadd
        have hv1 := c1.hΦ_val d2 hd2D
        have hv2 := c2.hΦ_val d2 hd2D
        have hv3 := c_uv.hΦ_val d2 hd2D
        have hd2_in1 : d2 ∈ c1.S_in := by
          have h1nz : c1.Φ d2 ≠ 0 := by rcases c1.hs with h | h <;> omega
          rw [c1.hS_eq]; exact Finset.mem_filter.mpr ⟨hd2D, h1nz⟩
        have hd2_not3 : d2 ∉ S_uv := fun hm => by
          have hP3 : c_uv.Φ d2 ≠ 0 := by
            have hm' := hm; rw [show S_uv = c_uv.S_in from rfl, c_uv.hS_eq] at hm'
            exact (Finset.mem_filter.mp hm').2
          rcases c1.hs with h | h <;> omega
        have hlt : S_uv.card < c1.S_in.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hd2_not3 (h ▸ hd2_in1)⟩)
        omega
      · -- Symmetrically `S_uv ⊂ c2.S_in` strictly!
        have hsame2 : c_uv.s = c2.s := by rcases c_uv.hs with h3 | h3 <;> rcases c1.hs with h1 | h1 <;> omega
        have hsub : S_uv ⊆ c2.S_in := by
          intro d hd
          have hdD : d ∈ DiskD := c_uv.hsub hd
          have hP3 : c_uv.Φ d ≠ 0 := by
            have hd' := hd; rw [show S_uv = c_uv.S_in from rfl, c_uv.hS_eq] at hd'
            exact (Finset.mem_filter.mp hd').2
          have hadd := hPhi_add huS hvS hwS huv_ne huw hwv d hdD
          change c1.Φ d + c2.Φ d = c_uv.Φ d at hadd
          have hv1 := c1.hΦ_val d hdD
          have hv2 := c2.hΦ_val d hdD
          have hv3 := c_uv.hΦ_val d hdD
          have h2nz : c2.Φ d ≠ 0 := by rcases c1.hs with h | h <;> omega
          rw [c2.hS_eq]; exact Finset.mem_filter.mpr ⟨hdD, h2nz⟩
        obtain ⟨d1, hd1⟩ := c1.hne
        have hd1D : d1 ∈ DiskD := c1.hsub hd1
        have hP1nz : c1.Φ d1 ≠ 0 := by
          have hd1' := hd1; rw [c1.hS_eq] at hd1'; exact (Finset.mem_filter.mp hd1').2
        have hadd := hPhi_add huS hvS hwS huv_ne huw hwv d1 hd1D
        change c1.Φ d1 + c2.Φ d1 = c_uv.Φ d1 at hadd
        have hv1 := c1.hΦ_val d1 hd1D
        have hv2 := c2.hΦ_val d1 hd1D
        have hv3 := c_uv.hΦ_val d1 hd1D
        have hd1_in2 : d1 ∈ c2.S_in := by
          have h2nz : c2.Φ d1 ≠ 0 := by rcases c1.hs with h | h <;> omega
          rw [c2.hS_eq]; exact Finset.mem_filter.mpr ⟨hd1D, h2nz⟩
        have hd1_not3 : d1 ∉ S_uv := fun hm => by
          have hP3 : c_uv.Φ d1 ≠ 0 := by
            have hm' := hm; rw [show S_uv = c_uv.S_in from rfl, c_uv.hS_eq] at hm'
            exact (Finset.mem_filter.mp hm').2
          rcases c1.hs with h | h <;> omega
        have hlt : S_uv.card < c2.S_in.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hd1_not3 (h ▸ hd1_in2)⟩)
        omega
    -- Since `c1.s = c2.s`, `c1.S_in ⊆ S_uv`!
    have hsub1 : c1.S_in ⊆ S_uv := by
      intro d hd
      have hdD : d ∈ DiskD := c1.hsub hd
      have hP1nz : c1.Φ d ≠ 0 := by
        have hd' := hd; rw [c1.hS_eq] at hd'; exact (Finset.mem_filter.mp hd').2
      have hadd := hPhi_add huS hvS hwS huv_ne huw hwv d hdD
      change c1.Φ d + c2.Φ d = c_uv.Φ d at hadd
      have hv1 := c1.hΦ_val d hdD
      have hv2 := c2.hΦ_val d hdD
      have hP3nz : c_uv.Φ d ≠ 0 := by rcases c1.hs with h | h <;> omega
      change d ∈ c_uv.S_in; rw [c_uv.hS_eq]; exact Finset.mem_filter.mpr ⟨hdD, hP3nz⟩
    have hw_V : w ∈ S_uv.image T.vert :=
      Finset.image_subset_image hsub1 (c1.hL_sub (by simp))
    refine Finset.mem_sdiff.mpr ⟨hw_V, ?_⟩
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(hne_x w hwS).symm, huw.symm, (hne_y w hwS).symm, hwv⟩
  -- Case split on `adj u v`!
  by_cases huv_adj : (gluedPlaneTri P).adj u v
  · by_cases h2 : S.card = 2
    · exact Or.inl ⟨h2, u, huS, v, hvS, huv_ne, huv_adj⟩
    · -- `3 ≤ S.card` and `adj u v`: impossible because `{x, u, v}` and `{y, u, v}` bound two faces, forcing `intV₀ = ∅`!
      exfalso
      have hS_gt2 : 2 < S.card := by omega
      have hne_sdiff : (S \ {u, v}).Nonempty := by
        have hc : (S \ {u, v}).card = S.card - 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
              Finset.card_pair huv_ne]
        exact Finset.card_pos.mp (by omega)
      obtain ⟨w₀, hw₀⟩ := hne_sdiff
      have hw₀_int := hw_in_intV0 w₀ hw₀
      -- Obtain the 2 faces `{x, u, v}` and `{y, u, v}` sharing the unique dart `d_uv : u → v`:
      obtain ⟨d_uv, hdu, hdv⟩ := huv_adj
      have hbf_x := glued_three_cycle_facial P x u v (hS u huS).1 ⟨d_uv, hdu, hdv⟩ (G.toPlaneTri.adj_symm (hS v hvS).1)
      have hbf_y := glued_three_cycle_facial P y u v (hS u huS).2 ⟨d_uv, hdu, hdv⟩ (G.toPlaneTri.adj_symm (hS v hvS).2)
      have hopp_of_bf : ∀ {a : GluedVert C}, (gluedPlaneTri P).boundsFace a u v →
          (gluedPlaneTri P).oppLeft d_uv = a ∨ (gluedPlaneTri P).oppRight d_uv = a := by
        intro a hbf
        rcases hbf with ⟨e, hea, heu, hev⟩ | ⟨e, heu, hea, hev⟩
        · have he' : T.nextF e = d_uv := hno_par _ _ (by rw [T.vert_nextF]; exact heu.trans hdu.symm)
            (by unfold DartTri.head; rw [← T.vert_nextF]; exact hev.trans hdv.symm)
          left; change T.vert (T.prevF d_uv) = a; rw [← he', T.prevF_nextF]; exact hea
        · have he' : T.prevF e = T.twin d_uv := hno_par _ _ (hev.trans hdv.symm)
            (by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF, T.twin_invol]; exact heu.trans hdu.symm)
          right; change T.vert (T.prevF (T.twin d_uv)) = a; rw [← he']
          have : T.prevF (T.prevF e) = T.nextF e := by unfold DartTri.prevF; rw [T.nextF_cube]
          rw [this, T.vert_nextF]; exact hea
      have hox := hopp_of_bf hbf_x
      have hoy := hopp_of_bf hbf_y
      have hLR_ne : (gluedPlaneTri P).oppLeft d_uv ≠ (gluedPlaneTri P).oppRight d_uv := by
        rcases hox with hx | hx <;> rcases hoy with hy | hy
        · exact absurd (hx.symm.trans hy) hxy
        · rw [hx, hy]; exact hxy
        · rw [hx, hy]; exact hxy.symm
        · exact absurd (hx.symm.trans hy) hxy
      -- Define `F2 = {d_uv, nextF d_uv, prevF d_uv, twin d_uv, nextF (twin d_uv), prevF (twin d_uv)}`:
      let F2 : Finset (GluedDart C P) :=
        {d_uv, T.nextF d_uv, T.prevF d_uv, T.twin d_uv, T.nextF (T.twin d_uv), T.prevF (T.twin d_uv)}
      have hF2_nf : ∀ d ∈ F2, T.nextF d ∈ F2 := fun d hd => by
        simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · right; left; rfl
        · right; right; left; rfl
        · left; exact T.nextF_prevF _
        · right; right; right; right; left; rfl
        · right; right; right; right; right; rfl
        · right; right; right; left; exact T.nextF_prevF _
      -- Compare `Phi (u, v)` with `Φ2 d := if d ∈ F2 then s2 else 0` via `dual_potential_unique`!
      have hF2_verts : ∀ d ∈ F2, T.vert d ∈ ([x, u, y, v] : List (GluedVert C)).toFinset := by
        intro d hd; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hd
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · right; left; exact hdu
        · right; right; right; rw [T.vert_nextF]; exact hdv
        · rcases hox with hx | hx <;> rcases hoy with hy | hy
          · exact absurd (hx.symm.trans hy) hxy
          · left; exact hx
          · right; right; left; exact hy
          · exact absurd (hx.symm.trans hy) hxy
        · right; right; right; exact hdv
        · right; left; rw [T.vert_nextF, T.twin_invol]; exact hdu
        · rcases hox with hx | hx <;> rcases hoy with hy | hy
          · exact absurd (hx.symm.trans hy) hxy
          · right; right; left; exact hy
          · left; exact hx
          · exact absurd (hx.symm.trans hy) hxy
      have hF2_sub : F2 ⊆ DiskD := fun d hd => by
        have hv := hF2_verts d hd
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with h | h | h | h
        · exact (hxy_int d (Or.inl h)).1
        · exact (hS_int u huS d h).1
        · exact (hxy_int d (Or.inr h)).1
        · exact (hS_int v hvS d h).1
      have hd_bd_nF2 : d_bd ∉ F2 := fun hm => by
        have hv := hF2_verts d_bd hm
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
        have hntw := (Finset.mem_filter.mp hd_bd_B).2
        rcases hv with h | h | h | h
        · exact hntw (hxy_int d_bd (Or.inl h)).2
        · exact hntw (hS_int u huS d_bd h).2
        · exact hntw (hxy_int d_bd (Or.inr h)).2
        · exact hntw (hS_int v hvS d_bd h).2
      -- Sign `s2 = 1` if `oppLeft d_uv = y` (so `x → u` enters `F2` via `twin (x → u) ∈ F2`? Let's check directly!):
      let s2 : ℤ := if (gluedPlaneTri P).oppLeft d_uv = x then -1 else 1
      let Φ2 : GluedDart C P → ℤ := fun d => if d ∈ F2 then s2 else 0
      have hΦ2_eq : ∀ d ∈ DiskD, c_uv.Φ d = Φ2 d := by
        refine dual_potential_unique T DiskD hD_nf hD_conn c_uv.Φ Φ2 (ψ4 u v) d_bd
          (Finset.mem_filter.mp hd_bd_B).1 ?_ ?_ ?_ ?_ ?_
        · rw [c_uv.hΦ_bd]; dsimp only [Φ2]; simp [hd_bd_nF2]
        · exact c_uv.hΦ_nf
        · intro d _; dsimp only [Φ2]
          by_cases hm : d ∈ F2
          · simp [hm, hF2_nf d hm]
          · have hnm : T.nextF d ∉ F2 := fun h => hm (by have := hF2_nf _ (hF2_nf _ h); rwa [T.nextF_cube] at this)
            simp [hm, hnm]
        · exact c_uv.hΦ_tw
        · intro d hd htw
          -- Compute `Φ2 (twin d) - Φ2 d` vs `ψ4 u v d` by checking `d ∈ F2` and `twin d ∈ F2`:
          have htw_F2 : ∀ z ∈ F2, T.twin z ∈ F2 ↔ z = d_uv ∨ z = T.twin d_uv := by
            intro z hz
            constructor
            · intro htwz
              by_contra hno'
              push Not at hno'
              -- If `z ∈ {nextF d_uv, prevF d_uv, nextF (twin d_uv), prevF (twin d_uv)}`, one endpoint of `z` is in `{x, y}` and the other in `{u, v}`, so `twin z` cannot match any dart of `F2` (all 6 darts of `F2` have distinct ordered pairs, and the only opposite pair is `d_uv, twin d_uv`)!
              have hnot_opp : ∀ w ∈ F2, w ≠ T.twin z := by
                intro w hw hweq
                -- Check `(T.vert z, T.head z)` vs `(T.head w, T.vert w)`:
                have hz_eq : T.vert z = T.head w ∧ T.head z = T.vert w :=
                  ⟨by rw [hweq]; unfold DartTri.head; rw [T.twin_invol], by rw [hweq]; rfl⟩
                have hcases : (T.vert (T.prevF d_uv) = x ∧ T.vert (T.prevF (T.twin d_uv)) = y) ∨
                    (T.vert (T.prevF d_uv) = y ∧ T.vert (T.prevF (T.twin d_uv)) = x) := by
                  rcases hox with hx | hx <;> rcases hoy with hy | hy
                  · exact absurd (hx.symm.trans hy) hxy
                  · exact Or.inl ⟨hx, hy⟩
                  · exact Or.inr ⟨hy, hx⟩
                  · exact absurd (hx.symm.trans hy) hxy
                have hvh_all : ∀ a ∈ F2, a = d_uv ∨ a = T.twin d_uv ∨
                    (T.vert a = v ∧ T.head a = T.vert (T.prevF d_uv)) ∨
                    (T.vert a = T.vert (T.prevF d_uv) ∧ T.head a = u) ∨
                    (T.vert a = u ∧ T.head a = T.vert (T.prevF (T.twin d_uv))) ∨
                    (T.vert a = T.vert (T.prevF (T.twin d_uv)) ∧ T.head a = v) := by
                  intro a ha; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · right; right; left; exact ⟨by rw [T.vert_nextF]; exact hdv, by unfold DartTri.head; rw [← T.vert_nextF]; rfl⟩
                  · right; right; right; left; exact ⟨rfl, by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hdu⟩
                  · exact Or.inr (Or.inl rfl)
                  · right; right; right; right; left; exact ⟨by rw [T.vert_nextF, T.twin_invol]; exact hdu, by unfold DartTri.head; rw [← T.vert_nextF]; rfl⟩
                  · right; right; right; right; right; exact ⟨rfl, by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hdv⟩
                have hxu := hne_x u huS; have hxv := hne_x v hvS; have hyu := hne_y u huS; have hyv := hne_y v hvS
                rcases hvh_all z hz with rfl | rfl | ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
                · exact hno'.1 rfl
                · exact hno'.2 rfl
                all_goals
                  rcases hvh_all w hw with rfl | rfl | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
                  · exact hno'.2 (by have := congrArg T.twin hweq; rw [T.twin_invol] at this; exact this.symm)
                  · exact hno'.1 (by have := congrArg T.twin hweq; rw [T.twin_invol, T.twin_invol] at this; exact this.symm)
                  all_goals
                    rcases hz_eq with ⟨heq1, heq2⟩
                    rw [hz1, hw2] at heq1; rw [hz2, hw1] at heq2
                    rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
                      (try rw [hc1] at heq1) <;> (try rw [hc1] at heq2) <;>
                      (try rw [hc2] at heq1) <;> (try rw [hc2] at heq2) <;>
                      first | exact hxy heq1 | exact hxy heq1.symm | exact hxy heq2 | exact hxy heq2.symm
                            | exact hxu heq1 | exact hxu heq1.symm | exact hxu heq2 | exact hxu heq2.symm
                            | exact hxv heq1 | exact hxv heq1.symm | exact hxv heq2 | exact hxv heq2.symm
                            | exact hyu heq1 | exact hyu heq1.symm | exact hyu heq2 | exact hyu heq2.symm
                            | exact hyv heq1 | exact hyv heq1.symm | exact hyv heq2 | exact hyv heq2.symm
                            | exact huv_ne heq1 | exact huv_ne heq1.symm | exact huv_ne heq2 | exact huv_ne heq2.symm
              exact hnot_opp (T.twin z) htwz rfl
            · rintro (rfl | rfl); simp [F2]; simp [F2, T.twin_invol]
          have hcases : (T.vert (T.prevF d_uv) = x ∧ T.vert (T.prevF (T.twin d_uv)) = y) ∨
              (T.vert (T.prevF d_uv) = y ∧ T.vert (T.prevF (T.twin d_uv)) = x) := by
            rcases hox with hx | hx <;> rcases hoy with hy | hy
            · exact absurd (hx.symm.trans hy) hxy
            · exact Or.inl ⟨hx, hy⟩
            · exact Or.inr ⟨hy, hx⟩
            · exact absurd (hx.symm.trans hy) hxy
          have hxu := hne_x u huS; have hxv := hne_x v hvS; have hyu := hne_y u huS; have hyv := hne_y v hvS
          have h1_eq : ∀ z, T.vert z = v ∧ T.head z = T.vert (T.prevF d_uv) ↔ z = T.nextF d_uv := fun z =>
            ⟨fun ⟨a, b⟩ => hno_par z (T.nextF d_uv) (a.trans (by rw [T.vert_nextF]; exact hdv.symm))
              (b.trans (by unfold DartTri.head; rw [← T.vert_nextF]; rfl)),
             fun h => by rw [h]; exact ⟨by rw [T.vert_nextF]; exact hdv, by unfold DartTri.head; rw [← T.vert_nextF]; rfl⟩⟩
          have h2_eq : ∀ z, T.vert z = T.vert (T.prevF d_uv) ∧ T.head z = u ↔ z = T.prevF d_uv := fun z =>
            ⟨fun ⟨a, b⟩ => hno_par z (T.prevF d_uv) a (b.trans (by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hdu.symm)),
             fun h => by rw [h]; exact ⟨rfl, by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hdu⟩⟩
          have h3_eq : ∀ z, T.vert z = u ∧ T.head z = T.vert (T.prevF (T.twin d_uv)) ↔ z = T.nextF (T.twin d_uv) := fun z =>
            ⟨fun ⟨a, b⟩ => hno_par z (T.nextF (T.twin d_uv)) (a.trans (by rw [T.vert_nextF, T.twin_invol]; exact hdu.symm))
              (b.trans (by unfold DartTri.head; rw [← T.vert_nextF]; rfl)),
             fun h => by rw [h]; exact ⟨by rw [T.vert_nextF, T.twin_invol]; exact hdu, by unfold DartTri.head; rw [← T.vert_nextF]; rfl⟩⟩
          have h4_eq : ∀ z, T.vert z = T.vert (T.prevF (T.twin d_uv)) ∧ T.head z = v ↔ z = T.prevF (T.twin d_uv) := fun z =>
            ⟨fun ⟨a, b⟩ => hno_par z (T.prevF (T.twin d_uv)) a (b.trans (by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hdv.symm)),
             fun h => by rw [h]; exact ⟨rfl, by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hdv⟩⟩
          -- Check the 4 cases of `(d ∈ F2, twin d ∈ F2)` cleanly without 8-if explosion!
          have hψ_at : ∀ a b, T.vert d = a → T.head d = b →
              ψ4 u v d =
                (if a = x ∧ b = u then 1 else 0) + (if a = u ∧ b = y then 1 else 0) +
                (if a = y ∧ b = v then 1 else 0) + (if a = v ∧ b = x then 1 else 0) -
                (if a = u ∧ b = x then 1 else 0) - (if a = y ∧ b = u then 1 else 0) -
                (if a = v ∧ b = y then 1 else 0) - (if a = x ∧ b = v then 1 else 0) := by
            intro a b ha hb; rw [hψ4_val u v huS hvS huv_ne d, ha, hb]
          have hne_all : x ≠ u ∧ u ≠ x ∧ x ≠ v ∧ v ≠ x ∧ y ≠ u ∧ u ≠ y ∧ y ≠ v ∧ v ≠ y ∧ x ≠ y ∧ y ≠ x ∧ u ≠ v ∧ v ≠ u :=
            ⟨hxu, hxu.symm, hxv, hxv.symm, hyu, hyu.symm, hyv, hyv.symm, hxy, hxy.symm, huv_ne, huv_ne.symm⟩
          have hs2_val : ∀ (hc : T.vert (T.prevF d_uv) = x ∨ T.vert (T.prevF d_uv) = y),
              (T.vert (T.prevF d_uv) = x → s2 = -1) ∧ (T.vert (T.prevF d_uv) = y → s2 = 1) := by
            intro _; constructor
            · intro h; change (if T.vert (T.prevF d_uv) = x then (-1 : ℤ) else 1) = -1; simp [h]
            · intro h; change (if T.vert (T.prevF d_uv) = x then (-1 : ℤ) else 1) = 1; rw [h]; simp [hxy.symm]
          dsimp only [Φ2]
          by_cases hdF : d ∈ F2 <;> by_cases htwF : T.twin d ∈ F2
          · rcases (htw_F2 d hdF).mp htwF with rfl | rfl
            · rw [hψ_at u v hdu hdv]; simp only [hdF, htwF, ↓reduceIte, hne_all, and_false, false_and]; ring
            · have h1 : T.vert (T.twin d_uv) = v := hdv
              have h2 : T.head (T.twin d_uv) = u := by unfold DartTri.head; rw [T.twin_invol]; exact hdu
              rw [hψ_at v u h1 h2]; simp only [hdF, htwF, ↓reduceIte, hne_all, and_false, false_and]; ring
          · have hne1 : d ≠ d_uv := fun h => htwF (by rw [h]; simp [F2])
            have hne2 : d ≠ T.twin d_uv := fun h => htwF (by rw [h, T.twin_invol]; simp [F2])
            simp only [hdF, htwF, ↓reduceIte]
            simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hdF
            rcases hdF with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hne1
            · have hv' := (h1_eq (T.nextF d_uv)).mpr rfl
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · rw [hψ_at v x hv'.1 (hv'.2.trans hc1), (hs2_val (Or.inl hc1)).1 hc1]; simp [hne_all]
              · rw [hψ_at v y hv'.1 (hv'.2.trans hc1), (hs2_val (Or.inr hc1)).2 hc1]; simp [hne_all]
            · have hv' := (h2_eq (T.prevF d_uv)).mpr rfl
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · rw [hψ_at x u (hv'.1.trans hc1) hv'.2, (hs2_val (Or.inl hc1)).1 hc1]; simp [hne_all]
              · rw [hψ_at y u (hv'.1.trans hc1) hv'.2, (hs2_val (Or.inr hc1)).2 hc1]; simp [hne_all]
            · exact absurd rfl hne2
            · have hv' := (h3_eq (T.nextF (T.twin d_uv))).mpr rfl
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · rw [hψ_at u y hv'.1 (hv'.2.trans hc2), (hs2_val (Or.inl hc1)).1 hc1]; simp [hne_all]
              · rw [hψ_at u x hv'.1 (hv'.2.trans hc2), (hs2_val (Or.inr hc1)).2 hc1]; simp [hne_all]
            · have hv' := (h4_eq (T.prevF (T.twin d_uv))).mpr rfl
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · rw [hψ_at y v (hv'.1.trans hc2) hv'.2, (hs2_val (Or.inl hc1)).1 hc1]; simp [hne_all]
              · rw [hψ_at x v (hv'.1.trans hc2) hv'.2, (hs2_val (Or.inr hc1)).2 hc1]; simp [hne_all]
          · have hne1 : T.twin d ≠ d_uv := fun h => hdF (by have := congrArg T.twin h; rw [T.twin_invol] at this; rw [this]; simp [F2])
            have hne2 : T.twin d ≠ T.twin d_uv := fun h => hdF (by have := congrArg T.twin h; rw [T.twin_invol, T.twin_invol] at this; rw [this]; simp [F2])
            simp only [hdF, htwF, ↓reduceIte]
            simp only [F2, Finset.mem_insert, Finset.mem_singleton] at htwF
            rcases htwF with h | h | h | h | h | h
            · exact absurd h hne1
            · have hv' := (h1_eq (T.twin d)).mpr h
              have hv1 : T.vert d = T.vert (T.prevF d_uv) := by have := hv'.2; unfold DartTri.head at this; rwa [T.twin_invol] at this
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · rw [hψ_at x v (hv1.trans hc1) hv'.1, (hs2_val (Or.inl hc1)).1 hc1]; simp [hne_all]
              · rw [hψ_at y v (hv1.trans hc1) hv'.1, (hs2_val (Or.inr hc1)).2 hc1]; simp [hne_all]
            · have hv' := (h2_eq (T.twin d)).mpr h
              have hv1 : T.vert d = u := by have := hv'.2; unfold DartTri.head at this; rwa [T.twin_invol] at this
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · rw [hψ_at u x hv1 (hv'.1.trans hc1), (hs2_val (Or.inl hc1)).1 hc1]; simp [hne_all]
              · rw [hψ_at u y hv1 (hv'.1.trans hc1), (hs2_val (Or.inr hc1)).2 hc1]; simp [hne_all]
            · exact absurd h hne2
            · have hv' := (h3_eq (T.twin d)).mpr h
              have hv1 : T.vert d = T.vert (T.prevF (T.twin d_uv)) := by have := hv'.2; unfold DartTri.head at this; rwa [T.twin_invol] at this
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · rw [hψ_at y u (hv1.trans hc2) hv'.1, (hs2_val (Or.inl hc1)).1 hc1]; simp [hne_all]
              · rw [hψ_at x u (hv1.trans hc2) hv'.1, (hs2_val (Or.inr hc1)).2 hc1]; simp [hne_all]
            · have hv' := (h4_eq (T.twin d)).mpr h
              have hv1 : T.vert d = v := by have := hv'.2; unfold DartTri.head at this; rwa [T.twin_invol] at this
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · rw [hψ_at v y hv1 (hv'.1.trans hc2), (hs2_val (Or.inl hc1)).1 hc1]; simp [hne_all]
              · rw [hψ_at v x hv1 (hv'.1.trans hc2), (hs2_val (Or.inr hc1)).2 hc1]; simp [hne_all]
          · simp only [hdF, htwF, ↓reduceIte]
            have hnot_cyc : ∀ a b, (T.vert d = a ∧ T.head d = b) →
                ¬ ((a = x ∧ b = u) ∨ (a = u ∧ b = y) ∨ (a = y ∧ b = v) ∨ (a = v ∧ b = x) ∨
                   (a = u ∧ b = x) ∨ (a = y ∧ b = u) ∨ (a = v ∧ b = y) ∨ (a = x ∧ b = v)) := by
              intro a b ⟨ha, hb⟩ hdisj
              have htw1 : T.vert (T.twin d) = b := hb
              have htw2 : T.head (T.twin d) = a := by unfold DartTri.head; rw [T.twin_invol]; exact ha
              rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              all_goals
                rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                all_goals first
                  | (exact hdF (by rw [(h1_eq d).mp ⟨ha, by rwa [hc1]⟩]; simp [F2]))
                  | (exact hdF (by rw [(h2_eq d).mp ⟨by rwa [hc1], hb⟩]; simp [F2]))
                  | (exact hdF (by rw [(h3_eq d).mp ⟨ha, by rwa [hc2]⟩]; simp [F2]))
                  | (exact hdF (by rw [(h4_eq d).mp ⟨by rwa [hc2], hb⟩]; simp [F2]))
                  | (exact htwF (by rw [(h1_eq (T.twin d)).mp ⟨htw1, by rwa [hc1]⟩]; simp [F2]))
                  | (exact htwF (by rw [(h2_eq (T.twin d)).mp ⟨by rwa [hc1], htw2⟩]; simp [F2]))
                  | (exact htwF (by rw [(h3_eq (T.twin d)).mp ⟨htw1, by rwa [hc2]⟩]; simp [F2]))
                  | (exact htwF (by rw [(h4_eq (T.twin d)).mp ⟨by rwa [hc2], htw2⟩]; simp [F2]))
            have hnc := hnot_cyc (T.vert d) (T.head d) ⟨rfl, rfl⟩
            push Not at hnc
            rcases hnc with ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩
            rw [hψ_at (T.vert d) (T.head d) rfl rfl]
            simp only [
              show ¬ (T.vert d = x ∧ T.head d = u) from fun ⟨a, b⟩ => n1 a b,
              show ¬ (T.vert d = u ∧ T.head d = y) from fun ⟨a, b⟩ => n2 a b,
              show ¬ (T.vert d = y ∧ T.head d = v) from fun ⟨a, b⟩ => n3 a b,
              show ¬ (T.vert d = v ∧ T.head d = x) from fun ⟨a, b⟩ => n4 a b,
              show ¬ (T.vert d = u ∧ T.head d = x) from fun ⟨a, b⟩ => n5 a b,
              show ¬ (T.vert d = y ∧ T.head d = u) from fun ⟨a, b⟩ => n6 a b,
              show ¬ (T.vert d = v ∧ T.head d = y) from fun ⟨a, b⟩ => n7 a b,
              show ¬ (T.vert d = x ∧ T.head d = v) from fun ⟨a, b⟩ => n8 a b,
              ↓reduceIte]; ring
      -- Therefore `S_uv ⊆ F2`, so `S_uv.image T.vert ⊆ {x, u, y, v}`, contradicting `w₀ ∈ (S_uv.image T.vert) \ {x, u, y, v}`!
      have hS_sub_F2 : S_uv ⊆ F2 := by
        intro d hd
        have hdD := c_uv.hsub hd
        have hnz : c_uv.Φ d ≠ 0 := by
          have hd' := hd; rw [show S_uv = c_uv.S_in from rfl, c_uv.hS_eq] at hd'
          exact (Finset.mem_filter.mp hd').2
        rw [hΦ2_eq d hdD] at hnz; dsimp only [Φ2] at hnz
        by_contra hnf; simp [hnf] at hnz
      rcases Finset.mem_sdiff.mp hw₀_int with ⟨hw₀V, hw₀C⟩
      rcases Finset.mem_image.mp hw₀V with ⟨d, hd, rfl⟩
      exact hw₀C (hF2_verts d (hS_sub_F2 hd))
  · -- Main branch: `¬ adj u v`, so `[x, u, y, v]` is a CHORDLESS 4-cycle!
    refine Or.inr ⟨u, huS, v, hvS, huv_ne, huv_adj, ?_⟩
    intro intV e_i hdisj hclosed heuler
    let L : List (GluedVert C) := [x, u, y, v]
    have hint_ne : intV.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at heuler; simp at heuler; omega
    -- First show `intV ⊆ intV₀ = (S_uv.image T.vert) \ L.toFinset`!
    set intV0 := (S_uv.image T.vert) \ L.toFinset
    have hno_chord_C : ∀ d : GluedDart C P, T.vert d ∈ L.toFinset → T.head d ∈ L.toFinset →
        (∃ i : Fin L.length,
          (T.vert d = L[i] ∧ T.head d = L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))) ∨
          (T.head d = L[i] ∧ T.vert d = L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L])))) := by
      intro d hv hh
      simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv hh
      rcases hv with h1 | h1 | h1 | h1 <;> rcases hh with h2 | h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) (hno_loop d)
      · exact ⟨⟨0, by simp [L]⟩, Or.inl ⟨h1, h2⟩⟩
      · exact absurd ⟨d, h1, h2⟩ hno
      · exact ⟨⟨3, by simp [L]⟩, Or.inr ⟨h2, by simp [L, h1]⟩⟩
      · exact ⟨⟨0, by simp [L]⟩, Or.inr ⟨h2, h1⟩⟩
      · exact absurd (h1.trans h2.symm) (hno_loop d)
      · exact ⟨⟨1, by simp [L]⟩, Or.inl ⟨h1, h2⟩⟩
      · exact absurd ⟨d, h1, h2⟩ huv_adj
      · exact absurd (G.toPlaneTri.adj_symm ⟨d, h1, h2⟩) hno
      · exact ⟨⟨1, by simp [L]⟩, Or.inr ⟨h2, h1⟩⟩
      · exact absurd (h1.trans h2.symm) (hno_loop d)
      · exact ⟨⟨2, by simp [L]⟩, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨⟨3, by simp [L]⟩, Or.inl ⟨h1, by simp [L, h2]⟩⟩
      · exact absurd (G.toPlaneTri.adj_symm ⟨d, h1, h2⟩) huv_adj
      · exact ⟨⟨2, by simp [L]⟩, Or.inr ⟨h2, h1⟩⟩
      · exact absurd (h1.trans h2.symm) (hno_loop d)
    have hB_uv_card : (S_uv.filter (fun d => T.twin d ∉ S_uv)).card = 4 := c_uv.hB_card
    -- Every edge of `L` has EXACTLY ONE dart in `S_uv` (and its twin NOT in `S_uv`):
    have hL_one_side : ∀ d : GluedDart C P, T.vert d ∈ L.toFinset → T.head d ∈ L.toFinset →
        (d ∈ S_uv ∧ T.twin d ∉ S_uv) ∨ (T.twin d ∈ S_uv ∧ d ∉ S_uv) := by
      intro d hv hh
      obtain ⟨i, hi⟩ := hno_chord_C d hv hh
      -- Since `B_uv` has 4 darts and each corresponds injectively to an index in `Fin 4`, `i` is hit by some `b ∈ B_uv`:
      set B_uv := S_uv.filter (fun z => T.twin z ∉ S_uv)
      have hS_bd : ∀ z ∈ S_uv, T.twin z ∉ S_uv →
          ∃ j : Fin L.length,
            (T.vert z = L[j] ∧ T.head z = L[(j.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))) ∨
            (T.head z = L[j] ∧ T.vert z = L[(j.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))) :=
        c_uv.hB_cyc
      let idxOf (z : GluedDart C P) : Fin L.length :=
        if h : ∃ j : Fin L.length,
            (T.vert z = L[j] ∧ T.head z = L[(j.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))) ∨
            (T.head z = L[j] ∧ T.vert z = L[(j.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L])))
        then h.choose else ⟨0, by simp [L]⟩
      have hidx_inj : Set.InjOn idxOf B_uv := by
        intro a ha b hb hab
        have ha' := hS_bd a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        have hb' := hS_bd b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
        dsimp only [idxOf] at hab
        rw [dite_eq_left_of_eq_true (eq_true ha'), dite_eq_left_of_eq_true (eq_true hb')] at hab
        have has := ha'.choose_spec; have hbs := hb'.choose_spec; rw [hab] at has
        rcases has with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbs with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hno_par a b (h1.trans h3.symm) (h2.trans h4.symm)
        · exfalso; have := hno_par (T.twin a) b (h2.trans h4.symm) (by unfold DartTri.head; rw [T.twin_invol]; exact h1.trans h3.symm)
          exact (Finset.mem_filter.mp ha).2 (this ▸ (Finset.mem_filter.mp hb).1)
        · exfalso; have := hno_par (T.twin a) b (h1.trans h3.symm) (by unfold DartTri.head; rw [T.twin_invol]; exact h2.trans h4.symm)
          exact (Finset.mem_filter.mp ha).2 (this ▸ (Finset.mem_filter.mp hb).1)
        · exact hno_par a b (h2.trans h4.symm) (h1.trans h3.symm)
      have hsurj : B_uv.image idxOf = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_image_of_injOn hidx_inj, hB_uv_card, Finset.card_univ, Fintype.card_fin]; rfl)
      have hi_mem : i ∈ B_uv.image idxOf := by rw [hsurj]; exact Finset.mem_univ i
      rcases Finset.mem_image.mp hi_mem with ⟨b, hbB, hbi⟩
      have hb' := hS_bd b (Finset.mem_filter.mp hbB).1 (Finset.mem_filter.mp hbB).2
      dsimp only [idxOf] at hbi; rw [dite_eq_left_of_eq_true (eq_true hb')] at hbi
      have hbs := hbi ▸ hb'.choose_spec
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbs with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have hdb : d = b := hno_par d b (h1.trans h3.symm) (h2.trans h4.symm)
        exact Or.inl (hdb ▸ Finset.mem_filter.mp hbB)
      · have hdb : T.twin d = b := hno_par (T.twin d) b (h2.trans h4.symm) (by unfold DartTri.head; rw [T.twin_invol]; exact h1.trans h3.symm)
        have hbS := Finset.mem_filter.mp hbB
        exact Or.inr ⟨hdb.symm ▸ hbS.1, fun hm => hbS.2 (by rw [← hdb, T.twin_invol]; exact hm)⟩
      · have hdb : T.twin d = b := hno_par (T.twin d) b (h1.trans h3.symm) (by unfold DartTri.head; rw [T.twin_invol]; exact h2.trans h4.symm)
        have hbS := Finset.mem_filter.mp hbB
        exact Or.inr ⟨hdb.symm ▸ hbS.1, fun hm => hbS.2 (by rw [← hdb, T.twin_invol]; exact hm)⟩
      · have hdb : d = b := hno_par d b (h2.trans h4.symm) (h1.trans h3.symm)
        exact Or.inl (hdb ▸ Finset.mem_filter.mp hbB)
    have hint_sub : intV ⊆ intV0 := by
      intro a ha
      by_contra ha_not
      -- Choose a larger `DiskD'` enclosing `S_uv` AND all darts incident to `intV`!
      let F_big : Finset (GluedDart C P) := S_uv ∪ intV.image (fun z => (G.exists_dart z).choose)
      obtain ⟨_, DiskD', _, d_bd', _, hFbig_sub, hD'_nf, _, hFbig_int, _, _, hD'_conn,
        _, hd_bd'_B, _, _, _, _, _, _, _⟩ := G.large_disk_h1 F_big
      have hSuv_sub' : S_uv ⊆ DiskD' := Finset.subset_union_left.trans hFbig_sub
      have hint_int' : ∀ z ∈ intV, ∀ d : GluedDart C P, T.vert d = z → d ∈ DiskD' ∧ T.twin d ∈ DiskD' := fun z hz d hd =>
        hFbig_int (G.exists_dart z).choose (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)) d
          (Or.inl (hd.trans (G.exists_dart z).choose_spec.symm))
      have hSuv_int' : ∀ d ∈ S_uv, ∀ e : GluedDart C P, T.vert e = T.vert d → e ∈ DiskD' ∧ T.twin e ∈ DiskD' := fun d hd e he =>
        hFbig_int d (Finset.mem_union_left _ hd) e (Or.inl he)
      have hd_bd'_in : d_bd' ∈ DiskD' := (Finset.mem_filter.mp hd_bd'_B).1
      have hd_bd'_ntw : T.twin d_bd' ∉ DiskD' := (Finset.mem_filter.mp hd_bd'_B).2
      have hd_bd'_nSuv : d_bd' ∉ S_uv := fun hm => hd_bd'_ntw (hSuv_int' d_bd' hm d_bd' rfl).2
      have hv_bd'_nint : T.vert d_bd' ∉ intV := fun hm => hd_bd'_ntw (hint_int' _ hm d_bd' rfl).2
      have hv_bd'_nL : T.vert d_bd' ∉ L.toFinset := fun hm => by
        have hV : T.vert d_bd' ∈ S_uv.image T.vert := c_uv.hL_sub hm
        rcases Finset.mem_image.mp hV with ⟨d, hd, hdeq⟩
        exact hd_bd'_ntw (hSuv_int' d hd d_bd' hdeq.symm).2
      -- Define `Out := DiskD' \ S_uv`, `C_out := Out.filter (twin ∈ Out)`, `C_all' := DiskD'.filter (twin ∈ DiskD')`:
      set Out := DiskD' \ S_uv
      set C_out := Out.filter (fun z => T.twin z ∈ Out)
      set C_all' := DiskD'.filter (fun z => T.twin z ∈ DiskD')
      have hS_nf' : ∀ d ∈ S_uv, T.nextF d ∈ S_uv := c_uv.hnf
      have hOut_nf : ∀ d ∈ Out, T.nextF d ∈ Out := fun d hd => by
        rcases Finset.mem_sdiff.mp hd with ⟨h1, h2⟩
        exact Finset.mem_sdiff.mpr ⟨hD'_nf d h1, fun hm => h2 (by have := hS_nf' _ (hS_nf' _ hm); rwa [T.nextF_cube] at this)⟩
      have hOut_pf : ∀ d ∈ Out, T.prevF d ∈ Out := fun d hd => by unfold DartTri.prevF; exact hOut_nf _ (hOut_nf d hd)
      have hCout_sub : C_out ⊆ Out := Finset.filter_subset _ _
      have hCout_tw : ∀ d ∈ C_out, T.twin d ∈ C_out := fun d hd =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).2, by rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).1⟩
      have hDR_trans : ∀ {p q r : GluedDart C P}, DualReach T Out C_out p q → DualReach T Out C_out q r → DualReach T Out C_out p r :=
        fun ⟨w1, hv1, h1⟩ ⟨w2, hv2, h2⟩ => ⟨w1 ++ w2, dualWalkValid_append hv1 (h1.symm ▸ hv2), by rw [walkDart_append, h1, h2]⟩
      have hDR_symm : ∀ {p q : GluedDart C P}, DualReach T Out C_out p q → DualReach T Out C_out q p :=
        fun {p _} ⟨w, hv, h⟩ => ⟨revWalk w, h ▸ dualWalkValid_rev hOut_nf hCout_sub hCout_tw hv, h ▸ walkDart_rev T p w⟩
      have hDR_mem : ∀ {p q : GluedDart C P}, DualReach T Out C_out p q → q ∈ Out := by
        rintro p q ⟨w, hv, rfl⟩; induction w generalizing p with | nil => exact hv | cons s ss ih => cases s <;> exact ih hv.2
      -- Pick a dart `d_a ∈ Out` with `T.vert d_a = a`:
      obtain ⟨d_a, hda_v⟩ := G.exists_dart a
      have hda_out : d_a ∈ Out := Finset.mem_sdiff.mpr ⟨(hint_int' a ha d_a hda_v).1, fun hm =>
        ha_not (Finset.mem_sdiff.mpr ⟨hda_v ▸ Finset.mem_image_of_mem T.vert hm, Finset.disjoint_left.mp hdisj ha⟩)⟩
      have hd_bd'_out : d_bd' ∈ Out := Finset.mem_sdiff.mpr ⟨hd_bd'_in, hd_bd'_nSuv⟩
      -- Show ALL darts of `B_out := {d ∈ Out | T.twin d ∈ S_uv}` are mutually `DualReach` in `(Out, C_out)`!
      -- Walk CCW around `C` in the exterior sector at each corner:
      set B_out := Out.filter (fun z => T.twin z ∈ S_uv)
      have hBout_step : ∀ b ∈ B_out, ∃ b' ∈ B_out, T.vert b' = T.head b ∧ DualReach T Out C_out b b' := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb_out, htw_in⟩
        -- Start at `d_cur := T.nextF b` (which has `vert = T.head b`, `d_cur ∈ Out`) and step CCW around `T.head b` via `rotV` until hitting `B_out`!
        -- Actually, `T.twin b ∈ S_uv` has `vert = T.head b`. Walk `rotV` from `T.twin b`: wait — we want the FIRST dart out of `T.head b` that is in `Out` and whose `prevF` has `twin ∈ S_uv`?
        -- Even simpler: start at `d₀ := T.nextF b ∈ Out` (`T.vert d₀ = T.head b`, and `T.prevF d₀ = b ∈ Out`, `T.twin (T.prevF d₀) = T.twin b ∈ S_uv`!).
        -- Iterate `T.rotV⁻¹` (= `T.nextF ∘ T.twin`!) starting from `b`? Wait: `T.rotV` moves CW/CCW:
        -- `T.rotV d = T.twin (T.prevF d)`, so `T.rotV (T.nextF b) = T.twin b ∈ S_uv`!
        -- Therefore `T.twin b` is at step `1` of `rotV` from `T.nextF b`, and walking `T.rotV⁻¹` = `(T.rotV)^[deg - 1]` stays in `Out` until hitting `B_out`!
        -- Wait: `T.rotV` starting from `T.twin b` enters `S_uv` and eventually EXITS `S_uv` into `Out`, and then hits `T.nextF b ∈ Out`!
        -- Look at `g(t) := T.rotV^[t] (T.nextF b)` for `0 ≤ t < deg (T.head b)`:
        -- At `t = 0`: `g 0 = T.nextF b ∈ Out`. At `t = 1`: `g 1 = T.twin b ∈ S_uv`!
        -- Wait: `g (deg - 1) = T.nextF (T.twin (T.nextF b))` — wait: what is the LARGEST `t < deg` with `g t ∈ S_uv`?
        -- Let `t_max` be the largest `t < deg` with `g t ∈ S_uv` (exists since `g 1 = T.twin b ∈ S_uv` and `1 < deg` since `deg ≥ 4`!).
        -- Then `g t_max ∈ S_uv`, while `g (t_max + 1) = T.twin (T.prevF (g t_max)) ∈ Out` (if `t_max + 1 = deg`, `g deg = g 0 ∈ Out`!)!
        -- Wait: then `T.prevF (g t_max) ∈ S_uv` has `twin = g (t_max + 1) ∈ Out`, so `b' := g (t_max + 1)` has `b' ∈ Out ∧ T.twin b' ∈ S_uv`, i.e., `b' ∈ B_out`!!
        -- AND EVERY `s` with `t_max + 1 ≤ s ≤ deg` has `g s ∈ Out`, so walking `g (t_max + 1) → ... → g deg = T.nextF b` stays COMPLETELY in `(Out, C_out)`!!
        -- AND `T.vert b' = T.vert (g (t_max + 1)) = T.vert (T.nextF b) = T.head b`!!
        -- OH!! WHAT A 10-LINE GEM!!
        set v0 := T.head b
        set d0 := T.nextF b
        have hd0_v : T.vert d0 = v0 := T.vert_nextF b
        have hd0_out : d0 ∈ Out := hOut_nf b hb_out
        have hdeg4 : 4 ≤ G.deg v0 := glued_deg_ge_four P v0
        have hrot_v : ∀ t : ℕ, T.vert (T.rotV^[t] d0) = v0 := fun t => by
          induction t with | zero => exact hd0_v | succ t ih => rw [Function.iterate_succ_apply', T.vert_rotV, ih]
        have hrot_inD' : ∀ t : ℕ, T.rotV^[t] d0 ∈ DiskD' := fun t =>
          (hSuv_int' (T.twin b) htw_in (T.rotV^[t] d0) (hrot_v t)).1
        have hrot1 : T.rotV^[1] d0 = T.twin b := by
          simp only [Function.iterate_one]; change T.twin (T.prevF (T.nextF b)) = T.twin b; rw [T.prevF_nextF]
        have hrot_deg : T.rotV^[G.deg v0] d0 = d0 := by rw [← hd0_v]; exact G.rotV_pow_deg d0
        -- Let `A := (Finset.range (G.deg v0)).filter (fun t => T.rotV^[t] d0 ∈ S_uv)`; `1 ∈ A`!
        let A := (Finset.range (G.deg v0)).filter (fun t => T.rotV^[t] d0 ∈ S_uv)
        have h1A : 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrot1 ▸ htw_in⟩
        let tM := A.max' ⟨1, h1A⟩
        have htM_mem : tM ∈ A := Finset.max'_mem A ⟨1, h1A⟩
        have htM_lt : tM < G.deg v0 := Finset.mem_range.mp (Finset.mem_filter.mp htM_mem).1
        have htM_in : T.rotV^[tM] d0 ∈ S_uv := (Finset.mem_filter.mp htM_mem).2
        have hgt_out : ∀ s : ℕ, tM < s → s ≤ G.deg v0 → T.rotV^[s] d0 ∈ Out := fun s h1 h2 => by
          refine Finset.mem_sdiff.mpr ⟨hrot_inD' s, fun hm => ?_⟩
          by_cases heq : s = G.deg v0
          · subst heq; rw [hrot_deg] at hm; exact (Finset.mem_sdiff.mp hd0_out).2 hm
          · have hle : s ≤ tM := Finset.le_max' A s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩)
            omega
        set b' := T.rotV^[tM + 1] d0
        have hb'_out : b' ∈ Out := hgt_out (tM + 1) (by omega) (by omega)
        have hb'_tw : T.twin b' ∈ S_uv := by
          have heq : T.twin b' = T.prevF (T.rotV^[tM] d0) := by
            dsimp only [b']; rw [Function.iterate_succ_apply']; change T.twin (T.twin (T.prevF _)) = _; rw [T.twin_invol]
          rw [heq]; exact hS_nf' _ (hS_nf' _ htM_in)
        have hwalk : ∀ s : ℕ, tM + 1 ≤ s → s ≤ G.deg v0 → DualReach T Out C_out b' (T.rotV^[s] d0) := by
          intro s h1 h2
          induction s with
          | zero => omega
          | succ r ih =>
            by_cases heq : r + 1 = tM + 1
            · rw [heq]; exact ⟨[], hb'_out, rfl⟩
            · have hr := ih (by omega) (by omega)
              have hr_out : T.rotV^[r] d0 ∈ Out := hgt_out r (by omega) (by omega)
              have hr1_out : T.rotV^[r + 1] d0 ∈ Out := hgt_out (r + 1) (by omega) h2
              have hpf_out : T.prevF (T.rotV^[r] d0) ∈ Out := hOut_pf _ hr_out
              have hrot_eq : T.twin (T.prevF (T.rotV^[r] d0)) = T.rotV^[r + 1] d0 := by
                rw [Function.iterate_succ_apply']; rfl
              have hstep : DualReach T Out C_out (T.rotV^[r] d0) (T.rotV^[r + 1] d0) :=
                ⟨[.prevF, .twin], ⟨hr_out, Finset.mem_filter.mpr ⟨hpf_out, hrot_eq.symm ▸ hr1_out⟩, hrot_eq.symm ▸ hr1_out⟩, hrot_eq⟩
              exact hDR_trans hr hstep
        have hreach_d0 : DualReach T Out C_out b' d0 := hrot_deg ▸ hwalk (G.deg v0) (by omega) le_rfl
        have hreach_b : DualReach T Out C_out b d0 := ⟨[.nextF], ⟨hb_out, hd0_out⟩, rfl⟩
        exact ⟨b', Finset.mem_filter.mpr ⟨hb'_out, hb'_tw⟩, hrot_v (tM + 1), hDR_trans hreach_b (hDR_symm hreach_d0)⟩
      -- Note `B_out.card = 4` (bijection `twin` with `B_uv`), and every `b ∈ B_out` has `T.vert b ≠ T.head b` and `T.vert b ∈ L`:
      have hBout_card : B_out.card = 4 := by
        rw [← hB_uv_card]
        refine Finset.card_bij (fun d _ => T.twin d) ?_ ?_ ?_
        · intro d hd; rcases Finset.mem_filter.mp hd with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact (Finset.mem_sdiff.mp h1).2⟩
        · intro a _ b _ h; have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this
        · intro d hd; rcases Finset.mem_filter.mp hd with ⟨h1, h2⟩
          exact ⟨T.twin d, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(hSuv_int' d h1 d rfl).2, h2⟩,
            by rw [T.twin_invol]; exact h1⟩, T.twin_invol d⟩
      -- Every `b₁, b₂ ∈ B_out` are `DualReach` in `(Out, C_out)` (iterating `hBout_step` visits all 4 distinct vertices of `L`, hence all 4 darts of `B_out`!):
      have hBout_conn : ∀ b₁ ∈ B_out, ∀ b₂ ∈ B_out, DualReach T Out C_out b₁ b₂ := by
        -- First show `T.vert` is injective on `B_out` (Wait: `b ∈ B_out` has `twin b ∈ B_uv`, and `B_uv` has 4 darts along the 4-cycle `L`, oriented consistently? Wait: we don't even need `vert` injective if we check: at `b ∈ B_out`, `b' ∈ B_out` has `T.vert b' = T.head b`, and `b' ≠ b`, `b' ≠ twin`! In fact, in `B_out`, for any `b ∈ B_out`, `twin b ∈ B_uv` is ONE of the 4 cycle edges! So `B_out` has AT MOST 1 dart per cycle edge; walking `hBout_step` 0, 1, 2, 3 times visits a cycle of length 4!)
        -- Even simpler: prove `∀ b ∈ B_out, ∀ b' ∈ B_out, T.vert b' = T.head b → T.head b' ≠ T.vert b → ...`?
        -- Look! Since `b' ∈ B_out`, `T.twin b' ∈ B_uv`. Can `T.head b' = T.vert b`? If so, `b' = T.twin b` (`no_par`), impossible since `b' ∈ Out` while `T.twin b ∈ S_uv`!
        -- So in the 4-cycle graph `L`, `b₀ → b₁ → b₂ → b₃` NEVER backtracks (`T.head b_{k+1} ≠ T.vert b_k`), hence the 4 edges of `L` are visited in order, hitting ALL 4 elements of `B_out`!!
        intro b₁ hb₁ b₂ hb₂
        have hstep_nb : ∀ b ∈ B_out, ∃ b' ∈ B_out, T.vert b' = T.head b ∧ T.head b' ≠ T.vert b ∧ DualReach T Out C_out b b' := by
          intro b hb; obtain ⟨b', hb', hv, hr⟩ := hBout_step b hb
          refine ⟨b', hb', hv, fun hh => ?_, hr⟩
          have heq : b' = T.twin b := hno_par b' (T.twin b) hv (by unfold DartTri.head; rw [T.twin_invol]; exact hh)
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb').1).2 (heq ▸ (Finset.mem_filter.mp hb).2)
        have hb_L : ∀ b ∈ B_out, T.vert b ∈ L.toFinset ∧ T.head b ∈ L.toFinset := fun b hb => by
          have htwB := (Finset.mem_filter.mp hb).2
          have hntw : T.twin (T.twin b) ∉ S_uv := by rw [T.twin_invol]; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
          obtain ⟨i, hi⟩ := c_uv.hB_cyc (T.twin b) htwB hntw
          have h1 : T.vert (T.twin b) ∈ L.toFinset ∧ T.head (T.twin b) ∈ L.toFinset := by
            rcases hi with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
            · exact ⟨by change G.T.vert _ ∈ _; rw [ha]; exact List.mem_toFinset.mpr (List.getElem_mem _),
                     by change G.T.head _ ∈ _; rw [hb']; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
            · exact ⟨by change G.T.vert _ ∈ _; rw [hb']; exact List.mem_toFinset.mpr (List.getElem_mem _),
                     by change G.T.head _ ∈ _; rw [ha]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
          exact ⟨by have := h1.2; unfold DartTri.head at this; rwa [T.twin_invol] at this, h1.1⟩
        obtain ⟨c1, hc1, h1v, h1nb, hr01⟩ := hstep_nb b₁ hb₁
        obtain ⟨c2, hc2, h2v, h2nb, hr12⟩ := hstep_nb c1 hc1
        obtain ⟨c3, hc3, h3v, h3nb, hr23⟩ := hstep_nb c2 hc2
        -- The 4 vertices `T.vert b₁, T.vert c1, T.vert c2, T.vert c3` are pairwise distinct in `L` (since no 3-cycle in chordless `L`!)
        have hv01 : T.vert b₁ ≠ T.vert c1 := h1v ▸ hno_loop b₁
        have hv12 : T.vert c1 ≠ T.vert c2 := h2v ▸ hno_loop c1
        have hv23 : T.vert c2 ≠ T.vert c3 := h3v ▸ hno_loop c2
        have hv02 : T.vert b₁ ≠ T.vert c2 := fun h => h1nb (h2v.symm.trans h.symm)
        have hv13 : T.vert c1 ≠ T.vert c3 := fun h => h2nb (h3v.symm.trans h.symm)
        have hv03 : T.vert b₁ ≠ T.vert c3 := fun h => by
          -- Then `T.vert b₁ ~ T.vert c1 ~ T.vert c2 ~ T.vert b₁` is a 3-cycle inside `L` (impossible since `¬ adj x y ∧ ¬ adj u v`!)
          have hL0 := (hb_L b₁ hb₁).1; have hL1 := (hb_L c1 hc1).1; have hL2 := (hb_L c2 hc2).1
          have ha01 : (gluedPlaneTri P).adj (T.vert b₁) (T.vert c1) := ⟨b₁, rfl, h1v.symm⟩
          have ha12 : (gluedPlaneTri P).adj (T.vert c1) (T.vert c2) := ⟨c1, rfl, h2v.symm⟩
          have ha20 : (gluedPlaneTri P).adj (T.vert c2) (T.vert b₁) := ⟨c2, rfl, h3v.symm.trans h.symm⟩
          simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hL0 hL1 hL2
          rcases hL0 with e0 | e0 | e0 | e0 <;> rcases hL1 with e1 | e1 | e1 | e1 <;> rcases hL2 with e2 | e2 | e2 | e2
          all_goals first
            | exact hv01 (e0.trans e1.symm) | exact hv12 (e1.trans e2.symm) | exact hv02 (e0.trans e2.symm)
            | exact hno (e0 ▸ e1 ▸ ha01) | exact hno (G.toPlaneTri.adj_symm (e0 ▸ e1 ▸ ha01))
            | exact hno (e1 ▸ e2 ▸ ha12) | exact hno (G.toPlaneTri.adj_symm (e1 ▸ e2 ▸ ha12))
            | exact hno (e2 ▸ e0 ▸ ha20) | exact hno (G.toPlaneTri.adj_symm (e2 ▸ e0 ▸ ha20))
            | exact huv_adj (e0 ▸ e1 ▸ ha01) | exact huv_adj (G.toPlaneTri.adj_symm (e0 ▸ e1 ▸ ha01))
            | exact huv_adj (e1 ▸ e2 ▸ ha12) | exact huv_adj (G.toPlaneTri.adj_symm (e1 ▸ e2 ▸ ha12))
            | exact huv_adj (e2 ▸ e0 ▸ ha20) | exact huv_adj (G.toPlaneTri.adj_symm (e2 ▸ e0 ▸ ha20))
        have h4eq : ({b₁, c1, c2, c3} : Finset (GluedDart C P)) = B_out := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          · have hne01 : b₁ ≠ c1 := fun h => hv01 (congrArg T.vert h)
            have hne02 : b₁ ≠ c2 := fun h => hv02 (congrArg T.vert h)
            have hne03 : b₁ ≠ c3 := fun h => hv03 (congrArg T.vert h)
            have hne12 : c1 ≠ c2 := fun h => hv12 (congrArg T.vert h)
            have hne13 : c1 ≠ c3 := fun h => hv13 (congrArg T.vert h)
            have hne23 : c2 ≠ c3 := fun h => hv23 (congrArg T.vert h)
            rw [hBout_card, Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
                Finset.card_insert_of_notMem (by simp [hne12, hne13]),
                Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
        have hm2 : b₂ ∈ ({b₁, c1, c2, c3} : Finset (GluedDart C P)) := h4eq.symm ▸ hb₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
        rcases hm2 with rfl | rfl | rfl | rfl
        · exact ⟨[], (Finset.mem_filter.mp hb₁).1, rfl⟩
        · exact hr01
        · exact hDR_trans hr01 hr12
        · exact hDR_trans (hDR_trans hr01 hr12) hr23
      -- Now connect `d_a` to `d_bd'` inside `(Out, C_out)`!
      have hreach_out : DualReach T Out C_out d_a d_bd' := by
        obtain ⟨w, hvw, hweq⟩ := hD'_conn d_a (Finset.mem_sdiff.mp hda_out).1 d_bd' hd_bd'_in
        -- Helper: any walk in `(DiskD', C_all')` starting in `Out` either stays in `Out` to its endpoint OR hits `B_out`!
        have hsplit : ∀ (p : GluedDart C P) (wl : List DartStep),
            p ∈ Out → DualWalkValid T DiskD' C_all' p wl →
            DualReach T Out C_out p (walkDart T p wl) ∨ ∃ b ∈ B_out, DualReach T Out C_out p b := by
          intro p wl; induction wl generalizing p with
          | nil => intro hp _; exact Or.inl ⟨[], hp, rfl⟩
          | cons st ss ih =>
            intro hp hv; cases st with
            | nextF =>
              simp only [walkDart, stepDart]
              have hstep : DualReach T Out C_out p (T.nextF p) := ⟨[.nextF], ⟨hp, hOut_nf p hp⟩, rfl⟩
              rcases ih (T.nextF p) (hOut_nf p hp) hv.2 with h | ⟨b, hb, hr⟩
              · exact Or.inl (hDR_trans hstep h)
              · exact Or.inr ⟨b, hb, hDR_trans hstep hr⟩
            | prevF =>
              simp only [walkDart, stepDart]
              have hstep : DualReach T Out C_out p (T.prevF p) := ⟨[.prevF], ⟨hp, hOut_pf p hp⟩, rfl⟩
              rcases ih (T.prevF p) (hOut_pf p hp) hv.2 with h | ⟨b, hb, hr⟩
              · exact Or.inl (hDR_trans hstep h)
              · exact Or.inr ⟨b, hb, hDR_trans hstep hr⟩
            | twin =>
              simp only [walkDart, stepDart]
              by_cases htw_in : T.twin p ∈ S_uv
              · exact Or.inr ⟨p, Finset.mem_filter.mpr ⟨hp, htw_in⟩, ⟨[], hp, rfl⟩⟩
              · have htw_out : T.twin p ∈ Out := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv.1).2, htw_in⟩
                have hstep : DualReach T Out C_out p (T.twin p) :=
                  ⟨[.twin], ⟨Finset.mem_filter.mpr ⟨hp, htw_out⟩, htw_out⟩, rfl⟩
                rcases ih (T.twin p) htw_out hv.2 with h | ⟨b, hb, hr⟩
                · exact Or.inl (hDR_trans hstep h)
                · exact Or.inr ⟨b, hb, hDR_trans hstep hr⟩
        rcases hsplit d_a w hda_out hvw with hr | ⟨b1, hb1, hr1⟩
        · exact hweq ▸ hr
        · have hrev_v := dualWalkValid_rev hD'_nf (Finset.filter_subset _ _)
            (fun d hd => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).2, by rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).1⟩) hvw
          rw [hweq] at hrev_v
          rcases hsplit d_bd' (revWalk w) hd_bd'_out hrev_v with hr' | ⟨b2, hb2, hr2⟩
          · have hrev_end := walkDart_rev T d_a w; rw [hweq] at hrev_end; rw [hrev_end] at hr'
            exact hDR_symm hr'
          · exact hDR_trans hr1 (hDR_trans (hBout_conn b1 hb1 b2 hb2) (hDR_symm hr2))
      -- Propagate `a ∈ intV` along `hreach_out` to `T.vert d_bd' ∈ intV`, contradiction!
      obtain ⟨w_out, hvw_out, hweq_out⟩ := hreach_out
      have hno_CC_out : ∀ d ∈ C_out, T.vert d ∉ L.toFinset ∨ T.head d ∉ L.toFinset := fun d hd => by
        by_contra hboth; push Not at hboth
        rcases hL_one_side d hboth.1 hboth.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).2 h1
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).2).2 h1
      have hbd_in : T.vert d_bd' ∈ intV :=
        prop_intV_along_dualWalk G.toPlaneTri Out C_out L.toFinset intV hclosed hno_CC_out
          d_a w_out hvw_out a (T.vert d_bd') (Or.inl hda_v.symm) ha (Or.inl (by rw [hweq_out])) hv_bd'_nL
      exact hv_bd'_nint hbd_in
    -- Now `intV ⊆ intV0` and `intV.Nonempty`: pick `a₀ ∈ intV ⊆ intV0`, and propagate to ALL of `intV0` via `hS_dual`!
    obtain ⟨a₀, ha₀⟩ := hint_ne
    have ha₀0 : a₀ ∈ intV0 := hint_sub ha₀
    have hint0_sub : intV0 ⊆ intV := by
      intro b hb
      rcases Finset.mem_sdiff.mp ha₀0 with ⟨ha₀V, _⟩
      rcases Finset.mem_sdiff.mp hb with ⟨hbV, hbL⟩
      rcases Finset.mem_image.mp ha₀V with ⟨da, hda, hda_v⟩
      rcases Finset.mem_image.mp hbV with ⟨db, hdb, hdb_v⟩
      obtain ⟨w, hvw, hweq⟩ := c_uv.hdual da hda db hdb
      have hno_CC_in : ∀ d ∈ S_uv.filter (fun z => T.twin z ∈ S_uv), T.vert d ∉ L.toFinset ∨ T.head d ∉ L.toFinset := fun d hd => by
        by_contra hboth; push Not at hboth
        rcases hL_one_side d hboth.1 hboth.2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2 (Finset.mem_filter.mp hd).2
        · exact h2 (Finset.mem_filter.mp hd).1
      exact prop_intV_along_dualWalk G.toPlaneTri S_uv (S_uv.filter (fun z => T.twin z ∈ S_uv))
        L.toFinset intV hclosed hno_CC_in da w hvw a₀ b
        (Or.inl hda_v.symm) ha₀ (Or.inl (by rw [hweq, hdb_v])) hbL
    exact fun w hw => hint0_sub (hw_in_intV0 w hw)

/-! ### Part 3: `gluedSimplePlaneTri`, `gluedPhysPlane`, and exterior-vertex properties -/

noncomputable def gluedSimplePlaneTri {C : ContainerData} (P : PhysicalComplex C) :
    SimplePlaneTri (GluedDart C P) (GluedVert C) where
  toPlaneTri := gluedPlaneTri P
  deg_ge_four := glued_deg_ge_four P
  no_loop := glued_no_loop P
  no_parallel := glued_no_parallel P
  three_cycle_facial := glued_three_cycle_facial P
  cycle_enclosure := fun L h3 hnod hadj hchord =>
    let ⟨intV, e_i, h1, h2, h3', h4, h5, h6, h7, h8, h9, _⟩ :=
      cycle_enclosure_of_homotopy (gluedHomotopyDiskPlane P) (glued_no_loop P) (glued_no_parallel P)
        L h3 hnod hadj hchord
    ⟨intV, e_i, h1, h2, h3', h4, h5, h6, h7, h8, h9⟩
  common_nbr_enclosure := glued_common_nbr_enclosure P

noncomputable def gluedPhysPlane {C : ContainerData} (P : PhysicalComplex C) :
    PhysPlane (GluedDart C P) (GluedVert C) where
  toSimplePlaneTri := gluedSimplePlaneTri P
  physV := gluedPhysV C
  supp_sub_phys := Finset.Subset.refl _
  wallV := gluedWallV C
  wall_sub_phys := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact (mem_gluedPhysV_iff C _).mpr ⟨C.Q[i], C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt)), rfl⟩
  wNext := gluedWNext C
  wPrev := gluedWPrev C
  wall_three_sectors := glued_wall_three_sectors P
  weight_ineq := glued_weight_ineq P

/-- Every exterior vertex `v ∉ gluedPhysV C` has AT MOST 2 neighbors in `gluedPhysV C`
(used in Proposition 6.6 `p2` and Lemma 8.3 `triangle`). -/
lemma glued_ext_vert_phys_nbrs_le_two {C : ContainerData} (P : PhysicalComplex C)
    (v : GluedVert C) (hv : v ∉ gluedPhysV C) (N : Finset (GluedVert C))
    (hN_phys : N ⊆ gluedPhysV C) (hN_adj : ∀ w ∈ N, (gluedPlaneTri P).adj v w) :
    N.card ≤ 2 := by
  cases v with
  | phys p hp => exact absurd ((mem_gluedPhysV_iff C _).mpr ⟨p, hp, rfl⟩) hv
  | ext p hp =>
    have hk : 3 ≤ C.k := C.hk
    -- Every neighbor `w ∈ N` corresponds to a direction `d : Fin 6` with `inRefVert (eAdd p (unitVec d)) = true`!
    have hdir_ex : ∀ w ∈ N, ∃ d : Fin 6,
        inRefVert C.isRhom C.k (eAdd p (unitVec d)) = true ∧
        eisToVert C (eAdd p (unitVec d)) = w := by
      intro w hw
      obtain ⟨e, he1, he2⟩ := hN_adj w hw
      cases e with
      | phys dp => cases he1
      | ext fr hfr =>
        have hfr_p : fr.1 = p := by
          change eisToVert C fr.1 = GluedVert.ext p hp at he1
          rcases inRefFace_false_vert_fin C hfr with h1 | ⟨i, hi⟩
          · rw [eisToVert_ext C h1] at he1; exact GluedVert.ext.inj he1
          · rw [hi, eisToVert_bdry C i] at he1; cases he1
        have hhead_eq : (gluedDartTri P).head (.ext fr hfr) = eisToVert C (stepNextF fr).1 := by
          unfold DartTri.head; rw [← (gluedDartTri P).vert_nextF]; rfl
        have hw_phys := (mem_gluedPhysV_iff C w).mp (hN_phys hw)
        have hnf_in : inRefVert C.isRhom C.k (stepNextF fr).1 = true := by
          by_contra hnt; rw [Bool.not_eq_true] at hnt
          change (gluedDartTri P).head (.ext fr hfr) = w at he2
          rw [hhead_eq, eisToVert_ext C hnt] at he2
          rcases hw_phys with ⟨_, _, h⟩; rw [← he2] at h; cases h
        refine ⟨fr.2, ?_, ?_⟩
        · simpa [stepNextF, hfr_p] using hnf_in
        · simpa [stepNextF, hfr_p] using hhead_eq.symm.trans he2
    -- Count how many `d : Fin 6` satisfy `inRefVert (eAdd p (unitVec d)) = true` when `inRefVert p = false`: AT MOST 2!
    let Good := (Finset.univ : Finset (Fin 6)).filter (fun d => inRefVert C.isRhom C.k (eAdd p (unitVec d)) = true)
    have hN_le : N.card ≤ Good.card := by
      refine Finset.card_le_card_of_injOn (fun w => if h : w ∈ N then (hdir_ex w h).choose else 0) ?_ ?_
      · intro w hw; have hw' : w ∈ N := Finset.mem_coe.mp hw
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true hw')]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdir_ex w hw').choose_spec.1⟩)
      · intro w1 h1 w2 h2 heq
        have h1' : w1 ∈ N := Finset.mem_coe.mp h1; have h2' : w2 ∈ N := Finset.mem_coe.mp h2
        dsimp only at heq
        rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h2')] at heq
        rw [← (hdir_ex w1 h1').choose_spec.2, ← (hdir_ex w2 h2').choose_spec.2, heq]
    have hGood_le2 : Good.card ≤ 2 := by
      -- For `p = (a, b)` with `inRefVert C.isRhom C.k (a, b) = false` and `k ≥ 3`,
      -- at most 2 of the 6 unit neighbors `(a+1,b), (a,b+1), (a-1,b+1), (a-1,b), (a,b-1), (a+1,b-1)` lie in `Ω_ref`!
      rcases p with ⟨a, b⟩
      have hsub_le : ∀ (P : Fin 6 → Prop) [DecidablePred P],
          (∀ d₁ d₂ d₃ : Fin 6, d₁ < d₂ → d₂ < d₃ → ¬ (P d₁ ∧ P d₂ ∧ P d₃)) →
          ((Finset.univ : Finset (Fin 6)).filter P).card ≤ 2 := by
        intro Q _ hno3
        by_contra hgt; push Not at hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ : Finset (Fin 6)).filter Q).card)
        have hgt1 : 0 < (((Finset.univ : Finset (Fin 6)).filter Q) \ {x, y}).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
              Finset.card_pair hxy]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hgt1
        rcases Finset.mem_sdiff.mp hz with ⟨hzQ, hzn⟩
        have hxz : x ≠ z := fun h => hzn (by simp [h])
        have hyz : y ≠ z := fun h => hzn (by simp [h])
        have qx := (Finset.mem_filter.mp hx).2; have qy := (Finset.mem_filter.mp hy).2; have qz := (Finset.mem_filter.mp hzQ).2
        rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;> rcases lt_or_gt_of_ne hyz with h3 | h3
        · exact hno3 x y z h1 h3 ⟨qx, qy, qz⟩
        · exact hno3 x z y h2 h3 ⟨qx, qz, qy⟩
        · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
        · exact hno3 z x y h2 h1 ⟨qz, qx, qy⟩
        · exact hno3 y x z h1 h2 ⟨qy, qx, qz⟩
        · exact absurd (lt_trans h1 h2) (not_lt_of_gt h3)
        · exact hno3 y z x h3 h2 ⟨qy, qz, qx⟩
        · exact hno3 z y x h3 h1 ⟨qz, qy, qx⟩
      apply hsub_le
      intro d₁ d₂ d₃ h12 h23 ⟨h1, h2, h3⟩
      cases hr : C.isRhom <;> rw [hr] at hp h1 h2 h3
      · unfold inRefVert at hp h1 h2 h3
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          Bool.and_eq_false_iff, decide_eq_false_iff_not] at hp h1 h2 h3
        fin_cases d₁ <;> fin_cases d₂ <;> fin_cases d₃ <;>
          simp [eAdd, unitVec, rotEis] at h12 h23 h1 h2 h3 <;> omega
      · unfold inRefVert at hp h1 h2 h3
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          Bool.and_eq_false_iff, decide_eq_false_iff_not] at hp h1 h2 h3
        fin_cases d₁ <;> fin_cases d₂ <;> fin_cases d₃ <;>
          simp [eAdd, unitVec, rotEis] at h12 h23 h1 h2 h3 <;> omega
    exact hN_le.trans hGood_le2

/-- No exterior dart has all three vertices of its left face in `gluedPhysV C` (equivalently:
if `d : GluedDart C P` has `vert d, head d, oppLeft d ∈ gluedPhysV C`, then `d` is a physical dart!). -/
lemma glued_dart_is_phys_of_three_phys_verts {C : ContainerData} (P : PhysicalComplex C)
    (d : GluedDart C P)
    (hv : (gluedDartTri P).vert d ∈ gluedPhysV C)
    (hh : (gluedDartTri P).head d ∈ gluedPhysV C)
    (ho : (gluedPlaneTri P).oppLeft d ∈ gluedPhysV C) :
    ∃ dp : PhysDart C P, d = .phys dp := by
  cases d with
  | phys dp => exact ⟨dp, rfl⟩
  | ext fr hfr =>
    exfalso
    have hin : ∀ x : Eis, eisToVert C x ∈ gluedPhysV C → inRefVert C.isRhom C.k x = true := fun x hx => by
      by_contra hnt; rw [Bool.not_eq_true] at hnt
      rw [eisToVert_ext C hnt] at hx
      rcases (mem_gluedPhysV_iff C _).mp hx with ⟨_, _, h⟩; cases h
    have h1 : inRefVert C.isRhom C.k fr.1 = true := hin fr.1 hv
    have h2 : inRefVert C.isRhom C.k (stepNextF fr).1 = true := by
      apply hin; unfold DartTri.head at hh; rw [← (gluedDartTri P).vert_nextF] at hh; exact hh
    have h3 : inRefVert C.isRhom C.k (stepNextF (stepNextF fr)).1 = true := hin _ ho
    unfold inRefFace at hfr; simp [h1, h2, h3] at hfr

/-! ### Part 4: Master Section 2.1–2.3 entry point `glued_plane_of_counterexample` -/

/-- Proposition 2.8 (`diskred`) + Lemma 3.1 (`weights`): any counterexample packing of `T_k - 1`
unit-separated points inside an equilateral triangle of side `ℓ < k` (`k ≥ 3`) produces a
container `C : ContainerData` with `C.E0 < 2` and a physical Delaunay complex `P : PhysicalComplex C`,
whose glued extended plane `gluedPhysPlane P` is simultaneously a `PhysPlane` and a `HomotopyDiskPlane`. -/
noncomputable def glued_plane_of_counterexample {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < (k : ℝ))
    {pts : Finset Pt} (hcard : pts.card = Tnum k - 1)
    (hsep : Set.Pairwise (pts : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (pts : Set Pt) ⊆ stdTri ℓ) :
    Σ (C : ContainerData), PhysicalComplex C :=
  let C := build_container_data hk hℓ_lt hcard hsep hsub
  ⟨C, build_physical_complex C⟩

end Conjectures.ArxivProblems.TriangularMinusOneAux
