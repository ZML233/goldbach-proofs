import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge5
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoPairs
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoStrip
import Conjectures.ArxivProblems.TriangularMinusOne.StarContourThree

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.3a (`ExcessLarge4Flip`):
- `no_P4_crit_matching`: on `totalP = 4`, no 2-edge critical matching can exist.
- `flip_one_crit`: flipping a single critical edge on `totalP = 4` yields a `HomotopyDiskPlane`
  with `totalP = 2`, `deg ≥ 4`, exact degree formula, and unchanged darts outside `dartDia`.
- `link7_of_deg7` / `link8_of_deg8`: cyclic indexing of 7- and 8-links via `rotVInv`.
- `no_homotopy_7755_path5757`: rules out `(7, 5, 5, 7)` inducing `5 — 7 — 5 — 7`.
- `no_homotopy_7755_star_7_55_7`: rules out `(7, 5, 5, 7)` with the `7` adjacent to both `5`s.
- `no_homotopy_7755_tri`: rules out `(7, 7, 5, 5)` containing a `(7, 7, 5)` facial triangle.

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7.3.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge4Flip

variable {D V : Type*}

/-! ### Part 1: Matching exclusion and single critical edge flip on `totalP = 4` -/

/-- Outside `dartDia T d₀`, `T.flip d₀` leaves `twin`, `nextF`, `prevF`, `vert`, and `head` unchanged. -/
lemma flip_outside_eq (T : DartTri D V) (d₀ : D)
    (hdisj : T.twin d₀ ≠ T.nextF d₀ ∧ T.twin d₀ ≠ T.prevF d₀)
    {d : D} (hd : d ∉ dartDia T d₀) :
    (T.flip d₀ hdisj).twin d = T.twin d ∧
    (T.flip d₀ hdisj).nextF d = T.nextF d ∧
    (T.flip d₀ hdisj).prevF d = T.prevF d ∧
    (T.flip d₀ hdisj).vert d = T.vert d ∧
    (T.flip d₀ hdisj).head d = T.head d := by
  simp only [dartDia, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨h0, h1, h2, he0, he1, he2⟩ := hd
  have htw : (T.flip d₀ hdisj).twin d = T.twin d := rfl
  have hnf : (T.flip d₀ hdisj).nextF d = T.nextF d := by
    change (if d = d₀ then T.prevF d₀
      else if d = T.prevF d₀ then T.nextF (T.twin d₀)
      else if d = T.nextF (T.twin d₀) then d₀
      else if d = T.twin d₀ then T.prevF (T.twin d₀)
      else if d = T.prevF (T.twin d₀) then T.nextF d₀
      else if d = T.nextF d₀ then T.twin d₀
      else T.nextF d) = T.nextF d
    simp only [h0, h1, h2, he0, he1, he2, ↓reduceIte]
  have hv : (T.flip d₀ hdisj).vert d = T.vert d := by
    change (if d = d₀ then T.vert (T.prevF (T.twin d₀))
      else if d = T.twin d₀ then T.vert (T.prevF d₀)
      else T.vert d) = T.vert d
    simp only [h0, he0, ↓reduceIte]
  have htd_ne0 : T.twin d ≠ d₀ := fun h => he0 (by rw [← h, T.twin_invol])
  have htd_nee0 : T.twin d ≠ T.twin d₀ := fun h => h0 (by rw [← T.twin_invol d, h, T.twin_invol])
  have hh : (T.flip d₀ hdisj).head d = T.head d := by
    unfold DartTri.head; rw [htw]
    change (if T.twin d = d₀ then T.vert (T.prevF (T.twin d₀))
      else if T.twin d = T.twin d₀ then T.vert (T.prevF d₀)
      else T.vert (T.twin d)) = T.vert (T.twin d)
    simp only [htd_ne0, htd_nee0, ↓reduceIte]
  have hpf_not : T.prevF d ∉ dartDia T d₀ := fun hmem => by
    have := T.nextF_prevF d
    simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact h1 (by rw [← this, h])
    · exact h2 (by rw [← this, h]; rfl)
    · exact h0 (by rw [← this, h, T.nextF_prevF])
    · exact he1 (by rw [← this, h])
    · exact he2 (by rw [← this, h]; rfl)
    · exact he0 (by rw [← this, h, T.nextF_prevF])
  have hpf : (T.flip d₀ hdisj).prevF d = T.prevF d := by
    have hnf_pf : (T.flip d₀ hdisj).nextF (T.prevF d) = d := by
      simp only [dartDia, Finset.mem_insert, Finset.mem_singleton, not_or] at hpf_not
      change (if T.prevF d = d₀ then T.prevF d₀
        else if T.prevF d = T.prevF d₀ then T.nextF (T.twin d₀)
        else if T.prevF d = T.nextF (T.twin d₀) then d₀
        else if T.prevF d = T.twin d₀ then T.prevF (T.twin d₀)
        else if T.prevF d = T.prevF (T.twin d₀) then T.nextF d₀
        else if T.prevF d = T.nextF d₀ then T.twin d₀
        else T.nextF (T.prevF d)) = d
      simp only [hpf_not.1, hpf_not.2.1, hpf_not.2.2.1, hpf_not.2.2.2.1, hpf_not.2.2.2.2.1, hpf_not.2.2.2.2.2, ↓reduceIte]
      exact T.nextF_prevF d
    have h := (T.flip d₀ hdisj).prevF_nextF (T.prevF d)
    rwa [hnf_pf] at h
  exact ⟨htw, hnf, hpf, hv, hh⟩

/-- `T.flip d₀` preserves `vert` on all 4 boundary darts of `dartDia T d₀`, and sends
`d₀ ↦ oppRight d₀`, `twin d₀ ↦ oppLeft d₀`. -/
lemma flip_vert_eq (T : DartTri D V) (d₀ : D)
    (hdisj : T.twin d₀ ≠ T.nextF d₀ ∧ T.twin d₀ ≠ T.prevF d₀) (e : D) :
    (T.flip d₀ hdisj).vert e =
      if e = d₀ then T.vert (T.prevF (T.twin d₀))
      else if e = T.twin d₀ then T.vert (T.prevF d₀)
      else T.vert e := rfl

/-- On `totalP = 4`, no vertex-disjoint matching of 2 critical edges can exist. -/
theorem no_P4_crit_matching (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {d1 d2 : D} (hM : IsCritMatching G_p.toPlaneTri [d1, d2]) : False := by
  have hsh := totalP_flip_matching_ge_two G G_p hG [d1, d2] hM
  simp only [List.length_cons, List.length_nil, hP4] at hsh
  have hc1 := hM.1 d1 (by simp)
  have hc2 := hM.1 d2 (by simp)
  have hdisj := (List.pairwise_cons.mp hM.2).1 d2 (by simp)
  let S : Finset V := ({G_p.toPlaneTri.oppLeft d1, G_p.toPlaneTri.oppRight d1} : Finset V) ∩
    ({G_p.toPlaneTri.oppLeft d2, G_p.toPlaneTri.oppRight d2} : Finset V)
  have hsub : sharedDeg5 G_p.toPlaneTri [d1, d2] ⊆ S := by
    intro v hv
    simp only [sharedDeg5, Finset.mem_filter] at hv
    have hop := hv.2.2; unfold oppCount at hop
    simp only [List.filter_cons, List.filter_nil] at hop
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · by_contra h1; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
      by_cases h2 : v = G_p.toPlaneTri.oppLeft d2 ∨ v = G_p.toPlaneTri.oppRight d2 <;>
        simp [h1.1, h1.2, h2] at hop
    · by_contra h2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      by_cases h1 : v = G_p.toPlaneTri.oppLeft d1 ∨ v = G_p.toPlaneTri.oppRight d1 <;>
        simp [h2.1, h2.2, h1] at hop
  have hle1 : S.card ≤ 1 := crit_edges_shared_opp_card_le_one G_p hc1 hc2 hdisj
  have := Finset.card_le_card hsub; omega

/-- Flip a single critical edge `d` on a `HomotopyDiskPlane` with underlying `PhysPlane` and
`totalP = 4`. Returns `G'` with `totalP = 2`, `deg ≥ 4`, exact degree formula, preservation of
all darts outside `dartDia G_p.T d`, and preservation of all non-flipped edges. -/
theorem flip_one_crit (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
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
      (∀ e : D, G'.T.vert e =
        if e = d then G_p.toPlaneTri.oppRight d
        else if e = G_p.T.twin d then G_p.toPlaneTri.oppLeft d
        else G_p.T.vert e) ∧
      (∀ x y : V, (x ≠ G_p.T.vert d ∨ y ≠ G_p.T.head d) →
        (x ≠ G_p.T.head d ∨ y ≠ G_p.T.vert d) →
        G_p.toPlaneTri.adj x y → G'.toPlaneTri.adj x y) ∧
      (∀ x y : V, x ≠ G_p.T.vert d → x ≠ G_p.T.head d →
        G_p.toPlaneTri.adj x y → G'.toPlaneTri.adj x y) ∧
      G'.toPlaneTri.adj (G_p.toPlaneTri.oppLeft d) (G_p.toPlaneTri.oppRight d) := by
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
    unfold DartTri.head
    have htw : G'.T.twin e = G_p.T.twin e := by
      change G.T.twin e = G_p.T.twin e; rw [hT]
    rw [htw, hG'_vert (G_p.T.twin e)]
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
  have hG'_deg4 : ∀ v : V, 4 ≤ G'.deg v := fun v => by
    have h1 := hG'_deg v; have h2 := hdeg4 v
    by_cases hv : v = G_p.T.vert d ∨ v = G_p.T.head d
    · rcases hv with rfl | rfl <;> (split_ifs at h1 <;> omega)
    · simp only [hv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
  have hG'_P2 : G'.toPlaneTri.totalP = 2 := by
    let U : Finset V := G'.suppV ∪ G_p.suppV
    have hsum_G' : G'.toPlaneTri.totalP = ∑ v ∈ U, G'.toPlaneTri.posExc v := by
      unfold PlaneTri.totalP; refine Finset.sum_subset Finset.subset_union_left fun v _ hv => ?_
      unfold PlaneTri.posExc; rw [G'.deg_eq_six_of_notMem v hv]; rfl
    have hsum_Gp : G_p.toPlaneTri.totalP = ∑ v ∈ U, G_p.toPlaneTri.posExc v := by
      unfold PlaneTri.totalP; refine Finset.sum_subset Finset.subset_union_right fun v _ hv => ?_
      unfold PlaneTri.posExc; rw [G_p.deg_eq_six_of_notMem v hv]; rfl
    have hv_in : G_p.T.vert d ∈ U := Finset.mem_union_right _ (Finset.mem_filter.mp (G_p.mem_posVerts_iff.mpr hd.1)).1
    have hh_in : G_p.T.head d ∈ U := Finset.mem_union_right _ (Finset.mem_filter.mp (G_p.mem_posVerts_iff.mpr hd.2.1)).1
    have hdiff : ∀ v ∈ U, G_p.toPlaneTri.posExc v = G'.toPlaneTri.posExc v +
        (if v = G_p.T.vert d then 1 else 0) + (if v = G_p.T.head d then 1 else 0) := by
      intro v _; have hg := hG'_deg v; unfold PlaneTri.posExc
      by_cases h1 : v = G_p.T.vert d
      · subst h1
        have hnL : G_p.T.vert d ≠ G_p.toPlaneTri.oppLeft d := fun h => by rw [h] at hd; omega
        have hnR : G_p.T.vert d ≠ G_p.toPlaneTri.oppRight d := fun h => by rw [h] at hd; omega
        have hvh : G_p.T.vert d ≠ G_p.T.head d := G_p.no_loop d
        simp only [true_or, ↓reduceIte, hnL, hnR, or_self, sub_zero, add_zero, hvh] at hg ⊢; omega
      by_cases h2 : v = G_p.T.head d
      · subst h2
        have hnL : G_p.T.head d ≠ G_p.toPlaneTri.oppLeft d := fun h => by rw [h] at hd; omega
        have hnR : G_p.T.head d ≠ G_p.toPlaneTri.oppRight d := fun h => by rw [h] at hd; omega
        simp only [or_true, ↓reduceIte, hnL, hnR, or_self, add_zero, h1] at hg ⊢; omega
      by_cases h3 : v = G_p.toPlaneTri.oppLeft d ∨ v = G_p.toPlaneTri.oppRight d
      · rcases h3 with rfl | rfl <;>
          (simp only [h1, h2, or_self, ↓reduceIte, sub_zero, add_zero, true_or, or_true] at hg ⊢; omega)
      · simp only [h1, h2, h3, or_self, ↓reduceIte, sub_zero, add_zero] at hg ⊢; omega
    have hsum := Finset.sum_congr rfl hdiff
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hv_in, hh_in, ↓reduceIte] at hsum
    rw [← hsum_Gp, ← hsum_G', hP4] at hsum; omega
  have hpres : ∀ e : D, e ∉ dartDia G_p.T d →
      G'.T.twin e = G_p.T.twin e ∧ G'.T.nextF e = G_p.T.nextF e ∧
      G'.T.prevF e = G_p.T.prevF e ∧ G'.T.vert e = G_p.T.vert e ∧
      G'.T.head e = G_p.T.head e := fun e he => by
    have ho := flip_outside_eq G.T d hdisj (by rwa [hT])
    change (G.T.flip d hdisj).twin e = _ ∧ _ at ho ⊢; rw [← hT]; exact ho
  have hadj_gen : ∀ x y : V, (x ≠ G_p.T.vert d ∨ y ≠ G_p.T.head d) →
      (x ≠ G_p.T.head d ∨ y ≠ G_p.T.vert d) →
      G_p.toPlaneTri.adj x y → G'.toPlaneTri.adj x y := by
    rintro x y hne1 hne2 ⟨e, hev, heh⟩
    have hne_d : e ≠ d := fun h => by subst h; rcases hne1 with h | h; exact h hev.symm; exact h heh.symm
    have hne_tw : e ≠ G_p.T.twin d := fun h => by
      subst h; rcases hne2 with h | h
      · exact h hev.symm
      · unfold DartTri.head at heh; rw [G_p.T.twin_invol] at heh; exact h heh.symm
    have htw_ne_d : G_p.T.twin e ≠ d := fun h => hne_tw (by rw [← G_p.T.twin_invol e, h])
    refine ⟨e, ?_, ?_⟩
    · rw [hG'_vert e]; simp [hne_d, hne_tw, hev]
    · rw [hG'_head e]; simp [htw_ne_d, hne_d, heh]
  have hadj_LR : G'.toPlaneTri.adj (G_p.toPlaneTri.oppLeft d) (G_p.toPlaneTri.oppRight d) := by
    refine ⟨G_p.T.twin d, ?_, ?_⟩
    · rw [hG'_vert (G_p.T.twin d)]
      have hne : G_p.T.twin d ≠ d := fun h => by
        have := congrArg G_p.T.vert h; exact G_p.no_loop d this.symm
      simp [hne]
    · rw [hG'_head (G_p.T.twin d), G_p.T.twin_invol]; simp
  exact ⟨G', hG'_P2, hG'_deg4, hG'_deg, hpres, hG'_vert, hadj_gen,
    fun x y hx1 hx2 => hadj_gen x y (Or.inl hx1) (Or.inl hx2), hadj_LR⟩

/-! ### Part 2: Cyclic indexing of 7- and 8-links via `rotVInv` -/

lemma link7_of_deg7 (G : PhysPlane D V) {c : V} (hc : G.deg c = 7) :
    ∃ (f : Fin 7 → D),
      (∀ i : Fin 7, G.T.vert (f i) = c) ∧
      (∀ i : Fin 7, G.T.rotVInv (f i) = f (i + 1)) ∧
      Function.Injective (fun i : Fin 7 => G.T.head (f i)) ∧
      (∀ i : Fin 7, G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f (i + 1)))) ∧
      (∀ i : Fin 7, G.toPlaneTri.oppLeft (f i) = G.T.head (f (i - 1)) ∧
        G.toPlaneTri.oppRight (f i) = G.T.head (f (i + 1))) ∧
      (∀ x : V, G.toPlaneTri.adj c x ↔ ∃ i : Fin 7, G.T.head (f i) = x) := by
  obtain ⟨d₀, hd₀⟩ := G.exists_dart c
  let f : Fin 7 → D := fun i => G.T.rotVInv^[i.val] d₀
  have hfv : ∀ i : Fin 7, G.T.vert (f i) = c := fun i => by
    dsimp only [f]; rw [vert_rotVInv_iter, hd₀]
  have hf_rot : ∀ i : Fin 7, G.T.rotVInv (f i) = f (i + 1) := fun i => by
    dsimp only [f]; rw [← Function.iterate_succ_apply' G.T.rotVInv i.val d₀]
    by_cases h6 : i.val = 6
    · have hi1 : i + 1 = 0 := Fin.ext (by change (i.val + 1) % 7 = 0; omega)
      rw [hi1]; simp only [Fin.val_zero, Function.iterate_zero_apply]
      rw [show i.val.succ = G.deg (G.T.vert d₀) by rw [hd₀, hc]; omega]
      exact rotVInv_pow_deg G.toPlaneTri d₀
    · rw [show (i + 1).val = i.val + 1 by change (i.val + 1) % 7 = i.val + 1; omega]
  have hf_inj : Function.Injective (fun i : Fin 7 => G.T.head (f i)) := by
    intro i j hij
    have hd_eq : f i = f j := G.no_parallel (f i) (f j) ((hfv i).trans (hfv j).symm) hij
    by_contra hne; have hnev : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hnev with hlt | hgt
    · have hst : G.T.rotVInv^[j.val - i.val] (f i) = f i := by
        dsimp only [f] at hd_eq ⊢; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hd_eq]
      exact rotVInv_inj_lt G.toPlaneTri (f i) (by omega) (by rw [hfv i, hc]; omega) hst
    · have hst : G.T.rotVInv^[i.val - j.val] (f j) = f j := by
        dsimp only [f] at hd_eq ⊢; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hd_eq]
      exact rotVInv_inj_lt G.toPlaneTri (f j) (by omega) (by rw [hfv j, hc]; omega) hst
  have hf_opp : ∀ i : Fin 7, G.toPlaneTri.oppLeft (f i) = G.T.head (f (i - 1)) ∧
      G.toPlaneTri.oppRight (f i) = G.T.head (f (i + 1)) := fun i => by
    constructor
    · have hr : G.T.nextF (G.T.twin (f (i - 1))) = f i := by
        change G.T.rotVInv (f (i - 1)) = f i; rw [hf_rot]; simp
      have h1 : G.T.prevF (f i) = G.T.twin (f (i - 1)) := by
        rw [← hr]; unfold DartTri.prevF; rw [G.T.nextF_cube]
      unfold PlaneTri.oppLeft; rw [h1]; rfl
    · have hr : G.T.nextF (G.T.twin (f i)) = f (i + 1) := hf_rot i
      unfold PlaneTri.oppRight
      have hpf : G.T.prevF (G.T.twin (f i)) = G.T.nextF (f (i + 1)) := by rw [← hr]; rfl
      rw [hpf]; unfold DartTri.head; exact G.T.vert_nextF _
  have hf_adj : ∀ i : Fin 7, G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f (i + 1))) := fun i => by
    rw [← (hf_opp i).2]; exact G.toPlaneTri.adj_head_oppRight (f i)
  have hf_iff : ∀ x : V, G.toPlaneTri.adj c x ↔ ∃ i : Fin 7, G.T.head (f i) = x := fun x =>
    ⟨fun ⟨d, hdv, hdh⟩ => by
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri d₀ d (hd₀.trans hdv.symm)
      rw [hd₀, hc] at hk; exact ⟨⟨k, hk⟩, by dsimp only [f]; rw [hkeq]; exact hdh⟩,
     fun ⟨i, hi⟩ => ⟨f i, hfv i, hi⟩⟩
  exact ⟨f, hfv, hf_rot, hf_inj, hf_adj, hf_opp, hf_iff⟩

lemma link8_of_deg8 (G : PhysPlane D V) {c : V} (hc : G.deg c = 8) :
    ∃ (f : Fin 8 → D),
      (∀ i : Fin 8, G.T.vert (f i) = c) ∧
      (∀ i : Fin 8, G.T.rotVInv (f i) = f (i + 1)) ∧
      Function.Injective (fun i : Fin 8 => G.T.head (f i)) ∧
      (∀ i : Fin 8, G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f (i + 1)))) ∧
      (∀ i : Fin 8, G.toPlaneTri.oppLeft (f i) = G.T.head (f (i - 1)) ∧
        G.toPlaneTri.oppRight (f i) = G.T.head (f (i + 1))) ∧
      (∀ x : V, G.toPlaneTri.adj c x ↔ ∃ i : Fin 8, G.T.head (f i) = x) := by
  obtain ⟨d₀, hd₀⟩ := G.exists_dart c
  let f : Fin 8 → D := fun i => G.T.rotVInv^[i.val] d₀
  have hfv : ∀ i : Fin 8, G.T.vert (f i) = c := fun i => by
    dsimp only [f]; rw [vert_rotVInv_iter, hd₀]
  have hf_rot : ∀ i : Fin 8, G.T.rotVInv (f i) = f (i + 1) := fun i => by
    dsimp only [f]; rw [← Function.iterate_succ_apply' G.T.rotVInv i.val d₀]
    by_cases h7 : i.val = 7
    · have hi1 : i + 1 = 0 := Fin.ext (by change (i.val + 1) % 8 = 0; omega)
      rw [hi1]; simp only [Fin.val_zero, Function.iterate_zero_apply]
      rw [show i.val.succ = G.deg (G.T.vert d₀) by rw [hd₀, hc]; omega]
      exact rotVInv_pow_deg G.toPlaneTri d₀
    · rw [show (i + 1).val = i.val + 1 by change (i.val + 1) % 8 = i.val + 1; omega]
  have hf_inj : Function.Injective (fun i : Fin 8 => G.T.head (f i)) := by
    intro i j hij
    have hd_eq : f i = f j := G.no_parallel (f i) (f j) ((hfv i).trans (hfv j).symm) hij
    by_contra hne; have hnev : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hnev with hlt | hgt
    · have hst : G.T.rotVInv^[j.val - i.val] (f i) = f i := by
        dsimp only [f] at hd_eq ⊢; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hd_eq]
      exact rotVInv_inj_lt G.toPlaneTri (f i) (by omega) (by rw [hfv i, hc]; omega) hst
    · have hst : G.T.rotVInv^[i.val - j.val] (f j) = f j := by
        dsimp only [f] at hd_eq ⊢; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hd_eq]
      exact rotVInv_inj_lt G.toPlaneTri (f j) (by omega) (by rw [hfv j, hc]; omega) hst
  have hf_opp : ∀ i : Fin 8, G.toPlaneTri.oppLeft (f i) = G.T.head (f (i - 1)) ∧
      G.toPlaneTri.oppRight (f i) = G.T.head (f (i + 1)) := fun i => by
    constructor
    · have hr : G.T.nextF (G.T.twin (f (i - 1))) = f i := by
        change G.T.rotVInv (f (i - 1)) = f i; rw [hf_rot]; simp
      have h1 : G.T.prevF (f i) = G.T.twin (f (i - 1)) := by
        rw [← hr]; unfold DartTri.prevF; rw [G.T.nextF_cube]
      unfold PlaneTri.oppLeft; rw [h1]; rfl
    · have hr : G.T.nextF (G.T.twin (f i)) = f (i + 1) := hf_rot i
      unfold PlaneTri.oppRight
      have hpf : G.T.prevF (G.T.twin (f i)) = G.T.nextF (f (i + 1)) := by rw [← hr]; rfl
      rw [hpf]; unfold DartTri.head; exact G.T.vert_nextF _
  have hf_adj : ∀ i : Fin 8, G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f (i + 1))) := fun i => by
    rw [← (hf_opp i).2]; exact G.toPlaneTri.adj_head_oppRight (f i)
  have hf_iff : ∀ x : V, G.toPlaneTri.adj c x ↔ ∃ i : Fin 8, G.T.head (f i) = x := fun x =>
    ⟨fun ⟨d, hdv, hdh⟩ => by
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri d₀ d (hd₀.trans hdv.symm)
      rw [hd₀, hc] at hk; exact ⟨⟨k, hk⟩, by dsimp only [f]; rw [hkeq]; exact hdh⟩,
     fun ⟨i, hi⟩ => ⟨f i, hfv i, hi⟩⟩
  exact ⟨f, hfv, hf_rot, hf_inj, hf_adj, hf_opp, hf_iff⟩

/-! ### Part 3: Homotopy exclusions for `totalP = 2` configurations -/

private lemma rotVInv_gap_of_ne (G : PlaneTri D V) {d₁ d₂ : D}
    (hv : G.T.vert d₁ = G.T.vert d₂) (hne : d₁ ≠ d₂) :
    ∃ r : ℕ, 0 < r ∧ r < G.deg (G.T.vert d₁) ∧ G.T.rotVInv^[r] d₁ = d₂ := by
  obtain ⟨r, hr, heq⟩ := rotVInv_trans G d₁ d₂ hv
  refine ⟨r, ?_, hr, heq⟩
  by_contra h0; push Not at h0
  have : r = 0 := by omega
  subst this; exact hne heq

private lemma exists_shortest_to_three (G : HomotopyDiskPlane D V)
    {u t₁ t₂ t₃ : V} (h1 : u ≠ t₁) (h2 : u ≠ t₂) (h3 : u ≠ t₃) :
    ∃ (t : V) (P : List D) (hS : IsShortestDartPath G.T u t P),
      (t = t₁ ∨ t = t₂ ∨ t = t₃) ∧
      (∀ i : Fin (P.length - 1),
        let x := G.T.vert (P[i.val + 1]'(by omega))
        x ≠ u ∧ x ≠ t₁ ∧ x ≠ t₂ ∧ x ≠ t₃) := by
  obtain ⟨P₁, hS₁⟩ := exists_shortest_path_of_homotopy G h1
  obtain ⟨P₂, hS₂⟩ := exists_shortest_path_of_homotopy G h2
  obtain ⟨P₃, hS₃⟩ := exists_shortest_path_of_homotopy G h3
  have hpick : ∃ (t : V) (P : List D) (hS : IsShortestDartPath G.T u t P),
      (t = t₁ ∨ t = t₂ ∨ t = t₃) ∧ P.length ≤ P₁.length ∧ P.length ≤ P₂.length ∧ P.length ≤ P₃.length := by
    by_cases h12 : P₁.length ≤ P₂.length
    · by_cases h13 : P₁.length ≤ P₃.length
      · exact ⟨t₁, P₁, hS₁, Or.inl rfl, le_rfl, h12, h13⟩
      · exact ⟨t₃, P₃, hS₃, Or.inr (Or.inr rfl), by omega, by omega, le_rfl⟩
    · by_cases h23 : P₂.length ≤ P₃.length
      · exact ⟨t₂, P₂, hS₂, Or.inr (Or.inl rfl), by omega, le_rfl, h23⟩
      · exact ⟨t₃, P₃, hS₃, Or.inr (Or.inr rfl), by omega, by omega, le_rfl⟩
  obtain ⟨t, P, hS, ht, hle1, hle2, hle3⟩ := hpick
  refine ⟨t, P, hS, ht, fun ⟨i, hi⟩ => ?_⟩
  have hsub_len : (P.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hpre_dp : DartPath G.T (P.take (i + 1)) := by
    refine ⟨by intro he; have := congrArg List.length he; rw [hsub_len] at this; simp at this, fun ⟨j, hj⟩ => ?_⟩
    dsimp only; rw [hsub_len] at hj; simp only [List.getElem_take]
    exact hS.1.2 ⟨j, by omega⟩
  have hpre_s : dartPathStart G.T (P.take (i + 1)) hpre_dp.1 = u := by
    unfold dartPathStart; simp only [List.getElem_take]; exact hS.2.1
  have hpre_e : dartPathEnd G.T (P.take (i + 1)) hpre_dp.1 = G.T.vert (P[i + 1]'(by omega)) := by
    unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [hsub_len, Nat.add_sub_cancel, List.getElem_take]
    exact hS.1.2 ⟨i, by omega⟩
  have hne_u : G.T.vert (P[i + 1]'(by omega)) ≠ u := fun heq => by
    have hut : u ≠ t := by rcases ht with rfl | rfl | rfl <;> assumption
    have hnod := (isShortestDartPath_simple hut hS).1
    have h0 : G.T.vert (P[0]'(List.length_pos_of_ne_nil hS.1.1)) = u := hS.2.1
    have hlen : 0 < (P.map G.T.vert).length := by simp; have := List.length_pos_of_ne_nil hS.1.1; omega
    have hlen1 : i + 1 < (P.map G.T.vert).length := by simp; omega
    have h0i : (⟨0, hlen⟩ : Fin (P.map G.T.vert).length) = ⟨i + 1, hlen1⟩ :=
      (List.nodup_iff_injective_getElem.mp hnod) (by simp [h0, heq])
    simp at h0i
  have hne_t : ∀ (tj : V) (Pj : List D), IsShortestDartPath G.T u tj Pj → P.length ≤ Pj.length →
      G.T.vert (P[i + 1]'(by omega)) ≠ tj := fun tj Pj hSj hlej heq => by
    have hle := hSj.2.2.2 (P.take (i + 1)) hpre_dp hpre_s (hpre_e.trans heq)
    rw [hsub_len] at hle; omega
  exact ⟨hne_u, hne_t t₁ P₁ hS₁ hle1, hne_t t₂ P₂ hS₂ hle2, hne_t t₃ P₃ hS₃ hle3⟩

private lemma path5757_alg (r1 r2 : Fin 6) (h2 : r2 ≠ 0) (h2' : r2.val ≤ 4) :
    let te : Fin 6 := -r1; let t2 : Fin 6 := te + 3 - r2
    let a1 := unitVec 0; let ev := unitVec te; let a2 := unitVec t2
    let c1 := eSub a1 (rotEis 1 a1); let c2 := rotEis 1 (eSub a2 (rotEis 5 a2))
    ¬ (eAdd c1 c2 = (0, 0) ∧
       -eCross a1 (rotEis 1 a1) - eCross a2 (rotEis 5 a2) - eCross ev ev +
         eCross (eAdd ev ev) (eSub a2 (rotEis 5 a2)) = -2) := by
  revert r1 r2; decide

private lemma star7557_nonunit_alg (r12 : Fin 6) (a3 : Eis) (hn : 3 ≤ eNormSq a3) :
    let a1 := unitVec 0; let a2 := unitVec (-r12)
    let c1 := eSub a1 (rotEis 1 a1); let c2 := rotEis 1 (eSub a2 (rotEis 1 a2))
    let c3 := rotEis 2 (eSub a3 (rotEis 5 a3))
    ¬ (eAdd (eAdd c1 c2) c3 = (0, 0) ∧
       -eCross a1 (rotEis 1 a1) - eCross a2 (rotEis 1 a2) - eCross a3 (rotEis 5 a3) +
         eCross c1 c2 = -2) := by
  rcases a3 with ⟨x, y⟩
  dsimp only
  have hvals : r12 = 0 ∨ r12 = 1 ∨ r12 = 2 ∨ r12 = 3 ∨ r12 = 4 ∨ r12 = 5 := by fin_cases r12 <;> simp
  rcases hvals with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (-(0 : Fin 6) : Fin 6) = 0 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(1 : Fin 6) : Fin 6) = 5 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(2 : Fin 6) : Fin 6) = 4 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(3 : Fin 6) : Fin 6) = 3 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(4 : Fin 6) : Fin 6) = 2 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(5 : Fin 6) : Fin 6) = 1 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith

private lemma star7557_nonunit_mid_alg (r13 : Fin 6) (a2 : Eis) (hn : 3 ≤ eNormSq a2) :
    let a1 := unitVec 0; let a3 := unitVec (-r13)
    let c1 := eSub a1 (rotEis 1 a1); let c2 := rotEis 1 (eSub a2 (rotEis 5 a2))
    let c3 := rotEis 0 (eSub a3 (rotEis 1 a3))
    ¬ (eAdd (eAdd c1 c2) c3 = (0, 0) ∧
       -eCross a1 (rotEis 1 a1) - eCross a2 (rotEis 5 a2) - eCross a3 (rotEis 1 a3) +
         eCross c1 c2 = -2) := by
  rcases a2 with ⟨x, y⟩
  dsimp only
  have hvals : r13 = 0 ∨ r13 = 1 ∨ r13 = 2 ∨ r13 = 3 ∨ r13 = 4 ∨ r13 = 5 := by fin_cases r13 <;> simp
  rcases hvals with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (-(0 : Fin 6) : Fin 6) = 0 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(1 : Fin 6) : Fin 6) = 5 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(2 : Fin 6) : Fin 6) = 4 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(3 : Fin 6) : Fin 6) = 3 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(4 : Fin 6) : Fin 6) = 2 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith
  · rw [show (-(5 : Fin 6) : Fin 6) = 1 by decide]; rintro ⟨hhol, hsh⟩
    have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
    simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith

private lemma star7557_unit_alg (r12 r13 : Fin 6) (h : r12.val < r13.val ∨ r13 = 0) :
    let a1 := unitVec 0; let a2 := unitVec (-r12); let a3 := unitVec (-r13)
    let c1 := eSub a1 (rotEis 1 a1); let c2 := rotEis 1 (eSub a2 (rotEis 1 a2))
    let c3 := rotEis 2 (eSub a3 (rotEis 5 a3))
    ¬ (eAdd (eAdd c1 c2) c3 = (0, 0) ∧
       -eCross a1 (rotEis 1 a1) - eCross a2 (rotEis 1 a2) - eCross a3 (rotEis 5 a3) +
         eCross c1 c2 = -2) := by
  revert r12 r13; decide

private lemma star7557_unit_mid_alg (r12 r13 : Fin 6) (h : r12.val < r13.val ∨ r13 = 0) :
    let a1 := unitVec 0; let a2 := unitVec (-r12); let a3 := unitVec (-r13)
    let c1 := eSub a1 (rotEis 1 a1); let c2 := rotEis 1 (eSub a2 (rotEis 5 a2))
    let c3 := rotEis 0 (eSub a3 (rotEis 1 a3))
    ¬ (eAdd (eAdd c1 c2) c3 = (0, 0) ∧
       -eCross a1 (rotEis 1 a1) - eCross a2 (rotEis 5 a2) - eCross a3 (rotEis 1 a3) +
         eCross c1 c2 = -2) := by
  revert r12 r13; decide

private lemma tri_v1v2_alg (r1 r2 : Fin 6) (h1 : r1 ≠ 0) (h1' : r1.val ≤ 4) (h2 : r2 = 1 ∨ r2 = 0) :
    let te : Fin 6 := -r1; let t2 : Fin 6 := te + 3 - r2
    let a1 := unitVec 0; let ev := unitVec te; let a2 := unitVec t2
    let c1 := eSub a1 (rotEis 1 a1)
    let ce := rotEis 1 (eSub ev (rotEis 4 ev))
    let c2 := rotEis 1 (eSub a2 (rotEis 5 a2))
    eAdd (eAdd c1 ce) c2 ≠ (0, 0) := by
  revert r1 r2; decide

private lemma tri_star_alg (k1 k2 : Fin 6)
    (hk : (k1 = 5 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 5) ∨ (k1 = 5 ∧ k2 = 5))
    (a3 : Eis) (hn : 3 ≤ eNormSq a3) :
    let a1 := unitVec 0; let a2 := unitVec (-1)
    let c1 := eSub a1 (rotEis k1 a1); let c2 := rotEis k1 (eSub a2 (rotEis k2 a2))
    let c3 := rotEis (k1 + k2) (eSub a3 (rotEis 1 a3))
    ¬ (eAdd (eAdd c1 c2) c3 = (0, 0) ∧
       -eCross a1 (rotEis k1 a1) - eCross a2 (rotEis k2 a2) - eCross a3 (rotEis 1 a3) +
         eCross c1 c2 = -2) := by
  rcases a3 with ⟨x, y⟩
  dsimp only
  rw [show (-(1 : Fin 6) : Fin 6) = 5 by decide]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (rintro ⟨hhol, hsh⟩; have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
             simp [unitVec, rotEis, eAdd, eSub, eCross, eNormSq] at hx hy hsh hn; nlinarith)

private lemma eSub_rot1_eq (a : Eis) : eSub a (rotEis 1 a) = rotEis 5 a := by
  rcases a with ⟨x, y⟩; exact Prod.ext (by simp [eSub, rotEis]) (by simp [eSub, rotEis])

private lemma eSub_rot5_eq (a : Eis) : eSub a (rotEis 5 a) = rotEis 1 a := by
  rcases a with ⟨x, y⟩; exact Prod.ext (by simp [eSub, rotEis]) (by simp [eSub, rotEis]; ring)

/-- **Homotopy exclusion 1 (`path5757`)**: no `(7, 5, 5, 7)` `HomotopyDiskPlane` has a 3-edge path
`v₁(5) — u₁(7) — u₂(5) — v₂(7)`. -/
theorem no_homotopy_7755_path5757 (G : HomotopyDiskPlane D V)
    {u₁ u₂ v₁ v₂ : V}
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 5) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 7)
    (honly : ∀ v : V, G.deg v ≠ 6 → v = u₁ ∨ v = u₂ ∨ v = v₁ ∨ v = v₂)
    (h1 : G.toPlaneTri.adj u₁ v₁) (h2 : G.toPlaneTri.adj u₁ u₂) (h3 : G.toPlaneTri.adj u₂ v₂) :
    False := by
  obtain ⟨d₁, hd1v, hd1h⟩ := h1
  obtain ⟨e, hev, heh⟩ := h2
  obtain ⟨d₂, hd2v, hd2h⟩ := h3
  have hd1_ne_e : d₁ ≠ e := fun h => hu2v1 (heh.symm.trans (h ▸ hd1h))
  have htw_ne_d2 : G.T.twin e ≠ d₂ := fun h => hu1v2 (by
    have ht := congrArg G.T.head h
    have hh : G.T.head (G.T.twin e) = u₁ := by unfold DartTri.head; rw [G.T.twin_invol]; exact hev
    exact hh.symm.trans (ht.trans hd2h))
  obtain ⟨r₁, hr1_pos, hr1_lt, hrot1⟩ := rotVInv_gap_of_ne G.toPlaneTri (hd1v.trans hev.symm) hd1_ne_e
  obtain ⟨r₂, hr2_pos, hr2_lt, hrot2⟩ := rotVInv_gap_of_ne G.toPlaneTri (heh.trans hd2v.symm) htw_ne_d2
  have hP₁ : DartPath G.T [d₁] := ⟨by simp, fun ⟨i, hi⟩ => by simp at hi⟩
  have hP₂ : DartPath G.T [d₂] := ⟨by simp, fun ⟨i, hi⟩ => by simp at hi⟩
  have hres := four_vert_path_contour_eq G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12 honly
    [d₁] [d₂] hP₁ hP₂ hd1v hd1h hd2v hd2h (by simp) (by simp)
    (by simp [hd1v, hu1v1]) (by simp [hd2v, hu2v2])
    (fun ⟨_, hi⟩ => by simp at hi) (fun ⟨_, hi⟩ => by simp at hi)
    (by intro x hx; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hd1v, hd2v] at hx ⊢
        rcases hx with rfl | rfl <;> exact ⟨by tauto, by tauto⟩)
    e hev heh r₁ r₂ hr1_pos (hd1v ▸ hr1_lt) hr2_pos
      (by have htwv : G.T.vert (G.T.twin e) = u₂ := heh; rw [← htwv]; exact hr2_lt) hrot1 hrot2
  simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    pathDirs_zero, hdv1, hdv2, hdu2] at hres
  have hk1 : -(Fin.ofNat 6 5) = (1 : Fin 6) := by decide
  have hk2 : -(Fin.ofNat 6 7) = (5 : Fin 6) := by decide
  have hke : (5 : Fin 6) + 1 = 0 := by decide
  rw [hk1, hk2, hke] at hres
  have hce0 : eSub (unitVec (-Fin.ofNat 6 r₁)) (rotEis 0 (unitVec (-Fin.ofNat 6 r₁))) = (0, 0) := by
    rw [rotEis_zero]; rcases unitVec (-Fin.ofNat 6 r₁) with ⟨x, y⟩; simp [eSub]
  have hrot0 : ∀ k : Fin 6, rotEis k (0, 0) = (0, 0) := fun k => by fin_cases k <;> rfl
  have hadd0 : ∀ z : Eis, eAdd z (0, 0) = z := fun ⟨x, y⟩ => by simp [eAdd]
  rw [hce0, hrot0, hadd0] at hres
  rw [hd1v, hdu1] at hr1_lt; change r₂ < G.deg (G.T.head e) at hr2_lt; rw [heh, hdu2] at hr2_lt
  refine path5757_alg (Fin.ofNat 6 r₁) (Fin.ofNat 6 r₂)
    (by intro h; have := congrArg Fin.val h; simp [Fin.val_ofNat] at this; omega)
    (by simp only [Fin.val_ofNat]; omega) ?_
  rw [rotEis_zero] at hres
  have hp1 : pathDirs G.toPlaneTri [d₁] hP₁ (fun ⟨_, hi⟩ => by simp at hi) 0 0 = 0 :=
    pathDirs_zero _ _ _ _ _
  have hp2 : pathDirs G.toPlaneTri [d₂] hP₂ (fun ⟨_, hi⟩ => by simp at hi)
      (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂) 0 = -Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂ :=
    pathDirs_zero _ _ _ _ _
  rw [hp1, hp2] at hres
  exact hres

/-- **Homotopy exclusion 2 (`star_7_55_7`)**: no `(7, 5, 5, 7)` `HomotopyDiskPlane` has a
`deg 7` vertex adjacent to both `deg 5` vertices. -/
theorem no_homotopy_7755_star_7_55_7 (G : HomotopyDiskPlane D V)
    {O v₁ v₂ v₃ : V}
    (hOv1 : O ≠ v₁) (hOv2 : O ≠ v₂) (hOv3 : O ≠ v₃)
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hdO : G.deg O = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5) (hdv3 : G.deg v₃ = 7)
    (honly : ∀ v : V, G.deg v ≠ 6 → v = O ∨ v = v₁ ∨ v = v₂ ∨ v = v₃)
    (h1 : G.toPlaneTri.adj O v₁) (h2 : G.toPlaneTri.adj O v₂) : False := by
  by_cases h13 : G.toPlaneTri.adj v₁ v₃
  · exact no_homotopy_7755_path5757 G hOv1 hOv2 hOv3 hv12 hv13 hv23 hdO hdv1 hdv2 hdv3 honly h2 h1 h13
  by_cases h23 : G.toPlaneTri.adj v₂ v₃
  · exact no_homotopy_7755_path5757 G hOv2 hOv1 hOv3 hv12.symm hv23 hv13 hdO hdv2 hdv1 hdv3
      (fun v hv => by rcases honly v hv with rfl|rfl|rfl|rfl <;> tauto) h1 h2 h23
  obtain ⟨t, P, hS, ht, hreg_ne⟩ := exists_shortest_to_three G hOv3.symm hv13.symm hv23.symm
  set Q := dartPathRev G.T P
  have hQ_len : Q.length = P.length := dartPathRev_length G.T P
  have hQS : IsShortestDartPath G.T t v₃ Q := dartPathRev_isShortest hS
  have hQ_s : dartPathStart G.T Q hQS.1.1 = t := hQS.2.1
  have hQ_e : dartPathEnd G.T Q hQS.1.1 = v₃ := hQS.2.2.1
  have htv3 : t ≠ v₃ := by rcases ht with rfl | rfl | rfl <;> assumption
  have hQ_nod : (Q.map G.T.vert).Nodup := (isShortestDartPath_simple htv3 hQS).1
  have hq_pos : 0 < Q.length := List.length_pos_of_ne_nil hQS.1.1
  have hQ_ne_set : ∀ i : Fin (Q.length - 1),
      let x := G.T.vert (Q[i.val + 1]'(by omega))
      x ≠ v₃ ∧ x ≠ O ∧ x ≠ v₁ ∧ x ≠ v₂ := fun ⟨i, hi⟩ => by
    have hidx_eq : G.T.vert (Q[i + 1]'(by omega)) = G.T.vert (P[P.length - 1 - i]'(by omega)) := by
      dsimp only [Q]; rw [dartPathRev_getElem G.T P (by rw [dartPathRev_length]; omega)]
      have hjoin := hS.1.2 ⟨P.length - 2 - i, by omega⟩
      dsimp only at hjoin
      have hpeq : P[P.length - 1 - (i + 1)]'(by omega) = P[P.length - 2 - i]'(by omega) := by congr 1; omega
      change G.T.head (P[P.length - 1 - (i + 1)]'(by omega)) = G.T.vert (P[P.length - 1 - i]'(by omega))
      rw [hpeq]; exact hjoin.trans (by congr 2; omega)
    rw [hidx_eq]
    have h := hreg_ne ⟨P.length - 2 - i, by omega⟩
    simpa [show P.length - 2 - i + 1 = P.length - 1 - i by omega] using h
  have hQ_reg : ∀ i : Fin (Q.length - 1), G.deg (G.T.vert (Q[i.val + 1]'(by omega))) = 6 := fun i => by
    by_contra hne; have h := hQ_ne_set i
    rcases honly _ hne with h' | h' | h' | h'
    · exact h.2.1 h'
    · exact h.2.2.1 h'
    · exact h.2.2.2 h'
    · exact h.1 h'
  have hQ_no_end : ∀ d ∈ Q, G.T.vert d ≠ v₃ := fun d hd heq => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    by_cases h0 : k = 0
    · subst h0; rcases ht with rfl | rfl | rfl <;> exact absurd (hQ_s.symm.trans heq) (by tauto)
    · exact (hQ_ne_set ⟨k - 1, by omega⟩).1 (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using heq)
  rcases ht with htO | htv1 | htv2
  · have hQ_s' : dartPathStart G.T Q hQS.1.1 = O := hQ_s.trans htO
    obtain ⟨d₁, hd1v, hd1h⟩ := h1; obtain ⟨d₂, hd2v, hd2h⟩ := h2
    set d₃ := Q[0]'hq_pos
    have hd3v : G.T.vert d₃ = O := hQ_s'
    have hd1_ne2 : d₁ ≠ d₂ := fun h => hv12 (hd1h.symm.trans (h ▸ hd2h))
    have hd1_ne3 : d₁ ≠ d₃ := fun h => by
      by_cases hlen1 : Q.length = 1
      · have := hQ_e; unfold dartPathEnd at this; rw [List.getLast_eq_getElem] at this
        have hq0 : Q[Q.length - 1]'(by omega) = Q[0]'hq_pos := by congr 1; omega
        rw [hq0] at this
        exact hv13 (hd1h.symm.trans (h ▸ this))
      · have hgt1 : 1 < Q.length := by omega
        have hv1_eq : G.T.vert (Q[1]'hgt1) = v₁ := by
          dsimp only [d₃] at h; rw [← hQS.1.2 ⟨0, by omega⟩, ← h, hd1h]
        exact (hQ_ne_set ⟨0, by omega⟩).2.2.1 hv1_eq
    have hd2_ne3 : d₂ ≠ d₃ := fun h => by
      by_cases hlen1 : Q.length = 1
      · have := hQ_e; unfold dartPathEnd at this; rw [List.getLast_eq_getElem] at this
        have hq0 : Q[Q.length - 1]'(by omega) = Q[0]'hq_pos := by congr 1; omega
        rw [hq0] at this
        exact hv23 (hd2h.symm.trans (h ▸ this))
      · have hgt1 : 1 < Q.length := by omega
        have hv2_eq : G.T.vert (Q[1]'hgt1) = v₂ := by
          dsimp only [d₃] at h; rw [← hQS.1.2 ⟨0, by omega⟩, ← h, hd2h]
        exact (hQ_ne_set ⟨0, by omega⟩).2.2.2 hv2_eq
    obtain ⟨r12, hr12_pos, hr12_lt, hrot12⟩ := rotVInv_gap_of_ne G.toPlaneTri (hd1v.trans hd2v.symm) hd1_ne2
    obtain ⟨r13, hr13_pos, hr13_lt, hrot13⟩ := rotVInv_gap_of_ne G.toPlaneTri (hd1v.trans hd3v.symm) hd1_ne3
    have hr12_ne13 : r12 ≠ r13 := fun h => hd2_ne3 (hrot12.symm.trans (h ▸ hrot13))
    have hP₁ : DartPath G.T [d₁] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
    have hP₂ : DartPath G.T [d₂] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
    have hdisj_Q : ∀ w, (w = v₁ ∨ w = v₂) → ∀ x, x = w → x ∉ (Q.map G.T.vert).tail ∧ x ≠ v₃ := by
      intro w hw x hx; subst hx
      refine ⟨fun hm => ?_, by rcases hw with rfl | rfl <;> tauto⟩
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
      have hkt : ((Q.map G.T.vert).tail)[k] = G.T.vert (Q[k + 1]'(by simp at hk; omega)) := by simp
      rw [hkt] at hkeq; have hne := hQ_ne_set ⟨k, by simp at hk; omega⟩
      rcases hw with rfl | rfl <;> first | exact hne.2.2.1 hkeq | exact hne.2.2.2 hkeq
    have hdisj_12 : ∀ x, x ∈ ([d₁].map G.T.vert).tail ∨ x = v₁ → x ∉ ([d₂].map G.T.vert).tail ∧ x ≠ v₂ := by
      intro x hx; simp only [List.map_cons, List.map_nil, List.tail_cons, List.not_mem_nil, false_or] at hx ⊢
      exact ⟨by simp, hx ▸ hv12⟩
    have hQS' : IsShortestDartPath G.T O v₃ Q := htO ▸ hQS
    have hQ_s_disp := shortest_reg_path_eNormSq (G := G.toPlaneTri) hOv3 hQS' hQ_reg
    rcases lt_or_gt_of_ne hr12_ne13 with hlt | hgt
    · have hres := three_star_contour_eq G O v₁ v₂ v₃ hOv1 hOv2 hOv3 hv12 hv13 hv23 honly
        [d₁] [d₂] Q hP₁ hP₂ hQS.1 hd1v hd1h hd2v hd2h hQ_s' hQ_e
        (by simp) (by simp) hQ_nod (by simp [hd1v, hOv1]) (by simp [hd2v, hOv2]) hQ_no_end
        (fun ⟨_, hi⟩ => by simp at hi) (fun ⟨_, hi⟩ => by simp at hi) hQ_reg
        hdisj_12 (fun x hx => hdisj_Q v₁ (Or.inl rfl) x (by simpa using hx))
        (fun x hx => hdisj_Q v₂ (Or.inr rfl) x (by simpa using hx))
        r12 r13 hr12_pos hlt (hd1v ▸ hr13_lt) hrot12 hrot13
      simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        pathDirs_zero, hdv1, hdv2, hdv3] at hres
      rw [show -Fin.ofNat 6 5 = (1 : Fin 6) by decide, show -Fin.ofNat 6 7 = (5 : Fin 6) by decide,
          show (1 : Fin 6) + 1 = 2 by decide] at hres
      rw [hd1v, hdO] at hr12_lt hr13_lt
      by_cases hlen1 : Q.length = 1
      · have ha3_eq : ∑ i : Fin Q.length, unitVec (pathDirs G.toPlaneTri Q hQS.1 hQ_reg (-Fin.ofNat 6 r13) i) =
            unitVec (-Fin.ofNat 6 r13) := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [pathDirs_zero]
          · intro ⟨j, hj⟩ _ hne; exact absurd (Fin.ext (by omega)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ha3_eq] at hres
        exact star7557_unit_alg (Fin.ofNat 6 r12) (Fin.ofNat 6 r13)
          (by by_cases h6 : r13 = 6
              · right; subst h6; decide
              · left; simp only [Fin.val_ofNat]; omega) hres
      · have hn3 := (hQ_s_disp (-Fin.ofNat 6 r13)).2.2.1 (by omega)
        exact star7557_nonunit_alg (Fin.ofNat 6 r12) _ hn3 hres
    · have hres := three_star_contour_eq G O v₁ v₃ v₂ hOv1 hOv3 hOv2 hv13 hv12 hv23.symm
        (fun v hv => by rcases honly v hv with h'|h'|h'|h' <;> tauto)
        [d₁] Q [d₂] hP₁ hQS.1 hP₂ hd1v hd1h hQ_s' hQ_e hd2v hd2h
        (by simp) hQ_nod (by simp) (by simp [hd1v, hOv1]) hQ_no_end (by simp [hd2v, hOv2])
        (fun ⟨_, hi⟩ => by simp at hi) hQ_reg (fun ⟨_, hi⟩ => by simp at hi)
        (fun x hx => hdisj_Q v₁ (Or.inl rfl) x (by simpa using hx))
        hdisj_12
        (fun x hx => by
          refine ⟨by simp, ?_⟩
          have hx' : x ∈ (Q.map G.T.vert).tail ∨ x = v₃ := by simpa only [List.map_cons, List.map_nil, List.tail_cons, List.not_mem_nil] using hx
          rcases hx' with hxt | rfl
          · intro heq; subst heq
            obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hxt
            have hkt : ((Q.map G.T.vert).tail)[k] = G.T.vert (Q[k + 1]'(by simp at hk; omega)) := by simp
            rw [hkt] at hkeq; exact (hQ_ne_set ⟨k, by simp at hk; omega⟩).2.2.2 hkeq
          · exact hv23.symm)
        r13 r12 hr13_pos hgt (hd1v ▸ hr12_lt) hrot13 hrot12
      simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        pathDirs_zero, hdv1, hdv2, hdv3] at hres
      rw [show -Fin.ofNat 6 5 = (1 : Fin 6) by decide, show -Fin.ofNat 6 7 = (5 : Fin 6) by decide,
          show (1 : Fin 6) + 5 = 0 by decide] at hres
      rw [hd1v, hdO] at hr12_lt hr13_lt
      by_cases hlen1 : Q.length = 1
      · have ha2_eq : ∑ i : Fin Q.length, unitVec (pathDirs G.toPlaneTri Q hQS.1 hQ_reg (-Fin.ofNat 6 r13) i) =
            unitVec (-Fin.ofNat 6 r13) := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [pathDirs_zero]
          · intro ⟨j, hj⟩ _ hne; exact absurd (Fin.ext (by omega)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ha2_eq] at hres
        exact star7557_unit_mid_alg (Fin.ofNat 6 r13) (Fin.ofNat 6 r12)
          (by by_cases h6 : r12 = 6
              · right; subst h6; decide
              · left; simp only [Fin.val_ofNat]; omega) hres
      · have hn3 := (hQ_s_disp (-Fin.ofNat 6 r13)).2.2.1 (by omega)
        exact star7557_nonunit_mid_alg (Fin.ofNat 6 r12) _ hn3 hres
  · have hQ_s' : dartPathStart G.T Q hQS.1.1 = v₁ := hQ_s.trans htv1
    have hQS1 : IsShortestDartPath G.T v₁ v₃ Q := htv1 ▸ hQS
    have hkill_vi : ∀ (va vb : V), va ≠ vb → va ≠ O → vb ≠ O → va ≠ v₃ → vb ≠ v₃ →
        G.deg va = 5 → G.deg vb = 5 →
        (∀ v : V, G.deg v ≠ 6 → v = O ∨ v = va ∨ v = vb ∨ v = v₃) →
        G.toPlaneTri.adj O va → G.toPlaneTri.adj O vb →
        ¬ G.toPlaneTri.adj va v₃ → IsShortestDartPath G.T va v₃ Q → dartPathStart G.T Q hQS.1.1 = va →
        (∀ x, x = va ∨ x = vb → x ∉ (Q.map G.T.vert).tail) →
        (∀ i : Fin (Q.length - 1), G.T.vert (Q[i.val + 1]'(by omega)) ≠ O) → False := by
      intro va vb hvab hOa hOb hva hvb hda hdb honly_ab hoa hob hnoa hQSva hQs hno_tail hnoO
      obtain ⟨d₁, hd1v, hd1h⟩ := hob; obtain ⟨e, hev, heh⟩ := hoa
      have hge2 : 2 ≤ Q.length := by
        by_contra hlt2; have h1' : Q.length = 1 := by omega
        have heq_end := hQ_e; unfold dartPathEnd at heq_end; rw [List.getLast_eq_getElem] at heq_end
        have hq0 : Q[Q.length - 1]'(by omega) = Q[0]'hq_pos := by congr 1; omega
        rw [hq0] at heq_end
        exact hnoa ⟨Q[0]'hq_pos, hQs, heq_end⟩
      have hd1_ne_e : d₁ ≠ e := fun h => hvab (heh.symm.trans (h ▸ hd1h))
      have htw_ne_q : G.T.twin e ≠ Q[0]'hq_pos := fun h => by
        have : G.T.vert (Q[1]'(by omega)) = O := by
          rw [← hQS.1.2 ⟨0, by omega⟩, ← h]; unfold DartTri.head; rw [G.T.twin_invol]; exact hev
        exact hnoO ⟨0, by omega⟩ this
      obtain ⟨r₁, hr1_pos, hr1_lt, hrot1⟩ := rotVInv_gap_of_ne G.toPlaneTri (hd1v.trans hev.symm) hd1_ne_e
      obtain ⟨r₂, hr2_pos, hr2_lt, hrot2⟩ := rotVInv_gap_of_ne G.toPlaneTri (heh.trans hQs.symm) htw_ne_q
      have hP₁ : DartPath G.T [d₁] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
      have hres := four_vert_path_contour_eq G O va vb v₃ hOa.symm hOb.symm hOv3 hvab hva hvb honly_ab
        [d₁] Q hP₁ hQS.1 hd1v hd1h hQs hQ_e (by simp) hQ_nod
        (by simp [hd1v, hOb.symm]) hQ_no_end (fun ⟨_, hi⟩ => by simp at hi) hQ_reg
        (fun x hx => by
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hd1v] at hx
          refine ⟨fun hm => ?_, by rcases hx with rfl | rfl <;> tauto⟩
          obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
          simp only [List.getElem_map] at hkeq
          by_cases h0 : k = 0
          · subst h0; rcases hx with hxO | hxvb
            · exact hOa (hQs.symm.trans (hkeq.trans hxO))
            · exact hvab (hQs.symm.trans (hkeq.trans hxvb))
          · have hne := hnoO ⟨k - 1, by simp at hk; omega⟩
            have hqeq : Q[k]'(by simp at hk; exact hk) = Q[k - 1 + 1]'(by simp at hk; omega) := by congr 1; omega
            rw [hqeq] at hkeq
            rcases hx with hxO | hxvb
            · exact hne (hkeq.trans hxO)
            · exact hno_tail vb (Or.inr rfl) (List.mem_of_getElem (i := k - 1) (by
                show ((Q.map G.T.vert).tail)[k - 1]'(by simp at hk ⊢; omega) = vb
                simp [hkeq.trans hxvb])))
        e hev heh r₁ r₂ hr1_pos (hd1v ▸ hr1_lt) hr2_pos
        (by have htwv : G.T.vert (G.T.twin e) = va := heh; rw [← htwv]; exact hr2_lt) hrot1 hrot2
      simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        pathDirs_zero, hdb, hdv3, hda] at hres
      rw [show -Fin.ofNat 6 5 = (1 : Fin 6) by decide, show -Fin.ofNat 6 7 = (5 : Fin 6) by decide,
          show (5 : Fin 6) + 1 = 0 by decide] at hres
      have hhol := hres.1
      have hce0 : eSub (unitVec (-Fin.ofNat 6 r₁)) (rotEis 0 (unitVec (-Fin.ofNat 6 r₁))) = (0, 0) := by
        rw [rotEis_zero]; rcases unitVec (-Fin.ofNat 6 r₁) with ⟨x, y⟩; simp [eSub]
      have hrot0 : ∀ k : Fin 6, rotEis k (0, 0) = (0, 0) := fun k => by fin_cases k <;> rfl
      have hadd0 : ∀ z : Eis, eAdd z (0, 0) = z := fun ⟨x, y⟩ => by simp [eAdd]
      rw [hce0, hrot0, hadd0] at hhol
      set a2 := ∑ i : Fin Q.length, unitVec (pathDirs G.toPlaneTri Q hQS.1 hQ_reg (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂) i)
      have hnorm_eq : eNormSq a2 = 1 := by
        have hp1 : pathDirs G.toPlaneTri [d₁] hP₁ (fun ⟨_, hi⟩ => by simp at hi) 0 0 = 0 :=
          pathDirs_zero _ _ _ _ _
        rw [hp1] at hhol
        have h1_eq : eSub (unitVec 0) (rotEis 1 (unitVec 0)) = rotEis 5 (unitVec 0) := eSub_rot1_eq _
        have h2_eq : rotEis 1 (eSub a2 (rotEis 5 a2)) = rotEis 2 a2 := by
          rw [eSub_rot5_eq]; rcases a2 with ⟨x, y⟩; exact Prod.ext (by simp [rotEis]; ring) (by simp [rotEis])
        rw [h1_eq, h2_eq] at hhol
        have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
        rcases a2 with ⟨x, y⟩; simp [eAdd, rotEis, unitVec] at hx hy; unfold eNormSq; nlinarith
      have hge3 : 3 ≤ eNormSq a2 := (shortest_reg_path_eNormSq (G := G.toPlaneTri) hva hQSva hQ_reg
        (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂)).2.2.1 hge2
      omega
    exact hkill_vi v₁ v₂ hv12 hOv1.symm hOv2.symm hv13 hv23 hdv1 hdv2 honly h1 h2 h13 hQS1 hQ_s'
      (fun x hx hm => by
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
        have hkt : ((Q.map G.T.vert).tail)[k] = G.T.vert (Q[k + 1]'(by simp at hk; omega)) := by simp
        rw [hkt] at hkeq; have hne := hQ_ne_set ⟨k, by simp at hk; omega⟩
        rcases hx with rfl | rfl; exact hne.2.2.1 hkeq; exact hne.2.2.2 hkeq)
      (fun i => (hQ_ne_set i).2.1)
  · have hQ_s' : dartPathStart G.T Q hQS.1.1 = v₂ := hQ_s.trans htv2
    have hQS2 : IsShortestDartPath G.T v₂ v₃ Q := htv2 ▸ hQS
    obtain ⟨d₁, hd1v, hd1h⟩ := h1; obtain ⟨e, hev, heh⟩ := h2
    have hge2 : 2 ≤ Q.length := by
      by_contra hlt2; have h1' : Q.length = 1 := by omega
      have heq_end := hQ_e; unfold dartPathEnd at heq_end; rw [List.getLast_eq_getElem] at heq_end
      have hq0 : Q[Q.length - 1]'(by omega) = Q[0]'hq_pos := by congr 1; omega
      rw [hq0] at heq_end
      exact h23 ⟨Q[0]'hq_pos, hQ_s', heq_end⟩
    have hd1_ne_e : d₁ ≠ e := fun h => hv12 (hd1h.symm.trans (h ▸ heh))
    have htw_ne_q : G.T.twin e ≠ Q[0]'hq_pos := fun h => by
      have : G.T.vert (Q[1]'(by omega)) = O := by
        rw [← hQS.1.2 ⟨0, by omega⟩, ← h]; unfold DartTri.head; rw [G.T.twin_invol]; exact hev
      exact (hQ_ne_set ⟨0, by omega⟩).2.1 this
    obtain ⟨r₁, hr1_pos, hr1_lt, hrot1⟩ := rotVInv_gap_of_ne G.toPlaneTri (hd1v.trans hev.symm) hd1_ne_e
    obtain ⟨r₂, hr2_pos, hr2_lt, hrot2⟩ := rotVInv_gap_of_ne G.toPlaneTri (heh.trans hQ_s'.symm) htw_ne_q
    have hP₁ : DartPath G.T [d₁] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
    have hres := four_vert_path_contour_eq G O v₂ v₁ v₃ hOv2 hOv1 hOv3 hv12.symm hv23 hv13
      (fun v hv => by rcases honly v hv with h'|h'|h'|h'; exact Or.inl h'; exact Or.inr (Or.inr (Or.inl h')); exact Or.inr (Or.inl h'); exact Or.inr (Or.inr (Or.inr h')))
      [d₁] Q hP₁ hQS.1 hd1v hd1h hQ_s' hQ_e (by simp) hQ_nod
      (by simp [hd1v, hOv1]) hQ_no_end (fun ⟨_, hi⟩ => by simp at hi) hQ_reg
      (fun x hx => by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hd1v] at hx
        refine ⟨fun hm => ?_, by rcases hx with rfl | rfl <;> tauto⟩
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
        simp only [List.getElem_map] at hkeq
        by_cases h0 : k = 0
        · subst h0; rcases hx with hxO | hxv1
          · exact hOv2 (hQ_s'.symm.trans (hkeq.trans hxO)).symm
          · exact hv12 (hxv1.symm.trans (hkeq.symm.trans hQ_s'))
        · have hne := hQ_ne_set ⟨k - 1, by simp at hk; omega⟩
          have hqeq : Q[k]'(by simp at hk; exact hk) = Q[k - 1 + 1]'(by simp at hk; omega) := by congr 1; omega
          rw [hqeq] at hkeq
          rcases hx with hxO | hxv1; exact hne.2.1 (hkeq.trans hxO); exact hne.2.2.1 (hkeq.trans hxv1))
      e hev heh r₁ r₂ hr1_pos (hd1v ▸ hr1_lt) hr2_pos
      (by have htwv : G.T.vert (G.T.twin e) = v₂ := heh; rw [← htwv]; exact hr2_lt) hrot1 hrot2
    simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      pathDirs_zero, hdv1, hdv3, hdv2] at hres
    rw [show -Fin.ofNat 6 5 = (1 : Fin 6) by decide, show -Fin.ofNat 6 7 = (5 : Fin 6) by decide,
        show (5 : Fin 6) + 1 = 0 by decide] at hres
    have hhol := hres.1
    have hce0 : eSub (unitVec (-Fin.ofNat 6 r₁)) (rotEis 0 (unitVec (-Fin.ofNat 6 r₁))) = (0, 0) := by
      rw [rotEis_zero]; rcases unitVec (-Fin.ofNat 6 r₁) with ⟨x, y⟩; simp [eSub]
    have hrot0 : ∀ k : Fin 6, rotEis k (0, 0) = (0, 0) := fun k => by fin_cases k <;> rfl
    have hadd0 : ∀ z : Eis, eAdd z (0, 0) = z := fun ⟨x, y⟩ => by simp [eAdd]
    rw [hce0, hrot0, hadd0] at hhol
    set a2 := ∑ i : Fin Q.length, unitVec (pathDirs G.toPlaneTri Q hQS.1 hQ_reg (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂) i)
    have hnorm_eq : eNormSq a2 = 1 := by
      have hp1 : pathDirs G.toPlaneTri [d₁] hP₁ (fun ⟨_, hi⟩ => by simp at hi) 0 0 = 0 :=
        pathDirs_zero _ _ _ _ _
      rw [hp1] at hhol
      have h1_eq : eSub (unitVec 0) (rotEis 1 (unitVec 0)) = rotEis 5 (unitVec 0) := eSub_rot1_eq _
      have h2_eq : rotEis 1 (eSub a2 (rotEis 5 a2)) = rotEis 2 a2 := by
        rw [eSub_rot5_eq]; rcases a2 with ⟨x, y⟩; exact Prod.ext (by simp [rotEis]; ring) (by simp [rotEis])
      rw [h1_eq, h2_eq] at hhol
      have hx := congrArg Prod.fst hhol; have hy := congrArg Prod.snd hhol
      rcases a2 with ⟨x, y⟩; simp [eAdd, rotEis, unitVec] at hx hy; unfold eNormSq; nlinarith
    have hge3 : 3 ≤ eNormSq a2 := (shortest_reg_path_eNormSq (G := G.toPlaneTri) hv23 hQS2 hQ_reg
      (-Fin.ofNat 6 r₁ + 3 - Fin.ofNat 6 r₂)).2.2.1 hge2
    omega

/-- **Homotopy exclusion 3 (`tri_7755`)**: no `(7, 7, 5, 5)` `HomotopyDiskPlane` contains a
facial triangle `(u₁, u₂, v₁)` of degrees `(7, 7, 5)`. -/
theorem no_homotopy_7755_tri (G : HomotopyDiskPlane D V)
    {u₁ u₂ v₁ v₂ : V}
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ v : V, G.deg v ≠ 6 → v = u₁ ∨ v = u₂ ∨ v = v₁ ∨ v = v₂)
    (hbf : G.toPlaneTri.boundsFace u₁ u₂ v₁) : False := by
  have h1v1 : G.toPlaneTri.adj u₁ v₁ := by
    rcases hbf with ⟨d, h1, _, h3⟩ | ⟨d, _, h2, h3⟩
    · exact h1 ▸ h3 ▸ G.toPlaneTri.adj_vert_oppLeft d
    · exact h2 ▸ h3 ▸ G.toPlaneTri.adj_head_oppLeft d
  have h2v1 : G.toPlaneTri.adj u₂ v₁ := by
    rcases hbf with ⟨d, _, h2, h3⟩ | ⟨d, h1, _, h3⟩
    · exact h2 ▸ h3 ▸ G.toPlaneTri.adj_head_oppLeft d
    · exact h1 ▸ h3 ▸ G.toPlaneTri.adj_vert_oppLeft d
  by_cases h1v2 : G.toPlaneTri.adj u₁ v₂
  · exact no_homotopy_7755_star_7_55_7 G hu1v1 hu1v2 hu12 hv12 hu2v1.symm hu2v2.symm
      hdu1 hdv1 hdv2 hdu2 (fun v hv => by rcases honly v hv with rfl|rfl|rfl|rfl <;> tauto) h1v1 h1v2
  by_cases h2v2 : G.toPlaneTri.adj u₂ v₂
  · exact no_homotopy_7755_star_7_55_7 G hu2v1 hu2v2 hu12.symm hv12 hu1v1.symm hu1v2.symm
      hdu2 hdv1 hdv2 hdu1 (fun v hv => by rcases honly v hv with rfl|rfl|rfl|rfl <;> tauto) h2v1 h2v2
  have hface_rot : ∀ {O x y : V}, G.toPlaneTri.isFace O x y →
      ∃ dx dy : D, G.T.vert dx = O ∧ G.T.head dx = x ∧ G.T.vert dy = O ∧ G.T.head dy = y ∧
        G.T.rotVInv dy = dx := by
    rintro O x y ⟨d, h1, h2, h3⟩
    refine ⟨d, G.T.twin (G.T.prevF d), h1, h2, ?_, ?_, ?_⟩
    · change G.T.head (G.T.prevF d) = O; unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]; exact h1
    · unfold DartTri.head; rw [G.T.twin_invol]; exact h3
    · unfold DartTri.rotVInv; rw [G.T.twin_invol, G.T.nextF_prevF]
  by_cases hv1v2 : G.toPlaneTri.adj v₁ v₂
  · obtain ⟨d₁, hd1v, hd1h⟩ := hv1v2
    have hkill_path : ∀ {w₁ w₂ : V}, w₁ ≠ w₂ → w₁ ≠ v₁ → w₁ ≠ v₂ → w₂ ≠ v₁ → w₂ ≠ v₂ →
        G.deg w₁ = 7 → G.deg w₂ = 7 →
        (∀ v : V, G.deg v ≠ 6 → v = v₁ ∨ v = w₁ ∨ v = v₂ ∨ v = w₂) →
        G.toPlaneTri.isFace v₁ w₁ w₂ → False := by
      rintro w₁ w₂ h12' hw1v1 hw1v2 hw2v1 hw2v2 hdw1 hdw2 honly_p ⟨e, hev, heh, heopp⟩
      let dw2 := G.T.nextF e
      have hdw2v : G.T.vert dw2 = w₁ := (G.T.vert_nextF e).trans heh
      have hdw2h : G.T.head dw2 = w₂ := by unfold DartTri.head; rw [← G.T.vert_nextF]; exact heopp
      have hrot2 : G.T.rotVInv^[1] (G.T.twin e) = dw2 := by simp [DartTri.rotVInv, G.T.twin_invol, dw2]
      obtain ⟨r₁, hr1p, hr1l, hrot1⟩ := rotVInv_gap_of_ne G.toPlaneTri (hd1v.trans hev.symm)
        (fun h => hw1v2 (heh.symm.trans (h ▸ hd1h)))
      have hP₁ : DartPath G.T [d₁] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
      have hP₂ : DartPath G.T [dw2] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
      have hres := four_vert_path_contour_eq G v₁ w₁ v₂ w₂ hw1v1.symm hv12 hw2v1.symm hw1v2 h12' hw2v2.symm
        honly_p [d₁] [dw2] hP₁ hP₂ hd1v hd1h hdw2v hdw2h (by simp) (by simp)
        (by simp [hd1v, hv12]) (by simp [hdw2v, h12'])
        (fun ⟨_, hi⟩ => by simp at hi) (fun ⟨_, hi⟩ => by simp at hi)
        (by intro x hx; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hd1v, hdw2v] at hx ⊢
            rcases hx with rfl | rfl <;> exact ⟨by tauto, by tauto⟩)
        e hev heh r₁ 1 hr1p (hd1v ▸ hr1l) (by omega)
        (by rw [hdw1]; omega) hrot1 hrot2
      have hhol := hres.1
      simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        pathDirs_zero, hdv2, hdw2, hdw1] at hhol
      rw [show -Fin.ofNat 6 5 = (1 : Fin 6) by decide, show -Fin.ofNat 6 7 = (5 : Fin 6) by decide,
          show (5 : Fin 6) + 5 = 4 by decide] at hhol
      rw [hd1v, hdv1] at hr1l
      exact tri_v1v2_alg (Fin.ofNat 6 r₁) 1
        (by intro h; have := congrArg Fin.val h; simp [Fin.val_ofNat] at this; omega)
        (by simp only [Fin.val_ofNat]; omega) (Or.inl rfl) hhol
    rcases hbf with hf | hf
    · exact hkill_path hu12 hu1v1 hu1v2 hu2v1 hu2v2 hdu1 hdu2
        (fun v hv => by rcases honly v hv with rfl|rfl|rfl|rfl <;> tauto) (G.toPlaneTri.isFace_cyc (G.toPlaneTri.isFace_cyc hf))
    · exact hkill_path hu12.symm hu2v1 hu2v2 hu1v1 hu1v2 hdu2 hdu1
        (fun v hv => by rcases honly v hv with rfl|rfl|rfl|rfl <;> tauto) (G.toPlaneTri.isFace_cyc (G.toPlaneTri.isFace_cyc hf))
  · obtain ⟨t, P, hS, ht, hreg_ne⟩ := exists_shortest_to_three G hu1v2.symm hu2v2.symm hv12.symm
    have hge2 : 2 ≤ P.length := by
      by_contra hlt2; have h1' : P.length = 1 := by have := List.length_pos_of_ne_nil hS.1.1; omega
      have heq_end := hS.2.2.1; unfold dartPathEnd at heq_end; rw [List.getLast_eq_getElem] at heq_end
      have hp0 : P[P.length - 1]'(by omega) = P[0]'(by omega) := by congr 1; omega
      rw [hp0] at heq_end
      have hadj : G.toPlaneTri.adj v₂ t := ⟨P[0]'(by omega), hS.2.1, heq_end⟩
      rcases ht with rfl | rfl | rfl
      · exact h1v2 (G.toPlaneTri.adj_symm hadj)
      · exact h2v2 (G.toPlaneTri.adj_symm hadj)
      · exact hv1v2 (G.toPlaneTri.adj_symm hadj)
    set Q := dartPathRev G.T P
    have hQ_len : Q.length = P.length := dartPathRev_length G.T P
    have hQS : IsShortestDartPath G.T t v₂ Q := dartPathRev_isShortest hS
    have hQ_s : dartPathStart G.T Q hQS.1.1 = t := hQS.2.1
    have hQ_e : dartPathEnd G.T Q hQS.1.1 = v₂ := hQS.2.2.1
    have htv2 : t ≠ v₂ := by rcases ht with rfl | rfl | rfl <;> assumption
    have hQ_nod : (Q.map G.T.vert).Nodup := (isShortestDartPath_simple htv2 hQS).1
    have hQ_ne_set : ∀ i : Fin (Q.length - 1),
        let x := G.T.vert (Q[i.val + 1]'(by omega))
        x ≠ v₂ ∧ x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ v₁ := fun ⟨i, hi⟩ => by
      have hidx_eq : G.T.vert (Q[i + 1]'(by omega)) = G.T.vert (P[P.length - 1 - i]'(by omega)) := by
        dsimp only [Q]; rw [dartPathRev_getElem G.T P (by rw [dartPathRev_length]; omega)]
        have hjoin := hS.1.2 ⟨P.length - 2 - i, by omega⟩
        dsimp only at hjoin
        have hpeq : P[P.length - 1 - (i + 1)]'(by omega) = P[P.length - 2 - i]'(by omega) := by congr 1; omega
        change G.T.head (P[P.length - 1 - (i + 1)]'(by omega)) = G.T.vert (P[P.length - 1 - i]'(by omega))
        rw [hpeq]; exact hjoin.trans (by congr 2; omega)
      rw [hidx_eq]
      have h := hreg_ne ⟨P.length - 2 - i, by omega⟩
      simpa [show P.length - 2 - i + 1 = P.length - 1 - i by omega] using h
    have hQ_reg : ∀ i : Fin (Q.length - 1), G.deg (G.T.vert (Q[i.val + 1]'(by omega))) = 6 := fun i => by
      by_contra hne; have h := hQ_ne_set i
      rcases honly _ hne with h' | h' | h' | h'
      · exact h.2.1 h'
      · exact h.2.2.1 h'
      · exact h.2.2.2 h'
      · exact h.1 h'
    have hQ_no_end : ∀ d ∈ Q, G.T.vert d ≠ v₂ := fun d hd heq => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
      by_cases h0 : k = 0
      · subst h0; rcases ht with rfl | rfl | rfl <;> exact absurd (hQ_s.symm.trans heq) (by tauto)
      · exact (hQ_ne_set ⟨k - 1, by omega⟩).1 (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using heq)
    have hkill_star : ∀ {O a b : V}, G.toPlaneTri.isFace O a b →
        O = t →
        O ≠ a → O ≠ b → O ≠ v₂ → a ≠ b → a ≠ v₂ → b ≠ v₂ →
        (∀ v : V, G.deg v ≠ 6 → v = O ∨ v = a ∨ v = b ∨ v = v₂) →
        ((-Fin.ofNat 6 (G.deg a) = 5 ∧ -Fin.ofNat 6 (G.deg b) = 1) ∨
         (-Fin.ofNat 6 (G.deg a) = 1 ∧ -Fin.ofNat 6 (G.deg b) = 5) ∨
         (-Fin.ofNat 6 (G.deg a) = 5 ∧ -Fin.ofNat 6 (G.deg b) = 5)) →
        (∀ i : Fin (Q.length - 1), G.T.vert (Q[i.val + 1]'(by omega)) ≠ a ∧ G.T.vert (Q[i.val + 1]'(by omega)) ≠ b) →
        False := by
      intro O a b hf hOt hOa hOb hOv2' hab hav2' hbv2' honly_s hk_pair hne_Q
      subst hOt
      obtain ⟨da, db, hav, hah, hbv, hbh, hrot_ba⟩ := hface_rot hf
      have hd_ne_q : db ≠ Q[0]'(by omega) := fun h => by
        have hv_eq : G.T.vert (Q[1]'(by omega)) = b := by rw [← hQS.1.2 ⟨0, by omega⟩, ← h]; exact hbh
        exact (hne_Q ⟨0, by omega⟩).2 hv_eq
      obtain ⟨r13, hr13p, hr13l, hrot13⟩ := rotVInv_gap_of_ne G.toPlaneTri (hbv.trans hQ_s.symm) hd_ne_q
      have hr13_gt1 : 1 < r13 := by
        by_contra hle1; have hr1 : r13 = 1 := by omega
        have hrot1' : G.T.rotVInv db = Q[0]'(by omega) := by
          have := hrot13; rw [hr1] at this; simpa only [Function.iterate_one] using this
        have hda_eq : da = Q[0]'(by omega) := hrot_ba.symm.trans hrot1'
        have hv_eq : G.T.vert (Q[1]'(by omega)) = a := by rw [← hQS.1.2 ⟨0, by omega⟩, ← hda_eq]; exact hah
        exact (hne_Q ⟨0, by omega⟩).1 hv_eq
      have hdisj_Q : ∀ w, (w = b ∨ w = a) → ∀ x, x = w → x ∉ (Q.map G.T.vert).tail ∧ x ≠ v₂ := by
        intro w hw x hx; subst hx
        refine ⟨fun hm => ?_, by rcases hw with rfl | rfl <;> tauto⟩
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
        have hkt : ((Q.map G.T.vert).tail)[k] = G.T.vert (Q[k + 1]'(by simp at hk; omega)) := by simp
        rw [hkt] at hkeq; have hne := hne_Q ⟨k, by simp at hk; omega⟩
        rcases hw with rfl | rfl; exact hne.2 hkeq; exact hne.1 hkeq
      have hP1 : DartPath G.T [db] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
      have hP2 : DartPath G.T [da] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
      have hres := three_star_contour_eq G O b a v₂ hOb hOa hOv2' hab.symm hbv2' hav2'
        (fun v hv => by rcases honly_s v hv with h'|h'|h'|h' <;> tauto)
        [db] [da] Q hP1 hP2 hQS.1 hbv hbh hav hah hQ_s hQ_e
        (by simp) (by simp) hQ_nod (by simp [hbv, hOb]) (by simp [hav, hOa]) hQ_no_end
        (fun ⟨_, hi⟩ => by simp at hi) (fun ⟨_, hi⟩ => by simp at hi) hQ_reg
        (fun x hx => by simp only [List.map_cons, List.map_nil, List.tail_cons, List.not_mem_nil, false_or] at hx ⊢; exact ⟨by simp, hx ▸ hab.symm⟩)
        (fun x hx => hdisj_Q b (Or.inl rfl) x (by simpa using hx))
        (fun x hx => hdisj_Q a (Or.inr rfl) x (by simpa using hx))
        1 r13 (by omega) hr13_gt1 (hbv ▸ hr13l) hrot_ba hrot13
      simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        pathDirs_zero, hdv2] at hres
      have hn3 := (shortest_reg_path_eNormSq (G := G.toPlaneTri) hOv2' hQS hQ_reg (-Fin.ofNat 6 r13)).2.2.1 (by omega)
      rw [show -Fin.ofNat 6 5 = (1 : Fin 6) by decide] at hres
      have hk_swap : (-Fin.ofNat 6 (G.deg b) = 5 ∧ -Fin.ofNat 6 (G.deg a) = 1) ∨
          (-Fin.ofNat 6 (G.deg b) = 1 ∧ -Fin.ofNat 6 (G.deg a) = 5) ∨
          (-Fin.ofNat 6 (G.deg b) = 5 ∧ -Fin.ofNat 6 (G.deg a) = 5) := by
        rcases hk_pair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inr (Or.inl ⟨h2', h1'⟩)
        · exact Or.inl ⟨h2', h1'⟩
        · exact Or.inr (Or.inr ⟨h2', h1'⟩)
      exact tri_star_alg _ _ hk_swap _ hn3 hres
    rcases ht with htu1 | htu2 | htv1
    · subst htu1
      rcases hbf with hf | hf
      · exact hkill_star hf rfl hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
          honly (Or.inl ⟨by rw [hdu2]; decide, by rw [hdv1]; decide⟩)
          (fun i => ⟨(hQ_ne_set i).2.2.1, (hQ_ne_set i).2.2.2⟩)
      · exact hkill_star (G.toPlaneTri.isFace_cyc hf) rfl hu1v1 hu12 hu1v2 hu2v1.symm hv12 hu2v2
          (fun v hv => by rcases honly v hv with h'|h'|h'|h'; exact Or.inl h'; exact Or.inr (Or.inr (Or.inl h')); exact Or.inr (Or.inl h'); exact Or.inr (Or.inr (Or.inr h')))
          (Or.inr (Or.inl ⟨by rw [hdv1]; decide, by rw [hdu2]; decide⟩))
          (fun i => ⟨(hQ_ne_set i).2.2.2, (hQ_ne_set i).2.2.1⟩)
    · subst htu2
      rcases hbf with hf | hf
      · exact hkill_star (G.toPlaneTri.isFace_cyc hf) rfl hu2v1 hu12.symm hu2v2 hu1v1.symm hv12 hu1v2
          (fun v hv => by rcases honly v hv with h'|h'|h'|h'; exact Or.inr (Or.inr (Or.inl h')); exact Or.inl h'; exact Or.inr (Or.inl h'); exact Or.inr (Or.inr (Or.inr h')))
          (Or.inr (Or.inl ⟨by rw [hdv1]; decide, by rw [hdu1]; decide⟩))
          (fun i => ⟨(hQ_ne_set i).2.2.2, (hQ_ne_set i).2.1⟩)
      · exact hkill_star hf rfl hu12.symm hu2v1 hu2v2 hu1v1 hu1v2 hv12
          (fun v hv => by rcases honly v hv with h'|h'|h'|h'; exact Or.inr (Or.inl h'); exact Or.inl h'; exact Or.inr (Or.inr (Or.inl h')); exact Or.inr (Or.inr (Or.inr h')))
          (Or.inl ⟨by rw [hdu1]; decide, by rw [hdv1]; decide⟩)
          (fun i => ⟨(hQ_ne_set i).2.1, (hQ_ne_set i).2.2.2⟩)
    · subst htv1
      rcases hbf with hf | hf
      · exact hkill_star (G.toPlaneTri.isFace_cyc (G.toPlaneTri.isFace_cyc hf)) rfl hu1v1.symm hu2v1.symm hv12 hu12 hu1v2 hu2v2
          (fun v hv => by rcases honly v hv with h'|h'|h'|h'; exact Or.inr (Or.inl h'); exact Or.inr (Or.inr (Or.inl h')); exact Or.inl h'; exact Or.inr (Or.inr (Or.inr h')))
          (Or.inr (Or.inr ⟨by rw [hdu1]; decide, by rw [hdu2]; decide⟩))
          (fun i => ⟨(hQ_ne_set i).2.1, (hQ_ne_set i).2.2.1⟩)
      · exact hkill_star (G.toPlaneTri.isFace_cyc (G.toPlaneTri.isFace_cyc hf)) rfl hu2v1.symm hu1v1.symm hv12 hu12.symm hu2v2 hu1v2
          (fun v hv => by rcases honly v hv with h'|h'|h'|h'; exact Or.inr (Or.inr (Or.inl h')); exact Or.inr (Or.inl h'); exact Or.inl h'; exact Or.inr (Or.inr (Or.inr h')))
          (Or.inr (Or.inr ⟨by rw [hdu2]; decide, by rw [hdu1]; decide⟩))
          (fun i => ⟨(hQ_ne_set i).2.2.1, (hQ_ne_set i).2.1⟩)

end ExcessLarge4Flip

end Conjectures.ArxivProblems.TriangularMinusOneAux
