import Conjectures.ArxivProblems.TriangularMinusOne.BoundaryDiskGeom

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.2 (Part 5) of the Erdős–Oler conjecture proof (G. Wang, J. Yue, and X. Zeng,
arXiv:2612.21789v1):
Master PhysicalComplex structure and constructor build_physical_complex, assembling
the physical Delaunay subcomplex K_phys on C.V covering starRegion C.M C.Q with
exact boundary/interior incidences, Green's theorem, local Delaunay property,
Davis's circumradius < 1, and unit lower bound 1 ≤ faceNormArea f.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Part 5: Master `PhysicalComplex` structure and constructor `build_physical_complex` -/

/-- The physical Delaunay subcomplex `K_phys` on `C.V` covering `starRegion C.M C.Q`,
satisfying Section 2.2 (boundary preservation, exact incidences `1`/`2`, Green's theorem,
local Delaunay, Davis circumradius `< 1`, and unit lower bound `1 ≤ faceNormArea f`). -/
structure PhysicalComplex (C : ContainerData) where
  K : PlanarComplex C.V
  K_del : ConvexHullTri C.V
  hdel : IsDelaunay K_del
  hfaces_sub : K.faces ⊆ K_del.faces
  hedges_sub : K.edges ⊆ K_del.edges
  hbdry_sub : polyEdgeSet C.Q ⊆ K.edges
  hface_in_star : ∀ f ∈ K.faces, closedTri f ⊆ starRegion C.M C.Q
  hcovers : ∀ x : Pt, x ∈ starRegion C.M C.Q ↔ ∃ f ∈ K.faces, x ∈ closedTri f
  hinc_bdry : ∀ i : Fin C.Q.length, edgeInc K s(C.Q[i], C.Q[nextFin i]) = 1
  hbdry_face_ccw : ∀ i : Fin C.Q.length, ∀ w : Pt, ({C.Q[i], C.Q[nextFin i], w} : Finset Pt) ∈ K.faces →
    0 < cross2 C.Q[i] C.Q[nextFin i] w
  hinc_int : ∀ e ∈ K.edges, e ∉ polyEdgeSet C.Q → edgeInc K e = 2
  hinc_one_or_two : ∀ e ∈ K.edges, edgeInc K e = 1 ∨ edgeInc K e = 2
  hbdry_eq : K.edges.filter (fun e => edgeInc K e = 1) = polyEdgeSet C.Q
  harea_eq : ∑ f ∈ K.faces, faceNormArea f = 4 * polySignedArea C.Q / Real.sqrt 3
  hlocal_del : IsLocallyDelaunay K
  hcircum_lt_one : ∀ f ∈ K.faces, faceCircumradius f < 1
  hnormArea_ge_one : ∀ f ∈ K.faces, 1 ≤ faceNormArea f

set_option maxHeartbeats 800000 in
private lemma physical_area_eq (C : ContainerData) (K_phys : PlanarComplex C.V)
    (hbdry_sub : polyEdgeSet C.Q ⊆ K_phys.edges)
    (hinc_bdry : ∀ i : Fin C.Q.length, edgeInc K_phys s(C.Q[i], C.Q[nextFin i]) = 1)
    (hbdry_face_ccw : ∀ i : Fin C.Q.length, ∀ w : Pt,
      ({C.Q[i], C.Q[nextFin i], w} : Finset Pt) ∈ K_phys.faces → 0 < cross2 C.Q[i] C.Q[nextFin i] w)
    (hinc_int : ∀ e ∈ K_phys.edges, e ∉ polyEdgeSet C.Q → edgeInc K_phys e = 2) :
    ∑ f ∈ K_phys.faces, faceNormArea f = 4 * polySignedArea C.Q / Real.sqrt 3 := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hface_sum : ∀ f ∈ K_phys.faces,
      ∑ e ∈ K_phys.edges.filter (fun e => ∀ v ∈ e, v ∈ f), faceEdgeSignedDet f e =
        (Real.sqrt 3 / 2) * faceNormArea f := by
    intro f hf
    obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K_phys.faces_card f hf)
    have hcr := K_phys.faces_nondeg a b c (hfeq ▸ hf) hab hac hbc
    obtain ⟨u, v, w, hfeq', hcr'⟩ : ∃ u v w : Pt, f = {u, v, w} ∧ 0 < cross2 u v w := by
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · exact ⟨a, c, b, by rw [hfeq]; ext q; simp; tauto, by unfold cross2 at hneg ⊢; linarith⟩
      · exact ⟨a, b, c, hfeq, hpos⟩
    have huv : u ≠ v := fun h => by subst h; unfold cross2 at hcr'; linarith
    have huw : u ≠ w := fun h => by subst h; unfold cross2 at hcr'; linarith
    have hvw : v ≠ w := fun h => by subst h; unfold cross2 at hcr'; linarith
    have hfilt_eq : K_phys.edges.filter (fun e => ∀ x ∈ e, x ∈ f) = {s(u, v), s(v, w), s(w, u)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hinc⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := fun h => by subst h; exact K_phys.edges_nodiag s(x, x) he rfl
          have hx : x ∈ ({u, v, w} : Finset Pt) := hfeq' ▸ hinc x (Sym2.mem_mk_left x y)
          have hy : y ∈ ({u, v, w} : Finset Pt) := hfeq' ▸ hinc y (Sym2.mem_mk_right x y)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hxy
            | (left; rfl) | (left; exact Sym2.eq_swap)
            | (right; left; rfl) | (right; left; exact Sym2.eq_swap)
            | (right; right; rfl) | (right; right; exact Sym2.eq_swap)
      · rintro (rfl | rfl | rfl)
        · exact ⟨K_phys.faces_edges f hf u (by rw [hfeq']; simp) v (by rw [hfeq']; simp) huv,
            fun x hx => by rw [Sym2.mem_iff] at hx; rw [hfeq']; rcases hx with rfl | rfl <;> simp⟩
        · exact ⟨K_phys.faces_edges f hf v (by rw [hfeq']; simp) w (by rw [hfeq']; simp) hvw,
            fun x hx => by rw [Sym2.mem_iff] at hx; rw [hfeq']; rcases hx with rfl | rfl <;> simp⟩
        · exact ⟨K_phys.faces_edges f hf w (by rw [hfeq']; simp) u (by rw [hfeq']; simp) huw.symm,
            fun x hx => by rw [Sym2.mem_iff] at hx; rw [hfeq']; rcases hx with rfl | rfl <;> simp⟩
    have hne12 : s(u, v) ≠ s(v, w) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact huw h1
    have hne13 : s(u, v) ≠ s(w, u) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huw h1
      · exact hvw h2
    have hne23 : s(v, w) ≠ s(w, u) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hvw h1
      · exact huv h1.symm
    rw [hfilt_eq, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, hfeq']
    have hcr_vwu : 0 < cross2 v w u := by unfold cross2 at hcr' ⊢; linarith
    have hcr_wuv : 0 < cross2 w u v := by unfold cross2 at hcr' ⊢; linarith
    have hf1 : faceEdgeSignedDet ({u, v, w} : Finset Pt) s(u, v) = det2 u v := by
      rw [faceEdgeSignedDet_triple (ne_of_gt hcr'), if_pos hcr']
    have hf2 : faceEdgeSignedDet ({u, v, w} : Finset Pt) s(v, w) = det2 v w := by
      rw [show ({u, v, w} : Finset Pt) = {v, w, u} by ext q; simp; tauto,
          faceEdgeSignedDet_triple (ne_of_gt hcr_vwu), if_pos hcr_vwu]
    have hf3 : faceEdgeSignedDet ({u, v, w} : Finset Pt) s(w, u) = det2 w u := by
      rw [show ({u, v, w} : Finset Pt) = {w, u, v} by ext q; simp; tauto,
          faceEdgeSignedDet_triple (ne_of_gt hcr_wuv), if_pos hcr_wuv]
    rw [hf1, hf2, hf3, faceNormArea_triple huv huw hvw]
    unfold normArea triArea det2
    rw [abs_of_pos hcr']; field_simp [ne_of_gt hsq3]; unfold cross2; ring
  have hedge_sum_int : ∀ e ∈ K_phys.edges, e ∉ polyEdgeSet C.Q →
      ∑ f ∈ incFaces K_phys e, faceEdgeSignedDet f e = 0 := by
    intro e he hnot
    have hinc2 := hinc_int e he hnot
    obtain ⟨f₁, f₂, hne12, hinc_eq⟩ := Finset.card_eq_two.mp hinc2
    rw [hinc_eq, Finset.sum_pair hne12]
    have hf₁ : f₁ ∈ incFaces K_phys e := by rw [hinc_eq]; simp
    have hf₂ : f₂ ∈ incFaces K_phys e := by rw [hinc_eq]; simp
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => by subst h; exact K_phys.edges_nodiag s(a, a) he rfl
      have extract : ∀ g ∈ incFaces K_phys s(a, b),
          ∃ c : Pt, a ≠ c ∧ b ≠ c ∧ g = {a, b, c} ∧ cross2 a b c ≠ 0 := by
        intro g hg
        have hgf := (Finset.mem_filter.mp hg).1
        have ha := (Finset.mem_filter.mp hg).2 a (Sym2.mem_mk_left a b)
        have hb := (Finset.mem_filter.mp hg).2 b (Sym2.mem_mk_right a b)
        have hrem : (g \ ({a, b} : Finset Pt)).card = 1 := by
          have hsub : ({a, b} : Finset Pt) ⊆ g := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab, K_phys.faces_card g hgf]
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem
        have hc_mem : c ∈ g \ ({a, b} : Finset Pt) := by rw [hc_eq]; simp
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
        have hgeq : g = {a, b, c} := by
          ext x; constructor
          · intro hx
            by_cases h1 : x = a; subst h1; simp
            by_cases h2 : x = b; subst h2; simp
            have : x ∈ g \ ({a, b} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩
            rw [hc_eq, Finset.mem_singleton] at this; subst this; simp
          · intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact ha | exact hb | exact hc_mem.1
        exact ⟨c, Ne.symm hc_mem.2.1, Ne.symm hc_mem.2.2, hgeq,
          K_phys.faces_nondeg a b c (hgeq ▸ hgf) hab (Ne.symm hc_mem.2.1) (Ne.symm hc_mem.2.2)⟩
      obtain ⟨c₁, ha1, hb1, h1eq, hcr1⟩ := extract f₁ hf₁
      obtain ⟨c₂, ha2, hb2, h2eq, hcr2⟩ := extract f₂ hf₂
      have hopp := disjoint_faceInt_opp_sides hab ha1 hb1 ha2 hb2 hcr1 hcr2
        (by rw [← h1eq, ← h2eq]; exact K_phys.disj_f_f _ (Finset.mem_filter.mp hf₁).1 _ (Finset.mem_filter.mp hf₂).1 hne12)
      rw [h1eq, h2eq, faceEdgeSignedDet_triple hcr1, faceEdgeSignedDet_triple hcr2]
      rcases lt_or_gt_of_ne hcr1 with h1neg | h1pos
      · have h2pos : 0 < cross2 a b c₂ := by nlinarith
        have h1not : ¬ (0 < cross2 a b c₁) := by linarith
        simp only [h1not, h2pos, ↓reduceIte]; unfold det2; ring
      · have h2neg : cross2 a b c₂ < 0 := by nlinarith
        have h2not : ¬ (0 < cross2 a b c₂) := by linarith
        simp only [h1pos, h2not, ↓reduceIte]; unfold det2; ring
  have hedge_sum_bdry : ∀ i : Fin C.Q.length,
      ∑ f ∈ incFaces K_phys s(C.Q[i], C.Q[nextFin i]), faceEdgeSignedDet f s(C.Q[i], C.Q[nextFin i]) =
        det2 C.Q[i] C.Q[nextFin i] := by
    intro i
    obtain ⟨f₀, hf₀_eq⟩ := Finset.card_eq_one.mp (hinc_bdry i)
    rw [hf₀_eq, Finset.sum_singleton]
    have hf₀_mem : f₀ ∈ incFaces K_phys s(C.Q[i], C.Q[nextFin i]) := by rw [hf₀_eq]; simp
    have hf₀_phys := (Finset.mem_filter.mp hf₀_mem).1
    have ha := (Finset.mem_filter.mp hf₀_mem).2 C.Q[i] (Sym2.mem_mk_left _ _)
    have hb := (Finset.mem_filter.mp hf₀_mem).2 C.Q[nextFin i] (Sym2.mem_mk_right _ _)
    have hcr_i := C.hstar.ccw i
    have hab : C.Q[i] ≠ C.Q[nextFin i] := fun h => by rw [h] at hcr_i; unfold cross2 at hcr_i; linarith
    have hrem : (f₀ \ ({C.Q[i], C.Q[nextFin i]} : Finset Pt)).card = 1 := by
      have hsub : ({C.Q[i], C.Q[nextFin i]} : Finset Pt) ⊆ f₀ := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab, K_phys.faces_card f₀ hf₀_phys]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem
    have hw_mem : w ∈ f₀ \ ({C.Q[i], C.Q[nextFin i]} : Finset Pt) := by rw [hw_eq]; simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
    have hf₀_t : f₀ = {C.Q[i], C.Q[nextFin i], w} := by
      ext x; constructor
      · intro hx
        by_cases h1 : x = C.Q[i]; subst h1; simp
        by_cases h2 : x = C.Q[nextFin i]; subst h2; simp
        have : x ∈ f₀ \ ({C.Q[i], C.Q[nextFin i]} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩⟩
        rw [hw_eq, Finset.mem_singleton] at this; subst this; simp
      · intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact ha | exact hb | exact hw_mem.1
    have hpos := hbdry_face_ccw i w (hf₀_t ▸ hf₀_phys)
    rw [hf₀_t, faceEdgeSignedDet_triple (ne_of_gt hpos), if_pos hpos]
  have hswap : ∑ f ∈ K_phys.faces, ∑ e ∈ K_phys.edges.filter (fun e => ∀ v ∈ e, v ∈ f), faceEdgeSignedDet f e =
      ∑ e ∈ K_phys.edges, ∑ f ∈ incFaces K_phys e, faceEdgeSignedDet f e := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold incFaces; rw [Finset.sum_filter]
  have hLHS : ∑ f ∈ K_phys.faces, ∑ e ∈ K_phys.edges.filter (fun e => ∀ v ∈ e, v ∈ f), faceEdgeSignedDet f e =
      (Real.sqrt 3 / 2) * ∑ f ∈ K_phys.faces, faceNormArea f := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hface_sum
  have hRHS : ∑ e ∈ K_phys.edges, ∑ f ∈ incFaces K_phys e, faceEdgeSignedDet f e = 2 * polySignedArea C.Q := by
    rw [← Finset.sum_filter_add_sum_filter_not K_phys.edges (fun e => e ∈ polyEdgeSet C.Q)]
    have h0 : ∑ e ∈ K_phys.edges.filter (fun e => e ∉ polyEdgeSet C.Q), ∑ f ∈ incFaces K_phys e, faceEdgeSignedDet f e = 0 :=
      Finset.sum_eq_zero fun e he => hedge_sum_int e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    have hfilt_bd : K_phys.edges.filter (fun e => e ∈ polyEdgeSet C.Q) = polyEdgeSet C.Q :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hbdry_sub)
    rw [h0, add_zero, hfilt_bd, polyEdgeSet,
        Finset.sum_image (fun i _ j _ hij => polyEdgeSet_inj C.hstar.len_ge C.hstar.nodup hij)]
    rw [Finset.sum_congr rfl fun i _ => hedge_sum_bdry i]
    unfold polySignedArea det2; ring
  have hcomb : (Real.sqrt 3 / 2) * ∑ f ∈ K_phys.faces, faceNormArea f = 2 * polySignedArea C.Q := by linarith
  field_simp [ne_of_gt hsq3]; linarith

set_option maxHeartbeats 800000 in
private lemma physical_circum_lt_one (C : ContainerData) (K_phys : PlanarComplex C.V)
    (K_del : ConvexHullTri C.V) (hdel : IsDelaunay K_del)
    (hF_sub : K_phys.faces ⊆ K_del.faces)
    (hinc_int : ∀ e ∈ K_phys.edges, e ∉ polyEdgeSet C.Q → edgeInc K_phys e = 2)
    (hlocal_del : IsLocallyDelaunay K_phys) :
    ∀ f ∈ K_phys.faces, faceCircumradius f < 1 := by
  let Bad : Finset (Finset Pt) := K_phys.faces.filter (fun f => 1 ≤ faceCircumradius f)
  by_contra hnot_all; push Not at hnot_all
  obtain ⟨f₀, hf₀, hf₀_ge⟩ := hnot_all
  have hBad_ne : Bad.Nonempty := ⟨f₀, Finset.mem_filter.mpr ⟨hf₀, hf₀_ge⟩⟩
  let BadE : Finset (Sym2 Pt) := K_phys.edges.filter (fun e => ∃ f ∈ Bad, ∀ v ∈ e, v ∈ f)
  have hBadE_ne : BadE.Nonempty := by
    obtain ⟨a, b, c, hab, _, _, hfeq⟩ := Finset.card_eq_three.mp (K_phys.faces_card f₀ hf₀)
    refine ⟨s(a, b), Finset.mem_filter.mpr ⟨K_phys.faces_edges f₀ hf₀ a (by rw [hfeq]; simp) b (by rw [hfeq]; simp) hab,
      f₀, Finset.mem_filter.mpr ⟨hf₀, hf₀_ge⟩, fun v hv => by rw [Sym2.mem_iff] at hv; rw [hfeq]; rcases hv with rfl | rfl <;> simp⟩⟩
  obtain ⟨e_max, he_max_mem, he_max_ge⟩ := Finset.exists_max_image BadE edgeLen hBadE_ne
  obtain ⟨he_max_E, f, hf_Bad, hf_inc⟩ := Finset.mem_filter.mp he_max_mem
  obtain ⟨hf_F, hf_R⟩ := Finset.mem_filter.mp hf_Bad
  have hBad_obtuse : ∀ u v w : Pt, ({u, v, w} : Finset Pt) ∈ K_phys.faces → 0 < cross2 u v w →
      1 ≤ circumradius u v w → dotAt u w v < 0 ∨ dotAt v u w < 0 ∨ dotAt w v u < 0 := by
    intro u v w huf hcr hR1
    apply exists_obtuse_of_circumcenter_not_mem hcr
    intro hO_in
    have hO_cont : circumcenter u v w ∈ C.container := by
      have hsubC : ({u, v, w} : Finset Pt) ⊆ C.V := K_phys.faces_sub _ huf
      have hsub_hull : closedTri ({u, v, w} : Finset Pt) ⊆ C.container := by
        rw [C.hcontainer_eq]; unfold closedTri
        exact convexHull_min (fun x hx => C.hcontainer_eq ▸ C.hV_sub_container (hsubC hx)) (convex_convexHull ℝ _)
      exact hsub_hull hO_in
    obtain ⟨p, hpV, hp_lt⟩ := C.hsat (circumcenter u v w) hO_cont
    have hp_sq : distSq (circumcenter u v w) p < 1 := by
      rw [distSq_eq_dist_sq]; nlinarith [dist_nonneg (x := circumcenter u v w) (y := p)]
    have hemp := hdel.empty_circumdisk u v w (hF_sub huf) hcr p hpV
    nlinarith
  obtain ⟨a, b, c, heq_e, hfeq, hcr_abc⟩ :
      ∃ a b c : Pt, e_max = s(a, b) ∧ f = {a, b, c} ∧ 0 < cross2 a b c := by
    induction e_max using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => by subst h; exact K_phys.edges_nodiag s(a, a) he_max_E rfl
      have ha : a ∈ f := hf_inc a (Sym2.mem_mk_left a b)
      have hb : b ∈ f := hf_inc b (Sym2.mem_mk_right a b)
      have hrem : (f \ ({a, b} : Finset Pt)).card = 1 := by
        have hsub : ({a, b} : Finset Pt) ⊆ f := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab, K_phys.faces_card f hf_F]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem
      have hc_mem : c ∈ f \ ({a, b} : Finset Pt) := by rw [hc_eq]; simp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
      have hf_t : f = {a, b, c} := by
        ext x; constructor
        · intro hx
          by_cases h1 : x = a; subst h1; simp
          by_cases h2 : x = b; subst h2; simp
          have : x ∈ f \ ({a, b} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩
          rw [hc_eq, Finset.mem_singleton] at this; subst this; simp
        · intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact ha | exact hb | exact hc_mem.1
      have hcr := K_phys.faces_nondeg a b c (hf_t ▸ hf_F) hab (Ne.symm hc_mem.2.1) (Ne.symm hc_mem.2.2)
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · exact ⟨b, a, c, Sym2.eq_swap, by rw [hf_t]; ext q; simp; tauto, by unfold cross2 at hneg ⊢; linarith⟩
      · exact ⟨a, b, c, rfl, hf_t, hpos⟩
  have hab : a ≠ b := fun h => by subst h; unfold cross2 at hcr_abc; linarith
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hcr_abc; linarith
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hcr_abc; linarith
  have hf_R' : 1 ≤ circumradius a b c := by rwa [hfeq, faceCircumradius_triple hab hac hbc] at hf_R
  have hobt_f := hBad_obtuse a b c (hfeq ▸ hf_F) hcr_abc hf_R'
  have hmax_le : ∀ g ∈ Bad, ∀ u ∈ g, ∀ v ∈ g, u ≠ v → dist u v ≤ dist a b := fun g hg u hu v hv huv => by
    have hgF : g ∈ K_phys.faces := (Finset.mem_filter.mp hg).1
    have he_in : s(u, v) ∈ BadE := Finset.mem_filter.mpr
      ⟨K_phys.faces_edges g hgF u hu v hv huv, g, hg, fun w hw => by rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
    have hle := he_max_ge s(u, v) he_in
    rwa [heq_e, edgeLen_mk, edgeLen_mk] at hle
  have hobt_c : dotAt a c b < 0 := by
    rcases hobt_f with h1 | h2 | h3
    · exact h1
    · exfalso
      have hle := hmax_le f hf_Bad b (by rw [hfeq]; simp) c (by rw [hfeq]; simp) hbc
      have hsq := two_dotAt_eq b a c
      have hda : 0 < distSq a c := by rw [distSq_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr hac)
      have hgt : distSq a b < distSq b c := by rw [show distSq b c = distSq c b by unfold distSq; ring] at *; linarith
      rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hgt
      nlinarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := b) (y := c)]
    · exfalso
      have hle := hmax_le f hf_Bad a (by rw [hfeq]; simp) c (by rw [hfeq]; simp) hac
      have hsq := two_dotAt_eq c b a
      have hdb : 0 < distSq b c := by rw [distSq_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr hbc)
      have hgt : distSq a b < distSq a c := by
        have : distSq c a = distSq a c := by unfold distSq; ring
        have : distSq b a = distSq a b := by unfold distSq; ring
        linarith
      rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hgt
      nlinarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := a) (y := c)]
  have haV : a ∈ C.V := K_phys.faces_sub f hf_F (by rw [hfeq]; simp)
  have hbV : b ∈ C.V := K_phys.faces_sub f hf_F (by rw [hfeq]; simp)
  have hcV : c ∈ C.V := K_phys.faces_sub f hf_F (by rw [hfeq]; simp)
  have hab_ge_s3 : Real.sqrt 3 ≤ dist a b :=
    dist_ge_sqrt3_of_obtuse_circumradius_ge_one (ne_of_gt hcr_abc)
      (C.hsep hcV haV hac.symm) (C.hsep hcV hbV hbc.symm) hobt_c hf_R'
  have hnot_bd : e_max ∉ polyEdgeSet C.Q := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi_eq⟩
    have hlt := C.hlink_lt_sqrt3 i
    have hlen_eq : edgeLen e_max = dist C.Q[i] C.Q[nextFin i] := by rw [← hi_eq, edgeLen_mk]
    rw [heq_e, edgeLen_mk] at hlen_eq; linarith
  have hinc2 := hinc_int e_max he_max_E hnot_bd
  have hf_in_inc : f ∈ incFaces K_phys s(a, b) :=
    Finset.mem_filter.mpr ⟨hf_F, fun v hv => by rw [Sym2.mem_iff] at hv; rw [hfeq]; rcases hv with rfl | rfl <;> simp⟩
  have herase_pos : 0 < ((incFaces K_phys s(a, b)).erase f).card := by
    rw [Finset.card_erase_of_mem hf_in_inc, ← heq_e]; exact by unfold edgeInc at hinc2; omega
  obtain ⟨f', hf'_er⟩ := Finset.card_pos.mp herase_pos
  have hf'_ne : f' ≠ f := Finset.ne_of_mem_erase hf'_er
  have hf'_inc := Finset.mem_of_mem_erase hf'_er
  have hf'_F : f' ∈ K_phys.faces := (Finset.mem_filter.mp hf'_inc).1
  have ha' : a ∈ f' := (Finset.mem_filter.mp hf'_inc).2 a (Sym2.mem_mk_left a b)
  have hb' : b ∈ f' := (Finset.mem_filter.mp hf'_inc).2 b (Sym2.mem_mk_right a b)
  have hrem' : (f' \ ({a, b} : Finset Pt)).card = 1 := by
    have hsub : ({a, b} : Finset Pt) ⊆ f' := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab, K_phys.faces_card f' hf'_F]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hrem'
  have hd_mem : d ∈ f' \ ({a, b} : Finset Pt) := by rw [hd_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd_mem
  have had : a ≠ d := Ne.symm hd_mem.2.1
  have hbd : b ≠ d := Ne.symm hd_mem.2.2
  have hf'_t : f' = {a, b, d} := by
    ext x; constructor
    · intro hx
      by_cases h1 : x = a; subst h1; simp
      by_cases h2 : x = b; subst h2; simp
      have : x ∈ f' \ ({a, b} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩
      rw [hd_eq, Finset.mem_singleton] at this; subst this; simp
    · intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact ha' | exact hb' | exact hd_mem.1
  have hcr_abd_nz : cross2 a b d ≠ 0 := K_phys.faces_nondeg a b d (hf'_t ▸ hf'_F) hab had hbd
  have hcr_abd_neg : cross2 a b d < 0 := by
    have hopp := disjoint_faceInt_opp_sides hab hac hbc had hbd (ne_of_gt hcr_abc) hcr_abd_nz
      (K_phys.disj_f_f _ (hfeq ▸ hf_F) _ (hf'_t ▸ hf'_F) (by rw [← hfeq, ← hf'_t]; exact hf'_ne.symm))
    nlinarith
  have hdet_le := hlocal_del a b c d (heq_e ▸ he_max_E) (hfeq ▸ hf_F) (hf'_t ▸ hf'_F) hcr_abc hcr_abd_neg
  have hang_sum : angleDeg a c b + angleDeg a d b ≤ 180 :=
    (inCircleDet_nonpos_iff_angle_sum hcr_abc hcr_abd_neg).mp hdet_le
  have hcos_c_neg : cosd (angleDeg a c b) < 0 := by
    rw [cosd_angleDeg hac hbc]; exact div_neg_of_neg_of_pos hobt_c (mul_pos (dist_pos.mpr hac.symm) (dist_pos.mpr hbc.symm))
  have hc_gt90 : 90 < angleDeg a c b := by
    by_contra hle; push Not at hle
    have hcos_nn : 0 ≤ cosd (angleDeg a c b) := by
      unfold cosd deg; apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have := Real.pi_pos; have := (angleDeg_bounds a c b).1; nlinarith
      · have := Real.pi_pos; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith
    linarith
  have hd_lt90 : angleDeg a d b < 90 := by linarith
  have hd_pos : 0 < angleDeg a d b := by
    have hsd : 0 < sind (angleDeg a d b) := by
      rw [sind_angleDeg had hbd]
      have hcr_d : |cross2 d a b| = -cross2 a b d := by
        have : cross2 d a b = cross2 a b d := by unfold cross2; ring
        rw [this, abs_of_neg hcr_abd_neg]
      rw [hcr_d]; exact div_pos (by linarith) (mul_pos (dist_pos.mpr had.symm) (dist_pos.mpr hbd.symm))
    refine lt_of_le_of_ne (angleDeg_bounds a d b).1 fun heq => ?_
    rw [← heq] at hsd; unfold sind deg at hsd; simp at hsd
  have hsin_le : sind (angleDeg a d b) ≤ sind (angleDeg a c b) := by
    have hsupp : sind (angleDeg a c b) = sind (180 - angleDeg a c b) := by
      unfold sind deg
      rw [show (180 - angleDeg a c b) * Real.pi / 180 = Real.pi - angleDeg a c b * Real.pi / 180 by ring, Real.sin_pi_sub]
    rw [hsupp]; unfold sind deg
    have h180_le : angleDeg a c b ≤ 180 := (angleDeg_bounds a c b).2
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have := Real.pi_pos; nlinarith
    · have := Real.pi_pos; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith
    · have := Real.pi_pos; rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 180)]; nlinarith
  have hls_c : dist a b = 2 * circumradius a b c * sind (angleDeg a c b) := by
    have h := law_of_sines (a := a) (b := c) (c := b) (by unfold cross2 at hcr_abc ⊢; linarith)
    rw [circumradius_perm (a' := a) (b' := b) (c' := c) (by ext q; simp; tauto) hac hab hbc.symm hab hac hbc] at h
    exact h
  have hls_d : dist a b = 2 * circumradius a b d * sind (angleDeg a d b) := by
    have h := law_of_sines (a := a) (b := d) (c := b) (by unfold cross2 at hcr_abd_neg ⊢; linarith)
    rw [circumradius_perm (a' := a) (b' := b) (c' := d) (by ext q; simp; tauto) had hab hbd.symm hab had hbd] at h
    exact h
  have hsd_pos : 0 < sind (angleDeg a d b) := by
    rw [sind_angleDeg had hbd]
    have hcr_d : |cross2 d a b| = -cross2 a b d := by
      have : cross2 d a b = cross2 a b d := by unfold cross2; ring
      rw [this, abs_of_neg hcr_abd_neg]
    rw [hcr_d]; exact div_pos (by linarith) (mul_pos (dist_pos.mpr had.symm) (dist_pos.mpr hbd.symm))
  have hR'_ge : 1 ≤ circumradius a b d := by nlinarith
  have hf'_Bad : f' ∈ Bad := Finset.mem_filter.mpr ⟨hf'_F, by rw [hf'_t, faceCircumradius_triple hab had hbd]; exact hR'_ge⟩
  have hf'_F_bad : ({b, a, d} : Finset Pt) ∈ K_phys.faces := by
    rw [show ({b, a, d} : Finset Pt) = {a, b, d} by ext q; simp; tauto]; exact hf'_t ▸ hf'_F
  have hcr_bad : 0 < cross2 b a d := by unfold cross2 at hcr_abd_neg ⊢; linarith
  have hR_bad : 1 ≤ circumradius b a d := by
    rwa [circumradius_perm (a' := a) (b' := b) (c' := d) (by ext q; simp; tauto) hab.symm hbd had hab had hbd]
  have hobt_f' := hBad_obtuse b a d hf'_F_bad hcr_bad hR_bad
  have hdot_d_pos : 0 < dotAt b d a := by
    have hcos_d_pos : 0 < cosd (angleDeg a d b) := by
      unfold cosd deg; apply Real.cos_pos_of_mem_Ioo
      constructor
      · have := Real.pi_pos; nlinarith
      · have := Real.pi_pos; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith
    rw [cosd_angleDeg had hbd, div_pos_iff] at hcos_d_pos
    have hden_pos : 0 < dist d a * dist d b := mul_pos (dist_pos.mpr had.symm) (dist_pos.mpr hbd.symm)
    have hsym : dotAt b d a = dotAt a d b := by unfold dotAt; ring
    rcases hcos_d_pos with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  rcases hobt_f' with h1 | h2 | h3
  · linarith
  · have hle := hmax_le f' hf'_Bad a (by rw [hf'_t]; simp) d (by rw [hf'_t]; simp) had
    have hsq := two_dotAt_eq a b d
    have hdb : 0 < distSq b d := by rw [distSq_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr hbd)
    have hgt : distSq a b < distSq a d := by
      have : distSq b a = distSq a b := by unfold distSq; ring
      linarith
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hgt
    nlinarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := a) (y := d)]
  · have hle := hmax_le f' hf'_Bad b (by rw [hf'_t]; simp) d (by rw [hf'_t]; simp) hbd
    have hsq := two_dotAt_eq d a b
    have hda : 0 < distSq a d := by rw [distSq_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr had)
    have hgt : distSq a b < distSq b d := by
      have : distSq d b = distSq b d := by unfold distSq; ring
      linarith
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at hgt
    nlinarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := b) (y := d)]

set_option maxHeartbeats 800000 in
/-- Construct the physical Delaunay subcomplex `PhysicalComplex C` from any `ContainerData`. -/
noncomputable def build_physical_complex (C : ContainerData) : PhysicalComplex C := by
  -- Step 1: Noncollinearity of `C.V` via `polySignedArea C.Q > 0`
  have hQ_len3 : 3 ≤ C.Q.length := C.hstar.len_ge
  have hQ_pos_area : 0 < 2 * polySignedArea C.Q := by
    rw [← sum_cross2_eq_two_polySignedArea C.M C.Q]
    exact Finset.sum_pos (fun i _ => C.hstar.ccw i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hnc : ∃ a ∈ C.V, ∃ b ∈ C.V, ∃ c ∈ C.V, cross2 a b c ≠ 0 := by
    have hsum_pos : 0 < ∑ i : Fin C.Q.length, cross2 (C.Q[0]'(by omega)) C.Q[i] C.Q[nextFin i] := by
      rwa [sum_cross2_eq_two_polySignedArea]
    by_contra hnone; push Not at hnone
    have h0 : ∑ i : Fin C.Q.length, cross2 (C.Q[0]'(by omega)) C.Q[i] C.Q[nextFin i] = 0 :=
      Finset.sum_eq_zero fun i _ => hnone _ (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem _)))
        _ (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem _)))
        _ (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem _)))
    linarith
  have hdel_ex := exists_delaunay_triangulation hnc
  let K_del : ConvexHullTri C.V := hdel_ex.choose
  have hdel : IsDelaunay K_del := hdel_ex.choose_spec
  have hbd_in : polyEdgeSet C.Q ⊆ K_del.edges := container_boundary_edges_in_delaunay C hdel
  -- Star region lies inside convexHull C.V (via triangulate_star_poly):
  have hstar_sub_hull : starRegion C.M C.Q ⊆ convexHull ℝ (C.V : Set Pt) := by
    obtain ⟨K_st, _, hreg_st, _, _, _⟩ := triangulate_star_poly C.hstar
    intro x hx
    obtain ⟨f, hf, hxf⟩ := (K_st.covers x).mp (hreg_st ▸ hx)
    have hsubV : (f : Set Pt) ⊆ (C.V : Set Pt) := fun v hv => C.hQ_sub (K_st.faces_sub f hf hv)
    exact convexHull_mono hsubV hxf
  -- Step 2: Physical faces and edges
  let F_phys : Finset (Finset Pt) := K_del.faces.filter (fun f => ∃ x ∈ faceInt f, x ∈ starRegion C.M C.Q)
  let E_phys : Finset (Sym2 Pt) := K_del.edges.filter (fun e => ∃ f ∈ F_phys, ∀ v ∈ e, v ∈ f)
  have hF_sub : F_phys ⊆ K_del.faces := Finset.filter_subset _ _
  have hE_sub : E_phys ⊆ K_del.edges := Finset.filter_subset _ _
  have hF_int_in : ∀ f ∈ F_phys, faceInt f ⊆ starRegion C.M C.Q := fun f hf q hq => by
    obtain ⟨hf_del, p, hp_int, hp_star⟩ := Finset.mem_filter.mp hf
    exact faceInt_starRegion_dichotomy C hbd_in hf_del hp_int hp_star hq
  have hF_closed_in : ∀ f ∈ F_phys, closedTri f ⊆ starRegion C.M C.Q := fun f hf x hx => by
    have hf_del : f ∈ K_del.faces := hF_sub hf
    obtain ⟨p, hp_int, _⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K_del.faces_card f hf_del)
    rw [hfeq] at hx hp_int
    rcases mem_closedTri_triple.mp hx with ⟨ux, vx, wx, hux, hvx, hwx, hsx, rfl⟩
    rcases (mem_faceInt_triple hab hac hbc).mp hp_int with ⟨up, vp, wp, hup, hvp, hwp, hsp, rfl⟩
    let z : ℕ → Pt := fun n =>
      (1 - 1 / ((n : ℝ) + 2)) • (ux • a + vx • b + wx • c) + (1 / ((n : ℝ) + 2)) • (up • a + vp • b + wp • c)
    refine starRegion_of_tendsto C.hstar z (fun n => hF_int_in f hf ?_) _ ?_
    · rw [hfeq]; apply (mem_faceInt_triple hab hac hbc).mpr
      set ε := 1 / ((n : ℝ) + 2)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      refine ⟨(1 - ε) * ux + ε * up, (1 - ε) * vx + ε * vp, (1 - ε) * wx + ε * wp,
        by nlinarith, by nlinarith, by nlinarith, by linear_combination (1 - ε) * hsx + ε * hsp, ?_⟩
      dsimp only [z, ε]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    · intro δ hδ N
      set X := ux • a + vx • b + wx • c; set Y := up • a + vp • b + wp • c
      set D := dist Y X + 1
      have hD : 0 < D := by dsimp only [D]; linarith [dist_nonneg (x := Y) (y := X)]
      obtain ⟨M, hM⟩ := exists_nat_gt (D / δ)
      refine ⟨max N M, le_max_left _ _, ?_⟩
      set n := max N M
      have hsub : z n - X = (1 / ((n : ℝ) + 2)) • (Y - X) := by
        dsimp only [z, X, Y]; apply pt_ext <;> (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm]
      have hn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N M
      have h1 : D < δ * ((n : ℝ) + 2) := by have := (div_lt_iff₀ hδ).mp hM; nlinarith
      have h2 : (1 / ((n : ℝ) + 2)) * dist Y X ≤ (1 / ((n : ℝ) + 2)) * D :=
        mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) (by positivity)
      have h3 : (1 / ((n : ℝ) + 2)) * D < δ := by
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith
      linarith
  let K_phys : PlanarComplex C.V := {
    edges := E_phys
    faces := F_phys
    edges_sub := fun e he => K_del.edges_sub e (hE_sub he)
    edges_nodiag := fun e he => K_del.edges_nodiag e (hE_sub he)
    faces_card := fun f hf => K_del.faces_card f (hF_sub hf)
    faces_sub := fun f hf => K_del.faces_sub f (hF_sub hf)
    faces_edges := fun f hf u hu v hv huv =>
      Finset.mem_filter.mpr ⟨K_del.faces_edges f (hF_sub hf) u hu v hv huv, f, hf,
        fun w hw => by rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
    faces_nondeg := fun a b c hf => K_del.faces_nondeg a b c (hF_sub hf)
    disj_v_e := fun v hv e he => K_del.disj_v_e v hv e (hE_sub he)
    disj_v_f := fun v hv f hf => K_del.disj_v_f v hv f (hF_sub hf)
    disj_e_e := fun e₁ he₁ e₂ he₂ => K_del.disj_e_e e₁ (hE_sub he₁) e₂ (hE_sub he₂)
    disj_e_f := fun e he f hf => K_del.disj_e_f e (hE_sub he) f (hF_sub hf)
    disj_f_f := fun f₁ hf₁ f₂ hf₂ => K_del.disj_f_f f₁ (hF_sub hf₁) f₂ (hF_sub hf₂)
  }
  -- Step 3: Covering of `starRegion C.M C.Q`
  have hcovers : ∀ x : Pt, x ∈ starRegion C.M C.Q ↔ ∃ f ∈ F_phys, x ∈ closedTri f := by
    intro x; constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      have hcr_i := C.hstar.ccw i
      let badE : Finset (Pt × Pt) := (C.V.filter (fun v => v ≠ x)).image (fun v => (x, v))
      have hbadE : ∀ p ∈ badE, p.1 ≠ p.2 := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2.symm
      obtain ⟨y₀, hy₀_int, hy₀_ne, hy₀_av⟩ :=
        exists_avoid_lines_in_faceInt (ne_of_gt hcr_i) {x} badE hbadE
      have hy₀_star : y₀ ∈ starRegion C.M C.Q := Set.mem_iUnion.mpr ⟨i, by
        have hM1 : C.M ≠ C.Q[i] := fun h => by rw [← h] at hcr_i; unfold cross2 at hcr_i; linarith
        have hM2 : C.M ≠ C.Q[nextFin i] := fun h => by rw [← h] at hcr_i; unfold cross2 at hcr_i; linarith
        have h12 : C.Q[i] ≠ C.Q[nextFin i] := fun h => by rw [h] at hcr_i; unfold cross2 at hcr_i; linarith
        rcases (mem_faceInt_triple hM1 hM2 h12).mp hy₀_int with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
        exact mem_closedTri_triple.mpr ⟨u, v, w, le_of_lt hu, le_of_lt hv, le_of_lt hw, hs, rfl⟩⟩
      obtain ⟨f, hf_del, hxf, hinf⟩ := segment_hits_faceInt_eventually K_del
        (hstar_sub_hull hx) (hstar_sub_hull hy₀_star) (Finset.notMem_singleton.mp hy₀_ne)
        (fun v hv hvx => hy₀_av (x, v) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, hvx⟩)))
      obtain ⟨n, _, hn_int⟩ := hinf 0
      have hzn_in : (1 - 1 / ((n : ℝ) + 2)) • x + (1 / ((n : ℝ) + 2)) • y₀ ∈ starRegion C.M C.Q := by
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        exact convex_convexHull ℝ _ hxi (by
          have hM1 : C.M ≠ C.Q[i] := fun h => by rw [← h] at hcr_i; unfold cross2 at hcr_i; linarith
          have hM2 : C.M ≠ C.Q[nextFin i] := fun h => by rw [← h] at hcr_i; unfold cross2 at hcr_i; linarith
          have h12 : C.Q[i] ≠ C.Q[nextFin i] := fun h => by rw [h] at hcr_i; unfold cross2 at hcr_i; linarith
          rcases (mem_faceInt_triple hM1 hM2 h12).mp hy₀_int with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
          exact mem_closedTri_triple.mpr ⟨u, v, w, le_of_lt hu, le_of_lt hv, le_of_lt hw, hs, rfl⟩)
          (by have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
              linarith) (by positivity) (by ring)
      exact ⟨f, Finset.mem_filter.mpr ⟨hf_del, _, hn_int, hzn_in⟩, hxf⟩
    · rintro ⟨f, hf, hxf⟩; exact hF_closed_in f hf hxf
  -- Step 4: Boundary edge inward face (`cross2 > 0`) and `edgeInc = 1`
  have hbdry_face_ccw : ∀ i : Fin C.Q.length, ∀ w : Pt,
      ({C.Q[i], C.Q[nextFin i], w} : Finset Pt) ∈ F_phys → 0 < cross2 C.Q[i] C.Q[nextFin i] w := by
    intro i w hf
    set a := C.Q[i]; set b := C.Q[nextFin i]
    have hcr_i : 0 < cross2 C.M a b := C.hstar.ccw i
    have hab : a ≠ b := fun h => by rw [h] at hcr_i; unfold cross2 at hcr_i; linarith
    have hcr_nz : cross2 a b w ≠ 0 := by
      have hcard3 := K_phys.faces_card _ hf
      have haw : a ≠ w := fun h => by
        subst h
        have hpair : ({a, b, a} : Finset Pt) = {a, b} := by ext x; simp; tauto
        rw [hpair, Finset.card_pair hab] at hcard3; omega
      have hbw : b ≠ w := fun h => by
        subst h
        have hpair : ({a, b, b} : Finset Pt) = {a, b} := by ext x; simp
        rw [hpair, Finset.card_pair hab] at hcard3; omega
      exact K_phys.faces_nondeg a b w hf hab haw hbw
    rcases lt_or_gt_of_ne hcr_nz with hneg | hpos
    · exfalso
      have haw : a ≠ w := fun h => by subst h; unfold cross2 at hneg; linarith
      have hbw : b ≠ w := fun h => by subst h; unfold cross2 at hneg; linarith
      set m : Pt := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      have hm_eq : m = (1 - 1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by dsimp only [m]; norm_num
      have hm1 : 0 < cross2 C.M a m := by
        rw [hm_eq, cross2_seg_interp]
        have : cross2 C.M a a = 0 := by unfold cross2; ring
        linarith
      have hm2 : 0 < cross2 C.M m b := by
        have h1 : cross2 C.M m b = -cross2 C.M b m := by unfold cross2; ring
        rw [h1, hm_eq, cross2_seg_interp]
        have : cross2 C.M b b = 0 := by unfold cross2; ring
        have : cross2 C.M b a = -cross2 C.M a b := by unfold cross2; ring
        linarith
      set δ := min (1 / 2 : ℝ) (min (cross2 C.M a m / (2 * (|cross2 C.M a w| + cross2 C.M a m + 1)))
        (cross2 C.M m b / (2 * (|cross2 C.M w b| + cross2 C.M m b + 1))))
      have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min
        (div_pos hm1 (by linarith [abs_nonneg (cross2 C.M a w)]))
        (div_pos hm2 (by linarith [abs_nonneg (cross2 C.M w b)])))
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set p := (1 - δ) • m + δ • w
      have hp_int : p ∈ faceInt ({a, b, w} : Finset Pt) := by
        apply (mem_faceInt_triple hab haw hbw).mpr
        refine ⟨(1 - δ) / 2, (1 - δ) / 2, δ, by linarith, by linarith, hδ0, by ring, ?_⟩
        dsimp only [p, m]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hp_star : p ∈ starRegion C.M C.Q := hF_int_in _ hf hp_int
      have hp_c1 : 0 < cross2 C.M a p := by
        dsimp only [p]; rw [cross2_seg_interp]
        have hle : δ ≤ cross2 C.M a m / (2 * (|cross2 C.M a w| + cross2 C.M a m + 1)) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hden : 0 < 2 * (|cross2 C.M a w| + cross2 C.M a m + 1) := by linarith [abs_nonneg (cross2 C.M a w)]
        have hmul : δ * (2 * (|cross2 C.M a w| + cross2 C.M a m + 1)) ≤ cross2 C.M a m := by
          have := mul_le_mul_of_nonneg_right hle (le_of_lt hden)
          rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at this
        have habs : -|cross2 C.M a w| ≤ cross2 C.M a w := neg_abs_le _
        nlinarith
      have hp_c2 : 0 < cross2 C.M p b := by
        have h1 : cross2 C.M p b = (1 - δ) * cross2 C.M m b + δ * cross2 C.M w b := by
          dsimp only [p]; unfold cross2
          change (((1 - δ) * m 0 + δ * w 0) - C.M 0) * (b 1 - C.M 1) -
            (((1 - δ) * m 1 + δ * w 1) - C.M 1) * (b 0 - C.M 0) = _
          ring
        rw [h1]
        have hle : δ ≤ cross2 C.M m b / (2 * (|cross2 C.M w b| + cross2 C.M m b + 1)) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hden : 0 < 2 * (|cross2 C.M w b| + cross2 C.M m b + 1) := by linarith [abs_nonneg (cross2 C.M w b)]
        have hmul : δ * (2 * (|cross2 C.M w b| + cross2 C.M m b + 1)) ≤ cross2 C.M m b := by
          have := mul_le_mul_of_nonneg_right hle (le_of_lt hden)
          rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at this
        have habs : -|cross2 C.M w b| ≤ cross2 C.M w b := neg_abs_le _
        nlinarith
      rcases Set.mem_iUnion.mp hp_star with ⟨j, hpj⟩
      have hji : j = i := by
        by_contra hne
        exact starPoly_unique_sector C.hstar hne hp_c1 hp_c2 hpj
      subst hji
      have hnn := ((mem_closedTri_iff_cross2 hcr_i).mp hpj).1
      have hneg_p : cross2 a b p < 0 := by
        dsimp only [p]; rw [cross2_seg_interp]
        have hm0 : cross2 a b m = 0 := by
          dsimp only [m]; unfold cross2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hm0]; nlinarith
      linarith
    · exact hpos
  have hbdry_exists_face : ∀ i : Fin C.Q.length, ∃ f ∈ F_phys, C.Q[i] ∈ f ∧ C.Q[nextFin i] ∈ f := by
    intro i
    set a := C.Q[i]; set b := C.Q[nextFin i]
    have hcr_i : 0 < cross2 C.M a b := C.hstar.ccw i
    have he_del : s(a, b) ∈ K_del.edges := hbd_in (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    set m : Pt := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hm_open : m ∈ openSeg a b := ⟨1 / 2, by norm_num, by norm_num, by dsimp only [m]; norm_num⟩
    have hm_star : m ∈ starRegion C.M C.Q := Set.mem_iUnion.mpr ⟨i,
      mem_closedTri_triple.mpr ⟨0, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num,
        by dsimp only [m, a, b]; simp only [zero_smul, zero_add]⟩⟩
    let badE : Finset (Pt × Pt) := C.V.image (fun v => (m, v))
    have hbadE : ∀ p ∈ badE, p.1 ≠ p.2 := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      intro heq; dsimp only at heq; exact K_del.disj_v_e v hv s(a, b) he_del (heq ▸ hm_open)
    obtain ⟨y₀, hy₀_int, hy₀_ne, hy₀_av⟩ :=
      exists_avoid_lines_in_faceInt (ne_of_gt hcr_i) {m} badE hbadE
    have hy₀_in_tri : y₀ ∈ closedTri ({C.M, a, b} : Finset Pt) := by
      have hM1 : C.M ≠ a := fun h => by rw [← h] at hcr_i; unfold cross2 at hcr_i; linarith
      have hM2 : C.M ≠ b := fun h => by rw [← h] at hcr_i; unfold cross2 at hcr_i; linarith
      have h12 : a ≠ b := fun h => by rw [h] at hcr_i; unfold cross2 at hcr_i; linarith
      rcases (mem_faceInt_triple hM1 hM2 h12).mp hy₀_int with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact mem_closedTri_triple.mpr ⟨u, v, w, le_of_lt hu, le_of_lt hv, le_of_lt hw, hs, rfl⟩
    obtain ⟨f, hf_del, hmf, hinf⟩ := segment_hits_faceInt_eventually K_del
      (hstar_sub_hull hm_star) (hstar_sub_hull (Set.mem_iUnion.mpr ⟨i, hy₀_in_tri⟩))
      (Finset.notMem_singleton.mp hy₀_ne) (fun v hv _ => hy₀_av (m, v) (Finset.mem_image_of_mem _ hv))
    obtain ⟨n, _, hn_int⟩ := hinf 0
    have hzn_star : (1 - 1 / ((n : ℝ) + 2)) • m + (1 / ((n : ℝ) + 2)) • y₀ ∈ starRegion C.M C.Q :=
      Set.mem_iUnion.mpr ⟨i, convex_convexHull ℝ _
        (mem_closedTri_triple.mpr ⟨0, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, by simp [m]⟩)
        hy₀_in_tri (by have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
                       linarith) (by positivity) (by ring)⟩
    have hf_phys : f ∈ F_phys := Finset.mem_filter.mpr ⟨hf_del, _, hn_int, hzn_star⟩
    exact ⟨f, hf_phys, edge_mem_face_of_midpoint_mem K_del.toPlanarComplex he_del hf_del hmf⟩
  have hbdry_sub : polyEdgeSet C.Q ⊆ E_phys := by
    intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    obtain ⟨f, hf, ha, hb⟩ := hbdry_exists_face i
    exact Finset.mem_filter.mpr ⟨hbd_in he, f, hf, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩
  have hinc_bdry : ∀ i : Fin C.Q.length, edgeInc K_phys s(C.Q[i], C.Q[nextFin i]) = 1 := by
    intro i
    obtain ⟨f₀, hf₀, ha₀, hb₀⟩ := hbdry_exists_face i
    have hf₀_inc : f₀ ∈ incFaces K_phys s(C.Q[i], C.Q[nextFin i]) :=
      Finset.mem_filter.mpr ⟨hf₀, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩
    have huniq : ∀ f ∈ incFaces K_phys s(C.Q[i], C.Q[nextFin i]), f = f₀ := by
      intro f hf
      by_contra hne
      have hf_phys : f ∈ F_phys := (Finset.mem_filter.mp hf).1
      have ha : C.Q[i] ∈ f := (Finset.mem_filter.mp hf).2 C.Q[i] (Sym2.mem_mk_left _ _)
      have hb : C.Q[nextFin i] ∈ f := (Finset.mem_filter.mp hf).2 C.Q[nextFin i] (Sym2.mem_mk_right _ _)
      have hcr_i := C.hstar.ccw i
      have hab : C.Q[i] ≠ C.Q[nextFin i] := fun h => by rw [h] at hcr_i; unfold cross2 at hcr_i; linarith
      have extract_third : ∀ g ∈ F_phys, C.Q[i] ∈ g → C.Q[nextFin i] ∈ g →
          ∃ w : Pt, C.Q[i] ≠ w ∧ C.Q[nextFin i] ≠ w ∧ g = {C.Q[i], C.Q[nextFin i], w} ∧ 0 < cross2 C.Q[i] C.Q[nextFin i] w := by
        intro g hg hga hgb
        have hrem : (g \ ({C.Q[i], C.Q[nextFin i]} : Finset Pt)).card = 1 := by
          have hsub : ({C.Q[i], C.Q[nextFin i]} : Finset Pt) ⊆ g := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab, K_phys.faces_card g hg]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem
        have hw_mem : w ∈ g \ ({C.Q[i], C.Q[nextFin i]} : Finset Pt) := by rw [hw_eq]; simp
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
        have hgeq : g = {C.Q[i], C.Q[nextFin i], w} := by
          ext x; constructor
          · intro hx
            by_cases h1 : x = C.Q[i]; subst h1; simp
            by_cases h2 : x = C.Q[nextFin i]; subst h2; simp
            have : x ∈ g \ ({C.Q[i], C.Q[nextFin i]} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩⟩
            rw [hw_eq, Finset.mem_singleton] at this; subst this; simp
          · intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact hga | exact hgb | exact hw_mem.1
        exact ⟨w, Ne.symm hw_mem.2.1, Ne.symm hw_mem.2.2, hgeq, hbdry_face_ccw i w (hgeq ▸ hg)⟩
      obtain ⟨w₁, ha1, hb1, rfl, hc1⟩ := extract_third f hf_phys ha hb
      obtain ⟨w₂, ha2, hb2, rfl, hc2⟩ := extract_third f₀ hf₀ ha₀ hb₀
      have hopp := disjoint_faceInt_opp_sides hab ha1 hb1 ha2 hb2 (ne_of_gt hc1) (ne_of_gt hc2)
        (K_phys.disj_f_f _ hf_phys _ hf₀ hne)
      nlinarith
    rw [edgeInc, Finset.eq_singleton_iff_unique_mem.mpr ⟨hf₀_inc, huniq⟩, Finset.card_singleton]
  -- Step 5: Interior edges have `edgeInc = 2`
  have hinc_int : ∀ e ∈ E_phys, e ∉ polyEdgeSet C.Q → edgeInc K_phys e = 2 := by
    intro e he hnot_bd
    have hle2 : edgeInc K_phys e ≤ 2 := edgeInc_le_two K_phys he
    obtain ⟨he_del, f₁, hf₁, hf₁_inc⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => by subst h; exact K_del.edges_nodiag s(a, a) he_del rfl
      have ha₁ : a ∈ f₁ := hf₁_inc a (Sym2.mem_mk_left a b)
      have hb₁ : b ∈ f₁ := hf₁_inc b (Sym2.mem_mk_right a b)
      have hrem : (f₁ \ ({a, b} : Finset Pt)).card = 1 := by
        have hsub : ({a, b} : Finset Pt) ⊆ f₁ := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab, K_phys.faces_card f₁ hf₁]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem
      have hc_mem : c ∈ f₁ \ ({a, b} : Finset Pt) := by rw [hc_eq]; simp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
      have hf₁_eq : f₁ = {a, b, c} := by
        ext x; constructor
        · intro hx
          by_cases h1 : x = a; subst h1; simp
          by_cases h2 : x = b; subst h2; simp
          have : x ∈ f₁ \ ({a, b} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩
          rw [hc_eq, Finset.mem_singleton] at this; subst this; simp
        · intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact ha₁ | exact hb₁ | exact hc_mem.1
      have hcr1 : cross2 a b c ≠ 0 := K_phys.faces_nondeg a b c (hf₁_eq ▸ hf₁) hab (Ne.symm hc_mem.2.1) (Ne.symm hc_mem.2.2)
      -- WLOG orient `(a, b)` so `cross2 a b c > 0` by checking midpoint `m` stepping to opposite side of `c`
      set m : Pt := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      have hm_open : m ∈ openSeg a b := ⟨1 / 2, by norm_num, by norm_num, by dsimp only [m]; norm_num⟩
      have hm_star : m ∈ starRegion C.M C.Q := hF_closed_in f₁ hf₁ (by
        rw [hf₁_eq]; exact mem_closedTri_triple.mpr ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num, by simp [m]⟩)
      have hm_not_v : ∀ i : Fin C.Q.length, m ≠ C.Q[i] := fun i heq =>
        K_del.disj_v_e C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem _))) s(a, b) he_del (heq ▸ hm_open)
      have hm_not_e : ∀ i : Fin C.Q.length, m ∉ openSeg C.Q[i] C.Q[nextFin i] := fun i hseg => by
        have hne_e : s(a, b) ≠ s(C.Q[i], C.Q[nextFin i]) := fun heq =>
          hnot_bd (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact Set.disjoint_left.mp (K_del.disj_e_e s(a, b) he_del s(C.Q[i], C.Q[nextFin i])
          (hbd_in (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hne_e) hm_open hseg
      -- Choose `q₀` strictly on the opposite side of `ab` from `c` and avoiding lines `(m, v)` for `v ∈ C.V`:
      let p₁ := m + (m - c)
      let p₂ := m + (2 : ℝ) • (m - c)
      let p₃ := m + (m - c) + (b - a)
      have hcr_opp : cross2 p₁ p₂ p₃ ≠ 0 := by
        have hcalc : cross2 p₁ p₂ p₃ = cross2 a b c := by
          dsimp only [p₁, p₂, p₃, m]; unfold cross2
          change (((m 0 + 2 * (m 0 - c 0)) - (m 0 + (m 0 - c 0))) * ((m 1 + (m 1 - c 1) + (b 1 - a 1)) - (m 1 + (m 1 - c 1))) -
            ((m 1 + 2 * (m 1 - c 1)) - (m 1 + (m 1 - c 1))) * ((m 0 + (m 0 - c 0) + (b 0 - a 0)) - (m 0 + (m 0 - c 0)))) = _
          simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hcalc]; exact hcr1
      let badE : Finset (Pt × Pt) := C.V.image (fun v => (m, v))
      have hbadE : ∀ p ∈ badE, p.1 ≠ p.2 := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
        intro heq; dsimp only at heq; exact K_del.disj_v_e v hv s(a, b) he_del (heq ▸ hm_open)
      obtain ⟨q₀, hq₀_int, hq₀_ne, hq₀_av⟩ :=
        exists_avoid_lines_in_faceInt hcr_opp {m} badE hbadE
      have hq₀_opp : cross2 a b c * cross2 a b q₀ < 0 := by
        have hp12 : p₁ ≠ p₂ := fun h => hcr_opp (by rw [h]; unfold cross2; ring)
        have hp13 : p₁ ≠ p₃ := fun h => hcr_opp (by rw [h]; unfold cross2; ring)
        have hp23 : p₂ ≠ p₃ := fun h => hcr_opp (by rw [h]; unfold cross2; ring)
        rcases (mem_faceInt_triple hp12 hp13 hp23).mp hq₀_int with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
        have hval : cross2 a b (u • p₁ + v • p₂ + w • p₃) = -(u + 2 * v + w) * cross2 a b c := by
          dsimp only [p₁, p₂, p₃, m]; unfold cross2
          change (b 0 - a 0) * ((u * ((1 / 2 * a 1 + 1 / 2 * b 1) + ((1 / 2 * a 1 + 1 / 2 * b 1) - c 1)) +
            v * ((1 / 2 * a 1 + 1 / 2 * b 1) + 2 * ((1 / 2 * a 1 + 1 / 2 * b 1) - c 1)) +
            w * ((1 / 2 * a 1 + 1 / 2 * b 1) + ((1 / 2 * a 1 + 1 / 2 * b 1) - c 1) + (b 1 - a 1))) - a 1) -
            (b 1 - a 1) * ((u * ((1 / 2 * a 0 + 1 / 2 * b 0) + ((1 / 2 * a 0 + 1 / 2 * b 0) - c 0)) +
            v * ((1 / 2 * a 0 + 1 / 2 * b 0) + 2 * ((1 / 2 * a 0 + 1 / 2 * b 0) - c 0)) +
            w * ((1 / 2 * a 0 + 1 / 2 * b 0) + ((1 / 2 * a 0 + 1 / 2 * b 0) - c 0) + (b 0 - a 0))) - a 0) = _
          linear_combination (b 0 * a 1 - a 0 * b 1) * hs
        rw [hval]
        have hpos_sq : 0 < (cross2 a b c) ^ 2 := sq_pos_of_ne_zero hcr1
        nlinarith
      obtain ⟨δ₀, hδ0, hstep⟩ := starRegion_step_away_from_bdry C.hstar hm_star hm_not_v hm_not_e (q₀ - m)
      set y₀ := m + δ₀ • (q₀ - m)
      have hy₀_star : y₀ ∈ starRegion C.M C.Q := hstep δ₀ hδ0 le_rfl
      have hy₀_ne : y₀ ≠ m := fun h => by
        have h0 : δ₀ • (q₀ - m) = 0 := by
          have := sub_eq_zero.mpr h; simpa [y₀] using this
        exact Finset.notMem_singleton.mp hq₀_ne (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (ne_of_gt hδ0)))
      have hy₀_av : ∀ v ∈ C.V, v ≠ m → cross2 m v y₀ ≠ 0 := fun v hv _ h0 => by
        have hsc : cross2 m v y₀ = δ₀ * cross2 m v q₀ := by
          dsimp only [y₀]; unfold cross2
          change (v 0 - m 0) * ((m 1 + δ₀ * (q₀ 1 - m 1)) - m 1) - (v 1 - m 1) * ((m 0 + δ₀ * (q₀ 0 - m 0)) - m 0) = _
          ring
        rw [hsc] at h0
        exact hq₀_av (m, v) (Finset.mem_image_of_mem _ hv) ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hδ0))
      obtain ⟨f₂, hf₂_del, hmf₂, hinf⟩ := segment_hits_faceInt_eventually K_del
        (hstar_sub_hull hm_star) (hstar_sub_hull hy₀_star) hy₀_ne hy₀_av
      obtain ⟨n, _, hn_int⟩ := hinf 0
      set ε := 1 / ((n : ℝ) + 2)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hzn_eq : (1 - ε) • m + ε • y₀ = m + (ε * δ₀) • (q₀ - m) := by
        dsimp only [y₀]; apply pt_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hzn_star : (1 - ε) • m + ε • y₀ ∈ starRegion C.M C.Q := by
        rw [hzn_eq]; exact hstep (ε * δ₀) (mul_pos hε0 hδ0) (by nlinarith)
      have hf₂ : f₂ ∈ F_phys := Finset.mem_filter.mpr ⟨hf₂_del, _, hn_int, hzn_star⟩
      have ⟨ha₂, hb₂⟩ := edge_mem_face_of_midpoint_mem K_del.toPlanarComplex he_del hf₂_del hmf₂
      have hf₂_ne : f₂ ≠ f₁ := by
        intro heq; subst heq; rw [hf₁_eq] at hn_int
        have hzn_opp : cross2 a b c * cross2 a b ((1 - ε) • m + ε • y₀) < 0 := by
          have hcalc : cross2 a b ((1 - ε) • m + ε • y₀) = (ε * δ₀) * cross2 a b q₀ := by
            rw [hzn_eq]; unfold cross2
            change (b 0 - a 0) * ((m 1 + (ε * δ₀) * (q₀ 1 - m 1)) - a 1) -
              (b 1 - a 1) * ((m 0 + (ε * δ₀) * (q₀ 0 - m 0)) - a 0) = _
            simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hcalc]; nlinarith [mul_pos hε0 hδ0]
        rcases (mem_faceInt_triple hab (Ne.symm hc_mem.2.1) (Ne.symm hc_mem.2.2)).mp hn_int with ⟨u, v, w, _, _, hw, hs, hzeq⟩
        have hsame : cross2 a b ((1 - ε) • m + ε • y₀) = w * cross2 a b c := by
          rw [hzeq]; unfold cross2
          change (b 0 - a 0) * ((u * a 1 + v * b 1 + w * c 1) - a 1) -
            (b 1 - a 1) * ((u * a 0 + v * b 0 + w * c 0) - a 0) = _
          linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hs
        rw [hsame] at hzn_opp
        have hsq : 0 < (cross2 a b c) ^ 2 := sq_pos_of_ne_zero hcr1
        nlinarith
      have hpair_sub : ({f₁, f₂} : Finset (Finset Pt)) ⊆ incFaces K_phys s(a, b) := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hf₁, hf₁_inc⟩
        · exact Finset.mem_filter.mpr ⟨hf₂, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩
      have hge2 : 2 ≤ edgeInc K_phys s(a, b) := by
        rw [← Finset.card_pair hf₂_ne.symm]; exact Finset.card_le_card hpair_sub
      omega
  have hinc_12 : ∀ e ∈ E_phys, edgeInc K_phys e = 1 ∨ edgeInc K_phys e = 2 := fun e he => by
    by_cases hb : e ∈ polyEdgeSet C.Q
    · left; rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩; exact hinc_bdry i
    · right; exact hinc_int e he hb
  have hbdry_eq : K_phys.edges.filter (fun e => edgeInc K_phys e = 1) = polyEdgeSet C.Q := by
    ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, h1⟩; by_contra hnot; have := hinc_int e he hnot; omega
    · intro hb; refine ⟨hbdry_sub hb, ?_⟩; rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩; exact hinc_bdry i
  -- Step 6: Green's theorem (`∑ f ∈ F_phys, faceNormArea f = 4 * polySignedArea C.Q / √3`)
  have harea_eq : ∑ f ∈ F_phys, faceNormArea f = 4 * polySignedArea C.Q / Real.sqrt 3 :=
    physical_area_eq C K_phys hbdry_sub hinc_bdry hbdry_face_ccw hinc_int
  -- Step 7: Local Delaunay on `K_phys`
  have hlocal_del : IsLocallyDelaunay K_phys := fun a b c d he hf1 hf2 hc hd =>
    hdel.local_del a b c d (hE_sub he) (hF_sub hf1) (hF_sub hf2) hc hd
  -- Step 8: Davis's circumradius theorem (`faceCircumradius f < 1` for every `f ∈ F_phys`)
  have hcircum_lt_one : ∀ f ∈ F_phys, faceCircumradius f < 1 :=
    physical_circum_lt_one C K_phys K_del hdel hF_sub hinc_int hlocal_del
  -- Step 9: Every physical face satisfies `1 ≤ faceNormArea f`
  have hnormArea_ge_one : ∀ f ∈ F_phys, 1 ≤ faceNormArea f := by
    intro f hf
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (K_phys.faces_card f hf)
    have hcr := K_phys.faces_nondeg a b c hf hab hac hbc
    have hR := hcircum_lt_one {a, b, c} hf
    rw [faceCircumradius_triple hab hac hbc] at hR
    rw [faceNormArea_triple hab hac hbc]
    exact normArea_ge_one_of_circumradius_lt_one hcr
      (C.hsep (K_phys.faces_sub _ hf (by simp)) (K_phys.faces_sub _ hf (by simp)) hab)
      (C.hsep (K_phys.faces_sub _ hf (by simp)) (K_phys.faces_sub _ hf (by simp)) hbc)
      (C.hsep (K_phys.faces_sub _ hf (by simp)) (K_phys.faces_sub _ hf (by simp)) hac.symm) hR
  exact {
    K := K_phys, K_del := K_del, hdel := hdel, hfaces_sub := hF_sub, hedges_sub := hE_sub
    hbdry_sub := hbdry_sub, hface_in_star := hF_closed_in, hcovers := hcovers
    hinc_bdry := hinc_bdry, hbdry_face_ccw := hbdry_face_ccw, hinc_int := hinc_int
    hinc_one_or_two := hinc_12, hbdry_eq := hbdry_eq, harea_eq := harea_eq
    hlocal_del := hlocal_del, hcircum_lt_one := hcircum_lt_one, hnormArea_ge_one := hnormArea_ge_one
  }

end Conjectures.ArxivProblems.TriangularMinusOneAux
