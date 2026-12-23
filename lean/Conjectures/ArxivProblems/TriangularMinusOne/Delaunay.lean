import Conjectures.ArxivProblems.TriangularMinusOne.DelaunayBase

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Delaunay diagonal flips, global empty open circumdisk theorem, existence of Delaunay
triangulations (`exists_delaunay_of_convexHullTri`), and the empty-disk edge criterion
(`empty_disk_edge_in_delaunay`, `known:del`) for Section 2 of G. Wang, J. Yue, and
X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

private lemma edge_in_triple_iff {u v x y z : Pt} (huv : u ≠ v) :
    (∀ w ∈ s(u, v), w ∈ ({x, y, z} : Finset Pt)) ↔
      s(u, v) = s(x, y) ∨ s(u, v) = s(x, z) ∨ s(u, v) = s(y, z) := by
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | exact absurd rfl huv | tauto
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> tauto

private lemma cross2_seg_affine (x₀ v P Q : Pt) (x y t : ℝ) :
    cross2 P Q ((1 - ((1 - t) * x + t * y)) • x₀ + ((1 - t) * x + t * y) • v) =
      (1 - t) * cross2 P Q ((1 - x) • x₀ + x • v) + t * cross2 P Q ((1 - y) • x₀ + y • v) := by
  unfold cross2
  have h0 : ∀ s : ℝ, ((1 - s) • x₀ + s • v) 0 = (1 - s) * x₀ 0 + s * v 0 := fun _ => rfl
  have h1 : ∀ s : ℝ, ((1 - s) • x₀ + s • v) 1 = (1 - s) * x₀ 1 + s * v 1 := fun _ => rfl
  rw [h0, h1, h0, h1, h0, h1]
  ring

private lemma triple_swap_bc (a b c : Pt) : ({a, b, c} : Finset Pt) = {a, c, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triple_swap_ab (a b c : Pt) : ({a, b, c} : Finset Pt) = {b, a, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triple_cyc_bca (a b c : Pt) : ({a, b, c} : Finset Pt) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triple_cyc_cab (a b c : Pt) : ({a, b, c} : Finset Pt) = {c, a, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

set_option maxHeartbeats 800000 in
/-- Performing a single Delaunay diagonal flip `s(a, b) ↦ s(c, d)` on a `ConvexHullTri V`
when `inCircleDet a b c d > 0` produces a new `ConvexHullTri V` with strictly smaller total
`faceLift` energy! -/
lemma convexHullTri_flip_strict_decrease {V : Finset Pt} (K : ConvexHullTri V)
    {a b c d : Pt} (he : s(a, b) ∈ K.edges)
    (hf1 : ({a, b, c} : Finset Pt) ∈ K.faces) (hf2 : ({a, b, d} : Finset Pt) ∈ K.faces)
    (hc : 0 < cross2 a b c) (hd : cross2 a b d < 0) (hdet : 0 < inCircleDet a b c d) :
    ∃ K' : ConvexHullTri V,
      ∑ f ∈ K'.faces, faceLift f < ∑ f ∈ K.faces, faceLift f := by
  have ⟨hcda, hcdb⟩ := convex_quad_of_inCircleDet_pos hc hd hdet
  have hab : a ≠ b := fun h => by subst h; unfold cross2 at hc; linarith
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hc; linarith
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hc; linarith
  have had : a ≠ d := fun h => by subst h; unfold cross2 at hd; linarith
  have hbd : b ≠ d := fun h => by subst h; unfold cross2 at hd; linarith
  have hcd : c ≠ d := fun h => by subst h; unfold cross2 at hcda; linarith
  have hf12 : ({a, b, c} : Finset Pt) ≠ {a, b, d} := by
    intro h
    have hc_in : c ∈ ({a, b, d} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
    rcases hc_in with rfl | rfl | rfl <;> [exact hac rfl; exact hbc rfl; exact hcd rfl]
  have hpart := openTri_quad_union_eq hc hd hcda hcdb
  have hclosed := closedTri_quad_union_eq hc hd hcda hcdb
  have hopen_disj_sub : ∀ {S : Set Pt},
      Disjoint S (faceInt {a, b, c}) → Disjoint S (faceInt {a, b, d}) → Disjoint S (openSeg a b) →
      Disjoint S (faceInt {a, c, d}) ∧ Disjoint S (faceInt {b, c, d}) ∧ Disjoint S (openSeg c d) := by
    intro S h1 h2 h3
    have hall : Disjoint S (faceInt {a, b, c} ∪ faceInt {a, b, d} ∪ openSeg a b) :=
      (h1.union_right h2).union_right h3
    rw [hpart] at hall
    exact ⟨hall.mono_right (fun _ hx => Or.inl (Or.inl hx)),
      hall.mono_right (fun _ hx => Or.inl (Or.inr hx)),
      hall.mono_right (fun _ hx => Or.inr hx)⟩
  -- Check that s(c, d) ∉ K.edges: openSeg c d meets openSeg a b!
  have hCD_not_e : s(c, d) ∉ K.edges := by
    intro hmem
    have hdisj := K.disj_e_e s(c, d) hmem s(a, b) he (by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hac rfl; exact hbc rfl])
    -- Intersection point of segments ab and cd lies in both openSeg a b and openSeg c d!
    set D := cross2 a b c - cross2 a b d
    have hD_pos : 0 < D := by dsimp only [D]; linarith
    set t := (-cross2 c d a) / D
    set s := cross2 a b c / D
    have harea : cross2 a b c - cross2 a b d = cross2 c d b - cross2 c d a := by unfold cross2; ring
    have ht0 : 0 < t := div_pos (by linarith) hD_pos
    have ht1 : t < 1 := by dsimp only [t, D]; rw [div_lt_one hD_pos]; linarith
    have hs0 : 0 < s := div_pos hc hD_pos
    have hs1 : s < 1 := by dsimp only [s, D]; rw [div_lt_one hD_pos]; linarith
    set p := (1 - t) • a + t • b
    have hp_ab : p ∈ openSeg a b := ⟨t, ht0, ht1, rfl⟩
    have hp_cd : p ∈ openSeg c d := by
      refine ⟨s, hs0, hs1, ?_⟩
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      apply pt_ext
      · change (1 - t) * a 0 + t * b 0 = (1 - s) * c 0 + s * d 0
        dsimp only [t, s]; field_simp [hD_ne]; dsimp only [D]; unfold cross2; ring
      · change (1 - t) * a 1 + t * b 1 = (1 - s) * c 1 + s * d 1
        dsimp only [t, s]; field_simp [hD_ne]; dsimp only [D]; unfold cross2; ring
    exact Set.disjoint_left.mp hdisj hp_cd hp_ab
  -- Also neither {a, c, d} nor {b, c, d} is in K.faces (since s(c, d) ∉ K.edges)
  have hACD_not_f : ({a, c, d} : Finset Pt) ∉ K.faces := fun h =>
    hCD_not_e (K.faces_edges _ h c (by simp) d (by simp) hcd)
  have hBCD_not_f : ({b, c, d} : Finset Pt) ∉ K.faces := fun h =>
    hCD_not_e (K.faces_edges _ h c (by simp) d (by simp) hcd)
  -- The ONLY faces incident to s(a, b) are {a, b, c} and {a, b, d}:
  have hinc_pair : incFaces K.toPlanarComplex s(a, b) = {{a, b, c}, {a, b, d}} := by
    have hsub : ({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)) ⊆
        incFaces K.toPlanarComplex s(a, b) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨by assumption, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
    have hle := edgeInc_le_two K.toPlanarComplex he
    have hcard2 : ({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).card = 2 :=
      Finset.card_pair hf12
    exact (Finset.eq_of_subset_of_card_le hsub (by unfold edgeInc at hle; omega)).symm
  -- Pairwise disjointness among the 3 new open cells:
  have hdisj_CD_ACD : Disjoint (openSeg c d) (faceInt {a, c, d}) := by
    rw [Set.disjoint_left]; rintro p ⟨t, _, _, rfl⟩ hp
    have h1 : faceInt ({a, c, d} : Finset Pt) = faceInt ({d, c, a} : Finset Pt) := by
      congr 1; ext x; simp; tauto
    rw [h1, mem_faceInt_iff_cross2 (by unfold cross2 at hcda ⊢; linarith)] at hp
    have h0 : cross2 d c ((1 - t) • c + t • d) = 0 := by
      unfold cross2
      change (c 0 - d 0) * (((1 - t) * c 1 + t * d 1) - d 1) -
        (c 1 - d 1) * (((1 - t) * c 0 + t * d 0) - d 0) = 0; ring
    linarith [hp.2.2]
  have hdisj_CD_BCD : Disjoint (openSeg c d) (faceInt {b, c, d}) := by
    rw [Set.disjoint_left]; rintro p ⟨t, _, _, rfl⟩ hp
    have h1 : faceInt ({b, c, d} : Finset Pt) = faceInt ({c, d, b} : Finset Pt) := by
      congr 1; ext x; simp; tauto
    rw [h1, mem_faceInt_iff_cross2 hcdb] at hp
    have h0 : cross2 c d ((1 - t) • c + t • d) = 0 := by
      unfold cross2
      change (d 0 - c 0) * (((1 - t) * c 1 + t * d 1) - c 1) -
        (d 1 - c 1) * (((1 - t) * c 0 + t * d 0) - c 0) = 0; ring
    linarith [hp.2.2]
  have hdisj_ACD_BCD : Disjoint (faceInt {a, c, d}) (faceInt {b, c, d}) := by
    rw [Set.disjoint_left]; intro p hp1 hp2
    have h1 : faceInt ({a, c, d} : Finset Pt) = faceInt ({d, c, a} : Finset Pt) := by
      congr 1; ext x; simp; tauto
    have h2 : faceInt ({b, c, d} : Finset Pt) = faceInt ({c, d, b} : Finset Pt) := by
      congr 1; ext x; simp; tauto
    rw [h1, mem_faceInt_iff_cross2 (by unfold cross2 at hcda ⊢; linarith)] at hp1
    rw [h2, mem_faceInt_iff_cross2 hcdb] at hp2
    have hsym : cross2 d c p = -cross2 c d p := by unfold cross2; ring
    linarith [hp1.2.2, hp2.2.2]
  -- Construct K' by replacing edge s(a,b) with s(c,d) and faces {a,b,c},{a,b,d} with {a,c,d},{b,c,d}
  have hAC_e : s(a, c) ∈ K.edges := K.faces_edges _ hf1 a (by simp) c (by simp) hac
  have hBC_e : s(b, c) ∈ K.edges := K.faces_edges _ hf1 b (by simp) c (by simp) hbc
  have hAD_e : s(a, d) ∈ K.edges := K.faces_edges _ hf2 a (by simp) d (by simp) had
  have hBD_e : s(b, d) ∈ K.edges := K.faces_edges _ hf2 b (by simp) d (by simp) hbd
  have hne_AB_AC : s(a, b) ≠ s(a, c) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hbc h; exact hac h]
  have hne_AB_BC : s(a, b) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact hac h]
  have hne_AB_AD : s(a, b) ≠ s(a, d) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hbd h; exact had h]
  have hne_AB_BD : s(a, b) ≠ s(b, d) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact had h]
  have hcr_perm : ∀ {x y z x' y' z' : Pt}, ({x, y, z} : Finset Pt) = {x', y', z'} →
      x ≠ y → x ≠ z → y ≠ z → x' ≠ y' → x' ≠ z' → y' ≠ z' →
      cross2 x' y' z' ≠ 0 → cross2 x y z ≠ 0 := by
    intro x y z x' y' z' h he1 he2 he3 h1 h2 h3 hnz
    have hx : x ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hy : y ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hz : z ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | exact absurd rfl he1 | exact absurd rfl he2 | exact absurd rfl he3
            | (intro h0; apply hnz; unfold cross2 at h0 ⊢; linarith)
  set F_rem := (K.faces.erase {a, b, c}).erase {a, b, d}
  set E_rem := K.edges.erase s(a, b)
  let K0 : PlanarComplex V :=
    { edges := insert s(c, d) E_rem
      faces := insert {a, c, d} (insert {b, c, d} F_rem)
      edges_sub := fun e he' => by
        rcases Finset.mem_insert.mp he' with rfl | he''
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl
          · exact K.faces_sub _ hf1 (by simp)
          · exact K.faces_sub _ hf2 (by simp)
        · exact K.edges_sub e (Finset.mem_of_mem_erase he'')
      edges_nodiag := fun e he' => by
        rcases Finset.mem_insert.mp he' with rfl | he''
        · exact hcd
        · exact K.edges_nodiag e (Finset.mem_of_mem_erase he'')
      faces_card := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | hg1
        · rw [Finset.card_insert_of_notMem (by simp [hac, had]),
              Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
        · rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]),
                Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
          · exact K.faces_card g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
      faces_sub := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | hg1
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact K.faces_sub _ hf1 (by simp)
          · exact K.faces_sub _ hf1 (by simp)
          · exact K.faces_sub _ hf2 (by simp)
        · rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact K.faces_sub _ hf1 (by simp)
            · exact K.faces_sub _ hf1 (by simp)
            · exact K.faces_sub _ hf2 (by simp)
          · exact K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
      faces_edges := fun g hg u hu v hv huv => by
        rcases Finset.mem_insert.mp hg with rfl | hg1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AD.symm, hAD_e⟩)
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩)
          · exact absurd rfl huv
          · exact Finset.mem_insert_self _ _
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AD.symm, hAD_e⟩)
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · exact absurd rfl huv
        · rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BD.symm, hBD_e⟩)
            · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩)
            · exact absurd rfl huv
            · exact Finset.mem_insert_self _ _
            · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BD.symm, hBD_e⟩)
            · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_self _ _
            · exact absurd rfl huv
          · have hgK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2)
            refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, K.faces_edges g hgK u hu v hv huv⟩)
            intro heq
            have hg_inc : g ∈ incFaces K.toPlanarComplex s(a, b) := Finset.mem_filter.mpr
              ⟨hgK, fun w hw => by rw [← heq, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
            rw [hinc_pair, Finset.mem_insert, Finset.mem_singleton] at hg_inc
            rcases hg_inc with rfl | rfl
            · exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg2)) rfl
            · exact (Finset.ne_of_mem_erase hg2) rfl
      faces_nondeg := fun x y z hg hxy hxz hyz => by
        rcases Finset.mem_insert.mp hg with heq | hg1
        · exact hcr_perm heq hxy hxz hyz hac had hcd (by unfold cross2 at hcda ⊢; linarith)
        · rcases Finset.mem_insert.mp hg1 with heq | hg2
          · exact hcr_perm heq hxy hxz hyz hbc hbd hcd (by unfold cross2 at hcdb ⊢; linarith)
          · exact K.faces_nondeg x y z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2)) hxy hxz hyz
      disj_v_e := fun v hv e' he' => by
        rcases Finset.mem_insert.mp he' with rfl | he''
        · intro hmem
          have hold : v ∈ faceInt {a, b, c} ∪ faceInt {a, b, d} ∪ openSeg a b := by
            rw [hpart]; right; exact hmem
          rcases hold with (h1 | h2) | h3
          · exact K.disj_v_f v hv _ hf1 h1
          · exact K.disj_v_f v hv _ hf2 h2
          · exact K.disj_v_e v hv s(a, b) he h3
        · exact K.disj_v_e v hv e' (Finset.mem_of_mem_erase he'')
      disj_v_f := fun v hv g hg => by
        rcases Finset.mem_insert.mp hg with rfl | hg1
        · intro hmem
          have hold : v ∈ faceInt {a, b, c} ∪ faceInt {a, b, d} ∪ openSeg a b := by
            rw [hpart]; left; left; exact hmem
          rcases hold with (h1 | h2) | h3
          · exact K.disj_v_f v hv _ hf1 h1
          · exact K.disj_v_f v hv _ hf2 h2
          · exact K.disj_v_e v hv s(a, b) he h3
        · rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · intro hmem
            have hold : v ∈ faceInt {a, b, c} ∪ faceInt {a, b, d} ∪ openSeg a b := by
              rw [hpart]; left; right; exact hmem
            rcases hold with (h1 | h2) | h3
            · exact K.disj_v_f v hv _ hf1 h1
            · exact K.disj_v_f v hv _ hf2 h2
            · exact K.disj_v_e v hv s(a, b) he h3
          · exact K.disj_v_f v hv g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
      disj_e_e := fun e₁ h1 e₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact (hopen_disj_sub (K.disj_e_f e₂ (Finset.mem_of_mem_erase h2') _ hf1)
            (K.disj_e_f e₂ (Finset.mem_of_mem_erase h2') _ hf2)
            (K.disj_e_e e₂ (Finset.mem_of_mem_erase h2') s(a, b) he (Finset.ne_of_mem_erase h2'))).2.2.symm
        · exact (hopen_disj_sub (K.disj_e_f e₁ (Finset.mem_of_mem_erase h1') _ hf1)
            (K.disj_e_f e₁ (Finset.mem_of_mem_erase h1') _ hf2)
            (K.disj_e_e e₁ (Finset.mem_of_mem_erase h1') s(a, b) he (Finset.ne_of_mem_erase h1'))).2.2
        · exact K.disj_e_e e₁ (Finset.mem_of_mem_erase h1') e₂ (Finset.mem_of_mem_erase h2') hne
      disj_e_f := fun e' he' g hg => by
        rcases Finset.mem_insert.mp he' with rfl | he''
        · rcases Finset.mem_insert.mp hg with rfl | hg1
          · exact hdisj_CD_ACD
          · rcases Finset.mem_insert.mp hg1 with rfl | hg2
            · exact hdisj_CD_BCD
            · exact (hopen_disj_sub
                (K.disj_f_f g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2)) _ hf1
                  (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg2)))
                (K.disj_f_f g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2)) _ hf2
                  (Finset.ne_of_mem_erase hg2))
                (K.disj_e_f s(a, b) he g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))).symm).2.2.symm
        · rcases Finset.mem_insert.mp hg with rfl | hg1
          · exact (hopen_disj_sub (K.disj_e_f e' (Finset.mem_of_mem_erase he'') _ hf1)
              (K.disj_e_f e' (Finset.mem_of_mem_erase he'') _ hf2)
              (K.disj_e_e e' (Finset.mem_of_mem_erase he'') s(a, b) he (Finset.ne_of_mem_erase he''))).1
          · rcases Finset.mem_insert.mp hg1 with rfl | hg2
            · exact (hopen_disj_sub (K.disj_e_f e' (Finset.mem_of_mem_erase he'') _ hf1)
                (K.disj_e_f e' (Finset.mem_of_mem_erase he'') _ hf2)
                (K.disj_e_e e' (Finset.mem_of_mem_erase he'') s(a, b) he (Finset.ne_of_mem_erase he''))).2.1
            · exact K.disj_e_f e' (Finset.mem_of_mem_erase he'') g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
      disj_f_f := fun g₁ h1 g₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact hdisj_ACD_BCD
          · exact (hopen_disj_sub
              (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) _ hf1
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h2b)))
              (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) _ hf2
                (Finset.ne_of_mem_erase h2b))
              (K.disj_e_f s(a, b) he g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b))).symm).1.symm
        · rcases Finset.mem_insert.mp h1a with rfl | h1b
          · exact hdisj_ACD_BCD.symm
          · exact (hopen_disj_sub
              (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b)) _ hf1
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h1b)))
              (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b)) _ hf2
                (Finset.ne_of_mem_erase h1b))
              (K.disj_e_f s(a, b) he g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b))).symm).1
        · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact absurd rfl hne
          · exact (hopen_disj_sub
              (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) _ hf1
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h2b)))
              (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) _ hf2
                (Finset.ne_of_mem_erase h2b))
              (K.disj_e_f s(a, b) he g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b))).symm).2.1.symm
          · exact (hopen_disj_sub
              (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b)) _ hf1
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h1b)))
              (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b)) _ hf2
                (Finset.ne_of_mem_erase h1b))
              (K.disj_e_f s(a, b) he g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b))).symm).2.1
          · exact K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b))
              g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) hne }
  -- Check covering and edge incidences of K0:
  have hcov : ∀ x ∈ convexHull ℝ (V : Set Pt), ∃ f ∈ K0.faces, x ∈ closedTri f := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := K.covers x hx
    by_cases h1 : f = {a, b, c}
    · subst h1
      have hu : x ∈ closedTri ({a, c, d} : Finset Pt) ∪ closedTri ({b, c, d} : Finset Pt) := by
        rw [← hclosed]; exact Or.inl hxf
      rcases hu with hA | hB
      · exact ⟨{a, c, d}, Finset.mem_insert_self _ _, hA⟩
      · exact ⟨{b, c, d}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hB⟩
    · by_cases h2 : f = {a, b, d}
      · subst h2
        have hu : x ∈ closedTri ({a, c, d} : Finset Pt) ∪ closedTri ({b, c, d} : Finset Pt) := by
          rw [← hclosed]; exact Or.inr hxf
        rcases hu with hA | hB
        · exact ⟨{a, c, d}, Finset.mem_insert_self _ _, hA⟩
        · exact ⟨{b, c, d}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hB⟩
      · exact ⟨f, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hf⟩⟩)), hxf⟩
  have hACD_ne_BCD : ({a, c, d} : Finset Pt) ≠ {b, c, d} := by
    intro h
    have ha_in : a ∈ ({b, c, d} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
    rcases ha_in with rfl | rfl | rfl <;> [exact hab rfl; exact hac rfl; exact had rfl]
  have hinc : ∀ e' ∈ K0.edges, edgeInc K0 e' = 1 ∨ edgeInc K0 e' = 2 := by
    intro e' he'
    have h_in : ∀ x y z : Pt, (∀ v ∈ e', v ∈ ({x, y, z} : Finset Pt)) ↔
        e' = s(x, y) ∨ e' = s(x, z) ∨ e' = s(y, z) := by
      intro x y z
      induction e' using Sym2.ind with
      | _ u v =>
        exact edge_in_triple_iff (fun h => K0.edges_nodiag s(u, v) he' (by subst h; rfl))
    rcases Finset.mem_insert.mp he' with rfl | he''
    · right
      have hinc_cd : incFaces K0 s(c, d) = {{a, c, d}, {b, c, d}} := by
        ext g; simp only [incFaces, K0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | hg2, hall⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; exact hCD_not_e (K.faces_edges g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
              c (hall c (Sym2.mem_mk_left c d)) d (hall d (Sym2.mem_mk_right c d)) hcd)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          · exact ⟨Or.inr (Or.inl rfl), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
      unfold edgeInc; rw [hinc_cd, Finset.card_pair hACD_ne_BCD]
    · have heK : e' ∈ K.edges := Finset.mem_of_mem_erase he''
      have he_ne_AB : e' ≠ s(a, b) := Finset.ne_of_mem_erase he''
      have he_ne_CD : e' ≠ s(c, d) := fun h => hCD_not_e (h ▸ heK)
      have hfilt_K : incFaces K.toPlanarComplex e' =
          (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g)) ∪
          (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
        ext g; simp only [incFaces, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, F_rem, Finset.mem_erase]
        constructor
        · rintro ⟨hg, h⟩
          by_cases h1 : g = {a, b, c}
          · exact Or.inr ⟨Or.inl h1, h⟩
          · by_cases h2 : g = {a, b, d}
            · exact Or.inr ⟨Or.inr h2, h⟩
            · exact Or.inl ⟨⟨h2, h1, hg⟩, h⟩
        · rintro (⟨⟨_, _, hg⟩, h⟩ | ⟨rfl | rfl, h⟩) <;> exact ⟨by assumption, h⟩
      have hfilt_K0 : incFaces K0 e' =
          (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g)) ∪
          (({({a, c, d} : Finset Pt), {b, c, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
        ext g; simp only [incFaces, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        change (g ∈ insert {a, c, d} (insert {b, c, d} F_rem) ∧ _) ↔ _
        simp only [Finset.mem_insert]; tauto
      have hdisj_K : Disjoint (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g))
          (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
        rw [Finset.disjoint_left]; intro g hg1 hg2
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, F_rem, Finset.mem_erase] at hg1 hg2
        rcases hg2.1 with rfl | rfl <;> [exact hg1.1.2.1 rfl; exact hg1.1.1 rfl]
      have hdisj_K0 : Disjoint (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g))
          (({({a, c, d} : Finset Pt), {b, c, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
        rw [Finset.disjoint_left]; intro g hg1 hg2
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, F_rem, Finset.mem_erase] at hg1 hg2
        rcases hg2.1 with rfl | rfl <;> [exact hACD_not_f hg1.1.2.2; exact hBCD_not_f hg1.1.2.2]
      have hcard_eq : (({({a, c, d} : Finset Pt), {b, c, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)).card =
          (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)).card := by
        by_cases h1 : e' = s(a, c)
        · subst h1
          have hL : (({({a, c, d} : Finset Pt), {b, c, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(a, c), v ∈ g)) = {{a, c, d}} := by
            ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · rfl
              · have ha := h a (Sym2.mem_mk_left a c); simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl | rfl <;> [exact absurd rfl hab; exact absurd rfl hac; exact absurd rfl had]
            · rintro rfl; exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          have hR : (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(a, c), v ∈ g)) = {{a, b, c}} := by
            ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · rfl
              · have hc' := h c (Sym2.mem_mk_right a c); simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
                rcases hc' with rfl | rfl | rfl <;> [exact absurd rfl hac; exact absurd rfl hbc; exact absurd rfl hcd]
            · rintro rfl; exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          rw [hL, hR]; simp
        · by_cases h2 : e' = s(b, c)
          · subst h2
            have hL : (({({a, c, d} : Finset Pt), {b, c, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(b, c), v ∈ g)) = {{b, c, d}} := by
              ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, h⟩
                · have hb' := h b (Sym2.mem_mk_left b c); simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                  rcases hb' with rfl | rfl | rfl <;> [exact absurd rfl hab; exact absurd rfl hbc; exact absurd rfl hbd]
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
            have hR : (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(b, c), v ∈ g)) = {{a, b, c}} := by
              ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, h⟩
                · rfl
                · have hc' := h c (Sym2.mem_mk_right b c); simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
                  rcases hc' with rfl | rfl | rfl <;> [exact absurd rfl hac; exact absurd rfl hbc; exact absurd rfl hcd]
              · rintro rfl; exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
            rw [hL, hR]; simp
          · by_cases h3 : e' = s(a, d)
            · subst h3
              have hL : (({({a, c, d} : Finset Pt), {b, c, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(a, d), v ∈ g)) = {{a, c, d}} := by
                ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · rfl
                  · have ha := h a (Sym2.mem_mk_left a d); simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                    rcases ha with rfl | rfl | rfl <;> [exact absurd rfl hab; exact absurd rfl hac; exact absurd rfl had]
                · rintro rfl; exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
              have hR : (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(a, d), v ∈ g)) = {{a, b, d}} := by
                ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · have hd' := h d (Sym2.mem_mk_right a d); simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
                    rcases hd' with rfl | rfl | rfl <;> [exact absurd rfl had; exact absurd rfl hbd; exact absurd rfl hcd]
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
              rw [hL, hR]; simp
            · by_cases h4 : e' = s(b, d)
              · subst h4
                have hL : (({({a, c, d} : Finset Pt), {b, c, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(b, d), v ∈ g)) = {{b, c, d}} := by
                  ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, h⟩
                    · have hb' := h b (Sym2.mem_mk_left b d); simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                      rcases hb' with rfl | rfl | rfl <;> [exact absurd rfl hab; exact absurd rfl hbc; exact absurd rfl hbd]
                    · rfl
                  · rintro rfl; exact ⟨Or.inr rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
                have hR : (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(b, d), v ∈ g)) = {{a, b, d}} := by
                  ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, h⟩
                    · have hd' := h d (Sym2.mem_mk_right b d); simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
                      rcases hd' with rfl | rfl | rfl <;> [exact absurd rfl had; exact absurd rfl hbd; exact absurd rfl hcd]
                    · rfl
                  · rintro rfl; exact ⟨Or.inr rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
                rw [hL, hR]; simp
              · have hL : (({({a, c, d} : Finset Pt), {b, c, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) = ∅ := by
                  ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                  rintro (rfl | rfl) hall
                  · rcases (h_in a c d).mp hall with h | h | h <;> first | exact h1 h | exact h3 h | exact he_ne_CD h
                  · rcases (h_in b c d).mp hall with h | h | h <;> first | exact h2 h | exact h4 h | exact he_ne_CD h
                have hR : (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) = ∅ := by
                  ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                  rintro (rfl | rfl) hall
                  · rcases (h_in a b c).mp hall with h | h | h <;> first | exact he_ne_AB h | exact h1 h | exact h2 h
                  · rcases (h_in a b d).mp hall with h | h | h <;> first | exact he_ne_AB h | exact h3 h | exact h4 h
                rw [hL, hR]
      have hinc_eq : edgeInc K0 e' = edgeInc K.toPlanarComplex e' := by
        unfold edgeInc
        rw [hfilt_K0, hfilt_K, Finset.card_union_of_disjoint hdisj_K0,
            Finset.card_union_of_disjoint hdisj_K, hcard_eq]
      rw [hinc_eq]
      exact K.inc_one_or_two e' heK
  refine ⟨⟨K0, hcov, hinc⟩, ?_⟩
  -- Compare total faceLift energy:
  have hACD_not_rem : ({a, c, d} : Finset Pt) ∉ F_rem := fun h =>
    hACD_not_f (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hBCD_not_rem : ({b, c, d} : Finset Pt) ∉ F_rem := fun h =>
    hBCD_not_f (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hsum_K0 : ∑ f ∈ K0.faces, faceLift f =
      faceLift {a, c, d} + faceLift {b, c, d} + ∑ f ∈ F_rem, faceLift f := by
    change ∑ f ∈ insert {a, c, d} (insert {b, c, d} F_rem), faceLift f = _
    rw [Finset.sum_insert (by simp [hACD_ne_BCD, hACD_not_rem]),
        Finset.sum_insert hBCD_not_rem]; ring
  have hsum_K : ∑ f ∈ K.faces, faceLift f =
      faceLift {a, b, c} + faceLift {a, b, d} + ∑ f ∈ F_rem, faceLift f := by
    have h1 := Finset.add_sum_erase K.faces faceLift hf1
    have hf2' : ({a, b, d} : Finset Pt) ∈ K.faces.erase {a, b, c} := Finset.mem_erase.mpr ⟨hf12.symm, hf2⟩
    have h2 := Finset.add_sum_erase (K.faces.erase {a, b, c}) faceLift hf2'
    dsimp only [F_rem]; linarith
  rw [hsum_K0, hsum_K, faceLift_triple hac had hcd, faceLift_triple hbc hbd hcd,
      faceLift_triple hab hac hbc, faceLift_triple hab had hbd]
  have hdrop := triLift_flip_eq_inCircleDet hc hd hcda hcdb
  linarith

/-! ### Local Delaunay implies global empty open circumdisk -/

private lemma exists_generic_ray_start {V : Finset Pt} {a₀ b₀ c₀ v : Pt}
    (hcr₀ : 0 < cross2 a₀ b₀ c₀) :
    ∃ x₀ : Pt, x₀ ∈ faceInt ({a₀, b₀, c₀} : Finset Pt) ∧
      ∀ w ∈ V, w ≠ v → cross2 v w x₀ ≠ 0 := by
  let u₀ : Pt := (1 / 3 : ℝ) • a₀ + (1 / 3 : ℝ) • b₀ + (1 / 3 : ℝ) • c₀
  let d1 : Pt := (1 / 6 : ℝ) • (b₀ - a₀)
  let d2 : Pt := (1 / 6 : ℝ) • (c₀ - a₀)
  have hd_indep : ∀ s : ℝ, ∀ w : Pt, w ≠ v →
      cross2 0 (w - v) (d1 + s • d2) = 0 →
      (cross2 0 (w - v) d2 ≠ 0 ∧ s = -cross2 0 (w - v) d1 / cross2 0 (w - v) d2) := by
    intro s w hw h0
    have hz0 : (0 : Pt) 0 = 0 := rfl
    have hz1 : (0 : Pt) 1 = 0 := rfl
    have hwv0 : (w - v) 0 = w 0 - v 0 := rfl
    have hwv1 : (w - v) 1 = w 1 - v 1 := rfl
    have hlin : cross2 0 (w - v) (d1 + s • d2) = cross2 0 (w - v) d1 + s * cross2 0 (w - v) d2 := by
      have ha0' : (d1 + s • d2) 0 = d1 0 + s * d2 0 := rfl
      have ha1' : (d1 + s • d2) 1 = d1 1 + s * d2 1 := rfl
      unfold cross2
      rw [ha0', ha1', hwv0, hwv1, hz0, hz1]
      ring
    rw [hlin] at h0
    have hd2_ne : cross2 0 (w - v) d2 ≠ 0 := by
      intro hz
      have h1 : cross2 0 (w - v) d1 = 0 := by rw [hz, mul_zero, add_zero] at h0; exact h0
      have hd10 : d1 0 = 1 / 6 * (b₀ 0 - a₀ 0) := rfl
      have hd11 : d1 1 = 1 / 6 * (b₀ 1 - a₀ 1) := rfl
      have hd20 : d2 0 = 1 / 6 * (c₀ 0 - a₀ 0) := rfl
      have hd21 : d2 1 = 1 / 6 * (c₀ 1 - a₀ 1) := rfl
      have hcr_d : cross2 0 d1 d2 = (1 / 36 : ℝ) * cross2 a₀ b₀ c₀ := by
        unfold cross2
        rw [hd10, hd11, hd20, hd21, hz0, hz1]
        ring
      have hdet0 : (w 0 - v 0) * cross2 0 d1 d2 =
          d1 0 * cross2 0 (w - v) d2 - d2 0 * cross2 0 (w - v) d1 := by
        unfold cross2
        rw [hwv0, hwv1, hz0, hz1]
        ring
      have hdet1 : (w 1 - v 1) * cross2 0 d1 d2 =
          d1 1 * cross2 0 (w - v) d2 - d2 1 * cross2 0 (w - v) d1 := by
        unfold cross2
        rw [hwv0, hwv1, hz0, hz1]
        ring
      rw [hz, h1] at hdet0 hdet1
      have hcr_nz : cross2 0 d1 d2 ≠ 0 := by rw [hcr_d]; exact mul_ne_zero (by norm_num) (ne_of_gt hcr₀)
      have hx0 : w 0 - v 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hcr_nz
      have hy0 : w 1 - v 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hcr_nz
      exact hw (pt_ext (by linarith) (by linarith))
    refine ⟨hd2_ne, ?_⟩
    field_simp [hd2_ne]; linarith
  let badS : Finset ℝ := (V.erase v).image (fun w => -cross2 0 (w - v) d1 / cross2 0 (w - v) d2)
  obtain ⟨s, hs_mem, hs_not_bad⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_notMem_finset badS
  let dir : Pt := d1 + s • d2
  have hdir_nz : ∀ w ∈ V.erase v, cross2 0 (w - v) dir ≠ 0 := by
    intro w hw h0
    have hw_ne : w ≠ v := Finset.ne_of_mem_erase hw
    have ⟨_, hseq⟩ := hd_indep s w hw_ne h0
    exact hs_not_bad (Finset.mem_image.mpr ⟨w, hw, hseq.symm⟩)
  let badT : Finset ℝ := (V.erase v).image (fun w => -cross2 v w u₀ / cross2 0 (w - v) dir)
  obtain ⟨t₀, ht₀_mem, ht₀_not_bad⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_notMem_finset badT
  refine ⟨u₀ + t₀ • dir, ?_, ?_⟩
  · have hab₀ : a₀ ≠ b₀ := fun h => by subst h; unfold cross2 at hcr₀; linarith
    have hac₀ : a₀ ≠ c₀ := fun h => by subst h; unfold cross2 at hcr₀; linarith
    have hbc₀ : b₀ ≠ c₀ := fun h => by subst h; unfold cross2 at hcr₀; linarith
    rw [mem_faceInt_triple hab₀ hac₀ hbc₀]
    refine ⟨1 / 3 - t₀ * (1 + s) / 6, 1 / 3 + t₀ / 6, 1 / 3 + t₀ * s / 6,
      by nlinarith only [hs_mem.1, hs_mem.2, ht₀_mem.1, ht₀_mem.2],
      by linarith [ht₀_mem.1],
      by nlinarith only [hs_mem.1, ht₀_mem.1],
      by ring, ?_⟩
    apply pt_ext
    · change (1 / 3 * a₀ 0 + 1 / 3 * b₀ 0 + 1 / 3 * c₀ 0) +
        t₀ * (1 / 6 * (b₀ 0 - a₀ 0) + s * (1 / 6 * (c₀ 0 - a₀ 0))) =
        (1 / 3 - t₀ * (1 + s) / 6) * a₀ 0 + (1 / 3 + t₀ / 6) * b₀ 0 + (1 / 3 + t₀ * s / 6) * c₀ 0
      ring
    · change (1 / 3 * a₀ 1 + 1 / 3 * b₀ 1 + 1 / 3 * c₀ 1) +
        t₀ * (1 / 6 * (b₀ 1 - a₀ 1) + s * (1 / 6 * (c₀ 1 - a₀ 1))) =
        (1 / 3 - t₀ * (1 + s) / 6) * a₀ 1 + (1 / 3 + t₀ / 6) * b₀ 1 + (1 / 3 + t₀ * s / 6) * c₀ 1
      ring
  · intro w hw hwv h0
    have hw_er : w ∈ V.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
    have hlin : cross2 v w (u₀ + t₀ • dir) = cross2 v w u₀ + t₀ * cross2 0 (w - v) dir := by
      unfold cross2
      change (w 0 - v 0) * ((u₀ 1 + t₀ * dir 1) - v 1) -
        (w 1 - v 1) * ((u₀ 0 + t₀ * dir 0) - v 0) =
        ((w 0 - v 0) * (u₀ 1 - v 1) - (w 1 - v 1) * (u₀ 0 - v 0)) +
        t₀ * ((w 0 - v 0 - 0) * (dir 1 - 0) - (w 1 - v 1 - 0) * (dir 0 - 0))
      ring
    rw [hlin] at h0
    have hdnz := hdir_nz w hw_er
    have hteq : -cross2 v w u₀ / cross2 0 (w - v) dir = t₀ := by
      field_simp [hdnz]; linarith
    exact ht₀_not_bad (Finset.mem_image.mpr ⟨w, hw_er, hteq⟩)

private lemma closedTri_decomp_local (a b c : Pt) (hcr : 0 < cross2 a b c) (p : Pt)
    (hp : p ∈ closedTri ({a, b, c} : Finset Pt)) :
    p = a ∨ p = b ∨ p = c ∨ p ∈ openSeg a b ∨ p ∈ openSeg b c ∨ p ∈ openSeg c a ∨
    p ∈ faceInt ({a, b, c} : Finset Pt) := by
  have hab : a ≠ b := fun h => by subst h; unfold cross2 at hcr; linarith
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hcr; linarith
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hcr; linarith
  rcases (mem_closedTri_triple).mp hp with ⟨u, v', w, hu, hv', hw, hsum, rfl⟩
  by_cases hu0 : u = 0
  · by_cases hv0 : v' = 0
    · have hw1 : w = 1 := by linarith
      right; right; left; simp [hu0, hv0, hw1]
    · by_cases hw0 : w = 0
      · have hv1 : v' = 1 := by linarith
        right; left; simp [hu0, hv1, hw0]
      · right; right; right; right; left
        exact ⟨w, lt_of_le_of_ne hw (Ne.symm hw0), by linarith [lt_of_le_of_ne hv' (Ne.symm hv0)],
          by simp [hu0, show v' = 1 - w by linarith]⟩
  · by_cases hv0 : v' = 0
    · by_cases hw0 : w = 0
      · have hu1 : u = 1 := by linarith
        left; simp [hu1, hv0, hw0]
      · right; right; right; right; right; left
        refine ⟨u, lt_of_le_of_ne hu (Ne.symm hu0), by linarith [lt_of_le_of_ne hw (Ne.symm hw0)], ?_⟩
        apply pt_ext
        · change u * a 0 + v' * b 0 + w * c 0 = (1 - u) * c 0 + u * a 0
          rw [hv0, show w = 1 - u by linarith]; ring
        · change u * a 1 + v' * b 1 + w * c 1 = (1 - u) * c 1 + u * a 1
          rw [hv0, show w = 1 - u by linarith]; ring
    · by_cases hw0 : w = 0
      · right; right; right; left
        exact ⟨v', lt_of_le_of_ne hv' (Ne.symm hv0), by linarith [lt_of_le_of_ne hu (Ne.symm hu0)],
          by simp [hw0, show u = 1 - v' by linarith]⟩
      · right; right; right; right; right; right
        exact (mem_faceInt_triple hab hac hbc).mpr
          ⟨u, v', w, lt_of_le_of_ne hu (Ne.symm hu0), lt_of_le_of_ne hv' (Ne.symm hv0),
           lt_of_le_of_ne hw (Ne.symm hw0), hsum, rfl⟩

private lemma subinterval_in_single_face {V : Finset Pt} (K : ConvexHullTri V)
    {x₀ v : Pt} {t₁ t₂ : ℝ} (h0le : 0 ≤ t₁) (hlt : t₁ < t₂) (hle1 : t₂ ≤ 1)
    (hγ_conv : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → (1 - τ) • x₀ + τ • v ∈ convexHull ℝ (V : Set Pt))
    (hγ_no_vert : ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∀ w ∈ V, (1 - τ) • x₀ + τ • v ≠ w)
    (hno_cross : ∀ τ : ℝ, t₁ < τ → τ < t₂ → ∀ e ∈ K.edges, (1 - τ) • x₀ + τ • v ∉ edgeInt e) :
    ∃ f ∈ K.faces, ∀ τ : ℝ, t₁ ≤ τ → τ ≤ t₂ → (1 - τ) • x₀ + τ • v ∈ closedTri f := by
  let γ : ℝ → Pt := fun τ => (1 - τ) • x₀ + τ • v
  set μ := (t₁ + t₂) / 2
  have hμ_lo : t₁ < μ := by dsimp only [μ]; linarith
  have hμ_hi : μ < t₂ := by dsimp only [μ]; linarith
  obtain ⟨f, hf, hμ_in⟩ := K.covers (γ μ) (hγ_conv μ (by linarith) (by linarith))
  obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card f hf)
  have hcr_nz : cross2 a b c ≠ 0 := K.faces_nondeg a b c (hfeq ▸ hf) hab hac hbc
  obtain ⟨a', b', c', hfeq', hcr'⟩ : ∃ a' b' c' : Pt, f = {a', b', c'} ∧ 0 < cross2 a' b' c' := by
    rcases lt_or_gt_of_ne hcr_nz with hneg | hpos
    · exact ⟨a, c, b, by rw [hfeq]; exact triple_swap_bc a b c, by unfold cross2 at hneg ⊢; linarith⟩
    · exact ⟨a, b, c, hfeq, hpos⟩
  have ha'b' : a' ≠ b' := fun h => by subst h; unfold cross2 at hcr'; linarith
  have ha'c' : a' ≠ c' := fun h => by subst h; unfold cross2 at hcr'; linarith
  have hb'c' : b' ≠ c' := fun h => by subst h; unfold cross2 at hcr'; linarith
  have hμ_int : γ μ ∈ faceInt ({a', b', c'} : Finset Pt) := by
    rcases closedTri_decomp_local a' b' c' hcr' (γ μ) (hfeq' ▸ hμ_in) with
      heq | heq | heq | hseg | hseg | hseg | hint
    · exact absurd heq (hγ_no_vert μ (by linarith) (by linarith) a' (K.faces_sub f hf (by rw [hfeq']; simp)))
    · exact absurd heq (hγ_no_vert μ (by linarith) (by linarith) b' (K.faces_sub f hf (by rw [hfeq']; simp)))
    · exact absurd heq (hγ_no_vert μ (by linarith) (by linarith) c' (K.faces_sub f hf (by rw [hfeq']; simp)))
    · exact absurd hseg (hno_cross μ hμ_lo hμ_hi s(a', b')
        (K.faces_edges f hf a' (by rw [hfeq']; simp) b' (by rw [hfeq']; simp) ha'b'))
    · exact absurd hseg (hno_cross μ hμ_lo hμ_hi s(b', c')
        (K.faces_edges f hf b' (by rw [hfeq']; simp) c' (by rw [hfeq']; simp) hb'c'))
    · exact absurd hseg (hno_cross μ hμ_lo hμ_hi s(c', a')
        (K.faces_edges f hf c' (by rw [hfeq']; simp) a' (by rw [hfeq']; simp) ha'c'.symm))
    · exact hint
  have hμ_pos := (mem_faceInt_iff_cross2 hcr').mp hμ_int
  refine ⟨f, hf, fun τ hτlo hτhi => ?_⟩
  rw [hfeq', mem_closedTri_iff_cross2 hcr']
  by_contra hnot
  set g1τ := cross2 b' c' (γ τ)
  set g2τ := cross2 c' a' (γ τ)
  set g3τ := cross2 a' b' (γ τ)
  set g1μ := cross2 b' c' (γ μ)
  set g2μ := cross2 c' a' (γ μ)
  set g3μ := cross2 a' b' (γ μ)
  have hneg_one : g1τ < 0 ∨ g2τ < 0 ∨ g3τ < 0 := by
    by_contra hall; push Not at hall; exact hnot ⟨hall.1, hall.2.1, hall.2.2⟩
  let r1 : ℝ := if g1τ < 0 then g1μ / (g1μ - g1τ) else 1
  let r2 : ℝ := if g2τ < 0 then g2μ / (g2μ - g2τ) else 1
  let r3 : ℝ := if g3τ < 0 then g3μ / (g3μ - g3τ) else 1
  let r : ℝ := min r1 (min r2 r3)
  have hr_pos : 0 < r := by
    have h1 : 0 < r1 := by dsimp only [r1]; split_ifs with h; exact div_pos hμ_pos.1 (by linarith); norm_num
    have h2 : 0 < r2 := by dsimp only [r2]; split_ifs with h; exact div_pos hμ_pos.2.1 (by linarith); norm_num
    have h3 : 0 < r3 := by dsimp only [r3]; split_ifs with h; exact div_pos hμ_pos.2.2 (by linarith); norm_num
    exact lt_min h1 (lt_min h2 h3)
  have hr_lt1 : r < 1 := by
    rcases hneg_one with h | h | h
    · have h1 : r1 < 1 := by dsimp only [r1]; simp only [h, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith [hμ_pos.1]
      exact lt_of_le_of_lt (min_le_left _ _) h1
    · have h2 : r2 < 1 := by dsimp only [r2]; simp only [h, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith [hμ_pos.2.1]
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) h2
    · have h3 : r3 < 1 := by dsimp only [r3]; simp only [h, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith [hμ_pos.2.2]
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) h3
  set τs := (1 - r) * μ + r * τ
  have hτs_lo : t₁ < τs := by dsimp only [τs]; nlinarith only [hr_pos, hr_lt1, hμ_lo, hτlo]
  have hτs_hi : τs < t₂ := by dsimp only [τs]; nlinarith only [hr_pos, hr_lt1, hμ_hi, hτhi]
  have hcheck_nn : ∀ (gμ gτ rk : ℝ), 0 < gμ → rk = (if gτ < 0 then gμ / (gμ - gτ) else 1) → r ≤ rk →
      0 ≤ (1 - r) * gμ + r * gτ := by
    intro gμ gτ rk hgμ hrk hle
    by_cases hneg : gτ < 0
    · simp only [hneg, ↓reduceIte] at hrk
      have hpos : 0 < gμ - gτ := by linarith
      have hle' : r * (gμ - gτ) ≤ gμ := (le_div_iff₀ hpos).mp (hrk ▸ hle)
      linarith
    · push Not at hneg; nlinarith only [hr_pos, hr_lt1, hgμ, hneg]
  have hcheck_zero : ∀ (gμ gτ rk : ℝ), 0 < gμ → rk = (if gτ < 0 then gμ / (gμ - gτ) else 1) → r = rk →
      (1 - r) * gμ + r * gτ = 0 := by
    intro gμ gτ rk hgμ hrk heq
    have hneg : gτ < 0 := by
      by_contra hnn; simp only [hnn, ↓reduceIte] at hrk; linarith
    simp only [hneg, ↓reduceIte] at hrk
    have hne : gμ - gτ ≠ 0 := by linarith
    rw [heq, hrk]; field_simp [hne]; ring
  have hg1_nn : 0 ≤ cross2 b' c' (γ τs) := by
    rw [cross2_seg_affine x₀ v b' c' μ τ r]; exact hcheck_nn g1μ g1τ r1 hμ_pos.1 rfl (min_le_left _ _)
  have hg2_nn : 0 ≤ cross2 c' a' (γ τs) := by
    rw [cross2_seg_affine x₀ v c' a' μ τ r]; exact hcheck_nn g2μ g2τ r2 hμ_pos.2.1 rfl (le_trans (min_le_right _ _) (min_le_left _ _))
  have hg3_nn : 0 ≤ cross2 a' b' (γ τs) := by
    rw [cross2_seg_affine x₀ v a' b' μ τ r]; exact hcheck_nn g3μ g3τ r3 hμ_pos.2.2 rfl (le_trans (min_le_right _ _) (min_le_right _ _))
  have hmem_cl : γ τs ∈ closedTri ({a', b', c'} : Finset Pt) :=
    (mem_closedTri_iff_cross2 hcr').mpr ⟨hg1_nn, hg2_nn, hg3_nn⟩
  have hnot_int : γ τs ∉ faceInt ({a', b', c'} : Finset Pt) := by
    intro hint
    have hp := (mem_faceInt_iff_cross2 hcr').mp hint
    have hmin : r = r1 ∨ r = r2 ∨ r = r3 := by
      rcases min_choice r1 (min r2 r3) with h | h
      · exact Or.inl h
      · rcases min_choice r2 r3 with h2 | h2
        · exact Or.inr (Or.inl (h.trans h2))
        · exact Or.inr (Or.inr (h.trans h2))
    rcases hmin with h | h | h
    · have hz := hcheck_zero g1μ g1τ r1 hμ_pos.1 rfl h
      rw [← cross2_seg_affine x₀ v b' c' μ τ r] at hz; linarith [hp.1]
    · have hz := hcheck_zero g2μ g2τ r2 hμ_pos.2.1 rfl h
      rw [← cross2_seg_affine x₀ v c' a' μ τ r] at hz; linarith [hp.2.1]
    · have hz := hcheck_zero g3μ g3τ r3 hμ_pos.2.2 rfl h
      rw [← cross2_seg_affine x₀ v a' b' μ τ r] at hz; linarith [hp.2.2]
  rcases closedTri_decomp_local a' b' c' hcr' (γ τs) hmem_cl with
    heq | heq | heq | hseg | hseg | hseg | hint
  · exact hγ_no_vert τs (by linarith) (by linarith) a' (K.faces_sub f hf (by rw [hfeq']; simp)) heq
  · exact hγ_no_vert τs (by linarith) (by linarith) b' (K.faces_sub f hf (by rw [hfeq']; simp)) heq
  · exact hγ_no_vert τs (by linarith) (by linarith) c' (K.faces_sub f hf (by rw [hfeq']; simp)) heq
  · exact hno_cross τs hτs_lo hτs_hi s(a', b')
      (K.faces_edges f hf a' (by rw [hfeq']; simp) b' (by rw [hfeq']; simp) ha'b') hseg
  · exact hno_cross τs hτs_lo hτs_hi s(b', c')
      (K.faces_edges f hf b' (by rw [hfeq']; simp) c' (by rw [hfeq']; simp) hb'c') hseg
  · exact hno_cross τs hτs_lo hτs_hi s(c', a')
      (K.faces_edges f hf c' (by rw [hfeq']; simp) a' (by rw [hfeq']; simp) ha'c'.symm) hseg
  · exact hnot_int hint

private lemma junction_liftPlane_mono {V : Finset Pt} (K : ConvexHullTri V)
    (hloc : IsLocallyDelaunay K.toPlanarComplex) {x₀ v : Pt}
    {f₁ f₂ : Finset Pt} (hf₁ : f₁ ∈ K.faces) (hf₂ : f₂ ∈ K.faces)
    {τ1 τ2 τ : ℝ} (hτ1_lo : 0 < τ1) (hτ1_hi : τ1 < 1) (hτ2_gt : τ1 < τ2) (hτge : τ1 ≤ τ)
    (hγ_no_vert : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ w ∈ V, (1 - t) • x₀ + t • v ≠ w)
    (hp_in1 : (1 - τ1) • x₀ + τ1 • v ∈ closedTri f₁)
    (hp_in2 : (1 - τ1) • x₀ + τ1 • v ∈ closedTri f₂)
    (hp_in2' : (1 - τ2) • x₀ + τ2 • v ∈ closedTri f₂) :
    faceLiftPlane f₁ ((1 - τ) • x₀ + τ • v) ≤ faceLiftPlane f₂ ((1 - τ) • x₀ + τ • v) := by
  let γ : ℝ → Pt := fun t => (1 - t) • x₀ + t • v
  by_cases hfeq_same : f₁ = f₂
  · rw [hfeq_same]
  have extract_edge : ∀ f ∈ K.faces, γ τ1 ∈ closedTri f →
      (∃ a b c : Pt, f = {a, b, c} ∧ 0 < cross2 a b c ∧ γ τ1 ∈ openSeg a b) ∨ γ τ1 ∈ faceInt f := by
    intro f hf hmem
    obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card f hf)
    have hcr_nz := K.faces_nondeg a b c (hfeq ▸ hf) hab hac hbc
    obtain ⟨a', b', c', hfeq', hcr'⟩ : ∃ a' b' c' : Pt, f = {a', b', c'} ∧ 0 < cross2 a' b' c' := by
      rcases lt_or_gt_of_ne hcr_nz with hneg | hpos
      · exact ⟨a, c, b, by rw [hfeq]; exact triple_swap_bc a b c, by unfold cross2 at hneg ⊢; linarith⟩
      · exact ⟨a, b, c, hfeq, hpos⟩
    rcases closedTri_decomp_local a' b' c' hcr' (γ τ1) (hfeq' ▸ hmem) with
      heq | heq | heq | hseg | hseg | hseg | hint
    · exact absurd heq (hγ_no_vert τ1 (le_of_lt hτ1_lo) hτ1_hi a' (K.faces_sub f hf (by rw [hfeq']; simp)))
    · exact absurd heq (hγ_no_vert τ1 (le_of_lt hτ1_lo) hτ1_hi b' (K.faces_sub f hf (by rw [hfeq']; simp)))
    · exact absurd heq (hγ_no_vert τ1 (le_of_lt hτ1_lo) hτ1_hi c' (K.faces_sub f hf (by rw [hfeq']; simp)))
    · exact Or.inl ⟨a', b', c', hfeq', hcr', hseg⟩
    · exact Or.inl ⟨b', c', a', by rw [hfeq']; exact triple_cyc_bca a' b' c', by unfold cross2 at hcr' ⊢; linarith, hseg⟩
    · exact Or.inl ⟨c', a', b', by rw [hfeq']; exact triple_cyc_cab a' b' c', by unfold cross2 at hcr' ⊢; linarith, hseg⟩
    · exact Or.inr (hfeq' ▸ hint)
  rcases extract_edge f₁ hf₁ hp_in1 with ⟨a, b, c, hf1_eq, hcr1, hseg1⟩ | hint1
  · rcases extract_edge f₂ hf₂ hp_in2 with ⟨a2, b2, d, hf2_eq, hcr2, hseg2⟩ | hint2
    · have hab : a ≠ b := fun h => by subst h; unfold cross2 at hcr1; linarith
      have ha2b2 : a2 ≠ b2 := fun h => by subst h; unfold cross2 at hcr2; linarith
      have he1 : s(a, b) ∈ K.edges := K.faces_edges f₁ hf₁ a (by rw [hf1_eq]; simp) b (by rw [hf1_eq]; simp) hab
      have he2 : s(a2, b2) ∈ K.edges := K.faces_edges f₂ hf₂ a2 (by rw [hf2_eq]; simp) b2 (by rw [hf2_eq]; simp) ha2b2
      have hesame : s(a, b) = s(a2, b2) := by
        by_contra hne
        exact Set.disjoint_left.mp (K.disj_e_e _ he1 _ he2 hne) hseg1 hseg2
      have hf2_ab : f₂ = {a, b, d} := by
        rw [hf2_eq]; rw [Sym2.eq_iff] at hesame
        rcases hesame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact triple_swap_ab b a d
      have hcr_d_nz : cross2 a b d ≠ 0 := by
        rw [Sym2.eq_iff] at hesame
        rcases hesame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ne_of_gt hcr2
        · unfold cross2 at hcr2 ⊢; linarith
      have hac : a ≠ c := fun h => by subst h; unfold cross2 at hcr1; linarith
      have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hcr1; linarith
      have had : a ≠ d := fun h => by subst h; unfold cross2 at hcr_d_nz; exact hcr_d_nz (by ring)
      have hbd : b ≠ d := fun h => by subst h; unfold cross2 at hcr_d_nz; exact hcr_d_nz (by ring)
      have hcr_d_neg : cross2 a b d < 0 := by
        have hprod := disjoint_faceInt_opp_sides hab hac hbc had hbd (ne_of_gt hcr1) hcr_d_nz
          (by rw [← hf1_eq, ← hf2_ab]; exact K.disj_f_f f₁ hf₁ f₂ hf₂ hfeq_same)
        nlinarith only [hcr1, hprod]
      have hdet_le := hloc a b c d he1 (hf1_eq ▸ hf₁) (hf2_ab ▸ hf₂) hcr1 hcr_d_neg
      rw [hf1_eq, hf2_ab, faceLiftPlane_triple (ne_of_gt hcr1), faceLiftPlane_triple (ne_of_lt hcr_d_neg)]
      have hdiff := liftPlane_diff_adjacent (ne_of_gt hcr1) (ne_of_lt hcr_d_neg) (γ τ)
      have hcr_τ1 : cross2 a b (γ τ1) = 0 := by
        rcases hseg1 with ⟨s', _, _, hγs⟩; rw [hγs]; unfold cross2
        change (b 0 - a 0) * (((1 - s') * a 1 + s' * b 1) - a 1) -
          (b 1 - a 1) * (((1 - s') * a 0 + s' * b 0) - a 0) = 0; ring
      have hcr_τ2 : cross2 a b (γ τ2) ≤ 0 := by
        have hin := hp_in2'
        rw [hf2_ab, triple_swap_ab a b d,
            mem_closedTri_iff_cross2 (by unfold cross2 at hcr_d_neg ⊢; linarith)] at hin
        have hsym : cross2 b a (γ τ2) = -cross2 a b (γ τ2) := by unfold cross2; ring
        linarith [hin.2.2]
      have hcr_τ : cross2 a b (γ τ) ≤ 0 := by
        have hlin : (τ2 - τ1) * cross2 a b (γ τ) =
            (τ2 - τ) * cross2 a b (γ τ1) + (τ - τ1) * cross2 a b (γ τ2) := by
          unfold cross2
          change (τ2 - τ1) * ((b 0 - a 0) * (((1 - τ) * x₀ 1 + τ * v 1) - a 1) -
            (b 1 - a 1) * (((1 - τ) * x₀ 0 + τ * v 0) - a 0)) =
            (τ2 - τ) * ((b 0 - a 0) * (((1 - τ1) * x₀ 1 + τ1 * v 1) - a 1) -
            (b 1 - a 1) * (((1 - τ1) * x₀ 0 + τ1 * v 0) - a 0)) +
            (τ - τ1) * ((b 0 - a 0) * (((1 - τ2) * x₀ 1 + τ2 * v 1) - a 1) -
            (b 1 - a 1) * (((1 - τ2) * x₀ 0 + τ2 * v 0) - a 0))
          ring
        rw [hcr_τ1, mul_zero, zero_add] at hlin
        have hpos_d : 0 < τ2 - τ1 := by linarith
        nlinarith only [hlin, hpos_d, hτge, hcr_τ2]
      have hfrac1 : 0 ≤ cross2 a b (γ τ) / cross2 a b d := div_nonneg_of_nonpos hcr_τ (le_of_lt hcr_d_neg)
      have hfrac2 : 0 ≤ -(inCircleDet a b c d / cross2 a b c) := by
        rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg hdet_le (le_of_lt hcr1)
      have hmul : 0 ≤ (cross2 a b (γ τ) / cross2 a b d) * (-(inCircleDet a b c d / cross2 a b c)) :=
        mul_nonneg hfrac1 hfrac2
      linarith
    · have hab : a ≠ b := fun h => by subst h; unfold cross2 at hcr1; linarith
      have he1 : s(a, b) ∈ K.edges := K.faces_edges f₁ hf₁ a (by rw [hf1_eq]; simp) b (by rw [hf1_eq]; simp) hab
      exact absurd hint2 (Set.disjoint_left.mp (K.disj_e_f _ he1 f₂ hf₂) hseg1)
  · rcases extract_edge f₂ hf₂ hp_in2 with ⟨a2, b2, d, hf2_eq, hcr2, hseg2⟩ | hint2
    · have ha2b2 : a2 ≠ b2 := fun h => by subst h; unfold cross2 at hcr2; linarith
      have he2 : s(a2, b2) ∈ K.edges := K.faces_edges f₂ hf₂ a2 (by rw [hf2_eq]; simp) b2 (by rw [hf2_eq]; simp) ha2b2
      exact absurd hint1 (Set.disjoint_left.mp (K.disj_e_f _ he2 f₁ hf₁) hseg2)
    · exact absurd hint2 (Set.disjoint_left.mp (K.disj_f_f f₁ hf₁ f₂ hf₂ hfeq_same) hint1)

set_option maxHeartbeats 800000 in
/-- Along any segment `γ(t) = (1 - t) • x₀ + t • v` avoiding all vertices except `v` at `t = 1`,
local Delaunay implies `liftPlane f₀ v ≤ normSq v`, i.e., `v` does not lie in the open
circumdisk of `f₀`. -/
lemma local_delaunay_implies_empty_circumdisk {V : Finset Pt} (K : ConvexHullTri V)
    (hloc : IsLocallyDelaunay K.toPlanarComplex) :
    IsDelaunay K := by
  refine ⟨hloc, ?_⟩
  intro a₀ b₀ c₀ hf₀ hcr₀ v hv
  -- Suffices to show liftPlane a₀ b₀ c₀ v ≤ normSq v!
  suffices hlp : liftPlane a₀ b₀ c₀ v ≤ normSq v by
    have hsub := liftPlane_sub_normSq (ne_of_gt hcr₀) v
    have hdet := inCircleDet_eq_circumradius (ne_of_gt hcr₀) v
    have hdet_le : inCircleDet a₀ b₀ c₀ v ≤ 0 := by
      have h1 : inCircleDet a₀ b₀ c₀ v / cross2 a₀ b₀ c₀ ≤ 0 := by linarith
      exact (div_nonpos_iff.mp h1).elim (fun h => absurd h.2 (not_le_of_gt hcr₀)) (fun h => h.1)
    have hmul : cross2 a₀ b₀ c₀ * ((circumradius a₀ b₀ c₀) ^ 2 - distSq (circumcenter a₀ b₀ c₀) v) ≤ 0 := by
      linarith
    nlinarith only [hcr₀, hmul]
  -- If v ∈ {a₀, b₀, c₀}, equality holds immediately!
  by_cases hv_in : v ∈ ({a₀, b₀, c₀} : Finset Pt)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
    have hverts := liftPlane_vertices (ne_of_gt hcr₀)
    rcases hv_in with rfl | rfl | rfl <;> linarith
  -- Choose x₀ ∈ faceInt {a₀, b₀, c₀} such that line(x₀, v) avoids all w ∈ V \ {v}!
  have ha0 : a₀ ∈ V := K.faces_sub _ hf₀ (by simp)
  have hb0 : b₀ ∈ V := K.faces_sub _ hf₀ (by simp)
  have hc0 : c₀ ∈ V := K.faces_sub _ hf₀ (by simp)
  obtain ⟨x₀, hx₀_int, hx₀_avoid⟩ := exists_generic_ray_start (V := V) (v := v) hcr₀
  -- Segment γ(τ) = (1 - τ) • x₀ + τ • v for τ ∈ [0, 1]:
  let γ : ℝ → Pt := fun τ => (1 - τ) • x₀ + τ • v
  have hγ_conv : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → γ τ ∈ convexHull ℝ (V : Set Pt) := by
    intro τ hτ0 hτ1
    have hx₀_conv : x₀ ∈ convexHull ℝ (V : Set Pt) := by
      have hsub : ({a₀, b₀, c₀} : Set Pt) ⊆ (V : Set Pt) := by
        intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      have hmem : x₀ ∈ closedTri ({a₀, b₀, c₀} : Finset Pt) := by
        rw [mem_closedTri_iff_cross2 hcr₀]
        have h := (mem_faceInt_iff_cross2 hcr₀).mp hx₀_int
        exact ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2⟩
      exact convexHull_mono hsub (by simpa [closedTri] using hmem)
    exact convex_convexHull ℝ (V : Set Pt) hx₀_conv (subset_convexHull _ _ hv) (by linarith) hτ0 (by ring)
  -- γ(τ) never hits any vertex w ∈ V for τ < 1!
  have hγ_no_vert : ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∀ w ∈ V, γ τ ≠ w := by
    intro τ hτ0 hτ1 w hw heq
    by_cases hwv : w = v
    · rw [hwv] at heq
      have hxv : x₀ = v := by
        apply pt_ext
        · have h0 := congrArg (fun p : Pt => p 0) heq
          change (1 - τ) * x₀ 0 + τ * v 0 = v 0 at h0
          nlinarith only [h0, hτ1]
        · have h1 := congrArg (fun p : Pt => p 1) heq
          change (1 - τ) * x₀ 1 + τ * v 1 = v 1 at h1
          nlinarith only [h1, hτ1]
      rw [← hxv] at hv
      exact K.disj_v_f x₀ hv _ hf₀ hx₀_int
    · apply hx₀_avoid w hw hwv
      have h0 : cross2 v (γ τ) x₀ = (1 - τ) * cross2 v x₀ x₀ + τ * cross2 v v x₀ := by
        unfold cross2
        change ((1 - τ) * x₀ 0 + τ * v 0 - v 0) * (x₀ 1 - v 1) -
          ((1 - τ) * x₀ 1 + τ * v 1 - v 1) * (x₀ 0 - v 0) = _
        ring
      have h0' : cross2 v (γ τ) x₀ = 0 := by
        rw [h0]; unfold cross2; ring
      rwa [heq] at h0'
  -- For any edge s(p, q) ∈ K.edges, γ crosses line pq at a unique parameter (if cross2 p q x₀ ≠ cross2 p q v):
  have hγ_edge_trans : ∀ p q : Pt, s(p, q) ∈ K.edges → ∀ τ : ℝ, 0 ≤ τ → τ < 1 →
      γ τ ∈ openSeg p q → cross2 p q x₀ ≠ cross2 p q v := by
    intro p q he τ hτ0 hτ1 hmem hEq
    -- If cross2 p q x₀ = cross2 p q v, then cross2 p q (γ τ) = cross2 p q x₀ = cross2 p q v!
    -- Since γ τ ∈ openSeg p q, cross2 p q (γ τ) = 0, so cross2 p q x₀ = cross2 p q v = 0,
    -- meaning p, q, x₀, v are ALL collinear!
    have hlin : cross2 p q (γ τ) = (1 - τ) * cross2 p q x₀ + τ * cross2 p q v := by
      unfold cross2
      change (q 0 - p 0) * (((1 - τ) * x₀ 1 + τ * v 1) - p 1) -
        (q 1 - p 1) * (((1 - τ) * x₀ 0 + τ * v 0) - p 0) = _
      ring
    rcases hmem with ⟨s', _, _, hγs⟩
    have hcr0 : cross2 p q (γ τ) = 0 := by
      rw [hγs]; unfold cross2
      change (q 0 - p 0) * (((1 - s') * p 1 + s' * q 1) - p 1) -
        (q 1 - p 1) * (((1 - s') * p 0 + s' * q 0) - p 0) = 0; ring
    have hcr_v : cross2 p q v = 0 := by
      have h1 : (1 - τ) * cross2 p q v + τ * cross2 p q v = cross2 p q v := by ring
      rw [hEq] at hlin; linarith
    have hcr_x : cross2 p q x₀ = 0 := hEq.trans hcr_v
    -- Pick u ∈ {p, q} with u ≠ v; then p, q, v, x₀ collinear gives cross2 v u x₀ = 0!
    have hpq : p ≠ q := fun h => K.edges_nodiag s(p, q) he (by subst h; rfl)
    have hpV : p ∈ V := K.edges_sub _ he p (Sym2.mem_mk_left p q)
    have hqV : q ∈ V := K.edges_sub _ he q (Sym2.mem_mk_right p q)
    have hcol : ∀ u : Pt, (u = p ∨ u = q) → cross2 p q u = 0 →
        (q 0 - p 0) * cross2 v u x₀ = 0 ∧ (q 1 - p 1) * cross2 v u x₀ = 0 := by
      intro u hu _
      rcases hu with hup | huq
      · rw [hup]
        constructor
        · have h : (q 0 - p 0) * cross2 v p x₀ =
              (x₀ 0 - v 0) * cross2 p q v + (p 0 - v 0) * (cross2 p q x₀ - cross2 p q v) := by
            unfold cross2; ring
          rw [h, hcr_v, hcr_x]; ring
        · have h : (q 1 - p 1) * cross2 v p x₀ =
              (x₀ 1 - v 1) * cross2 p q v + (p 1 - v 1) * (cross2 p q x₀ - cross2 p q v) := by
            unfold cross2; ring
          rw [h, hcr_v, hcr_x]; ring
      · rw [huq]
        constructor
        · have h : (q 0 - p 0) * cross2 v q x₀ =
              (x₀ 0 - v 0) * cross2 p q v + (q 0 - v 0) * (cross2 p q x₀ - cross2 p q v) := by
            unfold cross2; ring
          rw [h, hcr_v, hcr_x]; ring
        · have h : (q 1 - p 1) * cross2 v q x₀ =
              (x₀ 1 - v 1) * cross2 p q v + (q 1 - v 1) * (cross2 p q x₀ - cross2 p q v) := by
            unfold cross2; ring
          rw [h, hcr_v, hcr_x]; ring
    have hneq_coord : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hpq (pt_ext (by linarith) (by linarith))
    by_cases hpv : p = v
    · have hqv : q ≠ v := fun h => hpq (hpv.trans h.symm)
      have ⟨h1, h2⟩ := hcol q (Or.inr rfl) (by unfold cross2; ring)
      rcases hneq_coord with h0 | h0
      · exact hx₀_avoid q hqV hqv ((mul_eq_zero.mp h1).resolve_left h0)
      · exact hx₀_avoid q hqV hqv ((mul_eq_zero.mp h2).resolve_left h0)
    · have ⟨h1, h2⟩ := hcol p (Or.inl rfl) (by unfold cross2; ring)
      rcases hneq_coord with h0 | h0
      · exact hx₀_avoid p hpV hpv ((mul_eq_zero.mp h1).resolve_left h0)
      · exact hx₀_avoid p hpV hpv ((mul_eq_zero.mp h2).resolve_left h0)
  -- Collect the finite set of edge-crossing parameters τ ∈ (0, 1) plus 0 and 1 as a fixed `ts`:
  have hts_ex : ∃ (ts : List ℝ) (hts_len : 2 ≤ ts.length),
      ts.Pairwise (· < ·) ∧
      (∀ τ ∈ ts, 0 ≤ τ ∧ τ ≤ 1) ∧
      ts[0]'(by omega) = 0 ∧
      ts[ts.length - 1]'(by omega) = 1 ∧
      (∀ (i : ℕ) (hi : i + 1 < ts.length) (τ : ℝ),
        ts[i]'(by omega) < τ → τ < ts[i + 1] → ∀ e ∈ K.edges, γ τ ∉ edgeInt e) := by
    let edgeCrossParam : Sym2 Pt → ℝ :=
      Sym2.lift ⟨fun p q => cross2 p q x₀ / (cross2 p q x₀ - cross2 p q v), fun p q => by
        dsimp only
        have h1 : cross2 q p x₀ = -cross2 p q x₀ := by unfold cross2; ring
        have h2 : cross2 q p v = -cross2 p q v := by unfold cross2; ring
        rw [h1, h2, show -cross2 p q x₀ - -cross2 p q v = -(cross2 p q x₀ - cross2 p q v) by ring, neg_div_neg_eq]⟩
    let rawParams : Finset ℝ :=
      insert (0 : ℝ) (insert (1 : ℝ)
        ((K.edges.image edgeCrossParam).filter (fun τ => 0 < τ ∧ τ < 1)))
    let ts : List ℝ := rawParams.sort (· ≤ ·)
    have hts_sorted : ts.Pairwise (· < ·) := by
      have h1 := Finset.pairwise_sort rawParams (· ≤ ·)
      have h2 := Finset.sort_nodup rawParams (· ≤ ·)
      exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
          (fun heq => by
            have : (⟨i, hi⟩ : Fin ts.length) = ⟨j, hj⟩ := (List.nodup_iff_injective_getElem.mp h2) heq
            simp only [Fin.mk.injEq] at this; omega))
    have hmem_ts : ∀ τ : ℝ, τ ∈ ts ↔ τ ∈ rawParams := fun τ => Finset.mem_sort (· ≤ ·)
    have h0_mem : (0 : ℝ) ∈ ts := (hmem_ts 0).mpr (Finset.mem_insert_self _ _)
    have h1_mem : (1 : ℝ) ∈ ts := (hmem_ts 1).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hts_bounds : ∀ τ ∈ ts, 0 ≤ τ ∧ τ ≤ 1 := by
      intro τ hτ
      rw [hmem_ts] at hτ
      rcases Finset.mem_insert.mp hτ with rfl | h1
      · exact ⟨le_rfl, by norm_num⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨by norm_num, le_rfl⟩
        · have hf := (Finset.mem_filter.mp h2).2
          exact ⟨le_of_lt hf.1, le_of_lt hf.2⟩
    have hts_len : 2 ≤ ts.length := by
      have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ rawParams := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)] at hc
      rw [Finset.length_sort]; exact hc
    have hts_head : ts[0] = 0 := by
      have h0le : 0 ≤ ts[0] := (hts_bounds _ (List.getElem_mem _)).1
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem h0_mem
      by_cases hj0 : j = 0
      · subst hj0; exact hjeq
      · have hlt := List.pairwise_iff_getElem.mp hts_sorted 0 j (by omega) hj (by omega)
        linarith
    have hts_last : ts[ts.length - 1] = 1 := by
      have hle1 : ts[ts.length - 1] ≤ 1 := (hts_bounds _ (List.getElem_mem _)).2
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem h1_mem
      by_cases hjl : j = ts.length - 1
      · subst hjl; exact hjeq
      · have hlt := List.pairwise_iff_getElem.mp hts_sorted j (ts.length - 1) hj (by omega) (by omega)
        linarith
    have hno_cross_open : ∀ (i : ℕ) (hi : i + 1 < ts.length) (τ : ℝ),
        ts[i] < τ → τ < ts[i + 1] → ∀ e ∈ K.edges, γ τ ∉ edgeInt e := by
      intro i hi τ hlo hhi e he hmem
      induction e using Sym2.ind with
      | _ p q =>
        have h0le : 0 ≤ ts[i] := (hts_bounds _ (List.getElem_mem _)).1
        have hle1 : ts[i + 1] ≤ 1 := (hts_bounds _ (List.getElem_mem _)).2
        have hne := hγ_edge_trans p q he τ (by linarith) (by linarith) hmem
        rcases hmem with ⟨s', _, _, hγs⟩
        have hcr0 : cross2 p q (γ τ) = 0 := by
          rw [hγs]; unfold cross2
          change (q 0 - p 0) * (((1 - s') * p 1 + s' * q 1) - p 1) -
            (q 1 - p 1) * (((1 - s') * p 0 + s' * q 0) - p 0) = 0; ring
        have hlin : cross2 p q (γ τ) = (1 - τ) * cross2 p q x₀ + τ * cross2 p q v := by
          unfold cross2
          change (q 0 - p 0) * (((1 - τ) * x₀ 1 + τ * v 1) - p 1) -
            (q 1 - p 1) * (((1 - τ) * x₀ 0 + τ * v 0) - p 0) = _
          ring
        have hτ_eq : τ = edgeCrossParam s(p, q) := by
          change τ = cross2 p q x₀ / (cross2 p q x₀ - cross2 p q v)
          have hdnz : cross2 p q x₀ - cross2 p q v ≠ 0 := sub_ne_zero.mpr hne
          field_simp [hdnz]; linarith
        have hτ_in : τ ∈ ts := (hmem_ts τ).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s(p, q), he, hτ_eq.symm⟩, by linarith, by linarith⟩)))
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hτ_in
        by_cases hji : j ≤ i
        · rcases eq_or_lt_of_le hji with rfl | hlt
          · linarith
          · have := List.pairwise_iff_getElem.mp hts_sorted j i hj (by omega) hlt; linarith
        · have hge : i + 1 ≤ j := by omega
          rcases eq_or_lt_of_le hge with rfl | hlt
          · linarith
          · have := List.pairwise_iff_getElem.mp hts_sorted (i + 1) j hi hj hlt; linarith
    exact ⟨ts, hts_len, hts_sorted, hts_bounds, hts_head, hts_last, hno_cross_open⟩
  obtain ⟨ts, hts_len, hts_sorted, hts_bounds, hts_head, hts_last, hno_cross_open⟩ := hts_ex
  have hsub_face : ∀ (i : ℕ) (hi : i + 1 < ts.length),
      ∃ f ∈ K.faces, ∀ τ : ℝ, ts[i] ≤ τ → τ ≤ ts[i + 1] → γ τ ∈ closedTri f := fun i hi =>
    subinterval_in_single_face K (hts_bounds _ (List.getElem_mem _)).1
      (List.pairwise_iff_getElem.mp hts_sorted i (i + 1) (by omega) hi (by omega))
      (hts_bounds _ (List.getElem_mem _)).2 hγ_conv hγ_no_vert (hno_cross_open i hi)
  -- Choose the sequence of faces F_i for 0 ≤ i < ts.length - 1!
  let Fseq : ∀ (i : ℕ), i + 1 < ts.length → Finset Pt := fun i hi => (hsub_face i hi).choose
  have hF_mem : ∀ (i : ℕ) (hi : i + 1 < ts.length), Fseq i hi ∈ K.faces :=
    fun i hi => (hsub_face i hi).choose_spec.1
  have hF_cov : ∀ (i : ℕ) (hi : i + 1 < ts.length) (τ : ℝ),
      ts[i] ≤ τ → τ ≤ ts[i + 1] → γ τ ∈ closedTri (Fseq i hi) :=
    fun i hi => (hsub_face i hi).choose_spec.2
  -- Step 1: Fseq 0 = {a₀, b₀, c₀} (since γ(0) = x₀ ∈ faceInt {a₀, b₀, c₀})!
  have hF0_eq : Fseq 0 (by omega) = {a₀, b₀, c₀} := by
    have h0_in : x₀ ∈ closedTri (Fseq 0 (by omega)) := by
      have h := hF_cov 0 (by omega) 0 (by rw [hts_head]) (by
        have hlt := List.pairwise_iff_getElem.mp hts_sorted 0 1 (by omega) (by omega) (by omega)
        linarith [hts_head])
      simpa [γ] using h
    by_contra hne
    obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card _ (hF_mem 0 (by omega)))
    have hcr_nz := K.faces_nondeg a b c (hfeq ▸ hF_mem 0 (by omega)) hab hac hbc
    obtain ⟨a', b', c', hfeq', hcr'⟩ : ∃ a' b' c' : Pt, Fseq 0 (by omega) = {a', b', c'} ∧ 0 < cross2 a' b' c' := by
      rcases lt_or_gt_of_ne hcr_nz with hneg | hpos
      · exact ⟨a, c, b, by rw [hfeq]; exact triple_swap_bc a b c, by unfold cross2 at hneg ⊢; linarith⟩
      · exact ⟨a, b, c, hfeq, hpos⟩
    have ha'b' : a' ≠ b' := fun h => by subst h; unfold cross2 at hcr'; linarith
    have ha'c' : a' ≠ c' := fun h => by subst h; unfold cross2 at hcr'; linarith
    have hb'c' : b' ≠ c' := fun h => by subst h; unfold cross2 at hcr'; linarith
    rcases closedTri_decomp_local a' b' c' hcr' x₀ (hfeq' ▸ h0_in) with
      heq | heq | heq | hseg | hseg | hseg | hint
    · exact K.disj_v_f a' (K.faces_sub _ (hF_mem 0 (by omega)) (by rw [hfeq']; simp)) _ hf₀ (heq ▸ hx₀_int)
    · exact K.disj_v_f b' (K.faces_sub _ (hF_mem 0 (by omega)) (by rw [hfeq']; simp)) _ hf₀ (heq ▸ hx₀_int)
    · exact K.disj_v_f c' (K.faces_sub _ (hF_mem 0 (by omega)) (by rw [hfeq']; simp)) _ hf₀ (heq ▸ hx₀_int)
    · exact Set.disjoint_left.mp (K.disj_e_f s(a', b')
        (K.faces_edges _ (hF_mem 0 (by omega)) a' (by rw [hfeq']; simp) b' (by rw [hfeq']; simp) ha'b') _ hf₀) hseg hx₀_int
    · exact Set.disjoint_left.mp (K.disj_e_f s(b', c')
        (K.faces_edges _ (hF_mem 0 (by omega)) b' (by rw [hfeq']; simp) c' (by rw [hfeq']; simp) hb'c') _ hf₀) hseg hx₀_int
    · exact Set.disjoint_left.mp (K.disj_e_f s(c', a')
        (K.faces_edges _ (hF_mem 0 (by omega)) c' (by rw [hfeq']; simp) a' (by rw [hfeq']; simp) ha'c'.symm) _ hf₀) hseg hx₀_int
    · exact Set.disjoint_left.mp (K.disj_f_f _ (hF_mem 0 (by omega)) _ hf₀ hne) (hfeq' ▸ hint) hx₀_int
  -- Step 2: v ∈ Fseq (ts.length - 2) (since γ(1) = v ∈ closedTri (Fseq (ts.length - 2)))!
  have hFlast_v : v ∈ Fseq (ts.length - 2) (by omega) := by
    have hlast_idx : ts.length - 2 + 1 = ts.length - 1 := by omega
    have h1_in : v ∈ closedTri (Fseq (ts.length - 2) (by omega)) := by
      have h := hF_cov (ts.length - 2) (by omega) 1 (by
        have hlt := List.pairwise_iff_getElem.mp hts_sorted (ts.length - 2) (ts.length - 1) (by omega) (by omega) (by omega)
        linarith [hts_last]) (by simp only [hlast_idx, hts_last]; exact le_rfl)
      simpa [γ] using h
    obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card _ (hF_mem (ts.length - 2) (by omega)))
    have hcr_nz := K.faces_nondeg a b c (hfeq ▸ hF_mem (ts.length - 2) (by omega)) hab hac hbc
    obtain ⟨a', b', c', hfeq', hcr'⟩ : ∃ a' b' c' : Pt, Fseq (ts.length - 2) (by omega) = {a', b', c'} ∧ 0 < cross2 a' b' c' := by
      rcases lt_or_gt_of_ne hcr_nz with hneg | hpos
      · exact ⟨a, c, b, by rw [hfeq]; exact triple_swap_bc a b c, by unfold cross2 at hneg ⊢; linarith⟩
      · exact ⟨a, b, c, hfeq, hpos⟩
    have ha'b' : a' ≠ b' := fun h => by subst h; unfold cross2 at hcr'; linarith
    have ha'c' : a' ≠ c' := fun h => by subst h; unfold cross2 at hcr'; linarith
    have hb'c' : b' ≠ c' := fun h => by subst h; unfold cross2 at hcr'; linarith
    rw [hfeq']
    rcases closedTri_decomp_local a' b' c' hcr' v (hfeq' ▸ h1_in) with
      heq | heq | heq | hseg | hseg | hseg | hint
    · subst heq; simp
    · subst heq; simp
    · subst heq; simp
    · exact absurd hseg (K.disj_v_e v hv s(a', b')
        (K.faces_edges _ (hF_mem (ts.length - 2) (by omega)) a' (by rw [hfeq']; simp) b' (by rw [hfeq']; simp) ha'b'))
    · exact absurd hseg (K.disj_v_e v hv s(b', c')
        (K.faces_edges _ (hF_mem (ts.length - 2) (by omega)) b' (by rw [hfeq']; simp) c' (by rw [hfeq']; simp) hb'c'))
    · exact absurd hseg (K.disj_v_e v hv s(c', a')
        (K.faces_edges _ (hF_mem (ts.length - 2) (by omega)) c' (by rw [hfeq']; simp) a' (by rw [hfeq']; simp) ha'c'.symm))
    · exact absurd (hfeq' ▸ hint) (K.disj_v_f v hv _ (hF_mem (ts.length - 2) (by omega)))
  -- Step 3: At every junction i (i + 2 < ts.length), the 1D lifting function ℓ_i(τ) = faceLiftPlane (Fseq i) (γ τ)
  -- satisfies ℓ_i(τ) ≤ ℓ_{i+1}(τ) for all τ ≥ ts[i+1]!
  have hstep_le : ∀ (i : ℕ) (hi : i + 2 < ts.length) (τ : ℝ), ts[i + 1] ≤ τ →
      faceLiftPlane (Fseq i (by omega)) (γ τ) ≤ faceLiftPlane (Fseq (i + 1) hi) (γ τ) := by
    intro i hi τ hτge
    have hτ1_lo : 0 < ts[i + 1] := by
      rw [← hts_head]
      exact List.pairwise_iff_getElem.mp hts_sorted 0 (i + 1) (by omega) (by omega) (by omega)
    have hτ1_hi : ts[i + 1] < 1 := by
      rw [← hts_last]
      exact List.pairwise_iff_getElem.mp hts_sorted (i + 1) (ts.length - 1) (by omega) (by omega) (by omega)
    have hτ12 : ts[i + 1] < ts[i + 2] :=
      List.pairwise_iff_getElem.mp hts_sorted (i + 1) (i + 2) (by omega) hi (by omega)
    have hτ01 : ts[i] < ts[i + 1] :=
      List.pairwise_iff_getElem.mp hts_sorted i (i + 1) (by omega) (by omega) (by omega)
    exact junction_liftPlane_mono K hloc (hF_mem i (by omega)) (hF_mem (i + 1) hi)
      hτ1_lo hτ1_hi hτ12 hτge hγ_no_vert
      (hF_cov i (by omega) ts[i + 1] (le_of_lt hτ01) le_rfl)
      (hF_cov (i + 1) hi ts[i + 1] le_rfl (le_of_lt hτ12))
      (hF_cov (i + 1) hi ts[i + 2] (le_of_lt hτ12) le_rfl)
  -- Telescope from i = 0 to i = ts.length - 2 at τ = 1!
  have htelescope : ∀ (k : ℕ) (hk : k + 1 < ts.length),
      faceLiftPlane (Fseq 0 (by omega)) (γ 1) ≤ faceLiftPlane (Fseq k hk) (γ 1) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep_le k hk 1 (hts_bounds _ (List.getElem_mem _)).2
      exact le_trans h1 h2
  have hfinal := htelescope (ts.length - 2) (by omega)
  have hγ1 : γ 1 = v := by simp [γ]
  rw [hγ1, hF0_eq, faceLiftPlane_triple (ne_of_gt hcr₀)] at hfinal
  -- Evaluate faceLiftPlane (Fseq (ts.length - 2)) v = normSq v!
  obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card _ (hF_mem (ts.length - 2) (by omega)))
  have hcr_nz := K.faces_nondeg a b c (hfeq ▸ hF_mem (ts.length - 2) (by omega)) hab hac hbc
  rw [hfeq, faceLiftPlane_triple hcr_nz] at hfinal
  rw [hfeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hFlast_v
  have hverts := liftPlane_vertices hcr_nz
  rcases hFlast_v with rfl | rfl | rfl <;> linarith

/-! ### Existence of a Delaunay triangulation from any `ConvexHullTri V` -/

/-- Any `ConvexHullTri V` can be converted to a Delaunay triangulation `IsDelaunay K'`
by minimizing the parabolic lifting energy `∑ faceLift` over the finite set of triangulations! -/
theorem exists_delaunay_of_convexHullTri {V : Finset Pt} (K_init : ConvexHullTri V) :
    ∃ K : ConvexHullTri V, IsDelaunay K := by
  -- Every ConvexHullTri V is uniquely determined by its face set F ⊆ V.powersetCard 3!
  let validFaceSets : Finset (Finset (Finset Pt)) :=
    (V.powersetCard 3).powerset.filter (fun F => ∃ K : ConvexHullTri V, K.faces = F)
  have hinit_in : K_init.faces ∈ validFaceSets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun f hf =>
      Finset.mem_powersetCard.mpr ⟨K_init.faces_sub f hf, K_init.faces_card f hf⟩, ⟨K_init, rfl⟩⟩
  obtain ⟨F_min, hFmin_in, hFmin_le⟩ :=
    Finset.exists_min_image validFaceSets (fun F => ∑ f ∈ F, faceLift f) ⟨K_init.faces, hinit_in⟩
  obtain ⟨K_min, hKmin_eq⟩ := (Finset.mem_filter.mp hFmin_in).2
  refine ⟨K_min, local_delaunay_implies_empty_circumdisk K_min ?_⟩
  intro a b c d he hf1 hf2 hc hd
  by_contra hgt; push Not at hgt
  obtain ⟨K', hK'_lt⟩ := convexHullTri_flip_strict_decrease K_min he hf1 hf2 hc hd hgt
  have hK'_in : K'.faces ∈ validFaceSets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun f hf =>
      Finset.mem_powersetCard.mpr ⟨K'.faces_sub f hf, K'.faces_card f hf⟩, ⟨K', rfl⟩⟩
  have hle := hFmin_le K'.faces hK'_in
  rw [hKmin_eq] at hK'_lt
  linarith

/-! ### Empty-disk edge criterion (`known:del`) -/

/-- Theorem 2.5 (`known:del`, empty-disk edge criterion):
If a closed disk `B(O, r)` (`r > 0`) contains two distinct points `a, b ∈ V` on its boundary
circle (`distSq O a = r^2`, `distSq O b = r^2`) and strictly excludes every other point
`v ∈ V \ {a, b}` (`distSq O v > r^2`), then `s(a, b)` belongs to EVERY Delaunay triangulation
of `V`! -/
theorem empty_disk_edge_in_delaunay {V : Finset Pt} {K : ConvexHullTri V} (hdel : IsDelaunay K)
    {a b O : Pt} {r : ℝ} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hOa : distSq O a = r ^ 2) (hOb : distSq O b = r ^ 2)
    (hstrict : ∀ v ∈ V, v ≠ a → v ≠ b → r ^ 2 < distSq O v) :
    s(a, b) ∈ K.edges := by
  by_contra hnot
  -- Define affine function φ(x) = 2 ⟨O, x⟩ + r² - ‖O‖², so normSq x - φ x = distSq O x - r²!
  let φ : Pt → ℝ := fun x => 2 * (O 0 * x 0 + O 1 * x 1) + r ^ 2 - normSq O
  have hφ_diff : ∀ x : Pt, normSq x - φ x = distSq O x - r ^ 2 := by
    intro x; dsimp only [φ]; unfold normSq distSq; ring
  have hφ_a : φ a = normSq a := by linarith [hφ_diff a]
  have hφ_b : φ b = normSq b := by linarith [hφ_diff b]
  have hφ_lt : ∀ v ∈ V, v ≠ a → v ≠ b → φ v < normSq v := by
    intro v hv hva hvb; linarith [hφ_diff v, hstrict v hv hva hvb]
  have hφ_aff3 : ∀ u v w : Pt, ∀ α β γ : ℝ, α + β + γ = 1 →
      φ (α • u + β • v + γ • w) = α * φ u + β * φ v + γ * φ w := by
    intro u v w α β γ hsum; dsimp only [φ]
    change 2 * (O 0 * (α * u 0 + β * v 0 + γ * w 0) + O 1 * (α * u 1 + β * v 1 + γ * w 1)) +
      r ^ 2 - normSq O = _
    linear_combination -(r ^ 2 - normSq O) * hsum
  -- Midpoint m = (1/2) a + (1/2) b ∈ convexHull V lies in some face f = {u, v, w} ∈ K.faces!
  let m : Pt := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hm_conv : m ∈ convexHull ℝ (V : Set Pt) :=
    convex_convexHull ℝ (V : Set Pt) (subset_convexHull _ _ ha) (subset_convexHull _ _ hb)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f, hf, hm_f⟩ := K.covers m hm_conv
  obtain ⟨u, v, w, huv, huw, hvw, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card f hf)
  have hcr_nz := K.faces_nondeg u v w (hfeq ▸ hf) huv huw hvw
  obtain ⟨u', v', w', hfeq', hcr'⟩ : ∃ u' v' w' : Pt, f = {u', v', w'} ∧ 0 < cross2 u' v' w' := by
    rcases lt_or_gt_of_ne hcr_nz with hneg | hpos
    · exact ⟨u, w, v, by rw [hfeq]; ext x; simp; tauto, by unfold cross2 at hneg ⊢; linarith⟩
    · exact ⟨u, v, w, hfeq, hpos⟩
  have hu'V : u' ∈ V := K.faces_sub f hf (by rw [hfeq']; simp)
  have hv'V : v' ∈ V := K.faces_sub f hf (by rw [hfeq']; simp)
  have hw'V : w' ∈ V := K.faces_sub f hf (by rw [hfeq']; simp)
  -- Since K is Delaunay, liftPlane u' v' w' x ≤ normSq x for x ∈ {a, b}!
  have hL_le : ∀ x ∈ V, liftPlane u' v' w' x ≤ normSq x := by
    intro x hx
    have hrad := hdel.empty_circumdisk u' v' w' (hfeq' ▸ hf) hcr' x hx
    have hdet := inCircleDet_eq_circumradius (ne_of_gt hcr') x
    have hsub := liftPlane_sub_normSq (ne_of_gt hcr') x
    have hdet_le : inCircleDet u' v' w' x ≤ 0 := by nlinarith only [hcr', hrad, hdet]
    have hdiv_le : inCircleDet u' v' w' x / cross2 u' v' w' ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hdet_le (le_of_lt hcr')
    linarith
  -- Upper bound on liftPlane u' v' w' m:
  have hL_m_le : liftPlane u' v' w' m ≤ φ m := by
    have h1 := liftPlane_affine (a := u') (b := v') (c := w') (p := a) (q := b) (1 / 2)
    have h2 : φ m = (1 / 2) * φ a + (1 / 2) * φ b := by
      have h := hφ_aff3 a b a (1 / 2) (1 / 2) 0 (by norm_num)
      simpa [m] using h
    have h1' : liftPlane u' v' w' m = (1 / 2) * liftPlane u' v' w' a + (1 / 2) * liftPlane u' v' w' b := by
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at h1
      exact h1
    linarith [hL_le a ha, hL_le b hb]
  -- Lower bound: m = α u' + β v' + γ w' with at least one positive weight on a vertex ∉ {a, b}!
  rcases (mem_closedTri_triple).mp (hfeq' ▸ hm_f) with ⟨α, β, γ, hα, hβ, hγ, hsum, hm_eq⟩
  have hL_m_eq : liftPlane u' v' w' m = α * normSq u' + β * normSq v' + γ * normSq w' := by
    rw [hm_eq]
    unfold liftPlane
    have hc1 : cross2 v' w' (α • u' + β • v' + γ • w') = α * cross2 u' v' w' := by
      unfold cross2
      change (w' 0 - v' 0) * ((α * u' 1 + β * v' 1 + γ * w' 1) - v' 1) -
        (w' 1 - v' 1) * ((α * u' 0 + β * v' 0 + γ * w' 0) - v' 0) = _
      linear_combination ((w' 0 - v' 0) * v' 1 - (w' 1 - v' 1) * v' 0) * hsum
    have hc2 : cross2 w' u' (α • u' + β • v' + γ • w') = β * cross2 u' v' w' := by
      unfold cross2
      change (u' 0 - w' 0) * ((α * u' 1 + β * v' 1 + γ * w' 1) - w' 1) -
        (u' 1 - w' 1) * ((α * u' 0 + β * v' 0 + γ * w' 0) - w' 0) = _
      linear_combination ((u' 0 - w' 0) * w' 1 - (u' 1 - w' 1) * w' 0) * hsum
    have hc3 : cross2 u' v' (α • u' + β • v' + γ • w') = γ * cross2 u' v' w' := by
      unfold cross2
      change (v' 0 - u' 0) * ((α * u' 1 + β * v' 1 + γ * w' 1) - u' 1) -
        (v' 1 - u' 1) * ((α * u' 0 + β * v' 0 + γ * w' 0) - u' 0) = _
      linear_combination ((v' 0 - u' 0) * u' 1 - (v' 1 - u' 1) * u' 0) * hsum
    rw [hc1, hc2, hc3]; field_simp [ne_of_gt hcr']
  have hφ_m_eq : φ m = α * φ u' + β * φ v' + γ * φ w' := by
    rw [hm_eq]; exact hφ_aff3 u' v' w' α β γ hsum
  have hle_pt : ∀ x ∈ V, φ x ≤ normSq x := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa; linarith
    · by_cases hxb : x = b
      · subst hxb; linarith
      · exact le_of_lt (hφ_lt x hx hxa hxb)
  -- Since α (normSq u' - φ u') + β (normSq v' - φ v') + γ (normSq w' - φ w') = liftPlane m - φ m ≤ 0,
  -- every vertex with positive weight must lie in {a, b}!
  have hzero_u : α * (normSq u' - φ u') = 0 := by
    have h1 := mul_nonneg hα (sub_nonneg.mpr (hle_pt u' hu'V))
    have h2 := mul_nonneg hβ (sub_nonneg.mpr (hle_pt v' hv'V))
    have h3 := mul_nonneg hγ (sub_nonneg.mpr (hle_pt w' hw'V))
    linarith
  have hzero_v : β * (normSq v' - φ v') = 0 := by
    have h1 := mul_nonneg hα (sub_nonneg.mpr (hle_pt u' hu'V))
    have h2 := mul_nonneg hβ (sub_nonneg.mpr (hle_pt v' hv'V))
    have h3 := mul_nonneg hγ (sub_nonneg.mpr (hle_pt w' hw'V))
    linarith
  have hzero_w : γ * (normSq w' - φ w') = 0 := by
    have h1 := mul_nonneg hα (sub_nonneg.mpr (hle_pt u' hu'V))
    have h2 := mul_nonneg hβ (sub_nonneg.mpr (hle_pt v' hv'V))
    have h3 := mul_nonneg hγ (sub_nonneg.mpr (hle_pt w' hw'V))
    linarith
  have hpos_in_ab : ∀ (c : ℝ) (x : Pt), x ∈ V → 0 < c → c * (normSq x - φ x) = 0 → x = a ∨ x = b := by
    intro c x hx hc0 hz
    by_contra h; push Not at h
    have hlt := hφ_lt x hx h.1 h.2
    nlinarith only [hc0, hz, hlt]
  -- At most 2 of {u', v', w'} can be in {a, b}, and if both a and b are in {u', v', w'} then s(a,b) ∈ K.edges!
  have hab_not_both : ¬(a ∈ ({u', v', w'} : Finset Pt) ∧ b ∈ ({u', v', w'} : Finset Pt)) := by
    rintro ⟨ha_f, hb_f⟩
    exact hnot (K.faces_edges f hf a (hfeq' ▸ ha_f) b (hfeq' ▸ hb_f) hab)
  -- Since m = (1/2) a + (1/2) b with a ≠ b, m ≠ a and m ≠ b!
  have hm_ne_a : m ≠ a := by
    intro h; apply hab; apply pt_ext
    · have h0 := congrArg (fun p : Pt => p 0) h; change (1/2) * a 0 + (1/2) * b 0 = a 0 at h0; linarith
    · have h1 := congrArg (fun p : Pt => p 1) h; change (1/2) * a 1 + (1/2) * b 1 = a 1 at h1; linarith
  have hm_ne_b : m ≠ b := by
    intro h; apply hab; apply pt_ext
    · have h0 := congrArg (fun p : Pt => p 0) h; change (1/2) * a 0 + (1/2) * b 0 = b 0 at h0; linarith
    · have h1 := congrArg (fun p : Pt => p 1) h; change (1/2) * a 1 + (1/2) * b 1 = b 1 at h1; linarith
  -- If all vertices with positive weight equal a, then m = a; if all equal b, then m = b;
  -- if one equals a and one equals b, then both a, b ∈ {u', v', w'}!
  have hall_in : ∀ (x : Pt) (c : ℝ), x ∈ ({u', v', w'} : Finset Pt) → x ∈ V → 0 ≤ c →
      c * (normSq x - φ x) = 0 → c = 0 ∨ (x = a ∨ x = b) := by
    intro x c _ hx hc0 hz
    rcases eq_or_lt_of_le hc0 with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (hpos_in_ab c x hx hpos hz)
  have hterm : ∀ (x : Pt) (c : ℝ) (y : Pt), (c = 0 ∨ x = y) → c • x = c • y := by
    rintro x c y (rfl | rfl)
    · simp
    · rfl
  by_cases ha_in : a ∈ ({u', v', w'} : Finset Pt)
  · have hb_not : b ∉ ({u', v', w'} : Finset Pt) := fun hb_in => hab_not_both ⟨ha_in, hb_in⟩
    have hu_a : α = 0 ∨ u' = a := (hall_in u' α (by simp) hu'V hα hzero_u).imp_right
      (fun h => h.resolve_right (fun he => hb_not (by rw [← he]; simp)))
    have hv_a : β = 0 ∨ v' = a := (hall_in v' β (by simp) hv'V hβ hzero_v).imp_right
      (fun h => h.resolve_right (fun he => hb_not (by rw [← he]; simp)))
    have hw_a : γ = 0 ∨ w' = a := (hall_in w' γ (by simp) hw'V hγ hzero_w).imp_right
      (fun h => h.resolve_right (fun he => hb_not (by rw [← he]; simp)))
    apply hm_ne_a
    rw [hm_eq, hterm u' α a hu_a, hterm v' β a hv_a, hterm w' γ a hw_a]
    apply pt_ext <;> (change α * a _ + β * a _ + γ * a _ = a _; linear_combination a _ * hsum)
  · have hu_b : α = 0 ∨ u' = b := (hall_in u' α (by simp) hu'V hα hzero_u).imp_right
      (fun h => h.resolve_left (fun he => ha_in (by rw [← he]; simp)))
    have hv_b : β = 0 ∨ v' = b := (hall_in v' β (by simp) hv'V hβ hzero_v).imp_right
      (fun h => h.resolve_left (fun he => ha_in (by rw [← he]; simp)))
    have hw_b : γ = 0 ∨ w' = b := (hall_in w' γ (by simp) hw'V hγ hzero_w).imp_right
      (fun h => h.resolve_left (fun he => ha_in (by rw [← he]; simp)))
    apply hm_ne_b
    rw [hm_eq, hterm u' α b hu_b, hterm v' β b hv_b, hterm w' γ b hw_b]
    apply pt_ext <;> (change α * b _ + β * b _ + γ * b _ = b _; linear_combination b _ * hsum)

end Conjectures.ArxivProblems.TriangularMinusOneAux
