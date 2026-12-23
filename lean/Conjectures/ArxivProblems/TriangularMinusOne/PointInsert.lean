import Conjectures.ArxivProblems.TriangularMinusOne.DiskTriBase

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Edge point insertion (`insert_point_openSeg`), general single-point insertion
(`insert_point_into_diskTri`), and finite point-set insertion (`insert_finset_into_diskTri`)
for `DiskTri V` in Section 2 of G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

private lemma openSeg_symm_aux (x y : Pt) : openSeg x y = openSeg y x := by
  ext q; constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    apply pt_ext
    · change (1 - t) * x 0 + t * y 0 = (1 - (1 - t)) * y 0 + (1 - t) * x 0; ring
    · change (1 - t) * x 1 + t * y 1 = (1 - (1 - t)) * y 1 + (1 - t) * x 1; ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    apply pt_ext
    · change (1 - t) * y 0 + t * x 0 = (1 - (1 - t)) * x 0 + (1 - t) * y 0; ring
    · change (1 - t) * y 1 + t * x 1 = (1 - (1 - t)) * x 1 + (1 - t) * y 1; ring

private lemma hcr_perm_aux {x y z x' y' z' : Pt} (h : ({x, y, z} : Finset Pt) = {x', y', z'})
    (e1 : x ≠ y) (e2 : x ≠ z) (e3 : y ≠ z) (hnz : cross2 x' y' z' ≠ 0) : cross2 x y z ≠ 0 := by
  have hx : x ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
  have hy : y ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
  have hz : z ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3
          | (intro h0; apply hnz; unfold cross2 at h0 ⊢; linarith)

private lemma hp_not_seg_self_aux {p x : Pt} (hxp : x ≠ p) : p ∉ openSeg x p := by
  rintro ⟨t, _, ht1, heq⟩
  apply hxp; apply pt_ext
  · have h0 := congrArg (fun q : Pt => q 0) heq; change p 0 = (1 - t) * x 0 + t * p 0 at h0; nlinarith only [h0, ht1]
  · have h1 := congrArg (fun q : Pt => q 1) heq; change p 1 = (1 - t) * x 1 + t * p 1 at h1; nlinarith only [h1, ht1]

private lemma hp_not_seg_rev_aux {p x : Pt} (hxp : x ≠ p) : p ∉ openSeg p x := by
  rintro ⟨t, ht0, _, heq⟩
  apply hxp; apply pt_ext
  · have h0 := congrArg (fun q : Pt => q 0) heq; change p 0 = (1 - t) * p 0 + t * x 0 at h0; nlinarith only [h0, ht0]
  · have h1 := congrArg (fun q : Pt => q 1) heq; change p 1 = (1 - t) * p 1 + t * x 1 at h1; nlinarith only [h1, ht0]

private lemma hp_not_fint_l_aux {p x y : Pt} (hxy : 0 < cross2 x p y) : p ∉ faceInt ({x, p, y} : Finset Pt) := by
  intro hmem
  have h := (mem_faceInt_iff_cross2 hxy).mp hmem
  have h0 : cross2 p y p = 0 := by unfold cross2; ring
  linarith [h.1]

private lemma hp_not_fint_r_aux {p x y : Pt} (hxy : 0 < cross2 p x y) : p ∉ faceInt ({p, x, y} : Finset Pt) := by
  intro hmem
  have h := (mem_faceInt_iff_cross2 hxy).mp hmem
  have h0 : cross2 y p p = 0 := by unfold cross2; ring
  linarith [h.2.1]

private lemma disj_openSeg_split_aux {a b p : Pt} (hab : a ≠ b) (hp_seg : p ∈ openSeg a b) :
    Disjoint (openSeg a p) (openSeg p b) := by
  rcases hp_seg with ⟨t, ht0, ht1, rfl⟩
  rw [Set.disjoint_left]; rintro q ⟨u, hu0, hu1, rfl⟩ ⟨v, hv0, hv1, heq⟩
  have hcol : u * t = t + v * (1 - t) := by
    have hx := congrArg (fun r : Pt => r 0) heq
    have hy := congrArg (fun r : Pt => r 1) heq
    change (1 - u) * a 0 + u * ((1 - t) * a 0 + t * b 0) = (1 - v) * ((1 - t) * a 0 + t * b 0) + v * b 0 at hx
    change (1 - u) * a 1 + u * ((1 - t) * a 1 + t * b 1) = (1 - v) * ((1 - t) * a 1 + t * b 1) + v * b 1 at hy
    have h1 : (b 0 - a 0) * (u * t - (t + v * (1 - t))) = 0 := by linarith
    have h2 : (b 1 - a 1) * (u * t - (t + v * (1 - t))) = 0 := by linarith
    by_cases h0 : b 0 - a 0 ≠ 0
    · linarith [(mul_eq_zero.mp h1).resolve_left h0]
    · push Not at h0
      have h01 : b 1 - a 1 ≠ 0 := fun h => hab (pt_ext (by linarith) (by linarith))
      linarith [(mul_eq_zero.mp h2).resolve_left h01]
  nlinarith only [ht0, ht1, hu0, hu1, hv0, hv1, hcol]

private lemma dist_add_openSeg_aux {a b p : Pt} (hp_seg : p ∈ openSeg a b) :
    dist a p + dist p b = dist a b := by
  rcases hp_seg with ⟨t, ht0, ht1, rfl⟩
  have h1 : distSq a ((1 - t) • a + t • b) = t ^ 2 * distSq a b := by
    unfold distSq
    change (a 0 - ((1 - t) * a 0 + t * b 0)) ^ 2 + (a 1 - ((1 - t) * a 1 + t * b 1)) ^ 2 = _
    ring
  have h2 : distSq ((1 - t) • a + t • b) b = (1 - t) ^ 2 * distSq a b := by
    unfold distSq
    change (((1 - t) * a 0 + t * b 0) - b 0) ^ 2 + (((1 - t) * a 1 + t * b 1) - b 1) ^ 2 = _
    ring
  rw [distSq_eq_dist_sq, distSq_eq_dist_sq] at h1 h2
  have htd1 : 0 ≤ t * dist a b := mul_nonneg (le_of_lt ht0) dist_nonneg
  have htd2 : 0 ≤ (1 - t) * dist a b := mul_nonneg (by linarith) dist_nonneg
  have hd1 : dist a ((1 - t) • a + t • b) = t * dist a b := by
    nlinarith only [h1, htd1, dist_nonneg (x := a) (y := (1 - t) • a + t • b)]
  have hd2 : dist ((1 - t) • a + t • b) b = (1 - t) * dist a b := by
    nlinarith only [h2, htd2, dist_nonneg (x := (1 - t) • a + t • b) (y := b)]
  linarith

private lemma edge_inc_side_card_eq {a b p z : Pt} (hab : a ≠ b) (haz : a ≠ z)
    (e' : Sym2 Pt) (hne_ab : e' ≠ s(a, b)) (hnodiag : ¬ e'.IsDiag) (hp_not_in_e : p ∉ e') :
    (({({a, p, z} : Finset Pt), {p, b, z}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)).card =
    (({({a, b, z} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)).card := by
  induction e' using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := fun h => hnodiag (by subst h; rfl)
    have hup : u ≠ p := fun h => hp_not_in_e (h ▸ Sym2.mem_mk_left u v)
    have hvp : v ≠ p := fun h => hp_not_in_e (h ▸ Sym2.mem_mk_right u v)
    have hsub_az : (∀ w ∈ s(u, v), w ∈ ({a, p, z} : Finset Pt)) ↔ s(u, v) = s(a, z) := by
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, hup, hvp, false_or]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> first | exact absurd rfl huv | simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    have hsub_bz : (∀ w ∈ s(u, v), w ∈ ({p, b, z} : Finset Pt)) ↔ s(u, v) = s(b, z) := by
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, hup, hvp, false_or]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> first | exact absurd rfl huv | simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    have hsub_abz : (∀ w ∈ s(u, v), w ∈ ({a, b, z} : Finset Pt)) ↔ s(u, v) = s(a, z) ∨ s(u, v) = s(b, z) := by
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
          first | exact absurd rfl huv | exact absurd rfl hne_ab | exact absurd Sym2.eq_swap hne_ab | simp
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp
    have hne_az_bz : s(a, z) ≠ s(b, z) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact haz h]
    by_cases h1 : s(u, v) = s(a, z)
    · have hL : (({({a, p, z} : Finset Pt), {p, b, z}} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{a, p, z}} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hw⟩ <;> [rfl; exact absurd (h1.symm.trans (hsub_bz.mp hw)) hne_az_bz]
        · rintro rfl; exact ⟨Or.inl rfl, hsub_az.mpr h1⟩
      have hR : (({({a, b, z} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{a, b, z}} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hsub_abz.mpr (Or.inl h1)⟩⟩
      rw [hL, hR]; simp
    · by_cases h2 : s(u, v) = s(b, z)
      · have hL : (({({a, p, z} : Finset Pt), {p, b, z}} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{p, b, z}} := by
          ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hw⟩ <;> [exact absurd (h2.symm.trans (hsub_az.mp hw)) hne_az_bz.symm; rfl]
          · rintro rfl; exact ⟨Or.inr rfl, hsub_bz.mpr h2⟩
        have hR : (({({a, b, z} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = {{a, b, z}} := by
          ext g; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hsub_abz.mpr (Or.inr h2)⟩⟩
        rw [hL, hR]; simp
      · have hL : (({({a, p, z} : Finset Pt), {p, b, z}} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = ∅ := by
          ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hw <;> [exact h1 (hsub_az.mp hw); exact h2 (hsub_bz.mp hw)]
        have hR : (({({a, b, z} : Finset Pt)} : Finset (Finset Pt)).filter (fun g => ∀ w ∈ s(u, v), w ∈ g)) = ∅ := by
          ext g; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro rfl hw; rcases hsub_abz.mp hw with h | h <;> [exact h1 h; exact h2 h]
        rw [hL, hR]

set_option maxHeartbeats 800000 in
/-- Boundary-edge case (`edgeInc = 1`) of `insert_point_openSeg`. -/
private lemma insert_point_openSeg_bdry {V : Finset Pt} (K : DiskTri V) {p a b : Pt}
    (hpV : p ∉ V) (he : s(a, b) ∈ K.edges) (hp_seg : p ∈ openSeg a b)
    (hinc1 : edgeInc K.toPlanarComplex s(a, b) = 1) :
    ∃ K' : DiskTri (insert p V),
      K'.region = K.region ∧
      K'.totalNormArea = K.totalNormArea ∧
      K'.totalPerim = K.totalPerim ∧
      K'.bdryEdges = insert s(a, p) (insert s(p, b) (K.bdryEdges.erase s(a, b))) := by
  have hab : a ≠ b := fun h => K.edges_nodiag s(a, b) he (by subst h; rfl)
  have hp_not_e : ∀ x : Pt, s(x, p) ∉ K.edges := fun x h => hpV (K.edges_sub _ h p (Sym2.mem_mk_right x p))
  have hdisj_ap_pb : Disjoint (openSeg a p) (openSeg p b) := disj_openSeg_split_aux hab hp_seg
  have hdist_add : dist a p + dist p b = dist a b := dist_add_openSeg_aux hp_seg
  obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hinc1
  have hf_in : f ∈ incFaces K.toPlanarComplex s(a, b) := by rw [hf_eq]; simp
  have hfK : f ∈ K.faces := (Finset.mem_filter.mp hf_in).1
  have ha_f : a ∈ f := (Finset.mem_filter.mp hf_in).2 a (Sym2.mem_mk_left a b)
  have hb_f : b ∈ f := (Finset.mem_filter.mp hf_in).2 b (Sym2.mem_mk_right a b)
  have hfer_card : ((f.erase a).erase b).card = 1 := by
    have h1 := K.faces_card f hfK
    have h2 := Finset.card_erase_of_mem ha_f
    have hb_er : b ∈ f.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f⟩
    have h3 := Finset.card_erase_of_mem hb_er
    omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hfer_card
  have hc_in : c ∈ (f.erase a).erase b := by rw [hc_eq]; simp
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc_in).symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_in)).symm
  have hc_f : c ∈ f := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_in)
  have hf_triple : f = {a, b, c} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a; · exact Or.inl hxa
      by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
      have hxer : x ∈ (f.erase a).erase b := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
      rw [hc_eq, Finset.mem_singleton] at hxer; exact Or.inr (Or.inr hxer)
    · rintro (rfl | rfl | rfl) <;> assumption
  have hcV : c ∈ V := K.faces_sub f hfK hc_f
  have hcp : c ≠ p := fun h => hpV (h ▸ hcV)
  have hcr_nz : cross2 a b c ≠ 0 := K.faces_nondeg a b c (hf_triple ▸ hfK) hab hac hbc
  -- WLOG orient (a', b') so 0 < cross2 a' b' c!
  obtain ⟨a', b', hab_eq, hcr', hp_seg'⟩ : ∃ a' b' : Pt, s(a', b') = s(a, b) ∧ 0 < cross2 a' b' c ∧ p ∈ openSeg a' b' := by
    rcases lt_or_gt_of_ne hcr_nz with hneg | hpos
    · refine ⟨b, a, Sym2.eq_swap, by unfold cross2 at hneg ⊢; linarith, ?_⟩
      rw [openSeg_symm_aux]; exact hp_seg
    · exact ⟨a, b, rfl, hpos, hp_seg⟩
  -- Replace a, b with a', b' cleanly by destructuring hab_eq:
  have ha'b' : a' ≠ b' := fun h => by subst h; unfold cross2 at hcr'; linarith
  have ha'c : a' ≠ c := fun h => by subst h; unfold cross2 at hcr'; linarith
  have hb'c : b' ≠ c := fun h => by subst h; unfold cross2 at hcr'; linarith
  have ha'V : a' ∈ V := K.edges_sub _ he a' (by rw [← hab_eq]; exact Sym2.mem_mk_left a' b')
  have hb'V : b' ∈ V := K.edges_sub _ he b' (by rw [← hab_eq]; exact Sym2.mem_mk_right a' b')
  have ha'p : a' ≠ p := fun h => hpV (h ▸ ha'V)
  have hb'p : b' ≠ p := fun h => hpV (h ▸ hb'V)
  have hf_eq' : f = {a', b', c} := by
    rw [hf_triple]; rw [Sym2.eq_iff] at hab_eq
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ext x; simp; tauto
  have he' : s(a', b') ∈ K.edges := hab_eq ▸ he
  have hAC_e : s(a', c) ∈ K.edges := K.faces_edges f hfK a' (by rw [hf_eq']; simp) c (by rw [hf_eq']; simp) ha'c
  have hBC_e : s(b', c) ∈ K.edges := K.faces_edges f hfK b' (by rw [hf_eq']; simp) c (by rw [hf_eq']; simp) hb'c
  have hne_AB_AC : s(a', b') ≠ s(a', c) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hb'c h; exact ha'c h]
  have hne_AB_BC : s(a', b') ≠ s(b', c) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ha'b' h; exact ha'c h]
  have ⟨⟨hcr1, hcr2, hsum_cr⟩, hcl_eq, hfi_eq, hseg_eq⟩ := tri_split_edge hcr' hp_seg'
  have hsub_disj_f : ∀ {S : Set Pt}, Disjoint S (faceInt {a', b', c}) →
      Disjoint S (faceInt {a', p, c}) ∧ Disjoint S (faceInt {p, b', c}) ∧ Disjoint S (openSeg p c) := by
    intro S hS; rw [hfi_eq] at hS
    exact ⟨hS.mono_right (fun _ h => Or.inl (Or.inl h)),
      hS.mono_right (fun _ h => Or.inl (Or.inr h)),
      hS.mono_right (fun _ h => Or.inr h)⟩
  have hsub_disj_e : ∀ {S : Set Pt}, Disjoint S (openSeg a' b') →
      p ∉ S ∧ Disjoint S (openSeg a' p) ∧ Disjoint S (openSeg p b') := by
    intro S hS; rw [hseg_eq] at hS
    exact ⟨fun hpS => Set.disjoint_left.mp hS hpS (Or.inl (Or.inl rfl)),
      hS.mono_right (fun _ h => Or.inl (Or.inr h)),
      hS.mono_right (fun _ h => Or.inr h)⟩
  have hdisj_pc_apc : Disjoint (openSeg p c) (faceInt {a', p, c}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hcr1).mp hq
    have h0 : cross2 p c ((1 - t) • p + t • c) = 0 := by
      unfold cross2; change (c 0 - p 0) * (((1 - t) * p 1 + t * c 1) - p 1) -
        (c 1 - p 1) * (((1 - t) * p 0 + t * c 0) - p 0) = 0; ring
    linarith [h.1]
  have hdisj_pc_pbc : Disjoint (openSeg p c) (faceInt {p, b', c}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hcr2).mp hq
    have h0 : cross2 c p ((1 - t) • p + t • c) = 0 := by
      unfold cross2; change (p 0 - c 0) * (((1 - t) * p 1 + t * c 1) - c 1) -
        (p 1 - c 1) * (((1 - t) * p 0 + t * c 0) - c 0) = 0; ring
    linarith [h.2.1]
  have hdisj_apc_pbc : Disjoint (faceInt {a', p, c}) (faceInt {p, b', c}) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_faceInt_iff_cross2 hcr1).mp h1
    have h2' := (mem_faceInt_iff_cross2 hcr2).mp h2
    have hsym : cross2 c p q = -cross2 p c q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hdisj_ap_pb' : Disjoint (openSeg a' p) (openSeg p b') := by
    rw [Sym2.eq_iff] at hab_eq
    rcases hab_eq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha', hb']; exact hdisj_ap_pb
    · rw [ha', hb', openSeg_symm_aux b p, openSeg_symm_aux p a]; exact hdisj_ap_pb.symm
  have hdisj_e_f_own : Disjoint (openSeg a' b') (faceInt {a', b', c}) :=
    K.disj_e_f s(a', b') he' f hfK |> fun h => by rwa [hf_eq'] at h
  set E_rem := K.edges.erase s(a', b')
  set F_rem := K.faces.erase f
  have hK0_ex : ∃ K0 : PlanarComplex (insert p V),
      K0.edges = insert s(a', p) (insert s(p, b') (insert s(p, c) E_rem)) ∧
      K0.faces = insert {a', p, c} (insert {p, b', c} F_rem) := by
    refine ⟨{
      edges := insert s(a', p) (insert s(p, b') (insert s(p, c) E_rem))
      faces := insert {a', p, c} (insert {p, b', c} F_rem)
      edges_sub := fun e' he'' => by
        rcases Finset.mem_insert.mp he'' with rfl | h1
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [ha'V]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hb'V]
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hcV]
        intro v hv; exact Finset.mem_insert_of_mem (K.edges_sub e' (Finset.mem_of_mem_erase h3) v hv)
      edges_nodiag := fun e' he'' => by
        rcases Finset.mem_insert.mp he'' with rfl | h1; · exact ha'p
        rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hb'p.symm
        rcases Finset.mem_insert.mp h2 with rfl | h3; · exact hcp.symm
        exact K.edges_nodiag e' (Finset.mem_of_mem_erase h3)
      faces_card := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · rw [Finset.card_insert_of_notMem (by simp [ha'p, ha'c]), Finset.card_insert_of_notMem (by simp [hcp.symm]), Finset.card_singleton]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · rw [Finset.card_insert_of_notMem (by simp [hb'p.symm, hcp.symm]), Finset.card_insert_of_notMem (by simp [hb'c]), Finset.card_singleton]
        exact K.faces_card g (Finset.mem_of_mem_erase h2)
      faces_sub := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [ha'V, hcV]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [hb'V, hcV]
        intro v hv; exact Finset.mem_insert_of_mem (K.faces_sub g (Finset.mem_of_mem_erase h2) hv)
      faces_edges := fun g hg u hu v hv huv => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩)))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩)))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact absurd rfl huv
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩)))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩)))
          · exact absurd rfl huv
        have hgK := Finset.mem_of_mem_erase h2
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨?_, K.faces_edges g hgK u hu v hv huv⟩)))
        intro heq
        have hg_in : g ∈ incFaces K.toPlanarComplex s(a, b) := Finset.mem_filter.mpr
          ⟨hgK, fun w hw => by rw [← hab_eq, ← heq, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
        rw [hf_eq, Finset.mem_singleton] at hg_in
        exact (Finset.ne_of_mem_erase h2) hg_in
      faces_nondeg := fun x y z hg hxy hxz hyz => by
        rcases Finset.mem_insert.mp hg with heq | h1
        · exact hcr_perm_aux heq hxy hxz hyz (ne_of_gt hcr1)
        rcases Finset.mem_insert.mp h1 with heq | h2
        · exact hcr_perm_aux heq hxy hxz hyz (ne_of_gt hcr2)
        exact K.faces_nondeg x y z (Finset.mem_of_mem_erase h2) hxy hxz hyz
      disj_v_e := fun v hv e' he'' => by
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · rcases Finset.mem_insert.mp he'' with rfl | h1; · exact hp_not_seg_self_aux ha'p
          rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hp_not_seg_rev_aux hb'p
          rcases Finset.mem_insert.mp h2 with rfl | h3; · exact hp_not_seg_rev_aux hcp
          exact (hsub_disj_e (K.disj_e_e e' (Finset.mem_of_mem_erase h3) s(a', b') he' (Finset.ne_of_mem_erase h3))).1
        · rcases Finset.mem_insert.mp he'' with rfl | h1
          · exact fun hmem => K.disj_v_e v hvV s(a', b') he' (by change v ∈ openSeg a' b'; rw [hseg_eq]; exact Or.inl (Or.inr hmem))
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact fun hmem => K.disj_v_e v hvV s(a', b') he' (by change v ∈ openSeg a' b'; rw [hseg_eq]; exact Or.inr hmem)
          rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact fun hmem => K.disj_v_f v hvV f hfK (by rw [hf_eq', hfi_eq]; exact Or.inr hmem)
          exact K.disj_v_e v hvV e' (Finset.mem_of_mem_erase h3)
      disj_v_f := fun v hv g hg => by
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · rcases Finset.mem_insert.mp hg with rfl | h1; · exact hp_not_fint_l_aux hcr1
          rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hp_not_fint_r_aux hcr2
          exact (hsub_disj_e (K.disj_e_f s(a', b') he' g (Finset.mem_of_mem_erase h2)).symm).1
        · rcases Finset.mem_insert.mp hg with rfl | h1
          · exact fun hmem => K.disj_v_f v hvV f hfK (by rw [hf_eq', hfi_eq]; exact Or.inl (Or.inl hmem))
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact fun hmem => K.disj_v_f v hvV f hfK (by rw [hf_eq', hfi_eq]; exact Or.inl (Or.inr hmem))
          exact K.disj_v_f v hvV g (Finset.mem_of_mem_erase h2)
      disj_e_e := fun e₁ h1 e₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp h2a with rfl | h2b; · exact hdisj_ap_pb'
          rcases Finset.mem_insert.mp h2b with rfl | h2c
          · exact (hsub_disj_e (hsub_disj_f hdisj_e_f_own).2.2.symm).2.1.symm
          exact (hsub_disj_e (K.disj_e_e e₂ (Finset.mem_of_mem_erase h2c) s(a', b') he' (Finset.ne_of_mem_erase h2c))).2.1.symm
        · rcases Finset.mem_insert.mp h1a with rfl | h1b; · exact hdisj_ap_pb'.symm
          rcases Finset.mem_insert.mp h1b with rfl | h1c
          · exact (hsub_disj_e (hsub_disj_f hdisj_e_f_own).2.2.symm).2.1
          exact (hsub_disj_e (K.disj_e_e e₁ (Finset.mem_of_mem_erase h1c) s(a', b') he' (Finset.ne_of_mem_erase h1c))).2.1
        · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact absurd rfl hne
          · rcases Finset.mem_insert.mp h2b with rfl | h2c
            · exact (hsub_disj_e (hsub_disj_f hdisj_e_f_own).2.2.symm).2.2.symm
            exact (hsub_disj_e (K.disj_e_e e₂ (Finset.mem_of_mem_erase h2c) s(a', b') he' (Finset.ne_of_mem_erase h2c))).2.2.symm
          · rcases Finset.mem_insert.mp h1b with rfl | h1c
            · exact (hsub_disj_e (hsub_disj_f hdisj_e_f_own).2.2.symm).2.2
            exact (hsub_disj_e (K.disj_e_e e₁ (Finset.mem_of_mem_erase h1c) s(a', b') he' (Finset.ne_of_mem_erase h1c))).2.2
          · rcases Finset.mem_insert.mp h1b with rfl | h1c <;> rcases Finset.mem_insert.mp h2b with rfl | h2c
            · exact absurd rfl hne
            · exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_e_f e₂ (Finset.mem_of_mem_erase h2c) f hfK)).2.2.symm
            · exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_e_f e₁ (Finset.mem_of_mem_erase h1c) f hfK)).2.2
            · exact K.disj_e_e e₁ (Finset.mem_of_mem_erase h1c) e₂ (Finset.mem_of_mem_erase h2c) hne
      disj_e_f := fun e' he'' g hg => by
        rcases Finset.mem_insert.mp he'' with rfl | he1
        · rcases Finset.mem_insert.mp hg with rfl | hg1
          · exact (hsub_disj_e (hsub_disj_f hdisj_e_f_own).1.symm).2.1.symm
          rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · exact (hsub_disj_e (hsub_disj_f hdisj_e_f_own).2.1.symm).2.1.symm
          exact (hsub_disj_e (K.disj_e_f s(a', b') he' g (Finset.mem_of_mem_erase hg2)).symm).2.1.symm
        rcases Finset.mem_insert.mp he1 with rfl | he2
        · rcases Finset.mem_insert.mp hg with rfl | hg1
          · exact (hsub_disj_e (hsub_disj_f hdisj_e_f_own).1.symm).2.2.symm
          rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · exact (hsub_disj_e (hsub_disj_f hdisj_e_f_own).2.1.symm).2.2.symm
          exact (hsub_disj_e (K.disj_e_f s(a', b') he' g (Finset.mem_of_mem_erase hg2)).symm).2.2.symm
        rcases Finset.mem_insert.mp he2 with rfl | he3
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact hdisj_pc_apc
          rcases Finset.mem_insert.mp hg1 with rfl | hg2; · exact hdisj_pc_pbc
          exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_f_f g (Finset.mem_of_mem_erase hg2) f hfK (Finset.ne_of_mem_erase hg2))).2.2.symm
        · rcases Finset.mem_insert.mp hg with rfl | hg1
          · exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_e_f e' (Finset.mem_of_mem_erase he3) f hfK)).1
          rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_e_f e' (Finset.mem_of_mem_erase he3) f hfK)).2.1
          exact K.disj_e_f e' (Finset.mem_of_mem_erase he3) g (Finset.mem_of_mem_erase hg2)
      disj_f_f := fun g₁ h1 g₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp h2a with rfl | h2b; · exact hdisj_apc_pbc
          exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_f_f g₂ (Finset.mem_of_mem_erase h2b) f hfK (Finset.ne_of_mem_erase h2b))).1.symm
        · rcases Finset.mem_insert.mp h1a with rfl | h1b; · exact hdisj_apc_pbc.symm
          exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_f_f g₁ (Finset.mem_of_mem_erase h1b) f hfK (Finset.ne_of_mem_erase h1b))).1
        · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact absurd rfl hne
          · exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_f_f g₂ (Finset.mem_of_mem_erase h2b) f hfK (Finset.ne_of_mem_erase h2b))).2.1.symm
          · exact (hsub_disj_f (by rw [← hf_eq']; exact K.disj_f_f g₁ (Finset.mem_of_mem_erase h1b) f hfK (Finset.ne_of_mem_erase h1b))).2.1
          · exact K.disj_f_f g₁ (Finset.mem_of_mem_erase h1b) g₂ (Finset.mem_of_mem_erase h2b) hne }, rfl, rfl⟩
  obtain ⟨K0, hK0_edges, hK0_faces⟩ := hK0_ex
  have hf_ne : ({a', p, c} : Finset Pt) ≠ {p, b', c} := by
    intro h; have ha : a' ∈ ({p, b', c} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> [exact ha'p rfl; exact ha'b' rfl; exact ha'c rfl]
  have hcov : ∀ x : Pt, x ∈ K.region ↔ ∃ g ∈ K0.faces, x ∈ closedTri g := by
    intro x; rw [K.covers x, hK0_faces]
    constructor
    · rintro ⟨g, hg, hgx⟩
      by_cases hgf : g = f
      · subst hgf; rw [hf_eq', hcl_eq] at hgx
        rcases hgx with h1 | h2
        · exact ⟨{a', p, c}, Finset.mem_insert_self _ _, h1⟩
        · exact ⟨{p, b', c}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h2⟩
      · exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, hg⟩)), hgx⟩
    · rintro ⟨g, hg, hgx⟩
      rcases Finset.mem_insert.mp hg with rfl | h1
      · exact ⟨f, hfK, by rw [hf_eq', hcl_eq]; exact Or.inl hgx⟩
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact ⟨f, hfK, by rw [hf_eq', hcl_eq]; exact Or.inr hgx⟩
      exact ⟨g, Finset.mem_of_mem_erase h2, hgx⟩
  have hinc_ap : edgeInc K0 s(a', p) = 1 := by
    have h : incFaces K0 s(a', p) = {{a', p, c}} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hg, hall⟩
        · rfl
        · exfalso; have ha := hall a' (Sym2.mem_mk_left a' p)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> [exact ha'p rfl; exact ha'b' rfl; exact ha'c rfl]
        · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase hg) (hall p (Sym2.mem_mk_right a' p)))
      · rintro rfl; exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
    unfold edgeInc; rw [h, Finset.card_singleton]
  have hinc_pb : edgeInc K0 s(p, b') = 1 := by
    have h : incFaces K0 s(p, b') = {{p, b', c}} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hg, hall⟩
        · exfalso; have hb := hall b' (Sym2.mem_mk_right p b')
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl <;> [exact ha'b' rfl; exact hb'p rfl; exact hb'c rfl]
        · rfl
        · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase hg) (hall p (Sym2.mem_mk_left p b')))
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
    unfold edgeInc; rw [h, Finset.card_singleton]
  have hinc_pc : edgeInc K0 s(p, c) = 2 := by
    have h : incFaces K0 s(p, c) = {{a', p, c}, {p, b', c}} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hg, hall⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase hg) (hall p (Sym2.mem_mk_left p c)))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
        · exact ⟨Or.inr (Or.inl rfl), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
    unfold edgeInc; rw [h, Finset.card_pair hf_ne]
  have hinc_rem : ∀ e' ∈ E_rem, edgeInc K0 e' = edgeInc K.toPlanarComplex e' := by
    intro e' he''
    have heK : e' ∈ K.edges := Finset.mem_of_mem_erase he''
    have hne_ab : e' ≠ s(a', b') := Finset.ne_of_mem_erase he''
    have hp_not_in_e : p ∉ e' := fun h => hpV (K.edges_sub e' heK p h)
    have hfilt_K : incFaces K.toPlanarComplex e' =
        (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g)) ∪
        (({f} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
      ext g; simp only [incFaces, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, F_rem, Finset.mem_erase]
      by_cases hgf : g = f <;> simp [hgf, hfK]
    have hfilt_K0 : incFaces K0 e' =
        (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g)) ∪
        (({({a', p, c} : Finset Pt), {p, b', c}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, hp⟩
        · exact Or.inr ⟨Or.inl h, hp⟩
        · exact Or.inr ⟨Or.inr h, hp⟩
        · exact Or.inl ⟨h, hp⟩
      · rintro (⟨h, hp⟩ | ⟨h | h, hp⟩)
        · exact ⟨Or.inr (Or.inr h), hp⟩
        · exact ⟨Or.inl h, hp⟩
        · exact ⟨Or.inr (Or.inl h), hp⟩
    have hdisj_K : Disjoint (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g))
        (({f} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      simp only [Finset.mem_filter, Finset.mem_singleton, F_rem, Finset.mem_erase] at h1 h2
      exact h1.1.1 h2.1
    have hdisj_K0 : Disjoint (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g))
        (({({a', p, c} : Finset Pt), {p, b', c}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, F_rem, Finset.mem_erase] at h1 h2
      rcases h2.1 with rfl | rfl
      · exact hpV (K.faces_sub _ h1.1.2 (by simp))
      · exact hpV (K.faces_sub _ h1.1.2 (by simp))
    have hcard_eq : (({({a', p, c} : Finset Pt), {p, b', c}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)).card =
        (({f} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)).card := by
      rw [hf_eq']
      exact edge_inc_side_card_eq ha'b' ha'c e' hne_ab (K.edges_nodiag e' heK) hp_not_in_e
    unfold edgeInc
    rw [hfilt_K0, hfilt_K, Finset.card_union_of_disjoint hdisj_K0,
        Finset.card_union_of_disjoint hdisj_K, hcard_eq]
  have hinc : ∀ e' ∈ K0.edges, edgeInc K0 e' = 1 ∨ edgeInc K0 e' = 2 := by
    intro e' he''
    rw [hK0_edges] at he''
    rcases Finset.mem_insert.mp he'' with rfl | h1; · exact Or.inl hinc_ap
    rcases Finset.mem_insert.mp h1 with rfl | h2; · exact Or.inl hinc_pb
    rcases Finset.mem_insert.mp h2 with rfl | h3; · exact Or.inr hinc_pc
    rw [hinc_rem e' h3]; exact K.inc_one_or_two e' (Finset.mem_of_mem_erase h3)
  have hbdry_eq : K0.edges.filter (fun e' => edgeInc K0 e' = 1) =
      insert s(a', p) (insert s(p, b') (K.bdryEdges.erase s(a', b'))) := by
    ext e'; simp only [DiskTri.bdryEdges, hK0_edges, Finset.mem_filter, Finset.mem_insert, E_rem, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | rfl | rfl | ⟨hne, heK⟩, h1⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · omega
      · exact Or.inr (Or.inr ⟨hne, heK, by rwa [← hinc_rem e' (Finset.mem_erase.mpr ⟨hne, heK⟩)]⟩)
    · rintro (rfl | rfl | ⟨hne, heK, h1⟩)
      · exact ⟨Or.inl rfl, hinc_ap⟩
      · exact ⟨Or.inr (Or.inl rfl), hinc_pb⟩
      · exact ⟨Or.inr (Or.inr (Or.inr ⟨hne, heK⟩)), by rwa [hinc_rem e' (Finset.mem_erase.mpr ⟨hne, heK⟩)]⟩
  have hne_ap_pb : s(a', p) ≠ s(p, b') := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ha'p h; exact ha'b' h]
  have hne_ap_bd : s(a', p) ∉ K.bdryEdges.erase s(a', b') := fun h =>
    hp_not_e a' (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
  have hne_pb_bd : s(p, b') ∉ K.bdryEdges.erase s(a', b') := fun h =>
    hp_not_e b' (by rw [show s(b', p) = s(p, b') from Sym2.eq_swap]; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1)
  have hab_in_bd : s(a', b') ∈ K.bdryEdges := Finset.mem_filter.mpr ⟨he', hab_eq ▸ hinc1⟩
  have hbdry_card : (K0.edges.filter (fun e' => edgeInc K0 e' = 1)).card = K.bdryEdges.card + 1 := by
    rw [hbdry_eq, Finset.card_insert_of_notMem (by simp [hne_ap_pb, hne_ap_bd]),
        Finset.card_insert_of_notMem hne_pb_bd]
    have h := Finset.card_erase_add_one hab_in_bd; omega
  have hF_card : K0.faces.card = K.faces.card + 1 := by
    rw [hK0_faces]
    have h1 : ({p, b', c} : Finset Pt) ∉ F_rem := fun h => hpV (K.faces_sub _ (Finset.mem_of_mem_erase h) (by simp))
    have h2 : ({a', p, c} : Finset Pt) ∉ insert {p, b', c} F_rem := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hf_ne, fun h => hpV (K.faces_sub _ (Finset.mem_of_mem_erase h) (by simp))⟩
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]
    have h := Finset.card_erase_add_one hfK; dsimp only [F_rem] at *; omega
  have heuler : (K0.faces.card : ℝ) + ((K0.edges.filter (fun e' => edgeInc K0 e' = 1)).card : ℝ) =
      2 * ((insert p V).card : ℝ) - 2 := by
    rw [hF_card, hbdry_card, Finset.card_insert_of_notMem hpV]
    have heu := K.euler; unfold DiskTri.bdryEdges at hbdry_card ⊢; push_cast; linarith
  let K' : DiskTri (insert p V) := ⟨K0, K.region, hcov, hinc, heuler⟩
  have hbdry_eq_ab : K'.bdryEdges = insert s(a, p) (insert s(p, b) (K.bdryEdges.erase s(a, b))) := by
    change K0.edges.filter (fun e' => edgeInc K0 e' = 1) = _
    rw [hbdry_eq, hab_eq]
    rw [Sym2.eq_iff] at hab_eq
    rcases hab_eq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha', hb']
    · rw [ha', hb', show s(b, p) = s(p, b) from Sym2.eq_swap,
          show s(p, a) = s(a, p) from Sym2.eq_swap, Finset.insert_comm]
  refine ⟨K', rfl, ?_, ?_, hbdry_eq_ab⟩
  · unfold DiskTri.totalNormArea
    change ∑ g ∈ K0.faces, faceNormArea g = ∑ g ∈ K.faces, faceNormArea g
    rw [hK0_faces]
    have h1 : ({p, b', c} : Finset Pt) ∉ F_rem := fun h => hpV (K.faces_sub _ (Finset.mem_of_mem_erase h) (by simp))
    have h2 : ({a', p, c} : Finset Pt) ∉ insert {p, b', c} F_rem := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hf_ne, fun h => hpV (K.faces_sub _ (Finset.mem_of_mem_erase h) (by simp))⟩
    rw [Finset.sum_insert h2, Finset.sum_insert h1, ← Finset.add_sum_erase K.faces faceNormArea hfK]
    dsimp only [F_rem]
    rw [hf_eq', faceNormArea_triple' ha'p ha'c hcp.symm, faceNormArea_triple' hb'p.symm hcp.symm hb'c,
        faceNormArea_triple' ha'b' ha'c hb'c]
    have hadd : normArea a' p c + normArea p b' c = normArea a' b' c := by
      unfold normArea triArea
      rw [abs_of_pos hcr1, abs_of_pos hcr2, abs_of_pos hcr', ← hsum_cr]; ring
    linarith
  · unfold DiskTri.totalPerim
    change ∑ e' ∈ K0.edges.filter (fun e' => edgeInc K0 e' = 1), edgeLen e' = ∑ e' ∈ K.bdryEdges, edgeLen e'
    rw [hbdry_eq, Finset.sum_insert (by simp [hne_ap_pb, hne_ap_bd]),
        Finset.sum_insert hne_pb_bd, ← Finset.add_sum_erase K.bdryEdges edgeLen hab_in_bd]
    have hlen : edgeLen s(a', p) + edgeLen s(p, b') = edgeLen s(a', b') := by
      change dist a' p + dist p b' = dist a' b'
      rw [Sym2.eq_iff] at hab_eq
      rcases hab_eq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rw [ha', hb']; exact hdist_add
      · rw [ha', hb', dist_comm b p, dist_comm p a, dist_comm b a]; linarith
    linarith

set_option maxHeartbeats 800000 in
/-- Interior-edge case (`edgeInc = 2`) of `insert_point_openSeg`. -/
private lemma insert_point_openSeg_int {V : Finset Pt} (K : DiskTri V) {p a b : Pt}
    (hpV : p ∉ V) (he : s(a, b) ∈ K.edges) (hp_seg : p ∈ openSeg a b)
    (hinc2 : edgeInc K.toPlanarComplex s(a, b) = 2) :
    ∃ K' : DiskTri (insert p V),
      K'.region = K.region ∧
      K'.totalNormArea = K.totalNormArea ∧
      K'.totalPerim = K.totalPerim ∧
      K'.bdryEdges = K.bdryEdges := by
  have hab : a ≠ b := fun h => K.edges_nodiag s(a, b) he (by subst h; rfl)
  have haV : a ∈ V := K.edges_sub _ he a (Sym2.mem_mk_left a b)
  have hbV : b ∈ V := K.edges_sub _ he b (Sym2.mem_mk_right a b)
  have hap : a ≠ p := fun h => hpV (h ▸ haV)
  have hbp : b ≠ p := fun h => hpV (h ▸ hbV)
  have hdisj_ap_pb : Disjoint (openSeg a p) (openSeg p b) := disj_openSeg_split_aux hab hp_seg
  obtain ⟨f₁, f₂, hf12, hf_pair⟩ := Finset.card_eq_two.mp hinc2
  have extract_apex : ∀ f : Finset Pt, f ∈ incFaces K.toPlanarComplex s(a, b) →
      ∃ c : Pt, f = {a, b, c} ∧ a ≠ c ∧ b ≠ c ∧ cross2 a b c ≠ 0 := by
    intro f hf_in
    have hfK := (Finset.mem_filter.mp hf_in).1
    have ha_f := (Finset.mem_filter.mp hf_in).2 a (Sym2.mem_mk_left a b)
    have hb_f := (Finset.mem_filter.mp hf_in).2 b (Sym2.mem_mk_right a b)
    have hcard1 : ((f.erase a).erase b).card = 1 := by
      have h1 := K.faces_card f hfK
      have h2 := Finset.card_erase_of_mem ha_f
      have h3 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb_f⟩)
      omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
    have hc_in : c ∈ (f.erase a).erase b := by rw [hc_eq]; simp
    have hbc : b ≠ c := (Finset.ne_of_mem_erase hc_in).symm
    have hac : a ≠ c := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_in)).symm
    have hc_f : c ∈ f := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_in)
    have hft : f = {a, b, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hxa : x = a; · exact Or.inl hxa
        by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
        have hxer : x ∈ (f.erase a).erase b := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hc_eq, Finset.mem_singleton] at hxer; exact Or.inr (Or.inr hxer)
      · rintro (rfl | rfl | rfl) <;> assumption
    exact ⟨c, hft, hac, hbc, K.faces_nondeg a b c (hft ▸ hfK) hab hac hbc⟩
  have hf1_in : f₁ ∈ incFaces K.toPlanarComplex s(a, b) := by rw [hf_pair]; simp
  have hf2_in : f₂ ∈ incFaces K.toPlanarComplex s(a, b) := by rw [hf_pair]; simp
  obtain ⟨c₁, hf1_eq, hac1, hbc1, hcr1_nz⟩ := extract_apex f₁ hf1_in
  obtain ⟨c₂, hf2_eq, hac2, hbc2, hcr2_nz⟩ := extract_apex f₂ hf2_in
  have hf1K : f₁ ∈ K.faces := (Finset.mem_filter.mp hf1_in).1
  have hf2K : f₂ ∈ K.faces := (Finset.mem_filter.mp hf2_in).1
  have hopp : cross2 a b c₁ * cross2 a b c₂ < 0 :=
    disjoint_faceInt_opp_sides hab hac1 hbc1 hac2 hbc2 hcr1_nz hcr2_nz
      (by rw [← hf1_eq, ← hf2_eq]; exact K.disj_f_f f₁ hf1K f₂ hf2K hf12)
  -- Assign c, d so cross2 a b c > 0 and cross2 b a d > 0:
  obtain ⟨c, d, hpair_cd, hcr_c, hcr_d⟩ :
      ∃ c d : Pt, ({f₁, f₂} : Finset (Finset Pt)) = {{a, b, c}, {a, b, d}} ∧
        0 < cross2 a b c ∧ 0 < cross2 b a d := by
    rcases lt_or_gt_of_ne hcr1_nz with hneg | hpos
    · refine ⟨c₂, c₁, ?_, by nlinarith only [hneg, hopp], by unfold cross2 at hneg ⊢; linarith⟩
      rw [hf1_eq, hf2_eq, Finset.pair_comm]
    · refine ⟨c₁, c₂, by rw [hf1_eq, hf2_eq], hpos, ?_⟩
      have h2neg : cross2 a b c₂ < 0 := by nlinarith only [hpos, hopp]
      unfold cross2 at h2neg ⊢; linarith
  have hfc_in : ({a, b, c} : Finset Pt) ∈ K.faces := by
    have : ({a, b, c} : Finset Pt) ∈ incFaces K.toPlanarComplex s(a, b) := by
      rw [hf_pair, hpair_cd]; simp
    exact (Finset.mem_filter.mp this).1
  have hfd_in : ({a, b, d} : Finset Pt) ∈ K.faces := by
    have : ({a, b, d} : Finset Pt) ∈ incFaces K.toPlanarComplex s(a, b) := by
      rw [hf_pair, hpair_cd]; simp
    exact (Finset.mem_filter.mp this).1
  have hac : a ≠ c := fun h => by subst h; unfold cross2 at hcr_c; linarith
  have hbc : b ≠ c := fun h => by subst h; unfold cross2 at hcr_c; linarith
  have had : a ≠ d := fun h => by subst h; unfold cross2 at hcr_d; linarith
  have hbd : b ≠ d := fun h => by subst h; unfold cross2 at hcr_d; linarith
  have hcd : c ≠ d := fun h => by subst h; unfold cross2 at hcr_c hcr_d; linarith
  have hcV : c ∈ V := K.faces_sub _ hfc_in (by simp)
  have hdV : d ∈ V := K.faces_sub _ hfd_in (by simp)
  have hcp : c ≠ p := fun h => hpV (h ▸ hcV)
  have hdp : d ≠ p := fun h => hpV (h ▸ hdV)
  have hfc_ne_fd : ({a, b, c} : Finset Pt) ≠ {a, b, d} := by
    intro h; have hc : c ∈ ({a, b, d} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> [exact hac rfl; exact hbc rfl; exact hcd rfl]
  have hp_seg_rev : p ∈ openSeg b a := by
    rw [openSeg_symm_aux]; exact hp_seg
  have ⟨⟨hcr_apc, hcr_pbc, hsum_c⟩, hcl_c, hfi_c, hseg_ab⟩ := tri_split_edge hcr_c hp_seg
  have ⟨⟨hcr_bpd, hcr_pad, hsum_d⟩, hcl_d, hfi_d, _⟩ := tri_split_edge hcr_d hp_seg_rev
  have hfd_swap : ({a, b, d} : Finset Pt) = {b, a, d} := by ext x; simp; tauto
  have hdisj_f_c : ∀ {S : Set Pt}, Disjoint S (faceInt {a, b, c}) →
      Disjoint S (faceInt {a, p, c}) ∧ Disjoint S (faceInt {p, b, c}) ∧ Disjoint S (openSeg p c) := by
    intro S hS; rw [hfi_c] at hS
    exact ⟨hS.mono_right (fun _ h => Or.inl (Or.inl h)),
      hS.mono_right (fun _ h => Or.inl (Or.inr h)),
      hS.mono_right (fun _ h => Or.inr h)⟩
  have hdisj_f_d : ∀ {S : Set Pt}, Disjoint S (faceInt {a, b, d}) →
      Disjoint S (faceInt {b, p, d}) ∧ Disjoint S (faceInt {p, a, d}) ∧ Disjoint S (openSeg p d) := by
    intro S hS; rw [hfd_swap, hfi_d] at hS
    exact ⟨hS.mono_right (fun _ h => Or.inl (Or.inl h)),
      hS.mono_right (fun _ h => Or.inl (Or.inr h)),
      hS.mono_right (fun _ h => Or.inr h)⟩
  have hdisj_e_ab : ∀ {S : Set Pt}, Disjoint S (openSeg a b) →
      p ∉ S ∧ Disjoint S (openSeg a p) ∧ Disjoint S (openSeg p b) := by
    intro S hS; rw [hseg_ab] at hS
    exact ⟨fun hpS => Set.disjoint_left.mp hS hpS (Or.inl (Or.inl rfl)),
      hS.mono_right (fun _ h => Or.inl (Or.inr h)),
      hS.mono_right (fun _ h => Or.inr h)⟩
  have hdisj_pc_apc : Disjoint (openSeg p c) (faceInt {a, p, c}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hcr_apc).mp hq
    have h0 : cross2 p c ((1 - t) • p + t • c) = 0 := by
      unfold cross2; change (c 0 - p 0) * (((1 - t) * p 1 + t * c 1) - p 1) -
        (c 1 - p 1) * (((1 - t) * p 0 + t * c 0) - p 0) = 0; ring
    linarith [h.1]
  have hdisj_pc_pbc : Disjoint (openSeg p c) (faceInt {p, b, c}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hcr_pbc).mp hq
    have h0 : cross2 c p ((1 - t) • p + t • c) = 0 := by
      unfold cross2; change (p 0 - c 0) * (((1 - t) * p 1 + t * c 1) - c 1) -
        (p 1 - c 1) * (((1 - t) * p 0 + t * c 0) - c 0) = 0; ring
    linarith [h.2.1]
  have hdisj_apc_pbc : Disjoint (faceInt {a, p, c}) (faceInt {p, b, c}) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_faceInt_iff_cross2 hcr_apc).mp h1
    have h2' := (mem_faceInt_iff_cross2 hcr_pbc).mp h2
    have hsym : cross2 c p q = -cross2 p c q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hdisj_pd_bpd : Disjoint (openSeg p d) (faceInt {b, p, d}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hcr_bpd).mp hq
    have h0 : cross2 p d ((1 - t) • p + t • d) = 0 := by
      unfold cross2; change (d 0 - p 0) * (((1 - t) * p 1 + t * d 1) - p 1) -
        (d 1 - p 1) * (((1 - t) * p 0 + t * d 0) - p 0) = 0; ring
    linarith [h.1]
  have hdisj_pd_pad : Disjoint (openSeg p d) (faceInt {p, a, d}) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hcr_pad).mp hq
    have h0 : cross2 d p ((1 - t) • p + t • d) = 0 := by
      unfold cross2; change (p 0 - d 0) * (((1 - t) * p 1 + t * d 1) - d 1) -
        (p 1 - d 1) * (((1 - t) * p 0 + t * d 0) - d 0) = 0; ring
    linarith [h.2.1]
  have hdisj_bpd_pad : Disjoint (faceInt {b, p, d}) (faceInt {p, a, d}) := by
    rw [Set.disjoint_left]; intro q h1 h2
    have h1' := (mem_faceInt_iff_cross2 hcr_bpd).mp h1
    have h2' := (mem_faceInt_iff_cross2 hcr_pad).mp h2
    have hsym : cross2 d p q = -cross2 p d q := by unfold cross2; ring
    linarith [h1'.1, h2'.2.1]
  have hdisj_cd_faces : Disjoint (faceInt {a, b, c}) (faceInt {a, b, d}) :=
    K.disj_f_f _ hfc_in _ hfd_in hfc_ne_fd
  have hdisj_ab_fc : Disjoint (openSeg a b) (faceInt {a, b, c}) := K.disj_e_f s(a, b) he _ hfc_in
  have hdisj_ab_fd : Disjoint (openSeg a b) (faceInt {a, b, d}) := K.disj_e_f s(a, b) he _ hfd_in
  have hAC_e : s(a, c) ∈ K.edges := K.faces_edges _ hfc_in a (by simp) c (by simp) hac
  have hBC_e : s(b, c) ∈ K.edges := K.faces_edges _ hfc_in b (by simp) c (by simp) hbc
  have hAD_e : s(a, d) ∈ K.edges := K.faces_edges _ hfd_in a (by simp) d (by simp) had
  have hBD_e : s(b, d) ∈ K.edges := K.faces_edges _ hfd_in b (by simp) d (by simp) hbd
  have hne_AB_AC : s(a, b) ≠ s(a, c) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hbc h; exact hac h]
  have hne_AB_BC : s(a, b) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact hac h]
  have hne_AB_AD : s(a, b) ≠ s(a, d) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hbd h; exact had h]
  have hne_AB_BD : s(a, b) ≠ s(b, d) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact had h]
  set E_rem := K.edges.erase s(a, b)
  set F_rem := (K.faces.erase {a, b, c}).erase {a, b, d}
  have hK0_ex : ∃ K0 : PlanarComplex (insert p V),
      K0.edges = insert s(a, p) (insert s(p, b) (insert s(p, c) (insert s(p, d) E_rem))) ∧
      K0.faces = insert {a, p, c} (insert {p, b, c} (insert {b, p, d} (insert {p, a, d} F_rem))) := by
    refine ⟨{
      edges := insert s(a, p) (insert s(p, b) (insert s(p, c) (insert s(p, d) E_rem)))
      faces := insert {a, p, c} (insert {p, b, c} (insert {b, p, d} (insert {p, a, d} F_rem)))
      edges_sub := fun e' he'' => by
        rcases Finset.mem_insert.mp he'' with rfl | h1
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [haV]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hbV]
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hcV]
        rcases Finset.mem_insert.mp h3 with rfl | h4
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hdV]
        intro v hv; exact Finset.mem_insert_of_mem (K.edges_sub e' (Finset.mem_of_mem_erase h4) v hv)
      edges_nodiag := fun e' he'' => by
        rcases Finset.mem_insert.mp he'' with rfl | h1; · exact hap
        rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hbp.symm
        rcases Finset.mem_insert.mp h2 with rfl | h3; · exact hcp.symm
        rcases Finset.mem_insert.mp h3 with rfl | h4; · exact hdp.symm
        exact K.edges_nodiag e' (Finset.mem_of_mem_erase h4)
      faces_card := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · rw [Finset.card_insert_of_notMem (by simp [hap, hac]), Finset.card_insert_of_notMem (by simp [hcp.symm]), Finset.card_singleton]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · rw [Finset.card_insert_of_notMem (by simp [hbp.symm, hcp.symm]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · rw [Finset.card_insert_of_notMem (by simp [hbp, hbd]), Finset.card_insert_of_notMem (by simp [hdp.symm]), Finset.card_singleton]
        rcases Finset.mem_insert.mp h3 with rfl | h4
        · rw [Finset.card_insert_of_notMem (by simp [hap.symm, hdp.symm]), Finset.card_insert_of_notMem (by simp [had]), Finset.card_singleton]
        exact K.faces_card g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4))
      faces_sub := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [haV, hcV]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [hbV, hcV]
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [hbV, hdV]
        rcases Finset.mem_insert.mp h3 with rfl | h4
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [haV, hdV]
        intro v hv; exact Finset.mem_insert_of_mem (K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4)) hv)
      faces_edges := fun g hg u hu v hv huv => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩))))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩))))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact absurd rfl huv
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩))))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩))))
          · exact absurd rfl huv
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BD.symm, hBD_e⟩))))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BD.symm, hBD_e⟩))))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact absurd rfl huv
        rcases Finset.mem_insert.mp h3 with rfl | h4
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact Finset.mem_insert_self _ _
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AD.symm, hAD_e⟩))))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AD.symm, hAD_e⟩))))
          · exact absurd rfl huv
        have hgK := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4)
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, K.faces_edges g hgK u hu v hv huv⟩))))
        intro heq
        have hg_in : g ∈ incFaces K.toPlanarComplex s(a, b) := Finset.mem_filter.mpr
          ⟨hgK, fun w hw => by rw [← heq, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
        rw [hf_pair, hpair_cd, Finset.mem_insert, Finset.mem_singleton] at hg_in
        rcases hg_in with rfl | rfl
        · exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h4)) rfl
        · exact (Finset.ne_of_mem_erase h4) rfl
      faces_nondeg := fun x y z hg hxy hxz hyz => by
        rcases Finset.mem_insert.mp hg with heq | h1
        · exact hcr_perm_aux heq hxy hxz hyz (ne_of_gt hcr_apc)
        rcases Finset.mem_insert.mp h1 with heq | h2
        · exact hcr_perm_aux heq hxy hxz hyz (ne_of_gt hcr_pbc)
        rcases Finset.mem_insert.mp h2 with heq | h3
        · exact hcr_perm_aux heq hxy hxz hyz (ne_of_gt hcr_bpd)
        rcases Finset.mem_insert.mp h3 with heq | h4
        · exact hcr_perm_aux heq hxy hxz hyz (ne_of_gt hcr_pad)
        exact K.faces_nondeg x y z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4)) hxy hxz hyz
      disj_v_e := fun v hv e' he'' => by
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · rcases Finset.mem_insert.mp he'' with rfl | h1; · exact hp_not_seg_self_aux hap
          rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hp_not_seg_rev_aux hbp
          rcases Finset.mem_insert.mp h2 with rfl | h3; · exact hp_not_seg_rev_aux hcp
          rcases Finset.mem_insert.mp h3 with rfl | h4; · exact hp_not_seg_rev_aux hdp
          exact (hdisj_e_ab (K.disj_e_e e' (Finset.mem_of_mem_erase h4) s(a, b) he (Finset.ne_of_mem_erase h4))).1
        · rcases Finset.mem_insert.mp he'' with rfl | h1
          · exact fun hmem => K.disj_v_e v hvV s(a, b) he (by change v ∈ openSeg a b; rw [hseg_ab]; exact Or.inl (Or.inr hmem))
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact fun hmem => K.disj_v_e v hvV s(a, b) he (by change v ∈ openSeg a b; rw [hseg_ab]; exact Or.inr hmem)
          rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact fun hmem => K.disj_v_f v hvV _ hfc_in (by rw [hfi_c]; exact Or.inr hmem)
          rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact fun hmem => K.disj_v_f v hvV _ hfd_in (by rw [hfd_swap, hfi_d]; exact Or.inr hmem)
          exact K.disj_v_e v hvV e' (Finset.mem_of_mem_erase h4)
      disj_v_f := fun v hv g hg => by
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · rcases Finset.mem_insert.mp hg with rfl | h1; · exact hp_not_fint_l_aux hcr_apc
          rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hp_not_fint_r_aux hcr_pbc
          rcases Finset.mem_insert.mp h2 with rfl | h3; · exact hp_not_fint_l_aux hcr_bpd
          rcases Finset.mem_insert.mp h3 with rfl | h4; · exact hp_not_fint_r_aux hcr_pad
          exact (hdisj_e_ab (K.disj_e_f s(a, b) he g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4))).symm).1
        · rcases Finset.mem_insert.mp hg with rfl | h1
          · exact fun hmem => K.disj_v_f v hvV _ hfc_in (by rw [hfi_c]; exact Or.inl (Or.inl hmem))
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact fun hmem => K.disj_v_f v hvV _ hfc_in (by rw [hfi_c]; exact Or.inl (Or.inr hmem))
          rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact fun hmem => K.disj_v_f v hvV _ hfd_in (by rw [hfd_swap, hfi_d]; exact Or.inl (Or.inl hmem))
          rcases Finset.mem_insert.mp h3 with rfl | h4
          · exact fun hmem => K.disj_v_f v hvV _ hfd_in (by rw [hfd_swap, hfi_d]; exact Or.inl (Or.inr hmem))
          exact K.disj_v_f v hvV g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4))
      disj_e_e := fun e₁ h1 e₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp h2a with rfl | h2b; · exact hdisj_ap_pb
          rcases Finset.mem_insert.mp h2b with rfl | h2c; · exact (hdisj_e_ab (hdisj_f_c hdisj_ab_fc).2.2.symm).2.1.symm
          rcases Finset.mem_insert.mp h2c with rfl | h2d; · exact (hdisj_e_ab (hdisj_f_d hdisj_ab_fd).2.2.symm).2.1.symm
          exact (hdisj_e_ab (K.disj_e_e e₂ (Finset.mem_of_mem_erase h2d) s(a, b) he (Finset.ne_of_mem_erase h2d))).2.1.symm
        · rcases Finset.mem_insert.mp h1a with rfl | h1b; · exact hdisj_ap_pb.symm
          rcases Finset.mem_insert.mp h1b with rfl | h1c; · exact (hdisj_e_ab (hdisj_f_c hdisj_ab_fc).2.2.symm).2.1
          rcases Finset.mem_insert.mp h1c with rfl | h1d; · exact (hdisj_e_ab (hdisj_f_d hdisj_ab_fd).2.2.symm).2.1
          exact (hdisj_e_ab (K.disj_e_e e₁ (Finset.mem_of_mem_erase h1d) s(a, b) he (Finset.ne_of_mem_erase h1d))).2.1
        · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact absurd rfl hne
          · rcases Finset.mem_insert.mp h2b with rfl | h2c; · exact (hdisj_e_ab (hdisj_f_c hdisj_ab_fc).2.2.symm).2.2.symm
            rcases Finset.mem_insert.mp h2c with rfl | h2d; · exact (hdisj_e_ab (hdisj_f_d hdisj_ab_fd).2.2.symm).2.2.symm
            exact (hdisj_e_ab (K.disj_e_e e₂ (Finset.mem_of_mem_erase h2d) s(a, b) he (Finset.ne_of_mem_erase h2d))).2.2.symm
          · rcases Finset.mem_insert.mp h1b with rfl | h1c; · exact (hdisj_e_ab (hdisj_f_c hdisj_ab_fc).2.2.symm).2.2
            rcases Finset.mem_insert.mp h1c with rfl | h1d; · exact (hdisj_e_ab (hdisj_f_d hdisj_ab_fd).2.2.symm).2.2
            exact (hdisj_e_ab (K.disj_e_e e₁ (Finset.mem_of_mem_erase h1d) s(a, b) he (Finset.ne_of_mem_erase h1d))).2.2
          · rcases Finset.mem_insert.mp h1b with rfl | h1c <;> rcases Finset.mem_insert.mp h2b with rfl | h2c
            · exact absurd rfl hne
            · rcases Finset.mem_insert.mp h2c with rfl | h2d
              · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).2.2.symm).2.2
              exact (hdisj_f_c (K.disj_e_f e₂ (Finset.mem_of_mem_erase h2d) _ hfc_in)).2.2.symm
            · rcases Finset.mem_insert.mp h1c with rfl | h1d
              · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).2.2.symm).2.2.symm
              exact (hdisj_f_c (K.disj_e_f e₁ (Finset.mem_of_mem_erase h1d) _ hfc_in)).2.2
            · rcases Finset.mem_insert.mp h1c with rfl | h1d <;> rcases Finset.mem_insert.mp h2c with rfl | h2d
              · exact absurd rfl hne
              · exact (hdisj_f_d (K.disj_e_f e₂ (Finset.mem_of_mem_erase h2d) _ hfd_in)).2.2.symm
              · exact (hdisj_f_d (K.disj_e_f e₁ (Finset.mem_of_mem_erase h1d) _ hfd_in)).2.2
              · exact K.disj_e_e e₁ (Finset.mem_of_mem_erase h1d) e₂ (Finset.mem_of_mem_erase h2d) hne
      disj_e_f := fun e' he'' g hg => by
        rcases Finset.mem_insert.mp he'' with rfl | he1
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact (hdisj_e_ab (hdisj_f_c hdisj_ab_fc).1.symm).2.1.symm
          rcases Finset.mem_insert.mp hg1 with rfl | hg2; · exact (hdisj_e_ab (hdisj_f_c hdisj_ab_fc).2.1.symm).2.1.symm
          rcases Finset.mem_insert.mp hg2 with rfl | hg3; · exact (hdisj_e_ab (hdisj_f_d hdisj_ab_fd).1.symm).2.1.symm
          rcases Finset.mem_insert.mp hg3 with rfl | hg4; · exact (hdisj_e_ab (hdisj_f_d hdisj_ab_fd).2.1.symm).2.1.symm
          exact (hdisj_e_ab (K.disj_e_f s(a, b) he g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg4))).symm).2.1.symm
        rcases Finset.mem_insert.mp he1 with rfl | he2
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact (hdisj_e_ab (hdisj_f_c hdisj_ab_fc).1.symm).2.2.symm
          rcases Finset.mem_insert.mp hg1 with rfl | hg2; · exact (hdisj_e_ab (hdisj_f_c hdisj_ab_fc).2.1.symm).2.2.symm
          rcases Finset.mem_insert.mp hg2 with rfl | hg3; · exact (hdisj_e_ab (hdisj_f_d hdisj_ab_fd).1.symm).2.2.symm
          rcases Finset.mem_insert.mp hg3 with rfl | hg4; · exact (hdisj_e_ab (hdisj_f_d hdisj_ab_fd).2.1.symm).2.2.symm
          exact (hdisj_e_ab (K.disj_e_f s(a, b) he g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg4))).symm).2.2.symm
        rcases Finset.mem_insert.mp he2 with rfl | he3
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact hdisj_pc_apc
          rcases Finset.mem_insert.mp hg1 with rfl | hg2; · exact hdisj_pc_pbc
          rcases Finset.mem_insert.mp hg2 with rfl | hg3; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).2.2.symm).1
          rcases Finset.mem_insert.mp hg3 with rfl | hg4; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).2.2.symm).2.1
          exact (hdisj_f_c (K.disj_f_f g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg4)) _ hfc_in
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg4)))).2.2.symm
        rcases Finset.mem_insert.mp he3 with rfl | he4
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact (hdisj_f_c (hdisj_f_d hdisj_cd_faces).2.2.symm).1
          rcases Finset.mem_insert.mp hg1 with rfl | hg2; · exact (hdisj_f_c (hdisj_f_d hdisj_cd_faces).2.2.symm).2.1
          rcases Finset.mem_insert.mp hg2 with rfl | hg3; · exact hdisj_pd_bpd
          rcases Finset.mem_insert.mp hg3 with rfl | hg4; · exact hdisj_pd_pad
          exact (hdisj_f_d (K.disj_f_f g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg4)) _ hfd_in
            (Finset.ne_of_mem_erase hg4))).2.2.symm
        · rcases Finset.mem_insert.mp hg with rfl | hg1
          · exact (hdisj_f_c (K.disj_e_f e' (Finset.mem_of_mem_erase he4) _ hfc_in)).1
          rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · exact (hdisj_f_c (K.disj_e_f e' (Finset.mem_of_mem_erase he4) _ hfc_in)).2.1
          rcases Finset.mem_insert.mp hg2 with rfl | hg3
          · exact (hdisj_f_d (K.disj_e_f e' (Finset.mem_of_mem_erase he4) _ hfd_in)).1
          rcases Finset.mem_insert.mp hg3 with rfl | hg4
          · exact (hdisj_f_d (K.disj_e_f e' (Finset.mem_of_mem_erase he4) _ hfd_in)).2.1
          exact K.disj_e_f e' (Finset.mem_of_mem_erase he4) g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg4))
      disj_f_f := fun g₁ h1 g₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp h2a with rfl | h2b; · exact hdisj_apc_pbc
          rcases Finset.mem_insert.mp h2b with rfl | h2c; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).1.symm).1
          rcases Finset.mem_insert.mp h2c with rfl | h2d; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).1.symm).2.1
          exact (hdisj_f_c (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2d)) _ hfc_in
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h2d)))).1.symm
        · rcases Finset.mem_insert.mp h1a with rfl | h1b; · exact hdisj_apc_pbc.symm
          rcases Finset.mem_insert.mp h1b with rfl | h1c; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).1.symm).1.symm
          rcases Finset.mem_insert.mp h1c with rfl | h1d; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).1.symm).2.1.symm
          exact (hdisj_f_c (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1d)) _ hfc_in
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h1d)))).1
        · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact absurd rfl hne
          · rcases Finset.mem_insert.mp h2b with rfl | h2c; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).2.1.symm).1
            rcases Finset.mem_insert.mp h2c with rfl | h2d; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).2.1.symm).2.1
            exact (hdisj_f_c (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2d)) _ hfc_in
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h2d)))).2.1.symm
          · rcases Finset.mem_insert.mp h1b with rfl | h1c; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).2.1.symm).1.symm
            rcases Finset.mem_insert.mp h1c with rfl | h1d; · exact (hdisj_f_d (hdisj_f_c hdisj_cd_faces.symm).2.1.symm).2.1.symm
            exact (hdisj_f_c (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1d)) _ hfc_in
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h1d)))).2.1
          · rcases Finset.mem_insert.mp h1b with rfl | h1c <;> rcases Finset.mem_insert.mp h2b with rfl | h2c
            · exact absurd rfl hne
            · rcases Finset.mem_insert.mp h2c with rfl | h2d; · exact hdisj_bpd_pad
              exact (hdisj_f_d (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2d)) _ hfd_in
                (Finset.ne_of_mem_erase h2d))).1.symm
            · rcases Finset.mem_insert.mp h1c with rfl | h1d; · exact hdisj_bpd_pad.symm
              exact (hdisj_f_d (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1d)) _ hfd_in
                (Finset.ne_of_mem_erase h1d))).1
            · rcases Finset.mem_insert.mp h1c with rfl | h1d <;> rcases Finset.mem_insert.mp h2c with rfl | h2d
              · exact absurd rfl hne
              · exact (hdisj_f_d (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2d)) _ hfd_in
                  (Finset.ne_of_mem_erase h2d))).2.1.symm
              · exact (hdisj_f_d (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1d)) _ hfd_in
                  (Finset.ne_of_mem_erase h1d))).2.1
              · exact K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1d))
                  g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2d)) hne }, rfl, rfl⟩
  obtain ⟨K0, hK0_edges, hK0_faces⟩ := hK0_ex
  -- Distinctness of the 4 new faces:
  have h4_ne : ({a, p, c} : Finset Pt) ≠ {p, b, c} ∧ ({a, p, c} : Finset Pt) ≠ {b, p, d} ∧
      ({a, p, c} : Finset Pt) ≠ {p, a, d} ∧ ({p, b, c} : Finset Pt) ≠ {b, p, d} ∧
      ({p, b, c} : Finset Pt) ≠ {p, a, d} ∧ ({b, p, d} : Finset Pt) ≠ {p, a, d} := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have ha : a ∈ ({p, b, c} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> [exact hap rfl; exact hab rfl; exact hac rfl]
    · intro h; have ha : a ∈ ({b, p, d} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> [exact hab rfl; exact hap rfl; exact had rfl]
    · intro h; have hc : c ∈ ({p, a, d} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> [exact hcp rfl; exact hac rfl; exact hcd rfl]
    · intro h; have hc : c ∈ ({b, p, d} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> [exact hbc rfl; exact hcp rfl; exact hcd rfl]
    · intro h; have hb : b ∈ ({p, a, d} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl | rfl <;> [exact hbp rfl; exact hab rfl; exact hbd rfl]
    · intro h; have hb : b ∈ ({p, a, d} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl | rfl <;> [exact hbp rfl; exact hab rfl; exact hbd rfl]
  have hcov : ∀ x : Pt, x ∈ K.region ↔ ∃ g ∈ K0.faces, x ∈ closedTri g := by
    intro x; rw [K.covers x, hK0_faces]
    constructor
    · rintro ⟨g, hg, hgx⟩
      by_cases h1 : g = {a, b, c}
      · subst h1; rw [hcl_c] at hgx
        rcases hgx with hA | hB
        · exact ⟨{a, p, c}, Finset.mem_insert_self _ _, hA⟩
        · exact ⟨{p, b, c}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hB⟩
      by_cases h2 : g = {a, b, d}
      · subst h2; rw [hfd_swap, hcl_d] at hgx
        rcases hgx with hA | hB
        · exact ⟨{b, p, d}, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hA⟩
        · exact ⟨{p, a, d}, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), hB⟩
      exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hg⟩⟩)))), hgx⟩
    · rintro ⟨g, hg, hgx⟩
      rcases Finset.mem_insert.mp hg with rfl | h1
      · exact ⟨{a, b, c}, hfc_in, by rw [hcl_c]; exact Or.inl hgx⟩
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact ⟨{a, b, c}, hfc_in, by rw [hcl_c]; exact Or.inr hgx⟩
      rcases Finset.mem_insert.mp h2 with rfl | h3
      · exact ⟨{a, b, d}, hfd_in, by rw [hfd_swap, hcl_d]; exact Or.inl hgx⟩
      rcases Finset.mem_insert.mp h3 with rfl | h4
      · exact ⟨{a, b, d}, hfd_in, by rw [hfd_swap, hcl_d]; exact Or.inr hgx⟩
      exact ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4), hgx⟩
  -- All 4 new edges have edgeInc = 2!
  have hinc_new4 : edgeInc K0 s(a, p) = 2 ∧ edgeInc K0 s(p, b) = 2 ∧
      edgeInc K0 s(p, c) = 2 ∧ edgeInc K0 s(p, d) = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : incFaces K0 s(a, p) = {{a, p, c}, {p, a, d}} := by
        ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl | hg, hall⟩
          · exact Or.inl rfl
          · exfalso; have ha := hall a (Sym2.mem_mk_left a p); simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl <;> [exact hap rfl; exact hab rfl; exact hac rfl]
          · exfalso; have ha := hall a (Sym2.mem_mk_left a p); simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl <;> [exact hab rfl; exact hap rfl; exact had rfl]
          · exact Or.inr rfl
          · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)) (hall p (Sym2.mem_mk_right a p)))
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
      unfold edgeInc; rw [h, Finset.card_pair h4_ne.2.2.1]
    · have h : incFaces K0 s(p, b) = {{p, b, c}, {b, p, d}} := by
        ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl | hg, hall⟩
          · exfalso; have hb := hall b (Sym2.mem_mk_right p b); simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl <;> [exact hab rfl; exact hbp rfl; exact hbc rfl]
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; have hb := hall b (Sym2.mem_mk_right p b); simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl <;> [exact hbp rfl; exact hab rfl; exact hbd rfl]
          · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)) (hall p (Sym2.mem_mk_left p b)))
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
      unfold edgeInc; rw [h, Finset.card_pair h4_ne.2.2.2.1]
    · have h : incFaces K0 s(p, c) = {{a, p, c}, {p, b, c}} := by
        ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl | hg, hall⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; have hc := hall c (Sym2.mem_mk_right p c); simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl <;> [exact hbc rfl; exact hcp rfl; exact hcd rfl]
          · exfalso; have hc := hall c (Sym2.mem_mk_right p c); simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl <;> [exact hcp rfl; exact hac rfl; exact hcd rfl]
          · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)) (hall p (Sym2.mem_mk_left p c)))
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          · exact ⟨Or.inr (Or.inl rfl), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
      unfold edgeInc; rw [h, Finset.card_pair h4_ne.1]
    · have h : incFaces K0 s(p, d) = {{b, p, d}, {p, a, d}} := by
        ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl | hg, hall⟩
          · exfalso; have hd := hall d (Sym2.mem_mk_right p d); simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl | rfl <;> [exact had rfl; exact hdp rfl; exact hcd rfl]
          · exfalso; have hd := hall d (Sym2.mem_mk_right p d); simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl | rfl <;> [exact hdp rfl; exact hbd rfl; exact hcd rfl]
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; exact hpV (K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)) (hall p (Sym2.mem_mk_left p d)))
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
      unfold edgeInc; rw [h, Finset.card_pair h4_ne.2.2.2.2.2]
  have hinc_rem : ∀ e' ∈ E_rem, edgeInc K0 e' = edgeInc K.toPlanarComplex e' := by
    intro e' he''
    have heK := Finset.mem_of_mem_erase he''
    have hne_ab := Finset.ne_of_mem_erase he''
    have hp_not_in_e : p ∉ e' := fun h => hpV (K.edges_sub e' heK p h)
    have hfilt_K : incFaces K.toPlanarComplex e' =
        (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g)) ∪
        (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
      ext g; simp only [incFaces, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, F_rem, Finset.mem_erase]
      constructor
      · rintro ⟨hg, h⟩
        by_cases h1 : g = {a, b, c}; · exact Or.inr ⟨Or.inl h1, h⟩
        by_cases h2 : g = {a, b, d}; · exact Or.inr ⟨Or.inr h2, h⟩
        exact Or.inl ⟨⟨h2, h1, hg⟩, h⟩
      · rintro (⟨⟨_, _, hg⟩, h⟩ | ⟨rfl | rfl, h⟩) <;> exact ⟨by assumption, h⟩
    have hfilt_K0 : incFaces K0 e' =
        (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g)) ∪
        (({({a, p, c} : Finset Pt), {p, b, c}, {b, p, d}, {p, a, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h | h | h, hp⟩
        · exact Or.inr ⟨Or.inl h, hp⟩
        · exact Or.inr ⟨Or.inr (Or.inl h), hp⟩
        · exact Or.inr ⟨Or.inr (Or.inr (Or.inl h)), hp⟩
        · exact Or.inr ⟨Or.inr (Or.inr (Or.inr h)), hp⟩
        · exact Or.inl ⟨h, hp⟩
      · rintro (⟨h, hp⟩ | ⟨h | h | h | h, hp⟩)
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h))), hp⟩
        · exact ⟨Or.inl h, hp⟩
        · exact ⟨Or.inr (Or.inl h), hp⟩
        · exact ⟨Or.inr (Or.inr (Or.inl h)), hp⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), hp⟩
    have hdisj_K : Disjoint (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g))
        (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, F_rem, Finset.mem_erase] at h1 h2
      rcases h2.1 with rfl | rfl <;> [exact h1.1.2.1 rfl; exact h1.1.1 rfl]
    have hdisj_K0 : Disjoint (F_rem.filter (fun g => ∀ v ∈ e', v ∈ g))
        (({({a, p, c} : Finset Pt), {p, b, c}, {b, p, d}, {p, a, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, F_rem, Finset.mem_erase] at h1 h2
      rcases h2.1 with rfl | rfl | rfl | rfl <;> exact hpV (K.faces_sub _ h1.1.2.2 (by simp))
    have hcard_eq : (({({a, p, c} : Finset Pt), {p, b, c}, {b, p, d}, {p, a, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)).card =
        (({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e', v ∈ g)).card := by
      -- Compare indicator sums for the c-side and d-side separately!
      have hsplit1 : ({({a, p, c} : Finset Pt), {p, b, c}, {b, p, d}, {p, a, d}} : Finset (Finset Pt)) =
          ({({a, p, c} : Finset Pt), {p, b, c}} : Finset (Finset Pt)) ∪
          ({({b, p, d} : Finset Pt), {p, a, d}} : Finset (Finset Pt)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      have hdisj1 : Disjoint ({({a, p, c} : Finset Pt), {p, b, c}} : Finset (Finset Pt))
          ({({b, p, d} : Finset Pt), {p, a, d}} : Finset (Finset Pt)) := by
        rw [Finset.disjoint_left]; intro g h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact h4_ne.2.1 h
        · exact h4_ne.2.2.1 h
        · exact h4_ne.2.2.2.1 h
        · exact h4_ne.2.2.2.2.1 h
      have hsplit2 : ({({a, b, c} : Finset Pt), {a, b, d}} : Finset (Finset Pt)) =
          ({({a, b, c} : Finset Pt)} : Finset (Finset Pt)) ∪ ({({a, b, d} : Finset Pt)} : Finset (Finset Pt)) := by
        ext x; simp
      have hdisj2 : Disjoint ({({a, b, c} : Finset Pt)} : Finset (Finset Pt)) ({({a, b, d} : Finset Pt)} : Finset (Finset Pt)) := by
        rw [Finset.disjoint_singleton]; exact hfc_ne_fd
      rw [hsplit1, hsplit2, Finset.filter_union, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1),
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj2)]
      have hd_set : ({({b, p, d} : Finset Pt), {p, a, d}} : Finset (Finset Pt)) = {{a, p, d}, {p, b, d}} := by
        rw [Finset.insert_comm b p {d}, Finset.insert_comm p a {d}, Finset.pair_comm]
      rw [hd_set,
          edge_inc_side_card_eq hab hac e' hne_ab (K.edges_nodiag e' heK) hp_not_in_e,
          edge_inc_side_card_eq hab had e' hne_ab (K.edges_nodiag e' heK) hp_not_in_e]
    unfold edgeInc
    rw [hfilt_K0, hfilt_K, Finset.card_union_of_disjoint hdisj_K0,
        Finset.card_union_of_disjoint hdisj_K, hcard_eq]
  have hinc : ∀ e' ∈ K0.edges, edgeInc K0 e' = 1 ∨ edgeInc K0 e' = 2 := by
    intro e' he''
    rw [hK0_edges] at he''
    rcases Finset.mem_insert.mp he'' with rfl | h1; · exact Or.inr hinc_new4.1
    rcases Finset.mem_insert.mp h1 with rfl | h2; · exact Or.inr hinc_new4.2.1
    rcases Finset.mem_insert.mp h2 with rfl | h3; · exact Or.inr hinc_new4.2.2.1
    rcases Finset.mem_insert.mp h3 with rfl | h4; · exact Or.inr hinc_new4.2.2.2
    rw [hinc_rem e' h4]; exact K.inc_one_or_two e' (Finset.mem_of_mem_erase h4)
  have hbdry_eq : K0.edges.filter (fun e' => edgeInc K0 e' = 1) = K.bdryEdges := by
    ext e'; simp only [DiskTri.bdryEdges, hK0_edges, Finset.mem_filter, Finset.mem_insert, E_rem, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | ⟨hne, heK⟩, h1⟩
      · omega
      · omega
      · omega
      · omega
      · exact ⟨heK, by rwa [← hinc_rem e' (Finset.mem_erase.mpr ⟨hne, heK⟩)]⟩
    · rintro ⟨heK, h1⟩
      have hne : e' ≠ s(a, b) := fun h => by subst h; omega
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hne, heK⟩))), by rwa [hinc_rem e' (Finset.mem_erase.mpr ⟨hne, heK⟩)]⟩
  have hnot_rem : ∀ g : Finset Pt, p ∈ g → g ∉ F_rem := fun g hpg h =>
    hpV (K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) hpg)
  have hF_card : K0.faces.card = K.faces.card + 2 := by
    rw [hK0_faces]
    rw [Finset.card_insert_of_notMem (by simp [h4_ne.1, h4_ne.2.1, h4_ne.2.2.1, hnot_rem {a, p, c} (by simp)]),
        Finset.card_insert_of_notMem (by simp [h4_ne.2.2.2.1, h4_ne.2.2.2.2.1, hnot_rem {p, b, c} (by simp)]),
        Finset.card_insert_of_notMem (by simp [h4_ne.2.2.2.2.2, hnot_rem {b, p, d} (by simp)]),
        Finset.card_insert_of_notMem (hnot_rem {p, a, d} (by simp))]
    have h1 : (K.faces.erase {a, b, c}).card + 1 = K.faces.card := Finset.card_erase_add_one hfc_in
    have h2 : F_rem.card + 1 = (K.faces.erase {a, b, c}).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hfc_ne_fd.symm, hfd_in⟩)
    omega
  have heuler : (K0.faces.card : ℝ) + ((K0.edges.filter (fun e' => edgeInc K0 e' = 1)).card : ℝ) =
      2 * ((insert p V).card : ℝ) - 2 := by
    rw [hF_card, hbdry_eq, Finset.card_insert_of_notMem hpV]
    have heu := K.euler; unfold DiskTri.bdryEdges; push_cast; linarith
  let K' : DiskTri (insert p V) := ⟨K0, K.region, hcov, hinc, heuler⟩
  refine ⟨K', rfl, ?_, ?_, hbdry_eq⟩
  · unfold DiskTri.totalNormArea
    change ∑ g ∈ K0.faces, faceNormArea g = ∑ g ∈ K.faces, faceNormArea g
    rw [hK0_faces]
    rw [Finset.sum_insert (by simp [h4_ne.1, h4_ne.2.1, h4_ne.2.2.1, hnot_rem {a, p, c} (by simp)]),
        Finset.sum_insert (by simp [h4_ne.2.2.2.1, h4_ne.2.2.2.2.1, hnot_rem {p, b, c} (by simp)]),
        Finset.sum_insert (by simp [h4_ne.2.2.2.2.2, hnot_rem {b, p, d} (by simp)]),
        Finset.sum_insert (hnot_rem {p, a, d} (by simp))]
    have hsumK : ∑ g ∈ K.faces, faceNormArea g =
        faceNormArea {a, b, c} + faceNormArea {a, b, d} + ∑ g ∈ F_rem, faceNormArea g := by
      have h1 := Finset.add_sum_erase K.faces faceNormArea hfc_in
      have h2 := Finset.add_sum_erase (K.faces.erase {a, b, c}) faceNormArea
        (Finset.mem_erase.mpr ⟨hfc_ne_fd.symm, hfd_in⟩)
      dsimp only [F_rem]; linarith
    rw [hsumK, faceNormArea_triple' hap hac hcp.symm, faceNormArea_triple' hbp.symm hcp.symm hbc,
        faceNormArea_triple' hbp hbd hdp.symm, faceNormArea_triple' hap.symm hdp.symm had,
        faceNormArea_triple' hab hac hbc, hfd_swap, faceNormArea_triple' hab.symm hbd had]
    have hc_add : normArea a p c + normArea p b c = normArea a b c := by
      unfold normArea triArea
      rw [abs_of_pos hcr_apc, abs_of_pos hcr_pbc, abs_of_pos hcr_c, ← hsum_c]; ring
    have hd_add : normArea b p d + normArea p a d = normArea b a d := by
      unfold normArea triArea
      rw [abs_of_pos hcr_bpd, abs_of_pos hcr_pad, abs_of_pos hcr_d, ← hsum_d]; ring
    linarith
  · unfold DiskTri.totalPerim; rw [show K'.bdryEdges = K.bdryEdges from hbdry_eq]

/-- Insert a point `p ∉ V` lying on an open edge `openSeg a b` (`s(a, b) ∈ K.edges`),
handling BOTH interior edges (`inc = 2`, keeping `bdryEdges` identical) and boundary edges
(`inc = 1`, replacing `s(a, b)` with `s(a, p), s(p, b)` of identical total length). -/
lemma insert_point_openSeg {V : Finset Pt} (K : DiskTri V) {p a b : Pt}
    (hpV : p ∉ V) (he : s(a, b) ∈ K.edges) (hp_seg : p ∈ openSeg a b) :
    ∃ K' : DiskTri (insert p V),
      K'.region = K.region ∧
      K'.totalNormArea = K.totalNormArea ∧
      K'.totalPerim = K.totalPerim ∧
      (edgeInc K.toPlanarComplex s(a, b) = 2 → K'.bdryEdges = K.bdryEdges) ∧
      (edgeInc K.toPlanarComplex s(a, b) = 1 →
        K'.bdryEdges = insert s(a, p) (insert s(p, b) (K.bdryEdges.erase s(a, b)))) := by
  rcases K.inc_one_or_two s(a, b) he with hinc1 | hinc2
  · obtain ⟨K', h1, h2, h3, h4⟩ := insert_point_openSeg_bdry K hpV he hp_seg hinc1
    exact ⟨K', h1, h2, h3, fun h2 => by omega, fun _ => h4⟩
  · obtain ⟨K', h1, h2, h3, h4⟩ := insert_point_openSeg_int K hpV he hp_seg hinc2
    exact ⟨K', h1, h2, h3, fun _ => h4, fun h1 => by omega⟩

/-- Insert ANY single point `p ∈ K.region \ V` into `K : DiskTri V`. -/
lemma insert_point_into_diskTri {V : Finset Pt} (K : DiskTri V) {p : Pt}
    (hpV : p ∉ V) (hpreg : p ∈ K.region) :
    ∃ K' : DiskTri (insert p V),
      K'.region = K.region ∧
      K'.totalNormArea = K.totalNormArea ∧
      K'.totalPerim = K.totalPerim ∧
      ((∀ e ∈ K.bdryEdges, p ∉ edgeInt e) → K'.bdryEdges = K.bdryEdges) := by
  obtain ⟨f, hf, hpf⟩ := (K.covers p).mp hpreg
  obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (K.faces_card f hf)
  have hcr_nz := K.faces_nondeg a b c (hfeq ▸ hf) hab hac hbc
  obtain ⟨a', b', c', hfeq', hcr'⟩ : ∃ a' b' c' : Pt, f = {a', b', c'} ∧ 0 < cross2 a' b' c' := by
    rcases lt_or_gt_of_ne hcr_nz with hneg | hpos
    · exact ⟨a, c, b, by rw [hfeq]; ext x; simp; tauto, by unfold cross2 at hneg ⊢; linarith⟩
    · exact ⟨a, b, c, hfeq, hpos⟩
  have ha'b' : a' ≠ b' := fun h => by subst h; unfold cross2 at hcr'; linarith
  have ha'c' : a' ≠ c' := fun h => by subst h; unfold cross2 at hcr'; linarith
  have hb'c' : b' ≠ c' := fun h => by subst h; unfold cross2 at hcr'; linarith
  have ha'V : a' ∈ V := K.faces_sub f hf (by rw [hfeq']; simp)
  have hb'V : b' ∈ V := K.faces_sub f hf (by rw [hfeq']; simp)
  have hc'V : c' ∈ V := K.faces_sub f hf (by rw [hfeq']; simp)
  rcases closedTri_decomp_cases hcr' (hfeq' ▸ hpf) with
    rfl | rfl | rfl | hseg | hseg | hseg | hint
  · exact absurd ha'V hpV
  · exact absurd hb'V hpV
  · exact absurd hc'V hpV
  · have he := K.faces_edges f hf a' (by rw [hfeq']; simp) b' (by rw [hfeq']; simp) ha'b'
    obtain ⟨K', h1, h2, h3, h4, _⟩ := insert_point_openSeg K hpV he hseg
    refine ⟨K', h1, h2, h3, fun hnotbd => h4 ?_⟩
    rcases K.inc_one_or_two s(a', b') he with hinc1 | hinc2
    · exact absurd hseg (hnotbd s(a', b') (Finset.mem_filter.mpr ⟨he, hinc1⟩))
    · exact hinc2
  · have he := K.faces_edges f hf b' (by rw [hfeq']; simp) c' (by rw [hfeq']; simp) hb'c'
    obtain ⟨K', h1, h2, h3, h4, _⟩ := insert_point_openSeg K hpV he hseg
    refine ⟨K', h1, h2, h3, fun hnotbd => h4 ?_⟩
    rcases K.inc_one_or_two s(b', c') he with hinc1 | hinc2
    · exact absurd hseg (hnotbd s(b', c') (Finset.mem_filter.mpr ⟨he, hinc1⟩))
    · exact hinc2
  · have he := K.faces_edges f hf c' (by rw [hfeq']; simp) a' (by rw [hfeq']; simp) ha'c'.symm
    obtain ⟨K', h1, h2, h3, h4, _⟩ := insert_point_openSeg K hpV he hseg
    refine ⟨K', h1, h2, h3, fun hnotbd => h4 ?_⟩
    rcases K.inc_one_or_two s(c', a') he with hinc1 | hinc2
    · exact absurd hseg (hnotbd s(c', a') (Finset.mem_filter.mpr ⟨he, hinc1⟩))
    · exact hinc2
  · obtain ⟨K', h1, h2, h3, h4⟩ := insert_point_faceInt K hpV (hfeq' ▸ hf) hcr' hint
    exact ⟨K', h1, h3, h4, fun _ => h2⟩

/-- Insert an entire finite set `W ⊇ V` lying inside `K.region` into `K : DiskTri V`,
preserving `region`, `totalNormArea`, `totalPerim`, and (if no point of `W \ V` lies on
a boundary edge) `bdryEdges`. -/
theorem insert_finset_into_diskTri {V W : Finset Pt} (K : DiskTri V)
    (hsub : V ⊆ W) (hWreg : ∀ p ∈ W, p ∈ K.region) :
    ∃ K' : DiskTri W,
      K'.region = K.region ∧
      K'.totalNormArea = K.totalNormArea ∧
      K'.totalPerim = K.totalPerim ∧
      ((∀ p ∈ W \ V, ∀ e ∈ K.bdryEdges, p ∉ edgeInt e) → K'.bdryEdges = K.bdryEdges) := by
  -- Induction on n = (W \ V).card:
  suffices ∀ n : ℕ, ∀ (U : Finset Pt) (KU : DiskTri U),
      U ⊆ W → (W \ U).card = n → (∀ p ∈ W, p ∈ KU.region) →
      ∃ K' : DiskTri W,
        K'.region = KU.region ∧
        K'.totalNormArea = KU.totalNormArea ∧
        K'.totalPerim = KU.totalPerim ∧
        ((∀ p ∈ W \ U, ∀ e ∈ KU.bdryEdges, p ∉ edgeInt e) → K'.bdryEdges = KU.bdryEdges) by
    exact this (W \ V).card V K hsub rfl hWreg
  intro n
  induction n with
  | zero =>
    intro U KU hUW hcard _
    have hUW_eq : U = W := by
      have hem : W \ U = ∅ := Finset.card_eq_zero.mp hcard
      exact Finset.Subset.antisymm hUW (Finset.sdiff_eq_empty_iff_subset.mp hem)
    subst hUW_eq
    exact ⟨KU, rfl, rfl, rfl, fun _ => rfl⟩
  | succ k ih =>
    intro U KU hUW hcard hreg
    have hne : (W \ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_sdiff⟩ := hne
    have hpW : p ∈ W := (Finset.mem_sdiff.mp hp_sdiff).1
    have hpU : p ∉ U := (Finset.mem_sdiff.mp hp_sdiff).2
    obtain ⟨K1, hreg1, harea1, hper1, hbd1⟩ := insert_point_into_diskTri KU hpU (hreg p hpW)
    have hsub1 : insert p U ⊆ W := Finset.insert_subset hpW hUW
    have hcard1 : (W \ insert p U).card = k := by
      have h : W \ insert p U = (W \ U).erase p := by ext x; simp; tauto
      rw [h]; have := Finset.card_erase_add_one hp_sdiff; omega
    obtain ⟨K', hreg', harea', hper', hbd'⟩ := ih (insert p U) K1 hsub1 hcard1 (fun q hq => hreg1 ▸ hreg q hq)
    refine ⟨K', hreg'.trans hreg1, harea'.trans harea1, hper'.trans hper1, fun hnotbd => ?_⟩
    have hbd1_eq : K1.bdryEdges = KU.bdryEdges := hbd1 (hnotbd p hp_sdiff)
    have hbd'_eq : K'.bdryEdges = K1.bdryEdges := hbd' (fun q hq e he =>
      hnotbd q (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, fun h => (Finset.mem_sdiff.mp hq).2 (Finset.mem_insert_of_mem h)⟩)
        e (hbd1_eq ▸ he))
    exact hbd'_eq.trans hbd1_eq

end Conjectures.ArxivProblems.TriangularMinusOneAux
