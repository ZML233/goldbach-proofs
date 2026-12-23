import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge6

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.2d (`ExcessLarge5`):
Elimination of `totalP = 5` on any `HomotopyDiskPlane D V` with underlying `PhysPlane D V`,
and combined corollary `totalP_le_four`:
```lean
theorem totalP_ne_five (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) :
    G.toPlaneTri.totalP ≠ 5

theorem totalP_le_four (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) :
    G.toPlaneTri.totalP ≤ 4
```
Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7 (`large56`, `P = 5`).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge5

variable {D V : Type*}

/-! ### Shared helpers for `totalP = 5` -/

/-- No two nonadjacent vertices have 3 distinct positive common neighbors (`lemma_common_neighbors`). -/
private lemma no_three_common_pos (G_p : PhysPlane D V) {x y a b c : V}
    (hxy : x ≠ y) (hno : ¬ G_p.toPlaneTri.adj x y)
    (ha : 6 < G_p.deg a) (hb : 6 < G_p.deg b) (hc : 6 < G_p.deg c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : G_p.toPlaneTri.adj x a) (hya : G_p.toPlaneTri.adj y a)
    (hxb : G_p.toPlaneTri.adj x b) (hyb : G_p.toPlaneTri.adj y b)
    (hxc : G_p.toPlaneTri.adj x c) (hyc : G_p.toPlaneTri.adj y c) : False :=
  no_K23_pos G_p hxy hno ha hb hc hab hbc hac hxa hya hxb hyb hxc hyc

/-- Build a 2-edge critical matching `[d1, d2]` from two vertex-disjoint critical edges. -/
private lemma crit_pair_matching (G_p : PhysPlane D V) {a b c d : V}
    (h1 : G_p.isCriticalEdge a b) (h2 : G_p.isCriticalEdge c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ d1 d2 : D,
      G_p.T.vert d1 = a ∧ G_p.T.head d1 = b ∧
      G_p.T.vert d2 = c ∧ G_p.T.head d2 = d ∧
      IsCritMatching G_p.toPlaneTri [d1, d2] := by
  obtain ⟨d1, ha1, hb1, hd1⟩ := crit_dart G_p h1
  obtain ⟨d2, hc2, hd2, hcd2⟩ := crit_dart G_p h2
  refine ⟨d1, d2, ha1, hb1, hc2, hd2, ?_, ?_⟩
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> assumption
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun a' ha' => absurd ha' (by simp)) List.Pairwise.nil)
    intro e he; simp only [List.mem_singleton] at he; subst he
    rw [ha1, hb1, hc2, hd2]; exact ⟨hac, had, hbc, hbd⟩

/-- Helper: extract a regular witness (`deg = 6`) for a non-critical positive edge. -/
private lemma get_reg_witness (G_p : PhysPlane D V) (hP4 : 4 ≤ G_p.toPlaneTri.totalP)
    {x y : V} (hx : 6 < G_p.deg x) (hy : 6 < G_p.deg y)
    (hxy : G_p.toPlaneTri.adj x y) (hnc : ¬ G_p.isCriticalEdge x y) :
    ∃ w : V, G_p.deg w = 6 ∧ G_p.toPlaneTri.adj w x ∧ G_p.toPlaneTri.adj w y := by
  rcases hxy with ⟨d, h1, h2⟩
  have hle6 : ∀ z : V, (G_p.toPlaneTri.adj x z ∧ G_p.toPlaneTri.adj y z) → G_p.deg z ≤ 6 := fun z ⟨hxz, hyz⟩ => by
    by_contra hgt; push Not at hgt
    exact (G_p.cor_bounds.2.2.2 hP4).2.2 x y z (by unfold PlaneTri.defc; omega)
      (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
      ⟨d, h1, h2⟩ hyz (G_p.toPlaneTri.adj_symm hxz)
  by_cases hl : 6 ≤ G_p.deg (G_p.toPlaneTri.oppLeft d)
  · have hax : G_p.toPlaneTri.adj x (G_p.toPlaneTri.oppLeft d) := h1 ▸ G_p.toPlaneTri.adj_vert_oppLeft d
    have hay : G_p.toPlaneTri.adj y (G_p.toPlaneTri.oppLeft d) := h2 ▸ G_p.toPlaneTri.adj_head_oppLeft d
    exact ⟨_, le_antisymm (hle6 _ ⟨hax, hay⟩) hl, G_p.toPlaneTri.adj_symm hax, G_p.toPlaneTri.adj_symm hay⟩
  · have hr : 6 ≤ G_p.deg (G_p.toPlaneTri.oppRight d) := by
      by_contra hlt; push Not at hlt; exact hnc ⟨d, h1, h2, hx, hy, by omega, hlt⟩
    have hax : G_p.toPlaneTri.adj x (G_p.toPlaneTri.oppRight d) := h1 ▸ G_p.toPlaneTri.adj_vert_oppRight d
    have hay : G_p.toPlaneTri.adj y (G_p.toPlaneTri.oppRight d) := h2 ▸ G_p.toPlaneTri.adj_head_oppRight d
    exact ⟨_, le_antisymm (hle6 _ ⟨hax, hay⟩) hr, G_p.toPlaneTri.adj_symm hax, G_p.toPlaneTri.adj_symm hay⟩

/-- Helper: `sharedDeg5` membership gives a `deg 5` vertex adjacent to both endpoints of both darts. -/
private lemma shared_deg5_adj (G_p : PhysPlane D V) {d1 d2 : D}
    {z : V} (hz : z ∈ sharedDeg5 G_p.toPlaneTri [d1, d2]) :
    G_p.deg z = 5 ∧
    (z = G_p.toPlaneTri.oppLeft d1 ∨ z = G_p.toPlaneTri.oppRight d1) ∧
    (z = G_p.toPlaneTri.oppLeft d2 ∨ z = G_p.toPlaneTri.oppRight d2) ∧
    G_p.toPlaneTri.adj z (G_p.T.vert d1) ∧ G_p.toPlaneTri.adj z (G_p.T.head d1) ∧
    G_p.toPlaneTri.adj z (G_p.T.vert d2) ∧ G_p.toPlaneTri.adj z (G_p.T.head d2) := by
  have hz5 : G_p.deg z = 5 := (Finset.mem_filter.mp hz).2.1
  have hocc : 2 ≤ oppCount G_p.toPlaneTri [d1, d2] z := (Finset.mem_filter.mp hz).2.2
  have hb1 : z = G_p.toPlaneTri.oppLeft d1 ∨ z = G_p.toPlaneTri.oppRight d1 := by
    by_contra h1; unfold oppCount at hocc
    simp only [List.filter_cons, List.filter_nil, h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hocc
    by_cases h2 : z = G_p.toPlaneTri.oppLeft d2 ∨ z = G_p.toPlaneTri.oppRight d2 <;> simp [h2] at hocc
  have hb2 : z = G_p.toPlaneTri.oppLeft d2 ∨ z = G_p.toPlaneTri.oppRight d2 := by
    by_contra h2; unfold oppCount at hocc
    simp only [List.filter_cons, List.filter_nil, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.length_nil] at hocc
    by_cases h1 : z = G_p.toPlaneTri.oppLeft d1 ∨ z = G_p.toPlaneTri.oppRight d1 <;> simp [h1] at hocc
  refine ⟨hz5, hb1, hb2, ?_, ?_, ?_, ?_⟩
  · exact hb1.elim (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppLeft d1))
                   (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppRight d1))
  · exact hb1.elim (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_head_oppLeft d1))
                   (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_head_oppRight d1))
  · exact hb2.elim (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppLeft d2))
                   (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppRight d2))
  · exact hb2.elim (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_head_oppLeft d2))
                   (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_head_oppRight d2))

/-- Neighbor list around a vertex `v` of degree `k` in CW order (`rotVInv`). -/
private lemma link_cycle (G : PhysPlane D V) {v : V} {k : ℕ} (hk : G.deg v = k) :
    ∃ nw : Fin k → V,
      Function.Injective nw ∧
      (∀ x : V, G.toPlaneTri.adj v x ↔ ∃ i : Fin k, nw i = x) ∧
      (∀ i : Fin k, G.toPlaneTri.boundsFace (nw i) (nw ⟨(i.val + 1) % k, Nat.mod_lt _ (by have := G.deg_pos v; omega)⟩) v) := by
  have hk_pos : 0 < k := by have := G.deg_pos v; omega
  obtain ⟨e₀, he₀⟩ := G.exists_dart v
  let nw : Fin k → V := fun i => G.T.head (G.T.rotVInv^[i.val] e₀)
  refine ⟨nw, ?_, ?_, ?_⟩
  · intro i j hij
    have hv1 : G.T.vert (G.T.rotVInv^[i.val] e₀) = v := by rw [vert_rotVInv_iter, he₀]
    have hv2 : G.T.vert (G.T.rotVInv^[j.val] e₀) = v := by rw [vert_rotVInv_iter, he₀]
    have hdeq := G.no_parallel _ _ (hv1.trans hv2.symm) hij
    by_contra hne; have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hst : G.T.rotVInv^[j.val - i.val] (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[i.val] e₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hdeq]
      exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [hv1, hk]; omega) hst
    · have hst : G.T.rotVInv^[i.val - j.val] (G.T.rotVInv^[j.val] e₀) = G.T.rotVInv^[j.val] e₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), ← hdeq]
      exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [hv2, hk]; omega) hst
  · intro x; constructor
    · rintro ⟨d, hdv, hdh⟩
      obtain ⟨m, hm, hmeq⟩ := rotVInv_trans G.toPlaneTri e₀ d (he₀.trans hdv.symm)
      rw [he₀, hk] at hm; exact ⟨⟨m, hm⟩, by dsimp only [nw]; rw [hmeq, hdh]⟩
    · rintro ⟨i, rfl⟩; exact ⟨G.T.rotVInv^[i.val] e₀, by rw [vert_rotVInv_iter, he₀], rfl⟩
  · intro i
    have hstep : G.T.rotVInv (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[(i.val + 1) % k] e₀ := by
      have hsucc : G.T.rotVInv (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[i.val + 1] e₀ :=
        (Function.iterate_succ_apply' G.T.rotVInv i.val e₀).symm
      rw [hsucc]
      by_cases hlt : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i.val + 1 = k := by omega
        rw [heq, Nat.mod_self, Function.iterate_zero_apply, ← hk, ← he₀]
        exact rotVInv_pow_deg G.toPlaneTri e₀
    set d := G.T.rotVInv^[i.val] e₀
    set d' := G.T.nextF (G.T.twin d)
    have hcyc : G.toPlaneTri.isFace (G.T.vert d') (G.T.head d') (G.toPlaneTri.oppLeft d') := ⟨d', rfl, rfl, rfl⟩
    have hv' : G.T.vert d' = v := by
      dsimp only [d']; rw [G.T.vert_nextF, G.T.twin_invol, vert_rotVInv_iter, he₀]
    have hh' : G.T.head d' = nw ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩ := by
      change G.T.head (G.T.rotVInv d) = nw ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
      rw [hstep]
    have ho' : G.toPlaneTri.oppLeft d' = nw i := by
      unfold PlaneTri.oppLeft; dsimp only [d']; rw [G.T.prevF_nextF]; rfl
    rw [hv', hh', ho'] at hcyc
    exact Or.inr (G.toPlaneTri.isFace_cyc hcyc)

private lemma sym2_adj_of_eq (G_p : PhysPlane D V) {d' : D} {p q : V}
    (h : s(G_p.T.vert d', G_p.T.head d') = s(p, q)) : G_p.toPlaneTri.adj p q := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨d', h1, h2⟩
  · exact G_p.toPlaneTri.adj_symm ⟨d', h1, h2⟩

private lemma no_unsupp_tri3_sym2 (G_p : PhysPlane D V) {X : Finset V} {d' : D} {p q r : V}
    (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X)
    (h1 : G_p.toPlaneTri.adj p q) (h2 : G_p.toPlaneTri.adj q r) (h3 : G_p.toPlaneTri.adj p r)
    (hneL : G_p.toPlaneTri.oppLeft d' ∉ X) (hneR : G_p.toPlaneTri.oppRight d' ∉ X)
    (hs : s(G_p.T.vert d', G_p.T.head d') = s(p, q) ∨ s(G_p.T.vert d', G_p.T.head d') = s(q, r) ∨
          s(G_p.T.vert d', G_p.T.head d') = s(p, r)) : False := by
  rcases hs with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨hv, hh⟩ | ⟨hv, hh⟩
  · exact no_unsupp_tri3 G_p hp hq hr h1 h2 h3 (Or.inl hv) (Or.inr (Or.inl hh)) hneL hneR
  · exact no_unsupp_tri3 G_p hp hq hr h1 h2 h3 (Or.inr (Or.inl hv)) (Or.inl hh) hneL hneR
  · exact no_unsupp_tri3 G_p hp hq hr h1 h2 h3 (Or.inr (Or.inl hv)) (Or.inr (Or.inr hh)) hneL hneR
  · exact no_unsupp_tri3 G_p hp hq hr h1 h2 h3 (Or.inr (Or.inr hv)) (Or.inr (Or.inl hh)) hneL hneR
  · exact no_unsupp_tri3 G_p hp hq hr h1 h2 h3 (Or.inl hv) (Or.inr (Or.inr hh)) hneL hneR
  · exact no_unsupp_tri3 G_p hp hq hr h1 h2 h3 (Or.inr (Or.inr hv)) (Or.inl hh) hneL hneR

/-! ### The 5 cases of `totalP = 5` with all positive vertices of degree 7 -/

set_option maxHeartbeats 800000 in
/-- Case 1: `G_+ = C_5` (all `deg 7`). -/
private lemma no_P5_C5 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP5 : G_p.toPlaneTri.totalP = 5)
    (a : Fin 5 → V) (hinj : Function.Injective a)
    (hdeg7 : ∀ i : Fin 5, G_p.deg (a i) = 7)
    (hPeq : G_p.posVerts = {a 0, a 1, a 2, a 3, a 4})
    (hadj : ∀ i : Fin 5, G_p.toPlaneTri.adj (a i) (a (i + 1)))
    (hno : ∀ i j : Fin 5, j ≠ i + 1 → i ≠ j + 1 → ¬ G_p.toPlaneTri.adj (a i) (a j)) :
    False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hpos : ∀ i : Fin 5, 6 < G_p.deg (a i) := fun i => by rw [hdeg7 i]; omega
  let C : List V := [a 0, a 1, a 2, a 3, a 4]
  have hC_nod : C.Nodup := by
    simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by simp [hinj.ne (by decide : (0 : Fin 5) ≠ 1), hinj.ne (by decide : (0 : Fin 5) ≠ 2),
                    hinj.ne (by decide : (0 : Fin 5) ≠ 3), hinj.ne (by decide : (0 : Fin 5) ≠ 4)],
      by simp [hinj.ne (by decide : (1 : Fin 5) ≠ 2), hinj.ne (by decide : (1 : Fin 5) ≠ 3),
               hinj.ne (by decide : (1 : Fin 5) ≠ 4)],
      by simp [hinj.ne (by decide : (2 : Fin 5) ≠ 3), hinj.ne (by decide : (2 : Fin 5) ≠ 4)],
      by simp [hinj.ne (by decide : (3 : Fin 5) ≠ 4)], by simp⟩
  have hC_get : ∀ i : Fin 5, C[i.val]'(by simp [C]) = a i := fun i => by fin_cases i <;> rfl
  have hC_adj : ∀ i : Fin C.length, G_p.toPlaneTri.adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by simp [C]))) := by
    intro ⟨k, hk⟩
    have hk5 : k < 5 := by simp [C] at hk; exact hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact hadj 0
    · exact hadj 1
    · exact hadj 2
    · exact hadj 3
    · simp only [C, List.length_cons, List.length_nil]; exact hadj 4
  have hC_nc : ∀ i j : Fin C.length,
      (i.val + 1) % C.length ≠ j.val → (j.val + 1) % C.length ≠ i.val → ¬ G_p.toPlaneTri.adj C[i] C[j] := by
    intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
    have hk5 : k < 5 := by simp [C] at hk; exact hk
    have hl5 : l < 5 := by simp [C] at hl; exact hl
    have h1' : (⟨l, hl5⟩ : Fin 5) ≠ ⟨k, hk5⟩ + 1 := fun heq => h1 (by have := congrArg Fin.val heq; simp [C, Fin.val_add] at this ⊢; omega)
    have h2' : (⟨k, hk5⟩ : Fin 5) ≠ ⟨l, hl5⟩ + 1 := fun heq => h2 (by have := congrArg Fin.val heq; simp [C, Fin.val_add] at this ⊢; omega)
    simpa [hC_get ⟨k, hk5⟩, hC_get ⟨l, hl5⟩] using hno ⟨k, hk5⟩ ⟨l, hl5⟩ h1' h2'
  have hC : G_p.toPlaneTri.isChordless C := ⟨by simp [C], hC_nod, hC_adj, hC_nc⟩
  have hC_mem : ∀ i : Fin 5, a i ∈ C.toFinset := fun i => by fin_cases i <;> simp [C]
  have hC_eq_P : C.toFinset = G_p.posVerts := by rw [hPeq]; ext v; simp [C]
  obtain ⟨intV, e_i, hdisj, hclosed, hopp, heuler, ht0, ht1, ht2, ht3, hwheel⟩ :=
    G_p.cycle_enclosure C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have hdefc_le3 := G_p.chordless_cycle_interior_defc_le_three hC hdisj hclosed hopp
  have hdefc_eq : ∑ v ∈ intV, (-G_p.toPlaneTri.defc v) = 3 * (intV.card : ℤ) - 5 + 3 - (e_i : ℤ) := by
    have h1 : ∑ v ∈ intV, (-G_p.toPlaneTri.defc v) = 6 * (intV.card : ℤ) - ∑ v ∈ intV, (G_p.deg v : ℤ) := by
      unfold PlaneTri.defc
      rw [Finset.sum_congr rfl (fun v _ => show -((G_p.deg v : ℤ) - 6) = 6 - (G_p.deg v : ℤ) by ring),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hlen : C.length = 5 := rfl; rw [hlen] at heuler; omega
  have hne0 : intV.card ≠ 0 := fun h0 => by
    obtain ⟨i, j, h_a, h1, h2⟩ := ht0 h0 (by simp [C]); exact hC_nc i j h1 h2 h_a
  have hlt3 : intV.card < 3 := by by_contra hge; push Not at hge; have := ht3 hge; omega
  rcases (by omega : intV.card = 1 ∨ intV.card = 2) with hc1 | hc2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    have hei0 := ht1 (Finset.card_singleton u)
    simp only [Finset.sum_singleton, Finset.card_singleton, hei0] at heuler
    have hu5 : G_p.deg u = 5 := by have : C.length = 5 := rfl; rw [this] at heuler; omega
    have hu_adj : ∀ v ∈ C.toFinset, G_p.toPlaneTri.adj u v := hwheel (Finset.card_singleton u) u (Finset.mem_singleton_self u)
    let X : Finset V := insert u G_p.posVerts
    have hbin := G_p.lemma_binary_edges X ∅ fun d' hd' => by
      exfalso
      rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
      have htk : ∀ {x y z : V}, x ∈ X → y ∈ X → z ∈ X →
          G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → G_p.toPlaneTri.adj x z →
          (G_p.T.vert d' = x ∨ G_p.T.vert d' = y ∨ G_p.T.vert d' = z) →
          (G_p.T.head d' = x ∨ G_p.T.head d' = y ∨ G_p.T.head d' = z) → False :=
        fun hx hy hz h1 h2 h3 hv hh => no_unsupp_tri3 G_p hx hy hz h1 h2 h3 hv hh hneL hneR
      have huX : u ∈ X := Finset.mem_insert_self u _
      have haX : ∀ i : Fin 5, a i ∈ X := fun i => Finset.mem_insert_of_mem (hC_eq_P ▸ hC_mem i)
      dsimp only [X] at hd1 hd2; rw [← hC_eq_P] at hd1 hd2
      rcases Finset.mem_insert.mp hd1 with h1 | h1
      · rcases Finset.mem_insert.mp hd2 with h2 | h2
        · exact G_p.no_loop d' (h1.trans h2.symm)
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2)
          let i : Fin 5 := ⟨k, by simp [C] at hk; exact hk⟩
          have hi : G_p.T.head d' = a i := by rw [← hkeq, hC_get i]
          exact htk huX (haX i) (haX (i + 1)) (hu_adj _ (hC_mem i)) (hadj i) (hu_adj _ (hC_mem (i + 1)))
            (Or.inl h1) (Or.inr (Or.inl hi))
      · rcases Finset.mem_insert.mp hd2 with h2 | h2
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
          let i : Fin 5 := ⟨k, by simp [C] at hk; exact hk⟩
          have hi : G_p.T.vert d' = a i := by rw [← hkeq, hC_get i]
          exact htk huX (haX i) (haX (i + 1)) (hu_adj _ (hC_mem i)) (hadj i) (hu_adj _ (hC_mem (i + 1)))
            (Or.inr (Or.inl hi)) (Or.inl h2)
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
          obtain ⟨l, hl, hleq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2)
          let i : Fin 5 := ⟨k, by simp [C] at hk; exact hk⟩
          let j : Fin 5 := ⟨l, by simp [C] at hl; exact hl⟩
          have hi : G_p.T.vert d' = a i := by rw [← hkeq, hC_get i]
          have hj : G_p.T.head d' = a j := by rw [← hleq, hC_get j]
          have h_ij : G_p.toPlaneTri.adj (a i) (a j) := ⟨d', hi, hj⟩
          by_cases h1' : j = i + 1
          · exact htk huX (haX i) (haX j) (hu_adj _ (hC_mem i)) h_ij (hu_adj _ (hC_mem j)) (Or.inr (Or.inl hi)) (Or.inr (Or.inr hj))
          · by_cases h2' : i = j + 1
            · exact htk huX (haX i) (haX j) (hu_adj _ (hC_mem i)) h_ij (hu_adj _ (hC_mem j)) (Or.inr (Or.inl hi)) (Or.inr (Or.inr hj))
            · exact hno i j h1' h2' h_ij
    have hu_not : u ∉ G_p.posVerts := fun h => by
      rw [← hC_eq_P] at h; exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self u) h
    have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 4 := by
      dsimp only [X]; rw [Finset.sum_insert hu_not, G_p.sum_defc_posVerts_eq_totalP, hP5]
      unfold PlaneTri.defc; rw [hu5]; norm_num
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hbin; omega
  · have ⟨hle1, hex_adj⟩ := ht2 hc2
    have hei1 : e_i = 1 := by omega
    obtain ⟨u0, hu0, w0, hw0, huw_ne, huw_adj⟩ := hex_adj hei1
    have hpair0 : intV = {u0, w0} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huw_ne, hc2]
    rw [hpair0, Finset.sum_pair huw_ne, Finset.card_pair huw_ne, hei1] at heuler
    have hdu0 := G_p.deg_ge_four u0; have hdw0 := G_p.deg_ge_four w0
    have hswap : ∃ u w : V, u ∈ intV ∧ w ∈ intV ∧ u ≠ w ∧ G_p.toPlaneTri.adj u w ∧ G_p.deg u = 4 ∧ G_p.deg w = 5 := by
      have hlen : C.length = 5 := rfl; rw [hlen] at heuler
      rcases (by omega : (G_p.deg u0 = 4 ∧ G_p.deg w0 = 5) ∨ (G_p.deg u0 = 5 ∧ G_p.deg w0 = 4)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u0, w0, hu0, hw0, huw_ne, huw_adj, h1, h2⟩
      · exact ⟨w0, u0, hw0, hu0, huw_ne.symm, G_p.toPlaneTri.adj_symm huw_adj, h2, h1⟩
    obtain ⟨u, w, hu, hw, huw, huw_adj', hu4, hw5⟩ := hswap
    have hpair : intV = {u, w} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huw, hc2]
    have hu_notC : u ∉ C.toFinset := Finset.disjoint_left.mp hdisj hu
    have hw_notC : w ∉ C.toFinset := Finset.disjoint_left.mp hdisj hw

    let missed : Finset (Fin 5) := Finset.univ.filter (fun i => ¬ G_p.toPlaneTri.adj u (a i))
    have hmissed_ge2 : 2 ≤ missed.card := by
      let hit : Finset (Fin 5) := Finset.univ.filter (fun i => G_p.toPlaneTri.adj u (a i))
      have hhit_le3 : hit.card ≤ 3 := by
        obtain ⟨nu, hnu_inj, hnu_iff, _⟩ := link_cycle G_p hu4
        obtain ⟨iw, hiw⟩ := (hnu_iff w).mp huw_adj'
        let f : Fin 5 → Fin 4 := fun i => if h : G_p.toPlaneTri.adj u (a i) then ((hnu_iff (a i)).mp h).choose else iw
        have hnot_iw : iw ∉ hit.image f := by
          intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
          have hia : G_p.toPlaneTri.adj u (a i) := (Finset.mem_filter.mp hi).2
          have h1 : nu (f i) = a i := by dsimp [f]; rw [dif_pos hia]; exact ((hnu_iff (a i)).mp hia).choose_spec
          rw [heq, hiw] at h1; exact hw_notC (h1 ▸ hC_mem i)
        have hcard_img : (hit.image f).card = hit.card :=
          Finset.card_image_of_injOn fun i hi j hj heq => by
            have hia := (Finset.mem_filter.mp hi).2; have hja := (Finset.mem_filter.mp hj).2
            have h1 : nu (f i) = a i := by dsimp [f]; rw [dif_pos hia]; exact ((hnu_iff (a i)).mp hia).choose_spec
            have h2 : nu (f j) = a j := by dsimp [f]; rw [dif_pos hja]; exact ((hnu_iff (a j)).mp hja).choose_spec
            exact hinj (h1.symm.trans (by rw [heq]; exact h2))
        have hle4 := Finset.card_le_univ (insert iw (hit.image f))
        rw [Finset.card_insert_of_notMem hnot_iw, hcard_img] at hle4
        simp only [Fintype.card_fin] at hle4; omega
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (p := fun i => G_p.toPlaneTri.adj u (a i))
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      change hit.card + missed.card = 5 at htot; omega
    obtain ⟨m1, hm1, m2, hm2, hm12⟩ := Finset.one_lt_card.mp (by omega : 1 < missed.card)
    have hno_u1 := (Finset.mem_filter.mp hm1).2
    have hno_u2 := (Finset.mem_filter.mp hm2).2
    have hm_adj : m2 = m1 + 1 ∨ m1 = m2 + 1 := by
      by_contra hn; push Not at hn
      exact G_p.deg4_disj_two_pos_impossible (hpos m1) (hpos m2) (hinj.ne hm12) (hno m1 m2 hn.1 hn.2) hu4 hno_u1 hno_u2
    obtain ⟨r, hr_miss⟩ : ∃ r : Fin 5, ¬ G_p.toPlaneTri.adj u (a r) ∧ ¬ G_p.toPlaneTri.adj u (a (r + 1)) :=
      hm_adj.elim (fun h => ⟨m1, hno_u1, h ▸ hno_u2⟩) (fun h => ⟨m2, hno_u2, h ▸ hno_u1⟩)

    let b : Fin 5 → V := fun i => a (r + i)
    have hb_inj : Function.Injective b := fun i j hij => add_left_cancel (hinj hij)
    have hb_deg7 : ∀ i : Fin 5, G_p.deg (b i) = 7 := fun i => hdeg7 _
    have hb_pos : ∀ i : Fin 5, 6 < G_p.deg (b i) := fun i => hpos _
    have hb_adj : ∀ i : Fin 5, G_p.toPlaneTri.adj (b i) (b (i + 1)) := fun i => by
      dsimp [b]; rw [← add_assoc]; exact hadj (r + i)
    have hb_no : ∀ i j : Fin 5, j ≠ i + 1 → i ≠ j + 1 → ¬ G_p.toPlaneTri.adj (b i) (b j) := fun i j h1 h2 =>
      hno (r + i) (r + j) (fun heq => h1 (add_left_cancel (by rwa [add_assoc] at heq)))
                          (fun heq => h2 (add_left_cancel (by rwa [add_assoc] at heq)))
    have hb_C : ∀ i : Fin 5, b i ∈ C.toFinset := fun i => hC_mem _
    have hno_ub0 : ¬ G_p.toPlaneTri.adj u (b 0) := by dsimp [b]; rw [add_zero]; exact hr_miss.1
    have hno_ub1 : ¬ G_p.toPlaneTri.adj u (b 1) := hr_miss.2

    obtain ⟨nu, hnu_inj, hnu_iff, hnu_bf⟩ := link_cycle G_p hu4
    have hnu_mem : ∀ k : Fin 4, nu k = w ∨ nu k = b 2 ∨ nu k = b 3 ∨ nu k = b 4 := fun k => by
      have hu_n : G_p.toPlaneTri.adj u (nu k) := (hnu_iff (nu k)).mpr ⟨k, rfl⟩
      rcases hclosed u hu (nu k) hu_n with h1 | h2
      · rw [hpair] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        exact Or.inl (h1.resolve_left (fun heq => by rw [heq] at hu_n; rcases hu_n with ⟨d, d1, d2⟩; exact G_p.no_loop d (d1.trans d2.symm)))
      · rw [hC_eq_P, hPeq] at h2
        have hbi : ∃ i : Fin 5, nu k = b i := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h | h | h | h | h
          · exact ⟨0 - r, by dsimp [b]; simp [h]⟩
          · exact ⟨1 - r, by dsimp [b]; simp [h]⟩
          · exact ⟨2 - r, by dsimp [b]; simp [h]⟩
          · exact ⟨3 - r, by dsimp [b]; simp [h]⟩
          · exact ⟨4 - r, by dsimp [b]; simp [h]⟩
        obtain ⟨i, hi⟩ := hbi
        fin_cases i
        · exact absurd (hi ▸ hu_n) hno_ub0
        · exact absurd (hi ▸ hu_n) hno_ub1
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr hi))
    obtain ⟨iw, hiw⟩ := (hnu_iff w).mp huw_adj'

    have hnu_not_w : ∀ k : Fin 4, k ≠ iw → nu k = b 2 ∨ nu k = b 3 ∨ nu k = b 4 := fun k hk =>
      (hnu_mem k).resolve_left (fun heq => hk (hnu_inj (heq.trans hiw.symm)))
    have hadj_link : ∀ k : Fin 4, G_p.toPlaneTri.adj (nu k) (nu (k + 1)) := fun k => (G_p.boundsFace_adj_and_opp (hnu_bf k)).1
    have hnu2_b3 : nu (iw + 2) = b 3 := by
      have ha1 := hadj_link (iw + 1); have ha2 := hadj_link (iw + 2)
      rw [show iw + 1 + 1 = iw + 2 by fin_cases iw <;> decide] at ha1
      rw [show iw + 2 + 1 = iw + 3 by fin_cases iw <;> decide] at ha2
      have hne1 : iw + 1 ≠ iw := by fin_cases iw <;> decide
      have hne2 : iw + 2 ≠ iw := by fin_cases iw <;> decide
      have hne3 : iw + 3 ≠ iw := by fin_cases iw <;> decide
      have hd12 : nu (iw + 1) ≠ nu (iw + 2) := hnu_inj.ne (by fin_cases iw <;> decide)
      have hd23 : nu (iw + 2) ≠ nu (iw + 3) := hnu_inj.ne (by fin_cases iw <;> decide)
      have hd13 : nu (iw + 1) ≠ nu (iw + 3) := hnu_inj.ne (by fin_cases iw <;> decide)
      rcases hnu_not_w (iw + 1) hne1 with h1 | h1 | h1 <;>
        rcases hnu_not_w (iw + 2) hne2 with h2 | h2 | h2 <;>
        rcases hnu_not_w (iw + 3) hne3 with h3 | h3 | h3
      all_goals first
        | exact h2
        | exact (hd12 (h1.trans h2.symm)).elim
        | exact (hd23 (h2.trans h3.symm)).elim
        | exact (hd13 (h1.trans h3.symm)).elim
        | (rw [h1, h2] at ha1; exact (hb_no 4 2 (by decide) (by decide) ha1).elim)
        | (rw [h1, h2] at ha1; exact (hb_no 2 4 (by decide) (by decide) ha1).elim)
        | (rw [h2, h3] at ha2; exact (hb_no 2 4 (by decide) (by decide) ha2).elim)
        | (rw [h2, h3] at ha2; exact (hb_no 4 2 (by decide) (by decide) ha2).elim)
    have hu_adj_b2 : G_p.toPlaneTri.adj u (b 2) := by
      have h1 := hnu_not_w (iw + 1) (by fin_cases iw <;> decide)
      have h3 := hnu_not_w (iw + 3) (by fin_cases iw <;> decide)
      have hne1 : nu (iw + 1) ≠ b 3 := hnu2_b3 ▸ hnu_inj.ne (by fin_cases iw <;> decide)
      have hne3 : nu (iw + 3) ≠ b 3 := hnu2_b3 ▸ hnu_inj.ne (by fin_cases iw <;> decide)
      have hd13 : nu (iw + 1) ≠ nu (iw + 3) := hnu_inj.ne (by fin_cases iw <;> decide)
      rcases h1 with h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3
      · exact (hd13 (h1.trans h3.symm)).elim
      · exact (hne3 h3).elim
      · exact (hnu_iff (b 2)).mpr ⟨iw + 1, h1⟩
      · exact (hne1 h1).elim
      · exact (hne1 h1).elim
      · exact (hne1 h1).elim
      · exact (hnu_iff (b 2)).mpr ⟨iw + 3, h3⟩
      · exact (hne3 h3).elim
      · exact (hd13 (h1.trans h3.symm)).elim
    have hu_adj_b4 : G_p.toPlaneTri.adj u (b 4) := by
      have h1 := hnu_not_w (iw + 1) (by fin_cases iw <;> decide)
      have h3 := hnu_not_w (iw + 3) (by fin_cases iw <;> decide)
      have hne1 : nu (iw + 1) ≠ b 3 := hnu2_b3 ▸ hnu_inj.ne (by fin_cases iw <;> decide)
      have hne3 : nu (iw + 3) ≠ b 3 := hnu2_b3 ▸ hnu_inj.ne (by fin_cases iw <;> decide)
      have hd13 : nu (iw + 1) ≠ nu (iw + 3) := hnu_inj.ne (by fin_cases iw <;> decide)
      rcases h1 with h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3
      · exact (hd13 (h1.trans h3.symm)).elim
      · exact (hne3 h3).elim
      · exact (hnu_iff (b 4)).mpr ⟨iw + 3, h3⟩
      · exact (hne1 h1).elim
      · exact (hne1 h1).elim
      · exact (hne1 h1).elim
      · exact (hnu_iff (b 4)).mpr ⟨iw + 1, h1⟩
      · exact (hne3 h3).elim
      · exact (hd13 (h1.trans h3.symm)).elim
    have hu_adj_b3 : G_p.toPlaneTri.adj u (b 3) := (hnu_iff (b 3)).mpr ⟨iw + 2, hnu2_b3⟩

    obtain ⟨nw, hnw_inj, hnw_iff, hnw_bf⟩ := link_cycle G_p hw5
    have hnw_mem : ∀ k : Fin 5, nw k = u ∨ nw k = b 0 ∨ nw k = b 1 ∨ nw k = b 2 ∨ nw k = b 3 ∨ nw k = b 4 := fun k => by
      have hw_n : G_p.toPlaneTri.adj w (nw k) := (hnw_iff (nw k)).mpr ⟨k, rfl⟩
      rcases hclosed w hw (nw k) hw_n with h1 | h2
      · rw [hpair] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        exact Or.inl (h1.resolve_right (fun heq => by rw [heq] at hw_n; rcases hw_n with ⟨d, d1, d2⟩; exact G_p.no_loop d (d1.trans d2.symm)))
      · rw [hC_eq_P, hPeq] at h2
        have hbi : ∃ i : Fin 5, nw k = b i := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h | h | h | h | h
          · exact ⟨0 - r, by dsimp [b]; simp [h]⟩
          · exact ⟨1 - r, by dsimp [b]; simp [h]⟩
          · exact ⟨2 - r, by dsimp [b]; simp [h]⟩
          · exact ⟨3 - r, by dsimp [b]; simp [h]⟩
          · exact ⟨4 - r, by dsimp [b]; simp [h]⟩
        obtain ⟨i, hi⟩ := hbi
        fin_cases i
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))
    have hno_wb3 : ¬ G_p.toPlaneTri.adj w (b 3) := by
      intro hwb3

      -- Wait: every vertex of `nw` is in `{u, b 0, b 1, b 2, b 3, b 4}` (size 6), so exactly ONE vertex `miss` is omitted.
      -- Since `w ~ u, b 2, b 4, b 3`, `miss ∈ {b 0, b 1}`.
      -- Either way, `b 1` (if `miss = b 0`) or `b 0` (if `miss = b 1`) has degree ≤ 1 in `nw`, impossible!
      have hwb2 : G_p.toPlaneTri.adj w (b 2) := by
        have hbf := hnu_bf iw
        rw [show (⟨(iw.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = iw + 1 by fin_cases iw <;> decide, hiw] at hbf
        have ha1 := (G_p.boundsFace_adj_and_opp hbf).1
        have hbf' := hnu_bf (iw + 3)
        rw [show (⟨((iw + 3).val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = iw by fin_cases iw <;> decide, hiw] at hbf'
        have ha2 := (G_p.boundsFace_adj_and_opp hbf').1
        have h1 := hnu_not_w (iw + 1) (by fin_cases iw <;> decide)
        have h3 := hnu_not_w (iw + 3) (by fin_cases iw <;> decide)
        have hne1 : nu (iw + 1) ≠ b 3 := hnu2_b3 ▸ hnu_inj.ne (by fin_cases iw <;> decide)
        have hne3 : nu (iw + 3) ≠ b 3 := hnu2_b3 ▸ hnu_inj.ne (by fin_cases iw <;> decide)
        have hd13 : nu (iw + 1) ≠ nu (iw + 3) := hnu_inj.ne (by fin_cases iw <;> decide)
        rcases h1 with h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3
        · exact (hd13 (h1.trans h3.symm)).elim
        · exact (hne3 h3).elim
        · rw [h1] at ha1; exact ha1
        · exact (hne1 h1).elim
        · exact (hne1 h1).elim
        · exact (hne1 h1).elim
        · rw [h3] at ha2; exact G_p.toPlaneTri.adj_symm ha2
        · exact (hne3 h3).elim
        · exact (hd13 (h1.trans h3.symm)).elim
      have hwb4 : G_p.toPlaneTri.adj w (b 4) := by
        have hbf := hnu_bf iw
        rw [show (⟨(iw.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = iw + 1 by fin_cases iw <;> decide, hiw] at hbf
        have ha1 := (G_p.boundsFace_adj_and_opp hbf).1
        have hbf' := hnu_bf (iw + 3)
        rw [show (⟨((iw + 3).val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = iw by fin_cases iw <;> decide, hiw] at hbf'
        have ha2 := (G_p.boundsFace_adj_and_opp hbf').1
        have h1 := hnu_not_w (iw + 1) (by fin_cases iw <;> decide)
        have h3 := hnu_not_w (iw + 3) (by fin_cases iw <;> decide)
        have hne1 : nu (iw + 1) ≠ b 3 := hnu2_b3 ▸ hnu_inj.ne (by fin_cases iw <;> decide)
        have hne3 : nu (iw + 3) ≠ b 3 := hnu2_b3 ▸ hnu_inj.ne (by fin_cases iw <;> decide)
        have hd13 : nu (iw + 1) ≠ nu (iw + 3) := hnu_inj.ne (by fin_cases iw <;> decide)
        rcases h1 with h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3
        · exact (hd13 (h1.trans h3.symm)).elim
        · exact (hne3 h3).elim
        · rw [h3] at ha2; exact G_p.toPlaneTri.adj_symm ha2
        · exact (hne1 h1).elim
        · exact (hne1 h1).elim
        · exact (hne1 h1).elim
        · rw [h1] at ha1; exact ha1
        · exact (hne3 h3).elim
        · exact (hd13 (h1.trans h3.symm)).elim
      have hnw_adj : ∀ k : Fin 5, G_p.toPlaneTri.adj (nw k) (nw (k + 1)) := fun k => (G_p.boundsFace_adj_and_opp (hnw_bf k)).1
      -- Check if `b 0` or `b 1` is in `nw`: whichever is in `nw` has 2 neighbors in `nw`, forcing the other to be in `nw` too!
      have hdeg2_b0 : ∀ k : Fin 5, nw k = b 0 → False := fun k hk => by
        have hp := hnw_adj (k + 4); rw [show k + 4 + 1 = k by fin_cases k <;> decide, hk] at hp
        have hn := hnw_adj k; rw [hk] at hn
        have hnb1 : nw (k + 4) = b 1 ∨ nw (k + 4) = b 4 := by
          rcases hnw_mem (k + 4) with h | h | h | h | h | h
          · rw [h] at hp; exact (hno_ub0 hp).elim
          · exact ((hnw_inj.ne (by fin_cases k <;> decide)) (h.trans hk.symm)).elim
          · exact Or.inl h
          · rw [h] at hp; exact (hb_no 2 0 (by decide) (by decide) hp).elim
          · rw [h] at hp; exact (hb_no 3 0 (by decide) (by decide) hp).elim
          · exact Or.inr h
        have hnb2 : nw (k + 1) = b 1 ∨ nw (k + 1) = b 4 := by
          rcases hnw_mem (k + 1) with h | h | h | h | h | h
          · rw [h] at hn; exact (hno_ub0 (G_p.toPlaneTri.adj_symm hn)).elim
          · exact ((hnw_inj.ne (by fin_cases k <;> decide)) (h.trans hk.symm)).elim
          · exact Or.inl h
          · rw [h] at hn; exact (hb_no 0 2 (by decide) (by decide) hn).elim
          · rw [h] at hn; exact (hb_no 0 3 (by decide) (by decide) hn).elim
          · exact Or.inr h
        have hd : nw (k + 4) ≠ nw (k + 1) := hnw_inj.ne (by fin_cases k <;> decide)
        have h_b1_in : ∃ k1 : Fin 5, nw k1 = b 1 := by
          rcases hnb1 with h1 | h1 <;> rcases hnb2 with h2 | h2
          · exact (hd (h1.trans h2.symm)).elim
          · exact ⟨k + 4, h1⟩
          · exact ⟨k + 1, h2⟩
          · exact (hd (h1.trans h2.symm)).elim
        -- Now `{u, b 0, b 1, b 2, b 3, b 4}` (6 vertices!) all lie in `image nw` (size ≤ 5)!
        obtain ⟨k1, hk1⟩ := h_b1_in
        obtain ⟨ku, hku⟩ := (hnw_iff u).mp (G_p.toPlaneTri.adj_symm huw_adj')
        obtain ⟨k2, hk2⟩ := (hnw_iff (b 2)).mp hwb2
        obtain ⟨k3, hk3⟩ := (hnw_iff (b 3)).mp hwb3
        obtain ⟨k4, hk4⟩ := (hnw_iff (b 4)).mp hwb4
        have hsub : ({u, b 0, b 1, b 2, b 3, b 4} : Finset V) ⊆ Finset.univ.image nw := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨ku, Finset.mem_univ _, hku⟩
          · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
          · exact Finset.mem_image.mpr ⟨k1, Finset.mem_univ _, hk1⟩
          · exact Finset.mem_image.mpr ⟨k2, Finset.mem_univ _, hk2⟩
          · exact Finset.mem_image.mpr ⟨k3, Finset.mem_univ _, hk3⟩
          · exact Finset.mem_image.mpr ⟨k4, Finset.mem_univ _, hk4⟩
        have hc := Finset.card_le_card hsub
        have h6 : ({u, b 0, b 1, b 2, b 3, b 4} : Finset V).card = 6 := by
          have hu_nb : ∀ i : Fin 5, u ≠ b i := fun i h => hu_notC (h ▸ hb_C i)
          simp [hu_nb, hb_inj.ne (by decide : (0 : Fin 5) ≠ 1), hb_inj.ne (by decide : (0 : Fin 5) ≠ 2),
                hb_inj.ne (by decide : (0 : Fin 5) ≠ 3), hb_inj.ne (by decide : (0 : Fin 5) ≠ 4),
                hb_inj.ne (by decide : (1 : Fin 5) ≠ 2), hb_inj.ne (by decide : (1 : Fin 5) ≠ 3),
                hb_inj.ne (by decide : (1 : Fin 5) ≠ 4), hb_inj.ne (by decide : (2 : Fin 5) ≠ 3),
                hb_inj.ne (by decide : (2 : Fin 5) ≠ 4), hb_inj.ne (by decide : (3 : Fin 5) ≠ 4)]
        have h5 : (Finset.univ.image nw).card ≤ 5 := le_trans Finset.card_image_le (by simp)
        omega
      have hdeg2_b1 : ∀ k : Fin 5, nw k = b 1 → False := fun k hk => by
        have hp := hnw_adj (k + 4); rw [show k + 4 + 1 = k by fin_cases k <;> decide, hk] at hp
        have hn := hnw_adj k; rw [hk] at hn
        have hnb1 : nw (k + 4) = b 0 ∨ nw (k + 4) = b 2 := by
          rcases hnw_mem (k + 4) with h | h | h | h | h | h
          · rw [h] at hp; exact (hno_ub1 hp).elim
          · exact Or.inl h
          · exact ((hnw_inj.ne (by fin_cases k <;> decide)) (h.trans hk.symm)).elim
          · exact Or.inr h
          · rw [h] at hp; exact (hb_no 3 1 (by decide) (by decide) hp).elim
          · rw [h] at hp; exact (hb_no 4 1 (by decide) (by decide) hp).elim
        have hnb2 : nw (k + 1) = b 0 ∨ nw (k + 1) = b 2 := by
          rcases hnw_mem (k + 1) with h | h | h | h | h | h
          · rw [h] at hn; exact (hno_ub1 (G_p.toPlaneTri.adj_symm hn)).elim
          · exact Or.inl h
          · exact ((hnw_inj.ne (by fin_cases k <;> decide)) (h.trans hk.symm)).elim
          · exact Or.inr h
          · rw [h] at hn; exact (hb_no 1 3 (by decide) (by decide) hn).elim
          · rw [h] at hn; exact (hb_no 1 4 (by decide) (by decide) hn).elim
        have hd : nw (k + 4) ≠ nw (k + 1) := hnw_inj.ne (by fin_cases k <;> decide)
        rcases hnb1 with h1 | h1 <;> rcases hnb2 with h2 | h2
        · exact hd (h1.trans h2.symm)
        · exact hdeg2_b0 (k + 4) h1
        · exact hdeg2_b0 (k + 1) h2
        · exact hd (h1.trans h2.symm)
      -- Then ALL 5 vertices of `nw` lie in `{u, b 2, b 3, b 4}` (size 4), contradicting injectivity!
      have hsub : Finset.univ.image nw ⊆ {u, b 2, b 3, b 4} := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        rcases hnw_mem k with h | h | h | h | h | h
        · simp [h]
        · exact (hdeg2_b0 k h).elim
        · exact (hdeg2_b1 k h).elim
        · simp [h]
        · simp [h]
        · simp [h]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hnw_inj] at hc
      have h4 : ({u, b 2, b 3, b 4} : Finset V).card ≤ 4 := by
        exact Finset.card_le_four.trans (by norm_num)
      simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
    -- Therefore `w` is NOT adj to `b 3`, so `w`'s 5 neighbors are EXACTLY `{u, b 4, b 0, b 1, b 2}`!
    have hnw_only : ∀ z : V, G_p.toPlaneTri.adj w z → z = u ∨ z = b 0 ∨ z = b 1 ∨ z = b 2 ∨ z = b 4 := fun z hz => by
      obtain ⟨k, rfl⟩ := (hnw_iff z).mp hz
      rcases hnw_mem k with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact (hno_wb3 (h ▸ hz)).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hnw_all : ∀ x ∈ ({u, b 0, b 1, b 2, b 4} : Finset V), G_p.toPlaneTri.adj w x := fun x hx => by
      have hsub : Finset.univ.image nw ⊆ {u, b 0, b 1, b 2, b 4} := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        rcases hnw_only (nw k) ((hnw_iff (nw k)).mpr ⟨k, rfl⟩) with h | h | h | h | h <;> simp [h]
      have hc : (Finset.univ.image nw).card = 5 := by rw [Finset.card_image_of_injective _ hnw_inj]; simp
      have hle : ({u, b 0, b 1, b 2, b 4} : Finset V).card ≤ 5 := by
        exact Finset.card_le_five.trans (by norm_num)
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hx)
      exact (hnw_iff (nw k)).mpr ⟨k, rfl⟩
    -- Pick a 2-edge critical matching `{e1, e2}` with `e1 ∈ {b 4-b 0, b 0-b 1, b 1-b 2}` and `e2 ∈ {b 2-b 3, b 3-b 4}`!
    have hkill_match : ∀ {i1 i2 j1 j2 : Fin 5},
        (i1 = 4 ∧ i2 = 0 ∨ i1 = 0 ∧ i2 = 1 ∨ i1 = 1 ∧ i2 = 2) →
        (j1 = 2 ∧ j2 = 3 ∨ j1 = 3 ∧ j2 = 4) →
        i1 ≠ j1 → i1 ≠ j2 → i2 ≠ j1 → i2 ≠ j2 →
        G_p.isCriticalEdge (b i1) (b i2) → G_p.isCriticalEdge (b j1) (b j2) → False := by
      intro i1 i2 j1 j2 hi hj h11 h12 h21 h22 hc1 hc2
      obtain ⟨d1, d2, hd1v, hd1h, hd2v, hd2h, hM⟩ :=
        crit_pair_matching G_p hc1 hc2 (hb_inj.ne h11) (hb_inj.ne h12) (hb_inj.ne h21) (hb_inj.ne h22)
      have hsh := totalP_flip_matching_ge_two G G_p hG [d1, d2] hM
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by simp only [List.length_cons, List.length_nil, hP5] at hsh; omega : 0 < (sharedDeg5 G_p.toPlaneTri [d1, d2]).card)
      obtain ⟨hz5, _, _, hza1, hza2, hzb1, hzb2⟩ := shared_deg5_adj G_p hz
      rw [hd1v] at hza1; rw [hd1h] at hza2; rw [hd2v] at hzb1; rw [hd2h] at hzb2
      have hz_ne_u : z ≠ u := fun h => by rw [h] at hz5; omega
      have hz_ne_b : ∀ i : Fin 5, z ≠ b i := fun i h => by rw [h, hb_deg7 i] at hz5; omega
      have hz_ne_w : z ≠ w := fun h => by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno_wb3 (h ▸ hzb2)
        · exact hno_wb3 (h ▸ hzb1)
      have hno_wz : ¬ G_p.toPlaneTri.adj w z := fun h => by
        rcases hnw_only z h with h' | h' | h' | h' | h'
        · exact hz_ne_u h'
        · exact hz_ne_b 0 h'
        · exact hz_ne_b 1 h'
        · exact hz_ne_b 2 h'
        · exact hz_ne_b 4 h'
      have hwi1 : G_p.toPlaneTri.adj w (b i1) := hnw_all _ (by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      have hwi2 : G_p.toPlaneTri.adj w (b i2) := hnw_all _ (by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no_three_common_pos G_p hz_ne_w.symm hno_wz (hb_pos i1) (hb_pos i2) (hb_pos 2)
          (hb_inj.ne (by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
          (hb_inj.ne h21) (hb_inj.ne h11)
          hwi1 hza1 hwi2 hza2 (hnw_all _ (by simp)) hzb1
      · exact no_three_common_pos G_p hz_ne_w.symm hno_wz (hb_pos i1) (hb_pos i2) (hb_pos 4)
          (hb_inj.ne (by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
          (hb_inj.ne h22) (hb_inj.ne h12)
          hwi1 hza1 hwi2 hza2 (hnw_all _ (by simp)) hzb2
    have hbPeq : G_p.posVerts = {b 0, b 1, b 2, b 3, b 4} := by
      rw [← hC_eq_P]; ext v; constructor
      · intro hv
        rw [hC_eq_P, hPeq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · have : a 0 = b (0 - r) := by dsimp [b]; simp
          rw [this]; generalize 0 - r = i; fin_cases i <;> simp
        · have : a 1 = b (1 - r) := by dsimp [b]; simp
          rw [this]; generalize 1 - r = i; fin_cases i <;> simp
        · have : a 2 = b (2 - r) := by dsimp [b]; simp
          rw [this]; generalize 2 - r = i; fin_cases i <;> simp
        · have : a 3 = b (3 - r) := by dsimp [b]; simp
          rw [this]; generalize 3 - r = i; fin_cases i <;> simp
        · have : a 4 = b (4 - r) := by dsimp [b]; simp
          rw [this]; generalize 4 - r = i; fin_cases i <;> simp
      · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact hb_C _
    -- Helper: if `z` (`deg 6`) forms a chordless 4-cycle with 3 consecutive `b`'s `{x0, x1, x2}` adjacent to `w`,
    -- its `deg 4` center `M` shares `{x0, x1, x2}` with `w` (`no_three_common_pos`).
    have hkill_c4_w : ∀ (i0 i1 i2 : Fin 5) {z : V}, G_p.deg z = 6 →
        i0 ≠ i1 → i1 ≠ i2 → i0 ≠ i2 →
        G_p.toPlaneTri.adj w (b i0) → G_p.toPlaneTri.adj w (b i1) → G_p.toPlaneTri.adj w (b i2) →
        G_p.toPlaneTri.adj z (b i0) → G_p.toPlaneTri.adj (b i0) (b i1) →
        G_p.toPlaneTri.adj (b i1) (b i2) → G_p.toPlaneTri.adj (b i2) z →
        ¬ G_p.toPlaneTri.adj z (b i1) → ¬ G_p.toPlaneTri.adj (b i0) (b i2) → False := by
      intro i0 i1 i2 z hz6 h01 h12 h02 hw0 hw1 hw2 hz0 h01a h12a h2z hnoz1 hno02
      have hzb : ∀ i : Fin 5, z ≠ b i := fun i h => by rw [h, hb_deg7 i] at hz6; omega
      have hzw : z ≠ w := fun h => by rw [h] at hz6; omega
      have hC4 : G_p.toPlaneTri.isChordless [z, b i0, b i1, b i2] := by
        refine ⟨by simp, by simp [hzb, hb_inj.ne h01, hb_inj.ne h12, hb_inj.ne h02], ?_, ?_⟩
        · intro ⟨k, hk⟩; have : k < 4 := hk
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
          · exact hz0
          · exact h01a
          · exact h12a
          · simp only [List.length_cons, List.length_nil]; exact h2z
        · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
          have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
          have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
            rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
          all_goals first
            | (rintro ⟨x, x1, x2⟩; exact G_p.no_loop x (x1.trans x2.symm))
            | exact absurd rfl h1' | exact absurd rfl h2'
            | exact hnoz1 | exact fun h => hnoz1 (G_p.toPlaneTri.adj_symm h)
            | exact hno02 | exact fun h => hno02 (G_p.toPlaneTri.adj_symm h)
      obtain ⟨M, _, hM4, hM_adj, hM_only⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
      have hMw : M ≠ w := fun h => by rw [h] at hM4; omega
      have hno_Mw : ¬ G_p.toPlaneTri.adj M w := fun h => by
        have hm := hM_only w h; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
        rcases hm with h' | h' | h' | h'
        · exact hzw h'.symm
        · have := hb_deg7 i0; rw [← h'] at this; omega
        · have := hb_deg7 i1; rw [← h'] at this; omega
        · have := hb_deg7 i2; rw [← h'] at this; omega
      exact no_three_common_pos G_p hMw hno_Mw (hb_pos i0) (hb_pos i1) (hb_pos i2)
        (hb_inj.ne h01) (hb_inj.ne h12) (hb_inj.ne h02)
        (hM_adj _ (by simp)) hw0 (hM_adj _ (by simp)) hw1 (hM_adj _ (by simp)) hw2
    -- Prove `b 2-b 3` and `b 3-b 4` are critical (`X = {z, w} ∪ posVerts`, `∑ defc = 4`, `|Eu| ≤ 1`).
    have hcr_23 : G_p.isCriticalEdge (b 2) (b 3) := by
      by_contra hnc
      obtain ⟨z, hz6, hzb2, hzb3⟩ := get_reg_witness G_p hP4 (hb_pos 2) (hb_pos 3) (hb_adj 2) hnc
      have hzb : ∀ i : Fin 5, z ≠ b i := fun i h => by rw [h, hb_deg7 i] at hz6; omega
      have hz_not : z ∉ insert w G_p.posVerts := by
        simp only [Finset.mem_insert, hbPeq, Finset.mem_singleton, not_or]
        exact ⟨fun h => by rw [h] at hz6; omega, hzb 0, hzb 1, hzb 2, hzb 3, hzb 4⟩
      have hno_wz : ¬ G_p.toPlaneTri.adj w z := fun h => by
        rcases hnw_only z h with h' | h' | h' | h' | h'
        · rw [h'] at hz6; omega
        · exact hzb 0 h'
        · exact hzb 1 h'
        · exact hzb 2 h'
        · exact hzb 4 h'
      let X : Finset V := insert z (insert w G_p.posVerts)
      have hXm : z ∈ X ∧ w ∈ X ∧ b 0 ∈ X ∧ b 1 ∈ X ∧ b 2 ∈ X ∧ b 3 ∈ X ∧ b 4 ∈ X := by simp [X, hbPeq]
      have hw_notP : w ∉ G_p.posVerts := fun h => by
        rw [hbPeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h'|h'|h'|h'|h'
        · have := hb_deg7 0; rw [← h'] at this; omega
        · have := hb_deg7 1; rw [← h'] at this; omega
        · have := hb_deg7 2; rw [← h'] at this; omega
        · have := hb_deg7 3; rw [← h'] at this; omega
        · have := hb_deg7 4; rw [← h'] at this; omega
      have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 4 := by
        dsimp only [X]; rw [Finset.sum_insert hz_not, Finset.sum_insert hw_notP, G_p.sum_defc_posVerts_eq_totalP, hP5]
        unfold PlaneTri.defc; rw [hz6, hw5]; norm_num
      have hbin := G_p.lemma_binary_edges X {s(b 3, b 4)} fun d' hd' => by
        rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
        have hsym : ∀ {p q : V}, G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q p := fun h => G_p.toPlaneTri.adj_symm h
        have hp_adj := @sym2_adj_of_eq D V G_p d'
        have htri := fun {p q r} hp hq hr h1 h2 h3 hs => no_unsupp_tri3_sym2 G_p (X := X) (d' := d') (p := p) (q := q) (r := r) hp hq hr h1 h2 h3 hneL hneR hs
        by_contra hnot
        have hne34 : s(G_p.T.vert d', G_p.T.head d') ≠ s(b 3, b 4) := fun h => hnot (by rw [h]; exact Finset.mem_singleton_self _)
        have hcases :
            s(G_p.T.vert d', G_p.T.head d') = s(z, w) ∨ s(G_p.T.vert d', G_p.T.head d') = s(w, b 3) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 3) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 3) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 4) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 2, b 4) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(z, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z, b 3) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 2, b 3) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(w, b 4) ∨ s(G_p.T.vert d', G_p.T.head d') = s(w, b 0) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 4, b 0) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(w, b 1) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 1) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(w, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 2) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(z, b 4) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z, b 1) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(z, b 0) := by
          have hloop : G_p.T.vert d' ≠ G_p.T.head d' := G_p.no_loop d'
          simp only [X, hbPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
          rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
          all_goals first
            | exact absurd (h1.trans h2.symm) hloop
            | (exfalso; apply hne34; rw [h1, h2]; done) | (exfalso; apply hne34; rw [h1, h2]; exact Sym2.eq_swap)
            | (rw [h1, h2]; simp [Sym2.eq_swap])
        rcases hcases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
        · exact hno_wz (hsym (hp_adj h))
        · exact hno_wb3 (hp_adj h)
        · exact hb_no 0 2 (by decide) (by decide) (hp_adj h)
        · exact hb_no 0 3 (by decide) (by decide) (hp_adj h)
        · exact hb_no 1 3 (by decide) (by decide) (hp_adj h)
        · exact hb_no 1 4 (by decide) (by decide) (hp_adj h)
        · exact hb_no 2 4 (by decide) (by decide) (hp_adj h)
        · exact htri hXm.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2.1 hzb2 (hb_adj 2) hzb3 (Or.inl h)
        · exact htri hXm.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2.1 hzb2 (hb_adj 2) hzb3 (Or.inr (Or.inr h))
        · exact htri hXm.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2.1 hzb2 (hb_adj 2) hzb3 (Or.inr (Or.inl h))
        · exact htri hXm.2.1 hXm.2.2.2.2.2.2 hXm.2.2.1 (hnw_all _ (by simp)) (hb_adj 4) (hnw_all _ (by simp)) (Or.inl h)
        · exact htri hXm.2.1 hXm.2.2.2.2.2.2 hXm.2.2.1 (hnw_all _ (by simp)) (hb_adj 4) (hnw_all _ (by simp)) (Or.inr (Or.inr h))
        · exact htri hXm.2.1 hXm.2.2.2.2.2.2 hXm.2.2.1 (hnw_all _ (by simp)) (hb_adj 4) (hnw_all _ (by simp)) (Or.inr (Or.inl h))
        · exact htri hXm.2.1 hXm.2.2.1 hXm.2.2.2.1 (hnw_all _ (by simp)) (hb_adj 0) (hnw_all _ (by simp)) (Or.inr (Or.inr h))
        · exact htri hXm.2.1 hXm.2.2.1 hXm.2.2.2.1 (hnw_all _ (by simp)) (hb_adj 0) (hnw_all _ (by simp)) (Or.inr (Or.inl h))
        · exact htri hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.1 (hnw_all _ (by simp)) (hb_adj 1) (hnw_all _ (by simp)) (Or.inr (Or.inr h))
        · exact htri hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.1 (hnw_all _ (by simp)) (hb_adj 1) (hnw_all _ (by simp)) (Or.inr (Or.inl h))
        · exact htri hXm.1 hXm.2.2.2.2.2.1 hXm.2.2.2.2.2.2 hzb3 (hb_adj 3) (hp_adj h) (Or.inr (Or.inr h))
        · exact htri hXm.1 hXm.2.2.2.1 hXm.2.2.2.2.1 (hp_adj h) (hb_adj 1) hzb2 (Or.inl h)
        · by_cases hz1 : G_p.toPlaneTri.adj z (b 1)
          · exact htri hXm.1 hXm.2.2.1 hXm.2.2.2.1 (hp_adj h) (hb_adj 0) hz1 (Or.inl h)
          · exact hkill_c4_w 0 1 2 hz6 (by decide) (by decide) (by decide)
              (hnw_all _ (by simp)) (hnw_all _ (by simp)) (hnw_all _ (by simp))
              (hp_adj h) (hb_adj 0) (hb_adj 1) (hsym hzb2) hz1 (hb_no 0 2 (by decide) (by decide))
      rw [hsumX, Finset.card_singleton] at hbin; omega
    have hcr_34 : G_p.isCriticalEdge (b 3) (b 4) := by
      by_contra hnc
      obtain ⟨z, hz6, hzb3, hzb4⟩ := get_reg_witness G_p hP4 (hb_pos 3) (hb_pos 4) (hb_adj 3) hnc
      have hzb : ∀ i : Fin 5, z ≠ b i := fun i h => by rw [h, hb_deg7 i] at hz6; omega
      have hz_not : z ∉ insert w G_p.posVerts := by
        simp only [Finset.mem_insert, hbPeq, Finset.mem_singleton, not_or]
        exact ⟨fun h => by rw [h] at hz6; omega, hzb 0, hzb 1, hzb 2, hzb 3, hzb 4⟩
      have hno_wz : ¬ G_p.toPlaneTri.adj w z := fun h => by
        rcases hnw_only z h with h' | h' | h' | h' | h'
        · rw [h'] at hz6; omega
        · exact hzb 0 h'
        · exact hzb 1 h'
        · exact hzb 2 h'
        · exact hzb 4 h'
      let X : Finset V := insert z (insert w G_p.posVerts)
      have hXm : z ∈ X ∧ w ∈ X ∧ b 0 ∈ X ∧ b 1 ∈ X ∧ b 2 ∈ X ∧ b 3 ∈ X ∧ b 4 ∈ X := by simp [X, hbPeq]
      have hw_notP : w ∉ G_p.posVerts := fun h => by
        rw [hbPeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h'|h'|h'|h'|h'
        · have := hb_deg7 0; rw [← h'] at this; omega
        · have := hb_deg7 1; rw [← h'] at this; omega
        · have := hb_deg7 2; rw [← h'] at this; omega
        · have := hb_deg7 3; rw [← h'] at this; omega
        · have := hb_deg7 4; rw [← h'] at this; omega
      have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 4 := by
        dsimp only [X]; rw [Finset.sum_insert hz_not, Finset.sum_insert hw_notP, G_p.sum_defc_posVerts_eq_totalP, hP5]
        unfold PlaneTri.defc; rw [hz6, hw5]; norm_num
      have hbin := G_p.lemma_binary_edges X {s(b 2, b 3)} fun d' hd' => by
        rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
        have hsym : ∀ {p q : V}, G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q p := fun h => G_p.toPlaneTri.adj_symm h
        have hp_adj := @sym2_adj_of_eq D V G_p d'
        have htri := fun {p q r} hp hq hr h1 h2 h3 hs => no_unsupp_tri3_sym2 G_p (X := X) (d' := d') (p := p) (q := q) (r := r) hp hq hr h1 h2 h3 hneL hneR hs
        by_contra hnot
        have hne23 : s(G_p.T.vert d', G_p.T.head d') ≠ s(b 2, b 3) := fun h => hnot (by rw [h]; exact Finset.mem_singleton_self _)
        have hcases :
            s(G_p.T.vert d', G_p.T.head d') = s(z, w) ∨ s(G_p.T.vert d', G_p.T.head d') = s(w, b 3) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 3) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 3) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 4) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 2, b 4) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(z, b 3) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z, b 4) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 3, b 4) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(w, b 4) ∨ s(G_p.T.vert d', G_p.T.head d') = s(w, b 0) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(b 4, b 0) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(w, b 1) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 1) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(w, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 2) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(z, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z, b 0) ∨
            s(G_p.T.vert d', G_p.T.head d') = s(z, b 1) := by
          have hloop : G_p.T.vert d' ≠ G_p.T.head d' := G_p.no_loop d'
          simp only [X, hbPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
          rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
          all_goals first
            | exact absurd (h1.trans h2.symm) hloop
            | (exfalso; apply hne23; rw [h1, h2]; done) | (exfalso; apply hne23; rw [h1, h2]; exact Sym2.eq_swap)
            | (rw [h1, h2]; simp [Sym2.eq_swap])
        rcases hcases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
        · exact hno_wz (hsym (hp_adj h))
        · exact hno_wb3 (hp_adj h)
        · exact hb_no 0 2 (by decide) (by decide) (hp_adj h)
        · exact hb_no 0 3 (by decide) (by decide) (hp_adj h)
        · exact hb_no 1 3 (by decide) (by decide) (hp_adj h)
        · exact hb_no 1 4 (by decide) (by decide) (hp_adj h)
        · exact hb_no 2 4 (by decide) (by decide) (hp_adj h)
        · exact htri hXm.1 hXm.2.2.2.2.2.1 hXm.2.2.2.2.2.2 hzb3 (hb_adj 3) hzb4 (Or.inl h)
        · exact htri hXm.1 hXm.2.2.2.2.2.1 hXm.2.2.2.2.2.2 hzb3 (hb_adj 3) hzb4 (Or.inr (Or.inr h))
        · exact htri hXm.1 hXm.2.2.2.2.2.1 hXm.2.2.2.2.2.2 hzb3 (hb_adj 3) hzb4 (Or.inr (Or.inl h))
        · exact htri hXm.2.1 hXm.2.2.2.2.2.2 hXm.2.2.1 (hnw_all _ (by simp)) (hb_adj 4) (hnw_all _ (by simp)) (Or.inl h)
        · exact htri hXm.2.1 hXm.2.2.2.2.2.2 hXm.2.2.1 (hnw_all _ (by simp)) (hb_adj 4) (hnw_all _ (by simp)) (Or.inr (Or.inr h))
        · exact htri hXm.2.1 hXm.2.2.2.2.2.2 hXm.2.2.1 (hnw_all _ (by simp)) (hb_adj 4) (hnw_all _ (by simp)) (Or.inr (Or.inl h))
        · exact htri hXm.2.1 hXm.2.2.1 hXm.2.2.2.1 (hnw_all _ (by simp)) (hb_adj 0) (hnw_all _ (by simp)) (Or.inr (Or.inr h))
        · exact htri hXm.2.1 hXm.2.2.1 hXm.2.2.2.1 (hnw_all _ (by simp)) (hb_adj 0) (hnw_all _ (by simp)) (Or.inr (Or.inl h))
        · exact htri hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.1 (hnw_all _ (by simp)) (hb_adj 1) (hnw_all _ (by simp)) (Or.inr (Or.inr h))
        · exact htri hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.1 (hnw_all _ (by simp)) (hb_adj 1) (hnw_all _ (by simp)) (Or.inr (Or.inl h))
        · exact htri hXm.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2.1 (hp_adj h) (hb_adj 2) hzb3 (Or.inl h)
        · exact htri hXm.1 hXm.2.2.2.2.2.2 hXm.2.2.1 hzb4 (hb_adj 4) (hp_adj h) (Or.inr (Or.inr h))
        · by_cases hz0 : G_p.toPlaneTri.adj z (b 0)
          · exact htri hXm.1 hXm.2.2.1 hXm.2.2.2.1 hz0 (hb_adj 0) (hp_adj h) (Or.inr (Or.inr h))
          · exact hkill_c4_w 1 0 4 hz6 (by decide) (by decide) (by decide)
              (hnw_all _ (by simp)) (hnw_all _ (by simp)) (hnw_all _ (by simp))
              (hp_adj h) (hsym (hb_adj 0)) (hsym (hb_adj 4)) (hsym hzb4) hz0 (hb_no 1 4 (by decide) (by decide))
      rw [hsumX, Finset.card_singleton] at hbin; omega
    -- Prove `b 4-b 0` or `b 1-b 2` is critical (`X = {z4, z1} ∪ posVerts`, `∑ defc = 5`, `|Eu| ≤ 3`).
    have hb40_or_b12 : G_p.isCriticalEdge (b 4) (b 0) ∨ G_p.isCriticalEdge (b 1) (b 2) := by
      by_contra hnone; push Not at hnone
      obtain ⟨z4, hz4_6, hz4b4, hz4b0⟩ := get_reg_witness G_p hP4 (hb_pos 4) (hb_pos 0) (hb_adj 4) hnone.1
      obtain ⟨z1, hz1_6, hz1b1, hz1b2⟩ := get_reg_witness G_p hP4 (hb_pos 1) (hb_pos 2) (hb_adj 1) hnone.2
      have hz4b : ∀ i : Fin 5, z4 ≠ b i := fun i h => by rw [h, hb_deg7 i] at hz4_6; omega
      have hz1b : ∀ i : Fin 5, z1 ≠ b i := fun i h => by rw [h, hb_deg7 i] at hz1_6; omega
      have hz4_not : z4 ∉ G_p.posVerts := fun h => by
        rw [hbPeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h'|h'|h'|h'|h'
        · exact hz4b 0 h'
        · exact hz4b 1 h'
        · exact hz4b 2 h'
        · exact hz4b 3 h'
        · exact hz4b 4 h'
      have hz1_not : z1 ∉ G_p.posVerts := fun h => by
        rw [hbPeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h'|h'|h'|h'|h'
        · exact hz1b 0 h'
        · exact hz1b 1 h'
        · exact hz1b 2 h'
        · exact hz1b 3 h'
        · exact hz1b 4 h'
      have hsym : ∀ {p q : V}, G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q p := fun h => G_p.toPlaneTri.adj_symm h
      by_cases hz_eq : z4 = z1
      · subst hz_eq
        let X : Finset V := insert z4 G_p.posVerts
        have hXm : z4 ∈ X ∧ b 0 ∈ X ∧ b 1 ∈ X ∧ b 2 ∈ X ∧ b 3 ∈ X ∧ b 4 ∈ X := by simp [X, hbPeq]
        have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 5 := by
          dsimp only [X]; rw [Finset.sum_insert hz4_not, G_p.sum_defc_posVerts_eq_totalP, hP5]
          unfold PlaneTri.defc; rw [hz4_6]; norm_num
        have hbin := G_p.lemma_binary_edges X {s(b 0, b 1), s(b 2, b 3), s(b 3, b 4)} fun d' hd' => by
          rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
          have hp_adj := @sym2_adj_of_eq D V G_p d'
          have htri := fun {p q r} hp hq hr h1 h2 h3 hs => no_unsupp_tri3_sym2 G_p (X := X) (d' := d') (p := p) (q := q) (r := r) hp hq hr h1 h2 h3 hneL hneR hs
          by_contra hnot
          have hne01 : s(G_p.T.vert d', G_p.T.head d') ≠ s(b 0, b 1) := fun h => hnot (by rw [h]; simp)
          have hne23 : s(G_p.T.vert d', G_p.T.head d') ≠ s(b 2, b 3) := fun h => hnot (by rw [h]; simp)
          have hne34 : s(G_p.T.vert d', G_p.T.head d') ≠ s(b 3, b 4) := fun h => hnot (by rw [h]; simp)
          have hcases :
              s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 3) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 3) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 4) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(b 2, b 4) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z4, b 4) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z4, b 0) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(b 4, b 0) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z4, b 1) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z4, b 2) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 2) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z4, b 3) := by
            have hloop : G_p.T.vert d' ≠ G_p.T.head d' := G_p.no_loop d'
            simp only [X, hbPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
            rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2
            all_goals first
              | exact absurd (h1.trans h2.symm) hloop
              | (exfalso; apply hne01; rw [h1, h2]; done) | (exfalso; apply hne01; rw [h1, h2]; exact Sym2.eq_swap)
              | (exfalso; apply hne23; rw [h1, h2]; done) | (exfalso; apply hne23; rw [h1, h2]; exact Sym2.eq_swap)
              | (exfalso; apply hne34; rw [h1, h2]; done) | (exfalso; apply hne34; rw [h1, h2]; exact Sym2.eq_swap)
              | (rw [h1, h2]; simp [Sym2.eq_swap])
          rcases hcases with h|h|h|h|h|h|h|h|h|h|h|h
          · exact hb_no 0 2 (by decide) (by decide) (hp_adj h)
          · exact hb_no 0 3 (by decide) (by decide) (hp_adj h)
          · exact hb_no 1 3 (by decide) (by decide) (hp_adj h)
          · exact hb_no 1 4 (by decide) (by decide) (hp_adj h)
          · exact hb_no 2 4 (by decide) (by decide) (hp_adj h)
          · exact htri hXm.1 hXm.2.2.2.2.2 hXm.2.1 hz4b4 (hb_adj 4) hz4b0 (Or.inl h)
          · exact htri hXm.1 hXm.2.2.2.2.2 hXm.2.1 hz4b4 (hb_adj 4) hz4b0 (Or.inr (Or.inr h))
          · exact htri hXm.1 hXm.2.2.2.2.2 hXm.2.1 hz4b4 (hb_adj 4) hz4b0 (Or.inr (Or.inl h))
          · exact htri hXm.1 hXm.2.2.1 hXm.2.2.2.1 hz1b1 (hb_adj 1) hz1b2 (Or.inl h)
          · exact htri hXm.1 hXm.2.2.1 hXm.2.2.2.1 hz1b1 (hb_adj 1) hz1b2 (Or.inr (Or.inr h))
          · exact htri hXm.1 hXm.2.2.1 hXm.2.2.2.1 hz1b1 (hb_adj 1) hz1b2 (Or.inr (Or.inl h))
          · exact htri hXm.1 hXm.2.2.2.1 hXm.2.2.2.2.1 hz1b2 (hb_adj 2) (hp_adj h) (Or.inr (Or.inr h))
        have h3 : ({s(b 0, b 1), s(b 2, b 3), s(b 3, b 4)} : Finset (Sym2 V)).card ≤ 3 := Finset.card_le_three
        omega
      · let X : Finset V := insert z4 (insert z1 G_p.posVerts)
        have hXm : z4 ∈ X ∧ z1 ∈ X ∧ b 0 ∈ X ∧ b 1 ∈ X ∧ b 2 ∈ X ∧ b 3 ∈ X ∧ b 4 ∈ X := by simp [X, hbPeq]
        have hz4_not' : z4 ∉ insert z1 G_p.posVerts := by simp only [Finset.mem_insert, not_or]; exact ⟨hz_eq, hz4_not⟩
        have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 5 := by
          dsimp only [X]; rw [Finset.sum_insert hz4_not', Finset.sum_insert hz1_not, G_p.sum_defc_posVerts_eq_totalP, hP5]
          unfold PlaneTri.defc; rw [hz4_6, hz1_6]; norm_num
        have hbin := G_p.lemma_binary_edges X {s(b 0, b 1), s(b 2, b 3), s(b 3, b 4)} fun d' hd' => by
          rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
          have hp_adj := @sym2_adj_of_eq D V G_p d'
          have htri := fun {p q r} hp hq hr h1 h2 h3 hs => no_unsupp_tri3_sym2 G_p (X := X) (d' := d') (p := p) (q := q) (r := r) hp hq hr h1 h2 h3 hneL hneR hs
          by_contra hnot
          have hne01 : s(G_p.T.vert d', G_p.T.head d') ≠ s(b 0, b 1) := fun h => hnot (by rw [h]; simp)
          have hne23 : s(G_p.T.vert d', G_p.T.head d') ≠ s(b 2, b 3) := fun h => hnot (by rw [h]; simp)
          have hne34 : s(G_p.T.vert d', G_p.T.head d') ≠ s(b 3, b 4) := fun h => hnot (by rw [h]; simp)
          have hcases :
              s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 0, b 3) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 3) ∨ s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 4) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(b 2, b 4) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z4, b 4) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z4, b 0) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(b 4, b 0) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z1, b 1) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z1, b 2) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(b 1, b 2) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z4, b 1) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z4, b 3) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z1, b 0) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z1, b 3) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z4, b 2) ∨ s(G_p.T.vert d', G_p.T.head d') = s(z1, b 4) ∨
              s(G_p.T.vert d', G_p.T.head d') = s(z4, z1) := by
            have hloop : G_p.T.vert d' ≠ G_p.T.head d' := G_p.no_loop d'
            simp only [X, hbPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
            rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals first
              | exact absurd (h1.trans h2.symm) hloop
              | (exfalso; apply hne01; rw [h1, h2]; done) | (exfalso; apply hne01; rw [h1, h2]; exact Sym2.eq_swap)
              | (exfalso; apply hne23; rw [h1, h2]; done) | (exfalso; apply hne23; rw [h1, h2]; exact Sym2.eq_swap)
              | (exfalso; apply hne34; rw [h1, h2]; done) | (exfalso; apply hne34; rw [h1, h2]; exact Sym2.eq_swap)
              | (rw [h1, h2]; simp [Sym2.eq_swap])
          rcases hcases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
          · exact hb_no 0 2 (by decide) (by decide) (hp_adj h)
          · exact hb_no 0 3 (by decide) (by decide) (hp_adj h)
          · exact hb_no 1 3 (by decide) (by decide) (hp_adj h)
          · exact hb_no 1 4 (by decide) (by decide) (hp_adj h)
          · exact hb_no 2 4 (by decide) (by decide) (hp_adj h)
          · exact htri hXm.1 hXm.2.2.2.2.2.2 hXm.2.2.1 hz4b4 (hb_adj 4) hz4b0 (Or.inl h)
          · exact htri hXm.1 hXm.2.2.2.2.2.2 hXm.2.2.1 hz4b4 (hb_adj 4) hz4b0 (Or.inr (Or.inr h))
          · exact htri hXm.1 hXm.2.2.2.2.2.2 hXm.2.2.1 hz4b4 (hb_adj 4) hz4b0 (Or.inr (Or.inl h))
          · exact htri hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.1 hz1b1 (hb_adj 1) hz1b2 (Or.inl h)
          · exact htri hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.1 hz1b1 (hb_adj 1) hz1b2 (Or.inr (Or.inr h))
          · exact htri hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.1 hz1b1 (hb_adj 1) hz1b2 (Or.inr (Or.inl h))
          · exact htri hXm.1 hXm.2.2.1 hXm.2.2.2.1 hz4b0 (hb_adj 0) (hp_adj h) (Or.inr (Or.inr h))
          · exact htri hXm.1 hXm.2.2.2.2.2.2 hXm.2.2.2.2.2.1 hz4b4 (hsym (hb_adj 3)) (hp_adj h) (Or.inr (Or.inr h))
          · exact htri hXm.2.1 hXm.2.2.1 hXm.2.2.2.1 (hp_adj h) (hb_adj 0) hz1b1 (Or.inl h)
          · exact htri hXm.2.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2.1 hz1b2 (hb_adj 2) (hp_adj h) (Or.inr (Or.inr h))
          · by_cases hz41 : G_p.toPlaneTri.adj z4 (b 1)
            · exact htri hXm.1 hXm.2.2.2.1 hXm.2.2.2.2.1 hz41 (hb_adj 1) (hp_adj h) (Or.inr (Or.inr h))
            · exact hkill_c4_w 0 1 2 hz4_6 (by decide) (by decide) (by decide)
                (hnw_all _ (by simp)) (hnw_all _ (by simp)) (hnw_all _ (by simp))
                hz4b0 (hb_adj 0) (hb_adj 1) (hsym (hp_adj h)) hz41 (hb_no 0 2 (by decide) (by decide))
          · by_cases hz10 : G_p.toPlaneTri.adj z1 (b 0)
            · exact htri hXm.2.1 hXm.2.2.2.2.2.2 hXm.2.2.1 (hp_adj h) (hb_adj 4) hz10 (Or.inl h)
            · exact hkill_c4_w 1 0 4 hz1_6 (by decide) (by decide) (by decide)
                (hnw_all _ (by simp)) (hnw_all _ (by simp)) (hnw_all _ (by simp))
                hz1b1 (hsym (hb_adj 0)) (hsym (hb_adj 4)) (hsym (hp_adj h)) hz10 (hb_no 1 4 (by decide) (by decide))
          · by_cases hz41 : G_p.toPlaneTri.adj z4 (b 1)
            · exact htri hXm.1 hXm.2.1 hXm.2.2.2.1 (hp_adj h) hz1b1 hz41 (Or.inl h)
            · by_cases hz10 : G_p.toPlaneTri.adj z1 (b 0)
              · exact htri hXm.1 hXm.2.1 hXm.2.2.1 (hp_adj h) hz10 hz4b0 (Or.inl h)
              · have hC4 : G_p.toPlaneTri.isChordless [z4, b 0, b 1, z1] := by
                  refine ⟨by simp, by simp [hz4b, fun i => (hz1b i).symm, hz_eq, hb_inj.ne (by decide : (0 : Fin 5) ≠ 1)], ?_, ?_⟩
                  · intro ⟨k, hk⟩; have : k < 4 := hk
                    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
                    · exact hz4b0
                    · exact hb_adj 0
                    · exact hsym hz1b1
                    · simp only [List.length_cons, List.length_nil]; exact hsym (hp_adj h)
                  · intro ⟨k, hk⟩ ⟨l, hl⟩ h1' h2'
                    have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
                    have ha' : (k + 1) % 4 ≠ l := h1'; have hb' : (l + 1) % 4 ≠ k := h2'
                    have hloop' : ∀ x : V, ¬ G_p.toPlaneTri.adj x x := fun x ⟨d'', d1, d2⟩ => G_p.no_loop d'' (d1.trans d2.symm)
                    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
                      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
                    · exact hloop' _
                    · exact absurd rfl ha'
                    · exact hz41
                    · exact absurd rfl hb'
                    · exact absurd rfl hb'
                    · exact hloop' _
                    · exact absurd rfl ha'
                    · exact fun hh => hz10 (hsym hh)
                    · exact fun hh => hz41 (hsym hh)
                    · exact absurd rfl hb'
                    · exact hloop' _
                    · exact absurd rfl ha'
                    · exact absurd rfl ha'
                    · exact hz10
                    · exact absurd rfl hb'
                    · exact hloop' _
                obtain ⟨M, _, hM4, _, hM_only⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
                exact G_p.deg4_disj_two_pos_impossible (hb_pos 2) (hb_pos 4) (hb_inj.ne (by decide)) (hb_no 2 4 (by decide) (by decide)) hM4
                  (fun hh => by have := hM_only _ hh; simp [fun i => (hz4b i).symm, fun i => (hz1b i).symm, hb_inj.ne (by decide : (2 : Fin 5) ≠ 0), hb_inj.ne (by decide : (2 : Fin 5) ≠ 1)] at this)
                  (fun hh => by have := hM_only _ hh; simp [fun i => (hz4b i).symm, fun i => (hz1b i).symm, hb_inj.ne (by decide : (4 : Fin 5) ≠ 0), hb_inj.ne (by decide : (4 : Fin 5) ≠ 1)] at this)
        have h3 : ({s(b 0, b 1), s(b 2, b 3), s(b 3, b 4)} : Finset (Sym2 V)).card ≤ 3 := Finset.card_le_three
        omega
    rcases hb40_or_b12 with h40 | h12
    · exact hkill_match (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) h40 hcr_23
    · exact hkill_match (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) h12 hcr_34

/-- Case 2: `G_+ = K_{2,3} - e` (`C_4 = [a, b, c, d]` + pendant `a-e`, all `deg 7`). -/
private lemma no_P5_K23_minus_e (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP5 : G_p.toPlaneTri.totalP = 5)
    {a b c d e : V} (hnod : ([a, b, c, d, e] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7 ∧ G_p.deg e = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c)
    (hcd : G_p.toPlaneTri.adj c d) (hda : G_p.toPlaneTri.adj d a)
    (hae : G_p.toPlaneTri.adj a e)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_bd : ¬ G_p.toPlaneTri.adj b d)
    (hno_be : ¬ G_p.toPlaneTri.adj b e) (hno_ce : ¬ G_p.toPlaneTri.adj c e) (hno_de : ¬ G_p.toPlaneTri.adj d e) :
    False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ab : a ≠ b := by tauto
  have h_ac : a ≠ c := by tauto
  have h_ad : a ≠ d := by tauto
  have h_ae : a ≠ e := by tauto
  have h_bc : b ≠ c := by tauto
  have h_bd : b ≠ d := by tauto
  have h_be : b ≠ e := by tauto
  have h_cd : c ≠ d := by tauto
  have h_ce : c ≠ e := by tauto
  have h_de : d ≠ e := by tauto
  have hpa : 6 < G_p.deg a := by omega
  have hpb : 6 < G_p.deg b := by omega
  have hpc : 6 < G_p.deg c := by omega
  have hpd : 6 < G_p.deg d := by omega
  have hpe : 6 < G_p.deg e := by omega
  have hiso : G_p.isCriticalEdge b c ∨ G_p.isCriticalEdge c d :=
    G_p.rule_isolated hP4 hpb hpc hpd hpe h_bc h_bd h_be h_cd h_ce h_de hbc hcd hno_bd hno_be hno_ce hno_de
  have hst := G_p.rule_star hP4 hpa (L := {b, d, e})
    (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl; exact hab; exact G_p.toPlaneTri.adj_symm hda; exact hae)
    (by rw [Finset.sum_insert (by simp [h_bd, h_be]), Finset.sum_pair h_de]; unfold PlaneTri.defc; omega)
  -- Helper: if `{a-e, b-c}` or `{a-e, c-d}` are both critical, `sharedDeg5` gives `z` sharing 3 common neighbors with `M`!
  have hkill_ae : ∀ {u v w : V}, (u = b ∧ v = c ∧ w = d ∨ u = c ∧ v = d ∧ w = b) →
      G_p.isCriticalEdge a e → G_p.isCriticalEdge u v → False := by
    intro u v w huvw hcae hcuv
    have hC4 : G_p.toPlaneTri.isChordless [a, b, c, d] := by
      refine ⟨by simp, by simp; tauto, ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact hab
        · exact hbc
        · exact hcd
        · simp only [List.length_cons, List.length_nil]; exact hda
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨x, x1, x2⟩; exact G_p.no_loop x (x1.trans x2.symm))
          | exact absurd rfl h1' | exact absurd rfl h2'
          | exact hno_ac | exact fun h => hno_ac (G_p.toPlaneTri.adj_symm h)
          | exact hno_bd | exact fun h => hno_bd (G_p.toPlaneTri.adj_symm h)
    obtain ⟨M, _, hM4, hM_adj, hM_only⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
    have hau : a ≠ u := by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
    have hav : a ≠ v := by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
    have heu : e ≠ u := by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> [exact h_be.symm; exact h_ce.symm]
    have hev : e ≠ v := by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> [exact h_ce.symm; exact h_de.symm]
    obtain ⟨d1, d2, hd1v, hd1h, hd2v, hd2h, hM⟩ := crit_pair_matching G_p hcae hcuv hau hav heu hev
    have hsh := totalP_flip_matching_ge_two G G_p hG [d1, d2] hM
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by simp only [List.length_cons, List.length_nil, hP5] at hsh; omega : 0 < (sharedDeg5 G_p.toPlaneTri [d1, d2]).card)
    obtain ⟨hz5, _, _, hza, hze, hzu, hzv⟩ := shared_deg5_adj G_p hz
    rw [hd1v] at hza; rw [hd1h] at hze; rw [hd2v] at hzu; rw [hd2h] at hzv
    have hzM : z ≠ M := fun h => by rw [h] at hz5; omega
    have hno_Mz : ¬ G_p.toPlaneTri.adj M z := fun h => by
      have hm := hM_only z h; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> omega
    have hpu : 6 < G_p.deg u := by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
    have hpv : 6 < G_p.deg v := by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
    have huv : u ≠ v := by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
    exact no_three_common_pos G_p hzM.symm hno_Mz hpa hpu hpv hau huv hav
      (hM_adj a (by simp)) hza
      (hM_adj u (by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp)) hzu
      (hM_adj v (by rcases huvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp)) hzv
  rcases hiso with hbc_c | hcd_c
  · by_cases had_c : G_p.isCriticalEdge a d
    · exact c4_matching_no_shared_deg5 G G_p hG hP5 hpb hpc hpd hpa h_bc h_bd h_ab.symm h_cd h_ac.symm h_ad.symm
        hbc hcd hda hab hbc_c (G_p.isCriticalEdge_symm had_c)
    · have hae_c : G_p.isCriticalEdge a e := by
        by_contra hnc
        have hsub : ({b, d, e} : Finset V).filter (fun x => G_p.isCriticalEdge a x) ⊆ {b} := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hx', hcx⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl; rfl; exact absurd hcx had_c; exact absurd hcx hnc
        have hle1 : (({b, d, e} : Finset V).filter (fun x => G_p.isCriticalEdge a x)).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by rw [Finset.card_singleton])
        have hst' : 2 ≤ (({b, d, e} : Finset V).filter (fun x => G_p.isCriticalEdge a x)).card := hst
        omega
      exact hkill_ae (Or.inl ⟨rfl, rfl, rfl⟩) hae_c hbc_c
  · by_cases hab_c : G_p.isCriticalEdge a b
    · exact c4_matching_no_shared_deg5 G G_p hG hP5 hpa hpb hpc hpd h_ab h_ac h_ad h_bc h_bd h_cd
        hab hbc hcd hda hab_c hcd_c
    · have hae_c : G_p.isCriticalEdge a e := by
        by_contra hnc
        have hsub : ({b, d, e} : Finset V).filter (fun x => G_p.isCriticalEdge a x) ⊆ {d} := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hx', hcx⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl; exact absurd hcx hab_c; rfl; exact absurd hcx hnc
        have hle1 : (({b, d, e} : Finset V).filter (fun x => G_p.isCriticalEdge a x)).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by rw [Finset.card_singleton])
        have hst' : 2 ≤ (({b, d, e} : Finset V).filter (fun x => G_p.isCriticalEdge a x)).card := hst
        omega
      exact hkill_ae (Or.inr ⟨rfl, rfl, rfl⟩) hae_c hcd_c

/-- Case 3: `G_+ = C_4 + K_1` (`C_4 = [a, b, c, d]` + isolated `e`, all `deg 7`). -/
private lemma no_P5_C4_K1 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP5 : G_p.toPlaneTri.totalP = 5)
    {a b c d e : V} (hnod : ([a, b, c, d, e] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7 ∧ G_p.deg e = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c)
    (hcd : G_p.toPlaneTri.adj c d) (hda : G_p.toPlaneTri.adj d a)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_bd : ¬ G_p.toPlaneTri.adj b d)
    (hno_ae : ¬ G_p.toPlaneTri.adj a e) (hno_be : ¬ G_p.toPlaneTri.adj b e)
    (hno_ce : ¬ G_p.toPlaneTri.adj c e) (hno_de : ¬ G_p.toPlaneTri.adj d e) :
    False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have hpa : 6 < G_p.deg a := by omega
  have hpb : 6 < G_p.deg b := by omega
  have hpc : 6 < G_p.deg c := by omega
  have hpd : 6 < G_p.deg d := by omega
  have hpe : 6 < G_p.deg e := by omega
  have h_ab : a ≠ b := by tauto
  have h_ac : a ≠ c := by tauto
  have h_ad : a ≠ d := by tauto
  have h_ae : a ≠ e := by tauto
  have h_bc : b ≠ c := by tauto
  have h_bd : b ≠ d := by tauto
  have h_be : b ≠ e := by tauto
  have h_cd : c ≠ d := by tauto
  have h_ce : c ≠ e := by tauto
  have h_de : d ≠ e := by tauto
  have h1 : G_p.isCriticalEdge a b ∨ G_p.isCriticalEdge b c :=
    G_p.rule_isolated hP4 hpa hpb hpc hpe h_ab h_ac h_ae h_bc h_be h_ce hab hbc hno_ac hno_ae hno_be hno_ce
  have h2 : G_p.isCriticalEdge c d ∨ G_p.isCriticalEdge d a :=
    G_p.rule_isolated hP4 hpc hpd hpa hpe h_cd h_ac.symm h_ce h_ad.symm h_de h_ae hcd hda (fun h => hno_ac (G_p.toPlaneTri.adj_symm h)) hno_ce hno_de hno_ae
  have h3 : G_p.isCriticalEdge b c ∨ G_p.isCriticalEdge c d :=
    G_p.rule_isolated hP4 hpb hpc hpd hpe h_bc h_bd h_be h_cd h_ce h_de hbc hcd hno_bd hno_be hno_ce hno_de
  have h4 : G_p.isCriticalEdge d a ∨ G_p.isCriticalEdge a b :=
    G_p.rule_isolated hP4 hpd hpa hpb hpe h_ad.symm h_bd.symm h_de h_ab h_ae h_be hda hab (fun h => hno_bd (G_p.toPlaneTri.adj_symm h)) hno_de hno_ae hno_be
  by_cases h_ab_c : G_p.isCriticalEdge a b
  · by_cases h_cd_c : G_p.isCriticalEdge c d
    · exact c4_matching_no_shared_deg5 G G_p hG hP5 hpa hpb hpc hpd h_ab h_ac h_ad h_bc h_bd h_cd hab hbc hcd hda h_ab_c h_cd_c
    · exact c4_matching_no_shared_deg5 G G_p hG hP5 hpb hpc hpd hpa h_bc h_bd h_ab.symm h_cd h_ac.symm h_ad.symm hbc hcd hda hab (h3.resolve_right h_cd_c) (h2.resolve_left h_cd_c)
  · exact c4_matching_no_shared_deg5 G G_p hG hP5 hpb hpc hpd hpa h_bc h_bd h_ab.symm h_cd h_ac.symm h_ad.symm hbc hcd hda hab (h1.resolve_left h_ab_c) (h4.resolve_right h_ab_c)

set_option maxHeartbeats 4000000 in
/-- Case 4: `G_+ = T_{1,2}` (`c ~ a, b, d` + `d-e`, all `deg 7`). -/
private lemma no_P5_T12 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP5 : G_p.toPlaneTri.totalP = 5)
    {c a b d e : V} (hnod : ([c, a, b, d, e] : List V).Nodup)
    (hdeg7 : G_p.deg c = 7 ∧ G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg d = 7 ∧ G_p.deg e = 7)
    (hPeq : G_p.posVerts = {c, a, b, d, e})
    (hca : G_p.toPlaneTri.adj c a) (hcb : G_p.toPlaneTri.adj c b)
    (hcd : G_p.toPlaneTri.adj c d) (hde : G_p.toPlaneTri.adj d e)
    (hno_ab : ¬ G_p.toPlaneTri.adj a b) (hno_ad : ¬ G_p.toPlaneTri.adj a d)
    (hno_bd : ¬ G_p.toPlaneTri.adj b d) (hno_ce : ¬ G_p.toPlaneTri.adj c e)
    (hno_ae : ¬ G_p.toPlaneTri.adj a e) (hno_be : ¬ G_p.toPlaneTri.adj b e) :
    False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have hpc : 6 < G_p.deg c := by omega
  have hpa : 6 < G_p.deg a := by omega
  have hpb : 6 < G_p.deg b := by omega
  have hpd : 6 < G_p.deg d := by omega
  have hpe : 6 < G_p.deg e := by omega
  have hE_le4 : (inducedEdges G_p.toPlaneTri G_p.posVerts).card ≤ 4 := by
    let E4 : Finset (Sym2 V) := {s(c, a), s(c, b), s(c, d), s(d, e)}
    have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ E4 := fun e' he' => by
      rcases (mem_inducedEdges_iff _ _).mp he' with ⟨x, hx, y, hy, hxy, ha, rfl⟩
      rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      all_goals try exact (hno_ab ha).elim
      all_goals try exact (hno_ab (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_ad ha).elim
      all_goals try exact (hno_ad (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_bd ha).elim
      all_goals try exact (hno_bd (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_ce ha).elim
      all_goals try exact (hno_ce (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_ae ha).elim
      all_goals try exact (hno_ae (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_be ha).elim
      all_goals try exact (hno_be (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals simp [E4, Sym2.eq_swap]
    have hc4 : E4.card ≤ 4 := by
      dsimp only [E4]
      exact Finset.card_le_four.trans (by norm_num)
    exact le_trans (Finset.card_le_card hsub) hc4
  by_cases hde_c : G_p.isCriticalEdge d e
  · have hst := G_p.rule_star hP4 hpc (L := {a, b, d})
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl; exact hca; exact hcb; exact hcd)
      (by rw [Finset.sum_insert (by simp; tauto), Finset.sum_pair (by tauto)]; unfold PlaneTri.defc; omega)
    have hab_or : G_p.isCriticalEdge c a ∨ G_p.isCriticalEdge c b := by
      by_contra hnone; push Not at hnone
      have hsub : ({a, b, d} : Finset V).filter (fun x => G_p.isCriticalEdge c x) ⊆ {d} := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hx', hcx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl; exact absurd hcx hnone.1; exact absurd hcx hnone.2; rfl
      have hle1 : (({a, b, d} : Finset V).filter (fun x => G_p.isCriticalEdge c x)).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (by rw [Finset.card_singleton])
      have hst' : 2 ≤ (({a, b, d} : Finset V).filter (fun x => G_p.isCriticalEdge c x)).card := hst
      omega
    have h_cd : c ≠ d := by tauto
    have h_ce : c ≠ e := by tauto
    have h_ad : a ≠ d := by tauto
    have h_ae : a ≠ e := by tauto
    have h_bd : b ≠ d := by tauto
    have h_be : b ≠ e := by tauto
    rcases hab_or with hca_c | hcb_c
    · obtain ⟨d1, d2, _, _, _, _, hM⟩ := crit_pair_matching G_p hca_c hde_c h_cd h_ce h_ad h_ae
      exact shared_deg5_kill_of_edges_le G G_p hG [d1, d2] hM (by simp only [List.length_cons, List.length_nil, hP5]; omega) (by rw [hP5]; omega)
    · obtain ⟨d1, d2, _, _, _, _, hM⟩ := crit_pair_matching G_p hcb_c hde_c h_cd h_ce h_bd h_be
      exact shared_deg5_kill_of_edges_le G G_p hG [d1, d2] hM (by simp only [List.length_cons, List.length_nil, hP5]; omega) (by rw [hP5]; omega)
  · obtain ⟨w, hw6, hwd, hwe⟩ := get_reg_witness G_p hP4 hpd hpe hde hde_c
    have hw_notP : w ∉ G_p.posVerts := fun h => by
      rw [hPeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> omega
    have hw_ne : w ≠ c ∧ w ≠ a ∧ w ≠ b ∧ w ≠ d ∧ w ≠ e :=
      ⟨fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega,
       fun h => by subst h; omega, fun h => by subst h; omega⟩
    let X : Finset V := insert w G_p.posVerts
    have hXm : w ∈ X ∧ c ∈ X ∧ a ∈ X ∧ b ∈ X ∧ d ∈ X ∧ e ∈ X := by simp [X, hPeq]
    have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 5 := by
      dsimp only [X]; rw [Finset.sum_insert hw_notP, G_p.sum_defc_posVerts_eq_totalP, hP5]
      unfold PlaneTri.defc; rw [hw6]; norm_num
    by_cases hwc : G_p.toPlaneTri.adj w c
    · let Eu : Finset (Sym2 V) :=
        (if G_p.toPlaneTri.adj w a then ∅ else {s(c, a)}) ∪
        (if G_p.toPlaneTri.adj w b then ∅ else {s(c, b)})
      have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
        rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
        have hbad : ∀ {p q : V}, G_p.T.vert d' = p → G_p.T.head d' = q → G_p.toPlaneTri.adj p q := fun h1 h2 => ⟨d', h1, h2⟩
        have htk : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X →
            G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q r → G_p.toPlaneTri.adj p r →
            (G_p.T.vert d' = p ∨ G_p.T.vert d' = q ∨ G_p.T.vert d' = r) →
            (G_p.T.head d' = p ∨ G_p.T.head d' = q ∨ G_p.T.head d' = r) → False :=
          fun hp hq hr h1 h2 h3 hv hh => no_unsupp_tri3 G_p hp hq hr h1 h2 h3 hv hh hneL hneR
        simp only [X, hPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
        rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2
        all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
        all_goals try exact (htk hXm.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2 hwd hde hwe (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
        all_goals try exact (htk hXm.1 hXm.2.1 hXm.2.2.2.2.1 hwc hcd hwd (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
        all_goals try exact (hno_ab (hbad h1 h2)).elim
        all_goals try exact (hno_ab (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_ad (hbad h1 h2)).elim
        all_goals try exact (hno_ad (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_bd (hbad h1 h2)).elim
        all_goals try exact (hno_bd (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_ce (hbad h1 h2)).elim
        all_goals try exact (hno_ce (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_ae (hbad h1 h2)).elim
        all_goals try exact (hno_ae (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_be (hbad h1 h2)).elim
        all_goals try exact (hno_be (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals first
          | (exact (htk hXm.1 hXm.2.1 hXm.2.2.1 hwc hca (hbad h1 h2) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
          | (exact (htk hXm.1 hXm.2.1 hXm.2.2.1 hwc hca (G_p.toPlaneTri.adj_symm (hbad h1 h2)) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
          | (exact (htk hXm.1 hXm.2.1 hXm.2.2.2.1 hwc hcb (hbad h1 h2) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
          | (exact (htk hXm.1 hXm.2.1 hXm.2.2.2.1 hwc hcb (G_p.toPlaneTri.adj_symm (hbad h1 h2)) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
          | (by_cases haw : G_p.toPlaneTri.adj w a
             · exact (htk hXm.1 hXm.2.1 hXm.2.2.1 hwc hca haw (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
             · rw [h1, h2]; simp [Eu, haw, Sym2.eq_swap])
          | (by_cases hbw : G_p.toPlaneTri.adj w b
             · exact (htk hXm.1 hXm.2.1 hXm.2.2.2.1 hwc hcb hbw (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
             · rw [h1, h2]; simp [Eu, hbw, Sym2.eq_swap])
      have hEu_le : Eu.card ≤ 2 := by
        dsimp only [Eu]
        have h1 := Finset.card_union_le (if G_p.toPlaneTri.adj w a then ∅ else ({s(c, a)} : Finset (Sym2 V)))
          (if G_p.toPlaneTri.adj w b then ∅ else {s(c, b)})
        have h2 := card_ite_le (G_p.toPlaneTri.adj w a) s(c, a)
        have h3 := card_ite_le (G_p.toPlaneTri.adj w b) s(c, b)
        omega
      omega
    · have hkill_c4 : ∀ {x y : V}, (x = a ∧ y = b ∨ x = b ∧ y = a) → G_p.toPlaneTri.adj w x → False := by
        intro x y hxy hwx
        have hcx : G_p.toPlaneTri.adj c x := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hno_xd : ¬ G_p.toPlaneTri.adj x d := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hno_ye : ¬ G_p.toPlaneTri.adj y e := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hpy : 6 < G_p.deg y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hC4 : G_p.toPlaneTri.isChordless [c, d, w, x] := by
          refine ⟨by simp, by simp; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto, ?_, ?_⟩
          · intro ⟨k, hk⟩; have : k < 4 := hk
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
            · exact hcd
            · exact G_p.toPlaneTri.adj_symm hwd
            · exact hwx
            · simp only [List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm hcx
          · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
            have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
            have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
              rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
            all_goals first
              | (rintro ⟨z, z1, z2⟩; exact G_p.no_loop z (z1.trans z2.symm))
              | exact absurd rfl h1' | exact absurd rfl h2'
              | exact hno_xd | exact fun h => hno_xd (G_p.toPlaneTri.adj_symm h)
              | exact hwc | exact fun h => hwc (G_p.toPlaneTri.adj_symm h)
        obtain ⟨M, _, hM4, _, hM_only⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
        have hy_out : y ∉ ([c, d, w, x] : List V).toFinset := by
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        have he_out : e ∉ ([c, d, w, x] : List V).toFinset := by
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        exact G_p.deg4_disj_two_pos_impossible hpy hpe (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
          hno_ye hM4 (fun h => hy_out (hM_only y h)) (fun h => he_out (hM_only e h))
      by_cases hwa : G_p.toPlaneTri.adj w a
      · exact hkill_c4 (Or.inl ⟨rfl, rfl⟩) hwa
      · by_cases hwb : G_p.toPlaneTri.adj w b
        · exact hkill_c4 (Or.inr ⟨rfl, rfl⟩) hwb
        · let Eu : Finset (Sym2 V) := {s(c, a), s(c, b), s(c, d)}
          have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
            rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
            have hbad : ∀ {p q : V}, G_p.T.vert d' = p → G_p.T.head d' = q → G_p.toPlaneTri.adj p q := fun h1 h2 => ⟨d', h1, h2⟩
            simp only [X, hPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
            rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2
            all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
            all_goals try exact (no_unsupp_tri3 G_p hXm.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2 hwd hde hwe (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2))) hneL hneR).elim
            all_goals try exact (hwc (hbad h1 h2)).elim
            all_goals try exact (hwc (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hwa (hbad h1 h2)).elim
            all_goals try exact (hwa (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hwb (hbad h1 h2)).elim
            all_goals try exact (hwb (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_ab (hbad h1 h2)).elim
            all_goals try exact (hno_ab (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_ad (hbad h1 h2)).elim
            all_goals try exact (hno_ad (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_bd (hbad h1 h2)).elim
            all_goals try exact (hno_bd (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_ce (hbad h1 h2)).elim
            all_goals try exact (hno_ce (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_ae (hbad h1 h2)).elim
            all_goals try exact (hno_ae (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_be (hbad h1 h2)).elim
            all_goals try exact (hno_be (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals (rw [h1, h2]; simp [Eu, Sym2.eq_swap])
          have hEu_le : Eu.card ≤ 3 := by
            dsimp only [Eu]
            exact Finset.card_le_three.trans (by norm_num)
          omega

/-- Case 5: `G_+ = P_5` (`a-b-c-d-e`, all `deg 7`). -/
private lemma no_P5_P5 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP5 : G_p.toPlaneTri.totalP = 5)
    {a b c d e : V} (hnod : ([a, b, c, d, e] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7 ∧ G_p.deg e = 7)
    (hPeq : G_p.posVerts = {a, b, c, d, e})
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c)
    (hcd : G_p.toPlaneTri.adj c d) (hde : G_p.toPlaneTri.adj d e)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d) (hno_ae : ¬ G_p.toPlaneTri.adj a e)
    (hno_bd : ¬ G_p.toPlaneTri.adj b d) (hno_be : ¬ G_p.toPlaneTri.adj b e) (hno_ce : ¬ G_p.toPlaneTri.adj c e) :
    False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have hpa : 6 < G_p.deg a := by omega
  have hpb : 6 < G_p.deg b := by omega
  have hpc : 6 < G_p.deg c := by omega
  have hpd : 6 < G_p.deg d := by omega
  have hpe : 6 < G_p.deg e := by omega
  have hE_le4 : (inducedEdges G_p.toPlaneTri G_p.posVerts).card ≤ 4 := by
    let E4 : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, d), s(d, e)}
    have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ E4 := fun e' he' => by
      rcases (mem_inducedEdges_iff _ _).mp he' with ⟨x, hx, y, hy, hxy, ha, rfl⟩
      rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      all_goals try exact (hno_ac ha).elim
      all_goals try exact (hno_ac (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_ad ha).elim
      all_goals try exact (hno_ad (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_ae ha).elim
      all_goals try exact (hno_ae (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_bd ha).elim
      all_goals try exact (hno_bd (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_be ha).elim
      all_goals try exact (hno_be (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals try exact (hno_ce ha).elim
      all_goals try exact (hno_ce (G_p.toPlaneTri.adj_symm ha)).elim
      all_goals simp [E4, Sym2.eq_swap]
    have hc4 : E4.card ≤ 4 := by
      dsimp only [E4]
      exact Finset.card_le_four.trans (by norm_num)
    exact le_trans (Finset.card_le_card hsub) hc4
  have h_ab : a ≠ b := by tauto
  have h_ac : a ≠ c := by tauto
  have h_ad : a ≠ d := by tauto
  have h_ae : a ≠ e := by tauto
  have h_bc : b ≠ c := by tauto
  have h_bd : b ≠ d := by tauto
  have h_be : b ≠ e := by tauto
  have h_cd : c ≠ d := by tauto
  have h_ce : c ≠ e := by tauto
  have h_de : d ≠ e := by tauto
  have h1 : G_p.isCriticalEdge a b ∨ G_p.isCriticalEdge b c :=
    G_p.rule_isolated hP4 hpa hpb hpc hpe h_ab h_ac h_ae h_bc h_be h_ce hab hbc hno_ac hno_ae hno_be hno_ce
  have h2 : G_p.isCriticalEdge c d ∨ G_p.isCriticalEdge d e :=
    G_p.rule_isolated hP4 hpc hpd hpe hpa h_cd h_ce h_ac.symm h_de h_ad.symm h_ae.symm hcd hde hno_ce
      (fun h => hno_ac (G_p.toPlaneTri.adj_symm h)) (fun h => hno_ad (G_p.toPlaneTri.adj_symm h)) (fun h => hno_ae (G_p.toPlaneTri.adj_symm h))
  have h3 : G_p.isCriticalEdge a b ∨ G_p.isCriticalEdge d e :=
    G_p.rule_matching hP4 hpa hpb hpd hpe h_ab h_ad h_ae h_bd h_be h_de hab hde hno_ad hno_ae hno_bd hno_be
  by_cases h_ab_c : G_p.isCriticalEdge a b
  · rcases h2 with h_cd | h_de
    · obtain ⟨d1, d2, _, _, _, _, hM⟩ := crit_pair_matching G_p h_ab_c h_cd h_ac h_ad h_bc h_bd
      exact shared_deg5_kill_of_edges_le G G_p hG [d1, d2] hM (by simp only [List.length_cons, List.length_nil, hP5]; omega) (by rw [hP5]; omega)
    · obtain ⟨d1, d2, _, _, _, _, hM⟩ := crit_pair_matching G_p h_ab_c h_de h_ad h_ae h_bd h_be
      exact shared_deg5_kill_of_edges_le G G_p hG [d1, d2] hM (by simp only [List.length_cons, List.length_nil, hP5]; omega) (by rw [hP5]; omega)
  · obtain ⟨d1, d2, _, _, _, _, hM⟩ := crit_pair_matching G_p (h1.resolve_left h_ab_c) (h3.resolve_left h_ab_c) h_bd h_be h_cd h_ce
    exact shared_deg5_kill_of_edges_le G G_p hG [d1, d2] hM (by simp only [List.length_cons, List.length_nil, hP5]; omega) (by rw [hP5]; omega)

/-! ### Main theorems: `totalP_ne_five` and `totalP_le_four` -/

set_option maxHeartbeats 600000 in
theorem totalP_ne_five (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) :
    G.toPlaneTri.totalP ≠ 5 := by
  intro hP5
  rw [hG] at hP5
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  by_cases h8 : ∃ c ∈ G_p.posVerts, G_p.deg c = 8
  · obtain ⟨c, _, hc8⟩ := h8; exact no_P5_deg8 G G_p hG hP5 hc8
  · push Not at h8
    have hbounds := G_p.cor_bounds.2.2.2 hP4
    have hall7 : ∀ v ∈ G_p.posVerts, G_p.deg v = 7 := fun v hv => by
      have hgt := G_p.mem_posVerts_iff.mp hv
      have hle := hbounds.1 v; have hne8 := h8 v hv; unfold PlaneTri.defc at hle; omega
    have hcard5 : G_p.posVerts.card = 5 := by
      have hs := G_p.sum_defc_posVerts_eq_totalP
      rw [hP5, Finset.sum_congr rfl (fun v hv => show G_p.toPlaneTri.defc v = 1 by unfold PlaneTri.defc; rw [hall7 v hv]; norm_num)] at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs; omega
    have hno_tri : ∀ x y z : V, x ∈ G_p.posVerts → y ∈ G_p.posVerts → z ∈ G_p.posVerts →
        G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → ¬ G_p.toPlaneTri.adj z x :=
      fun x y z hx hy hz => hbounds.2.2 x y z
        (by unfold PlaneTri.defc; rw [hall7 x hx]; norm_num)
        (by unfold PlaneTri.defc; rw [hall7 y hy]; norm_num)
        (by unfold PlaneTri.defc; rw [hall7 z hz]; norm_num)
    have hE_ge4 : 4 ≤ (inducedEdges G_p.toPlaneTri G_p.posVerts).card := by
      have hb := inducedEdges_lower G_p G_p.posVerts
      rw [G_p.sum_defc_posVerts_eq_totalP, hP5] at hb; omega
    let dP : V → ℕ := fun u => (G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v)).card
    have hsum_ge8 : 8 ≤ ∑ u ∈ G_p.posVerts, dP u := by
      have hs := inducedEdges_card_eq_sum_deg G_p G_p.posVerts
      change 2 * (inducedEdges G_p.toPlaneTri G_p.posVerts).card = ∑ u ∈ G_p.posVerts, dP u at hs
      omega
    -- No independent set of size 4 (`lemma_signed`), so `dP u ≤ 3` for all `u`!
    have hdP_le3 : ∀ u ∈ G_p.posVerts, dP u ≤ 3 := fun u hu => by
      by_contra hgt; push Not at hgt
      let Nu := G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v)
      have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G_p.toPlaneTri.adj x y := fun x hx y hy hxy =>
        hno_tri u x y hu (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
          (Finset.mem_filter.mp hx).2 hxy (G_p.toPlaneTri.adj_symm (Finset.mem_filter.mp hy).2)
      have hs := G_p.lemma_signed Nu ∅ (Finset.disjoint_empty_right _) hNu_ind (by simp) (by simp)
      simp only [Finset.sum_empty, sub_zero] at hs
      rw [Finset.sum_congr rfl (fun v hv => show G_p.toPlaneTri.defc v = 1 by unfold PlaneTri.defc; rw [hall7 v (Finset.mem_filter.mp hv).1]; norm_num)] at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
      change 4 ≤ Nu.card at hgt; omega
    -- Case split on whether some vertex has `dP c = 3`!
    by_cases h3 : ∃ c ∈ G_p.posVerts, dP c = 3
    · obtain ⟨c, hcP, hdc3⟩ := h3
      let Nc := G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj c v)
      have hNc_c3 : Nc.card = 3 := hdc3
      obtain ⟨a, b, d, hab, had, hbd, hNc_eq⟩ := Finset.card_eq_three.mp hNc_c3
      have haN : a ∈ Nc := by rw [hNc_eq]; simp
      have hbN : b ∈ Nc := by rw [hNc_eq]; simp
      have hdN : d ∈ Nc := by rw [hNc_eq]; simp
      have haP := (Finset.mem_filter.mp haN).1
      have hbP := (Finset.mem_filter.mp hbN).1
      have hdP := (Finset.mem_filter.mp hdN).1
      have hca := (Finset.mem_filter.mp haN).2
      have hcb := (Finset.mem_filter.mp hbN).2
      have hcd := (Finset.mem_filter.mp hdN).2
      have hno_ab : ¬ G_p.toPlaneTri.adj a b := fun h => hno_tri c a b hcP haP hbP hca h (G_p.toPlaneTri.adj_symm hcb)
      have hno_ad : ¬ G_p.toPlaneTri.adj a d := fun h => hno_tri c a d hcP haP hdP hca h (G_p.toPlaneTri.adj_symm hcd)
      have hno_bd : ¬ G_p.toPlaneTri.adj b d := fun h => hno_tri c b d hcP hbP hdP hcb h (G_p.toPlaneTri.adj_symm hcd)
      have hsub_rest : insert c Nc ⊆ G_p.posVerts := Finset.insert_subset hcP (Finset.filter_subset _ _)
      have hc_notNc : c ∉ Nc := fun h => by rcases (Finset.mem_filter.mp h).2 with ⟨x, x1, x2⟩; exact G_p.no_loop x (x1.trans x2.symm)
      have hsd := Finset.card_sdiff_add_card_eq_card hsub_rest
      rw [Finset.card_insert_of_notMem hc_notNc, hNc_c3, hcard5] at hsd
      obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp (by omega : (G_p.posVerts \ insert c Nc).card = 1)
      have he_mem : e ∈ G_p.posVerts \ insert c Nc := he_eq ▸ Finset.mem_singleton_self e
      have heP := (Finset.mem_sdiff.mp he_mem).1
      have he_not := (Finset.mem_sdiff.mp he_mem).2
      have hPeq : G_p.posVerts = {c, a, b, d, e} := by
        have := (Finset.union_sdiff_of_subset hsub_rest).symm
        rw [he_eq, hNc_eq] at this; rw [this]; ext v; simp
      have hno_ce : ¬ G_p.toPlaneTri.adj c e := fun h => he_not (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heP, h⟩))
      have hca_ne : c ≠ a := fun h => hc_notNc (h ▸ haN)
      have hcb_ne : c ≠ b := fun h => hc_notNc (h ▸ hbN)
      have hcd_ne : c ≠ d := fun h => hc_notNc (h ▸ hdN)
      have hce_ne : c ≠ e := fun h => he_not (h ▸ Finset.mem_insert_self c _)
      have hae_ne : a ≠ e := fun h => he_not (h ▸ Finset.mem_insert_of_mem haN)
      have hbe_ne : b ≠ e := fun h => he_not (h ▸ Finset.mem_insert_of_mem hbN)
      have hde_ne : d ≠ e := fun h => he_not (h ▸ Finset.mem_insert_of_mem hdN)
      have hnod5 : ([c, a, b, d, e] : List V).Nodup := by
        simp [hca_ne, hcb_ne, hcd_ne, hce_ne, hab, had, hae_ne, hbd, hbe_ne, hde_ne]
      have hd7 : G_p.deg c = 7 ∧ G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg d = 7 ∧ G_p.deg e = 7 :=
        ⟨hall7 c hcP, hall7 a haP, hall7 b hbP, hall7 d hdP, hall7 e heP⟩
      -- Case split on which of `{a, b, d}` are adjacent to `e`!
      by_cases hea : G_p.toPlaneTri.adj a e <;> by_cases heb : G_p.toPlaneTri.adj b e <;> by_cases hed : G_p.toPlaneTri.adj d e
      · exact no_K23_pos G_p hce_ne hno_ce (by omega) (by omega) (by omega) hab hbd had
          hca (G_p.toPlaneTri.adj_symm hea) hcb (G_p.toPlaneTri.adj_symm heb) hcd (G_p.toPlaneTri.adj_symm hed)
      · exact no_P5_K23_minus_e G G_p hG hP5 (by simp [hca_ne, hcb_ne, hce_ne, hcd_ne, hab, hae_ne, had, hbd, hbe_ne.symm, hde_ne.symm])
          ⟨hd7.1, hd7.2.1, hd7.2.2.2.2, hd7.2.2.1, hd7.2.2.2.1⟩ hca hea (G_p.toPlaneTri.adj_symm heb) (G_p.toPlaneTri.adj_symm hcb) hcd
          hno_ce hno_ab hno_ad (fun h => hed (G_p.toPlaneTri.adj_symm h)) hno_bd
      · exact no_P5_K23_minus_e G G_p hG hP5 (by simp [hca_ne, hcd_ne, hce_ne, hcb_ne, had, hae_ne, hab, hbd.symm, hbe_ne.symm, hde_ne.symm])
          ⟨hd7.1, hd7.2.1, hd7.2.2.2.2, hd7.2.2.2.1, hd7.2.2.1⟩ hca hea (G_p.toPlaneTri.adj_symm hed) (G_p.toPlaneTri.adj_symm hcd) hcb
          hno_ce hno_ad hno_ab (fun h => heb (G_p.toPlaneTri.adj_symm h)) (fun h => hno_bd (G_p.toPlaneTri.adj_symm h))
      · exact no_P5_T12 G G_p hG hP5 (by simp [hcb_ne, hcd_ne, hca_ne, hce_ne, hbd, hab.symm, hbe_ne, had.symm, hde_ne, hae_ne])
          ⟨hd7.1, hd7.2.2.1, hd7.2.2.2.1, hd7.2.1, hd7.2.2.2.2⟩
          (by rw [hPeq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
          hcb hcd hca hea hno_bd (fun h => hno_ab (G_p.toPlaneTri.adj_symm h)) (fun h => hno_ad (G_p.toPlaneTri.adj_symm h)) hno_ce heb hed
      · exact no_P5_K23_minus_e G G_p hG hP5 (by simp [hcb_ne, hcd_ne, hce_ne, hca_ne, hbd, hbe_ne, hab.symm, had.symm, hae_ne.symm, hde_ne.symm])
          ⟨hd7.1, hd7.2.2.1, hd7.2.2.2.2, hd7.2.2.2.1, hd7.2.1⟩ hcb heb (G_p.toPlaneTri.adj_symm hed) (G_p.toPlaneTri.adj_symm hcd) hca
          hno_ce hno_bd (fun h => hno_ab (G_p.toPlaneTri.adj_symm h)) (fun h => hea (G_p.toPlaneTri.adj_symm h)) (fun h => hno_ad (G_p.toPlaneTri.adj_symm h))
      · exact no_P5_T12 G G_p hG hP5 (by simp [hca_ne, hcd_ne, hcb_ne, hce_ne, had, hab, hae_ne, hbd.symm, hde_ne, hbe_ne])
          ⟨hd7.1, hd7.2.1, hd7.2.2.2.1, hd7.2.2.1, hd7.2.2.2.2⟩
          (by rw [hPeq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
          hca hcd hcb heb hno_ad hno_ab (fun h => hno_bd (G_p.toPlaneTri.adj_symm h)) hno_ce hea hed
      · exact no_P5_T12 G G_p hG hP5 hnod5 hd7 hPeq hca hcb hcd hed hno_ab hno_ad hno_bd hno_ce hea heb
      · -- `|E| = 3 < 4`, impossible!
        let E3 : Finset (Sym2 V) := {s(c, a), s(c, b), s(c, d)}
        have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ E3 := fun e' he' => by
          rcases (mem_inducedEdges_iff _ _).mp he' with ⟨x, hx, y, hy, hxy, ha, rfl⟩
          rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          all_goals try exact absurd rfl hxy
          all_goals try exact (hno_ab ha).elim
          all_goals try exact (hno_ab (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (hno_ad ha).elim
          all_goals try exact (hno_ad (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (hno_bd ha).elim
          all_goals try exact (hno_bd (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (hno_ce ha).elim
          all_goals try exact (hno_ce (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (hea ha).elim
          all_goals try exact (hea (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (heb ha).elim
          all_goals try exact (heb (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (hed ha).elim
          all_goals try exact (hed (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals simp [E3, Sym2.eq_swap]
        have hle3 : E3.card ≤ 3 := by
          dsimp only [E3]
          exact Finset.card_le_three.trans (by norm_num)
        have := Finset.card_le_card hsub; omega
    · -- All vertices have `dP u ≤ 2`! So `G_+` is `C_5`, `C_4 + K_1`, or `P_5`!
      push Not at h3
      have hdP_le2 : ∀ u ∈ G_p.posVerts, dP u ≤ 2 := fun u hu => by have := hdP_le3 u hu; have := h3 u hu; omega
      -- Since `∑ dP ≥ 8`, `|E| ∈ {4, 5}`, and at most 2 vertices have `dP < 2` (in fact either all 5 have `dP = 2`, or 3 have `dP = 2` and 2 have `dP = 1`, or 4 have `dP = 2` and 1 has `dP = 0`).
      have hex2 : ∃ x ∈ G_p.posVerts, dP x = 2 := by
        by_contra hn; push Not at hn
        have hsum_le : ∑ u ∈ G_p.posVerts, dP u ≤ 5 := by
          have := Finset.sum_le_sum (s := G_p.posVerts) (f := dP) (g := fun _ => 1) fun u hu => by have := hdP_le2 u hu; have := hn u hu; omega
          simp only [Finset.sum_const, smul_eq_mul, hcard5] at this; omega
        omega
      obtain ⟨v0, hv0P, hdv0⟩ := hex2
      -- Take `v0`'s 2 neighbors `v1, v2` (`¬v1~v2` by triangle-free).
      obtain ⟨v1, v2, hv12, hN0_eq⟩ := Finset.card_eq_two.mp hdv0
      have hv1N : v1 ∈ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj v0 v) := by rw [hN0_eq]; simp
      have hv2N : v2 ∈ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj v0 v) := by rw [hN0_eq]; simp
      have hv1P : v1 ∈ G_p.posVerts := (Finset.mem_filter.mp hv1N).1
      have hv2P : v2 ∈ G_p.posVerts := (Finset.mem_filter.mp hv2N).1
      have h01 : G_p.toPlaneTri.adj v0 v1 := (Finset.mem_filter.mp hv1N).2
      have h02 : G_p.toPlaneTri.adj v0 v2 := (Finset.mem_filter.mp hv2N).2
      have hno12 : ¬ G_p.toPlaneTri.adj v1 v2 := fun h => hno_tri v0 v1 v2 hv0P hv1P hv2P h01 h (G_p.toPlaneTri.adj_symm h02)
      have hv01 : v0 ≠ v1 := fun h => by subst h; rcases h01 with ⟨x, x1, x2⟩; exact G_p.no_loop x (x1.trans x2.symm)
      have hv02 : v0 ≠ v2 := fun h => by subst h; rcases h02 with ⟨x, x1, x2⟩; exact G_p.no_loop x (x1.trans x2.symm)
      have hsub3 : ({v0, v1, v2} : Finset V) ⊆ G_p.posVerts := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hsd3 := Finset.card_sdiff_add_card_eq_card hsub3
      have hc3 : ({v0, v1, v2} : Finset V).card = 3 := by simp [hv01, hv02, hv12]
      obtain ⟨w1, w2, hw12, hR_eq⟩ := Finset.card_eq_two.mp (by omega : (G_p.posVerts \ {v0, v1, v2}).card = 2)
      have hw1M : w1 ∈ G_p.posVerts \ {v0, v1, v2} := by rw [hR_eq]; simp
      have hw2M : w2 ∈ G_p.posVerts \ {v0, v1, v2} := by rw [hR_eq]; simp
      have hw1P : w1 ∈ G_p.posVerts := (Finset.mem_sdiff.mp hw1M).1
      have hw2P : w2 ∈ G_p.posVerts := (Finset.mem_sdiff.mp hw2M).1
      have hw1_not : w1 ∉ ({v0, v1, v2} : Finset V) := (Finset.mem_sdiff.mp hw1M).2
      have hw2_not : w2 ∉ ({v0, v1, v2} : Finset V) := (Finset.mem_sdiff.mp hw2M).2
      have hPeq : G_p.posVerts = {v0, v1, v2, w1, w2} := by
        have := (Finset.union_sdiff_of_subset hsub3).symm; rw [hR_eq] at this; rw [this]; ext x; simp; tauto
      have hno0w1 : ¬ G_p.toPlaneTri.adj v0 w1 := fun h => by
        have hm : w1 ∈ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj v0 v) := Finset.mem_filter.mpr ⟨hw1P, h⟩
        rw [hN0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hw1_not (by rcases hm with rfl | rfl <;> simp)
      have hno0w2 : ¬ G_p.toPlaneTri.adj v0 w2 := fun h => by
        have hm : w2 ∈ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj v0 v) := Finset.mem_filter.mpr ⟨hw2P, h⟩
        rw [hN0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hw2_not (by rcases hm with rfl | rfl <;> simp)
      have hd7 : ∀ x ∈ G_p.posVerts, G_p.deg x = 7 := hall7
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1_not hw2_not
      have hnod5 : ([v0, v1, v2, w1, w2] : List V).Nodup := by
        simp [hv01, hv02, hv12, hw12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2,
              Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2]
      -- Complete classification on the 5 remaining pairs: `(v1,w1), (v1,w2), (v2,w1), (v2,w2), (w1,w2)`!
      have hdP_ge3_kill : ∀ {x y1 y2 y3 : V}, x ∈ G_p.posVerts → y1 ∈ G_p.posVerts → y2 ∈ G_p.posVerts → y3 ∈ G_p.posVerts →
          y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
          G_p.toPlaneTri.adj x y1 → G_p.toPlaneTri.adj x y2 → G_p.toPlaneTri.adj x y3 → False := by
        intro x y1 y2 y3 hx h1 h2 h3 h12 h13 h23 a1 a2 a3
        have hs : ({y1, y2, y3} : Finset V) ⊆ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj x v) := fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h1, a1⟩
          · exact Finset.mem_filter.mpr ⟨h2, a2⟩
          · exact Finset.mem_filter.mpr ⟨h3, a3⟩
        have hc := Finset.card_le_card hs
        have h3' : ({y1, y2, y3} : Finset V).card = 3 := by simp [h12, h13, h23]
        have := hdP_le2 x hx; rw [h3'] at hc; dsimp only [dP] at this; omega
      by_cases e1a : G_p.toPlaneTri.adj v1 w1 <;> by_cases e1b : G_p.toPlaneTri.adj v1 w2 <;>
        by_cases e2a : G_p.toPlaneTri.adj v2 w1 <;> by_cases e2b : G_p.toPlaneTri.adj v2 w2 <;>
        by_cases ew : G_p.toPlaneTri.adj w1 w2
      all_goals try exact hno_tri v1 w1 w2 hv1P hw1P hw2P e1a ew (G_p.toPlaneTri.adj_symm e1b)
      all_goals try exact hno_tri v2 w1 w2 hv2P hw1P hw2P e2a ew (G_p.toPlaneTri.adj_symm e2b)
      all_goals try exact hdP_ge3_kill hv1P hv0P hw1P hw2P (Ne.symm hw1_not.1) (Ne.symm hw2_not.1) hw12 (G_p.toPlaneTri.adj_symm h01) e1a e1b
      all_goals try exact hdP_ge3_kill hv2P hv0P hw1P hw2P (Ne.symm hw1_not.1) (Ne.symm hw2_not.1) hw12 (G_p.toPlaneTri.adj_symm h02) e2a e2b
      all_goals try exact hdP_ge3_kill hw1P hv1P hv2P hw2P hv12 (Ne.symm hw2_not.2.1) (Ne.symm hw2_not.2.2) (G_p.toPlaneTri.adj_symm e1a) (G_p.toPlaneTri.adj_symm e2a) ew
      all_goals try exact hdP_ge3_kill hw2P hv1P hv2P hw1P hv12 (Ne.symm hw1_not.2.1) (Ne.symm hw1_not.2.2) (G_p.toPlaneTri.adj_symm e1b) (G_p.toPlaneTri.adj_symm e2b) (G_p.toPlaneTri.adj_symm ew)
      -- Helper to kill `|E| ≤ 3` cases!
      all_goals try (
        let E3 : Finset (Sym2 V) :=
          {s(v0, v1), s(v0, v2)} ∪
          (if G_p.toPlaneTri.adj v1 w1 then {s(v1, w1)} else ∅) ∪
          (if G_p.toPlaneTri.adj v1 w2 then {s(v1, w2)} else ∅) ∪
          (if G_p.toPlaneTri.adj v2 w1 then {s(v2, w1)} else ∅) ∪
          (if G_p.toPlaneTri.adj v2 w2 then {s(v2, w2)} else ∅) ∪
          (if G_p.toPlaneTri.adj w1 w2 then {s(w1, w2)} else ∅)
        have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ E3 := fun e' he' => by
          rcases (mem_inducedEdges_iff _ _).mp he' with ⟨x, hx, y, hy, hxy, ha, rfl⟩
          rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          all_goals try exact absurd rfl hxy
          all_goals try exact (hno12 ha).elim
          all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (hno0w1 ha).elim
          all_goals try exact (hno0w1 (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (hno0w2 ha).elim
          all_goals try exact (hno0w2 (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (e1a ha).elim
          all_goals try exact (e1a (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (e1b ha).elim
          all_goals try exact (e1b (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (e2a ha).elim
          all_goals try exact (e2a (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (e2b ha).elim
          all_goals try exact (e2b (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals try exact (ew ha).elim
          all_goals try exact (ew (G_p.toPlaneTri.adj_symm ha)).elim
          all_goals first
            | (simp only [E3, e1a, e1b, e2a, e2b, ew, ↓reduceIte, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]; done)
            | (rw [Sym2.eq_swap]; simp only [E3, e1a, e1b, e2a, e2b, ew, ↓reduceIte, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        have hle : E3.card ≤ 3 := by
          dsimp only [E3]; simp only [e1a, e1b, e2a, e2b, ew, ↓reduceIte, Finset.union_empty]
          have h2 : ({s(v0, v1), s(v0, v2)} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
          first
            | omega
            | (refine (Finset.card_union_le _ _).trans ?_; rw [Finset.card_singleton]; omega)
        have := Finset.card_le_card hsub; omega)
      -- Remaining 5 cases: `C_5` (2), `C_4 + K_1` (2), `P_5` (4) — dispatched directly!
      all_goals first
        | (exact no_P5_C5 G G_p hG hP5
            (fun i => match i.val with | 0 => v0 | 1 => v1 | 2 => w1 | 3 => w2 | _ => v2)
            (fun i j hij => by fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exact (hv01 hij).elim | exact (hv01 hij.symm).elim | exact (hv02 hij).elim | exact (hv02 hij.symm).elim | exact (hv12 hij).elim | exact (hv12 hij.symm).elim | exact (hw12 hij).elim | exact (hw12 hij.symm).elim | exact (hw1_not.1 hij.symm).elim | exact (hw1_not.1 hij).elim | exact (hw1_not.2.1 hij.symm).elim | exact (hw1_not.2.1 hij).elim | exact (hw1_not.2.2 hij.symm).elim | exact (hw1_not.2.2 hij).elim | exact (hw2_not.1 hij.symm).elim | exact (hw2_not.1 hij).elim | exact (hw2_not.2.1 hij.symm).elim | exact (hw2_not.2.1 hij).elim | exact (hw2_not.2.2 hij.symm).elim | exact (hw2_not.2.2 hij).elim)
            (fun i => by fin_cases i <;> exact hd7 _ (by assumption))
            (by rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            (fun i => by fin_cases i <;> dsimp; exact h01; exact e1a; exact ew; exact G_p.toPlaneTri.adj_symm e2b; exact G_p.toPlaneTri.adj_symm h02)
            (fun i j h1 h2 => by fin_cases i <;> fin_cases j <;> dsimp <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact fun ⟨x, x1, x2⟩ => G_p.no_loop x (x1.trans x2.symm) | exact hno12 | exact fun h => hno12 (G_p.toPlaneTri.adj_symm h) | exact hno0w1 | exact fun h => hno0w1 (G_p.toPlaneTri.adj_symm h) | exact hno0w2 | exact fun h => hno0w2 (G_p.toPlaneTri.adj_symm h) | exact e1b | exact fun h => e1b (G_p.toPlaneTri.adj_symm h) | exact e2a | exact fun h => e2a (G_p.toPlaneTri.adj_symm h)))
        | (exact no_P5_C5 G G_p hG hP5
            (fun i => match i.val with | 0 => v0 | 1 => v1 | 2 => w2 | 3 => w1 | _ => v2)
            (fun i j hij => by fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exact (hv01 hij).elim | exact (hv01 hij.symm).elim | exact (hv02 hij).elim | exact (hv02 hij.symm).elim | exact (hv12 hij).elim | exact (hv12 hij.symm).elim | exact (hw12 hij).elim | exact (hw12 hij.symm).elim | exact (hw1_not.1 hij.symm).elim | exact (hw1_not.1 hij).elim | exact (hw1_not.2.1 hij.symm).elim | exact (hw1_not.2.1 hij).elim | exact (hw1_not.2.2 hij.symm).elim | exact (hw1_not.2.2 hij).elim | exact (hw2_not.1 hij.symm).elim | exact (hw2_not.1 hij).elim | exact (hw2_not.2.1 hij.symm).elim | exact (hw2_not.2.1 hij).elim | exact (hw2_not.2.2 hij.symm).elim | exact (hw2_not.2.2 hij).elim)
            (fun i => by fin_cases i <;> exact hd7 _ (by assumption))
            (by rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            (fun i => by fin_cases i <;> dsimp; exact h01; exact e1b; exact G_p.toPlaneTri.adj_symm ew; exact G_p.toPlaneTri.adj_symm e2a; exact G_p.toPlaneTri.adj_symm h02)
            (fun i j h1 h2 => by fin_cases i <;> fin_cases j <;> dsimp <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact fun ⟨x, x1, x2⟩ => G_p.no_loop x (x1.trans x2.symm) | exact hno12 | exact fun h => hno12 (G_p.toPlaneTri.adj_symm h) | exact hno0w1 | exact fun h => hno0w1 (G_p.toPlaneTri.adj_symm h) | exact hno0w2 | exact fun h => hno0w2 (G_p.toPlaneTri.adj_symm h) | exact e1a | exact fun h => e1a (G_p.toPlaneTri.adj_symm h) | exact e2b | exact fun h => e2b (G_p.toPlaneTri.adj_symm h)))
        | (exact no_P5_C4_K1 G G_p hG hP5
            (by simp [hv01, hv02, hv12, hw12, hw12.symm, Ne.symm hv01, Ne.symm hv02, Ne.symm hv12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2, Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2, hw1_not.1, hw1_not.2.1, hw1_not.2.2, hw2_not.1, hw2_not.2.1, hw2_not.2.2])
            ⟨hd7 v0 hv0P, hd7 v1 hv1P, hd7 w1 hw1P, hd7 v2 hv2P, hd7 w2 hw2P⟩
            h01 e1a (G_p.toPlaneTri.adj_symm e2a) (G_p.toPlaneTri.adj_symm h02)
            hno0w1 hno12 hno0w2 e1b ew e2b)
        | (exact no_P5_C4_K1 G G_p hG hP5
            (by simp [hv01, hv02, hv12, hw12, hw12.symm, Ne.symm hv01, Ne.symm hv02, Ne.symm hv12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2, Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2, hw1_not.1, hw1_not.2.1, hw1_not.2.2, hw2_not.1, hw2_not.2.1, hw2_not.2.2])
            ⟨hd7 v0 hv0P, hd7 v1 hv1P, hd7 w2 hw2P, hd7 v2 hv2P, hd7 w1 hw1P⟩
            h01 e1b (G_p.toPlaneTri.adj_symm e2b) (G_p.toPlaneTri.adj_symm h02)
            hno0w2 hno12 hno0w1 e1a (fun h => ew (G_p.toPlaneTri.adj_symm h)) e2a)
        | (exact no_P5_P5 G G_p hG hP5
            (by simp [hv01, hv02, hv12, hw12, hw12.symm, Ne.symm hv01, Ne.symm hv02, Ne.symm hv12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2, Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2, hw1_not.1, hw1_not.2.1, hw1_not.2.2, hw2_not.1, hw2_not.2.1, hw2_not.2.2])
            ⟨hd7 w1 hw1P, hd7 v1 hv1P, hd7 v0 hv0P, hd7 v2 hv2P, hd7 w2 hw2P⟩
            (by rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            (G_p.toPlaneTri.adj_symm e1a) (G_p.toPlaneTri.adj_symm h01) h02 e2b
            (fun h => hno0w1 (G_p.toPlaneTri.adj_symm h)) (fun h => e2a (G_p.toPlaneTri.adj_symm h)) ew
            hno12 e1b hno0w2)
        | (exact no_P5_P5 G G_p hG hP5
            (by simp [hv01, hv02, hv12, hw12, hw12.symm, Ne.symm hv01, Ne.symm hv02, Ne.symm hv12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2, Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2, hw1_not.1, hw1_not.2.1, hw1_not.2.2, hw2_not.1, hw2_not.2.1, hw2_not.2.2])
            ⟨hd7 w2 hw2P, hd7 v1 hv1P, hd7 v0 hv0P, hd7 v2 hv2P, hd7 w1 hw1P⟩
            (by rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            (G_p.toPlaneTri.adj_symm e1b) (G_p.toPlaneTri.adj_symm h01) h02 e2a
            (fun h => hno0w2 (G_p.toPlaneTri.adj_symm h)) (fun h => e2b (G_p.toPlaneTri.adj_symm h)) (fun h => ew (G_p.toPlaneTri.adj_symm h))
            hno12 e1a hno0w1)
        | (exact no_P5_P5 G G_p hG hP5
            (by simp [hv01, hv02, hv12, hw12, hw12.symm, Ne.symm hv01, Ne.symm hv02, Ne.symm hv12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2, Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2, hw1_not.1, hw1_not.2.1, hw1_not.2.2, hw2_not.1, hw2_not.2.1, hw2_not.2.2])
            ⟨hd7 v2 hv2P, hd7 v0 hv0P, hd7 v1 hv1P, hd7 w1 hw1P, hd7 w2 hw2P⟩
            (by rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            (G_p.toPlaneTri.adj_symm h02) h01 e1a ew
            (fun h => hno12 (G_p.toPlaneTri.adj_symm h)) e2a e2b
            hno0w1 hno0w2 e1b)
        | (exact no_P5_P5 G G_p hG hP5
            (by simp [hv01, hv02, hv12, hw12, hw12.symm, Ne.symm hv01, Ne.symm hv02, Ne.symm hv12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2, Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2, hw1_not.1, hw1_not.2.1, hw1_not.2.2, hw2_not.1, hw2_not.2.1, hw2_not.2.2])
            ⟨hd7 v2 hv2P, hd7 v0 hv0P, hd7 v1 hv1P, hd7 w2 hw2P, hd7 w1 hw1P⟩
            (by rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            (G_p.toPlaneTri.adj_symm h02) h01 e1b (G_p.toPlaneTri.adj_symm ew)
            (fun h => hno12 (G_p.toPlaneTri.adj_symm h)) e2b e2a
            hno0w2 hno0w1 e1a)
        | (exact no_P5_P5 G G_p hG hP5
            (by simp [hv01, hv02, hv12, hw12, hw12.symm, Ne.symm hv01, Ne.symm hv02, Ne.symm hv12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2, Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2, hw1_not.1, hw1_not.2.1, hw1_not.2.2, hw2_not.1, hw2_not.2.1, hw2_not.2.2])
            ⟨hd7 v1 hv1P, hd7 v0 hv0P, hd7 v2 hv2P, hd7 w1 hw1P, hd7 w2 hw2P⟩
            (by rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            (G_p.toPlaneTri.adj_symm h01) h02 e2a ew
            hno12 e1a e1b hno0w1 hno0w2 e2b)
        | (exact no_P5_P5 G G_p hG hP5
            (by simp [hv01, hv02, hv12, hw12, hw12.symm, Ne.symm hv01, Ne.symm hv02, Ne.symm hv12, Ne.symm hw1_not.1, Ne.symm hw1_not.2.1, Ne.symm hw1_not.2.2, Ne.symm hw2_not.1, Ne.symm hw2_not.2.1, Ne.symm hw2_not.2.2, hw1_not.1, hw1_not.2.1, hw1_not.2.2, hw2_not.1, hw2_not.2.1, hw2_not.2.2])
            ⟨hd7 v1 hv1P, hd7 v0 hv0P, hd7 v2 hv2P, hd7 w2 hw2P, hd7 w1 hw1P⟩
            (by rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            (G_p.toPlaneTri.adj_symm h01) h02 e2b (G_p.toPlaneTri.adj_symm ew)
            hno12 e1b e1a hno0w2 hno0w1 e2a)

/-- Combined bound from Section 7.2 (`totalP ≤ 6`, `totalP ≠ 6`, `totalP ≠ 5`): `totalP ≤ 4`. -/
theorem totalP_le_four (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) :
    G.toPlaneTri.totalP ≤ 4 := by
  have hle6 : G.toPlaneTri.totalP ≤ 6 := hG ▸ G_p.cor_bounds.1
  have hne6 := totalP_ne_six G G_p hG
  have hne5 := totalP_ne_five G G_p hG
  omega

end ExcessLarge5

end Conjectures.ArxivProblems.TriangularMinusOneAux
