import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge56
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge6Col

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.2c1 (`ExcessLarge6Bip`):
Elimination of `totalP = 6` on any `HomotopyDiskPlane D V` with underlying `PhysPlane D V`:
```lean
theorem totalP_ne_six (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) :
    G.toPlaneTri.totalP ≠ 6
```
Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7 (`large56`, `P = 6`).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge6Bip

variable {D V : Type*}

lemma card_ite_le {α : Type*} [DecidableEq α] (c : Prop) [Decidable c] (x : α) :
    (if c then (∅ : Finset α) else {x}).card ≤ 1 := by split_ifs <;> simp

/-! ### Part 1: Any `C_3, C_5`-free graph on `≤ 6` vertices is bipartite (clean BFS proof) -/

/-! ### Part 2: Small shared helpers for `P = 6` bipartite cases -/

/-- Helper: if `x, y, z ∈ X` are pairwise adjacent, NO dart with both endpoints in `{x, y, z}` is unsupported in `X`. -/
lemma no_unsupp_tri3 (G_p : PhysPlane D V) {X : Finset V} {x y z : V}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : G_p.toPlaneTri.adj x y) (hyz : G_p.toPlaneTri.adj y z) (hxz : G_p.toPlaneTri.adj x z)
    {d' : D} (h1 : G_p.T.vert d' = x ∨ G_p.T.vert d' = y ∨ G_p.T.vert d' = z)
    (h2 : G_p.T.head d' = x ∨ G_p.T.head d' = y ∨ G_p.T.head d' = z)
    (hneL : G_p.toPlaneTri.oppLeft d' ∉ X) (hneR : G_p.toPlaneTri.oppRight d' ∉ X) : False := by
  have hbf := G_p.three_cycle_facial x y z hxy hyz (G_p.toPlaneTri.adj_symm hxz)
  have hb := G_p.boundsFace_adj_and_opp hbf
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact G_p.no_loop d' (h1.trans h2.symm)
  · rcases hb.2.2.2.1 d' (Or.inl ⟨h1, h2⟩) with hL | hR <;> [exact hneL (hL ▸ hz); exact hneR (hR ▸ hz)]
  · rcases hb.2.2.2.2.1 d' (Or.inl ⟨h1, h2⟩) with hL | hR <;> [exact hneL (hL ▸ hy); exact hneR (hR ▸ hy)]
  · rcases hb.2.2.2.1 d' (Or.inr ⟨h1, h2⟩) with hL | hR <;> [exact hneL (hL ▸ hz); exact hneR (hR ▸ hz)]
  · exact G_p.no_loop d' (h1.trans h2.symm)
  · rcases hb.2.2.2.2.2 d' (Or.inl ⟨h1, h2⟩) with hL | hR <;> [exact hneL (hL ▸ hx); exact hneR (hR ▸ hx)]
  · rcases hb.2.2.2.2.1 d' (Or.inr ⟨h1, h2⟩) with hL | hR <;> [exact hneL (hL ▸ hy); exact hneR (hR ▸ hy)]
  · rcases hb.2.2.2.2.2 d' (Or.inr ⟨h1, h2⟩) with hL | hR <;> [exact hneL (hL ▸ hx); exact hneR (hR ▸ hx)]
  · exact G_p.no_loop d' (h1.trans h2.symm)

set_option maxHeartbeats 4000000 in
/-- Helper: in `PhysPlane` with `P = 6` (`a0, a1, a2, b0, b1, b2` all `deg 7`, `a0~b0,b1,b2`, `a1~b0,b1`, `a2~b2`),
NO regular vertex `w` (`deg 6`) forms a chordless 5-cycle `[a0, b0, a1, w, b2]`! -/
lemma no_C5_321_222 (G_p : PhysPlane D V) (hP6 : G_p.toPlaneTri.totalP = 6)
    {a0 a1 a2 b0 b1 b2 w : V}
    (hnod : ([a0, a1, a2, b0, b1, b2] : List V).Nodup)
    (hdeg7 : G_p.deg a0 = 7 ∧ G_p.deg a1 = 7 ∧ G_p.deg a2 = 7 ∧
      G_p.deg b0 = 7 ∧ G_p.deg b1 = 7 ∧ G_p.deg b2 = 7)
    (hw6 : G_p.deg w = 6)
    (hPeq : G_p.posVerts = {a0, a1, a2, b0, b1, b2})
    (hno_a01 : ¬ G_p.toPlaneTri.adj a0 a1) (hno_a02 : ¬ G_p.toPlaneTri.adj a0 a2)
    (hno_a12 : ¬ G_p.toPlaneTri.adj a1 a2) (hno_b01 : ¬ G_p.toPlaneTri.adj b0 b1)
    (hno_b02 : ¬ G_p.toPlaneTri.adj b0 b2) (hno_b12 : ¬ G_p.toPlaneTri.adj b1 b2)
    (hno12 : ¬ G_p.toPlaneTri.adj a1 b2) (hno20 : ¬ G_p.toPlaneTri.adj a2 b0) (hno21 : ¬ G_p.toPlaneTri.adj a2 b1)
    (hno_wa0 : ¬ G_p.toPlaneTri.adj w a0) (hno_wb0 : ¬ G_p.toPlaneTri.adj w b0)
    (he00 : G_p.toPlaneTri.adj a0 b0) (he01 : G_p.toPlaneTri.adj a0 b1) (he02 : G_p.toPlaneTri.adj a0 b2)
    (he10 : G_p.toPlaneTri.adj a1 b0) (he11 : G_p.toPlaneTri.adj a1 b1) (he22 : G_p.toPlaneTri.adj a2 b2)
    (hwa1 : G_p.toPlaneTri.adj w a1) (hwb2 : G_p.toPlaneTri.adj w b2) : False := by
  have hne := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hne
  have ha01 : a0 ≠ a1 := by tauto
  have ha02 : a0 ≠ a2 := by tauto
  have ha12 : a1 ≠ a2 := by tauto
  have hb01 : b0 ≠ b1 := by tauto
  have hb02 : b0 ≠ b2 := by tauto
  have hb12 : b1 ≠ b2 := by tauto
  have ha0b0 : a0 ≠ b0 := by tauto
  have ha0b1 : a0 ≠ b1 := by tauto
  have ha0b2 : a0 ≠ b2 := by tauto
  have ha1b0 : a1 ≠ b0 := by tauto
  have ha1b1 : a1 ≠ b1 := by tauto
  have ha1b2 : a1 ≠ b2 := by tauto
  have ha2b0 : a2 ≠ b0 := by tauto
  have ha2b1 : a2 ≠ b1 := by tauto
  have ha2b2 : a2 ≠ b2 := by tauto
  have hw_notP : w ∉ G_p.posVerts := fun h => by
    rw [hPeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hwa0_ne : w ≠ a0 := fun h => by subst h; omega
  have hwa1_ne : w ≠ a1 := fun h => by subst h; omega
  have hwa2_ne : w ≠ a2 := fun h => by subst h; omega
  have hwb0_ne : w ≠ b0 := fun h => by subst h; omega
  have hwb1_ne : w ≠ b1 := fun h => by subst h; omega
  have hwb2_ne : w ≠ b2 := fun h => by subst h; omega
  let C : List V := [a0, b0, a1, w, b2]
  have hC_nod : C.Nodup := by
    simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by simp [ha0b0, ha01, hwa0_ne.symm, ha0b2],
      by simp [ha1b0.symm, hwb0_ne.symm, hb02],
      by simp [hwa1_ne.symm, ha1b2],
      by simp [hwb2_ne], by simp⟩
  have hC_adj : ∀ i : Fin C.length, G_p.toPlaneTri.adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by simp [C]))) := by
    intro ⟨k, hk⟩; have : k < 5 := hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact he00
    · exact G_p.toPlaneTri.adj_symm he10
    · exact G_p.toPlaneTri.adj_symm hwa1
    · exact hwb2
    · simp only [C, List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm he02
  have hC_nc : ∀ i j : Fin C.length,
      (i.val + 1) % C.length ≠ j.val → (j.val + 1) % C.length ≠ i.val → ¬ G_p.toPlaneTri.adj C[i] C[j] := by
    intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
    have hk5 : k < 5 := hk; have hl5 : l < 5 := hl
    have h1' : (k + 1) % 5 ≠ l := h1; have h2' : (l + 1) % 5 ≠ k := h2
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
      | exact absurd rfl h1' | exact absurd rfl h2'
      | exact hno_a01 | exact fun h => hno_a01 (G_p.toPlaneTri.adj_symm h)
      | exact hno_wa0 | exact fun h => hno_wa0 (G_p.toPlaneTri.adj_symm h)
      | exact hno_wb0 | exact fun h => hno_wb0 (G_p.toPlaneTri.adj_symm h)
      | exact hno_b02 | exact fun h => hno_b02 (G_p.toPlaneTri.adj_symm h)
      | exact hno12 | exact fun h => hno12 (G_p.toPlaneTri.adj_symm h)
  have hC : G_p.toPlaneTri.isChordless C := ⟨by simp [C], hC_nod, hC_adj, hC_nc⟩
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
    obtain ⟨i, j, hadj, h1, h2⟩ := ht0 h0 (by simp [C]); exact hC_nc i j h1 h2 hadj
  have hlt3 : intV.card < 3 := by by_contra hge; push Not at hge; have := ht3 hge; omega
  have ha2_notC : a2 ∉ C.toFinset := by simp [C, ha02.symm, ha2b0, ha12.symm, hwa2_ne.symm, ha2b2]
  have hb1_notC : b1 ∉ C.toFinset := by simp [C, ha0b1.symm, hb01.symm, ha1b1.symm, hwb1_ne.symm, hb12]
  rcases (by omega : intV.card = 1 ∨ intV.card = 2) with hc1 | hc2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    have hei0 := ht1 (Finset.card_singleton u)
    simp only [Finset.sum_singleton, Finset.card_singleton, hei0] at heuler
    have hu5 : G_p.deg u = 5 := by have : C.length = 5 := rfl; rw [this] at heuler; omega
    have hu_adj : ∀ v ∈ C.toFinset, G_p.toPlaneTri.adj u v := hwheel (Finset.card_singleton u) u (Finset.mem_singleton_self u)
    have hno_ua2 : ¬ G_p.toPlaneTri.adj u a2 := fun h => by
      rcases hclosed u (Finset.mem_singleton_self u) a2 h with h1 | h2
      · have h2u : a2 = u := Finset.mem_singleton.mp h1; have := hdeg7.2.2.1; rw [h2u] at this; omega
      · exact ha2_notC h2
    have hno_ub1 : ¬ G_p.toPlaneTri.adj u b1 := fun h => by
      rcases hclosed u (Finset.mem_singleton_self u) b1 h with h1 | h2
      · have h1u : b1 = u := Finset.mem_singleton.mp h1; have := hdeg7.2.2.2.2.1; rw [h1u] at this; omega
      · exact hb1_notC h2
    let X : Finset V := insert u (insert w G_p.posVerts)
    let Eu' : Finset (Sym2 V) := {s(a0, b1), s(a1, b1), s(a2, b2)}
    have hX_mem : u ∈ X ∧ w ∈ X ∧ a0 ∈ X ∧ a1 ∈ X ∧ a2 ∈ X ∧ b0 ∈ X ∧ b1 ∈ X ∧ b2 ∈ X := by
      simp [X, hPeq]
    have hbin := G_p.lemma_binary_edges X Eu' fun d' hd' => by
      rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
      have htri_kill : ∀ {x y z : V}, x ∈ X → y ∈ X → z ∈ X →
          G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → G_p.toPlaneTri.adj x z →
          (G_p.T.vert d' = x ∨ G_p.T.vert d' = y ∨ G_p.T.vert d' = z) →
          (G_p.T.head d' = x ∨ G_p.T.head d' = y ∨ G_p.T.head d' = z) → False :=
        fun hx hy hz h1 h2 h3 hv hh => no_unsupp_tri3 G_p hx hy hz h1 h2 h3 hv hh hneL hneR
      have hno_u_edge : ∀ {y : V}, G_p.T.vert d' = u ∧ G_p.T.head d' = y ∨ G_p.T.vert d' = y ∧ G_p.T.head d' = u →
          y = w ∨ y = a0 ∨ y = a1 ∨ y = a2 ∨ y = b0 ∨ y = b1 ∨ y = b2 → False := by
        intro y hinc hy
        have huy : G_p.toPlaneTri.adj u y := by
          rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨d', h1, h2⟩
          · exact G_p.toPlaneTri.adj_symm ⟨d', h1, h2⟩
        have hpos_d : ∀ {p q : V}, (G_p.T.vert d' = u ∧ G_p.T.head d' = p ∨ G_p.T.vert d' = p ∧ G_p.T.head d' = u) →
            p ∈ X → q ∈ X → G_p.toPlaneTri.adj u p → G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj u q → False := by
          intro p q h' hp hq hup hpq huq
          rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact htri_kill hX_mem.1 hp hq hup hpq huq (Or.inl h1) (Or.inr (Or.inl h2))
          · exact htri_kill hX_mem.1 hp hq hup hpq huq (Or.inr (Or.inl h1)) (Or.inl h2)
        rcases hy with hy | hy | hy | hy | hy | hy | hy
        · rw [hy] at hinc; exact hpos_d hinc hX_mem.2.1 hX_mem.2.2.2.1 (hu_adj w (by simp [C])) hwa1 (hu_adj a1 (by simp [C]))
        · rw [hy] at hinc; exact hpos_d hinc hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 (hu_adj a0 (by simp [C])) he00 (hu_adj b0 (by simp [C]))
        · rw [hy] at hinc; exact hpos_d hinc hX_mem.2.2.2.1 hX_mem.2.2.2.2.2.1 (hu_adj a1 (by simp [C])) he10 (hu_adj b0 (by simp [C]))
        · rw [hy] at huy; exact hno_ua2 huy
        · rw [hy] at hinc; exact hpos_d hinc hX_mem.2.2.2.2.2.1 hX_mem.2.2.2.1 (hu_adj b0 (by simp [C])) (G_p.toPlaneTri.adj_symm he10) (hu_adj a1 (by simp [C]))
        · rw [hy] at huy; exact hno_ub1 huy
        · rw [hy] at hinc; exact hpos_d hinc hX_mem.2.2.2.2.2.2.2 hX_mem.2.1 (hu_adj b2 (by simp [C])) (G_p.toPlaneTri.adj_symm hwb2) (hu_adj w (by simp [C]))
      simp only [X, hPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
      have hbad_adj : ∀ {x y : V}, G_p.T.vert d' = x → G_p.T.head d' = y → G_p.toPlaneTri.adj x y :=
        fun h1 h2 => ⟨d', h1, h2⟩
      rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
      all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
      all_goals try exact (hno_u_edge (Or.inl ⟨h1, h2⟩) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))).elim
      all_goals try exact (hno_u_edge (Or.inr ⟨h1, h2⟩) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))).elim
      all_goals try exact (htri_kill hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 (hu_adj a0 (by simp [C])) he00 (hu_adj b0 (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.1 hX_mem.2.2.2.2.2.1 hX_mem.2.2.2.1 (hu_adj b0 (by simp [C])) (G_p.toPlaneTri.adj_symm he10) (hu_adj a1 (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.1 hX_mem.2.2.2.1 hX_mem.2.1 (hu_adj a1 (by simp [C])) (G_p.toPlaneTri.adj_symm hwa1) (hu_adj w (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.2.2.2 (hu_adj w (by simp [C])) hwb2 (hu_adj b2 (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.1 hX_mem.2.2.2.2.2.2.2 hX_mem.2.2.1 (hu_adj b2 (by simp [C])) (G_p.toPlaneTri.adj_symm he02) (hu_adj a0 (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      -- Remaining pairs among `{w, a0, a1, a2, b0, b1, b2}`:
      all_goals try exact (hno_wa0 (hbad_adj h1 h2)).elim
      all_goals try exact (hno_wa0 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno_wb0 (hbad_adj h1 h2)).elim
      all_goals try exact (hno_wb0 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno_a01 (hbad_adj h1 h2)).elim
      all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno_a02 (hbad_adj h1 h2)).elim
      all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno_a12 (hbad_adj h1 h2)).elim
      all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno_b01 (hbad_adj h1 h2)).elim
      all_goals try exact (hno_b01 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno_b02 (hbad_adj h1 h2)).elim
      all_goals try exact (hno_b02 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno_b12 (hbad_adj h1 h2)).elim
      all_goals try exact (hno_b12 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno12 (hbad_adj h1 h2)).elim
      all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno20 (hbad_adj h1 h2)).elim
      all_goals try exact (hno20 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      all_goals try exact (hno21 (hbad_adj h1 h2)).elim
      all_goals try exact (hno21 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2))).elim
      -- Triangles involving `u` or `w`:
      all_goals try exact (htri_kill hX_mem.2.1 hX_mem.2.2.2.1 hX_mem.1 hwa1 (G_p.toPlaneTri.adj_symm (hu_adj a1 (by simp [C]))) (hu_adj w (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.2.1 hX_mem.2.2.2.2.2.2.2 hX_mem.1 hwb2 (G_p.toPlaneTri.adj_symm (hu_adj b2 (by simp [C]))) (hu_adj w (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 hX_mem.1 he00 (G_p.toPlaneTri.adj_symm (hu_adj b0 (by simp [C]))) (hu_adj a0 (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.2.2.1 hX_mem.2.2.2.2.2.2.2 hX_mem.1 he02 (G_p.toPlaneTri.adj_symm (hu_adj b2 (by simp [C]))) (hu_adj a0 (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.2.2.2.1 hX_mem.2.2.2.2.2.1 hX_mem.1 he10 (G_p.toPlaneTri.adj_symm (hu_adj b0 (by simp [C]))) (hu_adj a1 (by simp [C])) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.2.1 hX_mem.2.2.2.2.1 hX_mem.2.2.2.2.2.2.2 (hbad_adj h1 h2) he22 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.2.1 hX_mem.2.2.2.2.1 hX_mem.2.2.2.2.2.2.2 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2)) he22 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.2.1 hX_mem.2.2.2.2.2.2.1 hX_mem.2.2.2.1 (hbad_adj h1 h2) (G_p.toPlaneTri.adj_symm he11) hwa1 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals try exact (htri_kill hX_mem.2.1 hX_mem.2.2.2.2.2.2.1 hX_mem.2.2.2.1 (G_p.toPlaneTri.adj_symm (hbad_adj h1 h2)) (G_p.toPlaneTri.adj_symm he11) hwa1 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
      all_goals (rw [h1, h2]; simp [Eu', Sym2.eq_swap])
    have hu_not_wP : u ∉ insert w G_p.posVerts := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => by subst h; omega, fun h => by
        rw [hPeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩
    have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 5 := by
      dsimp only [X]
      rw [Finset.sum_insert hu_not_wP, Finset.sum_insert hw_notP, G_p.sum_defc_posVerts_eq_totalP, hP6]
      unfold PlaneTri.defc; rw [hu5, hw6]; norm_num
    have hEu_le : Eu'.card ≤ 3 := by
      dsimp only [Eu']
      calc ({s(a0, b1), s(a1, b1), s(a2, b2)} : Finset (Sym2 V)).card
          ≤ ({s(a1, b1), s(a2, b2)} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({s(a2, b2)} : Finset (Sym2 V)).card + 1 + 1 := by linarith [Finset.card_insert_le s(a1, b1) {s(a2, b2)}]
        _ = 3 := by simp
    omega
  · have ⟨hle1, hex_adj⟩ := ht2 hc2
    have hei1 : e_i = 1 := by omega
    obtain ⟨u, hu, w', hw', huw_ne, huw_adj⟩ := hex_adj hei1
    have hpair : intV = {u, w'} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huw_ne, hc2]
    rw [hpair, Finset.sum_pair huw_ne, Finset.card_pair huw_ne, hei1] at heuler
    have hdu := G_p.deg_ge_four u; have hdw := G_p.deg_ge_four w'
    have hswap : ∃ u' w'' : V, u' ∈ intV ∧ w'' ∈ intV ∧ u' ≠ w'' ∧ G_p.deg u' = 4 ∧ G_p.deg w'' = 5 := by
      have hlen : C.length = 5 := rfl; rw [hlen] at heuler
      rcases (by omega : (G_p.deg u = 4 ∧ G_p.deg w' = 5) ∨ (G_p.deg u = 5 ∧ G_p.deg w' = 4)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u, w', hu, hw', huw_ne, h1, h2⟩
      · exact ⟨w', u, hw', hu, huw_ne.symm, h2, h1⟩
    obtain ⟨u', w'', hu', hw'', hu'w'', hu'4, hw''5⟩ := hswap
    have hpair' : intV = {u', w''} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hu'w'', hc2]
    have hno_u'a2 : ¬ G_p.toPlaneTri.adj u' a2 := fun h => by
      rcases hclosed u' hu' a2 h with h1 | h2
      · rw [hpair'] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl <;> omega
      · exact ha2_notC h2
    have hno_u'b1 : ¬ G_p.toPlaneTri.adj u' b1 := fun h => by
      rcases hclosed u' hu' b1 h with h1 | h2
      · rw [hpair'] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl <;> omega
      · exact hb1_notC h2
    exact G_p.deg4_disj_two_pos_impossible (by omega : 6 < G_p.deg a2) (by omega : 6 < G_p.deg b1)
      ha2b1 hno21 hu'4 hno_u'a2 hno_u'b1

set_option maxHeartbeats 4000000 in
/-- Helper: `P = 6` bipartite `(3, 2, 1)` vs `(2, 2, 2)` is impossible (3-edge critical matching + `shared_deg5_kill_of_edges_le`). -/
lemma no_P6_bip_321_222 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri)
    (hP6 : G_p.toPlaneTri.totalP = 6)
    {a0 a1 a2 b0 b1 b2 : V}
    (hnod : ([a0, a1, a2, b0, b1, b2] : List V).Nodup)
    (hdeg7 : G_p.deg a0 = 7 ∧ G_p.deg a1 = 7 ∧ G_p.deg a2 = 7 ∧
      G_p.deg b0 = 7 ∧ G_p.deg b1 = 7 ∧ G_p.deg b2 = 7)
    (hPeq : G_p.posVerts = {a0, a1, a2, b0, b1, b2})
    (hno_a01 : ¬ G_p.toPlaneTri.adj a0 a1) (hno_a02 : ¬ G_p.toPlaneTri.adj a0 a2)
    (hno_a12 : ¬ G_p.toPlaneTri.adj a1 a2) (hno_b01 : ¬ G_p.toPlaneTri.adj b0 b1)
    (hno_b02 : ¬ G_p.toPlaneTri.adj b0 b2) (hno_b12 : ¬ G_p.toPlaneTri.adj b1 b2)
    (hno12 : ¬ G_p.toPlaneTri.adj a1 b2) (hno20 : ¬ G_p.toPlaneTri.adj a2 b0) (hno21 : ¬ G_p.toPlaneTri.adj a2 b1)
    (he00 : G_p.toPlaneTri.adj a0 b0) (he01 : G_p.toPlaneTri.adj a0 b1) (he02 : G_p.toPlaneTri.adj a0 b2)
    (he10 : G_p.toPlaneTri.adj a1 b0) (he11 : G_p.toPlaneTri.adj a1 b1) (he22 : G_p.toPlaneTri.adj a2 b2) :
    False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hne := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hne
  have ha01 : a0 ≠ a1 := by tauto
  have ha02 : a0 ≠ a2 := by tauto
  have ha12 : a1 ≠ a2 := by tauto
  have hb01 : b0 ≠ b1 := by tauto
  have hb02 : b0 ≠ b2 := by tauto
  have hb12 : b1 ≠ b2 := by tauto
  have ha0b0 : a0 ≠ b0 := by tauto
  have ha0b1 : a0 ≠ b1 := by tauto
  have ha0b2 : a0 ≠ b2 := by tauto
  have ha1b0 : a1 ≠ b0 := by tauto
  have ha1b1 : a1 ≠ b1 := by tauto
  have ha1b2 : a1 ≠ b2 := by tauto
  have ha2b0 : a2 ≠ b0 := by tauto
  have ha2b1 : a2 ≠ b1 := by tauto
  have ha2b2 : a2 ≠ b2 := by tauto
  have hpos_all : 6 < G_p.deg a0 ∧ 6 < G_p.deg a1 ∧ 6 < G_p.deg a2 ∧
      6 < G_p.deg b0 ∧ 6 < G_p.deg b1 ∧ 6 < G_p.deg b2 := by omega
  have hnot_in_P : ∀ w : V, G_p.deg w = 6 → w ∉ G_p.posVerts := fun w hw h => by
    rw [hPeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hE_eq6 : (inducedEdges G_p.toPlaneTri G_p.posVerts).card ≤ 6 := by
    let E6 : Finset (Sym2 V) := {s(a0, b0), s(a0, b1), s(a0, b2), s(a1, b0), s(a1, b1), s(a2, b2)}
    have hsub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆ E6 := fun e he => by
      rcases (mem_inducedEdges_iff _ _).mp he with ⟨x, hx, y, hy, hxy, hadj, rfl⟩
      rw [hPeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      all_goals try exact (hno_a01 hadj).elim
      all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals try exact (hno_a02 hadj).elim
      all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals try exact (hno_a12 hadj).elim
      all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals try exact (hno_b01 hadj).elim
      all_goals try exact (hno_b01 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals try exact (hno_b02 hadj).elim
      all_goals try exact (hno_b02 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals try exact (hno_b12 hadj).elim
      all_goals try exact (hno_b12 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals try exact (hno12 hadj).elim
      all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals try exact (hno20 hadj).elim
      all_goals try exact (hno20 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals try exact (hno21 hadj).elim
      all_goals try exact (hno21 (G_p.toPlaneTri.adj_symm hadj)).elim
      all_goals simp [E6, Sym2.eq_swap]
    have hc : E6.card ≤ 6 := by
      dsimp only [E6]
      exact Finset.card_le_six.trans (by norm_num)
    exact le_trans (Finset.card_le_card hsub) hc
  -- Helper to extract a regular witness (`deg = 6`) for a non-critical positive edge.
  have hget_wit : ∀ {x y : V}, 6 < G_p.deg x → 6 < G_p.deg y → G_p.toPlaneTri.adj x y →
      ¬ G_p.isCriticalEdge x y →
      ∃ w : V, G_p.deg w = 6 ∧ G_p.toPlaneTri.adj w x ∧ G_p.toPlaneTri.adj w y := by
    intro x y hx hy hxy hnc
    rcases hxy with ⟨d, h1, h2⟩
    have hnot_both : ¬ (G_p.deg (G_p.toPlaneTri.oppLeft d) < 6 ∧ G_p.deg (G_p.toPlaneTri.oppRight d) < 6) :=
      fun ⟨hl, hr⟩ => hnc ⟨d, h1, h2, hx, hy, hl, hr⟩
    have hle6 : ∀ z : V, (G_p.toPlaneTri.adj x z ∧ G_p.toPlaneTri.adj y z) → G_p.deg z ≤ 6 := fun z ⟨hxz, hyz⟩ => by
      by_contra hgt; push Not at hgt
      exact (G_p.cor_bounds.2.2.2 hP4).2.2 x y z (by unfold PlaneTri.defc; omega)
        (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
        ⟨d, h1, h2⟩ hyz (G_p.toPlaneTri.adj_symm hxz)
    by_cases hl : 6 ≤ G_p.deg (G_p.toPlaneTri.oppLeft d)
    · have hax : G_p.toPlaneTri.adj x (G_p.toPlaneTri.oppLeft d) := h1 ▸ G_p.toPlaneTri.adj_vert_oppLeft d
      have hay : G_p.toPlaneTri.adj y (G_p.toPlaneTri.oppLeft d) := h2 ▸ G_p.toPlaneTri.adj_head_oppLeft d
      exact ⟨_, le_antisymm (hle6 _ ⟨hax, hay⟩) hl, G_p.toPlaneTri.adj_symm hax, G_p.toPlaneTri.adj_symm hay⟩
    · have hr : 6 ≤ G_p.deg (G_p.toPlaneTri.oppRight d) := by omega
      have hax : G_p.toPlaneTri.adj x (G_p.toPlaneTri.oppRight d) := h1 ▸ G_p.toPlaneTri.adj_vert_oppRight d
      have hay : G_p.toPlaneTri.adj y (G_p.toPlaneTri.oppRight d) := h2 ▸ G_p.toPlaneTri.adj_head_oppRight d
      exact ⟨_, le_antisymm (hle6 _ ⟨hax, hay⟩) hr, G_p.toPlaneTri.adj_symm hax, G_p.toPlaneTri.adj_symm hay⟩
  -- Helper: a chordless 4-cycle `[x0, x1, x2, x3]` whose complement in `posVerts` contains two nonadj vertices is impossible.
  have hkill_c4 : ∀ {x0 x1 x2 x3 p q : V},
      ([x0, x1, x2, x3] : List V).Nodup →
      G_p.toPlaneTri.adj x0 x1 → G_p.toPlaneTri.adj x1 x2 →
      G_p.toPlaneTri.adj x2 x3 → G_p.toPlaneTri.adj x3 x0 →
      ¬ G_p.toPlaneTri.adj x0 x2 → ¬ G_p.toPlaneTri.adj x1 x3 →
      6 < G_p.deg p → 6 < G_p.deg q → p ≠ q → ¬ G_p.toPlaneTri.adj p q →
      p ∉ ([x0, x1, x2, x3] : List V).toFinset → q ∉ ([x0, x1, x2, x3] : List V).toFinset → False := by
    intro x0 x1 x2 x3 p q hcnod h01 h12 h23 h30 hno02 hno13 hp hq hpq hnopq hp_out hq_out
    let C4 : List V := [x0, x1, x2, x3]
    have hC4 : G_p.toPlaneTri.isChordless C4 := by
      refine ⟨by simp [C4], hcnod, ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact h01
        · exact h12
        · exact h23
        · simp only [C4, List.length_cons, List.length_nil]; exact h30
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
          | exact absurd rfl h1' | exact absurd rfl h2'
          | exact hno02 | exact fun h => hno02 (G_p.toPlaneTri.adj_symm h)
          | exact hno13 | exact fun h => hno13 (G_p.toPlaneTri.adj_symm h)
    obtain ⟨u, _, hu4, _, hu_only⟩ := (G_p.lemma_cycles_4_5 hC4).1 rfl
    exact G_p.deg4_disj_two_pos_impossible hp hq hpq hnopq hu4
      (fun h => hp_out (hu_only p h)) (fun h => hq_out (hu_only q h))
  -- Step 1: `a2-b2` is critical!
  have hcr_22 : G_p.isCriticalEdge a2 b2 := by
    by_contra hnc
    obtain ⟨w, hw6, hwa2, hwb2⟩ := hget_wit hpos_all.2.2.1 hpos_all.2.2.2.2.2 he22 hnc
    have hw_notP := hnot_in_P w hw6
    have hw_ne : w ≠ a0 ∧ w ≠ a1 ∧ w ≠ a2 ∧ w ≠ b0 ∧ w ≠ b1 ∧ w ≠ b2 := by
      refine ⟨fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega,
        fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega⟩
    have hwa0n : w ≠ a0 := hw_ne.1
    have hwa1n : w ≠ a1 := hw_ne.2.1
    have hwa2n : w ≠ a2 := hw_ne.2.2.1
    have hwb0n : w ≠ b0 := hw_ne.2.2.2.1
    have hwb1n : w ≠ b1 := hw_ne.2.2.2.2.1
    have hwb2n : w ≠ b2 := hw_ne.2.2.2.2.2
    let X : Finset V := insert w G_p.posVerts
    have hX_mem : w ∈ X ∧ a0 ∈ X ∧ a1 ∈ X ∧ a2 ∈ X ∧ b0 ∈ X ∧ b1 ∈ X ∧ b2 ∈ X := by simp [X, hPeq]
    have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 6 := by
      dsimp only [X]; rw [Finset.sum_insert hw_notP, G_p.sum_defc_posVerts_eq_totalP, hP6]
      unfold PlaneTri.defc; rw [hw6]; norm_num
    -- Helper: if `w` is not adj to `a0, a1, b0, b1`, then `|Eu| ≤ 5` → contradiction!
    have hkill_w_none : ¬ G_p.toPlaneTri.adj w a0 → ¬ G_p.toPlaneTri.adj w a1 →
        ¬ G_p.toPlaneTri.adj w b0 → ¬ G_p.toPlaneTri.adj w b1 → False := fun hna0 hna1 hnb0 hnb1 => by
      let Eu : Finset (Sym2 V) := {s(a0, b0), s(a0, b1), s(a0, b2), s(a1, b0), s(a1, b1)}
      have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
        rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
        have hbad : ∀ {x y : V}, G_p.T.vert d' = x → G_p.T.head d' = y → G_p.toPlaneTri.adj x y := fun h1 h2 => ⟨d', h1, h2⟩
        simp only [X, hPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
        rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
        all_goals try exact (no_unsupp_tri3 G_p hX_mem.1 hX_mem.2.2.2.1 hX_mem.2.2.2.2.2.2 hwa2 he22 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2))) hneL hneR).elim
        all_goals try exact (hna0 (hbad h1 h2)).elim
        all_goals try exact (hna0 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hna1 (hbad h1 h2)).elim
        all_goals try exact (hna1 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hnb0 (hbad h1 h2)).elim
        all_goals try exact (hnb0 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hnb1 (hbad h1 h2)).elim
        all_goals try exact (hnb1 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_a01 (hbad h1 h2)).elim
        all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_a02 (hbad h1 h2)).elim
        all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_a12 (hbad h1 h2)).elim
        all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_b01 (hbad h1 h2)).elim
        all_goals try exact (hno_b01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_b02 (hbad h1 h2)).elim
        all_goals try exact (hno_b02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_b12 (hbad h1 h2)).elim
        all_goals try exact (hno_b12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno12 (hbad h1 h2)).elim
        all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno20 (hbad h1 h2)).elim
        all_goals try exact (hno20 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno21 (hbad h1 h2)).elim
        all_goals try exact (hno21 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals (rw [h1, h2]; simp [Eu, Sym2.eq_swap])
      have hEu_le : Eu.card ≤ 5 := by
        dsimp only [Eu]
        exact Finset.card_le_five.trans (by norm_num)
      omega
    by_cases hwa0 : G_p.toPlaneTri.adj w a0
    · by_cases hwb0 : G_p.toPlaneTri.adj w b0
      · let Eu : Finset (Sym2 V) :=
          (if G_p.toPlaneTri.adj w a1 then ∅ else {s(a1, b0)}) ∪
          (if G_p.toPlaneTri.adj w b1 then ∅ else {s(a0, b1)}) ∪ {s(a1, b1)}
        have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
          rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
          have hbad : ∀ {x y : V}, G_p.T.vert d' = x → G_p.T.head d' = y → G_p.toPlaneTri.adj x y := fun h1 h2 => ⟨d', h1, h2⟩
          have htk : ∀ {x y z : V}, x ∈ X → y ∈ X → z ∈ X →
              G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → G_p.toPlaneTri.adj x z →
              (G_p.T.vert d' = x ∨ G_p.T.vert d' = y ∨ G_p.T.vert d' = z) →
              (G_p.T.head d' = x ∨ G_p.T.head d' = y ∨ G_p.T.head d' = z) → False :=
            fun hx hy hz h1 h2 h3 hv hh => no_unsupp_tri3 G_p hx hy hz h1 h2 h3 hv hh hneL hneR
          simp only [X, hPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
          rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
          all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
          all_goals try exact (htk hX_mem.1 hX_mem.2.2.2.1 hX_mem.2.2.2.2.2.2 hwa2 he22 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
          all_goals try exact (htk hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.2.2 hwa0 he02 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
          all_goals try exact (htk hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.1 hwa0 he00 hwb0 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
          all_goals try exact (hno_a01 (hbad h1 h2)).elim
          all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals try exact (hno_a02 (hbad h1 h2)).elim
          all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals try exact (hno_a12 (hbad h1 h2)).elim
          all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals try exact (hno_b01 (hbad h1 h2)).elim
          all_goals try exact (hno_b01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals try exact (hno_b02 (hbad h1 h2)).elim
          all_goals try exact (hno_b02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals try exact (hno_b12 (hbad h1 h2)).elim
          all_goals try exact (hno_b12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals try exact (hno12 (hbad h1 h2)).elim
          all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals try exact (hno20 (hbad h1 h2)).elim
          all_goals try exact (hno20 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals try exact (hno21 (hbad h1 h2)).elim
          all_goals try exact (hno21 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
          all_goals first
            | (exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.1 (hbad h1 h2) he10 hwb0 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
            | (exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.1 (G_p.toPlaneTri.adj_symm (hbad h1 h2)) he10 hwb0 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
            | (exact (htk hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.2.1 hwa0 he01 (hbad h1 h2) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
            | (exact (htk hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.2.1 hwa0 he01 (G_p.toPlaneTri.adj_symm (hbad h1 h2)) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
            | (by_cases ha1w : G_p.toPlaneTri.adj w a1
               · exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.1 ha1w he10 hwb0 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
               · rw [h1, h2]; simp [Eu, ha1w, Sym2.eq_swap])
            | (by_cases hb1w : G_p.toPlaneTri.adj w b1
               · exact (htk hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.2.1 hwa0 he01 hb1w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
               · rw [h1, h2]; simp [Eu, hb1w, Sym2.eq_swap])
            | (rw [h1, h2]; simp [Eu, Sym2.eq_swap])
        have hEu_le : Eu.card ≤ 3 := by
          dsimp only [Eu]
          have e1 := Finset.card_union_le ((if G_p.toPlaneTri.adj w a1 then ∅ else {s(a1, b0)}) ∪ (if G_p.toPlaneTri.adj w b1 then ∅ else {s(a0, b1)})) {s(a1, b1)}
          have e2 := Finset.card_union_le (if G_p.toPlaneTri.adj w a1 then ∅ else ({s(a1, b0)} : Finset (Sym2 V))) (if G_p.toPlaneTri.adj w b1 then ∅ else {s(a0, b1)})
          have e3 := card_ite_le (G_p.toPlaneTri.adj w a1) s(a1, b0)
          have e4 := card_ite_le (G_p.toPlaneTri.adj w b1) s(a0, b1)
          have e5 : ({s(a1, b1)} : Finset (Sym2 V)).card = 1 := Finset.card_singleton _
          omega
        omega
      · by_cases hwb1 : G_p.toPlaneTri.adj w b1
        · let Eu : Finset (Sym2 V) :=
            (if G_p.toPlaneTri.adj w a1 then ∅ else {s(a1, b1)}) ∪ {s(a0, b0), s(a1, b0)}
          have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
            rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
            have hbad : ∀ {x y : V}, G_p.T.vert d' = x → G_p.T.head d' = y → G_p.toPlaneTri.adj x y := fun h1 h2 => ⟨d', h1, h2⟩
            have htk : ∀ {x y z : V}, x ∈ X → y ∈ X → z ∈ X →
                G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → G_p.toPlaneTri.adj x z →
                (G_p.T.vert d' = x ∨ G_p.T.vert d' = y ∨ G_p.T.vert d' = z) →
                (G_p.T.head d' = x ∨ G_p.T.head d' = y ∨ G_p.T.head d' = z) → False :=
              fun hx hy hz h1 h2 h3 hv hh => no_unsupp_tri3 G_p hx hy hz h1 h2 h3 hv hh hneL hneR
            simp only [X, hPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
            rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
            all_goals try exact (htk hX_mem.1 hX_mem.2.2.2.1 hX_mem.2.2.2.2.2.2 hwa2 he22 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.2.2 hwa0 he02 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.2.1 hwa0 he01 hwb1 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (hwb0 (hbad h1 h2)).elim
            all_goals try exact (hwb0 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a01 (hbad h1 h2)).elim
            all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a02 (hbad h1 h2)).elim
            all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a12 (hbad h1 h2)).elim
            all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_b01 (hbad h1 h2)).elim
            all_goals try exact (hno_b01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_b02 (hbad h1 h2)).elim
            all_goals try exact (hno_b02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_b12 (hbad h1 h2)).elim
            all_goals try exact (hno_b12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno12 (hbad h1 h2)).elim
            all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno20 (hbad h1 h2)).elim
            all_goals try exact (hno20 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno21 (hbad h1 h2)).elim
            all_goals try exact (hno21 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals first
              | (exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 (hbad h1 h2) he11 hwb1 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
              | (exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 (G_p.toPlaneTri.adj_symm (hbad h1 h2)) he11 hwb1 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
              | (by_cases ha1w : G_p.toPlaneTri.adj w a1
                 · exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 ha1w he11 hwb1 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
                 · rw [h1, h2]; simp [Eu, ha1w, Sym2.eq_swap])
              | (rw [h1, h2]; simp [Eu, Sym2.eq_swap])
          have hEu_le : Eu.card ≤ 3 := by
            dsimp only [Eu]
            have e1 := Finset.card_union_le (if G_p.toPlaneTri.adj w a1 then ∅ else ({s(a1, b1)} : Finset (Sym2 V))) {s(a0, b0), s(a1, b0)}
            have e3 := card_ite_le (G_p.toPlaneTri.adj w a1) s(a1, b1)
            have e5 : ({s(a0, b0), s(a1, b0)} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
            omega
          omega
        · by_cases hwa1 : G_p.toPlaneTri.adj w a1
          · exact hkill_c4 (by (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; (repeat' constructor); (all_goals (first | assumption | exact Ne.symm (by assumption)))))
              hwa1 he10 (G_p.toPlaneTri.adj_symm he00) (G_p.toPlaneTri.adj_symm hwa0)
              hwb0 (fun h => hno_a01 (G_p.toPlaneTri.adj_symm h)) hpos_all.2.2.2.2.1 hpos_all.2.2.2.2.2 hb12 hno_b12
              (by simp [hw_ne.2.2.2.2.1.symm, ha1b1.symm, hb01.symm, ha0b1.symm])
              (by simp [hw_ne.2.2.2.2.2.symm, ha1b2.symm, hb02.symm, ha0b2.symm])
          · let Eu : Finset (Sym2 V) := {s(a0, b0), s(a0, b1), s(a1, b0), s(a1, b1)}
            have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
              rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
              have hbad : ∀ {x y : V}, G_p.T.vert d' = x → G_p.T.head d' = y → G_p.toPlaneTri.adj x y := fun h1 h2 => ⟨d', h1, h2⟩
              have htk : ∀ {x y z : V}, x ∈ X → y ∈ X → z ∈ X →
                  G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → G_p.toPlaneTri.adj x z →
                  (G_p.T.vert d' = x ∨ G_p.T.vert d' = y ∨ G_p.T.vert d' = z) →
                  (G_p.T.head d' = x ∨ G_p.T.head d' = y ∨ G_p.T.head d' = z) → False :=
                fun hx hy hz h1 h2 h3 hv hh => no_unsupp_tri3 G_p hx hy hz h1 h2 h3 hv hh hneL hneR
              simp only [X, hPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
              rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
              all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
              all_goals try exact (htk hX_mem.1 hX_mem.2.2.2.1 hX_mem.2.2.2.2.2.2 hwa2 he22 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
              all_goals try exact (htk hX_mem.1 hX_mem.2.1 hX_mem.2.2.2.2.2.2 hwa0 he02 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
              all_goals try exact (hwa1 (hbad h1 h2)).elim
              all_goals try exact (hwa1 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hwb0 (hbad h1 h2)).elim
              all_goals try exact (hwb0 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hwb1 (hbad h1 h2)).elim
              all_goals try exact (hwb1 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno_a01 (hbad h1 h2)).elim
              all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno_a02 (hbad h1 h2)).elim
              all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno_a12 (hbad h1 h2)).elim
              all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno_b01 (hbad h1 h2)).elim
              all_goals try exact (hno_b01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno_b02 (hbad h1 h2)).elim
              all_goals try exact (hno_b02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno_b12 (hbad h1 h2)).elim
              all_goals try exact (hno_b12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno12 (hbad h1 h2)).elim
              all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno20 (hbad h1 h2)).elim
              all_goals try exact (hno20 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals try exact (hno21 (hbad h1 h2)).elim
              all_goals try exact (hno21 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
              all_goals (rw [h1, h2]; simp [Eu, Sym2.eq_swap])
            have hEu_le : Eu.card ≤ 4 := by
              dsimp only [Eu]
              exact Finset.card_le_four.trans (by norm_num)
            omega
    · by_cases hwa1 : G_p.toPlaneTri.adj w a1
      · by_cases hwb0 : G_p.toPlaneTri.adj w b0
        · let Eu : Finset (Sym2 V) :=
            (if G_p.toPlaneTri.adj w b1 then ∅ else {s(a1, b1)}) ∪ {s(a0, b0), s(a0, b1), s(a0, b2)}
          have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
            rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
            have hbad : ∀ {x y : V}, G_p.T.vert d' = x → G_p.T.head d' = y → G_p.toPlaneTri.adj x y := fun h1 h2 => ⟨d', h1, h2⟩
            have htk : ∀ {x y z : V}, x ∈ X → y ∈ X → z ∈ X →
                G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → G_p.toPlaneTri.adj x z →
                (G_p.T.vert d' = x ∨ G_p.T.vert d' = y ∨ G_p.T.vert d' = z) →
                (G_p.T.head d' = x ∨ G_p.T.head d' = y ∨ G_p.T.head d' = z) → False :=
              fun hx hy hz h1 h2 h3 hv hh => no_unsupp_tri3 G_p hx hy hz h1 h2 h3 hv hh hneL hneR
            simp only [X, hPeq, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
            rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
            all_goals try exact (htk hX_mem.1 hX_mem.2.2.2.1 hX_mem.2.2.2.2.2.2 hwa2 he22 hwb2 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.1 hwa1 he10 hwb0 (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (hwa0 (hbad h1 h2)).elim
            all_goals try exact (hwa0 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a01 (hbad h1 h2)).elim
            all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a02 (hbad h1 h2)).elim
            all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a12 (hbad h1 h2)).elim
            all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_b01 (hbad h1 h2)).elim
            all_goals try exact (hno_b01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_b02 (hbad h1 h2)).elim
            all_goals try exact (hno_b02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_b12 (hbad h1 h2)).elim
            all_goals try exact (hno_b12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno12 (hbad h1 h2)).elim
            all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno20 (hbad h1 h2)).elim
            all_goals try exact (hno20 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno21 (hbad h1 h2)).elim
            all_goals try exact (hno21 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals first
              | (exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 hwa1 he11 (hbad h1 h2) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
              | (exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 hwa1 he11 (G_p.toPlaneTri.adj_symm (hbad h1 h2)) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim)
              | (by_cases hb1w : G_p.toPlaneTri.adj w b1
                 · exact (htk hX_mem.1 hX_mem.2.2.1 hX_mem.2.2.2.2.2.1 hwa1 he11 hb1w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
                 · rw [h1, h2]; simp [Eu, hb1w, Sym2.eq_swap])
              | (rw [h1, h2]; simp [Eu, Sym2.eq_swap])
          have hEu_le : Eu.card ≤ 4 := by
            dsimp only [Eu]
            have e1 := Finset.card_union_le (if G_p.toPlaneTri.adj w b1 then ∅ else ({s(a1, b1)} : Finset (Sym2 V))) {s(a0, b0), s(a0, b1), s(a0, b2)}
            have e3 := card_ite_le (G_p.toPlaneTri.adj w b1) s(a1, b1)
            have e5 : ({s(a0, b0), s(a0, b1), s(a0, b2)} : Finset (Sym2 V)).card ≤ 3 := Finset.card_le_three
            omega
          omega
        · exact no_C5_321_222 G_p hP6 hnod hdeg7 hw6 hPeq hno_a01 hno_a02 hno_a12 hno_b01 hno_b02 hno_b12
            hno12 hno20 hno21 hwa0 hwb0 he00 he01 he02 he10 he11 he22 hwa1 hwb2
      · by_cases hwb0 : G_p.toPlaneTri.adj w b0
        · exact hkill_c4 (by (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; (repeat' constructor); (all_goals (first | assumption | exact Ne.symm (by assumption)))))
            he00 (G_p.toPlaneTri.adj_symm hwb0) hwb2 (G_p.toPlaneTri.adj_symm he02)
            (fun h => hwa0 (G_p.toPlaneTri.adj_symm h)) hno_b02
            hpos_all.2.1 hpos_all.2.2.1 ha12 hno_a12
            (by simp [ha01.symm, ha1b0, hw_ne.2.1.symm, ha1b2])
            (by simp [ha02.symm, ha2b0, hw_ne.2.2.1.symm, ha2b2])
        · by_cases hwb1 : G_p.toPlaneTri.adj w b1
          · exact hkill_c4 (by (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; (repeat' constructor); (all_goals (first | assumption | exact Ne.symm (by assumption)))))
              he01 (G_p.toPlaneTri.adj_symm hwb1) hwb2 (G_p.toPlaneTri.adj_symm he02)
              (fun h => hwa0 (G_p.toPlaneTri.adj_symm h)) hno_b12
              hpos_all.2.1 hpos_all.2.2.1 ha12 hno_a12
              (by simp [ha01.symm, ha1b1, hw_ne.2.1.symm, ha1b2])
              (by simp [ha02.symm, ha2b1, hw_ne.2.2.1.symm, ha2b2])
          · exact hkill_w_none hwa0 hwa1 hwb0 hwb1
  -- Step 2: `b_side_has_crit` (symmetric in `(b0, b1)`).
  have hb_side : ∀ {x y : V},
      (x = b0 ∧ y = b1 ∨ x = b1 ∧ y = b0) →
      G_p.isCriticalEdge a0 x ∨ G_p.isCriticalEdge a1 x := by
    intro x y hxy_eq
    have hx_pos : 6 < G_p.deg x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hy_pos : 6 < G_p.deg y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hxy_ne : x ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb01; exact hb01.symm
    have hxb2_ne : x ≠ b2 := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb02; exact hb12
    have hyb2_ne : y ≠ b2 := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb12; exact hb02
    have hno_xy : ¬ G_p.toPlaneTri.adj x y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno_b01; exact fun h => hno_b01 (G_p.toPlaneTri.adj_symm h)
    have hno_xb2 : ¬ G_p.toPlaneTri.adj x b2 := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno_b02; exact hno_b12
    have hno_yb2 : ¬ G_p.toPlaneTri.adj y b2 := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno_b12; exact hno_b02
    have hno_a2x : ¬ G_p.toPlaneTri.adj a2 x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno20; exact hno21
    have hno_a2y : ¬ G_p.toPlaneTri.adj a2 y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno21; exact hno20
    have ha0x : G_p.toPlaneTri.adj a0 x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he00; exact he01
    have ha0y : G_p.toPlaneTri.adj a0 y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he01; exact he00
    have ha1x : G_p.toPlaneTri.adj a1 x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he10; exact he11
    have ha1y : G_p.toPlaneTri.adj a1 y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he11; exact he10
    have ha0x_ne : a0 ≠ x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha0b0; exact ha0b1
    have ha0y_ne : a0 ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha0b1; exact ha0b0
    have ha1x_ne : a1 ≠ x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha1b0; exact ha1b1
    have ha1y_ne : a1 ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha1b1; exact ha1b0
    have ha2x_ne : a2 ≠ x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha2b0; exact ha2b1
    have ha2y_ne : a2 ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha2b1; exact ha2b0
    have hPeq' : G_p.posVerts = {a0, a1, a2, x, y, b2} := by
      rw [hPeq]; ext v; rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto)
    by_contra hnone; push Not at hnone
    obtain ⟨w0, hw0_6, hw0a0, hw0x⟩ := hget_wit hpos_all.1 hx_pos ha0x hnone.1
    obtain ⟨w1, hw1_6, hw1a1, hw1x⟩ := hget_wit hpos_all.2.1 hx_pos ha1x hnone.2
    have hw0_notP := hnot_in_P w0 hw0_6
    have hw1_notP := hnot_in_P w1 hw1_6
    have hw0_ne : w0 ≠ a0 ∧ w0 ≠ a1 ∧ w0 ≠ a2 ∧ w0 ≠ x ∧ w0 ≠ y ∧ w0 ≠ b2 :=
      ⟨fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega,
       fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega⟩
    have hw1_ne : w1 ≠ a0 ∧ w1 ≠ a1 ∧ w1 ≠ a2 ∧ w1 ≠ x ∧ w1 ≠ y ∧ w1 ≠ b2 :=
      ⟨fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega,
       fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega⟩
    have hno_w0_a2 : ¬ G_p.toPlaneTri.adj w0 b2 → ¬ G_p.toPlaneTri.adj w0 a2 := fun hnb2 ha2 =>
      hkill_c4 (by simp [hw0_ne.1, hw0_ne.2.2.2.2.2, hw0_ne.2.2.1, ha0b2, ha02, ha2b2.symm])
        hw0a0 he02 (G_p.toPlaneTri.adj_symm he22) (G_p.toPlaneTri.adj_symm ha2)
        hnb2 hno_a02 hx_pos hy_pos hxy_ne hno_xy
        (by simp [hw0_ne.2.2.2.1.symm, ha0x_ne.symm, hxb2_ne, ha2x_ne.symm])
        (by simp [hw0_ne.2.2.2.2.1.symm, ha0y_ne.symm, hyb2_ne, ha2y_ne.symm])
    have hno_w1_b2 : ¬ G_p.toPlaneTri.adj w1 a0 → ¬ G_p.toPlaneTri.adj w1 b2 := fun hna0 hb2 =>
      hkill_c4 (by simp [hw1_ne.2.2.2.1, hw1_ne.1, hw1_ne.2.2.2.2.2, ha0x_ne.symm, hxb2_ne, ha0b2])
        hw1x (G_p.toPlaneTri.adj_symm ha0x) he02 (G_p.toPlaneTri.adj_symm hb2)
        hna0 hno_xb2 hpos_all.2.2.1 hy_pos ha2y_ne hno_a2y
        (by simp [hw1_ne.2.2.1.symm, ha2x_ne, ha02.symm, ha2b2])
        (by simp [hw1_ne.2.2.2.2.1.symm, hxy_ne.symm, ha0y_ne.symm, hyb2_ne])
    -- Helper: if a single regular vertex `w` is adj to `a0, a1, x`, contradiction!
    have hkill_common : ∀ w : V, G_p.deg w = 6 →
        G_p.toPlaneTri.adj w a0 → G_p.toPlaneTri.adj w a1 → G_p.toPlaneTri.adj w x → False := by
      intro w hw6 hwa0 hwa1 hwx
      have hw_notP := hnot_in_P w hw6
      have hw_ne : w ≠ a0 ∧ w ≠ a1 ∧ w ≠ a2 ∧ w ≠ x ∧ w ≠ y ∧ w ≠ b2 :=
        ⟨fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega,
         fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega⟩
      have hnow_a2 : ¬ G_p.toPlaneTri.adj w b2 → ¬ G_p.toPlaneTri.adj w a2 := fun hnb2 ha2 =>
        hkill_c4 (by simp [hw_ne.1, hw_ne.2.2.2.2.2, hw_ne.2.2.1, ha0b2, ha02, ha2b2.symm])
          hwa0 he02 (G_p.toPlaneTri.adj_symm he22) (G_p.toPlaneTri.adj_symm ha2)
          hnb2 hno_a02 hx_pos hy_pos hxy_ne hno_xy
          (by simp [hw_ne.2.2.2.1.symm, ha0x_ne.symm, hxb2_ne, ha2x_ne.symm])
          (by simp [hw_ne.2.2.2.2.1.symm, ha0y_ne.symm, hyb2_ne, ha2y_ne.symm])
      let X : Finset V := insert w G_p.posVerts
      have hXm : w ∈ X ∧ a0 ∈ X ∧ a1 ∈ X ∧ a2 ∈ X ∧ x ∈ X ∧ y ∈ X ∧ b2 ∈ X := by simp [X, hPeq']
      let Eu' : Finset (Sym2 V) :=
        if G_p.toPlaneTri.adj w b2 then {s(a0, y), s(a1, y), s(a2, b2), s(w, y)}
        else {s(a0, y), s(a1, y), s(a0, b2), s(a2, b2), s(w, y)}
      have hbin := G_p.lemma_binary_edges X Eu' fun d' hd' => by
        rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
        have hbad : ∀ {p q : V}, G_p.T.vert d' = p → G_p.T.head d' = q → G_p.toPlaneTri.adj p q := fun h1 h2 => ⟨d', h1, h2⟩
        have htk : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X →
            G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q r → G_p.toPlaneTri.adj p r →
            (G_p.T.vert d' = p ∨ G_p.T.vert d' = q ∨ G_p.T.vert d' = r) →
            (G_p.T.head d' = p ∨ G_p.T.head d' = q ∨ G_p.T.head d' = r) → False :=
          fun hp hq hr h1 h2 h3 hv hh => no_unsupp_tri3 G_p hp hq hr h1 h2 h3 hv hh hneL hneR
        simp only [X, hPeq', Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
        rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
        all_goals try exact (htk hXm.1 hXm.2.1 hXm.2.2.2.2.1 hwa0 ha0x hwx (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
        all_goals try exact (htk hXm.1 hXm.2.2.1 hXm.2.2.2.2.1 hwa1 ha1x hwx (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
        all_goals try exact (hno_a01 (hbad h1 h2)).elim
        all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_a02 (hbad h1 h2)).elim
        all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_a12 (hbad h1 h2)).elim
        all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_xy (hbad h1 h2)).elim
        all_goals try exact (hno_xy (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_xb2 (hbad h1 h2)).elim
        all_goals try exact (hno_xb2 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_yb2 (hbad h1 h2)).elim
        all_goals try exact (hno_yb2 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno12 (hbad h1 h2)).elim
        all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_a2x (hbad h1 h2)).elim
        all_goals try exact (hno_a2x (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals try exact (hno_a2y (hbad h1 h2)).elim
        all_goals try exact (hno_a2y (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
        all_goals first
          | (by_cases hb2w : G_p.toPlaneTri.adj w b2
             · exact (htk hXm.1 hXm.2.2.2.1 hXm.2.2.2.2.2.2 (hbad h1 h2) he22 hb2w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
             · exact (hnow_a2 hb2w (hbad h1 h2)).elim)
          | (by_cases hb2w : G_p.toPlaneTri.adj w b2
             · exact (htk hXm.1 hXm.2.2.2.1 hXm.2.2.2.2.2.2 (G_p.toPlaneTri.adj_symm (hbad h1 h2)) he22 hb2w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
             · exact (hnow_a2 hb2w (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim)
          | (by_cases hb2w : G_p.toPlaneTri.adj w b2
             · exact (htk hXm.1 hXm.2.1 hXm.2.2.2.2.2.2 hwa0 he02 hb2w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
             · rw [h1, h2]; simp [Eu', hb2w, Sym2.eq_swap])
          | (by_cases hb2w : G_p.toPlaneTri.adj w b2
             · exact (htk hXm.1 hXm.2.1 hXm.2.2.2.2.2.2 hwa0 he02 hb2w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
             · exact (hb2w (hbad h1 h2)).elim)
          | (by_cases hb2w : G_p.toPlaneTri.adj w b2
             · exact (htk hXm.1 hXm.2.1 hXm.2.2.2.2.2.2 hwa0 he02 hb2w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
             · exact (hb2w (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim)
          | (rw [h1, h2]; simp only [Eu']; split_ifs <;> simp [Sym2.eq_swap])
      have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 6 := by
        dsimp only [X]; rw [Finset.sum_insert hw_notP, G_p.sum_defc_posVerts_eq_totalP, hP6]
        unfold PlaneTri.defc; rw [hw6]; norm_num
      have hEu_le : Eu'.card ≤ 5 := by
        dsimp only [Eu']; split_ifs
        · exact Finset.card_le_four.trans (by norm_num)
        · exact Finset.card_le_five.trans (by norm_num)
      omega
    by_cases hw_eq : w0 = w1
    · subst hw_eq; exact hkill_common w0 hw0_6 hw0a0 hw1a1 hw0x
    · by_cases hw0a1 : G_p.toPlaneTri.adj w0 a1
      · exact hkill_common w0 hw0_6 hw0a0 hw0a1 hw0x
      · by_cases hw1a0 : G_p.toPlaneTri.adj w1 a0
        · exact hkill_common w1 hw1_6 hw1a0 hw1a1 hw1x
        · let X : Finset V := insert w0 (insert w1 G_p.posVerts)
          have hXm : w0 ∈ X ∧ w1 ∈ X ∧ a0 ∈ X ∧ a1 ∈ X ∧ a2 ∈ X ∧ x ∈ X ∧ y ∈ X ∧ b2 ∈ X := by simp [X, hPeq']
          let Eu : Finset (Sym2 V) := {s(a0, y), s(a0, b2), s(a1, y), s(a2, b2), s(w1, a2)}
          -- Wait: if `w0 ~ y`, `a0-y` leaves `Eu` and `w0-y` is supported by `{w0, a0, y}`!
          -- If `w0 ~ b2`, `a0-b2` leaves `Eu` and `w0-b2` is supported by `{w0, a0, b2}`!
          -- If `w1 ~ y`, `a1-y` leaves `Eu` and `w1-y` is supported by `{w1, a1, y}`!
          -- `w0-w1` is supported by `{w0, w1, x}`!
          -- `w0-a2` is impossible if `¬w0~b2`, and supported by `{w0, a2, b2}` if `w0~b2`!
          -- `w1-b2` is impossible since `¬w1~a0`!
          have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
            rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
            have hbad : ∀ {p q : V}, G_p.T.vert d' = p → G_p.T.head d' = q → G_p.toPlaneTri.adj p q := fun h1 h2 => ⟨d', h1, h2⟩
            have htk : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X →
                G_p.toPlaneTri.adj p q → G_p.toPlaneTri.adj q r → G_p.toPlaneTri.adj p r →
                (G_p.T.vert d' = p ∨ G_p.T.vert d' = q ∨ G_p.T.vert d' = r) →
                (G_p.T.head d' = p ∨ G_p.T.head d' = q ∨ G_p.T.head d' = r) → False :=
              fun hp hq hr h1 h2 h3 hv hh => no_unsupp_tri3 G_p hp hq hr h1 h2 h3 hv hh hneL hneR
            simp only [X, hPeq', Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
            rcases hd1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
              rcases hd2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals try exact absurd (h1.trans h2.symm) (G_p.no_loop d')
            all_goals try exact (htk hXm.1 hXm.2.2.1 hXm.2.2.2.2.2.1 hw0a0 ha0x hw0x (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.2.1 hw1a1 ha1x hw1x (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hXm.1 hXm.2.1 hXm.2.2.2.2.2.1 (hbad h1 h2) hw1x hw0x (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hXm.1 hXm.2.1 hXm.2.2.2.2.2.1 (G_p.toPlaneTri.adj_symm (hbad h1 h2)) hw1x hw0x (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (hw0a1 (hbad h1 h2)).elim
            all_goals try exact (hw0a1 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hw1a0 (hbad h1 h2)).elim
            all_goals try exact (hw1a0 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_w1_b2 hw1a0 (hbad h1 h2)).elim
            all_goals try exact (hno_w1_b2 hw1a0 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (htk hXm.1 hXm.2.2.1 hXm.2.2.2.2.2.2.1 hw0a0 ha0y (hbad h1 h2) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hXm.1 hXm.2.2.1 hXm.2.2.2.2.2.2.1 hw0a0 ha0y (G_p.toPlaneTri.adj_symm (hbad h1 h2)) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hXm.1 hXm.2.2.1 hXm.2.2.2.2.2.2.2 hw0a0 he02 (hbad h1 h2) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hXm.1 hXm.2.2.1 hXm.2.2.2.2.2.2.2 hw0a0 he02 (G_p.toPlaneTri.adj_symm (hbad h1 h2)) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.2.2.1 hw1a1 ha1y (hbad h1 h2) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (htk hXm.2.1 hXm.2.2.2.1 hXm.2.2.2.2.2.2.1 hw1a1 ha1y (G_p.toPlaneTri.adj_symm (hbad h1 h2)) (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
            all_goals try exact (hno_a01 (hbad h1 h2)).elim
            all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a02 (hbad h1 h2)).elim
            all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a12 (hbad h1 h2)).elim
            all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_xy (hbad h1 h2)).elim
            all_goals try exact (hno_xy (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_xb2 (hbad h1 h2)).elim
            all_goals try exact (hno_xb2 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_yb2 (hbad h1 h2)).elim
            all_goals try exact (hno_yb2 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno12 (hbad h1 h2)).elim
            all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a2x (hbad h1 h2)).elim
            all_goals try exact (hno_a2x (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals try exact (hno_a2y (hbad h1 h2)).elim
            all_goals try exact (hno_a2y (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim
            all_goals first
              | (by_cases hb2w : G_p.toPlaneTri.adj w0 b2
                 · exact (htk hXm.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2.2.2 (hbad h1 h2) he22 hb2w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
                 · exact (hno_w0_a2 hb2w (hbad h1 h2)).elim)
              | (by_cases hb2w : G_p.toPlaneTri.adj w0 b2
                 · exact (htk hXm.1 hXm.2.2.2.2.1 hXm.2.2.2.2.2.2.2 (G_p.toPlaneTri.adj_symm (hbad h1 h2)) he22 hb2w (by first | exact Or.inl h1 | exact Or.inr (Or.inl h1) | exact Or.inr (Or.inr (h1))) (by first | exact Or.inl h2 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (h2)))).elim
                 · exact (hno_w0_a2 hb2w (G_p.toPlaneTri.adj_symm (hbad h1 h2))).elim)
              | (rw [h1, h2]; simp [Eu, Sym2.eq_swap])
          have hw0_not : w0 ∉ insert w1 G_p.posVerts := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hw_eq, hw0_notP⟩
          have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = 6 := by
            dsimp only [X]; rw [Finset.sum_insert hw0_not, Finset.sum_insert hw1_notP, G_p.sum_defc_posVerts_eq_totalP, hP6]
            unfold PlaneTri.defc; rw [hw0_6, hw1_6]; norm_num
          have hEu_le : Eu.card ≤ 5 := by
            dsimp only [Eu]
            exact Finset.card_le_five.trans (by norm_num)
          omega
  -- Step 3: Assemble a 3-edge critical matching and kill via `shared_deg5_kill_of_edges_le`!
  have h0_or : G_p.isCriticalEdge a0 b0 ∨ G_p.isCriticalEdge a1 b0 := hb_side (Or.inl ⟨rfl, rfl⟩)
  have h1_or : G_p.isCriticalEdge a0 b1 ∨ G_p.isCriticalEdge a1 b1 := hb_side (Or.inr ⟨rfl, rfl⟩)
  have hiso0 : G_p.isCriticalEdge a0 b0 ∨ G_p.isCriticalEdge a0 b1 := by
    rcases G_p.rule_isolated hP4 hpos_all.2.2.2.1 hpos_all.1 hpos_all.2.2.2.2.1 hpos_all.2.2.1
      ha0b0.symm hb01 ha2b0.symm ha0b1 ha02 ha2b1.symm
      (G_p.toPlaneTri.adj_symm he00) he01 hno_b01 (fun h => hno20 (G_p.toPlaneTri.adj_symm h))
      hno_a02 (fun h => hno21 (G_p.toPlaneTri.adj_symm h)) with h | h
    · exact Or.inl (G_p.isCriticalEdge_symm h)
    · exact Or.inr h
  have hiso1 : G_p.isCriticalEdge a1 b0 ∨ G_p.isCriticalEdge a1 b1 := by
    rcases G_p.rule_isolated hP4 hpos_all.2.2.2.1 hpos_all.2.1 hpos_all.2.2.2.2.1 hpos_all.2.2.1
      ha1b0.symm hb01 ha2b0.symm ha1b1 ha12 ha2b1.symm
      (G_p.toPlaneTri.adj_symm he10) he11 hno_b01 (fun h => hno20 (G_p.toPlaneTri.adj_symm h))
      hno_a12 (fun h => hno21 (G_p.toPlaneTri.adj_symm h)) with h | h
    · exact Or.inl (G_p.isCriticalEdge_symm h)
    · exact Or.inr h
  have hmk_kill : ∀ {u0 v0 u1 v1 : V},
      G_p.isCriticalEdge u0 v0 → G_p.isCriticalEdge u1 v1 →
      ([u0, v0, u1, v1, a2, b2] : List V).Nodup → False := by
    intro u0 v0 u1 v1 hc0 hc1 hmn
    obtain ⟨d0, h01, h02, hd0⟩ := crit_dart G_p hc0
    obtain ⟨d1, h11, h12, hd1⟩ := crit_dart G_p hc1
    obtain ⟨d2, h21, h22, hd2⟩ := crit_dart G_p hcr_22
    have hn := hmn; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
    refine shared_deg5_kill_of_edges_le G G_p hG [d0, d1, d2] ⟨?_, ?_⟩ (by simp only [List.length_cons, List.length_nil, hP6]; omega) (by rw [hP6]; omega)
    · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> assumption
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (fun a' ha' => absurd ha' (by simp)) List.Pairwise.nil))
      · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> simp only [h01, h02, h11, h12, h21, h22] <;> tauto
      · intro d hd; simp only [List.mem_singleton] at hd
        subst hd; simp only [h11, h12, h21, h22]; tauto
  by_cases hc00 : G_p.isCriticalEdge a0 b0
  · by_cases hc11 : G_p.isCriticalEdge a1 b1
    · exact hmk_kill hc00 hc11 (by simp [ha0b0, ha01, ha0b1, ha02, ha0b2, ha1b0.symm, hb01, ha2b0.symm, hb02, ha1b1, ha12, ha1b2, ha2b1.symm, hb12, ha2b2])
    · exact hmk_kill (h1_or.resolve_right hc11) (hiso1.resolve_right hc11)
        (by simp [ha0b1, ha01, ha0b0, ha02, ha0b2, ha1b1.symm, hb01.symm, ha2b1.symm, hb12, ha1b0, ha12, ha1b2, ha2b0.symm, hb02, ha2b2])
  · exact hmk_kill (hiso0.resolve_left hc00) (h0_or.resolve_left hc00)
      (by simp [ha0b1, ha01, ha0b0, ha02, ha0b2, ha1b1.symm, hb01.symm, ha2b1.symm, hb12, ha1b0, ha12, ha1b2, ha2b0.symm, hb02, ha2b2])


end ExcessLarge6Bip

end Conjectures.ArxivProblems.TriangularMinusOneAux
