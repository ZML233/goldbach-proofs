import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge6Bip

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.2c2 (`ExcessLarge6`):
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

section ExcessLarge6

variable {D V : Type*}

set_option maxHeartbeats 4000000 in
/-- Helper: `P = 6` `Θ(1, 3, 3)` bipartite `(3, 3, 1)` vs `(3, 2, 2)` is impossible via `Theta_has_crit_matching`. -/
private lemma no_P6_Theta (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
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
    (hno12 : ¬ G_p.toPlaneTri.adj a1 b2) (hno21 : ¬ G_p.toPlaneTri.adj a2 b1)
    (he00 : G_p.toPlaneTri.adj a0 b0) (he01 : G_p.toPlaneTri.adj a0 b1) (he02 : G_p.toPlaneTri.adj a0 b2)
    (he10 : G_p.toPlaneTri.adj a1 b0) (he11 : G_p.toPlaneTri.adj a1 b1)
    (he20 : G_p.toPlaneTri.adj a2 b0) (he22 : G_p.toPlaneTri.adj a2 b2) :
    False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  let v : Fin 6 → V := fun i => match i.val with
    | 0 => a0 | 1 => b1 | 2 => a1 | 3 => b0 | 4 => a2 | _ => b2
  have hv_pos : ∀ i : Fin 6, 6 < G_p.deg (v i) := fun i => by
    rcases hdeg7 with ⟨d0, d1, d2, d3, d4, d5⟩
    fin_cases i
    · change 6 < G_p.deg a0; omega
    · change 6 < G_p.deg b1; omega
    · change 6 < G_p.deg a1; omega
    · change 6 < G_p.deg b0; omega
    · change 6 < G_p.deg a2; omega
    · change 6 < G_p.deg b2; omega
  have hv_inj : Function.Injective v := fun i j hij => by
    have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij <;> first | rfl | tauto
  have hv_adj : ∀ e : Fin 7, G_p.toPlaneTri.adj (v (edgeOfTheta e).1) (v (edgeOfTheta e).2) := fun e => by
    fin_cases e <;> dsimp [v, edgeOfTheta]
    · exact he01
    · exact G_p.toPlaneTri.adj_symm he11
    · exact he10
    · exact G_p.toPlaneTri.adj_symm he20
    · exact he22
    · exact G_p.toPlaneTri.adj_symm he02
    · exact he00
  have hv_no : ∀ i j : Fin 6, i ≠ j →
      (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = i ∧ (edgeOfTheta e).2 = j ∨ (edgeOfTheta e).1 = j ∧ (edgeOfTheta e).2 = i)) →
      ¬ G_p.toPlaneTri.adj (v i) (v j) := fun i j hij hnot => by
    fin_cases i <;> fin_cases j <;> dsimp [v]
    all_goals first
      | exact absurd rfl hij
      | exact (hnot 0 (by decide)).elim | exact (hnot 1 (by decide)).elim
      | exact (hnot 2 (by decide)).elim | exact (hnot 3 (by decide)).elim
      | exact (hnot 4 (by decide)).elim | exact (hnot 5 (by decide)).elim
      | exact (hnot 6 (by decide)).elim
      | exact hno_a01 | exact fun h => hno_a01 (G_p.toPlaneTri.adj_symm h)
      | exact hno_a02 | exact fun h => hno_a02 (G_p.toPlaneTri.adj_symm h)
      | exact hno_a12 | exact fun h => hno_a12 (G_p.toPlaneTri.adj_symm h)
      | exact hno_b01 | exact fun h => hno_b01 (G_p.toPlaneTri.adj_symm h)
      | exact hno_b02 | exact fun h => hno_b02 (G_p.toPlaneTri.adj_symm h)
      | exact hno_b12 | exact fun h => hno_b12 (G_p.toPlaneTri.adj_symm h)
      | exact hno12 | exact fun h => hno12 (G_p.toPlaneTri.adj_symm h)
      | exact hno21 | exact fun h => hno21 (G_p.toPlaneTri.adj_symm h)
  obtain ⟨ms, hM, hlen⟩ := Theta_has_crit_matching G_p hP4 v hv_pos hv_inj hv_adj hv_no
  have hsh_ge2 := totalP_flip_matching_ge_two G G_p hG ms hM
  -- Every dart in `ms` connects two vertices of `Θ` and thus lies in one of the two chordless 4-cycles:
  -- `C1 = [a0, b1, a1, b0]` (center `u1`, `deg 4`) or `C2 = [a0, b0, a2, b2]` (center `u2`, `deg 4`).
  -- Therefore EVERY dart in `ms` has `u1` or `u2` as an opposite vertex, so at most 1 `deg 5` opposite!
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have hC1 : G_p.toPlaneTri.isChordless [a0, b1, a1, b0] := by
    refine ⟨by simp, by simp; tauto, ?_, ?_⟩
    · intro ⟨k, hk⟩; have : k < 4 := hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · exact he01
      · exact G_p.toPlaneTri.adj_symm he11
      · exact he10
      · simp only [List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm he00
    · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
      have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
      have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
      all_goals first
        | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
        | exact absurd rfl h1' | exact absurd rfl h2'
        | exact hno_a01 | exact fun h => hno_a01 (G_p.toPlaneTri.adj_symm h)
        | exact hno_b01 | exact fun h => hno_b01 (G_p.toPlaneTri.adj_symm h)
  have hC2 : G_p.toPlaneTri.isChordless [a0, b0, a2, b2] := by
    refine ⟨by simp, by simp; tauto, ?_, ?_⟩
    · intro ⟨k, hk⟩; have : k < 4 := hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · exact he00
      · exact G_p.toPlaneTri.adj_symm he20
      · exact he22
      · simp only [List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm he02
    · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
      have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
      have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
      all_goals first
        | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
        | exact absurd rfl h1' | exact absurd rfl h2'
        | exact hno_a02 | exact fun h => hno_a02 (G_p.toPlaneTri.adj_symm h)
        | exact hno_b02 | exact fun h => hno_b02 (G_p.toPlaneTri.adj_symm h)
  obtain ⟨u1, _, hu1_4, hu1_adj, _⟩ := (G_p.lemma_cycles_4_5 hC1).1 rfl
  obtain ⟨u2, _, hu2_4, hu2_adj, _⟩ := (G_p.lemma_cycles_4_5 hC2).1 rfl
  have hdeg4_opp : ∀ d ∈ ms, G_p.deg (G_p.toPlaneTri.oppLeft d) = 4 ∨ G_p.deg (G_p.toPlaneTri.oppRight d) = 4 := by
    intro d hd
    have hcd := hM.1 d hd
    have hvd : G_p.T.vert d ∈ G_p.posVerts := G_p.mem_posVerts_iff.mpr hcd.1
    have hhd : G_p.T.head d ∈ G_p.posVerts := G_p.mem_posVerts_iff.mpr hcd.2.1
    rw [hPeq] at hvd hhd; simp only [Finset.mem_insert, Finset.mem_singleton] at hvd hhd
    have hsupp : ∀ {x y u : V}, G_p.deg u = 4 → G_p.toPlaneTri.adj u x → G_p.toPlaneTri.adj u y →
        G_p.T.vert d = x → G_p.T.head d = y →
        G_p.deg (G_p.toPlaneTri.oppLeft d) = 4 ∨ G_p.deg (G_p.toPlaneTri.oppRight d) = 4 := by
      intro x y u hu4 hux huy h1 h2
      have hbf := G_p.three_cycle_facial x y u ⟨d, h1, h2⟩ (G_p.toPlaneTri.adj_symm huy) hux
      rcases (G_p.boundsFace_adj_and_opp hbf).2.2.2.1 d (Or.inl ⟨h1, h2⟩) with hL | hR
      · exact Or.inl (hL ▸ hu4)
      · exact Or.inr (hR ▸ hu4)
    have hu1_a0 := hu1_adj a0 (by simp)
    have hu1_b1 := hu1_adj b1 (by simp)
    have hu1_a1 := hu1_adj a1 (by simp)
    have hu1_b0 := hu1_adj b0 (by simp)
    have hu2_a0 := hu2_adj a0 (by simp)
    have hu2_b0 := hu2_adj b0 (by simp)
    have hu2_a2 := hu2_adj a2 (by simp)
    have hu2_b2 := hu2_adj b2 (by simp)
    rcases hvd with hv | hv | hv | hv | hv | hv <;> rcases hhd with hh | hh | hh | hh | hh | hh
    all_goals try exact (G_p.no_loop d (hv.trans hh.symm)).elim
    all_goals try exact (hno_a01 (hv ▸ hh ▸ ⟨d, rfl, rfl⟩)).elim
    all_goals try exact (hno_a01 (G_p.toPlaneTri.adj_symm (hv ▸ hh ▸ ⟨d, rfl, rfl⟩))).elim
    all_goals try exact (hno_a02 (hv ▸ hh ▸ ⟨d, rfl, rfl⟩)).elim
    all_goals try exact (hno_a02 (G_p.toPlaneTri.adj_symm (hv ▸ hh ▸ ⟨d, rfl, rfl⟩))).elim
    all_goals try exact (hno_a12 (hv ▸ hh ▸ ⟨d, rfl, rfl⟩)).elim
    all_goals try exact (hno_a12 (G_p.toPlaneTri.adj_symm (hv ▸ hh ▸ ⟨d, rfl, rfl⟩))).elim
    all_goals try exact (hno_b01 (hv ▸ hh ▸ ⟨d, rfl, rfl⟩)).elim
    all_goals try exact (hno_b01 (G_p.toPlaneTri.adj_symm (hv ▸ hh ▸ ⟨d, rfl, rfl⟩))).elim
    all_goals try exact (hno_b02 (hv ▸ hh ▸ ⟨d, rfl, rfl⟩)).elim
    all_goals try exact (hno_b02 (G_p.toPlaneTri.adj_symm (hv ▸ hh ▸ ⟨d, rfl, rfl⟩))).elim
    all_goals try exact (hno_b12 (hv ▸ hh ▸ ⟨d, rfl, rfl⟩)).elim
    all_goals try exact (hno_b12 (G_p.toPlaneTri.adj_symm (hv ▸ hh ▸ ⟨d, rfl, rfl⟩))).elim
    all_goals try exact (hno12 (hv ▸ hh ▸ ⟨d, rfl, rfl⟩)).elim
    all_goals try exact (hno12 (G_p.toPlaneTri.adj_symm (hv ▸ hh ▸ ⟨d, rfl, rfl⟩))).elim
    all_goals try exact (hno21 (hv ▸ hh ▸ ⟨d, rfl, rfl⟩)).elim
    all_goals try exact (hno21 (G_p.toPlaneTri.adj_symm (hv ▸ hh ▸ ⟨d, rfl, rfl⟩))).elim
    all_goals first
      | exact hsupp hu1_4 hu1_a0 hu1_b1 hv hh | exact hsupp hu1_4 hu1_b1 hu1_a0 hv hh
      | exact hsupp hu1_4 hu1_a0 hu1_b0 hv hh | exact hsupp hu1_4 hu1_b0 hu1_a0 hv hh
      | exact hsupp hu1_4 hu1_a1 hu1_b1 hv hh | exact hsupp hu1_4 hu1_b1 hu1_a1 hv hh
      | exact hsupp hu1_4 hu1_a1 hu1_b0 hv hh | exact hsupp hu1_4 hu1_b0 hu1_a1 hv hh
      | exact hsupp hu2_4 hu2_a0 hu2_b2 hv hh | exact hsupp hu2_4 hu2_b2 hu2_a0 hv hh
      | exact hsupp hu2_4 hu2_a2 hu2_b0 hv hh | exact hsupp hu2_4 hu2_b0 hu2_a2 hv hh
      | exact hsupp hu2_4 hu2_a2 hu2_b2 hv hh | exact hsupp hu2_4 hu2_b2 hu2_a2 hv hh
  -- Double counting: `2 * |sharedDeg5| ≤ ∑_{w ∈ sharedDeg5} oppCount ms w ≤ ms.length = 3`, impossible!
  have hsum_ge : 2 * (sharedDeg5 G_p.toPlaneTri ms).card ≤ ∑ w ∈ sharedDeg5 G_p.toPlaneTri ms, oppCount G_p.toPlaneTri ms w := by
    calc 2 * (sharedDeg5 G_p.toPlaneTri ms).card
        = ∑ _w ∈ sharedDeg5 G_p.toPlaneTri ms, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2.2
  have hsum_le : ∑ w ∈ sharedDeg5 G_p.toPlaneTri ms, oppCount G_p.toPlaneTri ms w ≤ ms.length := by
    have hcount_one : ∀ d ∈ ms, ((sharedDeg5 G_p.toPlaneTri ms).filter (fun w =>
        w = G_p.toPlaneTri.oppLeft d ∨ w = G_p.toPlaneTri.oppRight d)).card ≤ 1 := fun d hd => by
      refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
      have h1 := (Finset.mem_filter.mp hw1); have h2 := (Finset.mem_filter.mp hw2)
      have hw1_5 : G_p.deg w1 = 5 := (Finset.mem_filter.mp h1.1).2.1
      have hw2_5 : G_p.deg w2 = 5 := (Finset.mem_filter.mp h2.1).2.1
      rcases hdeg4_opp d hd with hL4 | hR4
      · have h1r : w1 = G_p.toPlaneTri.oppRight d := h1.2.resolve_left (fun h => by rw [h] at hw1_5; omega)
        have h2r : w2 = G_p.toPlaneTri.oppRight d := h2.2.resolve_left (fun h => by rw [h] at hw2_5; omega)
        exact h1r.trans h2r.symm
      · have h1l : w1 = G_p.toPlaneTri.oppLeft d := h1.2.resolve_right (fun h => by rw [h] at hw1_5; omega)
        have h2l : w2 = G_p.toPlaneTri.oppLeft d := h2.2.resolve_right (fun h => by rw [h] at hw2_5; omega)
        exact h1l.trans h2l.symm
    have heq_sum : ∑ w ∈ sharedDeg5 G_p.toPlaneTri ms, oppCount G_p.toPlaneTri ms w =
        (ms.map (fun d => ((sharedDeg5 G_p.toPlaneTri ms).filter (fun w =>
          w = G_p.toPlaneTri.oppLeft d ∨ w = G_p.toPlaneTri.oppRight d)).card)).sum := by
      let p : V → D → Prop := fun w d => w = G_p.toPlaneTri.oppLeft d ∨ w = G_p.toPlaneTri.oppRight d
      have hlen_sum : ∀ (l : List D) (w : V), (l.filter (fun d => decide (p w d))).length =
          (l.map (fun d => if p w d then 1 else 0)).sum := by
        intro l w; induction l with
        | nil => simp
        | cons d ds ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases h : p w d
          · simp [h, ih, Nat.add_comm]
          · simp [h, ih]
      have hswap : ∀ (S : Finset V) (l : List D),
          ∑ w ∈ S, (l.map (fun d => if p w d then 1 else 0)).sum =
          (l.map (fun d => (S.filter (fun w => p w d)).card)).sum := by
        intro S l; induction l with
        | nil => simp
        | cons d ds ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, add_left_inj]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact (Finset.sum_congr rfl fun w _ => hlen_sum ms w).trans (hswap _ ms)
    rw [heq_sum]
    have hmap_le : ∀ (l : List D), (∀ d ∈ l, ((sharedDeg5 G_p.toPlaneTri ms).filter (fun w =>
        w = G_p.toPlaneTri.oppLeft d ∨ w = G_p.toPlaneTri.oppRight d)).card ≤ 1) →
        (l.map (fun d => ((sharedDeg5 G_p.toPlaneTri ms).filter (fun w =>
          w = G_p.toPlaneTri.oppLeft d ∨ w = G_p.toPlaneTri.oppRight d)).card)).sum ≤ l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl d (List.mem_cons_self)
        have h2 := ih (fun d' hd' => hl d' (List.mem_cons_of_mem d hd'))
        omega
    exact hmap_le ms hcount_one
  omega

set_option maxHeartbeats 1600000 in
/-- Main theorem of Section 7 (`large56`, `P = 6`): `totalP ≠ 6`. -/
theorem totalP_ne_six (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) :
    G.toPlaneTri.totalP ≠ 6 := by
  intro hP6
  rw [hG] at hP6
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  by_cases h8 : ∃ c ∈ G_p.posVerts, G_p.deg c = 8
  · obtain ⟨c, _, hc8⟩ := h8; exact no_P6_deg8 G_p hP6 hc8
  · push Not at h8
    have hbounds := G_p.cor_bounds.2.2.2 hP4
    have hall7 : ∀ v ∈ G_p.posVerts, G_p.deg v = 7 := fun v hv => by
      have hgt := G_p.mem_posVerts_iff.mp hv
      have hle := hbounds.1 v; have hne8 := h8 v hv; unfold PlaneTri.defc at hle; omega
    have hcard6 : G_p.posVerts.card = 6 := by
      have hs := G_p.sum_defc_posVerts_eq_totalP
      rw [hP6, Finset.sum_congr rfl (fun v hv => show G_p.toPlaneTri.defc v = 1 by unfold PlaneTri.defc; rw [hall7 v hv]; norm_num)] at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs; omega
    have hno_tri : ∀ x y z : V, x ∈ G_p.posVerts → y ∈ G_p.posVerts → z ∈ G_p.posVerts →
        G_p.toPlaneTri.adj x y → G_p.toPlaneTri.adj y z → ¬ G_p.toPlaneTri.adj z x :=
      fun x y z hx hy hz => hbounds.2.2 x y z
        (by unfold PlaneTri.defc; rw [hall7 x hx]; norm_num)
        (by unfold PlaneTri.defc; rw [hall7 y hy]; norm_num)
        (by unfold PlaneTri.defc; rw [hall7 z hz]; norm_num)
    have hno_C5 : ∀ x0 x1 x2 x3 x4 : V,
        x0 ∈ G_p.posVerts → x1 ∈ G_p.posVerts → x2 ∈ G_p.posVerts → x3 ∈ G_p.posVerts → x4 ∈ G_p.posVerts →
        ([x0, x1, x2, x3, x4] : List V).Nodup →
        G_p.toPlaneTri.adj x0 x1 → G_p.toPlaneTri.adj x1 x2 → G_p.toPlaneTri.adj x2 x3 →
        G_p.toPlaneTri.adj x3 x4 → ¬ G_p.toPlaneTri.adj x4 x0 := by
      intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4 hnod5 e01 e12 e23 e34 e40
      let C5 : Finset V := {x0, x1, x2, x3, x4}
      have hC5_sub : C5 ⊆ G_p.posVerts := by intro v hv; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hC5_card : C5.card = 5 := by
        have := List.toFinset_card_of_nodup hnod5
        simpa [C5] using this
      have hsd := Finset.card_sdiff_add_card_eq_card hC5_sub
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by omega : (G_p.posVerts \ C5).card = 1)
      have hz_mem : z ∈ G_p.posVerts \ C5 := hz_eq ▸ Finset.mem_singleton_self z
      have hz_P := (Finset.mem_sdiff.mp hz_mem).1
      have hz_not : z ∉ C5 := (Finset.mem_sdiff.mp hz_mem).2
      exact no_C5_with_sixth_pos G_p hP6 hall7 ⟨h0, h1, h2, h3, h4, hz_P⟩
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnod5 ⊢
          simp only [C5, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
          exact ⟨⟨hnod5.1.1, hnod5.1.2.1, hnod5.1.2.2.1, hnod5.1.2.2.2, Ne.symm hz_not.1⟩,
            ⟨hnod5.2.1.1, hnod5.2.1.2.1, hnod5.2.1.2.2, Ne.symm hz_not.2.1⟩,
            ⟨hnod5.2.2.1.1, hnod5.2.2.1.2, Ne.symm hz_not.2.2.1⟩,
            ⟨hnod5.2.2.2.1, Ne.symm hz_not.2.2.2.1⟩, ⟨Ne.symm hz_not.2.2.2.2, by simp⟩⟩) e01 e12 e23 e34 e40
    -- Apply `bipartite_of_C3_C5_free` to the induced positive subgraph!
    let R : V → V → Prop := fun u v => u ∈ G_p.posVerts ∧ v ∈ G_p.posVerts ∧ G_p.toPlaneTri.adj u v
    obtain ⟨col, hcol⟩ := bipartite_of_C3_C5_free R
      (fun _ _ ⟨h1, h2, ha⟩ => ⟨h2, h1, G_p.toPlaneTri.adj_symm ha⟩)
      (fun u ⟨_, _, d, h1, h2⟩ => G_p.no_loop d (h1.trans h2.symm))
      (fun a b c ⟨ha, hb, hab⟩ ⟨_, hc, hbc⟩ ⟨_, _, hca⟩ => hno_tri a b c ha hb hc hab hbc hca)
      (fun a b c d e hnod5 ⟨ha, hb, hab⟩ ⟨_, hc, hbc⟩ ⟨_, hd, hcd⟩ ⟨_, he, hde⟩ ⟨_, _, hea⟩ =>
        hno_C5 a b c d e ha hb hc hd he hnod5 hab hbc hcd hde hea)
      G_p.posVerts (by omega)
    let A := G_p.posVerts.filter (fun v => col v = true)
    let B := G_p.posVerts.filter (fun v => col v = false)
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v ha hb => by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; simp_all
    have hAB_card : A.card + B.card = 6 := by
      have := Finset.card_filter_add_card_filter_not (s := G_p.posVerts) (p := fun v => col v = true)
      have hBeq : G_p.posVerts.filter (fun v => ¬ col v = true) = B := by ext v; simp [B]
      rw [hBeq, hcard6] at this; exact this
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G_p.toPlaneTri.adj x y := fun x hx y hy hxy =>
      hcol x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hxy⟩
        (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
    have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G_p.toPlaneTri.adj x y := fun x hx y hy hxy =>
      hcol x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hxy⟩
        (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
    have hA_le3 : A.card ≤ 3 := by
      have hs := G_p.lemma_signed A ∅ (Finset.disjoint_empty_right _) hA_ind (by simp) (by simp)
      simp only [Finset.sum_empty, sub_zero] at hs
      rw [Finset.sum_congr rfl (fun v hv => show G_p.toPlaneTri.defc v = 1 by unfold PlaneTri.defc; rw [hall7 v (Finset.mem_filter.mp hv).1]; norm_num)] at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs; omega
    have hB_le3 : B.card ≤ 3 := by
      have hs := G_p.lemma_signed B ∅ (Finset.disjoint_empty_right _) hB_ind (by simp) (by simp)
      simp only [Finset.sum_empty, sub_zero] at hs
      rw [Finset.sum_congr rfl (fun v hv => show G_p.toPlaneTri.defc v = 1 by unfold PlaneTri.defc; rw [hall7 v (Finset.mem_filter.mp hv).1]; norm_num)] at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs; omega
    have hAc3 : A.card = 3 := by omega
    have hBc3 : B.card = 3 := by omega
    have hE_ge6 : 6 ≤ (inducedEdges G_p.toPlaneTri G_p.posVerts).card := by
      have hb := inducedEdges_lower G_p G_p.posVerts
      rw [G_p.sum_defc_posVerts_eq_totalP, hP6] at hb; omega
    -- At most one vertex of degree 3 in `A` and in `B` (no `K_{2,3}`!).
    let dP : V → ℕ := fun u => (G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v)).card
    have hsum_deg_A : ∑ u ∈ A, dP u = (inducedEdges G_p.toPlaneTri G_p.posVerts).card := by
      have h1 := inducedEdges_card_eq_sum_deg G_p G_p.posVerts
      have hsplit : G_p.posVerts = A ∪ B := by
        ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hv => (Bool.eq_false_or_eq_true (col v)).elim (fun ht => Or.inl ⟨hv, ht⟩) (fun hf => Or.inr ⟨hv, hf⟩),
               fun h => h.elim And.left And.left⟩
      have hsum_eq_AB : ∑ u ∈ G_p.posVerts, dP u = ∑ u ∈ A, dP u + ∑ u ∈ B, dP u := by
        rw [hsplit, Finset.sum_union hAB_disj]
      change 2 * (inducedEdges G_p.toPlaneTri G_p.posVerts).card = ∑ u ∈ G_p.posVerts, dP u at h1
      rw [hsum_eq_AB] at h1
      have hAB_eq : ∑ u ∈ A, dP u = ∑ u ∈ B, dP u := by
        let EA := (A ×ˢ B).filter (fun p => G_p.toPlaneTri.adj p.1 p.2)
        have hEA_A : EA.card = ∑ u ∈ A, dP u := by
          rw [show EA = A.biUnion (fun u => (B.filter (fun v => G_p.toPlaneTri.adj u v)).image (fun v => (u, v))) by
            ext ⟨u, v⟩; simp [EA]; tauto]
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
            congr 1; ext v; simp only [Finset.mem_filter, hsplit, Finset.mem_union]
            exact ⟨fun ⟨hv, ha⟩ => ⟨Or.inr hv, ha⟩, fun ⟨hv, ha⟩ => ⟨hv.resolve_left (fun hvA => hA_ind u hu v hvA ha), ha⟩⟩
          · intro u1 _ u2 _ hne; exact Finset.disjoint_left.mpr fun p h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm
        have hEA_B : EA.card = ∑ v ∈ B, dP v := by
          rw [show EA = B.biUnion (fun v => (A.filter (fun u => G_p.toPlaneTri.adj u v)).image (fun u => (u, v))) by
            ext ⟨u, v⟩; simp [EA]; tauto]
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun v hv => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
            congr 1; ext u; simp only [Finset.mem_filter, hsplit, Finset.mem_union]
            exact ⟨fun ⟨hu, ha⟩ => ⟨Or.inl hu, G_p.toPlaneTri.adj_symm ha⟩,
              fun ⟨hu, ha⟩ => ⟨hu.resolve_right (fun huB => hB_ind v hv u huB ha), G_p.toPlaneTri.adj_symm ha⟩⟩
          · intro v1 _ v2 _ hne; exact Finset.disjoint_left.mpr fun p h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).2.symm
        omega
      omega
    have hno_two3_A : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dP x = 3 → dP y = 3 → False := by
      intro x hx y hy hxy hdx hdy
      obtain ⟨b0, b1, b2, hb01, hb02, hb12, hBeq⟩ := Finset.card_eq_three.mp hBc3
      have hb0B : b0 ∈ B := by rw [hBeq]; simp
      have hb1B : b1 ∈ B := by rw [hBeq]; simp
      have hb2B : b2 ∈ B := by rw [hBeq]; simp
      have hall_N : ∀ u ∈ A, dP u = 3 → ∀ b ∈ B, G_p.toPlaneTri.adj u b := fun u hu hdu b hb => by
        have hsub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) ⊆ B := fun v hv => by
          have hvP := (Finset.mem_filter.mp hv).1; have ha := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨hvP, ?_⟩
          cases hc : col v
          · rfl
          · exact (hA_ind u hu v (Finset.mem_filter.mpr ⟨hvP, hc⟩) ha).elim
        have heq := Finset.eq_of_subset_of_card_le hsub (by change B.card ≤ dP u; omega)
        exact (Finset.mem_filter.mp (heq ▸ hb)).2
      exact no_K23_pos G_p hxy (hA_ind x hx y hy)
        (by rw [hall7 b0 (Finset.mem_filter.mp hb0B).1]; omega)
        (by rw [hall7 b1 (Finset.mem_filter.mp hb1B).1]; omega)
        (by rw [hall7 b2 (Finset.mem_filter.mp hb2B).1]; omega)
        hb01 hb12 hb02
        (hall_N x hx hdx b0 hb0B) (hall_N y hy hdy b0 hb0B)
        (hall_N x hx hdx b1 hb1B) (hall_N y hy hdy b1 hb1B)
        (hall_N x hx hdx b2 hb2B) (hall_N y hy hdy b2 hb2B)
    have hno_two3_B : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dP x = 3 → dP y = 3 → False := by
      intro x hx y hy hxy hdx hdy
      obtain ⟨a0, a1, a2, ha01, ha02, ha12, hAeq⟩ := Finset.card_eq_three.mp hAc3
      have ha0A : a0 ∈ A := by rw [hAeq]; simp
      have ha1A : a1 ∈ A := by rw [hAeq]; simp
      have ha2A : a2 ∈ A := by rw [hAeq]; simp
      have hall_N : ∀ u ∈ B, dP u = 3 → ∀ a ∈ A, G_p.toPlaneTri.adj u a := fun u hu hdu a ha => by
        have hsub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) ⊆ A := fun v hv => by
          have hvP := (Finset.mem_filter.mp hv).1; have had := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨hvP, ?_⟩
          cases hc : col v
          · exact (hB_ind u hu v (Finset.mem_filter.mpr ⟨hvP, hc⟩) had).elim
          · rfl
        have heq := Finset.eq_of_subset_of_card_le hsub (by change A.card ≤ dP u; omega)
        exact (Finset.mem_filter.mp (heq ▸ ha)).2
      exact no_K23_pos G_p hxy (hB_ind x hx y hy)
        (by rw [hall7 a0 (Finset.mem_filter.mp ha0A).1]; omega)
        (by rw [hall7 a1 (Finset.mem_filter.mp ha1A).1]; omega)
        (by rw [hall7 a2 (Finset.mem_filter.mp ha2A).1]; omega)
        ha01 ha12 ha02
        (hall_N x hx hdx a0 ha0A) (hall_N y hy hdy a0 ha0A)
        (hall_N x hx hdx a1 ha1A) (hall_N y hy hdy a1 ha1A)
        (hall_N x hx hdx a2 ha2A) (hall_N y hy hdy a2 ha2A)
    -- Every vertex has `dP u ≤ 3`, and `∑_A dP = ∑_B dP = |E| ∈ {6, 7}`!
    have hE_le7 : (inducedEdges G_p.toPlaneTri G_p.posVerts).card ≤ 7 := by
      have hdA_le : ∀ u ∈ A, dP u ≤ 3 := fun u hu => by
        have hsub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) ⊆ B := fun v hv => by
          have hvP := (Finset.mem_filter.mp hv).1; have ha := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨hvP, ?_⟩
          cases hc : col v
          · rfl
          · exact (hA_ind u hu v (Finset.mem_filter.mpr ⟨hvP, hc⟩) ha).elim
        exact hBc3 ▸ Finset.card_le_card hsub
      by_contra hgt; push Not at hgt
      have hsum8 : 8 ≤ ∑ u ∈ A, dP u := by omega
      obtain ⟨x, hx, y, hy, hxy, hdx, hdy⟩ : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dP x = 3 ∧ dP y = 3 := by
        obtain ⟨a0, a1, a2, ha01, ha02, ha12, hAeq⟩ := Finset.card_eq_three.mp hAc3
        rw [hAeq, Finset.sum_insert (by simp [ha01, ha02]), Finset.sum_pair ha12] at hsum8
        have h0 := hdA_le a0 (by rw [hAeq]; simp)
        have h1 := hdA_le a1 (by rw [hAeq]; simp)
        have h2 := hdA_le a2 (by rw [hAeq]; simp)
        rcases (by omega : (dP a0 = 3 ∧ dP a1 = 3) ∨ (dP a0 = 3 ∧ dP a2 = 3) ∨ (dP a1 = 3 ∧ dP a2 = 3)) with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
        · exact ⟨a0, by rw [hAeq]; simp, a1, by rw [hAeq]; simp, ha01, p, q⟩
        · exact ⟨a0, by rw [hAeq]; simp, a2, by rw [hAeq]; simp, ha02, p, q⟩
        · exact ⟨a1, by rw [hAeq]; simp, a2, by rw [hAeq]; simp, ha12, p, q⟩
      exact hno_two3_A x hx y hy hxy hdx hdy
    -- Finish by clean case split on whether `A` or `B` has a degree-3 vertex!
    have hcase_both_le2 : (∀ u ∈ A, dP u ≤ 2) → (∀ u ∈ B, dP u ≤ 2) → False := by
      intro hA2 hB2
      -- Every vertex in `A` and `B` has `dP = 2`! So `G_+ = C_6`!
      have hA_eq2 : ∀ u ∈ A, dP u = 2 := fun u hu => by
        by_contra hne; have hlt : dP u ≤ 1 := by have := hA2 u hu; omega
        have hsum_le : ∑ v ∈ A, dP v ≤ 5 := by
          rw [← Finset.add_sum_erase _ _ hu]
          have h1 := Finset.sum_le_sum (s := A.erase u) (f := dP) (g := fun _ => 2) (fun v hv => hA2 v (Finset.mem_of_mem_erase hv))
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu, hAc3] at h1; omega
        omega
      have hB_eq2 : ∀ u ∈ B, dP u = 2 := fun u hu => by
        by_contra hne; have hlt : dP u ≤ 1 := by have := hB2 u hu; omega
        have hsum_le : ∑ v ∈ B, dP v ≤ 5 := by
          rw [← Finset.add_sum_erase _ _ hu]
          have h1 := Finset.sum_le_sum (s := B.erase u) (f := dP) (g := fun _ => 2) (fun v hv => hB2 v (Finset.mem_of_mem_erase hv))
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu, hBc3] at h1; omega
        have hsum_B : ∑ v ∈ B, dP v = (inducedEdges G_p.toPlaneTri G_p.posVerts).card := by
          have h1 := inducedEdges_card_eq_sum_deg G_p G_p.posVerts
          have hsplit : G_p.posVerts = A ∪ B := by
            ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hv => (Bool.eq_false_or_eq_true (col v)).elim (fun ht => Or.inl ⟨hv, ht⟩) (fun hf => Or.inr ⟨hv, hf⟩),
                   fun h => h.elim And.left And.left⟩
          have hsum_eq_AB : ∑ u ∈ G_p.posVerts, dP u = ∑ u ∈ A, dP u + ∑ u ∈ B, dP u := by
            rw [hsplit, Finset.sum_union hAB_disj]
          change 2 * (inducedEdges G_p.toPlaneTri G_p.posVerts).card = ∑ u ∈ G_p.posVerts, dP u at h1
          rw [hsum_eq_AB] at h1
          omega
        omega
      -- Label `A = {a0, a1, a2}`, `B = {b0, b1, b2}` such that `G_+` is `C_6 = [a0, b0, a1, b1, a2, b2]`!
      obtain ⟨a0, a1, a2, ha01, ha02, ha12, hAeq⟩ := Finset.card_eq_three.mp hAc3
      obtain ⟨b0', b1', b2', hb01', hb02', hb12', hBeq'⟩ := Finset.card_eq_three.mp hBc3
      have hnb_sub : ∀ u ∈ A, G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) ⊆ B := fun u hu v hv => by
        have hvP := (Finset.mem_filter.mp hv).1; have ha := (Finset.mem_filter.mp hv).2
        refine Finset.mem_filter.mpr ⟨hvP, ?_⟩
        cases hc : col v
        · rfl
        · exact (hA_ind u hu v (Finset.mem_filter.mpr ⟨hvP, hc⟩) ha).elim
      have hmiss_one : ∀ u ∈ A, ∃ b ∈ B, ¬ G_p.toPlaneTri.adj u b ∧ ∀ b' ∈ B, b' ≠ b → G_p.toPlaneTri.adj u b' := by
        intro u hu
        have hsd := Finset.card_sdiff_add_card_eq_card (hnb_sub u hu)
        have hdu : (G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v)).card = 2 := hA_eq2 u hu
        obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp (by omega : (B \ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v)).card = 1)
        have hb_mem := hbeq ▸ Finset.mem_singleton_self b
        refine ⟨b, (Finset.mem_sdiff.mp hb_mem).1, fun ha => (Finset.mem_sdiff.mp hb_mem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_mem).1).1, ha⟩), ?_⟩
        intro b' hb' hne; by_contra hno
        have hmem' : b' ∈ B \ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) :=
          Finset.mem_sdiff.mpr ⟨hb', fun h => hno (Finset.mem_filter.mp h).2⟩
        rw [hbeq, Finset.mem_singleton] at hmem'; exact hne hmem'
      have h0A : a0 ∈ A := by rw [hAeq]; simp
      have h1A : a1 ∈ A := by rw [hAeq]; simp
      have h2A : a2 ∈ A := by rw [hAeq]; simp
      obtain ⟨m0, hm0B, hm0_no, hm0_yes⟩ := hmiss_one a0 h0A
      obtain ⟨m1, hm1B, hm1_no, hm1_yes⟩ := hmiss_one a1 h1A
      obtain ⟨m2, hm2B, hm2_no, hm2_yes⟩ := hmiss_one a2 h2A
      -- Each `b ∈ B` has degree 2 in `A`, so misses exactly 1 vertex of `A`; thus `m0, m1, m2` are pairwise distinct!
      have hmiss_ne : ∀ {x y : V}, x ∈ A → y ∈ A → x ≠ y → ∀ {m : V}, m ∈ B →
          ¬ G_p.toPlaneTri.adj x m → ¬ G_p.toPlaneTri.adj y m → False := by
        intro x y hx hy hxy m hm hxm hym
        have hsub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj m v) ⊆ A \ {x, y} := fun v hv => by
          have hvP := (Finset.mem_filter.mp hv).1; have ha := (Finset.mem_filter.mp hv).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvP, ?_⟩, ?_⟩
          · cases hc : col v
            · exact (hB_ind m hm v (Finset.mem_filter.mpr ⟨hvP, hc⟩) ha).elim
            · rfl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hxm (h ▸ G_p.toPlaneTri.adj_symm ha), fun h => hym (h ▸ G_p.toPlaneTri.adj_symm ha)⟩
        have hc := Finset.card_le_card hsub
        have hsd := Finset.card_sdiff_add_card_eq_card (show ({x, y} : Finset V) ⊆ A from by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
        rw [Finset.card_pair hxy] at hsd
        have hdm : dP m = 2 := hB_eq2 m hm
        change dP m ≤ _ at hc; omega
      have hm01 : m0 ≠ m1 := fun h => hmiss_ne h0A h1A ha01 hm0B hm0_no (h ▸ hm1_no)
      have hm02 : m0 ≠ m2 := fun h => hmiss_ne h0A h2A ha02 hm0B hm0_no (h ▸ hm2_no)
      have hm12 : m1 ≠ m2 := fun h => hmiss_ne h1A h2A ha12 hm1B hm1_no (h ▸ hm2_no)
      -- Then `[a0, m2, a1, m0, a2, m1]` is a chordless `C_6`!
      let vc : Fin 6 → V := fun i => match i.val with
        | 0 => a0 | 1 => m2 | 2 => a1 | 3 => m0 | 4 => a2 | _ => m1
      have hdisj_AB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
      have hvc_inj : Function.Injective vc := fun i j hij => by
        have h0A : a0 ∈ A := by rw [hAeq]; simp
        have h1A : a1 ∈ A := by rw [hAeq]; simp
        have h2A : a2 ∈ A := by rw [hAeq]; simp
        fin_cases i <;> fin_cases j <;> dsimp [vc] at hij
        all_goals first
          | rfl | exact (ha01 hij).elim | exact (ha01 hij.symm).elim
          | exact (ha02 hij).elim | exact (ha02 hij.symm).elim
          | exact (ha12 hij).elim | exact (ha12 hij.symm).elim
          | exact (hm01 hij).elim | exact (hm01 hij.symm).elim
          | exact (hm02 hij).elim | exact (hm02 hij.symm).elim
          | exact (hm12 hij).elim | exact (hm12 hij.symm).elim
          | exact (hdisj_AB _ (by assumption) _ (by assumption) hij).elim
          | exact (hdisj_AB _ (by assumption) _ (by assumption) hij.symm).elim
      have hvc_pos : ∀ i : Fin 6, 6 < G_p.deg (vc i) := fun i => by
        have hmem : vc i ∈ G_p.posVerts := by
          fin_cases i <;> dsimp [vc]
          · exact (Finset.mem_filter.mp h0A).1
          · exact (Finset.mem_filter.mp hm2B).1
          · exact (Finset.mem_filter.mp h1A).1
          · exact (Finset.mem_filter.mp hm0B).1
          · exact (Finset.mem_filter.mp h2A).1
          · exact (Finset.mem_filter.mp hm1B).1
        rw [hall7 _ hmem]; omega
      have hvc_adj : ∀ i : Fin 6, G_p.toPlaneTri.adj (vc i) (vc (i + 1)) := fun i => by
        fin_cases i <;> dsimp [vc]
        · exact hm0_yes m2 hm2B hm02.symm
        · exact G_p.toPlaneTri.adj_symm (hm1_yes m2 hm2B hm12.symm)
        · exact hm1_yes m0 hm0B hm01
        · exact G_p.toPlaneTri.adj_symm (hm2_yes m0 hm0B hm02)
        · exact hm2_yes m1 hm1B hm12
        · exact G_p.toPlaneTri.adj_symm (hm0_yes m1 hm1B hm01.symm)
      have hvc_no : ∀ i j : Fin 6, j ≠ i + 1 → i ≠ j + 1 → ¬ G_p.toPlaneTri.adj (vc i) (vc j) := fun i j h1 h2 => by
        fin_cases i <;> fin_cases j <;> dsimp [vc]
        all_goals first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact fun ⟨d, d1, d2⟩ => G_p.no_loop d (d1.trans d2.symm)
          | exact hA_ind _ (by assumption) _ (by assumption)
          | exact hB_ind _ (by assumption) _ (by assumption)
          | exact hm0_no | exact fun h => hm0_no (G_p.toPlaneTri.adj_symm h)
          | exact hm1_no | exact fun h => hm1_no (G_p.toPlaneTri.adj_symm h)
          | exact hm2_no | exact fun h => hm2_no (G_p.toPlaneTri.adj_symm h)
      obtain ⟨ms, hM, hms_len⟩ := C6_has_crit_matching G_p hP4 vc hvc_pos hvc_inj hvc_adj hvc_no
      have hE_eq6 : (inducedEdges G_p.toPlaneTri G_p.posVerts).card = 6 := by
        rw [← hsum_deg_A, Finset.sum_congr rfl hA_eq2, Finset.sum_const, smul_eq_mul, hAc3]
      exact shared_deg5_kill_of_edges_le G G_p hG ms hM (by omega) (by omega)
    -- Symmetric helper for when one side (`A`) has a unique degree-3 vertex `a0`!
    have hcase_deg3 : ∀ {S T : Finset V},
        S.card = 3 → T.card = 3 → Disjoint S T → S ∪ T = G_p.posVerts →
        (∀ x ∈ S, ∀ y ∈ S, ¬ G_p.toPlaneTri.adj x y) →
        (∀ x ∈ T, ∀ y ∈ T, ¬ G_p.toPlaneTri.adj x y) →
        (∑ u ∈ S, dP u = (inducedEdges G_p.toPlaneTri G_p.posVerts).card) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → dP x = 3 → dP y = 3 → False) →
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → dP x = 3 → dP y = 3 → False) →
        (∃ a0 ∈ S, dP a0 = 3) → False := by
      intro S T hSc3 hTc3 hSTd hSTu hSind hTind hsumS hnoS hnoT ⟨a0, ha0S, hda0⟩
      obtain ⟨b0, b1, b2, hb01, hb02, hb12, hTeq⟩ := Finset.card_eq_three.mp hTc3
      have ha0_adj : ∀ b ∈ T, G_p.toPlaneTri.adj a0 b := fun b hb => by
        have hsub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a0 v) ⊆ T := fun v hv => by
          have hvP := (Finset.mem_filter.mp hv).1; rw [← hSTu, Finset.mem_union] at hvP
          exact hvP.resolve_left fun hvS => hSind a0 ha0S v hvS (Finset.mem_filter.mp hv).2
        have heq := Finset.eq_of_subset_of_card_le hsub (by change T.card ≤ dP a0; omega)
        exact (Finset.mem_filter.mp (heq ▸ hb)).2
      have hda_le : ∀ u ∈ S, dP u ≤ 3 := fun u hu => by
        have hsub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) ⊆ T := fun v hv => by
          have hvP := (Finset.mem_filter.mp hv).1; rw [← hSTu, Finset.mem_union] at hvP
          exact hvP.resolve_left fun hvS => hSind u hu v hvS (Finset.mem_filter.mp hv).2
        exact hTc3 ▸ Finset.card_le_card hsub
      have hS_er2 : (S.erase a0).card = 2 := by rw [Finset.card_erase_of_mem ha0S, hSc3]
      obtain ⟨a1', a2', ha12', hSer⟩ := Finset.card_eq_two.mp hS_er2
      have ha1'_S : a1' ∈ S := Finset.mem_of_mem_erase (by rw [hSer]; simp)
      have ha2'_S : a2' ∈ S := Finset.mem_of_mem_erase (by rw [hSer]; simp)
      have ha01' : a0 ≠ a1' := (Finset.ne_of_mem_erase (by rw [hSer]; simp : a1' ∈ S.erase a0)).symm
      have ha02' : a0 ≠ a2' := (Finset.ne_of_mem_erase (by rw [hSer]; simp : a2' ∈ S.erase a0)).symm
      have hda1_le2 : dP a1' ≤ 2 := by have := hda_le a1' ha1'_S; by_contra h; exact hnoS a0 ha0S a1' ha1'_S ha01' hda0 (by omega)
      have hda2_le2 : dP a2' ≤ 2 := by have := hda_le a2' ha2'_S; by_contra h; exact hnoS a0 ha0S a2' ha2'_S ha02' hda0 (by omega)
      have hsum_er : dP a1' + dP a2' = (inducedEdges G_p.toPlaneTri G_p.posVerts).card - 3 := by
        rw [← Finset.add_sum_erase _ _ ha0S, hSer, Finset.sum_pair ha12', hda0] at hsumS; omega
      have hpair_cases : ∃ a1 a2 : V, a1 ∈ S ∧ a2 ∈ S ∧ a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
          S = {a0, a1, a2} ∧ dP a1 = 2 ∧ (dP a2 = 1 ∨ dP a2 = 2) := by
        rcases (by omega : (dP a1' = 2 ∧ dP a2' = 1) ∨ (dP a1' = 1 ∧ dP a2' = 2) ∨ (dP a1' = 2 ∧ dP a2' = 2)) with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
        · exact ⟨a1', a2', ha1'_S, ha2'_S, ha01', ha02', ha12',
            by rw [← Finset.insert_erase ha0S, hSer], p, Or.inl q⟩
        · exact ⟨a2', a1', ha2'_S, ha1'_S, ha02', ha01', ha12'.symm,
            by rw [← Finset.insert_erase ha0S, hSer]; ext v; simp; tauto, q, Or.inl p⟩
        · exact ⟨a1', a2', ha1'_S, ha2'_S, ha01', ha02', ha12',
            by rw [← Finset.insert_erase ha0S, hSer], p, Or.inr q⟩
      obtain ⟨a1, a2, ha1S, ha2S, ha01, ha02, ha12, hSeq, hda1, hda2⟩ := hpair_cases
      have hnb1_sub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a1 v) ⊆ T := fun v hv => by
        have hvP := (Finset.mem_filter.mp hv).1; rw [← hSTu, Finset.mem_union] at hvP
        exact hvP.resolve_left fun hvS => hSind a1 ha1S v hvS (Finset.mem_filter.mp hv).2
      have hnb2_sub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a2 v) ⊆ T := fun v hv => by
        have hvP := (Finset.mem_filter.mp hv).1; rw [← hSTu, Finset.mem_union] at hvP
        exact hvP.resolve_left fun hvS => hSind a2 ha2S v hvS (Finset.mem_filter.mp hv).2
      obtain ⟨c2, hc2_eq⟩ := Finset.card_eq_one.mp (by
        have hsd := Finset.card_sdiff_add_card_eq_card hnb1_sub
        change (T \ _).card + dP a1 = T.card at hsd; omega : (T \ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a1 v)).card = 1)
      have hc2_T : c2 ∈ T := (Finset.mem_sdiff.mp (hc2_eq ▸ Finset.mem_singleton_self c2)).1
      have hno1c2 : ¬ G_p.toPlaneTri.adj a1 c2 := fun h => (Finset.mem_sdiff.mp (hc2_eq ▸ Finset.mem_singleton_self c2)).2
        (Finset.mem_filter.mpr ⟨(hSTu ▸ Finset.mem_union_right S hc2_T), h⟩)
      obtain ⟨c0, c1, hc01, hTer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hc2_T, hTc3] : (T.erase c2).card = 2)
      have hc0_T : c0 ∈ T := Finset.mem_of_mem_erase (by rw [hTer]; simp)
      have hc1_T : c1 ∈ T := Finset.mem_of_mem_erase (by rw [hTer]; simp)
      have hc02 : c0 ≠ c2 := Finset.ne_of_mem_erase (by rw [hTer]; simp)
      have hc12 : c1 ≠ c2 := Finset.ne_of_mem_erase (by rw [hTer]; simp)
      have hTeq' : T = {c0, c1, c2} := by
        rw [← Finset.insert_erase hc2_T, hTer]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (h | h | h) <;> [exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h]
      have h1c0 : G_p.toPlaneTri.adj a1 c0 := by
        by_contra hno
        have hm : c0 ∈ T \ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a1 v) :=
          Finset.mem_sdiff.mpr ⟨hc0_T, fun h => hno (Finset.mem_filter.mp h).2⟩
        rw [hc2_eq, Finset.mem_singleton] at hm; exact hc02 hm
      have h1c1 : G_p.toPlaneTri.adj a1 c1 := by
        by_contra hno
        have hm : c1 ∈ T \ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a1 v) :=
          Finset.mem_sdiff.mpr ⟨hc1_T, fun h => hno (Finset.mem_filter.mp h).2⟩
        rw [hc2_eq, Finset.mem_singleton] at hm; exact hc12 hm
      have hPeq' : G_p.posVerts = {a0, a1, a2, c0, c1, c2} := by
        rw [← hSTu, hSeq, hTeq']; ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hdisj_ST : ∀ u ∈ S, ∀ v ∈ T, u ≠ v := fun u hu v hv h => Finset.disjoint_left.mp hSTd hu (h ▸ hv)
      have hnod' : ([a0, a1, a2, c0, c1, c2] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨by simp [ha01, ha02, hdisj_ST a0 ha0S c0 hc0_T, hdisj_ST a0 ha0S c1 hc1_T, hdisj_ST a0 ha0S c2 hc2_T],
          by simp [ha12, hdisj_ST a1 ha1S c0 hc0_T, hdisj_ST a1 ha1S c1 hc1_T, hdisj_ST a1 ha1S c2 hc2_T],
          by simp [hdisj_ST a2 ha2S c0 hc0_T, hdisj_ST a2 ha2S c1 hc1_T, hdisj_ST a2 ha2S c2 hc2_T],
          by simp [hc01, hc02], by simp [hc12], by simp⟩
      have hd7' : G_p.deg a0 = 7 ∧ G_p.deg a1 = 7 ∧ G_p.deg a2 = 7 ∧
          G_p.deg c0 = 7 ∧ G_p.deg c1 = 7 ∧ G_p.deg c2 = 7 :=
        ⟨hall7 a0 (by rw [hPeq']; simp), hall7 a1 (by rw [hPeq']; simp), hall7 a2 (by rw [hPeq']; simp),
         hall7 c0 (by rw [hPeq']; simp), hall7 c1 (by rw [hPeq']; simp), hall7 c2 (by rw [hPeq']; simp)⟩
      rcases hda2 with hda2_1 | hda2_2
      · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hda2_1
        have hx_mem : x ∈ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a2 v) := hx_eq ▸ Finset.mem_singleton_self x
        have hx_T : x ∈ T := hnb2_sub hx_mem
        have h2x : G_p.toPlaneTri.adj a2 x := (Finset.mem_filter.mp hx_mem).2
        have hno2_other : ∀ y ∈ T, y ≠ x → ¬ G_p.toPlaneTri.adj a2 y := fun y hy hne h => by
          have : y ∈ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a2 v) :=
            Finset.mem_filter.mpr ⟨(hSTu ▸ Finset.mem_union_right S hy), h⟩
          rw [hx_eq, Finset.mem_singleton] at this; exact hne this
        have hne_st : ∀ (u v : V), u ∈ S → v ∈ T → u ≠ v := fun u v hu hv => hdisj_ST u hu v hv
        rw [hTeq'] at hx_T; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_T
        rcases hx_T with hx | hx | hx
        · rw [hx] at h2x hno2_other
          exact no_C4_plus_two_nonadj_pos G_p hP4
            (by rw [hd7'.1]; omega) (by rw [hd7'.2.2.2.1]; omega) (by rw [hd7'.2.1]; omega) (by rw [hd7'.2.2.2.2.1]; omega)
            (by rw [hd7'.2.2.1]; omega) (by rw [hd7'.2.2.2.2.2]; omega)
            (hne_st a0 c0 ha0S hc0_T) ha01 (hne_st a0 c1 ha0S hc1_T)
            (hne_st a1 c0 ha1S hc0_T).symm hc01 (hne_st a1 c1 ha1S hc1_T)
            (hne_st a2 c2 ha2S hc2_T) (hno2_other c2 hc2_T hc02.symm)
            (by simp [ha02.symm, (hne_st a2 c0 ha2S hc0_T), ha12.symm, (hne_st a2 c1 ha2S hc1_T)])
            (by simp [(hne_st a0 c2 ha0S hc2_T).symm, hc02.symm, (hne_st a1 c2 ha1S hc2_T).symm, hc12.symm])
            (ha0_adj c0 hc0_T) (G_p.toPlaneTri.adj_symm h1c0) h1c1 (G_p.toPlaneTri.adj_symm (ha0_adj c1 hc1_T))
        · rw [hx] at h2x hno2_other
          exact no_C4_plus_two_nonadj_pos G_p hP4
            (by rw [hd7'.1]; omega) (by rw [hd7'.2.2.2.1]; omega) (by rw [hd7'.2.1]; omega) (by rw [hd7'.2.2.2.2.1]; omega)
            (by rw [hd7'.2.2.1]; omega) (by rw [hd7'.2.2.2.2.2]; omega)
            (hne_st a0 c0 ha0S hc0_T) ha01 (hne_st a0 c1 ha0S hc1_T)
            (hne_st a1 c0 ha1S hc0_T).symm hc01 (hne_st a1 c1 ha1S hc1_T)
            (hne_st a2 c2 ha2S hc2_T) (hno2_other c2 hc2_T hc12.symm)
            (by simp [ha02.symm, (hne_st a2 c0 ha2S hc0_T), ha12.symm, (hne_st a2 c1 ha2S hc1_T)])
            (by simp [(hne_st a0 c2 ha0S hc2_T).symm, hc02.symm, (hne_st a1 c2 ha1S hc2_T).symm, hc12.symm])
            (ha0_adj c0 hc0_T) (G_p.toPlaneTri.adj_symm h1c0) h1c1 (G_p.toPlaneTri.adj_symm (ha0_adj c1 hc1_T))
        · rw [hx] at h2x hno2_other
          exact no_P6_bip_321_222 G G_p hG hP6 hnod' hd7' hPeq'
            (hSind a0 ha0S a1 ha1S) (hSind a0 ha0S a2 ha2S) (hSind a1 ha1S a2 ha2S)
            (hTind c0 hc0_T c1 hc1_T) (hTind c0 hc0_T c2 hc2_T) (hTind c1 hc1_T c2 hc2_T)
            hno1c2 (hno2_other c0 hc0_T hc02) (hno2_other c1 hc1_T hc12)
            (ha0_adj c0 hc0_T) (ha0_adj c1 hc1_T) (ha0_adj c2 hc2_T) h1c0 h1c1 h2x
      · obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp (by
          have hsd := Finset.card_sdiff_add_card_eq_card hnb2_sub
          change (T \ _).card + dP a2 = T.card at hsd; omega : (T \ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a2 v)).card = 1)
        have hm_T : m ∈ T := (Finset.mem_sdiff.mp (hm_eq ▸ Finset.mem_singleton_self m)).1
        have hno2m : ¬ G_p.toPlaneTri.adj a2 m := fun h => (Finset.mem_sdiff.mp (hm_eq ▸ Finset.mem_singleton_self m)).2
          (Finset.mem_filter.mpr ⟨(hSTu ▸ Finset.mem_union_right S hm_T), h⟩)
        have h2_other : ∀ y ∈ T, y ≠ m → G_p.toPlaneTri.adj a2 y := fun y hy hne => by
          by_contra hno
          have : y ∈ T \ G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj a2 v) :=
            Finset.mem_sdiff.mpr ⟨hy, fun h => hno (Finset.mem_filter.mp h).2⟩
          rw [hm_eq, Finset.mem_singleton] at this; exact hne this
        rw [hTeq'] at hm_T; simp only [Finset.mem_insert, Finset.mem_singleton] at hm_T
        rcases hm_T with hm | hm | hm
        · rw [hm] at hno2m h2_other
          have hnod_t : ([a0, a1, a2, c1, c0, c2] : List V).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨ha01, ha02, hdisj_ST a0 ha0S c1 hc1_T, hdisj_ST a0 ha0S c0 hc0_T, hdisj_ST a0 ha0S c2 hc2_T⟩,
              ⟨ha12, hdisj_ST a1 ha1S c1 hc1_T, hdisj_ST a1 ha1S c0 hc0_T, hdisj_ST a1 ha1S c2 hc2_T⟩,
              ⟨hdisj_ST a2 ha2S c1 hc1_T, hdisj_ST a2 ha2S c0 hc0_T, hdisj_ST a2 ha2S c2 hc2_T⟩,
              ⟨hc01.symm, hc12⟩, hc02⟩
          exact no_P6_Theta G G_p hG hP6 hnod_t
            ⟨hd7'.1, hd7'.2.1, hd7'.2.2.1, hd7'.2.2.2.2.1, hd7'.2.2.2.1, hd7'.2.2.2.2.2⟩
            (by rw [hPeq']; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h|h|h|h|h|h) <;> simp [h])
            (hSind a0 ha0S a1 ha1S) (hSind a0 ha0S a2 ha2S) (hSind a1 ha1S a2 ha2S)
            (hTind c1 hc1_T c0 hc0_T) (hTind c1 hc1_T c2 hc2_T) (hTind c0 hc0_T c2 hc2_T)
            hno1c2 hno2m
            (ha0_adj c1 hc1_T) (ha0_adj c0 hc0_T) (ha0_adj c2 hc2_T)
            h1c1 h1c0 (h2_other c1 hc1_T hc01.symm) (h2_other c2 hc2_T hc02.symm)
        · rw [hm] at hno2m h2_other
          exact no_P6_Theta G G_p hG hP6 hnod' hd7' hPeq'
            (hSind a0 ha0S a1 ha1S) (hSind a0 ha0S a2 ha2S) (hSind a1 ha1S a2 ha2S)
            (hTind c0 hc0_T c1 hc1_T) (hTind c0 hc0_T c2 hc2_T) (hTind c1 hc1_T c2 hc2_T)
            hno1c2 hno2m
            (ha0_adj c0 hc0_T) (ha0_adj c1 hc1_T) (ha0_adj c2 hc2_T)
            h1c0 h1c1 (h2_other c0 hc0_T hc01) (h2_other c2 hc2_T hc12.symm)
        · rw [hm] at hno2m h2_other
          exact no_K23_pos G_p hc01 (hTind c0 hc0_T c1 hc1_T)
            (by rw [hd7'.1]; omega) (by rw [hd7'.2.1]; omega) (by rw [hd7'.2.2.1]; omega)
            ha01 ha12 ha02
            (G_p.toPlaneTri.adj_symm (ha0_adj c0 hc0_T)) (G_p.toPlaneTri.adj_symm (ha0_adj c1 hc1_T))
            (G_p.toPlaneTri.adj_symm h1c0) (G_p.toPlaneTri.adj_symm h1c1)
            (G_p.toPlaneTri.adj_symm (h2_other c0 hc0_T hc02)) (G_p.toPlaneTri.adj_symm (h2_other c1 hc1_T hc12))
    by_cases hA3 : ∃ u ∈ A, dP u = 3
    · exact hcase_deg3 hAc3 hBc3 hAB_disj (by
        ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
               fun hv => (Bool.eq_false_or_eq_true (col v)).elim (fun ht => Or.inl ⟨hv, ht⟩) (fun hf => Or.inr ⟨hv, hf⟩)⟩)
        hA_ind hB_ind hsum_deg_A hno_two3_A hno_two3_B hA3
    · by_cases hB3 : ∃ u ∈ B, dP u = 3
      · have hsum_deg_B : ∑ u ∈ B, dP u = (inducedEdges G_p.toPlaneTri G_p.posVerts).card := by
          have h1 := inducedEdges_card_eq_sum_deg G_p G_p.posVerts
          have hsplit : G_p.posVerts = A ∪ B := by
            ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hv => (Bool.eq_false_or_eq_true (col v)).elim (fun ht => Or.inl ⟨hv, ht⟩) (fun hf => Or.inr ⟨hv, hf⟩),
                   fun h => h.elim And.left And.left⟩
          have hsum_eq_AB : ∑ u ∈ G_p.posVerts, dP u = ∑ u ∈ A, dP u + ∑ u ∈ B, dP u := by
            rw [hsplit, Finset.sum_union hAB_disj]
          change 2 * (inducedEdges G_p.toPlaneTri G_p.posVerts).card = ∑ u ∈ G_p.posVerts, dP u at h1
          rw [hsum_eq_AB] at h1
          omega
        exact hcase_deg3 hBc3 hAc3 hAB_disj.symm (by
          ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h => h.elim And.left And.left,
                 fun hv => (Bool.eq_false_or_eq_true (col v)).elim (fun ht => Or.inr ⟨hv, ht⟩) (fun hf => Or.inl ⟨hv, hf⟩)⟩)
          hB_ind hA_ind hsum_deg_B hno_two3_B hno_two3_A hB3
      · push Not at hA3 hB3
        have hA2 : ∀ u ∈ A, dP u ≤ 2 := fun u hu => by
          have hsub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) ⊆ B := fun v hv => by
            have hvP := (Finset.mem_filter.mp hv).1; have ha := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨hvP, ?_⟩
            cases hc : col v
            · rfl
            · exact (hA_ind u hu v (Finset.mem_filter.mpr ⟨hvP, hc⟩) ha).elim
          have hle3 : dP u ≤ 3 := hBc3 ▸ Finset.card_le_card hsub
          have hne3 := hA3 u hu; omega
        have hB2 : ∀ u ∈ B, dP u ≤ 2 := fun u hu => by
          have hsub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) ⊆ A := fun v hv => by
            have hvP := (Finset.mem_filter.mp hv).1; have ha := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨hvP, ?_⟩
            cases hc : col v
            · exact (hB_ind u hu v (Finset.mem_filter.mpr ⟨hvP, hc⟩) ha).elim
            · rfl
          have hle3 : dP u ≤ 3 := hAc3 ▸ Finset.card_le_card hsub
          have hne3 := hB3 u hu; omega
        exact hcase_both_le2 hA2 hB2

end ExcessLarge6

end Conjectures.ArxivProblems.TriangularMinusOneAux
