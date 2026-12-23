import Conjectures.ArxivProblems.TriangularMinusOne.StructConseq

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.1 of the Erdős–Oler conjecture proof (G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1):
- Critical edges and regular witnesses on `PhysPlane D V` for `4 ≤ P ≤ 6`.
- The four critical-edge rules: `rule_star`, `rule_square`, `rule_matching`, `rule_isolated`.
- Lemma 7.1 (`posgraph`): complete structural classification of the induced positive subgraph
  `G_+` for `4 ≤ P ≤ 6` (excluding `K_{2,3}` via `lemma_common_neighbors` and `lemma_cycles_4_5`).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

namespace PhysPlane

variable {D V : Type*}

/-! ### Positive / negative vertex sets, critical edges, and witnesses -/

/-- Set of positive-excess vertices (`deg v > 6`). -/
noncomputable def posVerts (G : PhysPlane D V) : Finset V :=
  G.suppV.filter (fun v => 6 < G.deg v)

/-- Set of negative-excess vertices (`deg v < 6`). -/
noncomputable def negVerts (G : PhysPlane D V) : Finset V :=
  G.suppV.filter (fun v => G.deg v < 6)

lemma mem_posVerts_iff (G : PhysPlane D V) {v : V} :
    v ∈ G.posVerts ↔ 6 < G.deg v := by
  unfold posVerts
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by by_contra hn; have := G.deg_eq_six_of_notMem v hn; omega, h⟩⟩

lemma mem_negVerts_iff (G : PhysPlane D V) {v : V} :
    v ∈ G.negVerts ↔ G.deg v < 6 := by
  unfold negVerts
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by by_contra hn; have := G.deg_eq_six_of_notMem v hn; omega, h⟩⟩

private lemma vert_rotV_iter (T : DartTri D V) (d : D) (k : ℕ) :
    T.vert (T.rotV^[k] d) = T.vert d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', T.vert_rotV, ih]

lemma sum_posExc_eq_totalP (G : PhysPlane D V) :
    ∑ v ∈ G.posVerts, G.toPlaneTri.posExc v = G.toPlaneTri.totalP := by
  unfold PlaneTri.totalP posVerts
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v hv hnot
  have hle : G.deg v ≤ 6 := by
    by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hv, hgt⟩)
  unfold PlaneTri.posExc; omega

lemma sum_defc_posVerts_eq_totalP (G : PhysPlane D V) :
    ∑ v ∈ G.posVerts, G.toPlaneTri.defc v = (G.toPlaneTri.totalP : ℤ) := by
  rw [← G.sum_posExc_eq_totalP, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hgt := (G.mem_posVerts_iff).mp hv
  unfold PlaneTri.defc PlaneTri.posExc; omega

/-- A positive edge `u ~ v` is *critical* if BOTH opposite vertices of its dart are negative (`deg < 6`). -/
def isCriticalEdge (G : PhysPlane D V) (u v : V) : Prop :=
  ∃ d : D, G.T.vert d = u ∧ G.T.head d = v ∧
    6 < G.deg u ∧ 6 < G.deg v ∧
    G.deg (G.toPlaneTri.oppLeft d) < 6 ∧ G.deg (G.toPlaneTri.oppRight d) < 6

lemma isCriticalEdge_symm (G : PhysPlane D V) {u v : V} (h : G.isCriticalEdge u v) :
    G.isCriticalEdge v u := by
  rcases h with ⟨d, h1, h2, hu, hv, hl, hr⟩
  refine ⟨G.T.twin d, h2, by unfold DartTri.head; rw [G.T.twin_invol]; exact h1, hv, hu, ?_, ?_⟩
  · exact hr
  · unfold PlaneTri.oppRight; rw [G.T.twin_invol]; exact hl

lemma isCriticalEdge_adj (G : PhysPlane D V) {u v : V} (h : G.isCriticalEdge u v) :
    G.toPlaneTri.adj u v := by
  rcases h with ⟨d, h1, h2, _⟩; exact ⟨d, h1, h2⟩

/-- Helper: if `boundsFace u v w`, then `u ~ v`, `u ~ w`, `v ~ w`, and any dart between
two of `{u, v, w}` has the third vertex as `oppLeft` or `oppRight`! -/
lemma boundsFace_adj_and_opp (G : PhysPlane D V) {u v w : V} (hbf : G.toPlaneTri.boundsFace u v w) :
    G.toPlaneTri.adj u v ∧ G.toPlaneTri.adj u w ∧ G.toPlaneTri.adj v w ∧
    (∀ d : D, (G.T.vert d = u ∧ G.T.head d = v ∨ G.T.vert d = v ∧ G.T.head d = u) →
      G.toPlaneTri.oppLeft d = w ∨ G.toPlaneTri.oppRight d = w) ∧
    (∀ d : D, (G.T.vert d = u ∧ G.T.head d = w ∨ G.T.vert d = w ∧ G.T.head d = u) →
      G.toPlaneTri.oppLeft d = v ∨ G.toPlaneTri.oppRight d = v) ∧
    (∀ d : D, (G.T.vert d = v ∧ G.T.head d = w ∨ G.T.vert d = w ∧ G.T.head d = v) →
      G.toPlaneTri.oppLeft d = u ∨ G.toPlaneTri.oppRight d = u) := by
  have hdart_opp : ∀ {a b c : V} (e0 : D),
      G.T.vert e0 = a → G.T.head e0 = b → G.toPlaneTri.oppLeft e0 = c →
      ∀ d : D, (G.T.vert d = a ∧ G.T.head d = b ∨ G.T.vert d = b ∧ G.T.head d = a) →
      G.toPlaneTri.oppLeft d = c ∨ G.toPlaneTri.oppRight d = c := by
    intro a b c e0 ha hb hc d hd
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : d = e0 := G.no_parallel d e0 (h1.trans ha.symm) (h2.trans hb.symm)
      left; rw [heq]; exact hc
    · have heq : d = G.T.twin e0 := G.no_parallel d (G.T.twin e0)
        (h1.trans hb.symm) (by unfold DartTri.head; rw [G.T.twin_invol]; exact h2.trans ha.symm)
      right; rw [heq]; unfold PlaneTri.oppRight; rw [G.T.twin_invol]; exact hc
  rcases hbf with ⟨e, he1, he2, he3⟩ | ⟨e, he1, he2, he3⟩
  · have he1' : G.T.vert (G.T.nextF e) = v := by rw [← he2]; exact G.T.vert_nextF e
    have he2' : G.T.head (G.T.nextF e) = w := by
      unfold DartTri.head; rw [← G.T.vert_nextF (G.T.nextF e)]; exact he3
    have he3' : G.toPlaneTri.oppLeft (G.T.nextF e) = u := by
      unfold PlaneTri.oppLeft DartTri.prevF; rw [G.T.nextF_cube]; exact he1
    have he1'' : G.T.vert (G.T.prevF e) = w := he3
    have he2'' : G.T.head (G.T.prevF e) = u := by
      unfold DartTri.head; rw [← G.T.vert_nextF (G.T.prevF e), G.T.nextF_prevF]; exact he1
    have he3'' : G.toPlaneTri.oppLeft (G.T.prevF e) = v := by
      unfold PlaneTri.oppLeft DartTri.prevF; rw [G.T.nextF_cube]; exact he1'
    refine ⟨⟨e, he1, he2⟩, G.toPlaneTri.adj_symm ⟨G.T.prevF e, he1'', he2''⟩,
      ⟨G.T.nextF e, he1', he2'⟩, ?_, ?_, ?_⟩
    · intro d hd; exact hdart_opp e he1 he2 he3 d hd
    · intro d hd; exact hdart_opp (G.T.prevF e) he1'' he2'' he3'' d hd.symm
    · intro d hd; exact hdart_opp (G.T.nextF e) he1' he2' he3' d hd
  · have he1' : G.T.vert (G.T.nextF e) = u := by rw [← he2]; exact G.T.vert_nextF e
    have he2' : G.T.head (G.T.nextF e) = w := by
      unfold DartTri.head; rw [← G.T.vert_nextF (G.T.nextF e)]; exact he3
    have he3' : G.toPlaneTri.oppLeft (G.T.nextF e) = v := by
      unfold PlaneTri.oppLeft DartTri.prevF; rw [G.T.nextF_cube]; exact he1
    have he1'' : G.T.vert (G.T.prevF e) = w := he3
    have he2'' : G.T.head (G.T.prevF e) = v := by
      unfold DartTri.head; rw [← G.T.vert_nextF (G.T.prevF e), G.T.nextF_prevF]; exact he1
    have he3'' : G.toPlaneTri.oppLeft (G.T.prevF e) = u := by
      unfold PlaneTri.oppLeft DartTri.prevF; rw [G.T.nextF_cube]; exact he1'
    refine ⟨G.toPlaneTri.adj_symm ⟨e, he1, he2⟩, ⟨G.T.nextF e, he1', he2'⟩,
      G.toPlaneTri.adj_symm ⟨G.T.prevF e, he1'', he2''⟩, ?_, ?_, ?_⟩
    · intro d hd; exact hdart_opp e he1 he2 he3 d hd.symm
    · intro d hd; exact hdart_opp (G.T.nextF e) he1' he2' he3' d hd
    · intro d hd; exact hdart_opp (G.T.prevF e) he1'' he2'' he3'' d hd.symm

/-- In a simple triangulation with `4 ≤ P`, positive vertices are triangle-free, so every
noncritical positive edge `u ~ v` has a regular witness `w` (`deg w = 6`) forming a face `u v w`! -/
lemma noncritical_has_witness (G : PhysPlane D V) (hP4 : 4 ≤ G.toPlaneTri.totalP)
    {u v : V} (hu : 6 < G.deg u) (hv : 6 < G.deg v) (hadj : G.toPlaneTri.adj u v)
    (hnc : ¬ G.isCriticalEdge u v) :
    ∃ w : V, G.deg w = 6 ∧ G.toPlaneTri.boundsFace u v w := by
  rcases hadj with ⟨d, hdu, hdv⟩
  have htf := ((G.cor_bounds).2.2.2 hP4).2.2
  have hnot_both : ¬ (G.deg (G.toPlaneTri.oppLeft d) < 6 ∧ G.deg (G.toPlaneTri.oppRight d) < 6) :=
    fun h => hnc ⟨d, hdu, hdv, hu, hv, h.1, h.2⟩
  have hnot_pos : ∀ w : V, G.toPlaneTri.boundsFace u v w → G.deg w ≤ 6 := by
    intro w hbf
    by_contra hgt; push Not at hgt
    have ⟨_, huw, hvw, _⟩ := G.boundsFace_adj_and_opp hbf
    exact htf u v w (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
      (by unfold PlaneTri.defc; omega) ⟨d, hdu, hdv⟩ hvw (G.toPlaneTri.adj_symm huw)
  have hbfL : G.toPlaneTri.boundsFace u v (G.toPlaneTri.oppLeft d) :=
    Or.inl ⟨d, hdu, hdv, rfl⟩
  have hbfR : G.toPlaneTri.boundsFace u v (G.toPlaneTri.oppRight d) := by
    right; refine ⟨G.T.twin d, hdv, ?_, rfl⟩
    unfold DartTri.head; rw [G.T.twin_invol]; exact hdu
  have hleL := hnot_pos _ hbfL
  have hleR := hnot_pos _ hbfR
  by_cases hL : G.deg (G.toPlaneTri.oppLeft d) < 6
  · have hR : ¬ G.deg (G.toPlaneTri.oppRight d) < 6 := fun h => hnot_both ⟨hL, h⟩
    exact ⟨G.toPlaneTri.oppRight d, by omega, hbfR⟩
  · exact ⟨G.toPlaneTri.oppLeft d, by omega, hbfL⟩

/-- Helper: if `x, y, z ∈ X` bound a face, NO dart with both endpoints in `{x, y, z}` is unsupported in `X`! -/
private lemma not_unsupp_of_face3 (G : PhysPlane D V) {X : Finset V} {x y z : V}
    (hbf : G.toPlaneTri.boundsFace x y z) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    {d : D} (hu : G.T.vert d ∈ ({x, y, z} : Finset V)) (hv : G.T.head d ∈ ({x, y, z} : Finset V))
    (hneL : G.toPlaneTri.oppLeft d ∉ X) (hneR : G.toPlaneTri.oppRight d ∉ X) : False := by
  have ⟨_, _, _, h1, h2, h3⟩ := G.boundsFace_adj_and_opp hbf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact G.no_loop d (hu.trans hv.symm)
  · rcases h1 d (Or.inl ⟨hu, hv⟩) with hL | hR <;> [exact hneL (hL ▸ hz); exact hneR (hR ▸ hz)]
  · rcases h2 d (Or.inl ⟨hu, hv⟩) with hL | hR <;> [exact hneL (hL ▸ hy); exact hneR (hR ▸ hy)]
  · rcases h1 d (Or.inr ⟨hu, hv⟩) with hL | hR <;> [exact hneL (hL ▸ hz); exact hneR (hR ▸ hz)]
  · exact G.no_loop d (hu.trans hv.symm)
  · rcases h3 d (Or.inl ⟨hu, hv⟩) with hL | hR <;> [exact hneL (hL ▸ hx); exact hneR (hR ▸ hx)]
  · rcases h2 d (Or.inr ⟨hu, hv⟩) with hL | hR <;> [exact hneL (hL ▸ hy); exact hneR (hR ▸ hy)]
  · rcases h3 d (Or.inr ⟨hu, hv⟩) with hL | hR <;> [exact hneL (hL ▸ hx); exact hneR (hR ▸ hx)]
  · exact G.no_loop d (hu.trans hv.symm)

/-- Helper: if `x, y, z ∈ X` form a 3-cycle, NO dart with both endpoints in `{x, y, z}` is unsupported in `X`! -/
private lemma not_unsupp_of_tri3 (G : PhysPlane D V) {X : Finset V} {x y z : V}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : G.toPlaneTri.adj x y) (hyz : G.toPlaneTri.adj y z) (hzx : G.toPlaneTri.adj z x)
    {d : D} (hu : G.T.vert d ∈ ({x, y, z} : Finset V)) (hv : G.T.head d ∈ ({x, y, z} : Finset V))
    (hneL : G.toPlaneTri.oppLeft d ∉ X) (hneR : G.toPlaneTri.oppRight d ∉ X) : False :=
  G.not_unsupp_of_face3 (G.three_cycle_facial x y z hxy hyz hzx) hx hy hz hu hv hneL hneR

/-- Helper: if `x, y, z ∈ X` are pairwise adjacent, then ANY dart between two of them is supported in `X`! -/
lemma three_cycle_supports (G : PhysPlane D V) {X : Finset V} {x y z : V}
    (_hx : x ∈ X) (_hy : y ∈ X) (hz : z ∈ X)
    (hxy : G.toPlaneTri.adj x y) (hyz : G.toPlaneTri.adj y z) (hxz : G.toPlaneTri.adj x z)
    {d : D} (hd : G.T.vert d = x ∧ G.T.head d = y ∨ G.T.vert d = y ∧ G.T.head d = x) :
    G.toPlaneTri.oppLeft d ∈ X ∨ G.toPlaneTri.oppRight d ∈ X := by
  have hbf := G.three_cycle_facial x y z hxy hyz (G.toPlaneTri.adj_symm hxz)
  rcases (G.boundsFace_adj_and_opp hbf).2.2.2.1 d hd with hL | hR
  · left; rw [hL]; exact hz
  · right; rw [hR]; exact hz

/-- Standard `a(M) = -1, a(p₁) = a(p₂) = 1` weight contradiction used by `rule_matching` and `rule_isolated`! -/
lemma deg4_disj_two_pos_impossible (G : PhysPlane D V) {M p₁ p₂ : V}
    (hp₁ : 6 < G.deg p₁) (hp₂ : 6 < G.deg p₂) (hp12 : p₁ ≠ p₂) (hno12 : ¬ G.toPlaneTri.adj p₁ p₂)
    (hM4 : G.deg M = 4) (hMp1 : ¬ G.toPlaneTri.adj M p₁) (hMp2 : ¬ G.toPlaneTri.adj M p₂) : False := by
  have hMp1_ne : M ≠ p₁ := fun h => by subst h; omega
  have hMp2_ne : M ≠ p₂ := fun h => by subst h; omega
  let a : V → ℝ := fun v => if v = M then -1 else if v = p₁ ∨ v = p₂ then 1 else 0
  have hM_eq : a M = -1 := by simp [a]
  have hp1_eq : a p₁ = 1 := by simp [a, hMp1_ne.symm]
  have hp2_eq : a p₂ = 1 := by simp [a, hMp2_ne.symm]
  have ha_le1 : ∀ v : V, a v ≤ 1 := fun v => by dsimp only [a]; split_ifs <;> norm_num
  have ha_gem1 : ∀ v : V, -1 ≤ a v := fun v => by dsimp only [a]; split_ifs <;> norm_num
  have ha_ge0_of_neM : ∀ v : V, v ≠ M → 0 ≤ a v := fun v hv => by
    dsimp only [a]; simp only [hv, ↓reduceIte]; split_ifs <;> norm_num
  have ha_le0_of_notP : ∀ v : V, ¬ (v = p₁ ∨ v = p₂) → a v ≤ 0 := fun v hv => by
    dsimp only [a]; split_ifs <;> first | norm_num | exact absurd ‹_› hv
  have hnot_P_adj_P : ∀ u v : V, G.toPlaneTri.adj u v → (u = p₁ ∨ u = p₂) → ¬ (v = p₁ ∨ v = p₂) := by
    intro u v huv hu hv
    have hne : u ≠ v := fun h => by subst h; rcases huv with ⟨e, h1, h2⟩; exact G.no_loop e (h1.trans h2.symm)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · exact hno12 huv
    · exact hno12 (G.toPlaneTri.adj_symm huv)
    · exact hne rfl
  have hnot_M_adj_P : ∀ v : V, G.toPlaneTri.adj M v → ¬ (v = p₁ ∨ v = p₂) := by
    intro v hv hP; rcases hP with rfl | rfl <;> [exact hMp1 hv; exact hMp2 hv]
  have hface : ∀ d : D, G.toPlaneTri.faceExpr a d ≤ 2 := by
    intro d; unfold PlaneTri.faceExpr
    set u := G.T.vert d; set v := G.T.head d; set w := G.toPlaneTri.oppLeft d
    have huw : G.toPlaneTri.adj u w := (G.boundsFace_adj_and_opp (Or.inl ⟨d, rfl, rfl, rfl⟩)).2.1
    have hvw : G.toPlaneTri.adj v w := (G.boundsFace_adj_and_opp (Or.inl ⟨d, rfl, rfl, rfl⟩)).2.2.1
    by_cases hwM : w = M
    · have hu0 : a u ≤ 0 := ha_le0_of_notP u (hnot_M_adj_P u (hwM ▸ G.toPlaneTri.adj_symm huw))
      have hv0 : a v ≤ 0 := ha_le0_of_notP v (hnot_M_adj_P v (hwM ▸ G.toPlaneTri.adj_symm hvw))
      linarith [ha_gem1 w]
    · linarith [ha_le1 u, ha_le1 v, ha_ge0_of_neM w hwM]
  have hedge : ∀ d : D, G.toPlaneTri.edgeExpr a d ≤ 1 := by
    intro d; unfold PlaneTri.edgeExpr
    set u := G.T.vert d; set v := G.T.head d
    set wL := G.toPlaneTri.oppLeft d; set wR := G.toPlaneTri.oppRight d
    have huv : G.toPlaneTri.adj u v := ⟨d, rfl, rfl⟩
    have huwL : G.toPlaneTri.adj u wL := (G.boundsFace_adj_and_opp (Or.inl ⟨d, rfl, rfl, rfl⟩)).2.1
    have hvwL : G.toPlaneTri.adj v wL := (G.boundsFace_adj_and_opp (Or.inl ⟨d, rfl, rfl, rfl⟩)).2.2.1
    have hbfR : G.toPlaneTri.boundsFace v u wR := Or.inl ⟨G.T.twin d, rfl, by unfold DartTri.head; rw [G.T.twin_invol], rfl⟩
    have hvwR : G.toPlaneTri.adj v wR := (G.boundsFace_adj_and_opp hbfR).2.1
    have huwR : G.toPlaneTri.adj u wR := (G.boundsFace_adj_and_opp hbfR).2.2.1
    have hwLR_ne : wL ≠ wR := by
      intro heq
      have h1 : G.T.vert (G.T.prevF d) = G.T.vert (G.T.prevF (G.T.twin d)) := heq
      have h2 := G.no_parallel (G.T.prevF d) (G.T.twin (G.T.nextF (G.T.twin d)))
        (by rw [h1]; exact G.T.vert_nextF (G.T.nextF (G.T.twin d)))
        (by unfold DartTri.head; rw [G.T.twin_invol, ← G.T.vert_nextF (G.T.prevF d), G.T.nextF_prevF,
              G.T.vert_nextF (G.T.twin d), G.T.twin_invol])
      have h3 : G.T.twin (G.T.prevF d) = G.T.nextF (G.T.twin d) := by
        have := congrArg G.T.twin h2; rwa [G.T.twin_invol] at this
      have hrot2 : G.T.rotV^[2] d = d := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        change G.T.twin (G.T.prevF (G.T.twin (G.T.prevF d))) = d
        rw [h3, G.T.prevF_nextF, G.T.twin_invol]
      have h4 := G.deg_ge_four u
      exact G.rotV_inj_lt d 2 (by omega) (by change 2 < G.deg u; omega) hrot2
    by_cases huP : u = p₁ ∨ u = p₂
    · have hv0 : a v ≤ 0 := ha_le0_of_notP v (hnot_P_adj_P u v huv huP)
      have hwL0 : 0 ≤ a wL := ha_ge0_of_neM wL (fun h => hnot_M_adj_P u (h ▸ G.toPlaneTri.adj_symm huwL) huP)
      have hwR0 : 0 ≤ a wR := ha_ge0_of_neM wR (fun h => hnot_M_adj_P u (h ▸ G.toPlaneTri.adj_symm huwR) huP)
      linarith [ha_le1 u]
    · by_cases hvP : v = p₁ ∨ v = p₂
      · have hu0 : a u ≤ 0 := ha_le0_of_notP u huP
        have hwL0 : 0 ≤ a wL := ha_ge0_of_neM wL (fun h => hnot_M_adj_P v (h ▸ G.toPlaneTri.adj_symm hvwL) hvP)
        have hwR0 : 0 ≤ a wR := ha_ge0_of_neM wR (fun h => hnot_M_adj_P v (h ▸ G.toPlaneTri.adj_symm hvwR) hvP)
        linarith [ha_le1 v]
      · have hu0 : a u ≤ 0 := ha_le0_of_notP u huP
        have hv0 : a v ≤ 0 := ha_le0_of_notP v hvP
        by_cases hwLM : wL = M
        · have hwR0 : 0 ≤ a wR := ha_ge0_of_neM wR (fun h => hwLR_ne (hwLM.trans h.symm))
          linarith [ha_gem1 wL]
        · linarith [ha_ge0_of_neM wL hwLM, ha_gem1 wR]
  have hwall : ∀ v ∈ G.wallV, max 0 (a v - a (G.wNext v)) + max 0 (a v - a (G.wPrev v)) ≤ 12 / 5 := by
    intro v hv
    obtain ⟨d, hdv, hdp, hdn, _, _⟩ := G.wall_three_sectors v hv
    have hp_adj : G.toPlaneTri.adj v (G.wPrev v) := ⟨d, hdv, hdp⟩
    have hn_adj : G.toPlaneTri.adj v (G.wNext v) := ⟨G.T.rotV^[3] d, by rw [vert_rotV_iter G.T, hdv], hdn⟩
    have hdrop1 : ∀ w : V, G.toPlaneTri.adj v w → max 0 (a v - a w) ≤ 1 := by
      intro w hvw
      by_cases hvP : v = p₁ ∨ v = p₂
      · have hw0 : 0 ≤ a w := ha_ge0_of_neM w (fun h => hnot_M_adj_P v (h ▸ G.toPlaneTri.adj_symm hvw) hvP)
        exact max_le (by norm_num) (by linarith [ha_le1 v])
      · exact max_le (by norm_num) (by linarith [ha_le0_of_notP v hvP, ha_gem1 w])
    linarith [hdrop1 (G.wNext v) hn_adj, hdrop1 (G.wPrev v) hp_adj]
  have hlt := G.weight_lt_ten_thirds a hface hedge hwall
  have hsig : G.toPlaneTri.sigma a = (-1) * (G.toPlaneTri.defc M : ℝ) +
      (G.toPlaneTri.defc p₁ : ℝ) + (G.toPlaneTri.defc p₂ : ℝ) := by
    rw [G.toPlaneTri.sigma_eq_sum_of_supp_sub a (Finset.subset_union_left (s₂ := ({M, p₁, p₂} : Finset V)))]
    rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := G.suppV)) (fun v _ hv => by
      dsimp only [a]; split_ifs with h1 h2
      · exfalso; exact hv (by simp [h1])
      · exfalso; rcases h2 with rfl | rfl <;> exact hv (by simp)
      · simp)]
    rw [Finset.sum_insert (by simp [hMp1_ne, hMp2_ne]),
        Finset.sum_insert (by simp [hp12]), Finset.sum_singleton, hM_eq, hp1_eq, hp2_eq]
    ring
  have hdM : (G.toPlaneTri.defc M : ℝ) = -2 := by unfold PlaneTri.defc; rw [hM4]; norm_num
  have hdp1 : (1 : ℝ) ≤ (G.toPlaneTri.defc p₁ : ℝ) := by
    unfold PlaneTri.defc; exact_mod_cast (by omega : (1 : ℤ) ≤ (G.deg p₁ : ℤ) - 6)
  have hdp2 : (1 : ℝ) ≤ (G.toPlaneTri.defc p₂ : ℝ) := by
    unfold PlaneTri.defc; exact_mod_cast (by omega : (1 : ℤ) ≤ (G.deg p₂ : ℤ) - 6)
  linarith

/-! ### The four critical-edge rules (`rule_star`, `rule_square`, `rule_matching`, `rule_isolated`) -/

/-- **Star rule** (`rule:star`): if `c` and a set `L` of positive neighbors of `c` have total
defect `≥ 4` (with `4 ≤ P`), at least two spokes `{c, x}` (`x ∈ L`) are critical! -/
theorem rule_star (G : PhysPlane D V) (hP4 : 4 ≤ G.toPlaneTri.totalP)
    {c : V} (hc : 6 < G.deg c) {L : Finset V}
    (hL_pos : ∀ x ∈ L, 6 < G.deg x)
    (hL_adj : ∀ x ∈ L, G.toPlaneTri.adj c x)
    (hsum4 : 4 ≤ G.toPlaneTri.defc c + ∑ x ∈ L, G.toPlaneTri.defc x) :
    2 ≤ (L.filter (fun x => G.isCriticalEdge c x)).card := by
  by_contra hlt; push Not at hlt
  have hc_notL : c ∉ L := fun h => by
    rcases hL_adj c h with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
  set Lcrit := L.filter (fun x => G.isCriticalEdge c x)
  set Lnc := L.filter (fun x => ¬ G.isCriticalEdge c x)
  -- Pick a regular witness `w x` for each `x ∈ Lnc`:
  have hw_ex : ∀ x : V, x ∈ Lnc → ∃ w : V, G.deg w = 6 ∧ G.toPlaneTri.boundsFace c x w := fun x hx =>
    G.noncritical_has_witness hP4 hc (hL_pos x (Finset.mem_filter.mp hx).1)
      (hL_adj x (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2
  let wfn : V → V := fun x => if hx : x ∈ Lnc then (hw_ex x hx).choose else c
  have hw_deg : ∀ x ∈ Lnc, G.deg (wfn x) = 6 := fun x hx => by
    dsimp only [wfn]; rw [dite_eq_left_of_eq_true (eq_true hx)]; exact (hw_ex x hx).choose_spec.1
  have hw_bf : ∀ x ∈ Lnc, G.toPlaneTri.boundsFace c x (wfn x) := fun x hx => by
    dsimp only [wfn]; rw [dite_eq_left_of_eq_true (eq_true hx)]; exact (hw_ex x hx).choose_spec.2
  let X : Finset V := insert c (L ∪ Lnc.image wfn)
  let Eu : Finset (Sym2 V) := Lcrit.image (fun x => s(c, x))
  have hX_link : ∀ v ∈ X, v ≠ c → G.toPlaneTri.adj c v := by
    intro v hv hvc
    simp only [X, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hv
    rcases hv with rfl | hvL | ⟨x, hx, rfl⟩
    · exact absurd rfl hvc
    · exact hL_adj v hvL
    · exact (G.boundsFace_adj_and_opp (hw_bf x hx)).2.1
  have hbin := G.lemma_binary_edges X Eu (fun d hd => by
    rcases hd with ⟨hdu, hdv, hneL, hneR⟩
    generalize hu_eq : G.T.vert d = u at hdu ⊢
    generalize hv_eq : G.T.head d = v at hdv ⊢
    have huv : G.toPlaneTri.adj u v := ⟨d, hu_eq, hv_eq⟩
    have huv_ne : u ≠ v := fun h => G.no_loop d (hu_eq.trans (h.trans hv_eq.symm))
    by_cases huc : u = c
    · subst huc
      simp only [X, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hdv
      rcases hdv with rfl | hvL | ⟨x, hx, hv_eq'⟩
      · exact absurd rfl huv_ne
      · by_cases hcr : G.isCriticalEdge u v
        · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvL, hcr⟩, rfl⟩
        · exfalso
          have hv_nc : v ∈ Lnc := Finset.mem_filter.mpr ⟨hvL, hcr⟩
          have hw_in : wfn v ∈ X := Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv_nc))
          rcases (G.boundsFace_adj_and_opp (hw_bf v hv_nc)).2.2.2.1 d (Or.inl ⟨hu_eq, hv_eq⟩) with hL | hR
          · exact hneL (hL ▸ hw_in)
          · exact hneR (hR ▸ hw_in)
      · exfalso
        have hx_in : x ∈ X := Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1)
        rcases (G.boundsFace_adj_and_opp (hw_bf x hx)).2.2.2.2.1 d (Or.inl ⟨hu_eq, hv_eq.trans hv_eq'.symm⟩) with hL | hR
        · exact hneL (hL ▸ hx_in)
        · exact hneR (hR ▸ hx_in)
    · by_cases hvc : v = c
      · subst hvc
        simp only [X, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hdu
        rcases hdu with rfl | huL | ⟨x, hx, hu_eq'⟩
        · exact absurd rfl huv_ne
        · by_cases hcr : G.isCriticalEdge v u
          · rw [Sym2.eq_swap]; exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huL, hcr⟩, rfl⟩
          · exfalso
            have hu_nc : u ∈ Lnc := Finset.mem_filter.mpr ⟨huL, hcr⟩
            have hw_in : wfn u ∈ X := Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu_nc))
            rcases (G.boundsFace_adj_and_opp (hw_bf u hu_nc)).2.2.2.1 d (Or.inr ⟨hu_eq, hv_eq⟩) with hL | hR
            · exact hneL (hL ▸ hw_in)
            · exact hneR (hR ▸ hw_in)
        · exfalso
          have hx_in : x ∈ X := Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1)
          rcases (G.boundsFace_adj_and_opp (hw_bf x hx)).2.2.2.2.1 d (Or.inr ⟨hu_eq.trans hu_eq'.symm, hv_eq⟩) with hL | hR
          · exact hneL (hL ▸ hx_in)
          · exact hneR (hR ▸ hx_in)
      · exfalso
        have hsup := G.three_cycle_supports hdu hdv (Finset.mem_insert_self c _) huv
          (G.toPlaneTri.adj_symm (hX_link v hdv hvc)) (G.toPlaneTri.adj_symm (hX_link u hdu huc))
          (Or.inl ⟨hu_eq, hv_eq⟩)
        rcases hsup with hL | hR
        · exact hneL hL
        · exact hneR hR)
  have hsum_X : ∑ v ∈ X, G.toPlaneTri.defc v =
      G.toPlaneTri.defc c + ∑ x ∈ L, G.toPlaneTri.defc x := by
    have hsub : insert c L ⊆ X := Finset.insert_subset_insert c Finset.subset_union_left
    have hzero : ∀ v ∈ X, v ∉ insert c L → G.toPlaneTri.defc v = 0 := by
      intro v hv hnot
      simp only [X, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hv
      rcases hv with hvc | hvL | ⟨x, hx, rfl⟩
      · subst hvc; exact absurd (Finset.mem_insert_self v L) hnot
      · exact absurd (Finset.mem_insert_of_mem hvL) hnot
      · unfold PlaneTri.defc; rw [hw_deg x hx]; norm_num
    rw [← Finset.sum_subset hsub hzero, Finset.sum_insert hc_notL]
  have hEu_le : Eu.card ≤ 1 := le_trans Finset.card_image_le (by omega)
  omega

/-- **Four-cycle (square) rule** (`rule:square`): every 4-cycle `[a, b, c, d]` of positive
vertices (when `4 ≤ P`) has at least two critical edges among `{ab, bc, cd, da}`! -/
theorem rule_square (G : PhysPlane D V) (hP4 : 4 ≤ G.toPlaneTri.totalP)
    {a b c d : V} (ha : 6 < G.deg a) (hb : 6 < G.deg b) (hc : 6 < G.deg c) (hd : 6 < G.deg d)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d) (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.toPlaneTri.adj a b) (hbc : G.toPlaneTri.adj b c)
    (hcd : G.toPlaneTri.adj c d) (hda : G.toPlaneTri.adj d a) :
    let cr : Fin 4 → Prop := fun i => match i.val with
      | 0 => G.isCriticalEdge a b | 1 => G.isCriticalEdge b c | 2 => G.isCriticalEdge c d | _ => G.isCriticalEdge d a
    2 ≤ (Finset.univ.filter cr).card := by
  dsimp only
  have htf := ((G.cor_bounds).2.2.2 hP4).2.2
  have hno_ac : ¬ G.toPlaneTri.adj a c := fun h =>
    htf a b c (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
      (by unfold PlaneTri.defc; omega) hab hbc (G.toPlaneTri.adj_symm h)
  have hno_bd : ¬ G.toPlaneTri.adj b d := fun h =>
    htf a b d (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
      (by unfold PlaneTri.defc; omega) hab h hda
  let C : List V := [a, b, c, d]
  have hC : G.toPlaneTri.isChordless C := by
    refine ⟨by simp [C], by simp [C, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne], ?_, ?_⟩
    · intro ⟨k, hk⟩
      have hk4 : k < 4 := hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · exact hab
      · exact hbc
      · exact hcd
      · simp only [C, List.length_cons, List.length_nil]; exact hda
    · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
      have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
      have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
      all_goals first
        | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
        | exact absurd rfl h1'
        | exact absurd rfl h2'
        | exact hno_ac
        | exact fun h => hno_ac (G.toPlaneTri.adj_symm h)
        | exact hno_bd
        | exact fun h => hno_bd (G.toPlaneTri.adj_symm h)
  obtain ⟨M, hM_not, hM4, hM_adj, hM_only⟩ := (G.lemma_cycles_4_5 hC).1 rfl
  have hMa : G.toPlaneTri.adj M a := hM_adj a (by simp [C])
  have hMb : G.toPlaneTri.adj M b := hM_adj b (by simp [C])
  have hMc : G.toPlaneTri.adj M c := hM_adj c (by simp [C])
  have hMd : G.toPlaneTri.adj M d := hM_adj d (by simp [C])
  -- No regular vertex (`deg = 6`) can neighbor two opposite corners `{a, c}` or `{b, d}`!
  have hno_ac_reg : ∀ w : V, G.deg w = 6 → ¬ (G.toPlaneTri.adj a w ∧ G.toPlaneTri.adj c w) := by
    intro w hw ⟨haw, hcw⟩
    have hw_ne_b : w ≠ b := fun h => by subst h; omega
    have hw_ne_d : w ≠ d := fun h => by subst h; omega
    have hw_ne_M : w ≠ M := fun h => by subst h; omega
    have hMb_ne : M ≠ b := fun h => by subst h; omega
    have hMd_ne : M ≠ d := fun h => by subst h; omega
    -- Wait: `{b, d, M, w}` would be 4 common neighbors of nonadjacent `a, c`!
    -- Build the finset `S` of common neighbors of `a, c` via `G.suppV`? Wait: we only know `w, b, d, M`!
    -- Actually `lemma_common_neighbors` needs `S` to be ALL common neighbors, so check via `G.T`:
    -- Every neighbor of `a` is `T.head (rotV^[k] d_a)` for `k < deg a`!
    obtain ⟨da, hda_v⟩ := G.exists_dart a
    let nbrA : Finset V := (Finset.range (G.deg a)).image (fun k => G.T.head (G.T.rotV^[k] da))
    have hmem_nbrA : ∀ z : V, z ∈ nbrA ↔ G.toPlaneTri.adj a z := by
      intro z; simp only [nbrA, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, _, rfl⟩; exact ⟨G.T.rotV^[k] da, by rw [vert_rotV_iter G.T, hda_v], rfl⟩
      · rintro ⟨e, he1, he2⟩
        obtain ⟨k, hk, rfl⟩ := G.rotV_trans da e (hda_v.trans he1.symm)
        exact ⟨k, hda_v ▸ hk, he2⟩
    let S := nbrA.filter (fun z => G.toPlaneTri.adj c z)
    have hS_iff : ∀ z : V, z ∈ S ↔ G.toPlaneTri.adj a z ∧ G.toPlaneTri.adj c z := fun z => by
      simp only [S, Finset.mem_filter, hmem_nbrA]
    have hle3 := (G.lemma_common_neighbors hac_ne hno_ac S hS_iff).1
    have hsub4 : ({b, d, M, w} : Finset V) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hS_iff]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hab, G.toPlaneTri.adj_symm hbc⟩
      · exact ⟨G.toPlaneTri.adj_symm hda, hcd⟩
      · exact ⟨G.toPlaneTri.adj_symm hMa, G.toPlaneTri.adj_symm hMc⟩
      · exact ⟨haw, hcw⟩
    have hcard4 : ({b, d, M, w} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hbd_ne, hMb_ne.symm, hw_ne_b.symm]),
          Finset.card_insert_of_notMem (by simp [hMd_ne.symm, hw_ne_d.symm]),
          Finset.card_pair hw_ne_M.symm]
    have := Finset.card_le_card hsub4
    omega
  have hno_bd_reg : ∀ w : V, G.deg w = 6 → ¬ (G.toPlaneTri.adj b w ∧ G.toPlaneTri.adj d w) := by
    intro w hw ⟨hbw, hdw⟩
    have hw_ne_a : w ≠ a := fun h => by subst h; omega
    have hw_ne_c : w ≠ c := fun h => by subst h; omega
    have hw_ne_M : w ≠ M := fun h => by subst h; omega
    have hMa_ne : M ≠ a := fun h => by subst h; omega
    have hMc_ne : M ≠ c := fun h => by subst h; omega
    obtain ⟨db, hdb_v⟩ := G.exists_dart b
    let nbrB : Finset V := (Finset.range (G.deg b)).image (fun k => G.T.head (G.T.rotV^[k] db))
    have hmem_nbrB : ∀ z : V, z ∈ nbrB ↔ G.toPlaneTri.adj b z := by
      intro z; simp only [nbrB, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, _, rfl⟩; exact ⟨G.T.rotV^[k] db, by rw [vert_rotV_iter G.T, hdb_v], rfl⟩
      · rintro ⟨e, he1, he2⟩
        obtain ⟨k, hk, rfl⟩ := G.rotV_trans db e (hdb_v.trans he1.symm)
        exact ⟨k, hdb_v ▸ hk, he2⟩
    let S := nbrB.filter (fun z => G.toPlaneTri.adj d z)
    have hS_iff : ∀ z : V, z ∈ S ↔ G.toPlaneTri.adj b z ∧ G.toPlaneTri.adj d z := fun z => by
      simp only [S, Finset.mem_filter, hmem_nbrB]
    have hle3 := (G.lemma_common_neighbors hbd_ne hno_bd S hS_iff).1
    have hsub4 : ({a, c, M, w} : Finset V) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hS_iff]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨G.toPlaneTri.adj_symm hab, hda⟩
      · exact ⟨hbc, G.toPlaneTri.adj_symm hcd⟩
      · exact ⟨G.toPlaneTri.adj_symm hMb, G.toPlaneTri.adj_symm hMd⟩
      · exact ⟨hbw, hdw⟩
    have hcard4 : ({a, c, M, w} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hac_ne, hMa_ne.symm, hw_ne_a.symm]),
          Finset.card_insert_of_notMem (by simp [hMc_ne.symm, hw_ne_c.symm]),
          Finset.card_pair hw_ne_M.symm]
    have := Finset.card_le_card hsub4
    omega
  -- Helper: if two witnesses `X` (on `ab`) and `Y` (on `cd`) are adjacent, then BOTH `bc` and `da` are critical!
  have hopp_meet_crit : ∀ {X Y : V}, G.deg X = 6 → G.deg Y = 6 →
      G.toPlaneTri.boundsFace a b X → G.toPlaneTri.boundsFace c d Y →
      G.toPlaneTri.adj X Y → G.isCriticalEdge b c ∧ G.isCriticalEdge d a := by
    intro X Y hX6 hY6 hbfX hbfY hXY
    have ⟨_, hXa, hXb, _⟩ := G.boundsFace_adj_and_opp hbfX
    have ⟨_, hYc, hYd, _⟩ := G.boundsFace_adj_and_opp hbfY
    have hXY_ne : X ≠ Y := fun h => by subst h; exact hno_ac_reg X hX6 ⟨hXa, hYc⟩
    have hX_ne_a : X ≠ a := fun h => by subst h; omega
    have hX_ne_b : X ≠ b := fun h => by subst h; omega
    have hX_ne_c : X ≠ c := fun h => by subst h; omega
    have hX_ne_d : X ≠ d := fun h => by subst h; omega
    have hY_ne_a : Y ≠ a := fun h => by subst h; omega
    have hY_ne_b : Y ≠ b := fun h => by subst h; omega
    have hY_ne_c : Y ≠ c := fun h => by subst h; omega
    have hY_ne_d : Y ≠ d := fun h => by subst h; omega
    have hno_Xc : ¬ G.toPlaneTri.adj X c := fun h => hno_ac_reg X hX6 ⟨hXa, G.toPlaneTri.adj_symm h⟩
    have hno_Xd : ¬ G.toPlaneTri.adj X d := fun h => hno_bd_reg X hX6 ⟨hXb, G.toPlaneTri.adj_symm h⟩
    have hno_Ya : ¬ G.toPlaneTri.adj Y a := fun h => hno_ac_reg Y hY6 ⟨G.toPlaneTri.adj_symm h, hYc⟩
    have hno_Yb : ¬ G.toPlaneTri.adj Y b := fun h => hno_bd_reg Y hY6 ⟨G.toPlaneTri.adj_symm h, hYd⟩
    -- Chordless square `[X, b, c, Y]` gives deg-4 center `M₁ ≠ M` opposite `bc`!
    have hC1 : G.toPlaneTri.isChordless [X, b, c, Y] := by
      refine ⟨by simp, by simp [hX_ne_b, hX_ne_c, hXY_ne, hbc_ne, hY_ne_b.symm, hY_ne_c.symm], ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact G.toPlaneTri.adj_symm hXb
        · exact hbc
        · exact hYc
        · simp only [List.length_cons, List.length_nil]; exact G.toPlaneTri.adj_symm hXY
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
          | exact absurd rfl h1' | exact absurd rfl h2'
          | exact hno_Xc | exact fun h => hno_Xc (G.toPlaneTri.adj_symm h)
          | exact hno_Yb | exact fun h => hno_Yb (G.toPlaneTri.adj_symm h)
    obtain ⟨M₁, _, hM1_4, hM1_adj, _⟩ := (G.lemma_cycles_4_5 hC1).1 rfl
    have hM1_ne_M : M₁ ≠ M := by
      intro h; subst h
      have hX_in := hM_only X (hM1_adj X (by simp))
      simp only [C, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hX_in
      rcases hX_in with rfl | rfl | rfl | rfl <;> omega
    have hbc_crit : G.isCriticalEdge b c := by
      rcases hbc with ⟨e, he1, he2⟩
      have hbfM := G.three_cycle_facial b c M ⟨e, he1, he2⟩ (G.toPlaneTri.adj_symm hMc) hMb
      have hbfM1 := G.three_cycle_facial b c M₁ ⟨e, he1, he2⟩ (G.toPlaneTri.adj_symm (hM1_adj c (by simp))) (hM1_adj b (by simp))
      have hM_opp := (G.boundsFace_adj_and_opp hbfM).2.2.2.1 e (Or.inl ⟨he1, he2⟩)
      have hM1_opp := (G.boundsFace_adj_and_opp hbfM1).2.2.2.1 e (Or.inl ⟨he1, he2⟩)
      refine ⟨e, he1, he2, hb, hc, ?_, ?_⟩
      · rcases hM_opp with h1 | h1 <;> rcases hM1_opp with h2 | h2
        · exact absurd (h2.symm.trans h1) hM1_ne_M
        · rw [h1]; omega
        · rw [h2]; omega
        · exact absurd (h2.symm.trans h1) hM1_ne_M
      · rcases hM_opp with h1 | h1 <;> rcases hM1_opp with h2 | h2
        · exact absurd (h2.symm.trans h1) hM1_ne_M
        · rw [h2]; omega
        · rw [h1]; omega
        · exact absurd (h2.symm.trans h1) hM1_ne_M
    -- Chordless square `[X, a, d, Y]` gives deg-4 center `M₂ ≠ M` opposite `da`!
    have hC2 : G.toPlaneTri.isChordless [X, a, d, Y] := by
      refine ⟨by simp, by simp [hX_ne_a, hX_ne_d, hXY_ne, had_ne, hY_ne_a.symm, hY_ne_d.symm], ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact G.toPlaneTri.adj_symm hXa
        · exact G.toPlaneTri.adj_symm hda
        · exact hYd
        · simp only [List.length_cons, List.length_nil]; exact G.toPlaneTri.adj_symm hXY
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
          | exact absurd rfl h1' | exact absurd rfl h2'
          | exact hno_Xd | exact fun h => hno_Xd (G.toPlaneTri.adj_symm h)
          | exact hno_Ya | exact fun h => hno_Ya (G.toPlaneTri.adj_symm h)
    obtain ⟨M₂, _, hM2_4, hM2_adj, _⟩ := (G.lemma_cycles_4_5 hC2).1 rfl
    have hM2_ne_M : M₂ ≠ M := by
      intro h; subst h
      have hX_in := hM_only X (hM2_adj X (by simp))
      simp only [C, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hX_in
      rcases hX_in with rfl | rfl | rfl | rfl <;> omega
    have hda_crit : G.isCriticalEdge d a := by
      rcases hda with ⟨e, he1, he2⟩
      have hbfM := G.three_cycle_facial d a M ⟨e, he1, he2⟩ (G.toPlaneTri.adj_symm hMa) hMd
      have hbfM2 := G.three_cycle_facial d a M₂ ⟨e, he1, he2⟩ (G.toPlaneTri.adj_symm (hM2_adj a (by simp))) (hM2_adj d (by simp))
      have hM_opp := (G.boundsFace_adj_and_opp hbfM).2.2.2.1 e (Or.inl ⟨he1, he2⟩)
      have hM2_opp := (G.boundsFace_adj_and_opp hbfM2).2.2.2.1 e (Or.inl ⟨he1, he2⟩)
      refine ⟨e, he1, he2, hd, ha, ?_, ?_⟩
      · rcases hM_opp with h1 | h1 <;> rcases hM2_opp with h2 | h2
        · exact absurd (h2.symm.trans h1) hM2_ne_M
        · rw [h1]; omega
        · rw [h2]; omega
        · exact absurd (h2.symm.trans h1) hM2_ne_M
      · rcases hM_opp with h1 | h1 <;> rcases hM2_opp with h2 | h2
        · exact absurd (h2.symm.trans h1) hM2_ne_M
        · rw [h2]; omega
        · rw [h1]; omega
        · exact absurd (h2.symm.trans h1) hM2_ne_M
    exact ⟨hbc_crit, hda_crit⟩
  -- Same for the other pair `bc, da`!
  have hopp_meet_crit2 : ∀ {X Y : V}, G.deg X = 6 → G.deg Y = 6 →
      G.toPlaneTri.boundsFace b c X → G.toPlaneTri.boundsFace d a Y →
      G.toPlaneTri.adj X Y → G.isCriticalEdge c d ∧ G.isCriticalEdge a b := by
    intro X Y hX6 hY6 hbfX hbfY hXY
    have ⟨_, hXb, hXc, _⟩ := G.boundsFace_adj_and_opp hbfX
    have ⟨_, hYd, hYa, _⟩ := G.boundsFace_adj_and_opp hbfY
    have hXY_ne : X ≠ Y := fun h => by subst h; exact hno_bd_reg X hX6 ⟨hXb, hYd⟩
    have hX_ne_a : X ≠ a := fun h => by subst h; omega
    have hX_ne_b : X ≠ b := fun h => by subst h; omega
    have hX_ne_c : X ≠ c := fun h => by subst h; omega
    have hX_ne_d : X ≠ d := fun h => by subst h; omega
    have hY_ne_a : Y ≠ a := fun h => by subst h; omega
    have hY_ne_b : Y ≠ b := fun h => by subst h; omega
    have hY_ne_c : Y ≠ c := fun h => by subst h; omega
    have hY_ne_d : Y ≠ d := fun h => by subst h; omega
    have hno_Xd : ¬ G.toPlaneTri.adj X d := fun h => hno_bd_reg X hX6 ⟨hXb, G.toPlaneTri.adj_symm h⟩
    have hno_Xa : ¬ G.toPlaneTri.adj X a := fun h => hno_ac_reg X hX6 ⟨G.toPlaneTri.adj_symm h, hXc⟩
    have hno_Yb : ¬ G.toPlaneTri.adj Y b := fun h => hno_bd_reg Y hY6 ⟨G.toPlaneTri.adj_symm h, hYd⟩
    have hno_Yc : ¬ G.toPlaneTri.adj Y c := fun h => hno_ac_reg Y hY6 ⟨hYa, G.toPlaneTri.adj_symm h⟩
    have hC1 : G.toPlaneTri.isChordless [X, c, d, Y] := by
      refine ⟨by simp, by simp [hX_ne_c, hX_ne_d, hXY_ne, hcd_ne, hY_ne_c.symm, hY_ne_d.symm], ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact G.toPlaneTri.adj_symm hXc
        · exact hcd
        · exact hYd
        · simp only [List.length_cons, List.length_nil]; exact G.toPlaneTri.adj_symm hXY
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
          | exact absurd rfl h1' | exact absurd rfl h2'
          | exact hno_Xd | exact fun h => hno_Xd (G.toPlaneTri.adj_symm h)
          | exact hno_Yc | exact fun h => hno_Yc (G.toPlaneTri.adj_symm h)
    obtain ⟨M₁, _, hM1_4, hM1_adj, _⟩ := (G.lemma_cycles_4_5 hC1).1 rfl
    have hM1_ne_M : M₁ ≠ M := by
      intro h; subst h
      have hX_in := hM_only X (hM1_adj X (by simp))
      simp only [C, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hX_in
      rcases hX_in with rfl | rfl | rfl | rfl <;> omega
    have hcd_crit : G.isCriticalEdge c d := by
      rcases hcd with ⟨e, he1, he2⟩
      have hbfM := G.three_cycle_facial c d M ⟨e, he1, he2⟩ (G.toPlaneTri.adj_symm hMd) hMc
      have hbfM1 := G.three_cycle_facial c d M₁ ⟨e, he1, he2⟩ (G.toPlaneTri.adj_symm (hM1_adj d (by simp))) (hM1_adj c (by simp))
      have hM_opp := (G.boundsFace_adj_and_opp hbfM).2.2.2.1 e (Or.inl ⟨he1, he2⟩)
      have hM1_opp := (G.boundsFace_adj_and_opp hbfM1).2.2.2.1 e (Or.inl ⟨he1, he2⟩)
      refine ⟨e, he1, he2, hc, hd, ?_, ?_⟩
      · rcases hM_opp with h1 | h1 <;> rcases hM1_opp with h2 | h2
        · exact absurd (h2.symm.trans h1) hM1_ne_M
        · rw [h1]; omega
        · rw [h2]; omega
        · exact absurd (h2.symm.trans h1) hM1_ne_M
      · rcases hM_opp with h1 | h1 <;> rcases hM1_opp with h2 | h2
        · exact absurd (h2.symm.trans h1) hM1_ne_M
        · rw [h2]; omega
        · rw [h1]; omega
        · exact absurd (h2.symm.trans h1) hM1_ne_M
    have hC2 : G.toPlaneTri.isChordless [X, b, a, Y] := by
      refine ⟨by simp, by simp [hX_ne_b, hX_ne_a, hXY_ne, hab_ne.symm, hY_ne_b.symm, hY_ne_a.symm], ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact G.toPlaneTri.adj_symm hXb
        · exact G.toPlaneTri.adj_symm hab
        · exact hYa
        · simp only [List.length_cons, List.length_nil]; exact G.toPlaneTri.adj_symm hXY
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1; have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
          | exact absurd rfl h1' | exact absurd rfl h2'
          | exact hno_Xa | exact fun h => hno_Xa (G.toPlaneTri.adj_symm h)
          | exact hno_Yb | exact fun h => hno_Yb (G.toPlaneTri.adj_symm h)
    obtain ⟨M₂, _, hM2_4, hM2_adj, _⟩ := (G.lemma_cycles_4_5 hC2).1 rfl
    have hM2_ne_M : M₂ ≠ M := by
      intro h; subst h
      have hX_in := hM_only X (hM2_adj X (by simp))
      simp only [C, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hX_in
      rcases hX_in with rfl | rfl | rfl | rfl <;> omega
    have hab_crit : G.isCriticalEdge a b := by
      rcases hab with ⟨e, he1, he2⟩
      have hbfM := G.three_cycle_facial a b M ⟨e, he1, he2⟩ (G.toPlaneTri.adj_symm hMb) hMa
      have hbfM2 := G.three_cycle_facial a b M₂ ⟨e, he1, he2⟩ (G.toPlaneTri.adj_symm (hM2_adj b (by simp))) (hM2_adj a (by simp))
      have hM_opp := (G.boundsFace_adj_and_opp hbfM).2.2.2.1 e (Or.inl ⟨he1, he2⟩)
      have hM2_opp := (G.boundsFace_adj_and_opp hbfM2).2.2.2.1 e (Or.inl ⟨he1, he2⟩)
      refine ⟨e, he1, he2, ha, hb, ?_, ?_⟩
      · rcases hM_opp with h1 | h1 <;> rcases hM2_opp with h2 | h2
        · exact absurd (h2.symm.trans h1) hM2_ne_M
        · rw [h1]; omega
        · rw [h2]; omega
        · exact absurd (h2.symm.trans h1) hM2_ne_M
      · rcases hM_opp with h1 | h1 <;> rcases hM2_opp with h2 | h2
        · exact absurd (h2.symm.trans h1) hM2_ne_M
        · rw [h2]; omega
        · rw [h1]; omega
        · exact absurd (h2.symm.trans h1) hM2_ne_M
    exact ⟨hcd_crit, hab_crit⟩
  -- Suppose `< 2` of the 4 rim edges are critical!
  by_contra hlt; push Not at hlt
  set cr : Fin 4 → Prop := fun i => match i.val with
    | 0 => G.isCriticalEdge a b | 1 => G.isCriticalEdge b c | 2 => G.isCriticalEdge c d | _ => G.isCriticalEdge d a
  let end1 : Fin 4 → V := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
  let end2 : Fin 4 → V := fun i => match i.val with | 0 => b | 1 => c | 2 => d | _ => a
  have hcr_le1 : (Finset.univ.filter cr).card ≤ 1 := Nat.lt_succ_iff.mp hlt
  have hw_ex : ∀ i : Fin 4, ¬ cr i → ∃ w : V, G.deg w = 6 ∧ G.toPlaneTri.boundsFace (end1 i) (end2 i) w := by
    intro i hnc
    fin_cases i
    · exact G.noncritical_has_witness hP4 ha hb hab hnc
    · exact G.noncritical_has_witness hP4 hb hc hbc hnc
    · exact G.noncritical_has_witness hP4 hc hd hcd hnc
    · exact G.noncritical_has_witness hP4 hd ha hda hnc
  let wfn : Fin 4 → V := fun i => if h : ¬ cr i then (hw_ex i h).choose else a
  have hw_deg : ∀ i : Fin 4, (h : ¬ cr i) → G.deg (wfn i) = 6 := fun i h => by
    dsimp only [wfn]; rw [dite_eq_left_of_eq_true (eq_true h)]; exact (hw_ex i h).choose_spec.1
  have hw_bf : ∀ i : Fin 4, (h : ¬ cr i) → G.toPlaneTri.boundsFace (end1 i) (end2 i) (wfn i) := fun i h => by
    dsimp only [wfn]; rw [dite_eq_left_of_eq_true (eq_true h)]; exact (hw_ex i h).choose_spec.2
  -- Opposite witnesses cannot be adjacent (otherwise 2 critical edges exist, contradicting `hcr_le1`)!
  have hno_02 : ∀ (h0 : ¬ cr 0) (h2 : ¬ cr 2), ¬ G.toPlaneTri.adj (wfn 0) (wfn 2) := by
    intro h0 h2 hadj
    have ⟨h1c, h3c⟩ := hopp_meet_crit (hw_deg 0 h0) (hw_deg 2 h2) (hw_bf 0 h0) (hw_bf 2 h2) hadj
    have hsub : ({(1 : Fin 4), 3} : Finset (Fin 4)) ⊆ Finset.univ.filter cr := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1c⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3c⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at this; omega
  have hno_13 : ∀ (h1 : ¬ cr 1) (h3 : ¬ cr 3), ¬ G.toPlaneTri.adj (wfn 1) (wfn 3) := by
    intro h1 h3 hadj
    have ⟨h2c, h0c⟩ := hopp_meet_crit2 (hw_deg 1 h1) (hw_deg 3 h3) (hw_bf 1 h1) (hw_bf 3 h3) hadj
    have hsub : ({(0 : Fin 4), 2} : Finset (Fin 4)) ⊆ Finset.univ.filter cr := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0c⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2c⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at this; omega
  -- Mark `{a, b, c, d}` plus all noncritical witnesses:
  set Inc := Finset.univ.filter (fun i : Fin 4 => ¬ cr i)
  set Icr := Finset.univ.filter cr
  let X : Finset V := ({a, b, c, d} : Finset V) ∪ Inc.image wfn
  let Eu : Finset (Sym2 V) := Icr.image (fun i => s(end1 i, end2 i))
  have hbin := G.lemma_binary_edges X Eu (fun d' hd => by
    rcases hd with ⟨hdu, hdv, hneL, hneR⟩
    have hrim_adj : ∀ i : Fin 4, ∀ (hni : ¬ cr i),
        G.toPlaneTri.adj (end1 i) (wfn i) ∧ G.toPlaneTri.adj (end2 i) (wfn i) := fun i hni =>
      ⟨(G.boundsFace_adj_and_opp (hw_bf i hni)).2.1, (G.boundsFace_adj_and_opp (hw_bf i hni)).2.2.1⟩
    have hrim_in : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X :=
      ⟨Finset.mem_union_left _ (by simp), Finset.mem_union_left _ (by simp),
       Finset.mem_union_left _ (by simp), Finset.mem_union_left _ (by simp)⟩
    have hw_not_opp : ∀ (i : Fin 4) (hni : ¬ cr i) (z : V), z ∈ ({a, b, c, d} : Finset V) →
        G.toPlaneTri.adj (wfn i) z → z = end1 i ∨ z = end2 i := by
      intro i hni z hz hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have hd6 := hw_deg i hni
      have ⟨h1, h2⟩ := hrim_adj i hni
      fin_cases i
      · dsimp only [end1, end2] at h1 h2 ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd ⟨h1, G.toPlaneTri.adj_symm hadj⟩ (hno_ac_reg _ hd6)
        · exact absurd ⟨h2, G.toPlaneTri.adj_symm hadj⟩ (hno_bd_reg _ hd6)
      · dsimp only [end1, end2] at h1 h2 ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact absurd ⟨G.toPlaneTri.adj_symm hadj, h2⟩ (hno_ac_reg _ hd6)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd ⟨h1, G.toPlaneTri.adj_symm hadj⟩ (hno_bd_reg _ hd6)
      · dsimp only [end1, end2] at h1 h2 ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact absurd ⟨G.toPlaneTri.adj_symm hadj, h1⟩ (hno_ac_reg _ hd6)
        · exact absurd ⟨G.toPlaneTri.adj_symm hadj, h2⟩ (hno_bd_reg _ hd6)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · dsimp only [end1, end2] at h1 h2 ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr rfl
        · exact absurd ⟨G.toPlaneTri.adj_symm hadj, h1⟩ (hno_bd_reg _ hd6)
        · exact absurd ⟨h2, G.toPlaneTri.adj_symm hadj⟩ (hno_ac_reg _ hd6)
        · exact Or.inl rfl
    have hcheck_rim : ∀ i : Fin 4,
        (G.T.vert d' = end1 i ∧ G.T.head d' = end2 i ∨ G.T.vert d' = end2 i ∧ G.T.head d' = end1 i) →
        s(G.T.vert d', G.T.head d') ∈ Eu := by
      intro i hp
      by_cases hci : cr i
      · refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, ?_⟩
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
      · exfalso
        have hw_in : wfn i ∈ X := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩))
        rcases (G.boundsFace_adj_and_opp (hw_bf i hci)).2.2.2.1 d' hp with hL | hR
        · exact hneL (hL ▸ hw_in)
        · exact hneR (hR ▸ hw_in)
    have huv : G.toPlaneTri.adj (G.T.vert d') (G.T.head d') := ⟨d', rfl, rfl⟩
    simp only [X, Inc, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hdu hdv
    rcases hdu with huR | ⟨i, hni, hui⟩
    · rcases hdv with hvR | ⟨j, hnj, hvj⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huR hvR
        rcases huR with hu | hu | hu | hu <;> rcases hvR with hv | hv | hv | hv
        · exact absurd (hu.trans hv.symm) (G.no_loop d')
        · exact hcheck_rim 0 (Or.inl ⟨hu, hv⟩)
        · exact absurd ⟨d', hu, hv⟩ hno_ac
        · exact hcheck_rim 3 (Or.inr ⟨hu, hv⟩)
        · exact hcheck_rim 0 (Or.inr ⟨hu, hv⟩)
        · exact absurd (hu.trans hv.symm) (G.no_loop d')
        · exact hcheck_rim 1 (Or.inl ⟨hu, hv⟩)
        · exact absurd ⟨d', hu, hv⟩ hno_bd
        · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hno_ac
        · exact hcheck_rim 1 (Or.inr ⟨hu, hv⟩)
        · exact absurd (hu.trans hv.symm) (G.no_loop d')
        · exact hcheck_rim 2 (Or.inl ⟨hu, hv⟩)
        · exact hcheck_rim 3 (Or.inl ⟨hu, hv⟩)
        · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hno_bd
        · exact hcheck_rim 2 (Or.inr ⟨hu, hv⟩)
        · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · exfalso
        have hwa : G.toPlaneTri.adj (wfn j) (G.T.vert d') := hvj ▸ G.toPlaneTri.adj_symm huv
        have he1_in : end1 j ∈ X := by fin_cases j <;> simp [end1, hrim_in]
        have he2_in : end2 j ∈ X := by fin_cases j <;> simp [end2, hrim_in]
        have hw_in : wfn j ∈ X := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩))
        rcases hw_not_opp j hnj (G.T.vert d') huR hwa with hu1 | hu2
        · exact G.not_unsupp_of_face3 (hw_bf j hnj) he1_in he2_in hw_in
            (by simp [hu1]) (by simp [hvj]) hneL hneR
        · exact G.not_unsupp_of_face3 (hw_bf j hnj) he1_in he2_in hw_in
            (by simp [hu2]) (by simp [hvj]) hneL hneR
    · rcases hdv with hvR | ⟨j, hnj, hvj⟩
      · exfalso
        have hwa : G.toPlaneTri.adj (wfn i) (G.T.head d') := hui ▸ huv
        have he1_in : end1 i ∈ X := by fin_cases i <;> simp [end1, hrim_in]
        have he2_in : end2 i ∈ X := by fin_cases i <;> simp [end2, hrim_in]
        have hw_in : wfn i ∈ X := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩))
        rcases hw_not_opp i hni (G.T.head d') hvR hwa with hv1 | hv2
        · exact G.not_unsupp_of_face3 (hw_bf i hni) he1_in he2_in hw_in
            (by simp [hui]) (by simp [hv1]) hneL hneR
        · exact G.not_unsupp_of_face3 (hw_bf i hni) he1_in he2_in hw_in
            (by simp [hui]) (by simp [hv2]) hneL hneR
      · exfalso
        have hw_u_in : wfn i ∈ X := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩))
        have hw_v_in : wfn j ∈ X := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩))
        have hww : G.toPlaneTri.adj (wfn i) (wfn j) := ⟨d', hui.symm, hvj.symm⟩
        have hww_ne : wfn i ≠ wfn j := fun h => G.no_loop d' (hui.symm.trans (h.trans hvj))
        have hi_adj := hrim_adj i hni
        have hj_adj := hrim_adj j hnj
        have hkill : ∀ c0 ∈ X, G.toPlaneTri.adj c0 (wfn i) → G.toPlaneTri.adj c0 (wfn j) → False :=
          fun c0 hc0 hci hcj =>
            G.not_unsupp_of_tri3 hw_u_in hw_v_in hc0 hww (G.toPlaneTri.adj_symm hcj) hci
              (by simp [hui]) (by simp [hvj]) hneL hneR
        fin_cases i <;> fin_cases j <;> dsimp only [end1, end2] at hi_adj hj_adj
        · exact hww_ne rfl
        · exact hkill b hrim_in.2.1 hi_adj.2 hj_adj.1
        · exact hno_02 hni hnj hww
        · exact hkill a hrim_in.1 hi_adj.1 hj_adj.2
        · exact hkill b hrim_in.2.1 hi_adj.1 hj_adj.2
        · exact hww_ne rfl
        · exact hkill c hrim_in.2.2.1 hi_adj.2 hj_adj.1
        · exact hno_13 hni hnj hww
        · exact hno_02 hnj hni (G.toPlaneTri.adj_symm hww)
        · exact hkill c hrim_in.2.2.1 hi_adj.1 hj_adj.2
        · exact hww_ne rfl
        · exact hkill d hrim_in.2.2.2 hi_adj.2 hj_adj.1
        · exact hkill a hrim_in.1 hi_adj.2 hj_adj.1
        · exact hno_13 hnj hni (G.toPlaneTri.adj_symm hww)
        · exact hkill d hrim_in.2.2.2 hi_adj.1 hj_adj.2
        · exact hww_ne rfl)
  have hsum_X : 4 ≤ ∑ v ∈ X, G.toPlaneTri.defc v := by
    have hsub : ({a, b, c, d} : Finset V) ⊆ X := Finset.subset_union_left
    have hzero : ∀ v ∈ X, v ∉ ({a, b, c, d} : Finset V) → G.toPlaneTri.defc v = 0 := by
      intro v hv hnot
      rcases Finset.mem_union.mp hv with hvR | hvW
      · exact absurd hvR hnot
      · rcases Finset.mem_image.mp hvW with ⟨i, hi, rfl⟩
        unfold PlaneTri.defc; rw [hw_deg i (Finset.mem_filter.mp hi).2]; norm_num
    rw [← Finset.sum_subset hsub hzero,
        Finset.sum_insert (by simp [hab_ne, hac_ne, had_ne]),
        Finset.sum_insert (by simp [hbc_ne, hbd_ne]),
        Finset.sum_insert (by simp [hcd_ne]), Finset.sum_singleton]
    unfold PlaneTri.defc; omega
  have hEu_le : Eu.card ≤ 1 := le_trans Finset.card_image_le (by omega)
  omega

/-- **Two disjoint edges rule** (`rule:matching`): if `A, B, C, D` are positive vertices inducing
`2 K₂` (edges `AB, CD` only), at least one of `AB, CD` is critical! -/
theorem rule_matching (G : PhysPlane D V) (hP4 : 4 ≤ G.toPlaneTri.totalP)
    {A B C D_v : V}
    (hA : 6 < G.deg A) (hB : 6 < G.deg B) (hC : 6 < G.deg C) (hD : 6 < G.deg D_v)
    (hAB_ne : A ≠ B) (hAC_ne : A ≠ C) (hAD_ne : A ≠ D_v)
    (hBC_ne : B ≠ C) (hBD_ne : B ≠ D_v) (hCD_ne : C ≠ D_v)
    (hAB : G.toPlaneTri.adj A B) (hCD : G.toPlaneTri.adj C D_v)
    (hnoAC : ¬ G.toPlaneTri.adj A C) (hnoAD : ¬ G.toPlaneTri.adj A D_v)
    (hnoBC : ¬ G.toPlaneTri.adj B C) (hnoBD : ¬ G.toPlaneTri.adj B D_v) :
    G.isCriticalEdge A B ∨ G.isCriticalEdge C D_v := by
  by_contra hnc; push Not at hnc
  obtain ⟨U, hU6, hbfU⟩ := G.noncritical_has_witness hP4 hA hB hAB hnc.1
  obtain ⟨V', hV6, hbfV⟩ := G.noncritical_has_witness hP4 hC hD hCD hnc.2
  have ⟨_, hAU, hBU, _⟩ := G.boundsFace_adj_and_opp hbfU
  have ⟨_, hCV, hDV, _⟩ := G.boundsFace_adj_and_opp hbfV
  have hU_not4 : U ∉ ({A, B, C, D_v} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl | rfl) <;> omega
  have hV_not4 : V' ∉ ({A, B, C, D_v} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl | rfl) <;> omega
  have hsum4 : 4 ≤ ∑ v ∈ ({A, B, C, D_v} : Finset V), G.toPlaneTri.defc v := by
    rw [Finset.sum_insert (by simp [hAB_ne, hAC_ne, hAD_ne]),
        Finset.sum_insert (by simp [hBC_ne, hBD_ne]),
        Finset.sum_insert (by simp [hCD_ne]), Finset.sum_singleton]
    unfold PlaneTri.defc; omega
  -- Helper: if `U` neighbors BOTH or NEITHER of `C, D_v`, mark `{A, B, C, D_v, U}` → at most 1 unsupported edge (`CD`)!
  have hU_both_or_none : (G.toPlaneTri.adj U C ↔ G.toPlaneTri.adj U D_v) → False := by
    intro hiff
    let X : Finset V := {U, A, B, C, D_v}
    let Eu : Finset (Sym2 V) := {s(C, D_v)}
    have hbin := G.lemma_binary_edges X Eu (fun d' hd => by
      rcases hd with ⟨hdu, hdv, hneL, hneR⟩
      have hX_in : U ∈ X ∧ A ∈ X ∧ B ∈ X ∧ C ∈ X ∧ D_v ∈ X := by simp [X]
      have hnoABU : G.T.vert d' ∈ ({A, B, U} : Finset V) → G.T.head d' ∈ ({A, B, U} : Finset V) → False :=
        fun h1 h2 => G.not_unsupp_of_face3 hbfU hX_in.2.1 hX_in.2.2.1 hX_in.1 h1 h2 hneL hneR
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hdu hdv
      rcases hdu with hu | hu | hu | hu | hu <;> rcases hdv with hv | hv | hv | hv | hv
      · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · exact absurd (by simp [hu]) (fun h => hnoABU h (by simp [hv]))
      · exact absurd (by simp [hu]) (fun h => hnoABU h (by simp [hv]))
      · exfalso; have hUC : G.toPlaneTri.adj U C := ⟨d', hu, hv⟩
        exact G.not_unsupp_of_tri3 hX_in.1 hX_in.2.2.2.1 hX_in.2.2.2.2 hUC hCD (G.toPlaneTri.adj_symm (hiff.mp hUC))
          (by simp [hu]) (by simp [hv]) hneL hneR
      · exfalso; have hUD : G.toPlaneTri.adj U D_v := ⟨d', hu, hv⟩
        exact G.not_unsupp_of_tri3 hX_in.1 hX_in.2.2.2.1 hX_in.2.2.2.2 (hiff.mpr hUD) hCD (G.toPlaneTri.adj_symm hUD)
          (by simp [hu]) (by simp [hv]) hneL hneR
      · exact absurd (by simp [hu]) (fun h => hnoABU h (by simp [hv]))
      · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · exact absurd (by simp [hu]) (fun h => hnoABU h (by simp [hv]))
      · exact absurd ⟨d', hu, hv⟩ hnoAC
      · exact absurd ⟨d', hu, hv⟩ hnoAD
      · exact absurd (by simp [hu]) (fun h => hnoABU h (by simp [hv]))
      · exact absurd (by simp [hu]) (fun h => hnoABU h (by simp [hv]))
      · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · exact absurd ⟨d', hu, hv⟩ hnoBC
      · exact absurd ⟨d', hu, hv⟩ hnoBD
      · exfalso; have hUC : G.toPlaneTri.adj U C := G.toPlaneTri.adj_symm ⟨d', hu, hv⟩
        exact G.not_unsupp_of_tri3 hX_in.1 hX_in.2.2.2.1 hX_in.2.2.2.2 hUC hCD (G.toPlaneTri.adj_symm (hiff.mp hUC))
          (by simp [hu]) (by simp [hv]) hneL hneR
      · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoAC
      · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoBC
      · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · rw [hu, hv]; exact Finset.mem_singleton_self _
      · exfalso; have hUD : G.toPlaneTri.adj U D_v := G.toPlaneTri.adj_symm ⟨d', hu, hv⟩
        exact G.not_unsupp_of_tri3 hX_in.1 hX_in.2.2.2.1 hX_in.2.2.2.2 (hiff.mpr hUD) hCD (G.toPlaneTri.adj_symm hUD)
          (by simp [hu]) (by simp [hv]) hneL hneR
      · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoAD
      · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoBD
      · rw [hu, hv, Sym2.eq_swap]; exact Finset.mem_singleton_self _
      · exact absurd (hu.trans hv.symm) (G.no_loop d'))
    have hsumX : ∑ v ∈ X, G.toPlaneTri.defc v = ∑ v ∈ ({A, B, C, D_v} : Finset V), G.toPlaneTri.defc v := by
      dsimp only [X]; rw [Finset.sum_insert hU_not4]
      have : G.toPlaneTri.defc U = 0 := by unfold PlaneTri.defc; rw [hU6]; norm_num
      omega
    have hEu : Eu.card = 1 := Finset.card_singleton _
    omega
  have hV_both_or_none : (G.toPlaneTri.adj V' A ↔ G.toPlaneTri.adj V' B) → False := by
    intro hiff
    let X : Finset V := {V', A, B, C, D_v}
    let Eu : Finset (Sym2 V) := {s(A, B)}
    have hbin := G.lemma_binary_edges X Eu (fun d' hd => by
      rcases hd with ⟨hdu, hdv, hneL, hneR⟩
      have hX_in : V' ∈ X ∧ A ∈ X ∧ B ∈ X ∧ C ∈ X ∧ D_v ∈ X := by simp [X]
      have hnoCDV : G.T.vert d' ∈ ({C, D_v, V'} : Finset V) → G.T.head d' ∈ ({C, D_v, V'} : Finset V) → False :=
        fun h1 h2 => G.not_unsupp_of_face3 hbfV hX_in.2.2.2.1 hX_in.2.2.2.2 hX_in.1 h1 h2 hneL hneR
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hdu hdv
      rcases hdu with hu | hu | hu | hu | hu <;> rcases hdv with hv | hv | hv | hv | hv
      · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · exfalso; have hVA : G.toPlaneTri.adj V' A := ⟨d', hu, hv⟩
        exact G.not_unsupp_of_tri3 hX_in.1 hX_in.2.1 hX_in.2.2.1 hVA hAB (G.toPlaneTri.adj_symm (hiff.mp hVA))
          (by simp [hu]) (by simp [hv]) hneL hneR
      · exfalso; have hVB : G.toPlaneTri.adj V' B := ⟨d', hu, hv⟩
        exact G.not_unsupp_of_tri3 hX_in.1 hX_in.2.1 hX_in.2.2.1 (hiff.mpr hVB) hAB (G.toPlaneTri.adj_symm hVB)
          (by simp [hu]) (by simp [hv]) hneL hneR
      · exact absurd (by simp [hu]) (fun h => hnoCDV h (by simp [hv]))
      · exact absurd (by simp [hu]) (fun h => hnoCDV h (by simp [hv]))
      · exfalso; have hVA : G.toPlaneTri.adj V' A := G.toPlaneTri.adj_symm ⟨d', hu, hv⟩
        exact G.not_unsupp_of_tri3 hX_in.1 hX_in.2.1 hX_in.2.2.1 hVA hAB (G.toPlaneTri.adj_symm (hiff.mp hVA))
          (by simp [hu]) (by simp [hv]) hneL hneR
      · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · rw [hu, hv]; exact Finset.mem_singleton_self _
      · exact absurd ⟨d', hu, hv⟩ hnoAC
      · exact absurd ⟨d', hu, hv⟩ hnoAD
      · exfalso; have hVB : G.toPlaneTri.adj V' B := G.toPlaneTri.adj_symm ⟨d', hu, hv⟩
        exact G.not_unsupp_of_tri3 hX_in.1 hX_in.2.1 hX_in.2.2.1 (hiff.mpr hVB) hAB (G.toPlaneTri.adj_symm hVB)
          (by simp [hu]) (by simp [hv]) hneL hneR
      · rw [hu, hv, Sym2.eq_swap]; exact Finset.mem_singleton_self _
      · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · exact absurd ⟨d', hu, hv⟩ hnoBC
      · exact absurd ⟨d', hu, hv⟩ hnoBD
      · exact absurd (by simp [hu]) (fun h => hnoCDV h (by simp [hv]))
      · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoAC
      · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoBC
      · exact absurd (hu.trans hv.symm) (G.no_loop d')
      · exact absurd (by simp [hu]) (fun h => hnoCDV h (by simp [hv]))
      · exact absurd (by simp [hu]) (fun h => hnoCDV h (by simp [hv]))
      · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoAD
      · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoBD
      · exact absurd (by simp [hu]) (fun h => hnoCDV h (by simp [hv]))
      · exact absurd (hu.trans hv.symm) (G.no_loop d'))
    have hsumX : ∑ v ∈ X, G.toPlaneTri.defc v = ∑ v ∈ ({A, B, C, D_v} : Finset V), G.toPlaneTri.defc v := by
      dsimp only [X]; rw [Finset.sum_insert hV_not4]
      have : G.toPlaneTri.defc V' = 0 := by unfold PlaneTri.defc; rw [hV6]; norm_num
      omega
    have hEu : Eu.card = 1 := Finset.card_singleton _
    omega
  -- Symmetric helper once `U ~ C, ¬(U ~ D_v), V' ~ A, ¬(V' ~ B)` is fixed!
  have hmain : ∀ (a₁ b₁ c₁ d₁ : V),
      6 < G.deg a₁ → 6 < G.deg b₁ → 6 < G.deg c₁ → 6 < G.deg d₁ →
      a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ → c₁ ≠ d₁ →
      G.toPlaneTri.adj a₁ b₁ → G.toPlaneTri.adj c₁ d₁ →
      ¬ G.toPlaneTri.adj a₁ c₁ → ¬ G.toPlaneTri.adj a₁ d₁ →
      ¬ G.toPlaneTri.adj b₁ c₁ → ¬ G.toPlaneTri.adj b₁ d₁ →
      G.toPlaneTri.boundsFace a₁ b₁ U → G.toPlaneTri.boundsFace c₁ d₁ V' →
      G.toPlaneTri.adj U c₁ → ¬ G.toPlaneTri.adj U d₁ →
      G.toPlaneTri.adj V' a₁ → ¬ G.toPlaneTri.adj V' b₁ → False := by
    intro a₁ b₁ c₁ d₁ ha₁ hb₁ hc₁ hd₁ hab1 hac1 had1 hbc1 hbd1 hcd1 hAB1 hCD1 h1 h2 h3 h4 hbf1 hbf2 hUc hnoUd hVa hnoVb
    have ⟨_, haU, hbU, _⟩ := G.boundsFace_adj_and_opp hbf1
    have ⟨_, hcV, hdV, _⟩ := G.boundsFace_adj_and_opp hbf2
    have hUV_ne : U ≠ V' := fun heq => by subst heq; exact hnoUd (G.toPlaneTri.adj_symm hdV)
    by_cases hUV : G.toPlaneTri.adj U V'
    · -- Mark `{U, V', a₁, b₁, c₁, d₁}`: ZERO unsupported edges!
      let X : Finset V := {U, V', a₁, b₁, c₁, d₁}
      have hbin := G.lemma_binary_edges X ∅ (fun d' hd => by
        rcases hd with ⟨hdu, hdv, hneL, hneR⟩
        exfalso
        have hX_in : U ∈ X ∧ V' ∈ X ∧ a₁ ∈ X ∧ b₁ ∈ X ∧ c₁ ∈ X ∧ d₁ ∈ X := by simp [X]
        have hf1 : G.T.vert d' ∈ ({a₁, b₁, U} : Finset V) → G.T.head d' ∈ ({a₁, b₁, U} : Finset V) → False :=
          fun hA hB => G.not_unsupp_of_face3 hbf1 hX_in.2.2.1 hX_in.2.2.2.1 hX_in.1 hA hB hneL hneR
        have hf2 : G.T.vert d' ∈ ({c₁, d₁, V'} : Finset V) → G.T.head d' ∈ ({c₁, d₁, V'} : Finset V) → False :=
          fun hA hB => G.not_unsupp_of_face3 hbf2 hX_in.2.2.2.2.1 hX_in.2.2.2.2.2 hX_in.2.1 hA hB hneL hneR
        have ht1 : G.T.vert d' ∈ ({U, V', a₁} : Finset V) → G.T.head d' ∈ ({U, V', a₁} : Finset V) → False :=
          fun hA hB => G.not_unsupp_of_tri3 hX_in.1 hX_in.2.1 hX_in.2.2.1 hUV hVa haU hA hB hneL hneR
        have ht2 : G.T.vert d' ∈ ({U, c₁, V'} : Finset V) → G.T.head d' ∈ ({U, c₁, V'} : Finset V) → False :=
          fun hA hB => G.not_unsupp_of_tri3 hX_in.1 hX_in.2.2.2.2.1 hX_in.2.1 hUc hcV (G.toPlaneTri.adj_symm hUV) hA hB hneL hneR
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hdu hdv
        rcases hdu with hu | hu | hu | hu | hu | hu <;> rcases hdv with hv | hv | hv | hv | hv | hv
        · exact G.no_loop d' (hu.trans hv.symm)
        · exact ht1 (by simp [hu]) (by simp [hv])
        · exact hf1 (by simp [hu]) (by simp [hv])
        · exact hf1 (by simp [hu]) (by simp [hv])
        · exact ht2 (by simp [hu]) (by simp [hv])
        · exact hnoUd ⟨d', hu, hv⟩
        · exact ht1 (by simp [hu]) (by simp [hv])
        · exact G.no_loop d' (hu.trans hv.symm)
        · exact ht1 (by simp [hu]) (by simp [hv])
        · exact hnoVb ⟨d', hu, hv⟩
        · exact hf2 (by simp [hu]) (by simp [hv])
        · exact hf2 (by simp [hu]) (by simp [hv])
        · exact hf1 (by simp [hu]) (by simp [hv])
        · exact ht1 (by simp [hu]) (by simp [hv])
        · exact G.no_loop d' (hu.trans hv.symm)
        · exact hf1 (by simp [hu]) (by simp [hv])
        · exact h1 ⟨d', hu, hv⟩
        · exact h2 ⟨d', hu, hv⟩
        · exact hf1 (by simp [hu]) (by simp [hv])
        · exact hnoVb (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩)
        · exact hf1 (by simp [hu]) (by simp [hv])
        · exact G.no_loop d' (hu.trans hv.symm)
        · exact h3 ⟨d', hu, hv⟩
        · exact h4 ⟨d', hu, hv⟩
        · exact ht2 (by simp [hu]) (by simp [hv])
        · exact hf2 (by simp [hu]) (by simp [hv])
        · exact h1 (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩)
        · exact h3 (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩)
        · exact G.no_loop d' (hu.trans hv.symm)
        · exact hf2 (by simp [hu]) (by simp [hv])
        · exact hnoUd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩)
        · exact hf2 (by simp [hu]) (by simp [hv])
        · exact h2 (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩)
        · exact h4 (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩)
        · exact hf2 (by simp [hu]) (by simp [hv])
        · exact G.no_loop d' (hu.trans hv.symm))
      have hU_not : U ∉ ({V', a₁, b₁, c₁, d₁} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl | rfl) <;> first | exact hUV_ne rfl | omega
      have hV_not : V' ∉ ({a₁, b₁, c₁, d₁} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl) <;> omega
      have hsumX : 4 ≤ ∑ v ∈ X, G.toPlaneTri.defc v := by
        dsimp only [X]
        rw [Finset.sum_insert hU_not, Finset.sum_insert hV_not,
            Finset.sum_insert (by simp [hab1, hac1, had1]),
            Finset.sum_insert (by simp [hbc1, hbd1]),
            Finset.sum_insert (by simp [hcd1]), Finset.sum_singleton]
        unfold PlaneTri.defc; omega
      simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hbin
      omega
    · -- Chordless square `[U, a₁, V', c₁]` has deg-4 center `M` missing `b₁, d₁`!
      have hUa : U ≠ a₁ := fun h => by subst h; omega
      have hUc_ne : U ≠ c₁ := fun h => by subst h; omega
      have hVa_ne : V' ≠ a₁ := fun h => by subst h; omega
      have hVc_ne : V' ≠ c₁ := fun h => by subst h; omega
      have hCsq : G.toPlaneTri.isChordless [U, a₁, V', c₁] := by
        refine ⟨by simp, by simp [hUa, hUV_ne, hUc_ne, hVa_ne.symm, hac1, hVc_ne], ?_, ?_⟩
        · intro ⟨k, hk⟩; have : k < 4 := hk
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
          · exact G.toPlaneTri.adj_symm haU
          · exact G.toPlaneTri.adj_symm hVa
          · exact G.toPlaneTri.adj_symm hcV
          · simp only [List.length_cons, List.length_nil]; exact G.toPlaneTri.adj_symm hUc
        · intro ⟨k, hk⟩ ⟨l, hl⟩ h1' h2'
          have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
          have h1'' : (k + 1) % 4 ≠ l := h1'; have h2'' : (l + 1) % 4 ≠ k := h2'
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
            rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
          all_goals first
            | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
            | exact absurd rfl h1'' | exact absurd rfl h2''
            | exact hUV | exact fun h => hUV (G.toPlaneTri.adj_symm h)
            | exact h1 | exact fun h => h1 (G.toPlaneTri.adj_symm h)
      obtain ⟨M, _, hM4, _, hM_only⟩ := (G.lemma_cycles_4_5 hCsq).1 rfl
      have hMb1 : ¬ G.toPlaneTri.adj M b₁ := fun h => by
        have hm := hM_only b₁ h
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> first | omega | exact hab1 rfl | exact hbc1 rfl
      have hMd1 : ¬ G.toPlaneTri.adj M d₁ := fun h => by
        have hm := hM_only d₁ h
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> first | omega | exact had1 rfl | exact hcd1 rfl
      exact G.deg4_disj_two_pos_impossible hb₁ hd₁ hbd1 h4 hM4 hMb1 hMd1
  have hbf_swap : ∀ {x y z : V}, G.toPlaneTri.boundsFace x y z → G.toPlaneTri.boundsFace y x z :=
    fun h => h.symm
  by_cases hUC : G.toPlaneTri.adj U C
  · have hnoUD : ¬ G.toPlaneTri.adj U D_v := fun h => hU_both_or_none ⟨fun _ => h, fun _ => hUC⟩
    by_cases hVA : G.toPlaneTri.adj V' A
    · have hnoVB : ¬ G.toPlaneTri.adj V' B := fun h => hV_both_or_none ⟨fun _ => h, fun _ => hVA⟩
      exact hmain A B C D_v hA hB hC hD hAB_ne hAC_ne hAD_ne hBC_ne hBD_ne hCD_ne
        hAB hCD hnoAC hnoAD hnoBC hnoBD hbfU hbfV hUC hnoUD hVA hnoVB
    · have hVB : G.toPlaneTri.adj V' B := by
        by_contra hno; exact hV_both_or_none ⟨fun h => absurd h hVA, fun h => absurd h hno⟩
      exact hmain B A C D_v hB hA hC hD hAB_ne.symm hBC_ne hBD_ne hAC_ne hAD_ne hCD_ne
        (G.toPlaneTri.adj_symm hAB) hCD hnoBC hnoBD hnoAC hnoAD (hbf_swap hbfU) hbfV hUC hnoUD hVB hVA
  · have hUD : G.toPlaneTri.adj U D_v := by
      by_contra hno; exact hU_both_or_none ⟨fun h => absurd h hUC, fun h => absurd h hno⟩
    by_cases hVA : G.toPlaneTri.adj V' A
    · have hnoVB : ¬ G.toPlaneTri.adj V' B := fun h => hV_both_or_none ⟨fun _ => h, fun _ => hVA⟩
      exact hmain A B D_v C hA hB hD hC hAB_ne hAD_ne hAC_ne hBD_ne hBC_ne hCD_ne.symm
        hAB (G.toPlaneTri.adj_symm hCD) hnoAD hnoAC hnoBD hnoBC hbfU (hbf_swap hbfV) hUD hUC hVA hnoVB
    · have hVB : G.toPlaneTri.adj V' B := by
        by_contra hno; exact hV_both_or_none ⟨fun h => absurd h hVA, fun h => absurd h hno⟩
      exact hmain B A D_v C hB hA hD hC hAB_ne.symm hBD_ne hBC_ne hAD_ne hAC_ne hCD_ne.symm
        (G.toPlaneTri.adj_symm hAB) (G.toPlaneTri.adj_symm hCD) hnoBD hnoBC hnoAD hnoAC
        (hbf_swap hbfU) (hbf_swap hbfV) hUD hUC hVB hVA

/-- **Path + isolated vertex rule** (`rule:isolated`): if `A-B-C` is an induced path and `D_v`
is isolated from `{A, B, C}` (all 4 positive, `4 ≤ P`), at least one of `AB, BC` is critical! -/
theorem rule_isolated (G : PhysPlane D V) (hP4 : 4 ≤ G.toPlaneTri.totalP)
    {A B C D_v : V}
    (hA : 6 < G.deg A) (hB : 6 < G.deg B) (hC : 6 < G.deg C) (hD : 6 < G.deg D_v)
    (hAB_ne : A ≠ B) (hAC_ne : A ≠ C) (hAD_ne : A ≠ D_v)
    (hBC_ne : B ≠ C) (hBD_ne : B ≠ D_v) (hCD_ne : C ≠ D_v)
    (hAB : G.toPlaneTri.adj A B) (hBC : G.toPlaneTri.adj B C)
    (hnoAC : ¬ G.toPlaneTri.adj A C)
    (hnoAD : ¬ G.toPlaneTri.adj A D_v) (hnoBD : ¬ G.toPlaneTri.adj B D_v) (hnoCD : ¬ G.toPlaneTri.adj C D_v) :
    G.isCriticalEdge A B ∨ G.isCriticalEdge B C := by
  by_contra hnc; push Not at hnc
  obtain ⟨U, hU6, hbfU⟩ := G.noncritical_has_witness hP4 hA hB hAB hnc.1
  obtain ⟨V', hV6, hbfV⟩ := G.noncritical_has_witness hP4 hB hC hBC hnc.2
  have ⟨_, hAU, hBU, _⟩ := G.boundsFace_adj_and_opp hbfU
  have ⟨_, hBV, hCV, _⟩ := G.boundsFace_adj_and_opp hbfV
  let X : Finset V := {U, V', A, B, C, D_v}
  have hX_in : U ∈ X ∧ V' ∈ X ∧ A ∈ X ∧ B ∈ X ∧ C ∈ X ∧ D_v ∈ X := by simp [X]
  -- Every vertex in `{U, V', A, C}` is in the link of `B`, so every edge among `{U, V', A, B, C}` is supported!
  have hlinkB : ∀ x ∈ ({U, V', A, C} : Finset V), G.toPlaneTri.adj B x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hBU
    · exact hBV
    · exact G.toPlaneTri.adj_symm hAB
    · exact hBC
  have hsumX : 4 ≤ ∑ v ∈ X, G.toPlaneTri.defc v := by
    have hsub : ({A, B, C, D_v} : Finset V) ⊆ X := by
      intro x hx; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hzero : ∀ v ∈ X, v ∉ ({A, B, C, D_v} : Finset V) → G.toPlaneTri.defc v = 0 := by
      intro v hv hnot
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · unfold PlaneTri.defc; rw [hU6]; norm_num
      · unfold PlaneTri.defc; rw [hV6]; norm_num
      · exact absurd (by simp) hnot
      · exact absurd (by simp) hnot
      · exact absurd (by simp) hnot
      · exact absurd (by simp) hnot
    rw [← Finset.sum_subset hsub hzero,
        Finset.sum_insert (by simp [hAB_ne, hAC_ne, hAD_ne]),
        Finset.sum_insert (by simp [hBC_ne, hBD_ne]),
        Finset.sum_insert (by simp [hCD_ne]), Finset.sum_singleton]
    unfold PlaneTri.defc; omega
  -- Helper: check that every unsupported edge of `X` MUST be `s(D_v, U)` or `s(D_v, V')`!
  have hunsupp_sub : ∀ d' : D, G.T.vert d' ∈ X → G.T.head d' ∈ X →
      G.toPlaneTri.oppLeft d' ∉ X ∧ G.toPlaneTri.oppRight d' ∉ X →
      s(G.T.vert d', G.T.head d') = s(D_v, U) ∨ s(G.T.vert d', G.T.head d') = s(D_v, V') := by
    intro d' hdu hdv hne_opp
    have hkill_B : G.T.vert d' ∈ ({U, V', A, C} : Finset V) → G.T.head d' ∈ ({U, V', A, C} : Finset V) → False :=
      fun h1 h2 => G.not_unsupp_of_tri3 hdu hdv hX_in.2.2.2.1 ⟨d', rfl, rfl⟩
        (G.toPlaneTri.adj_symm (hlinkB _ h2)) (hlinkB _ h1) (by simp) (by simp) hne_opp.1 hne_opp.2
    have hkill_ABU : G.T.vert d' ∈ ({A, B, U} : Finset V) → G.T.head d' ∈ ({A, B, U} : Finset V) → False :=
      fun h1 h2 => G.not_unsupp_of_face3 hbfU hX_in.2.2.1 hX_in.2.2.2.1 hX_in.1 h1 h2 hne_opp.1 hne_opp.2
    have hkill_BCV : G.T.vert d' ∈ ({B, C, V'} : Finset V) → G.T.head d' ∈ ({B, C, V'} : Finset V) → False :=
      fun h1 h2 => G.not_unsupp_of_face3 hbfV hX_in.2.2.2.1 hX_in.2.2.2.2.1 hX_in.2.1 h1 h2 hne_opp.1 hne_opp.2
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hdu hdv
    rcases hdu with hu | hu | hu | hu | hu | hu <;> rcases hdv with hv | hv | hv | hv | hv | hv
    · exact absurd (hu.trans hv.symm) (G.no_loop d')
    · exact absurd (by simp [hu]) (fun h => hkill_B h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_ABU h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_ABU h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_B h (by simp [hv]))
    · left; rw [hu, hv, Sym2.eq_swap]
    · exact absurd (by simp [hu]) (fun h => hkill_B h (by simp [hv]))
    · exact absurd (hu.trans hv.symm) (G.no_loop d')
    · exact absurd (by simp [hu]) (fun h => hkill_B h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_BCV h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_BCV h (by simp [hv]))
    · right; rw [hu, hv, Sym2.eq_swap]
    · exact absurd (by simp [hu]) (fun h => hkill_ABU h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_B h (by simp [hv]))
    · exact absurd (hu.trans hv.symm) (G.no_loop d')
    · exact absurd (by simp [hu]) (fun h => hkill_ABU h (by simp [hv]))
    · exact absurd ⟨d', hu, hv⟩ hnoAC
    · exact absurd ⟨d', hu, hv⟩ hnoAD
    · exact absurd (by simp [hu]) (fun h => hkill_ABU h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_BCV h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_ABU h (by simp [hv]))
    · exact absurd (hu.trans hv.symm) (G.no_loop d')
    · exact absurd (by simp [hu]) (fun h => hkill_BCV h (by simp [hv]))
    · exact absurd ⟨d', hu, hv⟩ hnoBD
    · exact absurd (by simp [hu]) (fun h => hkill_B h (by simp [hv]))
    · exact absurd (by simp [hu]) (fun h => hkill_BCV h (by simp [hv]))
    · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoAC
    · exact absurd (by simp [hu]) (fun h => hkill_BCV h (by simp [hv]))
    · exact absurd (hu.trans hv.symm) (G.no_loop d')
    · exact absurd ⟨d', hu, hv⟩ hnoCD
    · left; rw [hu, hv]
    · right; rw [hu, hv]
    · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoAD
    · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoBD
    · exact absurd (G.toPlaneTri.adj_symm ⟨d', hu, hv⟩) hnoCD
    · exact absurd (hu.trans hv.symm) (G.no_loop d')
  -- If `¬(D_v ~ U ∧ D_v ~ V' ∧ U ≠ V' ∧ ¬(U ~ V'))`, then `≤ 1` unsupported edge!
  by_cases hquad : G.toPlaneTri.adj D_v U ∧ G.toPlaneTri.adj D_v V' ∧ U ≠ V' ∧ ¬ G.toPlaneTri.adj U V'
  · obtain ⟨hDU, hDV, hUV_ne, hnoUV⟩ := hquad
    have hBU_ne : B ≠ U := fun h => by subst h; omega
    have hBV_ne : B ≠ V' := fun h => by subst h; omega
    have hDU_ne : D_v ≠ U := fun h => by subst h; omega
    have hDV_ne : D_v ≠ V' := fun h => by subst h; omega
    have hCsq : G.toPlaneTri.isChordless [B, U, D_v, V'] := by
      refine ⟨by simp, by simp [hBU_ne, hBD_ne, hBV_ne, hDU_ne.symm, hUV_ne, hDV_ne], ?_, ?_⟩
      · intro ⟨k, hk⟩; have : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact hBU
        · exact G.toPlaneTri.adj_symm hDU
        · exact hDV
        · simp only [List.length_cons, List.length_nil]; exact G.toPlaneTri.adj_symm hBV
      · intro ⟨k, hk⟩ ⟨l, hl⟩ h1' h2'
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1'' : (k + 1) % 4 ≠ l := h1'; have h2'' : (l + 1) % 4 ≠ k := h2'
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        all_goals first
          | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
          | exact absurd rfl h1'' | exact absurd rfl h2''
          | exact hnoBD | exact fun h => hnoBD (G.toPlaneTri.adj_symm h)
          | exact hnoUV | exact fun h => hnoUV (G.toPlaneTri.adj_symm h)
    obtain ⟨M, _, hM4, _, hM_only⟩ := (G.lemma_cycles_4_5 hCsq).1 rfl
    have hMA : ¬ G.toPlaneTri.adj M A := fun h => by
      have hm := hM_only A h
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> first | omega | exact hAB_ne rfl | exact hAD_ne rfl
    have hMC : ¬ G.toPlaneTri.adj M C := fun h => by
      have hm := hM_only C h
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> first | omega | exact hBC_ne rfl | exact hCD_ne rfl
    exact G.deg4_disj_two_pos_impossible hA hC hAC_ne hnoAC hM4 hMA hMC
  · -- At most 1 unsupported edge in `X`!
    by_cases hDU : G.toPlaneTri.adj D_v U
    · by_cases hDV : G.toPlaneTri.adj D_v V'
      · by_cases hUV_eq : U = V'
        · subst hUV_eq
          have hbin := G.lemma_binary_edges X {s(D_v, U)} (fun d' hd => by
            rcases hd with ⟨hdu, hdv, hneL, hneR⟩
            rcases hunsupp_sub d' hdu hdv ⟨hneL, hneR⟩ with h | h <;> exact Finset.mem_singleton.mpr h)
          simp only [Finset.card_singleton, Nat.cast_one] at hbin; omega
        · have hUV : G.toPlaneTri.adj U V' := by
            by_contra hno; exact hquad ⟨hDU, hDV, hUV_eq, hno⟩
          -- Both `DU` and `DV'` are supported by `D_v U V'`!
          have hbin := G.lemma_binary_edges X ∅ (fun d' hd => by
            rcases hd with ⟨hdu, hdv, hneL, hneR⟩
            exfalso
            rcases hunsupp_sub d' hdu hdv ⟨hneL, hneR⟩ with heq | heq
            · rw [Sym2.eq_iff] at heq
              rcases G.three_cycle_supports hX_in.2.2.2.2.2 hX_in.1 hX_in.2.1 hDU hUV hDV heq with hL | hR
              · exact hneL hL
              · exact hneR hR
            · rw [Sym2.eq_iff] at heq
              rcases G.three_cycle_supports hX_in.2.2.2.2.2 hX_in.2.1 hX_in.1 hDV (G.toPlaneTri.adj_symm hUV) hDU heq with hL | hR
              · exact hneL hL
              · exact hneR hR)
          simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hbin; omega
      · have hbin := G.lemma_binary_edges X {s(D_v, U)} (fun d' hd => by
          rcases hd with ⟨hdu, hdv, hneL, hneR⟩
          rcases hunsupp_sub d' hdu hdv ⟨hneL, hneR⟩ with h | h
          · exact Finset.mem_singleton.mpr h
          · exfalso; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hDV ⟨d', h1, h2⟩
            · exact hDV (G.toPlaneTri.adj_symm ⟨d', h1, h2⟩))
        simp only [Finset.card_singleton, Nat.cast_one] at hbin; omega
    · have hbin := G.lemma_binary_edges X {s(D_v, V')} (fun d' hd => by
        rcases hd with ⟨hdu, hdv, hneL, hneR⟩
        rcases hunsupp_sub d' hdu hdv ⟨hneL, hneR⟩ with h | h
        · exfalso; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hDU ⟨d', h1, h2⟩
          · exact hDU (G.toPlaneTri.adj_symm ⟨d', h1, h2⟩)
        · exact Finset.mem_singleton.mpr h)
      simp only [Finset.card_singleton, Nat.cast_one] at hbin; omega

end PhysPlane

end Conjectures.ArxivProblems.TriangularMinusOneAux
