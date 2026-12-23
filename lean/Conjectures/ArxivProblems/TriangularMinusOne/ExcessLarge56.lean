import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLargeFlip
import Conjectures.ArxivProblems.TriangularMinusOne.WeightTables

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.2b (`ExcessLarge56`):
Elimination of `totalP = 6` and `totalP = 5` on any `HomotopyDiskPlane D V` with underlying
`PhysPlane D V`:
```lean
theorem totalP_le_four (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) :
    G.toPlaneTri.totalP ≤ 4
```
Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7 (`large56`).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge56

variable {D V : Type*}

/-! ### Part 1: Shared graph-theoretic & geometric helper lemmas for `4 ≤ P ≤ 6` -/

/-- Set of undirected edges induced by a finite vertex set `X` in `G`. -/
noncomputable def inducedEdges (G : PlaneTri D V) (X : Finset V) : Finset (Sym2 V) :=
  ((X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ G.adj p.1 p.2)).image (fun p => s(p.1, p.2))

lemma mem_inducedEdges_iff (G : PlaneTri D V) (X : Finset V) {e : Sym2 V} :
    e ∈ inducedEdges G X ↔ ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ G.adj u v ∧ e = s(u, v) := by
  unfold inducedEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hne, hadj⟩, rfl⟩
    exact ⟨u, hu, v, hv, hne, hadj, rfl⟩
  · rintro ⟨u, hu, v, hv, hne, hadj, rfl⟩
    exact ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hne, hadj⟩, rfl⟩

lemma inducedEdges_card_eq_sum_deg (G : PhysPlane D V) (X : Finset V) :
    2 * (inducedEdges G.toPlaneTri X).card =
      ∑ u ∈ X, (X.filter (fun v => G.toPlaneTri.adj u v)).card := by
  set P := (X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ G.toPlaneTri.adj p.1 p.2)
  have hno_self : ∀ u ∈ X, X.filter (fun v => G.toPlaneTri.adj u v) =
      X.filter (fun v => u ≠ v ∧ G.toPlaneTri.adj u v) := fun u _ => by
    ext v; simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun h => ⟨fun heq => by subst heq; rcases h with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm), h⟩,
           And.right⟩
  have hP_card : P.card = ∑ u ∈ X, (X.filter (fun v => G.toPlaneTri.adj u v)).card := by
    rw [show P = X.biUnion (fun u => (X.filter (fun v => u ≠ v ∧ G.toPlaneTri.adj u v)).image (fun v => (u, v))) by
      ext ⟨u, v⟩; simp [P, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]; tauto]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hno_self u hu]
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [← hP_card]
  have hbi : P = (inducedEdges G.toPlaneTri X).biUnion (fun e => P.filter (fun p => s(p.1, p.2) = e)) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, inducedEdges, Finset.mem_image]
    constructor
    · intro hp; exact ⟨s(p.1, p.2), ⟨p, Finset.mem_filter.mp hp |> fun h => by simpa [P] using h, rfl⟩, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hdisj : Set.PairwiseDisjoint (inducedEdges G.toPlaneTri X : Set (Sym2 V))
      (fun e => P.filter (fun p => s(p.1, p.2) = e)) := fun e₁ _ e₂ _ hne =>
    Finset.disjoint_left.mpr fun p h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib : ∀ e ∈ inducedEdges G.toPlaneTri X, (P.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    rcases (mem_inducedEdges_iff G.toPlaneTri X).mp he with ⟨u, hu, v, hv, hne, hadj, rfl⟩
    have hset : P.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact And.right
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hu, hv⟩, hne, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hv, hu⟩, hne.symm, G.toPlaneTri.adj_symm hadj⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair (fun h => hne (Prod.mk.inj h).1)]
  conv_rhs => rw [hbi]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]; ring

/-- Lower bound on induced edges from Lemma 4.1 (`lemma_binary_edges`). -/
lemma inducedEdges_lower (G : PhysPlane D V) (X : Finset V) :
    2 * (∑ v ∈ X, G.toPlaneTri.defc v) - ((inducedEdges G.toPlaneTri X).card : ℤ) ≤ 6 :=
  G.lemma_binary_edges X (inducedEdges G.toPlaneTri X) fun d hd =>
    (mem_inducedEdges_iff G.toPlaneTri X).mpr
      ⟨G.T.vert d, hd.1, G.T.head d, hd.2.1, G.no_loop d, ⟨d, rfl, rfl⟩, rfl⟩

/-- No two nonadjacent vertices in `PhysPlane` have 3 common positive neighbors (since by
`lemma_common_neighbors` the middle vertex has degree 4). -/
lemma no_K23_pos (G : PhysPlane D V) {x y a b c : V}
    (hxy : x ≠ y) (hno : ¬ G.toPlaneTri.adj x y)
    (ha : 6 < G.deg a) (hb : 6 < G.deg b) (hc : 6 < G.deg c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : G.toPlaneTri.adj x a) (hya : G.toPlaneTri.adj y a)
    (hxb : G.toPlaneTri.adj x b) (hyb : G.toPlaneTri.adj y b)
    (hxc : G.toPlaneTri.adj x c) (hyc : G.toPlaneTri.adj y c) : False := by
  obtain ⟨d₀, hd₀⟩ := G.exists_dart x
  let Nx : Finset V := (Finset.range (G.deg x)).image (fun i => G.T.head (G.T.rotVInv^[i] d₀))
  let S : Finset V := Nx.filter (fun w => G.toPlaneTri.adj y w)
  have hS_iff : ∀ w, w ∈ S ↔ G.toPlaneTri.adj x w ∧ G.toPlaneTri.adj y w := fun w => by
    simp only [S, Nx, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, _, rfl⟩, hy⟩
      exact ⟨⟨G.T.rotVInv^[k] d₀, by rw [vert_rotVInv_iter, hd₀], rfl⟩, hy⟩
    · rintro ⟨⟨e, hev, heh⟩, hy⟩
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri d₀ e (hd₀.trans hev.symm)
      rw [hd₀] at hk
      exact ⟨⟨k, hk, by rw [hkeq, heh]⟩, hy⟩
  have hsub : ({a, b, c} : Finset V) ⊆ S := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [hS_iff]
    rcases hw with rfl | rfl | rfl
    · exact ⟨hxa, hya⟩
    · exact ⟨hxb, hyb⟩
    · exact ⟨hxc, hyc⟩
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hle := (G.lemma_common_neighbors hxy hno S hS_iff).1
  have hge := Finset.card_le_card hsub
  have hc3 : S.card = 3 := by omega
  obtain ⟨u, m, v, hSeq, _, _, _, hm4, _, _, _⟩ := (G.lemma_common_neighbors hxy hno S hS_iff).2.2 hc3
  have hm_in : m ∈ ({a, b, c} : Finset V) := by
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq, hSeq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
  rcases hm_in with rfl | rfl | rfl <;> omega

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

/-- Every spoke between a `deg 5` vertex `w` and a vertex in `posVerts` is supported by
`insert w G.posVerts` whenever `w` has at least 4 neighbors in `posVerts`. -/
lemma deg5_spokes_supported (G : PhysPlane D V) {w : V} (hw5 : G.deg w = 5)
    (h4 : ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      a ∈ G.posVerts ∧ b ∈ G.posVerts ∧ c ∈ G.posVerts ∧ d ∈ G.posVerts ∧
      G.toPlaneTri.adj w a ∧ G.toPlaneTri.adj w b ∧ G.toPlaneTri.adj w c ∧ G.toPlaneTri.adj w d)
    {d' : D} (hd1 : G.T.vert d' ∈ insert w G.posVerts) (hd2 : G.T.head d' ∈ insert w G.posVerts)
    (hinc : G.T.vert d' = w ∨ G.T.head d' = w) :
    G.toPlaneTri.oppLeft d' ∈ insert w G.posVerts ∨ G.toPlaneTri.oppRight d' ∈ insert w G.posVerts := by
  obtain ⟨nw, hnw_inj, hnw_iff, hnw_bf⟩ := link_cycle G hw5
  have hmem_count : 4 ≤ (Finset.univ.filter (fun i : Fin 5 => nw i ∈ G.posVerts)).card := by
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, haP, hbP, hcP, hdP, hwa, hwb, hwc, hwd⟩ := h4
    obtain ⟨ia, hia⟩ := (hnw_iff a).mp hwa
    obtain ⟨ib, hib⟩ := (hnw_iff b).mp hwb
    obtain ⟨ic, hic⟩ := (hnw_iff c).mp hwc
    obtain ⟨id, hid⟩ := (hnw_iff d).mp hwd
    have hsub : ({ia, ib, ic, id} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun i : Fin 5 => nw i ∈ G.posVerts) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl | rfl | rfl <;> [rwa [hia]; rwa [hib]; rwa [hic]; rwa [hid]]
    have hc4 : ({ia, ib, ic, id} : Finset (Fin 5)).card = 4 := by
      have hne_ab : ia ≠ ib := fun h => hab (by rw [← hia, ← hib, h])
      have hne_ac : ia ≠ ic := fun h => hac (by rw [← hia, ← hic, h])
      have hne_ad : ia ≠ id := fun h => had (by rw [← hia, ← hid, h])
      have hne_bc : ib ≠ ic := fun h => hbc (by rw [← hib, ← hic, h])
      have hne_bd : ib ≠ id := fun h => hbd (by rw [← hib, ← hid, h])
      have hne_cd : ic ≠ id := fun h => hcd (by rw [← hic, ← hid, h])
      rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hne_ad]),
          Finset.card_insert_of_notMem (by simp [hne_bc, hne_bd]),
          Finset.card_pair hne_cd]
    exact hc4 ▸ Finset.card_le_card hsub
  have hfin5_adj : ∀ (S : Finset (Fin 5)), 4 ≤ S.card → ∀ i : Fin 5,
      (i + 1) ∈ S ∨ (i + 4) ∈ S := by
    intro S hS i
    by_contra hnone; push Not at hnone
    have hsub : S ⊆ Finset.univ \ {i + 1, i + 4} := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> [exact hnone.1 hx; exact hnone.2 hx]⟩
    have hpair_ne : i + 1 ≠ i + 4 := by clear hS hnone hsub S; revert i; decide
    have hcard_le := Finset.card_le_card hsub
    have hsdiff_c := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({i + 1, i + 4} : Finset (Fin 5)))
    rw [Finset.card_pair hpair_ne] at hsdiff_c
    simp only [Finset.card_univ, Fintype.card_fin] at hsdiff_c
    omega
  have hspoke_sup : ∀ p ∈ G.posVerts, G.toPlaneTri.adj w p →
      ∀ (e : D), (G.T.vert e = w ∧ G.T.head e = p ∨ G.T.vert e = p ∧ G.T.head e = w) →
      G.toPlaneTri.oppLeft e ∈ insert w G.posVerts ∨ G.toPlaneTri.oppRight e ∈ insert w G.posVerts := by
    intro p hpP hwp e he
    obtain ⟨i, rfl⟩ := (hnw_iff p).mp hwp
    have hfin_eq : ∀ j : Fin 5, (⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = j + 1 := by decide
    have hfin_41 : ∀ j : Fin 5, (j + 4) + 1 = j := by decide
    rcases hfin5_adj _ hmem_count i with h1 | h4'
    · have hqP : nw (i + 1) ∈ G.posVerts := (Finset.mem_filter.mp h1).2
      have hbf : G.toPlaneTri.boundsFace (nw i) (nw (i + 1)) w := hfin_eq i ▸ hnw_bf i
      have hor := (G.boundsFace_adj_and_opp hbf).2.2.2.2.1 e (by rcases he with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩)
      exact hor.elim (fun h => Or.inl (h ▸ Finset.mem_insert_of_mem hqP)) (fun h => Or.inr (h ▸ Finset.mem_insert_of_mem hqP))
    · have hqP : nw (i + 4) ∈ G.posVerts := (Finset.mem_filter.mp h4').2
      have hbf : G.toPlaneTri.boundsFace (nw (i + 4)) (nw i) w := by
        have := hnw_bf (i + 4); rw [hfin_eq, hfin_41] at this; exact this
      have hor := (G.boundsFace_adj_and_opp hbf).2.2.2.2.2 e (by rcases he with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩)
      exact hor.elim (fun h => Or.inl (h ▸ Finset.mem_insert_of_mem hqP)) (fun h => Or.inr (h ▸ Finset.mem_insert_of_mem hqP))
  rcases hinc with hv | hh
  · rcases Finset.mem_insert.mp hd2 with hh' | hhP
    · exact absurd (hv.trans hh'.symm) (G.no_loop d')
    · exact hspoke_sup _ hhP ⟨d', hv, rfl⟩ d' (Or.inl ⟨hv, rfl⟩)
  · rcases Finset.mem_insert.mp hd1 with hv' | hvP
    · exact absurd (hv'.trans hh.symm) (G.no_loop d')
    · exact hspoke_sup _ hvP (G.toPlaneTri.adj_symm ⟨d', rfl, hh⟩) d' (Or.inr ⟨rfl, hh⟩)

/-- **Master `sharedDeg5` kill lemma**: if `ms` is a critical matching with
`P - 2 * ms.length ≤ 1` and `|E(G_+)| ≤ 2 * P - 6`, we get an immediate contradiction! -/
lemma shared_deg5_kill_of_edges_le (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri)
    (ms : List D) (hM : IsCritMatching G_p.toPlaneTri ms)
    (hlen : G_p.toPlaneTri.totalP ≤ 2 * ms.length + 1)
    (hedges : (inducedEdges G_p.toPlaneTri G_p.posVerts).card + 6 ≤ 2 * G_p.toPlaneTri.totalP) :
    False := by
  have hflip := totalP_flip_matching_ge_two G G_p hG ms hM
  have hsh_pos : 0 < (sharedDeg5 G_p.toPlaneTri ms).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hsh_pos
  have hw5 : G_p.deg w = 5 := (Finset.mem_filter.mp hw).2.1
  have hocc : 2 ≤ oppCount G_p.toPlaneTri ms w := (Finset.mem_filter.mp hw).2.2
  set F := ms.filter (fun d => w = G_p.toPlaneTri.oppLeft d ∨ w = G_p.toPlaneTri.oppRight d)
  have hF_len : 2 ≤ F.length := hocc
  set d₁ := F[0]'(by omega)
  set d₂ := F[1]'(by omega)
  have hd1_mem : d₁ ∈ ms := (List.mem_filter.mp (List.getElem_mem (l := F) (n := 0) (by omega))).1
  have hd2_mem : d₂ ∈ ms := (List.mem_filter.mp (List.getElem_mem (l := F) (n := 1) (by omega))).1
  have hw1 : w = G_p.toPlaneTri.oppLeft d₁ ∨ w = G_p.toPlaneTri.oppRight d₁ := by
    exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l := F) (n := 0) (by omega))).2
  have hw2 : w = G_p.toPlaneTri.oppLeft d₂ ∨ w = G_p.toPlaneTri.oppRight d₂ := by
    exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l := F) (n := 1) (by omega))).2
  have hsub : F.Pairwise (fun a b =>
      G_p.T.vert a ≠ G_p.T.vert b ∧ G_p.T.vert a ≠ G_p.T.head b ∧
      G_p.T.head a ≠ G_p.T.vert b ∧ G_p.T.head a ≠ G_p.T.head b) := hM.2.filter _
  have hdisj := List.pairwise_iff_getElem.mp hsub 0 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two hF_len) (Nat.lt_of_lt_of_le Nat.one_lt_two hF_len) Nat.zero_lt_one
  have hc1 := hM.1 d₁ hd1_mem
  have hc2 := hM.1 d₂ hd2_mem
  obtain ⟨E3, hE3_card, hE3_spec⟩ := shared_deg5_supports_three_pos_edges G_p hw5 ⟨hc1.1, hc1.2.1⟩ ⟨hc2.1, hc2.2.1⟩ hw1 hw2 hdisj
  have hE3_sub : E3 ⊆ inducedEdges G_p.toPlaneTri G_p.posVerts := fun e he => by
    obtain ⟨a, b, rfl, ha, hb, hbf⟩ := hE3_spec e he
    have hab := (G_p.boundsFace_adj_and_opp hbf).1
    have hne : a ≠ b := fun h => by subst h; rcases hab with ⟨d, h1, h2⟩; exact G_p.no_loop d (h1.trans h2.symm)
    exact (mem_inducedEdges_iff G_p.toPlaneTri G_p.posVerts).mpr
      ⟨a, G_p.mem_posVerts_iff.mpr ha, b, G_p.mem_posVerts_iff.mpr hb, hne, hab, rfl⟩
  have h4_w : ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      a ∈ G_p.posVerts ∧ b ∈ G_p.posVerts ∧ c ∈ G_p.posVerts ∧ d ∈ G_p.posVerts ∧
      G_p.toPlaneTri.adj w a ∧ G_p.toPlaneTri.adj w b ∧ G_p.toPlaneTri.adj w c ∧ G_p.toPlaneTri.adj w d :=
    ⟨G_p.T.vert d₁, G_p.T.head d₁, G_p.T.vert d₂, G_p.T.head d₂,
     G_p.no_loop d₁, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2, G_p.no_loop d₂,
     G_p.mem_posVerts_iff.mpr hc1.1, G_p.mem_posVerts_iff.mpr hc1.2.1,
     G_p.mem_posVerts_iff.mpr hc2.1, G_p.mem_posVerts_iff.mpr hc2.2.1,
     hw1.elim (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppLeft d₁))
              (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppRight d₁)),
     hw1.elim (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_head_oppLeft d₁))
              (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_head_oppRight d₁)),
     hw2.elim (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppLeft d₂))
              (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppRight d₂)),
     hw2.elim (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_head_oppLeft d₂))
              (fun h => h ▸ G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_head_oppRight d₂))⟩
  let X := insert w G_p.posVerts
  let Eu := inducedEdges G_p.toPlaneTri G_p.posVerts \ E3
  have hbin := G_p.lemma_binary_edges X Eu fun d' hd' => by
    rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
    by_cases hinc : G_p.T.vert d' = w ∨ G_p.T.head d' = w
    · exfalso
      rcases deg5_spokes_supported G_p hw5 h4_w hd1 hd2 hinc with hL | hR
      · exact hneL hL
      · exact hneR hR
    · push Not at hinc
      have hvP : G_p.T.vert d' ∈ G_p.posVerts := by rcases Finset.mem_insert.mp hd1 with h | h; exact absurd h hinc.1; exact h
      have hhP : G_p.T.head d' ∈ G_p.posVerts := by rcases Finset.mem_insert.mp hd2 with h | h; exact absurd h hinc.2; exact h
      refine Finset.mem_sdiff.mpr ⟨(mem_inducedEdges_iff _ _).mpr ⟨_, hvP, _, hhP, G_p.no_loop d', ⟨d', rfl, rfl⟩, rfl⟩, ?_⟩
      intro hmem
      obtain ⟨a, b, heq, _, _, hbf⟩ := hE3_spec _ hmem
      rw [Sym2.eq_iff] at heq
      rcases (G_p.boundsFace_adj_and_opp hbf).2.2.2.1 d' heq with hL | hR
      · exact hneL (hL ▸ Finset.mem_insert_self w _)
      · exact hneR (hR ▸ Finset.mem_insert_self w _)
  have hw_not : w ∉ G_p.posVerts := fun h => by have := G_p.mem_posVerts_iff.mp h; omega
  have hsumX : ∑ v ∈ X, G_p.toPlaneTri.defc v = (G_p.toPlaneTri.totalP : ℤ) - 1 := by
    dsimp only [X]; rw [Finset.sum_insert hw_not, G_p.sum_defc_posVerts_eq_totalP]
    unfold PlaneTri.defc; rw [hw5]; push_cast; ring
  have hEu_card : Eu.card = (inducedEdges G_p.toPlaneTri G_p.posVerts).card - 3 := by
    have h1 : (inducedEdges G_p.toPlaneTri G_p.posVerts \ E3).card + E3.card =
        (inducedEdges G_p.toPlaneTri G_p.posVerts).card :=
      Finset.card_sdiff_add_card_eq_card hE3_sub
    rw [hE3_card] at h1
    change (inducedEdges G_p.toPlaneTri G_p.posVerts \ E3).card = _
    omega
  have hE_ge3 : 3 ≤ (inducedEdges G_p.toPlaneTri G_p.posVerts).card := hE3_card ▸ Finset.card_le_card hE3_sub
  have hbin' : 2 * (∑ v ∈ X, G_p.toPlaneTri.defc v) - (Eu.card : ℤ) ≤ 6 := hbin
  rw [hsumX, hEu_card, Nat.cast_sub hE_ge3] at hbin'
  have hP_ge : (inducedEdges G_p.toPlaneTri G_p.posVerts).card + 6 ≤ 2 * G_p.toPlaneTri.totalP := hedges
  push_cast at hbin'
  omega

/-- Extract a critical dart `d` between `u` and `v`. -/
lemma crit_dart (G : PhysPlane D V) {u v : V} (h : G.isCriticalEdge u v) :
    ∃ d : D, G.T.vert d = u ∧ G.T.head d = v ∧
      6 < G.deg (G.T.vert d) ∧ 6 < G.deg (G.T.head d) ∧
      G.deg (G.toPlaneTri.oppLeft d) < 6 ∧ G.deg (G.toPlaneTri.oppRight d) < 6 := by
  rcases h with ⟨d, h1, h2, h3, h4, h5, h6⟩
  exact ⟨d, h1, h2, h1 ▸ h3, h2 ▸ h4, h5, h6⟩

/-- In any 4-cycle `[a, b, c, d]` of positive vertices (`4 ≤ P`), the unique interior `deg 4`
vertex `M` is opposite ALL 4 edges, so ANY 2-edge critical matching `{a-b, c-d}` has `sharedDeg5 = ∅`! -/
lemma c4_matching_no_shared_deg5 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri)
    (hP5 : G_p.toPlaneTri.totalP = 5)
    {a b c d : V}
    (ha : 6 < G_p.deg a) (hb : 6 < G_p.deg b) (hc : 6 < G_p.deg c) (hd : 6 < G_p.deg d)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c)
    (hcd : G_p.toPlaneTri.adj c d) (hda : G_p.toPlaneTri.adj d a)
    (hcr1 : G_p.isCriticalEdge a b) (hcr2 : G_p.isCriticalEdge c d) : False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have htf := (G_p.cor_bounds.2.2.2 hP4).2.2
  have hno_ac : ¬ G_p.toPlaneTri.adj a c := fun h =>
    htf a b c (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
      (by unfold PlaneTri.defc; omega) hab hbc (G_p.toPlaneTri.adj_symm h)
  have hno_bd : ¬ G_p.toPlaneTri.adj b d := fun h =>
    htf a b d (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
      (by unfold PlaneTri.defc; omega) hab h hda
  have hC : G_p.toPlaneTri.isChordless [a, b, c, d] := by
    refine ⟨by simp, by simp [hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne], ?_, ?_⟩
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
        | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
        | exact absurd rfl h1' | exact absurd rfl h2'
        | exact hno_ac | exact fun h => hno_ac (G_p.toPlaneTri.adj_symm h)
        | exact hno_bd | exact fun h => hno_bd (G_p.toPlaneTri.adj_symm h)
  obtain ⟨M, _, hM4, hM_adj, _⟩ := (G_p.lemma_cycles_4_5 hC).1 rfl
  obtain ⟨d₁, h1v, h1h, h1c⟩ := crit_dart G_p hcr1
  obtain ⟨d₂, h2v, h2h, h2c⟩ := crit_dart G_p hcr2
  have hM_opp1 : M = G_p.toPlaneTri.oppLeft d₁ ∨ M = G_p.toPlaneTri.oppRight d₁ := by
    have hbf := G_p.three_cycle_facial a b M hab (G_p.toPlaneTri.adj_symm (hM_adj b (by simp))) (hM_adj a (by simp))
    rcases (G_p.boundsFace_adj_and_opp hbf).2.2.2.1 d₁ (Or.inl ⟨h1v, h1h⟩) with hL | hR
    · exact Or.inl hL.symm
    · exact Or.inr hR.symm
  have hM_opp2 : M = G_p.toPlaneTri.oppLeft d₂ ∨ M = G_p.toPlaneTri.oppRight d₂ := by
    have hbf := G_p.three_cycle_facial c d M hcd (G_p.toPlaneTri.adj_symm (hM_adj d (by simp))) (hM_adj c (by simp))
    rcases (G_p.boundsFace_adj_and_opp hbf).2.2.2.1 d₂ (Or.inl ⟨h2v, h2h⟩) with hL | hR
    · exact Or.inl hL.symm
    · exact Or.inr hR.symm
  have hdisj : G_p.T.vert d₁ ≠ G_p.T.vert d₂ ∧ G_p.T.vert d₁ ≠ G_p.T.head d₂ ∧
      G_p.T.head d₁ ≠ G_p.T.vert d₂ ∧ G_p.T.head d₁ ≠ G_p.T.head d₂ := by
    rw [h1v, h1h, h2v, h2h]; exact ⟨hac_ne, had_ne, hbc_ne, hbd_ne⟩
  have hM_match : IsCritMatching G_p.toPlaneTri [d₁, d₂] :=
    ⟨fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl; exact h1c; exact h2c,
     List.Pairwise.cons (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rw [he]; exact hdisj) (List.pairwise_singleton _ _)⟩
  have hflip := totalP_flip_matching_ge_two G G_p hG [d₁, d₂] hM_match
  have hsh_empty : sharedDeg5 G_p.toPlaneTri [d₁, d₂] = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    have hw5 : G_p.deg w = 5 := (Finset.mem_filter.mp hw).2.1
    have hocc : 2 ≤ oppCount G_p.toPlaneTri [d₁, d₂] w := (Finset.mem_filter.mp hw).2.2
    have hw1 : w = G_p.toPlaneTri.oppLeft d₁ ∨ w = G_p.toPlaneTri.oppRight d₁ := by
      by_contra hn; unfold oppCount at hocc
      have : ([d₁, d₂].filter (fun e => w = G_p.toPlaneTri.oppLeft e ∨ w = G_p.toPlaneTri.oppRight e)).length ≤ 1 := by
        simp only [List.filter_cons, List.filter_nil, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp
      omega
    have hw2 : w = G_p.toPlaneTri.oppLeft d₂ ∨ w = G_p.toPlaneTri.oppRight d₂ := by
      by_contra hn; unfold oppCount at hocc
      have : ([d₁, d₂].filter (fun e => w = G_p.toPlaneTri.oppLeft e ∨ w = G_p.toPlaneTri.oppRight e)).length ≤ 1 := by
        simp only [List.filter_cons, List.filter_nil, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp
      omega
    have hle1 := crit_edges_shared_opp_card_le_one G_p h1c h2c hdisj
    have hwM : w ≠ M := fun h => by subst h; omega
    have hsub2 : ({M, w} : Finset V) ⊆
        ({G_p.toPlaneTri.oppLeft d₁, G_p.toPlaneTri.oppRight d₁} : Finset V) ∩
        ({G_p.toPlaneTri.oppLeft d₂, G_p.toPlaneTri.oppRight d₂} : Finset V) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_inter.mpr ?_
      rcases hx with rfl | rfl
      · exact ⟨by simpa using hM_opp1, by simpa using hM_opp2⟩
      · exact ⟨by simpa using hw1, by simpa using hw2⟩
    have := Finset.card_le_card hsub2
    rw [Finset.card_pair hwM.symm] at this; omega
  rw [hsh_empty, Finset.card_empty, hP5] at hflip
  simp at hflip

/-- Build a chordless 4-cycle `[a, b, c, d]` from 4 distinct positive vertices (`4 ≤ P`). -/
lemma isChordless_four_of_pos (G : PhysPlane D V) (hP4 : 4 ≤ G.toPlaneTri.totalP)
    {a b c d : V} (ha : 6 < G.deg a) (hb : 6 < G.deg b) (hc : 6 < G.deg c) (hd : 6 < G.deg d)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.toPlaneTri.adj a b) (hbc : G.toPlaneTri.adj b c)
    (hcd : G.toPlaneTri.adj c d) (hda : G.toPlaneTri.adj d a) :
    G.toPlaneTri.isChordless [a, b, c, d] := by
  have htf := (G.cor_bounds.2.2.2 hP4).2.2
  have hno_ac : ¬ G.toPlaneTri.adj a c := fun h =>
    htf a b c (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
      (by unfold PlaneTri.defc; omega) hab hbc (G.toPlaneTri.adj_symm h)
  have hno_bd : ¬ G.toPlaneTri.adj b d := fun h =>
    htf a b d (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
      (by unfold PlaneTri.defc; omega) hab h hda
  refine ⟨by simp, by simp [hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne], ?_, ?_⟩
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
      | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
      | exact absurd rfl h1' | exact absurd rfl h2'
      | exact hno_ac | exact fun h => hno_ac (G.toPlaneTri.adj_symm h)
      | exact hno_bd | exact fun h => hno_bd (G.toPlaneTri.adj_symm h)

/-- Helper: in any `C_4` of positive vertices with two nonadjacent positive vertices outside it,
`deg4_disj_two_pos_impossible` gives an immediate contradiction! -/
lemma no_C4_plus_two_nonadj_pos (G : PhysPlane D V) (hP4 : 4 ≤ G.toPlaneTri.totalP)
    {a b c d x y : V}
    (ha : 6 < G.deg a) (hb : 6 < G.deg b) (hc : 6 < G.deg c) (hd : 6 < G.deg d)
    (hx : 6 < G.deg x) (hy : 6 < G.deg y)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hxy : x ≠ y) (hnoxy : ¬ G.toPlaneTri.adj x y)
    (hx_not : x ∉ ([a, b, c, d] : List V).toFinset)
    (hy_not : y ∉ ([a, b, c, d] : List V).toFinset)
    (hab : G.toPlaneTri.adj a b) (hbc : G.toPlaneTri.adj b c)
    (hcd : G.toPlaneTri.adj c d) (hda : G.toPlaneTri.adj d a) : False := by
  have hC := isChordless_four_of_pos G hP4 ha hb hc hd hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne hab hbc hcd hda
  obtain ⟨M, _, hM4, _, hM_only⟩ := (G.lemma_cycles_4_5 hC).1 rfl
  exact G.deg4_disj_two_pos_impossible hx hy hxy hnoxy hM4 (fun h => hx_not (hM_only x h)) (fun h => hy_not (hM_only y h))

/-- **No 5-cycle in `G_+` when `P = 6`** (all vertices `deg 7`). -/
lemma no_C5_with_sixth_pos (G : PhysPlane D V) (hP6 : G.toPlaneTri.totalP = 6)
    (hall7 : ∀ v ∈ G.posVerts, G.deg v = 7)
    {a0 a1 a2 a3 a4 z : V}
    (hpos : a0 ∈ G.posVerts ∧ a1 ∈ G.posVerts ∧ a2 ∈ G.posVerts ∧ a3 ∈ G.posVerts ∧ a4 ∈ G.posVerts ∧ z ∈ G.posVerts)
    (hnod : ([a0, a1, a2, a3, a4, z] : List V).Nodup)
    (h01 : G.toPlaneTri.adj a0 a1) (h12 : G.toPlaneTri.adj a1 a2)
    (h23 : G.toPlaneTri.adj a2 a3) (h34 : G.toPlaneTri.adj a3 a4)
    (h40 : G.toPlaneTri.adj a4 a0) : False := by
  have hP4 : 4 ≤ G.toPlaneTri.totalP := by omega
  have htf := (G.cor_bounds.2.2.2 hP4).2.2
  have hdeg7 : G.deg a0 = 7 ∧ G.deg a1 = 7 ∧ G.deg a2 = 7 ∧ G.deg a3 = 7 ∧ G.deg a4 = 7 ∧ G.deg z = 7 :=
    ⟨hall7 _ hpos.1, hall7 _ hpos.2.1, hall7 _ hpos.2.2.1, hall7 _ hpos.2.2.2.1, hall7 _ hpos.2.2.2.2.1, hall7 _ hpos.2.2.2.2.2⟩
  have hno_tri : ∀ u v w : V, 6 < G.deg u → 6 < G.deg v → 6 < G.deg w →
      G.toPlaneTri.adj u v → G.toPlaneTri.adj v w → ¬ G.toPlaneTri.adj w u :=
    fun u v w hu hv hw => htf u v w (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
  let C : List V := [a0, a1, a2, a3, a4]
  have hC_nod : C.Nodup := by
    simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnod ⊢; tauto
  have hz_notC : z ∉ C.toFinset := by
    simp only [C, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnod; tauto
  have hC_adj : ∀ i : Fin C.length, G.toPlaneTri.adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by simp [C]))) := by
    intro ⟨k, hk⟩; have : k < 5 := hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · simp only [C, List.length_cons, List.length_nil]; exact h40
  have hC_nc : ∀ i j : Fin C.length,
      (i.val + 1) % C.length ≠ j.val → (j.val + 1) % C.length ≠ i.val → ¬ G.toPlaneTri.adj C[i] C[j] := by
    intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
    have hk5 : k < 5 := hk; have hl5 : l < 5 := hl
    have h1' : (k + 1) % 5 ≠ l := h1; have h2' : (l + 1) % 5 ≠ k := h2
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rintro ⟨e, e1, e2⟩; exact G.no_loop e (e1.trans e2.symm))
      | exact absurd rfl h1' | exact absurd rfl h2'
      | exact hno_tri a0 a1 a2 (by omega) (by omega) (by omega) h01 h12
      | exact fun h => hno_tri a0 a1 a2 (by omega) (by omega) (by omega) h01 h12 (G.toPlaneTri.adj_symm h)
      | exact hno_tri a1 a2 a3 (by omega) (by omega) (by omega) h12 h23
      | exact fun h => hno_tri a1 a2 a3 (by omega) (by omega) (by omega) h12 h23 (G.toPlaneTri.adj_symm h)
      | exact hno_tri a2 a3 a4 (by omega) (by omega) (by omega) h23 h34
      | exact fun h => hno_tri a2 a3 a4 (by omega) (by omega) (by omega) h23 h34 (G.toPlaneTri.adj_symm h)
      | exact hno_tri a3 a4 a0 (by omega) (by omega) (by omega) h34 h40
      | exact fun h => hno_tri a3 a4 a0 (by omega) (by omega) (by omega) h34 h40 (G.toPlaneTri.adj_symm h)
      | exact hno_tri a4 a0 a1 (by omega) (by omega) (by omega) h40 h01
      | exact fun h => hno_tri a4 a0 a1 (by omega) (by omega) (by omega) h40 h01 (G.toPlaneTri.adj_symm h)
  have hC : G.toPlaneTri.isChordless C := ⟨by simp [C], hC_nod, hC_adj, hC_nc⟩
  obtain ⟨intV, e_i, hdisj, hclosed, hopp, heuler, ht0, ht1, ht2, ht3, hwheel⟩ :=
    G.cycle_enclosure C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have hdefc_le3 := G.chordless_cycle_interior_defc_le_three hC hdisj hclosed hopp
  have hdefc_eq : ∑ v ∈ intV, (-G.toPlaneTri.defc v) = 3 * (intV.card : ℤ) - 5 + 3 - (e_i : ℤ) := by
    have h1 : ∑ v ∈ intV, (-G.toPlaneTri.defc v) = 6 * (intV.card : ℤ) - ∑ v ∈ intV, (G.deg v : ℤ) := by
      unfold PlaneTri.defc
      rw [Finset.sum_congr rfl (fun v _ => show -((G.deg v : ℤ) - 6) = 6 - (G.deg v : ℤ) by ring),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hlen : C.length = 5 := rfl; rw [hlen] at heuler; omega
  have hne0 : intV.card ≠ 0 := fun h0 => by
    obtain ⟨i, j, hadj, h1, h2⟩ := ht0 h0 (by simp [C]); exact hC_nc i j h1 h2 hadj
  have hlt3 : intV.card < 3 := by by_contra hge; push Not at hge; have := ht3 hge; omega
  have hPeq : G.posVerts = insert z C.toFinset := by
    have hsub : insert z C.toFinset ⊆ G.posVerts := by
      intro x hx; simp only [C, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpos.2.2.2.2.2
      · exact hpos.1
      · exact hpos.2.1
      · exact hpos.2.2.1
      · exact hpos.2.2.2.1
      · exact hpos.2.2.2.2.1
    symm; apply Finset.eq_of_subset_of_card_le hsub
    have hcard6 : G.posVerts.card = 6 := by
      have hs := G.sum_defc_posVerts_eq_totalP
      rw [hP6, Finset.sum_congr rfl (fun v hv => show G.toPlaneTri.defc v = 1 by unfold PlaneTri.defc; rw [hall7 v hv]; norm_num)] at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs; omega
    have hcard_rhs : (insert z C.toFinset).card = 6 := by
      rw [Finset.card_insert_of_notMem hz_notC, List.toFinset_card_of_nodup hC_nod]; rfl
    omega
  rcases (by omega : intV.card = 1 ∨ intV.card = 2) with hc1 | hc2
  · -- Single `deg 5` vertex `u` inside `C`: `X = posVerts ∪ {u}` has `∑ d = 5` and `|Eu| ≤ 2`!
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    have hei0 := ht1 (Finset.card_singleton u)
    simp only [Finset.sum_singleton, Finset.card_singleton, hei0] at heuler
    have hu5 : G.deg u = 5 := by have : C.length = 5 := rfl; rw [this] at heuler; omega
    have hu_adj : ∀ v ∈ C.toFinset, G.toPlaneTri.adj u v := hwheel (Finset.card_singleton u) u (Finset.mem_singleton_self u)
    have hno_uz : ¬ G.toPlaneTri.adj u z := fun h => by
      rcases hclosed u (Finset.mem_singleton_self u) z h with hz1 | hz2
      · rw [Finset.mem_singleton.mp hz1] at h; rcases h with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
      · exact hz_notC hz2
    -- `z` neighbors at most 2 vertices of `C` (triangle-free!).
    let NzC : Finset V := C.toFinset.filter (fun v => G.toPlaneTri.adj z v)
    have hNzC_le2 : NzC.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hno_adj_in : ∀ x ∈ NzC, ∀ y ∈ NzC, ¬ G.toPlaneTri.adj x y := fun x hx y hy hxy =>
        hno_tri z x y (by omega)
          (by have := (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1); rw [hall7 x this]; omega)
          (by have := (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_filter.mp hy).1); rw [hall7 y this]; omega)
          (Finset.mem_filter.mp hx).2 hxy (G.toPlaneTri.adj_symm (Finset.mem_filter.mp hy).2)
      -- On `Fin 5`, no independent set has size `≥ 3`!
      let I : Finset (Fin 5) := Finset.univ.filter (fun i => C[i.val]'(by simp [C]) ∈ NzC)
      have hI_card : I.card = NzC.card := by
        apply Finset.card_bij (fun (i : Fin 5) _ => C[i.val]'(by simp [C]))
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i _ j _ hij; exact Fin.ext ((List.nodup_iff_injective_getElem.mp hC_nod) (a₁ := ⟨i.val, by simp [C]⟩) (a₂ := ⟨j.val, by simp [C]⟩) hij |> congrArg Fin.val)
        · intro y hy
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
          exact ⟨⟨k, by simp [C] at hk; exact hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
      have hI_ind : ∀ i ∈ I, ∀ j ∈ I, (i.val + 1) % 5 ≠ j.val := fun i hi j hj heq => by
        have h1 := hC_adj ⟨i.val, by simp [C]⟩
        have hidx : ((i.val + 1) % C.length) = j.val := heq
        have h2 : G.toPlaneTri.adj (C[i.val]'(by simp [C])) (C[j.val]'(by simp [C])) := by
          convert h1 using 2; exact hidx.symm
        exact hno_adj_in _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2 h2
      have hno3 : ∀ S : Finset (Fin 5), 3 ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, (i.val + 1) % 5 = j.val := by decide
      obtain ⟨i, hi, j, hj, heq⟩ := hno3 I (by omega)
      exact hI_ind i hi j hj heq
    let X : Finset V := insert u G.posVerts
    let Eu : Finset (Sym2 V) := NzC.image (fun x => s(z, x))
    have hbin := G.lemma_binary_edges X Eu fun d' hd' => by
      rcases hd' with ⟨hd1, hd2, hneL, hneR⟩
      have hkill_u : ∀ x ∈ C.toFinset, ∀ y ∈ C.toFinset,
          G.toPlaneTri.adj x y →
          (G.T.vert d' = x ∧ G.T.head d' = y) → False := fun x hx y hy hxy ⟨h1, h2⟩ => by
        rcases G.three_cycle_supports (Finset.mem_insert_of_mem (hPeq ▸ Finset.mem_insert_of_mem hx))
          (Finset.mem_insert_of_mem (hPeq ▸ Finset.mem_insert_of_mem hy)) (Finset.mem_insert_self u _)
          hxy (G.toPlaneTri.adj_symm (hu_adj y hy)) (G.toPlaneTri.adj_symm (hu_adj x hx)) (Or.inl ⟨h1, h2⟩) with hL | hR
        · exact hneL hL
        · exact hneR hR
      dsimp only [X] at hd1 hd2
      rw [hPeq] at hd1 hd2
      simp only [Finset.mem_insert] at hd1 hd2
      rcases hd1 with h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) (G.no_loop d')
      · exact absurd (h1 ▸ h2 ▸ ⟨d', rfl, rfl⟩) hno_uz
      · exfalso
        -- spoke `u → x` (`x ∈ C`): supported by `x`'s neighbor on `C`!
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2)
        have hnbr_in : C[(k + 1) % C.length]'(Nat.mod_lt _ (by simp [C])) ∈ C.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hux : G.toPlaneTri.adj u (G.T.head d') := ⟨d', h1, rfl⟩
        have hxy : G.toPlaneTri.adj (G.T.head d') (C[(k + 1) % C.length]'(Nat.mod_lt _ (by simp [C]))) := by
          rw [← hkeq]; exact hC_adj ⟨k, hk⟩
        have huy : G.toPlaneTri.adj u (C[(k + 1) % C.length]'(Nat.mod_lt _ (by simp [C]))) := hu_adj _ hnbr_in
        rcases G.three_cycle_supports (Finset.mem_insert_self u G.posVerts)
          (Finset.mem_insert_of_mem (hPeq ▸ Finset.mem_insert_of_mem h2))
          (Finset.mem_insert_of_mem (hPeq ▸ Finset.mem_insert_of_mem hnbr_in))
          hux hxy huy (Or.inl ⟨h1, rfl⟩) with hL | hR
        · exact hneL hL
        · exact hneR hR
      · exact absurd (G.toPlaneTri.adj_symm (h1 ▸ h2 ▸ ⟨d', rfl, rfl⟩)) hno_uz
      · exact absurd (h1.trans h2.symm) (G.no_loop d')
      · exact Finset.mem_image.mpr ⟨G.T.head d', Finset.mem_filter.mpr ⟨h2, ⟨d', h1, rfl⟩⟩, by rw [h1]⟩
      · exfalso
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
        have hnbr_in : C[(k + 1) % C.length]'(Nat.mod_lt _ (by simp [C])) ∈ C.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hxu : G.toPlaneTri.adj (G.T.vert d') u := ⟨d', rfl, h2⟩
        have hxy : G.toPlaneTri.adj (G.T.vert d') (C[(k + 1) % C.length]'(Nat.mod_lt _ (by simp [C]))) := by
          rw [← hkeq]; exact hC_adj ⟨k, hk⟩
        have huy : G.toPlaneTri.adj u (C[(k + 1) % C.length]'(Nat.mod_lt _ (by simp [C]))) := hu_adj _ hnbr_in
        rcases G.three_cycle_supports (Finset.mem_insert_of_mem (hPeq ▸ Finset.mem_insert_of_mem h1))
          (Finset.mem_insert_self u G.posVerts)
          (Finset.mem_insert_of_mem (hPeq ▸ Finset.mem_insert_of_mem hnbr_in))
          hxu huy hxy (Or.inl ⟨rfl, h2⟩) with hL | hR
        · exact hneL hL
        · exact hneR hR
      · rw [Sym2.eq_swap]; exact Finset.mem_image.mpr ⟨G.T.vert d', Finset.mem_filter.mpr ⟨h1, G.toPlaneTri.adj_symm ⟨d', rfl, h2⟩⟩, by rw [h2]⟩
      · exfalso; exact hkill_u _ h1 _ h2 ⟨d', rfl, rfl⟩ ⟨rfl, rfl⟩
    have hu_not : u ∉ G.posVerts := fun h => by have := hall7 u h; omega
    have hsumX : ∑ v ∈ X, G.toPlaneTri.defc v = 5 := by
      dsimp only [X]; rw [Finset.sum_insert hu_not, G.sum_defc_posVerts_eq_totalP, hP6]
      unfold PlaneTri.defc; rw [hu5]; norm_num
    have hEu_le : Eu.card ≤ 2 := le_trans Finset.card_image_le hNzC_le2
    omega
  · -- Two adjacent `u (deg 4), w (deg 5)` inside `C`: `u` misses 2 vertices of `C`, and misses `z`!
    have ⟨hle1, hex_adj⟩ := ht2 hc2
    have hei1 : e_i = 1 := by omega
    obtain ⟨u, hu, w, hw, huw_ne, huw_adj⟩ := hex_adj hei1
    have hpair : intV = {u, w} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huw_ne, hc2]
    rw [hpair, Finset.sum_pair huw_ne, Finset.card_pair huw_ne, hei1] at heuler
    have hdu := G.deg_ge_four u; have hdw := G.deg_ge_four w
    have hswap : ∃ u' w' : V, u' ∈ intV ∧ w' ∈ intV ∧ u' ≠ w' ∧ G.toPlaneTri.adj u' w' ∧ G.deg u' = 4 ∧ G.deg w' = 5 := by
      have hlen : C.length = 5 := rfl; rw [hlen] at heuler
      rcases (by omega : (G.deg u = 4 ∧ G.deg w = 5) ∨ (G.deg u = 5 ∧ G.deg w = 4)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u, w, hu, hw, huw_ne, huw_adj, h1, h2⟩
      · exact ⟨w, u, hw, hu, huw_ne.symm, G.toPlaneTri.adj_symm huw_adj, h2, h1⟩
    obtain ⟨u', w', hu', hw', hu'w', hu'w'_adj, hu'4, hw'5⟩ := hswap
    have hpair' : intV = {u', w'} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hu'w', hc2]
    have hno_u'z : ¬ G.toPlaneTri.adj u' z := fun h => by
      rcases hclosed u' hu' z h with hz1 | hz2
      · rw [hpair'] at hz1; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl <;> omega
      · exact hz_notC hz2
    -- `u'` misses at least 2 vertices of `C` (since `deg u' = 4` and `u' ~ w'`).
    let missed := C.toFinset.filter (fun x => ¬ G.toPlaneTri.adj u' x)
    have hmissed_ge2 : 2 ≤ missed.card := by
      let hit := C.toFinset.filter (fun x => G.toPlaneTri.adj u' x)
      have hhit_le3 : hit.card ≤ 3 := by
        obtain ⟨nu, hnu_inj, hnu_iff, _⟩ := link_cycle G hu'4
        obtain ⟨iw, hiw⟩ := (hnu_iff w').mp hu'w'_adj
        have hsub : insert iw (hit.attach.image (fun ⟨x, hx⟩ => ((hnu_iff x).mp (Finset.mem_filter.mp hx).2).choose)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hcard_le := Finset.card_le_card hsub
        have hnot_iw : iw ∉ hit.attach.image (fun ⟨x, hx⟩ => ((hnu_iff x).mp (Finset.mem_filter.mp hx).2).choose) := by
          intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨x, hx⟩, _, heq⟩
          have hx_eq : x = w' := by
            have h1 := ((hnu_iff x).mp (Finset.mem_filter.mp hx).2).choose_spec
            dsimp only at heq
            rw [← h1, heq, hiw]
          exact Finset.disjoint_left.mp hdisj hw' (hx_eq ▸ (Finset.mem_filter.mp hx).1)
        have hinj_img : (hit.attach.image (fun ⟨x, hx⟩ => ((hnu_iff x).mp (Finset.mem_filter.mp hx).2).choose)).card = hit.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro ⟨x, hx⟩ ⟨y, hy⟩ heq
            have h1 := ((hnu_iff x).mp (Finset.mem_filter.mp hx).2).choose_spec
            have h2 := ((hnu_iff y).mp (Finset.mem_filter.mp hy).2).choose_spec
            dsimp only at heq
            exact Subtype.ext (h1.symm.trans (by rw [heq]; exact h2))
        rw [Finset.card_insert_of_notMem hnot_iw, hinj_img] at hcard_le
        simp only [Finset.card_univ, Fintype.card_fin] at hcard_le; omega
      have htot : hit.card + missed.card = C.toFinset.card := Finset.card_filter_add_card_filter_not _
      have hC5 : C.toFinset.card = 5 := by rw [List.toFinset_card_of_nodup hC_nod]; rfl
      omega
    obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < missed.card)
    have hx_C := (Finset.mem_filter.mp hx).1; have hx_no := (Finset.mem_filter.mp hx).2
    have hy_C := (Finset.mem_filter.mp hy).1; have hy_no := (Finset.mem_filter.mp hy).2
    have hx_pos : 6 < G.deg x := by have := hall7 x (hPeq ▸ Finset.mem_insert_of_mem hx_C); omega
    have hy_pos : 6 < G.deg y := by have := hall7 y (hPeq ▸ Finset.mem_insert_of_mem hy_C); omega
    by_cases hxy_adj : G.toPlaneTri.adj x y
    · -- Since `x ~ y`, `z` cannot be adjacent to BOTH `x` and `y` (triangle-free!).
      by_cases hzx : G.toPlaneTri.adj z x
      · have hno_zy : ¬ G.toPlaneTri.adj z y := fun hzy =>
          hno_tri z x y (by omega) hx_pos hy_pos hzx hxy_adj (G.toPlaneTri.adj_symm hzy)
        have hzy_ne : z ≠ y := fun h => hz_notC (h ▸ hy_C)
        exact G.deg4_disj_two_pos_impossible (by omega) hy_pos hzy_ne hno_zy hu'4 hno_u'z hy_no
      · have hzx_ne : z ≠ x := fun h => hz_notC (h ▸ hx_C)
        exact G.deg4_disj_two_pos_impossible (by omega) hx_pos hzx_ne hzx hu'4 hno_u'z hx_no
    · exact G.deg4_disj_two_pos_impossible hx_pos hy_pos hxy_ne hxy_adj hu'4 hx_no hy_no

/-! ### Part 2: Elimination of `totalP = 6` -/

/-- No `deg 8` vertex when `totalP = 6` (`|G_+| = 5`, `|E| ≥ 6`, triangle-free ⇒ `K_{2,3}`). -/
lemma no_P6_deg8 (G_p : PhysPlane D V) (hP6 : G_p.toPlaneTri.totalP = 6)
    {c : V} (hc : G_p.deg c = 8) : False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hbounds := G_p.cor_bounds.2.2.2 hP4
  have hc_pos : c ∈ G_p.posVerts := G_p.mem_posVerts_iff.mpr (by omega)
  have hrest_deg7 : ∀ v ∈ G_p.posVerts.erase c, G_p.deg v = 7 := fun v hv => by
    have hgt := G_p.mem_posVerts_iff.mp (Finset.mem_of_mem_erase hv)
    have hle := hbounds.2.1 c v (Finset.ne_of_mem_erase hv).symm (by unfold PlaneTri.defc; omega)
    unfold PlaneTri.defc at hle; omega
  have hcard5 : G_p.posVerts.card = 5 := by
    have hs := G_p.sum_defc_posVerts_eq_totalP
    rw [hP6, ← Finset.add_sum_erase _ _ hc_pos] at hs
    rw [Finset.sum_congr rfl (fun v hv => show G_p.toPlaneTri.defc v = 1 by unfold PlaneTri.defc; rw [hrest_deg7 v hv]; norm_num)] at hs
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    have hcard_er := Finset.card_erase_of_mem hc_pos
    unfold PlaneTri.defc at hs; omega
  set dP : V → ℕ := fun u => (G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v)).card
  have hE_ge6 : 6 ≤ (inducedEdges G_p.toPlaneTri G_p.posVerts).card := by
    have hb := inducedEdges_lower G_p G_p.posVerts
    rw [G_p.sum_defc_posVerts_eq_totalP, hP6] at hb; omega
  have hsum_deg : 12 ≤ ∑ u ∈ G_p.posVerts, dP u := by
    have hs := inducedEdges_card_eq_sum_deg G_p G_p.posVerts
    change 2 * (inducedEdges G_p.toPlaneTri G_p.posVerts).card = ∑ u ∈ G_p.posVerts, dP u at hs
    omega
  have htf : ∀ u ∈ G_p.posVerts, ∀ v ∈ G_p.posVerts, ∀ w ∈ G_p.posVerts,
      G_p.toPlaneTri.adj u v → G_p.toPlaneTri.adj v w → ¬ G_p.toPlaneTri.adj w u :=
    fun u hu v hv w hw => hbounds.2.2 u v w
      (by have := G_p.mem_posVerts_iff.mp hu; unfold PlaneTri.defc; omega)
      (by have := G_p.mem_posVerts_iff.mp hv; unfold PlaneTri.defc; omega)
      (by have := G_p.mem_posVerts_iff.mp hw; unfold PlaneTri.defc; omega)
  -- Since `|G_+| = 5` and `∑ dP ≥ 12`, some vertex `x` has `dP x ≥ 3`!
  have hex3 : ∃ x ∈ G_p.posVerts, 3 ≤ dP x := by
    by_contra h; push Not at h
    have hsum_le : ∑ u ∈ G_p.posVerts, dP u ≤ ∑ _u ∈ G_p.posVerts, 2 :=
      Finset.sum_le_sum fun u hu => by have := h u hu; omega
    rw [Finset.sum_const, smul_eq_mul, hcard5] at hsum_le
    simp only [mul_comm] at hsum_le
    have h12 : 12 ≤ ∑ u ∈ G_p.posVerts, dP u := hsum_deg
    omega
  obtain ⟨x, hxP, hx3⟩ := hex3
  set Nx := G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj x v)
  have hNx_eq_dP : Nx.card = dP x := rfl
  have hx_notNx : x ∉ Nx := fun h => by
    rcases (Finset.mem_filter.mp h).2 with ⟨d, h1, h2⟩; exact G_p.no_loop d (h1.trans h2.symm)
  have hNx_ind : ∀ u ∈ Nx, ∀ v ∈ Nx, ¬ G_p.toPlaneTri.adj u v := fun u hu v hv huv =>
    htf x hxP u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
      (Finset.mem_filter.mp hu).2 huv (G_p.toPlaneTri.adj_symm (Finset.mem_filter.mp hv).2)
  set rest := G_p.posVerts \ Nx
  have hrest_sub : ∀ u ∈ Nx, G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj u v) ⊆ rest := fun u hu v hv =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1, fun hvN => hNx_ind u hu v hvN (Finset.mem_filter.mp hv).2⟩
  have hsd_eq : rest.card + Nx.card = G_p.posVerts.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hx_le2 : rest.card ≤ 2 := by omega
  have hdx_le_r : dP x ≤ 3 := by
    have hsub_x : Nx ⊆ G_p.posVerts.erase x := fun v hv =>
      Finset.mem_erase.mpr ⟨fun heq => hx_notNx (heq ▸ hv), (Finset.mem_filter.mp hv).1⟩
    have := Finset.card_le_card hsub_x
    rw [Finset.card_erase_of_mem hxP, hcard5] at this
    -- Since `dP x = 4` would force `Nx = posVerts.erase x` (`rest = {x}`), then every `u ∈ Nx` has `dP u = 1`, giving `∑ dP = 8 < 12`!
    by_contra hgt; push Not at hgt
    have hNx4 : Nx.card = 4 := by omega
    have hrest1 : rest.card = 1 := by omega
    have hsum_Nx : ∑ u ∈ Nx, dP u ≤ 4 := by
      have := Finset.sum_le_sum (s := Nx) (f := dP) (g := fun _ => 1) fun u hu =>
        hrest1 ▸ Finset.card_le_card (hrest_sub u hu)
      simp only [Finset.sum_const, smul_eq_mul, hNx4] at this; omega
    have hsum_split : ∑ u ∈ G_p.posVerts, dP u = ∑ u ∈ Nx, dP u + dP x := by
      have hrest_eq : rest = {x} := Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hxP, hx_notNx⟩)) (by simp only [Finset.card_singleton]; linarith) |>.symm
      have hu : G_p.posVerts = Nx ∪ rest := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [hu, Finset.sum_union disjoint_sdiff_self_right, hrest_eq, Finset.sum_singleton]
    have hdx4 : dP x = 4 := by omega
    have h12 : 12 ≤ ∑ u ∈ G_p.posVerts, dP u := hsum_deg
    omega
  have hNx_c3 : Nx.card = 3 := by omega
  have hrest_c2 : rest.card = 2 := by omega
  have hx_rest : x ∈ rest := Finset.mem_sdiff.mpr ⟨hxP, hx_notNx⟩
  have hy_ex : (rest.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx_rest, hrest_c2]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hy_ex
  have hy_rest : y ∈ rest := Finset.mem_of_mem_erase (hy_eq ▸ Finset.mem_singleton_self y)
  have hxy : x ≠ y := (Finset.ne_of_mem_erase (hy_eq ▸ Finset.mem_singleton_self y)).symm
  have hrest_eq : rest = {x, y} := by
    rw [← Finset.insert_erase hx_rest, hy_eq]
  have hy_notNx : y ∉ Nx := (Finset.mem_sdiff.mp hy_rest).2
  have hno_xy : ¬ G_p.toPlaneTri.adj x y := fun h => hy_notNx (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy_rest).1, h⟩)
  -- Every `u ∈ Nx` has `dP u ≤ 2`, so `∑_{u ∈ Nx} dP u ≤ 6`, forcing `dP x + dP y ≥ 6`, hence `dP y ≥ 3`, so `y ~ all of Nx`!
  have hsum_Nx : ∑ u ∈ Nx, dP u ≤ 6 := by
    have := Finset.sum_le_sum (s := Nx) (f := dP) (g := fun _ => 2) (fun u hu => by
      exact hrest_c2 ▸ Finset.card_le_card (hrest_sub u hu))
    simp only [Finset.sum_const, smul_eq_mul, hNx_c3] at this; omega
  have hsum_split : ∑ u ∈ G_p.posVerts, dP u = ∑ u ∈ Nx, dP u + (dP x + dP y) := by
    have hu : G_p.posVerts = Nx ∪ rest := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    conv_lhs => rw [hu, Finset.sum_union disjoint_sdiff_self_right, hrest_eq, Finset.sum_pair hxy]
  have hdy3 : 3 ≤ dP y := by
    have hdx3 : dP x = 3 := by rw [← hNx_eq_dP, hNx_c3]
    have h12 : 12 ≤ ∑ u ∈ G_p.posVerts, dP u := hsum_deg
    omega
  have hNy_sub : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj y v) ⊆ Nx := fun v hv => by
    have hvP := (Finset.mem_filter.mp hv).1
    by_contra hn
    have hv_r : v ∈ rest := Finset.mem_sdiff.mpr ⟨hvP, hn⟩
    rw [hrest_eq] at hv_r; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_r
    rcases hv_r with rfl | rfl
    · exact hno_xy (G_p.toPlaneTri.adj_symm (Finset.mem_filter.mp hv).2)
    · rcases (Finset.mem_filter.mp hv).2 with ⟨d, h1, h2⟩; exact G_p.no_loop d (h1.trans h2.symm)
  have hNy_eq : G_p.posVerts.filter (fun v => G_p.toPlaneTri.adj y v) = Nx :=
    Finset.eq_of_subset_of_card_le hNy_sub (by change Nx.card ≤ dP y; omega)
  obtain ⟨u, v, w, huv, huw, hvw, hNx_eq⟩ := Finset.card_eq_three.mp hNx_c3
  have huN : u ∈ Nx := by rw [hNx_eq]; simp
  have hvN : v ∈ Nx := by rw [hNx_eq]; simp
  have hwN : w ∈ Nx := by rw [hNx_eq]; simp
  exact no_K23_pos G_p hxy hno_xy
    (G_p.mem_posVerts_iff.mp (Finset.mem_filter.mp huN).1)
    (G_p.mem_posVerts_iff.mp (Finset.mem_filter.mp hvN).1)
    (G_p.mem_posVerts_iff.mp (Finset.mem_filter.mp hwN).1)
    huv hvw huw
    (Finset.mem_filter.mp huN).2 (Finset.mem_filter.mp (hNy_eq.symm ▸ huN)).2
    (Finset.mem_filter.mp hvN).2 (Finset.mem_filter.mp (hNy_eq.symm ▸ hvN)).2
    (Finset.mem_filter.mp hwN).2 (Finset.mem_filter.mp (hNy_eq.symm ▸ hwN)).2

private lemma bit6_eq (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) >>> i.val) &&& 1 == 1) =
    match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
  revert b0 b1 b2 b3 b4 b5 i; decide +kernel

private lemma bit7_eq (b0 b1 b2 b3 b4 b5 b6 : Bool) (i : Fin 7) :
    ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0)) >>> i.val) &&& 1 == 1) =
    match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6 := by
  revert b0 b1 b2 b3 b4 b5 b6 i; decide +kernel

/-- Helper: `konig_C6` + 4 rules yield a 3-edge critical matching on `C_6`. -/
lemma C6_has_crit_matching (G_p : PhysPlane D V) (hP4 : 4 ≤ G_p.toPlaneTri.totalP)
    (v : Fin 6 → V)
    (hpos : ∀ i : Fin 6, 6 < G_p.deg (v i))
    (hinj : Function.Injective v)
    (hadj : ∀ i : Fin 6, G_p.toPlaneTri.adj (v i) (v (i + 1)))
    (hno : ∀ i j : Fin 6, j ≠ i + 1 → i ≠ j + 1 → ¬ G_p.toPlaneTri.adj (v i) (v j)) :
    ∃ ms : List D, IsCritMatching G_p.toPlaneTri ms ∧ ms.length = 3 := by
  let cr : Fin 6 → Bool := fun e => decide (G_p.isCriticalEdge (v e) (v (e + 1)))
  let mask : Fin 64 := ⟨∑ e : Fin 6, if cr e then 2 ^ e.val else 0, by
    have hle : ∑ e : Fin 6, (if cr e then 2 ^ e.val else 0) ≤ ∑ e : Fin 6, 2 ^ e.val :=
      Finset.sum_le_sum fun e _ => by split_ifs <;> simp
    have hsum : ∑ e : Fin 6, 2 ^ e.val = 63 := by decide
    omega⟩
  have hbit : ∀ e : Fin 6, ((mask.val >>> e.val) &&& 1 == 1) = cr e := by
    intro e
    have hsum_eq : mask.val =
        (if cr 0 then 1 else 0) + (if cr 1 then 2 else 0) + (if cr 2 then 4 else 0) +
        (if cr 3 then 8 else 0) + (if cr 4 then 16 else 0) + (if cr 5 then 32 else 0) := by
      change ∑ k : Fin 6, (if cr k then 2 ^ k.val else 0) = _
      rw [Fin.sum_univ_six]; norm_num
    rw [hsum_eq, bit6_eq]; fin_cases e <;> rfl
  have hbuild : ∀ (a b c : Fin 6), cr a = true → cr b = true → cr c = true →
      a ≠ b → a ≠ b + 1 → a + 1 ≠ b → a + 1 ≠ b + 1 →
      a ≠ c → a ≠ c + 1 → a + 1 ≠ c → a + 1 ≠ c + 1 →
      b ≠ c → b ≠ c + 1 → b + 1 ≠ c → b + 1 ≠ c + 1 →
      ∃ ms : List D, IsCritMatching G_p.toPlaneTri ms ∧ ms.length = 3 := by
    intro a b c ha hb hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    obtain ⟨d1, h1v, h1h, h1c⟩ := crit_dart G_p (of_decide_eq_true ha)
    obtain ⟨d2, h2v, h2h, h2c⟩ := crit_dart G_p (of_decide_eq_true hb)
    obtain ⟨d3, h3v, h3h, h3c⟩ := crit_dart G_p (of_decide_eq_true hc)
    refine ⟨[d1, d2, d3], ⟨?_, ?_⟩, rfl⟩
    · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> assumption
    · refine List.Pairwise.cons (fun d hd => ?_) (List.Pairwise.cons (fun d hd => ?_) (List.pairwise_singleton _ _))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · rw [h1v, h1h, h2v, h2h]; exact ⟨hinj.ne h1, hinj.ne h2, hinj.ne h3, hinj.ne h4⟩
        · rw [h1v, h1h, h3v, h3h]; exact ⟨hinj.ne h5, hinj.ne h6, hinj.ne h7, hinj.ne h8⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rw [hd, h2v, h2h, h3v, h3h]
        exact ⟨hinj.ne h9, hinj.ne h10, hinj.ne h11, hinj.ne h12⟩
  rcases konig_C6 mask with hm0 | hm1 | ⟨u, w, hcov⟩
  · simp only [hbit, Bool.and_eq_true] at hm0
    exact hbuild 0 2 4 hm0.1.1 hm0.1.2 hm0.2
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · simp only [hbit, Bool.and_eq_true] at hm1
    exact hbuild 1 3 5 hm1.1.1 hm1.1.2 hm1.2
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exfalso
    have hnc : ∀ e : Fin 6, G_p.isCriticalEdge (v e) (v (e + 1)) →
        e = u ∨ e + 1 = u ∨ e = w ∨ e + 1 = w := fun e h => hcov e (by dsimp only; rw [hbit]; exact decide_eq_true h)
    have hf6_1 : ∀ x : Fin 6, x ≠ x + 1 := by decide
    have hf6_2 : ∀ x : Fin 6, x ≠ x + 2 := by decide
    have hf6_3 : ∀ x : Fin 6, x + 1 ≠ x + 2 := by decide
    have hf6_4 : ∀ x : Fin 6, x + 2 ≠ x + 1 := by decide
    have hf6_5 : ∀ x y : Fin 6, x = y + 1 → y = x + 5 := by decide
    have hf6_7 : ∀ x : Fin 6, x + 1 + 1 = x + 2 := by decide
    have hf6_8 : ∀ x : Fin 6, x ≠ x + 2 + 1 := by decide
    have hf6_14 : ∀ x : Fin 6, x + 2 + 1 = x + 3 := by decide
    have hf6_15 : ∀ x : Fin 6, x + 2 + 5 = x + 1 := by decide
    have hf6_9 : ∀ x y : Fin 6, x + 1 = y + 1 → x = y := by decide
    have hf6_10 : ∀ x y : Fin 6, x + 1 + 1 = y → y = x + 2 := fun x y h => by rw [← h, hf6_7]
    have hf6_11 : ∀ x y : Fin 6, y + 1 + 1 = x → x = y + 2 := fun x y h => by rw [← h, hf6_7]
    have hf6_12 : ∀ x y : Fin 6, x = y + 1 + 1 → x = y + 2 := fun x y h => by rwa [hf6_7] at h
    have hf6_13 : ∀ x y : Fin 6, x + 1 = y + 1 + 1 → x = y + 1 := by decide
    -- Helper: kill an isolated path `x-(x+1)-(x+2)` + `y` avoiding `{u, w}`.
    have hkill_iso : ∀ (x y : Fin 6), x ≠ u → x ≠ w → x + 1 ≠ u → x + 1 ≠ w → x + 2 ≠ u → x + 2 ≠ w →
        y ≠ x → y ≠ x + 1 → y ≠ x + 2 → y ≠ x + 3 → y ≠ x + 5 → False := by
      intro x y hx1 hx2 hx3 hx4 hx5 hx6 hy1 hy2 hy3 hy4 hy5
      have hrule := G_p.rule_isolated hP4 (hpos x) (hpos (x + 1)) (hpos (x + 2)) (hpos y)
        (hinj.ne (hf6_1 x)) (hinj.ne (hf6_2 x)) (hinj.ne hy1.symm)
        (hinj.ne (hf6_3 x)) (hinj.ne hy2.symm) (hinj.ne hy3.symm)
        (hadj x) (by rw [← hf6_7 x]; exact hadj (x + 1))
        (hno x (x + 2) (hf6_4 x) (hf6_8 x))
        (hno x y (fun h => hy2 h) (fun h => hy5 (hf6_5 x y h)))
        (hno (x + 1) y (fun h => hy3 (by rwa [hf6_7] at h)) (fun h => hy1 (hf6_9 y x h.symm)))
        (hno (x + 2) y (fun h => hy4 (by rwa [hf6_14 x] at h))
          (fun h => hy2 (by have := hf6_5 (x + 2) y h; rwa [hf6_15 x] at this)))
      rcases hrule with hc1 | hc2
      · rcases hnc x hc1 with h | h | h | h
        · exact hx1 h
        · exact hx3 h
        · exact hx2 h
        · exact hx4 h
      · rcases hnc (x + 1) (by rwa [hf6_7 x]) with h | h | h | h
        · exact hx3 h
        · exact hx5 (by rwa [hf6_7 x] at h)
        · exact hx4 h
        · exact hx6 (by rwa [hf6_7 x] at h)
    have hkill_match : ∀ (x y : Fin 6), x ≠ u → x ≠ w → x + 1 ≠ u → x + 1 ≠ w →
        y ≠ u → y ≠ w → y + 1 ≠ u → y + 1 ≠ w →
        x ≠ y → x ≠ y + 1 → x + 1 ≠ y → x + 1 ≠ y + 1 →
        y ≠ x + 2 → x ≠ y + 2 → False := by
      intro x y hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4 hxy hxy1 hx1y hx1y1 hyx2 hxy2
      have hrule := G_p.rule_matching hP4 (hpos x) (hpos (x + 1)) (hpos y) (hpos (y + 1))
        (hinj.ne (hf6_1 x)) (hinj.ne hxy) (hinj.ne hxy1)
        (hinj.ne hx1y) (hinj.ne hx1y1) (hinj.ne (hf6_1 y))
        (hadj x) (hadj y)
        (hno x y (fun h => hx1y h.symm) (fun h => hxy1 h))
        (hno x (y + 1) (fun h => hx1y1 h.symm) (fun h => hxy2 (hf6_12 x y h)))
        (hno (x + 1) y (fun h => hyx2 (hf6_10 x y h.symm)) (fun h => hxy (hf6_9 x y h)))
        (hno (x + 1) (y + 1) (fun h => hx1y (hf6_13 y x h).symm) (fun h => hxy1 (hf6_13 x y h)))
      rcases hrule with hc1 | hc2
      · rcases hnc x hc1 with h | h | h | h
        · exact hx1 h
        · exact hx3 h
        · exact hx2 h
        · exact hx4 h
      · rcases hnc y hc2 with h | h | h | h
        · exact hy1 h
        · exact hy3 h
        · exact hy2 h
        · exact hy4 h
    -- Direct `fin_cases u <;> fin_cases w` (36 cases, 0 search, instant!):
    fin_cases u <;> fin_cases w
    all_goals first
      | exact hkill_iso 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_match 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_match 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_match 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Helper: `konig_Theta` + 4 rules yield a 3-edge critical matching on `Θ(1,3,3)`. -/
lemma Theta_has_crit_matching (G_p : PhysPlane D V) (hP4 : 4 ≤ G_p.toPlaneTri.totalP)
    (v : Fin 6 → V)
    (hpos : ∀ i : Fin 6, 6 < G_p.deg (v i))
    (hinj : Function.Injective v)
    (hadj : ∀ e : Fin 7, G_p.toPlaneTri.adj (v (edgeOfTheta e).1) (v (edgeOfTheta e).2))
    (hno : ∀ i j : Fin 6, i ≠ j →
      (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = i ∧ (edgeOfTheta e).2 = j ∨ (edgeOfTheta e).1 = j ∧ (edgeOfTheta e).2 = i)) →
      ¬ G_p.toPlaneTri.adj (v i) (v j)) :
    ∃ ms : List D, IsCritMatching G_p.toPlaneTri ms ∧ ms.length = 3 := by
  let cr : Fin 7 → Bool := fun e => decide (G_p.isCriticalEdge (v (edgeOfTheta e).1) (v (edgeOfTheta e).2))
  let mask : Fin 128 := ⟨∑ e : Fin 7, if cr e then 2 ^ e.val else 0, by
    have hle : ∑ e : Fin 7, (if cr e then 2 ^ e.val else 0) ≤ ∑ e : Fin 7, 2 ^ e.val :=
      Finset.sum_le_sum fun e _ => by split_ifs <;> simp
    have hsum : ∑ e : Fin 7, 2 ^ e.val = 127 := by decide
    omega⟩
  have hbit : ∀ e : Fin 7, ((mask.val >>> e.val) &&& 1 == 1) = cr e := by
    intro e
    have hsum_eq : mask.val =
        (if cr 0 then 1 else 0) + (if cr 1 then 2 else 0) + (if cr 2 then 4 else 0) +
        (if cr 3 then 8 else 0) + (if cr 4 then 16 else 0) + (if cr 5 then 32 else 0) +
        (if cr 6 then 64 else 0) := by
      change ∑ k : Fin 7, (if cr k then 2 ^ k.val else 0) = _
      rw [Fin.sum_univ_seven]; norm_num
    rw [hsum_eq, bit7_eq]; fin_cases e <;> rfl
  have hbuild : ∀ (a b c : Fin 7), cr a = true → cr b = true → cr c = true →
      (edgeOfTheta a).1 ≠ (edgeOfTheta b).1 → (edgeOfTheta a).1 ≠ (edgeOfTheta b).2 →
      (edgeOfTheta a).2 ≠ (edgeOfTheta b).1 → (edgeOfTheta a).2 ≠ (edgeOfTheta b).2 →
      (edgeOfTheta a).1 ≠ (edgeOfTheta c).1 → (edgeOfTheta a).1 ≠ (edgeOfTheta c).2 →
      (edgeOfTheta a).2 ≠ (edgeOfTheta c).1 → (edgeOfTheta a).2 ≠ (edgeOfTheta c).2 →
      (edgeOfTheta b).1 ≠ (edgeOfTheta c).1 → (edgeOfTheta b).1 ≠ (edgeOfTheta c).2 →
      (edgeOfTheta b).2 ≠ (edgeOfTheta c).1 → (edgeOfTheta b).2 ≠ (edgeOfTheta c).2 →
      ∃ ms : List D, IsCritMatching G_p.toPlaneTri ms ∧ ms.length = 3 := by
    intro a b c ha hb hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    obtain ⟨d1, h1v, h1h, h1c⟩ := crit_dart G_p (of_decide_eq_true ha)
    obtain ⟨d2, h2v, h2h, h2c⟩ := crit_dart G_p (of_decide_eq_true hb)
    obtain ⟨d3, h3v, h3h, h3c⟩ := crit_dart G_p (of_decide_eq_true hc)
    refine ⟨[d1, d2, d3], ⟨?_, ?_⟩, rfl⟩
    · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> assumption
    · refine List.Pairwise.cons (fun d hd => ?_) (List.Pairwise.cons (fun d hd => ?_) (List.pairwise_singleton _ _))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · rw [h1v, h1h, h2v, h2h]; exact ⟨hinj.ne h1, hinj.ne h2, hinj.ne h3, hinj.ne h4⟩
        · rw [h1v, h1h, h3v, h3h]; exact ⟨hinj.ne h5, hinj.ne h6, hinj.ne h7, hinj.ne h8⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rw [hd, h2v, h2h, h3v, h3h]
        exact ⟨hinj.ne h9, hinj.ne h10, hinj.ne h11, hinj.ne h12⟩
  rcases konig_Theta mask with hm0 | hm1 | hm2 | ⟨u, w, hcov⟩
  · simp only [hbit, Bool.and_eq_true] at hm0
    exact hbuild 0 2 4 hm0.1.1 hm0.1.2 hm0.2
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · simp only [hbit, Bool.and_eq_true] at hm1
    exact hbuild 1 3 5 hm1.1.1 hm1.1.2 hm1.2
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · simp only [hbit, Bool.and_eq_true] at hm2
    exact hbuild 1 4 6 hm2.1.1 hm2.1.2 hm2.2
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exfalso
    have hnc : ∀ e : Fin 7, ¬ G_p.isCriticalEdge (v (edgeOfTheta e).1) (v (edgeOfTheta e).2) ∨
        (edgeOfTheta e).1 = u ∨ (edgeOfTheta e).2 = u ∨ (edgeOfTheta e).1 = w ∨ (edgeOfTheta e).2 = w := fun e => by
      by_cases h : G_p.isCriticalEdge (v (edgeOfTheta e).1) (v (edgeOfTheta e).2)
      · right; exact hcov e (by dsimp only; rw [hbit]; exact decide_eq_true h)
      · left; exact h
    have hnc_edge : ∀ e : Fin 7, (edgeOfTheta e).1 ≠ u → (edgeOfTheta e).2 ≠ u →
        (edgeOfTheta e).1 ≠ w → (edgeOfTheta e).2 ≠ w → ¬ G_p.isCriticalEdge (v (edgeOfTheta e).1) (v (edgeOfTheta e).2) :=
      fun e h1 h2 h3 h4 => by rcases hnc e with hn | h | h | h | h; exact hn; exact absurd h h1; exact absurd h h2; exact absurd h h3; exact absurd h h4
    -- On `Θ(1,3,3)`, every 2-element set `{u, w}` leaves a 4-vertex induced subgraph containing
    -- either `C_4`, `K_{1,3}`, `P_3 + K_1`, or `2 K_2`!
    -- Helper: `rule_square` on the two 4-cycles `{0,1,2,3}` and `{0,3,4,5}`:
    have hkill_sq : ∀ (a b c d : Fin 6) (e0 e1 e2 e3 : Fin 7),
        a ≠ u → b ≠ u → c ≠ u → d ≠ u → a ≠ w → b ≠ w → c ≠ w → d ≠ w →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        edgeOfTheta e0 = (a, b) → edgeOfTheta e1 = (b, c) → edgeOfTheta e2 = (c, d) → edgeOfTheta e3 = (d, a) →
        False := by
      intro a b c d e0 e1 e2 e3 ha hb hc hd ha' hb' hc' hd' hab hac had hbc hbd hcd he0 he1 he2 he3
      have h0 := hnc_edge e0 (by rw [he0]; exact ha) (by rw [he0]; exact hb) (by rw [he0]; exact ha') (by rw [he0]; exact hb')
      have h1 := hnc_edge e1 (by rw [he1]; exact hb) (by rw [he1]; exact hc) (by rw [he1]; exact hb') (by rw [he1]; exact hc')
      have h2 := hnc_edge e2 (by rw [he2]; exact hc) (by rw [he2]; exact hd) (by rw [he2]; exact hc') (by rw [he2]; exact hd')
      have h3 := hnc_edge e3 (by rw [he3]; exact hd) (by rw [he3]; exact ha) (by rw [he3]; exact hd') (by rw [he3]; exact ha')
      rw [he0] at h0; rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
      have hsq := G_p.rule_square hP4 (hpos a) (hpos b) (hpos c) (hpos d)
        (hinj.ne hab) (hinj.ne hac) (hinj.ne had) (hinj.ne hbc) (hinj.ne hbd) (hinj.ne hcd)
        (by have := hadj e0; rw [he0] at this; exact this)
        (by have := hadj e1; rw [he1] at this; exact this)
        (by have := hadj e2; rw [he2] at this; exact this)
        (by have := hadj e3; rw [he3] at this; exact this)
      have hcard0 : (Finset.univ.filter (fun i : Fin 4 => match i.val with
          | 0 => G_p.isCriticalEdge (v a) (v b) | 1 => G_p.isCriticalEdge (v b) (v c)
          | 2 => G_p.isCriticalEdge (v c) (v d) | _ => G_p.isCriticalEdge (v d) (v a))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]
      have hsq' : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => match i.val with
          | 0 => G_p.isCriticalEdge (v a) (v b) | 1 => G_p.isCriticalEdge (v b) (v c)
          | 2 => G_p.isCriticalEdge (v c) (v d) | _ => G_p.isCriticalEdge (v d) (v a))).card := hsq
      omega
    have hkill_iso : ∀ (a b c d : Fin 6) (e0 e1 : Fin 7),
        a ≠ u → b ≠ u → c ≠ u → d ≠ u → a ≠ w → b ≠ w → c ≠ w → d ≠ w →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        edgeOfTheta e0 = (a, b) → edgeOfTheta e1 = (b, c) →
        (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = a ∧ (edgeOfTheta e).2 = c ∨ (edgeOfTheta e).1 = c ∧ (edgeOfTheta e).2 = a)) →
        (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = a ∧ (edgeOfTheta e).2 = d ∨ (edgeOfTheta e).1 = d ∧ (edgeOfTheta e).2 = a)) →
        (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = b ∧ (edgeOfTheta e).2 = d ∨ (edgeOfTheta e).1 = d ∧ (edgeOfTheta e).2 = b)) →
        (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = c ∧ (edgeOfTheta e).2 = d ∨ (edgeOfTheta e).1 = d ∧ (edgeOfTheta e).2 = c)) →
        False := by
      intro a b c d e0 e1 ha hb hc hd ha' hb' hc' hd' hab hac had hbc hbd hcd he0 he1 hna1 hna2 hna3 hna4
      have h0 := hnc_edge e0 (by rw [he0]; exact ha) (by rw [he0]; exact hb) (by rw [he0]; exact ha') (by rw [he0]; exact hb')
      have h1 := hnc_edge e1 (by rw [he1]; exact hb) (by rw [he1]; exact hc) (by rw [he1]; exact hb') (by rw [he1]; exact hc')
      rw [he0] at h0; rw [he1] at h1
      rcases G_p.rule_isolated hP4 (hpos a) (hpos b) (hpos c) (hpos d)
        (hinj.ne hab) (hinj.ne hac) (hinj.ne had) (hinj.ne hbc) (hinj.ne hbd) (hinj.ne hcd)
        (by have := hadj e0; rw [he0] at this; exact this)
        (by have := hadj e1; rw [he1] at this; exact this)
        (hno a c hac hna1) (hno a d had hna2) (hno b d hbd hna3) (hno c d hcd hna4) with hc1 | hc2
      · exact h0 hc1
      · exact h1 hc2
    have hkill_match : ∀ (a b c d : Fin 6) (e0 e1 : Fin 7),
        a ≠ u → b ≠ u → c ≠ u → d ≠ u → a ≠ w → b ≠ w → c ≠ w → d ≠ w →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        edgeOfTheta e0 = (a, b) → edgeOfTheta e1 = (c, d) →
        (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = a ∧ (edgeOfTheta e).2 = c ∨ (edgeOfTheta e).1 = c ∧ (edgeOfTheta e).2 = a)) →
        (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = a ∧ (edgeOfTheta e).2 = d ∨ (edgeOfTheta e).1 = d ∧ (edgeOfTheta e).2 = a)) →
        (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = b ∧ (edgeOfTheta e).2 = c ∨ (edgeOfTheta e).1 = c ∧ (edgeOfTheta e).2 = b)) →
        (∀ e : Fin 7, ¬ ((edgeOfTheta e).1 = b ∧ (edgeOfTheta e).2 = d ∨ (edgeOfTheta e).1 = d ∧ (edgeOfTheta e).2 = b)) →
        False := by
      intro a b c d e0 e1 ha hb hc hd ha' hb' hc' hd' hab hac had hbc hbd hcd he0 he1 hna1 hna2 hna3 hna4
      have h0 := hnc_edge e0 (by rw [he0]; exact ha) (by rw [he0]; exact hb) (by rw [he0]; exact ha') (by rw [he0]; exact hb')
      have h1 := hnc_edge e1 (by rw [he1]; exact hc) (by rw [he1]; exact hd) (by rw [he1]; exact hc') (by rw [he1]; exact hd')
      rw [he0] at h0; rw [he1] at h1
      rcases G_p.rule_matching hP4 (hpos a) (hpos b) (hpos c) (hpos d)
        (hinj.ne hab) (hinj.ne hac) (hinj.ne had) (hinj.ne hbc) (hinj.ne hbd) (hinj.ne hcd)
        (by have := hadj e0; rw [he0] at this; exact this)
        (by have := hadj e1; rw [he1] at this; exact this)
        (hno a c hac hna1) (hno a d had hna2) (hno b c hbc hna3) (hno b d hbd hna4) with hc1 | hc2
      · exact h0 hc1
      · exact h1 hc2
    have hkill_star : ∀ (c x y z : Fin 6) (e0 e1 e2 : Fin 7),
        c ≠ u → x ≠ u → y ≠ u → z ≠ u → c ≠ w → x ≠ w → y ≠ w → z ≠ w →
        x ≠ y → x ≠ z → y ≠ z →
        edgeOfTheta e0 = (c, x) → edgeOfTheta e1 = (c, y) → edgeOfTheta e2 = (c, z) →
        False := by
      intro c x y z e0 e1 e2 hc hx hy hz hc' hx' hy' hz' hxy hxz hyz he0 he1 he2
      have h0 := hnc_edge e0 (by rw [he0]; exact hc) (by rw [he0]; exact hx) (by rw [he0]; exact hc') (by rw [he0]; exact hx')
      have h1 := hnc_edge e1 (by rw [he1]; exact hc) (by rw [he1]; exact hy) (by rw [he1]; exact hc') (by rw [he1]; exact hy')
      have h2 := hnc_edge e2 (by rw [he2]; exact hc) (by rw [he2]; exact hz) (by rw [he2]; exact hc') (by rw [he2]; exact hz')
      rw [he0] at h0; rw [he1] at h1; rw [he2] at h2
      let L : Finset V := {v x, v y, v z}
      have hst := G_p.rule_star hP4 (hpos c) (L := L)
        (fun p hp => by simp only [L, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> exact hpos _)
        (fun p hp => by
          simp only [L, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · have := hadj e0; rw [he0] at this; exact this
          · have := hadj e1; rw [he1] at this; exact this
          · have := hadj e2; rw [he2] at this; exact this)
        (by
          dsimp only [L]
          rw [Finset.sum_insert (by simp [hinj.ne hxy, hinj.ne hxz]), Finset.sum_pair (hinj.ne hyz)]
          have := hpos c; have := hpos x; have := hpos y; have := hpos z
          unfold PlaneTri.defc; omega)
      have hemp : L.filter (fun p => G_p.isCriticalEdge (v c) p) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hpL, hcp⟩
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hpL
        rcases hpL with rfl | rfl | rfl <;> [exact h0 hcp; exact h1 hcp; exact h2 hcp]
      rw [hemp, Finset.card_empty] at hst; omega
    have hkill_star2 : ∀ (c x y z : Fin 6) (e0 e1 e2 : Fin 7),
        c ≠ u → x ≠ u → y ≠ u → c ≠ w → x ≠ w → y ≠ w →
        x ≠ y → x ≠ z → y ≠ z →
        (edgeOfTheta e0 = (c, x) ∨ edgeOfTheta e0 = (x, c)) →
        (edgeOfTheta e1 = (c, y) ∨ edgeOfTheta e1 = (y, c)) →
        (edgeOfTheta e2 = (c, z) ∨ edgeOfTheta e2 = (z, c)) →
        False := by
      intro c x y z e0 e1 e2 hc hx hy hc' hx' hy' hxy hxz hyz he0 he1 he2
      have h0 : ¬ G_p.isCriticalEdge (v c) (v x) := by
        rcases he0 with he0 | he0
        · have := hnc_edge e0 (by rw [he0]; exact hc) (by rw [he0]; exact hx) (by rw [he0]; exact hc') (by rw [he0]; exact hx')
          rwa [he0] at this
        · have := hnc_edge e0 (by rw [he0]; exact hx) (by rw [he0]; exact hc) (by rw [he0]; exact hx') (by rw [he0]; exact hc')
          rw [he0] at this; exact fun h => this (G_p.isCriticalEdge_symm h)
      have h1 : ¬ G_p.isCriticalEdge (v c) (v y) := by
        rcases he1 with he1 | he1
        · have := hnc_edge e1 (by rw [he1]; exact hc) (by rw [he1]; exact hy) (by rw [he1]; exact hc') (by rw [he1]; exact hy')
          rwa [he1] at this
        · have := hnc_edge e1 (by rw [he1]; exact hy) (by rw [he1]; exact hc) (by rw [he1]; exact hy') (by rw [he1]; exact hc')
          rw [he1] at this; exact fun h => this (G_p.isCriticalEdge_symm h)
      have ha0 : G_p.toPlaneTri.adj (v c) (v x) := by
        rcases he0 with he0 | he0 <;> (have := hadj e0; rw [he0] at this)
        · exact this
        · exact G_p.toPlaneTri.adj_symm this
      have ha1 : G_p.toPlaneTri.adj (v c) (v y) := by
        rcases he1 with he1 | he1 <;> (have := hadj e1; rw [he1] at this)
        · exact this
        · exact G_p.toPlaneTri.adj_symm this
      have ha2 : G_p.toPlaneTri.adj (v c) (v z) := by
        rcases he2 with he2 | he2 <;> (have := hadj e2; rw [he2] at this)
        · exact this
        · exact G_p.toPlaneTri.adj_symm this
      let L : Finset V := {v x, v y, v z}
      have hst := G_p.rule_star hP4 (hpos c) (L := L)
        (fun p hp => by simp only [L, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> exact hpos _)
        (fun p hp => by simp only [L, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
        (by
          dsimp only [L]
          rw [Finset.sum_insert (by simp [hinj.ne hxy, hinj.ne hxz]), Finset.sum_pair (hinj.ne hyz)]
          have := hpos c; have := hpos x; have := hpos y; have := hpos z
          unfold PlaneTri.defc; omega)
      have hsub1 : L.filter (fun p => G_p.isCriticalEdge (v c) p) ⊆ {v z} := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpL, hcp⟩
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hpL ⊢
        rcases hpL with rfl | rfl | rfl
        · exact absurd hcp h0
        · exact absurd hcp h1
        · rfl
      have hle1 : (L.filter (fun p => G_p.isCriticalEdge (v c) p)).card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
      have hst' : 2 ≤ (L.filter (fun p => G_p.isCriticalEdge (v c) p)).card := hst
      omega
    -- Direct `fin_cases u <;> fin_cases w` (36 cases, 0 search, instant!):
    fin_cases u <;> fin_cases w
    all_goals first
      | exact hkill_sq 0 1 2 3 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_sq 0 3 4 5 6 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_star2 3 2 4 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_star2 3 0 4 2 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_star2 3 0 2 4 6 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_star2 0 1 5 3 0 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_star2 0 3 5 1 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_star2 0 1 3 5 0 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_match 1 2 4 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 1 2 3 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 3 4 5 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 0 1 2 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact hkill_iso 4 5 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Part 3: Elimination of `totalP = 5` -/

/-- No `deg 8` vertex when `totalP = 5` (`|G_+| = 4`, `|E| ≥ 4`, triangle-free ⇒ `C_4`, all 4 edges critical). -/
lemma no_P5_deg8 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri)
    (hP5 : G_p.toPlaneTri.totalP = 5)
    {c : V} (hc : G_p.deg c = 8) : False := by
  have hP4 : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hbounds := G_p.cor_bounds.2.2.2 hP4
  have hc_pos : c ∈ G_p.posVerts := G_p.mem_posVerts_iff.mpr (by omega)
  have hrest_deg7 : ∀ v ∈ G_p.posVerts.erase c, G_p.deg v = 7 := fun v hv => by
    have hgt := G_p.mem_posVerts_iff.mp (Finset.mem_of_mem_erase hv)
    have hle := hbounds.2.1 c v (Finset.ne_of_mem_erase hv).symm (by unfold PlaneTri.defc; omega)
    unfold PlaneTri.defc at hle; omega
  have hcard4 : G_p.posVerts.card = 4 := by
    have hs := G_p.sum_defc_posVerts_eq_totalP
    rw [hP5, ← Finset.add_sum_erase _ _ hc_pos] at hs
    rw [Finset.sum_congr rfl (fun v hv => show G_p.toPlaneTri.defc v = 1 by unfold PlaneTri.defc; rw [hrest_deg7 v hv]; norm_num)] at hs
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    have := Finset.card_erase_of_mem hc_pos; unfold PlaneTri.defc at hs; omega
  have hE_ge4 : 4 ≤ (inducedEdges G_p.toPlaneTri G_p.posVerts).card := by
    have hb := inducedEdges_lower G_p G_p.posVerts
    rw [G_p.sum_defc_posVerts_eq_totalP, hP5] at hb; omega
  have her3 : (G_p.posVerts.erase c).card = 3 := by rw [Finset.card_erase_of_mem hc_pos, hcard4]
  obtain ⟨v1, v2, v3, hv12, hv13, hv23, her_eq⟩ := Finset.card_eq_three.mp her3
  have hPeq : G_p.posVerts = {c, v1, v2, v3} := by rw [← Finset.insert_erase hc_pos, her_eq]
  have hd1 : G_p.deg v1 = 7 := hrest_deg7 v1 (her_eq ▸ by simp)
  have hd2 : G_p.deg v2 = 7 := hrest_deg7 v2 (her_eq ▸ by simp)
  have hd3 : G_p.deg v3 = 7 := hrest_deg7 v3 (her_eq ▸ by simp)
  have hcv1 : c ≠ v1 := (Finset.ne_of_mem_erase (by rw [her_eq]; simp : v1 ∈ G_p.posVerts.erase c)).symm
  have hcv2 : c ≠ v2 := (Finset.ne_of_mem_erase (by rw [her_eq]; simp : v2 ∈ G_p.posVerts.erase c)).symm
  have hcv3 : c ≠ v3 := (Finset.ne_of_mem_erase (by rw [her_eq]; simp : v3 ∈ G_p.posVerts.erase c)).symm
  -- Triangle-free on 4 vertices with `≥ 4` edges ⇒ `G_+ = C_4`!
  have hno_tri : ∀ u v w : V, 6 < G_p.deg u → 6 < G_p.deg v → 6 < G_p.deg w →
      G_p.toPlaneTri.adj u v → G_p.toPlaneTri.adj v w → ¬ G_p.toPlaneTri.adj w u :=
    fun u v w hu hv hw => hbounds.2.2 u v w (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega) (by unfold PlaneTri.defc; omega)
  have hC4_kill' : ∀ (a b d : V),
      G_p.deg a = 7 → G_p.deg b = 7 → G_p.deg d = 7 →
      c ≠ a → c ≠ b → c ≠ d → a ≠ b → a ≠ d → b ≠ d →
      G_p.toPlaneTri.adj c a → G_p.toPlaneTri.adj a b →
      G_p.toPlaneTri.adj b d → G_p.toPlaneTri.adj d c → False := by
    intro a b d ha hb hd hca hcb hcd hab had hbd ha_adj ab_adj bd_adj dc_adj
    have hst := G_p.rule_star hP4 (by omega : 6 < G_p.deg c) (L := {a, d})
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega)
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact ha_adj; exact G_p.toPlaneTri.adj_symm dc_adj)
      (by rw [Finset.sum_pair had]; unfold PlaneTri.defc; omega)
    have hcr_cd : G_p.isCriticalEdge c d := by
      by_contra hnc
      have : (({a, d} : Finset V).filter (fun x => G_p.isCriticalEdge c x)).card ≤ 1 := by
        have hsub : ({a, d} : Finset V).filter (fun x => G_p.isCriticalEdge c x) ⊆ {a} := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hx', hcx⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl; rfl; exact absurd hcx hnc
        exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
    have hst_a := G_p.rule_star hP4 (by omega : 6 < G_p.deg a) (L := {c, b})
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega)
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact G_p.toPlaneTri.adj_symm ha_adj; exact ab_adj)
      (by rw [Finset.sum_pair hcb]; unfold PlaneTri.defc; omega)
    have hcr_ab : G_p.isCriticalEdge a b := by
      by_contra hnc
      have : (({c, b} : Finset V).filter (fun x => G_p.isCriticalEdge a x)).card ≤ 1 := by
        have hsub : ({c, b} : Finset V).filter (fun x => G_p.isCriticalEdge a x) ⊆ {c} := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hx', hax⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl; rfl; exact absurd hax hnc
        exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
    exact c4_matching_no_shared_deg5 G G_p hG hP5 (by omega) (by omega) (by omega) (by omega)
      hcd hcb hca hbd.symm had.symm hab.symm
      (G_p.toPlaneTri.adj_symm dc_adj) (G_p.toPlaneTri.adj_symm bd_adj)
      (G_p.toPlaneTri.adj_symm ab_adj) (G_p.toPlaneTri.adj_symm ha_adj)
      hcr_cd (G_p.isCriticalEdge_symm hcr_ab)
  -- Extract a 4-cycle from the 4 vertices `{c, v1, v2, v3}` with `≥ 4` edges!
  -- By decidable boolean check on the 6 unordered pairs of `{c, v1, v2, v3}`:
  let e01 := G_p.toPlaneTri.adj c v1
  let e02 := G_p.toPlaneTri.adj c v2
  let e03 := G_p.toPlaneTri.adj c v3
  let e12 := G_p.toPlaneTri.adj v1 v2
  let e13 := G_p.toPlaneTri.adj v1 v3
  let e23 := G_p.toPlaneTri.adj v2 v3
  have hno_c12 : e01 → e02 → ¬ e12 := fun h1 h2 h3 => hno_tri c v1 v2 (by omega) (by omega) (by omega) h1 h3 (G_p.toPlaneTri.adj_symm h2)
  have hno_c13 : e01 → e03 → ¬ e13 := fun h1 h2 h3 => hno_tri c v1 v3 (by omega) (by omega) (by omega) h1 h3 (G_p.toPlaneTri.adj_symm h2)
  have hno_c23 : e02 → e03 → ¬ e23 := fun h1 h2 h3 => hno_tri c v2 v3 (by omega) (by omega) (by omega) h1 h3 (G_p.toPlaneTri.adj_symm h2)
  have hno_123 : e12 → e13 → ¬ e23 := fun h1 h2 h3 => hno_tri v1 v2 v3 (by omega) (by omega) (by omega) h1 h3 (G_p.toPlaneTri.adj_symm h2)
  have hE_count : 4 ≤ (if e01 then 1 else 0) + (if e02 then 1 else 0) + (if e03 then 1 else 0) +
      (if e12 then 1 else 0) + (if e13 then 1 else 0) + (if e23 then 1 else 0) := by
    have hE_sub : inducedEdges G_p.toPlaneTri G_p.posVerts ⊆
        (if e01 then {s(c, v1)} else ∅) ∪ (if e02 then {s(c, v2)} else ∅) ∪
        (if e03 then {s(c, v3)} else ∅) ∪ (if e12 then {s(v1, v2)} else ∅) ∪
        (if e13 then {s(v1, v3)} else ∅) ∪ (if e23 then {s(v2, v3)} else ∅) := fun e he => by
      rcases (mem_inducedEdges_iff G_p.toPlaneTri G_p.posVerts).mp he with ⟨u, hu, w, hw, hne, hadj, rfl⟩
      rw [hPeq] at hu hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      simp only [Finset.mem_union]
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      all_goals first
        | (left; left; left; left; left; rw [if_pos hadj]; simp)
        | (left; left; left; left; left; rw [if_pos (G_p.toPlaneTri.adj_symm hadj)]; simp [Sym2.eq_swap])
        | (left; left; left; left; right; rw [if_pos hadj]; simp)
        | (left; left; left; left; right; rw [if_pos (G_p.toPlaneTri.adj_symm hadj)]; simp [Sym2.eq_swap])
        | (left; left; left; right; rw [if_pos hadj]; simp)
        | (left; left; left; right; rw [if_pos (G_p.toPlaneTri.adj_symm hadj)]; simp [Sym2.eq_swap])
        | (left; left; right; rw [if_pos hadj]; simp)
        | (left; left; right; rw [if_pos (G_p.toPlaneTri.adj_symm hadj)]; simp [Sym2.eq_swap])
        | (left; right; rw [if_pos hadj]; simp)
        | (left; right; rw [if_pos (G_p.toPlaneTri.adj_symm hadj)]; simp [Sym2.eq_swap])
        | (right; rw [if_pos hadj]; simp)
        | (right; rw [if_pos (G_p.toPlaneTri.adj_symm hadj)]; simp [Sym2.eq_swap])
    have hc_le := Finset.card_le_card hE_sub
    have hu_le : ∀ s t : Finset (Sym2 V), (s ∪ t).card ≤ s.card + t.card := Finset.card_union_le
    have h1 := hu_le ((if e01 then {s(c, v1)} else ∅) ∪ (if e02 then {s(c, v2)} else ∅) ∪ (if e03 then {s(c, v3)} else ∅) ∪ (if e12 then {s(v1, v2)} else ∅) ∪ (if e13 then {s(v1, v3)} else ∅)) (if e23 then {s(v2, v3)} else ∅)
    have h2 := hu_le ((if e01 then {s(c, v1)} else ∅) ∪ (if e02 then {s(c, v2)} else ∅) ∪ (if e03 then {s(c, v3)} else ∅) ∪ (if e12 then {s(v1, v2)} else ∅)) (if e13 then {s(v1, v3)} else ∅)
    have h3 := hu_le ((if e01 then {s(c, v1)} else ∅) ∪ (if e02 then {s(c, v2)} else ∅) ∪ (if e03 then {s(c, v3)} else ∅)) (if e12 then {s(v1, v2)} else ∅)
    have h4 := hu_le ((if e01 then {s(c, v1)} else ∅) ∪ (if e02 then {s(c, v2)} else ∅)) (if e03 then {s(c, v3)} else ∅)
    have h5 := hu_le (if e01 then {s(c, v1)} else ∅) (if e02 then {s(c, v2)} else ∅)
    have hite : ∀ (p : Prop) (e : Sym2 V), (if p then ({e} : Finset (Sym2 V)) else ∅).card = if p then 1 else 0 := fun p e => by split_ifs <;> simp
    simp only [hite] at h1 h2 h3 h4 h5; omega
  by_cases b01 : e01 <;> by_cases b02 : e02 <;> by_cases b03 : e03 <;>
    by_cases b12 : e12 <;> by_cases b13 : e13 <;> by_cases b23 : e23
  all_goals try (simp only [b01, b02, b03, b12, b13, b23, ↓reduceIte] at hE_count; omega)
  all_goals try exact hno_c12 b01 b02 b12
  all_goals try exact hno_c13 b01 b03 b13
  all_goals try exact hno_c23 b02 b03 b23
  all_goals try exact hno_123 b12 b13 b23
  · exact hC4_kill' v1 v3 v2 hd1 hd3 hd2 hcv1 hcv3 hcv2 hv13 hv12 hv23.symm b01 b13 (G_p.toPlaneTri.adj_symm b23) (G_p.toPlaneTri.adj_symm b02)
  · exact hC4_kill' v1 v2 v3 hd1 hd2 hd3 hcv1 hcv2 hcv3 hv12 hv13 hv23 b01 b12 b23 (G_p.toPlaneTri.adj_symm b03)
  · exact hC4_kill' v2 v1 v3 hd2 hd1 hd3 hcv2 hcv1 hcv3 hv12.symm hv23 hv13 b02 (G_p.toPlaneTri.adj_symm b12) b13 (G_p.toPlaneTri.adj_symm b03)

end ExcessLarge56

end Conjectures.ArxivProblems.TriangularMinusOneAux
