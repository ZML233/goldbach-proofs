import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitAssembly

open Finset
open scoped BigOperators Classical

namespace StarterTwoLayer

noncomputable def liftWing {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p)
    (A : Finset (Sym2 (Fin (p-1)))) : Finset (Edge p) :=
  univ.filter (fun f => ∃ e ∈ A, f.val = e.map (wingPoint b d))

theorem mem_liftWing {p : ℕ} [Fact p.Prime] {b : Bool} {d : ZMod p}
    {A : Finset (Sym2 (Fin (p-1)))} {f : Edge p} :
    f ∈ liftWing b d A ↔ ∃ e ∈ A, f.val = e.map (wingPoint b d) := by
  simp [liftWing]

theorem incident_liftWing {p : ℕ} [Fact p.Prime] {b : Bool} {d : ZMod p}
    {A : Finset (Sym2 (Fin (p-1)))} {f : Edge p} {x : Vert p}
    (hf : f ∈ liftWing b d A) (hx : x ∈ f.1) :
    x.1 = b ∧ x.2 ≠ center b d := by
  obtain ⟨e,-,he⟩ := mem_liftWing.mp hf
  rw [he,Sym2.mem_map] at hx
  obtain ⟨v,-,rfl⟩ := hx
  exact ⟨rfl,wingPoint_avoid _ _ _⟩

theorem liftWing_covered {p : ℕ} [Fact p.Prime] {b : Bool} {d : ZMod p}
    {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (i : Fin (p-1)) : ∃ f ∈ liftWing b d A, wingPoint b d i ∈ f.1 := by
  obtain ⟨e,he,hi⟩ := hA.2.2.1 i
  let f : Edge p := ⟨e.map (wingPoint b d), fun hd =>
    hA.1 e he ((Sym2.isDiag_map (wingPoint_injective b d)).mp hd)⟩
  exact ⟨f,mem_liftWing.mpr ⟨e,he,rfl⟩,Sym2.mem_map.mpr ⟨i,hi,rfl⟩⟩

theorem liftWing_unique {p : ℕ} [Fact p.Prime] {b : Bool} {d : ZMod p}
    {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    {f g : Edge p} (hf : f ∈ liftWing b d A) (hg : g ∈ liftWing b d A)
    {x : Vert p} (hxf : x ∈ f.1) (hxg : x ∈ g.1) : f = g := by
  obtain ⟨e,he,he'⟩ := mem_liftWing.mp hf
  obtain ⟨e',heA,hee⟩ := mem_liftWing.mp hg
  rw [he',Sym2.mem_map] at hxf
  rw [hee,Sym2.mem_map] at hxg
  obtain ⟨i,hi,hI⟩ := hxf
  obtain ⟨j,hj,hJ⟩ := hxg
  have hEq : i = j := wingPoint_injective b d (hI.trans hJ.symm)
  subst j
  have h : e = e' := by
    by_contra H
    exact hA.2.1 e he e' heA H i ⟨hi,hj⟩
  exact Subtype.ext (he'.trans (h ▸ hee).symm)

noncomputable def anchorPair {p : ℕ} [Fact p.Prime] (d : ZMod p)
    (A B : Finset (Sym2 (Fin (p-1)))) : Finset (Edge p) :=
  insert (crossEdge 0 d) (liftWing false d A ∪ liftWing true d B)

theorem mem_anchorPair {p : ℕ} [Fact p.Prime] {d : ZMod p} {A B : Finset (Sym2 (Fin (p-1)))}
    {e : Edge p} : e ∈ anchorPair d A B ↔
      e = crossEdge 0 d ∨ e ∈ liftWing false d A ∨ e ∈ liftWing true d B := by
  simp [anchorPair]

theorem anchorPair_only_cross {p : ℕ} [Fact p.Prime] {d : ZMod p}
    {A B : Finset (Sym2 (Fin (p-1)))} {x t : ZMod p}
    (h : crossEdge x t ∈ anchorPair d A B) : x=0 ∧ t=d := by
  rcases mem_anchorPair.mp h with h|h|h
  · have ht := cross_offset_eq h
    subst t
    exact ⟨crossEdge_injective_left d h,rfl⟩
  · exact (Bool.false_ne_true (incident_liftWing h (Sym2.mem_mk_right _ _)).1.symm).elim
  · exact (Bool.false_ne_true (incident_liftWing h (Sym2.mem_mk_left _ _)).1).elim

theorem anchorPair_perfect {p : ℕ} [Fact p.Prime] {d : ZMod p}
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (hB : StarterResearch.isStarter p B) : perfect (anchorPair d A B) := by
  intro x
  by_cases hz : x.2 = center x.1 d
  · have hX : x = (x.1,center x.1 d) := Prod.ext rfl hz
    refine ⟨crossEdge 0 d,⟨mem_anchorPair.mpr (Or.inl rfl),
      hX.symm ▸ anchor_incident x.1 d⟩,?_⟩
    intro e he
    rcases mem_anchorPair.mp he.1 with h|h|h
    · exact h
    · have hA' := incident_liftWing h he.2
      exact (hA'.2 (by simpa only [hA'.1] using hz)).elim
    · have hB' := incident_liftWing h he.2
      exact (hB'.2 (by simpa only [hB'.1] using hz)).elim
  · obtain ⟨i,hi⟩ := wingPoint_onto x.1 d x rfl hz
    have hNo (e : Edge p) (he : e = crossEdge 0 d) (hx : x ∈ e.1) : False := by
      rw [he] at hx
      change x ∈ s((false,0),(true,0+d)) at hx
      rw [zero_add,Sym2.mem_iff] at hx
      rcases hx with h|h
      · exact hz (by rw [h]; rfl)
      · exact hz (by rw [h]; rfl)
    cases hb : x.1
    · rw [hb] at hi
      obtain ⟨f,hf,hx⟩ := liftWing_covered hA i
      have hxf : x ∈ f.1 := hi ▸ hx
      refine ⟨f,⟨mem_anchorPair.mpr (Or.inr (Or.inl hf)), hxf⟩,?_⟩
      intro e ⟨he,he'⟩
      rcases mem_anchorPair.mp he with hc|hl|hr
      · exact (hNo e hc he').elim
      · exact liftWing_unique hA hl hf he' hxf
      · exact (Bool.false_ne_true (hb.symm.trans (incident_liftWing hr he').1)).elim
    · rw [hb] at hi
      obtain ⟨f,hf,hx⟩ := liftWing_covered hB i
      have hxf : x ∈ f.1 := hi ▸ hx
      refine ⟨f,⟨mem_anchorPair.mpr (Or.inr (Or.inr hf)), hxf⟩,?_⟩
      intro e ⟨he,he'⟩
      rcases mem_anchorPair.mp he with hc|hl|hr
      · exact (hNo e hc he').elim
      · exact (Bool.false_ne_true (hb.symm.trans (incident_liftWing hl he').1).symm).elim
      · exact liftWing_unique hB hr hf he' hxf

theorem anchorPair_extract_inverse {p : ℕ} [Fact p.Prime] {d : ZMod p} {M : Finset (Edge p)}
    (hM : perfect M) (ha : crossEdge 0 d ∈ M)
    (hL : StarterResearch.isStarter p (wing false d M))
    (hR : StarterResearch.isStarter p (wing true d M)) :
    anchorPair d (wing false d M) (wing true d M) = M := by
  let N := anchorPair d (wing false d M) (wing true d M)
  have hN : perfect N := anchorPair_perfect hL hR
  have ho : N ⊆ M := by
    intro e he
    rcases mem_anchorPair.mp he with rfl|h|h
    · exact ha
    all_goals
      obtain ⟨f,hf,hf'⟩ := mem_liftWing.mp h
      obtain ⟨g,hg,hg'⟩ := mem_wing.mp hf
      exact (Subtype.ext (hg'.trans hf'.symm) : g = e) ▸ hg
  apply Subset.antisymm ho
  intro e he
  have h : ∃ x : Vert p, x ∈ e.1 := by
    induction e.val using Sym2.inductionOn with
    | _ a b => exact ⟨a,Sym2.mem_mk_left _ _⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨f,⟨hf,hxf⟩,-⟩ := hN x
  exact (perfect_edge_unique hM (ho hf) he hxf hx) ▸ hf

end StarterTwoLayer
