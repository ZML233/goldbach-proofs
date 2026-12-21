import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitReverseShifts

open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

theorem edge_translate_incident_iff {p : ℕ} (t : Shift p) (e : Edge p) (v : Vert p) :
    translate t v ∈ (edgeTranslate t e).val ↔ v ∈ e.val := by
  change translate t v ∈ e.val.map (translate t) ↔ _
  rw [Sym2.mem_map]
  exact ⟨fun ⟨u,hu,h⟩ => (translate t).injective h ▸ hu, fun h => ⟨v,h,rfl⟩⟩

theorem translate_perfect {p : ℕ} (t : Shift p) {M : Finset (Edge p)} (hM : perfect M) :
    perfect (matchImage t M) := by
  intro x
  let y := (translate t).symm x
  have hxy : translate t y = x := (translate t).apply_symm_apply x
  obtain ⟨e,⟨he,hye⟩,hUniq⟩ := hM y
  have he' : edgeTranslate t e ∈ matchImage t M := mem_map.mpr ⟨e,he,rfl⟩
  have hxe : x ∈ (edgeTranslate t e).val := hxy ▸ (edge_translate_incident_iff t e y).mpr hye
  refine ⟨edgeTranslate t e,⟨he',hxe⟩,?_⟩
  intro f ⟨hfm,hxf⟩
  obtain ⟨g,hg,rfl⟩ := mem_map.mp hfm
  exact congrArg (edgeTranslate t) (hUniq g ⟨hg,
    (edge_translate_incident_iff t g y).mp (hxy.symm ▸ hxf)⟩)

theorem fixedCols_disjoint {p : ℕ} [NeZero p] {a b : ZMod p} (hab : a ≠ b) :
    Disjoint (diagonalMatching a) (diagonalMatching b) := by
  apply disjoint_left.mpr
  intro e ha hb
  obtain ⟨x,-,hx⟩ := mem_image.mp ha
  obtain ⟨y,-,hy⟩ := mem_image.mp hb
  exact hab (cross_offset_eq (hx.trans hy.symm))

theorem fixedCol_moving_disjoint {p : ℕ} [Fact p.Prime] {d t a : ZMod p} (ht : t≠d)
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (hB : StarterResearch.isStarter p B) :
    Disjoint (diagonalMatching t) (diagTranslate a (anchorPair d A B)) := by
  apply disjoint_left.mpr
  intro e he₁ he₂
  obtain ⟨x,-,rfl⟩ := mem_image.mp he₁
  rcases (mem_shifted_anchorPair hA hB _).mp he₂ with h|⟨i,j,_,h⟩|⟨i,j,_,h⟩
  · exact ht (cross_offset_eq h)
  · exact shifted_cross_internal_ne h
  · exact shifted_cross_internal_ne h

theorem shifted_anchor_not_fixed {p : ℕ} [Fact p.Prime] {d : ZMod p}
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (hB : StarterResearch.isStarter p B) : ¬allFixed (anchorPair d A B) := by
  intro h
  have h0 : crossEdge 0 d ∈ anchorPair d A B := mem_anchorPair.mpr (Or.inl rfl)
  have h1 : crossEdge 0 d ∈ diagTranslate 1 (anchorPair d A B) := (h 1).symm ▸ h0
  rcases (mem_shifted_anchorPair hA hB _).mp h1 with h'|⟨i,j,_,h'⟩|⟨i,j,_,h'⟩
  · exact zero_ne_one (crossEdge_injective_left d h')
  · exact shifted_cross_internal_ne h'
  · exact shifted_cross_internal_ne h'

noncomputable def otherOffsets (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) (d : ZMod p) :
    Finset (ZMod p) := (univ \ Eset.image (ZMod.finEquiv p)).erase d

theorem mem_otherOffsets {p : ℕ} [Fact p.Prime] {Eset : Finset (Fin p)} {d t : ZMod p} :
    t ∈ otherOffsets p Eset d ↔ t∉Eset.image (ZMod.finEquiv p) ∧ t≠d := by
  simp [otherOffsets,and_comm]

noncomputable def rebuildFamily (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) (d : ZMod p)
    (A B : Finset (Sym2 (Fin (p-1)))) : Finset (Finset (Edge p)) :=
  (otherOffsets p Eset d).image diagonalMatching ∪ orbitFamily (anchorPair d A B)

theorem mem_rebuildFamily {p : ℕ} [Fact p.Prime] {Eset : Finset (Fin p)} {d : ZMod p}
    {A B : Finset (Sym2 (Fin (p-1)))} {N : Finset (Edge p)} :
    N ∈ rebuildFamily p Eset d A B ↔
      (∃ t : ZMod p, t∉Eset.image (ZMod.finEquiv p) ∧ t≠d ∧ N=diagonalMatching t) ∨
      ∃ a : ZMod p, N=diagTranslate a (anchorPair d A B) := by
  simp [rebuildFamily,orbitFamily,mem_otherOffsets,eq_comm,and_assoc]

theorem rebuildFamily_valid (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p))
    (d : ZMod p) (hd : d ∉ Eset.image (ZMod.finEquiv p))
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (hB : StarterResearch.isStarter p B) :
    let S := (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding
    let F := rebuildFamily p Eset d A B
    F.card = 2*p-1-Eset.card ∧ F.biUnion id = S ∧
    (∀ M∈F, perfect M ∧ M ⊆ S) ∧ (∀ M∈F, ∀ N∈F, M ≠ N → Disjoint M N) ∧
    ∀ a : ZMod p, familyImage (diagonal a) F = F := by
  classical
  dsimp only
  let S := (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding
  let N := anchorPair d A B
  let F := rebuildFamily p Eset d A B
  change F.card = _ ∧ F.biUnion id = S ∧
    (∀ M∈F, perfect M ∧ M ⊆ S) ∧ (∀ M∈F, ∀ M'∈F, M ≠ M' → Disjoint M M') ∧ _
  have hp := (Fact.out : Nat.Prime p).two_le
  have hr : Eset.card < p := by
    have ht : (Eset.image (ZMod.finEquiv p)).card < Fintype.card (ZMod p) := by
      rw [← card_univ]
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,?_⟩
      intro h
      exact hd (h.symm ▸ mem_univ d)
    rw [card_image_of_injective _ (ZMod.finEquiv p).injective,ZMod.card] at ht
    exact ht
  have hP : ∀ M ∈ F, perfect M ∧ M ⊆ S := by
    intro M hM
    rcases mem_rebuildFamily.mp hM with ⟨t,ht,_,rfl⟩|⟨a,rfl⟩
    · exact ⟨diagonalMatching_perfect t,(diagonal_survives_iff p Eset t).mpr ht⟩
    · refine ⟨translate_perfect (diagonal a) (anchorPair_perfect hA hB),?_⟩
      intro e he
      rcases (mem_shifted_anchorPair hA hB e).mp he with rfl|⟨i,j,hi,hrep⟩|⟨i,j,hi,hrep⟩
      · exact (surviving_edge_iff p Eset a d).mpr hd
      · exact internal_survives Eset false _ _ e hrep
      · exact internal_survives Eset true _ _ e hrep
  have hDisjoint : Disjoint ((otherOffsets p Eset d).image diagonalMatching) (orbitFamily N) := by
    apply disjoint_left.mpr
    intro M h₁ h₂
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h₁
    obtain ⟨a,-,ha⟩ := mem_image.mp h₂
    have he : crossEdge 0 t ∈ diagonalMatching t := mem_image.mpr ⟨0,mem_univ _,rfl⟩
    have hdj := fixedCol_moving_disjoint (a:=a) ((mem_otherOffsets.mp ht).2) hA hB
    exact disjoint_left.mp hdj he (ha.symm ▸ he)
  have hCard : F.card = 2*p-1-Eset.card := by
    unfold F rebuildFamily
    change ((otherOffsets p Eset d).image diagonalMatching ∪ orbitFamily N).card = _
    rw [card_union_of_disjoint hDisjoint, orbitFamily_card (shifted_anchor_not_fixed hA hB),
      card_image_of_injective _ diagonalMatching_injective]
    unfold otherOffsets
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ d,hd⟩),
      card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,
      card_image_of_injective _ (ZMod.finEquiv p).injective]
    omega
  refine ⟨hCard,?_,hP,?_,?_⟩
  · ext e
    constructor
    · intro h
      obtain ⟨M,hM,he⟩ := mem_biUnion.mp h
      exact (hP M hM).2 he
    · intro he
      obtain ⟨x,y,hxy,hrep⟩ := LecCross.sympair e.2
      by_cases H : x.1 = y.1
      · have hs : x.2 ≠ y.2 := fun h => hxy (Prod.ext H h)
        obtain ⟨a,⟨i,j,hh,hr⟩⟩ :
            ∃ a : ZMod p, (∃ i j : Fin (p-1),
              s(i,j) ∈ (if x.1 then B else A) ∧
              e.1 = s(shaftPoint x.1 d a i,shaftPoint x.1 d a j)) := by
          have hl : StarterResearch.isStarter p (if x.1 then B else A) := by
            cases x.1 <;> simp [hA,hB]
          obtain ⟨a,i,j,hij,heq⟩ := internal_shaft_cover x.1 d hl hs
          refine ⟨a,i,j,hij,?_⟩
          have hy : y = (x.1,y.2) := Prod.ext H.symm rfl
          rw [hrep,hy]
          exact heq
        refine mem_biUnion.mpr ⟨diagTranslate a N,mem_rebuildFamily.mpr (Or.inr ⟨a,rfl⟩),?_⟩
        apply (mem_shifted_anchorPair hA hB e).mpr
        cases h : x.1
        · rw [h] at hh hr
          exact Or.inr (Or.inl ⟨i,j,by simpa using hh,hr⟩)
        · rw [h] at hh hr
          exact Or.inr (Or.inr ⟨i,j,by simpa using hh,hr⟩)
      · obtain ⟨a,t,rfl⟩ := cross_is hrep H
        have ht := (surviving_edge_iff p Eset a t).mp he
        by_cases hh : t=d
        · subst t
          exact mem_biUnion.mpr ⟨diagTranslate a N,mem_rebuildFamily.mpr (Or.inr ⟨a,rfl⟩),
            (mem_shifted_anchorPair hA hB _).mpr (Or.inl rfl)⟩
        · exact mem_biUnion.mpr ⟨diagonalMatching t,mem_rebuildFamily.mpr (Or.inl ⟨t,ht,hh,rfl⟩),
            mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  · intro M hM M' hM' hne
    rcases mem_rebuildFamily.mp hM with ⟨t,_,ht,rfl⟩|⟨a,rfl⟩ <;>
      rcases mem_rebuildFamily.mp hM' with ⟨u,_,hu,rfl⟩|⟨b,rfl⟩
    · exact fixedCols_disjoint (fun h => hne (h ▸ rfl))
    · exact fixedCol_moving_disjoint ht hA hB
    · exact (fixedCol_moving_disjoint hu hA hB).symm
    · exact anchor_translates_disjoint hA hB (fun h => hne (h ▸ rfl))
  · intro a
    change F.map (matchImage (diagonal a)).toEmbedding = F
    apply eq_of_subset_of_card_le _ (by simp)
    intro M hM
    obtain ⟨M',hMF,rfl⟩ := mem_map.mp hM
    rcases mem_rebuildFamily.mp hMF with ⟨t,h1,h2,rfl⟩|⟨b,rfl⟩
    · change diagTranslate a (diagonalMatching t) ∈ F
      rw [diagTranslate,diagonalMatching_fixed]
      exact mem_rebuildFamily.mpr (Or.inl ⟨t,h1,h2,rfl⟩)
    · exact mem_rebuildFamily.mpr (Or.inr ⟨a+b, (diagTranslate_add a b N).symm⟩)


end StarterTwoLayer
