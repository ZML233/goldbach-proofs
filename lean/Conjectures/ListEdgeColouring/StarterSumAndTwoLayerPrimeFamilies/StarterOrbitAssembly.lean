import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitShape

open Finset
open scoped BigOperators Classical

namespace StarterTwoLayer

theorem deleted_factorization_has_anchored_starters (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (Eset : Finset (Fin p)) (hr : Eset.card ≤ p-1) (F : Finset (Finset (Edge p)))
    (hc : F.card = 2*p-1-Eset.card)
    (hF : ∀ a : ZMod p, familyImage (diagonal a) F = F)
    (hAll : ∀ M ∈ F, perfect M ∧
      M ⊆ (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding)
    (hUnion : F.biUnion id =
      (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding)
    (hDisj : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y) :
    ∃ d : ZMod p, ∃ N ∈ F,
      d ∉ Eset.image (ZMod.finEquiv p) ∧
      crossEdge 0 d ∈ N ∧ (∀ x t : ZMod p, crossEdge x t ∈ N → x=0 ∧ t=d) ∧
      (∀ t : ZMod p, diagonalMatching t ∈ F ↔ t ∉ Eset.image (ZMod.finEquiv p) ∧ t ≠ d) ∧
      (∀ K, K ∈ F ↔ (∃ t : ZMod p, t ∉ Eset.image (ZMod.finEquiv p) ∧ t ≠ d ∧
        K = diagonalMatching t) ∨ ∃ a : ZMod p, K = diagTranslate a N) ∧
      StarterResearch.isStarter p (wing false d N) ∧ StarterResearch.isStarter p (wing true d N) := by
  classical
  let S := (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding
  let D := Eset.image (ZMod.finEquiv p)
  let A := (univ : Finset (ZMod p)) \ D
  let B := A.filter (fun t => diagonalMatching t ∈ F)
  have hB (t : ZMod p) : t ∈ B ↔ t ∉ D ∧ diagonalMatching t ∈ F := by simp [B,A]
  have hA (t : ZMod p) : t ∈ A ↔ t ∉ D := by simp [A]
  obtain ⟨M,hMF,hM,hFixCard,hShape⟩ := actual_moving_orbit p ho Eset hr F hc hF hAll
  have hFixEq : F.filter allFixed = B.image diagonalMatching := by
    ext K
    constructor
    · intro hK
      obtain ⟨hKF,hKfix⟩ := mem_filter.mp hK
      obtain ⟨d,hd,-⟩ := diagonal_fixed_classification ho (hAll K hKF).1 hKfix
      have hSub := (hAll K hKF).2
      rw [hd] at hSub
      have hav := (diagonal_survives_iff p Eset d).mp hSub
      exact mem_image.mpr ⟨d,(hB d).mpr ⟨hav,hd ▸ hKF⟩,hd.symm⟩
    · intro hK
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hK
      exact mem_filter.mpr ⟨((hB t).mp ht).2, diagonalMatching_fixed t⟩
  have hBcard : B.card = p-1-Eset.card := by
    rw [hFixEq,card_image_of_injective _ diagonalMatching_injective] at hFixCard
    exact hFixCard
  have hAcard : A.card = p-Eset.card := by
    unfold A D
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,
      card_image_of_injective _ (ZMod.finEquiv p).injective]
  have hAB : B ⊆ A := filter_subset _ _
  have hGapCard : (A \ B).card = 1 := by
    rw [card_sdiff_of_subset hAB,hAcard,hBcard]
    have hp := (Fact.out : Nat.Prime p).two_le
    omega
  obtain ⟨d,hd⟩ := card_eq_one.mp hGapCard
  have hdAB : d ∈ A \ B := by rw [hd]; exact mem_singleton_self _
  have hAvail : d ∉ D := (hA d).mp ((mem_sdiff.mp hdAB).1)
  have hNotFixed : diagonalMatching d ∉ F := by
    intro hf
    exact (mem_sdiff.mp hdAB).2 ((hB d).mpr ⟨hAvail,hf⟩)
  have ht (t : ZMod p) : diagonalMatching t ∈ F ↔ t ∉ D ∧ t ≠ d := by
    constructor
    · intro h
      have hh := (diagonal_survives_iff p Eset t).mp ((hAll _ h).2)
      exact ⟨hh, fun h' => hNotFixed (h' ▸ h)⟩
    · rintro ⟨h1,h2⟩
      have htA := (hA t).mpr h1
      by_contra no
      have htB : t ∉ B := fun H => no ((hB t).mp H).2
      have hh : t ∈ A \ B := mem_sdiff.mpr ⟨htA,htB⟩
      rw [hd,mem_singleton] at hh
      exact h2 hh
  have hOrb := orbitFamily_subset hF hMF
  have hSep (a b : ZMod p) (hab : a ≠ b) : Disjoint (diagTranslate a M) (diagTranslate b M) :=
    hDisj _ (hOrb (mem_image.mpr ⟨a,mem_univ _,rfl⟩)) _
      (hOrb (mem_image.mpr ⟨b,mem_univ _,rfl⟩))
      (fun he => hab (diagTranslate_injective_shift hM he))
  have hCover : ∃ a : ZMod p, crossEdge 0 d ∈ diagTranslate a M := by
    have hex : crossEdge 0 d ∈ S := (surviving_edge_iff p Eset 0 d).mpr hAvail
    have hex' : crossEdge 0 d ∈ F.biUnion id := by
      rw [hUnion]
      exact hex
    obtain ⟨K,hKF,hKe⟩ := mem_biUnion.mp hex'
    rcases hShape K hKF with ⟨t,rfl⟩|⟨a,rfl⟩
    · obtain ⟨x,-,hx⟩ := mem_image.mp hKe
      have htd := cross_offset_eq hx
      exact (hNotFixed (htd ▸ hKF)).elim
    · exact ⟨a,hKe⟩
  have hOnly (a x t : ZMod p) (he : crossEdge x t ∈ diagTranslate a M) : t = d := by
    have hFa := hOrb (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
    have hav := (surviving_edge_iff p Eset x t).mp ((hAll _ hFa).2 he)
    by_contra hn
    have hTF := (ht t).mpr ⟨hav,hn⟩
    have heT : crossEdge x t ∈ diagonalMatching t := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    have hne : diagTranslate a M ≠ diagonalMatching t := by
      intro heq
      have hf : ¬allFixed (diagTranslate a M) :=
        not_fixed_of_mem_orbit hM (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
      exact hf (heq.symm ▸ diagonalMatching_fixed t)
    exact disjoint_left.mp (hDisj _ hFa _ hTF hne) he heT
  obtain ⟨a,ha,_,hOnlyA⟩ := anchored_cross_only M d hSep hCover hOnly
  let N := diagTranslate a M
  have hNF : N ∈ F := hOrb (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  have hShapeN (K : Finset (Edge p)) (hKF : K ∈ F) :
      (∃ t : ZMod p, K = diagonalMatching t) ∨ ∃ b : ZMod p, K = diagTranslate b N := by
    rcases hShape K hKF with ⟨t,ht⟩|⟨c,hc⟩
    · exact Or.inl ⟨t,ht⟩
    · refine Or.inr ⟨c-a, hc.trans ?_⟩
      change diagTranslate c M = diagTranslate (c-a) (diagTranslate a M)
      rw [← diagTranslate_add,sub_add_cancel]
  have hWings (b : Bool) : StarterResearch.isStarter p (wing b d N) := by
    apply anchored_wing_isStarter b d (hAll _ hNF).1 ha hOnlyA
    intro e he
    obtain ⟨x,y,hxy⟩ := he
    exact internal_covered_by_moving_orbit hUnion hShapeN b e ⟨x,y,hxy⟩
      (internal_survives Eset b x y e hxy)
  refine ⟨d,N,hNF,hAvail,ha,hOnlyA,ht,?_,hWings false,hWings true⟩
  intro K
  constructor
  · intro h
    rcases hShapeN K h with ⟨t,rfl⟩|⟨b,hb⟩
    · exact Or.inl ⟨t,(ht t).mp h |>.1,(ht t).mp h |>.2,rfl⟩
    · exact Or.inr ⟨b,hb⟩
  · rintro (⟨t,h1,h2,rfl⟩|⟨b,rfl⟩)
    · exact (ht t).mpr ⟨h1,h2⟩
    · exact orbitFamily_subset hF hNF (mem_image.mpr ⟨b,mem_univ _,rfl⟩)


end StarterTwoLayer
