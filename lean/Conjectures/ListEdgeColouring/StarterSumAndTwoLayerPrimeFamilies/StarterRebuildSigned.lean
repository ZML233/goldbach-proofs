import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitTraceFactor
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterHEBurnside
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterFixedCrossSign

open Finset StarterResearch
open scoped BigOperators Classical

namespace StarterTwoLayer

abbrev residueFactor (p r : ℕ) : ℤ := (-1 : ℤ)^(((p-1)/2)*(p-1-r))

theorem rebuild_weights_of_moving (p : ℕ) [Fact p.Prime] (hp : Odd p) (Eset : Finset (Fin p))
    (d : ZMod p) (hd : d ∉ Eset.image (ZMod.finEquiv p))
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) (hB : isStarter p B)
    (hMoving : HE2weight p (orbitFamily (anchorPair d A B)) = starterSign p A * starterSign p B) :
    HE2weight p (rebuildFamily p Eset d A B) =
      residueFactor p Eset.card * starterSign p A * starterSign p B := by
  classical
  let M := anchorPair d A B
  let K := (otherOffsets p Eset d).image diagonalMatching
  have hDisjoint : Disjoint K (orbitFamily M) := by
    apply disjoint_left.mpr
    intro F h₁ h₂
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h₁
    obtain ⟨a,-,ha⟩ := mem_image.mp h₂
    have he : crossEdge 0 t ∈ diagonalMatching t := mem_image.mpr ⟨0,mem_univ _,rfl⟩
    have hdj := fixedCol_moving_disjoint (a:=a) ((mem_otherOffsets.mp ht).2) hA hB
    exact disjoint_left.mp hdj he (ha.symm ▸ he)
  have hCard : (otherOffsets p Eset d).card = p-1-Eset.card := by
    unfold otherOffsets
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ d,hd⟩),
      card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,
      card_image_of_injective _ (ZMod.finEquiv p).injective]
    omega
  have hProd : (∏ F ∈ K, LecCross.MS (Subtype.val : Edge p → Sym2 (Vert p))
      (finToLayers p).toEmbedding F) = residueFactor p Eset.card := by
    unfold K
    rw [prod_image (fun _ _ _ _ h => diagonalMatching_injective h)]
    simp_rw [fixed_cross_sign p hp]
    rw [prod_const,hCard,← pow_mul]
  change (∏ F ∈ K ∪ orbitFamily M, LecCross.MS (Subtype.val : Edge p → Sym2 (Vert p))
    (finToLayers p).toEmbedding F) = _
  rw [prod_union hDisjoint,hProd]
  change residueFactor p Eset.card * HE2weight p (orbitFamily M) = _
  rw [hMoving,mul_assoc]

theorem signed_diagonal_trace_of_moving (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (Eset : Finset (Fin p)) (hE : Eset.card ≤ p-1)
    (hMoving : ∀ (d : ZMod p) (A B : Finset (Sym2 (Fin (p-1)))),
      isStarter p A → isStarter p B →
      HE2weight p (orbitFamily (anchorPair d A B)) = starterSign p A * starterSign p B) :
    (∑ F ∈ univ.filter (validDiagonalFamily p Eset), HE2weight p F) =
      residueFactor p Eset.card * ((p-Eset.card : ℕ) : ℤ) *
        (∑ A ∈ starters p, starterSign p A)^2 := by
  apply diagonal_trace_factor_finset p hp Eset hE (HE2weight p) (starterSign p)
  intro D
  exact rebuild_weights_of_moving p hp Eset D.1 D.1.2 D.2.1.2 D.2.2.2
    (hMoving D.1 D.2.1 D.2.2 D.2.1.2 D.2.2.2)

end StarterTwoLayer
