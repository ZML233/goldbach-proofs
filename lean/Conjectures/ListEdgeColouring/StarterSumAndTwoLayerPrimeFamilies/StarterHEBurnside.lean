import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterEquivTransport
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.DiagonalCyclicAction

open Finset
open scoped Classical BigOperators

namespace StarterTwoLayer

open StarterResearch StarterEquivTransport

theorem matching_equiv_diagonal (p : ℕ) [NeZero p] (a : ZMod p) (M : Finset (E2 p)) :
    (edgeEquiv p).finsetCongr ((finLift p (diagFin p a)).finsetCongr M) =
      matchImage (diagonal a) ((edgeEquiv p).finsetCongr M) := by
  change (M.map (finLift p (diagFin p a)).toEmbedding).map (edgeEquiv p).toEmbedding =
    (M.map (edgeEquiv p).toEmbedding).map (edgeTranslate (diagonal a)).toEmbedding
  rw [map_map,map_map]
  congr 1
  ext e : 1
  exact edgeEquiv_finLift_diag p a e

theorem family_equiv_diagonal (p : ℕ) [NeZero p] (a : ZMod p) (F : Finset (Finset (E2 p))) :
    (edgeEquiv p).finsetCongr.finsetCongr ((finLift p (diagFin p a)).finsetCongr.finsetCongr F) =
      familyImage (diagonal a) ((edgeEquiv p).finsetCongr.finsetCongr F) := by
  change (F.map (finLift p (diagFin p a)).finsetCongr.toEmbedding).map (edgeEquiv p).finsetCongr.toEmbedding =
    (F.map (edgeEquiv p).finsetCongr.toEmbedding).map (matchImage (diagonal a)).toEmbedding
  rw [map_map,map_map]
  congr 1
  ext M : 1
  exact matching_equiv_diagonal p a M

noncomputable def HE2Facts (p : ℕ) [Fact p.Prime] (D : Finset (Fin p)) :
    Finset (Finset (Finset (Edge p))) :=
  LecCross.Facts (Subtype.val : Edge p→Sym2 (Vert p)) (HE2 p D) (2*p-1-D.card)

noncomputable def HE2weight (p : ℕ) [NeZero p] (F : Finset (Finset (Edge p))) : ℤ :=
  LecCross.factorizationSign (Subtype.val : Edge p→Sym2 (Vert p)) (finToLayers p).toEmbedding F

theorem HE2_transport_signed (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (D : Finset (Fin p)) (hD : D.card ≤ p-1) (a : ZMod p)
    (F : Finset (Finset (Edge p))) (hF : F∈HE2Facts p D) :
    familyImage (diagonal a) F∈HE2Facts p D ∧
      HE2weight p (familyImage (diagonal a) F) = HE2weight p F := by
  let ee := edgeEquiv p
  let ve := finToLayers p
  let h : Edge p→Sym2 (Vert p) := Subtype.val
  let S := deletedGraph p D
  let k := 2*p-1-D.card
  have hc (e : E2 p) : h (ee e) = ((feEnds p) e).map ve := rfl
  obtain ⟨G,rfl⟩ := ee.finsetCongr.finsetCongr.surjective F
  have hfacts (T : Finset (Finset (E2 p))) :
      ee.finsetCongr.finsetCongr T∈HE2Facts p D ↔ T∈LecCross.Facts (feEnds p) S k :=
    facts_iff ve ee (feEnds p) h hc S T
  have hfs (T : Finset (Finset (E2 p))) :
      HE2weight p (ee.finsetCongr.finsetCongr T) =
        LecCross.factorizationSign (feEnds p) (feOrd p) T :=
    FS_map ve ee (feEnds p) h hc (feOrd p) T
  have hG := (hfacts G).mp hF
  obtain ⟨hMove,hSign⟩ := diagonal_fin_signed p ho a D hD hG
  change familyImage (diagonal a) ((edgeEquiv p).finsetCongr.finsetCongr G)∈HE2Facts p D ∧
    HE2weight p (familyImage (diagonal a) ((edgeEquiv p).finsetCongr.finsetCongr G)) =
      HE2weight p ((edgeEquiv p).finsetCongr.finsetCongr G)
  rw [←family_equiv_diagonal]
  refine ⟨(hfacts _).mpr hMove,?_⟩
  rw [hfs,hfs]
  exact hSign

/-- The frozen finite-edge HE Pfaffian reduces to the genuine singly
generated diagonal fixed-point trace on the two-layer factorization set. -/
theorem frozen_HE_trace (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (D : Finset (Fin p)) (hD : D.card ≤ p-1) :
    (LecCross.PF (feEnds p) (feOrd p) (deletedGraph p D) (2*p-1-D.card) : ZMod p) =
      ∑ F∈HE2Facts p D, if familyImage (1,1) F=F then (HE2weight p F:ZMod p) else 0 := by
  rw [←HE2_PF p D,LecCross.PF,Int.cast_sum]
  apply diagonal_cyclic_burnside (HE2Facts p D)
  · intro a F hF
    exact (HE2_transport_signed p ho D hD a F hF).1
  · intro a F hF
    exact congrArg (fun t : ℤ=>(t:ZMod p)) (HE2_transport_signed p ho D hD a F hF).2

end StarterTwoLayer
