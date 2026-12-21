import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterFinalMod
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSignedTraceCalc

open Finset StarterResearch StarterTwoLayer
open scoped BigOperators Classical

namespace StarterFinal

theorem two_layer_complete_mod (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (hValid : ∀ F, F ∈ HE2Facts p ∅ ∧ familyImage (1,1) F = F ↔ validDiagonalFamily p ∅ F)
    (V E : Type) [Fintype E] (g : E→Sym2 V) (hl : LecCross.Loop g)
    (S : Finset E) (ord : Fin (2*p) ↪ V) (hr : LecCross.Reg g S (2*p-1))
    (ho : univ.map ord = LecCross.Act g S) :
    (LecCross.PF g ord S (2*p-1) : ZMod (p^2)) = -(p : ZMod (p^2)) := by
  apply two_layer_complete_mod_of_trace p hp _ V E g hl S ord hr ho
  rw [Finset.sum_filter,full_signed_trace p hp hValid]
  rfl

theorem deleted_mod (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (Eset : Finset (Fin p)) (hE : 1≤Eset.card) (hE' : Eset.card≤p-1)
    (hValid : ∀ F, F ∈ HE2Facts p Eset ∧ familyImage (1,1) F = F ↔ validDiagonalFamily p Eset F) :
    (LecCross.PF (Subtype.val : E2 p → Sym2 (V2 p)) (Function.Embedding.refl (V2 p))
      (deletedGraph p Eset) (2*p-1-Eset.card) : ZMod p) =
        ((-1 : ℤ)^(((p-1)/2)*Eset.card+1) * (Eset.card : ℤ) : ZMod p) := by
  apply deleted_mod_of_trace p hp Eset hE hE'
  rw [Finset.sum_filter,he_signed_trace p hp Eset hE' hValid]
  simp only [residueFactor,signedStarterCount,show p-1-Eset.card=p-Eset.card-1 by omega]


end StarterFinal
