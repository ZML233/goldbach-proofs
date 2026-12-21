import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterFullGlue
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSingleTrace
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterCoefficientValue
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.CompleteTwoLayerSigned
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterHEBurnside

open scoped Classical BigOperators
open Finset StarterResearch

namespace StarterFinal

theorem one_layer_complete_mod (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (V E : Type) [Fintype E] (g : E→Sym2 V) (hl : LecCross.Loop g)
    (S : Finset E) (ord : Fin (p+1) ↪ V) (hr : LecCross.Reg g S p) (ho : univ.map ord = LecCross.Act g S) :
    (LecCross.PF g ord S p : ZMod p) = -(legendreSym p (-2) : ZMod p) := by
  let g' : StarterSingle.Edge p→Sym2 (StarterSingle.Vertex p) := Subtype.val
  have hAct : univ.map (StarterSingle.singleOrder p) = LecCross.Act g' univ := by
    rw [StarterSingle.singleOrder_map,StarterSingle.complete_active]
  have hEq := StarterComplete.complete_pfaff_transfer g g' S univ ord
    (StarterSingle.singleOrder p) p hl (fun e => e.prop) ho hAct
    (by simpa only [Nat.add_sub_cancel] using hr)
    (by simpa only [Nat.add_sub_cancel] using StarterSingle.complete_regular p)
  rw [hEq]
  exact one_layer_residue p hp (signedStarterCount p) _ (StarterSignedCoeff.signed_starter_value p hp)
    (by simpa only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using StarterSingle.single_mod_eq_trace hp)

theorem transfer_full_by_card
    {V E W D : Type} [Fintype E] [Fintype D] {n N : ℕ} (hn : n=N)
    (g : E→Sym2 V) (h : D→Sym2 W) (S : Finset E) (T : Finset D)
    (o : Fin n ↪ V) (u : Fin N ↪ W) (k : ℕ)
    (hg : LecCross.Loop g) (hh : LecCross.Loop h)
    (ho : univ.map o = LecCross.Act g S) (hu : univ.map u = LecCross.Act h T)
    (hr : LecCross.Reg g S (n-1)) (hr' : LecCross.Reg h T (N-1)) :
    LecCross.PF g o S k = LecCross.PF h u T k := by
  subst N
  exact StarterComplete.complete_pfaff_transfer g h S T o u k hg hh ho hu hr hr'

theorem full_two_burnside_card (p : ℕ) [Fact p.Prime] (hp : Odd p) (n : ℕ)
    (hn : n=2*p) (ord : Fin n ↪ StarterTwoLayer.Vert p) (ho : univ.map ord = univ) :
    (LecCross.PF (StarterTwoLayer.edgeEnds p) ord univ (2*p-1) : ZMod (p^2)) +
      (((p-1)^2 : ℕ) : ZMod (p^2)) *
        (∑ F ∈ StarterTwoLayer.fullFacts p, if StarterTwoLayer.familyImage (1,1) F = F then
          (LecCross.factorizationSign (StarterTwoLayer.edgeEnds p) ord F : ZMod (p^2)) else 0) = 0 := by
  subst n
  exact StarterTwoLayer.full_signed_burnside p hp ord ho

theorem two_layer_complete_mod_of_trace (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (hTrace : (∑ F ∈ (StarterTwoLayer.fullFacts p).filter
      (fun F => StarterTwoLayer.familyImage (1,1) F = F), StarterTwoLayer.HE2weight p F) =
        (p : ℤ)*(signedStarterCount p)^2)
    (V E : Type) [Fintype E] (g : E→Sym2 V) (hl : LecCross.Loop g)
    (S : Finset E) (ord : Fin (2*p) ↪ V) (hr : LecCross.Reg g S (2*p-1))
    (ho : univ.map ord = LecCross.Act g S) :
    (LecCross.PF g ord S (2*p-1) : ZMod (p^2)) = -(p : ZMod (p^2)) := by
  let g' := StarterTwoLayer.edgeEnds p
  let o' := (finToLayers p).toEmbedding
  have hAct : univ.map o' = univ := by
    ext x
    obtain ⟨v,hv⟩ := (finToLayers p).surjective x
    exact iff_of_true (mem_map.mpr ⟨v,mem_univ _,hv⟩) (mem_univ _)
  have hAct' : univ.map o' = LecCross.Act g' univ := hAct.trans (StarterTwoLayer.full_act p).symm
  have hEq := transfer_full_by_card (show 2*p=p+p by omega) g g' S univ ord o' (2*p-1)
    hl (fun e => e.prop) ho hAct' hr
      (by simpa only [show p+p=2*p by omega] using StarterTwoLayer.full_reg p)
  have hBurn := full_two_burnside_card p hp (p+p) (by omega) o' hAct
  have hBook :
      (∑ F ∈ StarterTwoLayer.fullFacts p, if StarterTwoLayer.familyImage (1,1) F=F then
        (LecCross.factorizationSign g' o' F : ZMod (p^2)) else 0) =
      (p : ZMod (p^2))*(signedStarterCount p : ZMod (p^2))^2 := by
    rw [← Finset.sum_filter]
    change (∑ F ∈ (StarterTwoLayer.fullFacts p).filter
        (fun F => StarterTwoLayer.familyImage (1,1) F=F),
          (StarterTwoLayer.HE2weight p F : ZMod (p^2))) = _
    rw [← Int.cast_sum,hTrace]
    push_cast
    rfl
  rw [hBook,Nat.cast_pow,Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one] at hBurn
  rw [hEq]
  exact two_layer_residue p hp (signedStarterCount p) _
    (StarterSignedCoeff.signed_starter_value p hp) hBurn

theorem deleted_mod_of_trace (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (Eset : Finset (Fin p)) (hE : 1≤Eset.card) (hE' : Eset.card≤p-1)
    (hTrace : (∑ F ∈ (StarterTwoLayer.HE2Facts p Eset).filter
      (fun F => StarterTwoLayer.familyImage (1,1) F = F), StarterTwoLayer.HE2weight p F) =
      (-1 : ℤ)^(((p-1)/2)*(p-Eset.card-1)) * (p-Eset.card : ℕ) * (signedStarterCount p)^2) :
    (LecCross.PF (Subtype.val : E2 p → Sym2 (V2 p)) (Function.Embedding.refl (V2 p))
      (deletedGraph p Eset) (2*p-1-Eset.card) : ZMod p) =
        ((-1 : ℤ)^(((p-1)/2)*Eset.card+1) * (Eset.card : ℤ) : ZMod p) := by
  apply deleted_layer_residue p Eset.card hp hE hE' (signedStarterCount p) _
    (StarterSignedCoeff.signed_starter_value p hp)
  rw [StarterTwoLayer.frozen_HE_trace p hp Eset hE',← Finset.sum_filter,← Int.cast_sum]
  have hh := congrArg (fun z : ℤ => (z : ZMod p)) hTrace
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_neg,Int.cast_one] using hh


end StarterFinal
