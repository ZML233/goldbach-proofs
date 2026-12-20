import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row7Pow
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT00

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat Outer186OrderTwo.G2

namespace Outer186OrderTwo.Row7
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 95639⟩, ⟨1, 0, 20225, 75414⟩, ⟨0, 2, 0, 95639⟩, ⟨1, 2, 20225, 75414⟩, ⟨0, 4, 0, 95639⟩, ⟨1, 4, 20225, 75414⟩, ⟨0, 6, 0, 95639⟩, ⟨1, 6, 20225, 75414⟩, ⟨0, 8, 0, 95639⟩, ⟨1, 8, 20225, 75414⟩, ⟨0, 10, 0, 95639⟩, ⟨1, 10, 20225, 75414⟩, ⟨0, 12, 0, 95639⟩, ⟨1, 12, 20225, 75414⟩, ⟨0, 11, 0, 95639⟩, ⟨0, 9, 0, 95639⟩, ⟨0, 3, 0, 95639⟩, ⟨0, 7, 0, 95639⟩, ⟨0, 5, 0, 95639⟩, ⟨1, 3, 20225, 75414⟩, ⟨1, 5, 20225, 75414⟩, ⟨1, 7, 20225, 75414⟩, ⟨1, 9, 20225, 75414⟩, ⟨1, 11, 20225, 75414⟩]

def params : ℕ := 323900663756183
def code : List Chunk := Graph.instantiate Graph.T00.template Graph.T00.constants params
def blockFace : Block := ⟨inputs, code, Graph.T00.faceUses⟩
def blockRoot : Block := ⟨inputs, code, Graph.T00.rootUses⟩
def allOuts : List Use := Graph.T00.faceUses ++ Graph.T00.rootUses
def m : ℕ := rowWidth blockFace

def xFace : Piece := (blockFace, 84818642085569146926050132668566000691445987778244892979965522932252152719341367939816804797209610179849239027710449450)
def xRoot : Piece := (blockRoot, 1188611531164826800369934774433091172284805071654830302546779433508147974051953477748108471)

def fastAtom (i : ℕ) : Stored :=
  (Outer186OrderTwo.Trim.fromTwo x0.val x1.val inputs).getD i Stored.empty

theorem fastAtom_eq : fastAtom = leanAtom fam blockFace := by
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  rw [leanAtom_eq, ← Outer186OrderTwo.Trim.atoms_eq hb]
  have hlist : Outer186OrderTwo.Trim.fromTwo x0.val x1.val inputs = Outer186OrderTwo.Trim.fastList fam inputs :=
    Outer186OrderTwo.Trim.fromTwo_eq (l₀ := 0) (r₀ := 95639) (k₀ := 12) (l₁ := 20225) (r₁ := 95639) (k₁ := 12)
      (by decide +kernel) (by decide +kernel)
      (by exact (Outer186OrderTwo.Trim.orders_short (f := fam) 0 0 95639 12 (by decide) (by decide) (by decide)).trans ((congrArg (Swift.shortPowers 0 95639 12) (profG2_eq fam 0 (first := 0) (len := 95639) (by decide)).symm).trans x0.property.symm))
      (by exact (Outer186OrderTwo.Trim.orders_short (f := fam) 1 20225 95639 12 (by decide) (by decide) (by decide)).trans ((congrArg (Swift.shortPowers 20225 95639 12) (profG2_eq fam 1 (first := 20225) (len := 75414) (by decide)).symm).trans x1.property.symm))
      (by decide +kernel)
  funext i
  exact congrArg (fun l : List Stored => l.getD i Stored.empty) hlist

def init := starting m inputs fastAtom

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def seedPack : Store.freezeSet m init (List.range inputs.length) := by
  unfold Store.freezeSet
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def st : {n : ℕ // n = Graph.stamp {blockFace with outs := allOuts} 95639} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def bankCache : {x : ℕ × ℕ // x =
    (Store.valueBundle m (Store.listOf (pageBank m (Store.via seedPack) blockFace.code) (allOuts.take 106)),
     Store.valueBundle m (Store.listOf (pageBank m (Store.via seedPack) blockFace.code) (allOuts.drop 106)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

def cache : Cache m (evaluateBank m (Store.via seedPack) blockFace.gates) allOuts :=
  Cache.ordinary blockFace (Cache.fromPair 106 bankCache)

theorem bank_eq : evaluateBank m (Store.via seedPack) blockFace.gates = directBank m (leanAtom fam blockFace) blockFace := by
  have heq : Store.via seedPack = init := funext fun i => Store.via_eq seedPack i
  rw [heq]
  unfold init directBank
  rw [fastAtom_eq]
  rfl

theorem st_pos : 0 < st.val := by decide +kernel

theorem shape_eq : Graph.packedDimensions blockFace = some (st.val - 1) :=
  (Graph.stamp_double blockFace Graph.T00.rootUses 95639 st st_pos).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fitsFace : Schedule (endRadial 0 7) [0, 1] (jetTarget 39) [xFace] := by
  have he : endRadial 0 7 = 95639 := by decide +kernel
  rw [he]
  have hs := (Graph.stamp_double blockFace Graph.T00.rootUses 95639 st st_pos).2.1
  exact Graph.schedule_of_support (b := blockFace) (t := Graph.T00.face) hs rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants params Graph.T00.parameters)
    rfl Graph.T00.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fitsRoot : Schedule (endRadial 0 7) [1] (jetTarget 40) [xRoot] := by
  have he : endRadial 0 7 = 95639 := by decide +kernel
  rw [he]
  have hs := (Graph.stamp_double blockFace Graph.T00.rootUses 95639 st st_pos).2.2
  exact Graph.schedule_of_support (b := blockRoot) (t := Graph.T00.root) hs rfl
    (Graph.instantiate_support Graph.T00.template Graph.T00.constants params Graph.T00.parameters)
    rfl Graph.T00.cover_root

end
end Outer186OrderTwo.Row7
