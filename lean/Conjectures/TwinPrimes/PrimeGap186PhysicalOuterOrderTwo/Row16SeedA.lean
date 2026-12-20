import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row16X01
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row16X23

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat Outer186OrderTwo.G2

namespace Outer186OrderTwo.Row16
noncomputable section

def inputs : List RankAtom := Graph.T16.atoms
def blockFace : Block := Graph.T16.face
def blockRoot : Block := Graph.T16.root
def allOuts : List Use := Graph.T16.faceUses ++ Graph.T16.rootUses
def m : ℕ := rowWidth blockFace

def xFace : Piece := (blockFace, 8771271040634941246986599291677844761179246445145469885747450213056238100295294358229693625117715313550406067908439)
def xRoot : Piece := (blockRoot, 224739247201690345907833338926693950546882190622211594351429017694860117790475982286477)

def fastAtom (i : ℕ) : Stored :=
  (Outer186OrderTwo.Trim.fromFour x0.val x1.val x2.val x3.val inputs).getD i Stored.empty

theorem fastAtom_eq : fastAtom = leanAtom fam blockFace := by
  have hb : fam.Bounded := high_bounded 0 setup.he
  rw [leanAtom_eq, ← Outer186OrderTwo.Trim.atoms_eq hb]
  have hlist : Outer186OrderTwo.Trim.fromFour x0.val x1.val x2.val x3.val inputs = Outer186OrderTwo.Trim.fastList fam inputs :=
    Outer186OrderTwo.Trim.fromFour_eq
      (l₀ := 0) (r₀ := 95639) (k₀ := 12)
      (l₁ := 24576) (r₁ := 95639) (k₁ := 12)
      (l₂ := 49152) (r₂ := 95639) (k₂ := 12)
      (l₃ := 73728) (r₃ := 95639) (k₃ := 12)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by
        have h1 := Outer186OrderTwo.Trim.orders_short (f := fam) 0 0 95639 12 (by decide) (by decide) (by decide)
        have h2 : Outer186OrderTwo.Trim.prof fam 0 0 (95639 - 0) = profG2Raw r0.val 0 95639 :=
          (profG2_eq fam 0 (by decide)).symm.trans (congrArg (fun raw => profG2Raw raw 0 95639) r0.property.symm)
        exact h1.trans ((congrArg (Swift.shortPowers 0 95639 12) h2).trans x0.property.symm))
      (by
        have h1 := Outer186OrderTwo.Trim.orders_short (f := fam) 1 24576 95639 12 (by decide) (by decide) (by decide)
        have h2 : Outer186OrderTwo.Trim.prof fam 1 24576 (95639 - 24576) = profG2Raw r1.val 24576 71063 :=
          (profG2_eq fam 1 (by decide)).symm.trans (congrArg (fun raw => profG2Raw raw 24576 71063) r1.property.symm)
        exact h1.trans ((congrArg (Swift.shortPowers 24576 95639 12) h2).trans x1.property.symm))
      (by
        have h1 := Outer186OrderTwo.Trim.orders_short (f := fam) 2 49152 95639 12 (by decide) (by decide) (by decide)
        have h2 : Outer186OrderTwo.Trim.prof fam 2 49152 (95639 - 49152) = profG2Raw r2.val 49152 46487 :=
          (profG2_eq fam 2 (by decide)).symm.trans (congrArg (fun raw => profG2Raw raw 49152 46487) r2.property.symm)
        exact h1.trans ((congrArg (Swift.shortPowers 49152 95639 12) h2).trans x2.property.symm))
      (by
        have h1 := Outer186OrderTwo.Trim.orders_short (f := fam) 3 73728 95639 12 (by decide) (by decide) (by decide)
        have h2 : Outer186OrderTwo.Trim.prof fam 3 73728 (95639 - 73728) = profG2Raw r3.val 73728 21911 :=
          (profG2_eq fam 3 (by decide)).symm.trans (congrArg (fun raw => profG2Raw raw 73728 21911) r3.property.symm)
        exact h1.trans ((congrArg (Swift.shortPowers 73728 95639 12) h2).trans x3.property.symm))
  funext i
  exact congrArg (fun l : List Stored => l.getD i Stored.empty) hlist

def init := starting m inputs fastAtom

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def st : {n : ℕ // n = Graph.stamp {blockFace with outs := allOuts} 95639} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

theorem st_pos : 0 < st.val := by decide +kernel

theorem shape_eq : Graph.packedDimensions blockFace = some (st.val - 1) :=
  (Graph.stamp_double blockFace Graph.T16.rootUses 95639 st st_pos).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fitsFace : Schedule (rankMaskEnd 0) [0, 1, 2, 3] (jetTarget 39) [xFace] := by
  have he : rankMaskEnd 0 = 95639 := by decide +kernel
  rw [he]
  have hs := (Graph.stamp_double blockFace Graph.T16.rootUses 95639 st st_pos).2.1
  exact Graph.schedule_of_support hs rfl rfl rfl Graph.T16.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fitsRoot : Schedule (rankMaskEnd 0) [3] (jetTarget 40) [xRoot] := by
  have he : rankMaskEnd 0 = 95639 := by decide +kernel
  rw [he]
  have hs := (Graph.stamp_double blockFace Graph.T16.rootUses 95639 st st_pos).2.2
  exact Graph.schedule_of_support hs rfl rfl rfl Graph.T16.cover_root

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def seedPack0 : Store.freezeSet m init (List.range 24) := by
  unfold Store.freezeSet
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

end
end Outer186OrderTwo.Row16
