import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R41PrepCore
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Coefficients
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SquareBits
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.RhoShort
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Foundations
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row0Pair

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330
Physical186 proofs and data by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
c4660c14445e965d4c92c365c41b98148fcaaa55
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
5317bfccf4075c14ed128254de25344daefed9b4
1863941bce5870af51bad59cdd9cef7590358eb3
Outer certificate layout adapted from jinyouzhi. The four inner
tables use the following verified contributions by jinyouzhi.
67b164ca6823006b855d81be24f36d746509e7ca
8543934dcd29bf3bc344999ac2fd287e0ab8fafb
78e0175be335c84ca292d02367d9df5561bd3ae9
905bc3171de7cfa416e31e300a91433b11ac05dd
Total trial integrals by shioko-chan
7b52f5db5ed31523fbbb10f0cce6085ff5329c59
-/


/- Continue the cached gate calculations for outer row 41. -/
namespace Outer186.R41
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def mask12 : ℕ := 0x96f8295e6b7e3deffcff800000000001
def view12 := Cursor.run 7782 inputs loc12.val (Cursor.chunkAt tape 12)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache12 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 12) 128 0x48000a001214a4a454800000000000 (Cursor.keep mask12 view12)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc13 := Cursor.node loc12 mask12 (Cursor.expandLink cache12) (by decide +kernel)

def mask13 : ℕ := 0x102604c00828600000000001
def view13 := Cursor.run 7782 inputs loc13.val (Cursor.chunkAt tape 13)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache13 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 13) 128 0x200400000200000000000 (Cursor.keep mask13 view13)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc14 := Cursor.node loc13 mask13 (Cursor.expandLink cache13) (by decide +kernel)

def mask14 : ℕ := 0x80080431001008620041308000000001
def view14 := Cursor.run 7782 inputs loc14.val (Cursor.chunkAt tape 14)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache14 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 14) 128 0x100000000000 (Cursor.keep mask14 view14)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc15 := Cursor.node loc14 mask14 (Cursor.expandLink cache14) (by decide +kernel)

def mask15 : ℕ := 0x2084d82136156000000000015755755
def view15 := Cursor.run 7782 inputs loc15.val (Cursor.chunkAt tape 15)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache15 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 15) 128 0x80002002000000000000100100 (Cursor.keep mask15 view15)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc16 := Cursor.node loc15 mask15 (Cursor.expandLink cache15) (by decide +kernel)

def mask16 : ℕ := 0x40a95000000081cea73abb8a77f8be01
def view16 := Cursor.run 7782 inputs loc16.val (Cursor.chunkAt tape 16)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache16 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 16) 128 0x420108088012a80a00 (Cursor.keep mask16 view16)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc17 := Cursor.node loc16 mask16 (Cursor.expandLink cache16) (by decide +kernel)

def mask17 : ℕ := 0x10000a40ad50000a40ad50
def view17 := Cursor.run 7782 inputs loc17.val (Cursor.chunkAt tape 17)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache17 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 17) 128 0x4000000000400 (Cursor.keep mask17 view17)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc18 := Cursor.node loc17 mask17 (Cursor.expandLink cache17) (by decide +kernel)

def mask18 : ℕ := 0x20480200000000000000000014b
def view18 := Cursor.run 7782 inputs loc18.val (Cursor.chunkAt tape 18)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache18 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 18) 128 0x1 (Cursor.keep mask18 view18)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc19 := Cursor.node loc18 mask18 (Cursor.expandLink cache18) (by decide +kernel)

def mask19 : ℕ := 0x20010000000400280aa000a02a80221
def view19 := Cursor.run 7782 inputs loc19.val (Cursor.chunkAt tape 19)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache19 : {v : List Cursor.Small // v = Cursor.keep mask19 view19} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc20 := Cursor.node loc19 mask19 cache19 (by decide +kernel)

def mask20 : ℕ := 0x2020200100000005555
def view20 := Cursor.run 7782 inputs loc20.val (Cursor.chunkAt tape 20)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache20 : {v : List Cursor.Small // v = Cursor.keep mask20 view20} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc21 := Cursor.node loc20 mask20 cache20 (by decide +kernel)

def mask21 : ℕ := 0x10000000808080200020203ab8af0001
def view21 := Cursor.run 7782 inputs loc21.val (Cursor.chunkAt tape 21)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache21 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 21) 128 0x808050000 (Cursor.keep mask21 view21)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc22 := Cursor.node loc21 mask21 (Cursor.expandLink cache21) (by decide +kernel)

def mask22 : ℕ := 0xf000810920010024538053c000001
def view22 := Cursor.run 7782 inputs loc22.val (Cursor.chunkAt tape 22)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache22 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 22) 128 0x80014000000 (Cursor.keep mask22 view22)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc23 := Cursor.node loc22 mask22 (Cursor.expandLink cache22) (by decide +kernel)

def mask23 : ℕ := 0x400029054000290540928012123
def view23 := Cursor.run 7782 inputs loc23.val (Cursor.chunkAt tape 23)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache23 : {v : List Cursor.Small // v = Cursor.keep mask23 view23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc24 := Cursor.node loc23 mask23 cache23 (by decide +kernel)

def mask24 : ℕ := 0x80a92848920001
def view24 := Cursor.run 7782 inputs loc24.val (Cursor.chunkAt tape 24)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache24 : {v : List Cursor.Small // v = Cursor.keep mask24 view24} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc25 := Cursor.node loc24 mask24 cache24 (by decide +kernel)

def mask25 : ℕ := 0x81011010110000060000000001
def view25 := Cursor.run 7782 inputs loc25.val (Cursor.chunkAt tape 25)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache25 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 25) 128 0x20000000000 (Cursor.keep mask25 view25)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc26 := Cursor.node loc25 mask25 (Cursor.expandLink cache25) (by decide +kernel)

def mask26 : ℕ := 0x84110822000400000000010000000292
def view26 := Cursor.run 7782 inputs loc26.val (Cursor.chunkAt tape 26)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache26 : {v : List Cursor.Small // v = Cursor.keep mask26 view26} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc27 := Cursor.node loc26 mask26 cache26 (by decide +kernel)

def mask27 : ℕ := 0x821010800000000000022b
def view27 := Cursor.run 7782 inputs loc27.val (Cursor.chunkAt tape 27)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache27 : {v : List Cursor.Small // v = Cursor.keep mask27 view27} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc28 := Cursor.node loc27 mask27 cache27 (by decide +kernel)

def mask28 : ℕ := 0x88000000000004000000080000020a9
def view28 := Cursor.run 7782 inputs loc28.val (Cursor.chunkAt tape 28)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache28 : {v : List Cursor.Small // v = Cursor.keep mask28 view28} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc29 := Cursor.node loc28 mask28 cache28 (by decide +kernel)

def mask29 : ℕ := 0x20000040000000180400080000000005
def view29 := Cursor.run 7782 inputs loc29.val (Cursor.chunkAt tape 29)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache29 : {v : List Cursor.Small // v = Cursor.keep mask29 view29} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc30 := Cursor.node loc29 mask29 cache29 (by decide +kernel)

def mask30 : ℕ := 0x21002000000000012a55401
def view30 := Cursor.run 7782 inputs loc30.val (Cursor.chunkAt tape 30)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache30 : {v : List Cursor.Small // v = Cursor.keep mask30 view30} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc31 := Cursor.node loc30 mask30 cache30 (by decide +kernel)

def mask31 : ℕ := 0x2000000800000010000004010001
def view31 := Cursor.run 7782 inputs loc31.val (Cursor.chunkAt tape 31)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache31 : {v : List Cursor.Small // v = Cursor.keep mask31 view31} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc32 := Cursor.node loc31 mask31 cache31 (by decide +kernel)

end
end Outer186.R41

namespace Outer186.R56
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def qq : {v : Eval // v = Low.reciprocal 20225 44781} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def decayData : {v : ℕ // v = Steps.decayed (tiltSize 20225) 26951350641689382855711078148839291359816925646286352650073250296598 bank20225.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def tiltedVal : {v : Eval // v = Low.unit (append lanes (tiltSize 20225) decayData.val (DickmanNat.rep lanes (N-tiltSize 20225)))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def tilted : {v : Eval // v = Low.tilt 20225 26951350641689382855711078148839291359816925646286352650073250296598} :=
  ⟨tiltedVal.val,by rw [tiltedVal.property,decayData.property,Steps.decayed_eq,bank20225Eq]; rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step4 : {v : Low.State // v = Low.steps qq.val 0 Low.base 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def tailE : {v : Eval // v = Low.tail qq.val 4 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def side0 : {v : Eval // v = Low.finish 20225 22390 4 tilted.val tailE.val step4.val 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def side1 : {v : Eval // v = Low.finish 20225 22390 4 tilted.val tailE.val step4.val 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def inputPair : {v : ℕ // v = Low.result 20225 side0.val side1.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def fam := DualInput.use 20225 inputPair.val

def atomData : List RankAtom :=
  [⟨0,0,0,67009⟩, ⟨1,0,20225,67009⟩, ⟨0,2,0,67009⟩, ⟨1,2,20225,67009⟩, ⟨0,4,0,67009⟩, ⟨1,4,20225,67009⟩, ⟨0,6,0,67009⟩, ⟨1,6,20225,67009⟩, ⟨0,8,0,67009⟩, ⟨1,8,20225,67009⟩, ⟨0,10,0,67009⟩, ⟨1,10,20225,67009⟩, ⟨0,12,0,67009⟩, ⟨1,12,20225,67009⟩, ⟨0,11,0,67009⟩, ⟨0,9,0,67009⟩, ⟨0,3,0,67009⟩, ⟨0,7,0,67009⟩, ⟨0,5,0,67009⟩, ⟨1,3,20225,67009⟩, ⟨1,5,20225,67009⟩, ⟨1,7,20225,67009⟩, ⟨1,9,20225,67009⟩, ⟨1,11,20225,67009⟩]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg0 : {v : ℕ // v = Swift.between 0 67009 (fam.raw 0)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_0 : {v : ℕ // v = Selected.scan (Selected.lay 0 67009 arg0.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_23 : {v : ℕ // v = Selected.scan (Selected.lay 0 67009 arg0.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_46 : {v : ℕ // v = Selected.scan (Selected.lay 0 67009 arg0.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_69 : {v : ℕ // v = Selected.scan (Selected.lay 0 67009 arg0.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_92 : {v : ℕ // v = Selected.scan (Selected.lay 0 67009 arg0.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_115 : {v : ℕ // v = Selected.scan (Selected.lay 0 67009 arg0.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p0 : {v : Row // v = Selected.tailRow 0 67009 72
    (term0_0.val +
      (term0_23.val <<< 23) +
      (term0_46.val <<< 46) +
      (term0_69.val <<< 69) +
      (term0_92.val <<< 92) +
      (term0_115.val <<< 115))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def profile0 : {v : Row // v = jetProfile fam 0 0 67009} :=
  ⟨p0.val, by
    rw [p0.property,term0_0.property,term0_23.property,term0_46.property,term0_69.property,term0_92.property,term0_115.property,Selected.together,arg0.property,← jetSquare_eq _ _ (by decide : 0+67009≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg1 : {v : ℕ // v = Swift.between 20225 67009 (fam.raw 1)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_0 : {v : ℕ // v = Selected.scan (Selected.lay 20225 67009 arg1.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_23 : {v : ℕ // v = Selected.scan (Selected.lay 20225 67009 arg1.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_46 : {v : ℕ // v = Selected.scan (Selected.lay 20225 67009 arg1.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_69 : {v : ℕ // v = Selected.scan (Selected.lay 20225 67009 arg1.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_92 : {v : ℕ // v = Selected.scan (Selected.lay 20225 67009 arg1.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_115 : {v : ℕ // v = Selected.scan (Selected.lay 20225 67009 arg1.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p1 : {v : Row // v = Selected.tailRow 20225 67009 72
    (term1_0.val +
      (term1_23.val <<< 23) +
      (term1_46.val <<< 46) +
      (term1_69.val <<< 69) +
      (term1_92.val <<< 92) +
      (term1_115.val <<< 115))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def profile1 : {v : Row // v = jetProfile fam 1 20225 67009} :=
  ⟨p1.val, by
    rw [p1.property,term1_0.property,term1_23.property,term1_46.property,term1_69.property,term1_92.property,term1_115.property,Selected.together,arg1.property,← jetSquare_eq _ _ (by decide : 20225+67009≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_0 : {v : List Row // v = Swift.upList 0 67009 1 profile0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_1 : {v : List Row // v = Swift.upList 0 67009 1 (power0_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_2 : {v : List Row // v = Swift.upList 0 67009 1 (power0_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_3 : {v : List Row // v = Swift.upList 0 67009 1 (power0_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_4 : {v : List Row // v = Swift.upList 0 67009 1 (power0_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_5 : {v : List Row // v = Swift.upList 0 67009 1 (power0_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_6 : {v : List Row // v = Swift.upList 0 67009 1 (power0_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_7 : {v : List Row // v = Swift.upList 0 67009 1 (power0_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_8 : {v : List Row // v = Swift.upList 0 67009 1 (power0_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_9 : {v : List Row // v = Swift.upList 0 67009 1 (power0_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_10 : {v : List Row // v = Swift.upList 0 67009 1 (power0_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_11 : {v : List Row // v = Swift.upList 0 67009 1 (power0_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows0 : {v : List Row // v = Swift.shortPowers 0 67009 12 profile0.val} :=
  ⟨(grow power0_0.val (grow power0_1.val (grow power0_2.val (grow power0_3.val (grow power0_4.val (grow power0_5.val (grow power0_6.val (grow power0_7.val (grow power0_8.val (grow power0_9.val (grow power0_10.val power0_11.val))))))))))).map (shifted lanes 0), by
    rw [power0_11.property,power0_10.property,power0_9.property,power0_8.property,power0_7.property,power0_6.property,power0_5.property,power0_4.property,power0_3.property,power0_2.property,power0_1.property,power0_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_0 : {v : List Row // v = Swift.upList 20225 67009 1 profile1.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_1 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_2 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_3 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_4 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_5 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_6 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_7 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_8 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_9 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_10 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_11 : {v : List Row // v = Swift.upList 20225 67009 1 (power1_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows1 : {v : List Row // v = Swift.shortPowers 20225 87234 12 profile1.val} :=
  ⟨(grow power1_0.val (grow power1_1.val (grow power1_2.val (grow power1_3.val (grow power1_4.val (grow power1_5.val (grow power1_6.val (grow power1_7.val (grow power1_8.val (grow power1_9.val (grow power1_10.val power1_11.val))))))))))).map (shifted lanes 20225), by
    rw [power1_11.property,power1_10.property,power1_9.property,power1_8.property,power1_7.property,power1_6.property,power1_5.property,power1_4.property,power1_3.property,power1_2.property,power1_1.property,power1_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

def storage := loadAtoms atomData rows0.val rows1.val (allJet fam atomData 2) (allJet fam atomData 3)
def source := start 7093 atomData storage

def ids0 : List ℕ := [0]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab0 : {v : List Cell // v = ids0.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids1 : List ℕ := [2]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab1 : {v : List Cell // v = ids1.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids2 : List ℕ := [16]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab2 : {v : List Cell // v = ids2.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids3 : List ℕ := [4]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab3 : {v : List Cell // v = ids3.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids4 : List ℕ := [18]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab4 : {v : List Cell // v = ids4.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids5 : List ℕ := [6]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab5 : {v : List Cell // v = ids5.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids6 : List ℕ := [17]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab6 : {v : List Cell // v = ids6.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids7 : List ℕ := [8]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab7 : {v : List Cell // v = ids7.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids8 : List ℕ := [15]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab8 : {v : List Cell // v = ids8.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids9 : List ℕ := [10]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab9 : {v : List Cell // v = ids9.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids10 : List ℕ := [14]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab10 : {v : List Cell // v = ids10.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids11 : List ℕ := [12]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab11 : {v : List Cell // v = ids11.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids12 : List ℕ := [1]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab12 : {v : List Cell // v = ids12.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids13 : List ℕ := [3]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab13 : {v : List Cell // v = ids13.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids14 : List ℕ := [19]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab14 : {v : List Cell // v = ids14.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids15 : List ℕ := [5]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab15 : {v : List Cell // v = ids15.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids16 : List ℕ := [20]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab16 : {v : List Cell // v = ids16.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids17 : List ℕ := [7]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab17 : {v : List Cell // v = ids17.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids18 : List ℕ := [21]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab18 : {v : List Cell // v = ids18.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids19 : List ℕ := [9]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab19 : {v : List Cell // v = ids19.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids20 : List ℕ := [22]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab20 : {v : List Cell // v = ids20.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids21 : List ℕ := [11]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab21 : {v : List Cell // v = ids21.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids22 : List ℕ := [23]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab22 : {v : List Cell // v = ids22.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids23 : List ℕ := [13]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab23 : {v : List Cell // v = ids23.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def inputs := buffered source [
  ⟨ids0,slab0⟩,
  ⟨ids1,slab1⟩,
  ⟨ids2,slab2⟩,
  ⟨ids3,slab3⟩,
  ⟨ids4,slab4⟩,
  ⟨ids5,slab5⟩,
  ⟨ids6,slab6⟩,
  ⟨ids7,slab7⟩,
  ⟨ids8,slab8⟩,
  ⟨ids9,slab9⟩,
  ⟨ids10,slab10⟩,
  ⟨ids11,slab11⟩,
  ⟨ids12,slab12⟩,
  ⟨ids13,slab13⟩,
  ⟨ids14,slab14⟩,
  ⟨ids15,slab15⟩,
  ⟨ids16,slab16⟩,
  ⟨ids17,slab17⟩,
  ⟨ids18,slab18⟩,
  ⟨ids19,slab19⟩,
  ⟨ids20,slab20⟩,
  ⟨ids21,slab21⟩,
  ⟨ids22,slab22⟩,
  ⟨ids23,slab23⟩]

open Graph.T52 (faceUses)

def tape := Graph.instantiate Graph.T52.template Graph.T52.constants 67009
def face : Piece := (⟨atomData,tape,faceUses⟩,413684268377355280365655628457091564185045339213669826388964098753489959391015122792850)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dims : {v : ℕ // v = Graph.stamp face.1 87234} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def shape := dims.val-1

def bank := evaluateBank 7093 inputs face.1.gates

def loc0 := Cursor.beginAt 7093 inputs tape

def mask0 : ℕ := 0x1bd4d519b3a22c67e808ac32abd001b
def view0 := Cursor.run 7093 inputs loc0.val (Cursor.chunkAt tape 0)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache0 : {v : List Cursor.Small // v = Cursor.keep mask0 view0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc1 := Cursor.node loc0 mask0 cache0 (by decide +kernel)

def mask1 : ℕ := 0x5208aaaa900000154812db5ad6940601
def view1 := Cursor.run 7093 inputs loc1.val (Cursor.chunkAt tape 1)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache1 : {v : List Cursor.Small // v = Cursor.keep mask1 view1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc2 := Cursor.node loc1 mask1 cache1 (by decide +kernel)

def mask2 : ℕ := 0x1155a8026651b16cd004000000251ef9
def view2 := Cursor.run 7093 inputs loc2.val (Cursor.chunkAt tape 2)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache2 : {v : List Cursor.Small // v = Cursor.keep mask2 view2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc3 := Cursor.node loc2 mask2 cache2 (by decide +kernel)

def mask3 : ℕ := 0x215602a9529daa00005543a8056a1f9
def view3 := Cursor.run 7093 inputs loc3.val (Cursor.chunkAt tape 3)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache3 : {v : List Cursor.Small // v = Cursor.keep mask3 view3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc4 := Cursor.node loc3 mask3 cache3 (by decide +kernel)

def mask4 : ℕ := 0xe0021202400443202009a0216082f00f
def view4 := Cursor.run 7093 inputs loc4.val (Cursor.chunkAt tape 4)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache4 : {v : List Cursor.Small // v = Cursor.keep mask4 view4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc5 := Cursor.node loc4 mask4 cache4 (by decide +kernel)

def mask5 : ℕ := 0x44a002104000422004208822239
def view5 := Cursor.run 7093 inputs loc5.val (Cursor.chunkAt tape 5)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache5 : {v : List Cursor.Small // v = Cursor.keep mask5 view5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc6 := Cursor.node loc5 mask5 cache5 (by decide +kernel)

def mask6 : ℕ := 0x2900010a00e4000080011014028080e1
def view6 := Cursor.run 7093 inputs loc6.val (Cursor.chunkAt tape 6)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache6 : {v : List Cursor.Small // v = Cursor.keep mask6 view6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc7 := Cursor.node loc6 mask6 cache6 (by decide +kernel)

def mask7 : ℕ := 0x20802020104020822080800008040009
def view7 := Cursor.run 7093 inputs loc7.val (Cursor.chunkAt tape 7)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache7 : {v : List Cursor.Small // v = Cursor.keep mask7 view7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc8 := Cursor.node loc7 mask7 cache7 (by decide +kernel)

def mask8 : ℕ := 0x1041048421208241
def view8 := Cursor.run 7093 inputs loc8.val (Cursor.chunkAt tape 8)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache8 : {v : List Cursor.Small // v = Cursor.keep mask8 view8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def terminal := Cursor.doneAt loc8 mask8 cache8 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def factorRaw : {v : ℕ // v = revResize lanes lanes 12 2303 (powerRun 26968545434279826958949994781667521025786139185867099847006078669816 17 2303 7860396628764748122608933963636404234934330385409406360465238545371339).1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def certify : PLift (84931 = firstRadial 2 4 39 ∧ 87234 = endRadial 2 4 ∧ factorRaw.val = lowFactor 2 4 39 84931 (87234-84931)) := ⟨by decide +kernel⟩

def packWeight := lowInvoice 2 4 84931 87234 factorRaw.val

def rate := Rate.ofPack 7093 (group packWeight)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7093 bank faceUses := Cursor.terminalCache (m:=7093) (load:=inputs) face.1 faceUses terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def faceTicket : PLift (rateSlice cache rate shape 0 53 face.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 251 0 5 (5613155942794) from by decide +kernel)
      (show Tick cache rate shape 251 5 5 (-16740940886933) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 251 10 5 (4664479713516) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 251 15 5 (2229557476909) from by decide +kernel)
      (show Tick cache rate shape 251 20 5 (10773554105007) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 251 25 5 (-5897167162807) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 251 30 5 (-949284574304) from by decide +kernel)
      (show Tick cache rate shape 251 35 5 (1824429053272) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 251 40 5 (-2477964868625) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 251 45 5 (1426892509060) from by decide +kernel)
      (show Tick cache rate shape 251 50 3 (-352386601642) from by decide +kernel)))))
    (by decide +kernel) (by decide +kernel)

theorem step4Eq : step4.val = Low.state qq.val 4 := by
  rw [step4.property,Low.base_eq qq.val,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 20225 22390 44781 26951350641689382855711078148839291359816925646286352650073250296598 0 := by
  rw [side0.property,tilted.property,tailE.property,step4Eq,qq.property]
  exact Low.finish_eq 20225 22390 44781 26951350641689382855711078148839291359816925646286352650073250296598 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 20225 22390 44781 26951350641689382855711078148839291359816925646286352650073250296598 1 := by
  rw [side1.property,tilted.property,tailE.property,step4Eq,qq.property]
  exact Low.finish_eq 20225 22390 44781 26951350641689382855711078148839291359816925646286352650073250296598 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 20225 22390 44781 26951350641689382855711078148839291359816925646286352650073250296598 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 2 4 :=
  (DualInput.spec (b := 2) (q := 4) (a := 20225) (c := 22390) (t := 44781) (z := 26951350641689382855711078148839291359816925646286352650073250296598)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 2 4 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 2) (q := 4) (a := 20225) (c := 22390) (t := 44781) (z := 26951350641689382855711078148839291359816925646286352650073250296598)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=67009) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=20225) (stop:=87234) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7093 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧ Pages.check face.1 87234 = true :=
  Graph.stamp_single (b := face.1) (stop:=87234) dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem sched : Schedule (endRadial 2 4) [1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T52.face)
    dimOk.2 rfl
    (Graph.instantiate_support Graph.T52.template Graph.T52.constants 67009 Graph.T52.parameters)
    rfl Graph.T52.cover_face

theorem compiled : bank = directBank 7093 (leanAtom fam face.1) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 53 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem packWeightEq : packWeight = lowFace 2 4 := by
  unfold packWeight
  apply lowInvoice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad39 (by decide))
  exact certify.down.2.2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 2 4 / Imin ≤ (425243194887:ℝ) / 10^18 := by
  refine low_inner_coarse (xs:=[face]) (limit:=425243194887) setup (by decide) sched ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  rw [← familyEq, ← packWeightEq]
  exact rateSlice.jetAt (x:=face) paid
    (by change List.take faceUses.length faceUses = faceUses; rw [List.take_length]) le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

end
end Outer186.R56
