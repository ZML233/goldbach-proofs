import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R46Prep
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R12Data
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Coefficients
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SquareBits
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


/- Continue the cached gate calculations for outer row 46. -/
namespace Outer186.R46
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

def mask32 : ℕ := 0x2000020000200c400064000100620003
def view32 := Cursor.run 7782 inputs loc32.val (Cursor.chunkAt tape 32)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache32 : {v : List Cursor.Small // v = Cursor.keep mask32 view32} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc33 := Cursor.node loc32 mask32 cache32 (by decide +kernel)

def mask33 : ℕ := 0x2080020608002a50415002aabfaaa2bb
def view33 := Cursor.run 7782 inputs loc33.val (Cursor.chunkAt tape 33)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache33 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 33) 128 0xa800008 (Cursor.keep mask33 view33)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc34 := Cursor.node loc33 mask33 (Cursor.expandLink cache33) (by decide +kernel)

def mask34 : ℕ := 0x152480004002aa9574042d5fffd11001
def view34 := Cursor.run 7782 inputs loc34.val (Cursor.chunkAt tape 34)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache34 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 34) 128 0x40555400000 (Cursor.keep mask34 view34)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc35 := Cursor.node loc34 mask34 (Cursor.expandLink cache34) (by decide +kernel)

def mask35 : ℕ := 0x1000aaaa957d0015fd5ffffff42103
def view35 := Cursor.run 7782 inputs loc35.val (Cursor.chunkAt tape 35)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache35 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 35) 128 0x54055555500000 (Cursor.keep mask35 view35)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc36 := Cursor.node loc35 mask35 (Cursor.expandLink cache35) (by decide +kernel)

def mask36 : ℕ := 0x1555ffffff55ff00800002ffabf
def view36 := Cursor.run 7782 inputs loc36.val (Cursor.chunkAt tape 36)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache36 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 36) 128 0x5555550000000000002a80a (Cursor.keep mask36 view36)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc37 := Cursor.node loc36 mask36 (Cursor.expandLink cache36) (by decide +kernel)

def mask37 : ℕ := 0x55555554820800000000055555ffffff
def view37 := Cursor.run 7782 inputs loc37.val (Cursor.chunkAt tape 37)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache37 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 37) 128 0x555555 (Cursor.keep mask37 view37)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc38 := Cursor.node loc37 mask37 (Cursor.expandLink cache37) (by decide +kernel)

def mask38 : ℕ := 0xfff55ffa800002bea00ba51f2fbabfab
def view38 := Cursor.run 7782 inputs loc38.val (Cursor.chunkAt tape 38)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache38 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 38) 128 0x55500000800000002000800502880a80 (Cursor.keep mask38 view38)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc39 := Cursor.node loc38 mask38 (Cursor.expandLink cache38) (by decide +kernel)

end
end Outer186.R46

namespace Outer186.R57
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg2 : {v : ℕ // v = Swift.between 44780 20064 (fam.raw 2)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_0 : {v : ℕ // v = Selected.scan (Selected.lay 44780 20064 arg2.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_23 : {v : ℕ // v = Selected.scan (Selected.lay 44780 20064 arg2.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_46 : {v : ℕ // v = Selected.scan (Selected.lay 44780 20064 arg2.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_69 : {v : ℕ // v = Selected.scan (Selected.lay 44780 20064 arg2.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_92 : {v : ℕ // v = Selected.scan (Selected.lay 44780 20064 arg2.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_115 : {v : ℕ // v = Selected.scan (Selected.lay 44780 20064 arg2.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p2 : {v : Row // v = Selected.tailRow 44780 20064 72
    (term2_0.val +
      (term2_23.val <<< 23) +
      (term2_46.val <<< 46) +
      (term2_69.val <<< 69) +
      (term2_92.val <<< 92) +
      (term2_115.val <<< 115))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def profile2 : {v : Row // v = jetProfile fam 2 44780 20064} :=
  ⟨p2.val, by
    rw [p2.property,term2_0.property,term2_23.property,term2_46.property,term2_69.property,term2_92.property,term2_115.property,Selected.together,arg2.property,← jetSquare_eq _ _ (by decide : 44780+20064≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg3 : {v : ℕ // v = Swift.between 67170 20064 (fam.raw 3)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_0 : {v : ℕ // v = Selected.scan (Selected.lay 67170 20064 arg3.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_23 : {v : ℕ // v = Selected.scan (Selected.lay 67170 20064 arg3.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_46 : {v : ℕ // v = Selected.scan (Selected.lay 67170 20064 arg3.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_69 : {v : ℕ // v = Selected.scan (Selected.lay 67170 20064 arg3.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_92 : {v : ℕ // v = Selected.scan (Selected.lay 67170 20064 arg3.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_115 : {v : ℕ // v = Selected.scan (Selected.lay 67170 20064 arg3.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p3 : {v : Row // v = Selected.tailRow 67170 20064 72
    (term3_0.val +
      (term3_23.val <<< 23) +
      (term3_46.val <<< 46) +
      (term3_69.val <<< 69) +
      (term3_92.val <<< 92) +
      (term3_115.val <<< 115))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def profile3 : {v : Row // v = jetProfile fam 3 67170 20064} :=
  ⟨p3.val, by
    rw [p3.property,term3_0.property,term3_23.property,term3_46.property,term3_69.property,term3_92.property,term3_115.property,Selected.together,arg3.property,← jetSquare_eq _ _ (by decide : 67170+20064≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_0 : {v : List Row // v = Swift.upList 0 20064 1 profile0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_1 : {v : List Row // v = Swift.upList 0 20064 1 (power0_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_2 : {v : List Row // v = Swift.upList 0 20064 1 (power0_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_3 : {v : List Row // v = Swift.upList 0 20064 1 (power0_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_4 : {v : List Row // v = Swift.upList 0 20064 1 (power0_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_5 : {v : List Row // v = Swift.upList 0 20064 1 (power0_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_6 : {v : List Row // v = Swift.upList 0 20064 1 (power0_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_7 : {v : List Row // v = Swift.upList 0 20064 1 (power0_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_8 : {v : List Row // v = Swift.upList 0 20064 1 (power0_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_9 : {v : List Row // v = Swift.upList 0 20064 1 (power0_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_10 : {v : List Row // v = Swift.upList 0 20064 1 (power0_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_11 : {v : List Row // v = Swift.upList 0 20064 1 (power0_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows0 : {v : List Row // v = Swift.shortPowers 0 20064 12 profile0.val} :=
  ⟨(grow power0_0.val (grow power0_1.val (grow power0_2.val (grow power0_3.val (grow power0_4.val (grow power0_5.val (grow power0_6.val (grow power0_7.val (grow power0_8.val (grow power0_9.val (grow power0_10.val power0_11.val))))))))))).map (shifted lanes 0), by
    rw [power0_11.property,power0_10.property,power0_9.property,power0_8.property,power0_7.property,power0_6.property,power0_5.property,power0_4.property,power0_3.property,power0_2.property,power0_1.property,power0_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_0 : {v : List Row // v = Swift.upList 22390 20064 1 profile1.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_1 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_2 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_3 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_4 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_5 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_6 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_7 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_8 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_9 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_10 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_11 : {v : List Row // v = Swift.upList 22390 20064 1 (power1_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows1 : {v : List Row // v = Swift.shortPowers 22390 42454 12 profile1.val} :=
  ⟨(grow power1_0.val (grow power1_1.val (grow power1_2.val (grow power1_3.val (grow power1_4.val (grow power1_5.val (grow power1_6.val (grow power1_7.val (grow power1_8.val (grow power1_9.val (grow power1_10.val power1_11.val))))))))))).map (shifted lanes 22390), by
    rw [power1_11.property,power1_10.property,power1_9.property,power1_8.property,power1_7.property,power1_6.property,power1_5.property,power1_4.property,power1_3.property,power1_2.property,power1_1.property,power1_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_0 : {v : List Row // v = Swift.upList 44780 20064 1 profile2.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_1 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_2 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_3 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_4 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_5 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_6 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_7 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_8 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_9 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_10 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_11 : {v : List Row // v = Swift.upList 44780 20064 1 (power2_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows2 : {v : List Row // v = Swift.shortPowers 44780 64844 12 profile2.val} :=
  ⟨(grow power2_0.val (grow power2_1.val (grow power2_2.val (grow power2_3.val (grow power2_4.val (grow power2_5.val (grow power2_6.val (grow power2_7.val (grow power2_8.val (grow power2_9.val (grow power2_10.val power2_11.val))))))))))).map (shifted lanes 44780), by
    rw [power2_11.property,power2_10.property,power2_9.property,power2_8.property,power2_7.property,power2_6.property,power2_5.property,power2_4.property,power2_3.property,power2_2.property,power2_1.property,power2_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_0 : {v : List Row // v = Swift.upList 67170 20064 1 profile3.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_1 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_2 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_3 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_4 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_5 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_6 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_7 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_8 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_9 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_10 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_11 : {v : List Row // v = Swift.upList 67170 20064 1 (power3_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows3 : {v : List Row // v = Swift.shortPowers 67170 87234 12 profile3.val} :=
  ⟨(grow power3_0.val (grow power3_1.val (grow power3_2.val (grow power3_3.val (grow power3_4.val (grow power3_5.val (grow power3_6.val (grow power3_7.val (grow power3_8.val (grow power3_9.val (grow power3_10.val power3_11.val))))))))))).map (shifted lanes 67170), by
    rw [power3_11.property,power3_10.property,power3_9.property,power3_8.property,power3_7.property,power3_6.property,power3_5.property,power3_4.property,power3_3.property,power3_2.property,power3_1.property,power3_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

def storage := loadAtoms atomData rows0.val rows1.val rows2.val rows3.val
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

def ids1 : List ℕ := [4]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab1 : {v : List Cell // v = ids1.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids2 : List ℕ := [36]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab2 : {v : List Cell // v = ids2.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids3 : List ℕ := [8]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab3 : {v : List Cell // v = ids3.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids4 : List ℕ := [44]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab4 : {v : List Cell // v = ids4.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids5 : List ℕ := [12]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab5 : {v : List Cell // v = ids5.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids6 : List ℕ := [40]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab6 : {v : List Cell // v = ids6.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids7 : List ℕ := [16]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab7 : {v : List Cell // v = ids7.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids8 : List ℕ := [32]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab8 : {v : List Cell // v = ids8.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids9 : List ℕ := [20]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab9 : {v : List Cell // v = ids9.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids10 : List ℕ := [28]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab10 : {v : List Cell // v = ids10.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids11 : List ℕ := [24]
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

def ids13 : List ℕ := [5]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab13 : {v : List Cell // v = ids13.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids14 : List ℕ := [37]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab14 : {v : List Cell // v = ids14.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids15 : List ℕ := [9]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab15 : {v : List Cell // v = ids15.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids16 : List ℕ := [45]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab16 : {v : List Cell // v = ids16.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids17 : List ℕ := [13]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab17 : {v : List Cell // v = ids17.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids18 : List ℕ := [41]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab18 : {v : List Cell // v = ids18.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids19 : List ℕ := [17]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab19 : {v : List Cell // v = ids19.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids20 : List ℕ := [33]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab20 : {v : List Cell // v = ids20.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids21 : List ℕ := [21]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab21 : {v : List Cell // v = ids21.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids22 : List ℕ := [29]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab22 : {v : List Cell // v = ids22.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids23 : List ℕ := [25]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab23 : {v : List Cell // v = ids23.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids24 : List ℕ := [2]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab24 : {v : List Cell // v = ids24.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids25 : List ℕ := [6]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab25 : {v : List Cell // v = ids25.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids26 : List ℕ := [38]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab26 : {v : List Cell // v = ids26.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids27 : List ℕ := [10]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab27 : {v : List Cell // v = ids27.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids28 : List ℕ := [46]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab28 : {v : List Cell // v = ids28.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids29 : List ℕ := [14]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab29 : {v : List Cell // v = ids29.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids30 : List ℕ := [42]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab30 : {v : List Cell // v = ids30.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids31 : List ℕ := [18]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab31 : {v : List Cell // v = ids31.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids32 : List ℕ := [34]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab32 : {v : List Cell // v = ids32.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids33 : List ℕ := [22]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab33 : {v : List Cell // v = ids33.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids34 : List ℕ := [30]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab34 : {v : List Cell // v = ids34.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids35 : List ℕ := [26]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab35 : {v : List Cell // v = ids35.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids36 : List ℕ := [3]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab36 : {v : List Cell // v = ids36.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids37 : List ℕ := [7]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab37 : {v : List Cell // v = ids37.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids38 : List ℕ := [39]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab38 : {v : List Cell // v = ids38.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids39 : List ℕ := [11]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab39 : {v : List Cell // v = ids39.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids40 : List ℕ := [47]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab40 : {v : List Cell // v = ids40.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids41 : List ℕ := [15]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab41 : {v : List Cell // v = ids41.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids42 : List ℕ := [43]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab42 : {v : List Cell // v = ids42.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids43 : List ℕ := [19]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab43 : {v : List Cell // v = ids43.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids44 : List ℕ := [35]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab44 : {v : List Cell // v = ids44.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids45 : List ℕ := [23]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab45 : {v : List Cell // v = ids45.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids46 : List ℕ := [31]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab46 : {v : List Cell // v = ids46.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids47 : List ℕ := [27]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab47 : {v : List Cell // v = ids47.map source} := by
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
  ⟨ids23,slab23⟩,
  ⟨ids24,slab24⟩,
  ⟨ids25,slab25⟩,
  ⟨ids26,slab26⟩,
  ⟨ids27,slab27⟩,
  ⟨ids28,slab28⟩,
  ⟨ids29,slab29⟩,
  ⟨ids30,slab30⟩,
  ⟨ids31,slab31⟩,
  ⟨ids32,slab32⟩,
  ⟨ids33,slab33⟩,
  ⟨ids34,slab34⟩,
  ⟨ids35,slab35⟩,
  ⟨ids36,slab36⟩,
  ⟨ids37,slab37⟩,
  ⟨ids38,slab38⟩,
  ⟨ids39,slab39⟩,
  ⟨ids40,slab40⟩,
  ⟨ids41,slab41⟩,
  ⟨ids42,slab42⟩,
  ⟨ids43,slab43⟩,
  ⟨ids44,slab44⟩,
  ⟨ids45,slab45⟩,
  ⟨ids46,slab46⟩,
  ⟨ids47,slab47⟩]

open Graph.T58 (faceUses)

def tape := Graph.instantiate Graph.T58.template Graph.T58.constants 20064
def face : Piece := (⟨atomData,tape,faceUses⟩,23295522000770600331897575644377881478727776559700894729947025832419836828436835092)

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

def mask0 : ℕ := 0xf000000a210000a210000a2103e03e07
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

def mask1 : ℕ := 0x886420688405f012102064204047c0cf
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

def mask2 : ℕ := 0x1a210321020688400028864206427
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

def mask3 : ℕ := 0x40407c080000100000200000400000cf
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

def mask4 : ℕ := 0x19081010010020000040000080001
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

def mask5 : ℕ := 0x20000040000080000100000321f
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

def mask6 : ℕ := 0x400000000000040000400f800001f9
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

def mask7 : ℕ := 0x3e000007c0000080000190819081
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

def mask8 : ℕ := 0x200000642040000080000190810000f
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
def loc9 := Cursor.node loc8 mask8 cache8 (by decide +kernel)

def mask9 : ℕ := 0x20000028000080002040000080000193
def view9 := Cursor.run 7093 inputs loc9.val (Cursor.chunkAt tape 9)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache9 : {v : List Cursor.Small // v = Cursor.keep mask9 view9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc10 := Cursor.node loc9 mask9 cache9 (by decide +kernel)

def mask10 : ℕ := 0x200000400000c84080a0080000193
def view10 := Cursor.run 7093 inputs loc10.val (Cursor.chunkAt tape 10)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache10 : {v : List Cursor.Small // v = Cursor.keep mask10 view10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc11 := Cursor.node loc10 mask10 cache10 (by decide +kernel)

def mask11 : ℕ := 0x2000006420400000d108000019081
def view11 := Cursor.run 7093 inputs loc11.val (Cursor.chunkAt tape 11)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache11 : {v : List Cursor.Small // v = Cursor.keep mask11 view11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc12 := Cursor.node loc11 mask11 cache11 (by decide +kernel)

def mask12 : ℕ := 0x2000002420400000800000ed500005f
def view12 := Cursor.run 7093 inputs loc12.val (Cursor.chunkAt tape 12)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache12 : {v : List Cursor.Small // v = Cursor.keep mask12 view12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc13 := Cursor.node loc12 mask12 cache12 (by decide +kernel)

def mask13 : ℕ := 0x12010400100028800001000020000067
def view13 := Cursor.run 7093 inputs loc13.val (Cursor.chunkAt tape 13)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache13 : {v : List Cursor.Small // v = Cursor.keep mask13 view13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc14 := Cursor.node loc13 mask13 cache13 (by decide +kernel)

def mask14 : ℕ := 0x62010000a2001448001643
def view14 := Cursor.run 7093 inputs loc14.val (Cursor.chunkAt tape 14)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache14 : {v : List Cursor.Small // v = Cursor.keep mask14 view14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc15 := Cursor.node loc14 mask14 cache14 (by decide +kernel)

def mask15 : ℕ := 0x808400000800000801c8008242143
def view15 := Cursor.run 7093 inputs loc15.val (Cursor.chunkAt tape 15)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache15 : {v : List Cursor.Small // v = Cursor.keep mask15 view15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc16 := Cursor.node loc15 mask15 cache15 (by decide +kernel)

def mask16 : ℕ := 0x8b0100800000100000002426ff
def view16 := Cursor.run 7093 inputs loc16.val (Cursor.chunkAt tape 16)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache16 : {v : List Cursor.Small // v = Cursor.keep mask16 view16} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def terminal := Cursor.doneAt loc16 mask16 cache16 (by decide +kernel)

def packWeight := upperInvoice 2 84931 87234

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
      (show Tick cache rate shape 239 0 5 (10856363318) from by decide +kernel)
      (show Tick cache rate shape 239 5 5 (889638981341) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 239 10 5 (-1466748193539) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 239 15 5 (-879226195362) from by decide +kernel)
      (show Tick cache rate shape 239 20 5 (936518783126) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 239 25 5 (240758943557) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 239 30 5 (174988664221) from by decide +kernel)
      (show Tick cache rate shape 239 35 5 (416729046438) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 239 40 5 (-592494198210) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 239 45 5 (280429936915) from by decide +kernel)
      (show Tick cache rate shape 239 50 3 (14917464577) from by decide +kernel)))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev0Eq : ev0.val = highEval 2 0 := by
  rw [ev0.property, rho.property, qq.property]
  exact High.eval_eq 2 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw0Eq : raw0.val = highInput 2 0 := by
  rw [raw0.property, ev0Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev1Eq : ev1.val = highEval 2 1 := by
  rw [ev1.property, rho.property, qq.property]
  exact High.eval_eq 2 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw1Eq : raw1.val = highInput 2 1 := by
  rw [raw1.property, ev1Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev2Eq : ev2.val = highEval 2 2 := by
  rw [ev2.property, rho.property, qq.property]
  exact High.eval_eq 2 2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw2Eq : raw2.val = highInput 2 2 := by
  rw [raw2.property, ev2Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev3Eq : ev3.val = highEval 2 3 := by
  rw [ev3.property, rho.property, qq.property]
  exact High.eval_eq 2 3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw3Eq : raw3.val = highInput 2 3 := by
  rw [raw3.property, ev3Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : HighSetup 2 6 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  interval_cases k
  · rw [← ev0Eq]; decide +kernel
  · rw [← ev1Eq]; decide +kernel
  · rw [← ev2Eq]; decide +kernel
  · rw [← ev3Eq]; decide +kernel

theorem familyEq : fam = highFamily 2 := by
  rw [fam, raw0Eq, raw1Eq, raw2Eq, raw3Eq, High.use_eq]

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact high_bounded _ setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=20064) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=22390) (stop:=42454) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allJet fam atomData 2 := by
  rw [rows2.property,profile2.property]
  exact jet_orders (k:=2) (first:=44780) (stop:=64844) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allJet fam atomData 3 := by
  rw [rows3.property,profile3.property]
  exact jet_orders (k:=3) (first:=67170) (stop:=87234) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,rows2Eq,rows3Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7093 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧ Pages.check face.1 87234 = true :=
  Graph.stamp_single (b := face.1) (stop:=87234) dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem sched : Schedule (rankMaskEnd 2) [3] (jetTarget 39) [face] := by
  rw [show rankMaskEnd 2 = 87234 by decide +kernel]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T58.face)
    dimOk.2 rfl
    (Graph.instantiate_support Graph.T58.template Graph.T58.constants 20064 Graph.T58.parameters)
    rfl Graph.T58.cover_face

theorem compiled : bank = directBank 7093 (leanAtom fam face.1) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 53 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem packWeightEq : packWeight = binaryFace 2 :=
  upperInvoice_eq (by decide +kernel) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 2 6 / Imin ≤ (23946432:ℝ) / 10^18 := by
  refine high_inner_coarse (xs:=[face]) (limit:=23946432) setup (by decide) (by decide +kernel) sched ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  rw [← familyEq, ← packWeightEq]
  exact rateSlice.jetAt (x:=face) paid
    (by change List.take faceUses.length faceUses = faceUses; rw [List.take_length]) le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

end
end Outer186.R57
