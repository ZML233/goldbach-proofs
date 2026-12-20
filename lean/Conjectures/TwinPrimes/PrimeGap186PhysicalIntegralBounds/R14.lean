import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R14Prep
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData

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

Complete the gate calculation and sum the certified price bounds for row 14.
-/

namespace Outer186.R14
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7618 51 112 (fun j => if j=0 then 70997 else if j=1 then 25941 else if j=2 then 43690 else 0) Lines0U112.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,43690,51949),source1⟩,
  ⟨(2,25941,69698),source2⟩,
  ⟨(3,69631,26008),source3⟩])

def mask14 : ℕ := 0x80080431001008620041308000000001
def view14 := Cursor.run 7618 inputs loc14.val (Cursor.chunkAt tape 14)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache14 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 14) 128 0x100000000000 (Cursor.keep mask14 view14)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc15 := Cursor.node loc14 mask14 (Cursor.expandLink cache14) (by decide +kernel)

def mask15 : ℕ := 0x2084d82136156000000000015755755
def view15 := Cursor.run 7618 inputs loc15.val (Cursor.chunkAt tape 15)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache15 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 15) 128 0x80002002000000000000100100 (Cursor.keep mask15 view15)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc16 := Cursor.node loc15 mask15 (Cursor.expandLink cache15) (by decide +kernel)

def mask16 : ℕ := 0x40a95000000081cea73abb8a77f8be01
def view16 := Cursor.run 7618 inputs loc16.val (Cursor.chunkAt tape 16)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache16 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 16) 128 0x420108088012a80a00 (Cursor.keep mask16 view16)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc17 := Cursor.node loc16 mask16 (Cursor.expandLink cache16) (by decide +kernel)

def mask17 : ℕ := 0x10000a40ad50000a40ad50
def view17 := Cursor.run 7618 inputs loc17.val (Cursor.chunkAt tape 17)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache17 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 17) 128 0x4000000000400 (Cursor.keep mask17 view17)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc18 := Cursor.node loc17 mask17 (Cursor.expandLink cache17) (by decide +kernel)

def mask18 : ℕ := 0x20480200000000000000000014b
def view18 := Cursor.run 7618 inputs loc18.val (Cursor.chunkAt tape 18)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache18 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 18) 128 0x1 (Cursor.keep mask18 view18)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc19 := Cursor.node loc18 mask18 (Cursor.expandLink cache18) (by decide +kernel)

def mask19 : ℕ := 0x20010000000400280aa000a02a80221
def view19 := Cursor.run 7618 inputs loc19.val (Cursor.chunkAt tape 19)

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
def view20 := Cursor.run 7618 inputs loc20.val (Cursor.chunkAt tape 20)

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
def view21 := Cursor.run 7618 inputs loc21.val (Cursor.chunkAt tape 21)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache21 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 21) 128 0x808050000 (Cursor.keep mask21 view21)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc22 := Cursor.node loc21 mask21 (Cursor.expandLink cache21) (by decide +kernel)

def mask22 : ℕ := 0xf000810920010024538053c000001
def view22 := Cursor.run 7618 inputs loc22.val (Cursor.chunkAt tape 22)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache22 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 22) 128 0x80014000000 (Cursor.keep mask22 view22)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc23 := Cursor.node loc22 mask22 (Cursor.expandLink cache22) (by decide +kernel)

def mask23 : ℕ := 0x400029054000290540928012123
def view23 := Cursor.run 7618 inputs loc23.val (Cursor.chunkAt tape 23)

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
def view24 := Cursor.run 7618 inputs loc24.val (Cursor.chunkAt tape 24)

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
def view25 := Cursor.run 7618 inputs loc25.val (Cursor.chunkAt tape 25)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache25 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 25) 128 0x20000000000 (Cursor.keep mask25 view25)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc26 := Cursor.node loc25 mask25 (Cursor.expandLink cache25) (by decide +kernel)

def mask26 : ℕ := 0x84110822000400000000010000000292
def view26 := Cursor.run 7618 inputs loc26.val (Cursor.chunkAt tape 26)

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
def view27 := Cursor.run 7618 inputs loc27.val (Cursor.chunkAt tape 27)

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
def view28 := Cursor.run 7618 inputs loc28.val (Cursor.chunkAt tape 28)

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
def view29 := Cursor.run 7618 inputs loc29.val (Cursor.chunkAt tape 29)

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
def view30 := Cursor.run 7618 inputs loc30.val (Cursor.chunkAt tape 30)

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
def view31 := Cursor.run 7618 inputs loc31.val (Cursor.chunkAt tape 31)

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
def view32 := Cursor.run 7618 inputs loc32.val (Cursor.chunkAt tape 32)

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
def view33 := Cursor.run 7618 inputs loc33.val (Cursor.chunkAt tape 33)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache33 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 33) 128 0xa800008 (Cursor.keep mask33 view33)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc34 := Cursor.node loc33 mask33 (Cursor.expandLink cache33) (by decide +kernel)

def mask34 : ℕ := 0x152480004002aa9574042d5fffd11001
def view34 := Cursor.run 7618 inputs loc34.val (Cursor.chunkAt tape 34)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache34 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 34) 128 0x40555400000 (Cursor.keep mask34 view34)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc35 := Cursor.node loc34 mask34 (Cursor.expandLink cache34) (by decide +kernel)

def mask35 : ℕ := 0x1000aaaa957d0015fd5ffffff42103
def view35 := Cursor.run 7618 inputs loc35.val (Cursor.chunkAt tape 35)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache35 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 35) 128 0x54055555500000 (Cursor.keep mask35 view35)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc36 := Cursor.node loc35 mask35 (Cursor.expandLink cache35) (by decide +kernel)

def mask36 : ℕ := 0x1555ffffff55ff00800002ffabf
def view36 := Cursor.run 7618 inputs loc36.val (Cursor.chunkAt tape 36)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache36 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 36) 128 0x5555550000000000002a80a (Cursor.keep mask36 view36)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc37 := Cursor.node loc36 mask36 (Cursor.expandLink cache36) (by decide +kernel)

def mask37 : ℕ := 0x55555554820800000000055555ffffff
def view37 := Cursor.run 7618 inputs loc37.val (Cursor.chunkAt tape 37)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache37 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 37) 128 0x555555 (Cursor.keep mask37 view37)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc38 := Cursor.node loc37 mask37 (Cursor.expandLink cache37) (by decide +kernel)

def mask38 : ℕ := 0xfff55ffa800002bea00ba51f2fbabfab
def view38 := Cursor.run 7618 inputs loc38.val (Cursor.chunkAt tape 38)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache38 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 38) 128 0x55500000800000002000800502880a80 (Cursor.keep mask38 view38)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc39 := Cursor.node loc38 mask38 (Cursor.expandLink cache38) (by decide +kernel)

def mask39 : ℕ := 0x5555555555ffe8040200000000000001
def view39 := Cursor.run 7618 inputs loc39.val (Cursor.chunkAt tape 39)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache39 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 39) 128 0xaaa0000000000000000000 (Cursor.keep mask39 view39)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc40 := Cursor.node loc39 mask39 (Cursor.expandLink cache39) (by decide +kernel)

def mask40 : ℕ := 0x2a8547e3f1f8000080140e7604b60f6
def view40 := Cursor.run 7618 inputs loc40.val (Cursor.chunkAt tape 40)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache40 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 40) 128 0x2a150a80000000002120012052 (Cursor.keep mask40 view40)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc41 := Cursor.node loc40 mask40 (Cursor.expandLink cache40) (by decide +kernel)

def mask41 : ℕ := 0x1b3004020000000000000002aaaaffff
def view41 := Cursor.run 7618 inputs loc41.val (Cursor.chunkAt tape 41)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache41 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 41) 128 0x9100000000000000000000000002aaa (Cursor.keep mask41 view41)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc42 := Cursor.node loc41 mask41 (Cursor.expandLink cache41) (by decide +kernel)

def mask42 : ℕ := 0x5faa055a16055555ffa0408000000001
def view42 := Cursor.run 7618 inputs loc42.val (Cursor.chunkAt tape 42)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache42 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 42) 128 0xa80000802000000aa80000000000000 (Cursor.keep mask42 view42)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc43 := Cursor.node loc42 mask42 (Cursor.expandLink cache42) (by decide +kernel)

def mask43 : ℕ := 0x55542aa8fff1fffda404000015c4201
def view43 := Cursor.run 7618 inputs loc43.val (Cursor.chunkAt tape 43)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache43 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 43) 128 0x5550aaa0040400000004000 (Cursor.keep mask43 view43)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc44 := Cursor.node loc43 mask43 (Cursor.expandLink cache43) (by decide +kernel)

def mask44 : ℕ := 0x540f8faaff8295e55f1ef7f9fe004009
def view44 := Cursor.run 7618 inputs loc44.val (Cursor.chunkAt tape 44)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache44 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 44) 128 0x282802a8000a0050a52a8aa000000 (Cursor.keep mask44 view44)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc45 := Cursor.node loc44 mask44 (Cursor.expandLink cache44) (by decide +kernel)

def mask45 : ℕ := 0x1542a3f1fa5b0
def view45 := Cursor.run 7618 inputs loc45.val (Cursor.chunkAt tape 45)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache45 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 45) 128 0x150a8090 (Cursor.keep mask45 view45)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc46 := Cursor.node loc45 mask45 (Cursor.expandLink cache45) (by decide +kernel)

def mask46 : ℕ := 0x20a1808100000000000aa151f854001
def view46 := Cursor.run 7618 inputs loc46.val (Cursor.chunkAt tape 46)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache46 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 46) 128 0x80000000000000000000a800000 (Cursor.keep mask46 view46)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc47 := Cursor.node loc46 mask46 (Cursor.expandLink cache46) (by decide +kernel)

def mask47 : ℕ := 0x2188010482020400000000002aabfff
def view47 := Cursor.run 7618 inputs loc47.val (Cursor.chunkAt tape 47)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache47 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 47) 128 0xaaa (Cursor.keep mask47 view47)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc48 := Cursor.node loc47 mask47 (Cursor.expandLink cache47) (by decide +kernel)

def mask48 : ℕ := 0x4d85581020000000000155557f5555
def view48 := Cursor.run 7618 inputs loc48.val (Cursor.chunkAt tape 48)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache48 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 48) 128 0x8008000000000000000000150000 (Cursor.keep mask48 view48)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc49 := Cursor.node loc48 mask48 (Cursor.expandLink cache48) (by decide +kernel)

def mask49 : ℕ := 0x25040a950840000002aaa15fc2bfa9cf
def view49 := Cursor.run 7618 inputs loc49.val (Cursor.chunkAt tape 49)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache49 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 49) 128 0x5400a8042 (Cursor.keep mask49 view49)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc50 := Cursor.node loc49 mask49 (Cursor.expandLink cache49) (by decide +kernel)

def mask50 : ℕ := 0x4e009542f80808000000000000550a8
def view50 := Cursor.run 7618 inputs loc50.val (Cursor.chunkAt tape 50)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache50 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 50) 128 0x200000028000000000000000000000 (Cursor.keep mask50 view50)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc51 := Cursor.node loc50 mask50 (Cursor.expandLink cache50) (by decide +kernel)

def mask51 : ℕ := 0x145e05540000902b54049092c1b0a801
def view51 := Cursor.run 7618 inputs loc51.val (Cursor.chunkAt tape 51)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache51 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 51) 128 0xa0000000000010000000040900000 (Cursor.keep mask51 view51)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc52 := Cursor.node loc51 mask51 (Cursor.expandLink cache51) (by decide +kernel)

def mask52 : ℕ := 0x20000000000000000001542a3f4b09
def view52 := Cursor.run 7618 inputs loc52.val (Cursor.chunkAt tape 52)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache52 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 52) 128 0x150100 (Cursor.keep mask52 view52)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc53 := Cursor.node loc52 mask52 (Cursor.expandLink cache52) (by decide +kernel)

def mask53 : ℕ := 0x10420000001140542a000080aa008841
def view53 := Cursor.run 7618 inputs loc53.val (Cursor.chunkAt tape 53)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache53 : {v : List Cursor.Small // v = Cursor.keep mask53 view53} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc54 := Cursor.node loc53 mask53 cache53 (by decide +kernel)

def mask54 : ℕ := 0x101000000000000080010aa484841081
def view54 := Cursor.run 7618 inputs loc54.val (Cursor.chunkAt tape 54)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache54 : {v : List Cursor.Small // v = Cursor.keep mask54 view54} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc55 := Cursor.node loc54 mask54 cache54 (by decide +kernel)

def mask55 : ℕ := 0x400150410840000002aaaaaaaab
def view55 := Cursor.run 7618 inputs loc55.val (Cursor.chunkAt tape 55)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache55 : {v : List Cursor.Small // v = Cursor.keep mask55 view55} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc56 := Cursor.node loc55 mask55 cache55 (by decide +kernel)

def mask56 : ℕ := 0x92000200000a80404028210000000ab
def view56 := Cursor.run 7618 inputs loc56.val (Cursor.chunkAt tape 56)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache56 : {v : List Cursor.Small // v = Cursor.keep mask56 view56} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc57 := Cursor.node loc56 mask56 cache56 (by decide +kernel)

def mask57 : ℕ := 0x5420000024010053c01020000001
def view57 := Cursor.run 7618 inputs loc57.val (Cursor.chunkAt tape 57)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache57 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 57) 128 0x1400000000000 (Cursor.keep mask57 view57)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc58 := Cursor.node loc57 mask57 (Cursor.expandLink cache57) (by decide +kernel)

def mask58 : ℕ := 0x1140a0055500002415024a0048481
def view58 := Cursor.run 7618 inputs loc58.val (Cursor.chunkAt tape 58)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache58 : {v : List Cursor.Small // v = Cursor.keep mask58 view58} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc59 := Cursor.node loc58 mask58 cache58 (by decide +kernel)

def mask59 : ℕ := 0x8010000000000000000000aa150aaa9
def view59 := Cursor.run 7618 inputs loc59.val (Cursor.chunkAt tape 59)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache59 : {v : List Cursor.Small // v = Cursor.keep mask59 view59} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc60 := Cursor.node loc59 mask59 cache59 (by decide +kernel)

def mask60 : ℕ := 0x8000204080000000002a8542a3f0093
def view60 := Cursor.run 7618 inputs loc60.val (Cursor.chunkAt tape 60)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache60 : {v : List Cursor.SlotRef // v = Cursor.link 7618 (Cursor.chunkAt tape 60) 128 0x150000 (Cursor.keep mask60 view60)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc61 := Cursor.node loc60 mask60 (Cursor.expandLink cache60) (by decide +kernel)

def mask61 : ℕ := 0x20000080810000000000550aaaa81351
def view61 := Cursor.run 7618 inputs loc61.val (Cursor.chunkAt tape 61)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache61 : {v : List Cursor.Small // v = Cursor.keep mask61 view61} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc62 := Cursor.node loc61 mask61 cache61 (by decide +kernel)

def mask62 : ℕ := 0x20408000000000200000024000550b
def view62 := Cursor.run 7618 inputs loc62.val (Cursor.chunkAt tape 62)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache62 : {v : List Cursor.Small // v = Cursor.keep mask62 view62} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc63 := Cursor.node loc62 mask62 cache62 (by decide +kernel)

def mask63 : ℕ := 0x108000000410010128080408001
def view63 := Cursor.run 7618 inputs loc63.val (Cursor.chunkAt tape 63)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache63 : {v : List Cursor.Small // v = Cursor.keep mask63 view63} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc64 := Cursor.node loc63 mask63 cache63 (by decide +kernel)

def mask64 : ℕ := 0x2000004001020000000000aa15
def view64 := Cursor.run 7618 inputs loc64.val (Cursor.chunkAt tape 64)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache64 : {v : List Cursor.Small // v = Cursor.keep mask64 view64} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc65 := Cursor.node loc64 mask64 cache64 (by decide +kernel)

def mask65 : ℕ := 0x90001000009000100003040015543
def view65 := Cursor.run 7618 inputs loc65.val (Cursor.chunkAt tape 65)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache65 : {v : List Cursor.Small // v = Cursor.keep mask65 view65} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc66 := Cursor.node loc65 mask65 cache65 (by decide +kernel)

def mask66 : ℕ := 0x8000000240002000000000002200001
def view66 := Cursor.run 7618 inputs loc66.val (Cursor.chunkAt tape 66)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache66 : {v : List Cursor.Small // v = Cursor.keep mask66 view66} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc67 := Cursor.node loc66 mask66 cache66 (by decide +kernel)

def mask67 : ℕ := 0x20000010800000040000024240420001
def view67 := Cursor.run 7618 inputs loc67.val (Cursor.chunkAt tape 67)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache67 : {v : List Cursor.Small // v = Cursor.keep mask67 view67} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc68 := Cursor.node loc67 mask67 cache67 (by decide +kernel)

def mask68 : ℕ := 0x10000001080000004000024000550b
def view68 := Cursor.run 7618 inputs loc68.val (Cursor.chunkAt tape 68)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache68 : {v : List Cursor.Small // v = Cursor.keep mask68 view68} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc69 := Cursor.node loc68 mask68 cache68 (by decide +kernel)

def mask69 : ℕ := 0x48000800004800080608000a00555
def view69 := Cursor.run 7618 inputs loc69.val (Cursor.chunkAt tape 69)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache69 : {v : List Cursor.Small // v = Cursor.keep mask69 view69} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc70 := Cursor.node loc69 mask69 cache69 (by decide +kernel)

def mask70 : ℕ := 0x90001002400040304000280100120003
def view70 := Cursor.run 7618 inputs loc70.val (Cursor.chunkAt tape 70)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache70 : {v : List Cursor.Small // v = Cursor.keep mask70 view70} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc71 := Cursor.node loc70 mask70 cache70 (by decide +kernel)

def mask71 : ℕ := 0x3040002801
def view71 := Cursor.run 7618 inputs loc71.val (Cursor.chunkAt tape 71)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache71 : {v : List Cursor.Small // v = Cursor.keep mask71 view71} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def terminal := Cursor.doneAt loc71 mask71 cache71 (by decide +kernel)

def rr := Rate.ofPack 7618 (group Bin0.pack)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank := evaluateBank 7618 inputs face.1.gates
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7618 bank outs := Cursor.terminalCache (m:=7618) (load:=inputs) face.1 outs terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rootTicket : PLift (rateSlice cache rr shape 212 53 root.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 262 212 4 (-222492349272) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 262 216 4 (-2815046927144) from by decide +kernel)
      (show Tick cache rr shape 262 220 4 (-6180797278770) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 262 224 4 (12492778651745) from by decide +kernel)
      (show Tick cache rr shape 262 228 4 (2304427360906) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 262 232 4 (-319879948105) from by decide +kernel)
      (show Tick cache rr shape 262 236 4 (-5933542632498) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 262 240 4 (-27000532273) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 262 244 4 (-240034006904) from by decide +kernel)
      (show Tick cache rr shape 262 248 4 (-26963618425) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 262 252 4 (89555626654) from by decide +kernel)
      (show Tick cache rr shape 262 256 4 (-374600168505) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 262 260 4 (1163220671837) from by decide +kernel)
      (show Tick cache rr shape 262 264 1 (115812633603) from by decide +kernel)))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def faceTicket : PLift (rateSlice cache rate shape 0 212 face.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 0 1 (124001646980095399414) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 1 1 (-1611514554709746248) from by decide +kernel)
      (show Tick cache rate shape 325 2 1 (1517865002203179587) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 3 1 (-8694597867231278764) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 4 1 (117070113757702716) from by decide +kernel)
      (show Tick cache rate shape 325 5 1 (-733905648928349452) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 6 1 (219847810429274413) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 7 1 (48372818305356156) from by decide +kernel)
      (show Tick cache rate shape 325 8 1 (3113372833912613) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 9 1 (-32515275494869607) from by decide +kernel)
      (show Tick cache rate shape 325 10 1 (-234388442110963990) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 11 1 (132841530241379824) from by decide +kernel)
      (show Tick cache rate shape 325 12 1 (-1229626700937703053) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 13 1 (3579106032981838401) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 14 1 (-2129828746311050047) from by decide +kernel)
      (show Tick cache rate shape 325 15 1 (-2415651028031091) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 16 1 (-29732670416845112) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 17 1 (-107027023621367744) from by decide +kernel)
      (show Tick cache rate shape 325 18 1 (166476881642883917) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 19 1 (2709116245536784) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 20 1 (103479987823119917) from by decide +kernel)
      (show Tick cache rate shape 325 21 1 (-72155037716021212) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 22 1 (-159071550416998376) from by decide +kernel)
      (show Tick cache rate shape 325 23 1 (17491735465562428) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 24 1 (115097004487404436) from by decide +kernel)
      (show Tick cache rate shape 325 25 1 (-6446268669963968) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 26 1 (-2432507819402368) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 27 1 (-14113308769442650) from by decide +kernel)
      (show Tick cache rate shape 325 28 1 (1060341791058747) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 29 1 (13084417651569113) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 30 1 (72178376324875181) from by decide +kernel)
      (show Tick cache rate shape 325 31 1 (-31219730619184762) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 32 1 (569762626747719) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 33 1 (5833942220663799) from by decide +kernel)
      (show Tick cache rate shape 325 34 1 (17350180782207672) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 35 1 (-14681240431084835) from by decide +kernel)
      (show Tick cache rate shape 325 36 1 (5126190079796148) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 37 1 (-1296031268181812) from by decide +kernel)
      (show Tick cache rate shape 325 38 1 (-6529780738590800) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 39 1 (-95956414792723193) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 40 1 (34536991601279590) from by decide +kernel)
      (show Tick cache rate shape 325 41 1 (13399724976201195) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 42 1 (-4350897430891727) from by decide +kernel)
      (show Tick cache rate shape 325 43 1 (-8193671273674873) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 44 1 (-43422704748804959) from by decide +kernel)
      (show Tick cache rate shape 325 45 1 (1252613804521730) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 46 1 (6010795991196428) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 47 1 (738969401207158) from by decide +kernel)
      (show Tick cache rate shape 325 48 1 (9285538415964058) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 49 1 (-1435144601560409) from by decide +kernel)
      (show Tick cache rate shape 325 50 1 (29989569355224054) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 51 1 (-8972550743811298) from by decide +kernel)
      (show Tick cache rate shape 325 52 1 (714711392881000) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 53 1 (134130809084411156) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 54 1 (65781188739731149) from by decide +kernel)
      (show Tick cache rate shape 325 55 1 (35100237754696) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 56 1 (-3747350735957943168) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 57 1 (1024230131108654102) from by decide +kernel)
      (show Tick cache rate shape 325 58 1 (-2116168376699602) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 59 1 (17518006601844028444) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 60 1 (170155117543913805212) from by decide +kernel)
      (show Tick cache rate shape 325 61 1 (59702813829189692) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 62 1 (137894485347493152625) from by decide +kernel)
      (show Tick cache rate shape 325 63 1 (-143530991259337375111) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 64 1 (-891673190438500664) from by decide +kernel)
      (show Tick cache rate shape 325 65 1 (35566566201090096543) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 66 1 (-517416767447312869540) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 67 1 (5729843021688971503) from by decide +kernel)
      (show Tick cache rate shape 325 68 1 (-308696035182275214197) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 69 1 (243198142374755086737) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 70 1 (4270390053741173643) from by decide +kernel)
      (show Tick cache rate shape 325 71 1 (160669806444358035424) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 72 1 (473700290663975004708) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 73 1 (936797676872469753) from by decide +kernel)
      (show Tick cache rate shape 325 74 1 (120135607149558815504) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 75 1 (-1629590512258610039657) from by decide +kernel)
      (show Tick cache rate shape 325 76 1 (-9174514206050878468) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 77 1 (-493518155802512699680) from by decide +kernel)
      (show Tick cache rate shape 325 78 1 (-1066779199481333472078) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 79 1 (3934246206282387302) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 80 1 (257112418920798562770) from by decide +kernel)
      (show Tick cache rate shape 325 81 1 (383126247731997048773) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 82 1 (-25410665008661065899) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 83 1 (16137732473842457574) from by decide +kernel)
      (show Tick cache rate shape 325 84 1 (753457462925087455854) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 85 1 (-1474006582100174948) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 86 1 (-53787811629098823756) from by decide +kernel)
      (show Tick cache rate shape 325 87 1 (-1221139433257430012450) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 88 1 (13457399161143399341) from by decide +kernel)
      (show Tick cache rate shape 325 89 1 (526843359374217467106) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 90 1 (1819469822846873868952) from by decide +kernel)
      (show Tick cache rate shape 325 91 1 (390057125192296641) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 92 1 (-5526265486346125139) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 93 1 (-572296721630366197832) from by decide +kernel)
      (show Tick cache rate shape 325 94 1 (198971078092339117) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 95 1 (-469872323627860506126) from by decide +kernel)
      (show Tick cache rate shape 325 96 1 (1153678249617507666356) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 97 1 (-945439257719450271) from by decide +kernel)
      (show Tick cache rate shape 325 98 1 (37001977415166395257) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 99 1 (1608208345484986539760) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 100 1 (21207118491663261833) from by decide +kernel)
      (show Tick cache rate shape 325 101 1 (-185788771355498596211) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 102 1 (1828775210446251811298) from by decide +kernel)
      (show Tick cache rate shape 325 103 1 (-24244858024210613253) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 104 1 (731330716665191293059) from by decide +kernel)
      (show Tick cache rate shape 325 105 1 (380480125828411423791) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 106 1 (4608901625727859862) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 107 1 (379026534981284861115) from by decide +kernel)
      (show Tick cache rate shape 325 108 1 (601723100269238779807) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 109 1 (6167098145106459399) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 110 1 (-512975982946591070626) from by decide +kernel)
      (show Tick cache rate shape 325 111 1 (470652250727037597805) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 112 1 (-231345508729737097) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 113 1 (7618853633424709163) from by decide +kernel)
      (show Tick cache rate shape 325 114 1 (-150940339594433792174) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 115 1 (895239739070088836) from by decide +kernel)
      (show Tick cache rate shape 325 116 1 (-165764752853491780548) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 117 1 (-492524169253646680744) from by decide +kernel)
      (show Tick cache rate shape 325 118 1 (152008392175314159) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 119 1 (172126222297793388580) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 120 1 (-1824472249115402588029) from by decide +kernel)
      (show Tick cache rate shape 325 121 1 (5712406617756225683) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 122 1 (-3951149087110510333) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 123 1 (-1300531433108780791434) from by decide +kernel)
      (show Tick cache rate shape 325 124 1 (9047858805263948147) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 125 1 (-24430827460088300105) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 126 1 (-847106867455141475729) from by decide +kernel)
      (show Tick cache rate shape 325 127 1 (-4595441627352376044) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 128 1 (-854123489775965375986) from by decide +kernel)
      (show Tick cache rate shape 325 129 1 (714491983413571361061) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 130 1 (-13695563996159424780) from by decide +kernel)
      (show Tick cache rate shape 325 131 1 (204035710819388582243) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 132 1 (-3138923939187335074306) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 133 1 (17022556178209088) from by decide +kernel)
      (show Tick cache rate shape 325 134 1 (-4335086212569653737) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 135 1 (992004650513123334421) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 136 1 (-1741229688242161389) from by decide +kernel)
      (show Tick cache rate shape 325 137 1 (203822916546431794350) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 138 1 (576103333253249584058) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 139 1 (-355935146094609388) from by decide +kernel)
      (show Tick cache rate shape 325 140 1 (812822995616722800092) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 141 1 (1072415012780967421608) from by decide +kernel)
      (show Tick cache rate shape 325 142 1 (5597838425384887237) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 143 1 (-809281332387022747662) from by decide +kernel)
      (show Tick cache rate shape 325 144 1 (-2046951005112227623134) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 145 1 (-730711468645584364) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 146 1 (8486848308697488244) from by decide +kernel)
      (show Tick cache rate shape 325 147 1 (642087316485998300158) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 148 1 (1044133918070678666) from by decide +kernel)
      (show Tick cache rate shape 325 149 1 (-214308594569635718166) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 150 1 (-1065770451191584179862) from by decide +kernel)
      (show Tick cache rate shape 325 151 1 (-17525111692168577) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 152 1 (2257613208171821671) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 153 1 (326008764848067727815) from by decide +kernel)
      (show Tick cache rate shape 325 154 1 (-51788972431303387) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 155 1 (11981351241909921135) from by decide +kernel)
      (show Tick cache rate shape 325 156 1 (-1341910600786690250) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 157 1 (-4792444808954201) from by decide +kernel)
      (show Tick cache rate shape 325 158 1 (271133906547934153758) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 159 1 (361663935637435382571) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 160 1 (313757812587228536) from by decide +kernel)
      (show Tick cache rate shape 325 161 1 (15022711471640225170) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 162 1 (637369056761434915156) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 163 1 (1018015379641554105) from by decide +kernel)
      (show Tick cache rate shape 325 164 1 (1859439922623280812) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 165 1 (300964182025784213771) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 166 1 (865880252325879162) from by decide +kernel)
      (show Tick cache rate shape 325 167 1 (-20589804886066174952) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 168 1 (-749589175419438816489) from by decide +kernel)
      (show Tick cache rate shape 325 169 1 (-2089458858710504991) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 170 1 (24917333558786105677) from by decide +kernel)
      (show Tick cache rate shape 325 171 1 (1447377369819666316082) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 172 1 (277686303697958012) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 173 1 (-407866356215917762) from by decide +kernel)
      (show Tick cache rate shape 325 174 1 (-458829813443281232606) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 175 1 (-410139281976036427) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 176 1 (-692834987590614070132) from by decide +kernel)
      (show Tick cache rate shape 325 177 1 (-840053715421214136764) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 178 1 (-1270068847604306014) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 179 1 (678403852278868902425) from by decide +kernel)
      (show Tick cache rate shape 325 180 1 (1565537466014874575686) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 181 1 (185859792646073262) from by decide +kernel)
      (show Tick cache rate shape 325 182 1 (-8171927899572314738) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 183 1 (-479915686093754718366) from by decide +kernel)
      (show Tick cache rate shape 325 184 1 (-238835670613309721) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 185 1 (-15253048608145245230) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 186 1 (2034391422967374332) from by decide +kernel)
      (show Tick cache rate shape 325 187 1 (8640207904728053) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 325 188 1 (443833623579763843555) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 189 1 (486706621910424456461) from by decide +kernel)
      (show Tick cache rate shape 325 190 1 (1286794811477525930) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 191 1 (-872273001511064919284) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 192 1 (-1830313241318430696569) from by decide +kernel)
      (show Tick cache rate shape 325 193 1 (-391201621364327265) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 194 1 (10187105461153173247) from by decide +kernel)
      (show Tick cache rate shape 325 195 1 (565923850087947795943) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 196 1 (490347905348694328) from by decide +kernel)
      (show Tick cache rate shape 325 197 1 (14801086587441850050) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 198 1 (-6175870787966180122) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 199 1 (1437139228388657) from by decide +kernel)
      (show Tick cache rate shape 325 200 1 (432720172995037632468) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 201 1 (1750653314760091511334) from by decide +kernel)
      (show Tick cache rate shape 325 202 1 (346256085334207170) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 203 1 (-9489001718028662988) from by decide +kernel)
      (show Tick cache rate shape 325 204 1 (-1100240347278163325472) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 205 1 (-215547034942799451) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 325 206 1 (-187569190302008161) from by decide +kernel)
      (show Tick cache rate shape 325 207 1 (2573794692487320463) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 325 208 1 (884520748932802) from by decide +kernel)
      (show Tick cache rate shape 325 209 1 (475356773050155807) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 325 210 1 (175465970154063249310) from by decide +kernel)
      (show Tick cache rate shape 325 211 1 (72565134409719616) from by decide +kernel)))))))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem corrEq (k : ℕ) (hk : k≤3) : corr k = palmCorr p 0 k := by
  interval_cases k
  · exact corr0.property.trans (Outer186.corr_eq w0Eq 0)
  · exact corr1.property.trans (Outer186.corr_eq w1Eq 0)
  · exact corr2.property.trans (Outer186.corr_eq w2Eq 0)
  · exact corr3.property.trans (Outer186.corr_eq w3Eq 0)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rateOk : rate.Sound 7618 164
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 0 14 40)) 0) y r) := by
  rw [rate,saved_eq, Lines0U112.read_eq]
  exact palm_rate setup (by decide +kernel) corrEq (rounding_ok (by decide +kernel))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allPalm p atomData 0 := by
  rw [rows0.property,profile0.property]
  exact palm_orders (k:=0) (first:=0) (stop:=95639) setup 12 (by decide +kernel) w0Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allPalm p atomData 1 := by
  rw [rows1.property,profile1.property]
  exact palm_orders (k:=1) (first:=43690) (stop:=95639) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=25941) (stop:=95639) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=70997) (stop:=95639) setup 12 (by decide +kernel) w3Eq

theorem storageEq : storage = p.packedAtoms atomData := by
  rw [storage,rows0Eq,rows1Eq,rows2Eq,rows3Eq,allPalm_eq]
theorem inputsEq : inputs = starting 7618 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧
    Pages.check face.1 95639 = true ∧ Pages.check root.1 95639 = true :=
  Graph.stamp_double face.1 rootUses 95639 dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceSchedule : Schedule (rankMaskEnd 0) [0,1,2,3] (palmTarget 39) [face] := by
  rw [show rankMaskEnd 0 = 95639 by decide +kernel]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T10.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T10.template Graph.T10.constants codeWord Graph.T10.parameters)
    rfl Graph.T10.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (rankMaskEnd 0) [3] (palmTarget 40) [root] := by
  rw [show rankMaskEnd 0 = 95639 by decide +kernel]
  exact Graph.schedule_of_support (b:=root.1) (t:=Graph.T10.root)
    dimOk.2.2 rfl
    (Graph.instantiate_support Graph.T10.template Graph.T10.constants codeWord Graph.T10.parameters)
    rfl Graph.T10.cover_root

theorem compiled : bank = directBank 7618 (p.packedAtoms face.1.atoms) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (binaryRoot 0))) shape 212 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, Bin0.packEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 14).1/Imin ≤ (529511465762:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=529511465762) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  exact rateSlice.palmAt (x:=root) paidRoot
    (rhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide) (by decide))
    le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 212 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceResult : (outerAmounts 0 14).2/Imin ≤ (149562603056:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=149562603056) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R14
