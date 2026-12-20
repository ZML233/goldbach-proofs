import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R12PrepCore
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

Complete the gate calculation and sum the certified price bounds for row 12.
-/

namespace Outer186.R12
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7618 51 112 (fun j => if j=0 then 68266 else if j=1 then 28672 else if j=2 then 38229 else 0) Lines0U112.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,38229,57410),source1⟩,
  ⟨(2,28672,66967),source2⟩,
  ⟨(3,66901,28738),source3⟩])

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
      (show Tick cache rr shape 265 212 4 (-151742317140) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 265 216 4 (-1435712946779) from by decide +kernel)
      (show Tick cache rr shape 265 220 4 (-3617060334673) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 265 224 4 (7198536935389) from by decide +kernel)
      (show Tick cache rr shape 265 228 4 (1100589831642) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 265 232 4 (-24539486530) from by decide +kernel)
      (show Tick cache rr shape 265 236 4 (-3517981012413) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 265 240 4 (66738932668) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 265 244 4 (-140701782365) from by decide +kernel)
      (show Tick cache rr shape 265 248 4 (-16732457131) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 265 252 4 (32774957877) from by decide +kernel)
      (show Tick cache rr shape 265 256 4 (-191741468028) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 265 260 4 (650344432141) from by decide +kernel)
      (show Tick cache rr shape 265 264 1 (61358071852) from by decide +kernel)))))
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
      (show Tick cache rate shape 328 0 1 (78164316611621503335) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 1 1 (4318824462955274085) from by decide +kernel)
      (show Tick cache rate shape 328 2 1 (1449216337587236109) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 3 1 (-7399698412899744088) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 4 1 (138422924013076797) from by decide +kernel)
      (show Tick cache rate shape 328 5 1 (-1151468878582317754) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 6 1 (224865216981170123) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 7 1 (76877502809758856) from by decide +kernel)
      (show Tick cache rate shape 328 8 1 (6514173130186232) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 9 1 (-61365920436657373) from by decide +kernel)
      (show Tick cache rate shape 328 10 1 (-330416883811807342) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 11 1 (383961567363390950) from by decide +kernel)
      (show Tick cache rate shape 328 12 1 (-1293409175374281230) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 13 1 (3500564859113494120) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 14 1 (-2236093836084888680) from by decide +kernel)
      (show Tick cache rate shape 328 15 1 (-5428985540959483) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 16 1 (-51838146067489845) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 17 1 (-133061618166945221) from by decide +kernel)
      (show Tick cache rate shape 328 18 1 (275649809000981570) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 19 1 (5980407106130571) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 20 1 (175752847461834386) from by decide +kernel)
      (show Tick cache rate shape 328 21 1 (-139283884675567503) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 22 1 (-175480480093548042) from by decide +kernel)
      (show Tick cache rate shape 328 23 1 (34249129555017048) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 24 1 (172554945499414685) from by decide +kernel)
      (show Tick cache rate shape 328 25 1 (-87386956181675301) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 26 1 (-5356323236823681) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 27 1 (-23820844271528746) from by decide +kernel)
      (show Tick cache rate shape 328 28 1 (11238819041994790) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 29 1 (26388667624365638) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 30 1 (113184484906672045) from by decide +kernel)
      (show Tick cache rate shape 328 31 1 (-51722656408599837) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 32 1 (1356088130967353) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 33 1 (11030907950372303) from by decide +kernel)
      (show Tick cache rate shape 328 34 1 (26064721143431740) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 35 1 (-29084116409061059) from by decide +kernel)
      (show Tick cache rate shape 328 36 1 (10514855874055547) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 37 1 (-3027668622088373) from by decide +kernel)
      (show Tick cache rate shape 328 38 1 (-12126883764861243) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 39 1 (-168697311770820303) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 40 1 (62980858872451546) from by decide +kernel)
      (show Tick cache rate shape 328 41 1 (26425730419925388) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 42 1 (-8917782537460631) from by decide +kernel)
      (show Tick cache rate shape 328 43 1 (-16952805584489748) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 44 1 (-71551188646880246) from by decide +kernel)
      (show Tick cache rate shape 328 45 1 (2899523083397403) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 46 1 (11096157572052569) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 47 1 (1694335850403522) from by decide +kernel)
      (show Tick cache rate shape 328 48 1 (18862250188218808) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 49 1 (-3259699786409512) from by decide +kernel)
      (show Tick cache rate shape 328 50 1 (54003905210822752) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 51 1 (-18054703132421070) from by decide +kernel)
      (show Tick cache rate shape 328 52 1 (1604489436877008) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 53 1 (172170028943707491) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 54 1 (161348473094272402) from by decide +kernel)
      (show Tick cache rate shape 328 55 1 (52752731521714) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 56 1 (-4890302877646072765) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 57 1 (-7217220981282312059) from by decide +kernel)
      (show Tick cache rate shape 328 58 1 (-2976439257004519) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 59 1 (29534917965968195233) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 60 1 (96397943052648775159) from by decide +kernel)
      (show Tick cache rate shape 328 61 1 (80433705646033077) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 62 1 (100515265841576270347) from by decide +kernel)
      (show Tick cache rate shape 328 63 1 (8083016405741926406) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 64 1 (-1174585805931931994) from by decide +kernel)
      (show Tick cache rate shape 328 65 1 (-68570951087447998778) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 66 1 (-285186452979154667539) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 67 1 (7455713397729054906) from by decide +kernel)
      (show Tick cache rate shape 328 68 1 (-163944726530524920187) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 69 1 (11021061762041970246) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 70 1 (4680205823682823940) from by decide +kernel)
      (show Tick cache rate shape 328 71 1 (129007734522913964869) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 72 1 (231902766573861770210) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 73 1 (926875786845544734) from by decide +kernel)
      (show Tick cache rate shape 328 74 1 (-46707374249724319545) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 75 1 (-597254785362291435359) from by decide +kernel)
      (show Tick cache rate shape 328 76 1 (-9646300271209633727) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 77 1 (-381798436687507663366) from by decide +kernel)
      (show Tick cache rate shape 328 78 1 (-582437701575646910572) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 79 1 (4124448652312563067) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 80 1 (334925760994731514542) from by decide +kernel)
      (show Tick cache rate shape 328 81 1 (464096086099312944071) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 82 1 (-31080237149511046740) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 83 1 (58092273322955585170) from by decide +kernel)
      (show Tick cache rate shape 328 84 1 (305008965695177158163) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 85 1 (-1547573904164396622) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 86 1 (-162969452612318215109) from by decide +kernel)
      (show Tick cache rate shape 328 87 1 (-569361598505996229811) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 88 1 (16609857652002989095) from by decide +kernel)
      (show Tick cache rate shape 328 89 1 (434870947304877224639) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 90 1 (843937744772669587867) from by decide +kernel)
      (show Tick cache rate shape 328 91 1 (292071423014926065) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 92 1 (-14509444371415688567) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 93 1 (-194100354979516840773) from by decide +kernel)
      (show Tick cache rate shape 328 94 1 (240183184953754110) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 95 1 (-219310237389306583087) from by decide +kernel)
      (show Tick cache rate shape 328 96 1 (368900188351284853616) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 97 1 (-1566704197842926669) from by decide +kernel)
      (show Tick cache rate shape 328 98 1 (-2043344320834562048) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 99 1 (406463968043771542596) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 100 1 (24255054964323754277) from by decide +kernel)
      (show Tick cache rate shape 328 101 1 (66293501651663338813) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 102 1 (744697870524780017621) from by decide +kernel)
      (show Tick cache rate shape 328 103 1 (-28786098132852987635) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 104 1 (479926706074881609023) from by decide +kernel)
      (show Tick cache rate shape 328 105 1 (359565232944595702635) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 106 1 (6258139678972075730) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 107 1 (282671729327015816809) from by decide +kernel)
      (show Tick cache rate shape 328 108 1 (366581674046007503619) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 109 1 (7481544787463976014) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 110 1 (-280470779811228379982) from by decide +kernel)
      (show Tick cache rate shape 328 111 1 (20593133201928419960) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 112 1 (-1078306052720521129) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 113 1 (2877953625055636323) from by decide +kernel)
      (show Tick cache rate shape 328 114 1 (-10475489874265904925) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 115 1 (1387673350201392762) from by decide +kernel)
      (show Tick cache rate shape 328 116 1 (-182166923111747281542) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 117 1 (-336405388579263816930) from by decide +kernel)
      (show Tick cache rate shape 328 118 1 (219009684275726543) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 119 1 (-62062229680625657394) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 120 1 (-803583235231080863296) from by decide +kernel)
      (show Tick cache rate shape 328 121 1 (7513403283240922025) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 122 1 (-25646540056775794514) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 123 1 (-400441537619214847874) from by decide +kernel)
      (show Tick cache rate shape 328 124 1 (10897590718468851801) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 125 1 (-84690364813236608958) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 126 1 (-381063786715161526957) from by decide +kernel)
      (show Tick cache rate shape 328 127 1 (-5690837765673714163) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 128 1 (-449966646059091442628) from by decide +kernel)
      (show Tick cache rate shape 328 129 1 (90531728006356976724) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 130 1 (-17672966473947274374) from by decide +kernel)
      (show Tick cache rate shape 328 131 1 (-74526923046797183480) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 132 1 (-1089795484467229188679) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 133 1 (1481814317010168424) from by decide +kernel)
      (show Tick cache rate shape 328 134 1 (10594982716834222368) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 135 1 (259124646422549071444) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 136 1 (-2554253964760674234) from by decide +kernel)
      (show Tick cache rate shape 328 137 1 (205431887175967504012) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 138 1 (350817368832975615595) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 139 1 (-482608983744778033) from by decide +kernel)
      (show Tick cache rate shape 328 140 1 (604985643374395300440) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 141 1 (704359072601529613894) from by decide +kernel)
      (show Tick cache rate shape 328 142 1 (7311496531541873605) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 143 1 (-643751254709968525030) from by decide +kernel)
      (show Tick cache rate shape 328 144 1 (-1059147428942297636395) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 145 1 (-1691609387174056223) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 146 1 (20668094748897352376) from by decide +kernel)
      (show Tick cache rate shape 328 147 1 (241295900414504468817) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 148 1 (1562432214782380360) from by decide +kernel)
      (show Tick cache rate shape 328 149 1 (-227010644776848601644) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 150 1 (-529808018856475476394) from by decide +kernel)
      (show Tick cache rate shape 328 151 1 (23084099768466496) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 152 1 (5819161175206321378) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 153 1 (115834799719543934064) from by decide +kernel)
      (show Tick cache rate shape 328 154 1 (-79394483904868509) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 155 1 (12412239092575867618) from by decide +kernel)
      (show Tick cache rate shape 328 156 1 (12142389382980116284) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 157 1 (-6612271116733448) from by decide +kernel)
      (show Tick cache rate shape 328 158 1 (231392340292227803074) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 159 1 (279390875260110658236) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 160 1 (472543774625696519) from by decide +kernel)
      (show Tick cache rate shape 328 161 1 (64721797399803995221) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 162 1 (312953952884018404832) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 163 1 (1406203923113855852) from by decide +kernel)
      (show Tick cache rate shape 328 164 1 (9773595587790112031) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 165 1 (102225052663011417617) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 166 1 (1095157769253702067) from by decide +kernel)
      (show Tick cache rate shape 328 167 1 (-80924801679029849411) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 168 1 (-359633912249086736732) from by decide +kernel)
      (show Tick cache rate shape 328 169 1 (-2790117753068731017) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 170 1 (96143391685011724805) from by decide +kernel)
      (show Tick cache rate shape 328 171 1 (555078116598798361932) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 172 1 (683747988412273850) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 173 1 (-6866341268967340409) from by decide +kernel)
      (show Tick cache rate shape 328 174 1 (-132090358522048138043) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 175 1 (-630014300369855438) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 176 1 (-552376255604746957469) from by decide +kernel)
      (show Tick cache rate shape 328 177 1 (-614031178793395317984) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 178 1 (-1842379421313821462) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 179 1 (570179658688729043940) from by decide +kernel)
      (show Tick cache rate shape 328 180 1 (895403609500495628826) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 181 1 (458941951367089735) from by decide +kernel)
      (show Tick cache rate shape 328 182 1 (-13107759159837197743) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 183 1 (-195051701390602969614) from by decide +kernel)
      (show Tick cache rate shape 328 184 1 (-398703769558172317) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 185 1 (-14782498607392640192) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 186 1 (-13265952987036053944) from by decide +kernel)
      (show Tick cache rate shape 328 187 1 (11434571308232531) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 328 188 1 (332754492715414951688) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 189 1 (346445348631941505121) from by decide +kernel)
      (show Tick cache rate shape 328 190 1 (1806959661016981188) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 191 1 (-691453964744767730129) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 192 1 (-1019885420496425483684) from by decide +kernel)
      (show Tick cache rate shape 328 193 1 (-913784767555856846) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 194 1 (17084512935249936930) from by decide +kernel)
      (show Tick cache rate shape 328 195 1 (225167320750681650097) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 196 1 (790104658103728395) from by decide +kernel)
      (show Tick cache rate shape 328 197 1 (14927590674989134133) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 198 1 (17987314798356071549) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 199 1 (1228641266125698) from by decide +kernel)
      (show Tick cache rate shape 328 200 1 (367063987973273270193) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 201 1 (769275294562416524903) from by decide +kernel)
      (show Tick cache rate shape 328 202 1 (510859959629053916) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 203 1 (-23530169421781879330) from by decide +kernel)
      (show Tick cache rate shape 328 204 1 (-353464890107325357807) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 205 1 (-402189469090093740) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 328 206 1 (-250115403972877175) from by decide +kernel)
      (show Tick cache rate shape 328 207 1 (-3429713003105298736) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 328 208 1 (1231346319802661) from by decide +kernel)
      (show Tick cache rate shape 328 209 1 (1512599868222141808) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 328 210 1 (43205128218872056866) from by decide +kernel)
      (show Tick cache rate shape 328 211 1 (125306650226090471) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 0 12 40)) 0) y r) := by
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
  exact palm_orders (k:=1) (first:=38229) (stop:=95639) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=28672) (stop:=95639) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=68266) (stop:=95639) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 0 12).1/Imin ≤ (2353287968619:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=2353287968619) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 12).2/Imin ≤ (775291485464:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=775291485464) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R12
