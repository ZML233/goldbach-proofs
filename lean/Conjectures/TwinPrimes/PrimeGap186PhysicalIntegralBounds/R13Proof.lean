import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R13PrepBound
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

Complete the gate calculation and sum the certified price bounds for row 13.
-/

namespace Outer186.R13
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7618 51 112 (fun j => if j=0 then 69632 else if j=1 then 27306 else if j=2 then 40960 else 0) Lines0U112.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,40960,54679),source1⟩,
  ⟨(2,27306,68333),source2⟩,
  ⟨(3,68266,27373),source3⟩])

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
      (show Tick cache rr shape 264 212 4 (-133676192753) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 264 216 4 (-1468291695772) from by decide +kernel)
      (show Tick cache rr shape 264 220 4 (-3437441180238) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 264 224 4 (6903712837616) from by decide +kernel)
      (show Tick cache rr shape 264 228 4 (1159928769790) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 264 232 4 (-100562261243) from by decide +kernel)
      (show Tick cache rr shape 264 236 4 (-3325682772297) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 264 240 4 (25567585114) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 264 244 4 (-133764503614) from by decide +kernel)
      (show Tick cache rr shape 264 248 4 (-15834348115) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 264 252 4 (40780872588) from by decide +kernel)
      (show Tick cache rr shape 264 256 4 (-195125913120) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 264 260 4 (632769205813) from by decide +kernel)
      (show Tick cache rr shape 264 264 1 (61389980461) from by decide +kernel)))))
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
      (show Tick cache rate shape 327 0 1 (72041518535388526419) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 1 1 (1329771020935031203) from by decide +kernel)
      (show Tick cache rate shape 327 2 1 (1089696986359756818) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 3 1 (-5917714022294456989) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 4 1 (94016420518889049) from by decide +kernel)
      (show Tick cache rate shape 327 5 1 (-691846693309074896) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 6 1 (165411999490158061) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 7 1 (45168297708436083) from by decide +kernel)
      (show Tick cache rate shape 327 8 1 (3348165803260517) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 9 1 (-33173175848088238) from by decide +kernel)
      (show Tick cache rate shape 327 10 1 (-206036752449155126) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 11 1 (181978419941258355) from by decide +kernel)
      (show Tick cache rate shape 327 12 1 (-929286042635572217) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 13 1 (2611330666855498263) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 14 1 (-1605706519596167830) from by decide +kernel)
      (show Tick cache rate shape 327 15 1 (-2694717220296407) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 16 1 (-29090718093658113) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 17 1 (-88283281012864584) from by decide +kernel)
      (show Tick cache rate shape 327 18 1 (160516847073308115) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 19 1 (2996430394359852) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 20 1 (100032620040987893) from by decide +kernel)
      (show Tick cache rate shape 327 21 1 (-74726406982407737) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 22 1 (-123717481101920915) from by decide +kernel)
      (show Tick cache rate shape 327 23 1 (18188846565367054) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 24 1 (104339386225495840) from by decide +kernel)
      (show Tick cache rate shape 327 25 1 (-31254802125677858) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 26 1 (-2688768472421422) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 27 1 (-13607201966500448) from by decide +kernel)
      (show Tick cache rate shape 327 28 1 (3939372736152298) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 29 1 (13809975674958139) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 30 1 (66904280248087087) from by decide +kernel)
      (show Tick cache rate shape 327 31 1 (-29691960016626727) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 32 1 (654426082208431) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 33 1 (5945708122814702) from by decide +kernel)
      (show Tick cache rate shape 327 34 1 (15692475783544035) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 35 1 (-15363808594956331) from by decide +kernel)
      (show Tick cache rate shape 327 36 1 (5451067462255825) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 37 1 (-1475437425981109) from by decide +kernel)
      (show Tick cache rate shape 327 38 1 (-6598174006318120) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 39 1 (-94430975096078514) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 40 1 (34570424957810771) from by decide +kernel)
      (show Tick cache rate shape 327 41 1 (13998637606299428) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 42 1 (-4627821687681594) from by decide +kernel)
      (show Tick cache rate shape 327 43 1 (-8762522950339335) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 44 1 (-41258425115958605) from by decide +kernel)
      (show Tick cache rate shape 327 45 1 (1420080099297856) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 46 1 (6058481180645318) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 47 1 (833793744563318) from by decide +kernel)
      (show Tick cache rate shape 327 48 1 (9843550348998223) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 49 1 (-1612354444347994) from by decide +kernel)
      (show Tick cache rate shape 327 50 1 (29878688381624837) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 51 1 (-9470508517101074) from by decide +kernel)
      (show Tick cache rate shape 327 52 1 (798547765991453) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 53 1 (112933503753260684) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 54 1 (66470425672841296) from by decide +kernel)
      (show Tick cache rate shape 327 55 1 (31991087229852) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 56 1 (-3184418431257913436) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 57 1 (-3752649723211700014) from by decide +kernel)
      (show Tick cache rate shape 327 58 1 (-1868091111122521) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 59 1 (17282182981358698998) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 60 1 (96602655705550065193) from by decide +kernel)
      (show Tick cache rate shape 327 61 1 (51628115006837986) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 62 1 (88262511487905892488) from by decide +kernel)
      (show Tick cache rate shape 327 63 1 (-37172288682160138833) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 64 1 (-762828013842796413) from by decide +kernel)
      (show Tick cache rate shape 327 65 1 (-19309871168809936706) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 66 1 (-291187559619400283748) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 67 1 (4874164409856658349) from by decide +kernel)
      (show Tick cache rate shape 327 68 1 (-168545607951789783183) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 69 1 (74376038301289470083) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 70 1 (3339501718193023377) from by decide +kernel)
      (show Tick cache rate shape 327 71 1 (106037455268786780898) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 72 1 (248836944208298281397) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 73 1 (694578741348959569) from by decide +kernel)
      (show Tick cache rate shape 327 74 1 (20203009762971768715) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 75 1 (-753292096480331834662) from by decide +kernel)
      (show Tick cache rate shape 327 76 1 (-7026421318513235335) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 77 1 (-320606633155380351552) from by decide +kernel)
      (show Tick cache rate shape 327 78 1 (-592090957401017287757) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 79 1 (3015221104417198557) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 80 1 (232188766267565215582) from by decide +kernel)
      (show Tick cache rate shape 327 81 1 (351216542447194843612) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 82 1 (-20969043661991412188) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 83 1 (26937617906461412738) from by decide +kernel)
      (show Tick cache rate shape 327 84 1 (366407115089198101688) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 85 1 (-1130592546543021145) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 86 1 (-87122666362622869637) from by decide +kernel)
      (show Tick cache rate shape 327 87 1 (-629629537586489973568) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 88 1 (11164456997252988368) from by decide +kernel)
      (show Tick cache rate shape 327 89 1 (351620479636371178885) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 90 1 (927324652640290876184) from by decide +kernel)
      (show Tick cache rate shape 327 91 1 (250403258495028934) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 92 1 (-3748386866688532253) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 93 1 (-257576316665214362384) from by decide +kernel)
      (show Tick cache rate shape 327 94 1 (165624579306565701) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 95 1 (-248575220878664829658) from by decide +kernel)
      (show Tick cache rate shape 327 96 1 (515743068653909059559) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 97 1 (-913137157624637705) from by decide +kernel)
      (show Tick cache rate shape 327 98 1 (3170261664955985328) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 99 1 (634915747526259996037) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 100 1 (16933264613491238886) from by decide +kernel)
      (show Tick cache rate shape 327 101 1 (-31909700090956032130) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 102 1 (891894857412828394825) from by decide +kernel)
      (show Tick cache rate shape 327 103 1 (-19735670080558692107) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 104 1 (437729031350899066001) from by decide +kernel)
      (show Tick cache rate shape 327 105 1 (279647540038833371865) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 106 1 (4007232277159989346) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 107 1 (242411779647255108567) from by decide +kernel)
      (show Tick cache rate shape 327 108 1 (352979721142685905981) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 109 1 (5076137567267029540) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 110 1 (-283463867764147669849) from by decide +kernel)
      (show Tick cache rate shape 327 111 1 (139943774185181274352) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 112 1 (-458327380828627765) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 113 1 (746852235586952547) from by decide +kernel)
      (show Tick cache rate shape 327 114 1 (-42223257125972264889) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 115 1 (836953801068014165) from by decide +kernel)
      (show Tick cache rate shape 327 116 1 (-128924958363521749569) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 117 1 (-306989498826763100496) from by decide +kernel)
      (show Tick cache rate shape 327 118 1 (136109118642006267) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 119 1 (34056583184782944031) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 120 1 (-923199835313289414662) from by decide +kernel)
      (show Tick cache rate shape 327 121 1 (4889103757543619144) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 122 1 (-7731458728106821395) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 123 1 (-559165872944457104472) from by decide +kernel)
      (show Tick cache rate shape 327 124 1 (7416564295570280014) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 125 1 (-40167094897632521134) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 126 1 (-434640772496549130485) from by decide +kernel)
      (show Tick cache rate shape 327 127 1 (-3821417941208635460) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 128 1 (-466734652947367583986) from by decide +kernel)
      (show Tick cache rate shape 327 129 1 (253856306024564084491) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 130 1 (-11615840361471663299) from by decide +kernel)
      (show Tick cache rate shape 327 131 1 (37637328569097495754) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 132 1 (-1407839569640743891252) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 133 1 (521383544596780492) from by decide +kernel)
      (show Tick cache rate shape 327 134 1 (2528406484104178524) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 135 1 (396248416668111631628) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 136 1 (-1585040807711321469) from by decide +kernel)
      (show Tick cache rate shape 327 137 1 (151855530046725313842) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 138 1 (333410963152682169309) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 139 1 (-309204494336448694) from by decide +kernel)
      (show Tick cache rate shape 327 140 1 (519175499008994870333) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 141 1 (648600923945749071678) from by decide +kernel)
      (show Tick cache rate shape 327 142 1 (4778854590582857799) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 143 1 (-531701228184489588479) from by decide +kernel)
      (show Tick cache rate shape 327 144 1 (-1102391078058474174563) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 145 1 (-873827297472024747) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 146 1 (5413014391831641356) from by decide +kernel)
      (show Tick cache rate shape 327 147 1 (304559437308765446311) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 148 1 (959487681779777356) from by decide +kernel)
      (show Tick cache rate shape 327 149 1 (-162922638345604319253) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 150 1 (-560879271006584274935) from by decide +kernel)
      (show Tick cache rate shape 327 151 1 (765462095525310) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 152 1 (1212107815822157548) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 153 1 (150198944370410018196) from by decide +kernel)
      (show Tick cache rate shape 327 154 1 (-48205300411618420) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 155 1 (9044072769549847848) from by decide +kernel)
      (show Tick cache rate shape 327 156 1 (5909765583519222718) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 157 1 (-4203090827639771) from by decide +kernel)
      (show Tick cache rate shape 327 158 1 (185009802511075660692) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 159 1 (238357952602739940865) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 160 1 (287063877928010292) from by decide +kernel)
      (show Tick cache rate shape 327 161 1 (28288296233940482255) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 162 1 (340642086922234261386) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 163 1 (893247626506349624) from by decide +kernel)
      (show Tick cache rate shape 327 164 1 (3610026945300161228) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 165 1 (136081171362443720821) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 166 1 (727565011329879617) from by decide +kernel)
      (show Tick cache rate shape 327 167 1 (-36824356809735098214) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 168 1 (-394914321626074303936) from by decide +kernel)
      (show Tick cache rate shape 327 169 1 (-1803545586550860207) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 170 1 (43268968565624575340) from by decide +kernel)
      (show Tick cache rate shape 327 171 1 (682950515638410920153) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 172 1 (345279501376540664) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 173 1 (-1812010841911700012) from by decide +kernel)
      (show Tick cache rate shape 327 174 1 (-192687410758908004976) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 175 1 (-381939903841727016) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 176 1 (-457633257882425901878) from by decide +kernel)
      (show Tick cache rate shape 327 177 1 (-533439912970361977348) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 178 1 (-1141161046269105331) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 179 1 (457827952118325843353) from by decide +kernel)
      (show Tick cache rate shape 327 180 1 (882321661017487625094) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 181 1 (227785671961479751) from by decide +kernel)
      (show Tick cache rate shape 327 182 1 (-2941331422610830487) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 183 1 (-236323683206308331041) from by decide +kernel)
      (show Tick cache rate shape 327 184 1 (-231564958700740300) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 185 1 (-11149978694075055325) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 186 1 (-6389090172986621898) from by decide +kernel)
      (show Tick cache rate shape 327 187 1 (7424534103013948) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 327 188 1 (284545220202814474471) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 189 1 (304211066384971153834) from by decide +kernel)
      (show Tick cache rate shape 327 190 1 (1138281674801608549) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 191 1 (-572148337153048023832) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 192 1 (-1015628054915528388338) from by decide +kernel)
      (show Tick cache rate shape 327 193 1 (-464948369193679024) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 194 1 (4042391194399271001) from by decide +kernel)
      (show Tick cache rate shape 327 195 1 (274903352108197715782) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 196 1 (467303857803092377) from by decide +kernel)
      (show Tick cache rate shape 327 197 1 (10994591033803444179) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 198 1 (9198500978627884845) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 199 1 (980627344570680) from by decide +kernel)
      (show Tick cache rate shape 327 200 1 (291998193995540089461) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 201 1 (865638761560626957624) from by decide +kernel)
      (show Tick cache rate shape 327 202 1 (310267442247261068) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 203 1 (-5838120433851533702) from by decide +kernel)
      (show Tick cache rate shape 327 204 1 (-480483945944446311828) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 205 1 (-221763512328347247) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 327 206 1 (-47549792803736563) from by decide +kernel)
      (show Tick cache rate shape 327 207 1 (-2010918456930569397) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 327 208 1 (790127022548550) from by decide +kernel)
      (show Tick cache rate shape 327 209 1 (402202760495574026) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 327 210 1 (68637701340849610723) from by decide +kernel)
      (show Tick cache rate shape 327 211 1 (71729998936998434) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 0 13 40)) 0) y r) := by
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
  exact palm_orders (k:=1) (first:=40960) (stop:=95639) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=27306) (stop:=95639) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=69632) (stop:=95639) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 0 13).1/Imin ≤ (1146587714775:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=1146587714775) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 13).2/Imin ≤ (350863740368:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=350863740368) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R13
