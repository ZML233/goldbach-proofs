import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R15PrepBound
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

Complete the gate calculation and sum the certified price bounds for row 15.
-/

namespace Outer186.R15
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7618 51 112 (fun j => if j=0 then 72362 else if j=1 then 24576 else if j=2 then 46421 else 0) Lines0U112.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,46421,49218),source1⟩,
  ⟨(2,24576,71063),source2⟩,
  ⟨(3,70997,24642),source3⟩])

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
      (show Tick cache rr shape 261 212 4 (-173263454317) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 261 216 4 (-2506975704580) from by decide +kernel)
      (show Tick cache rr shape 261 220 4 (-5207094808109) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 261 224 4 (10562622247831) from by decide +kernel)
      (show Tick cache rr shape 261 228 4 (2134496688563) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 261 232 4 (-384114942537) from by decide +kernel)
      (show Tick cache rr shape 261 236 4 (-4949288082653) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 261 240 4 (-87659249181) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 261 244 4 (-201218954463) from by decide +kernel)
      (show Tick cache rr shape 261 248 4 (-20043229298) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 261 252 4 (87962253072) from by decide +kernel)
      (show Tick cache rr shape 261 256 4 (-335996021584) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 261 260 4 (1000601881554) from by decide +kernel)
      (show Tick cache rr shape 261 264 1 (102003786190) from by decide +kernel)))))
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
      (show Tick cache rate shape 324 0 1 (98659376644463893400) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 1 1 (-3908475548059153578) from by decide +kernel)
      (show Tick cache rate shape 324 2 1 (968267715638560664) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 3 1 (-5805126847184193499) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 4 1 (66025908842112794) from by decide +kernel)
      (show Tick cache rate shape 324 5 1 (-329806534374089117) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 6 1 (130884093214771264) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 7 1 (23307936207886291) from by decide +kernel)
      (show Tick cache rate shape 324 8 1 (1291867084935229) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 9 1 (-14256913238553377) from by decide +kernel)
      (show Tick cache rate shape 324 10 1 (-120122852897433616) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 11 1 (23742317400464668) from by decide +kernel)
      (show Tick cache rate shape 324 12 1 (-740528536027213708) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 13 1 (2229280813274457302) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 14 1 (-1289859312826665424) from by decide +kernel)
      (show Tick cache rate shape 324 15 1 (-964383101396336) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 16 1 (-13657174917407517) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 17 1 (-58577699376445842) from by decide +kernel)
      (show Tick cache rate shape 324 18 1 (74416129323127369) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 19 1 (1089884640014365) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 20 1 (48013076510155472) from by decide +kernel)
      (show Tick cache rate shape 324 21 1 (-30781835856805698) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 22 1 (-92296660856254480) from by decide +kernel)
      (show Tick cache rate shape 324 23 1 (7513193314626299) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 24 1 (57174436008194161) from by decide +kernel)
      (show Tick cache rate shape 324 25 1 (13510286343043589) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 26 1 (-977901037399168) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 27 1 (-6558418494579502) from by decide +kernel)
      (show Tick cache rate shape 324 28 1 (-1193652265644873) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 29 1 (5535917529202766) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 30 1 (35078796662920357) from by decide +kernel)
      (show Tick cache rate shape 324 31 1 (-14840978778393999) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 32 1 (220626916378248) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 33 1 (2570646481178291) from by decide +kernel)
      (show Tick cache rate shape 324 34 1 (8696210388218671) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 35 1 (-6259583502036236) from by decide +kernel)
      (show Tick cache rate shape 324 36 1 (2157231396370304) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 37 1 (-505909732731896) from by decide +kernel)
      (show Tick cache rate shape 324 38 1 (-2899623714089432) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 39 1 (-43671885569109195) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 40 1 (15495676179358337) from by decide +kernel)
      (show Tick cache rate shape 324 41 1 (5716248401941739) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 42 1 (-1827964584182581) from by decide +kernel)
      (show Tick cache rate shape 324 43 1 (-3418196559453203) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 44 1 (-20583544353873898) from by decide +kernel)
      (show Tick cache rate shape 324 45 1 (490562606333122) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 46 1 (2673078227626887) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 47 1 (290798905786631) from by decide +kernel)
      (show Tick cache rate shape 324 48 1 (3904596738721601) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 49 1 (-566691497672384) from by decide +kernel)
      (show Tick cache rate shape 324 50 1 (13470886771006032) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 51 1 (-3786282140585962) from by decide +kernel)
      (show Tick cache rate shape 324 52 1 (283580486089429) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 53 1 (71687008155569821) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 54 1 (205632181175437599) from by decide +kernel)
      (show Tick cache rate shape 324 55 1 (17108339385607) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 56 1 (-1976531595684600965) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 57 1 (8690600402952915422) from by decide +kernel)
      (show Tick cache rate shape 324 58 1 (-1061347226407453) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 59 1 (7327395582852450354) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 60 1 (129743775957267277946) from by decide +kernel)
      (show Tick cache rate shape 324 61 1 (30486737709310016) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 62 1 (95609370029005354382) from by decide +kernel)
      (show Tick cache rate shape 324 63 1 (-175112428440533654553) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 64 1 (-459483505033562660) from by decide +kernel)
      (show Tick cache rate shape 324 65 1 (75947573259875030326) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 66 1 (-396993036948179175293) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 67 1 (2965117272864014851) from by decide +kernel)
      (show Tick cache rate shape 324 68 1 (-252915843683508926899) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 69 1 (279079004589388990273) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 70 1 (2397053853395363211) from by decide +kernel)
      (show Tick cache rate shape 324 71 1 (112021409042457018904) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 72 1 (394560510068800286364) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 73 1 (557649224319178952) from by decide +kernel)
      (show Tick cache rate shape 324 74 1 (145301264283706405694) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 75 1 (-1511444064852145347735) from by decide +kernel)
      (show Tick cache rate shape 324 76 1 (-5260500562510171503) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 77 1 (-349300438063374668536) from by decide +kernel)
      (show Tick cache rate shape 324 78 1 (-841638739833988862351) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 79 1 (2241166509373876718) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 80 1 (92730309096544187775) from by decide +kernel)
      (show Tick cache rate shape 324 81 1 (76112303274882395382) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 82 1 (-13539638872986636559) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 83 1 (2774791793411138119) from by decide +kernel)
      (show Tick cache rate shape 324 84 1 (661448677976446525474) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 85 1 (-839526452539013872) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 86 1 (22493034238551848477) from by decide +kernel)
      (show Tick cache rate shape 324 87 1 (-1035055163347329408292) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 88 1 (7117648744221904356) from by decide +kernel)
      (show Tick cache rate shape 324 89 1 (365642986601080375668) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 90 1 (1572024278410900636067) from by decide +kernel)
      (show Tick cache rate shape 324 91 1 (270035599675850301) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 92 1 (-14607143673159209854) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 93 1 (-534771629737052865940) from by decide +kernel)
      (show Tick cache rate shape 324 94 1 (101004529337066426) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 95 1 (-383514739883359331724) from by decide +kernel)
      (show Tick cache rate shape 324 96 1 (1080065146459830143946) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 97 1 (-423742590960331301) from by decide +kernel)
      (show Tick cache rate shape 324 98 1 (59301468631057509364) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 99 1 (1689968768119818728951) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 100 1 (11664938207483384171) from by decide +kernel)
      (show Tick cache rate shape 324 101 1 (-227750801246622947210) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 102 1 (1608113116793495668929) from by decide +kernel)
      (show Tick cache rate shape 324 103 1 (-13057376792947565128) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 104 1 (557327707396915247863) from by decide +kernel)
      (show Tick cache rate shape 324 105 1 (216362137813248674543) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 106 1 (2330393042705074245) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 107 1 (272341333503725816197) from by decide +kernel)
      (show Tick cache rate shape 324 108 1 (449516606523040460654) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 109 1 (3283487682970099687) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 110 1 (-418090946847796787411) from by decide +kernel)
      (show Tick cache rate shape 324 111 1 (559645242329320440412) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 112 1 (49524175020899066) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 113 1 (22127415181844305696) from by decide +kernel)
      (show Tick cache rate shape 324 114 1 (-190920069337071540025) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 115 1 (414213182826779352) from by decide +kernel)
      (show Tick cache rate shape 324 116 1 (-96063004698054541966) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 117 1 (-338932679411976431869) from by decide +kernel)
      (show Tick cache rate shape 324 118 1 (74652119754931328) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 119 1 (195532803571045338835) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 120 1 (-1555509832372363309422) from by decide +kernel)
      (show Tick cache rate shape 324 121 1 (2932964381732582617) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 122 1 (-243763134760396386) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 123 1 (-1268662042263517879947) from by decide +kernel)
      (show Tick cache rate shape 324 124 1 (4842161823451298001) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 125 1 (-4303341885482152671) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 126 1 (-705009250640747045910) from by decide +kernel)
      (show Tick cache rate shape 324 127 1 (-2422093149375757964) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 128 1 (-696087475750701254524) from by decide +kernel)
      (show Tick cache rate shape 324 129 1 (756668340506259556348) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 130 1 (-7088540113950991844) from by decide +kernel)
      (show Tick cache rate shape 324 131 1 (242576413283764477994) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 132 1 (-3019617719617829915418) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 133 1 (-342180800375604823) from by decide +kernel)
      (show Tick cache rate shape 324 134 1 (-15519132766279461868) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 135 1 (1028146051972048239599) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 136 1 (-825025311670817125) from by decide +kernel)
      (show Tick cache rate shape 324 137 1 (123273415423619818513) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 138 1 (449523690437815221498) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 139 1 (-180158568408722018) from by decide +kernel)
      (show Tick cache rate shape 324 140 1 (581892178760260886240) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 141 1 (789428063819283250216) from by decide +kernel)
      (show Tick cache rate shape 324 142 1 (2876745717736808046) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 143 1 (-570285975440116203611) from by decide +kernel)
      (show Tick cache rate shape 324 144 1 (-1675151627307876023371) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 145 1 (-215838884604088199) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 146 1 (23102522640569900181) from by decide +kernel)
      (show Tick cache rate shape 324 147 1 (569224127452697625575) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 148 1 (491955681567332598) from by decide +kernel)
      (show Tick cache rate shape 324 149 1 (-128527324741076341402) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 150 1 (-898446491844729577448) from by decide +kernel)
      (show Tick cache rate shape 324 151 1 (-19672977206885060) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 152 1 (5278725678232220261) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 153 1 (298841407551713539333) from by decide +kernel)
      (show Tick cache rate shape 324 154 1 (-23976846590821409) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 155 1 (7181846079792390688) from by decide +kernel)
      (show Tick cache rate shape 324 156 1 (-11673377503172831017) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 157 1 (-2400980857496873) from by decide +kernel)
      (show Tick cache rate shape 324 158 1 (181388676775142301854) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 159 1 (239509789850292871417) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 160 1 (151104321370175452) from by decide +kernel)
      (show Tick cache rate shape 324 161 1 (2431312496687406858) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 162 1 (513114431728251602013) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 163 1 (509624291485923780) from by decide +kernel)
      (show Tick cache rate shape 324 164 1 (355035864041086851) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 165 1 (277943234332922877022) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 166 1 (451862513960637426) from by decide +kernel)
      (show Tick cache rate shape 324 167 1 (-3441993960030308141) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 168 1 (-616286911088048128889) from by decide +kernel)
      (show Tick cache rate shape 324 169 1 (-1062044352148109891) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 170 1 (4215269328038983242) from by decide +kernel)
      (show Tick cache rate shape 324 171 1 (1317856334505631735825) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 172 1 (73779429611947944) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 173 1 (-207908247931223174) from by decide +kernel)
      (show Tick cache rate shape 324 174 1 (-450279954668355030341) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 175 1 (-190529975823574971) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 176 1 (-477592674925263976333) from by decide +kernel)
      (show Tick cache rate shape 324 177 1 (-594768408741087797019) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 178 1 (-621966328926037407) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 179 1 (463033140614941954955) from by decide +kernel)
      (show Tick cache rate shape 324 180 1 (1235877520430665141642) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 181 1 (56031729958555314) from by decide +kernel)
      (show Tick cache rate shape 324 182 1 (-21229590860048227763) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 183 1 (-412384519575707208638) from by decide +kernel)
      (show Tick cache rate shape 324 184 1 (-106939133909013116) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 185 1 (-9426416146276163160) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 186 1 (14084770777842304444) from by decide +kernel)
      (show Tick cache rate shape 324 187 1 (4411471610637189) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 324 188 1 (314869236641664724641) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 189 1 (352368939749710888737) from by decide +kernel)
      (show Tick cache rate shape 324 190 1 (639228726654430342) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 191 1 (-612018367457845436261) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 192 1 (-1476939075640766989389) from by decide +kernel)
      (show Tick cache rate shape 324 193 1 (-124153202205688703) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 194 1 (27384981101396510728) from by decide +kernel)
      (show Tick cache rate shape 324 195 1 (496392700624657051501) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 196 1 (223167869897998825) from by decide +kernel)
      (show Tick cache rate shape 324 197 1 (9090830255344064377) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 198 1 (-31013739991718306106) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 199 1 (938505067477801) from by decide +kernel)
      (show Tick cache rate shape 324 200 1 (299049241249521976544) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 201 1 (1569072296668953596131) from by decide +kernel)
      (show Tick cache rate shape 324 202 1 (177546338386212301) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 203 1 (-25088014909277850918) from by decide +kernel)
      (show Tick cache rate shape 324 204 1 (-1066228926521512986818) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 205 1 (-91279130435494622) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 324 206 1 (-432553044188777779) from by decide +kernel)
      (show Tick cache rate shape 324 207 1 (10735588928687489993) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 324 208 1 (420712012116787) from by decide +kernel)
      (show Tick cache rate shape 324 209 1 (1372837212690555385) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 324 210 1 (182720345296965776080) from by decide +kernel)
      (show Tick cache rate shape 324 211 1 (31792589164943122) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 0 15 40)) 0) y r) := by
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
  exact palm_orders (k:=1) (first:=46421) (stop:=95639) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=24576) (stop:=95639) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=72362) (stop:=95639) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 0 15).1/Imin ≤ (229315416929:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=229315416929) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 15).2/Imin ≤ (59379253693:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=59379253693) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R15
