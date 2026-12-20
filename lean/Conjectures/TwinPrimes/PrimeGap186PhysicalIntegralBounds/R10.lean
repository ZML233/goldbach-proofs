import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R10PrepCore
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

Complete the gate calculation and sum the certified price bounds for row 10.
-/

namespace Outer186.R10
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7618 49 113 (fun j => if j=0 then 65536 else if j=1 then 31402 else if j=2 then 32768 else 0) (linesOf table 0 113) (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,32768,62871),source1⟩,
  ⟨(2,31402,64237),source2⟩,
  ⟨(3,64170,31469),source3⟩])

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
      (show Tick cache rr shape 266 212 4 (-328026583404) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 266 216 4 (-2212367692863) from by decide +kernel)
      (show Tick cache rr shape 266 220 4 (-6719531438402) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 224 4 (13026584895511) from by decide +kernel)
      (show Tick cache rr shape 266 228 4 (1624105924329) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 266 232 4 (269013826912) from by decide +kernel)
      (show Tick cache rr shape 266 236 4 (-6572302536544) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 240 4 (265038637554) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 266 244 4 (-260118729492) from by decide +kernel)
      (show Tick cache rr shape 266 248 4 (-28166700488) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 252 4 (17949660782) from by decide +kernel)
      (show Tick cache rr shape 266 256 4 (-304614849151) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 266 260 4 (1146124337786) from by decide +kernel)
      (show Tick cache rr shape 266 264 1 (101191130186) from by decide +kernel)))))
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
      (show Tick cache rate shape 330 0 1 (74852397005610282087) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 1 1 (11434518505659660752) from by decide +kernel)
      (show Tick cache rate shape 330 2 1 (2081916413304314246) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 3 1 (-9080469208908292547) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 4 1 (237900702111496120) from by decide +kernel)
      (show Tick cache rate shape 330 5 1 (-2389015390309426970) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 6 1 (306353826988180114) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 7 1 (174785571346564123) from by decide +kernel)
      (show Tick cache rate shape 330 8 1 (19012157686679348) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 9 1 (-162737641694922795) from by decide +kernel)
      (show Tick cache rate shape 330 10 1 (-666544722953199094) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 11 1 (1105462992275170880) from by decide +kernel)
      (show Tick cache rate shape 330 12 1 (-2006535067425262956) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 13 1 (4969915913139072315) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 14 1 (-3501930992941516766) from by decide +kernel)
      (show Tick cache rate shape 330 15 1 (-16925309985407102) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 16 1 (-129130282446402235) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 17 1 (-237147051662892080) from by decide +kernel)
      (show Tick cache rate shape 330 18 1 (618177161368942736) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 19 1 (18245600080761933) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 20 1 (422699223525149015) from by decide +kernel)
      (show Tick cache rate shape 330 21 1 (-371031846718433787) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 22 1 (-272442540290676247) from by decide +kernel)
      (show Tick cache rate shape 330 23 1 (93842680311596992) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 24 1 (371029193055040559) from by decide +kernel)
      (show Tick cache rate shape 330 25 1 (-315006996950834224) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 26 1 (-16226018361887175) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 27 1 (-56723405833034573) from by decide +kernel)
      (show Tick cache rate shape 330 28 1 (43876209152987234) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 29 1 (74432397255295406) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 30 1 (255207375962349887) from by decide +kernel)
      (show Tick cache rate shape 330 31 1 (-125066419003060915) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 32 1 (4462785435714545) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 33 1 (29791704502240237) from by decide +kernel)
      (show Tick cache rate shape 330 34 1 (57683155070172505) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 35 1 (-80289803963283040) from by decide +kernel)
      (show Tick cache rate shape 330 36 1 (30390816665916631) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 37 1 (-9743458706269544) from by decide +kernel)
      (show Tick cache rate shape 330 38 1 (-32051090332293219) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 39 1 (-418424088486043437) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 40 1 (163741098604225949) from by decide +kernel)
      (show Tick cache rate shape 330 41 1 (72327635945281029) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 42 1 (-25632992979570830) from by decide +kernel)
      (show Tick cache rate shape 330 43 1 (-48948889504688426) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 44 1 (-169809397495343412) from by decide +kernel)
      (show Tick cache rate shape 330 45 1 (9215903583366505) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 46 1 (29042411754538872) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 47 1 (5332057216667302) from by decide +kernel)
      (show Tick cache rate shape 330 48 1 (53278523158264827) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 49 1 (-10129840345550001) from by decide +kernel)
      (show Tick cache rate shape 330 50 1 (136951856524020118) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 51 1 (-50363458777845729) from by decide +kernel)
      (show Tick cache rate shape 330 52 1 (4915221514977281) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 53 1 (282217672761766123) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 54 1 (292725707044903781) from by decide +kernel)
      (show Tick cache rate shape 330 55 1 (110648722744649) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 56 1 (-7930523210691726126) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 57 1 (-8544025928211438529) from by decide +kernel)
      (show Tick cache rate shape 330 58 1 (-5806859267323179) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 59 1 (53605979621299687143) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 60 1 (61909959844836519347) from by decide +kernel)
      (show Tick cache rate shape 330 61 1 (149838680022962847) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 62 1 (84859247269134270390) from by decide +kernel)
      (show Tick cache rate shape 330 63 1 (76059757568306719779) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 64 1 (-2139327177567542099) from by decide +kernel)
      (show Tick cache rate shape 330 65 1 (-135298899126969616761) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 66 1 (-158279922904048720917) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 67 1 (13396364641065122371) from by decide +kernel)
      (show Tick cache rate shape 330 68 1 (-97063556956359985506) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 69 1 (-81745351783174045565) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 70 1 (6957154903368096612) from by decide +kernel)
      (show Tick cache rate shape 330 71 1 (121563847385203283406) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 72 1 (129195952480805061469) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 73 1 (1262232038123144381) from by decide +kernel)
      (show Tick cache rate shape 330 74 1 (-154913959895896661000) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 75 1 (-198370678238839039564) from by decide +kernel)
      (show Tick cache rate shape 330 76 1 (-13765967735771437474) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 77 1 (-339620437758541405901) from by decide +kernel)
      (show Tick cache rate shape 330 78 1 (-354558604254085679876) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 79 1 (5779541872591876026) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 80 1 (375247933955383867143) from by decide +kernel)
      (show Tick cache rate shape 330 81 1 (393242898457026984195) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 82 1 (-52253698989081954437) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 83 1 (95511695852596960686) from by decide +kernel)
      (show Tick cache rate shape 330 84 1 (114348348574855719404) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 85 1 (-2166899833936403527) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 86 1 (-240241812378380096174) from by decide +kernel)
      (show Tick cache rate shape 330 87 1 (-275791646908934068487) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 88 1 (28040164152743771205) from by decide +kernel)
      (show Tick cache rate shape 330 89 1 (429799399944932093707) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 90 1 (460265363023825550190) from by decide +kernel)
      (show Tick cache rate shape 330 91 1 (323407683806736261) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 92 1 (-40489680911449361641) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 93 1 (-53338521060211356433) from by decide +kernel)
      (show Tick cache rate shape 330 94 1 (355946280029542539) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 95 1 (-60273190268598085186) from by decide +kernel)
      (show Tick cache rate shape 330 96 1 (-1107035102691361256) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 97 1 (-3461813860993845775) from by decide +kernel)
      (show Tick cache rate shape 330 98 1 (35690958628523978739) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 99 1 (61766847093036577807) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 100 1 (37900497675553830859) from by decide +kernel)
      (show Tick cache rate shape 330 101 1 (212502787411722851835) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 102 1 (268023359578603671262) from by decide +kernel)
      (show Tick cache rate shape 330 103 1 (-46572781459607163989) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 104 1 (400841245199360488610) from by decide +kernel)
      (show Tick cache rate shape 330 105 1 (387537535914863804341) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 106 1 (11709144181697411469) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 107 1 (237603365167990131053) from by decide +kernel)
      (show Tick cache rate shape 330 108 1 (243742834696371334056) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 109 1 (12331260391384598796) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 110 1 (-173687172266029752987) from by decide +kernel)
      (show Tick cache rate shape 330 111 1 (-147119731909667285374) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 112 1 (-3199554304717954218) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 113 1 (8124916852233692006) from by decide +kernel)
      (show Tick cache rate shape 330 114 1 (9116150720871835062) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 115 1 (2845156298493819987) from by decide +kernel)
      (show Tick cache rate shape 330 116 1 (-246442914591703910297) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 117 1 (-265616767252735964043) from by decide +kernel)
      (show Tick cache rate shape 330 118 1 (435298982162847088) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 119 1 (-250065029327948054146) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 120 1 (-321751155998549890137) from by decide +kernel)
      (show Tick cache rate shape 330 121 1 (13589666721046577218) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 122 1 (-73750571095661775223) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 123 1 (-99476334499203169072) from by decide +kernel)
      (show Tick cache rate shape 330 124 1 (17907506444082451141) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 125 1 (-131668186832331374050) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 126 1 (-155068131483242321724) from by decide +kernel)
      (show Tick cache rate shape 330 127 1 (-9579788703522846098) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 128 1 (-252436048943375546420) from by decide +kernel)
      (show Tick cache rate shape 330 129 1 (-202102415771454169886) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 130 1 (-31248573170392665917) from by decide +kernel)
      (show Tick cache rate shape 330 131 1 (-272375332177282088950) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 132 1 (-352737981273900131050) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 133 1 (4728353628719606982) from by decide +kernel)
      (show Tick cache rate shape 330 134 1 (35994155402609556118) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 135 1 (51070144470887279278) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 136 1 (-4925357204668858262) from by decide +kernel)
      (show Tick cache rate shape 330 137 1 (252879212123253713576) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 138 1 (268930942667053400190) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 139 1 (-902522185163833190) from by decide +kernel)
      (show Tick cache rate shape 330 140 1 (531447492736314264396) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 141 1 (538944619174485222249) from by decide +kernel)
      (show Tick cache rate shape 330 142 1 (13030318459872770178) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 143 1 (-600520663029668721857) from by decide +kernel)
      (show Tick cache rate shape 330 144 1 (-631600676249553730143) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 145 1 (-4140737123453390637) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 146 1 (55066075220759337145) from by decide +kernel)
      (show Tick cache rate shape 330 147 1 (71496325410648405232) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 148 1 (3072834280413972040) from by decide +kernel)
      (show Tick cache rate shape 330 149 1 (-292460293854867488371) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 150 1 (-321582017843148008925) from by decide +kernel)
      (show Tick cache rate shape 330 151 1 (112231219169151703) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 152 1 (23756498449495601539) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 153 1 (33035854830624354001) from by decide +kernel)
      (show Tick cache rate shape 330 154 1 (-159869619368346331) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 155 1 (16280926149008807877) from by decide +kernel)
      (show Tick cache rate shape 330 156 1 (16662749410669264900) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 157 1 (-12405144138397106) from by decide +kernel)
      (show Tick cache rate shape 330 158 1 (250904921607377574679) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 159 1 (256706276986222042403) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 160 1 (987009809896361619) from by decide +kernel)
      (show Tick cache rate shape 330 161 1 (120194488518021762907) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 162 1 (143607965420358365411) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 163 1 (2662573455544034410) from by decide +kernel)
      (show Tick cache rate shape 330 164 1 (21767849117186532444) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 165 1 (28084793086617803655) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 166 1 (1884785378918704392) from by decide +kernel)
      (show Tick cache rate shape 330 167 1 (-137967534603061637218) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 168 1 (-162857339096215047168) from by decide +kernel)
      (show Tick cache rate shape 330 169 1 (-5084968440783235766) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 170 1 (167954337313917551855) from by decide +kernel)
      (show Tick cache rate shape 330 171 1 (203068885497762259767) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 172 1 (1725360023718540067) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 173 1 (-20707320130834363333) from by decide +kernel)
      (show Tick cache rate shape 330 174 1 (-28430804575086622631) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 175 1 (-1270302609745480830) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 176 1 (-549632354828730644741) from by decide +kernel)
      (show Tick cache rate shape 330 177 1 (-555606443818052789560) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 178 1 (-3687966684016811067) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 179 1 (597927898376931137184) from by decide +kernel)
      (show Tick cache rate shape 330 180 1 (627203621771678751595) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 181 1 (1242639908327600322) from by decide +kernel)
      (show Tick cache rate shape 330 182 1 (-46734059453952217112) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 183 1 (-62715380349883593809) from by decide +kernel)
      (show Tick cache rate shape 330 184 1 (-882573203587326694) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 185 1 (-17815036373071512108) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 186 1 (-18020757873627909222) from by decide +kernel)
      (show Tick cache rate shape 330 187 1 (20594849821316148) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 188 1 (306443523817598372110) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 189 1 (306942840636105859982) from by decide +kernel)
      (show Tick cache rate shape 330 190 1 (3482625831975970047) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 191 1 (-672822743973275327178) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 192 1 (-699516647507564010929) from by decide +kernel)
      (show Tick cache rate shape 330 193 1 (-2363201009035546811) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 194 1 (54548009293969736162) from by decide +kernel)
      (show Tick cache rate shape 330 195 1 (72023705542028221335) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 196 1 (1680948936540034791) from by decide +kernel)
      (show Tick cache rate shape 330 197 1 (18657202163208683924) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 198 1 (19501654016428624003) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 199 1 (1721741787703640) from by decide +kernel)
      (show Tick cache rate shape 330 200 1 (380504581596161454757) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 201 1 (410615812652063018528) from by decide +kernel)
      (show Tick cache rate shape 330 202 1 (1086533379781621521) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 203 1 (-70896931153895096284) from by decide +kernel)
      (show Tick cache rate shape 330 204 1 (-94517780032062179072) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 205 1 (-958820233537486610) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 206 1 (-1200427205400472189) from by decide +kernel)
      (show Tick cache rate shape 330 207 1 (-1646243575249263644) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 208 1 (2094984433222031) from by decide +kernel)
      (show Tick cache rate shape 330 209 1 (5337305385529187154) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 210 1 (7637087034872416021) from by decide +kernel)
      (show Tick cache rate shape 330 211 1 (280790429870434029) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 0 10 40)) 0) y r) := by
  rw [rate,saved_eq]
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
  exact palm_orders (k:=1) (first:=32768) (stop:=95639) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=31402) (stop:=95639) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=65536) (stop:=95639) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 0 10).1/Imin ≤ (8286469691008:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=8286469691008) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 10).2/Imin ≤ (3147682021553:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=3147682021553) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R10
