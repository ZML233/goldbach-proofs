import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R11Prep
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

Complete the gate calculation and sum the certified price bounds for row 11.
-/

namespace Outer186.R11
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7618 51 112 (fun j => if j=0 then 66901 else if j=1 then 30037 else if j=2 then 35498 else 0) Lines0U112.read (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,35498,60141),source1⟩,
  ⟨(2,30037,65602),source2⟩,
  ⟨(3,65535,30104),source3⟩])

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
      (show Tick cache rr shape 266 212 4 (-164015415770) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 266 216 4 (-1323680194570) from by decide +kernel)
      (show Tick cache rr shape 266 220 4 (-3627049860566) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 224 4 (7133358178235) from by decide +kernel)
      (show Tick cache rr shape 266 228 4 (992123796125) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 266 232 4 (55708502137) from by decide +kernel)
      (show Tick cache rr shape 266 236 4 (-3536834805495) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 240 4 (103925237539) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 266 244 4 (-140807210743) from by decide +kernel)
      (show Tick cache rr shape 266 248 4 (-16220800048) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 252 4 (22152338173) from by decide +kernel)
      (show Tick cache rr shape 266 256 4 (-178882055802) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 266 260 4 (635866262994) from by decide +kernel)
      (show Tick cache rr shape 266 264 1 (58215435949) from by decide +kernel)))))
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
      (show Tick cache rate shape 329 0 1 (79816870497301289831) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 1 1 (7830123488616793667) from by decide +kernel)
      (show Tick cache rate shape 329 2 1 (1802160581487364034) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 3 1 (-8570719096737092540) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 4 1 (188724875015308749) from by decide +kernel)
      (show Tick cache rate shape 329 5 1 (-1734429200336816813) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 6 1 (277477210104006563) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 7 1 (120565690811367930) from by decide +kernel)
      (show Tick cache rate shape 329 8 1 (11598624705142340) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 9 1 (-104094280148244600) from by decide +kernel)
      (show Tick cache rate shape 329 10 1 (-488455415042112562) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 11 1 (691132648471727421) from by decide +kernel)
      (show Tick cache rate shape 329 12 1 (-1674008296142375654) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 13 1 (4348837406989528968) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 14 1 (-2903805452022815620) from by decide +kernel)
      (show Tick cache rate shape 329 15 1 (-9994860509387172) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 16 1 (-85069416036191720) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 17 1 (-185044407646468629) from by decide +kernel)
      (show Tick cache rate shape 329 18 1 (430696685920561268) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 19 1 (10897320012410847) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 20 1 (283760401676892212) from by decide +kernel)
      (show Tick cache rate shape 329 21 1 (-237046602448654603) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 22 1 (-228780335630067487) from by decide +kernel)
      (show Tick cache rate shape 329 23 1 (59071980047339938) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 24 1 (263153353713045304) from by decide +kernel)
      (show Tick cache rate shape 329 25 1 (-180456375693749193) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 26 1 (-9730827923129365) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 27 1 (-38286356584020217) from by decide +kernel)
      (show Tick cache rate shape 329 28 1 (24121611972517424) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 29 1 (46179127454768816) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 30 1 (176662411933346352) from by decide +kernel)
      (show Tick cache rate shape 329 31 1 (-83425105103886785) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 32 1 (2565593567393393) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 33 1 (18842936171068425) from by decide +kernel)
      (show Tick cache rate shape 329 34 1 (40188463782789078) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 35 1 (-50377760001394189) from by decide +kernel)
      (show Tick cache rate shape 329 36 1 (18609051374069703) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 37 1 (-5667309265042334) from by decide +kernel)
      (show Tick cache rate shape 329 38 1 (-20503264350798621) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 39 1 (-276667849260066606) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 40 1 (105600705082291549) from by decide +kernel)
      (show Tick cache rate shape 329 41 1 (45599461165641698) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 42 1 (-15747949203896900) from by decide +kernel)
      (show Tick cache rate shape 329 43 1 (-30019706945878680) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 44 1 (-114517254398514170) from by decide +kernel)
      (show Tick cache rate shape 329 45 1 (5396051621835040) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 46 1 (18678077600074823) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 47 1 (3137876414410176) from by decide +kernel)
      (show Tick cache rate shape 329 48 1 (33052990937149676) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 49 1 (-6001405305769685) from by decide +kernel)
      (show Tick cache rate shape 329 50 1 (89563132538369261) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 51 1 (-31452966041953144) from by decide +kernel)
      (show Tick cache rate shape 329 52 1 (2933957166050073) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 53 1 (238541319823067687) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 54 1 (257718358431196544) from by decide +kernel)
      (show Tick cache rate shape 329 55 1 (80038666131091) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 56 1 (-6813367250189067292) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 57 1 (-9070265805850688776) from by decide +kernel)
      (show Tick cache rate shape 329 58 1 (-4353839750416091) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 59 1 (44620490598920798392) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 60 1 (85187130934724626858) from by decide +kernel)
      (show Tick cache rate shape 329 61 1 (114852749496148575) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 62 1 (101573153356287876955) from by decide +kernel)
      (show Tick cache rate shape 329 63 1 (52131415092928015765) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 64 1 (-1656294202433360296) from by decide +kernel)
      (show Tick cache rate shape 329 65 1 (-119005877466464271764) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 66 1 (-241952600756665664481) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 67 1 (10435165099335923961) from by decide +kernel)
      (show Tick cache rate shape 329 68 1 (-140363301689184421239) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 69 1 (-49976096781910774941) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 70 1 (5978445481721121543) from by decide +kernel)
      (show Tick cache rate shape 329 71 1 (142713330160932649199) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 72 1 (193410345607977736707) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 73 1 (1131792208575985640) from by decide +kernel)
      (show Tick cache rate shape 329 74 1 (-125902781952266272768) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 75 1 (-400707009177898152909) from by decide +kernel)
      (show Tick cache rate shape 329 76 1 (-12072431330164111978) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 77 1 (-410677663061517551376) from by decide +kernel)
      (show Tick cache rate shape 329 78 1 (-510654060913481367339) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 79 1 (5123619898577999968) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 80 1 (406836402765231991976) from by decide +kernel)
      (show Tick cache rate shape 329 81 1 (493897136739611839825) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 82 1 (-42100211466365734380) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 83 1 (92656112878042456612) from by decide +kernel)
      (show Tick cache rate shape 329 84 1 (215706776957465933909) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 85 1 (-1922658319188921221) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 86 1 (-236157835860027695501) from by decide +kernel)
      (show Tick cache rate shape 329 87 1 (-449487780587987756872) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 88 1 (22550449031199673118) from by decide +kernel)
      (show Tick cache rate shape 329 89 1 (491382016894811605783) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 90 1 (692296225309085050478) from by decide +kernel)
      (show Tick cache rate shape 329 91 1 (317514070142266772) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 92 1 (-33166367432192382073) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 93 1 (-120130150836977361783) from by decide +kernel)
      (show Tick cache rate shape 329 94 1 (309691744875826043) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 95 1 (-147075108713170371598) from by decide +kernel)
      (show Tick cache rate shape 329 96 1 (177692950668323292355) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 97 1 (-2436453276334967396) from by decide +kernel)
      (show Tick cache rate shape 329 98 1 (14664065295838046163) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 99 1 (199555611920859539889) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 100 1 (31707342559582037577) from by decide +kernel)
      (show Tick cache rate shape 329 101 1 (176939013811256368080) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 102 1 (523411879002376615035) from by decide +kernel)
      (show Tick cache rate shape 329 103 1 (-38283470750962798669) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 104 1 (481876393462902240123) from by decide +kernel)
      (show Tick cache rate shape 329 105 1 (413714842068733607315) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 106 1 (8932867547910460887) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 107 1 (295798289710830456529) from by decide +kernel)
      (show Tick cache rate shape 329 108 1 (337858448896031983999) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 109 1 (10045105724302665972) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 110 1 (-245200252524265882526) from by decide +kernel)
      (show Tick cache rate shape 329 111 1 (-90002252809777774365) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 112 1 (-2005509897831503549) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 113 1 (7143643250172379400) from by decide +kernel)
      (show Tick cache rate shape 329 114 1 (7724050042401349605) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 115 1 (2080501212766287575) from by decide +kernel)
      (show Tick cache rate shape 329 116 1 (-234284294996449555172) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 117 1 (-328768870651298100019) from by decide +kernel)
      (show Tick cache rate shape 329 118 1 (322397213541285926) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 119 1 (-185583317620521793634) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 120 1 (-591353971913031949241) from by decide +kernel)
      (show Tick cache rate shape 329 121 1 (10549590959053660044) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 122 1 (-57825374704967885055) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 123 1 (-234372249741068206506) from by decide +kernel)
      (show Tick cache rate shape 329 124 1 (14603400033052495048) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 125 1 (-131361075149260910689) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 126 1 (-282434849423812633993) from by decide +kernel)
      (show Tick cache rate shape 329 127 1 (-7720594215938570268) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 128 1 (-376411885408723670866) from by decide +kernel)
      (show Tick cache rate shape 329 129 1 (-87358651785038400519) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 130 1 (-24542995375569476354) from by decide +kernel)
      (show Tick cache rate shape 329 131 1 (-213429034216864985551) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 132 1 (-718420458383247910192) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 133 1 (2914549923563606284) from by decide +kernel)
      (show Tick cache rate shape 329 134 1 (26232833104200683636) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 135 1 (135641071922895357041) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 136 1 (-3717056092147513338) from by decide +kernel)
      (show Tick cache rate shape 329 137 1 (252710039291171370519) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 138 1 (336528518520222215175) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 139 1 (-688862302424706097) from by decide +kernel)
      (show Tick cache rate shape 329 140 1 (637630634927337306110) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 141 1 (688320369542508934691) from by decide +kernel)
      (show Tick cache rate shape 329 142 1 (10198201629961706584) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 143 1 (-707299821623238254446) from by decide +kernel)
      (show Tick cache rate shape 329 144 1 (-913604660597686223609) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 145 1 (-2812893768797669288) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 146 1 (46243402705879940703) from by decide +kernel)
      (show Tick cache rate shape 329 147 1 (156090531042777730429) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 148 1 (2296943822981568173) from by decide +kernel)
      (show Tick cache rate shape 329 149 1 (-288645484583614892528) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 150 1 (-453004590945398147957) from by decide +kernel)
      (show Tick cache rate shape 329 151 1 (60456293570607936) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 152 1 (16126038947003806904) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 153 1 (72968140598518208861) from by decide +kernel)
      (show Tick cache rate shape 329 154 1 (-118060763741206860) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 155 1 (15510667914391059851) from by decide +kernel)
      (show Tick cache rate shape 329 156 1 (16444400418657963865) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 157 1 (-9493814726100637) from by decide +kernel)
      (show Tick cache rate shape 329 158 1 (265121157991202416167) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 159 1 (294666184473389283771) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 160 1 (712011733593408642) from by decide +kernel)
      (show Tick cache rate shape 329 161 1 (108120710098943609120) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 162 1 (244331346887952347679) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 163 1 (2020228345360908284) from by decide +kernel)
      (show Tick cache rate shape 329 164 1 (18931896213270098815) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 165 1 (62847520591214066645) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 166 1 (1502007883746436710) from by decide +kernel)
      (show Tick cache rate shape 329 167 1 (-129989641201336208589) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 168 1 (-279382315045648777422) from by decide +kernel)
      (show Tick cache rate shape 329 169 1 (-3935019361055859623) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 170 1 (157887271257871100616) from by decide +kernel)
      (show Tick cache rate shape 329 171 1 (385803571007731027150) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 172 1 (1155955383106738035) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 173 1 (-16213387224886142648) from by decide +kernel)
      (show Tick cache rate shape 329 174 1 (-72455575126948280662) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 175 1 (-937851197307184637) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 176 1 (-608612279078077637538) from by decide +kernel)
      (show Tick cache rate shape 329 177 1 (-643114144061260868604) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 178 1 (-2718829318719192218) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 179 1 (651226661151733820357) from by decide +kernel)
      (show Tick cache rate shape 329 180 1 (825017529097960218544) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 181 1 (800510207142026642) from by decide +kernel)
      (show Tick cache rate shape 329 182 1 (-34219140645878082216) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 183 1 (-131377235093508424116) from by decide +kernel)
      (show Tick cache rate shape 329 184 1 (-620928612404982235) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 185 1 (-17780706343007900646) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 186 1 (-17944896781890000911) from by decide +kernel)
      (show Tick cache rate shape 329 187 1 (16063773677811892) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 329 188 1 (354180371871221019888) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 189 1 (360078658375056853876) from by decide +kernel)
      (show Tick cache rate shape 329 190 1 (2618303348676029124) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 191 1 (-764117254571886878870) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 192 1 (-932557757531056438282) from by decide +kernel)
      (show Tick cache rate shape 329 193 1 (-1557575667842046271) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 194 1 (42135319020010499725) from by decide +kernel)
      (show Tick cache rate shape 329 195 1 (151254604015689125971) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 196 1 (1207112504496948280) from by decide +kernel)
      (show Tick cache rate shape 329 197 1 (18443963606429917392) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 198 1 (21841302754959534167) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 199 1 (1469783489265583) from by decide +kernel)
      (show Tick cache rate shape 329 200 1 (423621442505591062233) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 201 1 (620639289290572217810) from by decide +kernel)
      (show Tick cache rate shape 329 202 1 (775965554572722478) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 203 1 (-55997691188411307583) from by decide +kernel)
      (show Tick cache rate shape 329 204 1 (-214855832292207470000) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 205 1 (-653038887298369479) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 329 206 1 (-767642663923361101) from by decide +kernel)
      (show Tick cache rate shape 329 207 1 (-3042207794975420230) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 329 208 1 (1703861914593908) from by decide +kernel)
      (show Tick cache rate shape 329 209 1 (3911698336007991315) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 329 210 1 (21451785903822696030) from by decide +kernel)
      (show Tick cache rate shape 329 211 1 (196879529606944496) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 0 11 40)) 0) y r) := by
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
  exact palm_orders (k:=1) (first:=35498) (stop:=95639) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=30037) (stop:=95639) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=66901) (stop:=95639) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 0 11).1/Imin ≤ (4616001082128:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=4616001082128) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 11).2/Imin ≤ (1627937050440:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=1627937050440) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R11
