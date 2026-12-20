import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R64Weight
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

Complete the gate calculation and sum the certified price bounds for row 49.
-/

namespace Outer186.R49
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 64495 else if j=1 then 21614 else if j=2 then 41956 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,41956,56308),source1⟩,
  ⟨(2,21614,76650),source2⟩,
  ⟨(3,63570,34694),source3⟩])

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

def mask39 : ℕ := 0x5555555555ffe8040200000000000001
def view39 := Cursor.run 7782 inputs loc39.val (Cursor.chunkAt tape 39)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache39 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 39) 128 0xaaa0000000000000000000 (Cursor.keep mask39 view39)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc40 := Cursor.node loc39 mask39 (Cursor.expandLink cache39) (by decide +kernel)

def mask40 : ℕ := 0x2a8547e3f1f8000080140e7604b60f6
def view40 := Cursor.run 7782 inputs loc40.val (Cursor.chunkAt tape 40)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache40 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 40) 128 0x2a150a80000000002120012052 (Cursor.keep mask40 view40)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc41 := Cursor.node loc40 mask40 (Cursor.expandLink cache40) (by decide +kernel)

def mask41 : ℕ := 0x1b3004020000000000000002aaaaffff
def view41 := Cursor.run 7782 inputs loc41.val (Cursor.chunkAt tape 41)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache41 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 41) 128 0x9100000000000000000000000002aaa (Cursor.keep mask41 view41)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc42 := Cursor.node loc41 mask41 (Cursor.expandLink cache41) (by decide +kernel)

def mask42 : ℕ := 0x5faa055a16055555ffa0408000000001
def view42 := Cursor.run 7782 inputs loc42.val (Cursor.chunkAt tape 42)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache42 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 42) 128 0xa80000802000000aa80000000000000 (Cursor.keep mask42 view42)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc43 := Cursor.node loc42 mask42 (Cursor.expandLink cache42) (by decide +kernel)

def mask43 : ℕ := 0x55542aa8fff1fffda404000015c4201
def view43 := Cursor.run 7782 inputs loc43.val (Cursor.chunkAt tape 43)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache43 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 43) 128 0x5550aaa0040400000004000 (Cursor.keep mask43 view43)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc44 := Cursor.node loc43 mask43 (Cursor.expandLink cache43) (by decide +kernel)

def mask44 : ℕ := 0x540f8faaff8295e55f1ef7f9fe004009
def view44 := Cursor.run 7782 inputs loc44.val (Cursor.chunkAt tape 44)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache44 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 44) 128 0x282802a8000a0050a52a8aa000000 (Cursor.keep mask44 view44)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc45 := Cursor.node loc44 mask44 (Cursor.expandLink cache44) (by decide +kernel)

def mask45 : ℕ := 0x1542a3f1fa5b0
def view45 := Cursor.run 7782 inputs loc45.val (Cursor.chunkAt tape 45)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache45 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 45) 128 0x150a8090 (Cursor.keep mask45 view45)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc46 := Cursor.node loc45 mask45 (Cursor.expandLink cache45) (by decide +kernel)

def mask46 : ℕ := 0x20a1808100000000000aa151f854001
def view46 := Cursor.run 7782 inputs loc46.val (Cursor.chunkAt tape 46)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache46 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 46) 128 0x80000000000000000000a800000 (Cursor.keep mask46 view46)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc47 := Cursor.node loc46 mask46 (Cursor.expandLink cache46) (by decide +kernel)

def mask47 : ℕ := 0x2188010482020400000000002aabfff
def view47 := Cursor.run 7782 inputs loc47.val (Cursor.chunkAt tape 47)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache47 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 47) 128 0xaaa (Cursor.keep mask47 view47)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc48 := Cursor.node loc47 mask47 (Cursor.expandLink cache47) (by decide +kernel)

def mask48 : ℕ := 0x4d85581020000000000155557f5555
def view48 := Cursor.run 7782 inputs loc48.val (Cursor.chunkAt tape 48)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache48 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 48) 128 0x8008000000000000000000150000 (Cursor.keep mask48 view48)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc49 := Cursor.node loc48 mask48 (Cursor.expandLink cache48) (by decide +kernel)

def mask49 : ℕ := 0x25040a950840000002aaa15fc2bfa9cf
def view49 := Cursor.run 7782 inputs loc49.val (Cursor.chunkAt tape 49)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache49 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 49) 128 0x5400a8042 (Cursor.keep mask49 view49)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc50 := Cursor.node loc49 mask49 (Cursor.expandLink cache49) (by decide +kernel)

def mask50 : ℕ := 0x4e009542f80808000000000000550a8
def view50 := Cursor.run 7782 inputs loc50.val (Cursor.chunkAt tape 50)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache50 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 50) 128 0x200000028000000000000000000000 (Cursor.keep mask50 view50)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc51 := Cursor.node loc50 mask50 (Cursor.expandLink cache50) (by decide +kernel)

def mask51 : ℕ := 0x145e05540000902b54049092c1b0a801
def view51 := Cursor.run 7782 inputs loc51.val (Cursor.chunkAt tape 51)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache51 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 51) 128 0xa0000000000010000000040900000 (Cursor.keep mask51 view51)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc52 := Cursor.node loc51 mask51 (Cursor.expandLink cache51) (by decide +kernel)

def mask52 : ℕ := 0x20000000000000000001542a3f4b09
def view52 := Cursor.run 7782 inputs loc52.val (Cursor.chunkAt tape 52)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache52 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 52) 128 0x150100 (Cursor.keep mask52 view52)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc53 := Cursor.node loc52 mask52 (Cursor.expandLink cache52) (by decide +kernel)

def mask53 : ℕ := 0x10420000001140542a000080aa008841
def view53 := Cursor.run 7782 inputs loc53.val (Cursor.chunkAt tape 53)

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
def view54 := Cursor.run 7782 inputs loc54.val (Cursor.chunkAt tape 54)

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
def view55 := Cursor.run 7782 inputs loc55.val (Cursor.chunkAt tape 55)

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
def view56 := Cursor.run 7782 inputs loc56.val (Cursor.chunkAt tape 56)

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
def view57 := Cursor.run 7782 inputs loc57.val (Cursor.chunkAt tape 57)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache57 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 57) 128 0x1400000000000 (Cursor.keep mask57 view57)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc58 := Cursor.node loc57 mask57 (Cursor.expandLink cache57) (by decide +kernel)

def mask58 : ℕ := 0x1140a0055500002415024a0048481
def view58 := Cursor.run 7782 inputs loc58.val (Cursor.chunkAt tape 58)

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
def view59 := Cursor.run 7782 inputs loc59.val (Cursor.chunkAt tape 59)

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
def view60 := Cursor.run 7782 inputs loc60.val (Cursor.chunkAt tape 60)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache60 : {v : List Cursor.SlotRef // v = Cursor.link 7782 (Cursor.chunkAt tape 60) 128 0x150000 (Cursor.keep mask60 view60)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc61 := Cursor.node loc60 mask60 (Cursor.expandLink cache60) (by decide +kernel)

def mask61 : ℕ := 0x20000080810000000000550aaaa81351
def view61 := Cursor.run 7782 inputs loc61.val (Cursor.chunkAt tape 61)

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
def view62 := Cursor.run 7782 inputs loc62.val (Cursor.chunkAt tape 62)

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
def view63 := Cursor.run 7782 inputs loc63.val (Cursor.chunkAt tape 63)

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
def view64 := Cursor.run 7782 inputs loc64.val (Cursor.chunkAt tape 64)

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
def view65 := Cursor.run 7782 inputs loc65.val (Cursor.chunkAt tape 65)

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
def view66 := Cursor.run 7782 inputs loc66.val (Cursor.chunkAt tape 66)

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
def view67 := Cursor.run 7782 inputs loc67.val (Cursor.chunkAt tape 67)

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
def view68 := Cursor.run 7782 inputs loc68.val (Cursor.chunkAt tape 68)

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
def view69 := Cursor.run 7782 inputs loc69.val (Cursor.chunkAt tape 69)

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
def view70 := Cursor.run 7782 inputs loc70.val (Cursor.chunkAt tape 70)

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
def view71 := Cursor.run 7782 inputs loc71.val (Cursor.chunkAt tape 71)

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

def rr := Rate.ofPack 7782 (group Bin1.pack)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank := evaluateBank 7782 inputs face.1.gates
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7782 bank outs := Cursor.terminalCache (m:=7782) (load:=inputs) face.1 outs terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rootTicket : PLift (rateSlice cache rr shape 212 53 root.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 212 4 (-273567407612) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 267 216 4 (-3765150242588) from by decide +kernel)
      (show Tick cache rr shape 267 220 4 (-17070217536421) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 224 4 (19828374724078) from by decide +kernel)
      (show Tick cache rr shape 267 228 4 (15041649622312) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 267 232 4 (-1621203202666) from by decide +kernel)
      (show Tick cache rr shape 267 236 4 (-9270341447436) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 240 4 (-5321421901593) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 267 244 4 (-905844997727) from by decide +kernel)
      (show Tick cache rr shape 267 248 4 (-234551707427) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 252 4 (981612966298) from by decide +kernel)
      (show Tick cache rr shape 267 256 4 (-3596919379542) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 267 260 4 (5981455116727) from by decide +kernel)
      (show Tick cache rr shape 267 264 1 (256613406300) from by decide +kernel)))))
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
      (show Tick cache rate shape 331 0 1 (47089177595461764809) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 1 1 (17106311219175639948) from by decide +kernel)
      (show Tick cache rate shape 331 2 1 (2296226967420364943) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 3 1 (-6984645456696275301) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 4 1 (320729595856597307) from by decide +kernel)
      (show Tick cache rate shape 331 5 1 (-3989671207841459850) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 6 1 (180322086211244966) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 7 1 (346412490020922726) from by decide +kernel)
      (show Tick cache rate shape 331 8 1 (52109866497098438) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 9 1 (-392570863097825468) from by decide +kernel)
      (show Tick cache rate shape 331 10 1 (-1103001024860318387) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 11 1 (2588217074219754850) from by decide +kernel)
      (show Tick cache rate shape 331 12 1 (-2388142005354893934) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 13 1 (4894345865168858574) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 14 1 (-4312019013016156772) from by decide +kernel)
      (show Tick cache rate shape 331 15 1 (-50650479071920102) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 16 1 (-292633269049024556) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 17 1 (-323462781867826685) from by decide +kernel)
      (show Tick cache rate shape 331 18 1 (1185210163725490981) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 19 1 (52570485030375578) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 20 1 (895034964500709987) from by decide +kernel)
      (show Tick cache rate shape 331 21 1 (-897408890284459238) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 22 1 (-276452291644152237) from by decide +kernel)
      (show Tick cache rate shape 331 23 1 (236262473729434328) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 24 1 (681290707205508363) from by decide +kernel)
      (show Tick cache rate shape 331 25 1 (-852149823558457512) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 26 1 (-45960201323901922) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 27 1 (-117653172836380576) from by decide +kernel)
      (show Tick cache rate shape 331 28 1 (132725669386214280) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 29 1 (195135801077773233) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 30 1 (504776715266800380) from by decide +kernel)
      (show Tick cache rate shape 331 31 1 (-281436673630662648) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 32 1 (14380833428872438) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 33 1 (76039624661704762) from by decide +kernel)
      (show Tick cache rate shape 331 34 1 (116011071166149022) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 35 1 (-202691560307346665) from by decide +kernel)
      (show Tick cache rate shape 331 36 1 (83535905883957135) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 37 1 (-30200255358611401) from by decide +kernel)
      (show Tick cache rate shape 331 38 1 (-78744795641135994) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 39 1 (-922875826968597265) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 40 1 (393751965596008486) from by decide +kernel)
      (show Tick cache rate shape 331 41 1 (179219783405665639) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 42 1 (-69394259005289058) from by decide +kernel)
      (show Tick cache rate shape 331 43 1 (-132501417092443883) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 44 1 (-364017053143675391) from by decide +kernel)
      (show Tick cache rate shape 331 45 1 (27916799221551119) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 46 1 (69937839359983864) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 47 1 (15898078519113365) from by decide +kernel)
      (show Tick cache rate shape 331 48 1 (138791872769581902) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 49 1 (-29513003295556991) from by decide +kernel)
      (show Tick cache rate shape 331 50 1 (311518068775446494) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 51 1 (-128217112037496874) from by decide +kernel)
      (show Tick cache rate shape 331 52 1 (13967811146552639) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 53 1 (65293956705564029) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 54 1 (224033561130562952) from by decide +kernel)
      (show Tick cache rate shape 331 55 1 (28355676166805) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 56 1 (-1198849329301383023) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 57 1 (-7587941374590987121) from by decide +kernel)
      (show Tick cache rate shape 331 58 1 (-1420415389048744) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 59 1 (486670634448171297) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 60 1 (95038257472959089619) from by decide +kernel)
      (show Tick cache rate shape 331 61 1 (33909181022817339) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 62 1 (50128625681457416450) from by decide +kernel)
      (show Tick cache rate shape 331 63 1 (-9844448203561045908) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 64 1 (-440501674483469454) from by decide +kernel)
      (show Tick cache rate shape 331 65 1 (91223269750722139747) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 66 1 (-154084114172348319693) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 67 1 (2502497729656670353) from by decide +kernel)
      (show Tick cache rate shape 331 68 1 (-101172615678067824875) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 69 1 (16623364513341415761) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 70 1 (1579065363897770386) from by decide +kernel)
      (show Tick cache rate shape 331 71 1 (25609712643470356226) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 72 1 (75113016379310393308) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 73 1 (323333415439865608) from by decide +kernel)
      (show Tick cache rate shape 331 74 1 (66047719730545535609) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 75 1 (-229336037487409626005) from by decide +kernel)
      (show Tick cache rate shape 331 76 1 (-3111231693082373230) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 77 1 (-84135344854143483363) from by decide +kernel)
      (show Tick cache rate shape 331 78 1 (-173707008088575206159) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 79 1 (1138290240058449684) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 80 1 (-61151025420084127206) from by decide +kernel)
      (show Tick cache rate shape 331 81 1 (181540511645602732774) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 82 1 (-9904263267609714491) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 83 1 (7528754398462163634) from by decide +kernel)
      (show Tick cache rate shape 331 84 1 (97227756377036545663) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 85 1 (-466697319927597280) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 86 1 (57328708560733355445) from by decide +kernel)
      (show Tick cache rate shape 331 87 1 (-226711940189138642033) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 88 1 (4745774845032231576) from by decide +kernel)
      (show Tick cache rate shape 331 89 1 (96496566885408359453) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 90 1 (291067669848589968415) from by decide +kernel)
      (show Tick cache rate shape 331 91 1 (190516899401662917) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 92 1 (-15187824241629433836) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 93 1 (-64734040264812340658) from by decide +kernel)
      (show Tick cache rate shape 331 94 1 (84777102395800871) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 95 1 (-237715840013275965224) from by decide +kernel)
      (show Tick cache rate shape 331 96 1 (259212491132290726456) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 97 1 (-512647073494505485) from by decide +kernel)
      (show Tick cache rate shape 331 98 1 (34601539601115374531) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 99 1 (192512651256447490018) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 100 1 (7246224902905633096) from by decide +kernel)
      (show Tick cache rate shape 331 101 1 (-113129481846264251875) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 102 1 (262714634516662109980) from by decide +kernel)
      (show Tick cache rate shape 331 103 1 (-7636361297436337640) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 104 1 (279931733715641648381) from by decide +kernel)
      (show Tick cache rate shape 331 105 1 (159438110707415175507) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 106 1 (1996497422224651298) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 107 1 (69700833971219284125) from by decide +kernel)
      (show Tick cache rate shape 331 108 1 (101009312555305618410) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 109 1 (1804853250633467079) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 110 1 (-198207858147110664592) from by decide +kernel)
      (show Tick cache rate shape 331 111 1 (33513881128128956998) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 112 1 (-180396442684646906) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 113 1 (39715007592274029373) from by decide +kernel)
      (show Tick cache rate shape 331 114 1 (-9442036111436912944) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 115 1 (523209932911679927) from by decide +kernel)
      (show Tick cache rate shape 331 116 1 (-42495475562629053910) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 117 1 (-255453952031474167245) from by decide +kernel)
      (show Tick cache rate shape 331 118 1 (80583770964288722) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 119 1 (134918134433091795648) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 120 1 (-419264615867607308222) from by decide +kernel)
      (show Tick cache rate shape 331 121 1 (2417009827097604599) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 122 1 (14727223717894801836) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 123 1 (-150848856583129272518) from by decide +kernel)
      (show Tick cache rate shape 331 124 1 (3165768162988193131) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 125 1 (-13746386154591142510) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 126 1 (-112268197645269852879) from by decide +kernel)
      (show Tick cache rate shape 331 127 1 (-1506337250182915303) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 128 1 (-321296347771468044088) from by decide +kernel)
      (show Tick cache rate shape 331 129 1 (71052687063063750534) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 130 1 (-5212119367584776866) from by decide +kernel)
      (show Tick cache rate shape 331 131 1 (131095570339764300258) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 132 1 (-447502676817515929187) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 133 1 (60070957356251207) from by decide +kernel)
      (show Tick cache rate shape 331 134 1 (-28522645497313687710) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 135 1 (102128861878867316204) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 136 1 (-895824583818040805) from by decide +kernel)
      (show Tick cache rate shape 331 137 1 (49810733013802755564) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 138 1 (226994768740001932543) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 139 1 (-167467616819294559) from by decide +kernel)
      (show Tick cache rate shape 331 140 1 (189329797404243413051) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 141 1 (241457245950806138864) from by decide +kernel)
      (show Tick cache rate shape 331 142 1 (1970364610428697508) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 143 1 (-159860400232408366171) from by decide +kernel)
      (show Tick cache rate shape 331 144 1 (-336164010867721859428) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 145 1 (-380618470237452837) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 146 1 (26868097995393264664) from by decide +kernel)
      (show Tick cache rate shape 331 147 1 (74398326915543599970) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 148 1 (510676173322123239) from by decide +kernel)
      (show Tick cache rate shape 331 149 1 (-45356959364830785112) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 150 1 (-306614141212629537150) from by decide +kernel)
      (show Tick cache rate shape 331 151 1 (-13096337589410198) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 152 1 (6824780852745057758) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 153 1 (63834243387791682772) from by decide +kernel)
      (show Tick cache rate shape 331 154 1 (-31644164113122260) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 155 1 (4962720739894700768) from by decide +kernel)
      (show Tick cache rate shape 331 156 1 (9869715015187937140) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 157 1 (-2650947608301356) from by decide +kernel)
      (show Tick cache rate shape 331 158 1 (96269528786431740915) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 159 1 (167296578066508539654) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 160 1 (169792625061497202) from by decide +kernel)
      (show Tick cache rate shape 331 161 1 (16674752795765035718) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 162 1 (132781090771629333990) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 163 1 (450530822230439353) from by decide +kernel)
      (show Tick cache rate shape 331 164 1 (1460186567809174727) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 165 1 (32138650519360551727) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 166 1 (317398855502976149) from by decide +kernel)
      (show Tick cache rate shape 331 167 1 (-19325236953314311687) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 168 1 (-132048018164951098761) from by decide +kernel)
      (show Tick cache rate shape 331 169 1 (-824786678648670733) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 170 1 (15742951022475600813) from by decide +kernel)
      (show Tick cache rate shape 331 171 1 (188898740863554906247) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 172 1 (171866047235995563) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 173 1 (-4531508765984210596) from by decide +kernel)
      (show Tick cache rate shape 331 174 1 (-43422754703668714124) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 175 1 (-222517555504354443) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 176 1 (-223631532409400469995) from by decide +kernel)
      (show Tick cache rate shape 331 177 1 (-312556853227850397708) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 178 1 (-608526557006437996) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 179 1 (186017119846220346659) from by decide +kernel)
      (show Tick cache rate shape 331 180 1 (414272974056919667525) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 181 1 (134619525875665778) from by decide +kernel)
      (show Tick cache rate shape 331 182 1 (-33151668998634828318) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 183 1 (-86650729273194681418) from by decide +kernel)
      (show Tick cache rate shape 331 184 1 (-157897821537618127) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 185 1 (-5755048803348643269) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 186 1 (-8846302308421034932) from by decide +kernel)
      (show Tick cache rate shape 331 187 1 (4276323728750291) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 188 1 (130792073319003754070) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 189 1 (150572907208375551706) from by decide +kernel)
      (show Tick cache rate shape 331 190 1 (547787095650193530) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 191 1 (-218452213486915823953) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 192 1 (-406111312348507623963) from by decide +kernel)
      (show Tick cache rate shape 331 193 1 (-245224381856717114) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 194 1 (38402115624579346424) from by decide +kernel)
      (show Tick cache rate shape 331 195 1 (86635191199237025221) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 196 1 (288950948054298904) from by decide +kernel)
      (show Tick cache rate shape 331 197 1 (4753829388603597949) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 198 1 (10209699842880968204) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 199 1 (1366970314548895) from by decide +kernel)
      (show Tick cache rate shape 331 200 1 (91898612794224112390) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 201 1 (283151153230593233271) from by decide +kernel)
      (show Tick cache rate shape 331 202 1 (191937299303080565) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 203 1 (-31079913615986319564) from by decide +kernel)
      (show Tick cache rate shape 331 204 1 (-126160317885257300242) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 205 1 (-142032181833162778) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 206 1 (-839324141722419334) from by decide +kernel)
      (show Tick cache rate shape 331 207 1 (-1712507976379915436) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 208 1 (481505002085233) from by decide +kernel)
      (show Tick cache rate shape 331 209 1 (4031167490553984788) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 210 1 (14848342219761096765) from by decide +kernel)
      (show Tick cache rate shape 331 211 1 (50815948917430453) from by decide +kernel)))))))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem corrEq (k : ℕ) (hk : k≤3) : corr k = palmCorr p 1 k := by
  interval_cases k
  · exact corr0.property.trans (Outer186.corr_eq w0Eq 1)
  · exact corr1.property.trans (Outer186.corr_eq w1Eq 1)
  · exact corr2.property.trans (Outer186.corr_eq w2Eq 1)
  · exact corr3.property.trans (Outer186.corr_eq w3Eq 1)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rateOk : rate.Sound 7782 164
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 32 40)) 1) y r) := by
  rw [rate,saved_eq, Lines1U112.read_eq]
  exact palm_rate setup (by decide +kernel) corrEq (rounding_ok (by decide +kernel))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allPalm p atomData 0 := by
  rw [rows0.property,profile0.property]
  exact palm_orders (k:=0) (first:=0) (stop:=98264) setup 12 (by decide +kernel) w0Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allPalm p atomData 1 := by
  rw [rows1.property,profile1.property]
  exact palm_orders (k:=1) (first:=41956) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=21614) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=64495) (stop:=98264) setup 12 (by decide +kernel) w3Eq

theorem storageEq : storage = p.packedAtoms atomData := by
  rw [storage,rows0Eq,rows1Eq,rows2Eq,rows3Eq,allPalm_eq]
theorem inputsEq : inputs = starting 7782 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧
    Pages.check face.1 98264 = true ∧ Pages.check root.1 98264 = true :=
  Graph.stamp_double face.1 rootUses 98264 dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceSchedule : Schedule (rankMaskEnd 1) [0,1,2,3] (palmTarget 39) [face] := by
  rw [show rankMaskEnd 1 = 98264 by decide +kernel]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T10.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T10.template Graph.T10.constants codeWord Graph.T10.parameters)
    rfl Graph.T10.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (rankMaskEnd 1) [3] (palmTarget 40) [root] := by
  rw [show rankMaskEnd 1 = 98264 by decide +kernel]
  exact Graph.schedule_of_support (b:=root.1) (t:=Graph.T10.root)
    dimOk.2.2 rfl
    (Graph.instantiate_support Graph.T10.template Graph.T10.constants codeWord Graph.T10.parameters)
    rfl Graph.T10.cover_root

theorem compiled : bank = directBank 7782 (p.packedAtoms face.1.atoms) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7782 (group (binaryRoot 1))) shape 212 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, Bin1.packEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 1 32).1/Imin ≤ (20308616081603:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=20308616081603) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 32).2/Imin ≤ (4920425453752:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=4920425453752) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R49
