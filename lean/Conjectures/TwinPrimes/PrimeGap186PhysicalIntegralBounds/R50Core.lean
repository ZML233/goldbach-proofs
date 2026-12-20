import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R69Core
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

Complete the gate calculation and sum the certified price bounds for row 50.
-/

namespace Outer186.R50
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 65882 else if j=1 then 20689 else if j=2 then 44268 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,44268,53996),source1⟩,
  ⟨(2,20689,77575),source2⟩,
  ⟨(3,64957,33307),source3⟩])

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
      (show Tick cache rr shape 267 212 4 (-155670671891) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 267 216 4 (-2285929776182) from by decide +kernel)
      (show Tick cache rr shape 267 220 4 (-10447316751448) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 224 4 (12024217633868) from by decide +kernel)
      (show Tick cache rr shape 267 228 4 (9251161096927) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 267 232 4 (-918687502142) from by decide +kernel)
      (show Tick cache rr shape 267 236 4 (-5640512340470) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 240 4 (-3350375998310) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 267 244 4 (-532047686328) from by decide +kernel)
      (show Tick cache rr shape 267 248 4 (-148513362910) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 267 252 4 (583186151006) from by decide +kernel)
      (show Tick cache rr shape 267 256 4 (-2175705169054) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 267 260 4 (3651718558652) from by decide +kernel)
      (show Tick cache rr shape 267 264 1 (163028604260) from by decide +kernel)))))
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
      (show Tick cache rate shape 330 0 1 (58317345348010552166) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 1 1 (16473068706102137047) from by decide +kernel)
      (show Tick cache rate shape 330 2 1 (2361120942298397291) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 3 1 (-8329644554696412459) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 4 1 (310562657028916399) from by decide +kernel)
      (show Tick cache rate shape 330 5 1 (-3602520057236751692) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 6 1 (265113449787497761) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 7 1 (293462880511523723) from by decide +kernel)
      (show Tick cache rate shape 330 8 1 (39500491038508893) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 9 1 (-311161737431283398) from by decide +kernel)
      (show Tick cache rate shape 330 10 1 (-997469486000188128) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 11 1 (2098300500416157255) from by decide +kernel)
      (show Tick cache rate shape 330 12 1 (-2405188500793692914) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 13 1 (5326548443473302148) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 14 1 (-4281514746187216912) from by decide +kernel)
      (show Tick cache rate shape 330 15 1 (-37222578217450891) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 16 1 (-236210636064761943) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 17 1 (-313825877642841125) from by decide +kernel)
      (show Tick cache rate shape 330 18 1 (1015995853726607619) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 19 1 (39210493860269634) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 20 1 (742228361447181865) from by decide +kernel)
      (show Tick cache rate shape 330 21 1 (-710660861713962281) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 22 1 (-304817458462366806) from by decide +kernel)
      (show Tick cache rate shape 330 23 1 (184494768140765227) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 24 1 (592552991579892719) from by decide +kernel)
      (show Tick cache rate shape 330 25 1 (-663719104673143011) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 26 1 (-34526145665283687) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 27 1 (-98372266063378486) from by decide +kernel)
      (show Tick cache rate shape 330 28 1 (99513420568648951) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 29 1 (150207698525261567) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 30 1 (427251775008245407) from by decide +kernel)
      (show Tick cache rate shape 330 31 1 (-226645538822091702) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 32 1 (10291868803701311) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 33 1 (58785242791204923) from by decide +kernel)
      (show Tick cache rate shape 330 34 1 (96966332267383695) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 35 1 (-158329820971411208) from by decide +kernel)
      (show Tick cache rate shape 330 36 1 (63128472075272561) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 37 1 (-21944528510863982) from by decide +kernel)
      (show Tick cache rate shape 330 38 1 (-61785233121717178) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 39 1 (-754539609349637809) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 40 1 (311384565082499226) from by decide +kernel)
      (show Tick cache rate shape 330 41 1 (141063218711181014) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 42 1 (-52784885776616581) from by decide +kernel)
      (show Tick cache rate shape 330 43 1 (-100831389906168406) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 44 1 (-299067888983376274) from by decide +kernel)
      (show Tick cache rate shape 330 45 1 (20470565956811359) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 46 1 (55319061096515378) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 47 1 (11728373336259692) from by decide +kernel)
      (show Tick cache rate shape 330 48 1 (107204817968902780) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 49 1 (-21971897390167236) from by decide +kernel)
      (show Tick cache rate shape 330 50 1 (251913611127498641) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 51 1 (-99933350417803825) from by decide +kernel)
      (show Tick cache rate shape 330 52 1 (10499979275053799) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 53 1 (48613576602858233) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 54 1 (127065033856341622) from by decide +kernel)
      (show Tick cache rate shape 330 55 1 (21521647255482) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 56 1 (-885183376469288035) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 57 1 (-3780337137530482301) from by decide +kernel)
      (show Tick cache rate shape 330 58 1 (-1124637963387930) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 59 1 (-799786846163400529) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 60 1 (112445847877994732535) from by decide +kernel)
      (show Tick cache rate shape 330 61 1 (27610520827644268) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 62 1 (46937229131423565481) from by decide +kernel)
      (show Tick cache rate shape 330 63 1 (-43728273986286336802) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 64 1 (-363524704636621943) from by decide +kernel)
      (show Tick cache rate shape 330 65 1 (118200005777903297738) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 66 1 (-183500641811089480007) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 67 1 (2076114320662769409) from by decide +kernel)
      (show Tick cache rate shape 330 68 1 (-115264740663710950741) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 69 1 (44851380099083934582) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 70 1 (1434321899993437650) from by decide +kernel)
      (show Tick cache rate shape 330 71 1 (26900996600618930812) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 72 1 (93304081507967991173) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 73 1 (310615468112416360) from by decide +kernel)
      (show Tick cache rate shape 330 74 1 (83450996110892167997) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 75 1 (-322414858913818248769) from by decide +kernel)
      (show Tick cache rate shape 330 76 1 (-2890394314974270580) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 77 1 (-93376834299319188471) from by decide +kernel)
      (show Tick cache rate shape 330 78 1 (-205920580891094230845) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 79 1 (1052041104178685210) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 80 1 (-108780601009122197059) from by decide +kernel)
      (show Tick cache rate shape 330 81 1 (159857382229124998191) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 82 1 (-8506952277198035959) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 83 1 (12492184608055470859) from by decide +kernel)
      (show Tick cache rate shape 330 84 1 (130925805189269670167) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 85 1 (-434492704101479667) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 86 1 (87644279825783845956) from by decide +kernel)
      (show Tick cache rate shape 330 87 1 (-288464961069570279617) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 88 1 (4048402966909814594) from by decide +kernel)
      (show Tick cache rate shape 330 89 1 (103560101662328585135) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 90 1 (369813088590897881319) from by decide +kernel)
      (show Tick cache rate shape 330 91 1 (198712830032071453) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 92 1 (-22654443398336083615) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 93 1 (-93860498496635635201) from by decide +kernel)
      (show Tick cache rate shape 330 94 1 (76272384343142553) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 95 1 (-259243792390597622663) from by decide +kernel)
      (show Tick cache rate shape 330 96 1 (388708779537039488070) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 97 1 (-370586162543818806) from by decide +kernel)
      (show Tick cache rate shape 330 98 1 (42122646013681593019) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 99 1 (315941548930921168164) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 100 1 (6457074557923610260) from by decide +kernel)
      (show Tick cache rate shape 330 101 1 (-152337676199661016096) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 102 1 (353270351978085530746) from by decide +kernel)
      (show Tick cache rate shape 330 103 1 (-6648380776318108052) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 104 1 (310483613056327859837) from by decide +kernel)
      (show Tick cache rate shape 330 105 1 (151064398014296865126) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 106 1 (1620596449533319304) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 107 1 (82319117121458953436) from by decide +kernel)
      (show Tick cache rate shape 330 108 1 (114230829674638401218) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 109 1 (1555126221755801130) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 110 1 (-231310738022402228472) from by decide +kernel)
      (show Tick cache rate shape 330 111 1 (90691462246524148499) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 112 1 (-38025912477531921) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 113 1 (60557351307371835690) from by decide +kernel)
      (show Tick cache rate shape 330 114 1 (-24203554517467860688) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 115 1 (410100463859381197) from by decide +kernel)
      (show Tick cache rate shape 330 116 1 (-35264069931958464595) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 117 1 (-278681463418201091687) from by decide +kernel)
      (show Tick cache rate shape 330 118 1 (63238089135068350) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 119 1 (162288642893705103021) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 120 1 (-548126925894254245538) from by decide +kernel)
      (show Tick cache rate shape 330 121 1 (1997117180185090683) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 122 1 (28001561846083912439) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 123 1 (-227804786972584647330) from by decide +kernel)
      (show Tick cache rate shape 330 124 1 (2745933795295258413) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 125 1 (-24592677458291876869) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 126 1 (-144585099100500260382) from by decide +kernel)
      (show Tick cache rate shape 330 127 1 (-1285711178721835895) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 128 1 (-376065849809541376186) from by decide +kernel)
      (show Tick cache rate shape 330 129 1 (148168430984398021050) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 130 1 (-4349084373263936897) from by decide +kernel)
      (show Tick cache rate shape 330 131 1 (169177750515656595755) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 132 1 (-643094522442840887179) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 133 1 (-156015140564953778) from by decide +kernel)
      (show Tick cache rate shape 330 134 1 (-46481028538426115835) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 135 1 (164825265753736460835) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 136 1 (-722931717758151676) from by decide +kernel)
      (show Tick cache rate shape 330 137 1 (43348758565092720999) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 138 1 (258681445652990740152) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 139 1 (-136218282649129774) from by decide +kernel)
      (show Tick cache rate shape 330 140 1 (212734180704577387939) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 141 1 (264943806004713010077) from by decide +kernel)
      (show Tick cache rate shape 330 142 1 (1635284296484071758) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 143 1 (-182275858701601987554) from by decide +kernel)
      (show Tick cache rate shape 330 144 1 (-407593280644999998271) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 145 1 (-237222070416272769) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 146 1 (42703438462908020254) from by decide +kernel)
      (show Tick cache rate shape 330 147 1 (103356993563298948705) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 148 1 (407345313371818381) from by decide +kernel)
      (show Tick cache rate shape 330 149 1 (-40493586308219077543) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 150 1 (-380694731527884181475) from by decide +kernel)
      (show Tick cache rate shape 330 151 1 (-18430229449647553) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 152 1 (8400442652290091430) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 153 1 (91385784513700902998) from by decide +kernel)
      (show Tick cache rate shape 330 154 1 (-25112381773175581) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 155 1 (4266785828717638134) from by decide +kernel)
      (show Tick cache rate shape 330 156 1 (4694740884061834910) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 157 1 (-2138788867351981) from by decide +kernel)
      (show Tick cache rate shape 330 158 1 (95533317802707219743) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 159 1 (172617773379131335934) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 160 1 (130514262154440335) from by decide +kernel)
      (show Tick cache rate shape 330 161 1 (27005116095584774852) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 162 1 (165526101539118715916) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 163 1 (363668469809295875) from by decide +kernel)
      (show Tick cache rate shape 330 164 1 (3158928560923423154) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 165 1 (46550028868653510634) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 166 1 (268792965969144758) from by decide +kernel)
      (show Tick cache rate shape 330 167 1 (-32481820612549787111) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 168 1 (-165848397145666718476) from by decide +kernel)
      (show Tick cache rate shape 330 169 1 (-677595317948712171) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 170 1 (26979974977890372246) from by decide +kernel)
      (show Tick cache rate shape 330 171 1 (260013995250605832623) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 172 1 (102704921922743709) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 173 1 (-9224458492374365087) from by decide +kernel)
      (show Tick cache rate shape 330 174 1 (-67282993382656766829) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 175 1 (-175753576521708784) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 176 1 (-229501001442934557713) from by decide +kernel)
      (show Tick cache rate shape 330 177 1 (-328955557148897245910) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 178 1 (-478010516498226944) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 179 1 (194791631443882030393) from by decide +kernel)
      (show Tick cache rate shape 330 180 1 (483560308684482476621) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 181 1 (82119134193192695) from by decide +kernel)
      (show Tick cache rate shape 330 182 1 (-46969069695508522268) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 183 1 (-117049000146923585581) from by decide +kernel)
      (show Tick cache rate shape 330 184 1 (-119104049059631182) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 185 1 (-5133880464508067403) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 186 1 (-4033320322838759526) from by decide +kernel)
      (show Tick cache rate shape 330 187 1 (3534003602047457) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 188 1 (138963564182976748981) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 189 1 (159939450370171033263) from by decide +kernel)
      (show Tick cache rate shape 330 190 1 (438124949891960605) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 191 1 (-236546557612193502632) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 192 1 (-478254379462397886375) from by decide +kernel)
      (show Tick cache rate shape 330 193 1 (-154456082980276868) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 194 1 (56589541188987279823) from by decide +kernel)
      (show Tick cache rate shape 330 195 1 (117794634717120021665) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 196 1 (222017804464428705) from by decide +kernel)
      (show Tick cache rate shape 330 197 1 (4338921681655648081) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 198 1 (4296758461634288727) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 199 1 (1254049076859467) from by decide +kernel)
      (show Tick cache rate shape 330 200 1 (101131091738182626926) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 201 1 (368018647157762654417) from by decide +kernel)
      (show Tick cache rate shape 330 202 1 (159413950514445354) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 203 1 (-47245208984939076550) from by decide +kernel)
      (show Tick cache rate shape 330 204 1 (-186891705575766232552) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 205 1 (-101666851020498103) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 206 1 (-1027188982664836040) from by decide +kernel)
      (show Tick cache rate shape 330 207 1 (-618046145850568872) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 208 1 (415467920462080) from by decide +kernel)
      (show Tick cache rate shape 330 209 1 (7280008962859580447) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 210 1 (24481194963167315532) from by decide +kernel)
      (show Tick cache rate shape 330 211 1 (38328225508060507) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 33 40)) 1) y r) := by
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
  exact palm_orders (k:=1) (first:=44268) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=20689) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=65882) (stop:=98264) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 1 33).1/Imin ≤ (12358345921158:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=12358345921158) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 33).2/Imin ≤ (2916712121993:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=2916712121993) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R50
