import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R54Weight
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

Complete the gate calculation and sum the certified price bounds for row 39.
-/

namespace Outer186.R39
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 56173 else if j=1 then 27624 else if j=2 then 28086 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,28086,70178),source1⟩,
  ⟨(2,27624,70640),source2⟩,
  ⟨(3,55710,42554),source3⟩])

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
      (show Tick cache rr shape 269 212 4 (-308935839121) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 269 216 4 (-2513165326794) from by decide +kernel)
      (show Tick cache rr shape 269 220 4 (-11410789952237) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 224 4 (14057211317582) from by decide +kernel)
      (show Tick cache rr shape 269 228 4 (9570387966469) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 269 232 4 (-1766334549216) from by decide +kernel)
      (show Tick cache rr shape 269 236 4 (-6271923059326) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 240 4 (-2706977146291) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 269 244 4 (-845491807640) from by decide +kernel)
      (show Tick cache rr shape 269 248 4 (-123000326946) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 252 4 (807108066324) from by decide +kernel)
      (show Tick cache rr shape 269 256 4 (-2620951704779) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 269 260 4 (4026763778547) from by decide +kernel)
      (show Tick cache rr shape 269 264 1 (127546740636) from by decide +kernel)))))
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
      (show Tick cache rate shape 332 0 1 (41012471824272350131) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 1 1 (60994707651724482006) from by decide +kernel)
      (show Tick cache rate shape 332 2 1 (7322867233843614145) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 3 1 (13749644944427296255) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 4 1 (1248905020254646003) from by decide +kernel)
      (show Tick cache rate shape 332 5 1 (-26081997230702102221) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 6 1 (-4891198792699941698) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 7 1 (3322599102849631051) from by decide +kernel)
      (show Tick cache rate shape 332 8 1 (965544867482133713) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 9 1 (-5523881479040797673) from by decide +kernel)
      (show Tick cache rate shape 332 10 1 (-5927116053197881235) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 11 1 (30283252859827859464) from by decide +kernel)
      (show Tick cache rate shape 332 12 1 (-7775885435724595357) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 13 1 (-2461436798361928994) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 14 1 (-16467890690435467270) from by decide +kernel)
      (show Tick cache rate shape 332 15 1 (-1140593590940400589) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 16 1 (-4048951173374651535) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 17 1 (-540274345951720880) from by decide +kernel)
      (show Tick cache rate shape 332 18 1 (12202094941360881211) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 19 1 (1035493991322853414) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 20 1 (9513008272677521763) from by decide +kernel)
      (show Tick cache rate shape 332 21 1 (-13334826886233686652) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 22 1 (1863110529900015813) from by decide +kernel)
      (show Tick cache rate shape 332 23 1 (3683150857190370067) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 24 1 (5587030418921816725) from by decide +kernel)
      (show Tick cache rate shape 332 25 1 (-11964757480115840120) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 26 1 (-841612795489852638) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 27 1 (-1143393410902668168) from by decide +kernel)
      (show Tick cache rate shape 332 28 1 (2197237188385211157) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 29 1 (3310692202256330587) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 30 1 (5106110567384513031) from by decide +kernel)
      (show Tick cache rate shape 332 31 1 (-4495442332301309116) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 32 1 (385209164261147875) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 33 1 (1440602879766577876) from by decide +kernel)
      (show Tick cache rate shape 332 34 1 (1538493511383362530) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 35 1 (-3012190437948050953) from by decide +kernel)
      (show Tick cache rate shape 332 36 1 (1664410452136272874) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 37 1 (-705833717991843254) from by decide +kernel)
      (show Tick cache rate shape 332 38 1 (-1303246604357071286) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 39 1 (-10851905895405945659) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 40 1 (6216561100874698415) from by decide +kernel)
      (show Tick cache rate shape 332 41 1 (2472246256087979825) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 42 1 (-1288598475678458281) from by decide +kernel)
      (show Tick cache rate shape 332 43 1 (-2450636454323524215) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 44 1 (-4752345265813154600) from by decide +kernel)
      (show Tick cache rate shape 332 45 1 (601059871835083317) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 46 1 (1070918257510297676) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 47 1 (324571481841031787) from by decide +kernel)
      (show Tick cache rate shape 332 48 1 (2244604072169542200) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 49 1 (-555268558824613334) from by decide +kernel)
      (show Tick cache rate shape 332 50 1 (3983386115056662223) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 51 1 (-1911885053508973351) from by decide +kernel)
      (show Tick cache rate shape 332 52 1 (241663845608503040) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 53 1 (995753642447729643) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 54 1 (1035088128064270851) from by decide +kernel)
      (show Tick cache rate shape 332 55 1 (592389782206255) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 56 1 (-14427348873196586191) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 57 1 (-15023637871778020805) from by decide +kernel)
      (show Tick cache rate shape 332 58 1 (-20525405220576945) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 59 1 (38676349317163624133) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 60 1 (41173795703980813858) from by decide +kernel)
      (show Tick cache rate shape 332 61 1 (391346131079315667) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 62 1 (137431624610304738702) from by decide +kernel)
      (show Tick cache rate shape 332 63 1 (137796029874035243912) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 64 1 (-4754502361056120815) from by decide +kernel)
      (show Tick cache rate shape 332 65 1 (9569278220167323352) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 66 1 (4127232159543031674) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 67 1 (26506206206015529235) from by decide +kernel)
      (show Tick cache rate shape 332 68 1 (-89495323321771778742) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 69 1 (-87926629254066201867) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 70 1 (8315994598495399223) from by decide +kernel)
      (show Tick cache rate shape 332 71 1 (31917747212657181150) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 72 1 (32256400412197235049) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 73 1 (1386081590404946677) from by decide +kernel)
      (show Tick cache rate shape 332 74 1 (8474969492393863073) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 75 1 (5779813082503031575) from by decide +kernel)
      (show Tick cache rate shape 332 76 1 (-14447822789437936301) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 77 1 (-86793949276499714964) from by decide +kernel)
      (show Tick cache rate shape 332 78 1 (-87367900737886451975) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 79 1 (4733155993430799704) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 80 1 (108855256625193660485) from by decide +kernel)
      (show Tick cache rate shape 332 81 1 (115057749991421629999) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 82 1 (-82441766347481311777) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 83 1 (9902944756345251848) from by decide +kernel)
      (show Tick cache rate shape 332 84 1 (10433484803546437906) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 85 1 (-1854171574288488705) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 86 1 (-30040082608190976457) from by decide +kernel)
      (show Tick cache rate shape 332 87 1 (-33437688811054819586) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 88 1 (39839869943624255023) from by decide +kernel)
      (show Tick cache rate shape 332 89 1 (120260528234340343394) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 90 1 (121445249564968654726) from by decide +kernel)
      (show Tick cache rate shape 332 91 1 (907554101076712530) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 92 1 (-4951399823722016850) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 93 1 (-4981682779706606830) from by decide +kernel)
      (show Tick cache rate shape 332 94 1 (216536654341939379) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 95 1 (-295279912664107920539) from by decide +kernel)
      (show Tick cache rate shape 332 96 1 (-287687616756063136805) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 97 1 (-10367139375653582999) from by decide +kernel)
      (show Tick cache rate shape 332 98 1 (15823314153707018172) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 99 1 (15179107418117689890) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 100 1 (46229564933903084802) from by decide +kernel)
      (show Tick cache rate shape 332 101 1 (-12859024136648936721) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 102 1 (-9203986550016193496) from by decide +kernel)
      (show Tick cache rate shape 332 103 1 (-55279168531691310013) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 104 1 (352658991112281921436) from by decide +kernel)
      (show Tick cache rate shape 332 105 1 (349777804873876103601) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 106 1 (24009620139235339919) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 107 1 (59292526710226828729) from by decide +kernel)
      (show Tick cache rate shape 332 108 1 (59460663757236886431) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 109 1 (13774041018855541329) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 110 1 (-170936307412616377601) from by decide +kernel)
      (show Tick cache rate shape 332 111 1 (-167590549955156050084) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 112 1 (-9108508815892440676) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 113 1 (3729676992543264462) from by decide +kernel)
      (show Tick cache rate shape 332 114 1 (3116453438924196784) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 115 1 (6922073299191005365) from by decide +kernel)
      (show Tick cache rate shape 332 116 1 (-223197355635525124200) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 117 1 (-229435554068928062120) from by decide +kernel)
      (show Tick cache rate shape 332 118 1 (1143106713795481285) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 119 1 (45126068732512081440) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 120 1 (37397647377433036553) from by decide +kernel)
      (show Tick cache rate shape 332 121 1 (25734970224492623789) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 122 1 (-8107267968077405528) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 123 1 (-8714284729804553331) from by decide +kernel)
      (show Tick cache rate shape 332 124 1 (23654849411257034808) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 125 1 (-13052352747346349213) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 126 1 (-13698804615226836971) from by decide +kernel)
      (show Tick cache rate shape 332 127 1 (-12058490377576977468) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 128 1 (-266557310535789548358) from by decide +kernel)
      (show Tick cache rate shape 332 129 1 (-260931591181789019217) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 130 1 (-51281782906232408286) from by decide +kernel)
      (show Tick cache rate shape 332 131 1 (17358829868323396400) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 132 1 (12049174944095203984) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 133 1 (10979885534615431791) from by decide +kernel)
      (show Tick cache rate shape 332 134 1 (2707151529354053373) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 135 1 (3344340254948617187) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 136 1 (-9597651669647035684) from by decide +kernel)
      (show Tick cache rate shape 332 137 1 (191036442265664410234) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 138 1 (195209066208222984860) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 139 1 (-1921257920333801375) from by decide +kernel)
      (show Tick cache rate shape 332 140 1 (206575222016803900328) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 141 1 (206849133685755181685) from by decide +kernel)
      (show Tick cache rate shape 332 142 1 (19690941481420730214) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 143 1 (-163688749363755833327) from by decide +kernel)
      (show Tick cache rate shape 332 144 1 (-164650002949944886174) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 145 1 (-8392776928690669848) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 146 1 (6484369320769652285) from by decide +kernel)
      (show Tick cache rate shape 332 147 1 (6472671134467080445) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 148 1 (5733279644694922689) from by decide +kernel)
      (show Tick cache rate shape 332 149 1 (-151532724598933025058) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 150 1 (-155211682845132851099) from by decide +kernel)
      (show Tick cache rate shape 332 151 1 (256850016477651334) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 152 1 (4789661998694853089) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 153 1 (4806260121853202036) from by decide +kernel)
      (show Tick cache rate shape 332 154 1 (-364377323883527896) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 155 1 (29459416311363887889) from by decide +kernel)
      (show Tick cache rate shape 332 156 1 (30112534661604297252) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 157 1 (-23796951751635688) from by decide +kernel)
      (show Tick cache rate shape 332 158 1 (235577134000611524182) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 159 1 (237491460111933335686) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 160 1 (2962467670843349088) from by decide +kernel)
      (show Tick cache rate shape 332 161 1 (16974390514340462456) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 162 1 (18000473165117301144) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 163 1 (5420552950567372210) from by decide +kernel)
      (show Tick cache rate shape 332 164 1 (2106584127993195027) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 165 1 (2235117276310018720) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 166 1 (2661789438407787729) from by decide +kernel)
      (show Tick cache rate shape 332 167 1 (-17095820811046383116) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 168 1 (-18040254000026800259) from by decide +kernel)
      (show Tick cache rate shape 332 169 1 (-8668118996491845108) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 170 1 (18409702705723964222) from by decide +kernel)
      (show Tick cache rate shape 332 171 1 (19429422336929735276) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 172 1 (3949525737677846126) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 173 1 (-2050613919842894251) from by decide +kernel)
      (show Tick cache rate shape 332 174 1 (-2188965067241557292) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 175 1 (-2619691954135880732) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 176 1 (-422680655925046884405) from by decide +kernel)
      (show Tick cache rate shape 332 177 1 (-424378413617142916042) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 178 1 (-9111031175174543171) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 179 1 (311248304522554895334) from by decide +kernel)
      (show Tick cache rate shape 332 180 1 (313531591099066496036) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 181 1 (4131880147297419102) from by decide +kernel)
      (show Tick cache rate shape 332 182 1 (-9318401242198698450) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 183 1 (-9001151213572897862) from by decide +kernel)
      (show Tick cache rate shape 332 184 1 (-2668897336832102160) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 185 1 (-25724888194386154921) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 186 1 (-26169058402730599912) from by decide +kernel)
      (show Tick cache rate shape 332 187 1 (33700875852664645) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 188 1 (192448721177460585187) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 189 1 (192527221598179723986) from by decide +kernel)
      (show Tick cache rate shape 332 190 1 (7165669707618930180) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 191 1 (-288707198110936190255) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 192 1 (-289892849689884707199) from by decide +kernel)
      (show Tick cache rate shape 332 193 1 (-6483809252421925694) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 194 1 (9151568414604746463) from by decide +kernel)
      (show Tick cache rate shape 332 195 1 (8884835002886879231) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 196 1 (4250655135606614879) from by decide +kernel)
      (show Tick cache rate shape 332 197 1 (17997523038527101940) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 198 1 (18334703245185424968) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 199 1 (19275548499477614) from by decide +kernel)
      (show Tick cache rate shape 332 200 1 (113761504536552486125) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 201 1 (114797506251528250043) from by decide +kernel)
      (show Tick cache rate shape 332 202 1 (2720627305819240317) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 203 1 (-9322489742641502609) from by decide +kernel)
      (show Tick cache rate shape 332 204 1 (-9370770443269451500) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 205 1 (-2687643767460615623) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 206 1 (-423437273027750988) from by decide +kernel)
      (show Tick cache rate shape 332 207 1 (-397040958721615456) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 208 1 (-1273305141034985) from by decide +kernel)
      (show Tick cache rate shape 332 209 1 (651992279775326446) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 210 1 (675799828773069395) from by decide +kernel)
      (show Tick cache rate shape 332 211 1 (770238325724388389) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 22 40)) 1) y r) := by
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
  exact palm_orders (k:=1) (first:=28086) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=27624) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=56173) (stop:=98264) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 1 22).1/Imin ≤ (57148020076132:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=57148020076132) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 22).2/Imin ≤ (15810035599715:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=15810035599715) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R39
