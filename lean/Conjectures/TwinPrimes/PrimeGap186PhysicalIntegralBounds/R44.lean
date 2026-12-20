import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R59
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

Complete the gate calculation and sum the certified price bounds for row 44.
-/

namespace Outer186.R44
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 59641 else if j=1 then 25312 else if j=2 then 33865 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,33865,64399),source1⟩,
  ⟨(2,25312,72952),source2⟩,
  ⟨(3,59177,39087),source3⟩])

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
      (show Tick cache rr shape 268 212 4 (-375868850771) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 268 216 4 (-3944893375116) from by decide +kernel)
      (show Tick cache rr shape 268 220 4 (-17783518095610) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 224 4 (21266180441823) from by decide +kernel)
      (show Tick cache rr shape 268 228 4 (15305987615211) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 268 232 4 (-2176315781973) from by decide +kernel)
      (show Tick cache rr shape 268 236 4 (-9731098892290) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 240 4 (-4924154370128) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 268 244 4 (-1095659554675) from by decide +kernel)
      (show Tick cache rr shape 268 248 4 (-217195629511) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 252 4 (1124104464427) from by decide +kernel)
      (show Tick cache rr shape 268 256 4 (-3888621661636) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 268 260 4 (6241822241123) from by decide +kernel)
      (show Tick cache rr shape 268 264 1 (232995249628) from by decide +kernel)))))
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
      (show Tick cache rate shape 332 0 1 (43103277195551502502) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 1 1 (32164212788231212204) from by decide +kernel)
      (show Tick cache rate shape 332 2 1 (3902028455566823808) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 3 1 (-3970625047542473939) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 4 1 (627648318221486319) from by decide +kernel)
      (show Tick cache rate shape 332 5 1 (-9953272018508971987) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 6 1 (-613317450125005940) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 7 1 (1067247858058852851) from by decide +kernel)
      (show Tick cache rate shape 332 8 1 (229597367162941353) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 9 1 (-1491196378704589714) from by decide +kernel)
      (show Tick cache rate shape 332 10 1 (-2632488180389137025) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 11 1 (8897390096112433033) from by decide +kernel)
      (show Tick cache rate shape 332 12 1 (-4197860870237857397) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 13 1 (5157670315244971725) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 14 1 (-8109422054030324422) from by decide +kernel)
      (show Tick cache rate shape 332 15 1 (-247863228673011216) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 16 1 (-1078782551779625728) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 17 1 (-559257764447357553) from by decide +kernel)
      (show Tick cache rate shape 332 18 1 (3645906553358554379) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 19 1 (241532034181224720) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 20 1 (2927729574698560357) from by decide +kernel)
      (show Tick cache rate shape 332 21 1 (-3467256915491720853) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 22 1 (-88071705710721652) from by decide +kernel)
      (show Tick cache rate shape 332 23 1 (945238908601690617) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 24 1 (1927356036267971971) from by decide +kernel)
      (show Tick cache rate shape 332 25 1 (-3249720188338520644) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 26 1 (-204243579667152136) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 27 1 (-370546103152693782) from by decide +kernel)
      (show Tick cache rate shape 332 28 1 (562624002978655747) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 29 1 (818751364377093374) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 30 1 (1582422150758235894) from by decide +kernel)
      (show Tick cache rate shape 332 31 1 (-1090321510647045943) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 32 1 (77193066972288389) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 33 1 (328720174837489044) from by decide +kernel)
      (show Tick cache rate shape 332 34 1 (402510194353861772) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 35 1 (-799353999082955407) from by decide +kernel)
      (show Tick cache rate shape 332 36 1 (378811887730023207) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 37 1 (-151954762788425352) from by decide +kernel)
      (show Tick cache rate shape 332 38 1 (-319590271271054914) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 39 1 (-3173052829987316565) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 40 1 (1556136592150157483) from by decide +kernel)
      (show Tick cache rate shape 332 41 1 (683088701464670126) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 42 1 (-304880281131405738) from by decide +kernel)
      (show Tick cache rate shape 332 43 1 (-580005327027084867) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 44 1 (-1285365319107759048) from by decide +kernel)
      (show Tick cache rate shape 332 45 1 (135100866687851516) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 46 1 (273864841638738734) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 47 1 (75029605134878343) from by decide +kernel)
      (show Tick cache rate shape 332 48 1 (570473499709355518) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 49 1 (-133991018629150348) from by decide +kernel)
      (show Tick cache rate shape 332 50 1 (1115396942409468492) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 51 1 (-507281092780365176) from by decide +kernel)
      (show Tick cache rate shape 332 52 1 (60923220341761937) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 53 1 (376516924657347786) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 54 1 (840441923466716826) from by decide +kernel)
      (show Tick cache rate shape 332 55 1 (139635317327310) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 56 1 (-6620977576473836394) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 57 1 (-16147671916361964370) from by decide +kernel)
      (show Tick cache rate shape 332 58 1 (-5754961248758196) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 59 1 (18948781210836809202) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 60 1 (74800551845336148138) from by decide +kernel)
      (show Tick cache rate shape 332 61 1 (120573450141085855) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 62 1 (111319120564822656313) from by decide +kernel)
      (show Tick cache rate shape 332 63 1 (102311382079617729955) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 64 1 (-1474884510137943563) from by decide +kernel)
      (show Tick cache rate shape 332 65 1 (35886077625440075310) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 66 1 (-97653932915748540336) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 67 1 (8153944886092973666) from by decide +kernel)
      (show Tick cache rate shape 332 68 1 (-114605959027703701927) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 69 1 (-68310271251042049594) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 70 1 (3655255757675582601) from by decide +kernel)
      (show Tick cache rate shape 332 71 1 (41219161543613729876) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 72 1 (57308778892812936954) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 73 1 (646715210333514558) from by decide +kernel)
      (show Tick cache rate shape 332 74 1 (31140643397623397263) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 75 1 (-69371966197225575933) from by decide +kernel)
      (show Tick cache rate shape 332 76 1 (-6684560461779031789) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 77 1 (-119907733993709752723) from by decide +kernel)
      (show Tick cache rate shape 332 78 1 (-152531963138795267451) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 79 1 (2373808055774816234) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 80 1 (87086278766090007521) from by decide +kernel)
      (show Tick cache rate shape 332 81 1 (245057971516751024704) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 82 1 (-28321254365154589142) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 83 1 (9350843120490759668) from by decide +kernel)
      (show Tick cache rate shape 332 84 1 (38697027906779649853) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 85 1 (-954786754925274983) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 86 1 (-14111894141972695375) from by decide +kernel)
      (show Tick cache rate shape 332 87 1 (-127047282137282134011) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 88 1 (13657359260566803313) from by decide +kernel)
      (show Tick cache rate shape 332 89 1 (152345608147331710275) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 90 1 (212930250066255609498) from by decide +kernel)
      (show Tick cache rate shape 332 91 1 (339972163261427938) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 92 1 (-5956561601313064803) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 93 1 (-16087451150848973795) from by decide +kernel)
      (show Tick cache rate shape 332 94 1 (168903146007370070) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 95 1 (-311456865434446125182) from by decide +kernel)
      (show Tick cache rate shape 332 96 1 (-92540666188228592259) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 97 1 (-2429246339161107177) from by decide +kernel)
      (show Tick cache rate shape 332 98 1 (20463247015801328696) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 99 1 (19732882939671155483) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 100 1 (18081999774751412199) from by decide +kernel)
      (show Tick cache rate shape 332 101 1 (-46810227355687382891) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 102 1 (89230030537114646456) from by decide +kernel)
      (show Tick cache rate shape 332 103 1 (-20377640193560760229) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 104 1 (383328878908675935261) from by decide +kernel)
      (show Tick cache rate shape 332 105 1 (321734049207630047529) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 106 1 (6906278480831100597) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 107 1 (87348533243543488014) from by decide +kernel)
      (show Tick cache rate shape 332 108 1 (102021042221043712994) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 109 1 (4969874247580330473) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 110 1 (-217478629927931034356) from by decide +kernel)
      (show Tick cache rate shape 332 111 1 (-127275807826372555894) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 112 1 (-1845293172272272564) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 113 1 (9855610479735555249) from by decide +kernel)
      (show Tick cache rate shape 332 114 1 (2808769105518988934) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 115 1 (1939844349010343694) from by decide +kernel)
      (show Tick cache rate shape 332 116 1 (-151646166912941270619) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 117 1 (-291305250415356317121) from by decide +kernel)
      (show Tick cache rate shape 332 118 1 (312975876342680913) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 119 1 (89719946159499462062) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 120 1 (-154230365426100074170) from by decide +kernel)
      (show Tick cache rate shape 332 121 1 (7856231563848407369) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 122 1 (-3732294783338934269) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 123 1 (-33191655292134855796) from by decide +kernel)
      (show Tick cache rate shape 332 124 1 (8589315716452799263) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 125 1 (-13302464901473177728) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 126 1 (-50518235672263434959) from by decide +kernel)
      (show Tick cache rate shape 332 127 1 (-4264697694315308896) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 128 1 (-348258254100909128254) from by decide +kernel)
      (show Tick cache rate shape 332 129 1 (-185913883773738193384) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 130 1 (-16244657100057202848) from by decide +kernel)
      (show Tick cache rate shape 332 131 1 (62039770103696056261) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 132 1 (-129713256754363944522) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 133 1 (2195180240753381437) from by decide +kernel)
      (show Tick cache rate shape 332 134 1 (-3167219068883472565) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 135 1 (17518092928408914053) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 136 1 (-2982569341075119393) from by decide +kernel)
      (show Tick cache rate shape 332 137 1 (149341905062114682979) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 138 1 (252035934297133570421) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 139 1 (-572071824198144184) from by decide +kernel)
      (show Tick cache rate shape 332 140 1 (265031394706074592336) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 141 1 (292970138616528124812) from by decide +kernel)
      (show Tick cache rate shape 332 142 1 (6216004549234261850) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 143 1 (-221744464021547856427) from by decide +kernel)
      (show Tick cache rate shape 332 144 1 (-283317564202591818189) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 145 1 (-2067410906598837104) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 146 1 (8656852141622072584) from by decide +kernel)
      (show Tick cache rate shape 332 147 1 (20494584145442324958) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 148 1 (1754660389771679718) from by decide +kernel)
      (show Tick cache rate shape 332 149 1 (-129108583842742272053) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 150 1 (-242496842171299145913) from by decide +kernel)
      (show Tick cache rate shape 332 151 1 (33688993812584871) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 152 1 (4516671931837152456) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 153 1 (14907346436093022735) from by decide +kernel)
      (show Tick cache rate shape 332 154 1 (-110519610805909605) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 155 1 (17051502472758486227) from by decide +kernel)
      (show Tick cache rate shape 332 156 1 (27338043124003666443) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 157 1 (-8974222016634125) from by decide +kernel)
      (show Tick cache rate shape 332 158 1 (201417093408787472945) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 159 1 (250674703512974363705) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 160 1 (717484374301353454) from by decide +kernel)
      (show Tick cache rate shape 332 161 1 (14168151195092523863) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 162 1 (66540486197648643764) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 163 1 (1568830152150263453) from by decide +kernel)
      (show Tick cache rate shape 332 164 1 (1578196362360707749) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 165 1 (8453050907366845424) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 166 1 (922622589185892477) from by decide +kernel)
      (show Tick cache rate shape 332 167 1 (-15736708884059415791) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 168 1 (-66375721500260617345) from by decide +kernel)
      (show Tick cache rate shape 332 169 1 (-2681066203956570962) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 170 1 (16645019044172005696) from by decide +kernel)
      (show Tick cache rate shape 332 171 1 (72052738590478218309) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 172 1 (967213963889337954) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 173 1 (-1371214779558771562) from by decide +kernel)
      (show Tick cache rate shape 332 174 1 (-8497594945319201711) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 175 1 (-787503479396147207) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 176 1 (-410344153519498768497) from by decide +kernel)
      (show Tick cache rate shape 332 177 1 (-466059293863229699500) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 178 1 (-2361752173352081204) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 179 1 (327420141834319994827) from by decide +kernel)
      (show Tick cache rate shape 332 180 1 (423506081238123045238) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 181 1 (854931974736067852) from by decide +kernel)
      (show Tick cache rate shape 332 182 1 (-12783802107350674622) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 183 1 (-24259361818706738710) from by decide +kernel)
      (show Tick cache rate shape 332 184 1 (-667805290071461068) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 185 1 (-17135726758285630758) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 186 1 (-24801449435422792655) from by decide +kernel)
      (show Tick cache rate shape 332 187 1 (13095137185165696) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 188 1 (210808806004789841169) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 189 1 (221803080972381563693) from by decide +kernel)
      (show Tick cache rate shape 332 190 1 (1981357085609110782) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 191 1 (-340147717330221392269) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 192 1 (-410100339923620606747) from by decide +kernel)
      (show Tick cache rate shape 332 193 1 (-1434359027821300178) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 194 1 (13213313815862607580) from by decide +kernel)
      (show Tick cache rate shape 332 195 1 (24782707400276952053) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 196 1 (1139234394421728782) from by decide +kernel)
      (show Tick cache rate shape 332 197 1 (13297709585152770946) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 198 1 (21128424637672451098) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 199 1 (4245582632979669) from by decide +kernel)
      (show Tick cache rate shape 332 200 1 (141311147319255169290) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 201 1 (198461660414501052395) from by decide +kernel)
      (show Tick cache rate shape 332 202 1 (706844209587310868) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 203 1 (-11248192589160834498) from by decide +kernel)
      (show Tick cache rate shape 332 204 1 (-30060607653818337401) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 205 1 (-663178914103806181) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 206 1 (-505889974274804151) from by decide +kernel)
      (show Tick cache rate shape 332 207 1 (-874250189882169609) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 208 1 (886592417894827) from by decide +kernel)
      (show Tick cache rate shape 332 209 1 (706781212212044927) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 210 1 (2396886795030459667) from by decide +kernel)
      (show Tick cache rate shape 332 211 1 (207535711353468933) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 27 40)) 1) y r) := by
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
  exact palm_orders (k:=1) (first:=33865) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=25312) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=59641) (stop:=98264) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 1 27).1/Imin ≤ (44981355032435:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=44981355032435) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 27).2/Imin ≤ (11577030541299:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=11577030541299) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R44
