import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R58Proof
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

Complete the gate calculation and sum the certified price bounds for row 42.
-/

namespace Outer186.R42
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 58254 else if j=1 then 26237 else if j=2 then 31554 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,31554,66710),source1⟩,
  ⟨(2,26237,72027),source2⟩,
  ⟨(3,57791,40473),source3⟩])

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
      (show Tick cache rr shape 269 212 4 (-283307963211) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 269 216 4 (-2696809140660) from by decide +kernel)
      (show Tick cache rr shape 269 220 4 (-12185106834284) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 224 4 (14721429429594) from by decide +kernel)
      (show Tick cache rr shape 269 228 4 (10386388514142) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 269 232 4 (-1624571909196) from by decide +kernel)
      (show Tick cache rr shape 269 236 4 (-6672006920927) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 240 4 (-3205979954808) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 269 244 4 (-796825535534) from by decide +kernel)
      (show Tick cache rr shape 269 248 4 (-142394073303) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 252 4 (797982923855) from by decide +kernel)
      (show Tick cache rr shape 269 256 4 (-2702718639647) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 269 260 4 (4276287726039) from by decide +kernel)
      (show Tick cache rr shape 269 264 1 (151158444171) from by decide +kernel)))))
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
      (show Tick cache rate shape 332 0 1 (54602488416158254284) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 1 1 (51268520190983158815) from by decide +kernel)
      (show Tick cache rate shape 332 2 1 (6145431032594184412) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 3 1 (-1304355017746164048) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 4 1 (1016921595413682822) from by decide +kernel)
      (show Tick cache rate shape 332 5 1 (-17506180363869552008) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 6 1 (-1731491697920736979) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 7 1 (1990606519351070291) from by decide +kernel)
      (show Tick cache rate shape 332 8 1 (473214140900919381) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 9 1 (-2946827873613316908) from by decide +kernel)
      (show Tick cache rate shape 332 10 1 (-4479498218587525386) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 11 1 (17078901601899196826) from by decide +kernel)
      (show Tick cache rate shape 332 12 1 (-6620114113093918841) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 13 1 (5595496594182585351) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 14 1 (-13133939571360703598) from by decide +kernel)
      (show Tick cache rate shape 332 15 1 (-526415007915950504) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 16 1 (-2132543614143131075) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 17 1 (-812203566826046575) from by decide +kernel)
      (show Tick cache rate shape 332 18 1 (6902238203105351407) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 19 1 (501885106582190802) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 20 1 (5542411010537862279) from by decide +kernel)
      (show Tick cache rate shape 332 21 1 (-6920259751180665897) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 22 1 (242233184310505611) from by decide +kernel)
      (show Tick cache rate shape 332 23 1 (1897999676137461705) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 24 1 (3509816664573596171) from by decide +kernel)
      (show Tick cache rate shape 332 25 1 (-6404041457511372541) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 26 1 (-419321224947111345) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 27 1 (-691262152541653599) from by decide +kernel)
      (show Tick cache rate shape 332 28 1 (1134538862793418522) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 29 1 (1665322749701951266) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 30 1 (2979683842249661889) from by decide +kernel)
      (show Tick cache rate shape 332 31 1 (-2212337323618934183) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 32 1 (168420742795058168) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 33 1 (683006316181883651) from by decide +kernel)
      (show Tick cache rate shape 332 34 1 (794644566060920691) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 35 1 (-1591230605051028268) from by decide +kernel)
      (show Tick cache rate shape 332 36 1 (790896029213531430) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 37 1 (-324227762982668910) from by decide +kernel)
      (show Tick cache rate shape 332 38 1 (-649498738133563116) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 39 1 (-6102562638515593544) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 40 1 (3139578804543131797) from by decide +kernel)
      (show Tick cache rate shape 332 41 1 (1343308952266733038) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 42 1 (-629105619632447524) from by decide +kernel)
      (show Tick cache rate shape 332 43 1 (-1195960072676539952) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 44 1 (-2522124998730735039) from by decide +kernel)
      (show Tick cache rate shape 332 45 1 (284432795877576039) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 46 1 (549500641270487915) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 47 1 (156605165872125819) from by decide +kernel)
      (show Tick cache rate shape 332 48 1 (1150892290782273377) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 49 1 (-275985929137540808) from by decide +kernel)
      (show Tick cache rate shape 332 50 1 (2173861947007525978) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 51 1 (-1010006063575796814) from by decide +kernel)
      (show Tick cache rate shape 332 52 1 (123799751055012950) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 53 1 (757783557063457963) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 54 1 (1237902273657691287) from by decide +kernel)
      (show Tick cache rate shape 332 55 1 (299969218317732) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 56 1 (-12617196864637003211) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 57 1 (-21349403560283847962) from by decide +kernel)
      (show Tick cache rate shape 332 58 1 (-11611959757701242) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 59 1 (37122856703820863727) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 60 1 (81842252254552976476) from by decide +kernel)
      (show Tick cache rate shape 332 61 1 (233845718388415808) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 62 1 (166962767474644685663) from by decide +kernel)
      (show Tick cache rate shape 332 63 1 (165090909051792693985) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 64 1 (-2820919789511945189) from by decide +kernel)
      (show Tick cache rate shape 332 65 1 (25342189139742160833) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 66 1 (-77914090237399475280) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 67 1 (15506863391189541663) from by decide +kernel)
      (show Tick cache rate shape 332 68 1 (-143382327265895107374) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 69 1 (-110155073514288830338) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 70 1 (6211913602114609656) from by decide +kernel)
      (show Tick cache rate shape 332 71 1 (53319861775879541602) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 72 1 (63155932579129519089) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 73 1 (1065273104116742453) from by decide +kernel)
      (show Tick cache rate shape 332 74 1 (25430665128538986571) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 75 1 (-40866355475487176016) from by decide +kernel)
      (show Tick cache rate shape 332 76 1 (-11126440874773140697) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 77 1 (-151253153747310221382) from by decide +kernel)
      (show Tick cache rate shape 332 78 1 (-170598315343544658276) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 79 1 (3871803902146264350) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 80 1 (149346486720029438357) from by decide +kernel)
      (show Tick cache rate shape 332 81 1 (271051360830184117271) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 82 1 (-51759456710196187184) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 83 1 (14143125670862979268) from by decide +kernel)
      (show Tick cache rate shape 332 84 1 (31545027830368380584) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 85 1 (-1546412604268855509) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 86 1 (-36571290769898194142) from by decide +kernel)
      (show Tick cache rate shape 332 87 1 (-114250137197346494387) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 88 1 (24940118792628748613) from by decide +kernel)
      (show Tick cache rate shape 332 89 1 (198683912601577833768) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 90 1 (235148525497271477864) from by decide +kernel)
      (show Tick cache rate shape 332 91 1 (577181670162294051) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 92 1 (-7054878345033543416) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 93 1 (-11571325884765748533) from by decide +kernel)
      (show Tick cache rate shape 332 94 1 (256329976974908648) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 95 1 (-412740278066424445268) from by decide +kernel)
      (show Tick cache rate shape 332 96 1 (-253525205081048999057) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 97 1 (-5070863920546104287) from by decide +kernel)
      (show Tick cache rate shape 332 98 1 (22523376849289264337) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 99 1 (14125320036630451349) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 100 1 (31648679050337549115) from by decide +kernel)
      (show Tick cache rate shape 332 101 1 (-37894875199219985671) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 102 1 (52025229389479407834) from by decide +kernel)
      (show Tick cache rate shape 332 103 1 (-36327196346068547114) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 104 1 (513257297637689101989) from by decide +kernel)
      (show Tick cache rate shape 332 105 1 (463483738697561868449) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 106 1 (13360974750888396384) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 107 1 (107519616321078724367) from by decide +kernel)
      (show Tick cache rate shape 332 108 1 (115746501167373482480) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 109 1 (8925069743222367408) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 110 1 (-272879602377424516307) from by decide +kernel)
      (show Tick cache rate shape 332 111 1 (-206508011394274648412) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 112 1 (-4107477423738851949) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 113 1 (7973341552758717193) from by decide +kernel)
      (show Tick cache rate shape 332 114 1 (1302500419341024577) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 115 1 (3787936549429050891) from by decide +kernel)
      (show Tick cache rate shape 332 116 1 (-250566661170806226120) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 117 1 (-363041226173684423431) from by decide +kernel)
      (show Tick cache rate shape 332 118 1 (623442070554862634) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 119 1 (88549877943233244409) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 120 1 (-83822815435067419494) from by decide +kernel)
      (show Tick cache rate shape 332 121 1 (14913128073719146058) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 122 1 (-8496555781818928457) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 123 1 (-24704407943440501221) from by decide +kernel)
      (show Tick cache rate shape 332 124 1 (15389884628706998547) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 125 1 (-19534779055347136381) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 126 1 (-41560061642896963410) from by decide +kernel)
      (show Tick cache rate shape 332 127 1 (-7713337329737101596) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 128 1 (-433183582572806246860) from by decide +kernel)
      (show Tick cache rate shape 332 129 1 (-316098782314920242606) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 130 1 (-30413893207175557593) from by decide +kernel)
      (show Tick cache rate shape 332 131 1 (51558666472322997420) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 132 1 (-75960056358647763805) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 133 1 (4977077190184994027) from by decide +kernel)
      (show Tick cache rate shape 332 134 1 (456556342973280069) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 135 1 (13212303647244173101) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 136 1 (-5632661523520350348) from by decide +kernel)
      (show Tick cache rate shape 332 137 1 (234052042447547275248) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 138 1 (314084224676511700741) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 139 1 (-1100051845385330780) from by decide +kernel)
      (show Tick cache rate shape 332 140 1 (341928741136808439971) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 141 1 (357971021323027009433) from by decide +kernel)
      (show Tick cache rate shape 332 142 1 (11650952367866354652) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 143 1 (-281958295743958951334) from by decide +kernel)
      (show Tick cache rate shape 332 144 1 (-317699028424399902133) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 145 1 (-4265845437783000829) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 146 1 (9777000980310252922) from by decide +kernel)
      (show Tick cache rate shape 332 147 1 (14774964483352761923) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 148 1 (3334095975677144276) from by decide +kernel)
      (show Tick cache rate shape 332 149 1 (-197198108816677716926) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 150 1 (-278120986461504506787) from by decide +kernel)
      (show Tick cache rate shape 332 151 1 (95869848266101415) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 152 1 (5735968928424428015) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 153 1 (10089712767607906593) from by decide +kernel)
      (show Tick cache rate shape 332 154 1 (-211078127495041244) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 155 1 (29336732517445071513) from by decide +kernel)
      (show Tick cache rate shape 332 156 1 (38930491729144880465) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 157 1 (-16681242298501522) from by decide +kernel)
      (show Tick cache rate shape 332 158 1 (299616747710845188438) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 159 1 (337915082377153759039) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 160 1 (1473597795594644045) from by decide +kernel)
      (show Tick cache rate shape 332 161 1 (22181704631520205392) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 162 1 (55190679602365203838) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 163 1 (3028623152014511695) from by decide +kernel)
      (show Tick cache rate shape 332 164 1 (2659032648991724803) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 165 1 (6530001606164073946) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 166 1 (1680528479010697155) from by decide +kernel)
      (show Tick cache rate shape 332 167 1 (-23807016323086616266) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 168 1 (-55221168087242422767) from by decide +kernel)
      (show Tick cache rate shape 332 169 1 (-5062632634272773240) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 170 1 (25579218531440676485) from by decide +kernel)
      (show Tick cache rate shape 332 171 1 (58642327222215581480) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 172 1 (2002104429961712917) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 173 1 (-2328542610703377514) from by decide +kernel)
      (show Tick cache rate shape 332 174 1 (-6389890185174965059) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 175 1 (-1506609866197720722) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 176 1 (-583150403613701252894) from by decide +kernel)
      (show Tick cache rate shape 332 177 1 (-623674157159756026437) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 178 1 (-4726768158276250235) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 179 1 (454955688883356149539) from by decide +kernel)
      (show Tick cache rate shape 332 180 1 (518073085717946755714) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 181 1 (1865016775725287766) from by decide +kernel)
      (show Tick cache rate shape 332 182 1 (-13603757533210099070) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 183 1 (-16417288170839939814) from by decide +kernel)
      (show Tick cache rate shape 332 184 1 (-1353948778587092440) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 185 1 (-28057249614590223127) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 186 1 (-35026702139019984251) from by decide +kernel)
      (show Tick cache rate shape 332 187 1 (23755944189986833) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 188 1 (286747201744642333578) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 189 1 (293170265971560218456) from by decide +kernel)
      (show Tick cache rate shape 332 190 1 (3877274940953955775) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 191 1 (-453368127323420128290) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 192 1 (-495539110868060314934) from by decide +kernel)
      (show Tick cache rate shape 332 193 1 (-3058948979746974453) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 194 1 (13898244573649639844) from by decide +kernel)
      (show Tick cache rate shape 332 195 1 (17112462902998223161) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 196 1 (2258840196756544238) from by decide +kernel)
      (show Tick cache rate shape 332 197 1 (21130371818251426444) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 198 1 (27465560310194414656) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 199 1 (8708495332788042) from by decide +kernel)
      (show Tick cache rate shape 332 200 1 (185741568418288126886) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 201 1 (219638064199599692927) from by decide +kernel)
      (show Tick cache rate shape 332 202 1 (1408799840200370193) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 203 1 (-13136901957143798014) from by decide +kernel)
      (show Tick cache rate shape 332 204 1 (-21539161755239345743) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 205 1 (-1358158951508033993) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 206 1 (-563051171917853237) from by decide +kernel)
      (show Tick cache rate shape 332 207 1 (-538844871884352276) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 208 1 (1039532858134211) from by decide +kernel)
      (show Tick cache rate shape 332 209 1 (839040099003094777) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 210 1 (1801642456463146739) from by decide +kernel)
      (show Tick cache rate shape 332 211 1 (412126209533591589) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 25 40)) 1) y r) := by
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
  exact palm_orders (k:=1) (first:=31554) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=26237) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=58254) (stop:=98264) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 1 25).1/Imin ≤ (62684551010344:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=62684551010344) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 25).2/Imin ≤ (16455348517458:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=16455348517458) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R42
