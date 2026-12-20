import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R60Values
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

Complete the gate calculation and sum the certified price bounds for row 47.
-/

namespace Outer186.R47
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 61721 else if j=1 then 23463 else if j=2 then 37333 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,37333,60931),source1⟩,
  ⟨(2,23463,74801),source2⟩,
  ⟨(3,60796,37468),source3⟩])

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
      (show Tick cache rr shape 268 212 4 (-387989872195) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 268 216 4 (-4654256038305) from by decide +kernel)
      (show Tick cache rr shape 268 220 4 (-20921492320211) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 224 4 (24716241622244) from by decide +kernel)
      (show Tick cache rr shape 268 228 4 (18230330346256) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 268 232 4 (-2291260029127) from by decide +kernel)
      (show Tick cache rr shape 268 236 4 (-11452616904933) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 240 4 (-6138591550772) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 268 244 4 (-1206018976875) from by decide +kernel)
      (show Tick cache rr shape 268 248 4 (-269407532712) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 252 4 (1272936802947) from by decide +kernel)
      (show Tick cache rr shape 268 256 4 (-4511316793599) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 268 260 4 (7359313138878) from by decide +kernel)
      (show Tick cache rr shape 268 264 1 (292089652668) from by decide +kernel)))))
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
      (show Tick cache rate shape 332 0 1 (54607662979300199331) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 1 1 (30575494235250595017) from by decide +kernel)
      (show Tick cache rate shape 332 2 1 (3807969433352244042) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 3 1 (-7455497826055851254) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 4 1 (583941874793113746) from by decide +kernel)
      (show Tick cache rate shape 332 5 1 (-8328190055135873257) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 6 1 (-112876397511311762) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 7 1 (818611599537477885) from by decide +kernel)
      (show Tick cache rate shape 332 8 1 (151745983296219229) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 9 1 (-1049326141368270895) from by decide +kernel)
      (show Tick cache rate shape 332 10 1 (-2268974820927550191) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 11 1 (6542108759672685336) from by decide +kernel)
      (show Tick cache rate shape 332 12 1 (-4066070420590682408) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 13 1 (6667612495372447760) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 14 1 (-7606759877559811465) from by decide +kernel)
      (show Tick cache rate shape 332 15 1 (-156638762299201061) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 16 1 (-763988074370036731) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 17 1 (-566133285219464396) from by decide +kernel)
      (show Tick cache rate shape 332 18 1 (2771748569212734432) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 19 1 (157219255858963002) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 20 1 (2194104335475394517) from by decide +kernel)
      (show Tick cache rate shape 332 21 1 (-2414292750418897575) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 22 1 (-306931729135742114) from by decide +kernel)
      (show Tick cache rate shape 332 23 1 (650296546246578762) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 24 1 (1531454993485581688) from by decide +kernel)
      (show Tick cache rate shape 332 25 1 (-2295346766273662561) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 26 1 (-135091030939613648) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 27 1 (-282821271362628215) from by decide +kernel)
      (show Tick cache rate shape 332 28 1 (381807019111264241) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 29 1 (552186677696988079) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 30 1 (1201242698809186278) from by decide +kernel)
      (show Tick cache rate shape 332 31 1 (-749780889799001703) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 32 1 (46867792821348603) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 33 1 (216943929275362077) from by decide +kernel)
      (show Tick cache rate shape 332 34 1 (289167008306934322) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 35 1 (-554923788640119855) from by decide +kernel)
      (show Tick cache rate shape 332 36 1 (246445963297179101) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 37 1 (-95102355942255815) from by decide +kernel)
      (show Tick cache rate shape 332 38 1 (-217255410978790134) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 39 1 (-2326694319984242064) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 40 1 (1069784939191631184) from by decide +kernel)
      (show Tick cache rate shape 332 41 1 (481939543880881548) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 42 1 (-201424224106597506) from by decide +kernel)
      (show Tick cache rate shape 332 43 1 (-383826628284580110) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 44 1 (-923905762903228829) from by decide +kernel)
      (show Tick cache rate shape 332 45 1 (86111823101178008) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 46 1 (189354945697535347) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 47 1 (48386144973799362) from by decide +kernel)
      (show Tick cache rate shape 332 48 1 (388783117777727041) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 49 1 (-87987364436141678) from by decide +kernel)
      (show Tick cache rate shape 332 50 1 (803217277476582715) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 51 1 (-351916768639359215) from by decide +kernel)
      (show Tick cache rate shape 332 52 1 (40754973878825718) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 53 1 (201120965415286344) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 54 1 (698101960649775132) from by decide +kernel)
      (show Tick cache rate shape 332 55 1 (83866960621670) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 56 1 (-3645556289610691709) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 57 1 (-16500524896673855635) from by decide +kernel)
      (show Tick cache rate shape 332 58 1 (-3810560177465392) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 59 1 (7534942949378138564) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 60 1 (106315514299363153481) from by decide +kernel)
      (show Tick cache rate shape 332 61 1 (85415188732693574) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 62 1 (93994829296704695973) from by decide +kernel)
      (show Tick cache rate shape 332 63 1 (58661815036645719664) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 64 1 (-1079545940455761993) from by decide +kernel)
      (show Tick cache rate shape 332 65 1 (81892771317318473026) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 66 1 (-163243617890423940338) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 67 1 (6067432320407255568) from by decide +kernel)
      (show Tick cache rate shape 332 68 1 (-131185625563470839360) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 69 1 (-33850757431930659867) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 70 1 (3173097603046919441) from by decide +kernel)
      (show Tick cache rate shape 332 71 1 (39897631717700103408) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 72 1 (78833219828859229501) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 73 1 (592937149064407930) from by decide +kernel)
      (show Tick cache rate shape 332 74 1 (62095166304669119798) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 75 1 (-168767557001935236924) from by decide +kernel)
      (show Tick cache rate shape 332 76 1 (-5994789479537149781) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 77 1 (-121605231708829066471) from by decide +kernel)
      (show Tick cache rate shape 332 78 1 (-198525674217476654610) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 79 1 (2175168188698988261) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 80 1 (11911692310263719377) from by decide +kernel)
      (show Tick cache rate shape 332 81 1 (289102170506404465027) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 82 1 (-22377285408960562145) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 83 1 (7060589133629765718) from by decide +kernel)
      (show Tick cache rate shape 332 84 1 (78576653716278837403) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 85 1 (-882103876974334236) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 86 1 (26944343876266732116) from by decide +kernel)
      (show Tick cache rate shape 332 87 1 (-215200005669906329411) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 88 1 (10807789444732888606) from by decide +kernel)
      (show Tick cache rate shape 332 89 1 (147335705846638999538) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 90 1 (296194247299112136378) from by decide +kernel)
      (show Tick cache rate shape 332 91 1 (314613878438932353) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 92 1 (-10567630793890955140) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 93 1 (-42620768746251366658) from by decide +kernel)
      (show Tick cache rate shape 332 94 1 (163003248658725108) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 95 1 (-336420520511739430513) from by decide +kernel)
      (show Tick cache rate shape 332 96 1 (105619297003147210574) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 97 1 (-1563943918162101215) from by decide +kernel)
      (show Tick cache rate shape 332 98 1 (34298117160283709611) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 99 1 (89064711423146967026) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 100 1 (15189348713720493571) from by decide +kernel)
      (show Tick cache rate shape 332 101 1 (-97579655072672960845) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 102 1 (208691723772718572798) from by decide +kernel)
      (show Tick cache rate shape 332 103 1 (-16682130926232027598) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 104 1 (396021020345955106236) from by decide +kernel)
      (show Tick cache rate shape 332 105 1 (283859690186238923889) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 106 1 (5035170623135949225) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 107 1 (92881602671670924116) from by decide +kernel)
      (show Tick cache rate shape 332 108 1 (125750156333344744985) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 109 1 (4021732344787411260) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 110 1 (-250754821022020338807) from by decide +kernel)
      (show Tick cache rate shape 332 111 1 (-62777452948758264951) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 112 1 (-1013070531913352368) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 113 1 (25526141922387954348) from by decide +kernel)
      (show Tick cache rate shape 332 114 1 (3440286417721234846) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 115 1 (1388109024195886474) from by decide +kernel)
      (show Tick cache rate shape 332 116 1 (-102341180973413009064) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 117 1 (-340551061170415333080) from by decide +kernel)
      (show Tick cache rate shape 332 118 1 (215968140601564689) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 119 1 (146492047087382355031) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 120 1 (-353168538577710521648) from by decide +kernel)
      (show Tick cache rate shape 332 121 1 (5882684761024978568) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 122 1 (3991579259336145371) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 123 1 (-91161300574005473910) from by decide +kernel)
      (show Tick cache rate shape 332 124 1 (6979974740293843004) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 125 1 (-10934736306268521752) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 126 1 (-98036902893261978364) from by decide +kernel)
      (show Tick cache rate shape 332 127 1 (-3413253914594737875) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 128 1 (-404891406854904338386) from by decide +kernel)
      (show Tick cache rate shape 332 129 1 (-68963205974890954907) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 130 1 (-12418720319703472995) from by decide +kernel)
      (show Tick cache rate shape 332 131 1 (121823297663455357423) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 132 1 (-319727736515528867418) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 133 1 (1104893947568477018) from by decide +kernel)
      (show Tick cache rate shape 332 134 1 (-15335425758395630444) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 135 1 (52867074692257465480) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 136 1 (-2238055801510164502) from by decide +kernel)
      (show Tick cache rate shape 332 137 1 (109322814958719122415) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 138 1 (292579736406274982701) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 139 1 (-418810643370725449) from by decide +kernel)
      (show Tick cache rate shape 332 140 1 (269440473312686998942) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 141 1 (327870089726794963430) from by decide +kernel)
      (show Tick cache rate shape 332 142 1 (4738984095209934994) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 143 1 (-225086992142128465938) from by decide +kernel)
      (show Tick cache rate shape 332 144 1 (-372629014722637865960) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 145 1 (-1321494241655726865) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 146 1 (16841139263675548762) from by decide +kernel)
      (show Tick cache rate shape 332 147 1 (52546673859079172292) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 148 1 (1301921930624302954) from by decide +kernel)
      (show Tick cache rate shape 332 149 1 (-96280464417126874420) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 150 1 (-327834160810975117749) from by decide +kernel)
      (show Tick cache rate shape 332 151 1 (4211057937910292) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 152 1 (6684055396497865437) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 153 1 (42273339369750278438) from by decide +kernel)
      (show Tick cache rate shape 332 154 1 (-81356141542432286) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 155 1 (11551932424058507096) from by decide +kernel)
      (show Tick cache rate shape 332 156 1 (24419305316993199650) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 157 1 (-6604815349822303) from by decide +kernel)
      (show Tick cache rate shape 332 158 1 (170776993230565448618) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 159 1 (254644404170046303369) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 160 1 (478411316243992038) from by decide +kernel)
      (show Tick cache rate shape 332 161 1 (12802326398018417514) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 162 1 (124256856119716530180) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 163 1 (1145254274710370384) from by decide +kernel)
      (show Tick cache rate shape 332 164 1 (981061985763779058) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 165 1 (21105453171376340595) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 166 1 (730462361569000813) from by decide +kernel)
      (show Tick cache rate shape 332 167 1 (-14356435407948791753) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 168 1 (-123021659488606399792) from by decide +kernel)
      (show Tick cache rate shape 332 169 1 (-2019879152117164717) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 170 1 (13076259225284217271) from by decide +kernel)
      (show Tick cache rate shape 332 171 1 (148193253560028135644) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 172 1 (613402501897204632) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 173 1 (-1793726651784486533) from by decide +kernel)
      (show Tick cache rate shape 332 174 1 (-24246051426139745442) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 175 1 (-577627890472661459) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 176 1 (-370530665096371481072) from by decide +kernel)
      (show Tick cache rate shape 332 177 1 (-470470533355781782806) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 178 1 (-1639491758175102533) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 179 1 (299671236106228880452) from by decide +kernel)
      (show Tick cache rate shape 332 180 1 (504769786238673604691) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 181 1 (505555610866761058) from by decide +kernel)
      (show Tick cache rate shape 332 182 1 (-25068659817241023734) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 183 1 (-64122625233046804702) from by decide +kernel)
      (show Tick cache rate shape 332 184 1 (-451897769591763131) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 185 1 (-12427215370395968110) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 186 1 (-22031258354319402746) from by decide +kernel)
      (show Tick cache rate shape 332 187 1 (10136029911145291) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 188 1 (202363248616761093902) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 189 1 (224407824325505650566) from by decide +kernel)
      (show Tick cache rate shape 332 190 1 (1421458555042418928) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 191 1 (-329830167685846452061) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 192 1 (-490194821544267305980) from by decide +kernel)
      (show Tick cache rate shape 332 193 1 (-877857946402239008) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 194 1 (26945057676923601186) from by decide +kernel)
      (show Tick cache rate shape 332 195 1 (64106815066247759681) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 196 1 (795666239514495269) from by decide +kernel)
      (show Tick cache rate shape 332 197 1 (9886319295041786406) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 198 1 (21733286560250663641) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 199 1 (3032475960691688) from by decide +kernel)
      (show Tick cache rate shape 332 200 1 (136863546555704798451) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 201 1 (279285922903982940230) from by decide +kernel)
      (show Tick cache rate shape 332 202 1 (496021552920899707) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 203 1 (-20941529912218853166) from by decide +kernel)
      (show Tick cache rate shape 332 204 1 (-80726240732315159704) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 205 1 (-436511971055237046) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 206 1 (-837508333402933913) from by decide +kernel)
      (show Tick cache rate shape 332 207 1 (-2232889345439277664) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 208 1 (949548403323847) from by decide +kernel)
      (show Tick cache rate shape 332 209 1 (1821144678488277355) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 210 1 (7277617186258940437) from by decide +kernel)
      (show Tick cache rate shape 332 211 1 (143662671257584635) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 30 40)) 1) y r) := by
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
  exact palm_orders (k:=1) (first:=37333) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=23463) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=61721) (stop:=98264) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 1 30).1/Imin ≤ (50573740961589:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=50573740961589) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 30).2/Imin ≤ (12808689167903:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=12808689167903) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R47
