import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R65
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

Complete the gate calculation and sum the certified price bounds for row 43.
-/

namespace Outer186.R43
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 58947 else if j=1 then 25775 else if j=2 then 32710 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,32710,65554),source1⟩,
  ⟨(2,25775,72489),source2⟩,
  ⟨(3,58485,39779),source3⟩])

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
      (show Tick cache rr shape 269 212 4 (-233511874293) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 269 216 4 (-2340785684344) from by decide +kernel)
      (show Tick cache rr shape 269 220 4 (-10560109132616) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 224 4 (12689526845223) from by decide +kernel)
      (show Tick cache rr shape 269 228 4 (9048287886721) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 269 232 4 (-1345952302536) from by decide +kernel)
      (show Tick cache rr shape 269 236 4 (-5781221308474) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 240 4 (-2856355482236) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 269 244 4 (-668834449738) from by decide +kernel)
      (show Tick cache rr shape 269 248 4 (-126328593074) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 269 252 4 (678689997224) from by decide +kernel)
      (show Tick cache rr shape 269 256 4 (-2324598356011) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 269 260 4 (3706524751789) from by decide +kernel)
      (show Tick cache rr shape 269 264 1 (134882899009) from by decide +kernel)))))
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
      (show Tick cache rate shape 332 0 1 (49460275329553215030) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 1 1 (41132780500240136265) from by decide +kernel)
      (show Tick cache rate shape 332 2 1 (4956915763100447631) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 3 1 (-3204398569251359172) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 4 1 (808793853743050387) from by decide +kernel)
      (show Tick cache rate shape 332 5 1 (-13331575162771698603) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 6 1 (-1055857889759711671) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 7 1 (1470828555835948321) from by decide +kernel)
      (show Tick cache rate shape 332 8 1 (332196749606240511) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 9 1 (-2113730803066384487) from by decide +kernel)
      (show Tick cache rate shape 332 10 1 (-3474982785424517162) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 11 1 (12433751121608419269) from by decide +kernel)
      (show Tick cache rate shape 332 12 1 (-5338732460672424482) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 13 1 (5635073854394973010) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 14 1 (-10441591271895343961) from by decide +kernel)
      (show Tick cache rate shape 332 15 1 (-363922783156845951) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 16 1 (-1528723167060356585) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 17 1 (-688387279739495985) from by decide +kernel)
      (show Tick cache rate shape 332 18 1 (5056530204442073553) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 19 1 (350927973776798453) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 20 1 (4064352232454600729) from by decide +kernel)
      (show Tick cache rate shape 332 21 1 (-4937266640541005795) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 22 1 (23318481722340865) from by decide +kernel)
      (show Tick cache rate shape 332 23 1 (1350208965867242476) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 24 1 (2625491504281304836) from by decide +kernel)
      (show Tick cache rate shape 332 25 1 (-4600012003127496641) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 26 1 (-295046107104711892) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 27 1 (-510871878878615996) from by decide +kernel)
      (show Tick cache rate shape 332 28 1 (805677311874762970) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 29 1 (1176966401430969288) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 30 1 (2190376968224315769) from by decide +kernel)
      (show Tick cache rate shape 332 31 1 (-1563930938695235869) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 32 1 (114841168241026188) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 33 1 (477179540849014558) from by decide +kernel)
      (show Tick cache rate shape 332 34 1 (569567723260172793) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 35 1 (-1137304025383310700) from by decide +kernel)
      (show Tick cache rate shape 332 36 1 (551444999331701154) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 37 1 (-223654009816419853) from by decide +kernel)
      (show Tick cache rate shape 332 38 1 (-459038071463689794) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 39 1 (-4438403940851589700) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 40 1 (2227123217264570166) from by decide +kernel)
      (show Tick cache rate shape 332 41 1 (966246999975504610) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 42 1 (-441340182094946357) from by decide +kernel)
      (show Tick cache rate shape 332 43 1 (-839267874965293179) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 44 1 (-1814430974179633766) from by decide +kernel)
      (show Tick cache rate shape 332 45 1 (197571440780142505) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 46 1 (390966594450189078) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 47 1 (109269625899741638) from by decide +kernel)
      (show Tick cache rate shape 332 48 1 (816885907156559235) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 49 1 (-193898147217331801) from by decide +kernel)
      (show Tick cache rate shape 332 50 1 (1570139062142224718) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 51 1 (-721828676933455876) from by decide +kernel)
      (show Tick cache rate shape 332 52 1 (87590520287442854) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 53 1 (544026745452781396) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 54 1 (1041454584222752302) from by decide +kernel)
      (show Tick cache rate shape 332 55 1 (206116303411750) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 56 1 (-9343058838960777610) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 57 1 (-18947853159419343793) from by decide +kernel)
      (show Tick cache rate shape 332 58 1 (-8241156159850549) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 59 1 (27402047445107243653) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 60 1 (79976939375422394390) from by decide +kernel)
      (show Tick cache rate shape 332 61 1 (169367868849572921) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 62 1 (139137730128028216550) from by decide +kernel)
      (show Tick cache rate shape 332 63 1 (133783122448692095323) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 64 1 (-2057110698605330274) from by decide +kernel)
      (show Tick cache rate shape 332 65 1 (31245643914436054274) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 66 1 (-92367168521776523610) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 67 1 (11339097176521752569) from by decide +kernel)
      (show Tick cache rate shape 332 68 1 (-130907821956972270742) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 69 1 (-89645272291906376460) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 70 1 (4818421708043129116) from by decide +kernel)
      (show Tick cache rate shape 332 71 1 (48185700495173668551) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 72 1 (61501791093196293215) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 73 1 (839289608845646190) from by decide +kernel)
      (show Tick cache rate shape 332 74 1 (28923442957631738770) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 75 1 (-57150545363191300083) from by decide +kernel)
      (show Tick cache rate shape 332 76 1 (-8723697618774937395) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 77 1 (-138444672616586743486) from by decide +kernel)
      (show Tick cache rate shape 332 78 1 (-165164553055482848693) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 79 1 (3069984514380906886) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 80 1 (119675124342498082046) from by decide +kernel)
      (show Tick cache rate shape 332 81 1 (265979293283364455266) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 82 1 (-38635645290931497076) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 83 1 (11902417748230178616) from by decide +kernel)
      (show Tick cache rate shape 332 84 1 (35896416620191391423) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 85 1 (-1230810133376476347) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 86 1 (-25687955694087158401) from by decide +kernel)
      (show Tick cache rate shape 332 87 1 (-124439029015864073891) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 88 1 (18625943737132054483) from by decide +kernel)
      (show Tick cache rate shape 332 89 1 (178780603903131964230) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 90 1 (228595266897934836325) from by decide +kernel)
      (show Tick cache rate shape 332 91 1 (445919809284633751) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 92 1 (-6508693014591399820) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 93 1 (-13838873549267613447) from by decide +kernel)
      (show Tick cache rate shape 332 94 1 (211945574124814645) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 95 1 (-365044970874482881976) from by decide +kernel)
      (show Tick cache rate shape 332 96 1 (-168422161588829708818) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 97 1 (-3536455285061353250) from by decide +kernel)
      (show Tick cache rate shape 332 98 1 (21527372231322133812) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 99 1 (15479653533345298894) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 100 1 (24163515275493473756) from by decide +kernel)
      (show Tick cache rate shape 332 101 1 (-43212268220137941611) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 102 1 (73493074166117121337) from by decide +kernel)
      (show Tick cache rate shape 332 103 1 (-27473884112583694468) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 104 1 (452930928196933608975) from by decide +kernel)
      (show Tick cache rate shape 332 105 1 (394790129867318667314) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 106 1 (9683236788388048466) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 107 1 (99635690852939489390) from by decide +kernel)
      (show Tick cache rate shape 332 108 1 (111433042248404295257) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 109 1 (6724998227329080156) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 110 1 (-248716365448661065044) from by decide +kernel)
      (show Tick cache rate shape 332 111 1 (-167449004769785047696) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 112 1 (-2780826844958299770) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 113 1 (8988436564046808590) from by decide +kernel)
      (show Tick cache rate shape 332 114 1 (2049376491071301942) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 115 1 (2733477832155007592) from by decide +kernel)
      (show Tick cache rate shape 332 116 1 (-199752999351947805193) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 117 1 (-331752918210352228206) from by decide +kernel)
      (show Tick cache rate shape 332 118 1 (445225408982543457) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 119 1 (90803347913050422329) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 120 1 (-125494123085367895558) from by decide +kernel)
      (show Tick cache rate shape 332 121 1 (10915070533553898142) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 122 1 (-6075249661878128249) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 123 1 (-28974187591571840126) from by decide +kernel)
      (show Tick cache rate shape 332 124 1 (11608834849221180877) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 125 1 (-16682382424153959319) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 126 1 (-47143180494514257193) from by decide +kernel)
      (show Tick cache rate shape 332 127 1 (-5790927341947848734) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 128 1 (-396661213254617382441) from by decide +kernel)
      (show Tick cache rate shape 332 129 1 (-251595960389737289019) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 130 1 (-22420921629016660002) from by decide +kernel)
      (show Tick cache rate shape 332 131 1 (58126200614112618743) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 132 1 (-106634657795418466748) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 133 1 (3345889992610040027) from by decide +kernel)
      (show Tick cache rate shape 332 134 1 (-1433080205519733092) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 135 1 (15359965541680363794) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 136 1 (-4135798598619373577) from by decide +kernel)
      (show Tick cache rate shape 332 137 1 (191689241770821492593) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 138 1 (287233197439477156659) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 139 1 (-799817553265768361) from by decide +kernel)
      (show Tick cache rate shape 332 140 1 (308914883014206916755) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 141 1 (331731480290335379741) from by decide +kernel)
      (show Tick cache rate shape 332 142 1 (8585215363367297120) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 143 1 (-256979866754456814813) from by decide +kernel)
      (show Tick cache rate shape 332 144 1 (-306975240587425634551) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 145 1 (-2997442859874817551) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 146 1 (9230150053161134392) from by decide +kernel)
      (show Tick cache rate shape 332 147 1 (17661254894441914987) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 148 1 (2440744689268765438) from by decide +kernel)
      (show Tick cache rate shape 332 149 1 (-163868778550215469197) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 150 1 (-264868043306658651624) from by decide +kernel)
      (show Tick cache rate shape 332 151 1 (58443796171472782) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 152 1 (5105405160062949562) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 153 1 (12431431852072396774) from by decide +kernel)
      (show Tick cache rate shape 332 154 1 (-154098961110805608) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 155 1 (22826564611678227852) from by decide +kernel)
      (show Tick cache rate shape 332 156 1 (33309004459363720540) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 157 1 (-12371223642222675) from by decide +kernel)
      (show Tick cache rate shape 332 158 1 (251156848302643394305) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 159 1 (297043983643063879421) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 160 1 (1035604863215749959) from by decide +kernel)
      (show Tick cache rate shape 332 161 1 (18263451930618652334) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 162 1 (62534410936449815769) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 163 1 (2197933652438899174) from by decide +kernel)
      (show Tick cache rate shape 332 164 1 (2124137576103894173) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 165 1 (7554831501087730432) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 166 1 (1257139554040617834) from by decide +kernel)
      (show Tick cache rate shape 332 167 1 (-19966607366577242824) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 168 1 (-62463841511463509710) from by decide +kernel)
      (show Tick cache rate shape 332 169 1 (-3716545718096856681) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 170 1 (21337627307596358095) from by decide +kernel)
      (show Tick cache rate shape 332 171 1 (66763450592661057794) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 172 1 (1404756728094985269) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 173 1 (-1822662154993927646) from by decide +kernel)
      (show Tick cache rate shape 332 174 1 (-7455665926605115164) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 175 1 (-1099160231796247069) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 176 1 (-500556749441506569863) from by decide +kernel)
      (show Tick cache rate shape 332 177 1 (-550940317094819708792) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 178 1 (-3366344183720864894) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 179 1 (395605723684387939423) from by decide +kernel)
      (show Tick cache rate shape 332 180 1 (478174060768017413978) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 181 1 (1273237311446476236) from by decide +kernel)
      (show Tick cache rate shape 332 182 1 (-13220904570730433807) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 183 1 (-20275798015060405893) from by decide +kernel)
      (show Tick cache rate shape 332 184 1 (-958413173003546123) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 185 1 (-22401159502109906784) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 186 1 (-30127560023584879341) from by decide +kernel)
      (show Tick cache rate shape 332 187 1 (17830241048477306) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 332 188 1 (251784841430988366308) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 189 1 (260872930738453084009) from by decide +kernel)
      (show Tick cache rate shape 332 190 1 (2793764734986073943) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 191 1 (-402810679145020069133) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 192 1 (-460683118592475935020) from by decide +kernel)
      (show Tick cache rate shape 332 193 1 (-2112710708685964131) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 194 1 (13582651222420936126) from by decide +kernel)
      (show Tick cache rate shape 332 195 1 (20920959362784015631) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 196 1 (1617538618395083445) from by decide +kernel)
      (show Tick cache rate shape 332 197 1 (17157343959220354167) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 198 1 (24604419269313714003) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 199 1 (6099021906753958) from by decide +kernel)
      (show Tick cache rate shape 332 200 1 (166430557173156276146) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 201 1 (213137729329633022117) from by decide +kernel)
      (show Tick cache rate shape 332 202 1 (1005463317517413430) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 203 1 (-12177562292693141185) from by decide +kernel)
      (show Tick cache rate shape 332 204 1 (-25803629024977216051) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 205 1 (-957191415393784111) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 332 206 1 (-537266731227763258) from by decide +kernel)
      (show Tick cache rate shape 332 207 1 (-700237554502261283) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 332 208 1 (1013943752025731) from by decide +kernel)
      (show Tick cache rate shape 332 209 1 (759818414708102998) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 332 210 1 (2101463323610044412) from by decide +kernel)
      (show Tick cache rate shape 332 211 1 (295015794202167762) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 26 40)) 1) y r) := by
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
  exact palm_orders (k:=1) (first:=32710) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=25775) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=58947) (stop:=98264) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 1 26).1/Imin ≤ (53862830801099:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=53862830801099) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 26).2/Imin ≤ (13997130877252:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=13997130877252) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R43
