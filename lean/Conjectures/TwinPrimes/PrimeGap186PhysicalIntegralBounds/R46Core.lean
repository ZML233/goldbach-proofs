import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R57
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

Complete the gate calculation and sum the certified price bounds for row 46.
-/

namespace Outer186.R46
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 61028 else if j=1 then 24388 else if j=2 then 36177 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,36177,62087),source1⟩,
  ⟨(2,24388,73876),source2⟩,
  ⟨(3,60565,37699),source3⟩])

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
      (show Tick cache rr shape 268 212 4 (-234442200342) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 268 216 4 (-2665234913925) from by decide +kernel)
      (show Tick cache rr shape 268 220 4 (-12016078704151) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 224 4 (14246216781798) from by decide +kernel)
      (show Tick cache rr shape 268 228 4 (10418718277071) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 268 232 4 (-1367417133636) from by decide +kernel)
      (show Tick cache rr shape 268 236 4 (-6564275498976) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 240 4 (-3456921260656) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 268 244 4 (-706513522813) from by decide +kernel)
      (show Tick cache rr shape 268 248 4 (-152082267518) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 252 4 (737763303686) from by decide +kernel)
      (show Tick cache rr shape 268 256 4 (-2596664023829) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 268 260 4 (4215113774168) from by decide +kernel)
      (show Tick cache rr shape 268 264 1 (164317504383) from by decide +kernel)))))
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
      (show Tick cache rate shape 331 0 1 (61311034418468405964) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 1 1 (37545590821690501520) from by decide +kernel)
      (show Tick cache rate shape 331 2 1 (4632296402677778082) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 3 1 (-7704941570866479598) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 4 1 (722325841425742555) from by decide +kernel)
      (show Tick cache rate shape 331 5 1 (-10666856474658771380) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 6 1 (-313323963421663566) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 7 1 (1080560877639164378) from by decide +kernel)
      (show Tick cache rate shape 331 8 1 (211020732884384713) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 9 1 (-1427483621967316071) from by decide +kernel)
      (show Tick cache rate shape 331 10 1 (-2882239446986503451) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 11 1 (8763697957307560700) from by decide +kernel)
      (show Tick cache rate shape 331 12 1 (-4961150415742152986) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 13 1 (7513637669266246423) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 14 1 (-9376417372359638619) from by decide +kernel)
      (show Tick cache rate shape 331 15 1 (-221285635421315554) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 16 1 (-1036116170768714610) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 17 1 (-684750271883294714) from by decide +kernel)
      (show Tick cache rate shape 331 18 1 (3664533095438938856) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 19 1 (219890171996236518) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 20 1 (2920173211768661099) from by decide +kernel)
      (show Tick cache rate shape 331 21 1 (-3294763189377799476) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 22 1 (-296291401508055523) from by decide +kernel)
      (show Tick cache rate shape 331 23 1 (891554124790748588) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 24 1 (1996944734641514343) from by decide +kernel)
      (show Tick cache rate shape 331 25 1 (-3118889953649093381) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 26 1 (-187928746244517649) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 27 1 (-374167517333252987) from by decide +kernel)
      (show Tick cache rate shape 331 28 1 (526498616322262581) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 29 1 (762394980788143077) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 30 1 (1590665140625528950) from by decide +kernel)
      (show Tick cache rate shape 331 31 1 (-1026164446581616293) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 32 1 (67149532509269651) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 33 1 (301435175180908131) from by decide +kernel)
      (show Tick cache rate shape 331 34 1 (389630809191129610) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 35 1 (-758739959701211290) from by decide +kernel)
      (show Tick cache rate shape 331 36 1 (344458189740668024) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 37 1 (-134857782489273070) from by decide +kernel)
      (show Tick cache rate shape 331 38 1 (-298875970166970454) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 39 1 (-3119675265207170360) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 40 1 (1465882002002489793) from by decide +kernel)
      (show Tick cache rate shape 331 41 1 (655390040142947655) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 42 1 (-280088481557631346) from by decide +kernel)
      (show Tick cache rate shape 331 43 1 (-533391403420263422) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 44 1 (-1245954063904288627) from by decide +kernel)
      (show Tick cache rate shape 331 45 1 (121353373460293761) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 46 1 (259018224781355119) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 47 1 (67917892833144729) from by decide +kernel)
      (show Tick cache rate shape 331 48 1 (534942128796616743) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 49 1 (-122747941155372637) from by decide +kernel)
      (show Tick cache rate shape 331 50 1 (1083590128355546110) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 51 1 (-481319368142184769) from by decide +kernel)
      (show Tick cache rate shape 331 52 1 (56498035991191812) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 53 1 (338384806462552445) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 54 1 (986521927608259911) from by decide +kernel)
      (show Tick cache rate shape 331 55 1 (124353242313238) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 56 1 (-6136574596438417663) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 57 1 (-21389675970511715296) from by decide +kernel)
      (show Tick cache rate shape 331 58 1 (-5425882019022818) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 59 1 (15579267489795954752) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 60 1 (119743444662382945208) from by decide +kernel)
      (show Tick cache rate shape 331 61 1 (117900539273441778) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 62 1 (132115656539654219223) from by decide +kernel)
      (show Tick cache rate shape 331 63 1 (102827434918937129847) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 64 1 (-1463004354085172238) from by decide +kernel)
      (show Tick cache rate shape 331 65 1 (77549803272444934335) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 66 1 (-178938687163933574838) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 67 1 (8136562859277979960) from by decide +kernel)
      (show Tick cache rate shape 331 68 1 (-162446136831141353996) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 69 1 (-66024939359325200983) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 70 1 (4031790534806938117) from by decide +kernel)
      (show Tick cache rate shape 331 71 1 (54078444111963785135) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 72 1 (91534741868226536449) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 73 1 (737699375887004910) from by decide +kernel)
      (show Tick cache rate shape 331 74 1 (62556479650642668530) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 75 1 (-160894643456773538643) from by decide +kernel)
      (show Tick cache rate shape 331 76 1 (-7518881818359295810) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 77 1 (-161307941785945832304) from by decide +kernel)
      (show Tick cache rate shape 331 78 1 (-237180979113393602552) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 79 1 (2707975739642827594) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 80 1 (65942370166893426862) from by decide +kernel)
      (show Tick cache rate shape 331 81 1 (364378791496246608842) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 82 1 (-29318576380690219151) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 83 1 (10093261258897213441) from by decide +kernel)
      (show Tick cache rate shape 331 84 1 (79251004607455529502) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 85 1 (-1095363184186814050) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 86 1 (8133972393214198601) from by decide +kernel)
      (show Tick cache rate shape 331 87 1 (-232396079522778132468) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 88 1 (14132092660895312781) from by decide +kernel)
      (show Tick cache rate shape 331 89 1 (198952470047967750771) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 90 1 (341367279485539010518) from by decide +kernel)
      (show Tick cache rate shape 331 91 1 (387704947332399491) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 92 1 (-10198328587713603423) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 93 1 (-38702673521908395619) from by decide +kernel)
      (show Tick cache rate shape 331 94 1 (200262264831198738) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 95 1 (-423474237742289479418) from by decide +kernel)
      (show Tick cache rate shape 331 96 1 (22383259905415863037) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 97 1 (-2205940989916797301) from by decide +kernel)
      (show Tick cache rate shape 331 98 1 (35834682448021931046) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 99 1 (65354758602881321136) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 100 1 (19463671372503077350) from by decide +kernel)
      (show Tick cache rate shape 331 101 1 (-95947747804452152578) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 102 1 (203757581356490126407) from by decide +kernel)
      (show Tick cache rate shape 331 103 1 (-21547707060485275070) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 104 1 (509350852303605551336) from by decide +kernel)
      (show Tick cache rate shape 331 105 1 (393596105331429709667) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 106 1 (6778473541873221197) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 107 1 (120479590751421170419) from by decide +kernel)
      (show Tick cache rate shape 331 108 1 (154513309706511622784) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 109 1 (5214202113506331294) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 110 1 (-308239415527429617183) from by decide +kernel)
      (show Tick cache rate shape 331 111 1 (-122750228435076020257) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 112 1 (-1522884777504283445) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 113 1 (21812993050774901000) from by decide +kernel)
      (show Tick cache rate shape 331 114 1 (5790429027129227722) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 115 1 (1878633032473573271) from by decide +kernel)
      (show Tick cache rate shape 331 116 1 (-159441107589116985695) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 117 1 (-416037995078075049546) from by decide +kernel)
      (show Tick cache rate shape 331 118 1 (298437616096125843) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 119 1 (157675186158302981654) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 120 1 (-347400984693934225054) from by decide +kernel)
      (show Tick cache rate shape 331 121 1 (7848212528977450891) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 122 1 (-241510470591499841) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 123 1 (-80359862658047517600) from by decide +kernel)
      (show Tick cache rate shape 331 124 1 (9038756695375446694) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 125 1 (-14892046347270903804) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 126 1 (-101351261610605672529) from by decide +kernel)
      (show Tick cache rate shape 331 127 1 (-4442517513918766634) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 128 1 (-496753092424272621071) from by decide +kernel)
      (show Tick cache rate shape 331 129 1 (-161507149404004134205) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 130 1 (-16427949816487605655) from by decide +kernel)
      (show Tick cache rate shape 331 131 1 (122876060907807928031) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 132 1 (-302442481933796941440) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 133 1 (1731965094959389968) from by decide +kernel)
      (show Tick cache rate shape 331 134 1 (-11289711445474371427) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 135 1 (44001274526930222413) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 136 1 (-2979100413437746141) from by decide +kernel)
      (show Tick cache rate shape 331 137 1 (164915798821017339064) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 138 1 (359251980183327608755) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 139 1 (-564518339950313601) from by decide +kernel)
      (show Tick cache rate shape 331 140 1 (353854911968557216848) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 141 1 (416176377152422133884) from by decide +kernel)
      (show Tick cache rate shape 331 142 1 (6271599770920207866) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 143 1 (-297109112858964420775) from by decide +kernel)
      (show Tick cache rate shape 331 144 1 (-441988123598502853429) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 145 1 (-1868784377982598418) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 146 1 (15588653575731932763) from by decide +kernel)
      (show Tick cache rate shape 331 147 1 (48701188917607790029) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 148 1 (1740053669218784531) from by decide +kernel)
      (show Tick cache rate shape 331 149 1 (-144676342020736450338) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 150 1 (-378194546446230642636) from by decide +kernel)
      (show Tick cache rate shape 331 151 1 (15682592808777371) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 152 1 (7079319275195376463) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 153 1 (37367782369846862478) from by decide +kernel)
      (show Tick cache rate shape 331 154 1 (-109141106996532021) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 155 1 (17700175006479240345) from by decide +kernel)
      (show Tick cache rate shape 331 156 1 (33609121539193872525) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 157 1 (-9018608911030092) from by decide +kernel)
      (show Tick cache rate shape 331 158 1 (239231200744848426040) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 159 1 (330876859945176422430) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 160 1 (665569344828524929) from by decide +kernel)
      (show Tick cache rate shape 331 161 1 (15899107015017649853) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 162 1 (130117746493946910096) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 163 1 (1539569225092036901) from by decide +kernel)
      (show Tick cache rate shape 331 164 1 (1500600247992440919) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 165 1 (19394445271969568831) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 166 1 (954360902590140114) from by decide +kernel)
      (show Tick cache rate shape 331 167 1 (-17963880410386247189) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 168 1 (-129522228207619352553) from by decide +kernel)
      (show Tick cache rate shape 331 169 1 (-2684467634307877623) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 170 1 (17989541120795783374) from by decide +kernel)
      (show Tick cache rate shape 331 171 1 (148301081913728593061) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 172 1 (870223062667446353) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 173 1 (-1677841229239518768) from by decide +kernel)
      (show Tick cache rate shape 331 174 1 (-20848966229460959046) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 175 1 (-775256814656745606) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 176 1 (-507112807861294773817) from by decide +kernel)
      (show Tick cache rate shape 331 177 1 (-615417654860225348775) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 178 1 (-2244252396841848805) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 179 1 (409437537792527100750) from by decide +kernel)
      (show Tick cache rate shape 331 180 1 (616423917908682751503) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 181 1 (734693273253114050) from by decide +kernel)
      (show Tick cache rate shape 331 182 1 (-23624142477942143035) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 183 1 (-59103068888038862681) from by decide +kernel)
      (show Tick cache rate shape 331 184 1 (-623615889472299285) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 185 1 (-18566644218318083156) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 186 1 (-30559103253613335320) from by decide +kernel)
      (show Tick cache rate shape 331 187 1 (13499355459967620) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 188 1 (270682826145415394293) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 189 1 (294533889339194210502) from by decide +kernel)
      (show Tick cache rate shape 331 190 1 (1921625255293898358) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 191 1 (-441056338691203258663) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 192 1 (-600302333741965709249) from by decide +kernel)
      (show Tick cache rate shape 331 193 1 (-1259713698540636464) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 194 1 (24901290587951575385) from by decide +kernel)
      (show Tick cache rate shape 331 195 1 (59616896427232322040) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 196 1 (1085878050426721661) from by decide +kernel)
      (show Tick cache rate shape 331 197 1 (14679281650592525913) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 198 1 (28456558321829879296) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 199 1 (4084494185281164) from by decide +kernel)
      (show Tick cache rate shape 331 200 1 (183863312963257674322) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 201 1 (319412643390169456506) from by decide +kernel)
      (show Tick cache rate shape 331 202 1 (674652205859731202) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 203 1 (-19752123747914700498) from by decide +kernel)
      (show Tick cache rate shape 331 204 1 (-72730090695649026374) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 205 1 (-609125738111779800) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 206 1 (-857829844966242438) from by decide +kernel)
      (show Tick cache rate shape 331 207 1 (-2156265472996936009) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 208 1 (1148816333484693) from by decide +kernel)
      (show Tick cache rate shape 331 209 1 (1416881133498164158) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 210 1 (6007960977648840673) from by decide +kernel)
      (show Tick cache rate shape 331 211 1 (196813010169265695) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 29 40)) 1) y r) := by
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
  exact palm_orders (k:=1) (first:=36177) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=24388) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=61028) (stop:=98264) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 1 29).1/Imin ≤ (29975466544992:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=29975466544992) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 29).2/Imin ≤ (7572139370727:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=7572139370727) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R46
