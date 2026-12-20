import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R72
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

Complete the gate calculation and sum the certified price bounds for row 45.
-/

namespace Outer186.R45
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T10 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 60334 else if j=1 then 24850 else if j=2 then 35021 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,35021,63243),source1⟩,
  ⟨(2,24850,73414),source2⟩,
  ⟨(3,59871,38393),source3⟩])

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
      (show Tick cache rr shape 268 212 4 (-298155105853) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 268 216 4 (-3261686560050) from by decide +kernel)
      (show Tick cache rr shape 268 220 4 (-14701130837811) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 224 4 (17502429272675) from by decide +kernel)
      (show Tick cache rr shape 268 228 4 (12702462355746) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 268 232 4 (-1733128962383) from by decide +kernel)
      (show Tick cache rr shape 268 236 4 (-8038622265773) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 240 4 (-4153812435827) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 268 244 4 (-883904934801) from by decide +kernel)
      (show Tick cache rr shape 268 248 4 (-182913769053) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 268 252 4 (915400270097) from by decide +kernel)
      (show Tick cache rr shape 268 256 4 (-3195141371639) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 268 260 4 (5158929833069) from by decide +kernel)
      (show Tick cache rr shape 268 264 1 (196981152356) from by decide +kernel)))))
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
      (show Tick cache rate shape 331 0 1 (73274682597573228802) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 1 1 (49453557997620591674) from by decide +kernel)
      (show Tick cache rate shape 331 2 1 (6046138884909168488) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 3 1 (-8173053303871079265) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 4 1 (958143055463621078) from by decide +kernel)
      (show Tick cache rate shape 331 5 1 (-14653386304870083745) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 6 1 (-661813088658452653) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 7 1 (1527491235885822449) from by decide +kernel)
      (show Tick cache rate shape 331 8 1 (313149726521103083) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 9 1 (-2075586975045322871) from by decide +kernel)
      (show Tick cache rate shape 331 10 1 (-3921740036577960871) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 11 1 (12561246895096929515) from by decide +kernel)
      (show Tick cache rate shape 331 12 1 (-6492560658499057229) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 13 1 (8954862915036435788) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 14 1 (-12401610427383578013) from by decide +kernel)
      (show Tick cache rate shape 331 15 1 (-333190957907682635) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 16 1 (-1503313487811745298) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 17 1 (-884075768838509021) from by decide +kernel)
      (show Tick cache rate shape 331 18 1 (5194684136106486276) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 19 1 (327935651429759755) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 20 1 (4159568350636462945) from by decide +kernel)
      (show Tick cache rate shape 331 21 1 (-4806965011792727675) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 22 1 (-272452857125783204) from by decide +kernel)
      (show Tick cache rate shape 331 23 1 (1305893178294998127) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 24 1 (2790370472469353985) from by decide +kernel)
      (show Tick cache rate shape 331 25 1 (-4529471912526298834) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 26 1 (-278821457289828352) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 27 1 (-529808700925960952) from by decide +kernel)
      (show Tick cache rate shape 331 28 1 (774666512505456945) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 29 1 (1123962725136114430) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 30 1 (2256152925148011726) from by decide +kernel)
      (show Tick cache rate shape 331 31 1 (-1503114306567448226) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 32 1 (102426294943577738) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 33 1 (447506080476332137) from by decide +kernel)
      (show Tick cache rate shape 331 34 1 (562621844637873169) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 35 1 (-1108121433443588644) from by decide +kernel)
      (show Tick cache rate shape 331 36 1 (513783992935519613) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 37 1 (-203697224197589328) from by decide +kernel)
      (show Tick cache rate shape 331 38 1 (-439465084975047921) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 39 1 (-4475464523220670962) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 40 1 (2147555870718466092) from by decide +kernel)
      (show Tick cache rate shape 331 41 1 (952167543208638090) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 42 1 (-415694500914319292) from by decide +kernel)
      (show Tick cache rate shape 331 43 1 (-791204012169122765) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 44 1 (-1798969073572695295) from by decide +kernel)
      (show Tick cache rate shape 331 45 1 (182220264561989262) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 46 1 (378767304016150751) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 47 1 (101597725545525243) from by decide +kernel)
      (show Tick cache rate shape 331 48 1 (785972701065010690) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 49 1 (-182544983035874376) from by decide +kernel)
      (show Tick cache rate shape 331 50 1 (1563705045547212806) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 51 1 (-703116709212307303) from by decide +kernel)
      (show Tick cache rate shape 331 52 1 (83517791747435370) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 53 1 (508944594599236136) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 54 1 (1309531849865296163) from by decide +kernel)
      (show Tick cache rate shape 331 55 1 (187199781890230) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 56 1 (-9109128669613710538) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 57 1 (-26657905905231613789) from by decide +kernel)
      (show Tick cache rate shape 331 58 1 (-7942566037891103) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 59 1 (24862370665040180724) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 60 1 (135521952727297803189) from by decide +kernel)
      (show Tick cache rate shape 331 61 1 (169517039133288985) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 62 1 (173243497526359842058) from by decide +kernel)
      (show Tick cache rate shape 331 63 1 (148804609725231145495) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 64 1 (-2088432944085545179) from by decide +kernel)
      (show Tick cache rate shape 331 65 1 (76885367188656757840) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 66 1 (-191800494953237423363) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 67 1 (11580392405707338199) from by decide +kernel)
      (show Tick cache rate shape 331 68 1 (-194969168515559211421) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 69 1 (-98064384609562309468) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 70 1 (5461751545698108659) from by decide +kernel)
      (show Tick cache rate shape 331 71 1 (67748415023033176419) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 72 1 (103570798358235111203) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 73 1 (982138375571533197) from by decide +kernel)
      (show Tick cache rate shape 331 74 1 (63834066769923122538) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 75 1 (-154074179308299422999) from by decide +kernel)
      (show Tick cache rate shape 331 76 1 (-10086265919068499041) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 77 1 (-199535175683965031140) from by decide +kernel)
      (show Tick cache rate shape 331 78 1 (-272368801071283293215) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 79 1 (3609275300367089979) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 80 1 (114554173595557388671) from by decide +kernel)
      (show Tick cache rate shape 331 81 1 (430627970835312964351) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 82 1 (-40974552625030947040) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 83 1 (13949716523415812858) from by decide +kernel)
      (show Tick cache rate shape 331 84 1 (79795433346737542306) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 85 1 (-1455961530136642746) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 86 1 (-7716118552459384332) from by decide +kernel)
      (show Tick cache rate shape 331 87 1 (-247425174644306042470) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 88 1 (19758424614644967734) from by decide +kernel)
      (show Tick cache rate shape 331 89 1 (249661767832295913459) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 90 1 (385243049064976308210) from by decide +kernel)
      (show Tick cache rate shape 331 91 1 (514453497519078822) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 92 1 (-10961875767424577434) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 93 1 (-36007974174618764716) from by decide +kernel)
      (show Tick cache rate shape 331 94 1 (262644437540152031) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 95 1 (-518447321768482235220) from by decide +kernel)
      (show Tick cache rate shape 331 96 1 (-64790212582901100206) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 97 1 (-3293775305497916355) from by decide +kernel)
      (show Tick cache rate shape 331 98 1 (38580448208352309797) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 99 1 (51801644971134685944) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 100 1 (26681697599812381813) from by decide +kernel)
      (show Tick cache rate shape 331 101 1 (-96814241935906685256) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 102 1 (197064948791161102762) from by decide +kernel)
      (show Tick cache rate shape 331 103 1 (-29805510565557591449) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 104 1 (630945791702523118317) from by decide +kernel)
      (show Tick cache rate shape 331 105 1 (508729904099653038697) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 106 1 (9728621739999083573) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 107 1 (147145212900991258298) from by decide +kernel)
      (show Tick cache rate shape 331 108 1 (180045395825615765405) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 109 1 (7241706701446480474) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 110 1 (-369797019148881863354) from by decide +kernel)
      (show Tick cache rate shape 331 111 1 (-182447858790848352335) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 112 1 (-2398247272610274069) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 113 1 (21008654028038715264) from by decide +kernel)
      (show Tick cache rate shape 331 114 1 (6275673958323332670) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 115 1 (2716066123335281215) from by decide +kernel)
      (show Tick cache rate shape 331 116 1 (-222564209455827805391) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 117 1 (-497519094029860724196) from by decide +kernel)
      (show Tick cache rate shape 331 118 1 (434578689703002416) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 119 1 (171120159904461612962) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 120 1 (-339378060276606371725) from by decide +kernel)
      (show Tick cache rate shape 331 121 1 (11165353169958413231) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 122 1 (-3442717509754268504) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 123 1 (-74116012889921608989) from by decide +kernel)
      (show Tick cache rate shape 331 124 1 (12532964555026699770) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 125 1 (-20172347733027752259) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 126 1 (-103249508064179776675) from by decide +kernel)
      (show Tick cache rate shape 331 127 1 (-6192375578286609441) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 128 1 (-594249374920292737784) from by decide +kernel)
      (show Tick cache rate shape 331 129 1 (-255644109940481276296) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 130 1 (-23231681769949172451) from by decide +kernel)
      (show Tick cache rate shape 331 131 1 (126185448657936703376) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 132 1 (-288741480002462599271) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 133 1 (2803172098446162909) from by decide +kernel)
      (show Tick cache rate shape 331 134 1 (-9170781005748181947) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 135 1 (39550178129646618115) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 136 1 (-4241526662390960653) from by decide +kernel)
      (show Tick cache rate shape 331 137 1 (224714612593879618223) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 138 1 (429935124309592620303) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 139 1 (-808068408196867368) from by decide +kernel)
      (show Tick cache rate shape 331 140 1 (438579170048086417303) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 141 1 (500049739985284004293) from by decide +kernel)
      (show Tick cache rate shape 331 142 1 (8880755676485595878) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 143 1 (-368000302219725837606) from by decide +kernel)
      (show Tick cache rate shape 331 144 1 (-506342219887979736975) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 145 1 (-2803483170132990364) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 146 1 (16338133229360458712) from by decide +kernel)
      (show Tick cache rate shape 331 147 1 (45665086152154314868) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 148 1 (2486791798182225645) from by decide +kernel)
      (show Tick cache rate shape 331 149 1 (-195895235784030448934) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 150 1 (-432370392679968528616) from by decide +kernel)
      (show Tick cache rate shape 331 151 1 (35493514022020939) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 152 1 (7992638911705325149) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 153 1 (34190451658426206387) from by decide +kernel)
      (show Tick cache rate shape 331 154 1 (-156297402673480516) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 155 1 (24797759405053153257) from by decide +kernel)
      (show Tick cache rate shape 331 156 1 (43464889561691820611) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 157 1 (-12810748716664405) from by decide +kernel)
      (show Tick cache rate shape 331 158 1 (313602063618091185128) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 159 1 (411440690055325701450) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 160 1 (982449194429703479) from by decide +kernel)
      (show Tick cache rate shape 331 161 1 (21246105700235186973) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 162 1 (134452510715788298071) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 163 1 (2210394194440042323) from by decide +kernel)
      (show Tick cache rate shape 331 164 1 (2215719894598698237) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 165 1 (18371171976626467143) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 166 1 (1335015552454595664) from by decide +kernel)
      (show Tick cache rate shape 331 167 1 (-23871814721633054554) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 168 1 (-133966280095935588596) from by decide +kernel)
      (show Tick cache rate shape 331 169 1 (-3816097685467885396) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 170 1 (24753793065083676989) from by decide +kernel)
      (show Tick cache rate shape 331 171 1 (148871007861937781594) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 172 1 (1308824853332435203) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 173 1 (-2078800038870189301) from by decide +kernel)
      (show Tick cache rate shape 331 174 1 (-19017287464693102631) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 175 1 (-1112130852231804869) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 176 1 (-652101197336471750991) from by decide +kernel)
      (show Tick cache rate shape 331 177 1 (-765463582912017073107) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 178 1 (-3273517778527071650) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 179 1 (523864014707031909344) from by decide +kernel)
      (show Tick cache rate shape 331 180 1 (729639598700191757861) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 181 1 (1129827539448674646) from by decide +kernel)
      (show Tick cache rate shape 331 182 1 (-24636049710922384364) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 183 1 (-55047033387238693050) from by decide +kernel)
      (show Tick cache rate shape 331 184 1 (-918207515194474177) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 185 1 (-25476249716463855364) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 186 1 (-39492707957825261344) from by decide +kernel)
      (show Tick cache rate shape 331 187 1 (18930740661083102) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 331 188 1 (341669135576435760768) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 189 1 (365518380479528972282) from by decide +kernel)
      (show Tick cache rate shape 331 190 1 (2774856309805137715) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 191 1 (-554502331566011841910) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 192 1 (-708951373898474896790) from by decide +kernel)
      (show Tick cache rate shape 331 193 1 (-1916293497891402821) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 194 1 (25676924472945806123) from by decide +kernel)
      (show Tick cache rate shape 331 195 1 (55815606123855410131) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 196 1 (1582713823439766690) from by decide +kernel)
      (show Tick cache rate shape 331 197 1 (19973222734413922378) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 198 1 (35150559980207581161) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 199 1 (5891847543735142) from by decide +kernel)
      (show Tick cache rate shape 331 200 1 (230989362350901570934) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 201 1 (359489555744774865787) from by decide +kernel)
      (show Tick cache rate shape 331 202 1 (981686356792039605) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 203 1 (-20954544725931984503) from by decide +kernel)
      (show Tick cache rate shape 331 204 1 (-67453478422394486870) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 205 1 (-905198655607795248) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 331 206 1 (-938816375242396650) from by decide +kernel)
      (show Tick cache rate shape 331 207 1 (-2020578951685025649) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 331 208 1 (1458049021146064) from by decide +kernel)
      (show Tick cache rate shape 331 209 1 (1381867445406392324) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 331 210 1 (5398159982385573807) from by decide +kernel)
      (show Tick cache rate shape 331 211 1 (287730401776698145) from by decide +kernel)))))))))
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
    (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask 1 28 40)) 1) y r) := by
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
  exact palm_orders (k:=1) (first:=35021) (stop:=98264) setup 12 (by decide +kernel) w1Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allPalm p atomData 2 := by
  rw [rows2.property,profile2.property]
  exact palm_orders (k:=2) (first:=24850) (stop:=98264) setup 12 (by decide +kernel) w2Eq

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allPalm p atomData 3 := by
  rw [rows3.property,profile3.property]
  exact palm_orders (k:=3) (first:=60334) (stop:=98264) setup 12 (by decide +kernel) w3Eq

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
theorem rootResult : (outerAmounts 1 28).1/Imin ≤ (36911787941323:ℝ)/10^18 := by
  refine palm_root_coarse (xs:=[root]) (limit:=36911787941323) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 1 28).2/Imin ≤ (9411611503675:ℝ)/10^18 := by
  refine AngleSum.rate_palm_outer (x:=face) (limit:=9411611503675) setup faceSchedule ?_ (by decide +kernel)
  exact rateSlice.palm (x:=face) paid
    (lhs_of_outs (xs:=Graph.T10.faceUses) (ys:=Graph.T10.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) setup.hr setup.ho setup.hb (by decide +kernel) setup.hn rateOk

end
end Outer186.R45
