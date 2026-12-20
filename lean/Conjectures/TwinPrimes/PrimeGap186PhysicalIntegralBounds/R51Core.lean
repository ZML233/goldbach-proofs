import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R51PrepBound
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

Complete the gate calculation and sum the certified price bounds for row 51.
-/

namespace Outer186.R51
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T16 (faceUses rootUses)

def rate := costs 7782 51 112 (fun j => if j=0 then 58980 else if j=1 then 39320 else if j=2 then 19660 else 0) Lines1U112.read (saved factors [
  ⟨(0,0,98264),source0⟩,
  ⟨(1,19660,78604),source1⟩,
  ⟨(2,39320,58944),source2⟩,
  ⟨(3,58980,39284),source3⟩])

def mask6 : ℕ := 0x1020642040c840819081000000100213
def view6 := Cursor.run 7782 inputs loc6.val (Cursor.chunkAt tape 6)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache6 : {v : List Cursor.Small // v = Cursor.keep mask6 view6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc7 := Cursor.node loc6 mask6 cache6 (by decide +kernel)

def mask7 : ℕ := 0x10204242040848408109081032102067
def view7 := Cursor.run 7782 inputs loc7.val (Cursor.chunkAt tape 7)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache7 : {v : List Cursor.Small // v = Cursor.keep mask7 view7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc8 := Cursor.node loc7 mask7 cache7 (by decide +kernel)

def mask8 : ℕ := 0x20642040c84081908190810321020643
def view8 := Cursor.run 7782 inputs loc8.val (Cursor.chunkAt tape 8)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache8 : {v : List Cursor.Small // v = Cursor.keep mask8 view8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc9 := Cursor.node loc8 mask8 cache8 (by decide +kernel)

def mask9 : ℕ := 0x642040c840800000020000819081033
def view9 := Cursor.run 7782 inputs loc9.val (Cursor.chunkAt tape 9)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache9 : {v : List Cursor.Small // v = Cursor.keep mask9 view9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc10 := Cursor.node loc9 mask9 cache9 (by decide +kernel)

def mask10 : ℕ := 0x1020642040c840819081032102008033
def view10 := Cursor.run 7782 inputs loc10.val (Cursor.chunkAt tape 10)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache10 : {v : List Cursor.Small // v = Cursor.keep mask10 view10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc11 := Cursor.node loc10 mask10 cache10 (by decide +kernel)

def mask11 : ℕ := 0x1020642040c84081908190810344321f
def view11 := Cursor.run 7782 inputs loc11.val (Cursor.chunkAt tape 11)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache11 : {v : List Cursor.Small // v = Cursor.keep mask11 view11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc12 := Cursor.node loc11 mask11 cache11 (by decide +kernel)

def mask12 : ℕ := 0x20642040c84081908190810321020401
def view12 := Cursor.run 7782 inputs loc12.val (Cursor.chunkAt tape 12)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache12 : {v : List Cursor.Small // v = Cursor.keep mask12 view12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc13 := Cursor.node loc12 mask12 cache12 (by decide +kernel)

def mask13 : ℕ := 0x100400410004000a32102068840f
def view13 := Cursor.run 7782 inputs loc13.val (Cursor.chunkAt tape 13)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache13 : {v : List Cursor.Small // v = Cursor.keep mask13 view13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc14 := Cursor.node loc13 mask13 cache13 (by decide +kernel)

def mask14 : ℕ := 0x84081908101210200080400020800413
def view14 := Cursor.run 7782 inputs loc14.val (Cursor.chunkAt tape 14)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache14 : {v : List Cursor.Small // v = Cursor.keep mask14 view14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc15 := Cursor.node loc14 mask14 cache14 (by decide +kernel)

def mask15 : ℕ := 0x59081020019081032102000040002
def view15 := Cursor.run 7782 inputs loc15.val (Cursor.chunkAt tape 15)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache15 : {v : List Cursor.Small // v = Cursor.keep mask15 view15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc16 := Cursor.node loc15 mask15 cache15 (by decide +kernel)

def mask16 : ℕ := 0x80850822c040321020064204000909b
def view16 := Cursor.run 7782 inputs loc16.val (Cursor.chunkAt tape 16)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache16 : {v : List Cursor.Small // v = Cursor.keep mask16 view16} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc17 := Cursor.node loc16 mask16 cache16 (by decide +kernel)

def mask17 : ℕ := 0xfc0003c00000002db402064204020631
def view17 := Cursor.run 7782 inputs loc17.val (Cursor.chunkAt tape 17)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache17 : {v : List Cursor.Small // v = Cursor.keep mask17 view17} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc18 := Cursor.node loc17 mask17 cache17 (by decide +kernel)

def mask18 : ℕ := 0x8400024206420642040002030180c07
def view18 := Cursor.run 7782 inputs loc18.val (Cursor.chunkAt tape 18)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache18 : {v : List Cursor.Small // v = Cursor.keep mask18 view18} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc19 := Cursor.node loc18 mask18 cache18 (by decide +kernel)

def mask19 : ℕ := 0x206420642064206420642044204003f
def view19 := Cursor.run 7782 inputs loc19.val (Cursor.chunkAt tape 19)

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

def mask20 : ℕ := 0x1000800642064206420642064206427
def view20 := Cursor.run 7782 inputs loc20.val (Cursor.chunkAt tape 20)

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

def mask21 : ℕ := 0x64206420642064204000000042040381
def view21 := Cursor.run 7782 inputs loc21.val (Cursor.chunkAt tape 21)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache21 : {v : List Cursor.Small // v = Cursor.keep mask21 view21} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc22 := Cursor.node loc21 mask21 cache21 (by decide +kernel)

def mask22 : ℕ := 0x20000100000800006420642064206427
def view22 := Cursor.run 7782 inputs loc22.val (Cursor.chunkAt tape 22)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache22 : {v : List Cursor.Small // v = Cursor.keep mask22 view22} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc23 := Cursor.node loc22 mask22 cache22 (by decide +kernel)

def mask23 : ℕ := 0x64206420642064206420642064206427
def view23 := Cursor.run 7782 inputs loc23.val (Cursor.chunkAt tape 23)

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

def mask24 : ℕ := 0x80000100000200000400010001
def view24 := Cursor.run 7782 inputs loc24.val (Cursor.chunkAt tape 24)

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

def mask25 : ℕ := 0x40001000064206420642064206420643
def view25 := Cursor.run 7782 inputs loc25.val (Cursor.chunkAt tape 25)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache25 : {v : List Cursor.Small // v = Cursor.keep mask25 view25} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc26 := Cursor.node loc25 mask25 cache25 (by decide +kernel)

def mask26 : ℕ := 0x4000000200100080064206420642067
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

def mask27 : ℕ := 0x20642064204420642044204010000100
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

def mask28 : ℕ := 0x400000010000000401004010040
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

def mask29 : ℕ := 0x4004004004104106420642064206427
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

def mask30 : ℕ := 0x810206420642064204420442050805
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

def mask31 : ℕ := 0x40004000400020001000080004104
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

def mask32 : ℕ := 0x10400200100080041041049264206427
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

def mask33 : ℕ := 0x9264204000010410642040204004004
def view33 := Cursor.run 7782 inputs loc33.val (Cursor.chunkAt tape 33)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache33 : {v : List Cursor.Small // v = Cursor.keep mask33 view33} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc34 := Cursor.node loc33 mask33 cache33 (by decide +kernel)

def mask34 : ℕ := 0x400400020001000080004104104041
def view34 := Cursor.run 7782 inputs loc34.val (Cursor.chunkAt tape 34)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache34 : {v : List Cursor.Small // v = Cursor.keep mask34 view34} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc35 := Cursor.node loc34 mask34 cache34 (by decide +kernel)

def mask35 : ℕ := 0x40404210855421084104104444557e43
def view35 := Cursor.run 7782 inputs loc35.val (Cursor.chunkAt tape 35)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache35 : {v : List Cursor.Small // v = Cursor.keep mask35 view35} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc36 := Cursor.node loc35 mask35 cache35 (by decide +kernel)

def mask36 : ℕ := 0x400015400004444000004040404924
def view36 := Cursor.run 7782 inputs loc36.val (Cursor.chunkAt tape 36)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache36 : {v : List Cursor.Small // v = Cursor.keep mask36 view36} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc37 := Cursor.node loc36 mask36 cache36 (by decide +kernel)

def mask37 : ℕ := 0x8421249f55fffffff
def view37 := Cursor.run 7782 inputs loc37.val (Cursor.chunkAt tape 37)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache37 : {v : List Cursor.Small // v = Cursor.keep mask37 view37} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def terminal := Cursor.doneAt loc37 mask37 cache37 (by decide +kernel)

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
      (show Tick cache rr shape 266 212 4 (113552066387) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 266 216 4 (2302259601598) from by decide +kernel)
      (show Tick cache rr shape 266 220 4 (-12801913427677) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 224 4 (2027507979534) from by decide +kernel)
      (show Tick cache rr shape 266 228 4 (12983867080796) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 266 232 4 (5218026235993) from by decide +kernel)
      (show Tick cache rr shape 266 236 4 (-1518424514041) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 240 4 (-6119015143961) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 266 244 4 (-4429442976038) from by decide +kernel)
      (show Tick cache rr shape 266 248 4 (58022155077) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 266 252 4 (-195177824606) from by decide +kernel)
      (show Tick cache rr shape 266 256 4 (1432366794851) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 266 260 4 (817634981280) from by decide +kernel)
      (show Tick cache rr shape 266 264 1 (155945055434) from by decide +kernel)))))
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
      (show Tick cache rate shape 330 0 1 (25841621498303086873) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 1 1 (670221900268739240) from by decide +kernel)
      (show Tick cache rate shape 330 2 1 (492133806985296159) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 3 1 (144533056573936) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 4 1 (10559115205181617466) from by decide +kernel)
      (show Tick cache rate shape 330 5 1 (-13298269447412649267) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 6 1 (-5276998429911266241) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 7 1 (-4764335850615421) from by decide +kernel)
      (show Tick cache rate shape 330 8 1 (1395649466211271856) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 9 1 (-3441369793323390682) from by decide +kernel)
      (show Tick cache rate shape 330 10 1 (-13031295249027440251) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 11 1 (218380055693203537200) from by decide +kernel)
      (show Tick cache rate shape 330 12 1 (-15613400123823391510) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 13 1 (-4359418634862373798) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 14 1 (7298164126473812) from by decide +kernel)
      (show Tick cache rate shape 330 15 1 (77803744335333689) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 16 1 (202822324455502945) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 17 1 (-2746537333365343809) from by decide +kernel)
      (show Tick cache rate shape 330 18 1 (-773292381456479988) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 19 1 (-50932586015816597733) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 20 1 (-2348289077594023208) from by decide +kernel)
      (show Tick cache rate shape 330 21 1 (136213349018417174133) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 22 1 (489427073668015) from by decide +kernel)
      (show Tick cache rate shape 330 23 1 (-731663834270422256) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 24 1 (12678700205466840) from by decide +kernel)
      (show Tick cache rate shape 330 25 1 (-307353920240719798152) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 26 1 (304670482726864376970) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 27 1 (3207624537936762066) from by decide +kernel)
      (show Tick cache rate shape 330 28 1 (260437024310742235) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 29 1 (56934536803015535561) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 30 1 (-235008016358163064835) from by decide +kernel)
      (show Tick cache rate shape 330 31 1 (1484600659899517535) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 32 1 (46345653451626284) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 33 1 (140367941828203069943) from by decide +kernel)
      (show Tick cache rate shape 330 34 1 (47727181302567520347) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 35 1 (254552487142580318) from by decide +kernel)
      (show Tick cache rate shape 330 36 1 (-324732469994661898) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 37 1 (-474220126302999304085) from by decide +kernel)
      (show Tick cache rate shape 330 38 1 (156067782455845121463) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 39 1 (-2526502625216631706) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 40 1 (-47520356983765204) from by decide +kernel)
      (show Tick cache rate shape 330 41 1 (-308917055170494852177) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 42 1 (-162563932756561437940) from by decide +kernel)
      (show Tick cache rate shape 330 43 1 (847004439274629861) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 44 1 (-748816737435782645) from by decide +kernel)
      (show Tick cache rate shape 330 45 1 (283559273969863210510) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 46 1 (-260973240935748073625) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 47 1 (-10171023031991081614) from by decide +kernel)
      (show Tick cache rate shape 330 48 1 (47797089631993214) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 49 1 (187708472209933561251) from by decide +kernel)
      (show Tick cache rate shape 330 50 1 (25678779371687994243) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 51 1 (-343246408955512598) from by decide +kernel)
      (show Tick cache rate shape 330 52 1 (-238263926082040902) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 53 1 (-441830798383222450618) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 54 1 (184941791108384696429) from by decide +kernel)
      (show Tick cache rate shape 330 55 1 (4368592550603268217) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 56 1 (200306886490286612) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 57 1 (556868324766164394222) from by decide +kernel)
      (show Tick cache rate shape 330 58 1 (182035134364463646131) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 59 1 (139288433385625662) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 60 1 (-41113949872549787) from by decide +kernel)
      (show Tick cache rate shape 330 61 1 (-132479184842593998281) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 62 1 (-40878002738539317965) from by decide +kernel)
      (show Tick cache rate shape 330 63 1 (60324080694772886) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 64 1 (2040787762944880601) from by decide +kernel)
      (show Tick cache rate shape 330 65 1 (602149632981112318505) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 66 1 (-638020204134036638713) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 67 1 (-785501419391301681) from by decide +kernel)
      (show Tick cache rate shape 330 68 1 (691071584972495184) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 69 1 (461404318088257558510) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 70 1 (77834086288783611003) from by decide +kernel)
      (show Tick cache rate shape 330 71 1 (6259756451147047372) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 72 1 (169355981635251274) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 73 1 (514065194792385013979) from by decide +kernel)
      (show Tick cache rate shape 330 74 1 (-285672898031638384467) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 75 1 (-6266798071168820375) from by decide +kernel)
      (show Tick cache rate shape 330 76 1 (-197231985145595260) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 77 1 (280829067318069224052) from by decide +kernel)
      (show Tick cache rate shape 330 78 1 (667700537857342546391) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 79 1 (2276761656204571102) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 80 1 (14160842326725748) from by decide +kernel)
      (show Tick cache rate shape 330 81 1 (171565097279954830849) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 82 1 (144703838353519677138) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 83 1 (1425718254159353708) from by decide +kernel)
      (show Tick cache rate shape 330 84 1 (493926400279521652) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 85 1 (118697185214407267571) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 86 1 (-457359409492076925163) from by decide +kernel)
      (show Tick cache rate shape 330 87 1 (-340407588626395771) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 88 1 (-89381513238560060) from by decide +kernel)
      (show Tick cache rate shape 330 89 1 (-34495290978914196473) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 90 1 (123052119210667623442) from by decide +kernel)
      (show Tick cache rate shape 330 91 1 (510826956452326943) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 92 1 (-1462034509776486059) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 93 1 (2639956617181235625) from by decide +kernel)
      (show Tick cache rate shape 330 94 1 (11113535019294988837) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 95 1 (-533633829988026422059) from by decide +kernel)
      (show Tick cache rate shape 330 96 1 (10800099344019094085) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 97 1 (-102024090963894840950) from by decide +kernel)
      (show Tick cache rate shape 330 98 1 (1901262189780304) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 99 1 (144476932064304434) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 100 1 (-747463464622175602) from by decide +kernel)
      (show Tick cache rate shape 330 101 1 (-862723873479595614092) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 102 1 (352295020332284783871) from by decide +kernel)
      (show Tick cache rate shape 330 103 1 (2648615072628306535) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 104 1 (-170821932399090121) from by decide +kernel)
      (show Tick cache rate shape 330 105 1 (-325366802778899343386) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 106 1 (62759798480860727506) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 107 1 (2597676250019865865) from by decide +kernel)
      (show Tick cache rate shape 330 108 1 (-28770772813801361) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 109 1 (-205836158775130106449) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 110 1 (-52181688720204093322) from by decide +kernel)
      (show Tick cache rate shape 330 111 1 (-1197604330575509530) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 112 1 (382133666431731112) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 113 1 (194748361847197407035) from by decide +kernel)
      (show Tick cache rate shape 330 114 1 (-742241111607311833767) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 115 1 (-5013043491493252047) from by decide +kernel)
      (show Tick cache rate shape 330 116 1 (-728560618265484838) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 117 1 (-951619207003839368894) from by decide +kernel)
      (show Tick cache rate shape 330 118 1 (317780421329541854371) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 119 1 (294479545673352331) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 120 1 (148663175881888036) from by decide +kernel)
      (show Tick cache rate shape 330 121 1 (235151257203848866806) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 122 1 (-92514582234508622423) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 123 1 (-780738158751517609) from by decide +kernel)
      (show Tick cache rate shape 330 124 1 (887908507462894527) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 125 1 (468958036079387767915) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 126 1 (102592498824374001788) from by decide +kernel)
      (show Tick cache rate shape 330 127 1 (-231114166795560726) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 128 1 (66782220016387762) from by decide +kernel)
      (show Tick cache rate shape 330 129 1 (423651092775474607887) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 130 1 (391667796256266687909) from by decide +kernel)
      (show Tick cache rate shape 330 131 1 (1759123452863354919) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 132 1 (-117394344537557626) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 133 1 (-611498261458044213090) from by decide +kernel)
      (show Tick cache rate shape 330 134 1 (-322248374033164994568) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 135 1 (-424895739268737569) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 136 1 (26077976159977674) from by decide +kernel)
      (show Tick cache rate shape 330 137 1 (144188562768833441746) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 138 1 (79938419876508628093) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 139 1 (434398825022331962) from by decide +kernel)
      (show Tick cache rate shape 330 140 1 (-705385278648690526) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 141 1 (-637110358444772542547) from by decide +kernel)
      (show Tick cache rate shape 330 142 1 (-84383571324151836637) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 143 1 (-4227446511887017) from by decide +kernel)
      (show Tick cache rate shape 330 144 1 (115933565801809936) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 145 1 (139190309224121731092) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 146 1 (16382066691079844570) from by decide +kernel)
      (show Tick cache rate shape 330 147 1 (-33674866680798546) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 148 1 (-2697200367802625092) from by decide +kernel)
      (show Tick cache rate shape 330 149 1 (16339204322246236613) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 150 1 (17409355462423864194) from by decide +kernel)
      (show Tick cache rate shape 330 151 1 (-6072743923021027) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 152 1 (-127976007552951951) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 153 1 (324953274139905045332) from by decide +kernel)
      (show Tick cache rate shape 330 154 1 (234714541338155401694) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 155 1 (251491284212365609) from by decide +kernel)
      (show Tick cache rate shape 330 156 1 (75293195508916729) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 157 1 (254158880211176548608) from by decide +kernel)
      (show Tick cache rate shape 330 158 1 (61518907603035236275) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 159 1 (449513696418109023) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 160 1 (14665580521872009) from by decide +kernel)
      (show Tick cache rate shape 330 161 1 (64707953084154707743) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 162 1 (7671532874121514293) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 163 1 (254016881590627249) from by decide +kernel)
      (show Tick cache rate shape 330 164 1 (-67113191899080077) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 165 1 (-248062670658298619150) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 166 1 (-70516863659175034953) from by decide +kernel)
      (show Tick cache rate shape 330 167 1 (-740231172288054144) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 168 1 (119303762240820555) from by decide +kernel)
      (show Tick cache rate shape 330 169 1 (374809689253821019253) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 170 1 (56630953613229784359) from by decide +kernel)
      (show Tick cache rate shape 330 171 1 (194353873176482521) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 172 1 (-26706730049016142) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 173 1 (-93157893412963613245) from by decide +kernel)
      (show Tick cache rate shape 330 174 1 (-20300639972043023944) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 175 1 (-191241979529473949) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 176 1 (-234049439161899530) from by decide +kernel)
      (show Tick cache rate shape 330 177 1 (-590916938733185670688) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 178 1 (-493449223037128012840) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 179 1 (-741134740454280689) from by decide +kernel)
      (show Tick cache rate shape 330 180 1 (331300001948775873) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 181 1 (795116217120383621451) from by decide +kernel)
      (show Tick cache rate shape 330 182 1 (383778815253072135838) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 183 1 (189659946724790703) from by decide +kernel)
      (show Tick cache rate shape 330 184 1 (-61599872342689314) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 185 1 (-173958668581915337655) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 186 1 (-93401239930969044134) from by decide +kernel)
      (show Tick cache rate shape 330 187 1 (-165561069784043820) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 330 188 1 (91622559602240959) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 189 1 (275702023808006534144) from by decide +kernel)
      (show Tick cache rate shape 330 190 1 (274111172373537780943) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 191 1 (574765528398825323) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 192 1 (-290284891797811640) from by decide +kernel)
      (show Tick cache rate shape 330 193 1 (-761571111285573946586) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 194 1 (-439805284111727725163) from by decide +kernel)
      (show Tick cache rate shape 330 195 1 (-304484686884237903) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 196 1 (58618587232753442) from by decide +kernel)
      (show Tick cache rate shape 330 197 1 (171335340765101737305) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 198 1 (108583410617188591677) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 199 1 (275583459179027996) from by decide +kernel)
      (show Tick cache rate shape 330 200 1 (250474865737129752) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 201 1 (555650049516492202281) from by decide +kernel)
      (show Tick cache rate shape 330 202 1 (180342829004336635683) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 203 1 (177599641544655041) from by decide +kernel)
      (show Tick cache rate shape 330 204 1 (-108240290301493176) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 205 1 (-266123516580631875309) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 330 206 1 (-87993036582211872289) from by decide +kernel)
      (show Tick cache rate shape 330 207 1 (-141993076486766781) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 330 208 1 (12392940792715084) from by decide +kernel)
      (show Tick cache rate shape 330 209 1 (34055880766058509520) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 330 210 1 (14520037016073724463) from by decide +kernel)
      (show Tick cache rate shape 330 211 1 (46201000006180713) from by decide +kernel)))))))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev0Eq : ev0.val = highEval 1 0 := by
  rw [ev0.property, rho.property, qq.property]
  exact High.eval_eq 1 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw0Eq : raw0.val = highInput 1 0 := by
  rw [raw0.property, ev0Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev1Eq : ev1.val = highEval 1 1 := by
  rw [ev1.property, rho.property, qq.property]
  exact High.eval_eq 1 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw1Eq : raw1.val = highInput 1 1 := by
  rw [raw1.property, ev1Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev2Eq : ev2.val = highEval 1 2 := by
  rw [ev2.property, rho.property, qq.property]
  exact High.eval_eq 1 2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw2Eq : raw2.val = highInput 1 2 := by
  rw [raw2.property, ev2Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev3Eq : ev3.val = highEval 1 3 := by
  rw [ev3.property, rho.property, qq.property]
  exact High.eval_eq 1 3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw3Eq : raw3.val = highInput 1 3 := by
  rw [raw3.property, ev3Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : HighSetup 1 34 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  interval_cases k
  · rw [← ev0Eq]; decide +kernel
  · rw [← ev1Eq]; decide +kernel
  · rw [← ev2Eq]; decide +kernel
  · rw [← ev3Eq]; decide +kernel

theorem familyEq : fam = highFamily 1 := by
  rw [fam, raw0Eq, raw1Eq, raw2Eq, raw3Eq, High.use_eq]

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact high_bounded _ setup.he

theorem radiusEq : radiusData = highWindow 1 := by decide +kernel

theorem radialOk : RadialTable (physicalSourceRadialMask 1 34 40) radiusData := by
  rw [radiusEq]
  exact highTable setup.hq setup.nonlow

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem corrEq (k : ℕ) (hk : k≤fam.channels) : corr k = priceCorr (pairCorr radiusData (fam.raw k)) := by
  change k≤3 at hk
  interval_cases k
  · exact corr0.property
  · exact corr1.property
  · exact corr2.property
  · exact corr3.property

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rateOk : rate.Sound 7782 164
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (physicalSourceRadialMask 1 34 40))) 1) y r) := by
  rw [rate,saved_eq, Lines1U112.read_eq]
  exact jet_rate bounded radialOk corrEq 1 (rounding_ok (by decide +kernel))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=98264) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=19660) (stop:=98264) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allJet fam atomData 2 := by
  rw [rows2.property,profile2.property]
  exact jet_orders (k:=2) (first:=39320) (stop:=98264) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allJet fam atomData 3 := by
  rw [rows3.property,profile3.property]
  exact jet_orders (k:=3) (first:=58980) (stop:=98264) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,rows2Eq,rows3Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7782 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧
    Pages.check face.1 98264 = true ∧ Pages.check root.1 98264 = true :=
  Graph.stamp_double face.1 rootUses 98264 dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceSchedule : Schedule (rankMaskEnd 1) [0,1,2,3] (jetTarget 39) [face] := by
  rw [show rankMaskEnd 1 = 98264 by decide +kernel]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T16.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T16.template Graph.T16.constants codeWord Graph.T16.parameters)
    rfl Graph.T16.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (rankMaskEnd 1) [3] (jetTarget 40) [root] := by
  rw [show rankMaskEnd 1 = 98264 by decide +kernel]
  exact Graph.schedule_of_support (b:=root.1) (t:=Graph.T16.root)
    dimOk.2.2 rfl
    (Graph.instantiate_support Graph.T16.template Graph.T16.constants codeWord Graph.T16.parameters)
    rfl Graph.T16.cover_root

theorem compiled : bank = directBank 7782 (leanAtom fam face.1) face.1 := by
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
theorem rootResult : (outerAmounts 1 34).1/Imin ≤ (15056954296612:ℝ)/10^18 := by
  refine high_root_coarse (xs:=[root]) (limit:=15056954296612) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  rw [← familyEq]
  exact rateSlice.jetAt (x:=root) paidRoot
    (rhs_of_outs (xs:=Graph.T16.faceUses) (ys:=Graph.T16.rootUses) (by decide) (by decide))
    le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 212 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceResult : (outerAmounts 1 34).2/Imin ≤ (2833062492447:ℝ)/10^18 := by
  refine AngleSum.rate_high_outer (x:=face) (limit:=2833062492447) setup faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T16.faceUses) (ys:=Graph.T16.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R51
