import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R16PrepProof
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

Complete the gate calculation and sum the certified price bounds for row 16.
-/

namespace Outer186.R16
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section
open Graph.T16 (faceUses rootUses)

def rate := costs 7618 59 109 (fun j => if j=0 then 73728 else if j=1 then 49152 else if j=2 then 24576 else 0) (linesOf table 0 109) (saved factors [
  ⟨(0,0,95639),source0⟩,
  ⟨(1,24576,71063),source1⟩,
  ⟨(2,49152,46487),source2⟩,
  ⟨(3,73728,21911),source3⟩])

def mask12 : ℕ := 0x20642040c84081908190810321020401
def view12 := Cursor.run 7618 inputs loc12.val (Cursor.chunkAt tape 12)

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
def view13 := Cursor.run 7618 inputs loc13.val (Cursor.chunkAt tape 13)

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
def view14 := Cursor.run 7618 inputs loc14.val (Cursor.chunkAt tape 14)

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
def view15 := Cursor.run 7618 inputs loc15.val (Cursor.chunkAt tape 15)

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
def view16 := Cursor.run 7618 inputs loc16.val (Cursor.chunkAt tape 16)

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
def view17 := Cursor.run 7618 inputs loc17.val (Cursor.chunkAt tape 17)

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
def view18 := Cursor.run 7618 inputs loc18.val (Cursor.chunkAt tape 18)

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
def view19 := Cursor.run 7618 inputs loc19.val (Cursor.chunkAt tape 19)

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
def view20 := Cursor.run 7618 inputs loc20.val (Cursor.chunkAt tape 20)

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
def view21 := Cursor.run 7618 inputs loc21.val (Cursor.chunkAt tape 21)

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
def view22 := Cursor.run 7618 inputs loc22.val (Cursor.chunkAt tape 22)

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
def view23 := Cursor.run 7618 inputs loc23.val (Cursor.chunkAt tape 23)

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
def view24 := Cursor.run 7618 inputs loc24.val (Cursor.chunkAt tape 24)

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
def view25 := Cursor.run 7618 inputs loc25.val (Cursor.chunkAt tape 25)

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
def view26 := Cursor.run 7618 inputs loc26.val (Cursor.chunkAt tape 26)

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
def view27 := Cursor.run 7618 inputs loc27.val (Cursor.chunkAt tape 27)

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
def view28 := Cursor.run 7618 inputs loc28.val (Cursor.chunkAt tape 28)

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
def view29 := Cursor.run 7618 inputs loc29.val (Cursor.chunkAt tape 29)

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
def view30 := Cursor.run 7618 inputs loc30.val (Cursor.chunkAt tape 30)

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
def view31 := Cursor.run 7618 inputs loc31.val (Cursor.chunkAt tape 31)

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
def view32 := Cursor.run 7618 inputs loc32.val (Cursor.chunkAt tape 32)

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
def view33 := Cursor.run 7618 inputs loc33.val (Cursor.chunkAt tape 33)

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
def view34 := Cursor.run 7618 inputs loc34.val (Cursor.chunkAt tape 34)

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
def view35 := Cursor.run 7618 inputs loc35.val (Cursor.chunkAt tape 35)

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
def view36 := Cursor.run 7618 inputs loc36.val (Cursor.chunkAt tape 36)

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
def view37 := Cursor.run 7618 inputs loc37.val (Cursor.chunkAt tape 37)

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

def rr := Rate.ofPack 7618 (group Bin0.pack)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def bank := evaluateBank 7618 inputs face.1.gates
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7618 bank outs := Cursor.terminalCache (m:=7618) (load:=inputs) face.1 outs terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rootTicket : PLift (rateSlice cache rr shape 212 53 root.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 253 212 4 (13935447078) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 253 216 4 (1157317915577) from by decide +kernel)
      (show Tick cache rr shape 253 220 4 (-4820340574627) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 253 224 4 (1054466122625) from by decide +kernel)
      (show Tick cache rr shape 253 228 4 (3864576220575) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 253 232 4 (875273101187) from by decide +kernel)
      (show Tick cache rr shape 253 236 4 (-136482560487) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 253 240 4 (-2152568936408) from by decide +kernel)
      (Tick.join
      (show Tick cache rr shape 253 244 4 (-275718728837) from by decide +kernel)
      (show Tick cache rr shape 253 248 4 (44691080858) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rr shape 253 252 4 (-7393123851) from by decide +kernel)
      (show Tick cache rr shape 253 256 4 (88047620068) from by decide +kernel))
      (Tick.join
      (show Tick cache rr shape 253 260 4 (260879328678) from by decide +kernel)
      (show Tick cache rr shape 253 264 1 (48844175712) from by decide +kernel)))))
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
      (show Tick cache rate shape 315 0 1 (67580973303465244287) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 1 1 (2119259396837682630) from by decide +kernel)
      (show Tick cache rate shape 315 2 1 (345825505553029942) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 3 1 (9748154626725) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 4 1 (-5806186935712623035) from by decide +kernel)
      (show Tick cache rate shape 315 5 1 (50273019390858088704) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 6 1 (-6928963050172754487) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 7 1 (-462972092163712) from by decide +kernel)
      (show Tick cache rate shape 315 8 1 (372769388216946536) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 9 1 (-2396232303097899525) from by decide +kernel)
      (show Tick cache rate shape 315 10 1 (87873959549138405067) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 11 1 (286036263972531996036) from by decide +kernel)
      (show Tick cache rate shape 315 12 1 (-24549393648521980820) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 13 1 (17095350654160743412) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 14 1 (1207114336080008) from by decide +kernel)
      (show Tick cache rate shape 315 15 1 (10507479175503139) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 16 1 (18456636937456862) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 17 1 (-20017402611558599) from by decide +kernel)
      (show Tick cache rate shape 315 18 1 (83469093362075031917) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 19 1 (-712197369121211903090) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 20 1 (-1633014042502805728) from by decide +kernel)
      (show Tick cache rate shape 315 21 1 (286105643689122968180) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 22 1 (61994531396927) from by decide +kernel)
      (show Tick cache rate shape 315 23 1 (-130586955703505742) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 24 1 (39928388041046338) from by decide +kernel)
      (show Tick cache rate shape 315 25 1 (-1097958370789988692558) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 26 1 (311721740872290974843) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 27 1 (729345657999388389) from by decide +kernel)
      (show Tick cache rate shape 315 28 1 (4551332501275849) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 29 1 (1308922420413156292322) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 30 1 (-817349675944606072333) from by decide +kernel)
      (show Tick cache rate shape 315 31 1 (639030274872351066) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 32 1 (181598828901060) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 33 1 (1510129650039975159970) from by decide +kernel)
      (show Tick cache rate shape 315 34 1 (344910063024515478886) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 35 1 (167646286300513830) from by decide +kernel)
      (show Tick cache rate shape 315 36 1 (-2254268941853513) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 37 1 (-6305292108613296491760) from by decide +kernel)
      (show Tick cache rate shape 315 38 1 (545085649184943854250) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 39 1 (-1397725075894361458) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 40 1 (-124842565910822) from by decide +kernel)
      (show Tick cache rate shape 315 41 1 (-3050637060800985770020) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 42 1 (-1071196339752975089167) from by decide +kernel)
      (show Tick cache rate shape 315 43 1 (538153836560005690) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 44 1 (-26817304421046386) from by decide +kernel)
      (show Tick cache rate shape 315 45 1 (-879940232425106710495) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 46 1 (105060515984121577139) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 47 1 (-3236647561046547623) from by decide +kernel)
      (show Tick cache rate shape 315 48 1 (142844060973922) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 49 1 (2695180642169738439712) from by decide +kernel)
      (show Tick cache rate shape 315 50 1 (2927603272409250041) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 51 1 (-204478649872783513) from by decide +kernel)
      (show Tick cache rate shape 315 52 1 (-2407923312313153) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 53 1 (-3777150206279426599659) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 54 1 (173278706465725203806) from by decide +kernel)
      (show Tick cache rate shape 315 55 1 (1562326677994500287) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 56 1 (1133555715777072) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 57 1 (6189033679786492467664) from by decide +kernel)
      (show Tick cache rate shape 315 58 1 (1072294956431295405445) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 59 1 (119193011427807109) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 60 1 (-127366608419260) from by decide +kernel)
      (show Tick cache rate shape 315 61 1 (-2331519755494796115356) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 62 1 (-76731675932842176572) from by decide +kernel)
      (show Tick cache rate shape 315 63 1 (13367869514907220) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 64 1 (-23550734726312498) from by decide +kernel)
      (show Tick cache rate shape 315 65 1 (3714003487396667876846) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 66 1 (-1162390558806432070247) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 67 1 (-67315772998663704) from by decide +kernel)
      (show Tick cache rate shape 315 68 1 (8586528391777477) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 69 1 (7772612002101319115856) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 70 1 (235743069143610531710) from by decide +kernel)
      (show Tick cache rate shape 315 71 1 (2817114658416294915) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 72 1 (810254437402076) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 73 1 (6358817741620036443385) from by decide +kernel)
      (show Tick cache rate shape 315 74 1 (-850121822151661798369) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 75 1 (-2862933365785465583) from by decide +kernel)
      (show Tick cache rate shape 315 76 1 (-15174027998553958) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 77 1 (333868925446329075013) from by decide +kernel)
      (show Tick cache rate shape 315 78 1 (1612136130857492535379) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 79 1 (500655254318991758) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 80 1 (26798586134602) from by decide +kernel)
      (show Tick cache rate shape 315 81 1 (1542303061235882921728) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 82 1 (839470504100758278265) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 83 1 (692806078608530960) from by decide +kernel)
      (show Tick cache rate shape 315 84 1 (11926947255642279) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 85 1 (2694417908324550465315) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 86 1 (-1260249689264891509170) from by decide +kernel)
      (show Tick cache rate shape 315 87 1 (101915733750962173) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 88 1 (-1171300379894096) from by decide +kernel)
      (show Tick cache rate shape 315 89 1 (-1014111154153365938018) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 90 1 (104025611781240343083) from by decide +kernel)
      (show Tick cache rate shape 315 91 1 (62137753915698980) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 92 1 (-243928438204477901) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 93 1 (789524842541558732) from by decide +kernel)
      (show Tick cache rate shape 315 94 1 (-222330573575375348838) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 95 1 (-667346966444445838784) from by decide +kernel)
      (show Tick cache rate shape 315 96 1 (22094780018529812411) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 97 1 (-250623084645553428072) from by decide +kernel)
      (show Tick cache rate shape 315 98 1 (453601881678987) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 99 1 (18606795873046371) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 100 1 (-4204229652649343) from by decide +kernel)
      (show Tick cache rate shape 315 101 1 (-5139003249984236084049) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 102 1 (652039227612957380579) from by decide +kernel)
      (show Tick cache rate shape 315 103 1 (645635775889860205) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 104 1 (-927820400155706) from by decide +kernel)
      (show Tick cache rate shape 315 105 1 (-5629917025576495121577) from by decide +kernel))))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 106 1 (4314219943309139136) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 107 1 (1053091848776913476) from by decide +kernel)
      (show Tick cache rate shape 315 108 1 (-62248865667514) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 109 1 (-2721026013136446306302) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 110 1 (-4960118784026293572) from by decide +kernel)
      (show Tick cache rate shape 315 111 1 (-499315826559294677) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 112 1 (7002951739867993) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 113 1 (3242833264033190726970) from by decide +kernel)
      (show Tick cache rate shape 315 114 1 (-2097711437035739643568) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 115 1 (-1497742659673446993) from by decide +kernel)
      (show Tick cache rate shape 315 116 1 (-7469050202306161) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 117 1 (-12947991947989847339754) from by decide +kernel)
      (show Tick cache rate shape 315 118 1 (858364212401785875502) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 119 1 (-281323867869443899) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 120 1 (844487460806383) from by decide +kernel)
      (show Tick cache rate shape 315 121 1 (4876771520284540184254) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 122 1 (-77952651459760404143) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 123 1 (-122640778576928698) from by decide +kernel)
      (show Tick cache rate shape 315 124 1 (7327953879491771) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 125 1 (1264304482261886669495) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 126 1 (307104664312669041212) from by decide +kernel)
      (show Tick cache rate shape 315 127 1 (-42564043461485979) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 128 1 (415460951485676) from by decide +kernel)
      (show Tick cache rate shape 315 129 1 (2487299233475624252187) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 130 1 (1676763204108555385429) from by decide +kernel)
      (show Tick cache rate shape 315 131 1 (582052403254148099) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 132 1 (-484809469851107) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 133 1 (-6246862470361684029923) from by decide +kernel)
      (show Tick cache rate shape 315 134 1 (-1681223600619888219292) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 135 1 (18821061743975905) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 136 1 (60552739341450) from by decide +kernel)
      (show Tick cache rate shape 315 137 1 (2351692264667373182635) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 138 1 (122230341996741902526) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 139 1 (77326936591674413) from by decide +kernel)
      (show Tick cache rate shape 315 140 1 (13205121404020313) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 141 1 (-2853136505023296680020) from by decide +kernel)
      (show Tick cache rate shape 315 142 1 (-312427330279118881157) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 143 1 (-12007781650801781) from by decide +kernel)
      (show Tick cache rate shape 315 144 1 (-1083176545806796) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 145 1 (1058688798786555445149) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 146 1 (21853979347461182433) from by decide +kernel)
      (show Tick cache rate shape 315 147 1 (-3549663481050911) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 148 1 (-436209186619439338) from by decide +kernel)
      (show Tick cache rate shape 315 149 1 (-66927119722133110014) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 150 1 (21232558299943562135) from by decide +kernel)
      (show Tick cache rate shape 315 151 1 (-760353652670483) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 152 1 (-27234733330449733) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 153 1 (505120646832338946998) from by decide +kernel)
      (show Tick cache rate shape 315 154 1 (481138249575978443342) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 155 1 (32553205834493873) from by decide +kernel)
      (show Tick cache rate shape 315 156 1 (314813124303147) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 157 1 (1661472656419951729869) from by decide +kernel)
      (show Tick cache rate shape 315 158 1 (4044493231547360428) from by decide +kernel)))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 159 1 (101023396093931637) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 160 1 (36249402991052) from by decide +kernel)
      (show Tick cache rate shape 315 161 1 (1203984532237237751907) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 162 1 (491085411737196602) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 163 1 (91409038416339096) from by decide +kernel)
      (show Tick cache rate shape 315 164 1 (-474706661994601) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 165 1 (-2187999643827014658608) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 166 1 (-5366890435098751363) from by decide +kernel)
      (show Tick cache rate shape 315 167 1 (-209203831407111869) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 168 1 (561057355347808) from by decide +kernel)
      (show Tick cache rate shape 315 169 1 (5523293965008027300751) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 170 1 (5167313066705043517) from by decide +kernel)
      (show Tick cache rate shape 315 171 1 (-15191422458403652) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 172 1 (-70889372782964) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 173 1 (-2085036062340614467695) from by decide +kernel)
      (show Tick cache rate shape 315 174 1 (-1747874429895855101) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 175 1 (-28643019951094182) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 176 1 (-2867886565912455) from by decide +kernel)
      (show Tick cache rate shape 315 177 1 (-1556756325926907522218) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 178 1 (-1260602631767118500003) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 179 1 (-127053505326263071) from by decide +kernel)
      (show Tick cache rate shape 315 180 1 (2600584149492921) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 181 1 (3847259555444825958954) from by decide +kernel)
      (show Tick cache rate shape 315 182 1 (1227387917668676317376) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 183 1 (-2190715564412924) from by decide +kernel)
      (show Tick cache rate shape 315 184 1 (-264567170129212) from by decide +kernel))))))
      (Tick.join
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 185 1 (-1431004957404253816200) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 186 1 (-93482163975745061746) from by decide +kernel)
      (show Tick cache rate shape 315 187 1 (-16026671532597040) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 315 188 1 (1892015834315473) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 189 1 (1014063212662542384089) from by decide +kernel)
      (show Tick cache rate shape 315 190 1 (850303909463986059210) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 191 1 (126710881881786180) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 192 1 (-3897349809756565) from by decide +kernel)
      (show Tick cache rate shape 315 193 1 (-5050132519513275170425) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 194 1 (-1683950482496938571272) from by decide +kernel)
      (show Tick cache rate shape 315 195 1 (602774680594453) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 196 1 (437182226638693) from by decide +kernel)
      (show Tick cache rate shape 315 197 1 (1888222751635997838442) from by decide +kernel)))))
      (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 198 1 (127834322667342603060) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 199 1 (33796704916624426) from by decide +kernel)
      (show Tick cache rate shape 315 200 1 (2236343959260615) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 201 1 (6351393106817666100441) from by decide +kernel)
      (show Tick cache rate shape 315 202 1 (842830861107085775447) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 203 1 (51938493895094393) from by decide +kernel)
      (show Tick cache rate shape 315 204 1 (-546212419345565) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 205 1 (-4780541500361689930271) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 315 206 1 (-124652675786886792284) from by decide +kernel)
      (show Tick cache rate shape 315 207 1 (-15934553849049433) from by decide +kernel)))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 315 208 1 (35721562548126) from by decide +kernel)
      (show Tick cache rate shape 315 209 1 (903705945780232569404) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 315 210 1 (7651011128480944294) from by decide +kernel)
      (show Tick cache rate shape 315 211 1 (4645177886368909) from by decide +kernel)))))))))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev0Eq : ev0.val = highEval 0 0 := by
  rw [ev0.property, rho.property, qq.property]
  exact High.eval_eq 0 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw0Eq : raw0.val = highInput 0 0 := by
  rw [raw0.property, ev0Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev1Eq : ev1.val = highEval 0 1 := by
  rw [ev1.property, rho.property, qq.property]
  exact High.eval_eq 0 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw1Eq : raw1.val = highInput 0 1 := by
  rw [raw1.property, ev1Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev2Eq : ev2.val = highEval 0 2 := by
  rw [ev2.property, rho.property, qq.property]
  exact High.eval_eq 0 2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw2Eq : raw2.val = highInput 0 2 := by
  rw [raw2.property, ev2Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem ev3Eq : ev3.val = highEval 0 3 := by
  rw [ev3.property, rho.property, qq.property]
  exact High.eval_eq 0 3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem raw3Eq : raw3.val = highInput 0 3 := by
  rw [raw3.property, ev3Eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : HighSetup 0 16 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  interval_cases k
  · rw [← ev0Eq]; decide +kernel
  · rw [← ev1Eq]; decide +kernel
  · rw [← ev2Eq]; decide +kernel
  · rw [← ev3Eq]; decide +kernel

theorem familyEq : fam = highFamily 0 := by
  rw [fam, raw0Eq, raw1Eq, raw2Eq, raw3Eq, High.use_eq]

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact high_bounded _ setup.he

theorem radiusEq : radiusData = highWindow 0 := by decide +kernel

theorem radialOk : RadialTable (physicalSourceRadialMask 0 16 40) radiusData := by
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
theorem rateOk : rate.Sound 7618 164
    (fun y r => 10^10*price (combined (erasedV (jetDensity fam (physicalSourceRadialMask 0 16 40))) 0) y r) := by
  rw [rate,saved_eq]
  exact jet_rate bounded radialOk corrEq 0 (rounding_ok (by decide +kernel))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=95639) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=24576) (stop:=95639) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows2Eq : rows2.val = allJet fam atomData 2 := by
  rw [rows2.property,profile2.property]
  exact jet_orders (k:=2) (first:=49152) (stop:=95639) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows3Eq : rows3.val = allJet fam atomData 3 := by
  rw [rows3.property,profile3.property]
  exact jet_orders (k:=3) (first:=73728) (stop:=95639) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,rows2Eq,rows3Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7618 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧
    Pages.check face.1 95639 = true ∧ Pages.check root.1 95639 = true :=
  Graph.stamp_double face.1 rootUses 95639 dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem faceSchedule : Schedule (rankMaskEnd 0) [0,1,2,3] (jetTarget 39) [face] := by
  rw [show rankMaskEnd 0 = 95639 by decide +kernel]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T16.face)
    dimOk.2.1 rfl
    (Graph.instantiate_support Graph.T16.template Graph.T16.constants codeWord Graph.T16.parameters)
    rfl Graph.T16.cover_face

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootSchedule : Schedule (rankMaskEnd 0) [3] (jetTarget 40) [root] := by
  rw [show rankMaskEnd 0 = 95639 by decide +kernel]
  exact Graph.schedule_of_support (b:=root.1) (t:=Graph.T16.root)
    dimOk.2.2 rfl
    (Graph.instantiate_support Graph.T16.template Graph.T16.constants codeWord Graph.T16.parameters)
    rfl Graph.T16.cover_root

theorem compiled : bank = directBank 7618 (leanAtom fam face.1) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paidRoot :
    rateSlice cache (Rate.ofPack 7618 (group (binaryRoot 0))) shape 212 53 root.2 = true := by
  have h := rootTicket.down
  rw [rr, Bin0.packEq] at h
  exact h

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rootResult : (outerAmounts 0 16).1/Imin ≤ (631278927:ℝ)/10^18 := by
  refine high_root_coarse (xs:=[root]) (limit:=631278927) setup (by decide +kernel) rootSchedule ?_ (by decide +kernel)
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
theorem faceResult : (outerAmounts 0 16).2/Imin ≤ (133008010:ℝ)/10^18 := by
  refine AngleSum.rate_high_outer (x:=face) (limit:=133008010) setup faceSchedule ?_ (by decide +kernel)
  rw [← familyEq]
  exact rateSlice.jet (x:=face) paid
    (lhs_of_outs (xs:=Graph.T16.faceUses) (ys:=Graph.T16.rootUses) (by decide))
    le_rfl dimOk.1 compiled (by decide +kernel) bounded setup.hn rateOk

end
end Outer186.R16
