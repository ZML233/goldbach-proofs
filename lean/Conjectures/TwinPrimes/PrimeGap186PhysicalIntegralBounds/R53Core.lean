import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Coefficients
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SquareBits
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.RhoShort
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PriceTables
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Foundations
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row0Pair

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
Outer certificate layout adapted from jinyouzhi. The four inner
tables use the following verified contributions by jinyouzhi.
67b164ca6823006b855d81be24f36d746509e7ca
8543934dcd29bf3bc344999ac2fd287e0ab8fafb
78e0175be335c84ca292d02367d9df5561bd3ae9
905bc3171de7cfa416e31e300a91433b11ac05dd
Total trial integrals by shioko-chan
7b52f5db5ed31523fbbb10f0cce6085ff5329c59
-/


namespace Outer186.R53
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def qq : {v : Eval // v = Low.reciprocal 4703 44781} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def decayData : {v : ℕ // v = Steps.decayed (tiltSize 4703) 26940466277221987988496524560332540392890825404535467532981581760331 bank4703.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def tiltedVal : {v : Eval // v = Low.unit (append lanes (tiltSize 4703) decayData.val (DickmanNat.rep lanes (N-tiltSize 4703)))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def tilted : {v : Eval // v = Low.tilt 4703 26940466277221987988496524560332540392890825404535467532981581760331} :=
  ⟨tiltedVal.val,by rw [tiltedVal.property,decayData.property,Steps.decayed_eq,bank4703Eq]; rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step5 : {v : Low.State // v = Low.steps qq.val 0 Low.base 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step10 : {v : Low.State // v = Low.steps qq.val 5 step5.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step15 : {v : Low.State // v = Low.steps qq.val 10 step10.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def step20 : {v : Low.State // v = Low.steps qq.val 15 step15.val 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def tailE : {v : Eval // v = Low.tail qq.val 20 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def side0 : {v : Eval // v = Low.finish 4703 9754 20 tilted.val tailE.val step20.val 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def side1 : {v : Eval // v = Low.finish 4703 9754 20 tilted.val tailE.val step20.val 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def inputPair : {v : ℕ // v = Low.result 4703 side0.val side1.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def fam := DualInput.use 4703 inputPair.val

def atomData : List RankAtom :=
  [⟨0,0,0,82531⟩, ⟨1,0,4703,82531⟩, ⟨0,2,0,82531⟩, ⟨1,2,4703,82531⟩, ⟨0,4,0,82531⟩, ⟨1,4,4703,82531⟩, ⟨0,6,0,82531⟩, ⟨1,6,4703,82531⟩, ⟨0,8,0,82531⟩, ⟨1,8,4703,82531⟩, ⟨0,10,0,82531⟩, ⟨1,10,4703,82531⟩, ⟨0,12,0,82531⟩, ⟨1,12,4703,82531⟩, ⟨0,11,0,82531⟩, ⟨0,9,0,82531⟩, ⟨0,3,0,82531⟩, ⟨0,7,0,82531⟩, ⟨0,5,0,82531⟩, ⟨1,3,4703,82531⟩, ⟨1,5,4703,82531⟩, ⟨1,7,4703,82531⟩, ⟨1,9,4703,82531⟩, ⟨1,11,4703,82531⟩]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg0 : {v : ℕ // v = Swift.between 0 82531 (fam.raw 0)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_0 : {v : ℕ // v = Selected.scan (Selected.lay 0 82531 arg0.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_23 : {v : ℕ // v = Selected.scan (Selected.lay 0 82531 arg0.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_46 : {v : ℕ // v = Selected.scan (Selected.lay 0 82531 arg0.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_69 : {v : ℕ // v = Selected.scan (Selected.lay 0 82531 arg0.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_92 : {v : ℕ // v = Selected.scan (Selected.lay 0 82531 arg0.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_115 : {v : ℕ // v = Selected.scan (Selected.lay 0 82531 arg0.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p0 : {v : Row // v = Selected.tailRow 0 82531 72
    (term0_0.val +
      (term0_23.val <<< 23) +
      (term0_46.val <<< 46) +
      (term0_69.val <<< 69) +
      (term0_92.val <<< 92) +
      (term0_115.val <<< 115))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def profile0 : {v : Row // v = jetProfile fam 0 0 82531} :=
  ⟨p0.val, by
    rw [p0.property,term0_0.property,term0_23.property,term0_46.property,term0_69.property,term0_92.property,term0_115.property,Selected.together,arg0.property,← jetSquare_eq _ _ (by decide : 0+82531≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg1 : {v : ℕ // v = Swift.between 4703 82531 (fam.raw 1)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_0 : {v : ℕ // v = Selected.scan (Selected.lay 4703 82531 arg1.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_23 : {v : ℕ // v = Selected.scan (Selected.lay 4703 82531 arg1.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_46 : {v : ℕ // v = Selected.scan (Selected.lay 4703 82531 arg1.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_69 : {v : ℕ // v = Selected.scan (Selected.lay 4703 82531 arg1.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_92 : {v : ℕ // v = Selected.scan (Selected.lay 4703 82531 arg1.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_115 : {v : ℕ // v = Selected.scan (Selected.lay 4703 82531 arg1.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p1 : {v : Row // v = Selected.tailRow 4703 82531 72
    (term1_0.val +
      (term1_23.val <<< 23) +
      (term1_46.val <<< 46) +
      (term1_69.val <<< 69) +
      (term1_92.val <<< 92) +
      (term1_115.val <<< 115))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def profile1 : {v : Row // v = jetProfile fam 1 4703 82531} :=
  ⟨p1.val, by
    rw [p1.property,term1_0.property,term1_23.property,term1_46.property,term1_69.property,term1_92.property,term1_115.property,Selected.together,arg1.property,← jetSquare_eq _ _ (by decide : 4703+82531≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_0 : {v : List Row // v = Swift.upList 0 82531 1 profile0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_1 : {v : List Row // v = Swift.upList 0 82531 1 (power0_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_2 : {v : List Row // v = Swift.upList 0 82531 1 (power0_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_3 : {v : List Row // v = Swift.upList 0 82531 1 (power0_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_4 : {v : List Row // v = Swift.upList 0 82531 1 (power0_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_5 : {v : List Row // v = Swift.upList 0 82531 1 (power0_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_6 : {v : List Row // v = Swift.upList 0 82531 1 (power0_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_7 : {v : List Row // v = Swift.upList 0 82531 1 (power0_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_8 : {v : List Row // v = Swift.upList 0 82531 1 (power0_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_9 : {v : List Row // v = Swift.upList 0 82531 1 (power0_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_10 : {v : List Row // v = Swift.upList 0 82531 1 (power0_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_11 : {v : List Row // v = Swift.upList 0 82531 1 (power0_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows0 : {v : List Row // v = Swift.shortPowers 0 82531 12 profile0.val} :=
  ⟨(grow power0_0.val (grow power0_1.val (grow power0_2.val (grow power0_3.val (grow power0_4.val (grow power0_5.val (grow power0_6.val (grow power0_7.val (grow power0_8.val (grow power0_9.val (grow power0_10.val power0_11.val))))))))))).map (shifted lanes 0), by
    rw [power0_11.property,power0_10.property,power0_9.property,power0_8.property,power0_7.property,power0_6.property,power0_5.property,power0_4.property,power0_3.property,power0_2.property,power0_1.property,power0_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_0 : {v : List Row // v = Swift.upList 4703 82531 1 profile1.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_1 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_2 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_3 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_4 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_5 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_6 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_7 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_8 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_9 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_10 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_11 : {v : List Row // v = Swift.upList 4703 82531 1 (power1_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows1 : {v : List Row // v = Swift.shortPowers 4703 87234 12 profile1.val} :=
  ⟨(grow power1_0.val (grow power1_1.val (grow power1_2.val (grow power1_3.val (grow power1_4.val (grow power1_5.val (grow power1_6.val (grow power1_7.val (grow power1_8.val (grow power1_9.val (grow power1_10.val power1_11.val))))))))))).map (shifted lanes 4703), by
    rw [power1_11.property,power1_10.property,power1_9.property,power1_8.property,power1_7.property,power1_6.property,power1_5.property,power1_4.property,power1_3.property,power1_2.property,power1_1.property,power1_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

def storage := loadAtoms atomData rows0.val rows1.val (allJet fam atomData 2) (allJet fam atomData 3)
def source := start 7093 atomData storage

def ids0 : List ℕ := [0]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab0 : {v : List Cell // v = ids0.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids1 : List ℕ := [2]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab1 : {v : List Cell // v = ids1.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids2 : List ℕ := [16]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab2 : {v : List Cell // v = ids2.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids3 : List ℕ := [4]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab3 : {v : List Cell // v = ids3.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids4 : List ℕ := [18]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab4 : {v : List Cell // v = ids4.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids5 : List ℕ := [6]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab5 : {v : List Cell // v = ids5.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids6 : List ℕ := [17]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab6 : {v : List Cell // v = ids6.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids7 : List ℕ := [8]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab7 : {v : List Cell // v = ids7.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids8 : List ℕ := [15]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab8 : {v : List Cell // v = ids8.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids9 : List ℕ := [10]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab9 : {v : List Cell // v = ids9.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids10 : List ℕ := [14]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab10 : {v : List Cell // v = ids10.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids11 : List ℕ := [12]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab11 : {v : List Cell // v = ids11.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids12 : List ℕ := [1]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab12 : {v : List Cell // v = ids12.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids13 : List ℕ := [3]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab13 : {v : List Cell // v = ids13.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids14 : List ℕ := [19]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab14 : {v : List Cell // v = ids14.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids15 : List ℕ := [5]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab15 : {v : List Cell // v = ids15.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids16 : List ℕ := [20]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab16 : {v : List Cell // v = ids16.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids17 : List ℕ := [7]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab17 : {v : List Cell // v = ids17.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids18 : List ℕ := [21]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab18 : {v : List Cell // v = ids18.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids19 : List ℕ := [9]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab19 : {v : List Cell // v = ids19.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids20 : List ℕ := [22]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab20 : {v : List Cell // v = ids20.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids21 : List ℕ := [11]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab21 : {v : List Cell // v = ids21.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids22 : List ℕ := [23]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab22 : {v : List Cell // v = ids22.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids23 : List ℕ := [13]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab23 : {v : List Cell // v = ids23.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def inputs := buffered source [
  ⟨ids0,slab0⟩,
  ⟨ids1,slab1⟩,
  ⟨ids2,slab2⟩,
  ⟨ids3,slab3⟩,
  ⟨ids4,slab4⟩,
  ⟨ids5,slab5⟩,
  ⟨ids6,slab6⟩,
  ⟨ids7,slab7⟩,
  ⟨ids8,slab8⟩,
  ⟨ids9,slab9⟩,
  ⟨ids10,slab10⟩,
  ⟨ids11,slab11⟩,
  ⟨ids12,slab12⟩,
  ⟨ids13,slab13⟩,
  ⟨ids14,slab14⟩,
  ⟨ids15,slab15⟩,
  ⟨ids16,slab16⟩,
  ⟨ids17,slab17⟩,
  ⟨ids18,slab18⟩,
  ⟨ids19,slab19⟩,
  ⟨ids20,slab20⟩,
  ⟨ids21,slab21⟩,
  ⟨ids22,slab22⟩,
  ⟨ids23,slab23⟩]

open Graph.T52 (faceUses)

def tape := Graph.instantiate Graph.T52.template Graph.T52.constants 82531
def face : Piece := (⟨atomData,tape,faceUses⟩,1470327842999150760154139505593326983962041162290983354709721605125629318463059746089)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dims : {v : ℕ // v = Graph.stamp face.1 87234} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def shape := dims.val-1

def bank := evaluateBank 7093 inputs face.1.gates

def loc0 := Cursor.beginAt 7093 inputs tape

def mask0 : ℕ := 0x1bd4d519b3a22c67e808ac32abd001b
def view0 := Cursor.run 7093 inputs loc0.val (Cursor.chunkAt tape 0)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache0 : {v : List Cursor.Small // v = Cursor.keep mask0 view0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc1 := Cursor.node loc0 mask0 cache0 (by decide +kernel)

def mask1 : ℕ := 0x5208aaaa900000154812db5ad6940601
def view1 := Cursor.run 7093 inputs loc1.val (Cursor.chunkAt tape 1)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache1 : {v : List Cursor.Small // v = Cursor.keep mask1 view1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc2 := Cursor.node loc1 mask1 cache1 (by decide +kernel)

def mask2 : ℕ := 0x1155a8026651b16cd004000000251ef9
def view2 := Cursor.run 7093 inputs loc2.val (Cursor.chunkAt tape 2)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache2 : {v : List Cursor.Small // v = Cursor.keep mask2 view2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc3 := Cursor.node loc2 mask2 cache2 (by decide +kernel)

def mask3 : ℕ := 0x215602a9529daa00005543a8056a1f9
def view3 := Cursor.run 7093 inputs loc3.val (Cursor.chunkAt tape 3)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache3 : {v : List Cursor.Small // v = Cursor.keep mask3 view3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc4 := Cursor.node loc3 mask3 cache3 (by decide +kernel)

def mask4 : ℕ := 0xe0021202400443202009a0216082f00f
def view4 := Cursor.run 7093 inputs loc4.val (Cursor.chunkAt tape 4)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache4 : {v : List Cursor.Small // v = Cursor.keep mask4 view4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc5 := Cursor.node loc4 mask4 cache4 (by decide +kernel)

def mask5 : ℕ := 0x44a002104000422004208822239
def view5 := Cursor.run 7093 inputs loc5.val (Cursor.chunkAt tape 5)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache5 : {v : List Cursor.Small // v = Cursor.keep mask5 view5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def loc6 := Cursor.node loc5 mask5 cache5 (by decide +kernel)

def mask6 : ℕ := 0x2900010a00e4000080011014028080e1
def view6 := Cursor.run 7093 inputs loc6.val (Cursor.chunkAt tape 6)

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

def mask7 : ℕ := 0x20802020104020822080800008040009
def view7 := Cursor.run 7093 inputs loc7.val (Cursor.chunkAt tape 7)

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

def mask8 : ℕ := 0x1041048421208241
def view8 := Cursor.run 7093 inputs loc8.val (Cursor.chunkAt tape 8)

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
def terminal := Cursor.doneAt loc8 mask8 cache8 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def factorRaw : {v : ℕ // v = revResize lanes lanes 12 2303 (powerRun 26979441143160351495916065519344685730324423855106430037889598393091 17 2303 1123639704681387905451488523918821452307445125411853747881765717201878).1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def certify : PLift (84931 = firstRadial 2 1 39 ∧ 87234 = endRadial 2 1 ∧ factorRaw.val = lowFactor 2 1 39 84931 (87234-84931)) := ⟨by decide +kernel⟩

def packWeight := lowInvoice 2 1 84931 87234 factorRaw.val

def rate := Rate.ofPack 7093 (group packWeight)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cache : Cache 7093 bank faceUses := Cursor.terminalCache (m:=7093) (load:=inputs) face.1 faceUses terminal

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def faceTicket : PLift (rateSlice cache rate shape 0 53 face.2 = true) := by
  refine ⟨?_⟩
  exact Tick.total
    (Tick.join
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 262 0 5 (5857353) from by decide +kernel)
      (show Tick cache rate shape 262 5 5 (-15836333) from by decide +kernel))
      (Tick.join
      (show Tick cache rate shape 262 10 5 (3357966) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 262 15 5 (3026701) from by decide +kernel)
      (show Tick cache rate shape 262 20 5 (9520683) from by decide +kernel))))
      (Tick.join
      (Tick.join
      (show Tick cache rate shape 262 25 5 (-5454190) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 262 30 5 (-634999) from by decide +kernel)
      (show Tick cache rate shape 262 35 5 (1582058) from by decide +kernel)))
      (Tick.join
      (show Tick cache rate shape 262 40 5 (-2131190) from by decide +kernel)
      (Tick.join
      (show Tick cache rate shape 262 45 5 (1136575) from by decide +kernel)
      (show Tick cache rate shape 262 50 3 (-226237) from by decide +kernel)))))
    (by decide +kernel) (by decide +kernel)

theorem step5Eq : step5.val = Low.state qq.val 5 := by
  rw [step5.property,Low.base_eq qq.val,Low.steps_eq]

theorem step10Eq : step10.val = Low.state qq.val 10 := by
  rw [step10.property,step5Eq,Low.steps_eq]

theorem step15Eq : step15.val = Low.state qq.val 15 := by
  rw [step15.property,step10Eq,Low.steps_eq]

theorem step20Eq : step20.val = Low.state qq.val 20 := by
  rw [step20.property,step15Eq,Low.steps_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side0Eq : side0.val = DualInput.data 4703 9754 44781 26940466277221987988496524560332540392890825404535467532981581760331 0 := by
  rw [side0.property,tilted.property,tailE.property,step20Eq,qq.property]
  exact Low.finish_eq 4703 9754 44781 26940466277221987988496524560332540392890825404535467532981581760331 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem side1Eq : side1.val = DualInput.data 4703 9754 44781 26940466277221987988496524560332540392890825404535467532981581760331 1 := by
  rw [side1.property,tilted.property,tailE.property,step20Eq,qq.property]
  exact Low.finish_eq 4703 9754 44781 26940466277221987988496524560332540392890825404535467532981581760331 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem inputEq : inputPair.val = DualInput.pair 4703 9754 44781 26940466277221987988496524560332540392890825404535467532981581760331 := by
  rw [inputPair.property,side0Eq,side1Eq,Low.result_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem familyEq : fam = lowFamily 2 1 :=
  (DualInput.spec (b := 2) (q := 1) (a := 4703) (c := 9754) (t := 44781) (z := 26940466277221987988496524560332540392890825404535467532981581760331)
    (by decide +kernel) inputEq (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 2 1 := by
  refine ⟨by decide +kernel, ?_, certify.down.2.1.symm.le.trans (by decide)⟩
  exact (DualInput.spec (b := 2) (q := 1) (a := 4703) (c := 9754) (t := 44781) (z := 26940466277221987988496524560332540392890825404535467532981581760331)
    (by decide +kernel) inputEq (by decide +kernel)).2

theorem bounded : fam.Bounded := by
  rw [familyEq]
  exact low_bounded setup.hk setup.he

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows0Eq : rows0.val = allJet fam atomData 0 := by
  rw [rows0.property,profile0.property]
  exact jet_orders (k:=0) (first:=0) (stop:=82531) bounded 12 (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem rows1Eq : rows1.val = allJet fam atomData 1 := by
  rw [rows1.property,profile1.property]
  exact jet_orders (k:=1) (first:=4703) (stop:=87234) bounded 12 (by decide +kernel)

theorem storageEq : storage = leanAtom fam ⟨atomData,[],[]⟩ := by
  rw [storage,rows0Eq,rows1Eq,allJet_eq,leanAtom_eq]
theorem inputsEq : inputs = starting 7093 atomData storage := by
  rw [inputs,buffered_eq,source,start_eq]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem dimOk : Graph.packedDimensions face.1 = some shape ∧ Pages.check face.1 87234 = true :=
  Graph.stamp_single (b := face.1) (stop:=87234) dims (by decide +kernel)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem sched : Schedule (endRadial 2 1) [1] (jetTarget 39) [face] := by
  rw [← certify.down.2.1]
  exact Graph.schedule_of_support (b:=face.1) (t:=Graph.T52.face)
    dimOk.2 rfl
    (Graph.instantiate_support Graph.T52.template Graph.T52.constants 82531 Graph.T52.parameters)
    rfl Graph.T52.cover_face

theorem compiled : bank = directBank 7093 (leanAtom fam face.1) face.1 := by
  rw [bank,inputsEq,storageEq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem paid : rateSlice cache rate shape 0 53 face.2 = true := faceTicket.down

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem packWeightEq : packWeight = lowFace 2 1 := by
  unfold packWeight
  apply lowInvoice_eq certify.down.1 certify.down.2.1 (by decide) (by decide)
    (setup.rad39 (by decide))
  exact certify.down.2.2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 2 1 / Imin ≤ (1511410893:ℝ) / 10^18 := by
  refine low_inner_coarse (xs:=[face]) (limit:=1511410893) setup (by decide) sched ?_ (by decide +kernel)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  rw [← familyEq, ← packWeightEq]
  exact rateSlice.jetAt (x:=face) paid
    (by change List.take faceUses.length faceUses = faceUses; rw [List.take_length]) le_rfl dimOk.1 (by decide +kernel) compiled (by decide +kernel)

end
end Outer186.R53
