import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R10Data
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Coefficients
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SquareBits
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Weights
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Foundations
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT16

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
Certificate layout and fast profile adapted from jinyouzhi,
67b164ca6823006b855d81be24f36d746509e7ca.
-/

namespace Outer186.R16
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols Coarse
noncomputable section

def atomData : List RankAtom :=
  [⟨0,0,0,95639⟩, ⟨1,0,24576,71063⟩, ⟨2,0,49152,46487⟩, ⟨3,0,73728,21911⟩, ⟨0,2,0,95639⟩, ⟨1,2,24576,71063⟩, ⟨2,2,49152,46487⟩, ⟨3,2,73728,21911⟩, ⟨0,4,0,95639⟩, ⟨1,4,24576,71063⟩, ⟨2,4,49152,46487⟩, ⟨3,4,73728,21911⟩, ⟨0,6,0,95639⟩, ⟨1,6,24576,71063⟩, ⟨2,6,49152,46487⟩, ⟨3,6,73728,21911⟩, ⟨0,8,0,95639⟩, ⟨1,8,24576,71063⟩, ⟨2,8,49152,46487⟩, ⟨3,8,73728,21911⟩, ⟨0,10,0,95639⟩, ⟨1,10,24576,71063⟩, ⟨2,10,49152,46487⟩, ⟨3,10,73728,21911⟩, ⟨0,12,0,95639⟩, ⟨1,12,24576,71063⟩, ⟨2,12,49152,46487⟩, ⟨3,12,73728,21911⟩, ⟨0,11,0,95639⟩, ⟨1,11,24576,71063⟩, ⟨2,11,49152,46487⟩, ⟨3,11,73728,21911⟩, ⟨0,9,0,95639⟩, ⟨1,9,24576,71063⟩, ⟨2,9,49152,46487⟩, ⟨3,9,73728,21911⟩, ⟨0,3,0,95639⟩, ⟨1,3,24576,71063⟩, ⟨2,3,49152,46487⟩, ⟨3,3,73728,21911⟩, ⟨0,7,0,95639⟩, ⟨1,7,24576,71063⟩, ⟨2,7,49152,46487⟩, ⟨3,7,73728,21911⟩, ⟨0,5,0,95639⟩, ⟨1,5,24576,71063⟩, ⟨2,5,49152,46487⟩, ⟨3,5,73728,21911⟩]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg0 : {v : ℕ // v = Swift.between 0 95639 (fam.raw 0)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_0 : {v : ℕ // v = Selected.scan (Selected.lay 0 95639 arg0.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_23 : {v : ℕ // v = Selected.scan (Selected.lay 0 95639 arg0.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_46 : {v : ℕ // v = Selected.scan (Selected.lay 0 95639 arg0.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_69 : {v : ℕ // v = Selected.scan (Selected.lay 0 95639 arg0.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_92 : {v : ℕ // v = Selected.scan (Selected.lay 0 95639 arg0.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term0_115 : {v : ℕ // v = Selected.scan (Selected.lay 0 95639 arg0.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p0 : {v : Row // v = Selected.tailRow 0 95639 72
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
def profile0 : {v : Row // v = jetProfile fam 0 0 95639} :=
  ⟨p0.val, by
    rw [p0.property,term0_0.property,term0_23.property,term0_46.property,term0_69.property,term0_92.property,term0_115.property,Selected.together,arg0.property,← jetSquare_eq _ _ (by decide : 0+95639≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg1 : {v : ℕ // v = Swift.between 24576 71063 (fam.raw 1)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_0 : {v : ℕ // v = Selected.scan (Selected.lay 24576 71063 arg1.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_23 : {v : ℕ // v = Selected.scan (Selected.lay 24576 71063 arg1.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_46 : {v : ℕ // v = Selected.scan (Selected.lay 24576 71063 arg1.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_69 : {v : ℕ // v = Selected.scan (Selected.lay 24576 71063 arg1.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_92 : {v : ℕ // v = Selected.scan (Selected.lay 24576 71063 arg1.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term1_115 : {v : ℕ // v = Selected.scan (Selected.lay 24576 71063 arg1.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p1 : {v : Row // v = Selected.tailRow 24576 71063 72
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
def profile1 : {v : Row // v = jetProfile fam 1 24576 71063} :=
  ⟨p1.val, by
    rw [p1.property,term1_0.property,term1_23.property,term1_46.property,term1_69.property,term1_92.property,term1_115.property,Selected.together,arg1.property,← jetSquare_eq _ _ (by decide : 24576+71063≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg2 : {v : ℕ // v = Swift.between 49152 46487 (fam.raw 2)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_0 : {v : ℕ // v = Selected.scan (Selected.lay 49152 46487 arg2.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_23 : {v : ℕ // v = Selected.scan (Selected.lay 49152 46487 arg2.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_46 : {v : ℕ // v = Selected.scan (Selected.lay 49152 46487 arg2.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_69 : {v : ℕ // v = Selected.scan (Selected.lay 49152 46487 arg2.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_92 : {v : ℕ // v = Selected.scan (Selected.lay 49152 46487 arg2.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term2_115 : {v : ℕ // v = Selected.scan (Selected.lay 49152 46487 arg2.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p2 : {v : Row // v = Selected.tailRow 49152 46487 72
    (term2_0.val +
      (term2_23.val <<< 23) +
      (term2_46.val <<< 46) +
      (term2_69.val <<< 69) +
      (term2_92.val <<< 92) +
      (term2_115.val <<< 115))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def profile2 : {v : Row // v = jetProfile fam 2 49152 46487} :=
  ⟨p2.val, by
    rw [p2.property,term2_0.property,term2_23.property,term2_46.property,term2_69.property,term2_92.property,term2_115.property,Selected.together,arg2.property,← jetSquare_eq _ _ (by decide : 49152+46487≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def arg3 : {v : ℕ // v = Swift.between 73728 21911 (fam.raw 3)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_0 : {v : ℕ // v = Selected.scan (Selected.lay 73728 21911 arg3.val) Selected.pack0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_23 : {v : ℕ // v = Selected.scan (Selected.lay 73728 21911 arg3.val) Selected.pack23.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_46 : {v : ℕ // v = Selected.scan (Selected.lay 73728 21911 arg3.val) Selected.pack46.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_69 : {v : ℕ // v = Selected.scan (Selected.lay 73728 21911 arg3.val) Selected.pack69.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_92 : {v : ℕ // v = Selected.scan (Selected.lay 73728 21911 arg3.val) Selected.pack92.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def term3_115 : {v : ℕ // v = Selected.scan (Selected.lay 73728 21911 arg3.val) Selected.pack115.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def p3 : {v : Row // v = Selected.tailRow 73728 21911 72
    (term3_0.val +
      (term3_23.val <<< 23) +
      (term3_46.val <<< 46) +
      (term3_69.val <<< 69) +
      (term3_92.val <<< 92) +
      (term3_115.val <<< 115))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def profile3 : {v : Row // v = jetProfile fam 3 73728 21911} :=
  ⟨p3.val, by
    rw [p3.property,term3_0.property,term3_23.property,term3_46.property,term3_69.property,term3_92.property,term3_115.property,Selected.together,arg3.property,← jetSquare_eq _ _ (by decide : 73728+21911≤N)]
    exact Selected.scan_eq (by decide) (by decide) (by decide) (by decide +kernel) 72⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_0 : {v : List Row // v = Swift.upList 0 95639 1 profile0.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_1 : {v : List Row // v = Swift.upList 0 95639 1 (power0_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_2 : {v : List Row // v = Swift.upList 0 95639 1 (power0_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_3 : {v : List Row // v = Swift.upList 0 95639 1 (power0_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_4 : {v : List Row // v = Swift.upList 0 95639 1 (power0_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_5 : {v : List Row // v = Swift.upList 0 95639 1 (power0_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_6 : {v : List Row // v = Swift.upList 0 95639 1 (power0_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_7 : {v : List Row // v = Swift.upList 0 95639 1 (power0_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_8 : {v : List Row // v = Swift.upList 0 95639 1 (power0_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_9 : {v : List Row // v = Swift.upList 0 95639 1 (power0_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_10 : {v : List Row // v = Swift.upList 0 95639 1 (power0_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power0_11 : {v : List Row // v = Swift.upList 0 95639 1 (power0_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows0 : {v : List Row // v = Swift.shortPowers 0 95639 12 profile0.val} :=
  ⟨(grow power0_0.val (grow power0_1.val (grow power0_2.val (grow power0_3.val (grow power0_4.val (grow power0_5.val (grow power0_6.val (grow power0_7.val (grow power0_8.val (grow power0_9.val (grow power0_10.val power0_11.val))))))))))).map (shifted lanes 0), by
    rw [power0_11.property,power0_10.property,power0_9.property,power0_8.property,power0_7.property,power0_6.property,power0_5.property,power0_4.property,power0_3.property,power0_2.property,power0_1.property,power0_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_0 : {v : List Row // v = Swift.upList 24576 71063 1 profile1.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_1 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_2 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_3 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_4 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_5 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_6 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_7 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_8 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_9 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_10 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power1_11 : {v : List Row // v = Swift.upList 24576 71063 1 (power1_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows1 : {v : List Row // v = Swift.shortPowers 24576 95639 12 profile1.val} :=
  ⟨(grow power1_0.val (grow power1_1.val (grow power1_2.val (grow power1_3.val (grow power1_4.val (grow power1_5.val (grow power1_6.val (grow power1_7.val (grow power1_8.val (grow power1_9.val (grow power1_10.val power1_11.val))))))))))).map (shifted lanes 24576), by
    rw [power1_11.property,power1_10.property,power1_9.property,power1_8.property,power1_7.property,power1_6.property,power1_5.property,power1_4.property,power1_3.property,power1_2.property,power1_1.property,power1_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_0 : {v : List Row // v = Swift.upList 49152 46487 1 profile2.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_1 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_2 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_3 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_4 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_5 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_6 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_7 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_8 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_9 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_10 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power2_11 : {v : List Row // v = Swift.upList 49152 46487 1 (power2_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows2 : {v : List Row // v = Swift.shortPowers 49152 95639 12 profile2.val} :=
  ⟨(grow power2_0.val (grow power2_1.val (grow power2_2.val (grow power2_3.val (grow power2_4.val (grow power2_5.val (grow power2_6.val (grow power2_7.val (grow power2_8.val (grow power2_9.val (grow power2_10.val power2_11.val))))))))))).map (shifted lanes 49152), by
    rw [power2_11.property,power2_10.property,power2_9.property,power2_8.property,power2_7.property,power2_6.property,power2_5.property,power2_4.property,power2_3.property,power2_2.property,power2_1.property,power2_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_0 : {v : List Row // v = Swift.upList 73728 21911 1 profile3.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_1 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_0.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_2 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_1.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_3 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_2.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_4 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_3.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_5 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_4.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_6 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_5.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_7 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_6.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_8 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_7.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_9 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_8.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_10 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_9.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def power3_11 : {v : List Row // v = Swift.upList 73728 21911 1 (power3_10.val.getLastD zero)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← Steps.climb_eq]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def rows3 : {v : List Row // v = Swift.shortPowers 73728 95639 12 profile3.val} :=
  ⟨(grow power3_0.val (grow power3_1.val (grow power3_2.val (grow power3_3.val (grow power3_4.val (grow power3_5.val (grow power3_6.val (grow power3_7.val (grow power3_8.val (grow power3_9.val (grow power3_10.val power3_11.val))))))))))).map (shifted lanes 73728), by
    rw [power3_11.property,power3_10.property,power3_9.property,power3_8.property,power3_7.property,power3_6.property,power3_5.property,power3_4.property,power3_3.property,power3_2.property,power3_1.property,power3_0.property,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add,upList_add]
    rfl⟩

def storage := loadAtoms atomData rows0.val rows1.val rows2.val rows3.val
def source := start 7618 atomData storage

def ids0 : List ℕ := [0]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab0 : {v : List Cell // v = ids0.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids1 : List ℕ := [4]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab1 : {v : List Cell // v = ids1.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids2 : List ℕ := [36]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab2 : {v : List Cell // v = ids2.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids3 : List ℕ := [8]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab3 : {v : List Cell // v = ids3.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids4 : List ℕ := [44]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab4 : {v : List Cell // v = ids4.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids5 : List ℕ := [12]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab5 : {v : List Cell // v = ids5.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids6 : List ℕ := [40]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab6 : {v : List Cell // v = ids6.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids7 : List ℕ := [16]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab7 : {v : List Cell // v = ids7.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids8 : List ℕ := [32]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab8 : {v : List Cell // v = ids8.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids9 : List ℕ := [20]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab9 : {v : List Cell // v = ids9.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids10 : List ℕ := [28]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab10 : {v : List Cell // v = ids10.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids11 : List ℕ := [24]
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

def ids13 : List ℕ := [5]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab13 : {v : List Cell // v = ids13.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids14 : List ℕ := [37]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab14 : {v : List Cell // v = ids14.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids15 : List ℕ := [9]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab15 : {v : List Cell // v = ids15.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids16 : List ℕ := [45]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab16 : {v : List Cell // v = ids16.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids17 : List ℕ := [13]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab17 : {v : List Cell // v = ids17.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids18 : List ℕ := [41]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab18 : {v : List Cell // v = ids18.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids19 : List ℕ := [17]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab19 : {v : List Cell // v = ids19.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids20 : List ℕ := [33]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab20 : {v : List Cell // v = ids20.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids21 : List ℕ := [21]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab21 : {v : List Cell // v = ids21.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids22 : List ℕ := [29]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab22 : {v : List Cell // v = ids22.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids23 : List ℕ := [25]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab23 : {v : List Cell // v = ids23.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids24 : List ℕ := [2]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab24 : {v : List Cell // v = ids24.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids25 : List ℕ := [6]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab25 : {v : List Cell // v = ids25.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids26 : List ℕ := [38]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab26 : {v : List Cell // v = ids26.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids27 : List ℕ := [10]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab27 : {v : List Cell // v = ids27.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids28 : List ℕ := [46]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab28 : {v : List Cell // v = ids28.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids29 : List ℕ := [14]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab29 : {v : List Cell // v = ids29.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids30 : List ℕ := [42]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab30 : {v : List Cell // v = ids30.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids31 : List ℕ := [18]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab31 : {v : List Cell // v = ids31.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids32 : List ℕ := [34]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab32 : {v : List Cell // v = ids32.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids33 : List ℕ := [22]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab33 : {v : List Cell // v = ids33.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids34 : List ℕ := [30]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab34 : {v : List Cell // v = ids34.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids35 : List ℕ := [26]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab35 : {v : List Cell // v = ids35.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids36 : List ℕ := [3]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab36 : {v : List Cell // v = ids36.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids37 : List ℕ := [7]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab37 : {v : List Cell // v = ids37.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids38 : List ℕ := [39]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab38 : {v : List Cell // v = ids38.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids39 : List ℕ := [11]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab39 : {v : List Cell // v = ids39.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids40 : List ℕ := [47]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab40 : {v : List Cell // v = ids40.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids41 : List ℕ := [15]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab41 : {v : List Cell // v = ids41.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids42 : List ℕ := [43]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab42 : {v : List Cell // v = ids42.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids43 : List ℕ := [19]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab43 : {v : List Cell // v = ids43.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids44 : List ℕ := [35]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab44 : {v : List Cell // v = ids44.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids45 : List ℕ := [23]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab45 : {v : List Cell // v = ids45.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids46 : List ℕ := [31]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab46 : {v : List Cell // v = ids46.map source} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def ids47 : List ℕ := [27]
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def slab47 : {v : List Cell // v = ids47.map source} := by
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
  ⟨ids23,slab23⟩,
  ⟨ids24,slab24⟩,
  ⟨ids25,slab25⟩,
  ⟨ids26,slab26⟩,
  ⟨ids27,slab27⟩,
  ⟨ids28,slab28⟩,
  ⟨ids29,slab29⟩,
  ⟨ids30,slab30⟩,
  ⟨ids31,slab31⟩,
  ⟨ids32,slab32⟩,
  ⟨ids33,slab33⟩,
  ⟨ids34,slab34⟩,
  ⟨ids35,slab35⟩,
  ⟨ids36,slab36⟩,
  ⟨ids37,slab37⟩,
  ⟨ids38,slab38⟩,
  ⟨ids39,slab39⟩,
  ⟨ids40,slab40⟩,
  ⟨ids41,slab41⟩,
  ⟨ids42,slab42⟩,
  ⟨ids43,slab43⟩,
  ⟨ids44,slab44⟩,
  ⟨ids45,slab45⟩,
  ⟨ids46,slab46⟩,
  ⟨ids47,slab47⟩]

open Graph.T16 (faceUses rootUses)

def codeWord : ℕ := 0x55970000b5970001159700017597
def tape := Graph.instantiate Graph.T16.template Graph.T16.constants codeWord
def face : Piece := (⟨atomData,tape,faceUses⟩,8771271040634941246986599291677844761179246445145469885747450213056238100295294358229693625117715313550406067908439)
def root : Piece := (⟨atomData,tape,rootUses⟩,224739247201690345907833338926693950546882190622211594351429017694860117790475982286477)

def outs := faceUses ++ rootUses

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dims : {v : ℕ // v = Graph.stamp {face.1 with outs := outs} 95639} :=
  ⟨stamp16 25071190016 18628763648 12186337280 5743910912 5743837184 5743861760 5743886336, by decide +kernel⟩

def shape := dims.val-1

def loc0 := Cursor.beginAt 7618 inputs tape

def mask0 : ℕ := 0xd108000510c845
def view0 := Cursor.run 7618 inputs loc0.val (Cursor.chunkAt tape 0)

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

def mask1 : ℕ := 0x510c840800800a2101400c84081a2193
def view1 := Cursor.run 7618 inputs loc1.val (Cursor.chunkAt tape 1)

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

def mask2 : ℕ := 0x8190810010032102068840c840819081
def view2 := Cursor.run 7618 inputs loc2.val (Cursor.chunkAt tape 2)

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

def mask3 : ℕ := 0x100321020642040c8408190810321
def view3 := Cursor.run 7618 inputs loc3.val (Cursor.chunkAt tape 3)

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

def mask4 : ℕ := 0x2068840002886420642040000400c87
def view4 := Cursor.run 7618 inputs loc4.val (Cursor.chunkAt tape 4)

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

def mask5 : ℕ := 0x819081034420642040c840819081033
def view5 := Cursor.run 7618 inputs loc5.val (Cursor.chunkAt tape 5)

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

def mask6 : ℕ := 0x1020642040c840819081000000100213
def view6 := Cursor.run 7618 inputs loc6.val (Cursor.chunkAt tape 6)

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
def view7 := Cursor.run 7618 inputs loc7.val (Cursor.chunkAt tape 7)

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
def view8 := Cursor.run 7618 inputs loc8.val (Cursor.chunkAt tape 8)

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
def view9 := Cursor.run 7618 inputs loc9.val (Cursor.chunkAt tape 9)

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
def view10 := Cursor.run 7618 inputs loc10.val (Cursor.chunkAt tape 10)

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
def view11 := Cursor.run 7618 inputs loc11.val (Cursor.chunkAt tape 11)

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


end
end Outer186.R16
