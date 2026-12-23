import Conjectures.Erdos.P931.LocalLow08

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- BatchLow05 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchLow05 := (((blockList certLow).drop 438).take 174)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p0 : ((subsetBatchLow05.drop 0).take 12).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p1 : ((subsetBatchLow05.drop 12).take 12).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p2 : ((subsetBatchLow05.drop 24).take 13).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p3 : ((subsetBatchLow05.drop 37).take 12).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p4 : ((subsetBatchLow05.drop 49).take 13).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p5 : ((subsetBatchLow05.drop 62).take 12).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p6 : ((subsetBatchLow05.drop 74).take 13).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p7 : ((subsetBatchLow05.drop 87).take 12).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p8 : ((subsetBatchLow05.drop 99).take 12).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p9 : ((subsetBatchLow05.drop 111).take 13).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p10 : ((subsetBatchLow05.drop 124).take 12).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p11 : ((subsetBatchLow05.drop 136).take 13).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p12 : ((subsetBatchLow05.drop 149).take 12).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05p13 : (subsetBatchLow05.drop 161).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow05 : (((blockList certLow).drop 438).take 174).all (shortBlock gridLow certLow) = true := by
  change (subsetBatchLow05.drop 0).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 12 (subsetBatchLow05.drop 0), List.all_append, okBatchLow05p0, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 12).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 12 (subsetBatchLow05.drop 12), List.all_append, okBatchLow05p1, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 24).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 13 (subsetBatchLow05.drop 24), List.all_append, okBatchLow05p2, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 37).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 12 (subsetBatchLow05.drop 37), List.all_append, okBatchLow05p3, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 49).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 13 (subsetBatchLow05.drop 49), List.all_append, okBatchLow05p4, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 62).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 12 (subsetBatchLow05.drop 62), List.all_append, okBatchLow05p5, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 74).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 13 (subsetBatchLow05.drop 74), List.all_append, okBatchLow05p6, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 87).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 12 (subsetBatchLow05.drop 87), List.all_append, okBatchLow05p7, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 99).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 12 (subsetBatchLow05.drop 99), List.all_append, okBatchLow05p8, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 111).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 13 (subsetBatchLow05.drop 111), List.all_append, okBatchLow05p9, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 124).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 12 (subsetBatchLow05.drop 124), List.all_append, okBatchLow05p10, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 136).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 13 (subsetBatchLow05.drop 136), List.all_append, okBatchLow05p11, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 149).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 12 (subsetBatchLow05.drop 149), List.all_append, okBatchLow05p12, Bool.true_and, List.drop_drop]
  change (subsetBatchLow05.drop 161).all (shortBlock gridLow certLow) = true
  exact okBatchLow05p13

end JSP773.TriCert
end

/- PackAssembleLow -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem fitsLow : fits gridLow certLow = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem okLow : ∀ u ∈ blockList certLow, shortBlock gridLow certLow u = true := by
  rw [← List.all_eq_true]
  change ((blockList certLow).drop 0).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 83 ((blockList certLow).drop 0), List.all_append, okBatchLow00, Bool.true_and, List.drop_drop]
  change ((blockList certLow).drop 83).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 39 ((blockList certLow).drop 83), List.all_append, okBatchLow01, Bool.true_and, List.drop_drop]
  change ((blockList certLow).drop 122).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 106 ((blockList certLow).drop 122), List.all_append, okBatchLow02, Bool.true_and, List.drop_drop]
  change ((blockList certLow).drop 228).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 143 ((blockList certLow).drop 228), List.all_append, okBatchLow03, Bool.true_and, List.drop_drop]
  change ((blockList certLow).drop 371).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 67 ((blockList certLow).drop 371), List.all_append, okBatchLow04, Bool.true_and, List.drop_drop]
  change ((blockList certLow).drop 438).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 174 ((blockList certLow).drop 438), List.all_append, okBatchLow05, Bool.true_and, List.drop_drop]
  change ((blockList certLow).drop 612).all (shortBlock gridLow certLow) = true
  decide +kernel

end JSP773.TriCert
end

/- MarksLow -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.Pack

theorem marksLow : TwoSide certLow := by
  have hj : ∀ j ∈ certLow.jets, jetOK certLow j = true :=
    (certOK_spec testCompatLow).2.2.2.2.2.2.2.1
  have hc := wf_of_certWF testBasicLow
  exact both_sides hc hj invLow
    (checked_blocks hc hj (r:=11) (g:=gridLow) keysLow fitsLow (by decide) okLow)

end JSP773.TriCert
end

/- RangeLow -/
section

end
