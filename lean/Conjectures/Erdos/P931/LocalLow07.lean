import Conjectures.Erdos.P931.LocalLow06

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

/- BatchLow03 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchLow03 := (((blockList certLow).drop 228).take 143)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p0 : ((subsetBatchLow03.drop 0).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p1 : ((subsetBatchLow03.drop 10).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p2 : ((subsetBatchLow03.drop 20).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p3 : ((subsetBatchLow03.drop 30).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p4 : ((subsetBatchLow03.drop 40).take 11).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p5 : ((subsetBatchLow03.drop 51).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p6 : ((subsetBatchLow03.drop 61).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p7 : ((subsetBatchLow03.drop 71).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p8 : ((subsetBatchLow03.drop 81).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p9 : ((subsetBatchLow03.drop 91).take 11).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p10 : ((subsetBatchLow03.drop 102).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p11 : ((subsetBatchLow03.drop 112).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p12 : ((subsetBatchLow03.drop 122).take 10).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03p13 : (subsetBatchLow03.drop 132).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow03 : (((blockList certLow).drop 228).take 143).all (shortBlock gridLow certLow) = true := by
  change (subsetBatchLow03.drop 0).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 0), List.all_append, okBatchLow03p0, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 10).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 10), List.all_append, okBatchLow03p1, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 20).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 20), List.all_append, okBatchLow03p2, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 30).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 30), List.all_append, okBatchLow03p3, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 40).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 11 (subsetBatchLow03.drop 40), List.all_append, okBatchLow03p4, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 51).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 51), List.all_append, okBatchLow03p5, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 61).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 61), List.all_append, okBatchLow03p6, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 71).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 71), List.all_append, okBatchLow03p7, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 81).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 81), List.all_append, okBatchLow03p8, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 91).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 11 (subsetBatchLow03.drop 91), List.all_append, okBatchLow03p9, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 102).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 102), List.all_append, okBatchLow03p10, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 112).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 112), List.all_append, okBatchLow03p11, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 122).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 10 (subsetBatchLow03.drop 122), List.all_append, okBatchLow03p12, Bool.true_and, List.drop_drop]
  change (subsetBatchLow03.drop 132).all (shortBlock gridLow certLow) = true
  exact okBatchLow03p13

end JSP773.TriCert
end
