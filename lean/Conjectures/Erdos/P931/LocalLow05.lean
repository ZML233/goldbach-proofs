import Conjectures.Erdos.P931.LocalLow04
import Conjectures.Erdos.P931.LocalMiddle04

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

/- BatchLow00 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchLow00 := (((blockList certLow).drop 0).take 83)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p0 : ((subsetBatchLow00.drop 0).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p1 : ((subsetBatchLow00.drop 5).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p2 : ((subsetBatchLow00.drop 11).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p3 : ((subsetBatchLow00.drop 17).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p4 : ((subsetBatchLow00.drop 23).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p5 : ((subsetBatchLow00.drop 29).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p6 : ((subsetBatchLow00.drop 35).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p7 : ((subsetBatchLow00.drop 41).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p8 : ((subsetBatchLow00.drop 47).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p9 : ((subsetBatchLow00.drop 53).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p10 : ((subsetBatchLow00.drop 59).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p11 : ((subsetBatchLow00.drop 65).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p12 : ((subsetBatchLow00.drop 71).take 6).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00p13 : (subsetBatchLow00.drop 77).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow00 : (((blockList certLow).drop 0).take 83).all (shortBlock gridLow certLow) = true := by
  change (subsetBatchLow00.drop 0).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow00.drop 0), List.all_append, okBatchLow00p0, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 5).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 5), List.all_append, okBatchLow00p1, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 11).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 11), List.all_append, okBatchLow00p2, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 17).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 17), List.all_append, okBatchLow00p3, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 23).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 23), List.all_append, okBatchLow00p4, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 29).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 29), List.all_append, okBatchLow00p5, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 35).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 35), List.all_append, okBatchLow00p6, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 41).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 41), List.all_append, okBatchLow00p7, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 47).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 47), List.all_append, okBatchLow00p8, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 53).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 53), List.all_append, okBatchLow00p9, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 59).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 59), List.all_append, okBatchLow00p10, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 65).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 65), List.all_append, okBatchLow00p11, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 71).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 6 (subsetBatchLow00.drop 71), List.all_append, okBatchLow00p12, Bool.true_and, List.drop_drop]
  change (subsetBatchLow00.drop 77).all (shortBlock gridLow certLow) = true
  exact okBatchLow00p13

end JSP773.TriCert
end
