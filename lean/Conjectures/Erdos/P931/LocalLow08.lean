import Conjectures.Erdos.P931.LocalLow07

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

/- BatchLow04 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchLow04 := (((blockList certLow).drop 371).take 67)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p0 : ((subsetBatchLow04.drop 0).take 4).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p1 : ((subsetBatchLow04.drop 4).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p2 : ((subsetBatchLow04.drop 9).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p3 : ((subsetBatchLow04.drop 14).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p4 : ((subsetBatchLow04.drop 19).take 4).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p5 : ((subsetBatchLow04.drop 23).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p6 : ((subsetBatchLow04.drop 28).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p7 : ((subsetBatchLow04.drop 33).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p8 : ((subsetBatchLow04.drop 38).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p9 : ((subsetBatchLow04.drop 43).take 4).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p10 : ((subsetBatchLow04.drop 47).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p11 : ((subsetBatchLow04.drop 52).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p12 : ((subsetBatchLow04.drop 57).take 5).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04p13 : (subsetBatchLow04.drop 62).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow04 : (((blockList certLow).drop 371).take 67).all (shortBlock gridLow certLow) = true := by
  change (subsetBatchLow04.drop 0).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 4 (subsetBatchLow04.drop 0), List.all_append, okBatchLow04p0, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 4).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 4), List.all_append, okBatchLow04p1, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 9).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 9), List.all_append, okBatchLow04p2, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 14).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 14), List.all_append, okBatchLow04p3, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 19).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 4 (subsetBatchLow04.drop 19), List.all_append, okBatchLow04p4, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 23).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 23), List.all_append, okBatchLow04p5, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 28).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 28), List.all_append, okBatchLow04p6, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 33).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 33), List.all_append, okBatchLow04p7, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 38).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 38), List.all_append, okBatchLow04p8, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 43).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 4 (subsetBatchLow04.drop 43), List.all_append, okBatchLow04p9, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 47).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 47), List.all_append, okBatchLow04p10, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 52).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 52), List.all_append, okBatchLow04p11, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 57).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 5 (subsetBatchLow04.drop 57), List.all_append, okBatchLow04p12, Bool.true_and, List.drop_drop]
  change (subsetBatchLow04.drop 62).all (shortBlock gridLow certLow) = true
  exact okBatchLow04p13

end JSP773.TriCert
end
