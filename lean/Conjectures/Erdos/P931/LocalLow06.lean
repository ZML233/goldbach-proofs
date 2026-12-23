import Conjectures.Erdos.P931.LocalLow05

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

/- BatchLow01 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchLow01 := (((blockList certLow).drop 83).take 39)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p0 : ((subsetBatchLow01.drop 0).take 2).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p1 : ((subsetBatchLow01.drop 2).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p2 : ((subsetBatchLow01.drop 5).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p3 : ((subsetBatchLow01.drop 8).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p4 : ((subsetBatchLow01.drop 11).take 2).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p5 : ((subsetBatchLow01.drop 13).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p6 : ((subsetBatchLow01.drop 16).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p7 : ((subsetBatchLow01.drop 19).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p8 : ((subsetBatchLow01.drop 22).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p9 : ((subsetBatchLow01.drop 25).take 2).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p10 : ((subsetBatchLow01.drop 27).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p11 : ((subsetBatchLow01.drop 30).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p12 : ((subsetBatchLow01.drop 33).take 3).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01p13 : (subsetBatchLow01.drop 36).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow01 : (((blockList certLow).drop 83).take 39).all (shortBlock gridLow certLow) = true := by
  change (subsetBatchLow01.drop 0).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 2 (subsetBatchLow01.drop 0), List.all_append, okBatchLow01p0, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 2).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 2), List.all_append, okBatchLow01p1, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 5).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 5), List.all_append, okBatchLow01p2, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 8).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 8), List.all_append, okBatchLow01p3, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 11).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 2 (subsetBatchLow01.drop 11), List.all_append, okBatchLow01p4, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 13).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 13), List.all_append, okBatchLow01p5, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 16).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 16), List.all_append, okBatchLow01p6, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 19).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 19), List.all_append, okBatchLow01p7, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 22).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 22), List.all_append, okBatchLow01p8, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 25).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 2 (subsetBatchLow01.drop 25), List.all_append, okBatchLow01p9, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 27).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 27), List.all_append, okBatchLow01p10, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 30).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 30), List.all_append, okBatchLow01p11, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 33).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 3 (subsetBatchLow01.drop 33), List.all_append, okBatchLow01p12, Bool.true_and, List.drop_drop]
  change (subsetBatchLow01.drop 36).all (shortBlock gridLow certLow) = true
  exact okBatchLow01p13

end JSP773.TriCert
end

/- BatchLow02 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchLow02 := (((blockList certLow).drop 122).take 106)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p0 : ((subsetBatchLow02.drop 0).take 7).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p1 : ((subsetBatchLow02.drop 7).take 8).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p2 : ((subsetBatchLow02.drop 15).take 7).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p3 : ((subsetBatchLow02.drop 22).take 8).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p4 : ((subsetBatchLow02.drop 30).take 7).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p5 : ((subsetBatchLow02.drop 37).take 8).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p6 : ((subsetBatchLow02.drop 45).take 8).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p7 : ((subsetBatchLow02.drop 53).take 7).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p8 : ((subsetBatchLow02.drop 60).take 8).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p9 : ((subsetBatchLow02.drop 68).take 7).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p10 : ((subsetBatchLow02.drop 75).take 8).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p11 : ((subsetBatchLow02.drop 83).take 7).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p12 : ((subsetBatchLow02.drop 90).take 8).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02p13 : (subsetBatchLow02.drop 98).all (shortBlock gridLow certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchLow02 : (((blockList certLow).drop 122).take 106).all (shortBlock gridLow certLow) = true := by
  change (subsetBatchLow02.drop 0).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 7 (subsetBatchLow02.drop 0), List.all_append, okBatchLow02p0, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 7).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 8 (subsetBatchLow02.drop 7), List.all_append, okBatchLow02p1, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 15).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 7 (subsetBatchLow02.drop 15), List.all_append, okBatchLow02p2, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 22).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 8 (subsetBatchLow02.drop 22), List.all_append, okBatchLow02p3, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 30).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 7 (subsetBatchLow02.drop 30), List.all_append, okBatchLow02p4, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 37).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 8 (subsetBatchLow02.drop 37), List.all_append, okBatchLow02p5, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 45).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 8 (subsetBatchLow02.drop 45), List.all_append, okBatchLow02p6, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 53).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 7 (subsetBatchLow02.drop 53), List.all_append, okBatchLow02p7, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 60).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 8 (subsetBatchLow02.drop 60), List.all_append, okBatchLow02p8, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 68).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 7 (subsetBatchLow02.drop 68), List.all_append, okBatchLow02p9, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 75).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 8 (subsetBatchLow02.drop 75), List.all_append, okBatchLow02p10, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 83).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 7 (subsetBatchLow02.drop 83), List.all_append, okBatchLow02p11, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 90).all (shortBlock gridLow certLow) = true
  rw [← List.take_append_drop 8 (subsetBatchLow02.drop 90), List.all_append, okBatchLow02p12, Bool.true_and, List.drop_drop]
  change (subsetBatchLow02.drop 98).all (shortBlock gridLow certLow) = true
  exact okBatchLow02p13

end JSP773.TriCert
end
