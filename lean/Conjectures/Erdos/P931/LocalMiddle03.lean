import Conjectures.Erdos.P931.LocalMiddle02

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

/- BatchMiddle02 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchMiddle02 := (((blockList certMiddle).drop 110).take 93)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle02p0 : ((subsetBatchMiddle02.drop 0).take 23).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle02p1 : ((subsetBatchMiddle02.drop 23).take 23).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle02p2 : ((subsetBatchMiddle02.drop 46).take 23).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle02p3 : (subsetBatchMiddle02.drop 69).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle02 : (((blockList certMiddle).drop 110).take 93).all (shortBlock gridMiddle certMiddle) = true := by
  change (subsetBatchMiddle02.drop 0).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 23 (subsetBatchMiddle02.drop 0), List.all_append, okBatchMiddle02p0, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle02.drop 23).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 23 (subsetBatchMiddle02.drop 23), List.all_append, okBatchMiddle02p1, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle02.drop 46).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 23 (subsetBatchMiddle02.drop 46), List.all_append, okBatchMiddle02p2, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle02.drop 69).all (shortBlock gridMiddle certMiddle) = true
  exact okBatchMiddle02p3

end JSP773.TriCert
end

/- BatchMiddle03 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchMiddle03 := (((blockList certMiddle).drop 203).take 132)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle03p0 : ((subsetBatchMiddle03.drop 0).take 33).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle03p1 : ((subsetBatchMiddle03.drop 33).take 33).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle03p2 : ((subsetBatchMiddle03.drop 66).take 33).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle03p3 : (subsetBatchMiddle03.drop 99).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle03 : (((blockList certMiddle).drop 203).take 132).all (shortBlock gridMiddle certMiddle) = true := by
  change (subsetBatchMiddle03.drop 0).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 33 (subsetBatchMiddle03.drop 0), List.all_append, okBatchMiddle03p0, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle03.drop 33).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 33 (subsetBatchMiddle03.drop 33), List.all_append, okBatchMiddle03p1, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle03.drop 66).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 33 (subsetBatchMiddle03.drop 66), List.all_append, okBatchMiddle03p2, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle03.drop 99).all (shortBlock gridMiddle certMiddle) = true
  exact okBatchMiddle03p3

end JSP773.TriCert
end
