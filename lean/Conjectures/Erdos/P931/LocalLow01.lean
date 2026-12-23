import Conjectures.Erdos.P931.Low08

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

/- CheckSlopeLow -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testSlopeLow : slackOK certLow 1 1 5 4 (-1) 1 = true := by decide +kernel

end JSP773.TriCert
end

/- CheckLeadingLow -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testLeadingLow : norootOK certLow 1 1 5 4 (-1) 1 = true := by decide +kernel

end JSP773.TriCert
end

/- CheckShapeLow -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testShapeLow : certWF3 certLow = true := by decide +kernel

end JSP773.TriCert
end

/- DescBatchLow00 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow00 := ((certLow.jets.drop 0).take 165)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow00p0 : ((subsetDescBatchLow00.drop 0).take 55).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow00p1 : ((subsetDescBatchLow00.drop 55).take 55).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow00p2 : (subsetDescBatchLow00.drop 110).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow00 : ((certLow.jets.drop 0).take 165).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow00.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 55 (subsetDescBatchLow00.drop 0), List.all_append, okDescBatchLow00p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow00.drop 55).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 55 (subsetDescBatchLow00.drop 55), List.all_append, okDescBatchLow00p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow00.drop 110).all (descJetOK certLow.w) = true
  exact okDescBatchLow00p2

end JSP773.TriCert
end

/- DescBatchLow01 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow01 := ((certLow.jets.drop 165).take 55)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow01p0 : ((subsetDescBatchLow01.drop 0).take 18).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow01p1 : ((subsetDescBatchLow01.drop 18).take 18).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow01p2 : (subsetDescBatchLow01.drop 36).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow01 : ((certLow.jets.drop 165).take 55).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow01.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 18 (subsetDescBatchLow01.drop 0), List.all_append, okDescBatchLow01p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow01.drop 18).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 18 (subsetDescBatchLow01.drop 18), List.all_append, okDescBatchLow01p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow01.drop 36).all (descJetOK certLow.w) = true
  exact okDescBatchLow01p2

end JSP773.TriCert
end

/- DescBatchLow02 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow02 := ((certLow.jets.drop 220).take 40)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow02p0 : ((subsetDescBatchLow02.drop 0).take 13).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow02p1 : ((subsetDescBatchLow02.drop 13).take 13).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow02p2 : (subsetDescBatchLow02.drop 26).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow02 : ((certLow.jets.drop 220).take 40).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow02.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 13 (subsetDescBatchLow02.drop 0), List.all_append, okDescBatchLow02p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow02.drop 13).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 13 (subsetDescBatchLow02.drop 13), List.all_append, okDescBatchLow02p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow02.drop 26).all (descJetOK certLow.w) = true
  exact okDescBatchLow02p2

end JSP773.TriCert
end
