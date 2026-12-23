import Conjectures.Erdos.P931.LocalLow01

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

/- DescBatchLow03 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow03 := ((certLow.jets.drop 260).take 24)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow03p0 : ((subsetDescBatchLow03.drop 0).take 8).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow03p1 : ((subsetDescBatchLow03.drop 8).take 8).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow03p2 : (subsetDescBatchLow03.drop 16).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow03 : ((certLow.jets.drop 260).take 24).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow03.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 8 (subsetDescBatchLow03.drop 0), List.all_append, okDescBatchLow03p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow03.drop 8).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 8 (subsetDescBatchLow03.drop 8), List.all_append, okDescBatchLow03p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow03.drop 16).all (descJetOK certLow.w) = true
  exact okDescBatchLow03p2

end JSP773.TriCert
end

/- DescBatchLow04 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow04 := ((certLow.jets.drop 284).take 21)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow04p0 : ((subsetDescBatchLow04.drop 0).take 7).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow04p1 : ((subsetDescBatchLow04.drop 7).take 7).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow04p2 : (subsetDescBatchLow04.drop 14).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow04 : ((certLow.jets.drop 284).take 21).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow04.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 7 (subsetDescBatchLow04.drop 0), List.all_append, okDescBatchLow04p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow04.drop 7).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 7 (subsetDescBatchLow04.drop 7), List.all_append, okDescBatchLow04p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow04.drop 14).all (descJetOK certLow.w) = true
  exact okDescBatchLow04p2

end JSP773.TriCert
end

/- DescBatchLow05 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow05 := ((certLow.jets.drop 305).take 16)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow05p0 : ((subsetDescBatchLow05.drop 0).take 5).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow05p1 : ((subsetDescBatchLow05.drop 5).take 5).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow05p2 : (subsetDescBatchLow05.drop 10).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow05 : ((certLow.jets.drop 305).take 16).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow05.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 5 (subsetDescBatchLow05.drop 0), List.all_append, okDescBatchLow05p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow05.drop 5).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 5 (subsetDescBatchLow05.drop 5), List.all_append, okDescBatchLow05p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow05.drop 10).all (descJetOK certLow.w) = true
  exact okDescBatchLow05p2

end JSP773.TriCert
end

/- DescBatchLow06 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow06 := ((certLow.jets.drop 321).take 14)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow06p0 : ((subsetDescBatchLow06.drop 0).take 4).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow06p1 : ((subsetDescBatchLow06.drop 4).take 5).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow06p2 : (subsetDescBatchLow06.drop 9).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow06 : ((certLow.jets.drop 321).take 14).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow06.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 4 (subsetDescBatchLow06.drop 0), List.all_append, okDescBatchLow06p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow06.drop 4).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 5 (subsetDescBatchLow06.drop 4), List.all_append, okDescBatchLow06p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow06.drop 9).all (descJetOK certLow.w) = true
  exact okDescBatchLow06p2

end JSP773.TriCert
end
