import Conjectures.Erdos.P931.LocalMiddle01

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

/- JetBatchMiddle02 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchMiddle02 := ((certMiddle.jets.drop 213).take 17)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle02p0 : ((subsetJetBatchMiddle02.drop 0).take 5).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle02p1 : ((subsetJetBatchMiddle02.drop 5).take 6).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle02p2 : (subsetJetBatchMiddle02.drop 11).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle02 : ((certMiddle.jets.drop 213).take 17).all (jetInv certMiddle) = true := by
  change (subsetJetBatchMiddle02.drop 0).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 5 (subsetJetBatchMiddle02.drop 0), List.all_append, okJetBatchMiddle02p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchMiddle02.drop 5).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 6 (subsetJetBatchMiddle02.drop 5), List.all_append, okJetBatchMiddle02p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchMiddle02.drop 11).all (jetInv certMiddle) = true
  exact okJetBatchMiddle02p2

end JSP773.TriCert
end

/- JetAllMiddle -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem invMiddle : ∀ j ∈ certMiddle.jets, jetInv certMiddle j = true := by
  rw [← List.all_eq_true]
  change (certMiddle.jets.drop 0).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 168 (certMiddle.jets.drop 0), List.all_append, okJetBatchMiddle00, Bool.true_and, List.drop_drop]
  change (certMiddle.jets.drop 168).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 45 (certMiddle.jets.drop 168), List.all_append, okJetBatchMiddle01, Bool.true_and, List.drop_drop]
  change (certMiddle.jets.drop 213).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 17 (certMiddle.jets.drop 213), List.all_append, okJetBatchMiddle02, Bool.true_and, List.drop_drop]
  change (certMiddle.jets.drop 230).all (jetInv certMiddle) = true
  decide +kernel
end JSP773.TriCert
end

/- BatchMiddle00 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchMiddle00 := (((blockList certMiddle).drop 0).take 76)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle00p0 : ((subsetBatchMiddle00.drop 0).take 19).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle00p1 : ((subsetBatchMiddle00.drop 19).take 19).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle00p2 : ((subsetBatchMiddle00.drop 38).take 19).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle00p3 : (subsetBatchMiddle00.drop 57).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle00 : (((blockList certMiddle).drop 0).take 76).all (shortBlock gridMiddle certMiddle) = true := by
  change (subsetBatchMiddle00.drop 0).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 19 (subsetBatchMiddle00.drop 0), List.all_append, okBatchMiddle00p0, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle00.drop 19).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 19 (subsetBatchMiddle00.drop 19), List.all_append, okBatchMiddle00p1, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle00.drop 38).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 19 (subsetBatchMiddle00.drop 38), List.all_append, okBatchMiddle00p2, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle00.drop 57).all (shortBlock gridMiddle certMiddle) = true
  exact okBatchMiddle00p3

end JSP773.TriCert
end

/- BatchMiddle01 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchMiddle01 := (((blockList certMiddle).drop 76).take 34)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle01p0 : ((subsetBatchMiddle01.drop 0).take 8).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle01p1 : ((subsetBatchMiddle01.drop 8).take 9).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle01p2 : ((subsetBatchMiddle01.drop 17).take 8).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle01p3 : (subsetBatchMiddle01.drop 25).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle01 : (((blockList certMiddle).drop 76).take 34).all (shortBlock gridMiddle certMiddle) = true := by
  change (subsetBatchMiddle01.drop 0).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 8 (subsetBatchMiddle01.drop 0), List.all_append, okBatchMiddle01p0, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle01.drop 8).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 9 (subsetBatchMiddle01.drop 8), List.all_append, okBatchMiddle01p1, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle01.drop 17).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 8 (subsetBatchMiddle01.drop 17), List.all_append, okBatchMiddle01p2, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle01.drop 25).all (shortBlock gridMiddle certMiddle) = true
  exact okBatchMiddle01p3

end JSP773.TriCert
end
