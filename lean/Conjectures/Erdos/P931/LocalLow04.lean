import Conjectures.Erdos.P931.LocalLow03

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

/- JetBatchLow04 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchLow04 := ((certLow.jets.drop 302).take 19)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow04p0 : ((subsetJetBatchLow04.drop 0).take 6).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow04p1 : ((subsetJetBatchLow04.drop 6).take 6).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow04p2 : (subsetJetBatchLow04.drop 12).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow04 : ((certLow.jets.drop 302).take 19).all (jetInv certLow) = true := by
  change (subsetJetBatchLow04.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 6 (subsetJetBatchLow04.drop 0), List.all_append, okJetBatchLow04p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow04.drop 6).all (jetInv certLow) = true
  rw [← List.take_append_drop 6 (subsetJetBatchLow04.drop 6), List.all_append, okJetBatchLow04p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow04.drop 12).all (jetInv certLow) = true
  exact okJetBatchLow04p2

end JSP773.TriCert
end

/- JetBatchLow05 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchLow05 := ((certLow.jets.drop 321).take 16)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow05p0 : ((subsetJetBatchLow05.drop 0).take 5).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow05p1 : ((subsetJetBatchLow05.drop 5).take 5).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow05p2 : (subsetJetBatchLow05.drop 10).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow05 : ((certLow.jets.drop 321).take 16).all (jetInv certLow) = true := by
  change (subsetJetBatchLow05.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 5 (subsetJetBatchLow05.drop 0), List.all_append, okJetBatchLow05p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow05.drop 5).all (jetInv certLow) = true
  rw [← List.take_append_drop 5 (subsetJetBatchLow05.drop 5), List.all_append, okJetBatchLow05p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow05.drop 10).all (jetInv certLow) = true
  exact okJetBatchLow05p2

end JSP773.TriCert
end

/- JetBatchLow06 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchLow06 := ((certLow.jets.drop 337).take 13)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow06p0 : ((subsetJetBatchLow06.drop 0).take 4).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow06p1 : ((subsetJetBatchLow06.drop 4).take 4).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow06p2 : (subsetJetBatchLow06.drop 8).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow06 : ((certLow.jets.drop 337).take 13).all (jetInv certLow) = true := by
  change (subsetJetBatchLow06.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 4 (subsetJetBatchLow06.drop 0), List.all_append, okJetBatchLow06p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow06.drop 4).all (jetInv certLow) = true
  rw [← List.take_append_drop 4 (subsetJetBatchLow06.drop 4), List.all_append, okJetBatchLow06p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow06.drop 8).all (jetInv certLow) = true
  exact okJetBatchLow06p2

end JSP773.TriCert
end

/- JetBatchLow07 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchLow07 := ((certLow.jets.drop 350).take 5)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow07p0 : ((subsetJetBatchLow07.drop 0).take 1).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow07p1 : ((subsetJetBatchLow07.drop 1).take 2).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow07p2 : (subsetJetBatchLow07.drop 3).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow07 : ((certLow.jets.drop 350).take 5).all (jetInv certLow) = true := by
  change (subsetJetBatchLow07.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 1 (subsetJetBatchLow07.drop 0), List.all_append, okJetBatchLow07p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow07.drop 1).all (jetInv certLow) = true
  rw [← List.take_append_drop 2 (subsetJetBatchLow07.drop 1), List.all_append, okJetBatchLow07p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow07.drop 3).all (jetInv certLow) = true
  exact okJetBatchLow07p2

end JSP773.TriCert
end

/- JetAllLow -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem invLow : ∀ j ∈ certLow.jets, jetInv certLow j = true := by
  rw [← List.all_eq_true]
  change (certLow.jets.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 176 (certLow.jets.drop 0), List.all_append, okJetBatchLow00, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 176).all (jetInv certLow) = true
  rw [← List.take_append_drop 60 (certLow.jets.drop 176), List.all_append, okJetBatchLow01, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 236).all (jetInv certLow) = true
  rw [← List.take_append_drop 39 (certLow.jets.drop 236), List.all_append, okJetBatchLow02, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 275).all (jetInv certLow) = true
  rw [← List.take_append_drop 27 (certLow.jets.drop 275), List.all_append, okJetBatchLow03, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 302).all (jetInv certLow) = true
  rw [← List.take_append_drop 19 (certLow.jets.drop 302), List.all_append, okJetBatchLow04, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 321).all (jetInv certLow) = true
  rw [← List.take_append_drop 16 (certLow.jets.drop 321), List.all_append, okJetBatchLow05, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 337).all (jetInv certLow) = true
  rw [← List.take_append_drop 13 (certLow.jets.drop 337), List.all_append, okJetBatchLow06, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 350).all (jetInv certLow) = true
  rw [← List.take_append_drop 5 (certLow.jets.drop 350), List.all_append, okJetBatchLow07, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 355).all (jetInv certLow) = true
  decide +kernel
end JSP773.TriCert
end
