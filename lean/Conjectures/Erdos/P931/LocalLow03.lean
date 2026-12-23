import Conjectures.Erdos.P931.Base05
import Conjectures.Erdos.P931.LocalLow02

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

/- DescBatchLow07 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow07 := ((certLow.jets.drop 335).take 11)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow07p0 : ((subsetDescBatchLow07.drop 0).take 3).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow07p1 : ((subsetDescBatchLow07.drop 3).take 4).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow07p2 : (subsetDescBatchLow07.drop 7).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow07 : ((certLow.jets.drop 335).take 11).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow07.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 3 (subsetDescBatchLow07.drop 0), List.all_append, okDescBatchLow07p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow07.drop 3).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 4 (subsetDescBatchLow07.drop 3), List.all_append, okDescBatchLow07p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow07.drop 7).all (descJetOK certLow.w) = true
  exact okDescBatchLow07p2

end JSP773.TriCert
end

/- DescBatchLow08 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchLow08 := ((certLow.jets.drop 346).take 9)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow08p0 : ((subsetDescBatchLow08.drop 0).take 3).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow08p1 : ((subsetDescBatchLow08.drop 3).take 3).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow08p2 : (subsetDescBatchLow08.drop 6).all (descJetOK certLow.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchLow08 : ((certLow.jets.drop 346).take 9).all (descJetOK certLow.w) = true := by
  change (subsetDescBatchLow08.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 3 (subsetDescBatchLow08.drop 0), List.all_append, okDescBatchLow08p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow08.drop 3).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 3 (subsetDescBatchLow08.drop 3), List.all_append, okDescBatchLow08p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchLow08.drop 6).all (descJetOK certLow.w) = true
  exact okDescBatchLow08p2

end JSP773.TriCert
end

/- DescAllLow -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem certDescOK_low : certDescOK certLow = true := by
  change (certLow.jets.drop 0).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 165 (certLow.jets.drop 0), List.all_append, okDescBatchLow00, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 165).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 55 (certLow.jets.drop 165), List.all_append, okDescBatchLow01, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 220).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 40 (certLow.jets.drop 220), List.all_append, okDescBatchLow02, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 260).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 24 (certLow.jets.drop 260), List.all_append, okDescBatchLow03, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 284).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 21 (certLow.jets.drop 284), List.all_append, okDescBatchLow04, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 305).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 16 (certLow.jets.drop 305), List.all_append, okDescBatchLow05, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 321).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 14 (certLow.jets.drop 321), List.all_append, okDescBatchLow06, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 335).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 11 (certLow.jets.drop 335), List.all_append, okDescBatchLow07, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 346).all (descJetOK certLow.w) = true
  rw [← List.take_append_drop 9 (certLow.jets.drop 346), List.all_append, okDescBatchLow08, Bool.true_and, List.drop_drop]
  change (certLow.jets.drop 355).all (descJetOK certLow.w) = true
  decide +kernel
end JSP773.TriCert
end

/- CheckBasicLow -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testBasicLow : certWF certLow = true := by decide +kernel

end JSP773.TriCert
end

/- CheckCompatLow -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testCompatLow : certOK certLow = true := by decide +kernel

end JSP773.TriCert
end

/- JetBatchLow00 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchLow00 := ((certLow.jets.drop 0).take 176)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow00p0 : ((subsetJetBatchLow00.drop 0).take 58).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow00p1 : ((subsetJetBatchLow00.drop 58).take 59).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow00p2 : (subsetJetBatchLow00.drop 117).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow00 : ((certLow.jets.drop 0).take 176).all (jetInv certLow) = true := by
  change (subsetJetBatchLow00.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 58 (subsetJetBatchLow00.drop 0), List.all_append, okJetBatchLow00p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow00.drop 58).all (jetInv certLow) = true
  rw [← List.take_append_drop 59 (subsetJetBatchLow00.drop 58), List.all_append, okJetBatchLow00p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow00.drop 117).all (jetInv certLow) = true
  exact okJetBatchLow00p2

end JSP773.TriCert
end

/- JetBatchLow01 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchLow01 := ((certLow.jets.drop 176).take 60)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow01p0 : ((subsetJetBatchLow01.drop 0).take 20).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow01p1 : ((subsetJetBatchLow01.drop 20).take 20).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow01p2 : (subsetJetBatchLow01.drop 40).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow01 : ((certLow.jets.drop 176).take 60).all (jetInv certLow) = true := by
  change (subsetJetBatchLow01.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 20 (subsetJetBatchLow01.drop 0), List.all_append, okJetBatchLow01p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow01.drop 20).all (jetInv certLow) = true
  rw [← List.take_append_drop 20 (subsetJetBatchLow01.drop 20), List.all_append, okJetBatchLow01p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow01.drop 40).all (jetInv certLow) = true
  exact okJetBatchLow01p2

end JSP773.TriCert
end

/- JetBatchLow02 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchLow02 := ((certLow.jets.drop 236).take 39)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow02p0 : ((subsetJetBatchLow02.drop 0).take 13).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow02p1 : ((subsetJetBatchLow02.drop 13).take 13).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow02p2 : (subsetJetBatchLow02.drop 26).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow02 : ((certLow.jets.drop 236).take 39).all (jetInv certLow) = true := by
  change (subsetJetBatchLow02.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 13 (subsetJetBatchLow02.drop 0), List.all_append, okJetBatchLow02p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow02.drop 13).all (jetInv certLow) = true
  rw [← List.take_append_drop 13 (subsetJetBatchLow02.drop 13), List.all_append, okJetBatchLow02p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow02.drop 26).all (jetInv certLow) = true
  exact okJetBatchLow02p2

end JSP773.TriCert
end

/- JetBatchLow03 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchLow03 := ((certLow.jets.drop 275).take 27)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow03p0 : ((subsetJetBatchLow03.drop 0).take 9).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow03p1 : ((subsetJetBatchLow03.drop 9).take 9).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow03p2 : (subsetJetBatchLow03.drop 18).all (jetInv certLow) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchLow03 : ((certLow.jets.drop 275).take 27).all (jetInv certLow) = true := by
  change (subsetJetBatchLow03.drop 0).all (jetInv certLow) = true
  rw [← List.take_append_drop 9 (subsetJetBatchLow03.drop 0), List.all_append, okJetBatchLow03p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow03.drop 9).all (jetInv certLow) = true
  rw [← List.take_append_drop 9 (subsetJetBatchLow03.drop 9), List.all_append, okJetBatchLow03p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchLow03.drop 18).all (jetInv certLow) = true
  exact okJetBatchLow03p2

end JSP773.TriCert
end
