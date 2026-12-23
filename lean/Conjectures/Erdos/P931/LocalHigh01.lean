import Conjectures.Erdos.P931.High03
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

/- CheckSlopeHigh -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testSlopeHigh : slackOK certHigh 4 3 3 2 (-1) 1 = true := by decide +kernel

end JSP773.TriCert
end

/- CheckLeadingHigh -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testLeadingHigh : norootOK certHigh 4 3 3 2 (-1) 1 = true := by decide +kernel

end JSP773.TriCert
end

/- CheckShapeHigh -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testShapeHigh : certWF3 certHigh = true := by decide +kernel

end JSP773.TriCert
end

/- DescBatchHigh00 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchHigh00 := ((certHigh.jets.drop 0).take 150)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchHigh00p0 : ((subsetDescBatchHigh00.drop 0).take 50).all (descJetOK certHigh.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchHigh00p1 : ((subsetDescBatchHigh00.drop 50).take 50).all (descJetOK certHigh.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchHigh00p2 : (subsetDescBatchHigh00.drop 100).all (descJetOK certHigh.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchHigh00 : ((certHigh.jets.drop 0).take 150).all (descJetOK certHigh.w) = true := by
  change (subsetDescBatchHigh00.drop 0).all (descJetOK certHigh.w) = true
  rw [← List.take_append_drop 50 (subsetDescBatchHigh00.drop 0), List.all_append, okDescBatchHigh00p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchHigh00.drop 50).all (descJetOK certHigh.w) = true
  rw [← List.take_append_drop 50 (subsetDescBatchHigh00.drop 50), List.all_append, okDescBatchHigh00p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchHigh00.drop 100).all (descJetOK certHigh.w) = true
  exact okDescBatchHigh00p2

end JSP773.TriCert
end

/- DescBatchHigh01 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchHigh01 := ((certHigh.jets.drop 150).take 35)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchHigh01p0 : ((subsetDescBatchHigh01.drop 0).take 11).all (descJetOK certHigh.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchHigh01p1 : ((subsetDescBatchHigh01.drop 11).take 12).all (descJetOK certHigh.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchHigh01p2 : (subsetDescBatchHigh01.drop 23).all (descJetOK certHigh.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchHigh01 : ((certHigh.jets.drop 150).take 35).all (descJetOK certHigh.w) = true := by
  change (subsetDescBatchHigh01.drop 0).all (descJetOK certHigh.w) = true
  rw [← List.take_append_drop 11 (subsetDescBatchHigh01.drop 0), List.all_append, okDescBatchHigh01p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchHigh01.drop 11).all (descJetOK certHigh.w) = true
  rw [← List.take_append_drop 12 (subsetDescBatchHigh01.drop 11), List.all_append, okDescBatchHigh01p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchHigh01.drop 23).all (descJetOK certHigh.w) = true
  exact okDescBatchHigh01p2

end JSP773.TriCert
end

/- DescAllHigh -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem certDescOK_high : certDescOK certHigh = true := by
  change (certHigh.jets.drop 0).all (descJetOK certHigh.w) = true
  rw [← List.take_append_drop 150 (certHigh.jets.drop 0), List.all_append, okDescBatchHigh00, Bool.true_and, List.drop_drop]
  change (certHigh.jets.drop 150).all (descJetOK certHigh.w) = true
  rw [← List.take_append_drop 35 (certHigh.jets.drop 150), List.all_append, okDescBatchHigh01, Bool.true_and, List.drop_drop]
  change (certHigh.jets.drop 185).all (descJetOK certHigh.w) = true
  decide +kernel
end JSP773.TriCert
end

/- CheckBasicHigh -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testBasicHigh : certWF certHigh = true := by decide +kernel

end JSP773.TriCert
end

/- CheckCompatHigh -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testCompatHigh : certOK certHigh = true := by decide +kernel

end JSP773.TriCert
end

/- JetBatchHigh00 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchHigh00 := ((certHigh.jets.drop 0).take 158)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchHigh00p0 : ((subsetJetBatchHigh00.drop 0).take 52).all (jetInv certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchHigh00p1 : ((subsetJetBatchHigh00.drop 52).take 53).all (jetInv certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchHigh00p2 : (subsetJetBatchHigh00.drop 105).all (jetInv certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchHigh00 : ((certHigh.jets.drop 0).take 158).all (jetInv certHigh) = true := by
  change (subsetJetBatchHigh00.drop 0).all (jetInv certHigh) = true
  rw [← List.take_append_drop 52 (subsetJetBatchHigh00.drop 0), List.all_append, okJetBatchHigh00p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchHigh00.drop 52).all (jetInv certHigh) = true
  rw [← List.take_append_drop 53 (subsetJetBatchHigh00.drop 52), List.all_append, okJetBatchHigh00p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchHigh00.drop 105).all (jetInv certHigh) = true
  exact okJetBatchHigh00p2

end JSP773.TriCert
end

/- JetBatchHigh01 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchHigh01 := ((certHigh.jets.drop 158).take 27)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchHigh01p0 : ((subsetJetBatchHigh01.drop 0).take 9).all (jetInv certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchHigh01p1 : ((subsetJetBatchHigh01.drop 9).take 9).all (jetInv certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchHigh01p2 : (subsetJetBatchHigh01.drop 18).all (jetInv certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchHigh01 : ((certHigh.jets.drop 158).take 27).all (jetInv certHigh) = true := by
  change (subsetJetBatchHigh01.drop 0).all (jetInv certHigh) = true
  rw [← List.take_append_drop 9 (subsetJetBatchHigh01.drop 0), List.all_append, okJetBatchHigh01p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchHigh01.drop 9).all (jetInv certHigh) = true
  rw [← List.take_append_drop 9 (subsetJetBatchHigh01.drop 9), List.all_append, okJetBatchHigh01p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchHigh01.drop 18).all (jetInv certHigh) = true
  exact okJetBatchHigh01p2

end JSP773.TriCert
end

/- JetAllHigh -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem invHigh : ∀ j ∈ certHigh.jets, jetInv certHigh j = true := by
  rw [← List.all_eq_true]
  change (certHigh.jets.drop 0).all (jetInv certHigh) = true
  rw [← List.take_append_drop 158 (certHigh.jets.drop 0), List.all_append, okJetBatchHigh00, Bool.true_and, List.drop_drop]
  change (certHigh.jets.drop 158).all (jetInv certHigh) = true
  rw [← List.take_append_drop 27 (certHigh.jets.drop 158), List.all_append, okJetBatchHigh01, Bool.true_and, List.drop_drop]
  change (certHigh.jets.drop 185).all (jetInv certHigh) = true
  decide +kernel
end JSP773.TriCert
end

/- BatchHigh00 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchHigh00 := (((blockList certHigh).drop 0).take 73)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh00p0 : ((subsetBatchHigh00.drop 0).take 18).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh00p1 : ((subsetBatchHigh00.drop 18).take 18).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh00p2 : ((subsetBatchHigh00.drop 36).take 18).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh00p3 : (subsetBatchHigh00.drop 54).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh00 : (((blockList certHigh).drop 0).take 73).all (shortBlock gridHigh certHigh) = true := by
  change (subsetBatchHigh00.drop 0).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 18 (subsetBatchHigh00.drop 0), List.all_append, okBatchHigh00p0, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh00.drop 18).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 18 (subsetBatchHigh00.drop 18), List.all_append, okBatchHigh00p1, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh00.drop 36).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 18 (subsetBatchHigh00.drop 36), List.all_append, okBatchHigh00p2, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh00.drop 54).all (shortBlock gridHigh certHigh) = true
  exact okBatchHigh00p3

end JSP773.TriCert
end
