import Conjectures.Erdos.P931.Base05
import Conjectures.Erdos.P931.Middle14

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

/- CheckSlopeMiddle -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testSlopeMiddle : slackOK certMiddle 5 4 4 3 (-1) 1 = true := by decide +kernel

end JSP773.TriCert
end

/- CheckLeadingMiddle -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testLeadingMiddle : norootOK certMiddle 5 4 4 3 (-1) 1 = true := by decide +kernel

end JSP773.TriCert
end

/- CheckShapeMiddle -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testShapeMiddle : certWF3 certMiddle = true := by decide +kernel

end JSP773.TriCert
end

/- DescBatchMiddle00 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchMiddle00 := ((certMiddle.jets.drop 0).take 156)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle00p0 : ((subsetDescBatchMiddle00.drop 0).take 52).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle00p1 : ((subsetDescBatchMiddle00.drop 52).take 52).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle00p2 : (subsetDescBatchMiddle00.drop 104).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle00 : ((certMiddle.jets.drop 0).take 156).all (descJetOK certMiddle.w) = true := by
  change (subsetDescBatchMiddle00.drop 0).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 52 (subsetDescBatchMiddle00.drop 0), List.all_append, okDescBatchMiddle00p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchMiddle00.drop 52).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 52 (subsetDescBatchMiddle00.drop 52), List.all_append, okDescBatchMiddle00p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchMiddle00.drop 104).all (descJetOK certMiddle.w) = true
  exact okDescBatchMiddle00p2

end JSP773.TriCert
end

/- DescBatchMiddle01 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchMiddle01 := ((certMiddle.jets.drop 156).take 46)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle01p0 : ((subsetDescBatchMiddle01.drop 0).take 15).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle01p1 : ((subsetDescBatchMiddle01.drop 15).take 15).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle01p2 : (subsetDescBatchMiddle01.drop 30).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle01 : ((certMiddle.jets.drop 156).take 46).all (descJetOK certMiddle.w) = true := by
  change (subsetDescBatchMiddle01.drop 0).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 15 (subsetDescBatchMiddle01.drop 0), List.all_append, okDescBatchMiddle01p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchMiddle01.drop 15).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 15 (subsetDescBatchMiddle01.drop 15), List.all_append, okDescBatchMiddle01p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchMiddle01.drop 30).all (descJetOK certMiddle.w) = true
  exact okDescBatchMiddle01p2

end JSP773.TriCert
end

/- DescBatchMiddle02 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchMiddle02 := ((certMiddle.jets.drop 202).take 25)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle02p0 : ((subsetDescBatchMiddle02.drop 0).take 8).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle02p1 : ((subsetDescBatchMiddle02.drop 8).take 8).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle02p2 : (subsetDescBatchMiddle02.drop 16).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle02 : ((certMiddle.jets.drop 202).take 25).all (descJetOK certMiddle.w) = true := by
  change (subsetDescBatchMiddle02.drop 0).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 8 (subsetDescBatchMiddle02.drop 0), List.all_append, okDescBatchMiddle02p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchMiddle02.drop 8).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 8 (subsetDescBatchMiddle02.drop 8), List.all_append, okDescBatchMiddle02p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchMiddle02.drop 16).all (descJetOK certMiddle.w) = true
  exact okDescBatchMiddle02p2

end JSP773.TriCert
end

/- DescBatchMiddle03 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
def subsetDescBatchMiddle03 := ((certMiddle.jets.drop 227).take 3)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle03p0 : ((subsetDescBatchMiddle03.drop 0).take 1).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle03p1 : ((subsetDescBatchMiddle03.drop 1).take 1).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle03p2 : (subsetDescBatchMiddle03.drop 2).all (descJetOK certMiddle.w) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okDescBatchMiddle03 : ((certMiddle.jets.drop 227).take 3).all (descJetOK certMiddle.w) = true := by
  change (subsetDescBatchMiddle03.drop 0).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 1 (subsetDescBatchMiddle03.drop 0), List.all_append, okDescBatchMiddle03p0, Bool.true_and, List.drop_drop]
  change (subsetDescBatchMiddle03.drop 1).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 1 (subsetDescBatchMiddle03.drop 1), List.all_append, okDescBatchMiddle03p1, Bool.true_and, List.drop_drop]
  change (subsetDescBatchMiddle03.drop 2).all (descJetOK certMiddle.w) = true
  exact okDescBatchMiddle03p2

end JSP773.TriCert
end

/- DescAllMiddle -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem certDescOK_middle : certDescOK certMiddle = true := by
  change (certMiddle.jets.drop 0).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 156 (certMiddle.jets.drop 0), List.all_append, okDescBatchMiddle00, Bool.true_and, List.drop_drop]
  change (certMiddle.jets.drop 156).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 46 (certMiddle.jets.drop 156), List.all_append, okDescBatchMiddle01, Bool.true_and, List.drop_drop]
  change (certMiddle.jets.drop 202).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 25 (certMiddle.jets.drop 202), List.all_append, okDescBatchMiddle02, Bool.true_and, List.drop_drop]
  change (certMiddle.jets.drop 227).all (descJetOK certMiddle.w) = true
  rw [← List.take_append_drop 3 (certMiddle.jets.drop 227), List.all_append, okDescBatchMiddle03, Bool.true_and, List.drop_drop]
  change (certMiddle.jets.drop 230).all (descJetOK certMiddle.w) = true
  decide +kernel
end JSP773.TriCert
end

/- CheckBasicMiddle -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testBasicMiddle : certWF certMiddle = true := by decide +kernel

end JSP773.TriCert
end

/- CheckCompatMiddle -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem testCompatMiddle : certOK certMiddle = true := by decide +kernel

end JSP773.TriCert
end

/- JetBatchMiddle00 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchMiddle00 := ((certMiddle.jets.drop 0).take 168)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle00p0 : ((subsetJetBatchMiddle00.drop 0).take 56).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle00p1 : ((subsetJetBatchMiddle00.drop 56).take 56).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle00p2 : (subsetJetBatchMiddle00.drop 112).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle00 : ((certMiddle.jets.drop 0).take 168).all (jetInv certMiddle) = true := by
  change (subsetJetBatchMiddle00.drop 0).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 56 (subsetJetBatchMiddle00.drop 0), List.all_append, okJetBatchMiddle00p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchMiddle00.drop 56).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 56 (subsetJetBatchMiddle00.drop 56), List.all_append, okJetBatchMiddle00p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchMiddle00.drop 112).all (jetInv certMiddle) = true
  exact okJetBatchMiddle00p2

end JSP773.TriCert
end

/- JetBatchMiddle01 -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.Pack
def subsetJetBatchMiddle01 := ((certMiddle.jets.drop 168).take 45)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle01p0 : ((subsetJetBatchMiddle01.drop 0).take 15).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle01p1 : ((subsetJetBatchMiddle01.drop 15).take 15).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle01p2 : (subsetJetBatchMiddle01.drop 30).all (jetInv certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okJetBatchMiddle01 : ((certMiddle.jets.drop 168).take 45).all (jetInv certMiddle) = true := by
  change (subsetJetBatchMiddle01.drop 0).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 15 (subsetJetBatchMiddle01.drop 0), List.all_append, okJetBatchMiddle01p0, Bool.true_and, List.drop_drop]
  change (subsetJetBatchMiddle01.drop 15).all (jetInv certMiddle) = true
  rw [← List.take_append_drop 15 (subsetJetBatchMiddle01.drop 15), List.all_append, okJetBatchMiddle01p1, Bool.true_and, List.drop_drop]
  change (subsetJetBatchMiddle01.drop 30).all (jetInv certMiddle) = true
  exact okJetBatchMiddle01p2

end JSP773.TriCert
end
