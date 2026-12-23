import Conjectures.Erdos.P931.LocalMiddle03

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

/- BatchMiddle04 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchMiddle04 := (((blockList certMiddle).drop 335).take 66)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle04p0 : ((subsetBatchMiddle04.drop 0).take 16).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle04p1 : ((subsetBatchMiddle04.drop 16).take 17).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle04p2 : ((subsetBatchMiddle04.drop 33).take 16).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle04p3 : (subsetBatchMiddle04.drop 49).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle04 : (((blockList certMiddle).drop 335).take 66).all (shortBlock gridMiddle certMiddle) = true := by
  change (subsetBatchMiddle04.drop 0).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 16 (subsetBatchMiddle04.drop 0), List.all_append, okBatchMiddle04p0, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle04.drop 16).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 17 (subsetBatchMiddle04.drop 16), List.all_append, okBatchMiddle04p1, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle04.drop 33).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 16 (subsetBatchMiddle04.drop 33), List.all_append, okBatchMiddle04p2, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle04.drop 49).all (shortBlock gridMiddle certMiddle) = true
  exact okBatchMiddle04p3

end JSP773.TriCert
end

/- BatchMiddle05 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchMiddle05 := (((blockList certMiddle).drop 401).take 143)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle05p0 : ((subsetBatchMiddle05.drop 0).take 35).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle05p1 : ((subsetBatchMiddle05.drop 35).take 36).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle05p2 : ((subsetBatchMiddle05.drop 71).take 36).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle05p3 : (subsetBatchMiddle05.drop 107).all (shortBlock gridMiddle certMiddle) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchMiddle05 : (((blockList certMiddle).drop 401).take 143).all (shortBlock gridMiddle certMiddle) = true := by
  change (subsetBatchMiddle05.drop 0).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 35 (subsetBatchMiddle05.drop 0), List.all_append, okBatchMiddle05p0, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle05.drop 35).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 36 (subsetBatchMiddle05.drop 35), List.all_append, okBatchMiddle05p1, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle05.drop 71).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 36 (subsetBatchMiddle05.drop 71), List.all_append, okBatchMiddle05p2, Bool.true_and, List.drop_drop]
  change (subsetBatchMiddle05.drop 107).all (shortBlock gridMiddle certMiddle) = true
  exact okBatchMiddle05p3

end JSP773.TriCert
end

/- PackAssembleMiddle -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem fitsMiddle : fits gridMiddle certMiddle = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem okMiddle : ∀ u ∈ blockList certMiddle, shortBlock gridMiddle certMiddle u = true := by
  rw [← List.all_eq_true]
  change ((blockList certMiddle).drop 0).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 76 ((blockList certMiddle).drop 0), List.all_append, okBatchMiddle00, Bool.true_and, List.drop_drop]
  change ((blockList certMiddle).drop 76).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 34 ((blockList certMiddle).drop 76), List.all_append, okBatchMiddle01, Bool.true_and, List.drop_drop]
  change ((blockList certMiddle).drop 110).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 93 ((blockList certMiddle).drop 110), List.all_append, okBatchMiddle02, Bool.true_and, List.drop_drop]
  change ((blockList certMiddle).drop 203).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 132 ((blockList certMiddle).drop 203), List.all_append, okBatchMiddle03, Bool.true_and, List.drop_drop]
  change ((blockList certMiddle).drop 335).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 66 ((blockList certMiddle).drop 335), List.all_append, okBatchMiddle04, Bool.true_and, List.drop_drop]
  change ((blockList certMiddle).drop 401).all (shortBlock gridMiddle certMiddle) = true
  rw [← List.take_append_drop 143 ((blockList certMiddle).drop 401), List.all_append, okBatchMiddle05, Bool.true_and, List.drop_drop]
  change ((blockList certMiddle).drop 544).all (shortBlock gridMiddle certMiddle) = true
  decide +kernel

end JSP773.TriCert
end

/- MarksMiddle -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.Pack

theorem marksMiddle : TwoSide certMiddle := by
  have hj : ∀ j ∈ certMiddle.jets, jetOK certMiddle j = true :=
    (certOK_spec testCompatMiddle).2.2.2.2.2.2.2.1
  have hc := wf_of_certWF testBasicMiddle
  exact both_sides hc hj invMiddle
    (checked_blocks hc hj (r:=11) (g:=gridMiddle) keysMiddle fitsMiddle (by decide) okMiddle)

end JSP773.TriCert
end

/- RangeMiddle -/
section

end

/- EndsMiddle -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC3

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem endsOK_middle_lo : endsOK certMiddle (-1) 1 5 4 [(-21,17), (-11,9)] = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 8000000 in
theorem endsOK_middle_hi : endsOK certMiddle (-1) 1 4 3 [(7,-5), (15,-11)] = true := by decide +kernel

end JSP773.TriCert
end
