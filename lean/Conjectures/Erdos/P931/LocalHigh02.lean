import Conjectures.Erdos.P931.LocalHigh01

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

/- BatchHigh01 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchHigh01 := (((blockList certHigh).drop 73).take 36)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh01p0 : ((subsetBatchHigh01.drop 0).take 9).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh01p1 : ((subsetBatchHigh01.drop 9).take 9).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh01p2 : ((subsetBatchHigh01.drop 18).take 9).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh01p3 : (subsetBatchHigh01.drop 27).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh01 : (((blockList certHigh).drop 73).take 36).all (shortBlock gridHigh certHigh) = true := by
  change (subsetBatchHigh01.drop 0).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 9 (subsetBatchHigh01.drop 0), List.all_append, okBatchHigh01p0, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh01.drop 9).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 9 (subsetBatchHigh01.drop 9), List.all_append, okBatchHigh01p1, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh01.drop 18).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 9 (subsetBatchHigh01.drop 18), List.all_append, okBatchHigh01p2, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh01.drop 27).all (shortBlock gridHigh certHigh) = true
  exact okBatchHigh01p3

end JSP773.TriCert
end

/- BatchHigh02 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchHigh02 := (((blockList certHigh).drop 109).take 108)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh02p0 : ((subsetBatchHigh02.drop 0).take 27).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh02p1 : ((subsetBatchHigh02.drop 27).take 27).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh02p2 : ((subsetBatchHigh02.drop 54).take 27).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh02p3 : (subsetBatchHigh02.drop 81).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh02 : (((blockList certHigh).drop 109).take 108).all (shortBlock gridHigh certHigh) = true := by
  change (subsetBatchHigh02.drop 0).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 27 (subsetBatchHigh02.drop 0), List.all_append, okBatchHigh02p0, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh02.drop 27).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 27 (subsetBatchHigh02.drop 27), List.all_append, okBatchHigh02p1, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh02.drop 54).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 27 (subsetBatchHigh02.drop 54), List.all_append, okBatchHigh02p2, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh02.drop 81).all (shortBlock gridHigh certHigh) = true
  exact okBatchHigh02p3

end JSP773.TriCert
end

/- BatchHigh03 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchHigh03 := (((blockList certHigh).drop 217).take 121)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh03p0 : ((subsetBatchHigh03.drop 0).take 30).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh03p1 : ((subsetBatchHigh03.drop 30).take 30).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh03p2 : ((subsetBatchHigh03.drop 60).take 30).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh03p3 : (subsetBatchHigh03.drop 90).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh03 : (((blockList certHigh).drop 217).take 121).all (shortBlock gridHigh certHigh) = true := by
  change (subsetBatchHigh03.drop 0).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 30 (subsetBatchHigh03.drop 0), List.all_append, okBatchHigh03p0, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh03.drop 30).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 30 (subsetBatchHigh03.drop 30), List.all_append, okBatchHigh03p1, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh03.drop 60).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 30 (subsetBatchHigh03.drop 60), List.all_append, okBatchHigh03p2, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh03.drop 90).all (shortBlock gridHigh certHigh) = true
  exact okBatchHigh03p3

end JSP773.TriCert
end

/- BatchHigh04 -/
section
/- New exact integer solutions of the interpolation equations of Peilin Liu, appendix C.
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
The coefficient search used modular lifting. Only integer and polynomial equalities are used here.
-/
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3

open JSP773.Pack

def subsetBatchHigh04 := (((blockList certHigh).drop 338).take 142)
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh04p0 : ((subsetBatchHigh04.drop 0).take 35).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh04p1 : ((subsetBatchHigh04.drop 35).take 36).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh04p2 : ((subsetBatchHigh04.drop 71).take 35).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh04p3 : (subsetBatchHigh04.drop 106).all (shortBlock gridHigh certHigh) = true := by decide +kernel
set_option maxRecDepth 262144 in
set_option maxHeartbeats 100000000 in
theorem okBatchHigh04 : (((blockList certHigh).drop 338).take 142).all (shortBlock gridHigh certHigh) = true := by
  change (subsetBatchHigh04.drop 0).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 35 (subsetBatchHigh04.drop 0), List.all_append, okBatchHigh04p0, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh04.drop 35).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 36 (subsetBatchHigh04.drop 35), List.all_append, okBatchHigh04p1, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh04.drop 71).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 35 (subsetBatchHigh04.drop 71), List.all_append, okBatchHigh04p2, Bool.true_and, List.drop_drop]
  change (subsetBatchHigh04.drop 106).all (shortBlock gridHigh certHigh) = true
  exact okBatchHigh04p3

end JSP773.TriCert
end

/- PackAssembleHigh -/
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
theorem fitsHigh : fits gridHigh certHigh = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem okHigh : ∀ u ∈ blockList certHigh, shortBlock gridHigh certHigh u = true := by
  rw [← List.all_eq_true]
  change ((blockList certHigh).drop 0).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 73 ((blockList certHigh).drop 0), List.all_append, okBatchHigh00, Bool.true_and, List.drop_drop]
  change ((blockList certHigh).drop 73).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 36 ((blockList certHigh).drop 73), List.all_append, okBatchHigh01, Bool.true_and, List.drop_drop]
  change ((blockList certHigh).drop 109).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 108 ((blockList certHigh).drop 109), List.all_append, okBatchHigh02, Bool.true_and, List.drop_drop]
  change ((blockList certHigh).drop 217).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 121 ((blockList certHigh).drop 217), List.all_append, okBatchHigh03, Bool.true_and, List.drop_drop]
  change ((blockList certHigh).drop 338).all (shortBlock gridHigh certHigh) = true
  rw [← List.take_append_drop 142 ((blockList certHigh).drop 338), List.all_append, okBatchHigh04, Bool.true_and, List.drop_drop]
  change ((blockList certHigh).drop 480).all (shortBlock gridHigh certHigh) = true
  decide +kernel

end JSP773.TriCert
end

/- MarksHigh -/
section
namespace JSP773.TriCert
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.Pack

theorem marksHigh : TwoSide certHigh := by
  have hj : ∀ j ∈ certHigh.jets, jetOK certHigh j = true :=
    (certOK_spec testCompatHigh).2.2.2.2.2.2.2.1
  have hc := wf_of_certWF testBasicHigh
  exact both_sides hc hj invHigh
    (checked_blocks hc hj (r:=11) (g:=gridHigh) keysHigh fitsHigh (by decide) okHigh)

end JSP773.TriCert
end

/- RangeHigh -/
section

end
