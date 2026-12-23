import Conjectures.TriangleLogSaving.Jr14.PairRules
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt80 : Checked pairRow 80 82 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt82 : Checked pairRow 82 84 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt84 : Checked pairRow 84 86 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt86 : Checked pairRow 86 88 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt88 : Checked pairRow 88 90 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt90 : Checked pairRow 90 92 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt92 : Checked pairRow 92 94 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt94 : Checked pairRow 94 96 := by
  apply checked_range
  decide +kernel

lemma PairTest5Pass : Checked pairRow 80 96 :=
  (Checked.merge (Checked.merge (Checked.merge pairRowAt80 pairRowAt82) (Checked.merge pairRowAt84 pairRowAt86)) (Checked.merge (Checked.merge pairRowAt88 pairRowAt90) (Checked.merge pairRowAt92 pairRowAt94)))

end TLS14
