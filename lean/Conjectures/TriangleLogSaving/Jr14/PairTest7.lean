import Conjectures.TriangleLogSaving.Jr14.PairRules
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt112 : Checked pairRow 112 114 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt114 : Checked pairRow 114 116 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt116 : Checked pairRow 116 118 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt118 : Checked pairRow 118 120 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt120 : Checked pairRow 120 122 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt122 : Checked pairRow 122 124 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt124 : Checked pairRow 124 126 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt126 : Checked pairRow 126 128 := by
  apply checked_range
  decide +kernel

lemma PairTest7Pass : Checked pairRow 112 128 :=
  (Checked.merge (Checked.merge (Checked.merge pairRowAt112 pairRowAt114) (Checked.merge pairRowAt116 pairRowAt118)) (Checked.merge (Checked.merge pairRowAt120 pairRowAt122) (Checked.merge pairRowAt124 pairRowAt126)))

end TLS14
