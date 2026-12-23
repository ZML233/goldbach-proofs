import Conjectures.TriangleLogSaving.Jr14.PairRules
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt96 : Checked pairRow 96 98 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt98 : Checked pairRow 98 100 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt100 : Checked pairRow 100 102 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt102 : Checked pairRow 102 104 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt104 : Checked pairRow 104 106 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt106 : Checked pairRow 106 108 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt108 : Checked pairRow 108 110 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt110 : Checked pairRow 110 112 := by
  apply checked_range
  decide +kernel

lemma PairTest6Pass : Checked pairRow 96 112 :=
  (Checked.merge (Checked.merge (Checked.merge pairRowAt96 pairRowAt98) (Checked.merge pairRowAt100 pairRowAt102)) (Checked.merge (Checked.merge pairRowAt104 pairRowAt106) (Checked.merge pairRowAt108 pairRowAt110)))

end TLS14
