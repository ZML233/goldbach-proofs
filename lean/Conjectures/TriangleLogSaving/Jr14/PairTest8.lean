import Conjectures.TriangleLogSaving.Jr14.PairRules
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt128 : Checked pairRow 128 130 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt130 : Checked pairRow 130 132 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt132 : Checked pairRow 132 134 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt134 : Checked pairRow 134 136 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt136 : Checked pairRow 136 138 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt138 : Checked pairRow 138 140 := by
  apply checked_range
  decide +kernel

lemma PairTest8Pass : Checked pairRow 128 140 :=
  (Checked.merge (Checked.merge pairRowAt128 (Checked.merge pairRowAt130 pairRowAt132)) (Checked.merge pairRowAt134 (Checked.merge pairRowAt136 pairRowAt138)))

end TLS14
