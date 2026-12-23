import Conjectures.TriangleLogSaving.Jr14.PairRules
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt64 : Checked pairRow 64 66 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt66 : Checked pairRow 66 68 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt68 : Checked pairRow 68 70 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt70 : Checked pairRow 70 72 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt72 : Checked pairRow 72 74 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt74 : Checked pairRow 74 76 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt76 : Checked pairRow 76 78 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt78 : Checked pairRow 78 80 := by
  apply checked_range
  decide +kernel

lemma PairTest4Pass : Checked pairRow 64 80 :=
  (Checked.merge (Checked.merge (Checked.merge pairRowAt64 pairRowAt66) (Checked.merge pairRowAt68 pairRowAt70)) (Checked.merge (Checked.merge pairRowAt72 pairRowAt74) (Checked.merge pairRowAt76 pairRowAt78)))

end TLS14
