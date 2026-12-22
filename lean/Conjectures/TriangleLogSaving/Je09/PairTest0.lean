import Conjectures.TriangleLogSaving.Je09.PairRules
import Conjectures.TriangleLogSaving.Je09.Covers

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS09
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt0 : Checked pairRow 0 2 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt2 : Checked pairRow 2 4 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt4 : Checked pairRow 4 6 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt6 : Checked pairRow 6 8 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt8 : Checked pairRow 8 10 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt10 : Checked pairRow 10 12 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt12 : Checked pairRow 12 14 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt14 : Checked pairRow 14 16 := by
  apply checked_range
  decide +kernel

lemma PairTest0Pass : Checked pairRow 0 16 :=
  (Checked.merge (Checked.merge (Checked.merge pairRowAt0 pairRowAt2) (Checked.merge pairRowAt4 pairRowAt6)) (Checked.merge (Checked.merge pairRowAt8 pairRowAt10) (Checked.merge pairRowAt12 pairRowAt14)))

end TLS09
