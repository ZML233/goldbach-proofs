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
lemma pairRowAt16 : Checked pairRow 16 18 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt18 : Checked pairRow 18 20 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt20 : Checked pairRow 20 22 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt22 : Checked pairRow 22 24 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt24 : Checked pairRow 24 26 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt26 : Checked pairRow 26 28 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt28 : Checked pairRow 28 30 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt30 : Checked pairRow 30 32 := by
  apply checked_range
  decide +kernel

lemma PairTest1Pass : Checked pairRow 16 32 :=
  (Checked.merge (Checked.merge (Checked.merge pairRowAt16 pairRowAt18) (Checked.merge pairRowAt20 pairRowAt22)) (Checked.merge (Checked.merge pairRowAt24 pairRowAt26) (Checked.merge pairRowAt28 pairRowAt30)))

end TLS09
