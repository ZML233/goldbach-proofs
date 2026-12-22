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
lemma pairRowAt48 : Checked pairRow 48 50 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt50 : Checked pairRow 50 52 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt52 : Checked pairRow 52 54 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt54 : Checked pairRow 54 56 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt56 : Checked pairRow 56 58 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt58 : Checked pairRow 58 60 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt60 : Checked pairRow 60 62 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma pairRowAt62 : Checked pairRow 62 64 := by
  apply checked_range
  decide +kernel

lemma PairTest3Pass : Checked pairRow 48 64 :=
  (Checked.merge (Checked.merge (Checked.merge pairRowAt48 pairRowAt50) (Checked.merge pairRowAt52 pairRowAt54)) (Checked.merge (Checked.merge pairRowAt56 pairRowAt58) (Checked.merge pairRowAt60 pairRowAt62)))

end TLS09
