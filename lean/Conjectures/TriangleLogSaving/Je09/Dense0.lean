import Conjectures.TriangleLogSaving.Je09.Triangles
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
lemma rootTestAt0 : Checked rootTest 0 1 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt1 : Checked rootTest 1 2 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt2 : Checked rootTest 2 3 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt3 : Checked rootTest 3 4 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt4 : Checked rootTest 4 5 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt5 : Checked rootTest 5 6 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt6 : Checked rootTest 6 7 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt7 : Checked rootTest 7 8 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt8 : Checked rootTest 8 9 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt9 : Checked rootTest 9 10 := by
  apply checked_range
  decide +kernel

lemma Dense0Pass : Checked rootTest 0 10 :=
  (Checked.merge (Checked.merge (Checked.merge rootTestAt0 rootTestAt1) (Checked.merge rootTestAt2 (Checked.merge rootTestAt3 rootTestAt4))) (Checked.merge (Checked.merge rootTestAt5 rootTestAt6) (Checked.merge rootTestAt7 (Checked.merge rootTestAt8 rootTestAt9))))

end TLS09
