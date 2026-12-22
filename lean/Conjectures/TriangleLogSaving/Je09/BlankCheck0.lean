import Conjectures.TriangleLogSaving.Je09.Light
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
lemma safeGapAt0 : Checked safeGap 0 20 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeGapAt20 : Checked safeGap 20 40 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeGapAt40 : Checked safeGap 40 60 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeGapAt60 : Checked safeGap 60 80 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeGapAt80 : Checked safeGap 80 100 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeGapAt100 : Checked safeGap 100 120 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeGapAt120 : Checked safeGap 120 140 := by
  apply checked_range
  decide +kernel

lemma BlankCheck0Pass : Checked safeGap 0 140 :=
  (Checked.merge (Checked.merge safeGapAt0 (Checked.merge safeGapAt20 safeGapAt40)) (Checked.merge (Checked.merge safeGapAt60 safeGapAt80) (Checked.merge safeGapAt100 safeGapAt120)))

end TLS09
