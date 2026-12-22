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
lemma safeRowAt0 : Checked safeRow 0 1 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt1 : Checked safeRow 1 2 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt2 : Checked safeRow 2 3 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt3 : Checked safeRow 3 4 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt4 : Checked safeRow 4 5 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt5 : Checked safeRow 5 6 := by
  apply checked_range
  decide +kernel

lemma LightCheck0Pass : Checked safeRow 0 6 :=
  (Checked.merge (Checked.merge safeRowAt0 (Checked.merge safeRowAt1 safeRowAt2)) (Checked.merge safeRowAt3 (Checked.merge safeRowAt4 safeRowAt5)))

end TLS09
