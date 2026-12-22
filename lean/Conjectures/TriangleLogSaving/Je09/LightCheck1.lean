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
lemma safeRowAt6 : Checked safeRow 6 7 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt7 : Checked safeRow 7 8 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt8 : Checked safeRow 8 9 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt9 : Checked safeRow 9 10 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt10 : Checked safeRow 10 11 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt11 : Checked safeRow 11 12 := by
  apply checked_range
  decide +kernel

lemma LightCheck1Pass : Checked safeRow 6 12 :=
  (Checked.merge (Checked.merge safeRowAt6 (Checked.merge safeRowAt7 safeRowAt8)) (Checked.merge safeRowAt9 (Checked.merge safeRowAt10 safeRowAt11)))

end TLS09
