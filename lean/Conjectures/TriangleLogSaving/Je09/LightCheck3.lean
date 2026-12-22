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
lemma safeRowAt20 : Checked safeRow 20 21 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt21 : Checked safeRow 21 22 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt22 : Checked safeRow 22 23 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt23 : Checked safeRow 23 24 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt24 : Checked safeRow 24 25 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt25 : Checked safeRow 25 26 := by
  apply checked_range
  decide +kernel

lemma LightCheck3Pass : Checked safeRow 20 26 :=
  (Checked.merge (Checked.merge safeRowAt20 (Checked.merge safeRowAt21 safeRowAt22)) (Checked.merge safeRowAt23 (Checked.merge safeRowAt24 safeRowAt25)))

end TLS09
