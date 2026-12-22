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
lemma safeRowAt33 : Checked safeRow 33 34 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt34 : Checked safeRow 34 35 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt35 : Checked safeRow 35 36 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt36 : Checked safeRow 36 37 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt37 : Checked safeRow 37 38 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt38 : Checked safeRow 38 39 := by
  apply checked_range
  decide +kernel

lemma LightCheck5Pass : Checked safeRow 33 39 :=
  (Checked.merge (Checked.merge safeRowAt33 (Checked.merge safeRowAt34 safeRowAt35)) (Checked.merge safeRowAt36 (Checked.merge safeRowAt37 safeRowAt38)))

end TLS09
