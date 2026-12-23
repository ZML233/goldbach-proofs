import Conjectures.TriangleLogSaving.Jr15.Light

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt19 : Checked safeRow 19 23 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt23 : Checked safeRow 23 27 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt27 : Checked safeRow 27 31 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt31 : Checked safeRow 31 35 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt35 : Checked safeRow 35 39 := by
  apply checked_range
  decide +kernel

lemma LightCheck1Pass : Checked safeRow 19 39 :=
  (Checked.merge (Checked.merge (Checked.merge safeRowAt19 safeRowAt23) safeRowAt27) (Checked.merge safeRowAt31 safeRowAt35))

end TLS09.J15
