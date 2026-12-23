import Conjectures.TriangleLogSaving.Jr16.Light
import Conjectures.TriangleLogSaving.Je09.Covers

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt65 : Checked safeRow 65 66 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt66 : Checked safeRow 66 69 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt69 : Checked safeRow 69 72 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt72 : Checked safeRow 72 75 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt75 : Checked safeRow 75 78 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt78 : Checked safeRow 78 80 := by
  apply checked_range
  decide +kernel

lemma LightCheck8Pass : Checked safeRow 65 80 :=
  (Checked.merge (Checked.merge safeRowAt65 (Checked.merge safeRowAt66 safeRowAt69)) (Checked.merge safeRowAt72 (Checked.merge safeRowAt75 safeRowAt78)))

end TLS09.J16
