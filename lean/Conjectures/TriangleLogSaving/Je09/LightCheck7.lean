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
lemma safeRowAt50 : Checked safeRow 50 52 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt52 : Checked safeRow 52 55 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt55 : Checked safeRow 55 58 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt58 : Checked safeRow 58 60 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt60 : Checked safeRow 60 63 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt63 : Checked safeRow 63 65 := by
  apply checked_range
  decide +kernel

lemma LightCheck7Pass : Checked safeRow 50 65 :=
  (Checked.merge (Checked.merge safeRowAt50 (Checked.merge safeRowAt52 safeRowAt55)) (Checked.merge safeRowAt58 (Checked.merge safeRowAt60 safeRowAt63)))

end TLS09
