import Conjectures.TriangleLogSaving.Jr14.Light
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt80 : Checked safeRow 80 84 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt84 : Checked safeRow 84 87 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt87 : Checked safeRow 87 91 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt91 : Checked safeRow 91 94 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt94 : Checked safeRow 94 99 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt99 : Checked safeRow 99 103 := by
  apply checked_range
  decide +kernel

lemma LightCheck9Pass : Checked safeRow 80 103 :=
  (Checked.merge (Checked.merge safeRowAt80 (Checked.merge safeRowAt84 safeRowAt87)) (Checked.merge safeRowAt91 (Checked.merge safeRowAt94 safeRowAt99)))

end TLS14
