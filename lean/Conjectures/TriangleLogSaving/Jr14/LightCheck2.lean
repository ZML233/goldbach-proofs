import Conjectures.TriangleLogSaving.Jr14.Light
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt12 : Checked safeRow 12 13 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt13 : Checked safeRow 13 14 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt14 : Checked safeRow 14 15 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt15 : Checked safeRow 15 17 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt17 : Checked safeRow 17 18 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt18 : Checked safeRow 18 20 := by
  apply checked_range
  decide +kernel

lemma LightCheck2Pass : Checked safeRow 12 20 :=
  (Checked.merge (Checked.merge safeRowAt12 (Checked.merge safeRowAt13 safeRowAt14)) (Checked.merge safeRowAt15 (Checked.merge safeRowAt17 safeRowAt18)))

end TLS14
