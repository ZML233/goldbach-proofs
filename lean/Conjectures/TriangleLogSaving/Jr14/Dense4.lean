import Conjectures.TriangleLogSaving.Jr14.Triangles
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt51 : Checked rootTest 51 53 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt53 : Checked rootTest 53 56 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt56 : Checked rootTest 56 59 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt59 : Checked rootTest 59 62 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt62 : Checked rootTest 62 65 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt65 : Checked rootTest 65 68 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt68 : Checked rootTest 68 72 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt72 : Checked rootTest 72 76 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt76 : Checked rootTest 76 81 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt81 : Checked rootTest 81 86 := by
  apply checked_range
  decide +kernel

lemma Dense4Pass : Checked rootTest 51 86 :=
  (Checked.merge (Checked.merge (Checked.merge rootTestAt51 rootTestAt53) (Checked.merge rootTestAt56 (Checked.merge rootTestAt59 rootTestAt62))) (Checked.merge (Checked.merge rootTestAt65 rootTestAt68) (Checked.merge rootTestAt72 (Checked.merge rootTestAt76 rootTestAt81))))

end TLS14
