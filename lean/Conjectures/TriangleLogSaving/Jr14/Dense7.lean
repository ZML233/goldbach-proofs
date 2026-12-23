import Conjectures.TriangleLogSaving.Jr14.Triangles
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt797 : Checked rootTest 797 808 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt808 : Checked rootTest 808 817 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt817 : Checked rootTest 817 826 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt826 : Checked rootTest 826 837 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt837 : Checked rootTest 837 848 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt848 : Checked rootTest 848 862 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt862 : Checked rootTest 862 877 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt877 : Checked rootTest 877 892 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt892 : Checked rootTest 892 910 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt910 : Checked rootTest 910 928 := by
  apply checked_range
  decide +kernel

lemma Dense7Pass : Checked rootTest 797 928 :=
  (Checked.merge (Checked.merge (Checked.merge rootTestAt797 rootTestAt808) (Checked.merge rootTestAt817 (Checked.merge rootTestAt826 rootTestAt837))) (Checked.merge (Checked.merge rootTestAt848 rootTestAt862) (Checked.merge rootTestAt877 (Checked.merge rootTestAt892 rootTestAt910))))

end TLS14
