import Conjectures.TriangleLogSaving.Jr14.Triangles
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt706 : Checked rootTest 706 713 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt713 : Checked rootTest 713 721 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt721 : Checked rootTest 721 729 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt729 : Checked rootTest 729 738 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt738 : Checked rootTest 738 748 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt748 : Checked rootTest 748 757 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt757 : Checked rootTest 757 767 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt767 : Checked rootTest 767 779 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt779 : Checked rootTest 779 788 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt788 : Checked rootTest 788 797 := by
  apply checked_range
  decide +kernel

lemma Dense6Pass : Checked rootTest 706 797 :=
  (Checked.merge (Checked.merge (Checked.merge rootTestAt706 rootTestAt713) (Checked.merge rootTestAt721 (Checked.merge rootTestAt729 rootTestAt738))) (Checked.merge (Checked.merge rootTestAt748 rootTestAt757) (Checked.merge rootTestAt767 (Checked.merge rootTestAt779 rootTestAt788))))

end TLS14
