import Conjectures.TriangleLogSaving.Jr16.Triangles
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
lemma rootAllAt808 : Checked rootAll 808 817 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt817 : Checked rootAll 817 825 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt825 : Checked rootAll 825 834 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt834 : Checked rootAll 834 844 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt844 : Checked rootAll 844 856 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt856 : Checked rootAll 856 870 := by
  apply checked_range
  decide +kernel

lemma Dense11Pass : Checked rootAll 808 870 :=
  (Checked.merge (Checked.merge rootAllAt808 (Checked.merge rootAllAt817 rootAllAt825)) (Checked.merge rootAllAt834 (Checked.merge rootAllAt844 rootAllAt856)))

end TLS09.J16
