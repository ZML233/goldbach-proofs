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
lemma rootAllAt870 : Checked rootAll 870 884 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt884 : Checked rootAll 884 898 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt898 : Checked rootAll 898 915 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt915 : Checked rootAll 915 934 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt934 : Checked rootAll 934 956 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt956 : Checked rootAll 956 984 := by
  apply checked_range
  decide +kernel

lemma Dense12Pass : Checked rootAll 870 984 :=
  (Checked.merge (Checked.merge rootAllAt870 (Checked.merge rootAllAt884 rootAllAt898)) (Checked.merge rootAllAt915 (Checked.merge rootAllAt934 rootAllAt956)))

end TLS09.J16
