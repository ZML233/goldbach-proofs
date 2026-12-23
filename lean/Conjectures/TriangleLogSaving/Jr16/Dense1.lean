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
lemma rootAllAt7 : Checked rootAll 7 8 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt8 : Checked rootAll 8 9 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt9 : Checked rootAll 9 10 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt10 : Checked rootAll 10 11 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt11 : Checked rootAll 11 12 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt12 : Checked rootAll 12 13 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt13 : Checked rootAll 13 14 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt14 : Checked rootAll 14 15 := by
  apply checked_range
  decide +kernel

lemma Dense1Pass : Checked rootAll 7 15 :=
  (Checked.merge (Checked.merge (Checked.merge rootAllAt7 rootAllAt8) (Checked.merge rootAllAt9 rootAllAt10)) (Checked.merge (Checked.merge rootAllAt11 rootAllAt12) (Checked.merge rootAllAt13 rootAllAt14)))

end TLS09.J16
