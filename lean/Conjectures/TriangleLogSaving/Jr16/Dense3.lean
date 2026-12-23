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
lemma rootAllAt24 : Checked rootAll 24 25 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt25 : Checked rootAll 25 26 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt26 : Checked rootAll 26 27 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt27 : Checked rootAll 27 28 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt28 : Checked rootAll 28 29 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt29 : Checked rootAll 29 30 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt30 : Checked rootAll 30 31 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt31 : Checked rootAll 31 32 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt32 : Checked rootAll 32 33 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt33 : Checked rootAll 33 34 := by
  apply checked_range
  decide +kernel

lemma Dense3Pass : Checked rootAll 24 34 :=
  (Checked.merge (Checked.merge (Checked.merge rootAllAt24 rootAllAt25) (Checked.merge rootAllAt26 (Checked.merge rootAllAt27 rootAllAt28))) (Checked.merge (Checked.merge rootAllAt29 rootAllAt30) (Checked.merge rootAllAt31 (Checked.merge rootAllAt32 rootAllAt33))))

end TLS09.J16
