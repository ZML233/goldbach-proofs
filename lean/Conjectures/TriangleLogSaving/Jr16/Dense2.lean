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
lemma rootAllAt15 : Checked rootAll 15 16 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt16 : Checked rootAll 16 17 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt17 : Checked rootAll 17 18 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt18 : Checked rootAll 18 19 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt19 : Checked rootAll 19 20 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt20 : Checked rootAll 20 21 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt21 : Checked rootAll 21 22 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt22 : Checked rootAll 22 23 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootAllAt23 : Checked rootAll 23 24 := by
  apply checked_range
  decide +kernel

lemma Dense2Pass : Checked rootAll 15 24 :=
  (Checked.merge (Checked.merge (Checked.merge rootAllAt15 rootAllAt16) (Checked.merge rootAllAt17 rootAllAt18)) (Checked.merge (Checked.merge rootAllAt19 rootAllAt20) (Checked.merge rootAllAt21 (Checked.merge rootAllAt22 rootAllAt23))))

end TLS09.J16
