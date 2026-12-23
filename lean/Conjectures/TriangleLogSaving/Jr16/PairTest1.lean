import Conjectures.TriangleLogSaving.Jr16.PairRules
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
lemma locRowAt28 : Checked locRow 28 32 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt32 : Checked locRow 32 36 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt36 : Checked locRow 36 40 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt40 : Checked locRow 40 44 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt44 : Checked locRow 44 48 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt48 : Checked locRow 48 52 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt52 : Checked locRow 52 56 := by
  apply checked_range
  decide +kernel

lemma PairTest1Pass : Checked locRow 28 56 :=
  (Checked.merge (Checked.merge locRowAt28 (Checked.merge locRowAt32 locRowAt36)) (Checked.merge (Checked.merge locRowAt40 locRowAt44) (Checked.merge locRowAt48 locRowAt52)))

end TLS09.J16
