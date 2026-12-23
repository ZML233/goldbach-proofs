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
lemma locRowAt112 : Checked locRow 112 116 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt116 : Checked locRow 116 120 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt120 : Checked locRow 120 124 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt124 : Checked locRow 124 128 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt128 : Checked locRow 128 132 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt132 : Checked locRow 132 136 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt136 : Checked locRow 136 140 := by
  apply checked_range
  decide +kernel

lemma PairTest4Pass : Checked locRow 112 140 :=
  (Checked.merge (Checked.merge locRowAt112 (Checked.merge locRowAt116 locRowAt120)) (Checked.merge (Checked.merge locRowAt124 locRowAt128) (Checked.merge locRowAt132 locRowAt136)))

end TLS09.J16
