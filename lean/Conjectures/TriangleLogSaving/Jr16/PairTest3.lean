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
lemma locRowAt84 : Checked locRow 84 88 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt88 : Checked locRow 88 92 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt92 : Checked locRow 92 96 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt96 : Checked locRow 96 100 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt100 : Checked locRow 100 104 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt104 : Checked locRow 104 108 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt108 : Checked locRow 108 112 := by
  apply checked_range
  decide +kernel

lemma PairTest3Pass : Checked locRow 84 112 :=
  (Checked.merge (Checked.merge locRowAt84 (Checked.merge locRowAt88 locRowAt92)) (Checked.merge (Checked.merge locRowAt96 locRowAt100) (Checked.merge locRowAt104 locRowAt108)))

end TLS09.J16
