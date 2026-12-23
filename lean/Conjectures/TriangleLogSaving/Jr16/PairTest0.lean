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
lemma locRowAt0 : Checked locRow 0 4 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt4 : Checked locRow 4 8 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt8 : Checked locRow 8 12 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt12 : Checked locRow 12 16 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt16 : Checked locRow 16 20 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt20 : Checked locRow 20 24 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt24 : Checked locRow 24 28 := by
  apply checked_range
  decide +kernel

lemma PairTest0Pass : Checked locRow 0 28 :=
  (Checked.merge (Checked.merge locRowAt0 (Checked.merge locRowAt4 locRowAt8)) (Checked.merge (Checked.merge locRowAt12 locRowAt16) (Checked.merge locRowAt20 locRowAt24)))

end TLS09.J16
