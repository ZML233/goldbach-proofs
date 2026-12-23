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
lemma locRowAt56 : Checked locRow 56 60 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt60 : Checked locRow 60 64 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt64 : Checked locRow 64 68 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt68 : Checked locRow 68 72 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt72 : Checked locRow 72 76 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt76 : Checked locRow 76 80 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma locRowAt80 : Checked locRow 80 84 := by
  apply checked_range
  decide +kernel

lemma PairTest2Pass : Checked locRow 56 84 :=
  (Checked.merge (Checked.merge locRowAt56 (Checked.merge locRowAt60 locRowAt64)) (Checked.merge (Checked.merge locRowAt68 locRowAt72) (Checked.merge locRowAt76 locRowAt80)))

end TLS09.J16
