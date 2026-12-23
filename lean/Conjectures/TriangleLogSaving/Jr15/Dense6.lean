import Conjectures.TriangleLogSaving.Jr15.Triangles

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15

set_option maxRecDepth 16384 in
lemma rootTestAt473 : upto rootTest 22 473 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt495 : upto rootTest 17 495 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt512 : upto rootTest 21 512 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt533 : upto rootTest 18 533 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt551 : upto rootTest 15 551 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt566 : upto rootTest 23 566 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt589 : upto rootTest 16 589 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt605 : upto rootTest 20 605 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt625 : upto rootTest 20 625 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt645 : upto rootTest 19 645 = true := by decide +kernel

lemma dense6 {r : ℕ} (h1 : 473 ≤ r) (h2 : r < 664) : rootTest r = true := by
  by_cases h476 : r < 495
  · exact upto_spec rootTestAt473 r (by omega) (by omega)
  by_cases h498 : r < 512
  · exact upto_spec rootTestAt495 r (by omega) (by omega)
  by_cases h515 : r < 533
  · exact upto_spec rootTestAt512 r (by omega) (by omega)
  by_cases h536 : r < 551
  · exact upto_spec rootTestAt533 r (by omega) (by omega)
  by_cases h554 : r < 566
  · exact upto_spec rootTestAt551 r (by omega) (by omega)
  by_cases h569 : r < 589
  · exact upto_spec rootTestAt566 r (by omega) (by omega)
  by_cases h592 : r < 605
  · exact upto_spec rootTestAt589 r (by omega) (by omega)
  by_cases h608 : r < 625
  · exact upto_spec rootTestAt605 r (by omega) (by omega)
  by_cases h628 : r < 645
  · exact upto_spec rootTestAt625 r (by omega) (by omega)
  exact upto_spec rootTestAt645 r (by omega) (by omega)

end TLS09.J15
