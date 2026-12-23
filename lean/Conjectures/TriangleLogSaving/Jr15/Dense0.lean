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
lemma rootTestAt0 : upto rootTest 1 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1 : upto rootTest 1 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt2 : upto rootTest 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt3 : upto rootTest 1 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt4 : upto rootTest 1 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt5 : upto rootTest 1 5 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt6 : upto rootTest 2 6 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt8 : upto rootTest 2 8 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt10 : upto rootTest 2 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt12 : upto rootTest 2 12 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt14 : upto rootTest 2 14 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt16 : upto rootTest 2 16 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt18 : upto rootTest 2 18 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt20 : upto rootTest 2 20 = true := by decide +kernel

lemma dense0 {r : ℕ} (h1 : 0 ≤ r) (h2 : r < 22) : rootTest r = true := by
  by_cases h3 : r < 1
  · exact upto_spec rootTestAt0 r (by omega) (by omega)
  by_cases h4 : r < 2
  · exact upto_spec rootTestAt1 r (by omega) (by omega)
  by_cases h5 : r < 3
  · exact upto_spec rootTestAt2 r (by omega) (by omega)
  by_cases h6 : r < 4
  · exact upto_spec rootTestAt3 r (by omega) (by omega)
  by_cases h7 : r < 5
  · exact upto_spec rootTestAt4 r (by omega) (by omega)
  by_cases h8 : r < 6
  · exact upto_spec rootTestAt5 r (by omega) (by omega)
  by_cases h9 : r < 8
  · exact upto_spec rootTestAt6 r (by omega) (by omega)
  by_cases h11 : r < 10
  · exact upto_spec rootTestAt8 r (by omega) (by omega)
  by_cases h13 : r < 12
  · exact upto_spec rootTestAt10 r (by omega) (by omega)
  by_cases h15 : r < 14
  · exact upto_spec rootTestAt12 r (by omega) (by omega)
  by_cases h17 : r < 16
  · exact upto_spec rootTestAt14 r (by omega) (by omega)
  by_cases h19 : r < 18
  · exact upto_spec rootTestAt16 r (by omega) (by omega)
  by_cases h21 : r < 20
  · exact upto_spec rootTestAt18 r (by omega) (by omega)
  exact upto_spec rootTestAt20 r (by omega) (by omega)

end TLS09.J15
