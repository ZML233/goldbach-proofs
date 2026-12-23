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
lemma rootTestAt86 : upto rootTest 4 86 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt90 : upto rootTest 4 90 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt94 : upto rootTest 4 94 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt98 : upto rootTest 4 98 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt102 : upto rootTest 5 102 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt107 : upto rootTest 5 107 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt112 : upto rootTest 6 112 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt118 : upto rootTest 6 118 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt124 : upto rootTest 6 124 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt130 : upto rootTest 7 130 = true := by decide +kernel

lemma dense3 {r : ℕ} (h1 : 86 ≤ r) (h2 : r < 137) : rootTest r = true := by
  by_cases h89 : r < 90
  · exact upto_spec rootTestAt86 r (by omega) (by omega)
  by_cases h93 : r < 94
  · exact upto_spec rootTestAt90 r (by omega) (by omega)
  by_cases h97 : r < 98
  · exact upto_spec rootTestAt94 r (by omega) (by omega)
  by_cases h101 : r < 102
  · exact upto_spec rootTestAt98 r (by omega) (by omega)
  by_cases h105 : r < 107
  · exact upto_spec rootTestAt102 r (by omega) (by omega)
  by_cases h110 : r < 112
  · exact upto_spec rootTestAt107 r (by omega) (by omega)
  by_cases h115 : r < 118
  · exact upto_spec rootTestAt112 r (by omega) (by omega)
  by_cases h121 : r < 124
  · exact upto_spec rootTestAt118 r (by omega) (by omega)
  by_cases h127 : r < 130
  · exact upto_spec rootTestAt124 r (by omega) (by omega)
  exact upto_spec rootTestAt130 r (by omega) (by omega)

end TLS09.J15
