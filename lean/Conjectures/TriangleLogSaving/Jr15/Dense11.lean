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
lemma rootTestAt2037 : upto rootTest 96 2037 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt2133 : upto rootTest 118 2133 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt2251 : upto rootTest 128 2251 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt2379 : upto rootTest 70 2379 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt2449 : upto rootTest 257 2449 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt2706 : upto rootTest 135 2706 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt2841 : upto rootTest 121 2841 = true := by decide +kernel

lemma dense11 {r : ℕ} (h1 : 2037 ≤ r) (h2 : r < 2962) : rootTest r = true := by
  by_cases h2040 : r < 2133
  · exact upto_spec rootTestAt2037 r (by omega) (by omega)
  by_cases h2136 : r < 2251
  · exact upto_spec rootTestAt2133 r (by omega) (by omega)
  by_cases h2254 : r < 2379
  · exact upto_spec rootTestAt2251 r (by omega) (by omega)
  by_cases h2382 : r < 2449
  · exact upto_spec rootTestAt2379 r (by omega) (by omega)
  by_cases h2452 : r < 2706
  · exact upto_spec rootTestAt2449 r (by omega) (by omega)
  by_cases h2709 : r < 2841
  · exact upto_spec rootTestAt2706 r (by omega) (by omega)
  exact upto_spec rootTestAt2841 r (by omega) (by omega)

end TLS09.J15
