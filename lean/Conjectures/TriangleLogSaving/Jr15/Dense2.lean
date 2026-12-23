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
lemma rootTestAt50 : upto rootTest 3 50 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt53 : upto rootTest 2 53 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt55 : upto rootTest 3 55 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt58 : upto rootTest 3 58 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt61 : upto rootTest 3 61 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt64 : upto rootTest 3 64 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt67 : upto rootTest 3 67 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt70 : upto rootTest 4 70 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt74 : upto rootTest 4 74 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt78 : upto rootTest 4 78 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt82 : upto rootTest 4 82 = true := by decide +kernel

lemma dense2 {r : ℕ} (h1 : 50 ≤ r) (h2 : r < 86) : rootTest r = true := by
  by_cases h53 : r < 53
  · exact upto_spec rootTestAt50 r (by omega) (by omega)
  by_cases h56 : r < 55
  · exact upto_spec rootTestAt53 r (by omega) (by omega)
  by_cases h58 : r < 58
  · exact upto_spec rootTestAt55 r (by omega) (by omega)
  by_cases h61 : r < 61
  · exact upto_spec rootTestAt58 r (by omega) (by omega)
  by_cases h64 : r < 64
  · exact upto_spec rootTestAt61 r (by omega) (by omega)
  by_cases h67 : r < 67
  · exact upto_spec rootTestAt64 r (by omega) (by omega)
  by_cases h70 : r < 70
  · exact upto_spec rootTestAt67 r (by omega) (by omega)
  by_cases h73 : r < 74
  · exact upto_spec rootTestAt70 r (by omega) (by omega)
  by_cases h77 : r < 78
  · exact upto_spec rootTestAt74 r (by omega) (by omega)
  by_cases h81 : r < 82
  · exact upto_spec rootTestAt78 r (by omega) (by omega)
  exact upto_spec rootTestAt82 r (by omega) (by omega)

end TLS09.J15
