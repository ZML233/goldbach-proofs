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
lemma rootTestAt22 : upto rootTest 2 22 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt24 : upto rootTest 2 24 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt26 : upto rootTest 2 26 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt28 : upto rootTest 3 28 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt31 : upto rootTest 2 31 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt33 : upto rootTest 2 33 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt35 : upto rootTest 3 35 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt38 : upto rootTest 3 38 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt41 : upto rootTest 2 41 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt43 : upto rootTest 3 43 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt46 : upto rootTest 2 46 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt48 : upto rootTest 2 48 = true := by decide +kernel

lemma dense1 {r : ℕ} (h1 : 22 ≤ r) (h2 : r < 50) : rootTest r = true := by
  by_cases h25 : r < 24
  · exact upto_spec rootTestAt22 r (by omega) (by omega)
  by_cases h27 : r < 26
  · exact upto_spec rootTestAt24 r (by omega) (by omega)
  by_cases h29 : r < 28
  · exact upto_spec rootTestAt26 r (by omega) (by omega)
  by_cases h31 : r < 31
  · exact upto_spec rootTestAt28 r (by omega) (by omega)
  by_cases h34 : r < 33
  · exact upto_spec rootTestAt31 r (by omega) (by omega)
  by_cases h36 : r < 35
  · exact upto_spec rootTestAt33 r (by omega) (by omega)
  by_cases h38 : r < 38
  · exact upto_spec rootTestAt35 r (by omega) (by omega)
  by_cases h41 : r < 41
  · exact upto_spec rootTestAt38 r (by omega) (by omega)
  by_cases h44 : r < 43
  · exact upto_spec rootTestAt41 r (by omega) (by omega)
  by_cases h46 : r < 46
  · exact upto_spec rootTestAt43 r (by omega) (by omega)
  by_cases h49 : r < 48
  · exact upto_spec rootTestAt46 r (by omega) (by omega)
  exact upto_spec rootTestAt48 r (by omega) (by omega)

end TLS09.J15
