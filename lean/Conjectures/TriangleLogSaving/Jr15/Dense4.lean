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
lemma rootTestAt137 : upto rootTest 7 137 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt144 : upto rootTest 7 144 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt151 : upto rootTest 9 151 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt160 : upto rootTest 9 160 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt169 : upto rootTest 11 169 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt180 : upto rootTest 12 180 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt192 : upto rootTest 17 192 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt209 : upto rootTest 28 209 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt237 : upto rootTest 58 237 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt295 : upto rootTest 16 295 = true := by decide +kernel

lemma dense4 {r : ℕ} (h1 : 137 ≤ r) (h2 : r < 311) : rootTest r = true := by
  by_cases h140 : r < 144
  · exact upto_spec rootTestAt137 r (by omega) (by omega)
  by_cases h147 : r < 151
  · exact upto_spec rootTestAt144 r (by omega) (by omega)
  by_cases h154 : r < 160
  · exact upto_spec rootTestAt151 r (by omega) (by omega)
  by_cases h163 : r < 169
  · exact upto_spec rootTestAt160 r (by omega) (by omega)
  by_cases h172 : r < 180
  · exact upto_spec rootTestAt169 r (by omega) (by omega)
  by_cases h183 : r < 192
  · exact upto_spec rootTestAt180 r (by omega) (by omega)
  by_cases h195 : r < 209
  · exact upto_spec rootTestAt192 r (by omega) (by omega)
  by_cases h212 : r < 237
  · exact upto_spec rootTestAt209 r (by omega) (by omega)
  by_cases h240 : r < 295
  · exact upto_spec rootTestAt237 r (by omega) (by omega)
  exact upto_spec rootTestAt295 r (by omega) (by omega)

end TLS09.J15
