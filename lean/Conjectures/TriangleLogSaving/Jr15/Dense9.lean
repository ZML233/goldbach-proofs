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
lemma rootTestAt1136 : upto rootTest 31 1136 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1167 : upto rootTest 27 1167 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1194 : upto rootTest 20 1194 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1214 : upto rootTest 36 1214 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1250 : upto rootTest 28 1250 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1278 : upto rootTest 39 1278 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1317 : upto rootTest 40 1317 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1357 : upto rootTest 38 1357 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1395 : upto rootTest 49 1395 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1444 : upto rootTest 43 1444 = true := by decide +kernel

lemma dense9 {r : ℕ} (h1 : 1136 ≤ r) (h2 : r < 1487) : rootTest r = true := by
  by_cases h1139 : r < 1167
  · exact upto_spec rootTestAt1136 r (by omega) (by omega)
  by_cases h1170 : r < 1194
  · exact upto_spec rootTestAt1167 r (by omega) (by omega)
  by_cases h1197 : r < 1214
  · exact upto_spec rootTestAt1194 r (by omega) (by omega)
  by_cases h1217 : r < 1250
  · exact upto_spec rootTestAt1214 r (by omega) (by omega)
  by_cases h1253 : r < 1278
  · exact upto_spec rootTestAt1250 r (by omega) (by omega)
  by_cases h1281 : r < 1317
  · exact upto_spec rootTestAt1278 r (by omega) (by omega)
  by_cases h1320 : r < 1357
  · exact upto_spec rootTestAt1317 r (by omega) (by omega)
  by_cases h1360 : r < 1395
  · exact upto_spec rootTestAt1357 r (by omega) (by omega)
  by_cases h1398 : r < 1444
  · exact upto_spec rootTestAt1395 r (by omega) (by omega)
  exact upto_spec rootTestAt1444 r (by omega) (by omega)

end TLS09.J15
