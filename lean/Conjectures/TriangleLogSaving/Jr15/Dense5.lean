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
lemma rootTestAt311 : upto rootTest 18 311 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt329 : upto rootTest 13 329 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt342 : upto rootTest 16 342 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt358 : upto rootTest 16 358 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt374 : upto rootTest 20 374 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt394 : upto rootTest 13 394 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt407 : upto rootTest 15 407 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt422 : upto rootTest 15 422 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt437 : upto rootTest 22 437 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt459 : upto rootTest 14 459 = true := by decide +kernel

lemma dense5 {r : ℕ} (h1 : 311 ≤ r) (h2 : r < 473) : rootTest r = true := by
  by_cases h314 : r < 329
  · exact upto_spec rootTestAt311 r (by omega) (by omega)
  by_cases h332 : r < 342
  · exact upto_spec rootTestAt329 r (by omega) (by omega)
  by_cases h345 : r < 358
  · exact upto_spec rootTestAt342 r (by omega) (by omega)
  by_cases h361 : r < 374
  · exact upto_spec rootTestAt358 r (by omega) (by omega)
  by_cases h377 : r < 394
  · exact upto_spec rootTestAt374 r (by omega) (by omega)
  by_cases h397 : r < 407
  · exact upto_spec rootTestAt394 r (by omega) (by omega)
  by_cases h410 : r < 422
  · exact upto_spec rootTestAt407 r (by omega) (by omega)
  by_cases h425 : r < 437
  · exact upto_spec rootTestAt422 r (by omega) (by omega)
  by_cases h440 : r < 459
  · exact upto_spec rootTestAt437 r (by omega) (by omega)
  exact upto_spec rootTestAt459 r (by omega) (by omega)

end TLS09.J15
