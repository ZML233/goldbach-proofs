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
lemma rootTestAt870 : upto rootTest 23 870 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt893 : upto rootTest 31 893 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt924 : upto rootTest 24 924 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt948 : upto rootTest 22 948 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt970 : upto rootTest 26 970 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt996 : upto rootTest 24 996 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1020 : upto rootTest 33 1020 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1053 : upto rootTest 27 1053 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1080 : upto rootTest 31 1080 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1111 : upto rootTest 25 1111 = true := by decide +kernel

lemma dense8 {r : ℕ} (h1 : 870 ≤ r) (h2 : r < 1136) : rootTest r = true := by
  by_cases h873 : r < 893
  · exact upto_spec rootTestAt870 r (by omega) (by omega)
  by_cases h896 : r < 924
  · exact upto_spec rootTestAt893 r (by omega) (by omega)
  by_cases h927 : r < 948
  · exact upto_spec rootTestAt924 r (by omega) (by omega)
  by_cases h951 : r < 970
  · exact upto_spec rootTestAt948 r (by omega) (by omega)
  by_cases h973 : r < 996
  · exact upto_spec rootTestAt970 r (by omega) (by omega)
  by_cases h999 : r < 1020
  · exact upto_spec rootTestAt996 r (by omega) (by omega)
  by_cases h1023 : r < 1053
  · exact upto_spec rootTestAt1020 r (by omega) (by omega)
  by_cases h1056 : r < 1080
  · exact upto_spec rootTestAt1053 r (by omega) (by omega)
  by_cases h1083 : r < 1111
  · exact upto_spec rootTestAt1080 r (by omega) (by omega)
  exact upto_spec rootTestAt1111 r (by omega) (by omega)

end TLS09.J15
