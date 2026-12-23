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
lemma rootTestAt1487 : upto rootTest 43 1487 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1530 : upto rootTest 51 1530 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1581 : upto rootTest 52 1581 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1633 : upto rootTest 53 1633 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1686 : upto rootTest 48 1686 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1734 : upto rootTest 64 1734 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1798 : upto rootTest 63 1798 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1861 : upto rootTest 65 1861 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1926 : upto rootTest 40 1926 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt1966 : upto rootTest 71 1966 = true := by decide +kernel

lemma dense10 {r : ℕ} (h1 : 1487 ≤ r) (h2 : r < 2037) : rootTest r = true := by
  by_cases h1490 : r < 1530
  · exact upto_spec rootTestAt1487 r (by omega) (by omega)
  by_cases h1533 : r < 1581
  · exact upto_spec rootTestAt1530 r (by omega) (by omega)
  by_cases h1584 : r < 1633
  · exact upto_spec rootTestAt1581 r (by omega) (by omega)
  by_cases h1636 : r < 1686
  · exact upto_spec rootTestAt1633 r (by omega) (by omega)
  by_cases h1689 : r < 1734
  · exact upto_spec rootTestAt1686 r (by omega) (by omega)
  by_cases h1737 : r < 1798
  · exact upto_spec rootTestAt1734 r (by omega) (by omega)
  by_cases h1801 : r < 1861
  · exact upto_spec rootTestAt1798 r (by omega) (by omega)
  by_cases h1864 : r < 1926
  · exact upto_spec rootTestAt1861 r (by omega) (by omega)
  by_cases h1929 : r < 1966
  · exact upto_spec rootTestAt1926 r (by omega) (by omega)
  exact upto_spec rootTestAt1966 r (by omega) (by omega)

end TLS09.J15
