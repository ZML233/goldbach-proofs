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
lemma rootTestAt664 : upto rootTest 17 664 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt681 : upto rootTest 19 681 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt700 : upto rootTest 21 700 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt721 : upto rootTest 18 721 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt739 : upto rootTest 19 739 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt758 : upto rootTest 26 758 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt784 : upto rootTest 20 784 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt804 : upto rootTest 21 804 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt825 : upto rootTest 26 825 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma rootTestAt851 : upto rootTest 19 851 = true := by decide +kernel

lemma dense7 {r : ℕ} (h1 : 664 ≤ r) (h2 : r < 870) : rootTest r = true := by
  by_cases h667 : r < 681
  · exact upto_spec rootTestAt664 r (by omega) (by omega)
  by_cases h684 : r < 700
  · exact upto_spec rootTestAt681 r (by omega) (by omega)
  by_cases h703 : r < 721
  · exact upto_spec rootTestAt700 r (by omega) (by omega)
  by_cases h724 : r < 739
  · exact upto_spec rootTestAt721 r (by omega) (by omega)
  by_cases h742 : r < 758
  · exact upto_spec rootTestAt739 r (by omega) (by omega)
  by_cases h761 : r < 784
  · exact upto_spec rootTestAt758 r (by omega) (by omega)
  by_cases h787 : r < 804
  · exact upto_spec rootTestAt784 r (by omega) (by omega)
  by_cases h807 : r < 825
  · exact upto_spec rootTestAt804 r (by omega) (by omega)
  by_cases h828 : r < 851
  · exact upto_spec rootTestAt825 r (by omega) (by omega)
  exact upto_spec rootTestAt851 r (by omega) (by omega)

end TLS09.J15
