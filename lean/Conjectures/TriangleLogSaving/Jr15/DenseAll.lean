import Conjectures.TriangleLogSaving.Jr15.Dense0
import Conjectures.TriangleLogSaving.Jr15.Dense1
import Conjectures.TriangleLogSaving.Jr15.Dense2
import Conjectures.TriangleLogSaving.Jr15.Dense3
import Conjectures.TriangleLogSaving.Jr15.Dense4
import Conjectures.TriangleLogSaving.Jr15.Dense5
import Conjectures.TriangleLogSaving.Jr15.Dense6
import Conjectures.TriangleLogSaving.Jr15.Dense7
import Conjectures.TriangleLogSaving.Jr15.Dense8
import Conjectures.TriangleLogSaving.Jr15.Dense9
import Conjectures.TriangleLogSaving.Jr15.Dense10
import Conjectures.TriangleLogSaving.Jr15.Dense11

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15

lemma rootTest_all {r : ℕ} (hr : r < 2962) : rootTest r = true := by
  by_cases h0 : r < 22
  · exact dense0 (by omega) (by omega)
  by_cases h1 : r < 50
  · exact dense1 (by omega) (by omega)
  by_cases h2 : r < 86
  · exact dense2 (by omega) (by omega)
  by_cases h3 : r < 137
  · exact dense3 (by omega) (by omega)
  by_cases h4 : r < 311
  · exact dense4 (by omega) (by omega)
  by_cases h5 : r < 473
  · exact dense5 (by omega) (by omega)
  by_cases h6 : r < 664
  · exact dense6 (by omega) (by omega)
  by_cases h7 : r < 870
  · exact dense7 (by omega) (by omega)
  by_cases h8 : r < 1136
  · exact dense8 (by omega) (by omega)
  by_cases h9 : r < 1487
  · exact dense9 (by omega) (by omega)
  by_cases h10 : r < 2037
  · exact dense10 (by omega) (by omega)
  exact dense11 (by omega) (by omega)

end TLS09.J15
