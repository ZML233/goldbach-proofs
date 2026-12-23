import Conjectures.TriangleLogSaving.Jr15.PairTest0
import Conjectures.TriangleLogSaving.Jr15.PairTest1
import Conjectures.TriangleLogSaving.Jr15.PairTest2
import Conjectures.TriangleLogSaving.Jr15.PairTest3
import Conjectures.TriangleLogSaving.Jr15.PairTest4
import Conjectures.TriangleLogSaving.Jr15.PairTest5
import Conjectures.TriangleLogSaving.Jr15.PairTest6
import Conjectures.TriangleLogSaving.Jr15.PairTest7
import Conjectures.TriangleLogSaving.Jr15.PairTest8

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

lemma pairRowPass {p : ℕ} (hp : p < 287) : ∃ H, pairRow H p = true := by
  by_cases h0 : p < 32
  · exact PairTest0Pass (by omega) h0
  by_cases h1 : p < 64
  · exact PairTest1Pass (by omega) h1
  by_cases h2 : p < 96
  · exact PairTest2Pass (by omega) h2
  by_cases h3 : p < 128
  · exact PairTest3Pass (by omega) h3
  by_cases h4 : p < 160
  · exact PairTest4Pass (by omega) h4
  by_cases h5 : p < 192
  · exact PairTest5Pass (by omega) h5
  by_cases h6 : p < 224
  · exact PairTest6Pass (by omega) h6
  by_cases h7 : p < 256
  · exact PairTest7Pass (by omega) h7
  exact PairTest8Pass (by omega) hp

end TLS09.J15
