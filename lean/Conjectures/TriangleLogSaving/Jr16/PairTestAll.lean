import Conjectures.TriangleLogSaving.Jr16.PairTest0
import Conjectures.TriangleLogSaving.Jr16.PairTest1
import Conjectures.TriangleLogSaving.Jr16.PairTest2
import Conjectures.TriangleLogSaving.Jr16.PairTest3
import Conjectures.TriangleLogSaving.Jr16.PairTest4

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

lemma locRowPass : Checked locRow 0 140 :=
  (Checked.merge (Checked.merge PairTest0Pass PairTest1Pass) (Checked.merge PairTest2Pass (Checked.merge PairTest3Pass PairTest4Pass)))

end TLS09.J16
