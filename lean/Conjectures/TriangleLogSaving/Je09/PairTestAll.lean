import Conjectures.TriangleLogSaving.Je09.PairTest0
import Conjectures.TriangleLogSaving.Je09.PairTest1
import Conjectures.TriangleLogSaving.Je09.PairTest2
import Conjectures.TriangleLogSaving.Je09.PairTest3
import Conjectures.TriangleLogSaving.Je09.PairTest4
import Conjectures.TriangleLogSaving.Je09.PairTest5
import Conjectures.TriangleLogSaving.Je09.PairTest6
import Conjectures.TriangleLogSaving.Je09.PairTest7
import Conjectures.TriangleLogSaving.Je09.PairTest8

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS09
open Finset

lemma pairRowPass : Checked pairRow 0 140 :=
  (Checked.merge (Checked.merge (Checked.merge PairTest0Pass PairTest1Pass) (Checked.merge PairTest2Pass PairTest3Pass)) (Checked.merge (Checked.merge PairTest4Pass PairTest5Pass) (Checked.merge PairTest6Pass (Checked.merge PairTest7Pass PairTest8Pass))))

end TLS09
