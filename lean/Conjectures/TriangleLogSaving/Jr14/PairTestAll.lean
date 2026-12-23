import Conjectures.TriangleLogSaving.Jr14.PairTest0
import Conjectures.TriangleLogSaving.Jr14.PairTest1
import Conjectures.TriangleLogSaving.Jr14.PairTest2
import Conjectures.TriangleLogSaving.Jr14.PairTest3
import Conjectures.TriangleLogSaving.Jr14.PairTest4
import Conjectures.TriangleLogSaving.Jr14.PairTest5
import Conjectures.TriangleLogSaving.Jr14.PairTest6
import Conjectures.TriangleLogSaving.Jr14.PairTest7
import Conjectures.TriangleLogSaving.Jr14.PairTest8

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

lemma pairRowPass : Checked pairRow 0 140 :=
  (Checked.merge (Checked.merge (Checked.merge PairTest0Pass PairTest1Pass) (Checked.merge PairTest2Pass PairTest3Pass)) (Checked.merge (Checked.merge PairTest4Pass PairTest5Pass) (Checked.merge PairTest6Pass (Checked.merge PairTest7Pass PairTest8Pass))))

end TLS14
