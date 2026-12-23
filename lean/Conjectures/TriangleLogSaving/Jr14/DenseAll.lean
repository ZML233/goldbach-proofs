import Conjectures.TriangleLogSaving.Jr14.Dense0
import Conjectures.TriangleLogSaving.Jr14.Dense1
import Conjectures.TriangleLogSaving.Jr14.Dense2
import Conjectures.TriangleLogSaving.Jr14.Dense3
import Conjectures.TriangleLogSaving.Jr14.Dense4
import Conjectures.TriangleLogSaving.Jr14.Dense5
import Conjectures.TriangleLogSaving.Jr14.Dense6
import Conjectures.TriangleLogSaving.Jr14.Dense7
import Conjectures.TriangleLogSaving.Jr14.Dense8

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

lemma rootTestPass : Checked rootTest 0 1133 :=
  (Checked.merge (Checked.merge (Checked.merge Dense0Pass Dense1Pass) (Checked.merge Dense2Pass Dense3Pass)) (Checked.merge (Checked.merge Dense4Pass Dense5Pass) (Checked.merge Dense6Pass (Checked.merge Dense7Pass Dense8Pass))))

end TLS14
