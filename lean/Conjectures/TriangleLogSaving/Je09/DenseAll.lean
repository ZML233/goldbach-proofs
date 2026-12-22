import Conjectures.TriangleLogSaving.Je09.Dense0
import Conjectures.TriangleLogSaving.Je09.Dense1
import Conjectures.TriangleLogSaving.Je09.Dense2
import Conjectures.TriangleLogSaving.Je09.Dense3
import Conjectures.TriangleLogSaving.Je09.Dense4
import Conjectures.TriangleLogSaving.Je09.Dense5
import Conjectures.TriangleLogSaving.Je09.Dense6
import Conjectures.TriangleLogSaving.Je09.Dense7
import Conjectures.TriangleLogSaving.Je09.Dense8

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS09
open Finset

lemma rootTestPass : Checked rootTest 0 1131 :=
  (Checked.merge (Checked.merge (Checked.merge Dense0Pass Dense1Pass) (Checked.merge Dense2Pass Dense3Pass)) (Checked.merge (Checked.merge Dense4Pass Dense5Pass) (Checked.merge Dense6Pass (Checked.merge Dense7Pass Dense8Pass))))

end TLS09
