import Conjectures.TriangleLogSaving.Jr16.Dense0
import Conjectures.TriangleLogSaving.Jr16.Dense1
import Conjectures.TriangleLogSaving.Jr16.Dense2
import Conjectures.TriangleLogSaving.Jr16.Dense3
import Conjectures.TriangleLogSaving.Jr16.Dense4
import Conjectures.TriangleLogSaving.Jr16.Dense5
import Conjectures.TriangleLogSaving.Jr16.Dense6
import Conjectures.TriangleLogSaving.Jr16.Dense7
import Conjectures.TriangleLogSaving.Jr16.Dense8
import Conjectures.TriangleLogSaving.Jr16.Dense9
import Conjectures.TriangleLogSaving.Jr16.Dense10
import Conjectures.TriangleLogSaving.Jr16.Dense11
import Conjectures.TriangleLogSaving.Jr16.Dense12
import Conjectures.TriangleLogSaving.Jr16.Dense13

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

lemma rootAllPass : Checked rootAll 0 1131 :=
  (Checked.merge (Checked.merge (Checked.merge Dense0Pass (Checked.merge Dense1Pass Dense2Pass)) (Checked.merge (Checked.merge Dense3Pass Dense4Pass) (Checked.merge Dense5Pass Dense6Pass))) (Checked.merge (Checked.merge Dense7Pass (Checked.merge Dense8Pass Dense9Pass)) (Checked.merge (Checked.merge Dense10Pass Dense11Pass) (Checked.merge Dense12Pass Dense13Pass))))

lemma rootTestPass : Checked rootTest 0 1131 := rootAllPass

end TLS09.J16
