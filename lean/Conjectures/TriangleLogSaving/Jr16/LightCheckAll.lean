import Conjectures.TriangleLogSaving.Jr16.LightCheck0
import Conjectures.TriangleLogSaving.Jr16.LightCheck1
import Conjectures.TriangleLogSaving.Jr16.LightCheck2
import Conjectures.TriangleLogSaving.Jr16.LightCheck3
import Conjectures.TriangleLogSaving.Jr16.LightCheck4
import Conjectures.TriangleLogSaving.Jr16.LightCheck5
import Conjectures.TriangleLogSaving.Jr16.LightCheck6
import Conjectures.TriangleLogSaving.Jr16.LightCheck7
import Conjectures.TriangleLogSaving.Jr16.LightCheck8
import Conjectures.TriangleLogSaving.Jr16.LightCheck9
import Conjectures.TriangleLogSaving.Jr16.LightCheck10

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

lemma safeRowPass : Checked safeRow 0 140 :=
  (Checked.merge (Checked.merge (Checked.merge LightCheck0Pass LightCheck1Pass) (Checked.merge LightCheck2Pass (Checked.merge LightCheck3Pass LightCheck4Pass))) (Checked.merge (Checked.merge LightCheck5Pass (Checked.merge LightCheck6Pass LightCheck7Pass)) (Checked.merge LightCheck8Pass (Checked.merge LightCheck9Pass LightCheck10Pass))))

end TLS09.J16
