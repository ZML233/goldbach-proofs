import Conjectures.TriangleLogSaving.Je09.LightCheck0
import Conjectures.TriangleLogSaving.Je09.LightCheck1
import Conjectures.TriangleLogSaving.Je09.LightCheck2
import Conjectures.TriangleLogSaving.Je09.LightCheck3
import Conjectures.TriangleLogSaving.Je09.LightCheck4
import Conjectures.TriangleLogSaving.Je09.LightCheck5
import Conjectures.TriangleLogSaving.Je09.LightCheck6
import Conjectures.TriangleLogSaving.Je09.LightCheck7
import Conjectures.TriangleLogSaving.Je09.LightCheck8
import Conjectures.TriangleLogSaving.Je09.LightCheck9
import Conjectures.TriangleLogSaving.Je09.LightCheck10

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS09
open Finset

lemma safeRowPass : Checked safeRow 0 140 :=
  (Checked.merge (Checked.merge (Checked.merge LightCheck0Pass LightCheck1Pass) (Checked.merge LightCheck2Pass (Checked.merge LightCheck3Pass LightCheck4Pass))) (Checked.merge (Checked.merge LightCheck5Pass (Checked.merge LightCheck6Pass LightCheck7Pass)) (Checked.merge LightCheck8Pass (Checked.merge LightCheck9Pass LightCheck10Pass))))

end TLS09
