import Conjectures.TriangleLogSaving.Je09.BlankCheck0

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS09
open Finset

lemma safeGapPass : Checked safeGap 0 140 :=
  BlankCheck0Pass

end TLS09
