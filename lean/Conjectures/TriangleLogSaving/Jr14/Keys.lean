import Conjectures.TriangleLogSaving.Jr14.Bits0
import Conjectures.TriangleLogSaving.Jr14.Bits1
import Conjectures.TriangleLogSaving.Jr14.Bits2
import Conjectures.TriangleLogSaving.Jr14.Bits3
import Conjectures.TriangleLogSaving.Jr14.Bits4
import Conjectures.TriangleLogSaving.Jr14.Bits5
import Conjectures.TriangleLogSaving.Jr14.Bits6
import Conjectures.TriangleLogSaving.Jr14.Bits7

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS14
open Finset

def key (i : ℕ) : ℕ × ℕ :=
  if i < 160 then key0 (i - 0) else
  if i < 320 then key1 (i - 160) else
  if i < 480 then key2 (i - 320) else
  if i < 640 then key3 (i - 480) else
  if i < 800 then key4 (i - 640) else
  if i < 960 then key5 (i - 800) else
  if i < 1120 then key6 (i - 960) else
  key7 (i - 1120)

end TLS14
