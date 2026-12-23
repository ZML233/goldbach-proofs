import Conjectures.TriangleLogSaving.Jr16.BitsB0
import Conjectures.TriangleLogSaving.Jr16.BitsB1
import Conjectures.TriangleLogSaving.Jr16.BitsB2
import Conjectures.TriangleLogSaving.Jr16.BitsB3
import Conjectures.TriangleLogSaving.Jr16.BitsB4
import Conjectures.TriangleLogSaving.Jr16.BitsB5
import Conjectures.TriangleLogSaving.Jr16.BitsB6
import Conjectures.TriangleLogSaving.Jr16.BitsB7

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16

/- Inverse incidence keys of the B tile, whose input rows are 3, 70, 84 and 98. -/
def keyB (i : ℕ) : ℕ × ℕ :=
  if i < 160 then keyB0 (i - 0) else
  if i < 320 then keyB1 (i - 160) else
  if i < 480 then keyB2 (i - 320) else
  if i < 640 then keyB3 (i - 480) else
  if i < 800 then keyB4 (i - 640) else
  if i < 960 then keyB5 (i - 800) else
  if i < 1120 then keyB6 (i - 960) else
  keyB7 (i - 1120)

end TLS09.J16
