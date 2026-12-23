import Conjectures.TriangleLogSaving.Jr16.Potential
import Conjectures.TriangleLogSaving.Jr16.Chain
import Conjectures.TriangleLogSaving.Je09.FourSpace

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset
open Puncture (V normal)

def X (n v : V) : ℤ := n 0 * v 0 + n 1 * v 1 + n 2 * v 2
def Y (n v : V) : ℤ := n 3 * v 3
def Avoid (a b c r : ℕ) : Prop := r ≠ a ∧ r ≠ b ∧ r ≠ c
instance (a b c r : ℕ) : Decidable (Avoid a b c r) := by unfold Avoid; infer_instance
def bv (i r : ℕ) (u : Bool) : V := if u then tvec i r + tvec i (par r) else tvec i r

end TLS09.J16
