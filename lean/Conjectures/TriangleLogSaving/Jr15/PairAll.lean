import Conjectures.TriangleLogSaving.Jr15.PairTestAll

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

lemma pair_support {p x y : ℕ} (hp : p < 287) (hx : x ∈ R p) (hy : y ∈ R p)
    (hne : x ≠ y) (e : ℕ) : PairCert x y e := by
  obtain ⟨H,h⟩ := pairRowPass hp
  exact pairRow_ok (parent_valid hp) h hx hy hne e

end TLS09.J15
