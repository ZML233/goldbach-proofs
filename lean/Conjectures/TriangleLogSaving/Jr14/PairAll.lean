import Conjectures.TriangleLogSaving.Jr14.PairTestAll

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS14
open Finset

lemma pair_support {p x y : ℕ} (hp : p < 140) (hx : x ∈ R p) (hy : y ∈ R p)
    (hne : x ≠ y) (e : ℕ) : PairCert x y e := by
  have aux {a b : ℕ} (ha : a ∈ R p) (hb : b ∈ R p) (hlt : a < b) : PairCert a b e := by
    have h := List.all_eq_true.mp (pairRowPass p (Nat.zero_le p) hp) a (List.mem_toFinset.mp ha)
    have h' := List.all_eq_true.mp h b (List.mem_toFinset.mp hb)
    exact verify_cert ((Bool.or_eq_true_iff.mp h').resolve_left (by simpa using hlt)) _
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux hx hy h
  have h' := aux hy hx h
  constructor
  · simpa only [Single,pair_comm (a:=x) (b:=y)] using h'.localize
  · simpa only [Single,pair_comm (a:=x) (b:=y)] using h'.restrict

end TLS14
