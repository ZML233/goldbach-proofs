import Conjectures.TriangleLogSaving.Jr16.PairTestAll
import Conjectures.TriangleLogSaving.Je09.PairAll

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

lemma pair_support {p x y : ℕ} (hp : p < 140) (hx : x ∈ R p) (hy : y ∈ R p)
    (hne : x ≠ y) (e : ℕ) : PairCert x y e := by
  have aux {a b : ℕ} (ha : a ∈ R p) (hb : b ∈ R p) (hlt : a < b) : PairCert a b e := by
    have h := List.all_eq_true.mp (locRowPass p (Nat.zero_le p) hp) a (List.mem_toFinset.mp ha)
    have h' := List.all_eq_true.mp h b (List.mem_toFinset.mp hb)
    have hn : ¬ Nat.ble b a = true := fun hh => (Nat.le_of_ble_eq_true hh).not_gt hlt
    exact ⟨loc_cert ((Bool.or_eq_true_iff.mp h').resolve_left hn) e,
      (TLS09.pair_support hp ha hb hlt.ne e).restrict⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux hx hy h
  have h' := aux hy hx h
  constructor
  · simpa only [Single,pair_comm (a:=x) (b:=y)] using h'.localize
  · simpa only [Single,pair_comm (a:=x) (b:=y)] using h'.restrict

end TLS09.J16
