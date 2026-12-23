import Conjectures.TriangleLogSaving.Jr15.LightCheckAll
import Conjectures.TriangleLogSaving.Jr15.SpecCheck
import Conjectures.TriangleLogSaving.Jr15.BlankCheck

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

/- What remains of a light set that is not refuted by a clash. -/
def Rest (p q : ℕ) (A : Finset ℕ) (e : ℕ) : Prop :=
  Disjoint (R p) (R q) ∧
    (Solo (R p) (R q) A e ∨ (mate p = q ∧ Shape (nook p) A) ∨ (mate q = p ∧ Shape (nook q) A))

lemma Rest.symm {p q : ℕ} {A : Finset ℕ} {e : ℕ} (h : Rest q p A e) : Rest p q A e := by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with ⟨i,h1,h2,h3,h4⟩|h|h
  · exact .inl ⟨i,h1,h2,h3,h4.symm⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)

lemma special_box {p : ℕ} (hp : p < 287) {A : Finset ℕ} (ha : A ⊆ R p ∪ R (mate p))
    (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ priv, R i ∩ (R p ∪ R (mate p)) = {x} → i = e) :
    Clash (R p ∪ R (mate p)) A e ∨ Rest p (mate p) A e := by
  obtain ⟨h1,h2,h3⟩ := specRow_ok (specRowPass p (Nat.zero_le p) hp)
  rcases specScreen_ok hp h1 h3 ha hc e light with h|h|h
  · exact .inr ⟨h2,.inr (.inl ⟨rfl,h⟩)⟩
  · exact .inl h
  · exact .inr ⟨h2,.inl h⟩

lemma inside_box {p q : ℕ} (hp : p < 287) (hq : q < 287) (hpq : p ≤ q)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ priv, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e ∨ Rest p q A e := by
  have h := allL_iff.mp (safeRowPass p (Nat.zero_le p) hp) q (List.mem_range.mpr hq)
  have h := (cond_or.mp h).resolve_left fun h' => (Nat.le_of_ble_eq_true h').not_gt (by omega)
  rcases cond_or.mp h with h|h
  · obtain rfl := beq_iff.mp h
    exact special_box hp ha hc e light
  rcases cond_or.mp h with h|h
  · obtain rfl := beq_iff.mp h
    rw [union_comm] at ha light ⊢
    exact (special_box hq ha hc e light).imp_right Rest.symm
  · exact .inl (screen_ok hp hq h ha hc e light)

lemma clash {p q : ℕ} (hp : p < 287) (hq : q < 287)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ priv, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e ∨ Rest p q A e := by
  rcases le_total p q with h|h
  · exact inside_box hp hq h ha hc e light
  rw [union_comm] at ha light ⊢
  exact (inside_box hq hp h ha hc e light).imp_right Rest.symm

lemma blank_ok {p q r x : ℕ} (h : blank p q r = true) (h1 : x ∈ R r) : x ∉ R p ∪ R q :=
  fun h2 => land_zero h ((bit _ _).mpr h1) ((both_bit p q x).mpr h2)

lemma vacancy {p q : ℕ} (hp : p < 287) (hq : q < 287) (e : ℕ) :
    ∃ r, 5 ≤ r ∧ r < 287 ∧ r ≠ e ∧ Disjoint (R r) (R p ∪ R q) := by
  wlog hpq : p ≤ q generalizing p q
  · rw [union_comm]
    exact this hq hp (by omega)
  have h := allL_iff.mp (safeGapPass p (Nat.zero_le p) hp) q (List.mem_range.mpr hq)
  have h := (cond_or.mp h).resolve_left fun h' => (Nat.le_of_ble_eq_true h').not_gt (by omega)
  obtain ⟨a,ha,h1⟩ := anyL_iff.mp h
  obtain ⟨h2,h3⟩ := cond_and.mp h1
  obtain ⟨b,hb,h4⟩ := anyL_iff.mp h3
  obtain ⟨h5,h6⟩ := cond_and.mp h4
  have small {r : ℕ} (hr : r ∈ [5,6,7,8,9,10,11,12,13,14,15,16]) : 5 ≤ r ∧ r < 287 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  by_cases he : a = e
  · exact ⟨b,(small hb).1,(small hb).2,fun h' => ne_iff.mp h5 (he.trans h'.symm),
      disjoint_left.mpr fun _ hx => blank_ok h6 hx⟩
  · exact ⟨a,(small ha).1,(small ha).2,he,disjoint_left.mpr fun _ hx => blank_ok h2 hx⟩

end TLS09.J15
