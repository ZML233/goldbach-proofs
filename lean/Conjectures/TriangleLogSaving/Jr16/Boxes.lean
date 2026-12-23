import Conjectures.TriangleLogSaving.Jr16.LightCheckAll
import Conjectures.TriangleLogSaving.Je09.BlankCheckAll

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

lemma inside_box {p q : ℕ} (hp : p < 140) (hq : q < 140) (hpq : p ≤ q)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ priv, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e := by
  have h := List.all_eq_true.mp (safeRowPass p (Nat.zero_le p) hp) q (List.mem_range.mpr hq)
  have hs : screen (rows p ++ rows q) = true :=
    (Bool.or_eq_true_iff.mp h).resolve_left (by simpa using hpq)
  have he : (rows p ++ rows q).toFinset = R p ∪ R q := List.toFinset_append
  rw [← he] at ha light ⊢
  exact screen_ok hs ha hc e light

lemma clash {p q : ℕ} (hp : p < 140) (hq : q < 140)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ priv, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e := by
  rcases le_total p q with h|h
  · exact inside_box hp hq h ha hc e light
  rw [union_comm] at ha light ⊢
  exact inside_box hq hp h ha hc e light

lemma vacancy {p q : ℕ} (hp : p < 140) (hq : q < 140) (e : ℕ) :
    ∃ r, isPriv r ∧ r < 140 ∧ r ≠ e ∧ Disjoint (R r) (R p ∪ R q) := by
  have h := List.all_eq_true.mp (safeGapPass p (Nat.zero_le p) hp) q (List.mem_range.mpr hq)
  simp only [List.any_eq_true,bne_iff_ne] at h
  obtain ⟨a,ha,b,hb,hne⟩ := h
  obtain ⟨r,hr,he⟩ : ∃ r ∈ gapList p q, r ≠ e := by
    by_cases h' : a = e
    · exact ⟨b,hb,by omega⟩
    · exact ⟨a,ha,h'⟩
  simp only [gapList,List.mem_filter,List.mem_map,List.mem_range,blank,beq_iff_eq] at hr
  obtain ⟨⟨i,hi,rfl⟩,hh⟩ := hr
  refine ⟨_,by unfold isPriv; omega,by omega,he,disjoint_left.mpr ?_⟩
  intro x hx hy
  have ht : (rb (i+5) &&& (rb p ||| rb q)).testBit x = true := by
    rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,bit,bit,bit]
    exact ⟨hx,mem_union.mp hy⟩
  rw [hh] at ht
  simp at ht

end TLS09.J16
