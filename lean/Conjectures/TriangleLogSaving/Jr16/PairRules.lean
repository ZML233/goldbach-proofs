import Conjectures.TriangleLogSaving.Je09.PairRules
import Conjectures.TriangleLogSaving.Jr16.Geometry

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

/- The restrict part of a pair certificate does not mention private rows and
is taken from Je09. Only the localize part is checked again. -/
def two (V : List ℕ) (e : ℕ) : Bool :=
  V.any fun i => privB i && ((i != e) && V.any fun j => privB j &&
    ((j != e) && ((rb i &&& rb j) == 0)))

def locPair (V : List ℕ) : Bool :=
  V.any fun i => privB i && V.any fun j => privB j &&
    (((rb i &&& rb j) == 0) && (two V i && two V j))

def locRow (p : ℕ) : Bool :=
  (rows p).all fun x => (rows p).all fun y => Nat.ble y x || locPair (fullSet x y)

lemma apart {i j : ℕ} (h : rb i &&& rb j = 0) : Disjoint (R i) (R j) := by
  refine disjoint_left.mpr ?_
  intro z hz hw
  have he : (rb i &&& rb j).testBit z = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit,bit]
    exact ⟨hz,hw⟩
  simp [h] at he

def Loc (V : List ℕ) (e : ℕ) : Prop :=
  ∃ i ∈ V, isPriv i ∧ i ≠ e ∧ ∃ j ∈ V, isPriv j ∧ j ≠ e ∧ Disjoint (R i) (R j)

lemma two_ok {V : List ℕ} {e : ℕ} (h : two V e = true) : Loc V e := by
  simp only [two,List.any_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,privB_iff] at h
  obtain ⟨i,hi,hp,he,j,hj,hq,hf,hd⟩ := h
  exact ⟨i,hi,hp,he,j,hj,hq,hf,apart hd⟩

lemma loc_ok {V : List ℕ} (h : locPair V = true) (e : ℕ) : Loc V e := by
  simp only [locPair,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,privB_iff] at h
  obtain ⟨i,hi,hp,j,hj,hq,hd,h1,h2⟩ := h
  by_cases he : i = e
  · exact he ▸ two_ok h1
  by_cases hf : j = e
  · exact hf ▸ two_ok h2
  exact ⟨i,hi,hp,he,j,hj,hq,hf,apart hd⟩

lemma full_ok {x y i : ℕ} (h : i ∈ fullSet x y) : i ∈ I ∧ (R i ∩ {x,y}).card = 1 := by
  rcases List.mem_append.mp h with h|h
  · exact partner_ok (List.mem_filter.mp h).2
  · exact invert_partner (List.mem_filter.mp h).2

structure PairCert (x y e : ℕ) : Prop where
  localize : ∃ i, Single x y e i ∧ isPriv i ∧
    ∃ j, Single x y e j ∧ isPriv j ∧ Disjoint (R i) (R j)
  restrict : ∀ z ∈ D, (∀ i, Single x y e i → ∀ j, Single x y e j →
    Puncture.fits z (R i) (R j)) → z ∈ ({x,y} : Finset ℕ)

lemma loc_cert {x y : ℕ} (h : locPair (fullSet x y) = true) (e : ℕ) :
    ∃ i, Single x y e i ∧ isPriv i ∧
    ∃ j, Single x y e j ∧ isPriv j ∧ Disjoint (R i) (R j) := by
  obtain ⟨i,hi,hp,he,j,hj,hq,hf,hd⟩ := loc_ok h e
  have h1 := full_ok hi
  have h2 := full_ok hj
  exact ⟨i,⟨h1.1,he,h1.2⟩,hp,j,⟨h2.1,hf,h2.2⟩,hq,hd⟩

end TLS09.J16
