import Conjectures.TriangleLogSaving.Jr16.Parity
import Conjectures.TriangleLogSaving.Jr16.Sums

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

/- All points are marked and there is no extra point beyond the six of a
short block, so a chain of the right size exists for every large even n. -/
lemma lengths {N n : ℕ} (he : Even n) (h : threshold N ≤ n) :
    ∃ L : Layout, N ≤ L.K ∧ L.u < 560 ∧ (pts L).card = n := by
  obtain ⟨K,u,hn,hu,huK,hK,hpos⟩ := split_size he h
  let L : Layout := ⟨K,u,hpos,huK⟩
  refine ⟨L,hK,hu,?_⟩
  rw [card_pts]
  exact hn.symm

lemma onto_of_size (A : Finset Pos) (B : Finset ℕ) (he : A.card = B.card) :
    ∃ f : Pos → ℕ, A.image f = B := by
  let e := Finset.equivOfCardEq he
  let f (z : Pos) := if h : z ∈ A then (e ⟨z,h⟩).val else 0
  have hf (z : Pos) (hz : z ∈ A) : f z = (e ⟨z,hz⟩).val := dite_eq_left hz
  refine ⟨f,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hf x hx]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨x.val,x.property,(hf _ x.property).trans (congrArg Subtype.val hx)⟩

lemma relabel {P : Finset Pos} {D : Finset ℕ} (hP : P.card = D.card) :
    ∃ f : Pos → ℕ, Set.InjOn f (P : Set Pos) ∧ P.image f = D := by
  obtain ⟨f,hf⟩ := onto_of_size P D hP
  exact ⟨f,injOn_of_card_image_eq (by rw [hf,hP]),hf⟩

def code (L : Layout) (f : Pos → ℕ) (a : Pos) := (region L a).image f

variable {L : Layout} {f : Pos → ℕ} {D : Finset ℕ}

lemma mapped {z : Pos} (hf : Set.InjOn f (pts L : Set Pos)) (hz : z ∈ pts L) (a : Pos) :
    f z ∈ code L f a ↔ z ∈ region L a := by
  refine ⟨?_,mem_image_of_mem _⟩
  intro hh
  obtain ⟨x,hx,he⟩ := mem_image.mp hh
  exact hf (region_sub _ _ hx) hz he ▸ hx

lemma code_inj (hf : Set.InjOn f (pts L : Set Pos)) :
    Set.InjOn (code L f) (readers L : Set Pos) := by
  intro a ha b hb he
  apply region_inj L ha hb
  ext z
  by_cases hz : z ∈ pts L
  · rw [← mapped hf hz a,← mapped hf hz b,he]
  · exact iff_of_false (fun h => hz (region_sub _ _ h)) (fun h => hz (region_sub _ _ h))

lemma code_inside (hD : (pts L).image f = D) (a : Pos) : code L f a ∈ D.powerset := by
  rw [mem_powerset,← hD]
  exact image_subset_image (region_sub L a)

lemma code_even (hf : Set.InjOn f (pts L : Set Pos)) {a : Pos} (ha : a ∈ readers L) :
    Even (code L f a).card := by
  rw [code,card_image_of_injOn (hf.mono (region_sub L a))]
  exact even_region ha

lemma code_small {a : Pos} (ha : a ∈ readers L) : (code L f a).card ≤ 48 :=
  card_image_le.trans (region_small ha)

end TLS09.J16
