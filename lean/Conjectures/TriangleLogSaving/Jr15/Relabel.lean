import Conjectures.TriangleLogSaving.Jr15.Parity

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

/- The tiles are laid out one after the other, the first `u` of them with
their extra block. This keeps blocks of six together. -/
def place (L : Layout) (z : Pos) : ℕ := 2952*z.1 + 6*min z.1 L.u + z.2

lemma place_inj (L : Layout) : Set.InjOn (place L) (pts L : Set Pos) := by
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
  obtain ⟨-,h1,h2⟩ := point_iff.mp hx
  obtain ⟨-,h3,h4⟩ := point_iff.mp hy
  have h5 := mem_range.mp h1
  have h6 := mem_range.mp h3
  unfold accepts at h2 h4
  simp only [place] at he
  have h : i = j := by omega
  subst h
  exact Prod.ext rfl (by simp only; omega)

lemma place_lt {L : Layout} {z : Pos} (hz : z ∈ pts L) : place L z < 6*(492*L.K + L.u) := by
  obtain ⟨i,x⟩ := z
  obtain ⟨h0,h1,h2⟩ := point_iff.mp hz
  have h5 := mem_range.mp h1
  have := L.hu
  unfold accepts at h2
  simp only [place]
  omega

lemma place_image (L : Layout) : (pts L).image (place L) = range (6*(492*L.K + L.u)) := by
  apply eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (place_lt hz)
  · rw [card_image_of_injOn (place_inj L),card_pts,card_range]
    omega

lemma place_block {L : Layout} {i x j y : ℕ} (hx : (i,x) ∈ pts L) (hy : (j,y) ∈ pts L) :
    place L (i,x) / 6 = place L (j,y) / 6 ↔ i = j ∧ x / 6 = y / 6 := by
  obtain ⟨-,h1,h2⟩ := point_iff.mp hx
  obtain ⟨-,h3,h4⟩ := point_iff.mp hy
  have h5 := mem_range.mp h1
  have h6 := mem_range.mp h3
  unfold accepts at h2 h4
  simp only [place]
  constructor
  · intro he
    have h : i = j := by omega
    subst h
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,h⟩
    omega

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

/- Every code is even on every block of six consecutive numbers. -/
lemma code_even (L : Layout) (a : Pos) (n : ℕ) :
    Even (code L (place L) a ∩ Ico (6*n) (6*n+6)).card := by
  have e : code L (place L) a ∩ Ico (6*n) (6*n+6) =
      ((region L a).filter (fun z => place L z / 6 = n)).image (place L) := by
    ext m
    simp only [code,mem_inter,mem_image,mem_Ico,mem_filter]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      exact ⟨z,⟨hz,by omega⟩,rfl⟩
    · rintro ⟨z,⟨hz,h⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by omega⟩
  rw [e,card_image_of_injOn ((place_inj L).mono (fun z hz =>
    region_sub L a (mem_filter.mp hz).1))]
  rcases eq_empty_or_nonempty ((region L a).filter (fun z => place L z / 6 = n)) with h|h
  · rw [h]
    exact ⟨0,rfl⟩
  obtain ⟨⟨i,x⟩,hf⟩ := h
  obtain ⟨hx,hn⟩ := mem_filter.mp hf
  clear hf
  subst hn
  have h := region_even L a i (x / 6)
  have e : (region L a).filter (fun z => place L z / 6 = place L (i,x) / 6) =
      (region L a).filter (fun z => z.1 = i ∧ z.2 / 6 = x / 6) :=
    filter_congr fun z hz => place_block (region_sub L a hz) (region_sub L a hx)
  rwa [e]

/- Every large m is 492 K + u with u < 492 and u ≤ K. -/
def threshold (N : ℕ) := 492*(N+492)

lemma lengths {N m : ℕ} (h : threshold N ≤ m) :
    ∃ L : Layout, N ≤ L.K ∧ L.u < 492 ∧ 492*L.K + L.u = m := by
  unfold threshold at h
  exact ⟨⟨m / 492,m % 492,by omega,by omega⟩,by simp only; omega,Nat.mod_lt _ (by decide),
    Nat.div_add_mod ..⟩

end TLS09.J15
