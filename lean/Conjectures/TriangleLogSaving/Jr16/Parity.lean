import Conjectures.TriangleLogSaving.Jr16.Chain

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

/- Sizes. A row of the tile has at most 26 points, a port row exactly 24,
so a glued pair of port rows has at most 48 points. -/
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma row_len : ∀ r : Fin 1131, (rows r.val).length ≤ 26 := by decide +kernel

lemma port_len {r : ℕ} (h : r < 5 ∨ r = 70 ∨ r = 84 ∨ r = 98) : (rows r).length ≤ 24 := by
  rcases h with h|rfl|rfl|rfl
  · exact (show ∀ r : Fin 5, (rows r.val).length ≤ 24 by decide +kernel) ⟨r,h⟩
  all_goals decide +kernel

lemma row_size {r : ℕ} (hr : r ∈ I) : (R r).card ≤ 26 :=
  (List.toFinset_card_le _).trans (row_len ⟨r,mem_range.mp hr⟩)

lemma port_size {r : ℕ} (h : ¬ isPriv r) : (R r).card ≤ 24 :=
  (List.toFinset_card_le _).trans (port_len (by unfold isPriv at h; omega))

lemma out_port {i r : ℕ} (h : outPort i r) : ¬ isPriv r ∧ ¬ isPriv (fore r) := by
  unfold outPort at h
  unfold isPriv fore
  split_ifs <;> omega

variable {L : Layout} {a : Pos}

lemma region_cover {i r : ℕ} (ho : owned i r) :
    region L (link i r) ⊆ (R r).image (fun x => (i,x)) ∪
      (if outPort i r then (R (fore r)).image (fun x => (i+1,x)) else ∅) := by
  intro z hz
  obtain ⟨e,hc⟩ := locate hz
  have hx : z.2 ∈ R (atRow z.1 (link i r)) := (col_row (pt_mem (region_sub _ _ hz)) hc).2
  generalize atRow z.1 (link i r) = s at e hx
  obtain ⟨j,y⟩ := z
  simp only at e hx
  rw [mem_union]
  unfold link at e
  split_ifs at e with h1 h2 h2
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e1,e2⟩ := e
    obtain rfl : j = i := by omega
    have : r = s := by rw [← back_fore h1,← back_fore h2,e2]
    subst this
    exact .inl (mem_image_of_mem _ hx)
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact .inr (by rw [if_pos h1]; exact mem_image_of_mem _ hx)
  · simp only [Prod.mk.injEq] at e
    have hi := out_in h2
    rw [← e.1,← e.2] at hi
    rcases ho with ho|ho
    · omega
    · exact (ho hi).elim
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact .inl (mem_image_of_mem _ hx)

lemma region_small (ha : a ∈ readers L) : (region L a).card ≤ 48 := by
  obtain ⟨⟨i,r⟩,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨_,hr,_,ho⟩ := piece_iff.mp hp
  refine (card_le_card (region_cover ho)).trans ((card_union_le _ _).trans ?_)
  have h1 := card_image_le (s := R r) (f := fun x => (i,x))
  split_ifs with h
  · have h2 := card_image_le (s := R (fore r)) (f := fun x => (i+1,x))
    have h3 := port_size (out_port h).1
    have h4 := port_size (out_port h).2
    omega
  · have h3 := row_size hr
    simp only [card_empty]
    omega

/- Every large even n is 1120 K + 6 u with u < 560 and u <= K. -/
def threshold (N : ℕ) := 1120*(N+1120)

lemma split_size {N n : ℕ} (he : Even n) (h : threshold N ≤ n) :
    ∃ K u : ℕ, n = 1120*K + 6*u ∧ u < 560 ∧ u ≤ K ∧ N ≤ K ∧ 0 < K := by
  obtain ⟨w,hw⟩ := he
  have h1 : (187*w) % 560 + 560*((187*w)/560) = 187*w := Nat.mod_add_div ..
  have hu : (187*w) % 560 < 560 := Nat.mod_lt _ (by decide)
  unfold threshold at h
  refine ⟨3*((187*w)/560) - w,(187*w) % 560,?_,hu,?_,?_,?_⟩ <;> omega

end TLS09.J16
