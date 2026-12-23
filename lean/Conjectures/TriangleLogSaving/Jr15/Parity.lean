import Conjectures.TriangleLogSaving.Jr15.Sums

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

/- Two rows through a point below 2952 differ below 2952. -/
def splitOK (x : ℕ) : Prop := ∀ r ∈ cols x, ∀ t ∈ cols x, r = t ∨
  ((rb r ^^^ rb t) &&& (if x < 2952 then 2^2952 - 1 else 2^2958 - 1)) ≠ 0

instance (x : ℕ) : Decidable (splitOK x) := by unfold splitOK; infer_instance

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma split_cert0 : ∀ z : Fin 500, splitOK (0 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma split_cert1 : ∀ z : Fin 500, splitOK (500 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma split_cert2 : ∀ z : Fin 500, splitOK (1000 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma split_cert3 : ∀ z : Fin 500, splitOK (1500 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma split_cert4 : ∀ z : Fin 500, splitOK (2000 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma split_cert5 : ∀ z : Fin 458, splitOK (2500 + z.val) := by decide +kernel

lemma split_cert {i : ℕ} (hi : i < 2958) : splitOK i := by
  by_cases h0 : i < 500
  · have h : splitOK (0 + (i - 0)) := split_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 1000
  · have h : splitOK (500 + (i - 500)) := split_cert1 ⟨i - 500, by omega⟩
    rwa [show 500 + (i - 500) = i by omega] at h
  by_cases h2 : i < 1500
  · have h : splitOK (1000 + (i - 1000)) := split_cert2 ⟨i - 1000, by omega⟩
    rwa [show 1000 + (i - 1000) = i by omega] at h
  by_cases h3 : i < 2000
  · have h : splitOK (1500 + (i - 1500)) := split_cert3 ⟨i - 1500, by omega⟩
    rwa [show 1500 + (i - 1500) = i by omega] at h
  by_cases h4 : i < 2500
  · have h : splitOK (2000 + (i - 2000)) := split_cert4 ⟨i - 2000, by omega⟩
    rwa [show 2000 + (i - 2000) = i by omega] at h
  have h : splitOK (2500 + (i - 2500)) := split_cert5 ⟨i - 2500, by omega⟩
  rwa [show 2500 + (i - 2500) = i by omega] at h

lemma distinguish {x r t : ℕ} (hx : x ∈ D) (hr : r ∈ C x) (ht : t ∈ C x)
    (h : ∀ y, (y < 2952 ∨ (2952 ≤ x ∧ y < 2958)) → (y ∈ R r ↔ y ∈ R t)) : r = t := by
  refine (split_cert (mem_range.mp hx) r (col_mem.mp hr) t (col_mem.mp ht)).resolve_right ?_
  rw [not_not]
  apply Nat.eq_of_testBit_eq
  intro y
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,Bool.and_eq_false_iff]
  by_cases hy : y < 2952 ∨ (2952 ≤ x ∧ y < 2958)
  · left
    have : (rb r).testBit y = (rb t).testBit y := by
      rw [Bool.eq_iff_iff,bit,bit]
      exact h y hy
    rw [this,Bool.xor_self]
  · right
    split_ifs <;> rw [Nat.testBit_two_pow_sub_one] <;> simp <;> omega

variable {L : Layout} {a : Pos}

lemma region_inj (L : Layout) : Set.InjOn (region L) (readers L : Set Pos) := by
  intro a ha b hb he
  obtain ⟨⟨i,x⟩,hx⟩ := region_nonempty ha
  have hy : (i,x) ∈ region L b := he ▸ hx
  obtain ⟨ea,hr⟩ := locate hx
  obtain ⟨eb,ht⟩ := locate hy
  have hd := region_sub L a hx
  have eq : atRow i a = atRow i b := by
    apply distinguish (pt_mem hd) hr ht
    intro y h
    have hm : (i,y) ∈ pts L := by
      have hv : accepts L i x := pt_ok hd
      refine point_iff.mpr ⟨pt_block hd,mem_range.mpr (by omega),?_⟩
      unfold accepts at hv ⊢
      omega
    have h1 := here hm (at_valid ha i)
    have h2 := here hm (at_valid hb i)
    rw [← ea,he] at h1
    rw [← eb] at h2
    exact h1.symm.trans h2
  exact ea.trans ((congrArg (link i) eq).trans eb.symm)

/- Every region has an even number of points in block `j` of tile `i`. -/
lemma region_even (L : Layout) (a : Pos) (i j : ℕ) :
    Even ((region L a).filter (fun z => z.1 = i ∧ z.2 / 6 = j)).card := by
  rcases eq_empty_or_nonempty ((region L a).filter (fun z => z.1 = i ∧ z.2 / 6 = j)) with h|h
  · rw [h]
    exact ⟨0,rfl⟩
  obtain ⟨⟨k,x⟩,hf⟩ := h
  obtain ⟨hx,h1,h2⟩ := mem_filter.mp hf
  clear hf
  simp only at h1 h2
  subst h1 h2
  obtain ⟨ea,hr⟩ := locate hx
  simp only at ea hr
  have hp := region_sub L a hx
  obtain ⟨hi,-⟩ := col_row (pt_mem hp) hr
  have e : (region L a).filter (fun z => z.1 = k ∧ z.2 / 6 = x / 6) =
      ((R (atRow k a)).filter (fun y => y / 6 = x / 6)).image (fun y => (k,y)) := by
    ext ⟨l,y⟩
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hz,h1,h2⟩
      simp only at h1 h2
      subst h1
      exact ⟨y,mem_filter.mpr ⟨projection hz,h2⟩,rfl⟩
    · rintro ⟨w,hw,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨hw,h2⟩ := mem_filter.mp hw
      have hm : (k,w) ∈ pts L := by
        have hv : accepts L k x := pt_ok hp
        refine point_iff.mpr ⟨pt_block hp,(row_col hi hw).1,?_⟩
        unfold accepts at hv ⊢
        omega
      refine ⟨?_,rfl,h2⟩
      rw [ea]
      exact (here hm hi).mpr hw
  rw [e,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  exact block_even hi _

end TLS09.J15
