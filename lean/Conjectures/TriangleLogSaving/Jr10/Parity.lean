import Conjectures.TriangleLogSaving.Jr10.Inverse

/- SPDX-License-Identifier: Apache-2.0
The same signed inverse gives the parity assertion. Summing its j-th
identity over an even set containing j gives 2. If every row met the set
evenly, both terms on the left would be multiples of four. -/

namespace JuniorTen
open Finset
open Puncture (I)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
lemma scales_two : ∀ j : Fin 171, factor j = 2 := by decide +kernel

lemma separation (X : Finset ℕ) (hX : X ⊆ D) (hne : X.Nonempty) (he : Even X.card) :
    1 ≤ ((I.image R).filter fun U => Odd (U ∩ X).card).card := by
  obtain ⟨j,hj⟩ := hne
  have hd := hX hj
  have ji : j ∈ I := mem_range.mpr (lt_trans (mem_range.mp hd) (by decide : 171 < 175))
  have hf : factor j = 2 := scales_two ⟨j,mem_range.mp hd⟩
  by_contra h
  have hall (i : ℕ) (hi : i ∈ I) : Even (R i ∩ X).card := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    exact h (card_pos.mpr ⟨R i,mem_filter.mpr ⟨mem_image_of_mem R hi,ho⟩⟩)
  have eq : (∑ x ∈ X, ((∑ i ∈ I, adj j i) - 2 * (∑ i ∈ traceCol x, adj j i))) = 2 := by
    calc
      _ = ∑ x ∈ X, if x = j then factor j else 0 :=
        sum_congr rfl fun x hx => column ji (hX hx)
      _ = 2 := by rw [sum_ite_eq',ite_eq_left hj,hf]
  have shift : (∑ x ∈ X, ∑ i ∈ traceCol x, adj j i) =
      ∑ i ∈ I, ((R i ∩ X).card : ℤ) * adj j i := by
    simp only [traceCol, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have sets : (X.filter fun x => hit x i) = R i ∩ X := by
      ext x
      rw [mem_filter,mem_inter,mem]
      exact ⟨fun ⟨hx,ht⟩ => ⟨⟨hX hx,ht⟩,hx⟩,fun ⟨⟨_,ht⟩,hx⟩ => ⟨hx,ht⟩⟩
    rw [sets]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,shift] at eq
  have div : (2 : ℤ) ∣ ∑ i ∈ I, ((R i ∩ X).card : ℤ) * adj j i := by
    apply dvd_sum
    intro i hi
    obtain ⟨u,hu⟩ := hall i hi
    exact ⟨u * adj j i,by rw [hu,Nat.cast_add];ring⟩
  obtain ⟨k,hk⟩ := div
  obtain ⟨t,ht⟩ := he
  have co := column ji hd
  rw [ite_eq_left rfl,hf] at co
  have hh : (∑ i ∈ I, adj j i) = 2 * (1 + ∑ i ∈ traceCol j, adj j i) := by omega
  rw [hk,ht,Nat.cast_add,hh] at eq
  have bad : 4 * ((t : ℤ) * (1 + ∑ i ∈ traceCol j, adj j i) - k) = 2 := by
    linear_combination eq
  omega

end JuniorTen
