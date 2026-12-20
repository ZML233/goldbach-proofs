import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
Finite double counting for a joint choice of one common parameter and
one candidate per slot. The lower bound is written with a factor of two
on the output side, including the case of odd L.
-/

namespace GN06.JointCounting

open Finset
noncomputable section
open scoped Classical

variable {α β γ ι : Type*}

/-- Count compatible pairs in either order. -/
theorem transpose (T : Finset γ) (D : Finset β) (P : γ → β → Prop) :
    (∑ x ∈ T, (D.filter (P x)).card) =
      ∑ d ∈ D, (T.filter fun x => P x d).card := by
  simp only [card_filter]
  rw [sum_comm]

/-- Any predicate containing every sufficiently large nonempty
fiber holds on at least half as many parameters as the row bound. -/
theorem large_fibers (T : Finset γ) (D : Finset β) (P : γ → β → Prop)
    (G : β → Prop) (L : ℕ) (ht : T.Nonempty)
    (hl : ∀ x ∈ T, L ≤ (D.filter (P x)).card)
    (hg : ∀ d ∈ D, (T.filter fun x => P x d).Nonempty →
      T.card * L ≤ 2 * D.card * (T.filter fun x => P x d).card → G d) :
    L ≤ 2 * (D.filter G).card := by
  by_cases hd : D.Nonempty
  · let U := fun d => T.filter fun x => P x d
    have lo : T.card * L ≤ ∑ d ∈ D, (U d).card := by
      calc
        _ = ∑ _x ∈ T, L := (sum_const_nat (fun _ _ => rfl)).symm
        _ ≤ ∑ x ∈ T, (D.filter (P x)).card := sum_le_sum hl
        _ = _ := transpose T D P
    have each (d) (h : d ∈ D) :
        2 * D.card * (U d).card ≤ T.card * L + if G d then 2 * D.card * T.card else 0 := by
      split
      · exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))).trans
          (Nat.le_add_left _ _)
      · rename_i hn
        by_cases hh : (U d).Nonempty
        · have := Nat.lt_of_not_ge (fun hm => hn (hg d h hh hm))
          exact this.le.trans (Nat.le_add_right _ _)
        · have hh' := not_nonempty_iff_eq_empty.mp hh
          simp only [hh', card_empty, Nat.mul_zero, Nat.zero_le]
    have ctr : 2 * D.card * (T.card * L) ≤
        D.card * (T.card * L) + (D.filter G).card * (2 * D.card * T.card) := by
      calc
        _ ≤ 2 * D.card * ∑ d ∈ D, (U d).card := Nat.mul_le_mul_left _ lo
        _ = ∑ d ∈ D, 2 * D.card * (U d).card := mul_sum _ _ _
        _ ≤ ∑ d ∈ D, (T.card * L + if G d then 2 * D.card * T.card else 0) :=
          sum_le_sum each
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          congr 1 <;> apply sum_const_nat <;> intros <;> rfl
    rw [show 2 * D.card * (T.card * L) = 2 * (D.card * T.card * L) by ac_rfl,
        show D.card * (T.card * L) = D.card * T.card * L by ac_rfl,
        show (D.filter G).card * (2 * D.card * T.card) =
          D.card * T.card * (2 * (D.filter G).card) by ac_rfl] at ctr
    exact Nat.le_of_mul_le_mul_left (by omega)
      (Nat.mul_pos (card_pos.mpr hd) (card_pos.mpr ht))
  · obtain ⟨x,hx⟩ := ht
    have hzero := (hl x hx).trans (card_le_card (filter_subset _ _))
    rw [not_nonempty_iff_eq_empty.mp hd, card_empty] at hzero
    exact hzero.trans (Nat.zero_le _)

variable [Fintype ι] [DecidableEq ι]

theorem tuple_nonempty (C : ι → Finset α) (hC : ∀ i, (C i).Nonempty) :
    (Fintype.piFinset C).Nonempty :=
  ⟨fun i => Classical.choose (hC i),
   Fintype.mem_piFinset.mpr fun i => Classical.choose_spec (hC i)⟩

/-- Fixing one slot in a tuple leaves at most the product of the
candidate counts for the other slots. -/
theorem slot_bound (C : ι → Finset α) (U : Finset (ι → α))
    (hU : U ⊆ Fintype.piFinset C) (i : ι) (A : Finset α)
    (ha : ∀ x ∈ U, x i ∈ A) :
    U.card * (C i).card ≤ (Fintype.piFinset C).card * A.card := by
  let B := Function.update C i A
  have sub : U ⊆ Fintype.piFinset B := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases he : j = i
    · subst j
      simpa only [B,Function.update_self] using ha x hx
    · simpa only [B,Function.update_of_ne he] using Fintype.mem_piFinset.mp (hU hx) j
  have hprod : (∏ j ∈ univ.erase i, (B j).card) =
      ∏ j ∈ univ.erase i, (C j).card := by
    apply prod_congr rfl
    intro j hj
    rw [show B j = C j from Function.update_of_ne (mem_erase.mp hj).1 A C]
  apply (Nat.mul_le_mul_right (C i).card (card_le_card sub)).trans_eq
  rw [Fintype.card_piFinset, Fintype.card_piFinset,
    ← prod_erase_mul univ (fun j => (B j).card) (mem_univ i),
    ← prod_erase_mul univ (fun j => (C j).card) (mem_univ i), hprod,
    show B i = A from Function.update_self i A C]
  ac_rfl

/-- At least L/2 distinct d satisfy W and have enough compatible
candidates in every slot simultaneously. -/
theorem many (C : ι → Finset α) (D : Finset β) (R : ι → α → β → Prop)
    (W : β → Prop) (L : ℕ) (hC : ∀ i, (C i).Nonempty)
    (h : ∀ x ∈ Fintype.piFinset C,
      L ≤ (D.filter fun d => W d ∧ ∀ i, R i (x i) d).card) :
    L ≤ 2 * (D.filter fun d => W d ∧ ∀ i,
      L*(C i).card ≤ ((C i).filter fun x => R i x d).card * (2*D.card)).card := by
  let T := Fintype.piFinset C
  let P := fun (x : ι → α) (d : β) => W d ∧ ∀ i, R i (x i) d
  let G := fun d => W d ∧ ∀ i,
    L*(C i).card ≤ ((C i).filter fun x => R i x d).card * (2*D.card)
  have ht := tuple_nonempty C hC
  have hl (x) (hx : x ∈ T) : L ≤ (@filter β (P x) (fun _ => Classical.propDecidable _) D).card := by
    apply (h x hx).trans_eq
    apply congrArg Finset.card
    ext d
    simp only [P,mem_filter]
  suffices hh : L ≤ 2 * (@filter β G (fun _ => Classical.propDecidable _) D).card by
    apply hh.trans_eq
    apply congrArg (fun F : Finset β => 2 * F.card)
    ext d
    simp only [G,mem_filter]
  apply large_fibers T D P G L ht hl
  intro d _ hu hsize
  let _ : DecidablePred (fun x => P x d) := fun _ => Classical.propDecidable _
  obtain ⟨y,hy⟩ := hu
  refine ⟨(mem_filter.mp hy).2.1,?_⟩
  intro i
  let A := (C i).filter fun x => R i x d
  let U := @filter (ι → α) (fun x => P x d) (fun _ => Classical.propDecidable _) T
  have hslot : U.card * (C i).card ≤ T.card * A.card := by
    apply slot_bound C U (filter_subset _ _) i A
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hx i,hp.2 i⟩
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ht)
  change T.card * (L * (C i).card) ≤ T.card * (A.card * (2*D.card))
  calc
    _ = (T.card * L) * (C i).card := (Nat.mul_assoc _ _ _).symm
    _ ≤ (2 * D.card * U.card) * (C i).card := Nat.mul_le_mul_right _ hsize
    _ = (2 * D.card) * (U.card * (C i).card) := Nat.mul_assoc _ _ _
    _ ≤ (2 * D.card) * (T.card * A.card) := Nat.mul_le_mul_left _ hslot
    _ = _ := by ac_rfl

/-- The same bound without a separate condition on d. -/
theorem many_plain (C : ι → Finset α) (D : Finset β) (R : ι → α → β → Prop)
    (L : ℕ) (hC : ∀ i, (C i).Nonempty)
    (h : ∀ x ∈ Fintype.piFinset C, L ≤ (D.filter fun d => ∀ i, R i (x i) d).card) :
    L ≤ 2 * (D.filter fun d => ∀ i,
      L*(C i).card ≤ ((C i).filter fun x => R i x d).card * (2*D.card)).card := by
  simpa only [true_and] using many C D R (fun _ => True) L hC (by simpa only [true_and] using h)

theorem select (C : ι → Finset α) (D : Finset β) (R : ι → α → β → Prop)
    (W : β → Prop) (L : ℕ) (hC : ∀ i, (C i).Nonempty)
    (h : ∀ x ∈ Fintype.piFinset C,
      L ≤ (D.filter fun d => W d ∧ ∀ i, R i (x i) d).card) :
    ∃ E ⊆ D, L ≤ 2 * E.card ∧ ∀ d ∈ E, W d ∧ ∀ i,
      L*(C i).card ≤ ((C i).filter fun x => R i x d).card * (2*D.card) :=
  ⟨_,filter_subset _ _,many C D R W L hC h,fun _ hd => (mem_filter.mp hd).2⟩


end

end GN06.JointCounting
