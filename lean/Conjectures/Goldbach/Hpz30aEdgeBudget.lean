import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Cast.Basic

open Finset
open scoped BigOperators

private theorem eb_alt {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ F ∈ A.powerset, (-1 : ℤ)^F.card) = if A = ∅ then 1 else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha _ =>
    rw [Finset.sum_powerset_insert ha]
    have hn : (∑ F ∈ S.powerset, (-1 : ℤ)^(insert a F).card) =
        -(∑ F ∈ S.powerset, (-1 : ℤ)^F.card) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro F hF
      have h : a ∉ F := fun hf => ha (Finset.mem_powerset.mp hF hf)
      simp [Finset.card_insert_of_notMem h, pow_succ]
    rw [hn]
    simp

private theorem eb_cost (B A : Finset ℕ) (m : ℕ) (h : B ⊆ A) :
    ((A.powersetCard m).filter (B ⊆ ·)).card =
      if B.card ≤ m then Nat.choose (A.card - B.card) (m - B.card) else 0 := by
  classical
  split_ifs with hb
  · exact Finset.card_filter_powersetCard_subset B A m h hb
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hf
    exact hb ((Finset.card_le_card hs).trans_eq (Finset.mem_powersetCard.mp hm).2)

private theorem eb_rect (F : Finset (ℕ × ℕ)) (L R : Finset ℕ) :
    F ⊆ L ×ˢ R ↔ F.image Prod.fst ⊆ L ∧ F.image Prod.snd ⊆ R := by
  constructor
  · intro h
    constructor
    · intro a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_product.mp (h hz)).1
    · intro a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_product.mp (h hz)).2
  · rintro ⟨hl,hr⟩ z hz
    exact Finset.mem_product.mpr ⟨hl (Finset.mem_image_of_mem Prod.fst hz),
      hr (Finset.mem_image_of_mem Prod.snd hz)⟩

private theorem eb_ind {α : Type*} [DecidableEq α] (E D : Finset α) :
    (if Disjoint E D then (1 : ℤ) else 0) =
      ∑ F ∈ E.powerset, if F ⊆ D then (-1 : ℤ)^F.card else 0 := by
  classical
  rw [← Finset.sum_filter]
  have h : E.powerset.filter (· ⊆ D) = (E ∩ D).powerset := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact Finset.subset_inter_iff.symm
  rw [h, eb_alt]
  simp [Finset.disjoint_iff_inter_eq_empty]

theorem Conjectures.Goldbach.Hpz30aEdgeBudget : (by
  classical
  exact
    ∀ (L R : Finset ℕ) (E : Finset (ℕ × ℕ)) (k l : ℕ), E ⊆ L ×ˢ R →
      let c := fun (A B : Finset ℕ) (m : ℕ) =>
        if B.card ≤ m then Nat.choose (A.card - B.card) (m - B.card) else 0
      ((((L.powersetCard k) ×ˢ (R.powersetCard l)).filter
        (fun z => Disjoint E (z.1 ×ˢ z.2))).card : ℤ) =
        ∑ F ∈ E.powerset, (-1 : ℤ)^F.card * (c L (F.image Prod.fst) k : ℤ) *
          (c R (F.image Prod.snd) l : ℤ)) := by
  classical
  intro L R E k l hE c
  let P := (L.powersetCard k) ×ˢ (R.powersetCard l)
  change ((P.filter (fun z => Disjoint E (z.1 ×ˢ z.2))).card : ℤ) = _
  calc
    _ = ∑ z ∈ P, if Disjoint E (z.1 ×ˢ z.2) then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter]; simp
    _ = ∑ z ∈ P, ∑ F ∈ E.powerset,
        if F ⊆ z.1 ×ˢ z.2 then (-1 : ℤ)^F.card else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      exact eb_ind E _
    _ = ∑ F ∈ E.powerset, ∑ z ∈ P,
        if F ⊆ z.1 ×ˢ z.2 then (-1 : ℤ)^F.card else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro F hF
      have hsub := (eb_rect F L R).mp ((Finset.mem_powerset.mp hF).trans hE)
      rw [← Finset.sum_filter]
      have hrect : P.filter (fun z => F ⊆ z.1 ×ˢ z.2) =
          ((L.powersetCard k).filter (F.image Prod.fst ⊆ ·)) ×ˢ
            ((R.powersetCard l).filter (F.image Prod.snd ⊆ ·)) := by
        simp_rw [eb_rect]
        exact Finset.filter_product _ _
      rw [hrect, Finset.sum_const, Finset.card_product,
        eb_cost _ _ _ hsub.1, eb_cost _ _ _ hsub.2]
      simp [c, nsmul_eq_mul, Nat.cast_mul, mul_comm, mul_assoc, mul_left_comm]
