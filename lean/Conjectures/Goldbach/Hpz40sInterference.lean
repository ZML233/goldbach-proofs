import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

open Finset

theorem Conjectures.Goldbach.Hpz40sInterference : (by
  classical
  exact
    ∀ (T : Finset ℕ) (S D : Finset ℤ) (A : ℕ → Finset ℤ) (w : ℕ → ℕ) (f : ℤ → ℤ),
      D.Nonempty → D ⊆ S →
      let U := (S \ D) ∪ D.image f
      let L := fun H : Finset ℤ => ∑ t ∈ T.filter (fun t => Disjoint H (A t)), w t
      L U + (D.card-1) * L S ≤
        (∑ x ∈ D, L (insert (f x) (S.erase x))) +
        (∑ t ∈ T.filter (fun t => Disjoint S (A t)), w t * ((D.filter (fun x => f x ∈ A t)).card-1)) +
        ∑ t ∈ T.filter (fun t => 2 ≤ (S ∩ A t).card ∧ Disjoint U (A t)), w t) := by
  classical
  intro T S D A w f hD _ U L
  dsimp only [L]
  simp only [sum_filter, mul_sum]
  rw [sum_comm (s := D), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have avoid (hu : Disjoint U (A t)) (x : ℤ) (hx : x ∈ D) : f x ∉ A t :=
    disjoint_left.mp hu (mem_union_right _ (mem_image_of_mem f hx))
  by_cases hs : Disjoint S (A t)
  · have he (x : ℤ) : Disjoint (S.erase x) (A t) := hs.mono_left (erase_subset _ _)
    simp only [if_pos hs, disjoint_insert_left, he, and_true, ← sum_filter]
    rw [sum_const_nat (m := w t) (fun _ _ => rfl)]
    apply le_trans _ (Nat.le_add_right _ _)
    rw [Nat.mul_comm (w t), ← Nat.add_mul]
    have hc := card_filter_add_card_filter_not (s := D) (fun x => f x ∈ A t)
    by_cases hu : Disjoint U (A t)
    · rw [if_pos hu, Nat.add_comm (w t), ← Nat.succ_mul]
      have h0 : D.filter (fun x => f x ∈ A t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact avoid hu x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      have := card_pos.mpr hD
      rw [h0, card_empty] at hc
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [if_neg hu, zero_add]
      exact Nat.mul_le_mul_right _ (by omega)
  · simp only [if_neg hs, mul_zero, add_zero]
    by_cases hu : Disjoint U (A t)
    · rw [if_pos hu]
      by_cases hc : 2 ≤ (S ∩ A t).card
      · rw [if_pos ⟨hc,hu⟩]
        exact Nat.le_add_left _ _
      · have hp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hs)
        obtain ⟨x, hx⟩ := card_eq_one.mp (show (S ∩ A t).card = 1 by omega)
        have hmem := mem_inter.mp (show x ∈ S ∩ A t from hx.symm ▸ mem_singleton_self x)
        have hd : x ∈ D := by
          by_contra hn
          exact disjoint_left.mp hu (mem_union_left _ (mem_sdiff.mpr ⟨hmem.1, hn⟩)) hmem.2
        have hswap : Disjoint (insert (f x) (S.erase x)) (A t) := by
          refine disjoint_insert_left.mpr ⟨avoid hu x hd, disjoint_left.mpr ?_⟩
          intro y hy ha
          have hm := mem_inter.mpr ⟨(mem_erase.mp hy).2, ha⟩
          rw [hx, mem_singleton] at hm
          exact (mem_erase.mp hy).1 hm
        apply le_trans _ (Nat.le_add_right _ _)
        apply le_trans _ (single_le_sum (f := fun z => if Disjoint
            (insert (f z) (S.erase z)) (A t) then w t else 0) (fun _ _ => Nat.zero_le _) hd)
        simp [hswap]
    · rw [if_neg hu]
      exact Nat.zero_le _
