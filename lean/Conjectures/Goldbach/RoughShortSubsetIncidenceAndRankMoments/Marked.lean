import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open Finset
namespace ShortRank

lemma mark {V : Finset ℕ} {p : ℕ} (hp : p ∈ V) (j : ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ (powersetCard (j+1) V).filter (fun S => p ∈ S), f S =
    ∑ S ∈ powersetCard j (V.erase p), f (insert p S) := by
  symm
  have ne (S) (h : S ∈ powersetCard j (V.erase p)) : p ∉ S :=
    fun g => (mem_erase.mp ((mem_powersetCard.mp h).1 g)).1 rfl
  refine sum_bij (fun S _ => insert p S) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S h
    obtain ⟨u,v⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hp (u.trans (erase_subset _ _)), by rw [card_insert_of_notMem (ne S h),v]⟩,
        mem_insert_self _ _⟩
  · intro S h T g e
    simpa only [erase_insert (ne S h),erase_insert (ne T g)] using
      congrArg (fun B : Finset ℕ => B.erase p) e
  · intro S h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨t,w⟩ := mem_powersetCard.mp u
    exact ⟨S.erase p,mem_powersetCard.mpr
      ⟨erase_subset_erase _ t,by rw [card_erase_of_mem v,w];rfl⟩,insert_erase v⟩

lemma transpose_sum (V : Finset ℕ) (D : Finset (Finset ℕ)) (sub : ∀ S ∈ D, S ⊆ V)
    (f : Finset ℕ → ℕ → ℝ) :
    ∑ S ∈ D, ∑ p ∈ S, f S p = ∑ p ∈ V, ∑ S ∈ D.filter (fun S => p ∈ S), f S p := by
  simp_rw [sum_filter]
  rw [sum_comm (s:=V)]
  apply sum_congr rfl
  intro S h
  rw [← sum_filter]
  have g : V.filter (fun p => p ∈ S) = S := by
    ext x
    exact mem_filter.trans ⟨fun t => t.2,fun t => ⟨sub S h t,t⟩⟩
  rw [g]

lemma distinct (V : Finset ℕ) (ν : ℕ → ℝ) (h : ∀ p ∈ V, 0 ≤ ν p) (j : ℕ) :
    (j.factorial : ℝ) * (∑ S ∈ powersetCard j V, ∏ p ∈ S, ν p) ≤ (∑ p ∈ V, ν p)^j := by
  induction j with
  | zero => simp [powersetCard_zero]
  | succ j ih =>
    let f := fun S : Finset ℕ => ∏ p ∈ S, ν p
    have H : (∑ S ∈ powersetCard (j+1) V, ∑ _p ∈ S, f S) ≤
        (∑ p ∈ V, ν p) * (∑ S ∈ powersetCard j V, f S) := by
      rw [transpose_sum V _ (fun _ t => (mem_powersetCard.mp t).1),sum_mul]
      apply sum_le_sum
      intro p hp
      rw [mark hp]
      calc
        _ = ν p * ∑ S ∈ powersetCard j (V.erase p), f S := by
          rw [mul_sum]
          apply sum_congr rfl
          intro S hs
          exact prod_insert (fun g => (mem_erase.mp ((mem_powersetCard.mp hs).1 g)).1 rfl)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (h p hp)
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro S hs
            obtain ⟨u,v⟩ := mem_powersetCard.mp hs
            exact mem_powersetCard.mpr ⟨u.trans (erase_subset _ _),v⟩
          · exact fun S hs _ => prod_nonneg fun q hq => h q ((mem_powersetCard.mp hs).1 hq)
    have e : (∑ S ∈ powersetCard (j+1) V, ∑ _p ∈ S, f S) =
        ((j+1 : ℕ) : ℝ) * ∑ S ∈ powersetCard (j+1) V, f S := by
      rw [mul_sum]
      exact sum_congr rfl fun S hS => by rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hS).2]
    rw [e] at H
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    calc
      _ = (j.factorial : ℝ) * (((j+1:ℕ):ℝ) * ∑ S ∈ powersetCard (j+1) V, f S) := by dsimp [f];ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)).trans (by
        rw [mul_left_comm,mul_comm]
        exact mul_le_mul_of_nonneg_right ih (sum_nonneg h))

end ShortRank
