import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Goldbach.Hpz60sSeparated : (by
  classical
  exact
    ∀ (n p : ℕ) (c : ℕ → ℕ), 0 < n →
      let I := Finset.range n
      let s := fun i : ℕ => (i+1) % n
      let F := fun x : ℕ → ℕ => ∑ i ∈ I, (x (s i) - x i - c i)
      ∃ A : Finset ℕ, A ⊆ I ∧ (∀ i ∈ A, s i ∉ A) ∧
        let v := ∑ i ∈ A, (p - c i)
        (∀ x : ℕ → ℕ, (∀ i ∈ I, x i ≤ p) → F x ≤ v) ∧
        ∃ x : ℕ → ℕ, (∀ i ∈ I, x i = 0 ∨ x i = p) ∧ F x = v) := by
  intro n p c hn I s F
  let S := I.powerset.filter fun A : Finset ℕ => ∀ i ∈ A, s i ∉ A
  let W := fun A : Finset ℕ => ∑ i ∈ A, (p - c i)
  have hne : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨A, ha, hmax⟩ := exists_max_image S W hne
  obtain ⟨has, sep⟩ := mem_filter.mp ha
  have hsub := mem_powerset.mp has
  refine ⟨A, hsub, sep, ?_⟩
  intro v
  constructor
  · intro x hx
    let R := fun i => x i + c i < x (s i)
    let B := I.filter fun i => R i ∧ ¬ R (s i)
    have hb : B ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
      exact fun i hi hsi => (mem_filter.mp hi).2.2 (mem_filter.mp hsi).2.1
    let φ := fun i => if R i then x i else 0
    have shift : ∑ i ∈ I, φ (s i) = ∑ i ∈ I, φ i := by
      let g := fun i => φ (i % n)
      have he := sum_range_succ' g n
      rw [sum_range_succ] at he
      have hg : g n = g 0 := by simp [g]
      rw [hg] at he
      calc
        _ = ∑ i ∈ I, g i := (Nat.add_right_cancel he).symm
        _ = _ := sum_congr rfl fun i hi => by
          simp [g, Nat.mod_eq_of_lt (mem_range.mp hi)]
    refine le_trans ?_ (hmax B hb)
    refine Nat.le_of_add_le_add_right (b := ∑ i ∈ I, φ i) ?_
    change (∑ i ∈ I, (x (s i) - x i - c i)) + _ ≤ (∑ i ∈ B, (p - c i)) + _
    conv_rhs => rw [← shift]
    rw [← sum_add_distrib]
    dsimp only [B]
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi' := hx (s i) (mem_range.mpr (Nat.mod_lt _ hn))
    simp only [φ, R]
    split_ifs <;> omega
  · let x := fun i => if i ∈ A then 0 else p
    refine ⟨x, fun i _ => by simp only [x]; split <;> simp, ?_⟩
    have he : I.filter (fun i => i ∈ A) = A := filter_mem_eq_inter |>.trans
      (inter_eq_right.mpr hsub)
    change (∑ i ∈ I, (x (s i) - x i - c i)) = ∑ i ∈ A, (p - c i)
    conv_rhs => rw [← he, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ A
    · simp [x, h, sep i h]
    · simp only [x, ite_eq_right h]
      split <;> omega
