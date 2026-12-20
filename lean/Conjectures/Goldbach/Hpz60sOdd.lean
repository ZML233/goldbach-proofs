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

theorem Conjectures.Goldbach.Hpz60sOdd : (by
  classical
  exact
    ∀ n p q S a b : ℕ, 0 < n → p ≤ S → q ≤ S →
      let I := Finset.range n
      let s := fun i : ℕ => (i+1) % n
      let ok := fun x y : ℕ → ℕ => ∀ i ∈ I, x i ≤ p ∧ y i ≤ q ∧ x i + y i ≤ S
      let F := fun x y : ℕ → ℕ => ∑ i ∈ I, ((x (s i) - x i - a) + (y i - y (s i) - b))
      let v := n / 2 * ((p - a) + (q - b))
      (∀ x y, ok x y → F x y ≤ v) ∧ ∃ x y, ok x y ∧ F x y = v) := by
  intro n p q S a b hn hp hq I s ok F v
  have shift (φ : ℕ → ℕ) : ∑ i ∈ I, φ (s i) = ∑ i ∈ I, φ i := by
    let g := fun i => φ (i % n)
    have he := sum_range_succ' g n
    rw [sum_range_succ] at he
    have hg : g n = g 0 := by simp [g]
    rw [hg] at he
    calc
      _ = ∑ i ∈ I, g i := (Nat.add_right_cancel he).symm
      _ = _ := sum_congr rfl fun i hi => by
        simp [g, Nat.mod_eq_of_lt (mem_range.mp hi)]
  have one (z : ℕ → ℕ) (m c : ℕ) (hz : ∀ i ∈ I, z i ≤ m) :
      ∑ i ∈ I, (z (s i) - z i - c) ≤ n / 2 * (m - c) := by
    let R := fun i => z i + c < z (s i)
    let e := fun i => if R i ∧ ¬ R (s i) then 1 else 0
    let φ := fun i => if R i then z i else 0
    have hc : (∑ i ∈ I, e i) + (∑ i ∈ I, e i) ≤ n := by
      conv_lhs => rhs; rw [← shift e]
      rw [← sum_add_distrib]
      calc
        _ ≤ ∑ _i ∈ I, 1 := by
          refine sum_le_sum fun i _ => ?_
          simp only [e]
          split_ifs <;> omega
        _ = n := by simp [I]
    have hs : (∑ i ∈ I, e i) ≤ n / 2 := by omega
    refine le_trans ?_ (Nat.mul_le_mul_right (m-c) hs)
    refine Nat.le_of_add_le_add_right (b := ∑ i ∈ I, φ i) ?_
    conv_rhs => rw [← shift φ]
    rw [← sum_add_distrib, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi' := hz (s i) (mem_range.mpr (Nat.mod_lt _ hn))
    simp only [φ, e, R]
    split_ifs <;> simp only [one_mul, zero_mul] <;> omega
  have upper : ∀ x y, ok x y → F x y ≤ v := by
    intro x y hxy
    have hrev : (∑ i ∈ I, (y i - y (s i) - b)) =
        ∑ i ∈ I, ((q - y (s i)) - (q - y i) - b) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := (hxy i hi).2.1
      omega
    dsimp only [F, v]
    rw [sum_add_distrib, hrev, Nat.mul_add]
    exact Nat.add_le_add (one x p a fun i hi => (hxy i hi).1)
      (one (fun i => q - y i) q b fun _ _ => Nat.sub_le ..)
  refine ⟨upper, ?_⟩
  let x := fun i : ℕ => if i % 2 = 0 then 0 else p
  let y := fun i : ℕ => if i % 2 = 0 then q else 0
  have fit : ok x y := by
    intro i _
    dsimp only [x,y]
    split <;> omega
  refine ⟨x, y, fit, le_antisymm (upper x y fit) ?_⟩
  let E := (range (n / 2)).image (fun i => 2*i)
  have hE : E ⊆ I := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := mem_range.mp hj; omega)
  have ce : E.card = n / 2 := by
    dsimp only [E]
    rw [card_image_of_injective _ (by intro i j hij; change 2*i = 2*j at hij; omega), card_range]
  dsimp only [F]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => Nat.zero_le _))
  apply le_of_eq
  calc
    v = ∑ _i ∈ E, ((p-a) + (q-b)) := by simp [v, ce]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have hj' := mem_range.mp hj
      have hs : s (2*j) = 2*j+1 := Nat.mod_eq_of_lt (by omega)
      simp [x, y, hs]
