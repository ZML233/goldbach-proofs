import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
open Finset

theorem Conjectures.Goldbach.XioqigeCircleToolkitV2 : (by
  classical
  exact
    let S := fun m : ℕ =>
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    (∀ m : ℕ, 1 ≤ S m) ∧ S 1 = 1 ∧
      (∀ m n : ℕ, m ∣ n → n ≠ 0 → S m ≤ S n) ∧
      (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → S (m * n) = S m * S n)) := by
  classical
  intro S
  let f := fun p : ℕ => ((p:ℝ)-1) / ((p:ℝ)-2)
  let D := fun m : ℕ => m.primeFactors.filter (fun p => 2 < p)
  have bound (p) (hp : 2 < p) : 1 ≤ f p := by
    have h : (2:ℝ)<p := by exact_mod_cast hp
    exact (le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
  have one (m : ℕ) : 1 ≤ S m := one_le_prod₀ (fun p h => bound p (mem_filter.mp h).2)
  refine ⟨one,by simp [S],?_,?_⟩
  · intro m n d hn
    have sub : D m ⊆ D n := filter_subset_filter _ (Nat.primeFactors_mono d hn)
    change S m ≤ ∏ p ∈ D n, f p
    rw [←prod_sdiff sub]
    have u : 1 ≤ ∏ p ∈ D n \ D m, f p :=
      one_le_prod₀ (fun p h => bound p (mem_filter.mp (mem_sdiff.mp h).1).2)
    exact le_mul_of_one_le_left (zero_le_one.trans (one m)) u
  intro m n hm hn co
  unfold S
  rw [Nat.primeFactors_mul hm hn,filter_union,prod_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) co.disjoint_primeFactors)]
