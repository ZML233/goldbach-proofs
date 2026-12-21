import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset

theorem Conjectures.TwinPrimes.OddtwinLowSquareCoefficient : (by
  classical
  exact
    ∀ c : ℝ, 0 < c →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
    let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
    let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
        then wt n m x * (alt n m (V.erase x))^2 else 0
    ∀ (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)),
      (∑ x ∈ U, wt n m x) ≤ 24/1000 →
      (∑ V ∈ U.powerset, (-1:ℝ)^(U.card - V.card) * W n m V) =
        (-1:ℝ)^U.card * (c - ∑ x ∈ U, wt n m x)) := by
  classical
  intro c _ labels wt g alt W n m U h
  have low (S : Finset ↥(labels m)) (hs : S ⊆ U) :
      (∑ x ∈ S, wt n m x) ≤ 24/1000 := by
    apply le_trans _ h
    apply sum_le_sum_of_subset_of_nonneg hs
    intro x _ _
    unfold wt
    positivity
  have aa (V : Finset ↥(labels m)) (hv : V ⊆ U) :
      alt n m V = if V = ∅ then 1 else 0 := by
    unfold alt
    trans ∑ S ∈ V.powerset, (-1:ℝ)^S.card
    · apply sum_congr rfl
      intro S hs
      have q := low S ((mem_powerset.mp hs).trans hv)
      have z : g (∑ x ∈ S, wt n m x) = 1 := by
        unfold g
        rw [min_eq_left]
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 56/1000)]
        exact le_trans (by linarith) (le_max_left _ _)
      rw [z,mul_one]
    · have t := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := V))
      simpa using t
  have w (V : Finset ↥(labels m)) (hv : V ⊆ U) :
      W n m V = (if V = ∅ then c else 0) +
        ∑ x ∈ U, if V = {x} then wt n m x else 0 := by
    unfold W
    rw [aa V hv]
    congr 1
    · split <;> simp
    · have sub : (∑ x ∈ V, if V = {x} then wt n m x else 0) =
          ∑ x ∈ U, if V = {x} then wt n m x else 0 := by
        apply sum_subset hv
        intro x _ hx
        exact ite_eq_right (fun e => hx (by rw [e]; simp))
      rw [← sub]
      apply sum_congr rfl
      intro x hx
      have u : wt n m x ≤ 24/1000 := by
        simpa using low {x} (singleton_subset_iff.mpr (hv hx))
      have ne : V ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x,hx⟩
      rw [ite_eq_left u,aa _ ((erase_subset x V).trans hv)]
      by_cases e : V = {x} <;> simp [erase_eq_empty_iff,ne,e]
  calc
    _ = ∑ V ∈ U.powerset, ((if V = ∅ then (-1:ℝ)^U.card*c else 0) +
        ∑ x ∈ U, if V = {x} then -((-1:ℝ)^U.card*wt n m x) else 0) := by
      apply sum_congr rfl
      intro V hv
      rw [w V (mem_powerset.mp hv),mul_add,Finset.mul_sum]
      congr 1
      · by_cases e : V = ∅ <;> simp [e]
      · apply sum_congr rfl
        intro x hx
        by_cases e : V = {x}
        · have p := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
          have z : (-1:ℝ)^U.card = (-1:ℝ)^(U.card-1)*(-1) := by
            rw [← pow_succ, Nat.sub_add_cancel p]
          simp only [e,card_singleton,ite_true,z]
          ring
        · simp [e]
    _ = _ := by
      rw [sum_add_distrib,sum_comm (s := U.powerset) (t := U)]
      simp [sum_ite_eq',mem_powerset, singleton_subset_iff,← Finset.mul_sum,sub_eq_add_neg]
      ring
