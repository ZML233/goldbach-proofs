import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.AiFoundations.ReluPairwiseLift : (by
  classical
  exact
    ∀ n p q : ℕ, ∀ a b : Fin p → Fin n, ∀ u : Fin q → Fin p → ℝ, ∀ v : Fin q → ℝ,
    ∃ m : ℕ, ∃ W : Fin m → Fin n → ℝ, ∃ U : Fin q → Fin m → ℝ,
    ∀ x : Fin n → ℝ,
    (∑ j, v j * max 0 (∑ k, u j k * max (x (a k)) (x (b k)))) =
    ∑ j, v j * max 0 (∑ k, U j k * max 0 (∑ l, W k l * x l))) := by
  classical
  intro n p q a b u v
  let T := Fin p ⊕ Fin p ⊕ Fin p
  let e := Fintype.equivFin T
  let d (r l : Fin n) : ℝ := if r = l then 1 else 0
  let W : T → Fin n → ℝ := Sum.elim (fun k l => d (a k) l - d (b k) l)
    (Sum.elim (fun k l => d (b k) l) (fun k l => -d (b k) l))
  let U (j : Fin q) : T → ℝ :=
    Sum.elim (u j) (Sum.elim (u j) (fun k => -u j k))
  refine ⟨Fintype.card T, W ∘ e.symm, fun j => U j ∘ e.symm, ?_⟩
  intro x
  have eval (r : Fin n) : (∑ l, d r l * x l) = x r := by
    simp [d, ite_mul]
  have pair (y z : ℝ) : max y z = max 0 (y - z) + max 0 z - max 0 (-z) := by
    simp only [max_def]
    split_ifs <;> linarith
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  rw [← Equiv.sum_comp e]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change _ = ∑ k : Fin p ⊕ Fin p ⊕ Fin p, U j k * max 0 (∑ l, W k l * x l)
  simp only [Fintype.sum_sum_type, U, W, Sum.elim_inl, Sum.elim_inr, sub_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, eval]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [pair, mul_sub, mul_add]
  simp only [sub_eq_add_neg, add_assoc]
