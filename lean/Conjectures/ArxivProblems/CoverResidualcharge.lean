import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

theorem Conjectures.ArxivProblems.CoverResidualcharge : (∀ n : ℕ,
letI := Classical.propDecidable
∀ (m : ℕ) (w : Fin m → ℝ) (c : Fin m → Fin n → ℝ) (a : ℝ),
0 < m → (∀ i, 0 < w i) → (∀ i, a*n < ∑ j, c i j) →
∃ j, (∑ i, w i*(1-c i j)) < (1-a)*∑ i, w i) := by
  intro n m w c a hm hw hc
  by_contra! h
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have u := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_comm (f := fun j i => w i * (1-c i j))] at u
  have r : (∑ i, ∑ j, w i * (1-c i j)) < ∑ i, (n:ℝ)*((1-a)*w i) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [mul_lt_mul_of_pos_left (hc i) (hw i)]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at r
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at u
  exact (not_lt.mpr u) r

