import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz46sSlack : (by
  classical
  exact
    ∀ (V E Z : Finset ℕ) (s t : ℕ → ℕ) (a b w : ℕ → ℚ),
      Z ⊆ V → (∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ 0 ≤ w e) →
      (∀ i ∈ V, 0 ≤ a i ∧ 0 ≤ b i) →
      let d := fun i => a i + (∑ e ∈ E.filter (fun e => t e = i), w e) -
        (∑ e ∈ E.filter (fun e => s e = i), w e) - b i
      let C := fun U W : Finset ℕ => ∑ e ∈ E.filter (fun e => s e ∈ U ∧ t e ∈ W), w e
      (∑ i ∈ V \ Z, a i) + (∑ i ∈ Z, b i) + C Z (V \ Z) + (∑ i ∈ V, max (d i) 0) =
        (∑ i ∈ V, a i) + (∑ i ∈ V \ Z, max (d i) 0) +
        (∑ i ∈ Z, max (-d i) 0) + C (V \ Z) Z) := by
  classical
  intro V E Z s t a b w hz he _ d C
  have bal : (∑ i ∈ Z, d i) =
      (∑ i ∈ Z, a i) - (∑ i ∈ Z, b i) + C (V \ Z) Z - C Z (V \ Z) := by
    unfold d C
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_fiberwise_eq_sum_filter]
    have a' : (∑ e ∈ E.filter (fun e => t e ∈ Z), w e) -
        (∑ e ∈ E.filter (fun e => s e ∈ Z), w e) =
        (∑ e ∈ E.filter (fun e => s e ∈ V \ Z ∧ t e ∈ Z), w e) -
        ∑ e ∈ E.filter (fun e => s e ∈ Z ∧ t e ∈ V \ Z), w e := by
      simp only [Finset.sum_filter,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e h
      have := he e h
      by_cases x : s e ∈ Z <;> by_cases y : t e ∈ Z <;> simp [x,y,this.1,this.2.1]
    linarith
  have eq : (∑ i ∈ Z, max (d i) 0) - (∑ i ∈ Z, max (-d i) 0) = ∑ i ∈ Z, d i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [max_def]
    split_ifs <;> linarith
  have h1 := Finset.sum_sdiff (f := a) hz
  have h2 := Finset.sum_sdiff (f := fun i => max (d i) 0) hz
  linarith
