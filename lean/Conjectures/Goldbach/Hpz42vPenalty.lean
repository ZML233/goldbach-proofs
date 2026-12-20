import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz42vPenalty : (by
  classical
  exact
    ∀ (T : Finset ℕ) (f g : ℕ → ℕ),
      let A := fun y => T.filter (fun t => f t = y)
      let I := fun y => (A y).image g
      let c := fun y i => (((A y).filter (fun t => g t = i)).card : ℤ)
      (∑ y ∈ T.image f, ((A y).card : ℤ)^2) +
        (∑ y ∈ T.image f, ∑ i ∈ I y, ∑ j ∈ (I y).filter (fun j => i < j), (c y i - c y j)^2) =
        ∑ y ∈ T.image f, ((I y).card : ℤ) * ∑ i ∈ I y, (c y i)^2) := by
  classical
  intro T f g A I c
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have hc : (∑ i ∈ I y, c y i) = ((A y).card : ℤ) := by
    have e := Finset.sum_card_fiberwise_eq_card_filter (A y) (I y) g
    rw [Finset.filter_true_of_mem (fun i hi => Finset.mem_image_of_mem g hi)] at e
    unfold c
    exact_mod_cast e
  rw [← hc]
  generalize I y = S
  generalize c y = a
  let P := fun i j => if i < j then (a i - a j)^2 else (0 : ℤ)
  simp only [Finset.sum_filter]
  have eq : (∑ i ∈ S, ∑ j ∈ S, P i j) + (∑ i ∈ S, ∑ j ∈ S, P i j) =
      ∑ i ∈ S, ∑ j ∈ S, (a i - a j)^2 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold P
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst j; simp
    · simp [h,not_lt.mpr h.le]; ring
  have e : (∑ i ∈ S, ∑ j ∈ S, (a i - a j)^2) =
      2 * ((S.card : ℤ) * ∑ i ∈ S, (a i)^2) - 2 * (∑ i ∈ S, a i)^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  unfold P at eq
  omega
