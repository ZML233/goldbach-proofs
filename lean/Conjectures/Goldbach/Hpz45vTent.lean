import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz45vTent : (by
  classical
  exact
    ∀ m : ℕ, 0 < m →
      let I := Finset.Icc 1 (4*m)
      let a := fun i : ℕ => if i ≤ 2*m then (1 : ℤ) else -1
      let b := fun i : ℕ => if m < i ∧ i ≤ 3*m then (1 : ℤ) else -1
      (∑ i ∈ I, a i) = 0 ∧ (∑ i ∈ I, b i) = 0 ∧
        2 * (∑ i ∈ I, b i * ∑ j ∈ Finset.Icc 1 i, a j) = 4 * (m : ℤ)^2) := by
  classical
  intro m hm I a b
  have shift (n : ℕ) (f : ℕ → ℤ) : (∑ i ∈ Finset.Icc 1 n, f i) =
      ∑ j ∈ Finset.range n, f (j+1) := by
    symm
    apply Finset.sum_bij' (fun j _ => j+1) (fun i _ => i-1)
    · intro j _; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro j _; rfl
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  have block (f : ℕ → ℤ) : (∑ i ∈ I, f i) =
      ∑ j ∈ Finset.range m, (f (j+1) + f (m+j+1) + f (2*m+j+1) + f (3*m+j+1)) := by
    unfold I
    rw [shift, show 4*m = 3*m+m by omega, Finset.sum_range_add,
      show 3*m = 2*m+m by omega, Finset.sum_range_add,
      show 2*m = m+m by omega, Finset.sum_range_add]
    simp only [Finset.sum_add_distrib]
  have pref (i : ℕ) : (∑ j ∈ Finset.Icc 1 i, a j) =
      2 * (min i (2*m) : ℕ) - (i : ℤ) := by
    rw [shift]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ,ih]
      unfold a
      split <;> omega
  constructor
  · unfold I
    rw [pref]
    omega
  constructor
  · rw [block]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    unfold b
    split_ifs <;> omega
  · rw [block]
    have eq : (∑ j ∈ Finset.range m,
        ((b (j+1) * ∑ i ∈ Finset.Icc 1 (j+1), a i) +
        (b (m+j+1) * ∑ i ∈ Finset.Icc 1 (m+j+1), a i) +
        (b (2*m+j+1) * ∑ i ∈ Finset.Icc 1 (2*m+j+1), a i) +
        (b (3*m+j+1) * ∑ i ∈ Finset.Icc 1 (3*m+j+1), a i))) =
        ∑ _j ∈ Finset.range m, 2 * (m : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [pref,b]
      split_ifs <;> omega
    rw [eq, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
