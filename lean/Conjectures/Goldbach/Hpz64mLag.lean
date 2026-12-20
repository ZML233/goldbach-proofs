import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz64mLag : (by
  classical
  exact
    ∀ (n d : ℕ) (b : ℕ → Fin d → ℝ) (r : ℕ → ℝ),
      let I := Finset.range n
      let U := fun h => ∑ i ∈ Finset.range (n-h), ∑ a, b i a * b (i+h) a
      let V := fun h => ∑ i ∈ Finset.range (n-h), r i * r (i+h)
      let C := fun (k : ℕ) (a : Fin d) => ∑ i ∈ I, if i ≤ k ∧ k-i < n then b i a * r (k-i) else 0
      (∑ k ∈ Finset.range (2*n), ∑ a, (C k a)^2) =
        U 0 * V 0 + 2 * ∑ h ∈ I.erase 0, U h * V h) := by
  classical
  intro n d b r I U V C
  have split (F : ℕ → ℕ → ℝ) (sym : ∀ i j, F i j = F j i) :
      (∑ i ∈ I, ∑ j ∈ I, F i j) =
        (∑ i ∈ I, F i i) + 2 * ∑ h ∈ I.erase 0, ∑ i ∈ Finset.range (n-h), F i (i+h) := by
    let g := fun i j => if i < j then F i j else 0
    have e (i j) : F i j = (if i = j then F i i else 0)+g i j+g j i := by
      rcases lt_trichotomy i j with l|rfl|l
      · simp [g,l,l.ne,not_lt.mpr l.le]
      · simp [g]
      simp [g,l,l.ne',not_lt.mpr l.le,sym j i]
    have r (i) (hi : i ∈ I) :
        (∑ j ∈ I, g i j) = ∑ h ∈ I.erase 0, if i < n-h then F i (i+h) else 0 := by
      unfold g
      rw [← Finset.sum_filter,← Finset.sum_filter]
      have a := Finset.mem_range.mp hi
      apply Finset.sum_bij (fun j _ => j-i)
      · intro j hj
        simp only [Finset.mem_filter,I,Finset.mem_range,Finset.mem_erase] at *
        omega
      · intro j hj k hk
        simp only [Finset.mem_filter,I,Finset.mem_range] at hj hk
        omega
      · intro h hh
        refine ⟨i+h,?_,?_⟩ <;> simp only [Finset.mem_filter,I,Finset.mem_range,Finset.mem_erase] at * <;> omega
      intro j hj
      rw [Nat.add_sub_of_le (Finset.mem_filter.mp hj).2.le]
    have u : (∑ i ∈ I, ∑ j ∈ I, g i j) =
        ∑ h ∈ I.erase 0, ∑ i ∈ Finset.range (n-h), F i (i+h) := by
      rw [Finset.sum_congr rfl r,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.sum_filter,show I.filter (fun i => i < n-h) = Finset.range (n-h) by
        ext i
        simp [I]
        omega]
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, ((if i = j then F i i else 0)+g i j+g j i) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq]
        rw [Finset.sum_comm (f := fun i j => g j i),u,Finset.sum_congr (s₁ := I)
          (f := fun i => if i ∈ I then F i i else 0) rfl (g := fun i => F i i) (by intro i hi;simp [hi])]
        ring
  let T := Finset.range (2*n)
  let P := fun i k => if i ≤ k ∧ k-i < n then r (k-i) else 0
  let B := fun i j => ∑ a, b i a*b j a
  let F := fun i j => B i j * ∑ k ∈ T, P i k*P j k
  have sym (i j) : F i j = F j i := by
    unfold F B
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have one (i h) (hi : i+h < n) : F i (i+h) = B i (i+h)*V h := by
    unfold F
    congr 1
    let A := T.filter fun k => i+h ≤ k ∧ k-i < n
    have l : (∑ k ∈ T, P i k*P (i+h) k) = ∑ k ∈ A, r (k-i)*r (k-(i+h)) := by
      unfold A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      unfold P
      split_ifs <;> first | rfl | omega | simp
    rw [l]
    unfold V
    apply Finset.sum_bij (fun k _ => k-(i+h))
    · intro k hk
      simp only [A,T,Finset.mem_filter,Finset.mem_range] at *
      omega
    · intro k hk j hj
      simp only [A,T,Finset.mem_filter,Finset.mem_range] at hk hj
      omega
    · intro j hj
      refine ⟨j+(i+h),?_,?_⟩ <;> simp only [A,T,Finset.mem_filter,Finset.mem_range] at * <;> omega
    intro k hk
    have := (Finset.mem_filter.mp hk).2.1
    rw [show k-(i+h)+h=k-i by omega,mul_comm]
  have lags (h) : (∑ i ∈ Finset.range (n-h), F i (i+h)) = U h*V h := by
    unfold U
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => one i h (by have := Finset.mem_range.mp hi;omega)
  have z := lags 0
  simp only [Nat.sub_zero,Nat.add_zero] at z
  have e (k a) : C k a = ∑ i ∈ I, b i a*P i k := by
    simp only [P,C,mul_ite,mul_zero]
  have row (k) : (∑ a, C k a^2) = ∑ i ∈ I, ∑ j ∈ I, B i j*(P i k*P j k) := by
    simp only [e,sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold B
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [row]
  rw [Finset.sum_comm]
  have collapse (i) : (∑ k ∈ T, ∑ j ∈ I, B i j*(P i k*P j k)) = ∑ j ∈ I, F i j := by
    rw [Finset.sum_comm]
    simp only [F,Finset.mul_sum]
  change (∑ i ∈ I, ∑ k ∈ T, ∑ j ∈ I, B i j*(P i k*P j k)) = _
  simp_rw [collapse]
  rw [split F sym,show (∑ i ∈ I, F i i)=U 0*V 0 from z]
  simp_rw [lags]
