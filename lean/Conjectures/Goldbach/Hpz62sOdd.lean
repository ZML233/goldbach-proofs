import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz62sOdd : (by
  classical
  exact
    ∀ (n m : ℕ) (s : Fin n → Fin n) (x : Fin n → ℝ)
        (h : Fin m → Fin n → ℝ) (w : Fin m → ℝ),
      Function.Involutive s → (∀ k i, h k (s i) = -h k i) →
      let d := fun i => x i - x (s i)
      let E := fun i j => (∑ k, w k * h k i * h k j) -
        (if i = j then 1 else 0) + (if s i = j then 1 else 0)
      4 * ((∑ k, w k * (∑ i, h k i * x i)^2) - (∑ i, (x i)^2) +
        (∑ i, x i * x (s i))) = ∑ i, ∑ j, E i j * d i * d j) := by
  classical
  intro n m s x h w hs neg d E
  let e : Equiv.Perm (Fin n) := ⟨s,s,hs,hs⟩
  have shift (f : Fin n → ℝ) : (∑ i, f (s i)) = ∑ i, f i := Equiv.sum_comp e f
  have proj (k) : (∑ i, h k i * d i) = 2 * ∑ i, h k i * x i := by
    have a := shift (fun i => h k i*x i)
    simp only [neg,neg_mul,Finset.sum_neg_distrib] at a
    unfold d
    simp only [mul_sub,Finset.sum_sub_distrib]
    linarith
  have row (i) : (∑ j, E i j*d i*d j) =
      (∑ k, w k*h k i*d i*(∑ j, h k j*d j)) - d i^2 - d i^2 := by
    unfold E
    simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_mul,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have a : d (s i) = -d i := by unfold d;rw [hs i,neg_sub]
    rw [a]
    simp only [Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
    ring
  have energy : (∑ i, d i^2) = 2*(∑ i, x i^2)-2*(∑ i, x i*x (s i)) := by
    unfold d
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
    rw [shift (fun i => x i^2)]
    ring
  simp_rw [row]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,energy,Finset.sum_comm]
  have eq (k) : (∑ i, w k*h k i*d i*(∑ j, h k j*d j)) = 4*(w k*(∑ i, h k i*x i)^2) := by
    rw [← Finset.sum_mul]
    simp only [mul_assoc,← Finset.mul_sum,proj]
    ring
  simp_rw [eq]
  rw [← Finset.mul_sum]
  ring
