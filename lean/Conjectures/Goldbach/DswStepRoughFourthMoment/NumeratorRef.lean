import Mathlib.Tactic.Ring
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTuple

section
-- NumeratorRef



theorem Score5Ref.DswCoprimeRowNumerator : (by
  classical
  exact ∀ (K : Type) [Field K] (n : ℕ) (A t : Fin n → Polynomial K), 1 ≤ n →
    (∀ i, (A i).Monic ∧ 0 < (A i).natDegree ∧ IsCoprime (t i) (A i)) →
    (∀ i k, i ≠ k → IsCoprime (A i) (A k)) →
    let X := ∑ i : Fin n, t i * ∏ k ∈ Finset.univ.erase i, A k
    X ≠ 0 ∧ IsCoprime X (∏ i : Fin n, A i)) := by
  classical
  intro K _ n A t hn hA hpair X
  let f (i : Fin n) := t i * ∏ k ∈ Finset.univ.erase i, A k
  have h (i : Fin n) : IsCoprime X (A i) := by
    have ho : A i ∣ ∑ j ∈ Finset.univ.erase i, f j := by
      apply Finset.dvd_sum
      intro j hj
      apply dvd_mul_of_dvd_right
      exact Finset.dvd_prod_of_mem A (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩)
    obtain ⟨q, hq⟩ := ho
    have ht : IsCoprime (f i) (A i) :=
      (hA i).2.2.mul_left (IsCoprime.prod_left fun j hj =>
        hpair j i (Finset.mem_erase.mp hj).1)
    change IsCoprime (∑ j, f j) (A i)
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), hq]
    exact ht.add_mul_left_left q
  refine ⟨fun hx => ?_, IsCoprime.prod_right fun i _ => h i⟩
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨a,b,hab⟩ := h i
  rw [hx, mul_zero, zero_add] at hab
  have hu : IsUnit (A i) := ⟨⟨A i, b, (mul_comm _ _).trans hab, hab⟩, rfl⟩
  exact (hA i).2.1.ne' (Polynomial.natDegree_eq_zero_of_isUnit hu)
end
