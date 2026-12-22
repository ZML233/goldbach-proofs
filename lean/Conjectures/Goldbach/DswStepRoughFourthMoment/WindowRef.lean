import Conjectures.Goldbach.DswStepRoughFourthMoment.CoreTransfer
import Mathlib.Algebra.BigOperators.Intervals

section
-- WindowRef

open Finset

theorem Score5Ref.DswCoprimeDivisorWindowInversion : (by
  classical
  exact ∀ (L B : ℕ) (d u v : ℕ → ℂ), 1 ≤ L → L ≤ B →
    (∀ k ≤ B + L - 1, d k = d (B + L - 1 - k)) →
    let conv := fun (f g : ℕ → ℂ) (r : ℕ) => ∑ i ∈ Finset.range (r+1), f i * g (r-i)
    let C := conv u (fun k => d k - (if k = 0 then 0 else d (k-1)))
    (∀ r : ℕ, conv v u r = if r = 0 then 1 else 0) →
    (∑ r ∈ Finset.Icc L B, C r) =
      ∑ i ∈ Finset.Icc 1 B, u i * ∑ l ∈ Finset.Ico (L-i) (L+i), conv v C l) := by
  intro L B d u v hL hB hs conv C h
  let e (k : ℕ) := d k - (if k = 0 then 0 else d (k-1))
  have hm (f g : ℕ → ℂ) : PowerSeries.mk (conv f g) = .mk f * .mk g := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n).symm
  have hv : PowerSeries.mk (conv v u) = 1 := by
    ext n
    rw [PowerSeries.coeff_mk, h, PowerSeries.coeff_one]
  have he : conv v C = e := by
    have he' : PowerSeries.mk (conv v (conv u e)) = PowerSeries.mk e := by
      rw [hm, hm, ← mul_assoc, ← hm, hv, one_mul]
    ext n
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) he'
  let F (j : ℕ) := ∑ l ∈ range j, e l
  have hf (j : ℕ) : F (j+1) = d j := by
    unfold F
    rw [sum_range_succ']
    simp only [e, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rw [sum_range_sub]
    simp
  have hp (k : ℕ) (hk : k ≤ B + 1) :
      ∑ r ∈ range k, C r = ∑ i ∈ range (B+1), u i * F (k-i) := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [sum_range_succ, ih (by omega)]
      change _ + (∑ i ∈ range (k+1), u i * e (k-i)) = _
      have hi : (∑ i ∈ range (k+1), u i * e (k-i)) =
          ∑ i ∈ range (B+1), if i ≤ k then u i * e (k-i) else 0 := by
        rw [← sum_filter]
        congr 1
        ext i
        simp only [mem_range, mem_filter]
        omega
      rw [hi, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hki : i ≤ k
      · rw [ite_eq_left hki, show k+1-i = k-i+1 by omega, ← mul_add]
        simp [F, sum_range_succ]
      · rw [ite_eq_right hki, show k+1-i = k-i by omega, add_zero]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub C (by omega),
    hp _ le_rfl, hp L (by omega), ← sum_sub_distrib, he]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
  simp only [sum_range_one, Nat.sub_zero, add_zero, Ico_self, sum_empty, mul_zero, sub_zero]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [sum_Ico_eq_sub _ (by omega), mul_sub]
  change u i * F (B + 1 - i) - _ = u i * F (L + i) - _
  rw [show B+1-i = B-i+1 by omega, show L+i = (L+i-1)+1 by omega, hf, hf,
    hs (B-i) (by omega), show B+L-1-(B-i) = L+i-1 by omega]
end
