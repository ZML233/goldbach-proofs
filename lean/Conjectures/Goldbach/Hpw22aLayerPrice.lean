import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
theorem Conjectures.Goldbach.Hpw22aLayerPrice :
by
  classical
  exact
    ∀ (E : Finset ℕ) (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ E) →
      let near := fun (x : ℕ → ℚ) (z : ℕ → ℤ) =>
        (∀ i ∈ E, |(z i : ℚ) - x i| < 1) ∧
        ∀ A ∈ F, |∑ i ∈ A, ((z i : ℚ) - x i)| < 1
      ∀ (I : Finset ℕ) (Y : ℕ → ℕ → ℤ) (w : ℕ → ℚ),
      (∀ j ∈ I, 0 ≤ w j) → (∑ j ∈ I, w j) = 1 →
      let x := fun i => ∑ j ∈ I, w j * (Y j i : ℚ)
      (∀ j ∈ I, near x (Y j)) →
      ∀ (c : ℕ → ℚ) (a : Finset ℕ → ℚ) (t : Finset ℕ → ℤ),
      let cost := fun z : ℕ → ℚ => (∑ i ∈ E, c i * z i) +
        (∑ A ∈ F, a A * |(∑ i ∈ A, z i) - (t A : ℚ)|)
      ∃ j ∈ I, 0 < w j ∧ cost (fun i => (Y j i : ℚ)) ≤ cost x
:= by
  classical
  intro E F hFE near I Y w hw hsum x hn c a t cost
  let s (A : Finset ℕ) : ℚ := if (t A : ℚ) ≤ ∑ i ∈ A, x i then 1 else -1
  have absform (A : Finset ℕ) (hA : A ∈ F) (j : ℕ) (hj : j ∈ I) :
      |(∑ i ∈ A, (Y j i : ℚ)) - (t A : ℚ)| =
      s A * ((∑ i ∈ A, (Y j i : ℚ)) - (t A : ℚ)) := by
    let m : ℤ := ∑ i ∈ A, Y j i
    have hm : (m : ℚ) = ∑ i ∈ A, (Y j i : ℚ) := by simp [m]
    have he := (hn j hj).2 A hA
    rw [Finset.sum_sub_distrib, ← hm, abs_lt] at he
    by_cases ht : (t A : ℚ) ≤ ∑ i ∈ A, x i
    · have hq : ((t A : ℚ) - 1) < (m : ℚ) := by linarith [he.1]
      have hi : t A - 1 < m := by exact_mod_cast hq
      have hi' : t A ≤ m := by omega
      have hq' : (t A : ℚ) ≤ m := by exact_mod_cast hi'
      rw [← hm, abs_of_nonneg (sub_nonneg.mpr hq')]
      simp [s,ht]
    · have hq : (m : ℚ) < (t A : ℚ)+1 := by linarith [he.2]
      have hi : m < t A+1 := by exact_mod_cast hq
      have hi' : m ≤ t A := by omega
      have hq' : (m : ℚ) ≤ t A := by exact_mod_cast hi'
      rw [← hm, abs_of_nonpos (sub_nonpos.mpr hq')]
      simp [s,ht]
  have absx (A : Finset ℕ) :
      |(∑ i ∈ A, x i) - (t A : ℚ)| =
      s A * ((∑ i ∈ A, x i) - (t A : ℚ)) := by
    by_cases h : (t A : ℚ) ≤ ∑ i ∈ A, x i
    · simp [s,h,abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [s,h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
  have linear (A : Finset ℕ) (coef : ℕ → ℚ) :
      (∑ j ∈ I, w j * (∑ i ∈ A, coef i * (Y j i : ℚ))) =
      ∑ i ∈ A, coef i * x i := by
    simp only [Finset.mul_sum, x]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have block (A : Finset ℕ) (hA : A ∈ F) :
      (∑ j ∈ I, w j * (a A * |(∑ i ∈ A, (Y j i : ℚ)) - (t A : ℚ)|)) =
      a A * |(∑ i ∈ A, x i) - (t A : ℚ)| := by
    calc
      _ = ∑ j ∈ I, ((∑ i ∈ A, (a A * s A) * (w j * (Y j i : ℚ))) - w j * ((a A * s A) * (t A : ℚ))) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [absform A hA j hj]
        simp only [← Finset.mul_sum]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_comm]
        simp only [← Finset.mul_sum, x, absx]
        ring
  have havg : (∑ j ∈ I, w j * cost (fun i => (Y j i : ℚ))) = cost x := by
    dsimp only [cost]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [linear E c]
    congr 1
    rw [show (∑ j ∈ I, w j * (∑ A ∈ F, a A * |(∑ i ∈ A, (Y j i : ℚ)) - (t A : ℚ)|)) =
      ∑ A ∈ F, ∑ j ∈ I, w j * (a A * |(∑ i ∈ A, (Y j i : ℚ)) - (t A : ℚ)|) from by
        simp only [Finset.mul_sum]; exact Finset.sum_comm]
    exact Finset.sum_congr rfl block
  by_contra! h
  have hp : ∃ j ∈ I, 0 < w j := by
    by_contra! hn'
    have hz : (∑ j ∈ I, w j) = 0 := Finset.sum_eq_zero (fun j hj => le_antisymm (hn' j hj) (hw j hj))
    linarith
  obtain ⟨j,hj,hjp⟩ := hp
  have hlt : (∑ j ∈ I, w j * cost x) < ∑ j ∈ I, w j * cost (fun i => (Y j i : ℚ)) := by
    refine Finset.sum_lt_sum ?_ ⟨j,hj,?_⟩
    swap
    · exact mul_lt_mul_of_pos_left (h j hj hjp) hjp
    intro k hk
    by_cases hk' : 0 < w k
    · exact (mul_lt_mul_of_pos_left (h k hk hk') hk').le
    · have he : w k = 0 := le_antisymm (le_of_not_gt hk') (hw k hk)
      simp [he]
  rw [← Finset.sum_mul, hsum, one_mul, havg] at hlt
  exact (lt_irrefl _) hlt
