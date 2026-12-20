import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz45mRisk : (by
  classical
  exact
    ∀ (T I R : Finset ℕ) (E F : ℕ → Finset ℕ) (w p : ℕ → ℚ),
      T.Nonempty → (∀ i ∈ I, E i ⊆ T ∧ 0 ≤ w i) →
      (∀ t ∈ T, (∑ i ∈ I.filter (fun i => t ∈ E i), w i) ≤ 1) →
      (∀ j ∈ R, 0 ≤ p j ∧ ∀ i ∈ I, ¬ Disjoint (E i) (F j)) →
      (∑ j ∈ R, p j) = 1 →
      ∃ t ∈ T, (∑ i ∈ I, w i) ≤ (T.card : ℚ) * ∑ j ∈ R.filter (fun j => t ∈ F j), p j) := by
  classical
  intro T I R E F w p ht hw hc hp hs
  let q (t : ℕ) := ∑ j ∈ R.filter (fun j => t ∈ F j), p j
  have mass (j : ℕ) (hj : j ∈ R) : (∑ i ∈ I, w i) ≤ ((T ∩ F j).card : ℚ) := by
    let U := T ∩ F j
    calc
      _ ≤ ∑ i ∈ I, ∑ t ∈ U, if t ∈ E i then w i else 0 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨t,h₁,h₂⟩ := not_disjoint_iff.mp ((hp j hj).2 i hi)
        have hh : t ∈ U := mem_inter.mpr ⟨(hw i hi).1 h₁,h₂⟩
        have a := single_le_sum (f:=fun t => if t ∈ E i then w i else 0)
          (fun t _ => by split <;> first | exact (hw i hi).2 | exact le_rfl) hh
        simpa only [if_pos h₁] using a
      _ ≤ ∑ t ∈ U, (1:ℚ) := by
        rw [sum_comm]
        exact sum_le_sum (fun t h => by rw [← sum_filter];exact hc t (mem_inter.mp h).1)
      _ = _ := by simp [U]
  have he : (∑ i ∈ I, w i) ≤ ∑ t ∈ T, q t := by
    have hh := sum_le_sum (s:=R) (fun j hj => mul_le_mul_of_nonneg_right (mass j hj) (hp j hj).1)
    rw [← mul_sum,hs,mul_one] at hh
    apply hh.trans
    apply le_of_eq
    simp only [q,sum_filter]
    rw [sum_comm (s:=T)]
    apply sum_congr rfl
    intro j hj
    rw [← sum_filter,sum_const,nsmul_eq_mul,show T.filter (fun t => t ∈ F j) = T ∩ F j by ext; simp]
  obtain ⟨t,h₁,h₂⟩ := exists_max_image T q ht
  refine ⟨t,h₁,he.trans ?_⟩
  have hl := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul] at hl
  exact hl
