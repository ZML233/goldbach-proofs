import Mathlib

theorem Conjectures.CenterManuscripts.QuadLabelChoice : (by
  classical
  exact ∀ p q u v n : ℝ, 0 < n → (p^2*v^2+q^2*u^2-n^2)^2=4*p^2*q^2*u^2*v^2 → |p*v-q*u|=n ∨ |p*v+q*u|=n) := by
  intro p q u v n hn h
  have split :
      ((p*v-q*u)^2-n^2) * ((p*v+q*u)^2-n^2) = 0 := by
    linear_combination h
  have recover (r : ℝ) (hr : r^2 - n^2 = 0) : |r| = n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hr) with he | he
    · rw [he, abs_of_pos hn]
    · rw [he, abs_neg, abs_of_pos hn]
  exact (mul_eq_zero.mp split).imp (recover _) (recover _)
