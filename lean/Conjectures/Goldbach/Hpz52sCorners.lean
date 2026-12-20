import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz52sCorners : (by
  classical
  exact
    ∀ (T : Finset ℕ) (w x y : ℕ → ℝ),
      (∀ i ∈ T, 0 ≤ w i ∧ |x i| = 1 ∧ |y i| = 1) →
      let C := fun u v : ℝ => ∑ i ∈ T, if x i = u ∧ y i = v then w i else 0
      IsLeast {z : ℝ | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧
        z = ∑ i ∈ T, w i * (1-a*x i) * (1-b*y i)}
        (4 * min (min (C 1 1) (C 1 (-1))) (min (C (-1) 1) (C (-1) (-1))))) := by
  classical
  intro T w x y h C
  let m := min (min (C 1 1) (C 1 (-1))) (min (C (-1) 1) (C (-1) (-1)))
  have signs (t : ℝ) (ht : |t| = 1) : t = 1 ∨ t = -1 := by
    rcases le_total 0 t with e|e
    · exact Or.inl ((abs_of_nonneg e).symm.trans ht)
    · rw [abs_of_nonpos e] at ht
      right
      linarith
  have expand (a b : ℝ) :
      (∑ i ∈ T, w i * (1-a*x i) * (1-b*y i)) =
        (1-a)*(1-b)*C 1 1 + (1-a)*(1+b)*C 1 (-1) +
        (1+a)*(1-b)*C (-1) 1 + (1+a)*(1+b)*C (-1) (-1) := by
    unfold C
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨_,hx,hy⟩ := h i hi
    rcases signs _ hx with ex|ex <;> rcases signs _ hy with ey|ey <;>
      norm_num [ex,ey] <;> ring
  constructor
  · change ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ 4*m = _
    have opt (u v : ℝ) : min u v = u ∨ min u v = v := by
      rcases le_total u v with e|e
      · exact Or.inl (min_eq_left e)
      · exact Or.inr (min_eq_right e)
    unfold m
    rcases opt (min (C 1 1) (C 1 (-1))) (min (C (-1) 1) (C (-1) (-1))) with e|e <;> rw [e]
    · rcases opt (C 1 1) (C 1 (-1)) with r|r <;> rw [r]
      · refine ⟨-1,-1,by norm_num,by norm_num,?_⟩
        rw [expand]; ring
      · refine ⟨-1,1,by norm_num,by norm_num,?_⟩
        rw [expand]; ring
    · rcases opt (C (-1) 1) (C (-1) (-1)) with r|r <;> rw [r]
      · refine ⟨1,-1,by norm_num,by norm_num,?_⟩
        rw [expand]; ring
      · refine ⟨1,1,by norm_num,by norm_num,?_⟩
        rw [expand]; ring
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    rw [expand]
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
    have u : m ≤ C 1 1 ∧ m ≤ C 1 (-1) := le_min_iff.mp (min_le_left _ _)
    have v : m ≤ C (-1) 1 ∧ m ≤ C (-1) (-1) := le_min_iff.mp (min_le_right _ _)
    change 4*m ≤ _
    rw [show 4*m = (1-a)*(1-b)*m+(1-a)*(1+b)*m+(1+a)*(1-b)*m+(1+a)*(1+b)*m by ring]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left u.1 (mul_nonneg (by linarith) (by linarith)))
      (mul_le_mul_of_nonneg_left u.2 (mul_nonneg (by linarith) (by linarith))))
      (mul_le_mul_of_nonneg_left v.1 (mul_nonneg (by linarith) (by linarith))))
      (mul_le_mul_of_nonneg_left v.2 (mul_nonneg (by linarith) (by linarith)))
