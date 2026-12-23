import Mathlib
import Conjectures.CenterManuscripts.SobolevCubicInterior
import Conjectures.CenterManuscripts.SobolevOuterReversal

theorem Conjectures.CenterManuscripts.SobolevBothFailures : (by
  classical
  exact let O := fun (g h : ℝ) (n : ℕ) (p : Polynomial ℝ) => p.Monic ∧ p.natDegree = n ∧ ∀ q : Polynomial ℝ, q.natDegree < n → (∫ x in (-1 : ℝ)..1, p.eval x * q.eval x) / 2 + g * (p.eval 1 * q.eval 1 + p.eval (-1) * q.eval (-1)) + h * ((Polynomial.derivative p).eval 1 * (Polynomial.derivative q).eval 1 + (Polynomial.derivative p).eval (-1) * (Polynomial.derivative q).eval (-1)) = 0; let U := fun (p : Polynomial ℝ) (x : ℝ) => 1 ≤ x ∧ p.eval x = 0; (¬ ∀ g h : ℝ, 0 ≤ g → 0 < h → ∀ n : ℕ, 3 ≤ n → ∀ p, O g h n p → ∃ x : ℝ, p.eval x = 0 ∧ 1 ≤ |x|) ∧ (¬ ∀ g h : ℝ, 0 ≤ g → 0 < h → ∀ n : ℕ, 4 ≤ n → ∀ p q, O g h n p → O g h (n+1) q → (∃! x, U p x) → (∃! y, U q y) → ∀ x y, U p x → U q y → y ≤ x)) := by
  classical
  intro O U
  constructor
  · intro hall
    -- Cubic from SobolevCubicOrthogonal, using the common form in SobolevOuterReversal.
    have hc : O 0 (1/60) 3 (Polynomial.X^3 - Polynomial.C (9/11) * Polynomial.X) := by
      refine ⟨?_, ?_, ?_⟩
      · apply Polynomial.monic_X_pow_sub
        exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul_X (9/11 : ℝ) (by norm_num)]
          decide
      · apply SobolevForm.low_degree
        intro i hi a
        have hpoly : (Polynomial.X ^ 3 - Polynomial.C (9/11) * Polynomial.X : Polynomial ℝ) =
            Polynomial.monomial 3 1 + Polynomial.monomial 1 (-(9/11)) := by
          simp [← Polynomial.C_mul_X_pow_eq_monomial, sub_eq_add_neg]
        rw [hpoly, SobolevForm.add_left, SobolevForm.monomial_value, SobolevForm.monomial_value]
        interval_cases i <;> norm_num <;> ring
    obtain ⟨x,hx,hout⟩ := hall 0 (1/60) (by norm_num) (by norm_num) 3 (by decide) _ hc
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hx
    exact (Conjectures.CenterManuscripts.SobolevCubicInterior x hx).not_ge hout
  · intro hall
    obtain ⟨p,q,hp,hq,hu,hv,hlt⟩ := Conjectures.CenterManuscripts.SobolevOuterReversal
    obtain ⟨x,hx⟩ := hu.exists
    obtain ⟨y,hy⟩ := hv.exists
    exact (hlt x y hx hy).not_ge
      (hall 2 (1/20) (by norm_num) (by norm_num) 4 (by decide) p q hp hq hu hv x y hx hy)
