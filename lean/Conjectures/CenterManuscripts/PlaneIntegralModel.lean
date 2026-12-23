import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation

theorem Conjectures.CenterManuscripts.PlaneIntegralModel : (by
  classical
  exact ∀ p : MvPolynomial (Fin 2) ℚ, ∃ (q : MvPolynomial (Fin 2) ℤ) (m : ℚ), m ≠ 0 ∧ MvPolynomial.map (Int.castRingHom ℚ) q = MvPolynomial.C m * p ∧ q.totalDegree ≤ p.totalDegree ∧ ∀ x y : ℚ, MvPolynomial.aeval ![x,y] q = 0 ↔ MvPolynomial.aeval ![x,y] p = 0) := by
  intro p
  have clearD : ∃ (q : MvPolynomial (Fin 2) ℤ) (m : ℤ), (m : ℚ) ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) q = MvPolynomial.C (m : ℚ) * p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨MvPolynomial.C a.num, a.den, ?_, ?_⟩
      · simp [a.den_ne_zero]
      · rw [MvPolynomial.map_C, ← map_mul]
        simp
    | add p q hp hq =>
      obtain ⟨u, m, hm, hu⟩ := hp
      obtain ⟨v, n, hn, hv⟩ := hq
      refine ⟨MvPolynomial.C n * u + MvPolynomial.C m * v, m * n, ?_, ?_⟩
      · rw [Int.cast_mul]
        exact mul_ne_zero hm hn
      · rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
            hu, hv, Int.cast_mul, map_mul, mul_add]
        simp only [Int.coe_castRingHom, mul_left_comm, mul_comm]
    | mul_X p i hp =>
      obtain ⟨u, m, hm, hu⟩ := hp
      exact ⟨u * MvPolynomial.X i, m, hm, by rw [map_mul, hu, MvPolynomial.map_X, mul_assoc]⟩
  obtain ⟨q, m, hm, hq⟩ := clearD
  refine ⟨q, m, hm, hq, ?_, ?_⟩
  · have hs : (MvPolynomial.map (Int.castRingHom ℚ) q).support = q.support :=
      MvPolynomial.support_map_of_injective q Int.cast_injective
    have hd : q.totalDegree = (MvPolynomial.map (Int.castRingHom ℚ) q).totalDegree := by
      unfold MvPolynomial.totalDegree
      rw [hs]
    rw [hd, hq]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C, zero_add]
  · intro x y
    have he : MvPolynomial.aeval ![x,y] q =
        MvPolynomial.eval ![x,y] (MvPolynomial.map (Int.castRingHom ℚ) q) :=
      MvPolynomial.eval₂_eq_eval_map (Int.castRingHom ℚ) _ q
    rw [he, hq, map_mul, MvPolynomial.eval_C, mul_eq_zero, or_iff_right hm]
    rfl
