import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

theorem Conjectures.ArxivProblems.CoverForecastmass : (∀ n : ℕ,
letI := Classical.propDecidable
∀ (M ε : ℝ) (w : ℕ → ℝ) (u : Fin n → ℝ),
0 < ε → ε < 1 → w 0 = M → 1 ≤ w n →
(∀ i : Fin n, 0 ≤ u i ∧ u i ≤ 1 ∧ w (i.val+1) ≤ (1-ε*u i)*w i.val) →
ε * (∑ i, u i) ≤ Real.log M) := by
  intro n M ε w u he he' h0 hn hu
  let v (j : ℕ) := if h : j < n then u ⟨j,h⟩ else 0
  have est (k : ℕ) (hk : k ≤ n) :
      w k ≤ Real.exp (-(ε * ∑ j ∈ Finset.range k, v j)) * max M 0 := by
    induction k with
    | zero => simpa [h0] using (le_max_left M 0)
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      have ht := hu i
      have ht' : 0 ≤ 1-ε*u i := by linarith [mul_le_mul_of_nonneg_left ht.2.1 he.le]
      have t : 1-ε*u i ≤ Real.exp (-(ε*u i)) := by
        linarith [Real.add_one_le_exp (-(ε*u i))]
      rw [Finset.sum_range_succ, mul_add, neg_add, Real.exp_add, mul_comm (Real.exp _), mul_assoc,
        show v k = u i from dif_pos hk]
      exact ht.2.2.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) ht').trans
        (mul_le_mul_of_nonneg_right t (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))))
  have e := hn.trans (est n le_rfl)
  rw [← Fin.sum_univ_eq_sum_range v n, show (fun i : Fin n => v i.val) = u by
    funext i; exact dif_pos i.isLt, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)] at e
  have hM : Real.exp (ε * ∑ i, u i) ≤ M := by
    exact (le_max_iff.mp (by simpa using e)).resolve_right (not_le.mpr (Real.exp_pos _))
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hM)).mpr hM

