import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes

/-
SPDX-License-Identifier: Apache-2.0
Adapt the row norm estimate with the archived Taylor probe module.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

private lemma column_norm {σ : Type} [Finite σ] (J : ℕ) (p : MvPolynomial σ ℤ) :
    ∑ c : Mon σ J, ‖coeff c.val p‖ ≤ ‖p‖ := by
  classical
  let e : Mon σ J ↪ (σ →₀ ℕ) := ⟨Mon.val, fun _ _ ↦ Mon.ext⟩
  rw [norm_eq_sum_of_support_subset
    (show p.support ⊆ p.support ∪ Finset.univ.map e from Finset.subset_union_left)]
  exact (Finset.sum_map Finset.univ e (fun d ↦ ‖coeff d p‖)).symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ norm_nonneg _)

variable (g : JetAgreement)

private lemma R_nn : 0 ≤ g.R := (Real.exp_pos _).le

private lemma q_norm (a : Bool) : ‖g.plan.q a‖ ≤ exp g.R := by
  cases a
  · rw [show g.plan.q false = 1 from rfl, norm_one]
    exact Real.one_le_exp g.R_nn
  · exact g.norm

variable (T : ℕ)

theorem probe_row_l1_bound (hT : 0 < T)
    {z : g.σ → ℤ} {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r)
    (a : Bool) {A : ℝ} (hA : ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K) (b : g.Row T) :
    ∑ c, ‖g.full T z a b c‖ ≤
      exp (T * g.R + ((A + g.rate a + g.margin / 2) * g.K * T) * r) := by
  obtain ⟨a', i⟩ := b
  simp only [full, Plan.S, Matrix.of_apply]
  by_cases ha : a' = a
  swap
  · simp only [ite_eq_right ha, norm_zero, Finset.sum_const_zero]
    exact (Real.exp_pos _).le
  subst a'
  simp only [↓reduceIte]
  let t := T - 2 * g.depth T
  have ht : t ≤ T := Nat.sub_le ..
  refine (column_norm ..).trans ((norm_translate_le hr hz _).trans ?_)
  rw [Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hr))
    (Real.exp_pos _).le (Real.exp_pos _).le
  · refine (norm_mul_le ..).trans ?_
    rw [norm_monomial, norm_one, mul_one, Real.exp_nat_mul]
    exact (norm_pow_le _ t).trans ((pow_le_pow_left₀ (norm_nonneg _) (g.q_norm a) t).trans
      (pow_le_pow_right₀ (Real.one_le_exp g.R_nn) ht))
  · refine (Nat.cast_le.mpr ((totalDegree_mul ..).trans (add_le_add
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_right _ ht))
      ((totalDegree_monomial_le ..).trans i.le)))).trans ?_
    rw [Nat.cast_add, Nat.cast_mul]
    linear_combination (T : ℝ) * hA + g.L_le T hT a

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
