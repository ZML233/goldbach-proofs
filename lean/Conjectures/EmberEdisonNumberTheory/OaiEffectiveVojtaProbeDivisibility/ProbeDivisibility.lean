import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes

/-
SPDX-License-Identifier: Apache-2.0
Adapt the coefficient power divisibility argument and specialize it to the target probe.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Residual/HassePower.lean
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerProbes.lean
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan)

section Coefficients

variable {R σ : Type*} [CommSemiring R]

theorem dvd_coeff_pow (g : MvPolynomial σ R) (b : ℕ) (k : σ →₀ ℕ) :
    constantCoeff g ^ (b - k.degree) ∣ (g ^ b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ AddMonoidAlgebra.coeff _ i * AddMonoidAlgebra.coeff _ j
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      rw [map_zero, ← constantCoeff_eq]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj' : j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)


theorem dvd_coeff_pow_mul (q f : MvPolynomial σ R) (t j : ℕ) (k : σ →₀ ℕ)
    (hk : k.degree ≤ j) : constantCoeff q ^ (t - j) ∣ ((q ^ t) * f).coeff k := by
  classical
  rw [coeff_mul_apply]
  apply Finset.dvd_sum
  rintro ⟨i, l⟩ hil
  obtain rfl : i + l = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hil
  change _ ∣ AddMonoidAlgebra.coeff _ i * AddMonoidAlgebra.coeff _ l
  rw [map_add] at hk
  exact dvd_mul_of_dvd_left
    (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow q t i)) _

end Coefficients

theorem probe_target_divisibility : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ) (b : g.Row T) (c : g.Deep T),
  MvPolynomial.eval g.z₀ g.m₀ ^ (T - 3 * g.depth T) ∣ g.full T g.z₀ true b c) := by
  intro g T b c
  change _ ∣ g.plan.S T (g.depth T) g.z₀ true b c
  rw [Plan.S, Matrix.of_apply]
  split
  · rw [map_mul, map_pow]
    rw [show T - 3 * g.depth T = T - 2 * g.depth T - g.depth T by omega]
    obtain ⟨w, hw⟩ :=
      dvd_coeff_pow_mul (translate g.z₀ g.m₀) (translate g.z₀ (monomial b.2.val 1))
        (T - 2 * g.depth T) (g.depth T) c.val c.le
    refine ⟨w, ?_⟩
    simpa only [constantCoeff_translate, plan] using hw
  · exact dvd_zero _

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
