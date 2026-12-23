import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Data.lean
   Original module: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Data -/
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

 
structure LocalData (R K : Type) (p : ℕ) [CommRing R] [Field K] where
  c : ℝ
  pos : 0 < c
  φ : R →+* K
  pi : K
  pi_spec : pi ^ (p - 1) = -(p : K)
  s : K
  s_spec : s ^ (p ^ 2) = (p : K)⁻¹ ^ (p - 1)

namespace LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p)

 
def beta : ℝ := D.c * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * Real.log p

theorem beta_pos [Fact p.Prime] : 0 < D.beta := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact mul_pos (mul_pos D.pos (div_pos (sub_pos.mpr hp) (pow_pos (lt_trans zero_lt_one hp) _)))
    (Real.log_pos hp)

 
def coeff (j : ℕ) : K := D.pi ^ j / j.factorial

section
variable [CharZero K]

 
def exp (n : ℕ) : PowerSeries K :=
  PowerSeries.rescale (D.pi * D.s ^ n) (PowerSeries.exp K)

theorem coeff_exp (n j : ℕ) :
    PowerSeries.coeff j (D.exp n) = D.coeff j * (D.s ^ n) ^ j := by
  simp only [exp, coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow, map_div₀,
    map_one, map_natCast]
  ring

variable [Fact p.Prime]

theorem pi_ne_zero : D.pi ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.pi_spec
  rw [h, zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at h'
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm

theorem coeff_ne_zero (j : ℕ) : D.coeff j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ D.pi_ne_zero) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)

theorem s_ne_zero : D.s ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.s_spec
  rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h'
  exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
