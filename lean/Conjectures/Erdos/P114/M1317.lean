import Conjectures.Erdos.P114.M1027
open Inclusion
namespace EHP
def trigWitnessStepCheck (a b : Interval Dyadic × Interval Dyadic) : Bool :=
  intervalEnclosureCheck ((a.1.mul cosineStepEnclosure).add (a.2.mul sineStepEnclosure)) b.1 &&
  intervalEnclosureCheck ((a.2.mul cosineStepEnclosure).sub (a.1.mul sineStepEnclosure)) b.2
def TrigWitnessValid (k : ℕ) (a : Interval Dyadic × Interval Dyadic) : Prop :=
  Real.sin ((k : ℝ) * Real.pi / 256) ∈ a.1 ∧
    Real.cos ((k : ℝ) * Real.pi / 256) ∈ a.2
theorem trigWitness_step (k : ℕ) (a b : Interval Dyadic × Interval Dyadic)
    (ha : TrigWitnessValid k a) (hcheck : trigWitnessStepCheck a b = true) :
    TrigWitnessValid (k + 1) b := by
  simp only [trigWitnessStepCheck, Bool.and_eq_true] at hcheck
  have heq : ((k + 1 : ℕ) : ℝ) * Real.pi / 256 =
      (k : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
  unfold TrigWitnessValid
  rw [heq, Real.sin_add, Real.cos_add]
  exact ⟨intervalEnclosureCheck_sound _ _ hcheck.1 _
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem ha.1 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ha.2 sineStepEnclosure_correct)),
    intervalEnclosureCheck_sound _ _ hcheck.2 _
      (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ha.2 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ha.1 sineStepEnclosure_correct))⟩
theorem trigWitness_zero : TrigWitnessValid 0 (.singleton 0, .singleton 1) := by
  exact trigGrid_correct 0
theorem complex_exp_from_trigWitness (k : ℕ) (a : Interval Dyadic × Interval Dyadic)
    (ha : TrigWitnessValid (k % 512) a) :
    (ComplexDyadicInterval.mk a.2 a.1).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) := by
  change _ ∈ a.2 ∧ _ ∈ a.1
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hk : (k : ℝ) = (k % 512 : ℕ) + 512 * (k / 512 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 512).symm
  have he : (k : ℝ) * Real.pi / 256 =
      ((k % 512 : ℕ) : ℝ) * Real.pi / 256 + ((k / 512 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hk]
    ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨ha.2, ha.1⟩
end EHP
