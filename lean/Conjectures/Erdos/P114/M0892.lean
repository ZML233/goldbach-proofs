import Conjectures.Erdos.P114.M0761
open Inclusion
namespace EHP
structure ComplexDyadicInterval where
  re : Interval Dyadic
  im : Interval Dyadic
namespace ComplexDyadicInterval
def Contains (I : ComplexDyadicInterval) (z : ℂ) : Prop := z.re ∈ I.re ∧ z.im ∈ I.im
def mul (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im), (I.re.mul J.im).add (I.im.mul J.re)⟩
def conjugate (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re, I.im.neg⟩
theorem mul_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.mul J).Contains (z * w) := by
  simp only [Contains, mul, Complex.mul_re, Complex.mul_im]
  exact ⟨IntervalDyadicReal.sub_mem (IntervalDyadicReal.mul_mem hz.1 hw.1)
      (IntervalDyadicReal.mul_mem hz.2 hw.2),
    IntervalDyadicReal.add_mem (IntervalDyadicReal.mul_mem hz.1 hw.2)
      (IntervalDyadicReal.mul_mem hz.2 hw.1)⟩
theorem conjugate_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.conjugate.Contains (star z) :=
  ⟨hz.1, IntervalDyadicReal.neg_mem hz.2⟩
def expGrid (k : ℕ) : ComplexDyadicInterval :=
  ⟨(trigGrid (k % 512)).2, (trigGrid (k % 512)).1⟩
theorem expGrid_correct (k : ℕ) :
    (expGrid k).Contains (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) := by
  change _ ∈ (trigGrid (k % 512)).2 ∧ _ ∈ (trigGrid (k % 512)).1
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hk : (k : ℝ) = (k % 512 : ℕ) + 512 * (k / 512 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 512).symm
  have he : (k : ℝ) * Real.pi / 256 =
      ((k % 512 : ℕ) : ℝ) * Real.pi / 256 + ((k / 512 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hk]
    ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨(trigGrid_correct (k % 512)).2, (trigGrid_correct (k % 512)).1⟩
theorem expGrid_pow_correct (j k : ℕ) :
    (expGrid (j * k)).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) ^ j) := by
  rw [← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) =
      ((((j * k : ℕ) : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  exact expGrid_correct (j * k)
end ComplexDyadicInterval
end EHP
