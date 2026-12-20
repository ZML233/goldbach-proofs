import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic
noncomputable section
open Finset Complex AddChar
open scoped BigOperators ComplexConjugate
namespace EHP
variable (m : ℕ) [NeZero m]
theorem sum_stdAddChar_mul (r : ZMod m) :
    (∑ ν : ZMod m, ZMod.stdAddChar (r * ν)) = if r = 0 then (m : ℂ) else 0 := by
  split_ifs with hr
  · simp only [hr, zero_mul, map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hr)
theorem sum_stdAddChar_mul_conj (r s : ZMod m) :
    (∑ ν : ZMod m, ZMod.stdAddChar (r * ν) * conj (ZMod.stdAddChar (s * ν))) =
      if r = s then (m : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div,
    ← sub_mul, sum_stdAddChar_mul, sub_eq_zero]
theorem finite_root_parseval (a : ZMod m → ℂ) :
    (∑ ν : ZMod m, ‖∑ r : ZMod m, a r * ZMod.stdAddChar (r * ν)‖ ^ 2) =
      (m : ℝ) * ∑ r : ZMod m, ‖a r‖ ^ 2 := by
  have hcomplex :
      (∑ ν : ZMod m, (∑ r : ZMod m, a r * ZMod.stdAddChar (r * ν)) *
        conj (∑ s : ZMod m, a s * ZMod.stdAddChar (s * ν))) =
          (m : ℂ) * ∑ r : ZMod m, a r * conj (a r) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ ν : ZMod m, ∑ r : ZMod m, ∑ s : ZMod m,
          a r * ZMod.stdAddChar (r * ν) * (conj (a s) * conj (ZMod.stdAddChar (s * ν)))) =
        ∑ r : ZMod m, ∑ s : ZMod m, a r * conj (a s) *
          (∑ ν : ZMod m, ZMod.stdAddChar (r * ν) * conj (ZMod.stdAddChar (s * ν))) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s hs
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ν hν
            ring
      _ = _ := by
        simp_rw [sum_stdAddChar_mul_conj]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
        apply Finset.sum_congr rfl
        intro r hr
        ring
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow] at hcomplex
  have H := congrArg Complex.re hcomplex
  simpa only [map_sum, Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using H
end EHP
