import Conjectures.Erdos.P114.M0432
import Conjectures.Erdos.P114.M0105
noncomputable section
open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace EHP
theorem inversePairTerm_factor (a : ℕ → ℂ) (x θ r : ℝ) (jk : ℕ × ℕ) :
    inversePairTerm a x r θ jk =
      (a jk.1*conj (a jk.2)*Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I))*
        ((r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ) := by
  unfold inversePairTerm
  ring
theorem curvedPairTerm_factor (n : ℕ) (a : ℕ → ℂ) (x τ θ ε r : ℝ)
    (jk : ℕ × ℕ) (hjk : (jk.1 : ZMod n) = (jk.2 : ZMod n)) :
    curvedPairTerm n a x τ θ ε jk r =
      (a jk.1*conj (a jk.2)*Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I))*
        curvedRayIntegrand τ (((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x)
          (-((jk.1 : ℝ)-(jk.2 : ℝ))*x*ε) r := by
  simp only [curvedPairTerm, hjk, ite_true, inversePairTerm, curvedRayIntegrand]
  have he : (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*(θ+ε*Real.arcsin (τ*r)) : ℝ) : ℂ)*I) =
      (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I) +
        I*(((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*ε)*Real.arcsin (τ*r) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.exp_add]
  ring
theorem curved_pair_change_bound (n : ℕ) (a : ℕ → ℂ) (x τ θ ε R : ℝ)
    (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2) (hε : |ε| = 1)
    (jk : ℕ × ℕ) (hjk : (jk.1 : ZMod n) = (jk.2 : ZMod n))
    (hv : 1 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) :
    let s := curvedRayStart τ R
    ‖(∫ r in s..(1/τ), curvedPairTerm n a x τ θ ε jk r) -
      (∫ r in Ioi R, inversePairTerm a x r θ jk)‖ ≤
      τ*s^(1+x)*‖a jk.1‖*‖a jk.2‖*
        curvedRayKernelBound (((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x)
          |((jk.1 : ℝ)-(jk.2 : ℝ))*x| * s^(-((jk.1 : ℝ)+(jk.2 : ℝ))*x) := by
  dsimp only
  let s := curvedRayStart τ R
  let v := ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x
  let m := ((jk.1 : ℝ)-(jk.2 : ℝ))*x
  let C : ℂ := a jk.1*conj (a jk.2)*Complex.exp (((-m*θ : ℝ) : ℂ)*I)
  have hC : ‖C‖ = ‖a jk.1‖*‖a jk.2‖ := by
    simp only [C, norm_mul, norm_conj, norm_exp_ofReal_mul_I, mul_one]
  have hcurved : (∫ r in s..(1/τ), curvedPairTerm n a x τ θ ε jk r) =
      C*∫ r in s..(1/τ), curvedRayIntegrand τ v (-m*ε) r := by
    simp_rw [curvedPairTerm_factor n a x τ θ ε _ jk hjk]
    rw [intervalIntegral.integral_const_mul]
    simp only [C, m, v, neg_mul]
  have hstraight : (∫ r in Ioi R, inversePairTerm a x r θ jk) =
      C*((∫ r in Ioi R, r^(-1-v) : ℝ) : ℂ) := by
    simp_rw [inversePairTerm_factor]
    rw [integral_const_mul, integral_complex_ofReal]
    simp only [C, m, v, neg_mul]
  obtain ⟨_, hbound⟩ := curvedRay_one_arm_bound R τ v (-m*ε) hR hτ hv hsmall
  have hm : |-m*ε| = |m| := by rw [abs_mul, abs_neg, hε, mul_one]
  rw [hm] at hbound
  have hs : 0 < s := (curvedRayStart_bounds τ R hτ hR hsmall).1
  have hp : s^(1-v) = s^(1+x)*s^(-((jk.1 : ℝ)+(jk.2 : ℝ))*x) := by
    rw [← Real.rpow_add hs]
    congr 1
    dsimp only [v]
    ring
  rw [hcurved, hstraight, ← mul_sub, norm_mul, hC]
  calc
    _ ≤ (‖a jk.1‖*‖a jk.2‖)*(τ*s^(1-v)*curvedRayKernelBound v |m|) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [hp]; dsimp only [v, m, s]; ring
end EHP
