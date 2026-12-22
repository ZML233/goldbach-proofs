import Conjectures.Goldbach.FerrLagBalancedClass.ParityMetric
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Expect

noncomputable section
open Finset
open scoped BigOperators
namespace LagBalanced
variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem centeredSquare (f : ι → ℂ) (h : ∀ i, ‖f i‖ = 1) :
    ‖(𝔼 i, f i)^2 - (𝔼 i, (f i)^2)‖ ≤ 1 - ‖(𝔼 i, f i)‖^2 := by
  let a := 𝔼 i, f i
  have hr : (𝔼 i, (f i).re) = a.re := (Complex.re_expect _ _).symm
  have hi : (𝔼 i, (f i).im) = a.im := (Complex.im_expect _ _).symm
  have hvar : (𝔼 i, ‖f i - a‖^2) = 1-‖a‖^2 := by
    have he (i : ι) :
        ‖f i-a‖^2 = 1 + ‖a‖^2 - (2*a.re * (f i).re + 2*a.im * (f i).im) := by
      have hu : ‖f i‖^2 = 1 := by rw [h, one_pow]
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hu ⊢
      linarith only [hu]
    simp_rw [he]
    rw [expect_sub_distrib, Fintype.expect_const,expect_add_distrib,← mul_expect,← mul_expect,
      hr,hi,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hs : (𝔼 i, (f i - a)^2) = (𝔼 i, (f i)^2) - a^2 := by
    have he (i : ι) : (f i-a)^2 = (f i)^2 - 2*a*f i + a^2 := by ring
    simp_rw [he]
    rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← mul_expect]
    change _ - 2*a*a + a^2 = _
    ring
  rw [norm_sub_rev,← hs,← hvar]
  refine le_trans (RCLike.norm_expect_le (K:=ℂ) (s:=univ) (f:=fun i => (f i-a)^2)) ?_
  exact expect_le_expect (fun i _ => le_of_eq (norm_pow (f i-a) 2))

theorem parityOrbit (f g : ι → ℂ) (h : ∀ i, ‖f i‖ = 1)
    (hg : ∀ i, g i = (f i)^2) (hrot : (𝔼 i, (g i)^2) = 𝔼 i, f i) :
    let a := 𝔼 i, f i
    let b := 𝔼 i, g i
    ‖a‖^2*‖b‖^2 + (‖a‖^6+‖b‖^6)/2 ≤
      (18/5) * (3/16 * (‖a‖^2+‖b‖^2+‖a+b‖^2)) := by
  have h1 := centeredSquare f h
  rw [show (𝔼 i, (f i)^2) = 𝔼 i, g i from expect_congr rfl (fun i _ => (hg i).symm)] at h1
  have h2 := centeredSquare g (fun i => by rw [hg,norm_pow,h,one_pow])
  rw [hrot] at h2
  exact pairComplex h1 h2
end LagBalanced
