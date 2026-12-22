import Conjectures.Goldbach.AlpogeRoutePostGrhAnchoredLogDerivative
import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Defs
import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Pos

noncomputable section
open Finset Filter
open scoped Classical
namespace LWin


open Complex AlpogeAnchored
open Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity

-- The completed log derivative and the digamma comparison follow
-- AlpogeRoutePostGrhAnchoredLogDerivative with only its real part retained.
theorem arch {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (s : ℂ) (hs : 1 / 2 < s.re) (hs₂ : s.re ≤ 2) :
    (- (deriv χ.LFunction s / χ.LFunction s)).re ≤ height q s.im / 2 + 9 := by
  classical
  let x := s.re - 1 / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hx₂ : x ≤ 3 / 2 := by dsimp [x]; linarith
  have hχ : χ ≠ 1 := by
    intro h
    have hq1 : q = 1 := by simpa [h, DirichletCharacter.conductor_one] using hp.symm
    omega
  have hLne (z : ℂ) (hz : 1 / 2 < z.re) : χ.LFunction z ≠ 0 := by
    by_cases h : 1 ≤ z.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) h
    · intro h0
      have hEq := LFunction_eq_zero_re q χ z (by linarith) (lt_of_not_ge h) h0
      linarith
  have hsne := hLne s hs
  have hr := Pos.re_H_nonneg χ hp hχ x s.im hx
  have hFs : 1 / 2 + ((x : ℂ) + (s.im : ℂ) * I) = s := by
    apply Complex.ext <;> simp [x]
  unfold Pos.H at hr
  rw [hFs] at hr
  have hs_log := logDeriv_completed_eq_add_of_re_pos χ hχ (by linarith) hsne
  let a : ℝ := if χ.Even then 1 else 3 / 2
  let b : ℝ := if χ.Even then s.re / 2 else (s.re + 1) / 2
  let y : ℝ := s.im / 2
  let z₁ : ℂ := (b : ℂ) + (y : ℂ) * I
  let z₂ : ℂ := (a : ℂ) + (y : ℂ) * I
  have ha : 1 ≤ a := by dsimp [a]; split_ifs <;> norm_num
  have ha' : a ≤ 3 / 2 := by dsimp [a]; split_ifs <;> norm_num
  have hb : 1 / 4 ≤ b := by dsimp [b]; split_ifs <;> linarith
  have hBs : logDeriv χ.gammaFactor s =
      -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma z₁ := by
    rw [logDeriv_gammaFactor_of_re_pos χ (by linarith)]
    have hz : (if χ.Even then s / 2 else (s + 1) / 2) = z₁ := by
      dsimp [b, z₁, y]; split_ifs <;> apply Complex.ext <;> simp
    rw [hz]
  have hAga := re_digamma_anchor (y := y) ha ha'
  have hAbsY : 2 * |y| = |s.im| := by
    dsimp [y]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  change (Complex.digamma z₂).re ≤ _ at hAga
  rw [hAbsY] at hAga
  have hLog := Real.log_mul (show (q : ℝ) ≠ 0 by positivity) (show 2 + |s.im| ≠ 0 by positivity)
  have hLogpi := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  have hDiff := digamma_dist (a := 1 / 4) (by norm_num) (z := z₁) (w := z₂)
    (by simpa only [z₁, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using hb)
    (by dsimp [z₂]; simp; linarith)
  have harg : ‖z₁ - z₂‖ = (3 / 2 - x) / 2 := by
    have hEq : z₁ - z₂ = ((b - a : ℝ) : ℂ) := by dsimp [z₁, z₂]; push_cast; ring
    have hba : b - a = -(3 / 2 - x) / 2 := by dsimp [a, b, x]; split_ifs <;> ring
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, hba, abs_div, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 3 / 2 - x), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [harg] at hDiff
  have h₁ := Complex.re_le_norm (Complex.digamma z₁ - Complex.digamma z₂)
  rw [sub_re] at h₁
  rw [hs_log,hBs] at hr
  have hm (z : ℂ) : ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := by simp [Complex.mul_re]
  simp only [add_re, div_ofNat_re, ofReal_re, neg_mul, neg_re] at hr
  rw [hm,hm] at hr
  simp only [ofReal_re] at hr
  change (-logDeriv χ.LFunction s).re ≤ _
  rw [neg_re, height, hLog]
  linarith only [hr, hLogpi, hAga, h₁, hDiff, hx]
