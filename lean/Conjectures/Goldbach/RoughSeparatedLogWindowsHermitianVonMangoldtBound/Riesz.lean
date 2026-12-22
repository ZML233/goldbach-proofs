import Conjectures.Goldbach.AlpogeRoutePostGrhRieszLogDerivative
import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Arch
import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Poly
import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Exp

noncomputable section
open Finset Filter
open scoped Classical
namespace LWin

open scoped Topology

def rate (η X : ℝ) :=
  4 * ((1440+(1440*Real.log 48+1/(η/2))/Real.log (47/46))*11+8) /
    (η-η/2) * X^(-(η-η/2))

theorem rate_nn {η X : ℝ} (he : 0 < η) (hX : 2 ≤ X) : 0 ≤ rate η X := by
  unfold rate
  have h1 := Real.log_nonneg (show (1:ℝ) ≤ 47/46 by norm_num)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ 48 by norm_num)
  have h3 : 0 < η - η/2 := by linarith
  have h4 : 0 < X := by linarith
  positivity

theorem rate_lim {η : ℝ} (he : 0 < η) : Tendsto (rate η) atTop (𝓝 0) := by
  have h0 := tendsto_rpow_neg_atTop (show 0 < η - η/2 by linarith)
  unfold rate
  simpa using h0.const_mul (4 * ((1440+(1440*Real.log 48+1/(η/2))/Real.log (47/46))*11+8) /
    (η-η/2))

theorem riesz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q)
    (hp : χ.IsPrimitive) (t : ℝ) {η X : ℝ} (he : 0 < η) (he' : η ≤ 1/16) (hX : 2 ≤ X)
    (s : ℝ) :
    (poly (coefX χ t η X) ⌊X⌋₊ s).re ≤ height q (shift t s) / 2 + 9 +
        rate η X * (height q (shift t s) + 2) := by
  let z := ((1/2+η : ℝ):ℂ) + (shift t s : ℂ)*Complex.I
  have hr : z.re = 1/2+η := by simp [z]
  have hi : z.im = shift t s := by simp [z]
  have h := Conjectures.Goldbach.AlpogeRoutePostGrhRieszLogDerivative q hq χ hp η (η/2) X
    he he' (by positivity) le_rfl hX z hr
  have ha := arch hq χ hp z (by linarith) (by linarith)
  rw [hi] at ha
  rw [hi] at h
  have ht : ‖- (deriv χ.LFunction z / χ.LFunction z) -
      poly (coefX χ t η X) ⌊X⌋₊ s‖ ≤ rate η X * (height q (shift t s) + 2) := by
    unfold poly
    rw [sum_congr rfl (fun n hn => coef_eq χ t η X s n (mem_Icc.mp hn).1)]
    exact h
  rw [norm_sub_rev] at ht
  have h' := (Complex.re_le_norm _).trans ht
  rw [Complex.sub_re] at h'
  linarith only [ha,h']
