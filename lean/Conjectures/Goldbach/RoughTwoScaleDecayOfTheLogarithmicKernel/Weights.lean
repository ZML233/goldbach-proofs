import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace ScaleKernel

def bump (z : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator fun x : ℝ => min 1 x ^ 2 * x ^ (2*z-4)

def ker (z t : ℝ) := (1+t^2)^(-z)

def face (z h : ℝ) (p : ℝ × ℝ) := h * bump z (h*p.1) * ker z (p.2-p.1)

def base (z : ℝ) := (∫ x, bump z x) * (∫ t, ker z t)

lemma bump_int {z : ℝ} (a : 1/2 < z) (b : z < 3/2) : Integrable (bump z) := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have g : IntegrableOn (fun x : ℝ => x ^ (2*z-2)) (Ioc 0 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))
    refine g.congr_fun ?_ measurableSet_Ioc
    intro x hx
    dsimp only
    rw [min_eq_right hx.2,show 2*z-2 = (2:ℝ) + (2*z-4) by ring,rpow_add hx.1,rpow_two]
  · have g := integrableOn_Ioi_rpow_of_lt (a:=2*z-4) (by linarith) zero_lt_one
    refine g.congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [min_eq_left (mem_Ioi.mp hx).le]

lemma ker_int {z : ℝ} (a : 1/2 < z) : Integrable (ker z) := by
  have t := integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (r:=2*z)
    (by simp;linarith)
  unfold ker
  simpa only [Real.norm_eq_abs,sq_abs,show -(2*z)/2 = -z by ring] using t

lemma face_pos {h : ℝ} (hh : 0 < h) (z : ℝ) (p : ℝ × ℝ) : 0 ≤ face z h p := by
  have u : 0 ≤ bump z (h*p.1) := by
    by_cases hx : 0 < h*p.1
    · rw [bump,indicator_of_mem (mem_Ioi.mpr hx)]
      exact mul_nonneg (sq_nonneg _) (rpow_nonneg hx.le _)
    · rw [bump,indicator_of_notMem (show h*p.1 ∉ Ioi (0:ℝ) from hx)]
  exact mul_nonneg (mul_nonneg hh.le u) (rpow_nonneg (by positivity) _)

variable {z h : ℝ}

lemma face_integral (a : 1/2 < z) (b : z < 3/2) (hh : 0 < h) :
    Integrable (face z h) ∧ (∫ p, face z h p) = base z := by
  let f := fun x : ℝ => h * bump z (h*x)
  let g := fun p : ℝ × ℝ => f p.1 * ker z p.2
  have gi : Integrable g (volume.prod volume) :=
    (((bump_int a b).comp_mul_left' hh.ne').const_mul h).mul_prod (ker_int a)
  have u := measurePreserving_prod_sub (volume : Measure ℝ) volume
  refine ⟨u.integrable_comp_of_integrable gi,?_⟩
  calc
    _ = ∫ p, g p ∂volume.prod volume :=
      u.integral_comp (MeasurableEquiv.shearSubRight ℝ).measurableEmbedding g
    _ = (∫ x, f x) * ∫ t, ker z t := integral_prod_mul f (ker z)
    _ = _ := by
      dsimp only [f,base]
      rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hh),
        smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]

end ScaleKernel
