import Conjectures.Goldbach.RoughTwoScaleDecayOfTheLogarithmicKernel.Scalar
import Conjectures.Goldbach.RoughTwoScaleDecayOfTheLogarithmicKernel.Weights
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace ScaleKernel

def major (z h k : ℝ) (p : ℝ × ℝ) :=
  (h*k)^gain z * (4:ℝ)^z * (face z h p + face z k p.swap)

def bill (z : ℝ) := (4:ℝ)^z * (base z + base z)

variable {h k z : ℝ}

lemma major_nn (hh : 0 < h) (hk : 0 < k) (z : ℝ) (p : ℝ × ℝ) :
    0 ≤ major z h k p := by
  exact mul_nonneg (by positivity) (add_nonneg (face_pos hh z _) (face_pos hk z _))

lemma major_integral (a : 1/2 < z) (b : z < 3/2) (hh : 0 < h) (hk : 0 < k) :
    Integrable (major z h k) ∧ (∫ p, major z h k p) = bill z * (h*k)^gain z := by
  obtain ⟨ih,eh⟩ := face_integral a b hh
  obtain ⟨ik,ek⟩ := face_integral a b hk
  have isk : Integrable (fun p : ℝ × ℝ => face z k p.swap) :=
    (show Integrable (face z k) (volume.prod volume) from ik).swap
  refine ⟨(ih.add isk).const_mul _,?_⟩
  unfold major bill
  have t : (∫ p : ℝ × ℝ, face z k p.swap) = ∫ p, face z k p :=
    integral_prod_swap (μ:=volume) (ν:=volume) (face z k)
  rw [integral_const_mul,integral_add ih isk,t,eh,ek]
  ring

lemma amp_sq (hh : 0 < h) {x : ℝ} (hx : 0 < x) (z : ℝ) :
    amp z h x ^ 2 = h * bump z (h*x) := by
  have ht := mul_pos hh hx
  rw [amp,mul_pow,mul_pow,bump,indicator_of_mem (mem_Ioi.mpr ht),
    ← Real.rpow_mul_natCast hh.le,← Real.rpow_mul_natCast ht.le]
  push_cast
  rw [show (1:ℝ)/2*2=1 by norm_num,Real.rpow_one,show (z-2)*2=2*z-4 by ring]

lemma major_bound (hh : 0 < h) (hk : 0 < k) (z : ℝ) (p : ℝ × ℝ)
    (hx : 0 < p.1) (hy : 0 < p.2) :
    min 1 (h*p.1) * min 1 (k*p.2) / (p.1^2*p.2^2) *
      (4*p.1*p.2/(1+(p.1-p.2)^2))^z ≤ major z h k p := by
  apply (term_bound z hh hk hx hy).trans
  rw [amp_sq hh hx,amp_sq hk hy]
  unfold major face ker
  dsimp only [Prod.fst_swap,Prod.snd_swap]
  rw [show (p.2 - p.1)^2 = (p.1 - p.2)^2 by ring]
  exact le_of_eq (by ring)

def raw (z h k : ℝ) (p : ℝ × ℝ) :=
    min 1 (h*p.1) * min 1 (k*p.2) / (p.1^2*p.2^2) *
      (((1+(p.1+p.2)^2)/(1+(p.1-p.2)^2))^z-1)

lemma bound (a : 1/2 < z) (b : z < 3/2) (hh : 0 < h) (hk : 0 < k)
    (p : ℝ × ℝ) (x : 0 < p.1) (y : 0 < p.2) :
    ‖raw z h k p‖ ≤ 3 * major (min 1 z) h k p + 4 * major z h k p := by
  let u := 4*p.1*p.2/(1+(p.1-p.2)^2)
  have hu : 0 < u := by dsimp [u]; positivity
  have r : (1+(p.1+p.2)^2)/(1+(p.1-p.2)^2) = 1 + u := by
    dsimp [u]; field_simp; ring
  have z0 : 0 < z := by linarith
  have p0 := Real.one_le_rpow (show 1 ≤ 1+u by linarith) z0.le
  let d := min 1 (h*p.1) * min 1 (k*p.2) / (p.1^2*p.2^2)
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  rw [raw,r,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg d0 (sub_nonneg.mpr p0))]
  apply (mul_le_mul_of_nonneg_left (rpow_bound z0 b hu) d0).trans
  have t : d * u^(min 1 z) ≤ major (min 1 z) h k p := major_bound hh hk _ p x y
  have s : d * u^z ≤ major z h k p := major_bound hh hk _ p x y
  linarith only [s,t]

end ScaleKernel
