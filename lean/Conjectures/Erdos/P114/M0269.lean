import Conjectures.Erdos.P114.M0262
import Conjectures.Erdos.P114.M0105
noncomputable section
open Real Set MeasureTheory
open scoped Topology
namespace EHP
theorem curvedRayWeight_jacobian (τ v r : ℝ) (hr : 0 < r) :
    |1/(Real.sqrt (1+(τ*r)^2))^3| *
        curvedRayWeight τ (1+v) (curvedRayStart τ r) =
      r^(-1-v)*(Real.sqrt (1+(τ*r)^2))^(v-1) := by
  have hg := Real.sqrt_pos.mpr (show 0 < 1+(τ*r)^2 by positivity)
  rw [abs_of_pos (by positivity : 0 < 1/(Real.sqrt (1+(τ*r)^2))^3)]
  unfold curvedRayWeight
  rw [curvedRayStart_sqrt_identity]
  unfold curvedRayStart
  rw [Real.div_rpow hr.le hg.le]
  have hp : (Real.sqrt (1+(τ*r)^2))^(v-1)*
      (Real.sqrt (1+(τ*r)^2))^(-(1+v))*
      (Real.sqrt (1+(τ*r)^2))^3 = Real.sqrt (1+(τ*r)^2) := by
    rw [← Real.rpow_add hg,
      ← Real.rpow_natCast (Real.sqrt (1+(τ*r)^2)) 3, ← Real.rpow_add hg]
    norm_num
    convert! Real.rpow_one (Real.sqrt (1+(τ*r)^2)) using 1; congr 1; ring
  have hp0 : (Real.sqrt (1+(τ*r)^2))^(-(1+v)) ≠ 0 :=
    (Real.rpow_pos_of_pos hg _).ne'
  rw [show -(1+v) = -1-v by ring] at hp hp0 ⊢
  generalize hdef : Real.sqrt (1+(τ*r)^2) = g at hg hp hp0 ⊢
  have hp2 : g^2*g^(-1-v)*g^(v-1) = 1 := by
    apply (mul_right_cancel₀ hg.ne')
    calc
      _ = g^(v-1)*g^(-1-v)*g^3 := by ring
      _ = g := hp
      _ = 1*g := by ring
  field_simp [hg.ne', hp0]
  nlinarith only [hp2]
theorem curved_low_diagonal_integral (τ v R : ℝ)
    (hτ : 0 < τ) (hR : 0 < R) (hv : 0 < v) (hv1 : v ≤ 1) :
    IntervalIntegrable (curvedRayWeight τ (1+v)) volume (curvedRayStart τ R) (1/τ) ∧
      (∫ r in (curvedRayStart τ R)..(1/τ), curvedRayWeight τ (1+v) r) ≤
        ∫ r in Ioi R, r^(-1-v) := by
  let f : ℝ → ℝ := fun r => r^(-1-v)*(Real.sqrt (1+(τ*r)^2))^(v-1)
  have hiP : IntegrableOn (fun r : ℝ => r^(-1-v)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have hfactor (r : ℝ) : (Real.sqrt (1+(τ*r)^2))^(v-1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (τ*r)])) (by linarith)
  have hnonneg (r : ℝ) (hr : r ∈ Ioi R) : 0 ≤ f r := by
    dsimp only [f]
    have hr0 : 0 < r := hR.trans hr
    positivity
  have hbound (r : ℝ) (hr : r ∈ Ioi R) : f r ≤ r^(-1-v) := by
    have hh := mul_le_mul_of_nonneg_left (hfactor r)
      (Real.rpow_nonneg (hR.trans hr).le (-1-v))
    simpa only [mul_one] using hh
  have hf : IntegrableOn f (Ioi R) := by
    apply Integrable.mono' hiP (by dsimp only [f]; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg r hr)]
    exact hbound r hr
  have hsub := integral_image_eq_integral_abs_deriv_smul
    (f := curvedRayStart τ) (s := Ioi R)
    (f' := fun r => 1/(Real.sqrt (1+(τ*r)^2))^3) measurableSet_Ioi
    (fun r _ => (curvedRayStart_hasDerivAt τ r).hasDerivWithinAt)
    (curvedRayStart_strictMono τ).injective.injOn (curvedRayWeight τ (1+v))
  rw [curvedRayStart_image_Ioi τ R hτ hR] at hsub
  have he : (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedRayWeight τ (1+v) r) =
      ∫ r in Ioi R, f r := by
    rw [hsub]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact curvedRayWeight_jacobian τ v r (hR.trans hr)
  have hs := curvedRayStart_mem τ R hτ hR
  obtain ⟨hi, _⟩ := curvedRayWeight_integral_bound τ (1+v) (curvedRayStart τ R)
    hτ (by linarith) hs.1 hs.2
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_of_le hs.2.le,
    integral_Ioc_eq_integral_Ioo, he]
  exact setIntegral_mono_on hf hiP measurableSet_Ioi hbound
end EHP
