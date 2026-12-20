import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
noncomputable section
open MeasureTheory Set
namespace EHP
def absSinCubeRoot (x : ℝ) : ℝ := |Real.sin x| ^ (1/3 : ℝ)
theorem cube_of_rpow_third {x : ℝ} (hx : 0 ≤ x) : (x^(1/3 : ℝ))^3 = x := by
  rw [←Real.rpow_natCast _ 3, ←Real.rpow_mul hx]
  norm_num
theorem continuous_absSinCubeRoot : Continuous absSinCubeRoot :=
  (Real.continuous_rpow_const (q := (1/3:ℝ)) (by norm_num)).comp Real.continuous_sin.abs
private theorem sin_cube_root_minorant (x : ℝ) (hx : x ∈ Icc 0 (Real.pi/2)) :
    x^(1/3 : ℝ) - x^(7/3 : ℝ)/12 ≤ absSinCubeRoot x := by
  let u := x^2/6
  let t := x^(1/3 : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hxlim : x ≤ 11/7 := by linarith only [hx.2, Real.pi_lt_d4]
  have hh := mul_self_le_mul_self hx.1 hxlim
  have hu' : u ≤ 1/2 := by dsimp [u]; nlinarith only [hh]
  have hf : (1-u/2)^3 ≤ 1-u := by
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu'), hu, pow_nonneg hu 3]
  have hc : t^3 = x := cube_of_rpow_third hx.1
  have hs : (t*(1-u/2))^3 ≤ |Real.sin x| := by
    calc
      _ = x*(1-u/2)^3 := by rw [mul_pow,hc]
      _ ≤ x*(1-u) := mul_le_mul_of_nonneg_left hf hx.1
      _ = x-x^3/6 := by dsimp [u]; ring
      _ ≤ Real.sin x := Real.sin_ge_sub_cube hx.1
      _ ≤ _ := le_abs_self _
  have hpower : x^(7/3 : ℝ) = t*x^2 := by
    rw [show (7/3:ℝ)=1/3+2 by norm_num,Real.rpow_add' hx.1 (by norm_num)]
    norm_cast
  rw [hpower, show x^(1/3 : ℝ) - t*x^2/12 = t*(1-u/2) by dsimp [t,u]; ring]
  apply (Odd.strictMono_pow (R := ℝ) (show Odd 3 from by decide)).le_iff_le.mp
  exact hs.trans_eq (cube_of_rpow_third (abs_nonneg (Real.sin x))).symm
private theorem cube_root_quadrant_bound :
    (501/200 : ℝ) < 2 * ∫ x in (0:ℝ)..(Real.pi/2), absSinCubeRoot x := by
  let t := Real.pi/2
  have ht : 0<t := Real.pi_div_two_pos
  have h1 := Real.continuous_rpow_const (q:=(1/3:ℝ)) (by norm_num)
  have h7 := Real.continuous_rpow_const (q:=(7/3:ℝ)) (by norm_num)
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.le
      ((h1.sub (h7.div_const 12)).intervalIntegrable 0 t)
      (continuous_absSinCubeRoot.intervalIntegrable 0 t) sin_cube_root_minorant
  change (∫ x in (0:ℝ)..t, x^(1/3:ℝ) - x^(7/3:ℝ)/12) ≤ _ at hi
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) ((h7.div_const 12).intervalIntegrable _ _),
    intervalIntegral.integral_div, integral_rpow (r := (1/3:ℝ)) (Or.inl (by norm_num)),
    integral_rpow (r := (7/3:ℝ)) (Or.inl (by norm_num))] at hi
  have hp₁ : t^((1/3:ℝ)+1)=t^(1/3:ℝ)*t := by rw [Real.rpow_add ht, Real.rpow_one]
  have hp₃ : t^((7/3:ℝ)+1)=t^(1/3:ℝ)*t^3 := by
    rw [show (7/3:ℝ)+1=1/3+3 by norm_num,Real.rpow_add ht]
    norm_cast
  rw [hp₁,hp₃,Real.zero_rpow (by norm_num),Real.zero_rpow (by norm_num)] at hi
  have hl : (157/100:ℝ) < t := by dsimp [t]; linarith only [Real.pi_gt_d4]
  have hh : t < 11/7 := by dsimp [t]; linarith only [Real.pi_lt_d4]
  have hr : (29/25:ℝ)<t^(1/3:ℝ) := by
    apply (Odd.strictMono_pow (R := ℝ) (show Odd 3 from by decide)).lt_iff_lt.mp
    rw [cube_of_rpow_third ht.le]
    linarith only [hl]
  have hsq := mul_self_le_mul_self ht.le hh.le
  have hf : (3/4-(11/7)^2/40 : ℝ) ≤ 3/4-t^2/40 := by nlinarith only [hsq]
  have hconst : (501/200:ℝ) < 2*(29/25)*(157/100)*(3/4-(11/7)^2/40) := by norm_num
  change 501/200 < 2*∫ x in (0:ℝ)..t, absSinCubeRoot x
  calc
    _ < _ := hconst
    _ ≤ 2*t^(1/3:ℝ)*t*(3/4-t^2/40) := by gcongr
    _ = 2*((t^(1/3:ℝ)*t-0)/(1/3+1)-(t^(1/3:ℝ)*t^3-0)/(7/3+1)/12) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
theorem quintic_sine_width_integral (δ : ℝ) :
    (501/200 : ℝ) < ∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+δ) := by
  have hp : Function.Periodic absSinCubeRoot Real.pi := by
    intro t
    simp [absSinCubeRoot, Real.sin_add_pi]
  have he : Function.Periodic absSinCubeRoot (2*Real.pi) := by
    simpa only [two_nsmul,two_mul] using hp.nsmul 2
  have hi (a b : ℝ) := continuous_absSinCubeRoot.intervalIntegrable (μ:=volume) a b
  have hshift := he.intervalIntegral_add_eq δ 0
  have htrans := hp.intervalIntegral_add_eq Real.pi 0
  simp only [zero_add] at hshift htrans
  have hrefl : (∫ x in (Real.pi/2)..Real.pi, absSinCubeRoot x) =
      ∫ x in (0:ℝ)..(Real.pi/2), absSinCubeRoot x := by
    have H := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) absSinCubeRoot Real.pi
    simp only [show Real.pi-Real.pi/2=Real.pi/2 by ring,sub_zero] at H
    rw [←H]
    simp only [absSinCubeRoot,Real.sin_pi_sub]
  rw [intervalIntegral.integral_comp_mul_add absSinCubeRoot (by norm_num : (2:ℝ)≠0),
    mul_zero,zero_add,add_comm (2*Real.pi) δ,hshift,
    show 2*Real.pi=Real.pi+Real.pi by ring,
    ←intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi Real.pi _),
    htrans, ←intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi/2)) (hi (Real.pi/2) Real.pi),
    hrefl,smul_eq_mul]
  linarith only [cube_root_quadrant_bound]
end EHP
