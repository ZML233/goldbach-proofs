import Conjectures.Erdos.P114.M0537
noncomputable section
open Complex Finset
open scoped BigOperators
namespace EHP
open Certificates.ExteriorTrace
theorem quintic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 2, (j+1:ℝ)*‖g (j+2)‖^2 ≤ 1) :
    ‖laurentRemainder5 g‖ ≤ 1/(4*Real.sqrt 2) := by
  have henergy : ‖g 2‖^2+2*‖g 3‖^2≤1 := by norm_num [sum_range_succ] at he; exact he
  have hS := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hh : (Real.sqrt 2)^2*‖g 3‖^2=2*‖g 3‖^2 := by rw [hS]
  simp only [laurentRemainder5,norm_div,norm_mul,Complex.norm_ofNat]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [henergy,hh,sq_nonneg (‖g 2‖-Real.sqrt 2*‖g 3‖)]
private theorem sextic_remainder_majorant (t y z : ℝ) (ht : 0≤t)
    (he : t^2+2*y^2+3*z^2≤1) : 3*t*z/4+y^2/2+5*t^3/48 ≤ 27/100 := by
  have ht2 : t^2≤1 := by nlinarith only [he,sq_nonneg y,sq_nonneg z]
  let m : ℝ := 1/4+t^2/16
  let k : ℝ := 4-4*t^2/5
  have hm : 0<m := by dsimp only [m]; positivity
  have hk : 0≤m*k-1 := by dsimp only [m,k]; nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)]
  have hz : 3*t*z/4≤3*m*z^2+3*t^2*k/64 := by
    apply (mul_le_mul_iff_right₀ (show 0<64*m by positivity)).mp
    nlinarith only [sq_nonneg (8*m*z-t),mul_nonneg (sq_nonneg t) hk]
  have hy : y^2/2≤2*m*y^2 := by dsimp only [m]; nlinarith only [sq_nonneg (t*y)]
  have hmajor : 3*t*z/4+y^2/2+5*t^3/48 ≤ m*(1-t^2)+3*t^2*k/64+5*t^3/48 := by
    linarith only [hz,hy,mul_le_mul_of_nonneg_left he hm.le]
  apply hmajor.trans
  dsimp only [m,k]
  have hmax := mul_nonneg (sq_nonneg (t-25/32))
    (show 0≤t^2/10+5*t/96+125/6144 by positivity)
  nlinarith only [hmax]
theorem sextic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 3, (j+1:ℝ)*‖g (j+2)‖^2≤1) :
    ‖laurentRemainder6 g‖≤27/100 := by
  have e : ‖g 2‖^2+2*‖g 3‖^2+3*‖g 4‖^2≤1 := by norm_num [sum_range_succ] at he; linarith only [he]
  have h : ‖laurentRemainder6 g‖≤‖3*g 2*g 4/4‖+‖(g 3)^2/2‖+‖5*(g 2)^3/48‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  apply h.trans
  simpa [norm_div,norm_mul,norm_pow] using
    sextic_remainder_majorant ‖g 2‖ ‖g 3‖ ‖g 4‖ (norm_nonneg _) e
private theorem septic_remainder_majorant (x t z u : ℝ) (ht : 0≤t)
    (he : x^2+2*t^2+3*z^2+4*u^2≤1) : x*u+3*t*z/2+5*x^2*t/8 ≤ 9/25 := by
  have htmax : t≤3/4 := by nlinarith only [he,sq_nonneg x,sq_nonneg z,sq_nonneg u,sq_nonneg (t-3/4)]
  let m : ℝ := 1/4+5*t/16+25*t^2/128
  let k : ℝ := 4-5*t+25*t^2/8
  have hm : 0<m := by dsimp only [m]; positivity
  have hd : 0≤16*m*(m-5*t/8)-1 := by dsimp only [m]; nlinarith only [sq_nonneg (t^2)]
  have hk : 0≤m*k-1 := by dsimp only [m,k]; nlinarith only [sq_nonneg (t^2)]
  have hxu : x*u+5*x^2*t/8≤m*x^2+4*m*u^2 := by
    apply (mul_le_mul_iff_right₀ (show 0<16*m by positivity)).mp
    nlinarith only [sq_nonneg (8*m*u-x),mul_nonneg hd (sq_nonneg x)]
  have hz : 3*t*z/2≤3*m*z^2+3*t^2*k/16 := by
    apply (mul_le_mul_iff_right₀ (show 0<16*m by positivity)).mp
    nlinarith only [sq_nonneg (4*m*z-t),mul_nonneg (sq_nonneg t) hk]
  have hmajor : x*u+3*t*z/2+5*x^2*t/8 ≤ m*(1-2*t^2)+3*t^2*k/16 := by
    linarith only [hxu,hz,mul_le_mul_of_nonneg_left he hm.le]
  apply hmajor.trans
  dsimp only [m,k]
  have hquart := mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr htmax)
  have hmax := mul_nonneg (sq_nonneg (t-2/5))
    (show 0≤(535/384)*t+(535/384)*(4/5)-57/128 by linarith only [ht])
  nlinarith only [hquart,hmax,pow_nonneg ht 3]
theorem septic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 4, (j+1:ℝ)*‖g (j+2)‖^2≤1) :
    ‖laurentRemainder7 g‖≤9/25 := by
  have e : ‖g 2‖^2+2*‖g 3‖^2+3*‖g 4‖^2+4*‖g 5‖^2≤1 := by
    norm_num [sum_range_succ] at he; linarith only [he]
  have h : ‖laurentRemainder7 g‖≤‖g 2*g 5‖+‖3*g 3*g 4/2‖+‖5*(g 2)^2*g 3/8‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  apply h.trans
  simpa [norm_div,norm_mul,norm_pow] using
    septic_remainder_majorant ‖g 2‖ ‖g 3‖ ‖g 4‖ ‖g 5‖ (norm_nonneg _) e
end EHP
