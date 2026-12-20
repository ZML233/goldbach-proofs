import Conjectures.Erdos.P114.M0748
import Conjectures.Erdos.P114.M0487
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP
private theorem unit_abs_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a*b| ≤ 1 := by
  simpa only [abs_mul,one_mul] using
    (mul_le_mul ha hb (abs_nonneg b) zero_le_one : |a| * |b| ≤ 1*1)
private theorem unit_abs_pow {a : ℝ} (ha : |a| ≤ 1) (k : ℕ) : |a^k| ≤ 1 := by
  simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha k
private theorem first_coefficient_error (α β f θ h : ℝ) (hf : f∈Icc (0:ℝ) 1)
    (hh : |h| ≤ 1) :
    cubicPhaseTest 5 α β 0 1 θ h - 8*f ≤ cubicPhaseTest 5 α β f 1 θ h := by
  let y := Real.sin (5*θ+α)
  let j := Real.sin (3*θ+α)
  let c := Real.sin (2*θ+α+β)
  let s := Real.sin (2*θ)
  let k := Real.cos (2*θ)
  have hy : |y| ≤ 1 := Real.abs_sin_le_one _
  have hj : |j| ≤ 1 := Real.abs_sin_le_one _
  have hc : |c| ≤ 1 := Real.abs_sin_le_one _
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hk : |k| ≤ 1 := Real.abs_cos_le_one _
  have hfu : |f| ≤ 1 := by simpa only [abs_of_nonneg hf.1] using hf.2
  have h₁ := (abs_le.mp (unit_abs_mul (unit_abs_mul (unit_abs_pow hfu 2) hy)
    (unit_abs_pow hj 3))).1
  have h₂ := (abs_le.mp (unit_abs_mul (unit_abs_mul (unit_abs_mul hh hs) hy) hc)).1
  have h₃ := (abs_le.mp (unit_abs_mul (unit_abs_mul (unit_abs_pow hh 2) hfu)
    (unit_abs_pow hj 2))).2
  have h₄ := (abs_le.mp (unit_abs_mul (unit_abs_pow hh 4) hk)).1
  let e := 4/27*(f^2*y*j^3) + 2*(h*s*y*c) + h^2*f*s^2 - 4/3*(h^2*f*j^2) + 4*(h^4*k)
  have he : -8 ≤ e := by
    dsimp only [e]
    linarith only [h₁,h₂,h₃,h₄,mul_nonneg (mul_nonneg (sq_nonneg h) hf.1) (sq_nonneg s)]
  have heq : cubicPhaseTest 5 α β f 1 θ h = cubicPhaseTest 5 α β 0 1 θ h + f*e := by
    norm_num [e,y,j,c,s,k,cubicPhaseTest]
    ring
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left he hf.1]
theorem quintic_zero_first_coefficient_factor (α β θ h : ℝ) :
    let c := Real.sin (2*θ+α+β)
    let t := c*Real.cos (5*θ+α)
    cubicPhaseTest 5 α β 0 1 θ h = (|c|+t-2*h^3)*(|c|-t+2*h^3) := by
  dsimp only
  unfold cubicPhaseTest
  norm_num
  rw [show (|Real.sin (2*θ+α+β)|+Real.sin (2*θ+α+β)*Real.cos (5*θ+α)-2*h^3)*
      (|Real.sin (2*θ+α+β)|-Real.sin (2*θ+α+β)*Real.cos (5*θ+α)+2*h^3) =
      |Real.sin (2*θ+α+β)|^2 - (2*h^3-Real.sin (2*θ+α+β)*Real.cos (5*θ+α))^2 by ring,
    sq_abs]
  linear_combination (Real.sin (2*θ+α+β))^2 * Real.sin_sq_add_cos_sq (5*θ+α)
private theorem cube_difference (a b : ℝ) (h : b≤a) : (a-b)^3 ≤ 4*(a^3-b^3) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (a+b))]
theorem quintic_height_width_of_small_first (α β f θ η : ℝ) (hf : f∈Icc (0:ℝ) 1)
    (hη : 0<η) (herr : 8*f ≤ η^6/4) :
    ENNReal.ofReal (absSinCubeRoot (2*θ+α+β)-2*η) ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
  let c := Real.sin (2*θ+α+β)
  let r := |c|
  let t := c*Real.cos (5*θ+α)
  have hr : 0≤r := abs_nonneg _
  have hr₁ : r≤1 := Real.abs_sin_le_one _
  have ht : |t|≤r := by
    dsimp [t,r]
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (5*θ+α)) (abs_nonneg c)
  let a := ((r+t)/2)^(1/3:ℝ)
  let b := ((r-t)/2)^(1/3:ℝ)
  have hp : 0≤(r+t)/2 := by linarith only [(abs_le.mp ht).1]
  have hm : 0≤(r-t)/2 := by linarith only [(abs_le.mp ht).2]
  have ha : 0≤a := Real.rpow_nonneg hp _
  have hb : 0≤b := Real.rpow_nonneg hm _
  have ha₃ : a^3=(r+t)/2 := cube_of_rpow_third hp
  have hb₃ : b^3=(r-t)/2 := cube_of_rpow_third hm
  have cubeMono := Odd.strictMono_pow (R:=ℝ) (show Odd 3 from by decide)
  have ha₁ : a≤1 := by
    apply cubeMono.le_iff_le.mp
    rw [ha₃]
    linarith only [(abs_le.mp ht).2,hr₁]
  have hb₁ : b≤1 := by
    apply cubeMono.le_iff_le.mp
    rw [hb₃]
    linarith only [(abs_le.mp ht).1,hr₁]
  have hw : absSinCubeRoot (2*θ+α+β)≤a+b := by
    apply cubeMono.le_iff_le.mp
    change (r^(1/3:ℝ))^3≤(a+b)^3
    rw [cube_of_rpow_third hr]
    nlinarith only [ha₃,hb₃,mul_nonneg (sq_nonneg a) hb,mul_nonneg ha (sq_nonneg b)]
  let S := Ioo (-b+η) (a-η)
  have inside (h : ℝ) (hh : h∈S) : 0<cubicPhaseTest 5 α β f 1 θ h := by
    rcases hh with ⟨hlo,hhi⟩
    have hpu : η^3 < (a-h)^3 := cubeMono (by linarith only [hhi])
    have hpl : η^3 < (h-(-b))^3 := cubeMono (by linarith only [hlo])
    have hd₁ := cube_difference a h (by linarith only [hhi,hη])
    have hd₂ := cube_difference h (-b) (by linarith only [hlo,hη])
    have hx : η^3/2 < r+t-2*h^3 := by nlinarith only [hpu,hd₁,ha₃]
    have hy : η^3/2 < r-t+2*h^3 := by nlinarith only [hpl,hd₂,hb₃]
    have h₀ : 0 < η^3/2 := by positivity
    have hprod := mul_lt_mul_of_pos_right hx (lt_trans h₀ hy)
    have hprod' := mul_lt_mul_of_pos_left hy h₀
    have hlarge : η^6/4 < cubicPhaseTest 5 α β 0 1 θ h := by
      rw [quintic_zero_first_coefficient_factor]
      change η^6/4 < (r+t-2*h^3)*(r-t+2*h^3)
      nlinarith only [hprod,hprod']
    have hu : |h|≤1 := abs_le.mpr ⟨by linarith only [hlo,hη,hb₁],
      by linarith only [hhi,hη,ha₁]⟩
    linarith only [hlarge, herr, first_coefficient_error α β f θ h hf hu]
  have harea : (∫⁻ h : ℝ, S.indicator (fun _ => (1:ℝ≥0∞)) h) ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
    apply lintegral_mono
    intro h
    by_cases hh : h∈S
    · simp [hh,inside h hh]
    · simp [hh]
  rw [show S=Ioo (-b+η) (a-η) from rfl,lintegral_indicator_const measurableSet_Ioo,
    one_mul, Real.volume_Ioo] at harea
  exact (ENNReal.ofReal_le_ofReal (by linarith only [hw])).trans harea
theorem quintic_phase_area_small_first (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/10^21)) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  let η := (1/1500 : ℝ)
  have hη : 0<η := by norm_num [η]
  have herror : 8*f≤η^6/4 := by dsimp [η]; linarith only [hf.2]
  have hf' : f∈Icc (0:ℝ) 1 := ⟨hf.1, hf.2.trans (by norm_num)⟩
  let W := fun θ : ℝ => absSinCubeRoot (2*θ+α+β)-2*η
  have hW : Continuous W :=
    (continuous_absSinCubeRoot.comp (by fun_prop : Continuous (fun θ : ℝ => 2*θ+α+β))).sub continuous_const
  have Wpos : Continuous (fun θ => max (W θ) 0) := hW.max continuous_const
  have hbound : (∫⁻ θ in Icc (0:ℝ) Real.pi, ENNReal.ofReal (max (W θ) 0)) ≤
      quinticPhaseArea α β f 1 := by
    unfold quinticPhaseArea
    apply lintegral_mono
    intro θ
    change ENNReal.ofReal (max (W θ) 0) ≤ _
    by_cases hn : 0 ≤ W θ
    · rw [max_eq_left hn]
      exact quintic_height_width_of_small_first α β f θ η hf' hη herror
    · rw [max_eq_right (le_of_not_ge hn), ENNReal.ofReal_zero]
      exact bot_le
  rw [←ofReal_integral_eq_lintegral_ofReal Wpos.integrableOn_Icc
    (Filter.Eventually.of_forall (fun θ => le_max_right (W θ) 0)),
    integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le Real.pi_pos.le] at hbound
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le
    (hW.intervalIntegrable _ _) (Wpos.intervalIntegrable _ _) (fun θ _ => le_max_left (W θ) 0)
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ)≤5/2)).mpr
    (lt_of_lt_of_le ?_ hmono)).trans_le hbound
  change 5/2 < ∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+α+β) - 2*η
  have hiF : IntervalIntegrable (fun θ : ℝ => absSinCubeRoot (2*θ+α+β)) volume 0 Real.pi :=
    (continuous_absSinCubeRoot.comp (by fun_prop : Continuous (fun θ : ℝ => 2*θ+α+β))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hiF (g:=fun _ : ℝ => 2*η) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [add_assoc]
  dsimp [η]
  linarith only [quintic_sine_width_integral (α+β),Real.pi_lt_d2]
end EHP
end
end
section
noncomputable section
open MeasureTheory Set
namespace EHP
private theorem normalized_split_width (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a^3 + b^3 = 1) : 1 + 7/3 * (a*b)^3 ≤ a+b := by
  let s := a+b
  let v := a*b
  have hs : 0 ≤ s := add_nonneg ha hb
  have hv : 0 ≤ v := mul_nonneg ha hb
  have hi : s^3 = 1 + 3*s*v := by dsimp [s,v]; linear_combination hc
  have hsup : s^3 ≤ 4 := by
    dsimp [s]
    nlinarith only [hc, mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
  have cube := Odd.strictMono_pow (R:=ℝ) (show Odd 3 from by decide)
  have hs₁ : 1 ≤ s := cube.le_iff_le.mp (by nlinarith only [hi,mul_nonneg hs hv])
  have hs₂ : s ≤ 8/5 := cube.le_iff_le.mp (by linarith only [hsup])
  have hprod : 4*v^3 ≤ 1 := by
    have H : 4*(a*b)^3 + (a^3-b^3)^2 = (a^3+b^3)^2 := by ring
    rw [hc,one_pow] at H
    dsimp [v]
    linarith only [H,sq_nonneg (a^3-b^3)]
  have hvu : v ≤ 63/100 := cube.le_iff_le.mp (by linarith only [hprod])
  have hquad : s^2+s+1 ≤ (129/40)*s := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₂), hs₂]
  have hv₂ : v^2 ≤ (63/100:ℝ)^2 := pow_le_pow_left₀ hv hvu 2
  have hr : (7/3:ℝ)*(129/40)*v^2 ≤ 3 := by linarith only [hv₂]
  have h₁ : 7/3*v^3*(s^2+s+1) ≤ 7/3*v^3*(129/40*s) :=
    mul_le_mul_of_nonneg_left hquad (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hr (mul_nonneg hs hv)
  have he : (s-1)*(s^2+s+1)=3*s*v := by nlinarith only [hi]
  have hmul : (7/3*v^3)*(s^2+s+1) ≤ (s-1)*(s^2+s+1) := by
    nlinarith only [h₁,h₂,he]
  have hfactor : 0<s^2+s+1 := by positivity
  linarith only [(le_of_mul_le_mul_right hmul hfactor : (7/3:ℝ)*v^3 ≤ s-1)]
theorem split_cubic_width_lower (a b r y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hc : a^3 + b^3 = r) (hy : 4*(a*b)^3 = r^2*y^2) :
    r^(1/3 : ℝ)*(1+7/12*y^2) ≤ a+b := by
  rcases hr.eq_or_lt with hr | hr
  · rw [←hr,Real.zero_rpow (by norm_num),zero_mul]
    exact add_nonneg ha hb
  let w := r^(1/3:ℝ)
  have hw : 0<w := Real.rpow_pos_of_pos hr _
  have hw₃ : w^3=r := cube_of_rpow_third hr.le
  have hc' : (a/w)^3+(b/w)^3=1 := by
    rw [div_pow,div_pow,←add_div,hc,hw₃,div_self hr.ne']
  have hy' : (a/w*(b/w))^3=y^2/4 := by
    rw [mul_pow, div_pow, div_pow, hw₃]
    field_simp
    rw [mul_pow] at hy
    nlinarith only [hy]
  have H := normalized_split_width (a/w) (b/w) (div_nonneg ha hw.le) (div_nonneg hb hw.le) hc'
  rw [hy'] at H
  calc
    _ = w*(1+7/3*(y^2/4)) := by dsimp [w]; ring
    _ ≤ w*(a/w+b/w) := mul_le_mul_of_nonneg_left H hw.le
    _ = a+b := by field_simp
end EHP
end
end
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP
private theorem shrink_by_unit (x t : ℝ) (ht : |t| ≤ 1) : |x*t| ≤ |x| := by
  simpa only [abs_mul, mul_one] using mul_le_mul_of_nonneg_left ht (abs_nonneg x)
private theorem relative_slice_error (α β θ f h V : ℝ) (hf : 0 ≤ f)
    (hf₂ : f^2 ≤ V) (hhf : h^2*f ≤ V) (hh₄ : h^4 ≤ V)
    (hmix : |h*Real.sin (5*θ+α)*Real.sin (2*θ+α+β)| ≤ V) :
    cubicPhaseTest 5 α β 0 1 θ h - 8*f*V ≤ cubicPhaseTest 5 α β f 1 θ h := by
  let y := Real.sin (5*θ+α)
  let j := Real.sin (3*θ+α)
  let c := Real.sin (2*θ+α+β)
  let s := Real.sin (2*θ)
  let k := Real.cos (2*θ)
  have hV := (sq_nonneg f).trans hf₂
  have hj := Real.abs_sin_le_one (3*θ+α)
  have hj₃ : |j^3| ≤ 1 := by
    simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg j) hj 3
  have hj₂ : |j^2| ≤ 1 := by
    simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg j) hj 2
  have h₁ : |f^2*y*j^3| ≤ V := (shrink_by_unit _ _ hj₃).trans
    ((shrink_by_unit _ _ (Real.abs_sin_le_one _)).trans (by simpa [abs_of_nonneg (sq_nonneg f)] using hf₂))
  have h₂ : |(h*y*c)*s| ≤ V := (shrink_by_unit _ _ (Real.abs_sin_le_one _)).trans hmix
  have h₃ : |h^2*f*j^2| ≤ V := (shrink_by_unit _ _ hj₂).trans
    (by simpa only [abs_of_nonneg (mul_nonneg (sq_nonneg h) hf)] using hhf)
  have h₄ : |h^4*k| ≤ V := (shrink_by_unit _ _ (Real.abs_cos_le_one _)).trans
    (by simpa only [abs_of_nonneg (by positivity : 0 ≤ h^4)] using hh₄)
  let e := 4/27*(f^2*y*j^3)+2*((h*y*c)*s)+h^2*f*s^2-4/3*(h^2*f*j^2)+4*(h^4*k)
  have he : -8*V ≤ e := by
    dsimp only [e]
    linarith only [hV,(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).2,
      (abs_le.mp h₄).1,mul_nonneg (mul_nonneg (sq_nonneg h) hf) (sq_nonneg s)]
  have heq : cubicPhaseTest 5 α β f 1 θ h = cubicPhaseTest 5 α β 0 1 θ h + f*e := by
    norm_num [e,y,j,c,s,k,cubicPhaseTest]
    ring
  rw [heq]
  nlinarith only [mul_le_mul_of_nonneg_left he hf]
private theorem mixed_endpoint_bound (a b h u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u^2 = 4*(a*b)^3) : |h*u| ≤ (a^2+h^2)*(b^2+h^2) := by
  let d := a*b
  let V := (a^2+h^2)*(b^2+h^2)
  have hd : 0 ≤ d := mul_nonneg ha hb
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hs : 4*h^2*d ≤ (d+h^2)^2 := by nlinarith only [sq_nonneg (d-h^2)]
  have hd' : d ≤ d+h^2 := by linarith only [sq_nonneg h]
  have hq : (d+h^2)^2 ≤ V := by
    dsimp [d,V]
    nlinarith only [mul_nonneg (sq_nonneg h) (sq_nonneg (a-b))]
  apply (sq_le_sq₀ (abs_nonneg _) hV).mp
  rw [sq_abs,mul_pow,hu]
  change h^2*(4*d^3) ≤ V^2
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg d),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 2) (sq_nonneg (d+h^2)),
    pow_le_pow_left₀ (sq_nonneg (d+h^2)) hq 2]
private theorem trimmed_slice_positive (α β f θ h η a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hη : 0 < η) (hsmall : 9*f ≤ η^2)
    (hlo : -b+η < h) (hhi : h < a-η)
    (ha₃ : a^3 = (|Real.sin (2*θ+α+β)| + Real.sin (2*θ+α+β)*Real.cos (5*θ+α))/2)
    (hb₃ : b^3 = (|Real.sin (2*θ+α+β)| - Real.sin (2*θ+α+β)*Real.cos (5*θ+α))/2)
    (hprod : (Real.sin (5*θ+α)*Real.sin (2*θ+α+β))^2=4*(a*b)^3) :
    0 < cubicPhaseTest 5 α β f 1 θ h := by
  let U := a^2+h^2
  let W := b^2+h^2
  have hl : η ≤ a-h := by linarith only [hhi]
  have hr : η ≤ b+h := by linarith only [hlo]
  have hu : η^2 ≤ 2*U := by
    dsimp [U]; nlinarith only [pow_le_pow_left₀ hη.le hl 2,sq_nonneg (a+h)]
  have hw : η^2 ≤ 2*W := by
    dsimp [W]; nlinarith only [pow_le_pow_left₀ hη.le hr 2,sq_nonneg (b-h)]
  have hη₂ := sq_pos_of_pos hη
  have hU : 0<U := by linarith only [hu,hη₂]
  have hW : 0<W := by linarith only [hw,hη₂]
  have hfu : f≤U := by linarith only [hsmall,hu,hf]
  have hfw : f≤W := by linarith only [hsmall,hw,hf]
  have hqU : h^2≤U := by dsimp [U]; linarith only [sq_nonneg a]
  have hqW : h^2≤W := by dsimp [W]; linarith only [sq_nonneg b]
  have hpert := relative_slice_error α β θ f h (U*W) hf
    (by simpa only [sq] using mul_le_mul hfu hfw hf hU.le)
    (mul_le_mul hqU hfw hf hU.le)
    (by simpa only [show h^4=h^2*h^2 by ring] using mul_le_mul hqU hqW (sq_nonneg h) hU.le)
    (by simpa only [mul_assoc] using
      mixed_endpoint_bound a b h (Real.sin (5*θ+α)*Real.sin (2*θ+α+β)) ha hb hprod)
  have hq₁ : U ≤ 2*(a^2+a*h+h^2) := by dsimp [U]; nlinarith only [sq_nonneg (a+h)]
  have hq₂ : W ≤ 2*(b^2-b*h+h^2) := by dsimp [W]; nlinarith only [sq_nonneg (b-h)]
  have hA : η/2*U ≤ a^3-h^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hq₁ hη.le,
      mul_le_mul_of_nonneg_right hl (by linarith only [hU,hq₁] : 0≤a^2+a*h+h^2)]
  have hB : η/2*W ≤ b^3+h^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hq₂ hη.le,
      mul_le_mul_of_nonneg_right hr (by linarith only [hW,hq₂] : 0≤b^2-b*h+h^2)]
  have hAB := mul_le_mul hA hB (by positivity) ((by positivity : 0 ≤ η/2*U).trans hA)
  have he : cubicPhaseTest 5 α β 0 1 θ h = 4*(a^3-h^3)*(b^3+h^3) := by
    rw [quintic_zero_first_coefficient_factor,ha₃,hb₃]; ring
  have hstrict : 8*f < η^2 := by linarith only [hsmall,hη₂,hf]
  nlinarith only [hpert,he,hAB,mul_lt_mul_of_pos_right hstrict (mul_pos hU hW)]
theorem quintic_height_width_trimmed (α β f θ η : ℝ) (hf : 0 ≤ f)
    (hη : 0 < η) (hsmall : 9*f ≤ η^2) :
    ENNReal.ofReal (absSinCubeRoot (2*θ+α+β)*(1+7/12*Real.sin (5*θ+α)^2)-2*η) ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
  let c := Real.sin (2*θ+α+β)
  let y := Real.sin (5*θ+α)
  let t := c*Real.cos (5*θ+α)
  have ht : |t| ≤ |c| := shrink_by_unit c _ (Real.abs_cos_le_one _)
  have hp : 0 ≤ (|c|+t)/2 := by linarith only [(abs_le.mp ht).1]
  have hm : 0 ≤ (|c|-t)/2 := by linarith only [(abs_le.mp ht).2]
  let a := ((|c|+t)/2)^(1/3:ℝ)
  let b := ((|c|-t)/2)^(1/3:ℝ)
  have ha : 0≤a := Real.rpow_nonneg hp _
  have hb : 0≤b := Real.rpow_nonneg hm _
  have ha₃ : a^3=(|c|+t)/2 := cube_of_rpow_third hp
  have hb₃ : b^3=(|c|-t)/2 := cube_of_rpow_third hm
  have hsum : a^3+b^3=|c| := by rw [ha₃,hb₃]; ring
  have hprod : 4*(a*b)^3=(y*c)^2 := by
    rw [mul_pow,ha₃,hb₃,show 4*(((|c|+t)/2)*((|c|-t)/2))=|c|^2-t^2 by ring,sq_abs]
    dsimp [y,t]
    linear_combination -(c^2)*Real.sin_sq_add_cos_sq (5*θ+α)
  have hw := split_cubic_width_lower a b |c| y ha hb (abs_nonneg c) hsum
    (by rw [hprod,sq_abs]; ring)
  let S := Ioo (-b+η) (a-η)
  have hi : (∫⁻ h : ℝ, S.indicator (fun _=> (1:ℝ≥0∞)) h) ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
    apply lintegral_mono
    intro h
    by_cases hh : h∈S
    · have H := trimmed_slice_positive α β f θ h η a b ha hb hf hη hsmall hh.1 hh.2 ha₃ hb₃ hprod.symm
      simp [hh,H]
    · simp [hh]
  rw [show S=Ioo (-b+η) (a-η) from rfl,lintegral_indicator_const measurableSet_Ioo,
    one_mul,Real.volume_Ioo] at hi
  apply (ENNReal.ofReal_le_ofReal ?_).trans hi
  change |c|^(1/3:ℝ)*(1+7/12*y^2)-2*η ≤ (a-η)-(-b+η)
  linarith only [hw]
end EHP
end
end
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP
private theorem integral_two_half_periods (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ θ in (0:ℝ)..Real.pi, F θ) =
      ∫ θ in (0:ℝ)..(Real.pi/2), F θ + F (θ+Real.pi/2) := by
  have hshift : Continuous (fun θ : ℝ => F (θ+Real.pi/2)) := hF.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hshift.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,zero_add,show Real.pi/2+Real.pi/2=Real.pi by ring,
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
theorem quintic_weighted_width_integral (α δ : ℝ) :
    (∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+δ)*(1+7/12*Real.sin (5*θ+α)^2)) =
      (31/24)*(∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+δ)) := by
  let W := fun θ : ℝ => absSinCubeRoot (2*θ+δ)
  let F := fun θ : ℝ => W θ*(1+7/12*Real.sin (5*θ+α)^2)
  have hW : Continuous W := continuous_absSinCubeRoot.comp (by fun_prop)
  have hF : Continuous F := hW.mul (by fun_prop)
  have hw (θ : ℝ) : W (θ+Real.pi/2)=W θ := by
    simp only [W,absSinCubeRoot,show 2*(θ+Real.pi/2)+δ=(2*θ+δ)+Real.pi by ring,Real.sin_add_pi,abs_neg]
  have hs (θ : ℝ) : F θ+F (θ+Real.pi/2)=(31/12)*W θ := by
    dsimp only [F]
    rw [hw,show 5*(θ+Real.pi/2)+α=(5*θ+α+Real.pi/2)+2*Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi_div_two]
    linear_combination (7/12)*W θ*Real.sin_sq_add_cos_sq (5*θ+α)
  have hf := integral_two_half_periods F hF
  simp_rw [hs] at hf
  rw [intervalIntegral.integral_const_mul] at hf
  have hw' := integral_two_half_periods W hW
  simp_rw [hw, ←two_mul] at hw'
  rw [intervalIntegral.integral_const_mul] at hw'
  change (∫ θ in (0:ℝ)..Real.pi, F θ) = (31/24)*(∫ θ in (0:ℝ)..Real.pi, W θ)
  linarith only [hf,hw']
theorem quintic_phase_area_trim_lower (α β f η : ℝ) (hf : 0 ≤ f) (hη : 0 < η)
    (hsmall : 9*f ≤ η^2) :
    ENNReal.ofReal ((31/24)*(∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+(α+β))) -
      2*η*Real.pi) ≤ quinticPhaseArea α β f 1 := by
  let W := fun θ : ℝ => absSinCubeRoot (2*θ+(α+β))*(1+7/12*Real.sin (5*θ+α)^2)
  let F := fun θ : ℝ => W θ-2*η
  have hW : Continuous W := (continuous_absSinCubeRoot.comp
    (by fun_prop : Continuous (fun θ : ℝ => 2*θ+(α+β)))).mul (by fun_prop)
  have hF : Continuous F := hW.sub continuous_const
  have hpos : Continuous (fun θ => max (F θ) 0) := hF.max continuous_const
  have harea : (∫⁻ θ in Icc (0:ℝ) Real.pi, ENNReal.ofReal (max (F θ) 0)) ≤
      quinticPhaseArea α β f 1 := by
    unfold quinticPhaseArea
    apply lintegral_mono
    intro θ
    change ENNReal.ofReal (max (F θ) 0) ≤ _
    rcases le_total 0 (F θ) with h|h
    · rw [max_eq_left h]
      simpa only [F,W,add_assoc] using quintic_height_width_trimmed α β f θ η hf hη hsmall
    · rw [max_eq_right h,ENNReal.ofReal_zero]
      exact bot_le
  rw [←ofReal_integral_eq_lintegral_ofReal hpos.integrableOn_Icc
    (Filter.Eventually.of_forall (fun θ => le_max_right (F θ) 0)),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le] at harea
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le
    (hF.intervalIntegrable _ _) (hpos.intervalIntegrable _ _) (fun θ _ => le_max_left (F θ) 0)
  have he : (∫ θ in (0:ℝ)..Real.pi, F θ) =
      (31/24)*(∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+(α+β)))-2*η*Real.pi := by
    dsimp only [F]
    rw [intervalIntegral.integral_sub (hW.intervalIntegrable _ _) (g:=fun _ : ℝ=>2*η) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [W]
    rw [quintic_weighted_width_integral]
    ring
  rw [←he]
  exact (ENNReal.ofReal_le_ofReal hmono).trans harea
theorem quintic_phase_area_to_one_over_676 (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/676)) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  have hsmall : 9*f ≤ (3/26:ℝ)^2 := by linarith only [hf.2]
  have h := quintic_phase_area_trim_lower α β f (3/26) hf.1 (by norm_num) hsmall
  apply lt_of_lt_of_le _ h
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
  linarith only [quintic_sine_width_integral (α+β),Real.pi_lt_d2]
end EHP
end
end
