import Conjectures.Erdos.P114.M0519
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP
def cubicOddFactor (n α f θ h : ℝ) : ℝ :=
  2*h*f*Real.sin (2*θ)*Real.sin (n*θ+α) + 4*h^3*Real.cos (n*θ+α)
theorem cubic_opposite_sign_counts (n α β f g θ h : ℝ) :
    let E := cubicEvenSlice n α f θ h
    let y := Real.sin (n*θ+α)
    let C := |g*Real.sin ((n-3)*θ+α+β)|
    let B := |cubicOddFactor n α f θ h|
    (if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      (if 0<cubicPhaseTest n α β f g θ (-h) then 1 else 0) =
    (if 0<E+C^2*y^2+C*B then 1 else 0) + (if 0<E+C^2*y^2-C*B then 1 else 0) := by
  dsimp only
  let c := g*Real.sin ((n-3)*θ+α+β)
  let y := Real.sin (n*θ+α)
  let B := cubicOddFactor n α f θ h
  let W := cubicEvenSlice n α f θ h + c^2*y^2
  have hplus : cubicPhaseTest n α β f g θ h = W+c*B := by
    dsimp [W,c,y,B,cubicEvenSlice,cubicOddFactor,cubicPhaseTest]; ring
  have hminus : cubicPhaseTest n α β f g θ (-h) = W-c*B := by
    dsimp [W,c,y,B,cubicEvenSlice,cubicOddFactor,cubicPhaseTest]; ring
  rw [hplus,hminus,sq_abs,←abs_mul]
  change _ = (if 0<W+|c*B| then 1 else 0) + (if 0<W-|c*B| then 1 else 0)
  rcases le_total 0 (c*B) with hs|hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs,←sub_eq_add_neg,sub_neg_eq_add,add_comm]
theorem cubic_constant_interval_positive (E Y B a b C : ℝ)
    (hC : C ∈ Icc a b) (h₀ : 0<E+a^2*Y-a*B)
    (h₁ : 0<2*E+2*a*b*Y-(a+b)*B) (h₂ : 0<E+b^2*Y-b*B) :
    0<E+C^2*Y-C*B := by
  rcases eq_or_lt_of_le (hC.1.trans hC.2) with he|he
  · have hc : C=a := le_antisymm (hC.2.trans he.ge) hC.1
    simpa only [hc] using h₀
  have hid : (b-a)^2*(E+C^2*Y-C*B) =
      (b-C)^2*(E+a^2*Y-a*B) +
      ((b-C)*(C-a))*(2*E+2*a*b*Y-(a+b)*B) +
      (C-a)^2*(E+b^2*Y-b*B) := by ring
  have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hC.2) (sub_nonneg.mpr hC.1)) h₁.le
  have hp : 0 < (b-a)^2*(E+C^2*Y-C*B) := by
    rw [hid]
    rcases eq_or_lt_of_le hC.1 with h|h
    · have hb : 0<b-C := by linarith only [h,he]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos (sq_pos_of_pos hb) h₀) hn) (mul_nonneg (sq_nonneg _) h₂.le)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (sq_nonneg _) h₀.le) hn)
        (mul_pos (sq_pos_of_pos (sub_pos.mpr h)) h₂)
  exact pos_of_mul_pos_right hp (sq_nonneg _)
theorem cubic_constant_one_lower (E Y B a C : ℝ) (hY : 0≤Y) (hB : 0≤B)
    (ha : 0≤a) (hC : a≤C) : E+a^2*Y+a*B ≤ E+C^2*Y+C*B := by
  have hs := pow_le_pow_left₀ ha hC 2
  linarith only [mul_le_mul_of_nonneg_right hs hY,mul_le_mul_of_nonneg_right hC hB]
theorem cubic_constant_tail_lower (E Y B a C : ℝ) (hY : 0≤Y) (hC : a≤C)
    (hs : B≤2*a*Y) : E+a^2*Y-a*B ≤ E+C^2*Y-C*B := by
  have ht : 0≤(C+a)*Y-B := by
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hC) hY]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hC) ht]
end EHP
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP
def quinticMagnitudeWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ),
    let E := cubicEvenSlice 5 α f θ h
    let y := Real.sin (5*θ+α)
    let b := |cubicOddFactor 5 α f θ h|
    (if 0 < E + r^2*y^2 + r*b then (1:ℝ≥0∞) else 0) +
    (if 0 < E + r^2*y^2 - r*b then (1:ℝ≥0∞) else 0)
theorem quintic_slice_eq_magnitude_width_scaled (α β f g θ : ℝ) :
    (∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0) =
      quinticMagnitudeWidth α f θ |g*Real.sin (2*θ+(α+β))| := by
  let F (h : ℝ) : ℝ≥0∞ := if 0 < cubicPhaseTest 5 α β f g θ h then 1 else 0
  have hc : Continuous (fun h => cubicPhaseTest 5 α β f g θ h) := by unfold cubicPhaseTest; fun_prop
  have hm : Measurable F :=
    Measurable.ite (isOpen_lt continuous_const hc).measurableSet measurable_const measurable_const
  change (∫⁻ h, F h) = _
  rw [← lintegral_Ioi_add_comp_neg F, ← lintegral_add_left hm]
  apply lintegral_congr
  intro h
  simpa only [F,show (5:ℝ)-3=2 by norm_num, add_assoc] using
    cubic_opposite_sign_counts 5 α β f g θ h
theorem quintic_slice_eq_magnitude_width (α β f θ : ℝ) :
    (∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0) =
      quinticMagnitudeWidth α f θ |Real.sin (2*θ+(α+β))| := by
  simpa only [one_mul] using quintic_slice_eq_magnitude_width_scaled α β f 1 θ
def quinticPairedWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  quinticMagnitudeWidth α f θ r + quinticMagnitudeWidth α f (θ+Real.pi/2) r
theorem quintic_phase_area_eq_paired_width (α β f : ℝ) :
    quinticPhaseArea α β f 1 =
      ∫⁻ θ in Icc (0:ℝ) (Real.pi/2),
        quinticPairedWidth α f θ |Real.sin (2*θ+(α+β))| := by
  let W (θ : ℝ) := ∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0
  have hc : Continuous (fun t : ℝ × ℝ => cubicPhaseTest 5 α β f 1 t.1 t.2) := by
    unfold cubicPhaseTest; fun_prop
  have hm : Measurable W := (Measurable.ite (isOpen_lt continuous_const hc).measurableSet
    (measurable_const (a := (1:ℝ≥0∞))) (measurable_const (a := (0:ℝ≥0∞)))).lintegral_prod_right
  change (∫⁻ θ in Icc (0:ℝ) Real.pi, W θ) = _
  conv_lhs => rw [show Real.pi=2*(Real.pi/2) by ring, lintegral_Icc_double _ _ (by positivity),
    ← lintegral_add_left hm]
  apply lintegral_congr
  intro θ
  simp only [W,quinticPairedWidth,quintic_slice_eq_magnitude_width,
    show 2*(θ+Real.pi/2)+(α+β)=(2*θ+(α+β))+Real.pi by ring,Real.sin_add_pi,abs_neg]
end EHP
end
end
