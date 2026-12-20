import Conjectures.Erdos.P114.M0565
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP
def quinticCartesianTest (y x s k r h : ℝ) : ℝ :=
  let j := y*k-x*s
  (r*y)^2 + 4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6 +
    r*(2*h*y*s+4*h^3*x)
def quinticCartesianWidth (y x s k r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ),
    (if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0) +
    (if 0 < quinticCartesianTest y x s k r (-h) then 1 else 0)
private theorem width_neg_first (y x s k r : ℝ) :
    quinticCartesianWidth (-y) x s k r = quinticCartesianWidth y x (-s) k r := by
  have H (h : ℝ) : quinticCartesianTest (-y) x s k r h = quinticCartesianTest y x (-s) k r h := by
    unfold quinticCartesianTest; ring
  simp only [quinticCartesianWidth,H]
private theorem width_neg_second (y x s k r : ℝ) :
    quinticCartesianWidth y (-x) s k r = quinticCartesianWidth y x (-s) k r := by
  have H (h : ℝ) : quinticCartesianTest y (-x) s k r h = quinticCartesianTest y x (-s) k r (-h) := by
    unfold quinticCartesianTest; ring
  unfold quinticCartesianWidth
  apply lintegral_congr
  intro h
  rw [H,H,neg_neg,add_comm]
theorem quintic_magnitude_width_cartesian (α f θ r : ℝ) :
    quinticMagnitudeWidth α f θ r = quinticCartesianWidth (Real.sin (5*θ+α)) (Real.cos (5*θ+α))
      (f*Real.sin (2*θ)) (f*Real.cos (2*θ)) r := by
  let y := Real.sin (5*θ+α)
  let x := Real.cos (5*θ+α)
  let s := f*Real.sin (2*θ)
  let k := f*Real.cos (2*θ)
  have hj : y*k-x*s = f*Real.sin ((5-2)*θ+α) := by
    rw [show (5-2)*θ+α=(5*θ+α)-2*θ by ring,Real.sin_sub]
    dsimp [y,x,s,k]; ring
  have H (h : ℝ) : quinticCartesianTest y x s k r h =
      cubicEvenSlice 5 α f θ h + r^2*y^2 + r*cubicOddFactor 5 α f θ h := by
    dsimp only [quinticCartesianTest]
    rw [hj]
    dsimp [y,x,s,k,cubicEvenSlice,cubicOddFactor]; ring
  have E (h : ℝ) : cubicEvenSlice 5 α f θ (-h) = cubicEvenSlice 5 α f θ h := by
    unfold cubicEvenSlice; ring
  have O (h : ℝ) : cubicOddFactor 5 α f θ (-h) = -cubicOddFactor 5 α f θ h := by
    unfold cubicOddFactor; ring
  change _ = quinticCartesianWidth y x s k r
  unfold quinticMagnitudeWidth quinticCartesianWidth
  apply lintegral_congr
  intro h
  dsimp only
  rw [H,H,E,O,mul_neg,← sub_eq_add_neg]
  rcases le_total 0 (cubicOddFactor 5 α f θ h) with hb|hb
  · rw [abs_of_nonneg hb]
  · rw [abs_of_nonpos hb,mul_neg,←sub_eq_add_neg,sub_neg_eq_add,add_comm]
theorem quintic_paired_width_disk (α f θ r : ℝ) :
    let y := |Real.sin (5*θ+α)|
    let x := |Real.cos (5*θ+α)|
    ∃ s k : ℝ, s^2+k^2 = f^2 ∧
      quinticPairedWidth α f θ r =
        quinticCartesianWidth y x s k r + quinticCartesianWidth x y s (-k) r := by
  dsimp only
  let u := Real.sin (5*θ+α)
  let v := Real.cos (5*θ+α)
  let S := f*Real.sin (2*θ)
  let K := f*Real.cos (2*θ)
  have disk : S^2+K^2=f^2 := by
    dsimp [S,K]; rw [mul_pow,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one]
  have pair : quinticPairedWidth α f θ r =
      quinticCartesianWidth u v S K r + quinticCartesianWidth v u S (-K) r := by
    rw [quinticPairedWidth,quintic_magnitude_width_cartesian,quintic_magnitude_width_cartesian,
      show 5*(θ+Real.pi/2)+α=(5*θ+α+Real.pi/2)+2*Real.pi by ring,
      show 2*(θ+Real.pi/2)=2*θ+Real.pi by ring,Real.sin_add_two_pi,Real.cos_add_two_pi,
      Real.sin_add_pi_div_two,Real.cos_add_pi_div_two,Real.sin_add_pi,Real.cos_add_pi,
      mul_neg,mul_neg,width_neg_second,neg_neg]
  change ∃ s k : ℝ, _ ∧ quinticPairedWidth α f θ r =
    quinticCartesianWidth |u| |v| s k r + quinticCartesianWidth |v| |u| s (-k) r
  by_cases hu : 0≤u <;> by_cases hv : 0≤v
  · exact ⟨S,K,disk,by simpa only [abs_of_nonneg hu,abs_of_nonneg hv] using pair⟩
  · refine ⟨-S,K,by simpa only [neg_sq] using disk,?_⟩
    rw [pair,abs_of_nonneg hu,abs_of_neg (lt_of_not_ge hv),width_neg_second,width_neg_first,neg_neg]
  · refine ⟨-S,K,by simpa only [neg_sq] using disk,?_⟩
    rw [pair,abs_of_neg (lt_of_not_ge hu),abs_of_nonneg hv,width_neg_first,width_neg_second,neg_neg]
  · refine ⟨S,K,disk,?_⟩
    rw [pair,abs_of_neg (lt_of_not_ge hu),abs_of_neg (lt_of_not_ge hv)]
    simp only [width_neg_first,width_neg_second,neg_neg]
end EHP
