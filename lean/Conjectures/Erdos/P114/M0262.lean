import Conjectures.Erdos.P114.M0077
import Conjectures.Erdos.P114.M0244
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
section
noncomputable section
open Real Complex Set
open scoped Topology ComplexConjugate
namespace EHP
def curvedTargetArm (τ ρ : ℝ) : ℂ :=
  ((ρ*Real.sqrt (1-(τ*ρ)^2) : ℝ) : ℂ) + ((τ*ρ^2 : ℝ) : ℂ)*I
theorem curvedTargetArm_norm (τ ρ : ℝ) (hρ : 0 ≤ ρ) (hτρ : |τ*ρ| ≤ 1) :
    ‖curvedTargetArm τ ρ‖ = ρ := by
  have hd : 0 ≤ 1-(τ*ρ)^2 := by nlinarith [sq_abs (τ*ρ), abs_nonneg (τ*ρ)]
  have hs := Real.sq_sqrt hd
  apply (sq_eq_sq₀ (norm_nonneg _) hρ).mp
  simp only [curvedTargetArm, Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, add_zero, zero_add, sub_zero, mul_one]
  linear_combination ρ^2*hs
theorem curvedTargetArm_eq_polar (τ ρ : ℝ) (hτρ : |τ*ρ| ≤ 1) :
    curvedTargetArm τ ρ =
      (ρ : ℂ)*Complex.exp ((Real.arcsin (τ*ρ) : ℂ)*I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arcsin, Real.sin_arcsin (neg_le_of_abs_le hτρ) (le_of_abs_le hτρ)]
  unfold curvedTargetArm
  push_cast
  ring
theorem curvedTargetArm_negative_eq_polar (τ ρ : ℝ) (hτρ : |τ*ρ| ≤ 1) :
    -conj (curvedTargetArm τ ρ) =
      (ρ : ℂ)*Complex.exp (((Real.pi-Real.arcsin (τ*ρ) : ℝ) : ℂ)*I) := by
  rw [curvedTargetArm_eq_polar τ ρ hτρ]
  have he : (((Real.pi-Real.arcsin (τ*ρ) : ℝ) : ℂ)*I) =
      (Real.pi : ℂ)*I - (Real.arcsin (τ*ρ) : ℂ)*I := by push_cast; ring
  rw [he, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I,
    map_mul, ← Complex.exp_conj]
  simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
  ring_nf
theorem curvedTargetArm_hasDerivAt (τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    HasDerivAt (curvedTargetArm τ)
      (((1-2*(τ*ρ)^2)/Real.sqrt (1-(τ*ρ)^2) : ℝ) + ((2*τ*ρ : ℝ) : ℂ)*I) ρ := by
  have hy : 0 ≤ τ*ρ := by positivity
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg : Real.sqrt (1-(τ*ρ)^2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hg2 := Real.sq_sqrt hd.le
  have hroot := ((hasDerivAt_const ρ (1 : ℝ)).sub
    (((hasDerivAt_id ρ).const_mul τ).pow 2)).sqrt hd.ne'
  have hreal : HasDerivAt (fun r : ℝ => r*Real.sqrt (1-(τ*r)^2))
      ((1-2*(τ*ρ)^2)/Real.sqrt (1-(τ*ρ)^2)) ρ := by
    have hh := (hasDerivAt_id ρ).mul hroot
    dsimp only [Pi.sub_apply, Pi.pow_apply, id_eq] at hh
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, zero_sub, mul_one, one_mul] at hh
    convert! hh using 1
    simp only [mul_pow] at hg hg2 ⊢
    field_simp [hg]
    nlinarith only [hg2]
  have himag : HasDerivAt (fun r : ℝ => τ*r^2) (2*τ*ρ) ρ := by
    convert! ((hasDerivAt_id ρ).pow 2).const_mul τ using 1; simp; ring
  exact hreal.ofReal_comp.add (himag.ofReal_comp.mul_const I)
theorem curvedTargetArm_speed (τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    ‖deriv (curvedTargetArm τ) ρ‖ = 1/Real.sqrt (1-(τ*ρ)^2) := by
  have hy : 0 ≤ τ*ρ := by positivity
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  rw [(curvedTargetArm_hasDerivAt τ ρ hτ hρ hρt).deriv]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
    zero_add, sub_zero]
  simp only [← pow_two, div_pow, one_pow]
  simp only [mul_pow] at hg hg2 ⊢
  field_simp [hg.ne']
  rw [hg2]
  ring
theorem curvedTargetArm_eq_mobius (τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    mobius ((τ : ℂ)*I) ((ρ/Real.sqrt (1-(τ*ρ)^2) : ℝ) : ℂ) =
      curvedTargetArm τ ρ := by
  have hy : 0 ≤ τ*ρ := by positivity
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  unfold mobius
  apply (div_eq_iff (imaginary_mobius_real_no_pole τ _)).mpr
  unfold curvedTargetArm
  generalize hgdef : Real.sqrt (1-(τ*ρ)^2) = g at hg hg2 ⊢
  apply Complex.ext
  · simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im,
      ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, mul_zero, zero_mul,
      sub_zero, zero_sub, add_zero, zero_add, mul_one]
    field_simp [hg.ne']
    nlinarith only [hg2]
  · simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im,
      ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, mul_zero, zero_mul,
      sub_zero, zero_sub, add_zero, zero_add, mul_one]
    field_simp [hg.ne']
    ring
end EHP
end
end
section
noncomputable section
open Real Complex Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem curvedRayStart_hasDerivAt (τ r : ℝ) :
    HasDerivAt (curvedRayStart τ) (1/(Real.sqrt (1+(τ*r)^2))^3) r := by
  have hd : 0 < 1+(τ*r)^2 := by positivity
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  have hroot := ((hasDerivAt_const r (1 : ℝ)).add
    (((hasDerivAt_id r).const_mul τ).pow 2)).sqrt hd.ne'
  have hh := (hasDerivAt_id r).div hroot hg.ne'
  dsimp only [Pi.add_apply, Pi.pow_apply, id_eq] at hh
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, zero_add, mul_one, one_mul] at hh
  change HasDerivAt (fun s : ℝ => s/Real.sqrt (1+(τ*s)^2)) _ r
  convert! hh using 1
  simp only [mul_pow] at hg hg2 ⊢
  field_simp [hg.ne']
  nlinarith only [hg2]
theorem curvedRayStart_strictMono (τ : ℝ) : StrictMono (curvedRayStart τ) :=
  strictMono_of_hasDerivAt_pos (curvedRayStart_hasDerivAt τ)
    (fun r => by positivity)
theorem curvedRayStart_mem (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    curvedRayStart τ r ∈ Ioo (0 : ℝ) (1/τ) := by
  have hg := Real.sqrt_pos.mpr (show 0 < 1+(τ*r)^2 by positivity)
  have hg2 := Real.sq_sqrt (show 0 ≤ 1+(τ*r)^2 by positivity)
  have hb : τ*r < Real.sqrt (1+(τ*r)^2) := by nlinarith
  refine ⟨div_pos hr hg, ?_⟩
  change r/Real.sqrt (1+(τ*r)^2) < 1/τ
  apply (div_lt_div_iff₀ hg hτ).mpr
  nlinarith only [hb]
theorem curvedRayStart_inverse (τ ρ : ℝ) (hτ : 0 < τ)
    (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    curvedRayStart τ (ρ/Real.sqrt (1-(τ*ρ)^2)) = ρ := by
  have hy : 0 < τ*ρ := mul_pos hτ hρ
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  have he : 1+(τ*(ρ/Real.sqrt (1-(τ*ρ)^2)))^2 =
      (1/Real.sqrt (1-(τ*ρ)^2))^2 := by
    generalize hdef : Real.sqrt (1-(τ*ρ)^2) = g at hg hg2 ⊢
    field_simp [hg.ne']
    nlinarith only [hg2]
  unfold curvedRayStart
  rw [he, Real.sqrt_sq (by positivity)]
  rw [div_div_div_cancel_right₀ hg.ne', div_one]
theorem curvedRayStart_image_Ioi (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) :
    curvedRayStart τ '' Ioi R = Ioo (curvedRayStart τ R) (1/τ) := by
  ext ρ
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨curvedRayStart_strictMono τ hr, (curvedRayStart_mem τ r hτ (hR.trans hr)).2⟩
  · intro hρ
    have hρ0 : 0 < ρ := (curvedRayStart_mem τ R hτ hR).1.trans hρ.1
    let r := ρ/Real.sqrt (1-(τ*ρ)^2)
    have he : curvedRayStart τ r = ρ := curvedRayStart_inverse τ ρ hτ hρ0 hρ.2
    exact ⟨r, (curvedRayStart_strictMono τ).lt_iff_lt.mp (hρ.1.trans_eq he.symm), he⟩
theorem curvedRayStart_sqrt_identity (τ r : ℝ) :
    Real.sqrt (1-(τ*curvedRayStart τ r)^2) = 1/Real.sqrt (1+(τ*r)^2) := by
  have hg := Real.sqrt_pos.mpr (show 0 < 1+(τ*r)^2 by positivity)
  have hg2 := Real.sq_sqrt (show 0 ≤ 1+(τ*r)^2 by positivity)
  have he : 1-(τ*curvedRayStart τ r)^2 = (1/Real.sqrt (1+(τ*r)^2))^2 := by
    unfold curvedRayStart
    generalize hdef : Real.sqrt (1+(τ*r)^2) = g at hg hg2 ⊢
    field_simp [hg.ne']
    nlinarith only [hg2]
  rw [he, Real.sqrt_sq (by positivity)]
theorem mobius_eq_curvedTargetArm (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    mobius ((τ : ℂ)*I) (r : ℂ) = curvedTargetArm τ (curvedRayStart τ r) := by
  obtain ⟨hρ, hρt⟩ := curvedRayStart_mem τ r hτ hr
  have he := curvedTargetArm_eq_mobius τ (curvedRayStart τ r) hτ hρ hρt
  rw [curvedRayStart_sqrt_identity] at he
  have hg : Real.sqrt (1+(τ*r)^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hi : curvedRayStart τ r / (1/Real.sqrt (1+(τ*r)^2)) = r := by
    unfold curvedRayStart
    field_simp [hg]
  rw [hi] at he
  exact he
theorem lintegral_mobius_ray_radial (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R)
    (f : ℂ → ℝ≥0∞) :
    (∫⁻ r in Ioi R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
      f (mobius ((τ : ℂ)*I) (r : ℂ))) =
    ∫⁻ ρ in Ioo (curvedRayStart τ R) (1/τ),
      ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*f (curvedTargetArm τ ρ) := by
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul (f := curvedRayStart τ) (s := Ioi R)
    (f' := fun r => 1/(Real.sqrt (1+(τ*r)^2))^3) measurableSet_Ioi
    (fun r _ => (curvedRayStart_hasDerivAt τ r).hasDerivWithinAt)
    (curvedRayStart_strictMono τ).injective.injOn
    (fun ρ => ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*f (curvedTargetArm τ ρ))
  rw [curvedRayStart_image_Ioi τ R hτ hR] at hh
  rw [hh]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [mobius_eq_curvedTargetArm τ r hτ (hR.trans hr),
    norm_imaginary_mobius_denominator_sq, curvedRayStart_sqrt_identity,
    abs_of_nonneg (by positivity : 0 ≤ 1/(Real.sqrt (1+(τ*r)^2))^3)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hg := Real.sqrt_pos.mpr (show 0 < 1+(τ*r)^2 by positivity)
  have hg2 := Real.sq_sqrt (show 0 ≤ 1+(τ*r)^2 by positivity)
  generalize hdef : Real.sqrt (1+(τ*r)^2) = g at hg hg2 ⊢
  field_simp [hg.ne']
  nlinarith only [hg2]
end EHP
end
end
