import Conjectures.Erdos.P114.M0270
import Conjectures.Erdos.P114.M0399
import Conjectures.Erdos.P114.M0449
import Conjectures.Erdos.P114.M0516
import Conjectures.Erdos.P114.M0643
import Conjectures.Erdos.P114.M0495
import Conjectures.Erdos.P114.M0653
import Conjectures.Erdos.P114.M0642
section
noncomputable section
open Polynomial Complex Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate
namespace EHP
theorem inverseSpeed_neg_polynomial (p : ℂ[X]) (w : ℂ) :
    inverseSpeed (-p) w = inverseSpeed p (-w) := by
  simp only [inverseSpeed_eq_indicator_sum, eval_neg, derivative_neg,
    nnNorm_neg, neg_eq_iff_eq_neg]
theorem mobius_neg_target (β w : ℂ) : mobius (-β) w = -mobius β (-w) := by
  simp only [mobius, neg_mul, mul_neg, sub_neg_eq_add, neg_div, neg_neg]
theorem mobius_imaginary_real_reflection (τ r : ℝ) :
    mobius ((τ : ℂ)*I) (-r : ℂ) = -conj (mobius ((τ : ℂ)*I) (r : ℂ)) := by
  simp only [mobius, map_div₀, map_sub, map_mul, map_one,
    conj_ofReal, conj_I, mul_neg, neg_mul, neg_div]
theorem inverse_mobius_negative_ray_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) :
    μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
      ∫⁻ r in Ioi R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (-r : ℂ)) := by
  have hd : 0 < (-p).natDegree := by simpa only [natDegree_neg] using hn
  have hh := inverse_mobius_real_Ioi_length (-p) hd (-τ) R
  have hm (r : ℝ) : mobius (((-τ : ℝ) : ℂ)*I) (r : ℂ) =
      -mobius ((τ : ℂ)*I) (-r : ℂ) := by
    rw [Complex.ofReal_neg, neg_mul]
    exact mobius_neg_target _ _
  have hset : (-p).eval ⁻¹' (mobius (((-τ : ℝ) : ℂ)*I) '' (Complex.ofReal '' Ioi R)) =
      p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R) := by
    ext z
    simp only [mem_preimage, mem_image, eval_neg]
    constructor
    · rintro ⟨w, ⟨r, hr, rfl⟩, he⟩
      rw [hm] at he
      exact ⟨r, hr, neg_injective he⟩
    · rintro ⟨r, hr, he⟩
      exact ⟨r, ⟨r, hr, rfl⟩, by rw [hm, he]⟩
  rw [hset] at hh
  refine hh.trans (setLIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_))
  rw [inverseSpeed_neg_polynomial, hm, neg_neg,
    norm_imaginary_mobius_denominator_sq, norm_imaginary_mobius_denominator_sq, neg_sq]
theorem inverse_mobius_negative_ray_radial_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) :
    μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
    ∫⁻ ρ in Ioo (curvedRayStart τ R) (1/τ),
      ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*inverseSpeed p (-conj (curvedTargetArm τ ρ)) := by
  rw [inverse_mobius_negative_ray_length p hn τ R]
  simp_rw [mobius_imaginary_real_reflection]
  exact lintegral_mobius_ray_radial τ R hτ hR (fun w => inverseSpeed p (-conj w))
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
theorem exterior_curved_negative_ray_length_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk => ∫ r in Ioo (curvedRayStart τ R) (1/τ),
        curvedPairTerm p.natDegree a x τ Real.pi (-1) jk r)
      (((μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R))).toReal : ℝ) : ℂ) := by
  dsimp only
  let s := curvedRayStart τ R
  have hst := (curvedRayStart_mem τ R hτ hR).2
  obtain ⟨hi, hsum⟩ := exterior_curved_integral_hasSum p hp hn hcv g H hg0 hga hg hHa hH
    τ Real.pi (-1) s hτ hs hst
  have hpoint (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :
      ENNReal.ofReal (curvedInverseDensity p τ Real.pi (-1) r) =
        ENNReal.ofReal (1/Real.sqrt (1-(τ*r)^2))*inverseSpeed p (-conj (curvedTargetArm τ r)) := by
    have hr0 : 0 < r := zero_lt_one.trans (hs.trans hr.1)
    have htr : |τ*r| ≤ 1 := by
      rw [abs_of_pos (mul_pos hτ hr0)]
      nlinarith [(lt_div_iff₀ hτ).mp hr.2]
    have hfinite : inverseSpeed p (-conj (curvedTargetArm τ r)) ≠ ⊤ := by
      rw [curvedTargetArm_negative_eq_polar τ r htr,
        exterior_inverse_speed_polar p hp hn hcv g H hg0 hga hg hH r _ (hs.trans hr.1)]
      exact ENNReal.ofReal_ne_top
    unfold curvedInverseDensity
    rw [neg_one_mul, ← sub_eq_add_neg, ← curvedTargetArm_negative_eq_polar τ r htr]
    rw [div_eq_mul_inv, mul_comm, ← one_div, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hfinite]
  have he : μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
      ENNReal.ofReal (∫ r in Ioo s (1/τ), curvedInverseDensity p τ Real.pi (-1) r) := by
    rw [inverse_mobius_negative_ray_radial_length p hn τ R hτ hR,
      ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (curvedInverseDensity_nonneg p τ Real.pi (-1)))]
    exact setLIntegral_congr_fun measurableSet_Ioo (fun r hr => (hpoint r hr).symm)
  rw [he, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
    (fun r _ => curvedInverseDensity_nonneg p τ Real.pi (-1) r))]
  exact hsum
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem power_critical_values_unit_bound (n : ℕ) (hn : 2 ≤ n) :
    ∀ ζ, IsCriticalPoint (X^n : ℂ[X]) ζ → ‖(X^n : ℂ[X]).eval ζ‖ ≤ 1 := by
  intro ζ hζ
  have hh := critical_value_power_add_C n hn 0 ζ (by simpa using hζ)
  simpa using congrArg norm hh |>.le.trans (by norm_num : ‖(0:ℂ)‖ ≤ 1)
theorem curvedInverseDensity_power (n : ℕ) (hn : 2 ≤ n) (τ θ ε r : ℝ) (hr : 0 < r) :
    curvedInverseDensity (X^n : ℂ[X]) τ θ ε r =
      r^((n:ℝ)⁻¹-1)/Real.sqrt (1-(τ*r)^2) := by
  have he : (r:ℂ)*Complex.exp (((θ+ε*Real.arcsin (τ*r):ℝ):ℂ)*I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  unfold curvedInverseDensity
  rw [inverseSpeed_X_pow n hn _ he]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
theorem curved_arm_length_integrals (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    IntegrableOn (curvedInverseDensity p τ 0 1) (Ioo (curvedRayStart τ R) (1/τ)) ∧
    IntegrableOn (curvedInverseDensity p τ Real.pi (-1)) (Ioo (curvedRayStart τ R) (1/τ)) ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseDensity p τ 0 1 r) =
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseDensity p τ Real.pi (-1) r) =
      (μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal := by
  have hn0 : 0 < p.natDegree := by omega
  let : NeZero p.natDegree := ⟨hn0.ne'⟩
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn0 hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn0
    g hg0 hga (fun t ht => (hg t ht).1)
  have hst := (curvedRayStart_mem τ R hτ hR).2
  have hpos := exterior_curved_integral_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1)
    τ 0 1 (curvedRayStart τ R) hτ hs hst
  have hneg := exterior_curved_integral_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1)
    τ Real.pi (-1) (curvedRayStart τ R) hτ hs hst
  have hpl := exterior_curved_ray_length_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1) τ R hτ hR hs
  have hnl := exterior_curved_negative_ray_length_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1) τ R hτ hR hs
  exact ⟨hpos.1, hneg.1, Complex.ofReal_injective (hpos.2.unique hpl),
    Complex.ofReal_injective (hneg.2.unique hnl)⟩
theorem curved_relative_arm_lengths (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ 0 1 r) =
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal -
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ Real.pi (-1) r) =
      (μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal -
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal := by
  have hpa := curved_arm_length_integrals p hp hn hcv τ R hτ hR hs
  have hqa := curved_arm_length_integrals (X^p.natDegree : ℂ[X]) (monic_X_pow _)
    (by simpa using hn) (power_critical_values_unit_bound _ hn) τ R hτ hR hs
  have he (θ ε : ℝ) : curvedInverseRelativeDensity p τ θ ε =ᵐ[volume.restrict
      (Ioo (curvedRayStart τ R) (1/τ))]
      (fun r => curvedInverseDensity p τ θ ε r-curvedInverseDensity (X^p.natDegree : ℂ[X]) τ θ ε r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [curvedInverseDensity_power p.natDegree hn τ θ ε r (zero_lt_one.trans (hs.trans hr.1))]
    rfl
  have hpos := integral_congr_ae (he 0 1)
  have hneg := integral_congr_ae (he Real.pi (-1))
  rw [integral_sub hpa.1 hqa.1, hpa.2.2.1, hqa.2.2.1] at hpos
  rw [integral_sub hpa.2.1 hqa.2.1, hpa.2.2.2, hqa.2.2.2] at hneg
  simpa only [eval_pow, eval_X] using And.intro hpos hneg
theorem straight_relative_arm_sum (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 1 < R) :
    (∫ r in Ioi R, straightInverseRelativeDensity p 0 r) +
      (∫ r in Ioi R, straightInverseRelativeDensity p Real.pi r) =
        ∫ r in Ioi R, twoRayRelativeDensity p r := by
  have hn0 : 0 < p.natDegree := by omega
  let : NeZero p.natDegree := ⟨hn0.ne'⟩
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn0 hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn0
    g hg0 hga (fun t ht => (hg t ht).1)
  have hi (θ : ℝ) := (exterior_straight_pair_integral_hasSum p hp hn hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa hH0 (fun t ht => (hH t ht).1) θ R hR).1
  rw [← integral_add (hi 0) (hi Real.pi)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [twoRayRelativeDensity_eq_sum p hn0 hcv r (hR.trans hr)]
  simp only [straightInverseRelativeDensity, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, Complex.exp_pi_mul_I, mul_neg_one]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem short_arc_comparison_from_errors (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hpcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (hqcv : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ ≤ 1)
    (τ R ecore etail ecurve : ℝ) (hτ : 0 < τ) (hR : 1 < R)
    (hs : 1 < curvedRayStart τ R)
    (hcore :
      ((μH[1] (q.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-R) R)))).toReal -
        (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-R) R)))).toReal) -
      ((μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
        (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal) ≤ ecore)
    (htail : (∫ r in Ioi R, twoRayRelativeDensity q r) -
      (∫ r in Ioi R, twoRayRelativeDensity p r) ≤ etail)
    (hcurve : curvedTailRelativeChange q τ R ≤ ecurve) :
    lineDeficit p-(ecore+etail+ecurve) ≤
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹'
        (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal -
      (μH[1] (q.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal := by
  have hnq : 2 ≤ q.natDegree := by omega
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hpartq := inverse_moved_real_partition_toReal q hq hnq τ R hτ hR0.le
  have hpart0 := inverse_moved_real_partition_toReal (X^p.natDegree : ℂ[X])
    (monic_X_pow _) (by simpa using hn) τ R hτ hR0.le
  simp only [eval_pow, eval_X] at hpart0
  have harms := curved_relative_arm_lengths q hq hnq hqcv τ R hτ hR0 hs
  have hstraight := straight_relative_arm_sum q hq hnq hqcv R hR
  have hline := lineDeficit_eq_core_sub_tail p hp hn hpcv R hR
  unfold curvedTailRelativeChange at hcurve
  rw [harms.1, harms.2, hd] at hcurve
  rw [hpart0, hpartq]
  linarith only [hcore, htail, hcurve, hstraight, hline]
end EHP
end
end
