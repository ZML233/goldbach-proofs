import Conjectures.Erdos.P114.M0215
import Conjectures.Erdos.P114.M0123
import Conjectures.Erdos.P114.M0599
section
noncomputable section
open Polynomial Set
namespace EHP
theorem power_deformation_division (n : ℕ) (hn : 0 < n) :
    (X ^ n : ℂ[X]).derivative * (C ((n : ℂ)⁻¹) * X ^ (n + 1)) = (X ^ n) ^ 2 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [derivative_X_pow, mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hnC, C_1, one_mul,
    ← pow_add, ← pow_mul]
  congr 1
  omega
theorem power_deformation_quotient (n : ℕ) (hn : 0 < n) :
    deformationQuotient (X ^ n) = C ((n : ℂ)⁻¹) * X ^ (n + 1) := by
  have hd : (X ^ n : ℂ[X]).derivative ≠ 0 :=
    derivative_ne_zero.mpr (by simpa only [natDegree_X_pow] using hn.ne')
  rw [deformationQuotient, ← power_deformation_division n hn, mul_div_cancel_left₀ _ hd]
theorem power_deformation_remainder (n : ℕ) (hn : 0 < n) :
    deformationRemainder (X ^ n : ℂ[X]) = 0 := by
  rw [deformationRemainder, ← power_deformation_division n hn]
  simp
theorem sourceSqrtTransport_monomial (n m : ℕ) (d c : ℂ) :
    sourceSqrtTransport (C d * X ^ (n + 1)) (C c * X ^ m) =
      C (d * c * ((m : ℂ) + ((n : ℂ) + 1) / 2)) * X ^ (n + m) := by
  rw [sourceSqrtTransport, derivative_C_mul_X_pow, derivative_C_mul_X_pow]
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero, mul_zero, C_0, zero_mul, mul_zero, zero_add,
      pow_zero, mul_one, Nat.add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, map_mul, map_add, map_natCast, map_one]
    ring
  · have hidx : n + 1 + (m - 1) = n + m := by omega
    have h₁ : C d * X ^ (n + 1) * (C (c * m) * X ^ (m - 1)) =
        C (d * (c * m)) * X ^ (n + m) := by
      rw [mul_mul_mul_comm, ← C_mul, ← pow_add, hidx]
    have h₂ : C (1 / 2 : ℂ) * (C (d * (n + 1)) * X ^ n) * (C c * X ^ m) =
        C ((1 / 2 : ℂ) * (d * (n + 1)) * c) * X ^ (n + m) := by
      calc
        _ = (C (1 / 2 : ℂ) * C (d * (n + 1)) * C c) * (X ^ n * X ^ m) := by ring
        _ = _ := by rw [← C_mul, ← C_mul, ← pow_add]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [h₁, h₂, ← add_mul, ← C_add]
    congr 2
    ring
theorem sourceSqrtJet_power_monomial (n k : ℕ) :
    ∃ c : ℂ, ∀ t : ℂ,
      sourceSqrtJet n (fun _ => C ((n : ℂ)⁻¹) * X ^ (n + 1)) k t = C c * X ^ (n * k) := by
  induction k with
  | zero => exact ⟨1, by intro t; simp [sourceSqrtJet]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(n : ℂ)⁻¹ * c * ((n * k : ℕ) + ((n : ℂ) + 1) / 2), ?_⟩
    intro t
    rw [sourceSqrtJet]
    have hf : sourceSqrtJet n (fun _ => C ((n : ℂ)⁻¹) * X ^ (n + 1)) k =
        fun _ => C c * X ^ (n * k) := funext hc
    rw [hf]
    simp only [polynomialFamilyDeriv, deriv_const, map_zero, Finset.sum_const_zero, zero_add]
    rw [sourceSqrtTransport_monomial, Nat.mul_succ, Nat.add_comm (n * k) n]
theorem sourceSqrtCoefficient_power (n k : ℕ) (hn : 0 < n) :
    sourceSqrtCoefficient n (fun _ => deformationQuotient (X ^ n)) k =
      C (modelSourceCoefficient n k : ℂ) * X ^ (n * k) := by
  simp_rw [power_deformation_quotient n hn]
  obtain ⟨c, hc⟩ := sourceSqrtJet_power_monomial n k
  have he : sourceSqrtCoefficient n (fun _ => C ((n : ℂ)⁻¹) * X ^ (n + 1)) k =
      C ((k.factorial : ℂ)⁻¹ * c) * X ^ (n * k) := by
    rw [sourceSqrtCoefficient, hc 0, ← mul_assoc, ← C_mul]
  have hcoef := sourceSqrtCoefficient_top_coeff n hn
    (fun _ => C ((n : ℂ)⁻¹) * X ^ (n + 1)) Set.univ (mem_univ 0)
    (fun _ _ => natDegree_C_mul_X_pow_le _ _) (fun _ _ => by simp) k
  rw [he, coeff_C_mul_X_pow] at hcoef
  simp only [ite_true] at hcoef
  rw [he, hcoef]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate
namespace EHP
set_option maxHeartbeats 1000000 in
theorem lemniscate_X_pow (n : ℕ) (hn : 0 < n) :
    lemniscate (X ^ n : ℂ[X]) = sphere (0 : ℂ) 1 := by
  ext z
  simp only [mem_lemniscate, eval_pow, eval_X, norm_pow, mem_sphere, dist_zero_right]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne'
set_option maxHeartbeats 1000000 in
theorem circleNormalizedPolynomial_power (n : ℕ) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    circleNormalizedPolynomial (X ^ n) β a = X ^ n - C (star β) := by
  apply Polynomial.funext
  intro z
  rw [circleNormalizedPolynomial_eval, natDegree_X_pow]
  simp only [eval_pow, eval_X, eval_sub, eval_C, mul_pow, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (ofReal_ne_zero.mpr ha)), one_mul]
set_option maxHeartbeats 1000000 in
theorem length_power_sub_C_of_norm_eq (n : ℕ) (hn : 0 < n) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hc : ‖c‖ = r) :
    length (X ^ n - C c) = length (X ^ n - C (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hv : ‖c / (r : ℂ)‖ = 1 := by
    rw [norm_div, hc, norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
  obtain ⟨v, hvpow⟩ := IsAlgClosed.exists_pow_nat_eq (c / (r : ℂ)) hn
  have hv1 : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hvpow, hv])
  have he : (X ^ n - C c).comp (C v * X + C 0) =
      C (c / (r : ℂ)) * (X ^ n - C (r : ℂ)) := by
    simp only [sub_comp, pow_comp, X_comp, C_comp, C_0, add_zero, mul_pow,
      ← map_pow, hvpow, mul_sub, ← C_mul, div_mul_cancel₀ _ hrC]
  rw [← length_comp_affine (X ^ n - C c) hv1 0, he, length_mul_unit (X ^ n - C (r : ℂ)) hv]
set_option maxHeartbeats 1000000 in
theorem power_source_coefficient_energy (n k : ℕ) (hn : 0 < n) :
    (∫⁻ z in lemniscate (X ^ n : ℂ[X]), ENNReal.ofReal
      (‖(sourceSqrtCoefficient n (fun _ => deformationQuotient (X ^ n)) k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) = ENNReal.ofReal (2 * Real.pi * modelSourceCoefficient n k ^ 2) := by
  rw [lemniscate_X_pow n hn]
  have he : (∫⁻ z in sphere (0 : ℂ) 1, ENNReal.ofReal
      (‖(sourceSqrtCoefficient n (fun _ => deformationQuotient (X ^ n)) k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) =
      ∫⁻ _z in sphere (0 : ℂ) 1, ENNReal.ofReal (modelSourceCoefficient n k ^ 2)
        ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun isClosed_sphere.measurableSet
    intro z hz
    rw [sourceSqrtCoefficient_power n k hn]
    simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, norm_real,
      Real.norm_eq_abs, abs_of_pos (modelSourceCoefficient_pos n k hn),
      show ‖z‖ = 1 from by simpa only [mem_sphere, dist_zero_right] using hz,
      one_pow, mul_one]
  rw [he, lintegral_const, Measure.restrict_apply_univ, unitCircle_measure,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring
set_option maxHeartbeats 1000000 in
theorem power_model_length_series (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    length (X ^ n - C (r : ℂ)) = ENNReal.ofReal ((1 - r ^ 2) ^ ((n : ℝ)⁻¹)) *
      ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ENNReal.ofReal (2 * Real.pi * modelSourceCoefficient n k ^ 2) := by
  have hn0 : 0 < n := by omega
  let F : ℂ → ℂ[X] := fun _ => X ^ n
  have hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) := by
    intro β hβ
    refine ⟨monic_X_pow n, natDegree_X_pow n, ?_⟩
    simp only [IsCentered, F, natDegree_X_pow, coeff_X_pow, ite_eq_right (by omega : n - 1 ≠ n)]
  have hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β := by
    intro j β hβ
    simpa only [F, power_deformation_remainder n hn0, coeff_zero] using hasDerivAt_const β ((X ^ n : ℂ[X]).coeff j)
  have hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1 := by
    intro ζ hζ
    have hmul : (n : ℂ) * ζ ^ (n - 1) = 0 := by
      simpa only [IsCriticalPoint, F, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X] using hζ
    have hz : ζ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn0.ne'))
    simp only [F, eval_pow, eval_X, hz, zero_pow hn0.ne', norm_zero, zero_le_one]
  obtain ⟨R, hrR, hR1⟩ := exists_between hr1
  have hR : 0 < R := hr.trans hrR
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ :=
    exists_univalent_source_flow_on_ball n hn F hF hder hcv R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hP := source_polynomial_coefficient_parseval n hn F R hR hR1 Φ
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (fun j β hβ => hder j β (hsub hβ)) hΦ0 hΦ hcomp han hinj r hr hrR
  simp only [F, power_source_coefficient_energy n _ hn0] at hP
  have hN := normalized_angular_average n hn0 F r hr.le hr1 (fun _ => natDegree_X_pow n)
  have hnorm (θ : ℝ) : ‖circleMap (0 : ℂ) r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have hlen (θ : ℝ) : length (circleNormalizedPolynomial (F (circleMap 0 r θ)) (circleMap 0 r θ)
      (circleNormalizationScale n (circleMap 0 r θ))) = length (X ^ n - C (r : ℂ)) := by
    have ha := (circleNormalizationScale_spec n hn0 (circleMap 0 r θ) (by rw [hnorm]; exact hr1)).1
    rw [show F (circleMap 0 r θ) = X ^ n from rfl, circleNormalizedPolynomial_power n _ _ ha.ne']
    exact length_power_sub_C_of_norm_eq n hn0 _ r hr (by simpa only [norm_star] using hnorm θ)
  simp_rw [hlen] at hN
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    mul_comm (length _), ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity : ENNReal.ofReal (2 * Real.pi) ≠ 0) ENNReal.ofReal_ne_top,
    one_mul, hP] at hN
  exact hN
end EHP
end
end
