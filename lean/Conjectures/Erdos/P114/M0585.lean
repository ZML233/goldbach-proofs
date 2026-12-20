import Conjectures.Erdos.P114.M0547
import Conjectures.Erdos.P114.M0304
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal ComplexConjugate BigOperators
namespace EHP
theorem unitCircle_closedBall_length_le (v : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (sphere (0 : ℂ) 1 ∩ closedBall v R) ≤ ENNReal.ofReal (2 * Real.pi * R) := by
  have he : lemniscate (X : ℂ[X]) = sphere (0 : ℂ) 1 := by
    ext z; simp only [mem_lemniscate, eval_X, mem_sphere, dist_zero_right]
  simpa only [he, natDegree_X, Nat.cast_one, mul_one] using
    lemniscate_length_in_closedBall (X : ℂ[X]) monic_X (by simp) v R hR
def poleDirectionNeighborhoods (S : Finset ℂ) (R : ℝ) : Set ℂ :=
  ⋃ v ∈ S, sphere (0 : ℂ) 1 ∩ closedBall (conj v) R
theorem measurableSet_poleDirectionNeighborhoods (S : Finset ℂ) (R : ℝ) :
    MeasurableSet (poleDirectionNeighborhoods S R) := by
  classical
  exact S.finite_toSet.measurableSet_biUnion (fun _ _ =>
    isClosed_sphere.measurableSet.inter isClosed_closedBall.measurableSet)
theorem poleDirectionNeighborhoods_length_le (S : Finset ℂ) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (poleDirectionNeighborhoods S R) ≤
      ENNReal.ofReal (2 * Real.pi * S.card * R) := by
  calc
    _ ≤ ∑ v ∈ S, μH[1] (sphere (0 : ℂ) 1 ∩ closedBall (conj v) R) :=
      measure_biUnion_finset_le S _
    _ ≤ ∑ _v ∈ S, ENNReal.ofReal (2 * Real.pi * R) :=
      Finset.sum_le_sum (fun v _ => unitCircle_closedBall_length_le (conj v) R hR)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [show (S.card : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) by simp,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
theorem unit_direction_pole_distance (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ξ v : ℂ) (hξ : ‖ξ‖ = 1) (hv : ‖v‖ = 1) :
    dist ξ (conj v) ≤ ‖1 - (r : ℂ) * ξ * v‖ + (1 - r ^ 2) := by
  have hvc : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv]; norm_num
  have hcv : conj v * v = 1 := by simpa only [mul_comm] using hvc
  have he : (ξ - conj v) * v = ξ * v - 1 := by rw [sub_mul, hcv]
  have hdist : dist ξ (conj v) = ‖1 - ξ * v‖ := by
    rw [dist_eq_norm, ← mul_one ‖ξ - conj v‖, ← hv, ← norm_mul, he, norm_sub_rev]
  have hsplit : 1 - ξ * v = (1 - (r : ℂ) * ξ * v) + ((r : ℂ) - 1) * ξ * v := by ring
  rw [hdist, hsplit]
  have hh := norm_add_le (1 - (r : ℂ) * ξ * v) (((r : ℂ) - 1) * ξ * v)
  have habs : |r - 1| = 1 - r := by rw [abs_of_nonpos (by linarith)]; ring
  have hn : ‖((r : ℂ) - 1) * ξ * v‖ = 1 - r := by
    rw [norm_mul, norm_mul, hξ, hv, mul_one, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, habs]
  rw [hn] at hh
  nlinarith [sq_nonneg r]
theorem exists_exceptional_direction_support (n : ℕ) (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ ∀ F : ℂ → ℂ[X],
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) →
      ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 →
      length (model n) < length
        (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
          (circleNormalizationScale n ((r : ℂ) * ξ))) →
      ∃ v ∈ criticalValues (F 0), dist ξ (conj v) ≤ R * (1 - r ^ 2) := by
  obtain ⟨K, hK, hcomp⟩ := exists_normalized_comparison_outside_poles n hn
  refine ⟨K + 1, by linarith, ?_⟩
  intro F hF hd hcv r hr hr1 ξ hξ hbad
  have hnorm : ‖(r : ℂ) * ξ‖ = r := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hξ, mul_one]
  have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, hnorm] using hr1
  have hfail : ¬ ∀ v ∈ criticalValues (F 0),
      K * (1 - ‖(r : ℂ) * ξ‖ ^ 2) ≤ ‖1 - ((r : ℂ) * ξ) * v‖ := by
    intro hden
    exact (not_le_of_gt hbad) (hcomp F hF hd hcv _ hβ hden)
  push Not at hfail
  obtain ⟨v, hv, hsmall⟩ := hfail
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcv ζ hζ
  have H := unit_direction_pole_distance r hr hr1.le ξ v hξ hvnorm
  rw [hnorm] at hsmall
  refine ⟨v, hv, ?_⟩
  nlinarith
end EHP
end
end
section
noncomputable section
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate
namespace EHP
theorem lintegral_unitCircle_le_of_pole_support (S : Finset ℂ) (R B : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (f : ℂ → ℝ≥0∞)
    (hbound : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≤ ENNReal.ofReal B)
    (hsupport : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S R) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, f ξ ∂(μH[1] : Measure ℂ) ≤
      ENNReal.ofReal (B * (2 * Real.pi * S.card * R)) := by
  classical
  let E := poleDirectionNeighborhoods S R
  have hE : MeasurableSet E := measurableSet_poleDirectionNeighborhoods S R
  calc
    _ ≤ ∫⁻ ξ in sphere (0 : ℂ) 1, E.indicator (fun _ => ENNReal.ofReal B) ξ
        ∂(μH[1] : Measure ℂ) := by
      apply setLIntegral_mono' isClosed_sphere.measurableSet
      intro ξ hξ
      by_cases he : ξ ∈ E
      · rw [indicator_of_mem he]
        exact hbound ξ hξ
      · have hz : f ξ = 0 := by by_contra hz; exact he (hsupport ξ hξ hz)
        rw [hz]
        exact zero_le
    _ ≤ ∫⁻ ξ, E.indicator (fun _ => ENNReal.ofReal B) ξ ∂(μH[1] : Measure ℂ) :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal B * μH[1] E := by rw [lintegral_indicator hE, setLIntegral_const]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 * Real.pi * S.card * R) :=
      mul_le_mul_of_nonneg_left (poleDirectionNeighborhoods_length_le S R hR) zero_le
    _ = _ := (ENNReal.ofReal_mul hB).symm
theorem lintegral_unitCircle_le_shrinking_support (S : Finset ℂ) (R C x t : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (ht : 0 < t) (f : ℂ → ℝ≥0∞)
    (hbound : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≤ ENNReal.ofReal (C * t ^ (-x)))
    (hsupport : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S (R * t)) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, f ξ ∂(μH[1] : Measure ℂ) ≤
      ENNReal.ofReal ((2 * Real.pi * S.card * R * C) * t ^ (1 - x)) := by
  have H := lintegral_unitCircle_le_of_pole_support S (R * t) (C * t ^ (-x))
    (mul_nonneg hR ht.le) (mul_nonneg hC (Real.rpow_nonneg ht.le _)) f hbound hsupport
  have he : C * t ^ (-x) * (2 * Real.pi * S.card * (R * t)) =
      (2 * Real.pi * S.card * R * C) * t ^ (1 - x) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
    ring
  rwa [he] at H
theorem tendsto_lintegral_shrinking_pole_support (S : Finset ℂ) (R C x : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hx : x < 1) (f : ℝ → ℂ → ℝ≥0∞)
    (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ξ ∈ sphere (0 : ℂ) 1,
      f r ξ ≤ ENNReal.ofReal (C * (1 - r ^ 2) ^ (-x)))
    (hsupport : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ξ ∈ sphere (0 : ℂ) 1,
      f r ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S (R * (1 - r ^ 2))) :
    Tendsto (fun r => ∫⁻ ξ in sphere (0 : ℂ) 1, f r ξ ∂(μH[1] : Measure ℂ))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : Tendsto (fun r : ℝ => 1 - r ^ 2) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
    simpa only [one_pow, sub_self] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hid.pow 2))
  have hpow := hbase.rpow_const_nhds_zero (by linarith : 0 < 1 - x)
  have hzero : Tendsto (fun r : ℝ =>
      ENNReal.ofReal ((2 * Real.pi * S.card * R * C) * (1 - r ^ 2) ^ (1 - x)))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] using!
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (show Tendsto (fun r : ℝ => (2 * Real.pi * S.card * R * C) * (1 - r ^ 2) ^ (1 - x))
          (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) from by simpa using hpow.const_mul _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · exact Eventually.of_forall (fun _ => zero_le)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact lintegral_unitCircle_le_shrinking_support S R C x (1 - r ^ 2) hR hC
      (by nlinarith [hr.1, hr.2]) (f r) (hbound r hr) (hsupport r hr)
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate
namespace EHP
theorem exists_uniform_real_length_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → (length p).toReal ≤ C := by
  obtain ⟨q, hq, hdeg, _, hmax⟩ := exists_length_maximizer n hn
  refine ⟨(length q).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro p hp hd
  exact ENNReal.toReal_mono (length_lt_top q (by omega)).ne (hmax p hp hd)
theorem tendsto_negative_boundary_mass (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    Tendsto (fun r : ℝ => ∫⁻ ξ in sphere (0 : ℂ) 1,
      ENNReal.ofReal ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
        ((length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
          (circleNormalizationScale n ((r : ℂ) * ξ)))).toReal - (length (model n)).toReal))
      ∂(μH[1] : Measure ℂ)) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
  classical
  obtain ⟨R, hR, hsupport⟩ := exists_exceptional_direction_support n hn
  obtain ⟨C, hC, hbound⟩ := exists_uniform_real_length_bound n (by omega)
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hfin := criticalValues_finite (F 0) (by rw [(hF 0 h0).2.1]; omega)
  let S := hfin.toFinset
  let q (r : ℝ) (ξ : ℂ) := circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
    (circleNormalizationScale n ((r : ℂ) * ξ))
  have hspec (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) :
      (q r ξ).Monic ∧ (q r ξ).natDegree = n := by
    have hu : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
    have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1, hu, mul_one] using hr.2
    have H := normalized_mobius_flow_spec n hn F hF hder hcv _ hβ
    exact ⟨H.1, H.2.1⟩
  apply tendsto_lintegral_shrinking_pole_support S R C ((n : ℝ)⁻¹) hR.le hC
    (by have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
        exact inv_lt_one_of_one_lt₀ hnreal)
  · intro r hr ξ hξ
    apply ENNReal.ofReal_le_ofReal
    have hb := hbound (q r ξ) (hspec r hr ξ hξ).1 (hspec r hr ξ hξ).2
    have ht : 0 ≤ (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _
    have H := mul_le_mul_of_nonneg_left
      (show (length (q r ξ)).toReal - (length (model n)).toReal ≤ C by
        linarith [ENNReal.toReal_nonneg (a := length (model n))]) ht
    simpa only [q, mul_comm] using! H
  · intro r hr ξ hξ hne
    have ht : 0 < (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
    have hpos : 0 < (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
        ((length (q r ξ)).toReal - (length (model n)).toReal) :=
      ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
    have hgt : length (model n) < length (q r ξ) := by
      by_contra hnot
      have H := ENNReal.toReal_mono (length_model_lt_top n (by omega)).ne (le_of_not_gt hnot)
      have := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr H)
      exact (not_le_of_gt hpos) this
    obtain ⟨v, hv, hdist⟩ := hsupport F hF hder hcv r hr.1.le hr.2 ξ
      (by simpa only [mem_sphere, dist_zero_right] using hξ) hgt
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨by simpa only [S, Set.Finite.mem_toFinset] using hv,
      ⟨hξ, hdist⟩⟩⟩
end EHP
end
end
