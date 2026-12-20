import Conjectures.Erdos.P114.M0495
import Conjectures.Erdos.P114.M0186
import Conjectures.Erdos.P114.M0176
import Conjectures.Erdos.P114.M0469
import Conjectures.Erdos.P114.M0413
import Conjectures.Erdos.P114.M0374
import Conjectures.Erdos.P114.M0349
section
noncomputable section
open Polynomial Set Filter MeasureTheory Metric Complex
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem normalized_critical_zero_diameter_pos (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℂ) (hc : IsCentered (monicFromCoefficients n a))
    (ha : ‖a‖ = 1) (hz : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a)) :
    0 < diam (criticalValues (monicFromCoefficients n a)) := by
  obtain ⟨ε, hε, hg⟩ := exists_critical_value_lower_bound n hn
  obtain ⟨ζ, hζ, hval⟩ := hg a hc ha
  have H := dist_le_diam_of_mem
    (criticalValues_finite (monicFromCoefficients n a)
      (by rw [monicFromCoefficients_natDegree]; omega)).isCompact.isBounded
    (show (monicFromCoefficients n a).eval ζ ∈ criticalValues (monicFromCoefficients n a)
      from ⟨ζ, hζ, rfl⟩) hz
  rw [dist_zero_right] at H
  exact hε.trans (hval.trans_le H)
theorem exists_small_curvature_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) →
      ∀ A : ℂ, ‖A‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
      μH[1] ((monicFromCoefficients n a).eval ⁻¹' circleThroughZero A t) <
        μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero A t) := by
  classical
  by_contra! h
  have hex (k : ℕ) : ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) ∧
      ∃ A : ℂ, ‖A‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
        μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero A t) ≤
          μH[1] ((monicFromCoefficients n a).eval ⁻¹' circleThroughZero A t) :=
    h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han haz A hA t ht hts hbad using hex
  have hcompact := (isCompact_sphere (0 : Fin n → ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1)
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun k => show (a k, A k) ∈ sphere (0 : Fin n → ℂ) 1 ×ˢ sphere (0 : ℂ) 1 from
      ⟨by simpa only [mem_sphere, dist_zero_right] using han k,
       by simpa only [mem_sphere, dist_zero_right] using hA k⟩)
  have hlim₁ : Tendsto (fun k => a (φ k)) atTop (𝓝 b.1) := by
    simpa only using! (continuous_fst.tendsto b).comp hlim
  have hlim₂ : Tendsto (fun k => A (φ k)) atTop (𝓝 b.2) := by
    simpa only using! (continuous_snd.tendsto b).comp hlim
  have hcoeff (j : ℕ) : Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n b.1).coeff j)) :=
    (continuous_monicFromCoefficients_coeff n j).tendsto b.1 |>.comp hlim₁
  have hcenter : IsCentered (monicFromCoefficients n b.1) :=
    (isClosed_centered_coefficients n (by omega)).mem_of_tendsto hlim₁
      (Eventually.of_forall (fun k => hac (φ k)))
  have hnorm : ‖b.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hb.1
  have hzero : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n b.1) :=
    (isClosed_prescribed_critical_value n hn 0).mem_of_tendsto hlim₁
      (Eventually.of_forall (fun k => haz (φ k)))
  have hunit : ‖b.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hb.2
  have htlim : Tendsto (fun k => t (φ k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (ht (φ k)).le) (fun k => (hts (φ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hpositive := affineLineDeficit_pos_of_critical_diameter
    (monicFromCoefficients n b.1) (monicFromCoefficients_monic n b.1)
    (by rw [monicFromCoefficients_natDegree]; exact hn) hcenter
    (normalized_critical_zero_diameter_pos n hn b.1 hcenter hnorm hzero)
    0 (conj b.2) (by simpa only [norm_conj] using hunit)
  have H := tendsto_circle_inverse_model_difference
    (fun k => monicFromCoefficients n (a (φ k))) (monicFromCoefficients n b.1)
    (monicFromCoefficients_monic n b.1)
    (by rw [monicFromCoefficients_natDegree]; exact hn)
    (fun k => monicFromCoefficients_monic n (a (φ k)))
    (fun k => by simp only [monicFromCoefficients_natDegree])
    (fun k => hac (φ k)) hcoeff (fun k => A (φ k)) b.2
    (fun k => hA (φ k)) hunit hlim₂
    (fun k => t (φ k)) (fun k => (ht (φ k)).ne') htlim
  have hnonpos : affineLineDeficit (monicFromCoefficients n b.1) 0 (conj b.2) ≤ 0 := by
    apply le_of_tendsto H
    apply Eventually.of_forall
    intro k
    rw [monicFromCoefficients_natDegree]
    apply sub_nonpos.mpr
    apply ENNReal.toReal_mono
    · exact (inverse_circleThroughZero_length_lt_top
        (monicFromCoefficients n (a (φ k)))
        (by rw [monicFromCoefficients_natDegree]; omega)
        (A (φ k)) (hA (φ k)) (t (φ k)) (ht (φ k)).ne').ne
    · exact hbad (φ k)
  exact (not_le_of_gt hpositive) hnonpos
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
theorem exists_critical_cluster_strict_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      ∀ v : ℂ, v ∈ criticalValues p → ‖v‖ = 1 →
      diam (criticalValues p) < δ → p ≠ X ^ n + C v →
      length p < length (model n) := by
  obtain ⟨ε, hε, hg⟩ := exists_critical_value_lower_bound n hn
  obtain ⟨t₀, ht₀, hsmall⟩ := exists_small_curvature_comparison n hn
  refine ⟨ε * t₀, mul_pos hε ht₀, ?_⟩
  intro p hp hd hcenter v hcv hv hdiam hnot
  let q := p - C v
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp (by omega) v
  have hdq : q.natDegree = n := (natDegree_sub_C (p := p) (a := v)).trans hd
  let a := Polynomial.toFn n q
  have heqa : monicFromCoefficients n a = q := by
    have H := monicFromCoefficients_toFn q hq
    rw [hdq] at H
    exact H
  have headd : monicFromCoefficients n a + C v = p := by rw [heqa]; exact sub_add_cancel _ _
  have ha0 : a ≠ 0 := by
    intro hz
    have H := headd
    rw [hz, (monicFromCoefficients_eq_power_iff n 0).mpr rfl] at H
    exact hnot H.symm
  have hca : IsCentered (monicFromCoefficients n a) := by
    rw [heqa]
    exact isCentered_sub_C p (by omega) hcenter v
  have hza : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) := by
    rw [heqa]
    exact sub_critical_value_has_zero p v hcv
  obtain ⟨s, hs, hunit⟩ := exists_positive_unit_coefficient_scale n a ha0
  let b := scaledCoefficients n s a
  have hcb : IsCentered (monicFromCoefficients n b) :=
    scaledCoefficients_centered n (by omega) s a hca
  have hzb : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n b) :=
    scaled_coefficients_preserves_critical_zero n a s hs.ne' hza
  have hqbound : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ diam (criticalValues p) := by
    rw [heqa]
    exact sub_critical_value_bound p (by omega) v hcv
  obtain ⟨ζ, hζ, hval⟩ := hg b hcb hunit
  have hbval := scaledCoefficients_critical_bound n s hs a (diam (criticalValues p))
    hqbound ζ hζ
  have hgap : ε < s ^ n * diam (criticalValues p) := hval.trans_le hbval
  have hsn : 0 < s ^ n := pow_pos hs n
  have hcurv : (s ^ n)⁻¹ < t₀ := by
    rw [inv_eq_one_div, div_lt_iff₀ hsn]
    have H := mul_lt_mul_of_pos_left hdiam hsn
    have H' : ε * 1 < ε * (t₀ * s ^ n) := by nlinarith [H, hgap]
    nlinarith
  have H := hsmall b hcb hunit hzb (-I * conj v) (critical_circle_direction_norm v hv)
    (s ^ n)⁻¹ (inv_pos.mpr hsn) hcurv
  rw [scaled_coefficients_circle_length n a s hs v hv,
    scaled_power_circle_length n (by omega) s hs v hv, headd] at H
  by_contra h
  exact (not_le_of_gt H) (mul_le_mul_of_nonneg_left (le_of_not_gt h) (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s))
theorem exists_critical_cluster_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      ∀ v : ℂ, v ∈ criticalValues p → ‖v‖ = 1 → diam (criticalValues p) < δ →
      length p ≤ length (model n) ∧
        (length p = length (model n) ↔ p = X ^ n + C v) := by
  obtain ⟨δ, hδ, hstrict⟩ := exists_critical_cluster_strict_comparison n hn
  refine ⟨δ, hδ, ?_⟩
  intro p hp hd hc v hcv hv hdiam
  by_cases he : p = X ^ n + C v
  · have hl : length p = length (model n) := by
      rw [he]
      simpa only [extremalPolynomial, map_zero, sub_zero, map_neg, sub_neg_eq_add] using
        length_extremalPolynomial n (by omega) 0 (-v) (by simpa only [norm_neg] using hv)
    exact ⟨hl.le, ⟨fun _ => he, fun _ => hl⟩⟩
  · have hlt := hstrict p hp hd hc v hcv hv hdiam he
    exact ⟨hlt.le, ⟨fun h => (hlt.ne h).elim, fun h => (he h).elim⟩⟩
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
theorem criticalValues_nonempty_of_two_le (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (criticalValues p).Nonempty := by
  have hd : 0 < p.derivative.natDegree := by rw [natDegree_derivative]; omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root p.derivative
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨p.eval ζ, ζ, hζ, rfl⟩
theorem normalized_mobius_critical_value (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) (w : ℂ)
    (hw : w ∈ criticalValues
      (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β))) :
    ∃ v ∈ criticalValues (F 0),
      w + star β = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n (by omega) β hnorm
  obtain ⟨ζ, hζ, rfl⟩ := hw
  have hz := (circleNormalizedPolynomial_critical (F β) β ζ _ ha.ne').mp hζ
  obtain ⟨η, hη, he⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht z hz => mobius_denominator_ne_zero (by simpa using ht)
      (hcv z ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega))).mp hz)).le)
    β hβ _ hz
  refine ⟨(F 0).eval η, ⟨η, hη, rfl⟩, ?_⟩
  have hpowc : (circleNormalizationScale n β : ℂ) ^ n =
      ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hpow
  dsimp only
  rw [circleNormalizedPolynomial_eval, (hF β hβ).2.1, hpowc, he, sub_add_cancel]
theorem normalized_critical_values_in_ball (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) (R : ℝ) (hR : 0 < R)
    (hden : ∀ v ∈ criticalValues (F 0), (1 - ‖β‖ ^ 2) / R ≤ ‖1 - β * v‖) :
    criticalValues (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)) ⊆
      closedBall (-star β) R := by
  intro w hw
  obtain ⟨v, hv, he⟩ := normalized_mobius_critical_value n hn F hF hder hcv β hβ w hw
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcv ζ hζ
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have hdz : 0 < ‖1 - β * v‖ := norm_pos_iff.mpr (mobius_denominator_ne_zero hnorm hvnorm.le)
  have hb := (div_le_iff₀ hR).mp (hden v hv)
  simp only [mem_closedBall, dist_eq_norm, sub_neg_eq_add, he, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos ht, mobius, norm_div, hvnorm, mul_one_div]
  exact (div_le_iff₀ hdz).mpr (by nlinarith)
theorem exists_normalized_comparison_outside_poles (n : ℕ) (hn : 2 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ F : ℂ → ℂ[X],
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) →
      ∀ β ∈ ball (0 : ℂ) 1,
      (∀ v ∈ criticalValues (F 0), K * (1 - ‖β‖ ^ 2) ≤ ‖1 - β * v‖) →
      length (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)) ≤
        length (model n) := by
  obtain ⟨δ, hδ, hcomp⟩ := exists_critical_cluster_comparison n hn
  refine ⟨4 / δ, by positivity, ?_⟩
  intro F hF hd hcv β hβ hden
  obtain ⟨hp, hdeg, hc, hcrit⟩ := normalized_mobius_flow_spec n hn F hF hd hcv β hβ
  let q := circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)
  have hball : criticalValues q ⊆ closedBall (-star β) (δ / 4) := by
    apply normalized_critical_values_in_ball n hn F hF hd hcv β hβ (δ / 4) (by positivity)
    intro v hv
    convert hden v hv using 1; field_simp
  have hdiam : diam (criticalValues q) < δ :=
    (diam_le_of_subset_closedBall (by positivity : 0 ≤ δ / 4) hball).trans_lt (by linarith)
  obtain ⟨v, hv⟩ := criticalValues_nonempty_of_two_le q (by rw [show q.natDegree = n from hdeg]; exact hn)
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcrit ζ hζ
  exact (hcomp q hp hdeg hc v hv hvnorm hdiam).1
end EHP
end
end
