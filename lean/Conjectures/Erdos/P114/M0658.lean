import Conjectures.Erdos.P114.M0363
import Conjectures.Erdos.P114.M0338
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Conjectures.Erdos.P114.M0380
import Conjectures.Erdos.P114.M0641
import Conjectures.Erdos.P114.M0302
section
noncomputable section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem source_target_averaged_length_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (K : Set ℂ) (hK : ∀ v ∈ K, R * ‖v‖ < 1) (hcompact : IsCompact K)
    (hfinite : μH[1] ((F 0).eval ⁻¹' K) < ⊤) :
    ∃ H : ((F 0).eval ⁻¹' K) → ℂ → ℂ,
      (∀ z, H z 0 = 1) ∧
      (∀ z, AnalyticOnNhd ℂ (H z) (ball (0 : ℂ) R)) ∧
      (∀ z β, β ∈ ball (0 : ℂ) R → H z β ^ 2 = deriv (Φ β) z) ∧
      (∀ z, deriv (H z) 0 = (deformationQuotient (F 0)).derivative.eval (z : ℂ) / 2) ∧
      (∀ k : ℕ, Measurable (fun z => iteratedDeriv k (H z) 0 / (k.factorial : ℂ))) ∧
      (∀ r : ℝ, 0 < r → r < R →
        (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi),
            μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
              (mobius (circleMap 0 r θ) '' K)) =
        ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
          ∫⁻ z : ((F 0).eval ⁻¹' K),
            ENNReal.ofReal (‖iteratedDeriv k (H z) 0 / (k.factorial : ℂ)‖ ^ 2)
            ∂((μH[1] : Measure ℂ).comap Subtype.val)) := by
  have hdom (z : ((F 0).eval ⁻¹' K)) : R * ‖(F 0).eval (z : ℂ)‖ < 1 := by
    exact hK _ z.property
  choose H hH0 hHa hpow hParseval hfirst using
    (fun z : ((F 0).eval ⁻¹' K) =>
      source_parameter_parseval n hn F R hR Φ hF hder hΦ0 hΦ hcomp han z (hdom z))
  let J : ((F 0).eval ⁻¹' K) → ℂ → ℂ := fun z β => deriv (Φ β) z
  have hJa (z : ((F 0).eval ⁻¹' K)) : AnalyticOnNhd ℂ (J z) (ball (0 : ℂ) R) :=
    source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z (hdom z)
  have hJm (β : ℂ) (_hβ : β ∈ ball (0 : ℂ) R) : Measurable (fun z => J z β) :=
    (measurable_deriv (Φ β)).comp measurable_subtype_coe
  have hmcoeff (k : ℕ) : Measurable (fun z => iteratedDeriv k (H z) 0 / (k.factorial : ℂ)) :=
    (measurable_normalized_sqrt_deriv J H R hR hJa hJm hHa hH0 hpow k).div_const _
  refine ⟨H, hH0, hHa, hpow, hfirst, hmcoeff, ?_⟩
  have hn0 : 0 < (F 0).natDegree := by rw [(hF 0 (mem_ball_self hR)).2]; omega
  have hs : MeasurableSet ((F 0).eval ⁻¹' K) :=
    (((F 0).isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn0)).isCompact_preimage hcompact).measurableSet
  let μ : Measure (((F 0).eval ⁻¹' K)) := (μH[1] : Measure ℂ).comap Subtype.val
  have hμfinite : μ univ < ∞ := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (((F 0).eval ⁻¹' K)))) from
      comap_subtype_coe_apply hs _ univ]
    simpa only [image_univ, Subtype.range_coe] using hfinite
  let : IsFiniteMeasure μ := ⟨hμfinite⟩
  intro r hr hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hl (θ : ℝ) :
      μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
        (mobius (circleMap 0 r θ) '' K)) =
      ∫⁻ z : ((F 0).eval ⁻¹' K), ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ := by
    rw [source_flow_target_length n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj han
      K hK hcompact hfinite _ (hcircle θ)]
    dsimp only [J, μ]
    simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using!
      (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => ENNReal.ofReal ‖deriv (Φ (circleMap 0 r θ)) z‖)).symm
  have HP := integrated_normalized_sqrt_parseval μ J H R r hr hrR hJa hJm hHa hH0 hpow
  rw [← HP]
  congr 1
  apply lintegral_congr
  exact hl
end EHP
end
end
section
noncomputable section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem source_target_length_growth (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (K : Set ℂ) (hK : ∀ v ∈ K, R * ‖v‖ < 1) (hcompact : IsCompact K)
    (hfinite : μH[1] ((F 0).eval ⁻¹' K) < ⊤)
    (r : ℝ) (hr : 0 < r) (hrR : r < R) (β : ℂ) (hβ : ‖β‖ < r) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' K)) ≤ μH[1] ((F 0).eval ⁻¹' K) +
      ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r)) *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi),
            μH[1] ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' K))) := by
  obtain ⟨H, hH0, hHa, hpow, _, _, _⟩ := source_target_averaged_length_parseval
    n hn F R hR Φ hF hder hΦ0 hΦ hcomp han hinj K hK hcompact hfinite
  let J : ((F 0).eval ⁻¹' K) → ℂ → ℂ := fun z β => deriv (Φ β) z
  have hJa (z : ((F 0).eval ⁻¹' K)) : AnalyticOnNhd ℂ (J z) (ball (0 : ℂ) R) :=
    source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z (hK _ z.property)
  have hJm (β : ℂ) (_hβ : β ∈ ball (0 : ℂ) R) : Measurable (fun z => J z β) :=
    (measurable_deriv (Φ β)).comp measurable_subtype_coe
  have hn0 : 0 < (F 0).natDegree := by rw [(hF 0 (mem_ball_self hR)).2]; omega
  have hs : MeasurableSet ((F 0).eval ⁻¹' K) :=
    (((F 0).isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn0)).isCompact_preimage hcompact).measurableSet
  let μ : Measure (((F 0).eval ⁻¹' K)) := (μH[1] : Measure ℂ).comap Subtype.val
  have hμ : μ univ = μH[1] ((F 0).eval ⁻¹' K) := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (((F 0).eval ⁻¹' K)))) from
      comap_subtype_coe_apply hs _ univ]
    simp only [image_univ, Subtype.range_coe]
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; exact hfinite⟩
  have hl (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      μH[1] ((F t).eval ⁻¹' (mobius t '' K)) =
        ∫⁻ z : ((F 0).eval ⁻¹' K), ENNReal.ofReal ‖J z t‖ ∂μ := by
    rw [source_flow_target_length n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj han
      K hK hcompact hfinite t ht]
    dsimp only [J, μ]
    simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using!
      (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => ENNReal.ofReal ‖deriv (Φ t) z‖)).symm
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hβR : β ∈ ball (0 : ℂ) R := by simpa using hβ.trans hrR
  have HG := integrated_normalized_sqrt_growth μ J H R r hr hrR hJa hJm hHa hH0 hpow β hβ
  rw [hμ, ← hl β hβR] at HG
  simpa only [hl _ (hcircle _)] using HG
end EHP
end
end
section
noncomputable section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
theorem bounded_real_target_growth (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (T r : ℝ) (hT : 1 < T) (hr : 0 < r) (hrT : r < 1 / T)
    (β : ℂ) (hβ : ‖β‖ < r) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' (Complex.ofReal '' Icc (-T) T))) ≤
      μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-T) T)) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r) *
          (mobiusUniversalBound n * (1 / (2 * r)) ^ ((n : ℝ)⁻¹) /
            (1 - (n : ℝ)⁻¹))) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨R, hrR, hRT⟩ := exists_between hrT
  have hR : 0 < R := hr.trans hrR
  have hR1 : R < 1 := hRT.trans (by simpa only [one_div] using (inv_lt_one₀ hT0).mpr hT)
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ :=
    exists_univalent_source_flow_on_ball n hn F hF hder hcv R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n :=
    fun t ht => ⟨(hF t (hsub ht)).1, (hF t (hsub ht)).2.1⟩
  have hder' := fun j t ht => hder j t (hsub ht)
  let K : Set ℂ := Complex.ofReal '' Icc (-T) T
  have hreal : ∀ w ∈ K, w.im = 0 := by rintro w ⟨t, ht, rfl⟩; simp
  have hK : ∀ w ∈ K, R * ‖w‖ < 1 := by
    rintro w ⟨t, ht, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc
      R * |t| ≤ R * T := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hR.le
      _ < 1 := (lt_div_iff₀ hT0).mp hRT
  have hcompact : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] ((F 0).eval ⁻¹' K) < ⊤ :=
    inverse_real_compact_length_lt_top (F 0)
      (by rw [(hF 0 (mem_ball_self zero_lt_one)).2.1]; omega) K hcompact hreal
  have H := source_target_length_growth n hn F R hR Φ hF' hder' hΦ0 hΦ hcomp han hinj
    K hK hcompact hfinite r hr hrR β hβ
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]
    exact hrR.trans hR1
  have HA := averaged_moved_real_target_length_le n hn F r hr
    (fun θ => ⟨(hF _ (hcircle θ)).1, (hF _ (hcircle θ)).2.1⟩) K hreal
  have he : 0 ≤ seriesPerturbationFactor (‖β‖ / r) :=
    seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  calc
    _ ≤ _ := H
    _ ≤ μH[1] ((F 0).eval ⁻¹' K) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r)) *
          ENNReal.ofReal (mobiusUniversalBound n * (1 / (2 * r)) ^ ((n : ℝ)⁻¹) /
            (1 - (n : ℝ)⁻¹)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul he]
end EHP
end
end
section
noncomputable section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
theorem continuousAt_seriesPerturbationFactor (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) :
    ContinuousAt seriesPerturbationFactor q := by
  have hs : Real.sqrt (1 - q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hd : ContinuousAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2)) q :=
    continuousAt_id.div ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt) hs
  exact hd.add (hd.pow 2)
theorem bounded_real_target_growth_limit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (T : ℝ) (hT : 1 < T) (β : ℂ) (hβ : ‖β‖ * T < 1) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' (Complex.ofReal '' Icc (-T) T))) ≤
      μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-T) T)) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖ * T) *
          (mobiusUniversalBound n * (T / 2) ^ ((n : ℝ)⁻¹) /
            (1 - (n : ℝ)⁻¹))) := by
  have hT0 : 0 < T := by linarith
  let b : ℝ := 1 / T
  have hb : 0 < b := by dsimp [b]; positivity
  have hβb : ‖β‖ < b := (lt_div_iff₀ hT0).mpr hβ
  have hq0 : 0 ≤ ‖β‖ / b := div_nonneg (norm_nonneg _) hb.le
  have hq1 : ‖β‖ / b < 1 := (div_lt_one hb).mpr hβb
  have hquot : ContinuousAt (fun r : ℝ => ‖β‖ / r) b :=
    continuousAt_const.div continuousAt_id hb.ne'
  have hfactor : ContinuousAt (fun r : ℝ => seriesPerturbationFactor (‖β‖ / r)) b :=
    (continuousAt_seriesPerturbationFactor _ hq0 hq1).comp hquot
  have hbase : ContinuousAt (fun r : ℝ => 1 / (2 * r)) b :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (show (2 : ℝ) * b ≠ 0 from mul_ne_zero (by norm_num) hb.ne')
  have hpower := hbase.rpow_const (p := (n : ℝ)⁻¹)
    (Or.inl (by positivity : 1 / (2 * b) ≠ 0))
  have hc := hfactor.mul ((hpower.const_mul (mobiusUniversalBound n)).div_const (1 - (n : ℝ)⁻¹))
  have hlimit := ENNReal.tendsto_ofReal hc.tendsto
  have H := ge_of_tendsto
    ((tendsto_const_nhds.add hlimit).mono_left (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b))
    (show ∀ᶠ r : ℝ in 𝓝[<] b,
      μH[1] ((F β).eval ⁻¹' (mobius β '' (Complex.ofReal '' Icc (-T) T))) ≤
        μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-T) T)) +
          ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r) *
            (mobiusUniversalBound n * (1 / (2 * r)) ^ ((n : ℝ)⁻¹) /
              (1 - (n : ℝ)⁻¹))) from by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds,
        (eventually_gt_nhds hβb).filter_mono nhdsWithin_le_nhds] with r hr hr0 hβr
      exact bounded_real_target_growth n hn F hF hder hcv T r hT hr0 hr β hβr)
  have hb1 : ‖β‖ / b = ‖β‖ * T := by simp [b]
  have hb2 : 1 / (2 * b) = T / 2 := by dsimp [b]; field_simp
  simpa only [Pi.mul_apply, hb1, hb2] using H
end EHP
end
end
