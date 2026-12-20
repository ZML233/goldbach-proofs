import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part010
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part013
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part014
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part015
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part016
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part017

noncomputable section WrapFile0849
open Set
open scoped Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_dirichlet_solution_barriers {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K) (hKne : K.Nonempty)
    {B₀ r : CoordinateSpace n 4 → ℝ} (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r)
    (F : CoordinateSpace n 4 → ℝ) (hF : Continuous F)
    (hA : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hzero : ∀ x ∈ K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hFpos : ∀ x ∈ K, 0 < F x)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 2 u →
      (∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      (∀ x ∈ K, x ∉ interior K → u x = 0) →
      ∀ x ∈ K, B * r x ≤ u x ∧ u x ≤ b * r x := by
  obtain ⟨b, B, hb, hbB, hbounds⟩ := exists_uniform_moore_barriers hn hK hKne
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r) F
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀) (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    hF hA hR hzero hFpos
  refine ⟨b, B, hb, hbB, ?_⟩
  intro u hu husol heq hubd
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x ∈ K, B₀ x + B • r x ≤ B₀ x + u x := by
    apply quaternionic_dirichlet_comparison hn hK (hB₀.add (hr.const_smul B)) (hB₀.add hu)
    · intro x hx
      rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact moore_barrier_matrix_posDef _ _ (hA x (interior_subset hx))
        (hR x (interior_subset hx)) hB
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hbounds x (interior_subset hx)).2.le
    · intro x hx hxi
      simp [hrbd x hx hxi, hubd x hx hxi]
  have hupper : ∀ x ∈ K, B₀ x + u x ≤ B₀ x + b • r x := by
    apply quaternionic_dirichlet_comparison hn hK (hB₀.add hu) (hB₀.add (hr.const_smul b)) husol
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hbounds x (interior_subset hx)).1.le
    · intro x hx hxi
      simp [hrbd x hx hxi, hubd x hx hxi]
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0849

noncomputable section WrapFile0092
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set BoxIntegral Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_toReal_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {G : X → ℝ≥0∞} (hG : Measurable G) (hGtop : ∀ x, G x ≠ ∞) (p : ℝ≥0∞) :
    eLpNorm (fun x => (G x).toReal) p μ = eLpNorm G p μ := by
  apply eLpNorm_congr_enorm_ae (hG.ennreal_toReal.aestronglyMeasurable) hG.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hGtop x), enorm_eq_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_centered_envelope {n : ℕ} [NeZero n]
    (f : Space n → ℝ) (G : Space n → ℝ≥0∞) (hfn : ∀ x, 0 ≤ f x)
    (hfc : Continuous f) (hf : Integrable f) (hG : Measurable G) (hGtop : ∀ x, G x ≠ ∞)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ n + 1) ^ p < 1)
    (hosc : ∀ Q : Box (Fin n), IsCubeBox Q → ∃ c : ℝ, ∀ x ∈ euclideanBox Q,
      (∫⁻ y in euclideanBox Q, ‖f y - c‖ₑ) / volume (euclideanBox Q) ≤ G x) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      2 * ((ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ n + 1) / γ)) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have h := eLpNorm_le_of_euclidean_centered_oscillation f (fun x => (G x).toReal)
    hfn (fun _ => ENNReal.toReal_nonneg) hfc hf hG.ennreal_toReal.aestronglyMeasurable
    hp hγ hsmall ?_
  · rwa [eLpNorm_toReal_eq volume hG hGtop] at h
  · intro Q hQ
    obtain ⟨c, hc⟩ := hosc Q hQ
    refine ⟨c, fun x hx => ?_⟩
    simpa only [ENNReal.ofReal_toReal (hGtop x)] using hc x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_ne_top_of_bounded {n : ℕ} {f : Space n → ℝ≥0∞}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hf : ∀ x, f x ≤ C) (x : Space n) :
    ballMaximal volume f x ≠ ∞ := by
  exact ne_top_of_le_ne_top hC ((ballMaximal_mono volume hf x).trans
    (ballMaximal_const_le volume C (fun x r hr => euclidean_ball_finite_pos x hr) x))

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0092

noncomputable section WrapFile0731
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderCartesianEquiv : CylinderSpace ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderCartesianEquiv_apply (x : CylinderSpace) :
    cylinderCartesianEquiv x = (x 0, x 1, x 2) := by
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderCartesianEquiv_point (t r θ : ℝ) :
    cylinderCartesianEquiv (cylinderPoint t r θ) = (t, r * Real.cos θ, r * Real.sin θ) := by
  rw [cylinderCartesianEquiv_apply]
  simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderCartesianEquiv_measurePreserving : MeasurePreserving cylinderCartesianEquiv := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  exact h3.comp (h2.comp h1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAngularAverage_eq_centered (f : CylinderSpace → ℝ) (t r : ℝ) :
    cylinderAngularAverage f t r = ∫ θ in (-Real.pi)..Real.pi, f (cylinderPoint t r θ) := by
  have hp : Function.Periodic (fun θ => f (cylinderPoint t r θ)) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [cylinderPoint_add_two_pi]
  have he := hp.intervalIntegral_add_eq 0 (-Real.pi)
  have he' : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [zero_add, he', cylinderAngularAverage] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderCartesianEquiv_symm_apply (p : ℝ × ℝ × ℝ) :
    cylinderCartesianEquiv.symm p = p.1 • cylinderAxis 0 +
      p.2.1 • cylinderAxis 1 + p.2.2 • cylinderAxis 2 := by
  apply cylinderCartesianEquiv.injective
  simp [cylinderCartesianEquiv_apply, cylinderAxis, EuclideanSpace.basisFun_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cylinderCartesianEquiv_symm : Continuous cylinderCartesianEquiv.symm := by
  simp_rw [show (fun p => cylinderCartesianEquiv.symm p) =
      (fun p : ℝ × ℝ × ℝ => p.1 • cylinderAxis 0 + p.2.1 • cylinderAxis 1 + p.2.2 • cylinderAxis 2) by
    funext p; exact cylinderCartesianEquiv_symm_apply p]
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderComplexEquiv : CylinderSpace ≃ᵐ ℝ × ℂ :=
  cylinderCartesianEquiv.trans ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivRealProd.symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderComplexEquiv_apply (x : CylinderSpace) :
    cylinderComplexEquiv x = (x 0, (x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := by
  apply Prod.ext
  · rfl
  · apply Complex.ext
    · change x 1 = ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I).re
      simp
    · change x 2 = ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I).im
      simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderComplexEquiv_measurePreserving : MeasurePreserving cylinderComplexEquiv :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_real_prod.symm).comp
    cylinderCartesianEquiv_measurePreserving

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderComplexEquiv_symm_apply (t : ℝ) (z : ℂ) :
    cylinderComplexEquiv.symm (t, z) = cylinderCartesianEquiv.symm (t, z.re, z.im) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cylinderComplexEquiv_symm : Continuous cylinderComplexEquiv.symm :=
  continuous_cylinderCartesianEquiv_symm.comp
    (continuous_fst.prodMk ((Complex.continuous_re.comp continuous_snd).prodMk
      (Complex.continuous_im.comp continuous_snd)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderComplexEquiv_symm_polar (t r θ : ℝ) :
    cylinderComplexEquiv.symm (t, Complex.polarCoord.symm (r, θ)) = cylinderPoint t r θ := by
  rw [cylinderComplexEquiv_symm_apply]
  apply cylinderCartesianEquiv.injective
  simp [cylinderCartesianEquiv_point, Complex.polarCoord_symm_apply,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderComplexEquiv_point (t r θ : ℝ) :
    cylinderComplexEquiv (cylinderPoint t r θ) = (t, Complex.polarCoord.symm (r, θ)) := by
  rw [← cylinderComplexEquiv_symm_polar t r θ, MeasurableEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderComplexCoordinate_dist_le (x y : CylinderSpace) :
    dist (cylinderComplexEquiv x).2 (cylinderComplexEquiv y).2 ≤ 2 * dist x y := by
  have h := Complex.norm_le_abs_re_add_abs_im ((cylinderComplexEquiv x).2 - (cylinderComplexEquiv y).2)
  have h1 := PiLp.norm_apply_le (x - y) (1 : Fin 3)
  have h2 := PiLp.norm_apply_le (x - y) (2 : Fin 3)
  simp only [cylinderComplexEquiv_apply, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, add_zero, zero_add, mul_one, PiLp.sub_apply, Real.norm_eq_abs] at h h1 h2
  rw [dist_eq_norm, dist_eq_norm, cylinderComplexEquiv_apply, cylinderComplexEquiv_apply]
  linarith

end OAI.Analysis.PDE.Concentration
end WrapFile0731

noncomputable section WrapFile0736
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderShell (t₀ t₁ a b : ℝ) : Set CylinderSpace :=
  cylinderComplexEquiv ⁻¹' (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderPoint_mem_shell {t₀ t₁ a b t r θ : ℝ}
    (ht : t ∈ Icc t₀ t₁) (hr : r ∈ Icc a b) (hr0 : 0 ≤ r) :
    cylinderPoint t r θ ∈ cylinderShell t₀ t₁ a b := by
  change cylinderComplexEquiv (cylinderPoint t r θ) ∈ Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}
  rw [cylinderComplexEquiv_point]
  exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_nonneg hr0] using hr⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_complexAnnulus (a b : ℝ) : IsCompact {z : ℂ | ‖z‖ ∈ Icc a b} := by
  apply (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_cylinderShell (t₀ t₁ a b : ℝ) : IsCompact (cylinderShell t₀ t₁ a b) := by
  have he : cylinderShell t₀ t₁ a b = cylinderComplexEquiv.symm ''
      (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}) := by
    exact (cylinderComplexEquiv.toEquiv.image_symm_eq_preimage _).symm
  rw [he]
  exact (isCompact_Icc.prod (isCompact_complexAnnulus a b)).image continuous_cylinderComplexEquiv_symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderShell_integral {f : CylinderSpace → ℝ} (hf : Continuous f)
    {t₀ t₁ a b : ℝ} (ht : t₀ ≤ t₁) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in cylinderShell t₀ t₁ a b, f x) =
      ∫ t in t₀..t₁, ∫ r in a..b, r * cylinderAngularAverage f t r := by
  let F : ℝ × ℂ → ℝ := fun p => f (cylinderComplexEquiv.symm p)
  have hF : Continuous F := hf.comp continuous_cylinderComplexEquiv_symm
  have hi : IntegrableOn F (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_complexAnnulus a b))
  have he := cylinderComplexEquiv_measurePreserving.setIntegral_preimage_emb
    cylinderComplexEquiv.measurableEmbedding F (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})
  have he' : (∫ x in cylinderShell t₀ t₁ a b, f x) =
      ∫ p in Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}, F p := by
    simpa only [F, cylinderShell, MeasurableEquiv.symm_apply_apply] using he
  have hp : (∫ p in Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}, F p) =
      ∫ t in Icc t₀ t₁, ∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, F (t, z) := setIntegral_prod F hi
  rw [he', hp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hFt : Continuous (fun z : ℂ => F (t, z)) := hF.comp (continuous_const.prodMk continuous_id)
  rw [complex_annulus_integral hFt ha hab]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  congr 1
  rw [cylinderAngularAverage_eq_centered]
  apply intervalIntegral.integral_congr
  intro θ _
  exact congrArg f (cylinderComplexEquiv_symm_polar t r θ)

end OAI.Analysis.PDE.Concentration
end WrapFile0736

noncomputable section WrapFile0743
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderShell_eq_image {t₀ t₁ a b : ℝ} (ha : 0 ≤ a) :
    cylinderShell t₀ t₁ a b =
      (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) ''
        (Icc t₀ t₁ ×ˢ (Icc a b ×ˢ Icc (-Real.pi) Real.pi)) := by
  ext x
  constructor
  · intro hx
    let z := (cylinderComplexEquiv x).2
    refine ⟨((cylinderComplexEquiv x).1, ‖z‖, Complex.arg z), ?_, ?_⟩
    · exact ⟨hx.1, hx.2, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    · apply cylinderComplexEquiv.injective
      rw [cylinderComplexEquiv_point]
      apply Prod.ext
      · rfl
      · change Complex.polarCoord.symm (‖z‖, Complex.arg z) = z
        simpa only [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
          using Complex.norm_mul_cos_add_sin_mul_I z
  · rintro ⟨⟨t, r, θ⟩, ⟨ht, hr, hθ⟩, rfl⟩
    change cylinderComplexEquiv (cylinderPoint t r θ) ∈
      Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}
    rw [cylinderComplexEquiv_point]
    exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm,
      abs_of_nonneg (ha.trans hr.1)] using hr⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def outerAnnulus : Set CylinderSpace :=
  {x | 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cylinderComplexCoordinate : Continuous (fun x => (cylinderComplexEquiv x).2) := by
  simp only [cylinderComplexEquiv_apply]
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_outerAnnulus : IsOpen outerAnnulus :=
  isOpen_Ioo.preimage continuous_cylinderComplexCoordinate.norm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outerShell_ball_subset {t₀ t₁ : ℝ} {x : CylinderSpace}
    (hx : x ∈ cylinderShell t₀ t₁ 1 2) : closedBall x (7 * (1 / 64)) ⊆ outerAnnulus := by
  intro y hy
  have hxy := cylinderComplexCoordinate_dist_le y x
  have hnorm := abs_norm_sub_norm_le ((cylinderComplexEquiv y).2) ((cylinderComplexEquiv x).2)
  have hd : dist y x ≤ 7 * (1 / 64) := hy
  rw [← dist_eq_norm] at hnorm
  have hlo : (1 : ℝ) ≤ ‖(cylinderComplexEquiv x).2‖ := hx.2.1
  have hhi : ‖(cylinderComplexEquiv x).2‖ ≤ (2 : ℝ) := hx.2.2
  change 1 / 2 < ‖(cylinderComplexEquiv y).2‖ ∧ ‖(cylinderComplexEquiv y).2‖ < 4
  constructor <;> linarith [(abs_le.mp hnorm).1, (abs_le.mp hnorm).2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_outerShell_mixing_constant (t₀ t₁ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : CylinderSpace → ℝ, ContDiffOn ℝ ∞ f outerAnnulus →
      (∀ y ∈ outerAnnulus, 0 ≤ f y) → (∀ y ∈ outerAnnulus, Δ f y ≤ 0) →
      ∀ x ∈ cylinderShell t₀ t₁ 1 2,
        (∫ y in cylinderShell t₀ t₁ 1 2, f y) ≤ M * f x := by
  let K : Set (ℝ × ℝ × ℝ) := Icc t₀ t₁ ×ˢ (Icc 1 2 ×ˢ Icc (-Real.pi) Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hconv : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have he := cylinderShell_eq_image (t₀ := t₀) (t₁ := t₁) (a := 1) (b := 2) (by norm_num)
  obtain ⟨M, hM, hm⟩ := exists_uniform_local_compact_volume_mixing hK hconv
    contDiff_cylinderPoint.continuous.continuousOn (show (0 : ℝ) < 1 / 64 by norm_num)
    isOpen_outerAnnulus (fun x hx => outerShell_ball_subset (by rw [he]; exact hx))
  refine ⟨M, hM, ?_⟩
  intro f hf hn hΔ x hx
  rw [he] at hx ⊢
  exact hm f hf hn hΔ x hx

end OAI.Analysis.PDE.Concentration
end WrapFile0743

noncomputable section WrapFile0732
namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderAxisComplement : Set CylinderSpace :=
  {x | (cylinderComplexEquiv x).2 ≠ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinderComplexCoordinate : ContDiff ℝ ∞ (fun x => (cylinderComplexEquiv x).2) := by
  simp only [cylinderComplexEquiv_apply]
  have h₁ : ContDiff ℝ ∞ (fun x : CylinderSpace => x 1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun x : CylinderSpace => x 2) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_cylinderAxisComplement : IsOpen cylinderAxisComplement :=
  isOpen_ne_fun contDiff_cylinderComplexCoordinate.continuous continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderSeparable (w S : ℝ → ℝ) (x : CylinderSpace) : ℝ :=
  w (x 0) * S ‖(cylinderComplexEquiv x).2‖

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_cylinderSeparable {w S : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hS : ContDiffOn ℝ ∞ S (Ioi 0)) :
    ContDiffOn ℝ ∞ (cylinderSeparable w S) cylinderAxisComplement := by
  intro x hx
  have hz : (cylinderComplexEquiv x).2 ≠ 0 := hx
  have hn : ContDiffAt ℝ ∞ (fun y => ‖(cylinderComplexEquiv y).2‖) x :=
    ContDiffAt.norm (𝕜 := ℝ) contDiff_cylinderComplexCoordinate.contDiffAt hz
  have hSc : ContDiffAt ℝ ∞ S ‖(cylinderComplexEquiv x).2‖ :=
    (hS _ (norm_pos_iff.mpr hz)).contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hz))
  have ht : ContDiff ℝ ∞ (fun y : CylinderSpace => y 0) := by fun_prop
  exact ((hw.contDiffAt.comp x ht.contDiffAt).mul (hSc.comp x hn)).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderSeparable_apply (w S : ℝ → ℝ) (t r θ : ℝ) (hr : 0 ≤ r) :
    cylinderSeparable w S (cylinderPoint t r θ) = w t * S r := by
  have ht : (cylinderPoint t r θ) 0 = t := by
    simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]
  simp only [cylinderSeparable, ht, cylinderComplexEquiv_point, Complex.norm_polarCoord_symm,
    abs_of_nonneg hr]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_cylinderSeparable {w S : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hS : ContDiffOn ℝ ∞ S (Ioi 0)) (t r θ : ℝ) (hr : 0 < r) :
    Δ (cylinderSeparable w S) (cylinderPoint t r θ) =
      w t * (deriv (deriv S) r + deriv S r / r) + deriv (deriv w) t * S r := by
  have hp : cylinderPoint t r θ ∈ cylinderAxisComplement := by
    change (cylinderComplexEquiv (cylinderPoint t r θ)).2 ≠ 0
    apply norm_pos_iff.mp
    simpa only [cylinderComplexEquiv_point, Complex.norm_polarCoord_symm, abs_of_pos hr] using hr
  have h := cylinder_laplacian_identity_on isOpen_cylinderAxisComplement
    ((contDiffOn_cylinderSeparable hw hS).of_le (by simp)) t r θ hr.ne' hp
  have her : (fun s => cylinderSeparable w S (cylinderPoint t s θ)) =ᶠ[nhds r]
      (fun s => w t * S s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact cylinderSeparable_apply w S t s θ hs.le
  have hea : (fun s => cylinderSeparable w S (cylinderPoint t r s)) = (fun _ => w t * S r) :=
    funext (fun s => cylinderSeparable_apply w S t r s hr.le)
  have het : (fun s => cylinderSeparable w S (cylinderPoint s r θ)) = (fun s => w s * S r) :=
    funext (fun s => cylinderSeparable_apply w S s r θ hr.le)
  rw [her.deriv.deriv_eq, her.deriv_eq, hea, het] at h
  simp only [deriv_const_mul_field', deriv_const_mul_field, deriv_mul_const_field',
    deriv_mul_const_field, deriv_const] at h
  rw [← h]
  ring

end OAI.Analysis.PDE.Concentration
end WrapFile0732

noncomputable section WrapFile0744
namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderShell_mem_interior {t₀ t₁ a b : ℝ} {x : CylinderSpace}
    (ht : (cylinderComplexEquiv x).1 ∈ Ioo t₀ t₁)
    (hr : ‖(cylinderComplexEquiv x).2‖ ∈ Ioo a b) :
    x ∈ interior (cylinderShell t₀ t₁ a b) := by
  let S : Set CylinderSpace := {y | (cylinderComplexEquiv y).1 ∈ Ioo t₀ t₁ ∧
    ‖(cylinderComplexEquiv y).2‖ ∈ Ioo a b}
  have htime : Continuous (fun y : CylinderSpace => (cylinderComplexEquiv y).1) := by
    simp only [cylinderComplexEquiv_apply]
    fun_prop
  have hS : IsOpen S := (isOpen_Ioo.preimage htime).inter
    (isOpen_Ioo.preimage continuous_cylinderComplexCoordinate.norm)
  have hsub : S ⊆ cylinderShell t₀ t₁ a b := fun y hy =>
    ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hS.mem_nhds ⟨ht, hr⟩) hsub)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderShell_boundary {t₀ t₁ a b : ℝ} {x : CylinderSpace}
    (hx : x ∈ cylinderShell t₀ t₁ a b) (hi : x ∉ interior (cylinderShell t₀ t₁ a b)) :
    (cylinderComplexEquiv x).1 = t₀ ∨ (cylinderComplexEquiv x).1 = t₁ ∨
      ‖(cylinderComplexEquiv x).2‖ = a ∨ ‖(cylinderComplexEquiv x).2‖ = b := by
  by_cases h0 : (cylinderComplexEquiv x).1 = t₀
  · exact Or.inl h0
  by_cases h1 : (cylinderComplexEquiv x).1 = t₁
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ‖(cylinderComplexEquiv x).2‖ = a
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : ‖(cylinderComplexEquiv x).2‖ = b
  · exact Or.inr (Or.inr (Or.inr h3))
  exact False.elim (hi (cylinderShell_mem_interior
    ⟨lt_of_le_of_ne hx.1.1 (fun h => h0 h.symm), lt_of_le_of_ne hx.1.2 h1⟩
    ⟨lt_of_le_of_ne hx.2.1 (fun h => h2 h.symm), lt_of_le_of_ne hx.2.2 h3⟩))

end OAI.Analysis.PDE.Concentration
end WrapFile0744

noncomputable section WrapFile0745
namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_maximum {f : CylinderSpace → ℝ} {K : Set CylinderSpace} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hΔ : ∀ x ∈ interior K, 0 ≤ Δ f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  apply OAI.Analysis.PDE.Dirichlet.maximum_principle (a := fun _ (_ : Fin 3) => (1 : ℝ))
    (v := fun _ => EuclideanSpace.basisFun (Fin 3) ℝ) hK hf
  · intro x hx i
    norm_num
  · intro x hx
    simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  · intro x hx
    have h := hΔ x hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)] at h
    simpa only [OAI.Analysis.PDE.Dirichlet.ellipticValue, one_mul, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  · exact hbd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_maximum_on {f : CylinderSpace → ℝ} {K U : Set CylinderSpace} {M : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hΔ : ∀ x ∈ interior K, 0 ≤ Δ f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed hU hKU hf
  have hbound := laplacian_maximum hK (hF.of_le (by simp)) (fun x hx => by
    rw [(laplacian_congr_nhds (he x (interior_subset hx))).self_of_nhds]
    exact hΔ x hx) (fun x hx hxi => by rw [(he x hx).self_of_nhds]; exact hbd x hx hxi)
  intro x hx
  have h := hbound x hx
  rwa [(he x hx).self_of_nhds] at h

end OAI.Analysis.PDE.Concentration
end WrapFile0745

noncomputable section WrapFile0734
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderTimeWeight (t : ℝ) : ℝ := Real.cos (t / 10)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderTimeWeightDeriv (t : ℝ) : ℝ := -Real.sin (t / 10) / 10
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderTimeEnd : ℝ := 5 * Real.pi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinderTimeWeight : ContDiff ℝ ∞ cylinderTimeWeight :=
  Real.contDiff_cos.comp (contDiff_id.div_const 10)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinderTimeWeightDeriv : ContDiff ℝ ∞ cylinderTimeWeightDeriv :=
  ((Real.contDiff_sin.comp (contDiff_id.div_const 10)).neg).div_const 10

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderTimeWeight (t : ℝ) :
    HasDerivAt cylinderTimeWeight (cylinderTimeWeightDeriv t) t := by
  convert ((Real.hasDerivAt_cos (t / 10)).comp t ((hasDerivAt_id t).div_const 10)) using 1
  · rfl
  · dsimp [cylinderTimeWeightDeriv]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderTimeWeightDeriv (t : ℝ) :
    HasDerivAt cylinderTimeWeightDeriv (-cylinderTimeWeight t / 100) t := by
  convert (((Real.hasDerivAt_sin (t / 10)).comp t ((hasDerivAt_id t).div_const 10)).neg).div_const 10 using 1
  · rfl
  · dsimp [cylinderTimeWeight]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeWeight_end :
    cylinderTimeWeight cylinderTimeEnd = 0 ∧ cylinderTimeWeight (-cylinderTimeEnd) = 0 := by
  have h : cylinderTimeEnd / 10 = Real.pi / 2 := by dsimp [cylinderTimeEnd]; ring
  simp [cylinderTimeWeight, neg_div, h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeWeightDeriv_end :
    cylinderTimeWeightDeriv cylinderTimeEnd = -(1 / 10 : ℝ) ∧
      cylinderTimeWeightDeriv (-cylinderTimeEnd) = (1 / 10 : ℝ) := by
  have h : cylinderTimeEnd / 10 = Real.pi / 2 := by dsimp [cylinderTimeEnd]; ring
  simp [cylinderTimeWeightDeriv, neg_div, h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeWeight_nonneg {t : ℝ}
    (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) : 0 ≤ cylinderTimeWeight t := by
  apply Real.cos_nonneg_of_mem_Icc
  dsimp [cylinderTimeEnd] at ht
  constructor <;> linarith [ht.1, ht.2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeWeight_second_deriv_integral {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    (∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
      cylinderTimeWeight t * deriv (deriv g) t) =
      (g cylinderTimeEnd + g (-cylinderTimeEnd)) / 10 -
        (∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t) / 100 := by
  have hgd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1) |>.mp hg).2.2
  have hgdd : Continuous (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv (n := 0) |>.mp hgd).2.2.continuous
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -cylinderTimeEnd) (b := cylinderTimeEnd)
    contDiff_cylinderTimeWeight.continuous.continuousOn hgd.continuous.continuousOn
    (fun t _ => hasDerivAt_cylinderTimeWeight t)
    (fun t _ => (hgd.differentiable (by norm_num) t).hasDerivAt)
    (contDiff_cylinderTimeWeightDeriv.continuous.intervalIntegrable _ _)
    (hgdd.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -cylinderTimeEnd) (b := cylinderTimeEnd)
    contDiff_cylinderTimeWeightDeriv.continuous.continuousOn hg.continuous.continuousOn
    (fun t _ => hasDerivAt_cylinderTimeWeightDeriv t)
    (fun t _ => (hg.differentiable (by norm_num) t).hasDerivAt)
    (((contDiff_cylinderTimeWeight.continuous.neg).div_const 100).intervalIntegrable _ _)
    (hgd.continuous.intervalIntegrable _ _)
  rw [h1, h2, cylinderTimeWeight_end.1, cylinderTimeWeight_end.2,
    cylinderTimeWeightDeriv_end.1, cylinderTimeWeightDeriv_end.2]
  have he : (fun t => -cylinderTimeWeight t / 100 * g t) =
      (fun t => (-1 / 100 : ℝ) * (cylinderTimeWeight t * g t)) := by funext t; ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeWeight_second_deriv_lower {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hleft : 0 ≤ g (-cylinderTimeEnd)) (hright : 0 ≤ g cylinderTimeEnd) :
    -(∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t) / 100 ≤
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (deriv g) t := by
  rw [cylinderTimeWeight_second_deriv_integral hg]
  linarith

end OAI.Analysis.PDE.Concentration
end WrapFile0734

noncomputable section WrapFile0747
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderAverage (f : CylinderSpace → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
    cylinderTimeWeight t * cylinderAngularAverage f t r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeEnd_pos : 0 < cylinderTimeEnd := by
  dsimp [cylinderTimeEnd]
  positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinderAverage {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cylinderAverage f) := by
  have hswap_arg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have hA0 := (contDiff_cylinderTimeWeight.comp contDiff_snd).mul
    ((contDiff_cylinderAngularAverage hf).comp hswap_arg)
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      cylinderTimeWeight p.2 * cylinderAngularAverage f p.2 p.1) := hA0
  exact contDiff_intervalAverage hA (by linarith [cylinderTimeEnd_pos])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAngularAverage_nonneg {f : CylinderSpace → ℝ} {t r : ℝ}
    (hf : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ)) :
    0 ≤ cylinderAngularAverage f t r :=
  intervalIntegral.integral_nonneg (by positivity) hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAverage_nonneg {f : CylinderSpace → ℝ} {r : ℝ}
    (hf : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ)) :
    0 ≤ cylinderAverage f r := by
  apply intervalIntegral.integral_nonneg (by linarith [cylinderTimeEnd_pos])
  intro t ht
  exact mul_nonneg (cylinderTimeWeight_nonneg ht) (cylinderAngularAverage_nonneg (hf t ht))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAverage_first_deriv {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (cylinderAverage f) r =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r := by
  have hswap_arg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have hA0 := (contDiff_cylinderAngularAverage hf).comp hswap_arg
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) := hA0
  exact deriv_weighted_intervalAverage hA contDiff_cylinderTimeWeight
    (by linarith [cylinderTimeEnd_pos]) r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAverage_second_deriv {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (deriv (cylinderAverage f)) r =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r := by
  have hswap_arg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have hA0 := (contDiff_cylinderAngularAverage hf).comp hswap_arg
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) := hA0
  exact second_deriv_weighted_intervalAverage hA contDiff_cylinderTimeWeight
    (by linarith [cylinderTimeEnd_pos]) r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAverage_radialHelmholtz_nonpos {f : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : r ≠ 0)
    (hΔ : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0)
    (hleft : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint (-cylinderTimeEnd) r θ))
    (hright : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint cylinderTimeEnd r θ)) :
    radialHelmholtz (cylinderAverage f) r ≤ 0 := by
  have hA := contDiff_cylinderAngularAverage hf
  have hswap_arg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have hswap0 := hA.comp hswap_arg
  have hswap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) := hswap0
  have hA1 : Continuous (fun t => deriv (fun s => cylinderAngularAverage f t s) r) :=
    continuous_firstPartial_slice hswap r
  have hA2 : Continuous (fun t => deriv (deriv (fun s => cylinderAngularAverage f t s)) r) :=
    continuous_secondPartial_slice hswap r
  have hAt_arg : ContDiff ℝ ∞ (fun t : ℝ => (t, r)) := contDiff_id.prodMk (contDiff_const (c := r))
  have hAt0 := hA.comp hAt_arg
  have hAt : ContDiff ℝ ∞ (fun t => cylinderAngularAverage f t r) := hAt0
  have hAt2 : Continuous (deriv (deriv (fun t => cylinderAngularAverage f t r))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hAt).2).2.continuous
  have hpoint : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        deriv (fun s => cylinderAngularAverage f t s) r / r ≤
          -deriv (deriv (fun s => cylinderAngularAverage f s r)) t := by
    intro t ht
    have hn := intervalIntegral.integral_nonneg (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun θ hθ => neg_nonneg.mpr (hΔ t ht θ hθ))
    rw [intervalIntegral.integral_neg] at hn
    have he := cylinderAngularAverage_laplacian hf t r hr
    linarith
  have hweight := contDiff_cylinderTimeWeight.continuous
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [cylinderTimeEnd_pos] : -cylinderTimeEnd ≤ cylinderTimeEnd)
    ((hweight.mul (hA2.add (hA1.div_const r))).intervalIntegrable _ _)
    ((hweight.mul hAt2.neg).intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht) (cylinderTimeWeight_nonneg ht))
  have heleft : (fun t => cylinderTimeWeight t *
      (deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        deriv (fun s => cylinderAngularAverage f t s) r / r)) =
      (fun t => cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        (cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r) / r) := by
    funext t; ring
  have heright : (fun t => cylinderTimeWeight t *
      -deriv (deriv (fun s => cylinderAngularAverage f s r)) t) =
      (fun t => -(cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f s r)) t)) := by
    funext t; ring
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply] at hmono
  rw [heleft, heright, intervalIntegral.integral_add
    (f := fun t => cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r)
    (g := fun t => (cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r) / r)
    ((hweight.mul hA2).intervalIntegrable _ _)
    (((hweight.mul hA1).div_const r).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_neg,
    ← cylinderAverage_second_deriv hf, ← cylinderAverage_first_deriv hf] at hmono
  have htime := cylinderTimeWeight_second_deriv_lower (hAt.of_le (by simp))
    (cylinderAngularAverage_nonneg hleft) (cylinderAngularAverage_nonneg hright)
  change -(cylinderAverage f r) / 100 ≤ _ at htime
  dsimp [radialHelmholtz]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAverage_logarithmic_lower {f : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hnonneg : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ))
    (hΔ : ∀ r ∈ Ioo a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0) :
    cylinderAverage f a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤
      cylinderAverage f 1 := by
  have ha3 : a ≤ 3 := by linarith
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  apply radialHelmholtz_unit_lower ha ha1 (contDiff_cylinderAverage hf).continuous.continuousOn
    ((contDiff_cylinderAverage hf).of_le (by simp)).contDiffOn
  · intro r hr
    exact cylinderAverage_radialHelmholtz_nonpos hf (ha.trans hr.1).ne' (hΔ r hr)
      (hnonneg r (Ioo_subset_Icc_self hr) _ ⟨le_rfl, htime⟩)
      (hnonneg r (Ioo_subset_Icc_self hr) _ ⟨htime, le_rfl⟩)
  · exact cylinderAverage_nonneg (hnonneg a ⟨le_rfl, ha3⟩)
  · exact cylinderAverage_nonneg (hnonneg 3 ⟨ha3, le_rfl⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAverage_congr {f g : CylinderSpace → ℝ} {r : ℝ}
    (he : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), f (cylinderPoint t r θ) = g (cylinderPoint t r θ)) :
    cylinderAverage f r = cylinderAverage g r := by
  unfold cylinderAverage cylinderAngularAverage
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith [cylinderTimeEnd_pos] : -cylinderTimeEnd ≤ cylinderTimeEnd)] at ht
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
  exact he t ht θ hθ

end OAI.Analysis.PDE.Concentration
end WrapFile0747

noncomputable section WrapFile0749
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_cylinderAverage_le_volume {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, 0 ≤ f x) :
    (∫ r in (1 : ℝ)..2, cylinderAverage f r) ≤
      ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x := by
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  have hA := contDiff_cylinderAngularAverage hf
  have hW0 := (contDiff_cylinderTimeWeight.comp contDiff_fst).mul hA
  have hW : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderTimeWeight p.1 * cylinderAngularAverage f p.1 p.2) := hW0
  have hR0 := contDiff_snd.mul hA
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * cylinderAngularAverage f p.1 p.2) := hR0
  have hWi := (contDiff_intervalAverage hW (show (1 : ℝ) ≤ 2 by norm_num)).continuous
  have hRi := (contDiff_intervalAverage hR (show (1 : ℝ) ≤ 2 by norm_num)).continuous
  have hswap : (∫ r in (1 : ℝ)..2, cylinderAverage f r) =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        ∫ r in (1 : ℝ)..2, cylinderTimeWeight t * cylinderAngularAverage f t r := by
    apply intervalIntegral_intervalIntegral_swap
    have hswap_arg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
    exact ((hW.comp hswap_arg).continuous.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [hswap, cylinderShell_integral hf.continuous htime (by norm_num) (by norm_num)]
  apply intervalIntegral.integral_mono_on htime
    (hWi.intervalIntegrable _ _) (hRi.intervalIntegrable _ _)
  intro t ht
  dsimp only
  have hAslice_arg : Continuous (fun r : ℝ => (t, r)) := (continuous_const (y := t)).prodMk continuous_id
  have hAslice0 := hA.continuous.comp hAslice_arg
  have hAslice : Continuous (fun r => cylinderAngularAverage f t r) := hAslice0
  have hWslice : Continuous (fun r => cylinderTimeWeight t * cylinderAngularAverage f t r) :=
    continuous_const.mul hAslice
  have hRslice : Continuous (fun r => r * cylinderAngularAverage f t r) := continuous_id.mul hAslice
  apply intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    (hWslice.intervalIntegrable _ _) (hRslice.intervalIntegrable _ _)
  intro r hr
  have hnonneg : 0 ≤ cylinderAngularAverage f t r := by
    apply cylinderAngularAverage_nonneg
    intro θ _
    apply hn
    change cylinderComplexEquiv (cylinderPoint t r θ) ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd ×ˢ
      {z : ℂ | ‖z‖ ∈ Icc 1 2}
    rw [cylinderComplexEquiv_point]
    exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm,
      abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)] using hr⟩
  apply mul_le_mul_of_nonneg_right _ hnonneg
  exact (Real.cos_le_one (t / 10)).trans hr.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_cylinder_trace_volume_constant : ∃ C : ℝ, 0 < C ∧
    ∀ f : CylinderSpace → ℝ, ContDiff ℝ ∞ f →
      (∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3, 0 ≤ f x) →
      (∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3, Δ f x ≤ 0) →
      cylinderAverage f 1 ≤ C * ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x := by
  obtain ⟨c, hc, htrace⟩ := exists_radial_trace_integral_constant
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro f hf hn hΔ
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  have hH := contDiff_cylinderAverage hf
  have hnonneg (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 3) : 0 ≤ cylinderAverage f r := by
    apply cylinderAverage_nonneg
    intro t ht θ _
    exact hn _ (cylinderPoint_mem_shell ht hr (by linarith [hr.1]))
  have hradial (r : ℝ) (hr : r ∈ Ioo (1 : ℝ) 3) : radialHelmholtz (cylinderAverage f) r ≤ 0 := by
    apply cylinderAverage_radialHelmholtz_nonpos hf (by linarith [hr.1] : r ≠ 0)
    · intro t ht θ _
      exact hΔ _ (cylinderPoint_mem_shell ht (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
    · intro θ _
      exact hn _ (cylinderPoint_mem_shell ⟨le_rfl, htime⟩ (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
    · intro θ _
      exact hn _ (cylinderPoint_mem_shell ⟨htime, le_rfl⟩ (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
  have ht := htrace (cylinderAverage f) hH.continuous.continuousOn (hH.of_le (by simp)).contDiffOn
    hradial (hnonneg 1 ⟨le_rfl, by norm_num⟩) (hnonneg 3 ⟨by norm_num, le_rfl⟩)
  have hv := integral_cylinderAverage_le_volume hf (fun x hx => hn x
    ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩)
  have hh := mul_le_mul_of_nonneg_left (ht.trans hv) (inv_nonneg.mpr hc.le)
  simpa only [inv_mul_cancel_left₀ hc.ne'] using hh

end OAI.Analysis.PDE.Concentration
end WrapFile0749

noncomputable section WrapFile0746
namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeWeight_second_deriv (t : ℝ) :
    deriv (deriv cylinderTimeWeight) t = -cylinderTimeWeight t / 100 := by
  have he : deriv cylinderTimeWeight = cylinderTimeWeightDeriv :=
    funext (fun s => (hasDerivAt_cylinderTimeWeight s).deriv)
  rw [he, (hasDerivAt_cylinderTimeWeightDeriv t).deriv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderEscapeFunction (ρ : ℝ) : CylinderSpace → ℝ :=
  cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_cylinderEscapeFunction (ρ : ℝ) :
    ContDiffOn ℝ ∞ (cylinderEscapeFunction ρ) cylinderAxisComplement :=
  contDiffOn_cylinderSeparable contDiff_cylinderTimeWeight (contDiffOn_cylinderEscapeBarrier ρ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_cylinderEscapeFunction_nonneg {ρ : ℝ} (hρ : 0 < ρ)
    {x : CylinderSpace} (hx : x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1) :
    0 ≤ Δ (cylinderEscapeFunction ρ) x := by
  rw [cylinderShell_eq_image hρ.le] at hx
  obtain ⟨⟨t, r, θ⟩, hp, rfl⟩ := hx
  have ht := hp.1
  have hr := hp.2.1
  change 0 ≤ Δ (cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ))
    (cylinderPoint t r θ)
  rw [laplacian_cylinderSeparable contDiff_cylinderTimeWeight
    (contDiffOn_cylinderEscapeBarrier ρ) t r θ (hρ.trans_le hr.1),
    cylinderTimeWeight_second_deriv]
  have h := mul_nonneg (cylinderTimeWeight_nonneg ht)
    (sub_nonneg.mpr (cylinderEscapeBarrier_subsolution hρ hr.1 hr.2))
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_escape_lower {ρ m : ℝ} {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hρ : 0 < ρ) (hρ2 : 2 * ρ ≤ 1) (hm : 0 ≤ m)
    (hU : IsOpen U)
    (hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1, 0 ≤ f x)
    (hΔ : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1, Δ f x ≤ 0)
    (houter : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1,
      ‖(cylinderComplexEquiv x).2‖ = 1 → m ≤ f x) (θ : ℝ) :
    m * (Real.log 2 / (2 * (-Real.log ρ))) ≤ f (cylinderPoint 0 (2 * ρ) θ) := by
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1
  let b := cylinderEscapeFunction ρ
  let c := m / cylinderEscapeBarrier ρ 1
  let v : CylinderSpace → ℝ := c • b - f
  have hρ1 : ρ < 1 := by linarith
  have hS := cylinderEscapeBarrier_outer_pos hρ hρ1
  have hc : 0 ≤ c := div_nonneg hm hS.le
  have hKA : K ⊆ cylinderAxisComplement := by
    intro x hx
    apply norm_pos_iff.mp
    exact hρ.trans_le hx.2.1
  have hKV : K ⊆ U ∩ cylinderAxisComplement := fun x hx => ⟨hKU hx, hKA hx⟩
  have hb : ContDiffOn ℝ ∞ b cylinderAxisComplement := contDiffOn_cylinderEscapeFunction ρ
  have hv : ContDiffOn ℝ ∞ v (U ∩ cylinderAxisComplement) :=
    ((contDiffOn_const.smul (hb.mono inter_subset_right)).sub (hf.mono inter_subset_left))
  have hbound : ∀ x ∈ K, v x ≤ 0 := by
    apply laplacian_maximum_on (isCompact_cylinderShell _ _ _ _)
      (hU.inter isOpen_cylinderAxisComplement) hKV hv
    · intro x hx
      have hxK : x ∈ K := interior_subset hx
      have hbx : ContDiffAt ℝ 2 b x :=
        ((hb x (hKA hxK)).contDiffAt
          (isOpen_cylinderAxisComplement.mem_nhds (hKA hxK))).of_le (by simp)
      have hfx : ContDiffAt ℝ 2 f x :=
        ((hf x (hKU hxK)).contDiffAt (hU.mem_nhds (hKU hxK))).of_le (by simp)
      have hcb : ContDiffAt ℝ 2 (c • b) x := contDiffAt_const.smul hbx
      change 0 ≤ Δ (c • b - f) x
      rw [hcb.laplacian_sub hfx, laplacian_smul c hbx]
      exact sub_nonneg.mpr (le_trans (hΔ x hxK)
        (mul_nonneg hc (laplacian_cylinderEscapeFunction_nonneg hρ hxK)))
    · intro x hx hi
      have hnonneg := hn x hx
      have hxTime : (cylinderComplexEquiv x).1 = x 0 := by
        simp only [cylinderComplexEquiv_apply]
      change c * cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ) x - f x ≤ 0
      rcases cylinderShell_boundary hx hi with ht | ht | hr | hr
      · rw [hxTime] at ht
        simp only [cylinderSeparable, ht, cylinderTimeWeight_end.2, zero_mul, mul_zero]
        linarith
      · rw [hxTime] at ht
        simp only [cylinderSeparable, ht, cylinderTimeWeight_end.1, zero_mul, mul_zero]
        linarith
      · simp only [cylinderSeparable, hr, cylinderEscapeBarrier_inner, mul_zero]
        linarith
      · have hmf := houter x hx hr
        have hw : cylinderTimeWeight (x 0) ≤ 1 := Real.cos_le_one _
        have he : c * (cylinderTimeWeight (x 0) * cylinderEscapeBarrier ρ 1) =
            m * cylinderTimeWeight (x 0) := by
          dsimp [c]
          field_simp
        simp only [cylinderSeparable, hr, he]
        nlinarith [mul_le_mul_of_nonneg_left hw hm]
  have ht : (0 : ℝ) ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd := by
    dsimp [cylinderTimeEnd]
    constructor <;> nlinarith [Real.pi_pos]
  have hp : cylinderPoint 0 (2 * ρ) θ ∈ K :=
    cylinderPoint_mem_shell ht ⟨by linarith, hρ2⟩ (by positivity)
  have hpoint := hbound _ hp
  change c * cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)
    (cylinderPoint 0 (2 * ρ) θ) - f (cylinderPoint 0 (2 * ρ) θ) ≤ 0 at hpoint
  rw [cylinderSeparable_apply _ _ _ _ _ (by positivity)] at hpoint
  have hw0 : cylinderTimeWeight 0 = 1 := by simp [cylinderTimeWeight]
  rw [hw0, one_mul] at hpoint
  have hlo := mul_le_mul_of_nonneg_left (cylinderEscapeBarrier_ratio_lower hρ hρ1) hm
  dsimp [c] at hpoint
  nlinarith [show m * (cylinderEscapeBarrier ρ (2 * ρ) / cylinderEscapeBarrier ρ 1) =
    (m / cylinderEscapeBarrier ρ 1) * cylinderEscapeBarrier ρ (2 * ρ) by ring]

end OAI.Analysis.PDE.Concentration
end WrapFile0746

noncomputable section WrapFile0750
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_outer_trace_constant : ∃ D : ℝ, 0 < D ∧
    ∀ f : CylinderSpace → ℝ, ContDiffOn ℝ ∞ f outerAnnulus →
      (∀ x ∈ outerAnnulus, 0 ≤ f x) → (∀ x ∈ outerAnnulus, Δ f x ≤ 0) →
      ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2,
        cylinderAverage f 1 ≤ D * f x := by
  obtain ⟨C, hC, htrace⟩ := exists_cylinder_trace_volume_constant
  obtain ⟨M, hM, hmix⟩ := exists_outerShell_mixing_constant (-cylinderTimeEnd) cylinderTimeEnd
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro f hf hn hΔ
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3
  have hK : IsCompact K := isCompact_cylinderShell _ _ _ _
  have hKU : K ⊆ outerAnnulus := by
    intro x hx
    have hlo := hx.2.1
    have hhi := hx.2.2
    change 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4
    constructor <;> linarith
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed isOpen_outerAnnulus hKU hf
  have hpoint {t r θ : ℝ} (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) (hr : r ∈ Icc (1 : ℝ) 3) :
      F (cylinderPoint t r θ) = f (cylinderPoint t r θ) :=
    (he _ (cylinderPoint_mem_shell ht hr (by linarith [hr.1]))).self_of_nhds
  have havg : cylinderAverage F 1 = cylinderAverage f 1 :=
    cylinderAverage_congr (fun t ht θ _ => hpoint ht ⟨le_rfl, by norm_num⟩)
  have hsmall : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2 ⊆ K := by
    intro x hx
    exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
  have hint : (∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, F x) =
      ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x :=
    setIntegral_congr_fun (isCompact_cylinderShell _ _ _ _).measurableSet
      (fun x hx => (he x (hsmall hx)).self_of_nhds)
  have hbound := htrace F hF
    (fun x hx => by rw [(he x hx).self_of_nhds]; exact hn x (hKU hx))
    (fun x hx => by
      rw [(laplacian_congr_nhds (he x hx)).self_of_nhds]
      exact hΔ x (hKU hx))
  rw [havg, hint] at hbound
  intro x hx
  exact hbound.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hmix f hf hn hΔ x hx) hC.le)

end OAI.Analysis.PDE.Concentration
end WrapFile0750

noncomputable section WrapFile0751
namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAverage_logarithmic_lower_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hdom : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), cylinderPoint t r θ ∈ U)
    (hnonneg : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ))
    (hΔ : ∀ r ∈ Ioo a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0) :
    cylinderAverage f a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤
      cylinderAverage f 1 := by
  let P : Set (ℝ × ℝ × ℝ) := Icc (-cylinderTimeEnd) cylinderTimeEnd ×ˢ
    (Icc a 3 ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  let K : Set CylinderSpace := (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) '' P
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    contDiff_cylinderPoint.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨p, hp, rfl⟩
    exact hdom p.2.1 hp.2.1 p.1 hp.1 p.2.2 hp.2.2
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed hU hKU hf
  have hpoint {r t θ : ℝ} (hr : r ∈ Icc a 3) (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd)
      (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : F =ᶠ[nhds (cylinderPoint t r θ)] f :=
    he _ ⟨(t, r, θ), ⟨ht, hr, hθ⟩, rfl⟩
  have hresult := cylinderAverage_logarithmic_lower hF ha ha1
    (fun r hr t ht θ hθ => by rw [(hpoint hr ht hθ).self_of_nhds]; exact hnonneg r hr t ht θ hθ)
    (fun r hr t ht θ hθ => by
      rw [(laplacian_congr_nhds (hpoint (Ioo_subset_Icc_self hr) ht hθ)).self_of_nhds]
      exact hΔ r hr t ht θ hθ)
  have heavg (r : ℝ) (hr : r ∈ Icc a 3) : cylinderAverage F r = cylinderAverage f r :=
    cylinderAverage_congr (fun _ ht _ hθ => (hpoint hr ht hθ).self_of_nhds)
  rw [heavg a ⟨le_rfl, by linarith⟩, heavg 1 ⟨ha1.le, by norm_num⟩] at hresult
  exact hresult

end OAI.Analysis.PDE.Concentration
end WrapFile0751

noncomputable section WrapFile0754
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Filter
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeWeight_half_le {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    (1 / 2 : ℝ) ≤ cylinderTimeWeight t := by
  have h := Real.one_sub_sq_div_two_le_cos (x := t / 10)
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  dsimp [cylinderTimeWeight]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem time_integral_le_weighted_integral {g : ℝ → ℝ} (hg : Continuous g)
    (hn : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd, 0 ≤ g t) :
    (∫ t in (1 : ℝ)..2, g t) ≤
      2 * ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t := by
  have hleft : -cylinderTimeEnd ≤ (1 : ℝ) := by
    dsimp [cylinderTimeEnd]; nlinarith [Real.pi_pos]
  have hright : (2 : ℝ) ≤ cylinderTimeEnd := by
    dsimp [cylinderTimeEnd]; nlinarith [Real.pi_gt_three]
  have hwg : Continuous (fun t => cylinderTimeWeight t * g t) :=
    contDiff_cylinderTimeWeight.continuous.mul hg
  have hsmall : (∫ t in (1 : ℝ)..2, g t) ≤
      ∫ t in (1 : ℝ)..2, 2 * (cylinderTimeWeight t * g t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _)
      ((continuous_const.mul hwg).intervalIntegrable _ _)
    intro t ht
    change g t ≤ 2 * (cylinderTimeWeight t * g t)
    have hgt := hn t ⟨hleft.trans ht.1, ht.2.trans hright⟩
    have hw := cylinderTimeWeight_half_le ht
    nlinarith [mul_le_mul_of_nonneg_right hw hgt]
  rw [intervalIntegral.integral_const_mul] at hsmall
  have hlarge : (∫ t in (1 : ℝ)..2, cylinderTimeWeight t * g t) ≤
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t := by
    apply intervalIntegral.integral_mono_interval hleft (by norm_num) hright _
      (hwg.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (cylinderTimeWeight_nonneg ⟨ht.1.le, ht.2⟩) (hn t ⟨ht.1.le, ht.2⟩)
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeTrace_le_average {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (ρ : ℝ)
    (hn : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t ρ θ)) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤ 2 * cylinderAverage f ρ := by
  have harg : Continuous (fun t : ℝ => (t, ρ)) := continuous_id.prodMk (continuous_const (y := ρ))
  have hg0 := (contDiff_cylinderAngularAverage hf).continuous.comp harg
  have hg : Continuous (fun t => cylinderAngularAverage f t ρ) := hg0
  exact time_integral_le_weighted_integral hg
    (fun t ht => cylinderAngularAverage_nonneg (hn t ht))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeTrace_le_average_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ ⊆ U)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ, 0 ≤ f x) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤ 2 * cylinderAverage f ρ := by
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ).isClosed hU hKU hf
  have hpoint {t θ : ℝ} (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) :
      F (cylinderPoint t ρ θ) = f (cylinderPoint t ρ θ) :=
    (he _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ)).self_of_nhds
  have hbound := cylinderTimeTrace_le_average hF ρ (fun t ht θ hθ => by
    rw [hpoint ht]
    exact hn _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ))
  have hmean : cylinderAverage F ρ = cylinderAverage f ρ :=
    cylinderAverage_congr (fun t ht θ hθ => hpoint ht)
  have htrace : (∫ t in (1 : ℝ)..2, cylinderAngularAverage F t ρ) =
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (1 : ℝ) 2 := by simpa using ht
    have htL : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd := by
      dsimp [cylinderTimeEnd]
      constructor <;> nlinarith [Real.pi_gt_three, ht'.1, ht'.2]
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact hpoint htL
  rwa [hmean, htrace] at hbound

end OAI.Analysis.PDE.Concentration
end WrapFile0754

noncomputable section WrapFile0752
namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderAnnulus (a : ℝ) : Set CylinderSpace :=
  {x | a < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_cylinderAnnulus (a : ℝ) : IsOpen (cylinderAnnulus a) :=
  (isOpen_Ioi.preimage continuous_cylinderComplexCoordinate.norm).inter
    (isOpen_Iio.preimage continuous_cylinderComplexCoordinate.norm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderPoint_mem_annulus {a t r θ : ℝ} (hr : 0 ≤ r) (har : a < r) (hr4 : r < 4) :
    cylinderPoint t r θ ∈ cylinderAnnulus a := by
  change a < ‖(cylinderComplexEquiv (cylinderPoint t r θ)).2‖ ∧
    ‖(cylinderComplexEquiv (cylinderPoint t r θ)).2‖ < 4
  simpa only [cylinderComplexEquiv_point, Complex.norm_polarCoord_symm, abs_of_nonneg hr]
    using And.intro har hr4

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_cylinder_logarithmic_lower_constant : ∃ D : ℝ, 0 < D ∧
    ∀ (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus (ρ / 2)) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), Δ f x ≤ 0) → ∀ θ : ℝ,
      cylinderAverage f ρ * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
        (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * f (cylinderPoint 0 (2 * ρ) θ) := by
  obtain ⟨D, hD, hmix⟩ := exists_outer_trace_constant
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρ2 f hf hn hΔ θ
  have hρ1 : ρ < 1 := by linarith
  have hOU : outerAnnulus ⊆ cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by dsimp [outerAnnulus] at hx; linarith [hx.1], hx.2⟩
  have hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1 ⊆
      cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hmean : 0 ≤ cylinderAverage f 1 := by
    apply cylinderAverage_nonneg
    intro t ht θ hθ
    exact hn _ (cylinderPoint_mem_annulus (by norm_num) (by linarith) (by norm_num))
  have hescape := cylinder_escape_lower hρ hρ2 (div_nonneg hmean hD.le)
    (isOpen_cylinderAnnulus (ρ / 2)) hKU hf
    (fun x hx => hn x (hKU hx)) (fun x hx => hΔ x (hKU hx))
    (m := cylinderAverage f 1 / D) (fun x hx hr => by
      apply (div_le_iff₀ hD).mpr
      have hx' : x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2 :=
        ⟨hx.1, by change ‖(cylinderComplexEquiv x).2‖ ∈ Icc (1 : ℝ) 2; rw [hr]; norm_num⟩
      simpa only [mul_comm] using hmix f (hf.mono hOU)
        (fun y hy => hn y (hOU hy)) (fun y hy => hΔ y (hOU hy)) x hx') θ
  have hprop := cylinderAverage_logarithmic_lower_on (isOpen_cylinderAnnulus (ρ / 2))
    hf hρ hρ1
    (fun r hr t ht θ hθ => cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2]))
    (fun r hr t ht θ hθ => hn _ (cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2])))
    (fun r hr t ht θ hθ => hΔ _ (cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2])))
  have hB : 0 ≤ Real.log 2 / (2 * (-Real.log ρ)) := by
    apply div_nonneg (Real.log_nonneg (by norm_num))
    exact mul_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le))
  have h1 := mul_le_mul_of_nonneg_right hprop hB
  have h2 := mul_le_mul_of_nonneg_left hescape hD.le
  have he : D * (cylinderAverage f 1 / D * (Real.log 2 / (2 * (-Real.log ρ)))) =
      cylinderAverage f 1 * (Real.log 2 / (2 * (-Real.log ρ))) := by
    field_simp
  rw [he] at h2
  exact h1.trans h2

end OAI.Analysis.PDE.Concentration
end WrapFile0752

noncomputable section WrapFile0755
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_cylinder_concentration_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus (ρ / 2)) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), Δ f x ≤ 0) → ∀ θ : ℝ,
      (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
        C * (1 + |Real.log ρ|) ^ 3 * f (cylinderPoint 0 (2 * ρ) θ) := by
  obtain ⟨D, hD, hlower⟩ := exists_cylinder_logarithmic_lower_constant
  let C := 2 * (8 * D / (Real.log 3 * Real.log 2) * (Real.log 3 + 1) ^ 2)
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ρ hρ hρ2 f hf hn hΔ θ
  have hρ1 : ρ < 1 := by linarith
  have hv : 0 ≤ f (cylinderPoint 0 (2 * ρ) θ) := hn _
    (cylinderPoint_mem_annulus (by positivity) (by linarith) (by linarith))
  have hweighted := logarithmic_factors_cubic_upper hρ hρ1 hD.le hv
    (hlower ρ hρ hρ2 f hf hn hΔ θ)
  have hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ ⊆
      cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have htime := cylinderTimeTrace_le_average_on (isOpen_cylinderAnnulus (ρ / 2)) hf hρ.le
    hKU (fun x hx => hn x (hKU hx))
  dsimp [C]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_source_cylinder_concentration_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ), 0 < a → 4 * a ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus a) →
      (∀ x ∈ cylinderAnnulus a, 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus a, Δ f x ≤ 0) → ∀ θ : ℝ,
      (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        f (cylinderPoint t (2 * a) φ)) ≤
        C * (1 + |Real.log (2 * a)|) ^ 3 * f (cylinderPoint 0 (4 * a) θ) := by
  obtain ⟨C, hC, hbound⟩ := exists_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro a ha ha4 f hf hn hΔ θ
  have hrad : 2 * (2 * a) = 4 * a := by ring
  have hhalf : (2 * a) / 2 = a := by ring
  have hf' : ContDiffOn ℝ ∞ f (cylinderAnnulus ((2 * a) / 2)) := by simpa only [hhalf] using hf
  have hn' : ∀ x ∈ cylinderAnnulus ((2 * a) / 2), 0 ≤ f x := by simpa only [hhalf] using hn
  have hΔ' : ∀ x ∈ cylinderAnnulus ((2 * a) / 2), Δ f x ≤ 0 := by simpa only [hhalf] using hΔ
  simpa only [hrad, cylinderAngularAverage] using
    hbound (2 * a) (by positivity) (by linarith) f hf' hn' hΔ' θ

end OAI.Analysis.PDE.Concentration
end WrapFile0755

noncomputable section WrapFile0758
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Filter
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeTrace_mono {f g : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ρ : ℝ)
    (hfg : ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      f (cylinderPoint t ρ θ) ≤ g (cylinderPoint t ρ θ)) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage g t ρ := by
  have harg_t : Continuous (fun t : ℝ => (t, ρ)) := continuous_id.prodMk (continuous_const (y := ρ))
  have hF0 := (contDiff_cylinderAngularAverage hf).continuous.comp harg_t
  have hF : Continuous (fun t => cylinderAngularAverage f t ρ) := hF0
  have hG0 := (contDiff_cylinderAngularAverage hg).continuous.comp harg_t
  have hG : Continuous (fun t => cylinderAngularAverage g t ρ) := hG0
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  intro t ht
  have harg_θ : Continuous (fun θ : ℝ => (t, θ)) := (continuous_const (y := t)).prodMk continuous_id
  have hFt0 := (contDiff_cylinder_time_angle hf ρ).continuous.comp harg_θ
  have hFt : Continuous (fun θ => f (cylinderPoint t ρ θ)) := hFt0
  have hGt0 := (contDiff_cylinder_time_angle hg ρ).continuous.comp harg_θ
  have hGt : Continuous (fun θ => g (cylinderPoint t ρ θ)) := hGt0
  exact intervalIntegral.integral_mono_on (by positivity)
    (hFt.intervalIntegrable _ _) (hGt.intervalIntegrable _ _) (hfg t ht)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderTimeTrace_mono_on {f g : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hKU : cylinderShell 1 2 ρ ρ ⊆ U)
    (hfg : ∀ x ∈ cylinderShell 1 2 ρ ρ, f x ≤ g x) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage g t ρ := by
  obtain ⟨F, hF, heF⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hf
  obtain ⟨G, hG, heG⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hg
  have heq {p q : CylinderSpace → ℝ}
      (he : ∀ x ∈ cylinderShell 1 2 ρ ρ, p x = q x) :
      (∫ t in (1 : ℝ)..2, cylinderAngularAverage p t ρ) =
        ∫ t in (1 : ℝ)..2, cylinderAngularAverage q t ρ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (1 : ℝ) 2 := by simpa using ht
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact he _ (cylinderPoint_mem_shell ht' ⟨le_rfl, le_rfl⟩ hρ)
  have hbound := cylinderTimeTrace_mono hF hG ρ (fun t ht θ hθ => by
    have hp := cylinderPoint_mem_shell (θ := θ) ht ⟨le_rfl, le_rfl⟩ hρ
    rw [(heF _ hp).self_of_nhds, (heG _ hp).self_of_nhds]
    exact hfg _ hp)
  rwa [heq (fun x hx => (heF x hx).self_of_nhds),
    heq (fun x hx => (heG x hx).self_of_nhds)] at hbound

end OAI.Analysis.PDE.Concentration
end WrapFile0758

noncomputable section WrapFile0705
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Filter InnerProductSpace Laplacian
open scoped ENNReal Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_linear_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => (L y) ^ 2)) x v) w = 2 * L v * L w := by
  simp_rw [pow_two]
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul L.contDiff L.contDiff]
  have hD : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
  rw [hD]
  have hDD : fderiv ℝ (fun _ : E => L) x = 0 := (hasFDerivAt_const L x).fderiv
  rw [hDD]
  simp only [zero_apply, mul_zero, zero_add]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_coordinate_square {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) => (y i) ^ 2) x = 2 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∑ j : Fin n, (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x
    ((EuclideanSpace.basisFun (Fin n) ℝ) j)) ((EuclideanSpace.basisFun (Fin n) ℝ) j)) = 2
  have hh (v w : EuclideanSpace ℝ (Fin n)) :
      (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x v) w = 2 * v i * w i :=
    hessian_linear_square (EuclideanSpace.proj i) x v w
  simp_rw [hh]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cylinderCorrection (z : EuclideanSpace ℝ (Fin 3)) : ℝ := 16 - (z 1) ^ 2 - (z 2) ^ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinderCorrection : ContDiff ℝ 2 cylinderCorrection := by
  unfold cylinderCorrection
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_cylinderCorrection (z : EuclideanSpace ℝ (Fin 3)) :
    Δ cylinderCorrection z = -4 := by
  have h₁ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => 16 - (y 1) ^ 2) z := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => (y 2) ^ 2) z := by fun_prop
  have hsq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => (y 1) ^ 2) z := by fun_prop
  change (Laplacian.laplacian ((fun y : EuclideanSpace ℝ (Fin 3) => 16 - (y 1) ^ 2) -
    (fun y : EuclideanSpace ℝ (Fin 3) => (y 2) ^ 2))) z = -4
  rw [h₁.laplacian_sub h₂]
  have hc : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 3) => (16 : ℝ)) z := contDiffAt_const
  have he := hc.laplacian_sub hsq
  simp only [Pi.sub_def] at he
  rw [he,
    laplacian_const, laplacian_coordinate_square, laplacian_coordinate_square]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem corrected_energy_superharmonic {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) {z : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F z) (hΔ : Δ F z ≤ δ) (hnonneg : 0 ≤ F z)
    (hz : (z 1) ^ 2 + (z 2) ^ 2 ≤ 16) :
    0 ≤ F z + (δ / 4) * cylinderCorrection z ∧
      Δ (fun y => F y + (δ / 4) * cylinderCorrection y) z ≤ 0 := by
  constructor
  · exact add_nonneg hnonneg (mul_nonneg (by positivity) (by dsimp [cylinderCorrection]; linarith))
  · have hC : ContDiffAt ℝ 2 cylinderCorrection z := contDiff_cylinderCorrection.contDiffAt
    have he := hF.laplacian_add (hC.const_smul (δ / 4))
    simp only [Pi.add_def] at he
    change Δ (fun y => F y + (δ / 4) • cylinderCorrection y) z ≤ 0
    rw [he]
    have hs := laplacian_smul (δ / 4) hC
    simp only [Pi.smul_def] at hs
    rw [hs, laplacian_cylinderCorrection, smul_eq_mul]
    linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem supermean_of_stopped_supermeans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hG : ∀ j, Measurable (G j)) (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => G j ω) atTop (𝓝 (g ω)))
    (hbound : ∀ j, ∫⁻ ω, G j ω ∂P ≤ C) : (∫⁻ ω, g ω ∂P) ≤ C := by
  calc
    _ = ∫⁻ ω, liminf (fun j => G j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω
      exact hω.liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, G j ω ∂P) atTop := lintegral_liminf_le hG
    _ ≤ C := liminf_le_of_frequently_le (Frequently.of_forall hbound)

end OAI.Analysis.PDE.Concentration
end WrapFile0705

noncomputable section WrapFile0706
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory InnerProductSpace Laplacian Set
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_euclidean_coordinate_square (i : ι) (x : EuclideanSpace ℝ ι) :
    Δ (fun y : EuclideanSpace ℝ ι => (y i) ^ 2) x = 2 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun ι ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∑ j : ι, (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x
    ((EuclideanSpace.basisFun ι ℝ) j)) ((EuclideanSpace.basisFun ι ℝ) j)) = 2
  have hh (v w : EuclideanSpace ℝ ι) :
      (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x v) w = 2 * v i * w i :=
    hessian_linear_square (EuclideanSpace.proj i) x v w
  simp_rw [hh]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateCylinderCorrection (i j : ι) (z : EuclideanSpace ℝ ι) : ℝ :=
  16 - (z i) ^ 2 - (z j) ^ 2

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_coordinateCylinderCorrection (i j : ι) :
    ContDiff ℝ 2 (coordinateCylinderCorrection i j) := by
  unfold coordinateCylinderCorrection
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_coordinateCylinderCorrection (i j : ι) (z : EuclideanSpace ℝ ι) :
    Δ (coordinateCylinderCorrection i j) z = -4 := by
  have h₁ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => 16 - (y i) ^ 2) z := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => (y j) ^ 2) z := by fun_prop
  have hi : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => (y i) ^ 2) z := by fun_prop
  have hc : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ ι => (16 : ℝ)) z := contDiffAt_const
  change (Laplacian.laplacian ((fun y : EuclideanSpace ℝ ι => 16 - (y i) ^ 2) -
    (fun y : EuclideanSpace ℝ ι => (y j) ^ 2)) : EuclideanSpace ℝ ι → ℝ) z = -4
  rw [h₁.laplacian_sub h₂]
  have he := hc.laplacian_sub hi
  simp only [Pi.sub_def] at he
  rw [he, laplacian_const, laplacian_euclidean_coordinate_square,
    laplacian_euclidean_coordinate_square]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem corrected_energy_of_weak_bound (i j : ι)
    {F : EuclideanSpace ℝ ι → ℝ} {U : Set (EuclideanSpace ℝ ι)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, Δ η x * F x) ≤ δ * ∫ x, η x)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ U) (hnonneg : 0 ≤ F z)
    (hrad : (z i) ^ 2 + (z j) ^ 2 ≤ 16) :
    0 ≤ F z + (δ / 4) * coordinateCylinderCorrection i j z ∧
      Δ (fun y => F y + (δ / 4) * coordinateCylinderCorrection i j y) z ≤ 0 := by
  have hFz := (hF z hz).contDiffAt (hU.mem_nhds hz)
  have hΔ := laplacian_le_of_weak_inequality_on hU hF hweak z hz
  constructor
  · exact add_nonneg hnonneg (mul_nonneg (by positivity)
      (by dsimp [coordinateCylinderCorrection]; linarith))
  · have hC := (contDiff_coordinateCylinderCorrection i j).contDiffAt (x := z)
    have he := hFz.laplacian_add (hC.const_smul (δ / 4))
    simp only [Pi.add_def] at he
    change Δ (fun y => F y + (δ / 4) • coordinateCylinderCorrection i j y) z ≤ 0
    rw [he]
    have hs := laplacian_smul (δ / 4) hC
    simp only [Pi.smul_def] at hs
    rw [hs, laplacian_coordinateCylinderCorrection, smul_eq_mul]
    linarith

end OAI.Analysis.PDE.Concentration
end WrapFile0706

noncomputable section WrapFile0192
open OAI.Analysis.Fourier.Wave

open MeasureTheory Metric Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_bochnerRiesz_mul_eq_ball {n : ℕ} {p : ℝ} (hp : 0 < p)
    (f : Space n → ℝ) :
    (∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * f ξ) =
      ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * f ξ ∂unitBallVolume n := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hn : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  rw [bochnerRieszSymbol_unit_zero hp hn.le, zero_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mul_fderiv_compact_real {n : ℕ} {K f : Space n → ℝ}
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (v : Space n) :
    (∫ y, K y * fderiv ℝ f y v) = -∫ y, fderiv ℝ K y v * f y := by
  have hDK : Continuous (fun y => fderiv ℝ K y v) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDK.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    ((hK.continuous.mul hDf).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ v).mul_left)
    ((hK.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    (fun y _ => hK.differentiable one_ne_zero y) (fun y _ => hf.differentiable one_ne_zero y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_sine_inner_unit {n : ℕ} {v : Space n} (hv : ‖v‖ = 1)
    (r : ℝ) (y : Space n) :
    fderiv ℝ (fun z => Real.sin (inner ℝ (r • v) z)) y v =
      r * Real.cos (inner ℝ (r • v) y) := by
  have H := ((innerSL ℝ (r • v)).hasFDerivAt (x := y)).sin
  change HasFDerivAt (fun z => Real.sin (inner ℝ (r • v) z))
    (Real.cos (inner ℝ (r • v) y) • innerSL ℝ (r • v)) y at H
  rw [H.fderiv]
  change Real.cos (inner ℝ (r • v) y) * inner ℝ (r • v) v = _
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_ball_integration_by_parts {n : ℕ} {p : ℝ} (hp : 0 < p)
    {v : Space n} (hv : ‖v‖ = 1) (r : ℝ) :
    r * ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • v) =
      -2 * (p + 1) * ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r := by
  have hp1 : 1 < p + 1 := by linarith
  have hK : ContDiff ℝ 1 (fun y : Space n => Real.sin (inner ℝ (r • v) y)) :=
    (innerSL ℝ (r • v)).contDiff.sin
  have H := integral_mul_fderiv_compact_real hK (contDiff_one_bochnerRieszSymbol_unit hp1)
    (hasCompactSupport_bochnerRieszSymbol_unit (by linarith : 0 < p + 1)) v
  simp_rw [fderiv_bochnerRieszSymbol_unit_apply hp1, fderiv_sine_inner_unit hv,
    show p + 1 - 1 = p by ring] at H
  have hleft : (fun y : Space n => Real.sin (inner ℝ (r • v) y) *
      (-2 * (p + 1) * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y * inner ℝ y v)) =
      (fun y => (2 * (p + 1)) * (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y *
        (-(inner ℝ v y) * Real.sin (inner ℝ (r • v) y)))) := by
    funext y
    rw [real_inner_comm y v]
    ring
  have hright : (fun y : Space n => (r * Real.cos (inner ℝ (r • v) y)) *
      OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 y) =
      (fun y => r * (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 y *
        Real.cos (inner ℝ (r • v) y))) := by funext y; ring
  rw [hleft, hright, integral_const_mul, integral_const_mul,
    integral_bochnerRiesz_mul_eq_ball hp,
    integral_bochnerRiesz_mul_eq_ball (by linarith : 0 < p + 1)] at H
  have hg : (∫ y, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y *
      (-(inner ℝ v y) * Real.sin (inner ℝ (r • v) y)) ∂unitBallVolume n) =
      ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r := by
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [zero_add]
    ring
  rw [hg] at H
  change 2 * (p + 1) * ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r =
    -(r * ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • v)) at H
  linarith

end OAI.Analysis.Fourier.Radial
end
end WrapFile0192

noncomputable section WrapFile0193
open OAI.Analysis.Fourier.Wave

open MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_ball_trace {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (x : Space n) :
    ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) x =
      ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x +
        ∑ j, ballCosineLineSecond (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x (b j) 0 := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hi (j : Fin n) : Integrable (fun ξ => -(w ξ * (inner ℝ (b j) ξ) ^ 2) *
      Real.cos (inner ℝ x ξ)) (unitBallVolume n) := integrable_unitBallVolume (by fun_prop)
  change _ = ballCosineKernel w x + ∑ j, ballCosineLineSecond w x (b j) 0
  simp only [ballCosineKernel, ballCosineLineSecond, zero_smul, add_zero]
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_add
    (integrable_unitBallVolume (by fun_prop)) (MeasureTheory.integrable_finsetSum _ (fun j _ => hi j))]
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hs : (∑ j, -(w ξ * (inner ℝ (b j) ξ) ^ 2) * Real.cos (inner ℝ x ξ)) =
      -(w ξ * Real.cos (inner ℝ x ξ)) * ‖ξ‖ ^ 2 := by
    rw [← b.sum_sq_inner_right ξ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs, bochnerRieszSymbol_succ hp]
  change (1 - ‖ξ‖ ^ 2) * w ξ * Real.cos (inner ℝ x ξ) = _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_ball_bessel_equation {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    ballCosineLineSecond (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r =
      -((n : ℝ) + 2 * p + 1) / r *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r -
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hrot (e : Space n ≃ₗᵢ[ℝ] Space n) (ξ : Space n) : w (e ξ) = w ξ := by
    simp only [w, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, e.norm_map]
  have H := bochnerRiesz_ball_trace hp b (r • b i)
  have heq (j : Fin n) : ballCosineLineSecond w (r • b i) (b j) 0 =
      ballCosineLineDeriv w 0 (b i) r / r +
        if j = i then ballCosineLineSecond w 0 (b i) r -
          ballCosineLineDeriv w 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      simp only [ballCosineLineSecond, zero_smul, add_zero, zero_add, ite_true]
      ring
    · rw [ite_eq_right hji, add_zero]
      exact ballCosine_transverse_second hw hrot (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  change _ = ballCosineKernel w (r • b i) + ∑ j, ballCosineLineSecond w (r • b i) (b j) 0 at H
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  have HI := bochnerRiesz_ball_integration_by_parts hp (b.norm_eq_one i) r
  have Hnext : ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • b i) =
      -2 * (p + 1) / r * ballCosineLineDeriv w 0 (b i) r := by
    apply (mul_left_cancel₀ hr.ne')
    rw [HI]
    dsimp only [w]
    field_simp
  rw [Hnext] at H
  change ballCosineLineSecond w 0 (b i) r =
    -((n : ℝ) + 2 * p + 1) / r * ballCosineLineDeriv w 0 (b i) r -
      ballCosineKernel w (r • b i)
  linear_combination -H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_bochnerRiesz_ball_bessel {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i))
      (-((n : ℝ) + 2 * p + 1) / r *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r -
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i)) r := by
  rw [← bochnerRiesz_ball_bessel_equation hp b i hr]
  exact hasDerivAt_ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1) 0 (b i) r

end OAI.Analysis.Fourier.Radial
end
end WrapFile0193

noncomputable section WrapFile0195
open OAI.Analysis.Fourier.Wave

open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bochnerRieszKernel {n : ℕ} (p : ℝ) (x : Space n) : ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_ball_bochnerRiesz_sine_eq_zero {n : ℕ} (p : ℝ) (x : Space n) :
    (∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.sin (inner ℝ x ξ)
      ∂unitBallVolume n) = 0 := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := LinearIsometryEquiv.neg ℝ
  have H := (measurePreserving_unitBall_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ *
      Real.sin (inner ℝ x ξ))
  have he (ξ : Space n) : e ξ = -ξ := rfl
  simp only [he, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_neg, inner_neg_right,
    Real.sin_neg, mul_neg, integral_neg] at H
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ball_bochnerRiesz_exp_eq_cosine {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) =
      (ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x : ℂ) := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  have hi : Integrable (fun ξ : Space n => Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) (unitBallVolume n) := by
    have hc : Continuous (fun ξ : Space n => Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) := by fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  apply Complex.ext
  · change RCLike.re (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) = _
    rw [← integral_re hi]
    change (∫ ξ, (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)).re ∂unitBallVolume n) = _
    simp [Complex.exp_re, ballCosineKernel, mul_comm]
  · change RCLike.im (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) = 0
    rw [← integral_im hi]
    change (∫ ξ, (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)).im ∂unitBallVolume n) = 0
    simpa [Complex.exp_im, mul_comm] using integral_ball_bochnerRiesz_sine_eq_zero p x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszKernel_eq_cosine {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    bochnerRieszKernel p x = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      (ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x : ℂ) := by
  unfold bochnerRieszKernel OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  refine congrArg₂ (HSMul.hSMul : ℝ → ℂ → ℂ) rfl ?_
  rw [← ball_bochnerRiesz_exp_eq_cosine hp]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro ξ hξ
  have hn : 1 < ‖ξ‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hξ
  rw [bochnerRieszSymbol_unit_zero hp hn.le, Complex.ofReal_zero, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_bochnerRiesz_ballKernel_le_mass {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    |ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x| ≤
      ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ ∂unitBallVolume n := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  change ‖∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.cos (inner ℝ x ξ)
    ∂unitBallVolume n‖ ≤ _
  calc
    _ ≤ ∫ ξ, ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.cos (inner ℝ x ξ)‖
        ∂unitBallVolume n := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono_ae (integrable_unitBallVolume (by fun_prop)) (integrable_unitBallVolume hw)
      filter_upwards [] with ξ
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)]
      exact mul_le_of_le_one_right (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
        (Real.abs_cos_le_one _)

end OAI.Analysis.Fourier.Radial
end
end WrapFile0195

noncomputable section WrapFile0194
open OAI.Analysis.Fourier.Wave

open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_weight_integral_pos {n : ℕ} {p : ℝ} (hp : 0 < p) :
    0 < ∫ ξ : Space n, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  apply hw.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (hasCompactSupport_bochnerRieszSymbol_unit hp)
    (fun x => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 x)
  simp [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_ball_kernel_one_pos {n : ℕ} {p : ℝ} (hp : 0 < p)
    {v : Space n} (hv : ‖v‖ = 1) :
    0 < ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) v := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hwpos : 0 < ∫ ξ, w ξ ∂unitBallVolume n := by
    have H := integral_bochnerRiesz_mul_eq_ball (n := n) hp (fun _ => 1)
    simp only [mul_one] at H
    rw [← H]
    exact bochnerRiesz_weight_integral_pos hp
  have hb : ∀ᵐ ξ ∂unitBallVolume n, w ξ / 2 ≤ w ξ * Real.cos (inner ℝ v ξ) := by
    filter_upwards [ae_unitBall_inner_bound v] with ξ hξ
    rw [hv] at hξ
    have hsq : (inner ℝ v ξ) ^ 2 ≤ 1 := by
      have H := (sq_le_sq₀ (abs_nonneg (inner ℝ v ξ)) zero_le_one).mpr hξ
      simpa only [sq_abs, one_pow] using H
    have hc : (1 / 2 : ℝ) ≤ Real.cos (inner ℝ v ξ) := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := inner ℝ v ξ)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hc
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
  have H := integral_mono_ae ((integrable_unitBallVolume hw).div_const 2)
    (integrable_unitBallVolume (by fun_prop)) hb
  rw [integral_div] at H
  exact (half_pos hwpos).trans_le H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_ball_axis_asymptotic {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) -
        (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r +
        (((n : ℝ) + 2 * p + 1) / 2) * r ^ (((n : ℝ) + 2 * p + 1) / 2 - 1) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply bessel_normalized_asymptotic
  · intro t _
    simpa only [zero_add] using hasDerivAt_ballCosineLine
      (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1) 0 (b i) t
  · intro t ht
    convert hasDerivAt_bochnerRiesz_ball_bessel hp b i (by linarith : 0 < t) using 1
    ring
  · left
    simpa only [one_smul] using (bochnerRiesz_ball_kernel_one_pos hp (b.norm_eq_one i)).ne'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_ball_radial_asymptotic {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      |‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨A, B, C, hC, hAB, h⟩ := bochnerRiesz_ball_axis_asymptotic hp b i
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [ballCosineKernel_radial (fun e ξ => by
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, e.norm_map]) (b.norm_eq_one i)]
  exact (h ‖x‖ hx).1

end OAI.Analysis.Fourier.Radial
end
end WrapFile0194
