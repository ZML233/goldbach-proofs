import Mathlib

namespace BsdClosureSCVAux

open scoped Classical

abbrev Bdy (r : ℝ) : Type := Metric.sphere (0 : ℂ) r

noncomputable def bdyEvalCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (ζ : Bdy r) : BoundedContinuousFunction (Bdy r) E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun g => g ζ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact BoundedContinuousFunction.norm_coe_le_norm g ζ)

@[simp]
lemma bdyEvalCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (ζ : Bdy r) (g : BoundedContinuousFunction (Bdy r) E) :
    bdyEvalCLM r ζ g = g ζ := rfl

noncomputable def extBdy {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (g : BoundedContinuousFunction (Bdy r) E) (z : ℂ) : E :=
  if hz : z ∈ Metric.sphere (0 : ℂ) r then g ⟨z, hz⟩ else 0

lemma continuousOn_extBdy {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (g : BoundedContinuousFunction (Bdy r) E) :
    ContinuousOn (extBdy r g) (Metric.sphere (0 : ℂ) r) := by
  rw [continuousOn_iff_continuous_restrict]
  have hEq : (Metric.sphere (0 : ℂ) r).domRestrict (extBdy r g) = fun ζ : Bdy r => g ζ := by
    ext ζ
    change extBdy r g (ζ : ℂ) = g ζ
    exact dif_pos ζ.2
  rw [hEq]
  exact g.continuous

lemma circleIntegrable_extBdy {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 ≤ r) (g : BoundedContinuousFunction (Bdy r) E) :
    CircleIntegrable (extBdy r g) 0 r :=
  (continuousOn_extBdy r g).circleIntegrable hr

noncomputable def smulBdy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (φ : BoundedContinuousFunction (Bdy r) ℂ)
    (g : BoundedContinuousFunction (Bdy r) E) :
    BoundedContinuousFunction (Bdy r) E :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun ζ => φ ζ • g ζ, φ.continuous.smul g.continuous⟩

@[simp]
lemma smulBdy_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (φ : BoundedContinuousFunction (Bdy r) ℂ)
    (g : BoundedContinuousFunction (Bdy r) E) (ζ : Bdy r) :
    smulBdy r φ g ζ = φ ζ • g ζ := rfl

noncomputable def reconstructRaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (φ : BoundedContinuousFunction (Bdy r) ℂ)
    (g : BoundedContinuousFunction (Bdy r) E) : E :=
  (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, r), extBdy r (smulBdy r φ g) ζ

noncomputable def bdyBilinLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (hr : 0 ≤ r) :
    BoundedContinuousFunction (Bdy r) ℂ →ₗ[ℂ]
      BoundedContinuousFunction (Bdy r) E →ₗ[ℂ] E where
  toFun φ :=
    { toFun := fun g => reconstructRaw r φ g
      map_add' := fun g₁ g₂ => by
        simp only [reconstructRaw]
        have hEq : (fun z => extBdy r (smulBdy r φ (g₁ + g₂)) z) =
            (fun z => extBdy r (smulBdy r φ g₁) z + extBdy r (smulBdy r φ g₂) z) := by
          ext z
          by_cases hz : z ∈ Metric.sphere (0 : ℂ) r
          · simp only [extBdy, dif_pos hz, smulBdy_apply]
            exact smul_add (φ ⟨z, hz⟩) (g₁ ⟨z, hz⟩) (g₂ ⟨z, hz⟩)
          · simp only [extBdy, dif_neg hz, add_zero]
        rw [hEq, circleIntegral.integral_add (circleIntegrable_extBdy hr _)
          (circleIntegrable_extBdy hr _), smul_add]
      map_smul' := fun c g => by
        simp only [reconstructRaw, RingHom.id_apply]
        have hEq : (fun z => extBdy r (smulBdy r φ (c • g)) z) =
            (fun z => c • extBdy r (smulBdy r φ g) z) := by
          ext z
          by_cases hz : z ∈ Metric.sphere (0 : ℂ) r
          · simp only [extBdy, dif_pos hz, smulBdy_apply]
            exact smul_comm (φ ⟨z, hz⟩) c (g ⟨z, hz⟩)
          · simp only [extBdy, dif_neg hz, smul_zero]
        rw [hEq, circleIntegral.integral_smul, smul_comm _ c _] }
  map_add' φ₁ φ₂ := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, reconstructRaw]
    have hEq : (fun z => extBdy r (smulBdy r (φ₁ + φ₂) g) z) =
        (fun z => extBdy r (smulBdy r φ₁ g) z + extBdy r (smulBdy r φ₂ g) z) := by
      ext z
      by_cases hz : z ∈ Metric.sphere (0 : ℂ) r
      · simp only [extBdy, dif_pos hz, smulBdy_apply]
        exact add_smul (φ₁ ⟨z, hz⟩) (φ₂ ⟨z, hz⟩) (g ⟨z, hz⟩)
      · simp only [extBdy, dif_neg hz, add_zero]
    rw [hEq, circleIntegral.integral_add (circleIntegrable_extBdy hr _)
      (circleIntegrable_extBdy hr _), smul_add]
  map_smul' c φ := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      reconstructRaw]
    have hEq : (fun z => extBdy r (smulBdy r (c • φ) g) z) =
        (fun z => c • extBdy r (smulBdy r φ g) z) := by
      ext z
      by_cases hz : z ∈ Metric.sphere (0 : ℂ) r
      · simp only [extBdy, dif_pos hz, smulBdy_apply]
        exact mul_smul c (φ ⟨z, hz⟩) (g ⟨z, hz⟩)
      · simp only [extBdy, dif_neg hz, smul_zero]
    rw [hEq, circleIntegral.integral_smul, smul_comm _ c _]

noncomputable def bdyBilinCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (hr : 0 ≤ r) :
    BoundedContinuousFunction (Bdy r) ℂ →L[ℂ]
      BoundedContinuousFunction (Bdy r) E →L[ℂ] E :=
  LinearMap.mkContinuous₂ (bdyBilinLM r hr) r (fun φ g => by
    have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
        ‖extBdy r (smulBdy r φ g) z‖ ≤ ‖φ‖ * ‖g‖ := by
      intro z hz
      simp only [extBdy, dif_pos hz, smulBdy_apply, norm_smul]
      exact mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm φ ⟨z, hz⟩)
        (BoundedContinuousFunction.norm_coe_le_norm g ⟨z, hz⟩)
        (norm_nonneg _) (norm_nonneg _)
    simpa only [bdyBilinLM, LinearMap.coe_mk, AddHom.coe_mk, reconstructRaw, mul_assoc] using
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr hbound)

noncomputable def cauchyKernel (r : ℝ) (z : ℂ) :
    BoundedContinuousFunction (Bdy r) ℂ :=
  BoundedContinuousFunction.mkOfCompact
    (ContinuousMap.mkD (fun ζ : Bdy r => ((ζ : ℂ) - z)⁻¹) 0)

lemma cauchyKernel_apply_of_mem_ball {r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) (ζ : Bdy r) :
    cauchyKernel r z ζ = ((ζ : ℂ) - z)⁻¹ := by
  have hne : ∀ ξ : Bdy r, (ξ : ℂ) - z ≠ 0 := by
    intro ξ hsub
    have h1 : ‖(ξ : ℂ)‖ = r := by simpa using ξ.2
    have h2 : ‖z‖ < r := by simpa using hz
    have h3 : (ξ : ℂ) = z := sub_eq_zero.mp hsub
    rw [h3] at h1
    linarith
  have hcont : Continuous (fun ξ : Bdy r => ((ξ : ℂ) - z)⁻¹) :=
    (continuous_subtype_val.sub continuous_const).inv₀ hne
  exact ContinuousMap.mkD_apply_of_continuous hcont

noncomputable def bdyInvPow (r : ℝ) (hr : 0 < r) (n : ℕ) :
    BoundedContinuousFunction (Bdy r) ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun ζ : Bdy r => ((ζ : ℂ)⁻¹) ^ (n + 1),
      (continuous_subtype_val.inv₀ (fun ζ h => by
        have h1 : ‖(ζ : ℂ)‖ = r := by simpa using ζ.2
        rw [h, norm_zero] at h1
        linarith)).pow (n + 1)⟩

lemma norm_bdyInvPow_le {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ‖bdyInvPow r hr n‖ ≤ (r⁻¹) ^ (n + 1) := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr (fun ζ => ?_)
  have h1 : ‖(ζ : ℂ)‖ = r := by simpa using ζ.2
  change ‖((ζ : ℂ)⁻¹) ^ (n + 1)‖ ≤ _
  rw [norm_pow, norm_inv, h1]

lemma analyticAt_cauchyKernel {r : ℝ} (hr : 0 < r) :
    AnalyticAt ℂ (cauchyKernel r) 0 := by
  let p : FormalMultilinearSeries ℂ ℂ (BoundedContinuousFunction (Bdy r) ℂ) :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (bdyInvPow r hr n)
  have hp_coeff : ∀ n, p.coeff n = bdyInvPow r hr n := by
    intro n
    simp [p, FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply]
  refine ⟨p, hasFPowerSeriesAt_iff.mpr ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  have hzr : ‖z‖ < r := by simpa using hz
  have hq0 : 0 ≤ ‖z‖ * r⁻¹ := by positivity
  have hq1 : ‖z‖ * r⁻¹ < 1 := by
    nlinarith [inv_pos.mpr hr, mul_inv_cancel₀ hr.ne']
  have hnorm_le : ∀ n : ℕ, ‖z ^ n • p.coeff n‖ ≤ r⁻¹ * (‖z‖ * r⁻¹) ^ n := by
    intro n
    rw [hp_coeff, norm_smul, norm_pow]
    calc
      ‖z‖ ^ n * ‖bdyInvPow r hr n‖ ≤ ‖z‖ ^ n * (r⁻¹) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (norm_bdyInvPow_le hr n) (by positivity)
      _ = r⁻¹ * (‖z‖ * r⁻¹) ^ n := by
        rw [pow_succ, mul_pow]
        ring
  have hsumm : Summable (fun n : ℕ => z ^ n • p.coeff n) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
      ((summable_geometric_of_lt_one hq0 hq1).mul_left r⁻¹))
  have hEq : (∑' n : ℕ, z ^ n • p.coeff n) = cauchyKernel r (0 + z) := by
    ext ζ
    have h1 := hsumm.hasSum.map (bdyEvalCLM r ζ).toAddMonoidHom (bdyEvalCLM r ζ).continuous
    have hζ_norm : ‖(ζ : ℂ)‖ = r := by simpa using ζ.2
    have hζ0 : (ζ : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hζ_norm
      linarith
    have hζq : ‖z * (ζ : ℂ)⁻¹‖ < 1 := by
      simpa [norm_mul, norm_inv, hζ_norm] using hq1
    have h2 := (hasSum_geometric_of_norm_lt_one hζq).mul_right (ζ : ℂ)⁻¹
    have h1' : HasSum (fun n : ℕ => (z * (ζ : ℂ)⁻¹) ^ n * (ζ : ℂ)⁻¹)
        ((∑' n : ℕ, z ^ n • p.coeff n) ζ) := by
      convert h1 using 1
      · ext n
        change (z * (ζ : ℂ)⁻¹) ^ n * (ζ : ℂ)⁻¹ = (z ^ n • p.coeff n) ζ
        rw [hp_coeff]
        change (z * (ζ : ℂ)⁻¹) ^ n * (ζ : ℂ)⁻¹ = z ^ n * ((ζ : ℂ)⁻¹) ^ (n + 1)
        rw [pow_succ, mul_pow, mul_assoc]
      · rfl
    have hval : (∑' n : ℕ, z ^ n • p.coeff n) ζ = (1 - z * (ζ : ℂ)⁻¹)⁻¹ * (ζ : ℂ)⁻¹ :=
      h1'.unique h2
    rw [hval, zero_add, cauchyKernel_apply_of_mem_ball hz ζ]
    have hprod : (1 - z * (ζ : ℂ)⁻¹) * (ζ : ℂ) = (ζ : ℂ) - z := by
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hζ0, mul_one]
    rw [← mul_inv, hprod]
  rw [← hEq]
  exact hsumm.hasSum

noncomputable def reconstruct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (hr : 0 ≤ r) (g : BoundedContinuousFunction (Bdy r) E) (z : ℂ) : E :=
  bdyBilinCLM r hr (cauchyKernel r z) g

lemma analyticAt_reconstruct_comp {Y E : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 < r)
    {G : Y → BoundedContinuousFunction (Bdy r) E} {W : Y → ℂ} {t₀ : Y}
    (hG : AnalyticAt ℂ G t₀) (hW : AnalyticAt ℂ W t₀) (hW0 : W t₀ = 0) :
    AnalyticAt ℂ (fun t => reconstruct r hr.le (G t) (W t)) t₀ := by
  have hK0 : AnalyticAt ℂ (cauchyKernel r) (W t₀) := by
    rw [hW0]
    exact analyticAt_cauchyKernel hr
  have hK : AnalyticAt ℂ (fun t => cauchyKernel r (W t)) t₀ := hK0.comp hW
  let in1 := ContinuousLinearMap.inl ℂ
    (BoundedContinuousFunction (Bdy r) ℂ) (BoundedContinuousFunction (Bdy r) E)
  let in2 := ContinuousLinearMap.inr ℂ
    (BoundedContinuousFunction (Bdy r) ℂ) (BoundedContinuousFunction (Bdy r) E)
  have hPair : AnalyticAt ℂ (fun t => (cauchyKernel r (W t), G t)) t₀ := by
    have hEq : (fun t => (cauchyKernel r (W t), G t)) =
        (fun t => in1 (cauchyKernel r (W t)) + in2 (G t)) := by
      ext t <;> simp [in1, in2]
    rw [hEq]
    exact ((in1.analyticAt _).comp hK).add ((in2.analyticAt _).comp hG)
  change AnalyticAt ℂ
    ((fun p : BoundedContinuousFunction (Bdy r) ℂ × BoundedContinuousFunction (Bdy r) E =>
        bdyBilinCLM r hr.le p.1 p.2) ∘
      (fun t => (cauchyKernel r (W t), G t))) t₀
  exact ((bdyBilinCLM r hr.le).analyticAt_bilinear _).comp hPair

lemma map_reconstruct {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r)
    (g : BoundedContinuousFunction (Bdy r) E) (h : ℂ → E)
    (hg : ∀ ζ : Bdy r, g ζ = h (ζ : ℂ))
    (hd : DifferentiableOn ℂ (fun w => L (h w)) (Metric.closedBall (0 : ℂ) r)) :
    L (reconstruct r hr.le g z) = L (h z) := by
  have hrec : reconstruct r hr.le g z =
      (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, r), (ζ - z)⁻¹ • extBdy r g ζ := by
    change reconstructRaw r (cauchyKernel r z) g = _
    simp only [reconstructRaw]
    congr 1
    refine circleIntegral.integral_congr hr.le (fun ζ hζ => ?_)
    simp only [extBdy, dif_pos hζ, smulBdy_apply, cauchyKernel_apply_of_mem_ball hz ⟨ζ, hζ⟩]
  rw [hrec, L.map_smul]
  have hz_not : z ∉ Metric.sphere (0 : ℂ) |r| := by
    rw [abs_of_pos hr, Metric.mem_sphere]
    have hlt : dist z 0 < r := hz
    exact hlt.ne
  have hInt : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • extBdy r g ζ) 0 r := by
    simpa only [zpow_neg_one] using
      (circleIntegrable_extBdy hr.le g).sub_zpow_smul (-1 : ℤ) hz_not
  have hcomm : L (∮ ζ in C(0, r), (ζ - z)⁻¹ • extBdy r g ζ) =
      ∮ ζ in C(0, r), (ζ - z)⁻¹ • L (extBdy r g ζ) := by
    simp only [circleIntegral]
    change (L.restrictScalars ℝ)
        (∫ θ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap 0 r) θ • (circleMap 0 r θ - z)⁻¹ • extBdy r g (circleMap 0 r θ)) = _
    rw [← (L.restrictScalars ℝ).intervalIntegral_comp_comm hInt.out]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    change L (deriv (circleMap 0 r) θ • (circleMap 0 r θ - z)⁻¹ • extBdy r g (circleMap 0 r θ)) = _
    simp only [map_smul]
  rw [hcomm]
  have hcongr : (∮ ζ in C(0, r), (ζ - z)⁻¹ • L (extBdy r g ζ)) =
      (∮ ζ in C(0, r), (ζ - z)⁻¹ • L (h ζ)) := by
    refine circleIntegral.integral_congr hr.le (fun ζ hζ => ?_)
    simp only [extBdy, dif_pos hζ, hg ⟨ζ, hζ⟩]
  rw [hcongr, hd.circleIntegral_sub_inv_smul hz]
  have hc0 : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact inv_smul_smul₀ hc0 (L (h z))

lemma line_translate {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {φ : X → F} {y v : X} {r : ℝ}
    (hl : ∀ z ∈ Metric.closedBall (0 : ℂ) r, LineDifferentiableAt ℂ φ (y + z • v) v) :
    DifferentiableOn ℂ (fun z : ℂ => φ (y + z • v)) (Metric.closedBall (0 : ℂ) r) := by
  intro z₀ hz₀
  have h0 : DifferentiableAt ℂ (fun τ : ℂ => φ ((y + z₀ • v) + τ • v)) 0 := hl z₀ hz₀
  have hsub : DifferentiableAt ℂ (fun z : ℂ => z - z₀) z₀ :=
    differentiableAt_id.sub (differentiableAt_const z₀)
  have hcomp : DifferentiableAt ℂ
      ((fun τ : ℂ => φ ((y + z₀ • v) + τ • v)) ∘ (fun z : ℂ => z - z₀)) z₀ :=
    DifferentiableAt.comp z₀ (by simpa only [sub_self] using h0) hsub
  have hEq : ((fun τ : ℂ => φ ((y + z₀ • v) + τ • v)) ∘ (fun z : ℂ => z - z₀)) =
      (fun z : ℂ => φ (y + z • v)) := by
    ext z
    change φ ((y + z₀ • v) + (z - z₀) • v) = φ (y + z • v)
    rw [add_assoc, ← add_smul, add_sub_cancel]
  rw [← hEq]
  exact hcomp.differentiableWithinAt

lemma finset_eventually_all {α ι : Type*} {l : Filter α} (s : Finset ι) {p : ι → α → Prop}
    (h : ∀ i ∈ s, ∀ᶠ a in l, p i a) : ∀ᶠ a in l, ∀ i ∈ s, p i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Filter.Eventually.of_forall (fun _ _ hi => by simp at hi)
  | @insert i s' _ ih =>
    have hi := h i (Finset.mem_insert_self i s')
    have hs' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    filter_upwards [hi, hs'] with a hai has' j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hai
    · exact has' j hj'

lemma continuousAt_finset_sum_aux {X Y ι : Type*}
    [TopologicalSpace X] [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y]
    (s : Finset ι) {f : ι → X → Y} {x : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert i s' hi ih =>
    have hEq : (fun t => ∑ j ∈ insert i s', f j t) =
        (fun t => f i t + ∑ j ∈ s', f j t) := by
      ext t
      exact Finset.sum_insert hi
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma analytic_shift {X F : Type*} {ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (s : Finset ι) (v : ι → X) (w : ι → X → ℂ) (x : X)
    (hw_an : ∀ j ∈ s, AnalyticAt ℂ (w j) x)
    (hw_zero : ∀ j ∈ s, w j x = 0) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {κ : Type} (P : κ → E →L[ℂ] F)
      (_sep : ∀ a b : E, (∀ k : κ, P k a = P k b) → a = b)
      (f : X → E),
      (∀ᶠ y in nhds x, ContinuousAt f y) →
      (∀ j ∈ s, ∀ᶠ y in nhds x, ∀ k : κ, LineDifferentiableAt ℂ (fun u => P k (f u)) y (v j)) →
      AnalyticAt ℂ (fun t => f (x + ∑ j ∈ s, w j t • v j)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro E _ _ _ κ P _sep f _ _
    simp only [Finset.sum_empty, add_zero]
    exact analyticAt_const
  | @insert i s' hi_not_mem ih =>
    intro E _ _ _ κ P sep f hcont hline
    have hw_an_s' : ∀ j ∈ s', AnalyticAt ℂ (w j) x :=
      fun j hj => hw_an j (Finset.mem_insert_of_mem hj)
    have hw_zero_s' : ∀ j ∈ s', w j x = 0 :=
      fun j hj => hw_zero j (Finset.mem_insert_of_mem hj)
    have hw_an_i : AnalyticAt ℂ (w i) x := hw_an i (Finset.mem_insert_self i s')
    have hw_zero_i : w i x = 0 := hw_zero i (Finset.mem_insert_self i s')
    have hall : ∀ᶠ y in nhds x,
        ContinuousAt f y ∧ ∀ j ∈ insert i s', ∀ k : κ,
          LineDifferentiableAt ℂ (fun u => P k (f u)) y (v j) :=
      hcont.and (finset_eventually_all (insert i s') hline)
    rcases Metric.eventually_nhds_iff.mp hall with ⟨R, hR_pos, hR⟩
    let δ : ℝ := R / 2
    have hδ_pos : 0 < δ := half_pos hR_pos
    let r : ℝ := (R / 4) / (‖v i‖ + 1)
    have hr_pos : 0 < r := div_pos (by linarith) (by positivity)
    have hbox : ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        dist (y + z • v i) x < R := by
      intro y hy z hz
      rw [Metric.mem_ball] at hy
      change dist y x < R / 2 at hy
      have hz_le : ‖z‖ ≤ r := by simpa using hz
      have hmul : ‖z‖ * ‖v i‖ ≤ r * ‖v i‖ :=
        mul_le_mul_of_nonneg_right hz_le (norm_nonneg _)
      have hr_eq : r * (‖v i‖ + 1) = R / 4 :=
        div_mul_cancel₀ (R / 4) (by positivity)
      rw [mul_add, mul_one] at hr_eq
      have hsub_eq : y + z • v i - x = (y - x) + z • v i := by abel
      rw [dist_eq_norm, hsub_eq]
      calc
        ‖(y - x) + z • v i‖ ≤ ‖y - x‖ + ‖z • v i‖ := norm_add_le _ _
        _ = dist y x + ‖z‖ * ‖v i‖ := by rw [← dist_eq_norm, norm_smul]
        _ < R := by linarith
    let g : X → BoundedContinuousFunction (Bdy r) E := fun y =>
      BoundedContinuousFunction.mkOfCompact
        (ContinuousMap.mkD (fun ζ : Bdy r => f (y + (ζ : ℂ) • v i)) 0)
    have hg_eval : ∀ y ∈ Metric.ball x δ, ∀ ζ : Bdy r,
        g y ζ = f (y + (ζ : ℂ) • v i) := by
      intro y hy ζ
      have hc : Continuous (fun ξ : Bdy r => f (y + (ξ : ℂ) • v i)) := by
        rw [continuous_iff_continuousAt]
        intro ξ
        have hmem : dist (y + (ξ : ℂ) • v i) x < R :=
          hbox y hy (ξ : ℂ) (Metric.sphere_subset_closedBall ξ.2)
        have hcf : ContinuousAt f (y + (ξ : ℂ) • v i) := (hR hmem).1
        have hmap : Continuous (fun η : Bdy r => y + (η : ℂ) • v i) :=
          continuous_const.add (continuous_subtype_val.smul continuous_const)
        have hmap_at : ContinuousAt (fun η : Bdy r => y + (η : ℂ) • v i) ξ :=
          hmap.continuousAt
        change ContinuousAt (f ∘ (fun η : Bdy r => y + (η : ℂ) • v i)) ξ
        exact ContinuousAt.comp (by exact hcf) hmap_at
      exact ContinuousMap.mkD_apply_of_continuous hc
    have hg_cont : ∀ᶠ y in nhds x, ContinuousAt g y := by
      have hunc : ContinuousOn
          (Function.uncurry (fun y (ζ : Bdy r) => f (y + (ζ : ℂ) • v i)))
          (Metric.ball x δ ×ˢ Set.univ) := by
        intro p hp
        have hy : p.1 ∈ Metric.ball x δ := hp.1
        have hmem : dist (p.1 + (p.2 : ℂ) • v i) x < R :=
          hbox p.1 hy (p.2 : ℂ) (Metric.sphere_subset_closedBall p.2.2)
        have hcf : ContinuousAt f (p.1 + (p.2 : ℂ) • v i) := (hR hmem).1
        have hmap : Continuous (fun q : X × Bdy r => q.1 + (q.2 : ℂ) • v i) :=
          continuous_fst.add ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
        have hmap_at : ContinuousAt (fun q : X × Bdy r => q.1 + (q.2 : ℂ) • v i) p :=
          hmap.continuousAt
        have hcomp_at : ContinuousAt (f ∘ (fun q : X × Bdy r => q.1 + (q.2 : ℂ) • v i)) p :=
          ContinuousAt.comp (by exact hcf) hmap_at
        exact hcomp_at.continuousWithinAt
      have hcm : ContinuousOn
          (fun y : X => ContinuousMap.mkD (fun ζ : Bdy r => f (y + (ζ : ℂ) • v i)) (0 : C(Bdy r, E)))
          (Metric.ball x δ) :=
        ContinuousMap.continuousOn_mkD_of_uncurry _ _ hunc
      have hgm : ContinuousOn g (Metric.ball x δ) :=
        (ContinuousMap.isometryEquivBoundedOfCompact (Bdy r) E).continuous.comp_continuousOn hcm
      filter_upwards [Metric.ball_mem_nhds x hδ_pos] with y hy
      exact hgm.continuousAt (Metric.isOpen_ball.mem_nhds hy)
    let Q : (κ × Bdy r) → BoundedContinuousFunction (Bdy r) E →L[ℂ] F :=
      fun p => (P p.1).comp (bdyEvalCLM r p.2)
    have hQ_sep : ∀ a b : BoundedContinuousFunction (Bdy r) E,
        (∀ p : κ × Bdy r, Q p a = Q p b) → a = b := by
      intro a b hQ
      ext ζ
      exact sep (a ζ) (b ζ) (fun k => hQ (k, ζ))
    have hg_line : ∀ j ∈ s', ∀ᶠ y in nhds x, ∀ p : κ × Bdy r,
        LineDifferentiableAt ℂ (fun u => Q p (g u)) y (v j) := by
      intro j hj
      filter_upwards [Metric.ball_mem_nhds x hδ_pos] with y hy p
      have hτ_map : Continuous (fun τ : ℂ => y + τ • v j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hτ_mem : ∀ᶠ τ : ℂ in nhds (0 : ℂ), y + τ • v j ∈ Metric.ball x δ := by
        have h0 : (fun τ : ℂ => y + τ • v j) 0 ∈ Metric.ball x δ := by simpa using hy
        exact hτ_map.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0)
      have hEq : (fun τ : ℂ => P p.1 (f ((y + (p.2 : ℂ) • v i) + τ • v j))) =ᶠ[nhds (0 : ℂ)]
          (fun τ : ℂ => Q p (g (y + τ • v j))) := by
        filter_upwards [hτ_mem] with τ hτ
        dsimp [Q]
        rw [hg_eval (y + τ • v j) hτ p.2]
        congr 2
        abel
      have hmem : dist (y + (p.2 : ℂ) • v i) x < R :=
        hbox y hy (p.2 : ℂ) (Metric.sphere_subset_closedBall p.2.2)
      have hdiff0 : DifferentiableAt ℂ
          (fun τ : ℂ => P p.1 (f ((y + (p.2 : ℂ) • v i) + τ • v j))) 0 :=
        (hR hmem).2 j (Finset.mem_insert_of_mem hj) p.1
      exact hEq.differentiableAt_iff.mp hdiff0
    have hIH : AnalyticAt ℂ (fun t => g (x + ∑ j ∈ s', w j t • v j)) x :=
      ih hw_an_s' hw_zero_s' Q hQ_sep g hg_cont hg_line
    have hRecAn : AnalyticAt ℂ
        (fun t => reconstruct r hr_pos.le (g (x + ∑ j ∈ s', w j t • v j)) (w i t)) x :=
      analyticAt_reconstruct_comp hr_pos hIH hw_an_i hw_zero_i
    let yMap : X → X := fun t => x + ∑ j ∈ s', w j t • v j
    have hy_cont : ContinuousAt yMap x := by
      refine continuousAt_const.add (continuousAt_finset_sum_aux s' (fun j hj => ?_))
      exact ((hw_an_s' j hj).continuousAt).smul continuousAt_const
    have hy_x : yMap x = x := by
      dsimp only [yMap]
      have h0 : ∑ j ∈ s', w j x • v j = 0 :=
        Finset.sum_eq_zero (fun j hj => by rw [hw_zero_s' j hj, zero_smul])
      rw [h0, add_zero]
    have hy_ball : ∀ᶠ t in nhds x, yMap t ∈ Metric.ball x δ := by
      have hmem0 : yMap x ∈ Metric.ball x δ := by
        rw [hy_x]
        exact Metric.mem_ball_self hδ_pos
      exact hy_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem0)
    have hw_ball : ∀ᶠ t in nhds x, w i t ∈ Metric.ball (0 : ℂ) r := by
      have hmem0 : w i x ∈ Metric.ball (0 : ℂ) r := by
        rw [hw_zero_i]
        exact Metric.mem_ball_self hr_pos
      exact hw_an_i.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem0)
    refine hRecAn.congr ?_
    filter_upwards [hy_ball, hw_ball] with t hyt hwt
    refine sep _ _ (fun k => ?_)
    have hd_on : DifferentiableOn ℂ (fun z : ℂ => P k (f (yMap t + z • v i)))
        (Metric.closedBall (0 : ℂ) r) :=
      line_translate (fun z hz =>
        (hR (hbox (yMap t) hyt z hz)).2 i (Finset.mem_insert_self i s') k)
    rw [map_reconstruct (P k) hr_pos hwt (g (yMap t)) (fun z => f (yMap t + z • v i))
      (fun ζ => hg_eval (yMap t) hyt ζ) hd_on]
    dsimp [yMap]
    rw [Finset.sum_insert hi_not_mem]
    congr 2
    abel

end BsdClosureSCVAux

theorem Conjectures.Bsd.ClosureAnalyticatIff : (by classical exact ∀ {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ X] {f : X → E} {x : X}, AnalyticAt ℂ f x ↔ Filter.Eventually (fun y => DifferentiableAt ℂ f y) (nhds x)) := by
  intro X E _ _ _ _ _ _ f x
  constructor
  · intro h
    exact h.eventually_analyticAt.mono (fun _ hy => hy.differentiableAt)
  · intro h
    classical
    let b := Module.finBasis ℂ X
    let c : Fin (Module.finrank ℂ X) → X →L[ℂ] ℂ :=
      fun i => (b.coord i).toContinuousLinearMap
    let w : Fin (Module.finrank ℂ X) → X → ℂ :=
      fun i t => c i t - c i x
    have hw_an : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ X))),
        AnalyticAt ℂ (w i) x := by
      intro i _
      exact ((c i).analyticAt x).sub analyticAt_const
    have hw_zero : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ X))),
        w i x = 0 := by
      intro i _
      exact sub_self (c i x)
    let P : Unit → E →L[ℂ] E := fun _ => ContinuousLinearMap.id ℂ E
    have hsep : ∀ a₁ a₂ : E, (∀ k : Unit, P k a₁ = P k a₂) → a₁ = a₂ :=
      fun _ _ hk => hk ()
    have hcont : ∀ᶠ y in nhds x, ContinuousAt f y :=
      h.mono (fun _ hy => hy.continuousAt)
    have hline : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ X))),
        ∀ᶠ y in nhds x, ∀ k : Unit, LineDifferentiableAt ℂ (fun u => P k (f u)) y (b i) := by
      intro i _
      exact h.mono (fun _ hy _ => hy.lineDifferentiableAt)
    have han := BsdClosureSCVAux.analytic_shift Finset.univ (fun i => b i) w x
      hw_an hw_zero P hsep f hcont hline
    have hEq : (fun t => f (x + ∑ i ∈ Finset.univ, w i t • b i)) = f := by
      ext t
      have hsum : ∑ i ∈ Finset.univ, w i t • b i = t - x := by
        have hrepr : ∑ i ∈ Finset.univ, (b.repr (t - x)) i • b i = t - x := b.sum_repr (t - x)
        have hcoord : ∀ i, w i t = (b.repr (t - x)) i := by
          intro i
          dsimp [w, c]
          rw [← map_sub]
          rfl
        simpa only [hcoord] using hrepr
      rw [hsum, add_sub_cancel]
    rwa [hEq] at han
