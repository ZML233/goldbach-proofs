import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.PNT5_ContourGeometry

open Set Function Filter Complex Real
open ComplexConjugate
open MeasureTheory

namespace Erdos970

private theorem reciprocalSquare_integrableOn_Ioi {T : ℝ} (hT : 0 < T) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi T)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  have D1 : (-2) < (-1 : ℝ) := by simp only [neg_lt_neg_iff, Nat.one_lt_ofNat]
  have D2 : 0 < T := hT
  have D := integrableOn_Ioi_rpow_of_lt D1 D2
  first
  | (simp only [rpow_neg_ofNat, Int.reduceNeg, zpow_neg] at D; exact D)
  | (norm_num [rpow_neg_ofNat, zpow_neg, Real.rpow_neg_one] at D; exact D)

private theorem reciprocalSquare_integrableOn_Iic {T : ℝ} (hT : 0 < T) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iic (-T))
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  have hend : ‖((T ^ 2)⁻¹ : ℝ)‖ₑ ≠ ⊤ := by finiteness
  have hf_Ici : MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici T)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    (integrableOn_Ici_iff_integrableOn_Ioi
      (f := fun t : ℝ => (t ^ 2)⁻¹) (b := T)
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (hb := hend)).mpr
      (reciprocalSquare_integrableOn_Ioi hT)
  have hneg := MeasureTheory.IntegrableOn.comp_neg hf_Ici
  have hneg' : MeasureTheory.IntegrableOn ((fun t : ℝ => (t ^ 2)⁻¹) ∘ Neg.neg)
      (Set.Iic (-T)) (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    MeasureTheory.IntegrableOn.mono_set hneg (by
      intro t ht
      simp only [Set.mem_Iic] at ht
      simp only [Set.mem_neg, Set.mem_Ici]
      linarith)
  simpa only [Function.comp_def, neg_sq] using hneg'

theorem poisson_kernel_integrable (x : ℝ) (hx : x ≠ 0) :
  MeasureTheory.Integrable (fun (t : ℝ) ↦ (‖x + t * Complex.I‖^2)⁻¹) := by

  have h1 : ∀ t : ℝ, ‖x + t * Complex.I‖^2 = x^2 + t^2 := by
    intro t
    rw [Complex.norm_add_mul_I, Real.sq_sqrt]
    positivity

  have h2 : (fun (t : ℝ) ↦ (‖x + t * Complex.I‖^2)⁻¹) = (fun (t : ℝ) ↦ (x^2 + t^2)⁻¹) := by
    ext t
    rw [h1]
  rw [h2]

  have h3 : ∀ t : ℝ, x^2 + t^2 > 0 := by
    intro t
    apply add_pos_of_pos_of_nonneg
    · exact sq_pos_of_ne_zero hx
    · exact sq_nonneg t

  have h4 : Continuous (fun t : ℝ ↦ (x^2 + t^2)⁻¹) := by
    have hden : Continuous (fun t : ℝ ↦ x^2 + t^2) :=
      continuous_const.add (continuous_pow 2)
    exact Continuous.inv₀ hden (fun t ↦ ne_of_gt (h3 t))

  have integrable_on_bounded : ∀ R > 0, MeasureTheory.IntegrableOn (fun t : ℝ ↦ (x^2 + t^2)⁻¹) (Set.Icc (-R) R) := by
    intro R hR
    refine ContinuousOn.integrableOn_Icc ?_
    · exact Continuous.continuousOn h4

  have decay_bound : ∀ t : ℝ, 0 < |t| → (x^2 + t^2)⁻¹ ≤ (t^2)⁻¹ := by
    intro t hyp_t
    rw [←inv_le_inv₀]
    simp_all only [ne_eq, gt_iff_lt, abs_pos, inv_inv, le_add_iff_nonneg_left]
    · positivity
    · simp_all only [ne_eq, gt_iff_lt, abs_pos, inv_pos]
      positivity
    · positivity

  have decay_bound_1 : ∀ x_1 ≤ -1, ‖x ^ 2 + x_1 ^ 2‖₊⁻¹ ≤ (‖x_1‖₊ ^ 2)⁻¹ := by
    exact norm_reciprocal_inequality x

  have decay_bound_2 : ∀ (x_1 : ℝ), 1 ≤ x_1 → ‖x ^ 2 + x_1 ^ 2‖₊⁻¹ ≤ (‖x_1‖₊ ^ 2)⁻¹ := by
    exact norm_reciprocal_inequality_1 x

  have f_int_1 : MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iic (-1))
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    reciprocalSquare_integrableOn_Iic (T := 1) zero_lt_one
  have f_int_2 : MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici 1)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    have hend : ‖(((1 : ℝ) ^ 2)⁻¹ : ℝ)‖ₑ ≠ ⊤ := by finiteness
    exact (integrableOn_Ici_iff_integrableOn_Ioi
      (f := fun t : ℝ => (t ^ 2)⁻¹) (b := (1 : ℝ))
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (hb := hend)).mpr
      (reciprocalSquare_integrableOn_Ioi (T := 1) zero_lt_one)

  have int_neg : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (x^2 + t^2)⁻¹) (Set.Iic (-1))
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    have h_le : ∀ t ∈ Set.Iic (-1), (x^2 + t^2)⁻¹ ≤ (t^2)⁻¹ := by
      intro t ht
      simp only [Set.mem_Iic] at ht

      have t_neg : t < 0 := lt_of_le_of_lt ht (by norm_num : (-1 : ℝ) < 0)
      exact decay_bound t (abs_pos.mpr (ne_of_lt t_neg))
    have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ (x^2 + t^2)⁻¹)
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Iic (-1))) := by
      exact Continuous.aestronglyMeasurable h4

    unfold MeasureTheory.IntegrableOn
    unfold Integrable
    constructor
    · exact h_meas
    · have Z : HasFiniteIntegral (fun t : ℝ ↦ (x^2 + t^2)⁻¹)
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Iic (-1))) := by
        refine MeasureTheory.HasFiniteIntegral.mono'_enorm f_int_1.2 ?_
        · unfold Filter.Eventually
          simp only [measurableSet_Iic, ae_restrict_eq, nnnorm_inv, nnnorm_pow, enorm_le_coe]
          refine mem_inf_of_right ?_
          · refine mem_principal.mpr ?_
            · rw [Set.subset_def]
              simp only [mem_Iic, mem_ofPred_eq]
              exact decay_bound_1

      exact Z

  have int_pos : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (x^2 + t^2)⁻¹) (Set.Ici 1)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    have h_le : ∀ t ∈ Set.Ici 1, (x^2 + t^2)⁻¹ ≤ (t^2)⁻¹ := by
      intro t ht
      simp only [Set.mem_Ici] at ht

      have t_pos : t > 0 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ht
      exact decay_bound t (abs_pos.mpr (ne_of_gt t_pos))
    have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ (x^2 + t^2)⁻¹)
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ici 1)) := by
      exact Continuous.aestronglyMeasurable h4

    unfold MeasureTheory.IntegrableOn
    unfold Integrable
    constructor
    · exact h_meas
    · have Z : HasFiniteIntegral (fun t : ℝ ↦ (x^2 + t^2)⁻¹)
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Ici (1))) := by
        refine MeasureTheory.HasFiniteIntegral.mono'_enorm f_int_2.2 ?_
        · unfold Filter.Eventually
          simp only [measurableSet_Ici, ae_restrict_eq, nnnorm_inv, nnnorm_pow, enorm_le_coe]
          refine mem_inf_of_right ?_
          · refine mem_principal.mpr ?_
            · rw [Set.subset_def]
              simp only [mem_Ici, mem_ofPred_eq]
              exact decay_bound_2

      exact Z

  have hpieces := MeasureTheory.IntegrableOn.union
    (MeasureTheory.IntegrableOn.union int_neg (integrable_on_bounded 1 zero_lt_one))
    int_pos
  have hsub : (Set.univ : Set ℝ) ⊆ Set.Iic (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ici 1 := by
    intro t _
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici]
    by_cases h : t ≤ -1
    · left; left; exact h
    · by_cases h' : t ≥ 1
      · right; exact h'
      · left; right; constructor <;> linarith
  have hall : MeasureTheory.IntegrableOn (fun t : ℝ => (x ^ 2 + t ^ 2)⁻¹) Set.univ
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    MeasureTheory.IntegrableOn.mono_set hpieces hsub
  exact integrableOn_univ.mp hall

theorem ae_volume_of_contains_compl_singleton_zero
  (s : Set ℝ)
  (h : (Set.univ : Set ℝ) \ {0} ⊆ s) :
  s ∈ (MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by

  have h_zero_null :
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) ({0} : Set ℝ) = 0 := by
    exact volume_singleton

  have h_compl_subset : sᶜ ⊆ {0} := by
    intro x hx

    by_contra h_not_zero
    have : x ∈ Set.univ \ {0} := ⟨trivial, h_not_zero⟩
    exact hx (h this)

  exact MeasureTheory.mem_ae_iff.mpr
    (MeasureTheory.measure_mono_null h_compl_subset h_zero_null)

theorem integral_evaluation (x : ℝ) (T : ℝ) :
    (3 < T) → ∫ t : ℝ in Set.Iic (-T), (‖x + t * Complex.I‖ ^ 2)⁻¹ ≤ T⁻¹ := by
  intro hT
  have hTpos : 0 < T := lt_trans (by norm_num) hT
  let f : ℝ → ℝ := fun t => (‖x + t * Complex.I‖ ^ 2)⁻¹
  let g : ℝ → ℝ := fun t => (t ^ 2)⁻¹
  have hmajor : ∀ t ∈ Set.Iic (-T), f t ≤ g t := by
    intro t ht
    have htneg : t < 0 := lt_of_le_of_lt ht (neg_lt_zero.mpr hTpos)
    have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero (ne_of_lt htneg)
    have hnorm : ‖x + t * Complex.I‖ ^ 2 = x ^ 2 + t ^ 2 := by
      rw [Complex.norm_add_mul_I x t, Real.sq_sqrt (by positivity)]
    change (‖x + t * Complex.I‖ ^ 2)⁻¹ ≤ (t ^ 2)⁻¹
    rw [hnorm]
    exact (inv_le_inv₀ (add_pos_of_nonneg_of_pos (sq_nonneg x) hsq) hsq).mpr
      (le_add_of_nonneg_left (sq_nonneg x))
  have hf : ∀ᵐ t ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
      (Set.Iic (-T))), 0 ≤ f t := by
    exact Filter.Eventually.of_forall (fun t => inv_nonneg.mpr (sq_nonneg ‖x + t * Complex.I‖))
  have hfg : ∀ᵐ t ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
      (Set.Iic (-T))), f t ≤ g t :=
    (ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall hmajor)
  have hg : MeasureTheory.IntegrableOn g (Set.Iic (-T))
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    reciprocalSquare_integrableOn_Iic hTpos
  have hval := integral_Ioi_rpow_of_lt (a := -2) (c := T) (by norm_num) hTpos
  calc
    (∫ t in Set.Iic (-T), f t) ≤ ∫ t in Set.Iic (-T), g t :=
      MeasureTheory.integral_mono_of_nonneg hf hg hfg
    _ = ∫ t in Set.Ioi T, g t := by
      have hneg := integral_comp_neg_Iic (-T) g
      simpa only [g, neg_sq, neg_neg] using hneg
    _ = T⁻¹ := by
      norm_num [g, rpow_neg_ofNat, zpow_neg, Real.rpow_neg_one] at hval ⊢
      exact hval

theorem integral_evaluation' (x : ℝ) (T : ℝ)
  : (3 < T) → ∫ (t : ℝ) in Ici (T), (‖x + t * Complex.I‖ ^ 2)⁻¹ ≤ T⁻¹ := by
  intro T_large

  have T00 : ∀ (x t : ℝ), t^2 ≤ ‖x + t * Complex.I‖^2 := by
    intro x t
    rw [Complex.norm_add_mul_I x t]
    ring_nf
    rw [Real.sq_sqrt _]
    simp only [le_add_iff_nonneg_right]; positivity
    positivity

  have T0 : ∀ (x t : ℝ), t ≠ 0 → (‖x + t * Complex.I‖^2)⁻¹ ≤ (t^2)⁻¹ := by
    intro x t hyp
    have U0 : 0 < t^2 := by positivity
    have U1 : 0 < ‖x + t * Complex.I‖^2 := by
      rw [Complex.norm_add_mul_I x t]
      rw [Real.sq_sqrt _]
      positivity
      positivity
    rw [inv_le_inv₀ U1 U0]
    exact (T00 x t)

  have T2 : 0 ≤ᶠ[MeasureTheory.ae
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi T))]
      (fun (t : ℝ) ↦ (‖x + t * Complex.I‖^2)⁻¹) := by
    unfold Filter.EventuallyLE
    exact Filter.Eventually.of_forall
      (fun t => inv_nonneg.mpr (sq_nonneg ‖x + t * Complex.I‖))

  have T3 : Integrable (fun (t : ℝ) ↦ - (t^2)⁻¹)
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi T)) := by
    have D1 : (-2) < (-1 : ℝ) := by simp only [neg_lt_neg_iff, Nat.one_lt_ofNat]
    have D2 : 0 < T := by positivity
    have D := integrableOn_Ioi_rpow_of_lt D1 D2
    simp only [rpow_neg_ofNat, Int.reduceNeg, zpow_neg] at D
    exact MeasureTheory.Integrable.fun_neg D

  have T3' : Integrable (fun (t : ℝ) ↦ (t^2)⁻¹)
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi T)) := by
    have D := MeasureTheory.Integrable.fun_neg T3
    simp_all only [ne_eq, measurableSet_Ioi, ae_restrict_eq, neg_neg]

  have T1 : (fun (t : ℝ) ↦ (‖x + t * Complex.I‖^2)⁻¹) ≤ᶠ[MeasureTheory.ae
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi T))]
      (fun (t : ℝ) ↦ (t^2)⁻¹) := by
    unfold Filter.EventuallyLE
    have hT1 : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
        t ∈ Set.Ioi T → (‖x + t * Complex.I‖ ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
      Filter.Eventually.of_forall fun t ht => T0 x t
        (ne_of_gt (lt_trans (lt_trans (by norm_num : (0 : ℝ) < 3) T_large)
          (Set.mem_Ioi.mp ht)))
    exact (ae_restrict_iff' measurableSet_Ioi).mpr hT1

  have hcont : ContinuousWithinAt (fun t ↦ t⁻¹) (Set.Ici T) T := by
    refine ContinuousWithinAt.inv₀ ?_ ?_
    · exact ContinuousAt.continuousWithinAt fun ⦃U⦄ a ↦ a
    · intro hyp
      linarith

  have hderiv : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t ↦ t⁻¹) ((fun t ↦ - (t^2)⁻¹) x) x := by

    intro x hx

    have hx_ne_zero : x ≠ 0 := by
      intro h
      rw [h] at hx
      simp at hx
      linarith

    convert hasDerivAt_inv hx_ne_zero

  have hf : Filter.Tendsto (fun (t : ℝ) ↦ t⁻¹) Filter.atTop (nhds 0) := by exact
    tendsto_inv_atTop_zero

  have T5 : ∫ (t : ℝ) in Set.Ioi T, (t^2)⁻¹ = (T)⁻¹ - 0 := by
    have U := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv T3 hf
    simp [*] at U
    rw [MeasureTheory.integral_neg] at U
    simp_all only [ne_eq, Set.mem_Ioi, neg_inj, sub_zero]

  have T6 : ∫ (t : ℝ) in Set.Ioi T, (t^2)⁻¹ = T⁻¹ := by
    simp only [sub_zero] at T5
    have D6 : - ∫ (t : ℝ) in Set.Ioi T, - (t^2)⁻¹ =  ∫ (t : ℝ) in Set.Ioi T, (t^2)⁻¹ := by
      simp only [MeasureTheory.integral_neg fun a ↦ (a ^ 2)⁻¹, neg_neg]

    rw [←D6]
    rw [←T5]
    exact D6

  have Z :=
    by
      calc
        ∫ (t : ℝ) in Set.Ioi T, (‖x + t * Complex.I‖ ^ 2)⁻¹ ≤ ∫ (t : ℝ) in Set.Ioi T, (t^2)⁻¹  := by
          exact MeasureTheory.integral_mono_of_nonneg T2 T3' T1

        _ = T⁻¹ := by exact T6

  rw [←MeasureTheory.integral_Ici_eq_integral_Ioi] at Z

  exact Z

lemma IBound_aux1 (X₀ : ℝ) (X₀pos : X₀ > 0) (k : ℕ) : ∃ C ≥ 1, ∀ X ≥ X₀, Real.log X ^ k ≤ C * X := by

  have ⟨M, hM⟩ := Filter.eventually_atTop.mp (isLittleO_log_rpow_rpow_atTop k zero_lt_one).eventuallyLE

  let f := fun X ↦ Real.log X ^ k / X
  have f_cont : ContinuousOn (fun X : ℝ ↦ Real.log X ^ k / X) (Set.Icc X₀ M) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.pow ?_ k
      refine ContinuousOn.log ?_ ?_
      · exact continuousOn_id' (Set.Icc X₀ M)
      · intro x hx
        have hx0 : X₀ ≤ x := hx.1
        have hxne : x ≠ 0 := by linarith
        exact hxne
    · exact continuousOn_id' (Set.Icc X₀ M)
    · intro x hx
      have hx0 : X₀ ≤ x := hx.1
      have hxne : x ≠ 0 := by linarith
      exact hxne
  have ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn f_cont
  use max C₁ 1, le_max_right C₁ 1
  intro X hX
  have Xpos : X > 0 := lt_of_lt_of_le X₀pos hX
  by_cases hXM : X ≤ M
  · rw[← div_le_iff₀ Xpos]
    calc
      f X ≤ ‖f X‖ := le_norm_self _
      _ ≤ C₁ := hC₁ X ⟨hX, hXM⟩
      _ ≤ max C₁ 1 := le_max_left C₁ 1
  · calc
      Real.log X ^ k ≤ ‖Real.log X ^ k‖ := le_norm_self _
      _ ≤ ‖X ^ 1‖ := by exact_mod_cast hM X (by linarith[hXM])
      _ = 1 * X := by
        rw[pow_one, one_mul]
        exact Real.norm_of_nonneg (le_of_lt Xpos)
      _ ≤ max C₁ 1 * X := by
        rw[mul_le_mul_iff_left₀ Xpos]
        exact le_max_right C₁ 1

theorem I1Bound
    {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2) (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Set.Ioi 0, SmoothingF x / x = 1) :
    ∃ C > 0, ∀(ε : ℝ) (_ : 0 < ε)
    (_ : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (_ : 3 < T),
    ‖I₁ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T) := by

  obtain ⟨M, ⟨M_is_pos, M_bounds_mellin_hard⟩⟩ :=
    MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF

  have G0 : ∃K > 0, ∀(t σ : ℝ), 1 < σ → σ < 2 → ‖(deriv riemannZeta) (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)‖ ≤ K * (σ - 1)⁻¹ := by
    let ⟨K', ⟨K'_pos, K'_bounds_zeta⟩⟩ := strongPnt_triv_bound_zeta
    use (2 * (K' + 1))
    use (by positivity)
    intro t σ cond cond2

    have T0 : 0 < K' + 1 := by positivity
    have T1 : 1 ≤ (σ - 1)⁻¹ := by
      have U : σ - 1 ≤ 1 := by linarith
      have U1 := (inv_le_inv₀ (by positivity) (by exact sub_pos.mpr cond)).mpr U
      simp_all only [one_div, ne_eq, Set.mem_Icc, mul_inv_rev, ge_iff_le, Complex.norm_div,
  norm_neg, tsub_le_iff_right, inv_one]

    have T : (K' + 1) * 1 ≤ (K' + 1) * (σ - 1)⁻¹ :=
      by
        exact (mul_le_mul_iff_right₀ T0).mpr T1
    have T2 : (K' + 1) ≤ (K' + 1) * (σ - 1)⁻¹ := by
      simp_all only [one_div, ne_eq, Set.mem_Icc, mul_inv_rev, ge_iff_le, Complex.norm_div,
  norm_neg, mul_one, le_mul_iff_one_le_right]

    have U := calc
      ‖(deriv riemannZeta) (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)‖ = ‖-(deriv riemannZeta) (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)‖ := by
        rw [← norm_neg _, mul_comm, neg_div' _ _]
      _ ≤ (σ - 1)⁻¹ + K' := K'_bounds_zeta σ t cond
      _ ≤ (σ - 1)⁻¹ + (K' + 1) := by aesop
      _ ≤ (K' + 1) * (σ - 1)⁻¹ + (K' + 1) := by aesop
      _ ≤ (K' + 1) * (σ - 1)⁻¹ + (K' + 1) * (σ - 1)⁻¹ := by linarith
      _ = 2 * (K' + 1) * (σ - 1)⁻¹ := by
        ring_nf

    exact U

  obtain ⟨K, ⟨K_is_pos, K_bounds_zeta_at_any_t'⟩⟩ := G0

  have C_final_pos : |Real.pi|⁻¹ * 2⁻¹ * (Real.exp 1 * K * M) > 0 := by
    have hpi : 0 < |Real.pi| := abs_pos.mpr (ne_of_gt Real.pi_pos)
    exact mul_pos (mul_pos (inv_pos.mpr hpi) (by norm_num))
      (mul_pos (mul_pos (Real.exp_pos 1) K_is_pos) M_is_pos)

  use (|Real.pi|⁻¹ * 2⁻¹ * (Real.exp 1 * K * M))
  use C_final_pos

  intro eps eps_pos eps_less_one X X_large T T_large

  let pts_re : ℝ := 1 + (Real.log X)⁻¹
  let pts (t : ℝ) : ℂ := (pts_re : ℂ) + (t : ℂ) * Complex.I

  have pts_re_triv (t : ℝ) : (pts t).re = pts_re := by
    change ((pts_re : ℂ) + (t : ℂ) * Complex.I).re = pts_re
    simp [Complex.add_re, Complex.mul_re]

  have hXpos : 0 < X := by linarith
  have hlogX : 1 < Real.log X :=
    (Real.lt_log_iff_exp_lt hXpos).mpr (Real.exp_one_lt_three.trans X_large)

  have pts_re_ge_one : 1 < pts_re :=
    lt_add_of_pos_right 1 (inv_pos.mpr (zero_lt_one.trans hlogX))

  have pts_re_le_one : pts_re < 2 := by
    have hinv : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlogX
    dsimp only [pts_re]
    linarith only [hinv]

  have inve : (pts_re - 1)⁻¹ = Real.log X := by
    unfold pts_re
    simp_all only [one_div, ne_eq, Set.mem_Icc, mul_inv_rev, gt_iff_lt,
      Complex.norm_div, add_sub_cancel_left, inv_inv]

  have K_bounds_zeta_at_any_t : ∀(t : ℝ), ‖(deriv riemannZeta) (pts t) / riemannZeta (pts t)‖ ≤ K * Real.log X := by
    intro t
    rw [←inve]
    exact K_bounds_zeta_at_any_t' t pts_re pts_re_ge_one pts_re_le_one

  have pts_re_pos : pts_re > 0 := by
    unfold pts_re
    positivity

  have triv_pts_lo_bound : ∀(t : ℝ), pts_re ≤ (pts t).re := by
    intro t
    unfold pts_re
    exact Eq.ge (pts_re_triv t)

  have triv_pts_up_bound (t : ℝ) : (pts t).re ≤ 2 := by
    rw [pts_re_triv t]
    exact pts_re_le_one.le

  have pts_re_ge_1 : pts_re > 1 := by
    unfold pts_re
    exact pts_re_ge_one

  have X_pos_triv : 0 < X := by positivity

  let f := fun (t : ℝ) ↦ SmoothedChebyshevIntegrand SmoothingF eps X (pts t)

  have G : ∀(t : ℝ), ‖f t‖ ≤ (K * M) * Real.log X * (eps * ‖pts t‖^2)⁻¹ * X^pts_re := by

    intro t

    let M_bounds_mellin_easy := fun (t : ℝ) ↦ M_bounds_mellin_hard pts_re pts_re_pos (pts t) (triv_pts_lo_bound t) (triv_pts_up_bound t) eps eps_pos eps_less_one

    let zeta_part := (fun (t : ℝ) ↦ -(deriv riemannZeta) (pts t) / riemannZeta (pts t))
    let mellin_part := (fun (t : ℝ) ↦ MellinTransform (fun x ↦ ↑(Smooth1 SmoothingF eps x)) (pts t))
    let X_part := (fun (t : ℝ) ↦ (↑X : ℂ) ^ (pts t))

    let g := fun (t : ℝ) ↦ (zeta_part t) * (mellin_part t) * (X_part t)

    have X_part_eq : ∀(t : ℝ), ‖X_part t‖ = X^pts_re := by
      intro t
      have U := Complex.norm_cpow_eq_rpow_re_of_pos (X_pos_triv) (pts t)
      rw [pts_re_triv t] at U
      exact U

    have X_part_bound : ∀(t : ℝ), ‖X_part t‖ ≤ X^pts_re := by
      intro t
      rw [←X_part_eq]

    have mellin_bound : ∀(t : ℝ), ‖mellin_part t‖ ≤ M * (eps * ‖pts t‖ ^ 2)⁻¹ := by
      intro t
      exact M_bounds_mellin_easy t

    have X_part_and_mellin_bound : ∀(t : ℝ),‖mellin_part t * X_part t‖ ≤ M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re := by
      intro t
      exact norm_mul_le_of_le (mellin_bound t) (X_part_bound t)

    have T2 : ∀(t : ℝ), ‖zeta_part t‖ = ‖(deriv riemannZeta) (pts t) / riemannZeta (pts t)‖ := by
      intro t
      unfold zeta_part
      simp only [Complex.norm_div, norm_neg]

    have zeta_bound : ∀(t : ℝ), ‖zeta_part t‖ ≤ K * Real.log X := by
      intro t
      unfold zeta_part
      rw [T2]
      exact K_bounds_zeta_at_any_t t

    have g_bound : ∀(t : ℝ), ‖zeta_part t * (mellin_part t * X_part t)‖ ≤ (K * Real.log X) * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re) := by
      intro t
      exact norm_mul_le_of_le (zeta_bound t) (X_part_and_mellin_bound t)

    have T1 : f = g := by rfl

    have final_bound_pointwise : ‖f t‖ ≤ K * Real.log X * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re) := by
      rw [T1]
      unfold g
      rw [mul_assoc]
      exact g_bound t

    have trivialize : K * Real.log X * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re) = (K * M) * Real.log X * (eps * ‖pts t‖^2)⁻¹ * X^pts_re := by
            ring_nf

    rw [trivialize] at final_bound_pointwise
    exact final_bound_pointwise

  have σ₀_gt : 1 < pts_re := by exact pts_re_ge_1
  have σ₀_le_2 : pts_re ≤ 2 := by
    unfold pts_re

    exact
      Preorder.le_trans (1 + (Real.log X)⁻¹) (pts (SmoothingF (SmoothingF M))).re 2
        (triv_pts_lo_bound (SmoothingF (SmoothingF M))) (triv_pts_up_bound (SmoothingF (SmoothingF M)))

  have f_integrable := SmoothedChebyshevPull1_aux_integrable eps_pos eps_less_one X_large σ₀_gt σ₀_le_2 suppSmoothingF SmoothingFnonneg mass_one ContDiffSmoothingF

  have S : X ^ pts_re = Real.exp 1 * X := by
    have hXne : X ≠ 1 := by linarith
    change X ^ (1 + (Real.log X)⁻¹) = Real.exp 1 * X
    rw [Real.rpow_add hXpos, Real.rpow_one, Real.rpow_inv_log hXpos hXne, mul_comm]

  let C : ℝ := (K * M) * Real.log X * X ^ pts_re * eps⁻¹
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg K_is_pos.le M_is_pos.le)
          (zero_lt_one.trans hlogX).le)
        (Real.rpow_nonneg hXpos.le _))
      (inv_nonneg.mpr eps_pos.le)
  let kernel (t : ℝ) : ℝ := (‖pts t‖ ^ 2)⁻¹
  have hg (t : ℝ) : ‖f t‖ ≤ C * kernel t := by
    convert G t using 1
    dsimp only [C, kernel]
    ring
  have hkInt : MeasureTheory.Integrable kernel := by
    exact poisson_kernel_integrable pts_re (ne_of_gt pts_re_pos)
  have hmajorInt : MeasureTheory.Integrable
      (fun t : ℝ => C * kernel t) (MeasureTheory.volume.restrict (Set.Iic (-T))) :=
    (hkInt.const_mul C).restrict
  have hfInt : MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Iic (-T))) :=
    f_integrable.restrict
  have hkBound : (∫ t in Set.Iic (-T), kernel t) ≤ T⁻¹ :=
    integral_evaluation pts_re T T_large
  have hTail : ‖∫ t in Set.Iic (-T), f t‖ ≤ C * T⁻¹ := by
    calc
      ‖∫ t in Set.Iic (-T), f t‖ ≤ ∫ t in Set.Iic (-T), ‖f t‖ :=
        MeasureTheory.norm_integral_le_integral_norm f
      _ ≤ ∫ t in Set.Iic (-T), C * kernel t :=
        MeasureTheory.integral_mono hfInt.norm hmajorInt hg
      _ = C * ∫ t in Set.Iic (-T), kernel t :=
        MeasureTheory.integral_const_mul C kernel
      _ ≤ C * T⁻¹ := mul_le_mul_of_nonneg_left hkBound hC
  have hcast : (pts_re : ℂ) = 1 + (Real.log X)⁻¹ := by
    unfold pts_re
    push_cast
    rfl
  have hI : I₁ SmoothingF eps X T =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ t : ℝ in Set.Iic (-T), f t) := by
    unfold I₁ f pts
    rw [hcast]
  have hnorm : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ =
      |Real.pi|⁻¹ * 2⁻¹ := by
    rw [norm_div, norm_mul, norm_mul, norm_one, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, one_div, mul_inv_rev]
  rw [hI, norm_mul, norm_mul, hnorm, Complex.norm_I, one_mul]
  have hc' : 0 ≤ |Real.pi|⁻¹ * 2⁻¹ := by positivity
  calc
    _ ≤ (|Real.pi|⁻¹ * 2⁻¹) * (C * T⁻¹) := mul_le_mul_of_nonneg_left hTail hc'
    _ = _ := by
      dsimp only [C]
      rw [S, div_eq_mul_inv, mul_inv_rev]
      ring

end Erdos970
