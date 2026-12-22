import Mathlib

theorem Conjectures.Bsd.ClosureTranscendenceUnfoldPeriodize : (by classical exact ∀ {G X E Γ : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X] {μ : MeasureTheory.Measure X} [MeasureTheory.SMulInvariantMeasure G X μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s : Set X} (hs : MeasureTheory.IsFundamentalDomain G s μ) (e : Γ ≃ G) {f : X → E} (hf : MeasureTheory.Integrable f μ), let ν := μ.restrict s; let F x := ∑' γ, f (e γ • x); MeasureTheory.Integrable F ν ∧ (∫ x, F x ∂ν) = ∫ x, f x ∂μ ∧ (∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ ∧ (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ • x)‖))) := by
  classical
  intro G X E Γ _ _ _ _ _ μ _ _ _ _ s hs e f hf
  dsimp only
  have : Countable Γ := e.countable_iff.mpr inferInstance
  let ν : MeasureTheory.Measure X := μ.restrict s
  let F : X → E := fun x => ∑' γ : Γ, f (e γ • x)
  have hterm_int : ∀ γ : Γ, MeasureTheory.Integrable (fun x => f (e γ • x)) ν := fun γ =>
    ((MeasureTheory.measurePreserving_smul (e γ) μ).integrable_comp_of_integrable hf).restrict
  have hterm_aesm : ∀ γ : Γ, MeasureTheory.AEStronglyMeasurable (fun x => f (e γ • x)) ν :=
    fun γ => (hterm_int γ).aestronglyMeasurable
  have hsum_lint :
      (∑' γ : Γ, ∫⁻ x, ‖f (e γ • x)‖ₑ ∂ν) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [e.tsum_eq (fun g : G => ∫⁻ x in s, ‖f (g • x)‖ₑ ∂μ)]
    exact (hs.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)).symm
  have hsum_lt_top : (∑' γ : Γ, ∫⁻ x, ‖f (e γ • x)‖ₑ ∂ν) < ⊤ := by
    rw [hsum_lint]
    exact hf.2
  have hlint_tsum_eq :
      (∫⁻ x, (∑' γ : Γ, ‖f (e γ • x)‖ₑ) ∂ν) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [MeasureTheory.lintegral_tsum (fun γ => (hterm_aesm γ).eNorm), hsum_lint]
  have hle_lint : (∫⁻ x, ‖F x‖ₑ ∂ν) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    calc
      ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, (∑' γ : Γ, ‖f (e γ • x)‖ₑ) ∂ν :=
        MeasureTheory.lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm
      _ = ∫⁻ x, ‖f x‖ₑ ∂μ := hlint_tsum_eq
  have hae_summ : ∀ᵐ x ∂ν, Summable (fun γ : Γ => ‖f (e γ • x)‖) := by
    have htsum_aem : AEMeasurable (fun x => ∑' γ : Γ, ‖f (e γ • x)‖ₑ) ν := by
      simp_rw [tsum_eq_iSup_sum]
      exact AEMeasurable.iSup fun t : Finset Γ =>
        Finset.aemeasurable_fun_sum t fun γ _ => (hterm_aesm γ).eNorm
    have hlt : (∫⁻ x, (∑' γ : Γ, ‖f (e γ • x)‖ₑ) ∂ν) ≠ ⊤ := by
      rw [hlint_tsum_eq]
      exact hf.2.ne
    have hae_lt : ∀ᵐ x ∂ν, (∑' γ : Γ, ‖f (e γ • x)‖ₑ) < ⊤ :=
      MeasureTheory.ae_lt_top' htsum_aem hlt
    filter_upwards [hae_lt] with x hx
    have hs_toReal := ENNReal.summable_toReal hx.ne
    simpa only [toReal_eNorm] using hs_toReal
  have hF_aesm : MeasureTheory.AEStronglyMeasurable F ν := by
    refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset Γ))
      (fun t : Finset Γ => Finset.aestronglyMeasurable_fun_sum t fun γ _ => hterm_aesm γ) ?_
    filter_upwards [hae_summ] with x hx
    exact (hx.of_norm).hasSum
  have hF_int : MeasureTheory.Integrable F ν :=
    ⟨hF_aesm, lt_of_le_of_lt hle_lint hf.2⟩
  have hF_eq : (∫ x, F x ∂ν) = ∫ x, f x ∂μ := by
    rw [MeasureTheory.integral_tsum hterm_aesm hsum_lt_top.ne]
    rw [e.tsum_eq (fun g : G => ∫ x in s, f (g • x) ∂μ)]
    exact (hs.integral_eq_tsum'' f hf).symm
  have hF_norm_le : (∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ := by
    have h1 := MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hF_int
    have h2 := MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hf
    rw [← h1, ← h2] at hle_lint
    exact (ENNReal.ofReal_le_ofReal_iff (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)).mp hle_lint
  exact ⟨hF_int, hF_eq, hF_norm_le, hae_summ⟩
