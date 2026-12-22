import Mathlib

open MeasureTheory
theorem Conjectures.Bsd.ClosureSupbsdLocalize : (by classical exact ∀ {Ω Z Y : Type*} [MeasurableSpace Ω] [MetricSpace Z] [MetricSpace Y] [MeasurableSpace Z] [MeasurableSpace Y] [BorelSpace Z] [BorelSpace Y] [SecondCountableTopology Z] [SecondCountableTopology Y] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ] {z : Ω → Z} {y : Ω → Y}, (Measurable z ∧ ∃ K : Set Z, IsCompact K ∧ ∀ ω, z ω ∈ K) → (Measurable y ∧ ∃ K : Set Y, IsCompact K ∧ ∀ ω, y ω ∈ K) → ∀ (F : Z × Y → ℝ), Continuous F → (∀ a (E : Set Z), MeasurableSet E → 0 ≤ ∫ ω in z ⁻¹' E, F (a, y ω) ∂μ) → ∀ {E : Set Z}, MeasurableSet E → 0 ≤ ∫ ω in z ⁻¹' E, F (z ω, y ω) ∂μ) := by
  classical
  intro Ω Z Y _ _ _ _ _ _ _ _ _ μ _ z y hz hy F hf h E hE
  obtain ⟨mz,K,hK,hz⟩ := hz
  obtain ⟨my,L,hL,hy⟩ := hy
  obtain ⟨C,hC⟩ := (hK.prod hL).exists_bound_of_continuousOn hf.continuousOn
  have hi : Integrable (fun ω => F (z ω,y ω)) μ :=
    Integrable.of_bound (hf.measurable.comp (mz.prodMk my)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _ ⟨hz ω,hy ω⟩)
  have hi' (a : Z) (ha : a ∈ K) : Integrable (fun ω => F (a,y ω)) μ :=
    Integrable.of_bound (hf.measurable.comp (measurable_const.prodMk my)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _ ⟨ha,hy ω⟩)
  have estimate (ε : ℝ) (he : 0 < ε) :
      0 ≤ (∫ ω in z ⁻¹' E, F (z ω,y ω) ∂μ) + (μ.restrict (z ⁻¹' E)).real Set.univ * ε := by
    obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
      ((hK.prod hL).uniformContinuousOn_of_continuous hf.continuousOn) ε he
    obtain ⟨t,ht,hfin,hcov⟩ := hK.finite_cover_balls hd
    let g := fun ω => F (z ω,y ω) + ε
    have ig : Integrable g μ := hi.add (integrable_const ε)
    have aux (s : Finset Z) (hs : ∀ a ∈ s, a ∈ K) (D : Set Z) (mD : MeasurableSet D)
        (cov : ∀ ω, z ω ∈ D → ∃ a ∈ s, z ω ∈ Metric.ball a δ) :
        0 ≤ ∫ ω in z ⁻¹' D, g ω ∂μ := by
      induction s using Finset.induction_on generalizing D with
      | empty =>
        have ee : z ⁻¹' D = ∅ := by
          ext ω
          simp only [Set.mem_preimage,Set.notMem_empty,iff_false]
          intro hw
          simpa using cov ω hw
        simp [ee]
      | @insert a s hn ih =>
        have ha := hs a (by simp)
        let V := Metric.ball a δ
        have mv : MeasurableSet V := Metric.isOpen_ball.measurableSet
        have h1 : 0 ≤ ∫ ω in z ⁻¹' (D ∩ V), g ω ∂μ := by
          refine (h a _ (mD.inter mv)).trans (setIntegral_mono_on (hi' a ha).integrableOn
            ig.integrableOn (mz (mD.inter mv)) ?_)
          intro ω hw
          have hw' : dist (z ω) a < δ := hw.2
          have hu' := hu (z ω,y ω) ⟨hz ω,hy ω⟩ (a,y ω) ⟨ha,hy ω⟩
            (by rw [Prod.dist_eq,max_lt_iff];exact ⟨hw',by simpa using hd⟩)
          rw [Real.dist_eq] at hu'
          unfold g
          linarith [(abs_lt.mp hu').1]
        have h2 : 0 ≤ ∫ ω in z ⁻¹' (D \ V), g ω ∂μ := by
          refine ih (fun b hb => hs b (by simp [hb])) _ (mD.diff mv) ?_
          intro ω hw
          obtain ⟨b,hb,hb'⟩ := cov ω hw.1
          exact ⟨b,(Finset.mem_insert.mp hb).resolve_left (by rintro rfl;exact hw.2 hb'),hb'⟩
        have eq : z ⁻¹' D = z ⁻¹' (D ∩ V) ∪ z ⁻¹' (D \ V) := by
          ext ω
          simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_diff]
          tauto
        have dis : Disjoint (z ⁻¹' (D ∩ V)) (z ⁻¹' (D \ V)) :=
          Set.disjoint_left.mpr fun _ p q => q.2 p.2
        rw [eq,setIntegral_union dis (mz (mD.diff mv)) ig.integrableOn ig.integrableOn]
        exact add_nonneg h1 h2
    have h0 := aux hfin.toFinset (fun a ha => ht (hfin.mem_toFinset.mp ha)) E hE (by
      intro ω _
      obtain ⟨a,ha,hd'⟩ := Set.mem_iUnion₂.mp (hcov (hz ω))
      exact ⟨a,hfin.mem_toFinset.mpr ha,hd'⟩)
    unfold g at h0
    rw [integral_add hi.integrableOn (integrable_const ε),integral_const,smul_eq_mul] at h0
    exact h0
  let A := (μ.restrict (z ⁻¹' E)).real Set.univ
  let B := (∫ ω in z ⁻¹' E, F (z ω,y ω) ∂μ)
  change 0 ≤ B
  by_contra! neg
  have ha : 0 ≤ A := measureReal_nonneg
  let ε := -B / (A+1)
  have he : 0 < ε := div_pos (by linarith) (by linarith)
  have hh : 0 ≤ B + A * ε := estimate ε he
  have eq : ε * (A+1) = -B := div_mul_cancel₀ _ (by linarith : A+1 ≠ 0)
  linarith
