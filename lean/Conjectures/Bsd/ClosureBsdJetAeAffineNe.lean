import Mathlib

theorem Conjectures.Bsd.ClosureBsdJetAeAffineNe : (by classical exact ∀ {ι : Type*} [Fintype ι] (h : ℝ) (a : ι → ℝ) {c : ℝ} {b : ι → ℝ} (ne : c ≠ 0 ∨ b ≠ 0) (t : ℝ), ∀ᵐ z ∂((MeasureTheory.volume.restrict (Set.Ioc 0 h)).prod (MeasureTheory.Measure.pi fun i => ENNReal.ofReal ((a i)⁻¹) • MeasureTheory.volume.restrict (Set.Ioc 0 (a i)))), c * z.1 + ∑ i, b i * z.2 i ≠ t) := by
  classical
  intro ι _ h a c b ne t
  let C : ENNReal := ∏ i : ι, ENNReal.ofReal ((a i)⁻¹)
  let R : Set (ι → ℝ) := Set.univ.pi fun i => Set.Ioc 0 (a i)
  let μ₁ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 h)
  let μᵢ : ι → MeasureTheory.Measure ℝ := fun i =>
    ENNReal.ofReal ((a i)⁻¹) • MeasureTheory.volume.restrict (Set.Ioc 0 (a i))
  have : ∀ i : ι, MeasureTheory.IsFiniteMeasure (μᵢ i) := fun i =>
    ⟨by
      simp only [μᵢ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let μ₂ : MeasureTheory.Measure (ι → ℝ) := MeasureTheory.Measure.pi μᵢ
  have hμ₂_eq : μ₂ = C • (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)).restrict R := by
    refine MeasureTheory.Measure.pi_eq (μ := μᵢ) ?_
    intro s hs
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply (MeasurableSet.univ_pi hs)]
    have hinter : Set.univ.pi s ∩ R = Set.univ.pi fun i => s i ∩ Set.Ioc 0 (a i) := by
      ext x
      simp [R, forall_and]
    rw [hinter, MeasureTheory.volume_pi_pi]
    simp only [C, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    simp only [μᵢ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply (hs i)]
  let vol : MeasureTheory.Measure (ℝ × (ι → ℝ)) :=
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
      (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ))
  have hprod_eq : μ₁.prod μ₂ = C • vol.restrict (Set.Ioc 0 h ×ˢ R) := by
    rw [hμ₂_eq, MeasureTheory.Measure.prod_smul_right, MeasureTheory.Measure.prod_restrict]
  let L : (ℝ × (ι → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun z => c * z.1 + ∑ i, b i * z.2 i
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ i : ι, b i * (r * x.2 i)) = r * ∑ i : ι, b i * x.2 i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
        rw [hsum]
        ring }
  let S : AffineSubspace ℝ (ℝ × (ι → ℝ)) :=
    (AffineSubspace.mk' t (⊥ : Submodule ℝ ℝ)).comap L.toAffineMap
  have hS_mem : ∀ z : ℝ × (ι → ℝ), z ∈ (S : Set (ℝ × (ι → ℝ))) ↔ c * z.1 + ∑ i, b i * z.2 i = t := by
    intro z
    change L z ∈ AffineSubspace.mk' t (⊥ : Submodule ℝ ℝ) ↔ _
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq]
    rfl
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hall : ∀ z : ℝ × (ι → ℝ), c * z.1 + ∑ i, b i * z.2 i = t := by
      intro z
      rw [← hS_mem z, htop]
      trivial
    have ht0 : t = 0 := by
      have h0 := hall (0, 0)
      simpa using h0.symm
    have hc0 : c = 0 := by
      have h1 := hall (1, 0)
      simpa [ht0] using h1
    have hb0 : b = 0 := by
      ext j
      have hj := hall (0, Pi.single j 1)
      simp [ht0, Pi.single_apply] at hj
      exact hj
    exact ne.elim (fun h => h hc0) (fun h => h hb0)
  have hvol_zero : vol (S : Set _) = 0 :=
    MeasureTheory.Measure.addHaar_affineSubspace vol S hS_ne_top
  rw [MeasureTheory.ae_iff]
  have hset : {z : ℝ × (ι → ℝ) | ¬ c * z.1 + ∑ i, b i * z.2 i ≠ t} = (S : Set _) := by
    ext z
    simp [hS_mem]
  have hres0 : (vol.restrict (Set.Ioc 0 h ×ˢ R)) (S : Set _) = 0 :=
    MeasureTheory.Measure.restrict_le_self.absolutelyContinuous hvol_zero
  rw [hset, hprod_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres0, mul_zero]
