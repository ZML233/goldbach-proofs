import Mathlib

open MeasureTheory Filter Topology
open scoped Pointwise

theorem Conjectures.Bsd.ClosureQuotientSeries : (by classical exact ∀ {G : Type} [AddCommGroup G] [TopologicalSpace G] {H : AddSubgroup G} [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [Countable H] {μ : MeasureTheory.Measure G} [μ.IsAddHaarMeasure] {s : Set G} [CompactSpace (G ⧸ H)] {Γ : Type} [AddCommGroup Γ] (hs : MeasureTheory.IsAddFundamentalDomain H s μ) (hvol : μ s ≠ ⊤) (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i)) (h0 : ∀ x, χ 0 x = 1) (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x) (hn : ∀ i x, ‖χ i x‖ = 1) (hper : ∀ i (g : H), χ i g = 1) (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H) (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1) (f : G → ℂ) (hf : Continuous f) (hp : ∀ (g : H) x, f (g +ᵥ x) = f x) (c : Γ → ℂ) (hsum : Summable c) (coeff : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = c i), ∑' i, c i = (μ.real s : ℂ) * f 0) := by
  classical
  intro G _ _ H _ _ _ _ μ _ s _ Γ _ hs hvol χ hc h0 hadd hn hper hsep hne f hf hp c hsum coeff
  letI : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  haveI : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q : G →+ G ⧸ H := QuotientAddGroup.mk' H
  have hq_cont : Continuous q := continuous_quot_mk
  have hq_quot : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  have hq_meas : Measurable q := hq_cont.measurable
  -- Helper: descend H-periodic continuous function to C(G ⧸ H, ℂ)
  have lift_per : ∀ (g : G → ℂ), Continuous g → (∀ (h : H) (x : G), g (h + x) = g x) →
      ∃ F : C(G ⧸ H, ℂ), ∀ x : G, F (q x) = g x := by
    intro g hg hgp
    have hwd : ∀ x y : G, (QuotientAddGroup.leftRel H) x y → g x = g y := by
      intro x y hxy
      have hmem : -x + y ∈ H := QuotientAddGroup.leftRel_apply.mp hxy
      have heq : (⟨-x + y, hmem⟩ : H) + x = y := by
        change (-x + y) + x = y; abel
      rw [← heq, hgp]
    let funQ : G ⧸ H → ℂ := Quotient.lift g hwd
    have hcontQ : Continuous funQ := by
      rw [hq_quot.continuous_iff]
      exact hg
    exact ⟨⟨funQ, hcontQ⟩, fun _ => rfl⟩
  -- Descend f and χ i
  obtain ⟨F, hF⟩ := lift_per f hf (fun g x => hp g x)
  have hP_ex : ∀ i : Γ, ∃ Pi : C(G ⧸ H, ℂ), ∀ x : G, Pi (q x) = χ i x := by
    intro i
    refine lift_per (χ i) (hc i) fun g x => ?_
    rw [AddChar.map_add_eq_mul, hper i g, one_mul]
  let P : Γ → C(G ⧸ H, ℂ) := fun i => Classical.choose (hP_ex i)
  have hP : ∀ i x, P i (q x) = χ i x := fun i => Classical.choose_spec (hP_ex i)
  have hP0 : P 0 = 1 := by
    ext y; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    change P 0 (q x) = 1; rw [hP 0 x, h0 x]
  have hPadd : ∀ i j, P (i + j) = P i * P j := by
    intro i j; ext y; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    change P (i + j) (q x) = P i (q x) * P j (q x)
    rw [hP, hP, hP, hadd]
  have hPstar : ∀ i, star (P i) = P (-i) := by
    intro i; ext y; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    change star (P i (q x)) = P (-i) (q x)
    rw [hP, hP]
    have hmul : χ i x * χ (-i) x = 1 := by rw [← hadd, add_neg_cancel, h0]
    have hconj : star (χ i x) * χ i x = 1 := by
      rw [Complex.star_def, Complex.conj_mul']
      have h1 : ‖χ i x‖ = 1 := hn i x
      simp [h1]
    have hne0 : χ i x ≠ 0 := by intro hz; rw [hz, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_right_cancel₀ hne0 (by rw [hconj, mul_comm, hmul])
  have hPnorm : ∀ i, ‖P i‖ ≤ 1 := by
    intro i
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro y; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    change ‖P i (q x)‖ ≤ 1; rw [hP, hn]
  -- Quotient measure ν = (μ.restrict s).map q
  let ν : Measure (G ⧸ H) := (μ.restrict s).map q
  have hν_univ : ν Set.univ = μ s := by
    simp [ν, Measure.map_apply hq_meas MeasurableSet.univ, Measure.restrict_apply_univ]
  haveI hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact lt_top_iff_ne_top.mpr hvol⟩
  have hν_real_univ : ν.real Set.univ = μ.real s := by
    simp [Measure.real, hν_univ]
  -- Integral over ν equals integral over s
  have hint_ν : ∀ (φ : C(G ⧸ H, ℂ)), (∫ y, φ y ∂ν) = ∫ x in s, φ (q x) ∂μ := by
    intro φ
    exact integral_map hq_meas.aemeasurable φ.continuous.aestronglyMeasurable
  -- Translation invariance of ν on continuous functions
  have hν_trans : ∀ (φ : C(G ⧸ H, ℂ)) (a : G), (∫ y, φ (y + q a) ∂ν) = ∫ y, φ y ∂ν := by
    intro φ a
    let φa : C(G ⧸ H, ℂ) := ⟨fun y => φ (y + q a), φ.continuous.comp (continuous_id.add continuous_const)⟩
    change (∫ y, φa y ∂ν) = ∫ y, φ y ∂ν
    rw [hint_ν φa, hint_ν φ]
    have heq : (fun x : G => φa (q x)) = fun x : G => φ (q (x + a)) := by
      ext x; simp [φa, map_add]
    rw [heq]
    -- Use IsAddFundamentalDomain invariance under right translation
    have hper_φ : ∀ (g : H) (x : G), φ (q (g +ᵥ x)) = φ (q x) := by
      intro g x
      have h1 : q (g +ᵥ x) = q x := by
        change q ((g : G) + x) = q x
        rw [map_add]
        have hg0 : q (g : G) = 0 := (QuotientAddGroup.eq_zero_iff (g : G)).mpr g.2
        rw [hg0, zero_add]
      rw [h1]
    have hcomp : (∫ x in s, φ (q (x + a)) ∂μ) = ∫ x in a +ᵥ s, φ (q x) ∂μ := by
      have hmp := measurePreserving_add_left μ a
      have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft a) (fun x => φ (q x)) (a +ᵥ s)
      have hpre : (a + ·) ⁻¹' (a +ᵥ s) = s := by
        ext x; simp [Set.mem_vadd_set]
      rw [hpre] at h1
      simpa [add_comm] using h1
    have hs_shift' : IsAddFundamentalDomain H (a +ᵥ s) μ := hs.vadd_of_comm a
    rw [hcomp]
    exact hs_shift'.setIntegral_eq hs (fun g x => hper_φ g x)
  -- Character orthogonality
  have horth : ∀ i : Γ, (∫ y, P i y ∂ν) = if i = 0 then (μ.real s : ℂ) else 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, hP0, ContinuousMap.one_apply, integral_const, hν_real_univ,
        Complex.real_smul, mul_one]
    · simp only [hi, ↓reduceIte]
      obtain ⟨a, ha⟩ := hne i hi
      have h1 := hν_trans (P i) a
      have h2 : (∫ y, P i (y + q a) ∂ν) = χ i a * ∫ y, P i y ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
        change P i (q x + q a) = χ i a * P i (q x)
        rw [← map_add, hP, hP, AddChar.map_add_eq_mul, mul_comm]
      rw [h2] at h1
      have h3 : (χ i a - 1) * (∫ y, P i y ∂ν) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr ha)
  -- Define Fourier sum G_sum in C(G ⧸ H, ℂ)
  have hsum_C : Summable (fun i : Γ => c i • P i) := by
    refine Summable.of_norm_bounded (g := fun i => ‖c i‖) hsum.norm fun i => ?_
    rw [norm_smul]
    calc ‖c i‖ * ‖P i‖ ≤ ‖c i‖ * 1 := mul_le_mul_of_nonneg_left (hPnorm i) (norm_nonneg _)
      _ = ‖c i‖ := mul_one _
  let G_sum : C(G ⧸ H, ℂ) := ∑' i : Γ, c i • P i
  let D : C(G ⧸ H, ℂ) := (μ.real s : ℂ) • F - G_sum
  -- D is orthogonal to every P (-k)
  have hD_orth : ∀ k : Γ, (∫ y, D y * P (-k) y ∂ν) = 0 := by
    intro k
    have hD_eq : (∫ y, D y * P (-k) y ∂ν) =
        (μ.real s : ℂ) * (∫ y, F y * P (-k) y ∂ν) - ∫ y, G_sum y * P (-k) y ∂ν := by
      have h1 : Integrable (fun y => ((μ.real s : ℂ) * F y) * P (-k) y) ν :=
        ((F.continuous.const_mul _).mul (P (-k)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun y => G_sum y * P (-k) y) ν :=
        (G_sum.continuous.mul (P (-k)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub : (fun y => D y * P (-k) y) =
          fun y => ((μ.real s : ℂ) * F y) * P (-k) y - G_sum y * P (-k) y := by
        ext y; simp [D, sub_mul, mul_assoc]
      rw [hsub, integral_sub h1 h2]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => by ring)
    have hF_int : (∫ y, F y * P (-k) y ∂ν) = c k := by
      have h1 := hint_ν (F * P (-k))
      simpa [hF, hP, coeff k] using h1
    have hG_int : (∫ y, G_sum y * P (-k) y ∂ν) = (μ.real s : ℂ) * c k := by
      let L : C(G ⧸ H, ℂ) →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun φ => ∫ y, φ y * P (-k) y ∂ν
            map_add' := fun φ₁ φ₂ => by
              have hi1 : Integrable (fun y => φ₁ y * P (-k) y) ν :=
                (φ₁.continuous.mul (P (-k)).continuous).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
              have hi2 : Integrable (fun y => φ₂ y * P (-k) y) ν :=
                (φ₂.continuous.mul (P (-k)).continuous).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
              simpa [ContinuousMap.add_apply, add_mul] using integral_add hi1 hi2
            map_smul' := fun a φ => by
              simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                mul_assoc, integral_const_mul] }
          (ν.real Set.univ)
          (fun φ => by
            calc ‖∫ y, φ y * P (-k) y ∂ν‖
                ≤ ∫ y, ‖φ y * P (-k) y‖ ∂ν := norm_integral_le_integral_norm _
              _ ≤ ∫ _y, ‖φ‖ ∂ν := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                    (integrable_const _) (ae_of_all _ fun y => ?_)
                  dsimp only
                  rw [norm_mul]
                  calc ‖φ y‖ * ‖P (-k) y‖ ≤ ‖φ‖ * 1 :=
                        mul_le_mul (ContinuousMap.norm_coe_le_norm φ y)
                          ((ContinuousMap.norm_coe_le_norm (P (-k)) y).trans (hPnorm (-k)))
                          (norm_nonneg _) (norm_nonneg _)
                    _ = ‖φ‖ := mul_one _
              _ = ν.real Set.univ * ‖φ‖ := by rw [integral_const, smul_eq_mul])
      have hmap : L G_sum = ∑' i : Γ, L (c i • P i) :=
        (L.hasSum hsum_C.hasSum).tsum_eq.symm
      change L G_sum = (μ.real s : ℂ) * c k
      rw [hmap]
      have hterm : ∀ i : Γ, L (c i • P i) = if i = k then (μ.real s : ℂ) * c k else 0 := by
        intro i
        change (∫ y, (c i * P i y) * P (-k) y ∂ν) = _
        have heq : (fun y => (c i * P i y) * P (-k) y) = fun y => c i * P (i + -k) y := by
          ext y
          rw [hPadd i (-k)]
          simp [mul_assoc]
        rw [heq, integral_const_mul, horth (i + -k)]
        by_cases hik : i = k
        · subst hik; simp [mul_comm]
        · have hne0 : i + -k ≠ 0 := by
            intro h0; exact hik (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0))
          simp [hik, hne0]
      simp_rw [hterm]
      rw [tsum_ite_eq]
    rw [hD_eq, hF_int, hG_int, sub_self]
  -- Stone-Weierstrass: StarSubalgebra generated by range P is dense in C(G ⧸ H, ℂ)
  let B : Subalgebra ℂ C(G ⧸ H, ℂ) := Algebra.adjoin ℂ (Set.range P)
  let A : StarSubalgebra ℂ C(G ⧸ H, ℂ) :=
    { toSubalgebra := B
      star_mem' := by
        intro φ hφ
        change φ ∈ Algebra.adjoin ℂ (Set.range P) at hφ
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hφ
        · rintro _ ⟨i, rfl⟩
          rw [hPstar i]
          exact Algebra.subset_adjoin ⟨-i, rfl⟩
        · intro r
          have hsr : star (algebraMap ℂ C(G ⧸ H, ℂ) r) = algebraMap ℂ C(G ⧸ H, ℂ) (star r) := by
            ext y; simp
          rw [hsr]
          exact B.algebraMap_mem _
        · intro a b _ _ ha hb
          rw [star_add]
          exact ((⟨_, ha⟩ : B) + ⟨_, hb⟩).2
        · intro a b _ _ ha hb
          rw [star_mul]
          exact B.mul_mem hb ha }
  have hA_sep : A.SeparatesPoints := by
    intro y₁ y₂ hne_y
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective y₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective y₂
    have hnotH : -x₁ + x₂ ∉ H := fun h =>
      hne_y (QuotientAddGroup.eq.mpr h)
    have hex : ∃ i : Γ, χ i (-x₁ + x₂) ≠ 1 := by
      by_contra hall; push Not at hall; exact hnotH (hsep _ hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨P i, ⟨P i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, ?_⟩
    intro heq
    change P i (q x₁) = P i (q x₂) at heq
    rw [hP, hP] at heq
    have h1 : χ i (-x₁ + x₂) = 1 := by
      rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, ← heq, inv_mul_cancel₀]
      intro hz; have := hn i x₁; rw [hz, norm_zero] at this; norm_num at this
    exact hi h1
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  -- Linear functional φ ↦ ∫ y, D y * φ y ∂ν vanishes on A, hence on all C(G ⧸ H, ℂ)
  let Λ : C(G ⧸ H, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun φ => ∫ y, D y * φ y ∂ν
        map_add' := fun φ₁ φ₂ => by
          have hi1 : Integrable (fun y => D y * φ₁ y) ν :=
            (D.continuous.mul φ₁.continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun y => D y * φ₂ y) ν :=
            (D.continuous.mul φ₂.continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          simpa [ContinuousMap.add_apply, mul_add] using integral_add hi1 hi2
        map_smul' := fun a φ => by
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y => by ring) }
      (ν.real Set.univ * ‖D‖)
      (fun φ => by
        calc ‖∫ y, D y * φ y ∂ν‖
            ≤ ∫ y, ‖D y * φ y‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _y, ‖D‖ * ‖φ‖ ∂ν := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun y => ?_)
              dsimp only
              rw [norm_mul]
              exact mul_le_mul (ContinuousMap.norm_coe_le_norm D y)
                (ContinuousMap.norm_coe_le_norm φ y) (norm_nonneg _) (norm_nonneg _)
          _ = ν.real Set.univ * ‖D‖ * ‖φ‖ := by rw [integral_const, smul_eq_mul, mul_assoc])
  have hΛ_zero_A : ∀ φ ∈ A, Λ φ = 0 := by
    intro φ hφ
    have hP_closed : ∀ i : Γ, Λ (P i) = 0 := fun i => by
      have h1 := hD_orth (-i)
      simpa [Λ] using h1
    have hφS : φ ∈ Submodule.span ℂ (Set.range P) := by
      change φ ∈ Algebra.adjoin ℂ (Set.range P) at hφ
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
      · intro r
        rw [Algebra.algebraMap_eq_smul_one, ← hP0]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
      · intro a b _ _ ha hb
        exact ((⟨a, ha⟩ : Submodule.span ℂ (Set.range P)) + ⟨b, hb⟩).2
      · intro a b _ _ ha hb
        refine Submodule.span_induction (p := fun x _ => x * b ∈ Submodule.span ℂ (Set.range P))
          ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨i, rfl⟩
          refine Submodule.span_induction (p := fun y _ => P i * y ∈ Submodule.span ℂ (Set.range P))
            ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨j, rfl⟩
            rw [← hPadd i j]; exact Submodule.subset_span ⟨i + j, rfl⟩
          · simp
          · intro x y _ _ hx hy; rw [mul_add]; exact ((⟨_, hx⟩ : Submodule.span ℂ (Set.range P)) + ⟨_, hy⟩).2
          · intro r x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
        · simp
        · intro x y _ _ hx hy; rw [add_mul]; exact ((⟨_, hx⟩ : Submodule.span ℂ (Set.range P)) + ⟨_, hy⟩).2
        · intro r x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
    refine Submodule.span_induction (p := fun x _ => Λ x = 0) ?_ ?_ ?_ ?_ hφS
    · rintro _ ⟨i, rfl⟩; exact hP_closed i
    · exact map_zero Λ
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [map_smul, hx, smul_zero]
  have hΛ_zero : ∀ φ : C(G ⧸ H, ℂ), Λ φ = 0 := by
    intro φ
    have hcl : (A : Set C(G ⧸ H, ℂ)) ⊆ {ψ | Λ ψ = 0} := fun ψ hψ => hΛ_zero_A ψ hψ
    have hclosed : IsClosed {ψ : C(G ⧸ H, ℂ) | Λ ψ = 0} := isClosed_eq Λ.continuous continuous_const
    have hmem : φ ∈ closure (A : Set C(G ⧸ H, ℂ)) := by
      have : φ ∈ (A.topologicalClosure : Set C(G ⧸ H, ℂ)) := by rw [hA_dense]; trivial
      exact this
    exact closure_minimal hcl hclosed hmem
  -- Apply to star D: ∫ ‖D y‖^2 ∂ν = 0
  have hD_sq_int : (∫ y, ‖D y‖ ^ 2 ∂ν) = 0 := by
    have h1 := hΛ_zero (star D)
    have h2 : (∫ y, ((‖D y‖ ^ 2 : ℝ) : ℂ) ∂ν) = 0 := by
      have heq : (fun y => ((‖D y‖ ^ 2 : ℝ) : ℂ)) = fun y => D y * (star D) y := by
        ext y
        simp only [ContinuousMap.coe_star, Pi.star_apply, Complex.star_def, Complex.mul_conj']
        push_cast; rfl
      rw [heq]; exact h1
    rw [integral_complex_ofReal (f := fun y => ‖D y‖ ^ 2)] at h2
    exact Complex.ofReal_eq_zero.mp h2
  -- ν is strictly positive on nonempty open sets
  have hν_pos : ∀ U : Set (G ⧸ H), IsOpen U → U.Nonempty → 0 < ν U := by
    intro U hU hUne
    by_contra hle
    have h0 : ν U = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hle)
    have hsU : μ (s ∩ q ⁻¹' U) = 0 := by
      rw [Measure.map_apply hq_meas hU.measurableSet, Measure.restrict_apply (hU.preimage hq_cont).measurableSet] at h0
      rwa [Set.inter_comm] at h0
    have hall_zero : ∀ g : H, μ ((g +ᵥ s) ∩ q ⁻¹' U) = 0 := by
      intro g
      have hinv : g +ᵥ (q ⁻¹' U) = q ⁻¹' U := by
        ext x
        simp only [Set.mem_vadd_set, Set.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have h1 : q (g +ᵥ y) = q y := by
            have hg0 : q (g : G) = 0 := (QuotientAddGroup.eq_zero_iff (g : G)).mpr g.2
            change q ((g : G) + y) = q y
            rw [map_add, hg0, zero_add]
          rwa [h1]
        · intro hx
          refine ⟨(-g) +ᵥ x, ?_, by simp⟩
          have h1 : q ((-g) +ᵥ x) = q x := by
            have hg0 : q (-(g : G)) = 0 := (QuotientAddGroup.eq_zero_iff (-(g : G))).mpr (H.neg_mem g.2)
            change q (-(g : G) + x) = q x
            rw [map_add, hg0, zero_add]
          rwa [h1]
      rw [← hinv, ← Set.vadd_set_inter, measure_vadd]
      exact hsU
    have hcov : μ (q ⁻¹' U) = 0 := by
      have h1 : (q ⁻¹' U) =ᵐ[μ] (⋃ g : H, (g +ᵥ s) ∩ q ⁻¹' U) := by
        filter_upwards [hs.ae_covers] with x hx
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hxu; obtain ⟨g, hg⟩ := hx; refine ⟨-g, ?_, hxu⟩; exact ⟨g +ᵥ x, hg, by simp⟩
        · rintro ⟨_, _, hxu⟩; exact hxu
      rw [measure_congr h1, measure_iUnion_null hall_zero]
    have hqU_ne : (q ⁻¹' U).Nonempty := by
      obtain ⟨y, hy⟩ := hUne
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨x, hy⟩
    exact (ne_of_gt ((hU.preimage hq_cont).measure_pos μ hqU_ne)) hcov
  -- Therefore D y = 0 for all y
  have hD0 : D (q 0) = 0 := by
    by_contra hne0
    let U : Set (G ⧸ H) := {y | 0 < ‖D y‖ ^ 2}
    have hU_open : IsOpen U := isOpen_lt continuous_const (D.continuous.norm.pow 2)
    have hU_ne : U.Nonempty := ⟨q 0, sq_pos_of_pos (norm_pos_iff.mpr hne0)⟩
    have hpos_int : 0 < ∫ y, ‖D y‖ ^ 2 ∂ν := by
      have hae_pos : 0 < ν U := hν_pos U hU_open hU_ne
      have hint_sq : Integrable (fun y => ‖D y‖ ^ 2) ν :=
        (D.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hne_ae : ¬ (fun y => ‖D y‖ ^ 2) =ᵐ[ν] 0 := by
        intro hae
        have hsub : U ⊆ {y | ‖D y‖ ^ 2 ≠ 0} := fun y hy => ne_of_gt hy
        have hnull : ν {y | ‖D y‖ ^ 2 ≠ 0} = 0 := ae_iff.mp hae
        have hU0 : ν U = 0 := measure_mono_null hsub hnull
        exact (ne_of_gt hae_pos) hU0
      rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq] at hD_sq_int
      exact False.elim (hne_ae hD_sq_int)
    linarith
  -- Evaluate D (q 0) = 0
  have heval : G_sum (q 0) = ∑' i : Γ, c i := by
    let ev : C(G ⧸ H, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (q 0)
    have h1 := (ev.hasSum hsum_C.hasSum).tsum_eq.symm
    change ev G_sum = ∑' i : Γ, c i
    rw [h1]
    refine tsum_congr fun i => ?_
    change c i * P i (q 0) = c i
    rw [hP i 0, AddChar.map_zero_eq_one, mul_one]
  have hD0' : (μ.real s : ℂ) * f 0 - ∑' i : Γ, c i = 0 := by
    have h1 : D (q 0) = (μ.real s : ℂ) * F (q 0) - G_sum (q 0) := rfl
    rw [h1, hF 0, heval] at hD0
    exact hD0
  exact (sub_eq_zero.mp hD0').symm
