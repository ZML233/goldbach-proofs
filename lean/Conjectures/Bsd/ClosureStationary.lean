import Mathlib

open scoped CompactlySupported Topology

theorem Conjectures.Bsd.ClosureStationary : (by classical exact ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {E : Type*} [AddCommMonoid E] (τ : E → C(X, X)), (∀ x : X, τ 0 x = x) → (∀ (a b : E) (x : X), τ (a + b) x = τ a (τ b x)) → ∀ (S : AddSubmonoid C(X, ℝ)), (∀ f : C(X, ℝ), (∀ x : X, 0 ≤ f x) → f ∈ S) → (∀ f : C(X, ℝ), f ∈ S → ∃ x : X, 0 ≤ f x) → (∀ f : C(X, ℝ), f ∈ S → ∀ a : E, f.comp (τ a) ∈ S) → ∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧ MeasureTheory.Measure.Regular μ ∧ (∀ a : E, μ.map (τ a) = μ) ∧ ∀ f : C(X, ℝ), f ∈ S → 0 ≤ MeasureTheory.integral μ (fun x : X => f x)) := by
  classical
  intro X _ _ _ _ _ E _ τ hτ0 hτadd S hpos hfeas hstab
  have hcomp_add : ∀ (f g : C(X, ℝ)) (a : E), (f + g).comp (τ a) = f.comp (τ a) + g.comp (τ a) :=
    fun f g a => by ext x; rfl
  have hcomp_smul : ∀ (r : ℝ) (f : C(X, ℝ)) (a : E), (r • f).comp (τ a) = r • (f.comp (τ a)) :=
    fun r f a => by ext x; rfl
  have hcomp_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → C(X, ℝ)) (a : E),
      (∑ i ∈ s, f i).comp (τ a) = ∑ i ∈ s, (f i).comp (τ a) := by
    intro ι s f a
    ext x
    simp [ContinuousMap.coe_sum]
  have hcomp_comp : ∀ (f : C(X, ℝ)) (a b : E), (f.comp (τ a)).comp (τ b) = f.comp (τ (a + b)) := by
    intro f a b; ext x; exact (congrArg f (hτadd a b x)).symm
  let sat : Set C(X, ℝ) :=
    {f : C(X, ℝ) | ∃ (n : ℕ) (a : Fin (n + 1) → E), ∑ i : Fin (n + 1), f.comp (τ (a i)) ∈ S}
  have hsat_mem : ∀ {f : C(X, ℝ)}, f ∈ S → f ∈ sat := by
    intro f hf
    refine ⟨0, fun _ => 0, ?_⟩
    have h1 : f.comp (τ 0) = f := by ext x; exact congrArg f (hτ0 x)
    simpa [h1] using hf
  have hsat_add : ∀ {f g : C(X, ℝ)}, f ∈ sat → g ∈ sat → f + g ∈ sat := by
    rintro f g ⟨n, a, ha⟩ ⟨m, b, hb⟩
    let k := (n + 1) * (m + 1) - 1
    have hk : k + 1 = (n + 1) * (m + 1) := Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))
    let e : Fin (k + 1) ≃ Fin (n + 1) × Fin (m + 1) := (finCongr hk).trans finProdFinEquiv.symm
    refine ⟨k, fun p => a (e p).1 + b (e p).2, ?_⟩
    have hsum : (∑ p : Fin (k + 1), (f + g).comp (τ (a (e p).1 + b (e p).2))) =
        (∑ j : Fin (m + 1), (∑ i : Fin (n + 1), f.comp (τ (a i))).comp (τ (b j))) +
        (∑ i : Fin (n + 1), (∑ j : Fin (m + 1), g.comp (τ (b j))).comp (τ (a i))) := by
      rw [Equiv.sum_comp e (fun q : Fin (n + 1) × Fin (m + 1) => (f + g).comp (τ (a q.1 + b q.2)))]
      simp_rw [hcomp_add, Finset.sum_add_distrib, Fintype.sum_prod_type]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcomp_sum]
        refine Finset.sum_congr rfl fun i _ => hcomp_comp f (a i) (b j) |>.symm
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcomp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm (a i) (b j)]
        exact (hcomp_comp g (b j) (a i)).symm
    rw [hsum]
    have h1 : (∑ j : Fin (m + 1), (∑ i : Fin (n + 1), f.comp (τ (a i))).comp (τ (b j))) ∈ S :=
      sum_mem fun j _ => hstab _ ha (b j)
    have h2 : (∑ i : Fin (n + 1), (∑ j : Fin (m + 1), g.comp (τ (b j))).comp (τ (a i))) ∈ S :=
      sum_mem fun i _ => hstab _ hb (a i)
    exact ((⟨_, h1⟩ : S) + ⟨_, h2⟩).2
  have hsat_nsmul : ∀ {f : C(X, ℝ)}, f ∈ sat → ∀ m : ℕ, (m : ℝ) • f ∈ sat := by
    intro f hf m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_smul]
      exact hsat_mem (S.zero_mem)
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul]
      exact hsat_add ih hf
  have hsat_qsmul : ∀ {f : C(X, ℝ)}, f ∈ sat → ∀ (m k : ℕ), ((m : ℝ) / ((k + 1 : ℕ) : ℝ)) • f ∈ sat := by
    intro f hf m k
    obtain ⟨n, a, ha⟩ := hsat_nsmul hf m
    let N := (k + 1) * (n + 1) - 1
    have hN : N + 1 = (k + 1) * (n + 1) :=
      Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n))
    let e : Fin (N + 1) ≃ Fin (k + 1) × Fin (n + 1) := (finCongr hN).trans finProdFinEquiv.symm
    refine ⟨N, fun p => a (e p).2, ?_⟩
    have hsum : (∑ p : Fin (N + 1), (((m : ℝ) / ((k + 1 : ℕ) : ℝ)) • f).comp (τ (a (e p).2))) =
        ∑ i : Fin (n + 1), ((m : ℝ) • f).comp (τ (a i)) := by
      rw [Equiv.sum_comp e (fun q : Fin (k + 1) × Fin (n + 1) =>
        (((m : ℝ) / ((k + 1 : ℕ) : ℝ)) • f).comp (τ (a q.2)))]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hcomp_smul, hcomp_smul, smul_smul]
      have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [mul_div_cancel₀ _ hk0]
    rwa [hsum]
  let C : Set C(X, ℝ) := closure sat
  have hC_smul : ∀ {r : ℝ} {f : C(X, ℝ)}, 0 ≤ r → f ∈ C → r • f ∈ C := by
    intro r f hr hf
    have hsat_r : ∀ g ∈ sat, r • g ∈ C := by
      intro g hg
      have htend : Filter.Tendsto (fun k : ℕ => ((Nat.floor (r * (k + 1)) : ℝ) / ((k + 1 : ℕ) : ℝ)) • g)
          Filter.atTop (nhds (r • g)) := by
        have hq : Filter.Tendsto (fun k : ℕ => (Nat.floor (r * (k + 1)) : ℝ) / ((k + 1 : ℕ) : ℝ))
            Filter.atTop (nhds r) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun k hk => ?_⟩
          rw [Real.dist_eq, abs_lt]
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
          have hfl1 : (Nat.floor (r * (k + 1)) : ℝ) ≤ r * (k + 1) :=
            Nat.floor_le (mul_nonneg hr (by positivity))
          have hfl2 : r * (k + 1) < (Nat.floor (r * (k + 1)) : ℝ) + 1 :=
            Nat.lt_floor_add_one (r * (k + 1))
          have h1k : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε := by
            rw [div_lt_iff₀ hk1]
            have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
            have h2 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            push_cast
            nlinarith
          have hupper : (Nat.floor (r * (k + 1)) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ r := by
            rw [div_le_iff₀ hk1]; push_cast; linarith
          have hlower : r - 1 / ((k + 1 : ℕ) : ℝ) < (Nat.floor (r * (k + 1)) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hk1]; push_cast; linarith
          constructor <;> linarith
        exact hq.smul_const g
      exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun k => hsat_qsmul hg _ k)
    have hcont : Continuous (fun g : C(X, ℝ) => r • g) := continuous_const_smul r
    have hmem : r • f ∈ closure ((fun g : C(X, ℝ) => r • g) '' sat) :=
      image_closure_subset_closure_image hcont ⟨f, hf, rfl⟩
    exact closure_minimal (by rintro _ ⟨g, hg, rfl⟩; exact hsat_r g hg) isClosed_closure hmem
  have hC_add : ∀ {f g : C(X, ℝ)}, f ∈ C → g ∈ C → f + g ∈ C := by
    intro f g hf hg
    have hcont : Continuous (fun p : C(X, ℝ) × C(X, ℝ) => p.1 + p.2) := continuous_add
    have hmem : (f, g) ∈ closure (sat ×ˢ sat) := by rw [closure_prod_eq]; exact ⟨hf, hg⟩
    have h1 : f + g ∈ closure ((fun p : C(X, ℝ) × C(X, ℝ) => p.1 + p.2) '' (sat ×ˢ sat)) :=
      image_closure_subset_closure_image hcont ⟨(f, g), hmem, rfl⟩
    exact closure_minimal (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact subset_closure (hsat_add ha hb))
      isClosed_closure h1
  have hC_conv : Convex ℝ C := fun f hf g hg a b ha hb _ => hC_add (hC_smul ha hf) (hC_smul hb hg)
  have hneg1_not_mem : (-1 : C(X, ℝ)) ∉ C := by
    intro hmem
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨f, hf, hdist⟩ := hmem 1 zero_lt_one
    obtain ⟨n, a, ha⟩ := hf
    obtain ⟨x₀, hx₀⟩ := hfeas _ ha
    have hf_neg : ∀ x : X, f x < 0 := by
      intro x
      have h1 : ‖(-1 : C(X, ℝ)) - f‖ < 1 := by rwa [← dist_eq_norm]
      have h2 : ‖((-1 : C(X, ℝ)) - f) x‖ ≤ ‖(-1 : C(X, ℝ)) - f‖ := ContinuousMap.norm_coe_le_norm _ x
      have h3 : |(-1 : ℝ) - f x| < 1 := by simpa [Real.norm_eq_abs] using lt_of_le_of_lt h2 h1
      linarith [(abs_lt.mp h3).1]
    have hsum_neg : (∑ i : Fin (n + 1), f.comp (τ (a i))) x₀ < 0 := by
      rw [ContinuousMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_neg (fun i _ => hf_neg (τ (a i) x₀)) Finset.univ_nonempty
    linarith
  obtain ⟨L, b, hLb_neg, hLb_C⟩ :=
    geometric_hahn_banach_point_closed hC_conv isClosed_closure hneg1_not_mem
  have h0C : (0 : C(X, ℝ)) ∈ C := subset_closure (hsat_mem S.zero_mem)
  have hb0 : b ≤ 0 := le_of_lt (by simpa using hLb_C 0 h0C)
  have hL1_pos : 0 < L 1 := by
    have h1 : L (-1) < 0 := lt_of_lt_of_le hLb_neg hb0
    rw [map_neg] at h1
    linarith
  let l : C(X, ℝ) →L[ℝ] ℝ := (L 1)⁻¹ • L
  have hl1 : l 1 = 1 := by simp [l, inv_mul_cancel₀ hL1_pos.ne']
  have hl_nonneg : ∀ f ∈ C, 0 ≤ l f := by
    intro f hf
    by_contra hneg
    push Not at hneg
    have hLf : L f < 0 := by
      have : (L 1)⁻¹ * L f < 0 := hneg
      have hpos_inv : 0 < (L 1)⁻¹ := inv_pos.mpr hL1_pos
      nlinarith
    let r : ℝ := (|b| + 1) / (-L f)
    have hr : 0 ≤ r := div_nonneg (by positivity) (by linarith)
    have hrf : r • f ∈ C := hC_smul hr hf
    have h1 : b ≤ L (r • f) := le_of_lt (hLb_C (r • f) hrf)
    rw [map_smul, smul_eq_mul] at h1
    have h2 : r * L f = -(|b| + 1) := by
      have hne : L f ≠ 0 := ne_of_lt hLf
      dsimp [r]
      field_simp [hne]
    rw [h2] at h1
    have := neg_abs_le b
    linarith
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => l f.toContinuousMap
      map_add' := fun f g => by
        change l (f.toContinuousMap + g.toContinuousMap) = l f.toContinuousMap + l g.toContinuousMap
        exact map_add l _ _
      map_smul' := fun r f => by
        change l (r • f.toContinuousMap) = r • l f.toContinuousMap
        exact map_smul l r _
      monotone' := fun f g hfg => by
        have hsub : 0 ≤ l (g.toContinuousMap - f.toContinuousMap) :=
          hl_nonneg _ (subset_closure (hsat_mem (hpos _ (fun x => sub_nonneg.mpr (hfg x)))))
        rw [map_sub] at hsub
        linarith }
  let μ : MeasureTheory.Measure X := RealRMK.rieszMeasure Λ
  have hint_eq : ∀ f : C(X, ℝ), ∫ x : X, f x ∂μ = l f := by
    intro f
    let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
    exact RealRMK.integral_rieszMeasure Λ fc
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    constructor
    have h1 : ∫ _ : X, (1 : ℝ) ∂μ = 1 := by
      have := hint_eq 1
      simpa [hl1] using this
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def] at h1
    have hfin : μ Set.univ ≠ ⊤ := MeasureTheory.measure_ne_top μ Set.univ
    rw [← ENNReal.ofReal_toReal hfin, h1, ENNReal.ofReal_one]
  have hinv_l : ∀ (f : C(X, ℝ)) (a : E), l (f.comp (τ a)) = l f := by
    intro f a
    have hhalf : ∀ g : C(X, ℝ), 0 ≤ l (g.comp (τ a) - g) := by
      intro g
      have hmem : g.comp (τ a) - g ∈ C := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := ε / 2
        have hδ : 0 < δ := half_pos hε
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖g‖ / δ)
        refine ⟨(g.comp (τ a) - g) + δ • (1 : C(X, ℝ)), ?_, ?_⟩
        · refine ⟨N, fun k => k.val • a, ?_⟩
          apply hpos
          intro x
          rw [ContinuousMap.coe_sum, Finset.sum_apply]
          have hterm : ∀ k : Fin (N + 1),
              ((g.comp (τ a) - g) + δ • (1 : C(X, ℝ))).comp (τ (k.val • a)) x =
                (g (τ ((k.val + 1) • a) x) - g (τ (k.val • a) x)) + δ := by
            intro k
            simp only [ContinuousMap.comp_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
              ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
            rw [succ_nsmul', hτadd a (k.val • a) x]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have htele : (∑ k : Fin (N + 1), (g (τ ((k.val + 1) • a) x) - g (τ (k.val • a) x))) =
              g (τ ((N + 1) • a) x) - g (τ (0 • a) x) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => g (τ ((k + 1) • a) x) - g (τ (k • a) x))]
            exact Finset.sum_range_sub (fun k => g (τ (k • a) x)) (N + 1)
          rw [htele]
          have h1 : |g (τ ((N + 1) • a) x)| ≤ ‖g‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g (τ ((N + 1) • a) x)
          have h2 : |g (τ (0 • a) x)| ≤ ‖g‖ := by
            rw [zero_smul]
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g (τ 0 x)
          have h3 : 2 * ‖g‖ < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
          have h4 : -(‖g‖) ≤ g (τ ((N + 1) • a) x) := (abs_le.mp h1).1
          have h5 : g (τ (0 • a) x) ≤ ‖g‖ := (abs_le.mp h2).2
          push_cast
          nlinarith
        · rw [dist_eq_norm]
          have hsub : (g.comp (τ a) - g) - ((g.comp (τ a) - g) + δ • (1 : C(X, ℝ))) = -(δ • (1 : C(X, ℝ))) := by abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
          have h1norm : ‖(1 : C(X, ℝ))‖ ≤ 1 := by
            rw [ContinuousMap.norm_le _ zero_le_one]
            intro x; simp
          have hmul : δ * ‖(1 : C(X, ℝ))‖ ≤ δ * 1 := mul_le_mul_of_nonneg_left h1norm (le_of_lt hδ)
          dsimp [δ] at hmul ⊢
          linarith
      exact hl_nonneg _ hmem
    have h1 := hhalf f
    have h2 := hhalf (-f)
    have hneg_comp : (-f).comp (τ a) - (-f) = -(f.comp (τ a) - f) := by ext x; simp; ring
    rw [hneg_comp, map_neg] at h2
    rw [map_sub] at h1 h2
    linarith
  refine ⟨μ, hprob, inferInstance, fun a => ?_, fun f hf => ?_⟩
  · have : MeasureTheory.IsProbabilityMeasure (μ.map (τ a)) :=
      ⟨by rw [MeasureTheory.Measure.map_apply (τ a).continuous.measurable MeasurableSet.univ]; simp⟩
    have : (μ.map (τ a)).InnerRegular :=
      MeasureTheory.Measure.InnerRegular.map_of_continuous (τ a).continuous
    have : (μ.map (τ a)).Regular := inferInstance
    apply MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hfm : MeasureTheory.AEStronglyMeasurable (fun x : X => f x) (μ.map (τ a)) :=
      f.continuous.aestronglyMeasurable
    rw [MeasureTheory.integral_map (τ a).continuous.measurable.aemeasurable hfm]
    change (∫ x : X, (f.toContinuousMap.comp (τ a)) x ∂μ) = ∫ x : X, f.toContinuousMap x ∂μ
    rw [hint_eq, hint_eq, hinv_l]
  · rw [hint_eq f]
    exact hl_nonneg f (subset_closure (hsat_mem hf))
