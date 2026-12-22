import Mathlib

open scoped ENNReal

theorem Conjectures.Bsd.ClosureCarpetExists : (
by classical exact ∀ (G Γ : Type*) [Group Γ] [Group G] [TopologicalSpace G] [MeasurableSpace G] [Countable Γ] [BorelSpace G] [IsTopologicalGroup G] [T2Space G] [SigmaCompactSpace G] (p : Γ →* G), (∀ C : Set G, IsCompact C → (p ⁻¹' C).Finite) → ∃ w : G → ENNReal, Measurable w ∧ (∀ x : G, w x ≠ 0) ∧ (∀ x : G, ∑' γ : Γ, w (p γ * x) = 1)
) := by
  intro G Γ _ _ _ _ _ _ _ _ _ p hp
  classical
  let C : ℕ → Set G := compactCovering G
  let I : ℕ → G → ℝ≥0∞ := fun i => (C i).indicator 1
  let T : (G → ℝ≥0∞) → G → ℝ≥0∞ := fun h x => ∑' γ : Γ, h (p γ * x)
  have hinv : ∀ h x (γ : Γ), T h (p γ * x) = T h x := by
    intro h x γ
    simp only [T]
    have : ∀ δ : Γ, h (p δ * (p γ * x)) = (fun δ => h (p δ * x)) (Equiv.mulRight γ δ) := by
      intro δ; simp [map_mul, mul_assoc]
    simp_rw [this]
    exact Equiv.tsum_eq (Equiv.mulRight γ) (fun δ => h (p δ * x))
  have hmT : ∀ h, Measurable h → Measurable (T h) := by
    intro h hh
    exact Measurable.tsum fun γ => hh.comp (continuous_const.mul continuous_id).measurable
  have hmI : ∀ i, Measurable (I i) := fun i =>
    measurable_one.indicator (isCompact_compactCovering G i).isClosed.measurableSet
  have hfin : ∀ i x, T (I i) x ≠ ∞ := by
    intro i x
    have hc : IsCompact ((fun y => y * x⁻¹) '' C i) :=
      (isCompact_compactCovering G i).image (continuous_id.mul continuous_const)
    have hS := hp _ hc
    have hz : ∀ γ ∉ hS.toFinset, I i (p γ * x) = 0 := by
      intro γ hγ
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_image, not_exists,
        not_and] at hγ
      have : p γ * x ∉ C i := fun hmem => hγ _ hmem (by simp)
      simp [I, this]
    simp only [T]
    rw [tsum_eq_sum hz]
    refine ENNReal.sum_ne_top.2 fun γ _ => ?_
    simp only [I, Set.indicator]
    split_ifs <;> simp
  let c : ℕ → ℝ≥0∞ := fun i => 2⁻¹ ^ i
  let g : G → ℝ≥0∞ := fun x => ∑' i, c i * (T (I i) x + 1)⁻¹ * I i x
  have hmg : Measurable g := by
    refine Measurable.tsum fun i => ?_
    exact (measurable_const.mul ((hmT _ (hmI i)).add measurable_const).inv).mul (hmI i)
  have hTg : ∀ x, T g x = ∑' i, c i * (T (I i) x + 1)⁻¹ * T (I i) x := by
    intro x
    show ∑' γ : Γ, g (p γ * x) = _
    simp only [g, hinv]
    rw [ENNReal.tsum_comm]
    congr 1
    ext i
    rw [ENNReal.tsum_mul_left]
  have hTg_top : ∀ x, T g x ≠ ∞ := by
    intro x
    rw [hTg]
    refine ne_top_of_le_ne_top (b := ∑' i : ℕ, c i) ?_ (ENNReal.tsum_le_tsum fun i => ?_)
    · simp only [c]
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    · have h1 : (T (I i) x + 1)⁻¹ * T (I i) x ≤ 1 := by
        calc (T (I i) x + 1)⁻¹ * T (I i) x ≤ (T (I i) x + 1)⁻¹ * (T (I i) x + 1) :=
              by gcongr; exact le_self_add
          _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp [hfin i x])
      calc c i * (T (I i) x + 1)⁻¹ * T (I i) x = c i * ((T (I i) x + 1)⁻¹ * T (I i) x) := by
            rw [mul_assoc]
        _ ≤ c i * 1 := by gcongr
        _ = c i := mul_one _
  have hg0 : ∀ x, g x ≠ 0 := by
    intro x
    have hx : x ∈ ⋃ n, C n := by simp [C, iUnion_compactCovering]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    have hpos : c i * (T (I i) x + 1)⁻¹ * I i x ≠ 0 := by
      have hI : I i x = 1 := by simp [I, hi]
      rw [hI, mul_one]
      refine mul_ne_zero ?_ ?_
      · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
      · exact ENNReal.inv_ne_zero.2 (by simp [hfin i x])
    intro h0
    apply hpos
    exact le_antisymm (h0 ▸ ENNReal.le_tsum (f := fun i => c i * (T (I i) x + 1)⁻¹ * I i x) i)
      zero_le
  have hTg0 : ∀ x, T g x ≠ 0 := by
    intro x h0
    apply hg0 x
    have : g (p 1 * x) ≤ T g x := ENNReal.le_tsum (f := fun γ => g (p γ * x)) 1
    rw [map_one, one_mul, h0] at this
    exact le_antisymm this zero_le
  refine ⟨fun x => g x / T g x, hmg.div (hmT g hmg), ?_, ?_⟩
  · intro x
    rw [Ne, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨hg0 x, hTg_top x⟩
  · intro x
    simp_rw [hinv]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel (hTg0 x) (hTg_top x)
