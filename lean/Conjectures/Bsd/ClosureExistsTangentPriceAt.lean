import Mathlib

open Filter Topology

theorem Conjectures.Bsd.ClosureExistsTangentPriceAt : (by classical exact ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {δ : Finset E → ℝ}, (∀ (P : Finset (E × E)), P.Nonempty → (∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → δ (P.image fun p ↦ a • p.1 + b • p.2) ≤ a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)) → ∀ {y : E}, y ∈ interior C → δ {y} = 0 → (∀ (S : Finset E), S.Nonempty → (S : Set E) ⊆ C → 0 ≤ δ S) → ∃ D : Finset E → ℝ, ∀ S : Finset E, S.Nonempty → Filter.Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (D S))) := by
  classical
  intro E _ _ C δ hconv y hy hy0 hnonneg
  have hexists : ∀ S : Finset E, S.Nonempty →
      ∃ l : ℝ, Tendsto (fun h : ℝ => δ (S.image (fun w => y + h • w)) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 l) := by
    intro S hS
    -- Find R > 0 such that y + h • w ∈ C for all h ∈ [0, R] and w ∈ S
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    let M : ℝ := S.sup' hS (fun w => ‖w‖)
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨w₀, hw₀⟩ := hS
      exact (norm_nonneg w₀).trans (Finset.le_sup' (f := fun w => ‖w‖) hw₀)
    let R : ℝ := r / (M + 1)
    have hR_pos : 0 < R := div_pos hr_pos (by linarith)
    have hmemC : ∀ h ∈ Set.Icc (0 : ℝ) R, ∀ w ∈ S, y + h • w ∈ C := by
      intro h hh w hw
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hh.1]
      have hwM : ‖w‖ ≤ M := Finset.le_sup' (f := fun w => ‖w‖) hw
      have h1 : h * ‖w‖ ≤ R * M := mul_le_mul hh.2 hwM (norm_nonneg w) hR_pos.le
      have h2 : R * M < r := by
        simp only [R]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    let φ : ℝ → ℝ := fun h => δ (S.image (fun w => y + h • w))
    have hφ0 : φ 0 = 0 := by
      have him : S.image (fun w => y + (0 : ℝ) • w) = {y} := by
        ext z
        simp only [Finset.mem_image, zero_smul, add_zero, Finset.mem_singleton]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; obtain ⟨w₀, hw₀⟩ := hS; exact ⟨w₀, hw₀, rfl⟩
      simp only [φ, him, hy0]
    have hφ_nonneg : ∀ h ∈ Set.Icc (0 : ℝ) R, 0 ≤ φ h := by
      intro h hh
      refine hnonneg _ (hS.image _) ?_
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hmemC h hh w hw
    -- Slope h ↦ φ h / h is monotone on (0, R]
    have hmono : MonotoneOn (fun h => φ h / h) (Set.Ioc 0 R) := by
      intro h₁ hh₁ h₂ hh₂ hle
      have ha : 0 ≤ h₁ / h₂ := div_nonneg hh₁.1.le hh₂.1.le
      have hb : 0 ≤ 1 - h₁ / h₂ := by
        have : h₁ / h₂ ≤ 1 := (div_le_one hh₂.1).mpr hle
        linarith
      have hab : h₁ / h₂ + (1 - h₁ / h₂) = 1 := by ring
      let P : Finset (E × E) := S.image (fun w => (y + h₂ • w, y))
      have hP_ne : P.Nonempty := hS.image _
      have hP_mem : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C := by
        intro p hp
        simp only [P, Finset.mem_image] at hp
        obtain ⟨w, hw, rfl⟩ := hp
        exact ⟨hmemC h₂ ⟨hh₂.1.le, hh₂.2⟩ w hw, interior_subset hy⟩
      have hconv' := hconv P hP_ne hP_mem (h₁ / h₂) (1 - h₁ / h₂) ha hb hab
      have him_lin : P.image (fun p => (h₁ / h₂) • p.1 + (1 - h₁ / h₂) • p.2) =
          S.image (fun w => y + h₁ • w) := by
        ext z
        simp only [P, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          refine ⟨w, hw, ?_⟩
          dsimp only
          rw [smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hh₂.1)]
          module
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(y + h₂ • w, y), ⟨w, hw, rfl⟩, ?_⟩
          dsimp only
          rw [smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hh₂.1)]
          module
      have him_fst : P.image Prod.fst = S.image (fun w => y + h₂ • w) := by
        ext z; simp [P]
      have him_snd : P.image Prod.snd = {y} := by
        ext z
        simp only [P, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨_, _, rfl⟩, rfl⟩; rfl
        · intro hz; rw [hz]; obtain ⟨w₀, hw₀⟩ := hS; exact ⟨(y + h₂ • w₀, y), ⟨w₀, hw₀, rfl⟩, rfl⟩
      rw [him_lin, him_fst, him_snd, hy0, mul_zero, add_zero] at hconv'
      have hconv'' : φ h₁ ≤ (h₁ / h₂) * φ h₂ := hconv'
      rw [div_le_div_iff₀ hh₁.1 hh₂.1]
      have hmul := mul_le_mul_of_nonneg_right hconv'' hh₂.1.le
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (h₁ * φ h₂) h₂,
        mul_div_cancel_left₀ _ (ne_of_gt hh₂.1)] at hmul
      linarith
    -- Bounded below by 0 on (0, R], so monotone function has right limit at 0
    have hbdd : BddBelow ((fun h => φ h / h) '' Set.Ioc 0 R) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      exact div_nonneg (hφ_nonneg h ⟨hh.1.le, hh.2⟩) hh.1.le
    refine ⟨sInf ((fun h => φ h / h) '' Set.Ioc 0 R), tendsto_order.mpr ⟨?_, ?_⟩⟩
    · intro a ha
      filter_upwards [Ioo_mem_nhdsGT hR_pos] with h hh
      exact lt_of_lt_of_le ha (csInf_le hbdd ⟨h, ⟨hh.1, hh.2.le⟩, rfl⟩)
    · intro b hb
      have hne : ((fun h => φ h / h) '' Set.Ioc 0 R).Nonempty := ⟨φ R / R, R, ⟨hR_pos, le_rfl⟩, rfl⟩
      obtain ⟨_, ⟨h₀, hh₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
      filter_upwards [Ioo_mem_nhdsGT hh₀.1] with h hh
      exact lt_of_le_of_lt (hmono ⟨hh.1, hh.2.le.trans hh₀.2⟩ hh₀ hh.2.le) hlt
  refine ⟨fun S => if hS : S.Nonempty then Classical.choose (hexists S hS) else 0, ?_⟩
  intro S hS
  simp only [hS, ↓reduceDIte]
  exact Classical.choose_spec (hexists S hS)
