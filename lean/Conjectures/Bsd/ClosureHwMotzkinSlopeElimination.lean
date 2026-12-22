import Mathlib

theorem Conjectures.Bsd.ClosureHwMotzkinSlopeElimination : (by classical exact (∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset E) (D : E →ₗ[ℝ] ℝ),
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ a, ∀ x ∈ s, L x + D x * a ≤ r)) := by
  classical
  intro E _ _ s D
  let S0 : Finset E := s.filter fun x => D x = 0
  let Sp : Finset E := s.filter fun x => 0 < D x
  let Sm : Finset E := s.filter fun x => D x < 0
  let mix (p : E × E) : E :=
    ((-D p.2) / (D p.1 - D p.2)) • p.1 + (D p.1 / (D p.1 - D p.2)) • p.2
  let t : Finset E := S0 ∪ (Sp ×ˢ Sm).image mix
  refine ⟨t, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h0 | hm
    · obtain ⟨hxs, hDx⟩ := Finset.mem_filter.mp h0
      exact ⟨subset_convexHull ℝ (s : Set E) hxs, hDx⟩
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hxs, hDx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys, hDy⟩ := Finset.mem_filter.mp hy
      have hden : 0 < D x - D y := by linarith
      have hw1 : 0 ≤ (-D y) / (D x - D y) := div_nonneg (by linarith) hden.le
      have hw2 : 0 ≤ D x / (D x - D y) := div_nonneg hDx.le hden.le
      have hsum : (-D y) / (D x - D y) + D x / (D x - D y) = 1 := by
        field_simp [hden.ne']; ring
      refine ⟨(convex_convexHull ℝ (s : Set E)) (subset_convexHull ℝ (s : Set E) hxs)
          (subset_convexHull ℝ (s : Set E) hys) hw1 hw2 hsum, ?_⟩
      simp only [mix, map_add, map_smul, smul_eq_mul]
      field_simp [hden.ne']; ring
  · intro L r hL
    have hsep : ∀ x ∈ Sp, ∀ y ∈ Sm, (r - L y) / D y ≤ (r - L x) / D x := by
      intro x hx y hy
      have hDx : 0 < D x := (Finset.mem_filter.mp hx).2
      have hDy : D y < 0 := (Finset.mem_filter.mp hy).2
      have hden : 0 < D x - D y := by linarith
      have hmem : mix (x, y) ∈ t := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
      have hLm := hL (mix (x, y)) hmem
      simp only [mix, map_add, map_smul, smul_eq_mul] at hLm
      have hmul : (-D y) * L x + D x * L y ≤ (D x - D y) * r := by
        have := mul_le_mul_of_nonneg_right hLm hden.le
        field_simp [hden.ne'] at this
        linarith
      have hmy : 0 < -D y := by linarith
      have h1 : (r - L y) / D y = (L y - r) / (-D y) := by
        rw [div_eq_div_iff hDy.ne hmy.ne']; ring
      rw [h1, div_le_div_iff₀ hmy hDx]
      nlinarith
    have hbound : ∃ a : ℝ, (∀ y ∈ Sm, (r - L y) / D y ≤ a) ∧ (∀ x ∈ Sp, a ≤ (r - L x) / D x) := by
      by_cases hmp : Sm.Nonempty
      · let fSm := Sm.image (fun y => (r - L y) / D y)
        let lo := fSm.max' (hmp.image _)
        refine ⟨lo, ?_, ?_⟩
        · intro y hy
          exact Finset.le_max' fSm ((r - L y) / D y) (Finset.mem_image_of_mem _ hy)
        · intro x hx
          obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp (Finset.max'_mem fSm (hmp.image _))
          change fSm.max' (hmp.image _) ≤ (r - L x) / D x
          rw [← hyeq]
          exact hsep x hx y hy
      · by_cases hpp : Sp.Nonempty
        · let fSp := Sp.image (fun x => (r - L x) / D x)
          let hi := fSp.min' (hpp.image _)
          refine ⟨hi, fun y hy => (hmp ⟨y, hy⟩).elim, fun x hx => Finset.min'_le fSp _ (Finset.mem_image_of_mem _ hx)⟩
        · exact ⟨0, fun y hy => (hmp ⟨y, hy⟩).elim, fun x hx => (hpp ⟨x, hx⟩).elim⟩
    obtain ⟨a, hlo, hhi⟩ := hbound
    refine ⟨a, fun x hx => ?_⟩
    rcases lt_trichotomy (D x) 0 with hneg | hzero | hpos
    · have ha := hlo x (Finset.mem_filter.mpr ⟨hx, hneg⟩)
      have := mul_le_mul_of_nonpos_right ha hneg.le
      rw [div_mul_cancel₀ _ hneg.ne] at this
      linarith
    · have h0 := hL x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hzero⟩))
      rw [hzero, zero_mul, add_zero]
      exact h0
    · have ha := hhi x (Finset.mem_filter.mpr ⟨hx, hpos⟩)
      have := mul_le_mul_of_nonneg_right ha hpos.le
      field_simp [hpos.ne'] at this
      linarith
