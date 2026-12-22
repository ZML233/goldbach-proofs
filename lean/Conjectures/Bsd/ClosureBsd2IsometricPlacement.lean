import Mathlib

theorem Conjectures.Bsd.ClosureBsd2IsometricPlacement : (by
  classical
  exact
    ∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        (h : Module.finrank ℝ F ≤ Module.finrank ℝ E),
      Nonempty (F →ₗᵢ[ℝ] E) ∧
          ∀ (ι : F →ₗᵢ[ℝ] E) (g : F → E), Isometry g →
            ∃ φ : E → E, Isometry φ ∧ ∀ x, φ (ι x) = g x) := by
  intro E F _ _ _ _ _ _ h
  constructor
  · obtain ⟨T, hT⟩ := finrank_le_iff_exists_linearMap.mp h
    let e := (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ (LinearMap.range T))
      (finCongr (LinearMap.finrank_range_of_inj hT).symm)
    exact ⟨(LinearMap.range T).subtypeₗᵢ.comp e.toLinearIsometry⟩
  · intro ι g hg
    let f := hg.affineIsometryOfStrictConvexSpace
    let L := f.linearIsometry.comp ι.equivRange.symm.toLinearIsometry
    refine ⟨fun x => L.extend x + f 0, (isometry_add_right (f 0)).comp L.extend.isometry, ?_⟩
    intro x
    change L.extend (ι.equivRange x).val + f 0 = f x
    rw [L.extend_apply]
    change f.linearIsometry (ι.equivRange.symm (ι.equivRange x)) + f 0 = f x
    rw [ι.equivRange.symm_apply_apply]
    simpa only [vadd_eq_add, add_zero] using (f.map_vadd 0 x).symm
