import Mathlib

theorem Conjectures.Bsd.ClosureEs02ExistsExtendField : (by classical exact ∀ {D E F : Type*} [Field D] [NormedField E] [NormedField F] [CompleteSpace F] (f : D →+* E) (g : D →+* F), DenseRange f → (∀ x, ‖f x‖ < 1 → ‖g x‖ < 1) → ∃ e : E →+* F, Continuous e ∧ ∀ x, e (f x) = g x) := by
  intro D E F _ _ _ _ f g hd h
  letI := MetricSpace.induced f f.injective inferInstance
  have iso : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
  have u : UniformContinuous g := by
    refine Metric.uniformContinuous_iff.mpr ?_
    intro ε he
    by_cases hx : ∃ x, x ≠ 0 ∧ ‖f x‖ < 1
    · obtain ⟨x,ne,lt⟩ := hx
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (h x lt)
      have pf : 0 < ‖f x‖ ^ n := pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr ne)) _
      have pg : 0 < ‖g x‖ ^ n := pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff g g.injective).mpr ne)) _
      refine ⟨_,pf,?_⟩
      intro a b hab
      rw [← iso.dist_eq,dist_eq_norm,← map_sub] at hab
      have y := h ((a-b)/x^n) (by
        rw [map_div₀,map_pow,norm_div,norm_pow]
        exact (div_lt_one pf).mpr hab)
      rw [map_div₀,map_pow,norm_div,norm_pow,div_lt_one pg,map_sub] at y
      rw [dist_eq_norm]
      exact y.trans hn
    · refine ⟨1,by norm_num,?_⟩
      intro a b hab
      rw [← iso.dist_eq,dist_eq_norm,← map_sub] at hab
      have ab := sub_eq_zero.mp (show a-b = 0 by by_contra ne; exact hx ⟨_,ne,hab⟩)
      rwa [ab,dist_self]
  have ui := iso.isUniformInducing
  exact ⟨IsDenseInducing.extendRingHom ui hd u,
    (uniformContinuous_uniformly_extend ui hd u).continuous,
    (ui.isDenseInducing hd).extend_eq u.continuous⟩
