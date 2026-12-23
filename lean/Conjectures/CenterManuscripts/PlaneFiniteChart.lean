import Mathlib

theorem Conjectures.CenterManuscripts.PlaneFiniteChart : (by
  classical
  exact ∀ {K : Type} {Z : Set (ℚ × ℚ)}, (∃ (E : Set K) (j : K → ℚ × ℚ), E.Finite ∧ Set.InjOn j Eᶜ ∧ Set.MapsTo j Eᶜ Z) → Z.Finite → Finite K) := by
  intro K Z h hZ
  classical
  obtain ⟨E, j, hE, hinj, hmaps⟩ := h
  have heq : j '' Eᶜ ⊆ Z := by
    rintro y ⟨x, hx, rfl⟩
    exact hmaps hx
  have himg : (j '' Eᶜ).Finite := hZ.subset heq
  have hEc : Eᶜ.Finite := Set.Finite.of_finite_image himg hinj
  have hun : (Set.univ : Set K).Finite := by
    have hu := hE.union hEc
    rwa [Set.union_compl_self] at hu
  exact Set.finite_univ_iff.mp hun
