import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08

open MeasureTheory Conjectures.Bsd.SeedC07

theorem Conjectures.Bsd.ClosureC07ZIntegralKappa : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Conjectures.Bsd.SeedC07.Z G → E}, MeasureTheory.Integrable f (Conjectures.Bsd.SeedC07.kappa G) → ∫ z, f z ∂(Conjectures.Bsd.SeedC07.kappa G) = ∫ t, ∫ g, f ⟨t, g⟩ ∂(G.haar)) := by
  intro G E _ _ f h
  have hm := (Z.equivProd (G := G)).symm.continuous.measurable.aemeasurable
    (μ := volume.prod G.haar)
  unfold kappa at h ⊢
  rw [integral_map hm h.aestronglyMeasurable]
  exact integral_prod (f ∘ (Z.equivProd (G := G)).symm)
    ((integrable_map_measure h.aestronglyMeasurable hm).mp h)
