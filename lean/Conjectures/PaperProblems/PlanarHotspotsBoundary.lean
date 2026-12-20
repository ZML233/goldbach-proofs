import Conjectures.PaperProblems.PlanarHotspotsExclusive
import Mathlib

theorem Conjectures.PaperProblems.PlanarHotspotsBoundary : (by
  classical
  exact
    let E := EuclideanSpace ℝ (Fin 2)
    ∀ Ω : Set E, IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω → Ω.Nonempty →
      let μ := sInf {q : ℝ | ∃ f : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
        (∫ x in Ω, f x) = 0 ∧ ¬ (f =ᵐ[MeasureTheory.volume.restrict Ω] 0) ∧
        q = (∫ x in Ω, ‖gradient f x‖ ^ 2) / (∫ x in Ω, (f x)^2)}
      ∀ u : E → ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω → ContinuousOn u (closure Ω) →
        MeasureTheory.IntegrableOn (fun x => ‖gradient u x‖ ^ 2) Ω → (∃ x ∈ Ω, u x ≠ 0) →
        (∀ f : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
          (∫ x in Ω, inner ℝ (gradient u x) (gradient f x)) = μ * (∫ x in Ω, u x*f x)) →
        (∃ x ∈ frontier Ω, IsMaxOn u (closure Ω) x) ∧
        (∃ x ∈ frontier Ω, IsMinOn u (closure Ω) x)) := by
  classical
  intro E Ω ho hb hc hne μ u hs ht hg hn hw
  have h := Conjectures.PaperProblems.PlanarHotspotsExclusive Ω ho hb hc hne u hs ht hg hn hw
  exact ⟨h.1, h.2.1⟩
