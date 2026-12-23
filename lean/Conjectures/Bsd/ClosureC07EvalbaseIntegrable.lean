import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08

open MeasureTheory Conjectures.Bsd.SeedC07

theorem Conjectures.Bsd.ClosureC07EvalbaseIntegrable : (∀ {B : Conjectures.Bsd.SeedC07.EvalBase} {f : B.Site → ℝ}, (∀ p, MeasureTheory.Integrable (fun ω => f ⟨p, ω⟩) (B.μ p)) → Summable (fun p : B.good => Conjectures.Bsd.SeedC07.pWeight p.val * ∫ ω, ‖f ⟨p, ω⟩‖ ∂(B.μ p)) → MeasureTheory.Integrable f B.β) := by
  intro B f h hs
  have em (p : B.good) : MeasurableEmbedding (Sigma.mk (β := B.Ω) p) := by
    refine ⟨fun x y e => by cases e; rfl, ?_, ?_⟩
    · intro s hs
      exact MeasurableSpace.measurableSet_iInf.mp hs p
    · intro s hs
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro q
      change MeasurableSet ((Sigma.mk q) ⁻¹' ((Sigma.mk p) '' s))
      by_cases e : p = q
      · subst q
        simpa only [Set.preimage_image_eq s (show Function.Injective (Sigma.mk (β := B.Ω) p) from
          fun _ _ e => by cases e; rfl)] using hs
      · have he : (Sigma.mk (β := B.Ω) q) ⁻¹' ((Sigma.mk p) '' s) = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_image, Set.notMem_empty, iff_false]
          rintro ⟨a, _, eq⟩
          exact e (congrArg Sigma.fst eq)
        rw [he]
        exact MeasurableSet.empty
  unfold EvalBase.β
  apply integrable_sum_measure
  · intro p
    exact ((em p).integrable_map_iff.mpr (h p)).smul_measure ENNReal.ofReal_ne_top
  · refine hs.congr ?_
    intro p
    rw [integral_smul_measure, (em p).integral_map, ENNReal.toReal_ofReal
      (pWeight_pos p.val).le, smul_eq_mul]
