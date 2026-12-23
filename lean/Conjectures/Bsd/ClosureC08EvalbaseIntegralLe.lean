import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

open MeasureTheory Conjectures.Bsd.SeedC07

theorem Conjectures.Bsd.ClosureC08EvalbaseIntegralLe : (∀ {B : Conjectures.Bsd.SeedC07.EvalBase} (f : B.Site → ℝ), (∀ x, 0 ≤ f x) → (∀ p, MeasureTheory.Integrable (fun ω => f ⟨p, ω⟩) (B.μ p)) → ∀ {r : ℝ}, (∀ s : Finset B.good, ∑ p ∈ s, Conjectures.Bsd.SeedC07.pWeight p.val * ∫ ω, f ⟨p, ω⟩ ∂(B.μ p) ≤ r) → MeasureTheory.Integrable f B.β ∧ ∫ x, f x ∂B.β ≤ r) := by
  intro B f nn hi r bound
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
  have hs := summable_of_sum_le
    (f := fun p : B.good => pWeight p.val * ∫ ω, f ⟨p,ω⟩ ∂(B.μ p))
    (fun p => mul_nonneg (pWeight_pos p.val).le (integral_nonneg fun w => nn _)) bound
  have hf : Integrable f B.β := by
    unfold EvalBase.β
    apply integrable_sum_measure
    · intro p
      exact ((em p).integrable_map_iff.mpr (hi p)).smul_measure ENNReal.ofReal_ne_top
    · refine hs.congr ?_
      intro p
      rw [integral_smul_measure, (em p).integral_map,
        ENNReal.toReal_ofReal (pWeight_pos p.val).le, smul_eq_mul]
      simp only [Real.norm_eq_abs, abs_of_nonneg (nn _)]
  refine ⟨hf, ?_⟩
  unfold EvalBase.β at hf ⊢
  refine le_of_tendsto (hasSum_integral_measure hf) (Filter.Eventually.of_forall ?_)
  intro s
  convert bound s using 1
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [integral_smul_measure, (em p).integral_map, ENNReal.toReal_ofReal
    (pWeight_pos p.val).le, smul_eq_mul]
