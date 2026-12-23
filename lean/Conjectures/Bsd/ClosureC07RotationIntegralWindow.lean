import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08

open MeasureTheory Conjectures.Bsd.SeedC07

theorem Conjectures.Bsd.ClosureC07RotationIntegralWindow : (∀ {B : Conjectures.Bsd.SeedC07.EvalBase} {G : Conjectures.Bsd.SeedC07.QGroup} (R : Conjectures.Bsd.SeedC07.Rotation B G) {n : ℝ} {f : Conjectures.Bsd.SeedC07.Z G → ℝ}, MeasureTheory.Integrable f (R.window n) → ∫ z, f z ∂(R.window n) = ∑' p : B.good, Conjectures.Bsd.SeedC07.pWeight p.val * ∫ ω, f (R.θ n ⟨p, ω⟩) ∂(B.μ p)) := by
  intro B G R n f hf
  have hθ : Measurable (R.θ n) := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro p
    have hm : Measurable (fun w : B.Ω p => R.θ n ⟨p,w⟩) :=
      (Z.equivProd (G := G)).symm.continuous.measurable.comp
        ((measurable_const (a := logPrime p.val - n)).prodMk (R.measurable p))
    exact hm hs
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
  unfold Rotation.window at hf ⊢
  have hi := (integrable_map_measure hf.aestronglyMeasurable hθ.aemeasurable).mp hf
  rw [integral_map hθ.aemeasurable hf.aestronglyMeasurable]
  unfold EvalBase.β at hi
  symm
  apply HasSum.tsum_eq
  refine (hasSum_integral_measure hi).congr_fun ?_
  intro p
  rw [integral_smul_measure, (em p).integral_map, ENNReal.toReal_ofReal
    (pWeight_pos p.val).le, smul_eq_mul]
  rfl
