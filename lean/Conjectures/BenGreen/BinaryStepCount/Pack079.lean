import Conjectures.BenGreen.BinaryStepCount.Pack076
import Conjectures.BenGreen.BinaryStepCount.Pack078
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Conjectures.BenGreen.BinaryStepCount.Pack053
import Conjectures.BenGreen.BinaryStepCount.Pack056
import Conjectures.BenGreen.BinaryStepCount.Pack059
import Conjectures.BenGreen.BinaryStepCount.Pack061
import Conjectures.BenGreen.BinaryStepCount.Pack064
import Conjectures.BenGreen.BinaryStepCount.Pack065
import Conjectures.BenGreen.BinaryStepCount.Pack066

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CascadeLowReadout.lean
section
open Filter MeasureTheory
open scoped Topology
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))

def lowReadComplex {α : Type*}
    (x : ((LowCascadeIndex α × Bool) × Fin 3) → ℝ) (i : LowCascadeIndex α) (a : Fin 3) : ℂ :=
  ⟨x ((i,false),a),x ((i,true),a)⟩

theorem measurable_lowReadComplex {α : Type*} (i : LowCascadeIndex α) (a : Fin 3) :
    Measurable (fun x => lowReadComplex x i a) := by
  have h : Continuous (fun x : ℝ × ℝ => Complex.mk x.1 x.2) := Complex.equivRealProdCLM.symm.continuous
  let q (x : ((LowCascadeIndex α × Bool) × Fin 3) → ℝ) : ℝ × ℝ := (x ((i,false),a),x ((i,true),a))
  have hq : Measurable q := (measurable_pi_apply ((i,false),a)).prodMk (measurable_pi_apply ((i,true),a))
  change Measurable ((fun x : ℝ × ℝ => Complex.mk x.1 x.2) ∘ q)
  exact h.measurable.comp hq

theorem lowReadComplex_read {α : Type*} (x : PhaseObservationIndex α × Fin 3 → ℂ)
    (i : LowCascadeIndex α) (a : Fin 3) :
    lowReadComplex (cascadeLowReal x) i a = x (lowCascadeSlot i,a) := by
  apply Complex.ext <;> rfl

noncomputable def cascadeLowReadout (d : (CascadeWitnessIndex U N mark ε hε base) → ℕ → ℕ)
    (z : (CascadeCompPhase N U mark ε hε base r) × (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ)) (a : Fin 3) (j : (CascadeWitnessIndex U N mark ε hε base)) : ℂ :=
  lowReadComplex z.2 (.inl j) (progressionCountingRole a) *
    (witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j (phaseRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (progressionCountingRole a) z.1) *
      complexPathLimit (fun m => lowReadComplex z.2 (.inr (j,d j m)) (progressionCountingRole a)))

theorem measurable_cascadeLowReadout (d : (CascadeWitnessIndex U N mark ε hε base) → ℕ → ℕ) :
    Measurable (cascadeLowReadout N U mark ε hε base r d) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro j
  apply Measurable.mul ((measurable_lowReadComplex _ _).comp measurable_snd)
  apply Measurable.mul
  · exact ((continuous_witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j).comp
      ((continuous_pullbackPhase _ _ _ _).comp continuous_fst)).measurable
  · exact measurable_complexPathLimit.comp (Measurable.of_eval fun m =>
      (measurable_lowReadComplex _ _).comp measurable_snd)

theorem cascadeLowReadout_ae (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) (d : (CascadeWitnessIndex U N mark ε hε base) → ℕ → ℕ)
    (hd : ∀ᵐ z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) ∂(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))), ∀ (j : (CascadeWitnessIndex U N mark ε hε base)) (a : Fin 3),
      complexPathLimit (fun m => z.2 (.inr (j,d j m),a)) = z.2 (.inl (.inr j),a)) :
    (cascadeLowReadout N U mark ε hε base r d ∘
      fun z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) => (z.1.1,cascadeLowReal z.2)) =ᵐ[(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))]
      (fun z a => (cascadeMarkedReadout N U mark ε hε base r z a).1) := by
  filter_upwards [hd] with z hz
  funext a j
  simp only [Function.comp_apply,cascadeLowReadout,lowReadComplex_read,lowCascadeSlot,hz]
  rfl

end Green17.PhaseHaar
end

