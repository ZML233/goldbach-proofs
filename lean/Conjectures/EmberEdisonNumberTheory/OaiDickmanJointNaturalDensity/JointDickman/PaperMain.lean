import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RationalThresholdsDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.Ordering
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronTailDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanFiniteMcdiarmid.JointDickman.Probability.FiniteMcDiarmidDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedSmoothFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.BrunUpperSieve
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeSelbergDelange
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeCharacterDischarge

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/ConditionalMain.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open PublishedInputs

section
variable
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceInput) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMV : MultiplicativeExponentialInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    (hBill : FiniteBinDistributionInput)

include hMR hMRT hKMT hFord hSD hSW hM hMP hMV hMC hBill

theorem jointDickmanLaw_of_published : JointDickmanLaw :=
  jointDickmanLaw_of_rational_fixedScale
    (rationalFixedScaleLaw_of_published hMR hMRT hKMT hFord hSD hSW hM hMP hMV hMC hBill)

theorem increasingOrderLaw_of_published : IncreasingOrderLaw :=
  increasingOrderLaw_of_jointDickmanLaw
    (jointDickmanLaw_of_published hMR hMRT hKMT hFord hSD hSW hM hMP hMV hMC hBill)

theorem decreasingOrderLaw_of_published : DecreasingOrderLaw :=
  decreasingOrderLaw_of_jointDickmanLaw
    (jointDickmanLaw_of_published hMR hMRT hKMT hFord hSD hSW hM hMP hMV hMC hBill)

theorem main_results_of_published :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw :=
  ⟨jointDickmanLaw_of_published hMR hMRT hKMT hFord hSD hSW hM hMP hMV hMC hBill,
    increasingOrderLaw_of_published hMR hMRT hKMT hFord hSD hSW hM hMP hMV hMC hBill,
    decreasingOrderLaw_of_published hMR hMRT hKMT hFord hSD hSW hM hMP hMV hMC hBill⟩

end
end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/DischargedMain.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open PublishedInputs

theorem main_results_after_mertens
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceInput) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMV : MultiplicativeExponentialInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    (hBill : FiniteBinDistributionInput) :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw :=
  main_results_of_published hMR hMRT hKMT hFord hSD hSW
    primeReciprocalMertensInput primeProductMertensInput hMV hMC hBill

theorem main_results_after_elementary_inputs
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceInput) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMV : MultiplicativeExponentialInput) (hBill : FiniteBinDistributionInput) :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw :=
  main_results_after_mertens hMR hMRT hKMT hFord hSD hSW hMV
    (fun _ M => finiteMcDiarmidInput M) hBill


theorem main_results_after_bin_distribution
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceInput) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMV : MultiplicativeExponentialInput) :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw :=
  main_results_after_elementary_inputs hMR hMRT hKMT hFord hSD hSW hMV
    finiteBinDistributionInput


theorem main_results_after_upper_sieve
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMV : MultiplicativeExponentialInput) :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw :=
  main_results_after_bin_distribution hMR hMRT hKMT fordUpperSieveInput hSD hSW hMV


theorem main_results_after_selberg_delange
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMV : MultiplicativeExponentialInput) :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw :=
  main_results_after_upper_sieve hMR hMRT hKMT squarefreeSelbergDelangeInput hSW hMV


theorem main_results_after_character_estimate
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceInput) (hMV : MultiplicativeExponentialInput) :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw :=
  main_results_after_selberg_delange hMR hMRT hKMT squarefreeCharacterEstimateInput hMV


theorem main_results_after_character_distance
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (_hMV : MultiplicativeExponentialInput) :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw := by
  have hJ : JointDickmanLaw := jointDickmanLaw_of_rational_fixedScale
    (rationalFixedScaleLaw_of_distance_divergence hMR hMRT characterDistanceDivergence
      fordUpperSieveInput squarefreeSelbergDelangeInput squarefreeCharacterEstimateInput
      primeReciprocalMertensInput primeProductMertensInput
      (fun _ M => finiteMcDiarmidInput M) finiteBinDistributionInput)
  exact ⟨hJ,increasingOrderLaw_of_jointDickmanLaw hJ,decreasingOrderLaw_of_jointDickmanLaw hJ⟩


theorem main_results_after_exponential_sums
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput) :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw := by
  have hJ : JointDickmanLaw := jointDickmanLaw_of_rational_fixedScale
    (rationalFixedScaleLaw_of_distance_divergence hMR hMRT characterDistanceDivergence
      fordUpperSieveInput squarefreeSelbergDelangeInput squarefreeCharacterEstimateInput
      primeReciprocalMertensInput primeProductMertensInput
      (fun _ M => finiteMcDiarmidInput M) finiteBinDistributionInput)
  exact ⟨hJ,increasingOrderLaw_of_jointDickmanLaw hJ,decreasingOrderLaw_of_jointDickmanLaw hJ⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/UnconditionalMain.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

theorem rationalFixedScaleLaw_unconditional : RationalFixedScaleLaw :=
  rationalFixedScaleLaw_of_distance_divergence_proved characterDistanceDivergence
    fordUpperSieveInput squarefreeSelbergDelangeInput squarefreeCharacterEstimateInput
    primeReciprocalMertensInput primeProductMertensInput
    (fun _ M => finiteMcDiarmidInput M) finiteBinDistributionInput

theorem jointDickmanLaw_unconditional : JointDickmanLaw :=
  jointDickmanLaw_of_rational_fixedScale rationalFixedScaleLaw_unconditional

theorem increasingOrderLaw_unconditional : IncreasingOrderLaw :=
  increasingOrderLaw_of_jointDickmanLaw jointDickmanLaw_unconditional

theorem decreasingOrderLaw_unconditional : DecreasingOrderLaw :=
  decreasingOrderLaw_of_jointDickmanLaw jointDickmanLaw_unconditional

theorem main_results_unconditional :
    JointDickmanLaw ∧ IncreasingOrderLaw ∧ DecreasingOrderLaw :=
  ⟨jointDickmanLaw_unconditional,increasingOrderLaw_unconditional,decreasingOrderLaw_unconditional⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/PaperMain.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickmanPaper

open Filter JointDickman
open scoped Topology

theorem joint_law (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Tendsto (realDensity (fun n =>
      (n.maxPrimeFac : ℝ) ≤ (n : ℝ) ^ a ∧ ((n + 1).maxPrimeFac : ℝ) ≤ (n : ℝ) ^ b))
      atTop (𝓝 (Erdos970.NumberTheoryLean.Dickman.rho (1 / a) *
        Erdos970.NumberTheoryLean.Dickman.rho (1 / b))) :=
  jointDickmanLaw_unconditional a b ha ha1 hb hb1

theorem increasing_order :
    Tendsto (realDensity (fun n => n.maxPrimeFac < (n + 1).maxPrimeFac))
      atTop (𝓝 (1 / 2)) :=
  increasingOrderLaw_unconditional

theorem decreasing_order :
    Tendsto (realDensity (fun n => (n + 1).maxPrimeFac < n.maxPrimeFac))
      atTop (𝓝 (1 / 2)) :=
  decreasingOrderLaw_unconditional

end JointDickmanPaper

end OAI

end
