import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedActual3
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedPairExact6
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedSelectorAssembly4

section
-- SharedSelectorCertified4
open Polynomial
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem selector_certified (ψ:K→ℂ) : DSWSharedEnd.selector ψ :=
  selector_of_pairNorm ψ (SharedRecip3.sample_via_pairs ψ) SharedRecip3.rowF
   SharedRecip3.rowF_bound (SharedRecip3.pairValue_norm ψ)
end Score4DSW
end
end
