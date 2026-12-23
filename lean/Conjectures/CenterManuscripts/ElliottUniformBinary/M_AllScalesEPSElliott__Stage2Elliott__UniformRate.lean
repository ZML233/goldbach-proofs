import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Stage2Elliott__ProgressionBounds
import Mathlib
namespace AllScalesEPSElliott
open Real
noncomputable section

 
def ElliottUnnormalizedRate (A lam C : ℝ) : Prop :=
  ∀ (X : ℝ), 3 ≤ X → ∀ f g : ℕ → ℂ,
    IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (elliottScaleL A (1/40) f X)^(1/100 : ℝ) →
    1 ≤ l → (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ C*(elliottScaleL A (1/40) f X)^(-lam)

end
end AllScalesEPSElliott
