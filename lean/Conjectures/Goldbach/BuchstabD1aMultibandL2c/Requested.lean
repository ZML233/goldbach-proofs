import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Contract
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Logged
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Weighted
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.CountSaving

section
noncomputable section
namespace L2cAlt
open L2cCurve WangSieve

def remainder (N : ℕ) : Finset ℕ := primeInputs N \ BB.Count.pool N

def Requested : Prop :=
  ∀ (l : Box) (g : ℝ) (up mix : Bool), Leaf l g up mix →
    if mix then
      Estimate BB.Count.pool (L2c07.Ordered.T l) 0.99899 (vol l) g up ∧
      (ValidR (0.49478 - center l) up →
        Estimate remainder (L2c07.Ordered.T l) 0.00101 (vol l) (0.49478 - center l) up)
    else Estimate primeInputs (L2c07.Ordered.T l) 1 (vol l) g up

end L2cAlt
end
end
