import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Sum
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Prices
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.ClosedRows

noncomputable section
namespace L4Alt
open Filter WangSieve L2cCurve L2cAlt Goldbach.Dyadic2k.HighModulus

theorem closed_rows (hgrh : DirichletGRH) (h : Requested) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      -11.4764 - ε ≤ L2c07.Ordered.signedRows (L2c07.Ordered.count N) :=
  L4Nat.detailed (extra_input hgrh) (cell_input h)
    (estimates_of_delay suzuki_delay amp_positive plus_low)

end L4Alt
end
