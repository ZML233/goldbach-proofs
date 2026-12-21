import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.CountCore
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Dispatch
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowError
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.HighError

noncomputable section
namespace L4Edge
open Filter Goldbach.Dyadic2k.HighModulus

theorem count_upper (hgrh : DirichletGRH) {m E a b : ℝ} (hm : 1/3 < m) (hm' : m ≤ 0.361)
    (ha : 0.3328 ≤ a) (hab : a < b) (hb : b + 0.0003 ≤ m)
    (hE : 0 ≤ E) (hcost : Budget m E) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      L2c07.Ordered.count N [(a,b)] ≤ (1+E) * Real.log (b/a) *
        L2cCurve.feeR (0.5709-b) true + ε := by
  refine count_of_errors hm hm' ha hab hb hE hcost ?_ ?_ ?_
  · intro J ε he
    simpa only [hbT,show (49999/100000:ℝ) = 0.49999 by norm_num] using
      low_error hgrh hm hm' J ε he
  · intro J ε he
    exact high_error hgrh hm hm' J he
  · intro η hη hη'
    exact ready_edge hm hm' ha hab hb hη hη'

end L4Edge
end
