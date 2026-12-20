import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Squares
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Control
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Prices
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.BBExpand
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.ClosedRows

namespace L2c07

theorem lower_bound (hb : EXBrick.SW613.brickReady) : CubicStudy.CountBound :=
  Ordered.count_of_logged (L2cAlt.closed_root LFunction_eq_zero_re)
    (L2cAlt.closed_rows (L2cCurve.all_prices L2cCurve.expandBB LFunction_eq_zero_re))
    (Pack.Dense.control hb) (square_bound WangSieve.sing_half)
    (fun _ => scale_pos WangSieve.sing_half)

end L2c07
