import Conjectures.Goldbach.FctBalanced.Conclusion
import Conjectures.Goldbach.FctBalanced.Builtn
import Conjectures.Goldbach.FctBalanced.Builtp
import Conjectures.Goldbach.FctBalanced.ShortFullp
import Conjectures.Goldbach.FctBalanced.ShortZeroFullp

/-
SPDX-License-Identifier: Apache-2.0
Exclusion of primitive Fermat–Catalan triples above the cutoff in the
imbalanced region. The two finite checks are for the two ways of placing
the smaller term relative to the cube and the high power.
-/

namespace HighGrid

theorem complete : ∀ neg g, Clear neg g := by
  intro neg
  cases neg
  · exact Verify.clear_all Verify.pdone Verify.pzero
  exact Verify.clear_all Verify.ndone Verify.nzero

end HighGrid

theorem Conjectures.Goldbach.FctBalanced : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    16*(x^a)^4 < (z^c)^3 → False) := by
  exact Imbalanced.finish HighGrid.complete
    (ShortGrid.Verify.clear_all ShortGrid.Verify.pdone ShortGrid.Verify.pzero)
