import Conjectures.Goldbach.BuchstabD1aMultibandL2c.InputBridge
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Tie
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Root

section
noncomputable section
namespace L2cAlt
open Filter WangSieve L2cCurve Goldbach.Dyadic2k.HighModulus

theorem closed_root (hgrh : DirichletGRH) :
    ∀ᶠ N : ℕ in atTop, Even N → 16.04164 ≤ L2c07.Ordered.root N := by
  filter_upwards [L2cCurve.root hgrh,eventually_gt_atTop 1] with N hm hn he
  have hb := base_positive hn
  rw [root_eq he,le_div_iff₀ hb]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) hb.le) (hm he)

theorem closed_rows (h : Requested) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      -11.4999 - ε ≤ L2c07.Ordered.signedRows (L2c07.Ordered.count N) :=
  priced suzuki_delay amp_positive plus_low (cell_input h)

theorem closed_rows_strong (h : Requested) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      -11.4994 - ε ≤ L2c07.Ordered.signedRows (L2c07.Ordered.count N) :=
  priced_strong suzuki_delay amp_positive plus_low (cell_input h)

end L2cAlt
end
end
