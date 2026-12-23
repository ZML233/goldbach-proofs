import Mathlib
import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Goldbach.BsdClosureExportTowerV2
import Conjectures.Bsd.ClosureExportTowerBridge.GeoA
import Conjectures.Bsd.ClosureExportTowerBridge.GeoB
import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

noncomputable section

namespace Conjectures.Bsd

open scoped Quaternion

/-- BSD-desk TOWER bridge export carrier: source QSubring.qRatI_subset_denom
(EC/Tower/Integral.lean:154-158), Mathlib-only form. qRatI is inlined as
{ x | exists a b : Rat, (a : H) + (b : H) * qi = x }, qIntI as
{ x | exists a b : Int, (a : H) + (b : H) * qi = x }, qi := <0, 1, 0, 0>,
and denom (nonZeroDivisors Nat) is inlined as exists n <> 0 with n smul x in qIntI. -/
theorem ClosureExportTowerBridge :
    ∀ (x : Quaternion ℝ),
      (∃ a b : ℚ, (a : Quaternion ℝ) + (b : Quaternion ℝ) * (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = x) →
      ∃ n : ℕ, n ≠ 0 ∧
        ∃ c d : ℤ, (c : Quaternion ℝ) + (d : Quaternion ℝ) * (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = n • x := by
  intro x hx
  rcases hx with ⟨a, b, rfl⟩
  refine ⟨a.den * b.den, Nat.mul_ne_zero a.den_ne_zero b.den_ne_zero,
    a.num * b.den, b.num * a.den, ?_⟩
  have ha : (a.den : ℝ) * (a : ℝ) = (a.num : ℝ) := by
    exact_mod_cast Rat.den_mul_eq_num a
  have hb : (b.den : ℝ) * (b : ℝ) = (b.num : ℝ) := by
    exact_mod_cast Rat.den_mul_eq_num b
  ext
  · simp [nsmul_eq_mul]
    linear_combination (b.den : ℝ) * ha.symm
  · simp [nsmul_eq_mul]
    linear_combination (a.den : ℝ) * hb.symm
  · simp [nsmul_eq_mul]
  · simp [nsmul_eq_mul]

end Conjectures.Bsd
