import Conjectures.Goldbach.FcxSquareLarge.Builtn
import Conjectures.Goldbach.FcxSquareSum.Builtp
import Conjectures.Goldbach.FcxSquareSum.PositiveApply

/-
SPDX-License-Identifier: Apache-2.0
All three positions of a square, a cube and an odd high power.
The same reduced cubic certificates also cover the exponent 25.
-/

namespace PrimeCubic

theorem bound {p : ℕ} (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (x y z : ℕ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : x^2+y^3=z^p ∨ x^2+z^p=y^3 ∨ y^3+z^p=x^2) :
    max (x^2) (max (y^3) (z^p)) ≤ 902576261010649 := by
  have hAll := PositiveGrid.Verify.clear_all PositiveGrid.Verify.pdone PositiveGrid.Verify.pzero
  rcases he with h|h|h
  · have hu := PositiveGrid.power hAll hp hp' hx hy hz hxy hxz hyz h
    omega
  · have hu : y^3 ≤ 902576261010649 :=
      EndGrid.close LargeProfile.Extended.pos_table
        (HighGrid.Verify.clear_all HighGrid.Verify.ndone HighGrid.Verify.nzero)
        (EndGrid.Verify.clear_all EndGrid.Verify.ndone EndGrid.Verify.nzero)
        hp hp' hx hy hz hxy hxz hyz h (by omega) le_rfl (by omega)
    omega
  have hu := PositiveGrid.sum hAll hp hp' hx hy hz hxy hxz hyz h
  omega

end PrimeCubic

theorem Conjectures.Goldbach.FctCubeprime : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    ∀ p : ℕ, Nat.Prime p → 11 ≤ p → cut 3 p) := by
  intro cut p hp h
  exact PrimeCubic.bound h (.inl hp)
