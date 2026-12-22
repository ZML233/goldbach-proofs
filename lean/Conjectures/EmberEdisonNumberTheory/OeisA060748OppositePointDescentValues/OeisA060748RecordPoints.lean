import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

def cubeSumWeierstrass (m : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -432 * m ^ 2⟩

private theorem cubeSumWeierstrass_discriminant_ne_zero {m : ℚ} (hm : m ≠ 0) :
    (cubeSumWeierstrass m).Δ ≠ 0 := by
  have hΔ : (cubeSumWeierstrass m).Δ = -27 * (4 * (-432 * m ^ 2)) ^ 2 := by
    norm_num [cubeSumWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _
    (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ hm))))

private noncomputable def shortModelPoint {m : ℚ} (hm : m ≠ 0) (a : ℚ × ℚ)
    (ha : a.2 ^ 2 = a.1 ^ 3 - 432 * m ^ 2) : (cubeSumWeierstrass m).toAffine.Point := by
  refine .some a.1 a.2 ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (cubeSumWeierstrass_discriminant_ne_zero hm)).mp ?_)
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa [cubeSumWeierstrass, sub_eq_add_neg, neg_mul] using ha

def record6Coords : Fin 6 → ℚ × ℚ :=
  ![(78315844, 693065737916),
    (13203364 / 25, 40494717388 / 125),
    (43589188 / 121, 88167543092 / 1331),
    (47151649 / 25, 322752721607 / 125),
    (160838929 / 400, 1203995988217 / 8000),
    (301868692 / 841, 1519818430220 / 24389)]

theorem record6_equation (i : Fin 6) :
    (record6Coords i).2 ^ 2 = (record6Coords i).1 ^ 3 - 432 * (9902523 : ℚ) ^ 2 := by
  fin_cases i <;> norm_num [record6Coords]

noncomputable def record6Point (i : Fin 6) : (cubeSumWeierstrass 9902523).toAffine.Point :=
  shortModelPoint (by norm_num) (record6Coords i) (record6_equation i)

def record7Coords : Fin 7 → ℚ × ℚ :=
  ![(81524 / 93, 72349 / 93),
    (11259083 / 9651, -7359122 / 9651),
    (1063238 / 981, -495347 / 981),
    (168895040 / 162837, 49802773 / 162837),
    (285942823 / 314919, 231226544 / 314919),
    (13255455065 / 12664326, -1658531921 / 12664326),
    (862971197 / 884844, 531529987 / 884844)]

theorem record7_cube_sum (i : Fin 7) :
    (record7Coords i).1 ^ 3 + (record7Coords i).2 ^ 3 = 1144421889 := by
  fin_cases i <;> norm_num [record7Coords]

def record7ShortCoords (i : Fin 7) : ℚ × ℚ :=
  let (x, y) := record7Coords i
  let m : ℚ := 1144421889
  (12 * m / (x + y), 36 * m * (x - y) / (x + y))

theorem record7_equation (i : Fin 7) :
    (record7ShortCoords i).2 ^ 2 = (record7ShortCoords i).1 ^ 3 - 432 * (1144421889 : ℚ) ^ 2 := by
  fin_cases i <;> norm_num [record7ShortCoords, record7Coords]

noncomputable def record7Point (i : Fin 7) : (cubeSumWeierstrass 1144421889).toAffine.Point :=
  shortModelPoint (by norm_num) (record7ShortCoords i) (record7_equation i)

def record8Coords : Fin 8 → ℚ × ℚ :=
  ![(1079754316, 5909735311264),
    (2579128204, 126222744727808),
    (6716689996, 549356275889056),
    (8746272844, 817216147010528),
    (12633038716, 1419481965027664),
    (1214093521, 23783909305031),
    (1502372041, 46552218884261),
    (5468797489, 402908772015287)]

theorem record8_equation (i : Fin 8) :
    (record8Coords i).2 ^ 2 = (record8Coords i).1 ^ 3 - 432 * (1683200989470 : ℚ) ^ 2 := by
  fin_cases i <;> norm_num [record8Coords]

noncomputable def record8Point (i : Fin 8) : (cubeSumWeierstrass 1683200989470).toAffine.Point :=
  shortModelPoint (by norm_num) (record8Coords i) (record8_equation i)

end OEIS.A060748
