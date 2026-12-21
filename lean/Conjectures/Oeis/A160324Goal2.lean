import Mathlib
import Conjectures.Oeis.A160324Goal2.All
import Conjectures.Oeis.A160324Goal1
import Conjectures.Oeis.A240088
import Conjectures.Goldbach.Legendre1798ThreeSquareTheorem

-- SPDX-License-Identifier: Apache-2.0
-- Statement adapted by the desk from google-deepmind/formal-conjectures,
-- FormalConjectures/OEIS/160324.lean, conjecture 2.
-- The two ternary theorems and the three-square theorem below are the
-- community results cited by their qualified names. For four to eight
-- terms we slice the quadratic polynomial along a positive integral
-- linear form. The congruence certificates cover every orientation orbit.
-- For nine or more terms we use affine substitutions and spare coordinates.

namespace SeriesPolygonal

theorem source345 : Universal 1 := by
  intro n
  have h : 0 < Polygonal345.count n := Conjectures.Oeis.A240088 n
  obtain ⟨i,j,k,he⟩ := (Polygonal345.count_pos_iff n).mp h
  exact ⟨i,j,k,triangle_pack i j k (Polygonal345.tri i) (Polygonal345.pent k) n
    (Polygonal345.twice_tri i) (Polygonal345.twice_pent k) he⟩

theorem source456 : Universal 2 := by
  intro n
  have h : 0 < Polygonal456.count n := Conjectures.Oeis.A160324Goal1 n
  unfold Polygonal456.count at h
  simp only [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), Finset.mem_range] at h
  obtain ⟨i,_,j,_,k,_,he⟩ := h
  refine ⟨i,j,k,?_⟩
  rw [squareP]
  change i^2 + Polygonal456.poly 5 j + Polygonal456.poly 6 k = n
  split at he
  · assumption
  · exact False.elim (Nat.lt_irrefl 0 he)

end SeriesPolygonal

theorem Conjectures.Oeis.A160324Goal2 : (by
  classical
  exact
    let polygonalNumber (k x : ℕ) : ℕ :=
      (k - 2) * (x * (x - 1) / 2) + x
    ∀ m : ℕ, m>2 → ∀ n : ℕ, ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (x i)) := by
  exact SeriesPolygonal.finish (fun m f => ∑ i : Fin m, f i)
    (by intro f; simp) (fun _ f => Fin.sum_univ_succ f)
    SeriesPolygonal.source345 SeriesPolygonal.source456
    (SeriesPolygonal.transfer_three Conjectures.Goldbach.Legendre1798ThreeSquareTheorem)
