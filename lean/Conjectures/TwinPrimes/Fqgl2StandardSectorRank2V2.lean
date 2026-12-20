import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.TwinPrimes.Fqgl2StandardSectorRank2V2 : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let A := Polynomial F
      ∀ (M : Matrix (Fin 2) (Fin 2) A),
        M.det ≠ 0 →
        ∃ (U : Matrix (Fin 2) (Fin 2) A),
          IsUnit U.det ∧
          (U * M) 1 0 = 0 ∧
          ((U * M) 0 1 = 0 ∨ ((U * M) 0 1).natDegree < ((U * M) 1 1).natDegree)) := by
  classical
  intro F _ _ _odd A M hM
  let g : Polynomial F := EuclideanDomain.gcd (M 0 0) (M 1 0)
  let x : Polynomial F := EuclideanDomain.gcdA (M 0 0) (M 1 0)
  let y : Polynomial F := EuclideanDomain.gcdB (M 0 0) (M 1 0)
  obtain ⟨a, ha⟩ := (show g ∣ M 0 0 from EuclideanDomain.gcd_dvd_left _ _)
  obtain ⟨b, hb⟩ := (show g ∣ M 1 0 from EuclideanDomain.gcd_dvd_right _ _)
  let r : Polynomial F := a * M 1 1 - b * M 0 1
  have hd : M.det = g * r := by
    rw [Matrix.det_fin_two, ha, hb]
    dsimp only [r]
    ring
  have hg : g ≠ 0 := fun h => hM (hd.trans (by rw [h, zero_mul]))
  have hr : r ≠ 0 := fun h => hM (hd.trans (by rw [h, mul_zero]))
  have bez : a * x + b * y = 1 := by
    have h : g = M 0 0 * x + M 1 0 * y := EuclideanDomain.gcd_eq_gcd_ab _ _
    rw [ha, hb, mul_assoc, mul_assoc, ← mul_add] at h
    exact mul_left_cancel₀ hg (h.symm.trans (mul_one g).symm)
  let s : Polynomial F := x * M 0 1 + y * M 1 1
  let t : Polynomial F := s / r
  let U : Matrix (Fin 2) (Fin 2) (Polynomial F) := !![x+b*t, y-a*t; -b, a]
  have hu : U.det = 1 := by
    rw [Matrix.det_fin_two]
    change (x+b*t) * a - (y-a*t) * (-b) = 1
    rw [← bez]
    ring
  have h11 : (U * M) 1 1 = r := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change -b * M 0 1 + a * M 1 1 = r
    dsimp only [r]
    ring
  have h01 : (U * M) 0 1 = s % r := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, EuclideanDomain.mod_eq_sub_mul_div]
    change (x+b*t) * M 0 1 + (y-a*t) * M 1 1 = s - r * t
    dsimp only [s, r, t]
    ring
  refine ⟨U, hu.symm ▸ isUnit_one, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change -b * M 0 0 + a * M 1 0 = 0
    rw [ha, hb]
    ring
  · rw [h01, h11]
    by_cases hz : s % r = 0
    · exact Or.inl hz
    · exact Or.inr (Polynomial.natDegree_lt_natDegree hz (Polynomial.degree_mod_lt s hr))
