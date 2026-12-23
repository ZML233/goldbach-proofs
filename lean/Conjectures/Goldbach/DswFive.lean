import Conjectures.Goldbach.DswFive.Marks.Finish
import Conjectures.Goldbach.DswFive.Marks.FiveTotal
-- SPDX-License-Identifier: Apache-2.0
/- The composite right marks have negligible signed contribution in
   the interior. The remaining grid is bounded by integer ceilings. -/

theorem Conjectures.Goldbach.DswFive : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    (ringChar K = 5 ∧ q < 625) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ 206 / 1000000 + ε) := by
  intro K _ _ q S prime count hcond
  have hp : 5=5 ∨ 5=7 := by decide
  have ht : LatticeBound.tab 5 ≤ (206:ℝ)/1000000 :=
    (LatticeBound.tab_le hp LatticeBound.five).trans (by norm_num [TwinCert62.prec])
  exact LatticeBound.settle hp ht K hcond.1
