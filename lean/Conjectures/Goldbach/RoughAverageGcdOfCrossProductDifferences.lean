import Conjectures.Goldbach.RoughAverageGcdOfCrossProductDifferences.Box


theorem Conjectures.Goldbach.RoughAverageGcdOfCrossProductDifferences : (by
  classical
  exact
    ∀ X B H Z : ℕ, 1 ≤ X → 1 ≤ B → 1 ≤ H → 1 ≤ Z →
    let U := (Finset.Icc 1 X).product ((Finset.Icc 1 B).product (Finset.Icc 1 H))
    let P := X * B * H
    let L := 1 + Real.log (P : ℝ)
    let D := fun u v : ℕ × ℕ × ℕ =>
      Nat.dist (u.2.2 * v.2.1 * v.1) (v.2.2 * u.2.1 * u.1)
    (((U.product U).filter (fun p => D p.1 p.2 = 0)).card : ℝ) ≤
        (P : ℝ) * L^8 ∧
    (∑ u ∈ U, ∑ v ∈ U, ∑ q ∈ Finset.Ico Z (2*Z),
      (Nat.gcd (D u v) q : ℝ) / (q : ℝ)) ≤
        (P : ℝ) * L^8 * ((Z : ℝ) + 4 * (P : ℝ))) := by
  intro X B H Z hX hB hH hZ
  exact BoxGcd.mainBox (X:=X) (B:=B) (H:=H) (Nat.mul_le_mul (Nat.mul_le_mul hX hB) hH) hZ
