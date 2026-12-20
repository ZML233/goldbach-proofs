import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.CuboidReduction
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.TwoDescent
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicLog

/-!
# Irreducibility of Sharipov's Second Cuboid Polynomial

Proves `Conjectures.MathEncyclopedia.CuboidPolynomialTwo` following the algebraic reduction
to the genus-2 hyperelliptic curve `C` and genus-5 curve `X` (`CuboidReduction`),
explicit 2-descent and Kummer-surface height descent establishing `rank J(ℚ) ≤ 1` (`TwoDescent`),
and singularity-free 3-adic Chabauty-Coleman uniqueness on `C` and `X` (`ThreeAdicLog`),
inspired by Valery Asiryan's proof (arXiv:2610.25319) with a self-contained formalization.
-/

theorem Conjectures.MathEncyclopedia.CuboidPolynomialTwo : (by
  classical
  exact
    ∀ x y : ℕ, x.Coprime y → 0 < x → 0 < y → x ≠ y → let a : ℤ := x; let b : ℤ := y; Irreducible (Polynomial.X ^ 10 + Polynomial.C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * Polynomial.X ^ 8 + Polynomial.C ((b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8)) * Polynomial.X ^ 6 - Polynomial.C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * Polynomial.X ^ 4 - Polynomial.C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * Polynomial.X ^ 2 - Polynomial.C (b ^ 10 * a ^ 10))) := by
  intro x y hcop hx hy hne
  have hrank : Conjectures.MathEncyclopedia.CuboidPolynomialTwo.RankLeOneOnFZ :=
    Conjectures.MathEncyclopedia.CuboidPolynomialTwo.rankLeOneOnFZ_of_A_inf
      Conjectures.MathEncyclopedia.CuboidPolynomialTwo.A_z_infinite_order
  have hC := Conjectures.MathEncyclopedia.CuboidPolynomialTwo.C_rat_points_of_rank_le_one hrank
  have hX := Conjectures.MathEncyclopedia.CuboidPolynomialTwo.X_rat_points_of_rank_le_one hrank
  exact Conjectures.MathEncyclopedia.CuboidPolynomialTwo.cuboid_irreducible_of_C_and_X
    hC hX x y hcop hx hy hne
