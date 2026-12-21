import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.ButheTable1

/- Adapted from rousong010, goldbach-proofs PR 8253, revision 02aeabcce67d. -/

namespace GoldbachRousongNumerics

def PsiErrorBound094Small : Prop :=
  ∀ (x : ℝ) (h11 : 11 < x)
    (h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)),
        |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x

theorem psi_error_bound_094 (htable : Table1Bounds) (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x :=
  psi_error_bound_094_table htable x h10 h19

theorem psi_error_bound_094_full (htable : Table1Bounds) (hsmallRange : PsiErrorBound094Small) (x : ℝ) (h11 : 11 < x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x := by
  rcases le_total x ((10 : ℝ) ^ (10 : ℕ)) with hsmall | hbig
  · exact hsmallRange x h11 hsmall
  · exact psi_error_bound_094_table htable x hbig h19

theorem psi_upper_094 (htable : Table1Bounds) (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Chebyshev.psi x - x ≤ (0.94 : ℝ) * Real.sqrt x :=
  (abs_le.mp (psi_error_bound_094 htable x h10 h19)).2

theorem psi_lower_094 (htable : Table1Bounds) (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x :=
  (abs_le.mp (psi_error_bound_094 htable x h10 h19)).1

theorem psi_upper_094_full (htable : Table1Bounds) (hsmallRange : PsiErrorBound094Small) (x : ℝ) (h11 : 11 < x) (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Chebyshev.psi x - x ≤ (0.94 : ℝ) * Real.sqrt x :=
  (abs_le.mp (psi_error_bound_094_full htable hsmallRange x h11 h19)).2

theorem psi_lower_094_full (htable : Table1Bounds) (hsmallRange : PsiErrorBound094Small) (x : ℝ) (h11 : 11 < x) (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x :=
  (abs_le.mp (psi_error_bound_094_full htable hsmallRange x h11 h19)).1

theorem psi_upper_094_small (hsmallRange : PsiErrorBound094Small) (x : ℝ) (h11 : 11 < x) (h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    Chebyshev.psi x - x ≤ (0.94 : ℝ) * Real.sqrt x :=
  (abs_le.mp (hsmallRange x h11 h10)).2

theorem psi_lower_094_small (hsmallRange : PsiErrorBound094Small) (x : ℝ) (h11 : 11 < x) (h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x :=
  (abs_le.mp (hsmallRange x h11 h10)).1

end GoldbachRousongNumerics
