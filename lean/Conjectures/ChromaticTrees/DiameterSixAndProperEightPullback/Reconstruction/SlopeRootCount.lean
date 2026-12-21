module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeRootPolynomial
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Multiset.Fintype

section

public section

namespace DiameterSix.Slope
open Polynomial
open scoped Polynomial
noncomputable section


theorem rootPolynomial_ne_zero {k : ℕ} (hk : 0 < k) : rootPolynomial k ≠ 0 := by
  intro e
  have degree : (rootPolynomial k).natDegree = k := natDegree_X_pow_sub_C (1 : ℚ)
  rw [e, natDegree_zero] at degree
  exact hk.ne' degree.symm

theorem root_count {F : Type*} [Field F] [Algebra ℚ F] {k : ℕ} (hk : 0 < k)
    (hs : ((rootPolynomial k).map (algebraMap ℚ F)).Splits) :
    Nat.card ((rootPolynomial k).rootSet F) = k := by
  classical
  let q := (rootPolynomial k).map (algebraMap ℚ F)
  have q_eq : q = (X : F[X]) ^ k - C 1 := by simp [q, rootPolynomial]
  have hkF : (k : F) ≠ 0 := by
    have hn : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    simpa only [map_natCast, map_zero] using (algebraMap ℚ F).injective.ne hn
  have deg : q.natDegree = k := by rw [q_eq, natDegree_X_pow_sub_C]
  have nz : q ≠ 0 := fun he => hk.ne' (by simpa [he] using deg.symm)
  have simple : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [count_roots]
    by_contra! hm
    have hr := (rootMultiplicity_pos nz).mp (by omega : 0 < q.rootMultiplicity a)
    have ha : a ≠ 0 := by
      intro he
      simp [IsRoot, q_eq, he, zero_pow hk.ne'] at hr
    have hdiv : X - C a ∣ q.derivative := by
      exact (dvd_pow_self _ (by omega : q.rootMultiplicity a - 1 ≠ 0)).trans
        (pow_sub_one_dvd_derivative_of_pow_dvd (pow_rootMultiplicity_dvd q a))
    have hd := dvd_iff_isRoot.mp hdiv
    have hv : q.derivative.eval a = (k : F) * a^(k-1) := by
      simp [q_eq, derivative_X_pow]
    exact (mul_ne_zero hkF (pow_ne_zero _ ha)) (hv.symm.trans hd)
  rw [Nat.card_eq_fintype_card]
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  change q.roots.toFinset.card = k
  rw [Multiset.toFinset_card_of_nodup simple, ← hs.natDegree_eq_card_roots]
  exact deg

end
end DiameterSix.Slope
end
end
