module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.BareLog
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity

section

public section

namespace DiameterSix.BareWings
open Finset DiameterSix.Series
open scoped BigOperators
noncomputable section


abbrev clusterPoly (k : ℕ) : Polynomial ℚ :=
  1 + Polynomial.C ((k : ℚ) + 1) * Polynomial.X

abbrev poolPoly (H : Multiset ℕ) : Polynomial ℚ := (H.map clusterPoly).prod

abbrev clusterLog (k : ℕ) : PS := unitLog (clusterPoly k : PS)

abbrev poolLog (H : Multiset ℕ) : PS := (H.map clusterLog).sum

@[simp] theorem poolPoly_cons (k : ℕ) (H : Multiset ℕ) :
    poolPoly (k ::ₘ H) = clusterPoly k * poolPoly H := by simp [poolPoly]

private theorem cluster_constant (k : ℕ) : cc (clusterPoly k : PS) = 1 := by
  simp [cc, clusterPoly]

theorem pool_constant (H : Multiset ℕ) : cc (poolPoly H : PS) = 1 := by
  induction H using Multiset.induction_on with
  | empty => simp [poolPoly]
  | cons k H ih =>
    rw [poolPoly_cons, Polynomial.coe_mul, map_mul, cluster_constant, ih, one_mul]

theorem poolLog_eq (H : Multiset ℕ) : poolLog H = unitLog (poolPoly H : PS) := by
  induction H using Multiset.induction_on with
  | empty =>
    apply PowerSeries.derivative.ext
    · simp [poolLog, poolPoly, unitLog, deriv]
    · simp [poolLog, poolPoly, unitLog]
  | cons k H ih =>
    rw [poolPoly_cons, Polynomial.coe_mul, unitLog_mul _ _ (cluster_constant _) (pool_constant _)]
    simpa [poolLog, clusterLog] using congrArg (fun b => clusterLog k + b) ih

theorem poolLog_constant (H : Multiset ℕ) : cc (poolLog H) = 0 := by
  rw [poolLog_eq, unitLog, const_primitive]

theorem pool_negativeExp (H : Multiset ℕ) : negativeExp (poolLog H) = (poolPoly H : PS)⁻¹ := by
  rw [poolLog_eq, exp_log _ (pool_constant _)]

private def clusterRoot (k : ℕ) : ℚ := -((k : ℚ) + 1)⁻¹

private theorem cluster_roots (k : ℕ) : (clusterPoly k).roots = {clusterRoot k} := by
  let u : ℚˣ := Units.mk0 ((k : ℚ) + 1) (by positivity)
  simpa [u, clusterPoly, clusterRoot, add_comm] using
    Polynomial.roots_C_mul_X_add_C_of_IsUnit (1 : ℚ) u

private theorem pool_roots (H : Multiset ℕ) : Polynomial.roots (poolPoly H) = H.map clusterRoot := by
  induction H using Multiset.induction_on with
  | empty => simp [poolPoly]
  | cons k H ih =>
    have hN (M : Multiset ℕ) : poolPoly M ≠ 0 := by
      intro h
      have hn := pool_constant M
      simp [h] at hn
    rw [poolPoly_cons, Polynomial.roots_mul ((poolPoly_cons k H) ▸ hN (k ::ₘ H)), cluster_roots, ih]
    simp

theorem poolPoly_injective : Function.Injective poolPoly := by
  intro P Q h
  have hr := congrArg Polynomial.roots h
  rw [pool_roots, pool_roots] at hr
  apply Multiset.map_injective (f := clusterRoot) _ hr
  intro m n he
  simpa [clusterRoot] using he

theorem poolLog_injective : Function.Injective poolLog := by
  intro P Q h
  rw [poolLog_eq, poolLog_eq] at h
  exact poolPoly_injective (Polynomial.coe_inj.mp
    (unitLog_injective (pool_constant P) (pool_constant Q) h))

end
end DiameterSix.BareWings
end
end
