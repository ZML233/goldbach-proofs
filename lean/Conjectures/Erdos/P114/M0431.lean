import Conjectures.Erdos.P114.M0321
import Conjectures.Erdos.P114.M0420
noncomputable section
open Polynomial MeasureTheory Set
namespace EHP
def normalizedSliceDerivative (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C (p.natDegree : ℝ)⁻¹ * (realSlice p u h).derivative
theorem intersection_count_le_of_nonsplit_slice_derivative (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (θ h : ℝ) (hs : realSlice p (Complex.exp ((θ:ℂ)*Complex.I)) h ≠ 0)
    (hbad : ¬ (normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*Complex.I)) h).Splits) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree-2 : ℕ) := by
  let S := realSlice p (Complex.exp ((θ:ℂ)*Complex.I)) h
  have hsplit : ¬ S.derivative.Splits := by
    intro hS
    exact hbad ((Splits.C _).mul hS)
  have hmissing := real_root_count_add_two_le_of_not_splits _ hsplit
  have hR := S.card_roots_toFinset_le_derivative
  have hS := realSlice_natDegree_le p (Complex.exp ((θ:ℂ)*Complex.I)) h
  change S.natDegree ≤ p.natDegree at hS
  have hdeg := Polynomial.natDegree_iterate_derivative S 1
  rw [Function.iterate_one] at hdeg
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast (show S.roots.toFinset.card ≤ p.natDegree-2 by omega)
theorem lineDeficit_ge_nonsplit_slice_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (region : ℝ → ℝ → Prop)
    [DecidableRel region]
    (hregion : ∀ θ h, region θ h →
      ¬ (normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*Complex.I)) h).Splits) :
    (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if region θ h then (1:ENNReal) else 0) ≤
      ENNReal.ofReal (lineDeficit p) := by
  apply lineDeficit_ge_intersection_bound p hp (by omega) hc
  filter_upwards [ae_realSlice_ne_zero p hp (by omega)] with θ hθ
  intro h
  split_ifs with ht
  · rw [mul_one]
    exact two_le_missing_of_count_bound _ hn _
      (intersection_count_le_of_nonsplit_slice_derivative p hn θ h (hθ h) (hregion θ h ht))
  · simp
end EHP
