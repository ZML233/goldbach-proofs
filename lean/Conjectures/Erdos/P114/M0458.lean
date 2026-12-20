import Conjectures.Erdos.P114.M0443
import Conjectures.Erdos.P114.M0237
import Conjectures.Erdos.P114.M0425
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ
theorem measurable_polynomialAngularCount (P : ℂ[X]) :
    Measurable (fun v : ℝ × (ℝ × ℝ) => polynomialAngularCount P v.1 v.2.1 v.2.2) := by
  apply measurable_zero_count
  dsimp [Function.uncurry]
  fun_prop
theorem polynomialAngularCount_eq_intersections (P : ℂ[X]) (φ θ h : ℝ) :
    polynomialAngularCount P φ θ h =
      curveIntersectionCount (affineRealInverse P 0
        (Complex.exp ((φ : ℂ) * Complex.I))) θ h := by
  have he : affineRealInverse P 0 (Complex.exp ((φ : ℂ) * Complex.I)) =
      {z : ℂ | ((C (Complex.exp (-(φ : ℂ) * Complex.I)) * P).eval z).im = 0} := by
    ext z
    simp only [affineRealInverse, Set.mem_preimage, Set.mem_ofPred_eq,
      affine_real_membership _ _ _ (Complex.exp_ne_zero _), sub_zero,
      eval_mul, eval_C]
    rw [← Complex.exp_neg, neg_mul]
  rw [he, polynomial_intersection_count_eq]
  unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters
  simp only [eval_mul, eval_C]
theorem polynomialAngularCount_ae_le (P : ℂ[X]) (hn : 0 < P.natDegree) (φ : ℝ) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, polynomialAngularCount P φ θ h ≤ P.natDegree := by
  let Q : ℂ[X] := C (Complex.exp (-(φ : ℂ) * Complex.I)) * P
  have hdeg : Q.natDegree = P.natDegree := natDegree_C_mul (Complex.exp_ne_zero _)
  filter_upwards [ae_polynomial_intersection_bound_general Q (by simpa [hdeg] using hn)]
    with θ hθ
  intro h
  have he : polynomialAngularCount P φ θ h =
      curveIntersectionCount {z : ℂ | (Q.eval z).im = 0} θ h := by
    rw [polynomial_intersection_count_eq]
    unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters Q
    simp only [eval_mul, eval_C]
  rw [he, ← hdeg]
  exact hθ h
set_option maxHeartbeats 1000000 in
theorem polynomialAngularCount_ae_le_reordered (P : ℂ[X]) (hn : 0 < P.natDegree) :
    ∀ᵐ θ : ℝ, ∀ᵐ h : ℝ, ∀ᵐ φ : ℝ,
      polynomialAngularCount P φ θ h ≤ P.natDegree := by
  have hm : MeasurableSet {v : ℝ × (ℝ × ℝ) |
      polynomialAngularCount P v.1 v.2.1 v.2.2 ≤ P.natDegree} :=
    measurableSet_le (measurable_polynomialAngularCount P) measurable_const
  have hh : ∀ᵐ φ : ℝ, ∀ᵐ v : ℝ × ℝ,
      polynomialAngularCount P φ v.1 v.2 ≤ P.natDegree := by
    apply Eventually.of_forall
    intro φ
    have hmφ : MeasurableSet {v : ℝ × ℝ |
        polynomialAngularCount P φ v.1 v.2 ≤ P.natDegree} := by
      have hslice := hm.preimage (show Measurable (fun v : ℝ × ℝ => (φ, v)) by fun_prop)
      exact hslice
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae hmφ).mpr
    filter_upwards [polynomialAngularCount_ae_le P hn φ] with θ hθ
    exact Eventually.of_forall hθ
  have hs := (Measure.ae_ae_comm hm).mp hh
  rw [Measure.volume_eq_prod] at hs
  exact Measure.ae_ae_of_ae_prod hs
end EHP
