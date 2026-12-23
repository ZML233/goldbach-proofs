import Conjectures.Goldbach.Ogp16DarmonIndex.RealBase

noncomputable section

namespace RM

open Matrix Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {L : Type} [Field L] [NumberField L]

namespace TraceProjection

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : Basis ι ℚ L)

lemma repr_eq_trace (t : L) (i : ι) :
    B.repr t i = Algebra.trace ℚ L (t * B.traceDual i) := by
  simpa only [Basis.traceDual_traceDual, Algebra.traceForm_apply] using
    B.traceDual.traceDual_repr_apply t i

lemma dual_sum : ∑ i, B.traceDual i * B i = 1 := by
  apply B.traceDual.repr.injective
  ext k
  rw [Basis.traceDual_repr_apply, Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace B (B k), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, repr_eq_trace]
  congr 1
  rw [mul_comm _ (B k), mul_comm (B.traceDual i) (B i), mul_assoc]

variable (φ : L →ₐ[ℚ] Matrix κ κ ℚ) (x : Matrix κ κ ℚ)

def project : Matrix κ κ ℚ :=
  ∑ i, φ (B i) * x * φ (B.traceDual i)

lemma preserves_commute {a : Matrix κ κ ℚ} (ha : ∀ t, Commute a (φ t)) (hx : Commute x a) :
    Commute (project B φ x) a := by
  apply Commute.sum_left
  exact fun i _ => ((ha _).symm.mul_left hx).mul_left (ha _).symm

lemma central (t : L) : Commute (project B φ x) (φ t) := by
  change (∑ i, φ (B i) * x * φ (B.traceDual i)) * φ t =
    φ t * (∑ i, φ (B i) * x * φ (B.traceDual i))
  rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, B.repr (t * B k) i • (φ (B i) * x * φ (B.traceDual k)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← map_mul, ← B.traceDual.sum_repr (B.traceDual i * t),
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, mul_smul_comm, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
        repr_eq_trace, mul_assoc (B.traceDual i) t, mul_comm (B.traceDual i)]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← map_mul]
      conv_rhs => rw [← B.sum_repr (t * B k), map_sum, Finset.sum_mul, Finset.sum_mul]
      simp only [map_smul, smul_mul_assoc]

lemma preserves_trace {j : Matrix κ κ ℝ} (hj : ∀ t, Commute j (real (φ t))) :
    (j * real (project B φ x)).trace = (j * real x).trace := by
  let ρ : Matrix κ κ ℚ →+* Matrix κ κ ℝ := (algebraMap ℚ ℝ).mapMatrix
  have one_sum : ∑ i, ρ (φ (B.traceDual i * B i)) = 1 := by
    rw [← map_sum, ← map_sum, dual_sum, map_one, map_one]
  change (j * ρ (project B φ x)).trace = (j * ρ x).trace
  calc
    _ = (j * ((∑ i, ρ (φ (B.traceDual i * B i))) * ρ x)).trace := by
      rw [project, map_sum, Finset.mul_sum, Matrix.trace_sum, Finset.sum_mul,
        Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : j * ρ (φ (B.traceDual i)) = ρ (φ (B.traceDual i)) * j := (hj _).eq
      rw [map_mul, map_mul, map_mul, map_mul, Matrix.trace_mul_cycle' j,
        ← mul_assoc, ← hc, mul_assoc, mul_assoc]
    _ = _ := by rw [one_sum, one_mul]

end TraceProjection

theorem trace_of_pair_aux
    (φ : L →ₐ[ℚ] Matrix κ κ ℚ)
    {a b x : Matrix κ κ ℚ} (ha : ∀ t, Commute a (φ t)) (hb : ∀ t, Commute b (φ t))
    (dc : ∀ z, (∀ t, Commute z (φ t)) → Commute z a → Commute z b → ∃ t, z = φ t)
    (xa : Commute x a) (xb : Commute x b)
    {j : Matrix κ κ ℝ} (hj : ∀ t, Commute j (real (φ t)))
    (vanish : ∀ t, (j * real (φ t)).trace = 0) : (j * real x).trace = 0 := by
  let B := Module.finBasis ℚ L
  obtain ⟨t, ht⟩ := dc (TraceProjection.project B φ x) (TraceProjection.central B φ x)
    (TraceProjection.preserves_commute B φ x ha xa)
    (TraceProjection.preserves_commute B φ x hb xb)
  rw [← TraceProjection.preserves_trace B φ x hj, ht, vanish]

end RM
end
