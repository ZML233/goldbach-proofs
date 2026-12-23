import Mathlib
import Conjectures.Goldbach.Ogp16DarmonIndex

noncomputable section
namespace Large
open Matrix NumberField ProfiniteInt

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
    {R : Subring (RingOfIntegers L)} {j : Matrix κ κ ℝ}

/-- A totally real field acts with nonnegative trace of squares. -/
theorem trace_square (φ : L →ₐ[ℚ] Matrix κ κ ℚ) (t : L) :
    0 ≤ (RM.real (φ t) * RM.real (φ t)).trace := by
  let r : Matrix κ κ ℚ →ₐ[ℚ] Matrix κ κ ℝ := (Rat.castHom ℝ).mapMatrix.toRatAlgHom
  let u : Matrix κ κ ℝ →ₐ[ℚ] Matrix κ κ ℂ := Complex.ofRealHom.mapMatrix.toRatAlgHom
  let w : Matrix κ κ ℂ →ₐ[ℚ] Module.End ℂ (κ → ℂ) :=
    (toLinAlgEquiv' : Matrix κ κ ℂ ≃ₐ[ℂ] _).toAlgHom.restrictScalars ℚ
  let M := r (φ (t * t))
  change 0 ≤ (r (φ t) * r (φ t)).trace
  rw [← map_mul, ← map_mul]
  have ht : (u M).trace = (M.trace : ℂ) := by
    simp [u, trace, diag_apply, RingHom.mapMatrix_apply]
  change 0 ≤ M.trace
  rw [← Complex.ofReal_re M.trace, ← ht, Matrix.trace_eq_sum_roots_charpoly]
  change 0 ≤ Complex.reAddGroupHom _
  rw [AddMonoidHom.map_multiset_sum]
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  have eig : (w (u M)).HasEigenvalue z := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    change (toLin' (u M)).charpoly.IsRoot z
    rw [charpoly_toLin']
    exact (Polynomial.mem_roots (charpoly_monic _).ne_zero).mp hz
  obtain ⟨σ, eq⟩ := RM.eigen_extension (w.comp (u.comp (r.comp φ))) (t * t) eig
  have him : (σ t).im = 0 := Complex.conj_eq_iff_im.mp
    (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal σ.toRingHom) t)
  change 0 ≤ z.re
  rw [← eq, map_mul, Complex.mul_re, him, zero_mul, sub_zero]
  exact mul_self_nonneg _

theorem trace_end_square (hr : RM.Full R) (e : R ≃+* RM.End j)
    {D : Matrix κ κ ℤ} (hD : IsComplexTorusHom j j D) :
    0 ≤ (D.map (Int.cast : ℤ → ℝ) * D.map (Int.cast : ℤ → ℝ)).trace := by
  obtain ⟨φ, hφ⟩ := RM.extension hr e
  obtain ⟨a, ha⟩ := e.surjective ⟨D, hD⟩
  have hv := trace_square φ (algebraMap R L a)
  rw [hφ, ha, RM.real_rat] at hv
  exact hv

theorem balanced (hr : RM.Full R) (e : R ≃+* RM.End j) {E : Matrix κ κ ℤ}
    (he : IsRiemannForm j E) {M : Matrix κ κ ℤ} (h : IsComplexTorusHom j j M) :
    Mᵀ * E = E * M := by
  let D := E.det • M - E.adjugate * Mᵀ * E
  have hd := he.isComplexTorusHom_dual
  have hD : IsComplexTorusHom j j D :=
    (h.smul E.det).sub (((hd.adjugate he.det_ne_zero).mul h.transpose).mul hd)
  have eq : E * D = E.det • (E * M - Mᵀ * E) := by
    unfold D
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, Matrix.smul_mul, one_mul, Matrix.smul_mul, smul_sub]
  have sym : Dᵀ * E = -(E * D) := by
    have hs : (E * D)ᵀ = E * D := by
      rw [eq, transpose_smul, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
        he.transpose_eq, Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]
    rw [transpose_mul, he.transpose_eq, Matrix.mul_neg] at hs
    exact neg_eq_iff_eq_neg.mp hs
  let d := D.map (Int.cast : ℤ → ℝ)
  let Q := jᵀ * E.map (Int.cast : ℤ → ℝ)
  have adj : dᵀ * Q = Q * (-d) := by
    have hdj : dᵀ * jᵀ = jᵀ * dᵀ := by
      rw [← transpose_mul, ← transpose_mul]
      exact congrArg Matrix.transpose hD
    have hcast : dᵀ * E.map (Int.cast : ℤ → ℝ) = -(E.map (Int.cast : ℤ → ℝ) * d) := by
      have eq' := congrArg (fun A : Matrix κ κ ℤ => A.map (Int.cast : ℤ → ℝ)) sym
      simpa [Matrix.map_mul_intCast, Matrix.transpose_map, Matrix.map_neg, d] using eq'
    unfold Q
    rw [← Matrix.mul_assoc, hdj, Matrix.mul_assoc, hcast, Matrix.mul_neg,
      Matrix.mul_neg, Matrix.mul_assoc]
  have z : d = 0 := by
    by_contra hn
    have hp := he.posDef.trace_mul_adjoint_pos adj hn
    rw [Matrix.mul_neg, trace_neg, Left.neg_pos_iff] at hp
    exact (trace_end_square hr e hD).not_gt hp
  have hdz : D = 0 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (by simpa using z)
  rw [hdz, Matrix.mul_zero] at eq
  exact (sub_eq_zero.mp ((smul_eq_zero.mp eq.symm).resolve_left he.det_ne_zero)).symm

end Large
end
