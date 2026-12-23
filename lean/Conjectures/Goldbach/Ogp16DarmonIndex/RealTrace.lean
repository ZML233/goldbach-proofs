import Conjectures.Goldbach.Ogp16DarmonIndex.RealBase

noncomputable section
namespace RM
open Matrix Module
variable {κ : Type} [Fintype κ] [DecidableEq κ]

open Polynomial NumberField
variable {L : Type} [Field L] [NumberField L]

omit [DecidableEq κ] in
theorem eigen_extension (ψ : L →ₐ[ℚ] Module.End ℂ (κ → ℂ)) (t : L)
    {z : ℂ} (hz : (ψ t).HasEigenvalue z) : ∃ σ : L →ₐ[ℚ] ℂ, σ t = z := by
  apply IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
  have h : (aeval (ψ t)) ((minpoly ℚ t).map (algebraMap ℚ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  have root := Module.End.hasEigenvalue_iff_isRoot.mp hz
  obtain ⟨r, hr⟩ := minpoly.dvd ℂ (ψ t) h
  rw [← eval_map_algebraMap, hr, eval_mul, root.eq_zero, zero_mul]

theorem real_embedding_root [IsTotallyReal L] (t : L) (z : ℂ)
    (h : ∃ σ : L →ₐ[ℚ] ℂ, σ (-t^2) = z^2) : z.re = 0 := by
  obtain ⟨σ, hσ⟩ := h
  have him : (σ t).im = 0 := Complex.conj_eq_iff_im.mp
    (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal σ.toRingHom) t)
  have eq : z ^ 2 = (Complex.I * σ t) ^ 2 := by
    rw [← hσ, map_neg, map_pow, mul_pow, Complex.I_sq, neg_one_mul]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with rfl|rfl <;> simp [Complex.mul_re, him]

theorem trace_zero [IsTotallyReal L] (φ : L →ₐ[ℚ] Matrix κ κ ℚ)
    {j : Matrix κ κ ℝ} (hj : j * j = -1) (hc : ∀ x, Commute j (real (φ x)))
    (t : L) : (j * real (φ t)).trace = 0 := by
  let r : Matrix κ κ ℚ →ₐ[ℚ] Matrix κ κ ℝ := (Rat.castHom ℝ).mapMatrix.toRatAlgHom
  let u : Matrix κ κ ℝ →ₐ[ℚ] Matrix κ κ ℂ := Complex.ofRealHom.mapMatrix.toRatAlgHom
  let w : Matrix κ κ ℂ →ₐ[ℚ] Module.End ℂ (κ → ℂ) :=
    (toLinAlgEquiv' : Matrix κ κ ℂ ≃ₐ[ℂ] _).toAlgHom.restrictScalars ℚ
  let M := j * real (φ t)
  have hM : M ^ 2 = r (φ (-t ^ 2)) := by
    have he : Commute j (r (φ t)) := hc t
    change (j * r (φ t)) ^ 2 = _
    rw [he.mul_pow, sq j, hj, neg_one_mul, map_neg, map_pow, map_neg, map_pow]
  have ht : (u M).trace = (M.trace : ℂ) := by
    simp [u, trace, diag_apply, RingHom.mapMatrix_apply]
  change M.trace = 0
  rw [← Complex.ofReal_re (M.trace), ← ht, Matrix.trace_eq_sum_roots_charpoly]
  change Complex.reAddGroupHom _ = 0
  rw [AddMonoidHom.map_multiset_sum]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  have eig : (w (u M)).HasEigenvalue z := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    change (toLin' (u M)).charpoly.IsRoot z
    rw [charpoly_toLin']
    exact (mem_roots (charpoly_monic _).ne_zero).mp hz
  apply real_embedding_root t z
  apply eigen_extension (w.comp (u.comp (r.comp φ)))
  change (w (u (r (φ _)))).HasEigenvalue _
  rw [← hM, map_pow, map_pow]
  exact eig.pow 2

end RM
end
