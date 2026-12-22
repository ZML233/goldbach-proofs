import Conjectures.Kourovka.LaurentElementaryGeneration.FinishLift

noncomputable section

namespace LaurentSteps

namespace Finish

open Matrix Polynomial

/-- Clear all four denominators with the same power of the variable. -/
theorem clear_matrix (A : Mat R) :
    ∃ (n : ℕ) (B : Mat Poly), B.map toLaurent = (LaurentPolynomial.T n : R) • A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (X : Poly)) (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2)
  obtain ⟨n, hn⟩ := b.property
  have hh (i j : Fin 2) : ∃ p : Poly, toLaurent p = LaurentPolynomial.T n * A i j := by
    obtain ⟨p, hp⟩ := hb (i, j)
    refine ⟨p, ?_⟩
    rw [← hn, Algebra.smul_def, LaurentPolynomial.algebraMap_X_pow] at hp
    exact hp
  choose f hf using hh
  exact ⟨n, Matrix.of f, Matrix.ext fun i j => hf i j⟩

theorem elementary_of_det_one (hw : Wide) (hd : Descent) (A : Mat R) (ha : A.det = 1) :
    Elementary A := by
  obtain ⟨n, B, hB⟩ := clear_matrix A
  have hdet : B.det = X ^ (n * 2) := by
    apply Polynomial.toLaurent_injective
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hB, Matrix.det_smul, Fintype.card_fin, ha, mul_one,
      pow_mul, map_pow, Polynomial.toLaurent_X_pow]
  have hg := correctable_of_gen B (hd B _ hdet (hw B _ hdet))
  rw [hB] at hg
  have h := (correctable_scalar (LaurentPolynomial.T (-(n : ℤ)))).mul hg
  rw [Matrix.smul_mul, one_mul, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, one_smul] at h
  exact h.of_det_one ha

end Finish

theorem finish (hw : Wide) (hd : Descent) : (by
  classical
  exact
    let R := LaurentPolynomial ℤ
    let T := Matrix.SpecialLinearGroup (Fin 2) R
    let U : Set T := {M | ∃ i j : Fin 2, i ≠ j ∧ ∃ c : R,
      (M : Matrix (Fin 2) (Fin 2) R) = Matrix.transvection i j c}
    Subgroup.closure U = ⊤) := by
  change Subgroup.closure Finish.transvections = ⊤
  rw [Subgroup.eq_top_iff']
  intro M
  obtain ⟨g, hg, h⟩ := Finish.elementary_of_det_one hw hd M.1 M.2
  exact (show g = M from Subtype.ext h) ▸ hg

end LaurentSteps
