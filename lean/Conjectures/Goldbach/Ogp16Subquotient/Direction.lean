import Conjectures.Goldbach.Ogp16Subquotient.Rank
import Conjectures.Erdos.MerelAllDimensions.M115

noncomputable section
namespace Subq
open Matrix Siegel SiegelSpace HermitianDatum Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ ξ : SiegelSpace ι} {S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)} {N : ℕ}

abbrev algQ (S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)) :=
  Algebra.adjoin ℚ ((·.map (Int.cast : ℤ → ℚ)) '' S)

def dirSp (S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)) : Submodule ℚ (Fin (spDim ι) → ℚ) :=
  (algQ S).toSubmodule.comap (Siegel.toMatrix (ι := ι))

theorem mem_dirSp {x} : x ∈ dirSp S ↔ Siegel.toMatrix (ι := ι) x ∈ algQ S := Iff.rfl

theorem real_dirSp {x} : x ∈ (dirSp S).realSpan ↔ Siegel.toMatrix (ι := ι) x ∈ algR S := by
  have component (φ : ℝ →ₗ[ℚ] ℚ) :
      (Siegel.toMatrix (ι := ι) x).map φ = Siegel.toMatrix (ι := ι) (φ ∘ x) := by
    ext i j
    simp [Siegel.toMatrix_eq_sum, Matrix.sum_apply, mul_comm (x _), mul_comm (φ _), ← zsmul_eq_mul]
  have span : spanOver ℚ ℝ (algQ S) = (algR S).toSubmodule := by
    simp only [algQ, algR, spanOver_adjoin, Set.image_image,
      show ⇑(algebraMap ℚ ℝ) = (Rat.cast : ℚ → ℝ) from rfl, map_intCast_map_ratCast]
  rw [← Subalgebra.mem_toSubmodule, ← span]
  change x ∈ (dirSp S).realSpan ↔
    Siegel.toMatrix (ι := ι) x ∈ spanOver ℚ ℝ (algQ S).toSubmodule
  simp only [Submodule.mem_piBaseChange_iff_forall_comp_mem, mem_spanOver_iff, component]
  rfl

theorem normal_dirSp (lie : ∀ v ∈ algR S,
    v * τ.complexStructure - τ.complexStructure * v ∈ algR S) :
    (datum ι).IsNormalisedSubalgebra (dirSp S) (periodPoint τ) := by
  refine ⟨periodPoint_mem_domain _, ?_, ?_⟩
  · intro a ha b hb
    rw [mem_dirSp, toMatrix_lie, Ring.lie_def]
    exact sub_mem (mul_mem (mem_dirSp.mp ha) (mem_dirSp.mp hb))
      (mul_mem (mem_dirSp.mp hb) (mem_dirSp.mp ha))
  · intro a ha
    rw [real_dirSp, toMatrix_lie, Ring.lie_def, toMatrix_periodPoint,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← neg_sub]
    exact (algR S).smul_mem (neg_mem (lie _ (real_dirSp.mp ha))) _

theorem slice_iff : periodPoint ξ ∈ (datum ι).slice (dirSp S) (periodPoint τ) ↔
    τ.complexStructure - ξ.complexStructure ∈ algR S := by
  change (_ ∧ _ ∈ (dirSp S).realSpan) ↔ _
  rw [and_iff_right (periodPoint_mem_domain _), real_dirSp, map_sub,
    toMatrix_periodPoint, toMatrix_periodPoint, ← smul_sub, neg_smul, ← smul_neg, neg_sub,
    ← Subalgebra.mem_toSubmodule, Submodule.smul_mem_iff _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)]
  rfl

theorem stabilizer_num {x : Fin (spDim ι) → ℚ} (hx : x ∈ (datum ι).stabilizer (periodPoint ξ)) :
    (Siegel.toMatrix (ι := ι) x).num ∈ ξ.endomorphismRing := by
  have e := congrArg (Siegel.toMatrix (ι := ι)) (mem_stabilizer_iff.mp hx)
  rw [toMatrix_lie, toMatrix_periodPoint, Ring.lie_def, map_zero, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub, smul_eq_zero, or_iff_right (by norm_num : -(2⁻¹ : ℝ) ≠ 0),
    sub_eq_zero] at e
  change IsComplexTorusHom _ _ _
  unfold IsComplexTorusHom
  rw [map_num_eq_den_smul_map (Rat.castHom ℝ), toMatrix_map, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (_ • ·) e

theorem centralizer_of_no_jump (av : τ.IsAveragingRing N (Subring.centralizer S))
    (h : τ.complexStructure - ξ.complexStructure ∈ algR S)
    (le : finrank ℝ (endSpace ξ) ≤ finrank ℝ (endSpace τ)) :
    dirSp S ≤ ((datum ι).stabilizer (periodPoint ξ)).centralizer := by
  have eq := Submodule.eq_of_le_of_finrank_le (endSpace_mono (end_le_of_slice av h)) le
  intro a ha
  refine Submodule.mem_centralizer_iff'.2 fun x hx ↦ ?_
  have hnum : (Siegel.toMatrix (ι := ι) x).num ∈ τ.endomorphismRing := by
    apply endSpace_comm
    rw [eq]
    exact map_mem_endSpace (stabilizer_num hx)
  have comm := ((mem_centralizer_iff_forall_mem_adjoin ℚ).mp (av.le hnum) _ (mem_dirSp.mp ha)).eq
  let X := Siegel.toMatrix (ι := ι) x
  have hmap : X.num.map (Int.cast : ℤ → ℚ) = (X.den : ℚ) • X := by
    simpa [Nat.cast_smul_eq_nsmul] using map_num_eq_den_smul_map (RingHom.id ℚ) X
  rw [hmap, Matrix.mul_smul, Matrix.smul_mul] at comm
  apply Siegel.toMatrix_injective (ι := ι)
  rw [map_zero, toMatrix_lie, Ring.lie_def, sub_eq_zero]
  exact (smul_right_injective _ (by exact_mod_cast X.den_ne_zero : (X.den : ℚ) ≠ 0)) comm

end Subq
end
