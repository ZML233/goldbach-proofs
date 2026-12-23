import Conjectures.Goldbach.Ogp16Subquotient.Trace

noncomputable section
namespace Subq
open Matrix SiegelSpace Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ ξ : SiegelSpace ι}

abbrev endSpace (τ : SiegelSpace ι) : Submodule ℝ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :=
  spanOver ℤ ℝ τ.endomorphismRing

theorem map_mem_endSpace {x} (hx : x ∈ τ.endomorphismRing) :
    x.map (Int.cast : ℤ → ℝ) ∈ endSpace τ :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem endSpace_mono (le : τ.endomorphismRing ≤ ξ.endomorphismRing) :
    endSpace τ ≤ endSpace ξ :=
  Submodule.span_mono (Set.image_mono le)

theorem endSpace_comm {x} (hx : x ∈ endSpace τ) :
    τ.complexStructure * x = x * τ.complexStructure := by
  refine Submodule.span_induction (p := fun x _ ↦ τ.complexStructure * x = x * τ.complexStructure)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨z, hz, rfl⟩
    exact hz
  · simp
  · intro a b _ _ ha hb
    rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
  · intro a b _ hb
    rw [Matrix.mul_smul, Matrix.smul_mul, hb]

theorem inv_hom (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ) :
    IsComplexTorusHom (γ • τ).complexStructure τ.complexStructure γ⁻¹.1 := by
  simpa only [inv_smul_smul] using (γ • τ).isComplexTorusHom_smul γ⁻¹

theorem rank_smul (γ : symplecticGroup ι ℤ) :
    finrank ℝ (endSpace τ) ≤ finrank ℝ (endSpace (γ • τ)) := by
  let a := γ.1.map (Int.cast : ℤ → ℝ)
  let b := γ⁻¹.1.map (Int.cast : ℤ → ℝ)
  let L := (LinearMap.mulRight ℝ b).comp (LinearMap.mulLeft ℝ a)
  have inj : Function.Injective L := by
    have ba : b * a = 1 := by
      have h : γ⁻¹.1 * γ.1 = 1 :=
        congrArg (fun u : symplecticGroup ι ℤ ↦ u.1) (inv_mul_cancel γ)
      dsimp only [b, a]
      rw [← map_mul_intCast, h]
      simp
    have left (x) : b * L x * a = x := by
      change b * (a * x * b) * a = x
      rw [← Matrix.mul_assoc b, ← Matrix.mul_assoc b, ba, Matrix.one_mul,
        Matrix.mul_assoc, ba, Matrix.mul_one]
    exact Function.LeftInverse.injective (g := fun x ↦ b * x * a) left
  have le : (endSpace τ).map L ≤ endSpace (γ • τ) := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hy : γ.1 * x * γ⁻¹.1 ∈ (γ • τ).endomorphismRing :=
      ((τ.isComplexTorusHom_smul γ).mul hx).mul (inv_hom τ γ)
    have mem := map_mem_endSpace hy
    rw [map_mul_intCast, map_mul_intCast] at mem
    exact mem
  exact (Submodule.equivMapOfInjective L inj _).finrank_eq.le.trans (Submodule.finrank_mono le)

theorem den_smul_back (γ : symplecticGroup ι ℤ) {N : ℕ}
    (den : HasTraceDenominator (γ • τ).endomorphismRing N) :
    HasTraceDenominator τ.endomorphismRing N := by
  refine ⟨den.pos, fun x ↦ ?_⟩
  obtain ⟨y, hy, test⟩ := den.exists_projection (γ.1 * x * γ⁻¹.1)
  have ba : γ⁻¹.1 * γ.1 = 1 :=
    congrArg (fun u : symplecticGroup ι ℤ ↦ u.1) (inv_mul_cancel γ)
  have hom := τ.isComplexTorusHom_smul γ
  have inv := inv_hom τ γ
  refine ⟨γ⁻¹.1 * y * γ.1, (inv.mul hy).mul hom, fun w hw ↦ ?_⟩
  have eq := test (γ.1 * w * γ⁻¹.1) ((hom.mul hw).mul inv)
  rw [← Matrix.mul_assoc (γ.1 * x * γ⁻¹.1) _ γ⁻¹.1,
    ← Matrix.mul_assoc (γ.1 * x * γ⁻¹.1) γ.1, Matrix.mul_assoc (γ.1 * x), ba,
    Matrix.mul_one, trace_mul_comm _ γ⁻¹.1, ← Matrix.mul_assoc γ⁻¹.1,
    ← Matrix.mul_assoc γ⁻¹.1, ba, Matrix.one_mul] at eq
  rw [Matrix.mul_assoc γ⁻¹.1, Matrix.mul_assoc γ⁻¹.1, trace_mul_comm γ⁻¹.1]
  simpa only [Matrix.mul_assoc] using eq

end Subq
end
