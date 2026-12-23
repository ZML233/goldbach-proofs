import Conjectures.Goldbach.Ogp16Subquotient.Direction

noncomputable section
namespace Subq
open Matrix Siegel HermitianDatum Set
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dirSp_smul (γ : symplecticGroup ι ℤ) (S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)) :
    (symplecticAut γ).1 • dirSp S = dirSp ((γ.1 * · * γ⁻¹.1) '' S) := by
  let a := (symplecticGroup ι ℤ).subtype.toHomUnits γ
  let g := GeneralLinearGroup.map (Int.castRingHom ℚ) a
  let e := MulSemiringAction.toAlgEquiv ℚ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ) (ConjAct.toConjAct g)
  let S' := (γ.1 * · * γ⁻¹.1) '' S
  have framed : algQ S' = (algQ S).map e.toAlgHom := by
    simp only [algQ, AlgHom.map_adjoin, S', image_image, map_mul_intCast]
    rfl
  ext z
  obtain ⟨z, rfl⟩ := MulAction.surjective (symplecticAut γ).1 z
  have conj : e (Siegel.toMatrix (ι := ι) z) =
      Siegel.toMatrix (ι := ι) ((symplecticAut γ).1 • z) := by
    have unit : IsUnit (γ.1.map (Int.cast : ℤ → ℚ)) := g.isUnit
    let δ : symplecticGroup ι ℚ := ⟨g.1, by
      change γ.1.map (Int.cast : ℤ → ℚ) ∈ symplecticGroup ι ℚ
      rw [SymplecticGroup.mem_iff']
      simpa only [Matrix.map_mul, Matrix.map_J, ← transpose_map] using!
        congrArg (·.map (Int.castRingHom ℚ)) (SymplecticGroup.mem_iff'.1 γ.2)⟩
    have same : (conjMatrix γ.1).map (Int.cast : ℤ → ℚ) = conjMatrix g.1 :=
      conjMatrix_map (SymplecticGroup.isUnit γ) (Int.castRingHom ℚ)
    change g.1 * Siegel.toMatrix (ι := ι) z * g⁻¹.1 =
      Siegel.toMatrix (ι := ι) ((conjMatrix γ.1).map (Int.cast : ℤ → ℚ) *ᵥ z)
    rw [same, toMatrix_conjMatrix_mulVec g.isUnit (symplecticGroup.similitude δ),
      show g.1⁻¹ = g⁻¹.1 from inv_eq_left_inv g.inv_mul]
  calc _ ↔ Siegel.toMatrix (ι := ι) z ∈ algQ S :=
          (MulAction.injective (symplecticAut γ).1).mem_set_image (a := z)
    _ ↔ e (Siegel.toMatrix (ι := ι) z) ∈ algQ S' := framed ▸ e.injective.mem_set_image.symm
    _ ↔ _ := conj ▸ .rfl

theorem bound_dirSp (ι : Type) [Fintype ι] [DecidableEq ι] (b : ℕ) :
    ∃ B : ℕ, ∀ (S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)) (γ : symplecticGroup ι ℤ),
      (∀ z ∈ S, ∀ i j, ((γ.1 * z * γ⁻¹.1) i j).natAbs ≤ b) →
      (datum ι).den (dirSp S) ≤ B := by
  let Q : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) := Set.pi Set.univ fun _ ↦
    Set.pi Set.univ fun _ ↦ Set.Icc (-(b : ℤ)) (b : ℤ)
  have fin : Q.Finite := Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  obtain ⟨B, hb⟩ := (fin.powerset.image (fun S ↦ (datum ι).den (dirSp S))).bddAbove
  refine ⟨B, fun S γ h ↦ ?_⟩
  rw [← (isMorphism_of_mem_aut (symplecticAut γ).2).den_smul, dirSp_smul]
  apply hb
  refine ⟨_, ?_, rfl⟩
  rintro _ ⟨z, hz, rfl⟩ i _ j _
  have := h z hz i j
  dsimp only
  constructor <;> omega

end Subq
end
