import Conjectures.Goldbach.Ogp16Subquotient.FlatDescent
import Conjectures.Erdos.MerelAllDimensions.M031

noncomputable section
namespace Subq
open CategoryTheory AlgebraicGeometry AbelianVariety Scheme
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] (A B : AbelianVariety K)

theorem generic_embedding (P : A.points (algebraMap K ℂ)) [IsDominant (Additive.toMul P).left] :
    ∃ χ : A.functionField →ₐ[K] ℂ, A.pointOfEmbedding χ = P := by
  have model : IsModel (K := ℂ) A.toOver.hom (Additive.toMul P).left :=
    ⟨IsSchemeTheoreticallyDominant.of_isDominant _, Over.w _⟩
  obtain ⟨U, hU, hP⟩ := P.exists_isAffineOpen_pointMem
  apply (mem_range_pointOfEmbedding_iff hU hP).mpr
  intro s t h
  simp only [valueAlgHom_apply] at h
  exact model.sectionValue_injective hP h

theorem partial_at_generic (χ : A.functionField →ₐ[K] ℂ)
    (Q : B.points (algebraMap K A.functionField)) :
    ∃ (u : A.toOver.left.PartialMap B.toOver.left) (z : Spec (.of ℂ) ⟶ u.domain.toScheme),
      z ≫ u.domain.ι = (Additive.toMul (A.pointOfEmbedding χ)).left ∧
      z ≫ u.hom = (Additive.toMul (B.mapPoints χ Q)).left := by
  have : B.toOver.left.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from B.toOver.hom]
    infer_instance
  let X := A.toOver.left
  let q := (Additive.toMul Q).left
  have hq : q ≫ B.toOver.hom = X.fromSpecStalk (genericPoint X) ≫ A.toOver.hom :=
    (Over.w _).trans A.isModel_functionField.comp_eq.symm
  let r := RationalMap.ofFunctionField A.toOver.hom B.toOver.hom q hq
  let u := r.toPartialMap
  have hr : u.toRationalMap = r := r.toRationalMap_toPartialMap
  have hg : u.fromFunctionField = q := by
    rw [← RationalMap.fromFunctionField_toRationalMap, hr]
    exact RationalMap.fromFunctionField_ofFunctionField ..
  have mem : genericPoint X ∈ u.domain := genericPoint_mem u.dense_domain.nonempty.choose_spec
  let z := Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ u.domain.fromSpecStalkOfMem _ mem
  refine ⟨u, z, ?_, ?_⟩
  · dsimp only [z]
    rw [Category.assoc, Opens.fromSpecStalkOfMem_ι]
    rfl
  · exact (Category.assoc ..).trans (congrArg (Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ ·) hg)

theorem geom_base_descend {Z : Scheme} [IsIntegral Z]
    (p : Z ⟶ A.toOver.left) [Flat p] [Surjective p] [QuasiCompact p] (f : Z ⟶ B.toOver.left)
    (hf : f ≫ B.toOver.hom = p ≫ A.toOver.hom)
    (P : A.points (algebraMap K ℂ)) (x : Spec (.of ℂ) ⟶ Z) [IsDominant x]
    (hp : (Additive.toMul P).left = x ≫ p)
    (he : ∀ χ : A.functionField →ₐ[K] ℂ, A.pointOfEmbedding χ = P →
      ∃ Q : B.points (algebraMap K A.functionField), (Additive.toMul (B.mapPoints χ Q)).left = x ≫ f) :
    ∃ v : A.toOver ⟶ B.toOver, p ≫ v.left = f := by
  have : B.toOver.left.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from B.toOver.hom]
    infer_instance
  have : IsDominant (Additive.toMul P).left := by rw [hp]; infer_instance
  obtain ⟨χ, hχ⟩ := generic_embedding A P
  obtain ⟨Q, hQ⟩ := he χ hχ
  obtain ⟨u, z, hz, hz'⟩ := partial_at_generic A B χ Q
  rw [hχ, hp] at hz
  have := LocallyOfFiniteType.isLocallyNoetherian A.toOver.hom
  obtain ⟨v, hv⟩ := descend_generic p f u x z hz (hz'.trans hQ)
  exact ⟨Over.homMk v (by rw [← cancel_epi p, ← Category.assoc, hv, hf]), hv⟩

end Subq
end
