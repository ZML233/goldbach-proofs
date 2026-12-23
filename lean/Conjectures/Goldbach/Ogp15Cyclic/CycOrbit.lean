import Conjectures.Goldbach.Ogp15Cyclic.CycBase

/- Geometric descent for abelian varieties. Uses the points, invariant fields and
   automorphism lemmas in abc-lean, Anthropic PBC, Apache-2.0. -/
noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj
open scoped Classical

variable {F : Type} [Field F] [Algebra F ℂ] [CharZero F] [Countable F]

open Cardinal
variable (A : AbelianVariety F)
abbrev CP := A.points (algebraMap F ℂ)
abbrev FP := A.points (algebraMap F F)
abbrev embC := A.functionField →ₐ[F] ℂ
abbrev constC : FP A →+ CP A := A.mapPoints (IsScalarTower.toAlgHom F F ℂ)
def Equivariant (e : CP A →+ CP A) : Prop :=
  ∀ σ : Gal(ℂ/F), ∀ x, σ • e x = e (σ • x)

omit [Countable F] in
theorem generic_with (E : Type) [Field E] [Algebra F E] [Algebra E ℂ]
    [IsScalarTower F E ℂ] [Countable E] (a : A.points (algebraMap F E)) :
    ∃ χ ψ : embC A, A.pointOfEmbedding ψ =
      A.mapPoints (IsScalarTower.toAlgHom F E ℂ) a + A.pointOfEmbedding χ := by
  obtain ⟨n, z, hz⟩ := FunctionField.exists_isTranscendenceBasis_fin
    (inferInstance : Algebra.EssFiniteType F A.functionField)
  obtain rfl := dim_eq_of_isTranscendenceBasis (A := A) hz
  obtain ⟨T, ht⟩ := exists_isTranscendenceBasis E ℂ
  obtain ⟨u⟩ : #(Fin A.dim) ≤ #T := by
    rw [ht.cardinalMk_eq_trdeg]
    exact (Cardinal.lt_aleph0_of_finite _).le.trans (Algebra.aleph0_le_trdeg_of_uncountable _ _)
  have hu := ht.1.comp u u.injective
  obtain ⟨χ, hχ⟩ := hz.exists_algHom_comp_eq (hu.restrictScalars (algebraMap F E).injective)
  exact ⟨χ, add_mem_range_pointOfEmbedding a (χ := χ) (x := z) (hχ.symm ▸ hu)⟩

theorem generic_sum (x : CP A) :
    ∃ χ ψ : embC A, A.pointOfEmbedding ψ = x + A.pointOfEmbedding χ := by
  obtain ⟨U, hU, hx⟩ := x.exists_isAffineOpen_pointMem
  let : Nonempty U := hx.nonempty
  let : Countable A.functionField := Algebra.EssFiniteType.countable F _
  let : Countable Γ(A.toOver.left, U) := (A.toOver.left.germToFunctionField_injective U).countable
  let z := valueAlgHom hx
  let E := IntermediateField.adjoin F (Set.range z)
  let : Countable E := Subfield.countable_closure
    ((Set.countable_range _).union (Set.countable_range z))
  let v : Γ(A.toOver.left, U) →ₐ[F] E :=
    z.codRestrict E.toSubalgebra (fun s ↦ IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩)
  have eq : A.mapPoints (IsScalarTower.toAlgHom F E ℂ) (A.mapPoints v (universalPoint hU)) = x :=
    (mapPoints_mapPoints ..).trans (mapPoints_universalPoint hU hx)
  rw [← eq]
  exact generic_with A E _

omit [Countable F] [CharZero F] in
theorem fixed_over (e : CP A →+ CP A) (he : Equivariant A e)
    {E : Type} [Field E] [Algebra F E] (ψ : E →ₐ[F] ℂ) (P : A.points (algebraMap F E)) :
    ∃ Q, A.mapPoints ψ Q = e (A.mapPoints ψ P) := by
  let : Algebra E ℂ := ψ.toAlgebra
  let : IsScalarTower F E ℂ := IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
  apply (mem_range_mapPoints_iff (k := E)).2
  intro σ
  exact (he (σ.restrictScalars F) _).trans <| congrArg e
    ((mem_range_mapPoints_iff (k := E)).1 ⟨P, rfl⟩ σ)

theorem generic_descent (e : CP A →+ CP A) (he : Equivariant A e) :
    ∃ Q : A.points (algebraMap F A.functionField),
      ∀ χ : embC A, A.mapPoints χ Q = e (A.pointOfEmbedding χ) := by
  obtain ⟨χ, _, _⟩ := generic_sum A (0 : CP A)
  obtain ⟨Q, hQ⟩ := fixed_over A e he χ
    (A.pointOfEmbedding (AlgHom.id F A.functionField))
  rw [mapPoints_pointOfEmbedding, AlgHom.comp_id] at hQ
  refine ⟨Q, fun ψ ↦ ?_⟩
  obtain ⟨σ, hs⟩ := @IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq ℂ _ _ A.functionField _ F _ _ _
    (trdeg_lt_aleph0 F A.functionField) χ ψ
    (((RingHom.injective_iff_ker_eq_bot χ).mp χ.injective).trans
      ((RingHom.injective_iff_ker_eq_bot ψ).mp ψ.injective).symm)
  have eq : σ.toAlgHom.comp χ = ψ := AlgHom.ext hs
  change A.mapPoints _ _ = _
  rw [← eq, ← mapPoints_mapPoints, ← mapPoints_pointOfEmbedding, hQ]
  exact he σ _
end Cyc
end
