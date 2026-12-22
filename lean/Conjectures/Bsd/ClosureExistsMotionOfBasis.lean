import Mathlib

/- Extend a polynomial vector field across a formally étale map by the
base change isomorphism on differentials. For a transcendence basis the
map factors through a localization and a separable field extension. -/
namespace MotionOfBasis

open KaehlerDifferential

theorem extend {R P A : Type*} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    [Algebra.FormallyEtale P A] (d : Derivation R P A) :
    ∃ δ : Derivation R A A, ∀ p : P, δ (algebraMap P A p) = d p := by
  let u := (d.liftKaehlerDifferential.liftBaseChange A).comp
    (tensorKaehlerEquivOfFormallyEtale R P A).symm.toLinearMap
  refine ⟨u.compDer (D R A), ?_⟩
  intro p
  change d.liftKaehlerDifferential.liftBaseChange A
      ((tensorKaehlerEquivOfFormallyEtale R P A).symm (D R A (algebraMap P A p))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]

end MotionOfBasis

theorem Conjectures.Bsd.ClosureExistsMotionOfBasis : (by classical exact ∀ {K L I : Type*} [Field K] [Field L] [CharZero L] [Algebra K L] (a : I → L), IsTranscendenceBasis K a → ∀ (v : I → L), ∃ δ : Derivation K L L, ∀ i : I, δ (a i) = v i) := by
  intro K L I _ _ _ _ a h v
  let P := MvPolynomial I K
  let E := IntermediateField.adjoin K (Set.range a)
  let e : FractionRing P ≃ₐ[K] E := h.1.aevalEquivField
  letI : Algebra P E := (e.toRingEquiv.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  letI : Algebra P L := (MvPolynomial.aeval a : P →ₐ[K] L).toRingHom.toAlgebra
  haveI : IsScalarTower P E L :=
    .of_algebraMap_eq (fun p => (h.1.aevalEquivField_algebraMap_apply_coe p).symm)
  haveI : IsScalarTower K P L :=
    .of_algebraMap_eq (fun x => ((MvPolynomial.aeval a : P →ₐ[K] L).commutes x).symm)
  let e' : FractionRing P ≃ₐ[P] E := { e.toRingEquiv with commutes' := fun _ => rfl }
  haveI : IsFractionRing P E := .of_algEquiv e'
  haveI : Algebra.IsAlgebraic E L := h.isAlgebraic_field
  haveI : Algebra.FormallyEtale P E := .of_isLocalization (nonZeroDivisors P)
  haveI : Algebra.FormallyEtale E L := .of_isSeparable E L
  haveI : Algebra.FormallyEtale P L := .comp P E L
  obtain ⟨δ, hd⟩ := MotionOfBasis.extend (MvPolynomial.mkDerivation K v)
  refine ⟨δ, fun i => ?_⟩
  have hi : algebraMap P L (MvPolynomial.X i) = a i := MvPolynomial.aeval_X a i
  rw [← hi, hd, MvPolynomial.mkDerivation_X]
