import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M033

section Src_DotTwoCharacterAction

noncomputable section
universe u
open CategoryTheory Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
namespace AlgebraicGeometry.GroupSchemes

variable (R : Type u) [CommRing R]

theorem splitTorusMap_over_eq {r s : ℕ}
    (f : (Fin r → ℤ) →+ (Fin s → ℤ)) :
    (splitTorusMap R f).hom.hom.hom =
      (algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom R f).toAlgHom).op := rfl

theorem splitTorusMap_add_over {r s : ℕ}
    (f g : (Fin r → ℤ) →+ (Fin s → ℤ)) :
    (splitTorusMap R (f + g)).hom.hom.hom =
    (splitTorusMap R f).hom.hom.hom * (splitTorusMap R g).hom.hom.hom := by
  let e := splitTorusAffinePointEquiv R (splitTorusAlgebra R s) r
  let p (a : (Fin r → ℤ) →+ (Fin s → ℤ)) :
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (splitTorusAlgebra R s))) ⟶
        (splitTorus R r).X := (splitTorusMap R a).hom.hom.hom
  change p (f + g) = p f * p g
  apply e.injective
  refine Eq.trans ?_ (e.map_mul (p f) (p g)).symm
  funext j
  apply Units.ext
  change (↑(e (p (f + g)) j) : splitTorusAlgebra R s) =
    ↑(e (p f) j) * ↑(e (p g) j)
  have hp (a : (Fin r → ℤ) →+ (Fin s → ℤ)) :
      (↑(e (p a) j) : splitTorusAlgebra R s) =
        AddMonoidAlgebra.mapDomainBialgHom R a (AddMonoidAlgebra.single (Pi.single j 1) 1) :=
    splitTorusAffinePointEquiv_specMap R (splitTorusAlgebra R s) r
      (AddMonoidAlgebra.mapDomainBialgHom R a).toAlgHom j
  rw [hp (f + g), hp f, hp g]
  simp only [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.add_apply,
    AddMonoidAlgebra.single_mul_single, one_mul]

variable [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)]

def splitTorusCharacter {r s : ℕ} (f : splitTorus R s ⟶ splitTorus R r) :
    (Fin r → ℤ) →+ (Fin s → ℤ) :=
  (splitTorusHomEquiv R r s).symm f

theorem splitTorusHomEquiv_apply {r s : ℕ}
    (f : (Fin r → ℤ) →+ (Fin s → ℤ)) :
    splitTorusHomEquiv R r s f = splitTorusMap R f := rfl

theorem splitTorusCharacter_map {r s : ℕ} (f : (Fin r → ℤ) →+ (Fin s → ℤ)) :
    splitTorusCharacter R (splitTorusMap R f) = f := by
  rw [← splitTorusHomEquiv_apply, splitTorusCharacter, Equiv.symm_apply_apply]

theorem splitTorusMap_character {r s : ℕ} (f : splitTorus R s ⟶ splitTorus R r) :
    splitTorusMap R (splitTorusCharacter R f) = f := by
  rw [← splitTorusHomEquiv_apply, splitTorusCharacter, Equiv.apply_symm_apply]

theorem splitTorusCharacter_id (r : ℕ) :
    splitTorusCharacter R (𝟙 (splitTorus R r)) = AddMonoidHom.id (Fin r → ℤ) := by
  rw [← splitTorusMap_id, splitTorusCharacter_map]

theorem splitTorusCharacter_comp {r s t : ℕ}
    (f : splitTorus R t ⟶ splitTorus R s) (g : splitTorus R s ⟶ splitTorus R r) :
    splitTorusCharacter R (f ≫ g) =
      (splitTorusCharacter R f).comp (splitTorusCharacter R g) := by
  rw [← splitTorusCharacter_map R ((splitTorusCharacter R f).comp
    (splitTorusCharacter R g)), splitTorusMap_comp, splitTorusMap_character, splitTorusMap_character]

theorem splitTorusCharacter_add_of_over_eq {r s : ℕ}
    (f g h : splitTorus R s ⟶ splitTorus R r)
    (hadd : h.hom.hom.hom = f.hom.hom.hom * g.hom.hom.hom) :
    splitTorusCharacter R h = splitTorusCharacter R f + splitTorusCharacter R g := by
  rw [← splitTorusCharacter_map R (splitTorusCharacter R f + splitTorusCharacter R g)]
  congr 1
  apply CommGrp.hom_ext
  rwa [splitTorusMap_add_over, splitTorusMap_character, splitTorusMap_character]

def splitTorusCharacterRingHom {S : Type*} [Ring S] {r : ℕ}
    (F : S → (splitTorus R r ⟶ splitTorus R r))
    (hone : F 1 = 𝟙 _)
    (hmul : ∀ x y, F (x * y) = F y ≫ F x)
    (hadd : ∀ x y, (F (x + y)).hom.hom.hom =
      (F x).hom.hom.hom * (F y).hom.hom.hom) :
    Sᵐᵒᵖ →+* Module.End ℤ (Fin r → ℤ) where
  toFun x := (splitTorusCharacter R (F x.unop)).toIntLinearMap
  map_one' := by
    change (splitTorusCharacter R (F 1)).toIntLinearMap = _
    rw [hone, splitTorusCharacter_id]
    rfl
  map_mul' x y := by
    change (splitTorusCharacter R (F (y.unop * x.unop))).toIntLinearMap = _
    rw [hmul, splitTorusCharacter_comp]
    rfl
  map_zero' := by
    have h := splitTorusCharacter_add_of_over_eq R (F 0) (F 0) (F (0 + 0)) (hadd 0 0)
    have hz : splitTorusCharacter R (F 0) = 0 := add_left_cancel ((by simpa only [add_zero, zero_add] using h :
        splitTorusCharacter R (F 0) + 0 =
          splitTorusCharacter R (F 0) + splitTorusCharacter R (F 0))).symm
    change (splitTorusCharacter R (F 0)).toIntLinearMap = _
    rw [hz]
    rfl
  map_add' x y := by
    change (splitTorusCharacter R (F (x.unop + y.unop))).toIntLinearMap = _
    rw [splitTorusCharacter_add_of_over_eq R _ _ _ (hadd x.unop y.unop)]
    rfl

end AlgebraicGeometry.GroupSchemes

namespace MerelToricCharacter

def ratOppositeAction {S M : Type*} [Ring S] [AddCommGroup M]
    (f : Sᵐᵒᵖ →+* Module.End ℤ M) :
    (ℚ ⊗[ℤ] S)ᵐᵒᵖ →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] M) :=
  letI : Algebra ℚ ℚᵐᵒᵖ := MulOpposite.instAlgebra
  (AlgHom.liftEquiv ℤ ℚ Sᵐᵒᵖ (Module.End ℚ (ℚ ⊗[ℤ] M))
    ((Module.End.baseChangeHom ℤ ℚ M).comp f.toIntAlgHom)).comp
    (((Algebra.TensorProduct.congr (AlgEquiv.toOpposite ℚ ℚ)
      (AlgEquiv.refl : Sᵐᵒᵖ ≃ₐ[ℤ] Sᵐᵒᵖ)).symm.toAlgHom).comp
      ((Algebra.TensorProduct.opAlgEquiv ℤ ℚ ℚ S).symm.toAlgHom))

theorem ratOppositeAction_tmul {S M : Type*} [Ring S] [AddCommGroup M]
    (f : Sᵐᵒᵖ →+* Module.End ℤ M) (a b : ℚ) (x : S) (m : M) :
    ratOppositeAction f (MulOpposite.op (a ⊗ₜ[ℤ] x)) (b ⊗ₜ[ℤ] m) =
      (a * b) ⊗ₜ[ℤ] (f (MulOpposite.op x) m) := by
  change a • ((f (MulOpposite.op x)).baseChange ℚ) (b ⊗ₜ[ℤ] m) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

theorem rationalCharacter_finrank (r : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] (Fin r → ℤ)) = r := by
  exact (Module.finrank_eq_card_basis ((Pi.basisFun ℤ (Fin r)).baseChange ℚ)).trans (Fintype.card_fin r)

theorem rationalCharacter_rank_zero {S D : Type*} [Ring S] [DivisionRing D] [Algebra ℚ D]
    {r g : ℕ} (f : Sᵐᵒᵖ →+* Module.End ℤ (Fin r → ℤ))
    (e : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hg : 0 < g)
    (hD : Module.finrank ℚ D = 2 * g) (hr : r ≤ g) : r = 0 := by
  let opE : Dᵐᵒᵖ →ₐ[ℚ] (ℚ ⊗[ℤ] S)ᵐᵒᵖ := e.toAlgHom.op
  have hz := DotTwoMerel.toric_character_finrank_zero ((ratOppositeAction f).comp opE)
    hg hD ((rationalCharacter_finrank r).trans_le hr)
  rwa [rationalCharacter_finrank] at hz

end MerelToricCharacter

end

end Src_DotTwoCharacterAction
