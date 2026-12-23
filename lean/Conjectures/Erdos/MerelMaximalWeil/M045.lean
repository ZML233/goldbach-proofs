import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Conv
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.TermCongr
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M027
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M035
import Conjectures.Erdos.MerelMaximalWeil.M041

section Src_DotTwoNYLL11

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing

open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open scoped TensorProduct

universe u

noncomputable section

namespace GoodReductionJacobian
namespace RelativeGroupLaw
open RelativeGroupLaw

variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem schemeHomOverComp_idPoint {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t f) :
    schemeHomOverComp x.1 x.2 (idPoint (f := f)) = x :=
  Subtype.ext (Category.comp_id x.1)

theorem nsmul_coe_eq_comp_schemeNsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (n : ℕ) (x : SchemeHomOver t f) :
    (G.nsmul t n x).1 = x.1 ≫ G.schemeNsmul n := by
  have h : schemeHomOverComp x.1 x.2 (G.nsmul f n idPoint)
      = G.nsmul t n (schemeHomOverComp x.1 x.2 idPoint) :=
    G.nsmul_natural f t x.1 x.2 n idPoint
  rw [schemeHomOverComp_idPoint] at h
  exact (congrArg Subtype.val h).symm

end RelativeGroupLaw
end GoodReductionJacobian
end
end RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.AbelianSchemes AlgebraicCurves.Geometry.AbelianSchemes.Theorems AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian.RelativeGroupLaw
open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open scoped TensorProduct
universe u
open GoodReductionJacobian
open GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw
variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
private theorem GoodReductionJacobian.RelativeGroupLaw.one_coe_eq_comp_one (G :
  RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    (G.one t).1 = t ≫ (G.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  have h : schemeHomOverComp t (Category.comp_id t) (G.one (𝟙 _)) = G.one t :=
    G.one_natural (𝟙 _) t t (Category.comp_id t)
  exact (congrArg Subtype.val h).symm
end
namespace AlgebraicCurves
open GoodReductionJacobian
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open scoped TensorProduct
universe u
noncomputable section
namespace GoodReductionJacobian
namespace RelativeGroupLaw
open RelativeGroupLaw
variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem pointGroup_pow_eq_nsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    (letI := G.pointGroup t; x ^ n) = G.nsmul t n x := by
  let := G.pointGroup t
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, G.nsmul_succ]; rfl

abbrev SquareZeroKernelTorsionFree (G : RelativeGroupLaw R f) : Prop :=
  ∀ (R' S' : CommRingCat.{u}) (φ : R' ⟶ S'), Function.Surjective φ →
    RingHom.ker φ.hom ^ 2 = ⊥ →
    ∀ (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f),
      schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t) →
      ∀ n : ℕ, 0 < n → G.nsmul t n k = G.one t → k = G.one t

abbrev SquareZeroKernelNTorsionFree (G : RelativeGroupLaw R f) (n : ℕ) : Prop :=
  ∀ (R' S' : CommRingCat.{u}) (φ : R' ⟶ S'), Function.Surjective φ →
    RingHom.ker φ.hom ^ 2 = ⊥ →
    ∀ (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f),
      schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t) →
      G.nsmul t n k = G.one t → k = G.one t

end RelativeGroupLaw
end GoodReductionJacobian

namespace GoodReductionJacobian

namespace RelativeGroupLaw
open RelativeGroupLaw

variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

end RelativeGroupLaw
end GoodReductionJacobian
end
end RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.AbelianSchemes AlgebraicCurves.Geometry.AbelianSchemes.Theorems AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian.RelativeGroupLaw
open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open scoped TensorProduct
universe u
open GoodReductionJacobian
open GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw
variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
def GoodReductionJacobian.RelativeGroupLaw.squareZeroUnitSection
    (G : RelativeGroupLaw R f) : Spec (CommRingCat.of R) ⟶ A :=
  (G.one (𝟙 (Spec (CommRingCat.of R)))).1
end
namespace AlgebraicCurves
open GoodReductionJacobian
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open scoped TensorProduct
universe u
noncomputable section
namespace GoodReductionJacobian
namespace RelativeGroupLaw
open RelativeGroupLaw
variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}


end RelativeGroupLaw
end GoodReductionJacobian
end
end RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.AbelianSchemes AlgebraicCurves.Geometry.AbelianSchemes.Theorems AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian.RelativeGroupLaw
open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open scoped TensorProduct
universe u
open GoodReductionJacobian
open GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw
variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
open GoodReductionJacobian.RelativeGroupLaw
theorem GoodReductionJacobian.RelativeGroupLaw.squareZeroUnitSection_comp (G :
  RelativeGroupLaw R f) :
    G.squareZeroUnitSection ≫ f = 𝟙 (Spec (CommRingCat.of R)) :=
  (G.one (𝟙 (Spec (CommRingCat.of R)))).2
end
namespace AlgebraicCurves
open GoodReductionJacobian
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open scoped TensorProduct
universe u
noncomputable section
namespace GoodReductionJacobian
namespace RelativeGroupLaw
open RelativeGroupLaw
variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}


theorem specMap_surjective_of_surjective_of_squareZero_kernel
    {R' S' : CommRingCat.{u}} (φ : R' ⟶ S')
    (hsurj : Function.Surjective φ) (hker : RingHom.ker φ.hom ^ 2 = ⊥) :
    Function.Surjective (Spec.map φ).base := by
  intro p
  have hkerp : RingHom.ker φ.hom ≤ p.asIdeal := fun x hx =>
    p.isPrime.mem_of_pow_mem 2 (by
      have h2 : x ^ 2 ∈ RingHom.ker φ.hom ^ 2 := Ideal.pow_mem_pow hx 2
      rw [hker, Ideal.mem_bot] at h2
      exact h2 ▸ p.asIdeal.zero_mem)
  have : p.asIdeal.IsPrime := p.isPrime
  refine ⟨⟨p.asIdeal.map φ.hom, Ideal.map_isPrime_of_surjective hsurj hkerp⟩,
    PrimeSpectrum.ext ?_⟩
  change Ideal.comap φ.hom (Ideal.map φ.hom p.asIdeal) = p.asIdeal
  exact (Ideal.comap_map_of_surjective φ.hom hsurj p.asIdeal).trans (sup_eq_left.mpr hkerp)

theorem range_subset_unitSection_of_reduces_to_one (G : RelativeGroupLaw R f)
    {R' S' : CommRingCat.{u}} (φ : R' ⟶ S')
    (hsurj : Function.Surjective φ) (hker : RingHom.ker φ.hom ^ 2 = ⊥)
    (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f)
    (hkred : schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t)) :
    Set.range k.1.base ⊆ Set.range G.squareZeroUnitSection.base := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := specMap_surjective_of_surjective_of_squareZero_kernel φ hsurj hker p
  have hcoe : (Spec.map φ ≫ k.1).base q = ((Spec.map φ ≫ t) ≫ G.squareZeroUnitSection).base q := by
    have h1 : Spec.map φ ≫ k.1 = (G.one (Spec.map φ ≫ t)).1 :=
      (GoodReductionJacobian.schemeHomOverComp_coe (Spec.map φ) rfl k).symm.trans (congrArg
        Subtype.val hkred)
    rw [h1, G.one_coe_eq_comp_one]; rfl
  refine ⟨(Spec.map φ ≫ t).base q, ?_⟩
  exact hcoe.symm.trans rfl

section RingTheory

variable {B R' S' : Type*} [CommRing B] [CommRing R'] [CommRing S']
variable [Algebra R B] [Algebra R R']
variable (ε₀ : B →ₐ[R] R) (φ : R' →+* S')

def augmentationLift : B →ₐ[R] R' := (Algebra.ofId R R').comp (ε₀.restrictScalars R)

theorem augmentationLift_apply (x : B) :
    augmentationLift ε₀ x = algebraMap R R' (ε₀ x) := by
  rfl

theorem map_mem_kernel_of_mem_augmentationIdeal (kR : B →ₐ[R] R')
    (hk : ∀ x, φ (kR x) = φ (augmentationLift ε₀ x))
    {a : B} (ha : a ∈ RingHom.ker ε₀) : kR a ∈ RingHom.ker φ := by
  rw [RingHom.mem_ker, hk a, augmentationLift_apply]
  rw [RingHom.mem_ker] at ha
  rw [ha, map_zero, map_zero]

theorem map_eq_zero_of_mem_augmentationIdeal_sq (hkerφ : RingHom.ker φ ^ 2 = ⊥)
    (kR : B →ₐ[R] R') (hk : ∀ x, φ (kR x) = φ (augmentationLift ε₀ x))
    {a : B} (ha : a ∈ (RingHom.ker ε₀) ^ 2) : kR a = 0 := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · have : kR x * kR y ∈ RingHom.ker φ ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (map_mem_kernel_of_mem_augmentationIdeal ε₀ φ kR hk hx)
        (map_mem_kernel_of_mem_augmentationIdeal ε₀ φ kR hk hy)
    rw [hkerφ, Ideal.mem_bot] at this
    rwa [map_mul]
  · rw [map_add, hx, hy, add_zero]

theorem sub_algebraMap_augmentation_mem_kernel (x : B) :
    x - algebraMap R B (ε₀ x) ∈ RingHom.ker ε₀ := by
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_self]

theorem eq_augmentationLift_of_vanishes_on_augmentationIdeal (kR : B →ₐ[R] R')
    (h0 : ∀ a ∈ RingHom.ker ε₀, kR a = 0) : kR = augmentationLift ε₀ := by
  ext x
  have key : kR (x - algebraMap R B (ε₀ x)) = 0 :=
    h0 _ (sub_algebraMap_augmentation_mem_kernel ε₀ x)
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at key
  rw [key, augmentationLift_apply]

end RingTheory

open CategoryTheory.Limits

abbrev squareZeroProductStructure : Limits.pullback f f ⟶ Spec (CommRingCat.of R) :=
  Limits.pullback.fst f f ≫ f

abbrev squareZeroProductFirstPoint : SchemeHomOver (squareZeroProductStructure (f := f)) f :=
  ⟨Limits.pullback.fst f f, rfl⟩

abbrev squareZeroProductSecondPoint : SchemeHomOver (squareZeroProductStructure (f := f)) f :=
  ⟨Limits.pullback.snd f f, Limits.pullback.condition.symm⟩

end RelativeGroupLaw
end GoodReductionJacobian
end
end RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.AbelianSchemes AlgebraicCurves.Geometry.AbelianSchemes.Theorems AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian.RelativeGroupLaw
open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open scoped TensorProduct
universe u
open GoodReductionJacobian
open GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw
variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw
open CategoryTheory.Limits
def GoodReductionJacobian.RelativeGroupLaw.squareZeroSchemeMul
    (G : RelativeGroupLaw R f) : Limits.pullback f f ⟶ A :=
  (G.mul squareZeroProductStructure squareZeroProductFirstPoint squareZeroProductSecondPoint).1
end
namespace AlgebraicCurves
open GoodReductionJacobian
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
open CategoryTheory
open AlgebraicGeometry
open NeronModelInfra
open scoped TensorProduct
universe u
noncomputable section
namespace GoodReductionJacobian
namespace RelativeGroupLaw
open RelativeGroupLaw
variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
open CategoryTheory.Limits


theorem squareZeroSchemeMul_over (G : RelativeGroupLaw R f) :
    G.squareZeroSchemeMul ≫ f = squareZeroProductStructure (f := f) :=
  (G.mul squareZeroProductStructure squareZeroProductFirstPoint squareZeroProductSecondPoint).2

theorem mul_coe_eq_pullbackLift_comp_squareZeroSchemeMul (G : RelativeGroupLaw R f)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x y : SchemeHomOver t f) :
    (G.mul t x y).1 =
      Limits.pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ G.squareZeroSchemeMul := by
  let ψ := Limits.pullback.lift x.1 y.1 (x.2.trans y.2.symm)
  have hψ : ψ ≫ squareZeroProductStructure (f := f) = t := by
    simp only [squareZeroProductStructure, ψ, ← Category.assoc, Limits.pullback.lift_fst]; exact x.2
  have h := G.mul_natural squareZeroProductStructure t ψ hψ
    squareZeroProductFirstPoint squareZeroProductSecondPoint
  have hfst : schemeHomOverComp ψ hψ squareZeroProductFirstPoint = x :=
    Subtype.ext (by
      rw [GoodReductionJacobian.schemeHomOverComp_coe]
      exact Limits.pullback.lift_fst _ _ _)
  have hsnd : schemeHomOverComp ψ hψ squareZeroProductSecondPoint = y :=
    Subtype.ext (by
      rw [GoodReductionJacobian.schemeHomOverComp_coe]
      exact Limits.pullback.lift_snd _ _ _)
  rw [hfst, hsnd] at h
  exact (congrArg Subtype.val h).symm

theorem squareZeroSchemeMul_unitPair (G : RelativeGroupLaw R f) :
    Limits.pullback.lift G.squareZeroUnitSection G.squareZeroUnitSection rfl ≫ G.squareZeroSchemeMul
      = G.squareZeroUnitSection := by
  have h := mul_coe_eq_pullbackLift_comp_squareZeroSchemeMul G
    (G.one (𝟙 _)) (G.one (𝟙 _))
  rw [G.one_mul] at h
  exact h.symm

end RelativeGroupLaw

end GoodReductionJacobian

namespace GoodReductionJacobian

namespace RelativeGroupLaw
open RelativeGroupLaw

variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

section FourTerm

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]

abbrev augmentationTensorPair (p q : B →ₐ[R] C) : (B ⊗[R] B) →ₐ[R] C :=
  Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)

theorem augmentationTensorPair_four_term_eq_zero (ε₀ : B →ₐ[R] R) {J : Ideal C} (hJ2 : J ^ 2 = ⊥)
    (p q : B →ₐ[R] C) (hp : ∀ a ∈ RingHom.ker ε₀, p a ∈ J)
    (hq : ∀ a ∈ RingHom.ker ε₀, q a ∈ J) (z : B ⊗[R] B) :
    augmentationTensorPair p q z - augmentationTensorPair p (augmentationLift ε₀) z
      - augmentationTensorPair (augmentationLift ε₀) q z
      + augmentationTensorPair (augmentationLift ε₀) (augmentationLift ε₀) z = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add]; linear_combination hx + hy
  | tmul b c =>
    simp only [augmentationTensorPair, Algebra.TensorProduct.lift_tmul]
    have key : (p b - augmentationLift ε₀ b) * (q c - augmentationLift ε₀ c) = 0 := by
      have hmem : (p b - augmentationLift ε₀ b) * (q c - augmentationLift ε₀ c) ∈ J ^ 2 := by
        rw [pow_two]
        refine Ideal.mul_mem_mul ?_ ?_
        · rw [augmentationLift_apply]
          have := hp _ (sub_algebraMap_augmentation_mem_kernel ε₀ b)
          rwa [map_sub, AlgHom.commutes] at this
        · rw [augmentationLift_apply]
          have := hq _ (sub_algebraMap_augmentation_mem_kernel ε₀ c)
          rwa [map_sub, AlgHom.commutes] at this
      rwa [hJ2, Ideal.mem_bot] at hmem
    linear_combination key

theorem augmentationTensorPair_reduces_to_augmentationLift
    (ε₀ : B →ₐ[R] R) {S' : Type*} [CommRing S']
    (φ : C →+* S') (p q : B →ₐ[R] C)
    (hp : ∀ b, φ (p b) = φ (augmentationLift ε₀ b)) (hq : ∀ b, φ (q b) = φ (augmentationLift ε₀ b))
    (z : B ⊗[R] B) :
    φ (augmentationTensorPair p q z)
      = φ (augmentationLift (augmentationTensorPair ε₀ ε₀) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c =>
    simp only [augmentationTensorPair, Algebra.TensorProduct.lift_tmul, augmentationLift_apply,
      map_mul, hp b, hq c, map_mul]

end FourTerm

section AffineBridge

variable (G : RelativeGroupLaw R f)
variable (B₁ : CommRingCat.{u}) (ι : Spec B₁ ⟶ A) [IsOpenImmersion ι]
variable (hιe : Set.range G.squareZeroUnitSection.base ⊆ Set.range ι.base)

variable {R' S' : CommRingCat.{u}} (φ : R' ⟶ S')
variable (hsurj : Function.Surjective φ) (hker : RingHom.ker φ.hom ^ 2 = ⊥)
variable (t : Spec R' ⟶ Spec (CommRingCat.of R))

def ReducesToIdentity (k : SchemeHomOver t f) : Prop :=
  schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t)

theorem reducesToIdentity_one : ReducesToIdentity G φ t (G.one t) :=
  G.one_natural t (Spec.map φ ≫ t) (Spec.map φ) rfl

theorem reducesToIdentity_mul {x y : SchemeHomOver t f}
    (hx : ReducesToIdentity G φ t x) (hy : ReducesToIdentity G φ t y) :
    ReducesToIdentity G φ t (G.mul t x y) := by
  unfold ReducesToIdentity at hx hy ⊢
  rw [G.mul_natural t (Spec.map φ ≫ t) (Spec.map φ) rfl x y, hx, hy, G.one_mul]

theorem reducesToIdentity_nsmul {k : SchemeHomOver t f} (hk : ReducesToIdentity G φ t k)
    (m : ℕ) : ReducesToIdentity G φ t (G.nsmul t m k) := by
  induction m with
  | zero => exact reducesToIdentity_one G φ t
  | succ m ih => rw [G.nsmul_succ]; exact reducesToIdentity_mul G φ t ih hk

def identityReductionRingHom (k : SchemeHomOver t f) (hk : ReducesToIdentity G φ t k) : B₁ ⟶ R' :=
  Spec.preimage (IsOpenImmersion.lift ι k.1
    ((range_subset_unitSection_of_reduces_to_one G φ hsurj hker t k hk).trans hιe))

theorem specMap_identityReductionRingHom (k : SchemeHomOver t f) (hk : ReducesToIdentity G φ t k) :
    Spec.map (identityReductionRingHom G B₁ ι hιe φ hsurj hker t k hk) ≫ ι = k.1 := by
  rw [identityReductionRingHom, Spec.map_preimage]; exact IsOpenImmersion.lift_fac _ _ _

theorem eq_of_identityReductionRingHom_eq {k k' : SchemeHomOver t f}
    (hk : ReducesToIdentity G φ t k) (hk' : ReducesToIdentity G φ t k')
    (h : identityReductionRingHom G B₁ ι hιe φ hsurj hker t k hk
      = identityReductionRingHom G B₁ ι hιe φ hsurj hker t k' hk') : k = k' :=
  Subtype.ext <| by
    rw [← specMap_identityReductionRingHom G B₁ ι hιe φ hsurj hker t k hk,
      ← specMap_identityReductionRingHom G B₁ ι hιe φ hsurj hker t k' hk', h]

theorem identityReductionRingHom_reduces (k : SchemeHomOver t f) (hk : ReducesToIdentity G φ t k) :
    ∀ b, φ.hom ((identityReductionRingHom G B₁ ι hιe φ hsurj hker t k hk).hom b)
      = φ.hom ((identityReductionRingHom G B₁ ι hιe φ hsurj hker t (G.one t)
          (reducesToIdentity_one G φ t)).hom b) := by
  intro b
  have heq : Spec.map φ ≫ Spec.map (identityReductionRingHom G B₁ ι hιe φ hsurj hker t k hk)
      = Spec.map φ ≫ Spec.map (identityReductionRingHom G B₁ ι hιe φ hsurj hker t (G.one t)
          (reducesToIdentity_one G φ t)) := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc,
      specMap_identityReductionRingHom, specMap_identityReductionRingHom,
      ← GoodReductionJacobian.schemeHomOverComp_coe (Spec.map φ) rfl k, hk,
      ← GoodReductionJacobian.schemeHomOverComp_coe (Spec.map φ) rfl (G.one t),
        reducesToIdentity_one]
  simp only [← Spec.map_comp] at heq
  have := Spec.map_injective heq
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom this) b

end AffineBridge

section TensorArgument

open Algebra.TensorProduct

variable (G : RelativeGroupLaw R f)
variable (B₁ : CommRingCat.{u}) [Algebra R B₁]
variable (ι : Spec B₁ ⟶ A) [IsOpenImmersion ι]
variable (hιf : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B₁)))
variable (hιe : Set.range G.squareZeroUnitSection.base ⊆ Set.range ι.base)

include hιf

theorem preimage_openImmersionLift_algebraMap {T : CommRingCat.{u}}
    (g : Spec T ⟶ A) (hrange : Set.range g.base ⊆ Set.range ι.base)
    (algT : CommRingCat.of R ⟶ T) (hg : g ≫ f = Spec.map algT) (r : R) :
    (Spec.preimage (IsOpenImmersion.lift ι g hrange)).hom (algebraMap R B₁ r)
      = algT.hom r := by
  have h2 : IsOpenImmersion.lift ι g hrange
      ≫ Spec.map (CommRingCat.ofHom (algebraMap R B₁)) = Spec.map algT := by
    rw [← hιf, ← Category.assoc, IsOpenImmersion.lift_fac, hg]
  have h3 := Spec.preimage_comp (IsOpenImmersion.lift ι g hrange)
    (Spec.map (CommRingCat.ofHom (algebraMap R B₁)))
  rw [h2, Spec.preimage_map, Spec.preimage_map] at h3
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h3.symm) r

def affineUnitAugmentation : (B₁ : Type u) →ₐ[R] R :=
  { (Spec.preimage (IsOpenImmersion.lift ι G.squareZeroUnitSection hιe)).hom with
    commutes' := fun r => preimage_openImmersionLift_algebraMap B₁ ι hιf
      G.squareZeroUnitSection hιe (𝟙 (CommRingCat.of R)) (G.squareZeroUnitSection_comp.trans
        (Spec.map_id _).symm) r }

theorem specMap_affineUnitAugmentation :
    Spec.map (CommRingCat.ofHom (affineUnitAugmentation G B₁ ι hιf hιe).toRingHom) ≫ ι
      = G.squareZeroUnitSection := by
  have : (CommRingCat.ofHom (affineUnitAugmentation G B₁ ι hιf hιe).toRingHom)
      = Spec.preimage (IsOpenImmersion.lift ι G.squareZeroUnitSection hιe) := by
    apply CommRingCat.hom_ext; rfl
  rw [this, Spec.map_preimage]; exact IsOpenImmersion.lift_fac _ _ _

omit hιf in

def augmentationTensorStructure : Spec (CommRingCat.of ((B₁ : Type u) ⊗[R] B₁))
    ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R ((B₁ : Type u) ⊗[R] B₁)))

def augmentationTensorPoint (ρ : (B₁ : Type u) →ₐ[R] ((B₁ : Type u) ⊗[R] B₁)) :
    SchemeHomOver (augmentationTensorStructure (R := R) B₁) f :=
  ⟨Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ ι, by
    rw [Category.assoc, hιf, ← Spec.map_comp]; congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    change ρ.toRingHom (algebraMap R B₁ r) = algebraMap R ((B₁ : Type u) ⊗[R] B₁) r
    exact ρ.commutes r⟩

def augmentationTensorMul : Spec (CommRingCat.of ((B₁ : Type u) ⊗[R] B₁)) ⟶ A :=
  (G.mul (augmentationTensorStructure (R := R) B₁)
    (augmentationTensorPoint B₁ ι hιf includeLeft)
    (augmentationTensorPoint B₁ ι hιf includeRight)).1

abbrev tensorAugmentation : ((B₁ : Type u) ⊗[R] B₁) →ₐ[R] R :=
  augmentationTensorPair (affineUnitAugmentation G B₁ ι hιf hιe)
    (affineUnitAugmentation G B₁ ι hιf hιe)

theorem tensorAugmentation_surjective :
    Function.Surjective (tensorAugmentation G B₁ ι hιf hιe) := fun r =>
  ⟨algebraMap R _ r, (tensorAugmentation G B₁ ι hιf hιe).commutes r⟩

theorem augmentationTensorMul_augmentation :
    Spec.map (CommRingCat.ofHom (tensorAugmentation G B₁ ι hιf hιe).toRingHom)
      ≫ augmentationTensorMul G B₁ ι hιf = G.squareZeroUnitSection := by
  set εε := tensorAugmentation G B₁ ι hιf hιe
  have hτ0 : Spec.map (CommRingCat.ofHom εε.toRingHom) ≫ augmentationTensorStructure (R := R) B₁
      = 𝟙 (Spec (CommRingCat.of R)) := by
    rw [augmentationTensorStructure, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext εε.commutes))
  have hξ : ∀ (ρ : (B₁ : Type u) →ₐ[R] ((B₁ : Type u) ⊗[R] B₁)),
      εε.comp ρ = affineUnitAugmentation G B₁ ι hιf hιe →
      schemeHomOverComp (Spec.map (CommRingCat.ofHom εε.toRingHom)) hτ0
        (augmentationTensorPoint B₁ ι hιf ρ) = G.one (𝟙 _) := fun ρ hρ => Subtype.ext <| by
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, augmentationTensorPoint,
      ← Category.assoc,
      ← Spec.map_comp]
    rw [show (G.one (𝟙 _)).1 = G.squareZeroUnitSection from rfl,
      ← specMap_affineUnitAugmentation G B₁ ι hιf hιe]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun b =>
      (DFunLike.congr_fun (congrArg AlgHom.toRingHom hρ) b :))
  have h := G.mul_natural (augmentationTensorStructure (R := R) B₁) (𝟙 _)
    (Spec.map (CommRingCat.ofHom εε.toRingHom)) hτ0
    (augmentationTensorPoint B₁ ι hιf includeLeft) (augmentationTensorPoint B₁ ι hιf includeRight)
  rw [hξ includeLeft (Algebra.TensorProduct.lift_comp_includeLeft _ _ _),
    hξ includeRight (Algebra.TensorProduct.lift_comp_includeRight' _ _ _), G.one_mul] at h
  exact congrArg Subtype.val h

theorem range_squareZeroTensorMul_subset_chart :
    Set.range (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (RingHom.ker (tensorAugmentation G B₁ ι hιf hιe).toRingHom ^ 2)))
      ≫ augmentationTensorMul G B₁ ι hιf).base ⊆ Set.range ι.base := by
  set εε := tensorAugmentation G B₁ ι hιf hιe
  set 𝔐 := RingHom.ker εε.toRingHom
  rintro _ ⟨p, rfl⟩
  set P := (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (𝔐 ^ 2)))).base p with hPdef
  have h𝔐P : 𝔐 ≤ P.asIdeal := by
    intro x hx
    refine P.isPrime.mem_of_pow_mem 2 ?_
    have hx2 : Ideal.Quotient.mk (𝔐 ^ 2) (x ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx 2)
    change Ideal.Quotient.mk (𝔐 ^ 2) (x ^ 2) ∈ p.asIdeal
    rw [hx2]; exact p.asIdeal.zero_mem
  have : P.asIdeal.IsPrime := P.isPrime
  let q : PrimeSpectrum R := ⟨P.asIdeal.map εε.toRingHom,
    Ideal.map_isPrime_of_surjective (tensorAugmentation_surjective G B₁ ι hιf hιe) h𝔐P⟩
  have hqP : (Spec.map (CommRingCat.ofHom εε.toRingHom)).base q = P := PrimeSpectrum.ext <| by
    change Ideal.comap εε.toRingHom (P.asIdeal.map εε.toRingHom) = P.asIdeal
    exact (Ideal.comap_map_of_surjective _
      (tensorAugmentation_surjective G B₁ ι hιf hιe) P.asIdeal).trans (sup_eq_left.mpr h𝔐P)
  refine hιe ⟨q, ?_⟩
  change G.squareZeroUnitSection.base q = (augmentationTensorMul G B₁ ι hιf).base P
  rw [← hqP, ← augmentationTensorMul_augmentation G B₁ ι hιf hιe]
  rfl

def squareZeroComultiplication : B₁ ⟶ CommRingCat.of
    (((B₁ : Type u) ⊗[R] B₁) ⧸ RingHom.ker (tensorAugmentation G B₁ ι hιf hιe).toRingHom ^ 2) :=
  Spec.preimage (IsOpenImmersion.lift ι _ (range_squareZeroTensorMul_subset_chart G B₁ ι hιf hιe))

theorem specMap_squareZeroComultiplication :
    Spec.map (squareZeroComultiplication G B₁ ι hιf hιe) ≫ ι
      = Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (RingHom.ker (tensorAugmentation G B₁ ι hιf hιe).toRingHom ^ 2)))
        ≫ augmentationTensorMul G B₁ ι hιf := by
  rw [squareZeroComultiplication, Spec.map_preimage]; exact IsOpenImmersion.lift_fac _ _ _

variable {R' S' : CommRingCat.{u}} (φ : R' ⟶ S')
variable (hsurj : Function.Surjective φ) (hker : RingHom.ker φ.hom ^ 2 = ⊥)
variable (t : Spec R' ⟶ Spec (CommRingCat.of R))

variable [Algebra R R'] (htR' : (algebraMap R R' : R →+* R') = (Spec.preimage t).hom)

include hιe htR' in

def identityReductionAlgHom (k : SchemeHomOver t f) (hk : ReducesToIdentity G φ t k) :
    (B₁ : Type u) →ₐ[R] R' :=
  { (identityReductionRingHom G B₁ ι hιe φ hsurj hker t k hk).hom with
    commutes' := fun r => (preimage_openImmersionLift_algebraMap B₁ ι hιf k.1 _
      (Spec.preimage t) (k.2.trans (Spec.map_preimage t).symm) r).trans
      (DFunLike.congr_fun htR'.symm r) }

include htR' in
theorem identityReductionAlgHom_apply (k : SchemeHomOver t f) (hk : ReducesToIdentity G φ t k)
    (b : B₁) :
    identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' k hk b
      = (identityReductionRingHom G B₁ ι hιe φ hsurj hker t k hk).hom b := by
  have _ := hιf; have _ := htR'; rfl

include htR' in
theorem identityReductionAlgHom_one :
    identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.one t)
        (reducesToIdentity_one G φ t) =
      augmentationLift (affineUnitAugmentation G B₁ ι hιf hιe) := by
  apply AlgHom.ext; intro b
  rw [identityReductionAlgHom_apply, augmentationLift_apply]
  have heq : Spec.map (identityReductionRingHom G B₁ ι hιe φ hsurj hker t (G.one t)
      (reducesToIdentity_one G φ t))
      = t ≫ Spec.map (CommRingCat.ofHom (affineUnitAugmentation G B₁ ι hιf hιe).toRingHom) := by
    rw [← cancel_mono ι, specMap_identityReductionRingHom, Category.assoc,
      specMap_affineUnitAugmentation,
      G.one_coe_eq_comp_one]; rfl
  have hmap : identityReductionRingHom G B₁ ι hιe φ hsurj hker t (G.one t)
      (reducesToIdentity_one G φ t)
      = CommRingCat.ofHom (affineUnitAugmentation G B₁ ι hιf hιe).toRingHom ≫ Spec.preimage t :=
    Spec.map_injective (heq.trans (by rw [Spec.map_comp, Spec.map_preimage]))
  refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hmap) b).trans ?_
  exact DFunLike.congr_fun htR'.symm _

include htR' in
theorem mul_eq_tensorPair_comp_augmentationTensorMul
    (x y : SchemeHomOver t f) (hx : ReducesToIdentity G φ t x) (hy : ReducesToIdentity G φ t y) :
    (G.mul t x y).1
      = Spec.map (CommRingCat.ofHom (augmentationTensorPair
          (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' x hx)
          (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' y hy)).toRingHom)
        ≫ augmentationTensorMul G B₁ ι hιf := by
  set ψ := augmentationTensorPair (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' x hx)
    (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' y hy)
  have hτ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      augmentationTensorStructure (R := R) B₁ = t := by
    rw [augmentationTensorStructure, ← Spec.map_comp, ← Spec.map_preimage t]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    exact (ψ.commutes r).trans (DFunLike.congr_fun htR' r)
  have hξ : ∀ (ρ : (B₁ : Type u) →ₐ[R] ((B₁ : Type u) ⊗[R] B₁)) (z : SchemeHomOver t f)
      (hz : ReducesToIdentity G φ t z),
      ψ.comp ρ = identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' z hz →
      schemeHomOverComp (Spec.map (CommRingCat.ofHom ψ.toRingHom)) hτ
        (augmentationTensorPoint B₁ ι hιf ρ) = z := fun ρ z hz hρ => by
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, augmentationTensorPoint,
      ← Category.assoc,
      ← Spec.map_comp]
    rw [← specMap_identityReductionRingHom G B₁ ι hιe φ hsurj hker t z hz]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun b =>
      (DFunLike.congr_fun hρ b).trans rfl)
  have h := G.mul_natural (augmentationTensorStructure (R := R) B₁) t
    (Spec.map (CommRingCat.ofHom ψ.toRingHom)) hτ
    (augmentationTensorPoint B₁ ι hιf includeLeft) (augmentationTensorPoint B₁ ι hιf includeRight)
  rw [hξ includeLeft x hx (Algebra.TensorProduct.lift_comp_includeLeft _ _ _),
    hξ includeRight y hy (Algebra.TensorProduct.lift_comp_includeRight' _ _ _)] at h
  exact (congrArg Subtype.val h).symm

include htR' in
theorem identityReductionAlgHom_congr {k k' : SchemeHomOver t f}
    (hk : ReducesToIdentity G φ t k) (hk' : ReducesToIdentity G φ t k') (h : k = k') (b : B₁) :
    identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' k hk b
      = identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' k' hk' b := by
  subst h; rfl

include htR' in
theorem identityReductionAlgHom_reduces (k : SchemeHomOver t f) (hk : ReducesToIdentity G φ t k)
    (b : B₁) :
    φ.hom (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' k hk b)
      = φ.hom (augmentationLift (affineUnitAugmentation G B₁ ι hιf hιe) b) := by
  rw [identityReductionAlgHom_apply,
    identityReductionRingHom_reduces G B₁ ι hιe φ hsurj hker t k hk,
    ← identityReductionAlgHom_apply G B₁ ι hιf hιe φ hsurj hker t htR',
    identityReductionAlgHom_one]

include htR' in
theorem identityReductionAlgHom_mul_four_term (x y : SchemeHomOver t f)
    (hx : ReducesToIdentity G φ t x) (hy : ReducesToIdentity G φ t y) (b : B₁) :
    identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.mul t x y)
        (reducesToIdentity_mul G φ t hx hy) b
      - identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' x hx b
      - identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' y hy b
      + identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.one t)
          (reducesToIdentity_one G φ t) b = 0 := by
  set ε₀ := affineUnitAugmentation G B₁ ι hιf hιe
  set εε := tensorAugmentation G B₁ ι hιf hιe
  set 𝔐 := RingHom.ker εε.toRingHom
  have he := reducesToIdentity_one G φ t
  have hψ2 : ∀ (p q : SchemeHomOver t f) (hp : ReducesToIdentity G φ t p)
      (hq : ReducesToIdentity G φ t q), ∀ a ∈ 𝔐 ^ 2,
      (augmentationTensorPair (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' p hp)
        (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' q hq)).toRingHom a = 0 :=
    fun p q hp hq a ha => map_eq_zero_of_mem_augmentationIdeal_sq εε φ.hom hker _
      (augmentationTensorPair_reduces_to_augmentationLift ε₀ φ.hom _ _
        (identityReductionAlgHom_reduces G B₁ ι hιf hιe φ hsurj hker t htR' p hp)
        (identityReductionAlgHom_reduces G B₁ ι hιf hιe φ hsurj hker t htR' q hq)) ha
  have hfac : ∀ (p q : SchemeHomOver t f) (hp : ReducesToIdentity G φ t p)
      (hq : ReducesToIdentity G φ t q),
      identityReductionRingHom G B₁ ι hιe φ hsurj hker t (G.mul t p q)
          (reducesToIdentity_mul G φ t hp hq)
        = squareZeroComultiplication G B₁ ι hιf hιe ≫ CommRingCat.ofHom (Ideal.Quotient.lift (𝔐 ^ 2)
            (augmentationTensorPair
              (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' p hp)
              (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' q hq)).toRingHom
            (hψ2 p q hp hq)) := fun p q hp hq => by
    apply Spec.map_injective
    rw [← cancel_mono ι, specMap_identityReductionRingHom, Spec.map_comp, Category.assoc,
      specMap_squareZeroComultiplication, ← Category.assoc, ← Spec.map_comp,
      mul_eq_tensorPair_comp_augmentationTensorMul G B₁ ι hιf hιe φ hsurj hker t htR' p q hp hq]
    exact congrArg (· ≫ augmentationTensorMul G B₁ ι hιf) (congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun a =>
        (Ideal.Quotient.lift_mk (𝔐 ^ 2) _ (hψ2 p q hp hq) (a := a)).symm)))
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((squareZeroComultiplication G B₁ ι hιf hιe).hom b)
  have h4 : ∀ (p q : SchemeHomOver t f) (hp : ReducesToIdentity G φ t p)
      (hq : ReducesToIdentity G φ t q),
      identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.mul t p q)
          (reducesToIdentity_mul G φ t hp hq) b
        = augmentationTensorPair (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' p hp)
            (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' q hq) z := by
    intro p q hp hq
    have step : (identityReductionRingHom G B₁ ι hιe φ hsurj hker t (G.mul t p q)
          (reducesToIdentity_mul G φ t hp hq)).hom b
        = Ideal.Quotient.lift (𝔐 ^ 2) _ (hψ2 p q hp hq)
            ((squareZeroComultiplication G B₁ ι hιf hιe).hom b) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hfac p q hp hq)) b
    rw [identityReductionAlgHom_apply, step, ← hz]
    exact Ideal.Quotient.lift_mk _ _ _
  rw [h4 x y hx hy,
    identityReductionAlgHom_congr G B₁ ι hιf hιe φ hsurj hker t htR' hx
      (reducesToIdentity_mul G φ t hx he) (G.mul_one t x).symm b,
    h4 x (G.one t) hx he,
    identityReductionAlgHom_congr G B₁ ι hιf hιe φ hsurj hker t htR' hy
      (reducesToIdentity_mul G φ t he hy) (G.one_mul t y).symm b,
    h4 (G.one t) y he hy,
    identityReductionAlgHom_congr G B₁ ι hιf hιe φ hsurj hker t htR' he
      (reducesToIdentity_mul G φ t he he) (G.one_mul t (G.one t)).symm b,
    h4 (G.one t) (G.one t) he he, identityReductionAlgHom_one]
  exact augmentationTensorPair_four_term_eq_zero ε₀ hker _ _
    (fun a ha => map_mem_kernel_of_mem_augmentationIdeal ε₀ φ.hom _
      (identityReductionAlgHom_reduces G B₁ ι hιf hιe φ hsurj hker t htR' x hx) ha)
    (fun a ha => map_mem_kernel_of_mem_augmentationIdeal ε₀ φ.hom _
      (identityReductionAlgHom_reduces G B₁ ι hιf hιe φ hsurj hker t htR' y hy) ha) z

include htR' in
theorem identityReductionAlgHom_nsmul_sub (k : SchemeHomOver t f) (hk : ReducesToIdentity G φ t k)
    (m : ℕ) (b : B₁) :
    identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.nsmul t m k)
        (reducesToIdentity_nsmul G φ t hk m) b
      - identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.one t)
          (reducesToIdentity_one G φ t) b
    = m • (identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' k hk b
      - identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.one t)
          (reducesToIdentity_one G φ t) b) := by
  induction m with
  | zero =>
    rw [zero_smul,
      identityReductionAlgHom_congr G B₁ ι hιf hιe φ hsurj hker t htR'
        (reducesToIdentity_nsmul G φ t hk 0) (reducesToIdentity_one G φ t)
        (G.nsmul_zero t k) b,
      sub_self]
  | succ m ih =>
    have h4 := identityReductionAlgHom_mul_four_term G B₁ ι hιf hιe φ hsurj hker t htR'
      (G.nsmul t m k) k (reducesToIdentity_nsmul G φ t hk m) hk b
    rw [identityReductionAlgHom_congr G B₁ ι hιf hιe φ hsurj hker t htR'
        (reducesToIdentity_nsmul G φ t hk (m + 1))
        (reducesToIdentity_mul G φ t (reducesToIdentity_nsmul G φ t hk m) hk)
        (G.nsmul_succ t m k) b,
      succ_nsmul, ← ih]
    linear_combination h4

end TensorArgument

end RelativeGroupLaw

end GoodReductionJacobian

section IsUnitDischarge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace GoodReductionJacobian

namespace RelativeGroupLaw
open RelativeGroupLaw

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem squareZeroKernelNTorsionFree_of_isUnit (G : RelativeGroupLaw R f)
    {n : ℕ} (hn : IsUnit (n : R)) :
    SquareZeroKernelNTorsionFree G n := by
  intro R' S' φ hsurj hker t k hk hnk
  let pt : (Spec (CommRingCat.of R) : Scheme.{u}) := IsLocalRing.closedPoint R
  let j := A.affineCover.idx (G.squareZeroUnitSection.base pt)
  let B₁ : CommRingCat.{u} := CommRingCat.of Γ(A.affineCover.X j, ⊤)
  have : IsAffine (A.affineCover.X j) := inferInstance
  let ι : Spec B₁ ⟶ A := (A.affineCover.X j).isoSpec.inv ≫ A.affineCover.f j
  have : IsOpenImmersion ι := inferInstance
  let : Algebra R B₁ := (Spec.preimage (ι ≫ f)).hom.toAlgebra
  have hιf : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B₁)) :=
    (Spec.map_preimage (ι ≫ f)).symm.trans (congrArg Spec.map (CommRingCat.hom_ext rfl))
  have hιe : Set.range G.squareZeroUnitSection.base ⊆ Set.range ι.base := by
    have hpt : G.squareZeroUnitSection.base pt ∈ Set.range ι.base := by
      obtain ⟨q, hq⟩ := A.affineCover.covers (G.squareZeroUnitSection.base pt)
      exact ⟨(A.affineCover.X j).isoSpec.hom.base q, by
        change (((A.affineCover.X j).isoSpec.hom ≫ (A.affineCover.X j).isoSpec.inv)
          ≫ A.affineCover.f j).base q = _
        rw [Iso.hom_inv_id, Category.id_comp]; exact hq⟩
    have hopen : IsOpen (G.squareZeroUnitSection.base ⁻¹' Set.range ι.base) :=
      ι.isOpenEmbedding.isOpen_range.preimage G.squareZeroUnitSection.base.hom.continuous
    rintro _ ⟨p, rfl⟩
    exact (IsLocalRing.specializes_closedPoint p).mem_open hopen hpt
  let : Algebra R R' := (Spec.preimage t).hom.toAlgebra
  have htR' : (algebraMap R R' : R →+* R') = (Spec.preimage t).hom := rfl
  have hδ := identityReductionAlgHom_nsmul_sub G B₁ ι hιf hιe φ hsurj hker t htR' k hk n
  simp only [identityReductionAlgHom_congr G B₁ ι hιf hιe φ hsurj hker t htR'
    (reducesToIdentity_nsmul G φ t hk n) (reducesToIdentity_one G φ t) hnk,
    sub_self, nsmul_eq_mul] at hδ
  have hun : IsUnit (n : R') := by
    have := hn.map (algebraMap R R'); rwa [map_natCast] at this
  have hkR0 : ∀ b, identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' k hk b
      = identityReductionAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.one t)
          (reducesToIdentity_one G φ t) b := fun b =>
    sub_eq_zero.mp (hun.mul_left_cancel ((hδ b).symm.trans (mul_zero _).symm))
  refine eq_of_identityReductionRingHom_eq G B₁ ι hιe φ hsurj hker t hk
    (reducesToIdentity_one G φ t) (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
  exact (identityReductionAlgHom_apply G B₁ ι hιf hιe φ hsurj hker t htR' k hk b).symm.trans
    ((hkR0 b).trans (identityReductionAlgHom_apply G B₁ ι hιf hιe φ hsurj hker t htR'
      (G.one t) (reducesToIdentity_one G φ t) b))

end RelativeGroupLaw

end GoodReductionJacobian

end IsUnitDischarge

end

namespace GoodReductionJacobian
namespace RelativeGroupLaw
open RelativeGroupLaw
end GoodReductionJacobian.RelativeGroupLaw
open scoped RelativeGroupLaw in
open CategoryTheory AlgebraicGeometry NeronModelInfra in
open GoodReductionJacobian in
theorem
  GoodReductionJacobian.RelativeGroupLaw.eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (n : ℕ) (hn : IsUnit (n : R))
    (R' S' : CommRingCat.{u}) (φ : R' ⟶ S') (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ.hom ^ 2 = ⊥)
    (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f)
    (hk : schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t))
    (hnk : G.nsmul t n k = G.one t) :
    k = G.one t :=
  GoodReductionJacobian.RelativeGroupLaw.squareZeroKernelNTorsionFree_of_isUnit G hn R' S' φ
    hφ hker t k hk hnk

end RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

namespace GoodReductionJacobian

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
export
  RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian
  (RelativeGroupLaw.eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit_of_isLocalRing)

end GoodReductionJacobian

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
open GoodReductionJacobian.RelativeGroupLaw
theorem formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R)) :
    FormallyUnramified (G.schemeNsmul n) :=
  GoodReductionJacobian.RelativeGroupLaw.formallyUnramified_schemeNsmul_of_forall_sqZero G hcomm n
    (fun R' S' φ hφ hker t k hk hnk ↦
      eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit_of_isLocalRing
        G n hn R' S' φ hφ hker t k hk hnk)
end GoodReductionJacobian.RelativeGroupLaw
end ProofImplementation

end Src_DotTwoNYLL11

section Src_DotTwoNYLLUFD01

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing

open IsLocalRing RingTheory

namespace Ws14Port

universe u v

open IsLocalRing RingTheory RingTheory.Sequence Module

section

variable (R S M : Type*) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable [AddCommGroup M] [Module R M] [Module S M] [Algebra R S] [IsScalarTower R S M]
variable [IsLocalHom (algebraMap R S)]

open IsLocalRing
open RingTheory
open Module
open RingTheory.Sequence

noncomputable section

scoped instance instSubsingletonQuotientOfSubsingleton [Subsingleton M] (N : Submodule R M) :
    Subsingleton (M ⧸ N) :=
  Function.Surjective.subsingleton N.mkQ_surjective

lemma Module.length_le_depth (s : List R)
    (hs : Sequence.IsWeaklyRegular M s) (hs' : ∀ r ∈ s, r ∈ maximalIdeal R) :
    s.length ≤ Module.depth R M :=
  le_sSup ⟨s, hs, hs', rfl⟩

lemma Module.depth_of_subsingleton [Subsingleton M] :
    Module.depth R M = ⊤ := by
  rw [Module.depth, sSup_eq_top]
  rintro b hb
  obtain ⟨b, rfl⟩ := ENat.ne_top_iff_exists.mp hb.ne
  simp only [Set.mem_ofPred_eq, exists_prop, ↓existsAndEq, and_true, Nat.cast_lt]
  refine ⟨List.replicate b.succ 0, ⟨?_, ?_⟩, ?_⟩
  · refine  (Sequence.isWeaklyRegular_iff_Fin ..).mpr fun i ↦ ?_
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  · intro r hr
    rw [List.eq_of_mem_replicate hr]
    exact zero_mem _
  · rw [List.length_replicate]
    exact Nat.lt_succ_self b

lemma Module.depth_of_isScalarTower :
    Module.depth R M ≤ Module.depth S M := by
  refine sSup_le_sSup ?_
  rintro _ ⟨s, hs₁, hs₂, rfl⟩
  rw [← Sequence.isWeaklyRegular_map_algebraMap_iff S M s] at hs₁
  exact ⟨_, hs₁, by simpa, by rw [List.length_map]⟩

open scoped Pointwise in
lemma Module.depth_le_krullDim_support [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ Order.krullDim (Module.support R M) :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    depth_le_krullDim_support → sharedProof in
  sharedProof R M

lemma Module.depth_le_dim_annihilator
    [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ ringKrullDim (R ⧸ Module.annihilator R M) := by
  rw [ringKrullDim_quotient, ← Module.support_eq_zeroLocus]
  exact Module.depth_le_krullDim_support _ _

lemma Module.depth_le_dim [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ ringKrullDim R :=
  (depth_le_dim_annihilator R M).trans (ringKrullDim_quotient_le _)

lemma isSMulRegular_iff_of_free {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Nontrivial M] {r : R} :
    IsSMulRegular M r ↔ IsSMulRegular R r := by
  let I := Module.Free.ChooseBasisIndex R M
  let b : Module.Basis I R M := Module.Free.chooseBasis R M
  constructor
  · intro H m n h
    have i : I := Nonempty.some inferInstance
    have := @H (m • b i) (n • b i) (by
      change r • (m • b i) = r • (n • b i)
      rw [← mul_smul, ← mul_smul]
      exact congrArg (fun a : R => a • b i) h)
    simpa using congr(b.repr $this i)
  · intro H m n h
    apply b.repr.injective
    ext i
    replace h := congr(b.repr $h i)
    simp only [map_smul] at h
    exact H h

lemma RingTheory.Sequence.isWeaklyRegular_of_subsingleton
    {R : Type*} (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton R] (s : List R) : Sequence.IsWeaklyRegular M s :=
  have : Subsingleton M := Module.subsingleton R M
  (isWeaklyRegular_iff_Fin ..).mpr fun _ _ _ _ ↦ Subsingleton.elim _ _

open scoped Pointwise TensorProduct in
lemma RingTheory.Sequence.isWeaklyRegular_of_free_aux
    {R : Type u} {M : Type max u v} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Nontrivial M] {s : List R} :
      Sequence.IsWeaklyRegular M s ↔ Sequence.IsWeaklyRegular R s :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.RingTheory.Sequence renaming
    isWeaklyRegular_of_free_aux → sharedProof in
  sharedProof (R := R) (M := M) (s := s)

lemma RingTheory.Sequence.isWeaklyRegular_of_free
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Nontrivial M] {s : List R} :
      Sequence.IsWeaklyRegular M s ↔ Sequence.IsWeaklyRegular R s := by
  let b := Module.Free.chooseBasis R M
  have : Nontrivial R := Module.nontrivial R M
  rw [b.repr.isWeaklyRegular_congr, isWeaklyRegular_of_free_aux]

lemma Module.depth_le_of_free [Module.Free R M] : Module.depth R R ≤ Module.depth R M := by
  cases subsingleton_or_nontrivial M
  · simp [Module.depth_of_subsingleton]
  apply sSup_le_sSup
  rintro _ ⟨s, hs, hs', rfl⟩
  refine ⟨s, Ws14Port.RingTheory.Sequence.isWeaklyRegular_of_free.mpr hs, hs', rfl⟩

lemma Module.faithfulSMul_of_depth_eq_ringKrullDim [IsDomain R] [Nontrivial M] [Module.Finite R M]
    (H : ringKrullDim R < ⊤) (H' : .some (Module.depth R M) = ringKrullDim R) :
    FaithfulSMul R M :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    faithfulSMul_of_depth_eq_ringKrullDim → sharedProof in
  sharedProof R M H H'

end

end

section

open IsLocalRing
open PowerSeries
open scoped Pointwise

noncomputable section

namespace PowerSeries
open PowerSeries

variable {R : Type*} [CommRing R]

lemma isSMulRegular_X : IsSMulRegular R⟦X⟧ (X : R⟦X⟧) := by
  intro f g h
  simp only [smul_eq_mul] at h
  ext n
  simpa only [coeff_succ_X_mul] using congrArg (coeff (n + 1)) h

lemma ker_constantCoeff : RingHom.ker (constantCoeff (R := R)) = Ideal.span {(X : R⟦X⟧)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]

def quotSpanXEquiv : (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) ≃+* R :=
  (Ideal.quotEquivOfEq ker_constantCoeff.symm).trans
    (RingHom.quotientKerEquivOfSurjective constantCoeff_surj)

@[local simp]
lemma quotSpanXEquiv_mk (f : R⟦X⟧) :
    quotSpanXEquiv (Ideal.Quotient.mk _ f) = constantCoeff f := by
  simp only [quotSpanXEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq]
  rfl

lemma smul_top_eq_span_X :
    (X : R⟦X⟧) • (⊤ : Ideal R⟦X⟧) = Ideal.span {(X : R⟦X⟧)} := by
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]

section IsLocalRing

variable [IsLocalRing R]

scoped instance instIsLocalRingPowerSeries' : IsLocalRing R⟦X⟧ :=
  inferInstanceAs (IsLocalRing (MvPowerSeries Unit R))

lemma mem_maximalIdeal_iff {f : R⟦X⟧} :
    f ∈ maximalIdeal R⟦X⟧ ↔ constantCoeff f ∈ maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, isUnit_iff_constantCoeff]

lemma X_mem_maximalIdeal : (X : R⟦X⟧) ∈ maximalIdeal R⟦X⟧ := by
  rw [mem_maximalIdeal_iff, constantCoeff_X]
  exact zero_mem _

lemma C_mem_maximalIdeal {r : R} (hr : r ∈ maximalIdeal R) :
    (C r : R⟦X⟧) ∈ maximalIdeal R⟦X⟧ := by
  rwa [mem_maximalIdeal_iff, constantCoeff_C]

end IsLocalRing

def quotXSMulTopAddEquiv : QuotSMulTop (X : R⟦X⟧) R⟦X⟧ ≃+ R :=
  ((Ideal.quotEquivOfEq (R := R⟦X⟧) (smul_top_eq_span_X (R := R))).trans
    (quotSpanXEquiv (R := R))).toAddEquiv

@[local simp]
lemma quotXSMulTopAddEquiv_mk (f : R⟦X⟧) :
    quotXSMulTopAddEquiv (Submodule.Quotient.mk f) = constantCoeff f := by
  change quotSpanXEquiv ((Ideal.quotEquivOfEq smul_top_eq_span_X) (Submodule.Quotient.mk f)) =
    constantCoeff f
  simp only [Ideal.quotEquivOfEq]
  rfl

lemma quotXSMulTopAddEquiv_smul (r : R) (m : QuotSMulTop (X : R⟦X⟧) R⟦X⟧) :
    quotXSMulTopAddEquiv ((C r : R⟦X⟧) • m) = r • quotXSMulTopAddEquiv m := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, quotXSMulTopAddEquiv_mk, quotXSMulTopAddEquiv_mk,
    smul_eq_mul, smul_eq_mul, map_mul, constantCoeff_C]

lemma isWeaklyRegular_X_cons_map_C {s : List R} (hs : Sequence.IsWeaklyRegular R s) :
    Sequence.IsWeaklyRegular R⟦X⟧ ((X : R⟦X⟧) :: s.map C) := by
  rw [Sequence.isWeaklyRegular_cons_iff]
  refine ⟨isSMulRegular_X, ?_⟩
  rw [AddEquiv.isWeaklyRegular_congr (e := quotXSMulTopAddEquiv)
    (bs := s) (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr
      fun r _ m ↦ quotXSMulTopAddEquiv_smul r m))]
  exact hs

section Depth

variable (R) [IsLocalRing R]

lemma le_depth_of_isWeaklyRegular {s : List R} (hs : Sequence.IsWeaklyRegular R s)
    (hs' : ∀ r ∈ s, r ∈ maximalIdeal R) :
    (s.length : ℕ∞) + 1 ≤ Module.depth R⟦X⟧ R⟦X⟧ := by
  have key := Module.length_le_depth R⟦X⟧ R⟦X⟧ ((X : R⟦X⟧) :: s.map C)
    (isWeaklyRegular_X_cons_map_C hs) ?_
  · simpa [add_comm] using key
  · rintro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact X_mem_maximalIdeal
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      exact C_mem_maximalIdeal (hs' a ha)

lemma natCast_succ_le_depth {d : ℕ} (hd : (d : ℕ∞) ≤ Module.depth R R) :
    ((d + 1 : ℕ) : ℕ∞) ≤ Module.depth R⟦X⟧ R⟦X⟧ :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.PowerSeries renaming
    natCast_succ_le_depth → sharedProof in
  sharedProof R hd

end Depth

section KrullDim

variable (R) [IsNoetherianRing R] [IsLocalRing R]

lemma ringKrullDim_powerSeries : ringKrullDim R⟦X⟧ = ringKrullDim R + 1 := by
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
    (R := R⟦X⟧) (x := X) isSMulRegular_X X_mem_maximalIdeal
  rw [ringKrullDim_eq_of_ringEquiv (quotSpanXEquiv (R := R))] at h
  exact h.symm

end KrullDim

end PowerSeries

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R]

private theorem ringKrullDim_lt_top_rootAux {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] : ringKrullDim S < ⊤ :=
  ringKrullDim_lt_top

namespace IsCohenMacaulayOfDim
open IsCohenMacaulayOfDim

variable {R} {d : ℕ}

lemma ringKrullDim_lt_top [IsNoetherianRing R] (_ : IsCohenMacaulayOfDim R d) :
    ringKrullDim R < ⊤ :=
  ringKrullDim_lt_top_rootAux

lemma patching_hypotheses {Λ Rₒₒ : Type*} [CommRing Λ] [IsLocalRing Λ] [CommRing Rₒₒ]
    [IsLocalRing Rₒₒ] [IsNoetherianRing Rₒₒ]
    (hΛ : IsCohenMacaulayOfDim Λ d) (hR : IsCohenMacaulayOfDim Rₒₒ d) :
    ringKrullDim Rₒₒ < ⊤ ∧ .some (Module.depth Λ Λ) = ringKrullDim Rₒₒ := by
  refine ⟨IsCohenMacaulayOfDim.ringKrullDim_lt_top hR, ?_⟩
  rw [hR.ringKrullDim_eq, hΛ.depth_eq]
  rfl

lemma Module.depth_le_depth_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    Module.depth R R ≤ Module.depth S S := by
  refine sSup_le_sSup ?_
  rintro _ ⟨s, hs, hs', rfl⟩
  refine ⟨s.map e, ?_, ?_, by rw [List.length_map]⟩
  · exact (AddEquiv.isWeaklyRegular_congr (e := e.toAddEquiv)
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
        fun r _ x ↦ by simp [smul_eq_mul]))).mp hs
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal a).mp (hs' a ha))
      (by simpa using hu.map e.symm.toRingHom)

lemma of_ringEquiv {S : Type*} [CommRing S] [IsLocalRing S] (e : R ≃+* S)
    (h : IsCohenMacaulayOfDim R d) : IsCohenMacaulayOfDim S d := by
  refine ⟨(ringKrullDim_eq_of_ringEquiv e).symm.trans h.1, le_antisymm ?_ ?_⟩
  · exact (Module.depth_le_depth_of_ringEquiv e.symm).trans (le_of_eq h.2)
  · exact (le_of_eq h.2.symm).trans (Module.depth_le_depth_of_ringEquiv e)

lemma of_field (K : Type*) [Field K] : IsCohenMacaulayOfDim K 0 := by
  refine ⟨by rw [ringKrullDim_eq_zero_of_field K]; rfl, le_antisymm ?_ zero_le⟩
  have h := Module.depth_le_dim K K
  rw [ringKrullDim_eq_zero_of_field K] at h
  exact_mod_cast h

lemma of_isDiscreteValuationRing (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞]
    [IsDiscreteValuationRing 𝓞] : IsCohenMacaulayOfDim 𝓞 1 :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.IsLocalRing.IsCohenMacaulayOfDim renaming
    of_isDiscreteValuationRing → sharedProof in
  sharedProof 𝓞

end IsCohenMacaulayOfDim

end IsLocalRing

open Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.Ws14Port.IsLocalRing

namespace PowerSeries
open PowerSeries

variable (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem isCohenMacaulayOfDim_succ {d : ℕ}
    (h : IsLocalRing.IsCohenMacaulayOfDim R d) :
    IsLocalRing.IsCohenMacaulayOfDim R⟦X⟧ (d + 1) := by
  have hdim : ringKrullDim R⟦X⟧ = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_powerSeries, h.ringKrullDim_eq]
    push_cast
    rfl
  refine ⟨hdim, le_antisymm ?_ ?_⟩
  · have hle := Module.depth_le_dim R⟦X⟧ R⟦X⟧
    rw [hdim] at hle
    exact_mod_cast hle
  · exact natCast_succ_le_depth R (le_of_eq h.depth_eq.symm)

end PowerSeries

end

end

section

section DepthCharacterization

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (M : Type*) [AddCommGroup M] [Module R M]

lemma Module.exists_isSMulRegular_of_depth_pos (h : 0 < Module.depth R M) :
    ∃ x ∈ maximalIdeal R, IsSMulRegular M x := by
  obtain ⟨b, hb, hpos⟩ := lt_sSup_iff.mp h
  obtain ⟨s, hreg, hmem, rfl⟩ := hb
  cases s with
  | nil => exact (lt_irrefl (0 : ℕ∞) hpos).elim
  | cons x rest =>
      rw [Sequence.isWeaklyRegular_cons_iff] at hreg
      exact ⟨x, hmem x List.mem_cons_self, hreg.1⟩

lemma Module.depth_pos_of_isSMulRegular {x : R} (hx : x ∈ maximalIdeal R)
    (hreg : IsSMulRegular M x) : 0 < Module.depth R M := by
  have h1 : (1 : ℕ∞) ≤ Module.depth R M := by
    simpa using Module.length_le_depth R M [x]
      ((Sequence.isWeaklyRegular_singleton_iff M x).mpr hreg) (by simpa using hx)
  exact zero_lt_one.trans_le h1

lemma Module.depth_pos_iff_exists_isSMulRegular :
    0 < Module.depth R M ↔ ∃ x ∈ maximalIdeal R, IsSMulRegular M x :=
  ⟨Module.exists_isSMulRegular_of_depth_pos R M, fun ⟨_, hx, hreg⟩ =>
    Module.depth_pos_of_isSMulRegular R M hx hreg⟩

lemma Module.maximalIdeal_ne_bot_of_depth_pos [Nontrivial M] (h : 0 < Module.depth R M) :
    maximalIdeal R ≠ ⊥ := by
  obtain ⟨x, hxm, hreg⟩ := Module.exists_isSMulRegular_of_depth_pos R M h
  intro hbot
  rw [hbot, Submodule.mem_bot] at hxm
  subst hxm
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  exact hab (hreg ((zero_smul R a).trans (zero_smul R b).symm))

lemma IsLocalRing.maximalIdeal_ne_bot_of_ringKrullDim_pos (hdim : 0 < ringKrullDim R) :
    maximalIdeal R ≠ ⊥ := by
  intro hbot
  rw [ringKrullDim_eq_zero_of_isField
    (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)] at hdim
  exact hdim.false

lemma Module.maximalIdeal_notMem_associatedPrimes_of_depth_pos [IsNoetherianRing R]
    (h : 0 < Module.depth R M) : maximalIdeal R ∉ associatedPrimes R M := by
  intro hmem
  obtain ⟨x, hxm, hreg⟩ := Module.exists_isSMulRegular_of_depth_pos R M h
  have hx_in : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := Set.mem_biUnion hmem hxm
  rw [biUnion_associatedPrimes_eq_compl_regular R M] at hx_in
  exact hx_in hreg

end DepthCharacterization

section PrimeAvoidance

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem IsLocalRing.exists_isSMulRegular_and_isSMulRegular_of_notMem_associatedPrimes
    (hR : maximalIdeal R ∉ associatedPrimes R R)
    (hM : maximalIdeal R ∉ associatedPrimes R M)
    (hbot : maximalIdeal R ≠ ⊥) :
    ∃ x ∈ maximalIdeal R,
      x ∉ (maximalIdeal R) ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.IsLocalRing renaming
    exists_isSMulRegular_and_isSMulRegular_of_notMem_associatedPrimes → sharedProof in
  sharedProof R M hR hM hbot

end PrimeAvoidance

theorem Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hR : 0 < Module.depth R R) (hM : 0 < Module.depth R M) :
    ∃ x ∈ maximalIdeal R,
      x ∉ (maximalIdeal R) ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x :=
  IsLocalRing.exists_isSMulRegular_and_isSMulRegular_of_notMem_associatedPrimes R M
    (Module.maximalIdeal_notMem_associatedPrimes_of_depth_pos R R hR)
    (Module.maximalIdeal_notMem_associatedPrimes_of_depth_pos R M hM)
    (Module.maximalIdeal_ne_bot_of_depth_pos R R hR)

theorem Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos'
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hR : 0 < Module.depth R R) (hM : 0 < Module.depth R M)
    (_hdim : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R,
      x ∉ (maximalIdeal R) ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x :=
  Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos R M hR hM

theorem IsLocalRing.IsCohenMacaulayOfDim.exists_isSMulRegular_and_isSMulRegular
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hd : 0 < d) (hM : 0 < Module.depth R M) :
    ∃ x ∈ maximalIdeal R,
      x ∉ (maximalIdeal R) ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x := by
  refine Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos R M ?_ hM
  rw [hCM.depth_eq]
  exact_mod_cast hd

theorem Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos_of_isDomain
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : 0 < Module.depth R M) (hdim : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R,
      x ∉ (maximalIdeal R) ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x := by
  refine Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos R M ?_ hM
  obtain ⟨y, hym, hy0⟩ := (Submodule.ne_bot_iff _).mp
    (IsLocalRing.maximalIdeal_ne_bot_of_ringKrullDim_pos R hdim)
  refine Module.depth_pos_of_isSMulRegular R R hym ?_
  intro a b hab
  exact mul_left_cancel₀ hy0 (by simpa only [smul_eq_mul] using hab)

theorem IsLocalRing.exists_isSMulRegular_and_isSMulRegular_of_isDiscreteValuationRing
    (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞]
    (M : Type*) [AddCommGroup M] [Module 𝓞 M] [Module.Finite 𝓞 M]
    (hM : 0 < Module.depth 𝓞 M) :
    ∃ x ∈ maximalIdeal 𝓞,
      x ∉ (maximalIdeal 𝓞) ^ 2 ∧ IsSMulRegular 𝓞 x ∧ IsSMulRegular M x :=
  IsLocalRing.IsCohenMacaulayOfDim.exists_isSMulRegular_and_isSMulRegular
    (IsCohenMacaulayOfDim.of_isDiscreteValuationRing 𝓞) M Nat.one_pos hM

end

section

open Submodule
open Pointwise

noncomputable section

namespace Module
open Module

variable {R : Type*} [CommRing R] [IsLocalRing R]

section Transport

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma depth_eq_of_linearEquiv (e : M ≃ₗ[R] N) : Module.depth R M = Module.depth R N := by
  rw [Module.depth, Module.depth]
  congr 1
  ext k
  constructor
  · rintro ⟨s, hs, hs', rfl⟩
    exact ⟨s, (e.isWeaklyRegular_congr s).mp hs, hs', rfl⟩
  · rintro ⟨s, hs, hs', rfl⟩
    exact ⟨s, (e.isWeaklyRegular_congr s).mpr hs, hs', rfl⟩

lemma exists_isWeaklyRegular_of_le_depth (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) (hn : (n : ℕ∞) ≤ Module.depth R M) :
    ∃ s : List R, Sequence.IsWeaklyRegular M s ∧ (∀ r ∈ s, r ∈ maximalIdeal R) ∧
      s.length = n :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    exists_isWeaklyRegular_of_le_depth → sharedProof in
  sharedProof M n hn

variable (M) in
lemma depth_lt_top [IsNoetherianRing R] [Module.Finite R M] [Nontrivial M] :
    Module.depth R M < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  have hle := Module.depth_le_dim R M
  rw [h, WithBot.coe_top, top_le_iff] at hle
  exact (ringKrullDim_lt_top (R := R)).ne hle

def quotSMulTopQuotSMulTopEquivSup (M : Type*) [AddCommGroup M] [Module R M] (z x : R) :
    QuotSMulTop x (QuotSMulTop z M) ≃ₗ[R]
      M ⧸ (z • (⊤ : Submodule R M) ⊔ x • (⊤ : Submodule R M)) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ])).trans
    (Submodule.quotientQuotientEquivQuotientSup (z • ⊤) (x • ⊤))

def quotSMulTopQuotSMulTopComm (M : Type*) [AddCommGroup M] [Module R M] (x z : R) :
    QuotSMulTop x (QuotSMulTop z M) ≃ₗ[R] QuotSMulTop z (QuotSMulTop x M) :=
  (quotSMulTopQuotSMulTopEquivSup M z x).trans <|
    (Submodule.quotEquivOfEq _ _ (sup_comm _ _)).trans
      (quotSMulTopQuotSMulTopEquivSup M x z).symm

end Transport

section Elementary

variable {M : Type*} [AddCommGroup M] [Module R M]

lemma eq_zero_of_maximalIdeal_smul_eq_zero {x y₁ y₂ : R} (hxreg : IsSMulRegular M x)
    (hy : Sequence.IsWeaklyRegular M [y₁, y₂])
    (hy₁ : y₁ ∈ maximalIdeal R) (hy₂ : y₂ ∈ maximalIdeal R)
    (m₀ : QuotSMulTop x M) (hm₀ : ∀ a ∈ maximalIdeal R, a • m₀ = 0) : m₀ = 0 :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    eq_zero_of_maximalIdeal_smul_eq_zero → sharedProof in
  sharedProof hxreg hy hy₁ hy₂ m₀ hm₀

end Elementary

section AssociatedPrimes

variable [IsNoetherianRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

lemma not_isAssociatedPrime_maximalIdeal_of_isSMulRegular {x : R}
    (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    ¬ IsAssociatedPrime (maximalIdeal R) M := by
  intro h
  obtain ⟨hp, y, hyy⟩ := isAssociatedPrime_iff.mp h
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hp.ne_top
    rw [hyy, eq_top_iff]
    intro r _
    rw [Submodule.mem_colon_singleton, smul_zero]
    exact Submodule.zero_mem ⊥
  apply hy0
  apply hxreg
  change x • y = x • (0 : M)
  rw [smul_zero]
  have hxy : x ∈ (⊥ : Submodule R M).colon {y} := hyy ▸ hx
  rwa [Submodule.mem_colon_singleton, Submodule.mem_bot] at hxy

variable (M) in
lemma not_isAssociatedPrime_maximalIdeal_quotSMulTop {x : R} (hxreg : IsSMulRegular M x)
    (hdepth : (2 : ℕ∞) ≤ Module.depth R M) :
    ¬ IsAssociatedPrime (maximalIdeal R) (QuotSMulTop x M) :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    not_isAssociatedPrime_maximalIdeal_quotSMulTop → sharedProof in
  sharedProof M hxreg hdepth

lemma exists_mem_maximalIdeal_isSMulRegular_isSMulRegular
    (N₁ N₂ : Type*) [AddCommGroup N₁] [Module R N₁] [Module.Finite R N₁]
    [AddCommGroup N₂] [Module R N₂] [Module.Finite R N₂]
    (h₁ : ¬ IsAssociatedPrime (maximalIdeal R) N₁)
    (h₂ : ¬ IsAssociatedPrime (maximalIdeal R) N₂) :
    ∃ z ∈ maximalIdeal R, IsSMulRegular N₁ z ∧ IsSMulRegular N₂ z :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    exists_mem_maximalIdeal_isSMulRegular_isSMulRegular → sharedProof in
  sharedProof N₁ N₂ h₁ h₂

end AssociatedPrimes

section DepthDrop

variable [IsNoetherianRing R]

lemma depth_quotSMulTop_succ_le (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    Module.depth R (QuotSMulTop x M) + 1 ≤ Module.depth R M :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    depth_quotSMulTop_succ_le → sharedProof in
  sharedProof M hx hxreg

lemma le_depth_quotSMulTop_of_succ_le_depth
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (n : ℕ) (hxreg : IsSMulRegular M x)
    (hd : ((n + 1 : ℕ) : ℕ∞) ≤ Module.depth R M) :
    (n : ℕ∞) ≤ Module.depth R (QuotSMulTop x M) := by
  rw [← Module.depth_quotSMulTop_succ_eq M hx hxreg,
    Nat.cast_add, Nat.cast_one] at hd
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hd

variable (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem depth_quotSMulTop_succ_eq {x : R} (hx : x ∈ maximalIdeal R)
    (hxreg : IsSMulRegular M x) :
    Module.depth R (QuotSMulTop x M) + 1 = Module.depth R M :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    depth_quotSMulTop_succ_eq → sharedProof in
  sharedProof M hx hxreg

theorem depth_quotSMulTop_eq_sub_one {x : R} (hx : x ∈ maximalIdeal R)
    (hxreg : IsSMulRegular M x) :
    Module.depth R (QuotSMulTop x M) = Module.depth R M - 1 := by
  rw [← depth_quotSMulTop_succ_eq M hx hxreg]
  exact ((ENat.addLECancellable_of_ne_top ENat.one_ne_top).add_tsub_cancel_right).symm

end DepthDrop

section QuotientCurrency

lemma exists_mem_maximalIdeal_mk_eq {I : Ideal R} [IsLocalRing (R ⧸ I)]
    (a : R ⧸ I) (ha : a ∈ maximalIdeal (R ⧸ I)) :
    ∃ y ∈ maximalIdeal R, Ideal.Quotient.mk I y = a := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨y, ?_, rfl⟩
  intro hy
  exact ha (hy.map (Ideal.Quotient.mk I))

theorem depth_quotient_eq_depth (I : Ideal R) [IsLocalRing (R ⧸ I)]
    (N : Type*) [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N] :
    Module.depth (R ⧸ I) N = Module.depth R N :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    depth_quotient_eq_depth → sharedProof in
  sharedProof I N

lemma isLocalRing_quotient_span_singleton {x : R} (hx : x ∈ maximalIdeal R) :
    IsLocalRing (R ⧸ Ideal.span {x}) :=
  RegularQuotientEngine.isLocalRing_quotient_span_singleton R hx

variable [IsNoetherianRing R]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem depth_quotient_quotSMulTop_succ_eq {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x M) + 1 = Module.depth R M := by
  rw [depth_quotient_eq_depth (Ideal.span {x}) (QuotSMulTop x M)]
  exact depth_quotSMulTop_succ_eq M hx hxreg

theorem depth_quotient_quotSMulTop_eq_sub_one {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x M) = Module.depth R M - 1 := by
  rw [← depth_quotient_quotSMulTop_succ_eq M hx hxreg]
  exact ((ENat.addLECancellable_of_ne_top ENat.one_ne_top).add_tsub_cancel_right).symm

theorem depth_quotient_self_succ_eq {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular R x) :
    Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x R) + 1 = Module.depth R R :=
  depth_quotient_quotSMulTop_succ_eq R hx hxreg

end QuotientCurrency

section KrullDim

variable (R) [IsNoetherianRing R]

theorem ringKrullDim_quotient_span_singleton_succ {x : R}
    (hxreg : IsSMulRegular R x) (hx : x ∈ maximalIdeal R) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hx

theorem ringKrullDim_quotient_span_singleton_succ_of_ne_zero [IsDomain R] {x : R}
    (hx0 : x ≠ 0) (hx : x ∈ maximalIdeal R) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hx0) hx

theorem ringKrullDim_quotient_span_singleton_succ_of_regular_parameter [IsDomain R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ (maximalIdeal R) ^ 2) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  ringKrullDim_quotient_span_singleton_succ_of_ne_zero R
    (fun h => hx2 (h ▸ zero_mem ((maximalIdeal R) ^ 2))) hx

theorem ringKrullDim_eq_succ_of_quotient_span_singleton_eq {x : R}
    (hxreg : IsSMulRegular R x) (hx : x ∈ maximalIdeal R) {d : ℕ}
    (hd : ringKrullDim (R ⧸ Ideal.span {x}) = ((d : ℕ) : WithBot ℕ∞)) :
    ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  rw [← ringKrullDim_quotient_span_singleton_succ R hxreg hx, hd]
  exact (Nat.cast_add_one (R := WithBot ℕ∞) d).symm

theorem ringKrullDim_quotient_span_singleton_of_ringKrullDim_eq {x : R}
    (hxreg : IsSMulRegular R x) (hx : x ∈ maximalIdeal R) {d : ℕ}
    (hd : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (R ⧸ Ideal.span {x}) = ((d : ℕ) : WithBot ℕ∞) :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    ringKrullDim_quotient_span_singleton_of_ringKrullDim_eq → sharedProof in
  sharedProof R hxreg hx hd

end KrullDim

end Module

end

end

section

section Characterization

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

lemma Module.exists_isSMulRegular_of_notMem_associatedPrimes
    (h : maximalIdeal R ∉ associatedPrimes R M) :
    ∃ x ∈ maximalIdeal R, IsSMulRegular M x := by
  have h' : ¬ IsAssociatedPrime (maximalIdeal R) M := fun hip =>
    h (AssociatedPrimes.mem_iff.mpr hip)
  obtain ⟨z, hz, hreg, -⟩ :=
    Module.exists_mem_maximalIdeal_isSMulRegular_isSMulRegular M M h' h'
  exact ⟨z, hz, hreg⟩

lemma Module.depth_pos_of_maximalIdeal_notMem_associatedPrimes
    (h : maximalIdeal R ∉ associatedPrimes R M) : 0 < Module.depth R M := by
  obtain ⟨x, hx, hreg⟩ := Module.exists_isSMulRegular_of_notMem_associatedPrimes R M h
  exact Module.depth_pos_of_isSMulRegular R M hx hreg

theorem Module.depth_pos_iff_maximalIdeal_notMem_associatedPrimes :
    0 < Module.depth R M ↔ maximalIdeal R ∉ associatedPrimes R M :=
  ⟨Module.maximalIdeal_notMem_associatedPrimes_of_depth_pos R M,
   Module.depth_pos_of_maximalIdeal_notMem_associatedPrimes R M⟩

theorem Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes :
    Module.depth R M = 0 ↔ maximalIdeal R ∈ associatedPrimes R M := by
  constructor
  · intro h0
    by_contra hnot
    exact absurd h0
      (Module.depth_pos_of_maximalIdeal_notMem_associatedPrimes R M hnot).ne'
  · intro hmem
    by_contra hne
    have hpos : 0 < Module.depth R M :=
      zero_lt_one.trans_le (Order.one_le_iff_ne_zero.mpr hne)
    exact Module.maximalIdeal_notMem_associatedPrimes_of_depth_pos R M hpos hmem

theorem Module.depth_pos_iff_not_isAssociatedPrime_maximalIdeal :
    0 < Module.depth R M ↔ ¬ IsAssociatedPrime (maximalIdeal R) M := by
  constructor
  · intro h hip
    exact (Module.depth_pos_iff_maximalIdeal_notMem_associatedPrimes R M).mp h
      (AssociatedPrimes.mem_iff.mpr hip)
  · intro h
    exact (Module.depth_pos_iff_maximalIdeal_notMem_associatedPrimes R M).mpr
      fun hmem => h (AssociatedPrimes.mem_iff.mp hmem)

theorem Module.depth_eq_zero_iff_isAssociatedPrime_maximalIdeal :
    Module.depth R M = 0 ↔ IsAssociatedPrime (maximalIdeal R) M := by
  constructor
  · intro h0
    exact AssociatedPrimes.mem_iff.mp
      ((Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes R M).mp h0)
  · intro hip
    exact (Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes R M).mpr
      (AssociatedPrimes.mem_iff.mpr hip)

end Characterization

section Degeneration

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (M : Type*) [AddCommGroup M] [Module R M]

theorem Module.depth_eq_top_and_associatedPrimes_eq_empty_of_subsingleton [Subsingleton M] :
    Module.depth R M = ⊤ ∧ associatedPrimes R M = ∅ :=
  ⟨Module.depth_of_subsingleton R M, associatedPrimes.eq_empty_of_subsingleton⟩

theorem Module.depth_pos_and_maximalIdeal_notMem_associatedPrimes_of_subsingleton
    [Subsingleton M] :
    0 < Module.depth R M ∧ maximalIdeal R ∉ associatedPrimes R M := by
  constructor
  · rw [Module.depth_of_subsingleton R M]
    exact zero_lt_one.trans_le le_top
  · rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.notMem_empty _

end Degeneration

namespace DepthZeroAssociatedPrime
open DepthZeroAssociatedPrime

theorem gate_dvr_maximalIdeal_notMem_associatedPrimes
    (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞] :
    maximalIdeal 𝓞 ∉ associatedPrimes 𝓞 𝓞 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝓞
  have hπm : π ∈ maximalIdeal 𝓞 := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.subset_span rfl
  have hπreg : IsSMulRegular 𝓞 π := by
    intro a b hab
    exact mul_left_cancel₀ hπ.ne_zero (by simpa only [smul_eq_mul] using hab)
  intro hmem
  exact Module.not_isAssociatedPrime_maximalIdeal_of_isSMulRegular hπm hπreg
    (AssociatedPrimes.mem_iff.mp hmem)

theorem gate_dvr_depth_pos
    (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞] :
    0 < Module.depth 𝓞 𝓞 :=
  (Module.depth_pos_iff_maximalIdeal_notMem_associatedPrimes 𝓞 𝓞).mpr
    (gate_dvr_maximalIdeal_notMem_associatedPrimes 𝓞)

theorem gate_field_maximalIdeal_mem_associatedPrimes (K : Type*) [Field K] :
    maximalIdeal K ∈ associatedPrimes K K := by
  rw [IsLocalRing.maximalIdeal_eq_bot, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine ⟨Ideal.isPrime_bot, 1, ?_⟩
  ext r
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_one]

theorem gate_field_depth_eq_zero (K : Type*) [Field K] : Module.depth K K = 0 :=
  (Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes K K).mpr
    (gate_field_maximalIdeal_mem_associatedPrimes K)

theorem gate_field_maximalIdeal_mem_associatedPrimes_via_depth (K : Type*) [Field K] :
    maximalIdeal K ∈ associatedPrimes K K :=
  (Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes K K).mp
    (by exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_field K).depth_eq)

theorem gate_rat_depth_eq_zero_and_mem :
    Module.depth ℚ ℚ = 0 ∧ maximalIdeal ℚ ∈ associatedPrimes ℚ ℚ :=
  ⟨gate_field_depth_eq_zero ℚ, gate_field_maximalIdeal_mem_associatedPrimes ℚ⟩

end DepthZeroAssociatedPrime

end

section

open Pointwise

noncomputable section

section DimensionDrop

variable {R : Type*} [CommRing R]

lemma ringKrullDim_quotient_succ_le_of_lt {p q : Ideal R} [p.IsPrime] (hpq : p < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  obtain ⟨x, hxq, hxp⟩ := IsConcreteLE.exists_of_lt hpq
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hpq.le)
    (Ideal.Quotient.factor_surjective hpq.le) (r := Ideal.Quotient.mk p x) ?_ ?_
  · exact mem_nonZeroDivisors_of_ne_zero
      fun h => hxp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hxq

end DimensionDrop

section PTorsionScaffolding

variable {R : Type*} [CommRing R]

private def pTorsion (p : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {m : M | ∀ a ∈ p, a • m = 0}
  zero_mem' := fun a _ => smul_zero a; add_mem' := by
    intro m₁ m₂ h₁ h₂
    change ∀ a ∈ p, a • (m₁ + m₂) = 0
    intro a ha
    rw [smul_add, h₁ a ha, h₂ a ha, add_zero]
  smul_mem' := by
    intro c m hm
    change ∀ a ∈ p, a • (c • m) = 0
    intro a ha
    rw [smul_comm, hm a ha, smul_zero]

end PTorsionScaffolding

section NakayamaStep

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

lemma IsAssociatedPrime.exists_forall_smul_eq_zero_notMem_smul_top
    [Module.Finite R M] {p : Ideal R} (hp : IsAssociatedPrime p M)
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    ∃ k : M, (∀ a ∈ p, a • k = 0) ∧ k ∉ x • (⊤ : Submodule R M) :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.IsAssociatedPrime renaming
    exists_forall_smul_eq_zero_notMem_smul_top → sharedProof in
  sharedProof hp hx hxreg

lemma IsAssociatedPrime.exists_isAssociatedPrime_quotSMulTop_le
    [Module.Finite R M] {p : Ideal R} (hp : IsAssociatedPrime p M)
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    ∃ q : Ideal R, IsAssociatedPrime q (QuotSMulTop x M) ∧ p ≤ q ∧ x ∈ q := by
  obtain ⟨k, hkp, hkx⟩ :=
    (Ws14Port.IsAssociatedPrime.exists_forall_smul_eq_zero_notMem_smul_top hp) hx hxreg
  have hk0 : (Submodule.Quotient.mk k : QuotSMulTop x M) ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    exact hkx
  obtain ⟨q, hq, hle⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing R (Submodule.Quotient.mk k) hk0
  refine ⟨q, hq, ?_, ?_⟩
  · intro a ha
    refine hle ?_
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      hkp a ha, Submodule.Quotient.mk_eq_zero]
    exact Submodule.zero_mem _
  · refine hle ?_
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul k x ⊤ Submodule.mem_top

end NakayamaStep

section MainTheorem

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private lemma depth_le_ringKrullDim_quotient_aux (n : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] (p : Ideal R),
      IsAssociatedPrime p M → (n : ℕ∞) ≤ Module.depth R M →
      ((n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.Module renaming
    natCast_le_ringKrullDim_quotient_of_le_depth → sharedProof in
  fun M _ _ _ p hp hn => sharedProof n M (p := p) hp hn

lemma Module.natCast_le_ringKrullDim_quotient_of_le_depth (n : ℕ)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {p : Ideal R} (hp : p ∈ associatedPrimes R M)
    (hn : (n : ℕ∞) ≤ Module.depth R M) :
    ((n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) :=
  depth_le_ringKrullDim_quotient_aux n M p hp hn

theorem Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    .some (Module.depth R M) ≤ ringKrullDim (R ⧸ p) := by
  have hp' : IsAssociatedPrime p M := hp
  have hM : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with hsub | hnt
    · exact absurd hp' not_isAssociatedPrime_of_subsingleton
    · exact hnt
  have hlt : Module.depth R M < ⊤ := Module.depth_lt_top M
  cases hd : Module.depth R M with
  | top => exact absurd hd hlt.ne
  | coe d =>
    exact Module.natCast_le_ringKrullDim_quotient_of_le_depth d M hp (le_of_eq hd.symm)

theorem Module.depth_le_ringKrullDim_quotient_of_isAssociatedPrime
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {p : Ideal R} (hp : IsAssociatedPrime p M) :
    .some (Module.depth R M) ≤ ringKrullDim (R ⧸ p) :=
  Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes M hp

end MainTheorem

section Unmixedness

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace IsLocalRing

namespace IsCohenMacaulayOfDim
open IsCohenMacaulayOfDim

theorem ringKrullDim_quotient_eq_of_mem_associatedPrimes {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d) {p : Ideal R}
    (hp : p ∈ associatedPrimes R R) :
    ringKrullDim (R ⧸ p) = ringKrullDim R := by
  refine le_antisymm (ringKrullDim_quotient_le p) ?_
  have h1 := Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes R hp
  rw [hCM.depth_eq] at h1
  rw [hCM.ringKrullDim_eq]
  exact h1

theorem mem_minimalPrimes_of_mem_associatedPrimes {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d) {p : Ideal R}
    (hp : p ∈ associatedPrimes R R) :
    p ∈ minimalPrimes R :=
  open AlgebraicCurves.Foundations.Algebra.Proofs in
  open Module_depth_quotSMulTop_succ_eq.Ws14Port.IsLocalRing.IsCohenMacaulayOfDim renaming
    mem_minimalPrimes_of_mem_associatedPrimes → sharedProof in
  sharedProof hCM hp

end IsCohenMacaulayOfDim

lemma isCohenMacaulayOfDim_of_depth_eq_ringKrullDim
    (h : .some (Module.depth R R) = ringKrullDim R) :
    ∃ d : ℕ, IsCohenMacaulayOfDim R d := by
  have hlt : Module.depth R R < ⊤ := Module.depth_lt_top R
  cases hd : Module.depth R R with
  | top => exact absurd hd hlt.ne
  | coe d =>
    refine ⟨d, ?_, ?_⟩
    · rw [← h, hd]
      rfl
    · exact_mod_cast hd

theorem mem_minimalPrimes_of_mem_associatedPrimes_of_depth_eq_ringKrullDim
    (h : .some (Module.depth R R) = ringKrullDim R)
    {p : Ideal R} (hp : p ∈ associatedPrimes R R) :
    p ∈ minimalPrimes R := by
  obtain ⟨d, hCM⟩ := isCohenMacaulayOfDim_of_depth_eq_ringKrullDim h
  exact IsCohenMacaulayOfDim.mem_minimalPrimes_of_mem_associatedPrimes hCM hp

end IsLocalRing

end Unmixedness

end

end

section
open Submodule
open Function
open scoped Pointwise
noncomputable section
variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

namespace QuotSMulTop
open Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.Ws14Port.QuotSMulTop

section Bookkeeping

variable (x : R)

@[local simp]
theorem mk_smul_mk (r : R) (m : M) :
    (Ideal.Quotient.mk (Ideal.span {x}) r) •
        (Submodule.Quotient.mk m : QuotSMulTop x M) =
      (Submodule.Quotient.mk (r • m) : QuotSMulTop x M) :=
  rfl

theorem quotientMk_smul (r : R) (q : QuotSMulTop x M) :
    (Ideal.Quotient.mk (Ideal.span {x}) r) • q = r • q := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rfl

scoped instance instModuleFiniteQuotient [Module.Finite R M] :
    Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  Module.Finite.of_restrictScalars_finite R _ _

theorem nontrivial_quotientRing [IsLocalRing R] (hx : x ∈ maximalIdeal R) :
    Nontrivial (R ⧸ Ideal.span {x}) :=
  Ideal.Quotient.nontrivial_iff.mpr fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_le_iff.mp
        (h ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx) :
          Ideal.span {x} ≤ maximalIdeal R)))

theorem span_le_jacobson_bot [IsLocalRing R] (hx : x ∈ maximalIdeal R) :
    Ideal.span {x} ≤ Ideal.jacobson ⊥ :=
  le_trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    (IsLocalRing.maximalIdeal_le_jacobson ⊥)

end Bookkeeping

section RankOne

variable (x : R)

theorem free_self : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x R) :=
  open IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.QuotSMulTop renaming
    free_self → sharedProof in
  sharedProof x

end RankOne

section Engines

variable [IsLocalRing R] (x : R)

theorem span_eq_top_of_span_quotientMk_eq_top [Module.Finite R M]
    (hx : x ∈ maximalIdeal R) {ι : Type*} (m : ι → M)
    (hspan : Submodule.span (R ⧸ Ideal.span {x})
      (Set.range fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M)) = ⊤) :
    Submodule.span R (Set.range m) = ⊤ := by
  have h1 : Submodule.span R
      (Set.range fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M)) = ⊤ := by
    rw [← Submodule.restrictScalars_span R (R ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective,
      hspan, Submodule.restrictScalars_top]
  have h2 : (Submodule.span R (Set.range m)).map
      (Submodule.mkQ (x • ⊤ : Submodule R M)) = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact h1
  rw [Submodule.map_mkQ_eq_top] at h2
  refine top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (by simpa only [Ideal.jacobson_bot] using span_le_jacobson_bot x hx) ?_)
  rw [Submodule.ideal_span_singleton_smul, sup_comm, h2]

theorem linearIndependent_of_quotientMk_linearIndependent [IsNoetherianRing R]
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x) {ι : Type*} [Finite ι] (m : ι → M)
    (hli : LinearIndependent (R ⧸ Ideal.span {x})
      (fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M))) :
    LinearIndependent R m :=
  open IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.QuotSMulTop renaming
    linearIndependent_of_quotientMk_linearIndependent → sharedProof in
  sharedProof x hx hreg m hli

end Engines

section Main

variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] (x : R)

theorem exists_basis_lift (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x)
    {ι : Type*} [Finite ι]
    (b : Module.Basis ι (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    ∃ b' : Module.Basis ι R M,
      ∀ i, (Submodule.Quotient.mk (b' i) : QuotSMulTop x M) = b i :=
  open IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.QuotSMulTop renaming
    exists_basis_lift → sharedProof in
  sharedProof x hx hreg b

end Main

end QuotSMulTop

section MainTheorems

variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]

theorem Module.free_of_quotSMulTop_free (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsSMulRegular M x)
    (hfree : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    Module.Free R M := by
  let _ := hfree
  let _ := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
  let _ : Fintype (Module.Free.ChooseBasisIndex (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :=
    Module.Free.ChooseBasisIndex.fintype _ _
  obtain ⟨b', -⟩ := QuotSMulTop.exists_basis_lift x hx hreg
    (Module.Free.chooseBasis (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
  exact Module.Free.of_basis b'

theorem Module.free_of_quotSMulTop_free_of_regular_param (x : R)
    (hx : x ∈ IsLocalRing.maximalIdeal R) (_hx2 : x ∉ (IsLocalRing.maximalIdeal R) ^ 2)
    (_hregR : IsSMulRegular R x) (hregM : IsSMulRegular M x)
    (hfree : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    Module.Free R M :=
  Module.free_of_quotSMulTop_free x hx hregM hfree

theorem Module.finrank_quotSMulTop_eq (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsSMulRegular M x)
    (hfree : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    Module.finrank (R ⧸ Ideal.span {x}) (QuotSMulTop x M) = Module.finrank R M := by
  let _ := hfree
  let _ : Nontrivial (R ⧸ Ideal.span {x}) := QuotSMulTop.nontrivial_quotientRing x hx
  let _ := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
  let _ : Fintype (Module.Free.ChooseBasisIndex (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :=
    Module.Free.ChooseBasisIndex.fintype _ _
  obtain ⟨b', -⟩ := QuotSMulTop.exists_basis_lift x hx hreg
    (Module.Free.chooseBasis (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
  rw [Module.finrank_eq_card_basis b',
    Module.finrank_eq_card_basis
      (Module.Free.chooseBasis (R ⧸ Ideal.span {x}) (QuotSMulTop x M))]

end MainTheorems

end

end

section
open scoped Pointwise

namespace No4PatchingCore
open No4PatchingCore

section QuotientInfrastructure

variable {R : Type u} [CommRing R]

private theorem isLocalRing_quotient_span_singleton [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span {x}) :=
  RegularQuotientEngine.isLocalRing_quotient_span_singleton R hx

theorem isScalarTower_quotient_span_singleton {M : Type v} [AddCommGroup M] [Module R M]
    (x : R) : IsScalarTower R (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  IsScalarTower.of_algebraMap_smul fun r m => by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rfl

theorem moduleFinite_quotient_span_singleton {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (x : R) :
    Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) := by
  have := isScalarTower_quotient_span_singleton (R := R) (M := M) x
  exact Module.Finite.of_restrictScalars_finite R _ _

theorem nontrivial_quotSMulTop_of_mem_maximalIdeal [IsLocalRing R] {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] {x : R}
    (hx : x ∈ maximalIdeal R) : Nontrivial (QuotSMulTop x M) := by
  apply Submodule.Quotient.nontrivial_iff.2
  rw [← Submodule.ideal_span_singleton_smul, ne_comm]
  apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
  refine le_trans ?_ (maximalIdeal_le_jacobson _)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hx

theorem exists_ringKrullDim_eq_natCast (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) :=
  RegularQuotientEngine.exists_ringKrullDim_eq_natCast R

end QuotientInfrastructure

section BaseCase

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

theorem isField_of_spanFinrank_maximalIdeal_eq_zero
    (hn : (maximalIdeal R).spanFinrank = 0) : IsField R :=
  IsLocalRing.isField_iff_maximalIdeal_eq.mpr
    ((Submodule.spanFinrank_eq_zero_iff_eq_bot
      ((maximalIdeal R).fg_of_isNoetherianRing)).mp hn)

variable (M : Type v) [AddCommGroup M] [Module R M]

theorem free_of_spanFinrank_maximalIdeal_eq_zero
    (hn : (maximalIdeal R).spanFinrank = 0) : Module.Free R M := by
  let : Field R := (isField_of_spanFinrank_maximalIdeal_eq_zero R hn).toField
  exact Module.Free.of_divisionRing R M

theorem free_of_ringKrullDim_eq_zero (hdim : ringKrullDim R = 0) : Module.Free R M := by
  apply free_of_spanFinrank_maximalIdeal_eq_zero R M
  have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hdim] at h
  exact_mod_cast h

end BaseCase

section Exchange

variable (R : Type u) [CommRing R]

theorem exists_finite_span_eq_maximalIdeal_mem [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ S : Set R, x ∈ S ∧ S.Finite ∧ S.ncard ≤ (maximalIdeal R).spanFinrank ∧
      Ideal.span S = maximalIdeal R :=
  RegularQuotientEngine.exists_span_eq_maximalIdeal_ncard_le R hx hx2

variable [IsRegularLocalRing R]

theorem isRegularLocalRing_quotient_span_singleton
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxreg : IsSMulRegular R x) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
        (maximalIdeal R).spanFinrank :=
  open IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.No4PatchingCore renaming
    isRegularLocalRing_quotient_span_singleton → sharedProof in
  sharedProof R hx hx2 hxreg

end Exchange

section Carriers

def JointRegularElementSelection : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
    0 < Module.depth R M → 0 < ringKrullDim R →
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x

def DepthDropQuotient : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (x : R), x ∈ maximalIdeal R → IsSMulRegular R x → IsSMulRegular M x →
    ∀ [IsLocalRing (R ⧸ Ideal.span {x})],
    Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x M) + 1 = Module.depth R M

def QuotientInductionStep : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (x : R), x ∈ maximalIdeal R → x ∉ maximalIdeal R ^ 2 →
    IsSMulRegular R x → IsSMulRegular M x →
    Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M) →
    Module.Free R M

end Carriers

section Assembly

theorem free_of_depth_eq_ringKrullDim_aux
    (hsel : JointRegularElementSelection.{u, v})
    (hdrop : DepthDropQuotient.{u, v})
    (hstep : QuotientInductionStep.{u, v}) :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
      (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M],
      (maximalIdeal R).spanFinrank = n →
      .some (Module.depth R M) = ringKrullDim R → Module.Free R M := by
  intro n
  induction n with
  | zero =>
    intro R _ _ M _ _ _ hn _
    exact free_of_spanFinrank_maximalIdeal_eq_zero R M hn
  | succ n IH =>
    intro R _ _ M _ _ _ hn H
    have hdim : ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn]
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact Module.Free.of_subsingleton R M
    have hdepth : Module.depth R M = ((n + 1 : ℕ) : ℕ∞) := by
      have h1 : (.some (Module.depth R M) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) :=
        H.trans hdim
      exact_mod_cast h1
    have hdepth_pos : 0 < Module.depth R M := by
      rw [hdepth]
      exact_mod_cast Nat.succ_pos n
    have hdim_pos : 0 < ringKrullDim R := by
      rw [hdim]
      exact_mod_cast Nat.succ_pos n
    obtain ⟨x, hx_mem, hx_sq, hxR, hxM⟩ := hsel R M hdepth_pos hdim_pos
    have hloc : IsLocalRing (R ⧸ Ideal.span {x}) :=
      isLocalRing_quotient_span_singleton hx_mem
    have : IsScalarTower R (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      isScalarTower_quotient_span_singleton x
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      moduleFinite_quotient_span_singleton x
    obtain ⟨hreg', hsf'⟩ := isRegularLocalRing_quotient_span_singleton R hx_mem hx_sq hxR
    have := hreg'
    have hsf'n : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = n := by
      rw [hn] at hsf'
      omega
    have hdd := hdrop R M x hx_mem hxR hxM
    have hdepth' : Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x M) = (n : ℕ∞) := by
      rw [hdepth] at hdd
      have hcast : ((n + 1 : ℕ) : ℕ∞) = ((n : ℕ) : ℕ∞) + 1 := by push_cast; ring
      rw [hcast] at hdd
      exact WithTop.add_right_cancel ENat.one_ne_top hdd
    have hH' : (.some (Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) : WithBot ℕ∞) =
        ringKrullDim (R ⧸ Ideal.span {x}) := by
      rw [hdepth', ← IsRegularLocalRing.spanFinrank_maximalIdeal
        (R := R ⧸ Ideal.span {x}), hsf'n]
      rfl
    have hfree' : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      IH (R ⧸ Ideal.span {x}) (QuotSMulTop x M) hsf'n hH'
    exact hstep R M x hx_mem hx_sq hxR hxM hfree'

theorem free_of_depth_eq_ringKrullDim
    (hsel : JointRegularElementSelection.{u, v})
    (hdrop : DepthDropQuotient.{u, v})
    (hstep : QuotientInductionStep.{u, v})
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : .some (Module.depth R M) = ringKrullDim R) : Module.Free R M :=
  free_of_depth_eq_ringKrullDim_aux hsel hdrop hstep
    ((maximalIdeal R).spanFinrank) R M rfl H

theorem free_of_depth_eq_ringKrullDim_of_dim_zero
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    (hdim : ringKrullDim R = 0) : Module.Free R M :=
  free_of_ringKrullDim_eq_zero R M hdim

end Assembly

section SiblingWiring

theorem quotientInductionStep_holds : QuotientInductionStep.{u, v} := by
  intro R _ _ _ M _ _ _ _ x hx hx2 hxR hxM hfree
  exact Module.free_of_quotSMulTop_free_of_regular_param x hx hx2 hxR hxM hfree

def RegularPositiveDepth : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    0 < ringKrullDim R → 0 < Module.depth R R

theorem jointRegularElementSelection_of_regularPositiveDepth
    (hbridge : RegularPositiveDepth.{u}) : JointRegularElementSelection.{u, v} := by
  intro R _ _ M _ _ _ _ hdepthM hdim
  exact Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos R M
    (hbridge R hdim) hdepthM

theorem free_of_depth_eq_ringKrullDim_of_landed_siblings
    (hbridge : RegularPositiveDepth.{u})
    (hdrop : DepthDropQuotient.{u, v})
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : .some (Module.depth R M) = ringKrullDim R) : Module.Free R M :=
  free_of_depth_eq_ringKrullDim
    (jointRegularElementSelection_of_regularPositiveDepth hbridge)
    hdrop quotientInductionStep_holds R M H

end SiblingWiring

end No4PatchingCore

end

section

namespace No4PatchingCore
open No4PatchingCore

theorem depthDropQuotient_holds : DepthDropQuotient.{u, v} := by
  intro R _ _ _ M _ _ _ _ x hx _hxR hxM _
  exact Module.depth_quotient_quotSMulTop_succ_eq M hx hxM

end No4PatchingCore

end

section
open scoped Pointwise

namespace No4PatchingCore
open No4PatchingCore

section PrimeAvoidance

theorem maximalIdeal_notMem_minimalPrimes_of_ringKrullDim_pos
    (R : Type u) [CommRing R] [IsLocalRing R] (hdim : 0 < ringKrullDim R) :
    maximalIdeal R ∉ minimalPrimes R := by
  intro hmem
  have hall : ∀ p : PrimeSpectrum R, p.asIdeal = maximalIdeal R := fun p =>
    le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
      (hmem.2 ⟨p.isPrime, bot_le⟩ (IsLocalRing.le_maximalIdeal p.isPrime.ne_top))
  have : Subsingleton (PrimeSpectrum R) :=
    ⟨fun p q => PrimeSpectrum.ext ((hall p).trans (hall q).symm)⟩
  have heq : ringKrullDim R = 0 := by
    rw [ringKrullDim]
    have : Nonempty (PrimeSpectrum R) := ⟨⟨maximalIdeal R, inferInstance⟩⟩
    let : Unique (PrimeSpectrum R) := uniqueOfSubsingleton (Classical.arbitrary _)
    exact Order.krullDim_eq_zero_of_unique
  rw [heq] at hdim
  exact hdim.false

theorem exists_parameter_notMem_minimalPrimes
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p :=
  open IsRegularLocalRing_isDomain.W2RLR.No4PatchingCore renaming
    exists_parameter_notMem_minimalPrimes → sharedProof in
  sharedProof R hdim

end PrimeAvoidance

section DimensionDrop

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem annihilator_self_eq_bot (R : Type u) [CommRing R] : Module.annihilator R R = ⊥ :=
  Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R R)

theorem ringKrullDim_quotSMulTop_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R :=
  IsLocalRing.ringKrullDim_quotSMulTop_add_one_of_forall_minimalPrimes_notMem hx hxmin

theorem ringKrullDim_quotient_span_singleton_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem
    hx hxmin

end DimensionDrop

section QuotientRegularity

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

theorem isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
        (maximalIdeal R).spanFinrank :=
  open IsRegularLocalRing_isDomain.W2RLR.No4PatchingCore renaming
    isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes →
      quotientRegularity in
  quotientRegularity R hx hx2 hxmin

end QuotientRegularity

section MatsumuraDomain

theorem isDomain_of_isRegularLocalRing_aux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = n → IsDomain R :=
  fun _ R _ _ _ => IsRegularLocalRing.isDomain R

theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux ((maximalIdeal R).spanFinrank) R rfl

end MatsumuraDomain

section PositiveDepth

theorem depth_self_pos_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hdim : 0 < ringKrullDim R) : 0 < Module.depth R R := by
  have : IsDomain R := isDomain_of_isRegularLocalRing R
  obtain ⟨y, hym, hy0⟩ := (Submodule.ne_bot_iff _).mp
    (IsLocalRing.maximalIdeal_ne_bot_of_ringKrullDim_pos R hdim)
  refine Module.depth_pos_of_isSMulRegular R R hym ?_
  intro a b hab
  exact mul_left_cancel₀ hy0 (by simpa only [smul_eq_mul] using hab)

theorem regularPositiveDepth_holds : RegularPositiveDepth.{u} := by
  intro R _ _ hdim
  exact depth_self_pos_of_isRegularLocalRing R hdim

end PositiveDepth

section Unconditional

theorem jointRegularElementSelection_holds : JointRegularElementSelection.{u, v} :=
  jointRegularElementSelection_of_regularPositiveDepth regularPositiveDepth_holds.{u}

theorem free_of_depth_eq_ringKrullDim_unconditional
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : .some (Module.depth R M) = ringKrullDim R) : Module.Free R M :=
  free_of_depth_eq_ringKrullDim_of_landed_siblings regularPositiveDepth_holds.{u}
    depthDropQuotient_holds.{u, v} R M H

end Unconditional

end No4PatchingCore

end

end Ws14Port

end Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing in
theorem Module.free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
    (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : (Module.depth R M : WithBot ℕ∞) = ringKrullDim R) : Module.Free R M :=
  Ws14Port.No4PatchingCore.free_of_depth_eq_ringKrullDim_unconditional R M H

end Src_DotTwoNYLLUFD01
