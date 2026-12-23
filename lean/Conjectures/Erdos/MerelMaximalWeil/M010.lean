import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.Regular.SMul
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Conv
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.TermCongr
import Mathlib.Topology.KrullDimension

section Src_DotTwoChevalleyPort043

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
open Ideal
namespace HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem

universe u v

open DirectSum
open SetLike
open DirectSum.SetLike

namespace Ideal
namespace IsHomogeneous
open IsHomogeneous

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]

end IsHomogeneous
end Ideal
end HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem.Ideal AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem.Ideal.IsHomogeneous
universe u v
open DirectSum
open SetLike
open DirectSum.SetLike
open Ideal
open Ideal.IsHomogeneous
open Ideal.IsHomogeneous
open Ideal
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
private theorem Ideal.IsHomogeneous.exists_homogeneous_mem_notMem {I : Ideal A} (hI :
  I.IsHomogeneous 𝒜) {p : Ideal A}
    (h : ¬ I ≤ p) : ∃ (n : ℕ) (x : A), x ∈ 𝒜 n ∧ x ∈ I ∧ x ∉ p := by
  classical
  obtain ⟨a, haI, hap⟩ := IsConcreteLE.not_le_iff_exists.mp h
  by_contra! H
  apply hap
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  exact Ideal.sum_mem _ fun i _ => H i _ (SetLike.coe_mem _) (hI i haI)
end
namespace AlgebraicCurves
open Ideal
namespace Foundations
namespace CommutativeAlgebra
namespace Proofs
namespace HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem
universe u v
open DirectSum
open SetLike
open DirectSum.SetLike
namespace Ideal
namespace IsHomogeneous
open IsHomogeneous
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]


end IsHomogeneous
end Ideal
end HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem.Ideal AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem.Ideal.IsHomogeneous
universe u v
open DirectSum
open SetLike
open DirectSum.SetLike
open Ideal
open Ideal.IsHomogeneous
open Ideal.IsHomogeneous
open Ideal
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
open Ideal.IsHomogeneous
private theorem Ideal.IsHomogeneous.exists_homogeneous_pos_mem_notMem {I : Ideal A} (hI :
  I.IsHomogeneous 𝒜)
    (hirr : I ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) {p : Ideal A} (h : ¬ I ≤ p) :
    ∃ (n : ℕ) (x : A), 0 < n ∧ x ∈ 𝒜 n ∧ x ∈ I ∧ x ∉ p := by
  classical
  obtain ⟨n, x, hxn, hxI, hxp⟩ := hI.exists_homogeneous_mem_notMem h
  refine ⟨n, x, Nat.pos_of_ne_zero ?_, hxn, hxI, hxp⟩
  rintro rfl
  apply hxp
  have hx0 : GradedRing.proj 𝒜 0 x = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff 𝒜 x).mp ((HomogeneousIdeal.mem_iff).mp (hirr hxI))
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hxn] at hx0
  rw [hx0]
  exact p.zero_mem
end
namespace AlgebraicCurves
open Ideal
namespace Foundations
namespace CommutativeAlgebra
namespace Proofs
namespace HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem
universe u v
open DirectSum
open SetLike
open DirectSum.SetLike
namespace Ideal
namespace IsHomogeneous
open IsHomogeneous
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]


end IsHomogeneous
end Ideal
end HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem.Ideal AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem.Ideal.IsHomogeneous
universe u v
open DirectSum
open SetLike
open DirectSum.SetLike
open Ideal
open Ideal.IsHomogeneous
open Ideal.IsHomogeneous
open Ideal
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
open Ideal.IsHomogeneous
open Ideal.IsHomogeneous
private theorem Ideal.IsHomogeneous.exists_homogeneous_pos_mem_forall_notMem {I :
  Ideal A} (hI : I.IsHomogeneous 𝒜)
    (hirr : I ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) (t : Finset (Ideal A))
    (hprime : ∀ p ∈ t, p.IsPrime) (hhom : ∀ p ∈ t, p.IsHomogeneous 𝒜) (havoid : ∀ p ∈ t, ¬ I ≤ p) :
    ∃ (n : ℕ) (x : A), 0 < n ∧ x ∈ 𝒜 n ∧ x ∈ I ∧ ∀ p ∈ t, x ∉ p := by
  classical
  induction t using Finset.strongInduction with
  | H t ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 0, Nat.one_pos, zero_mem _, I.zero_mem,
        fun p hp => (Finset.notMem_empty p hp).elim⟩
    obtain ⟨p₀, hp₀t, hmin⟩ := t.exists_minimal hne
    have hsub : t.erase p₀ ⊂ t := Finset.erase_ssubset hp₀t
    obtain ⟨n, x, hn, hxn, hxI, hx⟩ := ih _ hsub (fun p hp => hprime p (Finset.mem_of_mem_erase hp))
      (fun p hp => hhom p (Finset.mem_of_mem_erase hp)) (fun p hp => havoid p
        (Finset.mem_of_mem_erase hp))
    rcases em (x ∈ p₀) with hxp₀ | hxp₀
    swap
    · refine ⟨n, x, hn, hxn, hxI, fun p hp => ?_⟩
      rcases eq_or_ne p p₀ with rfl | hne'
      · exact hxp₀
      · exact hx p (Finset.mem_erase.mpr ⟨hne', hp⟩)
    have hp₀ : p₀.IsPrime := hprime p₀ hp₀t
    obtain ⟨e₀, y₀, he₀, hy₀e, hy₀I, hy₀p⟩ := hI.exists_homogeneous_pos_mem_notMem hirr
      (havoid p₀ hp₀t)
    have hq : ∀ q ∈ t.erase p₀, ∃ (m : ℕ) (y : A), y ∈ 𝒜 m ∧ y ∈ q ∧ y ∉ p₀ := by
      intro q hq
      obtain ⟨hqne, hqt⟩ := Finset.mem_erase.mp hq
      refine (hhom q hqt).exists_homogeneous_mem_notMem fun hle => ?_
      exact hqne (le_antisymm hle (hmin hqt hle))
    choose! m y hym hyq hyp using hq
    set Y : A := y₀ * ∏ q ∈ t.erase p₀, y q with hYdef
    set e : ℕ := e₀ + ∑ q ∈ t.erase p₀, m q with hedef
    have hYe : Y ∈ 𝒜 e := SetLike.mul_mem_graded hy₀e (SetLike.prod_mem_graded _ _ _ fun q hq =>
      hym q hq)
    have he : 0 < e := Nat.add_pos_left he₀ _
    have hYI : Y ∈ I := I.mul_mem_right _ hy₀I
    have hYp₀ : Y ∉ p₀ := by
      intro hY
      rcases hp₀.mem_or_mem hY with h | h
      · exact hy₀p h
      · exact (Finset.prod_induction (fun q => y q) (· ∉ p₀)
          (fun a b ha hb hab => (hp₀.mem_or_mem hab).elim ha hb)
          (fun h1 => hp₀.ne_top ((Ideal.eq_top_iff_one _).mpr h1)) (fun q hq => hyp q hq)) h
    have hYq : ∀ q ∈ t.erase p₀, Y ∈ q := by
      intro q hq
      rw [hYdef, ← Finset.mul_prod_erase _ _ hq]
      exact q.mul_mem_left _ (q.mul_mem_right _ (hyq q hq))
    refine ⟨n * e, x ^ e + Y ^ n, Nat.mul_pos hn he, ?_, ?_, ?_⟩
    · refine add_mem ?_ ?_
      · have := SetLike.pow_mem_graded e hxn
        rwa [smul_eq_mul, mul_comm] at this
      · have := SetLike.pow_mem_graded n hYe
        rwa [smul_eq_mul] at this
    · exact add_mem (I.pow_mem_of_mem hxI _ he) (I.pow_mem_of_mem hYI _ hn)
    · intro p hp
      rcases eq_or_ne p p₀ with rfl | hne'
      · intro hz
        have : Y ^ n ∈ p := by
          have h1 : x ^ e ∈ p := p.pow_mem_of_mem hxp₀ _ he
          simpa using p.sub_mem hz h1
        exact hYp₀ (hp₀.mem_of_pow_mem _ this)
      · have hp' : p ∈ t.erase p₀ := Finset.mem_erase.mpr ⟨hne', hp⟩
        intro hz
        have hpP : p.IsPrime := hprime p hp
        have : x ^ e ∈ p := by
          have h1 : Y ^ n ∈ p := p.pow_mem_of_mem (hYq p hp') _ hn
          simpa using p.sub_mem hz h1
        exact hx p hp' (hpP.mem_of_pow_mem _ this)
end
namespace AlgebraicCurves
open Ideal
namespace Foundations
namespace CommutativeAlgebra
namespace Proofs
namespace HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem
universe u v
open DirectSum
open SetLike
open DirectSum.SetLike
namespace Ideal
namespace IsHomogeneous
open IsHomogeneous
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]

end Ideal.IsHomogeneous

end HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HomogeneousIdeal_exists_homogeneous_pos_mem_forall_notMem
universe u v
open DirectSum
open SetLike
open DirectSum.SetLike
theorem HomogeneousIdeal.exists_homogeneous_pos_mem_forall_notMem
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ}
      [GradedRing 𝒜]
    (I : HomogeneousIdeal 𝒜) (hirr : I ≤ HomogeneousIdeal.irrelevant 𝒜)
    (t : Finset (HomogeneousIdeal 𝒜)) (hprime : ∀ p ∈ t, p.toIdeal.IsPrime) (havoid : ∀ p ∈ t,
      ¬ I ≤ p) :
    ∃ (n : ℕ) (x : A), 0 < n ∧ x ∈ 𝒜 n ∧ x ∈ I ∧ ∀ p ∈ t, x ∉ p := by
  classical
  obtain ⟨n, x, hn, hxn, hxI, hx⟩ := I.isHomogeneous.exists_homogeneous_pos_mem_forall_notMem
    (I := I.toIdeal) hirr (t.image HomogeneousIdeal.toIdeal)
    (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact hprime q hq)
    (by
      intro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
      exact q.isHomogeneous)
    (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact havoid q hq)
  exact ⟨n, x, hn, hxn, hxI, fun p hp => hx _ (Finset.mem_image_of_mem _ hp)⟩
end
end ProofImplementation

end Src_DotTwoChevalleyPort043

section Src_DotTwoIdentityNYLL01

section ProofImplementation

namespace AlgebraicCurves.Geometry.Curves.Proofs
open IsAlgClosed
namespace GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace IsAlgClosed
namespace BaseChangeIrreducible

section FiniteType

variable {K : Type u} [Field K]

theorem algebraMap_quotient_bijective [IsAlgClosed K] {A : Type v} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    Function.Bijective (algebraMap K (A ⧸ m)) := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  have : Algebra.IsIntegral K (A ⧸ m) := inferInstance
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

variable (K) in

noncomputable def pointOfMaximal [IsAlgClosed K] {A : Type v} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] : A →ₐ[K] K :=
  let e := RingEquiv.ofBijective (algebraMap K (A ⧸ m)) (algebraMap_quotient_bijective m)
  { toRingHom := e.symm.toRingHom.comp (Ideal.Quotient.mk m)
    commutes' := fun k => by
      change e.symm (Ideal.Quotient.mk m (algebraMap K A k)) = k
      rw [Ideal.Quotient.mk_algebraMap]
      exact e.symm_apply_apply k }

theorem pointOfMaximal_eq_zero_iff [IsAlgClosed K] {A : Type v} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] (a : A) :
    pointOfMaximal K m a = 0 ↔ a ∈ m := by
  change (RingEquiv.ofBijective (algebraMap K (A ⧸ m))
    (algebraMap_quotient_bijective m)).symm (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
  rw [map_eq_zero_iff _ (RingEquiv.injective _), Ideal.Quotient.eq_zero_iff_mem]

theorem isDomain_tensorProduct_of_finiteType [IsAlgClosed K] (A : Type v) (B : Type w)
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    [CommRing B] [Algebra K B] [IsDomain B] :
    IsDomain (A ⊗[K] B) := by
  classical
  have : Nontrivial (A ⊗[K] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K A B
      (algebraMap K A).injective (algebraMap K B).injective
  let bB := Module.Free.chooseBasis K B
  let 𝔅 := Algebra.TensorProduct.basis A bB
  let I : A ⊗[K] B → Ideal A := fun x => Ideal.span (Set.range (𝔅.repr x))
  have hI : ∀ x, I x = ⊥ → x = 0 := by
    intro x hx
    apply 𝔅.repr.injective
    rw [map_zero]
    ext i
    exact (Ideal.span_eq_bot.mp hx) _ ⟨i, rfl⟩
  have hpt : ∀ (x y : A ⊗[K] B), x * y = 0 →
      ∀ (m : Ideal A) [m.IsMaximal], I x ≤ m ∨ I y ≤ m := by
    intro x y hxy m _
    let φ : A →ₐ[K] K := pointOfMaximal K m
    let ψ : A ⊗[K] B →ₐ[K] B :=
      Algebra.TensorProduct.lift ((Algebra.ofId K B).comp φ) (AlgHom.id K B)
        (fun _ _ => Commute.all _ _)
    have hψ : ∀ (z : A ⊗[K] B) (i), bB.repr (ψ z) i = φ (𝔅.repr z i) := by
      intro z i
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [ψ, 𝔅, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp, Function.comp_apply,
          Algebra.ofId_apply, AlgHom.coe_id, id_eq, Algebra.TensorProduct.basis_repr_tmul,
          Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul, AlgHom.commutes]
        rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.algebraMap_self,
          RingHom.id_apply]
      | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
    have hker : ∀ z : A ⊗[K] B, ψ z = 0 → I z ≤ m := by
      intro z hz
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, ← pointOfMaximal_eq_zero_iff (K := K), ← hψ, hz, map_zero,
        Finsupp.zero_apply]
    have h0 : ψ x * ψ y = 0 := by rw [← map_mul, hxy, map_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (hker x h)
    · exact Or.inr (hker y h)
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K) (B := A)
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy => ?_⟩
  have hle : I x * I y ≤ (⊥ : Ideal A) := by
    rw [← Ideal.radical_bot_of_isReduced, Ideal.radical_eq_jacobson]
    refine le_sInf ?_
    rintro J ⟨-, hJ⟩
    rcases hpt x y hxy J with h | h
    · exact Ideal.mul_le_left.trans h
    · exact Ideal.mul_le_right.trans h
  rcases (Ideal.mul_eq_bot.mp (le_bot_iff.mp hle)) with h | h
  · exact Or.inl (hI x h)
  · exact Or.inr (hI y h)

end FiniteType

section Fields

variable (k : Type u) [Field k] [IsAlgClosed k]

theorem isDomain_tensorProduct_of_field (F : Type v) (B : Type w) [Field F] [Algebra k F]
    [CommRing B] [Algebra k B] [IsDomain B] : IsDomain (F ⊗[k] B) := by
  classical
  have : Nontrivial (F ⊗[k] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k F B
      (algebraMap k F).injective (algebraMap k B).injective
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy => ?_⟩
  obtain ⟨sx, hx⟩ := TensorProduct.exists_finset x
  obtain ⟨sy, hy⟩ := TensorProduct.exists_finset y
  let A : Subalgebra k F := Algebra.adjoin k ↑(sx.image Prod.fst ∪ sy.image Prod.fst)
  have : Algebra.FiniteType k A :=
    A.fg_iff_finiteType.mp ⟨sx.image Prod.fst ∪ sy.image Prod.fst, rfl⟩
  let ι : A ⊗[k] B →ₐ[k] F ⊗[k] B := Algebra.TensorProduct.map A.val (AlgHom.id k B)
  have hι : Function.Injective ι := by
    have h : Function.Injective (A.val.toLinearMap.rTensor B) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := B) A.val.toLinearMap
        Subtype.val_injective
    intro a b hab
    exact h hab
  have hlift : ∀ s : Finset (F × B), (∀ p ∈ s, p.1 ∈ A) →
      ∃ z : A ⊗[k] B, ι z = ∑ p ∈ s, p.1 ⊗ₜ[k] p.2 := by
    intro s hs
    refine ⟨∑ p ∈ s.attach, (⟨p.1.1, hs p.1 p.2⟩ : A) ⊗ₜ[k] p.1.2, ?_⟩
    rw [map_sum, ← Finset.sum_attach s]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [ι]
  have hxA : ∀ p ∈ sx, p.1 ∈ A := fun p hp =>
    Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp)))
  have hyA : ∀ p ∈ sy, p.1 ∈ A := fun p hp =>
    Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst hp)))
  obtain ⟨x', hx'⟩ := hlift sx hxA
  obtain ⟨y', hy'⟩ := hlift sy hyA
  rw [← hx] at hx'
  rw [← hy] at hy'
  subst hx' hy'
  have : IsDomain (A ⊗[k] B) := isDomain_tensorProduct_of_finiteType (K := k) A B
  have hxy' : x' * y' = 0 := hι (by rw [map_mul, hxy, map_zero])
  rcases mul_eq_zero.mp hxy' with h | h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rw [h, map_zero])

end Fields

section Schemes

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K]

theorem irreducibleSpace_fiber_fst (x : X) :
    IrreducibleSpace
      ↥((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).fiber x) := by
  set i : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K)) with hi
  let g := X.fromSpecResidueField x
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ f)
  algebraize [φ.hom]
  let e : (pullback.fst f i).fiber x ≅ Spec (CommRingCat.of (X.residueField x ⊗[k] K)) :=
    (pullbackSymmetry (pullback.fst f i) g) ≪≫ (pullbackRightPullbackFstIso f i g) ≪≫
      (pullback.congrHom hφ.symm rfl) ≪≫ pullbackSpecIso k (X.residueField x) K
  have : IsDomain (X.residueField x ⊗[k] K) :=
    isDomain_tensorProduct_of_field k (X.residueField x) K
  have : IrreducibleSpace ↥(Spec (CommRingCat.of (X.residueField x ⊗[k] K))) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (X.residueField x ⊗[k] K)))
  exact e.hom.homeomorph.irreducibleSpace_iff.mpr inferInstance

theorem irreducibleSpace_pullback [IrreducibleSpace X] :
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  set i : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K)) with hi
  have : Subsingleton ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsIntegral (Spec (CommRingCat.of k)) := inferInstance
  have : Surjective i := ⟨fun _ => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective (pullback.fst f i) := by
    refine ⟨?_⟩
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    rw [Set.range_eq_univ.mpr i.surjective, Set.preimage_univ]
  have hopen : IsOpenMap (pullback.fst f i) := (pullback.fst f i).isOpenMap
  have hsurj : Function.Surjective (pullback.fst f i) := (pullback.fst f i).surjective
  rw [irreducibleSpace_def, Set.top_eq_univ, ← Set.preimage_univ (f := (pullback.fst f i))]
  refine (IrreducibleSpace.isIrreducible_univ X).preimage_of_isPreirreducible_fiber
    (pullback.fst f i) hopen (fun x => ?_) ?_
  · rw [← Scheme.Hom.range_fiberι, ← Set.image_univ]
    have := irreducibleSpace_fiber_fst f K x
    exact ((IrreducibleSpace.isIrreducible_univ _).image _
      ((pullback.fst f i).fiberι x).continuous.continuousOn).isPreirreducible
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨z, hz⟩ := hsurj x
    exact ⟨x, Set.mem_univ x, z, hz⟩

end Schemes

end IsAlgClosed.BaseChangeIrreducible

end GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed
end Proofs
end Curves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Curves AlgebraicCurves.Geometry.Curves.Proofs AlgebraicCurves.Geometry.Curves.Proofs.GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
theorem AlgebraicGeometry.GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed {k :
    Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IrreducibleSpace X] :
    GeometricallyIrreducible f := by
  refine ⟨(geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
    (P := fun Y : Scheme.{u} => IrreducibleSpace Y)).mpr fun K _ _ => ?_⟩
  exact IsAlgClosed.BaseChangeIrreducible.irreducibleSpace_pullback f K
end
end ProofImplementation

end Src_DotTwoIdentityNYLL01

section Src_DotTwoNYLL07

section ProofImplementation

universe u

namespace AlgebraicCurves.Geometry.Schemes.Proofs.SmoothOfRelativeDimension_topologicalKrullDim_le

open CategoryTheory AlgebraicGeometry

namespace P2mSmoothOfRelativeDimensionKrullDim

open TensorProduct IsLocalRing TopologicalSpace Topology

theorem spanFinrank_maximalIdeal_le_finrank_kaehler
    (L P : Type*) [CommRing L] [CommRing P] [Algebra L P] [IsLocalRing P] [IsNoetherianRing P]
    [Algebra.FormallySmooth L P] [Module.Free P Ω[P⁄L]] [Module.Finite P Ω[P⁄L]]
    [Algebra.FormallySmooth L (ResidueField P)] :
    (maximalIdeal P).spanFinrank ≤ Module.finrank P Ω[P⁄L] := by
  have hker : RingHom.ker (algebraMap P (ResidueField P)) = maximalIdeal P := ker_residue
  have hfg : (RingHom.ker (algebraMap P (ResidueField P))).FG :=
    (isNoetherianRing_iff_ideal_fg P).mp ‹_› _
  have hbot : maximalIdeal (ResidueField P) ≤
      RingHom.ker (algebraMap (ResidueField P) (ResidueField P)) := by
    rw [maximalIdeal_eq_bot]
    exact bot_le
  have hinj : Function.Injective (KaehlerDifferential.cotangentComplexBaseChange L
      (ResidueField P) P (ResidueField P)) :=
    (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange (R := L)
      (S := ResidueField P) P (ResidueField P) residue_surjective hfg hbot).mp ‹_›
  have : Module.Free (ResidueField P)
      (ResidueField P ⊗[P] (RingHom.ker (algebraMap P (ResidueField P)))) :=
    Module.Free.of_divisionRing _ _
  have h1 : Module.finrank (ResidueField P)
        (ResidueField P ⊗[P] (RingHom.ker (algebraMap P (ResidueField P)))) ≤
      Module.finrank (ResidueField P) (ResidueField P ⊗[P] Ω[P⁄L]) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have h2 : Module.finrank (ResidueField P) (ResidueField P ⊗[P] Ω[P⁄L]) =
      Module.finrank P Ω[P⁄L] := by
    let b := Module.Free.chooseBasis P Ω[P⁄L]
    rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis (ResidueField P) b),
      Module.finrank_eq_card_basis b]
  have h3 : (maximalIdeal P).spanFinrank = Module.finrank (ResidueField P)
        (ResidueField P ⊗[P] (RingHom.ker (algebraMap P (ResidueField P)))) := by
    rw [Module.finrank_eq_spanFinrank_of_free,
      TensorProduct.spanFinrank_top_eq_of_residueField _ hfg, hker]
  rw [h3, ← h2]
  exact h1

theorem ringKrullDim_le_finrank_kaehler
    (L P : Type*) [CommRing L] [CommRing P] [Algebra L P] [IsLocalRing P] [IsNoetherianRing P]
    [Algebra.FormallySmooth L P] [Module.Free P Ω[P⁄L]] [Module.Finite P Ω[P⁄L]]
    [Algebra.FormallySmooth L (ResidueField P)] :
    ringKrullDim P ≤ Module.finrank P Ω[P⁄L] :=
  (ringKrullDim_le_spanFinrank_maximalIdeal P).trans
    (by exact_mod_cast spanFinrank_maximalIdeal_le_finrank_kaehler L P)

section PerfectBase

variable {L : Type*} [Field L] {B : Type*} [CommRing B] [Algebra L B]

theorem ringKrullDim_localization_le [PerfectField L] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n L B] (m : Ideal B) [m.IsPrime] :
    ringKrullDim (Localization.AtPrime m) ≤ n := by
  classical
  have : Algebra.IsStandardSmooth L B :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Algebra.FiniteType L B := inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing L B
  have : Nontrivial B := ⟨⟨0, 1, fun h => Ideal.IsPrime.ne_top' (I := m)
    (Ideal.eq_top_of_isUnit_mem _ m.zero_mem (by rw [h]; exact isUnit_one))⟩⟩
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ ‹_›
  have : Algebra.FormallySmooth B (Localization.AtPrime m) := .of_isLocalization m.primeCompl
  have : Algebra.FormallySmooth L (Localization.AtPrime m) := .comp L B _
  let b := Module.Free.chooseBasis B Ω[B⁄L]
  let bm : Module.Basis _ (Localization.AtPrime m) Ω[Localization.AtPrime m⁄L] :=
    b.ofIsLocalizedModule (Localization.AtPrime m) m.primeCompl
      (KaehlerDifferential.map L L B (Localization.AtPrime m))
  have : Module.Free (Localization.AtPrime m) Ω[Localization.AtPrime m⁄L] := .of_basis bm
  have : Module.Finite (Localization.AtPrime m) Ω[Localization.AtPrime m⁄L] := .of_basis bm
  have hrank : Module.finrank (Localization.AtPrime m) Ω[Localization.AtPrime m⁄L] = n := by
    have h := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := L)
      (S := B) n
    rw [Module.Free.rank_eq_card_chooseBasisIndex, Cardinal.mk_fintype] at h
    rw [Module.finrank_eq_card_basis bm]
    exact_mod_cast h
  have : Algebra.EssFiniteType L (ResidueField (Localization.AtPrime m)) :=
    .comp L (Localization.AtPrime m) _
  have : Algebra.FormallySmooth L (ResidueField (Localization.AtPrime m)) :=
    Algebra.FormallySmooth.of_perfectField
  rw [← hrank]
  exact ringKrullDim_le_finrank_kaehler L _

theorem ringKrullDim_le_of_perfectField [PerfectField L] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n L B] : ringKrullDim B ≤ n := by
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro m hm
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  exact ringKrullDim_localization_le (L := L) n m

end PerfectBase

theorem ringKrullDim_le_of_faithfullyFlat (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] : ringKrullDim R ≤ ringKrullDim S := by
  change (⨆ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞)) ≤ _
  refine iSup_le fun l => ?_
  obtain ⟨P, hP, hPo⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) l.last.asIdeal
  obtain ⟨L', hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown (S := S) l P
  calc ((l.length : WithBot ℕ∞)) = L'.length := by rw [hlen]
    _ ≤ Order.krullDim (PrimeSpectrum S) := Order.LTSeries.length_le_krullDim L'

theorem ringKrullDim_le_of_isStandardSmoothOfRelativeDimension
    {K : Type*} [Field K] {B : Type*} [CommRing B] [Algebra K B] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n K B] : ringKrullDim B ≤ n := by
  let L := AlgebraicClosure K
  have h1 : ringKrullDim (L ⊗[K] B) ≤ n := ringKrullDim_le_of_perfectField (L := L) n
  have h2 : ringKrullDim B ≤ ringKrullDim (B ⊗[K] L) := ringKrullDim_le_of_faithfullyFlat B _
  have h3 : ringKrullDim (B ⊗[K] L) = ringKrullDim (L ⊗[K] B) :=
    ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm K B L).toRingEquiv
  exact h2.trans (h3 ▸ h1)

theorem ringKrullDim_le_of_ringHom {R S : Type*} [CommRing R] [CommRing S] (hR : IsField R)
    (φ : R →+* S) (n : ℕ) (hφ : φ.IsStandardSmoothOfRelativeDimension n) :
    ringKrullDim S ≤ n := by
  let := hR.toField
  let := φ.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n R S := hφ
  exact ringKrullDim_le_of_isStandardSmoothOfRelativeDimension (K := R) n

section Sober

local instance nyll07SpecOrd {α : Type*} [TopologicalSpace α] [T0Space α] : PartialOrder α :=
  specializationOrder α

theorem topologicalKrullDim_le_of_forall_exists_isOpenEmbedding {X : Type u} [TopologicalSpace X]
    [QuasiSober X] [T0Space X] (n : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (U : Type u) (_ : TopologicalSpace U) (g : U → X),
      IsOpenEmbedding g ∧ x ∈ Set.range g ∧ topologicalKrullDim U ≤ n) :
    topologicalKrullDim X ≤ n := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  obtain ⟨U, _, g, hg, ⟨y, rfl⟩, hU⟩ := h x
  have : QuasiSober U := hg.quasiSober
  have : T0Space U := hg.isEmbedding.t0Space
  rw [hg.coheight_eq (x := y)]
  calc (↑(Order.coheight y) : WithBot ℕ∞) ≤ Order.krullDim U := Order.coheight_le_krullDim _
    _ = topologicalKrullDim U :=
        (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U))).symm
    _ ≤ n := hU

end Sober

theorem topologicalKrullDim_le {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [SmoothOfRelativeDimension n f] :
    topologicalKrullDim X ≤ n := by
  refine topologicalKrullDim_le_of_forall_exists_isOpenEmbedding (X := X) n fun x => ?_
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  refine ⟨↥V, inferInstance, Subtype.val, V.2.isOpenEmbedding_subtypeVal, ⟨⟨x, hxV⟩, rfl⟩, ?_⟩
  have hU' : U = ⊤ := by
    have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    have hx : f.base x ∈ U := e hxV
    rwa [Subsingleton.elim y (f.base x)]
  subst hU'
  have hK : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
    MulEquiv.isField (Field.toIsField K)
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  have hring : ringKrullDim Γ(X, V) ≤ n := ringKrullDim_le_of_ringHom hK _ n hf
  have hSpec : topologicalKrullDim (Spec Γ(X, V)) ≤ n := by
    change topologicalKrullDim (PrimeSpectrum Γ(X, V)) ≤ n
    rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph] at hSpec
  exact hSpec

end P2mSmoothOfRelativeDimensionKrullDim

end AlgebraicCurves.Geometry.Schemes.Proofs.SmoothOfRelativeDimension_topologicalKrullDim_le

open CategoryTheory AlgebraicGeometry
  AlgebraicCurves.Geometry.Schemes.Proofs.SmoothOfRelativeDimension_topologicalKrullDim_le in
theorem AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [SmoothOfRelativeDimension n f] :
    topologicalKrullDim X ≤ n :=
  P2mSmoothOfRelativeDimensionKrullDim.topologicalKrullDim_le f n
end ProofImplementation

end Src_DotTwoNYLL07

section Src_DotTwoNYLLUFD10

section Module_Invertible_of_projective_of_forall_finrank_eq_one

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
open Module
namespace Module_Invertible_of_projective_of_forall_finrank_eq_one

universe u v

open TensorProduct

namespace Module
namespace Invertible
namespace RankOneAux
open Invertible

variable {A : Type u} [CommRing A] {P : Type v} [AddCommGroup P] [Module A P]

lemma mul_comm_of_equiv {B : Type*} [CommRing B] {L : Type*} [AddCommGroup L] [Module B L]
    (e : B ≃ₗ[B] L) (f g : Module.Dual B L) (l l' : L) : f l * g l' = f l' * g l := by
  obtain ⟨a, rfl⟩ := e.surjective l
  obtain ⟨b, rfl⟩ := e.surjective l'
  have ha : e a = a • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have hb : e b = b • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [ha, hb]
  simp only [map_smul, smul_eq_mul]
  ring

variable [Module.Finite A P] [Module.Projective A P]
  (h : ∀ (K : Type u) [Field K] [Algebra A K], Module.finrank K (TensorProduct A K P) = 1)

include h in
lemma finrank_localization_eq_one (m : Ideal A) [m.IsMaximal] :
    Module.finrank (Localization.AtPrime m) (Localization.AtPrime m ⊗[A] P) = 1 := by
  have : Module.Free (Localization.AtPrime m) (Localization.AtPrime m ⊗[A] P) :=
    Module.free_of_flat_of_isLocalRing
  have h1 := h (IsLocalRing.ResidueField (Localization.AtPrime m))
  have h2 := Module.finrank_baseChange (R := IsLocalRing.ResidueField (Localization.AtPrime m))
    (S := Localization.AtPrime m) (M' := Localization.AtPrime m ⊗[A] P)
  rw [← h2, (AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime m)
    (IsLocalRing.ResidueField (Localization.AtPrime m)) (IsLocalRing.ResidueField
      (Localization.AtPrime m))
    P).finrank_eq]
  exact h1

include h in
lemma apply_mul_apply_comm (φ ψ : Module.Dual A P) (p q : P) : φ p * ψ q = φ q * ψ p := by
  rw [← sub_eq_zero]
  apply eq_zero_of_localization
  intro m hm
  have : m.IsMaximal := hm
  set B := Localization.AtPrime m
  have : Module.Free B (B ⊗[A] P) := Module.free_of_flat_of_isLocalRing
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one (finrank_localization_eq_one h m)
  have hΦ : ∀ x : P, φ.baseChange B (1 ⊗ₜ x) = algebraMap A B (φ x) := fun x ↦ by
    rw [Module.Dual.baseChange_apply_tmul, Algebra.algebraMap_eq_smul_one]
  have hΨ : ∀ x : P, ψ.baseChange B (1 ⊗ₜ x) = algebraMap A B (ψ x) := fun x ↦ by
    rw [Module.Dual.baseChange_apply_tmul, Algebra.algebraMap_eq_smul_one]
  have key := mul_comm_of_equiv e (φ.baseChange B) (ψ.baseChange B) (1 ⊗ₜ p) (1 ⊗ₜ q)
  rw [hΦ, hΦ, hΨ, hΨ] at key
  rw [map_sub, map_mul, map_mul, key, sub_self]

omit h in
lemma exists_dualBasis :
    ∃ (n : ℕ) (x : Fin n → P) (φ : Fin n → Module.Dual A P), ∀ p : P, ∑ i, φ i p • x i = p := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A P
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i ↦ f (Pi.single i 1), fun i ↦ (LinearMap.proj i).comp g, fun p ↦ ?_⟩
  have hfg : f (g p) = p := congr($hg p)
  have hgp : ∑ i, (g p i) • (Pi.single i (1 : A) : Fin n → A) = g p := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single (g p)
  conv_rhs => rw [← hfg, ← hgp]
  simp [map_sum, map_smul]

include h in
lemma surjective_contractLeft : Function.Surjective (contractLeft A P) := by
  obtain ⟨n, x, φ, hx⟩ := exists_dualBasis (A := A) (P := P)
  rw [← LinearMap.range_eq_top]
  by_contra hT
  obtain ⟨m, hm, hTm⟩ := Ideal.exists_le_maximal _ hT
  let := Ideal.Quotient.field m
  have hP : (⊤ : Submodule A P) ≤ m • ⊤ := by
    rintro p -
    rw [← hx p]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem_smul (hTm ⟨φ i ⊗ₜ p, contractLeft_apply ..⟩) Submodule.mem_top
  have hs : Subsingleton ((A ⧸ m) ⊗[A] P) := by
    refine (quotTensorEquivQuotSMul P m).toEquiv.subsingleton_congr.mpr ?_
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    exact hP
  have h1 := h (A ⧸ m)
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

include h in
lemma injective_contractLeft : Function.Injective (contractLeft A P) := by
  obtain ⟨n, x, φ, hx⟩ := exists_dualBasis (A := A) (P := P)
  let u : Module.Dual A P ⊗[A] P := ∑ i, φ i ⊗ₜ x i
  have hu : (contractLeft A P).smulRight u = LinearMap.id := by
    refine TensorProduct.ext' fun ψ p ↦ ?_
    simp only [LinearMap.smulRight_apply, contractLeft_apply, LinearMap.id_apply]
    have hφ : ∀ i, ψ p • φ i = φ i p • ψ := fun i ↦ by
      ext q
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [mul_comm (φ i p), apply_mul_apply_comm h ψ (φ i) p q, mul_comm]
    calc ψ p • u = ∑ i, (ψ p • φ i) ⊗ₜ[A] x i := by
            simp only [u, Finset.smul_sum, smul_tmul']
      _ = ∑ i, ψ ⊗ₜ[A] (φ i p • x i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hφ i, smul_tmul]
      _ = ψ ⊗ₜ[A] ∑ i, φ i p • x i := by rw [tmul_sum]
      _ = ψ ⊗ₜ[A] p := by rw [hx]
  intro t₁ t₂ ht
  have h₁ : contractLeft A P t₁ • u = t₁ := congr($hu t₁)
  have h₂ : contractLeft A P t₂ • u = t₂ := congr($hu t₂)
  rw [← h₁, ← h₂, ht]

end Module.Invertible.RankOneAux

end Module_Invertible_of_projective_of_forall_finrank_eq_one
end Proofs
end Algebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.Algebra AlgebraicCurves.Foundations.Algebra.Proofs AlgebraicCurves.Foundations.Algebra.Proofs.Module_Invertible_of_projective_of_forall_finrank_eq_one
universe u v
open TensorProduct
theorem Module.Invertible.of_projective_of_forall_finrank_eq_one
    {A : Type u} [CommRing A] (P : Type v) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    (h : ∀ (K : Type u) [Field K] [Algebra A K], Module.finrank K (TensorProduct A K P) = 1) :
    Module.Invertible A P :=
  ⟨Module.Invertible.RankOneAux.injective_contractLeft h,
    Module.Invertible.RankOneAux.surjective_contractLeft h⟩
end
end ProofImplementation

end Module_Invertible_of_projective_of_forall_finrank_eq_one

section Module_Invertible_of_ringEquiv

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs.Module_Invertible_of_ringEquiv

universe u v

end Module_Invertible_of_ringEquiv
end Proofs
end Algebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.Algebra AlgebraicCurves.Foundations.Algebra.Proofs AlgebraicCurves.Foundations.Algebra.Proofs.Module_Invertible_of_ringEquiv
universe u v
theorem Module.Invertible.of_ringEquiv
    {R R' : Type u} [CommRing R] [CommRing R'] (σ : R ≃+* R')
    (M : Type v) [AddCommGroup M] [Module R' M] [Module.Invertible R' M]
    [Module R M] (hσ : ∀ (r : R) (m : M), r • m = σ r • m) :
    Module.Invertible R M := by
  let : Algebra R' R := σ.symm.toRingHom.toAlgebra
  have : IsScalarTower R' R M := ⟨fun r' r m => by
    rw [Algebra.smul_def, hσ, hσ r m, ← mul_smul]
    congr 1
    change σ (σ.symm r' * r) = r' * σ r
    rw [map_mul, σ.apply_symm_apply]⟩
  have : IsLocalization (⊥ : Submonoid R') R :=
    IsLocalization.of_le_isUnit_of_bijective
      (by
        rintro _ ⟨x, hx, rfl⟩
        have hx1 : x = 1 := Submonoid.mem_bot.mp hx
        subst hx1
        rw [map_one]
        exact isUnit_one)
      σ.symm.bijective
  have : IsLocalizedModule (⊥ : Submonoid R') (LinearMap.id : M →ₗ[R'] M) :=
    isLocalizedModule_id (S := (⊥ : Submonoid R')) (M := M) (R' := R)
  exact Module.Invertible.of_isLocalization (⊥ : Submonoid R') (LinearMap.id : M →ₗ[R'] M)
end
end ProofImplementation

end Module_Invertible_of_ringEquiv

section Module_finrank_baseChange_eq_one_of_rankAtStalk_eq_one

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Module_finrank_baseChange_eq_one_of_rankAtStalk_eq_one

universe u

open TensorProduct

end Module_finrank_baseChange_eq_one_of_rankAtStalk_eq_one
end Proofs
end Algebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.Algebra AlgebraicCurves.Foundations.Algebra.Proofs AlgebraicCurves.Foundations.Algebra.Proofs.Module_finrank_baseChange_eq_one_of_rankAtStalk_eq_one
universe u
open TensorProduct
theorem Module.finrank_baseChange_eq_one_of_rankAtStalk_eq_one
    {R : Type u} [CommRing R] (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Flat R P]
    (h : ∀ 𝔭, Module.rankAtStalk (R := R) P 𝔭 = 1)
    (K : Type u) [Field K] [Algebra R K] :
    Module.finrank K (K ⊗[R] P) = 1 := by
  have hq : Module.rankAtStalk (R := K) (K ⊗[R] P) ⟨⊥, Ideal.isPrime_bot⟩ = 1 := by
    rw [Module.rankAtStalk_baseChange]; exact h _
  rw [Module.rankAtStalk_eq_finrank_tensorProduct] at hq
  have : Nontrivial (Localization.AtPrime (⊥ : Ideal K)) := by infer_instance
  rwa [Module.finrank_baseChange] at hq
end
end ProofImplementation

end Module_finrank_baseChange_eq_one_of_rankAtStalk_eq_one

end Src_DotTwoNYLLUFD10

section Src_DotTwoNeronPort029

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
universe u v w
open scoped TensorProduct

namespace EtaleLocNormalAux

theorem isIntegral_of_isIdempotentElem {T B : Type*} [CommRing T] [CommRing B] [Algebra T B]
    {e : B} (he : IsIdempotentElem e) : IsIntegral T e := by
  refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
    map_one, mul_sub, mul_one, he.eq, sub_self]

section Core
variable (R : Type u) (K : Type v) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K]
variable (S : Type w) [CommRing S] [Algebra R S]

omit [IsDomain R] in
theorem tensorMap_integralClosure_mem_bot (y : S ⊗[R] (integralClosure R K)) :
    (Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure R K).val) y
      ∈ (⊥ : Subalgebra S (S ⊗[R] K)) := by
  induction y using TensorProduct.inductionOn with
  | tmul s k =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((mem_integralClosure_iff R K).mp k.2)
    rw [Algebra.TensorProduct.map_tmul, Algebra.mem_bot]
    refine ⟨r • s, ?_⟩
    calc algebraMap S (S ⊗[R] K) (r • s)
        = (r • s) ⊗ₜ[R] (1 : K) := by
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply]
      _ = s ⊗ₜ[R] (r • (1 : K)) := TensorProduct.smul_tmul r s 1
      _ = s ⊗ₜ[R] (algebraMap R K r) := by rw [Algebra.algebraMap_eq_smul_one]
      _ = (AlgHom.id S S) s ⊗ₜ[R] ((integralClosure R K).val k) :=
        congrArg (fun z : K ↦ s ⊗ₜ[R] z) hr
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

omit [IsDomain R] in
theorem smooth_integrallyClosed_in_genericFibre [Algebra.Smooth R S] :
    integralClosure S (S ⊗[R] K) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨y, hy⟩ :=
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)).2 ⟨x, hx⟩
  have hy' : (Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure R K).val) y = x := by
    have h := congrArg Subtype.val hy
    simpa only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict] using h
  rw [← hy']
  exact tensorMap_integralClosure_mem_bot R K S y

omit [IsDomain R] in
theorem exists_algebraMap_eq_of_isIntegral_genericFibre [Algebra.Smooth R S]
    {x : S ⊗[R] K} (hx : IsIntegral S x) : ∃ s : S, algebraMap S (S ⊗[R] K) s = x := by
  have hmem : x ∈ integralClosure S (S ⊗[R] K) := (mem_integralClosure_iff S (S ⊗[R] K)).mpr hx
  rw [smooth_integrallyClosed_in_genericFibre R K S, Algebra.mem_bot] at hmem
  exact hmem

omit [IsDomain R] [IsIntegrallyClosed R] in
theorem algebraMap_genericFibre_injective [Module.Flat R S] :
    Function.Injective (algebraMap S (S ⊗[R] K)) := by
  have h := Algebra.TensorProduct.includeLeft_injective (S := S) (A := S) (B := K)
    (IsFractionRing.injective R K)
  intro a b hab
  apply h
  simpa [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.algebraMap_apply] using hab

end Core

theorem isIntegrallyClosed_of_integralClosure_eq_bot (T A : Type*) [CommRing T]
    [IsDomain T] [CommRing A] [IsDomain A] [Algebra T A] [FaithfulSMul T A]
    [IsIntegrallyClosed A] (h : integralClosure T A = ⊥) :
    IsIntegrallyClosed T := by
  have hg : Function.Injective (algebraMap T (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq T A (FractionRing A)]
    exact (IsFractionRing.injective A (FractionRing A)).comp
      (FaithfulSMul.algebraMap_injective T A)
  have hg' : Function.Injective (Algebra.ofId T (FractionRing A)) := fun a b hab =>
    hg (by simpa [Algebra.ofId_apply] using hab)
  let φ : FractionRing T →ₐ[T] FractionRing A :=
    IsFractionRing.liftAlgHom (K := FractionRing T) hg'
  rw [isIntegrallyClosed_iff (FractionRing T)]
  intro x hx
  have h1 : IsIntegral T (φ x) := hx.map φ
  have h2 : IsIntegral A (φ x) := h1.tower_top
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  have h3 : IsIntegral T a := by
    refine IsIntegral.tower_bot (IsFractionRing.injective A (FractionRing A)) ?_
    rw [ha]
    exact h1
  have h4 : a ∈ (⊥ : Subalgebra T A) := by
    rw [← h]
    exact (mem_integralClosure_iff T A).mpr h3
  rw [Algebra.mem_bot] at h4
  obtain ⟨t, ht⟩ := h4
  refine ⟨t, ?_⟩
  have hφinj : Function.Injective φ := RingHom.injective (φ : FractionRing T →+* FractionRing A)
  apply hφinj
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply T A (FractionRing A), ht]
  exact ha

end EtaleLocNormalAux

end Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
universe u v w
open scoped TensorProduct
open EtaleLocNormalAux in
theorem Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
    (P : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    (A : Type v) [CommRing A] [Algebra P A] [Algebra.Etale P A]
    (q : Ideal A) [q.IsPrime] (A_q : Type w) [CommRing A_q]
    [Algebra A A_q] [IsLocalization.AtPrime A_q q] :
    IsDomain A_q ∧ IsIntegrallyClosed A_q := by
  classical
  have hq : q.IsPrime := inferInstance
  let L := FractionRing P
  let B₀ := A ⊗[P] L
  obtain ⟨I, hI, F, hF, hFalg, e, -⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod L (L ⊗[P] A)).mp inferInstance
  have : Fintype I := Fintype.ofFinite I
  let e₀ : B₀ ≃+* (Π j, F j) := (Algebra.TensorProduct.comm P A L).toRingEquiv.trans e.toRingEquiv
  let θ : A →+* (Π j, F j) := e₀.toRingHom.comp (algebraMap A B₀)
  have hθ : ∀ a, θ a = e₀ (algebraMap A B₀ a) := fun a => rfl
  have hinj : Function.Injective (algebraMap A B₀) := algebraMap_genericFibre_injective P L A
  have hθinj : Function.Injective θ := e₀.injective.comp hinj
  have hIC : ∀ y : B₀, IsIntegral A y → ∃ a, algebraMap A B₀ a = y :=
    fun y hy => exists_algebraMap_eq_of_isIntegral_genericFibre P L A hy
  have hε : ∀ j : I, ∃ ε : A, θ ε = Pi.single j 1 := by
    intro j
    have hid : IsIdempotentElem (e₀.symm (Pi.single j 1) : B₀) := by
      have : IsIdempotentElem (Pi.single j (1 : F j) : Π j, F j) := by
        simp only [IsIdempotentElem, ← Pi.single_mul, mul_one]
      simpa [IsIdempotentElem, map_mul] using congrArg e₀.symm this.eq
    obtain ⟨a, ha⟩ := hIC _ (isIntegral_of_isIdempotentElem hid)
    exact ⟨a, by rw [hθ, ha, RingEquiv.apply_symm_apply]⟩
  choose ε hε using hε
  have hsum : ∑ j, ε j = 1 := by
    apply hθinj
    rw [map_sum, map_one]
    simp only [hε]
    exact Finset.univ_sum_single (1 : Π j, F j)
  obtain ⟨i, hi⟩ : ∃ i, ε i ∉ q := by
    by_contra h
    push Not at h
    have : (1 : A) ∈ q := hsum ▸ q.sum_mem fun j _ => h j
    exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr this)
  let ρ : A →+* F i := (Pi.evalRingHom F i).comp θ
  have hρ : ∀ a, ρ a = θ a i := fun a => rfl
  have hρε : ∀ a, θ (a * ε i) = Pi.single i (ρ a) := by
    intro a
    rw [map_mul, hε]
    ext j
    by_cases hj : j = i
    · subst hj; simp only [Pi.mul_apply, Pi.single_eq_same, mul_one, hρ]
    · simp only [Pi.mul_apply, ne_eq, hj, not_false_eq_true, Pi.single_eq_of_ne, mul_zero]
  have hker : ∀ a, ρ a = 0 → a * ε i = 0 := by
    intro a ha
    apply hθinj
    rw [hρε, ha, Pi.single_zero, map_zero]
  have hunit : ∀ s : q.primeCompl, IsUnit (ρ s) := by
    intro s
    rw [isUnit_iff_ne_zero]
    intro h0
    have := hker s h0
    rcases hq.mem_or_mem (this ▸ q.zero_mem : (s : A) * ε i ∈ q) with h | h
    · exact s.2 h
    · exact hi h
  let ρ' : A_q →+* F i := IsLocalization.lift (M := q.primeCompl) hunit
  have hρ' : ∀ a, ρ' (algebraMap A A_q a) = ρ a := fun a => IsLocalization.lift_eq hunit a
  have hρ'inj : Function.Injective ρ' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [IsLocalization.lift_mk'] at hx
    have ha : ρ a = 0 := by simpa using hx
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨ε i, hi⟩, by simpa [mul_comm] using hker a ha⟩
  have hdom : IsDomain A_q := Function.Injective.isDomain ρ' hρ'inj
  refine ⟨hdom, ?_⟩
  let : Algebra A_q (F i) := ρ'.toAlgebra
  let : Algebra A (F i) := ρ.toAlgebra
  have : IsScalarTower A A_q (F i) := IsScalarTower.of_algebraMap_eq fun a => (hρ' a).symm
  have : FaithfulSMul A_q (F i) := (faithfulSMul_iff_algebraMap_injective A_q (F i)).mpr hρ'inj
  refine isIntegrallyClosed_of_integralClosure_eq_bot A_q (F i) ?_
  refine le_antisymm ?_ bot_le
  intro z hz
  rw [mem_integralClosure_iff] at hz
  obtain ⟨⟨m, hm⟩, hmz⟩ := IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl z hz
  set w : F i := (⟨m, hm⟩ : q.primeCompl) • z with hw
  obtain ⟨p, hpm, hpw⟩ := hmz
  let y : B₀ := e₀.symm (Pi.single i w)
  have hy : IsIntegral A y := by
    refine ⟨Polynomial.X * p, Polynomial.monic_X.mul hpm, ?_⟩
    apply e₀.injective
    rw [map_zero]
    change e₀.toRingHom (Polynomial.eval₂ (algebraMap A B₀) y (Polynomial.X * p)) = 0
    rw [Polynomial.hom_eval₂]
    have hy' : e₀.toRingHom y = Pi.single i w := e₀.apply_symm_apply _
    rw [hy']
    funext j
    change (Pi.evalRingHom F j)
      (Polynomial.eval₂ (e₀.toRingHom.comp (algebraMap A B₀)) (Pi.single i w)
      (Polynomial.X * p)) = 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    by_cases hj : j = i
    · rw [hj]
      have : ((Pi.evalRingHom F i).comp (e₀.toRingHom.comp (algebraMap A B₀))) =
          algebraMap A (F i) := rfl
      rw [this, Pi.evalRingHom_apply, Pi.single_eq_same, hpw, mul_zero]
    · rw [Pi.evalRingHom_apply, Pi.single_eq_of_ne hj, zero_mul]
  obtain ⟨a₀, ha₀⟩ := hIC y hy
  have hρa₀ : ρ a₀ = w := by
    rw [hρ, hθ, ha₀]
    simp only [RingEquiv.apply_symm_apply, Pi.single_eq_same, y]
  rw [Algebra.mem_bot]
  refine ⟨IsLocalization.mk' A_q a₀ (⟨m, hm⟩ : q.primeCompl), ?_⟩
  change ρ' _ = z
  have hmu : w = ρ m * z := by rw [hw, Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [IsLocalization.lift_mk'_spec]
  change ρ a₀ = ρ m * z
  rw [hρa₀, hmu]
end
end ProofImplementation

end Src_DotTwoNeronPort029

section Src_DotTwoNeronPort034

universe u

open CategoryTheory
namespace PresheafOfModules

variable {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

namespace ExteriorPower

variable (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))

section map
variable {X Y : Cᵒᵖ} (f : X ⟶ Y)

noncomputable abbrev moduleAlong (R : Cᵒᵖ ⥤ CommRingCat.{u}) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (N : Type u) [AddCommGroup N] [Module (R.obj Y) N] : Module (R.obj X) N :=
  Module.compHom N (R.map f).hom

noncomputable def mapAlong :
    letI := moduleAlong R f (M.obj Y)
    M.obj X →ₗ[R.obj X] M.obj Y :=
  letI := moduleAlong R f (M.obj Y)
  { toFun := fun x => (M.map f x : M.obj Y)
    map_add' := fun x y => map_add _ x y
    map_smul' := fun r x => M.map_smul f r x }

noncomputable def ιMultiAlong :
    letI := moduleAlong R f (M.obj Y); letI := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y))
    (M.obj Y) [⋀^Fin n]→ₗ[R.obj X] (⋀[R.obj Y]^n (M.obj Y)) :=
  letI := moduleAlong R f (M.obj Y); letI := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y))
  { toFun := exteriorPower.ιMulti (R.obj Y) n
    map_update_add' := fun v i x y => (exteriorPower.ιMulti (R.obj Y) n).map_update_add v i x y
    map_update_smul' := fun v i r x => by
      change exteriorPower.ιMulti (R.obj Y) n (Function.update v i (R.map f r • x)) =
        R.map f r • exteriorPower.ιMulti (R.obj Y) n (Function.update v i x)
      exact (exteriorPower.ιMulti (R.obj Y) n).map_update_smul v i (R.map f r) x
    map_eq_zero_of_eq' := fun v _ _ h hij => (exteriorPower.ιMulti (R.obj Y)
      n).map_eq_zero_of_eq v h hij }

noncomputable def mapₗ :
    letI := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y))
    ⋀[R.obj X]^n (M.obj X) →ₗ[R.obj X] ⋀[R.obj Y]^n (M.obj Y) :=
  letI := moduleAlong R f (M.obj Y); letI := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y))
  exteriorPower.alternatingMapLinearEquiv ((ιMultiAlong n M f).compLinearMap (mapAlong M f))

lemma mapₗ_ιMulti (m : Fin n → M.obj X) :
    mapₗ n M f (exteriorPower.ιMulti (R.obj X) n m) = exteriorPower.ιMulti (R.obj Y) n (M :=
      M.obj Y) (fun i => M.map f (m i)) := by
  let := moduleAlong R f (M.obj Y); let := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y))
  simp only [mapₗ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  rfl

lemma mapₗ_smul (r : R.obj X) (x : ⋀[R.obj X]^n (M.obj X)) :
    mapₗ n M f (r • x) = R.map f r • mapₗ n M f x := by
  let := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y))
  exact (mapₗ n M f).map_smul r x

end map

lemma addMonoidHom_ext {X : Cᵒᵖ} {N : Type*} [AddCommGroup N] {φ ψ : ⋀[R.obj X]^n (M.obj X) →+ N}
    (hsmul : ∀ (r : R.obj X) x, φ x = ψ x → φ (r • x) = ψ (r • x))
    (h : ∀ m : Fin n → M.obj X, φ (exteriorPower.ιMulti (R.obj X) n m) = ψ (exteriorPower.ιMulti
      (R.obj X) n m)) :
    φ = ψ := by
  ext x
  have hx : x ∈ Submodule.span (R.obj X) (Set.range (exteriorPower.ιMulti (R.obj X) n (M :=
    M.obj X))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact h m
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => exact hsmul r x hx

noncomputable def presheafAb : Cᵒᵖ ⥤ Ab.{u} where
  obj X := AddCommGrpCat.of (⋀[R.obj X]^n (M.obj X))
  map {X Y} f := AddCommGrpCat.ofHom (letI := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y)); (mapₗ n
    M f).toAddMonoidHom)
  map_id X := by
    ext1
    refine addMonoidHom_ext n M (fun r x hx => ?_) (fun m => ?_)
    · change mapₗ n M (𝟙 X) (r • x) = r • x
      rw [mapₗ_smul, R.map_id]; exact congrArg (r • ·) hx
    · change mapₗ n M (𝟙 X) _ = exteriorPower.ιMulti (R.obj X) n m
      rw [mapₗ_ιMulti]
      congr 1; funext i
      rw [M.map_id]
      rfl
  map_comp {X Y Z} f g := by
    ext1
    refine addMonoidHom_ext n M (fun r x hx => ?_) (fun m => ?_)
    · change mapₗ n M (f ≫ g) (r • x) = mapₗ n M g (mapₗ n M f (r • x))
      rw [mapₗ_smul, mapₗ_smul, mapₗ_smul, R.map_comp]; exact congrArg (_ • ·) hx
    · change mapₗ n M (f ≫ g) _ = mapₗ n M g (mapₗ n M f _)
      erw [mapₗ_ιMulti, mapₗ_ιMulti, mapₗ_ιMulti]
      congr 1; funext i
      exact M.map_comp_apply f g (m i)

noncomputable instance instModulePresheafAb (X : Cᵒᵖ) :
    Module ((R ⋙ forget₂ CommRingCat RingCat).obj X) ((presheafAb n M).obj X) :=
  inferInstanceAs (Module (R.obj X) (⋀[R.obj X]^n (M.obj X)))

end ExteriorPower

noncomputable def exteriorPower (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat
  RingCat)) :
    PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  @ofPresheaf C _ (R ⋙ forget₂ CommRingCat RingCat) (ExteriorPower.presheafAb n M)
    (fun X => ExteriorPower.instModulePresheafAb n M X)
    (fun _ _ f r x => by
      change ExteriorPower.mapₗ n M f (r • x) = R.map f r • ExteriorPower.mapₗ n M f x
      exact ExteriorPower.mapₗ_smul n M f r x)

@[simp] lemma exteriorPower_map_ιMulti (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂
  CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : Fin n → M.obj X) :
    ((exteriorPower n M).map f (show (exteriorPower n M).obj X from exteriorPower.ιMulti (R.obj
      X) n m) :
        ⋀[R.obj Y]^n (M.obj Y)) = exteriorPower.ιMulti (R.obj Y) n (M := M.obj Y) (fun i =>
          M.map f (m i)) :=
  ExteriorPower.mapₗ_ιMulti n M f m

end PresheafOfModules

namespace PresheafOfModules

variable {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

namespace ExteriorPower

variable (n : ℕ) {M N P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}

noncomputable def appₗ (φ : M ⟶ N) (X : Cᵒᵖ) : M.obj X →ₗ[R.obj X] N.obj X where
  toFun x := φ.app X x
  map_add' x y := map_add (φ.app X).hom x y
  map_smul' r x := (φ.app X).hom.map_smul r x

@[simp] lemma appₗ_apply (φ : M ⟶ N) (X : Cᵒᵖ) (x : M.obj X) : appₗ φ X x = φ.app X x := rfl

lemma appₗ_id (X : Cᵒᵖ) : appₗ (𝟙 M) X = LinearMap.id := rfl

lemma appₗ_comp (φ : M ⟶ N) (ψ : N ⟶ P) (X : Cᵒᵖ) :
    appₗ (φ ≫ ψ) X = appₗ ψ X ∘ₗ appₗ φ X := rfl

noncomputable def mapAb (φ : M ⟶ N) : presheafAb n M ⟶ presheafAb n N where
  app X := AddCommGrpCat.ofHom (exteriorPower.map n (appₗ φ X)).toAddMonoidHom
  naturality {X Y} f := by
    ext1
    refine addMonoidHom_ext n M (fun r x hx => ?_) (fun m => ?_)
    · change exteriorPower.map n (appₗ φ Y) (mapₗ n M f x) =
        mapₗ n N f (exteriorPower.map n (appₗ φ X) x) at hx
      change exteriorPower.map n (appₗ φ Y) (mapₗ n M f (r • x)) =
        mapₗ n N f (exteriorPower.map n (appₗ φ X) (r • x))
      rw [mapₗ_smul, map_smul, map_smul, mapₗ_smul]
      exact congrArg (R.map f r • ·) hx
    · change exteriorPower.map n (appₗ φ Y) (mapₗ n M f (exteriorPower.ιMulti _ n m)) =
        mapₗ n N f (exteriorPower.map n (appₗ φ X) (exteriorPower.ιMulti _ n m))
      have h₁ := mapₗ_ιMulti n M f m
      have h₂ := exteriorPower.map_apply_ιMulti (appₗ φ Y)
        (fun i => (M.map f (m i) : M.obj Y))
      have h₃ := exteriorPower.map_apply_ιMulti (appₗ φ X) m
      have h₄ := mapₗ_ιMulti n N f (fun i => appₗ φ X (m i))
      let onY : (⋀[R.obj Y]^n (M.obj Y)) → (⋀[R.obj Y]^n (N.obj Y)) :=
        fun z => exteriorPower.map n (appₗ φ Y) z
      let onN : (⋀[R.obj X]^n (N.obj X)) → (⋀[R.obj Y]^n (N.obj Y)) :=
        fun z => mapₗ n N f z
      have hm : (fun i => (appₗ φ Y (M.map f (m i) : M.obj Y) : N.obj Y)) =
          (fun i => (N.map f (appₗ φ X (m i)) : N.obj Y)) := by
        funext i
        exact naturality_apply φ f (m i)
      have hgen := congrArg (fun v : Fin n → N.obj Y => exteriorPower.ιMulti (R.obj Y) n v) hm
      have ha := congrArg onY h₁
      have hb := congrArg onN h₃
      exact ha.trans (h₂.trans (hgen.trans (h₄.symm.trans hb.symm)))

end ExteriorPower

noncomputable def exteriorPowerMap (n : ℕ) {M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat
  RingCat)}
    (φ : M ⟶ N) : exteriorPower n M ⟶ exteriorPower n N :=
  homMk (ExteriorPower.mapAb n φ) (fun X r m =>
    (exteriorPower.map n (ExteriorPower.appₗ φ X)).map_smul (show R.obj X from r) m)

lemma exteriorPowerMap_app_apply (n : ℕ) {M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat
  RingCat)}
    (φ : M ⟶ N) (X : Cᵒᵖ) (x : ⋀[R.obj X]^n (M.obj X)) :
    ((exteriorPowerMap n φ).app X (show (exteriorPower n M).obj X from x) : ⋀[R.obj X]^n (N.obj
      X)) =
      exteriorPower.map n (ExteriorPower.appₗ φ X) x := rfl

lemma exteriorPowerMap_app_ιMulti (n : ℕ) {M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat
  RingCat)}
    (φ : M ⟶ N) (X : Cᵒᵖ) (m : Fin n → M.obj X) :
    ((exteriorPowerMap n φ).app X (show (exteriorPower n M).obj X from exteriorPower.ιMulti
      (R.obj X) n m) :
      ⋀[R.obj X]^n (N.obj X)) = exteriorPower.ιMulti (R.obj X) n (fun i => φ.app X (m i)) :=
  exteriorPower.map_apply_ιMulti (R := R.obj X) _ _

variable (R) in

noncomputable def exteriorPowerFunctor (n : ℕ) :
    PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) where
  obj M := exteriorPower n M
  map φ := exteriorPowerMap n φ
  map_id M := by
    ext X : 1
    ext1
    refine LinearMap.ext fun x => ?_
    change exteriorPower.map n (ExteriorPower.appₗ (𝟙 M) X) x = x
    rw [ExteriorPower.appₗ_id, exteriorPower.map_id]
    rfl
  map_comp φ ψ := by
    ext X : 1
    ext1
    refine LinearMap.ext fun x => ?_
    change exteriorPower.map n (ExteriorPower.appₗ (φ ≫ ψ) X) x =
      exteriorPower.map n (ExteriorPower.appₗ ψ X) (exteriorPower.map n (ExteriorPower.appₗ φ X) x)
    rw [ExteriorPower.appₗ_comp, exteriorPower.map_comp]
    rfl

end PresheafOfModules

end Src_DotTwoNeronPort034

section Src_DotTwoNeronPort048

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_Schemes_IsSeparatedOfIsOpenImmersionOfIsPullbackOfIsClosedImmersionLift

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SepGlue21

variable {S Y' : Scheme.{u}} (f' : Y' ⟶ S)

noncomputable abbrev δ {P Q : Scheme.{u}} (jP : P ⟶ Y') (jQ : Q ⟶ Y') :
    pullback jP jQ ⟶ pullback (jP ≫ f') (jQ ≫ f') :=
  pullback.map jP jQ (jP ≫ f') (jQ ≫ f') (𝟙 P) (𝟙 Q) f'
    (Category.id_comp _).symm (Category.id_comp _).symm

theorem isClosedImmersion_δ_self {P : Scheme.{u}} (j : P ⟶ Y') [Mono j]
    [IsClosedImmersion (pullback.diagonal (j ≫ f'))] : IsClosedImmersion (δ f' j j) := by
  have : IsIso (pullback.diagonal j) := inferInstance
  have h : δ f' j j = inv (pullback.diagonal j) ≫ pullback.diagonal (j ≫ f') := by
    rw [IsIso.eq_inv_comp]
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id]
    · simp only [δ, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id]
  rw [h]; infer_instance

theorem isClosedImmersion_δ_of_isPullback {A B U : Scheme.{u}} (jA : A ⟶ Y') (jB : B ⟶ Y')
    (uA : U ⟶ A) (uB : U ⟶ B) (hsq : IsPullback uA uB jA jB)
    (hΓ : IsClosedImmersion (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    IsClosedImmersion (δ f' jA jB) := by
  have h1 : hsq.isoPullback.hom ≫ δ f' jA jB =
      pullback.lift uA uB (by rw [← Category.assoc, hsq.w, Category.assoc]) := by
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, Category.comp_id,
        IsPullback.isoPullback_hom_fst]
    · simp only [δ, Category.assoc, pullback.lift_snd, Category.comp_id,
        IsPullback.isoPullback_hom_snd]
  have h2 : δ f' jA jB = hsq.isoPullback.inv ≫
      pullback.lift uA uB (by rw [← Category.assoc, hsq.w, Category.assoc]) := by
    rw [← h1, Iso.inv_hom_id_assoc]
  rw [h2]; infer_instance

theorem isClosedImmersion_δ_symm {A B : Scheme.{u}} (jA : A ⟶ Y') (jB : B ⟶ Y')
    [IsClosedImmersion (δ f' jA jB)] : IsClosedImmersion (δ f' jB jA) := by
  have h : δ f' jB jA = (pullbackSymmetry jB jA).hom ≫ δ f' jA jB ≫
      (pullbackSymmetry (jA ≫ f') (jB ≫ f')).hom := by
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  rw [h]; infer_instance

end SepGlue21

open SepGlue21 in
theorem
  AlgebraicGeometry.isSeparated_of_isOpenImmersion_of_isPullback_of_isClosedImmersion_lift
    {S Y' A B U : Scheme.{u}} (f' : Y' ⟶ S)
    (jA : A ⟶ Y') (jB : B ⟶ Y') [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hcov : Set.range jA.base ∪ Set.range jB.base = Set.univ)
    (fA : A ⟶ S) (fB : B ⟶ S) (hA : jA ≫ f' = fA) (hB : jB ≫ f' = fB)
    [IsSeparated fA] [IsSeparated fB]
    (uA : U ⟶ A) (uB : U ⟶ B) (hsq : IsPullback uA uB jA jB)
    (hΓ : IsClosedImmersion
      (pullback.lift uA uB (by rw [← hA, ← hB, ← Category.assoc, hsq.w, Category.assoc]) :
        U ⟶ pullback fA fB)) :
    IsSeparated f' := by
  classical
  subst hA hB
  let XU : Bool → Scheme.{u} := fun b => cond b A B
  let fU : ∀ b : Bool, XU b ⟶ Y' := fun b => match b with
    | true => jA
    | false => jB
  have hfU : ∀ b : Bool, IsOpenImmersion (fU b) := by
    intro b; cases b
    · change IsOpenImmersion jB; infer_instance
    · change IsOpenImmersion jA; infer_instance
  let 𝒰 : Y'.OpenCover := Scheme.Cover.mkOfCovers Bool XU fU (by
    intro y
    have hy : y ∈ Set.range jA.base ∪ Set.range jB.base := by rw [hcov]; trivial
    rcases hy with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨true, x, hx⟩
    · exact ⟨false, x, hx⟩) hfU
  have hδ : ∀ a b : Bool, IsClosedImmersion (δ f' (𝒰.f a) (𝒰.f b)) := by
    intro a b
    cases a <;> cases b
    · change IsClosedImmersion (δ f' jB jB); exact isClosedImmersion_δ_self f' jB
    · change IsClosedImmersion (δ f' jB jA)
      have : IsClosedImmersion (δ f' jA jB) :=
        isClosedImmersion_δ_of_isPullback f' jA jB uA uB hsq hΓ
      exact isClosedImmersion_δ_symm f' jA jB
    · change IsClosedImmersion (δ f' jA jB)
      exact isClosedImmersion_δ_of_isPullback f' jA jB uA uB hsq hΓ
    · change IsClosedImmersion (δ f' jA jA); exact isClosedImmersion_δ_self f' jA
  constructor
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 f' f')
  rintro ⟨a, b⟩
  have hP := pullback_map_diagonal_isPullback (𝒰.f a) (𝒰.f b) f'
  have e : hP.isoPullback.hom ≫ pullback.snd _ _ = δ f' (𝒰.f a) (𝒰.f b) := hP.isoPullback_hom_snd
  have h3 : IsClosedImmersion (hP.isoPullback.hom ≫ pullback.snd _ _) := by rw [e]; exact hδ a b
  exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion hP.isoPullback.hom _).mp h3

end Reduction_Support_Schemes_IsSeparatedOfIsOpenImmersionOfIsPullbackOfIsClosedImmersionLift
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_Schemes_IsIsoLiftBaseChangeFstBaseChangeSnd

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

end Reduction_Support_Schemes_IsIsoLiftBaseChangeFstBaseChangeSnd
end NOSProofs
end AbelianVarieties
end

section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.Reduction_Support_Schemes_IsIsoLiftBaseChangeFstBaseChangeSnd
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
theorem AlgebraicGeometry.isIso_lift_baseChange_fst_baseChange_snd
    {S S' Z X : Scheme.{u}} (z : Z ⟶ S) (f : X ⟶ S) (ι : S' ⟶ S) :
    IsIso
      (pullback.lift
        (pullback.lift (pullback.fst (pullback.fst z f ≫ z) ι ≫ pullback.fst z f)
          (pullback.snd (pullback.fst z f ≫ z) ι)
          (by rw [Category.assoc]; exact pullback.condition))
        (pullback.lift (pullback.fst (pullback.fst z f ≫ z) ι ≫ pullback.snd z f)
          (pullback.snd (pullback.fst z f ≫ z) ι)
          (by
            rw [Category.assoc, ← pullback.condition (f := z) (g := f)]
            exact pullback.condition))
        (by rw [pullback.lift_snd, pullback.lift_snd]) :
        pullback (pullback.fst z f ≫ z) ι ⟶ pullback (pullback.snd z ι) (pullback.snd f ι)) := by
  have wA : (pullback.fst (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.fst z ι) ≫ z =
      (pullback.snd (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.fst f ι) ≫ f := by
    have h1 : pullback.fst z ι ≫ z = pullback.snd z ι ≫ ι := pullback.condition
    have h2 : pullback.fst f ι ≫ f = pullback.snd f ι ≫ ι := pullback.condition
    have h3 : pullback.fst (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.snd z ι =
        pullback.snd (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.snd f ι := pullback.condition
    simp only [Category.assoc, h1, h2]
    rw [← Category.assoc, h3, Category.assoc]
  let A : pullback (pullback.snd z ι) (pullback.snd f ι) ⟶ pullback z f :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst z ι) (pullback.snd _ _ ≫ pullback.fst f ι) wA
  have hA1 : A ≫ pullback.fst z f = pullback.fst _ _ ≫ pullback.fst z ι := pullback.lift_fst _ _ _
  have hA2 : A ≫ pullback.snd z f = pullback.snd _ _ ≫ pullback.fst f ι := pullback.lift_snd _ _ _
  have wAB : A ≫ (pullback.fst z f ≫ z) =
      (pullback.fst (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.snd z ι) ≫ ι := by
    rw [← Category.assoc, hA1, Category.assoc, Category.assoc]
    exact congrArg (pullback.fst (pullback.snd z ι) (pullback.snd f ι) ≫ ·) pullback.condition
  let inv : pullback (pullback.snd z ι) (pullback.snd f ι) ⟶ pullback (pullback.fst z f ≫ z) ι :=
    pullback.lift A (pullback.fst _ _ ≫ pullback.snd z ι) wAB
  have hI1 : inv ≫ pullback.fst (pullback.fst z f ≫ z) ι = A := pullback.lift_fst _ _ _
  have hI2 : inv ≫ pullback.snd (pullback.fst z f ≫ z) ι =
      pullback.fst _ _ ≫ pullback.snd z ι := pullback.lift_snd _ _ _
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hI1; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); simp only [Category.assoc, Category.id_comp, hra1, hA1,
          pullback.lift_fst_assoc, pullback.lift_fst]
      · have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hI1; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); simp only [Category.assoc, Category.id_comp, hra2, hA2,
          pullback.lift_snd_assoc, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp, hI2,
        pullback.lift_fst_assoc, pullback.lift_snd]
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hI1; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra3); simp only [Category.assoc, Category.id_comp, pullback.lift_fst,
          hra3, hA1]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst_assoc,
          pullback.lift_snd, hI2]
    · apply pullback.hom_ext
      · have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hI1; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra4); simp only [Category.assoc, Category.id_comp, pullback.lift_snd_assoc, pullback.lift_fst,
          hra4, hA2]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd, hI2]
        exact pullback.condition

end

end Src_DotTwoNeronPort048

section Src_DotTwoNeronPort069

universe u

open IsLocalRing

namespace RegularQuotientEngine

variable (R : Type u) [CommRing R]

theorem isLocalRing_quotient_span_singleton [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span {x}) := by
  have hle : Ideal.span {x} ≤ maximalIdeal R := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hx
  have hne : Ideal.span {x} ≠ ⊤ := fun htop =>
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hle))
  have := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem exists_span_eq_maximalIdeal_ncard_le [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ S : Set R, x ∈ S ∧ S.Finite ∧ S.ncard ≤ (maximalIdeal R).spanFinrank ∧
      Ideal.span S = maximalIdeal R := by
  classical
  set ξ : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩ with hξdef
  have hξ0 : ξ ≠ 0 := by
    rw [hξdef, ne_eq, Ideal.toCotangent_eq_zero]
    exact hx2
  have hli : LinearIndepOn (ResidueField R) id ({ξ} : Set (CotangentSpace R)) := by
    refine LinearIndepOn.singleton' ?_
    intro r hr
    rcases smul_eq_zero.mp hr with h | h
    · exact h
    · exact absurd h hξ0
  obtain ⟨B, hξB, hBfin, hBcard, hBspan⟩ :
      ∃ B : Set (CotangentSpace R), ξ ∈ B ∧ B.Finite ∧
        B.ncard = (maximalIdeal R).spanFinrank ∧
        Submodule.span (ResidueField R) B = ⊤ := by
    refine ⟨hli.extend (Set.subset_univ _),
      hli.subset_extend _ (Set.mem_singleton ξ), ?_, ?_, ?_⟩
    · have : Finite (hli.extend (Set.subset_univ ({ξ} : Set (CotangentSpace R)))) :=
        Module.Finite.finite_basis (Module.Basis.extend hli)
      exact Set.toFinite _
    · have : Finite (hli.extend (Set.subset_univ ({ξ} : Set (CotangentSpace R)))) :=
        Module.Finite.finite_basis (Module.Basis.extend hli)
      have : Fintype (hli.extend (Set.subset_univ ({ξ} : Set (CotangentSpace R)))) :=
        Fintype.ofFinite _
      rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R,
        Module.finrank_eq_card_basis (Module.Basis.extend hli),
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    · have h1 := (Module.Basis.extend hli).span_eq
      rwa [Module.Basis.range_extend] at h1
  choose lift hlift using (maximalIdeal R).toCotangent_surjective
  set S₀ : Set ↥(maximalIdeal R) := insert ⟨x, hx⟩ (lift '' (B \ {ξ})) with hS₀def
  have himg : (maximalIdeal R).toCotangent '' S₀ = B := by
    rw [hS₀def, Set.image_insert_eq, ← hξdef, ← Set.image_comp]
    have hcomp : ((maximalIdeal R).toCotangent ∘ lift) '' (B \ {ξ}) = B \ {ξ} := by
      have : ∀ v ∈ B \ {ξ}, ((maximalIdeal R).toCotangent ∘ lift) v = id v :=
        fun v _ => hlift v
      rw [Set.image_congr this, Set.image_id]
    rw [hcomp, Set.insert_sdiff_singleton, Set.insert_eq_self.mpr hξB]
  have hspanR : Submodule.span R S₀ = ⊤ := by
    apply IsLocalRing.CotangentSpace.span_image_eq_top_iff.mp
    rw [himg, hBspan]
  have hspan : Ideal.span ((↑) '' S₀ : Set R) = maximalIdeal R := by
    have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspanR
    rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
  refine ⟨(↑) '' S₀, ⟨⟨x, hx⟩, by rw [hS₀def]; exact Set.mem_insert _ _, rfl⟩, ?_, ?_, hspan⟩
  · rw [hS₀def]
    exact (((hBfin.sdiff).image _).insert _).image _
  · have hfin₁ : (lift '' (B \ {ξ})).Finite := (hBfin.sdiff).image _
    have h1 : ((↑) '' S₀ : Set R).ncard ≤ S₀.ncard := by
      apply Set.ncard_image_le
      rw [hS₀def]; exact hfin₁.insert _
    have h2 : S₀.ncard ≤ (lift '' (B \ {ξ})).ncard + 1 := by
      rw [hS₀def]; exact Set.ncard_insert_le _ _
    have h3 : (lift '' (B \ {ξ})).ncard ≤ (B \ {ξ}).ncard :=
      Set.ncard_image_le hBfin.sdiff
    have h4 : (B \ {ξ}).ncard + 1 = B.ncard :=
      Set.ncard_sdiff_singleton_add_one hξB hBfin
    omega

theorem one_le_spanFinrank_maximalIdeal_of_notMem_sq [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    1 ≤ (maximalIdeal R).spanFinrank := by
  by_contra h
  have h0 : (maximalIdeal R).spanFinrank = 0 := by omega
  have hbot : maximalIdeal R = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot
      ((maximalIdeal R).fg_of_isNoetherianRing)).mp h0
  rw [hbot, Ideal.mem_bot] at hx
  subst hx
  exact hx2 (Submodule.zero_mem _)

theorem spanFinrank_map_quotientMk_le_sub_one [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ((maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x}))).spanFinrank ≤
      (maximalIdeal R).spanFinrank - 1 := by
  obtain ⟨S, hxS, hSfin, hScard, hSspan⟩ := exists_span_eq_maximalIdeal_ncard_le R hx hx2
  have hmkx : (Ideal.Quotient.mk (Ideal.span {x})) x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      Ideal.span ((Ideal.Quotient.mk (Ideal.span {x})) '' (S \ {x})) := by
    rw [← hSspan, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyx : y = x
      · subst hyx
        rw [SetLike.mem_coe, hmkx]
        exact Submodule.zero_mem _
      · exact Ideal.subset_span ⟨y, ⟨hy, hyx⟩, rfl⟩
    · exact Ideal.span_mono (Set.image_mono Set.sdiff_subset)
  have h1 : ((maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x}))).spanFinrank ≤
      (S \ {x}).ncard := by
    rw [hmap]
    exact le_trans
      (Submodule.spanFinrank_span_le_ncard_of_finite ((hSfin.sdiff).image _))
      (Set.ncard_image_le hSfin.sdiff)
  have h2 : (S \ {x}).ncard + 1 = S.ncard :=
    Set.ncard_sdiff_singleton_add_one hxS hSfin
  omega

theorem spanFinrank_maximalIdeal_quotient_le_sub_one [IsLocalRing R] [IsNoetherianRing R]
    {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ (maximalIdeal R).spanFinrank - 1 := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective
    (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective]
  exact spanFinrank_map_quotientMk_le_sub_one R hx hx2

theorem ringKrullDim_lt_top_of_isNoetherianRing_of_isLocalRing
    [IsNoetherianRing R] [IsLocalRing R] : ringKrullDim R < ⊤ :=
  ringKrullDim_lt_top

theorem exists_ringKrullDim_eq_natCast [IsNoetherianRing R] [IsLocalRing R] :
    ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  have h1 : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  have h2 : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
  cases hd : ringKrullDim R with
  | bot => exact absurd hd h2
  | coe d =>
    cases d with
    | top => exact absurd hd (by simpa using h1)
    | coe d => exact ⟨d, rfl⟩

theorem isRegularLocalRing_quotient_and_ringKrullDim_succ_eq [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have hloc : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_span_singleton R hx
  have hn1 : 1 ≤ (maximalIdeal R).spanFinrank :=
    one_le_spanFinrank_maximalIdeal_of_notMem_sq R hx hx2
  have hregR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hupper : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤
      (maximalIdeal R).spanFinrank - 1 :=
    spanFinrank_maximalIdeal_quotient_le_sub_one R hx hx2
  have hkrull : ringKrullDim (R ⧸ Ideal.span {x}) ≤
      ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal _
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R ⧸ Ideal.span {x})
  have hdle : d ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank := by
    have h := hkrull
    rw [hd] at h
    exact_mod_cast h
  have hlow : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
    have hsub : ({x} : Set R) ⊆ ↑(Ring.jacobson R) := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [SetLike.mem_coe, IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact hx
    simpa using ringKrullDim_le_ringKrullDim_quotient_add_encard ({x} : Set R) hsub
  have hnle : (maximalIdeal R).spanFinrank ≤ d + 1 := by
    have h := hlow
    rw [← hregR, hd] at h
    have h' : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      refine h.trans (le_of_eq ?_)
      push_cast
      ring
    exact_mod_cast h'
  have hdeq : d + 1 = (maximalIdeal R).spanFinrank := by omega
  constructor
  · refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    rw [hd]
    have hle : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ d := by omega
    exact_mod_cast hle
  · rw [hd, ← hregR]
    have hc : ((d : ℕ) : WithBot ℕ∞) + 1 = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      push_cast
      ring
    rw [hc, hdeq]

theorem isRegularLocalRing_quotient_span_singleton [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
  (isRegularLocalRing_quotient_and_ringKrullDim_succ_eq R hx hx2).1

theorem ringKrullDim_quotient_span_singleton_succ_eq [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  (isRegularLocalRing_quotient_and_ringKrullDim_succ_eq R hx hx2).2

theorem spanFinrank_maximalIdeal_quotient_succ_eq [IsRegularLocalRing R]
    {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  obtain ⟨hreg, hdim⟩ := isRegularLocalRing_quotient_and_ringKrullDim_succ_eq R hx hx2
  have := hreg
  have h1 : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (R ⧸ Ideal.span {x}) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span {x})
  have h2 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hcast : (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) =
      (((maximalIdeal R).spanFinrank : ℕ) : WithBot ℕ∞) := by
    push_cast
    rw [h1, hdim, ← h2]
  exact_mod_cast hcast

end RegularQuotientEngine

end Src_DotTwoNeronPort069

section Src_DotTwoNeronPort197

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk

universe u

open CategoryTheory AlgebraicGeometry

namespace N3da397ad0

section Topology

variable {α : Type*} [TopologicalSpace α]

theorem isPreirreducible_union_of_isOpen_of_mem {s U : Set α}
    (hs : IsPreirreducible s) (hU : IsPreirreducible U) (hUopen : IsOpen U)
    {y : α} (hys : y ∈ s) (hyU : y ∈ U) : IsPreirreducible (s ∪ U) := by
  have key : ∀ w : Set α, IsOpen w → ((s ∪ U) ∩ w).Nonempty → (U ∩ w).Nonempty := by
    rintro w hw ⟨z, hz, hzw⟩
    rcases hz with hzs | hzU
    · obtain ⟨t, hts, htw, htU⟩ := hs w U hw hUopen ⟨z, hzs, hzw⟩ ⟨y, hys, hyU⟩
      exact ⟨t, htU, htw⟩
    · exact ⟨z, hzU, hzw⟩
  rintro a b ha hb hane hbne
  obtain ⟨t, htU, htab⟩ := hU a b ha hb (key a ha hane) (key b hb hbne)
  exact ⟨t, Or.inr htU, htab⟩

theorem isOpen_irreducibleComponent_of_forall_isPreirreducible_nhd
    (hloc : ∀ y : α, ∃ U : Set α, IsOpen U ∧ y ∈ U ∧ IsPreirreducible U) (x : α) :
    IsOpen (irreducibleComponent x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨U, hUopen, hyU, hUirr⟩ := hloc y
  have hunion : IsPreirreducible (irreducibleComponent x ∪ U) :=
    isPreirreducible_union_of_isOpen_of_mem isIrreducible_irreducibleComponent.2 hUirr hUopen
      hy hyU
  have hsubset : U ⊆ irreducibleComponent x := by
    have heq : irreducibleComponent x ∪ U = irreducibleComponent x :=
      eq_irreducibleComponent hunion Set.subset_union_left
    rw [← heq]
    exact Set.subset_union_right
  exact Filter.mem_of_superset (hUopen.mem_nhds hyU) hsubset

theorem connectedComponent_eq_irreducibleComponent_of_forall_isPreirreducible_nhd
    (hloc : ∀ y : α, ∃ U : Set α, IsOpen U ∧ y ∈ U ∧ IsPreirreducible U) (x : α) :
    connectedComponent x = irreducibleComponent x := by
  have hclopen : IsClopen (irreducibleComponent x) :=
    ⟨isClosed_irreducibleComponent,
      isOpen_irreducibleComponent_of_forall_isPreirreducible_nhd hloc x⟩
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponent.subset_isClopen hclopen
      ⟨x, mem_connectedComponent, mem_irreducibleComponent⟩
  · exact isIrreducible_irreducibleComponent.2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent

theorem isPreirreducible_connectedComponent_of_forall_isPreirreducible_nhd
    (hloc : ∀ y : α, ∃ U : Set α, IsOpen U ∧ y ∈ U ∧ IsPreirreducible U) (x : α) :
    IsPreirreducible (connectedComponent x) := by
  rw [connectedComponent_eq_irreducibleComponent_of_forall_isPreirreducible_nhd hloc x]
  exact isIrreducible_irreducibleComponent.2

end Topology

section Ring

variable {R : Type u} [CommRing R]

theorem eq_of_mem_minimalPrimes_of_le_of_isDomain_localizationAtPrime
    {p : Ideal R} [hp : p.IsPrime] (hdom : IsDomain (Localization.AtPrime p))
    {q₁ q₂ : Ideal R} (h₁ : q₁ ∈ minimalPrimes R) (h₂ : q₂ ∈ minimalPrimes R)
    (hle₁ : q₁ ≤ p) (hle₂ : q₂ ≤ p) : q₁ = q₂ := by
  have := hdom
  have hq₀p : (Ideal.comap (algebraMap R (Localization.AtPrime p))
      (⊥ : Ideal (Localization.AtPrime p))).IsPrime :=
    Ideal.IsPrime.comap (algebraMap R (Localization.AtPrime p))
  have hker_le : ∀ q : Ideal R, q.IsPrime → q ≤ p →
      Ideal.comap (algebraMap R (Localization.AtPrime p))
        (⊥ : Ideal (Localization.AtPrime p)) ≤ q := by
    intro q hq hqp
    have hdisj : Disjoint ((p.primeCompl : Set R)) ((q : Set R)) :=
      Set.disjoint_left.mpr fun a ha haq => Ideal.mem_primeCompl_iff.mp ha (hqp haq)
    have hcm : Ideal.comap (algebraMap R (Localization.AtPrime p))
        (Ideal.map (algebraMap R (Localization.AtPrime p)) q) = q :=
      IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p)
        hq hdisj
    exact le_of_le_of_eq (Ideal.comap_mono bot_le) hcm
  have e₁ : q₁ = Ideal.comap (algebraMap R (Localization.AtPrime p))
      (⊥ : Ideal (Localization.AtPrime p)) :=
    le_antisymm (h₁.2 ⟨hq₀p, bot_le⟩ (hker_le q₁ h₁.1.1 hle₁)) (hker_le q₁ h₁.1.1 hle₁)
  have e₂ : q₂ = Ideal.comap (algebraMap R (Localization.AtPrime p))
      (⊥ : Ideal (Localization.AtPrime p)) :=
    le_antisymm (h₂.2 ⟨hq₀p, bot_le⟩ (hker_le q₂ h₂.1.1 hle₂)) (hker_le q₂ h₂.1.1 hle₂)
  rw [e₁, e₂]

theorem exists_mem_zeroLocus_minimalPrimes (x : PrimeSpectrum R) :
    ∃ q ∈ minimalPrimes R, x ∈ PrimeSpectrum.zeroLocus (q : Set R) := by
  obtain ⟨q, hq, hle⟩ :=
    Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := x.asIdeal) bot_le
  exact ⟨q, hq, (PrimeSpectrum.mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr hle)⟩

theorem compl_zeroLocus_eq_biUnion
    (huniq : ∀ q₁ q₂ : Ideal R, q₁ ∈ minimalPrimes R → q₂ ∈ minimalPrimes R →
      ∀ p : Ideal R, p.IsPrime → q₁ ≤ p → q₂ ≤ p → q₁ = q₂)
    {q₀ : Ideal R} (hq₀ : q₀ ∈ minimalPrimes R) :
    (PrimeSpectrum.zeroLocus (q₀ : Set R))ᶜ
      = ⋃ q ∈ minimalPrimes R \ {q₀}, PrimeSpectrum.zeroLocus ((q : Ideal R) : Set R) := by
  ext x
  simp only [Set.mem_compl_iff]
  constructor
  · intro hx
    obtain ⟨q, hq, hxq⟩ := exists_mem_zeroLocus_minimalPrimes x
    have hne : q ≠ q₀ := by
      rintro rfl
      exact hx hxq
    exact Set.mem_biUnion ⟨hq, hne⟩ hxq
  · intro hx hx₀
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
    exact hq.2 (huniq q q₀ hq.1 hq₀ x.asIdeal x.isPrime
      (SetLike.coe_subset_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hxq))
      (SetLike.coe_subset_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hx₀)))

theorem isClopen_zeroLocus_of_mem_minimalPrimes [IsNoetherianRing R]
    (huniq : ∀ q₁ q₂ : Ideal R, q₁ ∈ minimalPrimes R → q₂ ∈ minimalPrimes R →
      ∀ p : Ideal R, p.IsPrime → q₁ ≤ p → q₂ ≤ p → q₁ = q₂)
    {q₀ : Ideal R} (hq₀ : q₀ ∈ minimalPrimes R) :
    IsClopen (PrimeSpectrum.zeroLocus (q₀ : Set R)) := by
  refine ⟨PrimeSpectrum.isClosed_zeroLocus _, ?_⟩
  rw [← isClosed_compl_iff, compl_zeroLocus_eq_biUnion huniq hq₀]
  exact Set.Finite.isClosed_biUnion
    (Set.Finite.subset (minimalPrimes.finite_of_isNoetherianRing R) Set.sdiff_subset)
    (fun q _ => PrimeSpectrum.isClosed_zeroLocus _)

theorem exists_isClopen_isPreirreducible_mem_of_forall_isDomain_localizationAtPrime
    [IsNoetherianRing R]
    (hstalk : ∀ (p : Ideal R) [p.IsPrime], IsDomain (Localization.AtPrime p))
    (x : PrimeSpectrum R) :
    ∃ s : Set (PrimeSpectrum R), IsClopen s ∧ x ∈ s ∧ IsPreirreducible s := by
  have huniq : ∀ q₁ q₂ : Ideal R, q₁ ∈ minimalPrimes R → q₂ ∈ minimalPrimes R →
      ∀ p : Ideal R, p.IsPrime → q₁ ≤ p → q₂ ≤ p → q₁ = q₂ := by
    intro q₁ q₂ h₁ h₂ p hp hle₁ hle₂
    have := hp
    exact eq_of_mem_minimalPrimes_of_le_of_isDomain_localizationAtPrime (hstalk p) h₁ h₂ hle₁ hle₂
  obtain ⟨q₀, hq₀, hxq₀⟩ := exists_mem_zeroLocus_minimalPrimes x
  refine ⟨PrimeSpectrum.zeroLocus (q₀ : Set R), isClopen_zeroLocus_of_mem_minimalPrimes huniq hq₀,
    hxq₀, ?_⟩
  have hq₀p : q₀.IsPrime := hq₀.1.1
  have hirr : IsIrreducible (PrimeSpectrum.zeroLocus (q₀ : Set R)) := by
    rw [PrimeSpectrum.isIrreducible_zeroLocus_iff]
    rwa [hq₀p.radical]
  exact hirr.2

end Ring

section SchemeTransport

theorem isDomain_localizationAtPrime_of_isLocalization {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization p.primeCompl S] [IsDomain S] :
    IsDomain (Localization.AtPrime p) :=
  MulEquiv.isDomain S
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) S).toRingEquiv.toMulEquiv

theorem exists_primeIdealOf_eq {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) :
    ∃ y : ↥U, hU.primeIdealOf y = p := by
  let p' : Spec Γ(X, U) := p
  refine ⟨hU.isoSpec.inv p', ?_⟩
  exact (Scheme.Hom.comp_apply hU.isoSpec.inv hU.isoSpec.hom p').symm.trans
    (congrArg (fun k : Spec Γ(X, U) ⟶ Spec Γ(X, U) => k p') hU.isoSpec.inv_hom_id)

theorem exists_isOpen_mem_isPreirreducible_of_forall_isDomain_stalk
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (hstalk : ∀ x : ↥X, IsDomain (X.presheaf.stalk x)) (x : ↥X) :
    ∃ s : Set ↥X, IsOpen s ∧ x ∈ s ∧ IsPreirreducible s := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := x) trivial
  have hnoeth : IsNoetherianRing Γ(X, U) :=
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hloc : ∀ (p : Ideal Γ(X, U)) [p.IsPrime], IsDomain (Localization.AtPrime p) := by
    intro p hp
    obtain ⟨y, hy⟩ := exists_primeIdealOf_eq hU ⟨p, hp⟩
    have hL := hU.isLocalization_stalk y
    have hD := hstalk y.1
    have hdom : IsDomain (Localization.AtPrime (hU.primeIdealOf y).asIdeal) :=
      isDomain_localizationAtPrime_of_isLocalization
        (hU.primeIdealOf y).asIdeal (X.presheaf.stalk y.1)
    rw [hy] at hdom
    exact hdom
  obtain ⟨s, hsclopen, hsmem, hspre⟩ :=
    exists_isClopen_isPreirreducible_mem_of_forall_isDomain_localizationAtPrime
      hloc (hU.primeIdealOf ⟨x, hxU⟩)
  refine ⟨⇑hU.fromSpec '' s, ?_, ?_, ?_⟩
  · exact (Scheme.Hom.isOpenEmbedding hU.fromSpec).isOpenMap _ hsclopen.isOpen
  · exact ⟨hU.primeIdealOf ⟨x, hxU⟩, hsmem, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩
  · exact hspre.image _ (Scheme.Hom.continuous hU.fromSpec).continuousOn

theorem isPreirreducible_connectedComponent_of_forall_isDomain_stalk
    (T : Scheme.{u}) [IsLocallyNoetherian T]
    (hstalk : ∀ x : ↥T, IsDomain (T.presheaf.stalk x)) (x : ↥T) :
    IsPreirreducible (connectedComponent x) :=
  isPreirreducible_connectedComponent_of_forall_isPreirreducible_nhd
    (exists_isOpen_mem_isPreirreducible_of_forall_isDomain_stalk T hstalk) x

end SchemeTransport

end N3da397ad0

end isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
end AlgebraicCurves.Geometry.Schemes.Proofs

namespace AlgebraicGeometry

universe u
open CategoryTheory
open AlgebraicCurves.Geometry.Schemes.Proofs in
open isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk in
theorem isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
    (X : Scheme.{u}) [IsLocallyNoetherian X] [ConnectedSpace X]
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) : IsIntegral X := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hpre : IsPreirreducible (Set.univ : Set X) := by
    rw [← PreconnectedSpace.connectedComponent_eq_univ x]
    exact N3da397ad0.isPreirreducible_connectedComponent_of_forall_isDomain_stalk X h x
  have : IrreducibleSpace X := { isPreirreducible_univ := hpre, toNonempty := ⟨x⟩ }
  have : IsReduced X := @isReduced_of_isReduced_stalk X fun y => inferInstance
  exact (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry
end ProofImplementation

end Src_DotTwoNeronPort197

section Src_DotTwoNeronPort300

section

noncomputable section

universe u

namespace AffineDilatation

variable {A : Type u} [CommRing A]

def gen (I : Ideal A) (a : A) : Set (Localization.Away a) :=
  (fun g : A => IsLocalization.mk' (Localization.Away a) g
    (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)) '' (I : Set A)

def subalgebra (I : Ideal A) (a : A) : Subalgebra A (Localization.Away a) :=
  Algebra.adjoin A (gen I a)

abbrev Ring (I : Ideal A) (a : A) : Type u :=
  ↥(subalgebra I a)

def divElem (I : Ideal A) (a : A) (g : A) (hg : g ∈ I) : Ring I a :=
  ⟨IsLocalization.mk' (Localization.Away a) g (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a),
    Algebra.subset_adjoin ⟨g, hg, rfl⟩⟩

@[simp]
theorem coe_divElem (I : Ideal A) (a : A) (g : A) (hg : g ∈ I) :
    ((divElem I a g hg : Ring I a) : Localization.Away a) =
      IsLocalization.mk' (Localization.Away a) g
        (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a) :=
  rfl

theorem coe_algebraMap (I : Ideal A) (a : A) (g : A) :
    ((algebraMap A (Ring I a) g : Ring I a) : Localization.Away a) =
      algebraMap A (Localization.Away a) g :=
  rfl

theorem algebraMap_mul_divElem (I : Ideal A) (a : A) (g : A) (hg : g ∈ I) :
    algebraMap A (Ring I a) a * divElem I a g hg = algebraMap A (Ring I a) g := by
  apply Subtype.ext
  change algebraMap A (Localization.Away a) a *
      IsLocalization.mk' (Localization.Away a) g
        (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a) =
    algebraMap A (Localization.Away a) g
  rw [mul_comm]
  exact IsLocalization.mk'_spec (Localization.Away a) g
    (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)

theorem mem_gen_iff (I : Ideal A) (a : A) (x : Localization.Away a) :
    x ∈ gen I a ↔ ∃ g ∈ I, IsLocalization.mk' (Localization.Away a) g
      (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a) = x :=
  Iff.rfl

theorem subalgebra_eq_adjoin (I : Ideal A) (a : A) :
    subalgebra I a = Algebra.adjoin A (gen I a) :=
  rfl

theorem gen_subset (I : Ideal A) (a : A) :
    gen I a ⊆ (subalgebra I a : Set (Localization.Away a)) :=
  Algebra.subset_adjoin

theorem divElem_mem (I : Ideal A) (a : A) (g : A) (hg : g ∈ I) :
    ((divElem I a g hg : Ring I a) : Localization.Away a) ∈ gen I a :=
  ⟨g, hg, rfl⟩

end AffineDilatation

end

end

section

namespace AbelianVarieties
open AffineDilatation
namespace NOSProofs
namespace AffineDilatationRegularity
universe u

namespace AffineDilatation
namespace BasicProps

open scoped nonZeroDivisors

variable {A : Type u} [CommRing A]

theorem isSMulRegular (I : Ideal A) (a : A) : IsSMulRegular (Ring I a) a := by
  intro x y hxy
  apply Subtype.ext
  have h : algebraMap A (Localization.Away a) a * (x : Localization.Away a) =
      algebraMap A (Localization.Away a) a * (y : Localization.Away a) := by
    have := congrArg (fun z : Ring I a => (z : Localization.Away a)) hxy
    simpa only [Algebra.smul_def, Subalgebra.coe_mul,
      AffineDilatation.coe_algebraMap] using this
  exact (IsLocalization.Away.algebraMap_isUnit a).mul_left_cancel h

theorem algebraMap_mem_nonZeroDivisors (I : Ideal A) (a : A) :
    algebraMap A (Ring I a) a ∈ (Ring I a)⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  refine isSMulRegular I a (?_ : a • x = a • (0 : Ring I a))
  rw [Algebra.smul_def, Algebra.smul_def, mul_zero, mul_comm]
  exact hx

theorem map_eq_span (I : Ideal A) (a : A) (ha : a ∈ I) :
    I.map (algebraMap A (Ring I a)) = Ideal.span {algebraMap A (Ring I a) a} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨divElem I a g hg, by rw [mul_comm, algebraMap_mul_divElem]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ha

end AffineDilatation.BasicProps

end AffineDilatationRegularity
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.AffineDilatationRegularity
universe u
theorem AffineDilatation.isSMulRegular_and_map_eq_span_singleton
    {A : Type u} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I) :
    IsSMulRegular (AffineDilatation.Ring I a) a ∧
      I.map (algebraMap A (AffineDilatation.Ring I a)) =
        Ideal.span {algebraMap A (AffineDilatation.Ring I a) a} :=
  ⟨AffineDilatation.BasicProps.isSMulRegular I a, AffineDilatation.BasicProps.map_eq_span I a ha⟩
end
end

section

namespace AbelianVarieties
open AffineDilatation
namespace NOSProofs
namespace AffineDilatationFiniteType
universe u v

namespace AffineDilatation
namespace FiniteTypeProof

variable {A : Type v} [CommRing A]

theorem fg_of_fg (I : Ideal A) (a : A) (hI : I.FG) : (subalgebra I a).FG := by
  classical
  obtain ⟨T, hT⟩ := hI
  let aa : Submonoid.powers a := ⟨a, Submonoid.mem_powers a⟩
  let f : A → Localization.Away a := fun g => IsLocalization.mk' (Localization.Away a) g aa
  refine ⟨T.image f, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact gen_subset I a ⟨g, hT ▸ Ideal.subset_span hg, rfl⟩
  · apply Algebra.adjoin_le
    rintro x ⟨g, hg, rfl⟩
    have hg' : g ∈ Ideal.span (T : Set A) := hT ▸ hg
    clear hg
    change f g ∈ Algebra.adjoin A (↑(T.image f) : Set (Localization.Away a))
    have hu : ∀ g : A, f g = algebraMap A (Localization.Away a) g * f 1 := fun g =>
      IsLocalization.mk'_eq_mul_mk'_one g aa
    rw [hu]
    induction hg' using Submodule.span_induction with
    | mem t ht =>
        rw [← hu]
        exact Algebra.subset_adjoin (by rw [Finset.coe_image]; exact ⟨t, ht, rfl⟩)
    | zero => rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx =>
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx

theorem finiteType (I : Ideal A) (a : A) (hI : I.FG) : Algebra.FiniteType A (Ring I a) :=
  (Subalgebra.fg_iff_finiteType _).mp (fg_of_fg I a hI)

end AffineDilatation.FiniteTypeProof

end AffineDilatationFiniteType
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.AffineDilatationFiniteType
universe u v
theorem AffineDilatation.finiteType_of_fg
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (I : Ideal A) (a : A) (hI : I.FG) :
    Algebra.FiniteType R (AffineDilatation.Ring I a) :=
  Algebra.FiniteType.trans (S := A) inferInstance
    (AffineDilatation.FiniteTypeProof.finiteType I a hI)
end
end

section

namespace AbelianVarieties
open AffineDilatation
namespace NOSProofs
namespace AffineDilatationFractions
universe u

namespace AffineDilatation
namespace PowDescription

variable {A : Type u} [CommRing A]

def den (a : A) (n : ℕ) : Submonoid.powers a := ⟨a ^ n, n, rfl⟩

@[local simp] theorem coe_den (a : A) (n : ℕ) : ((den a n : Submonoid.powers a) : A) = a ^ n := rfl

theorem den_add (a : A) (m n : ℕ) : den a (m + n) = den a m * den a n :=
  Subtype.ext (pow_add a m n)

theorem den_zero (a : A) : den a 0 = 1 := Subtype.ext (pow_zero a)

theorem den_one (a : A) : den a 1 = ⟨a, Submonoid.mem_powers a⟩ := Subtype.ext (pow_one a)

noncomputable def frac (a : A) (n : ℕ) (g : A) : Localization.Away a :=
  IsLocalization.mk' (Localization.Away a) g (den a n)

theorem frac_zero_right (a : A) (g : A) : frac a 0 g = algebraMap A (Localization.Away a) g := by
  rw [frac, den_zero, IsLocalization.mk'_one]

theorem frac_eq_mul (a : A) (n : ℕ) (g : A) :
    frac a n g = algebraMap A (Localization.Away a) g * frac a n 1 :=
  IsLocalization.mk'_eq_mul_mk'_one g (den a n)

theorem frac_add_num (a : A) (n : ℕ) (g h : A) :
    frac a n (g + h) = frac a n g + frac a n h := by
  rw [frac_eq_mul, map_add, add_mul, ← frac_eq_mul, ← frac_eq_mul]

theorem frac_add (a : A) (m n : ℕ) (g h : A) :
    frac a m g + frac a n h = frac a (m + n) (g * a ^ n + h * a ^ m) := by
  rw [frac, frac, frac, ← IsLocalization.mk'_add, den_add]
  rfl

theorem frac_mul (a : A) (m n : ℕ) (g h : A) :
    frac a m g * frac a n h = frac a (m + n) (g * h) := by
  rw [frac, frac, frac, ← IsLocalization.mk'_mul, den_add]

theorem frac_mem_of_mem_pow (I : Ideal A) (a : A) :
    ∀ (n : ℕ) (g : A), g ∈ I ^ n → frac a n g ∈ subalgebra I a := by
  intro n
  induction n with
  | zero =>
      intro g _
      rw [frac_zero_right]
      exact Subalgebra.algebraMap_mem _ g
  | succ n ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro x hx y hy
        rw [← frac_mul]
        refine Subalgebra.mul_mem _ (ih x hx) ?_
        rw [frac, den_one]
        exact gen_subset I a ⟨y, hy, rfl⟩
      · intro x y hx hy
        rw [frac_add_num]
        exact Subalgebra.add_mem _ hx hy

theorem exists_pow_of_mem (I : Ideal A) (a : A) (ha : a ∈ I) (x : Localization.Away a)
    (hx : x ∈ subalgebra I a) : ∃ n : ℕ, ∃ g ∈ I ^ n, frac a n g = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      refine ⟨1, g, by simpa only [pow_one, SetLike.mem_coe] using hg, ?_⟩
      rw [frac, den_one]
  | algebraMap r =>
      exact ⟨0, r, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top,
        frac_zero_right a r⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨m, g, hg, rfl⟩ := ihx
      obtain ⟨n, h, hh, rfl⟩ := ihy
      refine ⟨m + n, g * a ^ n + h * a ^ m, ?_, (frac_add a m n g h).symm⟩
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_add]; exact Ideal.mul_mem_mul hg (Ideal.pow_mem_pow ha n)
      · rw [add_comm, pow_add]; exact Ideal.mul_mem_mul hh (Ideal.pow_mem_pow ha m)
  | mul x y _ _ ihx ihy =>
      obtain ⟨m, g, hg, rfl⟩ := ihx
      obtain ⟨n, h, hh, rfl⟩ := ihy
      refine ⟨m + n, g * h, ?_, (frac_mul a m n g h).symm⟩
      rw [pow_add]; exact Ideal.mul_mem_mul hg hh

end AffineDilatation.PowDescription

end AffineDilatationFractions
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.AffineDilatationFractions
universe u
theorem AffineDilatation.mem_subalgebra_iff_exists_mem_pow
    {A : Type u} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I) (x : Localization.Away a) :
    x ∈ AffineDilatation.subalgebra I a ↔
      ∃ (n : ℕ) (g : A), g ∈ I ^ n ∧
        IsLocalization.mk' (Localization.Away a) g (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) = x :=
  ⟨fun hx => by
    obtain ⟨n, g, hg, hgx⟩ := AffineDilatation.PowDescription.exists_pow_of_mem I a ha x hx
    exact ⟨n, g, hg, hgx⟩,
   fun ⟨n, g, hg, hx⟩ => hx ▸ AffineDilatation.PowDescription.frac_mem_of_mem_pow I a n g hg⟩
end
end

end Src_DotTwoNeronPort300

section Src_DotTwoTamePort012

namespace ValuationTheory

noncomputable section

universe u v w

namespace DiscreteValuationField
namespace ResidueField

variable {R : Type u} {S : Type v} {T : Type w}

section LocalRing

variable [CommRing R] [IsLocalRing R]

theorem residue_eq_residue_iff_sub_mem_maximalIdeal (x y : R) :
    IsLocalRing.residue R x = IsLocalRing.residue R y ↔
      x - y ∈ IsLocalRing.maximalIdeal R := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]

theorem residue_sub_eq_zero_iff (x y : R) :
    IsLocalRing.residue R (x - y) = 0 ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y := by
  rw [IsLocalRing.residue_eq_zero_iff,
    residue_eq_residue_iff_sub_mem_maximalIdeal]

end LocalRing

section FieldLift

variable [CommRing R] [IsLocalRing R] [Field S]
variable (f : R →+* S) [IsLocalHom f]

theorem lift_eq_of_comp_residue_eq
    (g : IsLocalRing.ResidueField R →+* S)
    (hg : g.comp (IsLocalRing.residue R) = f) :
    g = IsLocalRing.ResidueField.lift f := by
  ext x
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  have hr := congr_arg (fun h : R →+* S => h r) hg
  simpa only [RingHom.comp_apply, IsLocalRing.ResidueField.lift_residue_apply] using hr

end FieldLift

section LocalHom

variable [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable (f : R →+* S) [IsLocalHom f]

theorem comap_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal S).comap f = IsLocalRing.maximalIdeal R :=
  IsLocalRing.maximalIdeal_comap f

theorem map_injective :
    Function.Injective (IsLocalRing.ResidueField.map f) := by
  intro x y hxy
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
  rw [IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.map_residue] at hxy
  rw [residue_eq_residue_iff_sub_mem_maximalIdeal]
  have hsubS : f (r - s) ∈ IsLocalRing.maximalIdeal S := by
    rw [map_sub]
    exact
      (residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := S) (f r) (f s)).1 hxy
  have hpre : r - s ∈ (IsLocalRing.maximalIdeal S).comap f := hsubS
  rwa [comap_maximalIdeal_eq f] at hpre

theorem map_eq_zero_iff (x : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map f x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    exact map_injective f (hx.trans (map_zero _).symm)
  · intro hx
    rw [hx, map_zero]

theorem map_eq_map_iff (x y : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map f x = IsLocalRing.ResidueField.map f y ↔
      x = y := by
  constructor
  · intro hxy
    exact map_injective f hxy
  · intro h
    rw [h]

noncomputable def ringEquivOfSurjective
    (hsurj : Function.Surjective (IsLocalRing.ResidueField.map f)) :
    IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
  RingEquiv.ofBijective (IsLocalRing.ResidueField.map f)
    ⟨map_injective f, hsurj⟩

@[simp]
theorem ringEquivOfSurjective_apply
    (hsurj : Function.Surjective (IsLocalRing.ResidueField.map f))
    (x : IsLocalRing.ResidueField R) :
    ringEquivOfSurjective f hsurj x =
      IsLocalRing.ResidueField.map f x :=
  rfl

theorem residue_map_eq_zero_iff (x : R) :
    IsLocalRing.residue S (f x) = 0 ↔ IsLocalRing.residue R x = 0 := by
  rw [← IsLocalRing.ResidueField.map_residue f x]
  exact map_eq_zero_iff f (IsLocalRing.residue R x)

theorem residue_map_eq_iff (x y : R) :
    IsLocalRing.residue S (f x) = IsLocalRing.residue S (f y) ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y := by
  simpa only [IsLocalRing.ResidueField.map_residue f] using
    map_eq_map_iff f (IsLocalRing.residue R x) (IsLocalRing.residue R y)

theorem map_residue_eq_residue_iff_sub_mem_maximalIdeal (x : R) (y : S) :
    IsLocalRing.ResidueField.map f (IsLocalRing.residue R x) =
        IsLocalRing.residue S y ↔
      f x - y ∈ IsLocalRing.maximalIdeal S := by
  simpa only [IsLocalRing.ResidueField.map_residue f x] using
    residue_eq_residue_iff_sub_mem_maximalIdeal (R := S) (f x) y

theorem residue_eq_map_residue_iff_sub_mem_maximalIdeal (y : S) (x : R) :
    IsLocalRing.residue S y =
        IsLocalRing.ResidueField.map f (IsLocalRing.residue R x) ↔
      y - f x ∈ IsLocalRing.maximalIdeal S := by
  simpa only [IsLocalRing.ResidueField.map_residue f x] using
    residue_eq_residue_iff_sub_mem_maximalIdeal (R := S) y (f x)

end LocalHom

section Algebra

variable [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]

theorem algebraMap_eq_map_algebraMap :
    algebraMap (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField S) =
      IsLocalRing.ResidueField.map (algebraMap R S) := by
  ext x
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  rw [IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.algebraMap_residue]

theorem map_algebraMap_injective :
    Function.Injective
      (IsLocalRing.ResidueField.map (algebraMap R S)) :=
  map_injective (algebraMap R S)

theorem map_algebraMap_eq_zero_iff (x : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map (algebraMap R S) x = 0 ↔ x = 0 :=
  map_eq_zero_iff (algebraMap R S) x

theorem residue_algebraMap_eq_zero_iff (x : R) :
    IsLocalRing.residue S (algebraMap R S x) = 0 ↔
      IsLocalRing.residue R x = 0 :=
  residue_map_eq_zero_iff (algebraMap R S) x

theorem residue_algebraMap_eq_iff (x y : R) :
    IsLocalRing.residue S (algebraMap R S x) =
        IsLocalRing.residue S (algebraMap R S y) ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y :=
  residue_map_eq_iff (algebraMap R S) x y

theorem algebraMap_residue_eq_residue_iff_sub_mem_maximalIdeal
    (x : R) (y : S) :
    algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)
        (IsLocalRing.residue R x) = IsLocalRing.residue S y ↔
      algebraMap R S x - y ∈ IsLocalRing.maximalIdeal S := by
  rw [algebraMap_eq_map_algebraMap]
  exact map_residue_eq_residue_iff_sub_mem_maximalIdeal (algebraMap R S) x y

end Algebra

section AlgEquiv

variable [CommRing T] [IsLocalRing T]
variable [CommRing R] [IsLocalRing R] [Algebra T R]
variable [CommRing S] [IsLocalRing S] [Algebra T S]
variable [IsLocalHom (algebraMap T R)] [IsLocalHom (algebraMap T S)]

noncomputable def algEquivOfAlgEquiv
    (e : R ≃ₐ[T] S) :
    IsLocalRing.ResidueField R ≃ₐ[IsLocalRing.ResidueField T]
      IsLocalRing.ResidueField S := by
  letI : IsLocalHom (e.toRingEquiv : R →+* S) :=
    IsLocalHom.of_surjective (e.toRingEquiv : R →+* S) e.surjective
  letI : IsLocalHom (e.symm.toRingEquiv : S →+* R) :=
    IsLocalHom.of_surjective (e.symm.toRingEquiv : S →+* R) e.symm.surjective
  exact
    { IsLocalRing.ResidueField.mapEquiv e.toRingEquiv with
      commutes' := by
        intro x
        obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective x
        change IsLocalRing.residue S (e (algebraMap T R t)) =
          IsLocalRing.residue S (algebraMap T S t)
        exact congrArg (IsLocalRing.residue S) (e.commutes t) }

@[simp]
theorem algEquivOfAlgEquiv_apply
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField R) :
    algEquivOfAlgEquiv e x =
      IsLocalRing.ResidueField.map e.toRingEquiv x :=
  rfl

theorem algEquivOfAlgEquiv_apply_eq_mapEquiv
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField R) :
    algEquivOfAlgEquiv e x =
      IsLocalRing.ResidueField.mapEquiv e.toRingEquiv x :=
  rfl

theorem algEquivOfAlgEquiv_symm_apply_eq_mapEquiv
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField S) :
    (algEquivOfAlgEquiv e).symm x =
      IsLocalRing.ResidueField.mapEquiv e.symm.toRingEquiv x :=
  rfl

@[simp]
theorem algEquivOfAlgEquiv_apply_residue
    (e : R ≃ₐ[T] S) (x : R) :
    algEquivOfAlgEquiv e (IsLocalRing.residue R x) =
      IsLocalRing.residue S (e x) := by
  let : IsLocalHom (e.toRingEquiv : R →+* S) :=
    IsLocalHom.of_surjective (e.toRingEquiv : R →+* S) e.surjective
  change IsLocalRing.ResidueField.map e.toRingEquiv
      (IsLocalRing.residue R x) = IsLocalRing.residue S (e x)
  rfl

@[simp]
theorem algEquivOfAlgEquiv_symm_apply_residue
    (e : R ≃ₐ[T] S) (x : S) :
    (algEquivOfAlgEquiv e).symm (IsLocalRing.residue S x) =
      IsLocalRing.residue R (e.symm x) := by
  let : IsLocalHom (e.symm.toRingEquiv : S →+* R) :=
    IsLocalHom.of_surjective (e.symm.toRingEquiv : S →+* R) e.symm.surjective
  rw [algEquivOfAlgEquiv_symm_apply_eq_mapEquiv]
  change IsLocalRing.ResidueField.map e.symm.toRingEquiv
      (IsLocalRing.residue S x) = IsLocalRing.residue R (e.symm x)
  rfl

@[simp]
theorem algEquivOfAlgEquiv_symm
    (e : R ≃ₐ[T] S) :
    (algEquivOfAlgEquiv e).symm = algEquivOfAlgEquiv e.symm := by
  ext x
  rfl

@[simp]
theorem algEquivOfAlgEquiv_refl :
    algEquivOfAlgEquiv (AlgEquiv.refl : R ≃ₐ[T] R) =
      (AlgEquiv.refl :
        IsLocalRing.ResidueField R ≃ₐ[IsLocalRing.ResidueField T]
          IsLocalRing.ResidueField R) := by
  ext x
  exact IsLocalRing.ResidueField.map_id_apply x

@[simp]
theorem algEquivOfAlgEquiv_trans
    {U : Type*} [CommRing U] [IsLocalRing U] [Algebra T U]
    [IsLocalHom (algebraMap T U)]
    (eRS : R ≃ₐ[T] S) (eSU : S ≃ₐ[T] U) :
    (algEquivOfAlgEquiv eRS).trans (algEquivOfAlgEquiv eSU) =
      algEquivOfAlgEquiv (eRS.trans eSU) := by
  ext x
  rw [algEquivOfAlgEquiv]
  exact congr_arg (fun f => f x)
    (IsLocalRing.ResidueField.mapEquiv_trans
      eRS.toRingEquiv eSU.toRingEquiv).symm

end AlgEquiv

end ResidueField
end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort012

section Src_DotTwoTamePort048

namespace ValuationTheory

noncomputable section

namespace DiscreteValuationField

variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]

theorem isAdicComplete_of_linearEquiv
    (I : Ideal R) (e : M ≃ₗ[R] N) [IsAdicComplete I M] :
    IsAdicComplete I N := by
  refine AdicCompletion.of_bijective_iff.mp ?_
  constructor
  · intro x y hxy
    have hpre :
        e.symm x = e.symm y := by
      apply (AdicCompletion.of_bijective I M).1
      apply (AdicCompletion.congr I e).injective
      simpa [AdicCompletion.congr_apply, AdicCompletion.map_of] using hxy
    exact e.symm.injective hpre
  · intro y
    obtain ⟨m, hm⟩ :=
      (AdicCompletion.of_bijective I M).2
        ((AdicCompletion.congr I e).symm y)
    refine ⟨e m, ?_⟩
    calc
      AdicCompletion.of I N (e m) =
          AdicCompletion.congr I e (AdicCompletion.of I M m) := by
        simp [AdicCompletion.congr_apply, AdicCompletion.map_of]
      _ = AdicCompletion.congr I e
          ((AdicCompletion.congr I e).symm y) := by
        rw [hm]
      _ = y := (AdicCompletion.congr I e).apply_symm_apply y

theorem mem_map_algebraMap_pow_iff_mem_pow_smul_top
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    (n : ℕ) {x : S} :
    x ∈ (I.map (algebraMap R S)) ^ n ↔
      x ∈ I ^ n • (⊤ : Submodule R S) := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow]
  rfl

theorem mem_map_algebraMap_pow_smul_top_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    (n : ℕ) {x : S} :
    x ∈ ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S S) ↔
      x ∈ I ^ n • (⊤ : Submodule R S) := by
  simpa only [smul_eq_mul, Ideal.mul_top] using
    (mem_map_algebraMap_pow_iff_mem_pow_smul_top
      (R := R) (S := S) I n (x := x))

theorem smodEq_map_algebraMap_pow_smul_top_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    {x y : S} (n : ℕ) :
    x ≡ y [SMOD ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S S)] ↔
      x ≡ y [SMOD (I ^ n • ⊤ : Submodule R S)] := by
  rw [SModEq.sub_mem, SModEq.sub_mem]
  exact mem_map_algebraMap_pow_smul_top_iff (I := I) n

theorem isPrecomplete_map_algebraMap_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R) :
    IsPrecomplete (I.map (algebraMap R S)) S ↔ IsPrecomplete I S := by
  constructor
  · intro h
    refine ⟨fun f hf => ?_⟩
    have hfS :
        ∀ {m n : ℕ}, m ≤ n →
          f m ≡ f n
            [SMOD ((I.map (algebraMap R S)) ^ m • ⊤ : Submodule S S)] := by
      intro m n hmn
      exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) m).mpr (hf hmn)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec h hfS
    refine ⟨L, fun n => ?_⟩
    exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) n).mp (hL n)
  · intro h
    refine ⟨fun f hf => ?_⟩
    have hfR :
        ∀ {m n : ℕ}, m ≤ n →
          f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R S)] := by
      intro m n hmn
      exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) m).mp (hf hmn)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec h hfR
    refine ⟨L, fun n => ?_⟩
    exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) n).mpr (hL n)

theorem isAdicComplete_map_algebraMap_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R) :
    IsAdicComplete (I.map (algebraMap R S)) S ↔ IsAdicComplete I S := by
  constructor
  · intro h
    exact
      { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mp h.toIsHausdorff
        toIsPrecomplete := (isPrecomplete_map_algebraMap_iff
          (R := R) (S := S) I).mp h.toIsPrecomplete }
  · intro h
    exact
      { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr h.toIsHausdorff
        toIsPrecomplete := (isPrecomplete_map_algebraMap_iff
          (R := R) (S := S) I).mpr h.toIsPrecomplete }

theorem isAdicComplete_map_ringEquiv
    {S : Type*} [CommRing S] (I : Ideal R) (e : R ≃+* S)
    [IsAdicComplete I R] :
    IsAdicComplete (I.map (e : R →+* S)) S := by
  let : Algebra R S := (e : R →+* S).toAlgebra
  let lin : R ≃ₗ[R] S :=
    { toFun := e
      invFun := e.symm
      left_inv := fun x => e.symm_apply_apply x
      right_inv := fun x => e.apply_symm_apply x
      map_add' := fun x y => e.map_add x y
      map_smul' := fun a x => by
        change e (a * x) = e a * e x
        exact e.map_mul a x }
  have hS : IsAdicComplete I S :=
    isAdicComplete_of_linearEquiv (I := I) lin
  simpa only [RingHom.algebraMap_toAlgebra] using
    (isAdicComplete_map_algebraMap_iff (R := R) (S := S) I).2 hS

theorem isHausdorff_pow_of_isHausdorff
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsHausdorff I M] :
    IsHausdorff (I ^ n) M := by
  refine ⟨fun x hx => IsHausdorff.haus
    (inferInstance : IsHausdorff I M) x ?_⟩
  intro k
  have hle : k ≤ n * k := by
    simpa using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hn)
  apply SModEq.mono (Submodule.pow_smul_top_le I M hle)
  simpa [pow_mul] using hx k

theorem isPrecomplete_pow_of_isPrecomplete
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsPrecomplete I M] :
    IsPrecomplete (I ^ n) M := by
  refine ⟨fun f hf => ?_⟩
  have hfI :
      ∀ {m k : ℕ}, m ≤ k →
        f m ≡ f k [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m k hmk
    have hle : m ≤ n * m := by
      simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
    apply SModEq.mono (Submodule.pow_smul_top_le I M hle)
    simpa [pow_mul] using hf hmk
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (I := I) (M := M)
      (inferInstance : IsPrecomplete I M) hfI
  refine ⟨L, fun m => ?_⟩
  have hmle : m ≤ n * m := by
    simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
  have hstep :
      f m ≡ f (n * m)
        [SMOD ((I ^ n) ^ m • ⊤ : Submodule R M)] :=
    hf hmle
  have hlimit :
      f (n * m) ≡ L
        [SMOD ((I ^ n) ^ m • ⊤ : Submodule R M)] := by
    simpa [pow_mul] using hL (n * m)
  exact hstep.trans hlimit

theorem isAdicComplete_pow_of_isAdicComplete
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsAdicComplete I M] :
    IsAdicComplete (I ^ n) M where
  toIsHausdorff := isHausdorff_pow_of_isHausdorff (M := M) I hn
  toIsPrecomplete := isPrecomplete_pow_of_isPrecomplete (M := M) I hn

theorem isHausdorff_of_isHausdorff_pow
    (I : Ideal R) {n : ℕ} (_hn : 0 < n)
    [IsHausdorff (I ^ n) M] :
    IsHausdorff I M := by
  refine ⟨fun x hx => IsHausdorff.haus
    (inferInstance : IsHausdorff (I ^ n) M) x ?_⟩
  intro k
  simpa [pow_mul] using hx (n * k)

theorem isPrecomplete_of_isPrecomplete_pow
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsPrecomplete (I ^ n) M] :
    IsPrecomplete I M := by
  refine ⟨fun f hf => ?_⟩
  have hsub :
      ∀ {a b : ℕ}, a ≤ b →
        f (n * a) ≡ f (n * b)
          [SMOD ((I ^ n) ^ a • ⊤ : Submodule R M)] := by
    intro a b hab
    have hle : n * a ≤ n * b := Nat.mul_le_mul_left n hab
    simpa [pow_mul] using hf hle
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (I := I ^ n) (M := M)
      (inferInstance : IsPrecomplete (I ^ n) M)
      (f := fun k => f (n * k)) hsub
  refine ⟨L, fun m => ?_⟩
  have hm : m ≤ n * m := by
    simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
  have hfm : f m ≡ f (n * m)
      [SMOD (I ^ m • ⊤ : Submodule R M)] :=
    hf hm
  have htail : f (n * m) ≡ L
      [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    apply SModEq.mono (Submodule.pow_smul_top_le I M hm)
    simpa [pow_mul] using hL m
  exact hfm.trans htail

theorem isAdicComplete_of_isAdicComplete_pow
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsAdicComplete (I ^ n) M] :
    IsAdicComplete I M where
  toIsHausdorff := isHausdorff_of_isHausdorff_pow (M := M) I hn
  toIsPrecomplete := isPrecomplete_of_isPrecomplete_pow (M := M) I hn

theorem isAdicComplete_of_le_of_pow_le
    (I J : Ideal R) {n : ℕ} (hn : 0 < n)
    (hIJ : I ≤ J) (hJI : J ^ n ≤ I)
    [IsAdicComplete I M] :
    IsAdicComplete J M := by
  have hpow : ∀ k : ℕ, J ^ (n * k) • (⊤ : Submodule R M) ≤
      I ^ k • (⊤ : Submodule R M) := by
    intro k
    simpa only [pow_mul] using
      Submodule.smul_mono (Ideal.pow_right_mono hJI k) le_rfl
  refine
    { toIsHausdorff := ?_
      toIsPrecomplete := ?_ }
  · refine ⟨fun x hx ↦ IsHausdorff.haus
      (inferInstance : IsHausdorff I M) x (fun k ↦ ?_)⟩
    exact SModEq.mono (hpow k) (hx (n * k))
  · refine ⟨fun f hf ↦ ?_⟩
    have hsubsequence :
        ∀ {a b : ℕ}, a ≤ b →
          f (n * a) ≡ f (n * b)
            [SMOD (I ^ a • ⊤ : Submodule R M)] := by
      intro a b hab
      exact SModEq.mono (hpow a) (hf (Nat.mul_le_mul_left n hab))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec
      (inferInstance : IsPrecomplete I M) hsubsequence
    refine ⟨L, fun k ↦ ?_⟩
    have hk : k ≤ n * k := by
      simpa [Nat.mul_comm] using
        Nat.mul_le_mul_right k (Nat.succ_le_of_lt hn)
    have htail : f (n * k) ≡ L
        [SMOD (J ^ k • ⊤ : Submodule R M)] :=
      SModEq.mono
        (Submodule.smul_mono (Ideal.pow_right_mono hIJ k) le_rfl)
        (hL k)
    exact (hf hk).trans htail

end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort048
