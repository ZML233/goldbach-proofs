import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sieves.Presieve
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.CategoryTheory.Reassoc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Util.WithWeakNamespace

section Src_DotTwoGroupLikePort05

section

open scoped TensorProduct

namespace HopfAlgebra

universe u v w

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Bialgebra R A]
    {B : Type w} [CommRing B] [Bialgebra R B]

noncomputable def coaction (π : A →ₐc[R] B) : A →ₐ[R] A ⊗[R] B :=
  (Algebra.TensorProduct.map (AlgHom.id R A) (π : A →ₐ[R] B)).comp (Bialgebra.comulAlgHom R A)

theorem coaction_apply (π : A →ₐc[R] B) (a : A) :
    coaction π a =
      Algebra.TensorProduct.map (AlgHom.id R A) (π : A →ₐ[R] B) (Coalgebra.comul (R := R) a) := rfl

noncomputable def hopfKer (π : A →ₐc[R] B) : Subalgebra R A :=
  AlgHom.equalizer (coaction π) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)

theorem mem_hopfKer_iff (π : A →ₐc[R] B) (a : A) :
    a ∈ hopfKer π ↔ coaction π a = a ⊗ₜ[R] 1 := Iff.rfl

theorem coaction_eq_of_mem (π : A →ₐc[R] B) {a : A} (h : a ∈ hopfKer π) :
    coaction π a = a ⊗ₜ[R] 1 := h

noncomputable def canAlgHom (π : A →ₐc[R] B) : A ⊗[R] A →ₐ[R] A ⊗[R] B :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) (coaction π)
    (fun _ _ => Commute.all _ _)

@[simp] theorem canAlgHom_tmul (π : A →ₐc[R] B) (a a' : A) :
    canAlgHom π (a ⊗ₜ[R] a') = (a ⊗ₜ[R] (1 : B)) * coaction π a' :=
  Algebra.TensorProduct.lift_tmul _ _ _ a a'

noncomputable def canMap (π : A →ₐc[R] B) : A ⊗[R] A →ₗ[R] A ⊗[R] B := (canAlgHom π).toLinearMap

theorem canMap_apply (π : A →ₐc[R] B) (z : A ⊗[R] A) : canMap π z = canAlgHom π z := rfl

@[simp] theorem canMap_tmul (π : A →ₐc[R] B) (a a' : A) :
    canMap π (a ⊗ₜ[R] a') = (a ⊗ₜ[R] (1 : B)) * coaction π a' :=
  canAlgHom_tmul π a a'

theorem canMap_mul_tmul (π : A →ₐc[R] B) (a a' : A) {h : A} (hh : h ∈ hopfKer π) :
    canMap π ((a * h) ⊗ₜ[R] a') = canMap π (a ⊗ₜ[R] (h * a')) := by
  rw [canMap_tmul, canMap_tmul, map_mul, coaction_eq_of_mem π hh, ← mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul,
    mul_one]

theorem canMap_tmul_one (π : A →ₐc[R] B) (a : A) : canMap π (a ⊗ₜ[R] 1) = a ⊗ₜ[R] 1 := by
  rw [canMap_tmul, map_one, mul_one]

theorem canMap_one_tmul (π : A →ₐc[R] B) (a : A) : canMap π (1 ⊗ₜ[R] a) = coaction π a := by
  rw [canMap_tmul, ← Algebra.TensorProduct.one_def, one_mul]

def balancingRelations (π : A →ₐc[R] B) : Set (A ⊗[R] A) :=
  {x | ∃ (a h a' : A), h ∈ hopfKer π ∧ x = (a * h) ⊗ₜ[R] a' - a ⊗ₜ[R] (h * a')}

theorem canMap_eq_zero_of_mem_span (π : A →ₐc[R] B) {z : A ⊗[R] A}
    (hz : z ∈ Submodule.span R (balancingRelations π)) : canMap π z = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, h, a', hh, rfl⟩ := hx
    rw [map_sub, canMap_mul_tmul π a a' hh, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

def IsHopfGalois (π : A →ₐc[R] B) : Prop :=
  Function.Surjective (canMap π) ∧ ∀ z, canMap π z = 0 → z ∈ Submodule.span R (balancingRelations π)

end HopfAlgebra

end

section

open scoped TensorProduct
open Coalgebra

universe u v w

namespace HopfAlgebra
namespace HopfKerHopf

section AntiCoalgebra

open WithConv

noncomputable section

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [Semiring A] [HopfAlgebra R A]

theorem toConv_includeLeft_comp_antipode_mul_toConv_includeLeft :
    toConv ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap ∘ₗ antipode R)
        * toConv (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap
      = (1 : WithConv (A →ₗ[R] A ⊗[R] A)) := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
    LinearMap.comp_apply, Algebra.linearMap_apply]
  rw [← (ℛ R a).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [Algebra.TensorProduct.algebraMap_apply, ← sum_antipode_mul_eq_algebraMap_counit (ℛ R a)]
  exact (TensorProduct.sum_tmul _ _ _).symm

theorem toConv_includeRight_comp_antipode_mul_toConv_includeRight :
    toConv ((Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap ∘ₗ antipode R)
        * toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap
      = (1 : WithConv (A →ₗ[R] A ⊗[R] A)) := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
    LinearMap.comp_apply, Algebra.linearMap_apply]
  rw [← (ℛ R a).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Algebra.TensorProduct.algebraMap_apply', ← sum_antipode_mul_eq_algebraMap_counit (ℛ R a)]
  exact (TensorProduct.tmul_sum _ _ _).symm

theorem toConv_includeLeft_mul_toConv_includeRight :
    toConv (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap
        * toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap
      = toConv (comul : A →ₗ[R] A ⊗[R] A) := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, LinearMap.comp_apply]
  rw [← (ℛ R a).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem toConv_includeRight_comp_antipode_mul_toConv_includeLeft_comp_antipode :
    toConv ((Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap ∘ₗ antipode R)
        * toConv
            ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap ∘ₗ antipode R)
      = toConv ((TensorProduct.comm R A A).toLinearMap
          ∘ₗ TensorProduct.map (antipode R) (antipode R) ∘ₗ comul) := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, LinearMap.comp_apply]
  rw [← (ℛ R a).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]

theorem toConv_comm_map_antipode_comul_mul_toConv_comul :
    toConv ((TensorProduct.comm R A A).toLinearMap
          ∘ₗ TensorProduct.map (antipode R) (antipode R) ∘ₗ comul)
        * toConv (comul : A →ₗ[R] A ⊗[R] A)
      = (1 : WithConv (A →ₗ[R] A ⊗[R] A)) := by
  rw [← toConv_includeRight_comp_antipode_mul_toConv_includeLeft_comp_antipode,
    ← toConv_includeLeft_mul_toConv_includeRight, mul_assoc,
    ← mul_assoc (toConv
      ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap ∘ₗ antipode R)),
    toConv_includeLeft_comp_antipode_mul_toConv_includeLeft, one_mul]
  exact toConv_includeRight_comp_antipode_mul_toConv_includeRight

theorem toConv_comul_mul_toConv_comul_comp_antipode :
    toConv (comul : A →ₗ[R] A ⊗[R] A)
        * toConv (comul ∘ₗ antipode R : A →ₗ[R] A ⊗[R] A)
      = (1 : WithConv (A →ₗ[R] A ⊗[R] A)) := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  simp only [LinearMap.convMul_def, LinearMap.convOne_def, WithConv.ofConv_toConv,
    LinearMap.comp_apply, Algebra.linearMap_apply]
  rw [← (ℛ R a).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    ← Bialgebra.comul_mul]
  rw [show ∑ i ∈ (ℛ R a).index,
        comul (R := R) ((ℛ R a).left i * antipode R ((ℛ R a).right i))
      = comul (R := R) (∑ i ∈ (ℛ R a).index, (ℛ R a).left i * antipode R ((ℛ R a).right i)) from
      (map_sum _ _ _).symm,
    sum_mul_antipode_eq_algebraMap_counit (ℛ R a), Bialgebra.comul_algebraMap]

theorem comul_comp_antipode :
    comul ∘ₗ antipode R
      = (TensorProduct.comm R A A).toLinearMap
          ∘ₗ TensorProduct.map (antipode R) (antipode R) ∘ₗ comul :=
  (WithConv.toConv_injective
    (left_inv_eq_right_inv
      (toConv_comm_map_antipode_comul_mul_toConv_comul (R := R) (A := A))
      (toConv_comul_mul_toConv_comul_comp_antipode (R := R) (A := A)))).symm

theorem comul_antipode (a : A) :
    comul (antipode R a)
      = TensorProduct.comm R A A
          (TensorProduct.map (antipode R) (antipode R) (comul a)) := by
  have h := LinearMap.congr_fun (comul_comp_antipode (R := R) (A := A)) a
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h

theorem comul_antipode_eq_sum {a : A} {ι : Type*} (𝓡 : Coalgebra.Repr R a ι) :
    comul (antipode R a)
      = ∑ i ∈ 𝓡.index, antipode R (𝓡.right i) ⊗ₜ[R] antipode R (𝓡.left i) := by
  rw [comul_antipode a, ← 𝓡.eq]
  simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul]

end

end AntiCoalgebra

section MapAntipode

open WithConv

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [HopfAlgebra R A]
variable {B : Type w} [CommRing B] [HopfAlgebra R B]

noncomputable def reprMap (π : A →ₐc[R] B) {a : A} {ι : Type*} (𝓡 : Coalgebra.Repr R a ι) :
    Coalgebra.Repr R (π a) ι where
  index := 𝓡.index
  left := fun i => π (𝓡.left i)
  right := fun i => π (𝓡.right i)
  eq := by
    rw [← CoalgHomClass.map_comp_comul_apply, ← 𝓡.eq, map_sum]
    simp only [TensorProduct.map_tmul]
    rfl

theorem map_antipode (π : A →ₐc[R] B) (a : A) : π (antipode R a) = antipode R (π a) := by
  let f : WithConv (A →ₗ[R] B) := toConv ((π : A →ₐc[R] B).toLinearMap ∘ₗ antipode R)
  let g : WithConv (A →ₗ[R] B) := toConv (antipode R ∘ₗ (π : A →ₐc[R] B).toLinearMap)
  let h : WithConv (A →ₗ[R] B) := toConv (π : A →ₐc[R] B).toLinearMap
  have hfh : f * h = 1 := by
    refine WithConv.ext (LinearMap.ext fun x => ?_)
    rw [(ℛ R x).convMul_apply, LinearMap.convOne_def]
    simp only [f, h, LinearMap.comp_apply]
    have : ∑ i ∈ (ℛ R x).index, (π : A →ₐc[R] B).toLinearMap (antipode R ((ℛ R x).left i))
          * (π : A →ₐc[R] B).toLinearMap ((ℛ R x).right i)
        = π (∑ i ∈ (ℛ R x).index, antipode R ((ℛ R x).left i) * (ℛ R x).right i) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_mul]; rfl
    rw [this, sum_antipode_mul_eq_algebraMap_counit, AlgHomClass.commutes]
    rfl
  have hhg : h * g = 1 := by
    refine WithConv.ext (LinearMap.ext fun x => ?_)
    rw [(ℛ R x).convMul_apply, LinearMap.convOne_def]
    simp only [g, h, LinearMap.comp_apply]
    have := sum_mul_antipode_eq_algebraMap_counit (reprMap π (ℛ R x))
    simp only [reprMap] at this
    have e : ∀ i, (π : A →ₐc[R] B).toLinearMap ((ℛ R x).left i)
        * antipode R ((π : A →ₐc[R] B).toLinearMap ((ℛ R x).right i))
        = π ((ℛ R x).left i) * antipode R (π ((ℛ R x).right i)) := fun i => rfl
    simp only [e, this, CoalgHomClass.counit_comp_apply]
    rfl
  have := left_inv_eq_right_inv hfh hhg
  have := congr((WithConv.ofConv $this) a)
  simp only [f, g, LinearMap.comp_apply] at this
  exact this

end MapAntipode

section Stability

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [HopfAlgebra R A]
variable {B : Type w} [CommRing B] [HopfAlgebra R B] (π : A →ₐc[R] B)

theorem coaction_eq_map (a : A) :
    coaction π a
      = TensorProduct.map LinearMap.id (π : A →ₐc[R] B).toLinearMap
          (Coalgebra.comul (R := R) a) := by
  rw [coaction_apply]
  induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      TensorProduct.map_tmul, LinearMap.id_apply]
    rfl

theorem coaction_repr {a : A} {ι : Type*} (𝓡 : Coalgebra.Repr R a ι) :
    coaction π a = ∑ i ∈ 𝓡.index, 𝓡.left i ⊗ₜ[R] π (𝓡.right i) := by
  rw [coaction_eq_map, ← 𝓡.eq, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

theorem toLinearMap_apply' (x : A) : (π : A →ₐc[R] B).toLinearMap x = π x := rfl

theorem map_comm {M N P Q : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module R M] [Module R N] [Module R P] [Module R Q]
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q) (z : N ⊗[R] M) :
    TensorProduct.map f g (TensorProduct.comm R N M z) =
      TensorProduct.comm R Q P (TensorProduct.map g f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul]

theorem map_toLinearMap_id_comul [Coalgebra.IsCocomm R A] (x : A) :
    TensorProduct.map (π : A →ₐc[R] B).toLinearMap LinearMap.id (Coalgebra.comul (R := R) x)
      = TensorProduct.comm R A B (coaction π x) := by
  rw [coaction_eq_map, ← map_comm, Coalgebra.comm_comul]

theorem map_toLinearMap_id_comul' [Coalgebra.IsCocomm R A] (x : A) :
    TensorProduct.map (π : A →ₐc[R] B).toLinearMap LinearMap.id (Coalgebra.comul (R := R) x)
      = (TensorProduct.comm R A B).toLinearMap (coaction π x) :=
  map_toLinearMap_id_comul π x

theorem antipode_mem [Coalgebra.IsCocomm R A] {a : A} (ha : a ∈ hopfKer π) :
    antipode R a ∈ hopfKer π := by
  rw [mem_hopfKer_iff, coaction_eq_map, comul_antipode, map_comm]
  have h1 : ∀ z : A ⊗[R] A,
      TensorProduct.map (π : A →ₐc[R] B).toLinearMap LinearMap.id
          (TensorProduct.map (antipode R (A := A)) (antipode R (A := A)) z)
        = TensorProduct.map (antipode R (A := B)) (antipode R (A := A))
            (TensorProduct.map (π : A →ₐc[R] B).toLinearMap LinearMap.id z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, toLinearMap_apply', map_antipode]
  rw [h1, map_toLinearMap_id_comul, coaction_eq_of_mem π ha]
  simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, antipode_one]

noncomputable def rhoSub : A →ₗ[R] A ⊗[R] B :=
  (coaction π).toLinearMap - (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toLinearMap

theorem rhoSub_apply (a : A) : rhoSub π a = coaction π a - a ⊗ₜ[R] 1 := rfl

theorem mem_hopfKer_iff_rhoSub (a : A) : a ∈ hopfKer π ↔ rhoSub π a = 0 := by
  rw [mem_hopfKer_iff, rhoSub_apply, sub_eq_zero]

theorem lTensor_coaction_comul {a : A} (ha : a ∈ hopfKer π) :
    (coaction π).toLinearMap.lTensor A (Coalgebra.comul (R := R) a)
      = (TensorProduct.assoc R A A B) (Coalgebra.comul (R := R) a ⊗ₜ[R] (1 : B)) := by
  set 𝓡 := ℛ R a
  let a₁ : (i : A × A) → Coalgebra.Repr R (𝓡.left i) (A × A) := fun i => ℛ R (𝓡.left i)
  let a₂ : (i : A × A) → Coalgebra.Repr R (𝓡.right i) (A × A) := fun i => ℛ R (𝓡.right i)
  have key := (congrArg (fun zq => (TensorProduct.map LinearMap.id (π : A →ₐc[R] B).toLinearMap).lTensor A
    zq) (sum_tmul_tmul_eq 𝓡 a₁ a₂))
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply] at key
  have lhs : (coaction π).toLinearMap.lTensor A (Coalgebra.comul (R := R) a)
      = ∑ i ∈ 𝓡.index, ∑ k ∈ (a₂ i).index,
          𝓡.left i ⊗ₜ[R] ((a₂ i).left k ⊗ₜ[R] (π : A →ₐc[R] B).toLinearMap ((a₂ i).right k)) := by
    conv_lhs => rw [← 𝓡.eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, coaction_repr π (a₂ i),
      TensorProduct.tmul_sum]
    rfl
  have rhs : ∑ i ∈ 𝓡.index, ∑ k ∈ (a₁ i).index,
        (a₁ i).left k ⊗ₜ[R] ((a₁ i).right k ⊗ₜ[R] (π : A →ₐc[R] B).toLinearMap (𝓡.right i))
      = (TensorProduct.assoc R A A B)
          ((Coalgebra.comul (R := R) (A := A)).rTensor B (coaction π a)) := by
    rw [coaction_repr π 𝓡, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, ← (a₁ i).eq, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.assoc_tmul]; rfl
  rw [lhs, ← key, rhs, coaction_eq_of_mem π ha, LinearMap.rTensor_tmul]

theorem lTensor_rhoSub_comul {a : A} (ha : a ∈ hopfKer π) :
    (rhoSub π).lTensor A (Coalgebra.comul (R := R) a) = 0 := by
  rw [rhoSub, LinearMap.lTensor_sub, LinearMap.sub_apply, lTensor_coaction_comul π ha, sub_eq_zero]
  induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul x y => simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply]

theorem rTensor_coaction_comul [Coalgebra.IsCocomm R A] (a : A) :
    (coaction π).toLinearMap.rTensor A (Coalgebra.comul (R := R) a)
      = (TensorProduct.assoc R A B A).symm.toLinearMap
          ((TensorProduct.comm R A B).toLinearMap.lTensor A
            ((coaction π).toLinearMap.lTensor A (Coalgebra.comul (R := R) a))) := by
  set 𝓡 := ℛ R a
  let a₁ : (i : A × A) → Coalgebra.Repr R (𝓡.left i) (A × A) := fun i => ℛ R (𝓡.left i)
  let a₂ : (i : A × A) → Coalgebra.Repr R (𝓡.right i) (A × A) := fun i => ℛ R (𝓡.right i)
  let Ψ : A ⊗[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] B) ⊗[R] A :=
    (TensorProduct.assoc R A B A).symm.toLinearMap
      ∘ₗ (TensorProduct.map (π : A →ₐc[R] B).toLinearMap LinearMap.id).lTensor A
  have hΨ : ∀ x y z : A, Ψ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = (x ⊗ₜ[R] π y) ⊗ₜ[R] z := by
    intro x y z
    simp only [Ψ, LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, toLinearMap_apply']
  have key := (congrArg (fun zq => Ψ zq) (sum_tmul_tmul_eq 𝓡 a₁ a₂))
  simp only [map_sum, hΨ] at key
  have lhs : (coaction π).toLinearMap.rTensor A (Coalgebra.comul (R := R) a)
      = ∑ i ∈ 𝓡.index, ∑ k ∈ (a₁ i).index,
          ((a₁ i).left k ⊗ₜ[R] π ((a₁ i).right k)) ⊗ₜ[R] 𝓡.right i := by
    conv_lhs => rw [← 𝓡.eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, coaction_repr π (a₁ i),
      TensorProduct.sum_tmul]
  have rhs : ∑ i ∈ 𝓡.index, ∑ k ∈ (a₂ i).index,
        (𝓡.left i ⊗ₜ[R] π ((a₂ i).left k)) ⊗ₜ[R] (a₂ i).right k
      = (TensorProduct.assoc R A B A).symm.toLinearMap
          ((TensorProduct.comm R A B).toLinearMap.lTensor A
            ((coaction π).toLinearMap.lTensor A (Coalgebra.comul (R := R) a))) := by
    conv_rhs => rw [← 𝓡.eq]
    simp only [map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_toLinearMap_id_comul' π (𝓡.right i), ← (a₂ i).eq]
    simp only [map_sum, TensorProduct.tmul_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      toLinearMap_apply']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul]
  rw [lhs, key, rhs]

theorem rTensor_rhoSub_comul [Coalgebra.IsCocomm R A] {a : A} (ha : a ∈ hopfKer π) :
    (rhoSub π).rTensor A (Coalgebra.comul (R := R) a) = 0 := by
  rw [rhoSub, LinearMap.rTensor_sub, LinearMap.sub_apply, rTensor_coaction_comul π a,
    lTensor_coaction_comul π ha, sub_eq_zero]
  induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul x y =>
    simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply]

end Stability

section Structure

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [HopfAlgebra R A]
variable {B : Type w} [CommRing B] [HopfAlgebra R B] (π : A →ₐc[R] B)

noncomputable abbrev valL : ↥(hopfKer π) →ₗ[R] A := (hopfKer π).val.toLinearMap

@[simp] theorem valL_apply (s : ↥(hopfKer π)) : valL π s = (s : A) := rfl

theorem exact_valL_rhoSub : Function.Exact (valL π) (rhoSub π) := by
  intro a
  rw [← mem_hopfKer_iff_rhoSub]
  constructor
  · intro ha; exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨s, rfl⟩; exact s.2

noncomputable def ι₂A : ↥(hopfKer π) ⊗[R] ↥(hopfKer π) →ₐ[R] A ⊗[R] A :=
  Algebra.TensorProduct.map (hopfKer π).val (hopfKer π).val

noncomputable def ι₂ : ↥(hopfKer π) ⊗[R] ↥(hopfKer π) →ₗ[R] A ⊗[R] A := (ι₂A π).toLinearMap

theorem ι₂_eq_map : ι₂ π = TensorProduct.map (valL π) (valL π) :=
  TensorProduct.ext' fun _ _ => rfl

@[simp] theorem ι₂_tmul (s t : ↥(hopfKer π)) : ι₂ π (s ⊗ₜ[R] t) = (s : A) ⊗ₜ[R] (t : A) := rfl

theorem ι₂_mul (x y : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) : ι₂ π (x * y) = ι₂ π x * ι₂ π y :=
  map_mul (ι₂A π) x y

theorem ι₂_one : ι₂ π 1 = 1 := map_one (ι₂A π)

variable [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)]

omit [Module.Flat R B] in
theorem ι₂_injective : Function.Injective (ι₂ π) := by
  have h1 : Function.Injective ((valL π).lTensor ↥(hopfKer π)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have h2 : Function.Injective ((valL π).rTensor A) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  rw [ι₂_eq_map, ← LinearMap.rTensor_comp_lTensor]
  exact h2.comp h1

noncomputable def ι₃ : ↥(hopfKer π) ⊗[R] (↥(hopfKer π) ⊗[R] ↥(hopfKer π)) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.map (valL π) (ι₂ π)

omit [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)] in
@[simp] theorem ι₃_tmul (s : ↥(hopfKer π)) (z : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) :
    ι₃ π (s ⊗ₜ[R] z) = (s : A) ⊗ₜ[R] ι₂ π z := rfl

omit [Module.Flat R B] in
theorem ι₃_injective : Function.Injective (ι₃ π) := by
  have h1 : Function.Injective ((ι₂ π).lTensor ↥(hopfKer π)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (ι₂_injective π)
  have h2 : Function.Injective ((valL π).rTensor (A ⊗[R] A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  rw [ι₃, ← LinearMap.rTensor_comp_lTensor]
  exact h2.comp h1

variable [Coalgebra.IsCocomm R A]

theorem comul_coe_mem_range (s : ↥(hopfKer π)) :
    Coalgebra.comul (R := R) (s : A) ∈ LinearMap.range (ι₂ π) := by
  have ex1 : Function.Exact ((valL π).rTensor A) ((rhoSub π).rTensor A) :=
    Module.Flat.rTensor_exact A (exact_valL_rhoSub π)
  obtain ⟨w, hw⟩ := (ex1 _).mp (rTensor_rhoSub_comul π s.2)
  have hinj : Function.Injective ((valL π).rTensor (A ⊗[R] B)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hw2 : (rhoSub π).lTensor ↥(hopfKer π) w = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, hw, lTensor_rhoSub_comul π s.2]
  have ex2 : Function.Exact ((valL π).lTensor ↥(hopfKer π)) ((rhoSub π).lTensor ↥(hopfKer π)) :=
    Module.Flat.lTensor_exact ↥(hopfKer π) (exact_valL_rhoSub π)
  obtain ⟨w2, hw2'⟩ := (ex2 _).mp hw2
  refine ⟨w2, ?_⟩
  rw [ι₂_eq_map, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hw2', hw]

noncomputable def comulK : ↥(hopfKer π) →ₗ[R] ↥(hopfKer π) ⊗[R] ↥(hopfKer π) :=
  (LinearEquiv.ofInjective (ι₂ π) (ι₂_injective π)).symm.toLinearMap
    ∘ₗ ((Coalgebra.comul (R := R) (A := A)) ∘ₗ valL π).codRestrict (LinearMap.range (ι₂ π))
        (comul_coe_mem_range π)

@[simp] theorem ι₂_comulK (s : ↥(hopfKer π)) :
    ι₂ π (comulK π s) = Coalgebra.comul (R := R) (s : A) := by
  simp only [comulK, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofInjective_symm_apply]
  rfl

noncomputable def counitK : ↥(hopfKer π) →ₗ[R] R := Coalgebra.counit ∘ₗ valL π

omit [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)] [IsCocomm R A] in
@[simp] theorem counitK_apply (s : ↥(hopfKer π)) :
    counitK π s = Coalgebra.counit (R := R) (s : A) := rfl

omit [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)] [IsCocomm R A] in
theorem rTensor_counitK (z : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) :
    (valL π).lTensor R ((counitK π).rTensor ↥(hopfKer π) z)
      = (Coalgebra.counit (R := R) (A := A)).rTensor A (ι₂ π z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, counitK_apply, valL_apply, ι₂_tmul]

omit [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)] [IsCocomm R A] in
theorem lTensor_counitK (z : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) :
    (valL π).rTensor R ((counitK π).lTensor ↥(hopfKer π) z)
      = (Coalgebra.counit (R := R) (A := A)).lTensor A (ι₂ π z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, counitK_apply, valL_apply, ι₂_tmul]

theorem ι₃_lTensor_comulK (z : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) :
    ι₃ π ((comulK π).lTensor ↥(hopfKer π) z) =
      (Coalgebra.comul (R := R) (A := A)).lTensor A (ι₂ π z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [LinearMap.lTensor_tmul, ι₂_tmul, ι₃_tmul, ι₂_comulK]

theorem ι₃_assoc_rTensor_comulK (z : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) :
    ι₃ π ((TensorProduct.assoc R _ _ _).toLinearMap ((comulK π).rTensor ↥(hopfKer π) z))
      = (TensorProduct.assoc R A A A).toLinearMap
          ((Coalgebra.comul (R := R) (A := A)).rTensor A (ι₂ π z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
      simp only [LinearMap.rTensor_tmul, ι₂_tmul]
      rw [← ι₂_comulK π x]
      induction comulK π x using TensorProduct.inductionOn with
      | add c d hc hd => simp only [TensorProduct.add_tmul, map_add, hc, hd]
      | tmul c d =>
        simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, ι₃_tmul, ι₂_tmul]

noncomputable instance instCoalgebra : Coalgebra R ↥(hopfKer π) where
  comul := comulK π
  counit := counitK π
  coassoc := by
    ext s
    apply ι₃_injective π
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ι₃_assoc_rTensor_comulK, ι₃_lTensor_comulK, ι₂_comulK]
    exact LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := A)) (s : A)
  rTensor_counit_comp_comul := by
    ext s
    have hinj : Function.Injective ((valL π).lTensor R) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    apply hinj
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul, valL_apply]
    rw [rTensor_counitK, ι₂_comulK, Coalgebra.rTensor_counit_comul]
  lTensor_counit_comp_comul := by
    ext s
    have hinj : Function.Injective ((valL π).rTensor R) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
    apply hinj
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul,
      valL_apply]
    rw [lTensor_counitK, ι₂_comulK, Coalgebra.lTensor_counit_comul]

theorem comul_def (s : ↥(hopfKer π)) : Coalgebra.comul (R := R) s = comulK π s := rfl

theorem counit_coe (s : ↥(hopfKer π)) :
    Coalgebra.counit (R := R) s = Coalgebra.counit (R := R) (s : A) := rfl

@[simp] theorem ι₂_comul (s : ↥(hopfKer π)) :
    ι₂ π (Coalgebra.comul (R := R) s) = Coalgebra.comul (R := R) (s : A) :=
  ι₂_comulK π s

theorem map_val_val_comul (s : ↥(hopfKer π)) :
    TensorProduct.map (valL π) (valL π) (Coalgebra.comul (R := R) s) =
      Coalgebra.comul (R := R) (s : A) := by
  rw [← ι₂_eq_map, ι₂_comul]

noncomputable instance instBialgebra : Bialgebra R ↥(hopfKer π) where
  counit_one := by
    rw [counit_coe, Subalgebra.coe_one, Bialgebra.counit_one]
  mul_compr₂_counit := by
    ext a b
    exact (Bialgebra.counit_mul (R := R) (a : A) (b : A) : _)
  comul_one := by
    apply ι₂_injective π
    rw [ι₂_comul, ι₂_one, Subalgebra.coe_one, Bialgebra.comul_one]
  mul_compr₂_comul := by
    ext a b
    apply ι₂_injective π
    change ι₂ π (Coalgebra.comul (R := R) (a * b)) =
      ι₂ π (Coalgebra.comul (R := R) a * Coalgebra.comul (R := R) b)
    rw [ι₂_mul, ι₂_comul, ι₂_comul, ι₂_comul, Subalgebra.coe_mul, Bialgebra.comul_mul]

noncomputable def antipodeK : ↥(hopfKer π) →ₗ[R] ↥(hopfKer π) where
  toFun s := ⟨antipode R (s : A), antipode_mem π s.2⟩
  map_add' s t := by
    apply Subtype.ext
    exact map_add (antipode R) (s : A) (t : A)
  map_smul' r s := by
    apply Subtype.ext
    exact map_smul (antipode R) r (s : A)

omit [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)] in
@[simp] theorem coe_antipodeK (s : ↥(hopfKer π)) :
    ((antipodeK π s : ↥(hopfKer π)) : A) = antipode R (s : A) := rfl

omit [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)] in
theorem val_mul'_rTensor_antipodeK (z : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) :
    ((LinearMap.mul' R ↥(hopfKer π) ((antipodeK π).rTensor _ z) : ↥(hopfKer π)) : A)
      = LinearMap.mul' R A ((antipode R (A := A)).rTensor A (ι₂ π z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]
  | tmul x y => simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, Subalgebra.coe_mul,
      coe_antipodeK, ι₂_tmul]

omit [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)] in
theorem val_mul'_lTensor_antipodeK (z : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) :
    ((LinearMap.mul' R ↥(hopfKer π) ((antipodeK π).lTensor _ z) : ↥(hopfKer π)) : A)
      = LinearMap.mul' R A ((antipode R (A := A)).lTensor A (ι₂ π z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]
  | tmul x y => simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, Subalgebra.coe_mul,
      coe_antipodeK, ι₂_tmul]

noncomputable instance instHopfAlgebra : HopfAlgebra R ↥(hopfKer π) where
  antipode := antipodeK π
  mul_antipode_rTensor_comul := by
    ext s
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Subalgebra.coe_algebraMap]
    rw [val_mul'_rTensor_antipodeK, ι₂_comul, mul_antipode_rTensor_comul_apply, counit_coe]
  mul_antipode_lTensor_comul := by
    ext s
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Subalgebra.coe_algebraMap]
    rw [val_mul'_lTensor_antipodeK, ι₂_comul, mul_antipode_lTensor_comul_apply, counit_coe]

@[simp] theorem coe_antipode (s : ↥(hopfKer π)) :
    ((antipode R s : ↥(hopfKer π)) : A) = antipode R (s : A) := rfl

omit [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)] [IsCocomm R A] in
theorem ι₂_comm (z : ↥(hopfKer π) ⊗[R] ↥(hopfKer π)) :
    ι₂ π (TensorProduct.comm R _ _ z) = TensorProduct.comm R A A (ι₂ π z) := by
  rw [ι₂_eq_map, map_comm]

instance instIsCocomm : Coalgebra.IsCocomm R ↥(hopfKer π) where
  comm_comp_comul := by
    ext s
    apply ι₂_injective π
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ι₂_comm, ι₂_comul, Coalgebra.comm_comul]

noncomputable def hopfKerVal : ↥(hopfKer π) →ₐc[R] A :=
  { (hopfKer π).val with
    map_smul' := fun r x => map_smul (valL π) r x
    counit_comp := rfl
    map_comp_comul := by
      ext s
      change TensorProduct.map (valL π) (valL π) (Coalgebra.comul (R := R) s) =
        Coalgebra.comul (R := R) (s : A)
      exact map_val_val_comul π s }

@[simp] theorem hopfKerVal_apply (s : ↥(hopfKer π)) : hopfKerVal π s = (s : A) := rfl

theorem hopfKerVal_injective : Function.Injective (hopfKerVal π) := Subtype.val_injective

end Structure

end HopfKerHopf
end HopfAlgebra

namespace HopfAlgebra

export HopfKerHopf
  (hopfKerVal hopfKerVal_apply hopfKerVal_injective map_val_val_comul counit_coe coe_antipode
  antipode_mem map_antipode comul_antipode)

end HopfAlgebra

end

end Src_DotTwoGroupLikePort05

section Src_DotTwoNeronPort025

section

namespace AbelianVarieties
namespace NOSProofs
namespace ConormalBaseChange
open TensorProduct KaehlerDifferential

universe u

namespace Conormal29

section

variable (R C A R' : Type u) [CommRing R] [CommRing C] [CommRing A] [CommRing R']
    [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    [Algebra A R'] [Algebra C R'] [IsScalarTower C A R']

noncomputable def ψ : R' ⊗[C] Ω[C⁄R] →ₗ[R'] R' ⊗[A] Ω[A⁄R] :=
  ((KaehlerDifferential.mapBaseChange R C A).baseChange R') ∘ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]).symm.toLinearMap

noncomputable def N : Submodule R' (R' ⊗[C] Ω[C⁄R]) :=
  Submodule.span R' (Set.range fun f : RingHom.ker (algebraMap C A) => (1 : R') ⊗ₜ[C] D R C (f : C))

omit [Algebra R A] [IsScalarTower R C A] in
theorem cancelBaseChange_symm_tmul (r : R') (ω : Ω[C⁄R]) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]).symm (r ⊗ₜ[C] ω) =
      r ⊗ₜ[A] ((1 : A) ⊗ₜ[C] ω) := rfl

theorem ψ_tmul (r : R') (ω : Ω[C⁄R]) :
    ψ R C A R' (r ⊗ₜ[C] ω) = r ⊗ₜ[A] KaehlerDifferential.map R R C A ω := by
  simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul, mapBaseChange_tmul, one_smul]

variable {R C A R'}

theorem ψ_surjective (hsurj : Function.Surjective (algebraMap C A)) :
    Function.Surjective (ψ R C A R') := by
  have h1 : Function.Surjective ((KaehlerDifferential.mapBaseChange R C A).baseChange R') := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective R' (mapBaseChange_surjective R C A hsurj)
  exact h1.comp (TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R'
      Ω[C⁄R]).symm.surjective

variable (R C A R') in
theorem N_le_ker : N R C A R' ≤ LinearMap.ker (ψ R C A R') := by
  rw [N, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ψ_tmul, map_D, RingHom.mem_ker.mp f.2, map_zero,
    TensorProduct.tmul_zero]

theorem ker_le_N (hsurj : Function.Surjective (algebraMap C A)) :
    LinearMap.ker (ψ R C A R') ≤ N R C A R' := by
  intro x hx
  have hgs : Function.Surjective (KaehlerDifferential.mapBaseChange R C A) :=
    mapBaseChange_surjective R C A hsurj
  have hy : LinearMap.lTensor R' (KaehlerDifferential.mapBaseChange R C A)
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]).symm x) = 0 := by
    rw [← LinearMap.baseChange_eq_lTensor]
    exact hx
  have hex : Function.Exact
      (LinearMap.lTensor R' (LinearMap.ker (KaehlerDifferential.mapBaseChange R C A)).subtype)
      (LinearMap.lTensor R' (KaehlerDifferential.mapBaseChange R C A)) :=
    lTensor_exact R' (LinearMap.exact_subtype_ker_map _) hgs
  obtain ⟨t, ht⟩ := (hex _).1 hy
  have hxE : x = TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]
      (LinearMap.lTensor R' (LinearMap.ker (KaehlerDifferential.mapBaseChange R C A)).subtype t)
          := by
    rw [ht, LinearEquiv.apply_symm_apply]
  rw [hxE]
  clear hxE ht hy hx
  induction t using TensorProduct.inductionOn with
  | tmul r k =>
    obtain ⟨κ, hκ⟩ := ((exact_kerCotangentToTensor_mapBaseChange R C A hsurj) k.1).1 k.2
    obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ κ
    rw [kerCotangentToTensor_toCotangent] at hκ
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hκ]
    change TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]
      (r ⊗ₜ[A] ((1 : A) ⊗ₜ[C] D R C (f : C))) ∈ N R C A R'
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    have : r ⊗ₜ[C] D R C (f : C) = r • ((1 : R') ⊗ₜ[C] D R C (f : C)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨f, rfl⟩)
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb

theorem ker_eq_N (hsurj : Function.Surjective (algebraMap C A)) :
    LinearMap.ker (ψ R C A R') = N R C A R' :=
  le_antisymm (ker_le_N hsurj) (N_le_ker R C A R')

end

end Conormal29

open Conormal29

end ConormalBaseChange
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ConormalBaseChange
open TensorProduct KaehlerDifferential
universe u
open Conormal29
theorem KaehlerDifferential.nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
    {R C A R' : Type u} [CommRing R] [CommRing C] [CommRing A] [CommRing R']
    [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A))
    [Algebra A R'] [Algebra C R'] [IsScalarTower C A R'] :
    Nonempty ((R' ⊗[A] Ω[A⁄R]) ≃ₗ[R']
      ((R' ⊗[C] Ω[C⁄R]) ⧸ Submodule.span R'
        (Set.range fun f : RingHom.ker (algebraMap C A) => (1 : R') ⊗ₜ[C] D R C (f : C)))) := by
  have e0 := Submodule.quotEquivOfEq _ _ (ker_eq_N (R := R) (C := C) (A := A) (R' := R') hsurj).symm
  have e1 := LinearMap.quotKerEquivOfSurjective _ (ψ_surjective (R := R) (C := C) (A := A) (R' :=
      R') hsurj)
  exact ⟨(e0.trans e1).symm⟩
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace LocalizedDifferentials
universe u

open TensorProduct

end LocalizedDifferentials
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.LocalizedDifferentials
universe u
open TensorProduct
theorem KaehlerDifferential.bijective_map_comp_mapBaseChange_of_isLocalization_tensorProduct
    (R A A' B C : Type u) [CommRing R] [CommRing A] [CommRing A'] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
    [Algebra R C] [Algebra A C] [Algebra A' C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [IsScalarTower A A' C] [IsScalarTower R A' C]
    (M : Submonoid A) [IsLocalization M A']
    [Algebra (A ⊗[R] B) C] [IsScalarTower A (A ⊗[R] B) C]
    (hB : (algebraMap (A ⊗[R] B) C).comp Algebra.TensorProduct.includeRight.toRingHom = algebraMap
        B C)
    (N : Submonoid (A ⊗[R] B)) [IsLocalization N C] :
    Function.Bijective
      ((KaehlerDifferential.map R A' C C).restrictScalars C ∘ₗ KaehlerDifferential.mapBaseChange R
          B C) := by
  classical
  set P := A ⊗[R] B with hP
  let : Algebra B P := Algebra.TensorProduct.rightAlgebra
  have hBP : ∀ b : B, algebraMap B P b = (1 : A) ⊗ₜ[R] b := fun b => rfl
  have : IsScalarTower B P C := IsScalarTower.of_algebraMap_eq fun b => by
    rw [hBP]
    exact (congrArg (fun f : B →+* C => f b) hB).symm
  have : SMulCommClass A' B C := ⟨fun a b c => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_left_comm]⟩
  have : SMulCommClass A B C := ⟨fun a b c => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_left_comm]⟩
  let e1 : C ⊗[B] Ω[B⁄R] ≃ₗ[C] C ⊗[P] (P ⊗[B] Ω[B⁄R]) :=
    (AlgebraTensorModule.cancelBaseChange B P C C Ω[B⁄R]).symm
  let e2 : C ⊗[P] (P ⊗[B] Ω[B⁄R]) ≃ₗ[C] C ⊗[P] Ω[P⁄A] :=
    AlgebraTensorModule.congr (LinearEquiv.refl C C) (KaehlerDifferential.tensorKaehlerEquiv R A B
        P)
  have hbc : IsBaseChange C (KaehlerDifferential.map A A P C) :=
    (isLocalizedModule_iff_isBaseChange N C _).mp inferInstance
  let e3 : C ⊗[P] Ω[P⁄A] ≃ₗ[C] Ω[C⁄A] := hbc.equiv
  have : Algebra.FormallyUnramified A A' := Algebra.FormallyUnramified.of_isLocalization M
  have hinj4 : Function.Injective (KaehlerDifferential.map A A' C C) := by
    have hex := KaehlerDifferential.exact_mapBaseChange_map A A' C
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := (hex x).mp hx
    have : y = 0 := Subsingleton.elim _ _
    rw [this, map_zero]
  let e4 : Ω[C⁄A] ≃ₗ[C] Ω[C⁄A'] :=
    LinearEquiv.ofBijective (KaehlerDifferential.map A A' C C) ⟨hinj4,
        KaehlerDifferential.map_surjective A A' C⟩
  let Φ : C ⊗[B] Ω[B⁄R] ≃ₗ[C] Ω[C⁄A'] := e1 ≪≫ₗ e2 ≪≫ₗ e3 ≪≫ₗ e4
  set F := (KaehlerDifferential.map R A' C C).restrictScalars C ∘ₗ
      KaehlerDifferential.mapBaseChange R B C with hF
  have hFD : ∀ b : B, F ((1 : C) ⊗ₜ[B] KaehlerDifferential.D R B b) = KaehlerDifferential.D A' C
      (algebraMap B C b) := by
    intro b
    rw [hF, LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
        LinearMap.coe_restrictScalars,
      KaehlerDifferential.map_D, KaehlerDifferential.map_D, Algebra.algebraMap_self,
          RingHom.id_apply]
  have hΦD : ∀ b : B, Φ ((1 : C) ⊗ₜ[B] KaehlerDifferential.D R B b) = KaehlerDifferential.D A' C
      (algebraMap B C b) := by
    intro b
    simp only [Φ, e1, e2, e3, e4, LinearEquiv.trans_apply,
        AlgebraTensorModule.cancelBaseChange_symm_tmul,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
          KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul,
      IsBaseChange.equiv_tmul, KaehlerDifferential.map_D]
    rw [← IsScalarTower.algebraMap_apply B P C b]
    change KaehlerDifferential.map A A' C C
      (KaehlerDifferential.D A C (algebraMap B C b)) =
        KaehlerDifferential.D A' C (algebraMap B C b)
    rw [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  have hFΦ : F = Φ.toLinearMap := by
    apply AlgebraTensorModule.ext
    intro c ω
    have h1 : c ⊗ₜ[B] ω = c • ((1 : C) ⊗ₜ[B] ω) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul]
    congr 1
    have key : (F.restrictScalars B) ∘ₗ (TensorProduct.mk B C Ω[B⁄R] 1) =
        (Φ.toLinearMap.restrictScalars B) ∘ₗ (TensorProduct.mk B C Ω[B⁄R] 1) := by
      apply Derivation.liftKaehlerDifferential_unique
      refine Derivation.ext fun b => ?_
      change F ((1 : C) ⊗ₜ[B] KaehlerDifferential.D R B b) = Φ ((1 : C) ⊗ₜ[B] KaehlerDifferential.D
          R B b)
      rw [hFD, hΦD]
    exact congrArg (fun g => g ω) key
  rw [hFΦ]
  exact Φ.bijective
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace LocalizedModuleGluing
namespace ModuleGlue

theorem exists_sum_mul_pow_eq_one {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (g : ι → R)
    (hg : Ideal.span (Set.range g) = ⊤) (N : ℕ) : ∃ a : ι → R, ∑ i, a i * g i ^ N = 1 := by
  classical
  have h : Ideal.span (Set.range fun i => g i ^ N) = ⊤ := by
    have := Ideal.span_pow_eq_top (Set.range g) hg N
    rw [← Set.range_comp] at this
    exact this
  have h1 : (1 : R) ∈ Ideal.span (Set.range fun i => g i ^ N) := by rw [h]; trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  exact h1

end ModuleGlue

end LocalizedModuleGluing
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.LocalizedModuleGluing
theorem IsLocalizedModule.existsUnique_forall_eq_of_span_range_eq_top
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} [Finite ι] (g : ι → R) (hg : Ideal.span (Set.range g) = ⊤)
    {Mi : ι → Type*} [∀ i, AddCommGroup (Mi i)] [∀ i, Module R (Mi i)]
    (fi : ∀ i, M →ₗ[R] Mi i) [∀ i, IsLocalizedModule (Submonoid.powers (g i)) (fi i)]
    {Mij : ι → ι → Type*} [∀ i j, AddCommGroup (Mij i j)] [∀ i j, Module R (Mij i j)]
    (fij : ∀ i j, M →ₗ[R] Mij i j) [∀ i j, IsLocalizedModule (Submonoid.powers (g i * g j)) (fij i
        j)]
    (ρ : ∀ i j, Mi i →ₗ[R] Mij i j) (ρ' : ∀ i j, Mi j →ₗ[R] Mij i j)
    (hρ : ∀ i j, (ρ i j).comp (fi i) = fij i j) (hρ' : ∀ i j, (ρ' i j).comp (fi j) = fij i j)
    (m : ∀ i, Mi i) (hm : ∀ i j, ρ i j (m i) = ρ' i j (m j)) :
    ∃! x : M, ∀ i, fi i x = m i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have huniq : ∀ x : M, (∀ i, fi i x = 0) → x = 0 := by
    intro x hx
    have hpow : ∀ i, ∃ n : ℕ, g i ^ n • x = 0 := by
      intro i
      obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (g i)) (f := fi
          i)).mp (hx i)
      obtain ⟨n, rfl⟩ := hs
      exact ⟨n, hsx⟩
    choose n hn using hpow
    let N := Finset.univ.sup n
    have hN : ∀ i, g i ^ N • x = 0 := by
      intro i
      have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
      rw [← Nat.add_sub_cancel' hle, pow_add, mul_comm, mul_smul, hn i, smul_zero]
    obtain ⟨a, ha⟩ := ModuleGlue.exists_sum_mul_pow_eq_one g hg N
    calc x = (∑ i, a i * g i ^ N) • x := by rw [ha, one_smul]
      _ = ∑ i, a i • (g i ^ N • x) := by rw [Finset.sum_smul]; simp only [mul_smul]
      _ = 0 := by simp only [hN, smul_zero, Finset.sum_const_zero]
  refine existsUnique_of_exists_of_unique ?_ ?_
  swap
  · intro x y hx hy
    rw [← sub_eq_zero]
    apply huniq
    intro i
    rw [map_sub, hx i, hy i, sub_self]
  have hnum : ∀ i, ∃ (n : ℕ) (x : M), g i ^ n • m i = fi i x := by
    intro i
    obtain ⟨⟨x, ⟨s, hs⟩⟩, hxs⟩ := IsLocalizedModule.surj (Submonoid.powers (g i)) (fi i) (m i)
    obtain ⟨n, rfl⟩ := hs
    exact ⟨n, x, hxs⟩
  choose n x hx using hnum
  let N := Finset.univ.sup n
  have hxN : ∀ i, g i ^ N • m i = fi i (g i ^ (N - n i) • x i) := by
    intro i
    have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    rw [map_smul, ← hx i, ← mul_smul, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨y, hyN⟩ : ∃ y : ∀ i, M, ∀ i, g i ^ N • m i = fi i (y i) := ⟨fun i => g i ^ (N - n i) • x
      i, hxN⟩
  clear hxN hx x
  have hcomp : ∀ i j, ∃ k : ℕ, (g i * g j) ^ k • (g j ^ N • y i - g i ^ N • y j) = 0 := by
    intro i j
    have e1 : fij i j (y i) = ρ i j (fi i (y i)) := by rw [← hρ i j]; rfl
    have e2 : fij i j (y j) = ρ' i j (fi j (y j)) := by rw [← hρ' i j]; rfl
    have h1 : fij i j (g j ^ N • y i - g i ^ N • y j) = 0 := by
      rw [map_sub, map_smul, map_smul, e1, e2, ← hyN i, ← hyN j, map_smul, map_smul, hm i j,
          smul_smul,
        smul_smul, mul_comm, sub_self]
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (g i * g j)) (f :=
        fij i j)).mp h1
    obtain ⟨k, rfl⟩ := hs
    exact ⟨k, hsx⟩
  choose k hk using hcomp
  let K := Finset.univ.sup fun p : ι × ι => k p.1 p.2
  have hK : ∀ i j, (g i * g j) ^ K • (g j ^ N • y i - g i ^ N • y j) = 0 := by
    intro i j
    have hle : k i j ≤ K := Finset.le_sup (f := fun p : ι × ι => k p.1 p.2) (Finset.mem_univ (i, j))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_comm, mul_smul, hk i j, smul_zero]
  obtain ⟨z, hzL, hzz⟩ : ∃ z : ∀ i, M, (∀ i, g i ^ (N + K) • m i = fi i (z i)) ∧
      ∀ i j, g j ^ (N + K) • z i = g i ^ (N + K) • z j := by
    refine ⟨fun i => g i ^ K • y i, fun i => ?_, fun i j => ?_⟩
    · rw [map_smul, ← hyN i, ← mul_smul, ← pow_add, add_comm]
    · have := hK i j
      rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at this
      rw [smul_smul, smul_smul, show g j ^ (N + K) * g i ^ K = (g i * g j) ^ K * g j ^ N by ring,
        show g i ^ (N + K) * g j ^ K = (g i * g j) ^ K * g i ^ N by ring]
      exact this
  obtain ⟨a, ha⟩ := ModuleGlue.exists_sum_mul_pow_eq_one g hg (N + K)
  refine ⟨∑ i, a i • z i, fun j => ?_⟩
  have hsum : g j ^ (N + K) • ∑ i, a i • z i = z j := by
    rw [Finset.smul_sum]
    calc ∑ i, g j ^ (N + K) • (a i • z i) = ∑ i, a i • (g i ^ (N + K) • z j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm, hzz i j]
      _ = (∑ i, a i * g i ^ (N + K)) • z j := by rw [Finset.sum_smul]; simp only [mul_smul]
      _ = z j := by rw [ha, one_smul]
  have h2 : g j ^ (N + K) • fi j (∑ i, a i • z i) = g j ^ (N + K) • m j := by
    rw [← map_smul, hsum, hzL j]
  obtain ⟨u, hu⟩ := IsLocalizedModule.map_units (fi j) (⟨g j ^ (N + K), N + K, rfl⟩ :
      Submonoid.powers (g j))
  have h3 : ∀ w : Mi j, (u : Module.End R (Mi j)) w = g j ^ (N + K) • w := fun w => by
    rw [hu]; rfl
  have h4 : (u : Module.End R (Mi j)) (fi j (∑ i, a i • z i)) = (u : Module.End R (Mi j)) (m j)
      := by
    rw [h3, h3]; exact h2
  have h5 : ∀ w : Mi j, ((u⁻¹ : (Module.End R (Mi j))ˣ) : Module.End R (Mi j)) ((u : Module.End R
      (Mi j)) w) = w :=
    fun w => by rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  calc fi j (∑ i, a i • z i)
      = ((u⁻¹ : (Module.End R (Mi j))ˣ) : Module.End R (Mi j)) ((u : Module.End R (Mi j)) (fi j (∑
          i, a i • z i))) :=
        (h5 _).symm
    _ = ((u⁻¹ : (Module.End R (Mi j))ˣ) : Module.End R (Mi j)) ((u : Module.End R (Mi j)) (m j))
        := by
      rw [h4]
    _ = m j := h5 _
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace ExteriorBaseChange
open scoped TensorProduct

namespace ExteriorPowerBaseChange

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
  (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ)

noncomputable scoped instance instModuleR : Module R (⋀[A]^n (A ⊗[R] M)) := Module.compHom _
    (algebraMap R A)

scoped instance instIsScalarTowerR : IsScalarTower R A (⋀[A]^n (A ⊗[R] M)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

noncomputable def ιMultiBC : M [⋀^Fin n]→ₗ[R] (⋀[A]^n (A ⊗[R] M)) :=
  { (@MultilinearMap.restrictScalars R _ (Fin n) (fun _ => A ⊗[R] M)
      (⋀[A]^n (A ⊗[R] M)) _ _ _ A _ _ _ _ (instModuleR R A M n)
      (fun _ => inferInstance) (instIsScalarTowerR R A M n)
      (exteriorPower.ιMulti A n (M := A ⊗[R] M)).toMultilinearMap).compLinearMap
      (fun _ => TensorProduct.mk R A M 1) with
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      (exteriorPower.ιMulti A n (M := A ⊗[R] M)).map_eq_zero_of_eq (fun k => (1 : A) ⊗ₜ[R] v k)
        (congrArg (fun m => (1 : A) ⊗ₜ[R] m) h) hij }

@[local simp] lemma ιMultiBC_apply (m : Fin n → M) :
    ιMultiBC R A M n m = exteriorPower.ιMulti A n (fun i => (1 : A) ⊗ₜ[R] m i) := rfl

noncomputable def toBC : A ⊗[R] (⋀[R]^n M) →ₗ[A] (⋀[A]^n (A ⊗[R] M)) :=
  @LinearMap.liftBaseChange R (⋀[R]^n M) (⋀[A]^n (A ⊗[R] M)) A
    _ _ _ _ _ _ (instModuleR R A M n) _ (instIsScalarTowerR R A M n)
    (exteriorPower.alternatingMapLinearEquiv (ιMultiBC R A M n))

lemma toBC_tmul_ιMulti (a : A) (m : Fin n → M) :
    toBC R A M n (a ⊗ₜ exteriorPower.ιMulti R n m) =
      a • exteriorPower.ιMulti A n (fun i => (1 : A) ⊗ₜ[R] m i) := by
  change a • exteriorPower.alternatingMapLinearEquiv (ιMultiBC R A M n)
    (exteriorPower.ιMulti R n m) = _
  exact congrArg (fun z : ⋀[A]^n (A ⊗[R] M) => a • z)
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (ιMultiBC R A M n) m)

noncomputable def fBC : A ⊗[R] M →ₗ[A] A ⊗[R] ExteriorAlgebra R M :=
  (ExteriorAlgebra.ι R (M := M)).baseChange A

lemma fBC_tmul (a : A) (m : M) : fBC R A M (a ⊗ₜ m) = a ⊗ₜ ExteriorAlgebra.ι R m := rfl

lemma fBC_mul_fBC_add_swap (x y : A ⊗[R] M) :
    fBC R A M x * fBC R A M y + fBC R A M y * fBC R A M x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | tmul b m' =>
      simp only [fBC_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [mul_comm b a, ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap,
          TensorProduct.tmul_zero]
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add, mul_add, add_mul]
      have : fBC R A M (a ⊗ₜ[R] m) * fBC R A M y₁ + fBC R A M (a ⊗ₜ[R] m) * fBC R A M y₂ +
          (fBC R A M y₁ * fBC R A M (a ⊗ₜ[R] m) + fBC R A M y₂ * fBC R A M (a ⊗ₜ[R] m)) =
          (fBC R A M (a ⊗ₜ[R] m) * fBC R A M y₁ + fBC R A M y₁ * fBC R A M (a ⊗ₜ[R] m)) +
          (fBC R A M (a ⊗ₜ[R] m) * fBC R A M y₂ + fBC R A M y₂ * fBC R A M (a ⊗ₜ[R] m)) := by abel
      rw [this, h₁, h₂, add_zero]
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, mul_add, add_mul]
    have : fBC R A M x₁ * fBC R A M y + fBC R A M x₂ * fBC R A M y +
        (fBC R A M y * fBC R A M x₁ + fBC R A M y * fBC R A M x₂) =
        (fBC R A M x₁ * fBC R A M y + fBC R A M y * fBC R A M x₁) +
        (fBC R A M x₂ * fBC R A M y + fBC R A M y * fBC R A M x₂) := by abel
    rw [this, h₁, h₂, add_zero]

lemma fBC_mul_self (x : A ⊗[R] M) : fBC R A M x * fBC R A M x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [fBC_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero]
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero, fBC_mul_fBC_add_swap]

noncomputable def Φ : ExteriorAlgebra A (A ⊗[R] M) →ₐ[A] A ⊗[R] ExteriorAlgebra R M :=
  ExteriorAlgebra.lift A ⟨fBC R A M, fBC_mul_self R A M⟩

lemma Φ_ι (x : A ⊗[R] M) : Φ R A M (ExteriorAlgebra.ι A x) = fBC R A M x :=
  ExteriorAlgebra.lift_ι_apply A _ _ x

noncomputable def proj : ExteriorAlgebra R M →ₗ[R] (⋀[R]^n M) :=
  (DirectSum.component R ℕ (fun i => ↥(⋀[R]^i M)) n) ∘ₗ
    (DirectSum.decomposeLinearEquiv (fun i : ℕ => ⋀[R]^i M)).toLinearMap

lemma proj_coe (x : ⋀[R]^n M) : proj R M n (x : ExteriorAlgebra R M) = x := by
  apply Subtype.ext
  simp only [proj, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, ← DirectSum.apply_eq_component]
  exact DirectSum.decompose_of_mem_same (fun i : ℕ => ⋀[R]^i M) x.2

noncomputable def ofBC : (⋀[A]^n (A ⊗[R] M)) →ₗ[A] A ⊗[R] (⋀[R]^n M) :=
  ((proj R M n).baseChange A) ∘ₗ (Φ R A M).toLinearMap ∘ₗ (⋀[A]^n (A ⊗[R] M)).subtype

lemma Φ_ιMulti_one_tmul (m : Fin n → M) :
    Φ R A M (ExteriorAlgebra.ιMulti A n (fun i => (1 : A) ⊗ₜ[R] m i)) =
      (1 : A) ⊗ₜ ExteriorAlgebra.ιMulti R n m := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  have h1 : (List.ofFn (⇑(Φ R A M) ∘ fun i => ExteriorAlgebra.ι A ((1 : A) ⊗ₜ[R] m i))) =
      (List.ofFn fun i => ExteriorAlgebra.ι R (m i)).map
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := ExteriorAlgebra R M)) := by
    rw [List.map_ofFn]
    congr 1
  rw [h1, List.prod_hom, Algebra.TensorProduct.includeRight_apply]

lemma ofBC_ιMulti_one_tmul (m : Fin n → M) :
    ofBC R A M n (exteriorPower.ιMulti A n (fun i => (1 : A) ⊗ₜ[R] m i)) =
      (1 : A) ⊗ₜ exteriorPower.ιMulti R n m := by
  simp only [ofBC, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    exteriorPower.ιMulti_apply_coe, AlgHom.toLinearMap_apply]
  rw [Φ_ιMulti_one_tmul, LinearMap.baseChange_tmul, ← exteriorPower.ιMulti_apply_coe, proj_coe]

lemma ofBC_toBC (x : A ⊗[R] (⋀[R]^n M)) : ofBC R A M n (toBC R A M n x) = x := by
  suffices h : (ofBC R A M n ∘ₗ toBC R A M n) = LinearMap.id from LinearMap.congr_fun h x
  refine TensorProduct.AlgebraTensorModule.ext fun a y => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
  have key : ∀ y : ⋀[R]^n M, ofBC R A M n (toBC R A M n ((1 : A) ⊗ₜ y)) = (1 : A) ⊗ₜ y := by
    intro y
    have := exteriorPower.linearMap_ext (R := R) (n := n) (M := M)
      (f := ((ofBC R A M n ∘ₗ toBC R A M n).restrictScalars R) ∘ₗ (TensorProduct.mk R A (⋀[R]^n M)
          1))
      (g := (TensorProduct.mk R A (⋀[R]^n M) 1)) ?_
    · exact LinearMap.congr_fun this y
    · ext m
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.mk_apply, LinearMap.coe_restrictScalars]
      rw [toBC_tmul_ιMulti, one_smul, ofBC_ιMulti_one_tmul]
  have : a ⊗ₜ[R] y = a • ((1 : A) ⊗ₜ[R] y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, key]

lemma span_ιMulti_one_tmul :
    Submodule.span A (Set.range fun m : Fin n → M =>
      exteriorPower.ιMulti A n (fun i => (1 : A) ⊗ₜ[R] m i)) = ⊤ := by
  have hs : Submodule.span A (Set.range fun m : M => (1 : A) ⊗ₜ[R] m) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.inductionOn with
    | tmul a m =>
      have : a ⊗ₜ[R] m = a • ((1 : A) ⊗ₜ[R] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have h := exteriorPower.ιMulti_span_of_span A n (A ⊗[R] M) hs
  rw [eq_top_iff, ← h, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  have hm : ∀ i, ∃ m : M, (1 : A) ⊗ₜ[R] m = a i := fun i => ha ⟨i, rfl⟩
  choose m hm using hm
  refine Submodule.subset_span ⟨m, ?_⟩
  simp only [hm]

lemma toBC_surjective : Function.Surjective (toBC R A M n) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_ιMulti_one_tmul, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact ⟨(1 : A) ⊗ₜ exteriorPower.ιMulti R n m, by rw [toBC_tmul_ιMulti, one_smul]⟩

lemma toBC_bijective : Function.Bijective (toBC R A M n) :=
  ⟨fun x y h => by rw [← ofBC_toBC R A M n x, h, ofBC_toBC], toBC_surjective R A M n⟩

end ExteriorPowerBaseChange

end ExteriorBaseChange
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ExteriorBaseChange
open scoped TensorProduct
theorem exteriorPower.exists_linearEquiv_baseChange
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    ∃ e : A ⊗[R] (⋀[R]^n M) ≃ₗ[A] ⋀[A]^n (A ⊗[R] M),
      ∀ (a : A) (m : Fin n → M),
        e (a ⊗ₜ exteriorPower.ιMulti R n m) =
          a • exteriorPower.ιMulti A n (fun i => (1 : A) ⊗ₜ[R] m i) :=
  ⟨LinearEquiv.ofBijective _ (ExteriorPowerBaseChange.toBC_bijective R A M n),
    fun a m => ExteriorPowerBaseChange.toBC_tmul_ιMulti R A M n a m⟩
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace ImperfectDifferentials
universe u

open Polynomial IntermediateField

end ImperfectDifferentials
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ImperfectDifferentials
universe u
open Polynomial IntermediateField
theorem KaehlerDifferential.D_ne_zero_of_forall_pow_ne
    {k : Type u} [Field k] (p : ℕ) (hp : p.Prime) [ExpChar k p]
    (c : k) (hc : ∀ b : k, b ^ p ≠ c) :
    KaehlerDifferential.D (⊥ : Subfield k) k c ≠ 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hchark : CharP k p := by
    cases ‹ExpChar k p› with
    | zero => exact absurd hp Nat.not_prime_one
    | prime hprime => assumption
  set 𝒮 : Set (Set k) := {F | (∃ F' : Subfield k, (F' : Set k) = F) ∧ (∀ y : k, y ^ p ∈ F) ∧ c ∉ F}
      with h𝒮
  set F₀ : Subfield k := (frobenius k p).fieldRange with hF₀
  have hF₀S : (F₀ : Set k) ∈ 𝒮 := by
    refine ⟨⟨F₀, rfl⟩, fun y => ⟨y, frobenius_def p y⟩, ?_⟩
    rintro ⟨b, hb⟩
    exact hc b (by rw [← hb, frobenius_def])
  have hchain : ∀ C ⊆ 𝒮, IsChain (fun x1 x2 => x1 ⊆ x2) C → C.Nonempty → ∃ ub ∈ 𝒮, ∀ s ∈ C, s ⊆ ub
      := by
    intro C hC hCc hCne
    let T : Set (Subfield k) := {F' | (F' : Set k) ∈ C}
    have hTne : T.Nonempty := by
      obtain ⟨s, hs⟩ := hCne
      obtain ⟨⟨F', rfl⟩, -, -⟩ := hC hs
      exact ⟨F', hs⟩
    have hTdir : DirectedOn (fun x1 x2 => x1 ≤ x2) T := by
      rintro F₁ h₁ F₂ h₂
      rcases hCc.total h₁ h₂ with h | h
      · exact ⟨F₂, h₂, SetLike.coe_subset_coe.mp h, le_rfl⟩
      · exact ⟨F₁, h₁, le_rfl, SetLike.coe_subset_coe.mp h⟩
    have hcoe : ((sSup T : Subfield k) : Set k) = ⋃ s ∈ T, (s : Set k) :=
        Subfield.coe_sSup_of_directedOn hTne hTdir
    refine ⟨(sSup T : Subfield k), ⟨⟨_, rfl⟩, ?_, ?_⟩, ?_⟩
    · intro y
      obtain ⟨F', hF'⟩ := hTne
      obtain ⟨-, hpow, -⟩ := hC hF'
      rw [hcoe]; exact Set.mem_biUnion hF' (hpow y)
    · intro hcm
      rw [hcoe] at hcm
      obtain ⟨F', hF', hcF'⟩ := Set.mem_iUnion₂.mp hcm
      exact (hC hF').2.2 hcF'
    · intro s hs
      obtain ⟨⟨F', rfl⟩, -, -⟩ := hC hs
      rw [hcoe]
      exact Set.subset_biUnion_of_mem (u := fun x : Subfield k => (x : Set k)) hs
  obtain ⟨Fset, -, hFmax⟩ := zorn_subset_nonempty 𝒮 hchain _ hF₀S
  obtain ⟨⟨F, rfl⟩, hFpow, hcF⟩ := hFmax.prop
  have hpF : ((p : ℕ) : F) = 0 :=
    (algebraMap F k).injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  have hpoly : ∀ y : k, (aeval y) (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)) = 0 := by
    intro y
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hmonic : ∀ y : k, (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)).Monic := fun y =>
    (monic_X_pow p).sub_of_left (by rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by
        exact_mod_cast hp.pos))
  have hint : ∀ y : k, IsIntegral F y := fun y => ⟨_, hmonic y, by rw [← aeval_def]; exact hpoly y⟩
  have hirr : ∀ y : k, y ∉ F → Irreducible (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)) := by
    intro y hy
    rw [irreducible_X_pow_sub_C_iff_of_prime hp]
    intro b hb
    apply hy
    have hb' : ((b : F) : k) ^ p = y ^ p := by
      have hbval := congrArg F.subtype hb
      rw [map_pow] at hbval
      change (b : k) ^ p = y ^ p at hbval
      exact hbval
    rw [← frobenius_def, ← frobenius_def] at hb'
    rw [← frobenius_inj k p hb']
    exact b.2
  have hmin : ∀ y : k, y ∉ F → minpoly F y = X ^ p - C (⟨y ^ p, hFpow y⟩ : F) := fun y hy =>
    (minpoly.eq_of_irreducible_of_monic (hirr y hy) (hpoly y) (hmonic y)).symm
  have hdeg : ∀ y : k, y ∉ F → Module.finrank F F⟮y⟯ = p := by
    intro y hy
    rw [adjoin.finrank (hint y), hmin y hy, natDegree_X_pow_sub_C]
  have htop : F⟮c⟯ = ⊤ := by
    rw [eq_top_iff]
    intro a _
    by_cases ha : a ∈ F
    · exact (F⟮c⟯).algebraMap_mem ⟨a, ha⟩
    · have hca : c ∈ F⟮a⟯ := by
        by_contra hca
        have hmem : ((F⟮a⟯.toSubfield : Subfield k) : Set k) ∈ 𝒮 := by
          refine ⟨⟨_, rfl⟩, fun y => ?_, hca⟩
          exact (F⟮a⟯).algebraMap_mem ⟨y ^ p, hFpow y⟩
        have hle : (F : Set k) ⊆ ((F⟮a⟯.toSubfield : Subfield k) : Set k) := fun y hy =>
            (F⟮a⟯).algebraMap_mem ⟨y, hy⟩
        have heq := hFmax.eq_of_subset hmem hle
        have : a ∈ (F : Set k) := by rw [heq]; exact mem_adjoin_simple_self F a
        exact ha this
      have : FiniteDimensional F F⟮a⟯ := adjoin.finiteDimensional (hint a)
      have hle : F⟮c⟯ ≤ F⟮a⟯ := adjoin_simple_le_iff.mpr hca
      have heq : F⟮c⟯ = F⟮a⟯ := eq_of_le_of_finrank_eq hle (by rw [hdeg c hcF, hdeg a ha])
      rw [heq]; exact mem_adjoin_simple_self F a
  have hDF : KaehlerDifferential.D F k c ≠ 0 := by
    intro h0
    have hall : ∀ x : k, KaehlerDifferential.D F k x = 0 := by
      intro x
      have hx : x ∈ (F⟮c⟯).toSubalgebra := by rw [htop]; exact Algebra.mem_top
      rw [adjoin_simple_toSubalgebra_of_isAlgebraic (hint c).isAlgebraic,
          Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨f, rfl⟩ := hx
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, h0, smul_zero]
    have hsub : Subsingleton Ω[k⁄F] := by
      have htop' := KaehlerDifferential.span_range_derivation F k
      have hbot : (⊤ : Submodule k Ω[k⁄F]) = ⊥ := by
        rw [← htop', Submodule.span_eq_bot]
        rintro _ ⟨x, rfl⟩; exact hall x
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊤ : Submodule k Ω[k⁄F]) := Submodule.mem_top
      have hb : b ∈ (⊤ : Submodule k Ω[k⁄F]) := Submodule.mem_top
      rw [hbot, Submodule.mem_bot] at ha hb
      rw [ha, hb]
    have : Algebra.FormallyUnramified F k := ⟨hsub⟩
    have hfr : Module.finrank F k = p := by
      rw [← IntermediateField.finrank_top', ← htop, hdeg c hcF]
    have : Module.Finite F k := Module.finite_of_finrank_pos (by rw [hfr]; exact hp.pos)
    have : Algebra.EssFiniteType F k := inferInstance
    have : Algebra.FormallyEtale F k :=
      Algebra.FormallyEtale.of_formallyUnramified_of_field F k
    have hsep : Algebra.IsSeparable F k := (Algebra.FormallyEtale.iff_isSeparable F k).mp ‹_›
    have hcsep : IsSeparable F c := Algebra.IsSeparable.isSeparable F c
    rw [IsSeparable, hmin c hcF, Polynomial.Separable] at hcsep
    have hder : derivative (X ^ p - C (⟨c ^ p, hFpow c⟩ : F)) = 0 := by
      rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, hpF, C_0, zero_mul]
    rw [hder, isCoprime_zero_right] at hcsep
    have h1 := natDegree_eq_zero_of_isUnit hcsep
    rw [natDegree_X_pow_sub_C] at h1
    exact hp.ne_zero h1
  let : Algebra (⊥ : Subfield k) F := (Subfield.inclusion (bot_le : (⊥ : Subfield k) ≤ F)).toAlgebra
  have : IsScalarTower (⊥ : Subfield k) F k := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  intro h0
  apply hDF
  have := KaehlerDifferential.map_D (⊥ : Subfield k) F k k c
  rw [h0, map_zero, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this.symm
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace ExteriorLocalization
open scoped TensorProduct

end ExteriorLocalization
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ExteriorLocalization
open scoped TensorProduct
theorem IsLocalizedModule.of_forall_apply_iotaMulti_eq
    {R : Type*} [CommRing R] (S : Submonoid R) (A : Type*) [CommRing A] [Algebra R A]
        [IsLocalization S A]
    {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : M →ₗ[R] N) [IsLocalizedModule S f] (n : ℕ)
    (F : ⋀[R]^n M →ₗ[R] ⋀[A]^n N)
    (hF : ∀ m : Fin n → M, F (exteriorPower.ιMulti R n m) = exteriorPower.ιMulti A n (fun i => f (m
        i))) :
    IsLocalizedModule S F := by
  classical
  have hf : IsBaseChange A f := (isLocalizedModule_iff_isBaseChange S A f).mp inferInstance
  rw [isLocalizedModule_iff_isBaseChange S A]
  obtain ⟨e₁, he₁⟩ := exteriorPower.exists_linearEquiv_baseChange R A M n
  let g : A ⊗[R] M ≃ₗ[A] N := hf.equiv
  let e₂ : ⋀[A]^n (A ⊗[R] M) ≃ₗ[A] ⋀[A]^n N :=
    LinearEquiv.ofLinearMap (exteriorPower.map n g.toLinearMap) (exteriorPower.map n
        g.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
      (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])
  refine IsBaseChange.of_equiv (e₁.trans e₂) fun x => ?_
  have key : ∀ x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := M))),
      (e₁.trans e₂) ((1 : A) ⊗ₜ[R] x) = F x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      rw [LinearEquiv.trans_apply, he₁, one_smul, hF]
      change exteriorPower.map n g.toLinearMap (exteriorPower.ιMulti A n fun i => (1 : A) ⊗ₜ[R] m
          i) = _
      rw [exteriorPower.map_apply_ιMulti]
      congr 1
      funext i
      change hf.equiv ((1 : A) ⊗ₜ[R] m i) = f (m i)
      rw [IsBaseChange.equiv_tmul, one_smul]
    | zero => rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add, map_add, map_add, hy, hz]
    | smul r y _ hy =>
      rw [map_smul, ← hy, TensorProduct.tmul_smul, ← algebraMap_smul A r ((1 : A) ⊗ₜ[R] y),
          map_smul,
        algebraMap_smul]
  exact key x (by rw [exteriorPower.ιMulti_span]; trivial)
end
end

end Src_DotTwoNeronPort025

section Src_DotTwoNeronPort139

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace AlgebraicGeometry

namespace DescentAction

variable {S S' : Scheme.{u}} (s : S' ⟶ S) {X' : Scheme.{u}} (x' : X' ⟶ S')

noncomputable def unitMap : X' ⟶ pullback (x' ≫ s) s :=
  pullback.lift (𝟙 X') x' (by rw [Category.id_comp])

noncomputable def proj₁₃ :
    pullback (pullback.snd (x' ≫ s) s ≫ s) s ⟶ pullback (x' ≫ s) s :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition]; exact pullback.condition)

@[simp]
theorem unitMap_fst : unitMap s x' ≫ pullback.fst _ _ = 𝟙 X' :=
  pullback.lift_fst _ _ _

@[simp]
theorem unitMap_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    unitMap s x' ≫ pullback.fst _ _ ≫ hra = hra := by
  have w : unitMap s x' ≫ pullback.fst _ _ = 𝟙 X' := by apply unitMap_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem unitMap_snd : unitMap s x' ≫ pullback.snd _ _ = x' :=
  pullback.lift_snd _ _ _

@[simp]
theorem unitMap_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    unitMap s x' ≫ pullback.snd _ _ ≫ hra = x' ≫ hra := by
  have w : unitMap s x' ≫ pullback.snd _ _ = x' := by apply unitMap_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem proj₁₃_fst :
    proj₁₃ s x' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _

@[simp]
theorem proj₁₃_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    proj₁₃ s x' ≫ pullback.fst _ _ ≫ hra = pullback.fst _ _ ≫ pullback.fst _ _ ≫ hra := by
  have w : proj₁₃ s x' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := by apply proj₁₃_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem proj₁₃_snd : proj₁₃ s x' ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[simp]
theorem proj₁₃_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    proj₁₃ s x' ≫ pullback.snd _ _ ≫ hra = pullback.snd _ _ ≫ hra := by
  have w : proj₁₃ s x' ≫ pullback.snd _ _ = pullback.snd _ _ := by apply proj₁₃_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

noncomputable def toTriple : pullback (x' ≫ s) s ⟶ pullback (pullback.snd (x' ≫ s) s ≫ s) s :=
  pullback.lift (𝟙 _) (pullback.fst _ _ ≫ x')
    (by rw [Category.id_comp, Category.assoc]; exact pullback.condition.symm)

@[simp]
theorem toTriple_fst : toTriple s x' ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[simp]
theorem toTriple_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    toTriple s x' ≫ pullback.fst _ _ ≫ hra = hra := by
  have w : toTriple s x' ≫ pullback.fst _ _ = 𝟙 _ := by apply toTriple_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem toTriple_snd : toTriple s x' ≫ pullback.snd _ _ = pullback.fst _
  _ ≫ x' :=
  pullback.lift_snd _ _ _

@[simp]
theorem toTriple_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    toTriple s x' ≫ pullback.snd _ _ ≫ hra = pullback.fst _ _ ≫ x' ≫ hra := by
  have w : toTriple s x' ≫ pullback.snd _ _ = pullback.fst _ _ ≫ x' := by apply toTriple_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem toTriple_proj₁₃ : toTriple s x' ≫ proj₁₃ s x' = pullback.fst _ _ ≫ unitMap s x' := by
  apply pullback.hom_ext
  · rw [Category.assoc, proj₁₃_fst, toTriple_fst_assoc, Category.assoc, unitMap_fst,
      Category.comp_id]
  · rw [Category.assoc, proj₁₃_snd, toTriple_snd, Category.assoc, unitMap_snd]

variable {s x'} in

noncomputable def actMap (act : pullback (x' ≫ s) s ⟶ X') (h : act ≫ x' = pullback.snd _ _) :
    pullback (pullback.snd (x' ≫ s) s ≫ s) s ⟶ pullback (x' ≫ s) s :=
  pullback.lift (pullback.fst _ _ ≫ act) (pullback.snd _ _)
    (by have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [Category.assoc, hra1]; exact pullback.condition)

variable {s x'} in
@[simp]
theorem actMap_fst (act : pullback (x' ≫ s) s ⟶ X') (h : act ≫ x' =
  pullback.snd _ _) :
    actMap act h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ act := pullback.lift_fst _ _ _

@[simp]
theorem actMap_fst_assoc (act : pullback (x' ≫ s) s ⟶ X') (h : act ≫ x' =
  pullback.snd _ _) {Zra : _} (hra : _ ⟶ Zra) :
    actMap act h ≫ pullback.fst _ _ ≫ hra = pullback.fst _ _ ≫ act ≫ hra := by
  have w : actMap act h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ act := by apply actMap_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

variable {s x'} in
@[simp]
theorem actMap_snd (act : pullback (x' ≫ s) s ⟶ X') (h : act ≫ x' =
  pullback.snd _ _) :
    actMap act h ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

@[simp]
theorem actMap_snd_assoc (act : pullback (x' ≫ s) s ⟶ X') (h : act ≫ x' =
  pullback.snd _ _) {Zra : _} (hra : _ ⟶ Zra) :
    actMap act h ≫ pullback.snd _ _ ≫ hra = pullback.snd _ _ ≫ hra := by
  have w : actMap act h ≫ pullback.snd _ _ = pullback.snd _ _ := by apply actMap_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

noncomputable def flipMap {X : Scheme.{u}} (f : X ⟶ S) :
    pullback (pullback.snd f s ≫ s) s ⟶ pullback f s :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst f s) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition]; exact pullback.condition)

@[simp]
theorem flipMap_fst {X : Scheme.{u}} (f : X ⟶ S) :
    flipMap s f ≫ pullback.fst f s = pullback.fst _ _ ≫ pullback.fst f s := pullback.lift_fst _ _ _

@[simp]
theorem flipMap_fst_assoc {X : Scheme.{u}} (f : X ⟶ S) {Zra : _} (hra : _ ⟶ Zra) :
    flipMap s f ≫ pullback.fst f s ≫ hra = pullback.fst _ _ ≫ pullback.fst f s ≫ hra := by
  have w : flipMap s f ≫ pullback.fst f s = pullback.fst _ _ ≫ pullback.fst f s := by apply flipMap_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem flipMap_snd {X : Scheme.{u}} (f : X ⟶ S) :
    flipMap s f ≫ pullback.snd f s = pullback.snd _ _ := pullback.lift_snd _ _ _

@[simp]
theorem flipMap_snd_assoc {X : Scheme.{u}} (f : X ⟶ S) {Zra : _} (hra : _ ⟶ Zra) :
    flipMap s f ≫ pullback.snd f s ≫ hra = pullback.snd _ _ ≫ hra := by
  have w : flipMap s f ≫ pullback.snd f s = pullback.snd _ _ := by apply flipMap_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

end DescentAction

structure DescentAction {S S' : Scheme.{u}} (s : S' ⟶ S) {X' : Scheme.{u}} (x' : X' ⟶ S') where

  act : pullback (x' ≫ s) s ⟶ X'

  act_comp : act ≫ x' = pullback.snd _ _

  unit_act : DescentAction.unitMap s x' ≫ act = 𝟙 X'

  trans : DescentAction.actMap act act_comp ≫ act = DescentAction.proj₁₃ s x' ≫ act

namespace DescentAction

variable {S S' : Scheme.{u}} (s : S' ⟶ S)

noncomputable def canonical {X : Scheme.{u}} (f : X ⟶ S) : DescentAction s (pullback.snd f s) where
  act := flipMap s f
  act_comp := flipMap_snd s f
  unit_act := by
    apply pullback.hom_ext
    · rw [Category.assoc, flipMap_fst, unitMap_fst_assoc, Category.id_comp]
    · rw [Category.assoc, flipMap_snd, unitMap_snd, Category.id_comp]
  trans := by
    apply pullback.hom_ext
    · rw [Category.assoc, flipMap_fst, actMap_fst_assoc, flipMap_fst, Category.assoc, flipMap_fst,
        proj₁₃_fst_assoc]
    · rw [Category.assoc, flipMap_snd, actMap_snd, Category.assoc, flipMap_snd, proj₁₃_snd]

variable {s} in

def Effective {X' : Scheme.{u}} {x' : X' ⟶ S'} (A : DescentAction s x') : Prop :=
  ∃ (X : Scheme.{u}) (f : X ⟶ S) (e : pullback f s ≅ X') (he : e.hom ≫ x' = pullback.snd f s),
    pullback.map (pullback.snd f s ≫ s) s (x' ≫ s) s e.hom (𝟙 S') (𝟙 S)
        (by rw [Category.comp_id, ← Category.assoc, he])
        (by rw [Category.comp_id, Category.id_comp]) ≫ A.act =
      (canonical s f).act ≫ e.hom

end DescentAction

namespace DescentAction

variable {S S' : Scheme.{u}} {s : S' ⟶ S} {X' : Scheme.{u}} {x' : X' ⟶ S'} (A : DescentAction s x')

noncomputable def invol : pullback (x' ≫ s) s ⟶ pullback (x' ≫ s) s :=
  pullback.lift A.act (pullback.fst _ _ ≫ x')
    (by have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ A.act_comp; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [hra2, Category.assoc]; exact pullback.condition.symm)

@[simp]
theorem invol_fst : A.invol ≫ pullback.fst _ _ = A.act :=
  pullback.lift_fst _ _ _

@[simp]
theorem invol_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    A.invol ≫ pullback.fst _ _ ≫ hra = A.act ≫ hra := by
  have w : A.invol ≫ pullback.fst _ _ = A.act := by apply invol_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem invol_snd : A.invol ≫ pullback.snd _ _ = pullback.fst _ _ ≫ x' :=
  pullback.lift_snd _ _ _

@[simp]
theorem invol_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    A.invol ≫ pullback.snd _ _ ≫ hra = pullback.fst _ _ ≫ x' ≫ hra := by
  have w : A.invol ≫ pullback.snd _ _ = pullback.fst _ _ ≫ x' := by apply invol_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem toTriple_actMap : toTriple s x' ≫ actMap A.act A.act_comp = A.invol := by
  apply pullback.hom_ext
  · rw [Category.assoc, actMap_fst, toTriple_fst_assoc, invol_fst]
  · rw [Category.assoc, actMap_snd, toTriple_snd, invol_snd]

@[simp]
theorem invol_act : A.invol ≫ A.act = pullback.fst _ _ := by
  rw [← toTriple_actMap, Category.assoc, A.trans, ← Category.assoc, toTriple_proj₁₃,
    Category.assoc, A.unit_act,
    Category.comp_id]

@[simp]
theorem invol_act_assoc {Zra : _} (hra : _ ⟶ Zra) :
    A.invol ≫ A.act ≫ hra = pullback.fst _ _ ≫ hra := by
  have w : A.invol ≫ A.act = pullback.fst _ _ := by apply invol_act <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem invol_invol : A.invol ≫ A.invol = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, invol_fst, invol_act, Category.id_comp]
  · rw [Category.assoc, invol_snd, invol_fst_assoc, A.act_comp, Category.id_comp]

@[simp]
theorem invol_invol_assoc {Zra : _} (hra : _ ⟶ Zra) :
    A.invol ≫ A.invol ≫ hra = hra := by
  have w : A.invol ≫ A.invol = 𝟙 _ := by apply invol_invol <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

noncomputable def involIso : pullback (x' ≫ s) s ≅ pullback (x' ≫ s) s :=
  ⟨A.invol, A.invol, A.invol_invol, A.invol_invol⟩

theorem act_eq_invol_fst : A.act = A.involIso.hom ≫ pullback.fst _ _ := (A.invol_fst).symm

theorem hom_ext {T : Scheme.{u}} {a b : T ⟶ pullback (x' ≫ s) s} (h₁ : a ≫ pullback.fst _ _ = b ≫
  pullback.fst _ _)
    (h₂ : a ≫ A.act = b ≫ A.act) : a = b := by
  apply pullback.hom_ext h₁
  have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra3); rw [← A.act_comp, hra3]

theorem equivalence (T : Scheme.{u}) :
    Equivalence fun x y : T ⟶ X' => ∃ φ : T ⟶ pullback (x' ≫ s) s, φ ≫ pullback.fst _ _ = x
      ∧ φ ≫ A.act = y where
  refl x := ⟨x ≫ unitMap s x', by rw [Category.assoc, unitMap_fst, Category.comp_id],
    by rw [Category.assoc, A.unit_act, Category.comp_id]⟩
  symm := by
    rintro x y ⟨φ, hφ, hφ'⟩
    exact ⟨φ ≫ A.invol,
      by rw [Category.assoc, invol_fst, hφ'], by rw [Category.assoc, invol_act, hφ]⟩
  trans := by
    rintro x y z ⟨φ, hφ, hφ'⟩ ⟨ψ, hψ, hψ'⟩
    have w : φ ≫ pullback.snd (x' ≫ s) s ≫ s = (ψ ≫ pullback.snd (x' ≫ s) s) ≫ s := by
      have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hψ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra4); have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hφ'; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra5); have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ A.act_comp; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra6); rw [Category.assoc, ← pullback.condition, hra4, ← hra5, hra6,
        pullback.condition]
    let k : T ⟶ pullback (pullback.snd (x' ≫ s) s ≫ s) s := pullback.lift φ (ψ ≫ pullback.snd _ _) w
    have hk₁ : k ≫ actMap A.act A.act_comp = ψ := by
      apply pullback.hom_ext
      · rw [Category.assoc, actMap_fst, pullback.lift_fst_assoc, hφ', hψ]
      · rw [Category.assoc, actMap_snd, pullback.lift_snd]
    refine ⟨k ≫ proj₁₃ s x', by rw [Category.assoc, proj₁₃_fst, pullback.lift_fst_assoc, hφ], ?_⟩
    rw [Category.assoc, ← A.trans, ← Category.assoc, hk₁, hψ']

end DescentAction

namespace DescentAction

section repAct

variable {S S' : Scheme.{u}} (s : S' ⟶ S) (G : (Over S)ᵒᵖ ⥤ Type (u + 1)) {X' : Scheme.{u}} (x' :
  X' ⟶ S')
  (hX' : ((Over.map s).op ⋙ G).RepresentableBy (Over.mk x'))

noncomputable def fstOver : (Over.map s).obj (Over.mk (pullback.snd (x' ≫ s) s)) ⟶ (Over.map s).obj
  (Over.mk x') :=
  Over.homMk (pullback.fst (x' ≫ s) s) pullback.condition

noncomputable def univ : G.obj (op ((Over.map s).obj (Over.mk x'))) := hX'.homEquiv (𝟙 (Over.mk x'))

noncomputable def repActOver : Over.mk (pullback.snd (x' ≫ s) s) ⟶ Over.mk x' :=
  hX'.homEquiv.symm (G.map (fstOver s x').op (univ s G x' hX'))

noncomputable def repAct : pullback (x' ≫ s) s ⟶ X' := (repActOver s G x' hX').left

theorem repAct_comp : repAct s G x' hX' ≫ x' = pullback.snd _ _ := Over.w _

theorem map_repActOver_univ :
    G.map ((Over.map s).map (repActOver s G x' hX')).op (univ s G x' hX') =
      G.map (fstOver s x').op (univ s G x' hX') := by
  have h := hX'.homEquiv_comp (repActOver s G x' hX') (𝟙 _)
  rw [Category.comp_id] at h
  have h' : hX'.homEquiv (repActOver s G x' hX') = G.map (fstOver s x').op (univ s G x' hX') := by
    rw [repActOver, Equiv.apply_symm_apply]
  exact h.symm.trans h'

theorem homEquiv_eq_map_univ {U : Over S'} (g : U ⟶ Over.mk x') :
    hX'.homEquiv g = G.map ((Over.map s).map g).op (univ s G x' hX') := by
  have h := hX'.homEquiv_comp g (𝟙 _)
  rw [Category.comp_id] at h
  exact h

theorem unitMap_repAct : unitMap s x' ≫ repAct s G x' hX' = 𝟙 X' := by
  let υ : Over.mk x' ⟶ Over.mk (pullback.snd (x' ≫ s) s) := Over.homMk (unitMap s x') (unitMap_snd
    s x')
  have hυ : (Over.map s).map υ ≫ fstOver s x' = 𝟙 _ := by
    ext
    change unitMap s x' ≫ pullback.fst _ _ = 𝟙 _
    exact unitMap_fst s x'
  have key : υ ≫ repActOver s G x' hX' = 𝟙 _ := by
    apply hX'.homEquiv.injective
    rw [hX'.homEquiv_comp, repActOver, Equiv.apply_symm_apply]
    change G.map ((Over.map s).map υ).op (G.map (fstOver s x').op (univ s G x' hX')) = univ s G x'
      hX'
    rw [← types_comp_apply (G.map _) (G.map _), ← G.map_comp, ← op_comp, hυ, op_id, G.map_id,
      types_id_apply]
  exact congrArg (fun k => k.left) key

theorem actMap_repAct :
    actMap (repAct s G x' hX') (repAct_comp s G x' hX') ≫ repAct s G x' hX' =
      proj₁₃ s x' ≫ repAct s G x' hX' := by
  let α : Over.mk (pullback.snd (pullback.snd (x' ≫ s) s ≫ s) s) ⟶ Over.mk (pullback.snd (x' ≫ s)
    s) :=
    Over.homMk (actMap (repAct s G x' hX') (repAct_comp s G x' hX')) (actMap_snd _ (repAct_comp s G
      x' hX'))
  let π : Over.mk (pullback.snd (pullback.snd (x' ≫ s) s ≫ s) s) ⟶ Over.mk (pullback.snd (x' ≫ s)
    s) :=
    Over.homMk (proj₁₃ s x') (proj₁₃_snd s x')
  let f₁ : (Over.map s).obj (Over.mk (pullback.snd (pullback.snd (x' ≫ s) s ≫ s) s)) ⟶
      (Over.map s).obj (Over.mk (pullback.snd (x' ≫ s) s)) :=
    Over.homMk (pullback.fst _ _) pullback.condition
  have hα : (Over.map s).map α ≫ fstOver s x' = f₁ ≫ (Over.map s).map (repActOver s G x' hX') := by
    ext
    change actMap (repAct s G x' hX') (repAct_comp s G x' hX') ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ repAct s G x' hX'
    exact actMap_fst _ (repAct_comp s G x' hX')
  have hπ : (Over.map s).map π ≫ fstOver s x' = f₁ ≫ fstOver s x' := by
    ext
    change proj₁₃ s x' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _
    exact proj₁₃_fst s x'
  have key : α ≫ repActOver s G x' hX' = π ≫ repActOver s G x' hX' := by
    apply hX'.homEquiv.injective
    rw [hX'.homEquiv_comp, hX'.homEquiv_comp, repActOver, Equiv.apply_symm_apply]
    change G.map ((Over.map s).map α).op (G.map (fstOver s x').op (univ s G x' hX')) =
      G.map ((Over.map s).map π).op (G.map (fstOver s x').op (univ s G x' hX'))
    rw [← types_comp_apply (G.map _) (G.map _), ← G.map_comp, ← op_comp, hα,
      ← types_comp_apply (G.map (fstOver s x').op) (G.map _), ← G.map_comp, ← op_comp, hπ,
      op_comp, op_comp, G.map_comp, G.map_comp, types_comp_apply, types_comp_apply]
    erw [map_repActOver_univ]
  exact congrArg (fun k => k.left) key

noncomputable def ofRepresentableBy : DescentAction s x' where
  act := repAct s G x' hX'
  act_comp := repAct_comp s G x' hX'
  unit_act := unitMap_repAct s G x' hX'
  trans := actMap_repAct s G x' hX'

end repAct

end DescentAction

namespace DescentAction

section rep

variable {S S' : Scheme.{u}} (s : S' ⟶ S) (G : (Over S)ᵒᵖ ⥤ Type (u + 1)) {X' : Scheme.{u}} (x' :
  X' ⟶ S')
  (hX' : ((Over.map s).op ⋙ G).RepresentableBy (Over.mk x'))
  {X : Scheme.{u}} (f : X ⟶ S) (e : pullback f s ≅ X') (he : e.hom ≫ x' = pullback.snd f s)

noncomputable def cover : (Over.map s).obj (Over.mk (pullback.snd f s)) ⟶ Over.mk f :=
  Over.homMk (pullback.fst f s) pullback.condition

theorem counit_app_eq_cover : (Over.mapPullbackAdj s).counit.app (Over.mk f) = cover s f := by
  ext
  simp [cover]

noncomputable def eOver : Over.mk (pullback.snd f s) ≅ Over.mk x' := Over.isoMk e he

noncomputable def univBC : G.obj (op ((Over.map s).obj (Over.mk (pullback.snd f s)))) :=
  G.map ((Over.map s).map (eOver s x' f e he).hom).op (univ s G x' hX')

noncomputable def eRel : pullback (pullback.snd f s ≫ s) s ⟶ pullback (x' ≫ s) s :=
  pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ← Category.assoc, he])
    (by rw [Category.comp_id, Category.id_comp])

@[simp]
theorem eRel_fst : eRel s x' f e he ≫ pullback.fst _ _ = pullback.fst _ _
  ≫ e.hom :=
  pullback.lift_fst _ _ _

@[simp]
theorem eRel_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    eRel s x' f e he ≫ pullback.fst _ _ ≫ hra = pullback.fst _ _ ≫ e.hom ≫ hra := by
  have w : eRel s x' f e he ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e.hom := by apply eRel_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem eRel_snd : eRel s x' f e he ≫ pullback.snd _ _ = pullback.snd _ _
  :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

@[simp]
theorem eRel_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    eRel s x' f e he ≫ pullback.snd _ _ ≫ hra = pullback.snd _ _ ≫ hra := by
  have w : eRel s x' f e he ≫ pullback.snd _ _ = pullback.snd _ _ := by apply eRel_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem univBC_compatible
    (hcompat : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫ e.hom)
    {Z : Over S} (p₁ p₂ : Z ⟶ (Over.map s).obj (Over.mk (pullback.snd f s)))
    (hp : p₁ ≫ cover s f = p₂ ≫ cover s f) :
    G.map p₁.op (univBC s G x' hX' f e he) = G.map p₂.op (univBC s G x' hX' f e he) := by
  let XS : Over S := (Over.map s).obj (Over.mk (pullback.snd f s))
  let ES : Over S := (Over.map s).obj (Over.mk (pullback.snd (pullback.snd f s ≫ s) s))
  let ES' : Over S := (Over.map s).obj (Over.mk (pullback.snd (x' ≫ s) s))
  have hp' : p₁.left ≫ pullback.fst f s = p₂.left ≫ pullback.fst f s := congrArg (fun k => k.left)
    hp
  let r : Z.left ⟶ pullback (pullback.snd f s ≫ s) s :=
    pullback.lift p₁.left (p₂.left ≫ pullback.snd f s)
      ((Over.w p₁).trans ((Over.w p₂).symm.trans (Category.assoc _ _ _).symm))
  let rS : Z ⟶ ES := Over.homMk r (by
    change r ≫ pullback.snd _ _ ≫ s = Z.hom
    rw [pullback.lift_snd_assoc, Category.assoc]
    exact Over.w p₂)
  let fstS : ES ⟶ XS := Over.homMk (pullback.fst _ _) pullback.condition
  let flipS : ES ⟶ XS := Over.homMk (flipMap s f) (by
    change flipMap s f ≫ pullback.snd f s ≫ s = pullback.snd _ _ ≫ s
    rw [flipMap_snd_assoc])
  have h₁ : p₁ = rS ≫ fstS := by
    ext
    exact (pullback.lift_fst _ _ _).symm
  have h₂ : p₂ = rS ≫ flipS := by
    ext
    change p₂.left = r ≫ flipMap s f
    apply pullback.hom_ext
    · rw [Category.assoc, flipMap_fst, pullback.lift_fst_assoc]
      exact hp'.symm
    · rw [Category.assoc, flipMap_snd]
      exact (pullback.lift_snd _ _ _).symm
  let eS : XS ⟶ (Over.map s).obj (Over.mk x') := (Over.map s).map (eOver s x' f e he).hom
  let eRelS : ES ⟶ ES' := Over.homMk (eRel s x' f e he) (by
    change eRel s x' f e he ≫ pullback.snd _ _ ≫ s = pullback.snd _ _ ≫ s
    rw [eRel_snd_assoc])
  have h₃ : fstS ≫ eS = eRelS ≫ fstOver s x' := by
    ext
    change pullback.fst _ _ ≫ e.hom = eRel s x' f e he ≫ pullback.fst _ _
    exact (eRel_fst s x' f e he).symm
  have h₄ : flipS ≫ eS = eRelS ≫ (Over.map s).map (repActOver s G x' hX') := by
    ext
    change flipMap s f ≫ e.hom = eRel s x' f e he ≫ repAct s G x' hX'
    exact hcompat.symm
  rw [h₁, h₂, op_comp, op_comp, G.map_comp, G.map_comp, types_comp_apply, types_comp_apply]
  congr 1
  change G.map fstS.op (G.map eS.op (univ s G x' hX')) = G.map flipS.op (G.map eS.op (univ s G x'
    hX'))
  rw [← types_comp_apply (G.map eS.op) (G.map fstS.op), ← G.map_comp, ← op_comp, h₃,
    ← types_comp_apply (G.map eS.op) (G.map flipS.op), ← G.map_comp, ← op_comp, h₄,
    op_comp, op_comp, G.map_comp, G.map_comp, types_comp_apply, types_comp_apply,
      map_repActOver_univ]

theorem existsUnique_univX (hG : Presieve.IsSheafFor G (Presieve.singleton (cover s f)))
    (hcompat : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫ e.hom) :
    ∃! ζ : G.obj (op (Over.mk f)), G.map (cover s f).op ζ = univBC s G x' hX' f e he :=
  (Presieve.isSheafFor_singleton.1 hG) _ (fun p₁ p₂ hp => univBC_compatible s G x' hX' f e he
    hcompat p₁ p₂ hp)

noncomputable def coverT (T : Over S) : (Over.map s).obj ((Over.pullback s).obj T) ⟶ T :=
  Over.homMk (pullback.fst T.hom s) pullback.condition

theorem counit_app_eq_coverT (T : Over S) : (Over.mapPullbackAdj s).counit.app T = coverT s T := by
  ext
  simp [coverT]

theorem hom_mk_w {T : Over S} (m : T ⟶ Over.mk f) : m.left ≫ f = T.hom := Over.w m

noncomputable def bc {T : Over S} (m : T ⟶ Over.mk f) : (Over.pullback s).obj T ⟶ Over.mk x' :=
  (Over.pullback s).map m ≫ (eOver s x' f e he).hom

theorem bc_left {T : Over S} (m : T ⟶ Over.mk f) :
    (bc s x' f e he m).left = pullback.lift (pullback.fst T.hom s ≫ m.left) (pullback.snd T.hom s)
      (by rw [Category.assoc, hom_mk_w]; exact pullback.condition) ≫ e.hom := rfl

theorem coverT_comp {T : Over S} (m : T ⟶ Over.mk f) :
    coverT s T ≫ m = (Over.map s).map ((Over.pullback s).map m) ≫ cover s f := by
  ext
  change pullback.fst T.hom s ≫ m.left = pullback.lift (pullback.fst T.hom s ≫ m.left)
    (pullback.snd T.hom s) _ ≫
    pullback.fst f s
  exact (pullback.lift_fst _ _ _).symm

noncomputable abbrev leftHom {T : Over S} (n : (Over.pullback s).obj T ⟶ Over.mk x') : pullback
  T.hom s ⟶ X' := n.left

theorem leftHom_comp {T : Over S} (n : (Over.pullback s).obj T ⟶ Over.mk x') :
    leftHom s x' n ≫ x' = pullback.snd T.hom s := Over.w n

noncomputable def nRel {T : Over S} (n : (Over.pullback s).obj T ⟶ Over.mk x') :
    pullback (pullback.snd T.hom s ≫ s) s ⟶ pullback (x' ≫ s) s :=
  pullback.map _ _ _ _ (leftHom s x' n) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Category.assoc, leftHom_comp s x' n])
    (by rw [Category.comp_id, Category.id_comp])

theorem nRel_fst {T : Over S} (n : (Over.pullback s).obj T ⟶ Over.mk x') :
    nRel s x' n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ leftHom s x' n := pullback.lift_fst _ _ _
theorem nRel_snd {T : Over S} (n : (Over.pullback s).obj T ⟶ Over.mk x') :
    nRel s x' n ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans
      (Category.comp_id _)

theorem flipMap_comp_leftHom {T : Over S} (z : G.obj (op T)) :
    flipMap s T.hom ≫ leftHom s x' (hX'.homEquiv.symm (G.map (coverT s T).op z)) =
      nRel s x' (hX'.homEquiv.symm (G.map (coverT s T).op z)) ≫ repAct s G x' hX' := by
  set n := hX'.homEquiv.symm (G.map (coverT s T).op z) with hn
  have hz : hX'.homEquiv n = G.map (coverT s T).op z := Equiv.apply_symm_apply _ _
  let ET : Over S' := Over.mk (pullback.snd (pullback.snd T.hom s ≫ s) s)
  let flipO : ET ⟶ (Over.pullback s).obj T := Over.homMk (flipMap s T.hom) (flipMap_snd s T.hom)
  let nRelO : ET ⟶ Over.mk (pullback.snd (x' ≫ s) s) := Over.homMk (nRel s x' n) (nRel_snd s x' n)
  let fstTS : (Over.map s).obj ET ⟶ (Over.map s).obj ((Over.pullback s).obj T) :=
    Over.homMk (pullback.fst _ _) pullback.condition
  have h₁ : (Over.map s).map flipO ≫ coverT s T = fstTS ≫ coverT s T := by
    ext
    change flipMap s T.hom ≫ pullback.fst T.hom s = pullback.fst _ _ ≫ pullback.fst T.hom s
    exact flipMap_fst s T.hom
  have h₂ : (Over.map s).map nRelO ≫ fstOver s x' = fstTS ≫ (Over.map s).map n := by
    ext
    change nRel s x' n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ leftHom s x' n
    exact nRel_fst s x' n
  have key : flipO ≫ n = nRelO ≫ repActOver s G x' hX' := by
    apply hX'.homEquiv.injective
    rw [hX'.homEquiv_comp, hX'.homEquiv_comp, hz, repActOver, Equiv.apply_symm_apply]
    change G.map ((Over.map s).map flipO).op (G.map (coverT s T).op z) =
      G.map ((Over.map s).map nRelO).op (G.map (fstOver s x').op (univ s G x' hX'))
    rw [← types_comp_apply (G.map _) (G.map ((Over.map s).map flipO).op), ← G.map_comp, ← op_comp,
      h₁,
      ← types_comp_apply (G.map _) (G.map ((Over.map s).map nRelO).op), ← G.map_comp, ← op_comp, h₂,
      op_comp, op_comp, G.map_comp, G.map_comp, types_comp_apply, types_comp_apply, ←
        homEquiv_eq_map_univ, hz]
  exact congrArg (fun k => k.left) key

theorem flipMap_comp_leftHom_assoc {T : Over S} (z : G.obj (op T)) {Zra : _} (hra : _ ⟶ Zra) :
    flipMap s T.hom ≫ leftHom s x' (hX'.homEquiv.symm (G.map (coverT s T).op z)) ≫ hra = nRel s x' (hX'.homEquiv.symm (G.map (coverT s T).op z)) ≫ repAct s G x' hX' ≫ hra := by
  have w : flipMap s T.hom ≫ leftHom s x' (hX'.homEquiv.symm (G.map (coverT s T).op z)) = nRel s x' (hX'.homEquiv.symm (G.map (coverT s T).op z)) ≫ repAct s G x' hX' := by apply flipMap_comp_leftHom <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem desc_condition
    (hcompat : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫ e.hom)
    {T : Over S} (z : G.obj (op T)) {W : Scheme.{u}} (g₁ g₂ : W ⟶ pullback T.hom s)
    (hg : g₁ ≫ pullback.fst T.hom s = g₂ ≫ pullback.fst T.hom s) :
    g₁ ≫ (leftHom s x' (hX'.homEquiv.symm (G.map (coverT s T).op z)) ≫ e.inv ≫ pullback.fst f s) =
      g₂ ≫ (leftHom s x' (hX'.homEquiv.symm (G.map (coverT s T).op z)) ≫ e.inv ≫ pullback.fst f s)
        := by
  set n := hX'.homEquiv.symm (G.map (coverT s T).op z) with hn
  have w : g₁ ≫ pullback.snd T.hom s ≫ s = (g₂ ≫ pullback.snd T.hom s) ≫ s := by
    have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hg; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra7); rw [Category.assoc, ← pullback.condition, hra7]
  let ρ : W ⟶ pullback (pullback.snd T.hom s ≫ s) s := pullback.lift g₁ (g₂ ≫ pullback.snd T.hom s)
    w
  have hρ₁ : g₁ = ρ ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  have hρ₂ : g₂ = ρ ≫ flipMap s T.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, flipMap_fst, pullback.lift_fst_assoc]
      exact hg.symm
    · rw [Category.assoc, flipMap_snd]
      exact (pullback.lift_snd _ _ _).symm
  have heinv : e.inv ≫ pullback.snd f s = x' := by rw [← he, Iso.inv_hom_id_assoc]
  let N : pullback T.hom s ⟶ pullback f s := leftHom s x' n ≫ e.inv
  have hN₂ : N ≫ pullback.snd f s = pullback.snd T.hom s := by
    change (leftHom s x' n ≫ e.inv) ≫ pullback.snd f s = _
    rw [Category.assoc, heinv, leftHom_comp]
  let NS : pullback (pullback.snd T.hom s ≫ s) s ⟶ pullback (pullback.snd f s ≫ s) s :=
    pullback.map _ _ _ _ N (𝟙 _) (𝟙 _) (by have hra8 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hN₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra8); rw [Category.comp_id, hra8])
      (by rw [Category.comp_id, Category.id_comp])
  have hNS₁ : NS ≫ pullback.fst _ _ = pullback.fst _ _ ≫ N := pullback.lift_fst _ _ _
  have hNS₂ : NS ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans
    (Category.comp_id _)
  have hN : NS ≫ eRel s x' f e he = nRel s x' n := by
    apply pullback.hom_ext
    · rw [Category.assoc, eRel_fst, nRel_fst, ← Category.assoc, hNS₁, Category.assoc]
      change pullback.fst _ _ ≫ (leftHom s x' n ≫ e.inv) ≫ e.hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, eRel_snd, nRel_snd, hNS₂]
  rw [hρ₁, hρ₂, Category.assoc, Category.assoc]
  congr 1
  have hra9 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hcompat; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra9); rw [flipMap_comp_leftHom_assoc, ← hN, Category.assoc, hra9, Iso.hom_inv_id_assoc]
  change _ = NS ≫ flipMap s f ≫ pullback.fst f s
  have hra10 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hNS₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra10); rw [flipMap_fst, hra10]
  simp only [N, Category.assoc]

section withζ

variable (ζ : G.obj (op (Over.mk f))) (hζ : G.map (cover s f).op ζ = univBC s G x' hX' f e he)

include hζ in
theorem map_coverT_map_eq_homEquiv_bc {T : Over S} (m : T ⟶ Over.mk f) :
    G.map (coverT s T).op (G.map m.op ζ) = hX'.homEquiv (bc s x' f e he m) := by
  have h1 := coverT_comp s f m
  calc G.map (coverT s T).op (G.map m.op ζ)
      = G.map ((Over.map s).map ((Over.pullback s).map m)).op (G.map (cover s f).op ζ) := by
        rw [← types_comp_apply (G.map m.op) (G.map _), ← G.map_comp, ← op_comp, h1, op_comp,
          G.map_comp,
          types_comp_apply]
    _ = G.map ((Over.map s).map ((Over.pullback s).map m)).op (univBC s G x' hX' f e he) :=
        congrArg (fun y => G.map ((Over.map s).map ((Over.pullback s).map m)).op y) hζ
    _ = hX'.homEquiv (bc s x' f e he m) := by
        rw [univBC, homEquiv_eq_map_univ, bc, Functor.map_comp, op_comp, G.map_comp,
          types_comp_apply]
include hζ in
theorem map_ζ_injective {T : Over S} [Epi (pullback.fst T.hom s)] {m₁ m₂ : T ⟶ Over.mk f}
    (h : G.map m₁.op ζ = G.map m₂.op ζ) : m₁ = m₂ := by
  have h' : bc s x' f e he m₁ = bc s x' f e he m₂ := by
    apply hX'.homEquiv.injective
    rw [← map_coverT_map_eq_homEquiv_bc s G x' hX' f e he ζ hζ, ← map_coverT_map_eq_homEquiv_bc s G
      x' hX' f e he ζ hζ,
      h]
  have h'' := congrArg (fun k => k.left) h'
  change (bc s x' f e he m₁).left = (bc s x' f e he m₂).left at h''
  rw [bc_left, bc_left] at h''
  have h₃ := (cancel_mono e.hom).1 h''
  have h₄ := congrArg (fun k => k ≫ pullback.fst f s) h₃
  have h₅ : pullback.fst T.hom s ≫ m₁.left = pullback.fst T.hom s ≫ m₂.left :=
    ((pullback.lift_fst _ _ _).symm.trans h₄).trans (pullback.lift_fst _ _ _)
  ext
  exact (cancel_epi (pullback.fst T.hom s)).1 h₅
include hζ in
theorem map_ζ_surjective (hcompat : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫
  e.hom)
    {T : Over S} (hsep : Presieve.IsSeparatedFor G (Presieve.singleton (coverT s T)))
    [EffectiveEpi (pullback.fst T.hom s)] (z : G.obj (op T)) :
    ∃ m : T ⟶ Over.mk f, G.map m.op ζ = z := by
  set n := hX'.homEquiv.symm (G.map (coverT s T).op z) with hn
  have hz : hX'.homEquiv n = G.map (coverT s T).op z := Equiv.apply_symm_apply _ _
  have heinv : e.inv ≫ pullback.snd f s = x' := by rw [← he, Iso.inv_hom_id_assoc]
  let N : pullback T.hom s ⟶ pullback f s := leftHom s x' n ≫ e.inv
  have hN₂ : N ≫ pullback.snd f s = pullback.snd T.hom s := by
    change (leftHom s x' n ≫ e.inv) ≫ pullback.snd f s = _
    rw [Category.assoc, heinv, leftHom_comp]
  let a : pullback T.hom s ⟶ X := leftHom s x' n ≫ e.inv ≫ pullback.fst f s
  let ml : T.left ⟶ X := EffectiveEpi.desc (pullback.fst T.hom s) a
    (fun g₁ g₂ hg => desc_condition s G x' hX' f e he hcompat z g₁ g₂ hg)
  have hml : pullback.fst T.hom s ≫ ml = a := EffectiveEpi.fac _ _ _
  have hmf : ml ≫ f = T.hom := by
    apply (cancel_epi (pullback.fst T.hom s)).1
    rw [← Category.assoc, hml]
    change ((leftHom s x' n ≫ e.inv) ≫ pullback.fst f s) ≫ f = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hN₂]
    exact pullback.condition.symm
  let m : T ⟶ Over.mk f := Over.homMk ml hmf
  have hlift : pullback.lift (pullback.fst T.hom s ≫ ml) (pullback.snd T.hom s)
      (by rw [Category.assoc, hmf]; exact pullback.condition) = N := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hml]
      change (leftHom s x' n ≫ e.inv) ≫ pullback.fst f s = N ≫ pullback.fst f s
      rfl
    · rw [pullback.lift_snd, hN₂]
  have hbc : bc s x' f e he m = n := by
    ext
    change pullback.lift (pullback.fst T.hom s ≫ ml) (pullback.snd T.hom s) _ ≫ e.hom = leftHom s
      x' n
    rw [hlift]
    change (leftHom s x' n ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨m, ?_⟩
  apply Presieve.isSeparatedFor_singleton.1 hsep
  rw [map_coverT_map_eq_homEquiv_bc s G x' hX' f e he ζ hζ, hbc, hz]

end withζ

theorem representableBy_of_compatible
    (hG : ∀ T : Over S, Presieve.IsSheafFor G (Presieve.singleton (coverT s T)))
    [∀ T : Over S, EffectiveEpi (pullback.fst T.hom s)]
    (hcompat : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫ e.hom) :
    Nonempty (G.RepresentableBy (Over.mk f)) := by
  obtain ⟨ζ, hζ, -⟩ := existsUnique_univX s G x' hX' f e he (hG (Over.mk f)) hcompat
  have hbij : ∀ T : Over S, Function.Bijective (fun m : T ⟶ Over.mk f => G.map m.op ζ) := fun T =>
    ⟨fun m₁ m₂ h => map_ζ_injective s G x' hX' f e he ζ hζ h,
      fun z => map_ζ_surjective s G x' hX' f e he ζ hζ hcompat (hG T).isSeparatedFor z⟩
  refine ⟨{ homEquiv := fun {T} => Equiv.ofBijective _ (hbij T), homEquiv_comp := ?_ }⟩
  intro T T' g m
  change G.map (g ≫ m).op ζ = G.map g.op (G.map m.op ζ)
  rw [op_comp, G.map_comp, types_comp_apply]

end rep

end DescentAction

end AlgebraicGeometry

end Src_DotTwoNeronPort139
