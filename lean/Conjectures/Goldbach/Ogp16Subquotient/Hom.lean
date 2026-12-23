import Conjectures.Goldbach.Ogp16Subquotient.Product
import Conjectures.Goldbach.Ogp16Subquotient.Rational
import Conjectures.Goldbach.Ogp15Cyclic.CycScalar

noncomputable section
namespace Subq
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj Limits Cyc
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] {A B : AbelianVariety K}

def Equiv (e : CP A →+ CP B) : Prop := ∀ σ : Gal(ℂ/K), ∀ x, σ • e x = e (σ • x)

theorem induced_smul {w : A.toOver ⟶ B.toOver} (h : Pres (A := A) (B := B) w)
    (σ : Gal(ℂ/K)) (x : CP A) : σ • induced h x = induced h (σ • x) :=
  congrArg Additive.ofMul (Category.assoc (autSpec K σ) (Additive.toMul x) w).symm

variable [CharZero K] [Countable K]

set_option maxHeartbeats 1600000 in
theorem geometric [IsAlgClosed K] {e : CP A →+ CP B} (he : Equiv e) :
    ∃ w : A.toOver ⟶ B.toOver, Pres (A := A) (B := B) w ∧
      ∀ x : CP A, Additive.toMul x ≫ w = Additive.toMul (e x) := by
  let P := abProd A B
  let l : CP P →+ CP A := induced (A := P) (B := A) (fun _ ↦ leftOut_mul A B)
  let r : CP B →+ CP P := induced (A := B) (B := P) (fun _ ↦ rightIn_mul A B)
  let t := r.comp (e.comp l)
  have ht : Equivariant P t := by
    intro σ x
    change σ • r (e (l x)) = r (e (l (σ • x)))
    rw [show σ • r (e (l x)) = r (σ • e (l x)) from induced_smul _ _ _, he σ,
      show σ • l x = l (σ • x) from induced_smul _ _ _]
  obtain ⟨v, hv, h⟩ := geometric_hom t ht
  refine ⟨leftIn A B ≫ v ≫ rightOut A B, ?_, ?_⟩
  · intro Y x y
    simp only [← Category.assoc, leftIn_mul A B]
    erw [hv Y, rightOut_mul A B]
  intro x
  let a : CP P := Additive.ofMul (Additive.toMul x ≫ leftIn A B)
  have ha : l a = x := congrArg Additive.ofMul (by
    change (Additive.toMul x ≫ leftIn A B) ≫ leftOut A B = _
    rw [Category.assoc, left_id, Category.comp_id]
    rfl)
  have eqa : (Additive.toMul x ≫ leftIn A B) ≫ v = Additive.toMul (e (l a)) ≫ rightIn A B := h a
  rw [← Category.assoc, ← Category.assoc, eqa, ha, Category.assoc, right_id, Category.comp_id]

omit [Countable K] [CharZero K] in
theorem fixed {e : CP A →+ CP B} (he : Equiv e)
    (χ : A.functionField →ₐ[K] ℂ) :
    ∃ Q : B.points (algebraMap K A.functionField), B.mapPoints χ Q = e (A.pointOfEmbedding χ) := by
  let E := A.functionField
  let : Algebra E ℂ := χ.toAlgebra
  let : IsScalarTower K E ℂ := IsScalarTower.of_algebraMap_eq' χ.comp_algebraMap.symm
  apply (mem_range_mapPoints_iff (k := E)).2
  intro σ
  apply (he (σ.restrictScalars K) _).trans
  apply congrArg e
  apply (mem_range_mapPoints_iff (k := E)).1 _ σ
  refine ⟨A.pointOfEmbedding (AlgHom.id K A.functionField), ?_⟩
  rw [mapPoints_pointOfEmbedding, AlgHom.comp_id]
  rfl

theorem extC {u v : A.toOver ⟶ B.toOver}
    (eq : ∀ x : CP A, Additive.toMul x ≫ u = Additive.toMul x ≫ v) : u = v := by
  obtain ⟨χ, _, _⟩ := generic_sum A 0
  let _ := abs_sep B
  have t := congrArg Over.Hom.left (eq (A.pointOfEmbedding χ))
  rw [Over.comp_left, Over.comp_left, generic_arrow] at t
  rw [Category.assoc, Category.assoc] at t
  apply Over.OverMorphism.ext
  exact ext_of_isDominant (A.toOver.left.fromSpecStalk (genericPoint A.toOver.left))
    ((cancel_epi (Spec.map (CommRingCat.ofHom χ.toRingHom))).mp t)

open CartesianMonoidalCategory in
theorem pres_of_eval {e : CP A →+ CP B} {w : A.toOver ⟶ B.toOver}
    (hw : ∀ x : CP A, Additive.toMul x ≫ w = Additive.toMul (e x)) : Pres (A := A) (B := B) w := by
  let l := fst A.toOver A.toOver
  let r := snd A.toOver A.toOver
  have eq : (l*r) ≫ w = (l ≫ w) * (r ≫ w) := by
    refine extC (A := abProd A A) (B := B) fun z ↦ ?_
    rw [← Category.assoc, comp_mul, comp_mul, ← Category.assoc, ← Category.assoc]
    let x : CP A := Additive.ofMul (Additive.toMul z ≫ l)
    let y : CP A := Additive.ofMul (Additive.toMul z ≫ r)
    change Additive.toMul (x+y) ≫ w = (Additive.toMul x ≫ w) * (Additive.toMul y ≫ w)
    rw [hw, hw, hw, map_add]
    rfl
  intro Y x y
  have hh := congrArg (lift x y ≫ ·) eq
  simpa only [← Category.assoc, comp_mul, l, r, lift_fst, lift_snd] using hh

set_option maxHeartbeats 2400000 in
theorem descend_hom (L : Type) [Field L] [IsAlgClosed L] [Countable L] [Algebra K L]
    [Algebra L ℂ] [IsScalarTower K L ℂ] {e : CP A →+ CP B} (he : Equiv e) :
    ∃ w : A.toOver ⟶ B.toOver, Pres (A := A) (B := B) w ∧
      ∀ x : CP A, Additive.toMul x ≫ w = Additive.toMul (e x) := by
  have := charZero_of_injective_algebraMap (algebraMap K L).injective
  let a := pointEquiv A L
  let b := pointEquiv B L
  let e' := b.toAddMonoidHom.comp (e.comp a.symm.toAddMonoidHom)
  have trans (x : CP A) : e' (a x) = b (e x) := by
    change b (e (a.symm (a x))) = _
    rw [a.symm_apply_apply]
  have acts : Equiv e' := by
    intro σ y
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [trans, ← pointEquiv_smul, ← pointEquiv_smul, trans, he]
  obtain ⟨w, _, ew⟩ := geometric acts
  let p := pullback.fst A.toOver.hom (proj K L)
  let q := pullback.fst B.toOver.hom (proj K L)
  let f := w.left ≫ q
  have hf : f ≫ B.toOver.hom = p ≫ A.toOver.hom := by
    dsimp only [f, p, q]
    erw [Category.assoc, pullback.condition, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ proj K L) (Over.w w)
  have de (x : CP A) : (Additive.toMul (e x)).left = (Additive.toMul (a x)).left ≫ f := by
    have hw := congrArg Over.Hom.left (ew (a x))
    rw [trans, Over.comp_left] at hw
    erw [show f = w.left ≫ q from rfl, ← Category.assoc, hw]
    exact congrArg Over.Hom.left (down_up B (overC K L) (Additive.toMul (e x))).symm
  obtain ⟨ψ, _, _⟩ := generic_sum (changeField A L) 0
  obtain ⟨P, hP⟩ := a.surjective ((changeField A L).pointOfEmbedding ψ)
  let t : Spec (.of ℂ) ⟶ pullback A.toOver.hom (proj K L) := (Additive.toMul (a P)).left
  have ht : IsDominant t := by
    dsimp only [t]
    erw [hP, generic_arrow]
    have hm : IsDominant (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := by
      constructor
      apply Function.Surjective.denseRange
      exact fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩
    exact (IsDominant.comp_iff (Spec.map (CommRingCat.ofHom ψ.toRingHom))
      ((changeField A L).toOver.left.fromSpecStalk (genericPoint _))).mpr inferInstance
  have hp : (Additive.toMul P).left = t ≫ p :=
    congrArg Over.Hom.left (down_up A (overC K L) (Additive.toMul P)).symm
  have : IsIntegral (pullback A.toOver.hom (proj K L)) :=
    inferInstanceAs (IsIntegral (changeField A L).toOver.left)
  obtain ⟨v, hv⟩ := geom_base_descend (Z := pullback A.toOver.hom (proj K L)) A B p f hf P t hp (by
    intro χ hχ
    obtain ⟨Q, hQ⟩ := fixed he χ
    rw [hχ] at hQ
    exact ⟨Q, hQ.symm ▸ de P⟩)
  have ev (x : CP A) : Additive.toMul x ≫ v = Additive.toMul (e x) := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, de]
    have hx : (Additive.toMul x).left = (Additive.toMul (a x)).left ≫ p :=
      congrArg Over.Hom.left (down_up A (overC K L) (Additive.toMul x)).symm
    erw [hx, Category.assoc, hv]
  exact ⟨v, pres_of_eval ev, ev⟩

end Subq
end
