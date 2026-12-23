import Conjectures.Goldbach.Ogp15Cyclic.CycMaps

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj
open scoped Classical

variable {F : Type} [Field F] {A : AbelianVariety F}

open Scheme

variable [Algebra F ℂ]

def Eval (u : A.toOver.left.PartialMap A.toOver.left) (x y : CP A) : Prop :=
  ∃ z : Spec (.of ℂ) ⟶ u.domain.toScheme,
    z ≫ u.domain.ι = (Additive.toMul x).left ∧ z ≫ u.hom = (Additive.toMul y).left

theorem eval_generic (u : A.toOver.left.PartialMap A.toOver.left)
    (χ : embC A) (y : CP A) :
    Eval u (A.pointOfEmbedding χ) y ↔
      Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ u.fromFunctionField =
      (Additive.toMul y).left := by
  have mem : genericPoint A.toOver.left ∈ u.domain :=
    genericPoint_mem u.dense_domain.nonempty.choose_spec
  let z := Spec.map (CommRingCat.ofHom χ.toRingHom) ≫
    u.domain.fromSpecStalkOfMem _ mem
  have h : z ≫ u.domain.ι = (Additive.toMul (A.pointOfEmbedding χ)).left := by
    dsimp only [z]
    rw [Category.assoc, Opens.fromSpecStalkOfMem_ι, generic_arrow]
  have he : z ≫ u.hom = Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ u.fromFunctionField :=
    Category.assoc .. 
  constructor
  · rintro ⟨v, hv, hv'⟩
    have hvz : v = z := (cancel_mono u.domain.ι).mp (hv.trans h.symm)
    rw [← he, ← hvz, hv']
  · exact fun H ↦ ⟨z, h, he.trans H⟩

theorem same_partial {u v : A.toOver.left.PartialMap A.toOver.left}
    (χ : embC A) {y : CP A} (h : Eval u (A.pointOfEmbedding χ) y)
    (h' : Eval v (A.pointOfEmbedding χ) y) : u.toRationalMap = v.toRationalMap := by
  apply RationalMap.eq_of_fromFunctionField_eq
  rw [RationalMap.fromFunctionField_toRationalMap, RationalMap.fromFunctionField_toRationalMap]
  exact (cancel_epi (Spec.map (CommRingCat.ofHom χ.toRingHom))).mp
    (((eval_generic ..).mp h).trans ((eval_generic ..).mp h').symm)

def move (u : A.toOver.left.PartialMap A.toOver.left) (a b : FP A)
    (hne : ((tr a).left ⁻¹ᵁ u.domain : Set A.toOver.left).Nonempty) :
    A.toOver.left.PartialMap A.toOver.left where
  domain := (tr a).left ⁻¹ᵁ u.domain
  dense_domain := ((tr a).left ⁻¹ᵁ u.domain).2.dense hne
  hom := morphismRestrict (tr a).left u.domain ≫ u.hom ≫ (tr (-b)).left

theorem move_eval {u : A.toOver.left.PartialMap A.toOver.left} {a b : FP A}
    {x y : CP A} (hne : ((tr a).left ⁻¹ᵁ u.domain : Set A.toOver.left).Nonempty)
    (h : Eval u (constC A a + x) (constC A b + y)) : Eval (move u a b hne) x y := by
  obtain ⟨v,hv,hv'⟩ := h
  have h1 : v ≫ u.domain.ι = (Additive.toMul x).left ≫ (tr a).left :=
    hv.trans (congrArg Over.Hom.left (tr_eval a x).symm)
  let U := (tr a).left ⁻¹ᵁ u.domain
  have hsub : Set.range (Additive.toMul x).left ⊆ Set.range U.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    change ((Additive.toMul x).left ≫ (tr a).left) t ∈ u.domain
    rw [← h1, Scheme.Hom.comp_apply]
    exact (v t).2
  let z := IsOpenImmersion.lift U.ι (Additive.toMul x).left hsub
  have hz : z ≫ U.ι = (Additive.toMul x).left := IsOpenImmersion.lift_fac .. 
  have hz' : z ≫ morphismRestrict (tr a).left u.domain = v := by
    apply (cancel_mono u.domain.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hz, h1]
  refine ⟨z, hz, ?_⟩
  change z ≫ morphismRestrict (tr a).left u.domain ≫ u.hom ≫ (tr (-b)).left = _
  rw [← Category.assoc, hz', ← Category.assoc, hv']
  have h2 := tr_eval (-b) (constC A b + y)
  change _ = Additive.toMul (constC A (-b) + (constC A b + y)) at h2
  rw [map_neg, neg_add_cancel_left] at h2
  exact congrArg Over.Hom.left h2

variable [IsAlgClosed F]

omit [Algebra F ℂ] in
theorem move_mem (u : A.toOver.left.PartialMap A.toOver.left)
    (x : A.toOver.left) (hx : IsClosed {x}) :
    ∃ a : FP A, (tr a).left x ∈ u.domain := by
  let _ := LocallyOfFiniteType.jacobsonSpace A.toOver.hom
  obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints u.dense_domain.nonempty
    u.domain.2.isLocallyClosed
  let P := closedPt (A := A) x hx
  let Q := closedPt (A := A) y hy'
  refine ⟨Q - P, ?_⟩
  have eq : (Additive.toMul P).left ≫ (tr (Q-P)).left = (Additive.toMul Q).left := by
    have h := tr_eval_self (Q-P) P
    rw [sub_add_cancel] at h
    exact congrArg Over.Hom.left h
  have eq' := congrArg (fun f : Spec (.of F) ⟶ A.toOver.left ↦ f (IsLocalRing.closedPoint F)) eq
  have hxy : (tr (Q-P)).left x = y :=
    (congrArg (tr (Q-P)).left (closedPt_eval (A := A) x hx (IsLocalRing.closedPoint F)).symm).trans
      (eq'.trans (closedPt_eval (A := A) y hy' _))
  rwa [hxy]

variable [Countable F] [CharZero F]

theorem full_domain {e : CP A →+ CP A} (he : Equivariant A e)
    (u : A.toOver.left.PartialMap A.toOver.left)
    (hu : ∀ χ : embC A, Eval u (A.pointOfEmbedding χ) (e (A.pointOfEmbedding χ))) :
    u.toRationalMap.domain = ⊤ := by
  let _ := LocallyOfFiniteType.jacobsonSpace A.toOver.hom
  let U := u.toRationalMap.domain
  refine top_unique ?_
  by_contra ht
  have hne : ((↑U : Set A.toOver.left)ᶜ).Nonempty := by
    by_contra h
    exact ht (fun z _ ↦ by by_contra hz; exact h ⟨z,hz⟩)
  obtain ⟨x,hx,hx'⟩ := nonempty_inter_closedPoints hne U.2.isClosed_compl.isLocallyClosed
  obtain ⟨a, ha⟩ := move_mem u x hx'
  obtain ⟨b, hb⟩ := fixed_over A e he (IsScalarTower.toAlgHom F F ℂ) a
  obtain ⟨χ, ψ, hχ⟩ := tr_generic a
  rw [tr_eval] at hχ
  have H : constC A a + A.pointOfEmbedding χ = A.pointOfEmbedding ψ :=
    congrArg Additive.ofMul hχ
  have hv : Eval u (constC A a + A.pointOfEmbedding χ) (constC A b + e (A.pointOfEmbedding χ)) := by
    rw [show constC A b = e (constC A a) from hb, ← map_add, H]
    exact hu ψ
  exact hx <| RationalMap.mem_domain.mpr ⟨move u a b ⟨x,ha⟩, ha,
    same_partial χ (move_eval ⟨x,ha⟩ hv) (hu χ)⟩

theorem total_morphism {e : CP A →+ CP A} (he : Equivariant A e) :
    ∃ v : A.toOver ⟶ A.toOver, ∀ χ : embC A,
      Additive.toMul (A.pointOfEmbedding χ) ≫ v = Additive.toMul (e (A.pointOfEmbedding χ)) := by
  let _ := abs_sep A
  obtain ⟨Q, hQ⟩ := generic_descent A e he
  let X := A.toOver.left
  let q := (Additive.toMul Q).left
  have hq : q ≫ A.toOver.hom = X.fromSpecStalk (genericPoint X) ≫ A.toOver.hom :=
    (Over.w _).trans A.isModel_functionField.comp_eq.symm
  let r := RationalMap.ofFunctionField A.toOver.hom A.toOver.hom q hq
  let u := r.toPartialMap
  have hr : u.toRationalMap = r := r.toRationalMap_toPartialMap
  have hg : u.fromFunctionField = q := by
    rw [← RationalMap.fromFunctionField_toRationalMap, hr]
    exact RationalMap.fromFunctionField_ofFunctionField .. 
  have ev (χ : embC A) : Eval u (A.pointOfEmbedding χ) (e (A.pointOfEmbedding χ)) := by
    rw [eval_generic, hg, ← hQ]
    rfl
  have hu : u.domain = ⊤ := by
    have h := full_domain he u ev
    rw [hr] at h
    exact h
  have hsub : Set.range (𝟙 X : X ⟶ X) ⊆ Set.range u.domain.ι := by
    rw [Opens.range_ι, hu]; exact Set.subset_univ _
  let w := IsOpenImmersion.lift u.domain.ι (𝟙 X) hsub
  let v := w ≫ u.hom
  have hw : w ≫ u.domain.ι = 𝟙 X := IsOpenImmersion.lift_fac ..
  have hv : X.fromSpecStalk (genericPoint X) ≫ v = q := by
    have mem : genericPoint X ∈ u.domain := genericPoint_mem u.dense_domain.nonempty.choose_spec
    have hw' : X.fromSpecStalk (genericPoint X) ≫ w =
        u.domain.fromSpecStalkOfMem _ mem := by
      apply (cancel_mono u.domain.ι).mp
      rw [Category.assoc, hw, Category.comp_id, Opens.fromSpecStalkOfMem_ι]
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ u.hom) hw').trans hg)
  have hf : v ≫ A.toOver.hom = A.toOver.hom := by
    apply ext_of_isDominant (X.fromSpecStalk (genericPoint X))
    rw [← Category.assoc, hv, hq]
  refine ⟨Over.homMk v hf, fun χ ↦ ?_⟩
  apply Over.OverMorphism.ext
  rw [Over.comp_left, generic_arrow, Category.assoc, ← hQ]
  exact congrArg (Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ ·) hv

end Cyc
end
