import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Set
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Sober
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M024
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M044
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M047
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M059
import Conjectures.Erdos.MerelMaximalWeil.M060
import Conjectures.Erdos.MerelMaximalWeil.M065
import Conjectures.Erdos.MerelMaximalWeil.M068
import Conjectures.Erdos.MerelMaximalWeil.M071

section Src_DotTwoChevalleyPort012

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian TopologicalSpace
open CategoryTheory.Limits hiding pair
open GoodReductionJacobian.PartialAction Topology
open SchemeTheory.ValuativeProperness.NormalCompactification
  (isIso_stalkMap_of_isIso_morphismRestrict)
open
  AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction.OpTransport
  (geometricallyIrreducible)
open
  AbelianVarieties.NOSProofs.PartialActionExistence.GoodReductionJacobian.PartialAction

universe u

def openPoint {X : Scheme.{u}} (U : X.Opens) (x : X) (hx : x ∈ U) :
    ↥(U : Scheme.{u}) :=
  ⟨x, hx⟩

private theorem openInclusion_apply {X : Scheme.{u}} (U : X.Opens)
    (z : ↥(U : Scheme.{u})) : U.ι z = z.1 := rfl

private theorem openPoint_ι {X : Scheme.{u}} (U : X.Opens) (x : X) (hx : x ∈ U) :
    U.ι (openPoint U x hx) = x := rfl

section

namespace AbelianVarieties.NOSProofs.StableLocus

open CategoryTheory
open CategoryTheory.Limits hiding pair
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open Topology

noncomputable section

namespace SweptDivisor

open
  AbelianVarieties.NOSProofs.PartialActionLaws.GoodReductionJacobian.PartialAction.ActionLaws
  (pair_comp defined_comp liftDom_eq act_comp comp_comp act_congr)
open
  AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction.OpTransport
  (geometricallyIrreducible)
open AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction
open GoodReductionJacobian.PartialAction
open GoodReductionJacobian

section General

variable {k : Type u} [Field k]

theorem dim_closure_add_one_le {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsIntegral P] [LocallyOfFiniteType p] (w' : P)
    (hw'₁ : ringKrullDim (P.presheaf.stalk w') = 1) :
    topologicalKrullDim ↥(closure ({w'} : Set P)) + 1 ≤ topologicalKrullDim P := by
  have h := AlgebraicGeometry.ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral p w'
  rw [hw'₁, add_comm] at h
  exact h.le

theorem eq_of_closure_singleton_eq {X : Type u} [TopologicalSpace X] [T0Space X] {x y : X}
    (h : closure ({x} : Set X) = closure {y}) : x = y := by
  have h₁ : x ⤳ y := specializes_iff_mem_closure.mpr (h ▸ subset_closure rfl)
  have h₂ : y ⤳ x := specializes_iff_mem_closure.mpr (h.symm ▸ subset_closure rfl)
  exact (h₁.antisymm h₂).eq

end General

section Sweep

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
  (a : PartialAction k f p)

def sweep (w : P) : Set P :=
  a.hom.base '' ((a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure {w})

theorem sweep_eq_image_closure {w : P} {ζ : ↥(pullback f p)} (hζ : ζ ∈ a.dom)
    (hcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w}) :
    sweep a w = a.hom.base '' closure {((openPoint a.dom ζ hζ) : ↥(a.dom : Scheme.{u}))} := by
  unfold sweep
  congr 1
  have himg : (a.dom.ι : ↥(a.dom : Scheme.{u}) → ↥(pullback f p)) '' {(openPoint a.dom ζ hζ)} =
    {ζ} := by
    exact Set.image_singleton
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, ← hcl,
    a.dom.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  congr 2
  exact himg.symm

theorem hom_apply_eq_of_closure_sweep_eq {w w' : P} {ζ : ↥(pullback f p)} (hζ : ζ ∈ a.dom)
    (hcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w})
    (hsw : closure (sweep a w) = closure {w'}) :
    a.hom.base (openPoint a.dom ζ hζ) = w' := by
  rw [sweep_eq_image_closure a hζ hcl] at hsw
  apply eq_of_closure_singleton_eq
  rw [← hsw]
  apply le_antisymm
  · exact closure_mono (Set.singleton_subset_iff.2 ⟨_, subset_closure rfl, rfl⟩)
  · rw [← closure_closure (s := ({a.hom.base _} : Set P))]
    refine closure_mono ?_
    have h__af := (image_closure_subset_closure_image a.hom.base.hom.continuous
        (s := ({((openPoint a.dom ζ hζ) : ↥(a.dom : Scheme.{u}))} : Set _)))
    simp only [Set.image_singleton] at h__af
    exact h__af

theorem sweep_subset {w w' : P} (hsw : closure (sweep a w) = closure {w'}) :
    sweep a w ⊆ closure {w'} :=
  hsw ▸ subset_closure

end Sweep

section API

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} (a : PartialAction k f p)
  {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}

theorem act_apply {γ : SchemeHomOver t f} {x : SchemeHomOver t p} (hd : a.Defined γ x) (z : T)
    (d : ↥(a.dom : Scheme.{u})) (hdz : a.dom.ι d = pair γ x z) :
    (a.act γ x hd).1 z = a.hom d := by
  rw [act_coe, Scheme.Hom.comp_apply]
  congr 1
  apply a.dom.ι.injective
  rw [hdz, ← Scheme.Hom.comp_apply, liftDom_ι]

end API

section Incidence

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} (a : PartialAction k f p)

abbrev R : Scheme.{u} := pullback (pullback.snd f p) a.hom

abbrev tR : R a ⟶ Spec (CommRingCat.of k) :=
  pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p ≫ p

def γR : SchemeHomOver (tR a) f :=
  ⟨pullback.fst (pullback.snd f p) a.hom ≫ pullback.fst f p, by
    simp only [tR, Category.assoc]
    rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc, a.hom_comp]⟩

def δR : SchemeHomOver (tR a) f :=
  ⟨pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.fst f p, by
    simp only [tR, Category.assoc, pullback.condition]⟩

def xR : SchemeHomOver (tR a) p :=
  ⟨pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p, by
    simp only [tR, Category.assoc]⟩

theorem pair_δR_xR : pair (δR a) (xR a) = pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; rfl
  · rw [pullback.lift_snd]; rfl

theorem defined_δR_xR : a.Defined (δR a) (xR a) := by
  unfold Defined
  rw [pair_δR_xR, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  refine (Set.image_subset_range _ _).trans ?_
  rw [Scheme.Opens.range_ι]

theorem liftDom_δR_xR : a.liftDom (δR a) (xR a) (defined_δR_xR a) =
    pullback.snd (pullback.snd f p) a.hom :=
  liftDom_eq a (δR a) (xR a) (defined_δR_xR a) _ (pair_δR_xR a).symm

theorem act_δR_xR_coe : (a.act (δR a) (xR a) (defined_δR_xR a)).1 =
    pullback.fst (pullback.snd f p) a.hom ≫ pullback.snd f p := by
  rw [act_coe, liftDom_δR_xR, pullback.condition]

theorem pair_γR_act : pair (γR a) (a.act (δR a) (xR a) (defined_δR_xR a)) =
    pullback.fst (pullback.snd f p) a.hom := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; rfl
  · rw [pullback.lift_snd, act_δR_xR_coe]

abbrev T₁ : (R a).Opens := pullback.fst (pullback.snd f p) a.hom ⁻¹ᵁ a.dom

abbrev t₁ : (T₁ a : Scheme.{u}) ⟶ Spec (CommRingCat.of k) := (T₁ a).ι ≫ tR a

abbrev γ₁ : SchemeHomOver (t₁ a) f := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (γR a)

abbrev δ₁ : SchemeHomOver (t₁ a) f := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (δR a)

abbrev x₁ : SchemeHomOver (t₁ a) p := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (xR a)

theorem defined₁ : a.Defined (δ₁ a) (x₁ a) := defined_comp a _ _ _ _ (defined_δR_xR a)

theorem act₁_eq : a.act (δ₁ a) (x₁ a) (defined₁ a) =
    GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (a.act (δR a) (xR a) (defined_δR_xR a)) :=
  act_comp a _ _ _ _ _ _

theorem pair_γ₁_act₁ : pair (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) =
    (T₁ a).ι ≫ pullback.fst (pullback.snd f p) a.hom := by
  rw [act₁_eq, pair_comp, pair_γR_act]

theorem defined₂ : a.Defined (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) := by
  unfold Defined
  rw [pair_γ₁_act₁]
  rintro _ ⟨z, rfl⟩
  exact z.2

theorem assoc₁ (ha : a.Assoc L) :
    ∃ hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a),
      a.act (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) (defined₂ a) =
        a.act (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a) hd₃ :=
  ha (t₁ a) (γ₁ a) (δ₁ a) (x₁ a) (defined₁ a) (defined₂ a)

theorem hom_apply_mem_of_sweep_subset (ha : a.Assoc L) {w : P} {ζ ζ' : ↥(pullback f p)}
    (hζ : ζ ∈ a.dom) (hζw : pullback.snd f p ζ = w) (hζ' : ζ' ∈ a.dom)
    (hζ'w' : pullback.snd f p ζ' = a.hom ((openPoint a.dom ζ hζ) : ↥(a.dom : Scheme.{u})))
    {W : Set P} (hW : sweep a w ⊆ W) :
    a.hom.base ((openPoint a.dom ζ' hζ') : ↥(a.dom : Scheme.{u})) ∈ W := by
  obtain ⟨θ, hθ₁, hθ₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f p)
    (g := a.hom) ζ' (openPoint a.dom ζ hζ) hζ'w'
  have hθT : θ ∈ T₁ a := by
    change pullback.fst (pullback.snd f p) a.hom θ ∈ a.dom
    rw [hθ₁]; exact hζ'
  obtain ⟨hd₃, heq⟩ := assoc₁ L a ha
  have hval := congrArg (fun s : SchemeHomOver (t₁ a) p => s.1 ((openPoint (T₁ a) θ hθT) : ↥((T₁
    a) : Scheme.{u}))) heq
  rw [act_apply a (defined₂ a) (openPoint (T₁ a) θ hθT)
    (openPoint a.dom ζ' hζ') (by
      rw [pair_γ₁_act₁]
      exact hθ₁.symm)] at hval
  rw [hval]
  set d := a.liftDom _ _ hd₃ ((openPoint (T₁ a) θ hθT) : ↥((T₁ a) : Scheme.{u})) with hd
  rw [act_coe, Scheme.Hom.comp_apply]
  apply hW
  refine ⟨d, ?_, rfl⟩
  change (a.dom.ι ≫ pullback.snd f p) d ∈ closure {w}
  have : (a.dom.ι ≫ pullback.snd f p) d = w := by
    rw [hd, ← Scheme.Hom.comp_apply, ← Category.assoc, liftDom_ι, pullback.lift_snd]
    change ((T₁ a).ι ≫ pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p) _ = w
    rw [Scheme.Hom.comp_apply, openPoint_ι, Scheme.Hom.comp_apply, hθ₂, ← hζw]
    rfl
  rw [this]
  exact subset_closure rfl

end Incidence

section GroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)
  {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}

theorem inv_inv (x : SchemeHomOver t f) : L.inv t (L.inv t x) = x := by
  let : Group (SchemeHomOver t f) := L.pointGroup t
  exact InvolutiveInv.inv_inv x

end GroupLaw

section Involution

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))

abbrev Q : Scheme.{u} := pullback f (pullback.snd f p ≫ p)

abbrev tQ : Q f p ⟶ Spec (CommRingCat.of k) :=
  pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.snd f p ≫ p

def γQ : SchemeHomOver (tQ f p) f :=
  ⟨pullback.fst f (pullback.snd f p ≫ p), by rw [pullback.condition]⟩

def δQ : SchemeHomOver (tQ f p) f :=
  ⟨pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.fst f p, by
    simp only [Category.assoc, pullback.condition]⟩

def xQ : SchemeHomOver (tQ f p) p :=
  ⟨pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.snd f p, by simp only [Category.assoc]⟩

theorem pair_δQ_xQ : pair (δQ f p) (xQ f p) = pullback.snd f (pullback.snd f p ≫ p) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; rfl
  · rw [pullback.lift_snd]; rfl

def ν : Q f p ⟶ Q f p :=
  pullback.lift (L.inv (tQ f p) (γQ f p)).1 (pair (L.mul (tQ f p) (γQ f p) (δQ f p)) (xQ f p)) (by
    rw [(L.inv (tQ f p) (γQ f p)).2, ← Category.assoc, pullback.lift_snd]
    exact (xQ f p).2.symm)

theorem ν_fst : ν f L p ≫ pullback.fst f _ = (L.inv (tQ f p) (γQ f p)).1 := pullback.lift_fst _ _ _

theorem ν_snd : ν f L p ≫ pullback.snd f _ = pair (L.mul (tQ f p) (γQ f p) (δQ f p)) (xQ f p) :=
  pullback.lift_snd _ _ _

theorem ν_snd_snd : ν f L p ≫ pullback.snd f _ ≫ pullback.snd f p =
    pullback.snd f _ ≫ pullback.snd f p := by
  rw [← Category.assoc, ν_snd, pullback.lift_snd]; rfl

theorem ν_tQ : ν f L p ≫ tQ f p = tQ f p := by
  have h := ν_snd_snd f L p
  calc ν f L p ≫ tQ f p
      = (ν f L p ≫ pullback.snd f _ ≫ pullback.snd f p) ≫ p := by simp only [tQ, Category.assoc]
    _ = (pullback.snd f _ ≫ pullback.snd f p) ≫ p := by rw [h]
    _ = tQ f p := by simp only [tQ, Category.assoc]

theorem comp_ν_γQ : GoodReductionJacobian.schemeHomOverComp (ν f L p) (ν_tQ f L p) (γQ f p) =
    L.inv (tQ f p) (γQ f p) :=
  Subtype.ext (ν_fst f L p)

theorem comp_ν_δQ : GoodReductionJacobian.schemeHomOverComp (ν f L p) (ν_tQ f L p) (δQ f p) =
    L.mul (tQ f p) (γQ f p) (δQ f p) := by
  apply Subtype.ext
  change ν f L p ≫ pullback.snd f _ ≫ pullback.fst f p = (L.mul (tQ f p) (γQ f p) (δQ f p)).1
  rw [← Category.assoc, ν_snd, pullback.lift_fst]

theorem comp_ν_xQ : GoodReductionJacobian.schemeHomOverComp (ν f L p) (ν_tQ f L p) (xQ f p) =
    xQ f p := by
  apply Subtype.ext
  change ν f L p ≫ pullback.snd f _ ≫ pullback.snd f p = pullback.snd f _ ≫ pullback.snd f p
  rw [← Category.assoc, ν_snd, pullback.lift_snd]
  rfl

theorem ν_ν : ν f L p ≫ ν f L p = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, ν_fst, Category.id_comp]
    have h1 := L.inv_natural _ _ (ν f L p) (ν_tQ f L p) (γQ f p)
    rw [comp_ν_γQ, inv_inv] at h1
    exact congrArg Subtype.val h1
  · rw [Category.assoc, ν_snd, Category.id_comp, ← pair_δQ_xQ]
    have hm := L.mul_natural _ _ (ν f L p) (ν_tQ f L p) (γQ f p) (δQ f p)
    rw [comp_ν_γQ, comp_ν_δQ, OpTransport.inv_mul_cancel_left] at hm
    rw [← pair_comp (ν f L p) (ν_tQ f L p), hm, comp_ν_xQ]

scoped instance : IsIso (ν f L p) := ⟨⟨ν f L p, ν_ν f L p, ν_ν f L p⟩⟩

theorem ν_apply_eq_of_closure_eq {Ξ : ↥(Q f p)} {Z : Set P}
    (hΞ : closure ({Ξ} : Set ↥(Q f p)) =
      (pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.snd f p).base ⁻¹' Z) :
    ν f L p Ξ = Ξ := by
  have hS : ∀ z, ν f L p z ∈ closure ({Ξ} : Set ↥(Q f p)) ↔ z ∈ closure ({Ξ} : Set ↥(Q f p)) := by
    intro z
    rw [hΞ, Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply, ν_snd_snd]
  have hinv : ∀ z, ν f L p (ν f L p z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, ν_ν]; rfl
  have himg : (ν f L p).base '' closure {Ξ} = closure {Ξ} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hS y).2 hy
    · intro hz
      have h1 : ν f L p (ν f L p z) ∈ closure ({Ξ} : Set ↥(Q f p)) := by rw [hinv]; exact hz
      exact ⟨ν f L p z, (hS _).1 h1, hinv z⟩
  apply eq_of_closure_singleton_eq
  calc closure {ν f L p Ξ}
      = (ν f L p).homeomorph '' closure {Ξ} := by
        rw [(ν f L p).homeomorph.image_closure, Set.image_singleton]; rfl
    _ = closure {Ξ} := himg

end Involution

section Transport

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

def j : R a ⟶ Q f p :=
  (pullbackLeftPullbackSndIso f p a.hom).hom ≫
    pullback.map f (a.hom ≫ p) f (pullback.snd f p ≫ p) (𝟙 G) a.dom.ι (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, a.hom_comp])

scoped instance : IsOpenImmersion (j f p a) := by
  unfold j; infer_instance

theorem j_fst : j f p a ≫ pullback.fst f _ = pullback.fst _ _ ≫ pullback.fst f p := by
  unfold j
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
    Category.comp_id]

theorem j_snd : j f p a ≫ pullback.snd f _ = pullback.snd _ _ ≫ a.dom.ι := by
  unfold j
  rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullbackLeftPullbackSndIso_hom_snd]

theorem j_tQ : j f p a ≫ tQ f p = tR a := by
  change j f p a ≫ pullback.snd f _ ≫ pullback.snd f p ≫ p = _
  rw [← Category.assoc, j_snd, Category.assoc]

theorem range_j : Set.range (j f p a).base = (pullback.snd f (pullback.snd f p ≫ p)).base ⁻¹'
    a.dom := by
  unfold j
  rw [Scheme.Hom.comp_base, TopCat.coe_comp,
    (ConcreteCategory.bijective_of_isIso (pullbackLeftPullbackSndIso f p
      a.hom).hom.base).2.range_comp,
    Scheme.Pullback.range_map]
  simp only [Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.coe_id, Set.range_id,
    Set.preimage_univ, Scheme.Opens.range_ι, Set.univ_inter]

theorem comp_j_γQ : GoodReductionJacobian.schemeHomOverComp (j f p a) (j_tQ f p a) (γQ f p) = γR a
    :=
  Subtype.ext (j_fst f p a)

theorem comp_j_δQ : GoodReductionJacobian.schemeHomOverComp (j f p a) (j_tQ f p a) (δQ f p) = δR a
    := by
  apply Subtype.ext
  change j f p a ≫ pullback.snd f _ ≫ pullback.fst f p = pullback.snd _ _ ≫ a.dom.ι ≫ pullback.fst
    f p
  rw [← Category.assoc, j_snd, Category.assoc]

theorem comp_j_xQ : GoodReductionJacobian.schemeHomOverComp (j f p a) (j_tQ f p a) (xQ f p) = xR a
    := by
  apply Subtype.ext
  change j f p a ≫ pullback.snd f _ ≫ pullback.snd f p = pullback.snd _ _ ≫ a.dom.ι ≫ pullback.snd
    f p
  rw [← Category.assoc, j_snd, Category.assoc]

variable {hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)}

def Ψ (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) : (T₁ a : Scheme.{u}) ⟶ pullback f p :=
  pair (L.inv (t₁ a) (γ₁ a)) (a.act _ _ hd₃)

def ω (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) : (T₁ a : Scheme.{u}) ⟶ R a :=
  pullback.lift (Ψ f L p a hd₃) (a.liftDom _ _ hd₃) (by rw [Ψ, pullback.lift_snd, act_coe])

theorem ω_fst (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ pullback.fst _ _ = Ψ f L p a hd₃ := pullback.lift_fst _ _ _

theorem ω_snd (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ pullback.snd _ _ = a.liftDom _ _ hd₃ := pullback.lift_snd _ _ _

theorem ι_j_tQ : ((T₁ a).ι ≫ j f p a) ≫ tQ f p = t₁ a := by
  rw [Category.assoc, j_tQ]

theorem ω_j (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ j f p a = ((T₁ a).ι ≫ j f p a) ≫ ν f L p := by
  have hγ : GoodReductionJacobian.schemeHomOverComp ((T₁ a).ι ≫ j f p a) (ι_j_tQ f p a) (γQ f p) =
      γ₁ a := by
    rw [← comp_comp (T₁ a).ι rfl (j f p a) (j_tQ f p a), comp_j_γQ]
  have hδ : GoodReductionJacobian.schemeHomOverComp ((T₁ a).ι ≫ j f p a) (ι_j_tQ f p a) (δQ f p) =
      δ₁ a := by
    rw [← comp_comp (T₁ a).ι rfl (j f p a) (j_tQ f p a), comp_j_δQ]
  have hx : GoodReductionJacobian.schemeHomOverComp ((T₁ a).ι ≫ j f p a) (ι_j_tQ f p a) (xQ f p) =
      x₁ a := by
    rw [← comp_comp (T₁ a).ι rfl (j f p a) (j_tQ f p a), comp_j_xQ]
  apply pullback.hom_ext
  · rw [Category.assoc, j_fst, ← Category.assoc, ω_fst, Ψ, pullback.lift_fst, Category.assoc, ν_fst]
    have h := L.inv_natural _ _ ((T₁ a).ι ≫ j f p a) (ι_j_tQ f p a) (γQ f p)
    rw [hγ] at h
    exact (congrArg Subtype.val h).symm
  · rw [Category.assoc, j_snd, ← Category.assoc, ω_snd, liftDom_ι, Category.assoc, ν_snd,
      ← pair_comp _ (ι_j_tQ f p a), L.mul_natural, hγ, hδ, hx]

end Transport

section Generic

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

theorem eq_of_mem_closure_of_mem_closure {X : Type u} [TopologicalSpace X] [T0Space X] {x y : X}
    (h₁ : x ∈ closure ({y} : Set X)) (h₂ : y ∈ closure ({x} : Set X)) : x = y :=
  ((specializes_iff_mem_closure.mpr h₂).antisymm (specializes_iff_mem_closure.mpr h₁)).eq

theorem exists_mem_T₁_Ψ_eq [GeometricallyIrreducible f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType p]
    (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a))
    {w : P} {ζ ζ' : ↥(pullback f p)} (hζ : ζ ∈ a.dom)
    (hζcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w})
    (hζ' : ζ' ∈ a.dom)
    (hζ'cl : closure ({ζ'} : Set ↥(pullback f p)) =
      (pullback.snd f p).base ⁻¹' closure {a.hom ((openPoint a.dom ζ hζ) : ↥(a.dom : Scheme.{u}))})
    (hζ'snd : pullback.snd f p ζ' = a.hom ((openPoint a.dom ζ hζ) : ↥(a.dom : Scheme.{u}))) :
    ∃ (r : ↥(R a)) (hr : r ∈ T₁ a), Ψ f L p a hd₃ (openPoint (T₁ a) r hr) = ζ' ∧
      pullback.snd (pullback.snd f p) a.hom r = (openPoint a.dom ζ hζ) := by
  obtain ⟨Ξ, hΞcl, hΞζ, -⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f
      (pullback.snd f p ≫ p) ζ
  have hΞM : Ξ ∈ Set.range (j f p a).base := by
    rw [range_j]
    change pullback.snd f _ Ξ ∈ a.dom
    rw [hΞζ]; exact hζ
  obtain ⟨ΞR, hΞR⟩ := hΞM
  have hsndR : pullback.snd (pullback.snd f p) a.hom ΞR = (openPoint a.dom ζ hζ) := by
    apply a.dom.ι.injective
    rw [← Scheme.Hom.comp_apply, ← j_snd, Scheme.Hom.comp_apply, hΞR, hΞζ, openPoint_ι]
  have h1 : pullback.fst (pullback.snd f p) a.hom ΞR ∈ closure ({ζ'} : Set ↥(pullback f p)) := by
    rw [hζ'cl, Set.mem_preimage, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      hsndR]
    exact subset_closure rfl
  obtain ⟨θ, hθ₁, hθ₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f p)
    (g := a.hom) ζ' (openPoint a.dom ζ hζ) hζ'snd
  have hθcl : θ ∈ closure ({ΞR} : Set ↥(R a)) := by
    rw [(j f p a).isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      Set.mem_preimage]
    rw [hΞR, hΞcl, Set.mem_preimage, ← Scheme.Hom.comp_apply, j_snd, Scheme.Hom.comp_apply, hθ₂,
      openInclusion_apply]
    exact subset_closure rfl
  have h2 : ζ' ∈ closure ({pullback.fst (pullback.snd f p) a.hom ΞR} : Set ↥(pullback f p)) := by
    have := image_closure_subset_closure_image
      (pullback.fst (pullback.snd f p) a.hom).base.hom.continuous ⟨θ, hθcl, rfl⟩
    rwa [Set.image_singleton, hθ₁] at this
  have hfst : pullback.fst (pullback.snd f p) a.hom ΞR = ζ' := eq_of_mem_closure_of_mem_closure h1
    h2
  have hT : ΞR ∈ T₁ a := by
    change pullback.fst (pullback.snd f p) a.hom ΞR ∈ a.dom
    rw [hfst]; exact hζ'
  have e1 : Ψ f L p a hd₃ (openPoint (T₁ a) ΞR hT) =
      pullback.fst (pullback.snd f p) a.hom (ω f L p a hd₃ (openPoint (T₁ a) ΞR hT)) := by
    rw [← Scheme.Hom.comp_apply, ω_fst]
  have e2 : j f p a (ω f L p a hd₃ (openPoint (T₁ a) ΞR hT)) = j f p a ΞR := by
    rw [← Scheme.Hom.comp_apply, ω_j, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      openInclusion_apply]
    change ν f L p (j f p a ΞR) = j f p a ΞR
    rw [hΞR]
    exact ν_apply_eq_of_closure_eq f L p (Z := closure {w}) (by
      rw [hΞcl, hζcl, ← Set.preimage_comp]; rfl)
  have e3 : ω f L p a hd₃ (openPoint (T₁ a) ΞR hT) = ΞR := (j f p a).injective e2
  exact ⟨ΞR, hT, by rw [e1, e3, hfst], hsndR⟩

end Generic

section Final

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

theorem stable_of_closure_eq {W : Set P} (hWc : IsClosed W) {ζ' : ↥(pullback f p)} (hζ' : ζ' ∈
    a.dom)
    (hcl : closure ({ζ'} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' W)
    (hmem : a.hom ((openPoint a.dom ζ' hζ') : ↥(a.dom : Scheme.{u})) ∈ W) : a.Stable W := by
  intro z hz
  have hz' : z ∈ closure ({(openPoint a.dom ζ' hζ')} : Set ↥(a.dom : Scheme.{u})) := by
    rw [a.dom.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      Set.mem_preimage, openPoint_ι, hcl]
    exact hz
  have h := image_closure_subset_closure_image a.hom.base.hom.continuous ⟨z, hz', rfl⟩
  rw [Set.image_singleton] at h
  exact closure_minimal (Set.singleton_subset_iff.2 hmem) hWc h

theorem exists_rational_defined_one [IsAlgClosed k] [LocallyOfFiniteType (tR a)] (ha : a.Assoc L)
    (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a))
    (heq : a.act (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) (defined₂ a) =
      a.act (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a) hd₃)
    {r : ↥(R a)} (hr : r ∈ T₁ a) (hΨr : Ψ f L p a hd₃ (openPoint (T₁ a) r hr) ∈ a.dom) {w : P}
    (hrw : (pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p) r ∈ closure {w})
    {W : Set P} (hW : sweep a w ⊆ W) :
    ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
      P₀.1 (fieldPoint k) ∈ W ∧
      a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by
  let T₃ : (T₁ a : Scheme.{u}).Opens := Ψ f L p a hd₃ ⁻¹ᵁ a.dom
  let A : Set ↥(R a) := ((T₁ a).ι ''ᵁ T₃ : Set ↥(R a)) ∩
    (pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure {w}
  have hA : IsLocallyClosed A :=
    ((T₁ a).ι ''ᵁ T₃).isOpen.isLocallyClosed.inter
      (isClosed_closure.preimage (Scheme.Hom.continuous _)).isLocallyClosed
  have hAne : A.Nonempty := ⟨r, ⟨(openPoint (T₁ a) r hr), hΨr, rfl⟩, hrw⟩
  have : JacobsonSpace ↥(R a) := LocallyOfFiniteType.jacobsonSpace (tR a)
  obtain ⟨t, ⟨⟨t₁', ht₃, ht₁⟩, htw⟩, htc⟩ := nonempty_inter_closedPoints hAne hA
  obtain ⟨τ, hτ, hτt⟩ :=
    AlgebraicGeometry.Scheme.exists_SpecMap_comp_eq_of_isAlgClosed_of_isClosed_singleton (tR a) k
      t htc
  change τ (fieldPoint k) = t at hτt
  have hτ1 : τ ≫ tR a = 𝟙 _ := by
    rw [hτ, Algebra.algebraMap_self]
    exact Spec.map_id _
  have hτT : Set.range τ.base ⊆ Set.range (T₁ a).ι.base := by
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = fieldPoint k := Subsingleton.elim _ _
    exact ⟨t₁', ht₁.trans hτt.symm⟩
  let τ₁ : Spec (CommRingCat.of k) ⟶ (T₁ a : Scheme.{u}) := IsOpenImmersion.lift (T₁ a).ι τ hτT
  have hτ₁ : τ₁ ≫ (T₁ a).ι = τ := IsOpenImmersion.lift_fac _ _ _
  have hτ₁t : τ₁ (fieldPoint k) = t₁' := by
    apply (T₁ a).ι.injective
    rw [← Scheme.Hom.comp_apply, hτ₁, hτt]
    exact ht₁.symm
  have hs : τ₁ ≫ t₁ a = 𝟙 _ := by
    change τ₁ ≫ (T₁ a).ι ≫ tR a = 𝟙 _
    rw [← Category.assoc, hτ₁, hτ1]
  have hd01 : a.Defined (GoodReductionJacobian.schemeHomOverComp τ₁ hs (δ₁ a))
      (GoodReductionJacobian.schemeHomOverComp τ₁ hs (x₁ a)) := defined_comp a τ₁ hs _ _ (defined₁
        a)
  have hy : a.act _ _ hd01 =
      GoodReductionJacobian.schemeHomOverComp τ₁ hs (a.act (δ₁ a) (x₁ a) (defined₁ a)) :=
    act_comp a τ₁ hs _ _ (defined₁ a) hd01
  have hd02' : a.Defined (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a))
      (GoodReductionJacobian.schemeHomOverComp τ₁ hs (a.act (δ₁ a) (x₁ a) (defined₁ a))) :=
    defined_comp a τ₁ hs _ _ (defined₂ a)
  have hd02 : a.Defined (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a)) (a.act _ _
    hd01) := by
    rw [hy]; exact hd02'
  have hact2 : a.act _ _ hd02 = GoodReductionJacobian.schemeHomOverComp τ₁ hs
      (a.act (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) (defined₂ a)) := by
    rw [act_congr a rfl hy hd02 hd02']
    exact act_comp a τ₁ hs _ _ (defined₂ a) hd02'
  have hd0inv : a.Defined (L.inv _ (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a)))
      (a.act _ _ hd02) := by
    have hp : pair (L.inv _ (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a))) (a.act _ _
      hd02) =
        τ₁ ≫ Ψ f L p a hd₃ := by
      rw [hact2, heq, ← L.inv_natural _ _ τ₁ hs (γ₁ a), pair_comp]
      rfl
    unfold Defined
    rw [hp]
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = fieldPoint k := Subsingleton.elim _ _
    rw [Scheme.Hom.comp_apply, hτ₁t]
    exact ht₃
  obtain ⟨hd0e, -⟩ := ha _ (L.inv _ (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a)))
    (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a)) (a.act _ _ hd01) hd02 hd0inv
  rw [L.inv_mul_cancel] at hd0e
  refine ⟨a.act _ _ hd01, ?_, hd0e⟩
  rw [hy, GoodReductionJacobian.schemeHomOverComp_coe, act₁_eq,
    GoodReductionJacobian.schemeHomOverComp_coe, act_δR_xR_coe, ← Category.assoc, hτ₁,
    Scheme.Hom.comp_apply, hτt, pullback.condition, Scheme.Hom.comp_apply]
  apply hW
  refine ⟨_, ?_, rfl⟩
  rw [Set.mem_preimage, Scheme.Hom.comp_apply] at htw
  exact htw

end Final

end SweptDivisor

end

end AbelianVarieties.NOSProofs.StableLocus

namespace GoodReductionJacobian.PartialAction

open AbelianVarieties.NOSProofs.StableLocus.SweptDivisor

theorem
    exists_stable_defined_one_of_closure_image_eq_closure_singleton
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (a : PartialAction k f p) (_hu : a.UnitActs L) (ha : a.Assoc L)
    (hcod : ∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.dom)
    (w w' : P) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1)
    (hw'₁ : ringKrullDim (P.presheaf.stalk w') = 1)
    (hsw : closure (a.hom.base '' ((a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure {w})) =
      closure {w'}) :
    ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
      topologicalKrullDim ↥(closure {w'}) + 1 ≤ topologicalKrullDim ↥P ∧
      a.Stable (closure {w'}) ∧
      P₀.1 (IsLocalRing.closedPoint k) ∈ closure {w'} ∧
      a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by
  have : GeometricallyIrreducible f :=
    geometricallyIrreducible L
  obtain ⟨ζ, hζcl, hζw, hζdim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w
  have hζ : ζ ∈ a.dom := hcod ζ (hζdim.trans hw₁).le
  have hWsub : sweep a w ⊆ closure {w'} := sweep_subset a hsw
  have hw'eq : a.hom.base ((openPoint a.dom ζ hζ) : ↥(a.dom : Scheme.{u})) = w' :=
    hom_apply_eq_of_closure_sweep_eq a hζ hζcl hsw
  obtain ⟨ζ', hζ'cl, hζ'w', hζ'dim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w'
  have hζ' : ζ' ∈ a.dom := hcod ζ' (hζ'dim.trans hw'₁).le
  have hmem : a.hom ((openPoint a.dom ζ' hζ') : ↥(a.dom : Scheme.{u})) ∈ closure ({w'} : Set P) :=
    hom_apply_mem_of_sweep_subset L a ha hζ hζw hζ' (by rw [hζ'w', hw'eq]) hWsub
  have hstab : a.Stable (closure {w'}) := stable_of_closure_eq f p a isClosed_closure hζ' hζ'cl hmem
  obtain ⟨hd₃, heq⟩ := assoc₁ L a ha
  obtain ⟨r, hr, hΨ, hrsnd⟩ := exists_mem_T₁_Ψ_eq f L p a hd₃ hζ hζcl hζ'
    (by rw [hw'eq]; exact hζ'cl) (by rw [hw'eq]; exact hζ'w')
  obtain ⟨P₀, hP₀W, hP₀e⟩ := exists_rational_defined_one f L p a ha hd₃ heq hr
    (by rw [hΨ]; exact hζ') (w := w) (by
      rw [Scheme.Hom.comp_apply, hrsnd, Scheme.Hom.comp_apply, openPoint_ι, hζw]
      exact subset_closure rfl) hWsub
  exact ⟨P₀, dim_closure_add_one_le p w' hw'₁, hstab, hP₀W, hP₀e⟩

end GoodReductionJacobian.PartialAction
end

section

namespace AbelianVarieties.NOSProofs.StableLocus

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian TopologicalSpace
open CategoryTheory.Limits hiding pair

namespace BoundaryModel

open SchemeTheory.ValuativeProperness.NormalCompactification
  (isIso_stalkMap_of_isIso_morphismRestrict)

theorem isProper_of_comp_eq {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY
    : Y ⟶ Spec (.of k))
    [IsProper fX] [IsSeparated fY] (g : X ⟶ Y) (hg : g ≫ fY = fX) : IsProper g := by
  have : IsProper (g ≫ fY) := by rw [hg]; infer_instance
  exact IsProper.of_comp g fY

theorem eq_genericPoint_of_ringKrullDim_stalk_eq_zero
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
      [IsIntegral X]
    (x : X) (hx : ringKrullDim (X.presheaf.stalk x) = 0) : x = genericPoint X := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  have hh : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.height = 0 := by
    have := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      (X.presheaf.stalk x)
    rw [hx] at this
    exact_mod_cast this.symm
  have hmin : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal = ⊥ := by
    have h0 := Ideal.height_eq_zero_iff.mp hh
    rw [IsDomain.minimalPrimes_eq_singleton_bot] at h0
    exact h0
  have hgen : hU.primeIdealOf ⟨x, hxU⟩ = genericPoint (Spec Γ(X, U)) := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext hmin
  calc x = hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) := (hU.fromSpec_primeIdealOf ⟨x, hxU⟩).symm
    _ = hU.fromSpec (genericPoint (Spec Γ(X, U))) := by rw [hgen]
    _ = genericPoint X :=
      @genericPoint_eq_of_isOpenImmersion (Spec Γ(X, U)) X hU.fromSpec
        hU.isOpenImmersion_fromSpec inferInstance inferInstance

theorem isIntegral_pullback_of_geometricallyIrreducible_of_smooth
    {k : Type u} [Field k] {G P : Scheme.{u}} (f : G ⟶ Spec (.of k)) (p : P ⟶ Spec (.of k))
    [GeometricallyIrreducible f] [Smooth f] [LocallyOfFiniteType p] [IsIntegral P] :
    IsIntegral (pullback f p) := by
  have : IrreducibleSpace ↥(pullback f p) := inferInstance
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsReduced (pullback f p) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (pullback.snd f p)
  have : Nonempty ↥(pullback f p) := inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end BoundaryModel

namespace BoundaryModel

open SchemeTheory.ValuativeProperness.NormalCompactification
  (isIso_stalkMap_of_isIso_morphismRestrict)

theorem denseRange_hom_of_compatible
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f] (L :
      GoodReductionJacobian.RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι₀ : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι₀]
      (hι₀ : ι₀ ≫ p = V.ι ≫ f)
    (a : GoodReductionJacobian.PartialAction k f p) (hc : a.Compatible L V ι₀ hι₀) : DenseRange
      a.hom.base := by
  let t : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of k) := V.ι ≫ f
  let v : NeronModelInfra.SchemeHomOver t (V.ι ≫ f) := ⟨𝟙 _, Category.id_comp _⟩
  have hmul : NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : NeronModelInfra.SchemeHomOver (V.ι
    ≫ f) f) =
      L.mul t (L.one t) (NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ :
        NeronModelInfra.SchemeHomOver (V.ι ≫ f) f)) :=
    (L.one_mul t _).symm
  obtain ⟨hd, hact⟩ := hc t (L.one t) v v hmul
  have hfac : a.liftDom (L.one t) (GoodReductionJacobian.PartialAction.modelPoint ι₀ hι₀ v) hd ≫
    a.hom = ι₀ := by
    have := congrArg Subtype.val hact
    simpa only [GoodReductionJacobian.PartialAction.act_coe,
      GoodReductionJacobian.PartialAction.modelPoint_coe, v, Category.id_comp] using this
  have hsub : Set.range ι₀.base ⊆ Set.range a.hom.base := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(a.liftDom (L.one t) (GoodReductionJacobian.PartialAction.modelPoint ι₀ hι₀ v) hd).base
      y, by
      rw [← Scheme.Hom.comp_apply, hfac]⟩
  have hdense : Dense (Set.range ι₀.base) :=
    ι₀.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  exact hdense.mono hsub

end BoundaryModel

end AbelianVarieties.NOSProofs.StableLocus

namespace GoodReductionJacobian.PartialAction

open AbelianVarieties.NOSProofs.StableLocus.BoundaryModel

theorem
    exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ G) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι)
    (w : P) (hw : w ∉ (D : Set P)) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1) :
    ∃ (P' : Scheme.{u}) (π : P' ⟶ P) (V' : G.Opens)
      (ι' : (V' : Scheme.{u}) ⟶ P') (hι' : ι' ≫ π ≫ p = V'.ι ≫ f) (a' : PartialAction k f (π ≫ p))
      (w' w'' : P'),
      IsIntegral P' ∧ (∀ y : P', IsIntegrallyClosed (P'.presheaf.stalk y)) ∧ IsProper π ∧
      topologicalKrullDim ↥P' = topologicalKrullDim ↥G ∧
      Nonempty (V' : Scheme.{u}) ∧ IsOpenImmersion ι' ∧
      a'.Compatible L V' ι' hι' ∧ a'.Maximal ∧
      (∀ z : ↥(pullback f (π ≫ p)),
        ringKrullDim ((pullback f (π ≫ p)).presheaf.stalk z) ≤ 1 → z ∈ a'.dom) ∧
      π.base w' = w ∧
      ringKrullDim (P'.presheaf.stalk w') = 1 ∧ ringKrullDim (P'.presheaf.stalk w'') = 1 ∧
      closure (a'.hom.base '' ((a'.dom.ι ≫ pullback.snd f (π ≫ p)).base ⁻¹' closure {w'})) =
        closure {w''} := by
  have hι₀ : (ι ≫ D.ι) ≫ p = V.ι ≫ f := by rw [Category.assoc, ← hτ, ← Category.assoc, hτι]
  have : IsOpenImmersion (ι ≫ D.ι) := inferInstance
  obtain ⟨a, hc, hm, hcod⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_partialAction_compatible_maximal_of_isProper k f
      L p hn V (ι ≫ D.ι) hι₀
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  have : LocallyOfFiniteType f := inferInstance
  obtain ⟨ζ, hζcl, hζw, hζdim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w
  have hζ₁ : ringKrullDim ((pullback f p).presheaf.stalk ζ) = 1 := by rw [hζdim, hw₁]
  have hζdom : ζ ∈ a.dom := hcod ζ (by rw [hζ₁])
  have : IsIntegral (pullback f p) :=
    isIntegral_pullback_of_geometricallyIrreducible_of_smooth f p
  have hζn : IsIntegrallyClosed ((pullback f p).presheaf.stalk ζ) :=
    InducedAction.isIntegrallyClosed_stalk (f := f) (p := p) hn ζ
  have : Nonempty ↥(a.dom : Scheme.{u}) := ⟨⟨ζ, hζdom⟩⟩
  have : IsIntegral (a.dom : Scheme.{u}) := inferInstance
  have : LocallyOfFiniteType p := inferInstance
  have hdomα : DenseRange a.hom.base := denseRange_hom_of_compatible k f L p V (ι ≫ D.ι) hι₀ a hc
  have hbd : a.hom.base ⟨ζ, hζdom⟩ ∉ (D : Set P) :=
    GoodReductionJacobian.PartialAction.hom_base_notMem_of_snd_notMem_of_isProper k f L p D τ hτ V
      ι hτι a hc ⟨ζ, hζdom⟩ (by
      change (pullback.snd f p).base ζ ∉ (D : Set P); rw [hζw]; exact hw)
  have hnd : ringKrullDim (P.presheaf.stalk (a.hom.base ⟨ζ, hζdom⟩)) ≠ 0 := by
    intro h0
    apply hbd
    rw [eq_genericPoint_of_ringKrullDim_stalk_eq_zero p _ h0]
    obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
    exact ((genericPoint_spec P).mem_open_set_iff D.isOpen).mpr ⟨_, Set.mem_univ _, (ι.base v).2⟩
  obtain ⟨P'', p'', hP''i, hP''p, β, hβ, W, hWd, hβW, U', hU', hζU', α', hα', hα'ζ⟩ :=
    exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one
      (pullback.fst f p ≫ f) p a.dom a.hom (by rw [a.hom_comp, pullback.condition]) hdomα ζ hζdom
        hζ₁ hζn hnd
  have : IsIntegral P'' := hP''i
  have : IsProper p'' := hP''p
  have : LocallyOfFiniteType p'' := inferInstance
  have : QuasiCompact p'' := inferInstance
  obtain ⟨P', ν, hP'i, hP'n, hνfin, hνsurj, hνdim, hνiso⟩ :=
    exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral k p''
  have : IsIntegral P' := hP'i
  have : IsFinite ν := hνfin
  refine ⟨P', ν ≫ β, ?_⟩
  have hβWn : IsIso (ν ∣_ (β ⁻¹ᵁ W)) := hνiso _ (fun y hy => by
    have : IsIso (β.stalkMap y) :=
      isIso_stalkMap_of_isIso_morphismRestrict
        β W y hy
    have : IsIntegrallyClosed (P.presheaf.stalk (β.base y)) := hn _
    exact IsIntegrallyClosed.of_equiv (asIso (β.stalkMap y)).commRingCatIsoToRingEquiv)
  have hπW : IsIso ((ν ≫ β) ∣_ W) := by
    rw [morphismRestrict_comp]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hβWn hβW
  let ι₀ : (V : Scheme.{u}) ⟶ P := ι ≫ D.ι
  let V' : G.Opens := V.ι ''ᵁ (ι₀ ⁻¹ᵁ W)
  let ι' : (V' : Scheme.{u}) ⟶ P' :=
    (V.ι.isoImage (ι₀ ⁻¹ᵁ W)).inv ≫ (ι₀ ∣_ W) ≫ inv ((ν ≫ β) ∣_ W) ≫ ((ν ≫ β) ⁻¹ᵁ W).ι
  have hι'π : ι' ≫ (ν ≫ β) = (V.ι.isoImage (ι₀ ⁻¹ᵁ W)).inv ≫ (ι₀ ⁻¹ᵁ W).ι ≫ ι₀ := by
    simp only [ι', Category.assoc]
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  have hι' : ι' ≫ (ν ≫ β) ≫ p = V'.ι ≫ f := by
    rw [← Category.assoc, hι'π, Category.assoc, Category.assoc, hι₀, ← Category.assoc ((ι₀ ⁻¹ᵁ
      W).ι),
      ← Category.assoc, Scheme.Hom.isoImage_inv_ι]
  have : IsOpenImmersion ι' := by
    simp only [ι']; infer_instance
  have : Nonempty (V' : Scheme.{u}) := by
    obtain ⟨x, ⟨v, rfl⟩, hxW⟩ := hWd.inter_open_nonempty _ ι₀.isOpenEmbedding.isOpen_range
      (Set.range_nonempty _)
    exact ⟨⟨V.ι.base v, (Scheme.Opens.mem_ι_image_iff V).mpr hxW⟩⟩
  have : IsProper β := isProper_of_comp_eq p'' p β hβ
  have : IsProper (ν ≫ β) := inferInstance
  have : IsProper ((ν ≫ β) ≫ p) := inferInstance
  obtain ⟨a', hc', hm', hcod'⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_partialAction_compatible_maximal_of_isProper k f
      L ((ν ≫ β) ≫ p)
      hP'n V' ι' hι'
  have : LocallyOfFiniteType p := inferInstance
  have : QuasiCompact p := inferInstance
  have hWne : (W : Set P).Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
    exact hWd.nonempty_iff.mpr ⟨ι₀.base v⟩
  obtain ⟨w', hπw', hisow'⟩ :=
    AlgebraicGeometry.exists_base_eq_isIso_stalkMap_of_isProper_of_ringKrullDim_stalk_eq_one p (ν
    ≫ β) W
    hWne w hw₁ (hn w)
  have hw'₁ : ringKrullDim (P'.presheaf.stalk w') = 1 := by
    rw [← hw₁, ← hπw']
    exact (ringKrullDim_eq_of_ringEquiv (asIso ((ν ≫ β).stalkMap
      w')).commRingCatIsoToRingEquiv).symm
  have : LocallyOfFiniteType ((ν ≫ β) ≫ p) := inferInstance
  obtain ⟨ζ', hζ'cl, hζ'w, hζ'dim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f ((ν ≫
      β) ≫ p) w'
  have hζ'dom : ζ' ∈ a'.dom := hcod' ζ' (by rw [hζ'dim, hw'₁])
  let w'' : P' := a'.hom.base ⟨ζ', hζ'dom⟩
  have hV'V : V' ≤ V := Scheme.Opens.ι_image_le _ _
  have hV'W : Set.range (G.homOfLE hV'V ≫ ι₀).base ⊆ (W : Set P) := by
    rintro _ ⟨x, rfl⟩
    change ι₀.base ((G.homOfLE hV'V).base x) ∈ (W : Set P)
    have hx : V.ι ((G.homOfLE hV'V).base x) ∈ (V' : Set G) := by
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      exact x.2
    have : (G.homOfLE hV'V).base x ∈ ι₀ ⁻¹ᵁ W := (Scheme.Opens.mem_ι_image_iff V).mp hx
    exact this
  have hι'ι₀ : ι' ≫ ν ≫ β = G.homOfLE hV'V ≫ ι₀ := by
    rw [hι'π, ← Category.assoc]
    congr 1
    rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι]
    exact (Scheme.Hom.isoImage_inv_ι V.ι (ι₀ ⁻¹ᵁ W))
  have : IsSeparated p'' := inferInstance
  have hνw'' : ν.base w'' = α'.base ⟨ζ, hζU'⟩ :=
    GoodReductionJacobian.PartialAction.base_hom_eq_of_compatible_of_isIso_stalkMap k f L p V ι₀
      hι₀ a hc w ζ hζdom
      hζcl p'' β hβ W U' hU' hζU' α' hα' ν V' hV'V hV'W ι' hι'ι₀ hι' a' hc' w' hπw' hisow' ζ'
        hζ'dom hζ'cl
  have hw''₁ : ringKrullDim (P'.presheaf.stalk w'') = 1 := by rw [hνdim, hνw'', hα'ζ]
  have hsweep : closure (a'.hom.base '' ((a'.dom.ι ≫ pullback.snd f ((ν ≫ β) ≫ p)).base ⁻¹'
    closure {w'})) =
      closure {w''} :=
    GoodReductionJacobian.PartialAction.closure_image_preimage_closure_eq_closure_singleton a'
      {w'} ζ' hζ'dom hζ'cl
  have : LocallyOfFiniteType ((ν ≫ β) ≫ p) := inferInstance
  have hdimP' : topologicalKrullDim ↥P' = topologicalKrullDim ↥G := by
    have h1 := AlgebraicGeometry.topologicalKrullDim_eq_of_iso_opens ((ν ≫ β) ≫ p) p ((ν ≫ β) ⁻¹ᵁ
      W) W
      (by obtain ⟨y, hy⟩ := hWne
          exact ⟨((inv ((ν ≫ β) ∣_ W)).base ⟨y, hy⟩).1, ((inv ((ν ≫ β) ∣_ W)).base ⟨y, hy⟩).2⟩)
      (asIso ((ν ≫ β) ∣_ W))
    have : IrreducibleSpace G := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
    have : IsIntegral G := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f
    have h2 := AlgebraicGeometry.topologicalKrullDim_eq_of_iso_opens f p V ι₀.opensRange
      ((Scheme.Opens.nonempty_iff _).mp inferInstance) ι₀.isoOpensRange
    exact h1.trans h2.symm
  exact ⟨V', ι', hι', a', w', w'', hP'i, hP'n, inferInstance, hdimP', inferInstance,
    inferInstance, hc', hm', hcod',
    hπw', hw'₁, hw''₁, hsweep⟩

end GoodReductionJacobian.PartialAction
end

section

namespace AbelianVarieties.NOSProofs.StableLocus

open CategoryTheory
open CategoryTheory.Limits hiding pair
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open Topology

namespace GoodModel
open GoodReductionJacobian.PartialAction
open GoodReductionJacobian

section Assembly

theorem exists_model (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k)) (V : G.Opens)
      (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f) (a : PartialAction k f p)
      (W : Set ↥P) (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p),
      IsProper p ∧ IsIntegral P ∧ (∀ x : P, IsIntegrallyClosed (P.presheaf.stalk x)) ∧
      Nonempty (V : Scheme.{u}) ∧ IsOpenImmersion ι ∧
      a.Compatible L V ι hι ∧ a.Maximal ∧
      (∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.dom) ∧
      IsClosed W ∧ topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞) ∧ a.Stable W ∧
      P₀.1 (fieldPoint k) ∈ W ∧
      a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth g f
  have : IsIntegral G := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f
  have : IsIntegrallyClosed Γ(Spec (CommRingCat.of k), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have hnG : ∀ x : G, IsIntegrallyClosed (G.presheaf.stalk x) := fun x =>
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk f x).2
  obtain ⟨P₁, p₁, D₁, τ₁, V₁, ι₁, hp₁, hP₁, hn₁, hτ₁, hτ₁f, hV₁, hι₁, hτι₁⟩ :=
    exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated
      k f hnG
  have : IsProper p₁ := hp₁
  have : IsIntegral P₁ := hP₁
  have : IsProper τ₁ := hτ₁
  have : Nonempty (V₁ : Scheme.{u}) := hV₁
  have : IsOpenImmersion ι₁ := hι₁
  obtain ⟨P₂, π, V₂, ι₂, hP₂, hn₂, hπ, hV₂, hι₂, hτι₂, w₂, hw₂, hw₂₁⟩ :=
    AlgebraicGeometry.exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper
      k f hG p₁ hn₁ D₁ τ₁ hτ₁f V₁ ι₁ hτι₁
  have : IsIntegral P₂ := hP₂
  have : IsProper π := hπ
  have : Nonempty (V₂ : Scheme.{u}) := hV₂
  have : IsOpenImmersion ι₂ := hι₂
  have hp₂ : IsProper (π ≫ p₁) := inferInstance
  have hτ₂ : IsProper ((π ∣_ D₁) ≫ τ₁) := inferInstance
  have hτ₂f : ((π ∣_ D₁) ≫ τ₁) ≫ f = (π ⁻¹ᵁ D₁).ι ≫ π ≫ p₁ := by
    rw [Category.assoc, hτ₁f, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hτι₂' : ι₂ ≫ ((π ∣_ D₁) ≫ τ₁) = V₂.ι := by rw [hτι₂]
  obtain ⟨P₃, π₃, V₃, ι₃, hι₃, a₃, w₃, w₃', hP₃, hn₃, hπ₃, hdim₃, hV₃, hι₃o, hc₃, hm₃, hcod₃, -,
      hw₃₁, hw₃'₁, hsw⟩ :=
    exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one
      k f L (π ≫ p₁) hn₂ (π ⁻¹ᵁ D₁) ((π ∣_ D₁) ≫ τ₁) hτ₂f V₂ ι₂ hτι₂' w₂ hw₂ hw₂₁
  have : IsIntegral P₃ := hP₃
  have : IsProper π₃ := hπ₃
  have : Nonempty (V₃ : Scheme.{u}) := hV₃
  have : IsOpenImmersion ι₃ := hι₃o
  have hp₃ : IsProper (π₃ ≫ π ≫ p₁) := inferInstance
  obtain ⟨hu, ha⟩ :=
    GoodReductionJacobian.PartialAction.unitActs_and_assoc_of_compatible_of_maximal
      k f L (π₃ ≫ π ≫ p₁) V₃ ι₃ hι₃ a₃ hc₃ hm₃
  obtain ⟨P₀, hdimW, hst, hP₀, he⟩ :=
    exists_stable_defined_one_of_closure_image_eq_closure_singleton
      k f L (π₃ ≫ π ≫ p₁) a₃ hu ha hcod₃ w₃ w₃' hw₃₁ hw₃'₁ hsw
  have : Nonempty G := ⟨(L.one (𝟙 _)).1.base (fieldPoint k)⟩
  have hdimG : topologicalKrullDim G = g :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le f g)
      (SmoothOfRelativeDimension.le_topologicalKrullDim f g)
  rw [hdim₃, hdimG] at hdimW
  exact ⟨P₃, π₃ ≫ π ≫ p₁, V₃, ι₃, hι₃, a₃, closure {w₃'}, P₀, hp₃, hP₃, hn₃, hV₃, hι₃o, hc₃, hm₃,
    hcod₃, isClosed_closure, hdimW, hst, hP₀, he⟩

end Assembly

end GoodModel

end AbelianVarieties.NOSProofs.StableLocus

namespace GoodReductionJacobian.PartialAction

theorem
    exists_compatible_stable_defined_one_of_not_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (V : G.Opens) (_ : Nonempty (V : Scheme.{u})) (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of
      k))
      (_ : IsSeparated p) (_ : LocallyOfFiniteType p) (_ : IsIntegral P)
      (ι : (V : Scheme.{u}) ⟶ P) (_ : IsOpenImmersion ι) (hι : ι ≫ p = V.ι ≫ f)
      (a : PartialAction k f p), a.Compatible L V ι hι ∧ a.UnitActs L ∧ a.Assoc L ∧
      ∃ (W : Set ↥P), IsClosed W ∧ a.Stable W ∧ topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞) ∧
        ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
          P₀.1 (IsLocalRing.closedPoint k) ∈ W ∧ a.Defined (L.one (𝟙 (Spec (CommRingCat.of k))))
            P₀ := by
  obtain ⟨P, p, V, ι, hι, a, W, P₀, hp, hP, -, hV, hιo, hc, hm, -, hW, hdim, hst, hP₀, he⟩ :=
    AbelianVarieties.NOSProofs.StableLocus.GoodModel.exists_model k f L g hG
  have : IsProper p := hp
  have : Nonempty (V : Scheme.{u}) := hV
  have : IsOpenImmersion ι := hιo
  have : IsIntegral P := hP
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  obtain ⟨hu, ha⟩ :=
    GoodReductionJacobian.PartialAction.unitActs_and_assoc_of_compatible_of_maximal
      k f L p V ι hι a hc hm
  exact ⟨V, hV, P, p, inferInstance, inferInstance, hP, ι, hιo, hι, a, hc, hu, ha, W, hW, hst, hdim,
    P₀, hP₀, he⟩

end GoodReductionJacobian.PartialAction
end

end Src_DotTwoChevalleyPort012

section Src_DotTwoNeronPort199

section

namespace AbelianVarieties.NOSProofs.ModelGluing

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace Gluing

section OpenGenericFibre

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

end OpenGenericFibre

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
  {ι : Type u} [Finite ι] [Nonempty ι]
  (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
  (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i,
    IsIso (e i).1)

noncomputable def w (i : ι) : XK ⟶ Y i :=
  have : IsIso (e i).1 := he i
  inv (e i).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Finite ι] [Nonempty ι] in
include he in
theorem
    e_w (i : ι) :
    (e i).1 ≫ w K gK Y f e he i = pullback.fst (f i) (specGenericFibreInclusion R K) := by
  have : IsIso (e i).1 := he i
  rw [w, IsIso.hom_inv_id_assoc]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Finite ι] [Nonempty ι] in
theorem w_f (i : ι) : w K gK Y f e he i ≫ f i = gK ≫ specGenericFibreInclusion R K := by
  have : IsIso (e i).1 := he i
  rw [w, Category.assoc, pullback.condition, ← Category.assoc]
  congr 1
  rw [IsIso.inv_comp_eq]
  exact (e i).2.symm

scoped instance isOpenImmersion_w (i : ι) : IsOpenImmersion (w K gK Y f e he i) := by
  have : IsIso (e i).1 := he i
  dsimp only [w]
  infer_instance

end Main

end Gluing

end ModelGluing
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ModelGluing
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
universe u
open Gluing in
theorem NeronModelInfra.exists_model_openCover_of_forall_isClosedImmersion_pullback_lift
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι] [Nonempty ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i,
      IsIso (e i).1)
    (hdiag : ∀ i j, i ≠ j → ∀ δ : pullback (e i).1 (e j).1 ⟶ pullback (f i) (f j),
      δ ≫ pullback.fst (f i) (f j) = pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i)
        (specGenericFibreInclusion R K) →
      δ ≫ pullback.snd (f i) (f j) = pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j)
        (specGenericFibreInclusion R K) →
      IsClosedImmersion δ) :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (CommRingCat.of R))
      (eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
      (j : ∀ i, SchemeHomOver (f i) g),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsIso eX.1 ∧
      (∀ i, IsOpenImmersion (j i).1) ∧
      (∀ i, (genericFibreRestrict R K g (f i) (j i)).1 ≫ eX.1 = (e i).1) ∧
      (∀ x : ↥X, ∃ i, x ∈ Set.range (j i).1.base) := by
  classical
  have hI : IsOpenImmersion (specGenericFibreInclusion R K) := inferInstance
  obtain ⟨X, g', hopen, hglue, hcov, hinter, huniv⟩ :=
    AlgebraicGeometry.Scheme.exists_glue_forall_isOpenImmersion_of_forall_isOpenImmersion XK Y (w
      K gK Y f e he)
  have : ∀ i, IsOpenImmersion (g' i) := hopen
  obtain ⟨g, hg, -⟩ := huniv (Spec (CommRingCat.of R)) f (fun i i' => by rw [w_f, w_f])
  obtain ⟨a₀⟩ := (inferInstance : Nonempty ι)
  let h : XK ⟶ X := w K gK Y f e he a₀ ≫ g' a₀
  have hh : ∀ i, w K gK Y f e he i ≫ g' i = h := fun i => hglue i a₀
  have hhg : h ≫ g = gK ≫ specGenericFibreInclusion R K := by
    simp only [h, Category.assoc, hg, w_f]
  have hrange : Set.range h = Set.range (pullback.fst g (specGenericFibreInclusion R K)) := by
    rw [Scheme.Pullback.range_fst]
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine ⟨gK z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hhg]
    · rintro x ⟨t, ht⟩
      have hx : x ∈ ⋃ i, Set.range (g' i).base := by rw [hcov]; trivial
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      have hy : y ∈ Set.range (pullback.fst (f i) (specGenericFibreInclusion R K)) := by
        rw [Scheme.Pullback.range_fst]
        refine ⟨t, ?_⟩
        rw [ht, ← Scheme.Hom.comp_apply, hg]
      obtain ⟨z, rfl⟩ := hy
      refine ⟨(e i).1 z, ?_⟩
      rw [← hh i]
      change (g' i) (w K gK Y f e he i ((e i).1 z)) = (g' i) _
      rw [← Scheme.Hom.comp_apply _ (w K gK Y f e he i), e_w]
  let θ := IsOpenImmersion.isoOfRangeEq h (pullback.fst g (specGenericFibreInclusion R K)) hrange
  have hθ : θ.hom ≫ pullback.fst g (specGenericFibreInclusion R K) = h :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hθ2 : θ.hom ≫ pullback.snd g (specGenericFibreInclusion R K) = gK := by
    rw [← cancel_mono (specGenericFibreInclusion R K), Category.assoc, ← pullback.condition,
      ← Category.assoc, hθ, hhg]
  let eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK :=
    ⟨θ.inv, by rw [← hθ2, Iso.inv_hom_id_assoc]⟩
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers ι Y g' (fun x => by
    have hx : x ∈ ⋃ i, Set.range (g' i).base := by rw [hcov]; trivial
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, y, rfl⟩)
  have sourceLocal (P : MorphismProperty Scheme.{u})
      (Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop)
      [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance
  have : IsZariskiLocalAtSource @Smooth.{u} := sourceLocal _ RingHom.Smooth
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} := sourceLocal _ RingHom.FiniteType
  have hsm : Smooth g :=
    IsZariskiLocalAtSource.of_openCover (P := @Smooth) 𝒰 fun i => by
      change ι at i
      change Smooth (g' i ≫ g); rw [hg]; exact (hf i).1
  have hlft : LocallyOfFiniteType g :=
    IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰 fun i => by
      change ι at i
      change LocallyOfFiniteType (g' i ≫ g); rw [hg]; exact (hf i).2.2.1
  have hqc : QuasiCompact g := by
    have : CompactSpace ↥X := by
      constructor
      rw [← hcov]
      let : Fintype ι := Fintype.ofFinite ι
      refine isCompact_iUnion fun i => ?_
      have : QuasiCompact (f i) := (hf i).2.2.2
      have : CompactSpace ↥(Y i) := QuasiCompact.compactSpace_of_compactSpace (f i)
      exact isCompact_range (g' i).continuous
    exact quasiCompact_of_compactSpace g
  have hsep : IsSeparated g := by
    refine ⟨?_⟩
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
      (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 g g)
    rintro ⟨a, b⟩
    change ι at a b
    change IsClosedImmersion (pullback.snd (pullback.diagonal g)
      (pullback.map (g' a ≫ g) (g' b ≫ g) g g (g' a) (g' b) (𝟙 _) (Category.comp_id _)
        (Category.comp_id _)))
    have hw' : pullback.fst (g' a) (g' b) ≫ (g' a ≫ g) = pullback.snd (g' a) (g' b) ≫ (g' b ≫ g)
      := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    let n : pullback (g' a) (g' b) ⟶ pullback (g' a ≫ g) (g' b ≫ g) :=
      pullback.lift (pullback.fst (g' a) (g' b)) (pullback.snd (g' a) (g' b)) hw'
    have hn : pullback.snd (pullback.diagonal g)
        (pullback.map (g' a ≫ g) (g' b ≫ g) g g (g' a) (g' b) (𝟙 _) (Category.comp_id _)
          (Category.comp_id _)) =
        (pullbackDiagonalMapIdIso (g' a) (g' b) g).hom ≫ n := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullbackDiagonalMapIdIso_hom_fst]
      · rw [Category.assoc, pullback.lift_snd, pullbackDiagonalMapIdIso_hom_snd]
    rw [hn]
    suffices hn' : IsClosedImmersion n by infer_instance
    by_cases hab : a = b
    · subst hab
      have hsepa : IsSeparated (g' a ≫ g) := by rw [hg]; exact (hf a).2.1
      have hn2 : n = pullback.fst (g' a) (g' a) ≫ pullback.diagonal (g' a ≫ g) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        · rw [pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id,
            fst_eq_snd_of_mono_eq]
      rw [hn2]
      infer_instance
    · have hP : IsPullback (w K gK Y f e he a) (w K gK Y f e he b) (g' a) (g' b) := by
        refine (IsOpenImmersion.isPullback (w K gK Y f e he b) (w K gK Y f e he a) (g' b) (g' a)
          (hglue a b) ?_).flip
        ext y
        constructor
        · intro hy
          have hy' : (g' a) y ∈ Set.range (g' a) ∩ Set.range (g' b) := ⟨⟨y, rfl⟩, hy⟩
          rw [hinter a b hab] at hy'
          obtain ⟨z, hz⟩ := hy'
          exact ⟨z, (g' a).isOpenEmbedding.injective (by rwa [← Scheme.Hom.comp_apply])⟩
        · rintro ⟨z, rfl⟩
          change (g' a) ((w K gK Y f e he a) z) ∈ Set.range (g' b)
          have : (g' a) ((w K gK Y f e he a) z) ∈ Set.range (w K gK Y f e he a ≫ g' a) :=
            ⟨z, by rw [Scheme.Hom.comp_apply]⟩
          rw [← hinter a b hab] at this
          exact this.2
      have key : ∀ {fa : Y a ⟶ Spec (CommRingCat.of R)} {fb : Y b ⟶ Spec (CommRingCat.of R)}
          (ha : fa = f a) (hb : fb = f b)
          (hw : w K gK Y f e he a ≫ fa = w K gK Y f e he b ≫ fb),
          IsClosedImmersion (pullback.lift (w K gK Y f e he a) (w K gK Y f e he b) hw : XK ⟶
            pullback fa fb) := by
        intro fa fb ha hb hw
        subst ha hb
        have : IsIso (e a).1 := he a
        have : IsIso (e b).1 := he b
        let δ : pullback (e a).1 (e b).1 ⟶ pullback (f a) (f b) :=
          (pullback.fst (e a).1 (e b).1 ≫ (e a).1) ≫ pullback.lift (w K gK Y f e he a) (w K gK Y f
            e he b) hw
        have hδ : IsClosedImmersion δ := by
          refine hdiag a b hab δ ?_ ?_
          · simp only [δ, Category.assoc, pullback.lift_fst]
            exact congrArg (pullback.fst (e a).1 (e b).1 ≫ ·) (e_w K gK Y f e he a)
          · simp only [δ, Category.assoc, pullback.lift_snd]
            rw [← Category.assoc, pullback.condition, Category.assoc]
            exact congrArg (pullback.snd (e a).1 (e b).1 ≫ ·) (e_w K gK Y f e he b)
        have : pullback.lift (w K gK Y f e he a) (w K gK Y f e he b) hw =
            inv (pullback.fst (e a).1 (e b).1 ≫ (e a).1) ≫ δ := by
          rw [IsIso.eq_inv_comp]
        rw [this]
        infer_instance
      have hm := key (hg a) (hg b)
        (by rw [← Category.assoc, hglue a b, Category.assoc])
      have hn3 : n = hP.isoPullback.inv ≫
          pullback.lift (w K gK Y f e he a) (w K gK Y f e he b)
            (by rw [← Category.assoc, hglue a b, Category.assoc]) := by
        rw [Iso.eq_inv_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, IsPullback.isoPullback_hom_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, IsPullback.isoPullback_hom_snd]
      rw [hn3]
      infer_instance
  refine ⟨X, g, eX, fun i => ⟨g' i, hg i⟩, hsm, hsep, hlft, hqc, inferInstance, fun i => hopen i,
    fun i => ?_,
    fun x => ?_⟩
  · change (genericFibreRestrict R K g (f i) ⟨g' i, hg i⟩).1 ≫ θ.inv = (e i).1
    rw [Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, Category.assoc, hθ, ← hh i, ← Category.assoc, e_w]
    · rw [genericFibreRestrict_coe_comp_snd, Category.assoc, hθ2, (e i).2]
  · have hx : x ∈ ⋃ i, Set.range (g' i).base := by rw [hcov]; trivial
    exact Set.mem_iUnion.mp hx
end
end

section

namespace AbelianVarieties.NOSProofs.SpecialFibreComponents

open CategoryTheory hiding IsPreconnected
open CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra

universe u

namespace MaxSpecial

section Top

variable {X : Type u} [TopologicalSpace X]

def IsMax (x : X) : Prop := ∀ x' : X, x' ⤳ x → x' = x

theorem isMax_iff_mem_genericPoints [QuasiSober X] [T0Space X] (x : X) :
    IsMax x ↔ x ∈ genericPoints X := by
  constructor
  · intro hx
    obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
      isClosed_irreducibleComponent
    have hηx : η ⤳ x := hη.specializes mem_irreducibleComponent
    have := hx η hηx
    subst this
    change closure {η} ∈ irreducibleComponents X
    rw [hη.def]
    exact irreducibleComponent_mem_irreducibleComponents η
  · intro hx x' hx'
    have hZ : closure ({x} : Set X) ∈ irreducibleComponents X := hx
    have hsub : closure ({x} : Set X) ⊆ closure {x'} := by
      rw [← specializes_iff_closure_subset]; exact hx'
    have hle : closure ({x'} : Set X) ≤ closure {x} := hZ.2 isIrreducible_singleton.closure hsub
    have h1 : x' ⤳ x := hx'
    have h2 : x ⤳ x' := specializes_iff_closure_subset.mpr hle
    exact (h1.antisymm h2).eq

theorem finite_isMax [QuasiSober X] [T0Space X] [TopologicalSpace.NoetherianSpace X] :
    Set.Finite {x : X | IsMax x} := by
  have : {x : X | IsMax x} = genericPoints X := by
    ext x; exact isMax_iff_mem_genericPoints x
  rw [this]
  exact genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

theorem exists_isMax_specializes [QuasiSober X] [T0Space X] (z : X) : ∃ x : X, IsMax x ∧ x ⤳ z := by
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := z))
    isClosed_irreducibleComponent
  refine ⟨η, (isMax_iff_mem_genericPoints η).mpr ?_, hη.specializes mem_irreducibleComponent⟩
  change closure {η} ∈ irreducibleComponents X
  rw [hη.def]
  exact irreducibleComponent_mem_irreducibleComponents z

variable (huniq : ∀ x : X, ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = irreducibleComponent x)

include huniq in
theorem isMax_unique [QuasiSober X] [T0Space X] {x₁ x₂ z : X} (h₁ : IsMax x₁) (h₂ : IsMax x₂)
    (hz₁ : x₁ ⤳ z) (hz₂ : x₂ ⤳ z) : x₁ = x₂ := by
  rw [isMax_iff_mem_genericPoints] at h₁ h₂
  have e₁ := huniq z _ h₁ (specializes_iff_mem_closure.mp hz₁)
  have e₂ := huniq z _ h₂ (specializes_iff_mem_closure.mp hz₂)
  have : closure ({x₁} : Set X) = closure {x₂} := e₁.trans e₂.symm
  exact (isGenericPoint_closure.eq (this ▸ isGenericPoint_closure))

include huniq in
theorem exists_open_isolating [QuasiSober X] [T0Space X] [TopologicalSpace.NoetherianSpace X]
    {x : X} (hx : IsMax x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (∀ z ∈ V, x ⤳ z) ∧ (∀ z, x ⤳ z → z ∈ V) := by
  have hxg := (isMax_iff_mem_genericPoints x).mp hx
  have hZ : closure ({x} : Set X) ∈ irreducibleComponents X := hxg
  let B : Set X := ⋃ Z ∈ {Z ∈ irreducibleComponents X | Z ≠ closure {x}}, Z
  have hB : IsClosed B := by
    apply Set.Finite.isClosed_biUnion
    · exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset (fun Z hZ => hZ.1)
    · intro Z hZ; exact isClosed_of_mem_irreducibleComponents _ hZ.1
  refine ⟨Bᶜ, hB.isOpen_compl, ?_, ?_, ?_⟩
  · intro hxB
    obtain ⟨Z, hZmem, hxZ⟩ := Set.mem_iUnion₂.mp hxB
    have := huniq x Z hZmem.1 hxZ
    have := hZmem.2 (this.trans (huniq x _ hZ (subset_closure (Set.mem_singleton x))).symm)
    exact this
  · intro z hz
    have hc : irreducibleComponent z = closure {x} := by
      by_contra hne
      exact hz (Set.mem_iUnion₂.mpr ⟨irreducibleComponent z,
        ⟨irreducibleComponent_mem_irreducibleComponents z, hne⟩,
        mem_irreducibleComponent⟩)
    exact specializes_iff_mem_closure.mpr (hc ▸ mem_irreducibleComponent)
  · intro z hxz hzB
    obtain ⟨Z, hZmem, hzZ⟩ := Set.mem_iUnion₂.mp hzB
    have e1 := huniq z Z hZmem.1 hzZ
    have e2 := huniq z _ hZ (specializes_iff_mem_closure.mp hxz)
    exact hZmem.2 (e1.trans e2.symm)

end Top

section SmoothField

theorem exists_preconnected_nhd {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsPreconnected (U : Set X) := by
  let B : Set X := ⋃ Z ∈ {Z ∈ irreducibleComponents X | x ∉ Z}, Z
  have hB : IsClosed B := by
    apply Set.Finite.isClosed_biUnion
    · exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset (fun Z hZ => hZ.1)
    · intro Z hZ; exact isClosed_of_mem_irreducibleComponents _ hZ.1
  refine ⟨⟨Bᶜ, hB.isOpen_compl⟩, fun h => ?_, ?_⟩
  · obtain ⟨Z, hZ, hxZ⟩ := Set.mem_iUnion₂.mp h
    exact hZ.2 hxZ
  · have hcover : (Bᶜ : Set X) = ⋃₀ {S | ∃ Z ∈ irreducibleComponents X, x ∈ Z ∧ S = Z ∩ Bᶜ} := by
      ext z
      constructor
      · intro hz
        refine ⟨irreducibleComponent z ∩ Bᶜ, ⟨irreducibleComponent z,
          irreducibleComponent_mem_irreducibleComponents z, ?_, rfl⟩,
          mem_irreducibleComponent, hz⟩
        by_contra hxZ
        exact hz (Set.mem_iUnion₂.mpr ⟨irreducibleComponent z,
          ⟨irreducibleComponent_mem_irreducibleComponents z, hxZ⟩,
          mem_irreducibleComponent⟩)
      · rintro ⟨S, ⟨Z, -, -, rfl⟩, hzS⟩
        exact hzS.2
    change IsPreconnected (Bᶜ : Set X)
    rw [hcover]
    apply isPreconnected_sUnion x
    · rintro S ⟨Z, hZ, hxZ, rfl⟩
      exact ⟨hxZ, fun h => (Set.mem_iUnion₂.mp h).elim fun Z' hZ' => hZ'.1.2 hZ'.2⟩
    · rintro S ⟨Z, hZ, hxZ, rfl⟩
      have hZirr : IsPreirreducible Z := hZ.1.isPreirreducible
      have : IsPreirreducible (Z ∩ Bᶜ) := by
        intro u v hu hv ⟨a, ⟨haZ, haB⟩, hau⟩ ⟨b, ⟨hbZ, hbB⟩, hbv⟩
        obtain ⟨c, hcZ, ⟨hcu, hcB⟩, hcv, -⟩ := hZirr (u ∩ Bᶜ) (v ∩ Bᶜ) (hu.inter hB.isOpen_compl)
          (hv.inter hB.isOpen_compl) ⟨a, haZ, hau, haB⟩ ⟨b, hbZ, hbv, hbB⟩
        exact ⟨c, ⟨hcZ, hcB⟩, hcu, hcv⟩
      exact this.isPreconnected

theorem
    isDomain_stalk_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k))
    [Smooth g] [LocallyOfFiniteType g] [CompactSpace X] (x : X) : IsDomain (X.presheaf.stalk x) :=
      by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherian X := {}
  obtain ⟨U, hxU, hU⟩ := exists_preconnected_nhd x
  have : PreconnectedSpace (U : Scheme.{u}) := isPreconnected_iff_preconnectedSpace.mp hU
  have : Nonempty (U : Scheme.{u}) := ⟨⟨x, hxU⟩⟩
  have hint : IsIntegral (U : Scheme.{u}) :=
    AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace (U.ι ≫ g)
  let xU : (U : Scheme.{u}) := ⟨x, hxU⟩
  have : IsDomain ((U : Scheme.{u}).presheaf.stalk xU) := inferInstance
  exact Function.Injective.isDomain (U.ι.stalkMap xU).hom
    (ConcreteCategory.injective_of_mono_of_preservesPullback (U.ι.stalkMap xU))

theorem
    unique_component_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k))
    [Smooth g] [LocallyOfFiniteType g] [CompactSpace X] :
    ∀ x : X, ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = irreducibleComponent x := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  intro x Z hZ hxZ
  exact (AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk (isDomain_stalk_of_smooth
    g) x).2 Z hZ hxZ

end SmoothField

theorem main
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
      [QuasiCompact f] :
    Set.Finite {ξ : Y | f.base ξ = IsLocalRing.closedPoint R ∧
        ∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ} ∧
    (∀ y : Y, f.base y = IsLocalRing.closedPoint R →
      ∃! ξ : Y, (f.base ξ = IsLocalRing.closedPoint R ∧
        (∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ)) ∧ ξ ⤳ y) ∧
    (∀ ξ : Y, f.base ξ = IsLocalRing.closedPoint R →
      (∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ) →
      ∃ V : Y.Opens, ξ ∈ V ∧ (∀ y' : Y, f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V) ∧
        (∀ y' : Y, y' ∈ V → f.base y' = IsLocalRing.closedPoint R → ξ ⤳ y') ∧
        (∀ y' : Y, f.base y' = IsLocalRing.closedPoint R → ξ ⤳ y' → y' ∈ V)) := by
  set p₀ : (Spec (CommRingCat.of R) : Scheme.{u}) := IsLocalRing.closedPoint R with hp₀
  let Xk : Scheme.{u} := f.fiber p₀
  let ι : Xk ⟶ Y := f.fiberι p₀
  let g : Xk ⟶ Spec (CommRingCat.of ↑((Spec (CommRingCat.of R)).residueField p₀)) :=
    f.fiberToSpecResidueField p₀
  have hemb : Topology.IsEmbedding ι.base := ι.isEmbedding
  have hrange : Set.range ι.base = {y : Y | f.base y = p₀} := by
    change Set.range (f.fiberι p₀) = _
    rw [Scheme.Hom.range_fiberι]; rfl
  have hS : IsClosed {y : Y | f.base y = p₀} := by
    change IsClosed (f.base ⁻¹' {p₀})
    exact IsClosed.preimage f.base.hom.continuous
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p₀).mpr (IsLocalRing.maximalIdeal.isMaximal
        R))
  have hcemb : Topology.IsClosedEmbedding ι.base := ⟨hemb, by rw [hrange]; exact hS⟩
  have smoothBaseChange {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) [Smooth a] :
      Smooth (pullback.snd a b) := inferInstance
  have finiteTypeBaseChange {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
      [LocallyOfFiniteType a] : LocallyOfFiniteType (pullback.snd a b) := inferInstance
  have : Smooth g := smoothBaseChange f ((Spec (CommRingCat.of R)).fromSpecResidueField p₀)
  have : LocallyOfFiniteType g :=
    finiteTypeBaseChange f ((Spec (CommRingCat.of R)).fromSpecResidueField p₀)
  have : IsLocallyNoetherian Xk := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherian Xk := {}
  have huniq := unique_component_of_smooth g
  have hmem : ∀ {y : Y}, f.base y = p₀ → ∃ x : Xk, ι.base x = y := fun {y} hy => by
    have : y ∈ Set.range ι.base := by rw [hrange]; exact hy
    exact this
  have hbase : ∀ x : Xk, f.base (ι.base x) = p₀ := fun x => by
    have : ι.base x ∈ Set.range ι.base := ⟨x, rfl⟩
    rw [hrange] at this; exact this
  have hspec : ∀ x x' : Xk, ι.base x ⤳ ι.base x' ↔ x ⤳ x' := fun x x' =>
    hemb.isInducing.specializes_iff
  have hdict : ∀ x : Xk, IsMax x ↔
      (f.base (ι.base x) = p₀ ∧ ∀ y' : Y, y' ⤳ ι.base x → f.base y' = p₀ → y' = ι.base x) := by
    intro x
    constructor
    · intro hx
      refine ⟨hbase x, fun y' hy' hy'S => ?_⟩
      obtain ⟨x', rfl⟩ := hmem hy'S
      rw [hx x' ((hspec _ _).mp hy')]
    · rintro ⟨-, hx⟩ x' hx'
      exact hemb.injective (hx _ ((hspec _ _).mpr hx') (hbase x'))
  refine ⟨?_, ?_, ?_⟩
  · apply ((finite_isMax (X := ↥Xk)).image ι.base).subset
    rintro ξ ⟨hξ, hmax⟩
    obtain ⟨x, rfl⟩ := hmem hξ
    exact ⟨x, (hdict x).mpr ⟨hξ, hmax⟩, rfl⟩
  · intro y hy
    obtain ⟨z, rfl⟩ := hmem hy
    obtain ⟨x, hx, hxz⟩ := exists_isMax_specializes z
    refine ⟨ι.base x, ⟨(hdict x).mp hx, (hspec _ _).mpr hxz⟩, ?_⟩
    rintro ξ' ⟨hξ', hξ'z⟩
    obtain ⟨x', rfl⟩ := hmem hξ'.1
    rw [isMax_unique huniq ((hdict x').mpr hξ') hx ((hspec _ _).mp hξ'z) hxz]
  · intro ξ hξ hmax
    obtain ⟨x, rfl⟩ := hmem hξ
    have hx : IsMax x := (hdict x).mpr ⟨hξ, hmax⟩
    obtain ⟨V₀, hV₀, hxV₀, hV₀spec, hspecV₀⟩ := exists_open_isolating huniq hx
    have hC : IsClosed (ι.base '' V₀ᶜ) := hcemb.isClosedMap _ hV₀.isClosed_compl
    refine ⟨⟨(ι.base '' V₀ᶜ)ᶜ, hC.isOpen_compl⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x', hx', hxx'⟩
      exact hx' (hemb.injective hxx' ▸ hxV₀)
    · intro y' hy' hy'C
      obtain ⟨x', -, rfl⟩ := hy'C
      exact hy' (hbase x')
    · intro y' hy'V hy'S
      obtain ⟨z, rfl⟩ := hmem hy'S
      have hz : z ∈ V₀ := by
        by_contra hz; exact hy'V ⟨z, hz, rfl⟩
      exact (hspec _ _).mpr (hV₀spec z hz)
    · intro y' hy'S hξy'
      obtain ⟨z, rfl⟩ := hmem hy'S
      rintro ⟨z', hz', hzz'⟩
      exact hz' (hemb.injective hzz' ▸ hspecV₀ z ((hspec _ _).mp hξy'))

end MaxSpecial

end SpecialFibreComponents
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SpecialFibreComponents
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
universe u
theorem
    NeronModelInfra.finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
      [QuasiCompact f] :
    Set.Finite {ξ : Y | f.base ξ = IsLocalRing.closedPoint R ∧
        ∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ} ∧
    (∀ y : Y, f.base y = IsLocalRing.closedPoint R →
      ∃! ξ : Y, (f.base ξ = IsLocalRing.closedPoint R ∧
        (∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ)) ∧ ξ ⤳ y) ∧
    (∀ ξ : Y, f.base ξ = IsLocalRing.closedPoint R →
      (∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ) →
      ∃ V : Y.Opens, ξ ∈ V ∧ (∀ y' : Y, f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V) ∧
        (∀ y' : Y, y' ∈ V → f.base y' = IsLocalRing.closedPoint R → ξ ⤳ y') ∧
        (∀ y' : Y, f.base y' = IsLocalRing.closedPoint R → ξ ⤳ y' → y' ∈ V)) :=
  MaxSpecial.main f
end
end

section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Topology

universe u

theorem
 not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension_of_isIntegral
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ :
      IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    [IsIntegral Y₁]
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (hne : ∀ (U : Y₁.Opens), ξ₁ ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f₁) f₂,
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 ≠
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁
      (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂
      (specGenericFibreInclusion R K)) :
    ξ₁ ∉ closure ((pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩
        {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R})) := by
  intro hmem
  obtain ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩ := hf₁
  obtain ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ := hf₂
  have : IsLocallyNoetherian (pullback f₁ f₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f₁ f₂ ≫ f₁)
  have : CompactSpace ↥(pullback f₁ f₂) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f₁ f₂ ≫ f₁)
  have : IsNoetherian (pullback f₁ f₂) := {}
  have : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  have : CompactSpace ↥Y₁ := QuasiCompact.compactSpace_of_compactSpace f₁
  set Z : Set ↥(pullback f₁ f₂) := closure (Set.range δ.base) ∩
    {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R} with hZdef
  have hZclosed : IsClosed Z := isClosed_closure.inter
    ((IsLocalRing.isClosed_singleton_closedPoint (R := R)).preimage
      (f₁.continuous.comp (pullback.fst f₁ f₂).continuous))
  have hZc : IsConstructible Z :=
    isConstructible_compl.mp
      ((TopologicalSpace.NoetherianSpace.isCompact Zᶜ).isConstructible hZclosed.isOpen_compl)
  obtain ⟨η₀, ⟨hη₀, hη₀k⟩, hη₀₁⟩ :=
    AlgebraicGeometry.mem_image_of_mem_closure_image_of_forall_specializes (pullback.fst f₁ f₂)
      hZc hmem
      (fun q hq => hξ₁gen _ hq.2)
  obtain ⟨hopen, hlocus, hsupp⟩ :=
    NeronModelInfra.isOpenImmersion_toImage_and_range_toImage_and_range_imageInc_of_genericFibre
      K gK f₁ f₂ ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩ ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ e₁ he₁ e₂ he₂ δ hδ₁ hδ₂
  have hη₀' : η₀ ∈ Set.range δ.imageι.base := by rw [hsupp]; exact hη₀
  obtain ⟨η, rfl⟩ := hη₀'
  have hiso := NeronModelInfra.isIso_stalkMap_imageInc_fst_of_fst_eq K gK f₁ f₂ ⟨hsm₁, hsep₁,
    hlft₁, hqc₁⟩
    ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ e₁ he₁ e₂ he₂ ξ₁ hξ₁ hξ₁gen δ hδ₁ hδ₂ η hη₀₁
  obtain ⟨U, hU, u, hu⟩ :=
    NeronModelInfra.exists_nhds_extension_of_isIso_stalkMap_imageInc_fst K gK f₁ f₂ ⟨hsm₁, hsep₁,
      hlft₁, hqc₁⟩
      ⟨hsm₂, hsep₂, hlft₂, hqc₂⟩ e₁ he₁ e₂ he₂ ξ₁ hξ₁ δ hδ₁ hδ₂ hopen hlocus η hη₀₁ hiso
  exact hne U hU u hu

end NeronModelInfra
end

section

namespace AbelianVarieties.NOSProofs.LocalNonextension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Topology

universe u

namespace GenericRestrictions

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
  {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))

theorem genericFibreRestrict_comp {A B C : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of R)}
    {b : B ⟶ Spec (CommRingCat.of R)} {c : C ⟶ Spec (CommRingCat.of R)}
    (φ : SchemeHomOver a b) (ψ : SchemeHomOver b c) :
    (genericFibreRestrict R K c a (schemeHomOverComp φ ψ)).1 =
      (genericFibreRestrict R K b a φ).1 ≫ (genericFibreRestrict R K c b ψ).1 := by
  apply pullback.hom_ext
  · rw [genericFibreRestrict_coe_comp_fst, Category.assoc, genericFibreRestrict_coe_comp_fst,
      ← Category.assoc, genericFibreRestrict_coe_comp_fst, Category.assoc]
    rfl
  · rw [genericFibreRestrict_coe_comp_snd, Category.assoc, genericFibreRestrict_coe_comp_snd,
      genericFibreRestrict_coe_comp_snd]

theorem genericFibreRestrict_congr {A B : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of R)}
    {b : B ⟶ Spec (CommRingCat.of R)} (φ ψ : SchemeHomOver a b) (h : φ.1 = ψ.1) :
    (genericFibreRestrict R K b a φ).1 = (genericFibreRestrict R K b a ψ).1 := by
  have : φ = ψ := Subtype.ext h
  subst this
  rfl

end GenericRestrictions

end LocalNonextension
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.LocalNonextension
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Topology
universe u
open GenericRestrictions in
theorem
    NeronModelInfra.not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsIso e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.1)
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (hne : ∀ (U : Y₁.Opens), ξ₁ ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f₁) f₂,
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 ≠
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁
      (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂
      (specGenericFibreInclusion R K)) :
    ξ₁ ∉ closure ((pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩
        {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R})) := by
  intro hmem
  obtain ⟨hsm₁, hsep₁, hlft₁, hqc₁⟩ := hf₁
  have : IsIso e₁.1 := he₁
  have : IsIso e₂.1 := he₂
  have : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  have : CompactSpace ↥Y₁ := QuasiCompact.compactSpace_of_compactSpace f₁
  have : IsNoetherian Y₁ := {}
  have hdom : ∀ x : ↥Y₁, IsDomain (Y₁.presheaf.stalk x) := fun x =>
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R
      f₁ x).1
  obtain ⟨hUopen, -⟩ := AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk hdom ξ₁
  let U₁ : Y₁.Opens := ⟨irreducibleComponent ξ₁, hUopen⟩
  have hξU : ξ₁ ∈ U₁ := mem_irreducibleComponent
  have : IsReduced Y₁ := by
    have : ∀ x : ↥Y₁, IsReduced (Y₁.presheaf.stalk x) := fun x => inferInstance
    exact isReduced_of_isReduced_stalk Y₁
  have : IrreducibleSpace ↥(U₁ : Scheme.{u}) :=
    Subtype.irreducibleSpace (isIrreducible_irreducibleComponent (x := ξ₁))
  have : IsIntegral (U₁ : Scheme.{u}) := isIntegral_of_irreducibleSpace_of_isReduced _
  let f₁' : (U₁ : Scheme.{u}) ⟶ Spec (CommRingCat.of R) := U₁.ι ≫ f₁
  have hf₁' : Smooth f₁' ∧ IsSeparated f₁' ∧ LocallyOfFiniteType f₁' ∧ QuasiCompact f₁' := by
    have : TopologicalSpace.NoetherianSpace ↥(U₁ : Scheme.{u}) :=
      (inferInstance : TopologicalSpace.NoetherianSpace (U₁ : Set ↥Y₁))
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  let ρ : SchemeHomOver f₁' f₁ := ⟨U₁.ι, rfl⟩
  let r := (genericFibreRestrict R K f₁ f₁' ρ).1
  have hr : r ≫ pullback.fst f₁ (specGenericFibreInclusion R K) =
      pullback.fst f₁' (specGenericFibreInclusion R K) ≫ U₁.ι :=
    genericFibreRestrict_coe_comp_fst R K f₁ f₁' ρ
  have hro : IsOpenImmersion r := by
    have : IsOpenImmersion (r ≫ pullback.fst f₁ (specGenericFibreInclusion R K)) := by
      rw [hr]; infer_instance
    exact IsOpenImmersion.of_comp _ (pullback.fst f₁ (specGenericFibreInclusion R K))
  let e₁' : SchemeHomOver (pullback.snd f₁' (specGenericFibreInclusion R K)) gK :=
    schemeHomOverComp (genericFibreRestrict R K f₁ f₁' ρ) e₁
  have he₁' : IsOpenImmersion e₁'.1 := by
    change IsOpenImmersion (r ≫ e₁.1); infer_instance
  let ξ₁' : ↥(U₁ : Scheme.{u}) := ⟨ξ₁, hξU⟩
  have hξ₁' : f₁'.base ξ₁' = IsLocalRing.closedPoint R := by
    change f₁.base (U₁.ι.base ξ₁') = _
    rw [Scheme.Opens.ι_apply]; exact hξ₁
  have hξ₁gen' : ∀ y : ↥(U₁ : Scheme.{u}), f₁'.base y = IsLocalRing.closedPoint R → ξ₁' ⤳ y := by
    intro y hy
    exact (U₁.ι.isOpenEmbedding.isEmbedding.toIsInducing.specializes_iff).mp (hξ₁gen y.1 hy)
  have hcond : (pullback.fst e₁'.1 e₂.1 ≫ pullback.fst f₁' (specGenericFibreInclusion R K)) ≫ f₁' =
      (pullback.snd e₁'.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) ≫ f₂ := by
    have hi : pullback.fst e₁'.1 e₂.1 ≫ pullback.snd f₁' (specGenericFibreInclusion R K) =
        (pullback.fst e₁'.1 e₂.1 ≫ e₁'.1) ≫ gK := by rw [Category.assoc, e₁'.2]
    have hj : pullback.snd e₁'.1 e₂.1 ≫ pullback.snd f₂ (specGenericFibreInclusion R K) =
        (pullback.snd e₁'.1 e₂.1 ≫ e₂.1) ≫ gK := by rw [Category.assoc, e₂.2]
    rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, ← Category.assoc,
      ← Category.assoc, hi, hj, pullback.condition]
  let δ' : pullback e₁'.1 e₂.1 ⟶ pullback f₁' f₂ :=
    pullback.lift (pullback.fst e₁'.1 e₂.1 ≫ pullback.fst f₁' (specGenericFibreInclusion R K))
      (pullback.snd e₁'.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K)) hcond
  have hδ'₁ : δ' ≫ pullback.fst f₁' f₂ = pullback.fst e₁'.1 e₂.1 ≫ pullback.fst f₁' _ :=
    pullback.lift_fst _ _ _
  have hδ'₂ : δ' ≫ pullback.snd f₁' f₂ = pullback.snd e₁'.1 e₂.1 ≫ pullback.fst f₂ _ :=
    pullback.lift_snd _ _ _
  let m : pullback f₁' f₂ ⟶ pullback f₁ f₂ :=
    pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) rfl (by rw [Category.comp_id, Category.id_comp])
  let s : pullback e₁'.1 e₂.1 ⟶ pullback e₁.1 e₂.1 :=
    pullback.map _ _ _ _ r (𝟙 _) (𝟙 XK) (by rw [Category.comp_id]; rfl) (by rw [Category.comp_id,
      Category.id_comp])
  have hsm : δ' ≫ m = s ≫ δ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hδ₁]
      change δ' ≫ pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) _ _ ≫ pullback.fst f₁ f₂ =
        pullback.map _ _ _ _ r (𝟙 _) (𝟙 XK) _ _ ≫ pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ _
      rw [pullback.lift_fst, ← Category.assoc, hδ'₁, ← Category.assoc, pullback.lift_fst,
        Category.assoc,
        Category.assoc, hr]
    · rw [Category.assoc, Category.assoc, hδ₂]
      change δ' ≫ pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) _ _ ≫ pullback.snd f₁ f₂ =
        pullback.map _ _ _ _ r (𝟙 _) (𝟙 XK) _ _ ≫ pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ _
      rw [pullback.lift_snd, ← Category.assoc, hδ'₂, ← Category.assoc, pullback.lift_snd]
      simp only [Category.comp_id]
  have hne' : ∀ (U' : (U₁ : Scheme.{u}).Opens), ξ₁' ∈ U' → ∀ u' : SchemeHomOver (U'.ι ≫ f₁') f₂,
      (genericFibreRestrict R K f₂ (U'.ι ≫ f₁') u').1 ≫ e₂.1 ≠
        (genericFibreRestrict R K f₁' (U'.ι ≫ f₁') ⟨U'.ι, rfl⟩).1 ≫ e₁'.1 := by
    intro U' hU' u' heq'
    let U : Y₁.Opens := U₁.ι ''ᵁ U'
    have hU : ξ₁ ∈ U := ⟨ξ₁', hU', rfl⟩
    let ε := U₁.ι.isoImage U'
    let u : SchemeHomOver (U.ι ≫ f₁) f₂ := ⟨ε.inv ≫ u'.1, by
      rw [Category.assoc, u'.2, ← Category.assoc, ← Category.assoc]
      change (ε.inv ≫ U'.ι ≫ U₁.ι) ≫ f₁ = _
      rw [Scheme.Hom.isoImage_inv_ι]⟩
    let κ : SchemeHomOver (U.ι ≫ f₁) (U'.ι ≫ f₁') := ⟨ε.inv, by
      change ε.inv ≫ U'.ι ≫ U₁.ι ≫ f₁ = _
      rw [← Category.assoc U'.ι, ← Category.assoc, Scheme.Hom.isoImage_inv_ι]⟩
    apply hne U hU u
    have h1 : (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 =
        (genericFibreRestrict R K (U'.ι ≫ f₁') (U.ι ≫ f₁) κ).1 ≫
          (genericFibreRestrict R K f₂ (U'.ι ≫ f₁') u').1 := by
      rw [← genericFibreRestrict_comp]
      rfl
    have h2 : (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 =
        (genericFibreRestrict R K (U'.ι ≫ f₁') (U.ι ≫ f₁) κ).1 ≫
          (genericFibreRestrict R K f₁' (U'.ι ≫ f₁') ⟨U'.ι, rfl⟩).1 ≫
            (genericFibreRestrict R K f₁ f₁' ρ).1 := by
      have h2' : (genericFibreRestrict R K (U'.ι ≫ f₁') (U.ι ≫ f₁) κ).1 ≫
          (genericFibreRestrict R K f₁' (U'.ι ≫ f₁') ⟨U'.ι, rfl⟩).1 ≫
            (genericFibreRestrict R K f₁ f₁' ρ).1 =
          (genericFibreRestrict R K f₁ (U.ι ≫ f₁)
            (schemeHomOverComp κ (schemeHomOverComp (⟨U'.ι, rfl⟩ : SchemeHomOver (U'.ι ≫ f₁') f₁')
              ρ))).1 := by
        rw [genericFibreRestrict_comp, genericFibreRestrict_comp]
      rw [h2']
      exact genericFibreRestrict_congr K _ _ (Scheme.Hom.isoImage_inv_ι U₁.ι U').symm
    rw [h1, h2, Category.assoc, heq', Category.assoc, Category.assoc]
    rfl
  have key :=
    not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension_of_isIntegral
    K gK f₁' f₂ hf₁' hf₂ e₁' he₁' e₂ he₂ ξ₁' hξ₁' hξ₁gen' hne' δ' hδ'₁ hδ'₂
  apply key
  have : IsOpenImmersion m :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion.{u})
      (inferInstance : IsOpenImmersion U₁.ι) (inferInstance : IsOpenImmersion (𝟙 Y₂))
      rfl (Category.id_comp f₂).symm
  have hrm : Set.range m.base = (pullback.fst f₁ f₂).base ⁻¹' (U₁ : Set ↥Y₁) := by
    have := Scheme.Pullback.range_map f₁' f₂ f₁ f₂ U₁.ι (𝟙 Y₂) (𝟙 _) rfl
      (by rw [Category.comp_id, Category.id_comp])
    rw [Scheme.Opens.range_ι] at this
    change Set.range m.base = _ at this
    rw [this]
    ext q; constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, ⟨(pullback.snd f₁ f₂).base q, rfl⟩⟩
  have hrr : Set.range r.base =
      (pullback.fst f₁ (specGenericFibreInclusion R K)).base ⁻¹' (U₁ : Set ↥Y₁) := by
    apply le_antisymm
    · rintro _ ⟨z', rfl⟩
      change (pullback.fst f₁ (specGenericFibreInclusion R K)).base (r.base z') ∈ (U₁ : Set ↥Y₁)
      rw [← Scheme.Hom.comp_apply, hr, Scheme.Hom.comp_apply]
      exact (pullback.fst f₁' (specGenericFibreInclusion R K) z').2
    · intro z hz
      obtain ⟨v, hv⟩ : (pullback.fst f₁ (specGenericFibreInclusion R K)).base z ∈ Set.range
        U₁.ι.base := by
        rw [Scheme.Opens.range_ι]; exact hz
      have hv' : v ∈ Set.range (pullback.fst f₁' (specGenericFibreInclusion R K)).base := by
        rw [Scheme.Pullback.range_fst]
        refine ⟨(pullback.snd f₁ (specGenericFibreInclusion R K)).base z, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
        change f₁.base ((pullback.fst f₁ (specGenericFibreInclusion R K)).base z) =
          (U₁.ι ≫ f₁).base v
        rw [Scheme.Hom.comp_apply, hv]
      obtain ⟨z', hz'⟩ := hv'
      refine ⟨z', (pullback.fst f₁ (specGenericFibreInclusion R K)).isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hr, Scheme.Hom.comp_apply, hz', hv]
  have hmδ : m.base ⁻¹' Set.range δ.base = Set.range δ'.base := by
    apply le_antisymm
    · rintro q' ⟨x, hx⟩
      have hxs : x ∈ Set.range s.base := by
        have := Scheme.Pullback.range_map e₁'.1 e₂.1 e₁.1 e₂.1 r (𝟙 _) (𝟙 XK)
          (by rw [Category.comp_id]; rfl) (by rw [Category.comp_id, Category.id_comp])
        change Set.range s.base = _ at this
        rw [this]
        refine ⟨?_, ⟨(pullback.snd e₁.1 e₂.1).base x, rfl⟩⟩
        change (pullback.fst e₁.1 e₂.1).base x ∈ Set.range r.base
        rw [hrr]
        change (pullback.fst f₁ (specGenericFibreInclusion R K)).base ((pullback.fst e₁.1 e₂.1).base
          x) ∈ (U₁ : Set ↥Y₁)
        rw [← Scheme.Hom.comp_apply, ← hδ₁, Scheme.Hom.comp_apply, hx]
        have hq : m.base q' ∈ Set.range m.base := ⟨q', rfl⟩
        rw [hrm] at hq
        exact hq
      obtain ⟨x', rfl⟩ := hxs
      refine ⟨x', m.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hsm, Scheme.Hom.comp_apply, hx]
    · rintro _ ⟨x', rfl⟩
      refine ⟨s.base x', ?_⟩
      rw [← Scheme.Hom.comp_apply, ← hsm, Scheme.Hom.comp_apply]
  have hmcl : m.base ⁻¹' closure (Set.range δ.base) = closure (Set.range δ'.base) := by
    rw [m.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage m.continuous, hmδ]
  set A : Set ↥Y₁ := (pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩ {q | f₁.base ((pullback.fst f₁ f₂).base q) =
        IsLocalRing.closedPoint R})
    with hA
  set A' : Set ↥(U₁ : Scheme.{u}) := (pullback.fst f₁' f₂).base ''
      (closure (Set.range δ'.base) ∩ {q | f₁'.base ((pullback.fst f₁' f₂).base q) =
        IsLocalRing.closedPoint R})
    with hA'
  have hAA' : (U₁ : Set ↥Y₁) ∩ A ⊆ U₁.ι.base '' A' := by
    rintro y ⟨hyU, ⟨q, ⟨hq, hqk⟩, rfl⟩⟩
    have hqm : q ∈ Set.range m.base := by rw [hrm]; exact hyU
    obtain ⟨q', rfl⟩ := hqm
    refine ⟨(pullback.fst f₁' f₂).base q', ⟨q', ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [← hmcl]; exact hq
    · change f₁.base (U₁.ι.base ((pullback.fst f₁' f₂).base q')) = _
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      change ((pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) _ _ ≫ pullback.fst f₁ f₂) ≫ f₁) q' = _ at hqk
      rwa [pullback.lift_fst, Category.assoc] at hqk
    · symm
      rw [← Scheme.Hom.comp_apply]
      change (pullback.map _ _ _ _ U₁.ι (𝟙 Y₂) (𝟙 _) _ _ ≫ pullback.fst f₁ f₂) q' = _
      rw [pullback.lift_fst, Scheme.Hom.comp_apply]
  have h1 : ξ₁ ∈ closure ((U₁ : Set ↥Y₁) ∩ A) := U₁.2.inter_closure ⟨hξU, hmem⟩
  have h2 : ξ₁ ∈ closure (U₁.ι.base '' A') := closure_mono hAA' h1
  have h3 : ξ₁' ∈ U₁.ι.base ⁻¹' closure (U₁.ι.base '' A') := h2
  rwa [← U₁.ι.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image] at h3
end
end

section

namespace AbelianVarieties.NOSProofs.SeparatedModelShrinking

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace Shrinking

section DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem sι_ne_closedPoint (t : ↥(Spec (CommRingCat.of K))) :
    (specGenericFibreInclusion R K).base t ≠ IsLocalRing.closedPoint R := by
  intro h
  have h1 : (IsLocalRing.closedPoint R).asIdeal = Ideal.comap (algebraMap R K) t.asIdeal := by
    rw [← h]; rfl
  have : t.asIdeal.IsPrime := t.isPrime
  have ht : t.asIdeal = ⊥ := Ideal.eq_bot_of_prime t.asIdeal
  rw [ht, Ideal.comap_bot_of_injective (algebraMap R K) (IsFractionRing.injective R K)] at h1
  exact IsDiscreteValuationRing.not_a_field R h1

theorem mem_range_sι_of_ne_closedPoint (t : ↥(Spec (CommRingCat.of R)))
    (ht : t ≠ IsLocalRing.closedPoint R) : t ∈ Set.range (specGenericFibreInclusion R K).base := by
  have : t.asIdeal.IsPrime := t.isPrime
  have hbot : t.asIdeal = ⊥ := by
    by_contra hne
    apply ht
    apply PrimeSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal hne)
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R K) ⊥ = t.asIdeal
  rw [hbot, Ideal.comap_bot_of_injective (algebraMap R K) (IsFractionRing.injective R K)]

end DVR

section Pair

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
  {ι : Type u} (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
  (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK)

theorem cond (i j : ι) :
    (pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K)) ≫ f i =
      (pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K)) ≫ f j :=
        by
  have hi : pullback.fst (e i).1 (e j).1 ≫ pullback.snd (f i) (specGenericFibreInclusion R K) =
      (pullback.fst (e i).1 (e j).1 ≫ (e i).1) ≫ gK := by rw [Category.assoc, (e i).2]
  have hj : pullback.snd (e i).1 (e j).1 ≫ pullback.snd (f j) (specGenericFibreInclusion R K) =
      (pullback.snd (e i).1 (e j).1 ≫ (e j).1) ≫ gK := by rw [Category.assoc, (e j).2]
  rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, ← Category.assoc,
    ← Category.assoc, hi, hj, pullback.condition]

noncomputable def δ₀ (i j : ι) : pullback (e i).1 (e j).1 ⟶ pullback (f i) (f j) :=
  pullback.lift (pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K))
    (pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K)) (cond K gK
      Y f e i j)

@[local simp] theorem δ₀_fst (i j : ι) : δ₀ K gK Y f e i j ≫ pullback.fst (f i) (f j) =
    pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) (specGenericFibreInclusion R K) :=
      pullback.lift_fst _ _ _

@[local simp] theorem δ₀_snd (i j : ι) : δ₀ K gK Y f e i j ≫ pullback.snd (f i) (f j) =
    pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K) :=
      pullback.lift_snd _ _ _

noncomputable def u (i j : ι) :
    pullback (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f j) ⟶ pullback (f i) (f
      j) :=
  pullback.map _ _ _ _ (pullback.fst (f i) (specGenericFibreInclusion R K)) (𝟙 _) (𝟙 _)
    (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp])

noncomputable def δK (i j : ι) :
    pullback (e i).1 (e j).1 ⟶ pullback (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i)
      (f j) :=
  pullback.lift (pullback.fst (e i).1 (e j).1)
    (pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) (specGenericFibreInclusion R K))
    (by rw [← Category.assoc]; exact cond K gK Y f e i j)

theorem δK_u (i j : ι) : δK K gK Y f e i j ≫ u K Y f i j = δ₀ K gK Y f e i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, u, pullback.lift_fst, ← Category.assoc, δK, pullback.lift_fst, δ₀_fst]
  · rw [Category.assoc, u, pullback.lift_snd, ← Category.assoc, δK, pullback.lift_snd, δ₀_snd,
      Category.comp_id]

end Pair

end Shrinking

end SeparatedModelShrinking
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SeparatedModelShrinking
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
universe u
open Shrinking in
theorem
    NeronModelInfra.exists_opens_forall_isClosedImmersion_of_forall_ne_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i,
      IsIso (e i).1)
    (ξ : ∀ i, ↥(Y i)) (hξ : ∀ i, (f i).base (ξ i) = IsLocalRing.closedPoint R)
    (hξgen : ∀ i (y : ↥(Y i)), (f i).base y = IsLocalRing.closedPoint R → ξ i ⤳ y)
    (hne : ∀ i j, i ≠ j → ∀ (U : (Y i).Opens), ξ i ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f i) (f j),
      (genericFibreRestrict R K (f j) (U.ι ≫ f i) u).1 ≫ (e j).1 ≠
        (genericFibreRestrict R K (f i) (U.ι ≫ f i) ⟨U.ι, rfl⟩).1 ≫ (e i).1) :
    ∃ V : ∀ i, (Y i).Opens,
      (∀ i, ξ i ∈ V i) ∧
      (∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      (∀ i, IsIso (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1) ∧
      ∀ i j, i ≠ j →
        ∀ δ : pullback
              (schemeHomOverComp (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩)
                (e i)).1
              (schemeHomOverComp (genericFibreRestrict R K (f j) ((V j).ι ≫ f j) ⟨(V j).ι, rfl⟩)
                (e j)).1 ⟶
            pullback ((V i).ι ≫ f i) ((V j).ι ≫ f j),
          δ ≫ pullback.fst ((V i).ι ≫ f i) ((V j).ι ≫ f j) =
            pullback.fst _ _ ≫ pullback.fst ((V i).ι ≫ f i) (specGenericFibreInclusion R K) →
          δ ≫ pullback.snd ((V i).ι ≫ f i) ((V j).ι ≫ f j) =
            pullback.snd _ _ ≫ pullback.fst ((V j).ι ≫ f j) (specGenericFibreInclusion R K) →
          IsClosedImmersion δ := by
  classical
  have hI : IsOpenImmersion (specGenericFibreInclusion R K) := inferInstance
  let B : ∀ i j : ι, Set ↥(Y i) := fun i j =>
    closure ((pullback.fst (f i) (f j)).base ''
      (closure (Set.range (δ₀ K gK Y f e i j).base) ∩
        {q | (f i).base ((pullback.fst (f i) (f j)).base q) = IsLocalRing.closedPoint R}))
  have hBspec : ∀ i j, B i j ⊆ {y | (f i).base y = IsLocalRing.closedPoint R} := by
    intro i j
    refine closure_minimal ?_ ?_
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩; exact hq
    · exact (IsLocalRing.isClosed_singleton_closedPoint (R := R)).preimage (f i).continuous
  have hBξ : ∀ i j, i ≠ j → ξ i ∉ B i j := fun i j hij =>
    NeronModelInfra.not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension
      K gK (f i) (f j) (hf i) (hf j) (e i) (he i) (e j) (he j) (ξ i) (hξ i) (hξgen i) (hne i j hij)
      (δ₀ K gK Y f e i j) (δ₀_fst K gK Y f e i j) (δ₀_snd K gK Y f e i j)
  let S : ∀ i, Set ↥(Y i) := fun i => ⋃ j : {j // j ≠ i}, B i j.1
  have hS : ∀ i, IsClosed (S i) := fun i => isClosed_iUnion_of_finite fun _ => isClosed_closure
  let V : ∀ i, (Y i).Opens := fun i => ⟨(S i)ᶜ, (hS i).isOpen_compl⟩
  have hVmem : ∀ i (y : ↥(Y i)), y ∈ V i ↔ ∀ j : {j // j ≠ i}, y ∉ B i j.1 := fun i y => by
    change y ∈ (S i)ᶜ ↔ _
    simp only [S, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  have hξV : ∀ i, ξ i ∈ V i := fun i => (hVmem i _).mpr fun j => hBξ i j.1 (Ne.symm j.2)
  have hgen : ∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i :=
    fun i y hy => (hVmem i y).mpr fun j hB => hy (hBspec i j.1 hB)
  have hiso : ∀ i, IsIso (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 := by
    intro i
    have hr : (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫
        pullback.fst (f i) (specGenericFibreInclusion R K) =
        pullback.fst ((V i).ι ≫ f i) (specGenericFibreInclusion R K) ≫ (V i).ι :=
      genericFibreRestrict_coe_comp_fst R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩
    have : IsOpenImmersion ((genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫
        pullback.fst (f i) (specGenericFibreInclusion R K)) := by rw [hr]; infer_instance
    have : IsOpenImmersion (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 :=
      IsOpenImmersion.of_comp _ (pullback.fst (f i) (specGenericFibreInclusion R K))
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    refine eq_top_iff.mpr fun z _ => ?_
    change z ∈ Set.range _
    have hz : (f i).base ((pullback.fst (f i) (specGenericFibreInclusion R K)).base z) ≠
        IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact sι_ne_closedPoint K _
    have hzV : (pullback.fst (f i) (specGenericFibreInclusion R K)).base z ∈ Set.range (V
      i).ι.base := by
      rw [Scheme.Opens.range_ι]; exact hgen i _ hz
    obtain ⟨v, hv⟩ := hzV
    have hv' : v ∈ Set.range (pullback.fst ((V i).ι ≫ f i) (specGenericFibreInclusion R K)).base
      := by
      rw [Scheme.Pullback.range_fst]
      refine ⟨(pullback.snd (f i) (specGenericFibreInclusion R K)).base z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply, hv]
    obtain ⟨z', hz'⟩ := hv'
    refine ⟨z', (pullback.fst (f i) (specGenericFibreInclusion R K)).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hr, Scheme.Hom.comp_apply, hz', hv]
  refine ⟨V, hξV, hgen, hiso, ?_⟩
  intro i j hij δ' h1 h2
  have : IsIso (genericFibreRestrict R K (f i) ((V i).ι ≫ f i)
    ⟨(V i).ι, rfl⟩).1 := hiso i
  have : IsIso (genericFibreRestrict R K (f j) ((V j).ι ≫ f j)
    ⟨(V j).ι, rfl⟩).1 := hiso j
  have : IsIso (e i).1 := he i
  have : IsIso (e j).1 := he j
  have : IsSeparated (f j) := (hf j).2.1
  let s : pullback (schemeHomOverComp (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι,
    rfl⟩) (e i)).1
      (schemeHomOverComp (genericFibreRestrict R K (f j) ((V j).ι ≫ f j) ⟨(V j).ι, rfl⟩) (e j)).1 ⟶
      pullback (e i).1 (e j).1 :=
    pullback.map _ _ _ _ (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1
      (genericFibreRestrict R K (f j) ((V j).ι ≫ f j) ⟨(V j).ι, rfl⟩).1 (𝟙 XK)
      (by rw [Category.comp_id]; rfl) (by rw [Category.comp_id]; rfl)
  let m : pullback ((V i).ι ≫ f i) ((V j).ι ≫ f j) ⟶ pullback (f i) (f j) :=
    pullback.map _ _ _ _ (V i).ι (V j).ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have hA : δ' ≫ m = s ≫ δ₀ K gK Y f e i j := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, δ₀_fst]
      change δ' ≫ pullback.map _ _ _ _ (V i).ι (V j).ι (𝟙 _) _ _ ≫ pullback.fst (f i) (f j) =
        pullback.map _ _ _ _ _ _ (𝟙 XK) _ _ ≫ pullback.fst (e i).1 (e j).1 ≫ pullback.fst (f i) _
      rw [pullback.lift_fst, ← Category.assoc, h1, ← Category.assoc, pullback.lift_fst,
        Category.assoc,
        Category.assoc, genericFibreRestrict_coe_comp_fst]
    · rw [Category.assoc, Category.assoc, δ₀_snd]
      change δ' ≫ pullback.map _ _ _ _ (V i).ι (V j).ι (𝟙 _) _ _ ≫ pullback.snd (f i) (f j) =
        pullback.map _ _ _ _ _ _ (𝟙 XK) _ _ ≫ pullback.snd (e i).1 (e j).1 ≫ pullback.fst (f j) _
      rw [pullback.lift_snd, ← Category.assoc, h2, ← Category.assoc, pullback.lift_snd,
        Category.assoc,
        Category.assoc, genericFibreRestrict_coe_comp_fst]
  have hδK : IsClosedImmersion (δK K gK Y f e i j) := by
    have : IsClosedImmersion (δK K gK Y f e i j ≫
        pullback.fst (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f j)) := by
      rw [δK, pullback.lift_fst]; infer_instance
    exact IsClosedImmersion.of_comp (δK K gK Y f e i j)
      (pullback.fst (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f j))
  have hu : IsOpenImmersion (u K Y f i j) := by dsimp only [u]; infer_instance
  have hpre : IsPreimmersion δ' := by
    have : IsPreimmersion (δ' ≫ m) := by rw [hA, ← δK_u]; infer_instance
    exact IsPreimmersion.of_comp δ' m
  have hrange : Set.range δ'.base = m.base ⁻¹' Set.range (δ₀ K gK Y f e i j).base := by
    have h := congrArg (fun φ => Set.range φ.base) hA
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] at h
    have hs : Function.Surjective s := fun y =>
      ⟨(inv s) y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
    rw [hs.range_eq, Set.image_univ] at h
    rw [← h, m.isOpenEmbedding.injective.preimage_image]
  have hclosed : IsClosed (Set.range δ'.base) := by
    rw [hrange]
    suffices heq : m.base ⁻¹' Set.range (δ₀ K gK Y f e i j).base =
        m.base ⁻¹' closure (Set.range (δ₀ K gK Y f e i j).base) by
      rw [heq]; exact isClosed_closure.preimage m.continuous
    ext q'
    refine ⟨fun hq => subset_closure hq, fun hq => ?_⟩
    change m.base q' ∈ closure (Set.range (δ₀ K gK Y f e i j).base) at hq
    change m.base q' ∈ Set.range (δ₀ K gK Y f e i j).base
    have hfst : (pullback.fst (f i) (f j)).base (m.base q') ∈ (V i : Set ↥(Y i)) := by
      rw [← Scheme.Opens.range_ι, ← Scheme.Hom.comp_apply]
      change (pullback.map _ _ _ _ (V i).ι (V j).ι (𝟙 _) _ _ ≫ pullback.fst (f i) (f j)) q' ∈ _
      rw [pullback.lift_fst, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    by_cases hsp : (f i).base ((pullback.fst (f i) (f j)).base (m.base q')) =
      IsLocalRing.closedPoint R
    · have hB : (pullback.fst (f i) (f j)).base (m.base q') ∈ B i j :=
        subset_closure ⟨m.base q', ⟨hq, hsp⟩, rfl⟩
      exact absurd hB ((hVmem i _).mp hfst ⟨j, Ne.symm hij⟩)
    · have hq_u : m.base q' ∈ Set.range (u K Y f i j).base := by
        have hru : Set.range (u K Y f i j).base =
            (pullback.fst (f i) (f j)).base ⁻¹' Set.range (pullback.fst (f i)
              (specGenericFibreInclusion R K)).base ∩
              (pullback.snd (f i) (f j)).base ⁻¹' Set.range (𝟙 (Y j) : Y j ⟶ Y j).base :=
          Scheme.Pullback.range_map (pullback.fst (f i) (specGenericFibreInclusion R K) ≫ f i) (f
            j) (f i) (f j)
            (pullback.fst (f i) (specGenericFibreInclusion R K)) (𝟙 _) (𝟙 _)
            (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp])
        rw [hru]
        refine ⟨?_, ?_⟩
        · change (pullback.fst (f i) (f j)).base (m.base q') ∈ Set.range _
          rw [Scheme.Pullback.range_fst]
          exact mem_range_sι_of_ne_closedPoint K _ hsp
        · exact ⟨(pullback.snd (f i) (f j)).base (m.base q'), rfl⟩
      obtain ⟨q'', hq''⟩ := hq_u
      have hpre' : (u K Y f i j).base ⁻¹' Set.range (δ₀ K gK Y f e i j).base =
          Set.range (δK K gK Y f e i j).base := by
        rw [← δK_u, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          (u K Y f i j).isOpenEmbedding.injective.preimage_image]
      have hcl : (u K Y f i j).base ⁻¹' closure (Set.range (δ₀ K gK Y f e i j).base) =
          Set.range (δK K gK Y f e i j).base := by
        rw [(u K Y f i j).isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
          (u K Y f i j).continuous, hpre']
        exact (δK K gK Y f e i j).isClosedEmbedding.isClosed_range.closure_eq
      have hx : q'' ∈ Set.range (δK K gK Y f e i j).base := by
        rw [← hcl, Set.mem_preimage, hq'']; exact hq
      obtain ⟨x, rfl⟩ := hx
      refine ⟨x, ?_⟩
      rw [← hq'', ← Scheme.Hom.comp_apply, δK_u]
  exact IsClosedImmersion.iff_isPreimmersion.mpr ⟨hpre, hclosed⟩
end
end

section

namespace AbelianVarieties.NOSProofs.SeparatedModelCover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

end SeparatedModelCover
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SeparatedModelCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
universe u
theorem NeronModelInfra.exists_model_openCover_of_forall_ne_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι] [Nonempty ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i,
      IsIso (e i).1)
    (ξ : ∀ i, ↥(Y i)) (hξ : ∀ i, (f i).base (ξ i) = IsLocalRing.closedPoint R)
    (hξgen : ∀ i (y : ↥(Y i)), (f i).base y = IsLocalRing.closedPoint R → ξ i ⤳ y)
    (hne : ∀ i j, i ≠ j → ∀ (U : (Y i).Opens), ξ i ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f i) (f j),
      (genericFibreRestrict R K (f j) (U.ι ≫ f i) u).1 ≫ (e j).1 ≠
        (genericFibreRestrict R K (f i) (U.ι ≫ f i) ⟨U.ι, rfl⟩).1 ≫ (e i).1) :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (CommRingCat.of R))
      (eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
      (V : ∀ i, (Y i).Opens) (j : ∀ i, SchemeHomOver ((V i).ι ≫ f i) g),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsIso eX.1 ∧
      (∀ i, ξ i ∈ V i) ∧
      (∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      (∀ i, IsOpenImmersion (j i).1) ∧
      (∀ i, (genericFibreRestrict R K g ((V i).ι ≫ f i) (j i)).1 ≫ eX.1 =
        (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫ (e i).1) ∧
      (∀ x : ↥X, ∃ i, x ∈ Set.range (j i).1.base) := by
  obtain ⟨V, hξV, hgen, hiso, hdiag⟩ :=
    NeronModelInfra.exists_opens_forall_isClosedImmersion_of_forall_ne_not_exists_extension
      K gK Y f hf e he ξ hξ hξgen hne
  have hf' : ∀ i, Smooth ((V i).ι ≫ f i) ∧ IsSeparated ((V i).ι ≫ f i) ∧
      LocallyOfFiniteType ((V i).ι ≫ f i) ∧ QuasiCompact ((V i).ι ≫ f i) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hf i
    have : IsLocallyNoetherian (Y i) := LocallyOfFiniteType.isLocallyNoetherian (f i)
    have : CompactSpace ↥(Y i) := QuasiCompact.compactSpace_of_compactSpace (f i)
    have : IsNoetherian (Y i) := {}
    have : TopologicalSpace.NoetherianSpace ↥(V i : Scheme.{u}) :=
      (inferInstance : TopologicalSpace.NoetherianSpace (V i : Set ↥(Y i)))
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have he' : ∀ i, IsIso (schemeHomOverComp
      (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩) (e i)).1 := by
    intro i
    have : IsIso (genericFibreRestrict R K (f i) ((V i).ι ≫ f i)
    ⟨(V i).ι, rfl⟩).1 := hiso i
    have : IsIso (e i).1 := he i
    change IsIso ((genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).1 ≫ (e i).1)
    infer_instance
  obtain ⟨X, g, eX, j, hsm, hsep, hlft, hqc, hiX, hopen, hcomp, hcov⟩ :=
    NeronModelInfra.exists_model_openCover_of_forall_isClosedImmersion_pullback_lift
      K gK (fun i => (V i : Scheme.{u})) (fun i => (V i).ι ≫ f i) hf'
      (fun i => schemeHomOverComp (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩)
        (e i))
      he' hdiag
  exact ⟨X, g, eX, V, j, hsm, hsep, hlft, hqc, hiX, hξV, hgen, hopen, hcomp, hcov⟩
end
end

end Src_DotTwoNeronPort199
