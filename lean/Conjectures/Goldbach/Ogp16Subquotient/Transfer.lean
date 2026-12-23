import Conjectures.Goldbach.Ogp16Subquotient.Average
import Conjectures.Goldbach.Ogp15Cyclic.FullTransfer

noncomputable section
namespace Subq
open CategoryTheory AlgebraicGeometry AbelianVariety Cyc.FunctorTransfer Cyc

variable {K : Type} [Field K]
  {X Y : Over (Spec (.of K))}
  {G : ∀ Z, AddCommGroup (Z ⟶ X)} {J : ∀ Z, AddCommGroup (Z ⟶ Y)}
  {V : Type} [AddCommGroup V] {p : ℕ}

def Part (X : Over (Spec (.of K))) (G : ∀ Z, AddCommGroup (Z ⟶ X)) (p : ℕ)
    (ρ : (geom K ⟶ geom K) → V → V) : Prop :=
  letI := G (geom K)
  ∃ (W : AddSubgroup (geom K ⟶ X)) (f : (geom K ⟶ X) → V),
    (∀ x ∈ W, p • x = 0) ∧ (∀ v, ∃ x ∈ W, f x = v) ∧
    (∀ x ∈ W, ∀ y ∈ W, f (x+y) = f x + f y) ∧
    ∀ σ x, x ∈ W → σ ≫ x ∈ W ∧ f (σ ≫ x) = ρ σ (f x)

theorem partial_zero {M : Type} [AddCommGroup M] {W : AddSubgroup M} {f : M → V}
    (h : ∀ x ∈ W, ∀ y ∈ W, f (x+y) = f x + f y) : f 0 = 0 := by
  simpa using (h 0 W.zero_mem 0 W.zero_mem).symm

theorem partial_neg {M : Type} [AddCommGroup M] {W : AddSubgroup M} {f : M → V}
    (h : ∀ x ∈ W, ∀ y ∈ W, f (x+y) = f x + f y) {x : M} (hx : x ∈ W) :
    f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h _ (W.neg_mem hx) x hx, neg_add_cancel, partial_zero h]

variable [Algebra K ℂ] [Algebra (AlgebraicClosure K) ℂ] [IsScalarTower K (AlgebraicClosure K) ℂ]

theorem map_action (A : AbelianVariety K) (σ : Gal(ℂ/K))
    (P : A.points (algebraMap K (AlgebraicClosure K))) :
    let i := IsScalarTower.toAlgHom K (AlgebraicClosure K) ℂ
    σ • A.mapPoints i P = A.mapPoints i (σ.restrictNormal (AlgebraicClosure K) • P) := by
  let L := AlgebraicClosure K
  let i := IsScalarTower.toAlgHom K L ℂ
  let τ := σ.restrictNormal L
  have comm : σ.toAlgHom.comp i = i.comp τ.toAlgHom :=
    AlgHom.ext fun x => (σ.restrictNormal_commutes L x).symm
  change A.mapPoints σ.toAlgHom (A.mapPoints i P) = A.mapPoints i (A.mapPoints τ.toAlgHom P)
  rw [A.mapPoints_mapPoints, comm, A.mapPoints_mapPoints]

set_option maxHeartbeats 1400000 in
theorem link [Nontrivial V] (hx : Suitable X G) (hy : Suitable Y J)
    {ρ : (geom K ⟶ geom K) → V → V} (qx : Part X G p ρ) (qy : Part Y J p ρ) :
    Nonempty (Link (variety X G hx) (variety Y J hy) p) := by
  let _ := G (geom K)
  let _ := J (geom K)
  let A := variety X G hx
  let B := variety Y J hy
  let i := IsScalarTower.toAlgHom K (AlgebraicClosure K) ℂ
  let a : (geom K ⟶ X) →+ CP A :=
    (A.mapPoints i).comp (FunctorTransfer.pointEquiv X G hx).toAddMonoidHom
  let b : (geom K ⟶ Y) →+ CP B :=
    (B.mapPoints i).comp (FunctorTransfer.pointEquiv Y J hy).toAddMonoidHom
  have ia : Function.Injective a := (A.mapPoints_injective i).comp
    (FunctorTransfer.pointEquiv X G hx).injective
  have ib : Function.Injective b := (B.mapPoints_injective i).comp
    (FunctorTransfer.pointEquiv Y J hy).injective
  obtain ⟨U,f,kill,surj,add,stable⟩ := qx
  obtain ⟨W,g,kill',surj',add',stable'⟩ := qy
  let D : AddSubgroup (CP A × CP B) :=
    { carrier := {z | ∃ x ∈ U, ∃ y ∈ W, f x = g y ∧ (a x, b y) = z}
      zero_mem' := ⟨0,U.zero_mem,0,W.zero_mem,(partial_zero add).trans (partial_zero add').symm,
        by simp⟩, add_mem' := by
        rintro _ _ ⟨x,hx,y,hy,e,rfl⟩ ⟨u,hu,v,hv,d,rfl⟩
        exact ⟨x+u,U.add_mem hx hu,y+v,W.add_mem hy hv,
          by rw [add _ hx _ hu, add' _ hy _ hv, e,d], by simp⟩
      neg_mem' := by
        rintro _ ⟨x,hx,y,hy,e,rfl⟩
        exact ⟨-x,U.neg_mem hx,-y,W.neg_mem hy,by rw [partial_neg add hx, partial_neg add' hy,e],
          by simp⟩ }
  refine ⟨⟨D,?_,?_,?_⟩⟩
  · rintro _ _ ⟨x,hx,y,hy,_,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [← map_nsmul, ← map_nsmul, kill x hx, kill' y hy, map_zero, map_zero]
    exact ⟨rfl,rfl⟩
  · rintro σ _ _ ⟨x,hx,y,hy,e,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    let t := geomEnd (σ.restrictNormal (AlgebraicClosure K))
    exact ⟨t ≫ x,(stable t x hx).1,t ≫ y,(stable' t y hy).1,
      by rw [(stable t x hx).2, (stable' t y hy).2, e],
      Prod.ext (map_action A σ (FunctorTransfer.pointEquiv X G _ x)).symm
        (map_action B σ (FunctorTransfer.pointEquiv Y J _ y)).symm⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨x,hx,fx⟩ := surj v
  obtain ⟨y,hy,gy⟩ := surj' v
  refine ⟨a x,b y,⟨x,hx,y,hy,fx.trans gy.symm,rfl⟩,?_⟩
  rintro ⟨s,_,t,_,e,h⟩
  have hs := ia (Prod.mk.inj h).1
  have ht := ib ((Prod.mk.inj h).2.trans (map_zero b).symm)
  apply hv
  rw [← fx, ← hs, e, ht, partial_zero add']

def Answer (X Y : Over (Spec (.of K))) (G : ∀ Z, AddCommGroup (Z ⟶ X))
    (J : ∀ Z, AddCommGroup (Z ⟶ Y)) : Prop :=
  ∃ f : X ⟶ Y, (∀ (Z : Over (Spec (.of K))) (x y : Z ⟶ X),
    (@Add.add _ (G Z).toAdd x y) ≫ f = @Add.add _ (J Z).toAdd (x ≫ f) (y ≫ f)) ∧
    ∃ (Z : Over (Spec (.of K))) (x y : Z ⟶ X), x ≫ f ≠ y ≫ f

set_option maxHeartbeats 1200000 in
theorem finish [NumberField K] (hx : Suitable X G) (hy : Suitable Y J)
    {e : CP (variety X G hx) →+ CP (variety Y J hy)}
    (he : Equiv e) (ne : e ≠ 0) : Answer X Y G J := by
  obtain ⟨w,hw,ew⟩ := descend_hom (AlgebraicClosure K) he
  refine ⟨w,?_,?_⟩
  · intro Z x y
    exact (congrArg (fun u : Z ⟶ X ↦ u ≫ (show X ⟶ Y from w))
      (MerelBridge.toGrp_mul X G hx.2.2.2 Z x y).symm).trans
      ((hw Z x y).trans (MerelBridge.toGrp_mul Y J hy.2.2.2 Z (x ≫ w) (y ≫ w)))
  by_contra! h
  apply ne
  ext x
  have step : Additive.toMul x ≫ w = Additive.toMul (0 : CP (variety X G hx)) ≫ w := h _ _ _
  rw [ew, ew, map_zero] at step
  exact Additive.toMul.injective step

end Subq
end
