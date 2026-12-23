import Conjectures.Erdos.MerelSimpleStableCyclic.CycSimpleDim

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj Limits
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable (A : AbelianVariety K)
variable {T : Over (Spec (.of K))} {Y : Over (Spec (.of F))}

abbrev forgetBase (K : Type) [Field K] [Algebra K F] (Y : Over (Spec (.of F))) :=
  (Over.map (proj K F)).obj Y

def toField (K : Type) [Field K] [Algebra K F] (Y : Over (Spec (.of F))) :
    forgetBase K Y ⟶ specOver (algebraMap K F) :=
  Over.homMk Y.hom rfl

def asGround (i : Y ⟶ (changeField A F).toOver) : forgetBase K Y ⟶ A.toOver :=
  down A (toField K Y) i

def overTest (t : T ⟶ specOver (algebraMap K F))
    (y : T ⟶ forgetBase K Y) (hy : y ≫ toField K Y = t) : view t ⟶ Y :=
  Over.homMk y.left (congrArg Over.Hom.left hy)

def groundTest (t : T ⟶ specOver (algebraMap K F)) (y : view t ⟶ Y) :
    T ⟶ forgetBase K Y :=
  Over.homMk y.left (by
    change y.left ≫ Y.hom ≫ proj K F = _
    erw [← Category.assoc, Over.w]
    exact Over.w t)

theorem compat_test (i : Y ⟶ (changeField A F).toOver)
    (t : T ⟶ specOver (algebraMap K F))
    (y : T ⟶ forgetBase K Y) (hy : y ≫ toField K Y = t) :
    up A t (y ≫ asGround A i) = overTest t y hy ≫ i := by
  exact (up_comp A (toField K Y) t y (overTest t y hy) rfl (asGround A i)).trans
    (congrArg (overTest t y hy ≫ ·) (up_down A (toField K Y) i))

theorem ground_injective (i : Y ⟶ (changeField A F).toOver) [Mono i]
    (T : Over (Spec (.of K))) :
    Function.Injective (fun y : T ⟶ forgetBase K Y ↦ (y ≫ toField K Y, y ≫ asGround A i)) := by
  intro x y eq
  have hp := (congrArg Prod.fst eq).symm
  have hi := congrArg Prod.snd eq
  let t := x ≫ toField K Y
  have e : overTest t x rfl = overTest t y hp := by
    apply (cancel_mono i).mp
    exact (compat_test A i t x rfl).symm.trans
      ((congrArg (up A t) hi).trans (compat_test A i t y hp))
  have H := congrArg Over.Hom.left e
  exact Over.OverMorphism.ext H

theorem ground_group (i : Y ⟶ (changeField A F).toOver)
    (hi : ∀ W : Over (Spec (.of F)), ∃ D : Subgroup (W ⟶ (changeField A F).toOver),
      ∀ x, x ∈ D ↔ ∃ y : W ⟶ Y, y ≫ i = x)
    (T : Over (Spec (.of K))) (t : T ⟶ specOver (algebraMap K F)) :
    ∃ D : Subgroup (T ⟶ A.toOver), ∀ x, x ∈ D ↔
      ∃ y : T ⟶ forgetBase K Y, y ≫ toField K Y = t ∧ y ≫ asGround A i = x := by
  obtain ⟨D,hD⟩ := hi (view t)
  refine ⟨D.comap (MonoidHom.mk' (up A t) (up_mul A t)), fun x ↦ ?_⟩
  change up A t x ∈ D ↔ _
  rw [hD]
  constructor
  · rintro ⟨v,hv⟩
    have hp : groundTest t v ≫ toField K Y = t := Over.OverMorphism.ext (Over.w v)
    refine ⟨groundTest t v, hp, ?_⟩
    have h : up A t (groundTest t v ≫ asGround A i) = up A t x :=
      (compat_test A i t _ hp).trans hv
    simpa only [down_up] using congrArg (down A t) h
  · rintro ⟨v,hv,rfl⟩
    exact ⟨overTest t v hv,(compat_test A i t v hv).symm⟩

theorem no_small_witness (hs : GeoSimple A)
    (Y : Over (Spec (.of (AlgebraicClosure K))))
    (i : Y ⟶ (changeField A (AlgebraicClosure K)).toOver)
    (hproper : IsProper Y.hom) (hsmooth : Smooth Y.hom)
    (hconn : GeometricallyConnected Y.hom)
    (hpos : 0 < topologicalKrullDim Y.left)
    (hd : topologicalKrullDim Y.left < topologicalKrullDim (changeField A (AlgebraicClosure K)).toOver.left)
    (hm : Mono i)
    (hi : ∀ W : Over (Spec (.of (AlgebraicClosure K))),
      ∃ D : Subgroup (W ⟶ (changeField A (AlgebraicClosure K)).toOver),
        ∀ x, x ∈ D ↔ ∃ y : W ⟶ Y, y ≫ i = x) : False := by
  obtain ⟨d,hd1,hd2,hd3⟩ :=
    dim_intermediate hpos (hd.trans_le (dim_change_le A (AlgebraicClosure K)))
  exact hs ⟨d, hd1, hd2, forgetBase K Y, toField K Y, asGround A i,
    hproper, hsmooth, hconn, hd3, ground_injective A i, ground_group A i hi⟩

end Cyc
end
