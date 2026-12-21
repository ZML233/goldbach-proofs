import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Transport
noncomputable section
namespace AimBound
variable {A B : Type} [Mul A] [One A] [Laws A] [Mul B] [One B] [Laws B]

/-- The centralizer of translations does not grow under a principal isotope. -/
theorem forgetScalar {u v : A} {p : Equiv.Perm (Twist u v)} (hp : Scalar p) :
    Scalar ((Twist.forget u v).permCongr p) := by
  let e := (Twist.forget u v).permCongr p
  have liftL (x y : A) : e (x*y) = s (e (x*v)) v * y := by
    have g := congrArg Twist.val (hp.1 ⟨x*v⟩ ⟨u*y⟩)
    change e (s (x*v) v * b u (u*y)) = s (e (x*v)) v * b u (u*y) at g
    rwa [sMul,bMul] at g
  have liftR (x y : A) : e (x*y) = x * b u (e (u*y)) := by
    have g := congrArg Twist.val (hp.2 ⟨x*v⟩ ⟨u*y⟩)
    change e (s (x*v) v * b u (u*y)) = s (x*v) v * b u (e (u*y)) at g
    rwa [sMul,bMul] at g
  constructor
  · intro x y
    have h := liftL x 1
    rw [mulO,mulO] at h
    exact (liftL x y).trans (congrArg (fun z => z*y) h.symm)
  · intro x y
    have h := liftR 1 y
    rw [oneM,oneM] at h
    exact (liftR x y).trans (congrArg (fun z => x*z) h.symm)

def Cover.twist (F : Cover A B) (u v : A) :
    Cover (Twist u v) (Twist (F.f u) (F.f v)) where
  f x := ⟨F.f x.val⟩
  unit := congrArg Twist.mk (F.product _ _)
  product x y := by
    apply (Twist.forget _ _).injective
    change F.f (s x.val v * b u y.val) = s (F.f x.val) (F.f v) * b (F.f u) (F.f y.val)
    rw [F.product,F.right,F.left]
  onto := by
    rintro ⟨y⟩
    obtain ⟨x,rfl⟩ := F.onto y
    exact ⟨⟨x⟩,rfl⟩
  collapse p hp x := congrArg Twist.mk (F.collapse _ (forgetScalar hp) x.val)

/-- The opposite multiplication exchanges left and right nuclei. -/
structure Reverse (A : Type) where
  val : A

namespace Reverse

def forget (A : Type) : Reverse A ≃ A := ⟨val,mk,fun _ => rfl,fun _ => rfl⟩
instance mul : Mul (Reverse A) where
  mul x y := ⟨y.val * x.val⟩
instance unit : One (Reverse A) where
  one := ⟨1⟩
instance laws : Laws (Reverse A) where
  laws := by
    refine ⟨fun x => congrArg mk (mulO x.val),fun x => congrArg mk (oneM x.val),?_,?_⟩
    · intro x
      exact ((forget A).trans ((r x.val).trans (forget A).symm)).bijective
    · intro x
      exact ((forget A).trans ((l x.val).trans (forget A).symm)).bijective

theorem abelian (ha : AbelianInn A) : AbelianInn (Reverse A) := by
  apply moveBase (forget A) ha
  · intro x
    have h : (forget A).permCongrHom (l x) = r x.val := Equiv.Perm.ext (fun _ => rfl)
    rw [h]
    exact rmem _
  · intro x
    have h : (forget A).permCongrHom (r x) = l x.val := Equiv.Perm.ext (fun _ => rfl)
    rw [h]
    exact lmem _

end Reverse

def Cover.reverse (F : Cover A B) : Cover (Reverse A) (Reverse B) where
  f x := ⟨F.f x.val⟩
  unit := congrArg Reverse.mk F.unit
  product x y := congrArg Reverse.mk (F.product y.val x.val)
  onto := by
    rintro ⟨y⟩
    obtain ⟨x,rfl⟩ := F.onto y
    exact ⟨⟨x⟩,rfl⟩
  collapse p hp x := by
    have h : Scalar ((Reverse.forget A).permCongr p) :=
      ⟨fun x y => congrArg Reverse.val (hp.2 ⟨y⟩ ⟨x⟩),
        fun x y => congrArg Reverse.val (hp.1 ⟨y⟩ ⟨x⟩)⟩
    exact congrArg Reverse.mk (F.collapse _ h x.val)
end AimBound
