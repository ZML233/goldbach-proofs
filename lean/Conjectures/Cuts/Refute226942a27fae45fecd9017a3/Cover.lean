import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Support
noncomputable section
namespace AimBound
variable {A B : Type} [Mul A] [One A] [Mul B] [One B]

/-- A surjective morphism that identifies the orbits of central translations.
The condition on permutations, rather than elements, works with every
choice of base point in a principal isotope. -/
structure Cover (A B : Type) [Mul A] [One A] [Mul B] [One B] where
  f : A → B
  unit : f 1 = 1
  product (x y) : f (x*y) = f x * f y
  onto : Function.Surjective f
  collapse (e : Equiv.Perm A) : Scalar e → ∀ x, f (e x) = f x

def centerMap (A : Type) [Mul A] [One A] : Cover A (CQ A) where
  f := proj
  unit := rfl
  product _ _ := rfl
  onto := projSurj
  collapse e h _x := (projEq).mpr (relSymm ⟨e,h,rfl⟩)

variable [Laws A] [Laws B]
namespace Cover
variable (F : Cover A B)
omit [Laws B] in
theorem kill {z : A} (h : Central z) : F.f z = 1 := by
  have e := F.collapse (l z) (centralScalar h) 1
  change F.f (z*1) = F.f 1 at e
  rwa [mulO,F.unit] at e

theorem left (x y : A) : F.f (b x y) = b (F.f x) (F.f y) := by
  apply canL (x := F.f x)
  rw [mulB, ← F.product, mulB]

theorem right (x y : A) : F.f (s x y) = s (F.f x) (F.f y) := by
  apply canR (x := F.f y)
  rw [mulS, ← F.product, mulS]

theorem commutator (x y : A) : F.f (K x y) = K (F.f x) (F.f y) := by
  simp only [K,F.left,F.product]

theorem assoc (x y z : A) : F.f (a x y z) = a (F.f x) (F.f y) (F.f z) := by
  simp only [a,F.left,F.product]

theorem innerT (u x : A) : F.f (T u x) = T (F.f u) (F.f x) := by
  simp only [T,F.left,F.product]
theorem innerL (u x y : A) : F.f (L u x y) = L (F.f u) (F.f x) (F.f y) := by
  simp only [L,F.left,F.product]
theorem innerR (u x y : A) : F.f (R u x y) = R (F.f u) (F.f x) (F.f y) := by
  simp only [R,F.right,F.product]

include F in
theorem down [Identities A] : Identities B := by
  constructor
  · rw [F.onto.forall]
    intro x
    rw [F.onto.forall]
    intro y
    rw [F.onto.forall]
    intro z
    simp only [← F.innerT, Identities.TT x y z]
  · intro w x y z
    obtain ⟨p,rfl⟩ := F.onto w
    obtain ⟨q,rfl⟩ := F.onto x
    obtain ⟨r,rfl⟩ := F.onto y
    obtain ⟨s,rfl⟩ := F.onto z
    simpa only [F.innerT,F.innerL] using congrArg F.f (Identities.TL p q r s)
  · intro w x y z
    obtain ⟨p,rfl⟩ := F.onto w
    obtain ⟨q,rfl⟩ := F.onto x
    obtain ⟨r,rfl⟩ := F.onto y
    obtain ⟨s,rfl⟩ := F.onto z
    simpa only [F.innerT,F.innerR] using congrArg F.f (Identities.TR p q r s)
  · intro w x y z u
    obtain ⟨p,rfl⟩ := F.onto w
    obtain ⟨q,rfl⟩ := F.onto x
    obtain ⟨r,rfl⟩ := F.onto y
    obtain ⟨s,rfl⟩ := F.onto z
    obtain ⟨t,rfl⟩ := F.onto u
    simpa only [F.innerL,F.innerR] using congrArg F.f (Identities.LR p q r s t)
  · intro w x y z u
    obtain ⟨p,rfl⟩ := F.onto w
    obtain ⟨q,rfl⟩ := F.onto x
    obtain ⟨r,rfl⟩ := F.onto y
    obtain ⟨s,rfl⟩ := F.onto z
    obtain ⟨t,rfl⟩ := F.onto u
    simpa only [F.innerL] using congrArg F.f (Identities.LL p q r s t)
  · intro w x y z u
    obtain ⟨p,rfl⟩ := F.onto w
    obtain ⟨q,rfl⟩ := F.onto x
    obtain ⟨r,rfl⟩ := F.onto y
    obtain ⟨s,rfl⟩ := F.onto z
    obtain ⟨t,rfl⟩ := F.onto u
    simpa only [F.innerR] using congrArg F.f (Identities.RR p q r s t)
end Cover
end AimBound
