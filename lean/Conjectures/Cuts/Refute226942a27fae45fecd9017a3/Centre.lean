import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Base
noncomputable section
namespace AimBound
variable {A : Type} [Mul A]

/-- A permutation that commutes with every left and right translation. -/
def Scalar (f : Equiv.Perm A) : Prop :=
  (∀ x y, f (x*y) = f x * y) ∧ (∀ x y, f (x*y) = x * f y)

theorem scalarComp {f g : Equiv.Perm A} (hf : Scalar f) (hg : Scalar g) :
    Scalar (f.trans g) := by
  constructor
  · intro x y
    change g (f (x*y)) = g (f x) * y
    rw [hf.1, hg.1]
  · intro x y
    change g (f (x*y)) = x * g (f y)
    rw [hf.2, hg.2]

theorem scalarSymm {f : Equiv.Perm A} (hf : Scalar f) : Scalar f.symm := by
  constructor
  · intro x y
    apply f.injective
    rw [f.apply_symm_apply, hf.1, f.apply_symm_apply]
  · intro x y
    apply f.injective
    rw [f.apply_symm_apply, hf.2, f.apply_symm_apply]

def rel (x y : A) : Prop := ∃ f : Equiv.Perm A, Scalar f ∧ f x = y

theorem relRefl (x : A) : rel x x :=
  ⟨Equiv.refl A, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
theorem relSymm {x y : A} : rel x y → rel y x := by
  rintro ⟨f,h,rfl⟩
  exact ⟨f.symm, scalarSymm h, f.symm_apply_apply x⟩
theorem relTrans {x y z : A} : rel x y → rel y z → rel x z := by
  rintro ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
  exact ⟨f.trans g,scalarComp h k,rfl⟩

def byCenter (A : Type) [Mul A] : Setoid A :=
  ⟨rel,relRefl,relSymm,relTrans⟩

theorem relMul {x x' y y' : A} : rel x x' → rel y y' → rel (x*y) (x'*y') := by
  rintro ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
  refine ⟨f.trans g, scalarComp h k, ?_⟩
  change g (f (x*y)) = f x * g y
  rw [h.1, k.2]

def CQ (A : Type) [Mul A] := Quotient (byCenter A)
instance quotientMul : Mul (CQ A) where
  mul := Quotient.map₂ (· * ·) (fun _ _ h _ _ k => relMul h k)
variable [One A]
instance quotientOne : One (CQ A) where
  one := Quotient.mk (byCenter A) 1

def proj : A →ₙ* CQ A := ⟨Quotient.mk (byCenter A), fun _ _ => rfl⟩
theorem projOne : proj (1 : A) = 1 := rfl
omit [One A] in
theorem projSurj : Function.Surjective (proj (A := A)) :=
  fun y => Quotient.exists_rep y
omit [One A] in
theorem projEq {x y : A} : proj x = proj y ↔ rel x y :=
  @Quotient.eq A (byCenter A) x y

variable [Laws A]

theorem scalarAtOne {f : Equiv.Perm A} (hf : Scalar f) : Central (f 1) := by
  have hl (x : A) : f 1 * x = f x := by rw [← hf.1, oneM]
  have hr (x : A) : x * f 1 = f x := by rw [← hf.2, mulO]
  refine ⟨fun x => (hl x).trans (hr x).symm, fun x y => ⟨?_,?_,?_⟩⟩
  · rw [hl, hl, hf.1]
  · rw [hl,hr,← hf.2,← hf.1]
  · rw [hr,hr,hf.2]

theorem centralScalar {z : A} (hz : Central z) : Scalar (l z) := by
  refine ⟨fun x y => (hz.2 x y).1, fun x y => ?_⟩
  change z*(x*y)=x*(z*y)
  rw [(hz.2 x y).1,hz.1,(hz.2 x y).2.1]

theorem kerProj (z : A) : proj z = 1 ↔ Central z := by
  change proj z = proj 1 ↔ Central z
  rw [eq_comm,projEq]
  constructor
  · rintro ⟨f,h,rfl⟩
    exact scalarAtOne h
  · intro h
    exact ⟨l z, centralScalar h, mulO z⟩

instance quotientLaws : Laws (CQ A) where
  laws := by
    refine ⟨?_,?_,?_,?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := projSurj y
      exact congrArg proj (oneM x)
    · intro y
      obtain ⟨x,rfl⟩ := projSurj y
      exact congrArg proj (mulO x)
    · intro u
      obtain ⟨x,rfl⟩ := projSurj u
      constructor
      · intro v w
        obtain ⟨y,rfl⟩ := projSurj v
        obtain ⟨z,rfl⟩ := projSurj w
        change proj (x*y) = proj (x*z) → proj y = proj z
        rw [projEq,projEq]
        rintro ⟨f,h,e⟩
        rw [h.2] at e
        exact ⟨f,h,canL e⟩
      · intro v
        obtain ⟨y,rfl⟩ := projSurj v
        exact ⟨proj (b x y),congrArg proj (mulB x y)⟩
    · intro u
      obtain ⟨x,rfl⟩ := projSurj u
      constructor
      · intro v w
        obtain ⟨y,rfl⟩ := projSurj v
        obtain ⟨z,rfl⟩ := projSurj w
        change proj (y*x) = proj (z*x) → proj y = proj z
        rw [projEq,projEq]
        rintro ⟨f,h,e⟩
        rw [h.1] at e
        exact ⟨f,h,canR e⟩
      · intro v
        obtain ⟨y,rfl⟩ := projSurj v
        exact ⟨proj (s y x),congrArg proj (mulS y x)⟩

theorem stepSeries {n : ℕ} (h : Series n (CQ A)) : Series (n+1) A :=
  ⟨Laws.laws, CQ A, inferInstance, inferInstance, proj, projSurj,
    fun z => (kerProj z).mp, h⟩

theorem firstSeries (h : ∀ z : A, Central z) : Series 1 A := by
  let um : Mul Unit := ⟨fun _ _ => ()⟩
  let uo : One Unit := ⟨()⟩
  let f : A →ₙ* Unit := ⟨fun _ => (),fun _ _ => rfl⟩
  have hU : IsLoop Unit :=
    ⟨fun _ => rfl, fun _ => rfl,
      fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩,
      fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩⟩
  exact ⟨Laws.laws,Unit,inferInstance,inferInstance,f,fun _ => ⟨1,rfl⟩,
    fun z _ => h z,hU,inferInstance⟩
end AimBound
