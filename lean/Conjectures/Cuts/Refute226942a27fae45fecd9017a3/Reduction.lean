import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Centre
noncomputable section
namespace AimBound
variable {A : Type} [Mul A] [One A] [Laws A]

theorem keq {x y : A} (h : K x y = 1) : x*y = y*x := by
  calc
    _ = (y*x) * K x y := (mulB _ _).symm
    _ = _ := by rw [h,mulO]

theorem aeq {x y z : A} (h : a x y z = 1) : x*(y*z) = (x*y)*z := by
  calc
    _ = x*(y*z)*a x y z := by rw [h,mulO]
    _ = _ := mulB _ _

theorem centerBy (z : A) (c : ∀ x, K z x = 1)
    (lft : ∀ x y, a z x y = 1) (rgt : ∀ x y, a x y z = 1) : Central z := by
  have comm (x) := keq (c x)
  refine ⟨comm,fun x y => ⟨aeq (lft x y),?_,aeq (rgt x y)⟩⟩
  calc
    _ = x*(y*z) := by rw [comm y]
    _ = (x*y)*z := aeq (rgt x y)
    _ = z*(x*y) := (comm _).symm
    _ = (z*x)*y := aeq (lft x y)
    _ = _ := by rw [comm x]

end AimBound
