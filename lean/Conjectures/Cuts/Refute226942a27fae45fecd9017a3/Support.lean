import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Reduction
noncomputable section
namespace AimBound

class FlexibleAll (X : Type) [Mul X] [One X] [Laws X] : Prop where
  rule (x y z u : X) : s (s x y * b z u) y * b z x = s x y * b z (s u y * b z x)

class Twice (X : Type) [Mul X] [One X] [Laws X] : Prop where
  rule (x y z : X) : K (K x y) z = 1

variable {X : Type} [Mul X] [One X] [Laws X]

theorem canB₁ {x y z : X} (h : b x y = b x z) : y = z := (l x).symm.injective h
theorem canB₂ {x y z : X} (h : b x z = b y z) : x = y :=
  canR (x := b y z) (by rw [← h, mulB,h,mulB])
theorem canS₁ {x y z : X} (h : s x z = s y z) : x = y := (r z).symm.injective h
theorem canS₂ {x y z : X} (h : s x y = s x z) : y = z :=
  canL (x := s x z) (by rw [← h,mulS,h,mulS])

theorem canT {x y z : X} (h : T x y = T z y) : x = z := (iT y).val.injective h
theorem canLeft {x u y z : X} (h : L x y z = L u y z) : x = u := (iL y z).val.injective h
theorem canRight {x u y z : X} (h : R x y z = R u y z) : x = u := (iR y z).val.injective h

theorem kt {x y : X} (h : K x y = 1) : T x y = x := by rw [T,keq h,bMul]
theorem tk {x y : X} (h : T x y = x) : K x y = 1 := by
  have u : y*x=x*y := (congrArg (fun z => y*z) h).symm.trans (mulB _ _)
  rw [K,u,bSelf]
theorem ts {x y : X} (h : T x y = x) : T y x = y := by rw [T,← keq (tk h),bMul]
theorem al {x y z : X} (h : a x y z = 1) : L z y x = z := by
  rw [L,aeq h,bMul]
theorem la {x y z : X} (h : L z y x = z) : a x y z = 1 := by
  have u : (x*y)*z=x*(y*z) := (congrArg (fun w => (x*y)*w) h).symm.trans (mulB _ _)
  rw [a,u,bSelf]

end AimBound
