import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq019

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@2:3292. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e11582 [Identities X] (x y z : X) : (((K x (s (1:X) x))*y)*z) = ((K x (s (1:X) x))*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (s (1:X) x))*y)*j)) (e10818 z y x))) (e37 (K x (s (1:X) x)) y z))
theorem e11583 [Identities X] (x y z : X) : (((K x (s (1:X) x))*y)*z) = ((y*z)*(K x (s (1:X) x))) :=
  (Eq.trans (e11582 x y z) (e11581 x (y*z)))
theorem e11584 [Identities X] (x y z : X) : (s (x*(K y (s (1:X) y))) z) = ((K y (s (1:X) y))*(s x z)) :=
  (Eq.symm (e16 (s (x*(K y (s (1:X) y))) z) z (((s x z)*z)*(K y (s (1:X) y))) ((K y (s (1:X) y))*(s x z)) (e401 x (K y (s (1:X) y)) z z) (e11583 y (s x z) z)))
theorem e11585 [Identities X] (x y z : X) : (R (s x (s y (K z (s (1:X) z)))) (s y (K z (s (1:X) z))) (K z (s (1:X) z))) = ((K z (s (1:X) z))*(s x y)) :=
  (Eq.trans (e179 x y (K z (s (1:X) z))) (e11584 x z y))
theorem e11586 [Identities X] (x y z : X) : (R (s x (y*(K (s (1:X) z) z))) (s y (K z (s (1:X) z))) (K z (s (1:X) z))) = ((K z (s (1:X) z))*(s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s x j) (s y (K z (s (1:X) z))) (K z (s (1:X) z)))) (e2795 y z (s (1:X) z)))) (e11585 x y z))
theorem e11587 [Identities X] (x y z : X) : (R x y (K z (s (1:X) z))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y (K j (s (1:X) z)))) (e97 (1:X) z))) (e2017 x y (s (1:X) z)))
theorem e11588 [Identities X] (x y z : X) : (s x (y*(K (s (1:X) z) z))) = ((K z (s (1:X) z))*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11586 x y z)) (e11587 (s x (y*(K (s (1:X) z) z))) (s y (K z (s (1:X) z))) z)))
theorem e11589 [Identities X] (x y z u : X) : ((K x (s (1:X) x))*(s y (L x z u))) = (s y (s (1:X) (s (1:X) (L x z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (e11580 x z u))) (e11588 y (L x z u) x)))
theorem e11590 [Identities X] (x y : X) : (K (s x y) (s y x)) = (K (b y x) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4701 y x)) (e870 y x)))
theorem e11591 [Identities X] (x y : X) : (K (s (1:X) (b x y)) (b x y)) = (K (b y x) (b x y)) :=
  (Eq.trans (e567 (b x y)) (e345 x y))
theorem e11592 [Identities X] (x y : X) : (K (s (1:X) (b x y)) (b x y)) = (K (s x y) (s y x)) :=
  (Eq.trans (e11591 x y) (Eq.symm (e11590 x y)))
theorem e11593 [Identities X] (x y : X) : (K (s (1:X) (b (x*y) x)) (b (x*y) x)) = (K y (b (x*y) x)) :=
  (Eq.trans (e11591 (x*y) x) (congrArg (fun j : X => (K j (b (x*y) x))) (e9 x y)))
theorem e11594 [Identities X] (x : X) : (s (b (b x (1:X)) (1:X)) x) = (K x (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e651 x))) (e142 x))
theorem e11595 [Identities X] (x y : X) : (K x (b (y*x) y)) = (K x (s (1:X) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e692 x y))) (e11594 x))
theorem e11596 [Identities X] (x y : X) : (K (s (1:X) (b (x*y) x)) (b (x*y) x)) = (K y (s (1:X) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11593 x y))) (e11595 y x))
theorem e11597 [Identities X] (x y : X) : (K (s (x*y) x) (s x (x*y))) = (K y (s (1:X) y)) :=
  (Eq.trans (Eq.symm (e11592 (x*y) x)) (e11596 x y))
theorem e11598 [Identities X] (x y : X) : (K (s (x*y) x) (s (1:X) (s (x*y) x))) = (K y (s (1:X) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3664 (s (x*y) x) (x*y) x))) (e11597 x y))
theorem e11599 [Identities X] (x y : X) : ((b x y)*(K x (b x (1:X)))) = (b (s (1:X) (s (1:X) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e4365 x y)) (e944 x (b x y))))
theorem e11600 [Identities X] (x y : X) : ((b x y)*(K x (s (1:X) x))) = (b (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (Eq.symm (e144 x)))) (e11599 x y))
theorem e11601 [Identities X] (x y z : X) : ((b (s (x*y) x) z)*(K y (s (1:X) y))) = (b (s (1:X) (s (1:X) (s (x*y) x))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s (x*y) x) z)*j)) (e11598 x y))) (e11600 (s (x*y) x) z))
theorem e11602 [Identities X] (x y : X) : (b (s (1:X) (s (1:X) (s (x*y) x))) (K x y)) = ((b y (1:X))*(K y (s (1:X) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (s (1:X) y)))) (e9763 x y))) (e11601 x y (K x y))))
theorem e11603 [Identities X] (x y : X) : (b (s (1:X) (s (1:X) (s (x*y) x))) (K x y)) = (s (1:X) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11602 x y))) (e804 y))
theorem e11604 [Identities X] (x y : X) : (b x (T (x*y) (s (1:X) x))) = ((b (s (1:X) x) y)*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (e2042 y x (s (1:X) x))) (e396 y x))
theorem e11605 [Identities X] (x y z : X) : (b (s x (s (y*z) y)) (T (s x z) (s (1:X) (s x (s (y*z) y))))) = ((b (s (1:X) (s x (s (y*z) y))) (K y z))*(s (1:X) (s x (s (y*z) y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x (s (y*z) y)) (T j (s (1:X) (s x (s (y*z) y)))))) (e8149 x y z))) (e11604 (s x (s (y*z) y)) (K y z)))
theorem e11606 [Identities X] (x y : X) : (b (s (1:X) (s (x*y) x)) (T (s (1:X) y) (s (1:X) (s (1:X) (s (x*y) x))))) = ((s (1:X) y)*(s (1:X) (s (1:X) (s (x*y) x)))) :=
  (Eq.trans (e11605 (1:X) x y) (congrArg (fun j : X => (j*(s (1:X) (s (1:X) (s (x*y) x))))) (e11603 x y)))
theorem e11607 [Identities X] (x y : X) : (b (s (1:X) (s (x*y) x)) (T (s (1:X) y) (s (x*y) x))) = ((s (1:X) y)*(s (1:X) (s (1:X) (s (x*y) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s (x*y) x)) j)) (e1478 (s (1:X) y) (s (x*y) x)))) (e11606 x y))
theorem e11608 [Identities X] (x y : X) : ((s (1:X) x)*(s (1:X) (s (1:X) (s (y*x) y)))) = (b (s (1:X) (s (y*x) y)) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s (y*x) y)) j)) (e9764 x y))) (e11607 y x)))
theorem e11609 [Identities X] (x y : X) : ((b x (1:X))*(s (y*x) y)) = ((b (T x y) (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e2350 y x)))) (e10092 x y))
theorem e11610 [Identities X] (x y z : X) : (T (L x y (s z y)) y) = (b z ((s z y)*(x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((s z y)*(x*y)))) (e17 z y))) (e11110 (s z y) y x)))
theorem e11611 [Identities X] (x y z : X) : (b x ((s x y)*((b y z)*y))) = (T (b x ((s x y)*z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1016 y z x))) (e11610 (b y z) y x)))
theorem e11612 [Identities X] (x y z : X) : (b x ((s x (s (y*z) y))*((b (s (y*z) y) (K y z))*(s (y*z) y)))) = (T (b x (s x z)) (s (y*z) y)) :=
  (Eq.trans (e11611 x (s (y*z) y) (K y z)) (congrArg (fun j : X => (T (b x j) (s (y*z) y))) (e8149 x y z)))
theorem e11613 [Identities X] (x y z : X) : (b x ((s x (s (y*z) y))*((b z (1:X))*(s (y*z) y)))) = (T (b x (s x z)) (s (y*z) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((s x (s (y*z) y))*(j*(s (y*z) y))))) (e9763 y z))) (e11612 x y z))
theorem e11614 [Identities X] (x y z : X) : (b x ((s x (s (y*z) y))*((b (T z y) (1:X))*z))) = (T (b x (s x z)) (s (y*z) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((s x (s (y*z) y))*j))) (e11609 z y))) (e11613 x y z))
theorem e11615 [Identities X] (x y : X) : ((s (1:X) (s (x*y) x))*((b (T y x) (1:X))*y)) = (T (b (1:X) (s (1:X) y)) (s (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11614 (1:X) x y)) (e10 ((s (1:X) (s (x*y) x))*((b (T y x) (1:X))*y)))))
theorem e11616 [Identities X] (x y : X) : ((s (1:X) (s (x*y) x))*((b (T y x) (1:X))*y)) = (T (s (1:X) y) (s (x*y) x)) :=
  (Eq.trans (e11615 x y) (congrArg (fun j : X => (T j (s (x*y) x))) (e10 (s (1:X) y))))
theorem e11617 [Identities X] (x y : X) : ((s (1:X) (s (x*y) x))*((b (T y x) (1:X))*y)) = (b y (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11616 x y))) (e9764 y x))
theorem e11618 [Identities X] (x y : X) : (b (s (1:X) (s (x*y) x)) (b y (1:X))) = ((b (T y x) (1:X))*y) :=
  (e117 (s (1:X) (s (x*y) x)) ((b (T y x) (1:X))*y) (b y (1:X)) (e11617 x y))
theorem e11619 [Identities X] (x y : X) : ((s (1:X) x)*(s (1:X) (s (1:X) (s (y*x) y)))) = ((b (T x y) (1:X))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e11608 x y))) (e11618 y x))
theorem e11620 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) (s x y))) y) = (s (1:X) (s (1:X) (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (s (1:X) j))) (e43 x y))) (e1124 (s x y) y)))
theorem e11621 [Identities X] (x y : X) : (s (x*(s (1:X) (s (1:X) (b x y)))) x) = (s (1:X) (s (1:X) (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e11620 y x))) (e65 x (s (1:X) (s (1:X) (s y x)))))
theorem e11622 [Identities X] (x y : X) : (s (x*(s (1:X) (s (1:X) y))) x) = (s (1:X) (s (1:X) (s (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(s (1:X) (s (1:X) j))) x)) (e9 x y))) (e11621 x (x*y)))
theorem e11623 [Identities X] (x y z : X) : ((b x y)*(s (z*(b (b x y) (1:X))) z)) = (b x (y*(s (z*(b y x)) z))) :=
  (Eq.symm (e117 x ((b x y)*(s (z*(b (b x y) (1:X))) z)) (y*(s (z*(b y x)) z)) (e378 x y z)))
theorem e11624 [Identities X] (x y z : X) : (b x (y*(s (z*(b y x)) z))) = (b z (T z (b (b x y) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1623 (b x y) z)) (e11623 x y z)))
theorem e11625 [Identities X] (x y z : X) : (b x (y*(s (z*(b y x)) z))) = (K z (s (1:X) (b x y))) :=
  (Eq.trans (e11624 x y z) (e10574 z (b x y)))
theorem e11626 [Identities X] (x y z : X) : (b x ((R (s (1:X) y) y x)*(s (z*(y*x)) z))) = (K z (s (1:X) (b x (R (s (1:X) y) y x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((R (s (1:X) y) y x)*(s (z*j) z)))) (e413 y x))) (e11625 x (R (s (1:X) y) y x) z))
theorem e11627 [Identities X] (x y z u : X) : (b (K (s (1:X) x) x) ((R (s (1:X) (L x y z)) (L x y z) (K (s (1:X) x) x))*(s (u*(s (1:X) (s (1:X) (L x y z)))) u))) = (K u (s (1:X) (b (K (s (1:X) x) x) (R (s (1:X) (L x y z)) (L x y z) (K (s (1:X) x) x))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K (s (1:X) x) x) ((R (s (1:X) (L x y z)) (L x y z) (K (s (1:X) x) x))*(s (u*j) u)))) (e11580 x y z))) (e11626 (K (s (1:X) x) x) (L x y z) u))
theorem e11628 [Identities X] (x y z u : X) : (K x (s (1:X) (b (K (s (1:X) y) y) (R (s (1:X) (L y z u)) (L y z u) (K (s (1:X) y) y))))) = (b (K (s (1:X) y) y) ((s (1:X) (L y z u))*(s (x*(s (1:X) (s (1:X) (L y z u)))) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K (s (1:X) y) y) (j*(s (x*(s (1:X) (s (1:X) (L y z u)))) x)))) (e3392 (s (1:X) (L y z u)) (L y z u) y))) (e11627 y z u x)))
theorem e11629 [Identities X] (x y z u : X) : (K x (s (1:X) (b (K (s (1:X) y) y) (R (s (1:X) (L y z u)) (L y z u) (K (s (1:X) y) y))))) = (b (K (s (1:X) y) y) ((s (1:X) (L y z u))*(s (1:X) (s (1:X) (s (x*(L y z u)) x))))) :=
  (Eq.trans (e11628 x y z u) (congrArg (fun j : X => (b (K (s (1:X) y) y) ((s (1:X) (L y z u))*j))) (e11622 x (L y z u))))
theorem e11630 [Identities X] (x y z u : X) : (K x (s (1:X) (b (K (s (1:X) y) y) (R (s (1:X) (L y z u)) (L y z u) (K (s (1:X) y) y))))) = (b (K (s (1:X) y) y) ((b (T (L y z u) x) (1:X))*(L y z u))) :=
  (Eq.trans (e11629 x y z u) (congrArg (fun j : X => (b (K (s (1:X) y) y) j)) (e11619 (L y z u) x)))
theorem e11631 [Identities X] (x y z u : X) : (K x (s (1:X) (b (K (s (1:X) y) y) (R (s (1:X) (L y z u)) (L y z u) (K (s (1:X) y) y))))) = ((K y (s (1:X) y))*((b (T (L y z u) x) (1:X))*(L y z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11630 x y z u))) (e2524 (s (1:X) y) y ((b (T (L y z u) x) (1:X))*(L y z u))))
theorem e11632 [Identities X] (x y : X) : ((b (b x y) y)*(K (s y x) x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s y x) x))) (e2239 x y))) (e2799 x (s y x)))
theorem e11633 [Identities X] (x y z : X) : ((L (b (b x (1:X)) (1:X)) y z)*(K (s (1:X) x) x)) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e11632 x (1:X)))) (e11576 (b (b x (1:X)) (1:X)) x y z)))
theorem e11634 [Identities X] (x y z : X) : ((L x y z)*(K x (s (1:X) x))) = (L (b (b x (1:X)) (1:X)) y z) :=
  (e16 (L (b (b x (1:X)) (1:X)) y z) (K (s (1:X) x) x) (L x y z) ((L x y z)*(K x (s (1:X) x))) (e11633 x y z) (e2474 (L x y z) x (s (1:X) x)))
theorem e11635 [Identities X] (x y z : X) : ((x*y)*(K z (s (1:X) z))) = (x*(y*(K z (s (1:X) z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(K z (s (1:X) z))))) (e11587 x y z))) (e72 x y (K z (s (1:X) z)))))
theorem e11636 [Identities X] (x y z : X) : ((K x (s (1:X) x))*(y*z)) = (y*(z*(K x (s (1:X) x)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11581 x (y*z)))) (e11635 y z x))
theorem e11637 [Identities X] (x y z u : X) : ((K x (s (1:X) x))*(y*(L x z u))) = (y*(L (b (b x (1:X)) (1:X)) z u)) :=
  (Eq.trans (e11636 x y (L x z u)) (congrArg (fun j : X => (y*j)) (e11634 x z u)))
theorem e11638 [Identities X] (x y z u : X) : (K x (s (1:X) (b (K (s (1:X) y) y) (R (s (1:X) (L y z u)) (L y z u) (K (s (1:X) y) y))))) = ((b (T (L y z u) x) (1:X))*(L (b (b y (1:X)) (1:X)) z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11631 x y z u))) (e11637 y (b (T (L y z u) x) (1:X)) z u))
theorem e11639 [Identities X] (x y z u : X) : (K x (s (1:X) (b (K (s (1:X) y) y) (s (1:X) (L y z u))))) = ((b (T (L y z u) x) (1:X))*(L (b (b y (1:X)) (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (1:X) (b (K (s (1:X) y) y) j)))) (e3392 (s (1:X) (L y z u)) (L y z u) y))) (e11638 x y z u))
theorem e11640 [Identities X] (x y z u : X) : (K x (s (1:X) ((K y (s (1:X) y))*(s (1:X) (L y z u))))) = ((b (T (L y z u) x) (1:X))*(L (b (b y (1:X)) (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (1:X) j))) (e2524 (s (1:X) y) y (s (1:X) (L y z u))))) (e11639 x y z u))
theorem e11641 [Identities X] (x y z u : X) : ((b (T (L x y z) u) (1:X))*(L (b (b x (1:X)) (1:X)) y z)) = (K u (s (1:X) (s (1:X) (s (1:X) (s (1:X) (L x y z)))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K u (s (1:X) j))) (e11589 x (1:X) y z))) (e11640 u x y z)))
theorem e11642 [Identities X] (x y : X) : (K (s (1:X) x) (s y (s (1:X) x))) = (K (s (1:X) x) (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) x) j)) (e52 y x))) (e4407 (s (1:X) x) (s y (s (1:X) x)) x)))
theorem e11643 [Identities X] (x y z : X) : (K x (y*(K (s (1:X) y) z))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e1140 y z)))) (e3666 x y z))
theorem e11644 [Identities X] (x y z : X) : (K x (y*(K (s (1:X) y) (z*y)))) = (T (K x y) (s z (s (1:X) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e11642 y z))) (e11643 x y (s z (s (1:X) y))))
theorem e11645 [Identities X] (x y z : X) : (T (K x y) (s z (s (1:X) y))) = (T (K x y) (z*y)) :=
  (Eq.trans (Eq.symm (e11644 x y z)) (e11643 x y (z*y)))
theorem e11646 [Identities X] (x y z : X) : (K x (s (1:X) (T y (s z y)))) = (K x (s (1:X) (s z (s z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (1:X) (T j (s z y))))) (e126 z y))) (e3658 x (s z (s z y)) (s z y)))
theorem e11647 [Identities X] (x y z : X) : (T (K x y) (s z (s (1:X) y))) = (K x (s (1:X) (s z (s z (s (1:X) y))))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11646 x (s (1:X) y) z)) (e3661 x y (s z (s (1:X) y)))))
theorem e11648 [Identities X] (x y z : X) : (T (K x y) (z*y)) = (K x (s (1:X) (s z (s z (s (1:X) y))))) :=
  (Eq.trans (Eq.symm (e11645 x y z)) (e11647 x y z))
theorem e11649 [Identities X] (x y z : X) : (K x (s (1:X) (s y (s y (s (1:X) z))))) = (K x (T z y)) :=
  (Eq.trans (Eq.symm (e11648 x z y)) (e8196 x z y))
theorem e11650 [Identities X] (x y z u : X) : ((b (T (L x y z) u) (1:X))*(L (b (b x (1:X)) (1:X)) y z)) = (K u (T (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11641 x y z u))) (e11649 u (1:X) (L x y z)))
theorem e11651 [Identities X] (x y z u : X) : ((b (T (L x y z) u) (1:X))*(L (b (b x (1:X)) (1:X)) y z)) = (K u (L x y z)) :=
  (Eq.trans (e11650 x y z u) (congrArg (fun j : X => (K u j)) (e525 (L x y z))))
theorem e11652 [Identities X] (x y z u w v5 v6 v7 : X) : (K (T x (s y (s z (T u w)))) (L v5 v6 v7)) = ((b (T (L v5 v6 v7) (T x ((s u z)*y))) (1:X))*(L (b (b v5 (1:X)) (1:X)) v6 v7)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*(L (b (b v5 (1:X)) (1:X)) v6 v7))) (e11572 v5 v6 v7 x y z u w))) (e11651 v5 v6 v7 (T x (s y (s z (T u w)))))))
theorem e11653 [Identities X] (x y z u w v5 v6 v7 : X) : (K (T x (s y (s z (T u w)))) (L v5 v6 v7)) = (K (T x ((s u z)*y)) (L v5 v6 v7)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11652 x y z u w v5 v6 v7))) (e11651 v5 v6 v7 (T x ((s u z)*y))))
theorem e11654 [Identities X] (x y z u w v5 v6 v7 : X) : (K (T x (s y (s z (T u w)))) (L v5 v6 v7)) = (K x (T (L v5 v6 v7) ((s u z)*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11653 x y z u w v5 v6 v7))) (e2562 x ((s u z)*y) (L v5 v6 v7)))
theorem e11655 [Identities X] (x y z u w v5 v6 v7 : X) : (K x (T (L y z u) (s w (s v5 (T v6 v7))))) = (K x (T (L y z u) ((s v6 v5)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11654 x w v5 v6 v7 y z u)) (e2562 x (s w (s v5 (T v6 v7))) (L y z u))))
theorem e11656 [Identities X] (x y z u w v5 v6 : X) : (K x (T (L y z u) (s w (s v5 v6)))) = (K x (T (L y z u) ((s v6 v5)*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (L y z u) (s w (s v5 j))))) (e14 v6))) (e11655 x y z u w v5 v6 v6))
theorem e11657 [Identities X] (x y z u : X) : (K x (L y z (T x u))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7903 x y (z*y) u)) (e2490 x y z (T x u))))
theorem e11658 [Identities X] (x y z u w : X) : (K x (T (L y z (T x u)) w)) = (K x (T y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e41 y w z (T x u)))) (e11657 x (T y w) z u))
theorem e11659 [Identities X] (x y z u w v5 v6 v7 : X) : (K x (T (L y z (T x u)) (s w (s v5 (T v6 v7))))) = (K x (T y (s w (s v5 v6)))) :=
  (Eq.trans (e11658 x y z u (s w (s v5 (T v6 v7)))) (e11552 x y w v5 v6 v7))
theorem e11660 [Identities X] (x y z u w v5 v6 v7 : X) : (K x (T (L y z (T x u)) ((s (T w v5) v6)*v7))) = (K x (T y (s v7 (s v6 w)))) :=
  (Eq.trans (Eq.symm (e11656 x y z (T x u) v7 v6 (T w v5))) (e11659 x y z u v7 v6 w v5))
theorem e11661 [Identities X] (x y z u w v5 : X) : (K x (T y ((s (T z u) w)*v5))) = (K x (T y (s v5 (s w z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j ((s (T z u) w)*v5)))) (e2343 y (T x (1:X))))) (e11660 x y (1:X) (1:X) z u w v5))
theorem e11662 [Identities X] (x y z u w : X) : (K x (T y (s z (s u w)))) = (K x (T y ((s w u)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y ((s j u)*z)))) (e14 w))) (e11661 x y w w u z)))
theorem e11663 [Identities X] (x y z u w : X) : (K x (T y (s z (b u w)))) = (K x (T y ((s u w)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11662 x y z w u)) (e10961 x y z w u)))
theorem e11664 [Identities X] (x y z u w : X) : ((K x y)*(K x (K y ((s z u)*w)))) = (K x (T y (s w (b z u)))) :=
  (Eq.trans (e3968 x y ((s z u)*w)) (Eq.symm (e11663 x y w z u)))
theorem e11665 [Identities X] (x y z u w : X) : (K x (K y (s z (s u w)))) = (K x (K y ((s w u)*z))) :=
  (Eq.symm (e2 (K x y) (K x (K y (s z (s u w)))) (K x (T y (s z (b w u)))) (K x (K y ((s w u)*z))) (e10962 x y z u w) (e11664 x y w u z)))
theorem e11666 [Identities X] (x y z u w : X) : (K x (K y (s z (s (u*w) u)))) = (K x (K y (s z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (Eq.symm (e5198 z u w)))) (e11539 x y (s z w) w u))
theorem e11667 [Identities X] (x y z u w : X) : (K x (K y ((s z (z*u))*w))) = (K x (K y (s w u))) :=
  (Eq.trans (Eq.symm (e11665 x y w (z*u) z)) (e11666 x y w z u))
theorem e11668 [Identities X] (x y z u w : X) : (K x (K y (z*(s u (u*w))))) = (K x (K y (s z w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11667 x y u w z)) (e10846 x y (s u (u*w)) z)))
theorem e11669 [Identities X] (x y z u w : X) : (K x (K y (s z (b u w)))) = (K x (K y (z*(s u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (z*(s u j))))) (e3 u w))) (e11668 x y z u (b u w))))
theorem e11670 [Identities X] (x y z : X) : (L (K x y) z (s (1:X) z)) = (K x y) :=
  (Eq.trans (e2065 (K x y) z z) (e9068 x y z))
theorem e11671 [Identities X] (x y z u : X) : (s x ((K y z)*(a z u (K y (s x (u*(K y z))))))) = ((s x (u*(K y z)))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e11181 y z u (s x (u*(K y z))))))) (e4614 x (K y z) u))
theorem e11672 [Identities X] (x y z u : X) : (s x ((K y z)*(a z u (K y (s x u))))) = ((s x (u*(K y z)))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x ((K y z)*(a z u j)))) (e4430 y x u z))) (e11671 x y z u))
theorem e11673 [Identities X] (x y z u : X) : (s x (L (K y z) u (s x u))) = ((s x (u*(K y z)))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e11181 y z u (s x u)))) (e11672 x y z u))
theorem e11674 [Identities X] (x y z : X) : ((s (1:X) (x*(K y z)))*x) = (L (K z y) x (s (1:X) x)) :=
  (Eq.trans (Eq.symm (e11673 (1:X) y z x)) (e3126 y z x (s (1:X) x)))
theorem e11675 [Identities X] (x y z : X) : (s (L (K x y) z (s (1:X) z)) z) = (s (1:X) (z*(K y x))) :=
  (e19 (s (1:X) (z*(K y x))) z (L (K x y) z (s (1:X) z)) (e11674 z y x))
theorem e11676 [Identities X] (x y z : X) : (s (1:X) (x*(K y z))) = (s (K z y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e11670 z y x))) (e11675 z y x)))
theorem e11677 [Identities X] (x y : X) : ((K (s (1:X) x) x)*(y*x)) = (y*(s (1:X) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (Eq.symm (e567 x)))) (e6988 x y))
theorem e11678 (x y : X) : (s (x*y) (K x y)) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (Eq.symm (e5 x y)))) (e165 (x*y) (y*x)))
theorem e11679 (x y : X) : (s x (K y (b y x))) = ((b y x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (K y (b y x)))) (e3 y x))) (e11678 y (b y x)))
theorem e11680 (x : X) : (s (1:X) (K x (b x (1:X)))) = (K (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (e27 x) (Eq.symm (e11679 (1:X) x))))
theorem e11681 [Identities X] (x y z : X) : ((s (1:X) x)*(x*(T (b x y) z))) = (T ((s (1:X) x)*y) z) :=
  (Eq.trans (e31 x (T (b x y) z)) (e3275 x y z))
theorem e11682 [Identities X] (x y : X) : (T ((s (1:X) (K x (b x (1:X))))*y) x) = ((s (1:X) (K x (b x (1:X))))*(T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (K x (b x (1:X))))*j)) (e886 x y))) (e11681 (K x (b x (1:X))) y x)))
theorem e11683 [Identities X] (x y : X) : ((s (1:X) (K x (b x (1:X))))*(T y x)) = (T ((K (b x (1:X)) x)*y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*y) x)) (e11680 x))) (e11682 x y)))
theorem e11684 [Identities X] (x y : X) : (T ((K (b x (1:X)) x)*y) x) = ((K (b x (1:X)) x)*(T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T y x))) (e11680 x))) (e11683 x y)))
theorem e11685 [Identities X] (x y : X) : (x*((K (b x (1:X)) x)*(T y x))) = ((K (b x (1:X)) x)*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K (b x (1:X)) x)*j))) (Eq.symm (e13 y x)))) (e1193 x (y*x)))
theorem e11686 [Identities X] (x y : X) : (x*(T ((K (b x (1:X)) x)*y) x)) = ((K (b x (1:X)) x)*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e11684 x y)))) (e11685 x y))
theorem e11687 [Identities X] (x y : X) : (((K (b x (1:X)) x)*y)*x) = ((K (b x (1:X)) x)*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11686 x y)) (e23 x ((K (b x (1:X)) x)*y))))
theorem e11688 [Identities X] (x y : X) : (L x y (K (b x (1:X)) x)) = x :=
  (e230 (K (b x (1:X)) x) y x x (e11687 x y))
theorem e11689 [Identities X] (x y : X) : (L x y (K (s (1:X) x) x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e567 x)))) (e11688 x y))
theorem e11690 [Identities X] (x y : X) : (b ((K (s (1:X) x) x)*y) ((K (s (1:X) x) x)*(y*x))) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e11689 x y)) (e30 x y (K (s (1:X) x) x))))
theorem e11691 [Identities X] (x y : X) : (b ((K (s (1:X) x) x)*y) (y*(s (1:X) (s (1:X) x)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (s (1:X) x) x)*y) j)) (e11677 x y))) (e11690 x y))
theorem e11692 [Identities X] (x y : X) : ((K (s (1:X) x) x)*(s y (s (1:X) (s (1:X) x)))) = (s y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (e11691 x (s y (s (1:X) (s (1:X) x)))))) (e712 y ((K (s (1:X) x) x)*(s y (s (1:X) (s (1:X) x)))) (s (1:X) (s (1:X) x)))))
theorem e11693 [Identities X] (x y : X) : ((K x (s (1:X) x))*(s y x)) = (s y (s (1:X) (s (1:X) x))) :=
  (e2 (K (s (1:X) x) x) (s y (s (1:X) (s (1:X) x))) (s y x) ((K x (s (1:X) x))*(s y x)) (e11692 x y) (e2615 (s (1:X) x) x (s y x)))
theorem e11694 [Identities X] (x y z : X) : (((K x (s (1:X) x))*y)*z) = (y*(z*(K x (s (1:X) x)))) :=
  (Eq.symm (e16 (((K x (s (1:X) x))*y)*z) (K x (s (1:X) x)) (((K x (s (1:X) x))*y)*(z*(K x (s (1:X) x)))) (y*(z*(K x (s (1:X) x)))) (e11635 ((K x (s (1:X) x))*y) z x) (Eq.symm (e11583 x y (z*(K x (s (1:X) x)))))))
theorem e11695 [Identities X] (x y z : X) : ((s x y)*(z*(K y (s (1:X) y)))) = ((s x (s (1:X) (s (1:X) y)))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e11693 y x))) (e11694 y (s x y) z)))
theorem e11696 [Identities X] (x y z : X) : ((K (s (1:X) x) x)*y) = (z*(K (s (1:X) x) x)) → y = z :=
  fun h1 => (e24 (K (s (1:X) x) x) y z (Eq.trans h1 (Eq.symm (e3388 x z))))
theorem e11697 [Identities X] (x y : X) : ((K x (s (1:X) x))*(y*(K (s (1:X) x) x))) = y :=
  (e11696 x ((K x (s (1:X) x))*(y*(K (s (1:X) x) x))) y (e2615 (s (1:X) x) x (y*(K (s (1:X) x) x))))
theorem e11698 [Identities X] (x y z : X) : (K x (y*(K (s (1:X) z) z))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11697 z y))) (e3218 x z (y*(K (s (1:X) z) z)))))
theorem e11699 [Identities X] (x y z : X) : (K x (y*(K z (s (1:X) z)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e11596 (1:X) z))) (e11698 x y (b ((1:X)*z) (1:X))))
theorem e11700 [Identities X] (x y z u : X) : (K x (y*(z*(K u (s (1:X) u))))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11635 y z u))) (e11699 x (y*z) u))
theorem e11701 [Identities X] (x y z u : X) : (K x ((s y (s (1:X) (s (1:X) z)))*u)) = (K x ((s y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11695 y z u))) (e11700 x (s y z) u z))
theorem e11702 [Identities X] (x y z u w v5 : X) : (K x ((s y (s (1:X) (s (K z u) w)))*v5)) = (K x ((s y (w*(K u z)))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((s y (s (1:X) j))*v5))) (e11676 w u z))) (e11701 x y (w*(K u z)) v5))
theorem e11703 [Identities X] (x y : X) : (b (s (1:X) (s (1:X) x)) (L y (s (1:X) x) x)) = ((s (1:X) x)*y) :=
  (Eq.trans (Eq.symm (e4365 x (L y (s (1:X) x) x))) (e1852 x y))
theorem e11704 [Identities X] (x y : X) : ((K x (s (1:X) x))*(b x y)) = (b (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x y))) (Eq.symm (e144 x)))) (e4365 x y))
theorem e11705 [Identities X] (x y z : X) : ((K x (s (1:X) x))*((b x y)*z)) = ((b (s (1:X) (s (1:X) x)) y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e11704 x y))) (e11582 x (b x y) z)))
theorem e11706 [Identities X] (x y z u : X) : (K x (y*((K z (s (1:X) z))*u))) = (K x (y*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e11581 z u)))) (e11700 x y u z))
theorem e11707 [Identities X] (x y z u w : X) : (K x (y*((b (s (1:X) (s (1:X) z)) u)*w))) = (K x (y*((b z u)*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e11705 z u w))) (e11706 x y z ((b z u)*w)))
theorem e11708 [Identities X] (x y z u w : X) : (K x (y*((b z (L u (s (1:X) z) z))*w))) = (K x (y*(((s (1:X) z)*u)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*w)))) (e11703 z u))) (e11707 x y z (L u (s (1:X) z) z) w)))
theorem e11709 [Identities X] (x y z u w : X) : (K x (y*(((s (1:X) z)*u)*w))) = (K x (y*(((b z (1:X))*u)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*w)))) (e1854 z u))) (e11708 x y z u w)))
theorem e11710 [Identities X] (x y z u w : X) : (K x (y*(((b (s (K z u) z) (1:X))*u)*w))) = (K x (y*((u*(s (1:X) (s (1:X) z)))*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*w)))) (e7122 z u))) (e11709 x y (s (K z u) z) u w)))
theorem e11711 [Identities X] (x y z u w : X) : (K x (y*(((z*(K u z))*u)*w))) = (K x (y*((u*(s (1:X) (s (1:X) z)))*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*((j*u)*w)))) (e5671 z u))) (e11710 x y z u w))
theorem e11712 [Identities X] (x y z u w : X) : (K x (y*((z*(s (1:X) (s (1:X) u)))*w))) = (K x (y*((z*u)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*w)))) (e2543 u z))) (e11711 x y u z w)))
theorem e11713 [Identities X] (x y z u w : X) : ((K x (K y (s z u)))*w) = (w*(K x (K y (s u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e7406 x y u z))) (e10988 x y (s u z) w))
theorem e11714 [Identities X] (x y z u w v5 : X) : (x*(K y (K z (s u w)))) = (v5*x) → (K y (K z (s w u))) = v5 :=
  fun h1 => (e18 (K y (K z (s w u))) x v5 (Eq.trans (e11713 y z w u x) h1))
theorem e11715 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (a u y (K x (K z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e3183 z w u))) (e9066 x y (K z w) u))
theorem e11716 [Identities X] (x y z u w : X) : (a (s (1:X) x) y (K z (K u w))) = (a u y (K z (K x w))) :=
  (Eq.trans (e11715 (s (1:X) x) y z u w) (congrArg (fun j : X => (a u y j)) (e10837 x z w)))
theorem e11717 [Identities X] (x y z u : X) : (a x (y*z) (K z u)) = (a x y (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7210 u z y x)) (e3677 u z y x)))
theorem e11718 [Identities X] (x y z u : X) : (K x (K (K y z) u)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2541 y z u)))) (e10811 x u z y))
theorem e11719 [Identities X] (x y z u : X) : (((K x y)*(z*u))*(a x z (K u y))) = (((K x y)*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(z*u))*j)) (e9065 x y z u))) (e4587 (K x y) z u))
theorem e11720 [Identities X] (x y z u w : X) : (((K x y)*(z*(K u w)))*(a x z (K u (K w y)))) = (((K x y)*z)*(K u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(z*(K u w)))*(a x z j))) (e2589 u w y))) (e11719 x y z (K u w)))
theorem e11721 [Identities X] (x y z u w v5 : X) : (((K x y)*(z*(K u (K w v5))))*(a x z (1:X))) = (((K x y)*z)*(K u (K w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(z*(K u (K w v5))))*(a x z j))) (e11718 u w v5 y))) (e11720 x y z u (K w v5)))
theorem e11722 [Identities X] (x y z u w v5 : X) : (((K x y)*(z*(K u (K w v5))))*(1:X)) = (((K x y)*z)*(K u (K w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(z*(K u (K w v5))))*j)) (e269 x z))) (e11721 x y z u w v5))
theorem e11723 [Identities X] (x y z u w v5 : X) : (((K x y)*z)*(K u (K w v5))) = ((K x y)*(z*(K u (K w v5)))) :=
  (Eq.symm (e111 ((K x y)*(z*(K u (K w v5)))) (((K x y)*z)*(K u (K w v5))) (e11722 x y z u w v5)))
theorem e11724 [Identities X] (x y z u : X) : ((K x (K y z))*u) = (u*(K y (K x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e2590 y z x))) (e10994 y z x u))
theorem e11725 [Identities X] (x y z u w v5 : X) : ((K x (K y z))*((K u w)*v5)) = ((K u w)*(v5*(K y (K x z)))) :=
  (Eq.trans (e11724 x y z ((K u w)*v5)) (e11723 u w v5 y x z))
theorem e11726 [Identities X] (x y z u : X) : ((b x y)*(K x (K z u))) = (b (T x (K z u)) y) :=
  (Eq.trans (Eq.symm (e10988 x z u (b x y))) (e7838 x z u y))
theorem e11727 [Identities X] (x y z u w : X) : ((b (T x y) z)*(K x (K u w))) = (b (T (T x y) (K u w)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T x y) z)*j)) (e10808 x y u w))) (e11726 (T x y) z u w))
theorem e11728 [Identities X] (x y z u : X) : (x*(y*(K x (K z u)))) = ((T x (K z u))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (K z u))*j)) (e10810 y x z u))) (e2575 x (K z u) y)))
theorem e11729 [Identities X] (x y z u w : X) : ((T x (K y z))*(b (T x u) w)) = (x*(b (T (T x u) (K y z)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e11727 x u w y z))) (e11728 x (b (T x u) w) y z)))
theorem e11730 [Identities X] (x y z u w : X) : ((K x (K y z))*((K u x)*w)) = (x*(b (T (T x u) (K y z)) w)) :=
  (Eq.trans (e6311 x (K y z) u w) (e11729 x y z u w))
theorem e11731 [Identities X] (x y z u w : X) : ((K x y)*(z*(K u (K y w)))) = (y*(b (T (T y x) (K u w)) z)) :=
  (Eq.trans (Eq.symm (e11725 y u w x y z)) (e11730 y u w x z))
theorem e11732 [Identities X] (x y : X) : (s (K x y) (T x y)) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T x y))) (Eq.symm (e4890 x y)))) (e462 x y))
theorem e11733 [Identities X] (x y : X) : (b (T x y) (K x y)) = (b x (1:X)) :=
  (e117 (T x y) (b x (1:X)) (K x y) (Eq.symm (e2539 x y)))
theorem e11734 [Identities X] (x y z u : X) : (L (L (b x y) z u) x (s y x)) = (L (T (s y x) y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e1017 x y))) (e190 (b x y) x (s y x) z u)))
theorem e11735 [Identities X] (x y z u : X) : (L (L (b x y) z u) x (s y x)) = (T (L (s y x) z u) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11734 x y z u))) (e41 (s y x) y z u))
theorem e11736 [Identities X] (x y z u : X) : ((s x y)*(y*(L (b y x) z u))) = (x*(T (L (s x y) z u) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e11735 y x z u))) (e118 x (L (b y x) z u) y)))
theorem e11737 [Identities X] (x y z u : X) : ((s x y)*(y*(L (b y x) z u))) = ((L (s x y) z u)*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e11736 x y z u))) (e23 x (L (s x y) z u)))
theorem e11738 [Identities X] (x y z u : X) : ((s (1:X) x)*((T x y)*(L (b (T x y) (K x y)) z u))) = ((L (s (K x y) (T x y)) z u)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((T x y)*(L (b (T x y) (K x y)) z u)))) (e11732 x y))) (e11737 (K x y) (T x y) z u))
theorem e11739 [Identities X] (x y z u : X) : ((L (s (K x y) (T x y)) z u)*(K x y)) = ((s (1:X) x)*((T x y)*(L (b x (1:X)) z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*((T x y)*(L j z u)))) (e11733 x y))) (e11738 x y z u)))
theorem e11740 [Identities X] (x y z u : X) : ((s (1:X) x)*((T x y)*(L (b x (1:X)) z u))) = ((L (s (1:X) x) z u)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j z u)*(K x y))) (e11732 x y))) (e11739 x y z u)))
theorem e11741 [Identities X] (x y z : X) : (T (s (1:X) x) (K y z)) = (s (K y (K x z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e10837 x y z))) (e8479 x (K y z))))
theorem e11742 [Identities X] (x y z : X) : (s (K x (K y z)) y) = (s (1:X) (T y (K x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e3183 x z y))) (e3464 (K x z) y))
theorem e11743 [Identities X] (x y z : X) : (s (1:X) (T x (K y z))) = (T (s (1:X) x) (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e11741 x y z))) (e11742 y x z)))
theorem e11744 [Identities X] (x y z : X) : (s x ((K y z)*(b y x))) = (y*(K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e7034 y z x))) (e165 x (y*(K z y))))
theorem e11745 [Identities X] (x y z : X) : (s (x*y) ((K x z)*y)) = (x*(K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) ((K x z)*j))) (e9 x y))) (e11744 (x*y) x z))
theorem e11746 [Identities X] (x y z u : X) : (s (x*y) ((K x (K z u))*y)) = (T x (K z u)) :=
  (Eq.trans (e11745 x y (K z u)) (e3684 x z u))
theorem e11747 [Identities X] (x y z : X) : (K x (K y (s (1:X) z))) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3353 x y z))) (e2620 x z y))
theorem e11748 [Identities X] (x y z : X) : (K (s (1:X) x) (K y z)) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11747 y z x)) (e2590 y z (s (1:X) x))))
theorem e11749 [Identities X] (x y : X) : ((x*y)*(K (s (1:X) x) (x*y))) = (s (L y x (s (1:X) x)) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (1:X) x))) (e31 x y))) (e2350 (s (1:X) x) (x*y))))
theorem e11750 [Identities X] (x y z u : X) : (K (s (1:X) (T x (K y z))) u) = (K (s (1:X) x) u) :=
  (Eq.trans (e11193 x (K y z) u) (e11087 (s (1:X) x) u y z))
theorem e11751 [Identities X] (x y z u w : X) : (K (s ((K x (K y z))*u) (x*u)) w) = (K (s (1:X) (T x (K y z))) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) j) w)) (e11746 x u y z))) (e11036 (x*u) ((K x (K y z))*u) w)))
theorem e11752 [Identities X] (x y z u w : X) : (K (s ((K x (K y z))*u) (x*u)) w) = (K (s (1:X) x) w) :=
  (Eq.trans (e11751 x y z u w) (e11750 x y z w))
theorem e11753 [Identities X] (x y z : X) : ((x*(K (s y z) x))*(s (1:X) (s z y))) = ((s (1:X) (s z y))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(s (1:X) (s z y)))) (e11036 z y x))) (e2543 x (s (1:X) (s z y))))
theorem e11754 [Identities X] (x y z u w : X) : ((x*(K (s ((K y (K z u))*w) (y*w)) x))*(s (1:X) (T y (K z u)))) = ((s (1:X) (s (y*w) ((K y (K z u))*w)))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K (s ((K y (K z u))*w) (y*w)) x))*(s (1:X) j))) (e11746 y w z u))) (e11753 x ((K y (K z u))*w) (y*w)))
theorem e11755 [Identities X] (x y z u w : X) : ((s (1:X) (s (x*y) ((K x (K z u))*y)))*w) = ((w*(K (s (1:X) x) w))*(s (1:X) (T x (K z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((w*j)*(s (1:X) (T x (K z u))))) (e11752 x z u y w))) (e11754 w x z u y)))
theorem e11756 [Identities X] (x y z u w : X) : ((s (L x y (s (1:X) y)) (s (1:X) y))*(s (1:X) (T y (K z u)))) = ((s (1:X) (s (y*w) ((K y (K z u))*w)))*(y*x)) :=
  (Eq.symm (Eq.trans (e11755 y w z u (y*x)) (congrArg (fun j : X => (j*(s (1:X) (T y (K z u))))) (e11749 y x))))
theorem e11757 [Identities X] (x y z u w : X) : ((s (L x y (s (1:X) y)) (s (1:X) y))*(T (s (1:X) y) (K z u))) = ((s (1:X) (s (y*w) ((K y (K z u))*w)))*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (L x y (s (1:X) y)) (s (1:X) y))*j)) (e11743 y z u))) (e11756 x y z u w))
theorem e11758 [Identities X] (x y z u w : X) : ((s (1:X) (s (x*y) ((K x (K z u))*y)))*(x*w)) = ((L w x (s (1:X) x))*(K (s (1:X) x) (K z u))) :=
  (Eq.trans (Eq.symm (e11757 w x z u y)) (e2443 (L w x (s (1:X) x)) (s (1:X) x) (K z u)))
theorem e11759 [Identities X] (x y z u w : X) : ((s (1:X) (s (x*y) ((K x (K z u))*y)))*(x*w)) = ((L w x (s (1:X) x))*(K x (K z u))) :=
  (Eq.trans (e11758 x y z u w) (congrArg (fun j : X => ((L w x (s (1:X) x))*j)) (e11748 x z u)))
theorem e11760 [Identities X] (x y z u : X) : ((L x y (s (1:X) y))*(K y (K z u))) = ((s (1:X) (T y (K z u)))*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) j)*(y*x))) (e11746 y (1:X) z u))) (e11759 y (1:X) z u x)))
theorem e11761 [Identities X] (x y z u : X) : ((L x y (s (1:X) y))*(K y (K z u))) = ((T (s (1:X) y) (K z u))*(y*x)) :=
  (Eq.trans (e11760 x y z u) (congrArg (fun j : X => (j*(y*x))) (e11743 y z u)))
theorem e11762 [Identities X] (x y z : X) : ((x*y)*(K (T x y) z)) = ((T x z)*y) :=
  (e16 ((T x z)*y) (T x y) ((x*y)*(T (T x y) z)) ((x*y)*(K (T x y) z)) (e4246 x z y) (e2445 (x*y) (T x y) z))
theorem e11763 [Identities X] (x y z u : X) : ((x*y)*(K x (K z u))) = ((T x (K z u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e10808 x y z u))) (e11762 x y (K z u)))
theorem e11764 [Identities X] (x y z : X) : (((s (1:X) x)*y)*(L z y (b x (1:X)))) = ((s (1:X) x)*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s (1:X) x)*y)*j)) (e2065 z y x))) (e37 (s (1:X) x) y z))
theorem e11765 [Identities X] (x y z : X) : (((s (1:X) x)*y)*(K x z)) = ((s (1:X) x)*(y*(K x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s (1:X) x)*y)*j)) (e2858 x z y))) (e11764 x y (K x z)))
theorem e11766 [Identities X] (x y z : X) : ((s (1:X) x)*((x*y)*(K x z))) = ((L y x (s (1:X) x))*(K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x z))) (e31 x y))) (e11765 x (x*y) z)))
theorem e11767 [Identities X] (x y z u : X) : ((L x y (s (1:X) y))*(K y (K z u))) = ((s (1:X) y)*((T y (K z u))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) y)*j)) (e11763 y x z u))) (e11766 y x (K z u))))
theorem e11768 [Identities X] (x y z u : X) : ((T (s (1:X) x) (K y z))*(x*u)) = ((s (1:X) x)*((T x (K y z))*u)) :=
  (Eq.trans (Eq.symm (e11761 u x y z)) (e11767 u x y z))
theorem e11769 [Identities X] (x y z u : X) : (L (L (b (T x y) (1:X)) z u) (T x y) (s (1:X) (T x y))) = ((s (1:X) (T x y))*(T (x*(L (b x (1:X)) z u)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (T x y))*j)) (e499 x y z u))) (e31 (T x y) (L (b (T x y) (1:X)) z u))))
theorem e11770 [Identities X] (x y z u : X) : ((s (1:X) (T x y))*(T (x*(L (b x (1:X)) z u)) y)) = (T (L (s (1:X) (T x y)) z u) (1:X)) :=
  (Eq.trans (Eq.symm (e11769 x y z u)) (e11735 (T x y) (1:X) z u))
theorem e11771 [Identities X] (x y z u : X) : ((s (1:X) (T x y))*(T (x*(L (b x (1:X)) z u)) y)) = (L (s (1:X) (T x y)) z u) :=
  (Eq.trans (Eq.symm (Eq.symm (e11770 x y z u))) (e525 (L (s (1:X) (T x y)) z u)))
theorem e11772 [Identities X] (x y z u w : X) : (R (K x y) (K z (T x u)) w) = (K x y) :=
  (e5382 (K x y) (K z (T x u)) w (K x y) (e6306 x y z u (b (b w (1:X)) (1:X))))
theorem e11773 [Identities X] (x y z u : X) : ((x*y)*(K z (T u (y*x)))) = ((K z u)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e11562 z u x y))) (e2557 (x*y) z u))
theorem e11774 [Identities X] (x y z u w : X) : (K x (K y (T z u))) = (K z (K x (T y w))) :=
  (Eq.trans (e10807 x y z u) (Eq.symm (e10830 z x y w)))
theorem e11775 [Identities X] (x y z u w : X) : (K x (T (K y z) u)) = (K y (K z (T x w))) :=
  (Eq.symm (Eq.trans (e11774 y z x w (s u z)) (congrArg (fun j : X => (K x j)) (e3190 y z u))))
theorem e11776 [Identities X] (x y z u w : X) : (K x (T (K y z) u)) = (K x (K z (T y w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11775 x y z u w))) (e7957 y z x w))
theorem e11777 [Identities X] (x y z : X) : (T (T (K x y) z) y) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e1069 x y))) (e63 (K x y) y z)))
theorem e11778 [Identities X] (x y z u : X) : ((K x (T (K y z) u))*(T x z)) = (T (T x z) (T (K y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(T x z))) (e11777 y z u))) (e2564 x (T (K y z) u) z))
theorem e11779 [Identities X] (x y z u w : X) : (T (T x y) (T (K z y) u)) = ((K x (K y (T z w)))*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e11776 x z y u w))) (e11778 x z y u)))
theorem e11780 [Identities X] (x y z u w : X) : (T (T x y) (T (K z y) u)) = (T (T x y) (K y (T z w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11779 x y z u w))) (e2565 x y (T z w)))
theorem e11781 [Identities X] (x y z u : X) : ((K x y)*(T (T y x) (T (K z x) u))) = (T y (T (K z x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e11778 y z x u))) (e9272 x y (T (K z x) u)))
theorem e11782 [Identities X] (x y z u w : X) : (T x (T (K y z) u)) = ((K z x)*(T (T x z) (K z (T y w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z x)*j)) (e11780 x z y u w))) (e11781 z x y u)))
theorem e11783 [Identities X] (x y z : X) : ((K x y)*(T (T y x) (K x z))) = (T y (K x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2565 y x z))) (e9272 x y (K x z)))
theorem e11784 [Identities X] (x y z u w : X) : (T x (T (K y z) u)) = (T x (K z (T y w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11782 x y z u w))) (e11783 z x (T y w)))
theorem e11785 [Identities X] (x y z u : X) : (T x (K y (T z u))) = (T x (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e14 (K z y)))) (e11784 x z y (K z y) u)))
theorem e11786 [Identities X] (x y z u : X) : (T x (K (T y z) u)) = (T x (K y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11785 x u y z)) (e2623 x u (T y z))))
theorem e11787 [Identities X] (x y z : X) : (T x (b (K x y) z)) = (T x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3 (K x y) z))) (e2706 x y (b (K x y) z))))
theorem e11788 [Identities X] (x y z u : X) : (T x (T y (K z u))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e10810 (T x y) y z u)) (e2581 x y (K z u))))
theorem e11789 [Identities X] (x y z u : X) : ((T x (K y z))*(T u x)) = (u*(T x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (K y z))*j)) (e11788 u x y z))) (e23 (T x (K y z)) u))
theorem e11790 [Identities X] (x y z u : X) : (((b (K x y) z)*(K x y))*(T u z)) = (u*(T z (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T u z))) (Eq.symm (e2546 x y z)))) (e11789 z x y u))
theorem e11791 [Identities X] (x y z : X) : (s x (s x (K y z))) = (K y (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e10924 y z x))) (e165 x (K y (T z x))))
theorem e11792 [Identities X] (x y z : X) : ((s x (s x y))*((s x y)*z)) = (y*((b y x)*z)) :=
  (Eq.trans (e7500 x y ((s x y)*z)) (congrArg (fun j : X => (y*j)) (e7721 y x z)))
theorem e11793 [Identities X] (x y z u : X) : ((K x (T y z))*((s z (K x y))*u)) = ((K x y)*((b (K x y) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((s z (K x y))*u))) (e11791 z x y))) (e11792 z (K x y) u))
theorem e11794 [Identities X] (x y z u : X) : ((K x (T y z))*((z*(K y x))*u)) = ((K x y)*((b (K x y) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*(j*u))) (e2795 z x y))) (e11793 x y z u))
theorem e11795 [Identities X] (x y z u : X) : ((K x (T y z))*((z*(K y x))*u)) = ((K x y)*(((K y x)*z)*u)) :=
  (Eq.trans (e11794 x y z u) (congrArg (fun j : X => ((K x y)*(j*u))) (e2524 x y z)))
theorem e11796 [Identities X] (x y z u : X) : (T ((K x y)*(((K y x)*z)*u)) (K x (T y z))) = (((z*(K y x))*u)*(K x (T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K x (T y z)))) (e11795 x y z u))) (e5271 x (T y z) ((z*(K y x))*u)))
theorem e11797 [Identities X] (x y z u : X) : (T ((K x y)*(((K y x)*z)*u)) (K y x)) = (((z*(K y x))*u)*(K x (T y z))) :=
  (Eq.trans (Eq.symm (e11785 ((K x y)*(((K y x)*z)*u)) x y z)) (e11796 x y z u))
theorem e11798 [Identities X] (x y z u : X) : (((x*(K y z))*u)*(K z (T y x))) = ((((K y z)*x)*u)*(K z y)) :=
  (Eq.trans (Eq.symm (e11797 z y x u)) (e7696 z y (((K y z)*x)*u)))
theorem e11799 [Identities X] (x y z u : X) : ((((K x y)*(b (K x y) z))*(T u z))*(K y x)) = ((u*(T z (K x y)))*(K y (T x (b (K x y) z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (T x (b (K x y) z))))) (e11790 x y z u))) (e11798 (b (K x y) z) x y (T u z))))
theorem e11800 [Identities X] (x y z u : X) : ((((K x y)*(b (K x y) z))*(T u z))*(K y x)) = ((u*(T z (K x y)))*(K y (T x z))) :=
  (Eq.trans (e11799 x y z u) (congrArg (fun j : X => ((u*(T z (K x y)))*(K y j))) (e11787 x y z)))
theorem e11801 [Identities X] (x y z u : X) : ((x*(T y (K z u)))*(K u (T z y))) = ((y*(T x y))*(K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(T x y))*(K u z))) (e3 (K z u) y))) (e11800 z u y x)))
theorem e11802 [Identities X] (x y z u : X) : ((x*(T y (K z u)))*(K u (T z y))) = ((x*y)*(K u z)) :=
  (Eq.trans (e11801 x y z u) (congrArg (fun j : X => (j*(K u z))) (e23 y x)))
theorem e11803 [Identities X] (x y z u w : X) : ((x*(T y (K (T z u) w)))*(K w (T (T z y) u))) = ((x*y)*(K w (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T y (K (T z u) w)))*(K w j))) (e63 z u y))) (e11802 x y (T z u) w))
theorem e11804 [Identities X] (x y z u w : X) : ((x*(T y (K z u)))*(K u (T (T z y) w))) = ((x*y)*(K u (T z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K u (T (T z y) w)))) (e11786 y z w u))) (e11803 x y z w u))
theorem e11805 [Identities X] (x y z u : X) : (K (T x y) (T z u)) = (K x (T (T z y) u)) :=
  (Eq.trans (e2562 x y (T z u)) (congrArg (fun j : X => (K x j)) (e63 z u y)))
theorem e11806 [Identities X] (x y z u : X) : (K (T (T x y) z) u) = (K x (T (T u y) z)) :=
  (Eq.trans (e2562 (T x y) z u) (e11805 x y u z))
theorem e11807 [Identities X] (x y z u : X) : (K x (K (y*z) u)) = (K x (K (z*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4746 z y u))) (e10830 x (z*y) u z))
theorem e11808 [Identities X] (x y z u w : X) : (K x (K (y*z) (T u w))) = (K x (K u (z*y))) :=
  (Eq.trans (Eq.symm (e11807 x z y (T u w))) (e10821 x (z*y) u w))
theorem e11809 [Identities X] (x y z u w : X) : (K x (K y (s (K z u) w))) = (K x (K y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11538 x y w z u)) (e7406 x y w (K z u))))
theorem e11810 [Identities X] (x y z u w : X) : (K x (K y (s (K z u) w))) = (K x (K w y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11809 x y z u w))) (e3184 x y w))
theorem e11811 [Identities X] (x y z u : X) : (K x (K y (s z (u*z)))) = (K x (K u y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3179 y z u)))) (e3353 x y u))
theorem e11812 [Identities X] (x y z u w : X) : (K x (K (y*(K z u)) w)) = (K x (K y w)) :=
  (Eq.trans (Eq.symm (e11810 x w z u (y*(K z u)))) (e11811 x w (K z u) y))
theorem e11813 [Identities X] (x y : X) : ((K (x*y) (s x (x*y)))*(L (b y (1:X)) y x)) = (s x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) (s x (x*y)))*j)) (Eq.symm (e38 y x)))) (e8110 (x*y) x))
theorem e11814 [Identities X] (x y : X) : ((K (x*y) (s (1:X) y))*(L (b y (1:X)) y x)) = (s x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b y (1:X)) y x))) (e10576 x y))) (e11813 x y))
theorem e11815 [Identities X] (x y z u : X) : ((K ((x*(T y (K z u)))*(K u (T z y))) (s (1:X) (K u (T z y))))*(L (b (K u (T z y)) (1:X)) (K u (T z y)) (x*(T y (K z u))))) = (s (x*(T y (K z u))) ((x*y)*(K u z))) :=
  (Eq.trans (e11814 (x*(T y (K z u))) (K u (T z y))) (congrArg (fun j : X => (s (x*(T y (K z u))) j)) (e11802 x y z u)))
theorem e11816 [Identities X] (x y z u : X) : ((K ((x*y)*(K z u)) (s (1:X) (K z (T u y))))*(L (b (K z (T u y)) (1:X)) (K z (T u y)) (x*(T y (K u z))))) = (s (x*(T y (K u z))) ((x*y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j (s (1:X) (K z (T u y))))*(L (b (K z (T u y)) (1:X)) (K z (T u y)) (x*(T y (K u z)))))) (e11802 x y u z))) (e11815 x y u z))
theorem e11817 [Identities X] (x y z u : X) : ((K ((x*y)*(K z u)) ((1:X)*(K u (T z y))))*(L (b (K z (T u y)) (1:X)) (K z (T u y)) (x*(T y (K u z))))) = (s (x*(T y (K u z))) ((x*y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K ((x*y)*(K z u)) j)*(L (b (K z (T u y)) (1:X)) (K z (T u y)) (x*(T y (K u z)))))) (e6185 (1:X) z u y))) (e11816 x y z u))
theorem e11818 [Identities X] (x y z u : X) : ((K ((x*y)*(K z u)) (K u (T z y)))*(L (b (K z (T u y)) (1:X)) (K z (T u y)) (x*(T y (K u z))))) = (s (x*(T y (K u z))) ((x*y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K ((x*y)*(K z u)) j)*(L (b (K z (T u y)) (1:X)) (K z (T u y)) (x*(T y (K u z)))))) (e8 (K u (T z y))))) (e11817 x y z u))
theorem e11819 [Identities X] (x y z u : X) : ((K x (K ((y*z)*(K u x)) (T u z)))*(L (b (K u (T x z)) (1:X)) (K u (T x z)) (y*(T z (K x u))))) = (s (y*(T z (K x u))) ((y*z)*(K u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (K u (T x z)) (1:X)) (K u (T x z)) (y*(T z (K x u)))))) (e2620 ((y*z)*(K u x)) x (T u z)))) (e11818 y z u x))
theorem e11820 [Identities X] (x y z u : X) : ((K x (K (y*z) (T u z)))*(L (b (K u (T x z)) (1:X)) (K u (T x z)) (y*(T z (K x u))))) = (s (y*(T z (K x u))) ((y*z)*(K u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (K u (T x z)) (1:X)) (K u (T x z)) (y*(T z (K x u)))))) (e11812 x (y*z) u x (T u z)))) (e11819 x y z u))
theorem e11821 [Identities X] (x y z u : X) : ((K x (K y (z*u)))*(L (b (K y (T x z)) (1:X)) (K y (T x z)) (u*(T z (K x y))))) = (s (u*(T z (K x y))) ((u*z)*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (K y (T x z)) (1:X)) (K y (T x z)) (u*(T z (K x y)))))) (e11808 x u z y z))) (e11820 x u z y))
theorem e11822 [Identities X] (x y z u : X) : ((K x (K y (z*u)))*(L (K x (T y z)) (K y (T x z)) (u*(T z (K x y))))) = (s (u*(T z (K x y))) ((u*z)*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (z*u)))*(L j (K y (T x z)) (u*(T z (K x y)))))) (e6586 y x z))) (e11821 x y z u))
theorem e11823 [Identities X] (x y z u : X) : (s (x*(T y (K z u))) ((x*y)*(K u z))) = ((K z (K u (y*x)))*(K z (T u y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z (K u (y*x)))*j)) (e5206 z u y (T z y) (x*(T y (K z u)))))) (e11822 z u y x)))
theorem e11824 [Identities X] (x y z u : X) : ((K x (K y z))*(K x (T y u))) = (K x (T (T y u) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (T y u)))) (e10821 x z y u))) (e10997 x z (T y u)))
theorem e11825 [Identities X] (x y z u : X) : (s (x*(T y (K z u))) ((x*y)*(K u z))) = (K z (T (T u y) (y*x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11823 x y z u))) (e11824 z u (y*x) y))
theorem e11826 [Identities X] (x y : X) : ((b (s (1:X) (s x y)) y)*(s (1:X) (s x y))) = (x*(s y x)) :=
  (Eq.trans (e6983 (s x y) y) (e4071 x y))
theorem e11827 [Identities X] (x y : X) : (K ((b (s (1:X) x) y)*(s (1:X) x)) x) = (K y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e3223 (b (s (1:X) x) y) x))) (e7772 x y))
theorem e11828 [Identities X] (x y : X) : (K (x*(s y x)) (s x y)) = (K y (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (s x y))) (e11826 x y))) (e11827 (s x y) y))
theorem e11829 [Identities X] (x y : X) : (K (x*(s y x)) (s (1:X) (s y x))) = (K y (s x y)) :=
  (Eq.trans (e3664 (x*(s y x)) y x) (e11828 x y))
theorem e11830 [Identities X] (x y : X) : ((x*(s y x))*(s x (x*(s y x)))) = (x*(K y (s x y))) :=
  (Eq.trans (e10577 x (s y x)) (congrArg (fun j : X => (x*j)) (e11829 x y)))
theorem e11831 [Identities X] (x y : X) : ((x*(s y x))*(s x (x*(s y x)))) = (y*(s x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11830 x y))) (e3194 x y))
theorem e11832 [Identities X] (x y : X) : (K (s x (x*(s y x))) (x*(s y x))) = (b (y*(s x y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e11831 x y))) (e1085 (x*(s y x)) x)))
theorem e11833 [Identities X] (x y : X) : (K (s x (x*(s y x))) (x*(s y x))) = (K (s x y) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11832 x y))) (e1085 y x))
theorem e11834 [Identities X] (x y z : X) : ((b x y)*x) = (y*z) → (K (s y x) x) = z :=
  fun h1 => (e24 y (K (s y x) x) z (Eq.trans (e10355 y x) h1))
theorem e11835 [Identities X] (x y : X) : ((b x (s x y))*x) = ((s x y)*(K (s (1:X) y) x)) :=
  (Eq.trans (e6846 x y) (congrArg (fun j : X => ((s x y)*j)) (Eq.symm (e1140 y x))))
theorem e11836 [Identities X] (x y : X) : (K (s (s x y) x) x) = (K (s (1:X) y) x) :=
  (e11834 x (s x y) (K (s (1:X) y) x) (e11835 x y))
theorem e11837 [Identities X] (x y : X) : (K (s x (x*y)) (x*y)) = (K (s (1:X) y) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s j (x*y)) (x*y))) (e15 x y))) (e11836 (x*y) y))
theorem e11838 [Identities X] (x y : X) : (K (s (1:X) (s x y)) (y*(s x y))) = (K (s y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e11833 y x)) (e11837 y (s x y))))
theorem e11839 [Identities X] (x y : X) : (s x (s x (x*y))) = ((x*y)*(K (s (1:X) y) (x*y))) :=
  (Eq.trans (e4380 x (x*y)) (congrArg (fun j : X => ((x*y)*j)) (e11837 x y)))
theorem e11840 [Identities X] (x y : X) : ((x*(s (x*y) x))*(K (s (1:X) (s (x*y) x)) (x*(s (x*y) x)))) = (s x (s x ((T x y)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (s x j))) (Eq.symm (e1650 x y)))) (e11839 x (s (x*y) x))))
theorem e11841 [Identities X] (x y : X) : ((x*(s (x*y) x))*(K (s x (x*y)) (x*y))) = (s x (s x ((T x y)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s (x*y) x))*j)) (e11838 (x*y) x))) (e11840 x y))
theorem e11842 [Identities X] (x y : X) : (s (T x (s y x)) (b y x)) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y x))) (Eq.symm (e2238 x y)))) (e2631 x y))
theorem e11843 [Identities X] (x y : X) : ((x*(s y x))*(K (s x y) y)) = (s (T x (s y x)) (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s x y) y))) (e11842 x y))) (e4522 (T x (s y x)) y x))
theorem e11844 [Identities X] (x y : X) : ((x*(s (x*y) x))*(K (s x (x*y)) (x*y))) = (s (T x (y*(K x y))) (s x (x*y))) :=
  (Eq.trans (e11843 x (x*y)) (congrArg (fun j : X => (s (T x j) (s x (x*y)))) (e2350 x y)))
theorem e11845 [Identities X] (x y : X) : (s (T x (y*(K x y))) (s x (x*y))) = (s x (s x ((T x y)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11841 x y)) (e11844 x y)))
theorem e11846 [Identities X] (x y : X) : (s (T x y) (s x (x*y))) = (s x (s x ((T x y)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s x (x*y)))) (e4899 x y))) (e11845 x y))
theorem e11847 [Identities X] (x y : X) : (s x (s x ((T x (T y x))*(T y x)))) = (s (T x (T y x)) (s x (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (T y x)) (s x j))) (e23 x y))) (e11846 x (T y x))))
theorem e11848 [Identities X] (x y : X) : (s x (s x ((T x (T y x))*(T y x)))) = (s (T x y) (s x (y*x))) :=
  (Eq.trans (e11847 x y) (congrArg (fun j : X => (s j (s x (y*x)))) (e1744 x y)))
theorem e11849 [Identities X] (x y : X) : (s (T x y) (s x (y*x))) = (s x (s x (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (s x j))) (e1651 x y))) (e11848 x y)))
theorem e11850 [Identities X] (x y : X) : (s (T x y) (R (s (1:X) y) y x)) = (s x (s x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (Eq.symm (e293 y x)))) (e11849 x y))
theorem e11851 [Identities X] (x y z : X) : (T x (s (1:X) (s y z))) = (T x (s z y)) :=
  (Eq.trans (e3199 x (s y z)) (e1752 x y z))
theorem e11852 [Identities X] (x y z : X) : (T x (s (1:X) (s y (z*y)))) = (T x z) :=
  (Eq.trans (e11851 x y (z*y)) (congrArg (fun j : X => (T x j)) (e15 z y)))
theorem e11853 [Identities X] (x y z : X) : (T x (s (1:X) (R (s (1:X) y) y z))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s (1:X) j))) (Eq.symm (e293 y z)))) (e11852 x z y))
theorem e11854 [Identities X] (x y : X) : (K (s (1:X) (b x y)) y) = (K (s x y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s j y) y)) (e165 y x))) (e11836 y (b x y))))
theorem e11855 [Identities X] (x y : X) : (T x (s (1:X) (b y x))) = (s x (K (s y x) x)) :=
  (Eq.trans (e5178 x (s (1:X) (b y x))) (congrArg (fun j : X => (s x j)) (e11854 y x)))
theorem e11856 [Identities X] (x y : X) : (T x (s (1:X) (b y x))) = (T x (s y x)) :=
  (Eq.symm (Eq.trans (e5178 x (s y x)) (Eq.symm (e11855 x y))))
theorem e11857 [Identities X] (x y : X) : (T x (s (s x y) x)) = (T x (s (1:X) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s (1:X) j))) (e97 x y))) (e11856 x (s x y))))
theorem e11858 [Identities X] (x y : X) : ((s x y)*(K x (s (1:X) y))) = (x*(s (s x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e10575 x y))) (e3194 (s x y) x))
theorem e11859 [Identities X] (x y : X) : (s (T x (s (s x y) x)) (b (s x y) x)) = ((s x y)*(K x (s (1:X) y))) :=
  (Eq.symm (Eq.trans (e11858 x y) (Eq.symm (e11842 x (s x y)))))
theorem e11860 [Identities X] (x y : X) : (s (T x (s (1:X) y)) (b (s x y) x)) = ((s x y)*(K x (s (1:X) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s x y) x))) (e11857 x y))) (e11859 x y))
theorem e11861 [Identities X] (x y : X) : ((s x y)*(K x (s (1:X) y))) = (s (T x (s (1:X) y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (s (1:X) y)) j)) (e97 x y))) (e11860 x y)))
theorem e11862 [Identities X] (x y : X) : (s (s (T x (s (1:X) y)) y) (T x (s (1:X) y))) = (s (s x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T x (s (1:X) y)))) (e11861 x y))) (e3055 (s x y) x (s (1:X) y)))
theorem e11863 [Identities X] (x y : X) : (b (x*(K (s y x) x)) y) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e2350 (s y x) x))) (e1388 y x (s y x)))
theorem e11864 [Identities X] (x y : X) : (b (x*(K (s (1:X) y) x)) (s x y)) = (s (s x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (s x y))) (e11836 x y))) (e11863 x (s x y)))
theorem e11865 [Identities X] (x y : X) : (s (s (T x (s (1:X) y)) y) (T x (s (1:X) y))) = (b x (s (T x (s (1:X) y)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (T x (s (1:X) y)) y))) (e2800 x (s (1:X) y)))) (e11864 (T x (s (1:X) y)) y)))
theorem e11866 [Identities X] (x y : X) : (b x (s (T x (s (1:X) y)) y)) = (s (s x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e11862 x y)) (e11865 x y)))
theorem e11867 [Identities X] (x y z : X) : (b x (s (T x y) (R (s (1:X) y) y z))) = (s (s x (R (s (1:X) y) y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (s j (R (s (1:X) y) y z)))) (e11853 x y z))) (e11866 x (R (s (1:X) y) y z)))
theorem e11868 [Identities X] (x y : X) : ((x*y)*(K (s (1:X) y) (x*y))) = (s (T x y) (R (s (1:X) y) y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e11850 x y))) (e11839 x y)))
theorem e11869 [Identities X] (x y : X) : (T x (s (y*(K (s x y) y)) x)) = (T x (s (1:X) (s x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s (1:X) j))) (e11863 y x))) (e11856 x (y*(K (s x y) y)))))
theorem e11870 [Identities X] (x y : X) : (T x (s ((x*y)*(K (s (1:X) y) (x*y))) x)) = (T x (s (1:X) (s x (x*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s ((x*y)*j) x))) (e11837 x y))) (e11869 x (x*y)))
theorem e11871 [Identities X] (x y : X) : (T x (s (1:X) (s x (x*y)))) = (T x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11851 x x (x*y)))) (e2301 x y))
theorem e11872 [Identities X] (x y : X) : (T x (s ((x*y)*(K (s (1:X) y) (x*y))) x)) = (T x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11870 x y))) (e11871 x y))
theorem e11873 [Identities X] (x y : X) : (T x (s (s (T x y) (R (s (1:X) y) y x)) x)) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j x))) (e11868 x y))) (e11872 x y))
theorem e11874 [Identities X] (x y : X) : (b (T x (s y x)) y) = (T (b x y) x) :=
  (Eq.symm (Eq.trans (e9453 x y) (congrArg (fun j : X => (b j y)) (Eq.symm (e2239 x y)))))
theorem e11875 [Identities X] (x y : X) : (T (b x (s (T x y) (R (s (1:X) y) y x))) x) = (b (T x y) (s (T x y) (R (s (1:X) y) y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (T x y) (R (s (1:X) y) y x)))) (e11873 x y))) (e11874 x (s (T x y) (R (s (1:X) y) y x)))))
theorem e11876 [Identities X] (x y : X) : (T (s (s x (R (s (1:X) y) y x)) x) x) = (b (T x y) (s (T x y) (R (s (1:X) y) y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e11867 x y x))) (e11875 x y))
theorem e11877 [Identities X] (x y : X) : (b (T x y) (s (T x y) (R (s (1:X) y) y x))) = (b x (s x (R (s (1:X) y) y x))) :=
  (Eq.trans (Eq.symm (e11876 x y)) (e43 (s x (R (s (1:X) y) y x)) x))
theorem e11878 [Identities X] (x y : X) : (b (T x y) (s x (s x (x*y)))) = (b x (s x (R (s (1:X) y) y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e11850 x y))) (e11877 x y))
theorem e11879 [Identities X] (x y z u : X) : (b (T (x*(T y (K z u))) (K u (T z y))) (s (x*(T y (K z u))) (s (x*(T y (K z u))) ((x*y)*(K u z))))) = (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R (s (1:X) (K u (T z y))) (K u (T z y)) (x*(T y (K z u)))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (x*(T y (K z u))) (K u (T z y))) (s (x*(T y (K z u))) (s (x*(T y (K z u))) j)))) (e11802 x y z u))) (e11878 (x*(T y (K z u))) (K u (T z y))))
theorem e11880 [Identities X] (x y z u : X) : (b (T (x*(T y (K z u))) (K z u)) (s (x*(T y (K z u))) (s (x*(T y (K z u))) ((x*y)*(K u z))))) = (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R (s (1:X) (K u (T z y))) (K u (T z y)) (x*(T y (K z u)))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (x*(T y (K z u))) (s (x*(T y (K z u))) ((x*y)*(K u z)))))) (e11785 (x*(T y (K z u))) u z y))) (e11879 x y z u))
theorem e11881 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R (s (1:X) (K u (T z y))) (K u (T z y)) (x*(T y (K z u)))))) = (b (T (x*(T y (K z u))) (K z u)) (s (x*(T y (K z u))) (K z (T (T u y) (y*x))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (x*(T y (K z u))) (K z u)) (s (x*(T y (K z u))) j))) (e11825 x y z u))) (e11880 x y z u)))
theorem e11882 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R (s (1:X) (K u (T z y))) (K u (T z y)) (x*(T y (K z u)))))) = (b (T (x*(T y (K z u))) (K z u)) ((x*(T y (K z u)))*(K (T (T u y) (y*x)) z))) :=
  (Eq.trans (e11881 x y z u) (congrArg (fun j : X => (b (T (x*(T y (K z u))) (K z u)) j)) (e2795 (x*(T y (K z u))) z (T (T u y) (y*x)))))
theorem e11883 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R (s (1:X) (K u (T z y))) (K u (T z y)) (x*(T y (K z u)))))) = (b (T (x*(T y (K z u))) (K z u)) ((x*(T y (K z u)))*(K u (T (T z y) (y*x))))) :=
  (Eq.trans (e11882 x y z u) (congrArg (fun j : X => (b (T (x*(T y (K z u))) (K z u)) ((x*(T y (K z u)))*j))) (e11806 u y (y*x) z)))
theorem e11884 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R (s (1:X) (K u (T z y))) (K u (T z y)) (x*(T y (K z u)))))) = (b (T (x*(T y (K z u))) (K z u)) ((x*y)*(K u (T z (y*x))))) :=
  (Eq.trans (e11883 x y z u) (congrArg (fun j : X => (b (T (x*(T y (K z u))) (K z u)) j)) (e11804 x y z u (y*x))))
theorem e11885 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R (s (1:X) (K u (T z y))) (K u (T z y)) (x*(T y (K z u)))))) = (b (T (x*(T y (K z u))) (K z u)) ((K u z)*(x*y))) :=
  (Eq.trans (e11884 x y z u) (congrArg (fun j : X => (b (T (x*(T y (K z u))) (K z u)) j)) (e11773 x y u z)))
theorem e11886 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R ((1:X)*(K z (T u y))) (K u (T z y)) (x*(T y (K z u)))))) = (b (T (x*(T y (K z u))) (K z u)) ((K u z)*(x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R j (K u (T z y)) (x*(T y (K z u))))))) (e6185 (1:X) u z y))) (e11885 x y z u))
theorem e11887 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R (K z (T u y)) (K u (T z y)) (x*(T y (K z u)))))) = (b (T (x*(T y (K z u))) (K z u)) ((K u z)*(x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(T y (K z u))) (s (x*(T y (K z u))) (R j (K u (T z y)) (x*(T y (K z u))))))) (e8 (K z (T u y))))) (e11886 x y z u))
theorem e11888 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) (s (x*(T y (K z u))) (K z (T u y)))) = (b (T (x*(T y (K z u))) (K z u)) ((K u z)*(x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(T y (K z u))) (s (x*(T y (K z u))) j))) (e11772 z (T u y) u y (x*(T y (K z u)))))) (e11887 x y z u))
theorem e11889 [Identities X] (x y z u : X) : (b (x*(T y (K z u))) ((x*(T y (K z u)))*(K u (T z y)))) = (b (T (x*(T y (K z u))) (K z u)) ((K u z)*(x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(T y (K z u))) j)) (e6185 (x*(T y (K z u))) z u y))) (e11888 x y z u))
theorem e11890 [Identities X] (x y z u : X) : (b (T (x*(T y (K z u))) (K z u)) ((K u z)*(x*y))) = (K u (T z y)) :=
  (Eq.trans (Eq.symm (e11889 x y z u)) (e9 (x*(T y (K z u))) (K u (T z y))))
theorem e11891 [Identities X] (x y z u w : X) : (b (T (L (s (1:X) (T x (K y z))) u w) (K y z)) ((K z y)*((s (1:X) (T x (K y z)))*(x*(L (b x (1:X)) u w))))) = (K z (T y (x*(L (b x (1:X)) u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j (K y z)) ((K z y)*((s (1:X) (T x (K y z)))*(x*(L (b x (1:X)) u w)))))) (e11771 x (K y z) u w))) (e11890 (s (1:X) (T x (K y z))) (x*(L (b x (1:X)) u w)) y z))
theorem e11892 [Identities X] (x y z u w : X) : (b (T (L (T (s (1:X) x) (K y z)) u w) (K y z)) ((K z y)*((s (1:X) (T x (K y z)))*(x*(L (b x (1:X)) u w))))) = (K z (T y (x*(L (b x (1:X)) u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (L j u w) (K y z)) ((K z y)*((s (1:X) (T x (K y z)))*(x*(L (b x (1:X)) u w)))))) (e11743 x y z))) (e11891 x y z u w))
theorem e11893 [Identities X] (x y z u w : X) : (b (T (T (L (s (1:X) x) y z) (K u w)) (K u w)) ((K w u)*((s (1:X) (T x (K u w)))*(x*(L (b x (1:X)) y z))))) = (K w (T u (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j (K u w)) ((K w u)*((s (1:X) (T x (K u w)))*(x*(L (b x (1:X)) y z)))))) (e41 (s (1:X) x) (K u w) y z))) (e11892 x u w y z))
theorem e11894 [Identities X] (x y z u w : X) : (b (L (s (1:X) x) y z) ((K u w)*((s (1:X) (T x (K w u)))*(x*(L (b x (1:X)) y z))))) = (K u (T w (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K u w)*((s (1:X) (T x (K w u)))*(x*(L (b x (1:X)) y z)))))) (e6146 (L (s (1:X) x) y z) w u))) (e11893 x y z w u))
theorem e11895 [Identities X] (x y z u w : X) : (b (L (s (1:X) x) y z) ((K u w)*((T (s (1:X) x) (K w u))*(x*(L (b x (1:X)) y z))))) = (K u (T w (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (s (1:X) x) y z) ((K u w)*(j*(x*(L (b x (1:X)) y z)))))) (e11743 x w u))) (e11894 x y z u w))
theorem e11896 [Identities X] (x y z u w : X) : (b (L (s (1:X) x) y z) ((K u w)*((s (1:X) x)*((T x (K w u))*(L (b x (1:X)) y z))))) = (K u (T w (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (s (1:X) x) y z) ((K u w)*j))) (e11768 x w u (L (b x (1:X)) y z)))) (e11895 x y z u w))
theorem e11897 [Identities X] (x y z u w : X) : (b (L (s (1:X) x) y z) ((K u w)*((L (s (1:X) x) y z)*(K x (K w u))))) = (K u (T w (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (s (1:X) x) y z) ((K u w)*j))) (e11740 x (K w u) y z))) (e11896 x y z u w))
theorem e11898 [Identities X] (x y z u w : X) : (b (L (s (1:X) x) y z) (u*(b (T (T u w) (K x w)) (L (s (1:X) x) y z)))) = (K w (T u (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (s (1:X) x) y z) j)) (e11731 w u (L (s (1:X) x) y z) x w))) (e11897 x y z w u))
theorem e11899 [Identities X] (x y z u w : X) : (b (L (s (1:X) x) y z) (u*(b (T u (T w x)) (L (s (1:X) x) y z)))) = (K w (T u (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (s (1:X) x) y z) (u*(b j (L (s (1:X) x) y z))))) (e4747 u w x))) (e11898 x y z u w))
theorem e11900 [Identities X] (x y z u w : X) : (b (L (s (1:X) x) y z) ((K (T u x) w)*(L (s (1:X) x) y z))) = (K u (T w (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (s (1:X) x) y z) j)) (e2523 w (T u x) (L (s (1:X) x) y z)))) (e11899 x y z w u))
theorem e11901 [Identities X] (x y z u w : X) : (b (L (s (1:X) x) y z) ((K u (T w x))*(L (s (1:X) x) y z))) = (K u (T w (x*(L (b x (1:X)) y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (s (1:X) x) y z) (j*(L (s (1:X) x) y z)))) (e2562 u x w))) (e11900 x y z u w))
theorem e11902 [Identities X] (x y z u w : X) : (K x (T y (z*(L (b z (1:X)) u w)))) = (T (K x (T y z)) (L (s (1:X) z) u w)) :=
  (Eq.symm (Eq.trans (e13 (K x (T y z)) (L (s (1:X) z) u w)) (e11901 z u w x y)))
theorem e11903 [Identities X] (x y z u w : X) : (K x (T (T y z) (L (s (1:X) z) u w))) = (K x (T y (z*(L (b z (1:X)) u w)))) :=
  (Eq.trans (e2558 x (T y z) (L (s (1:X) z) u w)) (Eq.symm (e11902 x y z u w)))
theorem e11904 [Identities X] (x y z u : X) : (L (K x (s (1:X) y)) z u) = (K x (s (1:X) (L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e308 y z u))) (e2964 x (s (1:X) y) z u)))
theorem e11905 [Identities X] (x y z u w : X) : (K x (K (s (1:X) y) (L z u w))) = (K x (K z (s (1:X) (L y u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11904 z y u w))) (e4875 x z (s (1:X) y) u w)))
theorem e11906 [Identities X] (x y z u w : X) : ((K x y)*(K x (K (s (1:X) z) (L y u w)))) = (T (K x y) (s (1:X) (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e11905 x z y u w)))) (e2584 x y (s (1:X) (L z u w))))
theorem e11907 [Identities X] (x y z u w : X) : ((K x y)*(K x (K z (L y u w)))) = (T (K x y) (L z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e4876 x y z u w))) (e2584 x y (L z u w)))
theorem e11908 [Identities X] (x y z u w : X) : (T (K x y) (L (s (1:X) z) u w)) = (T (K x y) (s (1:X) (L z u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11906 x y z u w)) (e11907 x y (s (1:X) z) u w)))
theorem e11909 [Identities X] (x y z u w : X) : (K x (T y (L (s (1:X) z) u w))) = (T (K x y) (s (1:X) (L z u w))) :=
  (Eq.trans (e2558 x y (L (s (1:X) z) u w)) (e11908 x y z u w))
theorem e11910 [Identities X] (x y z u w : X) : (K x (T y (L (s (1:X) z) u w))) = (K x (T y (s (1:X) (L z u w)))) :=
  (Eq.symm (Eq.trans (e2558 x y (s (1:X) (L z u w))) (Eq.symm (e11909 x y z u w))))
theorem e11911 [Identities X] (x y z u w : X) : (K x (T y (L (s (1:X) z) u w))) = (K x (T y (L z u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11910 x y z u w))) (e11018 x y (L z u w)))
theorem e11912 [Identities X] (x y z u w : X) : (K x (T y (z*(L (b z (1:X)) u w)))) = (K x (T (T y z) (L z u w))) :=
  (Eq.trans (Eq.symm (e11903 x y z u w)) (e11911 x (T y z) z u w))
theorem e11913 [Identities X] (x y z u w : X) : (K x (T (T y (s (1:X) z)) (L (s (1:X) z) u w))) = (K x (T y (s (L z u w) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e186 z u w))) (e11912 x y (s (1:X) z) u w)))
theorem e11914 [Identities X] (x y z u w : X) : (a x y (K z (K u (x*w)))) = (a z y (K u (K x w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a z y j)) (e4555 u x w))) (e11715 z y u x (x*w))))
theorem e11915 [Identities X] (x y z u : X) : ((K x (T y z))*(K y (K x u))) = (K x (T (T y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*j)) (e10807 x u y z))) (e4216 x (T y z) u))
theorem e11916 [Identities X] (x y z u w v5 : X) : ((K x (T y z))*(K u (K y (L x w v5)))) = (K x (T (T y z) (L u w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*j)) (e5097 y x u w v5))) (e11915 x y z (L u w v5)))
theorem e11917 [Identities X] (x y z : X) : (s (x*(K y z)) x) = (T (K y z) x) :=
  (Eq.trans (e2350 x (K y z)) (e2591 y z x))
theorem e11918 [Identities X] (x y z u : X) : ((s (x*y) x)*(L (K y x) z u)) = (y*(a y z (K u x))) :=
  (Eq.trans (e10195 x y z u) (congrArg (fun j : X => (y*j)) (e9066 u z x y)))
theorem e11919 [Identities X] (x y z u w : X) : ((T (K x y) z)*(L (K (K x y) z) u w)) = ((K x y)*(a (K x y) u (K w z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (K (K x y) z) u w))) (e11917 z x y))) (e11918 z (K x y) u w))
theorem e11920 [Identities X] (x y z u w : X) : ((K x (T y z))*(L (K (K x y) (x*z)) u w)) = ((K x y)*(a (K x y) u (K w (x*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (K (K x y) (x*z)) u w))) (e7640 x y z))) (e11919 x y (x*z) u w))
theorem e11921 [Identities X] (x y z u w : X) : ((K x (T y z))*(L (K x (K y (x*z))) u w)) = ((K x y)*(a (K x y) u (K w (x*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*(L j u w))) (e2589 x y (x*z)))) (e11920 x y z u w))
theorem e11922 [Identities X] (x y z u w : X) : ((K x (T y z))*(L (K x (K z y)) u w)) = ((K x y)*(a (K x y) u (K w (x*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*(L j u w))) (e4558 x y z))) (e11921 x y z u w))
theorem e11923 [Identities X] (x y z u w : X) : ((K x (T y z))*(K z (K y (L x u w)))) = ((K x y)*(a (K x y) u (K w (x*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*j)) (e4872 x z y u w))) (e11922 x y z u w))
theorem e11924 [Identities X] (x y z u w : X) : (K x (T (T y z) (L z u w))) = ((K x y)*(a (K x y) u (K w (x*z)))) :=
  (Eq.trans (Eq.symm (e11916 x y z z u w)) (e11923 x y z u w))
theorem e11925 [Identities X] (x y z u w : X) : (K x (T (T y z) (L z u w))) = ((K x y)*(a x u (K (K w (x*z)) y))) :=
  (Eq.trans (e11924 x y z u w) (congrArg (fun j : X => ((K x y)*j)) (e9065 x y u (K w (x*z)))))
theorem e11926 [Identities X] (x y z u w : X) : (K x (T (T y z) (L z u w))) = ((K x y)*(a x u (K y (K w (x*z))))) :=
  (Eq.trans (e11925 x y z u w) (congrArg (fun j : X => ((K x y)*(a x u j))) (e3652 w (x*z) y)))
theorem e11927 [Identities X] (x y z u w : X) : (K x (T (T y z) (L z u w))) = ((K x y)*(a y u (K w (K x z)))) :=
  (Eq.trans (e11926 x y z u w) (congrArg (fun j : X => ((K x y)*j)) (e11914 x u y w z)))
theorem e11928 [Identities X] (x y z u w : X) : (K x (T (T y z) (L z u w))) = ((K x y)*(a y u (K x (K z w)))) :=
  (Eq.trans (e11927 x y z u w) (congrArg (fun j : X => ((K x y)*(a y u j))) (Eq.symm (e2590 x z w))))
theorem e11929 [Identities X] (x y z u w : X) : (K x (T (T y z) (L z u w))) = (L (K x y) u (K z w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11928 x y z u w))) (e11181 x y u (K z w)))
theorem e11930 [Identities X] (x y z u w : X) : (K x (T (T y z) (L z u w))) = (K x (L y u (K z w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11929 x y z u w))) (e3793 x y u (K z w)))
theorem e11931 [Identities X] (x y z u w : X) : (K x (T y (s (L z u w) z))) = (K x (L y u (K (s (1:X) z) w))) :=
  (Eq.trans (Eq.symm (e11913 x y z u w)) (e11930 x y (s (1:X) z) u w))
theorem e11932 [Identities X] (x y z u : X) : ((K x y)*(K y (L x z u))) = (a u (z*x) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2490 y x z u))) (e3071 x y (z*x) u))
theorem e11933 [Identities X] (x y z u w : X) : ((K x y)*(K y (T x (s (L z u w) z)))) = (a (K (s (1:X) z) w) (u*x) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e11931 y x z u w)))) (e11932 x y u (K (s (1:X) z) w)))
theorem e11934 [Identities X] (x y z u w : X) : (K x (K y (s (L z u w) z))) = (a (K (s (1:X) z) w) (u*x) (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11933 x y z u w)) (e2670 x y (s (L z u w) z))))
theorem e11935 [Identities X] (x y z u w v5 : X) : ((a (K (s (1:X) x) y) (z*u) (K u w))*v5) = (v5*(K u (K w (s (L x z y) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (e11934 u w x z y))) (e10988 u w (s (L x z y) x) v5))
theorem e11936 [Identities X] (x y z u w v5 : X) : ((a (s (1:X) x) (y*z) (K (K z u) w))*v5) = (v5*(K z (K u (s (L x y w) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (e9065 (s (1:X) x) w (y*z) (K z u)))) (e11935 x w y z u v5))
theorem e11937 [Identities X] (x y z u w v5 : X) : ((a (s (1:X) x) (y*z) (K z (K u w)))*v5) = (v5*(K z (K u (s (L x y w) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (s (1:X) x) (y*z) j)*v5)) (e2589 z u w))) (e11936 x y z u w v5))
theorem e11938 [Identities X] (x y z u w v5 : X) : ((a (s (1:X) x) y (K z (K u w)))*v5) = (v5*(K z (K u (s (L x y w) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (e11717 (s (1:X) x) y z (K u w)))) (e11937 x y z u w v5))
theorem e11939 [Identities X] (x y z u w v5 : X) : (x*(K y (K z (s (L u w v5) u)))) = ((a z w (K y (K u v5)))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e11716 u w y z v5))) (e11938 u w y z v5 x)))
theorem e11940 [Identities X] (x y z u w : X) : (K x (K y (s z (L z u w)))) = (a y u (K x (K z w))) :=
  (e11714 (1:X) x y (L z u w) z (a y u (K x (K z w))) (e11939 (1:X) x y z u w))
theorem e11941 [Identities X] (x y z u w v5 v6 : X) : (K x (K (s y (L y z u)) (L w v5 v6))) = (L (a x z (K w (K y u))) v5 v6) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j v5 v6)) (e11940 w x y z u))) (e4872 w x (s y (L y z u)) v5 v6)))
theorem e11942 [Identities X] (x y z u w v5 v6 : X) : (K x (K (L y z u) (s w (L w v5 v6)))) = (L (a x v5 (K y (K w v6))) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (e11941 x w v5 v6 y z u)) (e3184 x (s w (L w v5 v6)) (L y z u))))
theorem e11943 [Identities X] (x y z u w v5 v6 : X) : (a (L x y z) u (K w (K v5 v6))) = (L (a w u (K x (K v5 v6))) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11942 w x y z v5 u v6)) (e11940 w (L x y z) v5 u v6)))
theorem e11944 [Identities X] (x y z : X) : (L (s x (L x y z)) (L x y z) (z*y)) = (b (z*(y*x)) ((z*y)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L x y z) (z*y))) (Eq.symm (e5824 x y z)))) (e3506 x y z x))
theorem e11945 [Identities X] (x y z : X) : (a x y z) = (L (s z (L z y x)) (L z y x) (x*y)) :=
  (Eq.trans (e267 x y z) (Eq.symm (e11944 z y x)))
theorem e11946 [Identities X] (x y z u w : X) : (K x (K (s y (L y z u)) (L w y (u*z)))) = (K x (K w (a u z y))) :=
  (Eq.trans (e10825 x y (L y z u) w (u*z)) (congrArg (fun j : X => (K x (K w j))) (Eq.symm (e11945 u z y))))
theorem e11947 [Identities X] (x y z u w : X) : (L (a x y (K z (K u w))) u (w*y)) = (K x (K z (a w y u))) :=
  (Eq.trans (Eq.symm (e11941 x u y w z u (w*y))) (e11946 x u y w z))
theorem e11948 [Identities X] (x y z u w : X) : (L (a x y (K z (K u w))) z (u*y)) = (K x (K w (a u y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x y j) z (u*y))) (Eq.symm (e2590 z u w)))) (e11947 x y w z u))
theorem e11949 [Identities X] (x y z u w : X) : (a (L x x (y*z)) z (K u (K y w))) = (K u (K w (a y z x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11943 x x (y*z) z u y w))) (e11948 u z x y w))
theorem e11950 [Identities X] (x y z u : X) : (K x (K y (L z z u))) = (K x (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2440 z y u))) (e4875 x z y z u)))
theorem e11951 [Identities X] (x y z u w v5 : X) : (L (a x y (K z (K u w))) z v5) = (K x (K z (s u (L u y w)))) :=
  (Eq.trans (Eq.symm (e11941 x u y w z z v5)) (e11950 x (s u (L u y w)) z v5))
theorem e11952 [Identities X] (x y z u w v5 : X) : (K x (K y (s z (L z u w)))) = (a (L y y v5) u (K x (K z w))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e11943 y y v5 u x z w))) (e11951 x u y z w v5)))
theorem e11953 [Identities X] (x y z u w v5 : X) : (a (L x x y) z (K u (K w v5))) = (a x z (K u (K w v5))) :=
  (Eq.trans (Eq.symm (e11952 u x w z v5 y)) (e11940 u x w z v5))
theorem e11954 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (K z (K w (a u y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11949 x u y z w)) (e11953 x (u*y) y z u w)))
theorem e11955 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (a w y (K x (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2589 z u w))) (e9066 x y (K z u) w))
theorem e11956 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (K u (K x (a w y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11954 z y u w x)) (e11955 z y u w x)))
theorem e11957 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (a u y (K x (K w z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2588 w z u))) (e9066 x y (K w z) u))
theorem e11958 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (K x (K z (a u y w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11956 z y w x u)) (e11957 z y w x u)))
theorem e11959 [Identities X] (x y z u : X) : (K x (s (K y z) u)) = (K x (b u (K y z))) :=
  (Eq.trans (Eq.symm (e11087 x (s (K y z) u) y z)) (e5032 x (K y z) u))
theorem e11960 [Identities X] (x y z u : X) : (K x (R (b y z) y u)) = (K x (b (u*y) (u*z))) :=
  (Eq.trans (e10250 x (b y z) y u) (congrArg (fun j : X => (K x j)) (e209 y z u)))
theorem e11961 [Identities X] (x y z u : X) : (K x (T (s y (z*u)) z)) = (K x (b (u*z) (u*(s y u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1187 z y u))) (e11960 x z (s y u) u))
theorem e11962 [Identities X] (x y z : X) : (K x (T (s (1:X) (y*z)) y)) = (K x (b (z*y) (K z (s (1:X) z)))) :=
  (Eq.trans (e11961 x (1:X) y z) (congrArg (fun j : X => (K x (b (z*y) j))) (Eq.symm (e141 z))))
theorem e11963 [Identities X] (x y z : X) : (K x (T (s (1:X) (y*z)) y)) = (K x (s (K z (s (1:X) z)) (z*y))) :=
  (Eq.trans (e11962 x y z) (Eq.symm (e11959 x z (s (1:X) z) (z*y))))
theorem e11964 [Identities X] (x y z : X) : (K x (T (s (1:X) (y*z)) y)) = (K x (s (1:X) (z*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11963 x y z))) (e10820 x z (z*y)))
theorem e11965 [Identities X] (x y z : X) : (K x (T (s (1:X) y) z)) = (K x (s z (z*y))) :=
  (Eq.trans (e10123 x y z) (e11178 x y z))
theorem e11966 [Identities X] (x y z : X) : (K x (s y (y*(y*z)))) = (K x (s (1:X) (z*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11964 x y z)) (e11965 x (y*z) y)))
theorem e11967 [Identities X] (x y z : X) : (K (x*(s (1:X) y)) z) = (s z (T z (s x y))) :=
  (Eq.trans (e3296 (x*(s (1:X) y)) z) (congrArg (fun j : X => (s z j)) (e11559 z x y)))
theorem e11968 [Identities X] (x y z : X) : (K (x*(s (1:X) y)) z) = (K (s x y) z) :=
  (Eq.symm (Eq.trans (e3296 (s x y) z) (Eq.symm (e11967 x y z))))
theorem e11969 [Identities X] (x y z : X) : (K (s x (s (1:X) y)) z) = (K (x*y) z) :=
  (Eq.trans (Eq.symm (e11968 x (s (1:X) y) z)) (e11385 x y z))
theorem e11970 [Identities X] (x y : X) : (s (T x y) (s (1:X) y)) = (x*(s (s x (s (1:X) y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x j) (s (1:X) y))) (e97 (1:X) y))) (e2629 x (s (1:X) y)))
theorem e11971 [Identities X] (x y z u w : X) : (K x (K y (s z (s u w)))) = (K x (K y (s z (b w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e4522 z w u))) (e11539 x y (s z (b w u)) (s u w) w))
theorem e11972 [Identities X] (x y z u w v5 v6 : X) : (L (K x (K y (s z (s u w)))) v5 v6) = (K y (K (s z (b w u)) (L x v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j v5 v6)) (Eq.symm (e11971 x y z u w)))) (e4872 x y (s z (b w u)) v5 v6))
theorem e11973 [Identities X] (x y z u w v5 v6 : X) : (L (K x (K y ((s z u)*w))) v5 v6) = (K y (K (s w (b z u)) (L x v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j v5 v6)) (e11665 x y w u z))) (e11972 x y w u z v5 v6))
theorem e11974 [Identities X] (x y z u w v5 v6 : X) : (K x (K (s y (b z u)) (L w v5 v6))) = (K x (K ((s z u)*y) (L w v5 v6))) :=
  (Eq.trans (Eq.symm (e11973 w x z u y v5 v6)) (e4872 w x ((s z u)*y) v5 v6))
theorem e11975 [Identities X] (x y z u w : X) : (K x (K (s (T y z) u) w)) = (K x (K (s y u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K j w))) (e2035 y u z))) (e11812 x (s y u) (b z (s z (b (s y u) (s (1:X) u)))) z w))
theorem e11976 [Identities X] (x y z u w : X) : (K x (K (s x y) (L z u w))) = (K x (K z (L y u w))) :=
  (Eq.trans (e10804 x y (L z u w)) (e4876 x y z u w))
theorem e11977 [Identities X] (x y z u w : X) : (K x (K (b y (b z u)) (L w y z))) = (K x (K (s x w) (b (z*y) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (s x w) j))) (e212 y z u))) (e11976 x w (b y (b z u)) y z)))
theorem e11978 [Identities X] (x y z u w : X) : (K x (K (b y (b z u)) (L w y z))) = (K x (K (s x w) (s u (z*y)))) :=
  (Eq.trans (e11977 x y z u w) (Eq.symm (e10823 x (s x w) u (z*y))))
theorem e11979 [Identities X] (x y z u w : X) : (K x (K (b y (b z u)) (L w y z))) = (K x (K w (s u (z*y)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11978 x y z u w))) (e10804 x w (s u (z*y))))
theorem e11980 [Identities X] (x y z u w : X) : (K x (K (s (b y z) u) (L w u y))) = (K x (K w (s z (y*u)))) :=
  (Eq.trans (e10831 x (b y z) u (L w u y)) (e11979 x u y z w))
theorem e11981 [Identities X] (x y z u w : X) : (K x (K (s (T y z) u) (L w u z))) = (K x (K w (s (y*z) (z*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (s j u) (L w u z)))) (Eq.symm (e13 y z)))) (e11980 x z (y*z) u w))
theorem e11982 [Identities X] (x y z u w : X) : (K x (K (s y z) (L u z w))) = (K x (K u (s (y*w) (w*z)))) :=
  (Eq.trans (Eq.symm (e11975 x y w z (L u z w))) (e11981 x y w z u))
theorem e11983 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (a z y (K x (K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e3652 u w z))) (e9066 x y (K u w) z))
theorem e11984 [Identities X] (x y z u w : X) : ((K x y)*(a x z (K y (K u w)))) = (L (K x y) z (K u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e11983 y z x u w))) (e11181 x y z (K u w)))
theorem e11985 [Identities X] (x y z u w : X) : ((K x y)*(a x z (K y (K u w)))) = (K x (L y z (K u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11984 x y z u w))) (e3793 x y z (K u w)))
theorem e11986 [Identities X] (x y z u w : X) : ((K x y)*(a x z (K y (K u w)))) = (L (K x y) (y*z) (K u w)) :=
  (Eq.symm (Eq.trans (e2771 x y z (K u w)) (Eq.symm (e11985 x y z u w))))
theorem e11987 [Identities X] (x y z u w : X) : (a x (y*z) (K y (K u w))) = (a x z (K y (K u w))) :=
  (Eq.symm (e2 (K x y) (a x (y*z) (K y (K u w))) (L (K x y) (y*z) (K u w)) (a x z (K y (K u w))) (e11984 x y (y*z) u w) (e11986 x y z u w)))
theorem e11988 [Identities X] (x y z u w : X) : (a x (b y z) (K y (K u w))) = (a x z (K y (K u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K y (K u w)))) (e3 y z))) (e11987 x y (b y z) u w)))
theorem e11989 [Identities X] (x y z u : X) : ((L (K x y) z u)*(K y x)) = (a y z (K x u)) :=
  (Eq.trans (e3676 x y z u) (Eq.symm (e9066 y z x u)))
theorem e11990 [Identities X] (x y z u : X) : ((a x y (K z u))*(K z x)) = (L (K z x) y u) :=
  (e2501 (L (K z x) y u) x z (a x y (K z u)) (e11989 z x y u))
theorem e11991 [Identities X] (x y z u : X) : ((a x y (K z u))*(K x u)) = (L (K x u) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x u))) (Eq.symm (e9066 x y z u)))) (e11990 u y x z))
theorem e11992 [Identities X] (x y z u w : X) : ((a x y (K z (K u w)))*(K x (K u w))) = (K u (K w (L x y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11991 x y z (K u w)))) (e4872 x u w y z))
theorem e11993 [Identities X] (x y z u w : X) : (K x (K y (b z (u*((b u z)*w))))) = ((a w (b u z) (K u (K x y)))*(K w (K x y))) :=
  (Eq.symm (Eq.trans (e11992 w (b u z) u x y) (congrArg (fun j : X => (K x (K y j))) (Eq.symm (e1253 z u w)))))
theorem e11994 [Identities X] (x y z u w : X) : (K x (K y (b z (u*((b u z)*w))))) = ((a w z (K u (K x y)))*(K w (K x y))) :=
  (Eq.trans (e11993 x y z u w) (congrArg (fun j : X => (j*(K w (K x y)))) (e11988 w u z x y)))
theorem e11995 [Identities X] (x y z u w : X) : (K x (K y (b z (u*((b u z)*w))))) = (K x (K y (L w z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11994 x y z u w))) (e11992 w z u x y))
theorem e11996 [Identities X] (x y z u w : X) : (K x (K y (L z (b u w) u))) = (K x (K y (L z w u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e1253 w u z))) (e11995 x y w u z))
theorem e11997 [Identities X] (x y z u w : X) : (K x (K (s y (b z u)) (L w u z))) = (K x (K w (s (y*z) (z*(b z u))))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11982 x y (b z u) w z)) (e11996 x (s y (b z u)) w z u)))
theorem e11998 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w z y))) = (K x (K w (s (u*y) (y*(b y z))))) :=
  (Eq.trans (Eq.symm (e11974 x u y z w z y)) (e11997 x u y z w))
theorem e11999 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w z y))) = (K x (K w (s (u*y) z))) :=
  (Eq.trans (e11998 x y z u w) (congrArg (fun j : X => (K x (K w (s (u*y) j)))) (e3 y z)))
theorem e12000 [Identities X] (x y z u w : X) : (K x (K y (s z (u*w)))) = (K x (K y (s z (w*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e6913 z w u))) (e11539 x y (s z (w*u)) w u))
theorem e12001 [Identities X] (x y z u w : X) : (K x (K y (s (z*u) w))) = (K x (K y (s w (u*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12000 x y w z u)) (e7406 x y w (z*u))))
theorem e12002 [Identities X] (x y z u w : X) : (K x (K y (s (z*u) w))) = (K x (K y (s (u*z) w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12001 x y z u w))) (e7406 x y w (u*z)))
theorem e12003 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w z y))) = (K x (K w (s (y*u) z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11999 x y z u w))) (e12002 x w u y z))
theorem e12004 [Identities X] (x y z u w v5 v6 : X) : (K x (K ((s (s y z) y)*u) (L w v5 v6))) = (K x (K (s u z) (L w v5 v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (s u j) (L w v5 v6)))) (e97 y z))) (e11974 x u (s y z) y w v5 v6)))
theorem e12005 [Identities X] (x y z u w v5 v6 : X) : (K x (K (y*(s (s z u) z)) (L w v5 v6))) = (K x (K (s y u) (L w v5 v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12004 x z u y w v5 v6)) (e11807 x (s (s z u) z) y (L w v5 v6))))
theorem e12006 [Identities X] (x y z u w v5 : X) : (K x (K (s (s y z) u) (L w z y))) = (K x (K w (s (y*(s (s v5 u) v5)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12003 x y z (s (s v5 u) v5) w)) (e12005 x (s y z) v5 u w z y)))
theorem e12007 [Identities X] (x y z u w : X) : (K x (K (s (s y z) (s (1:X) u)) (L w z y))) = (K x (K w (s (s (T y u) (s (1:X) u)) z))) :=
  (Eq.trans (e12006 x y z (s (1:X) u) w y) (congrArg (fun j : X => (K x (K w (s j z)))) (Eq.symm (e11970 y u))))
theorem e12008 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w z y))) = (K x (K w (s (s (T y u) (s (1:X) u)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11969 (s y z) u (L w z y)))) (e12007 x y z u w))
theorem e12009 [Identities X] (x y z u w : X) : (K x (K y (s (s (T z u) (s (1:X) u)) w))) = (K x (K y (s (z*u) w))) :=
  (Eq.trans (Eq.symm (e12008 x z w u y)) (e12003 x z w u y))
theorem e12010 [Identities X] (x y z u w : X) : (K x (K y (s (s z u) w))) = (K x (K y ((s u z)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11665 x y w z u)) (e7406 x y w (s z u))))
theorem e12011 [Identities X] (x y z u w : X) : (K x (K y ((s (s (1:X) z) (T u z))*w))) = (K x (K y (s (u*z) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12009 x y u z w)) (e12010 x y (T u z) (s (1:X) z) w)))
theorem e12012 [Identities X] (x y z u w v5 : X) : (K x (K y ((z*(K u w))*v5))) = (K x (K y (z*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e3026 z u w v5))) (e11539 x y ((z*(K u w))*v5) w (b ((s z u)*v5) (z*v5)))))
theorem e12013 [Identities X] (x y z u w v5 : X) : (K x (K y ((z*(K u w))*v5))) = (K x (K y (v5*z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12012 x y z u w v5))) (e10846 x y z v5))
theorem e12014 [Identities X] (x y z u w v5 : X) : (K x (K y ((s z (T u w))*v5))) = (K x (K y (v5*(s z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (j*v5)))) (e5349 z u w))) (e12013 x y (s z u) w u v5))
theorem e12015 [Identities X] (x y z u w : X) : (K x (K y (z*(s (s (1:X) u) w)))) = (K x (K y (s (w*u) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12011 x y u w z)) (e12014 x y (s (1:X) u) w u z)))
theorem e12016 [Identities X] (x y z u w v5 : X) : (K x (K y ((s (T z u) w)*v5))) = (K x (K y ((s z w)*v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (j*v5)))) (e2035 z w u))) (e12012 x y (s z w) (b u (s u (b (s z w) (s (1:X) w)))) u v5))
theorem e12017 [Identities X] (x y z u w v5 : X) : (K x (K y ((s (s z (s z u)) w)*v5))) = (K x (K y ((s u w)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y ((s j w)*v5)))) (e126 z u))) (e12016 x y (s z (s z u)) (s z u) w v5)))
theorem e12018 [Identities X] (x y z u w v5 : X) : (K x (K y (z*(s (s u (s u w)) v5)))) = (K x (K y ((s w v5)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12017 x y u w v5 z)) (e10846 x y (s (s u (s u w)) v5) z)))
theorem e12019 [Identities X] (x y z u w : X) : (K x (K y (s (z*(s (1:X) u)) w))) = (K x (K y ((s u z)*w))) :=
  (Eq.trans (Eq.symm (e12015 x y w (s (1:X) u) z)) (e12018 x y w (1:X) u z))
theorem e12020 [Identities X] (x y z u w : X) : (K x (K y (s z ((s (1:X) u)*w)))) = (K x (K y ((s u w)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12019 x y w u z)) (e12001 x y w (s (1:X) u) z)))
theorem e12021 [Identities X] (x y z u w : X) : (K x (K y (s ((s (1:X) z)*u) (((s (1:X) z)*u)*w)))) = (K x (K y ((s z u)*(s ((s (1:X) z)*u) w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11180 y ((s (1:X) z)*u) w))) (e12020 x y (s ((s (1:X) z)*u) w) z u))
theorem e12022 [Identities X] (x y z u w : X) : (K x (K y ((s z u)*(s ((s (1:X) z)*u) (((s (1:X) z)*u)*w))))) = (K x (K y (s (1:X) (w*((s (1:X) z)*u))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11966 y ((s (1:X) z)*u) w))) (e12021 x y z u (((s (1:X) z)*u)*w))))
theorem e12023 [Identities X] (x y z u w : X) : (K x (K y ((s z u)*(s ((s (1:X) z)*u) (((s (1:X) z)*u)*w))))) = (K x (K y (w*((s (1:X) z)*u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12022 x y z u w))) (e4232 x y (w*((s (1:X) z)*u))))
theorem e12024 [Identities X] (x y z u w : X) : (K x (K y (z*((s (1:X) u)*w)))) = (K x (K y (s (s u w) z))) :=
  (Eq.trans (Eq.symm (e12023 x y u w z)) (e11668 x y (s u w) ((s (1:X) u)*w) z))
theorem e12025 [Identities X] (x y z u w : X) : (K x (K y (z*((s (1:X) u)*w)))) = (K x (K y ((s w u)*z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12024 x y z u w))) (e12010 x y u w z))
theorem e12026 [Identities X] (x y z u w : X) : (K x (K y (z*(L u w (s (1:X) w))))) = (K x (K y ((s (w*u) w)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (z*j)))) (e31 w u))) (e12025 x y z w (w*u)))
theorem e12027 [Identities X] (x y z u w : X) : (K x (K y ((s (z*u) z)*w))) = (K x (K y (u*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e2618 u z w))) (e11540 x y u z ((s (z*u) z)*w))))
theorem e12028 [Identities X] (x y z u w : X) : (K x (K y (z*(L u w (s (1:X) w))))) = (K x (K y (u*z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12026 x y z u w))) (e12027 x y w u z))
theorem e12029 [Identities X] (x y : X) : (s (x*((s (1:X) x)*y)) x) = (L (s y x) x (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e428 x y))) (e332 x y x (s (1:X) x)))
theorem e12030 [Identities X] (x y z u : X) : ((L (K x y) z u)*(z*u)) = (((K x y)*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e10255 x y z u))) (e72 (K x y) z u))
theorem e12031 [Identities X] (x y z u : X) : ((K (L x y z) u)*((x*y)*z)) = (((K x u)*(x*y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((x*y)*z))) (e2657 x u y z))) (e12030 x u (x*y) z))
theorem e12032 [Identities X] (x y z u : X) : ((K (L x y z) u)*((x*y)*z)) = (((T x u)*y)*z) :=
  (Eq.trans (e12031 x y z u) (congrArg (fun j : X => (j*z)) (e2577 x u y)))
theorem e12033 [Identities X] (x y z u w v5 : X) : (K x (K y (((T z u)*w)*v5))) = (K x (K y ((z*w)*v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e12032 z w v5 u))) (e11540 x y (L z w v5) u ((z*w)*v5)))
theorem e12034 [Identities X] (x y z u w v5 : X) : (K x (K y (((s z u)*w)*v5))) = (K x (K y (((b u z)*w)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y ((j*w)*v5)))) (e43 z u))) (e12033 x y (s z u) u w v5)))
theorem e12035 [Identities X] (x y z u w v5 : X) : (K x (K y (((b z (z*((s (1:X) z)*u)))*w)*v5))) = (K x (K y (((L (s u z) z (s (1:X) z))*w)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y ((j*w)*v5)))) (e12029 z u))) (e12034 x y (z*((s (1:X) z)*u)) z w v5)))
theorem e12036 [Identities X] (x y z u w v5 : X) : (K x (K y (((L (s z u) u (s (1:X) u))*w)*v5))) = (K x (K y ((((s (1:X) u)*z)*w)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y ((j*w)*v5)))) (e9 u ((s (1:X) u)*z)))) (e12035 x y u z w v5)))
theorem e12037 [Identities X] (x y z u w : X) : (K x (K y ((z*u)*(R w z u)))) = (K x (K y ((w*z)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e72 w z u))) (e10846 x y (R w z u) (z*u))))
theorem e12038 [Identities X] (x y z u w v5 : X) : (K x (K y ((z*u)*(R (L (s w v5) v5 (s (1:X) v5)) z u)))) = (K x (K y ((((s (1:X) v5)*w)*z)*u))) :=
  (Eq.trans (e12037 x y z u (L (s w v5) v5 (s (1:X) v5))) (e12036 x y w v5 z u))
theorem e12039 [Identities X] (x y z u w v5 : X) : (K x (K y ((z*u)*(L (R (s w v5) z u) v5 (s (1:X) v5))))) = (K x (K y ((((s (1:X) v5)*w)*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y ((z*u)*j)))) (e168 (s w v5) v5 (s (1:X) v5) z u))) (e12038 x y z u w v5))
theorem e12040 [Identities X] (x y z u w v5 : X) : (K x (K y ((R (s z u) w v5)*(w*v5)))) = (K x (K y ((((s (1:X) u)*z)*w)*v5))) :=
  (Eq.trans (Eq.symm (e12028 x y (w*v5) (R (s z u) w v5) u)) (e12039 x y w v5 z u))
theorem e12041 [Identities X] (x y z u w v5 : X) : (K x (K y ((((s (1:X) z)*u)*w)*v5))) = (K x (K y (((s u z)*w)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e72 (s u z) w v5))) (e12040 x y u z w v5)))
theorem e12042 [Identities X] (x y z u w : X) : (K x (K y ((z*u)*w))) = (K x (K y ((u*z)*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (j*w)))) (e6 u z))) (e12012 x y (u*z) z u w))
theorem e12043 [Identities X] (x y z u w v5 : X) : (K x (K y ((z*((s (1:X) u)*w))*v5))) = (K x (K y (((s w u)*z)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12041 x y u w z v5)) (e12042 x y ((s (1:X) u)*w) z v5)))
theorem e12044 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*((s (1:X) u)*w)) v5))) = (K x (K y (((s w u)*z)*(s (1:X) v5)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12043 x y z u w (s (1:X) v5))) (e11542 x y (z*((s (1:X) u)*w)) v5)))
theorem e12045 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*((s (1:X) u)*w)) v5))) = (K x (K y (s ((s w u)*z) v5))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12044 x y z u w v5))) (e11542 x y ((s w u)*z) v5))
theorem e12046 [Identities X] (x y : X) : (T x ((s (1:X) x)*y)) = (T x (y*(s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2881 (s (1:X) x) y))) (e9506 x y (y*(s (1:X) x))))
theorem e12047 [Identities X] (x y : X) : (T x ((s (1:X) x)*y)) = (T x (b x y)) :=
  (Eq.trans (e2052 x y) (e2106 x y))
theorem e12048 [Identities X] (x y : X) : (T x ((s (1:X) x)*y)) = (T x (s y x)) :=
  (Eq.symm (Eq.trans (e2238 x y) (Eq.symm (e12047 x y))))
theorem e12049 [Identities X] (x y : X) : (T x (y*(s (1:X) x))) = (T x (s y x)) :=
  (Eq.trans (Eq.symm (e12046 x y)) (e12048 x y))
theorem e12050 [Identities X] (x y : X) : (T x (s (s y (s (1:X) x)) x)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e17 y (s (1:X) x)))) (e12049 x (s y (s (1:X) x)))))
theorem e12051 [Identities X] (x y z : X) : (T ((s (1:X) x)*y) x) = ((s (1:X) x)*z) → ((b x y)*x) = z :=
  fun h1 => (e24 (s (1:X) x) ((b x y)*x) z (Eq.trans (e4316 x y) h1))
theorem e12052 [Identities X] (x y : X) : ((b x (s y (s (1:X) x)))*x) = (s (T y x) (s (1:X) x)) :=
  (e12051 x (s y (s (1:X) x)) (s (T y x) (s (1:X) x)) (e2136 (s (1:X) x) y x))
theorem e12053 [Identities X] (x y z : X) : (s ((s x y)*(z*y)) (y*z)) = (s x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4401 (s x y) z y))) (e5349 x y z))
theorem e12054 [Identities X] (x y : X) : (T ((s (1:X) x)*y) x) = (b (b ((s (1:X) x)*y) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s (1:X) x)*y) j)) (e97 (1:X) x))) (e5832 (s (1:X) x) y))
theorem e12055 [Identities X] (x y : X) : (b (b ((s (1:X) x)*(x*y)) (x*y)) (x*y)) = ((s (1:X) x)*(y*x)) :=
  (Eq.trans (Eq.symm (e12054 x (x*y))) (e1225 x y))
theorem e12056 [Identities X] (x y : X) : (b (b (L x y (s (1:X) y)) (y*x)) (y*x)) = ((s (1:X) y)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (y*x)) (y*x))) (e31 y x))) (e12055 y x))
theorem e12057 [Identities X] (x y : X) : (T (L x y (s (1:X) y)) (s (y*x) (L x y (s (1:X) y)))) = ((s (1:X) y)*(x*y)) :=
  (Eq.trans (e2239 (L x y (s (1:X) y)) (y*x)) (e12056 x y))
theorem e12058 [Identities X] (x y : X) : (b (L (b x (1:X)) x y) y) = (T (y*x) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (e3199 (y*x) x) (Eq.symm (e5640 x y))))
theorem e12059 [Identities X] (x y z : X) : ((K x y)*(T y (T z x))) = (T (y*(K x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e8433 y x z)) (e9254 y x (T z x))))
theorem e12060 [Identities X] (x y z : X) : (b (K x y) (T (y*(K x y)) z)) = (T y (T z x)) :=
  (e117 (K x y) (T y (T z x)) (T (y*(K x y)) z) (e12059 x y z))
theorem e12061 [Identities X] (x y z : X) : (b (K x y) (T (s (x*y) x) z)) = (T y (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (T j z))) (Eq.symm (e2350 x y)))) (e12060 x y z))
theorem e12062 [Identities X] (x y z : X) : ((K x y)*(T (s (y*x) y) z)) = (T x (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e12061 y x z)) (e2524 y x (T (s (y*x) y) z))))
theorem e12063 [Identities X] (x y z : X) : ((K (s x y) z)*(s (z*(b y x)) z)) = (T (s x y) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (s x y) z)*j)) (e67 z x y))) (e12062 (s x y) z y))
theorem e12064 [Identities X] (x y z : X) : (T (s x (L (b y (1:X)) y x)) (T (L (b y (1:X)) y x) z)) = ((K (x*y) z)*(s (z*(b (L (b y (1:X)) y x) x)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j z)*(s (z*(b (L (b y (1:X)) y x) x)) z))) (e349 x y))) (e12063 x (L (b y (1:X)) y x) z)))
theorem e12065 [Identities X] (x y z : X) : (T (s x (L (b y (1:X)) y x)) (T (L (b y (1:X)) y x) z)) = ((K (x*y) z)*(s (z*(T (x*y) (s (1:X) y))) z)) :=
  (Eq.trans (e12064 x y z) (congrArg (fun j : X => ((K (x*y) z)*(s (z*j) z))) (e12058 y x)))
theorem e12066 [Identities X] (x y z : X) : (T (s x (L (b y (1:X)) y x)) (T (L (b y (1:X)) y x) z)) = ((K (x*y) z)*(T (s (z*(x*y)) z) (s (1:X) y))) :=
  (Eq.trans (e12065 x y z) (congrArg (fun j : X => ((K (x*y) z)*j)) (e66 z (x*y) (s (1:X) y))))
theorem e12067 [Identities X] (x y z : X) : (T (s x (L (b y (1:X)) y x)) (T (L (b y (1:X)) y x) z)) = (T (x*y) (T (s (1:X) y) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e12066 x y z))) (e12062 (x*y) z (s (1:X) y)))
theorem e12068 [Identities X] (x y : X) : (T (x*y) (T (s (1:X) y) x)) = (b (L (b y (1:X)) y x) x) :=
  (Eq.trans (Eq.symm (e12067 x y x)) (e3813 x (L (b y (1:X)) y x)))
theorem e12069 [Identities X] (x y : X) : (T (x*y) (T (s (1:X) y) x)) = (T (x*y) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e12068 x y))) (e12058 y x))
theorem e12070 (x y : X) : (s (L x y (s (1:X) y)) (y*x)) = (s (1:X) y) :=
  (Eq.symm (e16 (s (L x y (s (1:X) y)) (y*x)) (y*x) (((s (1:X) y)*y)*(L x y (s (1:X) y))) (s (1:X) y) (e131 (L x y (s (1:X) y)) (y*x) y) (Eq.symm (e37 (s (1:X) y) y x))))
theorem e12071 [Identities X] (x y : X) : (K x (s (b y x) x)) = (K x (s (1:X) y)) :=
  (Eq.symm (Eq.trans (e3178 x y) (Eq.symm (e3233 x y))))
theorem e12072 [Identities X] (x y : X) : (K x (s (T y (s x y)) x)) = (K x (s (1:X) (b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j x))) (Eq.symm (e2239 y x)))) (e12071 x (b y x)))
theorem e12073 [Identities X] (x y : X) : (K x (s (T y (s x y)) x)) = (K x (s y x)) :=
  (Eq.trans (e12072 x y) (e10996 x y))
theorem e12074 [Identities X] (x y : X) : ((K x (s y x))*(T y (s x y))) = (x*(s (T y (s x y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T y (s x y)))) (e12073 x y))) (e3926 x (T y (s x y))))
theorem e12075 [Identities X] (x y : X) : ((K (x*y) (s (1:X) x))*(T (L y x (s (1:X) x)) (s (x*y) (L y x (s (1:X) x))))) = ((x*y)*(s (T (L y x (s (1:X) x)) (s (x*y) (L y x (s (1:X) x)))) (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) j)*(T (L y x (s (1:X) x)) (s (x*y) (L y x (s (1:X) x)))))) (e12070 y x))) (e12074 (x*y) (L y x (s (1:X) x))))
theorem e12076 [Identities X] (x y : X) : ((x*y)*(s (T (L y x (s (1:X) x)) (s (x*y) (L y x (s (1:X) x)))) (x*y))) = ((K (x*y) (s (1:X) x))*((s (1:X) x)*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) (s (1:X) x))*j)) (e12057 y x))) (e12075 x y)))
theorem e12077 [Identities X] (x y : X) : ((x*y)*(s (T (L y x (s (1:X) x)) (s (x*y) (L y x (s (1:X) x)))) (x*y))) = ((s (1:X) x)*((K (x*y) (s (1:X) x))*(y*x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12076 x y))) (e3474 (x*y) (s (1:X) x) (y*x)))
theorem e12078 [Identities X] (x y : X) : ((x*y)*(s (T (L y x (s (1:X) x)) (s (x*y) (L y x (s (1:X) x)))) (x*y))) = ((s (1:X) x)*(T (y*x) (T (s (1:X) x) y))) :=
  (Eq.trans (e12077 x y) (congrArg (fun j : X => ((s (1:X) x)*j)) (e10969 x y (s (1:X) x))))
theorem e12079 [Identities X] (x y : X) : ((x*y)*(s (T (L y x (s (1:X) x)) (s (x*y) (L y x (s (1:X) x)))) (x*y))) = ((s (1:X) x)*(T (y*x) (s (1:X) x))) :=
  (Eq.trans (e12078 x y) (congrArg (fun j : X => ((s (1:X) x)*j)) (e12069 y x)))
theorem e12080 [Identities X] (x y : X) : ((x*y)*(s (T (L y x (s (1:X) x)) (s (x*y) (L y x (s (1:X) x)))) (x*y))) = ((y*x)*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e12079 x y))) (e23 (s (1:X) x) (y*x)))
theorem e12081 [Identities X] (x y : X) : ((x*y)*(s ((s (1:X) x)*(y*x)) (x*y))) = ((y*x)*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(s j (x*y)))) (e12057 y x))) (e12080 x y))
theorem e12082 [Identities X] (x y : X) : ((x*y)*(s (1:X) (T x y))) = ((y*x)*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e12053 (1:X) x y))) (e12081 x y))
theorem e12083 [Identities X] (x y : X) : ((x*(b x (s y (s (1:X) x))))*(s (1:X) (T x (b x (s y (s (1:X) x)))))) = ((s (T y x) (s (1:X) x))*(s (1:X) x)) :=
  (Eq.trans (e12082 x (b x (s y (s (1:X) x)))) (congrArg (fun j : X => (j*(s (1:X) x))) (e12052 x y)))
theorem e12084 [Identities X] (x y : X) : ((s x (s (1:X) y))*(s (1:X) (T y (b y (s x (s (1:X) y)))))) = ((s (T x y) (s (1:X) y))*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) (T y (b y (s x (s (1:X) y))))))) (e3 y (s x (s (1:X) y))))) (e12083 y x))
theorem e12085 [Identities X] (x y : X) : ((s x (s (1:X) y))*(s (1:X) (T y (s (s x (s (1:X) y)) y)))) = ((s (T x y) (s (1:X) y))*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (s (1:X) y))*(s (1:X) j))) (Eq.symm (e2238 y (s x (s (1:X) y)))))) (e12084 x y))
theorem e12086 [Identities X] (x y : X) : ((s (T x y) (s (1:X) y))*(s (1:X) y)) = ((s x (s (1:X) y))*(s (1:X) (T y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (s (1:X) y))*(s (1:X) j))) (e12050 y x))) (e12085 x y)))
theorem e12087 [Identities X] (x y : X) : ((s x (s (1:X) y))*(s (1:X) (T y x))) = (T x y) :=
  (Eq.trans (Eq.symm (e12086 x y)) (e17 (T x y) (s (1:X) y)))
theorem e12088 [Identities X] (x y : X) : (s (T x y) (s (1:X) (T y x))) = (s x (s (1:X) y)) :=
  (e19 (s x (s (1:X) y)) (s (1:X) (T y x)) (T x y) (e12087 x y))
theorem e12089 [Identities X] (x y : X) : (s (T x (s y x)) (s (1:X) (b x y))) = (s x (s (1:X) (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (s y x)) (s (1:X) j))) (e43 y x))) (e12088 x (s y x)))
theorem e12090 [Identities X] (x y : X) : (b x (s (T x y) (s (1:X) y))) = (s (s x (s (1:X) y)) x) :=
  (e117 x (s (s x (s (1:X) y)) x) (s (T x y) (s (1:X) y)) (Eq.symm (e11970 x y)))
theorem e12091 [Identities X] (x y : X) : (b x (s (T x (s y x)) (s (1:X) (b x y)))) = (s (s x (s (1:X) (b x y))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (s j (s (1:X) (b x y))))) (Eq.symm (e2238 x y)))) (e12090 x (b x y)))
theorem e12092 [Identities X] (x y : X) : (s (s x (s (1:X) (b x y))) x) = (b x (s x (s (1:X) (s y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e12089 x y))) (e12091 x y)))
theorem e12093 [Identities X] (x y : X) : (T (b x (s x y)) y) = (b x (s x (b (b y (1:X)) (1:X)))) :=
  (Eq.trans (e853 x y) (e4707 x y))
theorem e12094 [Identities X] (x y : X) : (T (b x (s x (s (1:X) y))) (s (1:X) y)) = (b x (s x (b y (1:X)))) :=
  (Eq.trans (e12093 x (s (1:X) y)) (congrArg (fun j : X => (b x (s x (b j (1:X))))) (e97 (1:X) y)))
theorem e12095 [Identities X] (x y : X) : (T (s (s x (s (1:X) (b x y))) x) (s (1:X) (s y x))) = (b x (s x (b (s y x) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s (1:X) (s y x)))) (Eq.symm (e12092 x y)))) (e12094 x (s y x)))
theorem e12096 [Identities X] (x y : X) : (s (s x (s (1:X) (s (1:X) y))) x) = (s (1:X) (s (1:X) (s (s x y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e847 x y))) (e11621 x (s x y)))
theorem e12097 [Identities X] (x y : X) : (s (1:X) (s (1:X) (s (s x (b y (1:X))) x))) = (s (s x (s (1:X) y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s x (s (1:X) j)) x)) (e165 (1:X) y))) (e12096 x (b y (1:X)))))
theorem e12098 [Identities X] (x y : X) : (s (1:X) (s (s x (b y (1:X))) x)) = (b (s (s x (s (1:X) y)) x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e12097 x y))) (e97 (1:X) (s (1:X) (s (s x (b y (1:X))) x)))))
theorem e12099 [Identities X] (x y : X) : (K ((s (1:X) x)*y) x) = (K (y*(s (1:X) x)) x) :=
  (Eq.trans (e3293 x y) (Eq.symm (e3223 y x)))
theorem e12100 [Identities X] (x y : X) : (K ((s (1:X) (s (1:X) x))*y) (s (1:X) x)) = (K (y*x) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e12099 (s (1:X) x) y))) (e11385 y x (s (1:X) x)))
theorem e12101 [Identities X] (x y : X) : (K ((s (1:X) (s (1:X) x))*y) (s (1:X) x)) = (K (x*y) (s (1:X) x)) :=
  (Eq.trans (e3292 (s (1:X) x) y) (congrArg (fun j : X => (K (j*y) (s (1:X) x))) (e97 (1:X) x)))
theorem e12102 [Identities X] (x y : X) : (K (x*y) (s (1:X) y)) = (K (y*x) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (e12100 y x)) (e12101 y x))
theorem e12103 [Identities X] (x y : X) : (K ((b x y)*x) (s (1:X) x)) = (K y (s (1:X) x)) :=
  (Eq.trans (e12102 (b x y) x) (congrArg (fun j : X => (K j (s (1:X) x))) (e3 x y)))
theorem e12104 [Identities X] (x y : X) : (K (s x (s (1:X) y)) (s (1:X) y)) = (K (x*y) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (e11023 x (s (1:X) y))) (e11385 x y (s (1:X) y)))
theorem e12105 [Identities X] (x y z : X) : (s (x*(K y (s z y))) (s z y)) = (s x (b y z)) :=
  (Eq.trans (e5191 x y (s z y)) (congrArg (fun j : X => (s x j)) (e43 z y)))
theorem e12106 [Identities X] (x y : X) : (s (b (s (1:X) (s (1:X) x)) y) (s (1:X) x)) = (s (b x y) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (1:X) x))) (e11600 x y))) (e12105 (b x y) x (1:X)))
theorem e12107 [Identities X] (x y : X) : (s (T (s x (s (1:X) (s (1:X) y))) (s (1:X) (s (1:X) y))) (s (1:X) y)) = (s (b y x) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (1:X) y))) (Eq.symm (e43 x (s (1:X) (s (1:X) y)))))) (e12106 y x))
theorem e12108 [Identities X] (x y : X) : ((s x (s (1:X) (s (1:X) y)))*(K (b y (1:X)) y)) = (s x y) :=
  (e16 (s x y) (K y (b y (1:X))) (s x (s (1:X) (s (1:X) y))) ((s x (s (1:X) (s (1:X) y)))*(K (b y (1:X)) y)) (e846 x y) (e865 (s x (s (1:X) (s (1:X) y))) y))
theorem e12109 [Identities X] (x y : X) : (s (s x (s (1:X) (s (1:X) y))) (s (1:X) y)) = (s (s x y) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (1:X)))) (e12108 x y))) (e716 (s x (s (1:X) (s (1:X) y))) y)))
theorem e12110 [Identities X] (x y z : X) : (K (s (T x (s (1:X) y)) z) y) = (K (s x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e7417 z x (s (1:X) y)))) (e9509 (b (s (s (1:X) z) (s x z)) (1:X)) y (s x z)))
theorem e12111 [Identities X] (x y z : X) : (K (s (T (s x (s (1:X) (s (1:X) y))) (s (1:X) z)) (s (1:X) y)) z) = (K (s (s x y) (b y (1:X))) z) :=
  (Eq.trans (e12110 (s x (s (1:X) (s (1:X) y))) z (s (1:X) y)) (congrArg (fun j : X => (K j z)) (e12109 x y)))
theorem e12112 [Identities X] (x y : X) : (K (s (s x y) (b y (1:X))) (s (1:X) y)) = (K (s (b y x) (b y (1:X))) (s (1:X) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (s (1:X) y))) (e12107 x y))) (e12111 x y (s (1:X) y))))
theorem e12113 [Identities X] (x y z : X) : (K (s x (s (1:X) y)) z) = (K (s x (b y (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e5212 y x))) (e3713 y (s x (b y (1:X))) z))
theorem e12114 [Identities X] (x y : X) : (K (s (s x y) (b y (1:X))) (s (1:X) y)) = (K (s (b y x) (s (1:X) y)) (s (1:X) y)) :=
  (Eq.symm (Eq.trans (e12113 (b y x) y (s (1:X) y)) (Eq.symm (e12112 x y))))
theorem e12115 [Identities X] (x y : X) : (K (s (s x y) (s (1:X) y)) (s (1:X) y)) = (K (s (b y x) (s (1:X) y)) (s (1:X) y)) :=
  (Eq.trans (e12113 (s x y) y (s (1:X) y)) (e12114 x y))
theorem e12116 [Identities X] (x y : X) : (s (s x y) (s (s x y) (s (1:X) y))) = ((s (1:X) y)*(K (s (b y x) (s (1:X) y)) (s (1:X) y))) :=
  (Eq.trans (e4380 (s x y) (s (1:X) y)) (congrArg (fun j : X => ((s (1:X) y)*j)) (e12115 x y)))
theorem e12117 [Identities X] (x y : X) : (s (s x y) (s (s x y) (s (1:X) y))) = ((s (1:X) y)*(K ((b y x)*y) (s (1:X) y))) :=
  (Eq.trans (e12116 x y) (congrArg (fun j : X => ((s (1:X) y)*j)) (e12104 (b y x) y)))
theorem e12118 [Identities X] (x y : X) : (s (s x y) (s (s x y) (s (1:X) y))) = ((s (1:X) y)*(K x (s (1:X) y))) :=
  (Eq.trans (e12117 x y) (congrArg (fun j : X => ((s (1:X) y)*j)) (e12103 y x)))
theorem e12119 [Identities X] (x y : X) : (s (s x y) (s (s x y) (s (1:X) y))) = (s (K x (s (1:X) y)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e12118 x y))) (e3644 y x))
theorem e12120 [Identities X] (x y : X) : (s x (s (s y (b x y)) (s (1:X) (b x y)))) = (s (K y (s (1:X) (b x y))) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (s y (b x y)) (s (1:X) (b x y))))) (e165 y x))) (e12119 y (b x y)))
theorem e12121 [Identities X] (x y : X) : (s (K x (s (1:X) (b y x))) (b y x)) = (s y (s y (s (1:X) (b y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y (s j (s (1:X) (b y x))))) (e165 x y))) (e12120 y x)))
theorem e12122 [Identities X] (x y : X) : (s (K x (s y x)) (b y x)) = (s y (s y (s (1:X) (b y x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y x))) (e10996 x y))) (e12121 x y))
theorem e12123 [Identities X] (x y : X) : (T (s (s x (s (1:X) (b x y))) x) (s (K y (s x y)) (b x y))) = (b (b (s (s x (s (1:X) (b x y))) x) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (s x (s (1:X) (b x y))) x) j)) (Eq.symm (e12122 y x)))) (e3238 (s x (s (1:X) (b x y))) x))
theorem e12124 [Identities X] (x y z : X) : (K x (s (1:X) (T y z))) = (T (K x (s (1:X) y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1123 y z))) (e3324 x (s (1:X) y) z))
theorem e12125 [Identities X] (x y z : X) : (T (T x (s (1:X) y)) (K (s (1:X) y) z)) = (x*(K x (s (1:X) (T y z)))) :=
  (Eq.trans (e2582 x (s (1:X) y) z) (congrArg (fun j : X => (x*j)) (Eq.symm (e12124 x y z))))
theorem e12126 [Identities X] (x y z : X) : (T (T x (s (1:X) y)) (K (s (1:X) y) z)) = (T x (s (1:X) (T y z))) :=
  (Eq.symm (Eq.trans (e2349 x (s (1:X) (T y z))) (Eq.symm (e12125 x y z))))
theorem e12127 [Identities X] (x y z : X) : (T (T x (s (1:X) y)) (K z (s (1:X) y))) = (T x (s (1:X) (T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12126 x y z)) (e2623 (T x (s (1:X) y)) (s (1:X) y) z)))
theorem e12128 [Identities X] (x y z u : X) : (T (T x (s (1:X) (s y z))) (K u (s z y))) = (T x (s (1:X) (T (s y z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (s (1:X) (s y z))) j)) (e3664 u y z))) (e12127 x (s y z) u))
theorem e12129 [Identities X] (x y z : X) : (T x (K y (s z y))) = (T x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e9087 y z))) (e2685 x y (s z y))))
theorem e12130 [Identities X] (x y z : X) : (T (T x (s (1:X) (s y z))) (K y z)) = (T x (s (1:X) (T (s y z) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12128 x y z y)) (e12129 (T x (s (1:X) (s y z))) y z)))
theorem e12131 [Identities X] (x y z : X) : (T (T x (s (1:X) (s y z))) (K z (s z y))) = (T x (s (1:X) (b z y))) :=
  (Eq.trans (e12128 x y z z) (congrArg (fun j : X => (T x (s (1:X) j))) (e43 y z)))
theorem e12132 [Identities X] (x y z : X) : (T x (K y (s y z))) = (T x (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K j y))) (e97 y z))) (e10718 x (s y z) y)))
theorem e12133 [Identities X] (x y z : X) : (T (T x (s (1:X) (s y z))) (K y z)) = (T x (s (1:X) (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12131 x y z)) (e12132 (T x (s (1:X) (s y z))) z y)))
theorem e12134 [Identities X] (x y z : X) : (T x (s (1:X) (T (s y z) y))) = (T x (s (1:X) (b z y))) :=
  (Eq.trans (Eq.symm (e12130 x y z)) (e12133 x y z))
theorem e12135 [Identities X] (x y z : X) : (T x (s (1:X) (T y z))) = (T x (T (s (1:X) y) z)) :=
  (Eq.trans (Eq.symm (e12126 x y z)) (e2581 x (s (1:X) y) z))
theorem e12136 [Identities X] (x y z : X) : (T x (T (s (1:X) (s y z)) y)) = (T x (s (1:X) (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12134 x y z)) (e12135 x (s y z) y)))
theorem e12137 [Identities X] (x y z : X) : (T x (s (1:X) (b (b y z) z))) = (T x (T (s (1:X) y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T (s (1:X) j) z))) (e165 z y))) (e12136 x z (b y z))))
theorem e12138 [Identities X] (x y z : X) : (T x (s (1:X) (T (T y z) z))) = (s x (K (s (1:X) y) x)) :=
  (Eq.trans (e5178 x (s (1:X) (T (T y z) z))) (congrArg (fun j : X => (s x j)) (e11038 y z x)))
theorem e12139 [Identities X] (x y z : X) : (T x (s (1:X) (T (T y z) z))) = (T x (s (1:X) y)) :=
  (Eq.symm (Eq.trans (e5178 x (s (1:X) y)) (Eq.symm (e12138 x y z))))
theorem e12140 [Identities X] (x y z : X) : (T x (s (1:X) (T (b y z) y))) = (T x (s (1:X) (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s (1:X) (T j y)))) (e43 z y))) (e12139 x (s z y) y))
theorem e12141 [Identities X] (x y z : X) : (T x (s (1:X) (b (b (b y z) z) z))) = (T x (s (1:X) (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s (1:X) j))) (e9453 y z))) (e12140 x y z))
theorem e12142 [Identities X] (x y z : X) : (T x (T (s (1:X) (b y z)) z)) = (T x (s (1:X) (s z y))) :=
  (Eq.trans (Eq.symm (e12137 x (b y z) z)) (e12141 x y z))
theorem e12143 [Identities X] (x y z : X) : (T x (s (K y (s (1:X) z)) z)) = (T x (T (s (1:X) z) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3644 z y))) (e8746 x (s (1:X) z) y))
theorem e12144 [Identities X] (x y z : X) : (T x (s (K y (s z y)) (b z y))) = (T x (T (s (1:X) (b z y)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j (b z y)))) (e10996 y z))) (e12143 x y (b z y)))

end AimBound.Cert
