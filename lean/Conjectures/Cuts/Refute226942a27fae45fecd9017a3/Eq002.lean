import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq001

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:1846. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e662 [Identities X] (x y : X) : (((b (x*y) x)*y)*(s (1:X) y)) = (b (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b (x*y) x)*y)*j)) (e597 x y))) (e3 ((b (x*y) x)*y) (b (x*y) x)))
theorem e663 [Identities X] (x y : X) : (b (x*y) x) = (((L (b y (1:X)) y x)*y)*(s (1:X) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*y)*(s (1:X) y))) (Eq.symm (e38 y x)))) (e662 x y)))
theorem e664 [Identities X] (x y : X) : (((L (b x (1:X)) x y)*x)*(s (1:X) x)) = (L (b x (1:X)) x y) :=
  (Eq.symm (Eq.trans (e38 x y) (e663 y x)))
theorem e665 [Identities X] (x y : X) : (s (L (b x (1:X)) x y) (s (1:X) x)) = ((L (b x (1:X)) x y)*x) :=
  (e19 ((L (b x (1:X)) x y)*x) (s (1:X) x) (L (b x (1:X)) x y) (e664 x y))
theorem e666 [Identities X] (x y : X) : ((x*(b (y*x) y))*(K (b x (1:X)) x)) = ((L (b x (1:X)) x y)*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e661 x y))) (e665 x y))
theorem e667 [Identities X] (x y : X) : ((b x (1:X))*(x*(L (b x (1:X)) x y))) = (L (b x (1:X)) x y) :=
  (Eq.symm (e16 ((b x (1:X))*(x*(L (b x (1:X)) x y))) x ((x*(b (y*x) y))*(K (b x (1:X)) x)) (L (b x (1:X)) x y) (e614 x y) (Eq.symm (e666 x y))))
theorem e668 [Identities X] (x y : X) : (b (x*y) x) = ((b y (1:X))*(y*(L (b y (1:X)) y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e667 y x))) (e38 y x)))
theorem e669 [Identities X] (x y : X) : ((b x (1:X))*(x*(b (y*x) y))) = (b (y*x) y) :=
  (Eq.symm (Eq.trans (e668 y x) (congrArg (fun j : X => ((b x (1:X))*(x*j))) (e38 x y))))
theorem e670 [Identities X] (x y : X) : (b (b x (1:X)) (b (y*x) y)) = (x*(b (y*x) y)) :=
  (e117 (b x (1:X)) (x*(b (y*x) y)) (b (y*x) y) (e669 x y))
theorem e671 [Identities X] (x y : X) : ((b x (1:X))*(x*(b (y*x) y))) = ((b (y*x) y)*(1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e670 x y))) (e35 (b x (1:X)) (b (y*x) y)))
theorem e672 [Identities X] (x y : X) : (K (b x (1:X)) (x*(b (y*x) y))) = (1:X) :=
  (e354 y x (1:X) (Eq.symm (e671 x y)))
theorem e673 (x y z : X) : (b (L (b x (1:X)) x y) (z*(b (y*x) y))) = (T z (b (y*x) y)) :=
  (Eq.symm (e25 (b (y*x) y) (b (L (b x (1:X)) x y) (z*(b (y*x) y))) z (e352 y x (z*(b (y*x) y)))))
theorem e674 [Identities X] (x y z u : X) : (b (L x y z) (x*u)) = (x*(b (L x y z) u)) :=
  (Eq.symm (e2 (L x y z) (b (L x y z) (x*u)) (x*((L x y z)*(b (L x y z) u))) (x*(b (L x y z) u)) (e415 (L x y z) x u (L x y z)) (e625 x y z (b (L x y z) u))))
theorem e675 [Identities X] (x y : X) : ((b x (1:X))*(b (L (b x (1:X)) x y) (x*(b (y*x) y)))) = (K (b x (1:X)) (x*(b (y*x) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e348 x y)) (e674 (b x (1:X)) x y (x*(b (y*x) y)))))
theorem e676 [Identities X] (x y : X) : (K (b x (1:X)) (x*(b (y*x) y))) = ((b x (1:X))*(T x (b (y*x) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e673 x y x))) (e675 x y)))
theorem e677 (x : X) : (x*(K (b x (1:X)) x)) = (L x (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e27 x)))) (e246 x x))
theorem e678 [Identities X] (x : X) : (L x (b x (1:X)) x) = (s (1:X) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e163 x)) (e677 x)))
theorem e679 [Identities X] (x y : X) : (L (T x y) (b x (1:X)) x) = (T (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (e41 x y (b x (1:X)) x) (congrArg (fun j : X => (T j y)) (e678 x)))
theorem e680 (x y : X) : (s (L x (b y (1:X)) y) ((b y (1:X))*x)) = y :=
  (e19 y ((b y (1:X))*x) (L x (b y (1:X)) y) (e246 y x))
theorem e681 [Identities X] (x y : X) : (s (T (s (1:X) (s (1:X) x)) y) ((b x (1:X))*(T x y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((b x (1:X))*(T x y)))) (e679 x y))) (e680 (T x y) x))
theorem e682 [Identities X] (x y : X) : (s (T (s (1:X) (s (1:X) x)) (b (y*x) y)) (K (b x (1:X)) (x*(b (y*x) y)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (s (1:X) (s (1:X) x)) (b (y*x) y)) j)) (Eq.symm (e676 x y)))) (e681 x (b (y*x) y)))
theorem e683 [Identities X] (x y : X) : (s (T (s (1:X) (s (1:X) x)) (b (y*x) y)) (1:X)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (s (1:X) (s (1:X) x)) (b (y*x) y)) j)) (e672 x y))) (e682 x y))
theorem e684 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) x)) (b (y*x) y)) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e683 x y)) (e50 (T (s (1:X) (s (1:X) x)) (b (y*x) y)))))
theorem e685 [Identities X] (x y : X) : (T x (b (y*x) y)) = (T x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e684 x y))) (e127 x (b (y*x) y))))
theorem e686 [Identities X] (x y : X) : (T x (b (y*x) y)) = (b (b x (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e685 x y))) (e145 x (1:X)))
theorem e687 [Identities X] (x y : X) : (s (b (x*y) x) (s (1:X) y)) = ((b (x*y) x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (x*y) x) j)) (e597 x y))) (e165 (b (x*y) x) ((b (x*y) x)*y)))
theorem e688 [Identities X] (x y : X) : (T x y) = ((K (b y (s y (s (1:X) x))) y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e123 y x)))) (e17 (T x y) x)))
theorem e689 [Identities X] (x y : X) : ((K (b (b (x*y) x) ((b (x*y) x)*y)) (b (x*y) x))*y) = (T y (b (x*y) x)) :=
  (Eq.symm (Eq.trans (e688 y (b (x*y) x)) (congrArg (fun j : X => ((K (b (b (x*y) x) j) (b (x*y) x))*y)) (e687 x y))))
theorem e690 [Identities X] (x y : X) : ((K x (b (y*x) y))*x) = (T x (b (y*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j (b (y*x) y))*x)) (e9 (b (y*x) y) x))) (e689 y x))
theorem e691 [Identities X] (x y : X) : (s (T x (b (y*x) y)) x) = (K x (b (y*x) y)) :=
  (e19 (K x (b (y*x) y)) x (T x (b (y*x) y)) (e690 x y))
theorem e692 [Identities X] (x y : X) : (K x (b (y*x) y)) = (s (b (b x (1:X)) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e686 x y))) (e691 x y)))
theorem e693 [Identities X] (x : X) : (s (b (b x (1:X)) (1:X)) x) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e145 x (1:X)))) (e125 x))
theorem e694 [Identities X] (x y : X) : (K x (b (y*x) y)) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e692 x y))) (e693 x))
theorem e695 [Identities X] (x y z : X) : (T (K x (b (y*x) y)) z) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (Eq.symm (e694 x y)))) (e576 x z))
theorem e696 [Identities X] (x y : X) : (b x (T x (b (y*x) y))) = (T (K x (b (y*x) y)) x) :=
  (Eq.symm (Eq.trans (e13 (K x (b (y*x) y)) x) (congrArg (fun j : X => (b x j)) (e690 x y))))
theorem e697 (x y z : X) : (b (s x y) (z*(b z x))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (z*(b z j)))) (e17 x y))) (e33 (s x y) z y))
theorem e698 (x y z : X) : (x*(b y z)) = z → x = y :=
  fun h1 => (e18 x (b y z) y (Eq.trans h1 (Eq.symm (e3 y z))))
theorem e699 (x y z u : X) : (x*(b x y)) = (z*u) → (s y u) = z :=
  fun h1 => (Eq.symm (e698 z (s y u) (x*(b x y)) (Eq.trans (congrArg (fun j : X => (z*j)) (e697 y u x)) (Eq.symm h1))))
theorem e700 (x y z : X) : ((1:X)*x) = (y*z) → (s x z) = y :=
  fun h1 => (e699 (1:X) x y z (Eq.trans (congrArg (fun j : X => ((1:X)*j)) (e10 x)) h1))
theorem e701 (x y z : X) : (x*(L (b y (1:X)) y z)) = (x*(b (z*y) z)) :=
  (e636 (L (b y (1:X)) y z) (b (z*y) z) x (e38 y z))
theorem e702 (x y : X) : (s (b (x*y) x) (L (b y (1:X)) y x)) = (1:X) :=
  (e700 (b (x*y) x) (1:X) (L (b y (1:X)) y x) (Eq.symm (e701 (1:X) y x)))
theorem e703 [Identities X] (x y : X) : (L (b x (T x (b (y*x) y))) x y) = (K (b (b (y*x) y) (1:X)) (b (y*x) y)) :=
  (Eq.trans (e261 x (b (y*x) y) x y) (congrArg (fun j : X => (K (b (b (y*x) y) j) (b (y*x) y))) (e702 y x)))
theorem e704 [Identities X] (x y : X) : (L (T (K x (b (y*x) y)) x) x y) = (K (b (b (y*x) y) (1:X)) (b (y*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e696 x y))) (e703 x y))
theorem e705 [Identities X] (x y : X) : (L (K x (b x (1:X))) x y) = (K (b (b (y*x) y) (1:X)) (b (y*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e695 x y x))) (e704 x y))
theorem e706 [Identities X] (x y : X) : (L (K x (b x (1:X))) x y) = (K x (b (y*x) y)) :=
  (Eq.trans (e705 x y) (e346 y x))
theorem e707 [Identities X] (x y : X) : (L (K x (b x (1:X))) x y) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e706 x y))) (e694 x y))
theorem e708 [Identities X] (x y : X) : (L (K (b x (1:X)) x) (s (1:X) x) y) = (K (s (1:X) x) (b (s (1:X) x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (s (1:X) x) y)) (e149 x))) (e707 (s (1:X) x) y))
theorem e709 [Identities X] (x y : X) : (L (K (b x (1:X)) x) (s (1:X) x) y) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e708 x y))) (e149 x))
theorem e710 [Identities X] (x : X) : (b (s (1:X) x) (b x (1:X))) = (K (b x (1:X)) x) :=
  (e117 (s (1:X) x) (K (b x (1:X)) x) (b x (1:X)) (e46 x))
theorem e711 (x y z : X) : (x*(b (s y (b x z)) y)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e97 y (b x z))))) (e3 x z))
theorem e712 (x y z : X) : (s x (b y ((s x z)*z))) = y :=
  (e16 y (b (s x (b y ((s x z)*z))) x) ((s x z)*z) (s x (b y ((s x z)*z))) (e711 y x ((s x z)*z)) (Eq.symm (e130 x z (s x (b y ((s x z)*z))))))
theorem e713 (x y z : X) : (s x (L (b y z) y (s x z))) = ((s x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e209 y z (s x z))))) (e712 x ((s x z)*y) z))
theorem e714 [Identities X] (x y : X) : (s x (L (K (b y (1:X)) y) (s (1:X) y) (s x (b y (1:X))))) = ((s x (b y (1:X)))*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j (s (1:X) y) (s x (b y (1:X)))))) (e710 y))) (e713 x (s (1:X) y) (b y (1:X))))
theorem e715 [Identities X] (x y : X) : ((s x (b y (1:X)))*(s (1:X) y)) = (s x (K (b y (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e709 y (s x (b y (1:X)))))) (e714 x y)))
theorem e716 [Identities X] (x y : X) : (s (x*(K (b y (1:X)) y)) (b y (1:X))) = (s x (s (1:X) y)) :=
  (e16 (s x (s (1:X) y)) (s (1:X) y) (s (x*(K (b y (1:X)) y)) (K (b y (1:X)) y)) (s (x*(K (b y (1:X)) y)) (b y (1:X))) (Eq.symm (e22 x (K (b y (1:X)) y) (s (1:X) y))) (e715 (x*(K (b y (1:X)) y)) y))
theorem e717 [Identities X] (x y : X) : ((s x (s (1:X) y))*(b y (1:X))) = (x*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (1:X)))) (e716 x y))) (e17 (x*(K (b y (1:X)) y)) (b y (1:X))))
theorem e718 (x y z u w : X) : (((s x y)*y)*z) = (u*w) → (s (x*z) w) = u :=
  fun h1 => (e18 (s (x*z) w) w u (Eq.trans (e401 x z w y) h1))
theorem e719 [Identities X] (x y z : X) : ((x*(s y z))*(T (s y z) z)) = ((x*(b z y))*(s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(s y z))) (e43 y z))) (e393 x (s y z) z)))
theorem e720 [Identities X] (x y z : X) : ((x*(s y z))*(b z y)) = ((x*(b z y))*(s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s y z))*j)) (e43 y z))) (e719 x y z))
theorem e721 [Identities X] (x y z : X) : (s (x*(b y z)) (s z y)) = ((s x (s z y))*(b y z)) :=
  (e718 x (s z y) (b y z) ((s x (s z y))*(b y z)) (s z y) (e720 (s x (s z y)) z y))
theorem e722 [Identities X] (x y z : X) : ((s (s x (b y z)) (s z y))*(b y z)) = (s x (s z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s z y))) (e17 x (b y z)))) (e721 (s x (b y z)) y z)))
theorem e723 [Identities X] (x y : X) : ((s x (b y (1:X)))*(K (b y (1:X)) y)) = (s x (s (1:X) y)) :=
  (Eq.trans (Eq.symm (e717 (s x (b y (1:X))) y)) (e722 x y (1:X)))
theorem e724 (x y z : X) : (b x (x*(b y (y*z)))) = z :=
  (Eq.trans (Eq.symm (Eq.symm (e9 x (b y (y*z))))) (e9 y z))
theorem e725 (x y : X) : (b x ((b y x)*y)) = (K (b y x) y) :=
  (Eq.symm (Eq.trans (e5 (b y x) y) (congrArg (fun j : X => (b j ((b y x)*y))) (e3 y x))))
theorem e726 (x y : X) : (K x y) = (b (y*x) ((b y (y*x))*y)) :=
  (Eq.symm (Eq.trans (e725 (y*x) y) (congrArg (fun j : X => (K j y)) (e9 y x))))
theorem e727 (x y : X) : (K (b x (x*y)) x) = (K y x) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e726 y x))) (e725 (x*y) x)))
theorem e728 (x y z : X) : (K (b x (x*y)) z) = (K y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e724 z x y))) (e727 z (b x (x*y)))))
theorem e729 (x y z : X) : (K (b (s x y) x) z) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (s x y) j) z)) (e17 x y))) (e728 (s x y) y z))
theorem e730 [Identities X] (x y : X) : (K (b (s x y) x) (s (1:X) y)) = (K y (b y (1:X))) :=
  (Eq.trans (e729 x y (s (1:X) y)) (e144 y))
theorem e731 [Identities X] (x y : X) : ((s x y)*(T y x)) = (s (y*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e23 x y))) (e402 x y x)))
theorem e732 [Identities X] (x y z : X) : (K (b x (s x (b y (s y z)))) x) = (b y ((s y z)*(T z x))) :=
  (Eq.trans (e582 x y (s y z)) (congrArg (fun j : X => (b y ((s y z)*(T j x)))) (e97 y z)))
theorem e733 [Identities X] (x y : X) : (K (b x (s x (b x (s x y)))) x) = (b x (s (y*x) y)) :=
  (Eq.trans (e732 x x y) (congrArg (fun j : X => (b x j)) (e731 x y)))
theorem e734 (x y z : X) : ((x*y)*z) = (y*x) → (K y x) = z :=
  fun h1 => (e24 (x*y) (K y x) z (Eq.trans (e6 x y) (Eq.symm h1)))
theorem e735 [Identities X] (x y z u : X) : (s (x*(R (b x y) z u)) x) = (R (s y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e133 y x z u))) (e65 x (R (s y x) z u)))
theorem e736 [Identities X] (x y z : X) : ((x*(R (b x (1:X)) y z))*x) = (x*(x*(R (b x (1:X)) y z))) :=
  (Eq.trans (Eq.symm (e551 x x y z)) (e281 x x y z))
theorem e737 [Identities X] (x y z : X) : (T (x*(R (b x (1:X)) y z)) x) = (x*(R (b x (1:X)) y z)) :=
  (e25 x (x*(R (b x (1:X)) y z)) (x*(R (b x (1:X)) y z)) (Eq.symm (e736 x y z)))
theorem e738 (x y z : X) : ((b x (x*(s y z)))*z) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (Eq.symm (e9 x (s y z))))) (e17 y z))
theorem e739 [Identities X] (x y : X) : (x*(s (T ((b x y)*x) x) x)) = (T y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e365 x y)))) (e3 x (T y x)))
theorem e740 [Identities X] (x y : X) : (T (x*(s y x)) x) = (x*(s (T y x) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(s (T j x) x))) (e738 x y x))) (e739 x (x*(s y x)))))
theorem e741 [Identities X] (x y z : X) : (T (x*(s (x*(R (b x (1:X)) y z)) x)) x) = (x*(s (x*(R (b x (1:X)) y z)) x)) :=
  (Eq.trans (e740 x (x*(R (b x (1:X)) y z))) (congrArg (fun j : X => (x*(s j x))) (e737 x y z)))
theorem e742 [Identities X] (x y z : X) : (T (x*(s (x*(R (b x (1:X)) y z)) x)) x) = (x*(R (s (1:X) x) y z)) :=
  (Eq.trans (e741 x y z) (congrArg (fun j : X => (x*j)) (e735 x (1:X) y z)))
theorem e743 [Identities X] (x y z : X) : (T (x*(R (s (1:X) x) y z)) x) = (x*(R (s (1:X) x) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) x)) (e735 x (1:X) y z))) (e742 x y z))
theorem e744 [Identities X] (x y : X) : (T (x*(s y (x*y))) x) = (x*(R (s (1:X) x) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) x)) (e293 x y))) (e743 x x y))
theorem e745 [Identities X] (x y : X) : (T (x*(s y (x*y))) x) = (x*(s y (x*y))) :=
  (Eq.trans (e744 x y) (congrArg (fun j : X => (x*j)) (e293 x y)))
theorem e746 [Identities X] (x y : X) : (T x (x*(s y (x*y)))) = x :=
  (e1 (x*(s y (x*y))) x (e745 x y))
theorem e747 [Identities X] (x y : X) : (T (s x y) ((s x y)*(s y x))) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x y) ((s x y)*(s y j)))) (e17 x y))) (e746 (s x y) y))
theorem e748 [Identities X] (x y : X) : (T (b x y) ((s y x)*(s x y))) = (T (s y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e747 y x))) (e467 y x ((s y x)*(s x y)))))
theorem e749 [Identities X] (x y : X) : (T (b x y) ((s y x)*(s x y))) = (b x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e748 x y))) (e43 y x))
theorem e750 [Identities X] (x y z u : X) : (R (T (s x (s y z)) u) (s y z) z) = (T (s (x*z) y) u) :=
  (Eq.trans (e55 (s x (s y z)) u (s y z) z) (congrArg (fun j : X => (T j u)) (e179 x y z)))
theorem e751 (x y z : X) : ((R x (s y z) z)*y) = ((x*(s y z))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (s y z) z)*j)) (e17 y z))) (e72 x (s y z) z))
theorem e752 [Identities X] (x y z u : X) : (((T (s x (s y z)) u)*(s y z))*z) = ((T (s (x*z) y) u)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e750 x y z u))) (e751 (T (s x (s y z)) u) y z)))
theorem e753 [Identities X] (x y z u : X) : (((T (s x (s y z)) u)*(s y z))*z) = (y*(T (b y (x*z)) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e752 x y z u))) (e100 (x*z) y u))
theorem e754 [Identities X] (x y z u : X) : (s (x*(T (b x (y*z)) u)) z) = ((T (s y (s x z)) u)*(s x z)) :=
  (e19 ((T (s y (s x z)) u)*(s x z)) z (x*(T (b x (y*z)) u)) (e753 y x z u))
theorem e755 [Identities X] (x y z u : X) : (s (x*(T (b x (y*z)) u)) z) = ((s x z)*(T (b (s x z) y) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e754 x y z u))) (e100 y (s x z) u))
theorem e756 [Identities X] (x y z : X) : ((s x y)*(T (b (s x y) (1:X)) z)) = (s (x*(T (b x y) z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(T (b x j) z)) y)) (e8 y))) (e755 x (1:X) y z)))
theorem e757 [Identities X] (x y z : X) : (K (b x (s x (s y z))) x) = (s (y*(T (b y z) x)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e122 x (s y z)))) (e756 y z x))
theorem e758 [Identities X] (x y z : X) : (K (b (x*(s y z)) x) (x*(s y z))) = (s (y*(T (b y z) (x*(s y z)))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (x*(s y z)) j) (x*(s y z)))) (e15 x (s y z)))) (e757 (x*(s y z)) y z))
theorem e759 [Identities X] (x y : X) : (K (b ((s x y)*(s y x)) (s x y)) ((s x y)*(s y x))) = (s (y*(b y x)) x) :=
  (Eq.trans (e758 (s x y) y x) (congrArg (fun j : X => (s (y*j) x)) (e749 y x)))
theorem e760 [Identities X] (x y : X) : (K (b ((s x y)*(s y x)) (s x y)) ((s x y)*(s y x))) = (s x x) :=
  (Eq.trans (e759 x y) (congrArg (fun j : X => (s j x)) (e3 y x)))
theorem e761 [Identities X] (x y : X) : (K (b ((s x y)*(s y x)) (s x y)) ((s x y)*(s y x))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e760 x y))) (e299 x))
theorem e762 [Identities X] (x y : X) : (T (s (1:X) (s x y)) ((s y x)*(s x y))) = (s (1:X) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s x y))) (e761 y x))) (e587 (s y x) (s x y))))
theorem e763 (x y : X) : (R (s (1:X) (s x y)) (s x y) y) = (s y x) :=
  (Eq.trans (e293 (s x y) y) (congrArg (fun j : X => (s y j)) (e17 x y)))
theorem e764 [Identities X] (x y z u : X) : ((x*y)*(R (L (T x y) y x) z u)) = ((R x z u)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(R j z u))) (Eq.symm (e152 x y)))) (e56 (x*y) x z u))
theorem e765 [Identities X] (x y z u : X) : (x*(y*(R (T x y) z u))) = ((R x z u)*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e764 x y z u)) (e284 x y (T x y) z u)))
theorem e766 [Identities X] (x y z u : X) : ((R x y z)*(x*u)) = (x*((R x y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e56 u x y z))) (e765 x u y z)))
theorem e767 [Identities X] (x y z : X) : ((R x y z)*(b x (1:X))) = (b x (R x y z)) :=
  (Eq.symm (e150 (R x y z) x x ((R x y z)*(b x (1:X))) (e766 x y z (b x (1:X)))))
theorem e768 [Identities X] (x y z : X) : (b (s (1:X) x) (R (s (1:X) x) y z)) = ((R (s (1:X) x) y z)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R (s (1:X) x) y z)*j)) (e97 (1:X) x))) (e767 (s (1:X) x) y z)))
theorem e769 [Identities X] (x y z : X) : (b (s (1:X) x) (R (s (1:X) x) y z)) = (x*(R (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e768 x y z))) (e546 (1:X) x y z))
theorem e770 [Identities X] (x y : X) : ((s x y)*(R (b (s x y) (1:X)) (s x y) y)) = (b (s (1:X) (s x y)) (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s x y)) j)) (e763 x y))) (e769 (s x y) (s x y) y)))
theorem e771 [Identities X] (x y : X) : ((s x y)*(R (b (s x y) (1:X)) (s x y) y)) = ((s y x)*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s y j)*(s x y))) (e17 x y))) (e295 y (s x y))))
theorem e772 [Identities X] (x y : X) : (b (s (1:X) (s x y)) (s y x)) = ((s y x)*(s x y)) :=
  (Eq.trans (Eq.symm (e770 x y)) (e771 x y))
theorem e773 [Identities X] (x y : X) : ((s (1:X) (s x y))*((s y x)*(s x y))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (s x y))*j)) (e772 x y))) (e3 (s (1:X) (s x y)) (s y x)))
theorem e774 [Identities X] (x y : X) : (T (s (1:X) (s x y)) ((s y x)*(s x y))) = (b ((s y x)*(s x y)) (s y x)) :=
  (Eq.trans (e13 (s (1:X) (s x y)) ((s y x)*(s x y))) (congrArg (fun j : X => (b ((s y x)*(s x y)) j)) (e773 x y)))
theorem e775 [Identities X] (x y : X) : (b ((s x y)*(s y x)) (s x y)) = (s (1:X) (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e762 y x)) (e774 y x)))
theorem e776 [Identities X] (x y : X) : (((s x y)*(s y x))*(s (1:X) (s y x))) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s x y)*(s y x))*j)) (e775 x y))) (e3 ((s x y)*(s y x)) (s x y)))
theorem e777 [Identities X] (x y : X) : ((s (x*y) y)*(s y (x*y))) = (s x (s (1:X) (s y (x*y)))) :=
  (e16 (s x (s (1:X) (s y (x*y)))) (s (1:X) (s y (x*y))) (s (x*y) y) ((s (x*y) y)*(s y (x*y))) (Eq.symm (e22 x y (s (1:X) (s y (x*y))))) (e776 (x*y) y))
theorem e778 [Identities X] (x y : X) : (s x (s (1:X) (s y (x*y)))) = (x*(s y (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y (x*y)))) (e15 x y))) (e777 x y)))
theorem e779 [Identities X] (x y : X) : (K (b x (s x (s (1:X) (s y (x*y))))) x) = (s (R (b x (1:X)) x y) (s y (x*y))) :=
  (Eq.trans (e123 x (s y (x*y))) (congrArg (fun j : X => (s j (s y (x*y)))) (e294 y x)))
theorem e780 [Identities X] (x y : X) : (K (b x (x*(s y (x*y)))) x) = (s (R (b x (1:X)) x y) (s y (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) x)) (e778 x y))) (e779 x y))
theorem e781 [Identities X] (x y : X) : (s (R (b x (1:X)) x y) (s y (x*y))) = (K (s y (x*y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e9 x (s y (x*y))))) (e780 x y)))
theorem e782 [Identities X] (x y : X) : ((K (s x (y*x)) y)*(s x (y*x))) = (R (b y (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s x (y*x)))) (e781 y x))) (e17 (R (b y (1:X)) y x) (s x (y*x))))
theorem e783 [Identities X] (x y : X) : (s ((K x y)*(s (1:X) y)) (K x y)) = (s (1:X) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*(s (1:X) y)) (K x y))) (e94 y x))) (e400 (s (1:X) y) (K x y) (s (1:X) y)))
theorem e784 [Identities X] (x y z u : X) : (b (R (s (x*y) x) z u) (x*(R y z u))) = x :=
  (e117 (R (s (x*y) x) z u) x (x*(R y z u)) (e57 x y z u))
theorem e785 [Identities X] (x y z u : X) : (b (R (s (1:X) x) y z) ((K u x)*(R (s (1:X) x) y z))) = (K u x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j y z) ((K u x)*(R (s (1:X) x) y z)))) (e783 u x))) (e784 (K u x) (s (1:X) x) y z))
theorem e786 [Identities X] (x y z u : X) : (T (K x y) (R (s (1:X) y) z u)) = (K x y) :=
  (Eq.trans (e13 (K x y) (R (s (1:X) y) z u)) (e785 y z u x))
theorem e787 [Identities X] (x y z : X) : (T (K x y) (s z (y*z))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e293 y z))) (e786 x y y z))
theorem e788 [Identities X] (x y z : X) : ((K x y)*(s z (y*z))) = ((s z (y*z))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s z (y*z))*j)) (e787 x y z))) (e23 (s z (y*z)) (K x y))))
theorem e789 [Identities X] (x y : X) : ((s x (y*x))*(K (s x (y*x)) y)) = (R (b y (1:X)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e782 x y)) (e788 (s x (y*x)) y x)))
theorem e790 [Identities X] (x y : X) : (K (s (1:X) (s x y)) ((s y x)*(s x y))) = (1:X) :=
  (e0 (s (1:X) (s x y)) ((s y x)*(s x y)) (e762 x y))
theorem e791 [Identities X] (x y : X) : (K (s (1:X) x) ((s y (x*y))*(s (x*y) y))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) j) ((s y (x*y))*(s (x*y) y)))) (e15 x y))) (e790 (x*y) y))
theorem e792 [Identities X] (x y : X) : (K (s (1:X) x) ((s y (x*y))*x)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) x) ((s y (x*y))*j))) (e15 x y))) (e791 x y))
theorem e793 [Identities X] (x y : X) : (T (s (1:X) x) ((s y (x*y))*x)) = (s (1:X) x) :=
  (e627 (s (1:X) x) ((s y (x*y))*x) (e792 x y))
theorem e794 [Identities X] (x y z : X) : ((s (1:X) x)*(x*(R (b x (1:X)) y z))) = (R (s (1:X) x) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e769 x y z))) (e3 (s (1:X) x) (R (s (1:X) x) y z)))
theorem e795 [Identities X] (x y : X) : ((s (1:X) x)*((s y (x*y))*x)) = (R (s (1:X) x) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (Eq.symm (e295 y x)))) (e794 x x y))
theorem e796 [Identities X] (x y : X) : ((s (1:X) x)*((s y (x*y))*x)) = (s y (x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e795 x y))) (e293 x y))
theorem e797 [Identities X] (x y : X) : (b ((s x (y*x))*y) (s x (y*x))) = (T (s (1:X) y) ((s x (y*x))*y)) :=
  (Eq.symm (Eq.trans (e13 (s (1:X) y) ((s x (y*x))*y)) (congrArg (fun j : X => (b ((s x (y*x))*y) j)) (e796 y x))))
theorem e798 [Identities X] (x y : X) : (T (s (1:X) x) ((s y (x*y))*x)) = (L (b x (1:X)) x (s y (x*y))) :=
  (Eq.symm (Eq.trans (e38 x (s y (x*y))) (e797 y x)))
theorem e799 [Identities X] (x y : X) : (L (b x (1:X)) x (s y (x*y))) = (s (1:X) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e793 x y)) (e798 x y)))
theorem e800 [Identities X] (x y : X) : (((s x (y*x))*y)*(s (1:X) y)) = (s x (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s x (y*x))*y)*j)) (e799 y x))) (e113 (s x (y*x)) y))
theorem e801 [Identities X] (x : X) : ((K x (b x (1:X)))*(b x (1:X))) = (s (1:X) x) :=
  (e2 x (s (1:X) x) ((x*(s (1:X) x))*(1:X)) ((K x (b x (1:X)))*(b x (1:X))) (Eq.symm (e11 (x*(s (1:X) x)))) (e648 x (1:X)))
theorem e802 [Identities X] (x y : X) : ((K x y)*(b x (1:X))) = ((b x (1:X))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e518 x y))) (e23 (b x (1:X)) (K x y))))
theorem e803 [Identities X] (x : X) : ((b x (1:X))*(K x (b x (1:X)))) = (s (1:X) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e801 x)) (e802 x (b x (1:X)))))
theorem e804 [Identities X] (x : X) : ((b x (1:X))*(K x (s (1:X) x))) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e144 x)))) (e803 x))
theorem e805 [Identities X] (x : X) : (s (s (1:X) x) (K x (s (1:X) x))) = (b x (1:X)) :=
  (e19 (b x (1:X)) (K x (s (1:X) x)) (s (1:X) x) (e804 x))
theorem e806 (x : X) : (s (s (1:X) x) (K x (s (1:X) x))) = (R (s (1:X) x) x (s (1:X) x)) :=
  (Eq.symm (Eq.trans (e293 x (s (1:X) x)) (congrArg (fun j : X => (s (s (1:X) x) j)) (Eq.symm (e141 x)))))
theorem e807 [Identities X] (x : X) : (R (s (1:X) x) x (s (1:X) x)) = (b x (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e805 x)) (e806 x)))
theorem e808 [Identities X] (x y : X) : (R (s x (y*x)) y (s (1:X) y)) = (R (b y (1:X)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y x)) (e807 y))) (e548 y y (s (1:X) y) x)))
theorem e809 (x y z : X) : (b (R x y z) ((x*y)*z)) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*y)*z))) (Eq.symm (e48 x y z)))) (e97 ((x*y)*z) (y*z)))
theorem e810 [Identities X] (x y : X) : (b (R (b x (1:X)) x y) (((s y (x*y))*x)*(s (1:X) x))) = (x*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((s y (x*y))*x)*(s (1:X) x)))) (e808 y x))) (e809 (s y (x*y)) x (s (1:X) x)))
theorem e811 [Identities X] (x y : X) : (b (R (b x (1:X)) x y) (((s y (x*y))*x)*(s (1:X) x))) = (K x (b x (1:X))) :=
  (Eq.symm (Eq.trans (e166 x) (Eq.symm (e810 x y))))
theorem e812 [Identities X] (x y : X) : (b (R (b x (1:X)) x y) (s y (x*y))) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (b x (1:X)) x y) j)) (e800 y x))) (e811 x y))
theorem e813 [Identities X] (x y : X) : (s x (y*x)) = ((R (b y (1:X)) y x)*(K y (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R (b y (1:X)) y x)*j)) (e812 y x))) (e3 (R (b y (1:X)) y x) (s x (y*x)))))
theorem e814 [Identities X] (x y : X) : ((x*(K (b y (1:X)) y))*y) = ((x*y)*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(K (b y (1:X)) y))*y)) (e15 x y))) (e612 (x*y) y))
theorem e815 (x y z : X) : (s x (s y (b (b z x) y))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e165 y (b z x))))) (e165 x z))
theorem e816 [Identities X] (x y : X) : (K x (b y (s y x))) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (s y x)))) (e17 y x))) (e694 x (s y x)))
theorem e817 [Identities X] (x y z : X) : (K (b (s x y) x) (b z (s z y))) = (K y (b y (1:X))) :=
  (Eq.trans (e729 x y (b z (s z y))) (e816 y z))
theorem e818 [Identities X] (x y : X) : (K (b x y) (b (b x y) (1:X))) = (K (b x y) (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) (b j x))) (e3 x y))) (e694 (b x y) x)))
theorem e819 [Identities X] (x y : X) : ((L (s (1:X) (b x y)) (b x y) x)*(b x y)) = ((b x y)*(b y x)) :=
  (Eq.trans (e178 (1:X) (b x y) (b x y) x) (congrArg (fun j : X => ((b x y)*j)) (e164 x y)))
theorem e820 [Identities X] (x y : X) : ((L (b x y) (b y x) (b x y))*(b y x)) = ((b y x)*(b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y x)*j)) (e580 x y))) (e175 (b y x) (b x y))))
theorem e821 [Identities X] (x y : X) : (L (b x y) (b y x) (b x y)) = (L (s (1:X) (b y x)) (b y x) y) :=
  (e16 (L (s (1:X) (b y x)) (b y x) y) (b y x) ((b y x)*(b x y)) (L (b x y) (b y x) (b x y)) (e819 y x) (e820 x y))
theorem e822 [Identities X] (x y : X) : (L (b x y) (b y x) (b x y)) = (s (1:X) (s (1:X) (b x y))) :=
  (Eq.trans (e821 x y) (e311 y x))
theorem e823 [Identities X] (x y : X) : (L (b (b x y) (1:X)) (b x y) (b y x)) = (s (1:X) (b x y)) :=
  (Eq.trans (e38 (b x y) (b y x)) (e595 y x))
theorem e824 [Identities X] (x y : X) : (b x (y*(L (b y x) (b x y) (b y x)))) = ((b x y)*(s (1:X) (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e823 x y))) (e220 x y (b x y) (b y x))))
theorem e825 [Identities X] (x y : X) : (b x (y*(L (b y x) (b x y) (b y x)))) = (K (b x y) (b (b x y) (1:X))) :=
  (Eq.symm (Eq.trans (e166 (b x y)) (Eq.symm (e824 x y))))
theorem e826 [Identities X] (x y : X) : (x*(L (b x y) (b y x) (b x y))) = (y*(K (b y x) (b (b y x) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e825 y x))) (e3 y (x*(L (b x y) (b y x) (b x y))))))
theorem e827 [Identities X] (x y : X) : (x*(K (b x y) (b (b x y) (1:X)))) = (y*(s (1:X) (s (1:X) (b y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e822 y x))) (e826 y x)))
theorem e828 [Identities X] (x y : X) : (x*(K (b x y) (b y x))) = (y*(s (1:X) (s (1:X) (b y x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e818 x y))) (e827 x y))
theorem e829 [Identities X] (x y : X) : ((s x y)*(K y (b y (1:X)))) = (x*(s (1:X) (s (1:X) (b x (s x y))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e817 x y x))) (e828 (s x y) x))
theorem e830 (x y z u : X) : ((x*y)*z) = (u*(y*z)) → (R x y z) = u :=
  fun h1 => (e18 (R x y z) (y*z) u (Eq.trans (e72 x y z) h1))
theorem e831 [Identities X] (x y z : X) : ((x*(s (1:X) y))*(K (b y (1:X)) y)) = (z*(b y (1:X))) → (R x (s (1:X) y) (K (b y (1:X)) y)) = z :=
  fun h1 => (e830 x (s (1:X) y) (K (b y (1:X)) y) z (Eq.trans h1 (Eq.symm (congrArg (fun j : X => (z*j)) (e46 y)))))
theorem e832 [Identities X] (x y : X) : ((x*(s (1:X) y))*(K (b y (1:X)) y)) = (x*(b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (1:X)))) (e15 x (s (1:X) y)))) (e717 (x*(s (1:X) y)) y)))
theorem e833 [Identities X] (x y : X) : (R x (s (1:X) y) (K (b y (1:X)) y)) = x :=
  (e831 x y x (e832 x y))
theorem e834 [Identities X] (x y : X) : (R x (s (1:X) (s (1:X) y)) (K y (b y (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (s (1:X) (s (1:X) y)) j)) (e730 (1:X) y))) (e833 x (s (1:X) y)))
theorem e835 [Identities X] (x : X) : ((s (1:X) (s (1:X) x))*(x*(s (1:X) x))) = (b (s (1:X) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (s (1:X) x))*(j*(s (1:X) x)))) (e97 (1:X) x))) (e45 (s (1:X) x)))
theorem e836 [Identities X] (x : X) : ((s (1:X) (s (1:X) x))*(x*(s (1:X) x))) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e835 x))) (e97 (1:X) x))
theorem e837 [Identities X] (x : X) : ((s (1:X) (s (1:X) x))*(K x (s (1:X) x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (s (1:X) x))*j)) (Eq.symm (e141 x)))) (e836 x))
theorem e838 [Identities X] (x : X) : ((s (1:X) (s (1:X) x))*(K x (b x (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (s (1:X) x))*j)) (e144 x))) (e837 x))
theorem e839 [Identities X] (x y : X) : (R (s x (s (1:X) (s (1:X) y))) (s (1:X) (s (1:X) y)) (K y (b y (1:X)))) = (s (x*(K y (b y (1:X)))) y) :=
  (Eq.trans (e49 x (s (1:X) (s (1:X) y)) (K y (b y (1:X)))) (congrArg (fun j : X => (s (x*(K y (b y (1:X)))) j)) (e838 y)))
theorem e840 [Identities X] (x y : X) : (s (x*(K y (b y (1:X)))) y) = (s x (s (1:X) (s (1:X) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e834 (s x (s (1:X) (s (1:X) y))) y)) (e839 x y)))
theorem e841 [Identities X] (x y : X) : ((x*y)*(y*(L (b y (1:X)) y (s (1:X) y)))) = ((x*(y*(s (1:X) y)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*j))*y)) (e39 y))) (e616 x y y (s (1:X) y))))
theorem e842 [Identities X] (x y : X) : ((x*(y*(s (1:X) y)))*y) = ((x*y)*(y*(s (1:X) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(y*j))) (e39 y))) (e841 x y)))
theorem e843 [Identities X] (x y : X) : ((x*(K y (b y (1:X))))*y) = ((x*y)*(y*(s (1:X) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*y)) (Eq.symm (e166 y)))) (e842 x y))
theorem e844 [Identities X] (x y : X) : ((x*(K y (b y (1:X))))*y) = ((x*y)*(K y (b y (1:X)))) :=
  (Eq.trans (e843 x y) (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e166 y))))
theorem e845 [Identities X] (x y : X) : (s (x*(K y (b y (1:X)))) y) = ((s x y)*(K y (b y (1:X)))) :=
  (Eq.symm (e16 (s (x*(K y (b y (1:X)))) y) y (((s x y)*y)*(K y (b y (1:X)))) ((s x y)*(K y (b y (1:X)))) (e401 x (K y (b y (1:X))) y y) (e844 (s x y) y)))
theorem e846 [Identities X] (x y : X) : ((s x y)*(K y (b y (1:X)))) = (s x (s (1:X) (s (1:X) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e840 x y)) (e845 x y)))
theorem e847 [Identities X] (x y : X) : (x*(s (1:X) (s (1:X) (b x (s x y))))) = (s x (s (1:X) (s (1:X) y))) :=
  (Eq.trans (Eq.symm (e829 x y)) (e846 x y))
theorem e848 [Identities X] (x y : X) : (s (1:X) (s (1:X) (b x (s x y)))) = (b x (s x (s (1:X) (s (1:X) y)))) :=
  (Eq.symm (e117 x (s (1:X) (s (1:X) (b x (s x y)))) (s x (s (1:X) (s (1:X) y))) (e847 x y)))
theorem e849 [Identities X] (x y : X) : (b (b x (s x (s (1:X) (s (1:X) y)))) (1:X)) = (s (1:X) (b x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e848 x y))) (e97 (1:X) (s (1:X) (b x (s x y)))))
theorem e850 [Identities X] (x y : X) : (s (1:X) (b x (s x (b (b y (1:X)) (1:X))))) = (b (b x (s x y)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (s x j)) (1:X))) (e815 (1:X) (1:X) y))) (e849 x (b (b y (1:X)) (1:X)))))
theorem e851 [Identities X] (x y : X) : (x*(b (b (b x (s x y)) (1:X)) (1:X))) = (s x (b (b y (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j (1:X)))) (e850 x y))) (e711 x (1:X) (s x (b (b y (1:X)) (1:X)))))
theorem e852 [Identities X] (x y : X) : (T (b x y) (b y x)) = (b (b (b x y) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) (b j x))) (e3 x y))) (e686 (b x y) x))
theorem e853 [Identities X] (x y : X) : (T (b x (s x y)) y) = (b (b (b x (s x y)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (s x y)) j)) (e97 x y))) (e852 x (s x y)))
theorem e854 [Identities X] (x y : X) : ((s x y)*(K (b y (1:X)) y)) = (x*(b (b (b x (s x y)) (1:X)) (1:X))) :=
  (Eq.trans (e608 x y) (congrArg (fun j : X => (x*j)) (e853 x y)))
theorem e855 [Identities X] (x y : X) : ((x*(b (b (b x (s x y)) (1:X)) (1:X)))*y) = (x*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e854 x y))) (e612 x y))
theorem e856 [Identities X] (x y : X) : ((s x (b (b y (1:X)) (1:X)))*y) = (x*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e851 x y))) (e855 x y))
theorem e857 [Identities X] (x y : X) : (s (x*y) (b (b y (1:X)) (1:X))) = (x*(K (b y (1:X)) y)) :=
  (e16 (x*(K (b y (1:X)) y)) y ((x*y)*(K (b y (1:X)) y)) (s (x*y) (b (b y (1:X)) (1:X))) (e814 x y) (e856 (x*y) y))
theorem e858 [Identities X] (x y : X) : ((x*(K (b y (1:X)) y))*(b (b y (1:X)) (1:X))) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b y (1:X)) (1:X)))) (e857 x y))) (e17 (x*y) (b (b y (1:X)) (1:X))))
theorem e859 [Identities X] (x y z : X) : ((x*y)*(K (b z (s z (b (x*y) x))) z)) = (x*(T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T j z))) (e9 x y))) (e255 x (x*y) z)))
theorem e860 [Identities X] (x y : X) : ((x*y)*(K (b (b (x*y) x) (1:X)) (b (x*y) x))) = (x*(T y (b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(K (b (b (x*y) x) j) (b (x*y) x)))) (e299 (b (x*y) x)))) (e859 x y (b (x*y) x)))
theorem e861 [Identities X] (x y : X) : ((x*y)*(K y (b (x*y) x))) = (x*(T y (b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e346 x y))) (e860 x y))
theorem e862 [Identities X] (x y : X) : ((x*y)*(K y (b y (1:X)))) = (x*(T y (b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e694 y x))) (e861 x y))
theorem e863 [Identities X] (x y : X) : ((x*y)*(K y (b y (1:X)))) = (x*(b (b y (1:X)) (1:X))) :=
  (Eq.trans (e862 x y) (congrArg (fun j : X => (x*j)) (e686 y x)))
theorem e864 [Identities X] (x y : X) : ((x*(K y (b y (1:X))))*y) = (x*(b (b y (1:X)) (1:X))) :=
  (Eq.trans (e844 x y) (e863 x y))
theorem e865 [Identities X] (x y : X) : ((x*(K (b y (1:X)) y))*(K y (b y (1:X)))) = x :=
  (e16 x y ((x*(K (b y (1:X)) y))*(b (b y (1:X)) (1:X))) ((x*(K (b y (1:X)) y))*(K y (b y (1:X)))) (Eq.symm (e858 x y)) (e864 (x*(K (b y (1:X)) y)) y))
theorem e866 [Identities X] (x y : X) : ((s x (y*x))*(K (b y (1:X)) y)) = (R (b y (1:X)) y x) :=
  (e16 (R (b y (1:X)) y x) (K y (b y (1:X))) (s x (y*x)) ((s x (y*x))*(K (b y (1:X)) y)) (Eq.symm (e813 x y)) (e865 (s x (y*x)) y))
theorem e867 [Identities X] (x y : X) : ((s x (y*x))*(K (s (1:X) y) y)) = (R (b y (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (y*x))*j)) (Eq.symm (e567 y)))) (e866 x y))
theorem e868 [Identities X] (x y : X) : (K (s x (y*x)) y) = (K (s (1:X) y) y) :=
  (Eq.symm (e2 (s x (y*x)) (K (s x (y*x)) y) (R (b y (1:X)) y x) (K (s (1:X) y) y) (e789 x y) (e867 x y)))
theorem e869 [Identities X] (x y : X) : (K (s (1:X) (s x y)) (s x y)) = (K (s y x) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s y j) (s x y))) (e17 x y))) (e868 y (s x y))))
theorem e870 [Identities X] (x y : X) : (K (b (s x y) (1:X)) (s x y)) = (K (s y x) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e869 x y)) (e567 (s x y))))
theorem e871 [Identities X] (x y : X) : (K (b (s x (y*x)) (1:X)) (s x (y*x))) = (K y (s x (y*x))) :=
  (Eq.trans (e870 x (y*x)) (congrArg (fun j : X => (K j (s x (y*x)))) (e15 y x)))
theorem e872 [Identities X] (x y z : X) : (T x (x*(R (b x (1:X)) y z))) = x :=
  (e25 (x*(R (b x (1:X)) y z)) x x (e736 x y z))
theorem e873 [Identities X] (x y : X) : (T x ((s y (x*y))*x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e295 y x)))) (e872 x x y))
theorem e874 (x y z u w : X) : (x*(y*(b y z))) = (u*w) → (b u (x*z)) = w :=
  fun h1 => (e24 u (b u (x*z)) w (Eq.trans (e415 u x z y) h1))
theorem e875 [Identities X] (x y z : X) : (b x ((T x y)*z)) = ((T x y)*(b x z)) :=
  (e874 (T x y) x z x ((T x y)*(b x z)) (e156 x y (b x z)))
theorem e876 [Identities X] (x y : X) : (((T x (y*x))*y)*x) = ((T x y)*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (e137 x y))) (e72 (T x (y*x)) y x)))
theorem e877 [Identities X] (x y : X) : (b x ((T x y)*(y*x))) = (T ((T x (y*x))*y) x) :=
  (Eq.symm (Eq.trans (e13 ((T x (y*x))*y) x) (congrArg (fun j : X => (b x j)) (e876 x y))))
theorem e878 [Identities X] (x y : X) : (T ((T x (y*x))*y) x) = ((T x y)*(b x (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e875 x y (y*x))) (e877 x y)))
theorem e879 [Identities X] (x y : X) : (T ((T x (y*x))*y) x) = ((T x y)*(T y x)) :=
  (Eq.trans (e878 x y) (congrArg (fun j : X => ((T x y)*j)) (Eq.symm (e13 y x))))
theorem e880 [Identities X] (x y : X) : ((T x (s y (x*y)))*(T (s y (x*y)) x)) = (T (x*(s y (x*y))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*(s y (x*y))) x)) (e873 x y))) (e879 x (s y (x*y)))))
theorem e881 [Identities X] (x y : X) : ((T x (s y (x*y)))*(R (b x (1:X)) x y)) = (T (x*(s y (x*y))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (s y (x*y)))*j)) (e294 y x))) (e880 x y))
theorem e882 [Identities X] (x y : X) : ((T x (s y (x*y)))*(R (b x (1:X)) x y)) = (x*(s y (x*y))) :=
  (Eq.trans (e881 x y) (e745 x y))
theorem e883 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(T (b (x*(s (1:X) x)) y) z)) = (x*((s (1:X) x)*(T (b (s (1:X) x) (b x y)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b (x*(s (1:X) x)) y) z))) (Eq.symm (e166 x)))) (e357 x (s (1:X) x) y z))
theorem e884 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(T (b (K x (b x (1:X))) y) z)) = (x*((s (1:X) x)*(T (b (s (1:X) x) (b x y)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*(T (b j y) z))) (Eq.symm (e166 x)))) (e883 x y z))
theorem e885 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(T (b (K x (b x (1:X))) y) z)) = (x*(s (T ((b x y)*x) z) x)) :=
  (Eq.trans (e884 x y z) (congrArg (fun j : X => (x*j)) (e102 x (b x y) z)))
theorem e886 [Identities X] (x y : X) : ((K x (b x (1:X)))*(T (b (K x (b x (1:X))) y) x)) = (T y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e885 x y x))) (e739 x y))
theorem e887 [Identities X] (x y z : X) : (x*(T (b x (y*x)) z)) = ((T y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T j z))) (e13 y x))) (e99 x y z))
theorem e888 [Identities X] (x y : X) : (T (x*(K y (b y (1:X)))) y) = ((T x y)*(K y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (e886 y (x*(K y (b y (1:X)))))) (e887 (K y (b y (1:X))) x y))
theorem e889 [Identities X] (x y : X) : (T ((s x y)*(K y (b y (1:X)))) y) = ((b y x)*(K y (b y (1:X)))) :=
  (Eq.trans (e888 (s x y) y) (congrArg (fun j : X => (j*(K y (b y (1:X))))) (e43 x y)))
theorem e890 [Identities X] (x y : X) : (T ((s x y)*(K y (b y (1:X)))) y) = (b y (x*(K y (b y (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e845 x y))) (e43 (x*(K y (b y (1:X)))) y))
theorem e891 [Identities X] (x y : X) : (b x (y*(K x (b x (1:X))))) = ((b x y)*(K x (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e889 y x)) (e890 y x)))
theorem e892 [Identities X] (x y : X) : (x*((b x y)*(K x (b x (1:X))))) = (y*(K x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e891 x y))) (e3 x (y*(K x (b x (1:X))))))
theorem e893 [Identities X] (x y : X) : ((x*y)*(K x (b x (1:X)))) = (x*(y*(K x (b x (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*(K x (b x (1:X)))))) (e9 x y))) (e892 x (x*y))))
theorem e894 [Identities X] (x y : X) : (R x y (K x (b x (1:X)))) = x :=
  (e830 x y (K x (b x (1:X))) x (e893 x y))
theorem e895 [Identities X] (x y z : X) : (R (T x y) z (K x (b x (1:X)))) = (T x y) :=
  (Eq.trans (e55 x y z (K x (b x (1:X)))) (congrArg (fun j : X => (T j y)) (e894 x z)))
theorem e896 [Identities X] (x y : X) : (b (x*(K y (b y (1:X)))) ((x*y)*(K y (b y (1:X))))) = y :=
  (e117 (x*(K y (b y (1:X)))) y ((x*y)*(K y (b y (1:X)))) (e844 x y))
theorem e897 (x y z : X) : (T (R (s x y) y z) (y*z)) = (b (y*z) (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (y*z))) (Eq.symm (e49 x y z)))) (e43 (x*z) (y*z)))
theorem e898 [Identities X] (x y z u w : X) : (T (T (R x y z) u) w) = (T (R (T x w) y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (Eq.symm (e55 x w y z)))) (e63 (R x y z) w u)))
theorem e899 [Identities X] (x y z u w : X) : (R (T (T x y) z) u w) = (T (T (R x u w) z) y) :=
  (Eq.trans (e55 (T x y) z u w) (Eq.symm (e898 x u w z y)))
theorem e900 [Identities X] (x y z u : X) : (R (T (T (s x y) z) (y*u)) y u) = (T (b (y*u) (x*u)) z) :=
  (Eq.trans (e899 (s x y) z (y*u) y u) (congrArg (fun j : X => (T j z)) (e897 x y u)))
theorem e901 [Identities X] (x y z : X) : (T (b (x*y) ((x*z)*y)) x) = (R (T z (x*y)) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T j (x*y)) x y)) (e53 x z))) (e900 (x*z) x x y)))
theorem e902 [Identities X] (x y : X) : (R (T x (y*(K x (b x (1:X))))) y (K x (b x (1:X)))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e896 y x))) (e901 y (K x (b x (1:X))) x)))
theorem e903 [Identities X] (x y : X) : (T x (y*(K x (b x (1:X))))) = (T x y) :=
  (Eq.trans (Eq.symm (e895 x (y*(K x (b x (1:X)))) y)) (e902 x y))
theorem e904 [Identities X] (x y : X) : (T x (R (b x (1:X)) x y)) = (T x (s y (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e813 y x)))) (e903 x (R (b x (1:X)) x y))))
theorem e905 (x y : X) : (b (x*y) ((T x y)*y)) = (K (T x y) y) :=
  (Eq.symm (Eq.trans (e5 (T x y) y) (congrArg (fun j : X => (b j ((T x y)*y))) (e23 y x))))
theorem e906 [Identities X] (x y : X) : (b (x*(R (b x (1:X)) x y)) ((T x (s y (x*y)))*(R (b x (1:X)) x y))) = (K (T x (R (b x (1:X)) x y)) (R (b x (1:X)) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(R (b x (1:X)) x y)) (j*(R (b x (1:X)) x y)))) (e904 x y))) (e905 x (R (b x (1:X)) x y)))
theorem e907 [Identities X] (x y : X) : (b (x*(R (b x (1:X)) x y)) (x*(s y (x*y)))) = (K (T x (R (b x (1:X)) x y)) (R (b x (1:X)) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(R (b x (1:X)) x y)) j)) (e882 x y))) (e906 x y))
theorem e908 [Identities X] (x y : X) : (b (x*(R (b x (1:X)) x y)) (x*(s y (x*y)))) = (K x (s y (x*y))) :=
  (Eq.symm (Eq.trans (e5 x (s y (x*y))) (congrArg (fun j : X => (b j (x*(s y (x*y))))) (e295 y x))))
theorem e909 [Identities X] (x y : X) : (K (T x (R (b x (1:X)) x y)) (R (b x (1:X)) x y)) = (K x (s y (x*y))) :=
  (Eq.trans (Eq.symm (e907 x y)) (e908 x y))
theorem e910 (x y : X) : (R (s x y) y (b y (1:X))) = (x*(b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e49 x y (b y (1:X))))) (e312 (x*(b y (1:X))) y))
theorem e911 [Identities X] (x y z u : X) : (R (R (s x y) z u) y (b y (1:X))) = (R (x*(b y (1:X))) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e910 x y))) (e547 (s x y) y (b y (1:X)) z u)))
theorem e912 [Identities X] (x y z u : X) : (((R (s x y) z u)*y)*(b y (1:X))) = (R (x*(b y (1:X))) z u) :=
  (Eq.trans (e314 (R (s x y) z u) y) (e911 x y z u))
theorem e913 [Identities X] (x y z u : X) : ((x*(R (b x y) z u))*(b x (1:X))) = (R (y*(b x (1:X))) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e546 y x z u))) (e912 y x z u))
theorem e914 [Identities X] (x y z u : X) : (s (R (x*(b y (1:X))) z u) (b y (1:X))) = (y*(R (b y x) z u)) :=
  (e19 (y*(R (b y x) z u)) (b y (1:X)) (R (x*(b y (1:X))) z u) (e913 y x z u))
theorem e915 [Identities X] (x y z : X) : (s (R (b x (1:X)) y z) (b x (1:X))) = (x*(R (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R j y z) (b x (1:X)))) (e8 (b x (1:X))))) (e914 (1:X) x y z))
theorem e916 [Identities X] (x y : X) : (K (b x (s x (b y (1:X)))) x) = (b y (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e122 x (b y (1:X))))) (e249 y x))
theorem e917 [Identities X] (x y z : X) : (K (b (R (b x (1:X)) y z) (x*(R (b x (1:X)) y z))) (R (b x (1:X)) y z)) = (b x (T x (R (b x (1:X)) y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (R (b x (1:X)) y z) j) (R (b x (1:X)) y z))) (e915 x y z))) (e916 (R (b x (1:X)) y z) x))
theorem e918 [Identities X] (x y z : X) : (K (T x (R (b x (1:X)) y z)) (R (b x (1:X)) y z)) = (b x (T x (R (b x (1:X)) y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (R (b x (1:X)) y z))) (Eq.symm (e13 x (R (b x (1:X)) y z))))) (e917 x y z))
theorem e919 [Identities X] (x y : X) : (K (T x (R (b x (1:X)) x y)) (R (b x (1:X)) x y)) = (b x (T x (s y (x*y)))) :=
  (Eq.trans (e918 x x y) (congrArg (fun j : X => (b x j)) (e904 x y)))
theorem e920 [Identities X] (x y : X) : (b x (T x (s y (x*y)))) = (K x (s y (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e909 x y)) (e919 x y)))
theorem e921 [Identities X] (x y z u w : X) : ((R (R x y z) u w)*(y*z)) = (((R x u w)*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e547 x u w y z))) (e72 (R x u w) y z))
theorem e922 [Identities X] (x y z u w : X) : ((R (s (x*y) (z*y)) u w)*(z*y)) = (((R (s x z) u w)*z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j u w)*(z*y))) (e49 x z y))) (e921 (s x z) z y u w))
theorem e923 [Identities X] (x y z u w : X) : ((x*y)*(R (b (x*y) (z*y)) u w)) = (((R (s z x) u w)*x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e922 z y x u w)) (e546 (z*y) (x*y) u w)))
theorem e924 [Identities X] (x y z u w : X) : ((x*y)*(R (b (x*y) (z*y)) u w)) = ((x*(R (b x z) u w))*y) :=
  (Eq.trans (e923 x y z u w) (congrArg (fun j : X => (j*y)) (e546 z x u w)))
theorem e925 [Identities X] (x y z u : X) : ((x*(R (b x (x*y)) z u))*y) = ((x*y)*(R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(R j z u))) (e9 (x*y) y))) (e924 x y (x*y) z u)))
theorem e926 [Identities X] (x y z u : X) : ((x*(R y z u))*y) = ((x*y)*(R y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(R j z u))*y)) (e9 x y))) (e925 x y z u))
theorem e927 [Identities X] (x y z : X) : ((s (1:X) x)*(R x y z)) = (s (R x y z) x) :=
  (e16 (s (R x y z) x) x (((s (1:X) x)*x)*(R x y z)) ((s (1:X) x)*(R x y z)) (e131 (R x y z) x x) (e926 (s (1:X) x) x y z))
theorem e928 [Identities X] (x y z u : X) : (s (R x y z) x) = ((R x y z)*u) → (T (s (1:X) x) (R x y z)) = u :=
  fun h1 => (e25 (R x y z) u (s (1:X) x) (Eq.trans (Eq.symm h1) (Eq.symm (e927 x y z))))
theorem e929 [Identities X] (x y : X) : (L (b x (1:X)) x (R (s (1:X) x) x y)) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x j)) (Eq.symm (e293 x y)))) (e799 x y))
theorem e930 [Identities X] (x y : X) : (s (R (s (1:X) x) x y) (s (1:X) x)) = ((R (s (1:X) x) x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R (s (1:X) x) x y) j)) (e929 x y))) (e349 (R (s (1:X) x) x y) x))
theorem e931 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) x)) (R (s (1:X) x) x y)) = x :=
  (e928 (s (1:X) x) x y x (e930 x y))
theorem e932 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) x)) (s y (x*y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) (s (1:X) x)) j)) (e293 x y))) (e931 x y))
theorem e933 [Identities X] (x y : X) : (T x (s y (x*y))) = (T x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e932 x y))) (e127 x (s y (x*y)))))
theorem e934 [Identities X] (x y : X) : (b x (T x (s y (x*y)))) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e933 x y)))) (e573 x))
theorem e935 [Identities X] (x y : X) : (K x (s y (x*y))) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (e920 x y)) (e934 x y))
theorem e936 [Identities X] (x y : X) : (K (b (s x (y*x)) (1:X)) (s x (y*x))) = (K y (b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e871 x y))) (e935 y x))
theorem e937 [Identities X] (x y z : X) : (((s x y)*(T (b (s x y) (1:X)) z))*y) = (x*(T (b x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e756 x y z)))) (e17 (x*(T (b x y) z)) y))
theorem e938 [Identities X] (x y z : X) : ((K (b x (s x (s y z))) x)*z) = (y*(T (b y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (Eq.symm (e122 x (s y z))))) (e937 y z x))
theorem e939 [Identities X] (x y : X) : ((K (b (s x y) (1:X)) (s x y))*y) = (x*(T (b x y) (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b (s x y) j) (s x y))*y)) (e299 (s x y)))) (e938 (s x y) x y))
theorem e940 [Identities X] (x y : X) : ((K (b (s x (y*x)) (1:X)) (s x (y*x)))*(y*x)) = ((T y (s x (y*x)))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e939 x (y*x)))) (e887 x y (s x (y*x))))
theorem e941 [Identities X] (x y : X) : ((K (b (s x (y*x)) (1:X)) (s x (y*x)))*(y*x)) = ((T y (b y (1:X)))*x) :=
  (Eq.trans (e940 x y) (congrArg (fun j : X => (j*x)) (e933 y x)))
theorem e942 [Identities X] (x y : X) : ((K x (b x (1:X)))*(x*y)) = ((T x (b x (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*y))) (e936 y x))) (e941 y x))
theorem e943 [Identities X] (x y : X) : ((K x (b x (1:X)))*(x*y)) = ((b (b x (1:X)) (1:X))*y) :=
  (Eq.trans (e942 x y) (congrArg (fun j : X => (j*y)) (e145 x (1:X))))
theorem e944 [Identities X] (x y : X) : ((K x (b x (1:X)))*y) = (y*(K x (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e576 x y))) (e23 y (K x (b x (1:X))))))
theorem e945 [Identities X] (x y : X) : ((x*y)*(K x (b x (1:X)))) = ((b (b x (1:X)) (1:X))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e943 x y)) (e944 x (x*y))))
theorem e946 [Identities X] (x y z : X) : (s (x*(T (T y x) z)) x) = (T y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e63 y z x))) (e65 x (T y z)))
theorem e947 [Identities X] (x y z : X) : (s ((s x y)*(T y z)) (s x y)) = (T (s x (s x y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((s x y)*(T j z)) (s x y))) (e126 x y))) (e946 (s x y) (s x (s x y)) z))
theorem e948 [Identities X] (x y : X) : (b (s (1:X) x) (s (T x y) x)) = (T x y) :=
  (e117 (s (1:X) x) (T x y) (s (T x y) x) (e104 x y))
theorem e949 [Identities X] (x y : X) : (b (s (1:X) x) (T (s (1:X) x) y)) = (x*(T (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e42 x y))) (e274 x (T (b x (1:X)) y)))
theorem e950 [Identities X] (x y : X) : (b (x*(T (b x (1:X)) y)) (b (s (1:X) x) (1:X))) = (b (T (s (1:X) x) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (s (1:X) x) (1:X)))) (e949 x y))) (e560 (s (1:X) x) y))
theorem e951 [Identities X] (x y : X) : (b (x*(T (b x (1:X)) y)) x) = (b (T (s (1:X) x) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(T (b x (1:X)) y)) j)) (e97 (1:X) x))) (e950 x y))
theorem e952 [Identities X] (x y : X) : (s x (b (T (s (1:X) x) y) (1:X))) = (x*(T (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e951 x y))) (e165 x (x*(T (b x (1:X)) y))))
theorem e953 [Identities X] (x y : X) : (K (b x (s x (b (s (x*y) x) (1:X)))) x) = (b (s (x*y) x) y) :=
  (Eq.trans (e916 x (s (x*y) x)) (congrArg (fun j : X => (b (s (x*y) x) j)) (e53 x y)))
theorem e954 [Identities X] (x y z : X) : (K (b (s x y) (s (s x y) (b (T (s x (s x y)) z) (1:X)))) (s x y)) = (b (s ((s x y)*(T y z)) (s x y)) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (s x y) (s (s x y) (b j (1:X)))) (s x y))) (e947 x y z))) (e953 (s x y) (T y z)))
theorem e955 [Identities X] (x y : X) : (K (b (s (1:X) x) ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y))) (s (1:X) x)) = (b (s ((s (1:X) x)*(T x y)) (s (1:X) x)) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (s (1:X) x) j) (s (1:X) x))) (e952 (s (1:X) x) y))) (e954 (1:X) x y))
theorem e956 [Identities X] (x y : X) : (b (s ((s (1:X) x)*(T x y)) (s (1:X) x)) (T x y)) = (K (b (s (1:X) x) (s (T x y) x)) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (s (1:X) x) j) (s (1:X) x))) (e103 x y))) (e955 x y)))
theorem e957 [Identities X] (x y : X) : (b (s ((s (1:X) x)*(T x y)) (s (1:X) x)) (T x y)) = (K (T x y) (s (1:X) x)) :=
  (Eq.trans (e956 x y) (congrArg (fun j : X => (K j (s (1:X) x))) (e948 x y)))
theorem e958 [Identities X] (x y : X) : (b (T (s (1:X) (s (1:X) x)) y) (T x y)) = (K (T x y) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x y))) (e947 (1:X) x y))) (e957 x y))
theorem e959 [Identities X] (x y : X) : (b (K (b x (s x y)) x) y) = (b (T (s (1:X) y) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e122 x y)))) (e951 y x))
theorem e960 [Identities X] (x y : X) : (T x (x*(b (y*x) y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (x*j))) (e38 x y))) (e194 x x y))
theorem e961 [Identities X] (x y : X) : (T (T x y) ((T x y)*(b (s (T x y) x) (s (1:X) x)))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x y) ((T x y)*(b j (s (1:X) x))))) (e104 x y))) (e960 (T x y) (s (1:X) x)))
theorem e962 [Identities X] (x y : X) : (T ((T x y)*(b (s (T x y) x) (s (1:X) x))) (T x y)) = ((T x y)*(b (s (T x y) x) (s (1:X) x))) :=
  (e1 (T x y) ((T x y)*(b (s (T x y) x) (s (1:X) x))) (e961 x y))
theorem e963 [Identities X] (x y : X) : (T ((T x y)*(b (s (T x y) x) (s (1:X) x))) (T x y)) = ((T x y)*(b (K (b y (s y (s (1:X) x))) y) (s (1:X) x))) :=
  (Eq.trans (e962 x y) (congrArg (fun j : X => ((T x y)*(b j (s (1:X) x)))) (Eq.symm (e123 y x))))
theorem e964 [Identities X] (x y : X) : ((T x y)*(b (K (b y (s y (s (1:X) x))) y) (s (1:X) x))) = ((T x y)*(b (s (T x y) x) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (e963 x y)) (e962 x y))
theorem e965 [Identities X] (x y : X) : ((T x y)*(b (T (s (1:X) (s (1:X) x)) y) (1:X))) = ((T x y)*(b (s (T x y) x) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e959 y (s (1:X) x)))) (e964 x y))
theorem e966 [Identities X] (x y : X) : (x*(b (s (y*x) y) (1:X))) = (b (s (y*x) y) x) :=
  (e2 (s (y*x) y) (b (s (y*x) y) x) (x*((s (y*x) y)*(b (s (y*x) y) (1:X)))) (x*(b (s (y*x) y) (1:X))) (e36 (s (y*x) y) x (s (y*x) y)) (e411 y x (b (s (y*x) y) (1:X))))
theorem e967 [Identities X] (x y z : X) : (b (s ((s x y)*(T y z)) (s x y)) (T y z)) = ((T y z)*(b (T (s x (s x y)) z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T y z)*(b j (1:X)))) (e947 x y z))) (e966 (T y z) (s x y))))
theorem e968 [Identities X] (x y z : X) : ((T x y)*(b (T (s z (s z x)) y) (1:X))) = (b (T (s z (s z x)) y) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x y))) (e947 z x y))) (e967 z x y)))
theorem e969 [Identities X] (x y : X) : ((T x y)*(b (s (T x y) x) (s (1:X) x))) = (b (T (s (1:X) (s (1:X) x)) y) (T x y)) :=
  (Eq.trans (Eq.symm (e965 x y)) (e968 x y (1:X)))
theorem e970 [Identities X] (x y : X) : (b (T (s (1:X) (s (1:X) x)) y) (T x y)) = (K (T x y) (b (T x y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e503 x y)) (e969 x y)))
theorem e971 [Identities X] (x y : X) : (K (T x y) (b (T x y) (1:X))) = (K (T x y) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e958 x y)) (e970 x y)))
theorem e972 (x : X) : (b (b x (1:X)) (K (b x (1:X)) x)) = x :=
  (e117 (b x (1:X)) x (K (b x (1:X)) x) (Eq.symm (e27 x)))
theorem e973 [Identities X] (x : X) : (T x ((b x (1:X))*x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e23 x (b x (1:X))))) (e486 x x))
theorem e974 [Identities X] (x : X) : (R x (b x (1:X)) x) = (T x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b x (1:X)) x)) (e973 x))) (e137 x (b x (1:X))))
theorem e975 [Identities X] (x : X) : (b (T x (b x (1:X))) x) = ((b x (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e974 x))) (e414 x x))
theorem e976 [Identities X] (x : X) : (b (b (b x (1:X)) (1:X)) x) = ((b x (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e145 x (1:X)))) (e975 x))
theorem e977 [Identities X] (x : X) : (b (b (b x (1:X)) (1:X)) x) = (K (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (e27 x) (Eq.symm (e976 x))))
theorem e978 [Identities X] (x : X) : ((b (b x (1:X)) (1:X))*(K (b x (1:X)) x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x (1:X)) (1:X))*j)) (e977 x))) (e3 (b (b x (1:X)) (1:X)) x))
theorem e979 [Identities X] (x : X) : ((K (b x (1:X)) x)*(b (b x (1:X)) (1:X))) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e802 (b x (1:X)) x))) (e978 x))
theorem e980 [Identities X] (x y z : X) : (R (s (x*(s y z)) x) z (b z (1:X))) = (s (x*(y*(b z (1:X)))) x) :=
  (Eq.trans (e58 x (s y z) z (b z (1:X))) (congrArg (fun j : X => (s (x*j) x)) (e910 y z)))
theorem e981 [Identities X] (x y z : X) : (s (R (s (x*(s y z)) x) z (b z (1:X))) (b z (1:X))) = (z*(s (x*(b z y)) x)) :=
  (Eq.trans (e315 (s (x*(s y z)) x) z) (e68 x y z))
theorem e982 [Identities X] (x y z : X) : (s (s (x*(y*(b z (1:X)))) x) (b z (1:X))) = (z*(s (x*(b z y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b z (1:X)))) (e980 x y z))) (e981 x y z))
theorem e983 [Identities X] (x y : X) : ((b x (1:X))*(s (y*(b (b x (1:X)) (K (b x (1:X)) x))) y)) = (s (s (y*x) y) (b (b x (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (y*j) y) (b (b x (1:X)) (1:X)))) (e979 x))) (e982 y (K (b x (1:X)) x) (b x (1:X)))))
theorem e984 [Identities X] (x y : X) : (s (s (x*y) x) (b (b y (1:X)) (1:X))) = ((b y (1:X))*(s (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (1:X))*(s (x*j) x))) (e972 y))) (e983 y x)))
theorem e985 [Identities X] (x y : X) : ((b (T x y) (1:X))*(s (y*(T x y)) y)) = (s x (b (b (T x y) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (b (T x y) (1:X)) (1:X)))) (e65 y x))) (e984 y (T x y))))
theorem e986 [Identities X] (x y : X) : (s x (b (b (T x y) (1:X)) (1:X))) = ((b (T x y) (1:X))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T x y) (1:X))*j)) (e65 y x))) (e985 x y)))
theorem e987 [Identities X] (x y : X) : ((b x (1:X))*(s (y*(b (b x (1:X)) (1:X))) y)) = (b x (s (y*x) y)) :=
  (Eq.trans (e334 x (1:X) y) (e412 y x))
theorem e988 [Identities X] (x y : X) : (K x (s (s x (b y (1:X))) x)) = (b y (s (x*y) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e206 x (b y (1:X))))) (e987 y x))
theorem e989 [Identities X] (x y : X) : (K x (s (s x (b (b (T x y) (1:X)) (1:X))) x)) = (b (b (T x y) (1:X)) (s (b (T x y) x) x)) :=
  (Eq.trans (e988 x (b (T x y) (1:X))) (congrArg (fun j : X => (b (b (T x y) (1:X)) (s j x))) (e375 x y)))
theorem e990 [Identities X] (x y : X) : (b (b (T x y) (1:X)) (s (b (T x y) x) x)) = (K x (s ((b (T x y) (1:X))*x) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j x))) (e986 x y))) (e989 x y)))
theorem e991 [Identities X] (x y : X) : (b (b (T x y) (1:X)) (s (b (T x y) x) x)) = (K x (b (T x y) (1:X))) :=
  (Eq.trans (e990 x y) (congrArg (fun j : X => (K x j)) (e15 (b (T x y) (1:X)) x)))
theorem e992 [Identities X] (x y : X) : ((b (T x y) (1:X))*(K x (b (T x y) (1:X)))) = (s (b (T x y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T x y) (1:X))*j)) (e991 x y))) (e3 (b (T x y) (1:X)) (s (b (T x y) x) x)))
theorem e993 [Identities X] (x y : X) : (s (b (T x y) x) (T x (b (T x y) (1:X)))) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T x (b (T x y) (1:X))))) (e375 x y))) (e450 x (b (T x y) (1:X))))
theorem e994 [Identities X] (x y : X) : (s (b (T x y) x) (b (b x (1:X)) (1:X))) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (T x y) x) j)) (e565 x y))) (e993 x y))
theorem e995 [Identities X] (x y : X) : ((s x y)*(b (b y (1:X)) (1:X))) = (x*(K y (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (b y (1:X))))) (e17 x y))) (e863 (s x y) y)))
theorem e996 [Identities X] (x y : X) : ((s x y)*(T y (b y (1:X)))) = (x*(K y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (Eq.symm (e145 y (1:X))))) (e995 x y))
theorem e997 [Identities X] (x y : X) : ((s x (T y (b y (1:X))))*(K y (b y (1:X)))) = (s x y) :=
  (Eq.trans (Eq.symm (e996 (s x (T y (b y (1:X)))) y)) (e403 x y (b y (1:X))))
theorem e998 [Identities X] (x y : X) : ((s x (b (b y (1:X)) (1:X)))*(K y (b y (1:X)))) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*(K y (b y (1:X))))) (e145 y (1:X)))) (e997 x y))
theorem e999 [Identities X] (x y : X) : ((b (T x y) (1:X))*(K x (b x (1:X)))) = (s (b (T x y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (b x (1:X))))) (e994 x y))) (e998 (b (T x y) x) x))
theorem e1000 [Identities X] (x y : X) : (K x (b (T x y) (1:X))) = (K x (b x (1:X))) :=
  (Eq.symm (e2 (b (T x y) (1:X)) (K x (b (T x y) (1:X))) (s (b (T x y) x) x) (K x (b x (1:X))) (e992 x y) (e999 x y)))
theorem e1001 [Identities X] (x y z : X) : (T (K x (b x (1:X))) y) = (K x (b (T x z) (1:X))) :=
  (Eq.trans (e576 x y) (Eq.symm (e1000 x z)))
theorem e1002 [Identities X] (x y z u : X) : (T (K (T x y) (s (1:X) x)) z) = (K (T x y) (b (T (T x y) u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e971 x y))) (e1001 (T x y) z u))
theorem e1003 [Identities X] (x y z u : X) : (K (T x y) (b (T (T x y) z) (1:X))) = (K (T x y) (s (1:X) (T x u))) :=
  (Eq.symm (Eq.trans (e478 x y u) (e1002 x y u z)))
theorem e1004 [Identities X] (x y z : X) : (K (T x y) (b (T x y) (1:X))) = (K (T x y) (s (1:X) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) (b j (1:X)))) (e14 (T x y)))) (e1003 x y (T x y) z))
theorem e1005 [Identities X] (x y : X) : (K (T x y) (b (T x y) (1:X))) = (K (T x y) (b x (1:X))) :=
  (Eq.trans (e1004 x y (b x (1:X))) (congrArg (fun j : X => (K (T x y) j)) (e451 (1:X) x)))
theorem e1006 [Identities X] (x y : X) : (K (T x y) (s (1:X) x)) = (K (T x y) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1005 x y)) (e971 x y)))
theorem e1007 [Identities X] (x y : X) : ((x*y)*(K (T x y) (b (T x y) (1:X)))) = (y*(b (b (T x y) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (T x y) (b (T x y) (1:X))))) (e23 y x))) (e863 y (T x y)))
theorem e1008 [Identities X] (x y : X) : ((x*y)*(K (T x y) (s (1:X) x))) = (y*(b (b (T x y) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e971 x y))) (e1007 x y))
theorem e1009 [Identities X] (x y : X) : ((x*y)*(K (T x y) (s (1:X) x))) = ((b (b x (1:X)) (1:X))*y) :=
  (Eq.trans (Eq.symm (Eq.symm (e1008 x y))) (e564 y x))
theorem e1010 [Identities X] (x y : X) : ((x*y)*(K (T x y) (b x (1:X)))) = ((b (b x (1:X)) (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e1006 x y))) (e1009 x y))
theorem e1011 [Identities X] (x y : X) : (K (T x y) (b x (1:X))) = (K x (b x (1:X))) :=
  (e2 (x*y) (K x (b x (1:X))) ((b (b x (1:X)) (1:X))*y) (K (T x y) (b x (1:X))) (e945 x y) (e1010 x y))
theorem e1012 [Identities X] (x y : X) : (K (T x y) (b (T x y) (1:X))) = (K x (b x (1:X))) :=
  (Eq.trans (e1005 x y) (e1011 x y))
theorem e1013 [Identities X] (x : X) : (b x (K x (b x (1:X)))) = (s (1:X) x) :=
  (e117 x (s (1:X) x) (K x (b x (1:X))) (Eq.symm (e166 x)))
theorem e1014 [Identities X] (x y : X) : (b (T x y) (K x (b x (1:X)))) = (s (1:X) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e1012 x y))) (e1013 (T x y)))
theorem e1015 [Identities X] (x y : X) : (L (b (T x y) (1:X)) x (s (1:X) x)) = ((s (1:X) x)*(b (T x y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e375 x y))) (e31 x (b (T x y) (1:X)))))
theorem e1016 (x y z : X) : (L (b x y) x (s z x)) = (b z ((s z x)*y)) :=
  (Eq.trans (e209 x y (s z x)) (congrArg (fun j : X => (b j ((s z x)*y))) (e17 z x)))
theorem e1017 (x y : X) : (L (b x y) x (s y x)) = (T (s y x) y) :=
  (Eq.symm (Eq.trans (e13 (s y x) y) (Eq.symm (e1016 x y y))))
theorem e1018 [Identities X] (x y : X) : ((T x y)*(L (b (T x y) (1:X)) x (s (1:X) x))) = (T (x*(T (s (1:X) x) (1:X))) y) :=
  (Eq.trans (e499 x y x (s (1:X) x)) (congrArg (fun j : X => (T (x*j) y)) (e1017 x (1:X))))
theorem e1019 [Identities X] (x y : X) : ((T x y)*((s (1:X) x)*(b (T x y) x))) = (T (x*(T (s (1:X) x) (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e1015 x y))) (e1018 x y))
theorem e1020 [Identities X] (x y : X) : ((T x y)*((s (1:X) x)*(b (T x y) x))) = (T (x*(s (1:X) x)) y) :=
  (Eq.trans (e1019 x y) (congrArg (fun j : X => (T (x*j) y)) (e525 (s (1:X) x))))
theorem e1021 [Identities X] (x y : X) : ((T x y)*((s (1:X) x)*(b (T x y) x))) = (T (K x (b x (1:X))) y) :=
  (Eq.trans (e1020 x y) (congrArg (fun j : X => (T j y)) (Eq.symm (e166 x))))
theorem e1022 [Identities X] (x y : X) : (b (T x y) (T (K x (b x (1:X))) y)) = ((s (1:X) x)*(b (T x y) x)) :=
  (e117 (T x y) ((s (1:X) x)*(b (T x y) x)) (T (K x (b x (1:X))) y) (e1021 x y))
theorem e1023 [Identities X] (x y : X) : (b (T x y) (K x (b x (1:X)))) = ((s (1:X) x)*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e576 x y))) (e1022 x y))
theorem e1024 [Identities X] (x y : X) : ((s (1:X) x)*(b (T x y) x)) = (s (b (T x y) x) x) :=
  (Eq.symm (e2 (T x y) ((s (1:X) x)*(b (T x y) x)) (T (x*(s (1:X) x)) y) (s (b (T x y) x) x) (e1020 x y) (e385 x y)))
theorem e1025 [Identities X] (x y : X) : (b (T x y) (K x (b x (1:X)))) = (s (b (T x y) x) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e1023 x y))) (e1024 x y))
theorem e1026 [Identities X] (x y : X) : (s (b (T x y) x) x) = (s (1:X) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1014 x y)) (e1025 x y)))
theorem e1027 [Identities X] (x y : X) : ((s (1:X) (T x y))*x) = (b (T x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e1026 x y))) (e17 (b (T x y) x) x))
theorem e1028 [Identities X] (x y : X) : (s x (T x y)) = (b (T x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1027 x y)) (e394 x y)))
theorem e1029 [Identities X] (x y : X) : ((b (T x y) x)*(T x y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e1028 x y))) (e17 x (T x y)))
theorem e1030 [Identities X] (x y : X) : (T (s (x*y) x) (b y x)) = (b (b y x) (T x y)) :=
  (Eq.trans (e13 (s (x*y) x) (b y x)) (congrArg (fun j : X => (b (b y x) j)) (Eq.symm (e422 x y))))
theorem e1031 [Identities X] (x y : X) : (T (b (b x y) (T y x)) y) = (T x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1030 y x))) (e64 y x (b x y)))
theorem e1032 [Identities X] (x y : X) : (T (b (b x y) (T y x)) y) = (b (b x y) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e1031 x y))) (e145 x y))
theorem e1033 [Identities X] (x y : X) : (s ((L (b x (1:X)) x y)*y) (L (b x (1:X)) x y)) = ((y*x)*(T (L (b x (1:X)) x y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (L (b x (1:X)) x y) y))) (e349 y x))) (e731 y (L (b x (1:X)) x y))))
theorem e1034 [Identities X] (x y : X) : (s ((L (b x (1:X)) x y)*y) (L (b x (1:X)) x y)) = (y*(x*(T (b x (1:X)) y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1033 x y))) (e153 y x (b x (1:X)) y))
theorem e1035 [Identities X] (x y : X) : (T x (T x y)) = x :=
  (e1 (T x y) x (e407 x y))
theorem e1036 [Identities X] (x y : X) : (T (s (x*y) x) y) = (s (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (x*y) x) j)) (e53 x y))) (e1035 (s (x*y) x) x))
theorem e1037 [Identities X] (x y : X) : (T x (s (y*x) y)) = x :=
  (e1 (s (y*x) y) x (e1036 y x))
theorem e1038 [Identities X] (x y : X) : (T x (x*(y*(T (b y (1:X)) x)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e1034 y x))) (e1037 x (L (b y (1:X)) y x)))
theorem e1039 [Identities X] (x y z : X) : (T x (x*(b y (z*(T (b z y) x))))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (x*j))) (e581 y z x))) (e1038 x (b y z)))
theorem e1040 [Identities X] (x y : X) : (T x (x*(b (T x y) ((b y x)*(b (b y x) x))))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (x*(b (T x y) ((b y x)*j))))) (e1032 y x))) (e1039 x (T x y) (b y x)))
theorem e1041 [Identities X] (x y : X) : (T x (x*(b (T x y) x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (x*(b (T x y) j)))) (e3 (b y x) x))) (e1040 x y))
theorem e1042 [Identities X] (x y z : X) : (T (T x y) (x*(b (T x z) x))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1041 x z))) (e63 x (x*(b (T x z) x)) y)))
theorem e1043 [Identities X] (x y z : X) : ((T x y)*(x*(b (T x y) z))) = (x*z) :=
  (Eq.trans (e156 x y (b (T x y) z)) (congrArg (fun j : X => (x*j)) (e3 (T x y) z)))
theorem e1044 [Identities X] (x y z : X) : (T (T x y) (x*(b (T x y) z))) = (b (x*(b (T x y) z)) (x*z)) :=
  (Eq.trans (e13 (T x y) (x*(b (T x y) z))) (congrArg (fun j : X => (b (x*(b (T x y) z)) j)) (e1043 x y z)))
theorem e1045 [Identities X] (x y : X) : (b (x*(b (T x y) x)) (x*x)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1042 x y y)) (e1044 x y x)))
theorem e1046 [Identities X] (x y : X) : (s (x*x) (T x y)) = (x*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*x) j)) (e1045 x y))) (e165 (x*x) (x*(b (T x y) x))))
theorem e1047 [Identities X] (x y z : X) : (x*((T x y)*(T z x))) = ((T x y)*(z*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e23 x z))) (e156 x y (T z x))))
theorem e1048 [Identities X] (x y : X) : ((T x y)*(T (b (T x y) x) x)) = (L x (b (T x y) x) (T x y)) :=
  (e2 x (L x (b (T x y) x) (T x y)) ((T x y)*((b (T x y) x)*x)) ((T x y)*(T (b (T x y) x) x)) (e217 x x (T x y)) (e1047 x y (b (T x y) x)))
theorem e1049 [Identities X] (x y : X) : (s ((b x y)*y) (b x y)) = (x*(T (b x y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b x y) y))) (e165 y x))) (e731 y (b x y))))
theorem e1050 [Identities X] (x y : X) : (T (s ((b (T x y) x)*x) (b (T x y) x)) (s (x*x) (T x y))) = (L x (b (T x y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s ((b (T x y) x)*x) (b (T x y) x)) j)) (Eq.symm (e1046 x y)))) (e176 (b (T x y) x) x))
theorem e1051 [Identities X] (x y : X) : (T ((T x y)*(T (b (T x y) x) x)) (s (x*x) (T x y))) = (L x (b (T x y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s (x*x) (T x y)))) (e1049 (T x y) x))) (e1050 x y))
theorem e1052 [Identities X] (x y : X) : (T (L x (b (T x y) x) (T x y)) (s (x*x) (T x y))) = (L x (b (T x y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s (x*x) (T x y)))) (e1048 x y))) (e1051 x y))
theorem e1053 [Identities X] (x y : X) : (T (L x (b (T x y) x) (T x y)) (x*(b (T x y) x))) = (L x (b (T x y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (L x (b (T x y) x) (T x y)) j)) (e1046 x y))) (e1052 x y))
theorem e1054 [Identities X] (x y : X) : (L (T x (x*(b (T x y) x))) (b (T x y) x) (T x y)) = (L x (b (T x y) x) x) :=
  (Eq.trans (e41 x (x*(b (T x y) x)) (b (T x y) x) (T x y)) (e1053 x y))
theorem e1055 [Identities X] (x y : X) : (L x (b (T x y) x) (T x y)) = (L x (b (T x y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (T x y) x) (T x y))) (e1041 x y))) (e1054 x y))
theorem e1056 [Identities X] (x y : X) : ((T x y)*(T (b (T x y) x) x)) = (L x (b (T x y) x) x) :=
  (Eq.trans (e1048 x y) (e1055 x y))
theorem e1057 [Identities X] (x y z : X) : (s (x*y) (T y z)) = ((s x (T y z))*y) :=
  (e718 x (T y z) y ((s x (T y z))*y) (T y z) (e393 (s x (T y z)) y z))
theorem e1058 [Identities X] (x y : X) : ((s x (T x y))*x) = (x*(b (T x y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1046 x y)) (e1057 x x y)))
theorem e1059 [Identities X] (x y : X) : (T (s x (T x y)) x) = (b (T x y) x) :=
  (e25 x (b (T x y) x) (s x (T x y)) (Eq.symm (e1058 x y)))
theorem e1060 [Identities X] (x y : X) : ((T x y)*(T (b (T x y) x) x)) = ((b (T x y) x)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e1059 x y))) (e100 x (T x y) x)))
theorem e1061 [Identities X] (x y : X) : (L x (b (T x y) x) x) = ((b (T x y) x)*(T x y)) :=
  (Eq.trans (Eq.symm (e1056 x y)) (e1060 x y))
theorem e1062 [Identities X] (x y : X) : (L x (b (T x y) x) x) = x :=
  (Eq.trans (e1061 x y) (e1029 x y))
theorem e1063 [Identities X] (x y z u : X) : (L (T (b (T x y) z) u) (T x y) y) = (T (b (x*y) (y*z)) u) :=
  (Eq.trans (e41 (b (T x y) z) u (T x y) y) (congrArg (fun j : X => (T j u)) (e493 x y z)))
theorem e1064 [Identities X] (x y z u : X) : ((x*y)*(T (b (x*y) (y*z)) u)) = (y*((T x y)*(T (b (T x y) z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e1063 x y z u))) (e494 x y (T (b (T x y) z) u)))
theorem e1065 [Identities X] (x y z : X) : (x*((T y x)*(T (b (T y x) y) z))) = ((y*x)*(T (K x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*(T j z))) (Eq.symm (e5 x y)))) (e1064 y x y z)))
theorem e1066 [Identities X] (x y : X) : (x*(L y (b (T y x) y) (T y x))) = ((y*x)*(T (K x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1048 y x))) (e1065 x y y))
theorem e1067 [Identities X] (x y : X) : (x*(L y (b (T y x) y) y)) = ((y*x)*(T (K x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1055 y x))) (e1066 x y))
theorem e1068 [Identities X] (x y : X) : ((x*y)*(T (K y x) x)) = (y*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e1062 x y))) (e1067 y x)))
theorem e1069 [Identities X] (x y : X) : (T (K x y) y) = (K x y) :=
  (Eq.symm (e734 y x (T (K x y) y) (e1068 y x)))
theorem e1070 [Identities X] (x y : X) : (T x (K y x)) = x :=
  (e1 (K y x) x (e1069 y x))
theorem e1071 [Identities X] (x y : X) : (T x (b x (s (y*x) y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e733 x y))) (e1070 x (b x (s x (b x (s x y))))))
theorem e1072 [Identities X] (x y : X) : (s (s (x*y) x) y) = (b y (s (x*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (x*y) x) j)) (e1071 y x))) (e451 (s (x*y) x) y))
theorem e1073 [Identities X] (x y : X) : (x*(s (s (y*x) y) x)) = (s (y*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e1072 y x)))) (e3 x (s (y*x) y)))
theorem e1074 [Identities X] (x y z u : X) : (s (R (R x (s (1:X) y) y) z u) y) = ((R x z u)*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e547 x z u (s (1:X) y) y))) (e61 (R x z u) y))
theorem e1075 [Identities X] (x y z u w : X) : (s (R (R x (s (1:X) y) y) z u) y) = (w*(s (1:X) y)) → (R x z u) = w :=
  fun h1 => (e18 (R x z u) (s (1:X) y) w (Eq.trans (Eq.symm (e1074 x y z u)) h1))
theorem e1076 [Identities X] (x y : X) : ((s (R x (b y (1:X)) y) y)*(K (b y (1:X)) y)) = (x*(b y (1:X))) :=
  (e16 (x*(b y (1:X))) y ((R x (b y (1:X)) y)*((b y (1:X))*y)) ((s (R x (b y (1:X)) y) y)*(K (b y (1:X)) y)) (Eq.symm (e72 x (b y (1:X)) y)) (e611 (R x (b y (1:X)) y) y))
theorem e1077 [Identities X] (x y z : X) : (x*(K (b y (1:X)) y)) = (z*(b y (1:X))) → (s (R z (b y (1:X)) y) y) = x :=
  fun h1 => (e18 (s (R z (b y (1:X)) y) y) (K (b y (1:X)) y) x (Eq.trans (e1076 z y) (Eq.symm h1)))
theorem e1078 [Identities X] (x y : X) : (s (R x (b y (1:X)) y) y) = (x*(s (1:X) y)) :=
  (e1077 (x*(s (1:X) y)) y x (e832 x y))
theorem e1079 [Identities X] (x y : X) : (R x (s (1:X) y) y) = (R x (b y (1:X)) y) :=
  (Eq.symm (e1075 x y (b y (1:X)) y (R x (s (1:X) y) y) (e1078 (R x (s (1:X) y) y) y)))
theorem e1080 [Identities X] (x y : X) : (R (s x (s (1:X) y)) (b y (1:X)) y) = (x*y) :=
  (Eq.trans (Eq.symm (e1079 (s x (s (1:X) y)) y)) (e52 x y))
theorem e1081 (x y z : X) : (x*(T y (b y z))) = (x*(b (b y z) z)) :=
  (e636 (T y (b y z)) (b (b y z) z) x (e145 y z))
theorem e1082 (x y z : X) : (s (x*(T y (b y z))) (b (b y z) z)) = x :=
  (e16 x (T y (b y z)) ((s (x*(T y (b y z))) (b (b y z) z))*(b (b y z) z)) (s (x*(T y (b y z))) (b (b y z) z)) (Eq.symm (e17 (x*(T y (b y z))) (b (b y z) z))) (e1081 (s (x*(T y (b y z))) (b (b y z) z)) y z))
theorem e1083 [Identities X] (x y : X) : ((x*(T y (b y (1:X))))*(K (b y (1:X)) y)) = (x*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e1082 x y (1:X)))) (e856 (x*(T y (b y (1:X)))) y)))
theorem e1084 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(y*(T x (b x (1:X))))) = (y*x) :=
  (Eq.trans (e579 x (y*(T x (b x (1:X))))) (e1083 y x))
theorem e1085 (x y : X) : (b (x*(s y x)) y) = (K (s y x) x) :=
  (Eq.symm (Eq.trans (e5 (s y x) x) (congrArg (fun j : X => (b (x*(s y x)) j)) (e17 y x))))
theorem e1086 [Identities X] (x : X) : (b (K x (b x (1:X))) (1:X)) = (K (s (1:X) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e166 x)))) (e1085 x (1:X)))
theorem e1087 [Identities X] (x : X) : (b (K x (b x (1:X))) (1:X)) = (K (b x (1:X)) x) :=
  (Eq.trans (e1086 x) (e567 x))
theorem e1088 [Identities X] (x : X) : ((K x (s (1:X) x))*(s (1:X) (s (1:X) x))) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e628 x (s (1:X) x)))) (e837 x))
theorem e1089 [Identities X] (x : X) : ((K x (b x (1:X)))*(s (1:X) (s (1:X) x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) (s (1:X) x)))) (e144 x))) (e1088 x))
theorem e1090 [Identities X] (x : X) : (b (K x (b x (1:X))) x) = (s (1:X) (s (1:X) x)) :=
  (e117 (K x (b x (1:X))) (s (1:X) (s (1:X) x)) x (e1089 x))
theorem e1091 (x y : X) : (L x (s (1:X) x) y) = (b (y*(s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (s (1:X) x) y)) (e97 (1:X) x))) (e38 (s (1:X) x) y))
theorem e1092 (x : X) : (b (K x (s (1:X) x)) x) = (L x (s (1:X) x) x) :=
  (Eq.symm (Eq.trans (e1091 x x) (congrArg (fun j : X => (b j x)) (Eq.symm (e141 x)))))
theorem e1093 (x : X) : ((K x (s (1:X) x))*(L x (s (1:X) x) x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s (1:X) x))*j)) (e1092 x))) (e3 (K x (s (1:X) x)) x))
theorem e1094 (x y : X) : ((K x (s (1:X) x))*y) = x → (L x (s (1:X) x) x) = y :=
  fun h1 => (e24 (K x (s (1:X) x)) (L x (s (1:X) x) x) y (Eq.trans (e1093 x) (Eq.symm h1)))
theorem e1095 [Identities X] (x : X) : (L x (s (1:X) x) x) = (s (1:X) (s (1:X) x)) :=
  (e1094 x (s (1:X) (s (1:X) x)) (e1088 x))
theorem e1096 [Identities X] (x y : X) : ((x*(s (1:X) x))*(T (s (1:X) (s (1:X) x)) y)) = (x*((s (1:X) x)*(T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s (1:X) x))*(T j y))) (e1095 x))) (e153 x (s (1:X) x) x y))
theorem e1097 [Identities X] (x y : X) : ((K x (s (1:X) x))*(T (s (1:X) (s (1:X) x)) y)) = (x*((s (1:X) x)*(T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (s (1:X) (s (1:X) x)) y))) (Eq.symm (e141 x)))) (e1096 x y))
theorem e1098 [Identities X] (x y : X) : ((K x (s (1:X) x))*(T (s (1:X) (s (1:X) x)) y)) = (x*(s (T x y) x)) :=
  (Eq.trans (e1097 x y) (congrArg (fun j : X => (x*j)) (e104 x y)))
theorem e1099 [Identities X] (x y : X) : ((K x (b x (1:X)))*(T (s (1:X) (s (1:X) x)) y)) = (x*(s (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (s (1:X) (s (1:X) x)) y))) (e144 x))) (e1098 x y))
theorem e1100 [Identities X] (x y : X) : ((K x (b x (1:X)))*(T (b (K x (b x (1:X))) x) y)) = (x*(s (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*(T j y))) (Eq.symm (e1090 x)))) (e1099 x y))
theorem e1101 [Identities X] (x y z : X) : (s (T (R x y (b y (1:X))) z) (b y (1:X))) = ((T x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (1:X)))) (e55 x z y (b y (1:X))))) (e315 (T x z) y))
theorem e1102 [Identities X] (x y z : X) : (s (T (R (s x y) y (b y (1:X))) z) (b y (1:X))) = (y*(T (b y x) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1101 (s x y) y z))) (e100 x y z))
theorem e1103 [Identities X] (x y z : X) : (s (T (x*(b y (1:X))) z) (b y (1:X))) = (y*(T (b y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j z) (b y (1:X)))) (e910 x y))) (e1102 x y z))
theorem e1104 [Identities X] (x y z : X) : ((x*(T (b x y) z))*(b x (1:X))) = (T (y*(b x (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e1103 y x z))) (e17 (T (y*(b x (1:X))) z) (b x (1:X))))
theorem e1105 [Identities X] (x y : X) : ((x*(s (T x y) x))*(b (K x (b x (1:X))) (1:X))) = (T (x*(b (K x (b x (1:X))) (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (K x (b x (1:X))) (1:X)))) (e1100 x y))) (e1104 (K x (b x (1:X))) x y))
theorem e1106 [Identities X] (x y : X) : ((x*(s (T x y) x))*(K (b x (1:X)) x)) = (T (x*(b (K x (b x (1:X))) (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s (T x y) x))*j)) (e1087 x))) (e1105 x y))
theorem e1107 [Identities X] (x y : X) : ((x*(s (T x y) x))*(K (b x (1:X)) x)) = (T (x*(K (b x (1:X)) x)) y) :=
  (Eq.trans (e1106 x y) (congrArg (fun j : X => (T (x*j) y)) (e1087 x)))
theorem e1108 [Identities X] (x y : X) : ((x*(s (T x y) x))*(K (b x (1:X)) x)) = (T (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (e1107 x y) (congrArg (fun j : X => (T j y)) (e163 x)))
theorem e1109 [Identities X] (x y : X) : (b x (b (T x y) x)) = (b (T x y) (1:X)) :=
  (e117 x (b (T x y) (1:X)) (b (T x y) x) (e375 x y))
theorem e1110 [Identities X] (x y : X) : (b x (s x (T x y))) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e1028 x y)))) (e1109 x y))
theorem e1111 [Identities X] (x y : X) : (T (s (1:X) (T x y)) x) = (b x (s x (T x y))) :=
  (Eq.trans (e13 (s (1:X) (T x y)) x) (congrArg (fun j : X => (b x j)) (e394 x y)))
theorem e1112 [Identities X] (x y : X) : (T (s (1:X) (T x y)) x) = (b (T x y) (1:X)) :=
  (Eq.trans (e1111 x y) (e1110 x y))
theorem e1113 [Identities X] (x y : X) : (T (K (b x (1:X)) x) y) = (K (b x (1:X)) x) :=
  (e1 y (K (b x (1:X)) x) (e578 y x))
theorem e1114 [Identities X] (x y z : X) : (T (x*(T (b x (1:X)) y)) z) = (K (b y (s y (T x z))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e122 y (T x z)))) (e537 x z y)))
theorem e1115 [Identities X] (x y : X) : (K (b x (s x (T x y))) x) = (T ((b x (1:X))*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e23 x (b x (1:X))))) (e1114 x x y)))
theorem e1116 [Identities X] (x y : X) : (K (b x (s x (T x y))) x) = (T (K (b x (1:X)) x) y) :=
  (Eq.trans (e1115 x y) (congrArg (fun j : X => (T j y)) (Eq.symm (e27 x))))
theorem e1117 [Identities X] (x y : X) : (K (b x (s x (T x y))) x) = (K (b x (1:X)) x) :=
  (Eq.trans (e1116 x y) (e1113 x y))
theorem e1118 [Identities X] (x y : X) : (s (K (b x (1:X)) x) (T x y)) = (T (s (1:X) (T x y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T x y))) (e1117 x y))) (e586 x (T x y)))
theorem e1119 [Identities X] (x y : X) : (s (K (b x (1:X)) x) (T x y)) = (b (T x y) (1:X)) :=
  (Eq.trans (e1118 x y) (e1112 x y))
theorem e1120 [Identities X] (x y : X) : ((b (T x y) (1:X))*(T x y)) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e1119 x y))) (e17 (K (b x (1:X)) x) (T x y)))
theorem e1121 [Identities X] (x y : X) : (K (b (T x y) (1:X)) (T x y)) = (K (b x (1:X)) x) :=
  (Eq.trans (e27 (T x y)) (e1120 x y))
theorem e1122 (x y z : X) : (T (s x (s x y)) (b (s z (s x y)) z)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x (s x y)) j)) (Eq.symm (e97 z (s x y))))) (e126 x y))
theorem e1123 [Identities X] (x y : X) : (b (T (s (1:X) (s (1:X) x)) y) (1:X)) = (s (1:X) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (T j y))) (e1122 (1:X) x (1:X)))) (e561 (s (1:X) (s (1:X) x)) y)))
theorem e1124 [Identities X] (x y : X) : (s (1:X) (s (1:X) (T x y))) = (T (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e1123 x y))) (e165 (1:X) (T (s (1:X) (s (1:X) x)) y)))
theorem e1125 [Identities X] (x y : X) : ((T x y)*(K (b (T x y) (1:X)) (T x y))) = (T (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (e163 (T x y)) (e1124 x y))
theorem e1126 [Identities X] (x y : X) : ((T x y)*(K (b x (1:X)) x)) = (T (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e1121 x y))) (e1125 x y))
theorem e1127 [Identities X] (x y : X) : (x*(s (T x y) x)) = (T x y) :=
  (Eq.symm (e16 (x*(s (T x y) x)) (K (b x (1:X)) x) (T (s (1:X) (s (1:X) x)) y) (T x y) (e1108 x y) (e1126 x y)))
theorem e1128 [Identities X] (x y : X) : (s (T x y) x) = (b x (T x y)) :=
  (Eq.symm (e117 x (s (T x y) x) (T x y) (e1127 x y)))
theorem e1129 [Identities X] (x y : X) : (s (T (b x (1:X)) y) (b x (1:X))) = (x*(T (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j y) (b x (1:X)))) (e313 x))) (e1102 (1:X) x y))
theorem e1130 [Identities X] (x y : X) : (b (b x (1:X)) (T (b x (1:X)) y)) = (x*(T (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (e1128 (b x (1:X)) y)) (e1129 x y))
theorem e1131 [Identities X] (x y : X) : (L (x*(T (b x (1:X)) y)) (b x (1:X)) y) = (K (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (e516 (b x (1:X)) y) (congrArg (fun j : X => (L j (b x (1:X)) y)) (e1130 x y))))
theorem e1132 [Identities X] (x y : X) : (L (s (1:X) x) x y) = (s (1:X) (s (1:X) (b (y*x) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (s (1:X) j))) (e38 x y))) (e310 x x y)))
theorem e1133 [Identities X] (x y : X) : (L x (b x (1:X)) y) = (s (1:X) (s (1:X) (b (y*(b x (1:X))) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) y)) (e165 (1:X) x))) (e1132 (b x (1:X)) y))
theorem e1134 [Identities X] (x y : X) : (s x (s (1:X) (s (1:X) (b y x)))) = (x*(s (1:X) (s (1:X) (b x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(s (1:X) (s (1:X) (b x j))))) (e165 x y))) (e847 x (b y x))))
theorem e1135 [Identities X] (x y : X) : (s x (s (1:X) (s (1:X) (b (x*y) x)))) = (x*(s (1:X) (s (1:X) y))) :=
  (Eq.trans (e1134 x (x*y)) (congrArg (fun j : X => (x*(s (1:X) (s (1:X) j)))) (e9 x y)))
theorem e1136 [Identities X] (x y : X) : (s x (L y (b y (1:X)) x)) = (x*(s (1:X) (s (1:X) (b y (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e1133 y x)))) (e1135 x (b y (1:X))))
theorem e1137 [Identities X] (x y : X) : (s x (L y (b y (1:X)) x)) = (x*(s (1:X) y)) :=
  (Eq.trans (e1136 x y) (congrArg (fun j : X => (x*(s (1:X) j))) (e165 (1:X) y)))
theorem e1138 [Identities X] (x y z : X) : (K (b x (s x (L y (b y (1:X)) x))) z) = (K (s (1:X) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) z)) (Eq.symm (e1137 x y)))) (e728 x (s (1:X) y) z))
theorem e1139 [Identities X] (x y : X) : (L (x*(T (b x (1:X)) y)) (b x (1:X)) y) = (K (s (1:X) x) y) :=
  (Eq.trans (e260 x y (b x (1:X)) y) (e1138 y x y))
theorem e1140 [Identities X] (x y : X) : (K (s (1:X) x) y) = (K (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1131 x y)) (e1139 x y)))
theorem e1141 [Identities X] (x y : X) : (K (b (b x (1:X)) (1:X)) y) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e165 (1:X) x))) (e1140 (b x (1:X)) y)))
theorem e1142 [Identities X] (x y z : X) : (b (R x y z) (b x (R x y z))) = (b x (1:X)) :=
  (e117 (R x y z) (b x (1:X)) (b x (R x y z)) (e767 x y z))
theorem e1143 [Identities X] (x y z : X) : (x*(R (b x (K x (b x (1:X)))) y z)) = (s (R (s (1:X) x) y z) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R j y z) (b x (1:X)))) (e801 x))) (e914 (K x (b x (1:X))) x y z)))
theorem e1144 [Identities X] (x y z : X) : (s (R (s (1:X) x) y z) (b x (1:X))) = (x*(R (s (1:X) x) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j y z))) (e1013 x))) (e1143 x y z)))
theorem e1145 [Identities X] (x y : X) : ((s x y)*(R (s (1:X) (s x y)) (s x y) y)) = (s (s y x) (b (s x y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s x y) (1:X)))) (e763 x y))) (e1144 (s x y) (s x y) y)))
theorem e1146 [Identities X] (x y : X) : (s (s x y) (b (s y x) (1:X))) = ((s y x)*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s y x)*j)) (e763 y x))) (e1145 y x)))
theorem e1147 [Identities X] (x y : X) : ((s (b x y) y)*(s y (b x y))) = (s x (b (s (b x y) y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s (b x y) y) (1:X)))) (e165 y x))) (e1146 y (b x y))))
theorem e1148 [Identities X] (x y : X) : (s x (b (s (b x y) y) (1:X))) = ((s (b x y) y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (b x y) y)*j)) (e165 y x))) (e1147 x y)))
theorem e1149 [Identities X] (x y z u : X) : (x*(R (b x (s y (b x (1:X)))) z u)) = (s (R y z u) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R j z u) (b x (1:X)))) (e17 y (b x (1:X))))) (e914 (s y (b x (1:X))) x z u)))
theorem e1150 [Identities X] (x y z u : X) : ((s (b x y) y)*(R (b (s (b x y) y) ((s (b x y) y)*x)) z u)) = (s (R x z u) (b (s (b x y) y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (b x y) y)*(R (b (s (b x y) y) j) z u))) (e1148 x y))) (e1149 (s (b x y) y) x z u))
theorem e1151 [Identities X] (x y z u : X) : (s (R x y z) (b (s (b x u) u) (1:X))) = ((s (b x u) u)*(R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (b x u) u)*(R j y z))) (e9 (s (b x u) u) x))) (e1150 x u y z)))
theorem e1152 [Identities X] (x y : X) : (K (b x (s x (b (s y x) (1:X)))) x) = (b (s y x) (b x y)) :=
  (Eq.trans (e916 x (s y x)) (congrArg (fun j : X => (b (s y x) j)) (e43 y x)))
theorem e1153 [Identities X] (x y z : X) : (K (b (R x y z) (s (R x y z) (b (s (b x (R x y z)) (R x y z)) (1:X)))) (R x y z)) = (b (s (b x (R x y z)) (R x y z)) (b x (1:X))) :=
  (Eq.trans (e1152 (R x y z) (b x (R x y z))) (congrArg (fun j : X => (b (s (b x (R x y z)) (R x y z)) j)) (e1142 x y z)))
theorem e1154 [Identities X] (x y z : X) : (K (b (R x y z) ((s (b x (R x y z)) (R x y z))*(R x y z))) (R x y z)) = (b (s (b x (R x y z)) (R x y z)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (R x y z) j) (R x y z))) (e1151 x y z (R x y z)))) (e1153 x y z))
theorem e1155 [Identities X] (x y z : X) : (K (b (R x y z) (b x (R x y z))) (R x y z)) = (b (s (b x (R x y z)) (R x y z)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (R x y z) j) (R x y z))) (e17 (b x (R x y z)) (R x y z)))) (e1154 x y z))
theorem e1156 [Identities X] (x y z : X) : (b (s (b x (R x y z)) (R x y z)) (b x (1:X))) = (K (b x (1:X)) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (R x y z))) (e1142 x y z))) (e1155 x y z)))
theorem e1157 (x y : X) : ((b x y)*(T x (b x y))) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e23 (b x y) x))) (e3 x y))
theorem e1158 (x y z : X) : ((b x y)*z) = y → (T x (b x y)) = z :=
  fun h1 => (e24 (b x y) (T x (b x y)) z (Eq.trans (e1157 x y) (Eq.symm h1)))
theorem e1159 [Identities X] (x y : X) : ((b x (T x y))*x) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*x)) (e1127 x y))) (e738 x (T x y) x))
theorem e1160 [Identities X] (x y : X) : (T x (b x (T x y))) = x :=
  (e1158 x (T x y) x (e1159 x y))
theorem e1161 [Identities X] (x y : X) : (T x (K (b y (s y (b x (1:X)))) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e916 y x)))) (e1160 x y))
theorem e1162 [Identities X] (x y : X) : (T (s (x*y) x) (K (b x (s x (b (s (x*y) x) (1:X)))) x)) = (b (b (s (x*y) x) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (x*y) x) j)) (Eq.symm (e953 x y)))) (e145 (s (x*y) x) y))
theorem e1163 [Identities X] (x y : X) : (b (b (s (x*y) x) y) y) = (s (x*y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1161 (s (x*y) x) x)) (e1162 x y)))
theorem e1164 [Identities X] (x y z : X) : (b (b (s (b x (R x y z)) (R x y z)) (b x (1:X))) (b x (1:X))) = (s ((R x y z)*(b x (1:X))) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s j (R x y z)) (b x (1:X))) (b x (1:X)))) (e767 x y z))) (e1163 (R x y z) (b x (1:X))))
theorem e1165 [Identities X] (x y z : X) : (b (b (s (b x (R x y z)) (R x y z)) (b x (1:X))) (b x (1:X))) = (s (b x (R x y z)) (R x y z)) :=
  (Eq.trans (e1164 x y z) (congrArg (fun j : X => (s j (R x y z))) (e767 x y z)))
theorem e1166 [Identities X] (x y z : X) : (b (K (b x (1:X)) (R x y z)) (b x (1:X))) = (s (b x (R x y z)) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x (1:X)))) (e1156 x y z))) (e1165 x y z))
theorem e1167 (x y z : X) : (R x y (b (x*y) z)) = (s z (y*(b (x*y) z))) :=
  (Eq.trans (e48 x y (b (x*y) z)) (congrArg (fun j : X => (s j (y*(b (x*y) z)))) (e3 (x*y) z)))
theorem e1168 [Identities X] (x y : X) : (x*(K x (s (s x y) x))) = (T x (s x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e206 x y)))) (e441 x y))
theorem e1169 [Identities X] (x y : X) : (T x (s x (x*(b y x)))) = (x*(K x (s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K x (s j x)))) (e165 x y))) (e1168 x (b y x))))
theorem e1170 [Identities X] (x y : X) : (T x (R y x (b (y*x) x))) = (x*(K x (s (y*x) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e1167 y x x)))) (e1169 x (y*x)))
theorem e1171 [Identities X] (x y : X) : (T x (R y x (b (y*x) x))) = (x*(K x y)) :=
  (Eq.trans (e1170 x y) (congrArg (fun j : X => (x*(K x j))) (e15 y x)))
theorem e1172 [Identities X] (x y : X) : (b x (K (b y (s y x)) y)) = (T (b x (1:X)) y) :=
  (e117 x (T (b x (1:X)) y) (K (b y (s y x)) y) (Eq.symm (e122 y x)))
theorem e1173 [Identities X] (x y : X) : (b (T x y) (K (b x (1:X)) x)) = (T (b (T x y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e1117 x y))) (e1172 (T x y) x))
theorem e1174 [Identities X] (x y : X) : (x*(b (T x y) (K (b x (1:X)) x))) = ((b (T x y) (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e1173 x y)))) (e23 x (b (T x y) (1:X))))
theorem e1175 [Identities X] (x y z : X) : (b (T x y) (x*((T x y)*z))) = (x*z) :=
  (e117 (T x y) (x*z) (x*((T x y)*z)) (e156 x y z))
theorem e1176 [Identities X] (x y z : X) : (x*(b (T x y) (b x z))) = (b (T x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e211 x (T x y) z))) (e1175 x y (b (T x y) (b x z)))))
theorem e1177 [Identities X] (x y : X) : (x*(b (T x y) (K (b x (1:X)) x))) = (b (T x y) (s (1:X) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (T x y) j))) (e162 x))) (e1176 x y (s (1:X) (s (1:X) x))))
theorem e1178 [Identities X] (x y : X) : (b (T x y) (s (1:X) (s (1:X) x))) = ((b (T x y) (1:X))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1174 x y)) (e1177 x y)))
theorem e1179 (x y z : X) : (R (s x y) y (b y z)) = (s (x*(b y z)) z) :=
  (Eq.trans (e49 x y (b y z)) (congrArg (fun j : X => (s (x*(b y z)) j)) (e3 y z)))
theorem e1180 (x y z : X) : (T (R (s x y) y (b y z)) z) = (b z (x*(b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (Eq.symm (e1179 x y z)))) (e43 (x*(b y z)) z))
theorem e1181 [Identities X] (x y z u w : X) : (T (T (R (s x y) z u) w) y) = (R (T (b y x) w) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T j w) z u)) (e43 x y))) (e899 (s x y) y w z u)))
theorem e1182 [Identities X] (x y z : X) : (R (T (b x y) z) x (b x z)) = (T (b z (y*(b x z))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e1180 y x z))) (e1181 y x x (b x z) z)))
theorem e1183 [Identities X] (x y z : X) : (x*(R (T y x) z (b z x))) = ((y*z)*(b z x)) :=
  (Eq.trans (e56 x y z (b z x)) (e639 y z x))
theorem e1184 [Identities X] (x y z : X) : (((b x y)*x)*(b x z)) = (z*(T (b z (y*(b x z))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e1182 x y z))) (e1183 z (b x y) x)))
theorem e1185 [Identities X] (x y : X) : (((b x (1:X))*x)*(b x y)) = (y*(T (b y (b x y)) x)) :=
  (Eq.trans (e1184 x (1:X) y) (congrArg (fun j : X => (y*(T (b y j) x))) (e8 (b x y))))
theorem e1186 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(b x y)) = (y*(T (b y (b x y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x y))) (Eq.symm (e27 x)))) (e1185 x y))
theorem e1187 [Identities X] (x y z : X) : (R (b x (s y z)) x z) = (T (s y (x*z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e87 y z x))) (e133 (s y z) x x z)))
theorem e1188 [Identities X] (x y z : X) : ((T (s x (y*z)) y)*(y*z)) = (((b y (s x z))*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e1187 y x z))) (e72 (b y (s x z)) y z))
theorem e1189 [Identities X] (x y z : X) : ((x*y)*(T (b (x*y) z) x)) = (((b x (s z y))*x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1188 z x y)) (e100 z (x*y) x)))
theorem e1190 [Identities X] (x y z : X) : (x*(y*(T (b y (b x z)) x))) = (((b x (s z y))*x)*y) :=
  (Eq.trans (Eq.symm (e357 x y z x)) (e1189 x y z))
theorem e1191 [Identities X] (x y : X) : (((b x (s y y))*x)*y) = (x*((K (b x (1:X)) x)*(b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e1186 x y)))) (e1190 x y y)))
theorem e1192 [Identities X] (x y : X) : (x*((K (b x (1:X)) x)*(b x y))) = (((b x (1:X))*x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x j)*x)*y)) (e299 y))) (e1191 x y)))
theorem e1193 [Identities X] (x y : X) : (x*((K (b x (1:X)) x)*(b x y))) = ((K (b x (1:X)) x)*y) :=
  (Eq.trans (e1192 x y) (congrArg (fun j : X => (j*y)) (Eq.symm (e27 x))))
theorem e1194 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(x*y)) = (x*((K (b x (1:X)) x)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K (b x (1:X)) x)*j))) (e9 x y))) (e1193 x (x*y))))
theorem e1195 [Identities X] (x y : X) : ((s (1:X) x)*((K (b x (1:X)) x)*(b (s (1:X) x) y))) = ((K (s (1:X) x) (b (s (1:X) x) (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*(j*(b (s (1:X) x) y)))) (e149 x))) (e649 (s (1:X) x) y))
theorem e1196 [Identities X] (x y : X) : ((K (s (1:X) x) (b (s (1:X) x) (1:X)))*(L y x (s (1:X) x))) = ((s (1:X) x)*((K (b x (1:X)) x)*(x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*((K (b x (1:X)) x)*j))) (e274 x y))) (e1195 x (L y x (s (1:X) x)))))
theorem e1197 [Identities X] (x y : X) : ((K (s (1:X) x) (b (s (1:X) x) (1:X)))*(L y x (s (1:X) x))) = ((s (1:X) x)*(x*((K (b x (1:X)) x)*y))) :=
  (Eq.trans (e1196 x y) (congrArg (fun j : X => ((s (1:X) x)*j)) (e1194 x y)))
theorem e1198 [Identities X] (x y : X) : ((K (s (1:X) x) (b (s (1:X) x) (1:X)))*(L y x (s (1:X) x))) = (L ((K (b x (1:X)) x)*y) x (s (1:X) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1197 x y))) (e31 x ((K (b x (1:X)) x)*y)))
theorem e1199 [Identities X] (x y : X) : (L ((K (b x (1:X)) x)*y) x (s (1:X) x)) = ((K (b x (1:X)) x)*(L y x (s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y x (s (1:X) x)))) (e149 x))) (e1198 x y)))
theorem e1200 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(L (T y (K (b x (1:X)) x)) x (s (1:X) x))) = (L (y*(K (b x (1:X)) x)) x (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (s (1:X) x))) (e23 (K (b x (1:X)) x) y))) (e1199 x (T y (K (b x (1:X)) x)))))
theorem e1201 [Identities X] (x y : X) : (L (x*(K (b y (1:X)) y)) y (s (1:X) y)) = ((L x y (s (1:X) y))*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (e1200 y x)) (e77 (K (b y (1:X)) y) x y (s (1:X) y)))
theorem e1202 [Identities X] (x y : X) : ((b (s (1:X) x) y)*(K (s (1:X) x) (b (s (1:X) x) (1:X)))) = (b (s (1:X) x) (y*(K (s (1:X) x) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (y*(K (s (1:X) x) j)))) (e97 (1:X) x))) (e891 (s (1:X) x) y)))
theorem e1203 [Identities X] (x y : X) : (b (s (1:X) x) ((L y x (s (1:X) x))*(K (s (1:X) x) x))) = ((x*y)*(K (s (1:X) x) (b (s (1:X) x) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s (1:X) x) (b (s (1:X) x) (1:X))))) (e274 x y))) (e1202 x (L y x (s (1:X) x)))))
theorem e1204 [Identities X] (x y : X) : (b (s (1:X) x) ((L y x (s (1:X) x))*(K (b x (1:X)) x))) = ((x*y)*(K (s (1:X) x) (b (s (1:X) x) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) ((L y x (s (1:X) x))*j))) (e567 x))) (e1203 x y))
theorem e1205 [Identities X] (x y : X) : (b (s (1:X) x) (L (y*(K (b x (1:X)) x)) x (s (1:X) x))) = ((x*y)*(K (s (1:X) x) (b (s (1:X) x) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (Eq.symm (e1201 y x)))) (e1204 x y))
theorem e1206 [Identities X] (x y : X) : ((x*y)*(K (s (1:X) x) (b (s (1:X) x) (1:X)))) = (x*(y*(K (b x (1:X)) x))) :=
  (Eq.trans (Eq.symm (e1205 x y)) (e274 x (y*(K (b x (1:X)) x))))
theorem e1207 [Identities X] (x y : X) : ((x*y)*(K (b x (1:X)) x)) = (x*(y*(K (b x (1:X)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e149 x))) (e1206 x y))
theorem e1208 [Identities X] (x y : X) : (R x y (K (b x (1:X)) x)) = x :=
  (e830 x y (K (b x (1:X)) x) x (e1207 x y))
theorem e1209 [Identities X] (x y z : X) : (R (T x y) z (K (b x (1:X)) x)) = (T x y) :=
  (Eq.trans (e55 x y z (K (b x (1:X)) x)) (congrArg (fun j : X => (T j y)) (e1208 x z)))
theorem e1210 [Identities X] (x y : X) : ((b (T x y) (1:X))*(K (b x (1:X)) x)) = (b (T x y) (K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K (b x (1:X)) x))) (e1209 x y (b (T x y) (1:X))))) (e414 (T x y) (K (b x (1:X)) x))))
theorem e1211 [Identities X] (x y : X) : (x*((b (T x y) (1:X))*(K (b x (1:X)) x))) = ((b (T x y) x)*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (1:X)) x))) (e375 x y))) (e1207 x (b (T x y) (1:X)))))
theorem e1212 [Identities X] (x y : X) : ((b (T x y) x)*(K (b x (1:X)) x)) = (x*(b (T x y) (K (b x (1:X)) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1210 x y))) (e1211 x y)))
theorem e1213 [Identities X] (x y : X) : ((b (T x y) x)*(K (b x (1:X)) x)) = (b (T x y) (s (1:X) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e1212 x y))) (e1177 x y))
theorem e1214 [Identities X] (x y : X) : ((s (1:X) x)*(y*(K (s (1:X) x) (b (s (1:X) x) (1:X))))) = (((s (1:X) x)*y)*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((s (1:X) x)*y)*j)) (e149 x))) (e893 (s (1:X) x) y)))
theorem e1215 [Identities X] (x y : X) : ((s (1:X) x)*((b (T x y) x)*(K (s (1:X) x) (b (s (1:X) x) (1:X))))) = ((s (b (T x y) x) x)*(K (b x (1:X)) x)) :=
  (Eq.trans (e1214 x (b (T x y) x)) (congrArg (fun j : X => (j*(K (b x (1:X)) x))) (e1024 x y)))
theorem e1216 [Identities X] (x y : X) : (b (b (T x y) x) (s (b (T x y) x) x)) = (T (s (1:X) x) (b (T x y) x)) :=
  (Eq.symm (Eq.trans (e13 (s (1:X) x) (b (T x y) x)) (congrArg (fun j : X => (b (b (T x y) x) j)) (e1024 x y))))
theorem e1217 [Identities X] (x y : X) : ((b (T x y) x)*(T (T (s (1:X) x) (b (T x y) x)) x)) = ((s (b (T x y) x) x)*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (e608 (b (T x y) x) x) (congrArg (fun j : X => ((b (T x y) x)*(T j x))) (e1216 x y))))
theorem e1218 [Identities X] (x y : X) : ((b (T x y) x)*(T (b x (1:X)) (b (T x y) x))) = ((s (b (T x y) x) x)*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (T x y) x)*j)) (e467 (1:X) x (b (T x y) x)))) (e1217 x y))
theorem e1219 [Identities X] (x y : X) : ((s (b (T x y) x) x)*(K (b x (1:X)) x)) = ((b x (1:X))*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (e1218 x y)) (e23 (b (T x y) x) (b x (1:X))))
theorem e1220 [Identities X] (x y : X) : ((s (1:X) x)*((b (T x y) x)*(K (s (1:X) x) (b (s (1:X) x) (1:X))))) = ((b x (1:X))*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1215 x y))) (e1219 x y))
theorem e1221 [Identities X] (x y : X) : ((s (1:X) x)*((b (T x y) x)*(K (b x (1:X)) x))) = ((b x (1:X))*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*((b (T x y) x)*j))) (e149 x))) (e1220 x y))
theorem e1222 [Identities X] (x y : X) : ((s (1:X) x)*(b (T x y) (s (1:X) (s (1:X) x)))) = ((b x (1:X))*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e1213 x y))) (e1221 x y))
theorem e1223 [Identities X] (x y : X) : ((s (1:X) x)*((b (T x y) (1:X))*x)) = ((b x (1:X))*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e1178 x y))) (e1222 x y))
theorem e1224 [Identities X] (x y : X) : (T (L x y (s (1:X) y)) y) = ((s (1:X) y)*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e32 x y)) (e41 x y y (s (1:X) y))))
theorem e1225 [Identities X] (x y : X) : (T ((s (1:X) x)*(x*y)) x) = ((s (1:X) x)*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e31 x y)))) (e1224 y x))
theorem e1226 [Identities X] (x y : X) : (T ((s (1:X) x)*(b (T x y) x)) x) = ((s (1:X) x)*((b (T x y) (1:X))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s (1:X) x)*j) x)) (e375 x y))) (e1225 x (b (T x y) (1:X))))
theorem e1227 [Identities X] (x y : X) : (T (s (b (T x y) x) x) x) = ((s (1:X) x)*((b (T x y) (1:X))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e1024 x y))) (e1226 x y))
theorem e1228 [Identities X] (x y : X) : ((s (1:X) x)*((b (T x y) (1:X))*x)) = (b x (b (T x y) x)) :=
  (Eq.trans (Eq.symm (e1227 x y)) (e43 (b (T x y) x) x))
theorem e1229 [Identities X] (x y : X) : ((s (1:X) x)*((b (T x y) (1:X))*x)) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1228 x y))) (e1109 x y))
theorem e1230 [Identities X] (x y : X) : ((b x (1:X))*(b (T x y) x)) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (e1223 x y)) (e1229 x y))
theorem e1231 [Identities X] (x y : X) : (b (b x (1:X)) (b (T x y) (1:X))) = (b (T x y) x) :=
  (e117 (b x (1:X)) (b (T x y) x) (b (T x y) (1:X)) (e1230 x y))
theorem e1232 [Identities X] (x y z : X) : (T (s (b x y) y) z) = (R (T (s (1:X) x) z) x (b x y)) :=
  (Eq.symm (Eq.trans (e55 (s (1:X) x) z x (b x y)) (congrArg (fun j : X => (T j z)) (e635 x y))))
theorem e1233 [Identities X] (x y z : X) : ((T (s (b x y) y) z)*y) = (((T (s (1:X) x) z)*x)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e1232 x y z)))) (e639 (T (s (1:X) x) z) x y))
theorem e1234 [Identities X] (x y z : X) : (((T (s (1:X) x) y)*x)*(b x z)) = (z*(T (b z (b x z)) y)) :=
  (Eq.trans (Eq.symm (e1233 x z y)) (e100 (b x z) z y))
theorem e1235 [Identities X] (x y z : X) : ((x*(T (b x (1:X)) y))*(b x z)) = (z*(T (b z (b x z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e100 (1:X) x y))) (e1234 x y z))
theorem e1236 [Identities X] (x y z : X) : ((b x (T x y))*(b (b x (1:X)) z)) = (z*(T (b z (b (b x (1:X)) z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) z))) (e249 x y))) (e1235 (b x (1:X)) y z))
theorem e1237 [Identities X] (x y z u : X) : ((b x (1:X))*(y*(T (b y (b (b x (1:X)) z)) u))) = ((b x (T (x*(s z y)) u))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e248 x (s z y) u))) (e532 (b x (1:X)) z y u)))
theorem e1238 [Identities X] (x y z : X) : ((b x (T (x*(s y y)) z))*y) = ((b x (1:X))*((b x (T x z))*(b (b x (1:X)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e1236 x z y)))) (e1237 x y y z)))
theorem e1239 [Identities X] (x y z : X) : ((b x (1:X))*((b x (T x y))*(b (b x (1:X)) z))) = ((b x (T (x*(1:X)) y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (T (x*j) y))*z)) (e299 z))) (e1238 x z y)))
theorem e1240 [Identities X] (x y z : X) : ((b x (1:X))*((b x (T x y))*(b (b x (1:X)) z))) = ((b x (T x y))*z) :=
  (Eq.trans (e1239 x y z) (congrArg (fun j : X => ((b x (T j y))*z)) (e11 x)))
theorem e1241 [Identities X] (x y : X) : ((b x (T x y))*(b (b x (1:X)) (b (b x (T x y)) (b x (1:X))))) = (1:X) :=
  (e2 (b x (1:X)) (1:X) ((b x (T x y))*(b (b x (T x y)) (b x (1:X)))) ((b x (T x y))*(b (b x (1:X)) (b (b x (T x y)) (b x (1:X))))) (Eq.symm (e35 (b x (T x y)) (b x (1:X)))) (e1240 x y (b (b x (T x y)) (b x (1:X)))))
theorem e1242 [Identities X] (x y : X) : ((b x (T x y))*(b (b x (1:X)) (b (T x y) (1:X)))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (T x y))*(b (b x (1:X)) j))) (e560 x y))) (e1241 x y))
theorem e1243 [Identities X] (x y : X) : ((b x (T x y))*(b (T x y) x)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (T x y))*j)) (e1231 x y))) (e1242 x y))
theorem e1244 [Identities X] (x y : X) : (b (b x (T x y)) (1:X)) = (b (T x y) x) :=
  (e117 (b x (T x y)) (b (T x y) x) (1:X) (e1243 x y))
theorem e1245 [Identities X] (x y : X) : (b (T x (R y x (b (y*x) x))) x) = (b (b x (x*(K x y))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) (1:X))) (e1171 x y))) (e1244 x (R y x (b (y*x) x)))))
theorem e1246 [Identities X] (x y : X) : (b (T x (R y x (b (y*x) x))) x) = (b (K x y) (1:X)) :=
  (Eq.trans (e1245 x y) (congrArg (fun j : X => (b j (1:X))) (e9 x (K x y))))
theorem e1247 [Identities X] (x y : X) : (T (s ((b x y)*x) (b x y)) y) = (L x (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s ((b x y)*x) (b x y)) j)) (e3 x y))) (e176 (b x y) x))
theorem e1248 [Identities X] (x y z : X) : (T (s (x*y) x) (T y z)) = (s (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (x*y) x) (T j z))) (e53 x y))) (e508 (s (x*y) x) x z))
theorem e1249 [Identities X] (x y : X) : (s ((b x (T x y))*x) (b x (T x y))) = (L x (b x (T x y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1247 x (T x y))) (e1248 (b x (T x y)) x y)))
theorem e1250 [Identities X] (x y : X) : (L x (b x (T x y)) x) = (s (T x y) (b x (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (T x y)))) (e1159 x y))) (e1249 x y)))
theorem e1251 [Identities X] (x y : X) : (L x (b x (T x y)) x) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e1250 x y))) (e165 (T x y) x))
theorem e1252 [Identities X] (x y z : X) : (b (T x y) ((b x (T x y))*(x*z))) = (L z x (b x (T x y))) :=
  (Eq.symm (Eq.trans (e30 z x (b x (T x y))) (congrArg (fun j : X => (b j ((b x (T x y))*(x*z)))) (e1159 x y))))
theorem e1253 (x y z : X) : (b x (y*((b y x)*z))) = (L z (b y x) y) :=
  (Eq.symm (Eq.trans (e30 z (b y x) y) (congrArg (fun j : X => (b j (y*((b y x)*z)))) (e3 y x))))
theorem e1254 [Identities X] (x y z : X) : (x*(b (T x y) ((b x (T x y))*z))) = (L z (b x (T x y)) x) :=
  (Eq.trans (Eq.symm (e416 x y ((b x (T x y))*z))) (e1253 (T x y) x z))
theorem e1255 [Identities X] (x y z : X) : (L (x*y) (b x (T x z)) x) = (x*(L y x (b x (T x z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1252 x z y))) (e1254 x z (x*y))))
theorem e1256 [Identities X] (x y z : X) : (x*(L (b x y) x (b x (T x z)))) = (L y (b x (T x z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (T x z)) x)) (e3 x y))) (e1255 x (b x y) z)))
theorem e1257 [Identities X] (x y z : X) : ((T x y)*(L z x (b x (T x y)))) = ((b x (T x y))*(x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L z x (b x (T x y))))) (e1159 x y))) (e37 (b x (T x y)) x z))
theorem e1258 [Identities X] (x y z u w : X) : (x*((T y x)*(L (b (T y x) z) u w))) = (y*(x*(L (b x (b y (x*z))) u w))) :=
  (Eq.trans (Eq.symm (e496 y x z u w)) (e214 y x (x*z) u w))
theorem e1259 [Identities X] (x y z u w : X) : (b x (y*(x*(L (b x (b y (x*z))) u w)))) = ((T y x)*(L (b (T y x) z) u w)) :=
  (e117 x ((T y x)*(L (b (T y x) z) u w)) (y*(x*(L (b x (b y (x*z))) u w))) (e1258 x y z u w))
theorem e1260 [Identities X] (x y z u w : X) : (x*(y*(L (b y (b x (z*y))) u w))) = ((x*(L (b x z) u w))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e188 x y z u w)) (e214 x y (z*y) u w)))
theorem e1261 [Identities X] (x y z u w : X) : ((x*(L (b x (s y z)) u w))*z) = (x*(z*(L (b z (b x y)) u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(z*(L (b z (b x j)) u w)))) (e17 y z))) (e1260 x z (s y z) u w)))
theorem e1262 [Identities X] (x y z u w : X) : (b x (y*(x*(L (b x (b y z)) u w)))) = (T (y*(L (b y (s z x)) u w)) x) :=
  (Eq.symm (Eq.trans (e13 (y*(L (b y (s z x)) u w)) x) (congrArg (fun j : X => (b x j)) (e1261 y z x u w))))
theorem e1263 [Identities X] (x y z u w : X) : (T (x*(L (b x (s (y*z) y)) u w)) y) = ((T x y)*(L (b (T x y) z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1259 y x z u w)) (e1262 y x (y*z) u w)))
theorem e1264 [Identities X] (x y z : X) : (T (x*(L (b x (s (y*z) y)) x (b x (T x y)))) y) = ((b x (T x y))*(x*(b (T x y) z))) :=
  (Eq.trans (e1263 x y z x (b x (T x y))) (e1257 x y (b (T x y) z)))
theorem e1265 [Identities X] (x y z : X) : (T (L (s (x*y) x) (b z (T z x)) z) x) = ((b z (T z x))*(z*(b (T z x) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e1256 z (s (x*y) x) x))) (e1264 z x y))
theorem e1266 [Identities X] (x y z : X) : (L (b x (x*y)) (b z (T z x)) z) = ((b z (T z x))*(z*(b (T z x) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e1265 x y z)) (e331 (x*y) x (b z (T z x)) z)))
theorem e1267 [Identities X] (x y z : X) : ((b x (T x y))*(x*(b (T x y) z))) = (L z (b x (T x y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (T x y)) x)) (e9 y z))) (e1266 y z x)))
theorem e1268 [Identities X] (x y z : X) : (b (b x (T x y)) (L z (b x (T x y)) x)) = (x*(b (T x y) z)) :=
  (e117 (b x (T x y)) (x*(b (T x y) z)) (L z (b x (T x y)) x) (e1267 x y z))
theorem e1269 [Identities X] (x y : X) : (b (b x (T x y)) x) = (x*(b (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (T x y)) j)) (e1251 x y))) (e1268 x y x))
theorem e1270 [Identities X] (x y : X) : (x*(b (T x (R y x (b (y*x) x))) x)) = (b (b x (x*(K x y))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) x)) (e1171 x y))) (e1269 x (R y x (b (y*x) x)))))
theorem e1271 [Identities X] (x y : X) : (x*(b (T x (R y x (b (y*x) x))) x)) = (b (K x y) x) :=
  (Eq.trans (e1270 x y) (congrArg (fun j : X => (b j x)) (e9 x (K x y))))
theorem e1272 [Identities X] (x y : X) : (x*(b (K x y) (1:X))) = (b (K x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1246 x y))) (e1271 x y))
theorem e1273 [Identities X] (x y : X) : (b x (b (K x y) x)) = (b (K x y) (1:X)) :=
  (e117 x (b (K x y) (1:X)) (b (K x y) x) (e1272 x y))
theorem e1274 [Identities X] (x y z : X) : (b (b x (1:X)) (s (b x (R x y z)) (R x y z))) = (b (K (b x (1:X)) (R x y z)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e1166 x y z))) (e1273 (b x (1:X)) (R x y z)))
theorem e1275 [Identities X] (x y z : X) : (s (R (s (1:X) (b x (1:X))) y z) (T x (b x (1:X)))) = ((b x (1:X))*(R (s (1:X) (b x (1:X))) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R (s (1:X) (b x (1:X))) y z) j)) (Eq.symm (e145 x (1:X))))) (e1144 (b x (1:X)) y z))
theorem e1276 [Identities X] (x y z : X) : (s (R x y z) (T x (b x (1:X)))) = ((b x (1:X))*(R (s (1:X) (b x (1:X))) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R j y z) (T x (b x (1:X))))) (e165 (1:X) x))) (e1275 x y z))
theorem e1277 [Identities X] (x y z : X) : (s (R x y z) (T x (b x (1:X)))) = ((b x (1:X))*(R x y z)) :=
  (Eq.trans (e1276 x y z) (congrArg (fun j : X => ((b x (1:X))*(R j y z))) (e165 (1:X) x)))
theorem e1278 [Identities X] (x y z : X) : (s (R x y z) (b (b x (1:X)) (1:X))) = ((b x (1:X))*(R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R x y z) j)) (e145 x (1:X)))) (e1277 x y z))
theorem e1279 [Identities X] (x y z : X) : (K (R x y z) (s (s (R x y z) (b (b x (1:X)) (1:X))) (R x y z))) = (b (b x (1:X)) (s (b x (R x y z)) (R x y z))) :=
  (Eq.trans (e988 (R x y z) (b x (1:X))) (congrArg (fun j : X => (b (b x (1:X)) (s j (R x y z)))) (e767 x y z)))
theorem e1280 [Identities X] (x y z : X) : (K (R x y z) (s ((b x (1:X))*(R x y z)) (R x y z))) = (b (b x (1:X)) (s (b x (R x y z)) (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x y z) (s j (R x y z)))) (e1278 x y z))) (e1279 x y z))
theorem e1281 [Identities X] (x y z : X) : (b (b x (1:X)) (s (b x (R x y z)) (R x y z))) = (K (R x y z) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x y z) j)) (e15 (b x (1:X)) (R x y z)))) (e1280 x y z)))
theorem e1282 [Identities X] (x y z : X) : (b (K (b x (1:X)) (R x y z)) (1:X)) = (K (R x y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (e1274 x y z)) (e1281 x y z))
theorem e1283 [Identities X] (x y : X) : (T (K x y) (b (x*y) (y*x))) = (T (K x y) (b (K x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) (b j (y*x)))) (e6 y x))) (e685 (K x y) (y*x)))
theorem e1284 [Identities X] (x y : X) : (T (K x y) (b (K x y) (1:X))) = (T (K x y) (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (Eq.symm (e5 y x)))) (e1283 x y)))
theorem e1285 [Identities X] (x y : X) : (T (K x y) (K y x)) = (b (b (K x y) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (e1284 x y)) (e145 (K x y) (1:X)))
theorem e1286 [Identities X] (x y : X) : (T (K x y) (s (1:X) x)) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e28 x (s (1:X) x)))) (e522 x y (s (1:X) x)))
theorem e1287 [Identities X] (x y : X) : (T (s (1:X) x) (K x y)) = (s (1:X) x) :=
  (e1 (K x y) (s (1:X) x) (e1286 x y))
theorem e1288 [Identities X] (x y z : X) : (T (s ((1:X)*x) y) (K (s y x) z)) = (R (s (1:X) (s y x)) (s y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s y x) x)) (e1287 (s y x) z))) (e750 (1:X) y x (K (s y x) z))))
theorem e1289 [Identities X] (x y z : X) : (T (s ((1:X)*x) y) (K (s y x) z)) = (s x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e1288 x y z))) (e763 y x))
theorem e1290 [Identities X] (x y z : X) : (T (s x y) (K (s y x) z)) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j y) (K (s y x) z))) (e8 x))) (e1289 x y z))

end AimBound.Cert
