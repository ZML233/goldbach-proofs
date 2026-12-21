import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq021

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:2314. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e12764 [Identities X] [FlexibleAll X] (x y : X) : (x*(b (y*x) x)) = (b y x) :=
  (Eq.symm (e12526 (b y x) (b (s (y*x) x) x) (x*(b (y*x) x)) (Eq.symm (e12755 y x x)) (e12763 (y*x) x)))
theorem e12765 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) y) = (b y (b x y)) :=
  (Eq.symm (e117 y (b (x*y) y) (b x y) (e12764 y x)))
theorem e12766 [Identities X] (x y z u : X) : (L (b (T x y) (L (b y (x*y)) z u)) x y) = ((b (x*y) y)*(L (b (b (x*y) y) (1:X)) z u)) :=
  (Eq.symm (e12439 ((b (x*y) y)*(L (b (b (x*y) y) (1:X)) z u)) (b (x*y) (y*(L (b y (x*y)) z u))) (L (b (T x y) (L (b y (x*y)) z u)) x y) (e220 (x*y) y z u) (e12753 x y (L (b y (x*y)) z u))))
theorem e12767 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (L (b y (x*y)) z u)) x y) = ((b y (b x y))*(L (b (b (x*y) y) (1:X)) z u)) :=
  (Eq.trans (e12766 x y z u) (congrArg (fun j : X => (j*(L (b (b (x*y) y) (1:X)) z u))) (e12765 x y)))
theorem e12768 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (L (b y (x*y)) z u)) x y) = ((b y (b x y))*(L (b (b y (b x y)) (1:X)) z u)) :=
  (Eq.trans (e12767 x y z u) (congrArg (fun j : X => ((b y (b x y))*(L (b j (1:X)) z u))) (e12765 x y)))
theorem e12769 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (L (b y (x*y)) z u)) x y) = (b y ((b x y)*(L (b (b x y) y) z u))) :=
  (Eq.symm (e12439 (b y ((b x y)*(L (b (b x y) y) z u))) ((b y (b x y))*(L (b (b y (b x y)) (1:X)) z u)) (L (b (T x y) (L (b y (x*y)) z u)) x y) (Eq.symm (e220 y (b x y) z u)) (e12768 x y z u)))
theorem e12770 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (L (b y (x*y)) z u)) x y) = (b y ((L x z u)*(b x y))) :=
  (Eq.trans (e12769 x y z u) (congrArg (fun j : X => (b y j)) (e277 x y z u)))
theorem e12771 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (L (T x y) z u)) x y) = (b y ((L x z u)*(b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (T x y) (L j z u)) x y)) (Eq.symm (e13 x y)))) (e12770 x y z u))
theorem e12772 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (y*(L (T x y) z u))) = (b y ((L x z u)*(b x y))) :=
  (e12526 (b (x*y) (y*(L (T x y) z u))) (L (b (T x y) (L (T x y) z u)) x y) (b y ((L x z u)*(b x y))) (Eq.symm (e12753 x y (L (T x y) z u))) (e12771 x y z u))
theorem e12773 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) ((L x z u)*y)) = (b y ((L x z u)*(b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e77 y x z u))) (e12772 x y z u))
theorem e12774 [Identities X] [FlexibleAll X] (x y : X) : (b x ((L y (b y (1:X)) x)*(b y x))) = (b (y*x) (b (b y (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (y*x) j)) (e12751 y x))) (e12773 y x (b y (1:X)) x)))
theorem e12775 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (b (b x (1:X)) y)) = (b y (b x (b (b x (1:X)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e12752 x y))) (e12774 y x)))
theorem e12776 (x y z u : X) : (b x y) = (z*(b z u)) → (x*u) = y :=
  fun h1 => (e12576 x (x*u) y (Eq.trans (e2177 x u z) (Eq.symm h1)))
theorem e12777 [Identities X] [FlexibleAll X] (x y : X) : (L (b (b x (1:X)) y) x (b x (1:X))) = (x*y) :=
  (Eq.symm (e12776 x (L (b (b x (1:X)) y) x (b x (1:X))) (b x (1:X)) y (e12703 x (b (b x (1:X)) y))))
theorem e12778 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (L y x (b x (1:X)))) = (x*y) :=
  (e117 (b x (1:X)) (x*y) (L y x (b x (1:X))) (e12529 x y))
theorem e12779 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (x*y)) = (x*(b (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e12777 x y))) (e12778 x (b (b x (1:X)) y)))
theorem e12780 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(b x (b (b x (1:X)) y))) = (b x (b ((b x (1:X))*x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e212 x (b x (1:X)) y))) (e12703 x (b x (b (b x (1:X)) y)))))
theorem e12781 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(b x (b (b x (1:X)) y))) = (b x (b (1:X) y)) :=
  (Eq.trans (e12780 x y) (congrArg (fun j : X => (b x (b j y))) (e12436 x)))
theorem e12782 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(b x (b (b x (1:X)) y))) = (b x y) :=
  (Eq.trans (e12781 x y) (congrArg (fun j : X => (b x j)) (e10 y)))
theorem e12783 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (b x y)) = (b x (b (b x (1:X)) y)) :=
  (e117 (b x (1:X)) (b x (b (b x (1:X)) y)) (b x y) (e12782 x y))
theorem e12784 [Identities X] [FlexibleAll X] (x y : X) : ((L (b x (1:X)) x y)*(b (b x (1:X)) y)) = (b (b x (1:X)) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e12750 x y))) (e7468 (b x (1:X)) x y y)))
theorem e12785 [Identities X] [FlexibleAll X] (x y : X) : ((L (b x (1:X)) x y)*(b (b x (1:X)) y)) = (b x (b (b x (1:X)) y)) :=
  (Eq.symm (e12439 (b x (b (b x (1:X)) y)) (b (b x (1:X)) (b x y)) ((L (b x (1:X)) x y)*(b (b x (1:X)) y)) (Eq.symm (e12783 x y)) (e12784 x y)))
theorem e12786 [Identities X] [FlexibleAll X] (x y : X) : (b x ((L (b y (1:X)) y x)*(b (b y (1:X)) x))) = (b ((b y (1:X))*x) (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b y (1:X))*x) j)) (e12750 y x))) (e12773 (b y (1:X)) x y x)))
theorem e12787 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*y) (b x y)) = (b y (b x (b (b x (1:X)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e12785 x y))) (e12786 y x)))
theorem e12788 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (b x (b (b x (1:X)) (x*y)))) = (b ((b x (1:X))*(x*y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (1:X))*(x*y)) j)) (e9 x y))) (e12787 x (x*y))))
theorem e12789 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (b x (b (b x (1:X)) (x*y)))) = (b (L y x (b x (1:X))) y) :=
  (Eq.trans (e12788 x y) (congrArg (fun j : X => (b j y)) (e12529 x y)))
theorem e12790 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (b x (b (b x (1:X)) (x*y)))) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12439 (a x (b x (1:X)) y) (b (L y x (b x (1:X))) y) (b (x*y) (b x (b (b x (1:X)) (x*y)))) (Eq.symm (e12734 y x)) (e12789 x y)))
theorem e12791 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (b x (x*(b (b x (1:X)) y)))) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (b x j))) (e12779 x y))) (e12790 x y))
theorem e12792 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (b (b x (1:X)) y)) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e9 x (b (b x (1:X)) y)))) (e12791 x y))
theorem e12793 [Identities X] [FlexibleAll X] (x y : X) : (b x (b y (b (b y (1:X)) x))) = (a y (b y (1:X)) x) :=
  (e12526 (b x (b y (b (b y (1:X)) x))) (b (y*x) (b (b y (1:X)) x)) (a y (b y (1:X)) x) (Eq.symm (e12775 y x)) (e12792 y x))
theorem e12794 [Identities X] [FlexibleAll X] (x y : X) : (s (b x y) (b y (b x (b (b x (1:X)) y)))) = ((b x (1:X))*y) :=
  (e12495 ((b x (1:X))*y) (b x y) (b y (b x (b (b x (1:X)) y))) (e12787 x y))
theorem e12795 [Identities X] [FlexibleAll X] (x y : X) : (s (b x y) (a x (b x (1:X)) y)) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x y) j)) (e12793 y x))) (e12794 x y))
theorem e12796 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b x (1:X)) y) (b x y)) = ((b x (1:X))*y) :=
  (e12744 (b x y) x y ((b x (1:X))*y) (e12795 x y))
theorem e12797 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x (1:X)) y z)*x) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*x)) (e12528 x))) (e178 (1:X) x y z))
theorem e12798 [Identities X] [FlexibleAll X] (x y : X) : (T (b x y) (b y (1:X))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b y (1:X)))) (e12746 y x))) (e12482 (s y x) y))
theorem e12799 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(s x y)) = ((b y x)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e12798 y x))) (e23 (b x (1:X)) (b y x)))
theorem e12800 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y (1:X))*(s y z))) = (x*((b z y)*(b y (1:X)))) :=
  (e636 ((b y (1:X))*(s y z)) ((b z y)*(b y (1:X))) x (e12799 y z))
theorem e12801 (x y z : X) : (s x y) = (s z y) → x = z :=
  canS₁
theorem e12802 (x y z : X) : (s x y) = z → (z*y) = x :=
  fun h1 => (e12801 (z*y) y x (Eq.trans (e15 z y) (Eq.symm h1)))
theorem e12803 [Identities X] [FlexibleAll X] (x y : X) : (T (b x y) (b x (1:X))) = (s y x) :=
  (Eq.symm (e12439 (s y x) (s (x*(b x y)) x) (T (b x y) (b x (1:X))) (Eq.symm (e12504 x y x)) (e12481 (b x y) x)))
theorem e12804 [Identities X] [FlexibleAll X] (x y : X) : (K (b x y) (b y x)) = (1:X) :=
  (Eq.symm (e12526 (1:X) (K (b (b y x) (1:X)) (b y x)) (K (b x y) (b y x)) (Eq.symm (e12685 (b y x))) (e2504 y x (b y x))))
theorem e12805 [Identities X] [FlexibleAll X] (x y : X) : (T (b x y) (b y x)) = (b x y) :=
  (e627 (b x y) (b y x) (e12804 x y))
theorem e12806 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x y) z)*(b y x)) = ((b y x)*(T (b x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y x)*(T j z))) (e12805 x y))) (e99 (b y x) (b x y) z)))
theorem e12807 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*(T (b y x) (b y (1:X)))) = ((s x y)*(b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x y))) (e12803 y x))) (e12806 y x (b y (1:X)))))
theorem e12808 [Identities X] [FlexibleAll X] (x y : X) : ((s x y)*(b x y)) = ((b x y)*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e12803 y x))) (e12807 x y)))
theorem e12809 [Identities X] [FlexibleAll X] (x y : X) : ((s ((b x y)*(s x y)) y)*(b x x)) = ((s x y)*(b x ((s y y)*(b x x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s j y)*(b x x))) (e12808 x y))) (e12427 x y x y))
theorem e12810 [Identities X] [FlexibleAll X] (x y : X) : ((s x y)*(b x ((s y y)*(b x x)))) = (s ((b x y)*(s x y)) y) :=
  (Eq.symm (e12441 (s ((b x y)*(s x y)) y) x ((s x y)*(b x ((s y y)*(b x x)))) (e12809 x y)))
theorem e12811 [Identities X] [FlexibleAll X] (x y : X) : (s ((b x y)*(s x y)) y) = ((s x y)*(b x ((1:X)*(b x x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*(b x (j*(b x x))))) (e299 y))) (e12810 x y)))
theorem e12812 [Identities X] [FlexibleAll X] (x y : X) : (s ((b x y)*(s x y)) y) = ((s x y)*(b x (1:X))) :=
  (Eq.trans (e12811 x y) (congrArg (fun j : X => ((s x y)*(b x j))) (e12440 (1:X) x)))
theorem e12813 [Identities X] [FlexibleAll X] (x y : X) : (((s x y)*(b x (1:X)))*y) = ((b x y)*(s x y)) :=
  (e12802 ((b x y)*(s x y)) y ((s x y)*(b x (1:X))) (e12812 x y))
theorem e12814 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) (b y (1:X))) = z → (K x y) = z :=
  fun h1 => (e12524 y x z (Eq.trans (Eq.symm (e12488 x (b y (1:X)))) h1))
theorem e12815 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (1:X))) = z → (K y x) = z :=
  fun h1 => (e12814 y x z (Eq.trans (e12487 (b y (1:X)) x) h1))
theorem e12816 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x y) z) = (K z (s y x)) :=
  (Eq.symm (e12524 (s y x) z (K (s x y) z) (e2940 y x z)))
theorem e12817 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) (s y z)) = (K x (s z y)) :=
  (Eq.symm (e12815 (s z y) x (K (b x (1:X)) (s y z)) (e12816 z y (b x (1:X)))))
theorem e12818 (x y z : X) : (R x (b x y) (b y z)) = (s z ((b x y)*(b y z))) :=
  (Eq.symm (e12439 (s z ((b x y)*(b y z))) (s (y*(b y z)) ((b x y)*(b y z))) (R x (b x y) (b y z)) (Eq.symm (e12504 y z ((b x y)*(b y z)))) (e1386 x y (b y z))))
theorem e12819 [Identities X] [FlexibleAll X] (x y : X) : (R x (b x y) (b y (1:X))) = (s (1:X) ((b y (1:X))*(s y x))) :=
  (Eq.trans (e12818 x y (1:X)) (congrArg (fun j : X => (s (1:X) j)) (Eq.symm (e12799 y x))))
theorem e12820 [Identities X] [FlexibleAll X] (x y : X) : (R x (b x y) (b y (1:X))) = (b ((b y (1:X))*(s y x)) (1:X)) :=
  (Eq.symm (e12439 (b ((b y (1:X))*(s y x)) (1:X)) (s (1:X) ((b y (1:X))*(s y x))) (R x (b x y) (b y (1:X))) (Eq.symm (e12528 ((b y (1:X))*(s y x)))) (e12819 x y)))
theorem e12821 [Identities X] (x y z u w v5 : X) : (R x y z) = (L (R u y z) w v5) → (L u w v5) = x :=
  fun h1 => (e12658 (L u w v5) y z x (Eq.trans (e168 u w v5 y z) (Eq.symm h1)))
theorem e12822 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (R x z u)) = x :=
  (e12821 x z u x y (R x z u) (Eq.symm (e12457 (R x z u) y)))
theorem e12823 [Identities X] [FlexibleAll X] (x y z : X) : ((b (R x y z) (1:X))*x) = (b (R x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y z) j)) (e12822 x (b (R x y z) (1:X)) y z))) (e247 (R x y z) x)))
theorem e12824 [Identities X] [FlexibleAll X] (x y : X) : (b (R x (b x y) (b y (1:X))) x) = ((b (b ((b y (1:X))*(s y x)) (1:X)) (1:X))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*x)) (e12820 x y))) (e12823 x (b x y) (b y (1:X)))))
theorem e12825 [Identities X] [FlexibleAll X] (x y : X) : (b (R x (b x y) (b y (1:X))) x) = (((b y (1:X))*(s y x))*x) :=
  (Eq.trans (e12824 x y) (congrArg (fun j : X => (j*x)) (e12437 ((b y (1:X))*(s y x)))))
theorem e12826 [Identities X] [FlexibleAll X] (x y : X) : (b (R x (b x y) (b y (1:X))) x) = (x*(b (b ((b y (1:X))*(s y x)) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j (1:X)))) (e12820 x y))) (e5715 x (b x y) (b y (1:X)))))
theorem e12827 [Identities X] [FlexibleAll X] (x y : X) : (b (R x (b x y) (b y (1:X))) x) = (x*((b y (1:X))*(s y x))) :=
  (Eq.trans (e12826 x y) (congrArg (fun j : X => (x*j)) (e12437 ((b y (1:X))*(s y x)))))
theorem e12828 [Identities X] [FlexibleAll X] (x y : X) : (((b x (1:X))*(s x y))*y) = (y*((b x (1:X))*(s x y))) :=
  (e12526 (((b x (1:X))*(s x y))*y) (b (R y (b y x) (b x (1:X))) y) (y*((b x (1:X))*(s x y))) (Eq.symm (e12825 y x)) (e12827 y x))
theorem e12829 [Identities X] [FlexibleAll X] (x y z : X) : ((T (x*y) x)*(b (x*y) z)) = ((K y x)*z) :=
  (Eq.trans (e2768 (x*y) x z) (congrArg (fun j : X => (j*z)) (e12585 x y)))
theorem e12830 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(b (y*x) z)) = ((K x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (y*x) z))) (e12464 y x))) (e12829 y x z))
theorem e12831 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((y*x)*z)) = ((x*y)*z) :=
  (Eq.symm (e12649 (x*y) (y*x) z ((K x y)*((y*x)*z)) (e12830 x y ((y*x)*z))))
theorem e12832 [Identities X] [FlexibleAll X] (x y : X) : ((K (b x (1:X)) (s x y))*(((s x y)*(b x (1:X)))*y)) = (y*((b x (1:X))*(s x y))) :=
  (Eq.symm (e12439 (y*((b x (1:X))*(s x y))) (((b x (1:X))*(s x y))*y) ((K (b x (1:X)) (s x y))*(((s x y)*(b x (1:X)))*y)) (Eq.symm (e12828 x y)) (e12831 (b x (1:X)) (s x y) y)))
theorem e12833 [Identities X] [FlexibleAll X] (x y : X) : ((K x (s y x))*(((s x y)*(b x (1:X)))*y)) = (y*((b x (1:X))*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(((s x y)*(b x (1:X)))*y))) (e12817 x x y))) (e12832 x y))
theorem e12834 [Identities X] [FlexibleAll X] (x y : X) : ((K x y)*(((s x y)*(b x (1:X)))*y)) = (y*((b x (1:X))*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(((s x y)*(b x (1:X)))*y))) (e12724 x y))) (e12833 x y))
theorem e12835 [Identities X] [FlexibleAll X] (x y : X) : ((K x y)*((b x y)*(s x y))) = (y*((b x (1:X))*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e12813 x y))) (e12834 x y))
theorem e12836 [Identities X] (x y z u w : X) : (T x y) = (R (T z y) u w) → (R z u w) = x :=
  fun h1 => (e12483 (R z u w) y x (Eq.trans (Eq.symm (e55 z y u w)) (Eq.symm h1)))
theorem e12837 [Identities X] [FlexibleAll X] (x y z : X) : (R x y (T x z)) = x :=
  (e12836 x z x y (T x z) (Eq.symm (e12637 (T x z) y)))
theorem e12838 [Identities X] [FlexibleAll X] (x y z : X) : (R (s x y) z (b y x)) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s x y) z j)) (e43 x y))) (e12837 (s x y) z y))
theorem e12839 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x y) z)*z) = (T z (b y x)) :=
  (Eq.symm (Eq.trans (e2563 z (b y x)) (congrArg (fun j : X => (j*z)) (Eq.symm (e12525 x y z)))))
theorem e12840 [Identities X] [FlexibleAll X] (x y z : X) : (T (T x (b y z)) (b z y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b z y))) (e12839 z y x))) (e3628 (b z y) x))
theorem e12841 [Identities X] [FlexibleAll X] (x y z : X) : ((T x (b y z))*(b z y)) = ((b z y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b z y)*j)) (e12840 x y z))) (e23 (b z y) (T x (b y z)))))
theorem e12842 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(b y z))*(b z y)) = ((b z y)*((b y z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b z y))) (e12464 (b y z) x))) (e12841 ((b y z)*x) y z))
theorem e12843 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x (b y z) (b z y)) ((b z y)*((b y z)*x))) = ((b y z)*(b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (b y z) (b z y)) j)) (e12842 x y z))) (e809 x (b y z) (b z y)))
theorem e12844 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) ((b y x)*((b x y)*(s x y)))) = ((b x y)*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b y x)*((b x y)*(s x y))))) (e12838 x y (b x y)))) (e12843 (s x y) x y))
theorem e12845 [Identities X] [FlexibleAll X] (x y z : X) : (L x (K y z) (b y z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (b y z))) (e12514 y z))) (e9796 x y (b y z)))
theorem e12846 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) (b y z)) = u → x = u :=
  fun h1 => (e12492 x (K y z) (b y z) u (Eq.trans h1 (Eq.symm (e12845 u y z))))
theorem e12847 [Identities X] (x y z u w : X) : (L (L x y z) (u*w) (K w u)) = (L x (T y z) z) :=
  (e12439 (L (L x y z) (u*w) (K w u)) (L x y z) (L x (T y z) z) (e5141 (L x y z) u w) (e6362 x y z))
theorem e12848 [Identities X] (x y : X) : (L x y (1:X)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e4779 (b (1:X) (1:X))))) (e1572 x y (1:X)))
theorem e12849 [Identities X] (x y z : X) : (L x y (1:X)) = z → x = z :=
  fun h1 => (e12492 x y (1:X) z (Eq.trans h1 (Eq.symm (e12848 z y))))
theorem e12850 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K (b z (1:X)) z)) = u → x = u :=
  fun h1 => (e12849 x y u (Eq.trans (congrArg (fun j : X => (L x y j)) (Eq.symm (e12685 z))) h1))
theorem e12851 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (T y z) z) = u → (L x y z) = u :=
  fun h1 => (e12850 (L x y z) ((1:X)*(b (1:X) (1:X))) (1:X) u (Eq.trans (e12847 x y z (1:X) (b (1:X) (1:X))) h1))
theorem e12852 [Identities X] [FlexibleAll X] (x y : X) : (K x (T y (b x y))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12476 y x))) (e2801 x (T y (b x y)))))
theorem e12853 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (T (K x y) (b x y)) z) (T (K x y) (b x y)) (b x y)) = (b (s y x) ((b x y)*z)) :=
  (Eq.trans (e493 (K x y) (b x y) z) (congrArg (fun j : X => (b j ((b x y)*z))) (e12725 x y)))
theorem e12854 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (K x (T y (b x y))) z) (T (K x y) (b x y)) (b x y)) = (b (s y x) ((b x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j z) (T (K x y) (b x y)) (b x y))) (Eq.symm (e2558 x y (b x y))))) (e12853 x y z))
theorem e12855 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (K x y) z) (T (K x y) (b x y)) (b x y)) = (b (s y x) ((b x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j z) (T (K x y) (b x y)) (b x y))) (e12852 x y))) (e12854 x y z))
theorem e12856 [Identities X] [FlexibleAll X] (x y z : X) : (L ((K x y)*z) (T (K y x) (b y x)) (b y x)) = (b (s x y) ((b y x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (T (K y x) (b y x)) (b y x))) (e2524 y x z))) (e12855 y x z))
theorem e12857 [Identities X] [FlexibleAll X] (x y z : X) : (L ((K x y)*z) (K y x) (b y x)) = (b (s x y) ((b y x)*z)) :=
  (e12851 ((K x y)*z) (K y x) (b y x) (b (s x y) ((b y x)*z)) (e12856 x y z))
theorem e12858 [Identities X] [FlexibleAll X] (x y z : X) : (b (s x y) ((b y x)*z)) = ((K x y)*z) :=
  (Eq.symm (e12846 ((K x y)*z) y x (b (s x y) ((b y x)*z)) (e12857 x y z)))
theorem e12859 [Identities X] [FlexibleAll X] (x y : X) : ((K x y)*((b x y)*(s x y))) = ((b x y)*(b y x)) :=
  (Eq.symm (e12526 ((b x y)*(b y x)) (b (s x y) ((b y x)*((b x y)*(s x y)))) ((K x y)*((b x y)*(s x y))) (Eq.symm (e12844 x y)) (e12858 x y ((b x y)*(s x y)))))
theorem e12860 [Identities X] [FlexibleAll X] (x y : X) : (x*((b y (1:X))*(s y x))) = ((b y x)*(b x y)) :=
  (e12526 (x*((b y (1:X))*(s y x))) ((K y x)*((b y x)*(s y x))) ((b y x)*(b x y)) (Eq.symm (e12835 y x)) (e12859 y x))
theorem e12861 [Identities X] [FlexibleAll X] (x y : X) : (x*((b x y)*(b y (1:X)))) = ((b y x)*(b x y)) :=
  (e12526 (x*((b x y)*(b y (1:X)))) (x*((b y (1:X))*(s y x))) ((b y x)*(b x y)) (Eq.symm (e12800 x y x)) (e12860 x y))
theorem e12862 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(L (b x (1:X)) y z)) u x) = (x*(L (b (L x u x) (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (L x u x) (1:X)) y z))) (e12457 x u))) (e226 x u x y z)))
theorem e12863 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(L (b x (1:X)) y z)) u x) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (e12862 x y z u) (congrArg (fun j : X => (x*(L (b j (1:X)) y z))) (e12457 x u)))
theorem e12864 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (x*(L (b x (1:X)) z u))) = (1:X) :=
  (e2736 (x*(L (b x (1:X)) z u)) y x (e12863 x z u y))
theorem e12865 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (z*((b z x)*(b x (1:X))))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e217 x (b x (1:X)) z))) (e12864 x y (b z x) z))
theorem e12866 [Identities X] [FlexibleAll X] (x y z : X) : (a x y ((b x z)*(b z x))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12861 z x))) (e12865 x y z))
theorem e12867 [Identities X] [FlexibleAll X] (x y z : X) : (a x y ((L (b z (1:X)) z x)*(b (s x z) x))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (j*(b (s x z) x)))) (Eq.symm (e12728 z x)))) (e12866 x y (s x z)))
theorem e12868 [Identities X] [FlexibleAll X] (x y z : X) : (a x y ((L (b z (1:X)) z x)*z)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y ((L (b z (1:X)) z x)*j))) (e97 x z))) (e12867 x y z))
theorem e12869 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (z*(L (b z (1:X)) z x))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12797 z z x))) (e12868 x y z))
theorem e12870 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*(L (b x (1:X)) x y)) z y) = (x*(L (b x (1:X)) x y)) :=
  (e265 y z (x*(L (b x (1:X)) x y)) (e12869 y z x))
theorem e12871 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y z) u x) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e12457 x u))) (e190 x u x y z)))
theorem e12872 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (L (b x (1:X)) y z)) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e12871 (b x (1:X)) y z x))) (e12778 x (L (b x (1:X)) y z)))
theorem e12873 (x y z u : X) : (T x y) = ((s (T z y) u)*u) → z = x :=
  fun h1 => (e12483 z y x (Eq.trans (Eq.symm (e17 (T z y) u)) (Eq.symm h1)))
theorem e12874 [FlexibleAll X] (x y : X) : (x*(s (T y x) x)) = y :=
  (Eq.symm (e12873 (x*(s (T y x) x)) x y x (e12464 x (s (T y x) x))))
theorem e12875 [FlexibleAll X] (x y : X) : (s (T x y) y) = (b y x) :=
  (Eq.symm (e117 y (s (T x y) y) x (e12874 y x)))
theorem e12876 [FlexibleAll X] (x y : X) : (s (b x y) x) = (b x (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e43 y x))) (e12875 (s y x) x))
theorem e12877 [Identities X] [FlexibleAll X] (x y : X) : (s (b x (b (b x (1:X)) y)) (a x (b x (1:X)) y)) = y :=
  (e12495 y (b x (b (b x (1:X)) y)) (a x (b x (1:X)) y) (e12793 y x))
theorem e12878 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b x (1:X)) y) (b x (b (b x (1:X)) y))) = y :=
  (e12744 (b x (b (b x (1:X)) y)) x y y (e12877 x y))
theorem e12879 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x (b (b x (1:X)) y)) y) = z → (a x (b x (1:X)) y) = z :=
  fun h1 => (e12677 (b x (b (b x (1:X)) y)) (a x (b x (1:X)) y) z (Eq.trans (congrArg (fun j : X => (s (b x (b (b x (1:X)) y)) j)) (e12878 x y)) h1))
theorem e12880 [Identities X] [FlexibleAll X] (x y : X) : (s x (y*x)) = (b (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e12464 x y))) (e12756 x (x*y)))
theorem e12881 [Identities X] [FlexibleAll X] (x y : X) : (s x (y*x)) = (b x (s x y)) :=
  (e12526 (s x (y*x)) (b (x*y) x) (b x (s x y)) (e12880 x y) (e12760 x y))
theorem e12882 [Identities X] (x y z u : X) : ((s x (y*x))*(L (b (s x (y*x)) (1:X)) z u)) = (s (x*(L (T y x) z u)) (y*x)) :=
  (Eq.trans (e1426 x (y*x) z u) (congrArg (fun j : X => (s (x*(L j z u)) (y*x))) (Eq.symm (e13 y x))))
theorem e12883 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s x y))*(L (b (s x (y*x)) (1:X)) z u)) = (s (x*(L (T y x) z u)) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (s x (y*x)) (1:X)) z u))) (e12881 x y))) (e12882 x y z u))
theorem e12884 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) = (s (x*(L (T y x) z u)) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s x y))*(L (b j (1:X)) z u))) (e12881 x y))) (e12883 x y z u))
theorem e12885 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s x y)*(L (b (s x y) x) z u))) = (s (x*(L (T y x) z u)) (y*x)) :=
  (e12526 (b x ((s x y)*(L (b (s x y) x) z u))) ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) (s (x*(L (T y x) z u)) (y*x)) (Eq.symm (e220 x (s x y) z u)) (e12884 x y z u))
theorem e12886 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(L (T y x) z u)) (y*x)) = (b x ((s x y)*(L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((s x y)*(L j z u)))) (e97 x y))) (e12885 x y z u)))
theorem e12887 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((L x y z)*u) (x*u)) = (b u ((s u x)*(L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*u))) (e77 u x y z))) (e12886 u x y z))
theorem e12888 [Identities X] [FlexibleAll X] (x y : X) : (b (b (b x (1:X)) y) ((s (b (b x (1:X)) y) (b x (1:X)))*(L (b x (1:X)) x y))) = (s (b x (b (b x (1:X)) y)) ((b x (1:X))*(b (b x (1:X)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((b x (1:X))*(b (b x (1:X)) y)))) (e12785 x y))) (e12887 (b x (1:X)) x y (b (b x (1:X)) y))))
theorem e12889 [Identities X] [FlexibleAll X] (x y : X) : (b (b (b x (1:X)) y) ((s (b (b x (1:X)) y) (b x (1:X)))*(L (b x (1:X)) x y))) = (s (b x (b (b x (1:X)) y)) y) :=
  (Eq.trans (e12888 x y) (congrArg (fun j : X => (s (b x (b (b x (1:X)) y)) j)) (e3 (b x (1:X)) y)))
theorem e12890 [Identities X] [FlexibleAll X] (x y : X) : (b (b (b x (1:X)) y) ((s (b (b x (1:X)) y) (b x (1:X)))*(L (b x (1:X)) x y))) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12879 x y (b (b (b x (1:X)) y) ((s (b (b x (1:X)) y) (b x (1:X)))*(L (b x (1:X)) x y))) (Eq.symm (e12889 x y))))
theorem e12891 [Identities X] [FlexibleAll X] (x y : X) : (b (b (b x (1:X)) y) ((b (b x (1:X)) (s y (b x (1:X))))*(L (b x (1:X)) x y))) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x (1:X)) y) (j*(L (b x (1:X)) x y)))) (e12876 (b x (1:X)) y))) (e12890 x y))
theorem e12892 [FlexibleAll X] (x y : X) : (L (b x (1:X)) x (b x (s y x))) = (b (b x y) (b x (s y x))) :=
  (Eq.trans (e12721 x (s y x)) (congrArg (fun j : X => (b j (b x (s y x)))) (e43 y x)))
theorem e12893 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (b x (s y x))) = (L (b x (1:X)) x (s y x)) :=
  (e12526 (b (b x y) (b x (s y x))) (L (b x (1:X)) x (b x (s y x))) (L (b x (1:X)) x (s y x)) (Eq.symm (e12892 x y)) (e12720 x (s y x)))
theorem e12894 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) x (s y x)) = (L (b x (1:X)) x y) :=
  (e12439 (L (b x (1:X)) x (s y x)) (b y (s y x)) (L (b x (1:X)) x y) (e110 x y) (e12728 x y))
theorem e12895 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (b x (s y x))) = (L (b x (1:X)) x y) :=
  (e12526 (b (b x y) (b x (s y x))) (L (b x (1:X)) x (s y x)) (L (b x (1:X)) x y) (e12893 x y) (e12894 x y))
theorem e12896 (x y z : X) : (T (s x y) y) = (z*(b z (b y x))) :=
  (e12526 (T (s x y) y) (b y x) (z*(b z (b y x))) (e43 x y) (Eq.symm (e3 z (b y x))))
theorem e12897 (x y z u : X) : (T (s x y) y) = (z*u) → (b z (b y x)) = u :=
  fun h1 => (e24 z (b z (b y x)) u (Eq.trans (Eq.symm (e12896 x y z)) h1))
theorem e12898 [FlexibleAll X] (x y : X) : (b (b x (s y x)) (b x y)) = x :=
  (e12897 y x (b x (s y x)) x (e12473 (s y x) x))
theorem e12899 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x y) (b x (s y x)))*(L (b (b (b x y) (b x (s y x))) (1:X)) z u)) = (b (b x y) ((b x (s y x))*(L x z u))) :=
  (Eq.trans (e220 (b x y) (b x (s y x)) z u) (congrArg (fun j : X => (b (b x y) ((b x (s y x))*(L j z u)))) (e12898 x y)))
theorem e12900 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (1:X)) x y)*(L (b (b (b x y) (b x (s y x))) (1:X)) z u)) = (b (b x y) ((b x (s y x))*(L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (b (b x y) (b x (s y x))) (1:X)) z u))) (e12895 x y))) (e12899 x y z u))
theorem e12901 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (1:X)) x y)*(L (b (L (b x (1:X)) x y) (1:X)) z u)) = (b (b x y) ((b x (s y x))*(L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) x y)*(L (b j (1:X)) z u))) (e12895 x y))) (e12900 x y z u))
theorem e12902 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x u) = (b (b x u) ((b x (s u x))*(L x y z))) :=
  (Eq.symm (e12526 (b (b x u) ((b x (s u x))*(L x y z))) ((L (b x (1:X)) x u)*(L (b (L (b x (1:X)) x u) (1:X)) y z)) (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x u) (Eq.symm (e12901 x u y z)) (e226 (b x (1:X)) x u y z)))
theorem e12903 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) ((b x (s y x))*(L x z u))) = (L (b x (L x z u)) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e291 x z u))) (e12902 x z u y)))
theorem e12904 [Identities X] [FlexibleAll X] (x y : X) : (L (b (b x (1:X)) (L (b x (1:X)) x y)) (b x (1:X)) y) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12526 (a x (b x (1:X)) y) (b (b (b x (1:X)) y) ((b (b x (1:X)) (s y (b x (1:X))))*(L (b x (1:X)) x y))) (L (b (b x (1:X)) (L (b x (1:X)) x y)) (b x (1:X)) y) (Eq.symm (e12891 x y)) (e12903 (b x (1:X)) y x y)))
theorem e12905 [Identities X] [FlexibleAll X] (x y : X) : (L (x*(L (b x (1:X)) x y)) (b x (1:X)) y) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) y)) (e12872 x x y))) (e12904 x y))
theorem e12906 [Identities X] [FlexibleAll X] (x y : X) : (x*(L (b x (1:X)) x y)) = (a x (b x (1:X)) y) :=
  (e12526 (x*(L (b x (1:X)) x y)) (L (x*(L (b x (1:X)) x y)) (b x (1:X)) y) (a x (b x (1:X)) y) (Eq.symm (e12870 x y (b x (1:X)))) (e12905 x y))
theorem e12907 [Identities X] [FlexibleAll X] (x y : X) : (K x (x*y)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e9 x y))) (e12514 x (x*y))))
theorem e12908 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (x*y))*(b (x*y) z)) = (b (y*x) z) :=
  (Eq.trans (e2842 x (x*y) z) (congrArg (fun j : X => (b j z)) (e12464 x y)))
theorem e12909 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b (x*y) z)) = (b (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (x*y) z))) (e12907 x y))) (e12908 x y z))
theorem e12910 [Identities X] [FlexibleAll X] (x y z : X) : ((1:X)*(b ((b x y)*(b y x)) z)) = (b ((b y x)*(b x y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b ((b x y)*(b y x)) z))) (e12804 x y))) (e12909 (b x y) (b y x) z))
theorem e12911 [Identities X] [FlexibleAll X] (x y : X) : ((b x (s x y))*(y*x)) = x :=
  (e12802 x (y*x) (b x (s x y)) (e12881 x y))
theorem e12912 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*((b y x)*x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*((b y x)*x))) (e165 x y))) (e12911 x (b y x)))
theorem e12913 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x y)*(b y x)) x) = (L x (b y x) (b x y)) :=
  (Eq.symm (Eq.trans (e30 x (b y x) (b x y)) (congrArg (fun j : X => (b ((b x y)*(b y x)) j)) (e12912 x y))))
theorem e12914 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x y)*(b y x)) y) = (L y (b x y) (b y x)) :=
  (e12611 (b ((b x y)*(b y x)) y) (b ((b y x)*(b x y)) y) (L y (b x y) (b y x)) (e12910 x y y) (Eq.symm (e12913 y x)))
theorem e12915 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) (b (b x (s y x)) (b x y)) (b (b x y) (b x (s y x)))) = (b (x*(b (b x y) (b x (s y x)))) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(b (b x y) (b x (s y x)))) (b x y))) (e12898 x y))) (e12914 (b x (s y x)) (b x y))))
theorem e12916 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) (b (b x (s y x)) (b x y)) (b (b x y) (b x (s y x)))) = (b (x*(L (b x (1:X)) x y)) (b x y)) :=
  (Eq.trans (e12915 x y) (congrArg (fun j : X => (b (x*j) (b x y))) (e12895 x y)))
theorem e12917 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) x (b (b x y) (b x (s y x)))) = (b (x*(L (b x (1:X)) x y)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x y) j (b (b x y) (b x (s y x))))) (e12898 x y))) (e12916 x y))
theorem e12918 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(L (b x (1:X)) x y)) (b x y)) = (L (b x y) x (L (b x (1:X)) x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x y) x j)) (e12895 x y))) (e12917 x y)))
theorem e12919 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(s y x)) x) = (s x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e12465 x y))) (e12756 x (x*(s y x)))))
theorem e12920 [Identities X] [FlexibleAll X] (x y : X) : (b (T (x*y) y) x) = (s x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (Eq.symm (e12478 x y)))) (e12919 x (x*y)))
theorem e12921 [FlexibleAll X] (x y : X) : (T (x*y) y) = ((T x y)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e23 y x))) (e12464 y (T x y)))
theorem e12922 [Identities X] [FlexibleAll X] (x y : X) : (s x (x*(b y x))) = (s y x) :=
  (e12495 (s y x) x (x*(b y x)) (e12763 y x))
theorem e12923 [Identities X] [FlexibleAll X] (x y : X) : (s (s x y) x) = (s x (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (x*j))) (e97 x y))) (e12922 x (s x y))))
theorem e12924 [Identities X] [FlexibleAll X] (x y : X) : (s (s (b x y) x) (b x y)) = (s (b x y) (T y x)) :=
  (Eq.trans (e12923 (b x y) x) (congrArg (fun j : X => (s (b x y) j)) (Eq.symm (e12473 y x))))
theorem e12925 [Identities X] [FlexibleAll X] (x y : X) : (s (b x (s y x)) (b x y)) = (s (b x y) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x y))) (e12876 x y))) (e12924 x y))
theorem e12926 [Identities X] (x y z : X) : (s (x*y) (T y z)) = (x*(K z y)) :=
  (e19 (x*(K z y)) (T y z) (x*y) (e2473 x z y))
theorem e12927 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x (1:X)) x y)*(K z y)) = (s (b x y) (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T y z))) (e12750 x y))) (e12926 (L (b x (1:X)) x y) y z)))
theorem e12928 [Identities X] (x y z : X) : (b (x*y) (x*(T y z))) = (L (K y z) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (Eq.symm (e2348 y z)))) (e209 y (T y z) x)))
theorem e12929 [Identities X] (x y z : X) : (b (x*y) (x*(T y z))) = (K y z) :=
  (Eq.symm (e12467 (b (x*y) (x*(T y z))) (L (K y z) y x) (K y z) (e12928 x y z) (Eq.symm (e2440 y z x))))
theorem e12930 [Identities X] (x y z u : X) : ((x*y)*(K y z)) = u → (x*(T y z)) = u :=
  fun h1 => (Eq.symm (e12452 (x*y) (x*(T y z)) u (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (e12929 x y z)) h1)))
theorem e12931 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x y)*(K y z)) = u → ((L (b x (1:X)) x y)*(T y z)) = u :=
  fun h1 => (e12930 (L (b x (1:X)) x y) y z u (Eq.trans (congrArg (fun j : X => (j*(K y z))) (e12750 x y)) h1))
theorem e12932 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(K (x*(b x y)) z)) = (b x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T j z))) (e3 x y))) (e12537 x (b x y) z)))
theorem e12933 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(K y z)) = (b x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(K j z))) (e3 x y))) (e12932 x y z))
theorem e12934 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x (1:X)) x y)*(T y z)) = (b x (T y z)) :=
  (e12931 x y z (b x (T y z)) (e12933 x y z))
theorem e12935 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (1:X)) x (T y z)) = (L (b x (1:X)) x y) :=
  (e12612 (L (b x (1:X)) x (T y z)) (T y z) (b x (T y z)) (L (b x (1:X)) x y) (e12750 x (T y z)) (e12934 x y z))
theorem e12936 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (L (b z (1:X)) z x)) = ((T x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (e12935 z x y))) (e349 (T x y) z))
theorem e12937 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (T y z))*(K z y)) = (b x y) :=
  (e2501 (b x y) y z (b x (T y z)) (e12933 x y z))
theorem e12938 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (T x y) z) x) = (z*(K y x)) :=
  (Eq.symm (e12526 (z*(K y x)) ((b (s (T x y) z) (T x y))*(K y x)) (b (s (T x y) z) x) (Eq.symm (e350 (T x y) z (K y x))) (e12937 (s (T x y) z) x y)))
theorem e12939 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x (1:X)) x y)*(K z y)) = (b ((T y z)*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e12936 y z x))) (e12938 y z (L (b x (1:X)) x y))))
theorem e12940 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x y) (T y z)) = (b ((T y z)*x) y) :=
  (e12526 (s (b x y) (T y z)) ((L (b x (1:X)) x y)*(K z y)) (b ((T y z)*x) y) (Eq.symm (e12927 x y z)) (e12939 x y z))
theorem e12941 [Identities X] [FlexibleAll X] (x y : X) : (s (b x (s y x)) (b x y)) = (b ((T y x)*x) y) :=
  (e12526 (s (b x (s y x)) (b x y)) (s (b x y) (T y x)) (b ((T y x)*x) y) (e12925 x y) (e12940 x y x))
theorem e12942 [Identities X] [FlexibleAll X] (x y : X) : (s (b x (s y x)) (b x y)) = (b (T (y*x) x) y) :=
  (Eq.trans (e12941 x y) (congrArg (fun j : X => (b j y)) (Eq.symm (e12921 y x))))
theorem e12943 [Identities X] [FlexibleAll X] (x y : X) : (s (b x (s y x)) (b x y)) = (s y (y*x)) :=
  (Eq.symm (e12439 (s y (y*x)) (b (T (y*x) x) y) (s (b x (s y x)) (b x y)) (Eq.symm (e12920 y x)) (e12942 x y)))
theorem e12944 [FlexibleAll X] (x y : X) : (T (b x y) (b x (s y x))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (s y x)))) (e43 y x))) (e12475 (s y x) x))
theorem e12945 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(K z (b y x))) = (T (b x y) z) :=
  (Eq.symm (Eq.trans (e2349 (b x y) z) (congrArg (fun j : X => ((b x y)*j)) (e12525 x y z))))
theorem e12946 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x y) (b z (b x y)))*(b y x)) = (((b y x)*(K z (b x y)))*(b x y)) :=
  (Eq.symm (e12439 (((b y x)*(K z (b x y)))*(b x y)) ((b y x)*(T (b x y) (b z (b x y)))) ((T (b x y) (b z (b x y)))*(b y x)) (e12563 (b y x) z (b x y)) (e12806 x y (b z (b x y)))))
theorem e12947 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x y) (b z (b x y)))*(b y x)) = ((T (b y x) z)*(b x y)) :=
  (Eq.trans (e12946 x y z) (congrArg (fun j : X => (j*(b x y))) (e12945 y x z)))
theorem e12948 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x y) (b z (b x y)))*(b y x)) = ((b x y)*(T (b y x) z)) :=
  (Eq.symm (e12439 ((b x y)*(T (b y x) z)) ((T (b y x) z)*(b x y)) ((T (b x y) (b z (b x y)))*(b y x)) (Eq.symm (e12806 y x z)) (e12947 x y z)))
theorem e12949 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x y) (b z (1:X)))*(b y x)) = ((b x y)*(T (b y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y x))) (Eq.symm (e12558 (b x y) z)))) (e12948 x y z))
theorem e12950 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(T (b y x) (b z (1:X)))) = ((b y x)*(T (b x y) z)) :=
  (e12526 ((b x y)*(T (b y x) (b z (1:X)))) ((T (b y x) (b z (1:X)))*(b x y)) ((b y x)*(T (b x y) z)) (Eq.symm (e12806 y x (b z (1:X)))) (e12949 y x z))
theorem e12951 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*(T (b y x) y)) = ((b y x)*(s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y x)*j)) (e12798 x y))) (e12950 y x y)))
theorem e12952 [Identities X] (x y z : X) : (T (s x y) y) = z → (b y x) = z :=
  fun h1 => (Eq.symm (e12455 (b y x) (s y x) z (Eq.trans (e1291 y x (b (s y x) (1:X))) h1)))
theorem e12953 [Identities X] [FlexibleAll X] (x y z : X) : (T ((s x y)*(b x (1:X))) y) = z → (b y ((b x y)*(s x y))) = z :=
  fun h1 => (e12952 ((b x y)*(s x y)) y z (Eq.trans (congrArg (fun j : X => (T j y)) (e12812 x y)) h1))
theorem e12954 [Identities X] [FlexibleAll X] (x y : X) : (K (b x y) y) = (K y x) :=
  (e12526 (K (b x y) y) (K y (b (b x y) y)) (K y x) (Eq.symm (e12562 y (b x y))) (e3149 y x))
theorem e12955 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (1:X)) y) = (b x (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e12488 x y))) (e7029 x y)))
theorem e12956 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (1:X)) (b y x)) = (b x (K x y)) :=
  (Eq.trans (e12955 x (b y x)) (congrArg (fun j : X => (b x j)) (e12954 y x)))
theorem e12957 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (1:X)) (T (b y x) (b x (1:X)))) = (b x (K x y)) :=
  (e12526 (T (b x (1:X)) (T (b y x) (b x (1:X)))) (T (b x (1:X)) (b y x)) (b x (K x y)) (e1744 (b x (1:X)) (b y x)) (e12956 x y))
theorem e12958 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (1:X)) (s x y)) = (b x (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e12798 y x))) (e12957 x y))
theorem e12959 [Identities X] [FlexibleAll X] (x y : X) : (T (x*y) (T x (x*y))) = (y*x) :=
  (Eq.symm (e12439 (y*x) (T (x*y) x) (T (x*y) (T x (x*y))) (Eq.symm (e12464 x y)) (e1744 (x*y) x)))
theorem e12960 [Identities X] [FlexibleAll X] (x y : X) : (T (x*y) (T x y)) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) j)) (e12458 x y))) (e12959 x y))
theorem e12961 [Identities X] [FlexibleAll X] (x y : X) : (T ((b x (1:X))*(s x y)) (b x (K x y))) = ((s x y)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((b x (1:X))*(s x y)) j)) (e12958 x y))) (e12960 (b x (1:X)) (s x y)))
theorem e12962 (x y z u : X) : x = y → (z*u) = y → (s x u) = z :=
  fun h1 h2 => (Eq.symm (e16 (s x u) u y z (Eq.trans (e17 x u) h1) h2))
theorem e12963 [Identities X] (x y z : X) : (L (s ((x*y)*z) (x*y)) y x) = (s (x*(y*z)) (x*y)) :=
  (Eq.symm (e12962 (x*(y*z)) ((x*y)*(L z y x)) (L (s ((x*y)*z) (x*y)) y x) (x*y) (Eq.symm (e37 x y z)) (e78 (x*y) z y x)))
theorem e12964 [Identities X] (x y z u : X) : (L (s ((x*y)*z) (x*y)) y x) = (s u (x*y)) → (x*(y*z)) = u :=
  fun h1 => (e12801 (x*(y*z)) (x*y) u (Eq.trans (Eq.symm (e12963 x y z)) h1))
theorem e12965 [Identities X] [FlexibleAll X] (x y z : X) : (((K (b x (1:X)) y)*x)*z) = ((K (b x (1:X)) y)*(x*z)) :=
  (Eq.symm (e12964 (K (b x (1:X)) y) x z (((K (b x (1:X)) y)*x)*z) (e12491 (s (((K (b x (1:X)) y)*x)*z) ((K (b x (1:X)) y)*x)) x y)))
theorem e12966 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K (b x (1:X)) y))*z) = ((K (b x (1:X)) y)*(x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e1341 x y))) (e12965 x y z))
theorem e12967 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b (b x (1:X)) (1:X)) y)*((b x (1:X))*z)) = (((b x (1:X))*(K x y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*(K j y))*z)) (e12437 x))) (e12966 (b x (1:X)) y z)))
theorem e12968 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b (b x (1:X)) (1:X)) y)*((b x (1:X))*z)) = ((b x (K x y))*z) :=
  (Eq.trans (e12967 x y z) (congrArg (fun j : X => (j*z)) (e3097 x y)))
theorem e12969 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((b x (1:X))*z)) = ((b x (K x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j y)*((b x (1:X))*z))) (e12437 x))) (e12968 x y z))
theorem e12970 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((b y (K y x))*z)) = ((b y (1:X))*z) :=
  (e2616 y x ((b y (1:X))*z) ((b y (K y x))*z) (e12969 y x z))
theorem e12971 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(z*(b y (K y x)))) = ((b y (1:X))*(T z (b y (K y x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e23 (b y (K y x)) z))) (e12970 x y (T z (b y (K y x)))))
theorem e12972 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) (b y z)) = (K x (b z y)) :=
  (Eq.symm (e12815 (b z y) x (K (b x (1:X)) (b y z)) (e12525 z y (b x (1:X)))))
theorem e12973 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(b y (1:X))) (K (b y (1:X)) (b z y))) = ((b y (1:X))*(T x (b y (K y z)))) :=
  (Eq.trans (e2572 x (b y (1:X)) (b z y)) (congrArg (fun j : X => ((b y (1:X))*(T x j))) (e12956 y z)))
theorem e12974 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(b y (1:X))) (K y (b y z))) = ((b y (1:X))*(T x (b y (K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(b y (1:X))) j)) (e12972 y z y))) (e12973 x y z))
theorem e12975 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(T y (b x (K x z)))) = (T (y*(b x (1:X))) (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (y*(b x (1:X))) j)) (e12514 x z))) (e12974 y x z)))
theorem e12976 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(z*(b y (K y x)))) = (T (z*(b y (1:X))) (K y x)) :=
  (e12526 ((K x y)*(z*(b y (K y x)))) ((b y (1:X))*(T z (b y (K y x)))) (T (z*(b y (1:X))) (K y x)) (e12971 x y z) (e12975 y z x))
theorem e12977 (x y z u : X) : x = y → (z*u) = y → (b z x) = u :=
  fun h1 h2 => (Eq.symm (e2 z (b z x) y u (Eq.trans (e3 z x) h1) h2))
theorem e12978 [Identities X] (x y z : X) : (K x ((K x y)*z)) = (b x (T x z)) :=
  (Eq.symm (e12977 (T x z) (T x ((K x y)*z)) x (K x ((K x y)*z)) (Eq.symm (e2706 x y z)) (Eq.symm (e2349 x ((K x y)*z)))))
theorem e12979 [Identities X] (x y z : X) : (K x ((K x y)*z)) = (K x z) :=
  (e12467 (K x z) (b x (T x z)) (K x ((K x y)*z)) (e2348 x z) (e12978 x y z))
theorem e12980 [Identities X] (x y : X) : (b x (K y (b x (1:X)))) = (s (y*(b x (1:X))) y) :=
  (e117 x (s (y*(b x (1:X))) y) (K y (b x (1:X))) (e2609 x y))
theorem e12981 [Identities X] (x y : X) : ((b x (K y (b x (1:X))))*y) = (y*(b x (1:X))) :=
  (e12802 (y*(b x (1:X))) y (b x (K y (b x (1:X)))) (Eq.symm (e12980 x y)))
theorem e12982 [Identities X] [FlexibleAll X] (x y : X) : ((b x (K x y))*y) = (y*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*y)) (e12487 y x))) (e12981 x y))
theorem e12983 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (K x y)) y) = (b x (1:X)) :=
  (e25 y (b x (1:X)) (b x (K x y)) (Eq.symm (e12982 x y)))
theorem e12984 [Identities X] (x y z : X) : ((K x y)*(T (x*z) x)) = (T ((T x y)*z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e2577 x y z))) (e2887 x y (x*z))))
theorem e12985 [Identities X] [FlexibleAll X] (x y z : X) : (T ((T x y)*z) x) = ((K x y)*(z*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e12464 x z))) (e12984 x y z)))
theorem e12986 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x (K x y)) y)*(z*(b x (K x y)))) = (T ((b x (1:X))*z) (b x (K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*z) (b x (K x y)))) (e12983 x y))) (e12985 (b x (K x y)) y z)))
theorem e12987 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b (K y x) y))*(z*(b y (K y x)))) = (T ((b y (1:X))*z) (b y (K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(b y (K y x))))) (e12525 y (K y x) x))) (e12986 y x z))
theorem e12988 [Identities X] [FlexibleAll X] (x y z : X) : ((K x ((K x y)*y))*(z*(b y (K y x)))) = (T ((b y (1:X))*z) (b y (K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(z*(b y (K y x))))) (e2524 y x y))) (e12987 x y z))
theorem e12989 [Identities X] [FlexibleAll X] (x y z : X) : (T ((b x (1:X))*y) (b x (K x z))) = ((K z x)*(y*(b x (K x z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(b x (K x z))))) (e12979 z x x))) (e12988 z x y)))
theorem e12990 [Identities X] [FlexibleAll X] (x y z : X) : (T ((b x (1:X))*y) (b x (K x z))) = (T (y*(b x (1:X))) (K x z)) :=
  (Eq.symm (e12439 (T (y*(b x (1:X))) (K x z)) ((K z x)*(y*(b x (K x z)))) (T ((b x (1:X))*y) (b x (K x z))) (Eq.symm (e12976 z x y)) (e12989 x y z)))
theorem e12991 [Identities X] [FlexibleAll X] (x y : X) : (T ((s x y)*(b x (1:X))) (K x y)) = ((s x y)*(b x (1:X))) :=
  (Eq.symm (e12526 ((s x y)*(b x (1:X))) (T ((b x (1:X))*(s x y)) (b x (K x y))) (T ((s x y)*(b x (1:X))) (K x y)) (Eq.symm (e12961 x y)) (e12990 x (s x y) y)))
theorem e12992 [Identities X] (x y z : X) : (x*(K x y)) = z → (T x y) = z :=
  fun h1 => (Eq.symm (e12452 x (T x y) z (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e2348 x y))) h1)))
theorem e12993 [Identities X] (x y z u : X) : (T x (K y z)) = u → (T x (K z y)) = u :=
  fun h1 => (e12992 x (K z y) u (Eq.trans (e3346 x z y) h1))
theorem e12994 [Identities X] [FlexibleAll X] (x y : X) : (K x (s x y)) = (K y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e97 x y))) (e12954 (s x y) x)))
theorem e12995 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) ((K x y)*z)) = (b (y*x) z) :=
  (e117 (x*y) (b (y*x) z) ((K x y)*z) (e12830 x y z))
theorem e12996 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*(T x y)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e12459 x y))) (e1157 x y))
theorem e12997 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) y) = z → (T x y) = z :=
  fun h1 => (e12442 (b x y) (T x y) z (Eq.trans (congrArg (fun j : X => (b (b x y) j)) (e12996 x y)) h1))
theorem e12998 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b x y)) = z → (T x y) = z :=
  fun h1 => (e12997 x y z (Eq.trans (Eq.symm (e145 x y)) h1))
theorem e12999 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (b (y*x) z)) = u → (T (x*y) ((K x y)*z)) = u :=
  fun h1 => (e12998 (x*y) ((K x y)*z) u (Eq.trans (congrArg (fun j : X => (T (x*y) j)) (e12995 x y z)) h1))
theorem e13000 [FlexibleAll X] (x y : X) : (L x (s y x) (b y (1:X))) = (b ((b y (1:X))*(s y x)) (1:X)) :=
  (Eq.trans (e2482 x y (b y (1:X))) (congrArg (fun j : X => (b ((b y (1:X))*(s y x)) j)) (e12436 y)))
theorem e13001 [Identities X] [FlexibleAll X] (x y z : X) : (T (T (x*y) z) x) = (T (y*x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e12464 x y))) (e63 (x*y) x z)))
theorem e13002 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (L z x y)) = (T (T (y*x) z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e12630 y x z))) (e13001 y x (L z x y))))
theorem e13003 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (L z x y)) = (T (x*y) z) :=
  (Eq.symm (e12439 (T (x*y) z) (T (T (y*x) z) y) (T (x*y) (L z x y)) (Eq.symm (e13001 y x z)) (e13002 x y z)))
theorem e13004 [Identities X] [FlexibleAll X] (x y : X) : (T ((s x y)*(b x (1:X))) (b ((b x (1:X))*(s x y)) (1:X))) = (T ((s x y)*(b x (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s x y)*(b x (1:X))) j)) (e13000 y x))) (e13003 (s x y) (b x (1:X)) y))
theorem e13005 [Identities X] [FlexibleAll X] (x y : X) : (T ((s x y)*(b x (1:X))) ((K (s x y) (b x (1:X)))*(1:X))) = (T ((s x y)*(b x (1:X))) y) :=
  (e12999 (s x y) (b x (1:X)) (1:X) (T ((s x y)*(b x (1:X))) y) (e13004 x y))
theorem e13006 [Identities X] [FlexibleAll X] (x y : X) : (T ((s x y)*(b x (1:X))) ((K x (s x y))*(1:X))) = (T ((s x y)*(b x (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s x y)*(b x (1:X))) (j*(1:X)))) (e12487 (s x y) x))) (e13005 x y))
theorem e13007 [Identities X] [FlexibleAll X] (x y : X) : (T ((s x y)*(b x (1:X))) ((K y x)*(1:X))) = (T ((s x y)*(b x (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s x y)*(b x (1:X))) (j*(1:X)))) (e12994 x y))) (e13006 x y))
theorem e13008 [Identities X] [FlexibleAll X] (x y : X) : (T ((s x y)*(b x (1:X))) (K y x)) = (T ((s x y)*(b x (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s x y)*(b x (1:X))) j)) (e11 (K y x)))) (e13007 x y))
theorem e13009 [Identities X] [FlexibleAll X] (x y : X) : (T ((s x y)*(b x (1:X))) (K x y)) = (T ((s x y)*(b x (1:X))) y) :=
  (e12993 ((s x y)*(b x (1:X))) y x (T ((s x y)*(b x (1:X))) y) (e13008 x y))
theorem e13010 [Identities X] [FlexibleAll X] (x y : X) : (T ((s x y)*(b x (1:X))) y) = ((s x y)*(b x (1:X))) :=
  (Eq.symm (e12526 ((s x y)*(b x (1:X))) (T ((s x y)*(b x (1:X))) (K x y)) (T ((s x y)*(b x (1:X))) y) (Eq.symm (e12991 x y)) (e13009 x y)))
theorem e13011 [Identities X] [FlexibleAll X] (x y : X) : (b x ((b y x)*(s y x))) = ((s y x)*(b y (1:X))) :=
  (e12953 y x ((s y x)*(b y (1:X))) (e13010 y x))
theorem e13012 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) ((b y (T x y))*(b x y))) = ((s y (T x y))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) ((b y (T x y))*j))) (e12756 y x))) (e13011 (T x y) y))
theorem e13013 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) ((T (b y x) y)*(b x y))) = ((s y (T x y))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (j*(b x y)))) (Eq.symm (e12747 y x)))) (e13012 x y))
theorem e13014 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) ((b x y)*(T (b y x) y))) = ((s y (T x y))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e12806 y x y))) (e13013 x y))
theorem e13015 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) ((b y x)*(s y x))) = ((s y (T x y))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e12951 x y))) (e13014 x y))
theorem e13016 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) ((b y x)*(s y x))) = ((b x y)*(b y (1:X))) :=
  (Eq.trans (e13015 x y) (congrArg (fun j : X => (j*(b y (1:X)))) (e12756 y x)))
theorem e13017 [Identities X] [FlexibleAll X] (x y : X) : (b (T (b x y) (b x (s y x))) (x*(s (b x (s y x)) (b x y)))) = ((b (b x y) (b x (s y x)))*(b (b x (s y x)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x y) (b x (s y x))) (j*(s (b x (s y x)) (b x y))))) (e12898 x y))) (e13016 (b x y) (b x (s y x))))
theorem e13018 [Identities X] [FlexibleAll X] (x y : X) : ((b (b x y) (b x (s y x)))*(b (b x (s y x)) (1:X))) = (b (s y x) (x*(s (b x (s y x)) (b x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(s (b x (s y x)) (b x y))))) (e12944 x y))) (e13017 x y)))
theorem e13019 [Identities X] [FlexibleAll X] (x y : X) : ((b (b x y) (b x (s y x)))*(b (b x (s y x)) (1:X))) = (b (s y x) (x*(s y (y*x)))) :=
  (Eq.trans (e13018 x y) (congrArg (fun j : X => (b (s y x) (x*j))) (e12943 x y)))
theorem e13020 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) (y*(s x (x*y)))) = ((L (b y (1:X)) y x)*(b (b y (s x y)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b y (s x y)) (1:X)))) (e12895 y x))) (e13019 y x)))
theorem e13021 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*z) = ((s y x)*u) → ((b x y)*u) = z :=
  fun h1 => (e24 (K x y) ((b x y)*u) z (Eq.trans (e12517 x y u) (Eq.symm h1)))
theorem e13022 [Identities X] (x y z u : X) : ((T x y)*(b x z)) = u → ((K x y)*z) = u :=
  fun h1 => (e12527 (K x y) x z u (Eq.trans (e2577 x y (b x z)) h1))
theorem e13023 [Identities X] (x y z u : X) : ((T x y)*z) = u → ((K x y)*(x*z)) = u :=
  fun h1 => (e13022 x y (x*z) u (Eq.trans (congrArg (fun j : X => ((T x y)*j)) (e9 x z)) h1))
theorem e13024 [Identities X] [FlexibleAll X] (x y : X) : (s (b x y) y) = (b y (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e12746 y x))) (e12875 (s y x) y))
theorem e13025 (x y z u : X) : (s x y) = z → (s u y) = z → x = u :=
  fun h k => canS₁ (h.trans k.symm)
theorem e13026 (x y z : X) : ((b (s x (s y z)) x)*z) = y :=
  (e13025 ((b (s x (s y z)) x)*z) z (b (s x (s y z)) x) y (e15 (b (s x (s y z)) x) z) (Eq.symm (e97 x (s y z))))
theorem e13027 (x y z u : X) : ((b (s x (s y z)) x)*u) = y → z = u :=
  fun h1 => (e24 (b (s x (s y z)) x) z u (Eq.trans (e13026 x y z) (Eq.symm h1)))
theorem e13028 [FlexibleAll X] (x : X) : (s (1:X) (s (1:X) x)) = x :=
  (Eq.symm (e13027 (1:X) (1:X) x (s (1:X) (s (1:X) x)) (e12436 (s (1:X) (s (1:X) x)))))
theorem e13029 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) x)) (b y (s y x))) = x :=
  (Eq.symm (e12439 x (T (s (1:X) (s (1:X) x)) (b x (1:X))) (T (s (1:X) (s (1:X) x)) (b y (s y x))) (Eq.symm (e2245 (1:X) x)) (e11158 (s (1:X) (s (1:X) x)) y x)))
theorem e13030 [Identities X] (x y : X) : ((s (1:X) (s (1:X) x))*(b y (s y x))) = ((b y (s y x))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (s y x))*j)) (e13029 x y))) (e23 (b y (s y x)) (s (1:X) (s (1:X) x)))))
theorem e13031 [Identities X] [FlexibleAll X] (x y : X) : ((b x (s x y))*y) = (y*(b x (s x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (s x y)))) (e13028 y))) (e13030 y x)))
theorem e13032 [Identities X] (x y z u : X) : ((T x y)*z) = (x*(y*u)) → ((T y x)*u) = z :=
  fun h1 => (e24 (T x y) ((T y x)*u) z (Eq.trans (e4900 x y u) (Eq.symm h1)))
theorem e13033 [Identities X] (x y z : X) : (x*(y*((K x y)*z))) = ((T x y)*(y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e3937 y x z))) (e4900 x y ((K x y)*z))))
theorem e13034 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(y*(b (x*y) z))) = (x*(y*(b (y*x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*j))) (e12909 x y z))) (e13033 x y (b (x*y) z))))
theorem e13035 [Identities X] [FlexibleAll X] (x y : X) : ((T x y)*(y*(b x (s x y)))) = (x*(y*(b (y*x) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(y*j))) (e12760 x y))) (e13034 x y x))
theorem e13036 [Identities X] [FlexibleAll X] (x y : X) : ((T x y)*(y*(b x (s x y)))) = (x*(y*(b x (b y x)))) :=
  (Eq.trans (e13035 x y) (congrArg (fun j : X => (x*(y*j))) (e12765 y x)))
theorem e13037 [Identities X] [FlexibleAll X] (x y : X) : ((T x y)*(b y (b x y))) = (x*(b y (s y x))) :=
  (e13032 y x (x*(b y (s y x))) (b y (b x y)) (e13036 y x))
theorem e13038 [Identities X] [FlexibleAll X] (x y : X) : ((T x y)*(b y (b x y))) = ((b y (s y x))*x) :=
  (Eq.symm (e12439 ((b y (s y x))*x) (x*(b y (s y x))) ((T x y)*(b y (b x y))) (e13031 y x) (e13037 x y)))
theorem e13039 [Identities X] [FlexibleAll X] (x y : X) : ((T x y)*(b y (b x y))) = ((s (b x y) y)*x) :=
  (Eq.trans (e13038 x y) (congrArg (fun j : X => (j*x)) (Eq.symm (e13024 x y))))
theorem e13040 [Identities X] [FlexibleAll X] (x y : X) : ((K x y)*(x*(b y (b x y)))) = ((s (b x y) y)*x) :=
  (e13023 x y (b y (b x y)) ((s (b x y) y)*x) (e13039 x y))
theorem e13041 [Identities X] [FlexibleAll X] (x y : X) : ((K x (b y x))*(y*(b x (b y x)))) = ((s (b y x) x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(b x (b y x))))) (Eq.symm (e12562 x y)))) (e13040 y x))
theorem e13042 [Identities X] [FlexibleAll X] (x y : X) : ((b x (b y x))*y) = (y*(b x (b y x))) :=
  (e13021 x (b y x) (y*(b x (b y x))) y (e13041 x y))
theorem e13043 [Identities X] [FlexibleAll X] (x y : X) : (b (T (b x y) y) ((b y (b x y))*x)) = ((b (b x y) y)*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x y) y) ((b y (b x y))*j))) (e165 y x))) (e13016 (b x y) y))
theorem e13044 [Identities X] [FlexibleAll X] (x y : X) : (b (T (b x y) y) (x*(b y (b x y)))) = ((b (b x y) y)*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x y) y) j)) (e13042 y x))) (e13043 x y))
theorem e13045 [Identities X] [FlexibleAll X] (x y : X) : (b (T (b x y) y) (x*(b y (b x y)))) = ((T x y)*(b y (1:X))) :=
  (Eq.trans (e13044 x y) (congrArg (fun j : X => (j*(b y (1:X)))) (Eq.symm (e12460 x y))))
theorem e13046 [Identities X] [FlexibleAll X] (x y : X) : (b (T (b x y) y) (x*(b y (b x y)))) = ((b y (1:X))*x) :=
  (Eq.symm (e12439 ((b y (1:X))*x) ((T x y)*(b y (1:X))) (b (T (b x y) y) (x*(b y (b x y)))) (Eq.symm (e12702 x y)) (e13045 x y)))
theorem e13047 [Identities X] [FlexibleAll X] (x y z : X) : (T (T (b x (s x y)) z) x) = (T (b x (b y x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j z) x)) (e13024 y x))) (e467 (b y x) x z))
theorem e13048 [Identities X] (x y z : X) : (T (s x (s x y)) z) = (s x (s x (T y z))) :=
  (Eq.symm (e12495 (T (s x (s x y)) z) x (s x (T y z)) (e3847 x y z)))
theorem e13049 (x y z : X) : (b (s x y) x) = z → y = z :=
  fun h1 => (e12442 (s x y) y z (Eq.trans (congrArg (fun j : X => (b (s x y) j)) (e17 x y)) h1))
theorem e13050 [Identities X] (x y z u : X) : (b (T (s x (s x y)) z) x) = u → (s x (T y z)) = u :=
  fun h1 => (e13049 x (s x (T y z)) u (Eq.trans (congrArg (fun j : X => (b j x)) (Eq.symm (e13048 x y z))) h1))
theorem e13051 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (s x y) z) x) = (x*(T (b x y) z)) :=
  (Eq.symm (e12439 (x*(T (b x y) z)) (y*(K z (b y x))) (b (T (s x y) z) x) (e12535 x y z) (e10160 x y z)))
theorem e13052 [Identities X] [FlexibleAll X] (x y z : X) : (x*(T (b x (s x y)) z)) = (s x (T y z)) :=
  (Eq.symm (e13050 x y z (x*(T (b x (s x y)) z)) (e13051 x (s x y) z)))
theorem e13053 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (s x y)) z) = (b x (s x (T y z))) :=
  (Eq.symm (e117 x (T (b x (s x y)) z) (s x (T y z)) (e13052 x y z)))
theorem e13054 [Identities X] [FlexibleAll X] (x y z : X) : (T (T (b x (s x y)) z) x) = (b x (b (T y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e13053 x y z)))) (e12748 x (T y z)))
theorem e13055 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (b y x)) z) = (b x (b (T y z) x)) :=
  (e12526 (T (b x (b y x)) z) (T (T (b x (s x y)) z) x) (b x (b (T y z) x)) (Eq.symm (e13047 x y z)) (e13054 x y z))
theorem e13056 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (b y x)) (K z y)) = (b x (b y x)) :=
  (Eq.trans (e13055 x y (K z y)) (congrArg (fun j : X => (b x (b j x))) (e1070 y z)))
theorem e13057 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (s x y)) (T x z)) = (T (b x (b y x)) (K x z)) :=
  (Eq.symm (e12526 (T (b x (b y x)) (K x z)) (T (T (b x (s x y)) (K x z)) x) (T (b x (s x y)) (T x z)) (Eq.symm (e13047 x y (K x z))) (e7733 (b x (s x y)) x z)))
theorem e13058 (x y z : X) : (b (x*(b x y)) z) = (b y z) :=
  (e12977 z (y*(b y z)) (x*(b x y)) (b y z) (Eq.symm (e3 y z)) (e1705 x y (b y z)))
theorem e13059 [Identities X] [FlexibleAll X] (x y : X) : (s (T x y) (x*y)) = (b (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*y))) (e12458 x y))) (e12875 x (x*y)))
theorem e13060 [Identities X] [FlexibleAll X] (x y : X) : (s (T x y) (x*y)) = (b x (s x y)) :=
  (e12526 (s (T x y) (x*y)) (b (x*y) x) (b x (s x y)) (e13059 x y) (e12760 x y))
theorem e13061 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(s x z)) = (x*(s (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e12541 x y z))) (e2560 x y (s x z))))
theorem e13062 [Identities X] [FlexibleAll X] (x y : X) : (T (b x y) (T y x)) = (T (b x y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) j)) (e12475 y x))) (e1744 (b x y) (T y x))))
theorem e13063 [Identities X] [FlexibleAll X] (x y z : X) : (R (T (s x y) (T z y)) y (T (b y z) y)) = (b (T z y) (x*(b y (T z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T (s x y) (T z y)) y j)) (Eq.symm (e12747 y z)))) (e2450 x y (T z y)))
theorem e13064 [Identities X] [FlexibleAll X] (x y z : X) : (R (T (s x y) (T z y)) y (b y z)) = (b (T z y) (x*(b y (T z y)))) :=
  (Eq.symm (e12526 (b (T z y) (x*(b y (T z y)))) (R (T (s x y) (T z y)) y (T (b y z) y)) (R (T (s x y) (T z y)) y (b y z)) (Eq.symm (e13063 x y z)) (e4283 (T (s x y) (T z y)) y (b y z))))
theorem e13065 [FlexibleAll X] (x y z : X) : (T x y) = z → (y*(s z y)) = x :=
  fun h1 => (e12483 (y*(s z y)) y x (Eq.trans (e12465 y z) (Eq.symm h1)))
theorem e13066 [Identities X] [FlexibleAll X] (x y : X) : (x*(K y x)) = (y*(s x y)) :=
  (Eq.symm (e13065 (x*(K y x)) y x (e2592 x y)))
theorem e13067 [Identities X] [FlexibleAll X] (x y z : X) : (T x (y*(s z y))) = (T x (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13066 z y))) (e8746 x z y))
theorem e13068 [Identities X] (x y z : X) : (R x y (s z y)) = (R x y (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e43 z y))) (e4283 x y (s z y))))
theorem e13069 [Identities X] (x y z : X) : (R (T (s x y) (y*(s z y))) y (b y z)) = (b (y*(s z y)) (x*(s z y))) :=
  (Eq.symm (e12526 (b (y*(s z y)) (x*(s z y))) (R (T (s x y) (y*(s z y))) y (s z y)) (R (T (s x y) (y*(s z y))) y (b y z)) (Eq.symm (e8599 x y (s z y))) (e13068 (T (s x y) (y*(s z y))) y z)))
theorem e13070 [Identities X] [FlexibleAll X] (x y z : X) : (R (T (s x y) (T z y)) y (b y z)) = (b (y*(s z y)) (x*(s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (b y z))) (e13067 (s x y) y z))) (e13069 x y z))
theorem e13071 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(s y x)) (z*(s y x))) = (b (T y x) (z*(b x (T y x)))) :=
  (Eq.symm (e12526 (b (T y x) (z*(b x (T y x)))) (R (T (s z x) (T y x)) x (b x y)) (b (x*(s y x)) (z*(s y x))) (Eq.symm (e13064 z x y)) (e13070 z x y)))
theorem e13072 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(s y x)) (z*(s y x))) = (b (T y x) (z*(T (b x y) x))) :=
  (Eq.trans (e13071 x y z) (congrArg (fun j : X => (b (T y x) (z*j))) (Eq.symm (e12747 x y))))
theorem e13073 [Identities X] [FlexibleAll X] (x y z : X) : (b ((T x y)*(s (b y x) (T x y))) (z*(s (b y x) (T x y)))) = (b (T (b y x) x) (z*(T (b (T x y) (b y x)) (T x y)))) :=
  (Eq.trans (e13072 (T x y) (b y x) z) (congrArg (fun j : X => (b j (z*(T (b (T x y) (b y x)) (T x y))))) (e13062 y x)))
theorem e13074 [Identities X] [FlexibleAll X] (x y z : X) : (b ((T x y)*(b ((T x y)*y) x)) (z*(s (b y x) (T x y)))) = (b (T (b y x) x) (z*(T (b (T x y) (b y x)) (T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T x y)*j) (z*(s (b y x) (T x y))))) (e12940 y x y))) (e13073 x y z))
theorem e13075 [Identities X] [FlexibleAll X] (x y z : X) : (b ((T x y)*(b (T (x*y) y) x)) (z*(s (b y x) (T x y)))) = (b (T (b y x) x) (z*(T (b (T x y) (b y x)) (T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T x y)*(b j x)) (z*(s (b y x) (T x y))))) (Eq.symm (e12921 x y)))) (e13074 x y z))
theorem e13076 [Identities X] [FlexibleAll X] (x y z : X) : (b ((T x y)*(s x (x*y))) (z*(s (b y x) (T x y)))) = (b (T (b y x) x) (z*(T (b (T x y) (b y x)) (T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T x y)*j) (z*(s (b y x) (T x y))))) (e12920 x y))) (e13075 x y z))
theorem e13077 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(s (T x y) (x*y))) (z*(s (b y x) (T x y)))) = (b (T (b y x) x) (z*(T (b (T x y) (b y x)) (T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*(s (b y x) (T x y))))) (e13061 x y (x*y)))) (e13076 x y z))
theorem e13078 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) y) (z*(T (b (T y x) (b x y)) (T y x)))) = (b (y*(b y (s y x))) (z*(s (b x y) (T y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (y*j) (z*(s (b x y) (T y x))))) (e13060 y x))) (e13077 y x z)))
theorem e13079 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) y) (z*(T (b (T y x) (b x y)) (T y x)))) = (b (s y x) (z*(s (b x y) (T y x)))) :=
  (Eq.symm (e12439 (b (s y x) (z*(s (b x y) (T y x)))) (b (y*(b y (s y x))) (z*(s (b x y) (T y x)))) (b (T (b x y) y) (z*(T (b (T y x) (b x y)) (T y x)))) (Eq.symm (e13058 y (s y x) (z*(s (b x y) (T y x))))) (e13078 x y z)))
theorem e13080 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) y) (z*(T (b (T y x) (b x y)) (T y x)))) = (b (s y x) (z*(b ((T y x)*x) y))) :=
  (Eq.trans (e13079 x y z) (congrArg (fun j : X => (b (s y x) (z*j))) (e12940 x y x)))
theorem e13081 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) y) (z*(T (b (T y x) (b x y)) (T y x)))) = (b (s y x) (z*(b (T (y*x) x) y))) :=
  (Eq.trans (e13080 x y z) (congrArg (fun j : X => (b (s y x) (z*(b j y)))) (Eq.symm (e12921 y x))))
theorem e13082 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) y) (z*(T (b (T y x) (b x y)) (T y x)))) = (b (s y x) (z*(s y (y*x)))) :=
  (Eq.trans (e13081 x y z) (congrArg (fun j : X => (b (s y x) (z*j))) (e12920 y x)))
theorem e13083 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) y) (z*(T (b y (s y x)) (T y x)))) = (b (s y x) (z*(s y (y*x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x y) y) (z*(T j (T y x))))) (e12726 y x))) (e13082 x y z))
theorem e13084 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) y) (z*(T (b y (b x y)) (K y x)))) = (b (s y x) (z*(s y (y*x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x y) y) (z*j))) (e13057 y x x))) (e13083 x y z))
theorem e13085 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) y) (z*(b y (b x y)))) = (b (s y x) (z*(s y (y*x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x y) y) (z*j))) (e13056 y x y))) (e13084 x y z))
theorem e13086 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) (y*(s x (x*y)))) = ((b x (1:X))*y) :=
  (Eq.symm (e12526 ((b x (1:X))*y) (b (T (b y x) x) (y*(b x (b y x)))) (b (s x y) (y*(s x (x*y)))) (Eq.symm (e13046 y x)) (e13085 y x y)))
theorem e13087 [Identities X] [FlexibleAll X] (x y : X) : ((L (b x (1:X)) x y)*(b (b x (s y x)) (1:X))) = ((b y (1:X))*x) :=
  (e12526 ((L (b x (1:X)) x y)*(b (b x (s y x)) (1:X))) (b (s y x) (x*(s y (y*x)))) ((b y (1:X))*x) (Eq.symm (e13020 y x)) (e13086 y x))
theorem e13088 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b ((b y z)*(b z y)) (1:X))) = x :=
  (e12485 x ((b y z)*(b z y)) x (e4667 x y z))
theorem e13089 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b ((b y z)*(b z y)) (1:X))) = u → x = u :=
  fun h1 => (e12483 x (b ((b y z)*(b z y)) (1:X)) u (Eq.trans h1 (Eq.symm (e13088 u y z))))
theorem e13090 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x y)*(b y x)) z) = (b ((b y x)*(b x y)) z) :=
  (e4773 (b ((b x y)*(b y x)) z) (b ((b y x)*(b x y)) z) (e12910 x y z))
theorem e13091 [Identities X] [FlexibleAll X] (x y z : X) : (T (b ((b x y)*(b y x)) z) (b ((b y x)*(b x y)) (1:X))) = (s z ((b y x)*(b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b ((b y x)*(b x y)) (1:X)))) (e13090 y x z))) (e12803 ((b y x)*(b x y)) z))
theorem e13092 [Identities X] [FlexibleAll X] (x y z : X) : (s x ((b y z)*(b z y))) = (b ((b z y)*(b y z)) x) :=
  (Eq.symm (e13089 (b ((b z y)*(b y z)) x) y z (s x ((b y z)*(b z y))) (e13091 z y x)))
theorem e13093 [Identities X] (x y z u w v5 : X) : (L (L x y z) u w) = (L v5 y z) → (L x u w) = v5 :=
  fun h1 => (e12492 (L x u w) y z v5 (Eq.trans (e190 x u w y z) h1))
theorem e13094 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (L x z u)) = x :=
  (e13093 x z u y (L x z u) x (e12457 (L x z u) y))
theorem e13095 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b ((b z (1:X))*(s z x)) (1:X))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e13000 x z))) (e13094 x y (s z x) (b z (1:X))))
theorem e13096 [Identities X] [FlexibleAll X] (x y : X) : (s (L x ((b y (1:X))*(s y x)) (b ((b y (1:X))*(s y x)) (1:X))) (x*((b y (1:X))*(s y x)))) = (b ((b y (1:X))*(s y x)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L x ((b y (1:X))*(s y x)) (b ((b y (1:X))*(s y x)) (1:X))) j)) (e12828 y x))) (e12693 x ((b y (1:X))*(s y x))))
theorem e13097 [Identities X] [FlexibleAll X] (x y : X) : (s x (x*((b y (1:X))*(s y x)))) = (b ((b y (1:X))*(s y x)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*((b y (1:X))*(s y x))))) (e13095 x ((b y (1:X))*(s y x)) y))) (e13096 x y))
theorem e13098 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*(s x y)) (1:X)) = (s y ((b x y)*(b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (e12860 y x))) (e13097 y x)))
theorem e13099 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*(s x y)) (1:X)) = (b ((b y x)*(b x y)) y) :=
  (Eq.symm (e12439 (b ((b y x)*(b x y)) y) (s y ((b x y)*(b y x))) (b ((b x (1:X))*(s x y)) (1:X)) (Eq.symm (e13092 y x y)) (e13098 x y)))
theorem e13100 [Identities X] [FlexibleAll X] (x y : X) : (L x (b y x) (b x y)) = (b ((b y (1:X))*(s y x)) (1:X)) :=
  (e12439 (L x (b y x) (b x y)) (b ((b x y)*(b y x)) x) (b ((b y (1:X))*(s y x)) (1:X)) (Eq.symm (e12913 x y)) (e13099 y x))
theorem e13101 [Identities X] [FlexibleAll X] (x y : X) : (L x (b y x) (b x y)) = (b ((b x y)*(b y (1:X))) (1:X)) :=
  (Eq.trans (e13100 x y) (congrArg (fun j : X => (b j (1:X))) (e12799 y x)))
theorem e13102 [Identities X] [FlexibleAll X] (x y : X) : (b ((b (b x y) (b x (s y x)))*(b (b x (s y x)) (1:X))) (1:X)) = (L (b x y) x (b (b x y) (b x (s y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x y) j (b (b x y) (b x (s y x))))) (e12898 x y))) (e13101 (b x y) (b x (s y x)))))
theorem e13103 [Identities X] [FlexibleAll X] (x y : X) : (b ((b (b x y) (b x (s y x)))*(b (b x (s y x)) (1:X))) (1:X)) = (L (b x y) x (L (b x (1:X)) x y)) :=
  (Eq.trans (e13102 x y) (congrArg (fun j : X => (L (b x y) x j)) (e12895 x y)))
theorem e13104 [Identities X] [FlexibleAll X] (x y : X) : (b ((L (b x (1:X)) x y)*(b (b x (s y x)) (1:X))) (1:X)) = (L (b x y) x (L (b x (1:X)) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(b (b x (s y x)) (1:X))) (1:X))) (e12895 x y))) (e13103 x y))
theorem e13105 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) x (L (b x (1:X)) x y)) = (b ((b y (1:X))*x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e13087 x y))) (e13104 x y)))
theorem e13106 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(L (b x (1:X)) x y)) (b x y)) = (b ((b y (1:X))*x) (1:X)) :=
  (e12526 (b (x*(L (b x (1:X)) x y)) (b x y)) (L (b x y) x (L (b x (1:X)) x y)) (b ((b y (1:X))*x) (1:X)) (e12918 x y) (e13105 x y))
theorem e13107 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b x (1:X)) y) (b x y)) = (b ((b y (1:X))*x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x y))) (e12906 x y))) (e13106 x y))
theorem e13108 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*y) (1:X)) = ((b y (1:X))*x) :=
  (Eq.symm (e12526 ((b y (1:X))*x) (b (a y (b y (1:X)) x) (b y x)) (b ((b x (1:X))*y) (1:X)) (Eq.symm (e12796 y x)) (e13107 y x)))
theorem e13109 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(b y (1:X))) = (b (y*x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*x) (1:X))) (e12437 y))) (e13108 (b y (1:X)) x)))
theorem e13110 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(b y (1:X))) (1:X)) = (y*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e12437 y))) (e13109 (b y (1:X)) x)))
theorem e13111 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (b (y*x) (1:X))) = (b y (1:X)) :=
  (e117 (b x (1:X)) (b y (1:X)) (b (y*x) (1:X)) (e13109 x y))
theorem e13112 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (b y (1:X))) = (b (s y x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) (b j (1:X)))) (e17 y x))) (e13111 x (s y x)))
theorem e13113 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (1:X)) = (b y (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x (1:X)))) (e12437 y))) (e13112 (b y (1:X)) x)))
theorem e13114 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b y (1:X))) (1:X)) = (s y (b x (1:X))) :=
  (e12731 (s y (b x (1:X))) (b x (b y (1:X))) (e13113 y x))
theorem e13115 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(b y (1:X))) (b z (1:X))) = (b (b z (y*(b x (1:X)))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b z j) (1:X))) (e13110 x y))) (e13114 z (x*(b y (1:X))))))
theorem e13116 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*(b y (1:X)))*(b z (1:X))) (b (z*y) (1:X))) = (R x (b y (1:X)) (b z (1:X))) :=
  (Eq.symm (Eq.trans (e48 x (b y (1:X)) (b z (1:X))) (congrArg (fun j : X => (s ((x*(b y (1:X)))*(b z (1:X))) j)) (e13109 y z))))
theorem e13117 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (x*y) (x*(b (z*(b y (1:X))) (1:X)))) (1:X)) = (R z (b y (1:X)) (b x (1:X))) :=
  (e12526 (b (b (x*y) (x*(b (z*(b y (1:X))) (1:X)))) (1:X)) (s ((z*(b y (1:X)))*(b x (1:X))) (b (x*y) (1:X))) (R z (b y (1:X)) (b x (1:X))) (Eq.symm (e13115 (z*(b y (1:X))) x (x*y))) (e13116 z y x))
theorem e13118 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (x*y) (x*(y*(b z (1:X))))) (1:X)) = (R z (b y (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (x*y) (x*j)) (1:X))) (e13110 z y))) (e13117 x y z))
theorem e13119 [Identities X] [FlexibleAll X] (x y z : X) : (R x (b y (1:X)) (b z (1:X))) = (b (L (b x (1:X)) y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e30 (b x (1:X)) y z)))) (e13118 z y x)))
theorem e13120 [Identities X] [FlexibleAll X] (x y z : X) : (R (b x (1:X)) (b y (1:X)) (b z (1:X))) = (b (L x y z) (1:X)) :=
  (Eq.trans (e13119 (b x (1:X)) y z) (congrArg (fun j : X => (b (L j y z) (1:X))) (e12437 x)))
theorem e13121 [Identities X] [FlexibleAll X] (x y z : X) : (R (b x (1:X)) (b y (1:X)) z) = (b (L x y (b z (1:X))) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (b x (1:X)) (b y (1:X)) j)) (e12437 z))) (e13120 x y (b z (1:X))))
theorem e13122 [Identities X] [FlexibleAll X] (x y z : X) : (b (R (b x (1:X)) (b y (1:X)) z) (1:X)) = (L x y (b z (1:X))) :=
  (e12731 (L x y (b z (1:X))) (R (b x (1:X)) (b y (1:X)) z) (Eq.symm (e13121 x y z)))
theorem e13123 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b y (1:X)) (b z (1:X))) = (b (R (b x (1:X)) y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (b x (1:X)) j z) (1:X))) (e12437 y))) (e13122 x (b y (1:X)) z)))
theorem e13124 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (1:X)) (b y (1:X)) (b z (1:X))) = (b (R x y z) (1:X)) :=
  (Eq.trans (e13123 (b x (1:X)) y z) (congrArg (fun j : X => (b (R j y z) (1:X))) (e12437 x)))
theorem e13125 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (R x y z) (1:X)) (b x (1:X))) = (b (b (R x y z) x) (1:X)) :=
  (Eq.trans (e13112 (R x y z) x) (congrArg (fun j : X => (b j (1:X))) (e6730 x y z)))
theorem e13126 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (1:X)) (b y (1:X)) (b z (1:X))) (b x (1:X))) = (b (b (R x y z) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x (1:X)))) (Eq.symm (e13124 x y z)))) (e13125 x y z))
theorem e13127 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (x*(R (b x (1:X)) (b y (1:X)) (b z (1:X)))) u w) = ((L x u w)*(b (L (L x u w) y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x u w)*j)) (e13120 (L x u w) y z))) (e288 x u w (b y (1:X)) (b z (1:X)))))
theorem e13128 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (x*(R (b x (1:X)) (b y (1:X)) (b z (1:X)))) u w) = (b (L (L x u w) y z) (L x u w)) :=
  (Eq.symm (e12439 (b (L (L x u w) y z) (L x u w)) ((L x u w)*(b (L (L x u w) y z) (1:X))) (L (x*(R (b x (1:X)) (b y (1:X)) (b z (1:X)))) u w) (Eq.symm (e3420 (L x u w) y z)) (e13127 x y z u w)))
theorem e13129 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (L x y z) u w) (L x y z)) = (L (x*(b (L x u w) (1:X))) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) y z)) (e13120 x u w))) (e13128 x u w y z)))
theorem e13130 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (L x y z) u w) (L x y z)) = (L (b (L x u w) x) y z) :=
  (Eq.trans (e13129 x y z u w) (congrArg (fun j : X => (L j y z)) (e3420 x u w)))
theorem e13131 (x y z : X) : (b x y) = ((b z (1:X))*y) → (R z (b z (1:X)) y) = x :=
  fun h1 => (e12494 (R z (b z (1:X)) y) y x (Eq.trans (e414 z y) (Eq.symm h1)))
theorem e13132 (x y z u : X) : (x*(b x (y*z))) = (y*u) → z = u :=
  fun h1 => (e24 y z u (Eq.trans (Eq.symm (e3 x (y*z))) h1))
theorem e13133 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x (1:X)) x y)*z) = ((b y (s y x))*z) :=
  (e20 (L (b x (1:X)) x y) (b y (s y x)) z (e12728 x y))
theorem e13134 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (1:X)) x y) ((b y (s y x))*z)) = z :=
  (Eq.symm (e13132 (L (b x (1:X)) x y) (b y (s y x)) z (b (L (b x (1:X)) x y) ((b y (s y x))*z)) (e13133 x y (b (L (b x (1:X)) x y) ((b y (s y x))*z)))))
theorem e13135 [Identities X] [FlexibleAll X] (x y : X) : (b (L (b x (1:X)) x y) y) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x (1:X)) x y) j)) (e12911 y x))) (e13134 x y (x*y)))
theorem e13136 [Identities X] [FlexibleAll X] (x y : X) : (b (L x (b x (1:X)) y) y) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j (b x (1:X)) y) y)) (e12437 x))) (e13135 (b x (1:X)) y))
theorem e13137 [Identities X] [FlexibleAll X] (x y : X) : (R x (b x (1:X)) y) = (L x (b x (1:X)) y) :=
  (e13131 (L x (b x (1:X)) y) y x (e13136 x y))
theorem e13138 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (x*(R (b x (1:X)) (b y (1:X)) (b z (1:X)))) u w) = ((R x u w)*(b (L (R x u w) y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x u w)*j)) (e13120 (R x u w) y z))) (e1514 x u w (b y (1:X)) (b z (1:X)))))
theorem e13139 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (x*(R (b x (1:X)) (b y (1:X)) (b z (1:X)))) u w) = (b (L (R x u w) y z) (R x u w)) :=
  (Eq.symm (e12439 (b (L (R x u w) y z) (R x u w)) ((R x u w)*(b (L (R x u w) y z) (1:X))) (R (x*(R (b x (1:X)) (b y (1:X)) (b z (1:X)))) u w) (Eq.symm (e3420 (R x u w) y z)) (e13138 x y z u w)))
theorem e13140 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (R x y z) u w) (R x y z)) = (R (x*(b (L x u w) (1:X))) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*j) y z)) (e13120 x u w))) (e13139 x u w y z)))
theorem e13141 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (R x y z) u w) (R x y z)) = (R (b (L x u w) x) y z) :=
  (Eq.trans (e13140 x y z u w) (congrArg (fun j : X => (R j y z)) (e3420 x u w)))
theorem e13142 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (L x (b x (1:X)) y) z u) (R x (b x (1:X)) y)) = (R (b (L x z u) x) (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j z u) (R x (b x (1:X)) y))) (e13137 x y))) (e13141 x (b x (1:X)) y z u))
theorem e13143 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (L x (b x (1:X)) y) z u) (L x (b x (1:X)) y)) = (R (b (L x z u) x) (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (L x (b x (1:X)) y) z u) j)) (e13137 x y))) (e13142 x y z u))
theorem e13144 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (L x y z) x) (b x (1:X)) u) = (L (b (L x y z) x) (b x (1:X)) u) :=
  (Eq.symm (e12526 (L (b (L x y z) x) (b x (1:X)) u) (b (L (L x (b x (1:X)) u) y z) (L x (b x (1:X)) u)) (R (b (L x y z) x) (b x (1:X)) u) (Eq.symm (e13130 x (b x (1:X)) u y z)) (e13143 x u y z)))
theorem e13145 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L (b x (1:X)) (b y (1:X)) (b z (1:X))) (b x (1:X))) (b (b x (1:X)) (1:X)) u) = (R (b (b (R x y z) x) (1:X)) (b (b x (1:X)) (1:X)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b (b x (1:X)) (1:X)) u)) (e13126 x y z))) (e13144 (b x (1:X)) (b y (1:X)) (b z (1:X)) u)))
theorem e13146 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L (b x (1:X)) (b y (1:X)) (b z (1:X))) (b x (1:X))) (b (b x (1:X)) (1:X)) u) = (R (b x (R x y z)) (b (b x (1:X)) (1:X)) u) :=
  (Eq.trans (e13145 x y z u) (congrArg (fun j : X => (R j (b (b x (1:X)) (1:X)) u)) (e12730 x y z)))
theorem e13147 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L (b x (1:X)) (b y (1:X)) (b z (1:X))) (b x (1:X))) (b (b x (1:X)) (1:X)) u) = (R (b x (R x y z)) x u) :=
  (Eq.trans (e13146 x y z u) (congrArg (fun j : X => (R (b x (R x y z)) j u)) (e12437 x)))
theorem e13148 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (b (R x y z) x) (1:X)) (b (b x (1:X)) (1:X)) u) = (R (b x (R x y z)) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (b x (1:X)) (1:X)) u)) (e13126 x y z))) (e13147 x y z u))
theorem e13149 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (R x y z)) (b (b x (1:X)) (1:X)) u) = (R (b x (R x y z)) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (b x (1:X)) (1:X)) u)) (e12730 x y z))) (e13148 x y z u))
theorem e13150 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b x (R x y z)) x u) = (L (b x (R x y z)) x u) :=
  (Eq.symm (e12526 (L (b x (R x y z)) x u) (L (b x (R x y z)) (b (b x (1:X)) (1:X)) u) (R (b x (R x y z)) x u) (Eq.symm (e12691 (b x (R x y z)) x u)) (e13149 x y z u)))
theorem e13151 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (L (b x (R x y z)) x (y*z)) :=
  (e12679 x y z (L (b x (R x y z)) x (y*z)) (e13150 x y z (y*z)))
theorem e13152 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (L (b x (R x y z)) u w) x (y*z)) = (L (a x y z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (Eq.symm (e13151 x y z)))) (e190 (b x (R x y z)) x (y*z) u w)))
theorem e13153 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y z) u x) = (L (b x (R x y z)) x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (y*z))) (e12712 x y z u))) (e13152 x y z u x)))
theorem e13154 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y z) u x) = (a x y z) :=
  (Eq.symm (e12439 (a x y z) (L (b x (R x y z)) x (y*z)) (L (a x y z) u x) (e13151 x y z) (e13153 x y z u)))
theorem e13155 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a x z u)) = (x*(y*(a x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e13154 x z u y))) (e37 x y (a x z u)))
theorem e13156 [Identities X] [FlexibleAll X] (x y z : X) : (x*((y*z)*(a x y z))) = ((x*y)*z) :=
  (Eq.symm (e12610 x y z (x*((y*z)*(a x y z))) (e13155 x (y*z) y z)))
theorem e13157 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*((z*u)*(a u z (K y x)))) = (((K x y)*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((z*u)*j))) (e12608 x y z u))) (e13156 (K x y) z u))
theorem e13158 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(z*(T u (a x z y)))) = (((K x y)*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e12607 z u z y x))) (e13157 x y z u))
theorem e13159 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (a y z u)) z (K y u)) = x :=
  (e230 (K y u) z x (T x (a y z u)) (Eq.symm (e13158 y u z x)))
theorem e13160 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z u)) = (T x (a u y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (K z u))) (e12605 x u y z))) (e13159 (T x (a u y z)) z y u))
theorem e13161 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y z (K x u))) = (L x z (K u y)) :=
  (e12439 (x*(a y z (K x u))) (T x (a y z u)) (L x z (K u y)) (e12602 x y z u) (e13160 x z u y))
theorem e13162 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (L x y (K z u))) = (a u y (K x z)) :=
  (e117 x (a u y (K x z)) (L x y (K z u)) (e13161 x u y z))
theorem e13163 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(a y z (K x u))) = w → (L x z (K u y)) = w :=
  fun h1 => (e12609 x (L x z (K u y)) w (Eq.trans (congrArg (fun j : X => (x*j)) (e13162 x z u y)) h1))
theorem e13164 [Identities X] [FlexibleAll X] (x y : X) : (K x (b y x)) = (K y (b y x)) :=
  (Eq.symm (e12439 (K y (b y x)) (K y x) (K x (b y x)) (e12514 y x) (e12562 x y)))
theorem e13165 [Identities X] (x y z u w : X) : ((x*(L (K y z) u w))*(K z y)) = (x*(a w u (K z y))) :=
  (Eq.trans (e4618 x y z u w y) (congrArg (fun j : X => (x*j)) (e3676 y z u w)))
theorem e13166 [Identities X] (x y z u w : X) : (s (x*(L (K y z) u w)) (K y z)) = (x*(a w u (K z y))) :=
  (e12526 (s (x*(L (K y z) u w)) (K y z)) ((x*(L (K y z) u w))*(K z y)) (x*(a w u (K z y))) (e2795 (x*(L (K y z) u w)) y z) (e13165 x y z u w))
theorem e13167 [Identities X] (x y z u w : X) : (s ((1:X)*(L (K x y) z u)) (K x y)) = w → (a u z (K y x)) = w :=
  fun h1 => (e4773 (a u z (K y x)) w (Eq.trans (Eq.symm (e13166 (1:X) x y z u)) h1))
theorem e13168 [Identities X] (x y z u w : X) : (s (x*(L (K y z) u w)) (K y z)) = (s x (a w u (K y z))) :=
  (e19 (s x (a w u (K y z))) (K y z) (x*(L (K y z) u w)) (e4616 x w u y z))
theorem e13169 [Identities X] (x y z u : X) : (s (1:X) (a x y (K z u))) = (a x y (K u z)) :=
  (Eq.symm (e13167 z u y x (s (1:X) (a x y (K z u))) (e13168 (1:X) z u y x)))
theorem e13170 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (b z u))) = (s (1:X) (a x y (K u z))) :=
  (Eq.symm (Eq.trans (e13169 x y u z) (congrArg (fun j : X => (a x y j)) (Eq.symm (e12514 z u)))))
theorem e13171 [Identities X] (x y z u w : X) : (s (1:X) (a x y (K z u))) = w → (a x y (K u z)) = w :=
  fun h1 => (e13167 z u y x w (Eq.trans (e13168 (1:X) z u y x) h1))
theorem e13172 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b z u))) = w → (a x y (K z u)) = w :=
  fun h1 => (e13171 x y u z w (Eq.trans (Eq.symm (e13170 x y z u)) h1))
theorem e13173 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b u z))) = w → (a x y (K u z)) = w :=
  fun h1 => (e13172 x y u z w (Eq.trans (congrArg (fun j : X => (a x y j)) (Eq.symm (e13164 z u))) h1))
theorem e13174 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z u) z)) = w → (a x y (K u z)) = w :=
  fun h1 => (e13173 x y z u w (Eq.trans (congrArg (fun j : X => (a x y j)) (Eq.symm (e12525 z u z))) h1))
theorem e13175 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b x u))) = w → (a z y (K u x)) = w :=
  fun h1 => (e13174 z y x u w (Eq.trans (e9066 z y (b x u) x) h1))
theorem e13176 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (T u w))) = (T (K (a x y z) u) w) :=
  (Eq.symm (e12439 (T (K (a x y z) u) w) (K (a x y z) (T u w)) (a x y (K z (T u w))) (Eq.symm (e2558 (a x y z) u w)) (e12590 x y z (T u w))))
theorem e13177 [Identities X] (x y z u w : X) : (L x y (K z (K u w))) = x :=
  (e265 (K z (K u w)) y x (e12421 z u w y x))
theorem e13178 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (a y z (K u w))) = x :=
  (Eq.symm (e12526 x (L (T x (a y z (K u w))) z (K y (K u w))) (T x (a y z (K u w))) (Eq.symm (e13159 x y z (K u w))) (e13177 (T x (a y z (K u w))) z y u w)))
theorem e13179 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (a x y (K z u)) w) = (a x y (K z u)) :=
  (e1 w (a x y (K z u)) (e13178 w x y z u))
theorem e13180 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (K (a x y z) u) w) = (a x y (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j w)) (e12590 x y z u))) (e13179 x y z u w))
theorem e13181 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (T u w))) = (a x y (K z u)) :=
  (e12526 (a x y (K z (T u w))) (T (K (a x y z) u) w) (a x y (K z u)) (e13176 x y z u w) (e13180 x y z u w))
theorem e13182 [Identities X] (x y z u : X) : (a (K (x*y) y) z u) = (a y z (K x u)) :=
  (e12526 (a (K (x*y) y) z u) (a (K x y) z u) (a y z (K x u)) (e8055 x y z u) (e9057 x y z u))
theorem e13183 [Identities X] (x y z u : X) : (a x y (K (z*x) u)) = (a x y (K z u)) :=
  (e12526 (a x y (K (z*x) u)) (a (K (z*x) x) y u) (a x y (K z u)) (Eq.symm (e9057 (z*x) x y u)) (e13182 z x y u))
theorem e13184 [Identities X] (x y z u : X) : (a x y (K (s z x) u)) = (a x y (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K j u))) (e17 z x))) (e13183 x y (s z x) u)))
theorem e13185 [Identities X] (x y z u : X) : (a (b x y) z (K x u)) = (a (K x y) z u) :=
  (Eq.symm (e12526 (a (K x y) z u) (a (K x (b x y)) z u) (a (b x y) z (K x u)) (Eq.symm (e8058 x y z u)) (e9057 x (b x y) z u)))
theorem e13186 [Identities X] (x y z u : X) : (a (b x y) z (K x u)) = (a y z (K x u)) :=
  (Eq.symm (e12439 (a y z (K x u)) (a (K x y) z u) (a (b x y) z (K x u)) (Eq.symm (e9057 x y z u)) (e13185 x y z u)))
theorem e13187 [Identities X] (x y z u : X) : (a x y (K (s z x) u)) = (a z y (K (s z x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y (K (s z x) u))) (e97 z x))) (e13186 (s z x) z y u))
theorem e13188 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (T y x) z u)) = (b (L y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e41 y x z u)))) (e12756 x (L y z u)))
theorem e13189 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (b y x) z u)) = (b (L (s x y) z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j z u))) (e12746 x y))) (e13188 x (s x y) z u))
theorem e13190 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (s (b x y) z) z x) (b x y)) = (s (b x y) (b (x*z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x y) j)) (e212 z x y))) (e13189 (b x y) z z x)))
theorem e13191 [Identities X] (x y z u : X) : ((s x y)*(b (L (s x y) z u) y)) = (b (L (s x y) z u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (s x y) z u) j)) (e17 x y))) (e674 (s x y) z u y)))
theorem e13192 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b (L x y z) x) u (L x w v5)) = (b (L x y z) (L x u (L x w v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j y z) (L x u (L x w v5)))) (e13094 x u w v5))) (e13130 x u (L x w v5) y z)))
theorem e13193 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b (L x y z) x) u (L x w v5)) = (b (L x y z) x) :=
  (Eq.trans (e13192 x y z u w v5) (congrArg (fun j : X => (b (L x y z) j)) (e13094 x u w v5)))
theorem e13194 (x y z u : X) : ((x*y)*(L z y x)) = u → (x*(y*z)) = u :=
  fun h1 => (Eq.symm (e12452 (x*y) (x*(y*z)) u (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e30 z y x))) h1)))
theorem e13195 [Identities X] (x y z : X) : ((x*(L (b x y) z x))*z) = (x*(z*(b (x*z) (y*z)))) :=
  (Eq.symm (e13194 x z (b (x*z) (y*z)) ((x*(L (b x y) z x))*z) (e188 x z y z x)))
theorem e13196 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(u*(b ((L x y z)*u) (x*u)))) = (((L x y z)*(b (L x y z) x))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((L x y z)*j)*u)) (e13193 x y z u y z))) (e13195 (L x y z) x u)))
theorem e13197 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(u*(b ((L x y z)*u) (x*u)))) = (x*u) :=
  (Eq.symm (e12439 (x*u) (((L x y z)*(b (L x y z) x))*u) ((L x y z)*(u*(b ((L x y z)*u) (x*u)))) (Eq.symm (e1705 (L x y z) x u)) (e13196 x y z u)))
theorem e13198 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b ((L y z u)*x) (y*x))) = (b (L y z u) (y*x)) :=
  (Eq.symm (e117 (L y z u) (x*(b ((L y z u)*x) (y*x))) (y*x) (e13197 y z u x)))
theorem e13199 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b ((L y z u)*x) (y*x))) = (y*(b (L y z u) x)) :=
  (Eq.symm (e12439 (y*(b (L y z u) x)) (b (L y z u) (y*x)) (x*(b ((L y z u)*x) (y*x))) (Eq.symm (e674 y z u x)) (e13198 x y z u)))
theorem e13200 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*u) (x*u)) = (b u (x*(b (L x y z) u))) :=
  (Eq.symm (e117 u (b ((L x y z)*u) (x*u)) (x*(b (L x y z) u)) (e13199 u x y z)))
theorem e13201 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s y x)*(b (L (s y x) z u) x))) = (b ((L (s y x) z u)*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((L (s y x) z u)*x) j)) (e17 y x))) (e13200 (s y x) z u x)))
theorem e13202 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s y x)*(b (L (s y x) z u) x))) = (b (x*(L (b x y) z u)) y) :=
  (Eq.trans (e13201 x y z u) (congrArg (fun j : X => (b j y)) (e178 y x z u)))
theorem e13203 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(L (b x y) z u)) y) = (b x (b (L (s y x) z u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e13191 y x z u))) (e13202 x y z u)))
theorem e13204 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b (L (s (b y z) x) x y) (b y z))) = (b (x*(b (y*x) z)) (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (b y z))) (e212 x y z))) (e13203 x (b y z) x y)))
theorem e13205 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((x*y)*z)) = ((y*z)*(a x y z)) :=
  (e117 x ((y*z)*(a x y z)) ((x*y)*z) (e13156 x y z))
theorem e13206 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b (y*z) (b x ((x*y)*z))) :=
  (Eq.symm (e117 (y*z) (a x y z) (b x ((x*y)*z)) (Eq.symm (e13205 x y z))))
theorem e13207 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(b (y*x) z)) (b y z)) = (a y x (b (y*x) z)) :=
  (Eq.symm (Eq.trans (e13206 y x (b (y*x) z)) (congrArg (fun j : X => (b (x*(b (y*x) z)) (b y j))) (e3 (y*x) z))))
theorem e13208 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b (L (s (b y z) x) x y) (b y z))) = (a y x (b (y*x) z)) :=
  (e12526 (b x (b (L (s (b y z) x) x y) (b y z))) (b (x*(b (y*x) z)) (b y z)) (a y x (b (y*x) z)) (e13204 x y z) (e13207 x y z))
theorem e13209 [Identities X] [FlexibleAll X] (x y z : X) : (b x (s (b y z) (b (y*x) z))) = (a y x (b (y*x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e13190 y z x))) (e13208 x y z))
theorem e13210 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b (x*y) ((x*y)*z))) = (b y (s (b x ((x*y)*z)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y (s (b x ((x*y)*z)) j))) (e9 (x*y) z))) (e13209 y x ((x*y)*z))))
theorem e13211 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b y (s (b x ((x*y)*z)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e9 (x*y) z))) (e13210 x y z))
theorem e13212 [Identities X] (x y z : X) : (T (s x (T y z)) y) = (b y (x*(K z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e5191 x z y))) (e43 (x*(K z y)) y))
theorem e13213 [Identities X] (x y z : X) : (T (s (x*y) (T z y)) z) = (b z (x*(T y z))) :=
  (Eq.trans (e13212 (x*y) z y) (congrArg (fun j : X => (b z j)) (e2442 x y z)))
theorem e13214 [Identities X] (x y z : X) : (T (b (T x y) z) (K x y)) = (T (s z (T x y)) x) :=
  (e12526 (T (b (T x y) z) (K x y)) (T (T (s z (T x y)) (K x y)) (T x y)) (T (s z (T x y)) x) (Eq.symm (e467 z (T x y) (K x y))) (e10689 (s z (T x y)) x y))
theorem e13215 [Identities X] (x y z u : X) : ((K x y)*(z*(K y x))) = u → (T z (K y x)) = u :=
  fun h1 => (e12505 (K y x) z u (Eq.trans (e2524 y x (z*(K y x))) h1))
theorem e13216 [Identities X] (x y z u : X) : (b (T x y) (z*(K x u))) = ((b (T x y) z)*(K x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*(K x u)))) (e4262 x y (b (T x y) z) u))) (e3411 (T x y) z (K x u)))
theorem e13217 [Identities X] (x y z u : X) : (L x y (K y z)) = u → x = u :=
  fun h1 => (e12492 x y (K y z) u (Eq.trans h1 (Eq.symm (e4101 u y z))))
theorem e13218 [Identities X] (x y z u w : X) : (L x (T y z) (K y u)) = w → x = w :=
  fun h1 => (e13217 x (T y z) (T u z) w (Eq.trans (congrArg (fun j : X => (L x (T y z) j)) (e2600 y z u)) h1))
theorem e13219 [Identities X] (x y z u w : X) : (b ((K x y)*(T x z)) (u*(K x y))) = w → (b (T x z) (T u (K x y))) = w :=
  fun h1 => (e13218 (b (T x z) (T u (K x y))) x z y w (Eq.trans (e513 (T x z) u (K x y)) h1))
theorem e13220 [Identities X] (x y z u : X) : ((K x (T (T y z) z))*(b (T y z) u)) = (b ((K y x)*(T y z)) u) :=
  (Eq.trans (e8214 x (T y z) z u) (congrArg (fun j : X => (b j u)) (e2640 y z x)))
theorem e13221 [Identities X] (x y z u : X) : (b ((K x y)*(T x z)) u) = ((K y x)*(b (T x z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T x z) u))) (e3181 y x z))) (e13220 y x z u)))
theorem e13222 [Identities X] (x y z u : X) : ((K x y)*(b (T y z) (u*(K y x)))) = (b (T y z) (T u (K y x))) :=
  (Eq.symm (e13219 y x z u ((K x y)*(b (T y z) (u*(K y x)))) (e13221 y x z (u*(K y x)))))
theorem e13223 [Identities X] (x y z u : X) : ((K x y)*((b (T y z) u)*(K y x))) = (b (T y z) (T u (K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e13216 y z u x))) (e13222 x y z u))
theorem e13224 [Identities X] (x y z u : X) : (T (b (T x y) z) (K x u)) = (b (T x y) (T z (K x u))) :=
  (e13215 u x (b (T x y) z) (b (T x y) (T z (K x u))) (e13223 u x y z))
theorem e13225 [Identities X] (x y z : X) : (T (x*y) (K y z)) = ((T x (K z y))*y) :=
  (Eq.trans (e2686 x y z) (congrArg (fun j : X => (j*y)) (e2623 x y z)))
theorem e13226 [Identities X] (x y z u : X) : ((T x (K y z))*z) = u → (T (x*z) (K y z)) = u :=
  fun h1 => (e12993 (x*z) z y u (Eq.trans (e13225 x z y) h1))
theorem e13227 [Identities X] (x y z : X) : ((T x y)*(z*(K y x))) = (x*(T z (K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5593 x y z))) (e2560 x y (z*(K y x)))))
theorem e13228 [Identities X] (x y z : X) : ((T x y)*(z*(K y x))) = (T (x*z) (K x y)) :=
  (Eq.symm (e12439 (T (x*z) (K x y)) (x*(T z (K x y))) ((T x y)*(z*(K y x))) (e2579 x z y) (e13227 x y z)))
theorem e13229 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (1:X)) y) = (b (T x y) (1:X)) :=
  (Eq.symm (e12439 (b (T x y) (1:X)) (b x (K y x)) (T (b x (1:X)) y) (e2949 x y) (e12955 x y)))
theorem e13230 [Identities X] [FlexibleAll X] (x y : X) : (x*(s (b y x) x)) = (s x y) :=
  (e12463 (x*(s (b y x) x)) x (b y x) (s x y) (e12465 x (b y x)) (e12746 x y))
theorem e13231 [Identities X] [FlexibleAll X] (x y : X) : (s x (s x y)) = (x*(s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(s j x))) (e97 x y))) (e13230 x (s x y))))
theorem e13232 [FlexibleAll X] (x y : X) : (s (x*y) x) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e12457 x (s y x)))) (e1577 x y x))
theorem e13233 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y (1:X))) = (y*(s x y)) :=
  (Eq.symm (e12439 (y*(s x y)) (s (y*x) y) (T x (b y (1:X))) (Eq.symm (e13232 y x)) (e12481 x y)))
theorem e13234 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y (1:X))) = (s y (s y x)) :=
  (Eq.symm (e12439 (s y (s y x)) (y*(s x y)) (T x (b y (1:X))) (e13231 y x) (e13233 x y)))
theorem e13235 [Identities X] [FlexibleAll X] (x y z : X) : (T ((K x y)*(s x z)) x) = ((K x y)*(b z x)) :=
  (Eq.trans (e2887 x y (s x z)) (congrArg (fun j : X => ((K x y)*j)) (e12746 x z)))
theorem e13236 [Identities X] [FlexibleAll X] (x y z : X) : (T (s (T x y) z) x) = ((K x y)*(b z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e12541 x y z))) (e13235 x y z))
theorem e13237 [Identities X] [FlexibleAll X] (x y z : X) : (x*(T (s (T x y) z) x)) = ((T x y)*(b z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e13236 x y z)))) (e2560 x y (b z x)))
theorem e13238 [Identities X] [FlexibleAll X] (x y z : X) : ((s (T x y) z)*x) = ((T x y)*(b z x)) :=
  (e12580 x (s (T x y) z) ((T x y)*(b z x)) (e13237 x y z))
theorem e13239 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(b (s (T x y) z) x)) = ((T z (b (T x y) (1:X)))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e13234 z (T x y))))) (e13238 x y (s (T x y) z))))
theorem e13240 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(b (s (T x y) z) x)) = ((T z (T (b x (1:X)) y))*x) :=
  (Eq.trans (e13239 x y z) (congrArg (fun j : X => ((T z j)*x)) (Eq.symm (e13229 x y))))
theorem e13241 [Identities X] [FlexibleAll X] (x y z : X) : ((T x (T (b y (1:X)) z))*y) = ((T y z)*(x*(K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T y z)*j)) (e12938 y z x))) (e13240 y z x)))
theorem e13242 [Identities X] [FlexibleAll X] (x y z : X) : ((T x (T (b y (1:X)) z))*y) = (T (y*x) (K y z)) :=
  (Eq.symm (e12439 (T (y*x) (K y z)) ((T y z)*(x*(K z y))) ((T x (T (b y (1:X)) z))*y) (Eq.symm (e13228 y z x)) (e13241 x y z)))
theorem e13243 [Identities X] [FlexibleAll X] (x y : X) : ((T x (b y (1:X)))*y) = (y*x) :=
  (e12802 (y*x) y (T x (b y (1:X))) (Eq.symm (e12481 x y)))
theorem e13244 [Identities X] [FlexibleAll X] (x y z : X) : (((T x (b (T y z) (1:X)))*y)*z) = (((T y z)*x)*(T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T z y))) (e13243 x (T y z)))) (e2752 (T x (b (T y z) (1:X))) y z)))
theorem e13245 [Identities X] [FlexibleAll X] (x y z : X) : (((T x (T (b y (1:X)) z))*y)*z) = (((T y z)*x)*(T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x j)*y)*z)) (Eq.symm (e13229 y z)))) (e13244 x y z))
theorem e13246 [Identities X] [FlexibleAll X] (x y z : X) : ((T (x*y) (K x z))*z) = (((T x z)*y)*(T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e13242 y x z))) (e13245 y x z))
theorem e13247 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (K x z)) = (((T x z)*y)*(T z x)) :=
  (e13226 (x*y) x z (((T x z)*y)*(T z x)) (e13246 x y z))
theorem e13248 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b y (s y z)) y) = (L x (b y (b z y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j y)) (e13024 z y))) (e7228 x (b z y) y))
theorem e13249 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (s x y)) z) (b x (b y x)) x) = (b (s x y) (x*z)) :=
  (Eq.symm (e12526 (b (s x y) (x*z)) (L (b (b x (s x y)) z) (b x (s x y)) x) (L (b (b x (s x y)) z) (b x (b y x)) x) (Eq.symm (e215 x (s x y) z)) (e13248 (b (b x (s x y)) z) x y)))
theorem e13250 [Identities X] [FlexibleAll X] (x y : X) : (x*(L (b y (1:X)) y x)) = (s x y) :=
  (e12642 x (s x y) (L (b y (1:X)) y x) (Eq.symm (e12728 y x)))
theorem e13251 [Identities X] [FlexibleAll X] (x y z : X) : (b (s x y) (b z ((z*x)*(L (b y (1:X)) y x)))) = (a z x (L (b y (1:X)) y x)) :=
  (Eq.symm (Eq.trans (e13206 z x (L (b y (1:X)) y x)) (congrArg (fun j : X => (b j (b z ((z*x)*(L (b y (1:X)) y x))))) (e13250 x y))))
theorem e13252 (x y z u : X) : (b x y) = z → (b x u) = z → y = u :=
  fun h k => canB₁ (h.trans k.symm)
theorem e13253 [Identities X] (x y z u : X) : ((b (x*y) x)*(R (b (b (x*y) x) (1:X)) z u)) = (b (x*y) (x*(R y z u))) :=
  (Eq.trans (e7311 (x*y) x z u) (congrArg (fun j : X => (b (x*y) (x*(R j z u)))) (e9 x y)))
theorem e13254 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s x y))*(R (b (b (x*y) x) (1:X)) z u)) = (b (x*y) (x*(R y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (b (x*y) x) (1:X)) z u))) (e12760 x y))) (e13253 x y z u))
theorem e13255 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s x y))*(R (b (b x (s x y)) (1:X)) z u)) = (b (x*y) (x*(R y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s x y))*(R (b j (1:X)) z u))) (e12760 x y))) (e13254 x y z u))
theorem e13256 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s x y)*(R (b (s x y) x) z u))) = (b (x*y) (x*(R y z u))) :=
  (e12526 (b x ((s x y)*(R (b (s x y) x) z u))) ((b x (s x y))*(R (b (b x (s x y)) (1:X)) z u)) (b (x*y) (x*(R y z u))) (Eq.symm (e7311 x (s x y) z u)) (e13255 x y z u))
theorem e13257 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (x*(R y z u))) = (b x ((s x y)*(R y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((s x y)*(R j z u)))) (e97 x y))) (e13256 x y z u)))
theorem e13258 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b ((y*z)*x) ((y*z)*(R x y z))) :=
  (Eq.symm (e12439 (b ((y*z)*x) ((y*z)*(R x y z))) (L (b x (R x y z)) x (y*z)) (a x y z) (Eq.symm (e209 x (R x y z) (y*z))) (e13151 x y z)))
theorem e13259 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b (y*z) ((s (y*z) x)*(R x y z))) :=
  (Eq.symm (e12439 (b (y*z) ((s (y*z) x)*(R x y z))) (b ((y*z)*x) ((y*z)*(R x y z))) (a x y z) (Eq.symm (e13257 (y*z) x y z)) (e13258 x y z)))
theorem e13260 [Identities X] [FlexibleAll X] (x y z : X) : ((s (x*y) z)*(R z x y)) = (b z ((z*x)*y)) :=
  (e13252 (x*y) ((s (x*y) z)*(R z x y)) (a z x y) (b z ((z*x)*y)) (Eq.symm (e13259 z x y)) (Eq.symm (e13206 z x y)))
theorem e13261 [Identities X] [FlexibleAll X] (x y z : X) : ((s (s x y) z)*(R z x (L (b y (1:X)) y x))) = (b z ((z*x)*(L (b y (1:X)) y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s j z)*(R z x (L (b y (1:X)) y x)))) (e13250 x y))) (e13260 x (L (b y (1:X)) y x) z))
theorem e13262 [Identities X] [FlexibleAll X] (x y z : X) : (((s (s x y) z)*z)*(R z x (L (b y (1:X)) y x))) = ((b z ((z*x)*(L (b y (1:X)) y x)))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e13261 x y z))) (e926 (s (s x y) z) z x (L (b y (1:X)) y x))))
theorem e13263 [Identities X] [FlexibleAll X] (x y z : X) : (((s (s x y) z)*z)*(R z x (L (b y (1:X)) y x))) = (T ((z*x)*(L (b y (1:X)) y x)) z) :=
  (Eq.symm (e12439 (T ((z*x)*(L (b y (1:X)) y x)) z) ((b z ((z*x)*(L (b y (1:X)) y x)))*z) (((s (s x y) z)*z)*(R z x (L (b y (1:X)) y x))) (e12473 ((z*x)*(L (b y (1:X)) y x)) z) (e13262 x y z)))
theorem e13264 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(L (b z (1:X)) z y)) x) = ((s y z)*(R x y (L (b z (1:X)) z y))) :=
  (Eq.symm (e12650 (s y z) x (R x y (L (b z (1:X)) z y)) (T ((x*y)*(L (b z (1:X)) z y)) x) (e13263 y z x)))
theorem e13265 [Identities X] [FlexibleAll X] (x y z : X) : (b (s x y) ((s (s x y) z)*(R z x (L (b y (1:X)) y x)))) = (b ((s x y)*z) (T ((z*x)*(L (b y (1:X)) y x)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x y)*z) j)) (Eq.symm (e13264 z x y)))) (e13257 (s x y) z x (L (b y (1:X)) y x))))
theorem e13266 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x y)*z) (T ((z*x)*(L (b y (1:X)) y x)) z)) = (b (s x y) (b z ((z*x)*(L (b y (1:X)) y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e13261 x y z))) (e13265 x y z)))
theorem e13267 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x y)*z) (T ((z*x)*(L (b y (1:X)) y x)) z)) = (a z x (L (b y (1:X)) y x)) :=
  (Eq.symm (e12439 (a z x (L (b y (1:X)) y x)) (b (s x y) (b z ((z*x)*(L (b y (1:X)) y x)))) (b ((s x y)*z) (T ((z*x)*(L (b y (1:X)) y x)) z)) (Eq.symm (e13251 x y z)) (e13266 x y z)))
theorem e13268 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x (b x (s x y)))*z) (T ((z*x)*(L (b (b x (s x y)) (1:X)) (b x (b y x)) x)) z)) = (a z x (L (b (b x (s x y)) (1:X)) (b x (s x y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x (b x (s x y)))*z) (T ((z*x)*j) z))) (e13248 (b (b x (s x y)) (1:X)) x y))) (e13267 x (b x (s x y)) z))
theorem e13269 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*(b (s x y) x))*z) (T ((z*x)*(L (b (b x (s x y)) (1:X)) (b x (b y x)) x)) z)) = (a z x (L (b (b x (s x y)) (1:X)) (b x (s x y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*z) (T ((z*x)*(L (b (b x (s x y)) (1:X)) (b x (b y x)) x)) z))) (e12762 x (s x y)))) (e13268 x y z))
theorem e13270 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) (T ((z*x)*(L (b (b x (s x y)) (1:X)) (b x (b y x)) x)) z)) = (a z x (L (b (b x (s x y)) (1:X)) (b x (s x y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*j)*z) (T ((z*x)*(L (b (b x (s x y)) (1:X)) (b x (b y x)) x)) z))) (e97 x y))) (e13269 x y z))
theorem e13271 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (L (b (b y (s y z)) (1:X)) (b y (s y z)) y)) = (b ((y*z)*x) (T ((x*y)*(b (s y z) (y*(1:X)))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((y*z)*x) (T ((x*y)*j) x))) (e13249 y z (1:X)))) (e13270 y z x)))
theorem e13272 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (L (b (b y (s y z)) (1:X)) (b y (s y z)) y)) = (b ((y*z)*x) (T ((x*y)*(b (s y z) y)) x)) :=
  (Eq.trans (e13271 x y z) (congrArg (fun j : X => (b ((y*z)*x) (T ((x*y)*(b (s y z) j)) x))) (e11 y)))
theorem e13273 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (L (b (b y (s y z)) (1:X)) (b y (s y z)) y)) = (b ((y*z)*x) (T ((x*y)*z) x)) :=
  (Eq.trans (e13272 x y z) (congrArg (fun j : X => (b ((y*z)*x) (T ((x*y)*j) x))) (e97 y z)))
theorem e13274 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b (s y z) y)) = (b ((y*z)*x) (T ((x*y)*z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e164 y (s y z)))) (e13273 x y z))
theorem e13275 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b ((y*z)*x) (T ((x*y)*z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e97 y z))) (e13274 x y z))
theorem e13276 [Identities X] [FlexibleAll X] (x y z : X) : (s (T ((x*y)*z) x) (a x y z)) = ((y*z)*x) :=
  (e12495 ((y*z)*x) (T ((x*y)*z) x) (a x y z) (Eq.symm (e13275 x y z)))
theorem e13277 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*y)*z) (T ((z*x)*y) z)) = u → (a z x y) = u :=
  fun h1 => (e13049 (T ((z*x)*y) z) (a z x y) u (Eq.trans (congrArg (fun j : X => (b j (T ((z*x)*y) z))) (e13276 z x y)) h1))
theorem e13278 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) (T (((T z y)*x)*(T y z)) (T z y))) = (a (T z y) x (T y z)) :=
  (Eq.symm (Eq.trans (e13275 (T z y) x (T y z)) (congrArg (fun j : X => (b j (T (((T z y)*x)*(T y z)) (T z y)))) (e2752 x y z))))
theorem e13279 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) (T (T ((z*x)*y) (K z y)) (T z y))) = (a (T z y) x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) (T j (T z y)))) (Eq.symm (e13247 z x y)))) (e13278 x y z))
theorem e13280 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) (T ((z*x)*y) z)) = (a (T z y) x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) j)) (e10689 ((z*x)*y) z y))) (e13279 x y z))
theorem e13281 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) z (T y x)) = (a x z y) :=
  (Eq.symm (e13277 z y x (a (T x y) z (T y x)) (e13280 z y x)))
theorem e13282 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b y (s (b (T x z) (((T x z)*y)*(T z x))) (T z x))) :=
  (Eq.symm (e12526 (b y (s (b (T x z) (((T x z)*y)*(T z x))) (T z x))) (a (T x z) y (T z x)) (a x y z) (Eq.symm (e13211 (T x z) y (T z x))) (e13281 x z y)))
theorem e13283 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b y (s (b (T x z) (T ((x*y)*z) (K x z))) (T z x))) :=
  (Eq.trans (e13282 x y z) (congrArg (fun j : X => (b y (s (b (T x z) j) (T z x)))) (Eq.symm (e13247 x y z))))
theorem e13284 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b y (s (T (b (T x z) ((x*y)*z)) (K x z)) (T z x))) :=
  (Eq.trans (e13283 x y z) (congrArg (fun j : X => (b y (s j (T z x)))) (Eq.symm (e13224 x z ((x*y)*z) z))))
theorem e13285 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b y (s (T (s ((x*y)*z) (T x z)) x) (T z x))) :=
  (Eq.trans (e13284 x y z) (congrArg (fun j : X => (b y (s j (T z x)))) (e13214 x z ((x*y)*z))))
theorem e13286 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b y (s (b x ((x*y)*(T z x))) (T z x))) :=
  (Eq.trans (e13285 x y z) (congrArg (fun j : X => (b y (s j (T z x)))) (e13213 (x*y) z x)))
theorem e13287 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (T z x)) = (a x y z) :=
  (e12439 (a x y (T z x)) (b y (s (b x ((x*y)*(T z x))) (T z x))) (a x y z) (e13211 x y (T z x)) (e13286 x y z))
theorem e13288 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (s x z) u)) = (a x y (K (b z x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2519 x z u))) (e13287 x y (K (s x z) u))))
theorem e13289 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (b z x) u)) = (a z y (K (s x z) u)) :=
  (Eq.symm (e12526 (a z y (K (s x z) u)) (a x y (K (s x z) u)) (a x y (K (b z x) u)) (e13187 z y x u) (e13288 x y z u)))
theorem e13290 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (b z x) u)) = (a z y (K x u)) :=
  (Eq.symm (e12439 (a z y (K x u)) (a z y (K (s x z) u)) (a x y (K (b z x) u)) (Eq.symm (e13184 z y x u)) (e13289 x y z u)))
theorem e13291 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (b z (1:X)) u)) = (a x y (K (b z x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12532 z x u))) (e13183 x y (b z (1:X)) u)))
theorem e13292 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z u) u)) = w → (a x y (K u z)) = w :=
  fun h1 => (e13172 x y u z w (Eq.trans (congrArg (fun j : X => (a x y j)) (Eq.symm (e12525 z u u))) h1))
theorem e13293 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z (1:X)) u)) = w → (a x y (K u z)) = w :=
  fun h1 => (e13292 x y z u w (Eq.trans (Eq.symm (e9674 x y z u)) h1))
theorem e13294 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z x) u)) = w → (a x y (K u z)) = w :=
  fun h1 => (e13293 x y z u w (Eq.trans (e13291 x y z u) h1))
theorem e13295 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z u)) = w → (a z y (K u x)) = w :=
  fun h1 => (e13294 z y x u w (Eq.trans (e13290 z y x u) h1))
theorem e13296 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (T u w))) = v5 → (a z y (K u x)) = v5 :=
  fun h1 => (e13295 x y z u v5 (Eq.trans (Eq.symm (e13181 x y z u w)) h1))
theorem e13297 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (T u w))) = (a z y (K u x)) :=
  (Eq.symm (e12439 (a z y (K u x)) (a x y (K z u)) (a x y (K z (T u w))) (e9066 z y u x) (e13181 x y z u w)))
theorem e13298 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (b x u))) = (a z y (K u x)) :=
  (Eq.symm (e13174 z y x u (a x y (K z (b x u))) (e9066 z y (b x u) x)))
theorem e13299 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b x u))) = w → (a x y (K z u)) = w :=
  fun h1 => (e13294 x y u z w (Eq.trans (congrArg (fun j : X => (a x y j)) (e12525 u x z)) h1))
theorem e13300 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z u)) = w → (a u y (K x z)) = w :=
  fun h1 => (e13299 u y x z w (Eq.trans (e13298 u y x z) h1))
theorem e13301 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (T u w))) = v5 → (a x y (K z u)) = v5 :=
  fun h1 => (e13300 z y u x v5 (Eq.trans (Eq.symm (e13297 x y z u w)) h1))
theorem e13302 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (T x y) z (K u w)) = v5 → (a u z (K w x)) = v5 :=
  fun h1 => (e13301 u z w x y v5 (Eq.trans (e9066 u z w (T x y)) h1))
theorem e13303 [Identities X] (x y z u : X) : (a x (y*z) (K z u)) = (a u y (K x z)) :=
  (Eq.symm (e12439 (a u y (K x z)) (a u (y*z) (K x z)) (a x (y*z) (K z u)) (Eq.symm (e7499 u y z x)) (e9066 x (y*z) z u)))
theorem e13304 [Identities X] (x y z u : X) : (a x y (K (b z y) u)) = (a u z (K x (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K (b z y) u))) (e3 z y))) (e13303 x z (b z y) u))
theorem e13305 [Identities X] (x y z u w v5 : X) : (a (T (T x y) (z*x)) u (K w (b u v5))) = (a w v5 (K (b u v5) (T (T x z) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a w v5 j)) (e4272 (b u v5) x y z))) (e13304 w v5 u (T (T x y) (z*x)))))
theorem e13306 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (T (T x y) (z*x)) u (K w (b u v5))) = (a (b u v5) v5 (K (T x z) w)) :=
  (e12526 (a (T (T x y) (z*x)) u (K w (b u v5))) (a w v5 (K (b u v5) (T (T x z) y))) (a (b u v5) v5 (K (T x z) w)) (e13305 x y z u w v5) (e13297 w v5 (b u v5) (T x z) y))
theorem e13307 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (T (T x y) (z*x)) u (K w (b u v5))) = (a (b u v5) v5 (K x (T w z))) :=
  (Eq.trans (e13306 x y z u w v5) (congrArg (fun j : X => (a (b u v5) v5 j)) (e2562 x z w)))
theorem e13308 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (T (T x y) (z*x)) u (K w (b u v5))) = (a x v5 (K w (b u v5))) :=
  (Eq.symm (e12439 (a x v5 (K w (b u v5))) (a (b u v5) v5 (K x (T w z))) (a (T (T x y) (z*x)) u (K w (b u v5))) (Eq.symm (e13297 (b u v5) v5 x w z)) (e13307 x y z u w v5)))
theorem e13309 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b y z) (T u w))) = (a u z (K x (b y z))) :=
  (e13302 (T u w) ((1:X)*u) y x (b y z) (a u z (K x (b y z))) (e13308 u w (1:X) y x z))
theorem e13310 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x y) x (K z u)) = (a z y (K u (b x y))) :=
  (e13296 u x (b x y) z (1:X) (a z y (K u (b x y))) (e13309 u x y z (1:X)))
theorem e13311 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z u)) = (K x (a u y z)) :=
  (Eq.symm (e12439 (K x (a u y z)) (a u y (K x z)) (a x y (K z u)) (Eq.symm (e12601 u y x z)) (e9066 x y z u)))

end AimBound.Cert
