import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq009

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:11852. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e5678 [Identities X] (x y z u w : X) : ((K x y)*(b y (R (T y x) z (R y u w)))) = (b y (R y z (R (T y x) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(b y j))) (e5605 y x z u w))) (e5677 x y z x u w))
theorem e5679 [Identities X] (x y z u w : X) : ((K x y)*((K y x)*(a y z (R y u w)))) = (b y (R y z (R (T y x) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5581 y x z u w))) (e5678 x y z u w))
theorem e5680 [Identities X] (x y z u w : X) : (b x (R x y (R (T x z) u w))) = (a x y (R x u w)) :=
  (Eq.trans (Eq.symm (e5679 z x y u w)) (e2615 z x (a x y (R x u w))))
theorem e5681 [Identities X] (x y z u w v5 : X) : (b (T x y) (R (T x y) z (R (T x u) w v5))) = (b x (R x z (R (T x u) w v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5677 y x z u w v5)) (e2842 y x (R (T x y) z (R (T x u) w v5)))))
theorem e5682 [Identities X] (x y z u w : X) : (a (T x y) z (R (T x y) u w)) = (b x (R x z (R (T x y) u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5681 x y z y u w)) (e5563 (T x y) z u w)))
theorem e5683 [Identities X] (x y z u w : X) : (a (T x y) z (R (T x y) u w)) = (a x z (R x u w)) :=
  (Eq.trans (e5682 x y z u w) (e5680 x z y u w))
theorem e5684 [Identities X] (x y z u : X) : (K (x*(K y (T z u))) z) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) z)) (e2562 y u z))) (e2747 x (T y u) z))
theorem e5685 [Identities X] (x y z u : X) : (K ((T x (T y z))*u) y) = (K (x*u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e2695 x u (T y z)))) (e5684 (x*u) (b (b (x*u) u) (1:X)) y z))
theorem e5686 [Identities X] (x y z u w : X) : (T (x*(K (y*(R x z u)) x)) (T y (T x w))) = (R x (T y (T x w)) (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (T y (T x w)))) (e5685 y x w (R x z u)))) (e5554 x (T y (T x w)) z u))
theorem e5687 [Identities X] (x y z u : X) : (T (T (T x y) z) u) = (T (T (T x u) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e63 x y u))) (e63 (T x y) u z)))
theorem e5688 [Identities X] (x y z u : X) : (T (T (T x y) z) (K x u)) = (T (T x y) z) :=
  (Eq.trans (e5687 x y z (K x u)) (congrArg (fun j : X => (T (T j y) z)) (e2566 x u)))
theorem e5689 [Identities X] (x y z u : X) : (T (K x y) (T (T x z) u)) = (K x y) :=
  (e1 (T (T x z) u) (K x y) (e5688 x z u y))
theorem e5690 [Identities X] (x y z u : X) : (K x (T y (T (T x z) u))) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2558 x y (T (T x z) u)))) (e5689 x y z u))
theorem e5691 [Identities X] (x y z u : X) : (T x (T y (T (T x z) u))) = ((K x y)*x) :=
  (Eq.trans (e2563 x (T y (T (T x z) u))) (congrArg (fun j : X => (j*x)) (e5690 x y z u)))
theorem e5692 [Identities X] (x y z u : X) : (T x (T y (T (T x z) u))) = (T x y) :=
  (Eq.symm (Eq.trans (e2563 x y) (Eq.symm (e5691 x y z u))))
theorem e5693 [Identities X] (x y z u : X) : (T (x*(K y x)) (T z (T x u))) = (T (x*(K y x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(K y x)) (T z (T j u)))) (e2592 x y))) (e5692 (x*(K y x)) z y u))
theorem e5694 [Identities X] (x y z u w : X) : (T (x*(K (y*(R x z u)) x)) y) = (R x (T y (T x w)) (R x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5686 x y z u w)) (e5693 x (y*(R x z u)) y w)))
theorem e5695 [Identities X] (x y z u w : X) : (R x (T y (T x z)) (R x u w)) = (R x y (R x u w)) :=
  (Eq.trans (Eq.symm (e5694 x y u w z)) (e5554 x y u w))
theorem e5696 [Identities X] (x y z u w : X) : (R (T x y) (T z x) (R (T x y) u w)) = (R (T x y) z (R (T x y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T x y) j (R (T x y) u w))) (e4928 z x y))) (e5695 (T x y) z y u w))
theorem e5697 [Identities X] (x y z u w : X) : (b (T x y) (R (T x y) (T z x) (R (T x y) u w))) = (a (T x y) z (R (T x y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (Eq.symm (e5696 x y z u w)))) (e5563 (T x y) z u w))
theorem e5698 [Identities X] (x y z u w : X) : (a (T x y) (T z x) (R (T x y) u w)) = (a (T x y) z (R (T x y) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5697 x y z u w)) (e5563 (T x y) (T z x) u w)))
theorem e5699 [Identities X] (x y z u : X) : ((R (R x y x) z u)*(y*x)) = ((y*x)*(R (T x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*(R j z u))) (e136 x y))) (e56 (y*x) (R x y x) z u)))
theorem e5700 [Identities X] (x y z u : X) : ((x*y)*(R (T y x) z u)) = (((R y z u)*x)*y) :=
  (Eq.trans (Eq.symm (e5699 y x z u)) (e921 y x y z u))
theorem e5701 [Identities X] (x y z u : X) : (x*((R x y z)*(T u x))) = ((R x y z)*(u*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e23 x u))) (e766 x y z (T u x))))
theorem e5702 [Identities X] (x y z u : X) : (b (x*((R x y z)*(T u x))) ((u*x)*(R (T x u) y z))) = (a x (T u x) (R (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) ((u*x)*(R (T x u) y z)))) (e2311 u x y z))) (e3394 x u (R (T x u) y z)))
theorem e5703 [Identities X] (x y z u : X) : (b ((R x y z)*(u*x)) ((u*x)*(R (T x u) y z))) = (a x (T u x) (R (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((u*x)*(R (T x u) y z)))) (e5701 x y z u))) (e5702 x y z u))
theorem e5704 [Identities X] (x y z u : X) : (b ((R x y z)*(u*x)) (((R x y z)*u)*x)) = (a x (T u x) (R (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((R x y z)*(u*x)) j)) (e5700 u x y z))) (e5703 x y z u))
theorem e5705 [Identities X] (x y z u : X) : (a x (T y x) (R (T x y) z u)) = (a (R x z u) y x) :=
  (Eq.symm (Eq.trans (e267 (R x z u) y x) (e5704 x z u y)))
theorem e5706 [Identities X] (x y z : X) : (b ((T x y)*((T y x)*z)) ((x*y)*z)) = (a (T x y) (T y x) z) :=
  (Eq.symm (Eq.trans (e267 (T x y) (T y x) z) (congrArg (fun j : X => (b ((T x y)*((T y x)*z)) (j*z))) (e1743 x y))))
theorem e5707 [Identities X] (x y z : X) : (b (x*(y*z)) ((x*y)*z)) = (a (T x y) (T y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*y)*z))) (e4900 x y z))) (e5706 x y z))
theorem e5708 [Identities X] (x y z : X) : (a (T x y) (T y x) z) = (a x y z) :=
  (Eq.symm (Eq.trans (e267 x y z) (e5707 x y z)))
theorem e5709 [Identities X] (x y z u : X) : (a (T x (T y x)) (T (T y x) x) (R (T x y) z u)) = (a (R x z u) y x) :=
  (Eq.trans (e5708 x (T y x) (R (T x y) z u)) (e5705 x y z u))
theorem e5710 [Identities X] (x y z u : X) : (a (T x y) (T (T y x) x) (R (T x y) z u)) = (a (R x z u) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (T (T y x) x) (R (T x y) z u))) (e1744 x y))) (e5709 x y z u))
theorem e5711 [Identities X] (x y z u : X) : (a (T x y) (T y x) (R (T x y) z u)) = (a (R x z u) y x) :=
  (Eq.trans (Eq.symm (e5698 x y (T y x) z u)) (e5710 x y z u))
theorem e5712 [Identities X] (x y z u : X) : (a x y (R (T x y) z u)) = (a (R x z u) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5711 x y z u)) (e5708 x y (R (T x y) z u))))
theorem e5713 [Identities X] (x y z : X) : (((K x (b x (1:X)))*y)*z) = ((K x (b x (1:X)))*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (b x (1:X)))*y)*j)) (e1571 z y x))) (e37 (K x (b x (1:X))) y z))
theorem e5714 [Identities X] (x y z : X) : (R (K x (b x (1:X))) y z) = (K x (b x (1:X))) :=
  (e830 (K x (b x (1:X))) y z (K x (b x (1:X))) (e5713 x y z))
theorem e5715 [Identities X] (x y z : X) : (x*(b (R x y z) (1:X))) = (b (R x y z) x) :=
  (e2 (R x y z) (b (R x y z) x) (x*((R x y z)*(b (R x y z) (1:X)))) (x*(b (R x y z) (1:X))) (e36 (R x y z) x (R x y z)) (e766 x y z (b (R x y z) (1:X))))
theorem e5716 [Identities X] (x y z : X) : (L (b (R x y z) (1:X)) x (s (1:X) x)) = ((s (1:X) x)*(b (R x y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e5715 x y z))) (e31 x (b (R x y z) (1:X)))))
theorem e5717 [Identities X] (x y z : X) : ((R x y z)*(L (b (R x y z) (1:X)) x (s (1:X) x))) = (R (x*(T (s (1:X) x) (1:X))) y z) :=
  (Eq.trans (e1431 x y z x (s (1:X) x)) (congrArg (fun j : X => (R (x*j) y z)) (e1017 x (1:X))))
theorem e5718 [Identities X] (x y z : X) : ((R x y z)*((s (1:X) x)*(b (R x y z) x))) = (R (x*(T (s (1:X) x) (1:X))) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e5716 x y z))) (e5717 x y z))
theorem e5719 [Identities X] (x y z : X) : ((R x y z)*((s (1:X) x)*(b (R x y z) x))) = (R (x*(s (1:X) x)) y z) :=
  (Eq.trans (e5718 x y z) (congrArg (fun j : X => (R (x*j) y z)) (e525 (s (1:X) x))))
theorem e5720 [Identities X] (x y z : X) : ((R x y z)*((s (1:X) x)*(b (R x y z) x))) = (R (K x (b x (1:X))) y z) :=
  (Eq.trans (e5719 x y z) (congrArg (fun j : X => (R j y z)) (Eq.symm (e166 x))))
theorem e5721 [Identities X] (x y z : X) : ((R x y z)*((s (1:X) x)*(b (R x y z) x))) = (K x (b x (1:X))) :=
  (Eq.trans (e5720 x y z) (e5714 x y z))
theorem e5722 [Identities X] (x y z : X) : (K (R x y z) (b x (1:X))) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (e3991 x (b x (1:X)) y z)) (e5714 x (x*y) z))
theorem e5723 [Identities X] (x : X) : (b (K (b x (1:X)) x) (1:X)) = (x*(s (1:X) x)) :=
  (Eq.trans (e1529 x) (e166 x))
theorem e5724 [Identities X] (x y z : X) : ((R x y z)*(s (1:X) (R x y z))) = (b (K (b x (1:X)) (R x y z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e1526 x y z))) (e5723 (R x y z))))
theorem e5725 [Identities X] (x y z : X) : ((R x y z)*(s (1:X) (R x y z))) = (K (R x y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5724 x y z))) (e1282 x y z))
theorem e5726 [Identities X] (x y z : X) : ((R x y z)*(s (1:X) (R x y z))) = (K x (b x (1:X))) :=
  (Eq.trans (e5725 x y z) (e5722 x y z))
theorem e5727 [Identities X] (x y z : X) : ((s (1:X) x)*(b (R x y z) x)) = (s (1:X) (R x y z)) :=
  (Eq.symm (e2 (R x y z) ((s (1:X) x)*(b (R x y z) x)) (K x (b x (1:X))) (s (1:X) (R x y z)) (e5721 x y z) (e5726 x y z)))
theorem e5728 [Identities X] (x y z : X) : (b (s (1:X) x) (s (1:X) (R x y z))) = (b (R x y z) x) :=
  (e117 (s (1:X) x) (b (R x y z) x) (s (1:X) (R x y z)) (e5727 x y z))
theorem e5729 [Identities X] (x y : X) : ((b (b x (1:X)) y)*(K (b x (1:X)) x)) = (b (s (1:X) x) y) :=
  (e1455 x (b (s (1:X) x) y) (b (b x (1:X)) y) (e1984 x y))
theorem e5730 [Identities X] (x y z : X) : (K (b (R x y z) (1:X)) (R x y z)) = (K (b x (1:X)) x) :=
  (Eq.trans (e1526 x y z) (e4781 x y z))
theorem e5731 [Identities X] (x y : X) : ((b x (s (1:X) y))*(K (b y (1:X)) y)) = (b x (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e46 y))) (e3412 x (s (1:X) y) y)))
theorem e5732 [Identities X] (x y z u : X) : ((b x (s (1:X) (R y z u)))*(K (b y (1:X)) y)) = (b x (b (R y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s (1:X) (R y z u)))*j)) (e5730 y z u))) (e5731 x (R y z u)))
theorem e5733 [Identities X] (x y z : X) : (b (s (1:X) x) (s (1:X) (R x y z))) = (b (b x (1:X)) (b (R x y z) (1:X))) :=
  (e16 (b (b x (1:X)) (b (R x y z) (1:X))) (K (b x (1:X)) x) (b (s (1:X) x) (b (R x y z) (1:X))) (b (s (1:X) x) (s (1:X) (R x y z))) (e5729 x (b (R x y z) (1:X))) (e5732 (s (1:X) x) x y z))
theorem e5734 [Identities X] (x y z u : X) : (x*((x*y)*(R (b (x*y) y) z u))) = ((x*(R (b x (1:X)) z u))*(x*y)) :=
  (Eq.trans (Eq.symm (e285 x (x*y) y z u)) (e551 x (x*y) z u))
theorem e5735 [Identities X] (x y z u : X) : ((x*(R (b x (1:X)) y z))*(x*u)) = (x*((x*(R (b x (1:X)) y z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e551 x u y z))) (e5734 x u y z)))
theorem e5736 [Identities X] (x y z u : X) : ((b x (1:X))*(((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z))*u)) = ((b x (R x y z))*((b x (1:X))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b x (1:X))*u))) (e1368 x y z))) (e5735 (b x (1:X)) y z u)))
theorem e5737 [Identities X] (x y z u : X) : ((b x (R x y z))*((b x (1:X))*u)) = ((b x (1:X))*((b x (R x y z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*u))) (e1368 x y z))) (e5736 x y z u)))
theorem e5738 [Identities X] (x y z : X) : ((b x (1:X))*(b (b x (R x y z)) (1:X))) = (b (b x (R x y z)) (b x (1:X))) :=
  (e2 (b x (R x y z)) (b (b x (R x y z)) (b x (1:X))) ((b x (1:X))*((b x (R x y z))*(b (b x (R x y z)) (1:X)))) ((b x (1:X))*(b (b x (R x y z)) (1:X))) (e36 (b x (R x y z)) (b x (1:X)) (b x (R x y z))) (e5737 x y z (b (b x (R x y z)) (1:X))))
theorem e5739 [Identities X] (x y z : X) : (b (b x (1:X)) (b (b x (R x y z)) (b x (1:X)))) = (b (b x (R x y z)) (1:X)) :=
  (e117 (b x (1:X)) (b (b x (R x y z)) (1:X)) (b (b x (R x y z)) (b x (1:X))) (e5738 x y z))
theorem e5740 [Identities X] (x y z : X) : (b (b x (1:X)) (b (R x y z) (1:X))) = (b (b x (R x y z)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e1519 x y z))) (e5739 x y z))
theorem e5741 [Identities X] (x y z : X) : (b (s (1:X) x) (s (1:X) (R x y z))) = (b (b x (R x y z)) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5733 x y z))) (e5740 x y z))
theorem e5742 [Identities X] (x y z : X) : (b (b x (R x y z)) (1:X)) = (b (R x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5728 x y z)) (e5741 x y z)))
theorem e5743 [Identities X] (x y z u : X) : (b (R x y (R x z u)) x) = (b (a x y (R x z u)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5563 x y z u))) (e5742 x y (R x z u))))
theorem e5744 [Identities X] (x y z u : X) : (b (R (T x y) (T y x) (R (T x y) z u)) (T x y)) = (b (a x y (R (T x y) z u)) (1:X)) :=
  (Eq.trans (e5743 (T x y) (T y x) z u) (congrArg (fun j : X => (b j (1:X))) (e5708 x y (R (T x y) z u))))
theorem e5745 [Identities X] (x y z u : X) : (b (R (T x y) y (R (T x y) z u)) (T x y)) = (b (a x y (R (T x y) z u)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x y))) (e5696 x y y z u))) (e5744 x y z u))
theorem e5746 [Identities X] (x y z u : X) : (b (R (T x y) y (R (T x y) z u)) (T x y)) = (b (a (R x z u) y x) (1:X)) :=
  (Eq.trans (e5745 x y z u) (congrArg (fun j : X => (b j (1:X))) (e5712 x y z u)))
theorem e5747 [Identities X] (x y z u : X) : (b (a (T x y) y (R (T x y) z u)) (1:X)) = (b (a (R x z u) y x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5746 x y z u)) (e5743 (T x y) y z u)))
theorem e5748 [Identities X] (x y z u : X) : (b (a (R x y z) u x) (1:X)) = (b (a x u (R x y z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5683 x u u y z))) (e5747 x u y z)))
theorem e5749 [Identities X] (x y z : X) : (x*(K y z)) = (1:X) → (K z y) = x :=
  fun h1 => (Eq.symm (e698 x (K z y) (1:X) (Eq.trans (congrArg (fun j : X => (x*j)) (e2399 z y)) h1)))
theorem e5750 [Identities X] (x y z u : X) : (s (x*(y*(L (b y (1:X)) z u))) y) = ((s x y)*(y*(L (b y (1:X)) z u))) :=
  (Eq.symm (e16 (s (x*(y*(L (b y (1:X)) z u))) y) y (((s x y)*y)*(y*(L (b y (1:X)) z u))) ((s x y)*(y*(L (b y (1:X)) z u))) (e401 x (y*(L (b y (1:X)) z u)) y y) (e616 (s x y) y z u)))
theorem e5751 [Identities X] (x y z : X) : (T (b (b (s (x*y) x) z) z) x) = (T y (b (s (x*y) x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e145 (s (x*y) x) z))) (e64 x y (b (s (x*y) x) z)))
theorem e5752 [Identities X] (x y : X) : (T x (b (s (y*x) y) (1:X))) = (b (b (b y (y*x)) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3234 (y*x) y)) (e5751 y x (1:X))))
theorem e5753 [Identities X] (x y : X) : (T x (b (s (y*x) y) (1:X))) = (b (b x (1:X)) (1:X)) :=
  (Eq.trans (e5752 x y) (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e9 y x)))
theorem e5754 [Identities X] (x y : X) : (T x (b (s (y*x) y) (1:X))) = (T x (b x (1:X))) :=
  (Eq.symm (Eq.trans (e145 x (1:X)) (Eq.symm (e5753 x y))))
theorem e5755 [Identities X] (x y z : X) : ((b (b (s (x*y) x) z) z)*x) = (x*(T y (b (s (x*y) x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e145 (s (x*y) x) z))) (e174 x y (b (s (x*y) x) z)))
theorem e5756 [Identities X] (x y z u : X) : ((b (b (s (x*y) x) z) z)*x) = (x*u) → (T y (b (s (x*y) x) z)) = u :=
  fun h1 => (e24 x (T y (b (s (x*y) x) z)) u (Eq.trans (Eq.symm (e5755 x y z)) h1))
theorem e5757 [Identities X] (x y : X) : ((b (b (s (x*y) x) (1:X)) (1:X))*x) = (x*(T y (s x (x*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e3238 (x*y) x))) (e174 x y (s x (x*y))))
theorem e5758 [Identities X] (x y : X) : (T x (b (s (y*x) y) (1:X))) = (T x (s y (y*x))) :=
  (e5756 y x (1:X) (T x (s y (y*x))) (e5757 y x))
theorem e5759 [Identities X] (x y : X) : (T x (s y (y*x))) = (T x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5754 x y)) (e5758 x y)))
theorem e5760 [Identities X] (x y : X) : ((s x (x*y))*(T y (b y (1:X)))) = (y*(s x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (x*y))*j)) (e5759 y x))) (e23 (s x (x*y)) y))
theorem e5761 [Identities X] (x y : X) : ((x*(T y (b y (1:X))))*(b y (1:X))) = ((x*y)*(s (1:X) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) y))) (e1083 x y))) (e2197 (x*(T y (b y (1:X)))) y)))
theorem e5762 [Identities X] (x y : X) : (((s x (x*y))*y)*(s (1:X) y)) = ((y*(s x (x*y)))*(b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (1:X)))) (e5760 x y))) (e5761 (s x (x*y)) y)))
theorem e5763 [Identities X] (x y : X) : ((s (1:X) (s (1:X) x))*(s y (y*x))) = ((s y (y*x))*x) :=
  (Eq.symm (e16 ((s (1:X) (s (1:X) x))*(s y (y*x))) (s (1:X) x) ((x*(s y (y*x)))*(b x (1:X))) ((s y (y*x))*x) (e2198 x (s y (y*x))) (e5762 y x)))
theorem e5764 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) x)) (s y (y*x))) = x :=
  (e25 (s y (y*x)) x (s (1:X) (s (1:X) x)) (Eq.symm (e5763 x y)))
theorem e5765 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) x)) (s (s y x) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) (s (1:X) x)) (s (s y x) j))) (e17 y x))) (e5764 x (s y x)))
theorem e5766 (x y : X) : (b x (y*(T x y))) = y :=
  (Eq.symm (e2 x (b x (y*(T x y))) (y*(T x y)) y (e3 x (y*(T x y))) (Eq.symm (e23 y x))))
theorem e5767 [Identities X] (x y : X) : (b (s (1:X) (s (1:X) x)) ((s (s y x) y)*x)) = (s (s y x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s (1:X) x)) ((s (s y x) y)*j))) (e5765 x y))) (e5766 (s (1:X) (s (1:X) x)) (s (s y x) y)))
theorem e5768 [Identities X] (x y z : X) : (b (s (1:X) (s (1:X) (x*(L (b x (1:X)) y z)))) (s ((s x (x*(L (b x (1:X)) y z)))*(x*(L (b x (1:X)) y z))) x)) = (s (s x (x*(L (b x (1:X)) y z))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s (1:X) (x*(L (b x (1:X)) y z)))) j)) (Eq.symm (e5750 (s x (x*(L (b x (1:X)) y z))) x y z)))) (e5767 (x*(L (b x (1:X)) y z)) x))
theorem e5769 [Identities X] (x y z : X) : (b (s (1:X) (s (1:X) (x*(L (b x (1:X)) y z)))) (s x x)) = (s (s x (x*(L (b x (1:X)) y z))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s (1:X) (x*(L (b x (1:X)) y z)))) (s j x))) (e17 x (x*(L (b x (1:X)) y z))))) (e5768 x y z))
theorem e5770 [Identities X] (x y z : X) : (b (s (1:X) (s (1:X) (x*(L (b x (1:X)) y z)))) (1:X)) = (s (s x (x*(L (b x (1:X)) y z))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s (1:X) (x*(L (b x (1:X)) y z)))) j)) (e299 x))) (e5769 x y z))
theorem e5771 [Identities X] (x y z : X) : (s (s x (x*(L (b x (1:X)) y z))) x) = (s (1:X) (x*(L (b x (1:X)) y z))) :=
  (Eq.trans (Eq.symm (e5770 x y z)) (e97 (1:X) (s (1:X) (x*(L (b x (1:X)) y z)))))
theorem e5772 [Identities X] (x y z : X) : (s (b (L (s (1:X) x) y z) (1:X)) x) = (s (1:X) (x*(L (b x (1:X)) y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e304 x y z))) (e5771 x y z))
theorem e5773 [Identities X] (x y : X) : (K (x*(s (1:X) y)) y) = (K (x*(b y (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e3522 y x))) (e3291 y (x*(b y (1:X)))))
theorem e5774 [Identities X] (x y : X) : (K (x*(b y (1:X))) y) = (K (b y x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3223 x y)) (e5773 x y)))
theorem e5775 [Identities X] (x y : X) : (K ((x*y)*(b x (1:X))) x) = (K (R y x (b x (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e5018 x y))) (e3901 ((x*y)*(b x (1:X))) x)))
theorem e5776 [Identities X] (x y : X) : (K (R x y (b y (1:X))) y) = (K (b y (y*x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5774 (y*x) y)) (e5775 y x)))
theorem e5777 [Identities X] (x y : X) : (K (R x y (b y (1:X))) y) = (K x y) :=
  (Eq.trans (e5776 x y) (congrArg (fun j : X => (K j y)) (e9 y x)))
theorem e5778 [Identities X] (x y : X) : (s (K (R x y (b y (1:X))) y) (R x y (b y (1:X)))) = (s (1:X) ((y*x)*(b y (1:X)))) :=
  (Eq.trans (e3648 (R x y (b y (1:X))) y) (congrArg (fun j : X => (s (1:X) j)) (e5023 y x)))
theorem e5779 [Identities X] (x y : X) : (s (K x y) (R x y (b y (1:X)))) = (s (1:X) ((y*x)*(b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R x y (b y (1:X))))) (e5777 x y))) (e5778 x y))
theorem e5780 [Identities X] (x y : X) : (T ((b x (1:X))*x) y) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e27 x))) (e1113 x y))
theorem e5781 [Identities X] (x y z : X) : ((L x y z)*(R (b (L x y z) (1:X)) x (b x (1:X)))) = (L (T ((b x (1:X))*x) (b x (1:X))) y z) :=
  (Eq.trans (e288 x y z x (b x (1:X))) (congrArg (fun j : X => (L j y z)) (e2315 x (b x (1:X)))))
theorem e5782 [Identities X] (x y : X) : (x*(R (b x (1:X)) y (b y (1:X)))) = (a (s (1:X) x) y (b y (1:X))) :=
  (Eq.trans (Eq.symm (e769 x y (b y (1:X)))) (e4816 (s (1:X) x) y))
theorem e5783 [Identities X] (x y z : X) : (L (T ((b x (1:X))*x) (b x (1:X))) y z) = (a (s (1:X) (L x y z)) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (e5781 x y z)) (e5782 (L x y z) x))
theorem e5784 [Identities X] (x y z : X) : (a (s (1:X) (L x y z)) x (b x (1:X))) = (L (K (b x (1:X)) x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e5780 x (b x (1:X))))) (e5783 x y z)))
theorem e5785 (x y z : X) : (s (x*y) y) = (s z (b x z)) :=
  (e19 (s z (b x z)) y (x*y) (e569 z x y))
theorem e5786 [Identities X] (x y z : X) : (s (a (s (1:X) x) y (b y (1:X))) (R (b x (1:X)) y (b y (1:X)))) = (s z (b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R (b x (1:X)) y (b y (1:X))))) (e5782 x y))) (e5785 x (R (b x (1:X)) y (b y (1:X))) z))
theorem e5787 [Identities X] (x y z u : X) : (s (L (K (b x (1:X)) x) y z) (R (b (L x y z) (1:X)) x (b x (1:X)))) = (s u (b (L x y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R (b (L x y z) (1:X)) x (b x (1:X))))) (e5784 x y z))) (e5786 (L x y z) x u))
theorem e5788 [Identities X] (x y z : X) : (s (L (K (b x (1:X)) x) y z) (R (b (L x y z) (1:X)) x (b x (1:X)))) = (L x y z) :=
  (Eq.trans (Eq.symm (Eq.symm (e5787 x y z (1:X)))) (e165 (1:X) (L x y z)))
theorem e5789 [Identities X] (x y z : X) : (s (K (b (L x y z) (1:X)) x) (R (b (L x y z) (1:X)) x (b x (1:X)))) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R (b (L x y z) (1:X)) x (b x (1:X))))) (e3431 x y z))) (e5788 x y z))
theorem e5790 [Identities X] (x y z : X) : (s (1:X) ((x*(b (L x y z) (1:X)))*(b x (1:X)))) = (L x y z) :=
  (Eq.trans (Eq.symm (e5779 (b (L x y z) (1:X)) x)) (e5789 x y z))
theorem e5791 [Identities X] (x y z : X) : (s (1:X) ((b (L x y z) x)*(b x (1:X)))) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (j*(b x (1:X))))) (e3420 x y z))) (e5790 x y z))
theorem e5792 [Identities X] (x y z : X) : ((b (L x y z) x)*(b x (1:X))) = (b (L x y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5791 x y z))) (e97 (1:X) ((b (L x y z) x)*(b x (1:X))))))
theorem e5793 [Identities X] (x y z : X) : (s (b (L (s (1:X) x) y z) (1:X)) x) = (b (L (s (1:X) x) y z) (s (1:X) x)) :=
  (e3638 (b (L (s (1:X) x) y z) (s (1:X) x)) (1:X) x (b (L (s (1:X) x) y z) (1:X)) (e5792 (s (1:X) x) y z))
theorem e5794 [Identities X] (x y z : X) : (s (1:X) (x*(L (b x (1:X)) y z))) = (b (L (s (1:X) x) y z) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (e5772 x y z)) (e5793 x y z))
theorem e5795 [Identities X] (x y z : X) : ((L (b x (1:X)) y z)*(K x (b x (1:X)))) = (L (s (1:X) x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e803 x))) (e2218 (b x (1:X)) x y z)))
theorem e5796 [Identities X] (x : X) : ((K (b x (1:X)) x)*(s (1:X) x)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) x))) (e95 x))) (e17 (b x (1:X)) (s (1:X) x)))
theorem e5797 [Identities X] (x y : X) : (b (x*(K y (b y (1:X)))) (s (1:X) y)) = (b x (b y (1:X))) :=
  (Eq.trans (e1998 x y (s (1:X) y)) (congrArg (fun j : X => (b x j)) (e5796 y)))
theorem e5798 [Identities X] (x y z : X) : (b (L (s (1:X) x) y z) (s (1:X) x)) = (b (L (b x (1:X)) y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (1:X) x))) (e5795 x y z))) (e5797 (L (b x (1:X)) y z) x))
theorem e5799 [Identities X] (x y z : X) : (s (1:X) (x*(L (b x (1:X)) y z))) = (b (L (b x (1:X)) y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5794 x y z))) (e5798 x y z))
theorem e5800 [Identities X] (x y z : X) : (b (b (L x y z) x) ((b (L x y z) (1:X))*x)) = (K (b (L x y z) (1:X)) x) :=
  (Eq.symm (Eq.trans (e5 (b (L x y z) (1:X)) x) (congrArg (fun j : X => (b j ((b (L x y z) (1:X))*x))) (e3420 x y z))))
theorem e5801 [Identities X] (x y z : X) : (b (b (L x y z) x) ((b (L x y z) (1:X))*x)) = (K (b x (1:X)) x) :=
  (Eq.trans (e5800 x y z) (e3438 x y z))
theorem e5802 [Identities X] (x y z : X) : ((b (L x y z) x)*(K (b x (1:X)) x)) = ((b (L x y z) (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) x)*j)) (e5801 x y z))) (e3 (b (L x y z) x) ((b (L x y z) (1:X))*x)))
theorem e5803 [Identities X] (x y z : X) : (((b (L x y z) (1:X))*x)*(s (1:X) x)) = ((b (L x y z) x)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) x))) (e5802 x y z))) (e2197 (b (L x y z) x) x))
theorem e5804 [Identities X] (x y z : X) : (b (b (L (s (1:X) x) y z) (1:X)) (1:X)) = (L (b x (1:X)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e310 x y z))) (e1544 (1:X) (1:X) (L (b x (1:X)) y z)))
theorem e5805 [Identities X] (x y z : X) : (L (b (b x (1:X)) (1:X)) y z) = (b (b (L x y z) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L j y z) (1:X)) (1:X))) (e165 (1:X) x))) (e5804 (b x (1:X)) y z)))
theorem e5806 [Identities X] (x y z u w v5 : X) : ((K (b x (1:X)) (L x y z))*(s u (L x w v5))) = (s u (b (b (L x w v5) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s u (L x w v5)))) (e3440 x w v5 w v5 y z))) (e3209 (L x w v5) u))
theorem e5807 [Identities X] (x y z u w v5 : X) : ((K (b x (1:X)) (L x y z))*(s u (L x w v5))) = (s u (L (b (b x (1:X)) (1:X)) w v5)) :=
  (Eq.trans (e5806 x y z u w v5) (congrArg (fun j : X => (s u j)) (Eq.symm (e5805 x w v5))))
theorem e5808 [Identities X] (x y z : X) : ((s (1:X) (L x y z))*x) = (s x (L x y z)) :=
  (Eq.symm (e132 (L x y z) x ((s (1:X) (L x y z))*x) (L x y z) (e172 (s (1:X) (L x y z)) x y z)))
theorem e5809 [Identities X] (x y z : X) : (T (s (1:X) (L x y z)) x) = (b x (s x (L x y z))) :=
  (Eq.trans (e13 (s (1:X) (L x y z)) x) (congrArg (fun j : X => (b x j)) (e5808 x y z)))
theorem e5810 [Identities X] (x y z : X) : (T (b x (s x (L x y z))) (L x y z)) = (T (b (L x y z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (L x y z))) (e5809 x y z))) (e467 (1:X) (L x y z) x))
theorem e5811 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(s y x)) = (y*(T (b y (s y x)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e579 x (s y x)))) (e608 y x))
theorem e5812 [Identities X] (x y z : X) : ((K (b (L x y z) (1:X)) (L x y z))*(s x (L x y z))) = (x*(T (b (L x y z) (1:X)) x)) :=
  (Eq.trans (e5811 (L x y z) x) (congrArg (fun j : X => (x*j)) (e5810 x y z)))
theorem e5813 [Identities X] (x y z u w : X) : ((K (b x (1:X)) (L x y z))*(s x (L x u w))) = (x*(T (b (L x u w) (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s x (L x u w)))) (e3440 x u w u w y z))) (e5812 x u w))
theorem e5814 [Identities X] (x y z u w : X) : ((K (b x (1:X)) (L x y z))*(s x (L x u w))) = ((b (L x u w) (1:X))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e5813 x y z u w))) (e23 x (b (L x u w) (1:X))))
theorem e5815 [Identities X] (x y z : X) : (s x (L (b (b x (1:X)) (1:X)) y z)) = ((b (L x y z) (1:X))*x) :=
  (Eq.trans (Eq.symm (e5807 x (1:X) (1:X) x y z)) (e5814 x (1:X) (1:X) y z))
theorem e5816 [Identities X] (x y z : X) : (b ((b (L x y z) (1:X))*x) x) = (L (b (b x (1:X)) (1:X)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e5815 x y z))) (e97 x (L (b (b x (1:X)) (1:X)) y z)))
theorem e5817 [Identities X] (x y z : X) : (L (K x (b x (1:X))) y z) = (K x (b x (1:X))) :=
  (e230 z y (K x (b x (1:X))) (K x (b x (1:X))) (e2213 z y x))
theorem e5818 [Identities X] (x y z : X) : (K x (b (L x y z) (1:X))) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (e2436 x x y z)) (e5817 x y z))
theorem e5819 [Identities X] (x y z u w : X) : (b (L x y z) (K x (b (L x u w) (1:X)))) = (s (1:X) (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (Eq.symm (e5818 x u w)))) (e3444 x y z))
theorem e5820 [Identities X] (x y z u : X) : (x*(b (L x y z) (K x u))) = (b (L x y z) (T x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (Eq.symm (e2349 x u)))) (e674 x y z (K x u))))
theorem e5821 [Identities X] (x y z : X) : (b (L x y z) (K x (b (L x y z) (1:X)))) = (s (b (L x y z) x) x) :=
  (e2 x (s (b (L x y z) x) x) (b (L x y z) (T x (b (L x y z) (1:X)))) (b (L x y z) (K x (b (L x y z) (1:X)))) (Eq.symm (e2158 (L x y z) x)) (e5820 x y z (b (L x y z) (1:X))))
theorem e5822 [Identities X] (x y z : X) : (s (b (L x y z) x) x) = (s (1:X) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5819 x y z y z)) (e5821 x y z)))
theorem e5823 [Identities X] (x y z : X) : ((s (1:X) (L x y z))*x) = (b (L x y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e5822 x y z))) (e17 (b (L x y z) x) x))
theorem e5824 [Identities X] (x y z : X) : (s x (L x y z)) = (b (L x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5823 x y z)) (e5808 x y z)))
theorem e5825 [Identities X] (x y z : X) : (b (b (L x y z) x) x) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e5824 x y z))) (e97 x (L x y z)))
theorem e5826 [Identities X] (x y : X) : (((b x y)*x)*(b x (1:X))) = (T (y*(b x (1:X))) x) :=
  (Eq.trans (e314 (b x y) x) (e4932 x y))
theorem e5827 [Identities X] (x y : X) : ((x*(K (b y x) y))*(b y (1:X))) = (T (x*(b y (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (1:X)))) (Eq.symm (e7 x y)))) (e5826 y x))
theorem e5828 [Identities X] (x y : X) : (x*(b (T y (b y x)) (1:X))) = (T (x*(b y (1:X))) y) :=
  (Eq.trans (Eq.symm (e4640 x (b y x) y)) (e5827 x y))
theorem e5829 [Identities X] (x y : X) : (b x (T (x*(b y (1:X))) y)) = (b (T y (b y x)) (1:X)) :=
  (e117 x (b (T y (b y x)) (1:X)) (T (x*(b y (1:X))) y) (e5828 x y))
theorem e5830 [Identities X] (x y : X) : (b x (T (x*(b y (1:X))) y)) = (b (b (b y x) x) (1:X)) :=
  (Eq.trans (e5829 x y) (congrArg (fun j : X => (b j (1:X))) (e145 y x)))
theorem e5831 [Identities X] (x y : X) : (T ((b x (1:X))*y) x) = ((b (b (b x y) y) (1:X))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e5830 y x))) (e2702 y (b x (1:X)) x)))
theorem e5832 [Identities X] (x y : X) : (T (x*y) (b x (1:X))) = (b (b (x*y) y) y) :=
  (Eq.trans (Eq.symm (e3577 (x*y) y x)) (e2239 (x*y) y))
theorem e5833 [Identities X] (x y : X) : (T ((b x (1:X))*y) x) = (b (b ((b x (1:X))*y) y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5832 (b x (1:X)) y)) (e1479 ((b x (1:X))*y) x)))
theorem e5834 [Identities X] (x y : X) : (b (b ((b x (1:X))*y) y) y) = ((b (b (b x y) y) (1:X))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5831 x y)) (e5833 x y)))
theorem e5835 [Identities X] (x y z : X) : (b (b ((b (L x y z) (1:X))*x) x) x) = ((b (L x y z) (1:X))*x) :=
  (Eq.trans (e5834 (L x y z) x) (congrArg (fun j : X => ((b j (1:X))*x)) (e5825 x y z)))
theorem e5836 [Identities X] (x y z : X) : (b (L (b (b x (1:X)) (1:X)) y z) x) = ((b (L x y z) (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e5816 x y z))) (e5835 x y z))
theorem e5837 [Identities X] (x y : X) : ((b x (b (b y (1:X)) (1:X)))*(b y (1:X))) = ((b x y)*(s (1:X) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) y))) (e2187 x y))) (e2197 (b x (b (b y (1:X)) (1:X))) y)))
theorem e5838 [Identities X] (x y z : X) : ((b (L (b (b x (1:X)) (1:X)) y z) (b (b x (1:X)) (1:X)))*(b x (1:X))) = (((b (L x y z) (1:X))*x)*(s (1:X) x)) :=
  (Eq.trans (e5837 (L (b (b x (1:X)) (1:X)) y z) x) (congrArg (fun j : X => (j*(s (1:X) x))) (e5836 x y z)))
theorem e5839 [Identities X] (x y z : X) : (b (L (b (b x (1:X)) (1:X)) y z) (b (b x (1:X)) (1:X))) = (b (L x y z) x) :=
  (e16 (b (L x y z) x) (b x (1:X)) (((b (L x y z) (1:X))*x)*(s (1:X) x)) (b (L (b (b x (1:X)) (1:X)) y z) (b (b x (1:X)) (1:X))) (Eq.symm (e5803 x y z)) (e5838 x y z))
theorem e5840 [Identities X] (x y z : X) : (s (1:X) ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z))) = (b (L x y z) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e5799 (b x (1:X)) y z))) (e5839 x y z))
theorem e5841 [Identities X] (x y z : X) : (s (1:X) (b x (L x y z))) = (b (L x y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e291 x y z))) (e5840 x y z))
theorem e5842 [Identities X] (x y z : X) : ((b (L x y z) x)*(b x (L x y z))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (L x y z)))) (e5841 x y z))) (e17 (1:X) (b x (L x y z))))
theorem e5843 (x y z : X) : (a x y z) = (L (b (b (x*y) (x*(y*z))) z) (b (x*y) (x*(y*z))) (x*y)) :=
  (Eq.trans (e267 x y z) (Eq.symm (e215 (x*y) (x*(y*z)) z)))
theorem e5844 (x y z : X) : (a x y z) = (L (b (L z y x) z) (b (x*y) (x*(y*z))) (x*y)) :=
  (Eq.trans (e5843 x y z) (congrArg (fun j : X => (L (b j z) (b (x*y) (x*(y*z))) (x*y))) (Eq.symm (e30 z y x))))
theorem e5845 [Identities X] (x y z u w : X) : (L (x*(K (b y z) (b (b y z) (1:X)))) u w) = ((L x u w)*(K (b y z) (b z y))) :=
  (Eq.trans (e2218 x (b y z) u w) (congrArg (fun j : X => ((L x u w)*j)) (e818 y z)))
theorem e5846 [Identities X] (x y z u w : X) : (L (x*(K (b y z) (b z y))) u w) = ((L x u w)*(K (b y z) (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) u w)) (e818 y z))) (e5845 x y z u w))
theorem e5847 [Identities X] (x y z u : X) : (K (b x y) (L (b y x) z u)) = (K (b x y) (b y x)) :=
  (e2 (L (b y x) z u) (K (b x y) (b y x)) (L ((b y x)*(K (b x y) (b y x))) z u) (K (b x y) (L (b y x) z u)) (Eq.symm (e5846 (b y x) x y z u)) (e2791 (b y x) z u (b x y)))
theorem e5848 [Identities X] (x y z : X) : (K (b x (L x y z)) (b (L x y z) x)) = (K (b x (L x y z)) (a z y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (L x y z)) j)) (Eq.symm (e5844 z y x)))) (e5847 x (L x y z) (b (z*y) (z*(y*x))) (z*y))))
theorem e5849 [Identities X] (x y z : X) : (s (T x y) (T x z)) = ((K x y)*(K z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z x))) (Eq.symm (e4890 x y)))) (e5349 (T x y) x z)))
theorem e5850 [Identities X] (x y z : X) : ((T x y)*(b x (K z x))) = (s (T x y) (T x z)) :=
  (Eq.trans (e2768 x y (K z x)) (Eq.symm (e5849 x y z)))
theorem e5851 [Identities X] (x y z : X) : ((T x y)*(b (T x z) (1:X))) = (s (T x y) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (Eq.symm (e2949 x z)))) (e5850 x y z))
theorem e5852 [Identities X] (x y z : X) : ((s (1:X) (T x y))*(T x z)) = (s (T x z) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (T x y))*j)) (e454 x y z))) (e3 (s (1:X) (T x y)) (s (T x z) (T x y))))
theorem e5853 [Identities X] (x y z : X) : ((T x y)*(b (T x z) (1:X))) = ((s (1:X) (T x z))*(T x y)) :=
  (Eq.symm (Eq.trans (e5852 x z y) (Eq.symm (e5851 x y z))))
theorem e5854 [Identities X] (x y z : X) : (T (s (1:X) (T x y)) (T x z)) = (b (T x y) (1:X)) :=
  (e25 (T x z) (b (T x y) (1:X)) (s (1:X) (T x y)) (e5853 x z y))
theorem e5855 [Identities X] (x y z : X) : (b (T x y) (s (T x y) (T x z))) = (T (s (1:X) (T x z)) (T x y)) :=
  (Eq.symm (Eq.trans (e13 (s (1:X) (T x z)) (T x y)) (congrArg (fun j : X => (b (T x y) j)) (e5852 x z y))))
theorem e5856 [Identities X] (x y z : X) : (K (b (T x y) (s (T x y) (T x z))) (T x y)) = (T (x*(T (b x (1:X)) x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) z)) (e1872 x y))) (e1114 x (T x y) z)))
theorem e5857 [Identities X] (x y z : X) : (K (T (s (1:X) (T x y)) (T x z)) (T x z)) = (T (x*(T (b x (1:X)) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T x z))) (e5855 x z y))) (e5856 x z y))
theorem e5858 [Identities X] (x y z : X) : (K (T (s (1:X) (T x y)) (T x z)) (T x z)) = (T ((b x (1:X))*x) y) :=
  (Eq.trans (e5857 x y z) (congrArg (fun j : X => (T j y)) (e23 x (b x (1:X)))))
theorem e5859 [Identities X] (x y z : X) : (K (T (s (1:X) (T x y)) (T x z)) (T x z)) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e5858 x y z))) (e5780 x y))
theorem e5860 [Identities X] (x y z : X) : (K (b (T x y) (1:X)) (T x z)) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T x z))) (e5854 x y z))) (e5859 x y z))
theorem e5861 [Identities X] (x y z : X) : (K (b (x*y) y) (T x z)) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (e2947 x y (T x z))) (e5860 x y z))
theorem e5862 [Identities X] (x y z u : X) : (K (b ((x*y)*z) (y*z)) (T (R x y z) u)) = (K (b (R x y z) (1:X)) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (y*z)) (T (R x y z) u))) (e72 x y z))) (e5861 (R x y z) (y*z) u))
theorem e5863 [Identities X] (x y z u : X) : (K (b ((x*y)*z) (y*z)) (R (T x u) y z)) = (K (b (R x y z) (1:X)) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b ((x*y)*z) (y*z)) j)) (Eq.symm (e55 x u y z)))) (e5862 x y z u))
theorem e5864 [Identities X] (x y z u : X) : (K (b ((x*y)*z) (y*z)) (R (T x u) y z)) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e5863 x y z u))) (e5730 x y z))
theorem e5865 [Identities X] (x : X) : ((K x (b x (1:X)))*x) = (b (b x (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e1457 x))) (e145 x (1:X)))
theorem e5866 [Identities X] (x y : X) : ((K (b x y) (b y x))*(s y x)) = (b (b (s y x) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (e4704 y x))) (e5865 (s y x)))
theorem e5867 [Identities X] (x y z : X) : ((K (b ((x*y)*z) (y*z)) (R (T x (y*z)) y z))*(s (y*z) ((x*y)*z))) = (b (b (s (y*z) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b ((x*y)*z) (y*z)) j)*(s (y*z) ((x*y)*z)))) (e2020 y z x))) (e5866 ((x*y)*z) (y*z)))
theorem e5868 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(s (y*z) ((x*y)*z))) = (b (b (s (y*z) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (y*z) ((x*y)*z)))) (e5864 x y z (y*z)))) (e5867 x y z))
theorem e5869 [Identities X] (x y z u : X) : (b (b (s ((b x (L x y z))*u) (((b (L x y z) x)*(b x (L x y z)))*u)) (1:X)) (1:X)) = ((K (b (b (L x y z) x) (1:X)) (b (L x y z) x))*(s ((b x (L x y z))*u) ((1:X)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b (b (L x y z) x) (1:X)) (b (L x y z) x))*(s ((b x (L x y z))*u) (j*u)))) (e5842 x y z))) (e5868 (b (L x y z) x) (b x (L x y z)) u)))
theorem e5870 [Identities X] (x y z u : X) : (b (b (s ((b x (L x y z))*u) (((b (L x y z) x)*(b x (L x y z)))*u)) (1:X)) (1:X)) = ((K (b x (L x y z)) (b (L x y z) x))*(s ((b x (L x y z))*u) ((1:X)*u))) :=
  (Eq.trans (e5869 x y z u) (congrArg (fun j : X => (j*(s ((b x (L x y z))*u) ((1:X)*u)))) (e345 (L x y z) x)))
theorem e5871 [Identities X] (x y z u : X) : (b (b (s ((b x (L x y z))*u) (((b (L x y z) x)*(b x (L x y z)))*u)) (1:X)) (1:X)) = ((K (b x (L x y z)) (a z y x))*(s ((b x (L x y z))*u) ((1:X)*u))) :=
  (Eq.trans (e5870 x y z u) (congrArg (fun j : X => (j*(s ((b x (L x y z))*u) ((1:X)*u)))) (e5848 x y z)))
theorem e5872 [Identities X] (x y z u : X) : (b (b (s ((b x (L x y z))*u) (((b (L x y z) x)*(b x (L x y z)))*u)) (1:X)) (1:X)) = ((K (b x (L x y z)) (a z y x))*(s ((b x (L x y z))*u) u)) :=
  (Eq.trans (e5871 x y z u) (congrArg (fun j : X => ((K (b x (L x y z)) (a z y x))*(s ((b x (L x y z))*u) j))) (e8 u)))
theorem e5873 [Identities X] (x y z u : X) : (b (b (s ((b x (L x y z))*u) (((b (L x y z) x)*(b x (L x y z)))*u)) (1:X)) (1:X)) = ((K (b x (L x y z)) (a z y x))*(b x (L x y z))) :=
  (Eq.trans (e5872 x y z u) (congrArg (fun j : X => ((K (b x (L x y z)) (a z y x))*j)) (e15 (b x (L x y z)) u)))
theorem e5874 [Identities X] (x y z u : X) : (b (b (s ((b x (L x y z))*u) (((b (L x y z) x)*(b x (L x y z)))*u)) (1:X)) (1:X)) = (T (b x (L x y z)) (a z y x)) :=
  (Eq.symm (Eq.trans (e2563 (b x (L x y z)) (a z y x)) (Eq.symm (e5873 x y z u))))
theorem e5875 [Identities X] (x y z u : X) : (T (b x (L x y z)) (a z y x)) = (b (b (s ((b x (L x y z))*u) ((1:X)*u)) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s ((b x (L x y z))*u) (j*u)) (1:X)) (1:X))) (e5842 x y z))) (e5874 x y z u)))
theorem e5876 [Identities X] (x y z u : X) : (T (b x (L x y z)) (a z y x)) = (b (b (s ((b x (L x y z))*u) u) (1:X)) (1:X)) :=
  (Eq.trans (e5875 x y z u) (congrArg (fun j : X => (b (b (s ((b x (L x y z))*u) j) (1:X)) (1:X))) (e8 u)))
theorem e5877 [Identities X] (x y z : X) : (T (b x (L x y z)) (a z y x)) = (b (b (b x (L x y z)) (1:X)) (1:X)) :=
  (Eq.trans (e5876 x y z (1:X)) (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e15 (b x (L x y z)) (1:X))))
theorem e5878 [Identities X] (x y z u : X) : ((b (L x y z) x)*(T (b x (L x y z)) u)) = (K (b x (L x y z)) u) :=
  (Eq.symm (Eq.trans (e5624 (b x (L x y z)) u) (congrArg (fun j : X => (j*(T (b x (L x y z)) u))) (e5841 x y z))))
theorem e5879 [Identities X] (x y z : X) : ((b (L x y z) x)*(b (b (b x (L x y z)) (1:X)) (1:X))) = (K (b x (L x y z)) (a z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) x)*j)) (e5877 x y z))) (e5878 x y z (a z y x)))
theorem e5880 [Identities X] (x y : X) : ((b x y)*(b (b (b y x) (1:X)) (1:X))) = ((b y x)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e852 y x))) (e23 (b x y) (b y x)))
theorem e5881 [Identities X] (x y z : X) : ((b x (L x y z))*(b (L x y z) x)) = (K (b x (L x y z)) (a z y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5879 x y z)) (e5880 (L x y z) x)))
theorem e5882 [Identities X] (x y z u : X) : (x*((x*y)*(L (b (x*y) y) z u))) = ((x*(L (b x (1:X)) z u))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((x*y)*(L (b (x*y) j) z u)))) (e9 x y))) (e646 x (x*y) z u))
theorem e5883 [Identities X] (x y z u : X) : ((x*(L (b x (1:X)) y z))*(x*u)) = (x*((x*(L (b x (1:X)) y z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e189 x u y z))) (e5882 x u y z)))
theorem e5884 [Identities X] (x y z u : X) : ((b x (1:X))*(((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z))*u)) = ((b x (L x y z))*((b x (1:X))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b x (1:X))*u))) (e291 x y z))) (e5883 (b x (1:X)) y z u)))
theorem e5885 [Identities X] (x y z u : X) : ((b x (L x y z))*((b x (1:X))*u)) = ((b x (1:X))*((b x (L x y z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*u))) (e291 x y z))) (e5884 x y z u)))
theorem e5886 [Identities X] (x y z : X) : ((b x (1:X))*(b (b x (L x y z)) (1:X))) = (b (b x (L x y z)) (b x (1:X))) :=
  (e2 (b x (L x y z)) (b (b x (L x y z)) (b x (1:X))) ((b x (1:X))*((b x (L x y z))*(b (b x (L x y z)) (1:X)))) ((b x (1:X))*(b (b x (L x y z)) (1:X))) (e36 (b x (L x y z)) (b x (1:X)) (b x (L x y z))) (e5885 x y z (b (b x (L x y z)) (1:X))))
theorem e5887 [Identities X] (x y z u : X) : (b (b x (L x y z)) (b x (1:X))) = ((b x (1:X))*u) → (b (b x (L x y z)) (1:X)) = u :=
  fun h1 => (e24 (b x (1:X)) (b (b x (L x y z)) (1:X)) u (Eq.trans (e5886 x y z) h1))
theorem e5888 [Identities X] (x y z : X) : (((s (1:X) (L x y z))*x)*(L x y z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L x y z))) (Eq.symm (e5808 x y z)))) (e17 x (L x y z)))
theorem e5889 [Identities X] (x y z : X) : ((b (L x y z) x)*(L x y z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L x y z))) (e5823 x y z))) (e5888 x y z))
theorem e5890 [Identities X] (x y z : X) : (L (b (L x y z) (1:X)) x (s (1:X) x)) = ((s (1:X) x)*(b (L x y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e3420 x y z))) (e31 x (b (L x y z) (1:X)))))
theorem e5891 [Identities X] (x y z : X) : ((L x y z)*(L (b (L x y z) (1:X)) x (s (1:X) x))) = (L (x*(T (s (1:X) x) (1:X))) y z) :=
  (Eq.trans (e226 x y z x (s (1:X) x)) (congrArg (fun j : X => (L (x*j) y z)) (e1017 x (1:X))))
theorem e5892 [Identities X] (x y z : X) : ((L x y z)*((s (1:X) x)*(b (L x y z) x))) = (L (x*(T (s (1:X) x) (1:X))) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e5890 x y z))) (e5891 x y z))
theorem e5893 [Identities X] (x y z : X) : ((L x y z)*((s (1:X) x)*(b (L x y z) x))) = (L (x*(s (1:X) x)) y z) :=
  (Eq.trans (e5892 x y z) (congrArg (fun j : X => (L (x*j) y z)) (e525 (s (1:X) x))))
theorem e5894 [Identities X] (x y z : X) : ((L x y z)*((s (1:X) x)*(b (L x y z) x))) = (L (K x (b x (1:X))) y z) :=
  (Eq.trans (e5893 x y z) (congrArg (fun j : X => (L j y z)) (Eq.symm (e166 x))))
theorem e5895 [Identities X] (x y z : X) : ((L x y z)*((s (1:X) x)*(b (L x y z) x))) = (K x (b x (1:X))) :=
  (Eq.trans (e5894 x y z) (e5817 x y z))
theorem e5896 (x y : X) : (((s (1:X) (x*y))*x)*y) = (a (s (1:X) (x*y)) x y) :=
  (Eq.symm (Eq.trans (e267 (s (1:X) (x*y)) x y) (e28 (x*y) (((s (1:X) (x*y))*x)*y))))
theorem e5897 [Identities X] (x y : X) : (b (x*y) (T x y)) = (b (y*x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x y))) (e2634 x y))) (e97 (T x y) (b (y*x) x)))
theorem e5898 [Identities X] (x y : X) : (b (a (s (1:X) (x*y)) x y) (T ((s (1:X) (x*y))*x) y)) = (b (y*((s (1:X) (x*y))*x)) ((s (1:X) (x*y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T ((s (1:X) (x*y))*x) y))) (e5896 x y))) (e5897 ((s (1:X) (x*y))*x) y))
theorem e5899 [Identities X] (x : X) : (R (b x (1:X)) x (b x (1:X))) = (T (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e313 x))) (e133 (1:X) x x (b x (1:X)))))
theorem e5900 [Identities X] (x y : X) : (R (b (x*y) x) y (b y (1:X))) = (L (T (b y (1:X)) y) y x) :=
  (Eq.trans (e280 x y y (b y (1:X))) (congrArg (fun j : X => (L j y x)) (e5899 y)))
theorem e5901 [Identities X] (x y z u : X) : (L (R (b x y) z u) x (s (1:X) x)) = (R ((s (1:X) x)*y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e428 x y))) (e168 (b x y) x (s (1:X) x) z u)))
theorem e5902 [Identities X] (x y : X) : (L (L (T (b x (1:X)) x) x y) (y*x) (s (1:X) (y*x))) = (R ((s (1:X) (y*x))*y) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (y*x) (s (1:X) (y*x)))) (e5900 y x))) (e5901 (y*x) y x (b x (1:X))))
theorem e5903 [Identities X] (x y z : X) : (L (L (T (b x (1:X)) y) x z) (z*x) (s (1:X) (z*x))) = (T ((s (1:X) (z*x))*z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (z*x) (s (1:X) (z*x)))) (e250 z x y))) (e3275 (z*x) z y))
theorem e5904 [Identities X] (x y : X) : (R ((s (1:X) (x*y))*x) y (b y (1:X))) = (T ((s (1:X) (x*y))*x) y) :=
  (Eq.trans (Eq.symm (e5902 y x)) (e5903 y y x))
theorem e5905 (x y : X) : (b (a (s (1:X) (x*y)) x y) (R ((s (1:X) (x*y))*x) y (b y (1:X)))) = (b y (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (R ((s (1:X) (x*y))*x) y (b y (1:X))))) (e5896 x y))) (e2397 ((s (1:X) (x*y))*x) y))
theorem e5906 [Identities X] (x y : X) : (b (a (s (1:X) (x*y)) x y) (T ((s (1:X) (x*y))*x) y)) = (b y (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (s (1:X) (x*y)) x y) j)) (e5904 x y))) (e5905 x y))
theorem e5907 [Identities X] (x y : X) : (b (x*((s (1:X) (y*x))*y)) ((s (1:X) (y*x))*y)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (e5898 y x)) (e5906 y x))
theorem e5908 [Identities X] (x y z : X) : (b ((L x y z)*((s (1:X) x)*(b (L x y z) x))) ((s (1:X) ((b (L x y z) x)*(L x y z)))*(b (L x y z) x))) = (b (L x y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((L x y z)*((s (1:X) j)*(b (L x y z) x))) ((s (1:X) ((b (L x y z) x)*(L x y z)))*(b (L x y z) x)))) (e5889 x y z))) (e5907 (L x y z) (b (L x y z) x)))
theorem e5909 [Identities X] (x y z : X) : (b (K x (b x (1:X))) ((s (1:X) ((b (L x y z) x)*(L x y z)))*(b (L x y z) x))) = (b (L x y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((s (1:X) ((b (L x y z) x)*(L x y z)))*(b (L x y z) x)))) (e5895 x y z))) (e5908 x y z))
theorem e5910 [Identities X] (x y z : X) : (b (K x (b x (1:X))) ((s (1:X) x)*(b (L x y z) x))) = (b (L x y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (1:X))) ((s (1:X) j)*(b (L x y z) x)))) (e5889 x y z))) (e5909 x y z))
theorem e5911 [Identities X] (x y : X) : (b (K x (b x (1:X))) ((s (1:X) x)*y)) = ((b x (1:X))*y) :=
  (e117 (K x (b x (1:X))) ((b x (1:X))*y) ((s (1:X) x)*y) (e1817 x y))
theorem e5912 [Identities X] (x y z : X) : ((b x (1:X))*(b (L x y z) x)) = (b (L x y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5910 x y z)) (e5911 x (b (L x y z) x))))
theorem e5913 [Identities X] (x y z : X) : (K x (x*(L (b x (1:X)) y z))) = (1:X) :=
  (e0 x (x*(L (b x (1:X)) y z)) (e194 x y z))
theorem e5914 [Identities X] (x y z u w : X) : (K (b (L x y z) (1:X)) ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w))) = (L (1:X) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e5913 (b x (1:X)) u w))) (e2383 x ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) y z)))
theorem e5915 [Identities X] (x y z u w : X) : (K (b (L x y z) (1:X)) ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e5914 x y z u w))) (e270 y z))
theorem e5916 [Identities X] (x y z u w : X) : (K (b (L x y z) (1:X)) (b x (L x u w))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (L x y z) (1:X)) j)) (e291 x u w))) (e5915 x y z u w))
theorem e5917 [Identities X] (x y z u w : X) : (T (b (L x y z) (1:X)) (b x (L x u w))) = (b (L x y z) (1:X)) :=
  (e627 (b (L x y z) (1:X)) (b x (L x u w)) (e5916 x y z u w))
theorem e5918 [Identities X] (x y z u w : X) : (T (b x (L x y z)) (b (L x u w) (1:X))) = (b x (L x y z)) :=
  (e1 (b (L x u w) (1:X)) (b x (L x y z)) (e5917 x u w y z))
theorem e5919 [Identities X] (x y z u w : X) : (T ((L x y z)*(b x (1:X))) (b (L x u w) (1:X))) = (b x (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (L x u w) (1:X)))) (Eq.symm (e292 x y z)))) (e5918 x y z u w))
theorem e5920 [Identities X] (x y : X) : (s x (T (y*x) (b y (1:X)))) = (b (y*x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e5832 y x)))) (e165 x (b (y*x) x)))
theorem e5921 [Identities X] (x y z : X) : (b ((L x y z)*(b x (1:X))) (b x (1:X))) = (s (b x (1:X)) (b x (L x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x (1:X)) j)) (e5919 x y z y z))) (e5920 (b x (1:X)) (L x y z))))
theorem e5922 [Identities X] (x y z : X) : (b ((L x y z)*(b x (1:X))) (b x (1:X))) = (b (L x y z) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5921 x y z))) (e302 x y z))
theorem e5923 [Identities X] (x y z : X) : (b (b x (L x y z)) (b x (1:X))) = (b (L x y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x (1:X)))) (e292 x y z))) (e5922 x y z))
theorem e5924 [Identities X] (x y z : X) : (b (b x (L x y z)) (b x (1:X))) = ((b x (1:X))*(b (L x y z) x)) :=
  (Eq.trans (e5923 x y z) (Eq.symm (e5912 x y z)))
theorem e5925 [Identities X] (x y z : X) : (b (b x (L x y z)) (1:X)) = (b (L x y z) x) :=
  (e5887 x y z (b (L x y z) x) (e5924 x y z))
theorem e5926 [Identities X] (x y z : X) : ((b x (L x y z))*(b (L x y z) x)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (e5925 x y z))) (e3 (b x (L x y z)) (1:X)))
theorem e5927 [Identities X] (x y z : X) : (K (b x (L x y z)) (a z y x)) = (1:X) :=
  (Eq.trans (Eq.symm (e5881 x y z)) (e5926 x y z))
theorem e5928 [Identities X] (x y z u : X) : (x*(K (b y (L y z u)) (a u z y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e5927 y z u)))) (e11 x))
theorem e5929 [Identities X] (x y z : X) : (K (a x y z) (b z (L z y x))) = (1:X) :=
  (e5749 (1:X) (b z (L z y x)) (a x y z) (e5928 (1:X) z y x))
theorem e5930 [Identities X] (x y z : X) : (L (b (b (b (b x y) z) (1:X)) (1:X)) (b x y) x) = (b (b (b y (x*z)) (1:X)) (1:X)) :=
  (Eq.trans (e5805 (b (b x y) z) (b x y) x) (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e215 x y z)))
theorem e5931 [Identities X] (x y z : X) : (L (T (b (b x y) z) (b z (b x y))) (b x y) x) = (b (b (b y (x*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x y) x)) (Eq.symm (e852 (b x y) z)))) (e5930 x y z))
theorem e5932 [Identities X] (x y z : X) : (T (b x (y*z)) (b z (b y x))) = (b (b (b x (y*z)) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5931 y x z)) (e252 y x z (b z (b y x)))))
theorem e5933 [Identities X] (x y z : X) : (T (a x y z) (b z (b (x*y) (x*(y*z))))) = (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b z (b (x*y) (x*(y*z)))))) (Eq.symm (e267 x y z)))) (e5932 (x*(y*z)) (x*y) z))
theorem e5934 [Identities X] (x y z : X) : (T (a x y z) (b z (L z y x))) = (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (a x y z) (b z j))) (Eq.symm (e30 z y x)))) (e5933 x y z))
theorem e5935 [Identities X] (x y z : X) : (T (a x y z) (b z (L z y x))) = (b (b (a x y z) (1:X)) (1:X)) :=
  (Eq.trans (e5934 x y z) (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (Eq.symm (e267 x y z))))
theorem e5936 [Identities X] (x y z : X) : (K (a x y z) (b z (L z y x))) = (b (a x y z) (b (b (a x y z) (1:X)) (1:X))) :=
  (Eq.trans (e2348 (a x y z) (b z (L z y x))) (congrArg (fun j : X => (b (a x y z) j)) (e5935 x y z)))
theorem e5937 [Identities X] (x : X) : (b x (b x (b (b x (1:X)) (1:X)))) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e572 x)))) (e1013 x))
theorem e5938 [Identities X] (x y z : X) : (b (a x y z) (K (a x y z) (b z (L z y x)))) = (s (1:X) (a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x y z) j)) (Eq.symm (e5936 x y z)))) (e5937 (a x y z)))
theorem e5939 [Identities X] (x y z : X) : (s (1:X) (a x y z)) = (b (a x y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x y z) j)) (e5929 x y z))) (e5938 x y z)))
theorem e5940 [Identities X] (x y z : X) : (b (b (a x y z) (1:X)) (1:X)) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5939 x y z))) (e97 (1:X) (a x y z)))
theorem e5941 [Identities X] (x y z u : X) : (b (b (a x y (R x z u)) (1:X)) (1:X)) = (a (R x z u) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5748 x z u y))) (e5940 (R x z u) y x))
theorem e5942 [Identities X] (x y z u : X) : (a (R x y z) u x) = (a x u (R x y z)) :=
  (Eq.trans (Eq.symm (e5941 x u y z)) (e5940 x u (R x y z)))
theorem e5943 [Identities X] (x y z : X) : (T x ((K y x)*z)) = (T x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3729 y x z))) (e2651 x ((K y x)*z) (T y z))))
theorem e5944 [Identities X] (x y z : X) : (b (s (x*y) x) ((T x y)*z)) = (b y (x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e1778 x y z))) (e1716 y x ((T x y)*z))))
theorem e5945 [Identities X] (x y z : X) : (b (s (x*y) x) ((T x y)*((b x y)*z))) = (L z (b x y) (T x y)) :=
  (Eq.symm (Eq.trans (e30 z (b x y) (T x y)) (congrArg (fun j : X => (b j ((T x y)*((b x y)*z)))) (e2726 x y))))
theorem e5946 [Identities X] (x y z : X) : (b x (y*((b y x)*z))) = (L z (b y x) (T y x)) :=
  (Eq.trans (Eq.symm (e5944 y x ((b y x)*z))) (e5945 y x z))
theorem e5947 [Identities X] (x y z : X) : (L x (b y z) (T y z)) = (L x (b y z) y) :=
  (Eq.trans (Eq.symm (e5946 z y x)) (e1253 z y x))
theorem e5948 [Identities X] (x y z u : X) : (L x (b y ((K z y)*u)) (T y u)) = (L x (b y ((K z y)*u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y ((K z y)*u)) j)) (e5943 y z u))) (e5947 x y ((K z y)*u)))
theorem e5949 [Identities X] (x y z u : X) : (L x (b (T y z) u) (T y u)) = (L x (b y ((K z y)*u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (T y u))) (e4992 y z u))) (e5948 x y z u))
theorem e5950 [Identities X] (x y z u : X) : (L x (b (T y z) u) (T y u)) = (L x (b (T y z) u) y) :=
  (Eq.trans (e5949 x y z u) (congrArg (fun j : X => (L x j y)) (e4992 y z u)))
theorem e5951 [Identities X] (x y z : X) : ((T x y)*((b (T x y) y)*z)) = (y*(L z (b (T x y) y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e5950 z x y y))) (e217 y z (T x y))))
theorem e5952 [Identities X] (x y z : X) : ((T x y)*((b x (T y x))*z)) = (y*(L z (b (T x y) y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(j*z))) (e3836 x y))) (e5951 x y z))
theorem e5953 [Identities X] (x y z : X) : ((T x y)*((b x (T y x))*z)) = (y*(L z (b x (T y x)) x)) :=
  (Eq.trans (e5952 x y z) (congrArg (fun j : X => (y*(L z j x))) (e3836 x y)))
theorem e5954 (x y z : X) : (b (x*((b x y)*z)) (y*z)) = (a x (b x y) z) :=
  (Eq.symm (Eq.trans (e267 x (b x y) z) (congrArg (fun j : X => (b (x*((b x y)*z)) (j*z))) (e3 x y))))
theorem e5955 [Identities X] (x y z : X) : (b ((T x y)*((b x (T y x))*z)) (y*z)) = (a (T x y) (b (T x y) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T x y)*(j*z)) (y*z))) (e3836 x y))) (e5954 (T x y) y z))
theorem e5956 [Identities X] (x y z : X) : (b (x*(L y (b z (T x z)) z)) (x*y)) = (a (T z x) (b (T z x) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e5953 z x y))) (e5955 z x y))
theorem e5957 [Identities X] (x y z u : X) : (b (x*(L (R (T y x) z u) (b y (T x y)) y)) (x*(R (T y x) z u))) = (a (R (T y x) z u) (b (T y x) x) (T y x)) :=
  (Eq.trans (e5956 x (R (T y x) z u) y) (Eq.symm (e5942 (T y x) z u (b (T y x) x))))
theorem e5958 [Identities X] (x y z u : X) : (b (x*(L (R (T y x) z u) (b y x) y)) (x*(R (T y x) z u))) = (a (R (T y x) z u) (b (T y x) x) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*(R (T y x) z u)))) (e5577 y x z u x))) (e5957 x y z u))
theorem e5959 [Identities X] (x y z u : X) : (b ((L (R x y z) (b x u) x)*u) (u*(R (T x u) y z))) = (a (R (T x u) y z) (b (T x u) u) (T x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (u*(R (T x u) y z)))) (e3805 u x y z (b x u) x))) (e5958 u x y z))
theorem e5960 [Identities X] (x y z u : X) : (a (R (T x y) z u) (b (T x y) y) (T x y)) = (b ((L (R x z u) (b x y) x)*y) ((R x z u)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((L (R x z u) (b x y) x)*y) j)) (e56 y x z u))) (e5959 x z u y)))
theorem e5961 (x y z : X) : (s (x*y) (a z (b z x) y)) = (z*((b z x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*y) (a z (b z x) y))) (e3 z x))) (e4623 z (b z x) y))
theorem e5962 (x y z : X) : (s (x*y) (a z (b z y) (T x y))) = (z*((b z y)*(T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (a z (b z y) (T x y)))) (e23 y x))) (e5961 y (T x y) z))
theorem e5963 [Identities X] (x y z : X) : (x*((b x y)*(T z y))) = ((L z (b x y) x)*y) :=
  (Eq.trans (Eq.symm (e217 y (T z y) x)) (e77 y z (b x y) x))
theorem e5964 [Identities X] (x y z : X) : (s (x*y) (a z (b z y) (T x y))) = ((L x (b z y) z)*y) :=
  (Eq.trans (Eq.symm (Eq.symm (e5962 x y z))) (e5963 z y x))
theorem e5965 [Identities X] (x y z : X) : (b ((L x (b y z) y)*z) (x*z)) = (a y (b y z) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*z))) (e5964 x z y))) (e97 (x*z) (a y (b y z) (T x z))))
theorem e5966 [Identities X] (x y z u : X) : (a (R (T x y) z u) (b (T x y) y) (T x y)) = (a x (b x y) (T (R x z u) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5960 x y z u))) (e5965 (R x z u) x y))
theorem e5967 [Identities X] (x y z u : X) : (a (R (T x y) z u) (b (T x y) y) (T x y)) = (a x (b x y) (R (T x y) z u)) :=
  (Eq.trans (e5966 x y z u) (congrArg (fun j : X => (a x (b x y) j)) (Eq.symm (e55 x y z u))))
theorem e5968 [Identities X] (x y z u : X) : (a (T x y) (b (T x y) y) (R (T x y) z u)) = (a x (b x y) (R (T x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5967 x y z u)) (e5942 (T x y) z u (b (T x y) y))))
theorem e5969 [Identities X] (x y z u : X) : (a x (b (T x y) y) (R x z u)) = (a x (b x y) (R (T x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5968 x y z u)) (e5683 x y (b (T x y) y) z u)))
theorem e5970 [Identities X] (x y z u w : X) : ((K x y)*((y*(R x z (R x u w)))*x)) = ((y*(R (T x y) z (R x u w)))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*j)*x)) (e5579 x y z u w))) (e3478 y x (R x z (R x u w)))))
theorem e5971 [Identities X] (x y z u w : X) : ((K x y)*((y*(R x z (R x u w)))*x)) = (((R x z (R x u w))*y)*x) :=
  (Eq.trans (e5970 x y z u w) (congrArg (fun j : X => (j*x)) (e56 y x z (R x u w))))
theorem e5972 [Identities X] (x y z u : X) : ((K x y)*((y*x)*(R x z u))) = ((x*y)*(R x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R x z u))) (e2881 x y))) (e3983 x y (y*x) z u)))
theorem e5973 [Identities X] (x y z u : X) : ((K x y)*((y*(R x z u))*x)) = ((x*y)*(R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e926 y x z u)))) (e5972 x y z u))
theorem e5974 [Identities X] (x y z u w : X) : (((R x y (R x z u))*w)*x) = ((x*w)*(R x y (R x z u))) :=
  (Eq.trans (Eq.symm (e5971 x w y z u)) (e5973 x w y (R x z u)))
theorem e5975 [Identities X] (x y z u : X) : (K (((K x y)*z)*u) x) = (K (z*u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e72 (K x y) z u))) (e5547 x y z u (z*u)))
theorem e5976 [Identities X] (x y z u : X) : ((T x y)*(K z (T x ((K x u)*y)))) = (T (x*(K z x)) ((K x u)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (T x ((K x u)*y))))) (e2706 x u y))) (e3583 x ((K x u)*y) z))
theorem e5977 [Identities X] (x y z u : X) : (T (x*(K y x)) ((K x z)*u)) = ((T x u)*(K y (T x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x u)*(K y j))) (e2706 x z u))) (e5976 x u y z)))
theorem e5978 [Identities X] (x y z u : X) : (T (x*(K y x)) ((K x z)*u)) = (T (x*(K y x)) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5977 x y z u))) (e3583 x u y))
theorem e5979 [Identities X] (x y z u w : X) : (T (x*(K (((K x y)*z)*(R x u w)) x)) z) = (R x ((K x y)*z) (R x u w)) :=
  (Eq.trans (Eq.symm (e5978 x (((K x y)*z)*(R x u w)) y z)) (e5554 x ((K x y)*z) u w))
theorem e5980 [Identities X] (x y z u w : X) : (T (x*(K (y*(R x z u)) x)) y) = (R x ((K x w)*y) (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) y)) (e5975 x w y (R x z u)))) (e5979 x w y z u))
theorem e5981 [Identities X] (x y z u w : X) : (R x ((K x y)*z) (R x u w)) = (R x z (R x u w)) :=
  (Eq.trans (Eq.symm (e5980 x z u w y)) (e5554 x z u w))
theorem e5982 [Identities X] (x y : X) : (T x y) = (b (K y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (Eq.symm (e2347 y x)))) (e1745 x y)))
theorem e5983 [Identities X] (x y z u w : X) : (x*((b x y)*(R (b (b x y) z) u w))) = (y*(R (b y (x*z)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e1588 x y z u w))) (e217 y (R (b (b x y) z) u w) x)))
theorem e5984 [Identities X] (x y z u w : X) : (b x (y*(R (b y (x*z)) u w))) = ((b x y)*(R (b (b x y) z) u w)) :=
  (e117 x ((b x y)*(R (b (b x y) z) u w)) (y*(R (b y (x*z)) u w)) (e5983 x y z u w))
theorem e5985 [Identities X] (x y z u w : X) : ((b x (y*z))*(R (b (b x (y*z)) z) u w)) = (b x ((y*(R (b y x) u w))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e924 y z x u w))) (e5984 x (y*z) z u w)))
theorem e5986 [Identities X] (x y z u w : X) : ((b x ((b y x)*z))*(R (b (b x ((b y x)*z)) z) u w)) = (b x (((R y u w)*(b y x))*z)) :=
  (Eq.trans (e5985 x (b y x) z u w) (congrArg (fun j : X => (b x (j*z))) (e1367 y x u w)))
theorem e5987 [Identities X] (x y z u : X) : ((K (b x y) x)*(R (b (b y ((b x y)*x)) x) z u)) = (b y (((R x z u)*(b x y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (b y ((b x y)*x)) x) z u))) (e725 y x))) (e5986 y x x z u))
theorem e5988 [Identities X] (x y z u : X) : ((K (b x y) x)*(R (b (K (b x y) x) x) z u)) = (b y (((R x z u)*(b x y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x y) x)*(R (b j x) z u))) (e725 y x))) (e5987 x y z u))
theorem e5989 [Identities X] (x y z u : X) : ((K (b x y) x)*(R (T x (b x y)) z u)) = (b y (((R x z u)*(b x y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x y) x)*(R j z u))) (Eq.symm (e5982 x (b x y))))) (e5988 x y z u))
theorem e5990 [Identities X] (x y z u : X) : (b (T x (b x y)) (R (T x (b x y)) z u)) = (b x (b y (((R x z u)*(b x y))*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e5989 x y z u))) (e4992 x (b x y) (R (T x (b x y)) z u))))
theorem e5991 [Identities X] (x y z u : X) : (R (T x (b x y)) z u) = (R (b (b x y) y) z u) :=
  (Eq.symm (e2 (b x y) (R (T x (b x y)) z u) ((R x z u)*(b x y)) (R (b (b x y) y) z u) (e56 (b x y) x z u) (e1367 x y z u)))
theorem e5992 [Identities X] (x y z u : X) : (b (T x (b x y)) (R (b (b x y) y) z u)) = ((R (T x (b x y)) z u)*(b (T x (b x y)) (1:X))) :=
  (Eq.symm (Eq.trans (e767 (T x (b x y)) z u) (congrArg (fun j : X => (b (T x (b x y)) j)) (e5991 x y z u))))
theorem e5993 [Identities X] (x y z u : X) : (b (T x (b x y)) (R (T x (b x y)) z u)) = (b (T x (b x y)) (R (b (b x y) y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e5992 x y z u))) (e767 (T x (b x y)) z u)))
theorem e5994 [Identities X] (x y z u : X) : (b (T x (b x y)) (R (T x (b x y)) z u)) = (b (b (b x y) y) (R (b (b x y) y) z u)) :=
  (Eq.trans (e5993 x y z u) (congrArg (fun j : X => (b j (R (b (b x y) y) z u))) (e145 x y)))
theorem e5995 [Identities X] (x y z u : X) : (b (b (b x y) y) (R (b (b x y) y) z u)) = (b x (b y (((R x z u)*(b x y))*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5990 x y z u)) (e5994 x y z u)))
theorem e5996 [Identities X] (x y z u w v5 : X) : (b (b (b x y) y) (R (b (b x y) y) ((K x z)*u) (R x w v5))) = (b x (b y (((R x u (R x w v5))*(b x y))*x))) :=
  (Eq.trans (e5995 x y ((K x z)*u) (R x w v5)) (congrArg (fun j : X => (b x (b y ((j*(b x y))*x)))) (e5981 x z u w v5)))
theorem e5997 [Identities X] (x y z u w : X) : (b (T x y) (R (T x y) z (R x u w))) = (a x z (R x u w)) :=
  (e5447 x (R (T x y) z (R x u w)) y (a x z (R x u w)) (e5581 x y z u w))
theorem e5998 [Identities X] (x y z u w : X) : (b (b (b x y) y) (R (b (b x y) y) z (R x u w))) = (a x z (R x u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5997 x (b x y) z u w)) (e5994 x y z (R x u w))))
theorem e5999 [Identities X] (x y z u w v5 : X) : (a x ((K x y)*z) (R x u w)) = (b x (b v5 (((R x z (R x u w))*(b x v5))*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5996 x v5 y z u w)) (e5998 x v5 ((K x y)*z) u w)))
theorem e6000 [Identities X] (x y z u : X) : (b (x*(((K x y)*z)*u)) (((T x y)*z)*u)) = (a x ((K x y)*z) u) :=
  (Eq.symm (Eq.trans (e267 x ((K x y)*z) u) (congrArg (fun j : X => (b (x*(((K x y)*z)*u)) (j*u))) (e2560 x y z))))
theorem e6001 [Identities X] (x y z u w : X) : (b (x*((K x y)*(z*(R x u w)))) (((T x y)*z)*(R x u w))) = (a x ((K x y)*z) (R x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (((T x y)*z)*(R x u w)))) (e3983 x y z u w))) (e6000 x y z (R x u w)))
theorem e6002 [Identities X] (x y z u w : X) : (b ((T x y)*(z*(R x u w))) (((T x y)*z)*(R x u w))) = (a x ((K x y)*z) (R x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((T x y)*z)*(R x u w)))) (e2560 x y (z*(R x u w))))) (e6001 x y z u w))
theorem e6003 [Identities X] (x y z u w : X) : (a x ((K x y)*z) (R x u w)) = (a (T x y) z (R x u w)) :=
  (Eq.symm (Eq.trans (e267 (T x y) z (R x u w)) (e6002 x y z u w)))
theorem e6004 [Identities X] (x y z u w v5 : X) : (a (T x y) z (R x u w)) = (b x (b v5 (((R x z (R x u w))*(b x v5))*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5999 x y z u w v5)) (e6003 x y z u w)))
theorem e6005 [Identities X] (x y z u w v5 : X) : (a (T x y) z (R x u w)) = (b x (b v5 ((x*(b x v5))*(R x z (R x u w))))) :=
  (Eq.trans (e6004 x y z u w v5) (congrArg (fun j : X => (b x (b v5 j))) (e5974 x z u w (b x v5))))
theorem e6006 [Identities X] (x y z u w v5 : X) : (a (T x y) z (R x u w)) = (b x (b v5 (v5*(R x z (R x u w))))) :=
  (Eq.trans (e6005 x y z u w v5) (congrArg (fun j : X => (b x (b v5 (j*(R x z (R x u w)))))) (e3 x v5)))
theorem e6007 [Identities X] (x y z u w : X) : (a (T x y) z (R x u w)) = (b x (R x z (R x u w))) :=
  (Eq.trans (e6006 x y z u w (1:X)) (congrArg (fun j : X => (b x j)) (e9 (1:X) (R x z (R x u w)))))
theorem e6008 [Identities X] (x y z u w : X) : (a (T x y) z (R x u w)) = (a x z (R x u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6007 x y z u w))) (e5563 x z u w))
theorem e6009 [Identities X] (x y z u w : X) : (a (T x y) (b (T x y) z) (R x u w)) = (a x (b x z) (R x u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (R x u w))) (e2705 x y z))) (e6003 x y (b (T x y) z) u w)))
theorem e6010 [Identities X] (x y z u w : X) : (a x (b (T x y) z) (R x u w)) = (a x (b x z) (R x u w)) :=
  (Eq.trans (Eq.symm (e6008 x y (b (T x y) z) u w)) (e6009 x y z u w))
theorem e6011 [Identities X] (x y z u : X) : (a x (b x y) (R (T x y) z u)) = (a x (b x y) (R x z u)) :=
  (Eq.trans (Eq.symm (e5969 x y z u)) (e6010 x y y z u))
theorem e6012 [Identities X] (x y z : X) : (s (x*y) ((T x z)*y)) = (K z x) :=
  (e19 (K z x) ((T x z)*y) (x*y) (e5440 z x y))
theorem e6013 [Identities X] (x y z u w : X) : (s ((R x y z)*u) ((R (T x w) y z)*u)) = (K w (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R x y z)*u) (j*u))) (Eq.symm (e55 x w y z)))) (e6012 (R x y z) u w))
theorem e6014 [Identities X] (x y z u w : X) : (s ((R x y z)*u) ((R (T x (b x w)) y z)*u)) = (K (b (R x y z) w) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R x y z)*u) (j*u))) (e5517 x y z w))) (e6013 x y z u (b (R x y z) w)))
theorem e6015 [Identities X] (x y z u : X) : (K (b (R x y z) u) (R x y z)) = (K (b x u) (R x y z)) :=
  (Eq.trans (Eq.symm (e6014 x y z (1:X) u)) (e6013 x y z (1:X) (b x u)))
theorem e6016 [Identities X] (x y z u : X) : (T ((R x y z)*(K (b x u) (R x y z))) u) = (L (R x y z) (b (R x y z) u) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((R x y z)*j) u)) (e6015 x y z u))) (e4115 (R x y z) u))
theorem e6017 [Identities X] (x y z u : X) : (T (R (x*(K (b x y) x)) z u) y) = (L (R x z u) (b (R x z u) y) (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e4988 x z u (b x y)))) (e6016 x z u y))
theorem e6018 [Identities X] (x y z u : X) : (R (T (x*(K (b x y) x)) y) z u) = (L (R x z u) (b (R x z u) y) (R x z u)) :=
  (Eq.trans (e55 (x*(K (b x y) x)) y z u) (e6017 x y z u))
theorem e6019 [Identities X] (x y z u : X) : (L (R x y z) (b (R x y z) u) (R x y z)) = (R (L x (b x u) x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e4115 x u))) (e6018 x u y z)))
theorem e6020 [Identities X] (x y z u : X) : (L (R x y z) (b (R x y z) u) (R x y z)) = (L (R x y z) (b x u) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e6019 x y z u))) (e168 x (b x u) x y z))
theorem e6021 [Identities X] (x y z u : X) : (a (R x y z) (b (R x y z) u) (T (R x y z) u)) = (b ((L (R x y z) (b x u) x)*u) ((R x y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*u) ((R x y z)*u))) (e6020 x y z u))) (e5965 (R x y z) (R x y z) u)))
theorem e6022 [Identities X] (x y z u : X) : (a (R x y z) (b (R x y z) u) (T (R x y z) u)) = (a x (b x u) (T (R x y z) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6021 x y z u))) (e5965 (R x y z) x u))
theorem e6023 [Identities X] (x y z u : X) : (a (R x y z) (b (R x y z) u) (T (R x y z) u)) = (a x (b x u) (R (T x u) y z)) :=
  (Eq.trans (e6022 x y z u) (congrArg (fun j : X => (a x (b x u) j)) (Eq.symm (e55 x u y z))))
theorem e6024 [Identities X] (x y z u : X) : (a (R x y z) (b (R x y z) u) (T (R x y z) u)) = (a x (b x u) (R x y z)) :=
  (Eq.trans (e6023 x y z u) (e6011 x u y z))
theorem e6025 [Identities X] (x y z : X) : (K (x*(T y z)) y) = (K (x*y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e5592 x y z))) (e2747 (x*(T y z)) z y)))
theorem e6026 [Identities X] (x y z : X) : (K x (y*(K x z))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2795 y z x))) (e2744 x y z))
theorem e6027 [Identities X] (x y : X) : ((K x y)*(K (y*x) x)) = (b x (R x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e5463 y x)))) (e5328 x y))
theorem e6028 [Identities X] (x y z : X) : ((K x (y*(K x z)))*(K (y*(T x z)) x)) = (b x (R x (y*(K x z)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (y*(K x z)))*(K j x))) (e2445 y x z))) (e6027 x (y*(K x z))))
theorem e6029 [Identities X] (x y z : X) : (b x (R x (y*(K x z)) x)) = ((K x y)*(K (y*(T x z)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (y*(T x z)) x))) (e6026 x y z))) (e6028 x y z)))
theorem e6030 [Identities X] (x y z : X) : (b x (R x (y*(K x z)) x)) = ((K x y)*(K (y*x) x)) :=
  (Eq.trans (e6029 x y z) (congrArg (fun j : X => ((K x y)*j)) (e6025 y x z)))
theorem e6031 [Identities X] (x y z : X) : (b x (R x (y*(K x z)) x)) = (b x (R x y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6030 x y z))) (e6027 x y))
theorem e6032 [Identities X] (x y z : X) : (a x (y*(K x z)) x) = (b x (R x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6031 x y z)) (e5334 x (y*(K x z)))))
theorem e6033 [Identities X] (x y z : X) : (a x (y*(K x z)) x) = (a x y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e6032 x y z))) (e5334 x y))
theorem e6034 [Identities X] (x y z u : X) : (b (x*(y*(T z u))) ((x*(y*(K z u)))*z)) = (a x (y*(K z u)) z) :=
  (Eq.symm (Eq.trans (e267 x (y*(K z u)) z) (congrArg (fun j : X => (b (x*j) ((x*(y*(K z u)))*z))) (e2445 y z u))))
theorem e6035 [Identities X] (x y z : X) : (b (x*(y*(T x z))) ((x*y)*(T x z))) = (a x (y*(K x z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(T x z))) j)) (e2754 x y z))) (e6034 x y x z))
theorem e6036 [Identities X] (x y z : X) : (a x (y*(K x z)) x) = (a x y (T x z)) :=
  (Eq.symm (Eq.trans (e267 x y (T x z)) (e6035 x y z)))
theorem e6037 [Identities X] (x y z : X) : (a x y (T x z)) = (a x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e6033 x y z)) (e6036 x y z)))
theorem e6038 [Identities X] (x y z u : X) : (a (R x y z) (b (R x y z) u) (R x y z)) = (a x (b x u) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6024 x y z u)) (e6037 (R x y z) (b (R x y z) u) u)))
theorem e6039 [Identities X] (x y : X) : (R x (b x y) x) = (b (b x y) (T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) (T j x))) (e3 x y))) (e2321 (b x y) x)))
theorem e6040 [Identities X] (x y : X) : (R x (s y x) x) = (b (b x y) (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2328 x y))) (e6039 x y))
theorem e6041 [Identities X] (x y : X) : (b (b x (y*x)) (T (y*x) x)) = (R x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j x)) (e15 y x))) (e6040 x (y*x))))
theorem e6042 [Identities X] (x y z : X) : (s (x*((b y (b x z))*y)) x) = ((b y (s z x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e4117 y z x))) (e65 x ((b y (s z x))*y)))
theorem e6043 [Identities X] (x y z : X) : (s (x*((b y z)*y)) x) = ((b y (s (x*z) x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*((b y j)*y)) x)) (e9 x z))) (e6042 x y (x*z)))
theorem e6044 [Identities X] (x y : X) : ((b x (s (x*y) x))*x) = ((b x y)*(T x y)) :=
  (Eq.trans (Eq.symm (e6043 x x y)) (e2299 x y))
theorem e6045 [Identities X] (x y : X) : ((b x (y*(K x y)))*x) = ((b x y)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*x)) (e2350 x y))) (e6044 x y))
theorem e6046 [Identities X] (x y : X) : (K (R x y x) (y*x)) = (K (T x y) (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (y*x))) (e136 x y))) (e3901 (R x y x) (y*x))))
theorem e6047 [Identities X] (x y z : X) : (s ((x*y)*z) (R x y z)) = ((y*z)*(K (R x y z) (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R x y z))) (e72 x y z))) (e2350 (R x y z) (y*z)))
theorem e6048 [Identities X] (x y z u : X) : (s (x*y) (R y z u)) = ((s x (R y z u))*y) :=
  (e718 x (R y z u) y ((s x (R y z u))*y) (R y z u) (e926 (s x (R y z u)) y z u))
theorem e6049 [Identities X] (x y : X) : ((x*y)*(K (R y x y) (x*y))) = ((s (y*x) (R y x y))*y) :=
  (Eq.trans (Eq.symm (e6047 y x y)) (e6048 (y*x) y x y))
theorem e6050 [Identities X] (x y : X) : ((s (x*y) (R x y x))*x) = ((y*x)*(K (T x y) (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*j)) (e6046 x y))) (e6049 y x)))
theorem e6051 [Identities X] (x y : X) : (s (x*y) (T y x)) = (T x y) :=
  (e19 (T x y) (T y x) (x*y) (e1743 x y))
theorem e6052 [Identities X] (x y : X) : (s ((T x y)*(y*x)) (T x y)) = ((T y x)*(T (T x y) (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (T x y) (y*x)))) (e6051 y x))) (e731 (y*x) (T x y))))
theorem e6053 [Identities X] (x y : X) : (s ((T x y)*(y*x)) (T x y)) = ((T x (y*x))*(T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6052 x y))) (e4565 y x (y*x)))
theorem e6054 [Identities X] (x y : X) : ((x*y)*(K (T y x) (x*y))) = ((T y (x*y))*(T x y)) :=
  (Eq.trans (Eq.symm (e2350 (T y x) (x*y))) (e6053 y x))
theorem e6055 [Identities X] (x y : X) : ((s (x*y) (R x y x))*x) = ((T x (y*x))*(T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6050 x y))) (e6054 y x))
theorem e6056 [Identities X] (x y : X) : ((T x ((b x y)*x))*(T (b x y) x)) = ((s y (R x (b x y) x))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s j (R x (b x y) x))*x)) (e3 x y))) (e6055 x (b x y))))
theorem e6057 [Identities X] (x y : X) : ((s x (R y (b y x) y))*y) = ((T y x)*(T (b y x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b y x) y))) (e2305 y x))) (e6056 y x)))
theorem e6058 [Identities X] (x y : X) : ((T x y)*(T (b x y) x)) = ((b x y)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e3819 x y))) (e23 (T x y) (b x y)))
theorem e6059 [Identities X] (x y : X) : ((s x (R y (b y x) y))*y) = ((b y x)*(T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6057 x y))) (e6058 y x))
theorem e6060 [Identities X] (x y : X) : (s x (R y (b y x) y)) = (b y (x*(K y x))) :=
  (e16 (b y (x*(K y x))) y ((b y x)*(T y x)) (s x (R y (b y x) y)) (e6045 y x) (e6059 x y))
theorem e6061 [Identities X] (x y : X) : (b (s (x*y) x) x) = (b y (x*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*y) x) j)) (e2799 x y))) (e5944 x y (K y x)))
theorem e6062 [Identities X] (x y : X) : (b (x*(K y x)) y) = (b x (y*(K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e2350 y x))) (e6061 y x))
theorem e6063 [Identities X] (x y : X) : (s x (R y (b y x) y)) = (b (y*(K x y)) x) :=
  (Eq.symm (Eq.trans (e6062 y x) (Eq.symm (e6060 x y))))
theorem e6064 [Identities X] (x y : X) : (s x (b (b y x) (T x y))) = (b (y*(K x y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e6039 y x))) (e6063 x y))
theorem e6065 [Identities X] (x y : X) : (b (b (x*(K y x)) y) y) = (b (b x y) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e6064 y x))) (e97 y (b (b x y) (T y x))))
theorem e6066 [Identities X] (x y : X) : ((s x (s x y))*(b y (s x y))) = (T (s x y) y) :=
  (Eq.symm (Eq.trans (e422 (s x y) y) (congrArg (fun j : X => ((s j (s x y))*(b y (s x y)))) (e17 x y))))
theorem e6067 [Identities X] (x y : X) : ((s x (s x y))*(b y (s x y))) = (b y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e6066 x y))) (e43 x y))
theorem e6068 [Identities X] (x y : X) : (s (b x y) (b x (s y x))) = (s y (s y x)) :=
  (e19 (s y (s y x)) (b x (s y x)) (b x y) (e6067 y x))
theorem e6069 [Identities X] (x y : X) : (s (x*y) (s (x*y) x)) = (s y (b x (s (x*y) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (s (x*y) x)))) (e9 x y))) (e6068 x (x*y))))
theorem e6070 [Identities X] (x y : X) : (s x (b y (s (y*x) y))) = (y*(b (T y x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2344 y x)) (e6069 y x)))
theorem e6071 [Identities X] (x y : X) : (b (x*(b (T x y) x)) y) = (b x (s (x*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e6070 y x))) (e97 y (b x (s (x*y) x))))
theorem e6072 [Identities X] (x y : X) : (b (s (x*y) x) x) = (b y (s (y*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (Eq.symm (e2243 x y)))) (e6071 y x))
theorem e6073 [Identities X] (x y z u : X) : (b (R (x*(K y x)) z u) y) = (b (R x z u) (s ((R x z u)*y) (R x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e4987 x y z u)))) (e6072 y (R x z u)))
theorem e6074 [Identities X] (x y z u : X) : (R (b (b x y) y) z u) = (b (b (R x z u) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e145 x y))) (e5519 x y z u))
theorem e6075 [Identities X] (x y z u : X) : (R (b (b (x*(K y x)) y) y) z u) = (b (b (R x z u) (s ((R x z u)*y) (R x z u))) y) :=
  (Eq.trans (e6074 (x*(K y x)) y z u) (congrArg (fun j : X => (b j y)) (e6073 x y z u)))
theorem e6076 [Identities X] (x y : X) : (b (b x (y*(K x y))) y) = (b (b x y) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e6062 x y))) (e6065 x y))
theorem e6077 [Identities X] (x y : X) : (b (b x (s (x*y) x)) y) = (b (b x y) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) y)) (Eq.symm (e2350 x y)))) (e6076 x y))
theorem e6078 [Identities X] (x y z u : X) : (R (b (b (x*(K y x)) y) y) z u) = (b (b (R x z u) y) (T y (R x z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6075 x y z u))) (e6077 (R x z u) y))
theorem e6079 [Identities X] (x y z u : X) : (b (b (R x y z) u) (T u (R x y z))) = (R (b (b x u) (T u x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e6065 x u))) (e6078 x u y z)))
theorem e6080 [Identities X] (x y z : X) : ((s x y)*(b (b y z) (T z y))) = (x*(a y (b y z) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e6039 y z))) (e5439 x y (b y z)))
theorem e6081 [Identities X] (x y z u w : X) : ((s x (R y z u))*(R (b (b y w) (T w y)) z u)) = (x*(a (R y z u) (b (R y z u) w) (R y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (R y z u))*j)) (e6079 y z u w))) (e6080 x (R y z u) w))
theorem e6082 [Identities X] (x y z u w : X) : (x*(a (R y z u) (b (R y z u) (w*y)) (R y z u))) = ((s x (R y z u))*(R (R y w y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (R y z u))*(R j z u))) (e6041 y w))) (e6081 x y z u (w*y))))
theorem e6083 [Identities X] (x y z u w : X) : ((s x (R y z u))*(R (R y w y) z u)) = (x*(a y (b y (w*y)) (R y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e6038 y z u (w*y)))) (e6082 x y z u w)))
theorem e6084 [Identities X] (x y z u w : X) : ((s x (R y z u))*(R (R y w y) z u)) = (x*(a y (T w y) (R y z u))) :=
  (Eq.trans (e6083 x y z u w) (congrArg (fun j : X => (x*(a y j (R y z u)))) (Eq.symm (e13 w y))))
theorem e6085 [Identities X] (x y z u w : X) : ((s x (R y z u))*(R (R y w y) z u)) = (x*(a y w (R y z u))) :=
  (Eq.trans (e6084 x y z u w) (congrArg (fun j : X => (x*j)) (e5568 y w z u)))
theorem e6086 [Identities X] (x y z u w : X) : ((x*(L (b x (x*y)) z u))*(T y w)) = ((x*(T y w))*(L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T y w))*(L j z u))) (e2308 x y w))) (e188 x (T y w) (x*y) z u)))
theorem e6087 [Identities X] (x y z u w : X) : ((x*(T y z))*(L y u w)) = ((x*(L y u w))*(T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(L j u w))*(T y z))) (e9 x y))) (e6086 x y u w z)))
theorem e6088 [Identities X] (x y z u : X) : ((x*(L y z u))*(T y x)) = ((y*x)*(L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y z u))) (e23 x y))) (e6087 x y x z u)))
theorem e6089 [Identities X] (x y z : X) : (b (x*y) (y*(T x z))) = ((K x z)*(K y x)) :=
  (Eq.symm (Eq.trans (e2653 x z y) (Eq.symm (e5324 x y z))))
theorem e6090 [Identities X] (x y z u : X) : ((K x y)*(K (y*(L x z u)) x)) = (b x (R x y (L x z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3585 x y z u))) (e2704 x y (K (y*(L x z u)) x))))
theorem e6091 [Identities X] (x y z u : X) : (b (x*(y*(L x z u))) ((y*(L x z u))*(T x y))) = (b x (R x y (L x z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6089 x (y*(L x z u)) y))) (e6090 x y z u))
theorem e6092 [Identities X] (x y z u : X) : (b (x*(y*(L x z u))) ((x*y)*(L x z u))) = (b x (R x y (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(L x z u))) j)) (e6088 y x z u))) (e6091 x y z u))
theorem e6093 [Identities X] (x y z u : X) : (b x (R x y (L x z u))) = (a x y (L x z u)) :=
  (Eq.symm (Eq.trans (e267 x y (L x z u)) (e6092 x y z u)))
theorem e6094 [Identities X] (x y z u : X) : ((K x y)*(K (y*(L x z u)) x)) = (a x y (L x z u)) :=
  (Eq.trans (e6090 x y z u) (e6093 x y z u))
theorem e6095 [Identities X] (x y z u : X) : ((K x y)*(a y x (L y z u))) = (K (x*(L y z u)) y) :=
  (e2616 y x (K (x*(L y z u)) y) (a y x (L y z u)) (e6094 y x z u))
theorem e6096 [Identities X] (x y z u w : X) : (K (x*(L y z u)) y) = ((K x y)*w) → (a y x (L y z u)) = w :=
  fun h1 => (e24 (K x y) (a y x (L y z u)) w (Eq.trans (e6095 x y z u) h1))
theorem e6097 [Identities X] (x y : X) : ((K x y)*(a y x y)) = (K (y*x) y) :=
  (e2616 y x (K (y*x) y) (a y x y) (e5335 y x))
theorem e6098 [Identities X] (x y z u : X) : (K (x*(L y z u)) y) = ((K x y)*(a y x y)) :=
  (Eq.symm (Eq.trans (e6097 x y) (Eq.symm (e3597 x y z u))))
theorem e6099 [Identities X] (x y z u : X) : (a x y (L x z u)) = (a x y x) :=
  (e6096 y x z u (a x y x) (e6098 y x z u))
theorem e6100 [Identities X] (x y z u w : X) : ((s x y)*(R y z y)) = (x*(a y z (L y u w))) :=
  (Eq.trans (e5439 x y z) (congrArg (fun j : X => (x*j)) (Eq.symm (e6099 y z u w))))
theorem e6101 [Identities X] (x y z u w v5 v6 : X) : ((s x y)*(R y z (L y u w))) = (x*(a y z (L y v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (Eq.symm (e3574 y z u w)))) (e6100 x y z v5 v6))
theorem e6102 [Identities X] (x y z u w v5 v6 : X) : ((s x (R y z u))*(R (R y w y) z u)) = (x*(a (R y z u) w (L (R y z u) v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (R y z u))*j)) (e5540 y z u w (1:X) (1:X)))) (e6101 x (R y z u) w (1:X) (1:X) v5 v6))
theorem e6103 [Identities X] (x y z u w v5 v6 : X) : (x*(a (R y z u) w (L (R y z u) v5 v6))) = (x*(a y w (R y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6085 x y z u w)) (e6102 x y z u w v5 v6)))
theorem e6104 [Identities X] (x y z u w : X) : (x*(a (R y z u) w (R y z u))) = (x*(a y w (R y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(a (R y z u) w j))) (e2343 (R y z u) (1:X)))) (e6103 x y z u w (1:X) (1:X)))
theorem e6105 [Identities X] (x y z u : X) : (a (R x y z) u (R x y z)) = (a x u (R x y z)) :=
  (e5544 (R x y z) u (a (R x y z) u (R x y z)) (a x u (R x y z)) (e6104 (a (R x y z) u (R x y z)) x y z u))
theorem e6106 [Identities X] (x y z : X) : ((R x y x)*(b x z)) = (z*(a x y x)) :=
  (Eq.trans (e5416 x y z) (e5439 z x y))
theorem e6107 [Identities X] (x y z u : X) : (x*((R x y z)*(b x u))) = ((R x y z)*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e3 x u))) (e766 x y z (b x u))))
theorem e6108 [Identities X] (x y z : X) : (x*(y*(a x z x))) = ((R x z x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e6106 x z y))) (e6107 x z x y))
theorem e6109 (x y z u : X) : (b ((x*y)*z) ((R x y z)*((y*z)*u))) = (L u (y*z) (R x y z)) :=
  (Eq.symm (Eq.trans (e30 u (y*z) (R x y z)) (congrArg (fun j : X => (b j ((R x y z)*((y*z)*u)))) (e72 x y z))))
theorem e6110 [Identities X] (x y z u : X) : (b ((x*y)*z) ((R (R x y z) u (R x y z))*(y*z))) = (L (a (R x y z) u (R x y z)) (y*z) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) j)) (e6108 (R x y z) (y*z) u))) (e6109 x y z (a (R x y z) u (R x y z))))
theorem e6111 [Identities X] (x y z u : X) : (L (a (R x y z) u (R x y z)) (y*z) (R x y z)) = (b ((x*y)*z) (((R x u (R x y z))*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) j)) (e921 x y z u (R x y z)))) (e6110 x y z u)))
theorem e6112 [Identities X] (x y z : X) : (b (x*y) ((R x z x)*y)) = (L (a x z x) y x) :=
  (Eq.symm (Eq.trans (e30 (a x z x) y x) (congrArg (fun j : X => (b (x*y) j)) (e6108 x y z))))
theorem e6113 [Identities X] (x y z : X) : ((x*y)*(a x z x)) = ((R x z x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x z x)*j)) (e9 x y))) (e6106 x z (x*y))))
theorem e6114 [Identities X] (x y z : X) : (b (x*y) ((R x z x)*y)) = (a x z x) :=
  (e117 (x*y) (a x z x) ((R x z x)*y) (e6113 x y z))
theorem e6115 [Identities X] (x y z : X) : (L (a x y x) z x) = (a x y x) :=
  (Eq.trans (Eq.symm (e6112 x z y)) (e6114 x z y))
theorem e6116 [Identities X] (x y z u : X) : (b ((x*y)*z) (((R x u (R x y z))*y)*z)) = (a (R x y z) u (R x y z)) :=
  (Eq.trans (Eq.symm (e6111 x y z u)) (e6115 (R x y z) u (y*z)))
theorem e6117 [Identities X] (x y z u : X) : (b ((x*y)*z) (((R x u (R x y z))*y)*z)) = (a x u (R x y z)) :=
  (Eq.trans (e6116 x y z u) (e6105 x y z u))
theorem e6118 [Identities X] (x y z u : X) : (b ((x*y)*z) (((R x u x)*y)*z)) = (a x u (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) j)) (e5543 x u y z))) (e6117 x y z u))
theorem e6119 [Identities X] (x y z u : X) : (b (x*y) ((x*(a z u z))*y)) = (R (T (a z u z) (x*y)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (j*y))) (e5398 z u x))) (e2020 x y (a z u z)))
theorem e6120 [Identities X] (x y z u : X) : (b (x*y) ((x*(a z u z))*y)) = (R (a z u z) x y) :=
  (Eq.trans (e6119 x y z u) (congrArg (fun j : X => (R j x y)) (e5401 z u (x*y))))
theorem e6121 [Identities X] (x y z u : X) : (b ((x*y)*z) (((R x u x)*y)*z)) = (R (a x u x) (x*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) (j*z))) (e6113 x y u))) (e6120 (x*y) z x u))
theorem e6122 [Identities X] (x y z u : X) : (R (a x y x) (x*z) u) = (a x y (R x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6118 x z u y)) (e6121 x z u y)))
theorem e6123 [Identities X] (x y z u : X) : (a x y (R x (b x z) u)) = (R (a x y x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (a x y x) j u)) (e3 x z))) (e6122 x y (b x z) u)))
theorem e6124 [Identities X] (x y z u : X) : ((K x y)*(z*(T (b z (b (K x y) u)) y))) = ((T (s u z) y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e2716 x y (s u z)))) (e532 (K x y) u z y)))
theorem e6125 [Identities X] (x y z u : X) : ((K x y)*(z*(T (b z (b (K x y) u)) y))) = (z*(T (b z u) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6124 x y z u))) (e100 u z y))
theorem e6126 [Identities X] (x y z : X) : ((K x y)*(b (b x (1:X)) z)) = (z*(T (b z (b (b x (1:X)) z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) z))) (Eq.symm (e2348 x y)))) (e1236 x y z))
theorem e6127 [Identities X] (x y z : X) : ((K x y)*(b (b x (1:X)) (K y z))) = (T (b (b x (1:X)) (K y z)) y) :=
  (Eq.trans (e6126 x y (K y z)) (e3549 y z (b (b x (1:X)) (K y z))))
theorem e6128 [Identities X] (x y z u : X) : (x*((b y z)*(T (b (b y z) (b x z)) u))) = ((x*(T (b x y) u))*(b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((b y z)*(T (b (b y z) (b x j)) u)))) (e3 y z))) (e361 x (b y z) y u))
theorem e6129 [Identities X] (x y z u : X) : ((b x (1:X))*((b (K y z) u)*(T (b (b (K y z) u) (b (b x (1:X)) u)) y))) = (((b x (1:X))*((K x y)*(b (b x (1:X)) (K y z))))*(b (K y z) u)) :=
  (Eq.trans (e6128 (b x (1:X)) (K y z) u y) (congrArg (fun j : X => (((b x (1:X))*j)*(b (K y z) u))) (Eq.symm (e6127 x y z))))
theorem e6130 [Identities X] (x y z u : X) : ((b x (1:X))*(((K y z)*u)*(T (b (b (K z y) u) (b (b x (1:X)) u)) z))) = (((b x (1:X))*((K x z)*(b (b x (1:X)) (K z y))))*(b (K z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*(T (b (b (K z y) u) (b (b x (1:X)) u)) z)))) (e2524 z y u))) (e6129 x z y u))
theorem e6131 [Identities X] (x y z u : X) : ((b x (1:X))*(((K y z)*u)*(T (b ((K y z)*u) (b (b x (1:X)) u)) z))) = (((b x (1:X))*((K x z)*(b (b x (1:X)) (K z y))))*(b (K z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(((K y z)*u)*(T (b j (b (b x (1:X)) u)) z)))) (e2524 z y u))) (e6130 x y z u))
theorem e6132 [Identities X] (x y z u : X) : ((b x (1:X))*((K y z)*(u*(T (b u (b (K y z) (b (b x (1:X)) u))) z)))) = (((b x (1:X))*((K x z)*(b (b x (1:X)) (K z y))))*(b (K z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e357 (K y z) u (b (b x (1:X)) u) z))) (e6131 x y z u))
theorem e6133 [Identities X] (x y z u : X) : ((b x (1:X))*(y*(T (b y (b (b x (1:X)) y)) z))) = (((b x (1:X))*((K x z)*(b (b x (1:X)) (K z u))))*(b (K z u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e6125 u z y (b (b x (1:X)) y)))) (e6132 x u z y))
theorem e6134 [Identities X] (x y z u : X) : (((b x (1:X))*((K x y)*(b (b x (1:X)) (K y z))))*(b (K y z) u)) = ((K (b (b x (1:X)) (1:X)) y)*u) :=
  (Eq.trans (Eq.symm (e6133 x u y z)) (e2850 (b x (1:X)) u y))
theorem e6135 [Identities X] (x y z u : X) : (((b x (1:X))*((K x y)*(b (b x (1:X)) (K y z))))*(b (K y z) u)) = ((K x y)*u) :=
  (Eq.trans (e6134 x y z u) (congrArg (fun j : X => (j*u)) (e1141 x y)))
theorem e6136 [Identities X] (x y z u : X) : (((K x y)*(K y z))*(b (K y z) u)) = ((K x y)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (K y z) u))) (e2853 x y (K y z)))) (e6135 x y z u))
theorem e6137 [Identities X] (x y z u : X) : (((K x y)*(K y z))*u) = ((K x y)*((K y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(K y z))*j)) (e9 (K y z) u))) (e6136 x y z ((K y z)*u)))
theorem e6138 [Identities X] (x y z u : X) : (((K x y)*(K z x))*u) = ((K z x)*((K x y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (Eq.symm (e2653 x y z)))) (e6137 z x y u))
theorem e6139 [Identities X] (x y z u : X) : ((K x y)*(T (b (K x y) z) (K x u))) = (T z (K x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K x u))) (e3 (K x y) z))) (e2762 x y (b (K x y) z) u)))
theorem e6140 [Identities X] (x y z u : X) : (T ((K x y)*z) (K y u)) = ((K x y)*(T z (K y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e6139 y x z u))) (e2700 x y z (K y u))))
theorem e6141 [Identities X] (x y z u : X) : (L (K x y) z (K u x)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e3461 x (s z x) u))) (e2509 x z (K u x) y)))
theorem e6142 [Identities X] (x y z u : X) : (((K x y)*z)*(K y u)) = ((K x y)*(z*(K y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (e6141 y u z x))) (e37 (K x y) z (K y u)))
theorem e6143 [Identities X] (x y z u : X) : (T ((K x y)*(z*(K y u))) (K y u)) = ((K y u)*((K x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y u))) (e6142 x y z u))) (e3617 ((K x y)*z) y u))
theorem e6144 [Identities X] (x y z u : X) : (T ((K x y)*(T z (K y u))) (K y u)) = ((K y u)*((K x y)*(b (K y u) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((K x y)*j) (K y u))) (e2546 y u z))) (e6143 x y (b (K y u) z) u))
theorem e6145 [Identities X] (x y z u : X) : (T (T ((K x y)*z) (K y u)) (K y u)) = ((K y u)*((K x y)*(b (K y u) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y u))) (Eq.symm (e6140 x y z u)))) (e6144 x y z u))
theorem e6146 [Identities X] (x y z : X) : (T (T x (K y z)) (K y z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y z))) (e2623 x z y))) (e2720 x z y))
theorem e6147 [Identities X] (x y z u : X) : ((K x y)*((K z x)*(b (K x y) u))) = ((K z x)*u) :=
  (Eq.trans (Eq.symm (e6145 z x u y)) (e6146 ((K z x)*u) x y))
theorem e6148 [Identities X] (x y z u : X) : ((K x y)*((K z x)*u)) = ((K z x)*((K x y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((K z x)*j))) (e9 (K x y) u))) (e6147 x y z ((K x y)*u)))
theorem e6149 [Identities X] (x y z u : X) : (((K x y)*(K z x))*u) = ((K x y)*((K z x)*u)) :=
  (Eq.symm (Eq.trans (e6148 x y z u) (Eq.symm (e6138 x y z u))))
theorem e6150 [Identities X] (x y z u : X) : (b x ((K y z)*((K u y)*x))) = (T ((K y z)*(K u y)) x) :=
  (Eq.symm (Eq.trans (e13 ((K y z)*(K u y)) x) (congrArg (fun j : X => (b x j)) (e6149 y z u x))))
theorem e6151 [Identities X] (x y z u w : X) : (R x (T (K y z) u) (K z w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (K z w))) (e1894 z y u))) (e3063 x (b z (s z (T (L (b y (1:X)) y z) u))) z w))
theorem e6152 [Identities X] (x y z u w v5 : X) : (R x (T (K y z) u) (T (K z w) v5)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (T (K y z) u) j)) (e3324 z w v5))) (e6151 x y z u (b (T (s (1:X) w) v5) (1:X))))
theorem e6153 (x y z : X) : (b (R x (T y x) z) ((y*x)*z)) = ((T y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (T y x) z) (j*z))) (e23 x y))) (e809 x (T y x) z))
theorem e6154 (x y z : X) : (b (R x (T y x) (T z (y*x))) (z*(y*x))) = ((T y x)*(T z (y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (T y x) (T z (y*x))) j)) (e23 (y*x) z))) (e6153 x y (T z (y*x))))
theorem e6155 [Identities X] (x y z u : X) : ((T (K x y) z)*(T (K y u) ((K x y)*z))) = (b z ((K y u)*((K x y)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K y u)*((K x y)*z)))) (e6152 z x y z u ((K x y)*z)))) (e6154 z (K x y) (K y u))))
theorem e6156 [Identities X] (x y z u : X) : (b x ((K y z)*((K u y)*x))) = ((T (K u y) x)*(T (K y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K u y) x)*j)) (e3944 y z u x))) (e6155 u y x z)))
theorem e6157 [Identities X] (x y z u : X) : ((T (K x y) z)*(T (K y u) z)) = (T ((K y u)*(K x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e6150 z y u x)) (e6156 z y u x)))
theorem e6158 [Identities X] (x y z u : X) : (R x (T (K y z) u) (b (T (K y z) u) (1:X))) = ((x*(T (K y z) u))*(T (K z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T (K y z) u))*j)) (e2667 y z u))) (e314 x (T (K y z) u))))
theorem e6159 [Identities X] (x y z u : X) : ((x*(T (K y z) u))*(T (K z y) u)) = (R x (T (K y z) u) (T (K z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (T (K y z) u) j)) (e2667 y z u))) (e6158 x y z u)))
theorem e6160 [Identities X] (x y z u w : X) : (R x (T (K y z) u) (T (K z y) u)) = (w*(T (K z y) u)) → (x*(T (K y z) u)) = w :=
  fun h1 => (e18 (x*(T (K y z) u)) (T (K z y) u) w (Eq.trans (e6159 x y z u) h1))
theorem e6161 [Identities X] (x y z u w : X) : (x*(T (K y z) u)) = w → (w*(T (K z y) u)) = x :=
  fun h1 => (e6160 w z y u x (Eq.trans (e6152 w z y u z u) (Eq.symm h1)))
theorem e6162 [Identities X] (x y z u w : X) : (K x (K y (b (R x z u) w))) = (K x (K y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e3 (R x z u) w))) (e3998 x y z u (b (R x z u) w))))
theorem e6163 [Identities X] (x y z u w : X) : (K x (K y (b z (R x u w)))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6162 x y u w z)) (e4233 x y (R x u w) z)))
theorem e6164 [Identities X] (x y z u w : X) : (K x (K y (s (R x z u) w))) = (K x (K y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e97 (R x z u) w))) (e6163 x y (s (R x z u) w) z u)))
theorem e6165 [Identities X] (x y z u : X) : (K x (K y (s z (u*z)))) = (K x (K y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3179 y z u)))) (e4232 x y u))
theorem e6166 [Identities X] (x y z u w : X) : (K x (K y (z*(R x u w)))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (e6164 x y u w (z*(R x u w)))) (e6165 x y (R x u w) z))
theorem e6167 [Identities X] (x y z : X) : ((K x y)*(K y (K z x))) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (e2349 (K x y) z) (congrArg (fun j : X => ((K x y)*j)) (e2588 x y z))))
theorem e6168 [Identities X] (x y z u w : X) : ((K (x*(R y z u)) y)*(K y (K w (x*(R y z u))))) = (T (K (x*(R y z u)) (T y x)) w) :=
  (Eq.trans (e6167 (x*(R y z u)) y w) (congrArg (fun j : X => (T j w)) (Eq.symm (e5552 x y z u))))
theorem e6169 [Identities X] (x y z u w : X) : ((K (x*(R y z u)) y)*(K y (K w x))) = (T (K (x*(R y z u)) (T y x)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*(R y z u)) y)*j)) (e6166 y w x z u))) (e6168 x y z u w))
theorem e6170 [Identities X] (x y z u w : X) : ((K (x*(R y z u)) y)*(K x (K y w))) = (T (K (x*(R y z u)) (T y x)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*(R y z u)) y)*j)) (e2590 y w x))) (e6169 x y z u w))
theorem e6171 [Identities X] (x y z u w : X) : ((K (x*(R y z u)) y)*(K x (K y w))) = (T (K (x*(R y z u)) y) w) :=
  (Eq.trans (e6170 x y z u w) (congrArg (fun j : X => (T j w)) (e5552 x y z u)))
theorem e6172 [Identities X] (x y z u : X) : ((x*(K y z))*(K y (K z u))) = (x*(T (K y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (e2589 y z u))) (e2442 x (K y z) u))
theorem e6173 [Identities X] (x y z u : X) : ((x*(K y z))*(T (K z y) u)) = (x*(K z (K y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (K y u)))) (e2474 x y z))) (e6172 (x*(K y z)) z y u)))
theorem e6174 [Identities X] (x y z u w : X) : ((K (x*(R y z u)) y)*(K x (K y w))) = ((a y x (R y z u))*(T (K x y) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (K x y) w))) (e5564 x y z u))) (e6173 (K (x*(R y z u)) y) y x w)))
theorem e6175 [Identities X] (x y z u w : X) : ((a x y (R x z u))*(T (K y x) w)) = (T (K (y*(R x z u)) x) w) :=
  (Eq.symm (Eq.trans (Eq.symm (e6171 y x z u w)) (e6174 y x z u w)))
theorem e6176 [Identities X] (x y z u w : X) : ((T (K (x*(R y z u)) y) w)*(T (K y x) w)) = (a y x (R y z u)) :=
  (e6161 (a y x (R y z u)) x y w (T (K (x*(R y z u)) y) w) (e6175 y x z u w))
theorem e6177 [Identities X] (x y z u w : X) : (T ((K x y)*(K (y*(R x z u)) x)) w) = (a x y (R x z u)) :=
  (Eq.trans (Eq.symm (e6157 (y*(R x z u)) x w y)) (e6176 y x z u w))
theorem e6178 [Identities X] (x y z u : X) : (((K x y)*(K y z))*u) = ((K y z)*((K x y)*u)) :=
  (Eq.symm (Eq.trans (e6148 y z x u) (Eq.symm (e6137 x y z u))))
theorem e6179 [Identities X] (x y z u : X) : ((K x y)*((K z x)*(K ((K z x)*(K x y)) u))) = (T ((K z x)*(K x y)) u) :=
  (Eq.symm (Eq.trans (e2349 ((K z x)*(K x y)) u) (e6178 z x y (K ((K z x)*(K x y)) u))))
theorem e6180 [Identities X] (x y z u : X) : ((K x y)*((K z u)*x)) = ((T x y)*(K z (T u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2557 x z u))) (e2577 x y (K z (T u x))))
theorem e6181 [Identities X] (x y z u : X) : ((x*((K y z)*(K x u)))*(K z y)) = (T x (T u (K y z))) :=
  (e2501 (T x (T u (K y z))) y z (x*((K y z)*(K x u))) (e2642 x u (K y z)))
theorem e6182 [Identities X] (x y z : X) : (s (x*(T y z)) (T x y)) = (T y (T z x)) :=
  (e19 (T y (T z x)) (T x y) (x*(T y z)) (e2758 y z x))
theorem e6183 [Identities X] (x y z u : X) : (s ((K x y)*(T z u)) (T (K x y) z)) = ((z*((K x y)*(K z u)))*(K y x)) :=
  (Eq.trans (e6182 (K x y) z u) (Eq.symm (e6181 z x y u)))
theorem e6184 [Identities X] (x y z u : X) : (s ((K x y)*(T z u)) (K x (T y z))) = ((z*((K x y)*(K z u)))*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x y)*(T z u)) j)) (Eq.symm (e2558 x y z)))) (e6183 x y z u))
theorem e6185 [Identities X] (x y z u : X) : (s x (K y (T z u))) = (x*(K z (T y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2562 y u z))) (e2795 x (T y u) z))
theorem e6186 [Identities X] (x y z u : X) : ((x*((K y z)*(K x u)))*(K z y)) = (((K y z)*(T x u))*(K z (T y x))) :=
  (Eq.trans (Eq.symm (e6184 y z x u)) (e6185 ((K y z)*(T x u)) y z x))
theorem e6187 [Identities X] (x y z u : X) : ((x*((K y z)*(K x u)))*(K z y)) = ((K y z)*((T x u)*(K z (T y x)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6186 x y z u))) (e6142 y z (T x u) (T y x)))
theorem e6188 [Identities X] (x y z u : X) : ((x*((K y z)*(K x u)))*(K z y)) = ((K y z)*((K x u)*((K z y)*x))) :=
  (Eq.trans (e6187 x y z u) (congrArg (fun j : X => ((K y z)*j)) (Eq.symm (e6180 x u z y))))
theorem e6189 [Identities X] (x y z u : X) : ((K x y)*((K z u)*((K y x)*z))) = (T z (T u (K x y))) :=
  (Eq.trans (Eq.symm (e6188 z x y u)) (e6181 z x y u))
theorem e6190 [Identities X] (x y z u : X) : ((K x y)*((K ((K x y)*z) u)*z)) = (T ((K x y)*z) (T u (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((K ((K x y)*z) u)*j))) (e2615 y x z))) (e6189 x y ((K x y)*z) u))
theorem e6191 [Identities X] (x y z u : X) : ((K x y)*(z*(K (z*(K x y)) u))) = (T ((K x y)*z) (T u (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e4550 x y z u))) (e6190 x y z u))
theorem e6192 [Identities X] (x y z u : X) : (T ((K x y)*(K z x)) (T u (K x y))) = (T ((K z x)*(K x y)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e6179 x y z u)) (e6191 x y (K z x) u)))
theorem e6193 [Identities X] (x y z : X) : (b (T x (T y z)) (1:X)) = (b x (K y (T x z))) :=
  (Eq.trans (e2949 x (T y z)) (congrArg (fun j : X => (b x j)) (e2562 y z x)))
theorem e6194 [Identities X] (x y z : X) : (b (T (x*y) (T z x)) (1:X)) = (b (x*y) (K z (y*x))) :=
  (Eq.trans (e6193 (x*y) z x) (congrArg (fun j : X => (b (x*y) j)) (e4754 z x y)))
theorem e6195 [Identities X] (x y z u : X) : (K ((K x y)*z) (K y u)) = (K z (K y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (K y u))) (e2615 y x z))) (e2750 y x ((K x y)*z) u)))
theorem e6196 [Identities X] (x y z u : X) : ((K x y)*((K z x)*(u*(K y x)))) = (T ((K z x)*u) (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((K z x)*j) (K x y))) (e2474 u y x))) (e6143 z x (u*(K y x)) y)))
theorem e6197 (x y z : X) : (b ((x*y)*z) ((y*z)*(R x y z))) = (K (y*z) (R x y z)) :=
  (Eq.symm (Eq.trans (e5 (y*z) (R x y z)) (congrArg (fun j : X => (b j ((y*z)*(R x y z)))) (e72 x y z))))
theorem e6198 (x y z : X) : (b (x*y) ((z*y)*(R (s x z) z y))) = (K (z*y) (R (s x z) z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*y) ((z*y)*(R (s x z) z y)))) (e17 x z))) (e6197 (s x z) z y))
theorem e6199 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (s u (K x y)) (K x y) (K z x))) = (b (u*(K z x)) (((K x y)*(K z x))*(s u (K x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*(K z x)) (((K x y)*(K z x))*j))) (e5422 (s u (K x y)) x y z))) (e6198 u (K z x) (K x y))))
theorem e6200 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (s u (K x y)) (K x y) (K z x))) = (b (u*(K z x)) (((K x y)*(K z x))*(u*(K y x)))) :=
  (Eq.trans (e6199 x y z u) (congrArg (fun j : X => (b (u*(K z x)) (((K x y)*(K z x))*j))) (e2795 u x y)))
theorem e6201 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (s u (K x y)) (K x y) (K z x))) = (b (u*(K z x)) ((K x y)*((K z x)*(u*(K y x))))) :=
  (Eq.trans (e6200 x y z u) (congrArg (fun j : X => (b (u*(K z x)) j)) (e6149 x y z (u*(K y x)))))
theorem e6202 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (s u (K x y)) (K x y) (K z x))) = (b (u*(K z x)) (T ((K z x)*u) (K x y))) :=
  (Eq.trans (e6201 x y z u) (congrArg (fun j : X => (b (u*(K z x)) j)) (e6196 x y z u)))
theorem e6203 [Identities X] (x y z : X) : (s (T ((K x y)*(y*x)) z) (y*x)) = (b (y*x) (T (x*y) z)) :=
  (Eq.trans (e2042 (K x y) (y*x) z) (congrArg (fun j : X => (b (y*x) (T j z))) (e6 y x)))
theorem e6204 [Identities X] (x y z : X) : (s (T (x*y) z) (y*x)) = (b (y*x) (T (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j z) (y*x))) (e2881 x y))) (e6203 x y z))
theorem e6205 [Identities X] (x y z : X) : ((b (x*y) (T (y*x) z))*(x*y)) = (T (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*y))) (e6204 y x z))) (e17 (T (y*x) z) (x*y)))
theorem e6206 [Identities X] (x y z : X) : ((K x y)*(T (y*x) z)) = ((x*y)*(K (y*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (y*x) z))) (e2881 x y))) (e2442 (K x y) (y*x) z)))
theorem e6207 [Identities X] (x y z : X) : (T (x*(s y x)) (K y z)) = (x*(s y x)) :=
  (Eq.trans (e2136 x y (K y z)) (congrArg (fun j : X => (x*(s j x))) (e2566 y z)))
theorem e6208 [Identities X] (x y z : X) : (T (K x y) (z*(s x z))) = (K x y) :=
  (e1 (z*(s x z)) (K x y) (e6207 z x y))
theorem e6209 [Identities X] (x y z : X) : (T (K (x*y) z) (y*x)) = (K (x*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K (x*y) z) (y*j))) (e15 x y))) (e6208 (x*y) z y))
theorem e6210 [Identities X] (x y z : X) : ((K (x*y) z)*(y*x)) = ((y*x)*(K (x*y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*j)) (e6209 x y z))) (e23 (y*x) (K (x*y) z))))
theorem e6211 [Identities X] (x y z : X) : ((K (x*y) z)*(y*x)) = ((K y x)*(T (x*y) z)) :=
  (Eq.trans (e6210 x y z) (Eq.symm (e6206 y x z)))
theorem e6212 [Identities X] (x y z u : X) : (L (x*y) (K (y*x) z) u) = ((b y (y*x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y j)*y)) (e2648 (y*x) z u))) (e2229 y x (K (y*x) z) u)))
theorem e6213 [Identities X] (x y z u : X) : (L (x*y) (K (y*x) z) u) = (x*y) :=
  (Eq.trans (e6212 x y z u) (congrArg (fun j : X => (j*y)) (e9 y x)))
theorem e6214 [Identities X] (x y z u : X) : ((x*(K (y*z) u))*(z*y)) = (x*((K (y*z) u)*(z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K (y*z) u))*j)) (e6213 z y u x))) (e37 x (K (y*z) u) (z*y)))
theorem e6215 [Identities X] (x y z u : X) : ((x*(K (y*z) u))*(z*y)) = (x*((K z y)*(T (y*z) u))) :=
  (Eq.trans (e6214 x y z u) (congrArg (fun j : X => (x*j)) (e6211 y z u)))
theorem e6216 [Identities X] (x y z : X) : (((K x y)*(K (x*y) z))*(y*x)) = (T (x*y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e6215 (K x y) x y z))) (e2615 x y (T (x*y) z)))
theorem e6217 [Identities X] (x y z : X) : (b (x*y) (T (y*x) z)) = ((K y x)*(K (y*x) z)) :=
  (Eq.symm (e16 (b (x*y) (T (y*x) z)) (x*y) (T (y*x) z) ((K y x)*(K (y*x) z)) (e6205 x y z) (e6216 y x z)))
theorem e6218 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (s u (K x y)) (K x y) (K z x))) = ((K (K z x) u)*(K ((K z x)*u) (K x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6202 x y z u))) (e6217 u (K z x) (K x y)))
theorem e6219 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (s u (K x y)) (K x y) (K z x))) = ((K u (K z x))*(K ((K z x)*u) (K x y))) :=
  (Eq.trans (e6218 x y z u) (congrArg (fun j : X => (j*(K ((K z x)*u) (K x y)))) (e3652 z x u)))
theorem e6220 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (s u (K x y)) (K x y) (K z x))) = ((K u (K z x))*(K u (K x y))) :=
  (Eq.trans (e6219 x y z u) (congrArg (fun j : X => ((K u (K z x))*j)) (e6195 z x u y)))
theorem e6221 [Identities X] (x y z u : X) : (L x (K y z) (K u y)) = x :=
  (e230 (K u y) (K y z) x x (e6137 u y z x))
theorem e6222 [Identities X] (x y z u : X) : (T (b ((K x y)*(K y z)) ((K x y)*(u*(K y z)))) (K x y)) = (R (T u ((K x y)*(K y z))) (K x y) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b ((K x y)*(K y z)) j) (K x y))) (e6142 x y u z))) (e901 (K x y) (K y z) u))
theorem e6223 [Identities X] (x y z u : X) : (R (T x ((K y z)*(K z u))) (K y z) (K z u)) = (T (L (T x (K z u)) (K z u) (K y z)) (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y z))) (e151 (K y z) (K z u) x))) (e6222 y z u x)))
theorem e6224 [Identities X] (x y z u : X) : (R (T x ((K y z)*(K z u))) (K y z) (K z u)) = (T (T x (K z u)) (K y z)) :=
  (Eq.trans (e6223 x y z u) (congrArg (fun j : X => (T j (K y z))) (e6221 (T x (K z u)) z u y)))
theorem e6225 [Identities X] (x y z u : X) : (R (T x ((K y z)*(K z u))) (K y z) (K z u)) = (T (T x (K z u)) (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6224 x y z u))) (e2623 (T x (K z u)) y z))
theorem e6226 [Identities X] (x y z u : X) : (T (T x (K y z)) (K y u)) = (T x ((K u y)*(K y z))) :=
  (Eq.trans (Eq.symm (e6225 x u y z)) (e3063 (T x ((K u y)*(K y z))) u y z))
theorem e6227 [Identities X] (x y z u : X) : (T (T x (K y z)) (K y u)) = (T x ((K y z)*(K u y))) :=
  (Eq.trans (e6226 x y z u) (congrArg (fun j : X => (T x j)) (Eq.symm (e2653 y z u))))
theorem e6228 [Identities X] (x y z u : X) : (T (T x (K y z)) (K y u)) = (T x ((K y u)*(K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6227 x y u z)) (e63 x (K y u) (K y z))))
theorem e6229 [Identities X] (x y z u : X) : (T x ((K y z)*(K u y))) = (T x ((K y u)*(K z y))) :=
  (Eq.trans (Eq.symm (e6228 x y u z)) (e6227 x y u z))
theorem e6230 [Identities X] (x y z u w : X) : (T x ((K y z)*(K u y))) = (x*w) → (K x ((K y u)*(K z y))) = w :=
  fun h1 => (e3144 x ((K y u)*(K z y)) w (Eq.trans (e6229 x y u z) h1))
theorem e6231 [Identities X] (x y z u : X) : (s ((K x y)*((K y z)*u)) ((K x y)*(K y z))) = (u*(K ((K x y)*(K y z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((K x y)*(K y z)))) (e6137 x y z u))) (e2350 ((K x y)*(K y z)) u))
theorem e6232 [Identities X] (x y z u : X) : ((x*((K y z)*(K z u)))*(K u z)) = (x*(K y z)) :=
  (e2501 (x*(K y z)) z u (x*((K y z)*(K z u))) (e2665 x y z u))
theorem e6233 [Identities X] (x y z u : X) : ((x*((K y z)*(K u y)))*(K z y)) = (x*(K u y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K z y))) (Eq.symm (e2653 y z u)))) (e6232 x u y z))
theorem e6234 [Identities X] (x y z u : X) : ((x*((K y z)*(K u y)))*((K z y)*(K y u))) = x :=
  (Eq.symm (e16 ((x*((K y z)*(K u y)))*((K z y)*(K y u))) (K u y) ((x*((K y z)*(K u y)))*(K z y)) x (e6232 (x*((K y z)*(K u y))) z y u) (Eq.symm (e6233 x y z u))))
theorem e6235 [Identities X] (x y z u : X) : (s x ((K y z)*(K z u))) = (x*((K z y)*(K u z))) :=
  (e19 (x*((K z y)*(K u z))) ((K y z)*(K z u)) x (e6234 x z y u))
theorem e6236 [Identities X] (x y z u : X) : (((K x y)*((K y z)*u))*((K y x)*(K z y))) = (u*(K ((K x y)*(K y z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6231 x y z u)) (e6235 ((K x y)*((K y z)*u)) x y z)))
theorem e6237 [Identities X] (x y : X) : ((b (s (1:X) (s (1:X) x)) y)*x) = ((b x y)*(b (b x (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) (1:X)))) (e4366 x y))) (e1583 x (b (s (1:X) (s (1:X) x)) y))))
theorem e6238 [Identities X] (x y z u : X) : (((b (K x y) z)*(b (b (K x y) (1:X)) (1:X)))*(K u x)) = ((b (s (1:X) (s (1:X) (K x y))) z)*((K x y)*(K u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u x))) (e6237 (K x y) z))) (e4609 (b (s (1:X) (s (1:X) (K x y))) z) x y u))
theorem e6239 [Identities X] (x y z u : X) : ((((K x y)*z)*(b (b (K y x) (1:X)) (1:X)))*(K u y)) = ((b (s (1:X) (s (1:X) (K y x))) z)*((K y x)*(K u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(b (b (K y x) (1:X)) (1:X)))*(K u y))) (e2524 y x z))) (e6238 y x z u))
theorem e6240 [Identities X] (x y z u : X) : ((b (s (1:X) (s (1:X) (K x y))) z)*((K x y)*(K u x))) = ((((K y x)*z)*(K x y))*(K u x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((((K y x)*z)*j)*(K u x))) (e1300 x y))) (e6239 y x z u)))
theorem e6241 [Identities X] (x y z u : X) : ((b (s (1:X) (s (1:X) (K x y))) z)*((K x y)*(K u x))) = ((T z (K x y))*(K u x)) :=
  (Eq.trans (e6240 x y z u) (congrArg (fun j : X => (j*(K u x))) (e2545 y x z)))
theorem e6242 [Identities X] (x y z u : X) : ((b (s (1:X) (s (1:X) (K x y))) z)*((K x y)*(K u x))) = (T (z*(K u x)) (K x y)) :=
  (Eq.symm (Eq.trans (e2763 z u x y) (Eq.symm (e6241 x y z u))))
theorem e6243 [Identities X] (x y z u : X) : ((b (K x y) z)*((K x y)*(K u x))) = (T (z*(K u x)) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j z)*((K x y)*(K u x)))) (e1681 x y))) (e6242 x y z u))
theorem e6244 [Identities X] (x y z u : X) : (((K x y)*z)*((K y x)*(K u y))) = (T (z*(K u y)) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K y x)*(K u y)))) (e2524 y x z))) (e6243 y x z u))
theorem e6245 [Identities X] (x y z u : X) : (T (((K x y)*z)*(K y x)) (K x u)) = (z*(K ((K u x)*(K x y)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6236 u x y z)) (e6244 u x ((K x y)*z) y)))
theorem e6246 [Identities X] (x y z u : X) : (x*(K ((K y z)*(K z u)) x)) = (T (T x (K z u)) (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z y))) (e2687 z u x))) (e6245 z u x y)))
theorem e6247 [Identities X] (x y z u : X) : (x*(K ((K y z)*(K z u)) x)) = (T x ((K z u)*(K y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6246 x y z u))) (e6227 x z u y))
theorem e6248 [Identities X] (x y z u : X) : (K ((K x y)*(K y z)) u) = (K u ((K y x)*(K z y))) :=
  (Eq.symm (e6230 u y z x (K ((K x y)*(K y z)) u) (Eq.symm (e6247 u x y z))))
theorem e6249 [Identities X] (x y z u : X) : ((K x (K y z))*(T y (K x u))) = (T (T y (K x z)) (K x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K x u))) (e3357 x y z))) (e2762 x (K y z) y u)))
theorem e6250 [Identities X] (x y z : X) : ((K x (T y z))*(K z y)) = (b (T (T y z) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (T y z) x) j)) (e2799 y z))) (e3473 (T y z) x (K z y))))
theorem e6251 [Identities X] (x y z : X) : (b (T (T x y) (T z y)) x) = ((K z x)*(K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (e2600 z y x))) (e6250 (T z y) x y)))
theorem e6252 [Identities X] (x y z : X) : (b ((K x y)*(T x z)) x) = ((K z x)*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e4927 x y z))) (e6251 x y z))
theorem e6253 [Identities X] (x y z u : X) : (b ((K x y)*(T x (K z u))) x) = ((K z (K u x))*(K y x)) :=
  (Eq.trans (e6252 x y (K z u)) (congrArg (fun j : X => (j*(K y x))) (e2589 z u x)))
theorem e6254 [Identities X] (x y z u w : X) : (b ((K x (K y z))*(T x (K u w))) x) = ((K u (K w x))*(K z (K x y))) :=
  (Eq.trans (e6253 x (K y z) u w) (congrArg (fun j : X => ((K u (K w x))*j)) (e2588 y z x)))
theorem e6255 [Identities X] (x y z u w : X) : (b ((K x (K y z))*(T y (K u w))) y) = ((K u (K w y))*(K x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(T y (K u w))) y)) (e2590 y z x))) (e6254 y z x u w))
theorem e6256 [Identities X] (x y z u : X) : (b (T (T x (K y z)) (K y u)) x) = ((K y (K u x))*(K y (K x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e6249 y x z u))) (e6255 y x z y u))
theorem e6257 [Identities X] (x y z u : X) : (b (T (T x (K y z)) (K y u)) x) = ((K x (K y u))*(K y (K x z))) :=
  (Eq.trans (e6256 x y z u) (congrArg (fun j : X => (j*(K y (K x z)))) (e2590 y u x)))
theorem e6258 [Identities X] (x y z u : X) : (b (T (T x (K y z)) (K y u)) x) = ((K x (K y u))*(K x (K y z))) :=
  (Eq.trans (e6257 x y z u) (congrArg (fun j : X => ((K x (K y u))*j)) (e2620 y x z)))
theorem e6259 [Identities X] (x y z u : X) : (b (T x ((K y z)*(K z u))) x) = ((K x (K z y))*(K x (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e6226 x z u y))) (e6258 x z u y))
theorem e6260 [Identities X] (x y z u : X) : ((K x (K y z))*(K x (K y u))) = (K ((K z y)*(K y u)) x) :=
  (Eq.symm (Eq.trans (e2347 ((K z y)*(K y u)) x) (e6259 x z y u)))
theorem e6261 [Identities X] (x y z u : X) : ((K x (K y z))*(K x (K y u))) = (K x ((K y z)*(K u y))) :=
  (Eq.trans (e6260 x y z u) (e6248 z y u x))
theorem e6262 [Identities X] (x y z u : X) : ((K x (K y z))*(K x (K z u))) = (K x ((K z y)*(K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (K z u)))) (e3184 x z y))) (e6261 x z y u))
theorem e6263 [Identities X] (x y z u : X) : (x*(K ((K y z)*(K u y)) x)) = (T x ((K y z)*(K u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K j x))) (Eq.symm (e2653 y z u)))) (e6247 x u y z))
theorem e6264 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) u) = (K u ((K x y)*(K z x))) :=
  (e2 u (K u ((K x y)*(K z x))) (T u ((K x y)*(K z x))) (K ((K x y)*(K z x)) u) (Eq.symm (e2349 u ((K x y)*(K z x)))) (e6263 u x y z))
theorem e6265 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) u) = (K u ((K x z)*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e2653 x y z)))) (e6248 z x y u))
theorem e6266 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) u) = (K u ((K y x)*(K x z))) :=
  (Eq.trans (e6265 x y z u) (congrArg (fun j : X => (K u j)) (e2653 x z y)))
theorem e6267 [Identities X] (x y z u : X) : (K x ((K y z)*(K u y))) = (K x ((K z y)*(K y u))) :=
  (Eq.trans (Eq.symm (e6264 y z u x)) (e6266 y z u x))
theorem e6268 [Identities X] (x y z u : X) : ((K x (K y z))*(K x (K z u))) = (K x ((K y z)*(K z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6262 x y z u))) (e6267 x z y u))
theorem e6269 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (s u (K x y)) (K x y) (K z x))) = (K u ((K z x)*(K x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6220 x y z u))) (e6268 u z x y))

end AimBound.Cert
