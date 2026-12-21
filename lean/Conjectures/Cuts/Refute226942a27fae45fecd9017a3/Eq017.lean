import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq016

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:5847. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e9832 [Identities X] (x y z : X) : (b ((K x y)*(K x z)) (K x (b x (1:X)))) = (b ((b x (K x y))*(T x z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e9831 x y z))) (e5290 x ((K x y)*(K x z)))))
theorem e9833 [Identities X] (x y z : X) : ((K x y)*((K z y)*(K y (b y (1:X))))) = (b ((b y (K y z))*(T y x)) (1:X)) :=
  (Eq.trans (Eq.symm (e9821 y z x (K y (b y (1:X))))) (e9832 y z x))
theorem e9834 [Identities X] (x y z : X) : (b ((b x (K x y))*(T x z)) (1:X)) = ((K z x)*(x*(s (K y x) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z x)*j)) (e9736 y x))) (e9833 z x y)))
theorem e9835 [Identities X] (x y z : X) : (b ((b x (K x y))*(T x z)) (1:X)) = (x*((K z x)*(s (K y x) x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9834 x y z))) (e3474 z x (s (K y x) x)))
theorem e9836 [Identities X] (x y z : X) : (b ((b x (K x y))*(T x z)) (1:X)) = (x*(s (K y x) (T x z))) :=
  (Eq.trans (e9835 x y z) (congrArg (fun j : X => (x*j)) (e9727 z x y)))
theorem e9837 [Identities X] (x y : X) : (K (b (b x y) (1:X)) (b (b y x) (1:X))) = (K (b y x) (b x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2484 (b (b x y) (1:X)) y x))) (e345 x y))
theorem e9838 [Identities X] (x y z : X) : (K (b (b (T x y) (b (b x (1:X)) (K z x))) (1:X)) (b ((b x (K x z))*(T x y)) (1:X))) = (K (b (b (b x (1:X)) (K z x)) (T x y)) (b (T x y) (b (b x (1:X)) (K z x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b (T x y) (b (b x (1:X)) (K z x))) (1:X)) (b j (1:X)))) (e9795 x z y))) (e9837 (T x y) (b (b x (1:X)) (K z x))))
theorem e9839 [Identities X] (x y z : X) : (K (b (x*(s (K y x) (T x z))) (1:X)) (b ((b x (K x y))*(T x z)) (1:X))) = (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) (b ((b x (K x y))*(T x z)) (1:X)))) (e9740 x z y))) (e9838 x z y))
theorem e9840 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) = (K (b (x*(s (K y x) (T x z))) (1:X)) (x*(s (K y x) (T x z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (x*(s (K y x) (T x z))) (1:X)) j)) (e9836 x y z))) (e9839 x y z)))
theorem e9841 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(s (1:X) y)) = (s (K (b x (1:X)) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K (b x (1:X)) x) j)) (e1572 y (s (1:X) y) x))) (e1665 (K (b x (1:X)) x) y)))
theorem e9842 [Identities X] (x y : X) : ((s (1:X) x)*(K (b y (1:X)) y)) = (s (K (b y (1:X)) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9841 y x)) (e579 y (s (1:X) x))))
theorem e9843 [Identities X] (x y : X) : (K (b (x*y) (1:X)) (x*y)) = (K (b x (s (1:X) y)) (x*y)) :=
  (Eq.symm (e2 (s (1:X) y) (K (b (x*y) (1:X)) (x*y)) (s (K (b (x*y) (1:X)) (x*y)) y) (K (b x (s (1:X) y)) (x*y)) (e9842 y (x*y)) (e7257 y x (x*y))))
theorem e9844 [Identities X] (x y : X) : (K (b (x*(b y (1:X))) (1:X)) (x*(b y (1:X)))) = (K (b x y) (x*(b y (1:X)))) :=
  (Eq.trans (e9843 x (b y (1:X))) (congrArg (fun j : X => (K (b x j) (x*(b y (1:X))))) (e165 (1:X) y)))
theorem e9845 [Identities X] (x y : X) : (R (b (b (s x y) (1:X)) (1:X)) y (b y (1:X))) = (b (b (x*(b y (1:X))) (1:X)) (1:X)) :=
  (Eq.trans (e1552 (s x y) y (b y (1:X))) (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e910 x y)))
theorem e9846 [Identities X] (x y z : X) : (((x*y)*z)*(b (b (b ((x*y)*z) (y*z)) (1:X)) (1:X))) = (b (b (b (R x y z) (1:X)) (1:X)) ((x*y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*z)*(b (b (b ((x*y)*z) j) (1:X)) (1:X)))) (e809 x y z))) (e3245 ((x*y)*z) (R x y z)))
theorem e9847 [Identities X] (x y z : X) : (b (b (b (R x y z) (1:X)) (1:X)) ((x*y)*z)) = (((x*y)*(b (b (b (x*y) y) (1:X)) (1:X)))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (e1556 (x*y) z y)) (e9846 x y z)))
theorem e9848 [Identities X] (x y z : X) : (b (R (b (b x (1:X)) (1:X)) y z) ((x*y)*z)) = (((x*y)*(b (b (b (x*y) y) (1:X)) (1:X)))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*y)*z))) (Eq.symm (e1552 x y z)))) (e9847 x y z))
theorem e9849 [Identities X] (x y z : X) : (b (R (b (b x (1:X)) (1:X)) y z) ((x*y)*z)) = ((y*(K (b x (1:X)) x))*z) :=
  (Eq.trans (e9848 x y z) (congrArg (fun j : X => (j*z)) (e1542 x y)))
theorem e9850 [Identities X] (x y : X) : (b (b (b (x*(b y (1:X))) (1:X)) (1:X)) (((s x y)*y)*(b y (1:X)))) = ((y*(K (b (s x y) (1:X)) (s x y)))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((s x y)*y)*(b y (1:X))))) (e9845 x y))) (e9849 (s x y) y (b y (1:X))))
theorem e9851 [Identities X] (x y : X) : (b (b (b (x*(b y (1:X))) (1:X)) (1:X)) (x*(b y (1:X)))) = ((y*(K (b (s x y) (1:X)) (s x y)))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b (x*(b y (1:X))) (1:X)) (1:X)) (j*(b y (1:X))))) (e17 x y))) (e9850 x y))
theorem e9852 [Identities X] (x y : X) : ((x*(K (b (s y x) (1:X)) (s y x)))*(b x (1:X))) = (K (b (y*(b x (1:X))) (1:X)) (y*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (e9851 y x)) (e977 (y*(b x (1:X)))))
theorem e9853 [Identities X] (x y : X) : ((x*(K (b (s y x) (1:X)) (s y x)))*(b x (1:X))) = (K (b y x) (y*(b x (1:X)))) :=
  (Eq.trans (e9852 x y) (e9844 y x))
theorem e9854 [Identities X] (x y : X) : ((x*(K (b y x) (b x y)))*(b x (1:X))) = (K (b y x) (y*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b x (1:X)))) (e4701 y x))) (e9853 x y))
theorem e9855 [Identities X] (x y z : X) : (T x (K (b y z) (b z y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e818 y z))) (e577 x (b y z)))
theorem e9856 [Identities X] (x y z : X) : ((K (b x y) (b y x))*z) = (z*(K (b x y) (b y x))) :=
  (Eq.symm (e373 (K (b x y) (b y x)) z ((K (b x y) (b y x))*z) (e9855 (((K (b x y) (b y x))*z)*(s (1:X) (K (b x y) (b y x)))) x y)))
theorem e9857 [Identities X] (x y z u : X) : (L x y (K (b z u) (b u z))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e818 z u))) (e1571 x y (b z u)))
theorem e9858 [Identities X] (x y z u : X) : (((K (b x y) (b y x))*z)*u) = ((K (b x y) (b y x))*(z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K (b x y) (b y x))*z)*j)) (e9857 u z x y))) (e37 (K (b x y) (b y x)) z u))
theorem e9859 [Identities X] (x y z u : X) : ((x*(K (b y z) (b z y)))*u) = ((K (b y z) (b z y))*(x*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e9856 y z x))) (e9858 y z x u))
theorem e9860 [Identities X] (x y z : X) : ((x*(K (b y z) (b z y)))*(b x (1:X))) = (K (b y z) (b z y)) :=
  (Eq.symm (e112 (K (b y z) (b z y)) x ((x*(K (b y z) (b z y)))*(b x (1:X))) (Eq.symm (e9859 x y z (b x (1:X))))))
theorem e9861 [Identities X] (x y : X) : (K (b x y) (x*(b y (1:X)))) = (K (b x y) (b y x)) :=
  (Eq.trans (Eq.symm (e9854 y x)) (e9860 y x y))
theorem e9862 [Identities X] (x y : X) : (K (b x (b y (1:X))) (x*(T y (b y (1:X))))) = (K (b x (b y (1:X))) (b (b y (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (b y (1:X))) (x*j))) (Eq.symm (e145 y (1:X))))) (e9861 x (b y (1:X))))
theorem e9863 [Identities X] (x y z : X) : (K x (y*(T z (b z (1:X))))) = (K x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1084 z y))) (e3219 x z (y*(T z (b z (1:X)))))))
theorem e9864 [Identities X] (x y z u : X) : (K (b x (b y (1:X))) (z*(T u (b u (1:X))))) = (K (b x (s (1:X) y)) (z*u)) :=
  (Eq.trans (Eq.symm (e7250 x y (z*(T u (b u (1:X)))))) (e9863 (b x (s (1:X) y)) z u))
theorem e9865 [Identities X] (x y : X) : (K (b x (b y (1:X))) (b (b y (1:X)) x)) = (K (b x (s (1:X) y)) (x*y)) :=
  (Eq.trans (Eq.symm (e9862 x y)) (e9864 x y x y))
theorem e9866 [Identities X] (x y : X) : (K (b x (b y (1:X))) (b (b y (1:X)) x)) = (K (b x (b y (1:X))) (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (b y (1:X))) j)) (e244 y x))) (e5847 x (b y (1:X)) (b y (1:X)) y)))
theorem e9867 [Identities X] (x y : X) : (K (b x (s (1:X) y)) (x*y)) = (K (b x (b y (1:X))) (y*x)) :=
  (Eq.trans (Eq.symm (e9865 x y)) (e9866 x y))
theorem e9868 [Identities X] (x y : X) : (K (b (x*y) (1:X)) (x*y)) = (K (b x (b y (1:X))) (y*x)) :=
  (Eq.trans (e9843 x y) (e9867 x y))
theorem e9869 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) = (K (b x (b (s (K y x) (T x z)) (1:X))) ((s (K y x) (T x z))*x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9840 x y z))) (e9868 x (s (K y x) (T x z))))
theorem e9870 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) = (K (b x ((K x z)*(T x y))) ((s (K y x) (T x z))*x)) :=
  (Eq.trans (e9869 x y z) (congrArg (fun j : X => (K (b x j) ((s (K y x) (T x z))*x))) (e9820 y x z)))
theorem e9871 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) = (K ((T (K x z) x)*(K x y)) ((s (K y x) (T x z))*x)) :=
  (Eq.trans (e9870 x y z) (congrArg (fun j : X => (K j ((s (K y x) (T x z))*x))) (e2713 x (K x z) y)))
theorem e9872 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) = (K ((K x z)*(K x y)) ((s (K y x) (T x z))*x)) :=
  (Eq.trans (e9871 x y z) (congrArg (fun j : X => (K (j*(K x y)) ((s (K y x) (T x z))*x))) (e1888 x z)))
theorem e9873 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) = (K ((K x z)*(K x y)) ((K y x)*(K z x))) :=
  (Eq.trans (e9872 x y z) (congrArg (fun j : X => (K ((K x z)*(K x y)) j)) (e2709 (K y x) x z)))
theorem e9874 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) = (1:X) :=
  (Eq.trans (e9873 x y z) (e9814 x z y))
theorem e9875 [Identities X] (x y z : X) : (K ((b x (K x y))*(T x z)) (b (T x z) (b (b x (1:X)) (K y x)))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b (T x z) (b (b x (1:X)) (K y x))))) (e9795 x y z))) (e9874 x y z))
theorem e9876 [Identities X] (x y : X) : (L (b (b (b x y) (1:X)) (1:X)) x (s (1:X) x)) = (b (b ((s (1:X) x)*y) (1:X)) (1:X)) :=
  (Eq.trans (e5805 (b x y) x (s (1:X) x)) (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e428 x y)))
theorem e9877 [Identities X] (x y : X) : (b (s (1:X) x) (b (b ((s (1:X) x)*y) (1:X)) (1:X))) = (x*(b (b (b x y) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e9876 x y))) (e274 x (b (b (b x y) (1:X)) (1:X))))
theorem e9878 [Identities X] (x y : X) : (b (s (1:X) x) (b (b ((s (1:X) x)*y) (1:X)) (1:X))) = (y*(K (b x y) (b y x))) :=
  (Eq.symm (Eq.trans (e1541 y x) (Eq.symm (e9877 x y))))
theorem e9879 [Identities X] (x y z u w v5 v6 : X) : (K (b (b (x*y) z) (1:X)) (L (b y (b x z)) u w)) = (K (b (b y (b x z)) (1:X)) (L (b y (b x z)) v5 v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) (L (b y (b x z)) u w))) (e212 y x z))) (e3440 (b y (b x z)) y x u w v5 v6))
theorem e9880 [Identities X] (x y z u w : X) : (K (b (b x (b y z)) (1:X)) (L (b x (b y z)) u w)) = (K (b (b (y*x) z) (1:X)) (b (y*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b (y*x) z) (1:X)) j)) (e212 x y z))) (e9879 y x z x y u w)))
theorem e9881 [Identities X] (x y z u w : X) : (K (b (b x (b y z)) (1:X)) (L (b x (b y z)) u w)) = (K (b z (y*x)) (b (y*x) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9880 x y z u w))) (e345 (y*x) z))
theorem e9882 [Identities X] (x y z : X) : (K (b (b x (b y z)) (1:X)) (b (y*x) z)) = (K (b z (y*x)) (b (y*x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b x (b y z)) (1:X)) j)) (e212 x y z))) (e9881 x y z x y))
theorem e9883 [Identities X] (x y z : X) : (b (b x (y*z)) (b (b (b x (y*z)) (1:X)) (1:X))) = (K (b x (y*z)) (b z (b y x))) :=
  (Eq.symm (Eq.trans (e2348 (b x (y*z)) (b z (b y x))) (congrArg (fun j : X => (b (b x (y*z)) j)) (e5932 x y z))))
theorem e9884 [Identities X] (x y z : X) : (K (b x (y*z)) (b (b x (y*z)) (1:X))) = (K (b x (y*z)) (b z (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9883 x y z)) (e572 (b x (y*z)))))
theorem e9885 [Identities X] (x y z : X) : (K (b x (y*z)) (b (y*z) x)) = (K (b x (y*z)) (b z (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9884 x y z)) (e818 x (y*z))))
theorem e9886 [Identities X] (x y z : X) : (K (b (b x (b y z)) (1:X)) (b (y*x) z)) = (K (b z (y*x)) (b x (b y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9882 x y z))) (e9885 z y x))
theorem e9887 [Identities X] (x y z : X) : (b x (b (b (x*y) z) z)) = (y*(K (b (b y (b x (1:X))) (1:X)) (b (x*y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e145 (x*y) z))) (e3111 x y (b (x*y) z)))
theorem e9888 [Identities X] (x y : X) : (x*(K (b (1:X) (y*x)) (b x (b y (1:X))))) = (b y (b (b (y*x) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (e9887 y x (1:X)) (congrArg (fun j : X => (x*j)) (e9886 x y (1:X)))))
theorem e9889 [Identities X] (x y : X) : (x*(K (y*x) (b x (b y (1:X))))) = (b y (b (b (y*x) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K j (b x (b y (1:X)))))) (e10 (y*x)))) (e9888 x y))
theorem e9890 [Identities X] (x y : X) : (K ((s (1:X) x)*y) (b y (b (s (1:X) x) (1:X)))) = (K (b x y) (b y x)) :=
  (e2 y (K (b x y) (b y x)) (b (s (1:X) x) (b (b ((s (1:X) x)*y) (1:X)) (1:X))) (K ((s (1:X) x)*y) (b y (b (s (1:X) x) (1:X)))) (Eq.symm (e9878 x y)) (e9889 y (s (1:X) x)))
theorem e9891 [Identities X] (x y : X) : (K ((s (1:X) x)*y) (b y x)) = (K (b x y) (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((s (1:X) x)*y) (b y j))) (e97 (1:X) x))) (e9890 x y))
theorem e9892 [Identities X] (x y : X) : (K (b (b x (1:X)) y) (b y (b x (1:X)))) = (K (x*y) (b y (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*y) (b y (b x (1:X))))) (e165 (1:X) x))) (e9891 (b x (1:X)) y)))
theorem e9893 [Identities X] (x y : X) : (b (b x y) (K (b x y) (b y x))) = (s (1:X) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e818 x y))) (e1013 (b x y)))
theorem e9894 [Identities X] (x y : X) : (b (b (b x (1:X)) y) (K (x*y) (b y (b x (1:X))))) = (s (1:X) (b (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x (1:X)) y) j)) (e9892 x y))) (e9893 (b x (1:X)) y))
theorem e9895 [Identities X] (x y z : X) : (b (b (b (b x (K x y)) (1:X)) (T x z)) (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (K x y)) (1:X))))) = (s (1:X) (b (b (b x (K x y)) (1:X)) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b (b x (K x y)) (1:X)) (T x z)) (K j (b (T x z) (b (b x (K x y)) (1:X)))))) (Eq.symm (e9795 x y z)))) (e9894 (b x (K x y)) (T x z)))
theorem e9896 [Identities X] (x y z : X) : (b (b (b (b x (1:X)) (K y x)) (T x z)) (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (K x y)) (1:X))))) = (s (1:X) (b (b (b x (K x y)) (1:X)) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (T x z)) (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (K x y)) (1:X)))))) (e9767 x y))) (e9895 x y z))
theorem e9897 [Identities X] (x y z : X) : (b ((b x (K x y))*(T x z)) (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (K x y)) (1:X))))) = (s (1:X) (b (b (b x (K x y)) (1:X)) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K (b (b (b x (1:X)) (K y x)) (T x z)) (b (T x z) (b (b x (K x y)) (1:X)))))) (e9795 x y z))) (e9896 x y z))
theorem e9898 [Identities X] (x y z : X) : (b ((b x (K x y))*(T x z)) (K ((b x (K x y))*(T x z)) (b (T x z) (b (b x (K x y)) (1:X))))) = (s (1:X) (b (b (b x (K x y)) (1:X)) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (K x y))*(T x z)) (K j (b (T x z) (b (b x (K x y)) (1:X)))))) (e9795 x y z))) (e9897 x y z))
theorem e9899 [Identities X] (x y z : X) : (b ((b x (K x y))*(T x z)) (K ((b x (K x y))*(T x z)) (b (T x z) (b (b x (1:X)) (K y x))))) = (s (1:X) (b (b (b x (K x y)) (1:X)) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (K x y))*(T x z)) (K ((b x (K x y))*(T x z)) (b (T x z) j)))) (e9767 x y))) (e9898 x y z))
theorem e9900 [Identities X] (x y z : X) : (s (1:X) (b (b (b x (K x y)) (1:X)) (T x z))) = (b ((b x (K x y))*(T x z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (K x y))*(T x z)) j)) (e9875 x y z))) (e9899 x y z)))
theorem e9901 [Identities X] (x y z : X) : (s (1:X) (b (b (b x (K x y)) (1:X)) (T x z))) = (x*(s (K y x) (T x z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9900 x y z))) (e9836 x y z))
theorem e9902 [Identities X] (x y z : X) : (s (1:X) (b (b (b x (1:X)) (K y x)) (T x z))) = (x*(s (K y x) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (b j (T x z)))) (e9767 x y))) (e9901 x y z))
theorem e9903 [Identities X] (x y z : X) : (s (1:X) ((b x (K x y))*(T x z))) = (x*(s (K y x) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e9795 x y z))) (e9902 x y z))
theorem e9904 [Identities X] (x y z : X) : (b (x*(s (K y x) (T x z))) (1:X)) = ((b x (K x y))*(T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e9903 x y z))) (e97 (1:X) ((b x (K x y))*(T x z))))
theorem e9905 [Identities X] (x y z : X) : ((K x y)*(K z y)) = ((K z y)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e7732 z y x))) (e23 (K x y) (K z y)))
theorem e9906 [Identities X] (x y z : X) : (b ((K x y)*(K x z)) (1:X)) = ((K z x)*(K y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9808 x y z))) (e9905 y x z))
theorem e9907 [Identities X] (x y z : X) : (K ((K x y)*(K x z)) (b ((K x y)*(K x z)) (1:X))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K x y)*(K x z)) j)) (Eq.symm (e9906 x y z)))) (e9814 x y z))
theorem e9908 [Identities X] (x y z : X) : (K (b ((K x y)*(K x z)) (1:X)) ((K x y)*(K x z))) = (b (1:X) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e9907 x y z))) (e1087 ((K x y)*(K x z)))))
theorem e9909 [Identities X] (x y z : X) : (K (b ((K x y)*(K x z)) (1:X)) ((K x y)*(K x z))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e9908 x y z))) (e10 (1:X)))
theorem e9910 [Identities X] (x y z u : X) : (L (x*(1:X)) ((K y z)*(K y u)) (b ((K y z)*(K y u)) (1:X))) = ((b ((K y z)*(K y u)) (1:X))*(((K y z)*(K y u))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) ((K y z)*(K y u)) (b ((K y z)*(K y u)) (1:X)))) (e9909 y z u))) (e1858 x ((K y z)*(K y u))))
theorem e9911 [Identities X] (x y z u : X) : ((b ((K x y)*(K x z)) (1:X))*(((K x y)*(K x z))*u)) = (L u ((K x y)*(K x z)) (b ((K x y)*(K x z)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j ((K x y)*(K x z)) (b ((K x y)*(K x z)) (1:X)))) (e11 u))) (e9910 u x y z)))
theorem e9912 [Identities X] (x y z u : X) : ((b ((K x y)*(K x z)) (1:X))*(((K x y)*(K x z))*u)) = (L u ((K x y)*(K x z)) ((K y x)*(K z x))) :=
  (Eq.trans (e9911 x y z u) (congrArg (fun j : X => (L u ((K x y)*(K x z)) j)) (e9808 x y z)))
theorem e9913 [Identities X] (x y z u : X) : (((K x y)*(K z y))*(((K y x)*(K y z))*u)) = (L u ((K y x)*(K y z)) ((K x y)*(K z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(((K y x)*(K y z))*u))) (e9808 y x z))) (e9912 y x z u))
theorem e9914 [Identities X] (x y z u : X) : (((K x y)*(K z y))*((K y x)*((K y z)*u))) = (L u ((K y x)*(K y z)) ((K x y)*(K z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(K z y))*j)) (e9802 y x z u))) (e9913 x y z u))
theorem e9915 [Identities X] (x y z u : X) : (s ((K x y)*z) ((K y u)*((K x y)*z))) = (R (K u y) (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x y)*z) j)) (e6149 y u x z))) (e7073 (K x y) z y u))
theorem e9916 [Identities X] (x y z u : X) : (R (K x y) (K z y) u) = (K x y) :=
  (Eq.trans (Eq.symm (e9915 z y u x)) (e2831 ((K z y)*u) y x))
theorem e9917 [Identities X] (x y z u : X) : ((K x y)*((K z x)*((K y x)*u))) = ((K z x)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((K z x)*j))) (e2524 x y u))) (e6147 x y z u))
theorem e9918 [Identities X] (x y z u : X) : ((K x y)*((K z y)*u)) = ((K z y)*((K x y)*u)) :=
  (e2616 y x ((K z y)*((K x y)*u)) ((K z y)*u) (e9917 y x z u))
theorem e9919 [Identities X] (x y z u : X) : (((s ((K x y)*((K z y)*u)) ((K z y)*u))*(K z y))*u) = ((K z y)*((R (K x y) (K z y) u)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s j ((K z y)*u))*(K z y))*u)) (e9918 z y x u))) (e7081 (K z y) (K x y) u))
theorem e9920 [Identities X] (x y z u : X) : ((K x y)*((R (K z y) (K x y) u)*u)) = (((K z y)*(K x y))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(K x y))*u)) (e15 (K z y) ((K x y)*u)))) (e9919 z y x u)))
theorem e9921 [Identities X] (x y z u : X) : (((K x y)*(K z y))*u) = ((K z y)*((K x y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z y)*(j*u))) (e9916 x y z u))) (e9920 z y x u)))
theorem e9922 [Identities X] (x y z u : X) : ((K x y)*((K z y)*((K y z)*((K y x)*u)))) = (L u ((K y z)*(K y x)) ((K z y)*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9914 z y x u)) (e9921 z y x ((K y z)*((K y x)*u)))))
theorem e9923 [Identities X] (x y z u : X) : (L x ((K y z)*(K y u)) ((K z y)*(K u y))) = ((K u y)*((K y u)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K u y)*j)) (e2615 z y ((K y u)*x)))) (e9922 u y z x)))
theorem e9924 [Identities X] (x y z u : X) : (L x ((K y z)*(K y u)) ((K z y)*(K u y))) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e9923 x y z u))) (e2615 u y x))
theorem e9925 [Identities X] (x y z u : X) : (L x ((K (b y (1:X)) y)*z) u) = (L x z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j u)) (Eq.symm (e579 y z)))) (e8389 x z y u))
theorem e9926 [Identities X] (x y z u w : X) : (L x ((b y (K y z))*(T y u)) w) = (L x ((K y z)*(K y u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j w)) (e9831 y z u))) (e9925 x y ((K y z)*(K y u)) w))
theorem e9927 [Identities X] (x y z : X) : (b (s (x*(s y z)) x) (z*(s (x*(b z y)) x))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*(s y z)) x) (z*j))) (e67 x y z))) (e5766 (s (x*(s y z)) x) z))
theorem e9928 [Identities X] (x y z : X) : (b (s (x*(s y (s y z))) x) ((s y z)*(s (x*z) x))) = (s y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*(s y (s y z))) x) ((s y z)*(s (x*j) x)))) (e97 y z))) (e9927 x y (s y z)))
theorem e9929 [Identities X] (x y z : X) : (b (s (x*(s y (s y (T z x)))) x) ((s y (T z x))*z)) = (s y (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*(s y (s y (T z x)))) x) ((s y (T z x))*j))) (e65 x z))) (e9928 x y (T z x)))
theorem e9930 [Identities X] (x y : X) : (b (s (x*(s (1:X) (s (1:X) (T y x)))) x) (s y (T y x))) = (s (1:X) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*(s (1:X) (s (1:X) (T y x)))) x) j)) (e394 y x))) (e9929 x (1:X) y))
theorem e9931 [Identities X] (x y : X) : (b (s (x*(T (s (1:X) (s (1:X) y)) x)) x) (s y (T y x))) = (s (1:X) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*j) x) (s y (T y x)))) (e1124 y x))) (e9930 x y))
theorem e9932 [Identities X] (x y : X) : (b (s (1:X) (s (1:X) x)) (s x (T x y))) = (s (1:X) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s x (T x y)))) (e65 y (s (1:X) (s (1:X) x))))) (e9931 y x))
theorem e9933 [Identities X] (x y : X) : (b (s (1:X) (s (1:X) x)) (K y x)) = (s (1:X) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s (1:X) x)) j)) (Eq.symm (e3296 y x)))) (e9932 x y))
theorem e9934 [Identities X] (x y : X) : (s (K x y) (s (1:X) (T y x))) = (s (1:X) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K x y) j)) (e9933 y x))) (e165 (K x y) (s (1:X) (s (1:X) y))))
theorem e9935 [Identities X] (x y : X) : (s (K x y) (s (K x y) y)) = (s (1:X) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K x y) j)) (Eq.symm (e3464 x y)))) (e9934 x y))
theorem e9936 [Identities X] (x y z : X) : (b (T (s (1:X) (s (1:X) x)) y) (K z x)) = (s (K z x) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j y) (K z x))) (e9935 z x))) (e3847 (K z x) x y))
theorem e9937 [Identities X] (x y z : X) : ((b (b x (1:X)) (1:X))*(b (T x y) z)) = (x*(b (T (s (1:X) (s (1:X) x)) y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x (1:X)) (1:X))*j)) (e1968 x y z))) (e1826 x (b (T (s (1:X) (s (1:X) x)) y) z)))
theorem e9938 [Identities X] (x y z : X) : (x*(b (T x y) (K z x))) = ((K z x)*(K y x)) :=
  (Eq.trans (e2523 x y (K z x)) (e9905 y x z))
theorem e9939 [Identities X] (x y z u : X) : (L x y ((K (b z (1:X)) z)*u)) = (L x y u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e579 z u)))) (e1802 x y u z))
theorem e9940 [Identities X] (x y z u : X) : (L x y ((b (b z (1:X)) (1:X))*u)) = (L x y (z*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e1825 z u))) (e9939 x y z ((b (b z (1:X)) (1:X))*u))))
theorem e9941 [Identities X] (x y z u w : X) : (L x y ((b (b z (1:X)) (1:X))*(b (T z u) (K w z)))) = (L x y ((K w z)*(K u z))) :=
  (Eq.trans (e9940 x y z (b (T z u) (K w z))) (congrArg (fun j : X => (L x y j)) (e9938 z u w)))
theorem e9942 [Identities X] (x y z u w : X) : (L x y (z*(b (T (s (1:X) (s (1:X) z)) u) (K w z)))) = (L x y ((K w z)*(K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e9937 z u (K w z)))) (e9941 x y z u w))
theorem e9943 [Identities X] (x y z u w : X) : (L x y (z*(s (K u z) (T z w)))) = (L x y ((K u z)*(K w z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y (z*j))) (e9936 z w u))) (e9942 x y z w u))
theorem e9944 [Identities X] (x y z : X) : (L x (K y z) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (K y z) j)) (e2343 y (1:X)))) (e5410 x y z (1:X) (1:X)))
theorem e9945 [Identities X] (x y : X) : (L (b (K x (b x (1:X))) y) (K x (b x (1:X))) x) = (b (T x (b x (1:X))) (x*y)) :=
  (Eq.trans (e209 (K x (b x (1:X))) y x) (congrArg (fun j : X => (b j (x*y))) (e574 x)))
theorem e9946 [Identities X] (x y z : X) : (b (T x (b x y)) (x*z)) = (x*(b (b (b x y) y) z)) :=
  (Eq.trans (e416 x (b x y) z) (congrArg (fun j : X => (x*(b j z))) (e145 x y)))
theorem e9947 [Identities X] (x y : X) : (L (b (K x (b x (1:X))) y) (K x (b x (1:X))) x) = (x*(b (b (b x (1:X)) (1:X)) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9945 x y))) (e9946 x (1:X) y))
theorem e9948 [Identities X] (x y : X) : (x*(b (b (b x (1:X)) (1:X)) y)) = (b (K x (b x (1:X))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9944 (b (K x (b x (1:X))) y) x (b x (1:X)))) (e9947 x y)))
theorem e9949 [Identities X] (x y : X) : (b (K x (b x (1:X))) y) = (y*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (1:X)) x))) (e3 (K x (b x (1:X))) y))) (e2173 x (b (K x (b x (1:X))) y))))
theorem e9950 [Identities X] (x y : X) : (x*(b (b (b x (1:X)) (1:X)) y)) = (y*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9948 x y))) (e9949 x y))
theorem e9951 [Identities X] (x y z : X) : (x*(K (b y (1:X)) y)) = (y*z) → (b (b (b y (1:X)) (1:X)) x) = z :=
  fun h1 => (e24 y (b (b (b y (1:X)) (1:X)) x) z (Eq.trans (e9950 y x) h1))
theorem e9952 [Identities X] (x y : X) : ((L x (b (b (b y (1:X)) (1:X)) (1:X)) (b (b y (1:X)) (1:X)))*(K (b y (1:X)) y)) = (y*((b (b (b y (1:X)) (1:X)) (1:X))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e247 (b (b y (1:X)) (1:X)) x))) (e9950 y (L x (b (b (b y (1:X)) (1:X)) (1:X)) (b (b y (1:X)) (1:X))))))
theorem e9953 [Identities X] (x y : X) : ((L x (b y (1:X)) (b (b y (1:X)) (1:X)))*(K (b y (1:X)) y)) = (y*((b (b (b y (1:X)) (1:X)) (1:X))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y (1:X)) y))) (e1856 x (b y (1:X))))) (e9952 x y))
theorem e9954 [Identities X] (x y : X) : ((L x (b y (1:X)) y)*(K (b y (1:X)) y)) = (y*((b (b (b y (1:X)) (1:X)) (1:X))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y (1:X)) y))) (e1803 x (b y (1:X)) y))) (e9953 x y))
theorem e9955 [Identities X] (x y : X) : (b (b (b x (1:X)) (1:X)) (L y (b x (1:X)) x)) = ((b (b (b x (1:X)) (1:X)) (1:X))*y) :=
  (e9951 (L y (b x (1:X)) x) x ((b (b (b x (1:X)) (1:X)) (1:X))*y) (e9954 y x))
theorem e9956 [Identities X] (x y z u : X) : (b (b ((b x (K x y))*(T x z)) (1:X)) (L u (b (x*(s (K y x) (T x z))) (1:X)) (x*(s (K y x) (T x z))))) = ((b (b (b (x*(s (K y x) (T x z))) (1:X)) (1:X)) (1:X))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (1:X)) (L u (b (x*(s (K y x) (T x z))) (1:X)) (x*(s (K y x) (T x z)))))) (e9904 x y z))) (e9955 (x*(s (K y x) (T x z))) u))
theorem e9957 [Identities X] (x y z u : X) : (b (x*(s (K y x) (T x z))) (L u (b (x*(s (K y x) (T x z))) (1:X)) (x*(s (K y x) (T x z))))) = ((b (b (b (x*(s (K y x) (T x z))) (1:X)) (1:X)) (1:X))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L u (b (x*(s (K y x) (T x z))) (1:X)) (x*(s (K y x) (T x z)))))) (e9836 x y z))) (e9956 x y z u))
theorem e9958 [Identities X] (x y z u : X) : (b (x*(s (K y x) (T x z))) (L u ((b x (K x y))*(T x z)) (x*(s (K y x) (T x z))))) = ((b (b (b (x*(s (K y x) (T x z))) (1:X)) (1:X)) (1:X))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s (K y x) (T x z))) (L u j (x*(s (K y x) (T x z)))))) (e9904 x y z))) (e9957 x y z u))
theorem e9959 [Identities X] (x y z u : X) : (b (x*(s (K y x) (T x z))) (L u ((b x (K x y))*(T x z)) ((K y x)*(K z x)))) = ((b (b (b (x*(s (K y x) (T x z))) (1:X)) (1:X)) (1:X))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s (K y x) (T x z))) j)) (e9943 u ((b x (K x y))*(T x z)) x y z))) (e9958 x y z u))
theorem e9960 [Identities X] (x y z u : X) : (b (x*(s (K y x) (T x z))) (L u ((K x y)*(K x z)) ((K y x)*(K z x)))) = ((b (b (b (x*(s (K y x) (T x z))) (1:X)) (1:X)) (1:X))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s (K y x) (T x z))) j)) (e9926 u x y z ((K y x)*(K z x))))) (e9959 x y z u))
theorem e9961 [Identities X] (x y z u : X) : ((b (b (b (x*(s (K y x) (T x z))) (1:X)) (1:X)) (1:X))*u) = (b (x*(s (K y x) (T x z))) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s (K y x) (T x z))) j)) (e9924 u x y z))) (e9960 x y z u)))
theorem e9962 [Identities X] (x y z u : X) : ((b (b ((b x (K x y))*(T x z)) (1:X)) (1:X))*u) = (b (x*(s (K y x) (T x z))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b j (1:X)) (1:X))*u)) (e9904 x y z))) (e9961 x y z u))
theorem e9963 [Identities X] (x y z u : X) : ((b (x*(s (K y x) (T x z))) (1:X))*u) = (b (x*(s (K y x) (T x z))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*u)) (e9836 x y z))) (e9962 x y z u))
theorem e9964 [Identities X] (x y z u : X) : (b (x*(s (K y x) (T x z))) u) = (((b x (K x y))*(T x z))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e9904 x y z))) (e9963 x y z u)))
theorem e9965 [Identities X] (x y z u : X) : (L (b (x*(s (K y x) (T x z))) u) (b (T x z) (b (b x (1:X)) (K y x))) (T x z)) = (b (b (b x (1:X)) (K y x)) ((T x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j u) (b (T x z) (b (b x (1:X)) (K y x))) (T x z))) (e9740 x z y))) (e215 (T x z) (b (b x (1:X)) (K y x)) u))
theorem e9966 [Identities X] (x y z u : X) : (L (((b x (K x y))*(T x z))*u) (b (T x z) (b (b x (1:X)) (K y x))) (T x z)) = (b (b (b x (1:X)) (K y x)) ((T x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (T x z) (b (b x (1:X)) (K y x))) (T x z))) (e9964 x y z u))) (e9965 x y z u))
theorem e9967 [Identities X] (x y z u : X) : (L (((b x (K x y))*(T x z))*u) (x*(s (K y x) (T x z))) (T x z)) = (b (b (b x (1:X)) (K y x)) ((T x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (((b x (K x y))*(T x z))*u) j (T x z))) (e9740 x z y))) (e9966 x y z u))
theorem e9968 [Identities X] (x y z u : X) : (L x (T y z) (K y u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (T y z) j)) (e2600 y z u))) (e4101 x (T y z) (T u z)))
theorem e9969 [Identities X] (x y z : X) : (b ((K x y)*(T x z)) (1:X)) = (b (T x z) (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9968 (b (T x z) (K y x)) x z y)) (e9806 (T x z) y x)))
theorem e9970 [Identities X] (x y z : X) : (b ((K x y)*(T x z)) (1:X)) = (b (T x y) (K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e4925 x z y))) (e9969 x z y))
theorem e9971 [Identities X] (x y z u : X) : (L x (y*(s (1:X) z)) u) = (L x (y*(b z (1:X))) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j u)) (e832 y z))) (e8389 x (y*(s (1:X) z)) z u)))
theorem e9972 [Identities X] (x y z u w v5 : X) : (L x (y*(b ((K z u)*(T z w)) (1:X))) v5) = (L x (y*(s (K u z) (T z w))) v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (y*j) v5)) (e9816 z u w))) (e9971 x y ((K z u)*(T z w)) v5)))
theorem e9973 [Identities X] (x y z u w v5 : X) : (L x (y*(s (K z u) (T u w))) v5) = (L x (y*(b (T u z) (K w u))) v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (y*j) v5)) (e9970 u z w))) (e9972 x y u z w v5)))
theorem e9974 [Identities X] (x y z u : X) : (L (((b x (K x y))*(T x z))*u) (x*(b (T x y) (K z x))) (T x z)) = (b (b (b x (1:X)) (K y x)) ((T x z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9967 x y z u)) (e9973 (((b x (K x y))*(T x z))*u) x y x z (T x z))))
theorem e9975 [Identities X] (x y z u : X) : (L (((b x (K x y))*(T x z))*u) ((K y x)*(K z x)) (T x z)) = (b (b (b x (1:X)) (K y x)) ((T x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (((b x (K x y))*(T x z))*u) j (T x z))) (e2523 x y (K z x)))) (e9974 x y z u))
theorem e9976 [Identities X] (x y z : X) : (b (T x y) (s (z*x) z)) = (x*(b (T x y) (K z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (Eq.symm (e2350 z x)))) (e416 x y (K z x)))
theorem e9977 [Identities X] (x y z : X) : (b (T x y) (s (z*x) z)) = ((K z x)*(K y x)) :=
  (Eq.trans (e9976 x y z) (e9938 x y z))
theorem e9978 [Identities X] (x y z u : X) : (b (s (x*y) x) ((T y z)*(((K x y)*(K z y))*u))) = (L u (b (T y z) (s (x*y) x)) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*y) x) ((T y z)*(j*u)))) (e9977 y z x))) (e1253 (s (x*y) x) (T y z) u))
theorem e9979 [Identities X] (x y z u : X) : (b (s (x*y) x) ((T y z)*((K z y)*((K x y)*u)))) = (L u (b (T y z) (s (x*y) x)) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*y) x) ((T y z)*j))) (e9921 x y z u))) (e9978 x y z u))
theorem e9980 [Identities X] (x y z u : X) : (L x (b (T y z) (s (u*y) u)) (T y z)) = (b (s (u*y) u) (y*((K u y)*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (u*y) u) j)) (e3937 y z ((K u y)*x)))) (e9979 u y z x)))
theorem e9981 [Identities X] (x y z : X) : (b (s (x*y) x) (y*z)) = ((K y x)*z) :=
  (Eq.trans (e6804 x y z) (e2768 y x z))
theorem e9982 [Identities X] (x y z u : X) : (L x (b (T y z) (s (u*y) u)) (T y z)) = ((K y u)*((K u y)*x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9980 x y z u))) (e9981 u y ((K u y)*x)))
theorem e9983 [Identities X] (x y z u : X) : (L x (b (T y z) (s (u*y) u)) (T y z)) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e9982 x y z u))) (e2615 y u x))
theorem e9984 [Identities X] (x y z u : X) : (L x ((K y z)*(K u z)) (T z u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (T z u))) (e9977 z u y))) (e9983 x z u y))
theorem e9985 [Identities X] (x y z u : X) : (b (b (b x (1:X)) (K y x)) ((T x z)*u)) = (((b x (K x y))*(T x z))*u) :=
  (Eq.trans (Eq.symm (e9975 x y z u)) (e9984 (((b x (K x y))*(T x z))*u) y x z))
theorem e9986 [Identities X] (x y z : X) : (K (b x (y*z)) (T y z)) = (K (b (s x z) y) y) :=
  (Eq.trans (e9528 x y z) (e9481 z y x))
theorem e9987 [Identities X] (x y z : X) : (K (b x (y*z)) (T z y)) = (K (b (s x y) z) z) :=
  (Eq.trans (e9516 x y z y) (e9986 x z y))
theorem e9988 [Identities X] (x y z u : X) : (R x y (K z (T y u))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e2562 z u y))) (e2375 x y (T z u)))
theorem e9989 [Identities X] (x y z u : X) : ((x*y)*(K z (T y u))) = (x*(y*(K z (T y u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(K z (T y u))))) (e9988 x y z u))) (e72 x y (K z (T y u)))))
theorem e9990 [Identities X] (x y z u : X) : ((x*y)*(K (b z (x*y)) u)) = (x*(y*(K (b (b x z) y) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e3136 x z y u))) (e37 x y (K (b (b x z) y) u)))
theorem e9991 [Identities X] (x y z u : X) : (K (b (b x y) z) (T z u)) = (K (b y (x*z)) (T z u)) :=
  (Eq.symm (e2 (x*z) (K (b (b x y) z) (T z u)) (x*(z*(K (b (b x y) z) (T z u)))) (K (b y (x*z)) (T z u)) (e9989 x z (b (b x y) z) u) (e9990 x z y (T z u))))
theorem e9992 [Identities X] (x y z : X) : (K (b (b x y) z) (T z x)) = (K (b (s y x) z) z) :=
  (Eq.trans (e9991 x y z x) (e9987 y x z))
theorem e9993 [Identities X] (x y z : X) : (K (b (s (x*y) x) z) z) = (K (b y z) (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) (T z x))) (e9 x y))) (e9992 x (x*y) z)))
theorem e9994 [Identities X] (x y z : X) : (K (b (s (x*y) x) z) z) = (K (z*(b y (K y x))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (z*j) z)) (e2604 x y))) (e3715 z (s (x*y) x))))
theorem e9995 [Identities X] (x y z : X) : (K (x*(b y (K y z))) x) = (K (b y x) (T x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9993 z y x)) (e9994 z y x)))
theorem e9996 [Identities X] (x y z : X) : (K ((b x (K x y))*z) z) = (K (b x z) (T z y)) :=
  (Eq.trans (e5463 (b x (K x y)) z) (e9995 z x y))
theorem e9997 [Identities X] (x y z u : X) : (K ((b (x*(K y x)) (1:X))*z) u) = (K ((s (K x y) x)*z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) u)) (e3649 x y))) (e3704 (x*(K y x)) z u)))
theorem e9998 [Identities X] (x y z u : X) : (K ((s (K x y) x)*z) u) = (K ((b x (K x y))*z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) u)) (e4627 x y))) (e9997 x y z u)))
theorem e9999 [Identities X] (x y z : X) : (K x ((T y (b y (1:X)))*z)) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e941 z y))) (e3219 x (s z (y*z)) (y*z)))
theorem e10000 [Identities X] (x y : X) : (K (T x (b x (1:X))) y) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (Eq.symm (e145 x (1:X))))) (e1141 x y))
theorem e10001 [Identities X] (x y : X) : (T (b (b x (1:X)) (K y x)) y) = (T x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e6954 x y))) (e2979 x y (b x (1:X))))
theorem e10002 [Identities X] (x y z : X) : ((b x (1:X))*(y*(T (b (b x (1:X)) (1:X)) z))) = ((s (1:X) x)*(y*(T x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e9830 x y z))) (e1821 x (y*(T (b (b x (1:X)) (1:X)) z)))))
theorem e10003 [Identities X] (x y z : X) : ((b (x*(K y x)) (1:X))*(z*(T (b (b (x*(K y x)) (1:X)) (1:X)) y))) = ((s (1:X) (x*(K y x)))*(z*x)) :=
  (Eq.trans (e10002 (x*(K y x)) z y) (congrArg (fun j : X => ((s (1:X) (x*(K y x)))*(z*j))) (e2592 x y)))
theorem e10004 [Identities X] (x y z : X) : ((b x (K x y))*(z*(T (b (b (x*(K y x)) (1:X)) (1:X)) y))) = ((s (1:X) (x*(K y x)))*(z*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(T (b (b (x*(K y x)) (1:X)) (1:X)) y)))) (e4627 x y))) (e10003 x y z))
theorem e10005 [Identities X] (x y z : X) : ((b x (K x y))*(z*(T (b (b x (1:X)) (K y x)) y))) = ((s (1:X) (x*(K y x)))*(z*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (K x y))*(z*(T j y)))) (e9768 x y))) (e10004 x y z))
theorem e10006 [Identities X] (x y z : X) : ((b x (K x y))*(z*(T x (b x (1:X))))) = ((s (1:X) (x*(K y x)))*(z*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (K x y))*(z*j))) (e10001 x y))) (e10005 x y z))
theorem e10007 [Identities X] (x y z : X) : ((b x (K x y))*(z*(T x (b x (1:X))))) = ((s (K x y) x)*(z*x)) :=
  (Eq.trans (e10006 x y z) (congrArg (fun j : X => (j*(z*x))) (e3649 x y)))
theorem e10008 [Identities X] (x y z : X) : ((s (K x y) x)*((z*(K (T x (b x (1:X))) z))*x)) = ((b x (K x y))*((T x (b x (1:X)))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (K x y))*j)) (e2543 z (T x (b x (1:X)))))) (e10007 x y (z*(K (T x (b x (1:X))) z)))))
theorem e10009 [Identities X] (x y z : X) : ((b x (K x y))*((T x (b x (1:X)))*z)) = ((s (K x y) x)*((z*(K x z))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) x)*((z*j)*x))) (e10000 x z))) (e10008 x y z)))
theorem e10010 [Identities X] (x y z : X) : ((b x (K x y))*((T x (b x (1:X)))*z)) = ((s (K x y) x)*(x*z)) :=
  (Eq.trans (e10009 x y z) (congrArg (fun j : X => ((s (K x y) x)*j)) (e2543 z x)))
theorem e10011 [Identities X] (x y : X) : ((b (b x (1:X)) y)*(K (x*y) y)) = (T (b (b x (1:X)) y) y) :=
  (Eq.symm (Eq.trans (e2349 (b (b x (1:X)) y) y) (congrArg (fun j : X => ((b (b x (1:X)) y)*j)) (e5461 x y))))
theorem e10012 [Identities X] (x y z : X) : ((b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z))*(K ((s (K x y) x)*(x*z)) ((T x (b x (1:X)))*z))) = (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z))*(K j ((T x (b x (1:X)))*z)))) (e10010 x y z))) (e10011 (b x (K x y)) ((T x (b x (1:X)))*z)))
theorem e10013 [Identities X] (x y z : X) : ((b (b (b x (1:X)) (K y x)) ((T x (b x (1:X)))*z))*(K ((s (K x y) x)*(x*z)) ((T x (b x (1:X)))*z))) = (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j ((T x (b x (1:X)))*z))*(K ((s (K x y) x)*(x*z)) ((T x (b x (1:X)))*z)))) (e9767 x y))) (e10012 x y z))
theorem e10014 [Identities X] (x y z : X) : ((((b x (K x y))*(T x (b x (1:X))))*z)*(K ((s (K x y) x)*(x*z)) ((T x (b x (1:X)))*z))) = (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K ((s (K x y) x)*(x*z)) ((T x (b x (1:X)))*z)))) (e9985 x y (b x (1:X)) z))) (e10013 x y z))
theorem e10015 [Identities X] (x y z : X) : (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) = (((K x y)*z)*(K ((s (K x y) x)*(x*z)) ((T x (b x (1:X)))*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*z)*(K ((s (K x y) x)*(x*z)) ((T x (b x (1:X)))*z)))) (e9724 x y))) (e10014 x y z)))
theorem e10016 [Identities X] (x y z : X) : (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) = (((K x y)*z)*(K ((s (K x y) x)*(x*z)) (x*z))) :=
  (Eq.trans (e10015 x y z) (congrArg (fun j : X => (((K x y)*z)*j)) (e9999 ((s (K x y) x)*(x*z)) x z)))
theorem e10017 [Identities X] (x y z : X) : (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) = (((K x y)*z)*(K ((b x (K x y))*(x*z)) (x*z))) :=
  (Eq.trans (e10016 x y z) (congrArg (fun j : X => (((K x y)*z)*j)) (e9998 x y (x*z) (x*z))))
theorem e10018 [Identities X] (x y z : X) : (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) = (((K x y)*z)*(K (b x (x*z)) (T (x*z) y))) :=
  (Eq.trans (e10017 x y z) (congrArg (fun j : X => (((K x y)*z)*j)) (e9996 x y (x*z))))
theorem e10019 [Identities X] (x y z : X) : (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) = (((K x y)*z)*(K z (T (x*z) y))) :=
  (Eq.trans (e10018 x y z) (congrArg (fun j : X => (((K x y)*z)*(K j (T (x*z) y)))) (e9 x z)))
theorem e10020 [Identities X] (x y z : X) : (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) = ((K x y)*(T z (T (x*z) y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10019 x y z))) (e2442 (K x y) z (T (x*z) y)))
theorem e10021 [Identities X] (x y z : X) : (T x (K y (x*z))) = (T x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K y j))) (e9 x z))) (e7845 x y (x*z))))
theorem e10022 [Identities X] (x y z : X) : (T x (K y (x*z))) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10021 x y z))) (e2623 x y z))
theorem e10023 [Identities X] (x y z : X) : (T (T x (K y z)) (x*y)) = (T x (T (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*y))) (e10022 x z y))) (e9746 x z (x*y)))
theorem e10024 [Identities X] (x y z : X) : (T (T x y) (z*x)) = (T (T x y) (x*z)) :=
  (Eq.trans (Eq.symm (e4259 x z y)) (e63 x (x*z) y))
theorem e10025 [Identities X] (x y z : X) : (T (T x (K y z)) (y*x)) = (T x (T (x*y) z)) :=
  (Eq.trans (e10024 x (K y z) y) (e10023 x y z))
theorem e10026 [Identities X] (x y z : X) : ((K x y)*(T z (T (z*x) y))) = ((T z (x*z))*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e10025 z x y))) (e99 (K x y) z (x*z)))
theorem e10027 [Identities X] (x y z : X) : ((K x y)*(T z (T (x*z) y))) = ((T z (x*z))*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e8195 z x y)))) (e10026 x y z))
theorem e10028 [Identities X] (x y z : X) : (T (b (b (b x (K x y)) (1:X)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) = ((T z (x*z))*(K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10020 x y z))) (e10027 x y z))
theorem e10029 [Identities X] (x y z : X) : (T (b (b (b x (1:X)) (K y x)) ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z)) = ((T z (x*z))*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b j ((T x (b x (1:X)))*z)) ((T x (b x (1:X)))*z))) (e9767 x y))) (e10028 x y z))
theorem e10030 [Identities X] (x y z : X) : (T (((b x (K x y))*(T x (b x (1:X))))*z) ((T x (b x (1:X)))*z)) = ((T z (x*z))*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j ((T x (b x (1:X)))*z))) (e9985 x y (b x (1:X)) z))) (e10029 x y z))
theorem e10031 [Identities X] (x y z : X) : (T ((K x y)*z) ((T x (b x (1:X)))*z)) = ((T z (x*z))*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*z) ((T x (b x (1:X)))*z))) (e9724 x y))) (e10030 x y z))
theorem e10032 [Identities X] (x y : X) : ((x*y)*(K x (b x (1:X)))) = ((T x (b x (1:X)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e942 x y)) (e944 x (x*y))))
theorem e10033 [Identities X] (x y z : X) : (T x ((T y (b y (1:X)))*z)) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e10032 y z))) (e2025 x (y*z) y))
theorem e10034 [Identities X] (x y z : X) : (T ((K x y)*z) (x*z)) = ((T z (x*z))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10031 x y z)) (e10033 ((K x y)*z) x z)))
theorem e10035 [Identities X] (x y z : X) : (T ((K x y)*z) (x*z)) = ((T z (z*x))*(K x y)) :=
  (Eq.trans (e10034 x y z) (congrArg (fun j : X => (j*(K x y))) (e2674 z x)))
theorem e10036 [Identities X] (x y z u w : X) : (T ((K x (x*(b y (L y z u))))*w) (x*w)) = ((T w (w*x))*(a u z (K y x))) :=
  (Eq.trans (e10035 x (x*(b y (L y z u))) w) (congrArg (fun j : X => ((T w (w*x))*j)) (e9700 x y z u)))
theorem e10037 [Identities X] (x y z u w : X) : (T ((a x y (K z u))*w) (u*w)) = ((T w (w*u))*(a x y (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*w) (u*w))) (e9700 u z y x))) (e10036 u z y x w))
theorem e10038 [Identities X] (x y z u : X) : (T ((a x y (K z u))*x) (u*x)) = (T x (R (x*u) y z)) :=
  (Eq.trans (e10037 x y z u x) (e9722 x u y z))
theorem e10039 [Identities X] (x y z u : X) : (T (x*(a x y (K z u))) (u*x)) = (T x (R (x*u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (u*x))) (e8514 x y (K z u)))) (e10038 x y z u))
theorem e10040 [Identities X] (x y z u : X) : (T (T x (b (a y z u) x)) (u*x)) = (T x (R (x*u) z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (u*x))) (Eq.symm (e9704 x y z u)))) (e10039 x z y u))
theorem e10041 [Identities X] (x y z u : X) : (T (T x (x*y)) (b (a z u y) x)) = (T x (R (x*y) u z)) :=
  (Eq.trans (e4259 x y (b (a z u y) x)) (e10040 x z u y))
theorem e10042 [Identities X] (x y : X) : (K (T x y) (T y x)) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T y x))) (e1744 x y))) (e2735 x y))
theorem e10043 [Identities X] (x y z u w : X) : (T (T x y) (L (T z x) u w)) = (T (T x (L z u w)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x y) j)) (Eq.symm (e41 z x u w)))) (e2252 x y (L z u w)))
theorem e10044 [Identities X] (x y : X) : (s (T (x*y) y) (T x y)) = (s ((x*y)*y) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (x*y) y) j)) (Eq.symm (e13 x y)))) (e2287 (x*y) y))
theorem e10045 [Identities X] (x y : X) : (s (T (x*y) y) (T x y)) = (y*(K (x*y) y)) :=
  (Eq.trans (e10044 x y) (e2350 (x*y) y))
theorem e10046 [Identities X] (x y z : X) : (K x (T y (b z (1:X)))) = (K x (T y (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4258 y z))) (e3888 x y (b z (1:X)))))
theorem e10047 [Identities X] (x y z : X) : (K x (T y (b z y))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3362 x y z)) (e10046 x y z)))
theorem e10048 [Identities X] (x y z : X) : (s ((K x y)*z) x) = ((K x y)*(s z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x y)*z) j)) (e2891 x (s z x) y))) (e1577 (K x y) z x))
theorem e10049 [Identities X] (x y z : X) : ((b x (s (y*(x*z)) y))*x) = (s (y*(z*x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (y*(j*x)) y)) (e9 x z))) (e6043 y x (x*z))))
theorem e10050 [Identities X] (x y z u : X) : (s ((x*y)*(L (s (b x (z*u)) y) y x)) u) = ((s (x*y) u)*(s (y*(b (s (x*y) u) z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*j) u)) (Eq.symm (e2081 x (z*u) y)))) (e4032 (x*y) y z u))
theorem e10051 [Identities X] (x y z u : X) : ((s (x*y) z)*(s (y*(b (s (x*y) z) u)) y)) = (s (x*(y*(s (b x (u*z)) y))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e37 x y (s (b x (u*z)) y)))) (e10050 x y u z)))
theorem e10052 [Identities X] (x y z : X) : ((b (s (b x (y*x)) z) (s (x*((s (b x (y*x)) z)*z)) x))*(s (b x (y*x)) z)) = ((s (x*z) x)*(s (z*(b (s (x*z) x) y)) z)) :=
  (Eq.symm (Eq.trans (e10051 x z x y) (Eq.symm (e10049 (s (b x (y*x)) z) x z))))
theorem e10053 [Identities X] (x y z : X) : ((b (s (b x (y*x)) z) (s (x*((s (b x (y*x)) z)*z)) x))*(s (b x (y*x)) z)) = ((s (x*z) x)*(s ((K z x)*y) z)) :=
  (Eq.trans (e10052 x y z) (congrArg (fun j : X => ((s (x*z) x)*(s j z))) (e2617 z x y)))
theorem e10054 [Identities X] (x y z : X) : ((b (s (b x (y*x)) z) (s (x*((s (b x (y*x)) z)*z)) x))*(s (b x (y*x)) z)) = ((s (x*z) x)*((K z x)*(s y z))) :=
  (Eq.trans (e10053 x y z) (congrArg (fun j : X => ((s (x*z) x)*j)) (e10048 z x y)))
theorem e10055 [Identities X] (x y z u : X) : (L x (K y z) (s (u*y) u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (s (u*y) u))) (e3587 u y z))) (e9944 x (s (u*y) u) (T z u)))
theorem e10056 [Identities X] (x y z u : X) : (L x (s (y*z) y) (K z u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (s (y*z) y) (K j u))) (e9 y z))) (e8131 x (y*z) y u))
theorem e10057 [Identities X] (x y z : X) : (x*((T y x)*(L z x y))) = (y*(x*(L z (T y x) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e213 y x z (T y x) x)) (e494 y x (L z x y))))
theorem e10058 [Identities X] (x y z u : X) : ((K x y)*((s (z*x) z)*(L u (T (K x y) (s (z*x) z)) (s (z*x) z)))) = ((s (z*x) z)*((T (K x y) (s (z*x) z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (z*x) z)*((T (K x y) (s (z*x) z))*j))) (e10056 u z x y))) (e10057 (s (z*x) z) (K x y) u)))
theorem e10059 [Identities X] (x y z u : X) : ((K x y)*((s (z*x) z)*(L u (T (K x y) (s (z*x) z)) (s (z*x) z)))) = ((s (z*x) z)*((K x y)*u)) :=
  (Eq.trans (e10058 x y z u) (congrArg (fun j : X => ((s (z*x) z)*(j*u))) (e9251 x y z)))
theorem e10060 [Identities X] (x y z u : X) : ((K x y)*((s (z*x) z)*(L u (K x y) (s (z*x) z)))) = ((s (z*x) z)*((K x y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((s (z*x) z)*(L u j (s (z*x) z))))) (e9251 x y z))) (e10059 x y z u))
theorem e10061 [Identities X] (x y z u : X) : ((K x y)*((s (z*x) z)*u)) = ((s (z*x) z)*((K x y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((s (z*x) z)*j))) (e10055 u x y z))) (e10060 x y z u))
theorem e10062 [Identities X] (x y z u : X) : ((K x y)*((s (z*x) z)*u)) = ((T x y)*((K z x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e4572 z x u)))) (e2577 x y ((K z x)*u)))
theorem e10063 [Identities X] (x y z u : X) : ((s (x*y) x)*((K y z)*u)) = ((T y z)*((K x y)*u)) :=
  (Eq.trans (Eq.symm (e10061 y z x u)) (e10062 y z x u))
theorem e10064 [Identities X] (x y z : X) : ((b (s (b x (y*x)) z) (s (x*((s (b x (y*x)) z)*z)) x))*(s (b x (y*x)) z)) = ((T z x)*((K x z)*(s y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10054 x y z))) (e10063 x z x (s y z)))
theorem e10065 [Identities X] (x y z : X) : ((b (s (b x (y*x)) z) (s (x*((s (b x (y*x)) z)*z)) x))*(s (b x (y*x)) z)) = (z*(s y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10064 x y z))) (e3937 z x (s y z)))
theorem e10066 [Identities X] (x y z : X) : ((b (s (T x y) z) (s (y*((s (b y (x*y)) z)*z)) y))*(s (b y (x*y)) z)) = (z*(s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s j z) (s (y*((s (b y (x*y)) z)*z)) y))*(s (b y (x*y)) z))) (Eq.symm (e13 x y)))) (e10065 y x z))
theorem e10067 [Identities X] (x y z : X) : ((b (s (T x y) z) (s (y*((s (T x y) z)*z)) y))*(s (b y (x*y)) z)) = (z*(s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s (T x y) z) (s (y*((s j z)*z)) y))*(s (b y (x*y)) z))) (Eq.symm (e13 x y)))) (e10066 x y z))
theorem e10068 [Identities X] (x y z : X) : ((b (s (T x y) z) (s (y*(T x y)) y))*(s (b y (x*y)) z)) = (z*(s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s (T x y) z) (s (y*j) y))*(s (b y (x*y)) z))) (e17 (T x y) z))) (e10067 x y z))
theorem e10069 [Identities X] (x y z : X) : ((b (s (T x y) z) x)*(s (b y (x*y)) z)) = (z*(s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s (T x y) z) j)*(s (b y (x*y)) z))) (e65 y x))) (e10068 x y z))
theorem e10070 [Identities X] (x y z : X) : ((b (s (T x y) z) x)*(s (T x y) z)) = (z*(s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s (T x y) z) x)*(s j z))) (Eq.symm (e13 x y)))) (e10069 x y z))
theorem e10071 [Identities X] (x y z : X) : (b (T x y) (T ((b z x)*z) y)) = (K (b z (T x y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (Eq.symm (e2044 z x y)))) (e725 (T x y) z))
theorem e10072 [Identities X] (x y z u : X) : (K (b (s (T x y) z) (T x u)) (s (T x y) z)) = (b (T x u) (T (z*(s x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x u) (T j u))) (e10070 x y z))) (e10071 x u (s (T x y) z))))
theorem e10073 [Identities X] (x y z : X) : (b (T x y) (T (z*(s x z)) y)) = (K z (b z (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (Eq.symm (e2136 z x y)))) (e4286 (T x y) z))
theorem e10074 [Identities X] (x y z u : X) : (K (b (s (T x y) z) (T x u)) (s (T x y) z)) = (K z (b z (T x u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10072 x y z u))) (e10073 x u z))
theorem e10075 [Identities X] (x y z : X) : (K (b (s (T x y) z) (T x z)) (s (T x y) z)) = (K z (b z x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10074 x y z z))) (e2926 z z x))
theorem e10076 [Identities X] (x y : X) : (T (s (1:X) x) (T y x)) = (T (s (1:X) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e629 x y))) (e7733 (s (1:X) x) y x)))
theorem e10077 [Identities X] (x y : X) : (T (s (1:X) (b x y)) (T x y)) = (T (s (1:X) (b x y)) x) :=
  (Eq.trans (Eq.symm (e2495 (s (1:X) (b x y)) x y)) (e10076 (b x y) x))
theorem e10078 [Identities X] (x y z u : X) : (T (T x y) (K z (x*u))) = (T (T x (K u z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e10022 x z u))) (e63 x (K z (x*u)) y)))
theorem e10079 [Identities X] (x y z : X) : (T (T x y) (K z (x*y))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10078 x y z y))) (e7733 x y z))
theorem e10080 [Identities X] (x y z u : X) : (K x (T (T y z) (K u (y*z)))) = (K x (T y (T (y*z) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4747 y (y*z) u))) (e4271 x y z (K u (y*z)))))
theorem e10081 [Identities X] (x y z u : X) : (K x (T y (T (y*z) u))) = (K x (T y (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10079 y z u))) (e10080 x y z u)))
theorem e10082 [Identities X] (x y z : X) : (K x (T y (T (y*x) z))) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e10081 x y x z))) (e4923 x y z))
theorem e10083 [Identities X] (x y z : X) : (K (b x y) (T x (T y z))) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) (T x (T j z)))) (e3 x y))) (e10082 (b x y) x z))
theorem e10084 [Identities X] (x y z : X) : (K (b (s (1:X) (b (T x y) z)) x) (T (s (1:X) (b (T x y) z)) (T (T x y) z))) = (K (b (s (1:X) (b (T x y) z)) x) (s (1:X) (b (T x y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (s (1:X) (b (T x y) z)) x) j)) (Eq.symm (e10077 (T x y) z)))) (e10083 (s (1:X) (b (T x y) z)) x y))
theorem e10085 [Identities X] (x y z : X) : (K x (T (y*(b x z)) x)) = (K x (b x (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e13 (y*(b x z)) x)))) (e2993 x x y z))
theorem e10086 [Identities X] (x y z : X) : (K x (b x (y*z))) = (K x (y*(b x z))) :=
  (Eq.trans (Eq.symm (e10085 x y z)) (e2801 x (y*(b x z))))
theorem e10087 [Identities X] (x y z u : X) : (b (T x y) z) = ((K (b x (1:X)) x)*u) → (b (T (s (1:X) (s (1:X) x)) y) z) = u :=
  fun h1 => (e24 (K (b x (1:X)) x) (b (T (s (1:X) (s (1:X) x)) y) z) u (Eq.trans (e1968 x y z) h1))
theorem e10088 [Identities X] (x y : X) : ((K x y)*(K (b y (1:X)) y)) = ((b y (K x y))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e9734 x y))) (e8571 (K x y) y)))
theorem e10089 [Identities X] (x y : X) : ((K x y)*(K (b y (1:X)) y)) = ((b (T y x) (1:X))*y) :=
  (Eq.trans (e10088 x y) (congrArg (fun j : X => (j*y)) (Eq.symm (e2949 y x))))
theorem e10090 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(K y x)) = ((b (T x y) (1:X))*x) :=
  (Eq.trans (e579 x (K y x)) (e10089 y x))
theorem e10091 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(K y x)) = ((b x (1:X))*(x*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e1314 x y))) (e1861 x (x*(K y x))))
theorem e10092 [Identities X] (x y : X) : ((b x (1:X))*(x*(K y x))) = ((b (T x y) (1:X))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (e10090 x y)) (e10091 x y)))
theorem e10093 [Identities X] (x y : X) : (L (x*(K y x)) (b x (1:X)) x) = (x*((b (T x y) (1:X))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e10092 x y))) (e246 x (x*(K y x)))))
theorem e10094 [Identities X] (x y : X) : (L (x*(K y x)) (b x (1:X)) x) = (s (y*(s (1:X) (s (1:X) x))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) x)) (e2350 y x))) (e3303 y x))
theorem e10095 [Identities X] (x y : X) : (s (K x (b y (1:X))) y) = (s (x*(s (1:X) y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2350 x (s (1:X) y)))) (e3645 y x)))
theorem e10096 [Identities X] (x y : X) : (s (K x y) (s (1:X) y)) = (s (x*(s (1:X) (s (1:X) y))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K x j) (s (1:X) y))) (e97 (1:X) y))) (e10095 x (s (1:X) y)))
theorem e10097 [Identities X] (x y : X) : (L (x*(K y x)) (b x (1:X)) x) = (s (K y x) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (e10096 y x) (Eq.symm (e10094 x y))))
theorem e10098 [Identities X] (x y : X) : (x*((b (T x y) (1:X))*x)) = (s (K y x) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (e10093 x y)) (e10097 x y))
theorem e10099 [Identities X] (x y : X) : ((s (K x y) (s (1:X) y))*x) = (x*(s (1:X) (s (1:X) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e10096 x y)))) (e17 (x*(s (1:X) (s (1:X) y))) x))
theorem e10100 [Identities X] (x y : X) : (s (K x y) (s (1:X) y)) = (s (1:X) (s (K y x) y)) :=
  (e16 (s (1:X) (s (K y x) y)) x (x*(s (1:X) (s (1:X) y))) (s (K x y) (s (1:X) y)) (e7122 y x) (e10099 x y))
theorem e10101 [Identities X] (x y : X) : (x*((b (T x y) (1:X))*x)) = (s (1:X) (s (K x y) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10098 x y))) (e10100 y x))
theorem e10102 [Identities X] (x y : X) : (b x (s (1:X) (s (K x y) x))) = ((b (T x y) (1:X))*x) :=
  (e117 x ((b (T x y) (1:X))*x) (s (1:X) (s (K x y) x)) (e10101 x y))
theorem e10103 [Identities X] (x y : X) : (b x (s (1:X) (s (1:X) (s (y*x) y)))) = ((b (T x y) (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (s (1:X) j))) (e3648 x y))) (e10102 x y))
theorem e10104 [Identities X] (x y z : X) : (b (T x y) (s (1:X) (s (1:X) (T (s (z*x) z) y)))) = ((b (T (T x y) z) (1:X))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (s (1:X) (s (1:X) j)))) (e66 z x y))) (e10103 (T x y) z))
theorem e10105 [Identities X] (x y z : X) : (b (T x y) (s (1:X) (s (1:X) (T (s ((T z x)*x) (T z x)) y)))) = ((b (T (T x z) y) (1:X))*(T x y)) :=
  (Eq.trans (e10104 x y (T z x)) (congrArg (fun j : X => ((b j (1:X))*(T x y))) (e2252 x y z)))
theorem e10106 [Identities X] (x y z : X) : (b (T x y) (s (1:X) (s (1:X) (T (x*(K z x)) y)))) = ((b (T (T x z) y) (1:X))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (s (1:X) (s (1:X) (T j y))))) (e8742 z x))) (e10105 x y z))
theorem e10107 [Identities X] (x y z : X) : (b (T x y) (T (s (1:X) (s (1:X) (x*(K z x)))) y)) = ((b (T (T x z) y) (1:X))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e1124 (x*(K z x)) y))) (e10106 x y z))
theorem e10108 [Identities X] (x y z : X) : (b (T x y) (T (s (1:X) (s (K x z) x)) y)) = ((b (T (T x z) y) (1:X))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (T (s (1:X) j) y))) (e3649 x z))) (e10107 x y z))
theorem e10109 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(K y (T x z))) = ((b x (1:X))*(x*(K y (T x z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (T x z)))) (Eq.symm (e27 x)))) (e9989 (b x (1:X)) x y z))
theorem e10110 [Identities X] (x y z : X) : ((K x (T y z))*(K (b y (1:X)) y)) = ((b y (1:X))*(y*(K x (T y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10109 y x z)) (e579 y (K x (T y z)))))
theorem e10111 [Identities X] (x y z : X) : ((K x (T y z))*(K (b y (1:X)) y)) = ((b (T (T y z) x) (1:X))*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*j)) (e1121 y z))) (e10089 x (T y z)))
theorem e10112 [Identities X] (x y z : X) : ((b (T (T x y) z) (1:X))*(T x y)) = ((b x (1:X))*(x*(K z (T x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10110 z x y)) (e10111 z x y)))
theorem e10113 [Identities X] (x y z : X) : ((b (T (T x y) z) (1:X))*(T x z)) = ((b x (1:X))*(x*(K y (T x z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*(T x z))) (e63 x z y))) (e10112 x z y))
theorem e10114 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(K y (T x z))) = ((b (T (T x y) z) (1:X))*(T x z)) :=
  (Eq.trans (e10109 x y z) (Eq.symm (e10113 x y z)))
theorem e10115 [Identities X] (x y z : X) : (b (T x y) (T (s (1:X) (s (K x z) x)) y)) = ((K (b x (1:X)) x)*(K z (T x y))) :=
  (Eq.symm (Eq.trans (e10114 x z y) (Eq.symm (e10108 x y z))))
theorem e10116 [Identities X] (x y z : X) : (b (T (s (1:X) (s (1:X) x)) y) (T (s (1:X) (s (K x z) x)) y)) = (K z (T x y)) :=
  (e10087 x y (T (s (1:X) (s (K x z) x)) y) (K z (T x y)) (e10115 x y z))
theorem e10117 [Identities X] (x y z u : X) : (b (T (s (1:X) (s (1:X) x)) y) (T (s (1:X) (s (K x (z*(b x u))) x)) y)) = (K (b x (z*u)) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (s (1:X) (s (1:X) x)) y) (T (s (1:X) (s j x)) y))) (e10086 x z u))) (e10116 x y (b x (z*u))))
theorem e10118 [Identities X] (x y z u : X) : (K (b x (y*z)) (T x u)) = (K (y*(b x z)) (T x u)) :=
  (Eq.trans (Eq.symm (e10117 x u y z)) (e10116 x u (y*(b x z))))
theorem e10119 [Identities X] (x y z : X) : (K (x*(b y (1:X))) (T y z)) = (K (b y x) (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b y j) (T y z))) (e11 x))) (e10118 y x (1:X) z)))
theorem e10120 [Identities X] (x y z : X) : (K (b (s (1:X) (b x y)) z) (T (s (1:X) (b x y)) (T x y))) = (K (z*(b (s (1:X) (b x y)) (1:X))) (T (s (1:X) (b x y)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (z*(b (s (1:X) (b x y)) (1:X))) j)) (e10077 x y))) (e10119 z (s (1:X) (b x y)) (T x y))))
theorem e10121 [Identities X] (x y z : X) : (K (b (s (1:X) (b x y)) z) (T (s (1:X) (b x y)) (T x y))) = (K (z*(b x y)) (T (s (1:X) (b x y)) x)) :=
  (Eq.trans (e10120 x y z) (congrArg (fun j : X => (K (z*j) (T (s (1:X) (b x y)) x))) (e97 (1:X) (b x y))))
theorem e10122 [Identities X] (x y z : X) : (K x (T (b (b y z) (1:X)) y)) = (K x (s y z)) :=
  (e16 (K x (s y z)) y (y*(K x (b (b y z) (1:X)))) (K x (T (b (b y z) (1:X)) y)) (Eq.symm (e2835 y x z)) (e2595 x (b (b y z) (1:X)) y))
theorem e10123 [Identities X] (x y z : X) : (K x (T (s (1:X) y) z)) = (K x (T (b y (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7298 y z))) (e2432 x (T (s (1:X) y) z))))
theorem e10124 [Identities X] (x y z : X) : (K x (T (s (1:X) (b y z)) y)) = (K x (s y z)) :=
  (Eq.trans (e10123 x (b y z) y) (e10122 x y z))
theorem e10125 [Identities X] (x y z : X) : (K (b (s (1:X) (b x y)) z) (T (s (1:X) (b x y)) (T x y))) = (K (z*(b x y)) (s x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10121 x y z))) (e10124 (z*(b x y)) x y))
theorem e10126 [Identities X] (x y z : X) : (K (b (s (1:X) (b (T x y) z)) x) (s (1:X) (b (T x y) z))) = (K (x*(b (T x y) z)) (s (T x y) z)) :=
  (Eq.trans (Eq.symm (e10084 x y z)) (e10125 (T x y) z x))
theorem e10127 [Identities X] (x y z : X) : (K (b (s (1:X) (b (T x y) z)) x) (s (1:X) (b (T x y) z))) = (K ((K y x)*z) (s (T x y) z)) :=
  (Eq.trans (e10126 x y z) (congrArg (fun j : X => (K j (s (T x y) z))) (e2523 x y z)))
theorem e10128 [Identities X] (x y z : X) : (K (b (s (1:X) (b (T x y) z)) x) (b (b (T x y) z) (1:X))) = (K ((K y x)*z) (s (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10127 x y z)) (e3178 (b (s (1:X) (b (T x y) z)) x) (b (T x y) z))))
theorem e10129 [Identities X] (x y z : X) : ((b (s (1:X) x) y)*(s (1:X) x)) = (y*z) → (K (b (b x (1:X)) y) (b x (1:X))) = z :=
  fun h1 => (e3270 (b x (1:X)) y z (Eq.trans (Eq.symm (e6983 x y)) h1))
theorem e10130 [Identities X] (x y : X) : (x*(K (b (s (1:X) y) x) (b y (1:X)))) = ((b (s (1:X) y) x)*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3178 (b (s (1:X) y) x) y))) (e7 x (s (1:X) y)))
theorem e10131 [Identities X] (x y : X) : (K (b (s (1:X) x) y) (b x (1:X))) = (K (b (b x (1:X)) y) (b x (1:X))) :=
  (Eq.symm (e10129 x y (K (b (s (1:X) x) y) (b x (1:X))) (Eq.symm (e10130 y x))))
theorem e10132 [Identities X] (x y : X) : (K (b (s (1:X) x) y) (b x (1:X))) = (K (y*x) (b x (1:X))) :=
  (Eq.trans (e10131 x y) (e3224 x y))
theorem e10133 [Identities X] (x y z : X) : (K (x*(b (T x y) z)) (b (b (T x y) z) (1:X))) = (K ((K y x)*z) (s (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10128 x y z)) (e10132 (b (T x y) z) x)))
theorem e10134 [Identities X] (x y z : X) : (K ((K x y)*z) (b (b (T y x) z) (1:X))) = (K ((K x y)*z) (s (T y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b (b (T y x) z) (1:X)))) (e2523 y x z))) (e10133 y x z))
theorem e10135 [Identities X] (x y z : X) : (K ((K x y)*z) (s (T y x) z)) = (K ((K x y)*z) (b z (T y x))) :=
  (Eq.trans (Eq.symm (e10134 x y z)) (e2484 ((K x y)*z) (T y x) z))
theorem e10136 [Identities X] (x y z : X) : (K (b x (y*(x*z))) x) = (K (y*z) x) :=
  (Eq.trans (e9156 x y x z) (congrArg (fun j : X => (K j x)) (e3 x (y*z))))
theorem e10137 [Identities X] (x y z : X) : (K (b x (y*z)) x) = (K (y*(b x z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (y*j)) x)) (e3 x z))) (e10136 x y (b x z)))
theorem e10138 [Identities X] (x y z : X) : (K ((K x y)*(b z (T y x))) z) = (K (b z y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b z j) z)) (e2466 x y))) (e10137 z (K x y) (T y x))))
theorem e10139 [Identities X] (x y z : X) : (K (b (s (T x y) z) x) (s (T x y) z)) = (K ((K y x)*z) (s (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K y x)*j) (s (T x y) z))) (e97 (T x y) z))) (e10138 y x (s (T x y) z))))
theorem e10140 [Identities X] (x y z : X) : (K (b (s (T x y) z) x) (s (T x y) z)) = (K ((K y x)*z) (b z (T x y))) :=
  (Eq.trans (e10139 x y z) (e10135 y x z))
theorem e10141 [Identities X] (x y z : X) : (T x (b (s (T x y) z) x)) = (T x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e97 (T x y) z))) (e8371 x (s (T x y) z) y)))
theorem e10142 [Identities X] (x y z u : X) : (K (L x y x) (T z u)) = (K x (T z (u*x))) :=
  (Eq.trans (e2512 x y (T z u)) (Eq.symm (e3365 x z u)))
theorem e10143 [Identities X] (x y z u : X) : (K (L x y x) z) = (K x (T (T z u) (u*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10142 x y (T z u) u)) (e3181 (L x y x) z u)))
theorem e10144 [Identities X] (x y z : X) : (K (b x (T (x*y) y)) z) = (K y (T z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e3803 x y))) (e2601 (x*y) y z))
theorem e10145 [Identities X] (x y z : X) : (K (s (T (x*y) y) x) z) = (K y (T (T z x) (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10144 x y (T z x))) (e4094 x (T (x*y) y) z)))
theorem e10146 [Identities X] (x y z u : X) : (K (L x y x) z) = (K (s (T (u*x) x) u) z) :=
  (Eq.symm (Eq.trans (e10145 u x z) (Eq.symm (e10143 x y z u))))
theorem e10147 [Identities X] (x y z : X) : (K (s (T (x*y) y) x) z) = (K y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2343 y y))) (e10146 y (1:X) z x)))
theorem e10148 [Identities X] (x y z : X) : (K (s (T x (b y x)) y) z) = (K (b y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (T j (b y x)) y) z)) (e3 y x))) (e10147 y (b y x) z))
theorem e10149 [Identities X] (x y : X) : (K (b x (T y (b x y))) x) = (K (b x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e10148 y x x)) (e4081 (T y (b x y)) x)))
theorem e10150 [Identities X] (x y z : X) : (K (b (s (T x y) z) (T x z)) (s (T x y) z)) = (K (b (s (T x y) z) x) (s (T x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (s (T x y) z) j) (s (T x y) z))) (e10141 x y z))) (e10149 (s (T x y) z) x))
theorem e10151 [Identities X] (x y z : X) : (K (b (s (T x y) z) (T x z)) (s (T x y) z)) = (K ((K y x)*z) (b z (T x y))) :=
  (Eq.trans (e10150 x y z) (e10140 x y z))
theorem e10152 [Identities X] (x y z : X) : (K ((K x y)*z) (b z (T y x))) = (K z (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10075 y x z)) (e10151 y x z)))
theorem e10153 [Identities X] (x y z u : X) : (K ((K x (T y z))*u) z) = (K ((K x y)*u) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e4562 z y x u))) (e2748 z (K y x) ((K x y)*u)))
theorem e10154 [Identities X] (x y z : X) : (K ((K x (T y (b z (T y x))))*z) (b z (T y x))) = (K z (b z y)) :=
  (Eq.trans (e10153 x y (b z (T y x)) z) (e10152 x y z))
theorem e10155 [Identities X] (x y z : X) : (K ((K x (T y (b z y)))*z) (b z (T y x))) = (K z (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K x j)*z) (b z (T y x)))) (e8371 y z x))) (e10154 x y z))
theorem e10156 [Identities X] (x y z : X) : (K ((K x (T y z))*z) (b z (T y x))) = (K z (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) (b z (T y x)))) (e10047 x y z))) (e10155 x y z))
theorem e10157 [Identities X] (x y z : X) : (K (x*(K y z)) (b x (T z y))) = (K x (b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b x (T z y)))) (e2595 y z x))) (e10156 y z x))
theorem e10158 [Identities X] (x y z : X) : (s x (T (b y x) z)) = (b (T (s x y) z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (s x j) z) x)) (e165 x y))) (e3847 x (b y x) z)))
theorem e10159 [Identities X] (x y z : X) : (s x (T (b y x) z)) = (y*(K z (b y x))) :=
  (Eq.symm (e16 (s x (T (b y x) z)) (T (b y x) z) (y*(b y x)) (y*(K z (b y x))) (e130 x (T (b y x) z) y) (e2473 y z (b y x))))
theorem e10160 [Identities X] (x y z : X) : (b (T (s x y) z) x) = (y*(K z (b y x))) :=
  (Eq.trans (Eq.symm (e10158 x y z)) (e10159 x y z))
theorem e10161 [Identities X] (x y z : X) : (s x (y*(K z (b y x)))) = (T (s x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e10160 x y z))) (e165 x (T (s x y) z)))
theorem e10162 [Identities X] (x y z : X) : (T (s (T x y) z) (z*(K y x))) = (s (T x y) (z*(K z (b z x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) (z*j))) (e10157 z y x))) (e10161 (T x y) z (z*(K y x)))))
theorem e10163 [Identities X] (x y z : X) : (T (s (T x y) z) (z*(K y x))) = (s (T x y) (T z (b z x))) :=
  (Eq.trans (e10162 x y z) (congrArg (fun j : X => (s (T x y) j)) (Eq.symm (e2349 z (b z x)))))
theorem e10164 [Identities X] (x y : X) : (s (T x (s x y)) y) = (s (x*(s x y)) x) :=
  (e3638 (s (x*(s x y)) x) x y (T x (s x y)) (Eq.symm (e422 x (s x y))))
theorem e10165 [Identities X] (x y : X) : (T (s (T x (s x y)) y) x) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e10164 x y)))) (e53 x (s x y)))
theorem e10166 [Identities X] (x y : X) : (T (s (T x y) (s x y)) x) = (s x (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j (s x y)) x)) (e2265 x y))) (e10165 x (s x y)))
theorem e10167 [Identities X] (x y z : X) : (T (s (T x y) (s x y)) (b (s (T x y) (s x y)) z)) = (T (s (T x y) (s x y)) (b (s x (s x y)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (T x y) (s x y)) (b j z))) (e10166 x y))) (e2707 (s (T x y) (s x y)) x z)))
theorem e10168 [Identities X] (x y : X) : (T (s (T x y) (s x y)) (b (s (T x y) (s x y)) x)) = (T (s (T x y) (s x y)) (s x y)) :=
  (Eq.trans (e10167 x y x) (congrArg (fun j : X => (T (s (T x y) (s x y)) j)) (e97 x (s x y))))
theorem e10169 [Identities X] (x y : X) : (T (s (T x y) (s x y)) (b (s (T x y) (s x y)) x)) = (b (s x y) (T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10168 x y))) (e43 (T x y) (s x y)))
theorem e10170 [Identities X] (x y : X) : (T (s (T x y) (s x y)) (b (s (T x y) (s x y)) x)) = (s (x*y) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e10169 x y))) (e3802 x y))
theorem e10171 [Identities X] (x y : X) : (b (s (T x y) (s x y)) x) = (s x (s (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e10170 x y))) (e451 x (s (T x y) (s x y)))))
theorem e10172 [Identities X] (x y : X) : (s (x*y) (s ((x*y)*y) (x*y))) = (b (s (T (x*y) y) x) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (T (x*y) y) j) (x*y))) (e15 x y))) (e10171 (x*y) y)))
theorem e10173 [Identities X] (x y : X) : (b (s (T (x*y) y) x) (x*y)) = (x*(K y (x*y))) :=
  (Eq.trans (Eq.symm (e10172 x y)) (e5199 x y (x*y)))
theorem e10174 [Identities X] (x y : X) : (T x (s x y)) = (T x (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s x j))) (e165 x y))) (e2265 x (b y x)))
theorem e10175 [Identities X] (x y : X) : (T (s (T x (b y x)) y) x) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j y) x)) (e10174 x y))) (e10165 x y))
theorem e10176 [Identities X] (x y : X) : (T (s (T (x*y) y) x) (x*y)) = (s (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (T (x*y) j) x) (x*y))) (e9 x y))) (e10175 (x*y) x))
theorem e10177 [Identities X] (x y z u : X) : (T (L x y z) (b x u)) = (L (b (b x u) u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e145 x u))) (e41 x (b x u) y z)))
theorem e10178 [Identities X] (x y z u w : X) : (K (L (b (b x y) y) z u) w) = (K (L x z u) (T w (b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e10177 x z u y))) (e2562 (L x z u) (b x y) w))
theorem e10179 [Identities X] (x y z u w : X) : (K (L (b (b x y) y) z u) w) = (K (L x z u) (T w y)) :=
  (Eq.trans (e10178 x y z u w) (e3778 x z u w y))
theorem e10180 [Identities X] (x y z u w v5 : X) : (T x (L (b (b y z) z) u w)) = (b (v5*(K (L y u w) (T x z))) (v5*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (v5*j) (v5*x))) (e10179 y z u w x))) (e3030 v5 (L (b (b y z) z) u w) x)))
theorem e10181 [Identities X] (x y z u : X) : (b (x*(K y (T z u))) (x*z)) = (T z (T y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*z))) (e2562 y u z))) (e3030 x (T y u) z))
theorem e10182 [Identities X] (x y z u w : X) : (T x (L (b (b y z) z) u w)) = (T x (T (L y u w) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10180 x y z u w (1:X)))) (e10181 (1:X) (L y u w) x z))
theorem e10183 [Identities X] (x y z u w : X) : (T x (L (b (b y z) z) u w)) = (T x (L (T y z) u w)) :=
  (Eq.trans (e10182 x y z u w) (congrArg (fun j : X => (T x j)) (Eq.symm (e41 y z u w))))
theorem e10184 [Identities X] (x y z u w : X) : (T x (L (T y (b y z)) u w)) = (T x (L (T y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L j u w))) (Eq.symm (e145 y z)))) (e10183 x y z u w))
theorem e10185 [Identities X] (x y z u w : X) : (T x (L (T (s (T (y*z) z) y) (b (s (T (y*z) z) y) (y*z))) u w)) = (T x (L (s (y*z) y) u w)) :=
  (Eq.trans (e10184 x (s (T (y*z) z) y) (y*z) u w) (congrArg (fun j : X => (T x (L j u w))) (e10176 y z)))
theorem e10186 [Identities X] (x y z u w : X) : (T x (L (T (s (T (y*z) z) y) (y*(K z (y*z)))) u w)) = (T x (L (s (y*z) y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L (T (s (T (y*z) z) y) j) u w))) (e10173 y z))) (e10185 x y z u w))
theorem e10187 [Identities X] (x y z u w : X) : (T x (L (s (T (y*z) z) (T y (b y (y*z)))) u w)) = (T x (L (s (y*z) y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L j u w))) (e10163 (y*z) z y))) (e10186 x y z u w))
theorem e10188 [Identities X] (x y z u w : X) : (T x (L (s (T (y*z) z) (T y z)) u w)) = (T x (L (s (y*z) y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L (s (T (y*z) z) (T y j)) u w))) (e9 y z))) (e10187 x y z u w))
theorem e10189 [Identities X] (x y z u w : X) : (T x (L (s (y*z) y) u w)) = (T x (L (z*(K (y*z) z)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L j u w))) (e10045 y z))) (e10188 x y z u w)))
theorem e10190 [Identities X] (x y z u w : X) : (T x (L (y*(K z y)) u w)) = (T x (T (L y u w) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e3131 y z u w)))) (e4929 x z (L y u w)))
theorem e10191 [Identities X] (x y z u w : X) : (T x (L (y*(K z y)) u w)) = (T x (L (T y z) u w)) :=
  (Eq.trans (e10190 x y z u w) (congrArg (fun j : X => (T x j)) (Eq.symm (e41 y z u w))))
theorem e10192 [Identities X] (x y z u w : X) : (T x (L (T y (z*y)) u w)) = (T x (L (s (z*y) z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e10189 x z y u w))) (e10191 x y (z*y) u w)))
theorem e10193 [Identities X] (x y z u w : X) : (T x (L (s (y*z) y) u w)) = (T x (L (T z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L j u w))) (Eq.symm (e2350 y z)))) (e10191 x z y u w))
theorem e10194 [Identities X] (x y z u w : X) : (T x (L (T y (z*y)) u w)) = (T x (L (T y z) u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10192 x y z u w))) (e10193 x z y u w))
theorem e10195 [Identities X] (x y z u : X) : ((s (x*y) x)*(L (K y x) z u)) = (y*(a u z (K x y))) :=
  (Eq.trans (e4572 x y (L (K y x) z u)) (congrArg (fun j : X => (y*j)) (e3071 x y z u)))
theorem e10196 [Identities X] (x y z u : X) : ((s (x*y) x)*(K y (L x z u))) = (y*(a u z (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*y) x)*j)) (e3793 y x z u))) (e10195 x y z u))
theorem e10197 [Identities X] (x y z u w : X) : ((s x y)*(K z (L y u w))) = (s x (T y (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e7216 z u w y))) (e5349 x y (L z u w)))
theorem e10198 [Identities X] (x y z u : X) : (s (x*y) (T x (L y z u))) = (y*(a u z (K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10196 x y z u)) (e10197 (x*y) x y z u)))
theorem e10199 [Identities X] (x y z u : X) : (s (x*(L y x y)) (T (T x y) (L (T y (x*y)) z u))) = ((T y (x*y))*(a u z (K (T x y) (T y (x*y))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (T x y) (L (T y (x*y)) z u)))) (e9349 x y))) (e10198 (T x y) (T y (x*y)) z u))
theorem e10200 [Identities X] (x y z u : X) : (s (x*(L y x y)) (T (T x y) (L (T y x) z u))) = ((T y (x*y))*(a u z (K (T x y) (T y (x*y))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(L y x y)) j)) (e10194 (T x y) y x z u))) (e10199 x y z u))
theorem e10201 [Identities X] (x y z u : X) : ((T x (y*x))*(a z u (K (T y x) (T x (y*x))))) = (s (y*(L x y x)) (T (T y (L x u z)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (y*(L x y x)) j)) (e10043 y x x u z))) (e10200 y x u z)))
theorem e10202 [Identities X] (x y z u : X) : ((T x (y*x))*(a z u (K (T y x) (T x (y*x))))) = (s (y*(L x y x)) (T (T y x) (L x u z))) :=
  (Eq.trans (e10201 x y z u) (congrArg (fun j : X => (s (y*(L x y x)) j)) (e63 y (L x u z) x)))
theorem e10203 [Identities X] (x y z : X) : (s (x*y) (T (T x y) z)) = (y*(K z (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (T x y)))) (e450 x y))) (e5349 (x*y) (T x y) z)))
theorem e10204 [Identities X] (x y z : X) : (s (x*y) (T (T x y) z)) = ((K z x)*y) :=
  (Eq.trans (e10203 x y z) (e2557 y z x))
theorem e10205 [Identities X] (x y z u : X) : (s (x*(L y z y)) (T (T x y) u)) = ((K u x)*(L y z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(L y z y)) (T j u))) (e2493 x y z))) (e10204 x (L y z y) u))
theorem e10206 [Identities X] (x y z u : X) : ((T x (y*x))*(a z u (K (T y x) (T x (y*x))))) = ((K (L x u z) y)*(L x y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10202 x y z u))) (e10205 y x y (L x u z)))
theorem e10207 [Identities X] (x y z u : X) : ((T x (y*x))*(a z u (K (T y x) (T x (y*x))))) = ((K x (L y u z))*(L x y x)) :=
  (Eq.trans (e10206 x y z u) (congrArg (fun j : X => (j*(L x y x))) (e7216 x u z y)))
theorem e10208 [Identities X] (x y z u : X) : ((T x (y*x))*(a z u (K (T y x) (T x (y*x))))) = (L (T x (L y u z)) y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e10207 x y z u))) (e5405 x (L y u z) y))
theorem e10209 [Identities X] (x y z u : X) : ((T x (y*x))*(a z u (K (T y x) (T x y)))) = (L (T x (L y u z)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (y*x))*(a z u j))) (e9401 (T y x) x y))) (e10208 x y z u))
theorem e10210 [Identities X] (x y z u : X) : ((T x (y*x))*(a z u (K y x))) = (L (T x (L y u z)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (y*x))*(a z u j))) (e10042 y x))) (e10209 x y z u))
theorem e10211 [Identities X] (x y z u : X) : ((T x (L y z u))*(K y x)) = (x*(a u z (K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e7210 x y z u))) (e2560 x (L y z u) (K y x))))
theorem e10212 [Identities X] (x y z u : X) : (b x (b (L x y z) (u*x))) = (b (L x y z) (T u x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (Eq.symm (e13 u x)))) (e9143 x y z (u*x))))
theorem e10213 [Identities X] (x y z u w : X) : (b (K x y) (b (K x (L y z u)) (w*(K x y)))) = (b (L (K x y) z u) (T w (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (b j (w*(K x y))))) (e3793 x y z u))) (e10212 (K x y) z u w))
theorem e10214 [Identities X] (x y z u w : X) : (b (K x y) ((K (L y z u) x)*(w*(K x y)))) = (b (L (K x y) z u) (T w (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e2524 x (L y z u) (w*(K x y))))) (e10213 x y z u w))
theorem e10215 [Identities X] (x y z u w : X) : (b (K x y) ((K y (L x z u))*(w*(K x y)))) = (b (L (K x y) z u) (T w (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (j*(w*(K x y))))) (e7216 y z u x))) (e10214 x y z u w))
theorem e10216 [Identities X] (x y z u : X) : (b (K x y) ((T y (L x z u))*(K x y))) = (b (L (K x y) z u) (T y (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e2577 y (L x z u) (K x y)))) (e10215 x y z u y))
theorem e10217 [Identities X] (x y z u : X) : (b (L (K x y) z u) (T y (K x y))) = (b (K x y) (y*(a u z (K x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e10211 y x z u))) (e10216 x y z u)))
theorem e10218 [Identities X] (x y z u : X) : (b (L (K (x*y) y) z u) (T y (K (x*y) y))) = (b (K (x*y) y) (y*(a u z (K x y)))) :=
  (Eq.trans (e10217 (x*y) y z u) (congrArg (fun j : X => (b (K (x*y) y) (y*j))) (e7528 u z x y)))
theorem e10219 [Identities X] (x y z u : X) : (b (L (K (x*y) y) z u) (T y (K (x*y) y))) = ((T y (x*y))*(a u z (K x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10218 x y z u))) (e6598 (x*y) y (a u z (K x y))))
theorem e10220 [Identities X] (x y z u : X) : (b (L (K (x*y) y) z u) (T y (K (x*y) y))) = (L (T y (L x z u)) x y) :=
  (Eq.trans (e10219 x y z u) (e10210 y x u z))
theorem e10221 [Identities X] (x y z u : X) : (b (K (x*y) (L y z u)) (T y (K (x*y) y))) = (L (T y (L x z u)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T y (K (x*y) y)))) (e3793 (x*y) y z u))) (e10220 x y z u))
theorem e10222 [Identities X] (x y z u : X) : (L (T x (L y z u)) y x) = (b (K (y*x) (L x z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K (y*x) (L x z u)) j)) (e1070 x (y*x)))) (e10221 y x z u)))
theorem e10223 [Identities X] (x y z u : X) : (L (T x (L y z u)) y x) = ((K (L x z u) (y*x))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e10222 x y z u))) (e2524 (y*x) (L x z u) x))
theorem e10224 [Identities X] (x y z u : X) : (L (T x (L y z u)) y x) = ((K x (L (y*x) z u))*x) :=
  (Eq.trans (e10223 x y z u) (congrArg (fun j : X => (j*x)) (e7216 x z u (y*x))))
theorem e10225 [Identities X] (x y z u : X) : (L (T x (L y z u)) y x) = (T x (L (y*x) z u)) :=
  (Eq.symm (Eq.trans (e2563 x (L (y*x) z u)) (Eq.symm (e10224 x y z u))))
theorem e10226 [Identities X] (x y z u : X) : (T (x*(K y x)) (L y z u)) = (x*(a u z (K y x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6836 x y x z u))) (e10211 x y z u))
theorem e10227 [Identities X] (x y z : X) : (T (T (x*(K y x)) z) (x*y)) = (L (T x z) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j z) (x*y))) (e2350 y x))) (e8695 y x z))
theorem e10228 [Identities X] (x y z u : X) : (T (x*(a y z (K u x))) (x*u)) = (L (T x (L u z y)) u x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*u))) (e10226 x u z y))) (e10227 x u (L u z y)))
theorem e10229 [Identities X] (x y z u : X) : (T (x*(a y z (K u x))) (x*u)) = (T x (L (u*x) z y)) :=
  (Eq.trans (e10228 x y z u) (e10225 x u z y))
theorem e10230 [Identities X] (x y z u : X) : (T (T x (b (a y z u) x)) (x*u)) = (T x (L (u*x) z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*u))) (Eq.symm (e9703 x y z u)))) (e10229 x y z u))
theorem e10231 [Identities X] (x y z u : X) : (T (T x (x*y)) (b (a z u y) x)) = (T x (L (y*x) u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10230 x z u y)) (e63 x (b (a z u y) x) (x*y))))
theorem e10232 [Identities X] (x y z u : X) : (T x (R (x*y) z u)) = (T x (L (y*x) z u)) :=
  (Eq.trans (Eq.symm (e10041 x y u z)) (e10231 x y u z))
theorem e10233 [Identities X] (x y z u w : X) : (T x (L ((s y (T (s (1:X) (s (1:X) x)) z))*x) u w)) = (T x (R y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9378 x y z u w)) (e10232 x (s y (T (s (1:X) (s (1:X) x)) z)) u w)))
theorem e10234 [Identities X] (x y z u w : X) : (T x (L (y*(x*(s (1:X) (T x z)))) u w)) = (T x (R y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L j u w))) (e5211 y x z))) (e10233 x y z u w))
theorem e10235 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(y*(z*(b x (1:X))))) = (y*(z*(s (1:X) x))) :=
  (Eq.trans (e3408 x y (z*(b x (1:X)))) (congrArg (fun j : X => (y*j)) (e3522 x z)))
theorem e10236 [Identities X] (x y z u w : X) : (a x y (z*(u*(s (1:X) w)))) = (a x y (z*(u*(b w (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e10235 w z u))) (e9391 x y w (z*(u*(b w (1:X))))))
theorem e10237 [Identities X] (x y z u : X) : (T x (y*(z*(K u (b u (1:X)))))) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2213 y z u))) (e2025 x (y*z) u))
theorem e10238 [Identities X] (x y z u : X) : (T x (y*(z*(s (1:X) u)))) = (T x (y*(z*(b u (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e4325 z u))) (e10237 x y (z*(b u (1:X))) u))
theorem e10239 [Identities X] (x y z u : X) : (T (x*(a y z (K u x))) u) = (T x (L u z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e10226 x u z y))) (e2979 x u (L u z y)))
theorem e10240 [Identities X] (x y z u : X) : (T (T x (b (a y z u) x)) u) = (T x (L u z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (Eq.symm (e9703 x y z u)))) (e10239 x y z u))
theorem e10241 [Identities X] (x y z u : X) : (T (T x y) (b (a z u y) x)) = (T x (L y u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10240 x z u y)) (e63 x (b (a z u y) x) y)))
theorem e10242 [Identities X] (x y z u w v5 : X) : (T (T x (y*(z*(b u (1:X))))) (b (a w v5 (y*(z*(s (1:X) u)))) x)) = (T x (L (y*(z*(s (1:X) u))) v5 w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (a w v5 (y*(z*(s (1:X) u)))) x))) (e10238 x y z u))) (e10241 x (y*(z*(s (1:X) u))) w v5))
theorem e10243 [Identities X] (x y z u w v5 : X) : (T (T x (y*(z*(b u (1:X))))) (b (a w v5 (y*(z*(b u (1:X))))) x)) = (T x (L (y*(z*(s (1:X) u))) v5 w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (y*(z*(b u (1:X))))) (b j x))) (e10236 w v5 y z u))) (e10242 x y z u w v5))
theorem e10244 [Identities X] (x y z u w v5 : X) : (T x (L (y*(z*(s (1:X) u))) w v5)) = (T x (L (y*(z*(b u (1:X)))) w v5)) :=
  (Eq.trans (Eq.symm (e10243 x y z u v5 w)) (e10241 x (y*(z*(b u (1:X)))) v5 w))
theorem e10245 [Identities X] (x y z u w : X) : (T x (L (y*(x*(b (T x z) (1:X)))) u w)) = (T x (R y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10234 x y z u w)) (e10244 x y x (T x z) u w)))
theorem e10246 [Identities X] (x y z u w : X) : (T x (L (y*(K z x)) u w)) = (T x (R y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L (y*j) u w))) (Eq.symm (e2662 z x)))) (e10245 x y z u w))
theorem e10247 [Identities X] (x y z u : X) : (T x (R y z u)) = (T x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L j z u))) (e5161 y (1:X) x))) (e10246 x y ((T (b (1:X) x) (1:X))*(1:X)) z u)))
theorem e10248 [Identities X] (x y z u : X) : ((R x y z)*(T u (L x y z))) = (u*(R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e10247 u x y z))) (e23 (R x y z) u))
theorem e10249 [Identities X] (x y z u : X) : (((R x y z)*u)*(K u (L x y z))) = (u*(R x y z)) :=
  (Eq.trans (e2442 (R x y z) u (L x y z)) (e10248 x y z u))
theorem e10250 [Identities X] (x y z u : X) : (K x (R y z u)) = (K x (L y z u)) :=
  (e734 (R y z u) x (K x (L y z u)) (e10249 y z u x))
theorem e10251 [Identities X] (x y z u : X) : (K x (L (s y z) z u)) = (K x (s (y*u) (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e49 y z u))) (e10250 x (s y z) z u)))
theorem e10252 [Identities X] (x y z u : X) : (L (K x (s y z)) y u) = (K x (L (s y z) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x (s y z)) j u)) (e17 y z))) (e2771 x (s y z) z u))
theorem e10253 [Identities X] (x y z u : X) : (L (K x (s y z)) y u) = (K x (s (y*u) (z*u))) :=
  (Eq.trans (e10252 x y z u) (e10251 x y z u))
theorem e10254 [Identities X] (x y z u : X) : (K x (s (y*z) ((b u y)*z))) = (L (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x j) y z)) (e165 y u))) (e10253 x y (b u y) z)))
theorem e10255 [Identities X] (x y z u : X) : (R (K x y) z u) = (L (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (e10254 x z u y)) (e3457 x z u y)))
theorem e10256 (x y z : X) : (b (R x y (T z (x*y))) (z*(x*y))) = (y*(T z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y (T z (x*y))) j)) (e23 (x*y) z))) (e809 x y (T z (x*y))))
theorem e10257 [Identities X] (x y z u : X) : (b (L (K x y) z (T u ((K x y)*z))) (u*((K x y)*z))) = (z*(T u ((K x y)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (u*((K x y)*z)))) (e10255 x y z (T u ((K x y)*z))))) (e10256 (K x y) z u))
theorem e10258 [Identities X] (x y z u : X) : (b (L (K x y) z u) (u*((K x y)*z))) = (z*(T u ((K x y)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (u*((K x y)*z)))) (e5154 x y z u y))) (e10257 x y z u))
theorem e10259 [Identities X] (x y z u : X) : ((L (K x y) z u)*(u*((K y x)*z))) = (z*(T u ((K y x)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10258 y x z u)) (e3073 y x z u (u*((K y x)*z)))))
theorem e10260 [Identities X] (x y z u w : X) : (x*(L (K x (K y z)) u w)) = (T x (L (K y z) u w)) :=
  (Eq.symm (Eq.trans (e2349 x (L (K y z) u w)) (congrArg (fun j : X => (x*j)) (Eq.symm (e4869 x y z u w)))))
theorem e10261 [Identities X] (x y z u w : X) : (x*(L (K y (K z x)) u w)) = (T x (L (K y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j u w))) (Eq.symm (e2590 y z x)))) (e10260 x y z u w))
theorem e10262 [Identities X] (x y z u w : X) : (x*(K (L (K y z) u w) x)) = (T x (L (K y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5091 y z x u w))) (e10261 x y z u w))
theorem e10263 [Identities X] (x y z u w : X) : (T (b (L (K x y) z u) w) (L (K x y) z u)) = (s w (L (K x y) z u)) :=
  (Eq.trans (Eq.symm (e10262 (b (L (K x y) z u) w) x y z u)) (e2717 (L (K x y) z u) w))
theorem e10264 [Identities X] (x y z u w : X) : (T (b (L (K x y) z u) w) (K x (L y z u))) = (s w (L (K x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (L (K x y) z u) w) j)) (e3793 x y z u))) (e10263 x y z u w))
theorem e10265 [Identities X] (x y z u w : X) : (T ((L (K x y) z u)*w) (K y (L x z u))) = (s w (L (K y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y (L x z u)))) (e3073 y x z u w))) (e10264 y x z u w))
theorem e10266 [Identities X] (x y z u w : X) : (T ((L (K x y) z u)*w) (K y (L x z u))) = (w*(L (K x y) z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10265 x y z u w))) (e4612 w y x z u))
theorem e10267 [Identities X] (x y z u w : X) : (T (x*(L (K y z) u w)) (K z (L y u w))) = ((L (K y z) u w)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z (L y u w)))) (e10266 y z u w x))) (e6146 ((L (K y z) u w)*x) z (L y u w)))
theorem e10268 [Identities X] (x y z u : X) : (T ((x*((K y z)*u))*(L (K z y) u x)) (K y (L z u x))) = (u*(T x ((K y z)*u))) :=
  (Eq.trans (e10267 (x*((K y z)*u)) z y u x) (e10259 z y u x))
theorem e10269 [Identities X] (x y z u : X) : (T (x*(T y (K z u))) (K z (L u y x))) = (y*(T x ((K z u)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z (L u y x)))) (e2783 x z u y))) (e10268 x z u y))
theorem e10270 [Identities X] (x y z u : X) : (T (x*(T y (K z u))) (K u (L z y x))) = (y*(T x ((K u z)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (K u (L z y x)))) (e2623 y u z))) (e10269 x y u z))
theorem e10271 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K u (L z x y)))) = (T y ((K u z)*x)) :=
  (e117 x (T y ((K u z)*x)) (T (y*(T x (K z u))) (K u (L z x y))) (Eq.symm (e10270 y x z u)))
theorem e10272 [Identities X] (x y z u : X) : (b x ((y*(T x (K z u)))*(K z (K u (y*x))))) = (T y ((K u z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e5129 y x z u)))) (e10271 x y z u))
theorem e10273 [Identities X] (x y z u : X) : (b x ((y*(T x (K z u)))*((K u (T z (y*x)))*(K z u)))) = (T y ((K u z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((y*(T x (K z u)))*j))) (Eq.symm (e2671 u z (y*x))))) (e10272 x y z u))
theorem e10274 [Identities X] (x y z u : X) : (b x (((y*(T x (K z u)))*(K z u))*(K u (T z (y*x))))) = (T y ((K u z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e2666 (y*(T x (K z u))) z u (T z (y*x)))))) (e10273 x y z u))
theorem e10275 [Identities X] (x y z u w : X) : (b x (((y*(T x (K z u)))*(K z u))*(K u (T z (y*(T x (K z w))))))) = (T y ((K u z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (((y*(T x (K z u)))*(K z u))*(K u j)))) (Eq.symm (e2652 z y x w)))) (e10274 x y z u))
theorem e10276 [Identities X] (x y z u w : X) : (b x (((y*(T x (K z u)))*(K z u))*(b ((K z u)*(y*(T x (K z w)))) (y*(T x (K z w)))))) = (T y ((K u z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (((y*(T x (K z u)))*(K z u))*j))) (Eq.symm (e2637 z u (y*(T x (K z w))))))) (e10275 x y z u w))
theorem e10277 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K z u))) = (T y ((K u z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e2635 (y*(T x (K z u))) (K z u))))) (e10276 x y z u u))
theorem e10278 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K u z))) = (T y ((K z u)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (y*j) (K u z)))) (e2623 x u z))) (e10277 x y u z))
theorem e10279 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K z u))) = (T y ((K z u)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e2623 (y*(T x (K z u))) u z))) (e10278 x y z u))
theorem e10280 [Identities X] (x y z u : X) : (T x ((K y z)*u)) = (T x ((K z y)*u)) :=
  (Eq.trans (Eq.symm (e10279 u x y z)) (e10277 u x y z))
theorem e10281 [Identities X] (x y z u : X) : (T x ((K y z)*(z*u))) = (T x ((T z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2577 z y u))) (e10280 x z y (z*u))))
theorem e10282 [Identities X] (x y z u : X) : (T x ((s (y*z) y)*u)) = (T x ((T z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2619 y z u))) (e10281 x y z u))
theorem e10283 [Identities X] (x y z u : X) : (T x ((T (T y z) z)*u)) = (T x (y*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*u))) (e65 z y))) (e10282 x z (T y z) u)))
theorem e10284 [Identities X] (x y z : X) : (T x (K y (y*z))) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2685 x y z))) (e2623 x y z))
theorem e10285 [Identities X] (x y z : X) : (T (T x (K y z)) (z*y)) = (T x (T (z*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (z*y))) (e10284 x z y))) (e9746 x z (z*y)))
theorem e10286 [Identities X] (x y z : X) : (T (T x (K y z)) (z*y)) = (T x (y*z)) :=
  (Eq.trans (e10285 x y z) (e8978 x z y))
theorem e10287 [Identities X] (x y z u : X) : (T (T x (K y z)) ((T (T z u) u)*y)) = (T x (y*(T (T z u) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) ((T (T z u) u)*y))) (e3181 y z u))) (e10286 x y (T (T z u) u)))
theorem e10288 [Identities X] (x y z u : X) : (T (T x (K y z)) (z*y)) = (T x (y*(T (T z u) u))) :=
  (Eq.trans (Eq.symm (e10283 (T x (K y z)) z u y)) (e10287 x y z u))
theorem e10289 [Identities X] (x y z u : X) : (T x (y*(T (T z u) u))) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (e10288 x y z u)) (e10286 x y z))
theorem e10290 [Identities X] (x y z u : X) : (T x (y*(z*(K u z)))) = (T x (y*(T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(T j u)))) (e2592 z u))) (e10289 x y (z*(K u z)) u)))
theorem e10291 [Identities X] (x y z u : X) : (T x (y*(s (z*u) z))) = (T x (y*(T u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(T j z)))) (e53 z u))) (e10289 x y (s (z*u) z) z)))
theorem e10292 [Identities X] (x y z u : X) : (T x (y*(s (z*u) z))) = (T x (y*(u*(K z u)))) :=
  (Eq.trans (e10291 x y z u) (Eq.symm (e10290 x y u z)))
theorem e10293 [Identities X] (x y z u : X) : (T x ((T y (b (s (z*u) z) (1:X)))*(u*(K z u)))) = (T x ((y*(s (z*u) z))*(K y (b (s (z*u) z) (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e2613 y (s (z*u) z))))) (e10292 x (T y (b (s (z*u) z) (1:X))) z u)))
theorem e10294 [Identities X] (x y z u : X) : (T x ((T y (b (s (z*u) z) (1:X)))*(u*(K z u)))) = (T x ((y*(s (z*u) z))*(K y (T (b u (1:X)) z)))) :=
  (Eq.trans (e10293 x y z u) (congrArg (fun j : X => (T x ((y*(s (z*u) z))*j))) (e2608 y z u)))
theorem e10295 [Identities X] (x y z : X) : (K x (b (T y z) (1:X))) = (K x (T (b y (1:X)) z)) :=
  (Eq.symm (e2 z (K x (b (T y z) (1:X))) ((K x (b y (1:X)))*z) (K x (T (b y (1:X)) z)) (e2499 z x y) (e2557 z x (b y (1:X)))))
theorem e10296 [Identities X] (x y z : X) : (T x (K y (s (1:X) z))) = (T x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K y j))) (e97 (1:X) z))) (e3358 x y (s (1:X) z))))
theorem e10297 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K z (s (1:X) u)))) = (T y ((K (s (1:X) u) z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (y*j) (K z (s (1:X) u))))) (e10296 x z u))) (e10277 x y z (s (1:X) u)))
theorem e10298 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K z u))) = (T y ((K (s (1:X) u) z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e10296 (y*(T x (K z u))) z u))) (e10297 x y z u))
theorem e10299 [Identities X] (x y z u : X) : (T x ((K (s (1:X) y) z)*u)) = (T x ((K y z)*u)) :=
  (Eq.trans (Eq.symm (e10298 u x z y)) (e10277 u x z y))
theorem e10300 [Identities X] (x y z u : X) : (T x ((K (b y (1:X)) z)*u)) = (T x ((K y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((K j z)*u))) (e165 (1:X) y))) (e10299 x (b y (1:X)) z u)))
theorem e10301 [Identities X] (x y z u w : X) : (T x ((K (b y (1:X)) (T z u))*w)) = (T x ((K z (b y (K y u)))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*w))) (e3632 y u z))) (e10280 x (b y (K y u)) z w))
theorem e10302 [Identities X] (x y z u w : X) : (T x ((K y (b z (K z u)))*w)) = (T x ((K z (T y u))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10300 x z (T y u) w)) (e10301 x z y u w)))
theorem e10303 [Identities X] (x y z u w : X) : (T x ((K y (T (b z (1:X)) u))*w)) = (T x ((K z (T y u))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*w))) (Eq.symm (e2607 y z u)))) (e10302 x y z u w))
theorem e10304 [Identities X] (x y z u : X) : (T (T x (K y (K z u))) ((K u z)*y)) = (T x (y*(K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) ((K u z)*y))) (e3184 y u z))) (e10286 x y (K u z)))
theorem e10305 [Identities X] (x y z u w : X) : (T (T x (K y (K (b z (1:X)) (T u w)))) ((K u (b (T z w) (1:X)))*y)) = (T x (y*(K u (b (T z w) (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (K y j)) ((K u (b (T z w) (1:X)))*y))) (e2945 z w u))) (e10304 x y (b (T z w) (1:X)) u))
theorem e10306 [Identities X] (x y z u w : X) : (T (T x (K y (K z (T u w)))) ((K u (b (T z w) (1:X)))*y)) = (T x (y*(K u (b (T z w) (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) ((K u (b (T z w) (1:X)))*y))) (e5098 y z (T u w)))) (e10305 x y z u w))
theorem e10307 [Identities X] (x y z u w : X) : (T (T x (K y (K z (T u w)))) ((K u (T (b z (1:X)) w))*y)) = (T x (y*(K u (b (T z w) (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (K y (K z (T u w)))) (j*y))) (e10295 u z w))) (e10306 x y z u w))
theorem e10308 [Identities X] (x y z u w : X) : (T (T x (K y (K z (T u w)))) ((K z (T u w))*y)) = (T x (y*(K u (b (T z w) (1:X))))) :=
  (Eq.trans (Eq.symm (e10303 (T x (K y (K z (T u w)))) u z w y)) (e10307 x y z u w))
theorem e10309 [Identities X] (x y z u w : X) : (T x (y*(K z (b (T u w) (1:X))))) = (T x (y*(K u (T z w)))) :=
  (Eq.trans (Eq.symm (e10308 x y u z w)) (e10286 x y (K u (T z w))))
theorem e10310 [Identities X] (x y z u w : X) : (T x (y*(K z (T (b u (1:X)) w)))) = (T x (y*(K u (T z w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e10295 z u w))) (e10309 x y z u w))
theorem e10311 [Identities X] (x y z u : X) : (T x ((T y (b (s (z*u) z) (1:X)))*(u*(K z u)))) = (T x ((y*(s (z*u) z))*(K u (T y z)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10294 x y z u))) (e10310 x (y*(s (z*u) z)) y u z))
theorem e10312 [Identities X] (x y z u : X) : (T x ((T y (b (s (z*u) z) (1:X)))*(u*(K z u)))) = (T x ((s (z*u) z)*y)) :=
  (Eq.trans (e10311 x y z u) (congrArg (fun j : X => (T x j)) (e2602 y z u)))
theorem e10313 [Identities X] (x y z u : X) : (T x ((T y (T (b z (1:X)) u))*(z*(K u z)))) = (T x ((s (u*z) u)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*(z*(K u z))))) (e2599 y u z))) (e10312 x y u z))
theorem e10314 [Identities X] (x y z u : X) : (T x ((T y (T (b z (1:X)) u))*(T z u))) = (T x ((s (u*z) u)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10313 x y z u)) (e10290 x (T y (T (b z (1:X)) u)) z u)))
theorem e10315 [Identities X] (x y z u : X) : (T x ((T y (T (b z (1:X)) u))*(T z u))) = (T x ((T z u)*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10314 x y z u))) (e10282 x u z y))
theorem e10316 [Identities X] (x y z u : X) : (T x ((T y z)*(T u (T (b y (1:X)) z)))) = (T x (u*(T y z))) :=
  (Eq.trans (Eq.symm (e10315 x (T u (T (b y (1:X)) z)) y z)) (e10283 x u (T (b y (1:X)) z) (T y z)))
theorem e10317 [Identities X] (x y z u : X) : (T x ((T y (y*z))*(T u (T (b y (1:X)) z)))) = (T x (u*(T y (y*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((T y (y*z))*j))) (e2496 u y z))) (e10316 x y (y*z) u))
theorem e10318 [Identities X] (x y z : X) : (T x (K y (z*y))) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e3050 y z)))) (e10284 x y z))
theorem e10319 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K u (z*u)))) = (T y ((K (z*u) u)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (y*j) (K u (z*u))))) (e10318 x u z))) (e10277 x y u (z*u)))
theorem e10320 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K z u))) = (T y ((K (z*u) u)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e10318 (y*(T x (K z u))) u z))) (e10319 x y z u))
theorem e10321 [Identities X] (x y z u : X) : (T x ((K (y*z) z)*u)) = (T x ((K y z)*u)) :=
  (Eq.trans (Eq.symm (e10320 u x y z)) (e10279 u x y z))
theorem e10322 [Identities X] (x y z u : X) : (T x ((K (y*z) y)*u)) = (T x ((K z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*u))) (e5463 z y))) (e10321 x z y u))
theorem e10323 [Identities X] (x y z u : X) : (T x ((K (b y z) y)*u)) = (T x ((K z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((K j y)*u))) (e3 y z))) (e10322 x y (b y z) u)))
theorem e10324 [Identities X] (x y z u : X) : (T x ((T y (b y z))*u)) = (T x ((K z y)*(y*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10323 x y z (y*u))) (e10281 x (b y z) y u)))
theorem e10325 [Identities X] (x y z u : X) : (T x ((T y (b y z))*u)) = (T x ((T y z)*u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10324 x y z u))) (e10281 x z y u))
theorem e10326 [Identities X] (x y z u : X) : (T x ((T y (y*z))*u)) = (T x ((T y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((T y j)*u))) (e9 y z))) (e10325 x y (y*z) u)))
theorem e10327 [Identities X] (x y z u : X) : (T x ((T y z)*(T u (T (b y (1:X)) z)))) = (T x (u*(T y (y*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10317 x y z u)) (e10326 x y z (T u (T (b y (1:X)) z)))))
theorem e10328 [Identities X] (x y z u : X) : (T x (y*(T z (z*u)))) = (T x (y*(T z u))) :=
  (Eq.trans (Eq.symm (e10327 x z u y)) (e10316 x z u y))
theorem e10329 [Identities X] (x y z u : X) : (T x (y*(T (T z u) (T u z)))) = (T x (y*(T (T z u) (z*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(T (T z u) j)))) (e1743 z u))) (e10328 x y (T z u) (T u z))))
theorem e10330 [Identities X] (x y z : X) : (T (T x (y*x)) z) = (T (T x z) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (Eq.symm (e2674 x y)))) (e63 x (x*y) z))
theorem e10331 [Identities X] (x y z u : X) : (T x (y*(T (T z (u*z)) u))) = (T x (y*(L z u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(T j u)))) (e8728 z u))) (e10289 x y (L z u z) u))
theorem e10332 [Identities X] (x y z u : X) : (T x (y*(T (T z u) (z*u)))) = (T x (y*(L z u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e10330 z u u))) (e10331 x y z u))
theorem e10333 [Identities X] (x y z u : X) : (T x (y*(T (T z u) (T u z)))) = (T x (y*(L z u z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10329 x y z u))) (e10332 x y z u))
theorem e10334 [Identities X] (x y z u : X) : (T x (y*(T (T z u) u))) = (T x (y*(L z u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e2252 z u u))) (e10333 x y z u))
theorem e10335 [Identities X] (x y z u : X) : (T x (y*(L z u z))) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (e10334 x y z u)) (e10289 x y z u))
theorem e10336 [Identities X] (x y z : X) : (T x ((y*z)*y)) = (T x (y*(z*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e37 y z y))) (e10335 x (y*z) y z)))
theorem e10337 [Identities X] (x y z : X) : (T x ((s y z)*((z*(K (b z y) z))*(s y z)))) = (T x (y*(b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2251 y z))) (e10336 x (s y z) (z*(K (b z y) z)))))
theorem e10338 [Identities X] (x y z : X) : (T x ((s y z)*y)) = (T x (y*(b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((s y z)*j))) (e2237 z y))) (e10337 x y z))
theorem e10339 [Identities X] (x y z : X) : (T x (T (b y (1:X)) z)) = (T x (b y (K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2604 z y))) (e2599 x z y)))
theorem e10340 [Identities X] (x y z : X) : (T x (b y (K y z))) = (T x (b z (b y z))) :=
  (Eq.trans (Eq.symm (e10339 x y z)) (e7789 x y z))
theorem e10341 [Identities X] (x y z : X) : (T x (b y (K y z))) = (T x (s z (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2604 z y))) (e1752 x (z*y) z))
theorem e10342 [Identities X] (x y z : X) : (T x (s y (y*z))) = (T x (b y (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10340 x z y)) (e10341 x z y)))
theorem e10343 [Identities X] (x y : X) : ((b (x*y) x)*(x*y)) = (x*(y*(T (b y (1:X)) (x*y)))) :=
  (Eq.symm (Eq.trans (e3085 x y (b y (1:X))) (congrArg (fun j : X => (j*(x*y))) (e38 y x))))
theorem e10344 [Identities X] (x y : X) : ((b (x*y) x)*(x*y)) = (x*(K (b y (1:X)) (x*y))) :=
  (Eq.trans (e10343 x y) (congrArg (fun j : X => (x*j)) (e2360 y (x*y))))
theorem e10345 [Identities X] (x y z u : X) : (T x ((K y (y*z))*u)) = (T x ((K z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10322 x y z u)) (e10280 x (y*z) y u)))
theorem e10346 [Identities X] (x y z u : X) : (T (T x (K y (K z u))) ((K z (z*u))*y)) = (T x (y*(K z (z*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) ((K z (z*u))*y))) (e4555 y z u))) (e10286 x y (K z (z*u))))
theorem e10347 [Identities X] (x y z u : X) : (T (T x (K y (K z u))) ((K u z)*y)) = (T x (y*(K z (z*u)))) :=
  (Eq.trans (Eq.symm (e10345 (T x (K y (K z u))) z u y)) (e10346 x y z u))
theorem e10348 [Identities X] (x y z u : X) : (T x (y*(K z (z*u)))) = (T x (y*(K u z))) :=
  (Eq.trans (Eq.symm (e10347 x y z u)) (e10304 x y z u))
theorem e10349 [Identities X] (x y z : X) : ((K x (K y z))*y) = (T y (K z x)) :=
  (Eq.symm (Eq.trans (e2563 y (K z x)) (congrArg (fun j : X => (j*y)) (e2590 y z x))))
theorem e10350 [Identities X] (x y z : X) : (T x (K y (b z (1:X)))) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3356 x y z))) (e10349 y x z))
theorem e10351 [Identities X] (x y z : X) : ((K x y)*(T z (K y x))) = (z*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2623 z x y))) (e23 (K x y) z))
theorem e10352 [Identities X] (x y z u : X) : (T x ((K y z)*(T u (K z (b y (1:X)))))) = (T x (u*(K (b y (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e10351 (b y (1:X)) z u))) (e10300 x y z (T u (K z (b y (1:X)))))))
theorem e10353 [Identities X] (x y z u : X) : (T x ((K y z)*(T u (K y z)))) = (T x (u*(K (b y (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((K y z)*j))) (e10350 u z y))) (e10352 x y z u))
theorem e10354 [Identities X] (x y z u : X) : (T x (y*(K (b z (1:X)) u))) = (T x (y*(K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e23 (K z u) y))) (e10353 x z u y)))
theorem e10355 [Identities X] (x y : X) : (x*(K (s x y) y)) = ((b y x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e4081 x y)))) (e7 x y))
theorem e10356 [Identities X] (x y : X) : ((b (x*y) y)*(x*y)) = (y*(K (b x (1:X)) (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e4379 y x (x*y)))) (e10355 y (x*y))))
theorem e10357 [Identities X] (x y : X) : ((b (x*y) y)*(x*y)) = (y*(K (b x (1:X)) (y*x))) :=
  (Eq.trans (e10356 x y) (congrArg (fun j : X => (y*j)) (Eq.symm (e6926 x y))))
theorem e10358 [Identities X] (x y z : X) : (b x (T ((b x y)*x) z)) = (T (b x (T y z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e2043 x y z))) (e43 (T ((b x y)*x) z) x)))
theorem e10359 [Identities X] (x y : X) : (b (x*(K y x)) (y*x)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K y x)) (y*j))) (e2592 x y))) (e5766 (x*(K y x)) y))
theorem e10360 [Identities X] (x y z u : X) : (K x ((K (b y (1:X)) z)*u)) = (b x (T x ((K y z)*u))) :=
  (Eq.trans (e2348 x ((K (b y (1:X)) z)*u)) (congrArg (fun j : X => (b x j)) (e10300 x y z u)))
theorem e10361 [Identities X] (x y z u : X) : (K x ((K (b y (1:X)) z)*u)) = (K x ((K y z)*u)) :=
  (Eq.symm (Eq.trans (e2348 x ((K y z)*u)) (Eq.symm (e10360 x y z u))))
theorem e10362 [Identities X] (x y z u : X) : (K x ((K y z)*(b y u))) = (K x (u*(T (b u (b y u)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2849 y z u))) (e10361 x y z (b y u))))
theorem e10363 [Identities X] (x y z u : X) : (K x ((y*z)*(T (b (y*z) (b (z*(K y z)) (y*z))) u))) = (K x ((K (z*(K y z)) u)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K (z*(K y z)) u)*j))) (e10359 z y))) (e10362 x (z*(K y z)) u (y*z))))
theorem e10364 [Identities X] (x y z u : X) : (K x ((y*z)*(T (b (y*z) (b (z*(K y z)) (y*z))) u))) = (K x ((K z (T u y))*y)) :=
  (Eq.trans (e10363 x y z u) (congrArg (fun j : X => (K x (j*y))) (e2969 z y u)))
theorem e10365 [Identities X] (x y z u : X) : (K x ((y*z)*(T (b (y*z) (b (z*(K y z)) (y*z))) u))) = (K x (y*(K z u))) :=
  (Eq.trans (e10364 x y z u) (congrArg (fun j : X => (K x j)) (e2595 z u y)))
theorem e10366 [Identities X] (x y z u : X) : (K x ((y*z)*(T (b (y*z) y) u))) = (K x (y*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*z)*(T (b (y*z) j) u)))) (e10359 z y))) (e10365 x y z u))
theorem e10367 [Identities X] (x y z u : X) : (K x (y*(z*(T (b z (1:X)) u)))) = (K x (y*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e251 y z u))) (e10366 x y z u))
theorem e10368 [Identities X] (x y z u : X) : (K x (y*(K (b z (1:X)) u))) = (K x (y*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2360 z u))) (e10367 x y z u))
theorem e10369 [Identities X] (x y z u : X) : (K (x*(K (b y (1:X)) z)) u) = (s (1:X) (K u (x*(K y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e10368 u x y z))) (e2533 u (x*(K (b y (1:X)) z)))))
theorem e10370 [Identities X] (x y z u : X) : (K (x*(K (b y (1:X)) z)) u) = (K (x*(K y z)) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e10369 x y z u))) (e2533 u (x*(K y z))))
theorem e10371 [Identities X] (x y z : X) : (s (x*(K (b (b x y) (1:X)) z)) y) = (T (s x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e2361 y x z))) (e468 y x z))
theorem e10372 [Identities X] (x y z u : X) : (K (x*(K (b (b x y) (1:X)) z)) (T u y)) = (K (y*(T (s x y) z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (y*j) u)) (e10371 x y z))) (e5156 y (x*(K (b (b x y) (1:X)) z)) u)))
theorem e10373 [Identities X] (x y z u : X) : (K (x*(K (b x y) z)) (T u y)) = (K (y*(T (s x y) z)) u) :=
  (Eq.trans (Eq.symm (e10370 x (b x y) z (T u y))) (e10372 x y z u))
theorem e10374 [Identities X] (x y z : X) : ((K x (b y (1:X)))*(T z (K x y))) = (z*(K x (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y (1:X)))*j)) (e3358 z x y))) (e23 (K x (b y (1:X))) z))
theorem e10375 [Identities X] (x y z u : X) : (b x (T x ((K y z)*u))) = (K x ((K z y)*u)) :=
  (Eq.symm (Eq.trans (e2348 x ((K z y)*u)) (congrArg (fun j : X => (b x j)) (e10280 x z y u))))
theorem e10376 [Identities X] (x y z u : X) : (K x ((K y z)*u)) = (K x ((K z y)*u)) :=
  (Eq.trans (e2348 x ((K y z)*u)) (e10375 x y z u))
theorem e10377 [Identities X] (x y z u : X) : (K x ((K y (b z (1:X)))*u)) = (K x ((K z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10361 x z y u)) (e10376 x (b z (1:X)) y u)))
theorem e10378 [Identities X] (x y z u : X) : (K x ((K y z)*(T u (K z y)))) = (K x (u*(K z (b y (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10374 z y u))) (e10377 x z y (T u (K z y)))))
theorem e10379 [Identities X] (x y z u : X) : (K x (y*(K z (b u (1:X))))) = (K x (y*(K u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10351 u z y))) (e10378 x u z y)))
theorem e10380 [Identities X] (x y z u : X) : (K (x*(K y (b z (1:X)))) u) = (s (1:X) (K u (x*(K z y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e10379 u x y z))) (e2533 u (x*(K y (b z (1:X)))))))
theorem e10381 [Identities X] (x y z u : X) : (K (x*(K y (b z (1:X)))) u) = (K (x*(K z y)) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e10380 x y z u))) (e2533 u (x*(K z y))))
theorem e10382 [Identities X] (x y z u : X) : (K ((s (x*(b y z)) x)*y) u) = (K (z*(K x (b (b z y) (1:X)))) (T u y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u y))) (Eq.symm (e4156 z x y)))) (e4746 y (s (x*(b y z)) x) u)))
theorem e10383 [Identities X] (x y z u : X) : (K ((s (x*(b y z)) x)*y) u) = (K (z*(K (b z y) x)) (T u y)) :=
  (Eq.trans (e10382 x y z u) (e10381 z x (b z y) (T u y)))
theorem e10384 [Identities X] (x y z u : X) : (K ((s (x*(b y z)) x)*y) u) = (K (y*(T (s z y) x)) u) :=
  (Eq.trans (e10383 x y z u) (e10373 z y x u))
theorem e10385 [Identities X] (x y z u : X) : ((b x y)*(s (z*(b (b x y) (b x u))) z)) = (b x (y*(s (z*(b y u)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*(s (z*(b y j)) z)))) (e3 x u))) (e6572 x y z (b x u))))
theorem e10386 [Identities X] (x y z : X) : (K ((b x (1:X))*y) (T z x)) = (K (y*(b x (1:X))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e4746 (b x (1:X)) y z)) (e3362 ((b x (1:X))*y) z x)))
theorem e10387 [Identities X] (x y z u : X) : (K ((s (x*(b (b y (1:X)) (b y z))) x)*(b y (1:X))) u) = (K (b y ((1:X)*(s (x*(b (1:X) z)) x))) (T u y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u y))) (e10385 y (1:X) x z))) (e10386 y (s (x*(b (b y (1:X)) (b y z))) x) u)))
theorem e10388 [Identities X] (x y z u : X) : (K ((s (x*(b (b y (1:X)) (b y z))) x)*(b y (1:X))) u) = (K (b y ((1:X)*(s (x*z) x))) (T u y)) :=
  (Eq.trans (e10387 x y z u) (congrArg (fun j : X => (K (b y ((1:X)*(s (x*j) x))) (T u y))) (e10 z)))
theorem e10389 [Identities X] (x y z u : X) : (K ((s (x*(b (b y (1:X)) (b y z))) x)*(b y (1:X))) u) = (K (b y (s (x*z) x)) (T u y)) :=
  (Eq.trans (e10388 x y z u) (congrArg (fun j : X => (K (b y j) (T u y))) (e8 (s (x*z) x))))
theorem e10390 [Identities X] (x y z u : X) : (K ((s (x*(b (b y (1:X)) (b y z))) x)*(b y (1:X))) u) = (K (s (s (x*z) x) y) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e10389 x y z u))) (e4094 y (s (x*z) x) u))
theorem e10391 [Identities X] (x y z u : X) : (K (s (s (x*y) x) z) u) = (K ((b z (1:X))*(T (s (b z y) (b z (1:X))) x)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e10384 x (b z (1:X)) (b z y) u)) (e10390 x z y u)))
theorem e10392 [Identities X] (x y z u : X) : (K (x*(T (b x y) z)) (T u x)) = (K (x*(T (s y x) z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u x))) (e100 y x z))) (e5155 (T (s y x) z) x u))
theorem e10393 [Identities X] (x y z u : X) : (K ((b x (1:X))*(T (b (b x (1:X)) y) z)) (T u x)) = (K ((b x (1:X))*(T (s y (b x (1:X))) z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e10392 (b x (1:X)) y z u)) (e3362 ((b x (1:X))*(T (b (b x (1:X)) y) z)) u x)))
theorem e10394 [Identities X] (x y z u : X) : (K (b x (T (x*y) z)) (T u x)) = (K ((b x (1:X))*(T (s y (b x (1:X))) z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u x))) (e248 x y z))) (e10393 x y z u))
theorem e10395 [Identities X] (x y z u : X) : (K (b x (T (x*y) z)) (T u x)) = (K (b x (T (y*x) z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e3563 x y z))) (e2562 (b x (T (x*y) z)) x u)))
theorem e10396 [Identities X] (x y z u : X) : (K ((b x (1:X))*(T (s y (b x (1:X))) z)) u) = (K (b x (T (y*x) z)) u) :=
  (Eq.trans (Eq.symm (e10394 x y z u)) (e10395 x y z u))
theorem e10397 [Identities X] (x y z u : X) : (K (b x (T ((b x y)*x) z)) u) = (K (s (s (z*y) z) x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e10391 z y x u))) (e10396 x (b x y) z u)))
theorem e10398 [Identities X] (x y z u : X) : (K (T (b x (T y z)) x) u) = (K (s (s (z*y) z) x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e10358 x y z))) (e10397 x y z u))
theorem e10399 [Identities X] (x y z : X) : (K (T (b x y) x) z) = (K (s y x) z) :=
  (Eq.trans (e2521 (b x y) x z) (e8316 x y z))
theorem e10400 [Identities X] (x y z u : X) : (K (s (s (x*y) x) z) u) = (K (s (T y x) z) u) :=
  (Eq.trans (Eq.symm (e10398 z y x u)) (e10399 z (T y x) u))
theorem e10401 [Identities X] (x y z : X) : (T (s (x*y) x) z) = (T (y*(K x y)) z) :=
  (Eq.symm (e16 (T (s (x*y) x) z) x (x*(T y z)) (T (y*(K x y)) z) (e174 x y z) (e2788 y x z)))

end AimBound.Cert
