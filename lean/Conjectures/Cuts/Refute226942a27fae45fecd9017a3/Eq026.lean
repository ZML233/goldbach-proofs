import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq025

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:8834. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e14877 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b (b y x) (1:X)) (K z u)) = (a u y (K ((b y x)*y) z)) :=
  (Eq.trans (e14876 x y z u) (congrArg (fun j : X => (a u y j)) (e14848 (b y x) y z)))
theorem e14878 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b (b y x) (1:X)) (K z u)) = (a u y (K x (T z y))) :=
  (Eq.trans (e14877 x y z u) (congrArg (fun j : X => (a u y j)) (e5158 y x z)))
theorem e14879 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b (b y x) (1:X)) (K z u)) = (a x y (K z u)) :=
  (Eq.symm (e12439 (a x y (K z u)) (a u y (K x (T z y))) (a x (b (b y x) (1:X)) (K z u)) (Eq.symm (e13297 u y x z y)) (e14878 x y z u)))
theorem e14880 [Identities X] (x y z : X) : ((K x (b y z))*y) = (y*(K x (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*y)) (e43 z y))) (e2595 x (s z y) y))
theorem e14881 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (K z (b y (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e12487 z y)))) (e4101 x y z))
theorem e14882 [Identities X] [FlexibleAll X] (x y z : X) : (((K x (b y (1:X)))*y)*z) = ((K x (b y (1:X)))*(y*z)) :=
  (Eq.symm (e12964 (K x (b y (1:X))) y z (((K x (b y (1:X)))*y)*z) (e14881 (s (((K x (b y (1:X)))*y)*z) ((K x (b y (1:X)))*y)) y x)))
theorem e14883 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K y (s (1:X) x)))*z) = ((K y (b x (1:X)))*(x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e14880 y x (1:X)))) (e14882 y x z))
theorem e14884 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K y (b x (1:X))))*z) = ((K y (b x (1:X)))*(x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y j))*z)) (e12528 x))) (e14883 x y z))
theorem e14885 [Identities X] (x y z : X) : (b (b (T (s x y) z) x) x) = (T (b y x) z) :=
  (e12519 x (T (b y x) z) (b (T (s x y) z) x) (e10158 x y z))
theorem e14886 [Identities X] (x y z : X) : (b (x*(K y (b x z))) z) = (T (b x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e10160 z x y))) (e14885 z x y))
theorem e14887 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*(K y (b x (1:X))))*z) u) = (K (b (T (b x (1:X)) y) z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) u)) (e14886 x y (1:X)))) (e14848 (x*(K y (b x (1:X)))) z u)))
theorem e14888 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((K x (b y (1:X)))*(y*z)) u) = (K (b (T (b y (1:X)) x) z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e14884 y x z))) (e14887 y x z u))
theorem e14889 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K ((K z (b u (1:X)))*(u*(b w v5))) w)) = (a x y (K (b w (b (T (b u (1:X)) z) v5)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e14888 z u (b w v5) w)))) (e13359 x y (T (b u (1:X)) z) w v5))
theorem e14890 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K (b z (b (T (b u (1:X)) w) v5)) z)) = v6 → (a x y (K (u*(b z v5)) z)) = v6 :=
  fun h1 => (e14691 x y w (b u (1:X)) (u*(b z v5)) z v6 (Eq.trans (e14889 x y w u z v5) h1))
theorem e14891 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K (b z (b (T u w) v5)) v6)) = (a v6 y (K x (b z (b u v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e12525 z (b (T u w) v5) v6)))) (e14745 x y v6 u w v5 z))
theorem e14892 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b x (b (b u (1:X)) w)))) = (a z y (K (u*(b x w)) x)) :=
  (Eq.symm (e14890 z y x u (1:X) w (a x y (K z (b x (b (b u (1:X)) w)))) (e14891 z y x (b u (1:X)) (1:X) w x)))
theorem e14893 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (z*(b u w)) u)) = (a u y (K x (b (b z (1:X)) w))) :=
  (Eq.symm (e13299 u y x (b (b z (1:X)) w) (a x y (K (z*(b u w)) u)) (e14892 u y x z w)))
theorem e14894 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (z*(b u w)) u)) = (a u y (K x (z*w))) :=
  (Eq.trans (e14893 x y z u w) (congrArg (fun j : X => (a u y j)) (e9073 x z w)))
theorem e14895 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (b x y) (T z (b y x))) u) = (K (s z (b x y)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s j (b x y)) u)) (e12840 z y x))) (e10497 (T z (b y x)) (b x y) u)))
theorem e14896 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (y*(T z (b x y)))) x) = (K (s z (b y x)) x) :=
  (Eq.symm (e12526 (K (s z (b y x)) x) (K (b (b y x) (T z (b x y))) x) (K (b x (y*(T z (b x y)))) x) (Eq.symm (e14895 y x z x)) (e13633 y x (T z (b x y)))))
theorem e14897 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((s (1:X) y)*z)) = (T x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*z))) (Eq.symm (e12528 y)))) (e14155 x y z))
theorem e14898 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(y*z)) (T u (x*y))) = (K ((L z y x)*(x*y)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e14202 x y z))) (e2562 (x*(y*z)) (x*y) u)))
theorem e14899 [Identities X] [FlexibleAll X] (x y z : X) : (K ((s (1:X) x)*y) z) = (K (b x y) z) :=
  (e12526 (K ((s (1:X) x)*y) z) (K ((b x (1:X))*y) z) (K (b x y) z) (e3704 x y z) (e12532 x y z))
theorem e14900 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x y (s (1:X) z))*((s (1:X) z)*y)) u) = (K (b z (y*x)) (T u ((s (1:X) z)*y))) :=
  (e12526 (K ((L x y (s (1:X) z))*((s (1:X) z)*y)) u) (K ((s (1:X) z)*(y*x)) (T u ((s (1:X) z)*y))) (K (b z (y*x)) (T u ((s (1:X) z)*y))) (Eq.symm (e14898 (s (1:X) z) y x u)) (e14899 z (y*x) (T u ((s (1:X) z)*y))))
theorem e14901 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x y (s (1:X) z))*((s (1:X) z)*y)) u) = (K (b z (y*x)) (T u (b z y))) :=
  (Eq.trans (e14900 x y z u) (congrArg (fun j : X => (K (b z (y*x)) j)) (e14897 u z y)))
theorem e14902 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x y (s (1:X) z))*((s (1:X) z)*y)) u) = (K (b z (y*(T x ((s (1:X) z)*y)))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e3085 (s (1:X) z) y x))) (e14899 z (y*(T x ((s (1:X) z)*y))) u))
theorem e14903 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x y (s (1:X) z))*((s (1:X) z)*y)) u) = (K (b z (y*(T x (b z y)))) u) :=
  (Eq.trans (e14902 x y z u) (congrArg (fun j : X => (K (b z (y*j)) u)) (e14897 x z y)))
theorem e14904 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (y*(T z (b x y)))) u) = (K (b x (y*z)) (T u (b x y))) :=
  (Eq.symm (e12526 (K (b x (y*z)) (T u (b x y))) (K ((L z y (s (1:X) x))*((s (1:X) x)*y)) u) (K (b x (y*(T z (b x y)))) u) (Eq.symm (e14901 z y x u)) (e14903 z y x u)))
theorem e14905 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (y*z)) (T x (b x y))) = (K (s z (b y x)) x) :=
  (Eq.symm (e12526 (K (s z (b y x)) x) (K (b x (y*(T z (b x y)))) x) (K (b x (y*z)) (T x (b x y))) (Eq.symm (e14896 x y z)) (e14904 x y z x)))
theorem e14906 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (y*z)) (T x y)) = (K (s z (b y x)) x) :=
  (e12526 (K (b x (y*z)) (T x y)) (K (b x (y*z)) (T x (b x y))) (K (s z (b y x)) x) (Eq.symm (e2840 (b x (y*z)) x y)) (e14905 x y z))
theorem e14907 [Identities X] (x y z : X) : ((K x (K y z))*(K x y)) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e2585 z y x))) (e4001 z y x))
theorem e14908 [Identities X] (x y z u : X) : ((K x (K (b x y) z))*u) = (u*(K x (K z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (Eq.symm (e4560 x y z)))) (e10994 x y z u))
theorem e14909 [Identities X] (x y z u : X) : ((K (b x y) (K x z))*u) = (u*(K x (K z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e2620 x (b x y) z))) (e14908 x y z u))
theorem e14910 [Identities X] (x y z : X) : ((K (b x y) x)*(K x (K z y))) = (K (b x y) (T x z)) :=
  (Eq.symm (e12526 (K (b x y) (T x z)) ((K (b x y) (K x z))*(K (b x y) x)) ((K (b x y) x)*(K x (K z y))) (Eq.symm (e14907 (b x y) x z)) (e14909 x y z (K (b x y) x))))
theorem e14911 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x (y*z)) x)*(K x (K y z))) = (K (b x (y*z)) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (y*z)) x)*(K x j))) (e12907 y z))) (e14910 x (y*z) y))
theorem e14912 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x (y*z)) x)*(K x (K y z))) = (K (s z (b y x)) x) :=
  (Eq.symm (e12439 (K (s z (b y x)) x) (K (b x (y*z)) (T x y)) ((K (b x (y*z)) x)*(K x (K y z))) (Eq.symm (e14906 x y z)) (e14911 x y z)))
theorem e14913 [Identities X] (x y z : X) : (b (s ((b x (y*z))*x) z) y) = (K x (b (s x z) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e3914 x z y))) (e2725 (s x z) y x))
theorem e14914 [Identities X] (x y z u : X) : (b (b (s ((b x (y*z))*x) z) y) (1:X)) = u → (K (b (s x z) y) x) = u :=
  fun h1 => (e13687 x (b (s x z) y) u (Eq.trans (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e14913 x y z))) h1))
theorem e14915 [Identities X] (x y z : X) : (K x (K y (z*x))) = (K y (K x z)) :=
  (Eq.symm (e12439 (K y (K x z)) (K y (K x (z*x))) (K x (K y (z*x))) (Eq.symm (e3335 y x z)) (e2620 x y (z*x))))
theorem e14916 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (b z u)))*(K x (s (b u z) y))) = (K x (b y (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(K x (s (b u z) y)))) (e12525 u z y))) (e13762 x (b u z) y))
theorem e14917 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(K y (s (b z u) w))) = (K y (b w (b z u))) → (K y (K w (b u z))) = x :=
  fun h1 => (e18 (K y (K w (b u z))) (K y (s (b z u) w)) x (Eq.trans (e14916 y w u z) (Eq.symm h1)))
theorem e14918 [Identities X] (x y z u : X) : (K x (b y ((b z u)*z))) = (K x (b y (T u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (T j z)))) (e3 z u))) (e10536 x y z (b z u))))
theorem e14919 [Identities X] (x y z u : X) : (K x (b y (z*(K (b u (1:X)) (z*u))))) = (K x (b y (T z (z*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e10344 z u))) (e14918 x y (z*u) z))
theorem e14920 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(K (b u (1:X)) (z*u))))) = (K x (b y (T z u))) :=
  (Eq.trans (e14919 x y z u) (congrArg (fun j : X => (K x (b y j))) (e12458 z u)))
theorem e14921 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (T z (z*u)))) = (K x (b y (T z u))) :=
  (e12526 (K x (b y (T z (z*u)))) (K x (b y (z*(K (b u (1:X)) (z*u))))) (K x (b y (T z u))) (Eq.symm (e14919 x y z u)) (e14920 x y z u))
theorem e14922 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (T z (b z u)))) = (K x (b y (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (T z j)))) (e3 z u))) (e14921 x y z (b z u))))
theorem e14923 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (b (b z u) u))) = (K x (b y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e145 z u))) (e14922 x y z u))
theorem e14924 [Identities X] (x y z u : X) : ((K x (K y z))*(K x (s (T z u) y))) = (K x (b y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (T z u) y)))) (e10830 x y z u))) (e11125 x y (T z u)))
theorem e14925 [Identities X] (x y z u : X) : ((K x (K y z))*(K z (s (T x u) y))) = (K z (b y (T x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s (T x u) y)))) (e2585 z y x))) (e14924 z y x u))
theorem e14926 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (b (b z u) u))) = ((K z (K y x))*(K x (s (T z u) y))) :=
  (e12439 (K x (b y (b (b z u) u))) (K x (b y (T z u))) ((K z (K y x))*(K x (s (T z u) y))) (e14923 x y z u) (e14925 z y x u))
theorem e14927 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y z))*(K z (s (b (b x u) u) y))) = (K z (b y (b (b x u) u))) :=
  (Eq.symm (Eq.trans (e14926 z y x u) (congrArg (fun j : X => ((K x (K y z))*(K z (s j y)))) (e12460 x u))))
theorem e14928 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (b z (b u z)))) = (K u (K y x)) :=
  (e14917 (K u (K y x)) x (b u z) z y (e14927 u y x z))
theorem e14929 [Identities X] (x y z u w v5 : X) : (K x (K y (L z u w))) = v5 → (K x (L (K z y) u w)) = v5 :=
  fun h1 => (e13452 x (K z y) u w v5 (Eq.trans (e4871 x z y u w) h1))
theorem e14930 [Identities X] (x y z u w v5 : X) : (K x (K y (L z u w))) = v5 → (K y (L (K z x) u w)) = v5 :=
  fun h1 => (e14929 y x z u w v5 (Eq.trans (e2620 y x (L z u w)) h1))
theorem e14931 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (K y z) u w)) = (K x (K y z)) :=
  (e14930 z x y u w (K x (K y z)) (e13577 z x y u w))
theorem e14932 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (b (b y z) u) w)) = (K x (K (b z (y*u)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3136 y z u w))) (e14931 x (b (b y z) u) w u y)))
theorem e14933 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x y) (K z u)) = (K z (K u (b y x))) :=
  (e13933 (K z u) y x (K z (K u (b y x))) (e2589 z u (b y x)))
theorem e14934 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x y) (K z u)) = w → (K u (K (b y x) z)) = w :=
  fun h1 => (e13559 z u (b y x) w (Eq.trans (Eq.symm (e14933 x y z u)) h1))
theorem e14935 [Identities X] (x y z u : X) : (K (b x (b y z)) (L u x y)) = (K (b (y*x) z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e212 x y z))) (e7216 (b x (b y z)) x y u)))
theorem e14936 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(K (b y (b z u)) (K x w))) = (T x (K (b (z*y) u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e14935 y z u w))) (e13579 x (b y (b z u)) w y z)))
theorem e14937 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (x*y) z) (K u w)) = (K (b y (b x z)) (K w u)) :=
  (e12425 w (K (b (x*y) z) (K u w)) (T w (K (b (x*y) z) u)) (K (b y (b x z)) (K w u)) (e2622 w (b (x*y) z) u) (e14936 w y x z u))
theorem e14938 [Identities X] (x y z u w : X) : (K (b (T x y) z) (K u w)) = (K (b x z) (K u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (K u w))) (e2705 x y z))) (e13475 x y (b (T x y) z) u w)))
theorem e14939 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b (T (x*y) (K y z)) u) (K w v5)) = (K (b y (b (T x (K y z)) u)) (K v5 w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) (K w v5))) (Eq.symm (e2686 x y z)))) (e14937 (T x (K y z)) y u w v5))
theorem e14940 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b x (b (T y (K x z)) u)) (K w v5)) = (K (b (y*x) u) (K v5 w)) :=
  (Eq.symm (e12526 (K (b (y*x) u) (K v5 w)) (K (b (T (y*x) (K x z)) u) (K v5 w)) (K (b x (b (T y (K x z)) u)) (K w v5)) (Eq.symm (e14938 (y*x) (K x z) u v5 w)) (e14939 y x z u v5 w)))
theorem e14941 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b x (b (T y (K x z)) u)) (K w v5)) = (K (b x (b y u)) (K w v5)) :=
  (Eq.symm (e12439 (K (b x (b y u)) (K w v5)) (K (b (y*x) u) (K v5 w)) (K (b x (b (T y (K x z)) u)) (K w v5)) (Eq.symm (e14937 y x u v5 w)) (e14940 x y z u w v5)))
theorem e14942 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b (x*(y*(K x z))) u) (K w v5)) = (K (b y (b (T (T x z) (K y z)) u)) (K v5 w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) (K w v5))) (e14445 x z y))) (e14937 (T (T x z) (K y z)) y u w v5))
theorem e14943 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b (x*(K y z)) (b y u)) (K w v5)) = (K (b x (b (T (T y z) (K x z)) u)) (K w v5)) :=
  (e12526 (K (b (x*(K y z)) (b y u)) (K w v5)) (K (b (y*(x*(K y z))) u) (K v5 w)) (K (b x (b (T (T y z) (K x z)) u)) (K w v5)) (Eq.symm (e14937 y (x*(K y z)) u v5 w)) (e14942 y x z u v5 w))
theorem e14944 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b (K x y) (b z (b x u))) (K w v5)) = (K (b z (b (T (T x y) (K z y)) u)) (K v5 w)) :=
  (e12526 (K (b (K x y) (b z (b x u))) (K w v5)) (K (b (z*(K x y)) (b x u)) (K v5 w)) (K (b z (b (T (T x y) (K z y)) u)) (K v5 w)) (Eq.symm (e14937 z (K x y) (b x u) v5 w)) (e14943 z x y u v5 w))
theorem e14945 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b x (b (T (T y z) (K x z)) u)) (K w v5)) = (K ((K z y)*(b x (b y u))) (K v5 w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (K v5 w))) (e2524 y z (b x (b y u))))) (e14944 y z x u v5 w)))
theorem e14946 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K ((K x y)*(b z (b y u))) (K w v5)) = (K (b z (b (T y x) u)) (K v5 w)) :=
  (Eq.symm (e12526 (K (b z (b (T y x) u)) (K v5 w)) (K (b z (b (T (T y x) (K z x)) u)) (K v5 w)) (K ((K x y)*(b z (b y u))) (K w v5)) (Eq.symm (e14941 z (T y x) x u v5 w)) (e14945 z y x u v5 w)))
theorem e14947 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b x (b (T y z) u)) (K w v5)) = (K (b x (b y u)) (K v5 w)) :=
  (Eq.symm (e12526 (K (b x (b y u)) (K v5 w)) (K ((K z y)*(b x (b y u))) (K v5 w)) (K (b x (b (T y z) u)) (K w v5)) (Eq.symm (e13475 z y (b x (b y u)) v5 w)) (e14946 z y x u v5 w)))
theorem e14948 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K (b (b (T y z) u) w) v5)) = (K (b w (b y u)) (K x v5)) :=
  (e14934 w (b (T y z) u) v5 x (K (b w (b y u)) (K x v5)) (e14947 w y z u v5 x))
theorem e14949 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K (b y ((T z u)*w)) v5)) = (K (b w (b z y)) (K x v5)) :=
  (e12526 (K x (K (b y ((T z u)*w)) v5)) (K x (K (b (b (T z u) y) w) v5)) (K (b w (b z y)) (K x v5)) (Eq.symm (e14932 x (T z u) y w v5)) (e14948 x z u y w v5))
theorem e14950 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y (z*u)) (b z y) (b z (1:X)))) = (K x (b (b z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e216 z y u (b z y) (b z (1:X))))) (e14491 x (b (b z y) u) (b z y) z))
theorem e14951 [Identities X] (x y z u : X) : (K x (K y z)) = u → (K z (K x y)) = u :=
  fun h1 => (e13334 y x z u (Eq.trans (e3683 y x z) h1))
theorem e14952 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K y (L z u w))) = v5 → (K x (K y z)) = v5 :=
  fun h1 => (e14951 y z x v5 (Eq.trans (Eq.symm (e13577 x y z u w)) h1))
theorem e14953 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K y (b (b z u) w))) = v5 → (K x (K y (b u (z*w)))) = v5 :=
  fun h1 => (e14952 x y (b u (z*w)) (b z u) (b z (1:X)) v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e14950 y u z w)) h1))
theorem e14954 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b x (b y z)) (K u w)) = v5 → (K u (K w (b z (y*x)))) = v5 :=
  fun h1 => (e14953 u w y z x v5 (Eq.trans (Eq.symm (e14933 x (b y z) u w)) h1))
theorem e14955 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (K (b y ((T z u)*w)) v5)) = v6 → (K x (K v5 (b y (z*w)))) = v6 :=
  fun h1 => (e14954 w z y x v5 v6 (Eq.trans (Eq.symm (e14949 x y z u w v5)) h1))
theorem e14956 [Identities X] (x y z : X) : (b x (T x (K y z))) = (K y (K z x)) :=
  (e12439 (b x (T x (K y z))) (K x (K y z)) (K y (K z x)) (Eq.symm (e2348 x (K y z))) (e2590 y z x))
theorem e14957 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (K y (b z (b y u)))) = (T x (K (b z u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e3449 y z u)))) (e13882 x y (b z u)))
theorem e14958 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (b y (b x z)) u)) = (b u (T u (K (b y z) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b u j)) (e14957 u x y z))) (e14956 u x (b y (b x z)))))
theorem e14959 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (b y (b x z)) u)) = (K (b y z) (K x u)) :=
  (Eq.symm (e12439 (K (b y z) (K x u)) (b u (T u (K (b y z) x))) (K x (K (b y (b x z)) u)) (Eq.symm (e14956 u (b y z) x)) (e14958 x y z u)))
theorem e14960 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x ((T y z)*u)) (K y w)) = (K y (K (b x ((K y z)*u)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y (K (b x j) w))) (e2704 y z u))) (e14959 y x ((T y z)*u) w)))
theorem e14961 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x ((T y z)*u)) (K y w)) = (K y (K ((b x u)*(K y z)) w)) :=
  (Eq.trans (e14960 x y z u w) (congrArg (fun j : X => (K y j)) (e14591 x y z u w)))
theorem e14962 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x ((T y z)*u)) (K y w)) = (K (b x u) (K y w)) :=
  (Eq.symm (e12439 (K (b x u) (K y w)) (K y (K ((b x u)*(K y z)) w)) (K (b x ((T y z)*u)) (K y w)) (Eq.symm (e13378 y (b x u) y z w)) (e14961 x y z u w)))
theorem e14963 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (b y ((T x z)*u)) w)) = (K (b y u) (K x w)) :=
  (e13501 (b y ((T x z)*u)) x w (K (b y u) (K x w)) (e14962 y x z u w))
theorem e14964 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (b z (x*u)))) = (K (b z u) (K x y)) :=
  (e14955 x z x (1:X) u y (K (b z u) (K x y)) (e14963 x z (1:X) u y))
theorem e14965 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b (b z u) w))) = (K x (K y (b u (z*w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2897 y z u w))) (e14931 x y (b (b z u) w) w z)))
theorem e14966 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (b z y))) = u → (K y (K z x)) = u :=
  fun h1 => (e13516 x z y u (Eq.trans (congrArg (fun j : X => (K x j)) (Eq.symm (e12562 y z))) h1))
theorem e14967 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (b z x))) = u → (K x (K z y)) = u :=
  fun h1 => (e14966 y x z u (Eq.trans (e2620 y x (b z x)) h1))
theorem e14968 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (b z (u*x)))) = (K x (K (b u z) y)) :=
  (Eq.symm (e14967 x y (b u z) (K x (K y (b z (u*x)))) (e14965 x y u z x)))
theorem e14969 [Identities X] (x y z u : X) : (K (s x y) (K z u)) = (K z (K u (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K z (K u j))) (e43 x y))) (e10807 z u (s x y) y)))
theorem e14970 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b (s x y) z)) = (K x (b x (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b x (j*z)))) (e97 x y))) (e13629 x (s x y) z)))
theorem e14971 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b x y))*(K z (K y x))) = (K x (T (b x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x y))*(K z j))) (e12584 x y))) (e3956 x (b x y) z))
theorem e14972 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (x*y) z) (x*(b x z))) = (K (b y (b x z)) (x*(b x z))) :=
  (e12526 (K (b (x*y) z) (x*(b x z))) (K (b y (b x z)) (L (x*(b x z)) (b x z) x)) (K (b y (b x z)) (x*(b x z))) (Eq.symm (e14578 y x z (x*(b x z)))) (e14205 (b y (b x z)) x (b x z)))
theorem e14973 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (b y z)) (y*(b y z))) = (K (b (y*x) z) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (y*x) z) j)) (e3 y z))) (e14972 y x z)))
theorem e14974 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (x*y) z) z) = (K (b y (b x z)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b y (b x z)) j)) (e3 x z))) (e14973 y x z)))
theorem e14975 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b x (1:X))*y) z) = u → (K (b x y) z) = u :=
  fun h1 => (e13933 z y x u (Eq.trans (Eq.symm (e12533 x y z)) h1))
theorem e14976 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b y (1:X))) x) = z → (K (b y x) x) = z :=
  fun h1 => (e14975 y x x z (Eq.trans (e5463 (b y (1:X)) x) h1))
theorem e14977 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x y) x) = z → (K (b y x) x) = z :=
  fun h1 => (e14976 x y z (Eq.trans (e13866 x y x) h1))
theorem e14978 [Identities X] (x y z : X) : (K x (L y y z)) = (K x y) :=
  (Eq.symm (e12526 (K x y) (L (K x y) y z) (K x (L y y z)) (Eq.symm (e2377 x y z)) (e3793 x y y z)))
theorem e14979 [Identities X] (x y z : X) : (L x (b (b y z) z) (b y z)) = (L x y (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (b y z))) (e165 z y))) (e7228 x z (b y z))))
theorem e14980 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y z (b u z))) = (K x (L y u (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14979 y u z))) (e13554 x y (b u z) z)))
theorem e14981 [Identities X] [FlexibleAll X] (x y z : X) : (K x (L y z (b z y))) = (K x y) :=
  (Eq.symm (e12526 (K x y) (K x (L y y (b z y))) (K x (L y z (b z y))) (Eq.symm (e14978 x y (b z y))) (e14980 x y y z)))
theorem e14982 [Identities X] (x y z u : X) : (K (s x (s y z)) (L u x z)) = (K (s (x*z) y) u) :=
  (Eq.symm (e12526 (K (s (x*z) y) u) (R (K (s x (s y z)) u) x z) (K (s x (s y z)) (L u x z)) (Eq.symm (e9464 x y z u)) (e13479 (s x (s y z)) u x z)))
theorem e14983 [Identities X] (x y z u : X) : (K (s (x*y) (z*y)) u) = (K (s x z) (L u x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x j) (L u x y))) (e15 z y))) (e14982 x (z*y) y u)))
theorem e14984 [Identities X] [FlexibleAll X] (x y z : X) : (K (s (x*(b x y)) (z*(b x y))) y) = (K (s x z) y) :=
  (Eq.symm (e12439 (K (s x z) y) (K (s x z) (L y x (b x y))) (K (s (x*(b x y)) (z*(b x y))) y) (Eq.symm (e14981 (s x z) y x)) (e14983 x (b x y) z y)))
theorem e14985 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x (y*(b z x))) x) = (K (s z y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s j (y*(b z x))) x)) (e3 z x))) (e14984 z x y))
theorem e14986 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (x*(b y z)) z) z) = (K (s y x) z) :=
  (e14977 z (x*(b y z)) (K (s y x) z) (e14985 z x y))
theorem e14987 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (b x y) (b z y)) y) = (K (s x z) y) :=
  (e12526 (K (b (b x y) (b z y)) y) (K (b (z*(b x y)) y) y) (K (s x z) y) (Eq.symm (e14974 z (b x y) y)) (e14986 z x y))
theorem e14988 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (y*(b z x))) x) = (K (s y z) x) :=
  (e12526 (K (b x (y*(b z x))) x) (K (b (b y x) (b z x)) x) (K (s y z) x) (Eq.symm (e13633 y x (b z x))) (e14987 y x z))
theorem e14989 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x (s y z)) y) = (K (b y (x*z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b y (x*j)) y)) (e97 y z))) (e14988 y x (s y z))))
theorem e14990 [Identities X] (x y z : X) : ((K x (s y (s x z)))*(s ((b x (y*z))*x) z)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s y (s x z)))*j)) (e3914 x z y))) (e3938 x y (s x z)))
theorem e14991 [Identities X] (x y z u : X) : (b (s x (s ((b y (x*z))*y) z)) u) = (b (K y (s x (s y z))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j (s ((b y (x*z))*y) z)) u)) (e14990 y x z))) (e12755 (K y (s x (s y z))) (s ((b y (x*z))*y) z) u))
theorem e14992 [Identities X] (x y : X) : (b (x*(s (s x y) x)) (T x (b y (1:X)))) = y :=
  (e117 (x*(s (s x y) x)) y (T x (b y (1:X))) (e1630 x y))
theorem e14993 [Identities X] (x y z u : X) : (b (x*(s (s x (K y (s z (s y u)))) x)) (T x (b (s z (s ((b y (z*u))*y) u)) (1:X)))) = (K y (s z (s y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s (s x (K y (s z (s y u)))) x)) (T x j))) (Eq.symm (e14991 z y u (1:X))))) (e14992 x (K y (s z (s y u)))))
theorem e14994 [Identities X] (x y z u : X) : (b (x*(s (x*(K (s y (s z u)) z)) x)) (T x (b (s y (s ((b z (y*u))*z) u)) (1:X)))) = (K z (s y (s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s j x)) (T x (b (s y (s ((b z (y*u))*z) u)) (1:X))))) (e2795 x z (s y (s z u))))) (e14993 x z y u))
theorem e14995 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(s (x*(K (b y (z*u)) y)) x)) (T x (b (s z (s ((b y (z*u))*y) u)) (1:X)))) = (K y (s z (s y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s (x*j) x)) (T x (b (s z (s ((b y (z*u))*y) u)) (1:X))))) (e14989 z y u))) (e14994 x z y u))
theorem e14996 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(K (b y (z*u)) (T y x))) (T x (b (s z (s ((b y (z*u))*y) u)) (1:X)))) = (K y (s z (s y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (T x (b (s z (s ((b y (z*u))*y) u)) (1:X))))) (e3952 x (b y (z*u)) y))) (e14995 x y z u))
theorem e14997 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K (b x (y*z)) x)*u) (T u (b (s y (s ((b x (y*z))*x) z)) (1:X)))) = (K x (s y (s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T u (b (s y (s ((b x (y*z))*x) z)) (1:X))))) (e2557 u (b x (y*z)) x))) (e14996 u x y z))
theorem e14998 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K (b x (y*z)) x)*u) (T u (b (K x (s y (s x z))) (1:X)))) = (K x (s y (s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (y*z)) x)*u) (T u j))) (e14991 y x z (1:X)))) (e14997 x y z u))
theorem e14999 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K (b x (y*z)) x)*u) (T u ((K (s y (s x z)) x)*(1:X)))) = (K x (s y (s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (y*z)) x)*u) (T u j))) (e2524 x (s y (s x z)) (1:X)))) (e14998 x y z u))
theorem e15000 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K (b x (y*z)) x)*u) (T u ((K (b x (y*z)) x)*(1:X)))) = (K x (s y (s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (y*z)) x)*u) (T u (j*(1:X))))) (e14989 y x z))) (e14999 x y z u))
theorem e15001 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K (b x (y*z)) x)*u) (T u (K (b x (y*z)) x))) = (K x (s y (s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (y*z)) x)*u) (T u j))) (e11 (K (b x (y*z)) x)))) (e15000 x y z u))
theorem e15002 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K (b x (y*z)) x)*u) (T u (K (y*z) x))) = (K x (s y (s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (y*z)) x)*u) (T u j))) (e12584 x (y*z)))) (e15001 x y z u))
theorem e15003 [Identities X] (x y z u : X) : (T ((K x y)*(K z u)) z) = ((K x (T y z))*(K z u)) :=
  (Eq.trans (e2715 (K x y) z u) (congrArg (fun j : X => (j*(K z u))) (Eq.symm (e2558 x y z))))
theorem e15004 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(K (x*y) z)) = (b y (T (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (x*y) z))) (Eq.symm (e13 x y)))) (e12933 y (x*y) z))
theorem e15005 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(K (y*x) z)) y) = ((T x y)*(K (x*y) z)) :=
  (e12439 (T (x*(K (y*x) z)) y) (b y (T (x*y) z)) ((T x y)*(K (x*y) z)) (e13990 x y z) (e15004 x y z))
theorem e15006 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K (z*(K x y)) u)) z) = ((K x (T y z))*(K ((K x y)*z) u)) :=
  (Eq.trans (e15005 (K x y) z u) (congrArg (fun j : X => (j*(K ((K x y)*z) u))) (Eq.symm (e2558 x y z))))
theorem e15007 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K ((z*(K y x))*(K x y)) u)) (z*(K y x))) = ((K x (T y (z*(K y x))))*(K (T z (K y x)) u)) :=
  (Eq.trans (e15006 x y (z*(K y x)) u) (congrArg (fun j : X => ((K x (T y (z*(K y x))))*(K j u))) (e3615 x y z)))
theorem e15008 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K ((z*(K y x))*(K x y)) u)) (z*(K y x))) = ((K x (T y z))*(K (T z (K y x)) u)) :=
  (Eq.trans (e15007 x y z u) (congrArg (fun j : X => ((K x j)*(K (T z (K y x)) u))) (e2651 y z x)))
theorem e15009 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K ((z*(K y x))*(K x y)) u)) (z*(K y x))) = ((K x (T y z))*(K z u)) :=
  (Eq.trans (e15008 x y z u) (congrArg (fun j : X => ((K x (T y z))*j)) (e11190 z y x u)))
theorem e15010 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K ((z*(K y x))*(K x y)) u)) (z*(K y x))) = (T ((K x y)*(K z u)) z) :=
  (Eq.symm (e12439 (T ((K x y)*(K z u)) z) ((K x (T y z))*(K z u)) (T ((K x y)*(K ((z*(K y x))*(K x y)) u)) (z*(K y x))) (e15003 x y z u) (e15009 x y z u)))
theorem e15011 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K z u)) (z*(K y x))) = (T ((K x y)*(K z u)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((K x y)*(K j u)) (z*(K y x)))) (e2474 z y x))) (e15010 x y z u))
theorem e15012 [Identities X] (x y z u : X) : ((x*y)*(K (y*x) z)) = u → ((K x y)*(T (y*x) z)) = u :=
  fun h1 => (e12930 (K x y) (y*x) z u (Eq.trans (congrArg (fun j : X => (j*(K (y*x) z))) (e2881 x y)) h1))
theorem e15013 [Identities X] [FlexibleAll X] (x y z u : X) : (s (T x y) ((K z u)*x)) = ((K x y)*(K u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (e2524 u z x))) (e12540 x y (K u z)))
theorem e15014 [Identities X] (x y z : X) : (x*(K y (b y z))) = (s z y) → (b y z) = x :=
  fun h1 => (e18 (b y z) (K y (b y z)) x (Eq.trans (e2717 y z) (Eq.symm h1)))
theorem e15015 [Identities X] (x y : X) : ((s x y)*(K (b y x) y)) = (b y x) :=
  (Eq.symm (e15014 ((s x y)*(K (b y x) y)) y x (e2474 (s x y) (b y x) y)))
theorem e15016 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(K z u))*(K (b ((K u z)*x) (T x y)) ((K u z)*x))) = (b ((K u z)*x) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b ((K u z)*x) (T x y)) ((K u z)*x)))) (e15013 x y u z))) (e15015 (T x y) ((K u z)*x)))
theorem e15017 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(K z u))*(K (b x ((K z u)*(T x y))) ((K u z)*x))) = (b ((K u z)*x) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(K z u))*j)) (e13939 u z x (T x y) ((K u z)*x)))) (e15016 x y z u))
theorem e15018 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(K z u))*(K (T ((K z u)*(K x y)) x) ((K u z)*x))) = (b ((K u z)*x) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(K z u))*(K j ((K u z)*x)))) (Eq.symm (e13913 (K z u) x y)))) (e15017 x y z u))
theorem e15019 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(K z u))*(K ((K z u)*(K x y)) (T ((K u z)*x) x))) = (b ((K u z)*x) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(K z u))*j)) (e2562 ((K z u)*(K x y)) x ((K u z)*x)))) (e15018 x y z u))
theorem e15020 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(K z u))*(K ((K z u)*(K x y)) (x*(K u z)))) = (b ((K u z)*x) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(K z u))*j)) (e11098 ((K z u)*(K x y)) (K u z) x))) (e15019 x y z u))
theorem e15021 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (K x y) (K z u))*(T ((K z u)*(K x y)) (x*(K u z)))) = (b ((K u z)*x) (T x y)) :=
  (e15012 (K x y) (K z u) (x*(K u z)) (b ((K u z)*x) (T x y)) (e15020 x y z u))
theorem e15022 [Identities X] [FlexibleAll X] (x y z u : X) : ((1:X)*(T ((K x y)*(K z u)) (z*(K y x)))) = (b ((K y x)*z) (T z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T ((K x y)*(K z u)) (z*(K y x))))) (e13991 z u x y))) (e15021 z u x y))
theorem e15023 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K z u)) (z*(K y x))) = (b ((K y x)*z) (T z u)) :=
  (e4773 (T ((K x y)*(K z u)) (z*(K y x))) (b ((K y x)*z) (T z u)) (e15022 x y z u))
theorem e15024 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K z u)) z) = (b ((K y x)*z) (T z u)) :=
  (e12526 (T ((K x y)*(K z u)) z) (T ((K x y)*(K z u)) (z*(K y x))) (b ((K y x)*z) (T z u)) (Eq.symm (e15011 x y z u)) (e15023 x y z u))
theorem e15025 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x (b x (y*z)))*(K u (K (y*z) x))) u) = (K x (s y (s x z))) :=
  (Eq.symm (e12439 (K x (s y (s x z))) (b ((K (b x (y*z)) x)*u) (T u (K (y*z) x))) (T ((K x (b x (y*z)))*(K u (K (y*z) x))) u) (Eq.symm (e15002 x y z u)) (e15024 x (b x (y*z)) u (K (y*z) x))))
theorem e15026 [Identities X] [FlexibleAll X] (x y z u : X) : (T (K x (T (b x (y*z)) u)) u) = (K x (s y (s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e14971 x (y*z) u))) (e15025 x y z u))
theorem e15027 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s y (s x z))) = (K x (b x (y*z))) :=
  (Eq.symm (e13931 x (b x (y*z)) (1:X) (K x (s y (s x z))) (e15026 x y z (1:X))))
theorem e15028 [Identities X] (x y z : X) : (b (K x (s y (s x z))) (K (s ((b x (y*z))*x) z) (b (s ((b x (y*z))*x) z) y))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.symm (e12526 (b (b (s ((b x (y*z))*x) z) y) (1:X)) (b (s y (s ((b x (y*z))*x) z)) (K (s ((b x (y*z))*x) z) (b (s ((b x (y*z))*x) z) y))) (b (K x (s y (s x z))) (K (s ((b x (y*z))*x) z) (b (s ((b x (y*z))*x) z) y))) (Eq.symm (e14839 y (s ((b x (y*z))*x) z))) (e14991 y x z (K (s ((b x (y*z))*x) z) (b (s ((b x (y*z))*x) z) y)))))
theorem e15029 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K (s ((b x (y*z))*x) z) (b (s ((b x (y*z))*x) z) y))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K (s ((b x (y*z))*x) z) (b (s ((b x (y*z))*x) z) y)))) (e15027 x y z))) (e15028 x y z))
theorem e15030 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K (s ((b x (y*z))*x) z) (K x (b (s x z) y)))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) (K (s ((b x (y*z))*x) z) j))) (e14913 x y z))) (e15029 x y z))
theorem e15031 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K (s ((b x (y*z))*x) z) (K x (b x (z*y))))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) (K (s ((b x (y*z))*x) z) j))) (e14970 x z y))) (e15030 x y z))
theorem e15032 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K x (K (b x (z*y)) (b z ((b x (y*z))*x))))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) j)) (e14969 ((b x (y*z))*x) z x (b x (z*y))))) (e15031 x y z))
theorem e15033 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K x (K (b (b x (y*z)) z) (b x (z*y))))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) j)) (e14968 x (b x (z*y)) z (b x (y*z))))) (e15032 x y z))
theorem e15034 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K x (K (b x (z*y)) (b (b x (y*z)) z)))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) j)) (e3184 x (b (b x (y*z)) z) (b x (z*y))))) (e15033 x y z))
theorem e15035 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K x (K (b x (z*y)) (b (y*z) (x*z))))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) j)) (e14965 x (b x (z*y)) x (y*z) z))) (e15034 x y z))
theorem e15036 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K (b (y*z) z) (K x (b x (z*y))))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) j)) (e14964 x (b x (z*y)) (y*z) z))) (e15035 x y z))
theorem e15037 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K (z*y) (K x (b (y*z) z)))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) j)) (e13744 (b (y*z) z) x (z*y)))) (e15036 x y z))
theorem e15038 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K (z*y) (K x (b z (b y z))))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) (K (z*y) (K x j)))) (e12765 y z))) (e15037 x y z))
theorem e15039 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K y (K x (z*y)))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) j)) (e14928 (z*y) x z y))) (e15038 x y z))
theorem e15040 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x (b x (y*z))) (K x (K y z))) = (b (b (s ((b x (y*z))*x) z) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b x (y*z))) j)) (e14915 y x z))) (e15039 x y z))
theorem e15041 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (s ((b x (y*z))*x) z) y) (1:X)) = ((K (b x (y*z)) x)*(K x (K y z))) :=
  (Eq.symm (e13891 x (b x (y*z)) (K x (K y z)) (b (b (s ((b x (y*z))*x) z) y) (1:X)) (e15040 x y z)))
theorem e15042 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x (y*z)) x)*(K x (K y z))) = (K (b (s x z) y) x) :=
  (Eq.symm (e14914 x y z ((K (b x (y*z)) x)*(K x (K y z))) (e15041 x y z)))
theorem e15043 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x (b y z)) z) = (K (b (s z x) y) z) :=
  (e12526 (K (s x (b y z)) z) ((K (b z (y*x)) z)*(K z (K y x))) (K (b (s z x) y) z) (Eq.symm (e14912 z y x)) (e15042 z y x))
theorem e15044 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x (b y z)) z) = (K (b z (x*y)) z) :=
  (Eq.symm (e12439 (K (b z (x*y)) z) (K (b (s z x) y) z) (K (s x (b y z)) z) (Eq.symm (e13632 z x y)) (e15043 x y z)))
theorem e15045 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x (b y z)) z) = (K (x*(b z y)) z) :=
  (Eq.symm (e12439 (K (x*(b z y)) z) (K (b z (x*y)) z) (K (s x (b y z)) z) (Eq.symm (e10137 z x y)) (e15044 x y z)))
theorem e15046 [Identities X] (x y z : X) : ((K x (b y z))*(K x (K z y))) = (K x (s z y)) :=
  (Eq.symm (e12526 (K x (s z y)) ((K x (K y z))*(K x (b y z))) ((K x (b y z))*(K x (K z y))) (Eq.symm (e3339 x y z)) (e10994 x y z (K x (b y z)))))
theorem e15047 [Identities X] (x y z u w : X) : (K x (K ((T y z)*u) w)) = (K x (K (y*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K j w))) (e2577 y z u))) (e13535 x y z (y*u) w))
theorem e15048 [Identities X] (x y z u : X) : (K x (b y ((T z x)*u))) = (K x (b y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e5440 x z u))) (e2895 x y z ((T z x)*u))))
theorem e15049 [Identities X] (x y z u : X) : ((K x (b y (z*u)))*(K x (K ((T z x)*u) y))) = (K x (s ((T z x)*u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (K ((T z x)*u) y)))) (e15048 x y z u))) (e15046 x y ((T z x)*u)))
theorem e15050 [Identities X] (x y z u : X) : ((K x (b y (z*u)))*(K x (K (z*u) y))) = (K x (s ((T z x)*u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y (z*u)))*j)) (e15047 x z x u y))) (e15049 x y z u))
theorem e15051 [Identities X] (x y z u : X) : (K x (s ((T y x)*z) u)) = (K x (s (y*z) u)) :=
  (Eq.symm (e12526 (K x (s (y*z) u)) ((K x (b u (y*z)))*(K x (K (y*z) u))) (K x (s ((T y x)*z) u)) (Eq.symm (e15046 x u (y*z))) (e15050 x u y z)))
theorem e15052 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K ((T z u)*w) v5)) = (a x y (K (w*z) v5)) :=
  (e13295 v5 y x ((T z u)*w) (a x y (K (w*z) v5)) (e14710 v5 y x z u w))
theorem e15053 [Identities X] (x y z : X) : (K x ((T y x)*z)) = (K x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5440 x y z))) (e12979 x y ((T y x)*z))))
theorem e15054 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (T y x) (K ((T y x)*z) u))*(K x (s ((T y x)*u) ((b z (1:X))*u)))) = (K x (y*z)) :=
  (Eq.symm (e12439 (K x (y*z)) (K x ((T y x)*z)) ((a x (T y x) (K ((T y x)*z) u))*(K x (s ((T y x)*u) ((b z (1:X))*u)))) (Eq.symm (e15053 x y z)) (e13697 x (T y x) z u)))
theorem e15055 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (T y x) (K (z*y) u))*(K x (s ((T y x)*u) ((b z (1:X))*u)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s ((T y x)*u) ((b z (1:X))*u))))) (e15052 x (T y x) y x z u))) (e15054 x y z u))
theorem e15056 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (z*y) u))*(K x (s ((T y x)*u) ((b z (1:X))*u)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s ((T y x)*u) ((b z (1:X))*u))))) (e14871 x y (K (z*y) u)))) (e15055 x y z u))
theorem e15057 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (z*y) u))*(K x (s (y*u) ((b z (1:X))*u)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K (z*y) u))*j)) (e15051 x y u ((b z (1:X))*u)))) (e15056 x y z u))
theorem e15058 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (b (b y z) (1:X)) (K (u*(b (b y z) (1:X))) z))*(K x (s ((b (s z y) (1:X))*(y*(s z y))) ((b u (1:X))*z)))) = (K x ((b (b y z) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x (b (b y z) (1:X)) (K (u*(b (b y z) (1:X))) z))*(K x (s j ((b u (1:X))*z))))) (Eq.symm (e14847 z y)))) (e15057 x (b (b y z) (1:X)) u z))
theorem e15059 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (b (b y z) (1:X)) (K (s u (b y z)) z))*(K x (s ((b (s z y) (1:X))*(y*(s z y))) ((b u (1:X))*z)))) = (K x ((b (b y z) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x (b (b y z) (1:X)) j)*(K x (s ((b (s z y) (1:X))*(y*(s z y))) ((b u (1:X))*z))))) (e13866 u (b y z) z))) (e15058 x y z u))
theorem e15060 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (b (b y z) (1:X)) (K (u*(b z y)) z))*(K x (s ((b (s z y) (1:X))*(y*(s z y))) ((b u (1:X))*z)))) = (K x ((b (b y z) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x (b (b y z) (1:X)) j)*(K x (s ((b (s z y) (1:X))*(y*(s z y))) ((b u (1:X))*z))))) (e15045 u y z))) (e15059 x y z u))
theorem e15061 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (b (b y x) (1:X)) (K z (u*y)))*(K z (s ((b (s x y) (1:X))*(y*(s x y))) ((b u (1:X))*x)))) = (K z ((b (b y x) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s ((b (s x y) (1:X))*(y*(s x y))) ((b u (1:X))*x))))) (e14894 z (b (b y x) (1:X)) u x y))) (e15060 z y x u))
theorem e15062 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z (u*y)))*(K z (s ((b (s x y) (1:X))*(y*(s x y))) ((b u (1:X))*x)))) = (K z ((b (b y x) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s ((b (s x y) (1:X))*(y*(s x y))) ((b u (1:X))*x))))) (e14879 x y z (u*y)))) (e15061 x y z u))
theorem e15063 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z (u*y)))*(K z (s ((b (b y x) (1:X))*x) ((b u (1:X))*x)))) = (K z ((b (b y x) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K z (u*y)))*(K z (s j ((b u (1:X))*x))))) (e14847 x y))) (e15062 x y z u))
theorem e15064 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z (u*y)))*(K z (s (x*(b (s x y) (1:X))) ((b u (1:X))*x)))) = (K z ((b (b y x) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K z (u*y)))*j)) (e14838 z y x ((b u (1:X))*x)))) (e15063 x y z u))
theorem e15065 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z (u*y)))*(K z (s (x*(b (s x y) (1:X))) ((b u (1:X))*x)))) = (K z (b (b y x) u)) :=
  (Eq.symm (e12439 (K z (b (b y x) u)) (K z ((b (b y x) (1:X))*u)) ((a x y (K z (u*y)))*(K z (s (x*(b (s x y) (1:X))) ((b u (1:X))*x)))) (Eq.symm (e14151 z (b y x) u)) (e15064 x y z u)))
theorem e15066 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (z*y) u))*(K x (s (u*(b (s u y) (1:X))) ((b z (1:X))*u)))) = (K x (b (b y u) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (u*(b (s u y) (1:X))) ((b z (1:X))*u))))) (Eq.symm (e9066 x y (z*y) u)))) (e15065 u y x z))
theorem e15067 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (z*y) u))*(K x (s (s u (s u y)) ((b z (1:X))*u)))) = (K x (b (b y u) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K (z*y) u))*j)) (e14833 x u (s u y) ((b z (1:X))*u)))) (e15066 x y z u))
theorem e15068 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (z*y) u))*(K x (s (T y u) ((b z (1:X))*u)))) = (K x (b (b y u) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K (z*y) u))*j)) (e13786 x u y ((b z (1:X))*u)))) (e15067 x y z u))
theorem e15069 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (b y z) u)) = (K x ((b z y)*u)) :=
  (Eq.symm (e12526 (K x ((b z y)*u)) ((a x y (K (u*y) z))*(K x (s (T y z) ((b u (1:X))*z)))) (K x (b (b y z) u)) (Eq.symm (e13706 x y u z)) (e15068 x y u z)))
theorem e15070 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y (z*u))*(b u (b z y)))) = (a (b u y) u (K z x)) :=
  (Eq.symm (e12526 (a (b u y) u (K z x)) (K x (b (b (z*u) y) (b u (b z y)))) (K x ((b y (z*u))*(b u (b z y)))) (Eq.symm (e13361 x z u y)) (e15069 x (z*u) y (b u (b z y)))))
theorem e15071 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y z (K u x))) = (L x z (K y u)) :=
  (e12439 (x*(a y z (K u x))) (T x (a u z y)) (L x z (K y u)) (e12603 x y z u) (e13160 x z y u))
theorem e15072 [Identities X] (x y z u : X) : (a x (b y z) (K u y)) = (a u z (K y x)) :=
  (Eq.symm (e12526 (a u z (K y x)) (a u (b y z) (K y x)) (a x (b y z) (K u y)) (Eq.symm (e13641 u y z x)) (e9066 u (b y z) y x)))
theorem e15073 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x y)*z) (b x (y*z))) = (a x (b x y) z) :=
  (Eq.symm (Eq.trans (e13206 x (b x y) z) (congrArg (fun j : X => (b ((b x y)*z) (b x (j*z)))) (e3 x y))))
theorem e15074 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((b y z)*u) (b y (z*u)))) = (a x (b y z) (K u y)) :=
  (Eq.symm (Eq.trans (e13311 x (b y z) u y) (congrArg (fun j : X => (K x j)) (Eq.symm (e15073 y z u)))))
theorem e15075 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((b y z)*u) (b y (z*u)))) = (a u z (K y x)) :=
  (Eq.symm (e12439 (a u z (K y x)) (a x (b y z) (K u y)) (K x (b ((b y z)*u) (b y (z*u)))) (Eq.symm (e15072 x y z u)) (e15074 x y z u)))
theorem e15076 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b ((b y z)*u) (b y (z*u)))) = (x*(a u z (K y x))) :=
  (Eq.trans (e2349 x (b ((b y z)*u) (b y (z*u)))) (congrArg (fun j : X => (x*j)) (e15075 x y z u)))
theorem e15077 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b ((b y z)*u) (b y (z*u)))) = (L x z (K u y)) :=
  (Eq.symm (e12439 (L x z (K u y)) (x*(a u z (K y x))) (T x (b ((b y z)*u) (b y (z*u)))) (Eq.symm (e15071 x u z y)) (e15076 x y z u)))
theorem e15078 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (b y (z*u)) (T ((b y z)*u) (b ((b y z)*u) (b y (z*u)))))) = (a u z (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e451 (b y (z*u)) ((b y z)*u))))) (e15075 x y z u))
theorem e15079 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (b y (z*u)) (L ((b y z)*u) z (K u y)))) = (a u z (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (b y (z*u)) j))) (e15077 ((b y z)*u) y z u))) (e15078 x y z u))
theorem e15080 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z u)) = (K (a u y x) z) :=
  (Eq.symm (e12439 (K (a u y x) z) (a u y (K x z)) (a x y (K z u)) (Eq.symm (e12590 u y x z)) (e9066 x y z u)))
theorem e15081 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s x y)*(a z u (K y w))) = (s x (T y (a w u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (Eq.symm (e15080 z u y w)))) (e5349 x y (a w u z)))
theorem e15082 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(s w z)) = (s w (T z (a u y x))) :=
  (Eq.symm (e12439 (s w (T z (a u y x))) ((s w z)*(a x y (K z u))) ((a x y (K z u))*(s w z)) (Eq.symm (e15081 w z x y u)) (e13394 x y z u (s w z))))
theorem e15083 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(s w z)) = (s w (L z y (K x u))) :=
  (Eq.trans (e15082 x y z u w) (congrArg (fun j : X => (s w j)) (Eq.symm (e13160 z y x u))))
theorem e15084 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (L z u (K w v5)))) = (K x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e15083 w u z v5 y))) (e13599 x w u z v5 (s y z)))
theorem e15085 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (b y (z*u)) ((b y z)*u))) = (a u z (K y x)) :=
  (Eq.symm (e12526 (a u z (K y x)) (K x (s (b y (z*u)) (L ((b y z)*u) z (K u y)))) (K x (s (b y (z*u)) ((b y z)*u))) (Eq.symm (e15079 x y z u)) (e15084 x (b y (z*u)) ((b y z)*u) z u y)))
theorem e15086 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (a y z y)) = ((a u w u)*(b x (1:X))) :=
  (e150 (a y z y) x x ((a u w u)*(b x (1:X))) (e12648 y z x (b x (1:X)) u w))
theorem e15087 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y x)*((b z (1:X))*u)) = ((b z (a w v5 w))*u) :=
  (Eq.trans (e12667 x y (b z (1:X)) u (1:X) (1:X)) (congrArg (fun j : X => (j*u)) (Eq.symm (e15086 z w v5 (1:X) (1:X)))))
theorem e15088 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((b z (a u w u))*v5))) = (K x (y*((b z (1:X))*v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e15087 (1:X) (1:X) z v5 u w))) (e13815 x y (1:X) (1:X) ((b z (1:X))*v5)))
theorem e15089 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*((b z (1:X))*u))) = (K x (y*(b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e12530 z u))) (e14824 x y (b z u) z))
theorem e15090 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((b z (a u w u))*v5))) = (K x (y*(b z v5))) :=
  (e12526 (K x (y*((b z (a u w u))*v5))) (K x (y*((b z (1:X))*v5))) (K x (y*(b z v5))) (e15088 x y z u w v5) (e15089 x y z v5))
theorem e15091 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(s (T y x) z)) = (x*(s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e12541 y x z))) (e3937 x y (s y z)))
theorem e15092 [Identities X] (x y z u w : X) : (K x (y*(T z (s u w)))) = (K x (y*(T z (b w u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e14070 z u w))) (e11065 x y (T z (s u w)) (s u w) u)))
theorem e15093 [Identities X] [FlexibleAll X] (x y : X) : (T (x*y) (b y (1:X))) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b y (1:X)))) (e12464 y x))) (e12482 (y*x) y))
theorem e15094 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(T (z*u) (b u (1:X))))) = (K x (y*(u*(T z (K w v5))))) :=
  (Eq.symm (Eq.trans (e14239 x y u z w v5) (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e15093 z u)))))
theorem e15095 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(T (z*u) (b u (1:X))))) = (K x (y*(u*z))) :=
  (Eq.symm (e12439 (K x (y*(u*z))) (K x (y*(u*(T z (K (1:X) (1:X)))))) (K x (y*(T (z*u) (b u (1:X))))) (Eq.symm (e14239 x y u z (1:X) (1:X))) (e15094 x y z u (1:X) (1:X))))
theorem e15096 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(z*u)) (u*z))) = (K x ((z*u)*y)) :=
  (Eq.symm (e13445 x y (z*u) (K x (T (y*(z*u)) (u*z))) (e11562 x (y*(z*u)) z u)))
theorem e15097 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((y*z)*(T u z)) (z*u))) = (K x ((u*z)*(R y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (z*u)))) (e14370 y z u))) (e15096 x (R y z u) u z))
theorem e15098 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (b x y) y) z) = u → (K x (T z y)) = u :=
  fun h1 => (e13652 x y z u (Eq.trans (congrArg (fun j : X => (K j z)) (e12460 x y)) h1))
theorem e15099 [Identities X] (x y z u w : X) : (K x ((T y (T z u))*w)) = (K x ((T y z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*w))) (e2581 y z u))) (e14446 x (T y z) z u w))
theorem e15100 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b (b x y) y) ((T z u)*w)) = (K x (T ((T z (T u v5))*w) y)) :=
  (Eq.symm (e15098 x y ((T z (T u v5))*w) (K (b (b x y) y) ((T z u)*w)) (e15099 (b (b x y) y) z u v5 w)))
theorem e15101 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (T ((T y (T z u))*w) v5)) = v6 → (K x (T ((T y z)*w) v5)) = v6 :=
  fun h1 => (e15098 x v5 ((T y z)*w) v6 (Eq.trans (e15100 x v5 y z w u) h1))
theorem e15102 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (b (T (b y (1:X)) z) u) w)) = (K x (T ((T y z)*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b j u) w))) (Eq.symm (e13229 y z)))) (e9078 x (T y z) u w))
theorem e15103 [Identities X] (x y z : X) : ((K x y)*(z*(K y (T x z)))) = z :=
  (e2616 y x z (z*(K y (T x z))) (Eq.symm (e2557 z y x)))
theorem e15104 [Identities X] (x y z : X) : ((b x y)*(K z (T x (b x y)))) = (b (T x z) y) :=
  (Eq.symm (e12425 (K x z) (b (T x z) y) (b x y) ((b x y)*(K z (T x (b x y)))) (e2705 x z y) (e15103 x z (b x y))))
theorem e15105 [Identities X] (x y z u w : X) : (K x (T y (b (T z u) w))) = (K x (T y (b z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e15104 z w u))) (e10960 x y (b z w) u (T z (b z w))))
theorem e15106 [Identities X] (x y z u w : X) : (K x (T y (T z u))) = w → (K x (T y z)) = w :=
  fun h1 => (e13993 x (T y z) z u w (Eq.trans (congrArg (fun j : X => (K x j)) (e2581 y z u)) h1))
theorem e15107 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (s z u))) = w → (K x (T y (b u z))) = w :=
  fun h1 => (e15106 x y (b u z) (b u (s z u)) w (Eq.trans (congrArg (fun j : X => (K x (T y j))) (e12944 u z)) h1))
theorem e15108 [Identities X] (x y z : X) : ((K x (T y z))*(s z y)) = (s z (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s z y))) (Eq.symm (e2558 x y z)))) (e9726 x y z))
theorem e15109 [Identities X] (x y z u w : X) : (T x (s y (T z (K u w)))) = (T x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e15108 (K u w) z y))) (e13957 x u w (T z y) (s y z)))
theorem e15110 [Identities X] (x y z u w : X) : (T x (s y (T z (T u w)))) = (T x (s y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s y j))) (e2581 z u w))) (e15109 x y (T z u) u w))
theorem e15111 [Identities X] (x y z : X) : (T x (s (y*z) (x*z))) = (T x (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e49 y x z))) (e5511 x (s y x) z))
theorem e15112 [Identities X] (x y z : X) : (T x (s (y*z) (x*z))) = (T x (b x y)) :=
  (Eq.symm (e12439 (T x (b x y)) (T x (s y x)) (T x (s (y*z) (x*z))) (Eq.symm (e2238 x y)) (e15111 x y z)))
theorem e15113 [Identities X] (x y z : X) : (T x (s y (x*z))) = (T x (b x (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j (x*z)))) (e17 y z))) (e15112 x (s y z) z))
theorem e15114 [Identities X] (x y z u : X) : (L (T (b x (b y z)) u) x y) = (T (b (y*x) z) u) :=
  (Eq.trans (e41 (b x (b y z)) u x y) (congrArg (fun j : X => (T j u)) (e212 x y z)))
theorem e15115 [Identities X] (x y z : X) : (T x (L y z x)) = (x*(K x y)) :=
  (Eq.trans (e2349 x (L y z x)) (congrArg (fun j : X => (x*j)) (e3543 x y z)))
theorem e15116 [Identities X] (x y z u : X) : (T x (L y z x)) = u → (T x y) = u :=
  fun h1 => (e12992 x y u (Eq.trans (Eq.symm (e15115 x y z)) h1))
theorem e15117 [Identities X] (x y z u w : X) : (T x (T (b (x*y) z) u)) = w → (T x (T (b y (b x z)) u)) = w :=
  fun h1 => (e15116 x (T (b y (b x z)) u) y w (Eq.trans (congrArg (fun j : X => (T x j)) (e15114 y x z u)) h1))
theorem e15118 [Identities X] (x y z u : X) : (x*(T (K x y) z)) = u → (T x (T y z)) = u :=
  fun h1 => (e12992 x (T y z) u (Eq.trans (congrArg (fun j : X => (x*j)) (e2558 x y z)) h1))
theorem e15119 [Identities X] (x y z : X) : (T (K x y) (x*z)) = (K (T x z) y) :=
  (e12444 (K x y) (x*z) ((T x y)*z) (K (T x z) y) (e2577 x y z) (e11762 x z y))
theorem e15120 [Identities X] (x y z : X) : (x*(K (T x y) z)) = (T x (T z y)) :=
  (Eq.symm (Eq.trans (e2349 x (T z y)) (congrArg (fun j : X => (x*j)) (Eq.symm (e2562 x y z)))))
theorem e15121 [Identities X] (x y z : X) : (x*(T (K x y) (x*z))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e15119 x y z)))) (e15120 x z y))
theorem e15122 [Identities X] (x y z : X) : (T x (T y (x*z))) = (T x (T y z)) :=
  (e15118 x y (x*z) (T x (T y z)) (e15121 x y z))
theorem e15123 [Identities X] (x y z : X) : (T x (T (b (x*y) z) y)) = (T x (s z (x*y))) :=
  (e12526 (T x (T (b (x*y) z) y)) (T x (T (b (x*y) z) (x*y))) (T x (s z (x*y))) (Eq.symm (e15122 x (b (x*y) z) y)) (e7506 x (x*y) z))
theorem e15124 [Identities X] (x y z : X) : (T x (T (b y (b x z)) y)) = (T x (s z (x*y))) :=
  (e15117 x y z y (T x (s z (x*y))) (e15123 x y z))
theorem e15125 [Identities X] (x y z : X) : (T x (s (b x y) z)) = (T x (s y (x*z))) :=
  (e12526 (T x (s (b x y) z)) (T x (T (b z (b x y)) z)) (T x (s y (x*z))) (Eq.symm (e7506 x z (b x y))) (e15124 x z y))
theorem e15126 [Identities X] (x y z : X) : (T x (s (b x y) z)) = (T x (b x (s y z))) :=
  (Eq.symm (e12439 (T x (b x (s y z))) (T x (s y (x*z))) (T x (s (b x y) z)) (Eq.symm (e15113 x y z)) (e15125 x y z)))
theorem e15127 [Identities X] [FlexibleAll X] (x y z : X) : (T x (s y (b z (1:X)))) = (T x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13369 y z))) (e13923 x (s y (b z (1:X))) z)))
theorem e15128 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b x (s y (b z (1:X))))) = (T x ((b x y)*z)) :=
  (e12526 (T x (b x (s y (b z (1:X))))) (T x (s (b x y) (b z (1:X)))) (T x ((b x y)*z)) (Eq.symm (e15126 x y (b z (1:X)))) (e15127 x (b x y) z))
theorem e15129 [Identities X] (x y z u : X) : (L x (K y z) y) = u → x = u :=
  fun h1 => (e12492 x (K y z) y u (Eq.trans h1 (Eq.symm (e9944 u y z))))
theorem e15130 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) (b z (1:X))) = u → x = u :=
  fun h1 => (e15129 x (b z (1:X)) y u (Eq.trans (congrArg (fun j : X => (L x j (b z (1:X)))) (e12488 z y)) h1))
theorem e15131 [Identities X] [FlexibleAll X] (x y z : X) : (s x ((K y z)*(b z (1:X)))) = ((s x (b z (1:X)))*(K z y)) :=
  (Eq.symm (e15130 ((s x (b z (1:X)))*(K z y)) y z (s x ((K y z)*(b z (1:X)))) (e14725 x (b z (1:X)) z y)))
theorem e15132 [Identities X] [FlexibleAll X] (x y z : X) : ((s x (b y (1:X)))*(K y z)) = (s x (b (T y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2842 z y (1:X)))) (e15131 x z y)))
theorem e15133 [Identities X] [FlexibleAll X] (x y : X) : (s x (b (T y (b y (s x (b y (1:X))))) (1:X))) = (y*(s (s x (b y (1:X))) y)) :=
  (Eq.symm (e12526 (y*(s (s x (b y (1:X))) y)) ((s x (b y (1:X)))*(K y (b y (s x (b y (1:X)))))) (s x (b (T y (b y (s x (b y (1:X))))) (1:X))) (Eq.symm (e3195 (s x (b y (1:X))) y)) (e15132 x y (b y (s x (b y (1:X)))))))
theorem e15134 [Identities X] [FlexibleAll X] (x y : X) : (s x (b (T y ((b y x)*y)) (1:X))) = (y*(s (s x (b y (1:X))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (b j (1:X)))) (e15128 y x y))) (e15133 x y))
theorem e15135 [Identities X] [FlexibleAll X] (x y : X) : (s x (b (T y x) (1:X))) = (y*(s (s x (b y (1:X))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (b j (1:X)))) (e2305 y x))) (e15134 x y))
theorem e15136 [Identities X] [FlexibleAll X] (x y : X) : (b (T x (b y (1:X))) y) = (s y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (e13862 x y))) (e12756 y (T x (b y (1:X))))))
theorem e15137 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (b y z) (T u (b z y)))) = (K x (s u (b y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j (b y z)))) (e12840 u z y))) (e13752 x (T u (b z y)) (b y z))))
theorem e15138 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (y*(s (b z y) y)) (T u (b (T y (b z (1:X))) z)))) = (K x (s u (b z (T y (b z (1:X)))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (T u (b (T y (b z (1:X))) z))))) (e2158 z y))) (e15137 x z (T y (b z (1:X))) u))
theorem e15139 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (y*(s (b z y) y)) (T u (s z y)))) = (K x (s u (b z (T y (b z (1:X)))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*(s (b z y) y)) (T u j)))) (e15136 y z))) (e15138 x y z u))
theorem e15140 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (y*(s (b z y) y)) (T u (b y z)))) = (K x (s u (b z (T y (b z (1:X)))))) :=
  (Eq.symm (e12526 (K x (s u (b z (T y (b z (1:X)))))) (K x (b (y*(s (b z y) y)) (T u (s z y)))) (K x (b (y*(s (b z y) y)) (T u (b y z)))) (Eq.symm (e15139 x y z u)) (e14071 x (y*(s (b z y) y)) u z y)))
theorem e15141 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s y z) (T u (b y z)))) = (K x (s u (b z (T y (b z (1:X)))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (T u (b y z))))) (e13230 y z))) (e15140 x y z u))
theorem e15142 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s y z) (T u (b y z)))) = (K x (s u (s y z))) :=
  (Eq.trans (e15141 x y z u) (congrArg (fun j : X => (K x (s u j))) (e13863 z y)))
theorem e15143 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (b z (T u (b z (1:X)))))) = (K x (s y (s u z))) :=
  (e12526 (K x (s y (b z (T u (b z (1:X)))))) (K x (b (s u z) (T y (b u z)))) (K x (s y (s u z))) (Eq.symm (e15141 x u z y)) (e15142 x u z y))
theorem e15144 [Identities X] (x y z : X) : (((K x (b y (1:X)))*z)*(K z y)) = (T ((K x (b y (1:X)))*z) y) :=
  (Eq.symm (Eq.trans (e2349 ((K x (b y (1:X)))*z) y) (congrArg (fun j : X => (((K x (b y (1:X)))*z)*j)) (e9510 x y z))))
theorem e15145 [Identities X] (x y z : X) : (T ((K x (b y (1:X)))*z) y) = ((K x (b y (1:X)))*(T z y)) :=
  (Eq.symm (e12930 (K x (b y (1:X))) z y (T ((K x (b y (1:X)))*z) y) (e15144 x y z)))
theorem e15146 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (x*y) z)*((K x y)*u)) = ((T (x*y) z)*(b (y*x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) z)*j)) (e12830 x y u))) (e2577 (x*y) z (b (y*x) u)))
theorem e15147 [Identities X] (x y : X) : ((b x (b y x))*(T x (b y (1:X)))) = (b y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (b y x))*j)) (e1734 x y))) (e1157 x (b y x)))
theorem e15148 [Identities X] (x y : X) : ((b (x*y) (b y (x*y)))*(T (x*y) (b y (1:X)))) = (T x y) :=
  (Eq.symm (e12439 (T x y) (b y (x*y)) ((b (x*y) (b y (x*y)))*(T (x*y) (b y (1:X)))) (e13 x y) (e15147 (x*y) y)))
theorem e15149 [Identities X] (x y : X) : ((b (x*y) (T x y))*(T (x*y) (b y (1:X)))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*y) j)*(T (x*y) (b y (1:X))))) (Eq.symm (e13 x y)))) (e15148 x y))
theorem e15150 [Identities X] (x y : X) : ((b (x*y) y)*(T (y*x) (b x (1:X)))) = (T y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (y*x) (b x (1:X))))) (e5897 y x))) (e15149 y x))
theorem e15151 [Identities X] (x y z u : X) : (K x (L (s (b y z) u) u y)) = (K x (T (b (y*u) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2081 y z u)))) (e8303 x u (b (y*u) z)))
theorem e15152 [Identities X] (x y z u : X) : (K x (T (b (y*z) u) z)) = (K x (s ((b y u)*y) (z*y))) :=
  (e12526 (K x (T (b (y*z) u) z)) (K x (L (s (b y u) z) z y)) (K x (s ((b y u)*y) (z*y))) (Eq.symm (e15151 x y u z)) (e10251 x (b y u) z y))
theorem e15153 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (y*z) u) z)) = (K x (s (T u y) (z*y))) :=
  (Eq.symm (e12439 (K x (s (T u y) (z*y))) (K x (s ((b y u)*y) (z*y))) (K x (T (b (y*z) u) z)) (Eq.symm (e13751 x y u (z*y))) (e15152 x y z u)))
theorem e15154 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (b (z*u) u)) ((T (u*z) (b z (1:X)))*(b (z*u) u)))) = (K x (T (b (T u z) y) (T (u*z) (b z (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b j y) (T (u*z) (b z (1:X)))))) (e15150 z u))) (e15153 x (b (z*u) u) (T (u*z) (b z (1:X))) y)))
theorem e15155 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (b (z*u) u)) ((T (u*z) (b z (1:X)))*(b (z*u) u)))) = (K x (T (b (T u z) y) (z*u))) :=
  (Eq.trans (e15154 x y z u) (congrArg (fun j : X => (K x (T (b (T u z) y) j))) (e15093 u z)))
theorem e15156 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (b z (b u z))) ((T (z*u) (b u (1:X)))*(b (u*z) z)))) = (K x (T (b (T z u) y) (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T y j) ((T (z*u) (b u (1:X)))*(b (u*z) z))))) (e12765 u z))) (e15155 x y u z))
theorem e15157 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (b z (b u z))) ((K (z*u) (b u (1:X)))*((K z u)*z)))) = (K x (T (b (T z u) y) (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T y (b z (b u z))) j))) (Eq.symm (e15146 z u (b u (1:X)) z)))) (e15156 x y z u))
theorem e15158 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (b z (b u z))) ((K (z*u) (b u (1:X)))*(T z u)))) = (K x (T (b (T z u) y) (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T y (b z (b u z))) ((K (z*u) (b u (1:X)))*j)))) (Eq.symm (e2563 z u)))) (e15157 x y z u))
theorem e15159 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (b z (b u z))) (T ((K (z*u) (b u (1:X)))*z) u))) = (K x (T (b (T z u) y) (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T y (b z (b u z))) j))) (Eq.symm (e15145 (z*u) u z)))) (e15158 x y z u))
theorem e15160 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (b z (b u z))) (T (z*(K (u*z) (b u (1:X)))) u))) = (K x (T (b (T z u) y) (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T y (b z (b u z))) (T j u)))) (e4745 z u (b u (1:X))))) (e15159 x y z u))
theorem e15161 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (b z (b u z))) (b u (T (z*u) (b u (1:X)))))) = (K x (T (b (T z u) y) (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T y (b z (b u z))) j))) (e13990 z u (b u (1:X))))) (e15160 x y z u))
theorem e15162 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(b z (K y u)))) = (K x (s (T y u) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13505 y z u))) (e13373 x y z u y)))
theorem e15163 [Identities X] [FlexibleAll X] (x y z : X) : (K x (T (b y (1:X)) z)) = (K x (b (y*z) z)) :=
  (Eq.trans (e2961 x y z) (congrArg (fun j : X => (K x j)) (Eq.symm (e12765 y z))))
theorem e15164 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z (K y (b (u*w) w))))) = (K x (s (T y (T (b u (1:X)) w)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b z j)))) (e15163 y u w))) (e15162 x y z (T (b u (1:X)) w)))
theorem e15165 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (T y (T (b z (1:X)) u)) w)) = (K x (s (T y (b (z*u) u)) w)) :=
  (Eq.symm (e12526 (K x (s (T y (b (z*u) u)) w)) (K x (y*(b w (K y (b (z*u) u))))) (K x (s (T y (T (b z (1:X)) u)) w)) (Eq.symm (e15162 x y w (b (z*u) u))) (e15164 x y w z u)))
theorem e15166 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (T y (T (b z (1:X)) u)) w)) = (K x (s (T y (b u (b z u))) w)) :=
  (Eq.trans (e15165 x y z u w) (congrArg (fun j : X => (K x (s (T y j) w))) (e12765 z u)))
theorem e15167 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (T y (b z (b u z))) w)) = (K x (s (T y (b u (1:X))) w)) :=
  (Eq.symm (e12526 (K x (s (T y (b u (1:X))) w)) (K x (s (T y (T (b u (1:X)) z)) w)) (K x (s (T y (b z (b u z))) w)) (Eq.symm (e10968 x y (b u (1:X)) z w)) (e15166 x y u z w)))
theorem e15168 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T y z) u) (z*y))) = (K x (s (T u (b z (1:X))) (b z (T (y*z) (b z (1:X)))))) :=
  (e12526 (K x (T (b (T y z) u) (z*y))) (K x (s (T u (b y (b z y))) (b z (T (y*z) (b z (1:X)))))) (K x (s (T u (b z (1:X))) (b z (T (y*z) (b z (1:X)))))) (Eq.symm (e15161 x u y z)) (e15167 x u y z (b z (T (y*z) (b z (1:X))))))
theorem e15169 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T y z) u) (z*y))) = (K x (s (T u (b z (1:X))) (s (y*z) z))) :=
  (Eq.symm (e12439 (K x (s (T u (b z (1:X))) (s (y*z) z))) (K x (s (T u (b z (1:X))) (b z (T (y*z) (b z (1:X)))))) (K x (T (b (T y z) u) (z*y))) (Eq.symm (e15143 x (T u (b z (1:X))) z (y*z))) (e15168 x y z u)))
theorem e15170 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T y z) u) (z*y))) = (K x (s (T u (b z (1:X))) y)) :=
  (Eq.trans (e15169 x y z u) (congrArg (fun j : X => (K x (s (T u (b z (1:X))) j))) (e15 y z)))
theorem e15171 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T (b (T y (T z (b u (1:X)))) (1:X)) u) z) (u*(b (T y (T z (b u (1:X)))) (1:X))))) = (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) :=
  (Eq.trans (e15170 x (b (T y (T z (b u (1:X)))) (1:X)) u z) (congrArg (fun j : X => (K x j)) (e15135 (T z (b u (1:X))) y)))
theorem e15172 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (u*(b (T y (T z (b u (1:X)))) (1:X))))) = (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b (T (b j (1:X)) u) z) (u*(b (T y (T z (b u (1:X)))) (1:X)))))) (e3360 y z u))) (e15171 x y z u))
theorem e15173 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (u*(b (T y (T z u)) (1:X))))) = (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (u*(b j (1:X)))))) (e3360 y z u))) (e15172 x y z u))
theorem e15174 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (s u (T y (T z u))))) = (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13924 (b (T (b (T y (T z u)) (1:X)) u) z) u (T y (T z u))))) (e15173 x y z u))
theorem e15175 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (s u (T y z)))) = (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e15110 (b (T (b (T y (T z u)) (1:X)) u) z) u y z u))) (e15174 x y z u))
theorem e15176 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (b (T y z) u))) = (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) :=
  (e15107 x (b (T (b (T y (T z u)) (1:X)) u) z) u (T y z) (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) (e15175 x y z u))
theorem e15177 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (b y u))) = (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) :=
  (e12526 (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (b y u))) (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (b (T y z) u))) (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) (Eq.symm (e15105 x (b (T (b (T y (T z u)) (1:X)) u) z) y z u)) (e15176 x y z u))
theorem e15178 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((T (T y (T z u)) u)*z) (b y u))) = (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) :=
  (e12526 (K x (T ((T (T y (T z u)) u)*z) (b y u))) (K x (T (b (T (b (T y (T z u)) (1:X)) u) z) (b y u))) (K x (y*(s (s (T z (b u (1:X))) (b y (1:X))) y))) (Eq.symm (e15102 x (T y (T z u)) u z (b y u))) (e15177 x y z u))
theorem e15179 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((T (T y z) (T u z))*u) (b y z))) = (K x (y*(s (s (T u (b z (1:X))) (b y (1:X))) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (j*u) (b y z)))) (e63 y (T u z) z))) (e15178 x y u z))
theorem e15180 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((T (T y z) u)*u) (b y z))) = (K x (y*(s (s (T u (b z (1:X))) (b y (1:X))) y))) :=
  (e15101 x (T y z) u z u (b y z) (K x (y*(s (s (T u (b z (1:X))) (b y (1:X))) y))) (e15179 x y z u))
theorem e15181 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(T z u)) (b z u))) = (K x (z*(s (s (T y (b u (1:X))) (b z (1:X))) z))) :=
  (e12526 (K x (T (y*(T z u)) (b z u))) (K x (T ((T (T z u) y)*y) (b z u))) (K x (z*(s (s (T y (b u (1:X))) (b z (1:X))) z))) (Eq.symm (e14414 x (T z u) y (b z u))) (e15180 x z u y))
theorem e15182 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (s (T y (b z (1:X))) (b u (1:X))) u)) = (K x (T (y*(T u z)) (b u z))) :=
  (e12439 (K x (T (s (T y (b z (1:X))) (b u (1:X))) u)) (K x (u*(s (s (T y (b z (1:X))) (b u (1:X))) u))) (K x (T (y*(T u z)) (b u z))) (Eq.symm (e11099 x u (s (T y (b z (1:X))) (b u (1:X))))) (e15181 x y u z))
theorem e15183 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(T z u)) (b z u))) = (K x (z*(T y (b u (1:X))))) :=
  (Eq.symm (e13444 x (T y (b u (1:X))) z (K x (T (y*(T z u)) (b z u))) (e15182 x y u z)))
theorem e15184 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(T z u)) (u*z))) = (K x (z*(T y (b u (1:X))))) :=
  (e14154 x (y*(T z u)) z u (K x (z*(T y (b u (1:X))))) (e15183 x y z u))
theorem e15185 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((y*z)*(R u z y))) = (K x (y*(T (u*z) (b z (1:X))))) :=
  (e12526 (K x ((y*z)*(R u z y))) (K x (T ((u*z)*(T y z)) (z*y))) (K x (y*(T (u*z) (b z (1:X))))) (Eq.symm (e15097 x u z y)) (e15184 x (u*z) y z))
theorem e15186 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((y*z)*(R u z y))) = (K x (y*(z*u))) :=
  (Eq.symm (e12439 (K x (y*(z*u))) (K x (y*(T (u*z) (b z (1:X))))) (K x ((y*z)*(R u z y))) (Eq.symm (e15095 x y u z)) (e15185 x y z u)))
theorem e15187 (x y z : X) : ((x*(T y x))*z) = ((y*x)*z) :=
  (e20 (x*(T y x)) (y*x) z (e23 x y))
theorem e15188 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(b z y)) x) = ((s y (b y z))*(R x y (L (b (b y z) (1:X)) (b y z) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*y)*j) x)) (e164 y z))) (e13264 x y (b y z)))
theorem e15189 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(T z y)) x) = ((s y (b y (b z y)))*(R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*y)*j) x)) (Eq.symm (e12460 z y)))) (e15188 x y (b z y)))
theorem e15190 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(T z y)) x) = ((y*(b (b z y) y))*(R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y))) :=
  (Eq.trans (e15189 x y z) (congrArg (fun j : X => (j*(R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y)))) (e12762 y (b z y))))
theorem e15191 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(T z y)) x) = ((y*(T z y))*(R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y))) :=
  (Eq.trans (e15190 x y z) (congrArg (fun j : X => ((y*j)*(R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y)))) (Eq.symm (e12460 z y))))
theorem e15192 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(T z y)) x) = ((z*y)*(R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y))) :=
  (Eq.symm (e12439 ((z*y)*(R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y))) ((y*(T z y))*(R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y))) (T ((x*y)*(T z y)) x) (Eq.symm (e15187 y z (R x y (L (b (b y (b z y)) (1:X)) (b y (b z y)) y)))) (e15191 x y z)))
theorem e15193 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(T z y)) x) = ((z*y)*(R x y (b (b z y) y))) :=
  (Eq.trans (e15192 x y z) (congrArg (fun j : X => ((z*y)*(R x y j))) (e164 y (b z y))))
theorem e15194 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(T z y)) x) = ((z*y)*(R x y (T z y))) :=
  (Eq.trans (e15193 x y z) (congrArg (fun j : X => ((z*y)*(R x y j))) (Eq.symm (e12460 z y))))
theorem e15195 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*(T z y)) x) = ((z*y)*(R x y z)) :=
  (Eq.trans (e15194 x y z) (congrArg (fun j : X => ((z*y)*j)) (e4283 x y z)))
theorem e15196 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((y*z)*(T u z)) y)) = (K x (u*(z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e15195 y z u)))) (e15186 x u z y))
theorem e15197 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((y*z)*(T u z)) y)) = (K x ((u*z)*(R y z u))) :=
  (Eq.symm (e12439 (K x ((u*z)*(R y z u))) (K x (u*(z*y))) (K x (T ((y*z)*(T u z)) y)) (e15186 x u z y) (e15196 x y z u)))
theorem e15198 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((y*z)*(T u z)) y)) = (K x ((u*z)*(R y z (T u z)))) :=
  (Eq.trans (e15197 x y z u) (congrArg (fun j : X => (K x ((u*z)*j))) (Eq.symm (e4283 y z u))))
theorem e15199 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((s (T y z) u)*(T w (s y u))) (K y z))) = (K x ((w*(s y u))*(R (K y z) (s y u) (T w (s y u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (j*(T w (s y u))) (K y z)))) (e12541 y z u))) (e15198 x (K y z) (s y u) w))
theorem e15200 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(s z u))*(R (K z w) (s z u) (T y (s z u))))) = (K x ((s (T z w) u)*(T y (s z u)))) :=
  (Eq.symm (e13993 x ((s (T z w) u)*(T y (s z u))) z w (K x ((y*(s z u))*(R (K z w) (s z u) (T y (s z u))))) (e15199 x z w u y)))
theorem e15201 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(s z u))*(R (K z w) (s z u) (T y (s z u))))) = (K x ((s (T z w) u)*(T y (b u z)))) :=
  (Eq.symm (e12439 (K x ((s (T z w) u)*(T y (b u z)))) (K x ((s (T z w) u)*(T y (s z u)))) (K x ((y*(s z u))*(R (K z w) (s z u) (T y (s z u))))) (Eq.symm (e15092 x (s (T z w) u) y z u)) (e15200 x y z u w)))
theorem e15202 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(s z u))*(K z (L w (s z u) (T y (s z u)))))) = (K x ((s (T z w) u)*(T y (b u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*(s z u))*j))) (e13479 z w (s z u) (T y (s z u))))) (e15201 x y z u w))
theorem e15203 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(s z u))*(K z (L w (s z u) y)))) = (K x ((s (T z w) u)*(T y (b u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*(s z u))*(K z j)))) (e5149 w (s z u) y))) (e15202 x y z u w))
theorem e15204 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s (T y z) u)*(T w (b u y)))) = (K x (w*((s y u)*(K y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12559 w (s y u) y z))) (e15203 x w y u z)))
theorem e15205 [Identities X] [FlexibleAll X] (x y z : X) : (T (s (T x y) z) (K y x)) = ((s x z)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y x))) (e12541 x y z))) (e7696 x y (s x z)))
theorem e15206 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((s z u)*(K z w)))) = v5 → (K x (y*(s (T z w) u))) = v5 :=
  fun h1 => (e14209 x y (s (T z w) u) w z v5 (Eq.trans (congrArg (fun j : X => (K x (y*j))) (e15205 z w u)) h1))
theorem e15207 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((s (T y z) u)*(T w (b u y)))) = v5 → (K x (w*(s (T y z) u))) = v5 :=
  fun h1 => (e15206 x w y u z v5 (Eq.trans (Eq.symm (e15204 x y z u w)) h1))
theorem e15208 [Identities X] (x y z u : X) : (T (T x y) ((K z x)*u)) = (T (T x y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x y) (j*u))) (e3587 y z x))) (e5943 (T x y) (s (y*z) y) u))
theorem e15209 [Identities X] (x y z u : X) : (T (T x y) (s (T z x) u)) = (T (T x y) (s z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x y) j)) (e7417 u z x))) (e15208 x y (b (s (s (1:X) u) (s z u)) (1:X)) (s z u)))
theorem e15210 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (s z (T y x))) = (s x (s z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e4521 z y x))) (e13505 x (s z (T y x)) y)))
theorem e15211 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (T z (b y (1:X))))) = (K x (s z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j y))) (e13862 z y))) (e13752 x (T z (b y (1:X))) y)))
theorem e15212 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s y (T z u)) (T (T u z) (b (s y (T z u)) (1:X))))) = (K x (s u (s y z))) :=
  (Eq.trans (e15211 x (s y (T z u)) (T u z)) (congrArg (fun j : X => (K x j)) (e15210 u z y)))
theorem e15213 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s y (T z u)) (T (T u z) (s (T z u) y)))) = (K x (s u (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (s y (T z u)) j))) (e1752 (T u z) y (T z u)))) (e15212 x y z u))
theorem e15214 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s y (T z u)) (T (T u z) (s z y)))) = (K x (s u (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (s y (T z u)) j))) (e15209 u z z y))) (e15213 x y z u))
theorem e15215 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s y (T z u)) (T (T u z) (b y z)))) = (K x (s u (s y z))) :=
  (Eq.symm (e12526 (K x (s u (s y z))) (K x (b (s y (T z u)) (T (T u z) (s z y)))) (K x (b (s y (T z u)) (T (T u z) (b y z)))) (Eq.symm (e15214 x y z u)) (e14071 x (s y (T z u)) (T u z) z y)))
theorem e15216 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (y*z) y)*u)) = (K x (b z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e9 y z))) (e15069 x y (y*z) u)))
theorem e15217 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s y z) u)) = (K x ((s z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e12919 z y))) (e15216 x z (s y z) u)))
theorem e15218 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((s (T y z) u)*(T (T z y) (b u y)))) = (K x (s z (s u y))) :=
  (Eq.symm (e12526 (K x (s z (s u y))) (K x (b (s u (T y z)) (T (T z y) (b u y)))) (K x ((s (T y z) u)*(T (T z y) (b u y)))) (Eq.symm (e15215 x u y z)) (e15217 x u (T y z) (T (T z y) (b u y)))))
theorem e15219 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y z)*(s (T z y) u))) = (K x (s y (s u z))) :=
  (e15207 x z y u (T y z) (K x (s y (s u z))) (e15218 x z y u))
theorem e15220 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (s z u))) = (K x (y*(s u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e15091 y u z))) (e15219 x y u z)))
theorem e15221 [Identities X] [FlexibleAll X] (x y : X) : (K (s x y) y) = (K x y) :=
  (Eq.symm (e12439 (K x y) (K (b y x) y) (K (s x y) y) (Eq.symm (e12584 y x)) (e4081 x y)))
theorem e15222 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((K z u)*(w*(s z u))))) = (K x (y*(w*(T (s z u) u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*(w*(s z u)))))) (e15221 z u))) (e14373 x y (s z u) u w))
theorem e15223 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((K z u)*(w*(s z u))))) = (K x (y*(w*(b u z)))) :=
  (Eq.trans (e15222 x y z u w) (congrArg (fun j : X => (K x (y*(w*j)))) (e43 z u)))
theorem e15224 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(z*((s u w)*(K u v5))))) = (K x (y*(z*(s (T u v5) w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e15205 u v5 w))) (e14239 x y z (s (T u v5) w) v5 u))
theorem e15225 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((K z u)*(w*(s z v5))))) = (K x (y*(w*(s (T z u) v5)))) :=
  (Eq.symm (e12439 (K x (y*(w*(s (T z u) v5)))) (K x (y*(w*((s z v5)*(K z u))))) (K x (y*((K z u)*(w*(s z v5))))) (Eq.symm (e15224 x y w z v5 u)) (e14386 x y z u w (s z v5))))
theorem e15226 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(z*(s (T u w) w)))) = (K x (y*(z*(b w u)))) :=
  (Eq.symm (e12526 (K x (y*(z*(b w u)))) (K x (y*((K u w)*(z*(s u w))))) (K x (y*(z*(s (T u w) w)))) (Eq.symm (e15223 x y u w z)) (e15225 x y u w z w)))
theorem e15227 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (s z u) w)) = (a x y (K (b u z) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2937 z u w))) (e13181 x y (s z u) w u)))
theorem e15228 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(b (s y z) (1:X))) x) = ((K (s z y) x)*(a u w u)) :=
  (Eq.trans (e12586 x (b (s y z) (1:X)) u w) (congrArg (fun j : X => (j*(a u w u))) (e2940 y z x)))
theorem e15229 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (s x y) z) z) = ((K (s y x) z)*(a u w u)) :=
  (Eq.symm (e12526 ((K (s y x) z)*(a u w u)) (K (z*(b (s x y) (1:X))) z) (K (b (s x y) z) z) (Eq.symm (e15228 z x y u w)) (e3715 z (s x y))))
theorem e15230 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (s x y) z) z) = (K (z*(s y x)) z) :=
  (Eq.symm (e12439 (K (z*(s y x)) z) ((K (s y x) z)*(a (1:X) (1:X) (1:X))) (K (b (s x y) z) z) (e12586 z (s y x) (1:X) (1:X)) (e15229 x y z (1:X) (1:X))))
theorem e15231 [Identities X] (x y z : X) : (K (b x (y*z)) (T z y)) = (K (s (y*z) x) z) :=
  (e12526 (K (b x (y*z)) (T z y)) (K (b x (y*z)) (T z (y*z))) (K (s (y*z) x) z) (Eq.symm (e9401 (b x (y*z)) z y)) (e2882 x (y*z) z))
theorem e15232 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (b y (T x z))) = u → ((K z x)*y) = u :=
  fun h1 => (e12677 x ((K z x)*y) u (Eq.trans (congrArg (fun j : X => (s x j)) (e12544 z x y)) h1))
theorem e15233 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (b y (T x (s (z*x) u)))) = ((K (b u (z*x)) (T x z))*y) :=
  (Eq.trans (e12543 x y (s (z*x) u)) (congrArg (fun j : X => (j*y)) (Eq.symm (e15231 u z x))))
theorem e15234 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (b y (T x (s z (b x u))))) = ((K (b u (z*x)) (T x z))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (b y j))) (e8152 x z u))) (e15233 x y z u))
theorem e15235 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (b x (y*z)) (T z y))*u) = ((K (s y (b z x)) z)*u) :=
  (Eq.symm (e15232 z u (s y (b z x)) ((K (b x (y*z)) (T z y))*u) (e15234 z u y x)))
theorem e15236 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (s (x*y) z) y)*u) = ((K (s x (b y z)) y)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e15231 z x y))) (e15235 z x y u))
theorem e15237 [Identities X] [FlexibleAll X] (x y z : X) : (K (s (x*y) z) y) = (K (s x (b y z)) y) :=
  (e18 (K (s (x*y) z) y) (1:X) (K (s x (b y z)) y) (e15236 x y z (1:X)))
theorem e15238 [Identities X] [FlexibleAll X] (x y z : X) : (K (s (x*y) z) y) = (K (b (s z x) y) y) :=
  (Eq.symm (e12439 (K (b (s z x) y) y) (K (s x (b y z)) y) (K (s (x*y) z) y) (Eq.symm (e9481 x y z)) (e15237 x y z)))
theorem e15239 [Identities X] [FlexibleAll X] (x y z : X) : (K (s (x*y) z) y) = (K (y*(s x z)) y) :=
  (Eq.symm (e12439 (K (y*(s x z)) y) (K (b (s z x) y) y) (K (s (x*y) z) y) (Eq.symm (e15230 z x y)) (e15238 x y z)))
theorem e15240 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(a x z (K y u))) = (K x (L y z (b u (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a x z j))) (e12488 u y))) (e14489 x y z (b u (1:X))))
theorem e15241 [FlexibleAll X] (x y z : X) : (T x y) = (z*y) → (y*z) = x :=
  fun h1 => (e12483 (y*z) y x (Eq.trans (e12464 y z) (Eq.symm h1)))
theorem e15242 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*(a y z (K u w))) = v5 → ((a y z (K u w))*x) = v5 :=
  fun h1 => (e15241 v5 (a y z (K u w)) x (Eq.trans (e13178 v5 y z u w) (Eq.symm h1)))
theorem e15243 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b u (1:X)))) = w → ((a x z (K y u))*(K x y)) = w :=
  fun h1 => (e15242 (K x y) x z y u w (Eq.trans (e15240 x y z u) h1))
theorem e15244 (x y z : X) : ((x*y)*(b y (1:X))) = z → (R x y (b y (1:X))) = z :=
  fun h1 => (e112 (R x y (b y (1:X))) y z (Eq.trans (e72 x y (b y (1:X))) h1))
theorem e15245 [Identities X] [FlexibleAll X] (x y : X) : (R x y (b y (1:X))) = (L x y (b y (1:X))) :=
  (e15244 x y (L x y (b y (1:X))) (e12698 x y))
theorem e15246 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(x*y)) = (R y x (b x (1:X))) :=
  (e12439 ((b x (1:X))*(x*y)) (L y x (b x (1:X))) (R y x (b x (1:X))) (e12529 x y) (e15245 y x))
theorem e15247 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (R y z (b z (1:X))) u)) = (K x (s (L y z (b z (1:X))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (e15246 z y))) (e13802 x z y u))
theorem e15248 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(a x z (K y (b u w)))) = (K x (L y z (b w u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a x z j))) (e12525 w u y))) (e14489 x y z (b w u)))
theorem e15249 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b (b u w) (1:X)))) = (K x (L y z (b w u))) :=
  (e12526 (K x (L y z (b (b u w) (1:X)))) ((K x y)*(a x z (K y (b u w)))) (K x (L y z (b w u))) (Eq.symm (e15240 x y z (b u w))) (e15248 x y z u w))
theorem e15250 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b (u*w) u))) = (K x (L y z (b w (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z (b j (1:X))))) (e9 u w))) (e15249 x y z u (u*w))))
theorem e15251 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y (b z u) z)) = w → (K x (L y u z)) = w :=
  fun h1 => (e12625 x (L y u z) w (Eq.trans (Eq.symm (e13553 x y z u)) h1))
theorem e15252 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b z u))) = w → (K x (L y u (b z u))) = w :=
  fun h1 => (e15251 x y (b z u) u w (Eq.trans (congrArg (fun j : X => (K x j)) (e14979 y z u)) h1))
theorem e15253 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (z*u) (b u (1:X)))) = (K x (L y z (b (z*u) z))) :=
  (Eq.symm (e15252 x y (z*u) z (K x (L y (z*u) (b u (1:X)))) (e15250 x y (z*u) z u)))
theorem e15254 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (z*u) (b u (1:X)))) = (K x (L y z (b u (1:X)))) :=
  (Eq.symm (e12439 (K x (L y z (b u (1:X)))) (K x (L y z (b (z*u) z))) (K x (L y (z*u) (b u (1:X)))) (Eq.symm (e15250 x y z z u)) (e15253 x y z u)))
theorem e15255 [Identities X] [FlexibleAll X] (x y z u : X) : (K (s ((x*y)*(b y (1:X))) (z*(b y (1:X)))) u) = (K (s (x*y) z) (L u x (b y (1:X)))) :=
  (e12526 (K (s ((x*y)*(b y (1:X))) (z*(b y (1:X)))) u) (K (s (x*y) z) (L u (x*y) (b y (1:X)))) (K (s (x*y) z) (L u x (b y (1:X)))) (e14983 (x*y) (b y (1:X)) z u) (e15254 (s (x*y) z) u x y))
theorem e15256 [Identities X] [FlexibleAll X] (x y z u : X) : (K (s (R x y (b y (1:X))) (z*(b y (1:X)))) u) = (K (s (x*y) z) (L u x (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s j (z*(b y (1:X)))) u)) (e314 x y))) (e15255 x y z u))
theorem e15257 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (R y z (b z (1:X))) (u*(b z (1:X))))) = (s w ((K (s (y*z) u) (L x y (b z (1:X))))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e15256 y z u x))) (e2831 w (s (R y z (b z (1:X))) (u*(b z (1:X)))) x)))
theorem e15258 [Identities X] [FlexibleAll X] (x y z u : X) : (K (L x y (b z (1:X))) (s (y*z) u)) = (K x (s (R y z (b z (1:X))) (u*(b z (1:X))))) :=
  (e12439 (K (L x y (b z (1:X))) (s (y*z) u)) (s (1:X) ((K (s (y*z) u) (L x y (b z (1:X))))*(1:X))) (K x (s (R y z (b z (1:X))) (u*(b z (1:X))))) (Eq.symm (e2831 (1:X) (s (y*z) u) (L x y (b z (1:X))))) (e15257 x y z u (1:X)))
theorem e15259 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s (y*z) u) y (b z (1:X)))) = (K x (s (R y z (b z (1:X))) (u*(b z (1:X))))) :=
  (e14198 x y (b z (1:X)) (s (y*z) u) (K x (s (R y z (b z (1:X))) (u*(b z (1:X))))) (e15258 x y z u))
theorem e15260 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s (y*z) u) y (b z (1:X)))) = (K x (s (L y z (b z (1:X))) (u*(b z (1:X))))) :=
  (Eq.symm (e12439 (K x (s (L y z (b z (1:X))) (u*(b z (1:X))))) (K x (s (R y z (b z (1:X))) (u*(b z (1:X))))) (K x (L (s (y*z) u) y (b z (1:X)))) (Eq.symm (e15247 x y z (u*(b z (1:X))))) (e15259 x y z u)))
theorem e15261 [Identities X] (x y z u : X) : ((K x (b (s y z) u))*(K u (K x (b z y)))) = (K x (s u (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b (s y z) u))*j)) (e10823 u x y z))) (e13605 x (s y z) u))
theorem e15262 [Identities X] (x y z : X) : (x*(K y (b y (1:X)))) = z → ((K y (b y (1:X)))*x) = z :=
  fun h1 => (e12580 x (K y (b y (1:X))) z (Eq.trans (congrArg (fun j : X => (x*j)) (e576 y x)) h1))
theorem e15263 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(K y (b y (1:X)))) = (s (1:X) x) :=
  (Eq.symm (e12439 (s (1:X) x) (b x (K y (b y (1:X)))) ((b x (1:X))*(K y (b y (1:X)))) (Eq.symm (e12687 x y)) (e6725 x y)))
theorem e15264 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(b y (1:X)))*(K z (b z (1:X)))) = (x*(s (1:X) y)) :=
  (Eq.trans (e2213 x (b y (1:X)) z) (congrArg (fun j : X => (x*j)) (e15263 y z)))
theorem e15265 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b x (1:X)))*(y*(b z (1:X)))) = (y*(s (1:X) z)) :=
  (e15262 (y*(b z (1:X))) x (y*(s (1:X) z)) (e15264 y z x))
theorem e15266 [Identities X] [FlexibleAll X] (x y : X) : ((K (b x (1:X)) x)*(s (1:X) y)) = (b y (1:X)) :=
  (e12526 ((K (b x (1:X)) x)*(s (1:X) y)) ((K x (b x (1:X)))*((K (b x (1:X)) x)*(b y (1:X)))) (b y (1:X)) (Eq.symm (e15265 x (K (b x (1:X)) x) y)) (e2615 x (b x (1:X)) (b y (1:X))))
theorem e15267 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x (1:X)) x)*((s (1:X) y)*z)) = ((b y (1:X))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e15266 x y))) (e1573 x (s (1:X) y) z)))
theorem e15268 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(s (1:X) x))*((b y (1:X))*z)) = ((s (1:X) y)*z) :=
  (e12425 (K (b (1:X) (1:X)) (1:X)) ((x*(s (1:X) x))*((b y (1:X))*z)) ((b y (1:X))*z) ((s (1:X) y)*z) (e12689 (1:X) x ((b y (1:X))*z)) (e15267 (1:X) y z))
theorem e15269 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(s (1:X) x))*((b y (1:X))*(y*z))) = (L z y (b y (1:X))) :=
  (Eq.symm (e12439 (L z y (b y (1:X))) ((s (1:X) y)*(y*z)) ((x*(s (1:X) x))*((b y (1:X))*(y*z))) (Eq.symm (e2066 y z)) (e15268 x y (y*z))))
theorem e15270 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b x (1:X)))*((b y (1:X))*(y*z))) = (L z y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b y (1:X))*(y*z)))) (Eq.symm (e12688 x (1:X))))) (e15269 (1:X) y z))
theorem e15271 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((b z (1:X))*(z*u)))) = (K x (b y (L u z (b z (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e15270 x z u))) (e2895 x y (b x (1:X)) ((b z (1:X))*(z*u)))))
theorem e15272 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (z*u) z)) = (K x (L y u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j z))) (e9 z u))) (e13554 x y z (z*u))))
theorem e15273 [Identities X] (x y : X) : (b (b x (1:X)) (T ((b x (1:X))*y) x)) = ((b x y)*x) :=
  (e117 (b x (1:X)) ((b x y)*x) (T ((b x (1:X))*y) x) (e2050 x y))
theorem e15274 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (T ((b z (1:X))*u) z) (b z (1:X)))) = (K x (L y ((b z u)*z) (b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j (b z (1:X))))) (e15273 z u))) (e13554 x y (b z (1:X)) (T ((b z (1:X))*u) z))))
theorem e15275 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (T ((b z (1:X))*u) z) (b z (1:X)))) = (K x (L y (b z u) (b z (1:X)))) :=
  (Eq.symm (e12439 (K x (L y (b z u) (b z (1:X)))) (K x (L y ((b z u)*z) (b z (1:X)))) (K x (L y (T ((b z (1:X))*u) z) (b z (1:X)))) (Eq.symm (e15254 x y (b z u) z)) (e15274 x y z u)))
theorem e15276 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y ((b z (1:X))*u) (b z (1:X)))) = (K x (L y (b z u) (b z (1:X)))) :=
  (Eq.symm (e12526 (K x (L y (b z u) (b z (1:X)))) (K x (L y (T ((b z (1:X))*u) z) (b z (1:X)))) (K x (L y ((b z (1:X))*u) (b z (1:X)))) (Eq.symm (e15275 x y z u)) (e14604 x y ((b z (1:X))*u) z (b z (1:X)))))
theorem e15277 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (b z u) (b z (1:X)))) = (K x (L y u (b z (1:X)))) :=
  (Eq.symm (e12526 (K x (L y u (b z (1:X)))) (K x (L y ((b z (1:X))*u) (b z (1:X)))) (K x (L y (b z u) (b z (1:X)))) (Eq.symm (e15272 x y (b z (1:X)) u)) (e15276 x y z u)))
theorem e15278 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y (z*u)) y (b z (1:X)))) = (K x (b (b z y) u)) :=
  (Eq.symm (e12526 (K x (b (b z y) u)) (K x (L (b y (z*u)) (b z y) (b z (1:X)))) (K x (L (b y (z*u)) y (b z (1:X)))) (Eq.symm (e14950 x y z u)) (e15277 x (b y (z*u)) z y)))
theorem e15279 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b (T y (b z (1:X))) (z*u)) (T y (b z (1:X))) (b z (1:X)))) = (K x (b (s y z) u)) :=
  (Eq.trans (e15278 x (T y (b z (1:X))) z u) (congrArg (fun j : X => (K x (b j u))) (e13863 z y)))
theorem e15280 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (y*(b z (1:X))) ((b z (1:X))*(z*u)))) = (K x (b (s y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e493 y (b z (1:X)) (z*u)))) (e15279 x y z u))
theorem e15281 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (y*(b z (1:X))) (L u z (b z (1:X))))) = (K x (b (s y z) u)) :=
  (e12526 (K x (b (y*(b z (1:X))) (L u z (b z (1:X))))) (K x (b (y*(b z (1:X))) ((b z (1:X))*(z*u)))) (K x (b (s y z) u)) (Eq.symm (e15271 x (y*(b z (1:X))) z u)) (e15280 x y z u))
theorem e15282 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (b (s y z) u))*(K (L u z (b z (1:X))) (K x (y*(b z (1:X)))))) = (K x (s (L u z (b z (1:X))) (y*(b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (L u z (b z (1:X))) (K x (y*(b z (1:X))))))) (e15281 x y z u))) (e13605 x (y*(b z (1:X))) (L u z (b z (1:X)))))
theorem e15283 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (b (s y z) u))*(K (L u z (b z (1:X))) (K x (s y z)))) = (K x (s (L u z (b z (1:X))) (y*(b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b (s y z) u))*(K (L u z (b z (1:X))) j))) (e11556 x y z))) (e15282 x y z u))
theorem e15284 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (b (s y z) u))*(K (L u z (b z (1:X))) (K x (b z y)))) = (K x (s (L u z (b z (1:X))) (y*(b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b (s y z) u))*j)) (e10823 (L u z (b z (1:X))) x y z))) (e15283 x y z u))
theorem e15285 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (b (s y z) u))*(K u (L (K x (b z y)) z (b z (1:X))))) = (K x (s (L u z (b z (1:X))) (y*(b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b (s y z) u))*j)) (e7216 u z (b z (1:X)) (K x (b z y))))) (e15284 x y z u))
theorem e15286 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (L y z (b z (1:X))) (u*(b z (1:X))))) = ((K x (b (s u z) y))*(K y (K x (b z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b (s u z) y))*(K y j))) (e9068 x (b z u) z))) (e15285 x u z y)))
theorem e15287 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (L y z (b z (1:X))) (u*(b z (1:X))))) = (K x (s y (s u z))) :=
  (Eq.symm (e12439 (K x (s y (s u z))) ((K x (b (s u z) y))*(K y (K x (b z u)))) (K x (s (L y z (b z (1:X))) (u*(b z (1:X))))) (Eq.symm (e15261 x u z y)) (e15286 x y z u)))
theorem e15288 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s (y*z) u) y (b z (1:X)))) = (K x (s y (s u z))) :=
  (e12526 (K x (L (s (y*z) u) y (b z (1:X)))) (K x (s (L y z (b z (1:X))) (u*(b z (1:X))))) (K x (s y (s u z))) (e15260 x y z u) (e15287 x y z u))
theorem e15289 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (s (y*z) u) z))*(K x (s (y*z) u))) = (K x (s y (s u z))) :=
  (e15243 x (s (y*z) u) y z (K x (s y (s u z))) (e15288 x y z u))
theorem e15290 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (z*(s y u)) z))*(K x (s (y*z) u))) = (K x (s y (s u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K x (s (y*z) u)))) (e15239 y z u))) (e15289 x y z u))
theorem e15291 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (s y z) u))*(K x (s (y*u) z))) = (K x (s y (s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K x (s (y*u) z)))) (e12585 u (s y z)))) (e15290 x y u z))
theorem e15292 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (b z y) u))*(K x (s (y*u) z))) = (K x (s y (s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (y*u) z)))) (e15227 x y y z u))) (e15291 x y z u))
theorem e15293 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (s (T z u) u))) = (K x (s y (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (b u j)))) (e12482 z u))) (e15143 x y u (T z u))))
theorem e15294 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (s z (T u z)))) = (K x (s y (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e2551 z u))) (e15293 x y z u))
theorem e15295 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K (b (s z (T u z)) y) w))*(K x (s (y*w) (b u z)))) = (K x (s y (s (s z (T u z)) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K (b (s z (T u z)) y) w))*j)) (e15294 x (y*w) z u))) (e15292 x y (s z (T u z)) w))
theorem e15296 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K (b (b z u) y) w))*(K x (s (y*w) (b z u)))) = (K x (s y (s (s u (T z u)) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K (b j y) w))*(K x (s (y*w) (b z u))))) (e12756 u z))) (e15295 x y u z w))
theorem e15297 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (s (s z (T u z)) w))) = (K x (s y (s (b u z) w))) :=
  (Eq.symm (e12526 (K x (s y (s (b u z) w))) ((a x y (K (b (b u z) y) w))*(K x (s (y*w) (b u z)))) (K x (s y (s (s z (T u z)) w))) (Eq.symm (e15292 x y (b u z) w)) (e15296 x y u z w)))
theorem e15298 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s z (b u (1:X))))) = (K x (y*(z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13369 z u))) (e14824 x y (s z (b u (1:X))) u)))
theorem e15299 [Identities X] [FlexibleAll X] (x y : X) : ((K x (b x (1:X)))*(b y (1:X))) = (s (1:X) y) :=
  (e12526 ((K x (b x (1:X)))*(b y (1:X))) ((b y (1:X))*(K x (b x (1:X)))) (s (1:X) y) (e944 x (b y (1:X))) (e15263 y x))
theorem e15300 [Identities X] [FlexibleAll X] (x y z : X) : (s (s (1:X) x) (L y (s (b x (1:X)) y) (K z (b z (1:X))))) = ((K z (b z (1:X)))*(s (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (L y (s (b x (1:X)) y) (K z (b z (1:X)))))) (e15299 z x))) (e1577 (K z (b z (1:X))) (b x (1:X)) y))
theorem e15301 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b x (1:X)))*(s (b y (1:X)) z)) = (s (s (1:X) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (1:X) y) j)) (e1571 z (s (b y (1:X)) z) x))) (e15300 y z x)))
theorem e15302 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (s (s (1:X) z) u))) = (K x (s y (s (b z (1:X)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e15301 (1:X) z u))) (e8581 x y (1:X) (s (b z (1:X)) u)))
theorem e15303 [Identities X] (x y z : X) : (K x (s y (s (1:X) z))) = (K x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e97 (1:X) z))) (e11556 x y (s (1:X) z))))
theorem e15304 [Identities X] (x y : X) : (T (s (1:X) (s x y)) (s y x)) = (s (1:X) (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) (s x y)) j)) (e763 x y))) (e5551 (s (1:X) (s x y)) (s x y) y))
theorem e15305 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K ((s z u)*w) v5)) = (a x y (K ((b u z)*w) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K j v5))) (e12517 u z w))) (e14574 x y u z ((b u z)*w) v5))
theorem e15306 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K ((b z u)*w) (T (T v5 v6) (v7*v5)))) = (a x y (K ((s u z)*w) (T (T v5 v7) v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e4272 ((s u z)*w) v5 v6 v7))) (e15305 x y u z w (T (T v5 v6) (v7*v5)))))
theorem e15307 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K ((b z u)*w) (T (T v5 v6) (v7*v5)))) = (a ((s u z)*w) y (K (T v5 v7) x)) :=
  (Eq.symm (e12439 (a ((s u z)*w) y (K (T v5 v7) x)) (a x y (K ((s u z)*w) (T (T v5 v7) v6))) (a x y (K ((b z u)*w) (T (T v5 v6) (v7*v5)))) (Eq.symm (e13297 x y ((s u z)*w) (T v5 v7) v6)) (e15306 x y z u w v5 v6 v7)))
theorem e15308 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K ((b z u)*w) (T (T v5 v6) (v7*v5)))) = (a ((s u z)*w) y (K v5 (T x v7))) :=
  (Eq.trans (e15307 x y z u w v5 v6 v7) (congrArg (fun j : X => (a ((s u z)*w) y j)) (e2562 v5 v7 x)))
theorem e15309 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K ((b z u)*w) (T (T v5 v6) (v7*v5)))) = (a v5 y (K x ((s u z)*w))) :=
  (Eq.symm (e12439 (a v5 y (K x ((s u z)*w))) (a ((s u z)*w) y (K v5 (T x v7))) (a x y (K ((b z u)*w) (T (T v5 v6) (v7*v5)))) (Eq.symm (e13297 ((s u z)*w) y v5 x v7)) (e15308 x y z u w v5 v6 v7)))
theorem e15310 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a ((b x y)*z) u (K (T w v5) v6)) = (a w u (K v6 ((s y x)*z))) :=
  (e13296 v6 u ((b x y)*z) (T w v5) ((1:X)*w) (a w u (K v6 ((s y x)*z))) (e15309 v6 u x y z w v5 (1:X)))
theorem e15311 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a ((b x y)*z) u (K w (T v5 v6))) = (a w u (K v5 ((s y x)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a ((b x y)*z) u j)) (e2562 w v6 v5))) (e15310 x y z u w v6 v5))
theorem e15312 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z ((s u w)*v5))) = (a x y (K z ((b w u)*v5))) :=
  (Eq.symm (e13296 ((b w u)*v5) y x z (1:X) (a x y (K z ((s u w)*v5))) (e15311 w u v5 y x z (1:X))))
theorem e15313 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (b (s u w) v5))) = (a x y (K z (b (b w u) v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K z (b j v5)))) (e15136 w u))) (e14744 x y z w (b u (1:X)) u v5))
theorem e15314 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z (b u y)))*(K z (s (y*x) u))) = (K z (s y (s u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s (y*x) u)))) (e9066 z y (b u y) x))) (e15292 z y u x))
theorem e15315 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z (b (b u w) y)))*(K z (s (y*x) (s w u)))) = (K z (s y (s (s w u) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s (y*x) (s w u))))) (e15313 x y z w u y))) (e15314 x y z (s w u)))
theorem e15316 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z (b (b (s u w) (1:X)) y)))*(K z (s (y*x) (T (s (1:X) (s u w)) (s w u))))) = (K z (s y (s (s (1:X) (s u w)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K z (b (b (s u w) (1:X)) y)))*(K z (s (y*x) j)))) (Eq.symm (e15304 u w)))) (e15315 x y z (s u w) (1:X)))
theorem e15317 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z ((s u w)*y)))*(K z (s (y*x) (T (s (1:X) (s u w)) (s w u))))) = (K z (s y (s (s (1:X) (s u w)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K z (s (y*x) (T (s (1:X) (s u w)) (s w u)))))) (e9073 z (s u w) y))) (e15316 x y z u w))
theorem e15318 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z ((b u w)*y)))*(K z (s (y*x) (T (s (1:X) (s w u)) (s u w))))) = (K z (s y (s (s (1:X) (s w u)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s (y*x) (T (s (1:X) (s w u)) (s u w)))))) (e15312 x y z w u y))) (e15317 x y z w u))
theorem e15319 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z ((b u w)*y)))*(K z (s (y*x) (s (1:X) (s w u))))) = (K z (s y (s (s (1:X) (s w u)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K z ((b u w)*y)))*(K z (s (y*x) j)))) (e15304 w u))) (e15318 x y z u w))
theorem e15320 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z ((b u w)*y)))*(K z ((y*x)*(s w u)))) = (K z (s y (s (s (1:X) (s w u)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K z ((b u w)*y)))*j)) (e15303 z (y*x) (s w u)))) (e15319 x y z u w))
theorem e15321 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z ((b u w)*y)))*(K z ((y*x)*(s w u)))) = (K z (s y (s (b (s w u) (1:X)) x))) :=
  (Eq.symm (e12439 (K z (s y (s (b (s w u) (1:X)) x))) (K z (s y (s (s (1:X) (s w u)) x))) ((a x y (K z ((b u w)*y)))*(K z ((y*x)*(s w u)))) (Eq.symm (e15302 z y (s w u) x)) (e15320 x y z u w)))
theorem e15322 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z ((b u w)*y)))*(K z (s (y*x) (s u w)))) = (K z (s y (s (s u w) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K z (s (y*x) (s u w))))) (e15069 z w u y))) (e15315 x y z w u))
theorem e15323 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z ((b u w)*y)))*(K z ((y*x)*(s w u)))) = (K z (s y (s (s u w) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K z ((b u w)*y)))*j)) (e15220 z (y*x) u w))) (e15322 x y z u w))
theorem e15324 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (s (b (s z u) (1:X)) w))) = (K x (s y (s (s u z) w))) :=
  (e12526 (K x (s y (s (b (s z u) (1:X)) w))) ((a w y (K x ((b u z)*y)))*(K x ((y*w)*(s z u)))) (K x (s y (s (s u z) w))) (Eq.symm (e15321 w y x u z)) (e15323 w y x u z))
theorem e15325 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s z (b (s u w) (1:X))))) = (K x (s y (s (s w u) z))) :=
  (e12526 (K x (y*(s z (b (s u w) (1:X))))) (K x (s y (s (b (s u w) (1:X)) z))) (K x (s y (s (s w u) z))) (Eq.symm (e15220 x y (b (s u w) (1:X)) z)) (e15324 x y u w z))
theorem e15326 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (s (s z u) w))) = (K x (y*(w*(s u z)))) :=
  (Eq.symm (e12526 (K x (y*(w*(s u z)))) (K x (y*(s w (b (s u z) (1:X))))) (K x (s y (s (s z u) w))) (Eq.symm (e15298 x y w (s u z))) (e15325 x y w u z)))
theorem e15327 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(z*(s (T u w) w)))) = (K x (s y (s (b u w) z))) :=
  (Eq.symm (e12526 (K x (s y (s (b u w) z))) (K x (s y (s (s w (T u w)) z))) (K x (y*(z*(s (T u w) w)))) (Eq.symm (e15297 x y w u z)) (e15326 x y w (T u w) z)))
theorem e15328 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (s (b z u) w))) = (K x (y*(w*(b u z)))) :=
  (Eq.symm (e12526 (K x (y*(w*(b u z)))) (K x (y*(w*(s (T z u) u)))) (K x (s y (s (b z u) w))) (Eq.symm (e15226 x y w z u)) (e15327 x y w z u)))
theorem e15329 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s z (b u w)))) = (K x (y*(z*(b w u)))) :=
  (e12526 (K x (y*(s z (b u w)))) (K x (s y (s (b u w) z))) (K x (y*(z*(b w u)))) (Eq.symm (e15220 x y (b u w) z)) (e15328 x y u w z))
theorem e15330 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (L y z (b z (1:X))) ((b z (1:X))*u))) = (K x (s y (s (T u z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (L y z (b z (1:X))) j))) (e12702 u z))) (e15287 x y z (T u z)))
theorem e15331 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (L y z (b z (1:X))) ((b z (1:X))*u))) = (K x (s y (b z u))) :=
  (Eq.symm (e12439 (K x (s y (b z u))) (K x (s y (s (T u z) z))) (K x (s (L y z (b z (1:X))) ((b z (1:X))*u))) (Eq.symm (e15293 x y u z)) (e15330 x y z u)))
theorem e15332 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y ((b z (1:X))*u))) = (K x (s y (b z u))) :=
  (Eq.symm (e12526 (K x (s y (b z u))) (K x (s (L y z (b z (1:X))) ((b z (1:X))*u))) (K x (s y ((b z (1:X))*u))) (Eq.symm (e15331 x y z u)) (e14832 x y z ((b z (1:X))*u))))
theorem e15333 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y z)*(T u (b y z)))) = (K x (s u (b z y))) :=
  (Eq.symm (e12526 (K x (s u (b z y))) (K x (b (b z y) (T u (b y z)))) (K x ((b y z)*(T u (b y z)))) (Eq.symm (e15137 x z y u)) (e15069 x z y (T u (b y z)))))
theorem e15334 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (b z u))) = (K x (y*(b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e23 (b u z) y))) (e15333 x u z y)))
theorem e15335 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y ((b z (1:X))*u))) = (K x (y*(b u z))) :=
  (e12526 (K x (s y ((b z (1:X))*u))) (K x (s y (b z u))) (K x (y*(b u z))) (e15332 x y z u) (e15334 x y z u))
theorem e15336 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(b z (b u (1:X))))) = (K x (s y (u*z))) :=
  (Eq.symm (e12526 (K x (s y (u*z))) (K x (s y ((b (b u (1:X)) (1:X))*z))) (K x (y*(b z (b u (1:X))))) (Eq.symm (e8582 x y u z)) (e15335 x y (b u (1:X)) z)))
theorem e15337 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) z (b x y)) = (T (s y x) y) :=
  (e12439 (L (b x y) z (b x y)) (b x y) (T (s y x) y) (e12457 (b x y) z) (e12746 y x))
theorem e15338 [Identities X] (x y z u : X) : (x*(b (L x y z) (b x u))) = (b (L x y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e3 x u))) (e674 x y z (b x u))))
theorem e15339 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L x y x) z) = ((b x z)*(a u w u)) :=
  (Eq.symm (e13712 x y (b x z) (b (L x y x) z) u w (e15338 x y x z)))
theorem e15340 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (L z u z) w))) = (K x (y*(b z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e15339 z u w (1:X) (1:X))))) (e13719 x y (b z w) (1:X) (1:X)))
theorem e15341 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (T (s z u) z) w))) = (K x (y*(b (b u z) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b j w)))) (e15337 u z (1:X)))) (e15340 x y (b u z) (1:X) w))
theorem e15342 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s (T z u) u))) = (K x (y*(b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e13790 z u (1:X) (1:X))))) (e13719 x y (b u z) (1:X) (1:X)))
theorem e15343 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s z (T u z)))) = (K x (y*(b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2551 z u))) (e15342 x y z u))
theorem e15344 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(b (b z u) u))) = (K x (y*(T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13789 u z))) (e15343 x y u (b z u))))
theorem e15345 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(T (s z u) z))) = (K x (y*(b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b j z)))) (e97 z u))) (e15344 x y (s z u) z)))
theorem e15346 [Identities X] (x y z u w v5 : X) : (T x (T (y*(K z (K u w))) v5)) = (T x (T y v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e13980 y z u w v5)))) (e10932 x (T y v5) z u w))
theorem e15347 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (T (b y (K z (K u w))) v5)) = (T x (T (b y (1:X)) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j v5))) (e13812 y z (K u w)))) (e15346 x (b y (1:X)) z u w v5))
theorem e15348 [Identities X] (x y z : X) : (K (b x y) (K x z)) = (K y (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (K x z))) (e3 x y))) (e3193 x (b x y) z)))
theorem e15349 [Identities X] (x y z : X) : (K x (K y (b x z))) = (K z (K x y)) :=
  (Eq.symm (e12439 (K z (K x y)) (K (b x z) (K x y)) (K x (K y (b x z))) (Eq.symm (e15348 x z y)) (e2590 x y (b x z))))
theorem e15350 [Identities X] (x y z : X) : (K x (s y (T z x))) = (K x (s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4521 y z x))) (e2745 x (s y (T z x)) z)))
theorem e15351 [Identities X] (x y : X) : (s (R x y (b y (1:X))) (x*y)) = (b y (K (x*y) (b y (1:X)))) :=
  (Eq.symm (Eq.trans (e12980 y (x*y)) (congrArg (fun j : X => (s j (x*y))) (e314 x y))))
theorem e15352 [Identities X] (x y z : X) : (s (R (s x y) (K z y) (b (K z y) (1:X))) (s x (T y z))) = (b (K z y) (K ((s x y)*(K z y)) (b (K z y) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R (s x y) (K z y) (b (K z y) (1:X))) j)) (e5349 x y z))) (e15351 (s x y) (K z y)))
theorem e15353 [Identities X] (x y z : X) : (b (K x y) (K ((s z y)*(K x y)) (b (K x y) (1:X)))) = (s (R (s z y) (K x y) (K y x)) (s z (T y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R (s z y) (K x y) j) (s z (T y x)))) (e2399 x y))) (e15352 z y x)))
theorem e15354 [Identities X] (x y z : X) : (b (K x y) (K ((s z y)*(K x y)) (b (K x y) (1:X)))) = (s (s z y) (s z (T y x))) :=
  (Eq.trans (e15353 x y z) (congrArg (fun j : X => (s j (s z (T y x)))) (e3063 (s z y) x y x)))
theorem e15355 [Identities X] (x y z : X) : (b (K x y) (K (s z (T y x)) (b (K x y) (1:X)))) = (s (s z y) (s z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (K j (b (K x y) (1:X))))) (e5349 z y x))) (e15354 x y z))
theorem e15356 [Identities X] (x y z : X) : (b (K x y) (K (s z (T y x)) (K y x))) = (s (s z y) (s z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (K (s z (T y x)) j))) (e2399 x y))) (e15355 x y z))
theorem e15357 [Identities X] (x y z : X) : (b (K x y) (K y (K x (s z (T y x))))) = (s (s z y) (s z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (Eq.symm (e2590 y x (s z (T y x)))))) (e15356 x y z))
theorem e15358 [Identities X] (x y z : X) : (b (K x y) (K y (K x (s z y)))) = (s (s z y) (s z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (K y j))) (e15350 x z y))) (e15357 x y z))
theorem e15359 [Identities X] (x y z : X) : (b (K x y) (K y (K x (b y z)))) = (s (s z y) (s z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e10823 y x z y))) (e15358 x y z))
theorem e15360 [Identities X] (x y z : X) : (b (K x y) (K z (K y x))) = (s (s z y) (s z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e15349 y x z))) (e15359 x y z))
theorem e15361 [Identities X] (x y z : X) : (s (s x y) (s x (T y z))) = ((K y z)*(K x (K y z))) :=
  (Eq.symm (e13891 z y (K x (K y z)) (s (s x y) (s x (T y z))) (e15360 z y x)))
theorem e15362 [Identities X] (x y z : X) : (s (s x y) (s x (T y z))) = (K y (T z x)) :=
  (Eq.symm (e12439 (K y (T z x)) ((K y z)*(K x (K y z))) (s (s x y) (s x (T y z))) (Eq.symm (e3957 y z x)) (e15361 x y z)))
theorem e15363 [Identities X] (x y z u : X) : (T (T x (b (b y z) (1:X))) (K u (b z y))) = (T x (T (b (b y z) (1:X)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (b (b y z) (1:X))) j)) (e2484 u y z))) (e4747 x (b (b y z) (1:X)) u))
theorem e15364 [Identities X] (x y z u : X) : (T (T x (b y z)) (K u (b y z))) = (T x (T (b (b z y) (1:X)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K u (b y z)))) (e2628 x z y))) (e15363 x z y u))
theorem e15365 [Identities X] (x y z u : X) : (T x (T (b (b y z) (1:X)) u)) = (T x (T (b z y) u)) :=
  (Eq.symm (e12526 (T x (T (b z y) u)) (T (T x (b z y)) (K u (b z y))) (T x (T (b (b y z) (1:X)) u)) (Eq.symm (e4747 x (b z y) u)) (e15364 x z y u)))

end AimBound.Cert
