import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq023

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:1027. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e13862 [Identities X] [FlexibleAll X] (x y : X) : (T (T x (b y (1:X))) y) = x :=
  (Eq.symm (e13861 (T (T x (b y (1:X))) y) (b y (1:X)) y x (e12481 (T (T x (b y (1:X))) y) y)))
theorem e13863 [Identities X] [FlexibleAll X] (x y : X) : (b x (T y (b x (1:X)))) = (s y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e13862 y x))) (e12875 (T y (b x (1:X))) x)))
theorem e13864 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b x (1:X)) (y*(b x (1:X))))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e13 y (b x (1:X))))) (e13863 x y))
theorem e13865 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (b (b x (1:X)) y)) z) = (K y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e3 (b x (1:X)) y))) (e12532 x (b (b x (1:X)) y) z)))
theorem e13866 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b y (1:X))) z) = (K (s x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e13864 y x))) (e13865 y (x*(b y (1:X))) z)))
theorem e13867 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (s x ((K y z)*u)) w) = (K (x*(b u (K z y))) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) w)) (e13860 y z u))) (e13866 x ((K y z)*u) w)))
theorem e13868 [Identities X] (x y z : X) : (s x (T x y)) = z → (K y x) = z :=
  fun h1 => (e12594 (K y x) (T x y) z (Eq.trans (congrArg (fun j : X => (s j (T x y))) (e2466 y x)) h1))
theorem e13869 [Identities X] (x y z : X) : (K ((K x y)*y) z) = (K y (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T z x))) (e3628 x y))) (e2600 ((K x y)*y) x z)))
theorem e13870 [Identities X] (x y z u : X) : (s x (T x ((K y z)*u))) = (K ((K z y)*u) x) :=
  (Eq.symm (Eq.trans (e3296 ((K z y)*u) x) (congrArg (fun j : X => (s x j)) (e10280 x z y u))))
theorem e13871 [Identities X] (x y z u w : X) : (K ((K x y)*z) u) = w → (K ((K y x)*z) u) = w :=
  fun h1 => (e13868 u ((K y x)*z) w (Eq.trans (e13870 u y x z) h1))
theorem e13872 [Identities X] (x y z u : X) : (K ((K x y)*z) u) = (K (z*(K y x)) u) :=
  (e13871 y x z u (K (z*(K y x)) u) (e13853 y x z u))
theorem e13873 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x ((K (y*(K z u)) w)*v5)) = v6 → (T x (v5*(K ((K u z)*y) w))) = v6 :=
  fun h1 => (e13403 x ((K u z)*y) w v5 v6 (Eq.trans (congrArg (fun j : X => (T x (j*v5))) (e13872 u z y w)) h1))
theorem e13874 [Identities X] (x y z u w : X) : (T x (K y (z*(K u w)))) = ((K y (K x z))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e11539 y x z u w))) (e3357 y x (z*(K u w)))))
theorem e13875 [Identities X] (x y z u w : X) : (T x (K y (z*(K u w)))) = (T x (K y z)) :=
  (Eq.symm (e12439 (T x (K y z)) ((K y (K x z))*x) (T x (K y (z*(K u w)))) (Eq.symm (e3357 y x z)) (e13874 x y z u w)))
theorem e13876 [Identities X] (x y z u w v5 : X) : (b x (T (y*(T x (K z u))) (K z (u*(K w v5))))) = (T y ((K (u*(K w v5)) z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (y*j) (K z (u*(K w v5)))))) (e13875 x z u w v5))) (e10277 x y z (u*(K w v5))))
theorem e13877 [Identities X] (x y z u w v5 : X) : (T x ((K (y*(K z u)) w)*v5)) = (b v5 (T (x*(T v5 (K w y))) (K w y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b v5 j)) (e13875 (x*(T v5 (K w y))) w y z u))) (e13876 v5 x w y z u)))
theorem e13878 [Identities X] (x y z u w v5 : X) : (T x ((K (y*(K z u)) w)*v5)) = (T x ((K y w)*v5)) :=
  (Eq.symm (e12439 (T x ((K y w)*v5)) (b v5 (T (x*(T v5 (K w y))) (K w y))) (T x ((K (y*(K z u)) w)*v5)) (Eq.symm (e10277 v5 x w y)) (e13877 x y z u w v5)))
theorem e13879 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (y*(K ((K z u)*w) v5))) = (T x ((K w v5)*y)) :=
  (e13873 x w u z v5 y (T x ((K w v5)*y)) (e13878 x w u z v5 y))
theorem e13880 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (y*(K z (T u w)))) = (T x ((K z u)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e13869 w z u))) (e13879 x y w z z u))
theorem e13881 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((K y (T z u))*w)) = (T x (w*(K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (w*(K y j)))) (e12475 z u))) (e13880 x w y (T z u) (b u z))))
theorem e13882 [Identities X] [FlexibleAll X] (x y z : X) : (T x (K y (b y z))) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e12514 y z)))) (e2623 x y z))
theorem e13883 [Identities X] (x y z u w : X) : (K x (T (L (T y z) u w) z)) = (K x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j z))) (Eq.symm (e41 y z u w)))) (e3181 x (L y u w) z))
theorem e13884 [Identities X] (x y z u w v5 : X) : (x*(K y (L z u w))) = v5 → ((K y (L (T z x) u w))*x) = v5 :=
  fun h1 => (e13338 x y (L (T z x) u w) v5 (Eq.trans (congrArg (fun j : X => (x*j)) (e13883 y z x u w)) h1))
theorem e13885 [Identities X] (x y z u : X) : ((x*y)*(K z (L u x y))) = (y*((T x y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e3793 z u x y))) (e6363 x y (K z u)))
theorem e13886 [Identities X] (x y z u : X) : ((K x (L (T y (z*u)) z u))*(z*u)) = (u*((T z u)*(K x y))) :=
  (e13884 (z*u) x y z u (u*((T z u)*(K x y))) (e13885 z u x y))
theorem e13887 [Identities X] (x y z u : X) : (((K x (T y (z*u)))*z)*u) = (u*((T z u)*(K x y))) :=
  (Eq.symm (e12526 (u*((T z u)*(K x y))) ((K x (L (T y (z*u)) z u))*(z*u)) (((K x (T y (z*u)))*z)*u) (Eq.symm (e13886 x y z u)) (e13663 x (T y (z*u)) z u)))
theorem e13888 [Identities X] (x y z u : X) : (T ((K x (T y (z*u)))*z) u) = ((T z u)*(K x y)) :=
  (e25 u ((T z u)*(K x y)) ((K x (T y (z*u)))*z) (Eq.symm (e13887 x y z u)))
theorem e13889 [Identities X] (x y z u : X) : (T ((K x (T y z))*(s z u)) u) = ((T (s z u) u)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((K x (T y j))*(s z u)) u)) (e17 z u))) (e13888 x y (s z u) u))
theorem e13890 [Identities X] (x y z u : X) : (T ((K x (T y z))*(s z u)) u) = ((b u z)*(K x y)) :=
  (Eq.trans (e13889 x y z u) (congrArg (fun j : X => (j*(K x y))) (e43 z u)))
theorem e13891 [Identities X] (x y z u : X) : (b (K x y) z) = u → ((K y x)*z) = u :=
  fun h1 => (Eq.symm (e12498 (K x y) ((K y x)*z) u (Eq.trans (congrArg (fun j : X => (b (K x y) j)) (e2615 x y z)) h1)))
theorem e13892 [Identities X] (x y z u : X) : (b (T x y) (z*(T (b z x) u))) = ((K y x)*(K (b z x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y x)*j)) (e2503 x z u))) (e2842 y x (z*(T (b z x) u)))))
theorem e13893 [Identities X] (x y z : X) : ((T x (K y z))*z) = (x*(T z (K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3355 x y z))) (e2560 x (K y z) z)))
theorem e13894 [Identities X] (x y z : X) : (T (x*y) (K y z)) = (x*(T y (K x z))) :=
  (Eq.symm (e12439 (x*(T y (K x z))) ((T x (K z y))*y) (T (x*y) (K y z)) (Eq.symm (e13893 x z y)) (e13225 x y z)))
theorem e13895 [Identities X] (x y z : X) : (T (x*y) (K y z)) = (T (x*y) (K x z)) :=
  (e12439 (T (x*y) (K y z)) (x*(T y (K x z))) (T (x*y) (K x z)) (e13894 x y z) (e2579 x y z))
theorem e13896 [Identities X] (x y z : X) : (T (x*(b x y)) (K (b x y) z)) = (T y (K x z)) :=
  (Eq.trans (e13895 x (b x y) z) (congrArg (fun j : X => (T j (K x z))) (e3 x y)))
theorem e13897 [Identities X] (x y z : X) : (T x (K (b y x) z)) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K (b y x) z))) (e3 y x))) (e13896 y x z))
theorem e13898 [Identities X] (x y : X) : (b (T x (b x y)) y) = (T (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (b x y)) j)) (e3 x y))) (e9330 x (b x y)))
theorem e13899 [Identities X] (x y z : X) : (b (T x (K (b y x) z)) (y*(T (b y x) z))) = (T (b x (y*(T (b y x) z))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x j) (y*(T (b y x) z)))) (e2503 x y z))) (e13898 x (y*(T (b y x) z))))
theorem e13900 [Identities X] (x y z : X) : (T (b x (y*(T (b y x) z))) x) = (b (T x (K y z)) (y*(T (b y x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(T (b y x) z)))) (e13897 x y z))) (e13899 x y z)))
theorem e13901 [Identities X] (x y z : X) : (T (b x (y*(T (b y x) z))) x) = ((K (K y z) x)*(K (b y x) z)) :=
  (Eq.symm (e12439 ((K (K y z) x)*(K (b y x) z)) (b (T x (K y z)) (y*(T (b y x) z))) (T (b x (y*(T (b y x) z))) x) (Eq.symm (e13892 x (K y z) y z)) (e13900 x y z)))
theorem e13902 [Identities X] (x y z : X) : (T (b x (y*(T (b y x) z))) x) = ((K y (K z x))*(K (b y x) z)) :=
  (Eq.trans (e13901 x y z) (congrArg (fun j : X => (j*(K (b y x) z))) (e2589 y z x)))
theorem e13903 [Identities X] (x y z : X) : ((K x (K y z))*(K (b x z) y)) = (T (K (b x z) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e2503 z x y))) (e13902 z x y)))
theorem e13904 [Identities X] (x y z : X) : ((K x (K y z))*(K (b x z) y)) = (K (s z x) y) :=
  (Eq.symm (e12439 (K (s z x) y) (T (K (b x z) y) z) ((K x (K y z))*(K (b x z) y)) (Eq.symm (e9477 x z y)) (e13903 x y z)))
theorem e13905 [Identities X] (x y z : X) : ((K x (K y z))*(K (b y z) x)) = (K (s z y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y z) x))) (e2620 y x z))) (e13904 y x z))
theorem e13906 [Identities X] (x y z : X) : (b (K (s x y) z) (K z (K y x))) = (K z (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K z (K y x)))) (e13905 z y x))) (e2475 (K z (K y x)) (b y x) z))
theorem e13907 [Identities X] (x y z : X) : ((K x (s y z))*(K x (K z y))) = (K x (b z y)) :=
  (e13891 (s y z) x (K x (K z y)) (K x (b z y)) (e13906 y z x))
theorem e13908 [Identities X] (x y z u : X) : (T x (K y (s z u))) = (T x (K y (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13907 y z u))) (e10932 x (K y (s z u)) y u z)))
theorem e13909 [Identities X] (x y z u w : X) : (T x (K y ((K z u)*w))) = (T x (K y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K y j))) (e2557 w z u))) (e13875 x y w z (T u w)))
theorem e13910 [Identities X] (x y z u : X) : ((T (T x (K y z)) u)*(K z y)) = ((K z y)*(T x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z y)*(T j u))) (e2720 x y z))) (e99 (K z y) (T x (K y z)) u)))
theorem e13911 [Identities X] (x y z : X) : ((T x y)*(b x (T z (T x y)))) = (b x (z*(T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e23 (T x y) z))) (e875 x y (T z (T x y)))))
theorem e13912 [Identities X] (x y z : X) : (T ((s x y)*(T y z)) y) = (b y (x*(T y z))) :=
  (Eq.trans (e13 ((s x y)*(T y z)) y) (congrArg (fun j : X => (b y j)) (e2444 x y z)))
theorem e13913 [Identities X] (x y z : X) : (T (x*(K y z)) y) = (b y (x*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2443 x y z))) (e13912 x y z))
theorem e13914 [Identities X] (x y z : X) : ((T x y)*(b x (T z (T x y)))) = (T (z*(K x y)) x) :=
  (e12439 ((T x y)*(b x (T z (T x y)))) (b x (z*(T x y))) (T (z*(K x y)) x) (e13911 x y z) (e13913 z x y))
theorem e13915 [Identities X] (x y z u : X) : (T (x*(K y z)) y) = u → ((K y z)*(T x (T y z))) = u :=
  fun h1 => (e13022 y z (T x (T y z)) u (Eq.trans (e13914 y z x) h1))
theorem e13916 [Identities X] (x y z : X) : ((K x y)*(T z (T x y))) = ((T z x)*(K x y)) :=
  (e13915 z x y ((T z x)*(K x y)) (e2715 z x y))
theorem e13917 [Identities X] (x y z : X) : (T (T x (K y z)) (T z y)) = (T x z) :=
  (Eq.symm (e12425 (K z y) (T x z) ((T (T x (K y z)) z)*(K z y)) (T (T x (K y z)) (T z y)) (Eq.symm (e13910 x y z z)) (e13916 z y (T x (K y z)))))
theorem e13918 [Identities X] (x y z u w : X) : (T (T x (K y z)) (T ((K u w)*z) y)) = (T x ((K u w)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T ((K u w)*z) y))) (e13909 x y u w z))) (e13917 x y ((K u w)*z)))
theorem e13919 [Identities X] (x y z u w v5 : X) : (T (T x (K y (b z u))) (T ((K w v5)*(s u z)) y)) = (T x ((K w v5)*(s u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T ((K w v5)*(s u z)) y))) (e13908 x y u z))) (e13918 x y (s u z) w v5))
theorem e13920 [Identities X] (x y z u w : X) : (T (T x (K y (b y z))) ((b y z)*(K u w))) = (T x ((K u (T w z))*(s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (K y (b y z))) j)) (e13890 u w z y))) (e13919 x y y z u (T w z)))
theorem e13921 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (T x (K y z)) ((b z y)*(K u w))) = (T x ((K u (T w y))*(s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j ((b z y)*(K u w)))) (e13882 x z y))) (e13920 x z y u w))
theorem e13922 [Identities X] (x y z : X) : (T x (L y z (b z (1:X)))) = (x*(K x y)) :=
  (Eq.trans (e2349 x (L y z (b z (1:X)))) (congrArg (fun j : X => (x*j)) (e9072 x y z)))
theorem e13923 [Identities X] (x y z : X) : (T x (L y z (b z (1:X)))) = (T x y) :=
  (Eq.symm (e12439 (T x y) (x*(K x y)) (T x (L y z (b z (1:X)))) (e2349 x y) (e13922 x y z)))
theorem e13924 [Identities X] [FlexibleAll X] (x y z : X) : (T x (y*(b z (1:X)))) = (T x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e12697 y z))) (e13923 x (s y z) z))
theorem e13925 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s y ((K z u)*w))) = (T x (y*(b w (K u z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e13860 z u w))) (e13924 x y ((K z u)*w))))
theorem e13926 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (b y (z*u)) (u*z))) = w → (K x (s (z*u) y)) = w :=
  fun h1 => (e13773 x y (z*u) w (Eq.trans (e11562 x (b y (z*u)) z u) h1))
theorem e13927 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (b y ((K z u)*w)) w)) = (K x (s ((K z u)*w) y)) :=
  (Eq.symm (e13926 x y (K z u) w (K x (T (b y ((K z u)*w)) w)) (e10960 x (b y ((K z u)*w)) w z u)))
theorem e13928 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (T (b y ((K z u)*w)) w)) = (x*(K x (s ((K z u)*w) y))) :=
  (Eq.trans (e2349 x (T (b y ((K z u)*w)) w)) (congrArg (fun j : X => (x*j)) (e13927 x y z u w)))
theorem e13929 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (T (b y ((K z u)*w)) w)) = v5 → (T x (s ((K z u)*w) y)) = v5 :=
  fun h1 => (e12992 x (s ((K z u)*w) y) v5 (Eq.trans (Eq.symm (e13928 x y z u w)) h1))
theorem e13930 [Identities X] (x y z u : X) : (b (x*(K y z)) x) = u → (K z y) = u :=
  fun h1 => (Eq.symm (e12498 (x*(K y z)) (K z y) u (Eq.trans (congrArg (fun j : X => (b (x*(K y z)) j)) (e2474 x y z)) h1)))
theorem e13931 [Identities X] (x y z u : X) : (T (K x (T y z)) z) = u → (K x y) = u :=
  fun h1 => (e13595 x y z u (Eq.trans (e2558 x (T y z) z) h1))
theorem e13932 [Identities X] (x y z u : X) : (K (b x y) (T z y)) = u → (K (s y x) z) = u :=
  fun h1 => (e13931 (s y x) z y u (Eq.trans (e2519 y x (T z y)) h1))
theorem e13933 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y z)) = u → (K (b z y) x) = u :=
  fun h1 => (e12524 x (b z y) u (Eq.trans (e12972 x z y) h1))
theorem e13934 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (b x y) (1:X)) z) = u → (K (b y x) z) = u :=
  fun h1 => (e13933 z x y u (Eq.trans (Eq.symm (e12488 (b x y) z)) h1))
theorem e13935 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (L (b x y) x z) (1:X)) u) = w → (K (b (z*y) (z*x)) u) = w :=
  fun h1 => (e13934 (z*x) (z*y) u w (Eq.trans (congrArg (fun j : X => (K (b j (1:X)) u)) (Eq.symm (e209 x y z))) h1))
theorem e13936 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (K (b x y) z) y u) = w → (K (b (u*x) (u*y)) z) = w :=
  fun h1 => (e13935 y x u z w (Eq.trans (e2506 y x y u z) h1))
theorem e13937 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (x*y) (x*z)) u) = (K (b y z) (L u z x)) :=
  (e13936 y z u x (K (b y z) (L u z x)) (e3793 (b y z) u z x))
theorem e13938 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x ((K y z)*u)) (L w ((K y z)*u) (K z y))) = (K (b ((K z y)*x) u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b ((K z y)*x) j) w)) (e2615 z y u))) (e13937 (K z y) x ((K y z)*u) w)))
theorem e13939 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b ((K x y)*z) u) w) = (K (b z ((K y x)*u)) w) :=
  (e12526 (K (b ((K x y)*z) u) w) (K (b z ((K y x)*u)) (L w ((K y x)*u) (K x y))) (K (b z ((K y x)*u)) w) (Eq.symm (e13938 z y x u w)) (e13460 (b z ((K y x)*u)) w ((K y x)*u) x y))
theorem e13940 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x ((K y z)*u)) (T w u)) = (K (s u ((K z y)*x)) w) :=
  (Eq.symm (e13932 ((K z y)*x) u w (K (b x ((K y z)*u)) (T w u)) (e13939 z y x u (T w u))))
theorem e13941 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (x*(K (T (b y ((K z u)*w)) w) v5)) x) = (K v5 (s ((K z u)*w) y)) :=
  (e12526 (b (x*(K (T (b y ((K z u)*w)) w) v5)) x) (K v5 (T (b y ((K z u)*w)) w)) (K v5 (s ((K z u)*w) y)) (e2475 x (T (b y ((K z u)*w)) w) v5) (e13927 v5 y z u w))
theorem e13942 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (x*(K (b y ((K z u)*w)) (T v5 w))) x) = (K v5 (s ((K z u)*w) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) x)) (e2562 (b y ((K z u)*w)) w v5))) (e13941 x y z u w v5))
theorem e13943 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (x*(K (s y ((K z u)*w)) v5)) x) = (K v5 (s ((K u z)*y) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) x)) (e13940 w u z y v5))) (e13942 x w u z y v5))
theorem e13944 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s ((K y z)*u) w)) = (K x (s u ((K z y)*w))) :=
  (Eq.symm (e13930 (1:X) (s u ((K z y)*w)) x (K x (s ((K y z)*u) w)) (e13943 (1:X) u z y w x)))
theorem e13945 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (T (b y ((K z u)*w)) w)) = (x*(K x (s w ((K u z)*y)))) :=
  (Eq.trans (e13928 x y z u w) (congrArg (fun j : X => (x*j)) (e13944 x z u w y)))
theorem e13946 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (T (b y ((K z u)*w)) w)) = (T x (s w ((K u z)*y))) :=
  (Eq.symm (e12439 (T x (s w ((K u z)*y))) (x*(K x (s w ((K u z)*y)))) (T x (T (b y ((K z u)*w)) w)) (e2349 x (s w ((K u z)*y))) (e13945 x y z u w)))
theorem e13947 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s ((K y z)*u) w)) = (T x (s u ((K z y)*w))) :=
  (e13929 x w y z u (T x (s u ((K z y)*w))) (e13946 x w y z u))
theorem e13948 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s ((K y z)*u) w)) = (T x (u*(b w (K y z)))) :=
  (Eq.symm (e12439 (T x (u*(b w (K y z)))) (T x (s u ((K z y)*w))) (T x (s ((K y z)*u) w)) (Eq.symm (e13925 x u z y w)) (e13947 x y z u w)))
theorem e13949 [Identities X] (x y z u w : X) : (T (T x (K y z)) ((K u w)*y)) = (T x (T ((K u w)*y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T ((K u w)*y) z))) (e2720 x y z))) (e13918 (T x (K y z)) z y u w)))
theorem e13950 [Identities X] (x y z u w : X) : (T x (K ((K y z)*u) w)) = (T x (K u w)) :=
  (e12463 (T x (K ((K y z)*u) w)) ((K y z)*u) (T x (T ((K y z)*u) w)) (T x (K u w)) (e7733 x ((K y z)*u) w) (e13949 x u w y z))
theorem e13951 [Identities X] (x y z u w : X) : (T (T x (K y z)) (b z ((K u w)*y))) = (T x (s ((K u w)*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b z ((K u w)*y)))) (e13950 x u w y z))) (e10726 x ((K u w)*y) z))
theorem e13952 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y z (K u w))) = (T x y) :=
  (e12526 (T x (L y z (K u w))) (T (T x y) (a y z (K u w))) (T x y) (Eq.symm (e13545 x y z (K u w))) (e13178 (T x y) y z u w))
theorem e13953 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b (K y z) u) w)) = (T x (b u ((K y z)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e215 (K y z) u w))) (e13952 x (b (b (K y z) u) w) (b (K y z) u) y z)))
theorem e13954 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (K x y) z) (K y x)) = (z*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y x))) (Eq.symm (e2524 x y z)))) (e12464 (K y x) z))
theorem e13955 [Identities X] (x y z u w : X) : (b x (T (y*x) (K z (K u w)))) = (T y ((K (K u w) z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (y*j) (K z (K u w))))) (e10810 x z u w))) (e10277 x y z (K u w)))
theorem e13956 [Identities X] (x y z u w : X) : (T x ((K (K y z) u)*w)) = (b w (x*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b w j)) (e10810 (x*w) u y z))) (e13955 w x u y z)))
theorem e13957 [Identities X] (x y z u w : X) : (T x ((K (K y z) u)*w)) = (T x w) :=
  (Eq.symm (e12439 (T x w) (b w (x*w)) (T x ((K (K y z) u)*w)) (e13 x w) (e13956 x y z u w)))
theorem e13958 [Identities X] (x y z u w : X) : (T x (b (T y (K z u)) w)) = (T x (b y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2842 (K z u) y w))) (e13957 x z u y (b y w)))
theorem e13959 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b (K y z) u) w)) = (T x (b (u*(K z y)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j w))) (e13954 y z u))) (e13958 x (b (K y z) u) z y w)))
theorem e13960 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x y) z (K u y)) = (T x (L y z u)) :=
  (Eq.symm (e12439 (T x (L y z u)) (T (T x y) (a y z u)) (L (T x y) z (K u y)) (Eq.symm (e13545 x y z u)) (e13160 (T x y) z u y)))
theorem e13961 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (s (z*(y*x)) (T (z*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (z*(y*x)) j)) (e12630 z y x))) (e4880 z y x)))
theorem e13962 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(y*(K z u))) (T (x*(K z (T u y))) y)) = (L y (K z (T u y)) x) :=
  (Eq.symm (Eq.trans (e13961 y (K z (T u y)) x) (congrArg (fun j : X => (s (x*j) (T (x*(K z (T u y))) y))) (e2595 z u y))))
theorem e13963 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y (T z x)) u) = (L x (K y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j u)) (e12617 y z x))) (e12569 x (K y z) (K y z) u))
theorem e13964 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(y*(K z u))) (T (x*(K z (T u y))) y)) = (L y (K z u) x) :=
  (e12526 (s (x*(y*(K z u))) (T (x*(K z (T u y))) y)) (L y (K z (T u y)) x) (L y (K z u) x) (e13962 x y z u) (e13963 y z u x))
theorem e13965 [Identities X] (x y z u : X) : ((T ((K x y)*z) u)*(K y x)) = ((K y x)*(T (z*(K x y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j u)*(K y x))) (e3617 z x y))) (e13910 (z*(K x y)) x y u))
theorem e13966 [Identities X] (x y z : X) : ((x*y)*(K y (T z x))) = ((K y z)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e7641 y z x))) (e23 (x*y) (K y z)))
theorem e13967 [Identities X] (x y z : X) : ((K x y)*(z*x)) = (z*(T x (T y z))) :=
  (Eq.symm (e12930 z x (T y z) ((K x y)*(z*x)) (e13966 z x y)))
theorem e13968 [Identities X] (x y z u w : X) : ((T ((K x y)*z) u)*(T (K y x) (T w (T ((K x y)*z) u)))) = ((K (K y x) w)*((K y x)*(T (z*(K x y)) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (K y x) w)*j)) (e13965 x y z u))) (e13967 (K y x) w (T ((K x y)*z) u))))
theorem e13969 [Identities X] (x y z u w : X) : ((T ((K x y)*z) u)*(T (K y x) (T w (T ((K x y)*z) u)))) = ((K y (K x w))*((K y x)*(T (z*(K x y)) u))) :=
  (Eq.trans (e13968 x y z u w) (congrArg (fun j : X => (j*((K y x)*(T (z*(K x y)) u)))) (e2589 y x w)))
theorem e13970 [Identities X] (x y z u w : X) : ((T ((K x y)*z) u)*(T (K y x) (T w (T ((K x y)*z) u)))) = ((K y (T x w))*(T (z*(K x y)) u)) :=
  (Eq.symm (e12439 ((K y (T x w))*(T (z*(K x y)) u)) ((K y (K x w))*((K y x)*(T (z*(K x y)) u))) ((T ((K x y)*z) u)*(T (K y x) (T w (T ((K x y)*z) u)))) (Eq.symm (e4563 y x w (T (z*(K x y)) u))) (e13969 x y z u w)))
theorem e13971 [Identities X] (x y z u w : X) : ((T ((K x y)*z) u)*(K y (T x (T w (T ((K x y)*z) u))))) = ((K y (T x w))*(T (z*(K x y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T ((K x y)*z) u)*j)) (Eq.symm (e2558 y x (T w (T ((K x y)*z) u)))))) (e13970 x y z u w))
theorem e13972 [Identities X] (x y z u w : X) : ((T ((K x y)*z) u)*(K y (T x w))) = ((K y (T x w))*(T (z*(K x y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T ((K x y)*z) u)*j)) (e11255 y x w (T ((K x y)*z) u)))) (e13971 x y z u w))
theorem e13973 [Identities X] (x y z u : X) : (T ((K x y)*z) (K u x)) = ((K x y)*(T z (K x u))) :=
  (e12993 ((K x y)*z) x u ((K x y)*(T z (K x u))) (e2762 x y z u))
theorem e13974 [Identities X] (x y z u : X) : (T ((K x y)*z) (K u x)) = ((K x y)*(T z (K u x))) :=
  (Eq.trans (e13973 x y z u) (congrArg (fun j : X => ((K x y)*j)) (e2623 z x u)))
theorem e13975 [Identities X] (x y z u : X) : ((K x (K y z))*(u*(K x y))) = ((K x (T y z))*(T u (K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (e10351 x y u))) (e4563 x y z (T u (K y x))))
theorem e13976 [Identities X] (x y z u : X) : (T ((K x (T y z))*u) (K y x)) = ((K x (K y z))*(u*(K x y))) :=
  (e12439 (T ((K x (T y z))*u) (K y x)) ((K x (T y z))*(T u (K y x))) ((K x (K y z))*(u*(K x y))) (e13974 x (T y z) u y) (e13975 x y z u))
theorem e13977 [Identities X] (x y z u w : X) : ((K x y)*(T ((K y (K x z))*(u*(K y x))) w)) = ((T ((K y (T x z))*u) w)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(T j w))) (e13976 y x z u))) (e99 (K x y) ((K y (T x z))*u) w))
theorem e13978 [Identities X] (x y z u w : X) : (s x (K y (T z u))) = w → (x*(K z (T y u))) = w :=
  fun h1 => (e13328 x (T y u) z w (Eq.trans (congrArg (fun j : X => (s x j)) (e2562 y u z)) h1))
theorem e13979 [Identities X] (x y z u w : X) : (T ((K x (K y z))*u) w) = ((T u w)*(K x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*u) w)) (e13337 x y z (u*w)))) (e13888 x (K y z) u w))
theorem e13980 [Identities X] (x y z u w : X) : (T (x*(K y (K z u))) w) = ((T x w)*(K y (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j w)) (e10988 y z u x))) (e13979 y z u x w))
theorem e13981 [Identities X] (x y z u : X) : (s (x*(K y (K z u))) (K y z)) = (s x (T (K y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (K y z))) (Eq.symm (e2590 y z u)))) (e5191 x u (K y z)))
theorem e13982 [Identities X] (x y z u w : X) : (s (T (x*(K y (K z u))) w) (K y z)) = (s (T x w) (T (K y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (K y z))) (Eq.symm (e13980 x y z u w)))) (e13981 (T x w) y z u))
theorem e13983 [Identities X] (x y z u w : X) : (s (T ((K x (T y z))*u) w) (K x y)) = (s (T ((K x y)*u) w) (T (K x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j w) (K x y))) (e10989 x y u z))) (e13982 ((K x y)*u) x y z w))
theorem e13984 [Identities X] (x y z u w : X) : (s (T ((K x y)*z) u) (T (K x y) w)) = ((T ((K x (T y w))*z) u)*(K y x)) :=
  (Eq.symm (e13328 (T ((K x (T y w))*z) u) x y (s (T ((K x y)*z) u) (T (K x y) w)) (e13983 x y w z u)))
theorem e13985 [Identities X] (x y z u w : X) : (s (T ((K x y)*z) u) (K x (T y w))) = ((T ((K x (T y w))*z) u)*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T ((K x y)*z) u) j)) (Eq.symm (e2558 x y w)))) (e13984 x y z u w))
theorem e13986 [Identities X] (x y z u w : X) : ((T ((K x (T y z))*u) w)*(K y x)) = ((T ((K x y)*u) w)*(K y (T x z))) :=
  (Eq.symm (e13978 (T ((K x y)*u) w) x y z ((T ((K x (T y z))*u) w)*(K y x)) (e13985 x y u w z)))
theorem e13987 [Identities X] (x y z u w : X) : ((K x y)*(T ((K y (K x z))*(u*(K y x))) w)) = ((T ((K y x)*u) w)*(K x (T y z))) :=
  (e12526 ((K x y)*(T ((K y (K x z))*(u*(K y x))) w)) ((T ((K y (T x z))*u) w)*(K x y)) ((T ((K y x)*u) w)*(K x (T y z))) (e13977 x y z u w) (e13986 y x z u w))
theorem e13988 [Identities X] (x y z u w : X) : ((T ((K x y)*z) u)*(K y (T x w))) = ((K y x)*(T (z*(K x (T y w))) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y x)*(T j u))) (e11512 x y w z))) (e13987 y x w z u)))
theorem e13989 [Identities X] (x y z u w : X) : ((K x (T y z))*(T (u*(K y x)) w)) = ((K x y)*(T (u*(K y (T x z))) w)) :=
  (e12526 ((K x (T y z))*(T (u*(K y x)) w)) ((T ((K y x)*u) w)*(K x (T y z))) ((K x y)*(T (u*(K y (T x z))) w)) (Eq.symm (e13972 y x u w z)) (e13988 y x u w z))
theorem e13990 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(K (y*x) z)) y) = (b y (T (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e12537 y x z))) (e3563 y x z))
theorem e13991 [Identities X] (x y z u : X) : (K (K x y) (K z u)) = (1:X) :=
  (Eq.symm (e12426 (K u (K x y)) (K u (T (K x y) z)) (K (K x y) (K z u)) (Eq.symm (e13337 u x y z)) (e12618 u (K x y) z)))
theorem e13992 [Identities X] (x y z u : X) : (T (K x y) (K z u)) = (K x y) :=
  (e627 (K x y) (K z u) (e13991 x y z u))
theorem e13993 [Identities X] (x y z u w : X) : (K x (T y (K z u))) = w → (K x y) = w :=
  fun h1 => (e13931 x y (K z u) w (Eq.trans (e13992 x (T y (K z u)) z u) h1))
theorem e13994 [Identities X] (x y z u w : X) : (K x (T y (z*u))) = w → (K x (T y (u*z))) = w :=
  fun h1 => (e13993 x (T y (u*z)) u z w (Eq.trans (congrArg (fun j : X => (K x j)) (e13398 y u z)) h1))
theorem e13995 [Identities X] (x y z u w : X) : (K x (T y ((K z u)*w))) = (K x (T y w)) :=
  (e13994 x y w (K z u) (K x (T y w)) (e10960 x y w z u))
theorem e13996 [Identities X] (x y z u w : X) : (x*(K y (T z ((K u w)*x)))) = ((K y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e13995 y z u w x)))) (e2557 x y z))
theorem e13997 [Identities X] (x y z u w : X) : (x*(T (K y z) ((K u w)*x))) = ((K y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2558 y z ((K u w)*x)))) (e13996 x y z u w))
theorem e13998 [Identities X] (x y z u : X) : (T x (K y z)) = u → (T u (K z y)) = x :=
  fun h1 => (e12483 (T u (K z y)) (K y z) x (Eq.trans (e2720 u z y) (Eq.symm h1)))
theorem e13999 [Identities X] (x y z u : X) : (T (x*(T y ((K z u)*x))) (K u z)) = (y*(T x (K u z))) :=
  (e13998 (y*(T x (K u z))) z u (x*(T y ((K z u)*x))) (e13491 y x u z))
theorem e14000 [Identities X] (x y z u w : X) : (T ((K x y)*z) (K u w)) = ((K x y)*(T z (K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K u w))) (e13997 z x y w u))) (e13999 z (K x y) w u))
theorem e14001 [Identities X] (x y z u : X) : (b (T x y) ((T x z)*u)) = ((K y x)*((K x z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y x)*j)) (e2704 x z u))) (e2842 y x ((T x z)*u))))
theorem e14002 [Identities X] (x y z u : X) : ((K (R x (b x y) z) u)*(y*z)) = (((K x u)*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (Eq.symm (e3990 x y z u)))) (e72 (K x u) y z))
theorem e14003 [Identities X] (x y z u : X) : (((K x y)*(T x z))*u) = ((K x y)*((T x z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j y)*((T x z)*u))) (e1935 x z u))) (e14002 x (T x z) u y)))
theorem e14004 [Identities X] (x y z u : X) : (((K x y)*(T x z))*u) = ((K x z)*((T x y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e4925 x z y))) (e14003 x z y u))
theorem e14005 [Identities X] (x y z u : X) : (((K x y)*(T x z))*(b (T x y) u)) = ((K x z)*u) :=
  (Eq.symm (e12439 ((K x z)*u) ((K x z)*((T x y)*(b (T x y) u))) (((K x y)*(T x z))*(b (T x y) u)) (Eq.symm (e637 (K x z) (T x y) u)) (e14004 x y z (b (T x y) u))))
theorem e14006 [Identities X] (x y z u : X) : ((K x y)*((T x z)*(b (T x y) u))) = ((K x z)*u) :=
  (e12526 ((K x y)*((T x z)*(b (T x y) u))) (((K x y)*(T x z))*(b (T x y) u)) ((K x z)*u) (Eq.symm (e14003 x y z (b (T x y) u))) (e14005 x y z u))
theorem e14007 [Identities X] (x y z u : X) : ((T x y)*(b (T x z) u)) = ((K z x)*((K x y)*u)) :=
  (Eq.symm (e2616 x z ((T x y)*(b (T x z) u)) ((K x y)*u) (e14006 x z y u)))
theorem e14008 [Identities X] (x y z u w : X) : ((T x y)*(b (T x z) u)) = w → ((K x y)*((K z x)*u)) = w :=
  fun h1 => (e13022 x y ((K z x)*u) w (Eq.trans (congrArg (fun j : X => ((T x y)*j)) (e4992 x z u)) h1))
theorem e14009 [Identities X] (x y z u w : X) : ((K x y)*((K y z)*u)) = w → ((K y z)*((K x y)*u)) = w :=
  fun h1 => (e14008 y z x u w (Eq.trans (e14007 y z x u) h1))
theorem e14010 [Identities X] (x y z u w : X) : (b (T x y) ((T x z)*u)) = w → ((K x z)*((K y x)*u)) = w :=
  fun h1 => (e14009 y x z u w (Eq.trans (Eq.symm (e14001 x y z u)) h1))
theorem e14011 [Identities X] (x y z u w : X) : (b x (T (y*(T x (K z u))) (K u z))) = w → (T y ((K u z)*x)) = w :=
  fun h1 => (e12442 x (T y ((K u z)*x)) w (Eq.trans (congrArg (fun j : X => (b x j)) (Eq.symm (e13491 y x z u))) h1))
theorem e14012 [Identities X] (x y z u w : X) : (T x ((K y z)*u)) = w → (T x ((K z y)*u)) = w :=
  fun h1 => (e14011 u x y z w (Eq.trans (e10278 u x y z) h1))
theorem e14013 [Identities X] (x y z u : X) : (T x ((K y z)*u)) = (T x (u*(K z y))) :=
  (e14012 x z y u (T x (u*(K z y))) (e10866 x z y u))
theorem e14014 [Identities X] (x y z u : X) : (T (x*(T y (x*(K z u)))) (K z u)) = (y*(T x (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (K z u))) (e14013 y u z x))) (e13999 x y u z))
theorem e14015 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (y*z))*y) = (y*(K x (z*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(K x j))) (e12464 y z))) (e2557 y x (y*z))))
theorem e14016 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (b y (K z u)) w)) = v5 → (K x (((K u z)*y)*w)) = v5 :=
  fun h1 => (e13384 x ((K u z)*y) w v5 (Eq.trans (congrArg (fun j : X => (K x (b j w))) (e13860 u z y)) h1))
theorem e14017 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (T y z)) (K z y)) = ((K y z)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z y))) (e12933 x y z))) (e3616 (b x y) y z))
theorem e14018 [Identities X] (x y z u : X) : (x*(b (T x y) (b x z))) = u → (b (T x y) z) = u :=
  fun h1 => (Eq.symm (e12452 x (b (T x y) z) u (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e13759 x y z))) h1)))
theorem e14019 [Identities X] (x y z u : X) : ((K x y)*(b y z)) = u → (b (T y x) z) = u :=
  fun h1 => (e14018 y x z u (Eq.trans (e2523 y x (b y z)) h1))
theorem e14020 [Identities X] (x y z u w : X) : ((K x (K y z))*(b y u)) = w → (b (T y (K z x)) u) = w :=
  fun h1 => (e14019 (K z x) y u w (Eq.trans (congrArg (fun j : X => (j*(b y u))) (e2588 z x y)) h1))
theorem e14021 [Identities X] (x y z u : X) : ((K x (K y (b z y)))*(b z (T y u))) = (T (b z (T y u)) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(b z (T y u)))) (e7179 y z u))) (e3355 x y (b z (T y u))))
theorem e14022 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y z))*(b y (T z u))) = (T (b y (T z u)) (K x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(b y (T z u)))) (e12562 z y))) (e14021 x z y u))
theorem e14023 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x (T y z)) (K u y)) = (b (T x (K y u)) (T y z)) :=
  (Eq.symm (e14020 u x y (T y z) (T (b x (T y z)) (K u y)) (e14022 u x y z)))
theorem e14024 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x (K y z)) (T y z)) = (b (x*(K z y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e10351 z y x))) (e12544 z y (T x (K y z)))))
theorem e14025 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (T y z)) (K z y)) = (b (x*(K z y)) y) :=
  (e12526 (T (b x (T y z)) (K z y)) (b (T x (K y z)) (T y z)) (b (x*(K z y)) y) (e14023 x y z z) (e14024 x y z))
theorem e14026 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(K y z)) z) = ((K z y)*(b x z)) :=
  (Eq.symm (e12526 ((K z y)*(b x z)) (T (b x (T z y)) (K y z)) (b (x*(K y z)) z) (Eq.symm (e14017 x z y)) (e14025 x z y)))
theorem e14027 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b (b z (1:X)) x)) = (b (b z (K y x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e13812 z y x))) (e14026 (b z (1:X)) y x)))
theorem e14028 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (T (b z (1:X)) (x*z))) = ((K x y)*(b (b z (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (Eq.symm (e9205 z x)))) (e12540 x y (b (b z (1:X)) x)))
theorem e14029 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (T (b z (1:X)) (x*z))) = (b (b z (K y x)) x) :=
  (Eq.symm (e12439 (b (b z (K y x)) x) ((K x y)*(b (b z (1:X)) x)) (s (T x y) (T (b z (1:X)) (x*z))) (Eq.symm (e14027 x y z)) (e14028 x y z)))
theorem e14030 [Identities X] [FlexibleAll X] (x y z : X) : (T x (L y (b z (1:X)) z)) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L y (b z (1:X)) j))) (e12437 z))) (e13923 x y (b z (1:X))))
theorem e14031 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (T (b (b y (1:X)) z) u)) = (T x (T (y*z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e245 y z u))) (e14030 x (T (b (b y (1:X)) z) u) y)))
theorem e14032 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x y) z) = u → (K z (b y x)) = u :=
  fun h1 => (e12524 (b y x) z u (Eq.trans (e2504 y x z) h1))
theorem e14033 [Identities X] [FlexibleAll X] (x y z : X) : (K x y) = z → (K x (b x y)) = z :=
  fun h1 => (e14032 y x x z (Eq.trans (e12954 y x) h1))
theorem e14034 [FlexibleAll X] (x y z u : X) : (x*y) = x → (a z u z) = y :=
  fun h1 => (e24 x (a z u z) y (Eq.trans (e12574 x z u) (Eq.symm h1)))
theorem e14035 [Identities X] (x y z u : X) : ((K x (T y z))*((K y (T x z))*u)) = u :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K y (T x z))*u))) (e2562 x z y))) (e2615 (T x z) y u))
theorem e14036 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y x) = ((K z (T u w))*(K u (T z w))) :=
  (e14034 (K u (T z w)) ((K z (T u w))*(K u (T z w))) x y (e14035 u z w (K u (T z w))))
theorem e14037 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y x) = ((K z (T u w))*v5) → (K u (T z w)) = v5 :=
  fun h1 => (e24 (K z (T u w)) (K u (T z w)) v5 (Eq.trans (Eq.symm (e14036 x y z u w)) h1))
theorem e14038 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b x y)) = z → (K x y) = z :=
  fun h1 => (e13868 y x z (Eq.trans (Eq.symm (e12513 x y)) h1))
theorem e14039 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y x)) = z → (K y x) = z :=
  fun h1 => (e14038 y x z (Eq.trans (Eq.symm (e13164 x y)) h1))
theorem e14040 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x y) x) = z → (K y x) = z :=
  fun h1 => (e14039 x y z (Eq.trans (Eq.symm (e12525 x y x)) h1))
theorem e14041 [Identities X] (x y z : X) : (K (b x ((T x y)*z)) x) = (K z x) :=
  (Eq.symm (e12526 (K z x) (K (b (T x y) ((T x y)*z)) x) (K (b x ((T x y)*z)) x) (Eq.symm (e728 (T x y) z x)) (e3843 x y ((T x y)*z))))
theorem e14042 [Identities X] [FlexibleAll X] (x y z : X) : (K ((T x y)*z) x) = (K z x) :=
  (e14040 x ((T x y)*z) (K z x) (e14041 x y z))
theorem e14043 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*y) (T x z)) = (K y (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*y) (T x z))) (e12475 x z))) (e14042 (T x z) (b z x) y))
theorem e14044 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y x) = ((K (z*u) (T z w))*(K z (T u w))) :=
  (Eq.trans (e14036 x y u z w) (congrArg (fun j : X => (j*(K z (T u w)))) (Eq.symm (e14043 z u w))))
theorem e14045 [Identities X] [FlexibleAll X] (x y z : X) : (K x (T (x*y) z)) = (K x (T y z)) :=
  (e14037 (1:X) (1:X) (x*y) x z (K x (T y z)) (e14044 (1:X) (1:X) x y z))
theorem e14046 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b x (T (x*y) z))) = (K x (T y z)) :=
  (e14033 x (T (x*y) z) (K x (T y z)) (e14045 x y z))
theorem e14047 [Identities X] [FlexibleAll X] (x y z : X) : (K x (T (b x y) z)) = (K x (b x (T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b x (T j z)))) (e3 x y))) (e14046 x (b x y) z)))
theorem e14048 [Identities X] [FlexibleAll X] (x y z : X) : (x*(K x (T (b x y) z))) = (T x (b x (T y z))) :=
  (Eq.symm (Eq.trans (e2349 x (b x (T y z))) (congrArg (fun j : X => (x*j)) (Eq.symm (e14047 x y z)))))
theorem e14049 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b x (T y z))) = u → (T x (T (b x y) z)) = u :=
  fun h1 => (e12992 x (T (b x y) z) u (Eq.trans (e14048 x y z) h1))
theorem e14050 [Identities X] (x y z : X) : (T x (b (b y (1:X)) z)) = (T x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e7104 y z))) (e13923 x (b (b y (1:X)) z) (b y (1:X)))))
theorem e14051 [Identities X] (x y z u : X) : (T x (b (b y (1:X)) (T (T z y) u))) = (T x ((T z u)*y)) :=
  (Eq.trans (e14050 x y (T (T z y) u)) (congrArg (fun j : X => (T x j)) (e99 y z u)))
theorem e14052 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (1:X)) (T (b (b x (1:X)) (T y x)) z)) = (T (b x (1:X)) ((T y z)*x)) :=
  (e14049 (b x (1:X)) (T y x) z (T (b x (1:X)) ((T y z)*x)) (e14051 (b x (1:X)) x y z))
theorem e14053 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (1:X)) (T (x*(T y x)) z)) = (T (b x (1:X)) ((T y z)*x)) :=
  (e12526 (T (b x (1:X)) (T (x*(T y x)) z)) (T (b x (1:X)) (T (b (b x (1:X)) (T y x)) z)) (T (b x (1:X)) ((T y z)*x)) (Eq.symm (e14031 (b x (1:X)) x (T y x) z)) (e14052 x y z))
theorem e14054 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (1:X)) (T (y*x) z)) = (T (b x (1:X)) ((T y z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) (T j z))) (e23 x y))) (e14053 x y z))
theorem e14055 [Identities X] (x y : X) : ((b (b x (1:X)) y)*(b x (1:X))) = (y*(K (y*x) (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e3224 x y))) (e7 y (b x (1:X)))))
theorem e14056 [Identities X] (x y : X) : (s x (T (b y (1:X)) (x*y))) = (b (b y (1:X)) x) :=
  (e12612 (s x (T (b y (1:X)) (x*y))) (b y (1:X)) (x*(K (x*y) (b y (1:X)))) (b (b y (1:X)) x) (e2709 x (b y (1:X)) (x*y)) (e14055 y x))
theorem e14057 [Identities X] [FlexibleAll X] (x y z : X) : (K x (T (b x (y*z)) y)) = (K x (b x (z*y))) :=
  (Eq.symm (e12439 (K x (b x (z*y))) (K x (b x (T (y*z) y))) (K x (T (b x (y*z)) y)) (Eq.symm (e10536 x x y z)) (e14047 x (y*z) y)))
theorem e14058 [Identities X] (x y z u : X) : (K x (T y (b (b z u) y))) = (K x (T y (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2628 y z u))) (e10046 x y (b z u))))
theorem e14059 [Identities X] (x y z u : X) : (K x (T y (b z (u*y)))) = (K x (T y (b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8352 y u z))) (e14058 x y u z))
theorem e14060 [Identities X] (x y z u : X) : (K x (T (b y z) (b u z))) = (K x (T (b y z) (b u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b y z) (b u j)))) (e3 y z))) (e14059 x (b y z) u y))
theorem e14061 [Identities X] (x y z : X) : (K x (T (b x y) (b z y))) = (K x (T (b x y) z)) :=
  (e12526 (K x (T (b x y) (b z y))) (K x (T (b x y) (b z x))) (K x (T (b x y) z)) (e14060 x x y z) (e3368 x (b x y) z))
theorem e14062 [Identities X] (x y z : X) : (K x (T (b x (y*z)) z)) = (K x (T (b x (y*z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b x (y*z)) j))) (e9 y z))) (e14061 x (y*z) y))
theorem e14063 [Identities X] [FlexibleAll X] (x y z : X) : (K x (T (b x (y*z)) z)) = (K x (b x (z*y))) :=
  (Eq.symm (e12439 (K x (b x (z*y))) (K x (T (b x (y*z)) y)) (K x (T (b x (y*z)) z)) (Eq.symm (e14057 x y z)) (e14062 x y z)))
theorem e14064 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b (b y x) z) u)) = (K x (T (b x (y*z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e252 y x z u))) (e13625 x (T (b (b y x) z) u) y)))
theorem e14065 [Identities X] [FlexibleAll X] (x y z : X) : (K x (T (b x (y*z)) z)) = (K x (s z (b y x))) :=
  (Eq.symm (e12526 (K x (s z (b y x))) (K x (T (b (b y x) z) z)) (K x (T (b x (y*z)) z)) (Eq.symm (e5183 x (b y x) z)) (e14064 x y z z)))
theorem e14066 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s y (b z x))) = (K x (b x (y*z))) :=
  (Eq.symm (e12526 (K x (b x (y*z))) (K x (T (b x (z*y)) y)) (K x (s y (b z x))) (Eq.symm (e14063 x z y)) (e14065 x z y)))
theorem e14067 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b x (y*(s x z)))) = (K x (s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e97 x z))) (e14066 x y (s x z))))
theorem e14068 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b x ((s x y)*z))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1016 y z x))) (e13624 x (b y z) y))
theorem e14069 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (T z (s x y)))) = (K x (b x (z*(s x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b x j))) (e23 (s x y) z))) (e14068 x y (T z (s x y)))))
theorem e14070 [Identities X] (x y z : X) : (T (T x (s y z)) (K (s y z) y)) = (T x (b z y)) :=
  (Eq.symm (e12439 (T x (b z y)) (T x (T (s y z) y)) (T (T x (s y z)) (K (s y z) y)) (Eq.symm (e6782 x y z)) (e2581 x (s y z) y)))
theorem e14071 [Identities X] (x y z u w : X) : (K x (b y (T z (s u w)))) = (K x (b y (T z (b w u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e14070 z u w))) (e10952 x y (T z (s u w)) (s u w) u)))
theorem e14072 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (T z (b y x)))) = (K x (b x (z*(s x y)))) :=
  (Eq.symm (e12526 (K x (b x (z*(s x y)))) (K x (b y (T z (s x y)))) (K x (b y (T z (b y x)))) (Eq.symm (e14069 x y z)) (e14071 x y z x y)))
theorem e14073 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (T z (b y x)))) = (K x (s z y)) :=
  (Eq.symm (e12439 (K x (s z y)) (K x (b x (z*(s x y)))) (K x (b y (T z (b y x)))) (Eq.symm (e14067 x z y)) (e14072 x y z)))
theorem e14074 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s (T y (b (b z (1:X)) x)) (T (b z (1:X)) ((T y (b (b z (1:X)) x))*z)))) = (K x (s y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e14056 (T y (b (b z (1:X)) x)) z)))) (e14073 x (b z (1:X)) y))
theorem e14075 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s (T y (z*x)) (T (b z (1:X)) ((T y (b (b z (1:X)) x))*z)))) = (K x (s y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j (T (b z (1:X)) ((T y (b (b z (1:X)) x))*z))))) (e14050 y z x))) (e14074 x y z))
theorem e14076 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s (T y (z*x)) (T (b z (1:X)) ((T y (z*x))*z)))) = (K x (s y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T y (z*x)) (T (b z (1:X)) (j*z))))) (e14050 y z x))) (e14075 x y z))
theorem e14077 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s (T y (z*x)) (T (b z (1:X)) (T (y*z) (z*x))))) = (K x (s y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T y (z*x)) j))) (Eq.symm (e14054 z y (z*x))))) (e14076 x y z))
theorem e14078 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s (T y (z*x)) (T (b z (1:X)) (y*z)))) = (K x (s y (b z (1:X)))) :=
  (e12526 (K x (s (T y (z*x)) (T (b z (1:X)) (y*z)))) (K x (s (T y (z*x)) (T (b z (1:X)) (T (y*z) (z*x))))) (K x (s y (b z (1:X)))) (Eq.symm (e13772 x (T y (z*x)) (b z (1:X)) (y*z) (z*x))) (e14077 x y z))
theorem e14079 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b (b y (K (y*x) z)) z)) = (K x (s z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14029 z (y*x) y))) (e14078 x z y))
theorem e14080 [Identities X] [FlexibleAll X] (x y z : X) : (K x (((K y (z*x))*z)*y)) = (K x (s y (b z (1:X)))) :=
  (e14016 x z (z*x) y y (K x (s y (b z (1:X)))) (e14079 x z y))
theorem e14081 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((y*(K z (x*y)))*z)) = (K x (s z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*z))) (e14015 z y x))) (e14080 x z y))
theorem e14082 [Identities X] [FlexibleAll X] (x y z : X) : (K x (y*(T z (x*y)))) = (K x (s z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2445 y z (x*y)))) (e14081 x y z))
theorem e14083 [Identities X] [FlexibleAll X] (x y z : X) : (K x (y*(T z (x*y)))) = (K x (z*y)) :=
  (Eq.symm (e12439 (K x (z*y)) (K x (s z (b y (1:X)))) (K x (y*(T z (x*y)))) (Eq.symm (e13370 x z y)) (e14082 x y z)))
theorem e14084 [Identities X] [FlexibleAll X] (x y z : X) : (T x (y*(T z (x*y)))) = (x*(K x (z*y))) :=
  (Eq.trans (e2349 x (y*(T z (x*y)))) (congrArg (fun j : X => (x*j)) (e14083 x y z)))
theorem e14085 [Identities X] [FlexibleAll X] (x y z : X) : (T x (y*(T z (x*y)))) = (T x (z*y)) :=
  (Eq.symm (e12439 (T x (z*y)) (x*(K x (z*y))) (T x (y*(T z (x*y)))) (e2349 x (z*y)) (e14084 x y z)))
theorem e14086 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x (y*(K z u))) (T (y*(T (T x (y*(K z u))) (K z u))) (K z u))) = (T y (x*(K z u))) :=
  (e12526 (b (T x (y*(K z u))) (T (y*(T (T x (y*(K z u))) (K z u))) (K z u))) (T y ((K z u)*(T x (y*(K z u))))) (T y (x*(K z u))) (e10279 (T x (y*(K z u))) y z u) (e14085 y (K z u) x))
theorem e14087 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x (y*(K z u))) (T (y*(T (T x (K z u)) (y*(K z u)))) (K z u))) = (T y (x*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (y*(K z u))) (T (y*j) (K z u)))) (e63 x (y*(K z u)) (K z u)))) (e14086 x y z u))
theorem e14088 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x (y*(K z u))) ((T x (K z u))*(T y (K z u)))) = (T y (x*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (y*(K z u))) j)) (e14014 y (T x (K z u)) z u))) (e14087 x y z u))
theorem e14089 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y z))*((K (u*(K y z)) x)*(T u (K y z)))) = (T u (x*(K y z))) :=
  (e14010 x (u*(K y z)) (K y z) (T u (K y z)) (T u (x*(K y z))) (e14088 x u y z))
theorem e14090 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y z))*(T ((K (u*(K y z)) x)*u) (K y z))) = (T u (x*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (Eq.symm (e14000 (u*(K y z)) x u y z)))) (e14089 x y z u))
theorem e14091 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y z))*(T (u*(K ((K y z)*u) x)) (K y z))) = (T u (x*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*(T j (K y z)))) (e4745 u (K y z) x))) (e14090 x y z u))
theorem e14092 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y z))*(b (K y z) (T (u*(K y z)) x))) = (T u (x*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (e13990 u (K y z) x))) (e14091 x y z u))
theorem e14093 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y z))*((K z y)*(T (u*(K y z)) x))) = (T u (x*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (e2524 y z (T (u*(K y z)) x)))) (e14092 x y z u))
theorem e14094 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (T y z))*(T (u*(K y x)) z)) = (T u (z*(K y x))) :=
  (e12526 ((K x (T y z))*(T (u*(K y x)) z)) ((K z (K y x))*((K x y)*(T (u*(K y x)) z))) (T u (z*(K y x))) (Eq.symm (e4562 z y x (T (u*(K y x)) z))) (e14093 z y x u))
theorem e14095 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(T (z*(K y (T x u))) u)) = (T z (u*(K y x))) :=
  (e12526 ((K x y)*(T (z*(K y (T x u))) u)) ((K x (T y u))*(T (z*(K y x)) u)) (T z (u*(K y x))) (Eq.symm (e13989 x y u z u)) (e14094 x y u z))
theorem e14096 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(K y (T z u))) u) = ((K y z)*(T x (u*(K y z)))) :=
  (Eq.symm (e2616 z y (T (x*(K y (T z u))) u) (T x (u*(K y z))) (e14095 z y x u)))
theorem e14097 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x y z) (z*(x*y))) = ((y*z)*(K z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*(x*y)))) (Eq.symm (e48 x y z)))) (e13822 (x*y) z (y*z)))
theorem e14098 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x y z) (z*(x*y))) = (y*(T z (x*y))) :=
  (Eq.symm (e12439 (y*(T z (x*y))) ((y*z)*(K z (x*y))) (b (R x y z) (z*(x*y))) (Eq.symm (e2442 y z (x*y))) (e14097 x y z)))
theorem e14099 [Identities X] [FlexibleAll X] (x y z : X) : (R x y z) = (s (z*(x*y)) (y*(T z (x*y)))) :=
  (Eq.symm (e12495 (R x y z) (z*(x*y)) (y*(T z (x*y))) (e14098 x y z)))
theorem e14100 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(y*(K z u))) (T (x*(K z (T u y))) y)) = (R y (K z u) x) :=
  (Eq.symm (Eq.trans (e14099 y (K z u) x) (congrArg (fun j : X => (s (x*(y*(K z u))) j)) (Eq.symm (e14096 x z u y)))))
theorem e14101 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (K y z) u) = (L x (K y z) u) :=
  (Eq.symm (e12526 (L x (K y z) u) (s (u*(x*(K y z))) (T (u*(K y (T z x))) x)) (R x (K y z) u) (Eq.symm (e13964 u x y z)) (e14100 u x y z)))
theorem e14102 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x (K y z) u)*((K y z)*u)) = ((x*(K y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K y z)*u))) (e14101 x y z u))) (e72 x (K y z) u))
theorem e14103 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(K y z))*u) = (w*((K y z)*u)) → (L x (K y z) u) = w :=
  fun h1 => (e18 (L x (K y z) u) ((K y z)*u) w (Eq.trans (e14102 x y z u) h1))
theorem e14104 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(K y z))*(K u w)) = (x*((K y z)*(K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (e13467 u w y z x))) (e12559 x (K y z) u w))
theorem e14105 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (K y z) (K u w)) = x :=
  (e14103 x y z (K u w) x (e14104 x y z u w))
theorem e14106 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y (K z u) w)) = (T x y) :=
  (e12526 (T x (L y (K z u) w)) (L (T x y) (K z u) (K w y)) (T x y) (Eq.symm (e13960 x y (K z u) w)) (e14105 (T x y) z u w y))
theorem e14107 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (y*(K z u)) w)) = (T x ((K u z)*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e5408 u z y w))) (e14106 x ((K u z)*(b y w)) z u y))
theorem e14108 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b (K y z) u) w)) = (T x ((K y z)*(b u w))) :=
  (e12526 (T x (b (b (K y z) u) w)) (T x (b (u*(K z y)) w)) (T x ((K y z)*(b u w))) (e13959 x y z u w) (e14107 x u z y w))
theorem e14109 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b y ((K z u)*w))) = (T x ((K z u)*(b y w))) :=
  (e12526 (T x (b y ((K z u)*w))) (T x (b (b (K z u) y) w)) (T x ((K z u)*(b y w))) (Eq.symm (e13953 x z u y w)) (e14108 x z u y w))
theorem e14110 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (T x (K y z)) ((K u w)*(b z y))) = (T x (s ((K u w)*y) z)) :=
  (Eq.symm (e12526 (T x (s ((K u w)*y) z)) (T (T x (K y z)) (b z ((K u w)*y))) (T (T x (K y z)) ((K u w)*(b z y))) (Eq.symm (e13951 x y z u w)) (e14109 (T x (K y z)) z u w y)))
theorem e14111 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (T x (K y z)) ((K u w)*(b z y))) = (T x (y*(b z (K u w)))) :=
  (Eq.symm (e12439 (T x (y*(b z (K u w)))) (T x (s ((K u w)*y) z)) (T (T x (K y z)) ((K u w)*(b z y))) (Eq.symm (e13948 x u w y z)) (e14110 x y z u w)))
theorem e14112 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (T x (K y z)) ((b z y)*(K u w))) = (T x (y*(b z (K u w)))) :=
  (e13403 (T x (K y z)) u w (b z y) (T x (y*(b z (K u w)))) (e14111 x y z u w))
theorem e14113 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((K y (T z u))*(s u w))) = (T x (u*(b w (K y z)))) :=
  (e12526 (T x ((K y (T z u))*(s u w))) (T (T x (K u w)) ((b w u)*(K y z))) (T x (u*(b w (K y z)))) (Eq.symm (e13921 x u w y z)) (e14112 x u w y z))
theorem e14114 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((s y z)*(K u w))) = (T x (y*(b z (K u w)))) :=
  (e12526 (T x ((s y z)*(K u w))) (T x ((K u (T w y))*(s y z))) (T x (y*(b z (K u w)))) (Eq.symm (e13881 x u w y (s y z))) (e14113 x u w y z))
theorem e14115 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (T x (y*(b z (K u w))))) = (K ((s y z)*(K u w)) x) :=
  (Eq.symm (Eq.trans (e3296 ((s y z)*(K u w)) x) (congrArg (fun j : X => (s x j)) (e14114 x y z u w))))
theorem e14116 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((s x y)*(K z u)) w) = (K (x*(b y (K z u))) w) :=
  (Eq.symm (e13868 w (x*(b y (K z u))) (K ((s x y)*(K z u)) w) (e14115 w x y z u)))
theorem e14117 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(s z u)) w) = (K (z*(b u (K x y))) w) :=
  (e13597 (s z u) x y w (K (z*(b u (K x y))) w) (e14116 z u x y w))
theorem e14118 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((x*y)*(b y (K z u))) w) = (K ((K z u)*x) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K z u)*j) w)) (e15 x y))) (e14117 z u (x*y) y w)))
theorem e14119 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (s (x*y) ((K z u)*y)) w) = (K ((K u z)*x) w) :=
  (e12526 (K (s (x*y) ((K z u)*y)) w) (K ((x*y)*(b y (K u z))) w) (K ((K u z)*x) w) (e13867 (x*y) z u y w) (e14118 x y u z w))
theorem e14120 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (K ((K x y)*z) (T u w)) w) = (K (s (z*v5) ((K y x)*v5)) u) :=
  (e12439 (T (K ((K x y)*z) (T u w)) w) (K ((K x y)*z) u) (K (s (z*v5) ((K y x)*v5)) u) (e2594 ((K x y)*z) u w) (e14119 z v5 y x u))
theorem e14121 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((K x (K y z))*(K ((K u w)*z) y)) x) = (K (s (z*v5) ((K w u)*v5)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e13473 x y z u w)))) (e14120 u w z y x v5))
theorem e14122 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (s (x*y) ((K z u)*y)) w) = ((K v5 (K w x))*(K ((K u z)*x) (T w v5))) :=
  (Eq.symm (e12526 ((K v5 (K w x))*(K ((K u z)*x) (T w v5))) (T ((K v5 (K w x))*(K ((K u z)*x) w)) v5) (K (s (x*y) ((K z u)*y)) w) (Eq.symm (e9399 v5 (K w x) ((K u z)*x) w)) (e14121 v5 w x u z y)))
theorem e14123 [Identities X] (x y z : X) : (K x (K y (z*y))) = (K y (K x z)) :=
  (e12439 (K x (K y (z*y))) (K x (K y z)) (K y (K x z)) (e3335 x y z) (e2620 y x z))
theorem e14124 [Identities X] (x y z : X) : (K x (K (y*x) z)) = (K x (K z y)) :=
  (e12526 (K x (K (y*x) z)) (K z (K x (y*x))) (K x (K z y)) (e2590 x (y*x) z) (e14123 z x y))
theorem e14125 [Identities X] (x y z u w : X) : (x*(K y (K z u))) = w → ((K z (K u y))*x) = w :=
  fun h1 => (e13339 x z u y w (Eq.trans (congrArg (fun j : X => (x*j)) (e2590 z u y)) h1))
theorem e14126 [Identities X] (x y z u w : X) : ((K x (K y z))*u) = w → ((K z (K y x))*w) = u :=
  fun h1 => (e13761 z x y u w (Eq.trans (congrArg (fun j : X => (j*u)) (Eq.symm (e2590 x y z))) h1))
theorem e14127 [Identities X] (x y z u w : X) : (x*(K y (K z u))) = w → ((K z (K u y))*w) = x :=
  fun h1 => (e14126 y u z x w (Eq.trans (e10994 y u z x) h1))
theorem e14128 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K x (s z ((K u w)*y)))) = (K x ((K w u)*(b y z))) :=
  (e14127 (K x ((K w u)*(b y z))) z x y (K x (s z ((K u w)*y))) (e13472 x w u y z))
theorem e14129 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K x (z*(b y (K u w))))) = (K x ((K u w)*(b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (e13371 x z w u y))) (e14128 x y z w u))
theorem e14130 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K x (z*(b y (K u w))))) = (K x ((b y z)*(K u w))) :=
  (Eq.symm (e12439 (K x ((b y z)*(K u w))) (K x ((K u w)*(b y z))) ((K x (K y z))*(K x (z*(b y (K u w))))) (Eq.symm (e13446 x u w (b y z))) (e14129 x y z u w)))
theorem e14131 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (K x ((b y z)*(K u w))) (K x (K y z))) = (K (z*(b y (K u w))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K x (K y z)))) (e14130 x y z u w))) (e2475 (K x (K y z)) x (z*(b y (K u w)))))
theorem e14132 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K ((b x y)*(K z u)) w)*(K w (K x y))) = (K (y*(b x (K z u))) w) :=
  (e13891 w ((b x y)*(K z u)) (K w (K x y)) (K (y*(b x (K z u))) w) (e14131 w x y z u))
theorem e14133 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K ((b x y)*(K z u)) w)*(K w (K x y))) = (K (s y ((K u z)*x)) w) :=
  (Eq.symm (e12439 (K (s y ((K u z)*x)) w) (K (y*(b x (K z u))) w) ((K ((b x y)*(K z u)) w)*(K w (K x y))) (e13867 y u z x w) (e14132 x y z u w)))
theorem e14134 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K ((b x y)*(K u w)) z)) = (K (s y ((K w u)*x)) z) :=
  (e14125 (K ((b x y)*(K u w)) z) z x y (K (s y ((K w u)*x)) z) (e14133 x y u w z))
theorem e14135 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K ((K u w)*(b x y)) z)) = (K (s y ((K w u)*x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (Eq.symm (e13853 u w (b x y) z)))) (e14134 x y z u w))
theorem e14136 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K (y*x) z))*(K ((K u w)*(T y x)) z)) = (K (s (y*x) ((K w u)*x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K (y*x) z))*(K ((K u w)*j) z))) (Eq.symm (e13 y x)))) (e14135 x (y*x) z u w))
theorem e14137 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K ((K u w)*(T z x)) y)) = (K (s (z*x) ((K w u)*x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K ((K u w)*(T z x)) y))) (e14124 x z y))) (e14136 x z y u w))
theorem e14138 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(T z u)) w) = (K ((K x y)*z) (T w u)) :=
  (Eq.symm (e12425 (K u (K w z)) (K ((K x y)*z) (T w u)) (K (s (z*u) ((K y x)*u)) w) (K ((K x y)*(T z u)) w) (Eq.symm (e14122 z u y x w u)) (e14137 u w z x y)))
theorem e14139 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(T ((K y x)*z) u)) w) = (K z (T w u)) :=
  (Eq.trans (e14138 x y ((K y x)*z) u w) (congrArg (fun j : X => (K j (T w u))) (e2615 x y z)))
theorem e14140 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(K ((K y z)*x) u)) w) = (K x (T w u)) :=
  (e12526 (K (x*(K ((K y z)*x) u)) w) (K ((K z y)*(T ((K y z)*x) u)) w) (K x (T w u)) (Eq.symm (e13859 z y x u w)) (e14139 z y x u w))
theorem e14141 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (z*(K u w)))) = v5 → (K x ((K u w)*(b y z))) = v5 :=
  fun h1 => (e13843 x (b y z) u w v5 (Eq.trans (Eq.symm (e13477 x y z u w)) h1))
theorem e14142 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (K (x*(K ((K y z)*x) u)) ((K w v5)*(b v6 v7))) = (K x (T (b v6 (v7*(K w v5))) u)) :=
  (e14141 (x*(K ((K y z)*x) u)) v6 v7 w v5 (K x (T (b v6 (v7*(K w v5))) u)) (e14140 x y z u (b v6 (v7*(K w v5)))))
theorem e14143 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T (b y (z*(K u w))) v5)) = (K x (T ((K u w)*(b y z)) v5)) :=
  (Eq.symm (e12526 (K x (T ((K u w)*(b y z)) v5)) (K (x*(K ((K (1:X) (1:X))*x) v5)) ((K u w)*(b y z))) (K x (T (b y (z*(K u w))) v5)) (Eq.symm (e14140 x (1:X) (1:X) v5 ((K u w)*(b y z)))) (e14142 x (1:X) (1:X) v5 u w y z)))
theorem e14144 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T ((s (K y z) u)*w) v5)) = (K x (T ((K y z)*(b u w)) v5)) :=
  (e12526 (K x (T ((s (K y z) u)*w) v5)) (K x (T (b u (w*(K y z))) v5)) (K x (T ((K y z)*(b u w)) v5)) (Eq.symm (e13850 x u w y z v5)) (e14143 x u w y z v5))
theorem e14145 [Identities X] (x y z : X) : ((K x y)*(s (K y x) z)) = (s (1:X) z) :=
  (e2616 y x (s (1:X) z) (s (K y x) z) (e12200 y x z))
theorem e14146 [Identities X] (x y z : X) : (T (s (K x y) z) (K y x)) = ((s (1:X) z)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y x))) (e12200 x y z))) (e7696 x y (s (1:X) z)))
theorem e14147 [Identities X] (x y z u : X) : (K x (y*(b (T (T y z) z) u))) = (K x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8598 z y u))) (e13389 x z y u))
theorem e14148 [Identities X] (x y z u : X) : (K x ((T (T y z) z)*u)) = (K x (y*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e9 (T (T y z) z) u))) (e14147 x y z ((T (T y z) z)*u))))
theorem e14149 [Identities X] (x y z u : X) : (K x ((T (b y z) y)*u)) = (K x ((s z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((T j y)*u))) (e43 z y))) (e14148 x (s z y) y u))
theorem e14150 [Identities X] [FlexibleAll X] (x y : X) : (b (T (b x (1:X)) y) (1:X)) = (T x y) :=
  (e12731 (T x y) (T (b x (1:X)) y) (Eq.symm (e13229 x y)))
theorem e14151 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((b y (1:X))*z)) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12530 y z))) (e9072 x (b y z) y))
theorem e14152 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (T (b y (1:X)) z) u)) = (K x ((T y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e14150 y z))) (e14151 x (T (b y (1:X)) z) u)))
theorem e14153 [Identities X] (x y z u w : X) : (K x (T y (z*(T u w)))) = (K x (T y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e2442 z u w))) (e10960 x y (z*u) u w))
theorem e14154 [Identities X] (x y z u w : X) : (K x (T y (b z u))) = w → (K x (T y (u*z))) = w :=
  fun h1 => (e13994 x y z u w (Eq.trans (Eq.symm (e10776 x y z u)) h1))
theorem e14155 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((b y (1:X))*z)) = (T x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e12530 y z))) (e13923 x (b y z) y))
theorem e14156 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((T (b y (1:X)) z)*u)) = (T x (b (T y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*u))) (Eq.symm (e13229 y z)))) (e14155 x (T y z) u))
theorem e14157 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((b y (1:X))*z)) = (x*(K x (b y z))) :=
  (Eq.trans (e2349 x ((b y (1:X))*z)) (congrArg (fun j : X => (x*j)) (e14151 x y z)))
theorem e14158 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((b y (1:X))*z)) = u → (T x (b y z)) = u :=
  fun h1 => (e12992 x (b y z) u (Eq.trans (Eq.symm (e14157 x y z)) h1))
theorem e14159 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s (b y (1:X)) z)) = u → (T x (b y (b z (1:X)))) = u :=
  fun h1 => (e14158 x y (b z (1:X)) u (Eq.trans (e13924 x (b y (1:X)) z) h1))
theorem e14160 [Identities X] [FlexibleAll X] (x y z : X) : (T x (s (b y (1:X)) z)) = (T x (b y (b z (1:X)))) :=
  (Eq.symm (e12526 (T x (b y (b z (1:X)))) (T x ((b y (1:X))*(b z (1:X)))) (T x (s (b y (1:X)) z)) (Eq.symm (e14155 x y (b z (1:X)))) (e13924 x (b y (1:X)) z)))
theorem e14161 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s (b y (1:X)) (T z u))) = (T x (b y (T (b z (1:X)) u))) :=
  (Eq.trans (e14160 x y (T z u)) (congrArg (fun j : X => (T x (b y j))) (Eq.symm (e13229 z u))))
theorem e14162 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b y (T (b z (1:X)) u))) = (T x (b y (b (T z u) (1:X)))) :=
  (Eq.symm (e14159 x y (T z u) (T x (b y (T (b z (1:X)) u))) (e14161 x y z u)))
theorem e14163 [Identities X] (x y z u w : X) : (K x (b y (T z (T u w)))) = (K x (b y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e2581 z u w))) (e10952 x y (T z u) u w))
theorem e14164 [Identities X] (x y z u : X) : (K x (T (s y z) (b u z))) = (K x (b (T z u) (T y u))) :=
  (e12526 (K x (T (s y z) (b u z))) (K x (b (T z u) (T y (T u z)))) (K x (b (T z u) (T y u))) (Eq.symm (e10768 x z u y)) (e14163 x (T z u) y u z))
theorem e14165 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (s y (b (T z u) (1:X))) (b w (T (b z (1:X)) u)))) = (K x (b (T (b (T z u) (1:X)) w) (T y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e14162 (s y (b (T z u) (1:X))) w z u)))) (e14164 x y (b (T z u) (1:X)) w))
theorem e14166 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (s y (b (T z u) (1:X))) ((T (b z (1:X)) u)*w))) = (K x (b (T (b (T z u) (1:X)) w) (T y w))) :=
  (e14154 x (s y (b (T z u) (1:X))) w (T (b z (1:X)) u) (K x (b (T (b (T z u) (1:X)) w) (T y w))) (e14165 x y z u w))
theorem e14167 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (s y (b (T z u) (1:X))) (b (T z u) w))) = (K x (b (T (b (T z u) (1:X)) w) (T y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14156 (s y (b (T z u) (1:X))) z u w))) (e14166 x y z u w))
theorem e14168 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (s y (b (T z u) (1:X))) (w*(T z u)))) = (K x (b (T (b (T z u) (1:X)) w) (T y w))) :=
  (e14154 x (s y (b (T z u) (1:X))) (T z u) w (K x (b (T (b (T z u) (1:X)) w) (T y w))) (e14167 x y z u w))
theorem e14169 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (s y (b (T z u) (1:X))) (w*z))) = (K x (b (T (b (T z u) (1:X)) w) (T y w))) :=
  (e12526 (K x (T (s y (b (T z u) (1:X))) (w*z))) (K x (T (s y (b (T z u) (1:X))) (w*(T z u)))) (K x (b (T (b (T z u) (1:X)) w) (T y w))) (Eq.symm (e14153 x (s y (b (T z u) (1:X))) w z u)) (e14168 x y z u w))
theorem e14170 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (y*(T z u)) (w*z))) = (K x (b (T (b (T z u) (1:X)) w) (T y w))) :=
  (e12526 (K x (T (y*(T z u)) (w*z))) (K x (T (s y (b (T z u) (1:X))) (w*z))) (K x (b (T (b (T z u) (1:X)) w) (T y w))) (Eq.symm (e13440 x y (T z u) (w*z))) (e14169 x y z u w))
theorem e14171 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*z) (u*y))) = (K x (b (T (b (T y z) (1:X)) u) (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (u*y)))) (e23 z y))) (e14170 x z y z u))
theorem e14172 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*z) (u*y))) = (K x ((T (T y z) u)*(T z u))) :=
  (Eq.symm (e12439 (K x ((T (T y z) u)*(T z u))) (K x (b (T (b (T y z) (1:X)) u) (T z u))) (K x (T (y*z) (u*y))) (Eq.symm (e14152 x (T y z) u (T z u))) (e14171 x y z u)))
theorem e14173 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y z)*z)) = u → (K x (z*y)) = u :=
  fun h1 => (e13445 x y z u (Eq.trans (congrArg (fun j : X => (K x j)) (e12921 y z)) h1))
theorem e14174 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((T (T y z) u)*z)) = w → (K x (z*(T y u))) = w :=
  fun h1 => (e14173 x (T y u) z w (Eq.trans (congrArg (fun j : X => (K x (j*z))) (e63 y u z)) h1))
theorem e14175 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*w)) = (K x ((K z u)*(y*w))) :=
  (e12526 (K x ((y*(K z u))*w)) (K x (((K z u)*y)*w)) (K x ((K z u)*(y*w))) (Eq.symm (e13804 x z u y w)) (e13842 x z u y w))
theorem e14176 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*w)) = (K x (y*(w*(K z u)))) :=
  (Eq.symm (e12439 (K x (y*(w*(K z u)))) (K x ((K z u)*(y*w))) (K x ((y*(K z u))*w)) (Eq.symm (e13845 x z u y w)) (e14175 x y z u w)))
theorem e14177 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*z)*(u*(K z w)))) = (K x ((y*(T z w))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e2442 y z w))) (e14176 x (y*z) z w u)))
theorem e14178 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(T z (K u w)))*v5)) = (K x ((y*z)*v5)) :=
  (Eq.symm (e13827 x (y*z) v5 z u w (K x ((y*(T z (K u w)))*v5)) (e14177 x y z v5 (K u w))))
theorem e14179 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(T z (T u w)))*v5)) = (K x ((y*(T z u))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*j)*v5))) (e2581 z u w))) (e14178 x y (T z u) u w v5))
theorem e14180 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (((K y (T z (T u w)))*(T y u))*v5)) = (K x ((T (T y (T u w)) z)*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*v5))) (e2564 y z (T u w)))) (e14179 x (K y (T z (T u w))) y u w v5)))
theorem e14181 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T (T y (T z u)) w)*v5)) = (K x (((K y (T w z))*(T y z))*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((j*(T y z))*v5))) (e11255 y w z u))) (e14180 x y w z u v5)))
theorem e14182 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T (T y (T z u)) w)*v5)) = (K x ((T (T y z) w)*v5)) :=
  (Eq.trans (e14181 x y z u w v5) (congrArg (fun j : X => (K x (j*v5))) (e2564 y w z)))
theorem e14183 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((T (T y z) u)*(T z w))) = (K x ((T z w)*(T y u))) :=
  (Eq.symm (e14174 x y (T z w) u (K x ((T (T y z) u)*(T z w))) (e14182 x y z w u (T z w))))
theorem e14184 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*z) (u*y))) = (K x ((T z u)*(T y u))) :=
  (e12526 (K x (T (y*z) (u*y))) (K x ((T (T y z) u)*(T z u))) (K x ((T z u)*(T y u))) (e14172 x y z u) (e14183 x y z u u))
theorem e14185 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(b z u)) (z*y))) = (K x ((s u z)*(T y z))) :=
  (Eq.symm (e12439 (K x ((s u z)*(T y z))) (K x ((T (b z u) z)*(T y z))) (K x (T (y*(b z u)) (z*y))) (Eq.symm (e14149 x z u (T y z))) (e14184 x y (b z u) z)))
theorem e14186 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((s (K y z) u)*(b (K z y) w)) ((K z y)*(s (K y z) u)))) = (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) :=
  (Eq.trans (e14185 x (s (K y z) u) (K z y) w) (congrArg (fun j : X => (K x ((s w (K z y))*j))) (e14146 y z u)))
theorem e14187 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((s (K y z) u)*((K y z)*w)) ((K z y)*(s (K y z) u)))) = (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T ((s (K y z) u)*j) ((K z y)*(s (K y z) u))))) (e2524 z y w))) (e14186 x y z u w))
theorem e14188 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((s (K y z) u)*((K y z)*w)) (s (1:X) u))) = (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T ((s (K y z) u)*((K y z)*w)) j))) (e14145 z y u))) (e14187 x y z u w))
theorem e14189 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((s (K y z) u)*((K y z)*w)) u)) = (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) :=
  (e12526 (K x (T ((s (K y z) u)*((K y z)*w)) u)) (K x (T ((s (K y z) u)*((K y z)*w)) (s (1:X) u))) (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) (Eq.symm (e11018 x ((s (K y z) u)*((K y z)*w)) u)) (e14188 x y z u w))
theorem e14190 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((K y z)*(b u ((K y z)*w))) u)) = (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) :=
  (e12526 (K x (T ((K y z)*(b u ((K y z)*w))) u)) (K x (T ((s (K y z) u)*((K y z)*w)) u)) (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) (Eq.symm (e14144 x y z u ((K y z)*w) u)) (e14189 x y z u w))
theorem e14191 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((K y z)*((K y z)*(b u w))) u)) = (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) :=
  (e13838 x (K y z) u y z w u (K x ((s w (K z y))*((s (1:X) u)*(K y z)))) (e14190 x y z u w))
theorem e14192 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (y*(b (T (T y z) z) (b u w))) u)) = (K x ((s w (K y z))*((s (1:X) u)*(K z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j u))) (e8598 z y (b u w)))) (e14191 x z y u w))
theorem e14193 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (T x (y*(b z (K u w))))) = (K x ((s y z)*(K u w))) :=
  (Eq.symm (Eq.trans (e2348 x ((s y z)*(K u w))) (congrArg (fun j : X => (b x j)) (e14114 x y z u w))))
theorem e14194 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s y z)*(K u w))) = (K x (y*(b z (K u w)))) :=
  (Eq.symm (e12625 x (y*(b z (K u w))) (K x ((s y z)*(K u w))) (e14193 x y z u w)))
theorem e14195 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b z (K u w)))) = v5 → (K x ((K u w)*(s y z))) = v5 :=
  fun h1 => (e13843 x (s y z) u w v5 (Eq.trans (e14194 x y z u w) h1))
theorem e14196 [Identities X] (x y z u : X) : (b (x*y) (x*(y*(K z u)))) = (K z (L u y x)) :=
  (e12526 (b (x*y) (x*(y*(K z u)))) (L (K z u) y x) (K z (L u y x)) (Eq.symm (e30 (K z u) y x)) (e3793 z u y x))
theorem e14197 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(y*z)) (x*y)) = (K (L z y x) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (x*y))) (Eq.symm (e30 z y x)))) (e12584 (x*y) (x*(y*z)))))
theorem e14198 [Identities X] (x y z u w : X) : (K (L x y z) u) = w → (K x (L u y z)) = w :=
  fun h1 => (e13452 x u y z w (Eq.trans (e13558 x u y z) h1))
theorem e14199 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(y*z)) (x*y)) = u → (K z (L (x*y) y x)) = u :=
  fun h1 => (e14198 z y x (x*y) u (Eq.trans (Eq.symm (e14197 x y z)) h1))
theorem e14200 [Identities X] (x y z : X) : (b x ((L y z x)*(x*z))) = ((z*y)*(K y (x*z))) :=
  (e12439 (b x ((L y z x)*(x*z))) (z*(T y (x*z))) ((z*y)*(K y (x*z))) (e2649 x y z) (e2442 z y (x*z)))
theorem e14201 [Identities X] (x y z u : X) : (b x ((L y z x)*(x*z))) = ((z*y)*u) → (K y (x*z)) = u :=
  fun h1 => (e24 (z*y) (K y (x*z)) u (Eq.trans (Eq.symm (e14200 x y z)) h1))
theorem e14202 [FlexibleAll X] (x y z : X) : (T (x*(y*z)) (x*y)) = ((L z y x)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*y))) (e37 x y z))) (e12464 (x*y) (L z y x)))
theorem e14203 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((L y z x)*(x*z))) = ((z*y)*(K (x*(z*y)) (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e14202 x z y))) (e12537 x (z*y) (x*z)))
theorem e14204 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(y*z)) (x*y)) = (K z (x*y)) :=
  (Eq.symm (e14201 x z y (K (x*(y*z)) (x*y)) (e14203 x z y)))
theorem e14205 [Identities X] [FlexibleAll X] (x y z : X) : (K x (L (y*z) z y)) = (K x (y*z)) :=
  (e14199 y z x (K x (y*z)) (e14204 y z x))
theorem e14206 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (x*(y*(K z (x*y))))) = (K z (x*y)) :=
  (e12526 (b (x*y) (x*(y*(K z (x*y))))) (K z (L (x*y) y x)) (K z (x*y)) (e14196 x y z (x*y)) (e14205 z x y))
theorem e14207 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(y*z)) x) = (y*(z*(K x (y*z)))) :=
  (e13252 (y*z) (s (x*(y*z)) x) (K x (y*z)) (y*(z*(K x (y*z)))) (Eq.symm (e3709 x (y*z))) (e14206 y z x))
theorem e14208 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(z*(K u (y*z))))) = (K x (T (y*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14207 u y z))) (e8303 x u (y*z)))
theorem e14209 [Identities X] (x y z u w v5 : X) : (K x (y*(T z (K u w)))) = v5 → (K x (y*z)) = v5 :=
  fun h1 => (e13825 x (b (s y (y*z)) (1:X)) u w (y*z) v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e6407 y z (K u w))) h1))
theorem e14210 [Identities X] (x y z u w v5 : X) : (K x (y*((K z u)*w))) = v5 → (K x (y*(w*(K z u)))) = v5 :=
  fun h1 => (e14209 x y (w*(K z u)) u z v5 (Eq.trans (congrArg (fun j : X => (K x (y*j))) (e3616 w z u)) h1))
theorem e14211 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(b z (u*(K w v5))))) = v6 → (K x (y*((b z u)*(K w v5)))) = v6 :=
  fun h1 => (e14210 x y w v5 (b z u) v6 (Eq.trans (Eq.symm (e13835 x y z u w v5)) h1))
theorem e14212 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(K u (K w v5))))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4874 y z u w v5))) (e10956 x (y*z) u w (L v5 z y)))
theorem e14213 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b z ((K u w)*v5)))) = (K x (y*(b z (v5*(K u w))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13823 z (K u w) v5))) (e14212 x y (b z ((K u w)*v5)) v5 u w)))
theorem e14214 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (z*(K u w)))) = v5 → (K x (b y ((K u w)*z))) = v5 :=
  fun h1 => (e13826 x (b y ((K u w)*z)) z u w v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e13823 y (K u w) z)) h1))
theorem e14215 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y ((K z u)*w))) = (K x ((b y w)*(K z u))) :=
  (e14214 x y w z u (K x ((b y w)*(K z u))) (e13477 x y w z u))
theorem e14216 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y ((K z u)*w))) = (K x ((K z u)*(b y w))) :=
  (Eq.symm (e12439 (K x ((K z u)*(b y w))) (K x ((b y w)*(K z u))) (K x (b y ((K z u)*w))) (e13446 x z u (b y w)) (e14215 x y z u w)))
theorem e14217 [Identities X] (x y z u w : X) : (K x ((K y z)*u)) = w → (K x (u*(K y z))) = w :=
  fun h1 => (e13993 x (u*(K y z)) z y w (Eq.trans (congrArg (fun j : X => (K x j)) (e3616 u y z)) h1))
theorem e14218 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y ((K z u)*w))) = v5 → (K x ((b y w)*(K z u))) = v5 :=
  fun h1 => (e14217 x z u (b y w) v5 (Eq.trans (Eq.symm (e14216 x y z u w)) h1))
theorem e14219 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (x*y) z) (K x y)) = ((b (y*x) z)*(K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (e12909 x y z))) (e2687 x y (b (x*y) z))))
theorem e14220 [Identities X] [FlexibleAll X] (x y z u : X) : ((b ((K x y)*z) u)*(K (K x y) z)) = (b (z*(K x y)) u) :=
  (e12526 ((b ((K x y)*z) u)*(K (K x y) z)) (T (b (z*(K x y)) u) (K z (K x y))) (b (z*(K x y)) u) (Eq.symm (e14219 z (K x y) u)) (e10810 (b (z*(K x y)) u) z x y))
theorem e14221 [Identities X] [FlexibleAll X] (x y z u : X) : ((b ((K x y)*z) u)*(K x (K y z))) = (b (z*(K x y)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b ((K x y)*z) u)*j)) (e2589 x y z))) (e14220 x y z u))
theorem e14222 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (y*(K z u)) w)) = v5 → (K x (b ((K z u)*y) w)) = v5 :=
  fun h1 => (e13826 x (b ((K z u)*y) w) z u y v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e14221 z u y w)) h1))
theorem e14223 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((K y z)*u) w)) = (K x ((K z y)*(b u w))) :=
  (e14222 x u y z w (K x ((K z y)*(b u w))) (e13468 x u y z w))
theorem e14224 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((b ((K y z)*u) w)*(K v5 v6))) = (K x ((K z y)*(b u ((K v5 v6)*w)))) :=
  (e14218 x ((K y z)*u) v5 v6 w (K x ((K z y)*(b u ((K v5 v6)*w)))) (e14223 x y z u ((K v5 v6)*w)))
theorem e14225 [Identities X] (x y z u : X) : (K x (T y z)) = u → (K x (y*(K z y))) = u :=
  fun h1 => (e13595 x (y*(K z y)) z u (Eq.trans (congrArg (fun j : X => (K x (T j z))) (e2592 y z)) h1))
theorem e14226 [Identities X] (x y z u w : X) : (K x (T (b ((K y z)*u) w) u)) = (K x (s w ((K y z)*u))) :=
  (Eq.symm (e13741 x ((K y z)*u) w (K x (T (b ((K y z)*u) w) u)) (e13995 x (b ((K y z)*u) w) y z u)))
theorem e14227 [Identities X] (x y z u w : X) : (K x ((b ((K y z)*u) w)*(K u (b ((K y z)*u) w)))) = (K x (s w ((K y z)*u))) :=
  (e14225 x (b ((K y z)*u) w) u (K x (s w ((K y z)*u))) (e14226 x y z u w))
theorem e14228 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b ((K y z)*u) w)*(K u ((K z y)*(b u w))))) = (K x (s w ((K y z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((b ((K y z)*u) w)*j))) (e14223 u y z u w))) (e14227 x y z u w))
theorem e14229 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(b u ((K u ((K y z)*(b u w)))*w)))) = (K x (s w ((K z y)*u))) :=
  (e12526 (K x ((K y z)*(b u ((K u ((K y z)*(b u w)))*w)))) (K x ((b ((K z y)*u) w)*(K u ((K y z)*(b u w))))) (K x (s w ((K z y)*u))) (Eq.symm (e14224 x z y u w u ((K y z)*(b u w)))) (e14228 x z y u w))
theorem e14230 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(b u (w*(K u ((K y z)*(b u w))))))) = (K x (s w ((K z y)*u))) :=
  (e12526 (K x ((K y z)*(b u (w*(K u ((K y z)*(b u w))))))) (K x ((K y z)*(b u ((K u ((K y z)*(b u w)))*w)))) (K x (s w ((K z y)*u))) (Eq.symm (e14213 x (K y z) u u ((K y z)*(b u w)) w)) (e14229 x y z u w))
theorem e14231 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*((b u w)*(K u ((K y z)*(b u w)))))) = (K x (s w ((K z y)*u))) :=
  (e14211 x (K y z) u w u ((K y z)*(b u w)) (K x (s w ((K z y)*u))) (e14230 x y z u w))
theorem e14232 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((K y z)*(b u w)) u)) = (K x (s w ((K z y)*u))) :=
  (e12526 (K x (T ((K y z)*(b u w)) u)) (K x ((K y z)*((b u w)*(K u ((K y z)*(b u w)))))) (K x (s w ((K z y)*u))) (Eq.symm (e14208 x (K y z) (b u w) u)) (e14231 x y z u w))
theorem e14233 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((K y z)*(b u w)) u)) = (K x (w*(b u (K y z)))) :=
  (Eq.symm (e12439 (K x (w*(b u (K y z)))) (K x (s w ((K z y)*u))) (K x (T ((K y z)*(b u w)) u)) (Eq.symm (e13371 x w z y u)) (e14232 x y z u w)))
theorem e14234 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*z)*(b y (K u w)))) = (K x (T ((K u w)*z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T ((K u w)*j) y))) (e9 y z))) (e14233 x u w y (y*z))))
theorem e14235 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(s (u*w) u))) = (K x (T ((K y z)*w) u)) :=
  (e14195 x (u*w) u y z (K x (T ((K y z)*w) u)) (e14234 x u w y z))
theorem e14236 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(u*(s w u)))) = (K x (T ((K y z)*w) u)) :=
  (e12526 (K x ((K y z)*(u*(s w u)))) (K x ((K y z)*(s (u*w) u))) (K x (T ((K y z)*w) u)) (Eq.symm (e13721 x (K y z) u w)) (e14235 x y z u w))
theorem e14237 [Identities X] (x y z u : X) : ((x*(y*z))*(K (b (b (x*(y*z)) (x*y)) (1:X)) u)) = ((x*y)*(T (L z y x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(T j u))) (Eq.symm (e30 z y x)))) (e2361 (x*y) (x*(y*z)) u)))
theorem e14238 [Identities X] (x y z u : X) : ((x*(y*z))*(K (b (b (x*(y*z)) (x*y)) (1:X)) u)) = (x*(y*(T z u))) :=
  (Eq.symm (e12439 (x*(y*(T z u))) ((x*y)*(T (L z y x) u)) ((x*(y*z))*(K (b (b (x*(y*z)) (x*y)) (1:X)) u)) (Eq.symm (e153 x y z u)) (e14237 x y z u)))
theorem e14239 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(T u (K w v5))))) = (K x (y*(z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14238 y z u (K w v5)))) (e10956 x (y*(z*u)) (b (b (y*(z*u)) (y*z)) (1:X)) w v5))
theorem e14240 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(T u (T w v5))))) = (K x (y*(z*(T u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e2581 u w v5))) (e14239 x y z (T u w) w v5))
theorem e14241 [Identities X] (x y z u w v5 : X) : (K x ((K y (T z u))*w)) = v5 → (K x ((K y z)*w)) = v5 :=
  fun h1 => (e13825 x u z y ((K y z)*w) v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e4562 u z y w)) h1))
theorem e14242 [Identities X] (x y z u w v5 : X) : (K x (y*((K (T z u) w)*(v5*(T z u))))) = (K x (y*((T (T z u) w)*(T v5 z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e2759 (T z u) w v5)))) (e14240 x y (T (T z u) w) v5 z u))
theorem e14243 [Identities X] (x y z u w v5 : X) : (K x (y*((K z (T u w))*(v5*(T z w))))) = (K x (y*((T (T z w) u)*(T v5 z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*(v5*(T z w)))))) (e2562 z w u))) (e14242 x y z w u v5))
theorem e14244 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(u*w))) = (K x (u*((K y z)*w))) :=
  (Eq.symm (e12439 (K x (u*((K y z)*w))) (K x (u*(w*(K y z)))) (K x ((K y z)*(u*w))) (e13829 x u y z w) (e13845 x y z u w)))
theorem e14245 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y (T z u))*(w*(v5*(T y u))))) = (K x (w*((T (T y u) z)*(T v5 y)))) :=
  (Eq.symm (e12439 (K x (w*((T (T y u) z)*(T v5 y)))) (K x (w*((K y (T z u))*(v5*(T y u))))) (K x ((K y (T z u))*(w*(v5*(T y u))))) (Eq.symm (e14243 x w y z u v5)) (e14244 x y (T z u) w (v5*(T y u)))))
theorem e14246 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(u*(w*(T y v5))))) = (K x (u*((T (T y v5) z)*(T w y)))) :=
  (e14241 x y z v5 (u*(w*(T y v5))) (K x (u*((T (T y v5) z)*(T w y)))) (e14245 x y z v5 u w))
theorem e14247 [Identities X] (x y z u w v5 : X) : (K x (y*((K z u)*(w*z)))) = v5 → (K x (y*(w*(T z u)))) = v5 :=
  fun h1 => (e14209 x y (w*(T z u)) u z v5 (Eq.trans (congrArg (fun j : X => (K x (y*j))) (e13854 w z u)) h1))
theorem e14248 [Identities X] (x y z u w v5 v6 : X) : (K x (y*((T (T z u) w)*(T v5 z)))) = v6 → (K x (y*(v5*(T (T z u) w)))) = v6 :=
  fun h1 => (e14247 x y (T z u) w v5 v6 (Eq.trans (e14242 x y z u w v5) h1))
theorem e14249 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y z)*(u*(w*(T y v5))))) = v6 → (K x (u*(w*(T (T y v5) z)))) = v6 :=
  fun h1 => (e14248 x u y v5 z w v6 (Eq.trans (Eq.symm (e14246 x y z u w v5)) h1))
theorem e14250 [Identities X] (x y z : X) : (((K x (K y z))*(T (K y z) x))*y) = (T y z) :=
  (Eq.symm (Eq.trans (e2563 y z) (congrArg (fun j : X => (j*y)) (Eq.symm (e2466 x (K y z))))))
theorem e14251 [Identities X] (x y z : X) : (((K x (K y z))*(K y (T z x)))*y) = (T y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (K y z))*j)*y)) (Eq.symm (e2558 y z x)))) (e14250 x y z))
theorem e14252 [Identities X] (x y z : X) : ((K x (K y z))*(T y (T z x))) = (T y z) :=
  (Eq.symm (e12526 (T y z) (((K x (K y z))*(K y (T z x)))*y) ((K x (K y z))*(T y (T z x))) (Eq.symm (e14251 x y z)) (e2445 (K x (K y z)) y (T z x))))
theorem e14253 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(b ((K z (K u w))*v5) v6))) = (K x (y*(b v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e13347 z u w v5 v6)))) (e14212 x y (b v5 v6) z u w))
theorem e14254 [Identities X] (x y z u w v5 : X) : (K x (y*(b (T z (T u w)) v5))) = (K x (y*(b (T z u) v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b j v5)))) (e14252 w z u))) (e14253 x y w z u (T z (T u w)) v5)))
theorem e14255 [Identities X] (x y z : X) : (K x (T (T y x) z)) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e63 y z x))) (e2801 x (T y z)))
theorem e14256 [Identities X] (x y z u : X) : ((K x (T y z))*(b (T y x) u)) = (b (T (T y x) (T x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T y x) u))) (e14255 x y z))) (e8214 x (T y x) z u))
theorem e14257 [Identities X] (x y z u : X) : ((K x y)*((T (K x y) z)*(b y u))) = ((T (K x y) z)*(b (T y x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K x y) z)*j)) (e2842 x y u))) (e156 (K x y) z (b y u))))
theorem e14258 [Identities X] (x y z u : X) : ((K x y)*((T (K x y) z)*(b y u))) = ((K x (T y z))*(b (T y x) u)) :=
  (Eq.trans (e14257 x y z u) (congrArg (fun j : X => (j*(b (T y x) u))) (Eq.symm (e2558 x y z))))
theorem e14259 [Identities X] (x y z u : X) : ((K x y)*((T (K x y) z)*(b y u))) = (b (T (T y x) (T x z)) u) :=
  (Eq.symm (e12439 (b (T (T y x) (T x z)) u) ((K x (T y z))*(b (T y x) u)) ((K x y)*((T (K x y) z)*(b y u))) (Eq.symm (e14256 x y z u)) (e14258 x y z u)))
theorem e14260 [Identities X] (x y z u : X) : ((K x y)*((K x (T y z))*(b y u))) = (b (T (T y x) (T x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(j*(b y u)))) (Eq.symm (e2558 x y z)))) (e14259 x y z u))
theorem e14261 [Identities X] (x y z u : X) : ((K x y)*(b (T y (T x z)) u)) = (b (T (T y x) (T x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e8214 x y z u))) (e14260 x y z u))
theorem e14262 [Identities X] (x y z u : X) : (b x ((K y (T x z))*u)) = (b (T x (T y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*u))) (e2562 y z x))) (e4992 x (T y z) u))
theorem e14263 [Identities X] (x y z u w : X) : (b (T x y) ((K z (T x u))*w)) = ((K y x)*(b (T x (T z u)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y x)*j)) (e14262 x z u w))) (e2842 y x ((K z (T x u))*w))))
theorem e14264 [Identities X] (x y z u : X) : (x*(b (T x y) ((T (K y x) z)*u))) = ((T (K y x) z)*((K y x)*u)) :=
  (Eq.symm (e12439 ((T (K y x) z)*((K y x)*u)) ((K y x)*((T (K y x) z)*u)) (x*(b (T x y) ((T (K y x) z)*u))) (e156 (K y x) z u) (e2523 x y ((T (K y x) z)*u))))
theorem e14265 [Identities X] (x y z u : X) : (x*(b (T x y) ((K y (T x z))*u))) = ((T (K y x) z)*((K y x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (T x y) (j*u)))) (Eq.symm (e2558 y x z)))) (e14264 x y z u))
theorem e14266 [Identities X] (x y z u : X) : (x*((K y x)*(b (T x (T y z)) u))) = ((T (K y x) z)*((K y x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e14263 x y y z u))) (e14265 x y z u))
theorem e14267 [Identities X] (x y z u : X) : ((T (K x y) z)*((K x y)*u)) = (y*(b (T (T y x) (T x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e14261 x y z u))) (e14266 y x z u)))
theorem e14268 [Identities X] (x y z u : X) : ((K x y)*((T (K x y) z)*u)) = (y*(b (T (T y x) (T x z)) u)) :=
  (e12526 ((K x y)*((T (K x y) z)*u)) ((T (K x y) z)*((K x y)*u)) (y*(b (T (T y x) (T x z)) u)) (Eq.symm (e156 (K x y) z u)) (e14267 x y z u))
theorem e14269 [Identities X] (x y z u : X) : (b (x*(y*z)) ((x*y)*(T (L z y x) u))) = (K (b (x*y) (x*(y*z))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) ((x*y)*(T j u)))) (Eq.symm (e30 z y x)))) (e2503 (x*(y*z)) (x*y) u))
theorem e14270 [Identities X] (x y z u : X) : (b (x*(y*z)) (x*(y*(T z u)))) = (K (b (x*y) (x*(y*z))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) j)) (e153 x y z u))) (e14269 x y z u))
theorem e14271 [Identities X] (x y z u : X) : (b (x*(y*z)) (x*(y*(T z u)))) = (K (L z y x) u) :=
  (Eq.trans (e14270 x y z u) (congrArg (fun j : X => (K j u)) (Eq.symm (e30 z y x))))
theorem e14272 [Identities X] (x y z u : X) : ((x*(y*z))*(K (L z y x) u)) = (x*(y*(T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*z))*j)) (e14271 x y z u))) (e3 (x*(y*z)) (x*(y*(T z u)))))
theorem e14273 [Identities X] (x y z u : X) : ((x*(y*z))*(K z (L u y x))) = (x*(y*(T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*z))*j)) (e7216 z y x u))) (e14272 x y z u))
theorem e14274 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*(K u (L w v5 v6))))) = (K x ((K u w)*(y*z))) :=
  (Eq.symm (e13589 x u w v5 v6 (y*z) (K x (y*(z*(K u (L w v5 v6))))) (e13845 x u (L w v5 v6) y z)))
theorem e14275 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(u*(w*(v5*y))))) = (K x (u*(w*(v5*(T y z))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (u*j))) (e14273 w v5 y z))) (e14274 x u (w*(v5*y)) y z v5 w)))
theorem e14276 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b (T (T y z) (T z u)) (w*(v5*z))))) = (K x ((T (K z y) u)*(w*(v5*(T z y))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14268 z y u (w*(v5*z))))) (e14275 x z y (T (K z y) u) w v5))
theorem e14277 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T (K y z) u)*(w*(v5*(T y z))))) = (K x (z*(b (T (T z y) y) (w*(v5*y))))) :=
  (Eq.symm (e12526 (K x (z*(b (T (T z y) y) (w*(v5*y))))) (K x (z*(b (T (T z y) (T y u)) (w*(v5*y))))) (K x ((T (K y z) u)*(w*(v5*(T y z))))) (Eq.symm (e14254 x z (T z y) y u (w*(v5*y)))) (e14276 x z y u w v5)))
theorem e14278 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y (T z u))*(w*(v5*(T y z))))) = (K x (z*(b (T (T z y) y) (w*(v5*y))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(w*(v5*(T y z)))))) (Eq.symm (e2558 y z u)))) (e14277 x y z u w v5))
theorem e14279 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b (T (T y z) z) (u*(w*z))))) = (K x (u*(w*(T (T z y) (T y v5))))) :=
  (Eq.symm (e14249 x z (T y v5) u w y (K x (y*(b (T (T y z) z) (u*(w*z))))) (e14278 x z y v5 u w)))
theorem e14280 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (T (T y z) z) (u*(w*z))))) = (K x (u*(w*(T (T z y) y)))) :=
  (Eq.symm (e12439 (K x (u*(w*(T (T z y) y)))) (K x (u*(w*(T (T z y) (T y (1:X)))))) (K x (y*(b (T (T y z) z) (u*(w*z))))) (Eq.symm (e14240 x u w (T z y) y (1:X))) (e14279 x y z u w (1:X))))
theorem e14281 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(z*(T (T u w) w)))) = (K x (y*(z*u))) :=
  (Eq.symm (e12526 (K x (y*(z*u))) (K x (w*(b (T (T w u) u) (y*(z*u))))) (K x (y*(z*(T (T u w) w)))) (Eq.symm (e14147 x w u (y*(z*u)))) (e14280 x w u y z)))
theorem e14282 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*((T z u)*u))) = (K x (y*(u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e23 u (T z u)))) (e14281 x y u z u))
theorem e14283 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(T (z*u) u))) = (K x (y*(u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e12921 z u)))) (e14282 x y z u))
theorem e14284 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(z*(s u z)))) = (K x (y*(T u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(T j z)))) (e17 u z))) (e14283 x y (s u z) z)))
theorem e14285 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((K y z)*u) w)) = (K x ((K y z)*(T u w))) :=
  (e12526 (K x (T ((K y z)*u) w)) (K x ((K y z)*(w*(s u w)))) (K x ((K y z)*(T u w))) (Eq.symm (e14236 x y z w u)) (e14284 x (K y z) w u))
theorem e14286 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(K z (L u w v5)))) = v6 → (K x ((K z u)*y)) = v6 :=
  fun h1 => (e13589 x z u w v5 y v6 (Eq.trans (e13446 x z (L u w v5) y) h1))
theorem e14287 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T (x*(K y z)) u) (K y z)) = (T ((K y z)*x) u) :=
  (Eq.symm (e12463 (T ((K y z)*x) u) (K y z) (T (x*(K y z)) u) (T (T (x*(K y z)) u) (K y z)) (e13001 (K y z) x u) (e6146 (T (x*(K y z)) u) y z)))
theorem e14288 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y (L z u w))*(R z u w))) = v5 → (K x ((R z u w)*y)) = v5 :=
  fun h1 => (e14173 x y (R z u w) v5 (Eq.trans (congrArg (fun j : X => (K x (j*(R z u w)))) (e10247 y z u w)) h1))
theorem e14289 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y (L z u w))*v5)) = (K x ((T y z)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*v5))) (e13960 y z u w))) (e13413 x (T y z) u w z v5))
theorem e14290 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((T y z)*(R z u w))) = (K x ((R z u w)*y)) :=
  (Eq.symm (e14288 x y z u w (K x ((T y z)*(R z u w))) (e14289 x y z u w (R z u w))))
theorem e14291 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((T ((K y z)*u) w)*(R (K y z) v5 v6))) = (K x ((R (K y z) v5 v6)*(T (u*(K y z)) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(R (K y z) v5 v6)))) (e14287 u y z w))) (e14290 x (T (u*(K y z)) w) (K y z) v5 v6))
theorem e14292 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((T ((K y z)*u) w)*(K y (L z v5 v6)))) = (K x ((R (K y z) v5 v6)*(T (u*(K y z)) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((T ((K y z)*u) w)*j))) (e13479 y z v5 v6))) (e14291 x y z u w v5 v6))
theorem e14293 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((R (K y z) u w)*(T (v5*(K y z)) v6))) = (K x ((K y z)*(T ((K y z)*v5) v6))) :=
  (Eq.symm (e14286 x (T ((K y z)*v5) v6) y z u w (K x ((R (K y z) u w)*(T (v5*(K y z)) v6))) (e14292 x y z v5 v6 u w)))
theorem e14294 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((R (K y z) u w)*(T (v5*(K y z)) v6))) = (K x (T ((K y z)*((K y z)*v5)) v6)) :=
  (Eq.symm (e12439 (K x (T ((K y z)*((K y z)*v5)) v6)) (K x ((K y z)*(T ((K y z)*v5) v6))) (K x ((R (K y z) u w)*(T (v5*(K y z)) v6))) (e14285 x y z ((K y z)*v5) v6) (e14293 x y z u w v5 v6)))
theorem e14295 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((R (K y z) u w)*(T (v5*(K y z)) v6))) = (K x (T (z*(b (T (T z y) y) v5)) v6)) :=
  (Eq.trans (e14294 x y z u w v5 v6) (congrArg (fun j : X => (K x (T j v6))) (e8598 y z v5)))
theorem e14296 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y (L z u w))*(T (v5*(K y z)) v6))) = (K x (T (z*(b (T (T z y) y) v5)) v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(T (v5*(K y z)) v6)))) (e13479 y z u w))) (e14295 x y z u w v5 v6))
theorem e14297 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (T ((K y (L z u w))*(v5*(K y z))) v6)) = (K x (T (z*(b (T (T z y) y) v5)) v6)) :=
  (e12526 (K x (T ((K y (L z u w))*(v5*(K y z))) v6)) (K x ((K y (L z u w))*(T (v5*(K y z)) v6))) (K x (T (z*(b (T (T z y) y) v5)) v6)) (e14285 x y (L z u w) (v5*(K y z)) v6) (e14296 x y z u w v5 v6))
theorem e14298 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((K y z)*(u*(K y z))) w)) = (K x (T (z*(b (T (T z y) y) u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T ((K y j)*(u*(K y z))) w))) (e12457 z (1:X)))) (e14297 x y z (1:X) z u w))
theorem e14299 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(T ((K z u)*w) v5))) = (K x (y*(T (w*(K z u)) v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13001 (K z u) w v5))) (e11065 x y (T ((K z u)*w) v5) z u)))
theorem e14300 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(T (z*(K u (T w (z*v5)))) v5))) = (K x (y*((T z v5)*(K u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13888 u w z v5))) (e14299 x y u (T w (z*v5)) z v5)))
theorem e14301 [Identities X] (x y z u : X) : (T x (K y (T z u))) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3956 y z u))) (e10932 x (K y z) u z y))
theorem e14302 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (T ((K x (T y z))*u) w) (K x y)) = (T (u*(K x (T y z))) w) :=
  (Eq.symm (e12526 (T (u*(K x (T y z))) w) (T (T ((K x (T y z))*u) w) (K x (T y z))) (T (T ((K x (T y z))*u) w) (K x y)) (Eq.symm (e13001 (K x (T y z)) u w)) (e14301 (T ((K x (T y z))*u) w) x y z)))
theorem e14303 [Identities X] (x y z u w : X) : (K x ((K y z)*(u*y))) = w → (K x (u*(T y z))) = w :=
  fun h1 => (e13993 x (u*(T y z)) z y w (Eq.trans (congrArg (fun j : X => (K x j)) (e13854 u y z)) h1))
theorem e14304 [Identities X] (x y z u w v5 v6 : X) : (K x ((K ((K y z)*u) w)*(v5*(u*(K y z))))) = v6 → (K x (v5*(T (u*(K y z)) w))) = v6 :=
  fun h1 => (e14303 x (u*(K y z)) w v5 v6 (Eq.trans (congrArg (fun j : X => (K x (j*(v5*(u*(K y z)))))) (Eq.symm (e13853 y z u w))) h1))
theorem e14305 [Identities X] (x y z u w : X) : (K (x*(K y (K z u))) w) = (s w (T w x)) :=
  (Eq.trans (e3296 (x*(K y (K z u))) w) (congrArg (fun j : X => (s w j)) (e10932 w x y z u)))
theorem e14306 [Identities X] (x y z u w : X) : (K (x*(K y (K z u))) w) = (K x w) :=
  (Eq.symm (e12439 (K x w) (s w (T w x)) (K (x*(K y (K z u))) w) (e3296 x w) (e14305 x y z u w)))
theorem e14307 [Identities X] (x y z u w : X) : (K ((K x (T y z))*u) w) = (K ((K x y)*u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e10989 x y u z))) (e14306 ((K x y)*u) x y z w))
theorem e14308 [Identities X] (x y z u : X) : (K x ((K y z)*(u*y))) = (K x (u*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13854 u y z))) (e11087 x (u*(T y z)) z y))
theorem e14309 [Identities X] (x y z u w v5 : X) : (K x ((K ((K y z)*u) w)*(v5*(u*(K y z))))) = (K x (v5*(T (u*(K y z)) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(v5*(u*(K y z)))))) (Eq.symm (e13853 y z u w)))) (e14308 x (u*(K y z)) w v5))
theorem e14310 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K ((K y (T z u))*w) v5)*(v6*(w*(K y (T z u)))))) = (K x (v6*(T (T ((K y (T z u))*w) v5) (K y z)))) :=
  (Eq.trans (e14309 x y (T z u) w v5 v6) (congrArg (fun j : X => (K x (v6*j))) (Eq.symm (e14302 y z u w v5))))
theorem e14311 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K ((K y z)*u) w)*(v5*(u*(K y (T z v6)))))) = (K x (v5*(T (T ((K y (T z v6))*u) w) (K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(v5*(u*(K y (T z v6))))))) (e14307 y z v6 u w))) (e14310 x y z v6 u w v5))
theorem e14312 [Identities X] (x y z u w : X) : ((K x (K y z))*(u*(w*(K x y)))) = (u*(w*(K x (T y z)))) :=
  (Eq.trans (e13343 x y z u (w*(K x y))) (congrArg (fun j : X => (u*j)) (e11512 x y z w)))
theorem e14313 [Identities X] (x y z u w v5 : X) : (K x (y*((K z (K u w))*v5))) = (K x (y*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e12554 v5 z (K u w)))) (e14212 x y v5 (T z v5) u w))
theorem e14314 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(u*(K w (T v5 v6)))))) = (K x (y*(z*(u*(K w v5))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e14312 w v5 v6 z u))) (e14313 x y w v5 v6 (z*(u*(K w v5)))))
theorem e14315 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K ((K y z)*u) w)*(v5*(u*(K y z))))) = (K x (v5*(T (T ((K y (T z v6))*u) w) (K y z)))) :=
  (Eq.symm (e12526 (K x (v5*(T (T ((K y (T z v6))*u) w) (K y z)))) (K x ((K ((K y z)*u) w)*(v5*(u*(K y (T z v6)))))) (K x ((K ((K y z)*u) w)*(v5*(u*(K y z))))) (Eq.symm (e14311 x y z u w v5 v6)) (e14314 x (K ((K y z)*u) w) v5 u y z v6)))
theorem e14316 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(T (T ((K z (T u w))*v5) v6) (K z u)))) = (K x (y*(T (v5*(K z u)) v6))) :=
  (Eq.symm (e14304 x z u v5 v6 y (K x (y*(T (T ((K z (T u w))*v5) v6) (K z u)))) (e14315 x z u v5 v6 y w)))
theorem e14317 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(T (z*(K u (T w v5))) v6))) = (K x (y*(T (z*(K u w)) v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e14302 u w v5 z v6))) (e14316 x y u w v5 z v6))
theorem e14318 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(T (z*(K u w)) v5))) = (K x (y*((T z v5)*(K u w)))) :=
  (Eq.symm (e12526 (K x (y*((T z v5)*(K u w)))) (K x (y*(T (z*(K u (T w (z*v5)))) v5))) (K x (y*(T (z*(K u w)) v5))) (Eq.symm (e14300 x y z u w v5)) (e14317 x y z u w (z*v5) v5)))
theorem e14319 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((T y z)*((K u w)*(K v5 v6)))) = (K x ((K v5 v6)*(T (y*(K u w)) z))) :=
  (e12439 (K x ((T y z)*((K u w)*(K v5 v6)))) (K x ((K v5 v6)*((T y z)*(K u w)))) (K x ((K v5 v6)*(T (y*(K u w)) z))) (Eq.symm (e13845 x v5 v6 (T y z) (K u w))) (e14318 x (K v5 v6) y u w z))
theorem e14320 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (T ((K y z)*(u*(K w v5))) v6)) = (K x ((T u v6)*((K w v5)*(K y z)))) :=
  (e12439 (K x (T ((K y z)*(u*(K w v5))) v6)) (K x ((K y z)*(T (u*(K w v5)) v6))) (K x ((T u v6)*((K w v5)*(K y z)))) (e14285 x y z (u*(K w v5)) v6) (e14319 x u v6 w v5 y z))
theorem e14321 [Identities X] [FlexibleAll X] (x y z u w : X) : (((K x y)*(K z u))*w) = ((K x y)*((K z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z u)*w))) (e13467 x y z u w))) (e13663 x y (K z u) w)))
theorem e14322 [Identities X] (x y z u : X) : ((K x y)*(K (K x y) z)) = u → (K x (T y z)) = u :=
  fun h1 => (e13651 x y z u (Eq.trans (e2349 (K x y) z) h1))
theorem e14323 [Identities X] (x y z u w : X) : ((x*y)*z) = (x*(y*(K u w))) → (K u (L w y x)) = z :=
  fun h1 => (e24 (x*y) (K u (L w y x)) z (Eq.trans (e12559 x y u w) (Eq.symm h1)))
theorem e14324 [Identities X] (x y z : X) : (a (K x y) z z) = (1:X) :=
  (Eq.symm (e12439 (1:X) (a y z (K x z)) (a (K x y) z z) (Eq.symm (e2737 y z x)) (e9057 x y z z)))
theorem e14325 [Identities X] (x y z : X) : (L x x (K y z)) = x :=
  (e265 (K y z) x x (e14324 y z x))
theorem e14326 [Identities X] (x y z : X) : ((x*x)*(K y z)) = (x*(x*(K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(K y z)))) (e14325 x y z))) (e13340 x x y z)))
theorem e14327 [Identities X] (x y z : X) : (K x (L y z z)) = (K x y) :=
  (e14323 z z (K x y) x y (e14326 z x y))
theorem e14328 [Identities X] (x y z u : X) : (s ((x*y)*z) (T (y*z) u)) = ((R x y z)*(K u (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (y*z)))) (Eq.symm (e48 x y z)))) (e5349 ((x*y)*z) (y*z) u)))
theorem e14329 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (K y z)) = u → (s ((K z y)*x) (K z y)) = u :=
  fun h1 => (e13400 (s ((K z y)*x) (K z y)) z y u (Eq.trans (congrArg (fun j : X => (T j (K y z))) (e53 (K z y) x)) h1))
theorem e14330 [Identities X] [FlexibleAll X] (x y z : X) : (s ((K x y)*z) (K x y)) = (T z (K x y)) :=
  (e14329 z y x (T z (K x y)) (e2623 z y x))
theorem e14331 [Identities X] (x y : X) : ((x*(s y x))*(s y (s y x))) = (y*(b (s y x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(s y x))*(s y (s y x)))) (e97 y x))) (e2250 (s y x) y))
theorem e14332 [Identities X] (x y : X) : ((x*(s y x))*(s y (s y x))) = (y*x) :=
  (Eq.trans (e14331 x y) (congrArg (fun j : X => (y*j)) (e97 y x)))
theorem e14333 [Identities X] (x y : X) : ((x*y)*(s (y*x) (s (y*x) x))) = ((y*x)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(s (y*x) (s (y*x) x)))) (e15 y x))) (e14332 x (y*x)))
theorem e14334 [Identities X] (x y : X) : ((x*y)*(s (y*x) y)) = ((y*x)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(s (y*x) j))) (e15 y x))) (e14333 x y))
theorem e14335 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K y z))*(T x (K y z))) = (((K y z)*x)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (e14330 y z x))) (e14334 x (K y z)))
theorem e14336 [Identities X] (x y z : X) : (s (x*(x*(K y z))) (T (x*x) (K y z))) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (x*x) (K y z)))) (e14326 x y z))) (e450 (x*x) (K y z)))
theorem e14337 [Identities X] (x y z : X) : (s ((x*(K y z))*(T x (x*(K y z)))) (T (x*x) (K y z))) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (x*x) (K y z)))) (Eq.symm (e23 (x*(K y z)) x)))) (e14336 x y z))
theorem e14338 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*(K y z))*(T x (K y z))) (T (x*x) (K y z))) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*(K y z))*j) (T (x*x) (K y z)))) (e12458 x (K y z)))) (e14337 x y z))
theorem e14339 [Identities X] [FlexibleAll X] (x y z : X) : (s (((K x y)*z)*z) (T (z*z) (K x y))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (z*z) (K x y)))) (e14335 z x y))) (e14338 z x y))
theorem e14340 [Identities X] [FlexibleAll X] (x y z : X) : ((R (K x y) z z)*(K (K x y) (z*z))) = (K x y) :=
  (e12526 ((R (K x y) z z)*(K (K x y) (z*z))) (s (((K x y)*z)*z) (T (z*z) (K x y))) (K x y) (Eq.symm (e14328 (K x y) z z (K x y))) (e14339 x y z))
theorem e14341 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (L y z z))*(K (K x y) (z*z))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (K x y) (z*z)))) (e13479 x y z z))) (e14340 x y z))
theorem e14342 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(K (K x y) (z*z))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (K x y) (z*z)))) (e14327 x y z))) (e14341 x y z))
theorem e14343 [Identities X] [FlexibleAll X] (x y z : X) : (K x (T y (z*z))) = (K x y) :=
  (e14322 x y (z*z) (K x y) (e14342 x y z))
theorem e14344 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((z*z)*x)) = ((z*z)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((z*z)*x))) (e14343 x y z))) (e2760 x y (z*z)))
theorem e14345 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*((K z u)*((K z u)*x))) = (((K z u)*(K z u))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e14321 z u z u x))) (e14344 x y (K z u)))
theorem e14346 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(z*(b (T (T z u) u) x))) = (((K u z)*(K u z))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e8598 u z x))) (e14345 x y u z))
theorem e14347 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(z*(b (T (T z u) u) x))) = ((K u z)*((K u z)*(T x y))) :=
  (Eq.symm (e12439 ((K u z)*((K u z)*(T x y))) (((K u z)*(K u z))*(T x y)) ((K x y)*(z*(b (T (T z u) u) x))) (Eq.symm (e14321 u z u z (T x y))) (e14346 x y z u)))
theorem e14348 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(z*(b (T (T z u) u) x))) = (z*(b (T (T z u) u) (T x y))) :=
  (Eq.symm (e12439 (z*(b (T (T z u) u) (T x y))) ((K u z)*((K u z)*(T x y))) ((K x y)*(z*(b (T (T z u) u) x))) (Eq.symm (e8598 u z (T x y))) (e14347 x y z u)))
theorem e14349 [Identities X] (x y z u : X) : ((K x y)*((K z (T y x))*u)) = (y*(b (T (T y x) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2523 (T y x) z u))) (e5440 x y (b (T (T y x) z) u)))
theorem e14350 [Identities X] (x y z u : X) : (x*(K y (T (T z x) u))) = ((K y (T z u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K y j))) (e63 z u x))) (e2557 x y (T z u)))
theorem e14351 [Identities X] (x y z u : X) : (((K x y)*z)*(K u (T (T y z) x))) = (s (y*z) (T (T (T y z) x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (T (T y z) x)))) (e10204 y z x))) (e5349 (y*z) (T (T y z) x) u))
theorem e14352 [Identities X] (x y z u w : X) : (((K x y)*z)*(K u w)) = ((K x y)*(z*(K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (e13460 u w z x y))) (e12559 (K x y) z u w))
theorem e14353 [Identities X] (x y z u : X) : ((K x y)*(z*(K u (T (T y z) x)))) = (s (y*z) (T (T (T y z) x) u)) :=
  (Eq.symm (e12526 (s (y*z) (T (T (T y z) x) u)) (((K x y)*z)*(K u (T (T y z) x))) ((K x y)*(z*(K u (T (T y z) x)))) (Eq.symm (e14351 x y z u)) (e14352 x y z u (T (T y z) x))))
theorem e14354 [Identities X] (x y z u : X) : (s (x*y) (T (T (T x y) z) u)) = ((K z x)*((K u (T x z))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z x)*j)) (e14350 y u x z))) (e14353 z x y u)))
theorem e14355 [Identities X] (x y z u : X) : (s (x*y) (T (T (T x y) z) u)) = (x*(b (T (T x z) u) y)) :=
  (Eq.symm (e12439 (x*(b (T (T x z) u) y)) ((K z x)*((K u (T x z))*y)) (s (x*y) (T (T (T x y) z) u)) (Eq.symm (e14349 z x u y)) (e14354 x y z u)))
theorem e14356 [Identities X] (x y z u : X) : (T (T x y) ((K z x)*u)) = (T (T x u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e5943 x z u))) (e63 x ((K z x)*u) y)))
theorem e14357 [Identities X] (x y z u w : X) : ((K x (T (T y z) u))*((K w y)*z)) = (((K w y)*z)*(K x (T y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*((K w y)*z))) (e14356 y u w z))) (e2595 x (T y u) ((K w y)*z)))
theorem e14358 [Identities X] (x y z u w : X) : ((K x (T (T y z) u))*((K w y)*z)) = ((K w y)*(z*(K x (T y u)))) :=
  (e12526 ((K x (T (T y z) u))*((K w y)*z)) (((K w y)*z)*(K x (T y u))) ((K w y)*(z*(K x (T y u)))) (e14357 x y z u w) (e14352 w y z x (T y u)))
theorem e14359 [Identities X] (x y z u w v5 : X) : (K x (y*((K z (T (T u w) v5))*((K v5 u)*w)))) = (K x (y*(s (u*w) (T (T (T u w) v5) z)))) :=
  (Eq.trans (e13829 x y z (T (T u w) v5) ((K v5 u)*w)) (congrArg (fun j : X => (K x (y*j))) (e14351 v5 u w z)))
theorem e14360 [Identities X] (x y z u w v5 : X) : (K x (y*(s (z*u) (T (T (T z u) w) v5)))) = (K x (y*((K w z)*(u*(K v5 (T z w)))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e14358 v5 z u w w))) (e14359 x y v5 z u w)))
theorem e14361 [Identities X] (x y z u w v5 : X) : (K x (y*(s (z*u) (T (T (T z u) w) v5)))) = (K x (y*((K w z)*(u*(K v5 z))))) :=
  (Eq.symm (e12439 (K x (y*((K w z)*(u*(K v5 z))))) (K x (y*((K w z)*(u*(K v5 (T z w)))))) (K x (y*(s (z*u) (T (T (T z u) w) v5)))) (Eq.symm (e14314 x y (K w z) u v5 z w)) (e14360 x y z u w v5)))
theorem e14362 [Identities X] (x y z u w v5 : X) : (K x (y*((K z u)*(w*(K v5 u))))) = (K x (y*(u*(b (T (T u z) v5) w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e14355 u w z v5))) (e14361 x y u w z v5)))
theorem e14363 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*z)*(T u (a y z x))) = ((K x y)*(z*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(z*j))) (e12605 u y z x))) (e13158 x y z (T u (a y z x)))))
theorem e14364 [Identities X] (x y z u : X) : ((x*(y*(T z u)))*(K u (L z y x))) = (x*(y*z)) :=
  (e2501 (x*(y*z)) (L z y x) u (x*(y*(T z u))) (e14272 x y z u))
theorem e14365 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (K x (y*(z*(u*(T w (a v5 v6 v7)))))) = (K x (y*(z*(u*w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e14364 z u w (a v5 v6 v7)))) (e13832 x y (z*(u*(T w (a v5 v6 v7)))) v5 v6 v7 (L w u z))))
theorem e14366 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*(((K u w)*v5)*v6)))) = (K x (y*(z*((K u w)*(v5*v6))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e14363 u w v5 v6))) (e14365 x y z ((K u w)*v5) v6 w v5 u)))
theorem e14367 [Identities X] (x y z : X) : (s (x*(K y z)) (y*z)) = (s x (z*y)) :=
  (e718 x (z*y) (K y z) (s x (z*y)) (y*z) (e3019 (s x (z*y)) z y))
theorem e14368 [Identities X] (x y z : X) : (s (x*(T y z)) (y*z)) = (s (x*y) (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (y*z))) (e2442 x y z))) (e14367 (x*y) y z))
theorem e14369 [Identities X] (x y z : X) : (R x y z) = (s ((x*y)*(T z y)) (z*y)) :=
  (e12439 (R x y z) (s ((x*y)*z) (y*z)) (s ((x*y)*(T z y)) (z*y)) (e48 x y z) (e14368 (x*y) z y))
theorem e14370 [Identities X] (x y z : X) : ((R x y z)*(z*y)) = ((x*y)*(T z y)) :=
  (e12802 ((x*y)*(T z y)) (z*y) (R x y z) (Eq.symm (e14369 x y z)))
theorem e14371 [Identities X] (x y z u : X) : ((K x (L y z u))*(u*z)) = (((K x y)*z)*(T u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(u*z))) (e13479 x y z u))) (e14370 (K x y) z u))
theorem e14372 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(T u (K w v5))))) = v6 → (K x (y*(z*u))) = v6 :=
  fun h1 => (e13826 x (y*(z*u)) (b (b (y*(z*u)) (y*z)) (1:X)) w v5 v6 (Eq.trans (congrArg (fun j : X => (K x j)) (e14238 y z u (K w v5))) h1))
theorem e14373 [Identities X] (x y z u w : X) : (K x (y*((K z u)*(w*z)))) = (K x (y*(w*(T z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13854 w z u))) (e11065 x y (w*(T z u)) u z))
theorem e14374 [Identities X] (x y z u w : X) : (K x (y*((K (z*u) (b u (1:X)))*(w*(z*u))))) = (K x (y*(w*(b (b (z*u) z) z)))) :=
  (Eq.trans (e14373 x y (z*u) (b u (1:X)) w) (congrArg (fun j : X => (K x (y*(w*j)))) (e5639 z u)))
theorem e14375 [Identities X] (x y z u w : X) : (K x (y*(z*(T (u*w) (b w (1:X)))))) = (K x (y*(z*(b (b (u*w) u) u)))) :=
  (e14247 x y (u*w) (b w (1:X)) z (K x (y*(z*(b (b (u*w) u) u)))) (e14374 x y u w z))
theorem e14376 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(T (u*(w*(K v5 v6))) (b (K v5 (L v6 w u)) (1:X)))))) = (K x (y*(z*(b (b ((u*w)*(K v5 (L v6 w u))) (u*w)) (u*w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*(T j (b (K v5 (L v6 w u)) (1:X))))))) (e12559 u w v5 v6))) (e14375 x y z (u*w) (K v5 (L v6 w u))))
theorem e14377 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(T (u*(w*(K v5 v6))) ((K (L v6 w u) v5)*(1:X)))))) = (K x (y*(z*(b (b ((u*w)*(K v5 (L v6 w u))) (u*w)) (u*w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*(T (u*(w*(K v5 v6))) j))))) (e2524 v5 (L v6 w u) (1:X)))) (e14376 x y z u w v5 v6))
theorem e14378 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(T (u*(w*(K v5 v6))) ((K v6 (L v5 w u))*(1:X)))))) = (K x (y*(z*(b (b ((u*w)*(K v5 (L v6 w u))) (u*w)) (u*w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*(T (u*(w*(K v5 v6))) (j*(1:X))))))) (e7216 v6 w u v5))) (e14377 x y z u w v5 v6))
theorem e14379 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(T (u*(w*(K v5 v6))) (K v6 (L v5 w u)))))) = (K x (y*(z*(b (b ((u*w)*(K v5 (L v6 w u))) (u*w)) (u*w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*(T (u*(w*(K v5 v6))) j))))) (e11 (K v6 (L v5 w u))))) (e14378 x y z u w v5 v6))
theorem e14380 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(b (b ((u*w)*(K v5 (L v6 w u))) (u*w)) (u*w))))) = (K x (y*(z*(u*(w*(K v5 v6)))))) :=
  (Eq.symm (e14372 x y z (u*(w*(K v5 v6))) v6 (L v5 w u) (K x (y*(z*(b (b ((u*w)*(K v5 (L v6 w u))) (u*w)) (u*w))))) (e14379 x y z u w v5 v6)))
theorem e14381 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*((K u (L w v5 v6))*(v6*v5))))) = (K x (y*(z*(v6*(v5*(K u w)))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e4095 (v6*v5) u (L w v5 v6) (v6*v5)))) (e14380 x y z v6 v5 u w))
theorem e14382 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(((K u w)*v5)*(T v6 v5))))) = (K x (y*(z*(v6*(v5*(K u w)))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e14371 u w v5 v6))) (e14381 x y z u w v5 v6))
theorem e14383 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*((K u w)*(v5*(T v6 v5)))))) = (K x (y*(z*(v6*(v5*(K u w)))))) :=
  (e12526 (K x (y*(z*((K u w)*(v5*(T v6 v5)))))) (K x (y*(z*(((K u w)*v5)*(T v6 v5))))) (K x (y*(z*(v6*(v5*(K u w)))))) (Eq.symm (e14366 x y z u w v5 (T v6 v5))) (e14382 x y z u w v5 v6))
theorem e14384 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*((K u w)*(v5*v6))))) = (K x (y*(z*(v5*(v6*(K u w)))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*((K u w)*j))))) (e23 v6 v5))) (e14383 x y z u w v6 v5))
theorem e14385 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 : X) : (K x ((K y (K z u))*(w*(v5*(v6*(K v7 v8)))))) = (K x (w*((K v7 v8)*(v5*v6)))) :=
  (Eq.symm (e13825 x y z u (w*((K v7 v8)*(v5*v6))) (K x ((K y (K z u))*(w*(v5*(v6*(K v7 v8)))))) (e14384 x (K y (K z u)) w v7 v8 v5 v6)))
theorem e14386 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((K z u)*(w*v5)))) = (K x (y*(w*(v5*(K z u))))) :=
  (Eq.symm (e13825 x (1:X) (1:X) (1:X) (y*(w*(v5*(K z u)))) (K x (y*((K z u)*(w*v5)))) (e14385 x (1:X) (1:X) (1:X) y w v5 z u)))
theorem e14387 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(z*(b (T (T z u) w) v5)))) = (K x (y*(v5*((K w z)*(K u z))))) :=
  (e12526 (K x (y*(z*(b (T (T z u) w) v5)))) (K x (y*((K u z)*(v5*(K w z))))) (K x (y*(v5*((K w z)*(K u z))))) (Eq.symm (e14362 x y u z v5 w)) (e14386 x y u z v5 (K w z)))
theorem e14388 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(u*(b (T (T u w) v5) y)))) = (K x ((T y z)*((K v5 u)*(K w u)))) :=
  (Eq.trans (e14387 x (K y z) u w v5 y) (congrArg (fun j : X => (K x j)) (e2577 y z ((K v5 u)*(K w u)))))

end AimBound.Cert
