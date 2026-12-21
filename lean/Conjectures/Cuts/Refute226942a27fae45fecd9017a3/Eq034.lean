import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq033

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:5222. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e18876 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(y*z)) ((L x z y)*(y*z))) = (b ((y*z)*x) (y*(z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) j)) (e16884 x y z))) (e12995 x (y*z) (y*(z*x))))
theorem e18877 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) ((L x (b z y) z)*(z*(b z y)))) = (b ((z*(b z y))*x) (z*((b z y)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) ((L x (b z y) z)*(z*(b z y))))) (e3 z y))) (e18876 x z (b z y)))
theorem e18878 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*(b x y))*z) (x*((b x y)*z))) = (b (z*y) ((L z (b x y) x)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (z*y) ((L z (b x y) x)*j))) (e3 x y))) (e18877 z y x)))
theorem e18879 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) ((L x (b z y) z)*y)) = (b (y*x) (z*((b z y)*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*x) (z*((b z y)*x)))) (e3 z y))) (e18878 z y x)))
theorem e18880 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((L y (b z x) z)*(b y x))) = (b (x*y) (z*((b z x)*y))) :=
  (e12526 (b x ((L y (b z x) z)*(b y x))) (b (y*x) ((L y (b z x) z)*x)) (b (x*y) (z*((b z x)*y))) (Eq.symm (e12773 y x (b z x) z)) (e18879 y x z))
theorem e18881 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (z*((b z x)*y))) = (b x (s (z*((b z x)*y)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e18875 y z x))) (e18880 x y z)))
theorem e18882 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (s (x*((b x (L x y z))*(b x u))) (b x u))) = (b ((L x y z)*(b x u)) ((b x (L x y z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((L x y z)*(b x u)) j)) (e18874 x y z u))) (e18881 (L x y z) (b x u) x)))
theorem e18883 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*(b x u)) ((b x (L x y z))*u)) = (b (L x y z) (s ((b x (L x y z))*u) (b x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) (s j (b x u)))) (e18874 x y z u))) (e18882 x y z u)))
theorem e18884 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x ((x*(b x (L x y z)))*u)) ((b x (L x y z))*u)) = (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) :=
  (Eq.trans (e17550 x (b x (L x y z)) u) (congrArg (fun j : X => (b (x*(b x (L x y z))) (s j u))) (Eq.symm (e18276 x y z u))))
theorem e18885 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) = (b (b x ((L x y z)*u)) ((b x (L x y z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (j*u)) ((b x (L x y z))*u))) (e3 x (L x y z)))) (e18884 x y z u)))
theorem e18886 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) = (b ((L x y z)*(b x u)) ((b x (L x y z))*u)) :=
  (Eq.trans (e18885 x y z u) (congrArg (fun j : X => (b j ((b x (L x y z))*u))) (e7468 x y z u)))
theorem e18887 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) = (b (L x y z) (s ((b x (L x y z))*u) (b x u))) :=
  (Eq.symm (e12439 (b (L x y z) (s ((b x (L x y z))*u) (b x u))) (b ((L x y z)*(b x u)) ((b x (L x y z))*u)) (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) (Eq.symm (e18883 x y z u)) (e18886 x y z u)))
theorem e18888 [FlexibleAll X] (x y z : X) : (b ((b x y)*z) ((T y x)*(b x z))) = (a (b x y) x (b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x y)*z) (j*(b x z)))) (Eq.symm (e12473 y x)))) (e4812 (b x y) z x))
theorem e18889 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x y) (K y z) u) = (T x (L y u z)) :=
  (Eq.symm (e12439 (T x (L y u z)) (T (T x y) (a y u z)) (L (T x y) (K y z) u) (Eq.symm (e13545 x y u z)) (e16822 (T x y) y z u)))
theorem e18890 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b y (L y z u))) = (L x (K y u) z) :=
  (e12439 (T x (b y (L y z u))) (T x (a y z u)) (L x (K y u) z) (e17103 x y z u) (e16822 x y u z))
theorem e18891 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(L u (K x z) y)) = (u*(b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (e18890 u x y z))) (e23 (b x (L x y z)) u))
theorem e18892 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(T u (L x y z))) = ((T u x)*(b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (e18889 u x z y))) (e18891 x y z (T u x)))
theorem e18893 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (y*(x*(b x (L x z u))))) ((b x (L x z u))*(T y (x*(b x (L x z u)))))) = (b (x*(b x (L x z u))) (s ((b x (L x z u))*(x*y)) y)) :=
  (Eq.trans (e17555 x y (b x (L x z u))) (congrArg (fun j : X => (b (x*(b x (L x z u))) (s j y))) (Eq.symm (e18276 x z u y))))
theorem e18894 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (y*(L x z u))) ((b x (L x z u))*(T y (x*(b x (L x z u)))))) = (b (x*(b x (L x z u))) (s ((b x (L x z u))*(x*y)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (y*j)) ((b x (L x z u))*(T y (x*(b x (L x z u))))))) (e3 x (L x z u)))) (e18893 x y z u))
theorem e18895 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x y)*(L x z u)) ((b x (L x z u))*(T y (x*(b x (L x z u)))))) = (b (x*(b x (L x z u))) (s ((b x (L x z u))*(x*y)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b x (L x z u))*(T y (x*(b x (L x z u))))))) (e17492 x y z u))) (e18894 x y z u))
theorem e18896 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x y)*(L x z u)) ((b x (L x z u))*(T y (L x z u)))) = (b (x*(b x (L x z u))) (s ((b x (L x z u))*(x*y)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x y)*(L x z u)) ((b x (L x z u))*(T y j)))) (e3 x (L x z u)))) (e18895 x y z u))
theorem e18897 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) = (b ((b x u)*(L x y z)) ((T u x)*(b x (L x y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x u)*(L x y z)) j)) (e18892 x y z u))) (e18896 x u y z)))
theorem e18898 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) = (a (b x u) x (b x (L x y z))) :=
  (Eq.symm (e12439 (a (b x u) x (b x (L x y z))) (b ((b x u)*(L x y z)) ((T u x)*(b x (L x y z)))) (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) (Eq.symm (e18888 x u (L x y z))) (e18897 x y z u)))
theorem e18899 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (s ((b x (L x y z))*u) (b x u))) = (a (b x u) x (b x (L x y z))) :=
  (e12526 (b (L x y z) (s ((b x (L x y z))*u) (b x u))) (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) (a (b x u) x (b x (L x y z))) (Eq.symm (e18887 x y z u)) (e18898 x y z u))
theorem e18900 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((b x (L x y z))*u) (b x u)) = (b (s u x) (u*(b x (L x y z)))) :=
  (Eq.symm (e13252 (L x y z) (b (s u x) (u*(b x (L x y z)))) (a (b x u) x (b x (L x y z))) (s ((b x (L x y z))*u) (b x u)) (Eq.symm (e18873 x u (L x y z))) (e18899 x y z u)))
theorem e18901 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s (x*y) x) ((x*y)*(b x (L x z u)))) = (s ((b x (L x z u))*(x*y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (L x z u))*(x*y)) j)) (e9 x y))) (e18900 x z u (x*y))))
theorem e18902 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s (x*y) x) ((x*y)*(b x (L x z u)))) = (s (x*((b x (L x z u))*y)) y) :=
  (Eq.trans (e18901 x y z u) (congrArg (fun j : X => (s j y)) (e18276 x z u y)))
theorem e18903 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((b x (L x y z))*u)) u) = (b u ((u*x)*(b x (L x y z)))) :=
  (Eq.symm (e12526 (b u ((u*x)*(b x (L x y z)))) (b (s (x*u) x) ((x*u)*(b x (L x y z)))) (s (x*((b x (L x y z))*u)) u) (Eq.symm (e16769 x u (b x (L x y z)))) (e18902 x u y z)))
theorem e18904 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (s ((b x (L x y z))*(x*u)) u)) = (a (b x u) x (b x (L x y z))) :=
  (e12526 (b (L x y z) (s ((b x (L x y z))*(x*u)) u)) (b (x*(b x (L x y z))) (s ((b x (L x y z))*(x*u)) u)) (a (b x u) x (b x (L x y z))) (Eq.symm (e13058 x (L x y z) (s ((b x (L x y z))*(x*u)) u))) (e18898 x y z u))
theorem e18905 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (s (x*((b x (L x y z))*u)) u)) = (a (b x u) x (b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) (s j u))) (e18276 x y z u))) (e18904 x y z u))
theorem e18906 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (b u ((u*x)*(b x (L x y z))))) = (a (b x u) x (b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e18903 x y z u))) (e18905 x y z u))
theorem e18907 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b x y) x (b x (L x z u))) = w → (a y x (b x (L x z u))) = w :=
  fun h1 => (e17023 (L x z u) y x w (Eq.trans (e18906 x z u y) h1))
theorem e18908 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b (s z x) (z*y))) = (a (s z x) x y) :=
  (Eq.symm (Eq.trans (e13206 (s z x) x y) (congrArg (fun j : X => (b (x*y) (b (s z x) (j*y)))) (e17 z x))))
theorem e18909 [Identities X] [FlexibleAll X] (x y z : X) : (a (s x y) y z) = (a (b y x) y z) :=
  (e12526 (a (s x y) y z) (b (y*z) (b (s x y) (x*z))) (a (b y x) y z) (Eq.symm (e18908 y z x)) (e18872 y z x))
theorem e18910 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) (b x (1:X)) u) = (a u x (L x y z)) :=
  (e12526 (a (L x y z) (b x (1:X)) u) (a (L u y z) x x) (a u x (L x y z)) (e17866 x y z u) (e18017 u y z x))
theorem e18911 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (b x (b x y))) = (b y (b x y)) :=
  (Eq.symm (e12526 (b y (b x y)) (b (x*(b x y)) (b x y)) (b (b x y) (b x (b x y))) (Eq.symm (e13058 x y (b x y))) (e12765 x (b x y))))
theorem e18912 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*y) (b x (s x y)) z) = (a (x*y) (b x (b y x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (x*y) j z)) (e18249 x y))) (e14871 (x*y) (b x (s x y)) z)))
theorem e18913 [Identities X] (x y z u : X) : (T (b (x*y) (x*z)) u) = (L (T (b y z) u) y x) :=
  (Eq.symm (Eq.trans (e41 (b y z) u y x) (congrArg (fun j : X => (T j u)) (e209 y z x))))
theorem e18914 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x y) (b y (x*z))) = (K (b x y) z) :=
  (Eq.symm (e14038 (b x y) z (K (b x y) (b y (x*z))) (e16273 x y z)))
theorem e18915 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x y) (b y (x*z))) = (K z (b y x)) :=
  (Eq.symm (e12439 (K z (b y x)) (K (b x y) z) (K (b x y) (b y (x*z))) (Eq.symm (e12525 x y z)) (e18914 x y z)))
theorem e18916 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b y z))*(b y (z*x))) = (T (b y (z*x)) (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (z*x)))) (e18915 z y x))) (e12839 z y (b y (z*x))))
theorem e18917 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(b y z))*(a y (b y z) x)) = ((K x (b y z))*(b y (z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y z))*j)) (e13476 y z x))) (e12831 x (b y z) (a y (b y z) x))))
theorem e18918 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(b y z))*(a y (b y z) x)) = (T (b y (z*x)) (b y z)) :=
  (Eq.symm (e12439 (T (b y (z*x)) (b y z)) ((K x (b y z))*(b y (z*x))) ((x*(b y z))*(a y (b y z) x)) (Eq.symm (e18916 x y z)) (e18917 x y z)))
theorem e18919 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y z)*(a y (b y z) x))) = (T (b y (z*x)) (b y z)) :=
  (Eq.symm (e12526 (T (b y (z*x)) (b y z)) ((x*(b y z))*(a y (b y z) x)) (x*((b y z)*(a y (b y z) x))) (Eq.symm (e18918 x y z)) (e17149 x (b y z) y)))
theorem e18920 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b (y*z) y)*(a (y*z) (b (y*z) y) x))) = (L (T (b z x) (b (y*z) y)) z y) :=
  (Eq.symm (e12439 (L (T (b z x) (b (y*z) y)) z y) (T (b (y*z) (y*x)) (b (y*z) y)) (x*((b (y*z) y)*(a (y*z) (b (y*z) y) x))) (Eq.symm (e18913 y z x (b (y*z) y))) (e18919 x (y*z) y)))
theorem e18921 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y (s y z))*(a (y*z) (b (y*z) y) x))) = (L (T (b z x) (b (y*z) y)) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*(a (y*z) (b (y*z) y) x)))) (e12760 y z))) (e18920 x y z))
theorem e18922 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y (s y z))*(a (y*z) (b y (s y z)) x))) = (L (T (b z x) (b (y*z) y)) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((b y (s y z))*(a (y*z) j x)))) (e12760 y z))) (e18921 x y z))
theorem e18923 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y (s y z))*(a (y*z) (b y (b z y)) x))) = (L (T (b z x) (b (y*z) y)) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((b y (s y z))*j))) (e18912 y z x))) (e18922 x y z))
theorem e18924 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y (s y z))*(a (y*z) (b y (b z y)) x))) = (L (T (b z x) (b z (1:X))) z y) :=
  (Eq.trans (e18923 x y z) (congrArg (fun j : X => (L j z y)) (e2627 (b z x) y z)))
theorem e18925 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y (s y z))*(a (y*z) (b y (b z y)) x))) = (L (s x z) z y) :=
  (Eq.trans (e18924 x y z) (congrArg (fun j : X => (L j z y)) (e12803 z x)))
theorem e18926 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (b y (L y z u)))*(L (b y (L y z u)) y x)) = (s ((s x y)*(L y z u)) (b y (L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (L y z u)))) (e16963 x y z u))) (e3598 x (b y (L y z u)) y x)))
theorem e18927 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((b x (L x y z))*u) ((L x y z)*(b x u))) = w → (a x (b x (L x y z)) u) = w :=
  fun h1 => (e16964 x (L x y z) u w (Eq.trans (congrArg (fun j : X => (b ((b x (L x y z))*u) j)) (e7468 x y z u)) h1))
theorem e18928 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (L x y z))*u) ((L x y z)*(b x u))) = (a x (b x (L x y z)) (b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((L x y z)*(b x u)))) (e18874 x y z u))) (e5954 x (L x y z) (b x u)))
theorem e18929 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (L x y z)) (b x u)) = (a x (b x (L x y z)) u) :=
  (Eq.symm (e18927 x y z u (a x (b x (L x y z)) (b x u)) (e18928 x y z u)))
theorem e18930 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((L x y z)*(b x u)) ((b x (L x y z))*u)) = (a x (b x (L x y z)) (b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((L x y z)*(b x u)) j)) (e18874 x y z u))) (e15541 (L x y z) (b x u) x))
theorem e18931 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((L x y z)*(b x u)) ((b x (L x y z))*u)) = (a x (b x (L x y z)) u) :=
  (Eq.symm (e12439 (a x (b x (L x y z)) u) (a x (b x (L x y z)) (b x u)) (s ((L x y z)*(b x u)) ((b x (L x y z))*u)) (Eq.symm (e18929 x y z u)) (e18930 x y z u)))
theorem e18932 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (L x y z)) x u)*u) = ((L x y z)*(b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (Eq.symm (e16962 x y z u)))) (e18033 u x y z))
theorem e18933 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s x (b y (L y z u)))*(L (b y (L y z u)) y x))) = (s ((L y z u)*(b y x)) ((b y (L y z u))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((b y (L y z u))*x))) (e18932 y z u x))) (e12887 (b y (L y z u)) y x x)))
theorem e18934 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s x (b y (L y z u)))*(L (b y (L y z u)) y x))) = (a y (b y (L y z u)) x) :=
  (Eq.symm (e12439 (a y (b y (L y z u)) x) (s ((L y z u)*(b y x)) ((b y (L y z u))*x)) (b x ((s x (b y (L y z u)))*(L (b y (L y z u)) y x))) (Eq.symm (e18931 y z u x)) (e18933 x y z u)))
theorem e18935 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (s ((s x y)*(L y z u)) (b y (L y z u)))) = (a y (b y (L y z u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e18926 x y z u))) (e18934 x y z u))
theorem e18936 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (b x (1:X)) x y)*(L (b (L (b x (1:X)) x (T y z)) (1:X)) u w)) = (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (L (b x (1:X)) x (T y z)) (1:X)) u w))) (e12935 x y z))) (e226 (b x (1:X)) x (T y z) u w))
theorem e18937 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (T u w)) = ((L (b x (1:X)) x u)*(L (b (L (b x (1:X)) x u) (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) x u)*(L (b j (1:X)) y z))) (e12935 x u w))) (e18936 x u w y z)))
theorem e18938 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (T u w)) = ((L (b x (1:X)) x u)*(L (L x (b x (1:X)) (b u (1:X))) y z)) :=
  (Eq.trans (e18937 x y z u w) (congrArg (fun j : X => ((L (b x (1:X)) x u)*(L j y z))) (Eq.symm (e17219 x u))))
theorem e18939 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (T u w)) = (L (b x (L x y z)) x u) :=
  (e12526 (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (T u w)) ((L (b x (1:X)) x u)*(L (L x (b x (1:X)) (b u (1:X))) y z)) (L (b x (L x y z)) x u) (e18938 x y z u w) (e17336 x u y z))
theorem e18940 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (L x y z)) x (T u w)) = (L (b x (L x y z)) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (T u w))) (e291 x y z))) (e18939 x y z u w))
theorem e18941 [Identities X] (x y z u : X) : ((s (x*y) z)*(L z y x)) = u → (s (x*(y*z)) z) = u :=
  fun h1 => (e12609 (s (x*y) z) (s (x*(y*z)) z) u (Eq.trans (congrArg (fun j : X => ((s (x*y) z)*j)) (Eq.symm (e8406 z y x))) h1))
theorem e18942 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(b y x))*(K z (b x y))) = (s x (T (b x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (b x y)))) (e12762 x y))) (e5349 x (b x y) z))
theorem e18943 [Identities X] [FlexibleAll X] (x y z : X) : (s x (T (b x y) z)) = (x*(T (b y x) z)) :=
  (Eq.symm (e12526 (x*(T (b y x) z)) ((x*(b y x))*(K z (b x y))) (s x (T (b x y) z)) (Eq.symm (e16751 x y x z)) (e18942 x y z)))
theorem e18944 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(L (b x (s x y)) z u)) = (x*(y*(L (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(L j z u))) (e12728 y x))) (e213 x y (b y (1:X)) z u))
theorem e18945 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*((T (b x (s x y)) z)*(L (b (T (b x (s x y)) z) (1:X)) u w))) = ((s x (T y z))*(L (b x (s x (T (b x (s x y)) z))) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b x (s x (T (b x (s x y)) z))) u w))) (e13052 x y z))) (e18944 x (T (b x (s x y)) z) u w)))
theorem e18946 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*((T (b x (s x y)) z)*(L (b (T (b x (s x y)) z) (1:X)) u w))) = ((s x (T y z))*(L (b x (x*(T (b (s x y) x) z))) u w)) :=
  (Eq.trans (e18945 x y z u w) (congrArg (fun j : X => ((s x (T y z))*(L (b x j) u w))) (e18943 x (s x y) z)))
theorem e18947 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*((T (b x (s x y)) z)*(L (b (T (b x (s x y)) z) (1:X)) u w))) = ((s x (T y z))*(L (b x (x*(T y z))) u w)) :=
  (Eq.trans (e18946 x y z u w) (congrArg (fun j : X => ((s x (T y z))*(L (b x (x*(T j z))) u w))) (e97 x y)))
theorem e18948 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*((T (b x (s x y)) z)*(L (b (T (b x (s x y)) z) (1:X)) u w))) = ((s x (T y z))*(L (T y z) u w)) :=
  (Eq.trans (e18947 x y z u w) (congrArg (fun j : X => ((s x (T y z))*(L j u w))) (e9 x (T y z))))
theorem e18949 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s x (T y z))*(L (T y z) u w)) = (x*(T ((b x (s x y))*(L (b (b x (s x y)) (1:X)) u w)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e499 (b x (s x y)) z u w))) (e18948 x y z u w)))
theorem e18950 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s x (T y z))*(L (T y z) u w)) = (x*(T (b x ((s x y)*(L (b (s x y) x) u w))) z)) :=
  (Eq.trans (e18949 x y z u w) (congrArg (fun j : X => (x*(T j z))) (e220 x (s x y) u w)))
theorem e18951 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s x (T y z))*(L (T y z) u w)) = (x*(T (b x ((s x y)*(L y u w))) z)) :=
  (Eq.trans (e18950 x y z u w) (congrArg (fun j : X => (x*(T (b x ((s x y)*(L j u w))) z))) (e97 x y)))
theorem e18952 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x ((s x (T y z))*(L (T y z) u w))) = (T (b x ((s x y)*(L y u w))) z) :=
  (e117 x (T (b x ((s x y)*(L y u w))) z) ((s x (T y z))*(L (T y z) u w)) (Eq.symm (e18951 x y z u w)))
theorem e18953 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*(T (b x ((s x y)*(L y z u))) w)) = v5 → ((s x (T y w))*(L (T y w) z u)) = v5 :=
  fun h1 => (e12609 x ((s x (T y w))*(L (T y w) z u)) v5 (Eq.trans (congrArg (fun j : X => (x*j)) (e18952 x y w z u)) h1))
theorem e18954 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (L (b x (L x y z)) x u) w) = v5 → (K w (b ((s u x)*(L x y z)) u)) = v5 :=
  fun h1 => (e14032 u ((s u x)*(L x y z)) w v5 (Eq.trans (congrArg (fun j : X => (K j w)) (Eq.symm (e16962 x y z u))) h1))
theorem e18955 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z u)) = w → (K (b z (L z y u)) x) = w :=
  fun h1 => (e13933 x (L z y u) z w (Eq.trans (e13312 x z y u) h1))
theorem e18956 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b x (L x y z)) (L u w v5)) = (a u y (K x (L z w v5))) :=
  (e18955 (L u w v5) y x z (a u y (K x (L z w v5))) (e15575 u w v5 y x z))
theorem e18957 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (L (b x (L x y z)) u w) v5) = (a v5 y (K x (L z u w))) :=
  (e15863 (b x (L x y z)) v5 u w (a v5 y (K x (L z u w))) (e18956 x y z v5 u w))
theorem e18958 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((s y z)*(L z u w)) y)) = (a x u (K z (L w z y))) :=
  (e18954 z u w y x (a x u (K z (L w z y))) (e18957 z u w z y x))
theorem e18959 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((s y z)*(L z u w)) y)) = (a x u (K z w)) :=
  (Eq.trans (e18958 x y z u w) (congrArg (fun j : X => (a x u j)) (e3020 z w y)))
theorem e18960 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (((s x y)*(L y z u))*(a w z (K y u))) = v5 → (x*(T (b x ((s x y)*(L y z u))) w)) = v5 :=
  fun h1 => (e18128 ((s x y)*(L y z u)) w x v5 (Eq.trans (congrArg (fun j : X => (((s x y)*(L y z u))*j)) (e18959 w x y z u)) h1))
theorem e18961 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(y*(b y (L y z u))))*(K (b y (L y z u)) (L w y x))) = (x*(L y z (T u w))) :=
  (Eq.trans (e14273 x y (b y (L y z u)) w) (congrArg (fun j : X => (x*j)) (e18144 y z u w)))
theorem e18962 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(L y z u))*(K (b y (L y z u)) (L w y x))) = (x*(L y z (T u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K (b y (L y z u)) (L w y x)))) (e3 y (L y z u)))) (e18961 x y z u w))
theorem e18963 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(L y z u))*(a w z (K y (L u y x)))) = (x*(L y z (T u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(L y z u))*j)) (e18956 y z u w y x))) (e18962 x y z u w))
theorem e18964 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(L y z u))*(a w z (K y u))) = (x*(L y z (T u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(L y z u))*(a w z j))) (e3020 y u x))) (e18963 x y z u w))
theorem e18965 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(T (b x ((s x y)*(L y z u))) w)) = ((s x y)*(L y z (T u w))) :=
  (e18960 x y z u w ((s x y)*(L y z (T u w))) (e18964 (s x y) y z u w))
theorem e18966 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s x (T y z))*(L (T y z) u w)) = ((s x y)*(L y u (T w z))) :=
  (e18953 x y u w z ((s x y)*(L y u (T w z))) (e18965 x y u w z))
theorem e18967 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(y*(T z u))) (T z u)) = ((s (x*y) z)*(L z y (T x u))) :=
  (e18941 x y (T z u) ((s (x*y) z)*(L z y (T x u))) (e18966 (x*y) z u y x))
theorem e18968 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*(y*(T (b y (L y z u)) w))) (T (b y (L y z u)) w)) = ((s (x*y) (b y (L y z u)))*(L (b y (L y z u)) y x)) :=
  (Eq.trans (e18967 x y (b y (L y z u)) w) (congrArg (fun j : X => ((s (x*y) (b y (L y z u)))*j)) (e18940 y z u x w)))
theorem e18969 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*(y*(T (b y (L y z u)) w))) (T (b y (L y z u)) w)) = (s (x*(y*(b y (L y z u)))) (b y (L y z u))) :=
  (Eq.symm (e12439 (s (x*(y*(b y (L y z u)))) (b y (L y z u))) ((s (x*y) (b y (L y z u)))*(L (b y (L y z u)) y x)) (s (x*(y*(T (b y (L y z u)) w))) (T (b y (L y z u)) w)) (Eq.symm (e5354 x y (b y (L y z u)))) (e18968 x y z u w)))
theorem e18970 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*(y*(T (b y (L y z u)) w))) (T (b y (L y z u)) w)) = (s (x*(L y z u)) (b y (L y z u))) :=
  (Eq.trans (e18969 x y z u w) (congrArg (fun j : X => (s (x*j) (b y (L y z u)))) (e3 y (L y z u))))
theorem e18971 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*(L y z (T u w))) (T (b y (L y z u)) w)) = (s (x*(L y z u)) (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (T (b y (L y z u)) w))) (e18144 y z u w))) (e18970 x y z u w))
theorem e18972 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (b (a x y z) x)) = u → (b (a x y z) (1:X)) = u :=
  fun h1 => (e12442 x (b (a x y z) (1:X)) u (Eq.trans (congrArg (fun j : X => (b x j)) (e17166 x y z)) h1))
theorem e18973 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x y) x (b x (L x z u))) = (a y x (b x (L x z u))) :=
  (Eq.symm (e17023 (L x z u) y x (a (b x y) x (b x (L x z u))) (e18906 x z u y)))
theorem e18974 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*y) (b z y)) (x*z)) = (a x z (b z y)) :=
  (Eq.symm (Eq.trans (e17530 x z (b z y)) (congrArg (fun j : X => (b (s (x*j) (b z y)) (x*z))) (e3 z y))))
theorem e18975 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (T (b y (L y z u)) w)) = (b (s (x*(L y z u)) (b y (L y z u))) (x*y)) :=
  (Eq.trans (e17530 x y (T (b y (L y z u)) w)) (congrArg (fun j : X => (b j (x*y))) (e18970 x y z u w)))
theorem e18976 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (T (b y (L y z u)) w)) = (a x y (b y (L y z u))) :=
  (Eq.symm (e12439 (a x y (b y (L y z u))) (b (s (x*(L y z u)) (b y (L y z u))) (x*y)) (a x y (T (b y (L y z u)) w)) (Eq.symm (e18974 x (L y z u) y)) (e18975 x y z u w)))
theorem e18977 (x y z : X) : x = y → (b z x) = (b z y) :=
  congrArg (fun j : X => b z j)
theorem e18978 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (b (a y z u) (y*z))) = (b x (s (y*(z*u)) u)) :=
  (e18977 (b (a y z u) (y*z)) (s (y*(z*u)) u) x (e17363 y z u))
theorem e18979 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (b (a (b y z) y u) ((s z y)*y))) = (b x (s ((s z y)*(y*u)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (b j ((s z y)*y)))) (e18909 z y u))) (e18978 x (s z y) y u))
theorem e18980 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (b (a (b y z) y u) z)) = (b x (s ((s z y)*(y*u)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (b (a (b y z) y u) j))) (e17 z y))) (e18979 x y z u))
theorem e18981 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x (b (a (b y z) y (T (b y (L y u w)) v5)) z)) = (b x (s ((s z y)*(L y u (T w v5))) (T (b y (L y u w)) v5))) :=
  (Eq.trans (e18980 x y z (T (b y (L y u w)) v5)) (congrArg (fun j : X => (b x (s ((s z y)*j) (T (b y (L y u w)) v5)))) (e18144 y u w v5)))
theorem e18982 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x (b (a (b y z) y (b y (L y u w))) z)) = (b x (s ((s z y)*(L y u (T w v5))) (T (b y (L y u w)) v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (b j z))) (e18976 (b y z) y u w v5))) (e18981 x y z u w v5))
theorem e18983 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x (b (a y z (b z (L z u w))) y)) = (b x (s ((s y z)*(L z u (T w v5))) (T (b z (L z u w)) v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (b j y))) (e18973 z y u w))) (e18982 x z y u w v5))
theorem e18984 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (s ((s x y)*(L y z (T u w))) (T (b y (L y z u)) w))) = (b (a x y (b y (L y z u))) (1:X)) :=
  (Eq.symm (e18972 x y (b y (L y z u)) (b x (s ((s x y)*(L y z (T u w))) (T (b y (L y z u)) w))) (e18983 x x y z u w)))
theorem e18985 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (s ((s x y)*(L y z u)) (b y (L y z u)))) = (b (a x y (b y (L y z u))) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e18971 (s x y) y z u (1:X)))) (e18984 x y z u (1:X)))
theorem e18986 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y (b y (L y z u))) (1:X)) = (a y (b y (L y z u)) x) :=
  (Eq.symm (e12526 (a y (b y (L y z u)) x) (b x (s ((s x y)*(L y z u)) (b y (L y z u)))) (b (a x y (b y (L y z u))) (1:X)) (Eq.symm (e18935 x y z u)) (e18985 x y z u)))
theorem e18987 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x (b x (L x y z)) u) (1:X)) = w → (a u x (b x (L x y z))) = w :=
  fun h1 => (e17109 (a u x (b x (L x y z))) w (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e18986 u x y z)) h1))
theorem e18988 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*y)*(L (b x (L x z u)) w v5)) = (x*(y*(L (b x (L x z u)) w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(L j w v5))) (e17007 x z u y))) (e213 x y (b x (L x z u)) w v5))
theorem e18989 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x y (L (b x (L x z u)) w v5)) = x :=
  (e830 x y (L (b x (L x z u)) w v5) x (e18988 x y z u w v5))
theorem e18990 [Identities X] (x y z u w : X) : (b (L (R x (b (L x y z) u) w) y z) (u*w)) = ((b (L x y z) u)*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (u*w))) (e168 x y z (b (L x y z) u) w))) (e3411 (L x y z) u w))
theorem e18991 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (b (L x y z) (u*(L (b x (L x w v5)) v6 v7))) = ((b (L x y z) u)*(L (b x (L x w v5)) v6 v7)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j y z) (u*(L (b x (L x w v5)) v6 v7)))) (e18989 x (b (L x y z) u) w v5 v6 v7))) (e18990 x y z u (L (b x (L x w v5)) v6 v7)))
theorem e18992 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((b (L x y z) x)*(L (b x (L x u w)) v5 v6)) = (x*(b (L x y z) (L (b x (L x u w)) v5 v6))) :=
  (Eq.symm (e12526 (x*(b (L x y z) (L (b x (L x u w)) v5 v6))) (b (L x y z) (x*(L (b x (L x u w)) v5 v6))) ((b (L x y z) x)*(L (b x (L x u w)) v5 v6)) (Eq.symm (e674 x y z (L (b x (L x u w)) v5 v6))) (e18991 x y z x u w v5 v6)))
theorem e18993 [FlexibleAll X] (x y z : X) : (x*(y*x)) = (z*x) → (x*y) = z :=
  fun h1 => (e18 (x*y) x z (Eq.trans (e12435 x y) h1))
theorem e18994 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x y) z u)*(b x (1:X))) = ((b x (1:X))*(L (s y x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(L j z u))) (e12803 x y))) (e77 (b x (1:X)) (b x y) z u)))
theorem e18995 [Identities X] [FlexibleAll X] (x y : X) : (s (b (b x (1:X)) y) x) = (b (b x (1:X)) (s y x)) :=
  (e12526 (s (b (b x (1:X)) y) x) (T (b x (b (b x (1:X)) y)) (b x (1:X))) (b (b x (1:X)) (s y x)) (Eq.symm (e12803 x (b (b x (1:X)) y))) (e16988 x y))
theorem e18996 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(s y x)) = ((b x y)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e12803 x y))) (e23 (b x (1:X)) (b x y)))
theorem e18997 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(b x (L (x*(s y x)) z u))) = ((b x (L y z u))*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e4153 x y z u)))) (e18996 x (L y z u)))
theorem e18998 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((b x (1:X))*(L (b (b x (1:X)) (s y x)) z u))) = ((b x (L y z u))*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e290 x (s y x) z u)))) (e18997 x y z u))
theorem e18999 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((b x (1:X))*(L (s (b (b x (1:X)) y) x) z u))) = ((b x (L y z u))*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((b x (1:X))*(L j z u)))) (Eq.symm (e18995 x y)))) (e18998 x y z u))
theorem e19000 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((L (b x (b (b x (1:X)) y)) z u)*(b x (1:X)))) = ((b x (L y z u))*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e18994 x (b (b x (1:X)) y) z u)))) (e18999 x y z u))
theorem e19001 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(L (b x (b (b x (1:X)) y)) z u)) = (b x (L y z u)) :=
  (e18993 (b x (1:X)) (L (b x (b (b x (1:X)) y)) z u) (b x (L y z u)) (e19000 x y z u))
theorem e19002 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (1:X))*y)*(L ((b y (1:X))*x) z u)) = ((b x (1:X))*(y*(L (b y x) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*y)*(L j z u))) (e16922 y x))) (e213 (b x (1:X)) y (b y x) z u))
theorem e19003 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (b x y) (1:X))*(b x (1:X)))*(L ((b (b x (1:X)) (1:X))*(b x y)) z u)) = ((b (b x y) (1:X))*((b x (1:X))*(L (b x (b (b x (1:X)) y)) z u))) :=
  (Eq.trans (e19002 (b x y) (b x (1:X)) z u) (congrArg (fun j : X => ((b (b x y) (1:X))*((b x (1:X))*(L j z u)))) (e12783 x y)))
theorem e19004 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*(b x y)) (1:X))*(L ((b (b x (1:X)) (1:X))*(b x y)) z u)) = ((b (b x y) (1:X))*((b x (1:X))*(L (b x (b (b x (1:X)) y)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L ((b (b x (1:X)) (1:X))*(b x y)) z u))) (e13109 (b x y) x))) (e19003 x y z u))
theorem e19005 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x y) (1:X))*((b x (1:X))*(L (b x (b (b x (1:X)) y)) z u))) = ((b y (1:X))*(L ((b (b x (1:X)) (1:X))*(b x y)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*(L ((b (b x (1:X)) (1:X))*(b x y)) z u))) (e3 x y))) (e19004 x y z u)))
theorem e19006 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x y) (1:X))*((b x (1:X))*(L (b x (b (b x (1:X)) y)) z u))) = ((b y (1:X))*(L (x*(b x y)) z u)) :=
  (Eq.trans (e19005 x y z u) (congrArg (fun j : X => ((b y (1:X))*(L (j*(b x y)) z u))) (e12437 x)))
theorem e19007 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x y) (1:X))*((b x (1:X))*(L (b x (b (b x (1:X)) y)) z u))) = ((b y (1:X))*(L y z u)) :=
  (Eq.trans (e19006 x y z u) (congrArg (fun j : X => ((b y (1:X))*(L j z u))) (e3 x y)))
theorem e19008 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x y) (1:X))*((b x (1:X))*(L (b x (b (b x (1:X)) y)) z u))) = (b y (L y z u)) :=
  (Eq.symm (e12439 (b y (L y z u)) ((b y (1:X))*(L y z u)) ((b (b x y) (1:X))*((b x (1:X))*(L (b x (b (b x (1:X)) y)) z u))) (Eq.symm (e16974 y z u)) (e19007 x y z u)))
theorem e19009 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x y) (1:X))*(b x (L y z u))) = (b y (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x y) (1:X))*j)) (e19001 x y z u))) (e19008 x y z u))
theorem e19010 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (L x y z) u (L x w v5)) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e13094 x u w v5))) (e190 x u (L x w v5) y z)))
theorem e19011 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (L x y z) (1:X))*(L x u w)) = (b (L x y z) (L x u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e19010 x u w (b (L x y z) (1:X)) y z))) (e247 (L x y z) (L x u w))))
theorem e19012 [Identities X] [FlexibleAll X] (x y z : X) : ((b (L x y z) (1:X))*x) = (b (L x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e13094 x (b (L x y z) (1:X)) y z))) (e247 (L x y z) x)))
theorem e19013 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) x) ((b (L x y z) (1:X))*u)) = (L (b x u) x (b (L x y z) (1:X))) :=
  (Eq.symm (Eq.trans (e209 x u (b (L x y z) (1:X))) (congrArg (fun j : X => (b j ((b (L x y z) (1:X))*u))) (e19012 x y z))))
theorem e19014 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (b (L x y z) x) (b (L x y z) (L x u w))) = (L (b x (L x u w)) x (b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L x y z) x) j)) (e19011 x y z u w))) (e19013 x y z (L x u w)))
theorem e19015 [Identities X] (x y z u w : X) : (b (b (L x y z) x) (x*((b (L x y z) (1:X))*u))) = w → (L u (b (L x y z) (1:X)) x) = w :=
  fun h1 => (e12499 x (b (L x y z) (1:X)) u w (Eq.trans (congrArg (fun j : X => (b j (x*((b (L x y z) (1:X))*u)))) (e3420 x y z)) h1))
theorem e19016 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (b (L x z u) (1:X))) = x :=
  (e13093 x z u y (b (L x z u) (1:X)) x (e12707 (L x z u) y))
theorem e19017 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) (1:X))*(u*(T x ((b (L x y z) (1:X))*u)))) = (x*((b (L x y z) (1:X))*u)) :=
  (Eq.trans (e3085 (b (L x y z) (1:X)) u x) (congrArg (fun j : X => (j*((b (L x y z) (1:X))*u))) (e19016 x u y z)))
theorem e19018 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) (1:X))*(u*(T x (b (L x y z) u)))) = (x*((b (L x y z) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) (1:X))*(u*j))) (e14155 x (L x y z) u))) (e19017 x y z u))
theorem e19019 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) (1:X))*(u*(T x u))) = (x*((b (L x y z) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) (1:X))*(u*j))) (e17252 x y z u))) (e19018 x y z u))
theorem e19020 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) (1:X))*(x*u)) = (x*((b (L x y z) (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) (1:X))*j)) (e23 u x))) (e19019 x y z u))
theorem e19021 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) x) ((b (L x y z) (1:X))*(x*u))) = (L u x (b (L x y z) (1:X))) :=
  (Eq.symm (Eq.trans (e30 u x (b (L x y z) (1:X))) (congrArg (fun j : X => (b j ((b (L x y z) (1:X))*(x*u)))) (e19012 x y z))))
theorem e19022 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) x) (x*((b (L x y z) (1:X))*u))) = (L u x (b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L x y z) x) j)) (e19020 x y z u))) (e19021 x y z u))
theorem e19023 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b (L y z u) (1:X)) y) = (L x y (b (L y z u) (1:X))) :=
  (e19015 y z u x (L x y (b (L y z u) (1:X))) (e19022 y z u x))
theorem e19024 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (L x y z)) x (b (L x u w) (1:X))) = (b x (L x y z)) :=
  (e12526 (L (b x (L x y z)) x (b (L x u w) (1:X))) (L (b x (L x y z)) (b (L x u w) (1:X)) x) (b x (L x y z)) (Eq.symm (e19023 (b x (L x y z)) x u w)) (e17007 x y z (b (L x u w) (1:X))))
theorem e19025 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (b (L x y z) x) (b (L x y z) (L x u w))) = (b x (L x u w)) :=
  (e12526 (b (b (L x y z) x) (b (L x y z) (L x u w))) (L (b x (L x u w)) x (b (L x y z) (1:X))) (b x (L x u w)) (e19014 x y z u w) (e19024 x u w y z))
theorem e19026 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (1:X)) (L (L y x (b x (1:X))) z u)) = (x*(L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e190 y z u x (b x (1:X))))) (e12778 x (L y z u)))
theorem e19027 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (1:X)) (L ((b x (1:X))*y) z u)) = (x*(L (b x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) (L j z u))) (e12530 x y))) (e19026 x (b x y) z u))
theorem e19028 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b (b (b (L x y z) x) (1:X)) (L ((b (b (L x y z) x) (1:X))*(b (L x y z) (L x u w))) v5 v6)) = ((b (L x y z) x)*(L (b x (L x u w)) v5 v6)) :=
  (Eq.trans (e19027 (b (L x y z) x) (b (L x y z) (L x u w)) v5 v6) (congrArg (fun j : X => ((b (L x y z) x)*(L j v5 v6))) (e19025 x y z u w)))
theorem e19029 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b (b x (L x y z)) (L ((b (b (L x y z) x) (1:X))*(b (L x y z) (L x u w))) v5 v6)) = ((b (L x y z) x)*(L (b x (L x u w)) v5 v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L ((b (b (L x y z) x) (1:X))*(b (L x y z) (L x u w))) v5 v6))) (e17008 x y z))) (e19028 x y z u w v5 v6))
theorem e19030 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b (b x (L x y z)) (L (b x (L x u w)) v5 v6)) = ((b (L x y z) x)*(L (b x (L x u w)) v5 v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (L x y z)) (L j v5 v6))) (e19009 (L x y z) x u w))) (e19029 x y z u w v5 v6))
theorem e19031 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (b x (L x y z)) (b u ((s u x)*(L x w v5)))) = ((b (L x y z) x)*(L (b x (L x w v5)) x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (L x y z)) j)) (e16962 x w v5 u))) (e19030 x y z w v5 x u))
theorem e19032 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (b x (L x y z)) (b u ((s u x)*(L x w v5)))) = (x*(b (L x y z) (L (b x (L x w v5)) x u))) :=
  (Eq.symm (e12439 (x*(b (L x y z) (L (b x (L x w v5)) x u))) ((b (L x y z) x)*(L (b x (L x w v5)) x u)) (b (b x (L x y z)) (b u ((s u x)*(L x w v5)))) (Eq.symm (e18992 x y z w v5 x u)) (e19031 x y z u w v5)))
theorem e19033 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((L x y z)*(b x u)) u) = (b u ((s u x)*(L x y z))) :=
  (e19 (b u ((s u x)*(L x y z))) u ((L x y z)*(b x u)) (e18033 u x y z))
theorem e19034 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) (s (b x (y*z)) z)) = (a x (b x y) z) :=
  (Eq.symm (Eq.trans (e13211 x (b x y) z) (congrArg (fun j : X => (b (b x y) (s (b x (j*z)) z))) (e3 x y))))
theorem e19035 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (s ((L x y z)*(b x u)) u)) = (a x (b x (L x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (L x y z)) (s j u))) (e7468 x y z u))) (e19034 x (L x y z) u))
theorem e19036 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (b u ((s u x)*(L x y z)))) = (a x (b x (L x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (L x y z)) j)) (e19033 x y z u))) (e19035 x y z u))
theorem e19037 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (L x y z) (L (b x (L x y z)) x u))) = (a x (b x (L x y z)) u) :=
  (e12526 (x*(b (L x y z) (L (b x (L x y z)) x u))) (b (b x (L x y z)) (b u ((s u x)*(L x y z)))) (a x (b x (L x y z)) u) (Eq.symm (e19032 x y z u y z)) (e19036 x y z u))
theorem e19038 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x (b x (L x y z)) (b (L x u w) v5)) = (x*(b (L x y z) (L (b x (L x y z)) x v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (L x y z) j))) (e17354 x y z u w v5))) (e19037 x y z (b (L x u w) v5))))
theorem e19039 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x (b x (L x y z)) (b (L x u w) v5)) = (a x (b x (L x y z)) v5) :=
  (Eq.symm (e12439 (a x (b x (L x y z)) v5) (x*(b (L x y z) (L (b x (L x y z)) x v5))) (a x (b x (L x y z)) (b (L x u w) v5)) (Eq.symm (e19037 x y z v5)) (e19038 x y z u w v5)))
theorem e19040 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (L x y z))*x) (x*((b x (L x y z))*u))) = (L u x (b x (L x y z))) :=
  (Eq.symm (Eq.trans (e30 u x (b x (L x y z))) (congrArg (fun j : X => (b ((b x (L x y z))*x) j)) (e18276 x y z u))))
theorem e19041 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (x*((b x (L x y z))*u))) = (L u x (b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*((b x (L x y z))*u)))) (e6688 x y z))) (e19040 x y z u))
theorem e19042 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (L x y z) ((b x (L x y z))*u))) = (L u x (b x (L x y z))) :=
  (e12526 (x*(b (L x y z) ((b x (L x y z))*u))) (b (L x y z) (x*((b x (L x y z))*u))) (L u x (b x (L x y z))) (Eq.symm (e674 x y z ((b x (L x y z))*u))) (e19041 x y z u))
theorem e19043 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (x*u)) = (x*(b (b x (L x y z)) u)) :=
  (e12425 (b x (L x y z)) (b (b x (L x y z)) (x*u)) (x*((b x (L x y z))*(b (b x (L x y z)) u))) (x*(b (b x (L x y z)) u)) (e415 (b x (L x y z)) x u (b x (L x y z))) (e18276 x y z (b (b x (L x y z)) u)))
theorem e19044 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*y) (b x (L x z u))) = (x*(s y (b x (L x z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e17007 x z u (s y (b x (L x z u)))))) (e1577 x y (b x (L x z u))))
theorem e19045 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(L u z (K x y))) = (u*(b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (e16823 u x z y))) (e18891 x y z u))
theorem e19046 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y (K z u))*(b u (L u z y))) = ((b u (L u z y))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b u (L u z y))*j)) (e18131 x y z u))) (e19045 u z y (L x y (K z u)))))
theorem e19047 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) z) = u → (T (T (y*x) z) y) = u :=
  fun h1 => (e12472 (y*x) y z u (Eq.trans (congrArg (fun j : X => (T j z)) (e12464 y x)) h1))
theorem e19048 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*((T u (L x y z))*x)) = ((u*(L x y z))*x) :=
  (Eq.symm (e17073 (L x y z) u x ((L x y z)*((T u (L x y z))*x)) (e17878 x y z (T u (L x y z)))))
theorem e19049 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L x y z)*u) = ((w*(L x y z))*x) → ((T w (L x y z))*x) = u :=
  fun h1 => (e24 (L x y z) ((T w (L x y z))*x) u (Eq.trans (e19048 x y z w) (Eq.symm h1)))
theorem e19050 [Identities X] (x y z u : X) : ((L x y z)*(T (u*x) (L x y z))) = ((u*(L x y z))*x) :=
  (e12439 ((L x y z)*(T (u*x) (L x y z))) ((u*x)*(L x y z)) ((u*(L x y z))*x) (e23 (L x y z) (u*x)) (e172 u x y z))
theorem e19051 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (L y z u)) = ((T x (L y z u))*y) :=
  (Eq.symm (e19049 y z u (T (x*y) (L y z u)) x (e19050 y z u x)))
theorem e19052 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T (x*y) (L x z u)) x) = ((T y (L x z u))*x) :=
  (e19047 y x (L x z u) ((T y (L x z u))*x) (e19051 y x z u))
theorem e19053 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (L x z u)) = (x*(T y (L x z u))) :=
  (Eq.symm (e15241 (T (x*y) (L x z u)) x (T y (L x z u)) (e19052 x y z u)))
theorem e19054 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (L (b y (1:X)) z u)) = ((T x (L (b y (1:X)) z u))*y) :=
  (Eq.symm (e16894 y x (L (b y (1:X)) z u) (T (x*y) (L (b y (1:X)) z u)) (e19053 (b y (1:X)) (x*y) z u)))
theorem e19055 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*y) (b x (1:X)) (K z u)) = (T (y*x) (L (b x (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) (K z u))) (e15093 y x))) (e15524 (y*x) (b x (1:X)) z u))
theorem e19056 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (L (b y (1:X)) z u)) = (L (y*x) u (K z y)) :=
  (Eq.symm (e18622 (y*x) y z u (T (x*y) (L (b y (1:X)) z u)) (e19055 y x z u)))
theorem e19057 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (L (b y (1:X)) z u))*y) = (L (y*x) u (K z y)) :=
  (e12526 ((T x (L (b y (1:X)) z u))*y) (T (x*y) (L (b y (1:X)) z u)) (L (y*x) u (K z y)) (Eq.symm (e19054 x y z u)) (e19056 x y z u))
theorem e19058 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a x z (K u w))) = ((T x (a w z u))*y) :=
  (Eq.symm (e16827 x z u w y ((x*y)*(a x z (K u w))) (e13394 x z u w (x*y))))
theorem e19059 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s (x*y) (a (K y x) z u)) (y*x)) = ((K y x)*(a (K y x) z u)) :=
  (Eq.symm (e12439 ((K y x)*(a (K y x) z u)) ((a (K y x) z u)*(K y x)) (b (s (x*y) (a (K y x) z u)) (y*x)) (Eq.symm (e8514 (K y x) z u)) (e13822 x y (a (K y x) z u))))
theorem e19060 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s (x*y) (a y z (K u x))) (y*x)) = ((K y x)*(a (K y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*y) j) (y*x))) (e9065 y x z u))) (e19059 x y z u))
theorem e19061 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*y)*(a x z (K u y))) (y*x)) = ((K y x)*(a (K y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*x))) (e14543 (x*y) y z u x))) (e19060 x y z u))
theorem e19062 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((T x (a y z u))*y) (y*x)) = ((K y x)*(a (K y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*x))) (e19058 x y z u y))) (e19061 x y z u))
theorem e19063 [Identities X] (x y z u : X) : ((K x (y*z))*(K z y)) = u → (b (T (y*z) x) (z*y)) = u :=
  fun h1 => (e14019 x (y*z) (z*y) u (Eq.trans (congrArg (fun j : X => ((K x (y*z))*j)) (Eq.symm (e5 z y))) h1))
theorem e19064 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (u*x))) = (a z y (K u x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a z y j)) (e16869 u x))) (e9066 z y (u*x) x)))
theorem e19065 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*w) = (w*(a (K u z) y x)) :=
  (Eq.trans (e13394 x y z u w) (congrArg (fun j : X => (w*j)) (Eq.symm (e12608 u z y x))))
theorem e19066 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z (u*x)))*w) = (w*(a (K x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (Eq.symm (e19064 x y z u)))) (e19065 z y u x w))
theorem e19067 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K (a x y z) (u*x))*w) = (w*(a (K x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e12590 x y z (u*x)))) (e19066 x y z u w))
theorem e19068 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T (x*y) (a y z u)) (y*x)) = ((K y x)*(a (K y x) z u)) :=
  (e19063 (a y z u) x y ((K y x)*(a (K y x) z u)) (e19067 y z u x (K y x)))
theorem e19069 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (a y z u)) = ((T x (a y z u))*y) :=
  (Eq.symm (e16899 ((T x (a y z u))*y) (y*x) ((K y x)*(a (K y x) z u)) (T (x*y) (a y z u)) (e19062 x y z u) (e19068 x y z u)))
theorem e19070 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (a y z u)) = ((L x (K y u) z)*y) :=
  (Eq.trans (e19069 x y z u) (congrArg (fun j : X => (j*y)) (Eq.symm (e16822 x y u z))))
theorem e19071 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*y) (K y z) u) = ((L x (K y z) u)*y) :=
  (e12526 (L (x*y) (K y z) u) (T (x*y) (a y u z)) ((L x (K y z) u)*y) (e16822 (x*y) y z u) (e19070 x y u z))
theorem e19072 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*y) (K y z) u) = ((L x z (K y u))*y) :=
  (Eq.trans (e19071 x y z u) (congrArg (fun j : X => (j*y)) (e16823 x y z u)))
theorem e19073 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*y) z (K y u)) = ((L x z (K y u))*y) :=
  (e18419 (x*y) y z u ((L x z (K y u))*y) (e19072 x y z u))
theorem e19074 (x y z u : X) : (x*(L y (b z x) z)) = u → (z*((b z x)*y)) = u :=
  fun h1 => (e12609 x (z*((b z x)*y)) u (Eq.trans (congrArg (fun j : X => (x*j)) (e1253 x z y)) h1))
theorem e19075 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L x y z)*(T (L u (b w (L x y z)) w) x)) = (T (w*((b w (L x y z))*u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e217 (L x y z) u w))) (e17916 x y z (L u (b w (L x y z)) w))))
theorem e19076 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L x y z)*(L (T u x) (b w (L x y z)) w)) = (T (w*((b w (L x y z))*u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (Eq.symm (e41 u x (b w (L x y z)) w)))) (e19075 x y z u w))
theorem e19077 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (x*((b x (L y z u))*w)) y) = (x*((b x (L y z u))*(T w y))) :=
  (Eq.symm (e19074 (L y z u) (T w y) x (T (x*((b x (L y z u))*w)) y) (e19076 y z u w x)))
theorem e19078 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((b x (L x y z))*(T u x))) = ((b x (L x y z))*(u*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (e23 x u))) (e18276 x y z (T u x))))
theorem e19079 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*((b x (L x y z))*u)) x) = ((b x (L x y z))*(u*x)) :=
  (e12526 (T (x*((b x (L x y z))*u)) x) (x*((b x (L x y z))*(T u x))) ((b x (L x y z))*(u*x)) (e19077 x x y z u) (e19078 x y z u))
theorem e19080 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (L x y z))*u)*x) = ((b x (L x y z))*(u*x)) :=
  (e12581 x ((b x (L x y z))*u) ((b x (L x y z))*(u*x)) (e19079 x y z u))
theorem e19081 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*((L u z (K x y))*x)) = ((u*(b x (L x y z)))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e19045 x y z u))) (e19080 x y z (L u z (K x y)))))
theorem e19082 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(L (u*x) z (K x y))) = ((u*(b x (L x y z)))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (Eq.symm (e19073 u x z y)))) (e19081 x y z u))
theorem e19083 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b y (L y z u)))*y) = ((x*y)*(b y (L y z u))) :=
  (Eq.symm (e12526 ((x*y)*(b y (L y z u))) ((b y (L y z u))*(L (x*y) u (K y z))) ((x*(b y (L y z u)))*y) (Eq.symm (e19045 y z u (x*y))) (e19082 y z u x)))
theorem e19084 [Identities X] [FlexibleAll X] (x y z u : X) : (((T x (b (b y (L y z u)) (b y (1:X))))*(b y (L y z u)))*y) = ((y*(b y (L y z u)))*(R x y (b y (L y z u)))) :=
  (Eq.symm (e12439 ((y*(b y (L y z u)))*(R x y (b y (L y z u)))) (((T x (b (b y (L y z u)) (b y (1:X))))*y)*(b y (L y z u))) (((T x (b (b y (L y z u)) (b y (1:X))))*(b y (L y z u)))*y) (Eq.symm (e18718 x (b y (L y z u)) y)) (e19083 (T x (b (b y (L y z u)) (b y (1:X)))) y z u)))
theorem e19085 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) = (((T u (b (L x y z) (1:X)))*(b x (L x y z)))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((T u j)*(b x (L x y z)))*x)) (e5923 x y z))) (e19084 u x y z)))
theorem e19086 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) = (((T u (L (b x (1:X)) y z))*(b x (L x y z)))*x) :=
  (Eq.trans (e19085 x y z u) (congrArg (fun j : X => ((j*(b x (L x y z)))*x)) (Eq.symm (e16951 u x y z))))
theorem e19087 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) = (((T u (L (b x (1:X)) y z))*x)*(b x (L x y z))) :=
  (Eq.symm (e12439 (((T u (L (b x (1:X)) y z))*x)*(b x (L x y z))) (((T u (L (b x (1:X)) y z))*(b x (L x y z)))*x) ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) (Eq.symm (e19083 (T u (L (b x (1:X)) y z)) x y z)) (e19086 x y z u)))
theorem e19088 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) = ((L (x*u) z (K y x))*(b x (L x y z))) :=
  (Eq.trans (e19087 x y z u) (congrArg (fun j : X => (j*(b x (L x y z)))) (e19057 u x y z)))
theorem e19089 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) = ((b x (L x y z))*(x*u)) :=
  (Eq.symm (e12439 ((b x (L x y z))*(x*u)) ((L (x*u) z (K y x))*(b x (L x y z))) ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) (Eq.symm (e19046 (x*u) z y x)) (e19088 x y z u)))
theorem e19090 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) = (x*((b x (L x y z))*u)) :=
  (Eq.symm (e12439 (x*((b x (L x y z))*u)) ((b x (L x y z))*(x*u)) ((x*(b x (L x y z)))*(R u x (b x (L x y z)))) (Eq.symm (e18276 x y z u)) (e19089 x y z u)))
theorem e19091 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(R u x (b x (L x y z)))) = (x*((b x (L x y z))*u)) :=
  (e13711 x (L x y z) (R u x (b x (L x y z))) (x*((b x (L x y z))*u)) (e19090 x y z u))
theorem e19092 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (L x y z) (u*(b x (L x w v5)))) = ((b (L x y z) u)*(b x (L x w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j y z) (u*(b x (L x w v5))))) (e18269 x (b (L x y z) u) w v5))) (e18990 x y z u (b x (L x w v5))))
theorem e19093 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((L x y z)*(R (b (x*(b x (L x y z))) (u*(b x (L x y z)))) x (b x (L x y z)))) (b x (L x y z))) = (b (b x (L x y z)) (x*((b x (L x y z))*(b (x*(b x (L x y z))) ((b x (L x y z))*u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (L x y z)))) (Eq.symm (e19091 x y z (b (x*(b x (L x y z))) (u*(b x (L x y z)))))))) (e17713 x (b x (L x y z)) u))
theorem e19094 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (x*((b x (L x y z))*(b (x*(b x (L x y z))) ((b x (L x y z))*u))))) = (s ((L x y z)*(R (b (L x y z) (u*(b x (L x y z)))) x (b x (L x y z)))) (b x (L x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((L x y z)*(R (b j (u*(b x (L x y z)))) x (b x (L x y z)))) (b x (L x y z)))) (e3 x (L x y z)))) (e19093 x y z u)))
theorem e19095 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (x*((b x (L x y z))*(b (x*(b x (L x y z))) ((b x (L x y z))*u))))) = (s ((L x y z)*(R ((b (L x y z) u)*(b x (L x y z))) x (b x (L x y z)))) (b x (L x y z))) :=
  (Eq.trans (e19094 x y z u) (congrArg (fun j : X => (s ((L x y z)*(R j x (b x (L x y z)))) (b x (L x y z)))) (e19092 x y z u y z)))
theorem e19096 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (x*((b x (L x y z))*(b (x*(b x (L x y z))) ((b x (L x y z))*u))))) = (s (x*((b x (L x y z))*((b (L x y z) u)*(b x (L x y z))))) (b x (L x y z))) :=
  (Eq.trans (e19095 x y z u) (congrArg (fun j : X => (s j (b x (L x y z)))) (e19091 x y z ((b (L x y z) u)*(b x (L x y z))))))
theorem e19097 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (x*((b x (L x y z))*(b (x*(b x (L x y z))) ((b x (L x y z))*u))))) = (x*(s ((b x (L x y z))*((b (L x y z) u)*(b x (L x y z)))) (b x (L x y z)))) :=
  (Eq.symm (e12439 (x*(s ((b x (L x y z))*((b (L x y z) u)*(b x (L x y z)))) (b x (L x y z)))) (s (x*((b x (L x y z))*((b (L x y z) u)*(b x (L x y z))))) (b x (L x y z))) (b (b x (L x y z)) (x*((b x (L x y z))*(b (x*(b x (L x y z))) ((b x (L x y z))*u))))) (Eq.symm (e19044 x ((b x (L x y z))*((b (L x y z) u)*(b x (L x y z)))) y z)) (e19096 x y z u)))
theorem e19098 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (x*((b x (L x y z))*(b (x*(b x (L x y z))) ((b x (L x y z))*u))))) = (x*((b x (L x y z))*(s ((b (L x y z) u)*(b x (L x y z))) (b x (L x y z))))) :=
  (Eq.trans (e19097 x y z u) (congrArg (fun j : X => (x*j)) (e13232 (b x (L x y z)) ((b (L x y z) u)*(b x (L x y z))))))
theorem e19099 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (x*((b x (L x y z))*(b (x*(b x (L x y z))) ((b x (L x y z))*u))))) = (x*((b x (L x y z))*(b (L x y z) u))) :=
  (Eq.trans (e19098 x y z u) (congrArg (fun j : X => (x*((b x (L x y z))*j))) (e15 (b (L x y z) u) (b x (L x y z)))))
theorem e19100 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (x*((b x (L x y z))*(b (L x y z) ((b x (L x y z))*u))))) = (x*((b x (L x y z))*(b (L x y z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (L x y z)) (x*((b x (L x y z))*(b j ((b x (L x y z))*u)))))) (e3 x (L x y z)))) (e19099 x y z u))
theorem e19101 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (b x (L x y z)) ((b x (L x y z))*(b (L x y z) ((b x (L x y z))*u))))) = (x*((b x (L x y z))*(b (L x y z) u))) :=
  (e12526 (x*(b (b x (L x y z)) ((b x (L x y z))*(b (L x y z) ((b x (L x y z))*u))))) (b (b x (L x y z)) (x*((b x (L x y z))*(b (L x y z) ((b x (L x y z))*u))))) (x*((b x (L x y z))*(b (L x y z) u))) (Eq.symm (e19043 x y z ((b x (L x y z))*(b (L x y z) ((b x (L x y z))*u))))) (e19100 x y z u))
theorem e19102 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (L x y z) ((b x (L x y z))*u))) = (x*((b x (L x y z))*(b (L x y z) u))) :=
  (e12649 x (b x (L x y z)) (b (L x y z) ((b x (L x y z))*u)) (x*((b x (L x y z))*(b (L x y z) u))) (e19101 x y z u))
theorem e19103 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((b x (L x y z))*(b (L x y z) u))) = (L u x (b x (L x y z))) :=
  (Eq.symm (e12526 (L u x (b x (L x y z))) (x*(b (L x y z) ((b x (L x y z))*u))) (x*((b x (L x y z))*(b (L x y z) u))) (Eq.symm (e19042 x y z u)) (e19102 x y z u)))
theorem e19104 (x y z : X) : (a x (b x y) (b (x*(b x y)) z)) = (b (x*((b x y)*(b y z))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((b x y)*(b j z))) z)) (e3 x y))) (e15558 x (b x y) z)))
theorem e19105 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (L x y z)) (b (x*(b x (L x y z))) u)) = (b (L u x (b x (L x y z))) u) :=
  (Eq.trans (e19104 x (L x y z) u) (congrArg (fun j : X => (b j u)) (e19103 x y z u)))
theorem e19106 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (L x y z)) (b (L x y z) u)) = (b (L u x (b x (L x y z))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (L x y z)) (b j u))) (e3 x (L x y z)))) (e19105 x y z u))
theorem e19107 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y (b y (L y z u))) x) = (a y (b y (L y z u)) x) :=
  (Eq.symm (e12526 (a y (b y (L y z u)) x) (a y (b y (L y z u)) (b (L y z u) x)) (b (L x y (b y (L y z u))) x) (Eq.symm (e19039 y z u z u x)) (e19106 y z u x)))
theorem e19108 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (b x (L x y z)) u) (1:X)) = (b u (L u x (b x (L x y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e19107 u x y z))) (e17008 u x (b x (L x y z))))
theorem e19109 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (L x y (b y (L y z u)))) = (a x y (b y (L y z u))) :=
  (Eq.symm (e18987 y z u x (b x (L x y (b y (L y z u)))) (e19108 y z u x)))
theorem e19110 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b (b y (L y z u)) (s (b y (L y z u)) y))*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x)))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (Eq.symm (e18925 x (b y (L y z u)) y)))) (e19109 (s x y) y z u))
theorem e19111 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b (b y (L y z u)) (b y (s (L y z u) y)))*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x)))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*((b (b y (L y z u)) j)*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x))))) (e12876 y (L y z u)))) (e19110 x y z u))
theorem e19112 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b (b y (L y z u)) (b y (b y (L y z u))))*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x)))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*((b (b y (L y z u)) (b y j))*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x))))) (e9021 y z u))) (e19111 x y z u))
theorem e19113 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b (L y z u) (b y (L y z u)))*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x)))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*(j*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x))))) (e18911 y (L y z u)))) (e19112 x y z u))
theorem e19114 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b y (1:X))*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x)))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*(j*(a ((b y (L y z u))*y) (b (b y (L y z u)) (b y (b y (L y z u)))) x))))) (e324 y z u))) (e19113 x y z u))
theorem e19115 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b y (1:X))*(a (L y z u) (b (b y (L y z u)) (b y (b y (L y z u)))) x)))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*((b y (1:X))*(a j (b (b y (L y z u)) (b y (b y (L y z u)))) x))))) (e6688 y z u))) (e19114 x y z u))
theorem e19116 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b y (1:X))*(a (L y z u) (b (L y z u) (b y (L y z u))) x)))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*((b y (1:X))*(a (L y z u) j x))))) (e18911 y (L y z u)))) (e19115 x y z u))
theorem e19117 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b y (1:X))*(a (L y z u) (b y (1:X)) x)))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*((b y (1:X))*(a (L y z u) j x))))) (e324 y z u))) (e19116 x y z u))
theorem e19118 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*((b y (1:X))*(a x y (L y z u))))) = (a (s x y) y (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*((b y (1:X))*j)))) (e18910 y z u x))) (e19117 x y z u))
theorem e19119 [Identities X] [FlexibleAll X] (x y z u : X) : (a (s x y) y (b y (L y z u))) = (b (s x y) (x*(b (L y y (L x z u)) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*j))) (e18859 y (1:X) x z u))) (e19118 x y z u)))
theorem e19120 [Identities X] [FlexibleAll X] (x y z u : X) : (a (s x y) y (b y (L y z u))) = (b (s x y) (x*(L (b y (1:X)) y (L x z u)))) :=
  (Eq.trans (e19119 x y z u) (congrArg (fun j : X => (b (s x y) (x*j))) (Eq.symm (e17398 y (L x z u)))))
theorem e19121 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x y) x (b x (L x z u))) = (b (s y x) (y*(L (b x (1:X)) x (L y z u)))) :=
  (e12526 (a (b x y) x (b x (L x z u))) (a (s y x) x (b x (L x z u))) (b (s y x) (y*(L (b x (1:X)) x (L y z u)))) (Eq.symm (e18909 y x (b x (L x z u)))) (e19120 y x z u))
theorem e19122 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (x*(L (b y (1:X)) y (L x z u)))) = (a x y (b y (L y z u))) :=
  (Eq.symm (e18907 y x z u (b (s x y) (x*(L (b y (1:X)) y (L x z u)))) (e19121 y x z u)))
theorem e19123 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) = (a y x (b x (L x z u))) :=
  (e12526 (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) (b (s y x) (y*(L (b x (1:X)) x (L y z u)))) (a y x (b x (L x z u))) (e18870 x y z u) (e19122 y x z u))
theorem e19124 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (((b x (1:X))*y)*(L (a y x x) z u))) = (a y x (b x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) (((b x (1:X))*y)*(L j z u)))) (e17489 x y))) (e19123 x y z u))
theorem e19125 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (((b x (1:X))*y)*(a y x (L x z u)))) = (a y x (b x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) (((b x (1:X))*y)*j))) (Eq.symm (e18815 y x z u)))) (e19124 x y z u))
theorem e19126 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) = (a y x (b x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e18769 x y y z u))) (e19125 x y z u))
theorem e19127 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (b y (L y z u))) = (a (a x y y) z u) :=
  (Eq.symm (e12526 (a (a x y y) z u) (b (b y x) ((L (b y (1:X)) y (L x z u))*x)) (a x y (b y (L y z u))) (Eq.symm (e18814 y x z u)) (e19126 y x z u)))
theorem e19128 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x y y) z (L (b z (1:X)) z u)) = (a x y (b y (L y z (b z (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (b y j))) (e18711 y z u))) (e19127 x y z (L (b z (1:X)) z u))))
theorem e19129 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x y y) z (L (b z (1:X)) z u)) = (a x y (a z z y)) :=
  (Eq.trans (e19128 x y z u) (congrArg (fun j : X => (a x y j)) (e18064 y z)))
theorem e19130 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (a y z z) x u)) = (a y z (a x x z)) :=
  (e12526 (a x x (L (a y z z) x u)) (a (a y z z) x (L (b x (1:X)) x u)) (a y z (a x x z)) (Eq.symm (e18653 (a y z z) x x u)) (e19129 y z x u))
theorem e19131 [Identities X] (x y z u w : X) : ((L x y z)*u) = (x*w) → ((L x y z)*(b x u)) = w :=
  fun h1 => (e24 x ((L x y z)*(b x u)) w (Eq.trans (e3884 x y z u) h1))
theorem e19132 [Identities X] [FlexibleAll X] (x y : X) : (L x x (b y (1:X))) = (b (a x x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x x j) x)) (e12437 y))) (e17215 x (b y (1:X)))))
theorem e19133 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b (b y x) (1:X))) = (a x x y) :=
  (Eq.symm (e12439 (a x x y) (a y x (b x (1:X))) (a x x (b (b y x) (1:X))) (Eq.symm (e17036 y x)) (e17577 x y)))
theorem e19134 [Identities X] [FlexibleAll X] (x y : X) : (L x x (b y x)) = (b (a x x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e19133 x y))) (e17215 x (b y x))))
theorem e19135 [Identities X] [FlexibleAll X] (x y : X) : (L x x (b y (1:X))) = (L x x (b y x)) :=
  (e12439 (L x x (b y (1:X))) (b (a x x y) x) (L x x (b y x)) (e19132 x y) (e19134 x y))
theorem e19136 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x (b y (1:X)))*z) = ((L x x (b y x))*z) :=
  (e20 (L x x (b y (1:X))) (L x x (b y x)) z (e19135 x y))
theorem e19137 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x (b y (1:X)))*z) = (x*((a y x x)*z)) :=
  (e12526 ((L x x (b y (1:X)))*z) ((L x x (b y x))*z) (x*((a y x x)*z)) (e19136 x y z) (e17808 x y z))
theorem e19138 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x (b y (1:X)))*(b x z)) = ((a y x x)*z) :=
  (e19131 x x (b y (1:X)) z ((a y x x)*z) (e19137 x y z))
theorem e19139 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (b (s y z) (1:X))) = (L x x (b (b z y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x x j)) (e14834 y z))) (e17874 x (b (s y z) (1:X)) y)))
theorem e19140 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x x (b (s (T x y) z) (1:X)))*u) = ((L x x (z*(K y x)))*u) :=
  (Eq.trans (e19136 x (s (T x y) z) u) (congrArg (fun j : X => ((L x x j)*u)) (e12938 x y z)))
theorem e19141 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x x (b (b y (T x z)) (1:X)))*u) = ((L x x (y*(K z x)))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e19139 x (T x z) y))) (e19140 x z y u))
theorem e19142 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x x (b (b y (T x z)) (1:X)))*u) = ((L x x y)*u) :=
  (Eq.trans (e19141 x y z u) (congrArg (fun j : X => (j*u)) (e16841 x x y z)))
theorem e19143 [Identities X] [FlexibleAll X] (x y z u : X) : ((a (b x (T y z)) y y)*u) = ((L y y x)*(b y u)) :=
  (e12526 ((a (b x (T y z)) y y)*u) ((L y y (b (b x (T y z)) (1:X)))*(b y u)) ((L y y x)*(b y u)) (Eq.symm (e19138 y (b x (T y z)) u)) (e19142 y x z (b y u)))
theorem e19144 [Identities X] [FlexibleAll X] (x y z : X) : ((a (b x y) y y)*z) = ((L y y x)*(b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (b x j) y y)*z)) (e14 y))) (e19143 x y y z))
theorem e19145 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x y)*(b x z)) = ((a x x y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e17579 y x))) (e19144 y x z)))
theorem e19146 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L y x z)) = (b z ((a x x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b z j)) (e19145 x y z))) (e17784 z x y)))
theorem e19147 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L y x z)) = (T (a x x y) z) :=
  (Eq.symm (e12439 (T (a x x y) z) (b z ((a x x y)*z)) (a x x (L y x z)) (e13 (a x x y) z) (e19146 x y z)))
theorem e19148 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L y x z)) = (a x x y) :=
  (Eq.symm (e12439 (a x x y) (T (a x x y) z) (a x x (L y x z)) (Eq.symm (e17208 x y z)) (e19147 x y z)))
theorem e19149 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a x x (L y x z))) = (L x x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e19148 x y z)))) (e17217 x y))
theorem e19150 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a y z (a x x z))) = (L x x (a y z z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e19130 x y z (1:X)))) (e19149 x (a y z z) (1:X)))
theorem e19151 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) x) (1:X)) = u → (b x (L x y z)) = u :=
  fun h1 => (e17109 (b x (L x y z)) u (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e5925 x y z)) h1))
theorem e19152 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y (x*y)) (1:X)) = z → (b (x*y) (L (x*y) y x)) = z :=
  fun h1 => (e19151 (x*y) y x z (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e17282 x y)) h1))
theorem e19153 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (s x y)) z) = (a x (b x (b y x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j z)) (e12748 x y))) (e14871 x (b x (s x y)) z)))
theorem e19154 [Identities X] [FlexibleAll X] (x y : X) : (a x (b (x*y) x) (x*y)) = (b (x*y) (L (x*y) y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (L (x*y) j x))) (e9 x y))) (e17297 (x*y) x)))
theorem e19155 [Identities X] [FlexibleAll X] (x y : X) : (a x (b (x*y) x) (x*y)) = (b (a x y (x*y)) (1:X)) :=
  (Eq.symm (e12439 (b (a x y (x*y)) (1:X)) (b (x*y) (L (x*y) y x)) (a x (b (x*y) x) (x*y)) (Eq.symm (e17283 x y)) (e19154 x y)))
theorem e19156 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (s x y)) (x*y)) = (b (a x y (x*y)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (x*y))) (e12760 x y))) (e19155 x y))
theorem e19157 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (b y x)) (x*y)) = (b (a x y (x*y)) (1:X)) :=
  (e12526 (a x (b x (b y x)) (x*y)) (a x (b x (s x y)) (x*y)) (b (a x y (x*y)) (1:X)) (Eq.symm (e19153 x y (x*y))) (e19156 x y))
theorem e19158 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x y) ((b y x)*z)) = (b x ((s x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e12517 y x z))) (e4992 x y ((b y x)*z))))
theorem e19159 [Identities X] (x y z u : X) : (b (T x y) (b x z)) = u → (b x (b (T x y) z)) = u :=
  fun h1 => (e12442 (T x y) (b x (b (T x y) z)) u (Eq.trans (congrArg (fun j : X => (b (T x y) j)) (e13758 x y z)) h1))
theorem e19160 [Identities X] [FlexibleAll X] (x y : X) : ((s x y)*(x*y)) = ((b y x)*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y x)*j)) (e2881 y x))) (e12516 y x (x*y))))
theorem e19161 [Identities X] [FlexibleAll X] (x y : X) : (T x y) = ((b x (s x y))*(x*y)) :=
  (Eq.symm (e12802 (T x y) (x*y) (b x (s x y)) (e13060 x y)))
theorem e19162 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) (b x ((s x y)*(x*y)))) = (a x (b x (s x y)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x ((s x y)*(x*y))))) (Eq.symm (e19161 x y)))) (e15073 x (s x y) (x*y)))
theorem e19163 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) (b x ((b y x)*(y*x)))) = (a x (b x (s x y)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (b x j))) (e19160 x y))) (e19162 x y))
theorem e19164 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (T x y) ((b y x)*(y*x)))) = (a x (b x (s x y)) (x*y)) :=
  (e19159 x y ((b y x)*(y*x)) (a x (b x (s x y)) (x*y)) (e19163 x y))
theorem e19165 [Identities X] [FlexibleAll X] (x y : X) : (b x (b x ((s x y)*(y*x)))) = (a x (b x (s x y)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e19158 x y (y*x)))) (e19164 x y))
theorem e19166 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (s x y)) (x*y)) = (b x (L x y (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e14668 x y x))) (e19165 x y)))
theorem e19167 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (b y x)) (x*y)) = (b x (L x y (b y x))) :=
  (e12526 (a x (b x (b y x)) (x*y)) (a x (b x (s x y)) (x*y)) (b x (L x y (b y x))) (Eq.symm (e19153 x y (x*y))) (e19166 x y))
theorem e19168 (x y z : X) : (x*(K y y)) = z → x = z :=
  fun h1 => (e18 x (K y y) z (Eq.trans h1 (Eq.symm (e15563 z y))))
theorem e19169 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b y (1:X)) (b (b y (1:X)) (b x (1:X)))) = (a y (b y (1:X)) x) :=
  (Eq.symm (e12439 (a y (b y (1:X)) x) (a (b x (1:X)) y (b y (1:X))) (a (b x (1:X)) (b y (1:X)) (b (b y (1:X)) (b x (1:X)))) (Eq.symm (e17153 x y)) (e17194 (b x (1:X)) y)))
theorem e19170 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b y (1:X)) (b (s x y) (1:X))) = (a y (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) (b y (1:X)) j)) (e13112 y x))) (e19169 x y))
theorem e19171 [Identities X] [FlexibleAll X] (x y : X) : (T (b (b x y) (1:X)) (b x (1:X))) = (b (s y x) (1:X)) :=
  (Eq.trans (e13229 (b x y) (b x (1:X))) (congrArg (fun j : X => (b j (1:X))) (e12803 x y)))
theorem e19172 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(y*z)) ((x*z)*(T y z))) = (a x (T z (T y z)) (T y z)) :=
  (e12439 (b (x*(y*z)) ((x*z)*(T y z))) (a x z (T y z)) (a x (T z (T y z)) (T y z)) (e3688 x y z) (e17318 x z (T y z)))
theorem e19173 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(y*z)) ((x*z)*(T y z))) = (a x (T z y) (T y z)) :=
  (Eq.trans (e19172 x y z) (congrArg (fun j : X => (a x j (T y z))) (e1744 z y)))
theorem e19174 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b (x*(z*y)) ((x*y)*(T z y))) :=
  (e12439 (a x y z) (a x (T y z) (T z y)) (b (x*(z*y)) ((x*y)*(T z y))) (Eq.symm (e3620 x y z)) (e19173 x z y))
theorem e19175 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (T z y)) = (a x y z) :=
  (e12439 (a x y (T z y)) (b (x*(z*y)) ((x*y)*(T z y))) (a x y z) (Eq.symm (e3688 x z y)) (e19174 x y z))
theorem e19176 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b y (1:X)) (b (s z y) (1:X))) = (a x (b y (1:X)) (b (b y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y (1:X)) j)) (e19171 y z))) (e19175 x (b y (1:X)) (b (b y z) (1:X))))
theorem e19177 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b y (1:X)) (b (b y x) (1:X))) = (a y (b y (1:X)) x) :=
  (Eq.symm (e12526 (a y (b y (1:X)) x) (a (b x (1:X)) (b y (1:X)) (b (s x y) (1:X))) (a (b x (1:X)) (b y (1:X)) (b (b y x) (1:X))) (Eq.symm (e19170 x y)) (e19176 (b x (1:X)) y x)))
theorem e19178 [Identities X] (x y : X) : (s (x*(y*(x*y))) (x*y)) = (L (x*y) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*(x*y))) j)) (e3576 (x*y) y x))) (e4880 x y (x*y)))
theorem e19179 [Identities X] [FlexibleAll X] (x y : X) : (a (b (x*y) (1:X)) (b y (1:X)) (b x (1:X))) = (b (b (x*y) (L (x*y) y x)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (x*y) j) (1:X))) (e19178 x y))) (e17390 x y (x*y))))
theorem e19180 [Identities X] [FlexibleAll X] (x y : X) : (a (b (x*y) (1:X)) (b y (1:X)) (b x (1:X))) = (b (b (a x y (x*y)) (1:X)) (1:X)) :=
  (Eq.trans (e19179 x y) (congrArg (fun j : X => (b j (1:X))) (e17283 x y)))
theorem e19181 [Identities X] [FlexibleAll X] (x y : X) : (a (b (x*y) (1:X)) (b y (1:X)) (b x (1:X))) = (a x y (x*y)) :=
  (Eq.symm (e12439 (a x y (x*y)) (b (b (a x y (x*y)) (1:X)) (1:X)) (a (b (x*y) (1:X)) (b y (1:X)) (b x (1:X))) (Eq.symm (e12437 (a x y (x*y)))) (e19180 x y)))
theorem e19182 [Identities X] [FlexibleAll X] (x y : X) : (a (b ((s x y)*y) (1:X)) (b y (1:X)) (b (s x y) (1:X))) = (a (b y x) y ((s x y)*y)) :=
  (e12526 (a (b ((s x y)*y) (1:X)) (b y (1:X)) (b (s x y) (1:X))) (a (s x y) y ((s x y)*y)) (a (b y x) y ((s x y)*y)) (e19181 (s x y) y) (e18909 x y ((s x y)*y)))
theorem e19183 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b y (1:X)) (b (s x y) (1:X))) = (a (b y x) y ((s x y)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b j (1:X)) (b y (1:X)) (b (s x y) (1:X)))) (e17 x y))) (e19182 x y))
theorem e19184 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b y (1:X)) (b (b y x) (1:X))) = (a (b y x) y ((s x y)*y)) :=
  (Eq.symm (e12526 (a (b y x) y ((s x y)*y)) (a (b x (1:X)) (b y (1:X)) (b (s x y) (1:X))) (a (b x (1:X)) (b y (1:X)) (b (b y x) (1:X))) (Eq.symm (e19183 x y)) (e19176 (b x (1:X)) y x)))
theorem e19185 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b y (1:X)) (b (b y x) (1:X))) = (a (b y x) y x) :=
  (Eq.trans (e19184 x y) (congrArg (fun j : X => (a (b y x) y j)) (e17 x y)))
theorem e19186 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) x y) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12526 (a x (b x (1:X)) y) (a (b y (1:X)) (b x (1:X)) (b (b x y) (1:X))) (a (b x y) x y) (Eq.symm (e19177 y x)) (e19185 y x)))
theorem e19187 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) x y) = (a y x x) :=
  (Eq.symm (e12439 (a y x x) (a x (b x (1:X)) y) (a (b x y) x y) (Eq.symm (e17582 x y)) (e19186 x y)))
theorem e19188 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b y z))*(T z x)) = ((s z y)*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y (b y z))*(T j x))) (e17 z y))) (e14475 x y z))
theorem e19189 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b y z))*(K z x)) = (s ((s z y)*(y*x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e19188 x y z))) (e2645 (L x y (b y z)) z x)))
theorem e19190 [Identities X] [FlexibleAll X] (x y : X) : (b (a (s x y) y x) ((s x y)*y)) = ((L x y (b y x))*(K x x)) :=
  (Eq.symm (e12439 ((L x y (b y x))*(K x x)) (s ((s x y)*(y*x)) x) (b (a (s x y) y x) ((s x y)*y)) (e19189 x y x) (e17363 (s x y) y x)))
theorem e19191 [Identities X] [FlexibleAll X] (x y : X) : (b (a (b x y) x y) ((s y x)*x)) = ((L y x (b x y))*(K y y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((s y x)*x))) (e18909 y x y))) (e19190 y x))
theorem e19192 [Identities X] [FlexibleAll X] (x y : X) : (b (a x y y) ((s x y)*y)) = ((L x y (b y x))*(K x x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((s x y)*y))) (e19187 y x))) (e19191 y x))
theorem e19193 [Identities X] [FlexibleAll X] (x y : X) : ((L x y (b y x))*(K x x)) = (b (a x y y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x y y) j)) (e17 x y))) (e19192 x y)))
theorem e19194 [Identities X] [FlexibleAll X] (x y : X) : ((L x y (b y x))*(K x x)) = ((a y y x)*x) :=
  (Eq.symm (e12439 ((a y y x)*x) (b (a x y y) x) ((L x y (b y x))*(K x x)) (Eq.symm (e18161 x y x)) (e19193 x y)))
theorem e19195 [Identities X] [FlexibleAll X] (x y : X) : ((L x y (b y x))*(K x x)) = (x*(a y y x)) :=
  (Eq.symm (e12439 (x*(a y y x)) ((a y y x)*x) ((L x y (b y x))*(K x x)) (Eq.symm (e18732 y x x)) (e19194 x y)))
theorem e19196 [Identities X] [FlexibleAll X] (x y : X) : (L x y (b y x)) = (x*(a y y x)) :=
  (e19168 (L x y (b y x)) x (x*(a y y x)) (e19195 x y))
theorem e19197 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x y (b y x))) = (a y y x) :=
  (e117 x (a y y x) (L x y (b y x)) (Eq.symm (e19196 x y)))
theorem e19198 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x y (b y x))) = (a x y (b y (1:X))) :=
  (Eq.symm (e12439 (a x y (b y (1:X))) (a y y x) (b x (L x y (b y x))) (e17036 x y) (e19197 x y)))
theorem e19199 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (b y x)) (x*y)) = (a x y (b y (1:X))) :=
  (e12526 (a x (b x (b y x)) (x*y)) (b x (L x y (b y x))) (a x y (b y (1:X))) (e19167 x y) (e19198 x y))
theorem e19200 [Identities X] [FlexibleAll X] (x y : X) : (b (a x y (x*y)) (1:X)) = (a x y (b y (1:X))) :=
  (e12526 (b (a x y (x*y)) (1:X)) (a x (b x (b y x)) (x*y)) (a x y (b y (1:X))) (Eq.symm (e19157 x y)) (e19199 x y))
theorem e19201 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (L (x*y) y x)) = (a x y (b y (1:X))) :=
  (e19152 x y (a x y (b y (1:X))) (e19200 x y))
theorem e19202 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (L (x*y) y x)) = (a y y x) :=
  (Eq.symm (e12439 (a y y x) (a x y (b y (1:X))) (b (x*y) (L (x*y) y x)) (Eq.symm (e17036 x y)) (e19201 x y)))
theorem e19203 [Identities X] [FlexibleAll X] (x y z : X) : (a x x y) = (b z (1:X)) → (a y x x) = z :=
  fun h1 => (e12494 (a y x x) (1:X) z (Eq.trans (e17490 y x) h1))
theorem e19204 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (a x z u)) = x :=
  (e230 (a x z u) y x x (e18779 x z u y))
theorem e19205 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (b x (1:X)) (b (b (L x y z) u) (1:X))) = (b (L (b x (1:X)) x u) (1:X)) :=
  (Eq.trans (e13119 x x (b (L x y z) u)) (congrArg (fun j : X => (b j (1:X))) (e17347 x y z u)))
theorem e19206 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (b x (1:X)) (b (b (L x y z) u) (1:X))) = (R x (b x (1:X)) (b u (1:X))) :=
  (Eq.symm (e12439 (R x (b x (1:X)) (b u (1:X))) (b (L (b x (1:X)) x u) (1:X)) (R x (b x (1:X)) (b (b (L x y z) u) (1:X))) (e13119 x x u) (e19205 x y z u)))
theorem e19207 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (b x (1:X)) (b (b (L x y z) u) (1:X))) = (L x x (b (b u (1:X)) (1:X))) :=
  (e12526 (R x (b x (1:X)) (b (b (L x y z) u) (1:X))) (R x (b x (1:X)) (b u (1:X))) (L x x (b (b u (1:X)) (1:X))) (e19206 x y z u) (e17339 x (b u (1:X))))
theorem e19208 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (b x (1:X)) (b (b (L x y z) u) (1:X))) = (L x x u) :=
  (Eq.symm (e12439 (L x x u) (L x x (b (b u (1:X)) (1:X))) (R x (b x (1:X)) (b (b (L x y z) u) (1:X))) (Eq.symm (e1803 x x u)) (e19207 x y z u)))
theorem e19209 [Identities X] [FlexibleAll X] (x y z u : X) : (L x x (b (b (b (L x y z) u) (1:X)) (1:X))) = (L x x u) :=
  (e12526 (L x x (b (b (b (L x y z) u) (1:X)) (1:X))) (R x (b x (1:X)) (b (b (L x y z) u) (1:X))) (L x x u) (Eq.symm (e17339 x (b (b (L x y z) u) (1:X)))) (e19208 x y z u))
theorem e19210 [Identities X] [FlexibleAll X] (x y z u : X) : (L x x (b (L x y z) u)) = (L x x u) :=
  (e12526 (L x x (b (L x y z) u)) (L x x (b (b (b (L x y z) u) (1:X)) (1:X))) (L x x u) (Eq.symm (e1803 x x (b (L x y z) u))) (e19209 x y z u))
theorem e19211 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (a x x y) z (b z u))*u) = ((s u z)*(z*(a x x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (a x x y) z (b z u))*j)) (e17408 u x y))) (e19188 (a x x y) z u))
theorem e19212 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y y) x) = (a y y x) :=
  (e117 (L x y y) (a y y x) x (e18244 x y))
theorem e19213 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x y) x (b x z))*z) = (T ((s z x)*y) z) :=
  (Eq.symm (Eq.trans (e12473 ((s z x)*y) z) (congrArg (fun j : X => (j*z)) (Eq.symm (e12553 x y z)))))
theorem e19214 [Identities X] [FlexibleAll X] (x y z : X) : ((L (a x x y) (L y x x) (b (L y x x) z))*z) = (T ((s z (L y x x))*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j (L y x x) (b (L y x x) z))*z)) (e19212 y x))) (e19213 (L y x x) y z))
theorem e19215 [Identities X] [FlexibleAll X] (x y z : X) : (T ((s x (L y z z))*y) x) = ((s x (L y z z))*((L y z z)*(a z z y))) :=
  (Eq.symm (e12526 ((s x (L y z z))*((L y z z)*(a z z y))) ((L (a z z y) (L y z z) (b (L y z z) x))*x) (T ((s x (L y z z))*y) x) (Eq.symm (e19211 z y (L y z z) x)) (e19214 z y x)))
theorem e19216 [Identities X] [FlexibleAll X] (x y z : X) : (T ((s x (L y z z))*y) x) = ((s x (L y z z))*y) :=
  (Eq.trans (e19215 x y z) (congrArg (fun j : X => ((s x (L y z z))*j)) (e18244 y z)))
theorem e19217 [Identities X] [FlexibleAll X] (x y z : X) : ((s x (L y z z))*y) = (y*(b (L y z z) x)) :=
  (e12526 ((s x (L y z z))*y) (T ((s x (L y z z))*y) x) (y*(b (L y z z) x)) (Eq.symm (e19216 x y z)) (e18041 x y z z))
theorem e19218 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (a y z z)) = u → (b (a y z z) x) = u :=
  fun h1 => (e12743 x (a y z z) u (Eq.trans (congrArg (fun j : X => (s x j)) (e17797 y z (b (a y z z) x))) h1))
theorem e19219 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (T y z)) = (L x y y) :=
  (Eq.symm (e13217 (L x y y) y z (L x y (T y z)) (e16793 x y y z)))
theorem e19220 [Identities X] (x y z u : X) : (b (L x y z) u) = (b x (1:X)) → (b x (L x y z)) = u :=
  fun h1 => (e12576 (L x y z) (b x (L x y z)) u (Eq.trans (e324 x y z) (Eq.symm h1)))
theorem e19221 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b x (1:X)) y)) = (L y x x) :=
  (e117 x (L y x x) (b (b x (1:X)) y) (e18267 x y))
theorem e19222 [Identities X] [FlexibleAll X] (x y : X) : ((b x (b (b x (1:X)) y))*((b (b x y) (1:X))*(b x (1:X)))) = (a (b x (1:X)) (b (b x (1:X)) (1:X)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b (b x y) (1:X))*(b x (1:X))))) (e12783 x y))) (e18616 (b x (1:X)) (b x y)))
theorem e19223 [Identities X] [FlexibleAll X] (x y : X) : ((b x (b (b x (1:X)) y))*(b (x*(b x y)) (1:X))) = (a (b x (1:X)) (b (b x (1:X)) (1:X)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (b (b x (1:X)) y))*j)) (e13109 (b x y) x))) (e19222 x y))
theorem e19224 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b x (1:X)) (1:X)) (b x y)) = ((b x (b (b x (1:X)) y))*(b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (b (b x (1:X)) y))*(b j (1:X)))) (e3 x y))) (e19223 x y)))
theorem e19225 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) x (b x y)) = ((b x (b (b x (1:X)) y))*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) j (b x y))) (e12437 x))) (e19224 x y))
theorem e19226 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (b x y)) = ((b x (b (b x (1:X)) y))*(b y (1:X))) :=
  (e17185 x (b x y) ((b x (b (b x (1:X)) y))*(b y (1:X))) (e19225 x y))
theorem e19227 [Identities X] [FlexibleAll X] (x y : X) : ((b x (b (b x (1:X)) y))*(b y (1:X))) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12526 (a x (b x (1:X)) y) (a x (b x (1:X)) (b x y)) ((b x (b (b x (1:X)) y))*(b y (1:X))) (Eq.symm (e17602 x y)) (e19226 x y)))
theorem e19228 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (b x (1:X)) y)) (a x (b x (1:X)) y)) = (b y (1:X)) :=
  (e117 (b x (b (b x (1:X)) y)) (b y (1:X)) (a x (b x (1:X)) y) (e19227 x y))
theorem e19229 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (b x (1:X)) y)) (a x x (b y (1:X)))) = (b y (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (b (b x (1:X)) y)) j)) (e17154 x y))) (e19228 x y))
theorem e19230 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (b x (1:X)) y)) (a y x x)) = (b y (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (b (b x (1:X)) y)) j)) (e17488 x y))) (e19229 x y))
theorem e19231 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y y) (a x y y)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (a x y y))) (e19221 y x))) (e19230 y x))
theorem e19232 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x y y)) = (a x y y) :=
  (e19220 x y y (a x y y) (e19231 x y))
theorem e19233 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (T (a y z z) u) y (b (L y z (T z u)) x))) = ((s x (L y z (T z u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L (T j u) y (b (L y z (T z u)) x)))) (e19232 y z))) (e18149 x y z z u))
theorem e19234 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a y z z) y (b (L y z (T z u)) x))) = ((s x (L y z (T z u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j y (b (L y z (T z u)) x)))) (e17797 y z u))) (e19233 x y z u))
theorem e19235 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a y z z) y (b (L y z z) x))) = ((s x (L y z (T z u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L (a y z z) y (b j x)))) (e19219 y z u))) (e19234 x y z u))
theorem e19236 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (a (L y y (b (L y z z) x)) z z)) = ((s x (L y z (T z u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e17719 y y (b (L y z z) x) z)))) (e19235 x y z u))
theorem e19237 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (L x x (b (L x y y) z)) y y) z) = ((s z (L x y (T y u)))*x) :=
  (e19218 z (L x x (b (L x y y) z)) y ((s z (L x y (T y u)))*x) (e19236 z x y u))
theorem e19238 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (L x x (b (L x y y) z)) y y) z) = ((s z (L x y y))*x) :=
  (Eq.trans (e19237 x y z y) (congrArg (fun j : X => ((s z (L x y j))*x)) (e14 y)))
theorem e19239 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (L x x (b (L x y y) z)) y y) z) = (x*(b (L x y y) z)) :=
  (Eq.symm (e12439 (x*(b (L x y y) z)) ((s z (L x y y))*x) (b (a (L x x (b (L x y y) z)) y y) z) (Eq.symm (e19217 z x y)) (e19238 x y z)))
theorem e19240 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x (L y y (b (L y x x) z)))*z) = (y*(b (L y x x) z)) :=
  (Eq.symm (e12526 (y*(b (L y x x) z)) (b (a (L y y (b (L y x x) z)) x x) z) ((a x x (L y y (b (L y x x) z)))*z) (Eq.symm (e19239 y x z)) (e18161 (L y y (b (L y x x) z)) x z)))
theorem e19241 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x (L y y z))*z) = (y*(b (L y x x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x j)*z)) (e19210 y x x z))) (e19240 x y z))
theorem e19242 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (L x y y) (a x z u))) = ((a y y x)*(a x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a y y j)*(a x z u))) (e19204 x x z u))) (e19241 y x (a x z u))))
theorem e19243 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((a y y x)*(a x z u))) = (b (L x y y) (a x z u)) :=
  (e117 x (b (L x y y) (a x z u)) ((a y y x)*(a x z u)) (e19242 x y z u))
theorem e19244 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y y) (a x y (L y z u))) = (b x (a (a x y y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e18739 y x z u))) (e19243 x y y (L y z u))))
theorem e19245 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((b (L x y z) (1:X))*(L (b x (L x u w)) v5 v6)) = (b (L x y z) (L (b x (L x u w)) v5 v6)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e8 (L (b x (L x u w)) v5 v6)))) (e18991 x y z (1:X) u w v5 v6)))
theorem e19246 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(y*z)) (((x*y)*z)*x)) = (L (R x y z) (y*z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (y*z) x)) (Eq.symm (e17309 x y z)))) (e513 (y*z) ((x*y)*z) x)))
theorem e19247 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (R x y z) u x) = w → (R x y z) = w :=
  fun h1 => (e15703 (R x y z) (R x (1:X) (1:X)) w (Eq.trans (e16898 x y z (1:X) (1:X) (1:X) u) h1))
theorem e19248 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*z)) (((x*y)*z)*x)) = u → (R x y z) = u :=
  fun h1 => (e19247 x y z (y*z) u (Eq.trans (Eq.symm (e19246 x y z)) h1))
theorem e19249 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(y*z)) z) = (K (x*y) z) :=
  (e14040 z (x*(y*z)) (K (x*y) z) (e15745 z x y))
theorem e19250 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (b (y*z) (1:X))) = ((y*z)*(R x y z)) :=
  (Eq.trans (e13233 ((x*y)*z) (y*z)) (congrArg (fun j : X => ((y*z)*j)) (Eq.symm (e48 x y z))))
theorem e19251 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (b z (b y (1:X)))) = ((y*z)*(R x y z)) :=
  (Eq.symm (e12526 ((y*z)*(R x y z)) (T ((x*y)*z) (b (y*z) (1:X))) (T ((x*y)*z) (b z (b y (1:X)))) (Eq.symm (e19250 x y z)) (e18715 ((x*y)*z) y z)))
theorem e19252 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) ((x*y)*(R z x y))) = (K (b x (1:X)) (T ((z*x)*y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) j)) (e19251 z x y))) (e3368 (b x (1:X)) ((z*x)*y) y))
theorem e19253 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) (T ((y*x)*z) z)) = (K ((x*z)*(R y x z)) x) :=
  (Eq.symm (e12524 x ((x*z)*(R y x z)) (K (b x (1:X)) (T ((y*x)*z) z)) (e19252 x z y)))
theorem e19254 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) (T ((y*x)*z) z)) = (K (z*(R y x z)) x) :=
  (Eq.symm (e12439 (K (z*(R y x z)) x) (K ((x*z)*(R y x z)) x) (K (b x (1:X)) (T ((y*x)*z) z)) (Eq.symm (e17968 x z (R y x z))) (e19253 x y z)))
theorem e19255 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) (y*(z*x))) = (K (y*(R z x y)) x) :=
  (e13445 (b x (1:X)) (z*x) y (K (y*(R z x y)) x) (e19254 x z y))
theorem e19256 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(R y z x)) z) = (K (x*(y*z)) z) :=
  (Eq.symm (e12524 z (x*(y*z)) (K (x*(R y z x)) z) (e19255 z x y)))
theorem e19257 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(R y z x)) z) = (K (x*y) z) :=
  (Eq.symm (e12439 (K (x*y) z) (K (x*(y*z)) z) (K (x*(R y z x)) z) (Eq.symm (e19249 x y z)) (e19256 x y z)))
theorem e19258 [Identities X] [FlexibleAll X] (x y z : X) : (s x (L y z (b (z*y) x))) = ((s x (z*y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j z (b (z*y) x)))) (e9 z y))) (e12547 x z (z*y)))
theorem e19259 [Identities X] [FlexibleAll X] (x y z : X) : (b (((s x (y*z))*y)*z) (x*z)) = (L z y (b (y*z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*z) (x*z))) (e19258 x z y))) (e17887 x z y (b (y*z) x)))
theorem e19260 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(y*(R z x y))) ((x*(y*z))*y)) = (L y x (b (x*y) (x*(y*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*(y*z))*y))) (e7079 x y z))) (e19259 (x*(y*z)) x y))
theorem e19261 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(y*(R z x y))) ((x*(y*z))*y)) = (L y x (L z y x)) :=
  (Eq.trans (e19260 x y z) (congrArg (fun j : X => (L y x j)) (Eq.symm (e30 z y x))))
theorem e19262 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*(R y z x))*z) ((K (x*(R y z x)) z)*((z*(x*y))*x))) = (L x z (L y x z)) :=
  (e12526 (b ((x*(R y z x))*z) ((K (x*(R y z x)) z)*((z*(x*y))*x))) (b (z*(x*(R y z x))) ((z*(x*y))*x)) (L x z (L y x z)) (e12995 (x*(R y z x)) z ((z*(x*y))*x)) (e19261 z x y))
theorem e19263 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*(R y z x))*z) ((K (x*y) z)*((z*(x*y))*x))) = (L x z (L y x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(R y z x))*z) (j*((z*(x*y))*x)))) (e19257 x y z))) (e19262 x y z))
theorem e19264 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*(R y z x))*z) (((x*y)*z)*x)) = (L x z (L y x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(R y z x))*z) j)) (e12831 (x*y) z x))) (e19263 x y z))
theorem e19265 [Identities X] [FlexibleAll X] (x y : X) : (b ((x*(R y y x))*y) (((x*y)*y)*x)) = (L x y y) :=
  (Eq.symm (e12439 (L x y y) (L x y (L y x y)) (b ((x*(R y y x))*y) (((x*y)*y)*x)) (Eq.symm (e17280 x y y x)) (e19264 x y y)))
theorem e19266 [Identities X] [FlexibleAll X] (x y : X) : (b ((x*y)*(R y y x)) (((x*y)*y)*x)) = (L x y y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((x*y)*y)*x))) (e926 x y y x))) (e19265 x y))
theorem e19267 [Identities X] [FlexibleAll X] (x y : X) : (b ((x*y)*(L y y x)) (((x*y)*y)*x)) = (L x y y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*j) (((x*y)*y)*x))) (e17216 y x))) (e19266 x y))
theorem e19268 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(y*y)) (((x*y)*y)*x)) = (L x y y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((x*y)*y)*x))) (e37 x y y))) (e19267 x y))
theorem e19269 [Identities X] [FlexibleAll X] (x y : X) : (R x y y) = (L x y y) :=
  (e19248 x y y (L x y y) (e19268 x y))
theorem e19270 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x y y) z) = (b (L x y y) z) :=
  (e12754 (R x y y) (L x y y) z (e19269 x y))
theorem e19271 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (K y z)) = (u*(K y z)) → (b u (1:X)) = x :=
  fun h1 => (e12494 (b u (1:X)) (K y z) x (Eq.trans (e18192 u y z) (Eq.symm h1)))
theorem e19272 [Identities X] [FlexibleAll X] (x y : X) : (x*(a x y y)) = (L x y y) :=
  (e12642 x (L x y y) (a x y y) (e19232 x y))
theorem e19273 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*y) (K z u)) = (((b y (1:X))*x)*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K z u))) (e13108 y x))) (e18192 ((b y (1:X))*x) z u))
theorem e19274 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (a (b x (1:X)) y y) (1:X))*x)*(K z u)) = (b (L (b x (1:X)) y y) (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K z u))) (e19272 (b x (1:X)) y))) (e19273 x (a (b x (1:X)) y y) z u)))
theorem e19275 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (a x x y) (1:X))*y)*(K z u)) = (b (L (b y (1:X)) x x) (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b j (1:X))*y)*(K z u))) (e17686 y x))) (e19274 y x z u))
theorem e19276 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y y) (K z u)) = (((a x y y)*x)*(K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*x)*(K z u))) (e17489 y x))) (e19275 y x z u)))
theorem e19277 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y y) (K z u)) = ((x*(a x y y))*(K z u)) :=
  (Eq.trans (e19276 x y z u) (congrArg (fun j : X => (j*(K z u))) (e8514 x y y)))
theorem e19278 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y y) (K z u)) = ((L x y y)*(K z u)) :=
  (Eq.trans (e19277 x y z u) (congrArg (fun j : X => (j*(K z u))) (e19272 x y)))
theorem e19279 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) y y) = (b (L x y y) (1:X)) :=
  (Eq.symm (e19271 (L (b x (1:X)) y y) (1:X) (1:X) (L x y y) (e19278 x y (1:X) (1:X))))
theorem e19280 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) y y) = (b (R x y y) (1:X)) :=
  (Eq.symm (e12439 (b (R x y y) (1:X)) (b (L x y y) (1:X)) (L (b x (1:X)) y y) (e19270 x y (1:X)) (e19279 x y)))
theorem e19281 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x y z) (R ((a x y z)*(b (a x y z) x)) u w)) = ((R x u w)*(b (a x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x y z) (R ((a x y z)*j) u w))) (e17166 x y z))) (e8204 (a x y z) x u w))
theorem e19282 [Identities X] [FlexibleAll X] (x y z u w : X) : ((R x y z)*(b (a x u w) (1:X))) = (b (a x u w) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x u w) (R j y z))) (e3 (a x u w) x))) (e19281 x u w y z)))
theorem e19283 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (b (a x y z) (R x u w)) (1:X)) = v5 → ((a x y z)*(b (R x u w) (1:X))) = v5 :=
  fun h1 => (e17110 (R x u w) (a x y z) v5 (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e19282 x u w y z)) h1))
theorem e19284 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (R x y z) u (a x w v5)) = (R x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e19204 x u w v5))) (e168 x u (a x w v5) y z)))
theorem e19285 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (a x y z) u (R x w v5)) = (1:X) :=
  (e2736 (R x w v5) u (a x y z) (e19284 x w v5 u y z))
theorem e19286 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) (b x y) (b y (1:X))) = ((b x y)*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e12729 x y))) (e17394 (b x y) y)))
theorem e19287 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (b x y)) = (b (y*(b x (1:X))) (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s y x))) (e12697 y x))) (e18508 y x x)))
theorem e19288 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(b y (1:X))) (s x y)) = (a y (b y (1:X)) x) :=
  (Eq.symm (e12526 (a y (b y (1:X)) x) (a y (b y (1:X)) (b y x)) (b (x*(b y (1:X))) (s x y)) (Eq.symm (e17602 y x)) (e19287 y x)))
theorem e19289 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) (b (b x y) (1:X)) y) = (b (y*(b (b x y) (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (y*(b (b x y) (1:X))) j)) (e165 y x))) (e19288 y (b x y))))
theorem e19290 [Identities X] [FlexibleAll X] (x y : X) : (L x (s y x) (b y (1:X))) = (b ((b x y)*(b y (1:X))) (1:X)) :=
  (Eq.trans (e13000 x y) (congrArg (fun j : X => (b j (1:X))) (e12799 y x)))
theorem e19291 [Identities X] [FlexibleAll X] (x y : X) : (R x (b x y) (b y (1:X))) = (L x (s y x) (b y (1:X))) :=
  (Eq.symm (e12439 (L x (s y x) (b y (1:X))) (b ((b y (1:X))*(s y x)) (1:X)) (R x (b x y) (b y (1:X))) (e13000 x y) (e12820 x y)))
theorem e19292 [Identities X] [FlexibleAll X] (x y : X) : (b (L x (s y x) (b y (1:X))) x) = (x*((b y (1:X))*(s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e19291 x y))) (e12827 x y))
theorem e19293 [Identities X] [FlexibleAll X] (x y : X) : (b (b ((b x y)*(b y (1:X))) (1:X)) x) = (x*((b y (1:X))*(s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e19290 x y))) (e19292 x y))
theorem e19294 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(b (b y x) (1:X))) y) = (y*((b x (1:X))*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e13110 (b y x) x))) (e19293 y x))
theorem e19295 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) (b (b x y) (1:X)) y) = (x*((b y (1:X))*(s y x))) :=
  (e12526 (a (b x y) (b (b x y) (1:X)) y) (b (y*(b (b x y) (1:X))) x) (x*((b y (1:X))*(s y x))) (e19289 x y) (e19294 y x))
theorem e19296 [Identities X] [FlexibleAll X] (x y : X) : (((b x y)*(b y (1:X)))*x) = (x*((b y (1:X))*(s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e12799 y x))) (e12828 y x))
theorem e19297 (x y : X) : (x*(y*(b y (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e3 y (1:X))))) (e11 x))
theorem e19298 (x y : X) : (a x (b x y) (b (b x y) (1:X))) = (b x (y*(b (b x y) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(b (b x y) (1:X))))) (e19297 x (b x y)))) (e5954 x y (b (b x y) (1:X)))))
theorem e19299 [Identities X] [FlexibleAll X] (x y : X) : (a (T x y) (b y x) (b (b y x) (1:X))) = (a y (b y x) (b (b y x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (b y x) (b (b y x) (1:X)))) (Eq.symm (e12473 x y)))) (e17563 (b y x) y))
theorem e19300 [Identities X] [FlexibleAll X] (x y : X) : (a (T x y) (b y x) (b (b y x) (1:X))) = (b y (x*(b (b y x) (1:X)))) :=
  (Eq.symm (e12439 (b y (x*(b (b y x) (1:X)))) (a y (b y x) (b (b y x) (1:X))) (a (T x y) (b y x) (b (b y x) (1:X))) (Eq.symm (e19298 y x)) (e19299 x y)))
theorem e19301 [Identities X] [FlexibleAll X] (x y z : X) : (b x (y*(b (b x y) (1:X)))) = z → (a y (b x y) (b (b x y) (1:X))) = z :=
  fun h1 => (e17070 y x (b x y) z (Eq.trans (e19300 y x) h1))
theorem e19302 [Identities X] [FlexibleAll X] (x y z u : X) : (b x y) = (z*(u*(b (z*u) y))) → (a z u (b (z*u) y)) = x :=
  fun h1 => (e12494 (a z u (b (z*u) y)) y x (Eq.trans (e18323 z u y) (Eq.symm h1)))
theorem e19303 [Identities X] [FlexibleAll X] (x y : X) : (a x y (b (x*y) (1:X))) = (a x y (b y (1:X))) :=
  (e19302 (a x y (b y (1:X))) (1:X) x y (Eq.symm (e17416 x y)))
theorem e19304 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x y) (b (b x y) (1:X))) = (a x (b x y) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x y) (b j (1:X)))) (e3 x y))) (e19303 x (b x y))))
theorem e19305 [Identities X] [FlexibleAll X] (x y : X) : (b x (y*(b (b x y) (1:X)))) = (a x (b x y) (b y (1:X))) :=
  (e12526 (b x (y*(b (b x y) (1:X)))) (a x (b x y) (b (b x y) (1:X))) (a x (b x y) (b y (1:X))) (Eq.symm (e19298 x y)) (e19304 x y))
theorem e19306 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y x) (b (b y x) (1:X))) = (a y (b y x) (b x (1:X))) :=
  (e19301 y x (a y (b y x) (b x (1:X))) (e19305 y x))
theorem e19307 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y x) (b (b y x) x)) = (a y (b y x) (b x (1:X))) :=
  (Eq.symm (e12526 (a y (b y x) (b x (1:X))) (a x (b y x) (b (b y x) (1:X))) (a x (b y x) (b (b y x) x)) (Eq.symm (e19306 x y)) (e17033 x (b y x))))
theorem e19308 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y x) (T y x)) = (a y (b y x) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y x) j)) (Eq.symm (e12460 y x)))) (e19307 x y))
theorem e19309 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x y) (b y (1:X))) = (a y (b x y) x) :=
  (e12526 (a x (b x y) (b y (1:X))) (a y (b x y) (T x y)) (a y (b x y) x) (Eq.symm (e19308 y x)) (e13287 y (b x y) x))
theorem e19310 [Identities X] [FlexibleAll X] (x y z u : X) : (s (T ((x*(y*z))*(a x y z)) u) (a x y z)) = (b (a x y z) (T ((x*y)*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (j*(a x y z)) u) (a x y z))) (e12676 x y z))) (e2043 (a x y z) ((x*y)*z) u))
theorem e19311 [Identities X] [FlexibleAll X] (x y z u : X) : (s (T ((x*y)*z) u) (a x y z)) = (b (a x y z) (T ((x*y)*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j u) (a x y z))) (e4587 x y z))) (e19310 x y z u))
theorem e19312 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y z) (T ((x*y)*z) x)) = ((y*z)*x) :=
  (e12526 (b (a x y z) (T ((x*y)*z) x)) (s (T ((x*y)*z) x) (a x y z)) ((y*z)*x) (Eq.symm (e19311 x y z x)) (e13276 x y z))
theorem e19313 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b y x) y) (T ((y*(b y x))*(b x (1:X))) y)) = (((b y x)*(b x (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T ((y*(b y x))*(b x (1:X))) y))) (e19309 y x))) (e19312 y (b y x) (b x (1:X))))
theorem e19314 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b y x) y) (T (x*(b x (1:X))) y)) = (((b y x)*(b x (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x (b y x) y) (T (j*(b x (1:X))) y))) (e3 y x))) (e19313 x y))
theorem e19315 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b y x) y) (T (1:X) y)) = (((b y x)*(b x (1:X)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x (b y x) y) (T j y))) (e3 x (1:X)))) (e19314 x y))
theorem e19316 [Identities X] [FlexibleAll X] (x y : X) : (((b x y)*(b y (1:X)))*x) = (b (a y (b x y) x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a y (b x y) x) j)) (e526 x))) (e19315 y x)))
theorem e19317 [Identities X] [FlexibleAll X] (x y z : X) : (a x (s y x) z) = (a x (b x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j z)) (e43 y x))) (e14871 x (s y x) z)))
theorem e19318 [Identities X] [FlexibleAll X] (x y : X) : (a (b (x*(b x y)) (1:X)) (b (b x y) (1:X)) (b x (1:X))) = (a x (s y x) (x*(b x y))) :=
  (e12439 (a (b (x*(b x y)) (1:X)) (b (b x y) (1:X)) (b x (1:X))) (a x (b x y) (x*(b x y))) (a x (s y x) (x*(b x y))) (e19181 x (b x y)) (e19317 x y (x*(b x y))))
theorem e19319 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b y x) (1:X)) (b y (1:X))) = (a y (s x y) (y*(b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b j (1:X)) (b (b y x) (1:X)) (b y (1:X)))) (e3 y x))) (e19318 y x))
theorem e19320 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b y x) (1:X)) (b y (1:X))) = (a y (s x y) x) :=
  (Eq.trans (e19319 x y) (congrArg (fun j : X => (a y (s x y) j)) (e3 y x)))
theorem e19321 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b y x) (1:X)) (b y (1:X))) = (a y (b y x) x) :=
  (Eq.symm (e12439 (a y (b y x) x) (a y (s x y) x) (a (b x (1:X)) (b (b y x) (1:X)) (b y (1:X))) (Eq.symm (e19317 y x x)) (e19320 x y)))
theorem e19322 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (R x (s y z) z)) x y) = (a x (s y z) z) :=
  (Eq.symm (Eq.trans (e13151 x (s y z) z) (congrArg (fun j : X => (L (b x (R x (s y z) z)) x j)) (e17 y z))))
theorem e19323 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (R x (b y z) y)) x z) = (a x (s z y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x z)) (e6651 x z y))) (e19322 x z y))
theorem e19324 [Identities X] [FlexibleAll X] (x y z : X) : (a x (s x y) z) = (a x (b y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j z)) (e12746 x y))) (e14871 x (s x y) z)))
theorem e19325 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (R x (b y x) y)) x x) = (a x (b y x) y) :=
  (e12526 (L (b x (R x (b y x) y)) x x) (a x (s x y) y) (a x (b y x) y) (e19323 x y x) (e19324 x y y))
theorem e19326 [Identities X] [FlexibleAll X] (x y : X) : (b x (R x (b y x) y)) = (a x (b y x) y) :=
  (e12526 (b x (R x (b y x) y)) (L (b x (R x (b y x) y)) x x) (a x (b y x) y) (Eq.symm (e12712 x (b y x) y x)) (e19325 x y))
theorem e19327 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b (s y z) (1:X)) (b z (1:X))) = (L x (b (b z y) (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (b z (1:X)))) (e19171 z y))) (e6362 x (b (b z y) (1:X)) (b z (1:X))))
theorem e19328 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (L (b x (1:X)) (b (s x y) (1:X)) (b y (1:X)))) = (a (b y (1:X)) (b (b x (1:X)) (b y (1:X))) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) (L (b x (1:X)) j (b y (1:X))))) (e13112 y x))) (e17297 (b x (1:X)) (b y (1:X))))
theorem e19329 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (L (b x (1:X)) (b (b y x) (1:X)) (b y (1:X)))) = (a (b y (1:X)) (b (b x (1:X)) (b y (1:X))) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e19327 (b x (1:X)) x y))) (e19328 x y))
theorem e19330 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b y (1:X)) (b x (1:X))) (b y (1:X))) = (b (b y (1:X)) (b (R y (b x y) x) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b y (1:X)) j)) (e13124 y (b x y) x))) (e19329 y x)))
theorem e19331 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b y (1:X)) (b x (1:X))) (b y (1:X))) = (b (s (R y (b x y) x) y) (1:X)) :=
  (Eq.symm (e12439 (b (s (R y (b x y) x) y) (1:X)) (b (b y (1:X)) (b (R y (b x y) x) (1:X))) (a (b x (1:X)) (b (b y (1:X)) (b x (1:X))) (b y (1:X))) (Eq.symm (e13112 y (R y (b x y) x))) (e19330 x y)))
theorem e19332 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b y (1:X)) (b x (1:X))) (b y (1:X))) = (b (b y (R y (b x y) x)) (1:X)) :=
  (Eq.trans (e19331 x y) (congrArg (fun j : X => (b j (1:X))) (e4785 y (b x y) x)))
theorem e19333 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b y (1:X)) (b x (1:X))) (b y (1:X))) = (b (a y (b x y) x) (1:X)) :=
  (Eq.trans (e19332 x y) (congrArg (fun j : X => (b j (1:X))) (e19326 y x)))
theorem e19334 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (s x y) (1:X)) (b y (1:X))) = (b (a y (b x y) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) j (b y (1:X)))) (e13112 y x))) (e19333 x y))
theorem e19335 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b (s y z) (1:X)) (b z (1:X))) = (a x (b (b z y) (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (b z (1:X)))) (e19171 z y))) (e17318 x (b (b z y) (1:X)) (b z (1:X))))
theorem e19336 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (b y x) (1:X)) (b y (1:X))) = (b (a y (b x y) x) (1:X)) :=
  (Eq.symm (e12526 (b (a y (b x y) x) (1:X)) (a (b x (1:X)) (b (s x y) (1:X)) (b y (1:X))) (a (b x (1:X)) (b (b y x) (1:X)) (b y (1:X))) (Eq.symm (e19334 x y)) (e19335 (b x (1:X)) x y)))
theorem e19337 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b y x) y) (1:X)) = (a x (b x y) y) :=
  (Eq.symm (e12526 (a x (b x y) y) (a (b y (1:X)) (b (b x y) (1:X)) (b x (1:X))) (b (a x (b y x) y) (1:X)) (Eq.symm (e19321 y x)) (e19336 y x)))
theorem e19338 [Identities X] [FlexibleAll X] (x y : X) : (((b x y)*(b y (1:X)))*x) = (a y (b y x) x) :=
  (e12526 (((b x y)*(b y (1:X)))*x) (b (a y (b x y) x) (1:X)) (a y (b y x) x) (e19316 x y) (e19337 y x))
theorem e19339 [Identities X] [FlexibleAll X] (x y : X) : (x*((b y (1:X))*(s y x))) = (a y (b y x) x) :=
  (e12526 (x*((b y (1:X))*(s y x))) (((b x y)*(b y (1:X)))*x) (a y (b y x) x) (Eq.symm (e19296 x y)) (e19338 x y))
theorem e19340 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) (b (b x y) (1:X)) y) = (a y (b y x) x) :=
  (e12526 (a (b x y) (b (b x y) (1:X)) y) (x*((b y (1:X))*(s y x))) (a y (b y x) x) (e19295 x y) (e19339 x y))
theorem e19341 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) (b x y) (b y (1:X))) = (a y (b y x) x) :=
  (e17431 (b x y) y (a y (b y x) x) (e19340 x y))
theorem e19342 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*(b y x)) = (a y (b y x) x) :=
  (e12526 ((b x y)*(b y x)) (a (b x y) (b x y) (b y (1:X))) (a y (b y x) x) (Eq.symm (e19286 x y)) (e19341 x y))
theorem e19343 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (a y (b y x) x)) = (b y x) :=
  (e117 (b x y) (b y x) (a y (b y x) x) (e19342 x y))
theorem e19344 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (b (R x y z) (a x u w)) (1:X)) = (b (a x u w) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (R x y z) (a x u w)) j)) (e19285 x u w (b (a x u w) (R x y z)) y z))) (e19343 (R x y z) (a x u w)))
theorem e19345 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (b (a x y z) (R x u w)) (1:X)) = (b (R x u w) (a x y z)) :=
  (e12731 (b (R x u w) (a x y z)) (b (a x y z) (R x u w)) (e19344 x u w y z))
theorem e19346 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y z)*(b (R x u w) (1:X))) = (b (R x u w) (a x y z)) :=
  (e19283 x y z u w (b (R x u w) (a x y z)) (e19345 x y z u w))
theorem e19347 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(L (b x (1:X)) u u)) = (b (R x u u) (a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (Eq.symm (e19280 x u)))) (e19346 x y z u u))
theorem e19348 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(L (b x (1:X)) u u)) = (b (L x u u) (a x y z)) :=
  (Eq.symm (e12439 (b (L x u u) (a x y z)) (b (R x u u) (a x y z)) ((a x y z)*(L (b x (1:X)) u u)) (Eq.symm (e19270 x u (a x y z))) (e19347 x y z u)))
theorem e19349 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b (L x y z) (1:X)) u (L (L x w v5) y z)) = (b (L x y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (L x y z) (1:X)) u j)) (e190 x y z w v5))) (e17340 (L x y z) u w v5))
theorem e19350 [Identities X] [FlexibleAll X] (x y z : X) : (s ((L x x y)*z) (a x (a x x y) z)) = (x*((a x x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*z) (a x (a x x y) z))) (e17217 x y))) (e4623 x (a x x y) z))
theorem e19351 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((L x x y)*z) u) = (x*((a x x y)*z)) → (a x (a x x y) z) = u :=
  fun h1 => (e12518 ((L x x y)*z) (a x (a x x y) z) u (Eq.trans (e19350 x y z) (Eq.symm h1)))
theorem e19352 [Identities X] [FlexibleAll X] (x y z : X) : (x*((a x x y)*z)) = ((L x x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e19145 x y z))) (e3884 x x y z))
theorem e19353 [Identities X] [FlexibleAll X] (x y z : X) : (s ((L x x y)*z) (1:X)) = (x*((a x x y)*z)) :=
  (e12439 (s ((L x x y)*z) (1:X)) ((L x x y)*z) (x*((a x x y)*z)) (e50 ((L x x y)*z)) (e19352 x y z))
theorem e19354 [Identities X] [FlexibleAll X] (x y z : X) : (a x (a x x y) z) = (1:X) :=
  (e19351 x y z (1:X) (e19353 x y z))
theorem e19355 [Identities X] (x y z u w : X) : (T (R x y z) u) = (R w y z) → (T x u) = w :=
  fun h1 => (e12658 (T x u) y z w (Eq.trans (e55 x u y z) h1))
theorem e19356 [Identities X] (x y : X) : (T (x*(s (1:X) x)) y) = (x*(s (1:X) x)) :=
  (Eq.trans (e2136 x (1:X) y) (congrArg (fun j : X => (x*(s j x))) (e526 y)))
theorem e19357 [Identities X] (x y z : X) : (T (x*(s (1:X) x)) y) = (z*(s (1:X) x)) → x = z :=
  fun h1 => (e18 x (s (1:X) x) z (Eq.trans (Eq.symm (e19356 x y)) h1))
theorem e19358 [Identities X] (x y : X) : (T x (K (s (1:X) x) y)) = x :=
  (Eq.symm (e19357 x (K (s (1:X) x) y) (T x (K (s (1:X) x) y)) (e2686 x (s (1:X) x) y)))
theorem e19359 [Identities X] (x y z u : X) : (T x (K (s (1:X) (R x y z)) u)) = x :=
  (e19355 x y z (K (s (1:X) (R x y z)) u) x (e19358 (R x y z) u))
theorem e19360 [Identities X] (x y z u w : X) : ((T x (K (s (1:X) (R x y z)) u))*w) = (x*w) :=
  (e20 (T x (K (s (1:X) (R x y z)) u)) x w (e19359 x y z u))
theorem e19361 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(y*(a z u w)))*(a z u (K w y))) = (x*((a z u w)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*(a z u w)))*j)) (Eq.symm (e12590 z u w y)))) (e3019 x y (a z u w)))
theorem e19362 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a x z (K u w))) = ((L x u (K w z))*y) :=
  (Eq.trans (e19058 x y z u w) (congrArg (fun j : X => (j*y)) (Eq.symm (e15531 x u w z))))
theorem e19363 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y (K z u))*(z*(a x u y))) = (x*((a x u y)*z)) :=
  (Eq.symm (e12526 (x*((a x u y)*z)) ((x*(z*(a x u y)))*(a x u (K y z))) ((L x y (K z u))*(z*(a x u y))) (Eq.symm (e19361 x z x u y)) (e19362 x (z*(a x u y)) u y z)))
theorem e19364 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(y*(a z u w)))*(a z u (K w (x*y)))) = ((L (a z u w) y x)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*(a z u w)))*j)) (Eq.symm (e12590 z u w (x*y))))) (e18689 x y (a z u w)))
theorem e19365 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(y*(a x z u)))*(a u z (K y x))) = ((L (a x z u) y x)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*(a x z u)))*j)) (e14643 x z u y))) (e19364 x y x z u))

end AimBound.Cert
