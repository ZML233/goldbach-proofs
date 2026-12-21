import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq011

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:13295. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e6863 [Identities X] (x y z : X) : ((b (L x y z) x)*(s (1:X) x)) = (x*(b (L x y z) (s (1:X) x))) :=
  (e2 x (x*(b (L x y z) (s (1:X) x))) ((b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))*(b (L x y z) (1:X))) ((b (L x y z) x)*(s (1:X) x)) (Eq.symm (e6844 x y z y z)) (Eq.symm (e6862 x y z)))
theorem e6864 [Identities X] (x y z : X) : (b (L x y z) (L (K x (b x (1:X))) y z)) = ((s (1:X) x)*(b (L x y z) x)) :=
  (e117 (L x y z) ((s (1:X) x)*(b (L x y z) x)) (L (K x (b x (1:X))) y z) (e5894 x y z))
theorem e6865 [Identities X] (x y z : X) : (b (L x y z) (K x (b (L x y z) (1:X)))) = ((s (1:X) x)*(b (L x y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e2436 x x y z))) (e6864 x y z))
theorem e6866 [Identities X] (x y z : X) : ((s (1:X) x)*(b (L x y z) x)) = (s (b (L x y z) x) x) :=
  (Eq.trans (Eq.symm (e6865 x y z)) (e5821 x y z))
theorem e6867 [Identities X] (x y z : X) : (s (s (b (L x y z) x) x) (b (L x y z) x)) = (s (1:X) x) :=
  (e19 (s (1:X) x) (b (L x y z) x) (s (b (L x y z) x) x) (e6866 x y z))
theorem e6868 [Identities X] (x y z : X) : (s (T (b (L x y z) x) (b x (1:X))) x) = ((b (L x y z) x)*(s (1:X) x)) :=
  (Eq.trans (e2629 (b (L x y z) x) x) (congrArg (fun j : X => ((b (L x y z) x)*j)) (e6867 x y z)))
theorem e6869 [Identities X] (x y z : X) : (s (T (b (L x y z) x) (b x (1:X))) x) = (x*(b (L x y z) (s (1:X) x))) :=
  (Eq.trans (e6868 x y z) (e6863 x y z))
theorem e6870 [Identities X] (x y z : X) : (s (b (L x y z) x) (b (L x y z) (1:X))) = x :=
  (e19 x (b (L x y z) (1:X)) (b (L x y z) x) (e3420 x y z))
theorem e6871 [Identities X] (x y z : X) : (R (s x (K y (b y z))) (K y (b y z)) z) = (s (x*z) (y*(s z y))) :=
  (Eq.trans (e49 x (K y (b y z)) z) (congrArg (fun j : X => (s (x*z) j)) (e4195 y z)))
theorem e6872 [Identities X] (x y z : X) : (R (x*(K (b y z) y)) (K y (b y z)) z) = (s (x*z) (y*(s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (K y (b y z)) z)) (e2795 x y (b y z)))) (e6871 x y z))
theorem e6873 [Identities X] (x y z : X) : (s (x*y) (z*(s y z))) = (x*(K (b z y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4194 (x*(K (b z y) z)) z y)) (e6872 x z y)))
theorem e6874 [Identities X] (x y z : X) : ((s x y)*(K (b z y) z)) = (s x (z*(s y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (z*(s y z)))) (e17 x y))) (e6873 (s x y) y z)))
theorem e6875 [Identities X] (x y z : X) : ((x*(s y x))*(K (b z x) z)) = (x*(s y (z*(s x z)))) :=
  (Eq.trans (e4132 x (s y x) z) (congrArg (fun j : X => (x*j)) (e6874 y x z)))
theorem e6876 [Identities X] (x y z : X) : (K x (y*(K z (b x (1:X))))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2474 y z (b x (1:X))))) (e2871 x (y*(K z (b x (1:X)))) z)))
theorem e6877 [Identities X] (x y z u : X) : (K (b x y) (z*(K u (b y x)))) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) (z*j))) (e2484 u x y))) (e6876 (b x y) z u))
theorem e6878 [Identities X] (x y : X) : (K (b x y) (y*(s x y))) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) j)) (e3195 x y))) (e6877 x y x y))
theorem e6879 [Identities X] (x y : X) : (s (T x (b x y)) (x*(s y x))) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (b x y)) j)) (e4903 x y))) (e165 (T x (b x y)) (s x y)))
theorem e6880 [Identities X] (x y : X) : (s (b (b x y) y) (x*(s y x))) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*(s y x)))) (e145 x y))) (e6879 x y))
theorem e6881 (x y z : X) : (b (s (T x (b x y)) z) (b (b x y) y)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (T x (b x y)) z) j)) (Eq.symm (e2178 x y (1:X))))) (e697 (T x (b x y)) z (1:X)))
theorem e6882 [Identities X] (x y : X) : (b (x*(s y x)) (b (b x y) y)) = (b y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (b x y) y))) (e2631 x y))) (e6881 x y (b y x)))
theorem e6883 [Identities X] (x y : X) : (s (b (b x y) y) (s (b (b x y) y) (x*(s y x)))) = ((x*(s y x))*(K (b y x) (x*(s y x)))) :=
  (Eq.trans (e2236 (b (b x y) y) (x*(s y x))) (congrArg (fun j : X => ((x*(s y x))*(K j (x*(s y x))))) (e6882 x y)))
theorem e6884 [Identities X] (x y : X) : ((x*(s y x))*(K (b y x) (x*(s y x)))) = (s (b (b x y) y) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (b x y) y) j)) (e6880 x y))) (e6883 x y)))
theorem e6885 [Identities X] (x y : X) : ((x*(s y x))*(K (b y x) y)) = (s (b (b x y) y) (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s y x))*j)) (e6878 y x))) (e6884 x y))
theorem e6886 [Identities X] (x y : X) : (s (b (b x y) y) (s x y)) = (x*(s y (y*(s x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6875 x y y)) (e6885 x y)))
theorem e6887 [Identities X] (x y : X) : (s (T x (b x y)) (s x y)) = (x*(s y (y*(s x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s x y))) (Eq.symm (e145 x y)))) (e6886 x y))
theorem e6888 [Identities X] (x y z : X) : ((b (L x y z) x)*(s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*(s (b (L x y z) x) (b (L x y z) (1:X)))))) = (s (T (b (L x y z) x) (b x (1:X))) (s (b (L x y z) x) (b (L x y z) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (b (L x y z) x) j) (s (b (L x y z) x) (b (L x y z) (1:X))))) (e6816 x y z))) (e6887 (b (L x y z) x) (b (L x y z) (1:X)))))
theorem e6889 [Identities X] (x y z : X) : ((b (L x y z) x)*(s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*(s (b (L x y z) x) (b (L x y z) (1:X)))))) = (s (T (b (L x y z) x) (b x (1:X))) x) :=
  (Eq.trans (e6888 x y z) (congrArg (fun j : X => (s (T (b (L x y z) x) (b x (1:X))) j)) (e6870 x y z)))
theorem e6890 [Identities X] (x y z : X) : ((b (L x y z) x)*(s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*x))) = (s (T (b (L x y z) x) (b x (1:X))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) x)*(s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*j)))) (e6870 x y z))) (e6889 x y z))
theorem e6891 [Identities X] (x y z : X) : (s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*x)) = (s (1:X) x) :=
  (e2 (b (L x y z) x) (s (1:X) x) (s (T (b (L x y z) x) (b x (1:X))) x) (s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*x)) (Eq.symm (e6868 x y z)) (e6890 x y z))
theorem e6892 [Identities X] (x y : X) : (b (s x (x*(s y x))) (s (T y (b y x)) (s y x))) = (T y (s x (x*(s y x)))) :=
  (Eq.symm (Eq.trans (e13 y (s x (x*(s y x)))) (congrArg (fun j : X => (b (s x (x*(s y x))) j)) (Eq.symm (e6887 y x)))))
theorem e6893 [Identities X] (x y : X) : (T x (y*(s x y))) = x :=
  (e1 (y*(s x y)) x (e2137 y x))
theorem e6894 [Identities X] (x y z : X) : (T (K x (b y z)) y) = (K x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x j) y)) (e43 z y))) (e2594 x (s z y) y))
theorem e6895 [Identities X] (x y z : X) : ((K x (s y z))*(T x z)) = (T (T x z) (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x z))) (e6894 x z y))) (e2639 x (b z y) z))
theorem e6896 [Identities X] (x y z : X) : (T (T x (y*(s x y))) (b (y*(s x y)) z)) = ((K x (s z (y*(s x y))))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s z (y*(s x y))))*j)) (e6893 x y))) (e6895 x z (y*(s x y)))))
theorem e6897 [Identities X] (x y z : X) : (T (T x (y*(s x y))) (b (y*(s x y)) z)) = (T x (s z (y*(s x y)))) :=
  (Eq.symm (Eq.trans (e2563 x (s z (y*(s x y)))) (Eq.symm (e6896 x y z))))
theorem e6898 [Identities X] (x y z : X) : (T x (s y (z*(s x z)))) = (T x (b (z*(s x z)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (z*(s x z)) y))) (e6893 x z))) (e6897 x z y)))
theorem e6899 [Identities X] (x y : X) : (b (s x (x*(s y x))) (s (T y (b y x)) (s y x))) = (T y (b (x*(s y x)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6892 x y))) (e6898 y x x))
theorem e6900 [Identities X] (x y z : X) : (K (b ((b x y)*x) z) y) = (K (b y z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b ((b x y)*j) z) y)) (e165 y x))) (e4303 (b x y) y z))
theorem e6901 [Identities X] (x y z u : X) : (T x (b ((b y x)*y) z)) = (b (u*(K (b x z) x)) (u*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*j) (u*x))) (e6900 y x z))) (e3030 u (b ((b y x)*y) z) x)))
theorem e6902 [Identities X] (x y z : X) : (T x (b ((b y x)*y) z)) = (T x (b x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6901 x y z (1:X)))) (e3030 (1:X) (b x z) x))
theorem e6903 [Identities X] (x y z : X) : (T x (b (y*(s x y)) z)) = (T x (b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (j*(s x y)) z))) (e97 x y))) (e6902 x (s x y) z))
theorem e6904 [Identities X] (x y : X) : (b (s x (x*(s y x))) (s (T y (b y x)) (s y x))) = (T y (b y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6899 x y))) (e6903 y x x))
theorem e6905 [Identities X] (x y z : X) : (b (s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*(s (b (L x y z) x) (b (L x y z) (1:X))))) (s (T (b (L x y z) x) (b x (1:X))) (s (b (L x y z) x) (b (L x y z) (1:X))))) = (T (b (L x y z) x) (b (b (L x y z) x) (b (L x y z) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*(s (b (L x y z) x) (b (L x y z) (1:X))))) (s (T (b (L x y z) x) j) (s (b (L x y z) x) (b (L x y z) (1:X)))))) (e6816 x y z))) (e6904 (b (L x y z) (1:X)) (b (L x y z) x)))
theorem e6906 [Identities X] (x y z : X) : (b (s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*x)) (s (T (b (L x y z) x) (b x (1:X))) (s (b (L x y z) x) (b (L x y z) (1:X))))) = (T (b (L x y z) x) (b (b (L x y z) x) (b (L x y z) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (b (L x y z) (1:X)) ((b (L x y z) (1:X))*j)) (s (T (b (L x y z) x) (b x (1:X))) (s (b (L x y z) x) (b (L x y z) (1:X)))))) (e6870 x y z))) (e6905 x y z))
theorem e6907 [Identities X] (x y z : X) : (b (s (1:X) x) (s (T (b (L x y z) x) (b x (1:X))) (s (b (L x y z) x) (b (L x y z) (1:X))))) = (T (b (L x y z) x) (b (b (L x y z) x) (b (L x y z) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (T (b (L x y z) x) (b x (1:X))) (s (b (L x y z) x) (b (L x y z) (1:X)))))) (e6891 x y z))) (e6906 x y z))
theorem e6908 [Identities X] (x y z : X) : (T (b (L x y z) x) (b (b (L x y z) x) (b (L x y z) (1:X)))) = (b (s (1:X) x) (s (T (b (L x y z) x) (b x (1:X))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (s (T (b (L x y z) x) (b x (1:X))) j))) (e6870 x y z))) (e6907 x y z)))
theorem e6909 [Identities X] (x y z : X) : (T (b (L x y z) x) (b (b (L x y z) x) (b (L x y z) (1:X)))) = (b (s (1:X) x) (x*(b (L x y z) (s (1:X) x)))) :=
  (Eq.trans (e6908 x y z) (congrArg (fun j : X => (b (s (1:X) x) j)) (e6869 x y z)))
theorem e6910 [Identities X] (x y z : X) : (b (s (1:X) x) (x*(b (L x y z) (s (1:X) x)))) = (T (b (L x y z) x) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (L x y z) x) j)) (e6816 x y z))) (e6909 x y z)))
theorem e6911 [Identities X] (x y z : X) : (T (b (L x y z) x) (b x (1:X))) = (b (s (1:X) x) (s (1:X) (L x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e3446 x y z))) (e6910 x y z)))
theorem e6912 [Identities X] (x y : X) : (s (b x y) (s (b x y) y)) = (y*(K (b x (1:X)) y)) :=
  (Eq.trans (e4380 (b x y) y) (congrArg (fun j : X => (y*j)) (e2941 x y y)))
theorem e6913 [Identities X] (x y z : X) : ((s x (y*z))*(K y z)) = (s x (z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (z*y))) (e17 x (y*z)))) (e4401 (s x (y*z)) y z)))
theorem e6914 [Identities X] (x y z : X) : (K x (T y (s x z))) = (K x (T y (b z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6782 y x z))) (e4748 x y (s x z))))
theorem e6915 [Identities X] (x y z : X) : ((s x y)*(K x (T z (b y x)))) = ((K x z)*(s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e6914 x z y))) (e2557 (s x y) x z))
theorem e6916 [Identities X] (x y z : X) : ((s x y)*(K x (T z y))) = ((K x z)*(s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e3368 x z y))) (e6915 x y z))
theorem e6917 [Identities X] (x y : X) : ((s x (x*y))*(K x y)) = ((K x y)*(s x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (x*y))*j)) (e3824 x y))) (e6916 x (x*y) y))
theorem e6918 [Identities X] (x y : X) : ((K x y)*(s x (x*y))) = (s x (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6913 x x y)) (e6917 x y)))
theorem e6919 [Identities X] (x y : X) : ((K x y)*(s y (x*y))) = (s y (y*x)) :=
  (e2616 y x (s y (y*x)) (s y (x*y)) (e6918 y x))
theorem e6920 [Identities X] (x y : X) : ((K (b x (1:X)) y)*(R x (b x (1:X)) y)) = (s y (y*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) y)*j)) (Eq.symm (e2073 x y)))) (e6919 (b x (1:X)) y))
theorem e6921 [Identities X] (x y : X) : (x*(K (x*(b y (1:X))) y)) = ((b y x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e5774 x y)))) (e7 x y))
theorem e6922 [Identities X] (x y : X) : (s ((b x y)*x) (T (y*(b x (1:X))) x)) = (s y (y*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (y*(b x (1:X))) x))) (e6921 y x))) (e3055 y (y*(b x (1:X))) x))
theorem e6923 [Identities X] (x y : X) : (s ((b x y)*x) (T (y*(b x (1:X))) x)) = ((K (b x (1:X)) y)*(R x (b x (1:X)) y)) :=
  (Eq.trans (e6922 x y) (Eq.symm (e6920 x y)))
theorem e6924 [Identities X] (x y : X) : (s ((b x y)*x) (((b x y)*x)*(b x (1:X)))) = ((K (b x (1:X)) y)*(R x (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x y)*x) j)) (Eq.symm (e5826 x y)))) (e6923 x y))
theorem e6925 [Identities X] (x y : X) : ((b x (1:X))*(s y (b x (1:X)))) = (y*(K (b x (1:X)) (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e4378 x y))) (e3195 y (b x (1:X)))))
theorem e6926 [Identities X] (x y : X) : (K (b x (1:X)) (y*x)) = (K (b x (1:X)) (x*y)) :=
  (e2 y (K (b x (1:X)) (x*y)) ((b x (1:X))*(s y (b x (1:X)))) (K (b x (1:X)) (y*x)) (Eq.symm (e6925 x y)) (Eq.symm (e3208 x y)))
theorem e6927 [Identities X] (x y : X) : (K (b x (1:X)) ((b x y)*x)) = (K (b x (1:X)) y) :=
  (Eq.trans (e6926 x (b x y)) (congrArg (fun j : X => (K (b x (1:X)) j)) (e3 x y)))
theorem e6928 [Identities X] (x y : X) : ((K (b x (1:X)) ((b x y)*x))*(s ((b x y)*x) (T ((b x (1:X))*y) x))) = (s ((b x y)*x) (((b x y)*x)*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) ((b x y)*x))*(s ((b x y)*x) j))) (e2050 x y))) (e6919 (b x (1:X)) ((b x y)*x)))
theorem e6929 [Identities X] (x y : X) : ((K (b x (1:X)) y)*(s ((b x y)*x) (T ((b x (1:X))*y) x))) = (s ((b x y)*x) (((b x y)*x)*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s ((b x y)*x) (T ((b x (1:X))*y) x)))) (e6927 x y))) (e6928 x y))
theorem e6930 [Identities X] (x y : X) : (s ((b x y)*x) (T ((b x (1:X))*y) x)) = (R x (b x (1:X)) y) :=
  (e2 (K (b x (1:X)) y) (R x (b x (1:X)) y) (s ((b x y)*x) (((b x y)*x)*(b x (1:X)))) (s ((b x y)*x) (T ((b x (1:X))*y) x)) (Eq.symm (e6924 x y)) (e6929 x y))
theorem e6931 [Identities X] (x y : X) : (s ((b x y)*x) (T ((b x (1:X))*y) x)) = (R x (b x (1:X)) ((b x y)*x)) :=
  (Eq.symm (Eq.trans (e2073 x ((b x y)*x)) (congrArg (fun j : X => (s ((b x y)*x) j)) (e2050 x y))))
theorem e6932 [Identities X] (x y : X) : (R x (b x (1:X)) ((b x y)*x)) = (R x (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e6930 x y)) (e6931 x y)))
theorem e6933 [Identities X] (x y : X) : (R x (b x (1:X)) (x*(s y x))) = (R x (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b x (1:X)) j)) (e738 x y x))) (e6932 x (x*(s y x)))))
theorem e6934 [Identities X] (x y : X) : (R x (b x (1:X)) (b y (T x (b y (1:X))))) = (R x (b x (1:X)) (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b x (1:X)) j)) (Eq.symm (e2158 y x)))) (e6933 x (b y x)))
theorem e6935 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(y*z)) = (y*(z*(K (b x (1:X)) x))) :=
  (Eq.trans (e3415 x y z) (congrArg (fun j : X => (y*j)) (e579 x z)))
theorem e6936 [Identities X] (x y z u : X) : ((x*(y*(K (b z (1:X)) z)))*u) = ((K (b z (1:X)) z)*((x*y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e6935 z x y))) (e1573 z (x*y) u))
theorem e6937 [Identities X] (x y z u : X) : (s ((K (b x (1:X)) x)*((y*z)*u)) ((z*(K (b x (1:X)) x))*u)) = (R y (z*(K (b x (1:X)) x)) u) :=
  (Eq.symm (Eq.trans (e48 y (z*(K (b x (1:X)) x)) u) (congrArg (fun j : X => (s j ((z*(K (b x (1:X)) x))*u))) (e6936 y z x u))))
theorem e6938 [Identities X] (x y z u : X) : (s ((K (b x (1:X)) x)*((y*z)*u)) ((K (b x (1:X)) x)*(z*u))) = (R y (z*(K (b x (1:X)) x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K (b x (1:X)) x)*((y*z)*u)) j)) (e1797 z x u))) (e6937 x y z u))
theorem e6939 [Identities X] (x y z : X) : (R ((K x (b x (1:X)))*(s y z)) z (K (b x (1:X)) x)) = (s y (z*(K (b x (1:X)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z (K (b x (1:X)) x))) (e2181 x y z))) (e5168 x y z))
theorem e6940 [Identities X] (x y z : X) : (s x (y*(K (b z (1:X)) z))) = ((K z (b z (1:X)))*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2017 ((K z (b z (1:X)))*(s x y)) y z)) (e6939 z x y)))
theorem e6941 [Identities X] (x y z : X) : (s x ((K (b y (1:X)) y)*z)) = ((K y (b y (1:X)))*(s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e579 y z)))) (e6940 x z y))
theorem e6942 [Identities X] (x y z u : X) : ((K x (b x (1:X)))*(s ((K (b x (1:X)) x)*((y*z)*u)) (z*u))) = (R y (z*(K (b x (1:X)) x)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e6938 x y z u)) (e6941 ((K (b x (1:X)) x)*((y*z)*u)) x (z*u))))
theorem e6943 [Identities X] (x y z u : X) : ((K x (b x (1:X)))*(R ((K (b x (1:X)) x)*y) z u)) = (R y (z*(K (b x (1:X)) x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*j)) (e1575 x y z u))) (e6942 x y z u))
theorem e6944 [Identities X] (x y z u : X) : (R x (y*(K (b z (1:X)) z)) u) = (R x y u) :=
  (Eq.trans (Eq.symm (e6943 z x y u)) (e5312 z x y u))
theorem e6945 [Identities X] (x y z : X) : (R x (s (1:X) y) z) = (R x (b y (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j z)) (e46 y))) (e6944 x (s (1:X) y) y z)))
theorem e6946 [Identities X] (x y z : X) : (b (R (s (1:X) (s (1:X) x)) (s (1:X) y) z) (1:X)) = (s (1:X) (R x (b y (1:X)) z)) :=
  (Eq.trans (e1523 x (s (1:X) y) z) (congrArg (fun j : X => (s (1:X) j)) (e6945 x y z)))
theorem e6947 [Identities X] (x y z : X) : (b (b (R (s (1:X) (s (1:X) x)) (s (1:X) y) z) (1:X)) (1:X)) = (R x (b y (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e6946 x y z)))) (e97 (1:X) (R x (b y (1:X)) z)))
theorem e6948 [Identities X] (x y z : X) : (R (b (s (1:X) x) (1:X)) (s (1:X) y) z) = (R x (b y (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e6947 x y z)) (e1545 (s (1:X) x) (s (1:X) y) z)))
theorem e6949 [Identities X] (x y : X) : (R (b (s (1:X) x) (1:X)) (s (1:X) x) (b y x)) = (R x (b x (1:X)) (b y (T x (b y (1:X))))) :=
  (Eq.trans (e6948 x x (b y x)) (Eq.symm (e6934 x y)))
theorem e6950 [Identities X] (x y z : X) : (T (s x ((s y z)*x)) (b z y)) = (R (b (s y z) (1:X)) (s y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x ((s y z)*x)) j)) (e43 y z))) (e1756 x (s y z) z))
theorem e6951 [Identities X] (x y : X) : (T (s (b x y) ((s (1:X) y)*(b x y))) (b y (1:X))) = (R y (b y (1:X)) (b x (T y (b x (1:X))))) :=
  (Eq.trans (e6950 (b x y) (1:X) y) (e6949 y x))
theorem e6952 [Identities X] (x y z : X) : (T (s (b (L x y z) x) (s (b (L x y z) x) x)) (b x (1:X))) = (R x (b x (1:X)) (b (L x y z) (T x (b (L x y z) (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (b (L x y z) x) j) (b x (1:X)))) (e6866 x y z))) (e6951 (L x y z) x))
theorem e6953 [Identities X] (x y z : X) : (R x (b x (1:X)) (b (L x y z) (T x (b (L x y z) (1:X))))) = (T (x*(K (b (L x y z) (1:X)) x)) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e6912 (L x y z) x))) (e6952 x y z)))
theorem e6954 [Identities X] (x y : X) : (T (x*(K y x)) (b x (1:X))) = (b (b x (1:X)) (K y x)) :=
  (Eq.trans (e13 (x*(K y x)) (b x (1:X))) (congrArg (fun j : X => (b (b x (1:X)) j)) (e3643 x y)))
theorem e6955 [Identities X] (x y z : X) : (R x (b x (1:X)) (b (L x y z) (T x (b (L x y z) (1:X))))) = (b (b x (1:X)) (K (b (L x y z) (1:X)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6953 x y z))) (e6954 x (b (L x y z) (1:X))))
theorem e6956 [Identities X] (x y z : X) : (R x (b x (1:X)) (b (L x y z) x)) = (b (b x (1:X)) (K (b (L x y z) (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6955 x y z)) (e6934 x (L x y z))))
theorem e6957 [Identities X] (x y z u : X) : (b (x*(y*(K z (b u (1:X))))) (x*y)) = (K (b (L u y x) (1:X)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e2479 x y z (b u (1:X))))) (e2383 u z y x))
theorem e6958 [Identities X] (x y z : X) : (b (x*(y*(K z (b z (1:X))))) (((K z (b z (1:X)))*x)*(T y (K z (b z (1:X)))))) = (a x (K z (b z (1:X))) (T y (K z (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K z (b z (1:X))))) (j*(T y (K z (b z (1:X))))))) (Eq.symm (e944 z x)))) (e3688 x y (K z (b z (1:X)))))
theorem e6959 [Identities X] (x y z : X) : (b (x*(y*(K z (b z (1:X))))) (((K z (b z (1:X)))*x)*y)) = (a x (K z (b z (1:X))) (T y (K z (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K z (b z (1:X))))) (((K z (b z (1:X)))*x)*j))) (e577 y z))) (e6958 x y z))
theorem e6960 [Identities X] (x y z : X) : (b (x*(y*(K z (b z (1:X))))) ((K z (b z (1:X)))*(x*y))) = (a x (K z (b z (1:X))) (T y (K z (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K z (b z (1:X))))) j)) (e5713 z x y))) (e6959 x y z))
theorem e6961 [Identities X] (x y z : X) : (b (x*(y*(K z (b z (1:X))))) ((K z (b z (1:X)))*(x*y))) = (a x (K z (b z (1:X))) y) :=
  (Eq.trans (e6960 x y z) (congrArg (fun j : X => (a x (K z (b z (1:X))) j)) (e577 y z)))
theorem e6962 [Identities X] (x y z : X) : ((b (x*(y*(K z (b z (1:X))))) (x*y))*(K z (b z (1:X)))) = (a x (K z (b z (1:X))) y) :=
  (Eq.trans (Eq.symm (e4724 (x*(y*(K z (b z (1:X))))) z (x*y))) (e6961 x y z))
theorem e6963 [Identities X] (x y z : X) : ((K (b (L x y z) (1:X)) x)*(K x (b x (1:X)))) = (a z (K x (b x (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (b x (1:X))))) (e6957 z y x x))) (e6962 z y x))
theorem e6964 [Identities X] (x y z : X) : (x*(K (b y (1:X)) y)) = (y*z) → ((b (b y (1:X)) (1:X))*z) = x :=
  fun h1 => (e1581 y ((b (b y (1:X)) (1:X))*z) x (Eq.trans (e1825 y z) (Eq.symm h1)))
theorem e6965 [Identities X] (x y : X) : (b (s (1:X) x) (K y x)) = (x*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e1313 y x))) (e274 x (K y x)))
theorem e6966 [Identities X] (x y : X) : ((b (b x (1:X)) (K y x))*(K (b x (1:X)) x)) = (x*(K y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5729 x (K y x)))) (e6965 x y))
theorem e6967 [Identities X] (x y : X) : ((b (b x (1:X)) (1:X))*(K y x)) = (b (b x (1:X)) (K y x)) :=
  (e6964 (b (b x (1:X)) (K y x)) x (K y x) (e6966 x y))
theorem e6968 [Identities X] (x y : X) : (x*((K y x)*(K x (b x (1:X))))) = (b (b x (1:X)) (K y x)) :=
  (Eq.trans (e6842 x (K y x)) (e6967 x y))
theorem e6969 [Identities X] (x y z : X) : (b (b x (1:X)) (K (b (L x y z) (1:X)) x)) = (x*(a z (K x (b x (1:X))) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e6963 x y z))) (e6968 x (b (L x y z) (1:X)))))
theorem e6970 [Identities X] (x y z : X) : (R x (b x (1:X)) (b (L x y z) x)) = (x*(a z (K x (b x (1:X))) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6956 x y z))) (e6969 x y z))
theorem e6971 [Identities X] (x y z : X) : (b (s x (y*z)) (s x (z*y))) = (K y z) :=
  (e117 (s x (y*z)) (K y z) (s x (z*y)) (e6913 x y z))
theorem e6972 [Identities X] (x y z u : X) : (b (s x ((b y (1:X))*(b (L y z u) y))) (s x (b (L y z u) (1:X)))) = (K (b y (1:X)) (b (L y z u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x ((b y (1:X))*(b (L y z u) y))) (s x j))) (e5792 y z u))) (e6971 x (b y (1:X)) (b (L y z u) y)))
theorem e6973 [Identities X] (x y z : X) : (b (R x (b x (1:X)) (b (L x y z) x)) (s (b (L x y z) x) (b (L x y z) (1:X)))) = (K (b x (1:X)) (b (L x y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (b (L x y z) x) (b (L x y z) (1:X))))) (Eq.symm (e2073 x (b (L x y z) x))))) (e6972 (b (L x y z) x) x y z))
theorem e6974 [Identities X] (x y z : X) : (b (R x (b x (1:X)) (b (L x y z) x)) x) = (K (b x (1:X)) (b (L x y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (b x (1:X)) (b (L x y z) x)) j)) (e6870 x y z))) (e6973 x y z))
theorem e6975 [Identities X] (x y z : X) : (b (x*(a y (K x (b x (1:X))) z)) x) = (K (b x (1:X)) (b (L x z y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e6970 x z y))) (e6974 x z y))
theorem e6976 [Identities X] (x y z : X) : (K (b x (1:X)) (b (L x y z) x)) = (b (x*(1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) x)) (e3405 z x y))) (e6975 x z y)))
theorem e6977 [Identities X] (x y z : X) : (K (b x (1:X)) (b (L x y z) x)) = (b x x) :=
  (Eq.trans (e6976 x y z) (congrArg (fun j : X => (b j x)) (e11 x)))
theorem e6978 [Identities X] (x y z : X) : (K (b x (1:X)) (b (L x y z) x)) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e6977 x y z))) (e243 x))
theorem e6979 [Identities X] (x y z : X) : (T (b x (1:X)) (b (L x y z) x)) = (b x (1:X)) :=
  (e627 (b x (1:X)) (b (L x y z) x) (e6978 x y z))
theorem e6980 [Identities X] (x y z : X) : (T (b (L x y z) x) (b x (1:X))) = (b (L x y z) x) :=
  (e1 (b x (1:X)) (b (L x y z) x) (e6979 x y z))
theorem e6981 [Identities X] (x y z : X) : (b (s (1:X) x) (s (1:X) (L x y z))) = (b (L x y z) x) :=
  (Eq.trans (Eq.symm (e6911 x y z)) (e6980 x y z))
theorem e6982 [Identities X] (x y z : X) : (b (s (1:X) x) (s (1:X) (L x y z))) = (s x (L x y z)) :=
  (Eq.symm (Eq.trans (e5824 x y z) (Eq.symm (e6981 x y z))))
theorem e6983 [Identities X] (x y : X) : ((b (s (1:X) x) y)*(s (1:X) x)) = ((b (b x (1:X)) y)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) x))) (e5729 x y))) (e2197 (b (b x (1:X)) y) x))
theorem e6984 [Identities X] (x y z : X) : ((b (b x (1:X)) (s (1:X) (L x y z)))*(b x (1:X))) = ((s x (L x y z))*(s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) x))) (e6982 x y z))) (e6983 x (s (1:X) (L x y z)))))
theorem e6985 [Identities X] (x y z : X) : ((s (b x (1:X)) (L (b x (1:X)) y z))*(s (1:X) (b x (1:X)))) = ((b x (s (1:X) (L (b x (1:X)) y z)))*x) :=
  (Eq.trans (Eq.symm (e6984 (b x (1:X)) y z)) (e2087 x (s (1:X) (L (b x (1:X)) y z))))
theorem e6986 [Identities X] (x y z : X) : ((s (b x (1:X)) (L (b x (1:X)) y z))*x) = ((b x (s (1:X) (L (b x (1:X)) y z)))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (b x (1:X)) (L (b x (1:X)) y z))*j)) (e165 (1:X) x))) (e6985 x y z))
theorem e6987 [Identities X] (x y z : X) : ((b (L (b x (1:X)) y z) (b x (1:X)))*x) = ((b x (s (1:X) (L (b x (1:X)) y z)))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e5824 (b x (1:X)) y z))) (e6986 x y z))
theorem e6988 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(y*x)) = (y*(s (1:X) (s (1:X) x))) :=
  (e16 (y*(s (1:X) (s (1:X) x))) (K x (b x (1:X))) (y*x) ((K (b x (1:X)) x)*(y*x)) (e1474 y x) (e1584 x (y*x)))
theorem e6989 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(y*(T x z))) = (y*(s (1:X) (s (1:X) (T x z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(T x z)))) (e1121 x z))) (e6988 (T x z) y))
theorem e6990 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(y*(T x z))) = (y*(T (s (1:X) (s (1:X) x)) z)) :=
  (Eq.trans (e6989 x y z) (congrArg (fun j : X => (y*j)) (e1124 x z)))
theorem e6991 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(y*(b (b x z) z))) = (y*(T (s (1:X) (s (1:X) x)) (b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(y*j))) (e145 x z))) (e6990 x y (b x z)))
theorem e6992 [Identities X] (x y z : X) : ((b (L (b x (1:X)) y z) (b x (1:X)))*(T (s (1:X) (s (1:X) x)) (b x (1:X)))) = ((K (b x (1:X)) x)*(b (L (b x (1:X)) y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e5792 (b x (1:X)) y z))) (e6991 x (b (L (b x (1:X)) y z) (b x (1:X))) (1:X))))
theorem e6993 [Identities X] (x y : X) : ((b x (1:X))*(K (b y (1:X)) y)) = (b x (K (b y (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K (b y (1:X)) y))) (e2017 x (b x (1:X)) y))) (e414 x (K (b y (1:X)) y))))
theorem e6994 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(b y (1:X))) = (b y (K (b x (1:X)) x)) :=
  (Eq.trans (e579 x (b y (1:X))) (e6993 y x))
theorem e6995 [Identities X] (x y z : X) : ((b (L (b x (1:X)) y z) (b x (1:X)))*(T (s (1:X) (s (1:X) x)) (b x (1:X)))) = (b (L (b x (1:X)) y z) (K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6992 x y z))) (e6994 x (L (b x (1:X)) y z)))
theorem e6996 [Identities X] (x y z : X) : (b (L (b x (1:X)) y z) (K (b x (1:X)) x)) = ((b x (1:X))*(b (L (b x (1:X)) y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x (1:X)) y z) j)) (Eq.symm (e27 x)))) (e674 (b x (1:X)) y z x))
theorem e6997 [Identities X] (x y z : X) : ((b (L (b x (1:X)) y z) (b x (1:X)))*(T (s (1:X) (s (1:X) x)) (b x (1:X)))) = ((b x (1:X))*(b (L (b x (1:X)) y z) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6995 x y z))) (e6996 x y z))
theorem e6998 [Identities X] (x y z : X) : ((b (L (b x (1:X)) y z) (b x (1:X)))*x) = ((b x (1:X))*(b (L (b x (1:X)) y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (b x (1:X)) y z) (b x (1:X)))*j)) (e108 x))) (e6997 x y z))
theorem e6999 [Identities X] (x y z : X) : ((b x (s (1:X) (L (b x (1:X)) y z)))*x) = ((b x (1:X))*(b (L (b x (1:X)) y z) x)) :=
  (Eq.trans (Eq.symm (e6987 x y z)) (e6998 x y z))
theorem e7000 [Identities X] (x y : X) : (b ((K x (b x (1:X)))*y) (1:X)) = (b y (K (b x (1:X)) x)) :=
  (Eq.trans (e1870 x y (1:X)) (congrArg (fun j : X => (b y j)) (e8 (K (b x (1:X)) x))))
theorem e7001 [Identities X] (x y : X) : (b (x*(K y (b y (1:X)))) (1:X)) = (b x (K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e944 y x))) (e7000 y x))
theorem e7002 [Identities X] (x y z : X) : (b (L (b x (1:X)) y z) (K (b x (1:X)) x)) = (b (L (s (1:X) x) y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5795 x y z))) (e7001 (L (b x (1:X)) y z) x)))
theorem e7003 [Identities X] (x y z : X) : ((b x (1:X))*(b (L (b x (1:X)) y z) x)) = (b (L (s (1:X) x) y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7002 x y z)) (e6996 x y z)))
theorem e7004 [Identities X] (x y z : X) : ((b x (s (1:X) (L (b x (1:X)) y z)))*x) = (b (L (s (1:X) x) y z) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6999 x y z))) (e7003 x y z))
theorem e7005 [Identities X] (x y z : X) : (b (b (L (b x (1:X)) y z) (b x (1:X))) ((b x (s (1:X) (L (b x (1:X)) y z)))*x)) = x :=
  (e117 (b (L (b x (1:X)) y z) (b x (1:X))) x ((b x (s (1:X) (L (b x (1:X)) y z)))*x) (e6987 x y z))
theorem e7006 [Identities X] (x y z : X) : (b (b (L (b x (1:X)) y z) (b x (1:X))) (b (L (s (1:X) x) y z) (1:X))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L (b x (1:X)) y z) (b x (1:X))) j)) (e7004 x y z))) (e7005 x y z))
theorem e7007 [Identities X] (x y z : X) : (b (b x (1:X)) (b (L x y z) (1:X))) = (b (L x y z) x) :=
  (e117 (b x (1:X)) (b (L x y z) x) (b (L x y z) (1:X)) (e5912 x y z))
theorem e7008 [Identities X] (x y : X) : ((b x y)*(K (b x (1:X)) x)) = (b (b (b x (1:X)) (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e1954 x y)) (e579 x (b x y))))
theorem e7009 [Identities X] (x y z : X) : ((b x (b (L (b x (1:X)) y z) (1:X)))*(K (b x (1:X)) x)) = (b (L (b x (1:X)) y z) (b x (1:X))) :=
  (Eq.trans (e7008 x (b (L (b x (1:X)) y z) (1:X))) (e7007 (b x (1:X)) y z))
theorem e7010 [Identities X] (x y z : X) : (b (x*(K (b y (1:X)) y)) z) = (b x ((K y (b y (1:X)))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K y (b y (1:X)))*z))) (e1868 y x))) (e1869 y (x*(K (b y (1:X)) y)) z)))
theorem e7011 [Identities X] (x y z : X) : (b (x*(K (b y (1:X)) y)) (z*(K (b y (1:X)) y))) = (b x z) :=
  (Eq.trans (e7010 x y (z*(K (b y (1:X)) y))) (congrArg (fun j : X => (b x j)) (e1868 y z)))
theorem e7012 [Identities X] (x y z : X) : (T x (b x y)) = (b ((b x y)*(K (b z (1:X)) z)) (y*(K (b z (1:X)) z))) :=
  (Eq.trans (e145 x y) (Eq.symm (e7011 (b x y) z y)))
theorem e7013 [Identities X] (x y z : X) : (b (b (L (b x (1:X)) y z) (b x (1:X))) ((b (L (b x (1:X)) y z) (1:X))*(K (b x (1:X)) x))) = (T x (b x (b (L (b x (1:X)) y z) (1:X)))) :=
  (Eq.symm (Eq.trans (e7012 x (b (L (b x (1:X)) y z) (1:X)) x) (congrArg (fun j : X => (b j ((b (L (b x (1:X)) y z) (1:X))*(K (b x (1:X)) x)))) (e7009 x y z))))
theorem e7014 [Identities X] (x y z : X) : (b (b (L (b x (1:X)) y z) (b x (1:X))) (b (L (b x (1:X)) y z) (K (b x (1:X)) x))) = (T x (b x (b (L (b x (1:X)) y z) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L (b x (1:X)) y z) (b x (1:X))) j)) (e6993 (L (b x (1:X)) y z) x))) (e7013 x y z))
theorem e7015 [Identities X] (x y z : X) : (b (b (L (b x (1:X)) y z) (b x (1:X))) (b (L (s (1:X) x) y z) (1:X))) = (T x (b x (b (L (b x (1:X)) y z) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L (b x (1:X)) y z) (b x (1:X))) j)) (e7002 x y z))) (e7014 x y z))
theorem e7016 [Identities X] (x y z : X) : (T x (b x (b (L (b x (1:X)) y z) (1:X)))) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e7006 x y z)) (e7015 x y z)))
theorem e7017 [Identities X] (x y : X) : (T x (b x (b (b (y*x) y) (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b x (b j (1:X))))) (e38 x y))) (e7016 x x y))
theorem e7018 [Identities X] (x y : X) : (s (s (1:X) x) (T y (b y (b x (1:X))))) = (b y (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (1:X) x) (T y (b y j)))) (e146 (1:X) x))) (e2188 (s (1:X) x) y))
theorem e7019 [Identities X] (x y : X) : (s (s (1:X) (b (x*y) x)) y) = (b y (s (1:X) (b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (1:X) (b (x*y) x)) j)) (e7017 y x))) (e7018 (b (x*y) x) y))
theorem e7020 [Identities X] (x y : X) : (T (b (b x y) (1:X)) (b y x)) = (b (b x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (b x y) (1:X)) j)) (e164 x y))) (e3576 (b (b x y) (1:X)) (b x y) x))
theorem e7021 [Identities X] (x y : X) : (K (b (b x y) (1:X)) (b y x)) = (1:X) :=
  (e0 (b (b x y) (1:X)) (b y x) (e7020 x y))
theorem e7022 [Identities X] (x y : X) : (K (b (b (x*y) x) (1:X)) y) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b (x*y) x) (1:X)) j)) (e9 x y))) (e7021 (x*y) x))
theorem e7023 [Identities X] (x y : X) : (s (K (b x (1:X)) y) x) = (T (s (1:X) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e2360 x y))) (e468 x (1:X) y))
theorem e7024 [Identities X] (x y : X) : (T (s (1:X) (b (x*y) x)) y) = (s (1:X) (b (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (x*y) x))) (e7022 x y))) (e7023 (b (x*y) x) y)))
theorem e7025 [Identities X] (x y z : X) : ((s (T x y) y)*(T y z)) = (T (x*(K y z)) y) :=
  (Eq.trans (e2443 (T x y) y z) (Eq.symm (e2715 x y z)))
theorem e7026 [Identities X] (x y z : X) : (T ((s (1:X) (b (x*y) x))*(K y z)) y) = ((s (s (1:X) (b (x*y) x)) y)*(T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s j y)*(T y z))) (e7024 x y))) (e7025 (s (1:X) (b (x*y) x)) y z)))
theorem e7027 [Identities X] (x y z : X) : (T ((s (1:X) (b (x*y) x))*(K y z)) y) = ((b y (s (1:X) (b (x*y) x)))*(T y z)) :=
  (Eq.trans (e7026 x y z) (congrArg (fun j : X => (j*(T y z))) (e7019 x y)))
theorem e7028 [Identities X] (x y z : X) : (b (s (1:X) (x*(L (b x (1:X)) y z))) (b (L (b x (1:X)) y z) (1:X))) = (b (b x (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (L (b x (1:X)) y z) (1:X)))) (Eq.symm (e5799 x y z)))) (e6816 (b x (1:X)) y z))
theorem e7029 [Identities X] (x y : X) : (b x (K (b x (1:X)) y)) = (T (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e5624 (b x (1:X)) y)))) (e570 x (1:X) (T (b x (1:X)) y)))
theorem e7030 [Identities X] (x y z : X) : (T (b (b (x*y) x) (1:X)) z) = (b (b (x*y) x) (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (x*y) x) j)) (e6813 x y z))) (e7029 (b (x*y) x) z)))
theorem e7031 [Identities X] (x y z : X) : (T (b (L (b x (1:X)) x y) (1:X)) z) = (b (b (y*x) y) (K x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b j (1:X)) z)) (Eq.symm (e38 x y)))) (e7030 y x z))
theorem e7032 [Identities X] (x y z u : X) : (T (b (L (b x (1:X)) x y) (1:X)) (x*(L (b x (1:X)) z u))) = (b (b (y*x) y) (1:X)) :=
  (Eq.trans (e7031 x y (x*(L (b x (1:X)) z u))) (congrArg (fun j : X => (b (b (y*x) y) j)) (e5913 x z u)))
theorem e7033 [Identities X] (x y z : X) : (L x (b y z) (b (b y z) z)) = (L x (b y z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y z) j)) (e145 y z))) (e5149 x (b y z) y))
theorem e7034 [Identities X] (x y z : X) : (b (x*(K y x)) z) = ((K x y)*(b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e2350 y x))) (e2903 y x z))
theorem e7035 [Identities X] (x y z : X) : ((x*(K y z))*(b (T y z) (1:X))) = (x*(b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (1:X)))) (e2474 x y z))) (e4640 (x*(K y z)) z y)))
theorem e7036 [Identities X] (x y z : X) : ((x*(K (y*(K z y)) z))*(b y (1:X))) = (x*(b (y*(K z y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K (y*(K z y)) z))*(b j (1:X)))) (e2592 y z))) (e7035 x (y*(K z y)) z))
theorem e7037 [Identities X] (x y z : X) : ((x*(K y z))*(b y (1:X))) = (x*(b (y*(K z y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b y (1:X)))) (e5192 y z))) (e7036 x y z))
theorem e7038 [Identities X] (x y z : X) : ((x*(K y z))*(b y (1:X))) = (x*((K y z)*(b y (1:X)))) :=
  (Eq.trans (e7037 x y z) (congrArg (fun j : X => (x*j)) (e7034 y z (1:X))))
theorem e7039 [Identities X] (x y z : X) : (L (b x (1:X)) (K x y) z) = (b x (1:X)) :=
  (e230 z (K x y) (b x (1:X)) (b x (1:X)) (e7038 z x y))
theorem e7040 [Identities X] (x y z : X) : (K x (K (b y (1:X)) z)) = (K z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3354 z y x)) (e2585 z (b y (1:X)) x)))
theorem e7041 [Identities X] (x y : X) : (b (K x y) (b x (K x y))) = (b x (1:X)) :=
  (e117 (K x y) (b x (1:X)) (b x (K x y)) (e3098 x y))
theorem e7042 [Identities X] (x y z : X) : ((K (b x (1:X)) y)*(b x (K x z))) = ((K x z)*(T (b x (1:X)) y)) :=
  (Eq.trans (e2849 x y (K x z)) (congrArg (fun j : X => ((K x z)*(T j y))) (e7041 x z)))
theorem e7043 [Identities X] (x y z : X) : (K x (K y (T z x))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2558 y z x)))) (e2801 x (K y z)))
theorem e7044 [Identities X] (x y z : X) : (K x (K y (T z x))) = (K x (K z y)) :=
  (Eq.trans (e7043 x y z) (e3184 x y z))
theorem e7045 [Identities X] (x y z : X) : (K x (K (b y (K y x)) z)) = (K x (K z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3632 y x z)))) (e7044 x (b y (1:X)) z))
theorem e7046 [Identities X] (x y z : X) : (b (K x y) (K z (K y x))) = (K y (T x z)) :=
  (e117 (K x y) (K y (T x z)) (K z (K y x)) (e3185 x y z))
theorem e7047 [Identities X] (x y z : X) : (b (K x (b y (K y z))) (K z (K x (b y (1:X))))) = (K (b y (K y z)) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b y (K y z))) j)) (e7045 z y x))) (e7046 x (b y (K y z)) z))
theorem e7048 [Identities X] (x y z : X) : (K (b x (K x y)) (T z y)) = (K (b x (1:X)) z) :=
  (Eq.trans (e2558 (b x (K x y)) z y) (e3631 x y z))
theorem e7049 [Identities X] (x y z : X) : (b (K x (b y (K y z))) (K z (K x (b y (1:X))))) = (K (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e7047 x y z))) (e7048 y z x))
theorem e7050 [Identities X] (x y z : X) : ((K x (b y (K y z)))*(K (b y (1:X)) x)) = (K z (K x (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y (K y z)))*j)) (e7049 x y z))) (e3 (K x (b y (K y z))) (K z (K x (b y (1:X))))))
theorem e7051 [Identities X] (x y z : X) : ((K x (b y (K y z)))*(K (b y (1:X)) x)) = (K x (K z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7050 x y z))) (e2620 z x (b y (1:X))))
theorem e7052 [Identities X] (x y z : X) : ((K (b x (1:X)) y)*(K y (b x (K x z)))) = (K y (K z (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7051 y x z)) (e2653 y (b x (K x z)) (b x (1:X)))))
theorem e7053 [Identities X] (x y z : X) : (b (K x (K y (b z (1:X)))) ((K (b z (1:X)) x)*(b z (K z y)))) = (T (b z (K z y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K (b z (1:X)) x)*(b z (K z y))))) (e7052 z x y))) (e3030 (K (b z (1:X)) x) x (b z (K z y))))
theorem e7054 [Identities X] (x y z : X) : (b (K x (K y (b z (1:X)))) ((K (b z (1:X)) y)*(b z (K z x)))) = (T (b z (K z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K (b z (1:X)) y)*(b z (K z x))))) (e2620 y x (b z (1:X))))) (e7053 y x z))
theorem e7055 [Identities X] (x y z : X) : (b (K x (K y (b z (1:X)))) ((K z x)*(T (b z (1:X)) y))) = (T (b z (K z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (K y (b z (1:X)))) j)) (e7042 z y x))) (e7054 x y z))
theorem e7056 [Identities X] (x y z : X) : ((K (K x (b y (1:X))) z)*((K y z)*(T (b y (1:X)) x))) = (T (b y (K y z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e7055 z x y)) (e2524 z (K x (b y (1:X))) ((K y z)*(T (b y (1:X)) x)))))
theorem e7057 [Identities X] (x y z : X) : ((K x (K (b y (1:X)) z))*((K y z)*(T (b y (1:X)) x))) = (T (b y (K y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K y z)*(T (b y (1:X)) x)))) (e2589 x (b y (1:X)) z))) (e7056 x y z))
theorem e7058 [Identities X] (x y z : X) : ((K x (K y z))*((K z x)*(T (b z (1:X)) y))) = (T (b z (K z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z x)*(T (b z (1:X)) y)))) (e7040 y z x))) (e7057 y z x))
theorem e7059 [Identities X] (x y z u : X) : ((K x (K y z))*((K z x)*u)) = ((K z (T x y))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z x)*u))) (e2620 y x z))) (e4562 y x z u))
theorem e7060 [Identities X] (x y z : X) : ((K x (T y z))*(T (b x (1:X)) z)) = (T (b x (K x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7058 y z x)) (e7059 y z x (T (b x (1:X)) z))))
theorem e7061 [Identities X] (x y z : X) : (T x ((K (b x (1:X)) y)*z)) = (T x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2557 z (b x (1:X)) y))) (e2869 x z (T y z)))
theorem e7062 [Identities X] (x y z : X) : (T (b x (1:X)) ((K x y)*z)) = (T (b x (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) (j*z))) (e1141 x y))) (e7061 (b x (1:X)) y z))
theorem e7063 [Identities X] (x y z : X) : (x*((T y x)*(T z (y*x)))) = ((L z (T y x) x)*(y*x)) :=
  (Eq.trans (Eq.symm (e494 y x (T z (y*x)))) (e77 (y*x) z (T y x) x))
theorem e7064 [Identities X] (x y z : X) : ((L (b x (1:X)) (T (K x y) z) z)*((K x y)*z)) = (z*((T (K x y) z)*(T (b x (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*((T (K x y) z)*j))) (e7062 x y z))) (e7063 z (K x y) (b x (1:X)))))
theorem e7065 [Identities X] (x y z : X) : ((L (b x (1:X)) (T (K x y) z) z)*((K x y)*z)) = (z*((K x (T y z))*(T (b x (1:X)) z))) :=
  (Eq.trans (e7064 x y z) (congrArg (fun j : X => (z*(j*(T (b x (1:X)) z)))) (Eq.symm (e2558 x y z))))
theorem e7066 [Identities X] (x y z : X) : ((L (b x (1:X)) (T (K x y) z) z)*((K x y)*z)) = (z*(T (b x (K x y)) z)) :=
  (Eq.trans (e7065 x y z) (congrArg (fun j : X => (z*j)) (e7060 x y z)))
theorem e7067 [Identities X] (x y z : X) : ((L (b x (1:X)) (T (K x y) z) z)*((K x y)*z)) = ((b x (K x y))*z) :=
  (Eq.trans (Eq.symm (Eq.symm (e7066 x y z))) (e23 z (b x (K x y))))
theorem e7068 [Identities X] (x y z : X) : ((L (b x (1:X)) (K x (T y z)) z)*((K x y)*z)) = ((b x (K x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) j z)*((K x y)*z))) (Eq.symm (e2558 x y z)))) (e7067 x y z))
theorem e7069 [Identities X] (x y z : X) : ((b x (1:X))*((K x y)*z)) = ((b x (K x y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K x y)*z))) (e7039 x (T y z) z))) (e7068 x y z))
theorem e7070 [Identities X] (x y z : X) : (s ((b x (1:X))*y) ((b x (1:X))*((K x z)*y))) = (K z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (1:X))*y) j)) (e2854 x z y))) (e2831 ((b x (1:X))*y) x z))
theorem e7071 [Identities X] (x y z : X) : (s ((b x (1:X))*y) ((b x (K x z))*y)) = (K z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (1:X))*y) j)) (e7069 x z y))) (e7070 x y z))
theorem e7072 [Identities X] (x y z u w : X) : (s x ((R (K y z) u w)*x)) = (R (K z y) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5063 z y u w x))) (e165 x (R (K z y) u w)))
theorem e7073 [Identities X] (x y z u : X) : (s (x*y) (((K z u)*x)*y)) = (R (K u z) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e72 (K z u) x y))) (e7072 (x*y) z u x y))
theorem e7074 [Identities X] (x y z : X) : (s ((b x (1:X))*y) ((b x (K x z))*y)) = (R (K z x) (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (1:X))*y) (j*y))) (e3098 x z))) (e7073 (b x (1:X)) y x z))
theorem e7075 [Identities X] (x y z : X) : (R (K x y) (b y (1:X)) z) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7071 y z x)) (e7074 y z x)))
theorem e7076 [Identities X] (x y z : X) : (s ((b x (1:X))*((K y x)*z)) ((b x (1:X))*z)) = (K y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (1:X))*((K y x)*z)) ((b x (1:X))*j))) (e2615 x y z))) (e7070 x ((K y x)*z) y))
theorem e7077 [Identities X] (x y z u : X) : (R (K x y) (b y (K y z)) u) = (R (K x y) (b y (1:X)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j u)) (e5627 y z))) (e5260 x y (b y (K y z)) z u)))
theorem e7078 [Identities X] (x y z : X) : (((s (x*(y*z)) (x*y))*x)*y) = ((x*y)*(R (L z y x) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s j (x*y))*x)*y)) (e37 x y z))) (e6518 x y (L z y x)))
theorem e7079 [Identities X] (x y z : X) : (((s (x*(y*z)) (x*y))*x)*y) = (x*(y*(R z x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7078 x y z))) (e284 x y z x y))
theorem e7080 [Identities X] (x y z : X) : (((s (x*(y*z)) (x*z))*x)*z) = (x*(z*(R (T y z) x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s (x*j) (x*z))*x)*z)) (e23 z y))) (e7079 x z (T y z)))
theorem e7081 [Identities X] (x y z : X) : (((s (x*(y*z)) (x*z))*x)*z) = (x*((R y x z)*z)) :=
  (Eq.trans (e7080 x y z) (congrArg (fun j : X => (x*j)) (e56 z y x z)))
theorem e7082 [Identities X] (x y z u : X) : ((b x (1:X))*((R (K y x) (b x (K x z)) u)*u)) = (((s ((b x (1:X))*((K y x)*u)) ((b x (1:X))*u))*(b x (1:X)))*u) :=
  (Eq.symm (Eq.trans (e7081 (b x (1:X)) (K y x) u) (congrArg (fun j : X => ((b x (1:X))*(j*u))) (Eq.symm (e7077 y x z u)))))
theorem e7083 [Identities X] (x y z u : X) : ((b x (1:X))*((R (K y x) (b x (K x z)) u)*u)) = (((K y x)*(b x (1:X)))*u) :=
  (Eq.trans (e7082 x y z u) (congrArg (fun j : X => ((j*(b x (1:X)))*u)) (e7076 x y u)))
theorem e7084 [Identities X] (x y z u : X) : ((b x (1:X))*((R (K y x) (b x (K x z)) u)*u)) = ((b (T x y) (1:X))*u) :=
  (Eq.trans (e7083 x y z u) (congrArg (fun j : X => (j*u)) (e2842 y x (1:X))))
theorem e7085 [Identities X] (x y z : X) : ((b x (1:X))*((R (K y x) (b x (1:X)) z)*z)) = ((b (T x y) (1:X))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((R (K y x) (b x j) z)*z))) (e509 x (1:X) (1:X)))) (e7084 x y (T (T x (1:X)) (1:X)) z))
theorem e7086 [Identities X] (x y z : X) : ((b x (1:X))*((K y x)*z)) = ((b (T x y) (1:X))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*z))) (e7075 y x z))) (e7085 x y z))
theorem e7087 [Identities X] (x y z : X) : (x*((K x y)*((b x (1:X))*z))) = (L ((K x y)*z) (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2854 x y z)))) (e246 x ((K x y)*z)))
theorem e7088 [Identities X] (x y z : X) : (L ((K x y)*z) (b x (1:X)) x) = ((T x y)*((b x (1:X))*z)) :=
  (Eq.trans (Eq.symm (e7087 x y z)) (e2560 x y ((b x (1:X))*z)))
theorem e7089 [Identities X] (x y z : X) : ((T x y)*((b x (1:X))*((K y x)*z))) = (L z (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) x)) (e2615 x y z))) (e7088 x y ((K y x)*z))))
theorem e7090 [Identities X] (x y z : X) : ((T x y)*((b (T x y) (1:X))*z)) = (L z (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e7086 x y z))) (e7089 x y z))
theorem e7091 [Identities X] (x y z : X) : (b (b x (T x y)) ((s (x*y) x)*((b y (1:X))*z))) = (L z (b y (1:X)) (s (x*y) x)) :=
  (Eq.symm (Eq.trans (e30 z (b y (1:X)) (s (x*y) x)) (congrArg (fun j : X => (b j ((s (x*y) x)*((b y (1:X))*z)))) (e2093 x y))))
theorem e7092 [Identities X] (x y z : X) : (L x (b y (1:X)) (s (z*y) z)) = (y*((b y (1:X))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2140 z y ((b y (1:X))*x))) (e7091 z y x)))
theorem e7093 [Identities X] (x y z : X) : ((T x y)*((b (T x y) (1:X))*z)) = (L z (b (T x y) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L z (b (T x y) (1:X)) j)) (e65 y x))) (e7092 z (T x y) y)))
theorem e7094 [Identities X] (x y z : X) : (L x (b (T y z) (1:X)) y) = (L x (b y (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7090 y z x)) (e7093 y z x)))
theorem e7095 [Identities X] (x y z : X) : (L x (b (T y z) (1:X)) (T y z)) = (L x (b (T y z) (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7093 y z x)) (e246 (T y z) x)))
theorem e7096 (x y z u : X) : (b ((T x (b x y))*z) ((b (b x y) y)*(z*u))) = (L u z (T x (b x y))) :=
  (Eq.symm (Eq.trans (e30 u z (T x (b x y))) (congrArg (fun j : X => (b ((T x (b x y))*z) j)) (e1840 x y (z*u)))))
theorem e7097 (x y z u : X) : (L x y (T z (b z u))) = (L x y (b (b z u) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1841 z u y x)) (e7096 z u y x)))
theorem e7098 [Identities X] (x y z : X) : (L x (b (T y (b y z)) (1:X)) (T y (b y z))) = (L x (s (1:X) (T y (b y z))) (b (b y z) z)) :=
  (Eq.trans (Eq.symm (e1855 x (T y (b y z)))) (e7097 x (s (1:X) (T y (b y z))) y z))
theorem e7099 [Identities X] (x y z : X) : (L x (s (1:X) (T y (b y z))) (b (b y z) z)) = (L x (b (T y (b y z)) (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7095 x y (b y z))) (e7098 x y z)))
theorem e7100 (x y z : X) : (s x (T y (b y z))) = (s x (b (b y z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (b y z) z))) (e17 x (T y (b y z))))) (e1082 (s x (T y (b y z))) y z)))
theorem e7101 [Identities X] (x y z : X) : (L x (b (b (b y z) z) (1:X)) (b (b y z) z)) = (L x (s (1:X) (T y (b y z))) (b (b y z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (b (b y z) z))) (Eq.symm (e7100 (1:X) y z)))) (e1855 x (b (b y z) z))))
theorem e7102 [Identities X] (x y z : X) : (L x (b (T y (b y z)) (1:X)) y) = (L x (b (b (b y z) z) (1:X)) (b (b y z) z)) :=
  (Eq.symm (Eq.trans (e7101 x y z) (e7099 x y z)))
theorem e7103 [Identities X] (x y z : X) : (L x (b (b (b y z) z) (1:X)) (b (b y z) z)) = (L x (b y (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7094 x y (b y z))) (e7102 x y z)))
theorem e7104 [Identities X] (x y : X) : (L (b (b x (1:X)) y) (b x (1:X)) (b (b x (1:X)) (1:X))) = (x*y) :=
  (Eq.trans (e1862 (b x (1:X)) y) (congrArg (fun j : X => (j*y)) (e165 (1:X) x)))
theorem e7105 [Identities X] (x y z : X) : (K x (b ((s (1:X) y)*y) (b x z))) = (K x (b (L x y (b y (1:X))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (e2066 y x))) (e2826 x (s (1:X) y) y z)))
theorem e7106 [Identities X] (x y z : X) : (K x (b (L x y (b y (1:X))) z)) = (K x (b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e28 y (b x z)))) (e7105 x y z)))
theorem e7107 [Identities X] (x y z : X) : (K (b (b x (1:X)) y) (b (b (b x (1:X)) y) z)) = (K (b (b x (1:X)) y) (b (x*y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b x (1:X)) y) (b j z))) (e7104 x y))) (e7106 (b (b x (1:X)) y) (b x (1:X)) z)))
theorem e7108 [Identities X] (x y z : X) : ((b x y)*(K (b (b x (1:X)) (b x y)) z)) = (b x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e2504 (b x y) (b x (1:X)) z))) (e4775 x y z))
theorem e7109 [Identities X] (x y z : X) : ((b x y)*(K (b (b x (1:X)) (b x y)) (b (x*(b x y)) z))) = (b x (T y (b (b (b x (1:X)) (b x y)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e7107 x (b x y) z))) (e7108 x y (b (b (b x (1:X)) (b x y)) z)))
theorem e7110 [Identities X] (x y z : X) : ((b x y)*(K (b (b x (1:X)) (b x y)) (b y z))) = (b x (T y (b (b (b x (1:X)) (b x y)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(K (b (b x (1:X)) (b x y)) (b j z)))) (e3 x y))) (e7109 x y z))
theorem e7111 [Identities X] (x y z : X) : (b x (T y (b (b (b x (1:X)) (b x y)) z))) = (b x (T y (b y z))) :=
  (Eq.trans (Eq.symm (e7110 x y z)) (e7108 x y (b y z)))
theorem e7112 [Identities X] (x y z : X) : ((b x (T y z))*(K z (b (b x (1:X)) (b x y)))) = (b x y) :=
  (e2501 (b x y) (b (b x (1:X)) (b x y)) z (b x (T y z)) (e7108 x y z))
theorem e7113 [Identities X] (x y z : X) : (K x (b y (T z (b (b (b y (1:X)) (b y z)) x)))) = (K x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7112 y z (b (b (b y (1:X)) (b y z)) x)))) (e3932 x (b y (T z (b (b (b y (1:X)) (b y z)) x))) (b (b y (1:X)) (b y z)))))
theorem e7114 [Identities X] (x y z : X) : (K x (b y (T z (b z x)))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7111 y z x))) (e7113 x y z))
theorem e7115 [Identities X] (x y z : X) : (K x (b y (b (b z x) x))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e145 z x))) (e7114 x y z))
theorem e7116 [Identities X] (x y z : X) : (K x (b (L y (b z (1:X)) z) z)) = (K x (b ((b z (1:X))*y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e247 z y))) (e2484 x z (L y (b z (1:X)) z))))
theorem e7117 [Identities X] (x y z : X) : (K x (b (L y (b (b (b z x) x) (1:X)) (b (b z x) x)) z)) = (K x (b ((b (b (b z x) x) (1:X))*y) (1:X))) :=
  (Eq.trans (Eq.symm (e7115 x (L y (b (b (b z x) x) (1:X)) (b (b z x) x)) z)) (e7116 x y (b (b z x) x)))
theorem e7118 [Identities X] (x y z : X) : (K x (b (L y (b z (1:X)) z) z)) = (K x (b ((b (b (b z x) x) (1:X))*y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (e7103 y z x))) (e7117 x y z))
theorem e7119 [Identities X] (x y z : X) : (K x (b ((b (b (b y x) x) (1:X))*z) (1:X))) = (K x (b ((b y (1:X))*z) (1:X))) :=
  (Eq.trans (Eq.symm (e7118 x z y)) (e7116 x z y))
theorem e7120 [Identities X] (x y : X) : (T (s (1:X) (s (1:X) (x*(K y x)))) y) = (s (1:X) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (s (1:X) j))) (e2592 x y))) (e1124 (x*(K y x)) y)))
theorem e7121 [Identities X] (x y : X) : (T (s (1:X) (s (K x y) x)) y) = (s (1:X) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) j) y)) (e3649 x y))) (e7120 x y))
theorem e7122 [Identities X] (x y : X) : ((s (1:X) (s (K x y) x))*y) = (y*(s (1:X) (s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e7121 x y))) (e23 y (s (1:X) (s (K x y) x)))))
theorem e7123 [Identities X] (x y : X) : (L (b x (1:X)) x (s (b x y) y)) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x (s (b x y) j))) (e3 x y))) (e799 x (b x y)))
theorem e7124 [Identities X] (x y : X) : (((s (b x y) y)*x)*(s (1:X) x)) = (s (b x y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s (b x y) y)*x)*j)) (e7123 x y))) (e113 (s (b x y) y) x))
theorem e7125 [Identities X] (x y z : X) : (b x (s ((b y (x*z))*y) z)) = (K (b (b x (s y z)) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3914 y z x))) (e2378 x (s y z) y))
theorem e7126 [Identities X] (x y z : X) : (K (b (b x (s y (b z (1:X)))) (1:X)) y) = (b x (((b y (s x z))*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e5482 y x z))) (e7125 x y (b z (1:X)))))
theorem e7127 [Identities X] (x y z : X) : (b x (((b y (s x z))*y)*z)) = (K (b (b x (y*z)) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e1189 y z x))) (e2378 x (y*z) y))
theorem e7128 [Identities X] (x y z : X) : (K (b (b x (s y (b z (1:X)))) (1:X)) y) = (K (b (b x (y*z)) (1:X)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e7126 x y z))) (e7127 x y z))
theorem e7129 [Identities X] (x y z : X) : (K (b (b x (y*z)) (1:X)) y) = (K (b (s y (b z (1:X))) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2504 x (s y (b z (1:X))) y)) (e7128 x y z)))
theorem e7130 [Identities X] (x y z : X) : (K (b (s x (b y (1:X))) z) x) = (K (b (x*y) z) x) :=
  (Eq.trans (Eq.symm (e7129 z x y)) (e2504 z (x*y) x))
theorem e7131 [Identities X] (x y z : X) : (K (b (s x (b y (1:X))) z) x) = (K (b y (b x z)) x) :=
  (Eq.trans (e7130 x y z) (e2822 x y z))
theorem e7132 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) y) z) y) = (K (b x (b y z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7131 y x z)) (e4300 y (b x (1:X)) z)))
theorem e7133 [Identities X] (x y z u : X) : (K (b ((K x (b x (1:X)))*y) z) u) = (K (b y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e3524 x y z)))) (e3713 x (b y z) u))
theorem e7134 [Identities X] (x y z u : X) : (K (b (b (b (b x (1:X)) (1:X)) y) z) u) = (K (b (b x y) z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) u)) (e1955 x y))) (e7133 x (b (b (b x (1:X)) (1:X)) y) z u)))
theorem e7135 [Identities X] (x y z : X) : (K (b (b x (1:X)) (b y z)) y) = (K (b (b x y) z) y) :=
  (Eq.trans (Eq.symm (e7132 (b x (1:X)) y z)) (e7134 x y z y))
theorem e7136 [Identities X] (x y z : X) : (K (b (b x y) (z*y)) y) = (K (b (b x (1:X)) z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3725 (b x (1:X)) y z)) (e7135 x y (z*y))))
theorem e7137 [Identities X] (x y z : X) : (T x (b (b y x) (z*x))) = (s (1:X) (b x (K (b (b y (1:X)) z) x))) :=
  (Eq.trans (e2950 x (b (b y x) (z*x))) (congrArg (fun j : X => (s (1:X) (b x j))) (e7136 y x z)))
theorem e7138 [Identities X] (x y z : X) : (T x (b (b y x) (z*x))) = (T x (b (b y (1:X)) z)) :=
  (Eq.symm (Eq.trans (e2950 x (b (b y (1:X)) z)) (Eq.symm (e7137 x y z))))
theorem e7139 [Identities X] (x y : X) : ((K x (b x y))*((b x y)*x)) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e2881 x (b x y)))) (e3 x y))
theorem e7140 [Identities X] (x y z : X) : (K x (b y ((b x z)*x))) = (K x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e7139 x z))) (e2895 x y (b x z) ((b x z)*x))))
theorem e7141 [Identities X] (x y z : X) : (T x (b y ((b x z)*x))) = (x*(K x (b y z))) :=
  (Eq.trans (e2349 x (b y ((b x z)*x))) (congrArg (fun j : X => (x*j)) (e7140 x y z)))
theorem e7142 [Identities X] (x y z : X) : (T x (b (b y (1:X)) (b x z))) = (x*(K x (b (b y x) z))) :=
  (Eq.trans (Eq.symm (e7138 x y (b x z))) (e7141 x (b y x) z))
theorem e7143 [Identities X] (x y z : X) : (K x (b (b y (1:X)) (b x z))) = (K x (b (b y x) z)) :=
  (e3144 x (b (b y (1:X)) (b x z)) (K x (b (b y x) z)) (e7142 x y z))
theorem e7144 [Identities X] (x y z : X) : (K x (b (b y x) (x*z))) = (K x (b (b y (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b y (1:X)) j))) (e9 x z))) (e7143 x y (x*z))))
theorem e7145 [Identities X] (x y z : X) : (K x (b (b y x) (z*x))) = (K x (b (b y (1:X)) z)) :=
  (Eq.trans (e2896 x (b y x) z) (e7144 x y z))
theorem e7146 [Identities X] (x y z u : X) : (L (K x (b (b y x) ((b z u)*x))) (b z u) z) = (K x (b (z*(((s (b y x) x)*y)*(s (1:X) y))) u)) :=
  (Eq.trans (e2908 x (b y x) z u) (congrArg (fun j : X => (K x (b (z*j) u))) (Eq.symm (e7124 y x))))
theorem e7147 [Identities X] (x y z u : X) : (L (K x (b (b y (1:X)) (b z u))) (b z u) z) = (K x (b (z*(((s (b y x) x)*y)*(s (1:X) y))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e7145 x y (b z u)))) (e7146 x y z u))
theorem e7148 [Identities X] (x y z u : X) : (K x (b (y*(((s (b z x) x)*z)*(s (1:X) z))) u)) = (K x (b (y*(b z (1:X))) u)) :=
  (Eq.trans (Eq.symm (e7147 x z y u)) (e2873 x (b z (1:X)) y u))
theorem e7149 [Identities X] (x y z u : X) : (K x (b (y*(s (b z x) x)) u)) = (K x (b (y*(b z (1:X))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) u))) (e7124 z x))) (e7148 x y z u))
theorem e7150 [Identities X] (x y z u : X) : (K x (b (y*(b z x)) (u*x))) = (K x (b (y*(b z (1:X))) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7149 x y z u)) (e3077 x y (b z x) u)))
theorem e7151 [Identities X] (x y z u : X) : (K x (b (y*(b (b z x) (1:X))) u)) = (K x (b (y*z) (u*x))) :=
  (Eq.trans (Eq.symm (e7150 x y (b z x) u)) (e6666 x y z (u*x)))
theorem e7152 [Identities X] (x y z u : X) : (K x (b ((s (1:X) (s (K y (b (b z x) (1:X))) y))*z) (u*x))) = (K x (b ((b (b z x) (1:X))*(s (1:X) (s (1:X) y))) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e7122 y (b (b z x) (1:X))))) (e7151 x (s (1:X) (s (K y (b (b z x) (1:X))) y)) z u)))
theorem e7153 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(y*(s z (s (1:X) x)))) = (y*(s z (b x (1:X)))) :=
  (Eq.trans (e3408 x y (s z (s (1:X) x))) (congrArg (fun j : X => (y*j)) (e5213 x z)))
theorem e7154 [Identities X] (x y z u w : X) : (K x (b (y*(s z (s (1:X) u))) w)) = (K x (b (y*(s z (b u (1:X)))) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e7153 u y z))) (e3525 x u (y*(s z (s (1:X) u))) w)))
theorem e7155 [Identities X] (x y z u : X) : (K x (b ((s (1:X) (s (K y (b (b z x) (1:X))) y))*z) (u*x))) = (K x (b ((b (b z x) (1:X))*(s (1:X) (b y (1:X)))) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7152 x y z u))) (e7154 x (b (b z x) (1:X)) (1:X) y u))
theorem e7156 [Identities X] (x y z u : X) : (K x (b ((s (1:X) (s (K y (b (b z x) (1:X))) y))*z) (u*x))) = (K x (b ((b (b z x) (1:X))*y) u)) :=
  (Eq.trans (e7155 x y z u) (congrArg (fun j : X => (K x (b ((b (b z x) (1:X))*j) u))) (e165 (1:X) y)))
theorem e7157 [Identities X] (x y z u : X) : (K x (b ((s (1:X) (s (K y (b x z)) y))*z) (u*x))) = (K x (b ((b (b z x) (1:X))*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b ((s (1:X) (s j y))*z) (u*x)))) (e2484 y z x))) (e7156 x y z u))
theorem e7158 [Identities X] (x y z u : X) : (K x (b ((y*(K (b x z) y))*z) (u*x))) = (K x (b ((b x z)*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2543 y (b x z)))) (e2928 x (y*(K (b x z) y)) z u)))
theorem e7159 [Identities X] (x y z u : X) : (K x (b ((b (s (K y (b x z)) y) (1:X))*z) (u*x))) = (K x (b ((b x z)*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*z) (u*x)))) (Eq.symm (e5671 y (b x z))))) (e7158 x y z u))
theorem e7160 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(b ((b x (1:X))*y) z)) = (b ((s (1:X) x)*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e1817 x y))) (e3524 x ((b x (1:X))*y) z)))
theorem e7161 [Identities X] (x y z u : X) : (K x (b ((s (1:X) y)*z) u)) = (K x (b ((b y (1:X))*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7160 y z u))) (e3219 x y (b ((b y (1:X))*z) u)))
theorem e7162 [Identities X] (x y z u : X) : (K x (b ((s (1:X) (s (K y (b x z)) y))*z) (u*x))) = (K x (b ((b x z)*y) u)) :=
  (Eq.trans (e7161 x (s (K y (b x z)) y) z (u*x)) (e7159 x y z u))
theorem e7163 [Identities X] (x y z u : X) : (K x (b ((b (b y x) (1:X))*z) u)) = (K x (b ((b x y)*z) u)) :=
  (Eq.trans (Eq.symm (e7157 x z y u)) (e7162 x z y u))
theorem e7164 [Identities X] (x y z : X) : (K x (b ((b x (b y x))*z) (1:X))) = (K x (b ((b y (1:X))*z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7119 x y z)) (e7163 x (b y x) z (1:X))))
theorem e7165 [Identities X] (x y z u : X) : (K x (b (y*(K x z)) u)) = (K x (b y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2474 y x z))) (e2813 x (y*(K x z)) z u)))
theorem e7166 [Identities X] (x y z u w : X) : (K x (b ((y*(K z x))*u) w)) = (K x (b (y*u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e3026 y z x u))) (e7165 x ((y*(K z x))*u) (b ((s y z)*u) (y*u)) w)))
theorem e7167 [Identities X] (x y z u : X) : (K x (b (((b x y)*x)*z) u)) = (K x (b (y*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*z) u))) (e7 y x))) (e7166 x y (b x y) z u))
theorem e7168 [Identities X] (x y z u : X) : (K x (b ((b x y)*z) (b x u))) = (K x (b (y*z) u)) :=
  (Eq.trans (Eq.symm (e4981 x (b x y) z u)) (e7167 x y z u))
theorem e7169 [Identities X] (x y z : X) : (K x (b ((b x y)*z) (1:X))) = (K x (b (y*z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b ((b x y)*z) j))) (e243 x))) (e7168 x y z x))
theorem e7170 [Identities X] (x y z : X) : (K x (b ((b y (1:X))*z) (1:X))) = (K x (b ((b y x)*z) x)) :=
  (Eq.trans (Eq.symm (e7164 x y z)) (e7169 x (b y x) z))
theorem e7171 [Identities X] (x y z : X) : (L (K x (b y z)) z (b z (1:X))) = (K x (b ((s (1:X) z)*y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e1862 z y))) (e2486 x z y z (b z (1:X)))))
theorem e7172 [Identities X] (x y z : X) : (L (K x (b y z)) z (b z (1:X))) = (K x (b ((b z (1:X))*y) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7171 x y z))) (e7161 x z y (1:X)))
theorem e7173 [Identities X] (x y z : X) : (K x (b ((b y (1:X))*(s y z)) (1:X))) = (L (K x z) y (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x j) y (b y (1:X)))) (e97 y z))) (e7172 x (s y z) y)))
theorem e7174 [Identities X] (x y z : X) : (K x (b ((b y x)*(s y z)) x)) = (L (K x z) y (b y (1:X))) :=
  (Eq.trans (Eq.symm (e7170 x y (s y z))) (e7173 x y z))
theorem e7175 [Identities X] (x y z : X) : (L (b x y) x (K y z)) = (b ((K y z)*x) (T y z)) :=
  (Eq.trans (e209 x y (K y z)) (congrArg (fun j : X => (b ((K y z)*x) j)) (Eq.symm (e2563 y z))))
theorem e7176 [Identities X] (x y z u : X) : (L (K x (b y z)) z u) = (K x (L (b y z) y u)) :=
  (Eq.trans (e2487 x y z u) (congrArg (fun j : X => (K x j)) (Eq.symm (e209 y z u))))
theorem e7177 [Identities X] (x y z u : X) : (K x (L (b y z) y (K z u))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (e7176 x y z (K z u))) (e4101 (K x (b y z)) z u))
theorem e7178 [Identities X] (x y z u : X) : (K x (b ((K y z)*u) (T y z))) = (K x (b u y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7175 u y z))) (e7177 x u y z))
theorem e7179 [Identities X] (x y z : X) : (K x (b y (T x z))) = (K x (b y x)) :=
  (Eq.trans (Eq.symm (e4577 x z y (T x z))) (e7178 x x z y))
theorem e7180 [Identities X] (x y z u : X) : (b (T x y) (T (z*(T (b z x) u)) y)) = (K (b (b (T x y) (T z y)) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e536 z y x u))) (e2378 (T x y) (T z y) u))
theorem e7181 [Identities X] (x y z : X) : (T (x*(K y x)) z) = (s (y*(T x z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (y*(T j z)) y)) (e2592 x y))) (e946 y (x*(K y x)) z)))
theorem e7182 [Identities X] (x y z : X) : (b (T x y) (T (x*(K z x)) y)) = (K z (T x y)) :=
  (Eq.symm (Eq.trans (e3709 z (T x y)) (congrArg (fun j : X => (b (T x y) j)) (Eq.symm (e7181 x z y)))))
theorem e7183 [Identities X] (x y z : X) : (b (T x y) (T (z*(T (b z x) x)) y)) = (K (b (b x z) (1:X)) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (T j y))) (Eq.symm (e2361 z x x)))) (e7182 x y (b (b x z) (1:X))))
theorem e7184 [Identities X] (x y z : X) : (K (b (b (T x y) (T z y)) (1:X)) x) = (K (b (b x z) (1:X)) (T x y)) :=
  (Eq.trans (Eq.symm (e7180 x y z x)) (e7183 x y z))
theorem e7185 [Identities X] (x y z : X) : (K (b (b (T x y) (T z y)) (1:X)) x) = (K (b z x) (T x y)) :=
  (Eq.trans (e7184 x y z) (e2504 x z (T x y)))
theorem e7186 [Identities X] (x y z : X) : (K (b (T x y) (T z y)) z) = (K (b x z) (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7185 z y x)) (e2504 (T z y) (T x y) z)))
theorem e7187 [Identities X] (x y z : X) : (K x (b (T y z) (T x z))) = (s (1:X) (K (b y x) (T x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e7186 y z x))) (e2533 (b (T y z) (T x z)) x)))
theorem e7188 [Identities X] (x y z : X) : (K x (b (T y z) (T x z))) = (K (T x z) (b y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7187 x y z))) (e2533 (b y x) (T x z)))
theorem e7189 [Identities X] (x y z : X) : (K x (b (T y z) (T x z))) = (K x (T (b y x) z)) :=
  (Eq.trans (e7188 x y z) (e2562 x z (b y x)))
theorem e7190 [Identities X] (x y z : X) : (K x (b (T y z) x)) = (K x (T (b y x) z)) :=
  (Eq.trans (Eq.symm (e7179 x (T y z) z)) (e7189 x y z))
theorem e7191 [Identities X] (x y z : X) : (K x (b (T y (K z (b z x))) x)) = (K x (b y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7190 x y (K z (b z x))))) (e3930 x (b y x) z))
theorem e7192 [Identities X] (x y z : X) : (K x (b ((K (b y x) y)*z) x)) = (K x (b (z*(K (b y x) y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (e3616 z (b y x) y))) (e7191 x (z*(K (b y x) y)) y))
theorem e7193 [Identities X] (x y z : X) : (K x (b ((K (b y x) y)*z) x)) = (K x (b z x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7192 x y z))) (e6668 x z y x))
theorem e7194 [Identities X] (x y z : X) : (K x (b (y*z) (y*x))) = (K x (b z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2440 x (b z x) y)) (e2487 x z x y)))
theorem e7195 [Identities X] (x y z u : X) : (K x (b ((K y z)*u) x)) = (K x (b u ((K z y)*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j ((K z y)*x)))) (e2615 z y u))) (e7194 x (K z y) ((K y z)*u))))
theorem e7196 [Identities X] (x y z : X) : (K x (b y ((K z (b z x))*x))) = (K x (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7193 x z y)) (e7195 x (b z x) z y)))
theorem e7197 [Identities X] (x y z : X) : (K x (b y (z*(s x z)))) = (K x (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e4195 z x))) (e7196 x y z))
theorem e7198 [Identities X] (x y z : X) : (K x (b y ((b z x)*z))) = (K x (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y ((b z x)*j)))) (e165 x z))) (e7197 x y (b z x)))
theorem e7199 [Identities X] (x y z : X) : (K x (b ((b y x)*(s y z)) x)) = (L (K x z) y (b y x)) :=
  (Eq.trans (Eq.symm (e7198 x ((b y x)*(s y z)) y)) (e2488 x (b y x) y z))
theorem e7200 [Identities X] (x y z : X) : (L (K x y) z (b z (1:X))) = (L (K x y) z (b z x)) :=
  (Eq.trans (Eq.symm (e7174 x z y)) (e7199 x z y))
theorem e7201 [Identities X] (x y z : X) : (L (K x y) z (b z x)) = (K x (L y z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (e7200 x y z)) (e3793 x y z (b z (1:X))))
theorem e7202 [Identities X] (x y z : X) : (K x (L y z (b z (1:X)))) = (K x (L y z (b z x))) :=
  (Eq.trans (Eq.symm (e7201 x y z)) (e3793 x y z (b z x)))
theorem e7203 [Identities X] (x y z : X) : (K x (L y (b z x) (b (b z x) (1:X)))) = (K x (L y (b z x) z)) :=
  (Eq.trans (e7202 x y (b z x)) (congrArg (fun j : X => (K x j)) (e7033 y z x)))
theorem e7204 [Identities X] (x y z u : X) : (L (L (b x y) z u) x (s (1:X) x)) = (L ((s (1:X) x)*y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e428 x y))) (e190 (b x y) x (s (1:X) x) z u)))
theorem e7205 [Identities X] (x y z u : X) : (b (s (1:X) x) (L ((s (1:X) x)*y) z u)) = (x*(L (b x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e7204 x y z u))) (e274 x (L (b x y) z u)))
theorem e7206 [Identities X] (x y z u : X) : (x*(L (b x (b (s (1:X) x) y)) z u)) = (b (s (1:X) x) (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (L j z u))) (e3 (s (1:X) x) y))) (e7205 x (b (s (1:X) x) y) z u)))
theorem e7207 [Identities X] (x y z u : X) : (L (b x (b (s (1:X) x) y)) z u) = (b x (b (s (1:X) x) (L y z u))) :=
  (Eq.symm (e117 x (L (b x (b (s (1:X) x) y)) z u) (b (s (1:X) x) (L y z u)) (e7206 x y z u)))
theorem e7208 [Identities X] (x y z u : X) : (L (b (b x (1:X)) (b (s (1:X) (b x (1:X))) y)) z u) = (b (b x (1:X)) (b x (L y z u))) :=
  (Eq.trans (e7207 (b x (1:X)) y z u) (congrArg (fun j : X => (b (b x (1:X)) (b j (L y z u)))) (e165 (1:X) x)))
theorem e7209 [Identities X] (x y z u : X) : (L (b (b x (1:X)) (b x y)) z u) = (b (b x (1:X)) (b x (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (b x (1:X)) (b j y)) z u)) (e165 (1:X) x))) (e7208 x y z u))
theorem e7210 [Identities X] (x y z u : X) : ((K x (L y z u))*(K y x)) = (a u z (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (e3793 x y z u))) (e3676 x y z u))
theorem e7211 [Identities X] (x y z u : X) : (x*((K y z)*u)) = u → (K z y) = x :=
  fun h1 => (Eq.symm (e698 x (K z y) u (Eq.trans (congrArg (fun j : X => (x*j)) (e2524 z y u)) h1)))
theorem e7212 [Identities X] (x y z u w : X) : (x*(a y z (K u w))) = (K u w) → (K (L u z y) w) = x :=
  fun h1 => (e7211 x w (L u z y) (K u w) (Eq.trans (congrArg (fun j : X => (x*j)) (e7210 w u z y)) h1))
theorem e7213 [Identities X] (x y z u w : X) : ((L (K x y) z u)*((L (K y x) z u)*w)) = w :=
  (e2614 (L (K x y) z u) (L (K y x) z u) w ((L (K x y) z u)*((L (K y x) z u)*w)) (e3073 x y z u ((L (K x y) z u)*((L (K y x) z u)*w))))
theorem e7214 [Identities X] (x y z u : X) : ((L (K x y) z u)*(a u z (K x y))) = (K x y) :=
  (Eq.symm (e2 (L (K y x) z u) ((L (K x y) z u)*(a u z (K x y))) (a u z (K x y)) (K x y) (e7213 y x z u (a u z (K x y))) (e3676 y x z u)))
theorem e7215 [Identities X] (x y z u : X) : ((K x (L y z u))*(a u z (K x y))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a u z (K x y)))) (e3793 x y z u))) (e7214 x y z u))
theorem e7216 [Identities X] (x y z u : X) : (K (L x y z) u) = (K x (L u y z)) :=
  (e7212 (K x (L u y z)) z y x u (e7215 x u y z))
theorem e7217 [Identities X] (x y z : X) : (K (b (b x (1:X)) y) (L z (b x (1:X)) x)) = (K (x*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e244 x y))) (e7216 (b (b x (1:X)) y) (b x (1:X)) x z)))
theorem e7218 [Identities X] (x y z : X) : (K (b (b x (1:X)) y) (x*z)) = (K (x*y) (b (b x (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b x (1:X)) y) j)) (e244 x z))) (e7217 x y (b (b x (1:X)) z)))
theorem e7219 [Identities X] (x y z : X) : (K (x*y) (b (b x (1:X)) (b x z))) = (K (b (b x (1:X)) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b x (1:X)) y) j)) (e3 x z))) (e7218 x y (b x z))))
theorem e7220 [Identities X] (x y z : X) : (K (b (b x (1:X)) (b x y)) z) = (K y (b (b x (1:X)) (b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b (b x (1:X)) (b x z)))) (e3 x y))) (e7219 x (b x y) z)))
theorem e7221 [Identities X] (x y z : X) : (K (b x (K (b y (1:X)) y)) z) = (K (b x (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e6994 y x))) (e3713 y (b x (1:X)) z))
theorem e7222 [Identities X] (x y z : X) : (K (b x ((b y (1:X))*y)) z) = (K (b x (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) z)) (e27 y))) (e7221 x y z))
theorem e7223 [Identities X] (x y z : X) : (L (K (b x y) z) y (b y (1:X))) = (K (b ((b y (1:X))*x) (1:X)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e2507 x y z (b y (1:X))))) (e7222 ((b y (1:X))*x) y z))
theorem e7224 [Identities X] (x y z : X) : (K (b x y) (L z y (b y (1:X)))) = (K (b ((b y (1:X))*x) (1:X)) z) :=
  (Eq.trans (Eq.symm (e3793 (b x y) z y (b y (1:X)))) (e7223 x y z))
theorem e7225 [Identities X] (x y z : X) : (K x (b (b y (1:X)) (b y (L z (b y x) (b (b y x) (1:X)))))) = (K (b ((b (b y x) (1:X))*(b y (1:X))) (1:X)) z) :=
  (Eq.trans (Eq.symm (e7220 y x (L z (b y x) (b (b y x) (1:X))))) (e7224 (b y (1:X)) (b y x) z))
theorem e7226 [Identities X] (x y z : X) : (K x (L (b (b y (1:X)) (b y z)) (b y x) (b (b y x) (1:X)))) = (K (b ((b (b y x) (1:X))*(b y (1:X))) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e7209 y z (b y x) (b (b y x) (1:X)))))) (e7225 x y z))
theorem e7227 [Identities X] (x y z : X) : (K x (L (b (b y (1:X)) (b y z)) (b y x) y)) = (K (b ((b (b y x) (1:X))*(b y (1:X))) (1:X)) z) :=
  (Eq.trans (Eq.symm (e7203 x (b (b y (1:X)) (b y z)) y)) (e7226 x y z))
theorem e7228 [Identities X] (x y z : X) : (L x (s y z) z) = (L x (b z y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e43 y z))) (e6362 x (s y z) z)))
theorem e7229 [Identities X] (x y z : X) : (b (x*(s y x)) ((K x (b x y))*(T y z))) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s y x)) ((K x (b x y))*j))) (Eq.symm (e2349 y z)))) (e5138 x y (K y z)))
theorem e7230 [Identities X] (x y z : X) : (b (x*(s y x)) ((T x (b x y))*((b x y)*z))) = (L z (b x y) (T x (b x y))) :=
  (Eq.symm (Eq.trans (e30 z (b x y) (T x (b x y))) (congrArg (fun j : X => (b j ((T x (b x y))*((b x y)*z)))) (e2133 x y))))
theorem e7231 [Identities X] (x y z : X) : (L (K (b (b x (1:X)) (b x y)) z) (b x y) (T x (b x y))) = (b (x*(s y x)) ((T x (b x y))*(b x (T y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s y x)) ((T x (b x y))*j))) (e7108 x y z))) (e7230 x y (K (b (b x (1:X)) (b x y)) z))))
theorem e7232 [Identities X] (x y z : X) : (L (K (b (b x (1:X)) (b x y)) z) (b x y) (T x (b x y))) = (b (x*(s y x)) ((K x (b x y))*(T y z))) :=
  (Eq.trans (e7231 x y z) (congrArg (fun j : X => (b (x*(s y x)) j)) (e2768 x (b x y) (T y z))))
theorem e7233 [Identities X] (x y z : X) : (L (K (b (b x (1:X)) (b x y)) z) (b x y) (T x (b x y))) = (K y z) :=
  (Eq.trans (e7232 x y z) (e7229 x y z))
theorem e7234 [Identities X] (x y z u : X) : ((T x y)*((T y x)*z)) = ((x*y)*u) → (L z (T y x) (T x y)) = u :=
  fun h1 => (e230 (T x y) (T y x) u z (Eq.trans (congrArg (fun j : X => (j*u)) (e1743 x y)) (Eq.symm h1)))
theorem e7235 [Identities X] (x y z : X) : ((T x y)*((T y x)*z)) = ((x*y)*(L z y x)) :=
  (Eq.symm (Eq.trans (e37 x y z) (Eq.symm (e4900 x y z))))
theorem e7236 [Identities X] (x y z : X) : (L x (T y z) (T z y)) = (L x y z) :=
  (e7234 z y x (L x y z) (e7235 z y x))
theorem e7237 [Identities X] (x y z : X) : (L x (b y z) (T y (s z y))) = (L x (s z y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (T y (s z y)))) (e43 z y))) (e7236 x (s z y) y))
theorem e7238 [Identities X] (x y z : X) : (L x (b y z) (T y (b y z))) = (L x (s z y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y z) j)) (e2238 y z))) (e7237 x y z))
theorem e7239 [Identities X] (x y z : X) : (L (K (b (b x (1:X)) (b x y)) z) (s y x) x) = (K y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7233 x y z)) (e7238 (K (b (b x (1:X)) (b x y)) z) x y)))
theorem e7240 [Identities X] (x y z : X) : (K (b (b x (1:X)) (b x y)) (L z (s y x) x)) = (K y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7239 x y z)) (e3793 (b (b x (1:X)) (b x y)) z (s y x) x)))
theorem e7241 [Identities X] (x y z : X) : (K x (b (b y (1:X)) (b y (L z (s x y) y)))) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7240 y x z)) (e7220 y x (L z (s x y) y))))
theorem e7242 [Identities X] (x y z : X) : (K x (L (b (b y (1:X)) (b y z)) (s x y) y)) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e7209 y z (s x y) y)))) (e7241 x y z))
theorem e7243 [Identities X] (x y z : X) : (K x (L (b (b y (1:X)) (b y z)) (b y x) y)) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7228 (b (b y (1:X)) (b y z)) x y))) (e7242 x y z))
theorem e7244 [Identities X] (x y z : X) : (K (b ((b (b x y) (1:X))*(b x (1:X))) (1:X)) z) = (K y z) :=
  (Eq.trans (Eq.symm (e7227 y x z)) (e7243 y x z))
theorem e7245 [Identities X] (x y z u : X) : (K (b (x*(b (b y (1:X)) (1:X))) z) u) = (K (b (x*y) z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) u)) (e4722 y x))) (e7133 y (x*y) z u))
theorem e7246 [Identities X] (x y z : X) : (K (b ((b (b (b x (1:X)) y) (1:X))*x) (1:X)) z) = (K y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7244 (b x (1:X)) y z)) (e7245 (b (b (b x (1:X)) y) (1:X)) x (1:X) z)))
theorem e7247 [Identities X] (x y z : X) : ((b (b (s (1:X) x) y) z)*(K (b x (1:X)) x)) = (b (b (b x (1:X)) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e1984 x y))) (e3523 x (b (s (1:X) x) y) z)))
theorem e7248 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(b (b (b x (1:X)) y) z)) = (b (b (s (1:X) x) y) z) :=
  (e1960 (b (b (s (1:X) x) y) z) x (b (b (b x (1:X)) y) z) (e7247 x y z))
theorem e7249 [Identities X] (x y z u w : X) : (K (b (b (b (s (1:X) x) y) z) u) w) = (K (b (b (b (b x (1:X)) y) z) u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) w)) (e7248 x y z))) (e7133 x (b (b (b x (1:X)) y) z) u w))
theorem e7250 [Identities X] (x y z : X) : (K (b x (s (1:X) y)) z) = (K (b x (b y (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) z)) (e801 y))) (e4726 x y (b y (1:X)) z))
theorem e7251 [Identities X] (x y z : X) : (s (T x y) (b z x)) = (z*(K (b (b (b z x) (1:X)) z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3112 (b z x) z y)) (e6603 z x y)))
theorem e7252 [Identities X] (x y z : X) : (s (T x y) (b (s (1:X) z) x)) = ((s (1:X) z)*(K (b (b (b (s (1:X) z) x) (1:X)) (b z (1:X))) y)) :=
  (Eq.trans (e7251 x y (s (1:X) z)) (congrArg (fun j : X => ((s (1:X) z)*j)) (e7250 (b (b (s (1:X) z) x) (1:X)) z y)))
theorem e7253 [Identities X] (x y z : X) : (s (T x y) (b (s (1:X) z) x)) = ((s (1:X) z)*(K (b (b (b (b z (1:X)) x) (1:X)) (b z (1:X))) y)) :=
  (Eq.trans (e7252 x y z) (congrArg (fun j : X => ((s (1:X) z)*j)) (e7249 z x (1:X) (b z (1:X)) y)))
theorem e7254 [Identities X] (x y z : X) : ((x*(K (b (b x y) (1:X)) z))*(b x (1:X))) = (K (b (y*(b x (1:X))) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e2361 y x z))) (e6608 y x z))
theorem e7255 [Identities X] (x y z : X) : (s (K (b (x*(b (s (1:X) y) (1:X))) (1:X)) z) y) = ((s (1:X) y)*(K (b (b (s (1:X) y) x) (1:X)) z)) :=
  (e3638 ((s (1:X) y)*(K (b (b (s (1:X) y) x) (1:X)) z)) (1:X) y (K (b (x*(b (s (1:X) y) (1:X))) (1:X)) z) (e7254 (s (1:X) y) x z))
theorem e7256 [Identities X] (x y z : X) : ((s (1:X) x)*(K (b (b (s (1:X) x) y) (1:X)) z)) = (s (K (b (y*x) (1:X)) z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K (b (y*j) (1:X)) z) x)) (e97 (1:X) x))) (e7255 y x z)))
theorem e7257 [Identities X] (x y z : X) : ((s (1:X) x)*(K (b y (s (1:X) x)) z)) = (s (K (b (y*x) (1:X)) z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e2504 (s (1:X) x) y z))) (e7256 x y z))
theorem e7258 [Identities X] (x y z : X) : ((s (1:X) x)*(K (b y (b x (1:X))) z)) = (s (K (b (y*x) (1:X)) z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e7250 y x z))) (e7257 x y z))
theorem e7259 [Identities X] (x y z : X) : (s (T x y) (b (s (1:X) z) x)) = (s (K (b ((b (b (b z (1:X)) x) (1:X))*z) (1:X)) y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e7253 x y z))) (e7258 z (b (b (b z (1:X)) x) (1:X)) y))
theorem e7260 [Identities X] (x y z : X) : (s (T x y) (b (s (1:X) z) x)) = (s (K x y) z) :=
  (Eq.trans (e7259 x y z) (congrArg (fun j : X => (s j z)) (e7246 z x y)))
theorem e7261 [Identities X] (x y : X) : (s (T x y) (b (s (1:X) y) x)) = (s (1:X) (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7260 x y y))) (e3464 x y))
theorem e7262 [Identities X] (x y z : X) : (s (T x (y*(L (b y (1:X)) y z))) (b (s (1:X) (y*(L (b y (1:X)) y z))) x)) = (s (1:X) (y*(b (z*y) z))) :=
  (Eq.trans (e7261 x (y*(L (b y (1:X)) y z))) (congrArg (fun j : X => (s (1:X) j)) (e4670 y z x)))
theorem e7263 [Identities X] (x y z : X) : (s (b (b (x*y) x) (1:X)) (b (s (1:X) (y*(L (b y (1:X)) y z))) (b (L (b y (1:X)) y x) (1:X)))) = (s (1:X) (y*(b (z*y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s (1:X) (y*(L (b y (1:X)) y z))) (b (L (b y (1:X)) y x) (1:X))))) (e7032 y x y z))) (e7262 (b (L (b y (1:X)) y x) (1:X)) y z))
theorem e7264 [Identities X] (x y : X) : (s (b (b (x*y) x) (1:X)) (b (b y (1:X)) (1:X))) = (s (1:X) (y*(b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (b (x*y) x) (1:X)) j)) (e7028 y y x))) (e7263 x y x))
theorem e7265 [Identities X] (x y : X) : (s (K x (b x (1:X))) (b (y*x) y)) = (s (1:X) (T (b (y*x) y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (y*x) y))) (e694 x y))) (e3464 x (b (y*x) y)))
theorem e7266 [Identities X] (x y : X) : (s (1:X) (T (b x y) (b y x))) = (b (b x y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e1682 x y))) (e1123 (b x y) (b y x))))
theorem e7267 [Identities X] (x y : X) : (s (1:X) (T (b (x*y) x) y)) = (b (b (x*y) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (T (b (x*y) x) j))) (e9 x y))) (e7266 (x*y) x))
theorem e7268 [Identities X] (x y : X) : (s (K x (b x (1:X))) (b (y*x) y)) = (b (b (y*x) y) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7265 x y))) (e7267 y x))
theorem e7269 [Identities X] (x y : X) : ((s (1:X) x)*(K y (b y (1:X)))) = (s (K y (b y (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5311 y x)) (e944 y (s (1:X) x))))
theorem e7270 [Identities X] (x y : X) : ((s (1:X) (b (x*y) x))*(K y (b y (1:X)))) = (b (b (x*y) x) (1:X)) :=
  (Eq.trans (e7269 (b (x*y) x) y) (e7268 y x))
theorem e7271 [Identities X] (x y : X) : (s (x*(K y (b y (1:X)))) (b (b y (1:X)) (1:X))) = (s x y) :=
  (e718 x y (K y (b y (1:X))) (s x y) (b (b y (1:X)) (1:X)) (e863 (s x y) y))
theorem e7272 [Identities X] (x y : X) : (s (b (b (x*y) x) (1:X)) (b (b y (1:X)) (1:X))) = (s (s (1:X) (b (x*y) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (b y (1:X)) (1:X)))) (e7270 x y))) (e7271 (s (1:X) (b (x*y) x)) y))
theorem e7273 [Identities X] (x y : X) : (s (s (1:X) (b (x*y) x)) y) = (s (1:X) (y*(b (x*y) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7264 x y)) (e7272 x y)))
theorem e7274 [Identities X] (x y z : X) : (T ((s x y)*(K y (b y (1:X)))) y) = (z*(K y (b y (1:X)))) → (b y x) = z :=
  fun h1 => (e18 (b y x) (K y (b y (1:X))) z (Eq.trans (Eq.symm (e889 x y)) h1))
theorem e7275 [Identities X] (x y z : X) : (s x (y*(b (z*y) z))) = (b (y*(b (z*y) z)) x) :=
  (Eq.symm (e7274 x (y*(b (z*y) z)) (s x (y*(b (z*y) z))) (e4668 ((s x (y*(b (z*y) z)))*(K (y*(b (z*y) z)) (b (y*(b (z*y) z)) (1:X)))) y z)))
theorem e7276 [Identities X] (x y : X) : (s (s (1:X) (b (x*y) x)) y) = (b (y*(b (x*y) x)) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7273 x y))) (e7275 (1:X) y x))
theorem e7277 [Identities X] (x y : X) : (b (x*(b (y*x) y)) (1:X)) = (b x (s (1:X) (b (y*x) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7019 y x)) (e7276 y x)))
theorem e7278 [Identities X] (x y : X) : (b (b (x*(b (y*x) y)) (1:X)) (s (1:X) (b (y*x) y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (1:X) (b (y*x) y)))) (e7276 y x))) (e97 (s (1:X) (b (y*x) y)) x))
theorem e7279 [Identities X] (x y : X) : ((b x (x*y))*(b (x*y) x)) = (b (s (1:X) (b (x*y) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (b (x*y) x)) j)) (e9 x y))) (e592 (x*y) x)))
theorem e7280 [Identities X] (x y : X) : (b (s (1:X) (b (x*y) x)) y) = (y*(b (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (x*y) x))) (e9 x y))) (e7279 x y)))
theorem e7281 [Identities X] (x y : X) : ((s (1:X) (b (x*y) x))*(y*(b (x*y) x))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (b (x*y) x))*j)) (e7280 x y))) (e3 (s (1:X) (b (x*y) x)) y))
theorem e7282 [Identities X] (x y z : X) : ((b x (1:X))*(T (b (b x (1:X)) y) z)) = (s (T (y*x) z) x) :=
  (Eq.trans (e248 x y z) (Eq.symm (e2042 y x z)))
theorem e7283 [Identities X] (x y z : X) : ((b (x*(b (y*x) y)) (1:X))*(T (b (b (x*(b (y*x) y)) (1:X)) (s (1:X) (b (y*x) y))) z)) = (s (T x z) (x*(b (y*x) y))) :=
  (Eq.trans (e7282 (x*(b (y*x) y)) (s (1:X) (b (y*x) y)) z) (congrArg (fun j : X => (s (T j z) (x*(b (y*x) y)))) (e7281 y x)))
theorem e7284 [Identities X] (x y z : X) : ((b (x*(b (y*x) y)) (1:X))*(T x z)) = (s (T x z) (x*(b (y*x) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*(b (y*x) y)) (1:X))*(T j z))) (e7278 x y))) (e7283 x y z))
theorem e7285 [Identities X] (x y z : X) : ((b (x*(b (y*x) y)) (1:X))*(T x z)) = (b (x*(b (y*x) y)) (T x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7284 x y z))) (e7275 (T x z) x y))
theorem e7286 [Identities X] (x y z : X) : ((b x (s (1:X) (b (y*x) y)))*(T x z)) = (b (x*(b (y*x) y)) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x z))) (e7277 x y))) (e7285 x y z))
theorem e7287 [Identities X] (x y z : X) : (T ((s (1:X) (b (x*y) x))*(K y z)) y) = (b (y*(b (x*y) x)) (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7027 x y z))) (e7286 y x z))
theorem e7288 [Identities X] (x y z : X) : (T (T (s (1:X) (b (x*y) x)) z) y) = (b (y*(b (x*y) x)) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e6815 x y z))) (e7287 x y z))
theorem e7289 [Identities X] (x y z : X) : (T (T (s (1:X) (b (x*y) x)) z) y) = (T (s (1:X) (b (x*y) x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e7024 x y))) (e63 (s (1:X) (b (x*y) x)) y z)))
theorem e7290 [Identities X] (x y z : X) : (b (x*(b (y*x) y)) (T x z)) = (T (s (1:X) (b (y*x) y)) z) :=
  (Eq.trans (Eq.symm (e7288 y x z)) (e7289 y x z))
theorem e7291 [Identities X] (x y z : X) : (T (x*(L (b x (1:X)) x y)) z) = ((T x z)*(b (y*(T x z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) z)) (e4149 x z y))) (e500 x z y))
theorem e7292 [Identities X] (x y z : X) : ((T x y)*(b (z*(T x y)) z)) = (x*(b (z*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4670 x z y)) (e7291 x z y)))
theorem e7293 [Identities X] (x y : X) : (L (b (b (x*y) x) (1:X)) (b (x*y) x) y) = (s (1:X) (b (x*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (b (x*y) x) (1:X)) (b (x*y) x) j)) (e9 x y))) (e823 (x*y) x))
theorem e7294 [Identities X] (x y : X) : (b (x*(b (y*x) y)) x) = (s (1:X) (b (y*x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7293 y x)) (e38 (b (y*x) y) x)))
theorem e7295 [Identities X] (x y z : X) : (b (x*(b (y*x) y)) (T x z)) = (s (1:X) (b (y*(T x z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x z))) (e7292 x z y))) (e7294 (T x z) y))
theorem e7296 [Identities X] (x y z : X) : (s (1:X) (b (x*(T y z)) x)) = (T (s (1:X) (b (x*y) x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7290 y x z)) (e7295 y x z)))
theorem e7297 [Identities X] (x y z : X) : (b (T (s (1:X) (b (x*y) x)) z) (1:X)) = (b (x*(T y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e7296 x y z))) (e97 (1:X) (b (x*(T y z)) x)))
theorem e7298 [Identities X] (x y : X) : (b (b (T (s (1:X) x) y) (1:X)) (1:X)) = (T (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e146 (1:X) x))) (e562 (s (1:X) x) y)))
theorem e7299 [Identities X] (x y z : X) : (b (b (x*(T y z)) x) (1:X)) = (T (b (b (x*y) x) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e7297 x y z))) (e7298 (b (x*y) x) z))
theorem e7300 [Identities X] (x y z u : X) : (K x (b (T (b (b (y*z) y) (1:X)) u) x)) = (K x (b (1:X) ((b (y*(T z u)) y)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (e7299 y z u))) (e4217 x (b (y*(T z u)) y) (1:X)))
theorem e7301 [Identities X] (x y z u : X) : (K x (b (1:X) ((b (y*(T z u)) y)*x))) = (K x (T (b (b (b (y*z) y) (1:X)) x) u)) :=
  (Eq.trans (Eq.symm (e7300 x y z u)) (e7190 x (b (b (y*z) y) (1:X)) u))
theorem e7302 [Identities X] (x y z u : X) : (L x y (a z u z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e6368 z u y x))) (e6357 x y z u))
theorem e7303 [Identities X] (x y z u : X) : (((a x y x)*z)*u) = ((a x y x)*(z*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e6368 x y z u))) (e72 (a x y x) z u)))
theorem e7304 (x y z u : X) : (s ((x*(y*z))*u) ((L z y x)*u)) = (R (x*y) (L z y x) u) :=
  (Eq.symm (Eq.trans (e48 (x*y) (L z y x) u) (congrArg (fun j : X => (s (j*u) ((L z y x)*u))) (e37 x y z))))
theorem e7305 [Identities X] (x y z u w : X) : (R ((a x y x)*z) (L u z (a x y x)) w) = (s (((a x y x)*(z*u))*w) (u*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (((a x y x)*(z*u))*w) (j*w))) (e7302 u z x y))) (e7304 (a x y x) z u w)))
theorem e7306 [Identities X] (x y z u w : X) : (R ((a x y x)*z) (L u z (a x y x)) w) = (s ((a x y x)*((z*u)*w)) (u*w)) :=
  (Eq.trans (e7305 x y z u w) (congrArg (fun j : X => (s j (u*w))) (e7303 x y (z*u) w)))
theorem e7307 [Identities X] (x y z u : X) : (s ((a x y x)*z) u) = ((a x y x)*(s z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((a x y x)*z) j)) (e7302 u (s z u) x y))) (e1577 (a x y x) z u))
theorem e7308 [Identities X] (x y z u w : X) : (R ((a x y x)*z) (L u z (a x y x)) w) = ((a x y x)*(s ((z*u)*w) (u*w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7306 x y z u w))) (e7307 x y ((z*u)*w) (u*w)))
theorem e7309 [Identities X] (x y z u w : X) : (R ((a x y x)*z) (L u z (a x y x)) w) = ((a x y x)*(R z u w)) :=
  (Eq.trans (e7308 x y z u w) (congrArg (fun j : X => ((a x y x)*j)) (Eq.symm (e48 z u w))))
theorem e7310 [Identities X] (x y z u w : X) : (R ((a x y x)*z) u w) = ((a x y x)*(R z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R ((a x y x)*z) j w)) (e7302 u z x y))) (e7309 x y z u w))
theorem e7311 [Identities X] (x y z u : X) : ((b x y)*(R (b (b x y) (1:X)) z u)) = (b x (y*(R (b y x) z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*(R (b y j) z u)))) (e11 x))) (e5984 x y (1:X) z u)))
theorem e7312 [Identities X] (x y z u : X) : ((b x (y*x))*(R (b (b x (y*x)) x) z u)) = (T (y*(R (b y x) z u)) x) :=
  (Eq.symm (Eq.trans (e13 (y*(R (b y x) z u)) x) (Eq.symm (e5985 x y x z u))))
theorem e7313 [Identities X] (x y z u : X) : ((T x y)*(R (b (b y (x*y)) y) z u)) = (T (x*(R (b x y) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (b y (x*y)) y) z u))) (Eq.symm (e13 x y)))) (e7312 y x z u))
theorem e7314 [Identities X] (x y z u : X) : ((T x y)*(R (b (T x y) y) z u)) = (T (x*(R (b x y) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(R (b j y) z u))) (Eq.symm (e13 x y)))) (e7313 x y z u))
theorem e7315 [Identities X] (x y : X) : ((s x y)*(K x y)) = (s (T x y) y) :=
  (Eq.symm (Eq.trans (e2551 x y) (Eq.symm (e5349 x y x))))
theorem e7316 [Identities X] (x y : X) : (x*((K y x)*(K (y*x) y))) = (s (T (y*x) y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7315 (y*x) y)) (e4572 y x (K (y*x) y))))
theorem e7317 [Identities X] (x y : X) : (x*(b y (R y x y))) = (s (T (y*x) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5328 y x))) (e7316 x y))
theorem e7318 [Identities X] (x y : X) : (R x (b x (1:X)) (b y (R y (b x (1:X)) y))) = (s (b y (R y (b x (1:X)) y)) (s (T (y*(b x (1:X))) y) y)) :=
  (Eq.trans (e2073 x (b y (R y (b x (1:X)) y))) (congrArg (fun j : X => (s (b y (R y (b x (1:X)) y)) j)) (e7317 (b x (1:X)) y)))
theorem e7319 [Identities X] (x y z : X) : (T x (b y (R y z y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e5332 y z))) (e6354 x y (s (y*z) y)))
theorem e7320 [Identities X] (x y z : X) : (s (x*(b y (R y z y))) x) = (b y (R y z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(b y (R y z y))) j)) (e7319 x y z))) (e450 x (b y (R y z y))))
theorem e7321 [Identities X] (x y : X) : (s (s (T (x*y) x) x) y) = (b x (R x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e7317 y x))) (e7320 y x y))
theorem e7322 [Identities X] (x y z u : X) : (T (x*y) (K z (x*y))) = (x*u) → u = y :=
  fun h1 => (e24 x u y (Eq.trans (Eq.symm h1) (Eq.symm (Eq.symm (e1070 (x*y) z)))))
theorem e7323 [Identities X] (x y : X) : (T x (K y (y*x))) = x :=
  (e7322 y x y (T x (K y (y*x))) (e2579 y x (y*x)))
theorem e7324 [Identities X] (x y : X) : ((K (x*y) x)*y) = (y*(K (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (x*y) x))) (e7323 y x))) (e2544 y x (x*y))))
theorem e7325 [Identities X] (x y : X) : ((b x (1:X))*(K (y*(b x (1:X))) y)) = ((K (b x y) y)*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e3715 y x))) (e7324 y (b x (1:X)))))
theorem e7326 [Identities X] (x y : X) : (x*(y*(K (x*y) x))) = (T (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3109 x y))) (e3 x (T (x*y) x)))
theorem e7327 [Identities X] (x y : X) : (x*((K (b y x) x)*(b y (1:X)))) = (T (x*(b y (1:X))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e7325 y x))) (e7326 x (b y (1:X))))
theorem e7328 [Identities X] (x y : X) : (K x y) = ((s (x*y) x)*(b y (1:X))) :=
  (Eq.symm (Eq.trans (e2093 x y) (Eq.symm (e2348 x y))))
theorem e7329 [Identities X] (x y : X) : ((x*(T (b x y) y))*(b y (1:X))) = (K (b x y) y) :=
  (Eq.symm (Eq.trans (e7328 (b x y) y) (congrArg (fun j : X => (j*(b y (1:X)))) (e1049 x y))))
theorem e7330 [Identities X] (x y : X) : (K (b (x*(b y (1:X))) (1:X)) y) = (K (b x y) y) :=
  (Eq.trans (Eq.symm (e6608 x y y)) (e7329 x y))
theorem e7331 [Identities X] (x y z : X) : (b x (K (b (x*y) (1:X)) z)) = (y*(T (b y (b x (1:X))) z)) :=
  (e117 x (y*(T (b y (b x (1:X))) z)) (K (b (x*y) (1:X)) z) (e6605 x y z))
theorem e7332 [Identities X] (x y z : X) : (b x (T (x*(b y (1:X))) z)) = (b y (K (b (y*(b x (1:X))) (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e7331 y (b x (1:X)) z))) (e248 x (b y (1:X)) z)))
theorem e7333 [Identities X] (x y z : X) : (x*(b y (K (b (y*(b x (1:X))) (1:X)) z))) = (T (x*(b y (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e7332 x y z))) (e3 x (T (x*(b y (1:X))) z)))
theorem e7334 [Identities X] (x y : X) : (x*(b y (K (b y x) x))) = (T (x*(b y (1:X))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b y j))) (e7330 y x))) (e7333 x y x))
theorem e7335 [Identities X] (x y : X) : (s (s (x*((K (b y x) x)*(b y (1:X)))) x) (b y (1:X))) = (y*(s (T (x*(b y (1:X))) x) x)) :=
  (Eq.trans (e982 x (K (b y x) x) y) (congrArg (fun j : X => (y*(s j x))) (e7334 x y)))
theorem e7336 [Identities X] (x y : X) : (s (s (T (x*(b y (1:X))) x) x) (b y (1:X))) = (y*(s (T (x*(b y (1:X))) x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s j x) (b y (1:X)))) (e7327 x y))) (e7335 x y))
theorem e7337 [Identities X] (x y : X) : (x*(s (T (y*(b x (1:X))) y) y)) = (b y (R y (b x (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7321 y (b x (1:X)))) (e7336 y x)))
theorem e7338 [Identities X] (x y : X) : (s (b x (R x (b y (1:X)) x)) (s (T (x*(b y (1:X))) x) x)) = y :=
  (e19 y (s (T (x*(b y (1:X))) x) x) (b x (R x (b y (1:X)) x)) (e7337 y x))
theorem e7339 [Identities X] (x y : X) : (R x (b x (1:X)) (b y (R y (b x (1:X)) y))) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e7318 x y))) (e7338 y x))
theorem e7340 [Identities X] (x y : X) : (R x (b x (1:X)) (a y (b x (1:X)) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b x (1:X)) j)) (e5334 y (b x (1:X))))) (e7339 x y))
theorem e7341 [Identities X] (x y : X) : ((b x (1:X))*(a y (b x (1:X)) y)) = (b x (a y (b x (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (a y (b x (1:X)) y))) (e7340 x y))) (e414 x (a y (b x (1:X)) y))))
theorem e7342 [Identities X] (x y : X) : (s (T (x*y) x) x) = (y*(a x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e5334 x y))) (e7317 y x)))
theorem e7343 [Identities X] (x y : X) : (T (x*(a y x y)) y) = (b y (T (y*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e7342 y x))) (e43 (T (y*x) y) y))
theorem e7344 [Identities X] (x y : X) : (T (b x (a y (b x (1:X)) y)) y) = (b y (T (y*(b x (1:X))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e7341 x y))) (e7343 (b x (1:X)) y))
theorem e7345 [Identities X] (x y z u : X) : (T ((b x (a y (b x (1:X)) y))*(R (b (b x (a y (b x (1:X)) y)) (1:X)) z u)) y) = ((b y (T (y*(b x (1:X))) y))*(R (b (T (b x (a y (b x (1:X)) y)) y) (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (T (b x (a y (b x (1:X)) y)) y) (1:X)) z u))) (e7344 x y))) (e553 (b x (a y (b x (1:X)) y)) y z u)))
theorem e7346 [Identities X] (x y z u : X) : (T ((b x (a y (b x (1:X)) y))*(R (b (b x (a y (b x (1:X)) y)) (1:X)) z u)) y) = ((b y (T (y*(b x (1:X))) y))*(R (b (b y (T (y*(b x (1:X))) y)) (1:X)) z u)) :=
  (Eq.trans (e7345 x y z u) (congrArg (fun j : X => ((b y (T (y*(b x (1:X))) y))*(R (b j (1:X)) z u))) (e7344 x y)))
theorem e7347 [Identities X] (x y z u : X) : (T ((b x (a y (b x (1:X)) y))*(R (b (b x (a y (b x (1:X)) y)) (1:X)) z u)) y) = (b y ((T (y*(b x (1:X))) y)*(R (b (T (y*(b x (1:X))) y) y) z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7346 x y z u))) (e7311 y (T (y*(b x (1:X))) y) z u))
theorem e7348 [Identities X] (x y z u : X) : (T ((b x (a y (b x (1:X)) y))*(R (b (b x (a y (b x (1:X)) y)) (1:X)) z u)) y) = (b y (T ((y*(b x (1:X)))*(R (b (y*(b x (1:X))) y) z u)) y)) :=
  (Eq.trans (e7347 x y z u) (congrArg (fun j : X => (b y j)) (e7314 (y*(b x (1:X))) y z u)))
theorem e7349 [Identities X] (x y z u : X) : (T ((b x (a y (b x (1:X)) y))*(R (b (b x (a y (b x (1:X)) y)) (1:X)) z u)) y) = (b y (T (y*((b x (1:X))*(R (b (b x (1:X)) (1:X)) z u))) y)) :=
  (Eq.trans (e7348 x y z u) (congrArg (fun j : X => (b y (T j y))) (e281 y (b x (1:X)) z u)))
theorem e7350 [Identities X] (x y z u : X) : (T ((b x (a y (b x (1:X)) y))*(R (b (b x (a y (b x (1:X)) y)) (1:X)) z u)) y) = (b y (T (y*(b x (R x z u))) y)) :=
  (Eq.trans (e7349 x y z u) (congrArg (fun j : X => (b y (T (y*j) y))) (e1368 x z u)))
theorem e7351 [Identities X] (x y z u : X) : (T (b x ((a y (b x (1:X)) y)*(R (b (a y (b x (1:X)) y) x) z u))) y) = (b y (T (y*(b x (R x z u))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e7311 x (a y (b x (1:X)) y) z u))) (e7350 x y z u))
theorem e7352 [Identities X] (x y z u : X) : (T (b x (R ((a y (b x (1:X)) y)*(b (a y (b x (1:X)) y) x)) z u)) y) = (b y (T (y*(b x (R x z u))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x j) y)) (Eq.symm (e7310 y (b x (1:X)) (b (a y (b x (1:X)) y) x) z u)))) (e7351 x y z u))
theorem e7353 [Identities X] (x y z u : X) : (b x (T (x*(b y (R y z u))) x)) = (T (b y (R y z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b y (R j z u)) x)) (e3 (a x (b y (1:X)) x) y))) (e7352 y x z u)))
theorem e7354 [Identities X] (x y : X) : (b (a x (s y x) x) (K y x)) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K y x))) (e5327 y x))) (e2475 (K y x) x (b x y)))
theorem e7355 [Identities X] (x y z u w : X) : (b ((a x y x)*(z*(u*w))) ((((a x y x)*z)*u)*w)) = (a ((a x y x)*z) u w) :=
  (Eq.symm (Eq.trans (e267 ((a x y x)*z) u w) (congrArg (fun j : X => (b j ((((a x y x)*z)*u)*w))) (e7303 x y z (u*w)))))
theorem e7356 [Identities X] (x y z u w : X) : (b ((a x y x)*(z*(u*w))) (((a x y x)*(z*u))*w)) = (a ((a x y x)*z) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x y x)*(z*(u*w))) (j*w))) (e7303 x y z u))) (e7355 x y z u w))
theorem e7357 [Identities X] (x y z u w : X) : (b ((a x y x)*(z*(u*w))) ((a x y x)*((z*u)*w))) = (a ((a x y x)*z) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x y x)*(z*(u*w))) j)) (e7303 x y (z*u) w))) (e7356 x y z u w))
theorem e7358 (x y z u : X) : (b (x*(y*(z*u))) (x*((y*z)*u))) = (L (a y z u) (y*(z*u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (y*(z*u)) x)) (Eq.symm (e267 y z u)))) (e209 (y*(z*u)) ((y*z)*u) x)))
theorem e7359 [Identities X] (x y z u w : X) : (L (a x y z) (x*(y*z)) (a u w u)) = (a ((a u w u)*x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7357 u w x y z)) (e7358 (a u w u) x y z)))
theorem e7360 [Identities X] (x y z u w : X) : (a ((a x y x)*z) u w) = (a z u w) :=
  (Eq.trans (Eq.symm (e7359 z u w x y)) (e7302 (a z u w) (z*(u*w)) x y))
theorem e7361 [Identities X] (x y z u w : X) : (a (b (a x y x) z) u w) = (a z u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u w)) (e3 (a x y x) z))) (e7360 x y (b (a x y x) z) u w)))
theorem e7362 [Identities X] (x y z u : X) : (a (K (b x y) x) z u) = (a (K y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e7354 x y))) (e7361 x (s y x) (K y x) z u))
theorem e7363 [Identities X] (x y z u w v5 : X) : (R ((K x y)*(R (b (K x y) (1:X)) z u)) (K y w) v5) = ((K x y)*(R (b (R (K x y) (K y w) v5) (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (R (K x y) (K y w) v5) (1:X)) z u))) (e6274 x y w v5))) (e1514 (K x y) (K y w) v5 z u)))
theorem e7364 [Identities X] (x y z u w v5 : X) : (R ((K x y)*(R (b (K x y) (1:X)) z u)) (K y w) v5) = ((K x y)*(R (b (K x y) (1:X)) z u)) :=
  (Eq.trans (e7363 x y z u w v5) (congrArg (fun j : X => ((K x y)*(R (b j (1:X)) z u))) (e6274 x y w v5)))
theorem e7365 [Identities X] (x y z u w v5 : X) : (R ((K x y)*(R (b (K x y) (1:X)) z u)) (K y w) v5) = ((K x y)*(R (K y x) z u)) :=
  (Eq.trans (e7364 x y z u w v5) (congrArg (fun j : X => ((K x y)*(R j z u))) (e2399 x y)))
theorem e7366 [Identities X] (x y z u w v5 : X) : (R ((K x y)*(R (K y x) z u)) (K y w) v5) = ((K x y)*(R (K y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R ((K x y)*(R j z u)) (K y w) v5)) (e2399 x y))) (e7365 x y z u w v5))
theorem e7367 (x y z u : X) : (R (s (R x y z) u) u (y*z)) = (s ((x*y)*z) (u*(y*z))) :=
  (Eq.trans (e49 (R x y z) u (y*z)) (congrArg (fun j : X => (s j (u*(y*z)))) (e72 x y z)))
theorem e7368 [Identities X] (x y z : X) : (R (b x (R x y z)) x (y*z)) = (s ((x*y)*z) (x*(y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x (y*z))) (e4785 x y z))) (e7367 x y z x))
theorem e7369 [Identities X] (x y z u : X) : (R ((K x y)*(R (K y x) z u)) (K y x) (z*u)) = (s (((K y x)*z)*u) ((K y x)*(z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (K y x) (z*u))) (e2524 y x (R (K y x) z u)))) (e7368 (K y x) z u))
theorem e7370 [Identities X] (x y z u : X) : (s (((K x y)*z)*u) ((K x y)*(z*u))) = ((K y x)*(R (K x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7366 y x z u y (z*u))) (e7369 y x z u)))
theorem e7371 [Identities X] (x y z : X) : (T (b (b x (K y z)) (1:X)) ((K z y)*x)) = (b (b x (K y z)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (b x (K y z)) (1:X)) j)) (e2524 y z x))) (e7020 x (K y z)))
theorem e7372 [Identities X] (x y z u : X) : (K (s ((x*y)*z) (x*(y*z))) u) = (K (a x y z) (T u (x*(y*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u (x*(y*z))))) (Eq.symm (e267 x y z)))) (e4094 (x*(y*z)) ((x*y)*z) u)))
theorem e7373 [Identities X] (x y z u : X) : (K (R (b x (R x y z)) x (y*z)) u) = (K (a x y z) (T u (x*(y*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e7368 x y z)))) (e7372 x y z u))
theorem e7374 [Identities X] (x y z u : X) : (K (R (b (K x y) (R (K x y) z u)) (K x y) (z*u)) (b (b (z*u) (K y x)) (1:X))) = (K (a (K x y) z u) (b (b (z*u) (K y x)) (1:X))) :=
  (Eq.trans (e7373 (K x y) z u (b (b (z*u) (K y x)) (1:X))) (congrArg (fun j : X => (K (a (K x y) z u) j)) (e7371 (z*u) y x)))
theorem e7375 [Identities X] (x y z u : X) : (K (R ((K x y)*(R (K y x) z u)) (K y x) (z*u)) (b (b (z*u) (K x y)) (1:X))) = (K (a (K y x) z u) (b (b (z*u) (K x y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R j (K y x) (z*u)) (b (b (z*u) (K x y)) (1:X)))) (e2524 y x (R (K y x) z u)))) (e7374 y x z u))
theorem e7376 [Identities X] (x y z u : X) : (K ((K x y)*(R (K y x) z u)) (b (b (z*u) (K x y)) (1:X))) = (K (a (K y x) z u) (b (b (z*u) (K x y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b (b (z*u) (K x y)) (1:X)))) (e7366 x y z u x (z*u)))) (e7375 x y z u))
theorem e7377 [Identities X] (x y z u : X) : (K x (b (b y (K z u)) (1:X))) = (K x ((K u z)*y)) :=
  (Eq.trans (e2484 x y (K z u)) (congrArg (fun j : X => (K x j)) (e2524 z u y)))
theorem e7378 [Identities X] (x y z u : X) : (K ((K x y)*(R (K y x) z u)) ((K y x)*(z*u))) = (K (a (K y x) z u) (b (b (z*u) (K x y)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7376 x y z u)) (e7377 ((K x y)*(R (K y x) z u)) (z*u) x y)))
theorem e7379 [Identities X] (x y z u w : X) : (K x (R (K y z) u w)) = (K x (K y (R z u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4941 x y z u w)) (e4933 x y z u w)))
theorem e7380 [Identities X] (x y z u w v5 : X) : (K ((K x y)*(K y (s (z*u) ((b w z)*u)))) v5) = ((K v5 (K y x))*(K v5 (R (K y w) z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K v5 (K y x))*(K v5 j))) (e3457 y z u w))) (e6260 v5 y x (s (z*u) ((b w z)*u)))))
theorem e7381 [Identities X] (x y z u w v5 : X) : (K ((K x y)*(K y (s (z*u) ((b w z)*u)))) v5) = ((K v5 (K y x))*(K v5 (K y (R w z u)))) :=
  (Eq.trans (e7380 x y z u w v5) (congrArg (fun j : X => ((K v5 (K y x))*j)) (e7379 v5 y w z u)))
theorem e7382 [Identities X] (x y z u w v5 : X) : (K ((K x y)*(K y (s (z*u) ((b w z)*u)))) v5) = (K ((K x y)*(K y (R w z u))) v5) :=
  (Eq.trans (Eq.symm (Eq.symm (e7381 x y z u w v5))) (e6260 v5 y x (R w z u)))
theorem e7383 [Identities X] (x y z u w v5 : X) : (K ((K x y)*(R (K y z) u w)) v5) = (K ((K x y)*(K y (R z u w))) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K x y)*j) v5)) (e3457 y u w z))) (e7382 x y u w z v5))
theorem e7384 [Identities X] (x y z u : X) : (K ((K x y)*(K y (R x z u))) ((K y x)*(z*u))) = (K (a (K y x) z u) (b (b (z*u) (K x y)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7378 x y z u)) (e7383 x y x z u ((K y x)*(z*u)))))
theorem e7385 [Identities X] (x y z u : X) : (T (T x (K y z)) (K z u)) = (T x ((K z u)*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z u))) (e2623 x z y))) (e6228 x z y u))
theorem e7386 [Identities X] (x y z u : X) : (b (K x y) ((L z (K u x) (K x y))*((K u x)*(K x y)))) = ((K u x)*(T z ((K x y)*(K u x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) ((L z (K u x) (K x y))*j))) (e2653 x y u))) (e2649 (K x y) z (K u x)))
theorem e7387 [Identities X] (x y z u : X) : ((K x y)*((L z (K u y) (K y x))*((K u y)*(K y x)))) = ((K u y)*(T z ((K y x)*(K u y)))) :=
  (Eq.trans (Eq.symm (e2524 y x ((L z (K u y) (K y x))*((K u y)*(K y x))))) (e7386 y x z u))
theorem e7388 [Identities X] (x y z u : X) : ((K x y)*(z*((K u y)*(K y x)))) = (T (z*(K u y)) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2665 z u y x))) (e3615 x y (z*(K u y))))
theorem e7389 [Identities X] (x y z u : X) : (T ((L x (K y z) (K z u))*(K y z)) (K z u)) = ((K y z)*(T x ((K z u)*(K y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7387 u z x y)) (e7388 u z (L x (K y z) (K z u)) y)))
theorem e7390 [Identities X] (x y z u : X) : ((K x y)*(T z ((K y u)*(K x y)))) = (T (z*(K x y)) (K y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*(K x y)) (K y u))) (e6283 z x y u))) (e7389 z x y u)))
theorem e7391 [Identities X] (x y z u : X) : ((K x y)*(T z ((K x y)*(K y u)))) = (T (z*(K x y)) (K y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(T z j))) (e2653 y u x))) (e7390 x y z u))
theorem e7392 [Identities X] (x y z u : X) : (b (T ((b (K x y) z)*(K x y)) (K y u)) z) = (K ((K x y)*(K y u)) (b (K x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e7391 x y (b (K x y) z) u))) (e2725 (K x y) z ((K x y)*(K y u))))
theorem e7393 [Identities X] (x y z u : X) : (K ((K x y)*(K y z)) (b (K x y) u)) = (b (T (T u (K x y)) (K y z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j (K y z)) u)) (e2546 x y u))) (e7392 x y u z)))
theorem e7394 [Identities X] (x y z u : X) : (K ((K x y)*(K y z)) (b (K x y) u)) = (b (T u ((K y z)*(K x y))) u) :=
  (Eq.trans (e7393 x y z u) (congrArg (fun j : X => (b j u)) (e7385 u x y z)))
theorem e7395 [Identities X] (x y z u : X) : (K ((K x y)*(K y z)) (b (K x y) u)) = (K ((K y z)*(K x y)) u) :=
  (Eq.symm (Eq.trans (e2347 ((K y z)*(K x y)) u) (Eq.symm (e7394 x y z u))))
theorem e7396 [Identities X] (x y z u : X) : (K ((K x y)*(K y z)) ((K y x)*u)) = (K ((K y z)*(K x y)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K x y)*(K y z)) j)) (e2524 x y u))) (e7395 x y z u))
theorem e7397 [Identities X] (x y z u : X) : (K ((K x y)*(K y z)) ((K y x)*u)) = (K u ((K y z)*(K x y))) :=
  (Eq.trans (e7396 x y z u) (e6264 y z x u))
theorem e7398 [Identities X] (x y z u : X) : (K (a (K x y) z u) (b (b (z*u) (K y x)) (1:X))) = (K (z*u) ((K x (R y z u))*(K y x))) :=
  (Eq.trans (Eq.symm (e7384 y x z u)) (e7397 y x (R y z u) (z*u)))
theorem e7399 [Identities X] (x y z u w v5 : X) : (T (T x (K y z)) (K u (R y w v5))) = (T x ((K y z)*(K (R u w v5) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6227 x y z (R u w v5))) (e4945 (T x (K y z)) y u w v5)))
theorem e7400 [Identities X] (x y z u : X) : (T (T x (K y z)) (K z u)) = (T x ((K y z)*(K z u))) :=
  (Eq.trans (e7385 x y z u) (congrArg (fun j : X => (T x j)) (e2653 z u y)))
theorem e7401 [Identities X] (x y z u w : X) : (T x ((K y z)*(K (R z u w) y))) = (T x ((K y z)*(K z (R y u w)))) :=
  (Eq.trans (Eq.symm (e7399 x y z z u w)) (e7400 x y z (R y u w)))
theorem e7402 [Identities X] (x y z u w : X) : (T x ((K y (R z u w))*(K z y))) = (T x ((K y z)*(K z (R y u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7401 x y z u w)) (e6229 x y z (R z u w))))
theorem e7403 [Identities X] (x y z u w : X) : (x*(K x ((K y z)*(K z (R y u w))))) = (T x ((K y (R z u w))*(K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e7402 x y z u w))) (e2349 x ((K y z)*(K z (R y u w))))))
theorem e7404 [Identities X] (x y z u w : X) : (K x ((K y (R z u w))*(K z y))) = (K x ((K y z)*(K z (R y u w)))) :=
  (Eq.symm (e2 x (K x ((K y (R z u w))*(K z y))) (T x ((K y (R z u w))*(K z y))) (K x ((K y z)*(K z (R y u w)))) (Eq.symm (e2349 x ((K y (R z u w))*(K z y)))) (e7403 x y z u w)))
theorem e7405 [Identities X] (x y z u : X) : (K (a (K x y) z u) (b (b (z*u) (K y x)) (1:X))) = (K (z*u) ((K x y)*(K y (R x z u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7398 x y z u))) (e7404 (z*u) x y z u))
theorem e7406 [Identities X] (x y z u : X) : (K x (K y (s z u))) = (K x (K y (s u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3664 y u z))) (e4232 x y (s u z)))
theorem e7407 [Identities X] (x y z u : X) : (K x (K y (s (b z (1:X)) u))) = (K x (K y (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4861 x y u z)) (e7406 x y u (b z (1:X)))))
theorem e7408 [Identities X] (x y z u : X) : (K x (K y (s (b z (1:X)) (s u z)))) = (K x (K y u)) :=
  (Eq.trans (e7407 x y z (s u z)) (congrArg (fun j : X => (K x (K y j))) (e17 u z)))
theorem e7409 [Identities X] (x y z u : X) : (K x (K y (s (b z (1:X)) (s u z)))) = (K y (K x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7408 y x z u)) (e2620 y x (s (b z (1:X)) (s u z)))))
theorem e7410 [Identities X] (x y z : X) : (K (b (s (b x (1:X)) y) (1:X)) z) = (s (b x (T (x*y) z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e248 x y z))) (e2938 (b x (1:X)) y z)))
theorem e7411 [Identities X] (x y z : X) : (K (b (s (b x (1:X)) (s y x)) (1:X)) z) = (s (s (T y z) x) (s y x)) :=
  (Eq.trans (e7410 x (s y x) z) (congrArg (fun j : X => (s j (s y x))) (e2041 x y z)))
theorem e7412 [Identities X] (x y z u : X) : (K x (K y (s (b z (1:X)) (s u z)))) = (K y (s (s (T u x) z) (s u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y j)) (e7411 z u x))) (e7040 y (s (b z (1:X)) (s u z)) x)))
theorem e7413 [Identities X] (x y z u : X) : (K x (s (s (T y z) u) (s y u))) = (K x (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7409 z x u y)) (e7412 z x u y)))
theorem e7414 [Identities X] (x y z u : X) : (K (b (s (s (1:X) x) y) z) u) = (K (b (s (b x (1:X)) y) z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) u)) (e2182 x y))) (e7133 x (s (b x (1:X)) y) z u))
theorem e7415 [Identities X] (x y z : X) : (K (b (s (s (1:X) x) (s y x)) (1:X)) z) = (s (s (T y z) x) (s y x)) :=
  (Eq.trans (e7414 x (s y x) (1:X) z) (e7411 x y z))
theorem e7416 [Identities X] (x y z u : X) : (K x (K y (b (s (s (1:X) z) (s u z)) (1:X)))) = (K x (s (s (T u y) z) (s u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7415 z u y))) (e3184 x (b (s (s (1:X) z) (s u z)) (1:X)) y)))
theorem e7417 [Identities X] (x y z : X) : ((K (b (s (s (1:X) x) (s y x)) (1:X)) z)*(s y x)) = (s (T y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (Eq.symm (e7415 x y z)))) (e17 (s (T y z) x) (s y x)))
theorem e7418 [Identities X] (x y z u : X) : ((K x (K y (b (s (s (1:X) z) (s u z)) (1:X))))*(s u z)) = (s (T u (K x y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s u z))) (Eq.symm (e2590 x y (b (s (s (1:X) z) (s u z)) (1:X)))))) (e7417 z u (K x y)))
theorem e7419 [Identities X] (x y z u : X) : ((K x (s (s (T y z) u) (s y u)))*(s y u)) = (s (T y (K x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y u))) (e7416 x z u y))) (e7418 x z u y))
theorem e7420 (x y z : X) : (s ((x*(s y z))*z) y) = (R x (s y z) z) :=
  (Eq.symm (Eq.trans (e48 x (s y z) z) (congrArg (fun j : X => (s ((x*(s y z))*z) j)) (e17 y z))))
theorem e7421 [Identities X] (x y z u : X) : (R (K x (s (s (T y z) u) (s y u))) (s y u) u) = (s ((s (T y (K x z)) u)*u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*u) y)) (e7419 x y z u))) (e7420 (K x (s (s (T y z) u) (s y u))) y u)))
theorem e7422 [Identities X] (x y z u : X) : (R (K x (s (s (T y z) u) (s y u))) (s y u) u) = (s (T y (K x z)) y) :=
  (Eq.trans (e7421 x y z u) (congrArg (fun j : X => (s j y)) (e17 (T y (K x z)) u)))
theorem e7423 [Identities X] (x y z u : X) : (R (K x (s (s (T y z) u) (s y u))) (s y u) u) = (K y (K x z)) :=
  (Eq.symm (Eq.trans (e4890 y (K x z)) (Eq.symm (e7422 x y z u))))
theorem e7424 [Identities X] (x y z u : X) : (R (K x (s (s (T y z) u) (s y u))) (s y u) u) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7423 x y z u))) (e2620 y x z))
theorem e7425 [Identities X] (x y z u : X) : (R (K x (K y z)) (s z u) u) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s z u) u)) (e7413 x z y u))) (e7424 x z y u))
theorem e7426 [Identities X] (x y z u : X) : (R (K x (K y z)) (s y u) u) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s y u) u)) (e3184 x z y))) (e7425 x z y u))
theorem e7427 [Identities X] (x y z u : X) : (K x (K y (R z (s x u) u))) = (K z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7426 z x y u)) (e4765 z x y (s x u) u)))
theorem e7428 [Identities X] (x y z u : X) : (K x (K y (R z u (b u x)))) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (R z j (b u x))))) (e165 x u))) (e7427 x y z (b u x)))
theorem e7429 [Identities X] (x y z u : X) : ((K x (K y z))*(s z u)) = (s (T z (K x y)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s z u))) (e7413 x z y u))) (e7419 x z y u))
theorem e7430 [Identities X] (x y z u : X) : (s (T x (K y z)) (b u x)) = ((K y (K z x))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y (K z x))*j)) (e165 x u))) (e7429 y z x (b u x))))
theorem e7431 [Identities X] (x y z u : X) : (s (T x (K y z)) (b u x)) = ((K x (K y z))*u) :=
  (Eq.trans (e7430 x y z u) (congrArg (fun j : X => (j*u)) (e2590 y z x)))
theorem e7432 [Identities X] (x y z u : X) : (b ((K x (K y z))*u) (T x (K y z))) = (b u x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x (K y z)))) (e7431 x y z u))) (e97 (T x (K y z)) (b u x)))
theorem e7433 [Identities X] (x y z u : X) : (L (b x y) x (K y (K z u))) = (b x y) :=
  (Eq.trans (e7175 x y (K z u)) (e7432 y z u x))
theorem e7434 [Identities X] (x y z u : X) : (a (K x (K y z)) u (b u x)) = (1:X) :=
  (e2736 (b u x) u (K x (K y z)) (e7433 u x y z))
theorem e7435 [Identities X] (x y z u : X) : (a (K (K x y) z) u (b u z)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u (b u z))) (Eq.symm (e2541 x y z)))) (e7434 z y x u))
theorem e7436 [Identities X] (x y z : X) : ((K x (K y z))*(K x (K z y))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (K z y)))) (e2541 z y x))) (e3385 (K z y) x))
theorem e7437 [Identities X] (x y z : X) : ((K x (K y z))*(K x (K y z))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (K y z)))) (e3184 x z y))) (e7436 x z y))
theorem e7438 [Identities X] (x y z u w v5 v6 : X) : (a (K (K x y) z) u (b u z)) = ((K w (K v5 v6))*(K w (K v5 v6))) :=
  (Eq.symm (Eq.trans (e7437 w v5 v6) (Eq.symm (e7435 x y z u))))
theorem e7439 [Identities X] (x y z u w v5 v6 v7 : X) : (a (K (K x y) z) u (b u z)) = ((K w (K v5 (R v6 v7 (b v7 w))))*(K v6 (K w v5))) :=
  (Eq.trans (e7438 x y z u w v5 (R v6 v7 (b v7 w))) (congrArg (fun j : X => ((K w (K v5 (R v6 v7 (b v7 w))))*j)) (e7428 w v5 v6 v7)))
theorem e7440 [Identities X] (x y z u w v5 v6 v7 : X) : (a (K (K x y) z) u (b u z)) = ((K w (K v5 (R v6 v7 (b v7 w))))*(K w (K v5 v6))) :=
  (Eq.trans (e7439 x y z u w v5 v6 v7) (congrArg (fun j : X => ((K w (K v5 (R v6 v7 (b v7 w))))*j)) (Eq.symm (e2590 w v5 v6))))

end AimBound.Cert
