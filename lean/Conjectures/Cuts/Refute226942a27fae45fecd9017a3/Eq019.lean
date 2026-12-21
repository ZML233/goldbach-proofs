import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq018

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@2:14586. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e10986 [Identities X] (x y z : X) : ((K x y)*((K (T y z) x)*(K z (s x z)))) = (K z (s (T x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e10966 x (T y z) z))) (e10985 x y z))
theorem e10987 [Identities X] (x y z : X) : ((K x y)*((K y (T x z))*(K z (s x z)))) = (K z (s (T x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(j*(K z (s x z))))) (e2562 y z x))) (e10986 x y z))
theorem e10988 [Identities X] (x y z u : X) : ((K x (K y z))*u) = (u*(K x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e10808 x u y z))) (e2933 x u (K y z)))
theorem e10989 [Identities X] (x y z u : X) : (((K x y)*z)*(K x (K y u))) = ((K x (T y u))*z) :=
  (Eq.trans (Eq.symm (e10988 x y u ((K x y)*z))) (e4563 x y u z))
theorem e10990 [Identities X] (x y z u : X) : ((K x y)*(z*(K x (K y u)))) = ((K x (T y u))*z) :=
  (e16 ((K x (T y u))*z) (K x (K y u)) ((K x (T y u))*(z*(K x (K y u)))) ((K x y)*(z*(K x (K y u)))) (e8609 x (T y u) z (K y u)) (e10989 x y (z*(K x (K y u))) u))
theorem e10991 [Identities X] (x y z u : X) : ((K x y)*(z*(K y (K x u)))) = ((K x (T y u))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(z*j))) (e2620 x y u))) (e10990 x y z u))
theorem e10992 [Identities X] (x y z u : X) : ((K x y)*((K y (T x z))*u)) = (u*(K x (K y z))) :=
  (e2616 y x (u*(K x (K y z))) ((K y (T x z))*u) (e10991 y x u z))
theorem e10993 [Identities X] (x y z : X) : ((K x (s y x))*(K y (K z x))) = (K x (s (T y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10987 y z x)) (e10992 y z x (K x (s y x)))))
theorem e10994 [Identities X] (x y z u : X) : ((K x (K y z))*u) = (u*(K x (K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (u*j)) (e10821 x y z u))) (e8307 u x y z)))
theorem e10995 [Identities X] (x y z : X) : (K x (K y (b z x))) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3348 x y z))) (e2620 x z y))
theorem e10996 [Identities X] (x y : X) : (K x (s (1:X) (b y x))) = (K x (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j x))) (e165 x y))) (e10575 x (b y x))))
theorem e10997 [Identities X] (x y z : X) : ((K x (K y z))*(K x z)) = (K x (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x z))) (e2590 y z x))) (e4001 y z x))
theorem e10998 [Identities X] (x y z : X) : ((K x (K y z))*(K x (s (1:X) z))) = (K x (T (s (1:X) z) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (1:X) z)))) (e4232 x y z))) (e10997 x y (s (1:X) z)))
theorem e10999 [Identities X] (x y z : X) : ((K x (K y (b z x)))*(K x (s z x))) = (K x (T (s (1:X) (b z x)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (b z x)))*j)) (e10996 x z))) (e10998 x y (b z x)))
theorem e11000 [Identities X] (x y z : X) : ((K x (K y z))*(K y (s x y))) = (K y (T (s (1:X) (b x y)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (s x y)))) (e10995 y z x))) (e10999 y z x))
theorem e11001 [Identities X] (x y z u : X) : (L (K x (b y z)) (b y z) u) = (K x (b (b z y) (1:X))) :=
  (Eq.trans (e2377 x (b y z) u) (Eq.symm (e2484 x z y)))
theorem e11002 [Identities X] (x y z u w : X) : (L (T (K x (b y z)) u) (b y z) w) = (T (K x (b (b z y) (1:X))) u) :=
  (Eq.trans (e41 (K x (b y z)) u (b y z) w) (congrArg (fun j : X => (T j u)) (e11001 x y z w)))
theorem e11003 [Identities X] (x y z u w : X) : (L (T (K x (b y z)) u) (b y z) w) = (K x (T (b (b z y) (1:X)) u)) :=
  (Eq.trans (e11002 x y z u w) (Eq.symm (e2558 x (b (b z y) (1:X)) u)))
theorem e11004 [Identities X] (x y z u w : X) : (L (K x (T (b y z) u)) (b y z) w) = (K x (T (b (b z y) (1:X)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y z) w)) (Eq.symm (e2558 x (b y z) u)))) (e11003 x y z u w))
theorem e11005 [Identities X] (x y z u : X) : (K x (T (b (b y z) (1:X)) u)) = (K x (T (b z y) u)) :=
  (Eq.trans (Eq.symm (e11004 x z y u (K (K x (T (b z y) u)) (b (K x (T (b z y) u)) (1:X))))) (e2120 (K x (T (b z y) u)) (b z y)))
theorem e11006 [Identities X] (x y z u : X) : (K x (T (s (1:X) (b y z)) u)) = (K x (T (b z y) u)) :=
  (Eq.trans (e10123 x (b y z) u) (e11005 x y z u))
theorem e11007 [Identities X] (x y z : X) : (K x (T (s y x) z)) = (K x (T (b x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e467 y x z))) (e2801 x (T (s y x) z))))
theorem e11008 [Identities X] (x y z : X) : (K x (T (s (1:X) (b y x)) z)) = (K x (T (s y x) z)) :=
  (Eq.symm (Eq.trans (e11007 x y z) (Eq.symm (e11006 x y x z))))
theorem e11009 [Identities X] (x y z : X) : ((K x (K y z))*(K y (s x y))) = (K y (T (s x y) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11000 x y z))) (e11008 y x z))
theorem e11010 [Identities X] (x y z : X) : ((K x (s y x))*(K y (K z x))) = (K x (T (s y x) z)) :=
  (Eq.trans (Eq.symm (e10994 y x z (K x (s y x)))) (e11009 y x z))
theorem e11011 [Identities X] (x y z : X) : (K x (s (T y z) x)) = (K x (T (s y x) z)) :=
  (Eq.trans (Eq.symm (e10993 x y z)) (e11010 x y z))
theorem e11012 [Identities X] (x y z : X) : (K (b x (1:X)) (s (T (R y x (s (1:X) x)) z) (b x (1:X)))) = (K (b x (1:X)) (T (y*x) z)) :=
  (Eq.trans (e11011 (b x (1:X)) (R y x (s (1:X) x)) z) (congrArg (fun j : X => (K (b x (1:X)) (T j z))) (e10964 y x)))
theorem e11013 [Identities X] (x y z : X) : (K (b x (1:X)) (T (y*x) z)) = (K (b x (1:X)) ((T y z)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) j)) (e10965 y x z))) (e11012 x y z)))
theorem e11014 [Identities X] (x y z : X) : (K (s x y) (y*z)) = (K (b y x) (z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4754 (b y x) y z)) (e4094 y x (y*z))))
theorem e11015 [Identities X] (x y z : X) : (K (s (1:X) x) (x*(T y z))) = (K (b x (1:X)) (T (y*x) z)) :=
  (Eq.trans (e11014 (1:X) x (T y z)) (Eq.symm (e11013 x y z)))
theorem e11016 [Identities X] (x y z : X) : (K (s (1:X) x) (T (y*x) z)) = (K (s (1:X) x) (x*(T y z))) :=
  (Eq.trans (e1140 x (T (y*x) z)) (Eq.symm (e11015 x y z)))
theorem e11017 [Identities X] (x y : X) : (T (b (s x y) (1:X)) x) = (b (b (b (s x y) (1:X)) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (s x y) (1:X)) j)) (e17 x y))) (e9204 (s x y) y))
theorem e11018 [Identities X] (x y z : X) : (K x (T y (s (1:X) z))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e97 (1:X) z))) (e3362 x y (s (1:X) z))))
theorem e11019 [Identities X] (x y z : X) : (K x (T ((s (1:X) y)*z) y)) = (K x (z*(s (1:X) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4754 x (s (1:X) y) z)) (e11018 x ((s (1:X) y)*z) y)))
theorem e11020 [Identities X] (x y z : X) : (T (K (b x y) z) (s y x)) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K (b x y) z) (s j x))) (e3 x y))) (e9251 (b x y) z x))
theorem e11021 [Identities X] (x y z : X) : (K (b x y) (T z (s y x))) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e2558 (b x y) z (s y x)))) (e11020 x y z))
theorem e11022 [Identities X] (x y z : X) : (K (b x y) ((s (1:X) (s y x))*z)) = (K (b x y) (z*(s (1:X) (s y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11019 (b x y) (s y x) z)) (e11021 x y ((s (1:X) (s y x))*z))))
theorem e11023 [Identities X] (x y : X) : (K (x*(s (1:X) y)) y) = (K (s x y) y) :=
  (Eq.symm (Eq.trans (e4081 x y) (Eq.symm (e3223 x y))))
theorem e11024 [Identities X] (x y z : X) : (T (K (s x (s y z)) (s y z)) y) = (K (x*(s (1:X) (s y z))) (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e11023 x (s y z)))) (e2837 (x*(s (1:X) (s y z))) y z))
theorem e11025 [Identities X] (x y z : X) : (K (x*(s (1:X) (s y z))) (b z y)) = (K (s x (s y z)) (b z y)) :=
  (Eq.trans (Eq.symm (e11024 x y z)) (e2837 (s x (s y z)) y z))
theorem e11026 [Identities X] (x y z u : X) : (s x ((K (s y (s z u)) (b u z))*x)) = (K (b u z) (y*(s (1:X) (s z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*x))) (e11025 y z u))) (e2831 x (y*(s (1:X) (s z u))) (b u z)))
theorem e11027 [Identities X] (x y z : X) : (K (b x y) (z*(s (1:X) (s y x)))) = (K (b x y) (s z (s y x))) :=
  (Eq.trans (Eq.symm (e11026 (1:X) z y x)) (e2831 (1:X) (s z (s y x)) (b x y)))
theorem e11028 [Identities X] (x y z : X) : (K (b x y) ((s (1:X) (s y x))*z)) = (K (b x y) (s z (s y x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11022 x y z))) (e11027 x y z))
theorem e11029 [Identities X] (x y z : X) : (K (T (b (s x y) (1:X)) x) ((s (1:X) (s y (b (b (s x y) (1:X)) y)))*z)) = (K (b (b (b (s x y) (1:X)) y) y) (s z (s y (b (b (s x y) (1:X)) y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j ((s (1:X) (s y (b (b (s x y) (1:X)) y)))*z))) (Eq.symm (e11017 x y)))) (e11028 (b (b (s x y) (1:X)) y) y z))
theorem e11030 [Identities X] (x y z : X) : (K (T (b (s x y) (1:X)) x) ((s x y)*z)) = (K (b (b (b (s x y) (1:X)) y) y) (s z (s y (b (b (s x y) (1:X)) y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T (b (s x y) (1:X)) x) (j*z))) (e815 (1:X) y (s x y)))) (e11029 x y z))
theorem e11031 [Identities X] (x y z : X) : (K (b (b (b (s x y) (1:X)) y) y) (s z (s y (b (b (s x y) (1:X)) y)))) = (K (b (s x y) (1:X)) (T ((s x y)*z) x)) :=
  (Eq.trans (Eq.symm (e11030 x y z)) (e2562 (b (s x y) (1:X)) x ((s x y)*z)))
theorem e11032 [Identities X] (x y z u : X) : (K x (T (T (y*z) u) y)) = (K x (T (z*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2702 y z u))) (e10850 x y (T (y*z) u))))
theorem e11033 [Identities X] (x y z u : X) : (K (s x y) (T (z*y) u)) = (K (b y x) (T (y*z) u)) :=
  (Eq.trans (Eq.symm (e11032 (s x y) y z u)) (e2937 x y (T (y*z) u)))
theorem e11034 [Identities X] (x y z : X) : (K (b (b (b (s x y) (1:X)) y) y) (s z (s y (b (b (s x y) (1:X)) y)))) = (K (s (1:X) (s x y)) (T (z*(s x y)) x)) :=
  (Eq.symm (Eq.trans (e11033 (1:X) (s x y) z x) (Eq.symm (e11031 x y z))))
theorem e11035 [Identities X] (x y z : X) : (K (b (b (b (s x y) (1:X)) y) y) (s z (s y (b (b (s x y) (1:X)) y)))) = (K (s (1:X) (s x y)) ((s x y)*(T z x))) :=
  (Eq.trans (e11034 x y z) (e11016 (s x y) z x))
theorem e11036 [Identities X] (x y z : X) : (K (s (1:X) (s x y)) z) = (K (s y x) z) :=
  (Eq.trans (e1140 (s x y) z) (e2940 x y z))
theorem e11037 [Identities X] (x y z : X) : (K (b (b (b (s x y) (1:X)) y) y) (s z (s y (b (b (s x y) (1:X)) y)))) = (K (s y x) ((s x y)*(T z x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11035 x y z))) (e11036 x y ((s x y)*(T z x))))
theorem e11038 [Identities X] (x y z : X) : (K (s (1:X) (T (T x y) y)) z) = (K (s (1:X) x) z) :=
  (Eq.trans (e2530 (T x y) y z) (e3651 x y z))
theorem e11039 [Identities X] (x y z : X) : (K (s (1:X) (T x (s y x))) z) = (K (s (1:X) (s y (s y x))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) (T j (s y x))) z)) (e126 y x))) (e11038 (s y (s y x)) (s y x) z))
theorem e11040 [Identities X] (x y z : X) : (K (T (s (1:X) x) y) z) = (K (T (b x (1:X)) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e7298 x y))) (e1141 (T (s (1:X) x) y) z)))
theorem e11041 [Identities X] (x y z : X) : (K (T (s (1:X) x) (y*x)) z) = (K (b (b (b x (1:X)) y) y) z) :=
  (Eq.trans (e11040 x (y*x) z) (congrArg (fun j : X => (K j z)) (e9205 x y)))
theorem e11042 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) y) y) z) = (K (s (1:X) x) (T z (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2562 (s (1:X) x) (y*x) z)) (e11041 x y z)))
theorem e11043 [Identities X] (x y z : X) : (K (s (1:X) x) (T y (z*x))) = (T (K (b x (1:X)) y) z) :=
  (Eq.trans (Eq.symm (e11042 x z y)) (e2520 (b x (1:X)) z y))
theorem e11044 [Identities X] (x y z : X) : (K (s (1:X) x) (T y (z*x))) = (T (K (s (1:X) x) y) z) :=
  (Eq.trans (e11043 x y z) (congrArg (fun j : X => (T j z)) (Eq.symm (e1140 x y))))
theorem e11045 [Identities X] (x y z : X) : (K (s (1:X) x) (T y (z*x))) = (K (s (1:X) (T x z)) y) :=
  (Eq.symm (Eq.trans (e2530 x z y) (Eq.symm (e11044 x y z))))
theorem e11046 [Identities X] (x y z : X) : (K (s (1:X) (T x (s y x))) z) = (K (s (1:X) x) (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) x) (T z j))) (e17 y x))) (e11045 x z (s y x))))
theorem e11047 [Identities X] (x y z : X) : (K (s (1:X) (s x (s x y))) z) = (K (s (1:X) y) (T z x)) :=
  (Eq.trans (Eq.symm (e11039 y x z)) (e11046 y x z))
theorem e11048 [Identities X] (x y z : X) : (K (s (1:X) (b x y)) (T z y)) = (K (s (1:X) (s y x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) (s y j)) z)) (e165 y x))) (e11047 y (b x y) z)))
theorem e11049 [Identities X] (x y z : X) : (K (s (1:X) (s x y)) (T z x)) = (K (s (1:X) (b y x)) z) :=
  (Eq.trans (Eq.symm (e11048 y x (T z x))) (e3181 (s (1:X) (b y x)) z x))
theorem e11050 [Identities X] (x y z : X) : (K (s (1:X) (s x y)) ((s x y)*(T z x))) = (K (s (1:X) (b y x)) (z*(s x y))) :=
  (Eq.trans (Eq.symm (e11016 (s x y) z x)) (e11049 x y (z*(s x y))))
theorem e11051 [Identities X] (x y z : X) : (K (s (1:X) (b x y)) (z*(s y x))) = (K (s x y) ((s y x)*(T z y))) :=
  (Eq.trans (Eq.symm (e11050 y x z)) (e11036 y x ((s y x)*(T z y))))
theorem e11052 [Identities X] (x y z : X) : (K (s (1:X) (b x y)) z) = (K (b y x) z) :=
  (Eq.trans (e1140 (b x y) z) (e2504 x y z))
theorem e11053 [Identities X] (x y z : X) : (K (s x y) ((s y x)*(T z y))) = (K (b y x) (z*(s y x))) :=
  (Eq.trans (Eq.symm (e11051 x y z)) (e11052 x y (z*(s y x))))
theorem e11054 [Identities X] (x y z : X) : (K (b (b (b (s x y) (1:X)) y) y) (s z (s y (b (b (s x y) (1:X)) y)))) = (K (b x y) (z*(s x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11037 x y z))) (e11053 y x z))
theorem e11055 [Identities X] (x y z : X) : (K (b (b (b (s x y) (1:X)) y) y) (s z (b (s x y) (1:X)))) = (K (b x y) (z*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b (b (s x y) (1:X)) y) y) (s z j))) (e165 y (b (s x y) (1:X))))) (e11054 x y z))
theorem e11056 [Identities X] (x y z : X) : (K x (s y (s (1:X) z))) = (K x (s y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5212 z y))) (e3219 x z (s y (b z (1:X)))))
theorem e11057 [Identities X] (x y z : X) : (K (b (b (b (s x y) (1:X)) y) y) (s z (s (1:X) (s x y)))) = (K (b x y) (z*(s x y))) :=
  (Eq.trans (e11056 (b (b (b (s x y) (1:X)) y) y) z (s x y)) (e11055 x y z))
theorem e11058 [Identities X] (x y z : X) : (K (b (s x y) (1:X)) (T (s z (s (1:X) (s x y))) y)) = (K (b x y) (z*(s x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11057 x y z)) (e6497 (b (s x y) (1:X)) y (s z (s (1:X) (s x y))))))
theorem e11059 [Identities X] (x y z : X) : (K (s (1:X) (s x y)) (T (s z (s (1:X) (s x y))) y)) = (K (b x y) (z*(s x y))) :=
  (Eq.trans (e1140 (s x y) (T (s z (s (1:X) (s x y))) y)) (e11058 x y z))
theorem e11060 [Identities X] (x y z : X) : (K (s (1:X) x) (T (s y (s (1:X) x)) z)) = (K (s (1:X) x) (T (y*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) x) j)) (e9770 y x z))) (e4407 (s (1:X) x) (T (s y (s (1:X) x)) z) x)))
theorem e11061 [Identities X] (x y z : X) : (K (s (1:X) x) (T (s y (s (1:X) x)) z)) = (K (s (1:X) x) (x*(T y z))) :=
  (Eq.trans (e11060 x y z) (e11016 x y z))
theorem e11062 [Identities X] (x y z : X) : (K (s (1:X) (s x y)) ((s x y)*(T z y))) = (K (b x y) (z*(s x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11059 x y z)) (e11061 (s x y) z y)))
theorem e11063 [Identities X] (x y z : X) : (K (s x y) ((s y x)*(T z x))) = (K (b y x) (z*(s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11062 y x z)) (e11036 y x ((s y x)*(T z x)))))
theorem e11064 [Identities X] (x y z : X) : (K (s (T x y) (s x y)) ((s (s x y) (T x y))*(T z (T x y)))) = (K (s (x*y) x) (z*(s (s x y) (T x y)))) :=
  (Eq.trans (e11063 (T x y) (s x y) z) (congrArg (fun j : X => (K j (z*(s (s x y) (T x y))))) (e3802 x y)))
theorem e11065 [Identities X] (x y z u w : X) : (K x (y*(T z (K u w)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6407 y z (K u w)))) (e10951 x (b (s y (y*z)) (1:X)) u w (y*z)))
theorem e11066 [Identities X] (x y z u w : X) : (K x (y*(T z (T u w)))) = (K x (y*(T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2581 z u w))) (e11065 x y (T z u) u w))
theorem e11067 [Identities X] (x y z : X) : (K (s (T x y) (s x y)) ((s (s x y) (T x y))*(T z x))) = (K (s (x*y) x) (z*(s (s x y) (T x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11064 x y z)) (e11066 (s (T x y) (s x y)) (s (s x y) (T x y)) z x y)))
theorem e11068 [Identities X] (x y z : X) : (K (s (T x y) (s x y)) z) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (T j y) (s x y)) z)) (e17 x y))) (e10147 (s x y) y z))
theorem e11069 [Identities X] (x y z : X) : (K (s (x*y) x) (z*(s (s x y) (T x y)))) = (K y ((s (s x y) (T x y))*(T z x))) :=
  (Eq.trans (Eq.symm (e11067 x y z)) (e11068 x y ((s (s x y) (T x y))*(T z x))))
theorem e11070 [Identities X] (x y z u w : X) : (K x ((R (K x y) z u)*w)) = (K x w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*w))) (e3990 x z u y))) (e3977 x (b x z) u y w))
theorem e11071 [Identities X] (x y z u : X) : (K x (((K x y)*z)*u)) = (K x (z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e72 (K x y) z u))) (e11070 x y z u (z*u)))
theorem e11072 [Identities X] (x y z u : X) : (K x ((y*(K x z))*u)) = (K x (y*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e2595 x z y))) (e11071 x (T z y) y u))
theorem e11073 [Identities X] (x y z u : X) : (K x ((s y (T z x))*u)) = (K x ((s y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e5349 y z x))) (e11072 x (s y z) z u))
theorem e11074 [Identities X] (x y z : X) : (K (s (x*y) x) (z*(s (s x y) (T x y)))) = (K y ((s (s x y) x)*(T z x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11069 x y z))) (e11073 y (s x y) x (T z x)))
theorem e11075 [Identities X] (x y z : X) : (K x (T (y*(s (s z x) (T z x))) z)) = (K x ((s (s z x) z)*(T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11074 z x y)) (e2601 z x (y*(s (s z x) (T z x))))))
theorem e11076 [Identities X] (x y z u w : X) : (K x (T (y*(z*(K u x))) w)) = (T (K x (y*z)) w) :=
  (Eq.trans (e2558 x (y*(z*(K u x))) w) (congrArg (fun j : X => (T j w)) (e8546 x y z u)))
theorem e11077 [Identities X] (x y z u w : X) : (K x (T (y*(z*(K u x))) w)) = (K x (T (y*z) w)) :=
  (Eq.symm (Eq.trans (e2558 x (y*z) w) (Eq.symm (e11076 x y z u w))))
theorem e11078 [Identities X] (x y z u w : X) : (K x (T (y*(s z (T u x))) w)) = (K x (T (y*(s z u)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (y*j) w))) (e4521 z u x))) (e11077 x y (s z (T u x)) u w)))
theorem e11079 [Identities X] (x y z : X) : (K x (T (y*(s (s z x) z)) z)) = (K x ((s (s z x) z)*(T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11075 x y z)) (e11078 x y (s z x) z z)))
theorem e11080 [Identities X] (x y : X) : (K (s (1:X) x) (y*x)) = (K (s (1:X) x) (x*y)) :=
  (Eq.trans (e1140 x (y*x)) (Eq.symm (e11014 (1:X) x y)))
theorem e11081 [Identities X] (x y z : X) : (x*(K (s (1:X) y) (z*y))) = (x*(K (s (1:X) y) (y*z))) :=
  (e636 (K (s (1:X) y) (z*y)) (K (s (1:X) y) (y*z)) x (e11080 y z))
theorem e11082 [Identities X] (x y z u : X) : (x*(K (s (1:X) (s y z)) ((s y z)*u))) = (x*(K (s z y) (u*(s y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e11036 y z (u*(s y z))))) (e11081 x (s y z) u)))
theorem e11083 [Identities X] (x y z u : X) : (x*(K (s y z) ((s z y)*u))) = (x*(K (s y z) (u*(s z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e11036 z y ((s z y)*u)))) (e11082 x z y u))
theorem e11084 [Identities X] (x y z u w : X) : (x*(K (s y z) ((s z y)*u))) = (w*(K (s y z) (u*(s z y)))) → x = w :=
  fun h1 => (e18 x (K (s y z) ((s z y)*u)) w (Eq.trans h1 (Eq.symm (e11083 w y z u))))
theorem e11085 [Identities X] (x y z : X) : (T (x*(K y x)) (K y z)) = (x*(K y (T x z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8759 x y x z))) (e10719 x y z))
theorem e11086 [Identities X] (x y z u : X) : (T (x*(K y x)) (K y z)) = (x*u) → (K y (T x z)) = u :=
  fun h1 => (e24 x (K y (T x z)) u (Eq.trans (Eq.symm (e11085 x y z)) h1))
theorem e11087 [Identities X] (x y z u : X) : (K x (T y (K z u))) = (K x y) :=
  (e11086 y x (K z u) (K x y) (e10810 (y*(K x y)) x z u))
theorem e11088 [Identities X] (x y z u : X) : ((K x y)*(K z u)) = ((K z u)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e11087 z u x y))) (e2557 (K x y) z u))
theorem e11089 [Identities X] (x y z u w : X) : ((K x y)*(K (s z (s z u)) w)) = ((K u (T w z))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e2883 z u w))) (e11088 (s z (s z u)) w x y)))
theorem e11090 [Identities X] (x y z : X) : (K (s x (s x y)) (z*(s (s x y) x))) = (K y (T ((s (s x y) x)*z) x)) :=
  (e11084 (K (s x (s x y)) (z*(s (s x y) x))) x (s x y) z (K y (T ((s (s x y) x)*z) x)) (e11089 (s x (s x y)) (z*(s (s x y) x)) x y ((s (s x y) x)*z)))
theorem e11091 [Identities X] (x y z : X) : (K x (T ((s (s y x) y)*z) y)) = (K x (T (z*(s (s y x) y)) y)) :=
  (Eq.trans (Eq.symm (e11090 y x z)) (e2883 y x (z*(s (s y x) y))))
theorem e11092 [Identities X] (x y z : X) : (K x (T ((s (s y x) y)*z) y)) = (K x ((s (s y x) y)*(T z y))) :=
  (Eq.trans (e11091 x y z) (e11079 x z y))
theorem e11093 [Identities X] (x y z : X) : (K (b (s x y) x) (z*(s (s x y) x))) = (K y (T ((s (s x y) x)*(T z x)) x)) :=
  (Eq.trans (Eq.symm (e11063 x (s x y) z)) (e2883 x y ((s (s x y) x)*(T z x))))
theorem e11094 [Identities X] (x y z : X) : (K x (T ((s (s y x) y)*(T z y)) y)) = (K x (z*(s (s y x) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (z*(s (s y x) y)))) (e97 y x))) (e11093 y x z)))
theorem e11095 [Identities X] (x y z : X) : (K x ((s (s y x) y)*(T (T z y) y))) = (K x (z*(s (s y x) y))) :=
  (Eq.trans (Eq.symm (e11092 x y (T z y))) (e11094 x y z))
theorem e11096 [Identities X] (x y z : X) : (K x ((s (s y x) y)*(T (T (T z (s (s y x) y)) y) y))) = (K x (z*(s (z*(s (s y x) y)) z))) :=
  (Eq.trans (e11095 x y (T z (s (s y x) y))) (congrArg (fun j : X => (K x j)) (e1650 z (s (s y x) y))))
theorem e11097 [Identities X] (x y z : X) : (K x ((T (T y z) z)*(s (s z x) z))) = (K x (y*(s (y*(s (s z x) z)) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6458 (s (s z x) z) y z z))) (e11096 x z y))
theorem e11098 [Identities X] (x y z : X) : (K x (T (y*z) z)) = (K x (z*y)) :=
  (Eq.trans (e7725 x y z) (e4754 x y z))
theorem e11099 [Identities X] (x y z : X) : (K x (y*(s z y))) = (K x (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j y))) (e17 z y))) (e11098 x (s z y) y)))
theorem e11100 [Identities X] (x y z : X) : (K x (T (y*(s (s z x) z)) y)) = (K x ((T (T y z) z)*(s (s z x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e11097 x y z))) (e11099 x y (y*(s (s z x) z)))))
theorem e11101 [Identities X] (x y z : X) : (K x ((T (T y z) z)*(s (s z x) z))) = (K x ((s (s z x) z)*y)) :=
  (Eq.trans (Eq.symm (e11100 x y z)) (e4754 x y (s (s z x) z)))
theorem e11102 [Identities X] (x y : X) : (L x (s y x) x) = (L x (b x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (e43 y x))) (e8724 x (s y x))))
theorem e11103 [Identities X] (x y z u : X) : (T (L x y z) (s u x)) = (L (b (b x u) u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e2239 x u))) (e41 x (s u x) y z)))
theorem e11104 [Identities X] (x y : X) : (T (L x (b x y) x) (s y x)) = (b y (x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11103 x (b x y) x y))) (e215 x y y))
theorem e11105 [Identities X] (x y : X) : (T (L x (b x y) x) (s y x)) = (T x y) :=
  (Eq.symm (Eq.trans (e13 x y) (Eq.symm (e11104 x y))))
theorem e11106 [Identities X] (x y z u : X) : (T (L (L x (b x y) x) z u) (s y x)) = (L (T x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e11105 x y))) (e41 (L x (b x y) x) (s y x) z u)))
theorem e11107 [Identities X] (x y z u : X) : (T (L (L x (b x y) x) z u) (s y x)) = (T (L x z u) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11106 x y z u))) (e41 x y z u))
theorem e11108 [Identities X] (x y z u : X) : (T (L (L x (s y x) x) z u) (s y x)) = (T (L x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (L j z u) (s y x))) (Eq.symm (e11102 x y)))) (e11107 x y z u))
theorem e11109 [Identities X] (x y z u : X) : (T (L x y z) (x*(s u x))) = (T (L x y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e11108 x u y z)) (e621 x (s u x) y z)))
theorem e11110 [Identities X] (x y z : X) : (b (x*y) (x*(z*y))) = (T (L z y x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e151 x y z))) (e41 z y y x))
theorem e11111 [Identities X] (x y z : X) : (K x (K y (z*y))) = (K y (K x (x*z))) :=
  (Eq.trans (e3335 x y z) (Eq.symm (e4556 y x z)))
theorem e11112 [Identities X] (x y z u w : X) : (L (K x (K y (y*z))) u w) = (K x (K (z*x) (L y u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e11111 y x z))) (e4872 y x (z*x) u w))
theorem e11113 [Identities X] (x y z u w : X) : (K x (K (y*z) (L y u w))) = (K x (K (z*x) (L y u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11112 x y z u w)) (e4871 x y (y*z) u w)))
theorem e11114 [Identities X] (x y z : X) : (K x (K y (z*x))) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3332 x y z))) (e2620 z x y))
theorem e11115 [Identities X] (x y z : X) : (K x (K (y*x) z)) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11114 x z y)) (e3184 x z (y*x))))
theorem e11116 [Identities X] (x y z u w : X) : (K x (K (y*z) (L y u w))) = (K x (K z (L y u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11113 x y z u w))) (e11115 x z (L y u w)))
theorem e11117 [Identities X] (x y z u : X) : (s (x*((L x y z)*u)) (x*u)) = (L x y z) :=
  (e19 (L x y z) (x*u) (x*((L x y z)*u)) (e625 x y z u))
theorem e11118 [Identities X] (x y z : X) : (s (x*(b (y*x) (y*z))) x) = (L (s z x) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e209 x z y))) (e332 x z x y))
theorem e11119 [Identities X] (x y z u : X) : (K x (T (b (y*z) (y*u)) z)) = (K x (L (s u z) z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11118 z y u))) (e8303 x z (b (y*z) (y*u)))))
theorem e11120 [Identities X] (x y z u w : X) : (K x (K y (L (s z u) u w))) = (K x (K y (b (w*u) (w*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11119 y w u z))) (e10830 x y (b (w*u) (w*z)) u))
theorem e11121 [Identities X] (x y z u w : X) : (K x (K y (L (s z u) u w))) = (K x (K y (s (w*z) (w*u)))) :=
  (Eq.symm (Eq.trans (e10823 x y (w*z) (w*u)) (Eq.symm (e11120 x y z u w))))
theorem e11122 [Identities X] (x y z u w : X) : (K x (K y (s (z*(u*w)) (z*w)))) = (K x (K y (L u w z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (L j w z)))) (e15 u w))) (e11121 x y (u*w) w z)))
theorem e11123 [Identities X] (x y z u w v5 : X) : (K x (K y (L (L z u w) v5 z))) = (K x (K y (L z u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e11117 z u w v5))) (e11122 x y z (L z u w) v5)))
theorem e11124 [Identities X] (x y z u : X) : (K x (K (y*z) (y*(u*z)))) = (K x (K (y*z) (L u z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11122 x (y*z) y u z)) (e3336 x (y*z) (y*(u*z)))))
theorem e11125 [Identities X] (x y z : X) : ((K x (K y z))*(K x (s z y))) = (K x (b y z)) :=
  (e7876 x y z (K x (b y z)) (K x (s z y)) (e3339 x y z))
theorem e11126 [Identities X] (x y z u w : X) : ((K x (K (y*z) (y*((L y u w)*z))))*(K x (L y u w))) = (K x (b (y*z) (y*((L y u w)*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K (y*z) (y*((L y u w)*z))))*(K x j))) (e11117 y u w z))) (e11125 x (y*z) (y*((L y u w)*z))))
theorem e11127 [Identities X] (x y z u w : X) : ((K x (K (y*z) (L (L y u w) z y)))*(K x (L y u w))) = (K x (b (y*z) (y*((L y u w)*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (L y u w)))) (e11124 x y z (L y u w)))) (e11126 x y z u w))
theorem e11128 [Identities X] (x y z u w : X) : (K x (b (y*z) (y*((L y u w)*z)))) = ((K x (K (y*z) (L y u w)))*(K x (L y u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (L y u w)))) (e11123 x (y*z) y u w z))) (e11127 x y z u w)))
theorem e11129 [Identities X] (x y z u w : X) : (K x (b (y*z) (y*((L y u w)*z)))) = ((K x (K z (L y u w)))*(K x (L y u w))) :=
  (Eq.trans (e11128 x y z u w) (congrArg (fun j : X => (j*(K x (L y u w)))) (e11116 x y z u w)))
theorem e11130 [Identities X] (x y z u w : X) : (K x (b (y*z) (y*((L y u w)*z)))) = (K x (T (L y u w) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11129 x y z u w))) (e10997 x z (L y u w)))
theorem e11131 [Identities X] (x y z u w : X) : (K x (T (L (L y z u) w y) w)) = (K x (T (L y z u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11110 y w (L y z u)))) (e11130 x y w z u))
theorem e11132 [Identities X] (x y z u w : X) : (K x (T (L y z u) (y*w))) = (K x (T (L y z u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e622 y z u w))) (e11131 x y z u w))
theorem e11133 [Identities X] (x y z u w : X) : (K x (T (L y z u) (s w y))) = (K x (T (L y z u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11109 y z u w))) (e11132 x y z u (s w y))))
theorem e11134 [Identities X] (x y z u w : X) : (K x (T (L y z u) (s w y))) = (K x (L (s w (s w y)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4065 w y z u))) (e8303 x (s w y) (L y z u))))
theorem e11135 [Identities X] (x y z u w : X) : (K x (L (s y (s y z)) u w)) = (K x (T (L z u w) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11133 x z u w y)) (e11134 x z u w y)))
theorem e11136 [Identities X] (x y z u : X) : (K x (T (L y (s z y) u) z)) = (K x (s (z*u) ((s z y)*u))) :=
  (Eq.trans (Eq.symm (e11135 x z y (s z y) u)) (e10251 x z (s z y) u))
theorem e11137 [Identities X] (x y z u w : X) : (K x (T (L y (s z y) u) w)) = (T (L (K x y) z u) w) :=
  (Eq.trans (e2558 x (L y (s z y) u) w) (congrArg (fun j : X => (T j w)) (e2489 x y z u)))
theorem e11138 [Identities X] (x y z u : X) : (K x (s (y*z) ((s y u)*z))) = (T (L (K x u) y z) y) :=
  (Eq.trans (Eq.symm (e11136 x u y z)) (e11137 x u y z y))
theorem e11139 [Identities X] (x y z u : X) : (T (L (K x y) (s z u) u) (s z u)) = (K x (s z ((s (s z u) y)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j ((s (s z u) y)*u)))) (e17 z u))) (e11138 x (s z u) u y)))
theorem e11140 [Identities X] (x y z u w : X) : (L (K x (T y z)) u w) = (T (L (K x y) u w) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (Eq.symm (e2558 x y z)))) (e41 (K x y) z u w))
theorem e11141 [Identities X] (x y z u w v5 : X) : (T (L (K x y) z u) (K w v5)) = (L (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e11087 x y w v5))) (e11140 x y (K w v5) z u)))
theorem e11142 [Identities X] (x y z u w v5 : X) : (T (L (K x y) z u) (s w v5)) = (T (L (K x y) z u) (b v5 w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s w v5))) (e11141 x y z u w v5))) (e10725 (L (K x y) z u) w v5))
theorem e11143 [Identities X] (x y z : X) : (T (L x (b y z) y) (b y z)) = (b z (y*(x*(b y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(x*(b y z))))) (e3 y z))) (e11110 y (b y z) x)))
theorem e11144 [Identities X] (x y z u : X) : (T (L (K x y) (b z u) z) (s u z)) = (b u (z*((K x y)*(b z u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11142 x y (b z u) z u z))) (e11143 (K x y) z u))
theorem e11145 [Identities X] (x y z u : X) : (T (L (K x y) (s z u) u) (s z u)) = (b z (u*((K x y)*(b u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s z u))) (Eq.symm (e7228 (K x y) z u)))) (e11144 x y u z))
theorem e11146 [Identities X] (x y z u : X) : (K x (s y ((s (s y z) u)*z))) = (b y (z*((K x u)*(b z y)))) :=
  (Eq.trans (Eq.symm (e11139 x u y z)) (e11145 x u y z))
theorem e11147 [Identities X] (x y z : X) : (L x (s (1:X) y) z) = (L x (b y (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e46 y))) (e8389 x (s (1:X) y) y z)))
theorem e11148 [Identities X] (x y z : X) : (L (K x y) (s (1:X) x) z) = (K x y) :=
  (Eq.trans (e11147 (K x y) x z) (e8286 x y z))
theorem e11149 [Identities X] (x y z u : X) : (L (K (s (1:X) (b x (s x y))) z) (b x (s x (s (1:X) (s (1:X) y)))) u) = (K (s (1:X) (b x (s x y))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K (s (1:X) (b x (s x y))) z) j u)) (e848 x y))) (e11148 (s (1:X) (b x (s x y))) z u))
theorem e11150 [Identities X] (x y z u : X) : (L (K (b (s x y) x) z) (b x (s x (s (1:X) (s (1:X) y)))) u) = (K (s (1:X) (b x (s x y))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (s x (s (1:X) (s (1:X) y)))) u)) (e11052 x (s x y) z))) (e11149 x y z u))
theorem e11151 [Identities X] (x y z u : X) : (L (K x y) (b z (s z (s (1:X) (s (1:X) x)))) u) = (K (s (1:X) (b z (s z x))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K j y) (b z (s z (s (1:X) (s (1:X) x)))) u)) (e97 z x))) (e11150 z x y u))
theorem e11152 [Identities X] (x y z u : X) : (L (K x y) (s (1:X) (s (1:X) (b z (s z x)))) u) = (K (s (1:X) (b z (s z x))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x y) j u)) (Eq.symm (e848 z x)))) (e11151 x y z u))
theorem e11153 [Identities X] (x y z : X) : (L x (s (1:X) (s (1:X) y)) z) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e163 y))) (e8389 x y y z))
theorem e11154 [Identities X] (x y z u : X) : (L (K x y) (b z (s z x)) u) = (K (s (1:X) (b z (s z x))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11152 x y z u)) (e11153 (K x y) (b z (s z x)) u)))
theorem e11155 [Identities X] (x y z u : X) : (L (K x y) (b z (s z x)) u) = (K (b (s z x) z) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11154 x y z u))) (e11052 z (s z x) y))
theorem e11156 [Identities X] (x y z u : X) : (L (K x y) (b z (s z x)) u) = (K x y) :=
  (Eq.trans (e11155 x y z u) (congrArg (fun j : X => (K j y)) (e97 z x)))
theorem e11157 [Identities X] (x y z : X) : (b (s x y) (x*((K y z)*(b x (s x y))))) = (T (K y z) (b x (s x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (s x y)))) (e11156 y z x x))) (e11143 (K y z) x (s x y))))
theorem e11158 [Identities X] (x y z : X) : (T x (b y (s y z))) = (T x (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j (s y z)))) (e17 y z))) (e2627 x (s y z) z))
theorem e11159 [Identities X] (x y z : X) : (T x (b y (s y z))) = (T x (s (1:X) z)) :=
  (Eq.symm (Eq.trans (e3199 x z) (Eq.symm (e11158 x y z))))
theorem e11160 [Identities X] (x y z : X) : (b (s x y) (x*((K y z)*(b x (s x y))))) = (T (K y z) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11157 x y z))) (e11159 (K y z) x y))
theorem e11161 [Identities X] (x y z : X) : (b (s x y) (x*((K y z)*(b x (s x y))))) = (K y z) :=
  (Eq.trans (Eq.symm (Eq.symm (e11160 x y z))) (e1286 y z))
theorem e11162 [Identities X] (x y z : X) : (K x (s (s y x) ((s (s (s y x) y) z)*y))) = (K x z) :=
  (Eq.trans (Eq.symm (Eq.symm (e11146 x (s y x) y z))) (e11161 y x z))
theorem e11163 [Identities X] (x y z : X) : (K x (s (s y x) z)) = (K x (s y (z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e87 y x z))) (e3479 x (s (s y x) z) z)))
theorem e11164 [Identities X] (x y z : X) : (K x (s y (((s (s (s y x) y) z)*y)*x))) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11162 x y z)) (e11163 x y ((s (s (s y x) y) z)*y))))
theorem e11165 [Identities X] (x y z : X) : (K x (s y ((z*y)*x))) = (K x (s (1:X) (z*x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4042 x y z y))) (e3179 x y (z*x)))
theorem e11166 [Identities X] (x y z : X) : (K x (s (1:X) ((s (s (s y x) y) z)*x))) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11164 x y z)) (e11165 x y (s (s (s y x) y) z))))
theorem e11167 [Identities X] (x y z : X) : (K x (s (1:X) ((s y z)*x))) = (K x (s z (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s z (j*x)))) (e17 y z))) (e11165 x z (s y z))))
theorem e11168 [Identities X] (x y z : X) : (K x (s y ((s (s z x) z)*x))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11166 x z y)) (e11167 x (s (s z x) z) y)))
theorem e11169 [Identities X] (x y z : X) : (K x (s y (x*(s (s z x) z)))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11168 x y z)) (e4022 x y (s (s z x) z))))
theorem e11170 [Identities X] (x y z : X) : (L (K x (s y x)) y (s (s z x) z)) = (K x (y*(s (s z x) z))) :=
  (Eq.trans (e10253 x y x (s (s z x) z)) (e11169 x (y*(s (s z x) z)) z))
theorem e11171 [Identities X] (x y z : X) : ((K x (K y z))*(K x (s (s y z) y))) = (K x (b y (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (s y z) y)))) (e3351 x y z))) (e11125 x y (s y z)))
theorem e11172 [Identities X] (x y z : X) : (K x (K y (b z y))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e165 y z))) (e3351 x y (b z y))))
theorem e11173 [Identities X] (x y z : X) : ((K x (K y z))*(K x (b y (b z y)))) = (K x (s (b z y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (b y (b z y))))) (e11172 x y z))) (e3339 x y (b z y)))
theorem e11174 [Identities X] (x y z : X) : (K x (b y (s y z))) = (K x (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e97 y z))) (e2484 x (s y z) y)))
theorem e11175 [Identities X] (x y z u : X) : (K x (b y (s y z))) = (K x (s (b z u) u)) :=
  (Eq.symm (Eq.trans (e8688 x z u) (Eq.symm (e11174 x y z))))
theorem e11176 [Identities X] (x y z u : X) : (K x (b y (s y z))) = ((K x (K u z))*(K x (b u (b z u)))) :=
  (Eq.trans (e11175 x y z u) (Eq.symm (e11173 x u z)))
theorem e11177 [Identities X] (x y z : X) : (K x (s (s y z) y)) = (K x (b y (b z y))) :=
  (Eq.symm (e2 (K x (K y z)) (K x (s (s y z) y)) (K x (b y (s y z))) (K x (b y (b z y))) (e11171 x y z) (Eq.symm (e11176 x y z y))))
theorem e11178 [Identities X] (x y z : X) : (K x (T (b y (1:X)) z)) = (K x (s z (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b j (1:X)) z))) (e9 z y))) (e10122 x z (z*y)))
theorem e11179 [Identities X] (x y z : X) : (K x (s y (y*z))) = (K x (b y (b z y))) :=
  (Eq.trans (Eq.symm (e11178 x z y)) (e2961 x z y))
theorem e11180 [Identities X] (x y z : X) : (K x (s (s y z) y)) = (K x (s y (y*z))) :=
  (Eq.symm (Eq.trans (e11179 x y z) (Eq.symm (e11177 x y z))))
theorem e11181 [Identities X] (x y z u : X) : ((K x y)*(a y z (K x u))) = (L (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e9066 y z x u)))) (e3667 x y u z))
theorem e11182 [Identities X] (x y z u w : X) : ((K x y)*(a y z (K x (s u (u*w))))) = (L (K x y) z (s (s u w) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a y z j))) (e11180 x u w))) (e11181 x y z (s (s u w) u)))
theorem e11183 [Identities X] (x y z u w : X) : (L (K x y) z (s (s u w) u)) = (L (K x y) z (s u (u*w))) :=
  (Eq.trans (Eq.symm (e11182 x y z u w)) (e11181 x y z (s u (u*w))))
theorem e11184 [Identities X] (x y z : X) : (L (K x (s y x)) y (s z (z*x))) = (K x (y*(s (s z x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11170 x y z)) (e11183 x (s y x) y z x)))
theorem e11185 [Identities X] (x y z : X) : (L (s x y) z (s x y)) = (L (s x y) z (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s x y) z j)) (e43 x y))) (e6320 (s x y) z y)))
theorem e11186 [Identities X] (x y z u : X) : (T (L (s x y) z (b y x)) y) = (L (b y x) z (T (b y x) u)) :=
  (Eq.trans (e331 x y z (b y x)) (Eq.symm (e6320 (b y x) z u)))
theorem e11187 [Identities X] (x y z u : X) : (T (L (s x y) z (s x y)) y) = (L (b y x) z (T (b y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (Eq.symm (e11185 x y z)))) (e11186 x y z u))
theorem e11188 [Identities X] (x y z u : X) : (L (b x y) z (T (b x y) u)) = (L (b x y) z (s y x)) :=
  (Eq.trans (Eq.symm (e11187 y x z u)) (e331 y x z (s y x)))
theorem e11189 [Identities X] (x y z : X) : (L (b x y) z (s y x)) = (L (b x y) z (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x y) z j)) (e14 (b x y)))) (e11188 x y z (b x y))))
theorem e11190 [Identities X] (x y z u : X) : (K (T x (K y z)) u) = (K x u) :=
  (Eq.trans (e2562 x (K y z) u) (e11087 x u y z))
theorem e11191 [Identities X] (x y z : X) : (K (s (1:X) (T (T x (x*y)) y)) z) = (K (s (1:X) (L x y x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) (T j y)) z)) (e619 x y))) (e11038 (L x y x) y z))
theorem e11192 [Identities X] (x y z : X) : (K (s (1:X) (T (T x y) (y*x))) z) = (K (s (1:X) (L x y x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) j) z)) (e4259 x y y))) (e11191 x y z))
theorem e11193 [Identities X] (x y z : X) : (K (s (1:X) (T x y)) z) = (K (s (1:X) x) (T z y)) :=
  (Eq.symm (e2 y (K (s (1:X) (T x y)) z) ((K (s (1:X) x) z)*y) (K (s (1:X) x) (T z y)) (e2529 y x z) (e2557 y (s (1:X) x) z)))
theorem e11194 [Identities X] (x y z : X) : (K (s (1:X) (T x y)) (T z (y*x))) = (K (s (1:X) (L x y x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11192 x y z)) (e11193 (T x y) (y*x) z)))
theorem e11195 [Identities X] (x y z : X) : (K (s (1:X) x) (T (T y (z*x)) z)) = (K (s (1:X) (L x z x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11194 x z y)) (e11193 x z (T y (z*x)))))
theorem e11196 [Identities X] (x y z : X) : (K (s (1:X) x) (T (T y z) (z*x))) = (K (s (1:X) (L x z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) x) j)) (e63 y (z*x) z))) (e11195 x y z))
theorem e11197 [Identities X] (x y z : X) : (K (s (1:X) x) (T y (z*x))) = (K (s (1:X) x) (T y z)) :=
  (Eq.symm (Eq.trans (e2558 (s (1:X) x) y z) (Eq.symm (e11044 x y z))))
theorem e11198 [Identities X] (x y z : X) : (K (s (1:X) (L x y x)) z) = (K (s (1:X) x) (T (T z y) y)) :=
  (Eq.trans (Eq.symm (e11196 x z y)) (e11197 x (T z y) y))
theorem e11199 [Identities X] (x y z : X) : (K (s (1:X) (L x y x)) z) = (K (s (1:X) x) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e11198 x y z))) (e3181 (s (1:X) x) z y))
theorem e11200 [Identities X] (x y z u w : X) : (K (T (s (1:X) x) (K y z)) u) = (K (s (1:X) (L x w x)) u) :=
  (Eq.symm (Eq.trans (e11199 x w u) (Eq.symm (e11190 (s (1:X) x) y z u))))
theorem e11201 [Identities X] (x y z u w v5 : X) : (K (T (s (1:X) (b x y)) (K z u)) w) = (K (s (1:X) (L (b x y) v5 (s y x))) w) :=
  (Eq.trans (e11200 (b x y) z u w v5) (congrArg (fun j : X => (K (s (1:X) j) w)) (Eq.symm (e11189 x y v5))))
theorem e11202 [Identities X] (x y z u w : X) : (K (s (1:X) (L (b x y) z u)) w) = (L (K (b y x) w) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e11052 x y w))) (e3061 (b x y) w z u)))
theorem e11203 [Identities X] (x y z u w v5 : X) : (L (K (b x y) z) u (s x y)) = (K (T (s (1:X) (b y x)) (K w v5)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e11201 y x w v5 z u))) (e11202 y x u (s x y) z)))
theorem e11204 [Identities X] (x y z u w v5 : X) : (L (K x y) z (s u (u*x))) = (K (T (s (1:X) (b (u*x) u)) (K w v5)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K j y) z (s u (u*x)))) (e9 u x))) (e11203 u (u*x) y z w v5))
theorem e11205 [Identities X] (x y z u : X) : (L (K x y) z (s u (u*x))) = (K (s (1:X) (b (u*x) u)) y) :=
  (Eq.trans (e11204 x y z u (b (u*x) u) (1:X)) (congrArg (fun j : X => (K j y)) (e1287 (b (u*x) u) (1:X))))
theorem e11206 [Identities X] (x y z u : X) : (L (K x y) z (s u (u*x))) = (K (b u (u*x)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11205 x y z u))) (e11052 (u*x) u y))
theorem e11207 [Identities X] (x y z u : X) : (L (K x y) z (s u (u*x))) = (K x y) :=
  (Eq.trans (e11206 x y z u) (congrArg (fun j : X => (K j y)) (e9 u x)))
theorem e11208 [Identities X] (x y z : X) : (K x (y*(s (s z x) z))) = (K x (s y x)) :=
  (Eq.trans (Eq.symm (e11184 x y z)) (e11207 x (s y x) y z))
theorem e11209 [Identities X] (x y z : X) : (K x (s (T (T y z) z) x)) = (K x ((s (s z x) z)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11101 x y z)) (e11208 x (T (T y z) z) z)))
theorem e11210 [Identities X] (x y z : X) : (K x (T (s (T y z) x) z)) = (K x ((s (s z x) z)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11209 x y z)) (e11011 x (T y z) z)))
theorem e11211 [Identities X] (x y z u : X) : (K (x*(K y x)) (T (s z (x*(K y x))) u)) = (K x (T (s (T z u) (x*(K y x))) y)) :=
  (Eq.trans (Eq.symm (e11011 (x*(K y x)) z u)) (e2969 x y (s (T z u) (x*(K y x)))))
theorem e11212 [Identities X] (x y z u : X) : (K x (T (s y (T x z)) u)) = (K x (T (s y x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j u))) (e4521 y x z))) (e9239 x (s y (T x z)) z u)))
theorem e11213 [Identities X] (x y z u : X) : (K (x*(K y x)) (T (s z (x*(K y x))) u)) = (K (x*(K y x)) (T (s z x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(K y x)) (T (s z j) u))) (e2592 x y))) (e11212 (x*(K y x)) z y u)))
theorem e11214 [Identities X] (x y z u : X) : (K (x*(K y x)) (T (s z (x*(K y x))) u)) = (K x (T (T (s z x) u) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11213 x y z u))) (e2969 x y (T (s z x) u)))
theorem e11215 [Identities X] (x y z u : X) : (K x (T (s (T y z) (x*(K u x))) u)) = (K x (T (T (s y x) z) u)) :=
  (Eq.trans (Eq.symm (e11211 x u y z)) (e11214 x u y z))
theorem e11216 [Identities X] (x y z u w : X) : (K (x*(K y z)) (s u (w*(K y x)))) = (K (x*(K y z)) (s u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(K y z)) (s u (w*j)))) (e6026 y x z))) (e4021 (x*(K y z)) u w y))
theorem e11217 [Identities X] (x y z u : X) : (K (x*(K y x)) (s z (u*(K y x)))) = (K x (T (s z u) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11216 x y x z u))) (e2969 x y (s z u)))
theorem e11218 [Identities X] (x y z u : X) : (K x (T (s y (z*(K u x))) u)) = (K x (T (s y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11217 x u y z)) (e2969 x u (s y (z*(K u x))))))
theorem e11219 [Identities X] (x y z u : X) : (K x (T (s (T y z) x) u)) = (K x (T (T (s y x) z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11215 x y z u)) (e11218 x (T y z) x u)))
theorem e11220 [Identities X] (x y z : X) : (K x (T (T (s y x) z) z)) = (K x ((s (s z x) z)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11210 x y z)) (e11219 x y z z)))
theorem e11221 [Identities X] (x y z : X) : (K x ((s (s y x) y)*z)) = (K x (s z x)) :=
  (Eq.trans (Eq.symm (e11220 x z y)) (e3181 x (s z x) y))
theorem e11222 [Identities X] (x y : X) : (T x y) = ((R (s (1:X) y) y x)*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*y))) (e5465 x y))) (e17 (T x y) (x*y))))
theorem e11223 [Identities X] (x y : X) : ((s x y)*(x*(s y x))) = (T x (s y x)) :=
  (Eq.symm (Eq.trans (e11222 x (s y x)) (congrArg (fun j : X => (j*(x*(s y x)))) (e763 y x))))
theorem e11224 [Identities X] (x y : X) : ((s (s x y) x)*((b y x)*y)) = (T (s x y) (s x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (s x y) x)*j)) (e2247 x y))) (e11223 (s x y) x))
theorem e11225 [Identities X] (x y : X) : ((s (s x y) x)*((b y x)*y)) = (b (b (s x y) x) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e11224 x y))) (e2239 (s x y) x))
theorem e11226 [Identities X] (x y : X) : ((s (s x y) x)*((b y x)*y)) = (b y x) :=
  (Eq.trans (e11225 x y) (congrArg (fun j : X => (b j x)) (e97 x y)))
theorem e11227 [Identities X] (x y : X) : ((s (s x (s x y)) x)*(y*(s x y))) = (b (s x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (s x (s x y)) x)*(j*(s x y)))) (e97 x y))) (e11226 x (s x y)))
theorem e11228 [Identities X] (x y : X) : ((s (s x (s x y)) x)*(y*(s x y))) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e11227 x y))) (e97 x y))
theorem e11229 [Identities X] (x y : X) : (s (s x (s x y)) x) = (s y (y*(s x y))) :=
  (Eq.symm (e19 (s (s x (s x y)) x) (y*(s x y)) y (e11228 x y)))
theorem e11230 [Identities X] (x y z : X) : ((s x y)*(K (s y z) z)) = (s x (z*(s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*(K (s y z) z))) (e17 y z))) (e6913 x (s y z) z))
theorem e11231 [Identities X] (x y z u : X) : (K (s x y) ((s z (y*(s x y)))*u)) = (K (s x y) ((s z x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x y) (j*u))) (e11230 z x y))) (e11072 (s x y) (s z x) y u))
theorem e11232 [Identities X] (x y z : X) : (K (s x y) ((s (s x (s x y)) x)*z)) = (K (s x y) ((s y x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x y) (j*z))) (Eq.symm (e11229 x y)))) (e11231 x y y z))
theorem e11233 [Identities X] (x y z : X) : (K (s x y) (s z (s x y))) = (K (s x y) ((s y x)*z)) :=
  (Eq.trans (Eq.symm (e11221 (s x y) x z)) (e11232 x y z))
theorem e11234 [Identities X] (x y z : X) : (K x (K y (s x z))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3349 x z y)) (e3184 x (s x z) y)))
theorem e11235 [Identities X] (x y z : X) : ((K x (K y (s x z)))*(K (s x z) y)) = (K (b z x) y) :=
  (Eq.trans (e4000 x y (s x z)) (e2519 x z y))
theorem e11236 [Identities X] (x y z : X) : ((K x (K y z))*(K (s x z) y)) = (K (b z x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s x z) y))) (e11234 x y z))) (e11235 x y z))
theorem e11237 [Identities X] (x y z : X) : ((K x (K y z))*(K (s y x) z)) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s y x) z))) (e2590 y z x))) (e11236 y z x))
theorem e11238 [Identities X] (x y z : X) : ((K x (K y (s z (s y x))))*(K (s y x) (b (s y x) z))) = (K (b x y) (s z (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (s z (s y x))))*j)) (e3189 (s y x) z))) (e11237 x y (s z (s y x))))
theorem e11239 [Identities X] (x y z : X) : ((K x (K y (z*x)))*(K (s y x) (b (s y x) z))) = (K (b x y) (s z (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s y x) (b (s y x) z)))) (e10857 x y z x))) (e11238 x y z))
theorem e11240 [Identities X] (x y z : X) : ((K x (K y z))*(K (s z x) (b (s z x) y))) = (K (b x z) (s y (s z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s z x) (b (s z x) y)))) (e11114 x z y))) (e11239 x z y))
theorem e11241 [Identities X] (x y z : X) : ((K x (K y z))*(K (s z x) (s y (s z x)))) = (K (b x z) (s y (s z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (Eq.symm (e3189 (s z x) y)))) (e11240 x y z))
theorem e11242 [Identities X] (x y z : X) : ((K x (K y z))*(K (s z x) ((s x z)*y))) = (K (b x z) (s y (s z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (e11233 z x y))) (e11241 x y z))
theorem e11243 [Identities X] (x y z : X) : ((K x (K y (z*(s x y))))*(K (s y x) ((s x y)*z))) = (K (b x y) (z*(s x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11083 (K x (K y (z*(s x y)))) y x z))) (e11237 x y (z*(s x y))))
theorem e11244 [Identities X] (x y z : X) : ((K x (K y (s z y)))*(K (s y x) ((s x y)*z))) = (K (b x y) (z*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s y x) ((s x y)*z)))) (e10860 x y z y))) (e11243 x y z))
theorem e11245 [Identities X] (x y z : X) : ((K x (K y z))*(K (s y x) ((s x y)*z))) = (K (b x y) (z*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s y x) ((s x y)*z)))) (e3336 x y z))) (e11244 x y z))
theorem e11246 [Identities X] (x y z : X) : ((K x (K y z))*(K (s z x) ((s x z)*y))) = (K (b x z) (y*(s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s z x) ((s x z)*y)))) (e3184 x z y))) (e11245 x z y))
theorem e11247 [Identities X] (x y z : X) : (K (b x y) (s z (s y x))) = (K (b x y) (z*(s x y))) :=
  (Eq.trans (Eq.symm (e11242 x z y)) (e11246 x z y))
theorem e11248 [Identities X] (x y z : X) : (K (b x y) (s z (s y x))) = (K (b x y) (s z (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) j)) (e8150 z y x))) (e2745 (b x y) (s z (s y x)) x)))
theorem e11249 [Identities X] (x y z : X) : (x*(K (b y z) (s x (s z y)))) = ((b y z)*(s x (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e11248 y z x)))) (e3194 x (b y z)))
theorem e11250 [Identities X] (x y z : X) : (x*(K (b y z) (x*(s y z)))) = ((b y z)*(s x (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e11247 y z x))) (e11249 x y z))
theorem e11251 [Identities X] (x y z : X) : (K (b x y) (z*(s x y))) = (K (b x y) (z*(b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) j)) (e2803 z y x))) (e6877 x y (z*(b y x)) y))
theorem e11252 [Identities X] (x y z : X) : ((s (1:X) (b x y))*(s z (s (1:X) (b x y)))) = (z*(K (b y x) (z*(b x y)))) :=
  (Eq.trans (e3206 (b x y) z) (congrArg (fun j : X => (z*j)) (e2504 x y (z*(b x y)))))
theorem e11253 [Identities X] (x y z : X) : ((s (1:X) (b x y))*(s z (s (1:X) (b x y)))) = (z*(K (b y x) (z*(s y x)))) :=
  (Eq.trans (e11252 x y z) (congrArg (fun j : X => (z*j)) (Eq.symm (e11251 y x z))))
theorem e11254 [Identities X] (x y z : X) : ((s (1:X) (b x y))*(s z (s (1:X) (b x y)))) = ((b y x)*(s z (b y x))) :=
  (Eq.trans (e11253 x y z) (e11250 z y x))
theorem e11255 [Identities X] (x y z u : X) : (K x (T y (T z u))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2581 y z u))) (e11087 x (T y z) z u))
theorem e11256 [Identities X] (x y z u : X) : (K (b x y) (T z (T y u))) = (K (s y x) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e11255 (b x y) z y u))) (e2882 x y z))
theorem e11257 [Identities X] (x y z : X) : (K x (T (s y z) (b y z))) = (K x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3237 y z)))) (e2432 x (s y z)))
theorem e11258 [Identities X] (x y z : X) : (K ((b (b x y) (1:X))*z) (s x y)) = (K (z*(b (b x y) (1:X))) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10386 (b x y) z (s x y))) (e11257 ((b (b x y) (1:X))*z) x y)))
theorem e11259 [Identities X] (x y z u : X) : (K (x*(b (b y z) (1:X))) (T (b (b y z) (1:X)) u)) = (K ((b (b y z) (1:X))*x) (T (b z y) u)) :=
  (Eq.trans (e7464 x (b (b y z) (1:X)) u) (e11005 ((b (b y z) (1:X))*x) y z u))
theorem e11260 [Identities X] (x y z u : X) : (K ((b (b x y) (1:X))*z) (T (b y x) u)) = (K (z*(b (b x y) (1:X))) (T (b y x) u)) :=
  (Eq.trans (Eq.symm (e11259 z x y u)) (e11005 (z*(b (b x y) (1:X))) x y u))
theorem e11261 [Identities X] (x y z : X) : (K ((b x (1:X))*y) (T (b x (1:X)) z)) = (K (b x y) (T (b x (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9526 (b x y) (b x (1:X)) z y)) (e3705 x y (T (b x (1:X)) z))))
theorem e11262 [Identities X] (x y z u : X) : (K ((b (b x y) (1:X))*z) (T (b (b x y) (1:X)) u)) = (K (b (b x y) z) (T (b y x) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11261 (b x y) z u))) (e11005 (b (b x y) z) x y u))
theorem e11263 [Identities X] (x y z u : X) : (K ((b (b x y) (1:X))*z) (T (b y x) u)) = (K (b (b x y) z) (T (b y x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11262 x y z u)) (e11005 ((b (b x y) (1:X))*z) x y u)))
theorem e11264 [Identities X] (x y z u : X) : (K (x*(b (b y z) (1:X))) (T (b z y) u)) = (K (b (b y z) x) (T (b z y) u)) :=
  (Eq.trans (Eq.symm (e11260 y z x u)) (e11263 y z x u))
theorem e11265 [Identities X] (x y z : X) : (K (x*(b (b y z) (1:X))) (T (b z y) z)) = (K (b (b y z) x) (s y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11264 x y z z))) (e3182 (b (b y z) x) z y))
theorem e11266 [Identities X] (x y z : X) : (K (x*(b (b y z) (1:X))) (s y z)) = (K (b (b y z) x) (s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11265 x y z)) (e3182 (x*(b (b y z) (1:X))) z y)))
theorem e11267 [Identities X] (x y z : X) : (K ((b (b x y) (1:X))*z) (s x y)) = (K (b (b x y) z) (s x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11258 x y z))) (e11266 z x y))
theorem e11268 [Identities X] (x y z u : X) : ((K (x*y) (T x z))*(K x (T y (T z u)))) = (a x y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (T y (T z u))))) (e11255 (x*y) x z u))) (e10423 x y (T z u)))
theorem e11269 [Identities X] (x y z u : X) : ((K ((b (b x y) (1:X))*z) (s x y))*(K (b (b x y) (1:X)) (T z (T x u)))) = (a (b (b x y) (1:X)) z (b (b x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (b x y) (1:X)) (T z (T x u))))) (e10122 ((b (b x y) (1:X))*z) x y))) (e11268 (b (b x y) (1:X)) z x u))
theorem e11270 [Identities X] (x y z u : X) : ((K (b (b x y) z) (s x y))*(K (b (b x y) (1:X)) (T z (T x u)))) = (a (b (b x y) (1:X)) z (b (b x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (b x y) (1:X)) (T z (T x u))))) (e11267 x y z))) (e11269 x y z u))
theorem e11271 [Identities X] (x y z u : X) : ((K (b (b x y) z) (s x y))*(K (b y x) (T z (T x u)))) = (a (b (b x y) (1:X)) z (b (b x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b (b x y) z) (s x y))*j)) (e2504 x y (T z (T x u))))) (e11270 x y z u))
theorem e11272 [Identities X] (x y z : X) : ((K (b (b x y) z) (s x y))*(K (s x y) z)) = (a (b (b x y) (1:X)) z (b (b x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b (b x y) z) (s x y))*j)) (e11256 y x z (1:X)))) (e11271 x y z (1:X)))
theorem e11273 [Identities X] (x y z : X) : (a x y (s (1:X) z)) = (a x y (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e801 z))) (e9391 x y z (b z (1:X))))
theorem e11274 [Identities X] (x y z : X) : ((s (R (b x y) z (b x y)) (b x y))*(s y x)) = (R ((b x y)*(K x (b x y))) z (b x y)) :=
  (Eq.trans (e9625 (R (b x y) z (b x y)) x y) (Eq.symm (e6675 (b x y) x z)))
theorem e11275 [Identities X] (x y z : X) : ((b (b x y) (R (b x y) z (b x y)))*(s y x)) = (R ((b x y)*(K x (b x y))) z (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (e4785 (b x y) z (b x y)))) (e11274 x y z))
theorem e11276 [Identities X] (x y z : X) : ((b (b x y) (R (b x y) z (b x y)))*(s y x)) = (R (s y x) z (b x y)) :=
  (Eq.trans (e11275 x y z) (congrArg (fun j : X => (R j z (b x y))) (e2717 x y)))
theorem e11277 [Identities X] (x y z : X) : ((a (b x y) z (b x y))*(s y x)) = (R (s y x) z (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (e5334 (b x y) z))) (e11276 x y z))
theorem e11278 [Identities X] (x y z u : X) : (s (((a x y x)*(s z u))*u) z) = (a x y x) :=
  (Eq.trans (e7420 (a x y x) z u) (e6368 x y (s z u) u))
theorem e11279 [Identities X] (x y z : X) : (R (T (s x y) (K y x)) z (s x y)) = ((a (s x y) z (s x y))*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (s x y) z (s x y))*j)) (e8099 x y))) (e7559 (s x y) z (K y x))))
theorem e11280 [Identities X] (x y z : X) : (R (s x y) z (s x y)) = (R (s x y) z (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s x y) z j)) (e43 x y))) (e10435 (s x y) z y)))
theorem e11281 [Identities X] (x y z : X) : (R (T (s x y) (K y x)) z (s x y)) = (R (s x y) z (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z (s x y))) (Eq.symm (e8099 x y)))) (e11280 x y z))
theorem e11282 [Identities X] (x y z : X) : (R (T (s x y) (K y x)) z (s x y)) = ((a (b y x) z (b y x))*(s x y)) :=
  (Eq.trans (e11281 x y z) (Eq.symm (e11277 y x z)))
theorem e11283 [Identities X] (x y z : X) : (a (s x y) z (s x y)) = (a (b y x) z (b y x)) :=
  (Eq.symm (e16 (a (s x y) z (s x y)) (s x y) (R (T (s x y) (K y x)) z (s x y)) (a (b y x) z (b y x)) (Eq.symm (e11279 x y z)) (Eq.symm (e11282 x y z))))
theorem e11284 [Identities X] (x y z u w : X) : (s (((a (b x y) z (b x y))*(s u w))*w) u) = (a (s y x) z (s y x)) :=
  (Eq.symm (Eq.trans (e11283 y x z) (Eq.symm (e11278 (b x y) z u w))))
theorem e11285 [Identities X] (x y z : X) : (s ((R (s x y) z (b y x))*y) x) = (a (s x y) z (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*y) x)) (e11277 y x z))) (e11284 y x z x y))
theorem e11286 [Identities X] (x y z : X) : (s (x*(R (b x y) z (b x y))) y) = (a (s y x) z (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e546 y x z (b x y)))) (e11285 y x z))
theorem e11287 [Identities X] (x y z : X) : (s (x*(R (b x y) z (b x y))) y) = (a (b x y) z (b x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11286 x y z))) (e11283 y x z))
theorem e11288 [Identities X] (x y z u : X) : (R (T (x*(K y x)) y) z (x*(K y x))) = (R x z (T (x*(K y x)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z (T (x*(K y x)) u))) (e2592 x y))) (e4268 (x*(K y x)) y z u)))
theorem e11289 [Identities X] (x y z u : X) : (R x y (T (x*(K z x)) u)) = (R x y (x*(K z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (x*(K z x)))) (e2592 x z))) (e11288 x z y u)))
theorem e11290 [Identities X] (x y z : X) : (R x y (x*(K z x))) = (R x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e2592 x z))) (e11289 x y z z)))
theorem e11291 [Identities X] (x y z : X) : (R (b x y) z (s y x)) = (R (b x y) z (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (b x y) z j)) (e2717 x y))) (e11290 (b x y) z x))
theorem e11292 [Identities X] (x y : X) : (s (b x (T (x*y) y)) y) = (K (x*y) y) :=
  (Eq.symm (Eq.trans (e3132 (x*y) y) (congrArg (fun j : X => (s j y)) (e3803 x y))))
theorem e11293 (x y z : X) : (R (s x (s y (z*y))) (R (s (1:X) z) z y) (z*y)) = (s (x*(z*y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s x (s y (z*y))) j (z*y))) (Eq.symm (e293 z y)))) (e179 x y (z*y)))
theorem e11294 [Identities X] (x y z : X) : (R (K (x*(s y (z*y))) (s y (z*y))) (R (s (1:X) z) z y) (z*y)) = (s ((b x (T (x*(s y (z*y))) (s y (z*y))))*(z*y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (R (s (1:X) z) z y) (z*y))) (e11292 x (s y (z*y))))) (e11293 (b x (T (x*(s y (z*y))) (s y (z*y)))) y z))
theorem e11295 [Identities X] (x y z u : X) : (R (K x (s y (z*y))) (s y (z*y)) u) = (K x (b z (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5245 x (s y (z*y)) u))) (e3177 x y z))
theorem e11296 [Identities X] (x y z u : X) : (R (K x (s y (z*y))) (R (s (1:X) z) z y) u) = (K x (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x (s y (z*y))) j u)) (Eq.symm (e293 z y)))) (e11295 x y z u))
theorem e11297 [Identities X] (x y z : X) : (s ((b x (T (x*(s y (z*y))) (s y (z*y))))*(z*y)) y) = (K (x*(s y (z*y))) (b z (1:X))) :=
  (Eq.trans (Eq.symm (e11294 x y z)) (e11296 (x*(s y (z*y))) y z (z*y)))
theorem e11298 [Identities X] (x y z u : X) : (s (x*(y*(T (b y (b x z)) u))) z) = (K (b (s (x*y) z) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e357 x y z u))) (e2938 (x*y) z u))
theorem e11299 [Identities X] (x y z u : X) : (s ((b x (T (x*(s y z)) u))*z) y) = (K (b (s ((b x (1:X))*z) y) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e1237 x z y u))) (e11298 (b x (1:X)) z y u))
theorem e11300 [Identities X] (x y z : X) : (K (b (s ((b x (1:X))*(y*z)) z) (1:X)) (s z (y*z))) = (K (x*(s z (y*z))) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11297 x z y)) (e11299 x z (y*z) (s z (y*z)))))
theorem e11301 [Identities X] (x y z : X) : (R (K x (s y z)) (s y z) z) = (s ((s (x*(s y z)) x)*z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s y z) z)) (Eq.symm (e3132 x (s y z))))) (e179 (s (x*(s y z)) x) y z))
theorem e11302 [Identities X] (x y z : X) : (R (K (b x (s y z)) (s y z)) (s y z) z) = (s ((x*(T (b x (s y z)) (s y z)))*z) y) :=
  (Eq.trans (e11301 (b x (s y z)) y z) (congrArg (fun j : X => (s (j*z) y)) (e1049 x (s y z))))
theorem e11303 [Identities X] (x y z u : X) : (R (K x (s y z)) (s y z) u) = (K x (b (s z y) (1:X))) :=
  (Eq.symm (Eq.trans (e2834 x z y) (Eq.symm (e5245 x (s y z) u))))
theorem e11304 [Identities X] (x y z : X) : (s ((x*(T (b x (s y z)) (s y z)))*z) y) = (K (b x (s y z)) (b (s z y) (1:X))) :=
  (Eq.trans (Eq.symm (e11302 x y z)) (e11303 (b x (s y z)) y z z))
theorem e11305 [Identities X] (x y z : X) : (s (x*(y*(T (b y (b x z)) (s z y)))) z) = (K (b x (s z y)) (b (s y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e532 x z y (s z y)))) (e11304 x z y))
theorem e11306 [Identities X] (x y z : X) : (K (b (s (x*y) z) (1:X)) (s z y)) = (K (b x (s z y)) (b (s y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11305 x y z)) (e11298 x y z (s z y))))
theorem e11307 [Identities X] (x y z : X) : (K (b (b x (1:X)) (s y (z*y))) (b (s (z*y) y) (1:X))) = (K (x*(s y (z*y))) (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11300 x z y)) (e11306 (b x (1:X)) (z*y) y)))
theorem e11308 [Identities X] (x y z : X) : (K (b (b x (1:X)) (s y (z*y))) (b z (1:X))) = (K (x*(s y (z*y))) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b x (1:X)) (s y (z*y))) (b j (1:X)))) (e15 z y))) (e11307 x y z))
theorem e11309 [Identities X] (x y : X) : ((K (x*y) (b x (1:X)))*(b (x*y) y)) = (s y (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (x*y) y))) (e3177 (x*y) y x))) (e8110 (x*y) y))
theorem e11310 [Identities X] (x y z : X) : (K (b x (s y (z*y))) (b z (1:X))) = (K (b x (b (z*y) y)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) (b z (1:X)))) (e11309 z y))) (e6408 x (z*y) (b z (1:X)) (b (z*y) y)))
theorem e11311 [Identities X] (x y z : X) : (K (b (b x (1:X)) (b (y*z) z)) (b y (1:X))) = (K (x*(s z (y*z))) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11308 x z y)) (e11310 (b x (1:X)) z y)))
theorem e11312 [Identities X] (x y z u : X) : (K (x*(s y (T z u))) u) = (K (x*(s y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) u)) (e5349 y z u))) (e3373 x (s y z) u z))
theorem e11313 [Identities X] (x y z : X) : (K (x*(s y (z*y))) (b z (1:X))) = (K (x*(b (z*y) y)) (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) (b z (1:X)))) (e5920 y z))) (e11312 x y (z*y) (b z (1:X)))))
theorem e11314 [Identities X] (x y z : X) : (K (b (b x (1:X)) (b (y*z) z)) (b y (1:X))) = (K (x*(b (y*z) z)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11311 x y z))) (e11313 x z y))
theorem e11315 [Identities X] (x y z : X) : (K (s (x*y) z) x) = (K (b (s z y) x) x) :=
  (Eq.trans (e9533 x y z) (e9481 y x z))
theorem e11316 [Identities X] (x y z u : X) : (K (b ((b x (1:X))*(x*y)) z) u) = (K (b (L y x (b x (1:X))) z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) u)) (e2066 x y))) (e8668 x (x*y) z u)))
theorem e11317 [Identities X] (x y z : X) : (K (b ((b x (1:X))*(y*x)) z) x) = (K (b (L y x (b x (1:X))) z) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e3497 (b x (1:X)) y x z))) (e11316 x y z x))
theorem e11318 [Identities X] (x y z : X) : (K (b (L x y (b y (1:X))) z) y) = (K (b (x*y) (z*y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9513 y (x*y) z)) (e11317 y x z)))
theorem e11319 [Identities X] (x y z : X) : (K (b (L x y (b y (1:X))) z) y) = (K (b x z) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11318 x y z))) (e3726 x y z))
theorem e11320 [Identities X] (x y z u : X) : (b (T x y) (T (x*(K (b z u) x)) y)) = (K (b (L z x (b x (1:X))) u) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (T (x*j) y))) (e11319 z x u))) (e7182 x y (b (L z x (b x (1:X))) u)))
theorem e11321 [Identities X] (x y z u : X) : (K (b (L x y (b y (1:X))) z) (T y u)) = (K (b x z) (T y u)) :=
  (Eq.trans (Eq.symm (e11320 y u x z)) (e7182 y u (b x z)))
theorem e11322 [Identities X] (x y z u : X) : (K (b ((s (1:X) x)*y) z) (T x u)) = (K (b (b x y) z) (T x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) (T x u))) (e1862 x y))) (e11321 (b x y) x z u))
theorem e11323 [Identities X] (x y z u : X) : (K (b ((b x (1:X))*y) z) (T x u)) = (K (b (b x y) z) (T x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11322 x y z u)) (e8668 x y z (T x u))))
theorem e11324 [Identities X] (x y z u : X) : (K (b ((b x (1:X))*y) z) (T x u)) = (K (b y (x*z)) (T x u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11323 x y z u))) (e9527 x y z u))
theorem e11325 [Identities X] (x y z : X) : (K (L x y (b z (1:X))) z) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (e9501 x z (y*x))) (e2510 x z y (b z (1:X)))))
theorem e11326 [Identities X] (x y z u : X) : (K (L (s (b x y) z) z x) u) = (K (b (x*z) y) (T u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e2081 x y z)))) (e2601 z (b (x*z) y) u))
theorem e11327 [Identities X] (x y z : X) : (K (b ((b x (1:X))*y) z) (T x y)) = (K (s (b (b x (1:X)) z) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e11325 (s (b (b x (1:X)) z) y) y x)) (e11326 (b x (1:X)) z y x)))
theorem e11328 [Identities X] (x y z : X) : (K (b x (y*z)) (T y x)) = (K (s (b (b y (1:X)) z) x) y) :=
  (Eq.trans (Eq.symm (e11324 y x z x)) (e11327 y x z))
theorem e11329 [Identities X] (x y z : X) : (K (s (b (b x (1:X)) y) z) x) = (K (s (x*y) z) x) :=
  (Eq.trans (Eq.symm (e11328 z x y)) (e4094 z (x*y) x))
theorem e11330 [Identities X] (x y z : X) : (K (s (b (b x (1:X)) y) z) x) = (K (b (s z y) x) x) :=
  (Eq.trans (e11329 x y z) (e11315 x y z))
theorem e11331 [Identities X] (x y z : X) : (K (b (s x ((b y (1:X))*z)) y) y) = (K (s z x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s j x) y)) (e9 (b y (1:X)) z))) (e11330 y ((b y (1:X))*z) x)))
theorem e11332 [Identities X] (x y z : X) : (K (s x (y*((b z (1:X))*x))) z) = (K (b y z) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) z)) (e15 y ((b z (1:X))*x)))) (e11331 (y*((b z (1:X))*x)) z x)))
theorem e11333 [Identities X] (x y z : X) : (K (s x (y*((b z (1:X))*x))) (b (b z (1:X)) (1:X))) = (K (b y z) z) :=
  (Eq.trans (e2432 (s x (y*((b z (1:X))*x))) z) (e11332 x y z))
theorem e11334 (x y z : X) : (R (s x (R (s (1:X) y) y z)) (s z (y*z)) (y*z)) = (s (x*(y*z)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s x j) (s z (y*z)) (y*z))) (Eq.symm (e293 y z)))) (e179 x z (y*z)))
theorem e11335 [Identities X] (x y z : X) : (K (b (R x y z) (1:X)) y) = (K (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5245 (b x (1:X)) y z)) (e3973 x y y z)))
theorem e11336 [Identities X] (x y z : X) : (K (b (s (x*(y*z)) z) (1:X)) (s z (y*z))) = (K (b (s x (R (s (1:X) y) y z)) (1:X)) (s z (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) (s z (y*z)))) (e11334 x y z))) (e11335 (s x (R (s (1:X) y) y z)) (s z (y*z)) (y*z)))
theorem e11337 [Identities X] (x y z : X) : (K (b (s x (R (s (1:X) y) y z)) (1:X)) (s z (y*z))) = (K (b (s (x*(y*z)) z) (1:X)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (e11336 x y z)) (e3177 (b (s (x*(y*z)) z) (1:X)) z y))
theorem e11338 [Identities X] (x y z : X) : (K (b (s x (R (s (1:X) y) y z)) (1:X)) (s z (y*z))) = (K (s z (x*(y*z))) (b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11337 x y z))) (e2940 (x*(y*z)) z (b y (1:X))))
theorem e11339 [Identities X] (x y z : X) : (K (b (s x (R (s (1:X) y) y z)) (1:X)) (b y (1:X))) = (K (s z (x*(y*z))) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11338 x y z)) (e3177 (b (s x (R (s (1:X) y) y z)) (1:X)) z y)))
theorem e11340 [Identities X] (x y z : X) : (K (s (R (s (1:X) x) x y) z) (b x (1:X))) = (K (s y (z*(x*y))) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11339 z x y)) (e2940 z (R (s (1:X) x) x y) (b x (1:X)))))
theorem e11341 [Identities X] (x y : X) : (T x (x*(K y x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (x*j))) (Eq.symm (e1306 y x)))) (e1038 x (b (x*y) x)))
theorem e11342 [Identities X] (x y : X) : (T (x*(K y x)) x) = (x*(K y x)) :=
  (e1 x (x*(K y x)) (e11341 x y))
theorem e11343 [Identities X] (x y z u : X) : (s (x*(R y z u)) (R (T y x) z u)) = (T x (R y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(R y z u)) j)) (Eq.symm (e55 y x z u)))) (e6051 x (R y z u)))
theorem e11344 [Identities X] (x y z u : X) : (s (x*(R (x*(K y x)) z u)) (R (x*(K y x)) z u)) = (T x (R (x*(K y x)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(R (x*(K y x)) z u)) (R j z u))) (e11342 x y))) (e11343 x (x*(K y x)) z u))
theorem e11345 [Identities X] (x y z u : X) : (T x (R (x*(K y x)) z u)) = x :=
  (Eq.trans (Eq.symm (e11344 x y z u)) (e15 x (R (x*(K y x)) z u)))
theorem e11346 [Identities X] (x y z u : X) : (T (b x y) (R (s y x) z u)) = (b x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) (R j z u))) (e2717 x y))) (e11345 (b x y) x z u))
theorem e11347 [Identities X] (x y z u w : X) : (K (s (R (s x y) z u) w) (b y x)) = (K (b w (R (s x y) z u)) (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (R (s x y) z u) w) j)) (e11346 y x z u))) (e4416 (R (s x y) z u) w (b y x)))
theorem e11348 [Identities X] (x y z : X) : (K (b x (R (s (1:X) y) y z)) (b y (1:X))) = (K (s z (x*(y*z))) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11340 y z x)) (e11347 (1:X) y y z x)))
theorem e11349 [Identities X] (x y z : X) : (K (s x (y*(z*x))) (b z (1:X))) = (K (b y (s x (z*x))) (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b y j) (b z (1:X)))) (e293 z x))) (e11348 y z x)))
theorem e11350 [Identities X] (x y z : X) : (K (s x (y*((b z (1:X))*x))) (b (b z (1:X)) (1:X))) = (K (b y (s x ((b z (1:X))*x))) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e11349 x y (b z (1:X))))) (e2432 (b y (s x ((b z (1:X))*x))) z))
theorem e11351 [Identities X] (x y z : X) : (K (b x (s y ((b z (1:X))*y))) z) = (K (b x z) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11333 y x z)) (e11350 y x z)))
theorem e11352 [Identities X] (x y z : X) : (K (b x (R (b y (1:X)) y z)) (b y (1:X))) = (K (b x (b y (1:X))) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) (b y (1:X)))) (Eq.symm (e3250 y z)))) (e11351 x z (b y (1:X))))
theorem e11353 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(R (b x (1:X)) y z)) = (R (s (1:X) x) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*(R j y z))) (e5796 x))) (e5312 x (s (1:X) x) y z))
theorem e11354 [Identities X] (x y z u w : X) : (K (b x (R (s (1:X) y) z u)) w) = (K (b x (R (b y (1:X)) z u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) w)) (e11353 y z u))) (e4726 x y (R (b y (1:X)) z u) w))
theorem e11355 [Identities X] (x y z : X) : (K (b x (R (b y (1:X)) y z)) (b y (1:X))) = (K (s z (x*(y*z))) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11348 x y z)) (e11354 x y y z (b y (1:X)))))
theorem e11356 [Identities X] (x y z : X) : (K (s x (y*(z*x))) (b z (1:X))) = (K (b y (b z (1:X))) (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11352 y z x)) (e11355 y z x)))
theorem e11357 [Identities X] (x y z : X) : (K (s x (y*(z*x))) (b z (1:X))) = (K (b y (b (z*x) x)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11349 x y z))) (e11310 y x z))
theorem e11358 [Identities X] (x y z : X) : (K (b x (b (y*z) z)) (b y (1:X))) = (K (b x (b y (1:X))) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11356 z x y)) (e11357 z x y)))
theorem e11359 [Identities X] (x y z : X) : (K (b (b x (1:X)) (b y (1:X))) (b y (1:X))) = (K (x*(b (y*z) z)) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11314 x y z)) (e11358 (b x (1:X)) y z)))
theorem e11360 [Identities X] (x y z : X) : (K (x*(b (y*z) z)) (b y (1:X))) = (K (x*(b y (1:X))) (b y (1:X))) :=
  (Eq.trans (Eq.symm (e11359 x y z)) (e5461 x (b y (1:X))))
theorem e11361 [Identities X] (x y z : X) : (K (b (b (b x (1:X)) (1:X)) y) z) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e1954 x y))) (e3713 x (b x y) z))
theorem e11362 [Identities X] (x y : X) : (K ((b x (1:X))*y) (b x (1:X))) = (K (b x y) (b x (1:X))) :=
  (Eq.trans (Eq.symm (e3113 (b x (1:X)) y)) (e11361 x y (b x (1:X))))
theorem e11363 [Identities X] (x y : X) : (K (x*(b y (1:X))) (b y (1:X))) = (K (b y x) (b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5463 x (b y (1:X))))) (e11362 y x))
theorem e11364 [Identities X] (x y z : X) : (K (x*(b (y*z) z)) (b y (1:X))) = (K (b y x) (b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11360 x y z))) (e11363 x y))
theorem e11365 [Identities X] (x y : X) : (T (R (b x (1:X)) x y) ((b (b x (1:X)) (1:X))*y)) = (b ((b (b x (1:X)) (1:X))*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j ((b (b x (1:X)) (1:X))*y))) (Eq.symm (e3250 x y)))) (e43 y ((b (b x (1:X)) (1:X))*y)))
theorem e11366 [Identities X] (x y : X) : (R (T (b x (1:X)) ((b (b x (1:X)) (1:X))*y)) x y) = (b ((b (b x (1:X)) (1:X))*y) y) :=
  (Eq.trans (e55 (b x (1:X)) ((b (b x (1:X)) (1:X))*y) x y) (e11365 x y))
theorem e11367 [Identities X] (x y : X) : (R (T (b x (1:X)) (x*y)) x y) = (b ((b (b x (1:X)) (1:X))*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x y)) (e2253 x y))) (e11366 x y))
theorem e11368 [Identities X] (x y : X) : (R (T (b x (1:X)) (x*y)) x y) = (T (b (x*y) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (x*y) j) x)) (e2072 x y))) (e901 x y (b x (1:X)))))
theorem e11369 [Identities X] (x y : X) : (T (b (x*y) y) x) = (b ((b (b x (1:X)) (1:X))*y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11367 x y)) (e11368 x y)))
theorem e11370 [Identities X] (x y : X) : (b ((T x (b x (1:X)))*y) y) = (T (b (x*y) y) x) :=
  (Eq.symm (Eq.trans (e11369 x y) (congrArg (fun j : X => (b (j*y) y)) (Eq.symm (e145 x (1:X))))))
theorem e11371 (x y z : X) : (b (b (b x y) y) ((T x (b x y))*z)) = z :=
  (e2 (T x (b x y)) z ((b (b x y) y)*(b (b (b x y) y) ((T x (b x y))*z))) (b (b (b x y) y) ((T x (b x y))*z)) (Eq.symm (e3 (b (b x y) y) ((T x (b x y))*z))) (e1840 x y (b (b (b x y) y) ((T x (b x y))*z))))
theorem e11372 [Identities X] (x y : X) : (s x ((T y (b y (1:X)))*x)) = (R (b y (1:X)) y x) :=
  (Eq.symm (Eq.trans (e3250 y x) (congrArg (fun j : X => (s x (j*x))) (Eq.symm (e145 y (1:X))))))
theorem e11373 [Identities X] (x y : X) : (s (b x y) (T y (b x (1:X)))) = (b y (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x y) j)) (e1734 y x))) (e451 (b x y) y))
theorem e11374 [Identities X] (x y : X) : (s (b (b x (1:X)) y) (T y x)) = (b y (b (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (b x (1:X)) y) j)) (e1479 y x))) (e11373 (b x (1:X)) y))
theorem e11375 [Identities X] (x y z : X) : (K (x*(s (b (b y (1:X)) z) z)) y) = (K (x*(b z (b (b y (1:X)) z))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) y)) (e11374 y z))) (e11312 x (b (b y (1:X)) z) z y)))
theorem e11376 [Identities X] (x y z : X) : (K (x*(b ((T y (b y (1:X)))*z) (b (b (b y (1:X)) (1:X)) ((T y (b y (1:X)))*z)))) (b y (1:X))) = (K (x*(s z ((T y (b y (1:X)))*z))) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(s j ((T y (b y (1:X)))*z))) (b y (1:X)))) (e11371 y (1:X) z))) (e11375 x (b y (1:X)) ((T y (b y (1:X)))*z))))
theorem e11377 [Identities X] (x y z : X) : (K (x*(b ((T y (b y (1:X)))*z) (b (b (b y (1:X)) (1:X)) ((T y (b y (1:X)))*z)))) (b y (1:X))) = (K (x*(R (b y (1:X)) y z)) (b y (1:X))) :=
  (Eq.trans (e11376 x y z) (congrArg (fun j : X => (K (x*j) (b y (1:X)))) (e11372 z y)))
theorem e11378 [Identities X] (x y z : X) : (K (x*(b ((T y (b y (1:X)))*z) z)) (b y (1:X))) = (K (x*(R (b y (1:X)) y z)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(b ((T y (b y (1:X)))*z) j)) (b y (1:X)))) (e11371 y (1:X) z))) (e11377 x y z))
theorem e11379 [Identities X] (x y z : X) : (K (x*(T (b (y*z) z) y)) (b y (1:X))) = (K (x*(R (b y (1:X)) y z)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) (b y (1:X)))) (e11370 y z))) (e11378 x y z))
theorem e11380 [Identities X] (x y : X) : (T (b (x*y) y) x) = (b (b (b (x*y) y) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (x*y) y) j)) (e15 x y))) (e3242 (x*y) y))
theorem e11381 [Identities X] (x y z : X) : (K (x*(b (b y (1:X)) (1:X))) z) = (K (x*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e863 x y))) (e4725 (x*y) y z))
theorem e11382 [Identities X] (x y z u : X) : (K (x*(T (b (y*z) z) y)) u) = (K (x*(b (y*z) z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) u)) (Eq.symm (e11380 y z)))) (e11381 x (b (y*z) z) u))
theorem e11383 [Identities X] (x y z : X) : (K (x*(R (b y (1:X)) y z)) (b y (1:X))) = (K (x*(b (y*z) z)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (e11379 x y z)) (e11382 x y z (b y (1:X))))
theorem e11384 [Identities X] (x y z : X) : (K (x*(R (b y (1:X)) y z)) (b y (1:X))) = (K (b y x) (b y (1:X))) :=
  (Eq.trans (e11383 x y z) (e11364 x y z))
theorem e11385 [Identities X] (x y z : X) : (K (x*(s (1:X) (s (1:X) y))) z) = (K (x*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e6988 y x))) (e3713 y (x*y) z))
theorem e11386 [Identities X] (x y z u w : X) : (K (x*(R (s (1:X) y) z u)) w) = (K (x*(R (b y (1:X)) z u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) w)) (e1543 y z u))) (e11385 x (R (b y (1:X)) z u) w))
theorem e11387 [Identities X] (x y z : X) : (T ((s (1:X) x)*(K (y*(R (s (1:X) x) x z)) (s (1:X) x))) y) = (R (s (1:X) x) y (s z (x*z))) :=
  (Eq.trans (e5554 (s (1:X) x) y x z) (congrArg (fun j : X => (R (s (1:X) x) y j)) (e293 x z)))
theorem e11388 [Identities X] (x y z : X) : (T (s (K (x*(R (s (1:X) y) y z)) (b y (1:X))) y) x) = (R (s (1:X) y) x (s z (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e3645 y (x*(R (s (1:X) y) y z))))) (e11387 y x z))
theorem e11389 [Identities X] (x y z : X) : (T (s (K (x*(R (b y (1:X)) y z)) (b y (1:X))) y) x) = (R (s (1:X) y) x (s z (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j y) x)) (e11386 x y y z (b y (1:X))))) (e11388 x y z))
theorem e11390 [Identities X] (x y z : X) : (T (s (K (b x y) (b x (1:X))) x) y) = (R (s (1:X) x) y (s z (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j x) y)) (e11384 y x z))) (e11389 y x z))
theorem e11391 [Identities X] (x y : X) : (T (s (K (x*(s (1:X) y)) (b y (1:X))) y) x) = (R (s (1:X) y) x (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e3645 y (x*(s (1:X) y))))) (e5534 (s (1:X) y) x))
theorem e11392 [Identities X] (x y : X) : (T (s (K (x*(b y (1:X))) (b y (1:X))) y) x) = (R (s (1:X) y) x (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j y) x)) (e3714 x y (b y (1:X))))) (e11391 x y))
theorem e11393 [Identities X] (x y : X) : (T (s (K (x*(b y (1:X))) (b y (1:X))) y) x) = (R (s (1:X) y) x (b y (1:X))) :=
  (Eq.trans (e11392 x y) (e11280 (1:X) y x))
theorem e11394 [Identities X] (x y : X) : (T (s (K (b x y) (b x (1:X))) x) y) = (R (s (1:X) x) y (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j x) y)) (e11363 y x))) (e11393 y x))
theorem e11395 [Identities X] (x y z : X) : (R (s (1:X) x) y (s z (x*z))) = (R (s (1:X) x) y (b x (1:X))) :=
  (Eq.trans (Eq.symm (e11390 x y z)) (e11394 x y))
theorem e11396 [Identities X] (x y z : X) : (R (s (1:X) (s x y)) z (b (s x y) (1:X))) = (R (s (1:X) (s x y)) z (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s (1:X) (s x y)) z (s y j))) (e17 x y))) (e11395 (s x y) z y)))
theorem e11397 [Identities X] (x y z : X) : (T (a x y x) z) = (b x (R x y x)) :=
  (Eq.symm (Eq.trans (e5334 x y) (Eq.symm (e5401 x y z))))
theorem e11398 [Identities X] (x y z u : X) : (T (a (s x y) z (s x y)) u) = (b (s x y) (R (s x y) z (b y x))) :=
  (Eq.trans (e11397 (s x y) z u) (congrArg (fun j : X => (b (s x y) j)) (e11280 x y z)))
theorem e11399 [Identities X] (x y z u : X) : (T (a (s (1:X) (s x y)) z (s (1:X) (s x y))) u) = (b (s (1:X) (s x y)) (R (s (1:X) (s x y)) z (s y x))) :=
  (Eq.trans (e11398 (1:X) (s x y) z u) (congrArg (fun j : X => (b (s (1:X) (s x y)) j)) (e11396 x y z)))
theorem e11400 [Identities X] (x y z u : X) : (T (a (s (1:X) (s x y)) z (s (1:X) (s x y))) u) = ((s x y)*(R (b (s x y) (1:X)) z (s y x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11399 x y z u))) (e769 (s x y) z (s y x)))
theorem e11401 [Identities X] (x y z u : X) : (T (a (s (1:X) (s x y)) z (s (1:X) (s x y))) u) = (s (x*(R (b x y) z (s y x))) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11400 x y z u))) (e1509 x y z (s y x)))
theorem e11402 [Identities X] (x y z u : X) : (T (a (s (1:X) (s x y)) z (s (1:X) (s x y))) u) = (s (x*(R (b x y) z (b x y))) y) :=
  (Eq.trans (e11401 x y z u) (congrArg (fun j : X => (s (x*j) y)) (e11291 x y z)))
theorem e11403 [Identities X] (x y z u : X) : (T (a (s (1:X) (s x y)) z (s (1:X) (s x y))) u) = (a (b x y) z (b x y)) :=
  (Eq.trans (e11402 x y z u) (e11287 x y z))
theorem e11404 [Identities X] (x y z u : X) : (T (a (s (1:X) (s x y)) z (b (s x y) (1:X))) u) = (a (b x y) z (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e11273 (s (1:X) (s x y)) z (s x y)))) (e11403 x y z u))
theorem e11405 [Identities X] (x y z u : X) : (b ((K (b x (1:X)) x)*(y*(z*u))) (((y*(K (b x (1:X)) x))*z)*u)) = (a (y*(K (b x (1:X)) x)) z u) :=
  (Eq.symm (Eq.trans (e267 (y*(K (b x (1:X)) x)) z u) (congrArg (fun j : X => (b j (((y*(K (b x (1:X)) x))*z)*u))) (e1797 y x (z*u)))))
theorem e11406 [Identities X] (x y z u : X) : (b ((K (b x (1:X)) x)*(y*(z*u))) (((K (b x (1:X)) x)*(y*z))*u)) = (a (y*(K (b x (1:X)) x)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (1:X)) x)*(y*(z*u))) (j*u))) (e1797 y x z))) (e11405 x y z u))
theorem e11407 [Identities X] (x y z u : X) : (b ((K (b x (1:X)) x)*(y*(z*u))) ((K (b x (1:X)) x)*((y*z)*u))) = (a (y*(K (b x (1:X)) x)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (1:X)) x)*(y*(z*u))) j)) (e1573 x (y*z) u))) (e11406 x y z u))
theorem e11408 [Identities X] (x y z u : X) : (L (a x y z) (x*(y*z)) (K (b u (1:X)) u)) = (a (x*(K (b u (1:X)) u)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11407 u x y z)) (e7358 (K (b u (1:X)) u) x y z)))
theorem e11409 [Identities X] (x y z u : X) : (a (x*(K (b y (1:X)) y)) z u) = (a x z u) :=
  (Eq.trans (Eq.symm (e11408 x z u y)) (e1572 (a x z u) (x*(z*u)) y))
theorem e11410 [Identities X] (x y z : X) : (a (s (1:X) x) y z) = (a (b x (1:X)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e46 x))) (e11409 (s (1:X) x) x y z)))
theorem e11411 [Identities X] (x y z : X) : (T (a (s (1:X) x) y z) (b x (1:X))) = (a (b x (1:X)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (Eq.symm (e11410 x y z)))) (e8513 (b x (1:X)) y z))
theorem e11412 [Identities X] (x y z : X) : (a (b (s x y) (1:X)) z (b (s x y) (1:X))) = (a (b x y) z (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11404 x y z (b (s x y) (1:X)))) (e11411 (s x y) z (b (s x y) (1:X)))))
theorem e11413 [Identities X] (x y z : X) : (K (b x y) (T z (b y x))) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (e3363 (b x y) z x y)) (e2801 (b x y) z))
theorem e11414 [Identities X] (x y z u : X) : (K (b x y) (T (T z x) u)) = (K (s y x) (T z u)) :=
  (Eq.trans (e4007 (b x y) z x u) (e8316 x y (T z u)))
theorem e11415 [Identities X] (x y z : X) : (K (s x y) (T z (b x y))) = (K (b y x) (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11413 y x (T z y))) (e11414 y x z (b x y))))
theorem e11416 [Identities X] (x y z : X) : (K (s x y) (T z (b x y))) = (K (s x y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e11415 x y z))) (e4094 y x z))
theorem e11417 [Identities X] (x y : X) : (R (b (s x y) (1:X)) (s x y) y) = (T (s y x) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s x y))) (e763 x y))) (e133 (1:X) (s x y) (s x y) y)))
theorem e11418 [Identities X] (x y z u w : X) : (K (L x y z) (R z u w)) = (b (R z u w) (R (z*(K x z)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R z u w) (R (z*j) u w))) (e3737 x y z))) (e5529 z u w (L x y z))))
theorem e11419 [Identities X] (x y z u w : X) : (K (L x y z) (R z u w)) = (K x (R z u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11418 x y z u w))) (e5529 z u w x))
theorem e11420 [Identities X] (x y z u : X) : (K (b (b x (1:X)) y) (R x z u)) = (K (x*y) (R x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (R x z u))) (e244 x y))) (e11419 (b (b x (1:X)) y) (b x (1:X)) x z u)))
theorem e11421 [Identities X] (x y z u : X) : (K ((b x (1:X))*y) (R (b x (1:X)) z u)) = (K (b x y) (R (b x (1:X)) z u)) :=
  (Eq.trans (Eq.symm (e11420 (b x (1:X)) y z u)) (e11361 x y (R (b x (1:X)) z u)))
theorem e11422 [Identities X] (x y z : X) : (K (b (s x y) z) (R (b (s x y) (1:X)) (s x y) y)) = (K ((b (s x y) (1:X))*z) (T (s y x) (s x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b (s x y) (1:X))*z) j)) (e11417 x y))) (e11421 (s x y) z (s x y) y)))
theorem e11423 [Identities X] (x y z : X) : (K x (T (s y z) (s z y))) = (K x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3238 y z)))) (e2432 x (s y z)))
theorem e11424 [Identities X] (x y z : X) : (K (b (s x y) z) (R (b (s x y) (1:X)) (s x y) y)) = (K ((b (s x y) (1:X))*z) (s y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11422 x y z))) (e11423 ((b (s x y) (1:X))*z) y x))
theorem e11425 [Identities X] (x y z : X) : (K (b (s x y) z) (T (s y x) (s x y))) = (K ((b (s x y) (1:X))*z) (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (s x y) z) j)) (e11417 x y))) (e11424 x y z))
theorem e11426 [Identities X] (x y z : X) : (K ((b (s x y) (1:X))*z) (s y x)) = (K (b (s x y) z) (s y x)) :=
  (Eq.trans (Eq.symm (e11425 x y z)) (e11423 (b (s x y) z) y x))
theorem e11427 [Identities X] (x y : X) : (K (b (b (s x y) (1:X)) y) (b (s x y) (1:X))) = (b y (x*(s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e4071 x y))) (e725 y (b (s x y) (1:X)))))
theorem e11428 [Identities X] (x y : X) : (K (b (b (s x y) (1:X)) y) (b (s x y) (1:X))) = (K x (b x y)) :=
  (Eq.trans (e11427 x y) (e4286 y x))
theorem e11429 [Identities X] (x y z : X) : (K ((K x (b x y))*z) (s x y)) = (K z (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) (s x y))) (e11428 x y))) (e9510 (b (b (s x y) (1:X)) y) (s x y) z))
theorem e11430 [Identities X] (x y z : X) : (K (b (s x y) z) (s y x)) = (K (b (b y x) z) (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (s y x))) (e3488 y x z))) (e11429 y x (b (s x y) z))))
theorem e11431 [Identities X] (x y z : X) : (K ((b (s x y) (1:X))*z) (s y x)) = (K (b (b y x) z) (s y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11426 x y z))) (e11430 x y z))
theorem e11432 [Identities X] (x y z u : X) : ((K ((b (s x y) (1:X))*z) (T (s y x) u))*(K (b (s x y) (1:X)) (T z u))) = (a (b (s x y) (1:X)) z (b (s x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (s x y) (1:X)) (T z u)))) (e10588 ((b (s x y) (1:X))*z) x y u))) (e10423 (b (s x y) (1:X)) z u))
theorem e11433 [Identities X] (x y z : X) : ((K ((b (s x y) (1:X))*z) (s y x))*(K (b (s x y) (1:X)) (T z (b y x)))) = (a (b (s x y) (1:X)) z (b (s x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (s x y) (1:X)) (T z (b y x))))) (e11257 ((b (s x y) (1:X))*z) y x))) (e11432 x y z (b y x)))
theorem e11434 [Identities X] (x y z : X) : ((K (b (b x y) z) (s x y))*(K (b (s y x) (1:X)) (T z (b x y)))) = (a (b (s y x) (1:X)) z (b (s y x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (s y x) (1:X)) (T z (b x y))))) (e11431 y x z))) (e11433 y x z))
theorem e11435 [Identities X] (x y z : X) : ((K (b (b x y) z) (s x y))*(K (s x y) (T z (b x y)))) = (a (b (s y x) (1:X)) z (b (s y x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b (b x y) z) (s x y))*j)) (e2940 y x (T z (b x y))))) (e11434 x y z))
theorem e11436 [Identities X] (x y z : X) : ((K (b (b x y) z) (s x y))*(K (s x y) z)) = (a (b (s y x) (1:X)) z (b (s y x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b (b x y) z) (s x y))*j)) (e11416 x y z))) (e11435 x y z))
theorem e11437 [Identities X] (x y z : X) : ((K (b (b x y) z) (s x y))*(K (s x y) z)) = (a (b y x) z (b y x)) :=
  (Eq.trans (e11436 x y z) (e11412 y x z))
theorem e11438 [Identities X] (x y z : X) : (a (b (b x y) (1:X)) z (b (b x y) (1:X))) = (a (b y x) z (b y x)) :=
  (Eq.trans (Eq.symm (e11272 x y z)) (e11437 x y z))
theorem e11439 [Identities X] (x y : X) : ((s (1:X) x)*(T y (b x (1:X)))) = (y*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e3199 y x))) (e23 (s (1:X) x) y))
theorem e11440 [Identities X] (x y : X) : ((s (1:X) x)*(T y (b x (1:X)))) = (y*(b (1:X) (s (1:X) x))) :=
  (Eq.trans (e11439 x y) (congrArg (fun j : X => (y*j)) (Eq.symm (e10 (s (1:X) x)))))
theorem e11441 [Identities X] (x y z : X) : ((s (1:X) (b x y))*(T z (b y x))) = (z*(b (1:X) (s (1:X) (b x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (b x y))*j)) (e2628 z x y))) (e11440 (b x y) z))
theorem e11442 [Identities X] (x y z : X) : ((s (1:X) (b (x*y) x))*(T z y)) = (z*(b (1:X) (s (1:X) (b (x*y) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (b (x*y) x))*(T z j))) (e9 x y))) (e11441 (x*y) x z))
theorem e11443 [Identities X] (x y z : X) : ((s (1:X) (b (x*y) x))*(T z y)) = (z*(s (1:X) (b (x*y) x))) :=
  (Eq.trans (e11442 x y z) (congrArg (fun j : X => (z*j)) (e10 (s (1:X) (b (x*y) x)))))
theorem e11444 [Identities X] (x y z : X) : ((a (s (1:X) (b (x*y) x)) (T z y) (s (1:X) (b (x*y) x)))*(K (T z y) (s (1:X) (b (x*y) x)))) = (K (z*(s (1:X) (b (x*y) x))) (s (1:X) (b (x*y) x))) :=
  (Eq.trans (e8053 (s (1:X) (b (x*y) x)) (T z y)) (congrArg (fun j : X => (K j (s (1:X) (b (x*y) x)))) (e11443 x y z)))
theorem e11445 [Identities X] (x y z : X) : ((a (s (1:X) (b (x*y) x)) z (s (1:X) (b (x*y) x)))*(K (T z y) (s (1:X) (b (x*y) x)))) = (K (z*(s (1:X) (b (x*y) x))) (s (1:X) (b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (T z y) (s (1:X) (b (x*y) x))))) (e8920 (s (1:X) (b (x*y) x)) z y))) (e11444 x y z))
theorem e11446 [Identities X] (x y z : X) : ((a (b (b (x*y) x) (1:X)) z (b (b (x*y) x) (1:X)))*(K (T z y) (s (1:X) (b (x*y) x)))) = (K (z*(s (1:X) (b (x*y) x))) (s (1:X) (b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (T z y) (s (1:X) (b (x*y) x))))) (e11283 (1:X) (b (x*y) x) z))) (e11445 x y z))
theorem e11447 [Identities X] (x y z : X) : ((a (b x (x*y)) z (b x (x*y)))*(K (T z y) (s (1:X) (b (x*y) x)))) = (K (z*(s (1:X) (b (x*y) x))) (s (1:X) (b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (T z y) (s (1:X) (b (x*y) x))))) (e11438 (x*y) x z))) (e11446 x y z))
theorem e11448 [Identities X] (x y z : X) : ((a x y (b z (z*x)))*(K (T y x) (s (1:X) (b (z*x) z)))) = (K (y*(s (1:X) (b (z*x) z))) (s (1:X) (b (z*x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a j y (b z (z*x)))*(K (T y x) (s (1:X) (b (z*x) z))))) (e9 z x))) (e11447 z x y))
theorem e11449 [Identities X] (x y z : X) : (K (x*(s (1:X) (b (y*z) y))) (s (1:X) (b (y*z) y))) = ((a z x z)*(K (T x z) (s (1:X) (b (y*z) y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a z x j)*(K (T x z) (s (1:X) (b (y*z) y))))) (e9 y z))) (e11448 z x y)))
theorem e11450 [Identities X] (x y z : X) : (K (x*(s (1:X) (b (y*z) y))) (s (1:X) (b (y*z) y))) = ((a z x z)*(K (T x z) (b y (y*z)))) :=
  (Eq.trans (e11449 x y z) (congrArg (fun j : X => ((a z x z)*j)) (e4231 (T x z) (y*z) y)))
theorem e11451 [Identities X] (x y z : X) : (K (x*(s (1:X) (b (y*z) y))) (s (1:X) (b (y*z) y))) = ((a z x z)*(K (T x z) z)) :=
  (Eq.trans (e11450 x y z) (congrArg (fun j : X => ((a z x z)*(K (T x z) j))) (e9 y z)))
theorem e11452 [Identities X] (x y z : X) : (K (x*(s (1:X) (b (y*z) y))) (s (1:X) (b (y*z) y))) = ((a z x z)*(K x z)) :=
  (Eq.trans (e11451 x y z) (congrArg (fun j : X => ((a z x z)*j)) (e3901 x z)))
theorem e11453 [Identities X] (x y z : X) : (K (x*(s (1:X) (b (y*z) y))) (s (1:X) (b (y*z) y))) = (K (z*x) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e11452 x y z))) (e8053 z x))
theorem e11454 [Identities X] (x y z : X) : (K (x*(s (1:X) (b (y*z) y))) (b y (y*z))) = (K (z*x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11453 x y z)) (e4231 (x*(s (1:X) (b (y*z) y))) (y*z) y)))
theorem e11455 [Identities X] (x y z : X) : (K (x*(s (1:X) (b (y*z) y))) z) = (K (z*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(s (1:X) (b (y*z) y))) j)) (e9 y z))) (e11454 x y z))
theorem e11456 [Identities X] (x y z : X) : (K (x*(b (b (y*z) y) (1:X))) z) = (K (z*x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11455 x y z)) (e3714 x (b (y*z) y) z)))
theorem e11457 [Identities X] (x y z : X) : (K ((s (1:X) (b (x*y) x))*z) y) = (K (z*(s (1:X) (b (x*y) x))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e11443 x y z))) (e7562 (s (1:X) (b (x*y) x)) z y)))
theorem e11458 [Identities X] (x y z : X) : (K ((b (b (x*y) x) (1:X))*z) y) = (K (z*(s (1:X) (b (x*y) x))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11457 x y z)) (e3704 (b (x*y) x) z y)))
theorem e11459 [Identities X] (x y z : X) : (K ((b (b (x*y) x) (1:X))*z) y) = (K (z*(b (b (x*y) x) (1:X))) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e11458 x y z))) (e3714 z (b (x*y) x) y))
theorem e11460 [Identities X] (x y z : X) : (K ((b (b x y) (1:X))*z) (b y x)) = (K (b (b x y) z) (b (b x y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11362 (b x y) z)) (e2484 ((b (b x y) (1:X))*z) x y)))
theorem e11461 [Identities X] (x y z : X) : (K ((b (b x y) (1:X))*z) (b y x)) = (K (b (b x y) z) (b y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11460 x y z))) (e2484 (b (b x y) z) x y))
theorem e11462 [Identities X] (x y z : X) : (K (s x (b y z)) (b z y)) = (K (b (b y z) x) (b z y)) :=
  (e16 (K (b (b y z) x) (b z y)) (b y z) ((b y z)*(K (b (b y z) x) (b z y))) (K (s x (b y z)) (b z y)) (e4664 (b (b y z) x) z y) (e3625 x (b y z) (b z y)))
theorem e11463 [Identities X] (x y z : X) : (K ((b (b x y) (1:X))*z) (b y x)) = (K (s z (b x y)) (b y x)) :=
  (Eq.symm (Eq.trans (e11462 z x y) (Eq.symm (e11461 x y z))))
theorem e11464 [Identities X] (x y z : X) : (K ((b (b (x*y) x) (1:X))*z) (b x (x*y))) = (K (s z (b (x*y) x)) y) :=
  (Eq.trans (e11463 (x*y) x z) (congrArg (fun j : X => (K (s z (b (x*y) x)) j)) (e9 x y)))
theorem e11465 [Identities X] (x y z : X) : (K ((b (b (x*y) x) (1:X))*z) y) = (K (s z (b (x*y) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b (b (x*y) x) (1:X))*z) j)) (e9 x y))) (e11464 x y z))
theorem e11466 [Identities X] (x y z : X) : (K (x*(b (b (y*z) y) (1:X))) z) = (K (s x (b (y*z) y)) z) :=
  (Eq.trans (Eq.symm (e11459 y z x)) (e11465 y z x))
theorem e11467 [Identities X] (x y z : X) : (T (K x y) (b (z*y) z)) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2627 (K x y) z y))) (e4485 x y))
theorem e11468 [Identities X] (x y z : X) : (K (s x (b (y*z) y)) z) = (K (b (b (y*z) y) x) z) :=
  (Eq.trans (Eq.symm (e8316 (b (y*z) y) x z)) (e11467 (b (b (y*z) y) x) z y))
theorem e11469 [Identities X] (x y z : X) : (K (x*(b (b (y*z) y) (1:X))) z) = (K (b (b (y*z) y) x) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e11466 x y z))) (e11468 x y z))
theorem e11470 [Identities X] (x y z : X) : (K (b (b (x*y) x) z) y) = (K (y*z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11456 z x y)) (e11469 z x y)))
theorem e11471 [Identities X] (x y z : X) : (K (b (b (x*y) x) (b y z)) y) = (K z y) :=
  (Eq.trans (e11470 x y (b y z)) (congrArg (fun j : X => (K j y)) (e3 y z)))
theorem e11472 [Identities X] (x y z : X) : (K (b (x*(b (y*x) y)) (b (s (1:X) (b (y*x) y)) z)) (s (1:X) (b (y*x) y))) = (K (b x z) (s (1:X) (b (y*x) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) (s (1:X) (b (y*x) y)))) (e7281 y x))) (e2822 (s (1:X) (b (y*x) y)) (x*(b (y*x) y)) z)))
theorem e11473 [Identities X] (x y z : X) : (K (b (x*(b (y*x) y)) (b (s (1:X) (b (y*x) y)) z)) (s (1:X) (b (y*x) y))) = (K (b x z) (b y (y*x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11472 x y z))) (e4231 (b x z) (y*x) y))
theorem e11474 [Identities X] (x y z : X) : (K (b (x*(b (y*x) y)) (b (s (1:X) (b (y*x) y)) z)) (s (1:X) (b (y*x) y))) = (K (b x z) x) :=
  (Eq.trans (e11473 x y z) (congrArg (fun j : X => (K (b x z) j)) (e9 y x)))
theorem e11475 [Identities X] (x y z : X) : (K (b (x*(b (y*x) y)) (b (s (1:X) (b (y*x) y)) z)) (b y (y*x))) = (K (b x z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e11474 x y z)) (e4231 (b (x*(b (y*x) y)) (b (s (1:X) (b (y*x) y)) z)) (y*x) y)))
theorem e11476 [Identities X] (x y z : X) : (K (b (x*(b (y*x) y)) (b (s (1:X) (b (y*x) y)) z)) x) = (K (b x z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (x*(b (y*x) y)) (b (s (1:X) (b (y*x) y)) z)) j)) (e9 y x))) (e11475 x y z))
theorem e11477 [Identities X] (x y z : X) : (K (b (b (x*y) x) (b y (b (s (1:X) (b (x*y) x)) z))) y) = (K (b y z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11476 y x z)) (e2822 y (b (x*y) x) (b (s (1:X) (b (x*y) x)) z))))
theorem e11478 [Identities X] (x y z : X) : (K (b (s (1:X) (b (x*y) x)) z) y) = (K (b y z) y) :=
  (Eq.trans (Eq.symm (e11471 x y (b (s (1:X) (b (x*y) x)) z))) (e11477 x y z))
theorem e11479 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(b (b x (1:X)) y)) = (b (s (1:X) x) y) :=
  (e1824 x (b (s (1:X) x) y) (b (b x (1:X)) y) (e1984 x y))
theorem e11480 [Identities X] (x y z : X) : (K (b (s (1:X) x) y) z) = (K (b (b x (1:X)) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e11479 x y))) (e3713 x (b (b x (1:X)) y) z))
theorem e11481 [Identities X] (x y z : X) : (K (b (b (b (x*y) x) (1:X)) z) y) = (K (b y z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11478 x y z)) (e11480 (b (x*y) x) z y)))
theorem e11482 [Identities X] (x y z : X) : (K x (b (b (y*z) y) (1:X))) = (K x z) :=
  (Eq.trans (e2484 x (y*z) y) (congrArg (fun j : X => (K x j)) (e9 y z)))
theorem e11483 [Identities X] (x y z : X) : (K (b (b (b (x*y) x) (1:X)) z) (b (b (x*y) x) (1:X))) = (K (z*(b (x*y) x)) y) :=
  (Eq.trans (e3224 (b (x*y) x) z) (e11482 (z*(b (x*y) x)) x y))
theorem e11484 [Identities X] (x y z : X) : (K (b (b (b (x*y) x) (1:X)) z) y) = (K (z*(b (x*y) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e11483 x y z)) (e11482 (b (b (b (x*y) x) (1:X)) z) x y)))
theorem e11485 [Identities X] (x y z : X) : (K (x*(b (y*z) y)) z) = (K (b z x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e11481 y z x)) (e11484 y z x)))
theorem e11486 [Identities X] (x y z : X) : (K (b (b x y) z) (b x y)) = (K (z*(b y x)) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (z*(b j x)) (b x y))) (e3 x y))) (e11485 z x (b x y))))
theorem e11487 [Identities X] (x y z u : X) : (K (x*(K y (b z u))) (b u z)) = (K x (b u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) (b u z))) (e2484 y u z))) (e9534 x y (b u z)))
theorem e11488 [Identities X] (x y z : X) : (K (x*(s y z)) (b y z)) = (K (x*(b z y)) (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b y z))) (e2803 x z y))) (e11487 (x*(b z y)) z z y))
theorem e11489 [Identities X] (x y z : X) : (K (b (b x y) z) (b x y)) = (K (z*(s x y)) (b x y)) :=
  (Eq.symm (Eq.trans (e11488 z x y) (Eq.symm (e11486 x y z))))
theorem e11490 [Identities X] (x y z : X) : (x*(K (x*(s y z)) (b y z))) = ((b (b y z) x)*(b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e11489 y z x))) (e7 x (b y z)))
theorem e11491 [Identities X] (x y : X) : ((b (s (1:X) x) y)*(s (1:X) x)) = (y*(K (y*x) (s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(K (y*j) (s (1:X) x)))) (e97 (1:X) x))) (e6921 y (s (1:X) x))))
theorem e11492 [Identities X] (x y z : X) : ((b (s (1:X) (b x y)) z)*(s (1:X) (b x y))) = (z*(K (z*(b x y)) (b y x))) :=
  (Eq.trans (e11491 (b x y) z) (congrArg (fun j : X => (z*j)) (e4231 (z*(b x y)) x y)))
theorem e11493 [Identities X] (x y z : X) : ((b (s (1:X) (b x y)) z)*(s (1:X) (b x y))) = (z*(K (z*(s y x)) (b y x))) :=
  (Eq.trans (e11492 x y z) (congrArg (fun j : X => (z*j)) (Eq.symm (e11488 z y x))))
theorem e11494 [Identities X] (x y z : X) : ((b (s (1:X) (b x y)) z)*(s (1:X) (b x y))) = ((b (b y x) z)*(b y x)) :=
  (Eq.trans (e11493 x y z) (e11490 z y x))
theorem e11495 [Identities X] (x y z u : X) : (x*((b x y)*(K (b z (b x y)) u))) = (y*(K (b (x*z) y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e2821 z x y u))) (e217 y (K (b z (b x y)) u) x)))
theorem e11496 [Identities X] (x y z : X) : (T (T x (s y z)) (K y (s y z))) = (T x (b z y)) :=
  (Eq.trans (e4747 x (s y z) y) (e6782 x y z))
theorem e11497 [Identities X] (x y z u : X) : (K x (T y (s z u))) = (K x (T y (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11496 y z u))) (e11087 x (T y (s z u)) z (s z u))))
theorem e11498 [Identities X] (x y z u : X) : (L (K (s x (s y z)) u) x z) = (K (s (x*z) y) u) :=
  (Eq.trans (Eq.symm (e10255 (s x (s y z)) u x z)) (e9464 x y z u))
theorem e11499 [Identities X] (x y z u : X) : (L (K x (T y (b z u))) (b z u) z) = (b u (z*((K x y)*(b z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b u (z*j))) (e2557 (b z u) x y))) (e1253 u z (K x (T y (b z u))))))
theorem e11500 [Identities X] (x y z u : X) : (b x (y*((K (s (b y x) (s z y)) u)*(b y x)))) = (K (s ((b y x)*y) z) (T u (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11498 (b y x) z y (T u (b y x)))) (e11499 (s (b y x) (s z y)) u y x)))
theorem e11501 [Identities X] (x y z u : X) : (b x (y*((K (s (b y x) (s z y)) u)*(b y x)))) = (K (s ((b y x)*y) z) (T u (s x y))) :=
  (Eq.trans (e11500 x y z u) (Eq.symm (e11497 (s ((b y x)*y) z) u x y)))
theorem e11502 [Identities X] (x y z u : X) : (b x (y*((b y x)*(K (b (s z y) (b y x)) u)))) = (K (s ((b y x)*y) z) (T u (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*j))) (e2518 (b y x) (s z y) u))) (e11501 x y z u))
theorem e11503 [Identities X] (x y z u : X) : (K (s ((b x y)*x) z) (T u (s y x))) = (b y (y*(K (b (x*(s z x)) y) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e11495 x y (s z x) u))) (e11502 y x z u)))
theorem e11504 [Identities X] (x y z u : X) : (K (s ((b x y)*x) z) (T u (s y x))) = (K (b (x*(s z x)) y) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e11503 x y z u))) (e9 y (K (b (x*(s z x)) y) u)))
theorem e11505 [Identities X] (x y z : X) : (K (s x (y*x)) z) = (K (s (1:X) y) z) :=
  (Eq.symm (Eq.trans (e1140 y z) (Eq.symm (e4379 x y z))))
theorem e11506 [Identities X] (x y z u : X) : (K (b (x*(s (y*((b x z)*x)) x)) z) u) = (K (s (1:X) y) (T u (s z x))) :=
  (Eq.trans (Eq.symm (e11504 x z (y*((b x z)*x)) u)) (e11505 ((b x z)*x) y (T u (s z x))))
theorem e11507 [Identities X] (x y z u w : X) : (K (b ((s (1:X) (b x y))*(s (z*((b (b y x) u)*(b y x))) (s (1:X) (b x y)))) u) w) = (K (s (1:X) z) (T w (s u (s (1:X) (b x y))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b ((s (1:X) (b x y))*(s (z*j) (s (1:X) (b x y)))) u) w)) (e11494 x y u))) (e11506 (s (1:X) (b x y)) z u w))
theorem e11508 [Identities X] (x y z u w : X) : (K (b ((b x y)*(s (z*((b (b x y) u)*(b x y))) (b x y))) u) w) = (K (s (1:X) z) (T w (s u (s (1:X) (b y x))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) w)) (e11254 y x (z*((b (b x y) u)*(b x y)))))) (e11507 y x z u w))
theorem e11509 [Identities X] (x y z u w : X) : (K (s (1:X) x) (T y (s z (s (1:X) (b u w))))) = (K (s (1:X) x) (T y (s z (b w u)))) :=
  (Eq.trans (Eq.symm (e11508 w u x z y)) (e11506 (b w u) x z y))
theorem e11510 [Identities X] (x y z u w : X) : (K (s (1:X) x) (T y (s z (s (1:X) (b u w))))) = (K (s (1:X) x) (T y (s z (s u w)))) :=
  (Eq.symm (Eq.trans (e10961 (s (1:X) x) y z u w) (Eq.symm (e11509 x y z u w))))
theorem e11511 [Identities X] (x y z u : X) : ((K x (K y z))*(u*(K x y))) = (u*(T (K x y) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10988 x y z (u*(K x y))))) (e6172 u x y z))
theorem e11512 [Identities X] (x y z u : X) : ((K x (K y z))*(u*(K x y))) = (u*(K x (T y z))) :=
  (Eq.trans (e11511 x y z u) (congrArg (fun j : X => (u*j)) (Eq.symm (e2558 x y z))))
theorem e11513 [Identities X] (x y z u w : X) : ((K x (K y z))*(u*(K x y))) = (u*w) → (K x (T y z)) = w :=
  fun h1 => (e24 u (K x (T y z)) w (Eq.trans (Eq.symm (e11512 x y z u)) h1))
theorem e11514 [Identities X] (x y z u w : X) : (T x (T y (s z (K u w)))) = (x*(K x (T y z))) :=
  (Eq.trans (e2349 x (T y (s z (K u w)))) (congrArg (fun j : X => (x*j)) (e10959 x y z u w)))
theorem e11515 [Identities X] (x y z u w : X) : (T x (T y (s z (K u w)))) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (e2349 x (T y z)) (Eq.symm (e11514 x y z u w))))
theorem e11516 [Identities X] (x y z u w : X) : (T x (L (K y z) (T z u) w)) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e3589 y z u w)))) (e2623 x y z))
theorem e11517 [Identities X] (x y z : X) : ((T x (K y z))*(b x z)) = (T z (K x y)) :=
  (Eq.trans (e2768 x (K y z) z) (e3355 x y z))
theorem e11518 [Identities X] (x y z u w : X) : (T x (L (K y z) (T z u) w)) = ((T z (K y x))*(b z x)) :=
  (Eq.symm (Eq.trans (e11517 z y x) (Eq.symm (e11516 x y z u w))))
theorem e11519 [Identities X] (x y z u w : X) : (x*(K (L (K y z) (T z u) w) x)) = ((T z (K y x))*(b z x)) :=
  (Eq.trans (e10262 x y z (T z u) w) (e11518 x y z u w))
theorem e11520 [Identities X] (x y z u w v5 : X) : (x*(K (L (K y z) (T z u) w) x)) = (v5*(b z x)) → (T z (K y x)) = v5 :=
  fun h1 => (e18 (T z (K y x)) (b z x) v5 (Eq.trans (Eq.symm (e11519 x y z u w)) h1))
theorem e11521 [Identities X] (x y z u w : X) : ((T (L (K x y) z u) w)*(z*u)) = (((T (K x y) w)*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j w)*(z*u))) (e10255 x y z u))) (e359 (K x y) z u w))
theorem e11522 [Identities X] (x y z u : X) : (b (L (K x y) (T y x) z) (y*u)) = ((T y x)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*u))) (Eq.symm (e2739 x y z)))) (e6598 x y u))
theorem e11523 [Identities X] (x y z u : X) : (b (L (K x y) (T y x) z) u) = ((T y x)*(b y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (K x y) (T y x) z) j)) (e3 y u))) (e11522 x y z (b y u)))
theorem e11524 [Identities X] (x y z : X) : ((T x y)*(b x z)) = (y*(b (T y x) z)) :=
  (Eq.trans (e1781 x y z) (e2029 y x z))
theorem e11525 [Identities X] (x y : X) : ((T x y)*(b x y)) = (y*(K x y)) :=
  (Eq.trans (e11524 x y y) (congrArg (fun j : X => (y*j)) (Eq.symm (e2347 x y))))
theorem e11526 [Identities X] (x y z u : X) : ((T (L (K x y) (T y x) z) u)*((T y x)*(b y u))) = (u*(K (L (K x y) (T y x) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (L (K x y) (T y x) z) u)*j)) (e11523 x y z u))) (e11525 (L (K x y) (T y x) z) u))
theorem e11527 [Identities X] (x y z : X) : (x*(K (L (K y z) (T z y) (b z x)) x)) = (((T (K y z) x)*(T z y))*(b z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11521 y z (T z y) (b z x) x)) (e11526 y z (b z x) x)))
theorem e11528 [Identities X] (x y z : X) : ((T (K x y) z)*(T y x)) = (T y (K x z)) :=
  (Eq.symm (e11520 z x y x (b y z) ((T (K x y) z)*(T y x)) (e11527 z x y)))
theorem e11529 [Identities X] (x y z : X) : ((K x (s y z))*(T (b z y) x)) = (T (b z y) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b z y) x))) (e3342 x z y))) (e11528 x (b z y) y))
theorem e11530 [Identities X] (x y z : X) : ((K x (s y z))*(T (b z y) x)) = (T (s y z) (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s y z))*(T j x))) (e43 y z))) (e9273 x (s y z) z))
theorem e11531 [Identities X] (x y z : X) : (T (b x y) (K z y)) = (T (s y x) (T x z)) :=
  (Eq.trans (Eq.symm (e11529 z y x)) (e11530 z y x))
theorem e11532 [Identities X] (x y z : X) : (s (b x y) (T (s y x) (T x z))) = (K (K z y) (b x y)) :=
  (Eq.symm (Eq.trans (e3296 (K z y) (b x y)) (congrArg (fun j : X => (s (b x y) j)) (e11531 x y z))))
theorem e11533 [Identities X] (x y z : X) : (s (b x y) (T (s y x) (T x z))) = (K z (K y (b x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11532 x y z))) (e2589 z y (b x y)))
theorem e11534 [Identities X] (x y z : X) : (s (b x y) (T (s y x) (T x z))) = (K z (K y (s y x))) :=
  (Eq.trans (e11533 x y z) (congrArg (fun j : X => (K z j)) (Eq.symm (e3150 y x))))
theorem e11535 [Identities X] (x y z : X) : (s (b x y) (T (s y x) (T x z))) = (K y (K z x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11534 x y z))) (e3350 z y x))
theorem e11536 [Identities X] (x y z : X) : (s (b x y) (T (s y x) (T x z))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11535 x y z))) (e2590 y z x))
theorem e11537 [Identities X] (x y z u w : X) : (K x (K y (s z (K u w)))) = (s (b x y) (T (s y x) (T x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x y) j)) (e11515 (s y x) x z u w))) (e11536 x y (s z (K u w)))))
theorem e11538 [Identities X] (x y z u w : X) : (K x (K y (s z (K u w)))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e11537 x y z u w))) (e11536 x y z))
theorem e11539 [Identities X] (x y z u w : X) : (K x (K y (z*(K u w)))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e15 z (K u w)))) (e11538 x y (z*(K u w)) u w)))
theorem e11540 [Identities X] (x y z u w : X) : (K x (K y ((K z u)*w))) = (K x (K y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e2556 z u w))) (e11539 x y ((K z u)*w) (T u w) z)))
theorem e11541 [Identities X] (x y z u w v5 : X) : (K x (K y (z*((K u w)*v5)))) = (K x (K y (z*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e3942 w z v5 u))) (e11540 x y w (s (z*v5) (z*(b u v5))) (z*((K u w)*v5)))))
theorem e11542 [Identities X] (x y z u : X) : (K x (K y (z*(s (1:X) u)))) = (K x (K y (s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3220 y z u)))) (e4860 x y z u))
theorem e11543 [Identities X] (x y z u : X) : (K x (K y ((s (1:X) z)*u))) = (K x (K y (s u z))) :=
  (Eq.trans (Eq.symm (e10846 x y u (s (1:X) z))) (e11542 x y u z))
theorem e11544 [Identities X] (x y z u w v5 : X) : (K x (K y (s ((K z u)*w) v5))) = (K x (K y ((s (1:X) v5)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11541 x y (s (1:X) v5) z u w)) (e11543 x y v5 ((K z u)*w))))
theorem e11545 [Identities X] (x y z u w v5 : X) : (K x (K y (s ((K z u)*w) v5))) = (K x (K y (s w v5))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11544 x y z u w v5))) (e11543 x y v5 w))
theorem e11546 [Identities X] (x y z u w v5 : X) : (K x (K y (s z ((K u w)*v5)))) = (K x (K y (s v5 z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11545 x y u w v5 z)) (e7406 x y ((K u w)*v5) z)))
theorem e11547 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*(K u w)) v5))) = (K x (K y (s v5 z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s v5 j)))) (e2934 w u z))) (e11546 x y v5 w (T u z) (z*(K u w)))))
theorem e11548 [Identities X] (x y z u w v5 v6 : X) : ((K x (K y (s z u)))*(w*(K x y))) = (w*(K x (T y (s (u*(K v5 v6)) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(w*(K x y)))) (e11547 x y u v5 v6 z))) (e11512 x y (s (u*(K v5 v6)) z) w))
theorem e11549 [Identities X] (x y z u w v5 : X) : (K x (T y (s (z*(K u w)) v5))) = (K x (T y (s v5 z))) :=
  (Eq.symm (e11513 x y (s v5 z) (1:X) (K x (T y (s (z*(K u w)) v5))) (e11548 x y v5 z (1:X) u w)))
theorem e11550 [Identities X] (x y z u w v5 : X) : (K x (T y (s (s z (T u w)) v5))) = (K x (T y (s v5 (s z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (s j v5)))) (e5349 z u w))) (e11549 x y (s z u) w u v5))
theorem e11551 [Identities X] (x y z u : X) : (K x (T y (s z u))) = (K x (T y (s u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1752 y u z))) (e3362 x y (s u z)))
theorem e11552 [Identities X] (x y z u w v5 : X) : (K x (T y (s z (s u (T w v5))))) = (K x (T y (s z (s u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11550 x y u w v5 z)) (e11551 x y (s u (T w v5)) z)))
theorem e11553 [Identities X] (x y z u w v5 : X) : (K x (T y (s z (s u (s w v5))))) = (K x (T y (s z (s u (b v5 w))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (s z (s u j))))) (e43 w v5))) (e11552 x y z u (s w v5) v5)))
theorem e11554 [Identities X] (x y z u w : X) : (K (s (1:X) x) (T y (s z (s (1:X) (s u w))))) = (K (s (1:X) x) (T y (s z (s w u)))) :=
  (Eq.trans (e11553 (s (1:X) x) y z (1:X) u w) (e11510 x y z w u))
theorem e11555 [Identities X] (x y z : X) : (K x (R y z (b z (1:X)))) = (K x y) :=
  (Eq.trans (e5076 x y z) (e9072 x y z))
theorem e11556 [Identities X] (x y z : X) : (K x (y*(b z (1:X)))) = (K x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e910 y z))) (e11555 x (s y z) z))
theorem e11557 [Identities X] (x y z : X) : (x*(K x (y*(b z (1:X))))) = (T x (y*(s (1:X) z))) :=
  (Eq.symm (Eq.trans (e2349 x (y*(s (1:X) z))) (congrArg (fun j : X => (x*j)) (e3220 x y z))))
theorem e11558 [Identities X] (x y z : X) : (T x (y*(s (1:X) z))) = (x*(K x (s y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e11556 x y z))) (e11557 x y z)))
theorem e11559 [Identities X] (x y z : X) : (T x (y*(s (1:X) z))) = (T x (s y z)) :=
  (Eq.symm (Eq.trans (e2349 x (s y z)) (Eq.symm (e11558 x y z))))
theorem e11560 [Identities X] (x y z : X) : (T x (y*(s (1:X) (s (1:X) z)))) = (T x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e1474 y z))) (e2025 x (y*(s (1:X) (s (1:X) z))) z)))
theorem e11561 [Identities X] (x y z : X) : (T x (s y (s (1:X) z))) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (e11559 x y (s (1:X) z))) (e11560 x y z))
theorem e11562 [Identities X] (x y z u : X) : (K x (T y (z*u))) = (K x (T y (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8978 y u z))) (e11255 x y (u*z) u))
theorem e11563 [Identities X] (x y z u : X) : (K x (T y (s z (s (1:X) u)))) = (K x (T y (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e11561 y z u)))) (e11562 x y z u))
theorem e11564 [Identities X] (x y z u w : X) : (K (s (1:X) x) (T y (s z (s u w)))) = (K (s (1:X) x) (T y ((s w u)*z))) :=
  (Eq.trans (Eq.symm (e11554 x y z w u)) (e11563 (s (1:X) x) y z (s w u)))
theorem e11565 [Identities X] (x y z u w v5 : X) : (T (s (1:X) x) (T y (s z (s u (T w v5))))) = (s (K (s (1:X) x) (T y (s z (s u w)))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e11552 (s (1:X) x) y z u w v5))) (e8479 x (T y (s z (s u (T w v5)))))))
theorem e11566 [Identities X] (x y z u w v5 : X) : (T (s (1:X) x) (T y (s z (s u (T w v5))))) = (s (K (s (1:X) x) (T y ((s w u)*z))) x) :=
  (Eq.trans (e11565 x y z u w v5) (congrArg (fun j : X => (s j x)) (e11564 x y z u w)))
theorem e11567 [Identities X] (x y z u w v5 : X) : (T (s (1:X) x) (T y (s z (s u (T w v5))))) = (T (s (1:X) x) (T y ((s w u)*z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e11566 x y z u w v5))) (e8479 x (T y ((s w u)*z))))
theorem e11568 [Identities X] (x y z : X) : (T (s (1:X) (s (1:X) (L x y z))) (s (1:X) x)) = (L (b (s (1:X) x) (1:X)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s (1:X) x))) (e309 x y z))) (e331 (1:X) (s (1:X) x) y z))
theorem e11569 [Identities X] (x y z : X) : (T (s (1:X) (s (1:X) (L x y z))) (s (1:X) x)) = (L x y z) :=
  (Eq.trans (e11568 x y z) (congrArg (fun j : X => (L j y z)) (e97 (1:X) x)))
theorem e11570 [Identities X] (x y z u : X) : (T (T (s (1:X) (s (1:X) (L x y z))) u) (s (1:X) x)) = (T (L x y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e11569 x y z))) (e63 (s (1:X) (s (1:X) (L x y z))) (s (1:X) x) u)))
theorem e11571 [Identities X] (x y z u w v5 v6 v7 : X) : (T (T (s (1:X) (s (1:X) (L x y z))) (T u ((s w v5)*v6))) (s (1:X) x)) = (T (L x y z) (T u (s v6 (s v5 (T w v7))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s (1:X) x))) (e11567 (s (1:X) (L x y z)) u v6 v5 w v7))) (e11570 x y z (T u (s v6 (s v5 (T w v7))))))
theorem e11572 [Identities X] (x y z u w v5 v6 v7 : X) : (T (L x y z) (T u (s w (s v5 (T v6 v7))))) = (T (L x y z) (T u ((s v6 v5)*w))) :=
  (Eq.trans (Eq.symm (e11571 x y z u v6 v5 w v7)) (e11570 x y z (T u ((s v6 v5)*w))))
theorem e11573 [Identities X] (x y z u : X) : (b (x*y) ((x*(y*z))*(K (s (1:X) u) u))) = ((L z y x)*(K (s (1:X) u) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*(y*z))*(K (s (1:X) u) u)))) (e3392 (x*y) (L z y x) u))) (e2214 x y z (K (s (1:X) u) u)))
theorem e11574 [Identities X] (x y z u : X) : (b (x*y) (x*((y*z)*(K (s (1:X) u) u)))) = ((L z y x)*(K (s (1:X) u) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e3393 x (y*z) u))) (e11573 x y z u))
theorem e11575 [Identities X] (x y z u : X) : (b (x*y) (x*(y*(z*(K (s (1:X) u) u))))) = ((L z y x)*(K (s (1:X) u) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (x*j))) (e3393 y z u))) (e11574 x y z u))
theorem e11576 [Identities X] (x y z u : X) : (L (x*(K (s (1:X) y) y)) z u) = ((L x z u)*(K (s (1:X) y) y)) :=
  (Eq.trans (e30 (x*(K (s (1:X) y) y)) z u) (e11575 u z x y))
theorem e11577 [Identities X] (x y z : X) : (K (s (1:X) x) (L x y z)) = (K (s (1:X) x) x) :=
  (e2 (L x y z) (K (s (1:X) x) x) (L (x*(K (s (1:X) x) x)) y z) (K (s (1:X) x) (L x y z)) (Eq.symm (e11576 x x y z)) (e2791 x y z (s (1:X) x)))
theorem e11578 [Identities X] (x y z u w : X) : (K (s (1:X) (L x y z)) (L x u w)) = (L (K (s (1:X) x) x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e11577 x u w))) (e3061 x (L x u w) y z)))
theorem e11579 [Identities X] (x y z u w : X) : (K (s (1:X) (L x y z)) (L x u w)) = (K (s (1:X) x) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e11578 x y z u w))) (e3434 x y z))
theorem e11580 [Identities X] (x y z : X) : ((L x y z)*(K (s (1:X) x) x)) = (s (1:X) (s (1:X) (L x y z))) :=
  (Eq.symm (Eq.trans (e4380 (1:X) (L x y z)) (congrArg (fun j : X => ((L x y z)*j)) (e11579 x y z y z))))
theorem e11581 [Identities X] (x y : X) : ((K x (s (1:X) x))*y) = (y*(K x (s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (1:X) x)))) (e3387 y x))) (e2544 y (s (1:X) x) x)))

end AimBound.Cert
