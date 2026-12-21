import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Support

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:43. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e0 (x y : X) : (T x y) = x → (K x y) = (1:X) :=
  tk
theorem e1 (x y : X) : (T x y) = x → (T y x) = y :=
  ts
theorem e2 (x y z u : X) : (x*y) = z → (x*u) = z → u = y :=
  fun h k => canL (k.trans h.symm)
theorem e3 (x y : X) : (x*(b x y)) = y :=
  mulB x y
theorem e4 (x y : X) : (b (x*y) (y*x)) = (K y x) :=
  rfl
theorem e5 (x y : X) : (K x y) = (b (y*x) (x*y)) :=
  (Eq.symm (e4 y x))
theorem e6 (x y : X) : ((x*y)*(K y x)) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e5 y x)))) (e3 (x*y) (y*x)))
theorem e7 (x y : X) : (x*(K (b y x) y)) = ((b y x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y x) y))) (e3 y x))) (e6 y (b y x)))
theorem e8 (x : X) : ((1:X)*x) = x :=
  oneM x
theorem e9 (x y : X) : (b x (x*y)) = y :=
  bMul x y
theorem e10 (x : X) : (b (1:X) x) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (1:X) j)) (e8 x))) (e9 (1:X) x))
theorem e11 (x : X) : (x*(1:X)) = x :=
  mulO x
theorem e12 (x y : X) : (b x (y*x)) = (T y x) :=
  rfl
theorem e13 (x y : X) : (T x y) = (b y (x*y)) :=
  (Eq.symm (e12 y x))
theorem e14 (x : X) : (T x x) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e13 x x))) (e9 x x))
theorem e15 (x y : X) : (s (x*y) y) = x :=
  sMul x y
theorem e16 (x y z u : X) : (x*y) = z → (u*y) = z → u = x :=
  fun h k => canR (k.trans h.symm)
theorem e17 (x y : X) : ((s x y)*y) = x :=
  mulS x y
theorem e18 (x y z : X) : (x*y) = (z*y) → x = z :=
  canR
theorem e19 (x y z : X) : (x*y) = z → (s z y) = x :=
  fun h1 => (e18 (s z y) y x (Eq.trans (e17 z y) (Eq.symm h1)))
omit [One X] [Laws X] in
theorem e20 (x y z : X) : x = y → (x*z) = (y*z) :=
  congrArg (fun j : X => j*z)
theorem e21 (x y z : X) : (((s x y)*y)*z) = (x*z) :=
  (e20 ((s x y)*y) x z (e17 x y))
theorem e22 (x y z : X) : (s (x*y) y) = ((s x z)*z) :=
  (e19 ((s x z)*z) y (x*y) (e21 x z y))
theorem e23 (x y : X) : (x*(T y x)) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e13 y x)))) (e3 x (y*x)))
theorem e24 (x y z : X) : (x*y) = (x*z) → y = z :=
  canL
theorem e25 (x y z : X) : (x*y) = (z*x) → (T z x) = y :=
  fun h1 => (e24 x (T z x) y (Eq.trans (e23 x z) (Eq.symm h1)))
theorem e26 (x y : X) : (b (x*(b x (1:X))) y) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e3 x (1:X))))) (e10 y))
theorem e27 (x : X) : (K (b x (1:X)) x) = ((b x (1:X))*x) :=
  (Eq.trans (e5 (b x (1:X)) x) (e26 x ((b x (1:X))*x)))
theorem e28 (x y : X) : (b ((s (1:X) x)*x) y) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e17 (1:X) x)))) (e10 y))
theorem e29 (x y z : X) : (b (x*y) (x*(y*z))) = (L z y x) :=
  rfl
theorem e30 (x y z : X) : (L x y z) = (b (z*y) (z*(y*x))) :=
  (Eq.symm (e29 z y x))
theorem e31 (x y : X) : ((s (1:X) x)*(x*y)) = (L y x (s (1:X) x)) :=
  (Eq.symm (Eq.trans (e30 y x (s (1:X) x)) (e28 x ((s (1:X) x)*(x*y)))))
theorem e32 (x y : X) : (L (T x y) y (s (1:X) y)) = ((s (1:X) y)*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) y)*j)) (e23 y x))) (e31 y (T x y))))
theorem e33 (x y z : X) : (b x (y*(b y (x*z)))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e3 y (x*z))))) (e9 x z))
theorem e34 (x y : X) : (b x (y*(b y x))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*(b y j)))) (e11 x))) (e33 x y (1:X)))
theorem e35 (x y : X) : (x*(b x y)) = (y*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e34 y x))) (e3 y (x*(b x y)))))
theorem e36 (x y z : X) : (x*(b x y)) = (y*(z*(b z (1:X)))) :=
  (Eq.trans (e35 x y) (congrArg (fun j : X => (y*j)) (Eq.symm (e3 z (1:X)))))
theorem e37 (x y z : X) : ((x*y)*(L z y x)) = (x*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e30 z y x)))) (e3 (x*y) (x*(y*z))))
theorem e38 (x y : X) : (L (b x (1:X)) x y) = (b (y*x) y) :=
  (e2 (y*x) (b (y*x) y) (y*(x*(b x (1:X)))) (L (b x (1:X)) x y) (e36 (y*x) y x) (e37 y x (b x (1:X))))
theorem e39 (x : X) : (L (b x (1:X)) x (s (1:X) x)) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e38 x (s (1:X) x)))) (e28 x (s (1:X) x)))
theorem e40 [Identities X] (x y z u : X) : (T (L x y z) u) = (L (T x u) y z) :=
  Identities.TL x y z u
theorem e41 [Identities X] (x y z u : X) : (L (T x y) z u) = (T (L x z u) y) :=
  (Eq.symm (e40 x z u y))
theorem e42 [Identities X] (x y : X) : (L (T (b x (1:X)) y) x (s (1:X) x)) = (T (s (1:X) x) y) :=
  (Eq.trans (e41 (b x (1:X)) y x (s (1:X) x)) (congrArg (fun j : X => (T j y)) (e39 x)))
theorem e43 (x y : X) : (T (s x y) y) = (b y x) :=
  (Eq.trans (e13 (s x y) y) (congrArg (fun j : X => (b y j)) (e17 x y)))
theorem e44 [Identities X] (x : X) : (L (T (b x (1:X)) x) x (s (1:X) x)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e42 x x))) (e43 (1:X) x))
theorem e45 [Identities X] (x : X) : ((s (1:X) x)*((b x (1:X))*x)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (e32 (b x (1:X)) x)) (e44 x))
theorem e46 [Identities X] (x : X) : ((s (1:X) x)*(K (b x (1:X)) x)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (Eq.symm (e27 x)))) (e45 x))
theorem e47 (x y z : X) : (s ((x*y)*z) (y*z)) = (R x y z) :=
  rfl
theorem e48 (x y z : X) : (R x y z) = (s ((x*y)*z) (y*z)) :=
  (Eq.symm (e47 x y z))
theorem e49 (x y z : X) : (R (s x y) y z) = (s (x*z) (y*z)) :=
  (Eq.trans (e48 (s x y) y z) (congrArg (fun j : X => (s (j*z) (y*z))) (e17 x y)))
theorem e50 (x : X) : (s x (1:X)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (1:X))) (e11 x))) (e15 x (1:X)))
theorem e51 (x y : X) : (s x ((s (1:X) y)*y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e17 (1:X) y)))) (e50 x))
theorem e52 (x y : X) : (R (s x (s (1:X) y)) (s (1:X) y) y) = (x*y) :=
  (Eq.trans (Eq.symm (Eq.symm (e49 x (s (1:X) y) y))) (e51 (x*y) y))
theorem e53 (x y : X) : (T (s (x*y) x) x) = y :=
  (e2 x y ((s (x*y) x)*x) (T (s (x*y) x) x) (Eq.symm (e17 (x*y) x)) (e23 x (s (x*y) x)))
theorem e54 [Identities X] (x y z u : X) : (T (R x y z) u) = (R (T x u) y z) :=
  Identities.TR x y z u
theorem e55 [Identities X] (x y z u : X) : (R (T x y) z u) = (T (R x z u) y) :=
  (Eq.symm (e54 x z u y))
theorem e56 [Identities X] (x y z u : X) : (x*(R (T y x) z u)) = ((R y z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e55 y x z u)))) (e23 x (R y z u)))
theorem e57 [Identities X] (x y z u : X) : ((R (s (x*y) x) z u)*x) = (x*(R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j z u))) (e53 x y))) (e56 x (s (x*y) x) z u)))
theorem e58 [Identities X] (x y z u : X) : (R (s (x*y) x) z u) = (s (x*(R y z u)) x) :=
  (Eq.symm (e19 (R (s (x*y) x) z u) x (x*(R y z u)) (e57 x y z u)))
theorem e59 [Identities X] (x y z : X) : (R (s (x*(s y (s (1:X) z))) x) (s (1:X) z) z) = (s (x*(y*z)) x) :=
  (Eq.trans (e58 x (s y (s (1:X) z)) (s (1:X) z) z) (congrArg (fun j : X => (s (x*j) x)) (e52 y z)))
theorem e60 (x y : X) : ((x*(s (1:X) y))*y) = (R x (s (1:X) y) y) :=
  (Eq.symm (Eq.trans (e48 x (s (1:X) y) y) (e51 ((x*(s (1:X) y))*y) y)))
theorem e61 (x y : X) : (s (R x (s (1:X) y) y) y) = (x*(s (1:X) y)) :=
  (e19 (x*(s (1:X) y)) y (R x (s (1:X) y) y) (e60 x y))
theorem e62 [Identities X] (x y z : X) : ((s (x*(s y (s (1:X) z))) x)*(s (1:X) z)) = (s (s (x*(y*z)) x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e59 x y z))) (e61 (s (x*(s y (s (1:X) z))) x) z)))
theorem e63 [Identities X] (x y z : X) : (T (T x y) z) = (T (T x z) y) :=
  Identities.TT x y z
theorem e64 [Identities X] (x y z : X) : (T (T (s (x*y) x) z) x) = (T y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e53 x y))) (e63 (s (x*y) x) x z)))
theorem e65 (x y : X) : (s (x*(T y x)) x) = y :=
  (Eq.symm (e16 (s (x*(T y x)) x) x (x*(T y x)) y (e17 (x*(T y x)) x) (Eq.symm (e23 x y))))
theorem e66 [Identities X] (x y z : X) : (s (x*(T y z)) x) = (T (s (x*y) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e64 x y z))) (e65 x (T (s (x*y) x) z)))
theorem e67 [Identities X] (x y z : X) : (T (s (x*(s y z)) x) z) = (s (x*(b z y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e43 y z))) (e66 x (s y z) z)))
theorem e68 [Identities X] (x y z : X) : ((s (x*(s y z)) x)*z) = (z*(s (x*(b z y)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e67 x y z))) (e23 z (s (x*(s y z)) x))))
theorem e69 [Identities X] (x y z : X) : ((s (1:X) x)*(s (y*(b (s (1:X) x) z)) y)) = (s (s (y*(z*x)) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e62 y z x)) (e68 y z (s (1:X) x))))
theorem e70 [Identities X] (x y : X) : ((s (1:X) x)*(s (y*(b (s (1:X) x) (1:X))) y)) = (s (s (y*x) y) x) :=
  (Eq.trans (e69 x y (1:X)) (congrArg (fun j : X => (s (s (y*j) y) x)) (e8 x)))
theorem e71 [Identities X] (x y z u : X) : ((s (x*(R (s y z) z u)) x)*(z*u)) = ((z*u)*(s (x*(b (z*u) (y*u))) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*j) x)*(z*u))) (Eq.symm (e49 y z u)))) (e68 x (y*u) (z*u)))
theorem e72 (x y z : X) : ((R x y z)*(y*z)) = ((x*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (Eq.symm (e48 x y z)))) (e17 ((x*y)*z) (y*z)))
theorem e73 [Identities X] (x y z u : X) : ((s (x*(R y z u)) x)*(z*u)) = (((s (x*y) x)*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e58 x y z u))) (e72 (s (x*y) x) z u))
theorem e74 [Identities X] (x y z u : X) : ((x*y)*(s (z*(b (x*y) (u*y))) z)) = (((s (z*(s u x)) z)*x)*y) :=
  (Eq.trans (Eq.symm (e71 z u x y)) (e73 z (s u x) x y))
theorem e75 [Identities X] (x y z u : X) : ((x*y)*(s (z*(b (x*y) (u*y))) z)) = ((x*(s (z*(b x u)) z))*y) :=
  (Eq.trans (e74 x y z u) (congrArg (fun j : X => (j*y)) (e68 z u x)))
theorem e76 [Identities X] (x y z : X) : ((x*y)*(s (z*(b (x*y) y)) z)) = ((x*(s (z*(b x (1:X))) z))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(s (z*(b (x*y) j)) z))) (e8 y))) (e75 x y z (1:X)))
theorem e77 [Identities X] (x y z u : X) : (x*(L (T y x) z u)) = ((L y z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e41 y x z u)))) (e23 x (L y z u)))
theorem e78 [Identities X] (x y z u : X) : ((L (s (x*y) x) z u)*x) = (x*(L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j z u))) (e53 x y))) (e77 x (s (x*y) x) z u)))
theorem e79 [Identities X] (x y z u : X) : (L (s (x*y) x) z u) = (s (x*(L y z u)) x) :=
  (Eq.symm (e19 (L (s (x*y) x) z u) x (x*(L y z u)) (e78 x y z u)))
theorem e80 [Identities X] (x y z : X) : (L (s (x*(b y (1:X))) x) y z) = (s (x*(b (z*y) z)) x) :=
  (Eq.trans (e79 x (b y (1:X)) y z) (congrArg (fun j : X => (s (x*j) x)) (e38 y z)))
theorem e81 [Identities X] (x y z : X) : ((x*y)*(s (z*(b (x*y) x)) z)) = (x*(y*(s (z*(b y (1:X))) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e80 z y x))) (e37 x y (s (z*(b y (1:X))) z)))
theorem e82 [Identities X] (x y : X) : ((x*(s (y*(b x (1:X))) y))*x) = (x*(x*(s (y*(b x (1:X))) y))) :=
  (Eq.trans (Eq.symm (e76 x x y)) (e81 x x y))
theorem e83 [Identities X] (x y : X) : ((s (1:X) x)*((s (1:X) x)*(s (y*(b (s (1:X) x) (1:X))) y))) = ((s (s (y*x) y) x)*(s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) x))) (e70 x y))) (e82 (s (1:X) x) y)))
theorem e84 [Identities X] (x y : X) : ((s (s (x*y) x) y)*(s (1:X) y)) = ((s (1:X) y)*(s (s (x*y) x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) y)*j)) (e70 y x))) (e83 y x)))
theorem e85 [Identities X] (x y : X) : (s ((s (1:X) x)*(s (s (y*x) y) x)) (s (1:X) x)) = (s (s (y*x) y) x) :=
  (e19 (s (s (y*x) y) x) (s (1:X) x) ((s (1:X) x)*(s (s (y*x) y) x)) (e84 y x))
theorem e86 (x y z : X) : (((s (s x y) z)*z)*y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e17 (s x y) z)))) (e17 x y))
theorem e87 (x y z : X) : (R (s (s x y) z) z y) = (s x (z*y)) :=
  (Eq.trans (e48 (s (s x y) z) z y) (congrArg (fun j : X => (s j (z*y))) (e86 x y z)))
theorem e88 [Identities X] (x y z u : X) : (R (s (x*(s (s y z) u)) x) u z) = (s (x*(s y (u*z))) x) :=
  (Eq.trans (e58 x (s (s y z) u) u z) (congrArg (fun j : X => (s (x*j) x)) (e87 y z u)))
theorem e89 [Identities X] (x y : X) : (R (s (s (x*y) x) y) y x) = (s ((s (1:X) y)*(s (x*y) (y*x))) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y x)) (e85 y x))) (e88 (s (1:X) y) (x*y) x y))
theorem e90 [Identities X] (x y : X) : (s ((s (1:X) x)*(s (y*x) (x*y))) (s (1:X) x)) = (s (y*x) (x*y)) :=
  (Eq.trans (Eq.symm (e89 y x)) (e87 (y*x) y x))
theorem e91 [Identities X] (x y : X) : (T (s (x*y) (y*x)) (y*x)) = (s ((s (1:X) y)*(b (y*x) (x*y))) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (y*x))) (e90 y x))) (e67 (s (1:X) y) (x*y) (y*x)))
theorem e92 [Identities X] (x y : X) : (s ((s (1:X) x)*(b (x*y) (y*x))) (s (1:X) x)) = (b (x*y) (y*x)) :=
  (Eq.trans (Eq.symm (e91 y x)) (e43 (y*x) (x*y)))
theorem e93 [Identities X] (x y : X) : (K x y) = (s ((s (1:X) y)*(b (y*x) (x*y))) (s (1:X) y)) :=
  (Eq.trans (e5 x y) (Eq.symm (e92 y x)))
theorem e94 [Identities X] (x y : X) : (s ((s (1:X) x)*(K y x)) (s (1:X) x)) = (K y x) :=
  (Eq.symm (Eq.trans (e93 y x) (congrArg (fun j : X => (s ((s (1:X) x)*j) (s (1:X) x))) (Eq.symm (e5 y x)))))
theorem e95 [Identities X] (x : X) : (s (b x (1:X)) (s (1:X) x)) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (1:X) x))) (e46 x))) (e94 x (b x (1:X))))
theorem e96 [Identities X] (x : X) : (s (b x (1:X)) (s (1:X) x)) = ((b x (1:X))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e95 x))) (e27 x))
theorem e97 (x y : X) : (b (s x y) x) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e17 x y))) (e9 (s x y) y))
theorem e98 [Identities X] (x y z : X) : (s (T (R x (s (1:X) y) y) z) y) = ((T x z)*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e55 x z (s (1:X) y) y))) (e61 (T x z) y))
theorem e99 [Identities X] (x y z : X) : (x*(T (T y x) z)) = ((T y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e63 y z x))) (e23 x (T y z)))
theorem e100 [Identities X] (x y z : X) : ((T (s x y) z)*y) = (y*(T (b y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(T j z))) (e43 x y))) (e99 y (s x y) z)))
theorem e101 [Identities X] (x y z : X) : (s (T (R (s x (s (1:X) y)) (s (1:X) y) y) z) y) = ((s (1:X) y)*(T (b (s (1:X) y) x) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e98 (s x (s (1:X) y)) y z))) (e100 x (s (1:X) y) z))
theorem e102 [Identities X] (x y z : X) : ((s (1:X) x)*(T (b (s (1:X) x) y) z)) = (s (T (y*x) z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j z) x)) (e52 y x))) (e101 y x z)))
theorem e103 [Identities X] (x y : X) : ((s (1:X) x)*(T (b (s (1:X) x) (1:X)) y)) = (s (T x y) x) :=
  (Eq.trans (e102 x (1:X) y) (congrArg (fun j : X => (s (T j y) x)) (e8 x)))
theorem e104 [Identities X] (x y : X) : ((s (1:X) x)*(T x y)) = (s (T x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*(T j y))) (e97 (1:X) x))) (e103 x y))
theorem e105 [Identities X] (x y : X) : (s (T (s x y) y) (s x y)) = ((s (1:X) (s x y))*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (s x y))*j)) (e43 x y))) (e104 (s x y) y)))
theorem e106 [Identities X] (x y : X) : ((s (1:X) (s x y))*(b y x)) = (s (b y x) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s x y))) (e43 x y))) (e105 x y)))
theorem e107 [Identities X] (x : X) : ((s (1:X) (s (1:X) x))*(b x (1:X))) = ((b x (1:X))*x) :=
  (Eq.trans (e106 (1:X) x) (e96 x))
theorem e108 [Identities X] (x : X) : (T (s (1:X) (s (1:X) x)) (b x (1:X))) = x :=
  (e25 (b x (1:X)) x (s (1:X) (s (1:X) x)) (Eq.symm (e107 x)))
theorem e109 [Identities X] (x y : X) : (b (b x y) (s (b x y) (s y x))) = (T (s (1:X) (s y x)) (b x y)) :=
  (Eq.symm (Eq.trans (e13 (s (1:X) (s y x)) (b x y)) (congrArg (fun j : X => (b (b x y) j)) (e106 y x))))
theorem e110 (x y : X) : (L (b x (1:X)) x (s y x)) = (b y (s y x)) :=
  (Eq.trans (e38 x (s y x)) (congrArg (fun j : X => (b j (s y x))) (e17 y x)))
theorem e111 (x y : X) : (x*(1:X)) = y → x = y :=
  fun h1 => (e18 x (1:X) y (Eq.trans h1 (Eq.symm (e11 y))))
theorem e112 (x y z : X) : (x*(y*(b y (1:X)))) = z → x = z :=
  fun h1 => (e111 x z (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e3 y (1:X)))) h1))
theorem e113 (x y : X) : ((x*y)*(L (b y (1:X)) y x)) = x :=
  (Eq.symm (e112 x y ((x*y)*(L (b y (1:X)) y x)) (Eq.symm (e37 x y (b y (1:X))))))
theorem e114 (x y : X) : (b x ((L (b y (1:X)) y x)*(x*y))) = (K (L (b y (1:X)) y x) (x*y)) :=
  (Eq.symm (Eq.trans (e5 (L (b y (1:X)) y x) (x*y)) (congrArg (fun j : X => (b j ((L (b y (1:X)) y x)*(x*y)))) (e113 x y))))
theorem e115 (x y : X) : (b (s x y) ((L (b y (1:X)) y (s x y))*((s x y)*y))) = (K (b x (s x y)) ((s x y)*y)) :=
  (Eq.trans (e114 (s x y) y) (congrArg (fun j : X => (K j ((s x y)*y))) (e110 y x)))
theorem e116 (x y : X) : (b (s x y) ((L (b y (1:X)) y (s x y))*x)) = (K (b x (s x y)) ((s x y)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) ((L (b y (1:X)) y (s x y))*j))) (e17 x y))) (e115 x y))
theorem e117 (x y z : X) : (x*y) = z → (b x z) = y :=
  fun h1 => (e24 x (b x z) y (Eq.trans (e3 x z) (Eq.symm h1)))
theorem e118 (x y z : X) : (x*(L y z (s x z))) = ((s x z)*(z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y z (s x z)))) (e17 x z))) (e37 (s x z) z y))
theorem e119 [Identities X] (x y z : X) : ((s x y)*(y*(T z x))) = ((L z y (s x y))*x) :=
  (Eq.trans (Eq.symm (e118 x (T z x) y)) (e77 x z y (s x y)))
theorem e120 [Identities X] (x y z : X) : (b (s x y) ((L z y (s x y))*x)) = (y*(T z x)) :=
  (e117 (s x y) (y*(T z x)) ((L z y (s x y))*x) (e119 x y z))
theorem e121 [Identities X] (x y : X) : (K (b x (s x y)) ((s x y)*y)) = (y*(T (b y (1:X)) x)) :=
  (Eq.trans (Eq.symm (e116 x y)) (e120 x y (b y (1:X))))
theorem e122 [Identities X] (x y : X) : (K (b x (s x y)) x) = (y*(T (b y (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (s x y)) j)) (e17 x y))) (e121 x y))
theorem e123 [Identities X] (x y : X) : (K (b x (s x (s (1:X) y))) x) = (s (T y x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e122 x (s (1:X) y)))) (e103 y x))
theorem e124 [Identities X] (x : X) : (K (T (s (1:X) (s (1:X) x)) (b x (1:X))) (b x (1:X))) = (s (T x (b x (1:X))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b x (1:X)))) (e109 x (1:X)))) (e123 (b x (1:X)) x))
theorem e125 [Identities X] (x : X) : (s (T x (b x (1:X))) x) = (K x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b x (1:X)))) (e108 x))) (e124 x)))
theorem e126 (x y : X) : (T (s x (s x y)) (s x y)) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e43 x (s x y)))) (e97 x y))
theorem e127 [Identities X] (x y : X) : (T (T (s (1:X) (s (1:X) x)) y) (b x (1:X))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e108 x))) (e63 (s (1:X) (s (1:X) x)) (b x (1:X)) y)))
theorem e128 [Identities X] (x : X) : (T x (s (1:X) x)) = (T x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e126 (1:X) x))) (e127 x (s (1:X) x))))
theorem e129 (x y : X) : ((s x y)*y) = (x*(1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e97 x y))) (e35 (s x y) x))
theorem e130 (x y z : X) : ((s x y)*y) = (z*(b z x)) :=
  (Eq.symm (Eq.trans (e35 z x) (Eq.symm (e129 x y))))
theorem e131 (x y z : X) : ((s x y)*y) = (((s (1:X) z)*z)*x) :=
  (Eq.trans (e130 x y ((s (1:X) z)*z)) (congrArg (fun j : X => (((s (1:X) z)*z)*j)) (e28 z x)))
theorem e132 (x y z u : X) : (((s (1:X) x)*x)*y) = (z*u) → (s y u) = z :=
  fun h1 => (e18 (s y u) u z (Eq.trans (e131 y u x) h1))
theorem e133 [Identities X] (x y z u : X) : (T (R (s x y) z u) y) = (R (b y x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e43 x y))) (e55 (s x y) y z u)))
theorem e134 [Identities X] (x y z : X) : (T (s (x*y) (z*y)) z) = (R (b z x) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e49 x z y))) (e133 x z z y))
theorem e135 [Identities X] (x y z : X) : (R x y z) = (T (s ((y*x)*z) (y*z)) y) :=
  (Eq.symm (Eq.trans (e134 (y*x) z y) (congrArg (fun j : X => (R j y z)) (e9 y x))))
theorem e136 [Identities X] (x y : X) : (T (R x y x) (y*x)) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (y*x))) (Eq.symm (e135 x y x)))) (e64 (y*x) x y))
theorem e137 [Identities X] (x y : X) : (R (T x (y*x)) y x) = (T x y) :=
  (Eq.trans (e55 x (y*x) y x) (e136 x y))
theorem e138 [Identities X] (x y z : X) : ((x*y)*(R (T z (x*y)) x y)) = ((z*x)*y) :=
  (Eq.trans (Eq.symm (Eq.symm (e56 (x*y) z x y))) (e72 z x y))
theorem e139 [Identities X] (x y : X) : ((x*y)*(T y x)) = ((y*x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e137 y x))) (e138 x y y))
theorem e140 [Identities X] (x : X) : (s (T x (s (1:X) x)) x) = (x*(s (1:X) x)) :=
  (e132 x (T x (s (1:X) x)) (x*(s (1:X) x)) x (e139 (s (1:X) x) x))
theorem e141 (x : X) : (K x (s (1:X) x)) = (x*(s (1:X) x)) :=
  (Eq.trans (e5 x (s (1:X) x)) (e28 x (x*(s (1:X) x))))
theorem e142 [Identities X] (x : X) : (s (T x (s (1:X) x)) x) = (K x (s (1:X) x)) :=
  (Eq.symm (Eq.trans (e141 x) (Eq.symm (e140 x))))
theorem e143 [Identities X] (x : X) : (s (T x (b x (1:X))) x) = (K x (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e128 x))) (e142 x))
theorem e144 [Identities X] (x : X) : (K x (s (1:X) x)) = (K x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e125 x)) (e143 x)))
theorem e145 (x y : X) : (T x (b x y)) = (b (b x y) y) :=
  (Eq.trans (e13 x (b x y)) (congrArg (fun j : X => (b (b x y) j)) (e3 x y)))
theorem e146 (x y : X) : (T (s x y) (b (s x y) x)) = (b y x) :=
  (Eq.trans (e145 (s x y) x) (congrArg (fun j : X => (b j x)) (e97 x y)))
theorem e147 [Identities X] (x : X) : (K (s (1:X) x) (s (1:X) (s (1:X) x))) = (s (b x (1:X)) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (1:X) x))) (e146 (1:X) x))) (e143 (s (1:X) x))))
theorem e148 [Identities X] (x : X) : (K (s (1:X) x) (s (1:X) (s (1:X) x))) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e147 x))) (e95 x))
theorem e149 [Identities X] (x : X) : (K (s (1:X) x) (b (s (1:X) x) (1:X))) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (e144 (s (1:X) x))) (e148 x))
theorem e150 (x y z u : X) : (x*(y*(b y (1:X)))) = (z*u) → (b z x) = u :=
  fun h1 => (e24 z (b z x) u (Eq.trans (e36 z x y) h1))
theorem e151 (x y z : X) : (b (x*y) (x*(z*y))) = (L (T z y) y x) :=
  (Eq.symm (Eq.trans (e30 (T z y) y x) (congrArg (fun j : X => (b (x*y) (x*j))) (e23 y z))))
theorem e152 (x y : X) : (L (T x y) y x) = (T x (x*y)) :=
  (Eq.symm (Eq.trans (e13 x (x*y)) (e151 x y x)))
theorem e153 [Identities X] (x y z u : X) : ((x*y)*(T (L z y x) u)) = (x*(y*(T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e41 z u y x))) (e37 x y (T z u)))
theorem e154 [Identities X] (x y z : X) : ((x*y)*(T (T x (x*y)) z)) = (x*(y*(T (T x y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(T j z))) (e152 x y))) (e153 x y (T x y) z))
theorem e155 [Identities X] (x y z : X) : (x*(y*(T (T x y) z))) = ((T x z)*(x*y)) :=
  (Eq.trans (Eq.symm (e154 x y z)) (e99 (x*y) x z))
theorem e156 [Identities X] (x y z : X) : ((T x y)*(x*z)) = (x*((T x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e99 z x y))) (e155 x z y)))
theorem e157 [Identities X] (x y z : X) : ((s x y)*((T (s x y) y)*z)) = ((b y x)*((s x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((s x y)*z))) (e43 x y))) (e156 (s x y) y z)))
theorem e158 [Identities X] (x y z : X) : ((b (s x y) x)*((s x (s x y))*z)) = ((s x (s x y))*(y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (s x y))*(j*z))) (e126 x y))) (e157 x (s x y) z)))
theorem e159 [Identities X] (x y z : X) : ((s x (s x y))*(y*z)) = (y*((s x (s x y))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((s x (s x y))*z))) (e97 x y))) (e158 x y z)))
theorem e160 [Identities X] (x y : X) : ((s x (s x y))*(b y (1:X))) = (b y (s x (s x y))) :=
  (Eq.symm (e150 (s x (s x y)) y y ((s x (s x y))*(b y (1:X))) (e159 x y (b y (1:X)))))
theorem e161 [Identities X] (x : X) : (s (b x (1:X)) (s (1:X) x)) = (b x (s (1:X) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (e106 (1:X) x)) (e160 (1:X) x))
theorem e162 [Identities X] (x : X) : (b x (s (1:X) (s (1:X) x))) = (K (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e95 x)) (e161 x)))
theorem e163 [Identities X] (x : X) : (x*(K (b x (1:X)) x)) = (s (1:X) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e162 x))) (e3 x (s (1:X) (s (1:X) x))))
theorem e164 (x y : X) : (L (b (b x y) (1:X)) (b x y) x) = (b y x) :=
  (Eq.trans (e38 (b x y) x) (congrArg (fun j : X => (b j x)) (e3 x y)))
theorem e165 (x y : X) : (s x (b y x)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y x))) (e3 y x))) (e15 y (b y x)))
theorem e166 [Identities X] (x : X) : (K x (b x (1:X))) = (x*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (e144 x)) (e141 x))
theorem e167 [Identities X] (x y z u w : X) : (L (R x y z) u w) = (R (L x u w) y z) :=
  Identities.LR x y z u w
theorem e168 [Identities X] (x y z u w : X) : (R (L x y z) u w) = (L (R x u w) y z) :=
  (Eq.symm (e167 x u w y z))
theorem e169 [Identities X] (x y z u w : X) : ((L (R x y z) u w)*(y*z)) = (((L x u w)*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e168 x u w y z))) (e72 (L x u w) y z))
theorem e170 [Identities X] (x y z u w : X) : ((L (s (x*y) (z*y)) u w)*(z*y)) = (((L (s x z) u w)*z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j u w)*(z*y))) (e49 x z y))) (e169 (s x z) z y u w))
theorem e171 [Identities X] (x y z u : X) : (((L (s (x*y) x) z u)*x)*y) = ((x*y)*(L y z u)) :=
  (Eq.trans (Eq.symm (e170 (x*y) y x z u)) (e78 (x*y) y z u))
theorem e172 [Identities X] (x y z u : X) : ((x*(L y z u))*y) = ((x*y)*(L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e78 x y z u))) (e171 x y z u))
theorem e173 [Identities X] (x y z : X) : ((s (1:X) x)*(L x y z)) = (s (L x y z) x) :=
  (e16 (s (L x y z) x) x (((s (1:X) x)*x)*(L x y z)) ((s (1:X) x)*(L x y z)) (e131 (L x y z) x x) (e172 (s (1:X) x) x y z))
theorem e174 [Identities X] (x y z : X) : ((T (s (x*y) x) z)*x) = (x*(T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T j z))) (e53 x y))) (e99 x (s (x*y) x) z)))
theorem e175 [Identities X] (x y : X) : (x*(T y (y*x))) = ((L y x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e152 y x))) (e77 x y x y))
theorem e176 [Identities X] (x y : X) : (T (s (x*y) x) (y*x)) = (L y x y) :=
  (Eq.symm (e16 (T (s (x*y) x) (y*x)) x (x*(T y (y*x))) (L y x y) (e174 x y (y*x)) (Eq.symm (e175 x y))))
theorem e177 [Identities X] (x y z : X) : (T (s ((L x y z)*(s (1:X) x)) (L x y z)) (s (L x y z) x)) = (L (s (1:X) x) (L x y z) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s ((L x y z)*(s (1:X) x)) (L x y z)) j)) (e173 x y z))) (e176 (L x y z) (s (1:X) x)))
theorem e178 [Identities X] (x y z u : X) : ((L (s x y) z u)*y) = (y*(L (b y x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(L j z u))) (e43 x y))) (e77 y (s x y) z u)))
theorem e179 (x y z : X) : (R (s x (s y z)) (s y z) z) = (s (x*z) y) :=
  (Eq.trans (e49 x (s y z) z) (congrArg (fun j : X => (s (x*z) j)) (e17 y z)))
theorem e180 [Identities X] (x y z u w : X) : (((L (s x (s y z)) u w)*(s y z))*z) = ((L (s (x*z) y) u w)*((s y z)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j u w)*((s y z)*z))) (e179 x y z))) (e169 (s x (s y z)) (s y z) z u w)))
theorem e181 [Identities X] (x y z u w : X) : (((L (s x (s y z)) u w)*(s y z))*z) = ((L (s (x*z) y) u w)*y) :=
  (Eq.trans (e180 x y z u w) (congrArg (fun j : X => ((L (s (x*z) y) u w)*j)) (e17 y z)))
theorem e182 [Identities X] (x y z u w : X) : (((L (s x (s y z)) u w)*(s y z))*z) = (y*(L (b y (x*z)) u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e181 x y z u w))) (e178 (x*z) y u w))
theorem e183 [Identities X] (x y z u w : X) : (((s x y)*(L (b (s x y) z) u w))*y) = (x*(L (b x (z*y)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e178 z (s x y) u w))) (e182 z x y u w))
theorem e184 [Identities X] (x y z u w : X) : (s (x*(L (b x (y*z)) u w)) z) = ((s x z)*(L (b (s x z) y) u w)) :=
  (e19 ((s x z)*(L (b (s x z) y) u w)) z (x*(L (b x (y*z)) u w)) (e183 x z y u w))
theorem e185 [Identities X] (x y z u : X) : ((s x y)*(L (b (s x y) x) z u)) = (s (x*(L y z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(L j z u)) y)) (e9 x y))) (e184 x x y z u)))
theorem e186 [Identities X] (x y z : X) : ((s (1:X) x)*(L (b (s (1:X) x) (1:X)) y z)) = (s (L x y z) x) :=
  (Eq.trans (e185 (1:X) x y z) (congrArg (fun j : X => (s j x)) (e8 (L x y z))))
theorem e187 [Identities X] (x y z u w : X) : ((x*y)*(L (b (x*y) (z*y)) u w)) = (((L (s z x) u w)*x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e170 z y x u w)) (e178 (z*y) (x*y) u w)))
theorem e188 [Identities X] (x y z u w : X) : ((x*y)*(L (b (x*y) (z*y)) u w)) = ((x*(L (b x z) u w))*y) :=
  (Eq.trans (e187 x y z u w) (congrArg (fun j : X => (j*y)) (e178 z x u w)))
theorem e189 [Identities X] (x y z u : X) : ((x*y)*(L (b (x*y) y) z u)) = ((x*(L (b x (1:X)) z u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(L (b (x*y) j) z u))) (e8 y))) (e188 x y (1:X) z u))
theorem e190 [Identities X] (x y z u w : X) : (L (L x y z) u w) = (L (L x u w) y z) :=
  Identities.LL x y z u w
theorem e191 [Identities X] (x y z u : X) : (L (L (b x (1:X)) y z) x u) = (L (b (u*x) u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e38 x u))) (e190 (b x (1:X)) x u y z)))
theorem e192 [Identities X] (x y z u : X) : ((x*y)*(L (b (x*y) x) z u)) = (x*(y*(L (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e191 y z u x))) (e37 x y (L (b y (1:X)) z u)))
theorem e193 [Identities X] (x y z : X) : ((x*(L (b x (1:X)) y z))*x) = (x*(x*(L (b x (1:X)) y z))) :=
  (Eq.trans (Eq.symm (e189 x x y z)) (e192 x x y z))
theorem e194 [Identities X] (x y z : X) : (T x (x*(L (b x (1:X)) y z))) = x :=
  (e25 (x*(L (b x (1:X)) y z)) x x (e193 x y z))
theorem e195 [Identities X] (x y z : X) : (T (s (1:X) x) (s (L x y z) x)) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) x) j)) (e186 x y z))) (e194 (s (1:X) x) y z))
theorem e196 [Identities X] (x y z u : X) : (T (s (x*(s (1:X) y)) x) (s (L y z u) y)) = (s (x*(s (1:X) y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e195 y z u))) (e66 x (s (1:X) y) (s (L y z u) y))))
theorem e197 [Identities X] (x y z : X) : (s ((L x y z)*(s (1:X) x)) (L x y z)) = (L (s (1:X) x) (L x y z) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e177 x y z)) (e196 (L x y z) x y z)))
theorem e198 [Identities X] (x y z : X) : (x*(s ((L x y z)*(b x (1:X))) (L x y z))) = ((L (s (1:X) x) (L x y z) (s (1:X) x))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e197 x y z))) (e68 (L x y z) (1:X) x)))
theorem e199 [Identities X] (x y z : X) : (x*(s ((L x y z)*(b x (1:X))) (L x y z))) = (x*(L (b x (1:X)) (L x y z) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e198 x y z))) (e178 (1:X) x (L x y z) (s (1:X) x)))
theorem e200 [Identities X] (x y z : X) : (s (s (L x y z) x) (L x y z)) = (s (1:X) x) :=
  (e19 (s (1:X) x) (L x y z) (s (L x y z) x) (e173 x y z))
theorem e201 [Identities X] (x y z : X) : (L (s (x*(b y (1:X))) x) y (s z y)) = (s (x*(b z (s z y))) x) :=
  (Eq.trans (e79 x (b y (1:X)) y (s z y)) (congrArg (fun j : X => (s (x*j) x)) (e110 y z)))
theorem e202 [Identities X] (x y z : X) : ((s x y)*(y*(s (z*(b y (1:X))) z))) = (x*(s (z*(b x (s x y))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e201 z y x))) (e118 x (s (z*(b y (1:X))) z) y)))
theorem e203 [Identities X] (x y z : X) : (b (s x y) (x*(s (z*(b x (s x y))) z))) = (y*(s (z*(b y (1:X))) z)) :=
  (e117 (s x y) (y*(s (z*(b y (1:X))) z)) (x*(s (z*(b x (s x y))) z)) (e202 x y z))
theorem e204 [Identities X] (x y : X) : (b (s x y) (x*(s (s x y) x))) = (y*(s (x*(b y (1:X))) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (x*(s j x)))) (e3 x (s x y)))) (e203 x y x))
theorem e205 (x y : X) : (b x (y*(s x y))) = (K y (s x y)) :=
  (Eq.symm (Eq.trans (e5 y (s x y)) (congrArg (fun j : X => (b j (y*(s x y)))) (e17 x y))))
theorem e206 [Identities X] (x y : X) : (K x (s (s x y) x)) = (y*(s (x*(b y (1:X))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e204 x y)) (e205 (s x y) x)))
theorem e207 [Identities X] (x y z : X) : (x*(s ((L x y z)*(b x (1:X))) (L x y z))) = (K (L x y z) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) j)) (e200 x y z))) (e206 (L x y z) x)))
theorem e208 [Identities X] (x y z : X) : (x*(L (b x (1:X)) (L x y z) (s (1:X) x))) = (K (L x y z) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (e199 x y z)) (e207 x y z))
theorem e209 (x y z : X) : (L (b x y) x z) = (b (z*x) (z*y)) :=
  (Eq.trans (e30 (b x y) x z) (congrArg (fun j : X => (b (z*x) (z*j))) (e3 x y)))
theorem e210 [Identities X] (x y z u : X) : (L (b (L x y z) u) (L x y z) (s (1:X) x)) = (b (s (L x y z) x) ((s (1:X) x)*u)) :=
  (Eq.trans (e209 (L x y z) u (s (1:X) x)) (congrArg (fun j : X => (b j ((s (1:X) x)*u))) (e173 x y z)))
theorem e211 (x y z : X) : (x*(y*(b y (b x z)))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e3 y (b x z))))) (e3 x z))
theorem e212 (x y z : X) : (L (b x (b y z)) x y) = (b (y*x) z) :=
  (Eq.trans (e30 (b x (b y z)) x y) (congrArg (fun j : X => (b (y*x) j)) (e211 y x z)))
theorem e213 [Identities X] (x y z u w : X) : ((x*y)*(L (L z y x) u w)) = (x*(y*(L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e190 z u w y x))) (e37 x y (L z u w)))
theorem e214 [Identities X] (x y z u w : X) : ((x*y)*(L (b (x*y) z) u w)) = (x*(y*(L (b y (b x z)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(L j u w))) (e212 y x z))) (e213 x y (b y (b x z)) u w))
theorem e215 (x y z : X) : (L (b (b x y) z) (b x y) x) = (b y (x*z)) :=
  (Eq.trans (e209 (b x y) z x) (congrArg (fun j : X => (b j (x*z))) (e3 x y)))
theorem e216 [Identities X] (x y z u w : X) : (L (L (b (b x y) z) u w) (b x y) x) = (L (b y (x*z)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e215 x y z))) (e190 (b (b x y) z) (b x y) x u w)))
theorem e217 (x y z : X) : (x*(L y (b z x) z)) = (z*((b z x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y (b z x) z))) (e3 z x))) (e37 z (b z x) y))
theorem e218 [Identities X] (x y z u w : X) : (x*((b x y)*(L (b (b x y) z) u w))) = (y*(L (b y (x*z)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e216 x y z u w))) (e217 y (L (b (b x y) z) u w) x)))
theorem e219 [Identities X] (x y z u w : X) : (b x (y*(L (b y (x*z)) u w))) = ((b x y)*(L (b (b x y) z) u w)) :=
  (e117 x ((b x y)*(L (b (b x y) z) u w)) (y*(L (b y (x*z)) u w)) (e218 x y z u w))
theorem e220 [Identities X] (x y z u : X) : ((b x y)*(L (b (b x y) (1:X)) z u)) = (b x (y*(L (b y x) z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*(L (b y j) z u)))) (e11 x))) (e219 x y (1:X) z u)))
theorem e221 [Identities X] (x y z u w : X) : (b (x*y) ((x*(y*z))*(L (b (x*(y*z)) (x*y)) u w))) = ((L z y x)*(L (b (b (x*y) (x*(y*z))) (1:X)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (b (x*y) (x*(y*z))) (1:X)) u w))) (Eq.symm (e30 z y x)))) (e220 (x*y) (x*(y*z)) u w)))
theorem e222 [Identities X] (x y z u w : X) : (b (x*y) ((x*(y*z))*(L (b (x*(y*z)) (x*y)) u w))) = ((L z y x)*(L (b (L z y x) (1:X)) u w)) :=
  (Eq.trans (e221 x y z u w) (congrArg (fun j : X => ((L z y x)*(L (b j (1:X)) u w))) (Eq.symm (e30 z y x))))
theorem e223 [Identities X] (x y z u w : X) : (b (x*y) (x*((y*z)*(L (b (y*z) (b x (x*y))) u w)))) = ((L z y x)*(L (b (L z y x) (1:X)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e214 x (y*z) (x*y) u w))) (e222 x y z u w))
theorem e224 [Identities X] (x y z u w : X) : (b (x*y) (x*((y*z)*(L (b (y*z) y) u w)))) = ((L z y x)*(L (b (L z y x) (1:X)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (x*((y*z)*(L (b (y*z) j) u w))))) (e9 x y))) (e223 x y z u w))
theorem e225 [Identities X] (x y z u w : X) : (b (x*y) (x*(y*(z*(L (b z (1:X)) u w))))) = ((L z y x)*(L (b (L z y x) (1:X)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (x*j))) (e192 y z u w))) (e224 x y z u w))
theorem e226 [Identities X] (x y z u w : X) : ((L x y z)*(L (b (L x y z) (1:X)) u w)) = (L (x*(L (b x (1:X)) u w)) y z) :=
  (Eq.symm (Eq.trans (e30 (x*(L (b x (1:X)) u w)) y z) (e225 z y x u w)))
theorem e227 [Identities X] (x y z : X) : ((L x y z)*(b (s (L x y z) x) ((s (1:X) x)*(1:X)))) = (L (x*(L (b x (1:X)) (L x y z) (s (1:X) x))) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e210 x y z (1:X)))) (e226 x y z (L x y z) (s (1:X) x)))
theorem e228 [Identities X] (x y z : X) : (L (x*(L (b x (1:X)) (L x y z) (s (1:X) x))) y z) = ((L x y z)*(b (s (L x y z) x) (s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*(b (s (L x y z) x) j))) (e11 (s (1:X) x)))) (e227 x y z)))
theorem e229 [Identities X] (x y z : X) : ((L x y z)*(b (s (L x y z) x) (s (1:X) x))) = (L (K (L x y z) (s (1:X) x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e208 x y z))) (e228 x y z)))
theorem e230 (x y z u : X) : ((x*y)*z) = (x*(y*u)) → (L u y x) = z :=
  fun h1 => (e24 (x*y) (L u y x) z (Eq.trans (e37 x y u) (Eq.symm h1)))
theorem e231 [Identities X] (x y z u : X) : ((x*(y*z))*(s (u*(b ((x*y)*(L z y x)) (x*y))) u)) = ((x*y)*((L z y x)*(s (u*(b (L z y x) (1:X))) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (u*(b ((x*y)*(L z y x)) (x*y))) u))) (e37 x y z))) (e81 (x*y) (L z y x) u))
theorem e232 [Identities X] (x y z u : X) : ((x*(y*z))*(s (u*(b (x*(y*z)) (x*y))) u)) = ((x*y)*((L z y x)*(s (u*(b (L z y x) (1:X))) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*z))*(s (u*(b j (x*y))) u))) (e37 x y z))) (e231 x y z u))
theorem e233 [Identities X] (x y z u : X) : ((x*y)*(s (z*(L u y x)) z)) = (x*(y*(s (z*u) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e79 z u y x))) (e37 x y (s (z*u) z)))
theorem e234 [Identities X] (x y z u : X) : ((x*y)*(s (z*(b (x*y) (x*u))) z)) = (x*(y*(s (z*(b y u)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(s (z*j) z))) (e209 y u x))) (e233 x y z (b y u)))
theorem e235 [Identities X] (x y z u : X) : ((x*y)*((L z y x)*(s (u*(b (L z y x) (1:X))) u))) = (x*((y*z)*(s (u*(b (y*z) y)) u))) :=
  (Eq.trans (Eq.symm (e232 x y z u)) (e234 x (y*z) u y))
theorem e236 [Identities X] (x y z u : X) : ((x*y)*((L z y x)*(s (u*(b (L z y x) (1:X))) u))) = (x*(y*(z*(s (u*(b z (1:X))) u)))) :=
  (Eq.trans (e235 x y z u) (congrArg (fun j : X => (x*j)) (e81 y z u)))
theorem e237 [Identities X] (x y z u : X) : ((L x y z)*(s (u*(b (L x y z) (1:X))) u)) = (L (x*(s (u*(b x (1:X))) u)) y z) :=
  (Eq.symm (e230 z y ((L x y z)*(s (u*(b (L x y z) (1:X))) u)) (x*(s (u*(b x (1:X))) u)) (e236 z y x u)))
theorem e238 [Identities X] (x y z : X) : (L (x*(s ((L x y z)*(b x (1:X))) (L x y z))) y z) = ((L x y z)*(s (1:X) (L x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*(s j (L x y z)))) (e3 (L x y z) (1:X)))) (e237 x y z (L x y z))))
theorem e239 [Identities X] (x y z : X) : (L (x*(s ((L x y z)*(b x (1:X))) (L x y z))) y z) = (K (L x y z) (b (L x y z) (1:X))) :=
  (Eq.symm (Eq.trans (e166 (L x y z)) (Eq.symm (e238 x y z))))
theorem e240 [Identities X] (x y z : X) : (L (K (L x y z) (s (1:X) x)) y z) = (K (L x y z) (b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e207 x y z))) (e239 x y z))
theorem e241 [Identities X] (x y z : X) : ((L x y z)*(b (s (L x y z) x) (s (1:X) x))) = (K (L x y z) (b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e229 x y z))) (e240 x y z))
theorem e242 [Identities X] (x y z : X) : (b (s (L x y z) x) (s (1:X) x)) = (s (1:X) (L x y z)) :=
  (e2 (L x y z) (s (1:X) (L x y z)) (K (L x y z) (b (L x y z) (1:X))) (b (s (L x y z) x) (s (1:X) x)) (Eq.symm (e166 (L x y z))) (e241 x y z))
theorem e243 (x : X) : (b x x) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e11 x))) (e9 x (1:X)))
theorem e244 (x y : X) : (L (b (b x (1:X)) y) (b x (1:X)) x) = (x*y) :=
  (Eq.trans (Eq.symm (Eq.symm (e209 (b x (1:X)) y x))) (e26 x (x*y)))
theorem e245 [Identities X] (x y z : X) : (L (T (b (b x (1:X)) y) z) (b x (1:X)) x) = (T (x*y) z) :=
  (Eq.trans (e41 (b (b x (1:X)) y) z (b x (1:X)) x) (congrArg (fun j : X => (T j z)) (e244 x y)))
theorem e246 (x y : X) : (x*((b x (1:X))*y)) = (L y (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (e30 y (b x (1:X)) x) (e26 x (x*((b x (1:X))*y)))))
theorem e247 (x y : X) : (b x (L y (b x (1:X)) x)) = ((b x (1:X))*y) :=
  (e117 x ((b x (1:X))*y) (L y (b x (1:X)) x) (e246 x y))
theorem e248 [Identities X] (x y z : X) : ((b x (1:X))*(T (b (b x (1:X)) y) z)) = (b x (T (x*y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e245 x y z))) (e247 x (T (b (b x (1:X)) y) z))))
theorem e249 [Identities X] (x y : X) : ((b x (1:X))*(T (b (b x (1:X)) (1:X)) y)) = (b x (T x y)) :=
  (Eq.trans (e248 x (1:X) y) (congrArg (fun j : X => (b x (T j y))) (e11 x)))
theorem e250 [Identities X] (x y z : X) : (T (b (x*y) x) z) = (L (T (b y (1:X)) z) y x) :=
  (Eq.symm (Eq.trans (e41 (b y (1:X)) z y x) (congrArg (fun j : X => (T j z)) (e38 y x))))
theorem e251 [Identities X] (x y z : X) : ((x*y)*(T (b (x*y) x) z)) = (x*(y*(T (b y (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e250 x y z)))) (e37 x y (T (b y (1:X)) z)))
theorem e252 [Identities X] (x y z u : X) : (L (T (b (b x y) z) u) (b x y) x) = (T (b y (x*z)) u) :=
  (Eq.trans (e41 (b (b x y) z) u (b x y) x) (congrArg (fun j : X => (T j u)) (e215 x y z)))
theorem e253 [Identities X] (x y z u : X) : (x*((b x y)*(T (b (b x y) z) u))) = (y*(T (b y (x*z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e252 x y z u))) (e217 y (T (b (b x y) z) u) x)))
theorem e254 [Identities X] (x y z : X) : (x*((b x y)*(T (b (b x y) (1:X)) z))) = (y*(T (b y x) z)) :=
  (Eq.trans (e253 x y (1:X) z) (congrArg (fun j : X => (y*(T (b y j) z))) (e11 x)))
theorem e255 [Identities X] (x y z : X) : (x*(T (b x y) z)) = (y*(K (b z (s z (b y x))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (Eq.symm (e122 z (b y x))))) (e254 y x z)))
theorem e256 [Identities X] (x y z u : X) : ((x*(y*z))*(T (b (x*(y*z)) (x*y)) u)) = ((x*y)*(K (b u (s u (L z y x))) u)) :=
  (Eq.trans (e255 (x*(y*z)) (x*y) u) (congrArg (fun j : X => ((x*y)*(K (b u (s u j)) u))) (Eq.symm (e30 z y x))))
theorem e257 [Identities X] (x y z u : X) : ((x*y)*(T (b (x*y) (x*z)) u)) = (x*(y*(T (b y z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(T j u))) (e209 y z x))) (e153 x y (b y z) u))
theorem e258 [Identities X] (x y z u : X) : ((x*y)*(K (b z (s z (L u y x))) z)) = (x*((y*u)*(T (b (y*u) y) z))) :=
  (Eq.trans (Eq.symm (e256 x y u z)) (e257 x (y*u) y z))
theorem e259 [Identities X] (x y z u : X) : ((x*y)*(K (b z (s z (L u y x))) z)) = (x*(y*(u*(T (b u (1:X)) z)))) :=
  (Eq.trans (e258 x y z u) (congrArg (fun j : X => (x*j)) (e251 y u z)))
theorem e260 [Identities X] (x y z u : X) : (L (x*(T (b x (1:X)) y)) z u) = (K (b y (s y (L x z u))) y) :=
  (e230 u z (K (b y (s y (L x z u))) y) (x*(T (b x (1:X)) y)) (e259 u z y x))
theorem e261 [Identities X] (x y z u : X) : (L (b x (T x y)) z u) = (K (b y (s y (L (b x (1:X)) z u))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e249 x y))) (e260 (b x (1:X)) y z u))
theorem e262 [Identities X] (x y z u : X) : (L (b x (T x (y*(L (b x (1:X)) z u)))) z u) = (K (b (y*(L (b x (1:X)) z u)) y) (y*(L (b x (1:X)) z u))) :=
  (Eq.trans (e261 x (y*(L (b x (1:X)) z u)) z u) (congrArg (fun j : X => (K (b (y*(L (b x (1:X)) z u)) j) (y*(L (b x (1:X)) z u)))) (e15 y (L (b x (1:X)) z u))))
theorem e263 [Identities X] (x y z : X) : (K (b (x*(L (b x (1:X)) y z)) x) (x*(L (b x (1:X)) y z))) = (L (b x x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) y z)) (e194 x y z))) (e262 x x y z)))
theorem e264 [Identities X] (x y z : X) : (K (b (x*(L (b x (1:X)) y z)) x) (x*(L (b x (1:X)) y z))) = (L (1:X) y z) :=
  (Eq.trans (e263 x y z) (congrArg (fun j : X => (L j y z)) (e243 x)))
theorem e265 (x y z : X) : (a x y z) = (1:X) → (L z y x) = z :=
  al
theorem e266 (x y z : X) : (b (x*(y*z)) ((x*y)*z)) = (a x y z) :=
  rfl
theorem e267 (x y z : X) : (a x y z) = (b (x*(y*z)) ((x*y)*z)) :=
  (Eq.symm (e266 x y z))
theorem e268 (x y : X) : (b (x*y) ((x*y)*(1:X))) = (a x y (1:X)) :=
  (Eq.symm (Eq.trans (e267 x y (1:X)) (congrArg (fun j : X => (b (x*j) ((x*y)*(1:X)))) (e11 y))))
theorem e269 (x y : X) : (a x y (1:X)) = (1:X) :=
  (Eq.trans (Eq.symm (e268 x y)) (e9 (x*y) (1:X)))
theorem e270 (x y : X) : (L (1:X) x y) = (1:X) :=
  (e265 y x (1:X) (e269 y x))
theorem e271 [Identities X] (x y z : X) : (K (b (x*(L (b x (1:X)) y z)) x) (x*(L (b x (1:X)) y z))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e264 x y z))) (e270 y z))
theorem e272 [Identities X] (x y z : X) : ((b (x*(L (b x (1:X)) y z)) x)*(x*(L (b x (1:X)) y z))) = (x*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e271 x y z))) (e7 x (x*(L (b x (1:X)) y z)))))
theorem e273 [Identities X] (x y z : X) : ((b (x*(L (b x (1:X)) y z)) x)*(x*(L (b x (1:X)) y z))) = x :=
  (Eq.symm (e111 x ((b (x*(L (b x (1:X)) y z)) x)*(x*(L (b x (1:X)) y z))) (Eq.symm (e272 x y z))))
theorem e274 (x y : X) : (b (s (1:X) x) (L y x (s (1:X) x))) = (x*y) :=
  (e117 (s (1:X) x) (x*y) (L y x (s (1:X) x)) (e31 x y))
theorem e275 [Identities X] (x y z u : X) : (b (s (1:X) x) (L (L y x (s (1:X) x)) z u)) = (x*(L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e190 y z u x (s (1:X) x)))) (e274 x (L y z u)))
theorem e276 [Identities X] (x y z : X) : (b (s (1:X) x) (L (s (1:X) x) y z)) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (L j y z))) (e39 x))) (e275 x (b x (1:X)) y z))
theorem e277 [Identities X] (x y z u : X) : ((b x y)*(L (b (b x y) y) z u)) = ((L x z u)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(L j z u))) (e145 x y))) (e77 (b x y) x z u))
theorem e278 [Identities X] (x y z : X) : (T (b x (1:X)) ((L x y z)*(b x (1:X)))) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e277 x (1:X) y z))) (e194 (b x (1:X)) y z))
theorem e279 [Identities X] (x y z : X) : (R (b x (1:X)) (L x y z) (b x (1:X))) = (T (b x (1:X)) (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (L x y z) (b x (1:X)))) (e278 x y z))) (e137 (b x (1:X)) (L x y z)))
theorem e280 [Identities X] (x y z u : X) : (R (b (x*y) x) z u) = (L (R (b y (1:X)) z u) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e38 y x))) (e168 (b y (1:X)) y x z u))
theorem e281 [Identities X] (x y z u : X) : ((x*y)*(R (b (x*y) x) z u)) = (x*(y*(R (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e280 x y z u)))) (e37 x y (R (b y (1:X)) z u)))
theorem e282 [Identities X] (x y z u w : X) : ((x*(y*z))*(R (b ((x*y)*(L z y x)) (x*y)) u w)) = ((x*y)*((L z y x)*(R (b (L z y x) (1:X)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b ((x*y)*(L z y x)) (x*y)) u w))) (e37 x y z))) (e281 (x*y) (L z y x) u w))
theorem e283 [Identities X] (x y z u w : X) : ((x*(y*z))*(R (b (x*(y*z)) (x*y)) u w)) = ((x*y)*((L z y x)*(R (b (L z y x) (1:X)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*z))*(R (b j (x*y)) u w))) (e37 x y z))) (e282 x y z u w))
theorem e284 [Identities X] (x y z u w : X) : ((x*y)*(R (L z y x) u w)) = (x*(y*(R z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e168 z y x u w)))) (e37 x y (R z u w)))
theorem e285 [Identities X] (x y z u w : X) : ((x*y)*(R (b (x*y) (x*z)) u w)) = (x*(y*(R (b y z) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(R j u w))) (e209 y z x))) (e284 x y (b y z) u w))
theorem e286 [Identities X] (x y z u w : X) : ((x*y)*((L z y x)*(R (b (L z y x) (1:X)) u w))) = (x*((y*z)*(R (b (y*z) y) u w))) :=
  (Eq.trans (Eq.symm (e283 x y z u w)) (e285 x (y*z) y u w))
theorem e287 [Identities X] (x y z u w : X) : ((x*y)*((L z y x)*(R (b (L z y x) (1:X)) u w))) = (x*(y*(z*(R (b z (1:X)) u w)))) :=
  (Eq.trans (e286 x y z u w) (congrArg (fun j : X => (x*j)) (e281 y z u w)))
theorem e288 [Identities X] (x y z u w : X) : ((L x y z)*(R (b (L x y z) (1:X)) u w)) = (L (x*(R (b x (1:X)) u w)) y z) :=
  (Eq.symm (e230 z y ((L x y z)*(R (b (L x y z) (1:X)) u w)) (x*(R (b x (1:X)) u w)) (e287 z y x u w)))
theorem e289 [Identities X] (x y z u : X) : (b x (L (L y (b x (1:X)) x) z u)) = ((b x (1:X))*(L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e190 y z u (b x (1:X)) x))) (e247 x (L y z u)))
theorem e290 [Identities X] (x y z u : X) : ((b x (1:X))*(L (b (b x (1:X)) y) z u)) = (b x (L (x*y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (L j z u))) (e244 x y))) (e289 x (b (b x (1:X)) y) z u)))
theorem e291 [Identities X] (x y z : X) : ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) = (b x (L x y z)) :=
  (Eq.trans (e290 x (1:X) y z) (congrArg (fun j : X => (b x (L j y z))) (e11 x)))
theorem e292 [Identities X] (x y z : X) : ((L x y z)*(b x (1:X))) = (b x (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e291 x y z)) (e277 x (1:X) y z)))
theorem e293 (x y : X) : (R (s (1:X) x) x y) = (s y (x*y)) :=
  (e16 (s y (x*y)) (x*y) (((s (1:X) x)*x)*y) (R (s (1:X) x) x y) (e131 y (x*y) x) (e72 (s (1:X) x) x y))
theorem e294 [Identities X] (x y : X) : (T (s x (y*x)) y) = (R (b y (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e293 y x))) (e133 (1:X) y y x))
theorem e295 [Identities X] (x y : X) : ((s x (y*x))*y) = (y*(R (b y (1:X)) y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e294 x y))) (e23 y (s x (y*x)))))
theorem e296 [Identities X] (x y z : X) : ((L x y z)*(R (b (L x y z) (1:X)) (L x y z) (b x (1:X)))) = ((s (b x (1:X)) (b x (L x y z)))*(L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (b x (1:X)) j)*(L x y z))) (e292 x y z))) (e295 (b x (1:X)) (L x y z))))
theorem e297 [Identities X] (x y z : X) : (L (x*(R (b x (1:X)) (L x y z) (b x (1:X)))) y z) = ((s (b x (1:X)) (b x (L x y z)))*(L x y z)) :=
  (Eq.trans (Eq.symm (e288 x y z (L x y z) (b x (1:X)))) (e296 x y z))
theorem e298 [Identities X] (x y z : X) : ((s (b x (1:X)) (b x (L x y z)))*(L x y z)) = (L (x*(T (b x (1:X)) (L x y z))) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) y z)) (e279 x y z))) (e297 x y z)))
theorem e299 (x : X) : (s x x) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e8 x))) (e15 (1:X) x))
theorem e300 [Identities X] (x y z : X) : (L (x*(T (b x (1:X)) (L x y z))) y z) = (K (b (L x y z) (1:X)) (L x y z)) :=
  (Eq.trans (e260 x (L x y z) y z) (congrArg (fun j : X => (K (b (L x y z) j) (L x y z))) (e299 (L x y z))))
theorem e301 [Identities X] (x y z : X) : ((s (b x (1:X)) (b x (L x y z)))*(L x y z)) = (K (b (L x y z) (1:X)) (L x y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e298 x y z))) (e300 x y z))
theorem e302 [Identities X] (x y z : X) : (s (b x (1:X)) (b x (L x y z))) = (b (L x y z) (1:X)) :=
  (e16 (b (L x y z) (1:X)) (L x y z) (K (b (L x y z) (1:X)) (L x y z)) (s (b x (1:X)) (b x (L x y z))) (Eq.symm (e27 (L x y z))) (e301 x y z))
theorem e303 [Identities X] (x y z : X) : (s x (b (s (1:X) x) (L (s (1:X) x) y z))) = (b (L (s (1:X) x) y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s (1:X) x) (L (s (1:X) x) y z)))) (e97 (1:X) x))) (e302 (s (1:X) x) y z))
theorem e304 [Identities X] (x y z : X) : (s x (x*(L (b x (1:X)) y z))) = (b (L (s (1:X) x) y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e276 x y z))) (e303 x y z))
theorem e305 [Identities X] (x y z : X) : ((b (L (s (1:X) x) y z) (1:X))*(x*(L (b x (1:X)) y z))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(L (b x (1:X)) y z)))) (e304 x y z))) (e17 x (x*(L (b x (1:X)) y z))))
theorem e306 [Identities X] (x y z : X) : (b (x*(L (b x (1:X)) y z)) x) = (b (L (s (1:X) x) y z) (1:X)) :=
  (Eq.symm (e16 (b (x*(L (b x (1:X)) y z)) x) (x*(L (b x (1:X)) y z)) x (b (L (s (1:X) x) y z) (1:X)) (e273 x y z) (e305 x y z)))
theorem e307 [Identities X] (x y z : X) : (b (L (s (1:X) (s (1:X) x)) y z) (1:X)) = (b (s (L x y z) x) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (1:X) x))) (e186 x y z))) (e306 (s (1:X) x) y z)))
theorem e308 [Identities X] (x y z : X) : (b (L (s (1:X) (s (1:X) x)) y z) (1:X)) = (s (1:X) (L x y z)) :=
  (Eq.trans (e307 x y z) (e242 x y z))
theorem e309 [Identities X] (x y z : X) : (L (s (1:X) (s (1:X) x)) y z) = (s (1:X) (s (1:X) (L x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e308 x y z))) (e165 (1:X) (L (s (1:X) (s (1:X) x)) y z))))
theorem e310 [Identities X] (x y z : X) : (s (1:X) (s (1:X) (L (b x (1:X)) y z))) = (L (s (1:X) x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s (1:X) j) y z)) (e165 (1:X) x))) (e309 (b x (1:X)) y z)))
theorem e311 [Identities X] (x y : X) : (L (s (1:X) (b x y)) (b x y) x) = (s (1:X) (s (1:X) (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (s (1:X) j))) (e164 x y))) (e310 (b x y) (b x y) x)))
theorem e312 (x y : X) : (s x (y*(b y (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e3 y (1:X))))) (e50 x))
theorem e313 (x : X) : (R (s (1:X) x) x (b x (1:X))) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e293 x (b x (1:X))))) (e312 (b x (1:X)) x))
theorem e314 (x y : X) : ((x*y)*(b y (1:X))) = (R x y (b y (1:X))) :=
  (Eq.symm (Eq.trans (e48 x y (b y (1:X))) (e312 ((x*y)*(b y (1:X))) y)))
theorem e315 (x y : X) : (s (R x y (b y (1:X))) (b y (1:X))) = (x*y) :=
  (e19 (x*y) (b y (1:X)) (R x y (b y (1:X))) (e314 x y))
theorem e316 [Identities X] (x y z u : X) : (s (L (R x y (b y (1:X))) z u) (b y (1:X))) = ((L x z u)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (1:X)))) (e168 x z u y (b y (1:X))))) (e315 (L x z u) y))
theorem e317 [Identities X] (x y z : X) : (s (L (b x (1:X)) y z) (b x (1:X))) = ((L (s (1:X) x) y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L j y z) (b x (1:X)))) (e313 x))) (e316 (s (1:X) x) x y z))
theorem e318 [Identities X] (x y z : X) : (s (L (b x (1:X)) y z) (b x (1:X))) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e317 x y z))) (e178 (1:X) x y z))
theorem e319 [Identities X] (x y : X) : (s (L (b x (1:X)) x y) (b x (1:X))) = (x*(b (y*x) y)) :=
  (Eq.trans (e318 x x y) (congrArg (fun j : X => (x*j)) (e38 x y)))
theorem e320 [Identities X] (x y : X) : (b (x*(b (y*x) y)) (L (b x (1:X)) x y)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L (b x (1:X)) x y))) (e319 x y))) (e97 (L (b x (1:X)) x y) (b x (1:X))))
theorem e321 [Identities X] (x y : X) : (b ((b x y)*(b y x)) (L (b (b x y) (1:X)) (b x y) x)) = (b (b x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x y)*(b j x)) (L (b (b x y) (1:X)) (b x y) x))) (e3 x y))) (e320 (b x y) x))
theorem e322 [Identities X] (x y : X) : (b ((b x y)*(b y x)) (b y x)) = (b (b x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x y)*(b y x)) j)) (e164 x y))) (e321 x y))
theorem e323 [Identities X] (x y : X) : (s (b x y) (b (b y x) (1:X))) = ((b y x)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x y) j)) (e322 y x))) (e165 (b x y) ((b y x)*(b x y))))
theorem e324 [Identities X] (x y z : X) : (b (L x y z) (b x (L x y z))) = (b x (1:X)) :=
  (e117 (L x y z) (b x (1:X)) (b x (L x y z)) (e292 x y z))
theorem e325 [Identities X] (x y : X) : (b (b x y) (b (b (b y x) (1:X)) (L (b (b y x) (1:X)) (b y x) y))) = (b (b (b y x) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (b (b y x) (1:X)) (L (b (b y x) (1:X)) (b y x) y)))) (e164 y x))) (e324 (b (b y x) (1:X)) (b y x) y))
theorem e326 [Identities X] (x y : X) : (b (b x y) (b (b (b y x) (1:X)) (b x y))) = (b (b (b y x) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) (b (b (b y x) (1:X)) j))) (e164 y x))) (e325 x y))
theorem e327 [Identities X] (x y : X) : ((b x y)*(b (b (b y x) (1:X)) (1:X))) = (b (b (b y x) (1:X)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e326 x y))) (e3 (b x y) (b (b (b y x) (1:X)) (b x y))))
theorem e328 [Identities X] (x y : X) : ((b (b x y) (1:X))*(s (b (b (b x y) (1:X)) (b y x)) (b y x))) = (K (b y x) (s (s (b y x) (b (b x y) (1:X))) (b y x))) :=
  (Eq.symm (Eq.trans (e206 (b y x) (b (b x y) (1:X))) (congrArg (fun j : X => ((b (b x y) (1:X))*(s j (b y x)))) (e327 y x))))
theorem e329 [Identities X] (x y : X) : ((b (b x y) (1:X))*(s (b (b (b x y) (1:X)) (b y x)) (b y x))) = (K (b y x) (s ((b x y)*(b y x)) (b y x))) :=
  (Eq.trans (e328 x y) (congrArg (fun j : X => (K (b y x) (s j (b y x)))) (e323 y x)))
theorem e330 [Identities X] (x y : X) : ((b (b x y) (1:X))*(s (b (b (b x y) (1:X)) (b y x)) (b y x))) = (K (b y x) (b x y)) :=
  (Eq.trans (e329 x y) (congrArg (fun j : X => (K (b y x) j)) (e15 (b x y) (b y x))))
theorem e331 [Identities X] (x y z u : X) : (T (L (s x y) z u) y) = (L (b y x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e43 x y))) (e41 (s x y) y z u)))
theorem e332 [Identities X] (x y z u : X) : (s (x*(L (b x y) z u)) x) = (L (s y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e331 y x z u))) (e65 x (L (s y x) z u)))
theorem e333 [Identities X] (x y : X) : (s ((b x y)*(b y x)) (b x y)) = (L (s (1:X) (b x y)) (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x y)*j) (b x y))) (e164 x y))) (e332 (b x y) (1:X) (b x y) x))
theorem e334 [Identities X] (x y z : X) : ((b x y)*(s (z*(b (b x y) y)) z)) = ((s (z*x) z)*(b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (z*j) z)*(b x y))) (e165 y x))) (e68 z y (b x y))))
theorem e335 [Identities X] (x y : X) : ((b (b x y) (1:X))*(s (b (b (b x y) (1:X)) (b y x)) (b y x))) = ((s ((b y x)*(b x y)) (b y x))*(b (b x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x y) (1:X))*(s j (b y x)))) (e327 y x))) (e334 (b x y) (1:X) (b y x)))
theorem e336 [Identities X] (x y : X) : ((b (b x y) (1:X))*(s (b (b (b x y) (1:X)) (b y x)) (b y x))) = ((L (s (1:X) (b y x)) (b y x) y)*(b (b x y) (1:X))) :=
  (Eq.trans (e335 x y) (congrArg (fun j : X => (j*(b (b x y) (1:X)))) (e333 y x)))
theorem e337 [Identities X] (x y : X) : (L (b (x*y) x) y (s (1:X) y)) = (L (s (1:X) y) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e39 y))) (e191 y y (s (1:X) y) x)))
theorem e338 [Identities X] (x y : X) : (L (b x y) (b y x) (s (1:X) (b y x))) = (L (s (1:X) (b y x)) (b y x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j y) (b y x) (s (1:X) (b y x)))) (e3 y x))) (e337 y (b y x)))
theorem e339 [Identities X] (x y : X) : (b (b x y) (L (b x y) (b y x) (s (1:X) (b y x)))) = ((L (s (1:X) (b y x)) (b y x) y)*(b (b x y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x y) (1:X)))) (e338 x y))) (e292 (b x y) (b y x) (s (1:X) (b y x)))))
theorem e340 [Identities X] (x y : X) : ((L (s (1:X) (b x y)) (b x y) x)*(b (b y x) (1:X))) = (b (b y x) (L (s (1:X) (b x y)) (b x y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b y x) j)) (e338 y x))) (e339 y x)))
theorem e341 [Identities X] (x y : X) : ((b (b x y) (1:X))*(s (b (b (b x y) (1:X)) (b y x)) (b y x))) = (b (b x y) (L (s (1:X) (b y x)) (b y x) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e336 x y))) (e340 y x))
theorem e342 [Identities X] (x y : X) : (b (b x y) (L (s (1:X) (b y x)) (b y x) y)) = (K (b y x) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e330 x y)) (e341 x y)))
theorem e343 [Identities X] (x y : X) : ((b x y)*(K (b y x) (b x y))) = (L (s (1:X) (b y x)) (b y x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e342 x y))) (e3 (b x y) (L (s (1:X) (b y x)) (b y x) y)))
theorem e344 [Identities X] (x y : X) : ((b x y)*(K (b y x) (b x y))) = (s (1:X) (s (1:X) (b x y))) :=
  (Eq.trans (e343 x y) (e311 y x))
theorem e345 [Identities X] (x y : X) : (K (b (b x y) (1:X)) (b x y)) = (K (b y x) (b x y)) :=
  (Eq.symm (e2 (b x y) (K (b (b x y) (1:X)) (b x y)) (s (1:X) (s (1:X) (b x y))) (K (b y x) (b x y)) (e163 (b x y)) (e344 x y)))
theorem e346 [Identities X] (x y : X) : (K (b (b (x*y) x) (1:X)) (b (x*y) x)) = (K y (b (x*y) x)) :=
  (Eq.trans (e345 (x*y) x) (congrArg (fun j : X => (K j (b (x*y) x))) (e9 x y)))
theorem e347 [Identities X] (x y : X) : ((x*(b (y*x) y))*(b x (1:X))) = (L (b x (1:X)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e319 x y))) (e17 (L (b x (1:X)) x y) (b x (1:X))))
theorem e348 [Identities X] (x y : X) : (b (L (b x (1:X)) x y) ((b x (1:X))*(x*(b (y*x) y)))) = (K (b x (1:X)) (x*(b (y*x) y))) :=
  (Eq.symm (Eq.trans (e5 (b x (1:X)) (x*(b (y*x) y))) (congrArg (fun j : X => (b j ((b x (1:X))*(x*(b (y*x) y))))) (e347 x y))))
theorem e349 (x y : X) : (s x (L (b y (1:X)) y x)) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e38 y x)))) (e165 x (x*y)))
theorem e350 (x y z : X) : ((b (s x y) x)*z) = (y*z) :=
  (e20 (b (s x y) x) y z (e97 x y))
theorem e351 (x y z : X) : ((b (s x y) x)*(b y z)) = z :=
  (Eq.trans (Eq.symm (Eq.symm (e350 x y (b y z)))) (e3 y z))
theorem e352 (x y z : X) : ((b (x*y) x)*(b (L (b y (1:X)) y x) z)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j x)*(b (L (b y (1:X)) y x) z))) (e349 x y))) (e351 x (L (b y (1:X)) y x) z))
theorem e353 [Identities X] (x y : X) : ((b (x*y) x)*(K (b y (1:X)) (y*(b (x*y) x)))) = ((b y (1:X))*(y*(b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*y) x)*j)) (e348 y x))) (e352 x y ((b y (1:X))*(y*(b (x*y) x)))))
theorem e354 [Identities X] (x y z : X) : ((b (x*y) x)*z) = ((b y (1:X))*(y*(b (x*y) x))) → (K (b y (1:X)) (y*(b (x*y) x))) = z :=
  fun h1 => (e24 (b (x*y) x) (K (b y (1:X)) (y*(b (x*y) x))) z (Eq.trans (e353 x y) (Eq.symm h1)))
theorem e355 [Identities X] (x y z : X) : (s (T (((s (1:X) x)*y)*x) z) x) = ((s (1:X) x)*(T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*(T j z))) (e9 (s (1:X) x) y))) (e102 x ((s (1:X) x)*y) z)))
theorem e356 [Identities X] (x y z u : X) : ((T (R (s x y) y z) u)*(y*z)) = ((y*z)*(T (b (y*z) (x*z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j u)*(y*z))) (Eq.symm (e49 x y z)))) (e100 (x*z) (y*z) u))
theorem e357 [Identities X] (x y z u : X) : ((x*y)*(T (b (x*y) z) u)) = (x*(y*(T (b y (b x z)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(T j u))) (e212 y x z))) (e153 x y (b y (b x z)) u))
theorem e358 [Identities X] (x y z u : X) : ((T (R (s x y) y z) u)*(y*z)) = (y*(z*(T (b z (b y (x*z))) u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e356 x y z u))) (e357 y z (x*z) u))
theorem e359 [Identities X] (x y z u : X) : ((T (R x y z) u)*(y*z)) = (((T x u)*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e55 x u y z))) (e72 (T x u) y z))
theorem e360 [Identities X] (x y z u : X) : (x*(y*(T (b y (b x (z*y))) u))) = (((T (s z x) u)*x)*y) :=
  (Eq.trans (Eq.symm (e358 z x y u)) (e359 (s z x) x y u))
theorem e361 [Identities X] (x y z u : X) : (x*(y*(T (b y (b x (z*y))) u))) = ((x*(T (b x z) u))*y) :=
  (Eq.trans (e360 x y z u) (congrArg (fun j : X => (j*y)) (e100 z x u)))
theorem e362 [Identities X] (x y z : X) : (x*(T (b x (b x (y*x))) z)) = (T (x*(T (b x y) z)) x) :=
  (Eq.symm (e25 x (x*(T (b x (b x (y*x))) z)) (x*(T (b x y) z)) (e361 x x y z)))
theorem e363 [Identities X] (x y z : X) : (T (x*(T (b x y) z)) x) = (x*(T (b x (T y x)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T (b x j) z))) (Eq.symm (e13 y x)))) (e362 x y z)))
theorem e364 [Identities X] (x y : X) : (x*(T (b x (T y x)) x)) = (T ((b x y)*x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e23 x (b x y)))) (e363 x y x)))
theorem e365 [Identities X] (x y : X) : (s (T ((b x y)*x) x) x) = (b x (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e364 x y))) (e65 x (b x (T y x))))
theorem e366 [Identities X] (x y : X) : (s (T (x*y) y) y) = (b y (T (y*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (j*y) y) y)) (e9 y x))) (e365 y (y*x)))
theorem e367 [Identities X] (x y : X) : (x*(s (T (y*x) x) x)) = (T (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e366 y x)))) (e3 x (T (x*y) x)))
theorem e368 [Identities X] (x y : X) : (T (x*((s (1:X) x)*y)) x) = (x*((s (1:X) x)*(T y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e355 x y x))) (e367 x ((s (1:X) x)*y))))
theorem e369 [Identities X] (x y : X) : (T (x*((s (1:X) x)*(b (s (1:X) x) (b x (y*(s (1:X) x)))))) x) = ((x*(T (b x y) x))*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e368 x (b (s (1:X) x) (b x (y*(s (1:X) x))))))) (e361 x (s (1:X) x) y x))
theorem e370 [Identities X] (x y : X) : ((x*(T (b x y) x))*(s (1:X) x)) = (T (y*(s (1:X) x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e211 x (s (1:X) x) (y*(s (1:X) x))))) (e369 x y)))
theorem e371 [Identities X] (x y : X) : (((b x y)*x)*(s (1:X) x)) = (T (y*(s (1:X) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) x))) (e23 x (b x y)))) (e370 x y))
theorem e372 [Identities X] (x y : X) : (T ((x*y)*(s (1:X) x)) x) = ((y*x)*(s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*x)*(s (1:X) x))) (e9 x y))) (e371 x (x*y))))
theorem e373 [Identities X] (x y z : X) : (T ((x*y)*(s (1:X) x)) x) = (z*(s (1:X) x)) → (y*x) = z :=
  fun h1 => (e18 (y*x) (s (1:X) x) z (Eq.trans (Eq.symm (e372 x y)) h1))
theorem e374 [Identities X] (x : X) : (K (b x (1:X)) (b (b x (1:X)) (1:X))) = (K (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) j)) (e165 (1:X) x))) (e144 (b x (1:X)))))
theorem e375 [Identities X] (x y : X) : (x*(b (T x y) (1:X))) = (b (T x y) x) :=
  (e2 (T x y) (b (T x y) x) (x*((T x y)*(b (T x y) (1:X)))) (x*(b (T x y) (1:X))) (e36 (T x y) x (T x y)) (e156 x y (b (T x y) (1:X))))
theorem e376 [Identities X] (x y z u : X) : (L (s (x*(b (b y z) u)) x) (b y z) y) = (s (x*(b z (y*u))) x) :=
  (Eq.trans (e79 x (b (b y z) u) (b y z) y) (congrArg (fun j : X => (s (x*j) x)) (e215 y z u)))
theorem e377 [Identities X] (x y z u : X) : (x*((b x y)*(s (z*(b (b x y) u)) z))) = (y*(s (z*(b y (x*u))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e376 z x y u))) (e217 y (s (z*(b (b x y) u)) z) x)))
theorem e378 [Identities X] (x y z : X) : (x*((b x y)*(s (z*(b (b x y) (1:X))) z))) = (y*(s (z*(b y x)) z)) :=
  (Eq.trans (e377 x y z (1:X)) (congrArg (fun j : X => (y*(s (z*(b y j)) z))) (e11 x)))
theorem e379 [Identities X] (x y z : X) : (x*(K y (s (s y (b x z)) y))) = (z*(s (y*(b z x)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e206 y (b x z))))) (e378 x z y))
theorem e380 [Identities X] (x y z : X) : ((x*y)*(s (z*(b (x*y) y)) z)) = (y*(K z (s (s z (T x y)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(K z (s (s z j) z)))) (Eq.symm (e13 x y)))) (e379 y z (x*y))))
theorem e381 [Identities X] (x y z : X) : ((x*(s (y*(b x (1:X))) y))*z) = (z*(K y (s (s y (T x z)) y))) :=
  (Eq.trans (Eq.symm (e76 x z y)) (e380 x z y))
theorem e382 [Identities X] (x y z : X) : (T (x*(s (y*(b x (1:X))) y)) z) = (K y (s (s y (T x z)) y)) :=
  (e25 z (K y (s (s y (T x z)) y)) (x*(s (y*(b x (1:X))) y)) (Eq.symm (e381 x y z)))
theorem e383 [Identities X] (x y z : X) : ((T x y)*(s (z*(b (T x y) (1:X))) z)) = (T (x*(s (z*(b x (1:X))) z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e382 x z y))) (e206 z (T x y))))
theorem e384 [Identities X] (x y : X) : ((T x y)*(s (x*(b (T x y) (1:X))) x)) = (T (x*(s (1:X) x)) y) :=
  (Eq.trans (e383 x y x) (congrArg (fun j : X => (T (x*(s j x)) y)) (e3 x (1:X))))
theorem e385 [Identities X] (x y : X) : ((T x y)*(s (b (T x y) x) x)) = (T (x*(s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(s j x))) (e375 x y))) (e384 x y))
theorem e386 [Identities X] (x y : X) : ((T x y)*(s (b (T x y) x) x)) = (T (K x (b x (1:X))) y) :=
  (Eq.trans (e385 x y) (congrArg (fun j : X => (T j y)) (Eq.symm (e166 x))))
theorem e387 [Identities X] (x y : X) : (s (x*(T y (b y (1:X)))) x) = (T (s (x*y) x) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e128 y))) (e66 x y (s (1:X) y)))
theorem e388 [Identities X] (x y : X) : (T (s (x*y) x) (s (1:X) y)) = (T (s (x*y) x) (b y (1:X))) :=
  (Eq.trans (Eq.symm (e387 x y)) (e66 x y (b y (1:X))))
theorem e389 [Identities X] (x y : X) : (T (s (x*(T y x)) x) (b (T y x) (1:X))) = (T y (s (1:X) (T y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s (1:X) (T y x)))) (e65 x y))) (e388 x (T y x))))
theorem e390 [Identities X] (x y : X) : (T x (s (1:X) (T x y))) = (T x (b (T x y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (T x y) (1:X)))) (e65 y x))) (e389 y x)))
theorem e391 [Identities X] (x y z u : X) : ((x*y)*(T (b (x*y) (z*y)) u)) = ((x*(T (b x z) u))*y) :=
  (Eq.trans (e357 x y (z*y) u) (e361 x y z u))
theorem e392 [Identities X] (x y z : X) : ((x*(T (b x (x*y)) z))*y) = ((x*y)*(T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(T j z))) (e9 (x*y) y))) (e391 x y (x*y) z)))
theorem e393 [Identities X] (x y z : X) : ((x*(T y z))*y) = ((x*y)*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T j z))*y)) (e9 x y))) (e392 x y z))
theorem e394 [Identities X] (x y : X) : ((s (1:X) (T x y))*x) = (s x (T x y)) :=
  (Eq.symm (e132 (T x y) x ((s (1:X) (T x y))*x) (T x y) (e393 (s (1:X) (T x y)) x y)))
theorem e395 [Identities X] (x y : X) : (b (s (1:X) (T x y)) (s x (T x y))) = x :=
  (e117 (s (1:X) (T x y)) x (s x (T x y)) (e394 x y))
theorem e396 [Identities X] (x y : X) : (s (T (x*y) (s (1:X) y)) y) = ((b (s (1:X) y) x)*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (e102 y x (s (1:X) y))) (e23 (s (1:X) y) (b (s (1:X) y) x)))
theorem e397 [Identities X] (x y : X) : ((b (s (1:X) x) (s y x))*(s (1:X) x)) = (s (T y (s (1:X) x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j (s (1:X) x)) x)) (e17 y x))) (e396 (s y x) x)))
theorem e398 [Identities X] (x y : X) : (s (T x (s (1:X) (T x y))) (T x y)) = (x*(s (1:X) (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) (T x y)))) (e395 x y))) (e397 (T x y) x)))
theorem e399 [Identities X] (x y : X) : (s (T x (b (T x y) (1:X))) (T x y)) = (x*(s (1:X) (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T x y))) (e390 x y))) (e398 x y))
theorem e400 (x y z : X) : (s ((s (x*y) z)*z) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (Eq.symm (e17 (x*y) z)))) (e15 x y))
theorem e401 (x y z u : X) : ((s (x*y) z)*z) = (((s x u)*u)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((s j u)*u)*y)) (e400 x y z))) (e86 ((s (x*y) z)*z) y u)))
theorem e402 [Identities X] (x y z : X) : (s (x*(T y z)) y) = ((s x y)*(T y z)) :=
  (Eq.symm (e16 (s (x*(T y z)) y) y (((s x y)*y)*(T y z)) ((s x y)*(T y z)) (e401 x (T y z) y y) (e393 (s x y) y z)))
theorem e403 [Identities X] (x y z : X) : ((s (s x (T y z)) y)*(T y z)) = (s x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e17 x (T y z)))) (e402 (s x (T y z)) y z)))
theorem e404 [Identities X] (x y : X) : ((s (x*(s (1:X) (T x y))) x)*(T x y)) = (s (T x (b (T x y) (1:X))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s j x)*(T x y))) (e399 x y))) (e403 (T x (b (T x y) (1:X))) x y))
theorem e405 [Identities X] (x y : X) : ((T x y)*(s (x*(b (T x y) (1:X))) x)) = (s (T x (b (T x y) (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e404 x y)) (e68 x (1:X) (T x y))))
theorem e406 [Identities X] (x y : X) : ((T x y)*(s (b (T x y) x) x)) = (s (T x (b (T x y) (1:X))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(s j x))) (e375 x y))) (e405 x y))
theorem e407 [Identities X] (x y : X) : (T (T x y) x) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e14 x))) (e63 x x y)))
theorem e408 [Identities X] (x y : X) : ((T x y)*x) = (x*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e407 x y))) (e23 x (T x y))))
theorem e409 [Identities X] (x y z : X) : (R (s x (T y z)) (T y z) y) = (s (x*y) (y*(T y z))) :=
  (Eq.trans (e49 x (T y z) y) (congrArg (fun j : X => (s (x*y) j)) (e408 y z)))
theorem e410 [Identities X] (x y z : X) : ((b x (x*y))*((s (x*y) x)*z)) = ((s (x*y) x)*(y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*y) x)*(j*z))) (e53 x y))) (e157 (x*y) x z)))
theorem e411 [Identities X] (x y z : X) : ((s (x*y) x)*(y*z)) = (y*((s (x*y) x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((s (x*y) x)*z))) (e9 x y))) (e410 x y z)))
theorem e412 [Identities X] (x y : X) : ((s (x*y) x)*(b y (1:X))) = (b y (s (x*y) x)) :=
  (Eq.symm (e150 (s (x*y) x) y y ((s (x*y) x)*(b y (1:X))) (e411 x y (b y (1:X)))))
theorem e413 (x y : X) : (b (R (s (1:X) x) x y) y) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e293 x y)))) (e97 y (x*y)))
theorem e414 (x y : X) : (b (R x (b x (1:X)) y) y) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j (b x (1:X)) y) y)) (e165 (1:X) x))) (e413 (b x (1:X)) y))
theorem e415 (x y z u : X) : (x*(b x (y*z))) = (y*(u*(b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(u*(b u j)))) (e33 y x z))) (e211 y u (x*(b x (y*z))))))
theorem e416 [Identities X] (x y z : X) : (b (T x y) (x*z)) = (x*(b (T x y) z)) :=
  (Eq.symm (e2 (T x y) (b (T x y) (x*z)) (x*((T x y)*(b (T x y) z))) (x*(b (T x y) z)) (e415 (T x y) x z (T x y)) (e156 x y (b (T x y) z))))
theorem e417 (x y : X) : (b (T x y) (x*y)) = (T y (T x y)) :=
  (Eq.symm (Eq.trans (e13 y (T x y)) (congrArg (fun j : X => (b (T x y) j)) (e23 y x))))
theorem e418 [Identities X] (x y : X) : (x*(b (T x y) y)) = (T y (T x y)) :=
  (Eq.trans (Eq.symm (e416 x y y)) (e417 x y))
theorem e419 [Identities X] (x y : X) : ((s x y)*(b (b y x) y)) = (T y (T (s x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*(b j y))) (e43 x y))) (e418 (s x y) y))
theorem e420 [Identities X] (x y : X) : ((s x y)*(b (b y x) y)) = (T y (b y x)) :=
  (Eq.trans (e419 x y) (congrArg (fun j : X => (T y j)) (e43 x y)))
theorem e421 [Identities X] (x y : X) : ((s (x*y) x)*(b y x)) = (T x (b x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*y) x)*(b j x))) (e9 x y))) (e420 (x*y) x))
theorem e422 [Identities X] (x y : X) : (T x y) = ((s (x*y) x)*(b y x)) :=
  (Eq.symm (Eq.trans (e421 x y) (congrArg (fun j : X => (T x j)) (e9 x y))))
theorem e423 [Identities X] (x y : X) : ((s (x*(R y (b y (1:X)) x)) x)*((b y (1:X))*x)) = (T x (R y (b y (1:X)) x)) :=
  (Eq.symm (Eq.trans (e422 x (R y (b y (1:X)) x)) (congrArg (fun j : X => ((s (x*(R y (b y (1:X)) x)) x)*j)) (e414 y x))))
theorem e424 [Identities X] (x y : X) : (((s (x*y) x)*(b y (1:X)))*x) = (T x (R y (b y (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e423 x y)) (e73 x y (b y (1:X)) x)))
theorem e425 [Identities X] (x y : X) : ((b x (s (y*x) y))*y) = (T y (R x (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e412 y x))) (e424 y x))
theorem e426 [Identities X] (x y : X) : (s (T x (R y (b y (1:X)) x)) x) = (b y (s (x*y) x)) :=
  (e19 (b y (s (x*y) x)) x (T x (R y (b y (1:X)) x)) (e425 y x))
theorem e427 [Identities X] (x y : X) : (b (s (1:X) x) (s (y*(s (1:X) x)) y)) = (s (T y (R (s (1:X) x) x y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T y (R (s (1:X) x) j y)) y)) (e97 (1:X) x))) (e426 y (s (1:X) x))))
theorem e428 (x y : X) : (L (b x y) x (s (1:X) x)) = ((s (1:X) x)*y) :=
  (Eq.trans (Eq.symm (Eq.symm (e209 x y (s (1:X) x)))) (e28 x ((s (1:X) x)*y)))
theorem e429 [Identities X] (x y z : X) : (L (s (x*(b y z)) x) y (s (1:X) y)) = (s (x*((s (1:X) y)*z)) x) :=
  (Eq.trans (e79 x (b y z) y (s (1:X) y)) (congrArg (fun j : X => (s (x*j) x)) (e428 y z)))
theorem e430 [Identities X] (x y z : X) : (b (s (1:X) x) (s (y*((s (1:X) x)*z)) y)) = (x*(s (y*(b x z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e429 y x z))) (e274 x (s (y*(b x z)) y)))
theorem e431 [Identities X] (x y : X) : (b (s (1:X) x) (s (y*(s (1:X) x)) y)) = (x*(s (y*(b x (1:X))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (s (y*j) y))) (e11 (s (1:X) x)))) (e430 x y (1:X)))
theorem e432 [Identities X] (x y : X) : (s (T x (R (s (1:X) y) y x)) x) = (y*(s (x*(b y (1:X))) x)) :=
  (Eq.trans (Eq.symm (e427 y x)) (e431 y x))
theorem e433 [Identities X] (x y : X) : ((x*(s (y*(b x (1:X))) y))*y) = (T y (R (s (1:X) x) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e432 y x))) (e17 (T y (R (s (1:X) x) x y)) y))
theorem e434 [Identities X] (x y : X) : (((T x y)*(s (b (T x y) x) x))*x) = (T x (R (s (1:X) (T x y)) (T x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*(s j x))*x)) (e375 x y))) (e433 (T x y) x))
theorem e435 [Identities X] (x y : X) : (((T x y)*(s (b (T x y) x) x))*x) = (T x (s ((1:X)*x) (x*(T x y)))) :=
  (Eq.trans (e434 x y) (congrArg (fun j : X => (T x j)) (e409 (1:X) x y)))
theorem e436 [Identities X] (x y : X) : (((T x y)*(s (b (T x y) x) x))*x) = (T x (s x (x*(T x y)))) :=
  (Eq.trans (e435 x y) (congrArg (fun j : X => (T x (s j (x*(T x y))))) (e8 x)))
theorem e437 [Identities X] (x y : X) : ((s (T x (b (T x y) (1:X))) x)*x) = (T x (s x (x*(T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e406 x y))) (e436 x y))
theorem e438 [Identities X] (x y : X) : (T x (s x (x*(T x y)))) = (T x (b (T x y) (1:X))) :=
  (Eq.trans (Eq.symm (e437 x y)) (e17 (T x (b (T x y) (1:X))) x))
theorem e439 [Identities X] (x y : X) : ((s (x*(s x y)) x)*y) = (T x (s x y)) :=
  (Eq.symm (Eq.trans (e422 x (s x y)) (congrArg (fun j : X => ((s (x*(s x y)) x)*j)) (e97 x y))))
theorem e440 [Identities X] (x y : X) : (x*(s (y*(b x y)) y)) = (T y (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e439 y x)) (e68 y y x)))
theorem e441 [Identities X] (x y : X) : (x*(y*(s (x*(b y (1:X))) x))) = (T x (s x (x*y))) :=
  (Eq.trans (Eq.symm (e81 x y x)) (e440 (x*y) x))
theorem e442 [Identities X] (x y : X) : (x*(s (T x (b (T x y) (1:X))) x)) = (T x (s x (x*(T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e405 x y))) (e441 x (T x y)))
theorem e443 [Identities X] (x y : X) : (x*(s (T x (b (T x y) (1:X))) x)) = (T x (b (T x y) (1:X))) :=
  (Eq.trans (e442 x y) (e438 x y))
theorem e444 [Identities X] (x y : X) : (x*((T x y)*(s (b (T x y) x) x))) = (T x (b (T x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e406 x y)))) (e443 x y))
theorem e445 [Identities X] (x y : X) : (x*(T (K x (b x (1:X))) y)) = (T x (b (T x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e386 x y))) (e444 x y))
theorem e446 [Identities X] (x y z : X) : (T x (b (T x y) (1:X))) = (x*z) → (T (K x (b x (1:X))) y) = z :=
  fun h1 => (e24 x (T (K x (b x (1:X))) y) z (Eq.trans (e445 x y) h1))
theorem e447 (x y z : X) : (x*(T y x)) = (z*x) → z = y :=
  fun h1 => (e18 z x y (Eq.trans (Eq.symm h1) (Eq.symm (Eq.symm (e23 x y)))))
theorem e448 [Identities X] (x y z u : X) : (x*(T (T y x) z)) = (u*x) → (T y z) = u :=
  fun h1 => (Eq.symm (e447 x (T y z) u (Eq.trans (congrArg (fun j : X => (x*j)) (e63 y z x)) h1)))
theorem e449 [Identities X] (x y z u : X) : (x*(b (b (T y x) z) z)) = (u*x) → (T y (b (T y x) z)) = u :=
  fun h1 => (e448 x y (b (T y x) z) u (Eq.trans (congrArg (fun j : X => (x*j)) (e145 (T y x) z)) h1))
theorem e450 (x y : X) : (s (x*y) (T x y)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (Eq.symm (e13 x y)))) (e165 (x*y) y))
theorem e451 (x y : X) : (s x (T y (b y x))) = (b y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T y (b y x)))) (e3 y x))) (e450 y (b y x)))
theorem e452 [Identities X] (x y z : X) : (b (s (1:X) x) (s (T (y*x) z) x)) = (T (b (s (1:X) x) y) z) :=
  (e117 (s (1:X) x) (T (b (s (1:X) x) y) z) (s (T (y*x) z) x) (e102 x y z))
theorem e453 [Identities X] (x y z : X) : (b (s (1:X) x) (s (T y z) x)) = (T (b (s (1:X) x) (s y x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (s (T j z) x))) (e17 y x))) (e452 x (s y x) z))
theorem e454 [Identities X] (x y z : X) : (b (s (1:X) (T x y)) (s (T x z) (T x y))) = (T x z) :=
  (Eq.trans (e453 (T x y) x z) (congrArg (fun j : X => (T j z)) (e395 x y)))
theorem e455 [Identities X] (x y z u : X) : (s (T ((s (T x y) (T x z))*(T x z)) u) (T x z)) = ((s (1:X) (T x z))*(T (T x y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (T x z))*(T j u))) (e454 x z y))) (e102 (T x z) (s (T x y) (T x z)) u)))
theorem e456 [Identities X] (x y z u : X) : ((s (1:X) (T x y))*(T (T x z) u)) = (s (T (T x z) u) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j u) (T x y))) (e17 (T x z) (T x y)))) (e455 x z y u)))
theorem e457 [Identities X] (x y z : X) : (s (T (T x y) z) (T x (b x (1:X)))) = ((b x (1:X))*(T (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (T x y) z))) (e451 (1:X) x))) (e456 x (b x (1:X)) y z)))
theorem e458 [Identities X] (x y : X) : (s (T (T x (b x (1:X))) y) (T x (b x (1:X)))) = ((T x y)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e457 x (b x (1:X)) y))) (e99 (b x (1:X)) x y))
theorem e459 [Identities X] (x y z : X) : ((b x y)*(T (b (b x y) y) z)) = ((T x z)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(T j z))) (e145 x y))) (e99 (b x y) x z))
theorem e460 [Identities X] (x y : X) : ((T x y)*(b x (1:X))) = (b x (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e249 x y)) (e459 x (1:X) y)))
theorem e461 [Identities X] (x y : X) : (s (T (T x (b x (1:X))) y) (T x (b x (1:X)))) = (b x (T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e458 x y))) (e460 x y))
theorem e462 [Identities X] (x y : X) : (s (s (T x y) x) (T x y)) = (s (1:X) x) :=
  (e19 (s (1:X) x) (T x y) (s (T x y) x) (e104 x y))
theorem e463 [Identities X] (x y : X) : (x*(s ((T x y)*(b x (1:X))) (T x y))) = (K (T x y) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) j)) (e462 x y))) (e206 (T x y) x)))
theorem e464 [Identities X] (x y : X) : (x*(s ((b x (1:X))*(T (b (b x (1:X)) (1:X)) y)) (T x y))) = (K (T x y) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(s j (T x y)))) (Eq.symm (e459 x (1:X) y)))) (e463 x y))
theorem e465 [Identities X] (x y : X) : (s (b (T x y) x) (b (T x y) (1:X))) = x :=
  (e19 x (b (T x y) (1:X)) (b (T x y) x) (e375 x y))
theorem e466 [Identities X] (x y z : X) : ((b x (1:X))*(T (b (b x (1:X)) (b x y)) z)) = (b x (T y z)) :=
  (Eq.trans (e248 x (b x y) z) (congrArg (fun j : X => (b x (T j z))) (e3 x y)))
theorem e467 [Identities X] (x y z : X) : (T (T (s x y) z) y) = (T (b y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e43 x y))) (e63 (s x y) y z)))
theorem e468 [Identities X] (x y z : X) : (s (x*(T (b x y) z)) x) = (T (s y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e467 y x z))) (e65 x (T (s y x) z)))
theorem e469 [Identities X] (x y z : X) : (s (b x (T y z)) (b x (1:X))) = (T (s (b x y) (b x (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (1:X)))) (e466 x y z))) (e468 (b x (1:X)) (b x y) z))
theorem e470 [Identities X] (x y z : X) : (s (b (T x y) (T x z)) (b (T x y) (1:X))) = (T x z) :=
  (Eq.trans (e469 (T x y) x z) (congrArg (fun j : X => (T j z)) (e465 x y)))
theorem e471 [Identities X] (x y z : X) : ((T x y)*(b (T x z) (1:X))) = (b (T x z) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T x z) (1:X)))) (e470 x z y))) (e17 (b (T x z) (T x y)) (b (T x z) (1:X))))
theorem e472 [Identities X] (x y z : X) : (T (x*(s ((b x (1:X))*(T (b (b x (1:X)) (1:X)) y)) (T x y))) z) = ((T x z)*(s ((T x y)*(b (T x z) (1:X))) (T x y))) :=
  (Eq.symm (Eq.trans (e383 x z (T x y)) (congrArg (fun j : X => (T (x*(s j (T x y))) z)) (Eq.symm (e459 x (1:X) y)))))
theorem e473 [Identities X] (x y z : X) : (T (x*(s ((b x (1:X))*(T (b (b x (1:X)) (1:X)) y)) (T x y))) z) = ((T x z)*(s (b (T x z) (T x y)) (T x y))) :=
  (Eq.trans (e472 x y z) (congrArg (fun j : X => ((T x z)*(s j (T x y)))) (e471 x y z)))
theorem e474 [Identities X] (x y z : X) : ((T x y)*(s (b (T x y) (T x z)) (T x z))) = (T (K (T x z) (s (1:X) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e464 x z))) (e473 x z y)))
theorem e475 [Identities X] (x y z : X) : (s (s (T x y) (T x z)) (T x y)) = (s (1:X) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (T x y) (T x z)) j)) (e454 x z y))) (e165 (s (T x y) (T x z)) (s (1:X) (T x z))))
theorem e476 [Identities X] (x y z : X) : ((T x y)*(s ((T x z)*(b (T x y) (1:X))) (T x z))) = (K (T x z) (s (1:X) (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x z) j)) (e475 x z y))) (e206 (T x z) (T x y))))
theorem e477 [Identities X] (x y z : X) : ((T x y)*(s (b (T x y) (T x z)) (T x z))) = (K (T x z) (s (1:X) (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(s j (T x z)))) (e471 x z y))) (e476 x y z))
theorem e478 [Identities X] (x y z : X) : (K (T x y) (s (1:X) (T x z))) = (T (K (T x y) (s (1:X) x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e474 x z y)) (e477 x z y)))
theorem e479 [Identities X] (x y : X) : (K (T x y) (b (T x y) (1:X))) = (T (K (T x y) (s (1:X) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e478 x y y)) (e144 (T x y))))
theorem e480 [Identities X] (x y : X) : (T (s ((T x y)*(s (1:X) x)) (T x y)) (s (T x y) x)) = (L (s (1:X) x) (T x y) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s ((T x y)*(s (1:X) x)) (T x y)) j)) (e104 x y))) (e176 (T x y) (s (1:X) x)))
theorem e481 [Identities X] (x y z : X) : (T (s x (y*x)) z) = (R (T (s (1:X) y) z) y x) :=
  (Eq.symm (Eq.trans (e55 (s (1:X) y) z y x) (congrArg (fun j : X => (T j z)) (e293 y x))))
theorem e482 [Identities X] (x y z : X) : ((T (s x (y*x)) z)*(y*x)) = (((T (s (1:X) y) z)*y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (Eq.symm (e481 x y z)))) (e72 (T (s (1:X) y) z) y x))
theorem e483 [Identities X] (x y z : X) : ((x*y)*(T (b (x*y) y) z)) = (((T (s (1:X) x) z)*x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e482 y x z)) (e100 y (x*y) z)))
theorem e484 [Identities X] (x y z : X) : ((x*y)*(T (b (x*y) y) z)) = ((x*(T (b x (1:X)) z))*y) :=
  (Eq.trans (e483 x y z) (congrArg (fun j : X => (j*y)) (e100 (1:X) x z)))
theorem e485 [Identities X] (x y : X) : ((x*(T (b x (1:X)) y))*x) = (x*(x*(T (b x (1:X)) y))) :=
  (Eq.trans (Eq.symm (e484 x x y)) (e251 x x y))
theorem e486 [Identities X] (x y : X) : (T x (x*(T (b x (1:X)) y))) = x :=
  (e25 (x*(T (b x (1:X)) y)) x x (e485 x y))
theorem e487 [Identities X] (x y : X) : (T (s (1:X) x) (s (T x y) x)) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) x) j)) (e103 x y))) (e486 (s (1:X) x) y))
theorem e488 [Identities X] (x y z : X) : (T (s (x*(s (1:X) y)) x) (s (T y z) y)) = (s (x*(s (1:X) y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e487 y z))) (e66 x (s (1:X) y) (s (T y z) y))))
theorem e489 [Identities X] (x y : X) : (s ((T x y)*(s (1:X) x)) (T x y)) = (L (s (1:X) x) (T x y) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e480 x y)) (e488 (T x y) x y)))
theorem e490 [Identities X] (x y : X) : (T (L (s (1:X) x) (T x y) (s (1:X) x)) x) = (s ((T x y)*(b x (1:X))) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e489 x y))) (e67 (T x y) (1:X) x))
theorem e491 [Identities X] (x y : X) : (s ((T x y)*(b x (1:X))) (T x y)) = (L (b x (1:X)) (T x y) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (e490 x y)) (e331 (1:X) x (T x y) (s (1:X) x)))
theorem e492 [Identities X] (x y : X) : (x*(L (b x (1:X)) (T x y) (s (1:X) x))) = (K (T x y) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e491 x y))) (e463 x y))
theorem e493 (x y z : X) : (L (b (T x y) z) (T x y) y) = (b (x*y) (y*z)) :=
  (Eq.trans (e209 (T x y) z y) (congrArg (fun j : X => (b j (y*z))) (e23 y x)))
theorem e494 (x y z : X) : ((x*y)*(L z (T x y) y)) = (y*((T x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L z (T x y) y))) (e23 y x))) (e37 y (T x y) z))
theorem e495 [Identities X] (x y z u w : X) : ((x*y)*(L (L z (T x y) y) u w)) = (y*((T x y)*(L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e190 z u w (T x y) y))) (e494 x y (L z u w)))
theorem e496 [Identities X] (x y z u w : X) : ((x*y)*(L (b (x*y) (y*z)) u w)) = (y*((T x y)*(L (b (T x y) z) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(L j u w))) (e493 x y z))) (e495 x y (b (T x y) z) u w))
theorem e497 [Identities X] (x y z u : X) : (x*((T y x)*(L (b (T y x) (1:X)) z u))) = ((y*x)*(L (b (y*x) x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*(L (b (y*x) j) z u))) (e11 x))) (e496 y x (1:X) z u)))
theorem e498 [Identities X] (x y z u : X) : (x*((T y x)*(L (b (T y x) (1:X)) z u))) = ((y*(L (b y (1:X)) z u))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e497 x y z u))) (e189 y x z u))
theorem e499 [Identities X] (x y z u : X) : ((T x y)*(L (b (T x y) (1:X)) z u)) = (T (x*(L (b x (1:X)) z u)) y) :=
  (Eq.symm (e25 y ((T x y)*(L (b (T x y) (1:X)) z u)) (x*(L (b x (1:X)) z u)) (e498 y x z u)))
theorem e500 [Identities X] (x y z : X) : (T (x*(L (b x (1:X)) (T x y) z)) y) = ((T x y)*(b (z*(T x y)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e38 (T x y) z))) (e499 x y (T x y) z)))
theorem e501 [Identities X] (x y : X) : (T (x*(L (b x (1:X)) (T x y) (s (1:X) x))) y) = ((T x y)*(b (s (T x y) x) (s (1:X) x))) :=
  (Eq.trans (e500 x y (s (1:X) x)) (congrArg (fun j : X => ((T x y)*(b j (s (1:X) x)))) (e104 x y)))
theorem e502 [Identities X] (x y : X) : ((T x y)*(b (s (T x y) x) (s (1:X) x))) = (T (K (T x y) (s (1:X) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e492 x y))) (e501 x y)))
theorem e503 [Identities X] (x y : X) : ((T x y)*(b (s (T x y) x) (s (1:X) x))) = (K (T x y) (b (T x y) (1:X))) :=
  (Eq.trans (e502 x y) (Eq.symm (e479 x y)))
theorem e504 [Identities X] (x y : X) : (b (s (T x y) x) (s (1:X) x)) = (s (1:X) (T x y)) :=
  (e2 (T x y) (s (1:X) (T x y)) (K (T x y) (b (T x y) (1:X))) (b (s (T x y) x) (s (1:X) x)) (Eq.symm (e166 (T x y))) (e503 x y))
theorem e505 [Identities X] (x y : X) : (b (s (T (T x (b x (1:X))) y) (T x (b x (1:X)))) (b x (1:X))) = (s (1:X) (T (T x (b x (1:X))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (T (T x (b x (1:X))) y) (T x (b x (1:X)))) j)) (e451 (1:X) x))) (e504 (T x (b x (1:X))) y))
theorem e506 [Identities X] (x y : X) : (b (b x (T x y)) (b x (1:X))) = (s (1:X) (T (T x (b x (1:X))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x (1:X)))) (e461 x y))) (e505 x y))
theorem e507 [Identities X] (x y z : X) : (T (T (T x y) z) x) = (T (T x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e407 x y))) (e63 (T x y) x z)))
theorem e508 [Identities X] (x y z : X) : (T x (T (T x y) z)) = x :=
  (e1 (T (T x y) z) x (e507 x y z))
theorem e509 [Identities X] (x y z : X) : (K x (T (T x y) z)) = (1:X) :=
  (e0 x (T (T x y) z) (e508 x y z))
theorem e510 [Identities X] (x y : X) : (T (b x (1:X)) (b x (T x y))) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e249 x y))) (e486 (b x (1:X)) y))
theorem e511 [Identities X] (x y : X) : (T (b x (T x y)) (b x (1:X))) = (b x (T x y)) :=
  (e1 (b x (1:X)) (b x (T x y)) (e510 x y))
theorem e512 (x y z : X) : (x*(y*(b y (T z x)))) = (z*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e3 y (T z x))))) (e23 x z))
theorem e513 (x y z : X) : (L (b x (T y z)) x z) = (b (z*x) (y*z)) :=
  (Eq.trans (e30 (b x (T y z)) x z) (congrArg (fun j : X => (b (z*x) j)) (e512 z x y)))
theorem e514 [Identities X] (x y z u : X) : (L (T (b x (T y z)) u) x z) = (T (b (z*x) (y*z)) u) :=
  (Eq.trans (e41 (b x (T y z)) u x z) (congrArg (fun j : X => (T j u)) (e513 x y z)))
theorem e515 [Identities X] (x y : X) : (T (b (x*y) (y*x)) (b y (1:X))) = (L (b y (T y x)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e511 y x))) (e514 y y x (b y (1:X)))))
theorem e516 (x y : X) : (K x y) = (L (b x (T x y)) x y) :=
  (Eq.trans (e5 x y) (Eq.symm (e513 x x y)))
theorem e517 [Identities X] (x y : X) : (K x y) = (T (b (y*x) (x*y)) (b x (1:X))) :=
  (Eq.trans (e516 x y) (Eq.symm (e515 y x)))
theorem e518 [Identities X] (x y : X) : (T (K x y) (b x (1:X))) = (K x y) :=
  (Eq.symm (Eq.trans (e517 x y) (congrArg (fun j : X => (T j (b x (1:X)))) (Eq.symm (e5 x y)))))
theorem e519 [Identities X] (x y : X) : (T (b x (1:X)) (K x y)) = (b x (1:X)) :=
  (e1 (K x y) (b x (1:X)) (e518 x y))
theorem e520 [Identities X] (x y z : X) : (T (b (x*y) x) (K y z)) = (L (b y (1:X)) y x) :=
  (Eq.trans (e250 x y (K y z)) (congrArg (fun j : X => (L j y x)) (e519 y z)))
theorem e521 [Identities X] (x y z : X) : (T (b (x*y) x) (K y z)) = (b (x*y) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e520 x y z))) (e38 y x))
theorem e522 [Identities X] (x y z : X) : (T (K x y) (b (z*x) z)) = (K x y) :=
  (e1 (b (z*x) z) (K x y) (e521 z x y))
theorem e523 [Identities X] (x y : X) : (T (K (b x (1:X)) y) x) = (K (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K (b x (1:X)) y) j)) (e26 x x))) (e522 (b x (1:X)) y x))
theorem e524 [Identities X] (x y : X) : (T x (K (b x (1:X)) y)) = x :=
  (e1 (K (b x (1:X)) y) x (e523 x y))
theorem e525 [Identities X] (x : X) : (T x (1:X)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e509 (b x (1:X)) (1:X) (1:X)))) (e524 x (T (T (b x (1:X)) (1:X)) (1:X))))
theorem e526 [Identities X] (x : X) : (T (1:X) x) = (1:X) :=
  (e1 x (1:X) (e525 x))
theorem e527 [Identities X] (x y z u : X) : (b x (y*(T (b y (x*z)) u))) = ((b x y)*(T (b (b x y) z) u)) :=
  (e117 x ((b x y)*(T (b (b x y) z) u)) (y*(T (b y (x*z)) u)) (e253 x y z u))
theorem e528 [Identities X] (x y z u : X) : ((b x y)*(T (b (b x y) (b x z)) u)) = (b x (y*(T (b y z) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*(T (b y j) u)))) (e3 x z))) (e527 x y (b x z) u)))
theorem e529 [Identities X] (x y z u : X) : ((T x y)*(T (b (b y (x*y)) (b y z)) u)) = (b y ((x*y)*(T (b (x*y) z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b (b y (x*y)) (b y z)) u))) (Eq.symm (e13 x y)))) (e528 y (x*y) z u))
theorem e530 [Identities X] (x y z u : X) : (b x ((y*x)*(T (b (y*x) z) u))) = ((T y x)*(T (b (T y x) (b x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T y x)*(T (b j (b x z)) u))) (Eq.symm (e13 y x)))) (e529 y x z u)))
theorem e531 [Identities X] (x y z u : X) : (b x (y*(x*(T (b x (b y z)) u)))) = ((T y x)*(T (b (T y x) (b x z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e357 y x z u))) (e530 x y z u))
theorem e532 [Identities X] (x y z u : X) : ((x*(T (b x (s y z)) u))*z) = (x*(z*(T (b z (b x y)) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(z*(T (b z (b x j)) u)))) (e17 y z))) (e361 x z (s y z) u)))
theorem e533 [Identities X] (x y z u : X) : (b x (y*(x*(T (b x (b y z)) u)))) = (T (y*(T (b y (s z x)) u)) x) :=
  (Eq.symm (Eq.trans (e13 (y*(T (b y (s z x)) u)) x) (congrArg (fun j : X => (b x j)) (e532 y z x u))))
theorem e534 [Identities X] (x y z u : X) : ((T x y)*(T (b (T x y) (b y z)) u)) = (T (x*(T (b x (s z y)) u)) y) :=
  (Eq.trans (Eq.symm (e531 y x z u)) (e533 y x z u))
theorem e535 [Identities X] (x y z u : X) : (T (x*(T (b x (s (y*z) y)) u)) y) = ((T x y)*(T (b (T x y) z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(T (b (T x y) j) u))) (e9 y z))) (e534 x y (y*z) u)))
theorem e536 [Identities X] (x y z u : X) : ((T x y)*(T (b (T x y) (T z y)) u)) = (T (x*(T (b x z) u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(T (b x j) u)) y)) (e65 y z))) (e535 x y (T z y) u)))
theorem e537 [Identities X] (x y z : X) : ((T x y)*(T (b (T x y) (1:X)) z)) = (T (x*(T (b x (1:X)) z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(T (b (T x y) j) z))) (e526 y))) (e536 x y (1:X) z))
theorem e538 [Identities X] (x y z : X) : (b (T x y) (T (x*(T (b x (1:X)) z)) y)) = (T (b (T x y) (1:X)) z) :=
  (e117 (T x y) (T (b (T x y) (1:X)) z) (T (x*(T (b x (1:X)) z)) y) (e537 x y z))
theorem e539 [Identities X] (x y z : X) : (T (b (T x y) (1:X)) (b x (T x z))) = (b (T x y) (T (x*(b x (1:X))) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (T (x*j) y))) (e510 x z))) (e538 x y (b x (T x z)))))
theorem e540 [Identities X] (x y z : X) : (T (b (T x y) (1:X)) (b x (T x z))) = (b (T x y) (T (1:X) y)) :=
  (Eq.trans (e539 x y z) (congrArg (fun j : X => (b (T x y) (T j y))) (e3 x (1:X))))
theorem e541 [Identities X] (x y z : X) : (T (b (T x y) (1:X)) (b x (T x z))) = (b (T x y) (1:X)) :=
  (Eq.trans (e540 x y z) (congrArg (fun j : X => (b (T x y) j)) (e526 y)))
theorem e542 [Identities X] (x y : X) : (T (b x (1:X)) ((T x y)*(b x (1:X)))) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e459 x (1:X) y))) (e486 (b x (1:X)) y))
theorem e543 [Identities X] (x y : X) : (R (b x (1:X)) (T x y) (b x (1:X))) = (T (b x (1:X)) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (T x y) (b x (1:X)))) (e542 x y))) (e137 (b x (1:X)) (T x y)))
theorem e544 [Identities X] (x y z u : X) : ((x*y)*(R (b (y*(T x y)) y) z u)) = (y*((T x y)*(R (b (T x y) (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e280 y (T x y) z u)))) (e494 x y (R (b (T x y) (1:X)) z u)))
theorem e545 [Identities X] (x y z u : X) : (x*((T y x)*(R (b (T y x) (1:X)) z u))) = ((y*x)*(R (b (y*x) x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*(R (b j x) z u))) (e23 x y))) (e544 y x z u)))
theorem e546 [Identities X] (x y z u : X) : ((R (s x y) z u)*y) = (y*(R (b y x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(R j z u))) (e43 x y))) (e56 y (s x y) z u)))
theorem e547 [Identities X] (x y z u w : X) : (R (R x y z) u w) = (R (R x u w) y z) :=
  Identities.RR x y z u w
theorem e548 [Identities X] (x y z u : X) : (R (R (s (1:X) x) y z) x u) = (R (s u (x*u)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e293 x u))) (e547 (s (1:X) x) x u y z)))
theorem e549 [Identities X] (x y z u : X) : ((R (s x (y*x)) z u)*(y*x)) = (((R (s (1:X) y) z u)*y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (e548 y z u x))) (e72 (R (s (1:X) y) z u) y x))
theorem e550 [Identities X] (x y z u : X) : ((x*y)*(R (b (x*y) y) z u)) = (((R (s (1:X) x) z u)*x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e549 y x z u)) (e546 y (x*y) z u)))
theorem e551 [Identities X] (x y z u : X) : ((x*y)*(R (b (x*y) y) z u)) = ((x*(R (b x (1:X)) z u))*y) :=
  (Eq.trans (e550 x y z u) (congrArg (fun j : X => (j*y)) (e546 (1:X) x z u)))
theorem e552 [Identities X] (x y z u : X) : (x*((T y x)*(R (b (T y x) (1:X)) z u))) = ((y*(R (b y (1:X)) z u))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e545 x y z u))) (e551 y x z u))
theorem e553 [Identities X] (x y z u : X) : ((T x y)*(R (b (T x y) (1:X)) z u)) = (T (x*(R (b x (1:X)) z u)) y) :=
  (Eq.symm (e25 y ((T x y)*(R (b (T x y) (1:X)) z u)) (x*(R (b x (1:X)) z u)) (e552 y x z u)))
theorem e554 [Identities X] (x y z : X) : (T (x*(R (b x (1:X)) (T x y) z)) y) = ((s z ((T x y)*z))*(T x y)) :=
  (Eq.symm (Eq.trans (e295 z (T x y)) (e553 x y (T x y) z)))
theorem e555 [Identities X] (x y : X) : (T (x*(R (b x (1:X)) (T x y) (b x (1:X)))) y) = ((s (b x (1:X)) (b x (T x y)))*(T x y)) :=
  (Eq.trans (e554 x y (b x (1:X))) (congrArg (fun j : X => ((s (b x (1:X)) j)*(T x y))) (e460 x y)))
theorem e556 [Identities X] (x y : X) : ((s (b x (1:X)) (b x (T x y)))*(T x y)) = (T (x*(T (b x (1:X)) (T x y))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) y)) (e543 x y))) (e555 x y)))
theorem e557 [Identities X] (x y : X) : (T (x*(T (b x (1:X)) (T x y))) y) = ((b (T x y) (1:X))*(T x y)) :=
  (Eq.trans (Eq.symm (e537 x y (T x y))) (e23 (T x y) (b (T x y) (1:X))))
theorem e558 [Identities X] (x y : X) : (s (b x (1:X)) (b x (T x y))) = (b (T x y) (1:X)) :=
  (Eq.symm (e16 (s (b x (1:X)) (b x (T x y))) (T x y) (T (x*(T (b x (1:X)) (T x y))) y) (b (T x y) (1:X)) (e556 x y) (Eq.symm (e557 x y))))
theorem e559 [Identities X] (x y : X) : (T (b (T x y) (1:X)) (b x (T x y))) = (b (b x (T x y)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (T x y)))) (e558 x y))) (e43 (b x (1:X)) (b x (T x y))))
theorem e560 [Identities X] (x y : X) : (b (b x (T x y)) (b x (1:X))) = (b (T x y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e541 x y y)) (e559 x y)))
theorem e561 [Identities X] (x y : X) : (s (1:X) (T (T x (b x (1:X))) y)) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (e506 x y)) (e560 x y))
theorem e562 [Identities X] (x y : X) : (T (T x (b x (1:X))) y) = (b (b (T x y) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e561 x y))) (e97 (1:X) (T (T x (b x (1:X))) y))))
theorem e563 [Identities X] (x y : X) : (b (b (T x y) (1:X)) (1:X)) = (T (b (b x (1:X)) (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e145 x (1:X)))) (e562 x y)))
theorem e564 [Identities X] (x y : X) : (x*(b (b (T y x) (1:X)) (1:X))) = ((b (b y (1:X)) (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e563 y x)))) (e23 x (b (b y (1:X)) (1:X))))
theorem e565 [Identities X] (x y : X) : (T x (b (T x y) (1:X))) = (b (b x (1:X)) (1:X)) :=
  (e449 y x (1:X) (b (b x (1:X)) (1:X)) (e564 y x))
theorem e566 [Identities X] (x y : X) : (T x (b (T x y) (1:X))) = (T x (b x (1:X))) :=
  (Eq.symm (Eq.trans (e145 x (1:X)) (Eq.symm (e565 x y))))
theorem e567 [Identities X] (x : X) : (K (s (1:X) x) x) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (1:X) x) j)) (e97 (1:X) x))) (e149 x))
theorem e568 [Identities X] (x : X) : (K (b (b x (1:X)) (1:X)) (b x (1:X))) = (K x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b x (1:X)))) (e165 (1:X) x))) (e567 (b x (1:X)))))
theorem e569 (x y z : X) : ((s x (b y x))*z) = (y*z) :=
  (e20 (s x (b y x)) y z (e165 x y))
theorem e570 (x y z : X) : (b x ((s y (b x y))*z)) = z :=
  (e2 (s y (b x y)) z (x*(b x ((s y (b x y))*z))) (b x ((s y (b x y))*z)) (Eq.symm (e3 x ((s y (b x y))*z))) (e569 y x (b x ((s y (b x y))*z))))
theorem e571 [Identities X] (x : X) : (K (b (b x (1:X)) (1:X)) (b x (1:X))) = (b x (b (b x (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e46 (b x (1:X))))) (e570 x (1:X) (K (b (b x (1:X)) (1:X)) (b x (1:X))))))
theorem e572 [Identities X] (x : X) : (b x (b (b x (1:X)) (1:X))) = (K x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e568 x)) (e571 x)))
theorem e573 [Identities X] (x : X) : (b x (T x (b x (1:X)))) = (K x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e145 x (1:X))))) (e572 x))
theorem e574 [Identities X] (x : X) : (x*(K x (b x (1:X)))) = (T x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e573 x))) (e3 x (T x (b x (1:X)))))
theorem e575 [Identities X] (x y : X) : (T x (b (T x y) (1:X))) = (x*(K x (b x (1:X)))) :=
  (Eq.symm (Eq.trans (e574 x) (Eq.symm (e566 x y))))
theorem e576 [Identities X] (x y : X) : (T (K x (b x (1:X))) y) = (K x (b x (1:X))) :=
  (e446 x y (K x (b x (1:X))) (e575 x y))
theorem e577 [Identities X] (x y : X) : (T x (K y (b y (1:X)))) = x :=
  (e1 (K y (b y (1:X))) x (e576 y x))
theorem e578 [Identities X] (x y : X) : (T x (K (b y (1:X)) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e374 y))) (e577 x (b y (1:X))))
theorem e579 [Identities X] (x y : X) : ((K (b x (1:X)) x)*y) = (y*(K (b x (1:X)) x)) :=
  (Eq.symm (e373 (K (b x (1:X)) x) y ((K (b x (1:X)) x)*y) (e578 (((K (b x (1:X)) x)*y)*(s (1:X) (K (b x (1:X)) x))) x)))
theorem e580 [Identities X] (x y : X) : (T (b x y) ((b x y)*(b y x))) = (b x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) ((b x y)*j))) (e164 x y))) (e194 (b x y) (b x y) x))
theorem e581 [Identities X] (x y z : X) : ((b x y)*(T (b (b x y) (1:X)) z)) = (b x (y*(T (b y x) z))) :=
  (Eq.symm (e117 x ((b x y)*(T (b (b x y) (1:X)) z)) (y*(T (b y x) z)) (e254 x y z)))
theorem e582 [Identities X] (x y z : X) : (K (b x (s x (b y z))) x) = (b y (z*(T (b z y) x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e122 x (b y z)))) (e581 y z x))
theorem e583 [Identities X] (x y z : X) : (K (b (x*(b y z)) x) (x*(b y z))) = (b y (z*(T (b z y) (x*(b y z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (x*(b y z)) j) (x*(b y z)))) (e15 x (b y z)))) (e582 (x*(b y z)) y z))
theorem e584 [Identities X] (x y : X) : (K (b ((b x y)*(b y x)) (b x y)) ((b x y)*(b y x))) = (b y (x*(b x y))) :=
  (Eq.trans (e583 (b x y) y x) (congrArg (fun j : X => (b y (x*j))) (e580 x y)))
theorem e585 [Identities X] (x y : X) : (K (b ((b x y)*(b y x)) (b x y)) ((b x y)*(b y x))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e584 x y))) (e34 y x))
theorem e586 [Identities X] (x y : X) : (s (K (b x (s x y)) x) y) = (T (s (1:X) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (Eq.symm (e122 x y)))) (e468 y (1:X) x))
theorem e587 [Identities X] (x y : X) : (s (K (b (x*y) x) (x*y)) y) = (T (s (1:X) y) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K (b (x*y) j) (x*y)) y)) (e15 x y))) (e586 (x*y) y))
theorem e588 [Identities X] (x y : X) : (T (s (1:X) (b x y)) ((b y x)*(b x y))) = (s (1:X) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x y))) (e585 y x))) (e587 (b y x) (b x y))))
theorem e589 [Identities X] (x y z : X) : (b (s (1:X) x) (L (b x (1:X)) y z)) = (x*(L (T (b x (1:X)) x) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (L j y z))) (e44 x))) (e275 x (T (b x (1:X)) x) y z))
theorem e590 [Identities X] (x y z : X) : (b (s (1:X) x) (L (b x (1:X)) y z)) = ((L (b x (1:X)) y z)*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e589 x y z))) (e77 x (b x (1:X)) y z))
theorem e591 [Identities X] (x y : X) : ((L (b (b x y) (1:X)) (b x y) x)*(b x y)) = (b (s (1:X) (b x y)) (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (b x y)) j)) (e164 x y))) (e590 (b x y) (b x y) x)))
theorem e592 [Identities X] (x y : X) : (b (s (1:X) (b x y)) (b y x)) = ((b y x)*(b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x y))) (e164 x y))) (e591 x y)))
theorem e593 [Identities X] (x y : X) : ((s (1:X) (b x y))*((b y x)*(b x y))) = (b y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (b x y))*j)) (e592 x y))) (e3 (s (1:X) (b x y)) (b y x)))
theorem e594 [Identities X] (x y : X) : (T (s (1:X) (b x y)) ((b y x)*(b x y))) = (b ((b y x)*(b x y)) (b y x)) :=
  (Eq.trans (e13 (s (1:X) (b x y)) ((b y x)*(b x y))) (congrArg (fun j : X => (b ((b y x)*(b x y)) j)) (e593 x y)))
theorem e595 [Identities X] (x y : X) : (b ((b x y)*(b y x)) (b x y)) = (s (1:X) (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e588 y x)) (e594 y x)))
theorem e596 [Identities X] (x y : X) : (b ((b (x*y) x)*y) (b (x*y) x)) = (s (1:X) (b x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b (x*y) x)*j) (b (x*y) x))) (e9 x y))) (e595 (x*y) x))
theorem e597 [Identities X] (x y : X) : (b ((b (x*y) x)*y) (b (x*y) x)) = (s (1:X) y) :=
  (Eq.trans (e596 x y) (congrArg (fun j : X => (s (1:X) j)) (e9 x y)))
theorem e598 [Identities X] (x y : X) : (L (b x (1:X)) x (b (y*x) y)) = (s (1:X) x) :=
  (Eq.trans (e38 x (b (y*x) y)) (e597 y x))
theorem e599 [Identities X] (x : X) : (L (b x (1:X)) x (b x (1:X))) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x (b j (1:X)))) (e8 x))) (e598 x (1:X)))
theorem e600 [Identities X] (x y z : X) : (L (L (b x (1:X)) y z) x (b x (1:X))) = (L (s (1:X) x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e599 x))) (e190 (b x (1:X)) x (b x (1:X)) y z)))
theorem e601 (x y : X) : ((K (b x (1:X)) x)*(L y x (b x (1:X)))) = ((b x (1:X))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y x (b x (1:X))))) (Eq.symm (e27 x)))) (e37 (b x (1:X)) x y))
theorem e602 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(L (s (1:X) x) y z)) = ((b x (1:X))*(x*(L (b x (1:X)) y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e600 x y z))) (e601 x (L (b x (1:X)) y z)))
theorem e603 [Identities X] (x y z : X) : ((L (s (1:X) x) y z)*(K (b x (1:X)) x)) = ((b x (1:X))*(x*(L (b x (1:X)) y z))) :=
  (Eq.trans (Eq.symm (e579 x (L (s (1:X) x) y z))) (e602 x y z))
theorem e604 [Identities X] (x y : X) : (s (x*(b (y*x) y)) x) = (L (s (1:X) x) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e38 x y))) (e332 x (1:X) x y))
theorem e605 [Identities X] (x y z : X) : (((s x y)*y)*(T (b x (s x y)) z)) = ((s x y)*(y*(T (b y (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s x y)*y)*(T j z))) (e110 y x))) (e153 (s x y) y (b y (1:X)) z))
theorem e606 [Identities X] (x y z : X) : ((s x y)*(y*(T (b y (1:X)) z))) = (x*(T (b x (s x y)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b x (s x y)) z))) (e17 x y))) (e605 x y z)))
theorem e607 [Identities X] (x y : X) : ((s x y)*((b y (1:X))*y)) = (x*(T (b x (s x y)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e23 y (b y (1:X))))) (e606 x y y))
theorem e608 [Identities X] (x y : X) : ((s x y)*(K (b y (1:X)) y)) = (x*(T (b x (s x y)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (Eq.symm (e27 y)))) (e607 x y))
theorem e609 [Identities X] (x y : X) : (((s x y)*(K (b y (1:X)) y))*y) = (x*(y*(T (b y (b x x)) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e608 x y)))) (e532 x x y y))
theorem e610 [Identities X] (x y : X) : (((s x y)*(K (b y (1:X)) y))*y) = (x*(y*(T (b y (1:X)) y))) :=
  (Eq.trans (e609 x y) (congrArg (fun j : X => (x*(y*(T (b y j) y)))) (e243 x)))
theorem e611 [Identities X] (x y : X) : (((s x y)*(K (b y (1:X)) y))*y) = (x*((b y (1:X))*y)) :=
  (Eq.trans (e610 x y) (congrArg (fun j : X => (x*j)) (e23 y (b y (1:X)))))
theorem e612 [Identities X] (x y : X) : (((s x y)*(K (b y (1:X)) y))*y) = (x*(K (b y (1:X)) y)) :=
  (Eq.trans (e611 x y) (congrArg (fun j : X => (x*j)) (Eq.symm (e27 y))))
theorem e613 [Identities X] (x y : X) : (((L (s (1:X) x) x y)*(K (b x (1:X)) x))*x) = ((x*(b (y*x) y))*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(K (b x (1:X)) x))*x)) (e604 x y))) (e612 (x*(b (y*x) y)) x))
theorem e614 [Identities X] (x y : X) : (((b x (1:X))*(x*(L (b x (1:X)) x y)))*x) = ((x*(b (y*x) y))*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e603 x x y))) (e613 x y))
theorem e615 [Identities X] (x y z u : X) : (((x*y)*(L (b (x*y) x) z u))*y) = ((x*y)*(y*(L (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (e188 (x*y) y x z u)) (e192 (x*y) y z u))
theorem e616 [Identities X] (x y z u : X) : ((x*(y*(L (b y (1:X)) z u)))*y) = ((x*y)*(y*(L (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e192 x y z u))) (e615 x y z u))
theorem e617 [Identities X] (x y : X) : (((b x (1:X))*x)*(x*(L (b x (1:X)) x y))) = ((x*(b (y*x) y))*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e614 x y)) (e616 (b x (1:X)) x x y)))
theorem e618 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(x*(L (b x (1:X)) x y))) = ((x*(b (y*x) y))*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(L (b x (1:X)) x y)))) (Eq.symm (e27 x)))) (e617 x y))
theorem e619 [Identities X] (x y : X) : (T (L x y x) y) = (T x (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e152 x y)) (e41 x y y x)))
theorem e620 [Identities X] (x y z u : X) : (T (L (L x y x) z u) y) = (L (T x (x*y)) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e619 x y))) (e41 (L x y x) y z u)))
theorem e621 [Identities X] (x y z u : X) : (T (L (L x y x) z u) y) = (T (L x z u) (x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e620 x y z u))) (e41 x (x*y) z u))
theorem e622 [Identities X] (x y z u : X) : (T (L (L x y z) u x) u) = (T (L x y z) (x*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e190 x u x y z))) (e621 x u y z))
theorem e623 [Identities X] (x y z u : X) : ((x*y)*(T (L x z u) (x*y))) = (x*(y*(T (L x z u) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e622 x z u y))) (e153 x y (L x z u) y))
theorem e624 [Identities X] (x y z u : X) : (x*(y*(T (L x z u) y))) = ((L x z u)*(x*y)) :=
  (Eq.trans (Eq.symm (e623 x y z u)) (e23 (x*y) (L x z u)))
theorem e625 [Identities X] (x y z u : X) : ((L x y z)*(x*u)) = (x*((L x y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e23 u (L x y z)))) (e624 x u y z)))
theorem e626 [Identities X] (x y z : X) : ((L x y z)*(K x (b x (1:X)))) = (x*((L x y z)*(s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (Eq.symm (e166 x)))) (e625 x y z (s (1:X) x)))
theorem e627 (x y : X) : (K x y) = (1:X) → (T x y) = x :=
  kt
theorem e628 [Identities X] (x y : X) : ((K x y)*(s (1:X) y)) = ((s (1:X) y)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) y))) (e94 y x))) (e17 ((s (1:X) y)*(K x y)) (s (1:X) y)))
theorem e629 [Identities X] (x y : X) : (T (s (1:X) x) (K y x)) = (s (1:X) x) :=
  (e25 (K y x) (s (1:X) x) (s (1:X) x) (e628 y x))
theorem e630 [Identities X] (x y : X) : (K (s (1:X) x) (K y x)) = (1:X) :=
  (e0 (s (1:X) x) (K y x) (e629 x y))
theorem e631 [Identities X] (x y : X) : (K x (K y (b x (1:X)))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (K y (b x (1:X))))) (e165 (1:X) x))) (e630 (b x (1:X)) y))
theorem e632 [Identities X] (x y : X) : (T x (K y (b x (1:X)))) = x :=
  (e627 x (K y (b x (1:X))) (e631 x y))
theorem e633 [Identities X] (x y z u : X) : ((L x y z)*(K u (b x (1:X)))) = ((K u (b x (1:X)))*(L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K u (b x (1:X)))*(L j y z))) (e632 x u))) (e77 (K u (b x (1:X))) x y z)))
theorem e634 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(L x y z)) = (x*((L x y z)*(s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e626 x y z)) (e633 x y z x)))
theorem e635 (x y : X) : (R (s (1:X) x) x (b x y)) = (s (b x y) y) :=
  (Eq.trans (e293 x (b x y)) (congrArg (fun j : X => (s (b x y) j)) (e3 x y)))
omit [One X] [Laws X] in
theorem e636 (x y z : X) : x = y → (z*x) = (z*y) :=
  congrArg (fun j : X => z*j)
theorem e637 (x y z : X) : (x*(y*(b y z))) = (x*z) :=
  (e636 (y*(b y z)) z x (e3 y z))
theorem e638 (x y z : X) : ((s x (y*(b y z)))*z) = x :=
  (Eq.trans (Eq.symm (e637 (s x (y*(b y z))) y z)) (e17 x (y*(b y z))))
theorem e639 (x y z : X) : ((R x y (b y z))*z) = ((x*y)*(b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (Eq.symm (e48 x y (b y z))))) (e638 ((x*y)*(b y z)) y z))
theorem e640 [Identities X] (x y z u w : X) : ((L (R x y (b y z)) u w)*z) = (((L x u w)*y)*(b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e168 x u w y (b y z)))) (e639 (L x u w) y z))
theorem e641 [Identities X] (x y z u : X) : ((L (s (b x y) y) z u)*y) = (((L (s (1:X) x) z u)*x)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j z u)*y)) (e635 x y))) (e640 (s (1:X) x) x y z u))
theorem e642 [Identities X] (x y z u : X) : (((L (s (1:X) x) y z)*x)*(b x u)) = (u*(L (b u (b x u)) y z)) :=
  (Eq.trans (Eq.symm (e641 x u y z)) (e178 (b x u) u y z))
theorem e643 [Identities X] (x y z u : X) : ((x*(L (b x (1:X)) y z))*(b x u)) = (u*(L (b u (b x u)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x u))) (e178 (1:X) x y z))) (e642 x y z u))
theorem e644 [Identities X] (x y : X) : (x*(L (b x (b y x)) y (b y (1:X)))) = ((y*(s (1:X) y))*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*j)*(b y x))) (e599 y))) (e643 y y (b y (1:X)) x)))
theorem e645 [Identities X] (x y : X) : (x*(L (b x (b y x)) y (b y (1:X)))) = ((K y (b y (1:X)))*(b y x)) :=
  (Eq.trans (e644 x y) (congrArg (fun j : X => (j*(b y x))) (Eq.symm (e166 y))))
theorem e646 [Identities X] (x y z u : X) : (x*(y*(L (b y (b x y)) z u))) = ((x*(L (b x (1:X)) z u))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e189 x y z u)) (e214 x y y z u)))
theorem e647 [Identities X] (x y : X) : (x*(y*(L (b y (b x y)) x (b x (1:X))))) = ((x*(s (1:X) x))*y) :=
  (Eq.trans (e646 x y x (b x (1:X))) (congrArg (fun j : X => ((x*j)*y)) (e599 x)))
theorem e648 [Identities X] (x y : X) : (x*((K x (b x (1:X)))*(b x y))) = ((x*(s (1:X) x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e645 y x))) (e647 x y))
theorem e649 [Identities X] (x y : X) : (x*((K x (b x (1:X)))*(b x y))) = ((K x (b x (1:X)))*y) :=
  (Eq.trans (e648 x y) (congrArg (fun j : X => (j*y)) (Eq.symm (e166 x))))
theorem e650 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(b x (L x y z))) = ((L x y z)*(s (1:X) x)) :=
  (e2 x ((L x y z)*(s (1:X) x)) ((K x (b x (1:X)))*(L x y z)) ((K x (b x (1:X)))*(b x (L x y z))) (Eq.symm (e634 x y z)) (e649 x (L x y z)))
theorem e651 [Identities X] (x : X) : (T x (s (1:X) x)) = (b (b x (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e128 x))) (e145 x (1:X)))
theorem e652 [Identities X] (x y : X) : (R (T x y) (s y x) x) = (T x (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T x j) (s y x) x)) (e17 y x))) (e137 x (s y x)))
theorem e653 [Identities X] (x : X) : (R x (s (1:X) x) x) = (T x (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s (1:X) x) x)) (e525 x))) (e652 x (1:X)))
theorem e654 [Identities X] (x y z u : X) : (s (L (R x (s (1:X) y) y) z u) y) = ((L x z u)*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e168 x z u (s (1:X) y) y))) (e61 (L x z u) y))
theorem e655 [Identities X] (x y z : X) : (s (L (T x (s (1:X) x)) y z) x) = ((L x y z)*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L j y z) x)) (e653 x))) (e654 x x y z))
theorem e656 [Identities X] (x y z : X) : (s (L (b (b x (1:X)) (1:X)) y z) x) = ((L x y z)*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L j y z) x)) (e651 x))) (e655 x y z))
theorem e657 [Identities X] (x y z : X) : ((L (s (1:X) x) y z)*(s (1:X) (s (1:X) x))) = (s (L (b x (1:X)) y z) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L (b j (1:X)) y z) (s (1:X) x))) (e97 (1:X) x))) (e656 (s (1:X) x) y z)))
theorem e658 [Identities X] (x y z : X) : ((K (s (1:X) x) (b (s (1:X) x) (1:X)))*(b (s (1:X) x) (L (s (1:X) x) y z))) = (s (L (b x (1:X)) y z) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e650 (s (1:X) x) y z))) (e657 x y z))
theorem e659 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(b (s (1:X) x) (L (s (1:X) x) y z))) = (s (L (b x (1:X)) y z) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (s (1:X) x) (L (s (1:X) x) y z)))) (e149 x))) (e658 x y z))
theorem e660 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(x*(L (b x (1:X)) y z))) = (s (L (b x (1:X)) y z) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e276 x y z))) (e659 x y z))
theorem e661 [Identities X] (x y : X) : ((x*(b (y*x) y))*(K (b x (1:X)) x)) = (s (L (b x (1:X)) x y) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (e618 x y)) (e660 x x y))

end AimBound.Cert
