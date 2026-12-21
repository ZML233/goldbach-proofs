import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq034

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:6720. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e19366 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y (K z u))*(u*w)) = v5 → ((T u (a z y x))*w) = v5 :=
  fun h1 => (e13392 z y u x w v5 (Eq.trans (congrArg (fun j : X => (j*(u*w))) (e9066 z y u x)) h1))
theorem e19367 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K w x))) = ((T x (a w u z))*y) :=
  (Eq.symm (e19366 z u w x y ((x*y)*(a z u (K w x))) (e13394 z u w x (x*y))))
theorem e19368 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K w x))) = ((L x z (K w u))*y) :=
  (Eq.trans (e19367 x y z u w) (congrArg (fun j : X => (j*y)) (Eq.symm (e15531 x z w u))))
theorem e19369 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (a x y z) u x)*(x*u)) = ((L x z (K u y))*(u*(a x y z))) :=
  (e12526 ((L (a x y z) u x)*(x*u)) ((x*(u*(a x y z)))*(a z y (K u x))) ((L x z (K u y))*(u*(a x y z))) (Eq.symm (e19365 x u y z)) (e19368 x (u*(a x y z)) z y u))
theorem e19370 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (a x y z) u x)*(x*u)) = (x*((a x y z)*u)) :=
  (Eq.symm (e12439 (x*((a x y z)*u)) ((L x z (K u y))*(u*(a x y z))) ((L (a x y z) u x)*(x*u)) (Eq.symm (e19363 x z u y)) (e19369 x y z u)))
theorem e19371 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(x*u)) = (x*((a x y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*u))) (e13154 x y z u))) (e19370 x y z u))
theorem e19372 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(a x y z))*u) ((a x y z)*(x*u))) = (a (a x y z) x u) :=
  (Eq.symm (Eq.trans (e12675 (a x y z) x u) (congrArg (fun j : X => (s (j*u) ((a x y z)*(x*u)))) (e8514 x y z))))
theorem e19373 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(a x y z))*u) (x*((a x y z)*u))) = (a (a x y z) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*(a x y z))*u) j)) (e19371 x y z u))) (e19372 x y z u))
theorem e19374 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x y z) x u) = (a x (a x y z) u) :=
  (Eq.symm (e12678 x (a x y z) u (a (a x y z) x u) (e19373 x y z u)))
theorem e19375 [Identities X] (x y z u w : X) : (b (R x y z) (x*u)) = w → (x*(b (R x y z) u)) = w :=
  fun h1 => (e13049 (x*u) (x*(b (R x y z) u)) w (Eq.trans (congrArg (fun j : X => (b j (x*u))) (e17739 x u y z)) h1))
theorem e19376 [Identities X] [FlexibleAll X] (x y z : X) : (b (s ((x*y)*z) (y*z)) ((a x y z)*x)) = (a (a x y z) x (y*z)) :=
  (Eq.symm (Eq.trans (e17530 (a x y z) x (y*z)) (congrArg (fun j : X => (b (s j (y*z)) ((a x y z)*x))) (e13598 x y z))))
theorem e19377 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x y z) ((a x y z)*x)) = (a (a x y z) x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((a x y z)*x))) (Eq.symm (e48 x y z)))) (e19376 x y z))
theorem e19378 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x y z) (x*(a x y z))) = (a (a x y z) x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y z) j)) (e8514 x y z))) (e19377 x y z))
theorem e19379 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (R x y z) (a x y z))) = (a (a x y z) x (y*z)) :=
  (e19375 x y z (a x y z) (a (a x y z) x (y*z)) (e19378 x y z))
theorem e19380 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (R x y z) (a x y z))) = (a x (a x y z) (y*z)) :=
  (Eq.symm (e12439 (a x (a x y z) (y*z)) (a (a x y z) x (y*z)) (x*(b (R x y z) (a x y z))) (Eq.symm (e19374 x y z (y*z))) (e19379 x y z)))
theorem e19381 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x ((x*y)*z)) (a x y z)) = (y*z) :=
  (e19 (y*z) (a x y z) (b x ((x*y)*z)) (Eq.symm (e13205 x y z)))
theorem e19382 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (a z x (L y x z))) = (x*(L y x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (a z x (L y x z)))) (e2156 z x y))) (e19381 z x (L y x z)))
theorem e19383 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(L y x z)) (a z x (L y x z))) = u → (b (a z x (L y x z)) (x*y)) = u :=
  fun h1 => (e12952 (x*y) (a z x (L y x z)) u (Eq.trans (congrArg (fun j : X => (T j (a z x (L y x z)))) (e19382 x y z)) h1))
theorem e19384 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y (L z y x)) (y*z)) = (y*(L z y x)) :=
  (e19383 y z x (y*(L z y x)) (e17142 y (L z y x) x))
theorem e19385 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (x*y) z (a z x y)) (z*(b z (R z x y)))) = (z*(L (b z (R z x y)) z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (x*y) z j) (z*(b z (R z x y))))) (Eq.symm (e13151 z x y)))) (e19384 (x*y) z (b z (R z x y))))
theorem e19386 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (x*y) z (a z x y)) (R z x y)) = (z*(L (b z (R z x y)) z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (x*y) z (a z x y)) j)) (e3 z (R z x y)))) (e19385 x y z))
theorem e19387 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (x*y) z (a z x y)) (R z x y)) = (z*(a z x y)) :=
  (Eq.trans (e19386 x y z) (congrArg (fun j : X => (z*j)) (Eq.symm (e13151 z x y))))
theorem e19388 [Identities X] [FlexibleAll X] (x y z u : X) : (s (T x (K y z)) (T u x)) = (b u (T x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (K y z)) j)) (e11788 u x y z))) (e12756 (T x (K y z)) u))
theorem e19389 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K z (T u w))) = (L x y (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e4001 w u z))) (e17932 x y w u z (K z u)))
theorem e19390 [Identities X] (x y z u w : X) : (K x (L (T (T y x) z) u w)) = (K x (L (T y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u w))) (e63 y z x))) (e3794 x (T y z) u w))
theorem e19391 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (T (R (T z (x*y)) x y) u)) = (K (x*y) (T ((z*x)*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) (T j u))) (e138 x y z))) (e14045 (x*y) (R (T z (x*y)) x y) u)))
theorem e19392 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (R (T (T z (x*y)) u) x y)) = (K (x*y) (T ((z*x)*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) j)) (Eq.symm (e55 (T z (x*y)) u x y)))) (e19391 x y z u))
theorem e19393 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (L (T (T z (x*y)) u) x y)) = (K (x*y) (T ((z*x)*y) u)) :=
  (Eq.symm (e12526 (K (x*y) (T ((z*x)*y) u)) (K (x*y) (R (T (T z (x*y)) u) x y)) (K (x*y) (L (T (T z (x*y)) u) x y)) (Eq.symm (e19392 x y z u)) (e10250 (x*y) (T (T z (x*y)) u) x y)))
theorem e19394 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (T ((z*x)*y) u)) = (K (x*y) (L (T z u) x y)) :=
  (Eq.symm (e12526 (K (x*y) (L (T z u) x y)) (K (x*y) (L (T (T z (x*y)) u) x y)) (K (x*y) (T ((z*x)*y) u)) (Eq.symm (e19390 (x*y) z u x y)) (e19393 x y z u)))
theorem e19395 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (T ((z*x)*y) u)) = (K (x*y) (T z u)) :=
  (Eq.symm (e12439 (K (x*y) (T z u)) (K (x*y) (L (T z u) x y)) (K (x*y) (T ((z*x)*y) u)) (Eq.symm (e10888 x y (T z u))) (e19394 x y z u)))
theorem e19396 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (a (x*y) z (a z x y)) u) z (K (x*y) (T ((z*x)*y) z))) = (s u (a (x*y) z (b ((x*y)*z) (T ((z*x)*y) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (a (x*y) z j) u) z (K (x*y) (T ((z*x)*y) z)))) (Eq.symm (e13275 z x y)))) (e17946 (x*y) z (T ((z*x)*y) z) u))
theorem e19397 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (a (x*y) z (a z x y)) u) z (K (x*y) (T z z))) = (s u (a (x*y) z (b ((x*y)*z) (T ((z*x)*y) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (a (x*y) z (a z x y)) u) z j)) (e19395 x y z z))) (e19396 x y z u))
theorem e19398 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (a (y*z) u (b ((y*z)*u) (T ((u*y)*z) u)))) = (L (b (a (y*z) u (a u y z)) x) u (K (y*z) u)) :=
  (Eq.symm (e12526 (L (b (a (y*z) u (a u y z)) x) u (K (y*z) u)) (L (b (a (y*z) u (a u y z)) x) u (K (y*z) (T u u))) (s x (a (y*z) u (b ((y*z)*u) (T ((u*y)*z) u)))) (Eq.symm (e19389 (b (a (y*z) u (a u y z)) x) u (y*z) u u)) (e19397 y z u x)))
theorem e19399 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (a (y*z) u (b ((y*z)*u) (T ((u*y)*z) u)))) = (b (a (y*z) u (a u y z)) x) :=
  (Eq.symm (e12439 (b (a (y*z) u (a u y z)) x) (L (b (a (y*z) u (a u y z)) x) u (K (y*z) u)) (s x (a (y*z) u (b ((y*z)*u) (T ((u*y)*z) u)))) (Eq.symm (e12490 (b (a (y*z) u (a u y z)) x) u (y*z))) (e19398 x y z u)))
theorem e19400 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (a (y*z) u (a u y z))) = (b (a (y*z) u (a u y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (a (y*z) u j))) (Eq.symm (e13275 u y z)))) (e19399 x y z u))
theorem e19401 [Identities X] [FlexibleAll X] (x y z u : X) : (T (a (x*y) z (a z x y)) u) = (a (x*y) z (a z x y)) :=
  (e16362 (T u (K (1:X) (1:X))) (T (a (x*y) z (a z x y)) u) (b (a (x*y) z (a z x y)) (T u (K (1:X) (1:X)))) (a (x*y) z (a z x y)) (e19388 u (1:X) (1:X) (a (x*y) z (a z x y))) (e19400 (T u (K (1:X) (1:X))) x y z))
theorem e19402 [Identities X] [FlexibleAll X] (x y z : X) : (R x y z) = ((x*(a x y z))*(a (y*z) x (a x y z))) :=
  (e12425 (y*z) (R x y z) (((y*z)*x)*(a x y z)) ((x*(a x y z))*(a (y*z) x (a x y z))) (Eq.symm (e10908 y z x)) (e13156 (y*z) x (a x y z)))
theorem e19403 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a x y z)) (R x y z)) = (a (y*z) x (a x y z)) :=
  (e117 (x*(a x y z)) (a (y*z) x (a x y z)) (R x y z) (Eq.symm (e19402 x y z)))
theorem e19404 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x y) z)*(T y x)) = ((T (b x y) z)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x y) z)*j)) (e18021 x y))) (e2768 (b x y) z (T y x))))
theorem e19405 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b y z))*(T y z)) = ((T (b z y) x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T y z))) (e12525 z y x))) (e19404 z y x))
theorem e19406 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b y z))*(T y z)) = (b (T (b y z) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y z))*j)) (Eq.symm (e12460 y z)))) (e2842 x (b y z) z))
theorem e19407 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (b x y) z) y) = ((T (b y x) z)*y) :=
  (Eq.symm (e12526 ((T (b y x) z)*y) ((K z (b x y))*(T x y)) (b (T (b x y) z) y) (Eq.symm (e19405 z x y)) (e19406 z x y)))
theorem e19408 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b (R x y z) (x*(a x y z))) u)*(R x y z)) = (b (T (a (y*z) x (a x y z)) u) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j u) (R x y z))) (e19403 x y z))) (e19407 (x*(a x y z)) (R x y z) u)))
theorem e19409 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b (R x y z) (x*(a x y z))) u)*(R x y z)) = (b (a (y*z) x (a x y z)) (R x y z)) :=
  (Eq.trans (e19408 x y z u) (congrArg (fun j : X => (b j (R x y z))) (e19401 y z x u)))
theorem e19410 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b (R x y z) (x*(a x y z))) u)*(R x y z)) = (x*(a x y z)) :=
  (Eq.symm (e12439 (x*(a x y z)) (b (a (y*z) x (a x y z)) (R x y z)) ((T (b (R x y z) (x*(a x y z))) u)*(R x y z)) (Eq.symm (e19387 y z x)) (e19409 x y z u)))
theorem e19411 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (x*(b (R x y z) (a x y z))) u)*(R x y z)) = (x*(a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j u)*(R x y z))) (e17738 x y z (a x y z)))) (e19410 x y z u))
theorem e19412 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (a x (a x y z) (y*z)) u)*(R x y z)) = (x*(a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j u)*(R x y z))) (e19380 x y z))) (e19411 x y z u))
theorem e19413 [Identities X] [FlexibleAll X] (x y z : X) : ((a x (a x y z) (y*z))*(R x y z)) = (x*(a x y z)) :=
  (e12526 ((a x (a x y z) (y*z))*(R x y z)) ((T (a x (a x y z) (y*z)) (K (s (1:X) (R (a x (a x y z) (y*z)) (1:X) (1:X))) (1:X)))*(R x y z)) (x*(a x y z)) (Eq.symm (e19360 (a x (a x y z) (y*z)) (1:X) (1:X) (1:X) (R x y z))) (e19412 x y z (K (s (1:X) (R (a x (a x y z) (y*z)) (1:X) (1:X))) (1:X))))
theorem e19414 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (a x x (L y z u)) ((L x z u)*y))*(R x (L x z u) y)) = (x*(a x (L x z u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x j ((L x z u)*y))*(R x (L x z u) y))) (e18008 x z u y))) (e19413 x (L x z u) y))
theorem e19415 [Identities X] [FlexibleAll X] (x y z u : X) : ((1:X)*(R x (L x y z) u)) = (x*(a x (L x y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R x (L x y z) u))) (e19354 x (L u y z) ((L x y z)*u)))) (e19414 x u y z))
theorem e19416 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x (L x y z) u)) = (R x (L x y z) u) :=
  (Eq.symm (e4773 (R x (L x y z) u) (x*(a x (L x y z) u)) (e19415 x y z u)))
theorem e19417 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x x (L y z u))) = (R x (L x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18008 x z u y))) (e19416 x z u y))
theorem e19418 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (L x y z) u) = (L x x (L u y z)) :=
  (Eq.symm (e17407 x (L u y z) (R x (L x y z) u) (e19417 x u y z)))
theorem e19419 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (1:X)) (b (L x y z) (1:X)) u) = (b (L x x (L (b u (1:X)) y z)) (1:X)) :=
  (Eq.trans (e17613 x (L x y z) u) (congrArg (fun j : X => (b j (1:X))) (e19418 x y z (b u (1:X)))))
theorem e19420 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (1:X)) (b (L x y z) (1:X)) u) = (L (b x (1:X)) x (L (b u (1:X)) y z)) :=
  (Eq.symm (e12439 (L (b x (1:X)) x (L (b u (1:X)) y z)) (b (L x x (L (b u (1:X)) y z)) (1:X)) (L (b x (1:X)) (b (L x y z) (1:X)) u) (e17398 x (L (b u (1:X)) y z)) (e19419 x y z u)))
theorem e19421 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) (b x (1:X)) y) = (L (b x (1:X)) x (b y (1:X))) :=
  (e12439 (L (b x (1:X)) (b x (1:X)) y) (b (R x x (b y (1:X))) (1:X)) (L (b x (1:X)) x (b y (1:X))) (e17613 x x y) (e17397 x (b y (1:X))))
theorem e19422 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(L (b (L x y z) (1:X)) (L x y z) (b u (1:X)))) = (L (x*(L (b x (1:X)) (b (L x y z) (1:X)) u)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e19421 (L x y z) u))) (e226 x y z (b (L x y z) (1:X)) u))
theorem e19423 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(L (b x (1:X)) (b (L x y z) (1:X)) u)) y z) = (a (b u (1:X)) (L x y z) (L x y z)) :=
  (Eq.symm (e18845 (L x y z) (b u (1:X)) (L (x*(L (b x (1:X)) (b (L x y z) (1:X)) u)) y z) (e19422 x y z u)))
theorem e19424 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(L (b x (1:X)) (b (L x y z) (1:X)) u)) y z) = (a (L x y z) (L x y z) u) :=
  (Eq.symm (e12439 (a (L x y z) (L x y z) u) (a (b u (1:X)) (L x y z) (L x y z)) (L (x*(L (b x (1:X)) (b (L x y z) (1:X)) u)) y z) (Eq.symm (e17686 u (L x y z))) (e19423 x y z u)))
theorem e19425 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(L (b x (1:X)) x (L (b y (1:X)) z u))) z u) = (a (L x z u) (L x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) z u)) (e19420 x z u y))) (e19424 x z u y))
theorem e19426 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (L (b x (1:X)) y z) u u) y z) = (a (L u y z) (L u y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e18842 u (L (b x (1:X)) y z)))) (e19425 u x y z))
theorem e19427 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) (L x y z) u) = (L (a x x (L u y z)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e18172 u y z x))) (e19426 u y z x)))
theorem e19428 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) (L x y z) u) = (a x x (L (L u y z) y z)) :=
  (Eq.symm (e12439 (a x x (L (L u y z) y z)) (L (a x x (L u y z)) y z) (a (L x y z) (L x y z) u) (e17590 x (L u y z) y z) (e19427 x y z u)))
theorem e19429 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(b (L (a u x x) y z) (1:X))) = (L (L x y z) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*(b (L j y z) (1:X)))) (e17855 x u))) (e17401 x y z x u))
theorem e19430 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(b (a (L u y z) x x) (1:X))) = (L (L x y z) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*(b j (1:X)))) (Eq.symm (e17719 u y z x)))) (e19429 x y z u))
theorem e19431 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(a x x (L u y z))) = (L (L x y z) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e17490 (L u y z) x))) (e19430 x y z u))
theorem e19432 [Identities X] (x y z u : X) : (b (x*((L x y z)*u)) (((L x y z)*x)*u)) = (a (L x y z) x u) :=
  (Eq.symm (Eq.trans (e267 (L x y z) x u) (congrArg (fun j : X => (b j (((L x y z)*x)*u))) (e625 x y z u))))
theorem e19433 [Identities X] (x y z u : X) : (b (x*((L x y z)*u)) ((x*(L x y z))*u)) = (a (L x y z) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((L x y z)*u)) (j*u))) (e17491 x y z))) (e19432 x y z u))
theorem e19434 [Identities X] (x y z u : X) : (a (L x y z) x u) = (a x (L x y z) u) :=
  (Eq.symm (e13324 x (L x y z) u (a (L x y z) x u) (e19433 x y z u)))
theorem e19435 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*(a x (L x y z) u)) (1:X)) = (b (L x y z) (b (a (L x y z) x u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((L x y z)*j) (1:X))) (e19434 x y z u))) (e17203 (L x y z) x u))
theorem e19436 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*(a x (L x y z) u)) (1:X)) = (b (L x y z) (b (a x (L x y z) u) (1:X))) :=
  (Eq.trans (e19435 x y z u) (congrArg (fun j : X => (b (L x y z) (b j (1:X)))) (e19434 x y z u)))
theorem e19437 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*(a x x (L u y z))) (1:X)) = (b (L x y z) (b (a x (L x y z) u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((L x y z)*j) (1:X))) (e18008 x y z u))) (e19436 x y z u))
theorem e19438 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (b (a x (L x y z) u) (1:X))) = (b (L (L x y z) x u) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e19431 x y z u))) (e19437 x y z u)))
theorem e19439 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (b (a x x (L u y z)) (1:X))) = (b (L (L x y z) x u) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) (b j (1:X)))) (e18008 x y z u))) (e19438 x y z u))
theorem e19440 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (b (a (L x y z) (L x y z) u) (1:X))) = (b (L (L x y z) x (L u y z)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) (b j (1:X)))) (Eq.symm (e19428 x y z u)))) (e19439 x y z (L u y z)))
theorem e19441 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) (1:X)) (L x y z) u) = (b (L (L x y z) x (L u y z)) (1:X)) :=
  (e12526 (L (b (L x y z) (1:X)) (L x y z) u) (b (L x y z) (b (a (L x y z) (L x y z) u) (1:X))) (b (L (L x y z) x (L u y z)) (1:X)) (Eq.symm (e17396 (L x y z) u)) (e19440 x y z u))
theorem e19442 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) ((a (L u y z) x x)*(1:X))) = (b (L (L x y z) x u) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e18281 x (L u y z) (1:X)))) (e19439 x y z u))
theorem e19443 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) ((a u x (L x y z))*(1:X))) = (b (L (L x y z) x u) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) (j*(1:X)))) (e18017 u y z x))) (e19442 x y z u))
theorem e19444 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (a u x (L x y z))) = (b (L (L x y z) x u) (1:X)) :=
  (e12758 (L x y z) (a u x (L x y z)) (b (L (L x y z) x u) (1:X)) (e19443 x y z u))
theorem e19445 [Identities X] [FlexibleAll X] (x y z : X) : (s (a x y z) z) = (b z (a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (a x y z) j)) (e17243 z x y))) (e12756 (a x y z) z))
theorem e19446 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y z) (b z (a x y z))) = (L (b z (1:X)) z (a x y z)) :=
  (Eq.symm (Eq.trans (e12728 z (a x y z)) (congrArg (fun j : X => (b (a x y z) j)) (e19445 x y z))))
theorem e19447 [Identities X] [FlexibleAll X] (x y z : X) : (b x y) = (z*y) → (L (b z (1:X)) z y) = x :=
  fun h1 => (e12494 (L (b z (1:X)) z y) y x (Eq.trans (e13135 z y) (Eq.symm h1)))
theorem e19448 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (1:X)) x (a y z x)) = (b x (1:X)) :=
  (e19447 (b x (1:X)) (a y z x) x (e18841 x y z))
theorem e19449 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y z) (b z (a x y z))) = (b z (1:X)) :=
  (e12526 (b (a x y z) (b z (a x y z))) (L (b z (1:X)) z (a x y z)) (b z (1:X)) (e19446 x y z) (e19448 z x y))
theorem e19450 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(b z (1:X))) = u → (b z (a x y z)) = u :=
  fun h1 => (e12609 (a x y z) (b z (a x y z)) u (Eq.trans (congrArg (fun j : X => ((a x y z)*j)) (e19449 x y z)) h1))
theorem e19451 [Identities X] (x y z u : X) : (b (x*(y*(L y z u))) ((x*(L y z u))*y)) = (a x (L y z u) (T y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(L y z u))) ((x*(L y z u))*j))) (e3576 y z u))) (e3688 x y (L y z u)))
theorem e19452 [Identities X] (x y z u : X) : (b (x*(y*(L y z u))) ((x*y)*(L y z u))) = (a x (L y z u) (T y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(L y z u))) j)) (e172 x y z u))) (e19451 x y z u))
theorem e19453 [Identities X] (x y z u : X) : (a x (L y z u) (T y (L y z u))) = (a x y (L y z u)) :=
  (Eq.symm (e13324 x y (L y z u) (a x (L y z u) (T y (L y z u))) (e19452 x y z u)))
theorem e19454 [Identities X] (x y z u : X) : (a x (L y z u) y) = (a x y (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (L y z u) j)) (e3576 y z u))) (e19453 x y z u))
theorem e19455 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*y) z (a x u y)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (x*y) z j)) (e16971 x y u))) (e17201 (x*y) z u y))
theorem e19456 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (x*y) z (a x y (L y u w))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (x*y) z j)) (e19454 x y u w))) (e19455 x y z (L y u w)))
theorem e19457 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y x) z u)) = (a y x (L x z u)) :=
  (e12526 (a x x (L (b y x) z u)) (a (L y z u) x x) (a y x (L x z u)) (e17768 x y z u) (e18017 y z u x))
theorem e19458 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(a x y z))*(a (y*z) x (a x y z))) = u → (R x y z) = u :=
  fun h1 => (e12609 (x*(a x y z)) (R x y z) u (Eq.trans (congrArg (fun j : X => ((x*(a x y z))*j)) (e19403 x y z)) h1))
theorem e19459 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L x y (L y z u))) x (y*(L y z u))) = (b ((L y z u)*y) (s (y*((L y z u)*x)) x)) :=
  (Eq.trans (e17987 x y (L y z u)) (congrArg (fun j : X => (b ((L y z u)*y) (s j x))) (e625 y z u x)))
theorem e19460 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L x y (L y z u))) x (y*(L y z u))) = (a x y (L y z u)) :=
  (e12526 (L (b x (L x y (L y z u))) x (y*(L y z u))) (b ((L y z u)*y) (s (y*((L y z u)*x)) x)) (a x y (L y z u)) (e19459 x y z u) (e17560 y z u x))
theorem e19461 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(a x y (L y z u)))*(a (y*(L y z u)) x (L (b x (L x y (L y z u))) x (y*(L y z u))))) = (x*(b x (L x y (L y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(a (y*(L y z u)) x (L (b x (L x y (L y z u))) x (y*(L y z u)))))) (e19460 x y z u))) (e18242 x (b x (L x y (L y z u))) (y*(L y z u))))
theorem e19462 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(a x y (L y z u)))*(a (y*(L y z u)) x (a x y (L y z u)))) = (x*(b x (L x y (L y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(a x y (L y z u)))*(a (y*(L y z u)) x j))) (e19460 x y z u))) (e19461 x y z u))
theorem e19463 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b x (L x y (L y z u)))) = (R x y (L y z u)) :=
  (Eq.symm (e19458 x y (L y z u) (x*(b x (L x y (L y z u)))) (e19462 x y z u)))
theorem e19464 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (L y z u)) = (L x y (L y z u)) :=
  (Eq.symm (e12609 x (L x y (L y z u)) (R x y (L y z u)) (e19463 x y z u)))
theorem e19465 [Identities X] [FlexibleAll X] (x y z u : X) : (L x x (L (b y x) z u)) = (x*(a y x (L x z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e19457 x y z u))) (e17217 x (L (b y x) z u))))
theorem e19466 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (L (L x y z) u w) y y) = (a (L x u w) y y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y y)) (e190 x u w y z))) (e17767 (L x u w) y z))
theorem e19467 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (L x y z) y (L y u w)) = (a (L x u w) y y) :=
  (Eq.symm (e12526 (a (L x u w) y y) (a (L (L x y z) u w) y y) (a (L x y z) y (L y u w)) (Eq.symm (e19466 x y z u w)) (e18017 (L x y z) u w y)))
theorem e19468 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (L x y z) y (L y u w)) = (a x y (L y u w)) :=
  (Eq.symm (e12439 (a x y (L y u w)) (a (L x u w) y y) (a (L x y z) y (L y u w)) (Eq.symm (e18017 x u w y)) (e19467 x y z u w)))
theorem e19469 [Identities X] [FlexibleAll X] (x y z : X) : (a (R x y z) y z) = (b y ((s y x)*(R x y z))) :=
  (e17497 (R x y z) y z (b y ((s y x)*(R x y z))) (e17369 x y z))
theorem e19470 [Identities X] [FlexibleAll X] (x y z : X) : ((s x y)*(R y x z)) = (x*(a (R y x z) x z)) :=
  (Eq.symm (e12642 x ((s x y)*(R y x z)) (a (R y x z) x z) (Eq.symm (e19469 y x z))))
theorem e19471 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(R y x (L x z u))) = (x*(a (L y x (L x z u)) x (L x z u))) :=
  (Eq.trans (e19470 x y (L x z u)) (congrArg (fun j : X => (x*(a j x (L x z u)))) (e19464 y x z u)))
theorem e19472 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(R y x (L x z u))) = (x*(a y x (L x z u))) :=
  (Eq.trans (e19471 x y z u) (congrArg (fun j : X => (x*j)) (e19468 y x (L x z u) z u)))
theorem e19473 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(R y x (L x z u))) = (L x x (L (b y x) z u)) :=
  (Eq.symm (e12439 (L x x (L (b y x) z u)) (x*(a y x (L x z u))) ((s x y)*(R y x (L x z u))) (e19465 x y z u) (e19472 x y z u)))
theorem e19474 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(L y x (L x z u))) = (L x x (L (b y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e19464 y x z u))) (e19473 x y z u))
theorem e19475 [Identities X] [FlexibleAll X] (x y z : X) : (T ((L x y z)*y) x) = (y*(L x y z)) :=
  (e12526 (T ((L x y z)*y) x) ((L x y z)*(T y x)) (y*(L x y z)) (e17916 x y z y) (e3036 x y z))
theorem e19476 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(L y x z)) y) = (b y ((L y x z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e19475 y x z))) (e12875 ((L y x z)*x) y))
theorem e19477 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((L x y z)*y)) = ((s y x)*(L x y z)) :=
  (Eq.symm (e12526 ((s y x)*(L x y z)) (s (y*(L x y z)) x) (b x ((L x y z)*y)) (Eq.symm (e3598 y x y z)) (e19476 y x z)))
theorem e19478 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y z)*(b x y)) = ((s y x)*(L x y z)) :=
  (e17506 x y z y ((s y x)*(L x y z)) (e19477 x y z))
theorem e19479 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(L y y (L (b x y) z u))) = ((R x y (L y z u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e19473 y x z u))) (e17372 x y (L y z u)))
theorem e19480 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(L y y (L (b x y) z u))) = ((L x y (L y z u))*y) :=
  (Eq.trans (e19479 x y z u) (congrArg (fun j : X => (j*y)) (e19464 x y z u)))
theorem e19481 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y z)*(x*y)) = (x*(y*(a x y z))) :=
  (Eq.symm (e12439 (x*(y*(a x y z))) ((x*y)*(a x y z)) ((a x y z)*(x*y)) (Eq.symm (e13155 x y y z)) (e16879 x y z)))
theorem e19482 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x x y) z) = u → ((a y x x)*z) = u :=
  fun h1 => (e12442 (a x x y) ((a y x x)*z) u (Eq.trans (congrArg (fun j : X => (b (a x x y) j)) (e18162 x y z)) h1))
theorem e19483 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (L x y z) u) = (a u x (L x y z)) :=
  (e12526 (a (b x (1:X)) (L x y z) u) (a (L u y z) x x) (a u x (L x y z)) (e17865 x y z u) (e18017 u y z x))
theorem e19484 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y z) u z) = (a x y z) :=
  (e230 z u (a x y z) (a x y z) (e17749 z u x y))
theorem e19485 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(b (L y z u) y)) ((x*(b (L y z u) (1:X)))*y)) = w → (a x (b (L y z u) (1:X)) y) = w :=
  fun h1 => (e13324 x (b (L y z u) (1:X)) y w (Eq.trans (congrArg (fun j : X => (b (x*j) ((x*(b (L y z u) (1:X)))*y))) (e19012 y z u)) h1))
theorem e19486 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (s x (L y z u)) y) (L y z u) (b (L y z u) (1:X))) = ((T x y)*(b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L y z u) (b (L y z u) (1:X)))) (Eq.symm (e17915 x y z u)))) (e12697 (T x y) (L y z u)))
theorem e19487 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(b (L y z u) (1:X))) y) = ((T x y)*(b (L y z u) (1:X))) :=
  (e12526 (T (x*(b (L y z u) (1:X))) y) (L (T (s x (L y z u)) y) (L y z u) (b (L y z u) (1:X))) ((T x y)*(b (L y z u) (1:X))) (Eq.symm (e13438 x (L y z u) y)) (e19486 x y z u))
theorem e19488 [Identities X] (x y z u : X) : (b (x*(b (L y z u) y)) ((x*y)*(b (L y z u) (1:X)))) = (a x y (b (L y z u) (1:X))) :=
  (Eq.symm (Eq.trans (e267 x y (b (L y z u) (1:X))) (congrArg (fun j : X => (b (x*j) ((x*y)*(b (L y z u) (1:X))))) (e3420 y z u))))
theorem e19489 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (L y z u) y)) ((K x y)*((y*x)*(b (L y z u) (1:X))))) = (a x y (b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b (L y z u) y)) j)) (Eq.symm (e12831 x y (b (L y z u) (1:X)))))) (e19488 x y z u))
theorem e19490 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (L y z u) y)) ((K x y)*(y*(x*(b (L y z u) (1:X)))))) = (a x y (b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b (L y z u) y)) ((K x y)*j))) (e17881 y x z u))) (e19489 x y z u))
theorem e19491 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (L y z u) y)) (y*((K x y)*(x*(b (L y z u) (1:X)))))) = (a x y (b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b (L y z u) y)) j)) (e3474 x y (x*(b (L y z u) (1:X)))))) (e19490 x y z u))
theorem e19492 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (L y z u) y)) (y*((T x y)*(b (L y z u) (1:X))))) = (a x y (b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b (L y z u) y)) (y*j))) (e2577 x y (b (L y z u) (1:X))))) (e19491 x y z u))
theorem e19493 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (L y z u) y)) (y*(T (x*(b (L y z u) (1:X))) y))) = (a x y (b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b (L y z u) y)) (y*j))) (Eq.symm (e19487 x y z u)))) (e19492 x y z u))
theorem e19494 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (L y z u) y)) ((x*(b (L y z u) (1:X)))*y)) = (a x y (b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b (L y z u) y)) j)) (e23 y (x*(b (L y z u) (1:X)))))) (e19493 x y z u))
theorem e19495 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b (L y z u) (1:X)) y) = (a x y (b (L y z u) (1:X))) :=
  (e19485 x y z u (a x y (b (L y z u) (1:X))) (e19494 x y z u))
theorem e19496 [Identities X] [FlexibleAll X] (x y : X) : (L x x (b x y)) = (L x x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x x (b j y))) (e12457 x (1:X)))) (e19210 x (1:X) x y))
theorem e19497 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b (b y z) z) (b y z)) = u → (L x y (b y z)) = u :=
  fun h1 => (e12851 x y (b y z) u (Eq.trans (congrArg (fun j : X => (L x j (b y z))) (e145 y z)) h1))
theorem e19498 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((x*y)*(L (b x (L x z u)) w v5)) = (x*v6) → (y*(L (b x (L x z u)) w v5)) = v6 :=
  fun h1 => (e24 x (y*(L (b x (L x z u)) w v5)) v6 (Eq.trans (Eq.symm (e18988 x y z u w v5)) h1))
theorem e19499 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (b x (R x y z)) u) x (y*z)) = (T (a x y z) u) :=
  (Eq.trans (e41 (b x (R x y z)) u x (y*z)) (congrArg (fun j : X => (T j u)) (Eq.symm (e13151 x y z))))
theorem e19500 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (R x y z) x) (1:X)) = (b (R x y z) x) :=
  (e12526 (b (s (R x y z) x) (1:X)) (b (b x (1:X)) (b (R x y z) (1:X))) (b (R x y z) x) (Eq.symm (e13112 x (R x y z))) (e8494 x y z))
theorem e19501 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(T (b (s y x) (1:X)) z)) = (b x (T (x*(b y (1:X))) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(T j z))) (e13112 x y))) (e248 x (b y (1:X)) z))
theorem e19502 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(T (b (s (R x y z) x) (1:X)) u)) = (b x (T (b (R x y z) x) u)) :=
  (Eq.trans (e19501 x (R x y z) u) (congrArg (fun j : X => (b x (T j u))) (e5715 x y z)))
theorem e19503 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(T (b (R x y z) x) u)) = (b x (T (b (R x y z) x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(T j u))) (e19500 x y z))) (e19502 x y z u))
theorem e19504 [Identities X] (x y z u : X) : (b (L x y z) x) = (b u (1:X)) → (b x (L x y z)) = u :=
  fun h1 => (e12494 (b x (L x y z)) (1:X) u (Eq.trans (e5925 x y z) h1))
theorem e19505 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (L (b x (1:X)) (b y (1:X)) (b z (1:X)))) = (b (R x y z) x) :=
  (e19504 (b x (1:X)) (b y (1:X)) (b z (1:X)) (b (R x y z) x) (e13126 x y z))
theorem e19506 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) = (b (R x y (T z u)) (1:X)) :=
  (e12526 (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) (L (b x (1:X)) (b y (1:X)) (b (T z u) (1:X))) (b (R x y (T z u)) (1:X)) (e17630 (b x (1:X)) (b y (1:X)) z u) (e13124 x y (T z u)))
theorem e19507 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(T (b (b x (1:X)) (L (b x (1:X)) (b y (1:X)) (b z (1:X)))) u)) = (b (R x y (T z u)) (1:X)) :=
  (Eq.symm (e12439 (b (R x y (T z u)) (1:X)) (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) ((b x (1:X))*(T (b (b x (1:X)) (L (b x (1:X)) (b y (1:X)) (b z (1:X)))) u)) (Eq.symm (e19506 x y z u)) (e18144 (b x (1:X)) (b y (1:X)) (b z (1:X)) u)))
theorem e19508 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(T (b (R x y z) x) u)) = (b (R x y (T z u)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(T j u))) (e19505 x y z))) (e19507 x y z u))
theorem e19509 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (T (b (R x y z) x) u)) = (b (R x y (T z u)) (1:X)) :=
  (e12526 (b x (T (b (R x y z) x) u)) ((b x (1:X))*(T (b (R x y z) x) u)) (b (R x y (T z u)) (1:X)) (Eq.symm (e19503 x y z u)) (e19508 x y z u))
theorem e19510 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (R x y z) x) u) = (b (R x y (T z u)) x) :=
  (Eq.symm (e13252 x (b (R x y (T z u)) x) (b (R x y (T z u)) (1:X)) (T (b (R x y z) x) u) (e6700 x y (T z u)) (e19509 x y z u)))
theorem e19511 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b x (1:X)) (T y z)) = (L x (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) y)) (e18193 x y z))) (e17873 x (b x (1:X)) y z)))
theorem e19512 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (L x (b x (1:X)) y) z u) (L x (b x (1:X)) (T y w))) = (L (b (L x z u) x) (b x (1:X)) (T y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j z u) (L x (b x (1:X)) (T y w)))) (e19511 x y w))) (e13130 x (b x (1:X)) (T y w) z u))
theorem e19513 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (L x y z) x) (b x (1:X)) (T u w)) = (b (L (L x (b x (1:X)) u) y z) (L x (b x (1:X)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (L x (b x (1:X)) u) y z) j)) (e19511 x u w))) (e19512 x u y z w)))
theorem e19514 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (L x y z) x) (b x (1:X)) (T u w)) = (L (b (L x y z) x) (b x (1:X)) u) :=
  (Eq.symm (e12439 (L (b (L x y z) x) (b x (1:X)) u) (b (L (L x (b x (1:X)) u) y z) (L x (b x (1:X)) u)) (L (b (L x y z) x) (b x (1:X)) (T u w)) (Eq.symm (e13130 x (b x (1:X)) u y z)) (e19513 x y z u w)))
theorem e19515 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (L (b x (1:X)) (b y (1:X)) (b z (1:X))) (b x (1:X))) (b (b x (1:X)) (1:X)) u) = (L (b (b (R x y z) x) (1:X)) (b (b x (1:X)) (1:X)) (T u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (b x (1:X)) (1:X)) (T u w))) (e13126 x y z))) (e19514 (b x (1:X)) (b y (1:X)) (b z (1:X)) u w)))
theorem e19516 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) (b x (1:X))) (b (b x (1:X)) (1:X)) w) = (L (b (b (R x y (T z u)) x) (1:X)) (b (b x (1:X)) (1:X)) (T w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (L (b x (1:X)) (b y (1:X)) j) (b x (1:X))) (b (b x (1:X)) (1:X)) w)) (Eq.symm (e13229 z u)))) (e19515 x y (T z u) w v5))
theorem e19517 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b (T (b (R x y z) x) u) (1:X)) (b (b x (1:X)) (1:X)) (T w v5)) = (L (b (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) (b x (1:X))) (b (b x (1:X)) (1:X)) w) :=
  (Eq.symm (Eq.trans (e19516 x y z u w v5) (congrArg (fun j : X => (L (b j (1:X)) (b (b x (1:X)) (1:X)) (T w v5))) (Eq.symm (e19510 x y z u)))))
theorem e19518 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b (b (R x y z) x) (1:X)) u) (b (b x (1:X)) (1:X)) (T w v5)) = (L (b (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) (b x (1:X))) (b (b x (1:X)) (1:X)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (b x (1:X)) (1:X)) (T w v5))) (Eq.symm (e13229 (b (R x y z) x) u)))) (e19517 x y z u w v5))
theorem e19519 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b x (R x y z)) u) (b (b x (1:X)) (1:X)) (T w v5)) = (L (b (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) (b x (1:X))) (b (b x (1:X)) (1:X)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T j u) (b (b x (1:X)) (1:X)) (T w v5))) (e12730 x y z))) (e19518 x y z u w v5))
theorem e19520 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b x (R x y z)) u) x (T w v5)) = (L (b (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) (b x (1:X))) (b (b x (1:X)) (1:X)) w) :=
  (e12526 (L (T (b x (R x y z)) u) x (T w v5)) (L (T (b x (R x y z)) u) (b (b x (1:X)) (1:X)) (T w v5)) (L (b (L (b x (1:X)) (b y (1:X)) (T (b z (1:X)) u)) (b x (1:X))) (b (b x (1:X)) (1:X)) w) (Eq.symm (e12691 (T (b x (R x y z)) u) x (T w v5))) (e19519 x y z u w v5))
theorem e19521 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b x (R x y z)) u) x (T w v5)) = (L (b (b (R x y (T z u)) (1:X)) (b x (1:X))) (b (b x (1:X)) (1:X)) w) :=
  (Eq.trans (e19520 x y z u w v5) (congrArg (fun j : X => (L (b j (b x (1:X))) (b (b x (1:X)) (1:X)) w)) (e19506 x y z u)))
theorem e19522 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b x (R x y z)) u) x (T w v5)) = (L (b (b (R x y (T z u)) x) (1:X)) (b (b x (1:X)) (1:X)) w) :=
  (Eq.trans (e19521 x y z u w v5) (congrArg (fun j : X => (L j (b (b x (1:X)) (1:X)) w)) (e13125 x y (T z u))))
theorem e19523 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b x (R x y z)) u) x (T w v5)) = (L (b (T (b (R x y z) x) u) (1:X)) (b (b x (1:X)) (1:X)) w) :=
  (Eq.trans (e19522 x y z u w v5) (congrArg (fun j : X => (L (b j (1:X)) (b (b x (1:X)) (1:X)) w)) (Eq.symm (e19510 x y z u))))
theorem e19524 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b (b (R x y z) x) (1:X)) u) (b (b x (1:X)) (1:X)) w) = (L (T (b x (R x y z)) u) x (T w v5)) :=
  (Eq.symm (Eq.trans (e19523 x y z u w v5) (congrArg (fun j : X => (L j (b (b x (1:X)) (1:X)) w)) (Eq.symm (e13229 (b (R x y z) x) u)))))
theorem e19525 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b x (R x y z)) u) (b (b x (1:X)) (1:X)) w) = (L (T (b x (R x y z)) u) x (T w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T j u) (b (b x (1:X)) (1:X)) w)) (e12730 x y z))) (e19524 x y z u w v5))
theorem e19526 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (T (b x (R x y z)) u) x (T w v5)) = (L (T (b x (R x y z)) u) x w) :=
  (Eq.symm (e12526 (L (T (b x (R x y z)) u) x w) (L (T (b x (R x y z)) u) (b (b x (1:X)) (1:X)) w) (L (T (b x (R x y z)) u) x (T w v5)) (Eq.symm (e12691 (T (b x (R x y z)) u) x w)) (e19525 x y z u w v5)))
theorem e19527 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b x (1:X)) y)*(R (T x y) z u)) = (b (T x y) (R (T x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (T x y) z u))) (Eq.symm (e13229 x y)))) (e17441 (T x y) z u))
theorem e19528 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T (b x (1:X)) y) (b z (1:X)) (b u (1:X))) (T (b x (1:X)) y)) = ((T (b x (1:X)) y)*(R (T x y) z u)) :=
  (Eq.trans (e17447 (T (b x (1:X)) y) z u) (congrArg (fun j : X => ((T (b x (1:X)) y)*(R j z u))) (e14150 x y)))
theorem e19529 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T (b x (1:X)) y) (b z (1:X)) (b u (1:X))) (T (b x (1:X)) y)) = (b (T x y) (R (T x y) z u)) :=
  (Eq.symm (e12439 (b (T x y) (R (T x y) z u)) ((T (b x (1:X)) y)*(R (T x y) z u)) (b (L (T (b x (1:X)) y) (b z (1:X)) (b u (1:X))) (T (b x (1:X)) y)) (Eq.symm (e19527 x y z u)) (e19528 x y z u)))
theorem e19530 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K (b (L x y z) x) u)) = (L x y (K u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e12589 x y z u)))) (e13161 x z y u))
theorem e19531 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(T (b (L x y z) x) u)) = (L x y (K u z)) :=
  (e18127 x (L x y z) u (L x y (K u z)) (e19530 x y z u))
theorem e19532 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (L x y (K u z))) = (T (b (L x y z) x) u) :=
  (e117 (L x y z) (T (b (L x y z) x) u) (L x y (K u z)) (e19531 x y z u))
theorem e19533 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (L x (K y z) u)) = (T (b (L x y z) x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (Eq.symm (e16824 x y z u)))) (e19532 x y z u))
theorem e19534 [Identities X] [FlexibleAll X] (x y z u : X) : (s (T x y) (L x z u)) = (b (L x z u) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) (L j z u))) (e1035 x y))) (e13188 (T x y) x z u))
theorem e19535 [Identities X] [FlexibleAll X] (x y z u : X) : (T (s (T x y) (L x z u)) x) = (s (T x y) (L x z u)) :=
  (Eq.trans (e17915 (T x y) x z u) (congrArg (fun j : X => (s j (L x z u))) (e407 x y)))
theorem e19536 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (L x y z) (T x u)) x) = (s (T x u) (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e19534 x u y z))) (e19535 x u y z))
theorem e19537 [Identities X] (x y z u w : X) : (s (T x y) (L x z u)) = w → (b (L x z u) (T x y)) = w :=
  fun h1 => (e17688 (L x z u) x y w (Eq.trans (congrArg (fun j : X => (s (T j y) (L x z u))) (e5889 x z u)) h1))
theorem e19538 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b (L x y z) (T x u)) x) = w → (b (L x y z) (T x u)) = w :=
  fun h1 => (e19537 x u y z w (Eq.trans (Eq.symm (e19536 x y z u)) h1))
theorem e19539 [Identities X] (x y z u w : X) : ((K x y)*(b (L x z u) x)) = w → ((T x y)*(b (L x z u) (1:X))) = w :=
  fun h1 => (e13391 x y (b (L x z u) (1:X)) w (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e3420 x z u)) h1))
theorem e19540 [Identities X] [FlexibleAll X] (x y z u : X) : (T (s (T x y) (L x z u)) x) = ((T x y)*(b (L x z u) (1:X))) :=
  (Eq.symm (e19539 x y z u (T (s (T x y) (L x z u)) x) (Eq.symm (e13236 x y (L x z u)))))
theorem e19541 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (L x y z) (T x u)) x) = ((T x u)*(b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e19534 x u y z))) (e19540 x u y z))
theorem e19542 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(b (L x z u) (1:X))) = (b (L x z u) (T x y)) :=
  (Eq.symm (e19538 x z u y ((T x y)*(b (L x z u) (1:X))) (e19541 x z u y)))
theorem e19543 [Identities X] (x y z : X) : (T (T x y) (K z x)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1070 x z))) (e63 x (K z x) y)))
theorem e19544 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x y) (K x z)) = u → (T x y) = u :=
  fun h1 => (e13400 (T x y) z x u (Eq.trans (congrArg (fun j : X => (T j (K x z))) (e19543 x y z)) h1))
theorem e19545 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y x (K z u))) = (T x (a y u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e15513 x u z y))) (e15535 x u z y))
theorem e19546 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z u))*(K u y)) = (K u (L y x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u y))) (Eq.symm (e15513 x y z u)))) (e13695 u x z y))
theorem e19547 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(a y x (K z u))) (K x u)) = ((T x u)*(K u (L x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x u)*j)) (e19546 y x z u))) (e13228 x u (a y x (K z u)))))
theorem e19548 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(a y x (K z u))) (K x u)) = (T (x*(K u (L x y z))) u) :=
  (Eq.symm (e12439 (T (x*(K u (L x y z))) u) ((T x u)*(K u (L x y z))) (T (x*(a y x (K z u))) (K x u)) (e2715 x u (L x y z)) (e19547 x y z u)))
theorem e19549 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(a y x (K z u))) (K x u)) = (T (T x (L (b u x) y z)) u) :=
  (Eq.trans (e19548 x y z u) (congrArg (fun j : X => (T j u)) (Eq.symm (e16947 x u y z))))
theorem e19550 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(a y x (K z u))) (K x u)) = (T (T x u) (L (b u x) y z)) :=
  (Eq.symm (e12439 (T (T x u) (L (b u x) y z)) (T (T x (L (b u x) y z)) u) (T (x*(a y x (K z u))) (K x u)) (e63 x u (L (b u x) y z)) (e19549 x y z u)))
theorem e19551 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (a y z u)) (K x z)) = (T (T x z) (L (b z x) y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K x z))) (e19545 x y u z))) (e19550 x y u z))
theorem e19552 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x y) (L (b y x) z u)) = (T x (a z y u)) :=
  (Eq.symm (e19544 x (a z y u) y (T (T x y) (L (b y x) z u)) (e19551 x z y u)))
theorem e19553 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(T (b (L x z u) (1:X)) y)) = (b (L (T x y) z u) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (Eq.symm (e18564 x z u y)))) (e3420 (T x y) z u))
theorem e19554 [Identities X] [FlexibleAll X] (x y z u : X) : (((T x y)*(K (b (L x z u) (1:X)) y))*(b (L x z u) (1:X))) = (b (L (T x y) z u) (T x y)) :=
  (e17640 (T x y) (b (L x z u) (1:X)) y (b (L (T x y) z u) (T x y)) (e19553 x y z u))
theorem e19555 [Identities X] [FlexibleAll X] (x y z u : X) : (((T x y)*(K y (L x z u)))*(b (L x z u) (1:X))) = (b (L (T x y) z u) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*j)*(b (L x z u) (1:X)))) (e12488 (L x z u) y))) (e19554 x y z u))
theorem e19556 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (x*(K y (L x z u))) y)*(b (L x z u) (1:X))) = (b (L (T x y) z u) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (L x z u) (1:X)))) (Eq.symm (e2715 x y (L x z u))))) (e19555 x y z u))
theorem e19557 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (T x (L (b y x) z u)) y)*(b (L x z u) (1:X))) = (b (L (T x y) z u) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j y)*(b (L x z u) (1:X)))) (Eq.symm (e16947 x y z u)))) (e19556 x y z u))
theorem e19558 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (T x y) (L (b y x) z u))*(b (L x z u) (1:X))) = (b (L (T x y) z u) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (L x z u) (1:X)))) (e63 x (L (b y x) z u) y))) (e19557 x y z u))
theorem e19559 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T x y) z u) (T x y)) = ((T x (a z y u))*(b (L x z u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (L x z u) (1:X)))) (e19552 x y z u))) (e19558 x y z u)))
theorem e19560 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T x y) z u) (T x y)) = (b (L x z u) (T x (a z y u))) :=
  (Eq.symm (e12439 (b (L x z u) (T x (a z y u))) ((T x (a z y u))*(b (L x z u) (1:X))) (b (L (T x y) z u) (T x y)) (Eq.symm (e19542 x (a z y u) z u)) (e19559 x y z u)))
theorem e19561 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T x y) z u) (T x y)) = (b (L x z u) (L x (K z u) y)) :=
  (Eq.trans (e19560 x y z u) (congrArg (fun j : X => (b (L x z u) j)) (Eq.symm (e16822 x z u y))))
theorem e19562 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T x y) z u) (T x y)) = (T (b (L x z u) x) y) :=
  (Eq.symm (e12439 (T (b (L x z u) x) y) (b (L x z u) (L x (K z u) y)) (b (L (T x y) z u) (T x y)) (Eq.symm (e19533 x z u y)) (e19561 x y z u)))
theorem e19563 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T (b x (1:X)) y) (b z (1:X)) (b u (1:X))) (T (b x (1:X)) y)) = (T (b (b (R x z u) (1:X)) (b x (1:X))) y) :=
  (Eq.trans (e19562 (b x (1:X)) y (b z (1:X)) (b u (1:X))) (congrArg (fun j : X => (T (b j (b x (1:X))) y)) (e13124 x z u)))
theorem e19564 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (b (R x y z) (1:X)) (b x (1:X))) u) = (b (T x u) (R (T x u) y z)) :=
  (Eq.symm (e12526 (b (T x u) (R (T x u) y z)) (b (L (T (b x (1:X)) u) (b y (1:X)) (b z (1:X))) (T (b x (1:X)) u)) (T (b (b (R x y z) (1:X)) (b x (1:X))) u) (Eq.symm (e19529 x u y z)) (e19563 x u y z)))
theorem e19565 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (b (R x y z) x) (1:X)) u) = (b (T x u) (R (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e13125 x y z))) (e19564 x y z u))
theorem e19566 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x y) (R (T x y) z u)) = (T (b x (R x z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e12730 x z u))) (e19565 x z u y)))
theorem e19567 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T (b x (R x y z)) u) (T x u) (y*z)) = w → (a (T x u) y z) = w :=
  fun h1 => (e17313 (T x u) y z w (Eq.trans (congrArg (fun j : X => (L j (T x u) (y*z))) (e19566 x u y z)) h1))
theorem e19568 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (K z u)) u y) = (L x u (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u y)) (Eq.symm (e15516 x y z u)))) (e17873 x u y z))
theorem e19569 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (K z u)) u y) = (x*(T (b x (L x u y)) z)) :=
  (Eq.symm (e12439 (x*(T (b x (L x u y)) z)) (L x u (T y z)) (L (L x y (K z u)) u y) (e18144 x u y z) (e19568 x y z u)))
theorem e19570 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(T (b x (L x y z)) u)) = w → (L x y (T z u)) = w :=
  fun h1 => (e12609 x (L x y (T z u)) w (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e18145 x y z u))) h1))
theorem e19571 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (L x y (K z u)) u y) = w → (L x u (T y z)) = w :=
  fun h1 => (e19570 x u y z w (Eq.trans (Eq.symm (e19569 x y z u)) h1))
theorem e19572 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K w x))) = (x*(y*(K (a z u w) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e12590 z u w x)))) (e2770 x y (a z u w)))
theorem e19573 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K w x))) = (x*(y*(a z u (K w x)))) :=
  (Eq.trans (e19572 x y z u w) (congrArg (fun j : X => (x*(y*j))) (Eq.symm (e12590 z u w x))))
theorem e19574 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(a y z (K u w))) = (x*(a w y (K u z))) :=
  (e636 (a y z (K u w)) (a w y (K u z)) x (e15513 y z u w))
theorem e19575 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*((K y z)*u))*(a y z (K u x))) = ((x*(K y z))*u) :=
  (e12526 ((x*((K y z)*u))*(a y z (K u x))) ((x*((K y z)*u))*(a x y (K u z))) ((x*(K y z))*u) (e19574 (x*((K y z)*u)) y z u x) (e16829 x y z u))
theorem e19576 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(((K y z)*u)*(a y z (K u x)))) = ((x*(K y z))*u) :=
  (e12526 (x*(((K y z)*u)*(a y z (K u x)))) ((x*((K y z)*u))*(a y z (K u x))) ((x*(K y z))*u) (Eq.symm (e19573 x ((K y z)*u) y z u)) (e19575 x y z u))
theorem e19577 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((K y z)*(u*(a y z (K u x))))) = ((x*(K y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18429 y z u y z u x))) (e19576 x y z u))
theorem e19578 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((K y z)*(T u (a z x y)))) = ((x*(K y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K y z)*j))) (e15514 u y z x))) (e19577 x y z u))
theorem e19579 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((K y z)*(L u x (K y z)))) = ((x*(K y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K y z)*j))) (Eq.symm (e13160 u x y z)))) (e19578 x y z u))
theorem e19580 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) x (K y u)) = ((K x y)*(L z u (K x y))) :=
  (Eq.symm (e12425 u ((K x y)*(L z u (K x y))) ((u*(K x y))*z) (L ((K x y)*z) x (K y u)) (e19579 u x y z) (e18452 u x y z)))
theorem e19581 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x y) (L ((K x y)*z) x (K y u))) = (b x (L z u (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (Eq.symm (e19580 x y z u)))) (e8780 x y (L z u (K x y))))
theorem e19582 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(L z (b u (1:X)) (K x y))) = (L ((K x y)*z) x (K u y)) :=
  (Eq.symm (e12526 (L ((K x y)*z) x (K u y)) (L ((K x y)*z) x (K y (b u (1:X)))) ((K x y)*(L z (b u (1:X)) (K x y))) (Eq.symm (e15858 ((K x y)*z) x y u)) (e19580 x y z (b u (1:X)))))
theorem e19583 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) x (K u y)) = ((K x y)*(L z y (K x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e18408 z u x y))) (e19582 x y z u)))
theorem e19584 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (L y z u))) = (a u z (K y x)) :=
  (e14032 (L y z u) y x (a u z (K y x)) (e12589 y z u x))
theorem e19585 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y z (K x u))) = (L x (K z y) u) :=
  (e12439 (x*(a y z (K x u))) (T x (a z u y)) (L x (K z y) u) (e15514 x y z u) (e16822 x z y u))
theorem e19586 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*(K z (L u y x)))) = ((b x y)*(K z u)) :=
  (e117 x ((b x y)*(K z u)) (y*(K z (L u y x))) (Eq.symm (e15441 y z u x)))
theorem e19587 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (y*(K z (b y (L y u w))))) = ((b x y)*(K z (b y (L y u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*j))) (e9686 z y u w x))) (e19586 x y z (b y (L y u w))))
theorem e19588 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(K z (b y (L y u w)))) = (b x (y*(a w u (K y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*j))) (e19584 z y u w))) (e19587 x y z u w)))
theorem e19589 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(K z (b y (L y u w)))) = (b x (L y (K u w) z)) :=
  (Eq.trans (e19588 x y z u w) (congrArg (fun j : X => (b x j)) (e19585 y w u z)))
theorem e19590 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(a z u (K y w))) = (b x (L y (K u z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e19584 w y u z))) (e19589 x y w u z))
theorem e19591 [Identities X] [FlexibleAll X] (x y z u : X) : (s (b (T x y) z) (a u (K y x) (L (b x z) (K y x) u))) = ((K y x)*(L (b x z) (K y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (a u (K y x) (L (b x z) (K y x) u)))) (e2842 y x z))) (e19382 (K y x) (b x z) u))
theorem e19592 [Identities X] [FlexibleAll X] (x y z u : X) : (s (b (T x y) z) (a u y (K (L (b x z) (K y x) u) x))) = ((K y x)*(L (b x z) (K y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (T x y) z) j)) (e16744 u y x (L (b x z) (K y x) u)))) (e19591 x y z u))
theorem e19593 [Identities X] [FlexibleAll X] (x y z u : X) : (s (b (T x y) z) (a u y (K (b x z) x))) = ((K y x)*(L (b x z) (K y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (T x y) z) (a u y j))) (e15864 (b x z) y x u x))) (e19592 x y z u))
theorem e19594 [Identities X] [FlexibleAll X] (x y z u : X) : (s (b (T x y) z) (a u y (K z x))) = ((K y x)*(L (b x z) (K y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (T x y) z) (a u y j))) (e12584 x z))) (e19593 x y z u))
theorem e19595 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(L (b y z) (K x y) u)) = ((b (T y x) z)*(a y x (K z u))) :=
  (Eq.symm (e14688 (b (T y x) z) u x z y ((K x y)*(L (b y z) (K x y) u)) (e19594 y x z u)))
theorem e19596 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(L (b y z) (K x y) u)) = (b (T y x) (L z (K x y) u)) :=
  (Eq.symm (e12439 (b (T y x) (L z (K x y) u)) ((b (T y x) z)*(a y x (K z u))) ((K x y)*(L (b y z) (K x y) u)) (Eq.symm (e19590 (T y x) z y x u)) (e19595 x y z u)))
theorem e19597 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(L (b y z) y (K x u))) = (b (T y x) (L z (K x y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e16823 (b y z) x y u))) (e19596 x y z u))
theorem e19598 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(L (b y z) y (K x u))) = (b (T y x) (L z y (K x u))) :=
  (Eq.trans (e19597 x y z u) (congrArg (fun j : X => (b (T y x) j)) (e16823 z x y u)))
theorem e19599 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*(b y z)) x (K u y)) = (b (T y x) (L z y (K x u))) :=
  (e12526 (L ((K x y)*(b y z)) x (K u y)) ((K x y)*(L (b y z) y (K x u))) (b (T y x) (L z y (K x u))) (e19583 x y (b y z) u) (e19598 x y z u))
theorem e19600 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) z) y (K u x)) = (b (T x y) (L z x (K y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (K u x))) (e2842 y x z))) (e19599 y x z u))
theorem e19601 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) ((K x y)*z)) y (K u x)) = (b x (L z u (K x y))) :=
  (Eq.symm (e12439 (b x (L z u (K x y))) (b (T x y) (L ((K x y)*z) x (K y u))) (L (b (T x y) ((K x y)*z)) y (K u x)) (Eq.symm (e19581 x y z u)) (e19600 x y ((K x y)*z) u)))
theorem e19602 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x y) z (K u x)) = (b x (L y u (K x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z (K u x))) (e8780 x z y))) (e19601 x z y u))
theorem e19603 [Identities X] (x y z u : X) : (b (x*(T y z)) (x*((K y z)*u))) = (L (b y u) (T y z) x) :=
  (Eq.symm (Eq.trans (e30 (b y u) (T y z) x) (congrArg (fun j : X => (b (x*(T y z)) (x*j))) (e2768 y z u))))
theorem e19604 [Identities X] (x y z u : X) : (L (b x (L y (K x z) u)) x (u*(K x z))) = (b (u*(T x z)) (u*((K x z)*y))) :=
  (Eq.trans (e9687 x y (K x z) u) (congrArg (fun j : X => (b j (u*((K x z)*y)))) (e2445 u x z)))
theorem e19605 [Identities X] (x y z u : X) : (L (b x (L y (K x z) u)) x (u*(K x z))) = (L (b x y) (T x z) u) :=
  (Eq.symm (e12439 (L (b x y) (T x z) u) (b (u*(T x z)) (u*((K x z)*y))) (L (b x (L y (K x z) u)) x (u*(K x z))) (Eq.symm (e19603 u x z y)) (e19604 x y z u)))
theorem e19606 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L y z (K x u))) x (u*(K x z))) = (L (b x y) (T x z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x (u*(K x z)))) (e16823 y x z u))) (e19605 x y z u))
theorem e19607 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (b x y) z (K u x)) x (z*(K x u))) = (L (b x y) (T x u) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (z*(K x u)))) (Eq.symm (e19602 x y z u)))) (e19606 x y u z))
theorem e19608 [Identities X] (x y z u w : X) : (b (x*(T y z)) ((x*(K y z))*(y*u))) = w → (L u y (x*(K y z))) = w :=
  fun h1 => (e12499 (x*(K y z)) y u w (Eq.trans (congrArg (fun j : X => (b j ((x*(K y z))*(y*u)))) (e2445 x y z)) h1))
theorem e19609 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(((K y z)*(s u x))*x)) = w → ((x*(K y z))*u) = w :=
  fun h1 => (e12609 x ((x*(K y z))*u) w (Eq.trans (congrArg (fun j : X => (x*j)) (e18473 x y z u)) h1))
theorem e19610 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(b ((x*y)*(K z y)) u)) = ((x*(T y z))*(b (x*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (x*y) u))) (e2442 x y z))) (e18541 (x*y) y z u)))
theorem e19611 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (b y z))*(K y z)) = (b x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (b y z))*j)) (e12724 y z))) (e13497 x y z))
theorem e19612 [Identities X] (x y z u : X) : ((x*(K y x))*z) = (x*u) → ((K y x)*z) = u :=
  fun h1 => (e2787 x (K y x) z u (Eq.trans (congrArg (fun j : X => ((x*(K y x))*j)) (e9796 z y x)) h1))
theorem e19613 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b y (y*(K z u))))*(b y x)) = (x*(b (y*(K u z)) (y*(b y x)))) :=
  (Eq.trans (e12431 x y (y*(K z u))) (congrArg (fun j : X => (x*j)) (Eq.symm (e16818 y u z (b y x)))))
theorem e19614 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (y*(K z u)) (y*(b y x)))) = ((x*(K u z))*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b y x))) (e9 y (K u z)))) (e19613 x y u z)))
theorem e19615 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(K y z))*(b u x)) = (x*(b (u*(K z y)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (u*(K z y)) j))) (e3 u x))) (e19614 x u z y)))
theorem e19616 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(K y z)) y) = ((K z y)*(b x y)) :=
  (Eq.symm (e19612 y z (b x y) (b (x*(K y z)) y) (e19615 y z y x)))
theorem e19617 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b (y*(K x z)) x)) = (b (y*(T x z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e2445 y x z))) (e12765 (y*(K x z)) x)))
theorem e19618 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((K y x)*(b z x))) = (b (z*(T x y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e19616 z x y))) (e19617 x z y))
theorem e19619 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(T y z)) y) = (b (T y z) (b x y)) :=
  (Eq.symm (e17061 y z (b x y) (b (x*(T y z)) y) (e19618 y z x)))
theorem e19620 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y z)) = u → (K (s z y) x) = u :=
  fun h1 => (e12524 x (s z y) u (Eq.trans (e12817 x z y) h1))
theorem e19621 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s (T x y) z)) = (K z x) :=
  (Eq.symm (e12526 (K z x) (K x (b (T x y) (s (T x y) z))) (K x (s (T x y) z)) (Eq.symm (e16426 x (T x y) z)) (e16269 x y (s (T x y) z))))
theorem e19622 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x (T y z)) y) = (K x y) :=
  (e19620 y (T y z) x (K x y) (e19621 y z x))
theorem e19623 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(T y z)) y) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e15 x (T y z)))) (e19622 (x*(T y z)) y z)))
theorem e19624 [Identities X] [FlexibleAll X] (x y z : X) : ((b (x*(T y z)) y)*(K x y)) = (s y (x*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*(T y z)) y)*j)) (e19623 x y z))) (e16131 (x*(T y z)) y))
theorem e19625 [Identities X] [FlexibleAll X] (x y z : X) : ((b (T x y) (b z x))*(K z x)) = (s x (z*(T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z x))) (e19619 z x y))) (e19624 z x y))
theorem e19626 [Identities X] [FlexibleAll X] (x y z : X) : (s x (y*(T x z))) = (b (T x z) (s x y)) :=
  (Eq.symm (e12526 (b (T x z) (s x y)) ((b (T x z) (b y x))*(K y x)) (s x (y*(T x z))) (Eq.symm (e19611 (T x z) y x)) (e19625 x z y)))
theorem e19627 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (T x y) (b y x)) (s (T x y) z)) = (s (T x y) (z*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) (z*j))) (e12475 x y))) (e19626 (T x y) z (b y x))))
theorem e19628 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (z*x)) = (b x (s (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (T x y) z))) (e12475 x y))) (e19627 x y z)))
theorem e19629 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(w*u)) = (w*(T u (a z y x))) :=
  (Eq.symm (e12439 (w*(T u (a z y x))) ((w*u)*(a x y (K z u))) ((a x y (K z u))*(w*u)) (Eq.symm (e18437 w u x y z)) (e13394 x y z u (w*u))))
theorem e19630 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(w*u)) = (w*(L u x (K z y))) :=
  (Eq.trans (e19629 x y z u w) (congrArg (fun j : X => (w*j)) (Eq.symm (e15531 u x z y))))
theorem e19631 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (s u w))) = (a x y (K z (b w u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K z j))) (e43 u w))) (e13181 x y z (s u w) w)))
theorem e19632 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x y) (T z x)) = (K z (s x y)) :=
  (Eq.symm (e12439 (K z (s x y)) (K (s y x) z) (K (b x y) (T z x)) (Eq.symm (e12816 y x z)) (e4094 x y z)))
theorem e19633 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y (b y z))*(x*z)) = ((x*y)*(b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (b y z))*(x*j))) (e3 y z))) (e13598 x y (b y z)))
theorem e19634 [Identities X] [FlexibleAll X] (x y z u : X) : ((a (K x (T y z)) z (b z u))*((K x (T y z))*u)) = ((z*(K x y))*(b z u)) :=
  (Eq.trans (e19633 (K x (T y z)) z u) (congrArg (fun j : X => (j*(b z u))) (e2595 x y z)))
theorem e19635 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (b y z) (T u y)))*((K x (T u y))*z)) = ((y*(K x u))*(b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K x (T u y))*z))) (e9065 x (T u y) y (b y z)))) (e19634 x u y z))
theorem e19636 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z (s y u)))*((K x (T z y))*u)) = ((y*(K x z))*(b y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*((K x (T z y))*u))) (e19632 y u z))) (e19635 x y u z))
theorem e19637 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z (b u y)))*((K x (T z y))*u)) = ((y*(K x z))*(b y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K x (T z y))*u))) (e19631 x y z y u))) (e19636 x y z u))
theorem e19638 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z u))*((K x (T y z))*u)) = ((z*(K x y))*(b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K x (T y z))*u))) (e15534 x z y u))) (e19637 x z y u))
theorem e19639 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (T y z))*(L u x (K z y))) = ((z*(K x y))*(b z u)) :=
  (e12526 ((K x (T y z))*(L u x (K z y))) ((a x y (K z u))*((K x (T y z))*u)) ((z*(K x y))*(b z u)) (Eq.symm (e19630 x y z u (K x (T y z)))) (e19638 x y z u))
theorem e19640 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*y)*(a y z (K u w))) = v5 → (x*(T y (a w z u))) = v5 :=
  fun h1 => (e16754 x y w z u v5 (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e9066 y z u w))) h1))
theorem e19641 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b u x))) = w → (a z y (K x u)) = w :=
  fun h1 => (e13292 z y u x w (Eq.trans (e9066 z y (b u x) x) h1))
theorem e19642 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x y) y (K z u)) = (a z u (K y x)) :=
  (Eq.symm (e19641 y u z x (a (b x y) y (K z u)) (e15513 y u z (b x y))))
theorem e19643 [Identities X] (x y z : X) : (K x (T y (s x z))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e97 x z))) (e3368 x y (s x z))))
theorem e19644 [Identities X] [FlexibleAll X] (x y z u : X) : (((T (K x y) (s x z))*u)*(a (s x z) (K x y) u)) = (b (s x z) ((s (T x y) z)*u)) :=
  (Eq.trans (e18359 (K x y) (s x z) u) (congrArg (fun j : X => (b (s x z) (j*u))) (e12541 x y z)))
theorem e19645 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y (s x z)))*u)*(a (s x z) (K x y) u)) = (b (s x z) ((s (T x y) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*u)*(a (s x z) (K x y) u))) (Eq.symm (e2558 x y (s x z))))) (e19644 x y z u))
theorem e19646 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a (s x z) (K x y) u)) = (b (s x z) ((s (T x y) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*u)*(a (s x z) (K x y) u))) (e19643 x y z))) (e19645 x y z u))
theorem e19647 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a (s x z) x (K u y))) = (b (s x z) ((s (T x y) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (T y z))*u)*j)) (e16744 (s x z) x y u))) (e19646 x y z u))
theorem e19648 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a (b z x) x (K u y))) = (b (s x z) ((s (T x y) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (T y z))*u)*j)) (e18059 x z (K u y)))) (e19647 x y z u))
theorem e19649 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a u y (K x z))) = (b (s x z) ((s (T x y) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (T y z))*u)*j)) (e19642 z x u y))) (e19648 x y z u))
theorem e19650 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (T y z))*(T u (a z y x))) = (b (s x z) ((s (T x y) z)*u)) :=
  (e19640 (K x (T y z)) u y x z (b (s x z) ((s (T x y) z)*u)) (e19649 x y z u))
theorem e19651 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (T y z))*(L u x (K z y))) = (b (s x z) ((s (T x y) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*j)) (Eq.symm (e15531 u x z y)))) (e19650 x y z u))
theorem e19652 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) ((s (T x z) y)*u)) = ((y*(K x z))*(b y u)) :=
  (Eq.symm (e12526 ((y*(K x z))*(b y u)) ((K x (T z y))*(L u x (K y z))) (b (s x y) ((s (T x z) y)*u)) (Eq.symm (e19639 x z y u)) (e19651 x z y u)))
theorem e19653 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) ((s (T x z) y)*u)) = (y*(b (y*(K z x)) u)) :=
  (Eq.symm (e12439 (y*(b (y*(K z x)) u)) ((y*(K x z))*(b y u)) (b (s x y) ((s (T x z) y)*u)) (Eq.symm (e18541 y x z u)) (e19652 x y z u)))
theorem e19654 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x (y*x)) ((b x (s (T x z) y))*u)) = ((y*x)*(b ((y*x)*(K z x)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x (y*x)) (j*u))) (e19628 x z y))) (e19653 x (y*x) z u))
theorem e19655 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (s x y)) ((b x (s (T x z) y))*u)) = ((y*x)*(b ((y*x)*(K z x)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b x (s (T x z) y))*u))) (e12881 x y))) (e19654 x y z u))
theorem e19656 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(s (T x y) z)) = (s (T (T x y) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (T x y) z))) (e3901 x y))) (e12541 (T x y) y z))
theorem e19657 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a z (K x (T y z)) u)) = (b z (((K x y)*z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b z (j*u))) (e2557 z x y))) (e13205 z (K x (T y z)) u)))
theorem e19658 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a z x (K u (T y z)))) = (b z (((K x y)*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (T y z))*u)*j)) (e16744 z x (T y z) u))) (e19657 x y z u))
theorem e19659 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a z x (K u y))) = (b z (((K x y)*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (T y z))*u)*j)) (e13181 z x u y z))) (e19658 x y z u))
theorem e19660 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (T y z))*(T u (a z x y))) = (b z (((K x y)*z)*u)) :=
  (e16754 (K x (T y z)) u z x y (b z (((K x y)*z)*u)) (e19659 x y z u))
theorem e19661 [Identities X] (x y z : X) : (K x (b (T y x) z)) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2842 x y z))) (e12979 x y (b y z)))
theorem e19662 [Identities X] (x y z u w : X) : (a (b (T x y) z) u (K w y)) = (a w u (K y (b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a w u j)) (e19661 y x z))) (e9066 w u y (b (T x y) z))))
theorem e19663 [Identities X] [FlexibleAll X] (x y z u : X) : (((T (K x y) (b (T x y) z))*u)*(a (b (T x y) z) (K x y) u)) = (b (b (T x y) z) ((b x z)*u)) :=
  (Eq.trans (e18359 (K x y) (b (T x y) z) u) (congrArg (fun j : X => (b (b (T x y) z) (j*u))) (e2705 x y z)))
theorem e19664 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y (b (T x y) z)))*u)*(a (b (T x y) z) (K x y) u)) = (b (b (T x y) z) ((b x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*u)*(a (b (T x y) z) (K x y) u))) (Eq.symm (e2558 x y (b (T x y) z))))) (e19663 x y z u))
theorem e19665 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y (b x z)))*u)*(a (b (T x y) z) (K x y) u)) = (b (b (T x y) z) ((b x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x j)*u)*(a (b (T x y) z) (K x y) u))) (e3493 y x z))) (e19664 x y z u))
theorem e19666 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a (b (T x y) z) (K x y) u)) = (b (b (T x y) z) ((b x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*u)*(a (b (T x y) z) (K x y) u))) (e3369 x y z))) (e19665 x y z u))
theorem e19667 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a (b (T x y) z) x (K u y))) = (b (b (T x y) z) ((b x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (T y z))*u)*j)) (e16744 (b (T x y) z) x y u))) (e19666 x y z u))
theorem e19668 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a u x (K y (b x z)))) = (b (b (T x y) z) ((b x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (T y z))*u)*j)) (e19662 x y z x u))) (e19667 x y z u))
theorem e19669 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x (T y z))*u)*(a u x (K y z))) = (b (b (T x y) z) ((b x z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (T y z))*u)*j)) (e18362 u x y z))) (e19668 x y z u))
theorem e19670 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (T y z))*(T u (a z x y))) = (b (b (T x y) z) ((b x z)*u)) :=
  (e19640 (K x (T y z)) u x y z (b (b (T x y) z) ((b x z)*u)) (e19669 x y z u))
theorem e19671 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (T x y) z) ((b x z)*u)) = (b z (((K x y)*z)*u)) :=
  (Eq.symm (e12526 (b z (((K x y)*z)*u)) ((K x (T y z))*(T u (a z x y))) (b (b (T x y) z) ((b x z)*u)) (Eq.symm (e19660 x y z u)) (e19670 x y z u)))
theorem e19672 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (s x y)) ((b x (s (T x z) y))*u)) = (b (s (T x z) y) (((K x z)*(s (T x z) y))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b x (s (T x z) y))*u))) (e15664 x z y))) (e19671 x z (s (T x z) y) u))
theorem e19673 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (s x y)) ((b x (s (T x z) y))*u)) = (b (s (T x z) y) ((s (T (T x z) z) y)*u)) :=
  (Eq.trans (e19672 x y z u) (congrArg (fun j : X => (b (s (T x z) y) (j*u))) (e19656 x z y)))
theorem e19674 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (s x y)) ((b x (s (T x z) y))*u)) = (y*(b (y*(K z (T x z))) u)) :=
  (Eq.symm (e12439 (y*(b (y*(K z (T x z))) u)) (b (s (T x z) y) ((s (T (T x z) z) y)*u)) (b (b x (s x y)) ((b x (s (T x z) y))*u)) (Eq.symm (e19653 (T x z) y z u)) (e19673 x y z u)))
theorem e19675 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (s x y)) ((b x (s (T x z) y))*u)) = (y*(b (y*(K z x)) u)) :=
  (Eq.trans (e19674 x y z u) (congrArg (fun j : X => (y*(b (y*j) u))) (e2801 z x)))
theorem e19676 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(b ((x*y)*(K z y)) u)) = (x*(b (x*(K z y)) u)) :=
  (e12526 ((x*y)*(b ((x*y)*(K z y)) u)) (b (b y (s y x)) ((b y (s (T y z) x))*u)) (x*(b (x*(K z y)) u)) (Eq.symm (e19655 y x z u)) (e19675 y x z u))
theorem e19677 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(T y z))*(b (x*y) u)) = (x*(b (x*(K z y)) u)) :=
  (e12526 ((x*(T y z))*(b (x*y) u)) ((x*y)*(b ((x*y)*(K z y)) u)) (x*(b (x*(K z y)) u)) (Eq.symm (e19610 x y z u)) (e19676 x y z u))
theorem e19678 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (x*(K y z)) (x*(z*u)))) = ((x*(T z y))*(L u z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T z y))*j)) (Eq.symm (e30 u z x)))) (e19677 x z y (x*(z*u)))))
theorem e19679 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(((K y z)*(s (y*u) x))*x)) = ((x*(T y z))*(L u y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18472 x z y (y*u)))) (e19678 x z y u))
theorem e19680 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(T y z))*(L u y x)) = ((x*(K y z))*(y*u)) :=
  (Eq.symm (e19609 x y z (y*u) ((x*(T y z))*(L u y x)) (e19679 x y z u)))
theorem e19681 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(T y z)) ((x*(K y z))*(y*u))) = (L u y x) :=
  (e117 (x*(T y z)) (L u y x) ((x*(K y z))*(y*u)) (e19680 x y z u))
theorem e19682 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (z*(K y u))) = (L x y z) :=
  (e19608 z y u x (L x y z) (e19681 z y u x))
theorem e19683 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (b x y) z (K u x)) x z) = (L (b x y) (T x u) z) :=
  (Eq.symm (e12526 (L (b x y) (T x u) z) (L (L (b x y) z (K u x)) x (z*(K x u))) (L (L (b x y) z (K u x)) x z) (Eq.symm (e19607 x y z u)) (e19682 (L (b x y) z (K u x)) x z u)))
theorem e19684 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x y) (T x z) u) = (L (b x y) x (T u z)) :=
  (Eq.symm (e19571 (b x y) u z x (L (b x y) (T x z) u) (e19683 x y u z)))
theorem e19685 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (x*y)) x (T z u)) = (L y (T x u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (T x u) z)) (e9 x y))) (e19684 x (x*y) u z)))
theorem e19686 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (T y z) u) = (L x y (T u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (T u z))) (e9 y x))) (e19685 y x u z)))
theorem e19687 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (b x (R x y z)) u) x (T (y*z) u)) = (a (T x u) y z) :=
  (Eq.symm (e19567 x y z u (L (T (b x (R x y z)) u) x (T (y*z) u)) (e19686 (T (b x (R x y z)) u) x u (y*z))))
theorem e19688 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (b x (R x y z)) u) x (y*z)) = (a (T x u) y z) :=
  (e12526 (L (T (b x (R x y z)) u) x (y*z)) (L (T (b x (R x y z)) u) x (T (y*z) u)) (a (T x u) y z) (Eq.symm (e19526 x y z u (y*z) u)) (e19687 x y z u))
theorem e19689 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T x y) z u) = (T (a x z u) y) :=
  (Eq.symm (e12526 (T (a x z u) y) (L (T (b x (R x z u)) y) x (z*u)) (a (T x y) z u) (Eq.symm (e19499 x z u y)) (e19688 x z u y)))
theorem e19690 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a (T y x) z u)) = ((a y z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e19689 y x z u)))) (e23 x (a y z u)))
theorem e19691 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(z*w)) = ((L z u (K x y))*w) :=
  (Eq.trans (e17106 x y z u w) (congrArg (fun j : X => (j*w)) (Eq.symm (e15531 z u x y))))
theorem e19692 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z u))*(u*(a x y z))) = ((a x y z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(u*(a x y z)))) (Eq.symm (e12590 x y z u)))) (e2881 (a x y z) u))
theorem e19693 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (a x y z) u z)*w) = ((a x y (K z w))*(w*(a x y z))) :=
  (Eq.symm (Eq.trans (e19692 x y z w) (congrArg (fun j : X => (j*w)) (Eq.symm (e19484 x y z u)))))
theorem e19694 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (a x y z) u z)*(z*w)) = ((a x y (K z w))*((z*w)*(a x y z))) :=
  (Eq.trans (e19693 x y z u (z*w)) (congrArg (fun j : X => ((a x y j)*((z*w)*(a x y z)))) (e12907 z w)))
theorem e19695 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (a x y z) u z)*(z*w)) = ((a x y (K z w))*(z*(w*(a x y z)))) :=
  (Eq.trans (e19694 x y z u w) (congrArg (fun j : X => ((a x y (K z w))*j)) (e17749 z w x y)))
theorem e19696 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (a x y z) u z)*(z*w)) = ((L z w (K x y))*(w*(a x y z))) :=
  (Eq.symm (e12439 ((L z w (K x y))*(w*(a x y z))) ((a x y (K z w))*(z*(w*(a x y z)))) ((L (a x y z) u z)*(z*w)) (Eq.symm (e19691 x y z w (w*(a x y z)))) (e19695 x y z u w)))
theorem e19697 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (a (T y z) u w)) = (x*(a x u (K w y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e13181 x u w y z))) (e15535 x u w (T y z))))
theorem e19698 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (a (T y z) u w)) = (T x (a y u w)) :=
  (Eq.symm (e12439 (T x (a y u w)) (x*(a x u (K w y))) (T x (a (T y z) u w)) (Eq.symm (e15535 x u w y)) (e19697 x y z u w)))
theorem e19699 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((a (T x y) z u)*w) (a x z u)) = v5 → (w*(a (T x y) z u)) = v5 :=
  fun h1 => (e12581 (a (T x y) z u) w v5 (Eq.trans (e19698 ((a (T x y) z u)*w) x y z u) h1))
theorem e19700 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((T (a x y z) u)*(z*w)) (a x y z)) = ((K (a x y z) u)*(z*(w*(a x y z)))) :=
  (Eq.trans (e12985 (a x y z) u (z*w)) (congrArg (fun j : X => ((K (a x y z) u)*j)) (e17749 z w x y)))
theorem e19701 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((T (a x y z) u)*(z*w)) (a x y z)) = ((a x y (K z u))*(z*(w*(a x y z)))) :=
  (Eq.trans (e19700 x y z u w) (congrArg (fun j : X => (j*(z*(w*(a x y z))))) (Eq.symm (e12590 x y z u))))
theorem e19702 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((T (a x y z) u)*(z*w)) (a x y z)) = ((L z u (K x y))*(w*(a x y z))) :=
  (Eq.symm (e12439 ((L z u (K x y))*(w*(a x y z))) ((a x y (K z u))*(z*(w*(a x y z)))) (T ((T (a x y z) u)*(z*w)) (a x y z)) (Eq.symm (e19691 x y z u (w*(a x y z)))) (e19701 x y z u w)))
theorem e19703 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((a (T x y) z u)*(u*w)) (a x z u)) = ((L u y (K x z))*(w*(a x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*(u*w)) (a x z u))) (Eq.symm (e19689 x y z u)))) (e19702 x z u y w))
theorem e19704 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L x y (K z u))*(w*(a z u x))) = ((x*w)*(a (T z y) u x)) :=
  (Eq.symm (e19699 z y u x (x*w) ((L x y (K z u))*(w*(a z u x))) (e19703 z y u x w)))
theorem e19705 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L x y (K z u))*(w*(a z u x))) = (x*(w*(a (T z y) u x))) :=
  (Eq.symm (e12439 (x*(w*(a (T z y) u x))) ((x*w)*(a (T z y) u x)) ((L x y (K z u))*(w*(a z u x))) (Eq.symm (e17749 x w (T z y) u)) (e19704 x y z u w)))
theorem e19706 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (a x y z) u z)*(z*w)) = (z*(w*(a (T x w) y z))) :=
  (e12526 ((L (a x y z) u z)*(z*w)) ((L z w (K x y))*(w*(a x y z))) (z*(w*(a (T x w) y z))) (e19696 x y z u w) (e19705 z w x y w))
theorem e19707 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (a x y z) u z)*(z*w)) = (z*((a x y z)*w)) :=
  (Eq.trans (e19706 x y z u w) (congrArg (fun j : X => (z*j)) (e19690 w x y z)))
theorem e19708 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(z*u)) = (z*((a x y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e1708 (a x y z) z (1:X)))) (e19707 x y z (b z (T z (1:X))) u))
theorem e19709 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y z) (z*u)) = (z*(b (a x y z) u)) :=
  (e12425 (a x y z) (b (a x y z) (z*u)) (z*((a x y z)*(b (a x y z) u))) (z*(b (a x y z) u)) (e415 (a x y z) z u (a x y z)) (e19708 x y z (b (a x y z) u)))
theorem e19710 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*y) x (K y z)) = (x*y) :=
  (Eq.symm (e12439 (x*y) (T (x*y) (a z x y)) (L (x*y) x (K y z)) (Eq.symm (e17142 x y z)) (e13160 (x*y) x y z)))
theorem e19711 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b (x*y) (s (x*(y*z)) z)) (1:X)) (b ((x*y)*z) (x*(y*z))) (x*(y*z))) = (b (x*(y*z)) ((x*y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j (1:X)) (b ((x*y)*z) (x*(y*z))) (x*(y*z)))) (e17381 x y z))) (e12729 ((x*y)*z) (x*(y*z))))
theorem e19712 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b (x*y) (s (x*(y*z)) z)) (1:X)) (b (x*y) (s (x*(y*z)) z)) (x*(y*z))) = (b (x*(y*z)) ((x*y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (b (x*y) (s (x*(y*z)) z)) (1:X)) j (x*(y*z)))) (e17381 x y z))) (e19711 x y z))
theorem e19713 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (L (b (b (x*y) (s (x*(y*z)) z)) (1:X)) (b (x*y) (s (x*(y*z)) z)) (x*(y*z))) :=
  (e12439 (a x y z) (b (x*(y*z)) ((x*y)*z)) (L (b (b (x*y) (s (x*(y*z)) z)) (1:X)) (b (x*y) (s (x*(y*z)) z)) (x*(y*z))) (e267 x y z) (e19712 x y z))
theorem e19714 [Identities X] [FlexibleAll X] (x y z : X) : (L (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (b (z*y) (s (z*(y*x)) x)) (z*(y*x))) = (a z y x) :=
  (Eq.symm (Eq.trans (e19713 z y x) (congrArg (fun j : X => (L j (b (z*y) (s (z*(y*x)) x)) (z*(y*x)))) (e17390 z y x))))
theorem e19715 [Identities X] (x y z u w : X) : (x*(a y z (K u w))) = (x*(a w z (K y u))) :=
  (e636 (a y z (K u w)) (a w z (K y u)) x (e9066 y z u w))
theorem e19716 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(a y z (K u w))) = (x*(a u w (K y z))) :=
  (Eq.trans (e19715 x y z u w) (congrArg (fun j : X => (x*j)) (e15513 w z y u)))
theorem e19717 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(a y z (K u w))) = (b x (L y (K w u) z)) :=
  (e12526 ((b x y)*(a y z (K u w))) ((b x y)*(a u w (K y z))) (b x (L y (K w u) z)) (e19716 (b x y) y z u w) (e19590 x y u w z))
theorem e19718 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(a y z (K u w))) = (b x (L y u (K w z))) :=
  (Eq.trans (e19717 x y z u w) (congrArg (fun j : X => (b x j)) (e16823 y w u z)))
theorem e19719 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (K z u)) = (a z u (K y x)) :=
  (Eq.symm (e12526 (a z u (K y x)) (a (b y (1:X)) u (K z x)) (a x (b y (1:X)) (K z u)) (Eq.symm (e14486 y u z x)) (e15513 (b y (1:X)) u z x)))
theorem e19720 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y (b z u) w)) = (K x (L y w (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y w (b u j)))) (e165 u z))) (e16429 x y w u (b z u))))
theorem e19721 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y (b (z*u) (s (z*(u*w)) w)) v5)) = (K x (L y v5 (a z u w))) :=
  (Eq.trans (e19720 x y (z*u) (s (z*(u*w)) w) v5) (congrArg (fun j : X => (K x (L y v5 j))) (Eq.symm (e17530 z u w))))
theorem e19722 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) u)*(K x (L u y z))) = (s u (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) u)*j)) (e7216 x y z u))) (e16131 (L x y z) u))
theorem e19723 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (a x y z) u)*(K (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (L u (b (x*y) (s (x*(y*z)) z)) (x*(y*z))))) = (s u (L (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (b (x*y) (s (x*(y*z)) z)) (x*(y*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j u)*(K (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (L u (b (x*y) (s (x*(y*z)) z)) (x*(y*z)))))) (e19714 z y x))) (e19722 (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (b (x*y) (s (x*(y*z)) z)) (x*(y*z)) u))
theorem e19724 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (b (u*z) (s (u*(z*y)) y)) (u*(z*y)))) = ((b (a u z y) x)*(K (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (L x (u*(z*y)) (a u z y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (a u z y) x)*j)) (e19721 (a (b y (1:X)) (b z (1:X)) (b u (1:X))) x u z y (u*(z*y))))) (e19723 u z y x)))
theorem e19725 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (b (u*z) (s (u*(z*y)) y)) (u*(z*y)))) = ((b (a u z y) x)*(a (b y (1:X)) (b z (1:X)) (K (b u (1:X)) (L x (u*(z*y)) (a u z y))))) :=
  (Eq.trans (e19724 x y z u) (congrArg (fun j : X => ((b (a u z y) x)*j)) (Eq.symm (e12590 (b y (1:X)) (b z (1:X)) (b u (1:X)) (L x (u*(z*y)) (a u z y))))))
theorem e19726 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (b (u*z) (s (u*(z*y)) y)) (u*(z*y)))) = ((b (a u z y) x)*(a (b y (1:X)) (b z (1:X)) (K x (L u (u*(z*y)) (a u z y))))) :=
  (Eq.trans (e19725 x y z u) (congrArg (fun j : X => ((b (a u z y) x)*(a (b y (1:X)) (b z (1:X)) j))) (e15862 u x (u*(z*y)) (a u z y))))
theorem e19727 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (b (u*z) (s (u*(z*y)) y)) (u*(z*y)))) = ((b (a u z y) x)*(a (b y (1:X)) (b z (1:X)) (K x u))) :=
  (Eq.trans (e19726 x y z u) (congrArg (fun j : X => ((b (a u z y) x)*(a (b y (1:X)) (b z (1:X)) (K x j)))) (e19204 u (u*(z*y)) z y)))
theorem e19728 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (b (u*z) (s (u*(z*y)) y)) (u*(z*y)))) = ((b (a u z y) x)*(a x u (K z (b y (1:X))))) :=
  (Eq.trans (e19727 x y z u) (congrArg (fun j : X => ((b (a u z y) x)*j)) (e19719 (b y (1:X)) z x u)))
theorem e19729 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (b (u*z) (s (u*(z*y)) y)) (u*(z*y)))) = ((b (a u z y) x)*(a x u (K y z))) :=
  (Eq.trans (e19728 x y z u) (congrArg (fun j : X => ((b (a u z y) x)*(a x u j))) (e12487 z y)))
theorem e19730 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (b (u*z) (s (u*(z*y)) y)) (u*(z*y)))) = (b (a u z y) (L x y (K z u))) :=
  (Eq.symm (e12439 (b (a u z y) (L x y (K z u))) ((b (a u z y) x)*(a x u (K y z))) (s x (L (a (b y (1:X)) (b z (1:X)) (b u (1:X))) (b (u*z) (s (u*(z*y)) y)) (u*(z*y)))) (Eq.symm (e19718 (a u z y) x u y z)) (e19729 x y z u)))
theorem e19731 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y z) (L u z (K y x))) = (s u (a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s u j)) (e19714 z y x))) (e19730 u z y x)))
theorem e19732 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (a z y x)) = (b (a z y x) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a z y x) j)) (e19710 x y z))) (e19731 z y x (x*y))))
theorem e19733 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b z ((z*y)*x))) = ((x*y)*(a z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e13205 z y x)))) (e12831 x y (a z y x)))
theorem e19734 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x ((x*y)*z)) (y*z)) = (b ((z*y)*(a x y z)) (z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*y))) (e19733 z y x))) (e15818 z y (b x ((x*y)*z)))))
theorem e19735 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x ((x*y)*z)) (y*z)) = (b (z*y) (s (z*y) (a x y z))) :=
  (Eq.symm (e12439 (b (z*y) (s (z*y) (a x y z))) (b ((z*y)*(a x y z)) (z*y)) (b (b x ((x*y)*z)) (y*z)) (Eq.symm (e12760 (z*y) (a x y z))) (e19734 x y z)))
theorem e19736 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x ((x*y)*z)) (y*z)) = (b (z*y) (b (a x y z) (z*y))) :=
  (Eq.trans (e19735 x y z) (congrArg (fun j : X => (b (z*y) j)) (e19732 z y x)))
theorem e19737 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b (a z y x) (x*y))) = (b (z*y) (s (z*(y*x)) x)) :=
  (Eq.symm (e12526 (b (z*y) (s (z*(y*x)) x)) (b (b z ((z*y)*x)) (y*x)) (b (x*y) (b (a z y x) (x*y))) (Eq.symm (e17550 z y x)) (e19736 z y x)))
theorem e19738 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (s (x*(y*z)) z)) = (b (z*y) (z*(b (a x y z) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (z*y) j)) (e19709 x y z y))) (e19737 z y x)))
theorem e19739 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (L x y z)) x (y*z)) = (b (x*y) (x*(b (a z y x) y))) :=
  (e12526 (L (b x (L x y z)) x (y*z)) (b (z*y) (s (z*(y*x)) x)) (b (x*y) (x*(b (a z y x) y))) (e17987 x y z) (e19738 z y x))
theorem e19740 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(L (b x (L x y z)) x (y*z))) = (x*(b (a z y x) y)) :=
  (e12642 (x*y) (x*(b (a z y x) y)) (L (b x (L x y z)) x (y*z)) (Eq.symm (e19739 x y z)))
theorem e19741 [Identities X] [FlexibleAll X] (x y z : X) : (x*(L (b y (L y x z)) y (x*z))) = (b (a z x y) x) :=
  (e19498 y x x z y (x*z) (b (a z x y) x) (e19740 y x z))
theorem e19742 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (L x y z)) x (y*z)) = (b y (b (a z y x) y)) :=
  (Eq.symm (e117 y (L (b x (L x y z)) x (y*z)) (b (a z y x) y) (e19741 y x z)))
theorem e19743 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b (a x y z) y) y) (b (b (a x y z) y) y) (b (a x y z) y)) = (b (L (b z (L z y x)) z (y*x)) (1:X)) :=
  (Eq.trans (e17983 (b (a x y z) y) y) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e19742 z y x))))
theorem e19744 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (a x y z) y) (b (b (a x y z) y) y) (b (a x y z) y)) = (b (L (b z (L z y x)) z (y*x)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (b (a x y z) y) y) (b (a x y z) y))) (Eq.symm (e12460 (a x y z) y)))) (e19743 x y z))
theorem e19745 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (b (b (a x y z) y) y) (b (a x y z) y)) = (b (L (b z (L z y x)) z (y*x)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (b (a x y z) y) y) (b (a x y z) y))) (e17130 x y z))) (e19744 x y z))
theorem e19746 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) (b (a x y z) y)) = (b (L (b z (L z y x)) z (y*x)) (1:X)) :=
  (e19497 (a x y z) (a x y z) y (b (L (b z (L z y x)) z (y*x)) (1:X)) (e19745 x y z))
theorem e19747 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) y) = (b (L (b z (L z y x)) z (y*x)) (1:X)) :=
  (e12526 (L (a x y z) (a x y z) y) (L (a x y z) (a x y z) (b (a x y z) y)) (b (L (b z (L z y x)) z (y*x)) (1:X)) (Eq.symm (e19496 (a x y z) y)) (e19746 x y z))
theorem e19748 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) y) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (Eq.symm (e12439 (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (b (L (b z (L z y x)) z (y*x)) (1:X)) (L (a x y z) (a x y z) y) (Eq.symm (e17527 z y x)) (e19747 x y z)))
theorem e19749 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (b (L y z u) (1:X))) (a x (b (L y z u) (1:X)) y) (b (L y z u) (1:X))) = (a (b y (1:X)) (b (b (L y z u) (1:X)) (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a x (b (L y z u) (1:X)) y) (b (L y z u) (1:X)))) (e19495 x y z u))) (e19748 x (b (L y z u) (1:X)) y))
theorem e19750 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b (b (L x y z) (1:X)) (1:X)) (b u (1:X))) = (a u x (b (L x y z) (1:X))) :=
  (Eq.symm (e12526 (a u x (b (L x y z) (1:X))) (L (a u x (b (L x y z) (1:X))) (a u (b (L x y z) (1:X)) x) (b (L x y z) (1:X))) (a (b x (1:X)) (b (b (L x y z) (1:X)) (1:X)) (b u (1:X))) (Eq.symm (e19484 u x (b (L x y z) (1:X)) (a u (b (L x y z) (1:X)) x))) (e19749 u x y z)))
theorem e19751 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (L x y z) (b u (1:X))) = (a u x (b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) j (b u (1:X)))) (e12437 (L x y z)))) (e19750 x y z u))
theorem e19752 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) y (L y z u)) = (a x y (b (L y z u) (1:X))) :=
  (e12526 (a (b x (1:X)) y (L y z u)) (a (b y (1:X)) (L y z u) (b x (1:X))) (a x y (b (L y z u) (1:X))) (Eq.symm (e19483 y z u (b x (1:X)))) (e19751 y z u x))
theorem e19753 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (b (L y z u) (1:X))) = (a y y (L x z u)) :=
  (Eq.symm (e12526 (a y y (L x z u)) (a (b x (1:X)) y (L y z u)) (a x y (b (L y z u) (1:X))) (Eq.symm (e18173 x y z u)) (e19752 x y z u)))
theorem e19754 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y (b (L y z u) (1:X))) (x*y)) = (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) :=
  (Eq.trans (e17363 x y (b (L y z u) (1:X))) (congrArg (fun j : X => (s (x*j) (b (L y z u) (1:X)))) (e3420 y z u)))
theorem e19755 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x x (L y z u)) (y*x)) = (s (y*(b (L x z u) x)) (b (L x z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*x))) (e19753 y x z u))) (e19754 y x z u))
theorem e19756 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) = ((a (L x z u) y y)*(x*y)) :=
  (Eq.symm (e19482 y (L x z u) (x*y) (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) (e19755 y x z u)))
theorem e19757 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) = ((a x y (L y z u))*(x*y)) :=
  (Eq.trans (e19756 x y z u) (congrArg (fun j : X => (j*(x*y))) (e18017 x z u y)))
theorem e19758 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) = (x*(y*(a x y (L y z u)))) :=
  (Eq.symm (e12439 (x*(y*(a x y (L y z u)))) ((a x y (L y z u))*(x*y)) (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) (Eq.symm (e19481 x y (L y z u))) (e19757 x y z u)))
theorem e19759 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) = (x*(L y y (L (b x y) z u))) :=
  (Eq.trans (e19758 x y z u) (congrArg (fun j : X => (x*j)) (Eq.symm (e19465 y x z u))))
theorem e19760 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) = ((L x y (L y z u))*y) :=
  (Eq.symm (e12439 ((L x y (L y z u))*y) (x*(L y y (L (b x y) z u))) (s (x*(b (L y z u) y)) (b (L y z u) (1:X))) (Eq.symm (e19480 x y z u)) (e19759 x y z u)))
theorem e19761 (x y z : X) : (R x (1:X) y) = z → x = z :=
  fun h1 => (e12658 x (1:X) y z (Eq.trans h1 (Eq.symm (e5371 z y))))
theorem e19762 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (b x (L x y z)) u) (1:X)) = (a u x (b x (L x y z))) :=
  (e12731 (a u x (b x (L x y z))) (a x (b x (L x y z)) u) (e18986 u x y z))
theorem e19763 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (b x (L x y z)) u) x) = (x*(a u x (b x (L x y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e19762 x y z u))) (e17166 x (b x (L x y z)) u)))
theorem e19764 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (b x (1:X)) y)) (b x y)) = (T (b x (1:X)) (b x y)) :=
  (Eq.symm (Eq.trans (e12460 (b x (1:X)) (b x y)) (congrArg (fun j : X => (b j (b x y))) (e12783 x y))))
theorem e19765 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (1:X)) (b x y)) = (T (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e3 x y))) (e17253 x (b x y))))
theorem e19766 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (b x (1:X)) y)) (b x y)) = (T (b x (1:X)) y) :=
  (e12526 (b (b x (b (b x (1:X)) y)) (b x y)) (T (b x (1:X)) (b x y)) (T (b x (1:X)) y) (e19764 x y) (e19765 x y))
theorem e19767 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y y) (b y x)) = (T (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b y x))) (e19221 y x))) (e19766 y x))
theorem e19768 [Identities X] (x y z u w v5 : X) : (L x y (a z u (K y w))) = v5 → x = v5 :=
  fun h1 => (e13217 x y (w*(b (L w u z) y)) v5 (Eq.trans (congrArg (fun j : X => (L x y j)) (e9028 y w u z)) h1))
theorem e19769 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (L x y z)) u) = (a u y (K x z)) :=
  (e13933 u (L x y z) x (a u y (K x z)) (e13312 u x y z))
theorem e19770 [Identities X] [FlexibleAll X] (x y z u : X) : (L (s x (a y z u)) z (K u y)) = (b (a y z u) x) :=
  (Eq.symm (e12439 (b (a y z u) x) (T (s x (a y z u)) (a y z u)) (L (s x (a y z u)) z (K u y)) (Eq.symm (e43 x (a y z u))) (e13160 (s x (a y z u)) z u y)))
theorem e19771 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (s x (a y z (b z (L z u w)))) z (K (b z (L z u w)) (b z y))) = (b (a (b z y) z (b z (L z u w))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s x j) z (K (b z (L z u w)) (b z y)))) (e18973 z y u w))) (e19770 x (b z y) z (b z (L z u w))))
theorem e19772 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (s x (a y z (b z (L z u w)))) z (a (b z y) u (K z w))) = (b (a (b z y) z (b z (L z u w))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s x (a y z (b z (L z u w)))) z j)) (e19769 z u w (b z y)))) (e19771 x y z u w))
theorem e19773 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a (b x y) x (b x (L x z u))) w) = (s w (a y x (b x (L x z u)))) :=
  (Eq.symm (e19768 (s w (a y x (b x (L x z u)))) x (b x y) z u (b (a (b x y) x (b x (L x z u))) w) (e19772 w y x z u)))
theorem e19774 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a y z (b z (L z u w)))) = (b (a y z (b z (L z u w))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e18973 z y u w))) (e19773 z y u w x)))
theorem e19775 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (b x (1:X)) y)) (s y x)) = (b x (1:X)) :=
  (e12519 (s y x) (b x (1:X)) (b x (b (b x (1:X)) y)) (e16989 y x))
theorem e19776 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y y) (s x y)) = (b y (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s x y))) (e19221 y x))) (e19775 y x))
theorem e19777 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L x (a y z (b z (L z u w))) (a y z (b z (L z u w)))) (s x (a y z (b z (L z u w))))) = (a z (b z (L z u w)) y) :=
  (e12526 (b (L x (a y z (b z (L z u w))) (a y z (b z (L z u w)))) (s x (a y z (b z (L z u w))))) (b (a y z (b z (L z u w))) (1:X)) (a z (b z (L z u w)) y) (e19776 x (a y z (b z (L z u w)))) (e18986 y z u w))
theorem e19778 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L x (a y z (b z (L z u w))) (a y z (b z (L z u w)))) (b (a y z (b z (L z u w))) x)) = (a z (b z (L z u w)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x (a y z (b z (L z u w))) (a y z (b z (L z u w)))) j)) (e19774 x y z u w))) (e19777 x y z u w))
theorem e19779 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b (a x y (b y (L y z u))) (1:X)) w) = (a y (b y (L y z u)) x) :=
  (e12526 (T (b (a x y (b y (L y z u))) (1:X)) w) (b (L w (a x y (b y (L y z u))) (a x y (b y (L y z u)))) (b (a x y (b y (L y z u))) w)) (a y (b y (L y z u)) x) (Eq.symm (e19767 w (a x y (b y (L y z u))))) (e19778 w x y z u))
theorem e19780 [Identities X] [FlexibleAll X] (x y z u : X) : (s (L (T x y) z u) y) = (b y (L x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (Eq.symm (e41 x y z u)))) (e12875 (L x z u) y))
theorem e19781 [Identities X] [FlexibleAll X] (x y z u : X) : (s (L (b x y) z u) y) = (b y (L (s y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L j z u) y)) (e12746 y x))) (e19780 (s y x) y z u))
theorem e19782 [Identities X] (x y z u w v5 : X) : (K x (T (y*(b (L y z u) w)) (L y z u))) = v5 → (K x (s (y*w) (L y z u))) = v5 :=
  fun h1 => (e13741 x (L y z u) (y*w) v5 (Eq.trans (congrArg (fun j : X => (K x (T j (L y z u)))) (e674 y z u w)) h1))
theorem e19783 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (y*(b (L y z u) w)) y)) = (K x (s (y*w) (L y z u))) :=
  (Eq.symm (e19782 x y z u w (K x (T (y*(b (L y z u) w)) y)) (e15829 x (y*(b (L y z u) w)) y z u)))
theorem e19784 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (y*z) (L y u w))) = (K x ((b (L y u w) z)*y)) :=
  (Eq.symm (e12526 (K x ((b (L y u w) z)*y)) (K x (T (y*(b (L y u w) z)) y)) (K x (s (y*z) (L y u w))) (Eq.symm (e4754 x y (b (L y u w) z))) (e19783 x y u w z)))
theorem e19785 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b (L y z u) w)*y)) = (K x (y*(s w (L y z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e17912 y w z u))) (e19784 x y w z u)))
theorem e19786 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x y)*(b (L (b x y) z u) x)) = (b (L (b x y) z u) (T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x y) z u) j)) (Eq.symm (e12473 y x)))) (e674 (b x y) z u x)))
theorem e19787 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(b (b u ((s u x)*(L x y z))) x)) = (b (L (b x (L x y z)) x u) (T (L x y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*(b j x))) (e16962 x y z u))) (e19786 x (L x y z) x u))
theorem e19788 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(b (b u ((s u x)*(L x y z))) x)) = (b (L (b x (L x y z)) x u) (L x y z)) :=
  (Eq.trans (e19787 x y z u) (congrArg (fun j : X => (b (L (b x (L x y z)) x u) j)) (e3575 x y z)))
theorem e19789 [Identities X] (x y z : X) : ((K x y)*((L y x z)*x)) = (x*(L y x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((L y x z)*x))) (e3020 x y z))) (e2881 x (L y x z)))
theorem e19790 [Identities X] [FlexibleAll X] (x y z : X) : (b ((L x y z)*y) (x*y)) = (b (y*(L x y z)) (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*x))) (e19789 y x z))) (e15818 y x ((L x y z)*y))))
theorem e19791 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(L y x z)) (x*y)) = (b x (y*(b (L y x z) x))) :=
  (e12526 (b (x*(L y x z)) (x*y)) (b ((L y x z)*x) (y*x)) (b x (y*(b (L y x z) x))) (Eq.symm (e19790 y x z)) (e13200 y x z x))
theorem e19792 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (L z y x)) = (b y (z*(b (L z y x) y))) :=
  (Eq.symm (e12439 (b y (z*(b (L z y x) y))) (b (y*(L z y x)) (y*z)) (a x y (L z y x)) (Eq.symm (e19791 y z x)) (e17091 x y z)))
theorem e19793 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((b x (L x y z))*(b (b u ((s u x)*(L x y z))) x))) = (a u x (L (b x (L x y z)) x u)) :=
  (Eq.symm (Eq.trans (e19792 u x (b x (L x y z))) (congrArg (fun j : X => (b x ((b x (L x y z))*(b j x)))) (e16962 x y z u))))
theorem e19794 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (L (b y (L y z u)) y x)) = (b y (b (L (b y (L y z u)) y x) (L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e19788 y z u x))) (e19793 y z u x)))
theorem e19795 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x (b (L (b x (L x y z)) x u) (L x y z))) w) = (a u x (K (L (b x (L x y z)) x u) w)) :=
  (Eq.symm (Eq.trans (e12590 u x (L (b x (L x y z)) x u) w) (congrArg (fun j : X => (K j w)) (e19794 u x y z))))
theorem e19796 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (b (L (b y (L y z u)) y w) (L y z u)) y)) = (a w y (K (L (b y (L y z u)) y w) x)) :=
  (e14032 y (b (L (b y (L y z u)) y w) (L y z u)) x (a w y (K (L (b y (L y z u)) y w) x)) (e19795 y z u w x))
theorem e19797 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b (L y z u) (L (b y (L y z u)) y w))*y)) = (a w y (K (L (b y (L y z u)) y w) x)) :=
  (Eq.symm (e12526 (a w y (K (L (b y (L y z u)) y w) x)) (K x (b (b (L (b y (L y z u)) y w) (L y z u)) y)) (K x ((b (L y z u) (L (b y (L y z u)) y w))*y)) (Eq.symm (e19796 x y z u w)) (e15069 x (L (b y (L y z u)) y w) (L y z u) y)))
theorem e19798 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s (L (b y (L y z u)) y w) (L y z u)))) = (a w y (K (L (b y (L y z u)) y w) x)) :=
  (e12526 (K x (y*(s (L (b y (L y z u)) y w) (L y z u)))) (K x ((b (L y z u) (L (b y (L y z u)) y w))*y)) (a w y (K (L (b y (L y z u)) y w) x)) (Eq.symm (e19785 x y z u (L (b y (L y z u)) y w))) (e19797 x y z u w))
theorem e19799 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (L y z u) (L (s (L y z u) y) y w)))) = (a w y (K (L (b y (L y z u)) y w) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e19781 y (L y z u) y w))) (e19798 x y z u w))
theorem e19800 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (L y z u) (L (b y (L y z u)) y w)))) = (a w y (K (L (b y (L y z u)) y w) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b (L y z u) (L j y w))))) (e9021 y z u))) (e19799 x y z u w))
theorem e19801 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(a y x (K z u))) = w → (K x (L y u z)) = w :=
  fun h1 => (e15893 x y u z w (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e15513 x u z y)) h1))
theorem e19802 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(a y x (K z u))) = (K x (L y u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e15513 x u z y))) (e14489 x y u z))
theorem e19803 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x y)*(a y x (K z (L u w v5)))) = (K x (L y u (L z w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a y x j))) (e7216 z w v5 u))) (e19802 x y (L z w v5) u))
theorem e19804 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y (L z u w) v5)) = (K x (L y z (L v5 u w))) :=
  (e19801 x y v5 (L z u w) (K x (L y z (L v5 u w))) (e19803 x y v5 z u w))
theorem e19805 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (K z x)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12487 x z))) (e7529 x y (b z (1:X))))
theorem e19806 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (L x u w))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e3750 z u x w))) (e19805 x y (L z ((b z u)*x) w)))
theorem e19807 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(a z y (K x u))) = (K x (L y u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e15513 y u x z))) (e15505 x y u z))
theorem e19808 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y (L z u w) z)) = ((K x y)*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e19806 z y x u w))) (e19807 x y z (L z u w))))
theorem e19809 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y (L z u w) z)) = v5 → (K x y) = v5 :=
  fun h1 => (e111 (K x y) v5 (Eq.trans (Eq.symm (e19808 x y z u w)) h1))
theorem e19810 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (L z u w))) = v5 → (K x y) = v5 :=
  fun h1 => (e19809 x y z u w v5 (Eq.trans (e19804 x y z u w z) h1))
theorem e19811 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (L y z u) z (b u (1:X)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e190 y z (b u (1:X)) z u))) (e14491 x y z u))
theorem e19812 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (L y z u) u z)) = (K x y) :=
  (Eq.symm (e12526 (K x y) (K x (L (L y z u) z (b u (1:X)))) (K x (L (L y z u) u z)) (Eq.symm (e19811 x y z u)) (e16430 x (L y z u) z u)))
theorem e19813 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (L (b (y*(b z (1:X))) u) z (b z (1:X))) y (b z (1:X)))) = (K x (z*(b y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j y (b z (1:X))))) (Eq.symm (e18403 y z u)))) (e19812 x (z*(b y u)) (b z (1:X)) y))
theorem e19814 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (L (b (y*(b z (1:X))) u) z (b z (1:X))) z y)) = (K x (z*(b y u))) :=
  (e12526 (K x (L (L (b (y*(b z (1:X))) u) z (b z (1:X))) z y)) (K x (L (L (b (y*(b z (1:X))) u) z (b z (1:X))) y (b z (1:X)))) (K x (z*(b y u))) (Eq.symm (e16430 x (L (b (y*(b z (1:X))) u) z (b z (1:X))) y z)) (e19813 x y z u))
theorem e19815 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b (y*(b z (1:X))) u) z y)) = (K x (z*(b y u))) :=
  (e12526 (K x (L (b (y*(b z (1:X))) u) z y)) (K x (L (L (b (y*(b z (1:X))) u) z (b z (1:X))) z y)) (K x (z*(b y u))) (Eq.symm (e13676 x (b (y*(b z (1:X))) u) z z y)) (e19814 x y z u))
theorem e19816 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b ((b y (1:X))*(L (b (b y (1:X)) (1:X)) z u)) w) y (L (b (b y (1:X)) (1:X)) z u))) = (K x (y*(b (L (b (b y (1:X)) (1:X)) z u) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (b j w) y (L (b (b y (1:X)) (1:X)) z u)))) (e12797 (b y (1:X)) z u))) (e19815 x (L (b (b y (1:X)) (1:X)) z u) y w))
theorem e19817 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (b y (L y z u)) w) y (L (b (b y (1:X)) (1:X)) z u))) = (K x (y*(b (L (b (b y (1:X)) (1:X)) z u) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (b j w) y (L (b (b y (1:X)) (1:X)) z u)))) (e291 y z u))) (e19816 x y z u w))
theorem e19818 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (b y (L y z u)) w) y (L y z u))) = (K x (y*(b (L (b (b y (1:X)) (1:X)) z u) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (b (b y (L y z u)) w) y (L j z u)))) (e12437 y))) (e19817 x y z u w))
theorem e19819 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (L (b (b y (1:X)) (1:X)) z u) w))) = (K x (b (b y (L y z u)) w)) :=
  (Eq.symm (e19810 x (b (b y (L y z u)) w) y z u (K x (y*(b (L (b (b y (1:X)) (1:X)) z u) w))) (e19818 x y z u w)))
theorem e19820 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (L (b (b y (1:X)) (1:X)) z u) w))) = (K x ((b (L y z u) y)*w)) :=
  (Eq.symm (e12439 (K x ((b (L y z u) y)*w)) (K x (b (b y (L y z u)) w)) (K x (y*(b (L (b (b y (1:X)) (1:X)) z u) w))) (Eq.symm (e15069 x y (L y z u) w)) (e19819 x y z u w)))
theorem e19821 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b (L y z u) y)*w)) = (K x (y*(b (L y z u) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b (L j z u) w)))) (e12437 y))) (e19820 x y z u w)))
theorem e19822 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*y) (s (x*(y*z)) z))*(b u (1:X))) = (b (u*(a (b z (1:X)) (b y (1:X)) (b x (1:X)))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*j) (1:X))) (e17390 x y z))) (e13110 u (b (x*y) (s (x*(y*z)) z)))))
theorem e19823 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (z*x))) = (K (b z y) x) :=
  (Eq.symm (e12439 (K (b z y) x) (K x (b y z)) (K x (b y (z*x))) (e12525 z y x) (e16745 x y z)))
theorem e19824 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*x))) = u → (K x (b y z)) = u :=
  fun h1 => (e14032 z y x u (Eq.trans (Eq.symm (e19823 x y z)) h1))
theorem e19825 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (b x (1:X)) (b y (b (x*(a (b z (1:X)) (b u (1:X)) (b w (1:X)))) (1:X)))) = v5 → (K (b x (1:X)) (b y (b (w*u) (s (w*(u*z)) z)))) = v5 :=
  fun h1 => (e19824 (b x (1:X)) y (b (w*u) (s (w*(u*z)) z)) v5 (Eq.trans (congrArg (fun j : X => (K (b x (1:X)) (b y j))) (e19822 w u z x)) h1))
theorem e19826 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K ((x*(a (b y (1:X)) (b z (1:X)) (b u (1:X))))*w) (b x (1:X))) = v5 → (K (b x (1:X)) (b w (b (u*z) (s (u*(z*y)) y)))) = v5 :=
  fun h1 => (e19825 x w y z u v5 (Eq.trans (e12534 (b x (1:X)) w (x*(a (b y (1:X)) (b z (1:X)) (b u (1:X))))) h1))
theorem e19827 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((x*(a (b y (1:X)) (b z (1:X)) (b u (1:X))))*w)) = v5 → (K (b x (1:X)) (b w (b (u*z) (s (u*(z*y)) y)))) = v5 :=
  fun h1 => (e19826 x y z u w v5 (Eq.trans (e12487 ((x*(a (b y (1:X)) (b z (1:X)) (b u (1:X))))*w) x) h1))
theorem e19828 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((a (b y (1:X)) (b z (1:X)) (b u (1:X)))*w)) = v5 → (K (b x (1:X)) (b w (b (u*z) (s (u*(z*y)) y)))) = v5 :=
  fun h1 => (e19827 x y z u w v5 (Eq.trans (e17137 x (a (b y (1:X)) (b z (1:X)) (b u (1:X))) w) h1))
theorem e19829 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b ((b y (1:X))*((b z (1:X))*u)) ((b (z*y) (1:X))*u))*w)) = (K x (b (b (a (b u (1:X)) z y) (1:X)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e18238 z y u))) (e15069 x ((b (z*y) (1:X))*u) ((b y (1:X))*((b z (1:X))*u)) w)))
theorem e19830 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b ((b y (1:X))*((b z (1:X))*u)) ((b (z*y) (1:X))*u))*w)) = (K x ((a (b u (1:X)) z y)*w)) :=
  (Eq.symm (e12439 (K x ((a (b u (1:X)) z y)*w)) (K x (b (b (a (b u (1:X)) z y) (1:X)) w)) (K x ((b ((b y (1:X))*((b z (1:X))*u)) ((b (z*y) (1:X))*u))*w)) (Eq.symm (e9073 x (a (b u (1:X)) z y) w)) (e19829 x y z u w)))
theorem e19831 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((a (b y (1:X)) (b z (1:X)) u)*w)) = (K x ((a (b u (1:X)) z y)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*w))) (e17385 y z u))) (e19830 x y z u w))
theorem e19832 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x (1:X)) (b y (b (z*u) (s (z*(u*w)) w)))) = (K x ((a (b (b z (1:X)) (1:X)) u w)*y)) :=
  (e19828 x w u z y (K x ((a (b (b z (1:X)) (1:X)) u w)*y)) (e19831 x w u (b z (1:X)) y))
theorem e19833 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x (1:X)) (b y (b (z*u) (s (z*(u*w)) w)))) = (K x ((a z u w)*y)) :=
  (Eq.trans (e19832 x y z u w) (congrArg (fun j : X => (K x ((a j u w)*y))) (e12437 z)))
theorem e19834 [Identities X] [FlexibleAll X] (x y : X) : (L x y (b y (1:X))) = (L x y (b y x)) :=
  (e13252 x (L x y (b y (1:X))) (a y y x) (L x y (b y x)) (e18064 x y) (e19197 x y))
theorem e19835 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x (b ((a y z u)*w) v5)) = v6 → (T x (b (w*(a y z u)) v5)) = v6 :=
  fun h1 => (e18300 x w y z u (b (w*(a y z u)) v5) v6 (Eq.trans (congrArg (fun j : X => (T x j)) (e12909 w (a y z u) v5)) h1))
theorem e19836 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (a u w w))) = ((K x y)*(a x z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a x z j))) (e17796 u w y))) (e14489 x y z (a u w w))))
theorem e19837 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (a u w w))) = ((K x y)*(1:X)) :=
  (Eq.trans (e19836 x y z u w) (congrArg (fun j : X => ((K x y)*j)) (e269 x z)))
theorem e19838 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (a u w w))) = (K x y) :=
  (Eq.symm (e12439 (K x y) ((K x y)*(1:X)) (K x (L y z (a u w w))) (Eq.symm (e11 (K x y))) (e19837 x y z u w)))
theorem e19839 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y z (a u w w))) = (x*(K x y)) :=
  (Eq.trans (e2349 x (L y z (a u w w))) (congrArg (fun j : X => (x*j)) (e19838 x y z u w)))
theorem e19840 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y z (a u w w))) = (T x y) :=
  (Eq.symm (e12439 (T x y) (x*(K x y)) (T x (L y z (a u w w))) (e2349 x y) (e19839 x y z u w)))
theorem e19841 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y z (a u u w))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L y z j))) (e17579 w u))) (e19840 x y z (b w u) u))
theorem e19842 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b ((a y y z)*u) w)) = (T x (b u (b (a y y z) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e212 u (a y y z) w))) (e19841 x (b u (b (a y y z) w)) u y z))
theorem e19843 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (y*(a z z u)) w)) = (T x (b y (b (a z z u) w))) :=
  (e19835 x z z u y w (T x (b y (b (a z z u) w))) (e19842 x z u y w))
theorem e19844 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (T x (b y (b (a z z u) w)))) = (K x (b (y*(a z z u)) w)) :=
  (Eq.symm (Eq.trans (e2348 x (b (y*(a z z u)) w)) (congrArg (fun j : X => (b x j)) (e19843 x y z u w))))
theorem e19845 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (y*(a z z u)) w)) = v5 → (K x (b y (b (a z z u) w))) = v5 :=
  fun h1 => (e12625 x (b y (b (a z z u) w)) v5 (Eq.trans (e19844 x y z u w) h1))
theorem e19846 [Identities X] [FlexibleAll X] (x y : X) : (a x y (b (x*y) (1:X))) = (a y y x) :=
  (e12526 (a x y (b (x*y) (1:X))) (a x y (b y (1:X))) (a y y x) (e19303 x y) (e17036 x y))
theorem e19847 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*(b y z)) (x*z)) = (a x y (b y z)) :=
  (Eq.symm (Eq.trans (e12675 x y (b y z)) (congrArg (fun j : X => (s ((x*y)*(b y z)) (x*j))) (e3 y z))))
theorem e19848 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x y)*(a x z (a u w (K v5 y)))) = (K x (L y z (a u w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a x z j))) (Eq.symm (e12590 u w v5 y)))) (e14489 x y z (a u w v5)))
theorem e19849 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x y)*(a x z (a u y (K w v5)))) = (K x (L y z (a w v5 u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a x z j))) (e18339 w v5 u y))) (e19848 x y z w v5 u))
theorem e19850 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b x z) u)) = w → (a u y (K x z)) = w :=
  fun h1 => (e13172 u y x z w (Eq.trans (Eq.symm (e9066 x y (b x z) u)) h1))
theorem e19851 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (b y z) u)) = (a x u (K y z)) :=
  (Eq.symm (e19850 y u z x (a x y (K (b y z) u)) (e15513 y u (b y z) x)))

end AimBound.Cert
