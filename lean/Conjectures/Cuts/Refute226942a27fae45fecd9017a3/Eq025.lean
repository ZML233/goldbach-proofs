import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq024

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:9876. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e14389 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((T y z)*((K u w)*(K u w)))) = (K x (w*(b (T (T w u) u) (T y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14348 y z w u))) (e14388 x y z w u u)))
theorem e14390 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T ((K y z)*(u*(K y z))) w)) = (K x (z*(b (T (T z y) y) (T u w)))) :=
  (e12526 (K x (T ((K y z)*(u*(K y z))) w)) (K x ((T u w)*((K y z)*(K y z)))) (K x (z*(b (T (T z y) y) (T u w)))) (e14320 x y z u y z w) (e14389 x u w y z))
theorem e14391 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (y*(b (T (T y z) z) u)) w)) = (K x (y*(b (T (T y z) z) (T u w)))) :=
  (e12526 (K x (T (y*(b (T (T y z) z) u)) w)) (K x (T ((K z y)*(u*(K z y))) w)) (K x (y*(b (T (T y z) z) (T u w)))) (Eq.symm (e14298 x z y u w)) (e14390 x z y u w))
theorem e14392 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (y*(b (T (T y z) z) u)) w)) = (K x (T u w)) :=
  (Eq.symm (e12439 (K x (T u w)) (K x (y*(b (T (T y z) z) (T u w)))) (K x (T (y*(b (T (T y z) z) u)) w)) (Eq.symm (e14147 x y z (T u w))) (e14391 x y z u w)))
theorem e14393 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (b y z) y)) = (K x ((s z (K u w))*((s (1:X) y)*(K w u)))) :=
  (Eq.symm (e12526 (K x ((s z (K u w))*((s (1:X) y)*(K w u)))) (K x (T (u*(b (T (T u w) w) (b y z))) y)) (K x (T (b y z) y)) (Eq.symm (e14192 x u w y z)) (e14392 x u w (b y z) y)))
theorem e14394 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s y (K z u))*((s (1:X) w)*(K u z)))) = (K x (s y w)) :=
  (Eq.symm (e13741 x w y (K x ((s y (K z u))*((s (1:X) w)*(K u z)))) (e14393 x w y z u)))
theorem e14395 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*((s (1:X) w)*(K z u)))) = (K x (s y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*((s (1:X) w)*(K z u))))) (e2795 y u z))) (e14394 x y u z w))
theorem e14396 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*((b w (1:X))*(K z u)))) = (K x (s y w)) :=
  (e12526 (K x ((y*(K z u))*((b w (1:X))*(K z u)))) (K x ((y*(K z u))*((s (1:X) w)*(K z u)))) (K x (s y w)) (Eq.symm (e13817 x (y*(K z u)) w (K z u))) (e14395 x y z u w))
theorem e14397 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*(b w (K z u)))) = (K x (s y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*(K z u))*j))) (e13812 w z u))) (e14396 x y z u w))
theorem e14398 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s y z)*(b u (K z w)))) = (K x (s (s y (T z w)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(b u (K z w))))) (e4521 y z w))) (e14397 x (s y (T z w)) z w u))
theorem e14399 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(u*(b w (1:X))))) = (K x (u*(b w (K y z)))) :=
  (Eq.trans (e13845 x y z u (b w (1:X))) (congrArg (fun j : X => (K x (u*j))) (e13812 w y z)))
theorem e14400 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(u*(b w (1:X))))) = (K x (u*(b w (K z (b y (1:X)))))) :=
  (e12526 (K x ((K y z)*(u*(b w (1:X))))) (K x ((K z (b y (1:X)))*(u*(b w (1:X))))) (K x (u*(b w (K z (b y (1:X)))))) (Eq.symm (e10377 x z y (u*(b w (1:X))))) (e14399 x z (b y (1:X)) u w))
theorem e14401 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z (K u (b w (1:X)))))) = (K x (y*(b z (K w u)))) :=
  (Eq.symm (e12526 (K x (y*(b z (K w u)))) (K x ((K w u)*(y*(b z (1:X))))) (K x (y*(b z (K u (b w (1:X)))))) (Eq.symm (e14399 x w u y z)) (e14400 x w u y z)))
theorem e14402 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((y*z)*(b u (K y z)))) = (K x (s (z*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(b u (K y z))))) (e6 z y))) (e14397 x (z*y) y z u))
theorem e14403 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((y*(b z (1:X)))*(b u (K z y)))) = (K x (s ((b z (1:X))*y) u)) :=
  (e12526 (K x ((y*(b z (1:X)))*(b u (K z y)))) (K x ((y*(b z (1:X)))*(b u (K y (b z (1:X)))))) (K x (s ((b z (1:X))*y) u)) (Eq.symm (e14401 x (y*(b z (1:X))) u y z)) (e14402 x y (b z (1:X)) u))
theorem e14404 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((y*(s z y))*u)) = (K x ((T z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((T j y)*u))) (e12465 y z))) (e14148 x (y*(s z y)) y u)))
theorem e14405 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T (b y z) z)*u)) = (K x ((s z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((T j z)*u))) (e12746 z y))) (e14148 x (s z y) z u))
theorem e14406 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((y*(s (b z y) y))*u)) = (K x ((s y z)*u)) :=
  (e12526 (K x ((y*(s (b z y) y))*u)) (K x ((T (b z y) y)*u)) (K x ((s y z)*u)) (e14404 x y (b z y) u) (e14405 x z y u))
theorem e14407 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(y*z)) (K y (y*z))) = ((T x (K y z))*(y*z)) :=
  (Eq.trans (e9743 x (y*z) y) (congrArg (fun j : X => ((T x j)*(y*z))) (e12907 y z)))
theorem e14408 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(y*z)) (K y z)) = ((T x (K y z))*(y*z)) :=
  (e12526 (T (x*(y*z)) (K y z)) (T (x*(y*z)) (K y (y*z))) ((T x (K y z))*(y*z)) (Eq.symm (e2685 (x*(y*z)) y z)) (e14407 x y z))
theorem e14409 [Identities X] [FlexibleAll X] (x y z : X) : (T ((T x (y*z))*(y*z)) (K y z)) = ((T x (z*y))*(y*z)) :=
  (Eq.trans (e14408 (T x (y*z)) y z) (congrArg (fun j : X => (j*(y*z))) (e13398 x y z)))
theorem e14410 [Identities X] (x y z u : X) : (K x (T (T (y*z) y) u)) = (K x (T (z*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e63 (y*z) u y))) (e11032 x y z u))
theorem e14411 [Identities X] [FlexibleAll X] (x y : X) : (T ((T x y)*y) x) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e1650 x y)))) (e12465 x (x*y)))
theorem e14412 [Identities X] (x y z u : X) : (K x (T (T (T y z) z) u)) = (K x (T y u)) :=
  (Eq.symm (e12526 (K x (T y u)) (K (x*(K u x)) y) (K x (T (T (T y z) z) u)) (Eq.symm (e2969 x u y)) (e13818 x u y z)))
theorem e14413 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (T (y*z) y) u)) = (K x (T ((T y z)*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (T j y) u))) (e14411 y z))) (e14412 x ((T y z)*z) y u))
theorem e14414 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((T y z)*z) u)) = (K x (T (z*y) u)) :=
  (Eq.symm (e12526 (K x (T (z*y) u)) (K x (T (T (y*z) y) u)) (K x (T ((T y z)*z) u)) (Eq.symm (e14410 x y z u)) (e14413 x y z u)))
theorem e14415 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((y*z)*u) (K y z))) = (K x ((T u (z*y))*(y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14409 u y z))) (e14414 x u (y*z) (K y z))))
theorem e14416 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (z*u))*(u*z))) = (K x ((u*z)*y)) :=
  (e12526 (K x ((T y (z*u))*(u*z))) (K x (T ((u*z)*y) (K u z))) (K x ((u*z)*y)) (Eq.symm (e14415 x u z y)) (e11087 x ((u*z)*y) u z))
theorem e14417 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y z)*(u*(s z u)))) = (K x ((u*(s z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((T y j)*(u*(s z u))))) (e17 z u))) (e14416 x y (s z u) u))
theorem e14418 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (b z u))*(s u z))) = (K x ((u*(s (b z u) u))*y)) :=
  (e12526 (K x ((T y (b z u))*(s u z))) (K x ((T y (b z u))*(u*(s (b z u) u)))) (K x ((u*(s (b z u) u))*y)) (Eq.symm (e13723 x (T y (b z u)) u z)) (e14417 x y (b z u) u))
theorem e14419 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (b z u))*(s u z))) = (K x ((s u z)*y)) :=
  (Eq.symm (e12439 (K x ((s u z)*y)) (K x ((u*(s (b z u) u))*y)) (K x ((T y (b z u))*(s u z))) (Eq.symm (e14406 x u z y)) (e14418 x y z u)))
theorem e14420 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (b z u))*(u*(b z (1:X))))) = (K x ((u*(b z (1:X)))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(u*(b z (1:X)))))) (e14155 y z u))) (e14416 x y (b z (1:X)) u))
theorem e14421 (x y z : X) : (b x (L y (b x (1:X)) x)) = z → ((b x (1:X))*y) = z :=
  fun h1 => (e12442 x ((b x (1:X))*y) z (Eq.trans (congrArg (fun j : X => (b x j)) (e246 x y)) h1))
theorem e14422 [Identities X] (x y : X) : ((b x (1:X))*(x*(s y x))) = (s (L y (b x (1:X)) x) x) :=
  (e14421 x (x*(s y x)) (s (L y (b x (1:X)) x) x) (e4153 x y (b x (1:X)) x))
theorem e14423 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*((b z (1:X))*(z*u)))) = (K x (y*(L u z (b z (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2066 z u))) (e13817 x y z (z*u))))
theorem e14424 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(L (s z u) u (b u (1:X))))) = (K x (y*(s (L z (b u (1:X)) u) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e14422 u z))) (e14423 x y u (s z u))))
theorem e14425 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s (L z (b u (1:X)) u) u))) = (K x (y*(z*(b u (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e12697 z u))) (e14424 x y z u)))
theorem e14426 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(L (s z u) u (b u (1:X))))) = (K x (y*(z*(b u (1:X))))) :=
  (e12526 (K x (y*(L (s z u) u (b u (1:X))))) (K x (y*(s (L z (b u (1:X)) u) u))) (K x (y*(z*(b u (1:X))))) (e14424 x y z u) (e14425 x y z u))
theorem e14427 [Identities X] (x y z u : X) : (T (x*(K y z)) (K x u)) = (x*(K y z)) :=
  (Eq.trans (e2579 x (K y z) u) (congrArg (fun j : X => (x*j)) (e13992 y z x u)))
theorem e14428 (x y z : X) : ((x*(b x (1:X)))*y) = z → y = z :=
  fun h1 => (e4773 y z (Eq.trans (congrArg (fun j : X => (j*y)) (Eq.symm (e3 x (1:X)))) h1))
theorem e14429 [Identities X] (x y : X) : ((b x (1:X))*((T x (b x (1:X)))*y)) = (L y x (b x (1:X))) :=
  (Eq.symm (e14428 x (L y x (b x (1:X))) ((b x (1:X))*((T x (b x (1:X)))*y)) (e6363 x (b x (1:X)) y)))
theorem e14430 [Identities X] (x y z : X) : ((b x (1:X))*(((T x (b x (1:X)))*y)*(K x z))) = ((L y x (b x (1:X)))*(K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x z))) (e14429 x y))) (e2857 x ((T x (b x (1:X)))*y) z)))
theorem e14431 [Identities X] (x y z : X) : ((b x (1:X))*((T x (b x (1:X)))*(y*(K x z)))) = ((L y x (b x (1:X)))*(K x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e7902 x (b x (1:X)) y z))) (e14430 x y z))
theorem e14432 [Identities X] (x y z : X) : ((b x (1:X))*((T x (b x (1:X)))*y)) = z → (L y x (b x (1:X))) = z :=
  fun h1 => (e14428 x (L y x (b x (1:X))) z (Eq.trans (e6363 x (b x (1:X)) y) h1))
theorem e14433 [Identities X] (x y z u : X) : ((L x y (b y (1:X)))*(K y z)) = u → (L (x*(K y z)) y (b y (1:X))) = u :=
  fun h1 => (e14432 y (x*(K y z)) u (Eq.trans (e14431 y x z) h1))
theorem e14434 [Identities X] [FlexibleAll X] (x y z : X) : (L (T x y) z x) = (T x y) :=
  (Eq.trans (e41 x y z x) (congrArg (fun j : X => (T j y)) (e12457 x z)))
theorem e14435 (x y z : X) : (L (T x y) y x) = z → (T x (x*y)) = z :=
  fun h1 => (e12505 (x*y) x z (Eq.trans (e151 x y x) h1))
theorem e14436 [Identities X] [FlexibleAll X] (x y z : X) : (T x y) = z → (T x (x*y)) = z :=
  fun h1 => (e14435 x y z (Eq.trans (e14434 x y y) h1))
theorem e14437 [Identities X] [FlexibleAll X] (x y z : X) : (T x (x*(K y z))) = (T x (K z y)) :=
  (e14436 x (K y z) (T x (K z y)) (e2623 x y z))
theorem e14438 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (K y z)) (K (x*(K z y)) u)) = (T x (T (x*(K z y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K (x*(K z y)) u))) (e14437 x z y))) (e2581 x (x*(K z y)) u))
theorem e14439 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(s z (K x y))) = (T z (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T z j)) (e2399 x y))) (e13233 z (K x y))))
theorem e14440 [Identities X] (x y z u : X) : (T ((K x y)*z) (K z u)) = ((K x y)*z) :=
  (Eq.trans (e2686 (K x y) z u) (congrArg (fun j : X => (j*z)) (e13992 x y z u)))
theorem e14441 [Identities X] (x y z u : X) : (T (T x (K y z)) (K (s x (K y z)) u)) = ((K y z)*(s x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K (s x (K y z)) u))) (e10926 y z x))) (e14440 y z (s x (K y z)) u))
theorem e14442 [Identities X] (x y z u : X) : (T (T x (K y z)) (K (x*(K z y)) u)) = ((K y z)*(s x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (K y z)) (K j u))) (e2795 x y z))) (e14441 x y z u))
theorem e14443 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (K y z)) (K (x*(K z y)) u)) = (T x (K z y)) :=
  (Eq.symm (e12439 (T x (K z y)) ((K y z)*(s x (K y z))) (T (T x (K y z)) (K (x*(K z y)) u)) (Eq.symm (e14439 y z x)) (e14442 x y z u)))
theorem e14444 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (T (x*(K y z)) u)) = (T x (K y z)) :=
  (e12526 (T x (T (x*(K y z)) u)) (T (T x (K z y)) (K (x*(K y z)) u)) (T x (K y z)) (Eq.symm (e14438 x z y u)) (e14443 x z y u))
theorem e14445 [Identities X] (x y z : X) : ((T (T x y) (K z y))*z) = (x*(z*(K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (Eq.symm (e4747 x y z)))) (e2642 x y z))
theorem e14446 [Identities X] (x y z u w : X) : (K x ((T y (K z u))*w)) = (K x (y*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2577 y (K z u) w))) (e10951 x y z u (y*w)))
theorem e14447 [Identities X] (x y z u : X) : (K x (y*(z*(K y u)))) = (K x ((T y u)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14445 y u z))) (e14446 x (T y u) z u z))
theorem e14448 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) (b x (T y z))) = (K y z) :=
  (e117 (b x y) (K y z) (b x (T y z)) (e12933 x y z))
theorem e14449 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (y*(K ((K z u)*w) v5))) = (T x (y*(K w v5))) :=
  (Eq.symm (e12439 (T x (y*(K w v5))) (T x ((K w v5)*y)) (T x (y*(K ((K z u)*w) v5))) (Eq.symm (e10866 x w v5 y)) (e13879 x y z u w v5)))
theorem e14450 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(K ((K z u)*w) v5))) = (b (b v6 x) (b v6 (T x (y*(K w v5))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b v6 x) (b v6 j))) (e14449 x y z u w v5))) (e14448 v6 x (y*(K ((K z u)*w) v5)))))
theorem e14451 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(K ((K z u)*w) v5))) = (K x (y*(K w v5))) :=
  (Eq.symm (e12439 (K x (y*(K w v5))) (b (b (1:X) x) (b (1:X) (T x (y*(K w v5))))) (K x (y*(K ((K z u)*w) v5))) (Eq.symm (e14448 (1:X) x (y*(K w v5)))) (e14450 x y z u w v5 (1:X))))
theorem e14452 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(K ((K z u)*y) w))) = (K x (T y w)) :=
  (Eq.trans (e14451 x y z u y w) (congrArg (fun j : X => (K x j)) (Eq.symm (e2349 y w))))
theorem e14453 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s y (K z u))*(K (y*(K (K z u) (b (K z u) y))) w))) = (K x (T (s y (K z u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((s y (K z u))*(K j w)))) (Eq.symm (e3195 y (K z u))))) (e14452 x (s y (K z u)) z u w))
theorem e14454 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*(K (y*(K (K u z) (b (K u z) y))) w))) = (K x (T (s y (K u z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(K (y*(K (K u z) (b (K u z) y))) w)))) (e2795 y u z))) (e14453 x y u z w))
theorem e14455 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*(K (y*(K (K u z) ((K z u)*y))) w))) = (K x (T (s y (K u z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*(K z u))*(K (y*(K (K u z) j)) w)))) (e2524 u z y))) (e14454 x y z u w))
theorem e14456 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*(K (y*(K u (K z ((K z u)*y)))) w))) = (K x (T (s y (K u z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*(K z u))*(K (y*j) w)))) (e2589 u z ((K z u)*y)))) (e14455 x y z u w))
theorem e14457 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*(K y w))) = (K x (T (s y (K u z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*(K z u))*j))) (e14306 y u z ((K z u)*y) w))) (e14456 x y z u w))
theorem e14458 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((K z u)*(K y w)))) = (K x (T (s y (K u z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2463 y (K z u) w))) (e14457 x y z u w))
theorem e14459 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (s y (K z u)) w)) = (K x ((T y w)*(K u z))) :=
  (Eq.symm (e12526 (K x ((T y w)*(K u z))) (K x (y*((K u z)*(K y w)))) (K x (T (s y (K z u)) w)) (Eq.symm (e14447 x y (K u z) w)) (e14458 x y u z w)))
theorem e14460 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (y*(K z u)) w)) = (K x ((T y w)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j w))) (e2795 y u z))) (e14459 x y u z w))
theorem e14461 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(K x (T (y*(K z u)) w))) = (T x ((T y w)*(K z u))) :=
  (Eq.symm (Eq.trans (e2349 x ((T y w)*(K z u))) (congrArg (fun j : X => (x*j)) (Eq.symm (e14460 x y z u w)))))
theorem e14462 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (T (y*(K z u)) w)) = (T x ((T y w)*(K z u))) :=
  (e12992 x (T (y*(K z u)) w) (T x ((T y w)*(K z u))) (e14461 x y z u w))
theorem e14463 [Identities X] (x : X) : ((T x (b x (1:X)))*(K (b x (1:X)) x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (1:X)) x))) (Eq.symm (e145 x (1:X))))) (e978 x))
theorem e14464 [Identities X] (x y z : X) : (L x (T y (b y (1:X))) z) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e14463 y))) (e8389 x (T y (b y (1:X))) y z)))
theorem e14465 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b y (K x z))) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13812 y x z))) (e2651 x (b y (1:X)) z))
theorem e14466 (x y z : X) : (L x (T y (b y z)) (b y z)) = (b z ((b y z)*((b (b y z) z)*x))) :=
  (Eq.symm (Eq.trans (e1253 z (b y z) x) (congrArg (fun j : X => (L x j (b y z))) (Eq.symm (e145 y z)))))
theorem e14467 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x y) ((b x (K x y))*z)) = ((b x (1:X))*z) :=
  (e117 (K x y) ((b x (1:X))*z) ((b x (K x y))*z) (e12969 x y z))
theorem e14468 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y (b y (K y z))) (b y (K y z))) = ((b y (1:X))*((b (b y (K y z)) (K y z))*x)) :=
  (e12526 (L x (T y (b y (K y z))) (b y (K y z))) (b (K y z) ((b y (K y z))*((b (b y (K y z)) (K y z))*x))) ((b y (1:X))*((b (b y (K y z)) (K y z))*x)) (e14466 x y (K y z)) (e14467 y z ((b (b y (K y z)) (K y z))*x)))
theorem e14469 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*((b (b x (K x y)) (K x y))*z)) = (L z (T x (b x (1:X))) (b x (K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L z j (b x (K x y)))) (e14465 x x y))) (e14468 z x y)))
theorem e14470 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*((T x (b x (K x y)))*z)) = (L z (T x (b x (1:X))) (b x (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*z))) (Eq.symm (e145 x (K x y))))) (e14469 x y z))
theorem e14471 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y (b y (1:X))) (b y (K y z))) = ((b y (1:X))*((T y (b y (1:X)))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (1:X))*(j*x))) (e14465 y y z))) (e14470 y z x)))
theorem e14472 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y (b y (1:X))) (b y (K y z))) = (L x y (b y (1:X))) :=
  (Eq.symm (e12439 (L x y (b y (1:X))) ((b y (1:X))*((T y (b y (1:X)))*x)) (L x (T y (b y (1:X))) (b y (K y z))) (Eq.symm (e14429 y x)) (e14471 x y z)))
theorem e14473 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b y (K y z))) = (L x y (b y (1:X))) :=
  (e12526 (L x y (b y (K y z))) (L x (T y (b y (1:X))) (b y (K y z))) (L x y (b y (1:X))) (Eq.symm (e14464 x y (b y (K y z)))) (e14472 x y z))
theorem e14474 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y z)*(T (z*y) x)) = (z*(y*x)) :=
  (e12802 (z*(y*x)) (T (z*y) x) (L x y z) (Eq.symm (e13961 x y z)))
theorem e14475 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b y z))*(T ((s z y)*y) x)) = ((s z y)*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T ((s z y)*y) x))) (e12552 x y z))) (e14474 x y (s z y)))
theorem e14476 [Identities X] (x y z : X) : (L x (b y (z*y)) y) = (L x z y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j y)) (e15 z y))) (e7228 x (z*y) y)))
theorem e14477 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (z*u) u)) = (K x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14476 y u z))) (e13554 x y u (z*u))))
theorem e14478 [Identities X] (x y z u : X) : (b ((T x y)*z) ((K x y)*(x*(z*u)))) = (L (L u z x) (x*z) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K x y)*(x*(z*u))))) (e2577 x y z))) (e1800 (K x y) x z u))
theorem e14479 [Identities X] (x y z u : X) : (L (L x y z) (z*y) (K z u)) = (b ((T z u)*y) ((T z u)*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T z u)*y) j)) (e2577 z u (y*x)))) (e14478 z u y x)))
theorem e14480 [Identities X] (x y z u : X) : (L (L x y z) (z*y) (K z u)) = (L x y (T z u)) :=
  (Eq.symm (e12439 (L x y (T z u)) (b ((T z u)*y) ((T z u)*(y*x))) (L (L x y z) (z*y) (K z u)) (e30 x y (T z u)) (e14479 x y z u)))
theorem e14481 [Identities X] (x y z u w : X) : (K x (L y z (T u w))) = (K x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14480 y z u w))) (e13460 x (L y z u) (u*z) u w))
theorem e14482 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K y z))*(z*y)) = (x*(T (z*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(z*y))) (e12585 z y))) (e2445 x (z*y) z))
theorem e14483 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K y z))*(z*y)) = (x*(y*z)) :=
  (Eq.trans (e14482 x y z) (congrArg (fun j : X => (x*j)) (e12464 z y)))
theorem e14484 [Identities X] [FlexibleAll X] (x y : X) : ((s (K x y) x)*(y*x)) = ((s (1:X) x)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (e12161 x y))) (e14483 (s (1:X) x) x y))
theorem e14485 [Identities X] [FlexibleAll X] (x y : X) : ((s (K x y) x)*(y*x)) = (L y x (b x (1:X))) :=
  (Eq.symm (e12439 (L y x (b x (1:X))) ((s (1:X) x)*(x*y)) ((s (K x y) x)*(y*x)) (Eq.symm (e2066 x y)) (e14484 x y)))
theorem e14486 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) y (K z u)) = (a z y (K x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a z y j)) (e12487 u x))) (e9066 z y u (b x (1:X)))))
theorem e14487 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (L y z (b u (1:X))))*(a x z (K u y))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (L y z (b u (1:X))))*j)) (e14486 u z x y))) (e7215 x y z (b u (1:X))))
theorem e14488 [Identities X] (x y z : X) : (K x (L y z (b x (1:X)))) = (K x y) :=
  (Eq.symm (e12526 (K x y) (L (K x y) (z*y) (b x (1:X))) (K x (L y z (b x (1:X)))) (Eq.symm (e2858 x y (z*y))) (e2490 x y z (b x (1:X)))))
theorem e14489 [Identities X] (x y z u : X) : ((K x y)*(a x z (K u y))) = (K x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e9066 u z y x))) (e12633 x y u z))
theorem e14490 [Identities X] (x y z u w : X) : ((K x (L y z (b u (1:X))))*(a x w (K u y))) = (K x (L (L y z (b u (1:X))) w u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (L y z (b u (1:X))))*(a x w j))) (e14488 u y z))) (e14489 x (L y z (b u (1:X))) w u))
theorem e14491 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (L y z (b u (1:X))) z u)) = (K x y) :=
  (Eq.symm (e12526 (K x y) ((K x (L y z (b u (1:X))))*(a x z (K u y))) (K x (L (L y z (b u (1:X))) z u)) (Eq.symm (e14487 x y z u)) (e14490 x y z u z)))
theorem e14492 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(y*(K z (L u y (b x (1:X)))))) = ((x*y)*(K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e14491 z u y x))) (e12559 x y z (L u y (b x (1:X))))))
theorem e14493 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) x)*((y*x)*(K z (L u (y*x) (b (s (K x y) x) (1:X)))))) = ((L y x (b x (1:X)))*(K z u)) :=
  (Eq.trans (e14492 (s (K x y) x) (y*x) z u) (congrArg (fun j : X => (j*(K z u))) (e14485 x y)))
theorem e14494 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) x)*((y*x)*(K z (L u (y*x) (x*(K y x)))))) = ((L y x (b x (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) x)*((y*x)*(K z (L u (y*x) j))))) (e12158 x y x))) (e14493 x y z u))
theorem e14495 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) x)*((y*x)*(K z (L u (y*x) (T x (b y x)))))) = ((L y x (b x (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) x)*((y*x)*(K z (L u (y*x) j))))) (Eq.symm (e12561 x y)))) (e14494 x y z u))
theorem e14496 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) x)*((y*x)*(K z (L u (y*x) x)))) = ((L y x (b x (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) x)*((y*x)*j))) (e14481 z u (y*x) x (b y x)))) (e14495 x y z u))
theorem e14497 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) x)*((y*x)*(K z (L u y x)))) = ((L y x (b x (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) x)*((y*x)*j))) (e14477 z u y x))) (e14496 x y z u))
theorem e14498 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) x)*(x*((T y x)*(K z u)))) = ((L y x (b x (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) x)*j)) (e13885 y x z u))) (e14497 x y z u))
theorem e14499 [Identities X] [FlexibleAll X] (x y z u : X) : ((L ((T x y)*(K z u)) y (b y (K y x)))*(T ((s (K y x) y)*y) ((T x y)*(K z u)))) = ((L x y (b y (1:X)))*(K z u)) :=
  (e12526 ((L ((T x y)*(K z u)) y (b y (K y x)))*(T ((s (K y x) y)*y) ((T x y)*(K z u)))) ((s (K y x) y)*(y*((T x y)*(K z u)))) ((L x y (b y (1:X)))*(K z u)) (e14475 ((T x y)*(K z u)) y (K y x)) (e14498 y x z u))
theorem e14500 [Identities X] [FlexibleAll X] (x y z u : X) : ((L ((T x y)*(K z u)) y (b y (1:X)))*(T ((s (K y x) y)*y) ((T x y)*(K z u)))) = ((L x y (b y (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T ((s (K y x) y)*y) ((T x y)*(K z u))))) (e14473 ((T x y)*(K z u)) y x))) (e14499 x y z u))
theorem e14501 [Identities X] [FlexibleAll X] (x y z u : X) : ((L ((T x y)*(K z u)) y (b y (1:X)))*(T (K y x) ((T x y)*(K z u)))) = ((L x y (b y (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L ((T x y)*(K z u)) y (b y (1:X)))*(T j ((T x y)*(K z u))))) (e17 (K y x) y))) (e14500 x y z u))
theorem e14502 [Identities X] [FlexibleAll X] (x y z u : X) : ((L ((T x y)*(K z u)) y (b y (1:X)))*(T (K y x) (T (x*(K z u)) y))) = ((L x y (b y (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L ((T x y)*(K z u)) y (b y (1:X)))*j)) (Eq.symm (e14462 (K y x) x z u y)))) (e14501 x y z u))
theorem e14503 [Identities X] [FlexibleAll X] (x y z u : X) : ((L ((T x y)*(K z u)) y (b y (1:X)))*(K y (T x (T (x*(K z u)) y)))) = ((L x y (b y (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L ((T x y)*(K z u)) y (b y (1:X)))*j)) (Eq.symm (e2558 y x (T (x*(K z u)) y))))) (e14502 x y z u))
theorem e14504 [Identities X] [FlexibleAll X] (x y z u : X) : ((L ((T x y)*(K z u)) y (b y (1:X)))*(K y (T x (K z u)))) = ((L x y (b y (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L ((T x y)*(K z u)) y (b y (1:X)))*(K y j))) (e14444 x z u y))) (e14503 x y z u))
theorem e14505 [Identities X] [FlexibleAll X] (x y z u : X) : ((L ((T x y)*(K z u)) y (b y (1:X)))*(K y x)) = ((L x y (b y (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L ((T x y)*(K z u)) y (b y (1:X)))*j)) (e11087 y x z u))) (e14504 x y z u))
theorem e14506 [Identities X] [FlexibleAll X] (x y z u : X) : (L (((T x y)*(K z u))*(K y x)) y (b y (1:X))) = ((L x y (b y (1:X)))*(K z u)) :=
  (e14433 ((T x y)*(K z u)) y x ((L x y (b y (1:X)))*(K z u)) (e14505 x y z u))
theorem e14507 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((T x y)*((K z u)*(K y x))) y (b y (1:X))) = ((L x y (b y (1:X)))*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (b y (1:X)))) (e14104 (T x y) z u y x))) (e14506 x y z u))
theorem e14508 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (x*(K y z)) (K x u)) u (b u (1:X))) = ((L x u (b u (1:X)))*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u (b u (1:X)))) (e13228 x u (K y z)))) (e14507 x u y z))
theorem e14509 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(K y z)) u (b u (1:X))) = ((L x u (b u (1:X)))*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u (b u (1:X)))) (e14427 x y z u))) (e14508 x y z u))
theorem e14510 [Identities X] [FlexibleAll X] (x y z u : X) : (T (L (x*(K y z)) u (b u (1:X))) (K y z)) = ((K y z)*(L x u (b u (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y z))) (Eq.symm (e14509 x y z u)))) (e3617 (L x u (b u (1:X))) y z))
theorem e14511 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (x*(K y z)) (K y z)) u (b u (1:X))) = ((K y z)*(L x u (b u (1:X)))) :=
  (e12526 (L (T (x*(K y z)) (K y z)) u (b u (1:X))) (T (L (x*(K y z)) u (b u (1:X))) (K y z)) ((K y z)*(L x u (b u (1:X)))) (e41 (x*(K y z)) (K y z) u (b u (1:X))) (e14510 x y z u))
theorem e14512 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) u (b u (1:X))) = ((K x y)*(L z u (b u (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u (b u (1:X)))) (e3617 z x y))) (e14511 z x y u))
theorem e14513 [Identities X] [FlexibleAll X] (x y z u : X) : (s (L x y (b y (1:X))) (L ((K z u)*x) y (b y (1:X)))) = (K u z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L x y (b y (1:X))) j)) (Eq.symm (e14512 z u x y)))) (e2831 (L x y (b y (1:X))) z u))
theorem e14514 [Identities X] (x y z u : X) : ((b x y)*(K y (T z x))) = u → ((K y z)*(b x y)) = u :=
  fun h1 => (e13338 (b x y) y z u (Eq.trans (congrArg (fun j : X => ((b x y)*j)) (e3368 y z x)) h1))
theorem e14515 [Identities X] [FlexibleAll X] (x y z : X) : (b x (T y (T z x))) = ((K y z)*(b x y)) :=
  (Eq.symm (e14514 x y z (b x (T y (T z x))) (e12933 x y (T z x))))
theorem e14516 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((T y z)*z)) = (K x (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12921 y z))) (e11098 x y z))
theorem e14517 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((L (b y z) u w)*y)) = (K x (y*(L (s z y) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*y))) (e331 z y u w))) (e14516 x (L (s z y) u w) y))
theorem e14518 [Identities X] (x y z u w : X) : ((T x y)*(L (b (T x y) (T z y)) u w)) = (T (x*(L (b x z) u w)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(L (b x j) u w)) y)) (e65 y z))) (e1263 x y (T z y) u w)))
theorem e14519 [Identities X] (x y z u : X) : ((K x (T y z))*(T z u)) = ((T z u)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T z u))) (e11255 x y z u))) (e2595 x y (T z u)))
theorem e14520 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y (z*(K u w)))) = (K x ((K u w)*(b y z))) :=
  (Eq.symm (e12439 (K x ((K u w)*(b y z))) (K x ((b y z)*(K u w))) (K x (b y (z*(K u w)))) (e13446 x u w (b y z)) (e13477 x y z u w)))
theorem e14521 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(b u (w*y)))) = (K x (b u (w*(T y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b u j))) (e2442 w y z))) (e14520 x u (w*y) y z)))
theorem e14522 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (z*(T u (K w v5))))) = (K x (b y (z*u))) :=
  (Eq.symm (e13825 x u w v5 (b y (z*u)) (K x (b y (z*(T u (K w v5))))) (e14521 x u (K w v5) y z)))
theorem e14523 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (z*((K u w)*v5)))) = (K x (b y (z*(v5*(K u w))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (z*j)))) (e12464 (K u w) v5))) (e14522 x y z ((K u w)*v5) u w)))
theorem e14524 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (z*((K u w)*v5)))) = (K x ((K u w)*(b y (z*v5)))) :=
  (e12526 (K x (b y (z*((K u w)*v5)))) (K x (b y (z*(v5*(K u w))))) (K x ((K u w)*(b y (z*v5)))) (e14523 x y z u w v5) (e13591 x y z v5 u w))
theorem e14525 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(b (u*(w*((K y z)*v5))) ((u*w)*v5)))) = (K x (a u w ((K y z)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e267 u w ((K y z)*v5))))) (e14524 x (u*(w*((K y z)*v5))) (u*w) y z v5)))
theorem e14526 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (a y z u)) = w → (a x z (K u y)) = w :=
  fun h1 => (e13295 y z x u w (Eq.trans (e12601 y z x u) h1))
theorem e14527 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y z)*(b (u*(w*((K y z)*v5))) ((u*w)*v5)))) = v6 → (a x w (K ((K y z)*v5) u)) = v6 :=
  fun h1 => (e14526 x u w ((K y z)*v5) v6 (Eq.trans (Eq.symm (e14525 x y z u w v5)) h1))
theorem e14528 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((K y z)*u) w)) = (K x ((b u w)*(K z y))) :=
  (Eq.symm (e12439 (K x ((b u w)*(K z y))) (K x ((K z y)*(b u w))) (K x (b ((K y z)*u) w)) (Eq.symm (e13446 x z y (b u w))) (e14223 x y z u w)))
theorem e14529 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b ((K y z)*u) w)) = v5 → (K x ((K z y)*(b u w))) = v5 :=
  fun h1 => (e13843 x (b u w) z y v5 (Eq.trans (Eq.symm (e14528 x y z u w)) h1))
theorem e14530 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (y*(K z u)) w)) = v5 → (K x ((K u z)*(b y w))) = v5 :=
  fun h1 => (e14529 x z u y w v5 (Eq.trans (e13386 x z u y w) h1))
theorem e14531 [Identities X] (x y z u : X) : ((x*y)*(a x (y*(K z u)) (K u z))) = ((x*(y*(K z u)))*(K u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(a x (y*(K z u)) (K u z)))) (e2474 y z u))) (e4587 x (y*(K z u)) (K u z)))
theorem e14532 [Identities X] (x y z : X) : (b (x*(T (b x y) z)) y) = (K z (b (b y x) (1:X))) :=
  (Eq.symm (e12467 (b (x*(T (b x y) z)) y) (K z (b x y)) (K z (b (b y x) (1:X))) (e2725 x y z) (e2484 z y x)))
theorem e14533 [Identities X] (x y z u : X) : (b (x*(T y z)) (x*y)) = u → (K z y) = u :=
  fun h1 => (Eq.symm (e12498 (x*(T y z)) (K z y) u (Eq.trans (congrArg (fun j : X => (b (x*(T y z)) j)) (e5592 x y z)) h1)))
theorem e14534 [Identities X] (x y z u : X) : (b (x*(T (b x y) z)) y) = u → (K z (b x y)) = u :=
  fun h1 => (e14533 x (b x y) z u (Eq.trans (congrArg (fun j : X => (b (x*(T (b x y) z)) j)) (e3 x y)) h1))
theorem e14535 [Identities X] (x y z u : X) : (K x (b (b y z) (1:X))) = u → (K x (b z y)) = u :=
  fun h1 => (e14534 z y x u (Eq.trans (e14532 z y x) h1))
theorem e14536 [Identities X] (x y : X) : (s (T x (b y x)) y) = (s (x*(s x y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e10174 x y))) (e10164 x y))
theorem e14537 [Identities X] (x y z : X) : (s (T x (K y (b (b x z) (1:X)))) (z*(T (b z x) y))) = (s (x*(s x (z*(T (b z x) y)))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x j) (z*(T (b z x) y)))) (e14532 z x y))) (e14536 x (z*(T (b z x) y))))
theorem e14538 [Identities X] (x y z : X) : (s (T x (K y (b x z))) (z*(T (b z x) y))) = (s (x*(s x (z*(T (b z x) y)))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (z*(T (b z x) y)))) (e3358 x y (b x z)))) (e14537 x y z))
theorem e14539 [Identities X] (x y z : X) : (s (T x (K y z)) (z*(T (b z x) y))) = (s (x*(s x (z*(T (b z x) y)))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (z*(T (b z x) y)))) (e7845 x y z))) (e14538 x y z))
theorem e14540 [Identities X] (x y z : X) : (s (T x (K y z)) (z*(T (b z x) y))) = (s (x*(K y (b (s z x) (1:X)))) x) :=
  (Eq.trans (e14539 x y z) (congrArg (fun j : X => (s (x*j) x)) (e2832 x z y)))
theorem e14541 [Identities X] (x y z : X) : (s (T x (K y z)) (z*(T (b z x) y))) = (K y (T (b (s z x) (1:X)) x)) :=
  (Eq.symm (e12439 (K y (T (b (s z x) (1:X)) x)) (s (x*(K y (b (s z x) (1:X)))) x) (s (T x (K y z)) (z*(T (b z x) y))) (Eq.symm (e3952 x y (b (s z x) (1:X)))) (e14540 x y z)))
theorem e14542 [Identities X] (x y z : X) : (s (T x (K y z)) (z*(T (b z x) y))) = (K y (b (b x z) (1:X))) :=
  (Eq.symm (e12439 (K y (b (b x z) (1:X))) (K y (T (b (s z x) (1:X)) x)) (s (T x (K y z)) (z*(T (b z x) y))) (Eq.symm (e2991 y z x)) (e14541 x y z)))
theorem e14543 [Identities X] (x y z u w : X) : (s x (a y z (K u w))) = (x*(a w z (K u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e9066 y z u w)))) (e4622 x w z y u))
theorem e14544 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a y z (K u w))) = ((a w z (K u y))*x) :=
  (e12439 (s x (a y z (K u w))) (x*(a w z (K u y))) ((a w z (K u y))*x) (e14543 x y z u w) (e13394 w z u y x))
theorem e14545 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x y (K z u))*w)*(a u y (K z x))) = w :=
  (e12802 w (a u y (K z x)) ((a x y (K z u))*w) (e14544 w u y z x))
theorem e14546 [Identities X] (x y z u w : X) : (b (a x y (K z u)) w) = ((a u y (K z x))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (Eq.symm (e9066 x y z u)))) (e8539 u y x z w))
theorem e14547 [FlexibleAll X] (x y z u : X) : (T (x*(y*z)) (x*y)) = u → ((L z y x)*(x*y)) = u :=
  fun h1 => (e12581 (x*y) (L z y x) u (Eq.trans (congrArg (fun j : X => (T j (x*y))) (e37 x y z)) h1))
theorem e14548 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((L x (a y z (K u w)) v5)*(v5*(a y z (K u w)))) = (T (v5*((a y z (K u w))*x)) v5) :=
  (e14547 v5 (a y z (K u w)) x (T (v5*((a y z (K u w))*x)) v5) (e13410 (v5*((a y z (K u w))*x)) v5 y z u w))
theorem e14549 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((L x (a y z (K u w)) v5)*(v5*(a y z (K u w)))) = (((a y z (K u w))*x)*v5) :=
  (Eq.symm (e12439 (((a y z (K u w))*x)*v5) (T (v5*((a y z (K u w))*x)) v5) ((L x (a y z (K u w)) v5)*(v5*(a y z (K u w)))) (Eq.symm (e12464 v5 ((a y z (K u w))*x))) (e14548 x y z u w v5)))
theorem e14550 [Identities X] (x y z u w v5 : X) : (b x ((L y (a z u (K w v5)) x)*(x*(a z u (K w v5))))) = (b (a v5 u (K w z)) (T y (x*(a z u (K w v5))))) :=
  (e12439 (b x ((L y (a z u (K w v5)) x)*(x*(a z u (K w v5))))) ((a z u (K w v5))*(T y (x*(a z u (K w v5))))) (b (a v5 u (K w z)) (T y (x*(a z u (K w v5))))) (e2649 x y (a z u (K w v5))) (e14546 v5 u w z (T y (x*(a z u (K w v5))))))
theorem e14551 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a x y (K z u)) (T w (v5*(a u y (K z x))))) = (b v5 (((a u y (K z x))*w)*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b v5 j)) (e14549 w u y z x v5))) (e14550 v5 w u y z x)))
theorem e14552 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a x y (K z u)) (T w (v5*(a u y (K z x))))) = (T ((a u y (K z x))*w) v5) :=
  (Eq.symm (e12439 (T ((a u y (K z x))*w) v5) (b v5 (((a u y (K z x))*w)*v5)) (b (a x y (K z u)) (T w (v5*(a u y (K z x))))) (e13 ((a u y (K z x))*w) v5) (e14551 x y z u w v5)))
theorem e14553 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((a x y (K z u))*w) v5) = (b (a u y (K z x)) (T w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a u y (K z x)) j)) (e13410 w v5 x y z u))) (e14552 u y z x w v5)))
theorem e14554 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((a x y (K z u))*w) v5) = ((a x y (K z u))*(T w v5)) :=
  (Eq.symm (e12439 ((a x y (K z u))*(T w v5)) (b (a u y (K z x)) (T w v5)) (T ((a x y (K z u))*w) v5) (Eq.symm (e14546 u y z x (T w v5))) (e14553 x y z u w v5)))
theorem e14555 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (x*(a y z (K u w))) v5) = ((a y z (K u w))*(T x v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j v5)) (e13394 y z u w x))) (e14554 y z u w x v5))
theorem e14556 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (s (T x (K y z)) ((z*(a u w (K v5 v6)))*(T (b (z*(a u w (K v5 v6))) x) y))) = (K y (b (b x (z*(a u w (K v5 v6)))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x j) ((z*(a u w (K v5 v6)))*(T (b (z*(a u w (K v5 v6))) x) y)))) (e13412 y z u w v5 v6))) (e14542 x y (z*(a u w (K v5 v6)))))
theorem e14557 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (s (T x (K y z)) (z*((a u w (K v5 v6))*(T (b (a u w (K v5 v6)) (b z x)) y)))) = (K y (b (b x (z*(a u w (K v5 v6)))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (K y z)) j)) (e357 z (a u w (K v5 v6)) x y))) (e14556 x y z u w v5 v6))
theorem e14558 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (s (T x (K y z)) (z*((a u w (K v5 v6))*(T ((a v6 w (K v5 u))*(b z x)) y)))) = (K y (b (b x (z*(a u w (K v5 v6)))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (K y z)) (z*((a u w (K v5 v6))*(T j y))))) (e14546 u w v5 v6 (b z x)))) (e14557 x y z u w v5 v6))
theorem e14559 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (s (T x (K y z)) (z*(T (((a u w (K v5 v6))*(b z x))*(a v6 w (K v5 u))) y))) = (K y (b (b x (z*(a v6 w (K v5 u)))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (K y z)) (z*j))) (Eq.symm (e14555 ((a u w (K v5 v6))*(b z x)) v6 w v5 u y)))) (e14558 x y z v6 w v5 u))
theorem e14560 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (b (b y (z*(a u w (K v5 v6)))) (1:X))) = (s (T y (K x z)) (z*(T (b z y) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T y (K x z)) (z*(T j x)))) (e14545 v6 w v5 u (b z y)))) (e14559 y x z v6 w v5 u)))
theorem e14561 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (b (b y (z*(a u w (K v5 v6)))) (1:X))) = (K x (b (b y z) (1:X))) :=
  (Eq.symm (e12439 (K x (b (b y z) (1:X))) (s (T y (K x z)) (z*(T (b z y) x))) (K x (b (b y (z*(a u w (K v5 v6)))) (1:X))) (Eq.symm (e14542 y x z)) (e14560 x y z u w v5 v6)))
theorem e14562 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (b (b y ((a z u (K w v5))*v6)) (1:X))) = (K x (b (b y v6) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b y j) (1:X)))) (Eq.symm (e13394 z u w v5 v6)))) (e14561 x y v6 z u w v5))
theorem e14563 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (b ((a y z (K u w))*v5) v6)) = (K x (b (b v6 v5) (1:X))) :=
  (e14535 x v6 ((a y z (K u w))*v5) (K x (b (b v6 v5) (1:X))) (e14562 x v6 y z u w v5))
theorem e14564 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (b ((a y z (K u w))*v5) v6)) = (K x (b v5 v6)) :=
  (Eq.symm (e12439 (K x (b v5 v6)) (K x (b (b v6 v5) (1:X))) (K x (b ((a y z (K u w))*v5) v6)) (Eq.symm (e2484 x v6 v5)) (e14563 x y z u w v5 v6)))
theorem e14565 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (b (y*(a z u (K w v5))) v6)) = (K x (b y v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j v6))) (e13394 z u w v5 y))) (e14564 x z u w v5 y v6))
theorem e14566 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b ((y*(z*(K u w)))*(K w u)) v5)) = (K x (b (y*z) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j v5))) (e14531 y z u w))) (e14565 x (y*z) y (z*(K u w)) w u v5))
theorem e14567 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(b (u*(w*(K y z))) v5))) = (K x (b (u*w) v5)) :=
  (e14530 x (u*(w*(K y z))) z y v5 (K x (b (u*w) v5)) (e14566 x u w y z v5))
theorem e14568 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y (L z u w))*(b (v5*(w*(u*(K y z)))) v6))) = (K x (b (v5*(w*u)) v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K y (L z u w))*(b (v5*j) v6)))) (e12559 w u y z))) (e14567 x y (L z u w) v5 (w*u) v6))
theorem e14569 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y z)*(b (u*(w*(v5*(K y z)))) v6))) = (K x (b (u*(w*v5)) v6)) :=
  (e13589 x y z v5 w (b (u*(w*(v5*(K y z)))) v6) (K x (b (u*(w*v5)) v6)) (e14568 x y z v5 w u v6))
theorem e14570 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y (T z u))*(b (w*(v5*((K y z)*u))) v6))) = (K x (b (w*(v5*u)) v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K y (T z u))*(b (w*(v5*j)) v6)))) (e2557 u y z))) (e14569 x y (T z u) w v5 u v6))
theorem e14571 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y z)*(b (u*(w*((K y z)*v5))) v6))) = (K x (b (u*(w*v5)) v6)) :=
  (e14241 x y z v5 (b (u*(w*((K y z)*v5))) v6) (K x (b (u*(w*v5)) v6)) (e14570 x y z v5 u w v6))
theorem e14572 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (y*(z*u)) ((y*z)*u))) = (a x z (K ((K w v5)*u) y)) :=
  (Eq.symm (e14527 x w v5 y z u (K x (b (y*(z*u)) ((y*z)*u))) (e14571 x w v5 y z u ((y*z)*u))))
theorem e14573 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K ((K z u)*w) v5)) = (K x (a v5 y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e267 v5 y w)))) (e14572 x v5 y w z u)))
theorem e14574 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K ((K z u)*w) v5)) = (a x y (K w v5)) :=
  (Eq.symm (e12439 (a x y (K w v5)) (K x (a v5 y w)) (a x y (K ((K z u)*w) v5)) (e13311 x y w v5) (e14573 x y z u w v5)))
theorem e14575 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (z*(K u w)) v5)) = (a x y (K z v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K j v5))) (e13824 z u w))) (e14574 x y (s (z*u) z) w z v5))
theorem e14576 [Identities X] (x y z u w : X) : (K ((K x (K y z))*u) w) = (K u w) :=
  (e13597 u x (K y z) w (K u w) (e14306 u x y z w))
theorem e14577 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b ((K x y)*z) u) w) = (K (b (z*(K x y)) u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e12909 z (K x y) u))) (e14576 z x y (b (z*(K x y)) u) w))
theorem e14578 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (b y z)) (L u (b y z) y)) = (K (b (y*x) z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (y*x) j) u)) (e3 y z))) (e13937 y x (b y z) u)))
theorem e14579 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(b z u)) (L w (b z u) z)) = (K (b (z*(K y x)) u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (L w (b z u) z))) (e2524 y x (b z u)))) (e14578 (K y x) z u w))
theorem e14580 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y (L (T z u) u w))*(b v5 (v6*((u*(K z y))*w))))) = (K x (b v5 (v6*(u*w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b v5 (v6*j)))) (e13666 y z u w))) (e14524 x v5 v6 y (L (T z u) u w) ((u*(K z y))*w))))
theorem e14581 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y (T z u))*(b w (v5*((u*(K z y))*v6))))) = (K x (b w (v5*(u*v6)))) :=
  (e13589 x y (T z u) u v6 (b w (v5*((u*(K z y))*v6))) (K x (b w (v5*(u*v6)))) (e14580 x y z u v6 w v5))
theorem e14582 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y z)*(b u (w*((v5*(K z y))*v6))))) = (K x (b u (w*(v5*v6)))) :=
  (e14241 x y z v5 (b u (w*((v5*(K z y))*v6))) (K x (b u (w*(v5*v6)))) (e14581 x y z v5 u w v6))
theorem e14583 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (y*(z*(K u w))) v5)) = (K x ((K w u)*(b (y*z) v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K w u)*(b (y*j) v5)))) (e2474 z u w))) (e14567 x w u y (z*(K u w)) v5)))
theorem e14584 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(b (u*w) (u*((w*(K z y))*v5))))) = (K x (L v5 (w*(K z y)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e30 v5 (w*(K z y)) u)))) (e14583 x u w z y (u*((w*(K z y))*v5)))))
theorem e14585 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y (z*(K u w)) v5)) = (K x (b (v5*z) (v5*(z*y)))) :=
  (Eq.symm (e12526 (K x (b (v5*z) (v5*(z*y)))) (K x ((K w u)*(b (v5*z) (v5*((z*(K u w))*y))))) (K x (L y (z*(K u w)) v5)) (Eq.symm (e14582 x w u (v5*z) v5 z y)) (e14584 x w u v5 z y)))
theorem e14586 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y (z*(K u w)) v5)) = (K x (L y z v5)) :=
  (Eq.trans (e14585 x y z u w v5) (congrArg (fun j : X => (K x j)) (Eq.symm (e30 y z v5))))
theorem e14587 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(K y z)) (L u x w)) = (K (x*(K y z)) u) :=
  (Eq.symm (e12526 (K (x*(K y z)) u) (K (x*(K y z)) (L u (x*(K y z)) w)) (K (x*(K y z)) (L u x w)) (Eq.symm (e3020 (x*(K y z)) u w)) (e14586 (x*(K y z)) u x y z w)))
theorem e14588 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*z) (L u z w)) = (K (z*(K x y)) u) :=
  (e13597 z x y (L u z w) (K (z*(K x y)) u) (e14587 z x y u w))
theorem e14589 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (x*(K y z)) u) w) = (K ((b x u)*(K z y)) w) :=
  (e12526 (K (b (x*(K y z)) u) w) (K ((K z y)*(b x u)) (L w (b x u) x)) (K ((b x u)*(K z y)) w) (Eq.symm (e14579 z y x u w)) (e14588 z y (b x u) w x))
theorem e14590 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b ((K x y)*z) u) w) = (K ((b z u)*(K y x)) w) :=
  (e12526 (K (b ((K x y)*z) u) w) (K (b (z*(K x y)) u) w) (K ((b z u)*(K y x)) w) (e14577 x y z u w) (e14589 z x y u w))
theorem e14591 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x ((K y z)*u)) w) = (K ((b x u)*(K y z)) w) :=
  (e12526 (K (b x ((K y z)*u)) w) (K (b ((K z y)*x) u) w) (K ((b x u)*(K y z)) w) (Eq.symm (e13939 z y x u w)) (e14590 z y x u w))
theorem e14592 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z ((K u w)*v5))) = (a z y (K v5 x)) :=
  (e13300 z y ((K u w)*v5) x (a z y (K v5 x)) (e14574 z y u w v5 x))
theorem e14593 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(L z u (K w v5)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13840 y z v5 u w))) (e13412 x (y*z) v5 u z w))
theorem e14594 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b ((K z u)*w) v5))) = (K x (y*(b w ((K u z)*v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e3731 w u z v5))) (e14593 x y (b w ((K u z)*v5)) w z u))
theorem e14595 [Identities X] (x y z u : X) : ((a x y (K z u))*(K z x)) = (K z (L x y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z x))) (Eq.symm (e9066 x y z u)))) (e13694 u y x z))
theorem e14596 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : ((a x y (K z (u*(b w ((K v5 v6)*v7)))))*(K z x)) = (K z (L x y (u*(b ((K v6 v5)*w) v7)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K z x))) (e14594 z u v6 v5 w v7))) (e14595 x y z (u*(b ((K v6 v5)*w) v7))))
theorem e14597 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 : X) : (K x (L y z ((K u w)*(b ((K v5 v6)*v7) v8)))) = ((a x z (K (b v7 ((K v6 v5)*v8)) y))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e14592 y z x u w (b v7 ((K v6 v5)*v8))))) (e14596 y z x (K u w) v7 v6 v5 v8)))
theorem e14598 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 : X) : (K x (L y z ((K u w)*(b ((K v5 v6)*v7) v8)))) = ((a x z (K ((b v7 v8)*(K v6 v5)) y))*(K x y)) :=
  (Eq.trans (e14597 x y z u w v5 v6 v7 v8) (congrArg (fun j : X => ((a x z j)*(K x y))) (e14591 v7 v6 v5 v8 y)))
theorem e14599 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 : X) : (K x (L y z ((K u w)*(b ((K v5 v6)*v7) v8)))) = ((a x z (K (b v7 v8) y))*(K x y)) :=
  (Eq.trans (e14598 x y z u w v5 v6 v7 v8) (congrArg (fun j : X => (j*(K x y))) (e14575 x z (b v7 v8) v6 v5 y)))
theorem e14600 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 : X) : (K x (L y z ((K u w)*(b ((K v5 v6)*v7) v8)))) = (K x (L y z (b v7 v8))) :=
  (Eq.symm (e12439 (K x (L y z (b v7 v8))) ((a x z (K (b v7 v8) y))*(K x y)) (K x (L y z ((K u w)*(b ((K v5 v6)*v7) v8)))) (Eq.symm (e13695 x z (b v7 v8) y)) (e14599 x y z u w v5 v6 v7 v8)))
theorem e14601 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L y z (b (u*(K w v5)) v6))) = (K x (L y z (b u v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z j))) (e12908 (K w v5) u v6))) (e14600 x y z (K w v5) ((K w v5)*u) w v5 u v6))
theorem e14602 [Identities X] (x y z u : X) : ((K x (L (T y z) z (b (z*(K y x)) u)))*u) = (z*(b (z*(K y x)) u)) :=
  (e12527 (K x (L (T y z) z (b (z*(K y x)) u))) (z*(K y x)) u (z*(b (z*(K y x)) u)) (e13666 x y z (b (z*(K y x)) u)))
theorem e14603 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (L (T y z) z (b z u)))*u) = (z*(b (z*(K y x)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e14601 x (T y z) z z y x u))) (e14602 x y z u))
theorem e14604 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y (T z u) w)) = (K x (L y z w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j w))) (e2799 z u))) (e14586 x y (T z u) u z w)))
theorem e14605 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((b (((K y z)*u)*w) v5)*(K y (L z u w)))) = (K x (b (u*w) v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j v5))) (e13664 z u w y))) (e14528 x (L z u w) y (((K y z)*u)*w) v5)))
theorem e14606 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(K z (L u w v5)))) = (K x (y*(K u z))) :=
  (Eq.symm (e12439 (K x (y*(K u z))) (K x ((K z u)*y)) (K x (y*(K z (L u w v5)))) (Eq.symm (e13769 x z u y)) (e13590 x y z u w v5)))
theorem e14607 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((b (((K y z)*u)*w) v5)*(K z y))) = (K x (b (u*w) v5)) :=
  (Eq.symm (e12526 (K x (b (u*w) v5)) (K x ((b (((K y z)*u)*w) v5)*(K y (L z u w)))) (K x ((b (((K y z)*u)*w) v5)*(K z y))) (Eq.symm (e14605 x y z u w v5)) (e14606 x (b (((K y z)*u)*w) v5) y z u w)))
theorem e14608 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y ((K z u)*w))) = (K x (b y (w*(K z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13823 y (K z u) w))) (e10956 x (b y ((K z u)*w)) w z u)))
theorem e14609 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y ((z*u)*(K w (L v5 z u))))) = (K x (b y (((K w v5)*z)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e13663 w v5 z u))) (e14608 x y w (L v5 z u) (z*u))))
theorem e14610 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (z*((T u z)*(K w v5))))) = (K x (b y (((K w v5)*u)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e13885 u z w v5))) (e14609 x y u z w v5))
theorem e14611 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (z*(u*(K w v5))))) = (K x ((b y (z*u))*(K v5 w))) :=
  (e12526 (K x (b y (z*(u*(K w v5))))) (K x ((b y (z*u))*(K w (L v5 u z)))) (K x ((b y (z*u))*(K v5 w))) (Eq.symm (e13478 x y z u w v5)) (e14606 x (b y (z*u)) w v5 u z))
theorem e14612 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((b y (z*(T u z)))*(K w v5))) = (K x (b y (((K v5 w)*u)*z))) :=
  (Eq.symm (e12526 (K x (b y (((K v5 w)*u)*z))) (K x (b y (z*((T u z)*(K v5 w))))) (K x ((b y (z*(T u z)))*(K w v5))) (Eq.symm (e14610 x y z u v5 w)) (e14611 x y z (T u z) v5 w)))
theorem e14613 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (((K z u)*w)*v5))) = (K x ((b y (w*v5))*(K u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((b y j)*(K u z)))) (e23 v5 w))) (e14612 x y v5 w u z)))
theorem e14614 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((b (((K y z)*u)*w) (u*(w*v5)))*(K z y))) = (K x (L v5 w ((K y z)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e30 v5 w ((K y z)*u))))) (e14613 x (((K y z)*u)*w) y z u (w*v5))))
theorem e14615 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z ((K u w)*v5))) = (K x (b (v5*z) (v5*(z*y)))) :=
  (Eq.symm (e12526 (K x (b (v5*z) (v5*(z*y)))) (K x ((b (((K u w)*v5)*z) (v5*(z*y)))*(K w u))) (K x (L y z ((K u w)*v5))) (Eq.symm (e14607 x u w v5 z (v5*(z*y)))) (e14614 x u w v5 z y)))
theorem e14616 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z ((K u w)*v5))) = (K x (L y z v5)) :=
  (Eq.trans (e14615 x y z u w v5) (congrArg (fun j : X => (K x j)) (Eq.symm (e30 y z v5))))
theorem e14617 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (b (T u w) v5))) = (K x (L y z (b u v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z j))) (e2705 u w v5))) (e14616 x y z u w (b (T u w) v5))))
theorem e14618 (x y z : X) : (b (R x y (b (x*y) z)) z) = (y*(b (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (Eq.symm (e48 x y (b (x*y) z))))) (e1772 (x*y) z (y*(b (x*y) z))))
theorem e14619 [Identities X] (x y z u w : X) : (b (R (K x (T y z)) (T z u) (b ((T z u)*(K x y)) w)) w) = ((T z u)*(b ((K x (T y z))*(T z u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (K x (T y z)) (T z u) (b j w)) w)) (e14519 x y z u))) (e14618 (K x (T y z)) (T z u) w))
theorem e14620 [Identities X] (x y z u w : X) : (b (K x (L (T y z) (T z u) (b ((T z u)*(K x y)) w))) w) = ((T z u)*(b ((K x (T y z))*(T z u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e13479 x (T y z) (T z u) (b ((T z u)*(K x y)) w)))) (e14619 x y z u w))
theorem e14621 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (K x (L (T y z) (T z u) (b (T z u) w))) w) = ((T z u)*(b ((K x (T y z))*(T z u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e14601 x (T y z) (T z u) (T z u) x y w))) (e14620 x y z u w))
theorem e14622 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (K x (L (T y z) (T z u) (b z w))) w) = ((T z u)*(b ((K x (T y z))*(T z u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e14617 x (T y z) (T z u) z u w))) (e14621 x y z u w))
theorem e14623 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (K x (L (T y z) z (b z u))) u) = ((T z w)*(b ((K x (T y z))*(T z w)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e14604 x (T y z) z w (b z u)))) (e14622 x y z w u))
theorem e14624 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x y)*(b ((K z (T u x))*(T x y)) w)) = ((K (L (T u x) x (b x w)) z)*w) :=
  (Eq.symm (e13891 z (L (T u x) x (b x w)) w ((T x y)*(b ((K z (T u x))*(T x y)) w)) (e14623 z u x w y)))
theorem e14625 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x y)*(b ((K z (T u x))*(T x y)) w)) = ((K (T u x) (L z x (b x w)))*w) :=
  (Eq.trans (e14624 x y z u w) (congrArg (fun j : X => (j*w)) (e7216 (T u x) x (b x w) z)))
theorem e14626 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x y)*(b ((K z (T u x))*(T x y)) w)) = ((K u (T (L z x (b x w)) x))*w) :=
  (Eq.trans (e14625 x y z u w) (congrArg (fun j : X => (j*w)) (e2562 u x (L z x (b x w)))))
theorem e14627 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x y)*(b ((K z (T u x))*(T x y)) w)) = ((K u (L (T z x) x (b x w)))*w) :=
  (Eq.trans (e14626 x y z u w) (congrArg (fun j : X => ((K u j)*w)) (Eq.symm (e41 z x x (b x w)))))
theorem e14628 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x y)*(b ((K z (T u x))*(T x y)) w)) = (x*(b (x*(K z u)) w)) :=
  (Eq.symm (e12439 (x*(b (x*(K z u)) w)) ((K u (L (T z x) x (b x w)))*w) ((T x y)*(b ((K z (T u x))*(T x y)) w)) (Eq.symm (e14603 u z x w)) (e14627 x y z u w)))
theorem e14629 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x y)*(b ((T x y)*(K z u)) w)) = (x*(b (x*(K z u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(b j w))) (e14519 z u x y))) (e14628 x y z u w))
theorem e14630 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(b ((T x y)*(K z u)) w)) = (b (x*(K z u)) w) :=
  (e2561 x y (b ((T x y)*(K z u)) w) (b (x*(K z u)) w) (e14629 x y z u w))
theorem e14631 [Identities X] (x y z u : X) : ((L (b x y) z u)*(T x (b x y))) = (T (x*(L (b x y) z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(L (b x y) z u)) j)) (e3 x y))) (e9016 x (b x y) z u)))
theorem e14632 [Identities X] (x y z : X) : ((L x y (b y (1:X)))*(T z x)) = (z*(L x y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y (b y (1:X)))*j)) (e13923 z x y))) (e23 (L x y (b y (1:X))) z))
theorem e14633 [Identities X] (x y z : X) : (T (x*(L (b x y) z (b z (1:X)))) y) = (x*(L (b x y) z (b z (1:X)))) :=
  (e12526 (T (x*(L (b x y) z (b z (1:X)))) y) ((L (b x y) z (b z (1:X)))*(T x (b x y))) (x*(L (b x y) z (b z (1:X)))) (Eq.symm (e14631 x y z (b z (1:X)))) (e14632 (b x y) z x))
theorem e14634 [Identities X] (x y z u w v5 : X) : ((K x (L y z u))*w) = v5 → ((K y (L x z u))*v5) = w :=
  fun h1 => (e2616 (L x z u) y w v5 (Eq.trans (congrArg (fun j : X => (j*w)) (e7216 x z u y)) h1))
theorem e14635 [Identities X] (x y z u w v5 : X) : (K x (T (L (T y z) u w) z)) = v5 → (K x (L y u w)) = v5 :=
  fun h1 => (e13595 x (L y u w) z v5 (Eq.trans (congrArg (fun j : X => (K x (T j z))) (Eq.symm (e41 y z u w))) h1))
theorem e14636 [Identities X] (x y z u w v5 : X) : (K x (L (T y (K z u)) w v5)) = (K x (L y w v5)) :=
  (Eq.symm (e14635 x y (K z u) w v5 (K x (L (T y (K z u)) w v5)) (e11087 x (L (T y (K z u)) w v5) z u)))
theorem e14637 [Identities X] (x y z u w v5 : X) : (K x (L (T y (T z u)) w v5)) = (K x (L (T y z) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j w v5))) (e2581 y z u))) (e14636 x (T y z) z u w v5))
theorem e14638 [Identities X] (x y z u w : X) : ((K x (L (T y z) (T z u) w))*(((T z u)*(K y x))*w)) = ((T z u)*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(((T z u)*(K y x))*w))) (e14637 x y z u (T z u) w))) (e13666 x y (T z u) w))
theorem e14639 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (L (T y z) z u))*(((T z w)*(K y x))*u)) = ((T z w)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(((T z w)*(K y x))*u))) (e14604 x (T y z) z w u))) (e14638 x y z w u))
theorem e14640 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K (T x y) (L z y u))*((T y w)*u)) = (((T y w)*(K x z))*u) :=
  (e14634 z (T x y) y u (((T y w)*(K x z))*u) ((T y w)*u) (e14639 z x y u w))
theorem e14641 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (T (L y z u) z))*((T z w)*u)) = (((T z w)*(K x y))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((T z w)*u))) (e2562 x z (L y z u)))) (e14640 x z y u w))
theorem e14642 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (L (T y z) z u))*((T z w)*u)) = (((T z w)*(K x y))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*((T z w)*u))) (Eq.symm (e41 y z z u)))) (e14641 x y z u w))
theorem e14643 [Identities X] (x y z u : X) : (a x y (K z (x*u))) = (a z y (K u x)) :=
  (Eq.symm (e12526 (a z y (K u x)) (a z y (K (x*u) x)) (a x y (K z (x*u))) (Eq.symm (e7527 z y x u)) (e9066 z y (x*u) x)))
theorem e14644 [Identities X] (x y z u : X) : (a x y (K z (x*u))) = (a x y (K z u)) :=
  (Eq.symm (e12439 (a x y (K z u)) (a z y (K u x)) (a x y (K z (x*u))) (Eq.symm (e9066 z y u x)) (e14643 x y z u)))
theorem e14645 [Identities X] (x y z u : X) : ((a x y (K z u))*(K z x)) = (K z (L x y (x*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z x))) (e14644 x y z u))) (e14595 x y z (x*u)))
theorem e14646 [Identities X] (x y z u : X) : (K x (L y z (y*u))) = (K x (L y z u)) :=
  (Eq.symm (e12526 (K x (L y z u)) ((a y z (K x u))*(K x y)) (K x (L y z (y*u))) (Eq.symm (e14595 y z x u)) (e14645 y z x u)))
theorem e14647 [Identities X] (x y z u : X) : (K x (L y z (b y u))) = (K x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z j))) (e3 y u))) (e14646 x y z (b y u))))
theorem e14648 [Identities X] (x y z u w : X) : (K (L x y (b x z)) u) = (s w ((K u (L x y z))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e14647 u x y z))) (e2831 w u (L x y (b x z)))))
theorem e14649 [Identities X] (x y z u : X) : (K (L x y (b x z)) u) = (K (L x y z) u) :=
  (Eq.symm (e12439 (K (L x y z) u) (s (1:X) ((K u (L x y z))*(1:X))) (K (L x y (b x z)) u) (Eq.symm (e2831 (1:X) u (L x y z))) (e14648 x y z u (1:X))))
theorem e14650 [Identities X] (x y z u : X) : (K (L x y (b x z)) u) = (K x (L u y z)) :=
  (Eq.symm (e12439 (K x (L u y z)) (K (L x y z) u) (K (L x y (b x z)) u) (Eq.symm (e7216 x y z u)) (e14649 x y z u)))
theorem e14651 [Identities X] (x y z u : X) : (K x (L y z (b x u))) = (K x (L y z u)) :=
  (e14198 x z (b x u) y (K x (L y z u)) (e14650 x z u y))
theorem e14652 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((s x y)*z) ((K y x)*((b y x)*(z*u)))) = (L (L u z (b y x)) ((b y x)*z) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K y x)*((b y x)*(z*u))))) (e12517 y x z))) (e1800 (K y x) (b y x) z u))
theorem e14653 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (b z u)) ((b z u)*y) (K z u)) = (b ((s u z)*y) ((s u z)*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s u z)*y) j)) (e12517 z u (y*x)))) (e14652 u z y x)))
theorem e14654 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (b z u)) ((b z u)*y) (K z u)) = (L x y (s u z)) :=
  (Eq.symm (e12439 (L x y (s u z)) (b ((s u z)*y) ((s u z)*(y*x))) (L (L x y (b z u)) ((b z u)*y) (K z u)) (e30 x y (s u z)) (e14653 x y z u)))
theorem e14655 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (s u w))) = (K x (L y z (b w u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14654 y z w u))) (e13460 x (L y z (b w u)) ((b w u)*z) w u))
theorem e14656 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z (b u w)))*(K z x)) = (K z (L x y (s w u))) :=
  (e12439 ((a x y (K z (b u w)))*(K z x)) (K z (L x y (b u w))) (K z (L x y (s w u))) (e14595 x y z (b u w)) (e14655 z x y w u))
theorem e14657 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (s u w))) = v5 → (K x (L y z (b w u))) = v5 :=
  fun h1 => (e13458 y z x (b w u) v5 (Eq.trans (e14656 y z x w u) h1))
theorem e14658 [Identities X] (x y z : X) : (K x (b (y*x) z)) = (K x (b x (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e212 x y z))) (e3020 x (b x (b y z)) y))
theorem e14659 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z (b z (b u w))))*(K z x)) = (K z (L x y (s w (u*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K z x))) (e14658 z u w))) (e14656 x y z (u*z) w))
theorem e14660 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (s u (w*x)))) = (K x (L y z (b x (b w u)))) :=
  (Eq.symm (e13458 y z x (b x (b w u)) (K x (L y z (s u (w*x)))) (e14659 y z x w u)))
theorem e14661 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b (u*x) w))) = (K x (L y z (b x (b u w)))) :=
  (e14657 x y z w (u*x) (K x (L y z (b x (b u w)))) (e14660 x y z w u))
theorem e14662 [Identities X] (x y z : X) : (x*(L y z (b z x))) = ((s x z)*(z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e12552 y z x))) (e118 x y z))
theorem e14663 [Identities X] (x y z u : X) : (x*(K y (L z u (b u x)))) = ((s x u)*(u*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3793 y z u (b u x)))) (e14662 x (K y z) u))
theorem e14664 [Identities X] (x y z u : X) : (x*(K y (L z (u*y) (b (u*y) x)))) = ((s x (u*y))*(u*(T y z))) :=
  (Eq.trans (e14663 x y z (u*y)) (congrArg (fun j : X => ((s x (u*y))*j)) (e2442 u y z)))
theorem e14665 [Identities X] (x y z u : X) : (x*(K y (L z u (b (u*y) x)))) = ((s x (u*y))*(u*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e9103 y z u (b (u*y) x)))) (e14664 x y z u))
theorem e14666 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (L z u (b y (b u x))))) = ((s x (u*y))*(u*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e14661 y z u u x))) (e14665 x y z u))
theorem e14667 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (y*z))*(y*(T z u))) = (x*(K z (L u y (b y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e14651 z u y (b y x)))) (e14666 x z u y)))
theorem e14668 [Identities X] (x y z : X) : (b x ((s x y)*(y*z))) = (L z y (b y x)) :=
  (e12526 (b x ((s x y)*(y*z))) (L z y (s x y)) (L z y (b y x)) (e3768 x y z) (e12552 z y x))
theorem e14669 [Identities X] (x y z u : X) : (x*(L y z (b z x))) = u → ((s x z)*(z*y)) = u :=
  fun h1 => (e12609 x ((s x z)*(z*y)) u (Eq.trans (congrArg (fun j : X => (x*j)) (e14668 x z y)) h1))
theorem e14670 [Identities X] (x y z u w : X) : (x*(K y (L z u (b u x)))) = w → ((s x u)*(u*(K y z))) = w :=
  fun h1 => (e14669 x (K y z) u w (Eq.trans (congrArg (fun j : X => (x*j)) (e3793 y z u (b u x))) h1))
theorem e14671 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s x (y*z))*(y*(T z u))) = w → ((s x y)*(y*(K z u))) = w :=
  fun h1 => (e14670 x z u y w (Eq.trans (Eq.symm (e14667 x y z u)) h1))
theorem e14672 [Identities X] (x y z u w : X) : ((a x y (K z (b u (b z w))))*(K z x)) = (K z (L x y (b (z*u) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K z x))) (e2878 z u w))) (e14595 x y z (b (z*u) w)))
theorem e14673 [Identities X] (x y z u w : X) : (K x (L y z (b (x*u) w))) = (K x (L y z (b u (b x w)))) :=
  (Eq.symm (e13458 y z x (b u (b x w)) (K x (L y z (b (x*u) w))) (e14672 y z x u w)))
theorem e14674 [Identities X] (x y z u w : X) : (K (L (T x y) z u) w) = (K (L x z u) (T w y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (Eq.symm (e41 x y z u)))) (e2562 (L x z u) y w))
theorem e14675 [Identities X] (x y z u : X) : (K x (L y (z*x) u)) = (K (L x z u) y) :=
  (Eq.symm (e12526 (K (L x z u) y) (L (K x y) (z*x) u) (K x (L y (z*x) u)) (Eq.symm (e2510 x y z u)) (e3793 x y (z*x) u)))
theorem e14676 [Identities X] (x y z u : X) : (x*(K (L y z (b (z*y) x)) u)) = ((s x (z*y))*(z*(T y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e14675 y u z (b (z*y) x)))) (e14664 x y u z))
theorem e14677 [Identities X] (x y z u : X) : ((s x (y*(T z y)))*(y*(T (T z y) u))) = (x*(K (L (T z y) y (b (z*y) x)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K (L (T z y) y (b j x)) u))) (e23 y z))) (e14676 x (T z y) y u)))
theorem e14678 [Identities X] (x y z u : X) : ((s x (y*(T z y)))*(y*(T (T z y) u))) = (x*(K (L z y (b (z*y) x)) (T u y))) :=
  (Eq.trans (e14677 x y z u) (congrArg (fun j : X => (x*j)) (e14674 z y y (b (z*y) x) u)))
theorem e14679 [Identities X] (x y z u : X) : (x*(K (L y z (b (y*z) x)) (T u z))) = ((s x (y*z))*(z*(T (T y z) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*(z*(T (T y z) u)))) (e23 z y))) (e14678 x z y u)))
theorem e14680 [Identities X] (x y z u : X) : (x*(K (L y z (b (y*z) x)) (T u z))) = ((s x (y*z))*((T y u)*z)) :=
  (Eq.trans (e14679 x y z u) (congrArg (fun j : X => ((s x (y*z))*j)) (e99 z y u)))
theorem e14681 [Identities X] (x y z u : X) : (x*(K y (L (T z u) u (b (y*u) x)))) = ((s x (y*u))*((T y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e7216 y u (b (y*u) x) (T z u)))) (e14680 x y u z))
theorem e14682 [Identities X] (x y z u : X) : (x*(K y (L (T z u) u (b u (b y x))))) = ((s x (y*u))*((T y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e14673 y (T z u) u u x))) (e14681 x y z u))
theorem e14683 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(K y z))*(K u w)) = (x*((K u w)*(K y z))) :=
  (Eq.trans (e14104 x y z u w) (congrArg (fun j : X => (x*j)) (e11088 y z u w)))
theorem e14684 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((x*(K y z))*(a u w (K v5 v6))) = (x*((K (a u w v5) v6)*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (Eq.symm (e12590 u w v5 v6)))) (e14683 x y z (a u w v5) v6))
theorem e14685 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((x*(K y z))*(a u w (K v5 v6))) = (x*((a u w (K v5 v6))*(K y z))) :=
  (Eq.trans (e14684 x y z u w v5 v6) (congrArg (fun j : X => (x*(j*(K y z)))) (Eq.symm (e12590 u w v5 v6))))
theorem e14686 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((x*(K y z))*(a u w (K v5 v6))) = (x*((K y z)*(a u w (K v5 v6)))) :=
  (Eq.trans (e14685 x y z u w v5 v6) (congrArg (fun j : X => (x*j)) (e13394 u w v5 v6 (K y z))))
theorem e14687 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y (K z u))*w) = v5 → (w*(a x y (K z u))) = v5 :=
  fun h1 => (e12580 (a x y (K z u)) w v5 (Eq.trans (congrArg (fun j : X => ((a x y (K z u))*j)) (e13178 w x y z u)) h1))
theorem e14688 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (s x (a y z (K u w))) = v5 → (x*(a w z (K u y))) = v5 :=
  fun h1 => (e14687 w z u y x v5 (Eq.trans (Eq.symm (e14544 x y z u w)) h1))
theorem e14689 [Identities X] (x y z u w : X) : (a (K x (b x (s y z))) u w) = (a (s y (z*x)) u (K x w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u w)) (e5501 x y z))) (e9057 x (s y (z*x)) u w))
theorem e14690 [Identities X] (x y z u w : X) : (a (s x (y*z)) u (K z w)) = (a (b z (s x y)) u (K z w)) :=
  (Eq.symm (e12526 (a (b z (s x y)) u (K z w)) (a (K z (b z (s x y))) u w) (a (s x (y*z)) u (K z w)) (Eq.symm (e9057 z (b z (s x y)) u w)) (e14689 z x y u w)))
theorem e14691 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K ((K z u)*w) v5)) = v6 → (a x y (K w v5)) = v6 :=
  fun h1 => (e14526 x v5 y w v6 (Eq.trans (Eq.symm (e14573 x y z u w v5)) h1))
theorem e14692 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a ((K x y)*z) u (K w v5)) = v6 → (a v5 u (K z w)) = v6 :=
  fun h1 => (e14691 v5 u x y z w v6 (Eq.trans (Eq.symm (e9066 ((K x y)*z) u w v5)) h1))
theorem e14693 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (b z (s u w)) v5)) = (a x y (K (b z (b w u)) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K j v5))) (e13497 z w u))) (e14575 x y (b z (b w u)) w (s u w) v5))
theorem e14694 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (b z (b u w)) v5)) = (a v5 y (K x (b z (s w u)))) :=
  (Eq.symm (e13300 x y (b z (s w u)) v5 (a x y (K (b z (b u w)) v5)) (e14693 x y z w u v5)))
theorem e14695 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (b u (s w v5)))) = (a x y (K z (b u (b v5 w)))) :=
  (Eq.symm (e13300 z y (b u (b v5 w)) x (a x y (K z (b u (s w v5)))) (e14694 z y u v5 w x)))
theorem e14696 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a ((K x y)*z) u (K w (b v5 (b v6 v7)))) = (a (b v5 (s v7 v6)) u (K z w)) :=
  (Eq.symm (e14692 x y z u w (b v5 (s v7 v6)) (a ((K x y)*z) u (K w (b v5 (b v6 v7)))) (e14695 ((K x y)*z) u w v5 v7 v6)))
theorem e14697 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (b x (s y z)) u (K w v5)) = (a (b x (b z y)) u (K w v5)) :=
  (Eq.symm (e14692 (1:X) (1:X) w u v5 (b x (b z y)) (a (b x (s y z)) u (K w v5)) (e14696 (1:X) (1:X) w u v5 x z y)))
theorem e14698 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (s x (y*z)) u (K z w)) = (a (b z (b y x)) u (K z w)) :=
  (e12526 (a (s x (y*z)) u (K z w)) (a (b z (s x y)) u (K z w)) (a (b z (b y x)) u (K z w)) (e14690 x y z u w) (e14697 z x y u z w))
theorem e14699 [Identities X] (x y z u : X) : (K (x*(K y z)) (T z u)) = (K x (T z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) (T z u))) (e3587 u y z))) (e2747 x (s (u*y) u) (T z u)))
theorem e14700 [Identities X] (x y z u : X) : (K ((K x y)*z) (T x u)) = (K z (T x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T x u))) (e2556 x y z))) (e14699 ((K x y)*z) (T y z) x u)))
theorem e14701 [Identities X] (x y z u : X) : (K (b (T x y) z) (T x u)) = (K (b x z) (T x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T x u))) (e2705 x y z))) (e14700 x y (b (T x y) z) u)))
theorem e14702 [Identities X] (x y z u : X) : (K (s x (T y z)) (T y u)) = (K (b (T y z) x) (T y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (T y z) x) (T j u))) (e1035 y z))) (e11414 (T y z) x y u)))
theorem e14703 [Identities X] (x y z u : X) : (K (s x (T y z)) (T y u)) = (K (b y x) (T y u)) :=
  (Eq.symm (e12439 (K (b y x) (T y u)) (K (b (T y z) x) (T y u)) (K (s x (T y z)) (T y u)) (Eq.symm (e14701 y z x u)) (e14702 x y z u)))
theorem e14704 [Identities X] (x y z u : X) : (K (b x y) (T (T z y) u)) = (K (s y x) (T z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) j)) (e63 z u y))) (e2882 x y (T z u)))
theorem e14705 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (b u w))) = v5 → (a z y (K x (b w u))) = v5 :=
  fun h1 => (e13300 x y (b w u) z v5 (Eq.trans (congrArg (fun j : X => (a x y j)) (e12525 w u z)) h1))
theorem e14706 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b u w))) = (a z y (K x (b w u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12525 w u z))) (e9066 x y (b w u) z))
theorem e14707 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (s u w))) = v5 → (a x y (K z (b w u))) = v5 :=
  fun h1 => (e13301 x y z (b w u) (b w (s u w)) v5 (Eq.trans (congrArg (fun j : X => (a x y (K z j))) (e12944 w u)) h1))
theorem e14708 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (z*u) w)) = v5 → (a w y (K x (u*z))) = v5 :=
  fun h1 => (e13295 (u*z) y w x v5 (Eq.trans (e13362 u z y w x) h1))
theorem e14709 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (z*(T u w)) v5)) = (a x y (K (z*u) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K j v5))) (e6407 z u w))) (e14574 x y (b (s z (z*u)) (1:X)) w (z*u) v5))
theorem e14710 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z ((T u w)*v5))) = (a z y (K (v5*u) x)) :=
  (e14708 z y v5 (T u w) x (a z y (K (v5*u) x)) (e14709 z y v5 u w x))
theorem e14711 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (z*u) w)) = (a w y (K x (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a w y (K x j))) (e12464 z u))) (e13297 w y x (z*u) z)))
theorem e14712 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (z*u) w)) = v5 → (a (u*z) y (K w x)) = v5 :=
  fun h1 => (e13300 w y x (u*z) v5 (Eq.trans (Eq.symm (e14711 x y z u w)) h1))
theorem e14713 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a ((T x y)*z) u (K w v5)) = (a v5 u (K (z*x) w)) :=
  (e14712 v5 u z (T x y) w (a v5 u (K (z*x) w)) (e14709 v5 u z x y w))
theorem e14714 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a (x*(K y z)) u (K w v5)) = v6 → (a v5 u (K x w)) = v6 :=
  fun h1 => (e14691 v5 u y z x w v6 (Eq.trans (Eq.symm (e13362 x (K y z) u w v5)) h1))
theorem e14715 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(b (b y u) w))) = (K x (b (b (T y z) u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e2842 z y u))) (e14223 x z y (b y u) w)))
theorem e14716 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K ((K x y)*(b (b x z) u)) w) = (s v5 ((K w (b (b (T x y) z) u))*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s v5 (j*v5))) (e14715 w x y z u))) (e2831 v5 w ((K x y)*(b (b x z) u)))))
theorem e14717 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(b (b x z) u)) w) = (K (b (b (T x y) z) u) w) :=
  (Eq.symm (e12439 (K (b (b (T x y) z) u) w) (s (1:X) ((K w (b (b (T x y) z) u))*(1:X))) (K ((K x y)*(b (b x z) u)) w) (Eq.symm (e2831 (1:X) w (b (b (T x y) z) u))) (e14716 x y z u w (1:X))))
theorem e14718 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a ((T (b (b x y) z) u)*(K x w)) v5 (K v6 v7)) = (a v7 v5 (K (b (b (T x w) y) z) v6)) :=
  (Eq.trans (e14713 (b (b x y) z) u (K x w) v5 v6 v7) (congrArg (fun j : X => (a v7 v5 j)) (e14717 x w y z v6)))
theorem e14719 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K (T (b (b z u) w) v5) v6)) = (a x y (K (b (b (T z v7) u) w) v6)) :=
  (e14714 (T (b (b z u) w) v5) z v7 y v6 x (a x y (K (b (b (T z v7) u) w) v6)) (e14718 z u w v5 v7 y v6 x))
theorem e14720 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K (b (b (T z u) w) v5) v6)) = (a x y (K (b (b z w) v5) (T v6 v7))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2562 (b (b z w) v5) v7 v6))) (e14719 x y z w v5 v7 v6 u)))
theorem e14721 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K (b (b (T z u) w) v5) v6)) = (a (b (b z w) v5) y (K v6 x)) :=
  (Eq.symm (e12439 (a (b (b z w) v5) y (K v6 x)) (a x y (K (b (b z w) v5) (T v6 (1:X)))) (a x y (K (b (b (T z u) w) v5) v6)) (Eq.symm (e13297 x y (b (b z w) v5) v6 (1:X))) (e14720 x y z u w v5 v6 (1:X))))
theorem e14722 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 : X) : (a (b (b x y) z) u (K w ((T v5 v6)*v7))) = (a w u (K (v7*v5) (b (b (T x v8) y) z))) :=
  (Eq.symm (e12526 (a w u (K (v7*v5) (b (b (T x v8) y) z))) (a ((T v5 v6)*v7) u (K (b (b (T x v8) y) z) w)) (a (b (b x y) z) u (K w ((T v5 v6)*v7))) (Eq.symm (e14713 v5 v6 v7 u (b (b (T x v8) y) z) w)) (e14721 ((T v5 v6)*v7) u x v8 y z w)))
theorem e14723 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K (z*u) (b (b (T w v5) v6) v7))) = (a x y (K (z*u) (b (b w v6) v7))) :=
  (Eq.symm (e12526 (a x y (K (z*u) (b (b w v6) v7))) (a (b (b w v6) v7) y (K x ((T u (1:X))*z))) (a x y (K (z*u) (b (b (T w v5) v6) v7))) (Eq.symm (e14710 (b (b w v6) v7) y x u (1:X) z)) (e14722 w v6 v7 y x u (1:X) z v5)))
theorem e14724 [Identities X] (x y z u : X) : ((K x (K y z))*(b y u)) = (b (T y (K z x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y u))) (e2588 z x y))) (e2842 (K z x) y u))
theorem e14725 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((s x y)*(K z u)) (K u z) y) = (s x ((K u z)*y)) :=
  (Eq.symm (e12526 (s x ((K u z)*y)) (R ((s x y)*(K z u)) (K u z) y) (L ((s x y)*(K z u)) (K u z) y) (Eq.symm (e5286 x y z u)) (e14101 ((s x y)*(K z u)) u z y)))
theorem e14726 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((s x (b y z))*(K (K y u) w)) (K w (K y u)) (b y z)) = (s x (b (T y (K u w)) z)) :=
  (Eq.trans (e14725 x (b y z) (K y u) w) (congrArg (fun j : X => (s x j)) (e14724 w y u z)))
theorem e14727 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((s x (b y z))*(K y (K u w))) (K w (K y u)) (b y z)) = (s x (b (T y (K u w)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((s x (b y z))*j) (K w (K y u)) (b y z))) (e2589 y u w))) (e14726 x y z u w))
theorem e14728 [Identities X] (x y z u w v5 : X) : ((x*(K y (K z u)))*w) = (x*(v5*(K y (K z u)))) → (L v5 (K y (K z u)) x) = w :=
  fun h1 => (e230 x (K y (K z u)) w v5 (Eq.trans h1 (Eq.symm (congrArg (fun j : X => (x*j)) (e10988 y z u v5)))))
theorem e14729 [Identities X] (x y z u w : X) : (K x (L (K y z) u w)) = (K y (K z (L x u w))) :=
  (e12526 (K x (L (K y z) u w)) (L (K x (K y z)) u w) (K y (K z (L x u w))) (Eq.symm (e3793 x (K y z) u w)) (e4872 x y z u w))
theorem e14730 [Identities X] (x y z u w : X) : ((K x (K y (L z u w)))*(u*w)) = (((K z (K x y))*u)*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(u*w))) (e14729 z x y u w))) (e13663 z (K x y) u w))
theorem e14731 [Identities X] (x y z u w : X) : ((x*y)*(K z (K u (L w x y)))) = (((K w (K z u))*x)*y) :=
  (Eq.symm (e12526 (((K w (K z u))*x)*y) ((K z (K u (L w x y)))*(x*y)) ((x*y)*(K z (K u (L w x y)))) (Eq.symm (e14730 z u w x y)) (e10988 z u (L w x y) (x*y))))
theorem e14732 [Identities X] (x y z u w : X) : ((x*y)*(K z (K u (L w x y)))) = (x*(y*(K z (K w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e12390 z w u y x))) (e37 x y (K z (K w u))))
theorem e14733 [Identities X] (x y z u w : X) : (((K x (K y z))*u)*w) = (u*(w*(K y (K x z)))) :=
  (e12526 (((K x (K y z))*u)*w) ((u*w)*(K y (K z (L x u w)))) (u*(w*(K y (K x z)))) (Eq.symm (e14731 u w y z x)) (e14732 u w y z x))
theorem e14734 [Identities X] (x y z u w : X) : ((x*(K y (K z u)))*w) = (x*(w*(K y (K z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e11724 z y u x))) (e14733 z y u x w))
theorem e14735 [Identities X] (x y z u w : X) : (L x (K y (K z u)) w) = x :=
  (e14728 w y z u x x (e14734 w y z u x))
theorem e14736 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s x (b y z))*(K y (K u w))) = (s x (b (T y (K u w)) z)) :=
  (Eq.symm (e12526 (s x (b (T y (K u w)) z)) (L ((s x (b y z))*(K y (K u w))) (K w (K y u)) (b y z)) ((s x (b y z))*(K y (K u w))) (Eq.symm (e14727 x y z u w)) (e14735 ((s x (b y z))*(K y (K u w))) w y u (b y z))))
theorem e14737 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (b (T z (K u w)) v5))) = (K x (s y (b z v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14736 y z v5 u w))) (e10956 x (s y (b z v5)) z u w))
theorem e14738 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (b (T z (T u w)) v5))) = (K x (s y (b (T z u) v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (b j v5)))) (e2581 z u w))) (e14737 x y (T z u) u w v5))
theorem e14739 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 v9 : X) : (a x y (K ((K z u)*w) (s v5 (b (T v6 v7) v8)))) = (a x y (K w (s v5 (b (T v6 (T v7 v9)) v8)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e14738 ((K z u)*w) v5 v6 v7 v9 v8))) (e14574 x y z u w (s v5 (b (T v6 (T v7 v9)) v8))))
theorem e14740 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 v9 : X) : (a x y (K ((K z u)*w) (b (b (T v5 v6) v7) v8))) = (a x y (K w (s v8 (b (T v5 (T v6 v9)) v7)))) :=
  (e14707 x y ((K z u)*w) v8 (b (T v5 v6) v7) (a x y (K w (s v8 (b (T v5 (T v6 v9)) v7)))) (e14739 x y z u w v8 v5 v6 v7 v9))
theorem e14741 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 v9 : X) : (a x y (K ((K z u)*w) (b (b v5 v6) v7))) = (a x y (K w (s v7 (b (T v5 (T v8 v9)) v6)))) :=
  (e12526 (a x y (K ((K z u)*w) (b (b v5 v6) v7))) (a x y (K ((K z u)*w) (b (b (T v5 v8) v6) v7))) (a x y (K w (s v7 (b (T v5 (T v8 v9)) v6)))) (Eq.symm (e14723 x y (K z u) w v5 v8 v6 v7)) (e14740 x y z u w v5 v8 v6 v7 v9))
theorem e14742 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K z (s u (b (T w (T v5 v6)) v7)))) = (a x y (K z (b (b w v7) u))) :=
  (Eq.symm (e14691 x y (1:X) (1:X) z (b (b w v7) u) (a x y (K z (s u (b (T w (T v5 v6)) v7)))) (e14741 x y (1:X) (1:X) z w v7 u v5 v6)))
theorem e14743 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K z (s u (b (T w v5) v6)))) = (a x y (K z (b (b w v6) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K z (s u (b (T w j) v6))))) (e14 v5))) (e14742 x y z u w v5 v5 v6))
theorem e14744 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K z (b (b (T u w) v5) v6))) = (a x y (K z (b (b u v5) v6))) :=
  (e14707 x y z v6 (b (T u w) v5) (a x y (K z (b (b u v5) v6))) (e14743 x y z v6 u w v5))
theorem e14745 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K z (b (b (T u w) v5) v6))) = (a z y (K x (b v6 (b u v5)))) :=
  (Eq.symm (e12439 (a z y (K x (b v6 (b u v5)))) (a x y (K z (b (b u v5) v6))) (a x y (K z (b (b (T u w) v5) v6))) (e14706 z y x v6 (b u v5)) (e14744 x y z u w v5 v6)))
theorem e14746 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K z (b u (b (T w v5) v6)))) = (a x y (K z (b u (b w v6)))) :=
  (e14705 z y x (b (T w v5) v6) u (a x y (K z (b u (b w v6)))) (e14745 z y x w v5 v6 u))
theorem e14747 [Identities X] (x y z : X) : ((K x (T y (b y z)))*(T (b y z) y)) = (b (T (T y (b y z)) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y (b y z)))*j)) (e13898 y z))) (e2842 x (T y (b y z)) z))
theorem e14748 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (T y z))*(T (b y z) y)) = (b (T (T y (b y z)) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(T (b y z) y))) (e12459 y z))) (e14747 x y z))
theorem e14749 [Identities X] (x y z : X) : (T ((K x y)*z) y) = ((K x y)*(T z y)) :=
  (Eq.symm (e10974 x y z y (T ((K x y)*z) y) (e2715 ((K x y)*z) y x)))
theorem e14750 [Identities X] (x y z u : X) : (T ((K (b (b x y) y) z)*u) z) = ((K x (T z y))*(T u z)) :=
  (Eq.trans (e14749 (b (b x y) y) z u) (congrArg (fun j : X => (j*(T u z))) (e6497 x y z)))
theorem e14751 [Identities X] (x y z u : X) : (T ((K x (T y z))*u) y) = ((K x (T y z))*(T u y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*u) y)) (e6497 x z y))) (e14750 x z y u))
theorem e14752 [Identities X] [FlexibleAll X] (x y z : X) : (T ((K x (T y z))*(b y z)) y) = (b (T (T y (b y z)) x) z) :=
  (Eq.symm (e12439 (b (T (T y (b y z)) x) z) ((K x (T y z))*(T (b y z) y)) (T ((K x (T y z))*(b y z)) y) (Eq.symm (e14748 x y z)) (e14751 x y z (b y z))))
theorem e14753 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (T x (T y z)) z) x) = (b (T (T x (b x z)) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e8214 y x z z))) (e14752 y x z))
theorem e14754 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) = (a x y (K (b w (b (T (T z (b z (b w v5))) u) v5)) (T (T z (b z (b w v5))) u))) :=
  (Eq.symm (Eq.trans (e13359 x y w (T (T z (b z (b w v5))) u) v5) (congrArg (fun j : X => (a x y (K j (T (T z (b z (b w v5))) u)))) (Eq.symm (e14753 z u (b w v5))))))
theorem e14755 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) = (a x y (K (b w (b (T (T z (b z (b w v5))) u) v5)) (T (T z (b w v5)) u))) :=
  (Eq.trans (e14754 x y z u w v5) (congrArg (fun j : X => (a x y (K (b w (b (T (T z (b z (b w v5))) u) v5)) (T j u)))) (e12459 z (b w v5))))
theorem e14756 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) = (a (b w (b (T (T z (b z (b w v5))) u) v5)) y (K (T z (b w v5)) x)) :=
  (Eq.symm (e12439 (a (b w (b (T (T z (b z (b w v5))) u) v5)) y (K (T z (b w v5)) x)) (a x y (K (b w (b (T (T z (b z (b w v5))) u) v5)) (T (T z (b w v5)) u))) (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) (Eq.symm (e13297 x y (b w (b (T (T z (b z (b w v5))) u) v5)) (T z (b w v5)) u)) (e14755 x y z u w v5)))
theorem e14757 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) = (a (b w (b (T (T z (b z (b w v5))) u) v5)) y (K z (T x (b w v5)))) :=
  (Eq.trans (e14756 x y z u w v5) (congrArg (fun j : X => (a (b w (b (T (T z (b z (b w v5))) u) v5)) y j)) (e2562 z (b w v5) x)))
theorem e14758 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) = (a z y (K x (b w (b (T (T z (b z (b w v5))) u) v5)))) :=
  (Eq.symm (e12439 (a z y (K x (b w (b (T (T z (b z (b w v5))) u) v5)))) (a (b w (b (T (T z (b z (b w v5))) u) v5)) y (K z (T x (b w v5)))) (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) (Eq.symm (e13297 (b w (b (T (T z (b z (b w v5))) u) v5)) y z x (b w v5))) (e14757 x y z u w v5)))
theorem e14759 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) = (a z y (K x (b w (b (T z (b z (b w v5))) v5)))) :=
  (Eq.symm (e12439 (a z y (K x (b w (b (T z (b z (b w v5))) v5)))) (a z y (K x (b w (b (T (T z (b z (b w v5))) u) v5)))) (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) (Eq.symm (e14746 z y x w (T z (b z (b w v5))) u v5)) (e14758 x y z u w v5)))
theorem e14760 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) = (a z y (K x (b w (b z v5)))) :=
  (Eq.symm (e12439 (a z y (K x (b w (b z v5)))) (a z y (K x (b w (b (T z (b z (b w v5))) v5)))) (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b z (b w v5))) u))) (Eq.symm (e14746 z y x w z (b z (b w v5)) v5)) (e14759 x y z u w v5)))
theorem e14761 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T (T z (b w v5)) u))) = (a z y (K x (b w (b z v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K (T (b (T z (T u (b w v5))) (b w v5)) z) (T j u)))) (e12459 z (b w v5)))) (e14760 x y z u w v5))
theorem e14762 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (b (T z (T u (b w v5))) (b w v5)) (T (T (T z (b w v5)) u) z))) = (a z y (K x (b w (b z v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2562 (b (T z (T u (b w v5))) (b w v5)) z (T (T z (b w v5)) u)))) (e14761 x y z u w v5))
theorem e14763 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (b (T z (T u (b w v5))) (b w v5)) (T (T z (b w v5)) u))) = (a z y (K x (b w (b z v5)))) :=
  (e13301 x y (b (T z (T u (b w v5))) (b w v5)) (T (T z (b w v5)) u) z (a z y (K x (b w (b z v5)))) (e14762 x y z u w v5))
theorem e14764 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (s (b z u) (T w (T v5 (b z u)))) (T w v5))) = (a w y (K x (b z (b w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e14704 (T w (T v5 (b z u))) (b z u) w v5))) (e14763 x y w v5 z u))
theorem e14765 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K (b z (b u w)) (T z v5))) = (a z y (K x (b u (b z w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e14703 (b u w) z (T v5 (b u w)) v5))) (e14764 x y u w z v5))
theorem e14766 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b x (b y z)) u (K x w)) = (a x u (K w (b y (b x z)))) :=
  (e13296 w u (b x (b y z)) x (1:X) (a x u (K w (b y (b x z)))) (e14765 w u x y z (1:X)))
theorem e14767 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (s x (y*z)) u (K z w)) = (a z u (K w (b y (b z x)))) :=
  (e12526 (a (s x (y*z)) u (K z w)) (a (b z (b y x)) u (K z w)) (a z u (K w (b y (b z x)))) (e14698 x y z u w) (e14766 z y x u w))
theorem e14768 (x y z : X) : (s (x*y) (a (s x z) z y)) = ((s x z)*(z*y)) :=
  (e12612 (s (x*y) (a (s x z) z y)) (a (s x z) z y) (((s x z)*z)*y) ((s x z)*(z*y)) (e401 x y (a (s x z) z y) z) (e4587 (s x z) z y))
theorem e14769 [Identities X] (x y z u : X) : (s (x*(K y z)) (a (s x (u*y)) (u*y) (K y z))) = ((s x (u*y))*(u*(T y z))) :=
  (Eq.trans (e14768 x (K y z) (u*y)) (congrArg (fun j : X => ((s x (u*y))*j)) (e2442 u y z)))
theorem e14770 [Identities X] (x y z u : X) : (s (x*(K y z)) (a (s x (u*y)) u (K y z))) = ((s x (u*y))*(u*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(K y z)) j)) (e11717 (s x (u*y)) u y z))) (e14769 x y z u))
theorem e14771 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(K y z)) (a y u (K z (b u (b y x))))) = ((s x (u*y))*(u*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(K y z)) j)) (e14767 x u y u z))) (e14770 x y z u))
theorem e14772 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(K y z))*(a (b u (b y x)) u (K z y))) = ((s x (u*y))*(u*(T y z))) :=
  (e14688 (x*(K y z)) y u z (b u (b y x)) ((s x (u*y))*(u*(T y z))) (e14771 x y z u))
theorem e14773 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((K y z)*(a (b u (b y x)) u (K z y)))) = ((s x (u*y))*(u*(T y z))) :=
  (e12526 (x*((K y z)*(a (b u (b y x)) u (K z y)))) ((x*(K y z))*(a (b u (b y x)) u (K z y))) ((s x (u*y))*(u*(T y z))) (Eq.symm (e14686 x y z (b u (b y x)) u z y)) (e14772 x y z u))
theorem e14774 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (L z u (b u (b y x))))) = ((s x (u*y))*(u*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e12633 y z (b u (b y x)) u))) (e14773 x y z u))
theorem e14775 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (y*z))*(y*(T z (T u y)))) = ((s x (z*y))*((T z u)*y)) :=
  (Eq.symm (e12526 ((s x (z*y))*((T z u)*y)) (x*(K z (L (T u y) y (b y (b z x))))) ((s x (y*z))*(y*(T z (T u y)))) (Eq.symm (e14682 x z u y)) (e14774 x z (T u y) y)))
theorem e14776 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (y*z))*((T y u)*z)) = ((s x z)*(z*(K y (T u z)))) :=
  (Eq.symm (e14671 x z y (T u z) ((s x (y*z))*((T y u)*z)) (e14775 x z y u)))
theorem e14777 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (y*z))*((T y u)*z)) = ((s x z)*((K y u)*z)) :=
  (Eq.trans (e14776 x y z u) (congrArg (fun j : X => ((s x z)*j)) (e2557 z y u)))
theorem e14778 [Identities X] [FlexibleAll X] (x y z u : X) : ((s ((x*y)*z) z)*((K y u)*z)) = ((R x y z)*((T y u)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((T y u)*z))) (Eq.symm (e48 x y z)))) (e14777 ((x*y)*z) y z u)))
theorem e14779 [Identities X] [FlexibleAll X] (x y z u : X) : ((R x y z)*((T y u)*z)) = ((x*y)*((K y u)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K y u)*z))) (e15 (x*y) z))) (e14778 x y z u)))
theorem e14780 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (L y z u))*((T z w)*u)) = (((K x y)*z)*((K z w)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((T z w)*u))) (e13479 x y z u))) (e14779 (K x y) z u w))
theorem e14781 [Identities X] [FlexibleAll X] (x y z u w : X) : (((K x (T y z))*z)*((K z u)*w)) = (((T z u)*(K x y))*w) :=
  (Eq.symm (e12526 (((T z u)*(K x y))*w) ((K x (L (T y z) z w))*((T z u)*w)) (((K x (T y z))*z)*((K z u)*w)) (Eq.symm (e14642 x y z w u)) (e14780 x (T y z) z w u)))
theorem e14782 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(K y z))*((K x u)*w)) = (((T x u)*(K y z))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K x u)*w))) (e2595 y z x))) (e14781 y z x u w))
theorem e14783 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (((T x y)*(K z u))*(L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X)))) w) = ((x*(K z u))*((K x y)*(L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X))))) :=
  (e12439 (T (((T x y)*(K z u))*(L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X)))) w) (((T x y)*(K z u))*(L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X)))) ((x*(K z u))*((K x y)*(L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X))))) (e14633 ((T x y)*(K z u)) w v5) (e14782 x z u y (L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X)))))
theorem e14784 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((T x y)*((K z u)*(L (b (K z u) (b (T x y) w)) v5 (b v5 (1:X))))) w) = ((x*(K z u))*((K x y)*(L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j w)) (e214 (T x y) (K z u) w v5 (b v5 (1:X))))) (e14783 x y z u w v5))
theorem e14785 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((T x y)*((K z u)*(L ((K u z)*(b (T x y) w)) v5 (b v5 (1:X))))) w) = ((x*(K z u))*((K x y)*(L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((T x y)*((K z u)*(L j v5 (b v5 (1:X))))) w)) (e2524 z u (b (T x y) w)))) (e14784 x y z u w v5))
theorem e14786 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((T x y)*(L ((K z u)*((K u z)*(b (T x y) w))) v5 (b v5 (1:X)))) w) = ((x*(K z u))*((K x y)*(L (b ((T x y)*(K z u)) w) v5 (b v5 (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((T x y)*j) w)) (Eq.symm (e14512 z u ((K u z)*(b (T x y) w)) v5)))) (e14785 x y z u w v5))
theorem e14787 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((T x y)*(L (b (T x y) z) u (b u (1:X)))) z) = ((x*(K w v5))*((K x y)*(L (b ((T x y)*(K w v5)) z) u (b u (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((T x y)*(L j u (b u (1:X)))) z)) (e2615 w v5 (b (T x y) z)))) (e14786 x y w v5 z u))
theorem e14788 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*(K y z))*((K x u)*(L (b ((T x u)*(K y z)) w) v5 (b v5 (1:X))))) = ((T x u)*(L (b (T x u) w) v5 (b v5 (1:X)))) :=
  (Eq.symm (e12526 ((T x u)*(L (b (T x u) w) v5 (b v5 (1:X)))) (T ((T x u)*(L (b (T x u) w) v5 (b v5 (1:X)))) w) ((x*(K y z))*((K x u)*(L (b ((T x u)*(K y z)) w) v5 (b v5 (1:X))))) (Eq.symm (e14633 (T x u) w v5)) (e14787 x u w v5 y z)))
theorem e14789 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*(K y z))*(L ((K x u)*(b ((T x u)*(K y z)) w)) v5 (b v5 (1:X)))) = ((T x u)*(L (b (T x u) w) v5 (b v5 (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (Eq.symm (e14512 x u (b ((T x u)*(K y z)) w) v5)))) (e14788 x y z u w v5))
theorem e14790 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((T x y)*(L (b (T x y) z) u (b u (1:X)))) = ((x*(K w v5))*(L (b (x*(K w v5)) z) u (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K w v5))*(L j u (b u (1:X))))) (e14630 x y w v5 z))) (e14789 x w v5 y z u)))
theorem e14791 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((T x y)*(L (b (T x y) z) u (b u (1:X)))) = (x*((K w v5)*(L (b (K w v5) (b x z)) u (b u (1:X))))) :=
  (Eq.symm (e12439 (x*((K w v5)*(L (b (K w v5) (b x z)) u (b u (1:X))))) ((x*(K w v5))*(L (b (x*(K w v5)) z) u (b u (1:X)))) ((T x y)*(L (b (T x y) z) u (b u (1:X)))) (Eq.symm (e214 x (K w v5) z u (b u (1:X)))) (e14790 x y z u w v5)))
theorem e14792 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((T x y)*(L (b (T x y) z) u (b u (1:X)))) = (x*((K w v5)*(L ((K v5 w)*(b x z)) u (b u (1:X))))) :=
  (Eq.trans (e14791 x y z u w v5) (congrArg (fun j : X => (x*((K w v5)*(L j u (b u (1:X)))))) (e2524 w v5 (b x z))))
theorem e14793 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((T x y)*(L (b (T x y) z) u (b u (1:X)))) = (x*(L ((K w v5)*((K v5 w)*(b x z))) u (b u (1:X)))) :=
  (Eq.trans (e14792 x y z u w v5) (congrArg (fun j : X => (x*j)) (Eq.symm (e14512 w v5 ((K v5 w)*(b x z)) u))))
theorem e14794 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(L (b (T x y) z) u (b u (1:X)))) = (x*(L (b x z) u (b u (1:X)))) :=
  (Eq.trans (e14793 x y z u (1:X) (1:X)) (congrArg (fun j : X => (x*(L j u (b u (1:X))))) (e2615 (1:X) (1:X) (b x z))))
theorem e14795 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(L (b x y) z (b z (1:X)))) u) = (x*(L (b x (T y u)) z (b z (1:X)))) :=
  (e12526 (T (x*(L (b x y) z (b z (1:X)))) u) ((T x u)*(L (b (T x u) (T y u)) z (b z (1:X)))) (x*(L (b x (T y u)) z (b z (1:X)))) (Eq.symm (e14518 x u y z (b z (1:X)))) (e14794 x u (T y u) z))
theorem e14796 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (T (x*(L (b x y) z (b z (1:X)))) u)) = (L (b x (T y u)) z (b z (1:X))) :=
  (e117 x (L (b x (T y u)) z (b z (1:X))) (T (x*(L (b x y) z (b z (1:X)))) u) (Eq.symm (e14795 x y z u)))
theorem e14797 [Identities X] (x y z : X) : ((s x y)*(K (b y x) z)) = (T (s x y) (T z y)) :=
  (Eq.symm (Eq.trans (e2349 (s x y) (T z y)) (congrArg (fun j : X => ((s x y)*j)) (e2937 x y z))))
theorem e14798 [Identities X] (x y z : X) : ((s x y)*(K (b y x) (T y z))) = (T (s x y) (T y z)) :=
  (Eq.trans (e14797 x y (T y z)) (congrArg (fun j : X => (T (s x y) j)) (e407 y z)))
theorem e14799 [Identities X] (x y z u w : X) : (x*(K (T y z) u)) = w → (x*(K y (T u z))) = w :=
  fun h1 => (e13978 x u y z w (Eq.trans (e2795 x u (T y z)) h1))
theorem e14800 [Identities X] (x y z u w : X) : (x*(T (K y z) u)) = w → (x*(K y (T z u))) = w :=
  fun h1 => (e14799 x y u z w (Eq.trans (congrArg (fun j : X => (x*j)) (e2521 y u z)) h1))
theorem e14801 [Identities X] (x y z : X) : ((s x y)*(T (K (b y x) y) z)) = ((b y x)*(K z (K y (b y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y x)*j)) (e2668 y (b y x) z))) (e12515 y x (T (K (b y x) y) z))))
theorem e14802 [Identities X] (x y z : X) : ((s x y)*(T (K (b y x) y) z)) = ((b y x)*(K z (K y x))) :=
  (Eq.trans (e14801 x y z) (congrArg (fun j : X => ((b y x)*j)) (e3337 z y x)))
theorem e14803 [Identities X] (x y z : X) : ((s x y)*(K (b y x) (T y z))) = ((b y x)*(K z (K y x))) :=
  (e14800 (s x y) (b y x) y z ((b y x)*(K z (K y x))) (e14802 x y z))
theorem e14804 [Identities X] (x y z : X) : ((b x y)*(K z (K x y))) = (T (s y x) (T x z)) :=
  (e12467 (T (s y x) (T x z)) ((s y x)*(K (b x y) (T x z))) ((b x y)*(K z (K x y))) (Eq.symm (e14798 y x z)) (Eq.symm (e14803 y x z)))
theorem e14805 [Identities X] (x y z : X) : ((b x y)*(K x (K y z))) = (T (s y x) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (Eq.symm (e2590 x y z)))) (e14804 x y z))
theorem e14806 [Identities X] (x y z : X) : ((b x y)*(K x (K y z))) = (T (b x y) (K z y)) :=
  (e12467 (T (b x y) (K z y)) (T (s y x) (T x z)) ((b x y)*(K x (K y z))) (e11531 x y z) (e14805 x y z))
theorem e14807 [Identities X] (x y z : X) : ((b x y)*(K y (K x z))) = (T (b x y) (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e2620 x y z))) (e14806 x y z))
theorem e14808 [Identities X] (x y z : X) : (K x (K y (b z y))) = (K y (K z x)) :=
  (Eq.symm (e2 (b z y) (K x (K y (b z y))) (T (b z y) (K x y)) (K y (K z x)) (e2622 (b z y) x y) (e14807 z y x)))
theorem e14809 [Identities X] (x y z : X) : (K (b x (T y z)) y) = (K (b x y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) y)) (e2466 z y))) (e6408 x z y (T y z))))
theorem e14810 [Identities X] (x y z : X) : (s (x*(K y z)) x) = ((K y z)*(K y (K x z))) :=
  (Eq.trans (e2350 x (K y z)) (congrArg (fun j : X => ((K y z)*j)) (e2620 x y z)))
theorem e14811 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x y) (b x (T y z))) = ((K z y)*(K z (K (b x (T y z)) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (T y z)))) (e12937 x y z))) (e14810 (b x (T y z)) z y))
theorem e14812 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x y) (b x (T y z))) = ((K z y)*(K z (K (b x y) y))) :=
  (Eq.trans (e14811 x y z) (congrArg (fun j : X => ((K z y)*(K z j))) (e14809 x y z)))
theorem e14813 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x y) (b x (T y z))) = ((K z y)*(K z (K y (b x y)))) :=
  (Eq.trans (e14812 x y z) (congrArg (fun j : X => ((K z y)*j)) (e3184 z (b x y) y)))
theorem e14814 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x y) (b x (T y z))) = ((K z y)*(K y (K x z))) :=
  (Eq.trans (e14813 x y z) (congrArg (fun j : X => ((K z y)*j)) (e14808 z y x)))
theorem e14815 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x y) (b x (T y z))) = (K z (T y x)) :=
  (Eq.symm (e12439 (K z (T y x)) ((K z y)*(K y (K x z))) (s (b x y) (b x (T y z))) (Eq.symm (e12618 z y x)) (e14814 x y z)))
theorem e14816 [Identities X] [FlexibleAll X] (x y z u : X) : (s (b x (x*(L (b x y) z (b z (1:X))))) (L (b x (T y u)) z (b z (1:X)))) = (K u (T (x*(L (b x y) z (b z (1:X)))) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x (x*(L (b x y) z (b z (1:X))))) j)) (e14796 x y z u))) (e14815 x (x*(L (b x y) z (b z (1:X)))) u))
theorem e14817 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(L (b y z) u (b u (1:X)))) y)) = (s (L (b y z) u (b u (1:X))) (L (b y (T z x)) u (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (L (b y (T z x)) u (b u (1:X))))) (e9 y (L (b y z) u (b u (1:X)))))) (e14816 y z u x)))
theorem e14818 [Identities X] [FlexibleAll X] (x y z u : X) : (s (L (b x y) z (b z (1:X))) (L (b x (T y u)) z (b z (1:X)))) = (K u ((L (b x y) z (b z (1:X)))*x)) :=
  (Eq.symm (e12526 (K u ((L (b x y) z (b z (1:X)))*x)) (K u (T (x*(L (b x y) z (b z (1:X)))) x)) (s (L (b x y) z (b z (1:X))) (L (b x (T y u)) z (b z (1:X)))) (Eq.symm (e4754 u x (L (b x y) z (b z (1:X))))) (e14817 u x y z)))
theorem e14819 [Identities X] [FlexibleAll X] (x y z u : X) : (s (L (b x y) z (b z (1:X))) (L (b x (T y u)) z (b z (1:X)))) = (K u (x*(L (s y x) z (b z (1:X))))) :=
  (Eq.symm (e12439 (K u (x*(L (s y x) z (b z (1:X))))) (K u ((L (b x y) z (b z (1:X)))*x)) (s (L (b x y) z (b z (1:X))) (L (b x (T y u)) z (b z (1:X)))) (Eq.symm (e14517 u x y z (b z (1:X)))) (e14818 x y z u)))
theorem e14820 [Identities X] [FlexibleAll X] (x y z u : X) : (K (T x y) (y*(L (s z y) u (b u (1:X))))) = (s (L (b y z) u (b u (1:X))) (L ((K z x)*(b y z)) u (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L (b y z) u (b u (1:X))) (L j u (b u (1:X))))) (e14515 y z x))) (e14819 y z u (T x y))))
theorem e14821 [Identities X] [FlexibleAll X] (x y z u : X) : (K (T x y) (y*(L (s z y) u (b u (1:X))))) = (K x z) :=
  (Eq.symm (e12439 (K x z) (s (L (b y z) u (b u (1:X))) (L ((K z x)*(b y z)) u (b u (1:X)))) (K (T x y) (y*(L (s z y) u (b u (1:X))))) (Eq.symm (e14513 (b y z) u z x)) (e14820 x y z u)))
theorem e14822 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(L (s z y) u (b u (1:X)))) y)) = (K x z) :=
  (e13652 x y (y*(L (s z y) u (b u (1:X)))) (K x z) (e14821 x y z u))
theorem e14823 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((L (s y z) u (b u (1:X)))*z)) = (K x y) :=
  (e12526 (K x ((L (s y z) u (b u (1:X)))*z)) (K x (T (z*(L (s y z) u (b u (1:X)))) z)) (K x y) (Eq.symm (e4754 x z (L (s y z) u (b u (1:X))))) (e14822 x z y u))
theorem e14824 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(L z u (b u (1:X))))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e78 y z u (b u (1:X))))) (e14823 x (y*z) y u))
theorem e14825 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(z*(b u (1:X))))) = (K x (y*(s z u))) :=
  (e12526 (K x (y*(z*(b u (1:X))))) (K x (y*(L (s z u) u (b u (1:X))))) (K x (y*(s z u))) (Eq.symm (e14426 x y z u)) (e14824 x y (s z u) u))
theorem e14826 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (b z u))*(s u z))) = (K x ((u*(b z (1:X)))*y)) :=
  (Eq.symm (e12526 (K x ((u*(b z (1:X)))*y)) (K x ((T y (b z u))*(u*(b z (1:X))))) (K x ((T y (b z u))*(s u z))) (Eq.symm (e14420 x y z u)) (e14825 x (T y (b z u)) u z)))
theorem e14827 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((y*(b z (1:X)))*u)) = (K x ((s y z)*u)) :=
  (Eq.symm (e12526 (K x ((s y z)*u)) (K x ((T u (b z y))*(s y z))) (K x ((y*(b z (1:X)))*u)) (Eq.symm (e14419 x u z y)) (e14826 x u z y)))
theorem e14828 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((s y z)*(b u (K z y)))) = (K x (s ((b z (1:X))*y) u)) :=
  (Eq.symm (e12526 (K x (s ((b z (1:X))*y) u)) (K x ((y*(b z (1:X)))*(b u (K z y)))) (K x ((s y z)*(b u (K z y)))) (Eq.symm (e14403 x y z u)) (e14827 x y z (b u (K z y)))))
theorem e14829 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s y (T z y)) u)) = (K x (s ((b z (1:X))*y) u)) :=
  (e12526 (K x (s (s y (T z y)) u)) (K x ((s y z)*(b u (K z y)))) (K x (s ((b z (1:X))*y) u)) (Eq.symm (e14398 x y z u y)) (e14828 x y z u))
theorem e14830 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((b y (1:X))*z) u)) = (K x (s (b y z) u)) :=
  (Eq.symm (e12526 (K x (s (b y z) u)) (K x (s (s z (T y z)) u)) (K x (s ((b y (1:X))*z) u)) (Eq.symm (e13811 x z y u)) (e14829 x z y u)))
theorem e14831 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (L y z (b z (1:X))) u)) = (K x (s (b z (z*y)) u)) :=
  (e12526 (K x (s (L y z (b z (1:X))) u)) (K x (s ((b z (1:X))*(z*y)) u)) (K x (s (b z (z*y)) u)) (Eq.symm (e13802 x z y u)) (e14830 x z (z*y) u))
theorem e14832 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (L y z (b z (1:X))) u)) = (K x (s y u)) :=
  (Eq.trans (e14831 x y z u) (congrArg (fun j : X => (K x (s j u))) (e9 z y)))
theorem e14833 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(b z (1:X))) u)) = (K x (s (s y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (e12697 y z))) (e14832 x (s y z) z u))
theorem e14834 [Identities X] [FlexibleAll X] (x y : X) : (T (b (s x y) (1:X)) x) = (b (b y x) (1:X)) :=
  (Eq.trans (e13229 (s x y) x) (congrArg (fun j : X => (b j (1:X))) (e12746 x y)))
theorem e14835 [Identities X] [FlexibleAll X] (x y : X) : ((b (s x y) (1:X))*x) = (x*(b (b y x) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e14834 x y))) (e23 x (b (s x y) (1:X)))))
theorem e14836 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T ((b (s y z) (1:X))*y) y) u)) = (K x (s ((b (b z y) (1:X))*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T j y) u))) (Eq.symm (e14835 y z)))) (e13750 x y (b (b z y) (1:X)) u))
theorem e14837 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T (y*z) z) u)) = (K x (s (z*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (z*j) u))) (e15 y z))) (e13785 x z (y*z) u)))
theorem e14838 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((b (b y z) (1:X))*z) u)) = (K x (s (z*(b (s z y) (1:X))) u)) :=
  (e12526 (K x (s ((b (b y z) (1:X))*z) u)) (K x (s (T ((b (s z y) (1:X))*z) z) u)) (K x (s (z*(b (s z y) (1:X))) u)) (Eq.symm (e14836 x z y u)) (e14837 x (b (s z y) (1:X)) z u))
theorem e14839 [Identities X] (x y : X) : (b (s x y) (K y (b y x))) = (b (b y x) (1:X)) :=
  (e150 (K y (b y x)) (b y x) (s x y) (b (b y x) (1:X)) (e13813 y x (b (b y x) (1:X))))
theorem e14840 [Identities X] (x y : X) : (T ((b (s x y) (1:X))*x) (s x y)) = ((b (s x y) (1:X))*(y*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((b (s x y) (1:X))*j) (s x y))) (e17 x y))) (e4443 (s x y) y))
theorem e14841 [Identities X] [FlexibleAll X] (x y : X) : (T ((b (s x y) (1:X))*(K (x*(b (s x y) (1:X))) (s x y))) x) = (b x ((b (s x y) (1:X))*(y*(s x y)))) :=
  (Eq.trans (e13990 (b (s x y) (1:X)) x (s x y)) (congrArg (fun j : X => (b x j)) (e14840 x y)))
theorem e14842 [Identities X] [FlexibleAll X] (x y : X) : (T ((b (s x y) (1:X))*(K (b (s x y) x) (s x y))) x) = (b x ((b (s x y) (1:X))*(y*(s x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((b (s x y) (1:X))*j) x)) (e5774 x (s x y)))) (e14841 x y))
theorem e14843 [Identities X] [FlexibleAll X] (x y : X) : (T ((b (s x y) (1:X))*(K y (s x y))) x) = (b x ((b (s x y) (1:X))*(y*(s x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((b (s x y) (1:X))*(K j (s x y))) x)) (e97 x y))) (e14842 x y))
theorem e14844 [Identities X] [FlexibleAll X] (x y : X) : (T ((b (s x y) (1:X))*(K y (b y x))) x) = (b x ((b (s x y) (1:X))*(y*(s x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((b (s x y) (1:X))*j) x)) (e3189 y x))) (e14843 x y))
theorem e14845 [Identities X] [FlexibleAll X] (x y : X) : (b x ((b (s x y) (1:X))*(y*(s x y)))) = (T (b (s x y) (K y (b y x))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e13812 (s x y) y (b y x)))) (e14844 x y)))
theorem e14846 [Identities X] [FlexibleAll X] (x y : X) : (b x ((b (s x y) (1:X))*(y*(s x y)))) = (T (b (b y x) (1:X)) x) :=
  (Eq.trans (e14845 x y) (congrArg (fun j : X => (T j x)) (e14839 x y)))
theorem e14847 [Identities X] [FlexibleAll X] (x y : X) : ((b (s x y) (1:X))*(y*(s x y))) = ((b (b y x) (1:X))*x) :=
  (Eq.symm (e13252 x ((b (b y x) (1:X))*x) (T (b (b y x) (1:X)) x) ((b (s x y) (1:X))*(y*(s x y))) (Eq.symm (e13 (b (b y x) (1:X)) x)) (e14846 x y)))
theorem e14848 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (b x (1:X)) y) z) = (K (x*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*y) z)) (e12437 x))) (e12532 (b x (1:X)) y z)))
theorem e14849 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(s y x))*(x*z)) = (y*((T x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*z))) (e13232 x y))) (e4573 x y z))
theorem e14850 [FlexibleAll X] (x y z : X) : (b ((x*y)*(x*z)) ((x*(y*x))*z)) = (a (x*y) x z) :=
  (Eq.symm (Eq.trans (e267 (x*y) x z) (congrArg (fun j : X => (b ((x*y)*(x*z)) (j*z))) (e12435 x y))))
theorem e14851 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*((T y x)*z)) ((y*((s x y)*y))*z)) = (a (y*(s x y)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((y*((s x y)*y))*z))) (e14849 y x z))) (e14850 y (s x y) z))
theorem e14852 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*(s y x)) x z) = (b (y*((T x y)*z)) ((x*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (y*((T x y)*z)) ((x*j)*z))) (e17 y x))) (e14851 y x z)))
theorem e14853 (x y z u : X) : (b (x*((T y x)*z)) ((y*x)*z)) = u → (a x (T y x) z) = u :=
  fun h1 => (e13324 x (T y x) z u (Eq.trans (congrArg (fun j : X => (b (x*((T y x)*z)) (j*z))) (e23 x y)) h1))
theorem e14854 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*(s y x)) x z) = u → (a y (T x y) z) = u :=
  fun h1 => (e14853 y x z u (Eq.trans (Eq.symm (e14852 x y z)) h1))
theorem e14855 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (b z ((z*x)*y))) = u → (a z x y) = u :=
  fun h1 => (e12442 (x*y) (a z x y) u (Eq.trans (congrArg (fun j : X => (b (x*y) j)) (Eq.symm (e13205 z x y))) h1))
theorem e14856 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x (b y x)) (y*z)) = u → (L (b (s x y) z) (s x y) y) = u :=
  fun h1 => (e12500 y (s x y) z u (Eq.trans (congrArg (fun j : X => (b j (y*z))) (Eq.symm (e12477 x y))) h1))
theorem e14857 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x (b y x)) z) = (b x ((K x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*z))) (e12954 y x))) (e4992 x (b y x) z)))
theorem e14858 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (s x y) z) (s x y) y) = (b x ((K x y)*(y*z))) :=
  (e14856 x y z (b x ((K x y)*(y*z))) (e14857 x y (y*z)))
theorem e14859 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (s x y) z) (s x y) y) = (b x (y*((K x y)*z))) :=
  (Eq.trans (e14858 x y z) (congrArg (fun j : X => (b x j)) (e3474 x y z)))
theorem e14860 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (s x y) z) (b y x) y) = (b x (y*((K x y)*z))) :=
  (Eq.symm (e12526 (b x (y*((K x y)*z))) (L (b (s x y) z) (s x y) y) (L (b (s x y) z) (b y x) y) (Eq.symm (e14859 x y z)) (e7228 (b (s x y) z) x y)))
theorem e14861 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (s x y)) z) (b x (b y x)) x) = (b (b y x) (x*((K (b y x) x)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j z) (b x (b y x)) x)) (e13024 y x))) (e14860 (b y x) x z))
theorem e14862 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) (y*((K (b x y) y)*z))) = (b (s y x) (y*z)) :=
  (Eq.symm (e12526 (b (s y x) (y*z)) (L (b (b y (s y x)) z) (b y (b x y)) y) (b (b x y) (y*((K (b x y) y)*z))) (Eq.symm (e13249 y x z)) (e14861 y x z)))
theorem e14863 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) (y*((K y x)*z))) = (b (s y x) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) (y*(j*z)))) (e12954 x y))) (e14862 x y z))
theorem e14864 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) ((T y x)*z)) = (b (s y x) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e2560 y x z))) (e14863 x y z))
theorem e14865 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (y*x)) ((T (y*x) x)*z)) = (b y ((y*x)*z)) :=
  (Eq.symm (e12439 (b y ((y*x)*z)) (b (s (y*x) x) ((y*x)*z)) (b (b x (y*x)) ((T (y*x) x)*z)) (Eq.symm (e12755 y x ((y*x)*z))) (e14864 x (y*x) z)))
theorem e14866 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x y) ((T (x*y) y)*z)) = (b x ((x*y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((T (x*y) y)*z))) (Eq.symm (e13 x y)))) (e14865 y x z))
theorem e14867 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b (T z x) ((T (z*x) x)*y))) = (a (T z x) x y) :=
  (Eq.symm (Eq.trans (e13206 (T z x) x y) (congrArg (fun j : X => (b (x*y) (b (T z x) (j*y)))) (Eq.symm (e12921 z x)))))
theorem e14868 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b z ((z*x)*y))) = (a (T z x) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e14866 z x y))) (e14867 x y z))
theorem e14869 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) y z) = (a x y z) :=
  (Eq.symm (e14855 y z x (a (T x y) y z) (e14868 y z x)))
theorem e14870 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*(s y x)) x z) = (a y x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j x z)) (e12465 x y))) (e14869 (x*(s y x)) x z)))
theorem e14871 [Identities X] [FlexibleAll X] (x y z : X) : (a x (T y x) z) = (a x y z) :=
  (e14854 y x z (a x y z) (e14870 y x z))
theorem e14872 [Identities X] (x y z u : X) : (a x (T (b (b y z) (1:X)) z) (K (b (b (b y z) (1:X)) y) u)) = (a x y (K (b (b (b y z) (1:X)) y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K (b (b (b y z) (1:X)) y) u))) (Eq.symm (e9206 y z)))) (e13641 x (b (b (b y z) (1:X)) y) y u))
theorem e14873 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (T (b (b y z) (1:X)) z) (K ((b y z)*y) u)) = (a x y (K (b (b (b y z) (1:X)) y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T (b (b y z) (1:X)) z) j)) (e14848 (b y z) y u))) (e14872 x y z u))
theorem e14874 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (T (b (b y z) (1:X)) z) (K z (T u y))) = (a x y (K (b (b (b y z) (1:X)) y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T (b (b y z) (1:X)) z) j)) (e5158 y z u))) (e14873 x y z u))
theorem e14875 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (T (b (b y x) (1:X)) x) (K z u)) = (a u y (K (b (b (b y x) (1:X)) y) z)) :=
  (Eq.symm (e12526 (a u y (K (b (b (b y x) (1:X)) y) z)) (a u (T (b (b y x) (1:X)) x) (K x (T z y))) (a x (T (b (b y x) (1:X)) x) (K z u)) (Eq.symm (e14874 u y x z)) (e13297 u (T (b (b y x) (1:X)) x) x z y)))
theorem e14876 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b (b y x) (1:X)) (K z u)) = (a u y (K (b (b (b y x) (1:X)) y) z)) :=
  (e12526 (a x (b (b y x) (1:X)) (K z u)) (a x (T (b (b y x) (1:X)) x) (K z u)) (a u y (K (b (b (b y x) (1:X)) y) z)) (Eq.symm (e14871 x (b (b y x) (1:X)) (K z u))) (e14875 x y z u))

end AimBound.Cert
