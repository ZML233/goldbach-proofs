import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq012

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:11997. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e7441 [Identities X] (x y z u w v5 v6 v7 : X) : (a (K x (K y z)) u (b u x)) = ((K w (K v5 (R v6 v7 (b v7 w))))*(K w (K v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u (b u x))) (e2541 z y x))) (e7440 z y x u w v5 v6 v7))
theorem e7442 [Identities X] (x y z u w v5 v6 v7 : X) : (K x ((K y (R z u (b u x)))*(K z y))) = (a (K w (K v5 v6)) v7 (b v7 w)) :=
  (Eq.symm (Eq.trans (e7441 w v5 v6 v7 x y z u) (e6261 x y (R z u (b u x)) z)))
theorem e7443 (x y : X) : (a x (1:X) y) = (1:X) :=
  (e2736 y (1:X) x (e2343 y x))
theorem e7444 [Identities X] (x y z u : X) : (K x ((K y (R z u (b u x)))*(K z y))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e7442 x y z u (1:X) (1:X) (1:X) (1:X)))) (e7443 (K (1:X) (K (1:X) (1:X))) (b (1:X) (1:X))))
theorem e7445 [Identities X] (x y z u : X) : (K x ((K y z)*(K z (R y u (b u x))))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2653 z (R y u (b u x)) y))) (e7444 x z y u))
theorem e7446 [Identities X] (x y z u : X) : (K (x*y) ((K z u)*(K u (R z x y)))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) ((K z u)*(K u (R z x j))))) (e9 x y))) (e7445 (x*y) z u x))
theorem e7447 [Identities X] (x y z u : X) : (K (a (K x y) z u) (b (b (z*u) (K y x)) (1:X))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e7405 x y z u))) (e7446 z u x y))
theorem e7448 [Identities X] (x y z u : X) : (K (a (K x y) z u) ((K x y)*(z*u))) = (1:X) :=
  (Eq.symm (Eq.trans (Eq.symm (e7447 x y z u)) (e7377 (a (K x y) z u) (z*u) y x)))
theorem e7449 [Identities X] (x y z : X) : ((K (a x y z) (x*(y*z)))*(s ((x*y)*z) (x*(y*z)))) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (a x y z) (x*(y*z)))*(s j (x*(y*z))))) (e4587 x y z))) (e3044 (a x y z) (x*(y*z))))
theorem e7450 [Identities X] (x y z u : X) : ((1:X)*(s (((K x y)*z)*u) ((K x y)*(z*u)))) = (a (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (((K x y)*z)*u) ((K x y)*(z*u))))) (e7448 x y z u))) (e7449 (K x y) z u))
theorem e7451 [Identities X] (x y z u : X) : ((1:X)*((K x y)*(R (K y x) z u))) = (a (K y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((1:X)*j)) (e7370 y x z u))) (e7450 y x z u))
theorem e7452 [Identities X] (x y z u : X) : ((K x y)*(R (K y x) z u)) = (a (K y x) z u) :=
  (e4773 ((K x y)*(R (K y x) z u)) (a (K y x) z u) (e7451 x y z u))
theorem e7453 [Identities X] (x y z u : X) : ((K x y)*(K y (R x z u))) = (a (K y x) (z*x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5236 y x z u))) (e7452 x y (z*x) u))
theorem e7454 [Identities X] (x y z : X) : ((K (x*y) x)*((K x y)*z)) = ((a x y x)*z) :=
  (e2616 x (x*y) ((a x y x)*z) ((K x y)*z) (e5378 x y z))
theorem e7455 [Identities X] (x y z : X) : ((K (x*y) y)*((K y x)*z)) = ((a y x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K y x)*z))) (Eq.symm (e5463 x y)))) (e7454 y x z))
theorem e7456 [Identities X] (x y z u : X) : (K x (K y (b z (u*y)))) = (K y (K x (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6393 y x z u)) (e2620 y x (b z (u*y)))))
theorem e7457 [Identities X] (x y z u : X) : (K x (K y (b z (u*y)))) = (K x (K y (b z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7456 x y z u))) (e2620 y x (b z u)))
theorem e7458 [Identities X] (x y z u : X) : ((K x y)*(K x (K y (b z (u*y))))) = (K x (T y (b (b y z) u))) :=
  (Eq.trans (e3968 x y (b z (u*y))) (congrArg (fun j : X => (K x j)) (Eq.symm (e3490 y z u))))
theorem e7459 [Identities X] (x y z u : X) : ((K x y)*(K x (K y (b z u)))) = (K x (T y (b (b y z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e7457 x y z u))) (e7458 x y z u))
theorem e7460 [Identities X] (x y z u : X) : (K x (T y (b (b y z) u))) = (K x (T y (b z u))) :=
  (Eq.trans (Eq.symm (e7459 x y z u)) (e3968 x y (b z u)))
theorem e7461 [Identities X] (x y z u : X) : (K x (T y (b (y*z) u))) = (K x (T y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (b j u)))) (e9 y z))) (e7460 x y (y*z) u)))
theorem e7462 [Identities X] (x y z : X) : (K (x*y) (T x (b y z))) = (K (x*y) (T x z)) :=
  (Eq.trans (Eq.symm (e7461 (x*y) x y z)) (e3369 (x*y) x z))
theorem e7463 [Identities X] (x y z : X) : (b (T x y) (T (x*(K (x*z) x)) y)) = (K (z*x) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (T (x*j) y))) (e5463 z x))) (e7182 x y (z*x)))
theorem e7464 [Identities X] (x y z : X) : (K (x*y) (T y z)) = (K (y*x) (T y z)) :=
  (Eq.trans (Eq.symm (e7463 y z x)) (e7182 y z (y*x)))
theorem e7465 [Identities X] (x y z : X) : (K (x*y) (T x (b y z))) = (K (y*x) (T x z)) :=
  (Eq.symm (Eq.trans (e7464 y x z) (Eq.symm (e7462 x y z))))
theorem e7466 [Identities X] (x y z : X) : (K (x*y) (T y (b x z))) = (K (x*y) (T y z)) :=
  (Eq.trans (e7464 x y (b x z)) (e7465 y x z))
theorem e7467 [Identities X] (x y z : X) : (K (x*y) (T y (x*z))) = (K (x*y) (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) (T y j))) (e9 x z))) (e7466 x y (x*z))))
theorem e7468 [Identities X] (x y z u : X) : (b x ((L x y z)*u)) = ((L x y z)*(b x u)) :=
  (e874 (L x y z) x u x ((L x y z)*(b x u)) (e625 x y z (b x u)))
theorem e7469 [Identities X] (x y : X) : (K (b (b x y) y) y) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e165 y x))) (e4220 y (b x y))))
theorem e7470 [Identities X] (x y z u : X) : ((x*(K (b y (b z x)) z))*u) = ((y*((b z (b y x))*z))*u) :=
  (e20 (x*(K (b y (b z x)) z)) (y*((b z (b y x))*z)) u (e2824 x y z))
theorem e7471 [Identities X] (x y z u : X) : ((b x ((b y (x*z))*y))*u) = ((z*(K (b (b x (1:X)) (b y z)) y))*u) :=
  (Eq.symm (Eq.trans (e7470 z (b x (1:X)) y u) (congrArg (fun j : X => (j*u)) (e3905 x y z))))
theorem e7472 [Identities X] (x y z : X) : ((b x ((b y (x*z))*y))*x) = ((b y (z*x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e3913 y z x))) (e17 ((b y (z*x))*y) x))
theorem e7473 [Identities X] (x y z : X) : ((x*(K (b (b y (1:X)) (b z x)) z))*y) = ((b z (x*y))*z) :=
  (Eq.trans (Eq.symm (e7471 y z x y)) (e7472 y z x))
theorem e7474 [Identities X] (x y z : X) : ((x*(K (b (b y z) x) z))*y) = ((b z (x*y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*y)) (e7135 y z x))) (e7473 x y z))
theorem e7475 [Identities X] (x y z u : X) : (((L x y z)*(K (b (b u x) x) x))*u) = ((b x ((L x y z)*u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((L x y z)*j)*u)) (e3716 (b u x) x y z))) (e7474 (L x y z) u x))
theorem e7476 [Identities X] (x y z u : X) : ((b x ((L x y z)*u))*x) = (((L x y z)*(K u x))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((L x y z)*j)*u)) (e7469 u x))) (e7475 x y z u)))
theorem e7477 [Identities X] (x y z u : X) : ((b x ((L x y z)*u))*x) = ((L x y z)*(T u x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7476 x y z u))) (e2445 (L x y z) u x))
theorem e7478 [Identities X] (x y z u : X) : (((L x y z)*(b x u))*x) = ((L x y z)*(T u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e7468 x y z u))) (e7477 x y z u))
theorem e7479 [Identities X] (x y z u : X) : ((L (R x y x) z u)*(y*x)) = ((y*x)*(L (T x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*(L j z u))) (e136 x y))) (e77 (y*x) (R x y x) z u)))
theorem e7480 [Identities X] (x y z u : X) : ((x*y)*(L (T y x) z u)) = (((L y z u)*x)*y) :=
  (Eq.trans (Eq.symm (e7479 y x z u)) (e169 y x y z u))
theorem e7481 [Identities X] (x y z u w : X) : ((x*(K y z))*(L z u w)) = (x*((K y z)*(L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(L j u w))) (e2471 z y x))) (e213 x (K y z) z u w))
theorem e7482 [Identities X] (x y z u w : X) : (R x (K y z) (L z u w)) = x :=
  (e830 x (K y z) (L z u w) x (e7481 x y z u w))
theorem e7483 [Identities X] (x y z u w v5 : X) : (R x (K y z) (L (T z u) w v5)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (L (T z u) w v5))) (e3587 u y z))) (e7482 x (s (u*y) u) (T z u) w v5))
theorem e7484 (x y z : X) : (b (R x (K (b y x) y) z) (((b y x)*y)*z)) = ((K (b y x) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (K (b y x) y) z) (j*z))) (e7 x y))) (e809 x (K (b y x) y) z))
theorem e7485 [Identities X] (x y z u w : X) : (b x (((b y x)*y)*(L (T y z) u w))) = ((K (b y x) y)*(L (T y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((b y x)*y)*(L (T y z) u w)))) (e7483 x (b y x) y z u w))) (e7484 x y (L (T y z) u w)))
theorem e7486 [Identities X] (x y z u : X) : ((K (b x y) x)*(L (T x (b x y)) z u)) = (b y (((L x z u)*(b x y))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e7480 (b x y) x z u))) (e7485 y x (b x y) z u)))
theorem e7487 [Identities X] (x y z u w : X) : (T ((K x y)*(L z u w)) x) = ((K x y)*(L (T z x) u w)) :=
  (Eq.trans (e2887 x y (L z u w)) (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e41 z x u w))))
theorem e7488 [Identities X] (x y z u : X) : (T ((K (b x y) x)*(L x z u)) (b x y)) = (b y (((L x z u)*(b x y))*x)) :=
  (Eq.trans (e7487 (b x y) x x z u) (e7486 x y z u))
theorem e7489 [Identities X] (x y z : X) : ((K (b x y) x)*(T z (b x y))) = (b (s y x) (z*(b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x y) x)*j)) (Eq.symm (e13 z (b x y))))) (e2904 x y (z*(b x y))))
theorem e7490 [Identities X] (x y z : X) : (T ((K (b x y) x)*z) (b x y)) = (b (s y x) (z*(b x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e2887 (b x y) x z))) (e7489 x y z))
theorem e7491 [Identities X] (x y z u : X) : (b (s x y) ((L y z u)*(b y x))) = (b x (((L y z u)*(b y x))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7488 y x z u)) (e7490 y x (L y z u))))
theorem e7492 [Identities X] (x y z u : X) : (b (s x y) ((L y z u)*(b y x))) = (b x ((L y z u)*(T x y))) :=
  (Eq.trans (e7491 x y z u) (congrArg (fun j : X => (b x j)) (e7478 y z u x)))
theorem e7493 [Identities X] (x y z u : X) : (b (s x y) ((L y z u)*(b y x))) = (T ((L y z u)*(K x y)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e7492 x y z u))) (e2714 x (L y z u) y))
theorem e7494 [Identities X] (x y z u w v5 : X) : (x*(L (K y z) u w)) = v5 → (v5*(L (K z y) u w)) = x :=
  fun h1 => (Eq.symm (e698 x (v5*(L (K z y) u w)) v5 (Eq.trans (congrArg (fun j : X => (x*j)) (e2478 v5 z y u w)) h1)))
theorem e7495 [Identities X] (x y z u : X) : ((a x y (K z u))*(L (K z u) y x)) = (K z u) :=
  (e7494 (K z u) u z y x (a x y (K z u)) (e3071 z u y x))
theorem e7496 [Identities X] (x y z u : X) : ((a x y (K z u))*(K z (L u y x))) = (K z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K z u))*j)) (e3793 z u y x))) (e7495 x y z u))
theorem e7497 [Identities X] (x y z u : X) : ((K x y)*(K (L y z u) x)) = (a u z (K x y)) :=
  (e2501 (a u z (K x y)) x (L y z u) (K x y) (e7496 u z x y))
theorem e7498 [Identities X] (x y z u : X) : ((K x y)*(K (L y z u) x)) = (a u (z*y) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2510 y x z u))) (e3071 x y (z*y) u))
theorem e7499 [Identities X] (x y z u : X) : (a x (y*z) (K u z)) = (a x y (K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7497 u z y x)) (e7498 u z y x)))
theorem e7500 [Identities X] (x y z : X) : ((s x (s x y))*z) = (y*((K (b y x) y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e2255 y x))) (e4572 (b y x) y z))
theorem e7501 [Identities X] (x y z u : X) : ((s x (s x y))*(K (L y z u) (b y x))) = (y*(a u (z*y) (K (b y x) y))) :=
  (Eq.trans (e7500 x y (K (L y z u) (b y x))) (congrArg (fun j : X => (y*j)) (e7498 (b y x) y z u)))
theorem e7502 [Identities X] (x y z u : X) : ((s x (s y z))*(K u (b z y))) = (s x (T (s y z) (T u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (s y z))*j)) (e6445 u z y))) (e5349 x (s y z) (T u z)))
theorem e7503 [Identities X] (x y z u : X) : (s x (T (s x y) (T (L y z u) y))) = (y*(a u (z*y) (K (b y x) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7501 x y z u)) (e7502 x x y (L y z u))))
theorem e7504 [Identities X] (x y z u : X) : (s x (T (s x y) (L y z u))) = (y*(a u (z*y) (K (b y x) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (T (s x y) j))) (e3575 y z u))) (e7503 x y z u))
theorem e7505 [Identities X] (x y z u : X) : (s x (T (s x y) (L y z u))) = (y*(a u z (K (b y x) y))) :=
  (Eq.trans (e7504 x y z u) (congrArg (fun j : X => (y*j)) (e7499 u z y (b y x))))
theorem e7506 [Identities X] (x y z : X) : (T x (T (b y z) y)) = (T x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j y))) (e43 z y))) (e4928 x (s z y) y))
theorem e7507 [Identities X] (x y z : X) : ((T x (T y z))*(K y z)) = ((K y z)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y z))) (e4747 x y z))) (e2544 (T x y) z y))
theorem e7508 [Identities X] (x y z : X) : ((T x (s y z))*(K (b z y) z)) = ((K (b z y) z)*(T x (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b z y) z))) (e7506 x z y))) (e7507 x (b z y) z))
theorem e7509 [Identities X] (x y z : X) : ((T x (s y z))*(K (b z y) z)) = (b (s y z) (x*(b z y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7508 x y z))) (e7489 z y x))
theorem e7510 [Identities X] (x y z : X) : (b x (b (s y z) (x*(b z y)))) = ((K x (s y z))*(K (b z y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e7509 x y z))) (e2704 x (s y z) (K (b z y) z)))
theorem e7511 [Identities X] (x y z : X) : (T x (T (K y x) z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e1894 x y z))) (e1070 x (b x (s x (T (L (b y (1:X)) y x) z)))))
theorem e7512 [Identities X] (x y z : X) : (T (s x y) (K z (b y x))) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x y) j)) (e2837 z x y))) (e7511 (s x y) z x))
theorem e7513 [Identities X] (x y z u : X) : ((K x (T y (K z u)))*(K u z)) = ((K u z)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K u z)*(K x j))) (e2720 y z u))) (e2557 (K u z) x (T y (K z u)))))
theorem e7514 [Identities X] (x y z u : X) : ((K (b x y) z)*(K u (s y x))) = ((K u (s y x))*(K (b x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K u j)*(K (b x y) z))) (e7512 y x z))) (e7513 u (s y x) z (b x y))))
theorem e7515 [Identities X] (x y z : X) : (b x ((x*(K y x))*z)) = ((K y x)*z) :=
  (e117 x ((K y x)*z) ((x*(K y x))*z) (Eq.symm (e5144 x y z)))
theorem e7516 [Identities X] (x y z : X) : (b x ((s y (s y x))*z)) = ((K (b x y) x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*z))) (Eq.symm (e2236 y x)))) (e7515 x (b x y) z))
theorem e7517 [Identities X] (x y z : X) : ((K (b x y) x)*(K z (s y x))) = (b x (s y (T (s y x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e5349 y (s y x) z))) (e7516 x y (K z (s y x)))))
theorem e7518 [Identities X] (x y z : X) : ((K x (s y z))*(K (b z y) z)) = (b z (s y (T (s y z) x))) :=
  (Eq.trans (Eq.symm (e7514 z y z x)) (e7517 z y x))
theorem e7519 [Identities X] (x y z : X) : (b x (b (s y z) (x*(b z y)))) = (b z (s y (T (s y z) x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7510 x y z))) (e7518 x y z))
theorem e7520 [Identities X] (x y z u : X) : (b (L x y z) (b (s u x) ((L x y z)*(b x u)))) = (b x (x*(a z y (K (b x u) x)))) :=
  (Eq.trans (e7519 (L x y z) u x) (congrArg (fun j : X => (b x j)) (e7505 u x y z)))
theorem e7521 [Identities X] (x y z u : X) : (b (L x y z) (T ((L x y z)*(K u x)) u)) = (b x (x*(a z y (K (b x u) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e7493 u x y z))) (e7520 x y z u))
theorem e7522 [Identities X] (x y z : X) : (b x (T (x*(K y z)) y)) = ((K x y)*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e2715 x y z)))) (e2704 x y (K y z)))
theorem e7523 [Identities X] (x y z u : X) : (b x (x*(a y z (K (b x u) x)))) = ((K (L x z y) u)*(K u x)) :=
  (Eq.trans (Eq.symm (e7521 x z y u)) (e7522 (L x z y) u x))
theorem e7524 [Identities X] (x y z u : X) : (b x (x*(a y z (K (b x u) x)))) = ((K x (L u z y))*(K u x)) :=
  (Eq.trans (e7523 x y z u) (congrArg (fun j : X => (j*(K u x))) (e7216 x z y u)))
theorem e7525 [Identities X] (x y z u : X) : (b x (x*(a y z (K (b x u) x)))) = (a y z (K u x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7524 x y z u))) (e7210 x u z y))
theorem e7526 [Identities X] (x y z u : X) : (a x y (K (b z u) z)) = (a x y (K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7525 z x y u)) (e9 z (a x y (K (b z u) z)))))
theorem e7527 [Identities X] (x y z u : X) : (a x y (K (z*u) z)) = (a x y (K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K j z))) (e9 z u))) (e7526 x y z (z*u))))
theorem e7528 [Identities X] (x y z u : X) : (a x y (K (z*u) u)) = (a x y (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e5463 z u)))) (e7527 x y u z))
theorem e7529 [Identities X] (x y z : X) : (a x y (K x z)) = (1:X) :=
  (e2736 (K x z) y x (e2511 x z y))
theorem e7530 [Identities X] (x y z : X) : (a x y (K (x*z) z)) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e7528 x y x z))) (e7529 x y z))
theorem e7531 [Identities X] (x y z : X) : (L (K (x*y) y) z x) = (K (x*y) y) :=
  (e265 x z (K (x*y) y) (e7530 x z y))
theorem e7532 [Identities X] (x y z u : X) : (x*(y*(K z (T u (x*y))))) = ((L (K z u) y x)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*j))) (Eq.symm (e2558 z u (x*y))))) (e3085 x y (K z u)))
theorem e7533 [Identities X] (x y z : X) : (x*(y*(K (x*z) (T z (x*y))))) = ((K (x*z) z)*(x*y)) :=
  (Eq.trans (e7532 x y (x*z) z) (congrArg (fun j : X => (j*(x*y))) (e7531 x z y)))
theorem e7534 [Identities X] (x y z : X) : (x*(y*(K (x*z) (T z y)))) = ((K (x*z) z)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*j))) (e7467 x z y))) (e7533 x y z))
theorem e7535 [Identities X] (x y z : X) : ((K (x*y) y)*(x*z)) = (x*((K (x*y) y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2557 z (x*y) y))) (e7534 x z y)))
theorem e7536 [Identities X] (x y z : X) : ((K (x*y) y)*(x*((K y x)*z))) = ((a y x y)*(x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) y)*j)) (e3474 y x z))) (e7455 x y (x*z)))
theorem e7537 [Identities X] (x y z : X) : (x*((K (x*y) y)*((K y x)*z))) = ((a y x y)*(x*z)) :=
  (Eq.trans (Eq.symm (e7535 x y ((K y x)*z))) (e7536 x y z))
theorem e7538 [Identities X] (x y z : X) : ((a x y x)*(y*z)) = (y*((a x y x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e7455 y x z))) (e7537 y x z)))
theorem e7539 [Identities X] (x y z : X) : (x*((a y x y)*(b x z))) = ((a y x y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a y x y)*j)) (e3 x z))) (e7538 y x (b x z))))
theorem e7540 [Identities X] (x y z u : X) : ((x*(a y z y))*u) = ((a y z y)*(x*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e5398 y z x))) (e7303 y z x u))
theorem e7541 [Identities X] (x y z : X) : ((x*(a y x y))*z) = (x*((a y x y)*z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7540 x y x z))) (e7538 y x z))
theorem e7542 [Identities X] (x y z u : X) : (x*(R (b x (b x (y*x))) z u)) = (T (x*(R (b x y) z u)) x) :=
  (Eq.symm (e25 x (x*(R (b x (b x (y*x))) z u)) (x*(R (b x y) z u)) (e1595 x x y z u)))
theorem e7543 [Identities X] (x y z u : X) : (T (x*(R (b x y) z u)) x) = (x*(R (b x (T y x)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R (b x j) z u))) (Eq.symm (e13 y x)))) (e7542 x y z u)))
theorem e7544 [Identities X] (x y z u : X) : (s (T (x*(R (b x y) z u)) x) x) = (R (s (T y x) x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (Eq.symm (e7543 x y z u)))) (e735 x (T y x) z u))
theorem e7545 [Identities X] (x y z u : X) : (R (s (T (x*y) x) x) z u) = (s (T (x*(R y z u)) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (x*(R j z u)) x) x)) (e9 x y))) (e7544 x (x*y) z u)))
theorem e7546 [Identities X] (x y z u : X) : (R (s (T (x*y) x) x) z u) = ((R y z u)*(a x (R y z u) x)) :=
  (Eq.trans (e7545 x y z u) (e7342 x (R y z u)))
theorem e7547 [Identities X] (x y z u : X) : ((R x y z)*(a u (R x y z) u)) = (R (x*(a u x u)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e7342 u x))) (e7546 u x y z)))
theorem e7548 [Identities X] (x y z u : X) : ((a x (R y z u) x)*(R y z u)) = (R (y*(a x y x)) z u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5398 x (R y z u) (R y z u)))) (e7547 y z u x))
theorem e7549 (x y z u : X) : (s ((x*(R y z u))*(z*u)) ((y*z)*u)) = (R x (R y z u) (z*u)) :=
  (Eq.symm (Eq.trans (e48 x (R y z u) (z*u)) (congrArg (fun j : X => (s ((x*(R y z u))*(z*u)) j)) (e72 y z u))))
theorem e7550 [Identities X] (x y z u w : X) : (s (((a x y x)*(R z u w))*(u*w)) ((z*u)*w)) = (a x y x) :=
  (Eq.trans (e7549 (a x y x) z u w) (e6368 x y (R z u w) (u*w)))
theorem e7551 [Identities X] (x y z u : X) : (s ((R (x*(a y x y)) z u)*(z*u)) ((x*z)*u)) = (a y (R x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*(z*u)) ((x*z)*u))) (e7548 y x z u))) (e7550 y (R x z u) x z u))
theorem e7552 [Identities X] (x y z u : X) : (s (((x*(a y x y))*z)*u) ((x*z)*u)) = (a y (R x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((x*z)*u))) (e72 (x*(a y x y)) z u))) (e7551 x y z u))
theorem e7553 [Identities X] (x y z u : X) : (s ((x*((a y x y)*z))*u) ((x*z)*u)) = (a y (R x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*u) ((x*z)*u))) (e7541 x y z))) (e7552 x y z u))
theorem e7554 [Identities X] (x y z u : X) : (s ((x*((a y x y)*(b x z)))*u) (z*u)) = (a y (R x (b x z) u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*((a y x y)*(b x z)))*u) (j*u))) (e3 x z))) (e7553 x y (b x z) u))
theorem e7555 [Identities X] (x y z u : X) : (a x (R y (b y z) u) x) = (s (((a x y x)*z)*u) (z*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*u) (z*u))) (e7539 y x z))) (e7554 y x z u)))
theorem e7556 [Identities X] (x y z u : X) : (a x (R y (b y z) u) x) = (R (a x y x) z u) :=
  (Eq.symm (Eq.trans (e48 (a x y x) z u) (Eq.symm (e7555 x y z u))))
theorem e7557 [Identities X] (x y z u : X) : (R (a x y x) (y*z) u) = (a x (R y z u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (R y j u) x)) (e9 y z))) (e7556 x y (y*z) u)))
theorem e7558 [Identities X] (x y z u : X) : (a x (R y z u) x) = (a x y x) :=
  (Eq.trans (Eq.symm (e7557 x y z u)) (e6368 x y (y*z) u))
theorem e7559 [Identities X] (x y z : X) : ((a x y x)*(T x z)) = (R (T x z) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x z))) (e5450 x z y))) (e4786 (T x z) y x))
theorem e7560 [Identities X] (x y z u w : X) : (R (T x y) (R z u w) x) = ((a x z x)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e7558 x z u w))) (e7559 x (R z u w) y)))
theorem e7561 [Identities X] (x y z u w : X) : (R (T x y) (R z u w) x) = (R (T x y) z x) :=
  (Eq.trans (Eq.symm (Eq.symm (e7560 x y z u w))) (e7559 x z y))
theorem e7562 [Identities X] (x y z : X) : (K (x*(T y z)) z) = (K (x*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e859 x y z))) (e2747 (x*y) (b z (s z (b (x*y) x))) z))
theorem e7563 [Identities X] (x y z u : X) : (K (x*(s y (R z u z))) z) = (K (x*(b (R z u z) y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) z)) (e6692 y z u))) (e7562 x (s y (R z u z)) z)))
theorem e7564 [Identities X] (x y z u : X) : (K (x*(s y (R z u z))) z) = (K (x*(s y (T z u))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) z)) (e5432 y z u))) (e3373 x (s y (T z u)) z (z*u)))
theorem e7565 [Identities X] (x y z u : X) : (K (x*(b (R y z y) u)) y) = (K (x*(s u (T y z))) y) :=
  (Eq.trans (Eq.symm (e7563 x u y z)) (e7564 x u y z))
theorem e7566 [Identities X] (x y z : X) : (K (x*(T y z)) y) = (K (y*x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e6025 x y z))) (e5463 x y))
theorem e7567 [Identities X] (x y z : X) : (K (x*(s y (T x z))) x) = (K y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e17 y (T x z)))) (e7566 (s y (T x z)) x z)))
theorem e7568 [Identities X] (x y z : X) : (K (x*(b (R x y x) z)) x) = (K z x) :=
  (Eq.trans (Eq.symm (Eq.symm (e7565 x x y z))) (e7567 x z y))
theorem e7569 [Identities X] (x y z : X) : (K ((R x y x)*z) x) = (K (x*z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) x)) (e9 (R x y x) z))) (e7568 x y ((R x y x)*z))))
theorem e7570 [Identities X] (x y z u : X) : (K ((R x y z)*u) x) = (K (u*(R x y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e2881 (R x y z) u))) (e5548 x y z u (u*(R x y z))))
theorem e7571 [Identities X] (x y z : X) : (K (x*(R y z y)) y) = (K (y*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7569 y z x)) (e7570 y z y x)))
theorem e7572 [Identities X] (x y z : X) : (T x (y*(R x z x))) = (s (1:X) (b x (K (x*y) x))) :=
  (Eq.trans (e2950 x (y*(R x z x))) (congrArg (fun j : X => (s (1:X) (b x j))) (e7571 y x z)))
theorem e7573 [Identities X] (x y z : X) : (T x (y*(R x z x))) = (T x (x*y)) :=
  (Eq.symm (Eq.trans (e2950 x (x*y)) (Eq.symm (e7572 x y z))))
theorem e7574 [Identities X] (x y z u : X) : (R (T x (y*(R x z u))) z u) = (T (R x z u) ((R x z u)*y)) :=
  (Eq.trans (e55 x (y*(R x z u)) z u) (e2674 (R x z u) y))
theorem e7575 [Identities X] (x y z : X) : (T x (y*(R x z x))) = (x*(K x (x*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7573 x y z))) (e2349 x (x*y)))
theorem e7576 [Identities X] (x y z : X) : (K x (y*(R x z x))) = (K x (x*y)) :=
  (e3144 x (y*(R x z x)) (K x (x*y)) (e7575 x y z))
theorem e7577 [Identities X] (x y z u : X) : (K x ((R x y z)*u)) = (K x (u*(R x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2881 u (R x y z)))) (e3976 x u y z ((R x y z)*u))))
theorem e7578 [Identities X] (x y z : X) : (K x ((R x y x)*z)) = (K x (x*z)) :=
  (Eq.trans (e7577 x y x z) (e7576 x z y))
theorem e7579 [Identities X] (x y z u : X) : (K (R x y x) ((R x z x)*u)) = (K x (x*u)) :=
  (Eq.trans (e2513 x y ((R x z x)*u)) (e7578 x z u))
theorem e7580 [Identities X] (x y z u w : X) : ((K x y)*((R z u w)*x)) = ((T x y)*(R (T z x) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e56 x z u w))) (e2577 x y (R (T z x) u w)))
theorem e7581 [Identities X] (x y : X) : (T x (T y (y*x))) = (T x (L y x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e619 y x))) (e1744 x (L y x y)))
theorem e7582 [Identities X] (x y : X) : (T x (T y (y*x))) = (T x y) :=
  (Eq.trans (e7581 x y) (e5357 x y))
theorem e7583 [Identities X] (x y z u : X) : ((T x (x*y))*(R (T y x) z u)) = ((R y z u)*(T x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (x*y))*(R j z u))) (e7582 y x))) (e56 (T x (x*y)) y z u))
theorem e7584 [Identities X] (x y z u : X) : ((K x (x*y))*((R y z u)*x)) = ((R y z u)*(T x (x*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7580 x (x*y) y z u))) (e7583 x y z u))
theorem e7585 [Identities X] (x y z u : X) : ((K (R x (R y z u) x) ((R x (R y z u) x)*y))*(T (x*(R y z u)) x)) = ((R y z u)*(T (R x (R y z u) x) ((R x (R y z u) x)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (R x (R y z u) x) ((R x (R y z u) x)*y))*j)) (e2315 (R y z u) x))) (e7584 (R x (R y z u) x) y z u))
theorem e7586 [Identities X] (x y z u : X) : ((R x y z)*(T (R u (R x y z) u) ((R u (R x y z) u)*x))) = ((K u (u*x))*(T (u*(R x y z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (u*(R x y z)) u))) (e7579 u (R x y z) (R x y z) x))) (e7585 u x y z)))
theorem e7587 [Identities X] (x y z u : X) : ((R x y z)*(T (R u (R x y z) u) ((R u (R x y z) u)*x))) = (T ((K u (u*x))*(u*(R x y z))) u) :=
  (Eq.symm (Eq.trans (e2887 u (u*x) (u*(R x y z))) (Eq.symm (e7586 x y z u))))
theorem e7588 [Identities X] (x y z u : X) : ((R x y z)*(T (R u (R x y z) u) ((R u (R x y z) u)*x))) = (T ((T u (u*x))*(R x y z)) u) :=
  (Eq.trans (e7587 x y z u) (congrArg (fun j : X => (T j u)) (e2577 u (u*x) (R x y z))))
theorem e7589 [Identities X] (x y z u : X) : (b x (T (x*(R (b x y) z u)) x)) = (R (b x (T y x)) z u) :=
  (e117 x (R (b x (T y x)) z u) (T (x*(R (b x y) z u)) x) (Eq.symm (e7543 x y z u)))
theorem e7590 [Identities X] (x y z : X) : (((T x y)*(b x z))*x) = ((T x y)*(T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e2768 x y z)))) (e2889 x y z))
theorem e7591 [Identities X] (x y z : X) : (x*(T ((T x y)*(b x z)) x)) = ((T x y)*(T z x)) :=
  (Eq.trans (e23 x ((T x y)*(b x z))) (e7590 x y z))
theorem e7592 [Identities X] (x y z : X) : (T ((T x y)*(b x z)) x) = ((T x y)*(b x (T z x))) :=
  (e2 x ((T x y)*(b x (T z x))) ((T x y)*(T z x)) (T ((T x y)*(b x z)) x) (e1779 x y (T z x)) (e7591 x y z))
theorem e7593 [Identities X] (x y z : X) : ((T x y)*(b x (T (x*z) x))) = (T ((T x y)*z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((T x y)*j) x)) (e9 x z))) (e7592 x y (x*z))))
theorem e7594 [Identities X] (x y z u w : X) : (T ((T x y)*(R (b x z) u w)) x) = ((T x y)*(R (b x (T z x)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e7589 x z u w))) (e7593 x y (R (b x z) u w))))
theorem e7595 [Identities X] (x y z u : X) : ((T x (x*y))*(R (b (T x (x*y)) (x*y)) z u)) = (T (x*(R y z u)) (x*y)) :=
  (Eq.trans (e7314 x (x*y) z u) (congrArg (fun j : X => (T (x*(R j z u)) (x*y))) (e9 x y)))
theorem e7596 [Identities X] (x y z u : X) : ((T x (x*y))*(R (b x (T (x*y) x)) z u)) = (T (x*(R y z u)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (x*y))*(R j z u))) (e3836 x (x*y)))) (e7595 x y z u))
theorem e7597 [Identities X] (x y z u : X) : (T ((T x (x*y))*(R (b x (x*y)) z u)) x) = (T (x*(R y z u)) (x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7594 x (x*y) (x*y) z u))) (e7596 x y z u))
theorem e7598 [Identities X] (x y z u : X) : (T ((T x (x*y))*(R y z u)) x) = (T (x*(R y z u)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((T x (x*y))*(R j z u)) x)) (e9 x y))) (e7597 x y z u))
theorem e7599 [Identities X] (x y z u : X) : ((R x y z)*(T (R u (R x y z) u) ((R u (R x y z) u)*x))) = (T (u*(R x y z)) (u*x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7588 x y z u))) (e7598 u x y z))
theorem e7600 [Identities X] (x y z u : X) : ((R x y z)*(R (T u (x*(R u (R x y z) u))) (R x y z) u)) = (T (u*(R x y z)) (u*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (Eq.symm (e7574 u x (R x y z) u)))) (e7599 x y z u))
theorem e7601 [Identities X] (x y z u : X) : ((R x y z)*(R (T u (u*x)) (R x y z) u)) = (T (u*(R x y z)) (u*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*(R j (R x y z) u))) (e7573 u x (R x y z)))) (e7600 x y z u))
theorem e7602 [Identities X] (x y z u : X) : ((R x y z)*(R (T u (x*u)) (R x y z) u)) = (T (u*(R x y z)) (u*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*(R j (R x y z) u))) (Eq.symm (e2674 u x)))) (e7601 x y z u))
theorem e7603 [Identities X] (x y z u : X) : ((R x y z)*(R (T u (x*u)) x u)) = (T (u*(R x y z)) (u*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e7561 u (x*u) x y z))) (e7602 x y z u))
theorem e7604 [Identities X] (x y z u : X) : (T (x*(R y z u)) (x*y)) = ((R y z u)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R y z u)*j)) (e137 x y))) (e7603 y z u x)))
theorem e7605 [Identities X] (x y z u : X) : (s (x*(R y z u)) ((R y z u)*(T x y))) = (K (x*y) (x*(R y z u))) :=
  (Eq.symm (Eq.trans (e3296 (x*y) (x*(R y z u))) (congrArg (fun j : X => (s (x*(R y z u)) j)) (e7604 x y z u))))
theorem e7606 [Identities X] (x y z : X) : (x*(y*z)) = (z*y) → (K z y) = x :=
  fun h1 => (e18 (K z y) (y*z) x (Eq.trans (e2881 z y) (Eq.symm h1)))
theorem e7607 [Identities X] (x y : X) : (K x ((s (1:X) x)*(y*x))) = (K x (L y x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5070 y x))) (e3794 x y x (b x (1:X))))
theorem e7608 [Identities X] (x y : X) : ((K x ((b x (1:X))*y))*y) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e4323 x y)))) (e4195 x y))
theorem e7609 [Identities X] (x y : X) : ((K x ((s (1:X) x)*y))*y) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e5069 x x y)))) (e7608 x y))
theorem e7610 [Identities X] (x y : X) : ((K x (L y x (b x (1:X))))*(y*x)) = (x*(s (y*x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (e7607 x y))) (e7609 x (y*x)))
theorem e7611 [Identities X] (x y : X) : ((K x (L y x (b x (1:X))))*(y*x)) = (x*y) :=
  (Eq.trans (e7610 x y) (congrArg (fun j : X => (x*j)) (e15 y x)))
theorem e7612 [Identities X] (x y : X) : (K x (L y x (b x (1:X)))) = (K x y) :=
  (Eq.symm (e7606 (K x (L y x (b x (1:X)))) y x (e7611 x y)))
theorem e7613 [Identities X] (x y z : X) : (K (R x (b x (1:X)) y) (L z x (b x (1:X)))) = (K x z) :=
  (Eq.trans (Eq.symm (Eq.symm (e5372 x y (L z x (b x (1:X)))))) (e7612 x z))
theorem e7614 [Identities X] (x y z u w v5 : X) : (K (R (T x y) z u) (L y w v5)) = (K (R x z u) (L y w v5)) :=
  (Eq.trans (e3980 x y z u (L y w v5)) (congrArg (fun j : X => (K (R x z u) j)) (e3575 y w v5)))
theorem e7615 [Identities X] (x y z : X) : (K x ((b y (1:X))*(y*z))) = (K x (L z y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e601 y z))) (e3219 x y (L z y (b y (1:X)))))
theorem e7616 [Identities X] (x y : X) : (b (s (1:X) x) (L y x (b x (1:X)))) = (x*y) :=
  (e117 (s (1:X) x) (x*y) (L y x (b x (1:X))) (e2066 x y))
theorem e7617 [Identities X] (x y : X) : (b (T x (b x y)) (x*(s y x))) = (b x y) :=
  (e117 (T x (b x y)) (b x y) (x*(s y x)) (e2133 x y))
theorem e7618 [Identities X] (x y : X) : (b (T x (b x (b y x))) (b y (T x (b y (1:X))))) = (b x (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (b x (b y x))) j)) (Eq.symm (e2158 y x)))) (e7617 x (b y x)))
theorem e7619 [Identities X] (x y : X) : (b (T x (b y (1:X))) (b y (T x (b y (1:X))))) = (b x (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b y (T x (b y (1:X)))))) (e1734 x y))) (e7618 x y))
theorem e7620 [Identities X] (x y : X) : (b (T (L x y (b y (1:X))) (b (s (1:X) y) (1:X))) (b (s (1:X) y) (T (L x y (b y (1:X))) (b (s (1:X) y) (1:X))))) = (b (L x y (b y (1:X))) (y*x)) :=
  (Eq.trans (e7619 (L x y (b y (1:X))) (s (1:X) y)) (congrArg (fun j : X => (b (L x y (b y (1:X))) j)) (e7616 y x)))
theorem e7621 [Identities X] (x y : X) : (b (T (L x y (b y (1:X))) y) (b (s (1:X) y) (T (L x y (b y (1:X))) (b (s (1:X) y) (1:X))))) = (b (L x y (b y (1:X))) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (L x y (b y (1:X))) j) (b (s (1:X) y) (T (L x y (b y (1:X))) (b (s (1:X) y) (1:X)))))) (e97 (1:X) y))) (e7620 x y))
theorem e7622 [Identities X] (x y : X) : (b (L (T x y) y (b y (1:X))) (b (s (1:X) y) (T (L x y (b y (1:X))) (b (s (1:X) y) (1:X))))) = (b (L x y (b y (1:X))) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (s (1:X) y) (T (L x y (b y (1:X))) (b (s (1:X) y) (1:X)))))) (Eq.symm (e41 x y y (b y (1:X)))))) (e7621 x y))
theorem e7623 [Identities X] (x y : X) : (b ((s (1:X) x)*(y*x)) (b (s (1:X) x) (T (L y x (b x (1:X))) (b (s (1:X) x) (1:X))))) = (b (L y x (b x (1:X))) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (s (1:X) x) (T (L y x (b x (1:X))) (b (s (1:X) x) (1:X)))))) (e5070 y x))) (e7622 y x))
theorem e7624 [Identities X] (x y : X) : (b ((s (1:X) x)*(y*x)) (b (s (1:X) x) (T (L y x (b x (1:X))) x))) = (b (L y x (b x (1:X))) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (1:X) x)*(y*x)) (b (s (1:X) x) (T (L y x (b x (1:X))) j)))) (e97 (1:X) x))) (e7623 x y))
theorem e7625 [Identities X] (x y : X) : (b ((s (1:X) x)*(y*x)) (b (s (1:X) x) (L (T y x) x (b x (1:X))))) = (b (L y x (b x (1:X))) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (1:X) x)*(y*x)) (b (s (1:X) x) j))) (Eq.symm (e41 y x x (b x (1:X)))))) (e7624 x y))
theorem e7626 [Identities X] (x y : X) : (b ((s (1:X) x)*(y*x)) (b (s (1:X) x) ((s (1:X) x)*(y*x)))) = (b (L y x (b x (1:X))) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (1:X) x)*(y*x)) (b (s (1:X) x) j))) (e5070 y x))) (e7625 x y))
theorem e7627 [Identities X] (x y : X) : (b ((s (1:X) x)*(y*x)) (y*x)) = (b (L y x (b x (1:X))) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (1:X) x)*(y*x)) j)) (e9 (s (1:X) x) (y*x)))) (e7626 x y))
theorem e7628 [Identities X] (x y : X) : (R (T (s (1:X) x) (x*y)) x y) = (b (x*y) y) :=
  (Eq.trans (Eq.symm (e481 y x (x*y))) (e43 y (x*y)))
theorem e7629 [Identities X] (x y z u : X) : (b (R (T (s (1:X) (s (1:X) x)) y) z u) (1:X)) = (s (1:X) (R (T x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j z u) (1:X))) (e1124 x y))) (e1523 (T x y) z u))
theorem e7630 [Identities X] (x y : X) : (s (1:X) (R (T x ((s (1:X) x)*y)) (s (1:X) x) y)) = (b (b ((s (1:X) x)*y) y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e7628 (s (1:X) x) y))) (e7629 x ((s (1:X) x)*y) (s (1:X) x) y)))
theorem e7631 [Identities X] (x y : X) : (s (1:X) (R (T x ((s (1:X) x)*y)) (b x (1:X)) y)) = (b (b ((s (1:X) x)*y) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e6945 (T x ((s (1:X) x)*y)) x y))) (e7630 x y))
theorem e7632 [Identities X] (x y : X) : (s (1:X) (R (T x ((b x (1:X))*y)) (b x (1:X)) y)) = (b (b ((s (1:X) x)*y) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (R j (b x (1:X)) y))) (e2052 x y))) (e7631 x y))
theorem e7633 [Identities X] (x y : X) : (b (b ((s (1:X) x)*(y*x)) (y*x)) (1:X)) = (s (1:X) (R (T x y) (b x (1:X)) (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (R j (b x (1:X)) (y*x)))) (e2104 x y))) (e7632 x (y*x))))
theorem e7634 [Identities X] (x y : X) : (s (1:X) (R (T x y) (b x (1:X)) (y*x))) = (b (b (L y x (b x (1:X))) (x*y)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e7627 x y))) (e7633 x y)))
theorem e7635 [Identities X] (x y : X) : (b (b (b (L x y (b y (1:X))) (y*x)) (1:X)) (1:X)) = (R (T y x) (b y (1:X)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e7634 y x))) (e97 (1:X) (R (T y x) (b y (1:X)) (x*y))))
theorem e7636 [Identities X] (x y : X) : (b (b (b (L x y (b y (1:X))) (y*x)) (1:X)) (1:X)) = (b ((b y (1:X))*(y*x)) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b j (y*x)) (1:X)) (1:X))) (e2066 y x))) (e2113 y (y*x)))
theorem e7637 [Identities X] (x y : X) : (b ((b x (1:X))*(x*y)) (x*y)) = (R (T x y) (b x (1:X)) (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7635 y x)) (e7636 y x)))
theorem e7638 [Identities X] (x y z u : X) : (K x (R (T y z) (b y (1:X)) u)) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5039 x y z (1:X) u))) (e5371 (K x (T y z)) u))
theorem e7639 [Identities X] (x y z u : X) : (K x (R (T y z) (b y (1:X)) u)) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e7638 x y z u))) (e2558 x y z))
theorem e7640 [Identities X] (x y z : X) : (T (K x y) (x*z)) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3370 x y z)) (e2558 x y (x*z))))
theorem e7641 [Identities X] (x y z : X) : (T (K x y) (z*x)) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3365 x y z)) (e2558 x y (z*x))))
theorem e7642 [Identities X] (x y z : X) : (T (K x y) (z*x)) = (T (K x y) (x*z)) :=
  (Eq.trans (e7641 x y z) (Eq.symm (e7640 x y z)))
theorem e7643 [Identities X] (x y z : X) : (T (K x y) ((b x z)*x)) = (T (K x y) z) :=
  (Eq.trans (e7642 x y (b x z)) (congrArg (fun j : X => (T (K x y) j)) (e3 x z)))
theorem e7644 [Identities X] (x y z : X) : (T (K x y) (z*x)) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e7641 x y z))) (e2558 x y z))
theorem e7645 [Identities X] (x y z : X) : (T (K x y) (b x z)) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7643 x y z)) (e7644 x y (b x z))))
theorem e7646 [Identities X] (x y z : X) : ((T (K x y) z)*(z*x)) = (z*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*x))) (e2558 x y z))) (e2760 x y z))
theorem e7647 [Identities X] (x y z : X) : ((T (K x y) z)*((b x z)*x)) = ((b x z)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b x z)*x))) (e7645 x y z))) (e7646 x y (b x z)))
theorem e7648 [Identities X] (x y z u : X) : ((K x y)*((K y z)*((K y x)*u))) = ((K y z)*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y z)*j)) (e2615 x y u))) (e6148 y z x ((K y x)*u))))
theorem e7649 [Identities X] (x y z u : X) : (s ((K x y)*z) ((K x u)*z)) = ((K u x)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((K x u)*z))) (e7648 u x y z))) (e6275 u x y ((K x u)*z)))
theorem e7650 [Identities X] (x y z : X) : (s x ((K (b y x) z)*(y*(s x y)))) = ((K z (b y x))*(K (b y x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((K (b y x) z)*(y*(s x y))))) (e4545 y x))) (e7649 (b y x) y (y*(s x y)) z))
theorem e7651 [Identities X] (x y z : X) : (s x ((K (b ((b y (1:X))*x) x) z)*(((b y (1:X))*x)*(R y (b y (1:X)) x)))) = ((K z (b ((b y (1:X))*x) x))*(K (b ((b y (1:X))*x) x) ((b y (1:X))*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x ((K (b ((b y (1:X))*x) x) z)*(((b y (1:X))*x)*j)))) (Eq.symm (e2073 y x)))) (e7650 x ((b y (1:X))*x) z))
theorem e7652 [Identities X] (x y z : X) : (s x ((T (K y z) x)*(((b y (1:X))*x)*(R y (b y (1:X)) x)))) = ((K z (b ((b y (1:X))*x) x))*(K (b ((b y (1:X))*x) x) ((b y (1:X))*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*(((b y (1:X))*x)*(R y (b y (1:X)) x))))) (e4386 y x z))) (e7651 x y z))
theorem e7653 [Identities X] (x y z : X) : ((K x (b ((b y (1:X))*z) z))*(K (b ((b y (1:X))*z) z) ((b y (1:X))*z))) = (s z ((T (K y x) z)*((b y z)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s z ((T (K y x) z)*j))) (e2089 y z))) (e7652 z y x)))
theorem e7654 [Identities X] (x y z : X) : ((K x (b ((b y (1:X))*z) z))*(K (b ((b y (1:X))*z) z) ((b y (1:X))*z))) = (s z ((b y z)*(T y x))) :=
  (Eq.trans (e7653 x y z) (congrArg (fun j : X => (s z j)) (e7647 y x z)))
theorem e7655 [Identities X] (x y z : X) : ((K x (b ((b y (1:X))*(y*z)) (y*z)))*(K (b ((b y (1:X))*(y*z)) (y*z)) ((b y (1:X))*(y*z)))) = (s (y*z) (z*(T y x))) :=
  (Eq.trans (e7654 x y (y*z)) (congrArg (fun j : X => (s (y*z) (j*(T y x)))) (e9 y z)))
theorem e7656 [Identities X] (x y z : X) : ((K x (R (T y z) (b y (1:X)) (z*y)))*(K (b ((b y (1:X))*(y*z)) (y*z)) ((b y (1:X))*(y*z)))) = (s (y*z) (z*(T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(K (b ((b y (1:X))*(y*z)) (y*z)) ((b y (1:X))*(y*z))))) (e7637 y z))) (e7655 x y z))
theorem e7657 [Identities X] (x y z : X) : ((T (K x y) z)*(K (b ((b y (1:X))*(y*z)) (y*z)) ((b y (1:X))*(y*z)))) = (s (y*z) (z*(T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b ((b y (1:X))*(y*z)) (y*z)) ((b y (1:X))*(y*z))))) (e7639 x y z (z*y)))) (e7656 x y z))
theorem e7658 [Identities X] (x y z : X) : ((T (K x y) z)*(K (R (T y z) (b y (1:X)) (z*y)) ((b y (1:X))*(y*z)))) = (s (y*z) (z*(T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K x y) z)*(K j ((b y (1:X))*(y*z))))) (e7637 y z))) (e7657 x y z))
theorem e7659 [Identities X] (x y z : X) : ((T (K x y) z)*(K (R (T y z) (b y (1:X)) (z*y)) (L z y (b y (1:X))))) = (s (y*z) (z*(T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K x y) z)*j)) (e7615 (R (T y z) (b y (1:X)) (z*y)) y z))) (e7658 x y z))
theorem e7660 [Identities X] (x y z : X) : ((T (K x y) z)*(K (R y (b y (1:X)) (z*y)) (L z y (b y (1:X))))) = (s (y*z) (z*(T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K x y) z)*j)) (e7614 y z (b y (1:X)) (z*y) y (b y (1:X))))) (e7659 x y z))
theorem e7661 [Identities X] (x y z : X) : (s (x*y) (y*(T x z))) = ((T (K z x) y)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K z x) y)*j)) (e7613 x (y*x) y))) (e7660 z x y)))
theorem e7662 [Identities X] (x y z : X) : (s (x*y) (y*(T x z))) = (T ((K z x)*(K x y)) y) :=
  (Eq.symm (Eq.trans (e3548 (K z x) x y) (Eq.symm (e7661 x y z))))
theorem e7663 [Identities X] (x y z u : X) : (T ((K x y)*(K y (R x z u))) (R x z u)) = (K (y*x) (y*(R x z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7605 y x z u)) (e7662 y (R x z u) x)))
theorem e7664 [Identities X] (x y z u : X) : (T (a (K x y) (z*y) u) (R y z u)) = (K (x*y) (x*(R y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (R y z u))) (e7453 y x z u))) (e7663 y x z u))
theorem e7665 (x y z : X) : (b ((R x y z)*y) ((x*y)*z)) = (L z y (R x y z)) :=
  (Eq.symm (Eq.trans (e30 z y (R x y z)) (congrArg (fun j : X => (b ((R x y z)*y) j)) (e72 x y z))))
theorem e7666 [Identities X] (x y z u w v5 : X) : (L x (K y z) (R ((K u y)*(R (K y u) w v5)) (K y z) x)) = (b (((K u y)*(R (K y u) w v5))*(K y z)) ((((K u y)*(R (K y u) w v5))*(K y z))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(K y z)) ((((K u y)*(R (K y u) w v5))*(K y z))*x))) (e7366 u y w v5 z x))) (e7665 ((K u y)*(R (K y u) w v5)) (K y z) x)))
theorem e7667 [Identities X] (x y z u w v5 : X) : (L x (K y z) (R ((K u y)*(R (K y u) w v5)) (K y z) x)) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e7666 x y z u w v5))) (e9 (((K u y)*(R (K y u) w v5))*(K y z)) x))
theorem e7668 [Identities X] (x y z u w v5 : X) : (L x (K y z) ((K u y)*(R (K y u) w v5))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (K y z) j)) (e7366 u y w v5 z x))) (e7667 x y z u w v5))
theorem e7669 [Identities X] (x y z u w v5 : X) : (L x (K y z) (a (K y u) w v5)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (K y z) j)) (e7452 u y w v5))) (e7668 x y z u w v5))
theorem e7670 [Identities X] (x y z u w v5 : X) : (((a (K x y) z u)*(K x w))*v5) = ((a (K x y) z u)*((K x w)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((a (K x y) z u)*(K x w))*j)) (e7669 v5 x w y z u))) (e37 (a (K x y) z u) (K x w) v5))
theorem e7671 [Identities X] (x y z u : X) : ((K x y)*(a (K x y) z u)) = (R (K x y) z u) :=
  (e2616 y x (R (K x y) z u) (a (K x y) z u) (e7452 y x z u))
theorem e7672 [Identities X] (x y z u w : X) : ((K x y)*(a (K x z) u w)) = ((a (K x z) u w)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j y)*(a (K x z) u w))) (e4585 x z u w))) (e2933 x (a (K x z) u w) y))
theorem e7673 [Identities X] (x y z u : X) : (T (K x y) (b (K z y) u)) = ((K x y)*(K x (K y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(K x j))) (e6599 y z u))) (e2584 x y (b (K z y) u))))
theorem e7674 [Identities X] (x y z u : X) : (T (K x y) (b (K z y) u)) = (T (K x y) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e7673 x y z u))) (e2584 x y u))
theorem e7675 [Identities X] (x y z : X) : ((K x (K y z))*(K x y)) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2584 x y z)) (e2722 x y (K y z))))
theorem e7676 [Identities X] (x y z u : X) : (T (K x y) (T z (K y u))) = ((K x (K y z))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(K x y))) (e2723 y z u))) (e7675 x y (T z (K y u)))))
theorem e7677 [Identities X] (x y z u : X) : (T (K x y) (T z (K y u))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e7676 x y z u))) (e7675 x y z))
theorem e7678 [Identities X] (x y z u : X) : (T (K x y) (s z (K u y))) = (T (K x y) (b (K u y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e2718 u y z))) (e7677 x y (b (K u y) z) u))
theorem e7679 [Identities X] (x y z u : X) : (T (K x y) (s z (K u y))) = (T (K x y) z) :=
  (Eq.trans (e7678 x y z u) (e7674 x y u z))
theorem e7680 [Identities X] (x y z u : X) : (T (K x y) (z*(K y u))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e2795 z u y))) (e7679 x y z u))
theorem e7681 [Identities X] (x y z : X) : (R x y (K y z)) = x :=
  (e830 x y (K y z) x (e2441 x y z))
theorem e7682 [Identities X] (x y z u w : X) : (R x ((K y z)*u) (K u (K y w))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x ((K y z)*u) j)) (e2750 y z u w))) (e7681 x ((K y z)*u) (K y w)))
theorem e7683 [Identities X] (x y z u w : X) : (R x (K y z) (T u (K y w))) = (R x (K y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e7682 (R x (K y z) u) y z u w)) (e4266 x (K y z) u (K y w))))
theorem e7684 [Identities X] (x y z : X) : ((x*y)*(z*(K y z))) = ((x*(T y z))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e2442 x y z))) (e2468 (x*y) y z)))
theorem e7685 [Identities X] (x y z : X) : (s ((x*y)*(z*(K y z))) ((T y z)*z)) = (R x y (z*(K y z))) :=
  (Eq.symm (Eq.trans (e48 x y (z*(K y z))) (congrArg (fun j : X => (s ((x*y)*(z*(K y z))) j)) (e4901 y z))))
theorem e7686 [Identities X] (x y z : X) : (s ((x*(T y z))*z) ((T y z)*z)) = (R x y (z*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((T y z)*z))) (e7684 x y z))) (e7685 x y z))
theorem e7687 [Identities X] (x y z : X) : (R x y (z*(K y z))) = (R x (T y z) z) :=
  (Eq.symm (Eq.trans (e48 x (T y z) z) (e7686 x y z)))
theorem e7688 [Identities X] (x y z u : X) : (R x (T (K y z) u) u) = (R x (K y z) (T u (K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (K y z) j)) (e3684 u y z))) (e7687 x (K y z) u)))
theorem e7689 [Identities X] (x y z u : X) : (R x (T (K y z) u) u) = (R x (K y z) u) :=
  (Eq.trans (e7688 x y z u) (e7683 x y z u z))
theorem e7690 [Identities X] (x y z u w : X) : (R x (T (K y z) u) (u*(K z w))) = (R x (K y z) (u*(K z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (u*(K z w)))) (e7680 y z u w))) (e7689 x y z (u*(K z w))))
theorem e7691 [Identities X] (x y z u w : X) : (R x (K y (T z u)) (u*(K z w))) = (R x (K y z) (u*(K z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (u*(K z w)))) (Eq.symm (e2558 y z u)))) (e7690 x y z u w))
theorem e7692 [Identities X] (x y z u : X) : ((R x (K y z) ((K z y)*u))*u) = ((x*(K y z))*((K z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (K y z) ((K z y)*u))*j)) (e2615 y z u))) (e72 x (K y z) ((K z y)*u)))
theorem e7693 [Identities X] (x y z u : X) : ((x*(K (T y z) u))*((K u (T y z))*z)) = ((R x (K (T y z) u) (z*(K u y)))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (K (T y z) u) j)*z)) (e2595 u y z))) (e7692 x (T y z) u z)))
theorem e7694 [Identities X] (x y z u : X) : ((x*(K (T y z) u))*((K u (T y z))*z)) = ((R x (K y (T u z)) (z*(K u y)))*z) :=
  (Eq.trans (e7693 x y z u) (congrArg (fun j : X => ((R x j (z*(K u y)))*z)) (e2562 y z u)))
theorem e7695 [Identities X] (x y z u : X) : ((x*(K (T y z) u))*((K u (T y z))*z)) = ((R x (K y u) (z*(K u y)))*z) :=
  (Eq.trans (e7694 x y z u) (congrArg (fun j : X => (j*z)) (e7691 x y u z y)))
theorem e7696 [Identities X] (x y z : X) : (T ((K x y)*z) (K y x)) = (z*(K x y)) :=
  (Eq.trans (Eq.symm (e2623 ((K x y)*z) x y)) (e5271 x y z))
theorem e7697 [Identities X] (x y z u : X) : ((R x (K y z) ((K z y)*u))*u) = ((x*(K y z))*(b (K y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (K y z) j)*u)) (e2524 y z u))) (e639 x (K y z) u))
theorem e7698 [Identities X] (x y z u w : X) : ((R x (K y z) (T ((K z y)*u) (K y w)))*u) = ((x*(K y z))*(b (K y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (Eq.symm (e7683 x y z ((K z y)*u) w)))) (e7697 x y z u))
theorem e7699 [Identities X] (x y z u : X) : ((R x (K y z) (u*(K z y)))*u) = ((x*(K y z))*(b (K y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (K y z) j)*u)) (e7696 z y u))) (e7698 x y z u z))
theorem e7700 [Identities X] (x y z u : X) : ((R x (K y z) (u*(K z y)))*u) = ((x*(K y z))*((K z y)*u)) :=
  (Eq.trans (e7699 x y z u) (congrArg (fun j : X => ((x*(K y z))*j)) (e2524 y z u)))
theorem e7701 [Identities X] (x y z u : X) : ((x*(K (T y z) u))*((K u (T y z))*z)) = ((x*(K y u))*((K u y)*z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7695 x y z u))) (e7700 x y u z))
theorem e7702 [Identities X] (x y z u : X) : ((x*(K y (T z u)))*((K z (T y u))*u)) = ((x*(K y z))*((K z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*((K z (T y u))*u))) (e2562 y u z))) (e7701 x y u z))
theorem e7703 [Identities X] (x y z u : X) : ((x*(K y (T z u)))*(u*(K z y))) = ((x*(K y z))*((K z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y (T z u)))*j)) (e2595 z y u))) (e7702 x y z u))
theorem e7704 [Identities X] (x y z u w v5 : X) : (((K x (T y z))*(a (K x u) w v5))*(z*(K y x))) = (((a (K x u) w v5)*(K x y))*((K y x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(K y x)))) (Eq.symm (e7672 x (T y z) u w v5)))) (e7703 (a (K x u) w v5) x y z))
theorem e7705 [Identities X] (x y z u w : X) : (((a (K x (T y z)) u w)*(K x y))*((K y x)*z)) = ((R (K x (T y z)) u w)*(z*(K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(K y x)))) (e7671 x (T y z) u w))) (e7704 x y z (T y z) u w)))
theorem e7706 [Identities X] (x y z u : X) : ((R (K x y) z u)*(K y x)) = (a (K x y) z u) :=
  (Eq.trans (e4818 x y z u x) (e7452 y x z u))
theorem e7707 [Identities X] (x y z u w : X) : ((R (K x (T y z)) u w)*z) = (z*(R (K x y) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*(R j u w))) (e2594 x y z))) (e56 z (K x (T y z)) u w)))
theorem e7708 [Identities X] (x y z u w v5 : X) : ((R (K x (T y z)) u w)*(z*(K y v5))) = ((z*(K y v5))*(R (K x y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R (K x j) u w)*(z*(K y v5)))) (e2651 y z v5))) (e7707 x y (z*(K y v5)) u w))
theorem e7709 [Identities X] (x y z u w : X) : ((R (K x y) z u)*(K w x)) = ((K w x)*(R (K x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K w x)*(R j z u))) (e2719 x y w))) (e56 (K w x) (K x y) z u)))
theorem e7710 [Identities X] (x y z u w v5 : X) : ((x*(K y z))*(R (K z u) w v5)) = (x*((R (K z u) w v5)*(K y z))) :=
  (Eq.trans (e4830 x y z u w v5) (congrArg (fun j : X => (x*j)) (Eq.symm (e7709 z u w v5 y))))
theorem e7711 [Identities X] (x y z u w : X) : ((R (K x (T y z)) u w)*(z*(K y x))) = (z*((R (K x y) u w)*(K y x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7708 x y z u w x))) (e7710 z y x y u w))
theorem e7712 [Identities X] (x y z u w : X) : ((R (K x (T y z)) u w)*(z*(K y x))) = (z*(a (K x y) u w)) :=
  (Eq.trans (e7711 x y z u w) (congrArg (fun j : X => (z*j)) (e7706 x y u w)))
theorem e7713 [Identities X] (x y z u w : X) : (((a (K x (T y z)) u w)*(K x y))*((K y x)*z)) = (z*(a (K x y) u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7705 x y z u w))) (e7712 x y z u w))
theorem e7714 [Identities X] (x y z u w : X) : ((a (K x (T y z)) u w)*((K x y)*((K y x)*z))) = (z*(a (K x y) u w)) :=
  (Eq.trans (Eq.symm (e7670 x (T y z) u w y ((K y x)*z))) (e7713 x y z u w))
theorem e7715 [Identities X] (x y z u w : X) : ((a (K x (T y z)) u w)*z) = (z*(a (K x y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (K x (T y z)) u w)*j)) (e2615 x y z))) (e7714 x y z u w))
theorem e7716 [Identities X] (x y z u w : X) : (x*(a (K y (T z x)) u w)) = ((a (K y z) u w)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a j u w)*x)) (e3181 y z x))) (e7715 y (T z x) x u w)))
theorem e7717 [Identities X] (x y z u w : X) : (a (K x (T y z)) u w) = (T (a (K x y) u w) z) :=
  (Eq.symm (e25 z (a (K x (T y z)) u w) (a (K x y) u w) (e7716 z x y u w)))
theorem e7718 [Identities X] (x y z u : X) : (K (x*y) (x*(R y z u))) = (a (K x (T y (R y z u))) (z*y) u) :=
  (Eq.symm (Eq.trans (e7717 x y (R y z u) (z*y) u) (e7664 x y z u)))
theorem e7719 [Identities X] (x y z u : X) : (K (x*y) (x*(R y z u))) = (a (K x y) (z*y) u) :=
  (Eq.trans (e7718 x y z u) (congrArg (fun j : X => (a (K x j) (z*y) u)) (e5551 y z u)))
theorem e7720 [Identities X] (x y z u : X) : (K x ((s x y)*(R y z u))) = (a (K (s x y) y) (z*y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j ((s x y)*(R y z u)))) (e17 x y))) (e7719 (s x y) y z u))
theorem e7721 [Identities X] (x y z : X) : ((K (b x y) x)*((s y x)*z)) = ((b x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x y) x)*((s j x)*z))) (e3 x y))) (e2618 (b x y) x z))
theorem e7722 [Identities X] (x y z : X) : (K x ((s x y)*z)) = (K x ((b y x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7721 y x z))) (e3925 x y ((s x y)*z))))
theorem e7723 [Identities X] (x y z u : X) : (K x ((b y x)*(R y z u))) = (a (K (s x y) y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e7720 x y z u)) (e7722 x y (R y z u))))
theorem e7724 [Identities X] (x y z : X) : (K x (T (y*z) (b y (1:X)))) = (K x (T (y*z) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e5832 y z)))) (e2839 x (y*z) z))
theorem e7725 [Identities X] (x y z : X) : (K x (T (y*z) z)) = (K x (T (y*z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3362 x (y*z) y)) (e7724 x y z)))
theorem e7726 [Identities X] (x y z : X) : (K x (T (y*(b z x)) z)) = (K x (T (y*(b z x)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7725 x y (b z x))) (e3368 x (y*(b z x)) z)))
theorem e7727 [Identities X] (x y z : X) : (K x (T (y*(b z x)) z)) = (K x ((b z x)*y)) :=
  (Eq.trans (e7726 x y z) (e4754 x y (b z x)))
theorem e7728 [Identities X] (x y z : X) : (T (K x (b y (z*x))) y) = (K x (b (s y z) x)) :=
  (Eq.trans (e6894 x y (z*x)) (e6428 x z y))
theorem e7729 [Identities X] (x y z u : X) : ((K x y)*(K y (K z (T x u)))) = (T (K x y) (T z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(K y j))) (e2562 z u x))) (e6167 x y (T z u)))
theorem e7730 [Identities X] (x y z u : X) : ((K x y)*(K y (K z (T x (x*u))))) = (T (K x y) (T z (u*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(K y (K z j)))) (e2674 x u))) (e7729 x y z (u*x)))
theorem e7731 [Identities X] (x y z u : X) : (T (K x y) (T z (u*x))) = (T (K x y) (T z (x*u))) :=
  (Eq.trans (Eq.symm (e7730 x y z u)) (e7729 x y z (x*u)))
theorem e7732 [Identities X] (x y z : X) : (T (K x y) (K z y)) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z y))) (e1299 x y z))) (e2720 (K x y) y z))
theorem e7733 [Identities X] (x y z : X) : (T (T x (K y z)) y) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2580 y x z))) (e64 y x (T y z)))
theorem e7734 [Identities X] (x y z : X) : (T (K x y) (T z y)) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e7732 x y z))) (e7733 (K x y) z y)))
theorem e7735 [Identities X] (x y z : X) : (T (K x (b y z)) (T y z)) = (T (K x (b y z)) y) :=
  (Eq.trans (Eq.symm (e2495 (K x (b y z)) y z)) (e7734 x (b y z) y))
theorem e7736 [Identities X] (x y z : X) : (T (K x (b y (z*x))) (T y (x*z))) = (T (K x (b y (z*x))) y) :=
  (Eq.trans (Eq.symm (e7731 x (b y (z*x)) y z)) (e7735 x y (z*x)))
theorem e7737 [Identities X] (x y z : X) : (b (K x (K y z)) (K y x)) = (T (K y x) z) :=
  (Eq.symm (Eq.trans (e5982 (K y x) z) (congrArg (fun j : X => (b j (K y x))) (e2585 z y x))))
theorem e7738 [Identities X] (x y z u : X) : (b (K x (K y (T z u))) (K y x)) = (T (K y x) (T z (b y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x j) (K y x))) (e3369 y z u))) (e7737 x y (T z (b y u))))
theorem e7739 [Identities X] (x y z u : X) : (T (K x y) (T z (b x u))) = (T (K x y) (T z u)) :=
  (Eq.trans (Eq.symm (e7738 y x z u)) (e7737 y x (T z u)))
theorem e7740 [Identities X] (x y z u : X) : (T (K x y) (T z (x*u))) = (T (K x y) (T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) (T z j))) (e9 x u))) (e7739 x y z (x*u))))
theorem e7741 [Identities X] (x y z : X) : (T (K x (b y (z*x))) (T y z)) = (T (K x (b y (z*x))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e7736 x y z)) (e7740 x (b y (z*x)) y z)))
theorem e7742 [Identities X] (x y z : X) : (K x (T (b y (z*x)) (T y z))) = (T (K x (b y (z*x))) y) :=
  (Eq.trans (e2558 x (b y (z*x)) (T y z)) (e7741 x y z))
theorem e7743 [Identities X] (x y z : X) : (K x (T (b y (z*x)) (T y z))) = (K x (b (s y z) x)) :=
  (Eq.trans (e7742 x y z) (e7728 x y z))
theorem e7744 [Identities X] (x y : X) : (K x (x*(b y (1:X)))) = (b x (T x (b y x))) :=
  (Eq.trans (e2348 x (x*(b y (1:X)))) (congrArg (fun j : X => (b x j)) (e4258 x y)))
theorem e7745 [Identities X] (x y : X) : (K x (x*(b y (1:X)))) = (K x (b y x)) :=
  (Eq.symm (Eq.trans (e2348 x (b y x)) (Eq.symm (e7744 x y))))
theorem e7746 [Identities X] (x y : X) : (K x (b (b y (1:X)) x)) = (K x (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4757 x x y)) (e7745 x (b y (1:X)))))
theorem e7747 [Identities X] (x y z u : X) : (K x (b (b (R y z u) y) x)) = (K x (x*(b y (R y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (e5742 y z u))) (e7746 x (b y (R y z u))))
theorem e7748 [Identities X] (x y z u : X) : (K x (b (s y (R y z u)) x)) = (K x (x*(b y (R y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (Eq.symm (e6730 y z u)))) (e7747 x y z u))
theorem e7749 [Identities X] (x y z u : X) : (K x (T (b y ((R y z u)*x)) (T y (R y z u)))) = (K x (x*(b y (R y z u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7743 x y (R y z u)))) (e7748 x y z u))
theorem e7750 [Identities X] (x y z u : X) : (K x (T ((R y z u)*(b y x)) (T y (R y z u)))) = (K x (x*(b y (R y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (T y (R y z u))))) (e1355 y z u x))) (e7749 x y z u))
theorem e7751 [Identities X] (x y z u : X) : (K x (T ((R y z u)*(b y x)) y)) = (K x (x*(b y (R y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T ((R y z u)*(b y x)) j))) (e5551 y z u))) (e7750 x y z u))
theorem e7752 [Identities X] (x y z u : X) : (K x ((b y x)*(R y z u))) = (K x (x*(b y (R y z u)))) :=
  (Eq.trans (Eq.symm (e7727 x (R y z u) y)) (e7751 x y z u))
theorem e7753 [Identities X] (x y z u : X) : (K x (x*(b y (R y z u)))) = (a (K (s x y) y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e7723 x y z u)) (e7752 x y z u)))
theorem e7754 [Identities X] (x y z u : X) : (K x (x*(b y (R y z u)))) = (a (K (b y x) y) (z*y) u) :=
  (Eq.trans (e7753 x y z u) (congrArg (fun j : X => (a j (z*y) u)) (e4081 x y)))
theorem e7755 [Identities X] (x y z u : X) : (K x (x*(b y (R y z u)))) = (a (K x y) (z*y) u) :=
  (Eq.trans (e7754 x y z u) (e7362 y x (z*y) u))
theorem e7756 [Identities X] (x y : X) : (K x y) = (b (b x (T y x)) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x y))) (e3108 x y))) (e2475 (b x y) y x)))
theorem e7757 [Identities X] (x y z u : X) : (b (b x (T (x*(b y (R y z u))) x)) (b x (x*(b y (R y z u))))) = (a (K x y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e7755 x y z u)) (e7756 x (x*(b y (R y z u))))))
theorem e7758 [Identities X] (x y z u : X) : (b (T (b x (R x y z)) u) (b u (u*(b x (R x y z))))) = (a (K u x) (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b u (u*(b x (R x y z)))))) (e7353 u x y z))) (e7757 u x y z))
theorem e7759 [Identities X] (x y z u : X) : (b (T (b x (R x y z)) u) (b x (R x y z))) = (a (K u x) (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x (R x y z)) u) j)) (e9 u (b x (R x y z))))) (e7758 x y z u))
theorem e7760 [Identities X] (x y z u : X) : (a (K x y) (z*y) u) = (K x (b y (R y z u))) :=
  (Eq.symm (Eq.trans (e2347 x (b y (R y z u))) (e7759 y z u x)))
theorem e7761 [Identities X] (x y z u : X) : (K x (K y ((y*z)*u))) = (K y (K x (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3999 y x z u)) (e2620 y x ((y*z)*u))))
theorem e7762 [Identities X] (x y z u : X) : (b x (T (x*(b x (L x y z))) u)) = ((T (L x y z) u)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (x*j) u))) (e292 x y z))) (e6704 x (L x y z) u))
theorem e7763 [Identities X] (x y z u : X) : ((T (L x y z) u)*(b x (1:X))) = (b x (T (L x y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T j u))) (e3 x (L x y z)))) (e7762 x y z u)))
theorem e7764 [Identities X] (x y z u : X) : ((T (L x y z) u)*(b x (1:X))) = (b x (L (T x u) y z)) :=
  (Eq.trans (e7763 x y z u) (congrArg (fun j : X => (b x j)) (Eq.symm (e41 x u y z))))
theorem e7765 [Identities X] (x y z u : X) : ((L (T x y) z u)*(b x (1:X))) = (b x (L (T x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (Eq.symm (e41 x y z u)))) (e7764 x z u y))
theorem e7766 [Identities X] (x y z : X) : ((b x (1:X))*((K x y)*(T z (b x (1:X))))) = ((K x y)*(z*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x y)*j))) (Eq.symm (e13 z (b x (1:X)))))) (e2853 x y (z*(b x (1:X)))))
theorem e7767 [Identities X] (x y z : X) : ((b x (1:X))*(T ((K x y)*z) (b x (1:X)))) = ((K x y)*(z*(b x (1:X)))) :=
  (Eq.trans (e23 (b x (1:X)) ((K x y)*z)) (e4984 x y z))
theorem e7768 [Identities X] (x y z : X) : (T ((K x y)*z) (b x (1:X))) = ((K x y)*(T z (b x (1:X)))) :=
  (e2 (b x (1:X)) ((K x y)*(T z (b x (1:X)))) ((K x y)*(z*(b x (1:X)))) (T ((K x y)*z) (b x (1:X))) (e7766 x y z) (e7767 x y z))
theorem e7769 [Identities X] (x y z u w : X) : (T ((K x y)*(L z u w)) (b x (1:X))) = ((K x y)*(L (T z (b x (1:X))) u w)) :=
  (Eq.trans (e7768 x y (L z u w)) (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e41 z (b x (1:X)) u w))))
theorem e7770 [Identities X] (x y : X) : (b (b x (1:X)) (K x y)) = (T (T x y) (b x (1:X))) :=
  (Eq.symm (Eq.trans (e13 (T x y) (b x (1:X))) (congrArg (fun j : X => (b (b x (1:X)) j)) (Eq.symm (e2539 x y)))))
theorem e7771 [Identities X] (x y z u : X) : (K (T x (L y z u)) (b y (1:X))) = (K x (b y (1:X))) :=
  (e16 (K x (b y (1:X))) (L y z u) ((L y z u)*(K x (b y (1:X)))) (K (T x (L y z u)) (b y (1:X))) (Eq.symm (e633 y z u x)) (e2933 x (L y z u) (b y (1:X))))
theorem e7772 [Identities X] (x y : X) : (K (b x (b (s (1:X) x) y)) x) = (K y x) :=
  (Eq.trans (e3274 x y) (e3283 x y))
theorem e7773 [Identities X] (x y : X) : (K (b (s x (b (s (1:X) x) y)) (1:X)) x) = (K y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4424 x (b (s (1:X) x) y)))) (e7772 x y))
theorem e7774 [Identities X] (x y : X) : (T (b x (K y (b x (1:X)))) y) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e1315 x y))) (e2592 (b x (1:X)) y))
theorem e7775 [Identities X] (x y z : X) : (T x (b y (K z (b y (1:X))))) = (x*(K (T x z) (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K (T x z) j))) (e7774 y z))) (e6456 x z (b y (K z (b y (1:X)))))))
theorem e7776 [Identities X] (x y : X) : ((s (1:X) x)*(K y (b x (1:X)))) = (s (K y (b x (1:X))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e3178 y x))) (e3645 x y))
theorem e7777 [Identities X] (x y z : X) : (T x ((s (1:X) y)*z)) = (T x ((b y (1:X))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2051 y z))) (e2025 x ((b y (1:X))*z) y))
theorem e7778 [Identities X] (x y z : X) : (T x ((s (1:X) y)*(K z (b y (1:X))))) = (T x (b y (K z (b y (1:X))))) :=
  (Eq.trans (e7777 x y (K z (b y (1:X)))) (congrArg (fun j : X => (T x j)) (e1315 y z)))
theorem e7779 [Identities X] (x y z : X) : (T x (s (K y (b z (1:X))) z)) = (T x (b z (K y (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e7776 z y))) (e7778 x z y))
theorem e7780 [Identities X] (x y z : X) : (T x (s (K y (b z (1:X))) z)) = (x*(K (T x y) (b z (1:X)))) :=
  (Eq.trans (e7779 x y z) (e7775 x z y))
theorem e7781 [Identities X] (x y z : X) : (K x (s (K y (b z (1:X))) z)) = (K (T x y) (b z (1:X))) :=
  (e3144 x (s (K y (b z (1:X))) z) (K (T x y) (b z (1:X))) (e7780 x y z))
theorem e7782 [Identities X] (x y z : X) : (K (T x (b (s (b y (1:X)) (b (s (1:X) (b y (1:X))) z)) (1:X))) (b y (1:X))) = (K x (s (K z (b y (1:X))) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j y))) (e7773 (b y (1:X)) z))) (e7781 x (b (s (b y (1:X)) (b (s (1:X) (b y (1:X))) z)) (1:X)) y)))
theorem e7783 [Identities X] (x y z : X) : (K (T x (b (s (b y (1:X)) (b (s (1:X) (b y (1:X))) z)) (1:X))) (b y (1:X))) = (K (T x z) (b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7782 x y z))) (e7781 x z y))
theorem e7784 [Identities X] (x y z : X) : (K (T x (b (s (b y (1:X)) (b y z)) (1:X))) (b y (1:X))) = (K (T x z) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x (b (s (b y (1:X)) (b j z)) (1:X))) (b y (1:X)))) (e165 (1:X) y))) (e7783 x y z))
theorem e7785 [Identities X] (x y z : X) : (T x (b (T y z) (1:X))) = (T x (b (y*z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j z))) (e23 z y))) (e2627 x z (T y z))))
theorem e7786 [Identities X] (x y z : X) : (T x (b (T y z) (1:X))) = (T x (b z (b y z))) :=
  (Eq.trans (e7785 x y z) (e2952 x y z))
theorem e7787 [Identities X] (x y z : X) : (x*(T (K x (b y (1:X))) z)) = (T x (b (T y z) (1:X))) :=
  (Eq.symm (Eq.trans (e2349 x (b (T y z) (1:X))) (congrArg (fun j : X => (x*j)) (e2498 x y z))))
theorem e7788 [Identities X] (x y z : X) : (T x (b (T y z) (1:X))) = (T x (T (b y (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2569 x (b y (1:X)) z)) (e7787 x y z)))
theorem e7789 [Identities X] (x y z : X) : (T x (T (b y (1:X)) z)) = (T x (b z (b y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7786 x y z)) (e7788 x y z)))
theorem e7790 [Identities X] (x y z : X) : (T x (T (b (s y z) (1:X)) y)) = (T x (b y z)) :=
  (Eq.trans (e7789 x (s y z) y) (congrArg (fun j : X => (T x (b y j))) (e97 y z)))
theorem e7791 [Identities X] (x y z : X) : (K (T x (K y z)) y) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2521 x (K y z) y))) (e1299 x y z))
theorem e7792 [Identities X] (x y z : X) : (K (T x (T y z)) z) = (K (T x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e4747 x y z))) (e7791 (T x y) z y))
theorem e7793 [Identities X] (x y z : X) : (K (T x (b (s y z) (1:X))) y) = (K (T x (b y z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e7790 x y z))) (e7792 x (b (s y z) (1:X)) y)))
theorem e7794 [Identities X] (x y z : X) : (K (T x (b (b y (1:X)) (b y z))) (b y (1:X))) = (K (T x z) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7784 x y z)) (e7793 x (b y (1:X)) (b y z))))
theorem e7795 [Identities X] (x y z : X) : (K (T x (b y z)) y) = (K x (s z (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x (b y z)) j)) (e2245 z y))) (e2600 x (b y z) (s z (s z y))))
theorem e7796 [Identities X] (x y z : X) : (K (T x y) (b z y)) = (K x (s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2600 x y (s y z))) (e5032 (T x y) y z)))
theorem e7797 [Identities X] (x y z : X) : (K x (s y (s y z))) = (K (T x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) j)) (e97 y z))) (e7796 x y (s y z))))
theorem e7798 [Identities X] (x y z : X) : (K (T x (b y z)) y) = (K (T x z) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e7795 x y z))) (e7797 x z y))
theorem e7799 [Identities X] (x y z : X) : (K (T x (b y z)) (b y (1:X))) = (K (T x z) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7794 x y z)) (e7798 x (b y (1:X)) (b y z))))
theorem e7800 [Identities X] (x y z : X) : ((b x (L x y z))*(K x (b x (1:X)))) = ((L x y z)*(s (1:X) x)) :=
  (e2 x ((L x y z)*(s (1:X) x)) ((L x y z)*(K x (b x (1:X)))) ((b x (L x y z))*(K x (b x (1:X)))) (Eq.symm (e626 x y z)) (e892 x (L x y z)))
theorem e7801 [Identities X] (x y z u : X) : (T x ((L y z u)*(s (1:X) y))) = (T x (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e7800 y z u))) (e2025 x (b y (L y z u)) y))
theorem e7802 [Identities X] (x y z : X) : (K x (K (b y (1:X)) z)) = (K y (K x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3354 x y z))) (e2590 x z y))
theorem e7803 [Identities X] (x y z u : X) : (K (b x (1:X)) (T y (L x z u))) = (K (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) y)) (e3576 x z u))) (e2945 x (L x z u) y)))
theorem e7804 [Identities X] (x y z : X) : (K (b (T x y) (1:X)) (T z y)) = (K (b x (1:X)) z) :=
  (Eq.trans (e2944 x y (T z y)) (e2594 (b x (1:X)) z y))
theorem e7805 [Identities X] (x y z : X) : (K (b (s x (s x y)) (1:X)) z) = (K (b y (1:X)) (T z (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) (T z (b y x)))) (e2245 x y))) (e7804 (s x (s x y)) (b y x) z)))
theorem e7806 [Identities X] (x y z : X) : (K (b (b x y) (1:X)) (T z y)) = (K (s x y) z) :=
  (Eq.trans (e2504 x y (T z y)) (e4094 y x z))
theorem e7807 [Identities X] (x y z : X) : (K (b (b x y) (1:X)) (T z y)) = (K (b (s y x) (1:X)) z) :=
  (Eq.symm (Eq.trans (e2940 y x z) (Eq.symm (e7806 x y z))))
theorem e7808 [Identities X] (x y z : X) : (K (b (s x (s x y)) (1:X)) z) = (K (b y (1:X)) (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) (T z x))) (e97 x y))) (e7807 (s x y) x z)))
theorem e7809 [Identities X] (x y z : X) : (K (b x (1:X)) (T y (b x z))) = (K (b x (1:X)) (T y z)) :=
  (Eq.trans (Eq.symm (e7805 z x y)) (e7808 z x y))
theorem e7810 [Identities X] (x y z : X) : (T x (b (b (b y (1:X)) (1:X)) z)) = (T x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e7008 y z))) (e2026 x (b y z) y))
theorem e7811 [Identities X] (x y : X) : (T (b (b x (1:X)) y) (x*y)) = (b (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (b x (1:X)) y) j)) (e244 x y))) (e3576 (b (b x (1:X)) y) (b x (1:X)) x))
theorem e7812 [Identities X] (x y : X) : (T (x*y) (b (b x (1:X)) y)) = (x*y) :=
  (e1 (b (b x (1:X)) y) (x*y) (e7811 x y))
theorem e7813 [Identities X] (x y : X) : (T ((b x (1:X))*y) (b x y)) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (e7810 ((b x (1:X))*y) x y)) (e7812 (b x (1:X)) y))
theorem e7814 [Identities X] (x y : X) : (K ((b x (1:X))*y) (b x y)) = (1:X) :=
  (e0 ((b x (1:X))*y) (b x y) (e7813 x y))
theorem e7815 [Identities X] (x y z u : X) : ((K x y)*(T x (K z (T u y)))) = (T (T x y) (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(T x j))) (Eq.symm (e2558 z u y)))) (e4926 x y (K z u)))
theorem e7816 [Identities X] (x y z u : X) : ((1:X)*(T ((b x (1:X))*y) (K z (T u (b x y))))) = (T (T ((b x (1:X))*y) (b x y)) (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T ((b x (1:X))*y) (K z (T u (b x y)))))) (e7814 x y))) (e7815 ((b x (1:X))*y) (b x y) z u))
theorem e7817 [Identities X] (x y z u : X) : (T (T ((b x (1:X))*y) (b x y)) (K z u)) = (T ((b x (1:X))*y) (K z (T u (b x y)))) :=
  (Eq.symm (e4773 (T ((b x (1:X))*y) (K z (T u (b x y)))) (T (T ((b x (1:X))*y) (b x y)) (K z u)) (e7816 x y z u)))
theorem e7818 [Identities X] (x y z u : X) : (T ((b x (1:X))*y) (K z (T u (b x y)))) = (T ((b x (1:X))*y) (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z u))) (e7813 x y))) (e7817 x y z u)))
theorem e7819 [Identities X] (x y z u : X) : ((T x y)*(L (b x (K y x)) z u)) = (T (x*(L (b x (1:X)) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(L j z u))) (e2949 x y))) (e499 x y z u))
theorem e7820 [Identities X] (x y z u : X) : (x*((K x y)*(L (b x (K y x)) z u))) = (T (x*(L (b x (1:X)) z u)) y) :=
  (Eq.trans (e2560 x y (L (b x (K y x)) z u)) (e7819 x y z u))
theorem e7821 [Identities X] (x y z u w : X) : ((b x (1:X))*((K (b x (1:X)) (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (e7820 (b x (1:X)) (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) u w) (e7818 x (L (b (b x (1:X)) (1:X)) u w) y z))
theorem e7822 [Identities X] (x y z u w : X) : ((b x (1:X))*((K (b x (1:X)) (K y (T z ((L x u w)*(s (1:X) x)))))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K (b x (1:X)) (K y (T z j)))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w)))) (e6685 x u w))) (e7821 x y z u w))
theorem e7823 [Identities X] (x y z u w : X) : ((b x (1:X))*((K (b x (1:X)) (K y (T z (b x (L x u w)))))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K (b x (1:X)) (K y j))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w)))) (e7801 z x u w))) (e7822 x y z u w))
theorem e7824 [Identities X] (x y z u w : X) : ((b x (1:X))*((K y (K (b x (1:X)) (T z (b x (L x u w)))))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w)))) (e2620 (b x (1:X)) y (T z (b x (L x u w)))))) (e7823 x y z u w))
theorem e7825 [Identities X] (x y z u w : X) : ((b x (1:X))*((K y (K (b x (1:X)) (T z (L x u w))))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K y j)*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w)))) (e7809 x z (L x u w)))) (e7824 x y z u w))
theorem e7826 [Identities X] (x y z u w : X) : ((b x (1:X))*((K y (K (b x (1:X)) z))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K y j)*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w)))) (e7803 x z u w))) (e7825 x y z u w))
theorem e7827 [Identities X] (x y z u w : X) : ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*(L (b (b x (1:X)) (K (K y (T z (b x (L (b (b x (1:X)) (1:X)) u w)))) (b x (1:X)))) u w)))) (e7802 y x z))) (e7826 x y z u w))
theorem e7828 [Identities X] (x y z u w : X) : ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K (K y (T z ((L x u w)*(s (1:X) x)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K (K y (T z j)) (b x (1:X)))) u w)))) (e6685 x u w))) (e7827 x y z u w))
theorem e7829 [Identities X] (x y z u w : X) : ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K (K y (T z (b x (L x u w)))) (b x (1:X)))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K (K y j) (b x (1:X)))) u w)))) (e7801 z x u w))) (e7828 x y z u w))
theorem e7830 [Identities X] (x y z u w : X) : ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K y (K (T z (b x (L x u w))) (b x (1:X))))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) j) u w)))) (e2589 y (T z (b x (L x u w))) (b x (1:X))))) (e7829 x y z u w))
theorem e7831 [Identities X] (x y z u w : X) : ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K y (K (T z (L x u w)) (b x (1:X))))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K y j)) u w)))) (e7799 z x (L x u w)))) (e7830 x y z u w))
theorem e7832 [Identities X] (x y z u w : X) : ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K y (K z (b x (1:X))))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K y j)) u w)))) (e7771 z x u w))) (e7831 x y z u w))
theorem e7833 [Identities X] (x y z u w : X) : ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) (K x (K y z))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x (K y z))*(L (b (b x (1:X)) j) u w)))) (e4760 y z x))) (e7832 x y z u w))
theorem e7834 [Identities X] (x y z u w : X) : ((b x (1:X))*((K x (K y z))*(L (T (T x (K y z)) (b x (1:X))) u w))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x (K y z))*(L j u w)))) (e7770 x (K y z)))) (e7833 x y z u w))
theorem e7835 [Identities X] (x y z u w : X) : ((b x (1:X))*(T ((K x (K y z))*(L (T x (K y z)) u w)) (b x (1:X)))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e7769 x (K y z) (T x (K y z)) u w)))) (e7834 x y z u w))
theorem e7836 [Identities X] (x y z u w : X) : ((K x (K y z))*((L (T x (K y z)) u w)*(b x (1:X)))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7835 x y z u w)) (e7767 x (K y z) (L (T x (K y z)) u w))))
theorem e7837 [Identities X] (x y z u w : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (K u w)) = ((K x (K u w))*(b x (L (T x (K u w)) y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K u w))*j)) (e7765 x (K u w) y z))) (e7836 x u w y z)))
theorem e7838 [Identities X] (x y z u : X) : ((K x (K y z))*(b x u)) = (b (T x (K y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x u))) (e3652 y z x))) (e2842 (K y z) x u))
theorem e7839 [Identities X] (x y z u w : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (K u w)) = (b (T x (K u w)) (L (T x (K u w)) y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7837 x y z u w))) (e7838 x u w (L (T x (K u w)) y z)))
theorem e7840 [Identities X] (x y z u w : X) : (b (T x (K y z)) (L (T x (K y z)) u w)) = (T (b x (L x u w)) (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y z))) (e291 x u w))) (e7839 x u w y z)))
theorem e7841 [Identities X] (x y z : X) : (K (b x (1:X)) (K y z)) = (K y (K z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3354 y x z)) (e2620 y (b x (1:X)) z)))
theorem e7842 [Identities X] (x y z : X) : (K (b x (1:X)) (K y z)) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7841 x y z))) (e2590 y z x))
theorem e7843 [Identities X] (x y z : X) : (K x (K y (z*y))) = (K y (K x (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3050 y z)))) (e2620 x y (y*z)))
theorem e7844 [Identities X] (x y z u : X) : (T x (K y (b z u))) = (T x (K y (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2484 y u z))) (e3358 x y (b u z)))
theorem e7845 [Identities X] (x y z : X) : (T x (K y (b x z))) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (e7844 x y z x)) (e3345 x y z))
theorem e7846 [Identities X] (x y z : X) : (T x (K y (s z x))) = (T x (K y (b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e6894 y x z))) (e1744 x (K y (b x z))))
theorem e7847 [Identities X] (x y z : X) : (T x (K y (s z x))) = (T x (K y z)) :=
  (Eq.trans (e7846 x y z) (e7845 x y z))
theorem e7848 [Identities X] (x y z : X) : (T x (K y (z*(b x (1:X))))) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4949 x y z x))) (e7847 x y z))
theorem e7849 [Identities X] (x y z : X) : (T (b x (1:X)) (K y (z*x))) = (T (b x (1:X)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e4757 y z x))) (e7848 (b x (1:X)) y z))
theorem e7850 [Identities X] (x y z u w : X) : ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) (K (K y (z*x)) (b x (1:X)))) u w)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (b x (1:X)) (K (K y (z*x)) (b x (1:X)))) u w))) (e7849 x y z))) (e7819 (b x (1:X)) (K y (z*x)) u w))
theorem e7851 [Identities X] (x y z u w : X) : ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) (K y (K (z*x) (b x (1:X))))) u w)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) j) u w))) (e2589 y (z*x) (b x (1:X))))) (e7850 x y z u w))
theorem e7852 [Identities X] (x y z u w : X) : ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) (K y (K x (z*x)))) u w)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) j) u w))) (e4759 y (z*x) x))) (e7851 x y z u w))
theorem e7853 [Identities X] (x y z u w : X) : ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) (K x (K y (x*z)))) u w)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) j) u w))) (e7843 y x z))) (e7852 x y z u w))
theorem e7854 [Identities X] (x y z u w : X) : ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) (K x (K y z))) u w)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) (K y z))*(L (b (b x (1:X)) j) u w))) (e4557 x y z))) (e7853 x y z u w))
theorem e7855 [Identities X] (x y z u w : X) : ((T (b x (1:X)) (K y z))*(L (T (T x (K y z)) (b x (1:X))) u w)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) (K y z))*(L j u w))) (e7770 x (K y z)))) (e7854 x y z u w))
theorem e7856 [Identities X] (x y z u w : X) : ((K x y)*((L z u w)*x)) = ((T x y)*(L (T z x) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e77 x z u w))) (e2577 x y (L (T z x) u w)))
theorem e7857 [Identities X] (x y z u w : X) : ((K (b x (1:X)) (K y z))*((L (T x (K y z)) u w)*(b x (1:X)))) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (K y (z*x))) :=
  (Eq.trans (e7856 (b x (1:X)) (K y z) (T x (K y z)) u w) (e7855 x y z u w))
theorem e7858 [Identities X] (x y z u w : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (K u (w*x))) = ((K x (K u w))*((L (T x (K u w)) y z)*(b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((L (T x (K u w)) y z)*(b x (1:X))))) (e7842 x u w))) (e7857 x u w y z)))
theorem e7859 [Identities X] (x y z u w : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (K u (w*x))) = ((K x (K u w))*(b x (L (T x (K u w)) y z))) :=
  (Eq.trans (e7858 x y z u w) (congrArg (fun j : X => ((K x (K u w))*j)) (e7765 x (K u w) y z)))
theorem e7860 [Identities X] (x y z u w : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (K u (w*x))) = (b (T x (K u w)) (L (T x (K u w)) y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7859 x y z u w))) (e7838 x u w (L (T x (K u w)) y z)))
theorem e7861 [Identities X] (x y z u w : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (K u (w*x))) = (T (b x (L x y z)) (K u w)) :=
  (Eq.trans (e7860 x y z u w) (e7840 x u w y z))
theorem e7862 [Identities X] (x y z u w : X) : (T (b x (L x y z)) (K u (w*x))) = (T (b x (L x y z)) (K u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K u (w*x)))) (e291 x y z))) (e7861 x y z u w))
theorem e7863 [Identities X] (x y z u w : X) : ((b (L x y z) x)*(T (b x (L x y z)) (K u w))) = (K (b x (L x y z)) (K w u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5878 x y z (K u w)))) (e3184 (b x (L x y z)) u w))
theorem e7864 [Identities X] (x y z u w : X) : ((b (L x y z) x)*(T (b x (L x y z)) (K u w))) = (K (b x (L x y z)) (K (w*x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) x)*j)) (e7862 x y z u w))) (e7863 x y z u (w*x)))
theorem e7865 [Identities X] (x y z u w : X) : (K (b x (L x y z)) (K (u*x) w)) = (K (b x (L x y z)) (K u w)) :=
  (Eq.trans (Eq.symm (e7864 x y z w u)) (e7863 x y z w u))
theorem e7866 [Identities X] (x y z u w : X) : (K (b x (L x y z)) (K (u*x) w)) = (K u (K w (b x (L x y z)))) :=
  (Eq.symm (Eq.trans (e2590 u w (b x (L x y z))) (Eq.symm (e7865 x y z u w))))
theorem e7867 [Identities X] (x y z : X) : (K (s (s x y) (b y (1:X))) z) = (s (s (T x z) y) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7411 y x z)) (e2940 (b y (1:X)) (s x y) z)))
theorem e7868 [Identities X] (x y : X) : (x*(T (b x (1:X)) (y*x))) = (K (b x (1:X)) (x*y)) :=
  (Eq.trans (e2360 x (y*x)) (e6926 x y))
theorem e7869 [Identities X] (x y : X) : (T (b x (1:X)) (y*x)) = (T (b x (1:X)) (x*y)) :=
  (e2 x (T (b x (1:X)) (x*y)) (K (b x (1:X)) (x*y)) (T (b x (1:X)) (y*x)) (e2360 x (x*y)) (e7868 x y))
theorem e7870 [Identities X] (x y z u : X) : ((T (b x (1:X)) (y*x))*(L (b (T (b x (1:X)) (x*y)) (1:X)) z u)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) z u)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (T (b x (1:X)) (x*y)) (1:X)) z u))) (Eq.symm (e7869 x y)))) (e499 (b x (1:X)) (x*y) z u))
theorem e7871 [Identities X] (x y z u : X) : ((T (b x (1:X)) (y*x))*(L (b (T (b x (1:X)) (x*y)) (1:X)) z u)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) z u)) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) (y*x))*(L (b j (1:X)) z u))) (e7869 x y))) (e499 (b x (1:X)) (y*x) z u))
theorem e7872 [Identities X] (x y z u : X) : ((T (b x (1:X)) (y*x))*(L (b (T (b x (1:X)) (x*y)) (1:X)) z u)) = (T (b x (L x z u)) (y*x)) :=
  (Eq.trans (e7871 x y z u) (congrArg (fun j : X => (T j (y*x))) (e291 x z u)))
theorem e7873 [Identities X] (x y z u : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (x*u)) = (T (b x (L x y z)) (u*x)) :=
  (Eq.trans (Eq.symm (e7870 x u y z)) (e7872 x u y z))
theorem e7874 [Identities X] (x y z u : X) : (T (b x (L x y z)) (u*x)) = (T (b x (L x y z)) (x*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*u))) (e291 x y z))) (e7873 x y z u)))
theorem e7875 [Identities X] (x y z u w : X) : (x*(s (T y (K z u)) w)) = (s y w) → (K (s (s (T y u) w) (s y w)) z) = x :=
  fun h1 => (e7211 x z (s (s (T y u) w) (s y w)) (s y w) (Eq.trans (congrArg (fun j : X => (x*j)) (e7419 z y u w)) h1))
theorem e7876 [Identities X] (x y z u w : X) : ((K x (K y z))*u) = w → ((K x (K y z))*w) = u :=
  fun h1 => (e2616 (K y z) x u w (Eq.trans (congrArg (fun j : X => (j*u)) (e3652 y z x)) h1))
theorem e7877 [Identities X] (x y z u : X) : ((K x (K y z))*(s (T z (K x y)) u)) = (s z u) :=
  (e7876 x y z (s z u) (s (T z (K x y)) u) (e7429 x y z u))
theorem e7878 [Identities X] (x y z u : X) : ((K x (K y z))*(s (T x (K z y)) u)) = (s x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (T x (K z y)) u))) (e2585 z y x))) (e7877 z y x u))
theorem e7879 [Identities X] (x y z u : X) : (K (s (s (T x y) z) (s x z)) u) = (K x (K y u)) :=
  (e7875 (K x (K y u)) x u y z (e7878 x y u z))
theorem e7880 [Identities X] (x y z u w v5 : X) : (K (s (s (T (b x (L x y z)) (x*u)) w) (s (b x (L x y z)) w)) v5) = (K (b x (L x y z)) (K (u*x) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (s j w) (s (b x (L x y z)) w)) v5)) (e7874 x y z u))) (e7879 (b x (L x y z)) (u*x) w v5))
theorem e7881 [Identities X] (x y z u w v5 : X) : (K (K (s (s (b x (L x y z)) u) (b u (1:X))) (x*w)) v5) = (K (b x (L x y z)) (K (w*x) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j v5)) (Eq.symm (e7867 (b x (L x y z)) u (x*w))))) (e7880 x y z w u v5))
theorem e7882 [Identities X] (x y z u w v5 : X) : (K x (K (s (s (b y (L y z u)) w) (b w (1:X))) (y*v5))) = (K (b y (L y z u)) (K (v5*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7881 y z u w v5 x)) (e3652 (s (s (b y (L y z u)) w) (b w (1:X))) (y*v5) x)))
theorem e7883 [Identities X] (x y z u w v5 : X) : (K x (K (y*z) ((s (b y (L y u w)) v5)*v5))) = (K (b y (L y u w)) (K (z*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7882 x y u w v5 z)) (e5079 x (s (b y (L y u w)) v5) v5 (y*z))))
theorem e7884 [Identities X] (x y z u w : X) : (K (b x (L x y z)) (K (u*x) w)) = (K w (K (x*u) (b x (L x y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K w (K (x*u) j))) (e17 (b x (L x y z)) (1:X)))) (e7883 w x u y z (1:X))))
theorem e7885 [Identities X] (x y z u w : X) : (K x (K (y*z) (b y (L y u w)))) = (K z (K x (b y (L y u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7866 y u w z x)) (e7884 y u w z x)))
theorem e7886 [Identities X] (x y z u w : X) : (K x (K (y*z) (b y (L y u w)))) = (K x (K z (b y (L y u w)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7885 x y z u w))) (e2620 z x (b y (L y u w))))
theorem e7887 [Identities X] (x y z u w : X) : (K x (K (y*z) (b z (L z u w)))) = (K x (K (z*y) (b z (L z u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7884 z u w y x)) (e2585 (b z (L z u w)) (y*z) x)))
theorem e7888 [Identities X] (x y z u w : X) : (K x (K (y*z) (b z (L z u w)))) = (K x (K y (b z (L z u w)))) :=
  (Eq.trans (e7887 x y z u w) (e7886 x z y u w))
theorem e7889 [Identities X] (x y z : X) : (K (x*(y*z)) ((a x y z)*(x*(y*z)))) = (K (x*(y*z)) ((x*y)*z)) :=
  (Eq.trans (e3050 (x*(y*z)) (a x y z)) (congrArg (fun j : X => (K (x*(y*z)) j)) (e4587 x y z)))
theorem e7890 [Identities X] (x y z u : X) : (K x (K y (b z (b u (1:X))))) = (K x (K y (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4864 x y u z)) (e4233 x y (b u (1:X)) z)))
theorem e7891 [Identities X] (x y z : X) : (K (b (b x (1:X)) y) (b z (x*y))) = (K (x*y) (b (b x z) y)) :=
  (Eq.trans (e6494 x (1:X) y z) (congrArg (fun j : X => (K j (b (b x z) y))) (e10 (x*y))))
theorem e7892 [Identities X] (x y z u : X) : (K x (K (b y z) u)) = (K x (K u (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4231 u y z))) (e3353 x u (b y z))))
theorem e7893 [Identities X] (x y z u : X) : (K x (K (b y (z*u)) (b u (b z (1:X))))) = (K x (K (z*u) (b (b z y) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7891 z u y))) (e7892 x (b z (1:X)) u (b y (z*u)))))
theorem e7894 [Identities X] (x y z u : X) : (K x (K (b y (z*u)) (z*u))) = (K x (K (z*u) (b (b z y) u))) :=
  (Eq.trans (Eq.symm (e7890 x (b y (z*u)) u z)) (e7893 x y z u))
theorem e7895 [Identities X] (x y z : X) : (K x (K (b y z) z)) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (e2590 x y z) (Eq.symm (e4222 x y z))))
theorem e7896 [Identities X] (x y z u : X) : (K x (K (y*z) (b (b y u) z))) = (K x (K u (y*z))) :=
  (Eq.trans (Eq.symm (e7894 x u y z)) (e7895 x u (y*z)))
theorem e7897 [Identities X] (x y z u : X) : (K x (K (y*z) (b z (b y u)))) = (K x (K u (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7896 x y z u)) (e4233 x (y*z) (b y u) z)))
theorem e7898 [Identities X] (x y z u : X) : (K x (K ((y*z)*u) (b u (b (y*z) (y*(z*u)))))) = (K x (K (y*(z*u)) ((a y z u)*(y*(z*u))))) :=
  (Eq.trans (e7897 x (y*z) u (y*(z*u))) (congrArg (fun j : X => (K x j)) (Eq.symm (e7889 y z u))))
theorem e7899 [Identities X] (x y z u : X) : (K x (K (y*(z*u)) ((a y z u)*(y*(z*u))))) = (K x (K ((y*z)*u) (b u (L u z y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K ((y*z)*u) (b u j)))) (Eq.symm (e30 u z y)))) (e7898 x y z u)))
theorem e7900 [Identities X] (x y z u : X) : (K x (K (y*(z*u)) ((a y z u)*(y*(z*u))))) = (K x (K (y*z) (b u (L u z y)))) :=
  (Eq.trans (e7899 x y z u) (e7888 x (y*z) u z y))
theorem e7901 [Identities X] (x y z u : X) : (K x (b y (b (T x z) u))) = (K x (b y (b x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e2705 x z u))) (e2895 x y z (b (T x z) u))))
theorem e7902 [Identities X] (x y z u : X) : (((T x y)*z)*(K x u)) = ((T x y)*(z*(K x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j y)*(z*(K x u)))) (e2464 x z u))) (e359 x z (K x u) y)))
theorem e7903 [Identities X] (x y z u : X) : (L (K x y) z (T x u)) = (K x y) :=
  (e230 (T x u) z (K x y) (K x y) (e7902 x u z y))
theorem e7904 [Identities X] (x y z u : X) : (K x (b ((T x y)*z) u)) = (K x (b z (b (T x y) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7903 x (b z (b (T x y) u)) (b (T x y) u) y)) (e2873 x z (T x y) u)))
theorem e7905 [Identities X] (x y z u : X) : (K x (b ((T x y)*z) u)) = (K x (b z (b x u))) :=
  (Eq.trans (e7904 x y z u) (e7901 x z y u))
theorem e7906 [Identities X] (x y z u : X) : ((K (x*y) z)*(x*(y*u))) = ((T (x*y) z)*(L u y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (x*y) z)*j)) (Eq.symm (e30 u y x)))) (e2768 (x*y) z (x*(y*u)))))
theorem e7907 [Identities X] (x y z u : X) : (b ((T (x*y) z)*(L u y x)) ((K (x*y) z)*((x*y)*u))) = (L (a x y u) (x*(y*u)) (K (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K (x*y) z)*((x*y)*u)))) (e7906 x y z u))) (e7358 (K (x*y) z) x y u))
theorem e7908 [Identities X] (x y z u : X) : (b ((T (x*y) z)*(L u y x)) ((T (x*y) z)*u)) = (L (a x y u) (x*(y*u)) (K (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T (x*y) z)*(L u y x)) j)) (e2577 (x*y) z u))) (e7907 x y z u))
theorem e7909 [Identities X] (x y z u : X) : (K (b x (b (T y z) u)) y) = (K (b x (b y u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) y)) (e2705 y z u))) (e3733 x y z (b (T y z) u))))
theorem e7910 [Identities X] (x y z u : X) : (((T x y)*z)*(K u x)) = ((T x y)*(z*(K u x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j y)*(z*(K u x)))) (e3880 x z u))) (e359 x z (K u x) y)))
theorem e7911 [Identities X] (x y z u : X) : (L (K x y) z (T y u)) = (K x y) :=
  (e230 (T y u) z (K x y) (K x y) (e7910 y u z x))
theorem e7912 [Identities X] (x y z u : X) : (K (b ((T x y)*z) u) x) = (K (b z (b (T x y) u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e7911 (b z (b (T x y) u)) x (b (T x y) u) y)) (e2821 z (T x y) u x)))
theorem e7913 [Identities X] (x y z u : X) : (K (b ((T x y)*z) u) x) = (K (b z (b x u)) x) :=
  (Eq.trans (e7912 x y z u) (e7909 z x y u))
theorem e7914 [Identities X] (x y z u w : X) : (K (b ((T x y)*z) u) (K x w)) = (K w (K (b z (b x u)) x)) :=
  (Eq.trans (e2590 (b ((T x y)*z) u) x w) (congrArg (fun j : X => (K w j)) (e7913 x y z u)))
theorem e7915 [Identities X] (x y z u w : X) : (K (b ((T x y)*z) u) (K x w)) = (K x (K w (b z (b x u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7914 x y z u w))) (e2590 w (b z (b x u)) x))
theorem e7916 [Identities X] (x y z u : X) : (K x (K y (b z (b x u)))) = (K x (K y (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4236 x y u z)) (e4233 x y (b x u) z)))
theorem e7917 [Identities X] (x y z u w : X) : (K (b ((T x y)*z) u) (K x w)) = (K x (K w (b u z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7915 x y z u w))) (e7916 x w z u))
theorem e7918 [Identities X] (x y z u w : X) : (K x (K y (b ((T x z)*u) w))) = (K x (K y (b w u))) :=
  (Eq.trans (e2590 x y (b ((T x z)*u) w)) (e7917 x z u w y))
theorem e7919 [Identities X] (x y z u w : X) : (K (x*y) (K z (L (a x y u) (x*(y*u)) (K (x*y) w)))) = (K (x*y) (K z (b ((T (x*y) w)*u) (L u y x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) (K z j))) (e7908 x y w u))) (e7918 (x*y) z w (L u y x) ((T (x*y) w)*u)))
theorem e7920 [Identities X] (x y z u w : X) : (K x (K y (L z u (K x w)))) = (K y (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y j)) (e2893 x z u w))) (e2620 y x (L z u (K x w)))))
theorem e7921 [Identities X] (x y z u w : X) : (K (x*y) (K z (b ((T (x*y) u)*w) (L w y x)))) = (K z (K (x*y) (a x y w))) :=
  (Eq.trans (Eq.symm (e7919 x y z w u)) (e7920 (x*y) z (a x y w) (x*(y*w)) u))
theorem e7922 [Identities X] (x y z u w : X) : (K x (K (y*z) (b ((T (y*z) u)*w) (L w z y)))) = (K x (K (y*z) (a y z w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7921 y z x u w)) (e2620 (y*z) x (b ((T (y*z) u)*w) (L w z y)))))
theorem e7923 [Identities X] (x y z u : X) : (K x (K (y*z) (b u (b (y*z) (L u z y))))) = (K x (K (y*z) (a y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7905 (y*z) (1:X) u (L u z y)))) (e7922 x y z (1:X) u))
theorem e7924 [Identities X] (x y z u : X) : (K x (K y (b z (b y u)))) = (K x (K y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7140 y z u))) (e7457 x y z (b y u))))
theorem e7925 [Identities X] (x y z u : X) : (K x (K (y*z) (b u (L u z y)))) = (K x (K (y*z) (a y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7923 x y z u)) (e7924 x (y*z) u (L u z y))))
theorem e7926 [Identities X] (x y z u : X) : (K x (K (y*(z*u)) ((a y z u)*(y*(z*u))))) = (K x (K (y*z) (a y z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7900 x y z u))) (e7925 x y z u))
theorem e7927 [Identities X] (x y z u : X) : (K x (K (a y z u) (y*(z*u)))) = (K x (K (y*z) (a y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7926 x y z u)) (e3334 x (y*(z*u)) (a y z u))))
theorem e7928 [Identities X] (x y z u : X) : (K x (K (a y z u) ((y*z)*u))) = (K x (K (a y z u) (y*(z*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (a y z u) j))) (e4587 y z u))) (e3335 x (a y z u) (y*(z*u))))
theorem e7929 [Identities X] (x y z u : X) : (K x (K (a y z u) ((y*z)*u))) = (K x (K (y*z) (a y z u))) :=
  (Eq.trans (e7928 x y z u) (e7927 x y z u))
theorem e7930 [Identities X] (x y : X) : (T ((b x (1:X))*((b y x)*y)) x) = ((b x (1:X))*((K (b y x) y)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*x))) (e725 x y))) (e2050 x ((b y x)*y))))
theorem e7931 [Identities X] (x y : X) : (T ((b x (1:X))*((b y x)*y)) x) = ((b x (1:X))*((b y x)*y)) :=
  (Eq.trans (e7930 x y) (congrArg (fun j : X => ((b x (1:X))*j)) (e3452 y x)))
theorem e7932 [Identities X] (x y z u : X) : (K (a x y z) (T u ((x*y)*z))) = (K (a x y z) (T u (x*(y*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (a x y z) (T u j))) (e4587 x y z))) (e3365 (a x y z) u (x*(y*z))))
theorem e7933 [Identities X] (x y z u : X) : (K (a x y z) (T ((b ((x*y)*z) (1:X))*((b u ((x*y)*z))*u)) (x*(y*z)))) = (K (a x y z) ((b ((x*y)*z) (1:X))*((b u ((x*y)*z))*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (a x y z) j)) (e7931 ((x*y)*z) u))) (e7932 x y z ((b ((x*y)*z) (1:X))*((b u ((x*y)*z))*u)))))
theorem e7934 [Identities X] (x y : X) : (K ((s (1:X) x)*y) y) = (K (b x y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j y) y)) (e97 (1:X) x))) (e5461 (s (1:X) x) y)))
theorem e7935 [Identities X] (x y : X) : (x*((b y (b x (1:X)))*y)) = (K (b (x*y) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e23 y (b y (b x (1:X)))))) (e6605 x y y))
theorem e7936 [Identities X] (x y z : X) : (K x (y*((b z (b y (1:X)))*z))) = (K x (K (y*z) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e7935 y z)))) (e5098 x (y*z) z))
theorem e7937 [Identities X] (x y z : X) : (K x ((s (1:X) y)*((b z (b (s (1:X) y) (1:X)))*z))) = (K x (K (b y z) z)) :=
  (Eq.trans (e7936 x (s (1:X) y) z) (congrArg (fun j : X => (K x j)) (e7934 y z)))
theorem e7938 [Identities X] (x y z : X) : (K x ((s (1:X) y)*((b z (b (s (1:X) y) (1:X)))*z))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7937 x y z))) (e7895 x y z))
theorem e7939 [Identities X] (x y z : X) : (K x ((s (1:X) y)*((b z y)*z))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((s (1:X) y)*((b z j)*z)))) (e97 (1:X) y))) (e7938 x y z))
theorem e7940 [Identities X] (x y z : X) : (K x ((b y (1:X))*((b z y)*z))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7939 x y z)) (e5069 x y ((b z y)*z))))
theorem e7941 [Identities X] (x y z u : X) : (K (a x y z) (T ((b ((x*y)*z) (1:X))*((b u ((x*y)*z))*u)) (x*(y*z)))) = (K (a x y z) (K ((x*y)*z) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7933 x y z u))) (e7940 (a x y z) ((x*y)*z) u))
theorem e7942 [Identities X] (x y z u : X) : (K (a x y z) (T ((b ((x*y)*z) (1:X))*((b u ((x*y)*z))*u)) (x*(y*z)))) = (K u (K (a x y z) ((x*y)*z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7941 x y z u))) (e2590 (a x y z) ((x*y)*z) u))
theorem e7943 [Identities X] (x y z u : X) : (K (a x y z) (T ((b ((x*y)*z) (1:X))*((b u ((x*y)*z))*u)) (x*(y*z)))) = (K u (K (x*y) (a x y z))) :=
  (Eq.trans (e7942 x y z u) (e7929 u x y z))
theorem e7944 [Identities X] (x y : X) : ((s (1:X) x)*((b y x)*y)) = (K (b y x) y) :=
  (Eq.trans (e2208 x y) (e2235 y x))
theorem e7945 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(T (b ((b x (1:X))*x) y) z)) = ((b x (1:X))*(x*(T (b x (b (b x (1:X)) y)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b ((b x (1:X))*x) y) z))) (Eq.symm (e27 x)))) (e357 (b x (1:X)) x y z))
theorem e7946 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(T (b (K (b x (1:X)) x) y) z)) = ((b x (1:X))*(x*(T (b x (b (b x (1:X)) y)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(T (b j y) z))) (Eq.symm (e27 x)))) (e7945 x y z))
theorem e7947 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(T (b (K (b x (1:X)) x) y) z)) = ((b x (T (x*(s y x)) z))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e7946 x y z))) (e1237 x x y z))
theorem e7948 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(T ((K x (b x (1:X)))*y) z)) = ((b x (T (x*(s y x)) z))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(T j z))) (e1587 x y))) (e7947 x y z))
theorem e7949 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(T ((K x (b x (1:X)))*y) z)) = (T y z) :=
  (Eq.trans (e7948 x y z) (e4085 x y z))
theorem e7950 [Identities X] (x y z : X) : (T ((K x (b x (1:X)))*y) z) = ((K x (b x (1:X)))*(T y z)) :=
  (Eq.symm (e1953 x (T ((K x (b x (1:X)))*y) z) (T y z) (e7949 x y z)))
theorem e7951 [Identities X] (x y z : X) : (T (x*(K y (b y (1:X)))) z) = ((K y (b y (1:X)))*(T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e944 y x))) (e7950 y x z))
theorem e7952 [Identities X] (x y z u : X) : (K x (T (y*(K z (b z (1:X)))) u)) = (K x (T y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e7951 y z u)))) (e4756 x z (T y u)))
theorem e7953 [Identities X] (x y z u : X) : (K x (T ((s (1:X) y)*z) u)) = (K x (T ((b y (1:X))*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j u))) (e2051 y z))) (e7952 x ((b y (1:X))*z) y u))
theorem e7954 [Identities X] (x y z u : X) : (K x (T ((b y (1:X))*((b z y)*z)) u)) = (K x (T (K (b z y) z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j u))) (e7944 y z))) (e7953 x y ((b z y)*z) u)))
theorem e7955 [Identities X] (x y z u : X) : (K x (T ((b y (1:X))*((b z y)*z)) u)) = (K x (K (b z y) (T z u))) :=
  (Eq.trans (e7954 x y z u) (congrArg (fun j : X => (K x j)) (Eq.symm (e2558 (b z y) z u))))
theorem e7956 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (K z (K x (T y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2562 y u z))) (e2590 x (T y u) z))
theorem e7957 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (K z (K y (T x u))) :=
  (Eq.trans (Eq.symm (e7956 y z x u)) (e2620 y z (T x u)))
theorem e7958 [Identities X] (x y z u : X) : (K x (K (b y z) (T y u))) = (K y (K z (T x u))) :=
  (Eq.trans (Eq.symm (e7957 y (b y z) x u)) (e4560 y z (T x u)))
theorem e7959 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (K x (K z (T y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2562 y u z))) (e3184 x (T y u) z))
theorem e7960 [Identities X] (x y z u : X) : (K x (K (b y z) (T y u))) = (K y (K x (T z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7958 x y z u))) (e7959 y z x u))
theorem e7961 [Identities X] (x y z u : X) : (K x (T ((b y (1:X))*((b z y)*z)) u)) = (K z (K x (T y u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7955 x y z u))) (e7960 x z y u))
theorem e7962 [Identities X] (x y z u : X) : (K x (K (a y z u) (T ((y*z)*u) (y*(z*u))))) = (K x (K (y*z) (a y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7943 y z u x)) (e7961 (a y z u) ((y*z)*u) x (y*(z*u)))))
theorem e7963 (x y : X) : (s (x*y) (y*(1:X))) = (R x y (1:X)) :=
  (Eq.symm (Eq.trans (e48 x y (1:X)) (congrArg (fun j : X => (s j (y*(1:X)))) (e11 (x*y)))))
theorem e7964 (x y : X) : (s (x*y) y) = (R x y (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e11 y))) (e7963 x y))
theorem e7965 (x y : X) : (R x y (1:X)) = x :=
  (Eq.trans (Eq.symm (e7964 x y)) (e15 x y))
theorem e7966 [Identities X] (x y z u w : X) : (K ((K x y)*(K y (R x z u))) w) = (K (a (K y x) z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e7452 x y z u))) (e7383 x y x z u w)))
theorem e7967 [Identities X] (x y z u w : X) : (K x ((K y z)*(K (R z u w) y))) = (K (a (K y z) u w) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e7966 z y u w x)) (e6248 z y (R z u w) x)))
theorem e7968 [Identities X] (x y z u : X) : ((K x y)*((K x z)*u)) = ((K x z)*((K x y)*u)) :=
  (e2616 y x ((K x z)*((K x y)*u)) ((K x z)*u) (e7648 y x z u))
theorem e7969 [Identities X] (x y z u w : X) : ((K x (K y z))*((K z u)*w)) = ((K z u)*((K z (K x y))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z u)*w))) (Eq.symm (e2590 x y z)))) (e7968 z (K x y) u w))
theorem e7970 [Identities X] (x y z u w : X) : ((K x (K y z))*((K z u)*w)) = ((K z u)*((K x (K y z))*w)) :=
  (Eq.trans (e7969 x y z u w) (congrArg (fun j : X => ((K z u)*(j*w))) (Eq.symm (e2590 x y z))))
theorem e7971 [Identities X] (x y z u w : X) : ((K x y)*((K z (K u x))*(b (K x y) w))) = ((K z (K u x))*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z (K u x))*j)) (e3 (K x y) w))) (e7970 z u x y (b (K x y) w))))
theorem e7972 [Identities X] (x y z u w : X) : ((K x y)*((K z (K x u))*(b (K x y) w))) = ((K u (K z x))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(j*(b (K x y) w)))) (Eq.symm (e2590 z x u)))) (e7971 x y u z w))
theorem e7973 [Identities X] (x y z u w : X) : ((K x y)*((K z (K x u))*(b (K x y) (K u (K z w))))) = (K u ((K z x)*(K w z))) :=
  (Eq.trans (e7972 x y z u (K u (K z w))) (e6261 u z x w))
theorem e7974 [Identities X] (x y z u w : X) : ((K x y)*((K z (K x u))*(b (K x y) (K z (K u w))))) = (K u ((K z x)*(K w z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((K z (K x u))*(b (K x y) j)))) (e2620 u z w))) (e7973 x y z u w))
theorem e7975 [Identities X] (x y z : X) : (x*((K y x)*(b x z))) = ((K y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2842 y x z)))) (e2523 x y z))
theorem e7976 [Identities X] (x y z u : X) : ((K x (K y z))*(K x (K z u))) = (K z ((K x y)*(K u x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7974 y z x z u)) (e7975 (K y z) x (K x (K z u)))))
theorem e7977 [Identities X] (x y z u : X) : ((K x (K y z))*(K y (K z u))) = (K z ((K y x)*(K u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (K z u)))) (e2620 y x z))) (e7976 y x z u))
theorem e7978 [Identities X] (x y z : X) : (b x (b (K y z) x)) = (T (K z y) x) :=
  (Eq.symm (Eq.trans (e13 (K z y) x) (congrArg (fun j : X => (b x j)) (Eq.symm (e2524 y z x)))))
theorem e7979 [Identities X] (x y z u : X) : (x*(y*(R (b y (b x y)) z u))) = ((x*(R (b x (1:X)) z u))*y) :=
  (Eq.trans (Eq.symm (e1594 x y y z u)) (e551 x y z u))
theorem e7980 [Identities X] (x y z u w : X) : ((K x y)*(z*(R (T (K y x) z) u w))) = (((K x y)*(R (b (K x y) (1:X)) u w))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(z*(R j u w)))) (e7978 z x y))) (e7979 (K x y) z u w))
theorem e7981 [Identities X] (x y z u w : X) : (((K x y)*(R (b (K x y) (1:X)) z u))*w) = ((K x y)*((R (K y x) z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e56 w (K y x) z u))) (e7980 x y w z u)))
theorem e7982 [Identities X] (x y z u w : X) : (((K x y)*(R (K y x) z u))*w) = ((K x y)*((R (K y x) z u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(R j z u))*w)) (e2399 x y))) (e7981 x y z u w))
theorem e7983 [Identities X] (x y z u w v5 v6 : X) : ((R ((K x y)*(R (K y x) z u)) (K y w) v5)*v6) = ((K x y)*((R (K y x) z u)*v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v6)) (Eq.symm (e7366 x y z u w v5)))) (e7982 x y z u v6))
theorem e7984 [Identities X] (x y z u w v5 v6 v7 : X) : ((R ((K x (K y z))*(R (K y (K z x)) u w)) (K (K y z) v5) v6)*v7) = ((K x (K y z))*((R (K (K y z) x) u w)*v7)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R ((K x (K y z))*(R j u w)) (K (K y z) v5) v6)*v7)) (e2589 y z x))) (e7983 x (K y z) u w v5 v6 v7))
theorem e7985 [Identities X] (x y z u w v5 v6 v7 : X) : ((R ((K x (K y z))*(K y (K z (R x u w)))) (K (K y z) v5) v6)*v7) = ((K x (K y z))*((R (K (K y z) x) u w)*v7)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R ((K x (K y z))*j) (K (K y z) v5) v6)*v7)) (e4941 y z x u w))) (e7984 x y z u w v5 v6 v7))
theorem e7986 [Identities X] (x y z u w v5 v6 v7 : X) : ((R (K x ((K y z)*(K (R z u w) y))) (K (K y x) v5) v6)*v7) = ((K z (K y x))*((R (K (K y x) z) u w)*v7)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j (K (K y x) v5) v6)*v7)) (e7977 z y x (R z u w)))) (e7985 z y x u w v5 v6 v7))
theorem e7987 [Identities X] (x y z u w v5 v6 v7 : X) : ((R (K (a (K x y) z u) w) (K (K x w) v5) v6)*v7) = ((K y (K x w))*((R (K (K x w) y) z u)*v7)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j (K (K x w) v5) v6)*v7)) (e7967 w x y z u))) (e7986 w x y z u v5 v6 v7))
theorem e7988 [Identities X] (x y z u w v5 : X) : ((K x (K y z))*((R (K (K y z) x) u w)*v5)) = ((K (a (K y x) u w) z)*v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (e7965 (K (a (K y x) u w) z) (K (K y z) (1:X))))) (e7987 y x u w z (1:X) (1:X) v5)))
theorem e7989 [Identities X] (x y z u w : X) : ((K (a (K x y) z u) w)*x) = (x*(K (a (K x y) z u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j w)*x)) (e4601 x y z u))) (e2933 (a (K x y) z u) x w))
theorem e7990 [Identities X] (x y z u w : X) : ((K x (K y z))*((R (K (K y z) x) u w)*y)) = (y*(K (a (K y x) u w) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7988 x y z u w y))) (e7989 y x u w z))
theorem e7991 [Identities X] (x y z u w : X) : ((K x (K y z))*((R (K y (K z x)) u w)*y)) = (y*(K (a (K y x) u w) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*((R j u w)*y))) (e2589 y z x))) (e7990 x y z u w))
theorem e7992 [Identities X] (x y z u w : X) : ((K x (K y z))*((K y (K z (R x u w)))*y)) = (y*(K (a (K y x) u w) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*(j*y))) (e4941 y z x u w))) (e7991 x y z u w))
theorem e7993 [Identities X] (x y z u w : X) : ((K x (K y z))*(T y (K z (R x u w)))) = (y*(K (a (K y x) u w) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (Eq.symm (e2563 y (K z (R x u w)))))) (e7992 x y z u w))
theorem e7994 [Identities X] (x y z u w v5 : X) : (T ((K x y)*z) (K x (R u w v5))) = ((K x y)*(T z (K u (R x w v5)))) :=
  (Eq.trans (e2762 x y z (R u w v5)) (congrArg (fun j : X => ((K x y)*j)) (e4945 z x u w v5)))
theorem e7995 [Identities X] (x y z u w : X) : (T ((K x (K y z))*y) (K x (R z u w))) = (y*(K (a (K y x) u w) z)) :=
  (Eq.trans (e7994 x (K y z) y z u w) (e7993 x y z u w))
theorem e7996 [Identities X] (x y z u w : X) : (T (T x (K y z)) (K y (R z u w))) = (x*(K (a (K x y) u w) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y (R z u w)))) (e3357 y x z))) (e7995 y x z u w))
theorem e7997 [Identities X] (x y z u w : X) : (T x ((K y (R z u w))*(K z y))) = (x*(K (a (K x y) u w) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e7996 x y z u w)) (e6228 x y z (R z u w))))
theorem e7998 [Identities X] (x y z u w v5 : X) : (T x ((K y z)*(K (R u (s w u) v5) y))) = (T (T x (R (K u y) w v5)) (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) (K y z))) (e4420 u w v5 y))) (e7385 x (R u (s w u) v5) y z)))
theorem e7999 [Identities X] (x y z u w v5 : X) : (T x ((K y z)*(K (R u (s w u) v5) y))) = (T (T x (K y (R u w v5))) (K y z)) :=
  (Eq.trans (e7998 x y z u w v5) (congrArg (fun j : X => (T j (K y z))) (e4940 x u y w v5)))
theorem e8000 [Identities X] (x y z u w v5 : X) : (T x ((K y z)*(K (R u (s w u) v5) y))) = (T x ((K y z)*(K (R u w v5) y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7999 x y z u w v5))) (e6228 x y (R u w v5) z))
theorem e8001 [Identities X] (x y z u w v5 : X) : (T x ((K y z)*(R (K u y) w v5))) = (T x ((K y z)*(K (R u w v5) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((K y z)*j))) (e4420 u w v5 y))) (e8000 x y z u w v5))
theorem e8002 [Identities X] (x y z u w v5 : X) : (T x ((K y (R z u w))*(K v5 y))) = (T x ((K y v5)*(R (K z y) u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e8001 x y v5 z u w))) (e6229 x y v5 (R z u w))))
theorem e8003 [Identities X] (x y z u w : X) : (T x ((K y (R z u w))*(K z y))) = (T x (a (K z y) u w)) :=
  (Eq.trans (e8002 x y z u w z) (congrArg (fun j : X => (T x j)) (e7452 y z u w)))
theorem e8004 [Identities X] (x y z u w : X) : (x*(K (a (K x y) z u) w)) = (T x (a (K w y) z u)) :=
  (Eq.trans (Eq.symm (e7997 x y w z u)) (e8003 x y w z u))
theorem e8005 [Identities X] (x y z u w : X) : (K (a (K x y) z u) w) = (K x (a (K w y) z u)) :=
  (e2 x (K x (a (K w y) z u)) (T x (a (K w y) z u)) (K (a (K x y) z u) w) (Eq.symm (e2349 x (a (K w y) z u))) (e8004 x y z u w))
theorem e8006 [Identities X] (x y z u w : X) : (K x ((K y z)*(K (R z u w) y))) = (K y (a (K x z) u w)) :=
  (Eq.trans (e7967 x y z u w) (e8005 y z u w x))
theorem e8007 [Identities X] (x y z u w : X) : ((1:X)*((K x (K y z))*(R (K x (K y z)) u w))) = (a (K x (K y z)) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((1:X)*(j*(R (K x (K y z)) u w)))) (e3652 y z x))) (e7451 (K y z) x u w))
theorem e8008 [Identities X] (x y z u w : X) : ((1:X)*((K x (K y z))*(K y (K z (R x u w))))) = (a (K x (K y z)) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((1:X)*((K x (K y z))*j))) (e4765 x y z u w))) (e8007 x y z u w))
theorem e8009 [Identities X] (x y z u w : X) : ((1:X)*(K x ((K y z)*(K (R z u w) y)))) = (a (K z (K y x)) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((1:X)*j)) (e7977 z y x (R z u w)))) (e8008 z y x u w))
theorem e8010 [Identities X] (x y z u w : X) : ((1:X)*(K x (a (K y z) u w))) = (a (K z (K x y)) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((1:X)*j)) (e8006 y x z u w))) (e8009 y x z u w))
theorem e8011 [Identities X] (x y z u w : X) : (a (K x (K y z)) u w) = (K y (a (K z x) u w)) :=
  (Eq.symm (e4773 (K y (a (K z x) u w)) (a (K x (K y z)) u w) (e8010 y z x u w)))
theorem e8012 [Identities X] (x y z u w : X) : (a (K x (K y z)) u w) = (K x (a (K z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u w)) (e2620 y x z))) (e8011 y x z u w))
theorem e8013 [Identities X] (x y z u w : X) : (a (K x (K y z)) (u*y) w) = (K x (K z (b y (R y u w)))) :=
  (Eq.trans (e8012 x y z (u*y) w) (congrArg (fun j : X => (K x j)) (e7760 z y u w)))
theorem e8014 [Identities X] (x y z u : X) : ((K x y)*(K y (R x z u))) = (a (K y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e6811 y x z u))) (e7452 x y z u))
theorem e8015 [Identities X] (x y z u : X) : (a (K x y) (z*y) u) = (a (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (e8014 y x z u)) (e7453 y x z u)))
theorem e8016 [Identities X] (x y z u w : X) : (a (K x (K y z)) u w) = (K (a (K y x) u w) z) :=
  (Eq.symm (Eq.trans (e8005 y x u w z) (Eq.symm (e8011 x y z u w))))
theorem e8017 [Identities X] (x y z u w : X) : (K (a (K x y) (z*y) u) w) = (a (K y (K x w)) z u) :=
  (Eq.symm (Eq.trans (e8016 y x w z u) (congrArg (fun j : X => (K j w)) (Eq.symm (e8015 x y z u)))))
theorem e8018 [Identities X] (x y z u w : X) : (a (K x (K y z)) u w) = (K (a (K x y) u w) z) :=
  (Eq.symm (Eq.trans (e8005 x y u w z) (Eq.symm (e8012 x y z u w))))
theorem e8019 [Identities X] (x y z u w : X) : (a (K x (K y z)) (u*y) w) = (a (K y (K x z)) u w) :=
  (Eq.trans (e8018 x y z (u*y) w) (e8017 x y u w z))
theorem e8020 [Identities X] (x y z u w : X) : (K x (K y (b z (R z u w)))) = (a (K z (K x y)) u w) :=
  (Eq.trans (Eq.symm (e8013 x z y u w)) (e8019 x z y u w))
theorem e8021 [Identities X] (x y z u w : X) : (K x (K y ((R z u w)*(b z y)))) = (K x (K y (b z (R z u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e1355 z u w y))) (e7457 x y z (R z u w)))
theorem e8022 [Identities X] (x y z u w : X) : (K x (K y ((R z u w)*(b z y)))) = (a (K z (K x y)) u w) :=
  (Eq.trans (e8021 x y z u w) (e8020 x y z u w))
theorem e8023 [Identities X] (x y z u w : X) : (K x (K y ((R z u w)*(b z y)))) = (a (K x (K y z)) u w) :=
  (Eq.trans (e8022 x y z u w) (congrArg (fun j : X => (a j u w)) (Eq.symm (e2590 x y z))))
theorem e8024 [Identities X] (x y z u w : X) : (K x (K y ((R z u w)*(b z y)))) = (K x (K y (b (R z u w) z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8021 x y z u w))) (e4233 x y z (R z u w)))
theorem e8025 [Identities X] (x y z u w : X) : (K x (K y (b (R z u w) z))) = (a (K x (K y z)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (e8023 x y z u w)) (e8024 x y z u w)))
theorem e8026 [Identities X] (x y z u w : X) : (R (K x (b (R y z u) y)) y w) = (K x (s (y*w) ((R y z u)*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x j) y w)) (e6730 y z u))) (e3157 x y (R y z u) w))
theorem e8027 [Identities X] (x y z u w v5 : X) : (K x (K (b (R y z u) y) (R w y v5))) = (K x (K w (s (y*v5) ((R y z u)*v5)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8026 w y z u v5))) (e4772 x w (b (R y z u) y) y v5)))
theorem e8028 [Identities X] (x y z u w v5 : X) : (K x (K (R y z u) (b (R z w v5) z))) = (K x (K y (s (z*u) ((R z w v5)*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8027 x z w v5 y u)) (e3184 x (b (R z w v5) z) (R y z u))))

end AimBound.Cert
