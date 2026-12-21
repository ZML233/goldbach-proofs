import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq007

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:3349. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e4454 [Identities X] (x y : X) : (T (((K x (b x (1:X)))*y)*x) (b x (1:X))) = (R (b (b x (1:X)) y) (s (1:X) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*x) (b x (1:X)))) (e1980 x y))) (e4453 x (b (b x (1:X)) y)))
theorem e4455 [Identities X] (x y : X) : (T (x*(T y (b y (1:X)))) (b y (1:X))) = (R (b (b y (1:X)) x) (s (1:X) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b y (1:X)))) (e3286 y x))) (e4454 y x))
theorem e4456 [Identities X] (x : X) : (T (b x (1:X)) x) = (b (b (b x (1:X)) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e145 x (1:X)))) (e1485 x)))
theorem e4457 [Identities X] (x y : X) : (R x (b y (1:X)) (b (b y (1:X)) (1:X))) = (R x (b y (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2415 x y)) (e314 x (b y (1:X)))))
theorem e4458 [Identities X] (x y : X) : (R x (b y (1:X)) (b (b y (1:X)) (1:X))) = (R x (s (1:X) y) y) :=
  (Eq.symm (Eq.trans (e1079 x y) (Eq.symm (e4457 x y))))
theorem e4459 [Identities X] (x y : X) : (R x (b (b y (1:X)) (1:X)) (T (b y (1:X)) y)) = (R x (s (1:X) (b y (1:X))) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b (b y (1:X)) (1:X)) j)) (Eq.symm (e4456 y)))) (e4458 x (b y (1:X))))
theorem e4460 [Identities X] (x y : X) : (R x (b (b y (1:X)) (1:X)) (T (b y (1:X)) y)) = (R x y (b y (1:X))) :=
  (Eq.trans (e4459 x y) (congrArg (fun j : X => (R x j (b y (1:X)))) (e165 (1:X) y)))
theorem e4461 [Identities X] (x y : X) : (R x (T y (b y (1:X))) (T (b y (1:X)) y)) = (R x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (T (b y (1:X)) y))) (Eq.symm (e145 y (1:X))))) (e4460 x y))
theorem e4462 (x y : X) : (b (b x (1:X)) (R y x (b x (1:X)))) = (T (y*x) (b x (1:X))) :=
  (Eq.symm (Eq.trans (e13 (y*x) (b x (1:X))) (congrArg (fun j : X => (b (b x (1:X)) j)) (e314 y x))))
theorem e4463 [Identities X] (x y : X) : (b (b (T x (b x (1:X))) (1:X)) (R y (T x (b x (1:X))) (b (T x (b x (1:X))) (1:X)))) = (T ((b (b x (1:X)) (1:X))*(T y x)) (b (T x (b x (1:X))) (1:X))) :=
  (Eq.trans (e4462 (T x (b x (1:X))) y) (congrArg (fun j : X => (T j (b (T x (b x (1:X))) (1:X)))) (Eq.symm (e1481 x y))))
theorem e4464 [Identities X] (x y : X) : (b (T (b x (1:X)) x) (R y (T x (b x (1:X))) (b (T x (b x (1:X))) (1:X)))) = (T ((b (b x (1:X)) (1:X))*(T y x)) (b (T x (b x (1:X))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (R y (T x (b x (1:X))) (b (T x (b x (1:X))) (1:X))))) (e1485 x))) (e4463 x y))
theorem e4465 [Identities X] (x y : X) : (b (T (b x (1:X)) x) (R y (T x (b x (1:X))) (T (b x (1:X)) x))) = (T ((b (b x (1:X)) (1:X))*(T y x)) (b (T x (b x (1:X))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x (1:X)) x) (R y (T x (b x (1:X))) j))) (e1485 x))) (e4464 x y))
theorem e4466 [Identities X] (x y : X) : (T ((b (b x (1:X)) (1:X))*(T y x)) (b (T x (b x (1:X))) (1:X))) = (b (T (b x (1:X)) x) (R y x (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x (1:X)) x) j)) (e4461 y x))) (e4465 x y)))
theorem e4467 [Identities X] (x y : X) : (T (x*(T y (b y (1:X)))) (b (T y (b y (1:X))) (1:X))) = (b (T (b y (1:X)) y) (R x y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (T y (b y (1:X))) (1:X)))) (e1481 y x))) (e4466 y x))
theorem e4468 [Identities X] (x y : X) : (T (x*(T y (b y (1:X)))) (T (b y (1:X)) y)) = (b (T (b y (1:X)) y) (R x y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(T y (b y (1:X)))) j)) (e1485 y))) (e4467 x y))
theorem e4469 [Identities X] (x y : X) : (T x (T (b y (1:X)) y)) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e4456 y)))) (e1479 x (b y (1:X))))
theorem e4470 [Identities X] (x y : X) : (b (T (b x (1:X)) x) (R y x (b x (1:X)))) = (T (y*(T x (b x (1:X)))) (b x (1:X))) :=
  (Eq.trans (Eq.symm (e4468 y x)) (e4469 (y*(T x (b x (1:X)))) x))
theorem e4471 [Identities X] (x y : X) : (b (T (b x (1:X)) x) (R y x (b x (1:X)))) = (R (b (b x (1:X)) y) (s (1:X) x) x) :=
  (Eq.trans (e4470 x y) (e4455 y x))
theorem e4472 [Identities X] (x y : X) : (b (T (b x (1:X)) x) (R y x (b x (1:X)))) = (R (b (b x (1:X)) y) (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4471 x y))) (e1079 (b (b x (1:X)) y) x))
theorem e4473 [Identities X] (x y : X) : ((b (T x y) (1:X))*(b (b x (1:X)) (1:X))) = (b (T x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) (1:X)))) (e994 x y))) (e17 (b (T x y) x) (b (b x (1:X)) (1:X))))
theorem e4474 (x y : X) : (T (b x y) (T x (b x y))) = (b (T x (b x y)) y) :=
  (Eq.trans (e13 (b x y) (T x (b x y))) (congrArg (fun j : X => (b (T x (b x y)) j)) (e1157 x y)))
theorem e4475 [Identities X] (x : X) : (T (b x (1:X)) (T x (b x (1:X)))) = (T (b x (1:X)) x) :=
  (Eq.trans (e4474 x (1:X)) (e1485 x))
theorem e4476 [Identities X] (x y : X) : (b (T x y) (T (x*(T (b x (1:X)) x)) y)) = (T (b (T x y) (1:X)) (T x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (T (x*j) y))) (e4475 x))) (e538 x y (T x (b x (1:X)))))
theorem e4477 [Identities X] (x y : X) : (T (b (T x y) (1:X)) (T x (b x (1:X)))) = (T (b (T x y) (1:X)) x) :=
  (Eq.trans (Eq.symm (e4476 x y)) (e538 x y x))
theorem e4478 [Identities X] (x y : X) : (T (b (T x y) (1:X)) (b (b x (1:X)) (1:X))) = (T (b (T x y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (T x y) (1:X)) j)) (e145 x (1:X)))) (e4477 x y))
theorem e4479 [Identities X] (x y : X) : ((b (b x (1:X)) (1:X))*(T (b (T x y) (1:X)) x)) = ((b (T x y) (1:X))*(b (b x (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x (1:X)) (1:X))*j)) (e4478 x y))) (e23 (b (b x (1:X)) (1:X)) (b (T x y) (1:X))))
theorem e4480 [Identities X] (x y : X) : ((b (b x (1:X)) (1:X))*(T (b (T x y) (1:X)) x)) = (b (T x y) x) :=
  (Eq.trans (e4479 x y) (e4473 x y))
theorem e4481 [Identities X] (x y : X) : (b (T (b x (1:X)) x) (R (b (T x y) (1:X)) x (b x (1:X)))) = (T (b (T x y) x) (b (T x (b x (1:X))) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (T x (b x (1:X))) (1:X)))) (e4480 x y))) (e4466 x (b (T x y) (1:X)))))
theorem e4482 [Identities X] (x y : X) : (R (b (b x (1:X)) (b (T x y) (1:X))) (b x (1:X)) x) = (T (b (T x y) x) (b (T x (b x (1:X))) (1:X))) :=
  (Eq.trans (Eq.symm (e4472 x (b (T x y) (1:X)))) (e4481 x y))
theorem e4483 [Identities X] (x y : X) : (R (b (b x (1:X)) (b (T x y) (1:X))) (b x (1:X)) x) = (T (b (T x y) x) (T (b x (1:X)) x)) :=
  (Eq.trans (e4482 x y) (congrArg (fun j : X => (T (b (T x y) x) j)) (e1485 x)))
theorem e4484 [Identities X] (x y : X) : (R (b (b x (1:X)) (b (T x y) (1:X))) (b x (1:X)) x) = (T (b (T x y) x) (b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4483 x y))) (e4469 (b (T x y) x) x))
theorem e4485 [Identities X] (x y : X) : (T (K x y) (b y (1:X))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e313 y))) (e786 x y y (b y (1:X))))
theorem e4486 [Identities X] (x y : X) : (T (b x (1:X)) (K y x)) = (b x (1:X)) :=
  (e1 (K y x) (b x (1:X)) (e4485 y x))
theorem e4487 [Identities X] (x y : X) : (T (b x (1:X)) (b (T x y) x)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e4438 x y))) (e4486 x (b x (s x (s (b y x) (T x y))))))
theorem e4488 [Identities X] (x y : X) : (T (b (T x y) x) (b x (1:X))) = (b (T x y) x) :=
  (e1 (b x (1:X)) (b (T x y) x) (e4487 x y))
theorem e4489 [Identities X] (x y : X) : (R (b (b x (1:X)) (b (T x y) (1:X))) (b x (1:X)) x) = (b (T x y) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4484 x y))) (e4488 x y))
theorem e4490 [Identities X] (x y : X) : (R (b (T x y) x) (b x (1:X)) x) = (b (T x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b x (1:X)) x)) (e1231 x y))) (e4489 x y))
theorem e4491 [Identities X] (x y : X) : (L (b (T x y) x) (b x (1:X)) x) = (b (T x y) x) :=
  (Eq.trans (Eq.symm (e4451 x y)) (e4490 x y))
theorem e4492 [Identities X] (x y z u w : X) : (L (L (b (T x y) z) u w) (T x y) y) = (L (b (x*y) (y*z)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e493 x y z))) (e190 (b (T x y) z) (T x y) y u w)))
theorem e4493 [Identities X] (x y : X) : (L (b (T x y) x) (T x y) y) = (L (b (x*y) (y*x)) (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (T x y) y)) (e4491 x y))) (e4492 x y x (b x (1:X)) x))
theorem e4494 [Identities X] (x y : X) : (L (b (x*y) (y*x)) (b x (1:X)) x) = (b (x*y) (y*x)) :=
  (Eq.trans (Eq.symm (e4493 x y)) (e493 x y x))
theorem e4495 [Identities X] (x y : X) : (K x y) = (L (b (y*x) (x*y)) (b y (1:X)) y) :=
  (Eq.trans (e5 x y) (Eq.symm (e4494 y x)))
theorem e4496 [Identities X] (x y : X) : (L (K x y) (b y (1:X)) y) = (K x y) :=
  (Eq.symm (Eq.trans (e4495 x y) (congrArg (fun j : X => (L j (b y (1:X)) y)) (Eq.symm (e5 x y)))))
theorem e4497 [Identities X] (x y : X) : (K (b (x*y) (1:X)) x) = (K (b y (b x (1:X))) x) :=
  (Eq.trans (Eq.symm (e2821 y x (1:X) x)) (e4496 (b y (b x (1:X))) x))
theorem e4498 [Identities X] (x y z : X) : (K (s x ((y*z)*x)) y) = (K (b z (b y (1:X))) y) :=
  (Eq.trans (e4379 x (y*z) y) (e4497 y z))
theorem e4499 [Identities X] (x y z : X) : (K (s x (y*(z*x))) y) = (K (b z (b y (1:X))) y) :=
  (Eq.trans (Eq.symm (e4435 x y z x)) (e4498 x y z))
theorem e4500 [Identities X] (x y z : X) : (K (s (b x y) (z*y)) z) = (K (b x (b z (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (b x y) (z*j)) z)) (e3 x y))) (e4499 (b x y) z x))
theorem e4501 [Identities X] (x y z : X) : (K (s ((b x y)*x) (z*(s y (s y x)))) z) = (K (b (s x y) (b z (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s j (z*(s y (s y x)))) z)) (e4429 x y))) (e4500 (s x y) (s y (s y x)) z))
theorem e4502 [Identities X] (x y z u w : X) : (K (b (x*(K y z)) u) (T y w)) = (K (b x u) (T y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (x*j) u) (T y w))) (e2600 y w z))) (e2810 x (T y w) (T z w) u))
theorem e4503 [Identities X] (x y z u : X) : (K (b (x*(K y z)) u) (T y x)) = (K (s u (x*(K y z))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (x*(K y z)) u) j)) (e2651 y x z))) (e4094 (x*(K y z)) u y))
theorem e4504 [Identities X] (x y z u : X) : (K (b x y) (T z x)) = (K (s y (x*(K z u))) z) :=
  (Eq.trans (Eq.symm (e4502 x z u y x)) (e4503 x z u y))
theorem e4505 [Identities X] (x y z u : X) : (K (s x (y*(K z u))) z) = (K (s x y) z) :=
  (Eq.trans (Eq.symm (e4504 y x z u)) (e4094 y x z))
theorem e4506 [Identities X] (x y z : X) : (K (s x (y*z)) z) = (K (s x (z*y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x j) z)) (e6 y z))) (e4505 x (y*z) z y)))
theorem e4507 [Identities X] (x y z : X) : (K (s x ((y*x)*z)) z) = (K (b y (b z (1:X))) z) :=
  (Eq.trans (e4506 x (y*x) z) (e4499 x z y))
theorem e4508 [Identities X] (x y z : X) : (K (b (s x y) (b z (1:X))) z) = (K (s y (x*z)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s y (j*z)) z)) (e17 x y))) (e4507 y (s x y) z)))
theorem e4509 [Identities X] (x y z : X) : (K (s ((b x y)*x) (z*(s y (s y x)))) z) = (K (s y (x*z)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e4501 x y z))) (e4508 x y z))
theorem e4510 [Identities X] (x y z : X) : (K (R (b x y) x z) x) = (K (s (y*z) (x*z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e134 y z x))) (e3901 (s (y*z) (x*z)) x))
theorem e4511 [Identities X] (x y z : X) : (K (R (b x (s y z)) x (s y (s y z))) x) = (K (s ((b z y)*z) (x*(s y (s y z)))) x) :=
  (Eq.trans (e4510 x (s y z) (s y (s y z))) (congrArg (fun j : X => (K (s j (x*(s y (s y z)))) x)) (e2247 y z)))
theorem e4512 [Identities X] (x y z : X) : (K (R (b x (s y z)) x (s y (s y z))) x) = (K (s y (z*x)) x) :=
  (Eq.trans (e4511 x y z) (e4509 z y x))
theorem e4513 [Identities X] (x y z : X) : (K (s x (y*z)) z) = (K (b z (s x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e4423 (b z (s x y)) z (s x (s x y)))) (e4512 z x y)))
theorem e4514 [Identities X] (x y z u w : X) : (K (b x ((K y z)*u)) (T y w)) = (K (b x u) (T y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (j*u)) (T y w))) (e2600 y w z))) (e3733 x (T y w) (T z w) u))
theorem e4515 [Identities X] (x y z u : X) : (K (b x ((K y z)*u)) (T y u)) = (K (s ((K y z)*u) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x ((K y z)*u)) j)) (e2706 y z u))) (e2882 x ((K y z)*u) y))
theorem e4516 [Identities X] (x y z u : X) : (K (b x y) (T z y)) = (K (s ((K z u)*y) x) z) :=
  (Eq.trans (Eq.symm (e4514 x z u y y)) (e4515 x z u y))
theorem e4517 [Identities X] (x y z u : X) : (K (s ((K x y)*z) u) x) = (K (s z u) x) :=
  (Eq.trans (Eq.symm (e4516 u z x y)) (e2882 u z x))
theorem e4518 [Identities X] (x y z u w : X) : (K x (s ((K x y)*z) u)) = (b (w*(K (s z u) x)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (w*j) w)) (e4517 x y z u))) (e2475 w (s ((K x y)*z) u) x)))
theorem e4519 [Identities X] (x y z u : X) : (K x (s ((K x y)*z) u)) = (K x (s z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4518 x y z u x))) (e2386 x (s z u)))
theorem e4520 [Identities X] (x y z u : X) : (K x (s (y*(T x z)) u)) = (K x (s (y*x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (e2760 x z y))) (e4519 x (T z y) (y*x) u))
theorem e4521 [Identities X] (x y z : X) : ((s x (T y z))*(K y z)) = (s x y) :=
  (Eq.trans (Eq.symm (e2443 (s x (T y z)) y z)) (e403 x y z))
theorem e4522 [Identities X] (x y z : X) : ((s x (b y z))*(K (s z y) y)) = (s x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*(K (s z y) y))) (e43 z y))) (e4521 x (s z y) y))
theorem e4523 [Identities X] (x y z : X) : (K x (s y (s z x))) = (K x (s y (b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4522 y x z))) (e2745 x (s y (b x z)) (s z x)))
theorem e4524 [Identities X] (x y z : X) : (K x (s (y*x) z)) = (K x (s y (s z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e179 y z x))) (e3479 x (s y (s z x)) (s z x)))
theorem e4525 [Identities X] (x y z : X) : (K x (s (y*x) z)) = (K x (s y (b x z))) :=
  (Eq.trans (e4524 x y z) (e4523 x y z))
theorem e4526 [Identities X] (x y z u : X) : (K x (s (y*(T x z)) u)) = (K x (s y (b x u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4520 x y z u))) (e4525 x y u))
theorem e4527 [Identities X] (x y z : X) : (K x (s (b x y) (b x z))) = (K x (s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j z))) (e1157 x y))) (e4526 x (b x y) (b x y) z)))
theorem e4528 [Identities X] (x y z : X) : (K x (s (b x y) (s z x))) = (K x (s y z)) :=
  (Eq.trans (e4523 x (b x y) z) (e4527 x y z))
theorem e4529 [Identities X] (x y z : X) : (K x (s (b x y) z)) = (K x (s y (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (b x y) j))) (e15 z x))) (e4528 x y (z*x)))
theorem e4530 [Identities X] (x y z u : X) : (b (x*(K y (s z (u*y)))) x) = (K (s (b y z) u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) x)) (e4529 y z u))) (e2475 x y (s (b y z) u)))
theorem e4531 [Identities X] (x y z : X) : (K (s (b x y) z) x) = (K (s y (z*x)) x) :=
  (Eq.trans (Eq.symm (e4530 (s y (z*x)) x y z)) (e2386 (s y (z*x)) x))
theorem e4532 [Identities X] (x y z : X) : (K (s (b x y) z) x) = (K (b x (s y z)) x) :=
  (Eq.trans (e4531 x y z) (e4513 y z x))
theorem e4533 [Identities X] (x y z : X) : ((K (b x (s y z)) x)*z) = (z*(K (b z (b x y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e4532 x y z))) (e3625 (b x y) z x))
theorem e4534 [Identities X] (x y z : X) : (K (b x (s y z)) (T x z)) = (K (b z (b x y)) x) :=
  (e2957 (b x (s y z)) x z (K (b z (b x y)) x) (e4533 x y z))
theorem e4535 [Identities X] (x y z : X) : (K (b x (s y z)) (T x z)) = (K (b x (s y z)) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (s y z)) (T x j))) (e17 y z))) (e4006 x (s y z) z)))
theorem e4536 [Identities X] (x y z : X) : (K (b x (s y z)) (T x y)) = (K (b z (b x y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e4534 x y z)) (e4535 x y z)))
theorem e4537 [Identities X] (x y z u : X) : (K (T x y) (b x (s y z))) = (b (u*(K (b z (b x y)) x)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*j) u)) (e4536 x y z))) (e2475 u (b x (s y z)) (T x y))))
theorem e4538 [Identities X] (x y z : X) : (K (T x y) (b x (s y z))) = (K x (b z (b x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4537 x y z x))) (e2386 x (b z (b x y))))
theorem e4539 [Identities X] (x y z : X) : (K x (T (b x (s y z)) y)) = (K x (b z (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4538 x y z)) (e2562 x y (b x (s y z)))))
theorem e4540 [Identities X] (x y z : X) : (K x (b (b y z) (b x z))) = (K x (T (b x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b x j) z))) (e165 z y))) (e4539 x z (b y z))))
theorem e4541 [Identities X] (x y z : X) : (K x (b x (T y z))) = (K x (T (b x y) z)) :=
  (Eq.trans (Eq.symm (e4296 x y z)) (e4540 x y z))
theorem e4542 [Identities X] (x y : X) : (s (b x (T y (b x (1:X)))) (b x y)) = (K y (b x (1:X))) :=
  (e19 (K y (b x (1:X))) (b x y) (b x (T y (b x (1:X)))) (e4077 y x))
theorem e4543 [Identities X] (x y z : X) : (s (b (s x y) (T (x*(K y z)) (b (s x y) (1:X)))) (T y z)) = (K (x*(K y z)) (b (s x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (s x y) (T (x*(K y z)) (b (s x y) (1:X)))) j)) (e4075 x y z))) (e4542 (s x y) (x*(K y z))))
theorem e4544 [Identities X] (x y z : X) : (K (x*(K y z)) (b (s x y) (1:X))) = (s (T (x*(s y x)) z) (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T y z))) (e4074 x y z))) (e4543 x y z)))
theorem e4545 [Identities X] (x y : X) : ((K (b x y) x)*(x*(s y x))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(s y x)))) (e4084 y x))) (e17 y (x*(s y x))))
theorem e4546 [Identities X] (x y : X) : (s (x*(s y x)) y) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(s y x)) j)) (e4545 x y))) (e2831 (x*(s y x)) (b x y) x))
theorem e4547 [Identities X] (x y z : X) : (s (T (x*(s y x)) z) (T y z)) = (K x (b x (T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T y z))) (Eq.symm (e2136 x y z)))) (e4546 x (T y z)))
theorem e4548 [Identities X] (x y z : X) : (K (x*(K y z)) (b (s x y) (1:X))) = (K x (b x (T y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4544 x y z))) (e4547 x y z))
theorem e4549 [Identities X] (x y z u : X) : (K (T (x*(K y z)) x) u) = (K ((K y z)*x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e4095 x y z x))) (e2515 (x*(K y z)) x u)))
theorem e4550 [Identities X] (x y z u : X) : ((K ((K x y)*z) u)*z) = (z*(K (z*(K x y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e4549 z x y u))) (e2933 (z*(K x y)) z u))
theorem e4551 [Identities X] (x y z u : X) : (K (x*(K y z)) (b (s x u) (1:X))) = (K ((K y z)*x) (b x u)) :=
  (Eq.symm (e16 (K (x*(K y z)) (b (s x u) (1:X))) x (x*(K (x*(K y z)) (b x u))) (K ((K y z)*x) (b x u)) (e2959 (x*(K y z)) x u) (e4550 y z x (b x u))))
theorem e4552 [Identities X] (x y z : X) : (K ((K x y)*z) (b z x)) = (K z (b z (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4548 z x y)) (e4551 z x y x)))
theorem e4553 [Identities X] (x y z : X) : (K ((K x y)*z) (b z x)) = (K z (T (b z x) y)) :=
  (Eq.trans (e4552 x y z) (e4541 z x y))
theorem e4554 [Identities X] (x y z : X) : ((K x (T (b x y) z))*((K y z)*x)) = (T ((K y z)*x) (b x y)) :=
  (Eq.symm (Eq.trans (e2563 ((K y z)*x) (b x y)) (congrArg (fun j : X => (j*((K y z)*x))) (e4553 y z x))))
theorem e4555 [Identities X] (x y z : X) : (K x (K y (y*z))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3050 y z))) (e3335 x y z))
theorem e4556 [Identities X] (x y z : X) : (K x (K y (y*z))) = (K y (K x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4555 x y z))) (e2620 x y z))
theorem e4557 [Identities X] (x y z : X) : (K x (K y (x*z))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4556 y x z)) (e2620 y x (x*z))))
theorem e4558 [Identities X] (x y z : X) : (K x (K y (x*z))) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4557 x y z))) (e3184 x y z))
theorem e4559 [Identities X] (x y z : X) : (K x (K (x*y) z)) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4558 x z y)) (e3184 x z (x*y))))
theorem e4560 [Identities X] (x y z : X) : (K x (K (b x y) z)) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K j z))) (e3 x y))) (e4559 x (b x y) z)))
theorem e4561 [Identities X] (x y z u : X) : ((K x (K y z))*((K z y)*u)) = ((T (K z y) x)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z y)*u))) (e2541 z y x))) (e2577 (K z y) x u))
theorem e4562 [Identities X] (x y z u : X) : ((K x (K y z))*((K z y)*u)) = ((K z (T y x))*u) :=
  (Eq.trans (e4561 x y z u) (congrArg (fun j : X => (j*u)) (Eq.symm (e2558 z y x))))
theorem e4563 [Identities X] (x y z u : X) : ((K x (K y z))*((K x y)*u)) = ((K x (T y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K x y)*u))) (e2585 z y x))) (e4562 z y x u))
theorem e4564 [Identities X] (x y z u : X) : ((K x (K y z))*((K x (b x y))*u)) = ((K x (T (b x y) z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K x (b x y))*u))) (e4560 x y z))) (e4563 x (b x y) z u))
theorem e4565 [Identities X] (x y z : X) : ((T x y)*(T (T y x) z)) = ((T y z)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(T j z))) (e1744 y x))) (e99 (T x y) y z))
theorem e4566 [Identities X] (x y z : X) : ((T x y)*(T (T y z) x)) = ((T y z)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e63 y x z))) (e4565 x y z))
theorem e4567 [Identities X] (x y z : X) : ((K x y)*((T y z)*x)) = ((T y z)*(T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2759 x y (T y z)))) (e4566 x y z))
theorem e4568 [Identities X] (x y z : X) : ((K x y)*((T x z)*(T y x))) = ((T x z)*y) :=
  (e2616 y x ((T x z)*y) ((T x z)*(T y x)) (e4567 y x z))
theorem e4569 [Identities X] (x y z : X) : ((K x y)*((K x z)*(y*x))) = ((T x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e2759 x z y)))) (e4568 x y z))
theorem e4570 [Identities X] (x y z : X) : ((K x (T (b x y) z))*((K y z)*x)) = ((T x (b x y))*(K y z)) :=
  (Eq.trans (Eq.symm (e4564 x y z ((K y z)*x))) (e4569 x (K y z) (b x y)))
theorem e4571 [Identities X] (x y z : X) : (T ((K x y)*z) (b z x)) = ((T z (b z x))*(K x y)) :=
  (Eq.trans (Eq.symm (e4554 z x y)) (e4570 z x y))
theorem e4572 [Identities X] (x y z : X) : ((s (x*y) x)*z) = (y*((K x y)*z)) :=
  (Eq.trans (Eq.symm (e2619 x y z)) (e3474 x y z))
theorem e4573 [Identities X] (x y z : X) : ((s (x*y) x)*(x*z)) = (y*((T x y)*z)) :=
  (Eq.trans (e4572 x y (x*z)) (congrArg (fun j : X => (y*j)) (e2577 x y z)))
theorem e4574 [Identities X] (x y z : X) : ((b x y)*((T x (b x y))*z)) = ((s y x)*(x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s j x)*(x*z))) (e3 x y))) (e4573 x (b x y) z)))
theorem e4575 [Identities X] (x y z : X) : ((b x y)*(T ((K y z)*x) (b x y))) = ((s y x)*(x*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (Eq.symm (e4571 y z x)))) (e4574 x y (K y z)))
theorem e4576 [Identities X] (x y z : X) : (((K x y)*z)*(b z x)) = ((s x z)*(z*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4575 z x y)) (e23 (b z x) ((K x y)*z))))
theorem e4577 [Identities X] (x y z u : X) : (K x (b ((K x y)*z) u)) = (K x (b z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2556 x y z))) (e2813 x ((K x y)*z) (T y z) u)))
theorem e4578 [Identities X] (x y z u : X) : (K x (b (y*z) (((K x u)*y)*z))) = (K x (a (K x u) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e267 (K x u) y z)))) (e4577 x u (y*z) (((K x u)*y)*z))))
theorem e4579 [Identities X] (x y z u : X) : (K x (R (T (K x y) (z*u)) z u)) = (K x (a (K x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2020 z u (K x y)))) (e4578 x z u y))
theorem e4580 [Identities X] (x y z u : X) : ((R (K x y) z u)*x) = (x*(R (K x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j z u))) (e1888 x y))) (e56 x (K x y) z u)))
theorem e4581 [Identities X] (x y z u : X) : (T x (R (K x y) z u)) = x :=
  (e25 (R (K x y) z u) x x (e4580 x y z u))
theorem e4582 [Identities X] (x y z u : X) : (K x (R (K x y) z u)) = (1:X) :=
  (e0 x (R (K x y) z u) (e4581 x y z u))
theorem e4583 [Identities X] (x y z u w : X) : (K x (R (T (K x y) z) u w)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R j u w))) (e3324 x y z))) (e4582 x (b (T (s (1:X) y) z) (1:X)) u w))
theorem e4584 [Identities X] (x y z u : X) : (K x (a (K x y) z u)) = (1:X) :=
  (Eq.trans (Eq.symm (e4579 x y z u)) (e4583 x y (z*u) z u))
theorem e4585 [Identities X] (x y z u : X) : (T x (a (K x y) z u)) = x :=
  (e627 x (a (K x y) z u) (e4584 x y z u))
theorem e4586 [Identities X] (x y z u w : X) : (T (T x y) (a (K x z) u w)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e4585 x z u w))) (e63 x (a (K x z) u w) y)))
theorem e4587 (x y z : X) : ((x*(y*z))*(a x y z)) = ((x*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*z))*j)) (Eq.symm (e267 x y z)))) (e3 (x*(y*z)) ((x*y)*z)))
theorem e4588 (x y z : X) : ((x*y)*(a x z (b z y))) = ((x*z)*(b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(a x z (b z y)))) (e3 z y))) (e4587 x z (b z y)))
theorem e4589 (x y z : X) : (s ((x*y)*(b y z)) (T (x*z) (a x y (b y z)))) = (a x y (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (x*z) (a x y (b y z))))) (e4588 x z y))) (e450 (x*z) (a x y (b y z))))
theorem e4590 [Identities X] (x y z : X) : (s (((K x y)*z)*(b z x)) (T (T x y) (a (K x y) z (b z x)))) = (a (K x y) z (b z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (((K x y)*z)*(b z x)) (T j (a (K x y) z (b z x))))) (Eq.symm (e2563 x y)))) (e4589 (K x y) z x))
theorem e4591 [Identities X] (x y z : X) : (s (((K x y)*z)*(b z x)) (T x y)) = (a (K x y) z (b z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (((K x y)*z)*(b z x)) j)) (e4586 x y y z (b z x)))) (e4590 x y z))
theorem e4592 [Identities X] (x y z : X) : (s ((s x y)*(y*(K x z))) (T x z)) = (a (K x z) y (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T x z))) (e4576 x z y))) (e4591 x z y))
theorem e4593 [Identities X] (x y z u : X) : (b (x*y) ((x*(y*(K z u)))*(K u z))) = (a x y (K u z)) :=
  (Eq.trans (e3065 x y z u z) (e3676 z u y x))
theorem e4594 (x y z : X) : (b ((s x y)*(y*z)) (x*z)) = (a (s x y) y z) :=
  (Eq.symm (Eq.trans (e267 (s x y) y z) (congrArg (fun j : X => (b ((s x y)*(y*z)) (j*z))) (e17 x y))))
theorem e4595 [Identities X] (x y z : X) : (b ((s x y)*(y*(K z x))) (s (z*x) z)) = (a (s x y) y (K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x y)*(y*(K z x))) j)) (Eq.symm (e2350 z x)))) (e4594 x y (K z x)))
theorem e4596 [Identities X] (x y z : X) : (b ((s x y)*(y*(K z x))) (s (z*x) z)) = (b ((s x y)*y) (((s x y)*(y*(K x z)))*(K z x))) :=
  (Eq.trans (e4595 x y z) (Eq.symm (e4593 (s x y) y x z)))
theorem e4597 [Identities X] (x y z : X) : (b ((s x y)*(y*(K z x))) (s (z*x) z)) = (b x (((s x y)*(y*(K x z)))*(K z x))) :=
  (Eq.trans (e4596 x y z) (congrArg (fun j : X => (b j (((s x y)*(y*(K x z)))*(K z x)))) (e17 x y)))
theorem e4598 [Identities X] (x y z : X) : (b x (y*(K z x))) = (T (s y (T x z)) x) :=
  (Eq.symm (Eq.trans (e13 (s y (T x z)) x) (congrArg (fun j : X => (b x j)) (e2709 y x z))))
theorem e4599 [Identities X] (x y z : X) : (T (s ((s x y)*(y*(K x z))) (T x z)) x) = (b ((s x y)*(y*(K z x))) (s (z*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e4597 x y z))) (e4598 x ((s x y)*(y*(K x z))) z)))
theorem e4600 [Identities X] (x y z : X) : (b ((s x y)*(y*(K z x))) (s (z*x) z)) = (T (a (K x z) y (b y x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e4592 x y z))) (e4599 x y z)))
theorem e4601 [Identities X] (x y z u : X) : (T (a (K x y) z u) x) = (a (K x y) z u) :=
  (e1 x (a (K x y) z u) (e4585 x y z u))
theorem e4602 [Identities X] (x y z : X) : (b ((s x y)*(y*(K z x))) (s (z*x) z)) = (a (K x z) y (b y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4600 x y z))) (e4601 x z y (b y x)))
theorem e4603 [Identities X] (x y z : X) : (a (K x y) z (b z x)) = (a (s x z) z (K y x)) :=
  (Eq.trans (Eq.symm (e4602 x z y)) (e4595 x z y))
theorem e4604 [Identities X] (x y z : X) : (a (K (x*y) z) y (b y (x*y))) = (a x y (K z (x*y))) :=
  (Eq.trans (e4603 (x*y) z y) (congrArg (fun j : X => (a j y (K z (x*y)))) (e15 x y)))
theorem e4605 [Identities X] (x y z : X) : (a (K (x*y) z) y (T x y)) = (a x y (K z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (K (x*y) z) y j)) (Eq.symm (e13 x y)))) (e4604 x y z))
theorem e4606 (x y z : X) : ((x*(y*z))*(a x z (T y z))) = ((x*z)*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(a x z (T y z)))) (e23 z y))) (e4587 x z (T y z)))
theorem e4607 [Identities X] (x y z : X) : ((T (x*y) z)*(a (K (x*y) z) y (T x y))) = (((K (x*y) z)*y)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a (K (x*y) z) y (T x y)))) (Eq.symm (e2563 (x*y) z)))) (e4606 (K (x*y) z) x y))
theorem e4608 [Identities X] (x y z : X) : ((T (x*y) z)*(a x y (K z (x*y)))) = (((K (x*y) z)*y)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (x*y) z)*j)) (e4605 x y z))) (e4607 x y z))
theorem e4609 [Identities X] (x y z u : X) : ((x*(K y z))*(K u y)) = (x*((K y z)*(K u y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3028 x y z u))) (e2666 x u y z))
theorem e4610 [Identities X] (x y z u : X) : (L (K x y) (K y z) u) = (K x y) :=
  (e230 u (K y z) (K x y) (K x y) (e4609 u y z x))
theorem e4611 [Identities X] (x y z u w v5 : X) : (L (L (K x y) z u) (K y w) v5) = (L (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e4610 x y w v5))) (e190 (K x y) (K y w) v5 z u)))
theorem e4612 [Identities X] (x y z u w : X) : (s x (L (K y z) u w)) = (x*(L (K z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2478 x z y u w))) (e165 x (x*(L (K z y) u w))))
theorem e4613 [Identities X] (x y z u w v5 v6 : X) : (s x (L (L (K y z) u w) (K z v5) v6)) = (x*(L (K z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e4611 y z u w v5 v6)))) (e4612 x y z u w))
theorem e4614 (x y z : X) : (s x (L y z (s x (z*y)))) = ((s x (z*y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e30 y z (s x (z*y)))))) (e712 x ((s x (z*y))*z) (z*y)))
theorem e4615 [Identities X] (x y z u w v5 : X) : ((s x ((K y z)*(L (K u y) w v5)))*(K y z)) = (x*(L (K y u) w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4613 x u y w v5 z (s x ((K y z)*(L (K u y) w v5))))) (e4614 x (L (K u y) w v5) (K y z))))
theorem e4616 [Identities X] (x y z u w : X) : ((s x (a y z (K u w)))*(K u w)) = (x*(L (K u w) z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*(K u w))) (e3071 u w z y))) (e4615 x u w w z y))
theorem e4617 [Identities X] (x y z u w v5 : X) : (L (K x y) (L (K z x) u w) v5) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x y) j v5)) (e3062 z u w x))) (e2664 x y (s (1:X) (L (s (1:X) z) u w)) v5))
theorem e4618 [Identities X] (x y z u w v5 : X) : ((x*(L (K y z) u w))*(K z v5)) = (x*((L (K y z) u w)*(K z v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(L (K y z) u w))*j)) (e4617 z v5 y u w x))) (e37 x (L (K y z) u w) (K z v5)))
theorem e4619 [Identities X] (x y z u w v5 : X) : ((x*(L (K y z) u w))*(K z v5)) = (x*((K z v5)*(L (K y z) u w))) :=
  (Eq.trans (e4618 x y z u w v5) (congrArg (fun j : X => (x*j)) (e3068 y z u w v5)))
theorem e4620 [Identities X] (x y z u w v5 : X) : ((x*((K y z)*(L (K u y) w v5)))*(K z y)) = (x*(L (K u y) w v5)) :=
  (e2501 (x*(L (K u y) w v5)) y z (x*((K y z)*(L (K u y) w v5))) (e4619 x u y w v5 z))
theorem e4621 [Identities X] (x y z u w : X) : ((x*(a y z (K u w)))*(K w u)) = (x*(L (K w u) z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K w u))) (e3071 u w z y))) (e4620 x u w w z y))
theorem e4622 [Identities X] (x y z u w : X) : (s x (a y z (K u w))) = (x*(a y z (K w u))) :=
  (Eq.symm (e16 (s x (a y z (K u w))) (K u w) (x*(L (K u w) z y)) (x*(a y z (K w u))) (e4616 x y z u w) (e4621 x y z w u)))
theorem e4623 (x y z : X) : (s ((x*y)*z) (a x y z)) = (x*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*z) j)) (Eq.symm (e267 x y z)))) (e165 ((x*y)*z) (x*(y*z))))
theorem e4624 [Identities X] (x y z : X) : (s (T (x*y) z) (a x y (K (x*y) z))) = (x*(y*(K (x*y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (a x y (K (x*y) z)))) (Eq.symm (e2349 (x*y) z)))) (e4623 x y (K (x*y) z)))
theorem e4625 [Identities X] (x y z : X) : ((T (x*y) z)*(a x y (K z (x*y)))) = (x*(y*(K (x*y) z))) :=
  (Eq.trans (Eq.symm (e4622 (T (x*y) z) x y (x*y) z)) (e4624 x y z))
theorem e4626 [Identities X] (x y z : X) : (((K (x*y) z)*y)*(T x y)) = (x*(y*(K (x*y) z))) :=
  (Eq.trans (Eq.symm (e4608 x y z)) (e4625 x y z))
theorem e4627 [Identities X] (x y : X) : (b (x*(K y x)) (1:X)) = (b x (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2350 y x))) (e2604 y x))
theorem e4628 [Identities X] (x y z : X) : (x*(b y (T (y*(b x (b y (1:X)))) z))) = ((K (b x (1:X)) z)*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e248 y (b x (b y (1:X))) z))) (e2850 x (b y (1:X)) z))
theorem e4629 [Identities X] (x y z u : X) : (x*(L (b x (b x (y*x))) z u)) = (T (x*(L (b x y) z u)) x) :=
  (Eq.symm (e25 x (x*(L (b x (b x (y*x))) z u)) (x*(L (b x y) z u)) (e1260 x x y z u)))
theorem e4630 [Identities X] (x y z u : X) : (T (x*(L (b x y) z u)) x) = (x*(L (b x (T y x)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L (b x j) z u))) (Eq.symm (e13 y x)))) (e4629 x y z u)))
theorem e4631 [Identities X] (x y z u : X) : (b x (T (x*(L (b x y) z u)) x)) = (L (b x (T y x)) z u) :=
  (e117 x (L (b x (T y x)) z u) (T (x*(L (b x y) z u)) x) (Eq.symm (e4630 x y z u)))
theorem e4632 [Identities X] (x y z u : X) : (L (b x (T (x*y) x)) z u) = (b x (T (x*(L y z u)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (x*(L j z u)) x))) (e9 x y))) (e4631 x (x*y) z u)))
theorem e4633 [Identities X] (x y z u : X) : ((x*y)*(z*(T (b z (L (b y z) y x)) u))) = ((x*(K (b y (1:X)) u))*z) :=
  (Eq.trans (e2367 x y z u) (congrArg (fun j : X => ((x*j)*z)) (e2360 y u)))
theorem e4634 [Identities X] (x y z u : X) : ((x*y)*(b z (T (z*(L (b y (b z (1:X))) y x)) u))) = ((x*(K (b y (1:X)) u))*(b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e248 z (L (b y (b z (1:X))) y x) u))) (e4633 x y (b z (1:X)) u))
theorem e4635 [Identities X] (x y z : X) : ((x*y)*(L (b z (T (z*(b y (b z (1:X)))) z)) y x)) = ((x*(K (b y (1:X)) z))*(b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e4632 z (b y (b z (1:X))) y x)))) (e4634 x y z z))
theorem e4636 [Identities X] (x y z : X) : (x*(y*(b z (T (z*(b y (b z (1:X)))) z)))) = ((x*(K (b y (1:X)) z))*(b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4635 x y z)) (e37 x y (b z (T (z*(b y (b z (1:X)))) z)))))
theorem e4637 [Identities X] (x y z : X) : ((x*(K (b y (1:X)) z))*(b z (1:X))) = (x*((K (b y (1:X)) z)*(b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4628 y z z))) (e4636 x y z)))
theorem e4638 [Identities X] (x y z : X) : ((x*(K (b y (1:X)) z))*(b z (1:X))) = (x*(b (T z (b y (1:X))) (1:X))) :=
  (Eq.trans (e4637 x y z) (congrArg (fun j : X => (x*j)) (e2842 (b y (1:X)) z (1:X))))
theorem e4639 [Identities X] (x y z : X) : ((x*(K y z))*(b z (1:X))) = (x*(b (T z (b (s (1:X) y) (1:X))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K j z))*(b z (1:X)))) (e97 (1:X) y))) (e4638 x (s (1:X) y) z))
theorem e4640 [Identities X] (x y z : X) : ((x*(K y z))*(b z (1:X))) = (x*(b (T z y) (1:X))) :=
  (Eq.trans (e4639 x y z) (congrArg (fun j : X => (x*(b (T z j) (1:X)))) (e97 (1:X) y)))
theorem e4641 [Identities X] (x y z : X) : ((x*(K y z))*(b z (1:X))) = (x*(b z (K y z))) :=
  (Eq.trans (e4640 x y z) (congrArg (fun j : X => (x*j)) (e2949 z y)))
theorem e4642 [Identities X] (x y z : X) : ((x*(b y (1:X)))*(K z (b (b y (1:X)) (1:X)))) = ((x*(K z y))*(b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b y (1:X)))) (e2432 z y))) (e2612 x z (b y (1:X)))))
theorem e4643 [Identities X] (x y z : X) : ((x*(K y z))*(b z (1:X))) = ((x*(b z (1:X)))*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(b z (1:X)))*j)) (e2432 y z))) (e4642 x z y)))
theorem e4644 [Identities X] (x y z : X) : ((x*(b y (1:X)))*(K z y)) = (x*(b y (K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4641 x z y)) (e4643 x z y)))
theorem e4645 [Identities X] (x y : X) : ((b x (1:X))*(K y x)) = (b x (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e4496 y x))) (e247 x (K y x))))
theorem e4646 [Identities X] (x y z : X) : (s ((x*(b y (1:X)))*(K z y)) (b y (K z y))) = (R x (b y (1:X)) (K z y)) :=
  (Eq.symm (Eq.trans (e48 x (b y (1:X)) (K z y)) (congrArg (fun j : X => (s ((x*(b y (1:X)))*(K z y)) j)) (e4645 y z))))
theorem e4647 [Identities X] (x y z : X) : (s (x*(b y (K z y))) (b y (K z y))) = (R x (b y (1:X)) (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (K z y)))) (e4644 x y z))) (e4646 x y z))
theorem e4648 [Identities X] (x y z : X) : (R x (b y (1:X)) (K z y)) = x :=
  (Eq.trans (Eq.symm (e4647 x y z)) (e15 x (b y (K z y))))
theorem e4649 [Identities X] (x y z u : X) : (R x (b y (1:X)) (K z (T y u))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b y (1:X)) j)) (e2562 z u y))) (e4648 x y (T z u)))
theorem e4650 [Identities X] (x y z u : X) : (R x (b (y*(K z y)) (1:X)) (K u y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b (y*(K z y)) (1:X)) (K u j))) (e2592 y z))) (e4649 x (y*(K z y)) u z))
theorem e4651 [Identities X] (x y z u : X) : (R x (b y (K y z)) (K u y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (K u y))) (e4627 y z))) (e4650 x y z u))
theorem e4652 [Identities X] (x y z : X) : (R x y (K z (b y (1:X)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (K z (b y (1:X))))) (e972 y))) (e4651 x (b y (1:X)) y z))
theorem e4653 [Identities X] (x y z u : X) : (R x (b y z) (K u (b z y))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b y z) j)) (e2484 u y z))) (e4652 x (b y z) u))
theorem e4654 [Identities X] (x y z : X) : (b x (y*(K z (b y x)))) = ((b x y)*(K z (b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(K z (b y x))))) (e4653 x x y z))) (e3411 x y (K z (b y x))))
theorem e4655 [Identities X] (x y z : X) : (L (b (T (b x y) z) (1:X)) (b x y) x) = (b y (x*(K z (b x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y (x*j))) (Eq.symm (e2662 z (b x y))))) (e1253 y x (b (T (b x y) z) (1:X)))))
theorem e4656 [Identities X] (x y z u : X) : (b (T x y) (T (x*(L (b x (1:X)) z u)) y)) = (L (b (T x y) (1:X)) z u) :=
  (e117 (T x y) (L (b (T x y) (1:X)) z u) (T (x*(L (b x (1:X)) z u)) y) (e499 x y z u))
theorem e4657 [Identities X] (x y z : X) : (b (T (b x y) z) (T ((b x y)*(b y x)) z)) = (L (b (T (b x y) z) (1:X)) (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (b x y) z) (T ((b x y)*j) z))) (e164 x y))) (e4656 (b x y) z (b x y) x))
theorem e4658 [Identities X] (x y z : X) : (b (T (b x y) z) (T ((b x y)*(b y x)) z)) = (b y (x*(K z (b x y)))) :=
  (Eq.trans (e4657 x y z) (e4655 x y z))
theorem e4659 [Identities X] (x y z : X) : ((T (b x y) z)*(b y (x*(K z (b x y))))) = (T ((b x y)*(b y x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x y) z)*j)) (e4658 x y z))) (e3 (T (b x y) z) (T ((b x y)*(b y x)) z)))
theorem e4660 [Identities X] (x y z : X) : ((T (b x y) z)*((b y x)*(K z (b x y)))) = (T ((b x y)*(b y x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x y) z)*j)) (e4654 y x z))) (e4659 x y z))
theorem e4661 [Identities X] (x y z : X) : (T (b (x*y) x) (K z y)) = (L (b y (1:X)) y x) :=
  (Eq.trans (e250 x y (K z y)) (congrArg (fun j : X => (L j y x)) (e4486 y z)))
theorem e4662 [Identities X] (x y z : X) : (T (b x y) (K z (b y x))) = (L (b (b y x) (1:X)) (b y x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b j y) (K z (b y x)))) (e3 y x))) (e4661 y (b y x) z))
theorem e4663 [Identities X] (x y z : X) : (T (b x y) (K z (b y x))) = (b x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e4662 x y z))) (e164 y x))
theorem e4664 [Identities X] (x y z : X) : ((K x (b y z))*(b z y)) = ((b z y)*(K x (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y z))*j)) (e4663 z y x))) (e23 (K x (b y z)) (b z y)))
theorem e4665 [Identities X] (x y z : X) : ((T (b x y) z)*((b y x)*(K z (b x y)))) = ((b x y)*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x y) z)*j)) (e4664 z x y))) (e3937 (b x y) z (b y x)))
theorem e4666 [Identities X] (x y z : X) : (T ((b x y)*(b y x)) z) = ((b x y)*(b y x)) :=
  (Eq.trans (Eq.symm (e4660 x y z)) (e4665 x y z))
theorem e4667 [Identities X] (x y z : X) : (T x ((b y z)*(b z y))) = x :=
  (e1 ((b y z)*(b z y)) x (e4666 y z x))
theorem e4668 [Identities X] (x y z : X) : (T x (y*(b (z*y) z))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*(b (z*y) z)))) (e9 z y))) (e4667 x z (z*y)))
theorem e4669 [Identities X] (x y z : X) : (T (x*(b (y*x) y)) z) = (x*(b (y*x) y)) :=
  (e1 z (x*(b (y*x) y)) (e4668 z x y))
theorem e4670 [Identities X] (x y z : X) : (T (x*(L (b x (1:X)) x y)) z) = (x*(b (y*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) z)) (Eq.symm (e38 x y)))) (e4669 x y z))
theorem e4671 [Identities X] (x y : X) : (x*((b y x)*(T (b (b y x) (1:X)) x))) = (((b x y)*x)*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x j)*x)*(b y x))) (e165 x y))) (e1610 x (b y x))))
theorem e4672 [Identities X] (x y : X) : (((b x y)*x)*(b y x)) = (x*(b y ((b x y)*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1305 y x))) (e4671 x y)))
theorem e4673 [Identities X] (x y : X) : (((b x y)*x)*(b y x)) = (x*(K (b x y) x)) :=
  (Eq.trans (e4672 x y) (congrArg (fun j : X => (x*j)) (e725 y x)))
theorem e4674 [Identities X] (x y : X) : ((x*y)*(b (y*x) y)) = (y*(K (b y (y*x)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*y)*(b (y*x) y))) (e9 y x))) (e4673 y (y*x)))
theorem e4675 [Identities X] (x y : X) : ((x*y)*(b (y*x) y)) = (y*(K x y)) :=
  (Eq.trans (e4674 x y) (congrArg (fun j : X => (y*(K j y))) (e9 y x)))
theorem e4676 [Identities X] (x y : X) : ((x*y)*(L (b x (1:X)) x y)) = (y*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e38 x y)))) (e4675 x y))
theorem e4677 [Identities X] (x y : X) : (b (x*y) (y*(K x y))) = (L (b x (1:X)) x y) :=
  (e117 (x*y) (L (b x (1:X)) x y) (y*(K x y)) (e4676 x y))
theorem e4678 [Identities X] (x y : X) : (b (x*y) (s (x*y) x)) = (L (b x (1:X)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (Eq.symm (e2350 x y)))) (e4677 x y))
theorem e4679 (x y z : X) : (b (x*y) (y*((T x y)*z))) = (L z (T x y) y) :=
  (Eq.symm (Eq.trans (e30 z (T x y) y) (congrArg (fun j : X => (b j (y*((T x y)*z)))) (e23 y x))))
theorem e4680 [Identities X] (x y : X) : (b (x*y) (y*(b x (T x y)))) = (L (b x (1:X)) (T x y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (y*j))) (e460 x y))) (e4679 x y (b x (1:X))))
theorem e4681 [Identities X] (x y : X) : (b (x*y) (s (x*y) x)) = (L (b x (1:X)) (T x y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e1618 y x))) (e4680 x y))
theorem e4682 [Identities X] (x y : X) : (L (b x (1:X)) (T x y) y) = (L (b x (1:X)) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e4678 x y)) (e4681 x y)))
theorem e4683 [Identities X] (x y : X) : (T (x*(L (b x (1:X)) (T x y) y)) y) = ((T x y)*(b (x*y) y)) :=
  (Eq.trans (e500 x y y) (congrArg (fun j : X => ((T x y)*(b j y))) (e23 y x)))
theorem e4684 [Identities X] (x y : X) : (T (x*(L (b x (1:X)) x y)) y) = ((T x y)*(b (x*y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) y)) (e4682 x y))) (e4683 x y))
theorem e4685 [Identities X] (x y : X) : ((T x y)*(b (x*y) y)) = (x*(b (y*x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4670 x y y)) (e4684 x y)))
theorem e4686 [Identities X] (x y : X) : (s x (b (b (b y x) (1:X)) (1:X))) = (x*(b (b (b x y) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (b (b x j) (1:X)) (1:X)))) (e165 x y))) (e851 x (b y x))))
theorem e4687 [Identities X] (x y z : X) : (s ((x*y)*(s (1:X) z)) ((y*(b z (1:X)))*(K z (b z (1:X))))) = (R (R x y (b z (1:X))) (y*(b z (1:X))) (K z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((y*(b z (1:X)))*(K z (b z (1:X)))))) (e4325 (x*y) z))) (e4263 x y (b z (1:X)) (K z (b z (1:X)))))
theorem e4688 [Identities X] (x y z : X) : (R (R x y (b z (1:X))) (y*(b z (1:X))) (K z (b z (1:X)))) = (s ((x*y)*(s (1:X) z)) (y*(s (1:X) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*(s (1:X) z)) j)) (e4325 y z))) (e4687 x y z)))
theorem e4689 [Identities X] (x y z : X) : (R (R x y (b z (1:X))) (y*(b z (1:X))) (K z (b z (1:X)))) = (R x y (s (1:X) z)) :=
  (Eq.symm (Eq.trans (e48 x y (s (1:X) z)) (Eq.symm (e4688 x y z))))
theorem e4690 [Identities X] (x y z : X) : (R (R x y (b (b z (1:X)) (1:X))) (y*(T z (b z (1:X)))) (K (b z (1:X)) (b (b z (1:X)) (1:X)))) = (R x y (s (1:X) (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (R x y (b (b z (1:X)) (1:X))) (y*j) (K (b z (1:X)) (b (b z (1:X)) (1:X))))) (Eq.symm (e145 z (1:X))))) (e4689 x y (b z (1:X))))
theorem e4691 [Identities X] (x y z : X) : (R (R x y (b (b z (1:X)) (1:X))) (y*(T z (b z (1:X)))) (K (b z (1:X)) z)) = (R x y (s (1:X) (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (R x y (b (b z (1:X)) (1:X))) (y*(T z (b z (1:X)))) j)) (e374 z))) (e4690 x y z))
theorem e4692 [Identities X] (x y z : X) : (R (R x y (b (b z (1:X)) (1:X))) (y*(T z (b z (1:X)))) (K (b z (1:X)) z)) = (R x y z) :=
  (Eq.trans (e4691 x y z) (congrArg (fun j : X => (R x y j)) (e165 (1:X) z)))
theorem e4693 [Identities X] (x y z : X) : (R x y (b (b z (1:X)) (1:X))) = (R x y z) :=
  (Eq.trans (Eq.symm (e2017 (R x y (b (b z (1:X)) (1:X))) (y*(T z (b z (1:X)))) z)) (e4692 x y z))
theorem e4694 [Identities X] (x y : X) : (b (s (x*y) x) (T x y)) = (b y x) :=
  (e117 (s (x*y) x) (b y x) (T x y) (Eq.symm (e422 x y)))
theorem e4695 [Identities X] (x y : X) : (K (b (T (s x y) (T y x)) (1:X)) (T (s x y) (T y x))) = (K (b (s (y*x) y) (T y x)) (T (s x y) (T y x))) :=
  (Eq.trans (e1536 (s x y) (T y x)) (congrArg (fun j : X => (K (b j (T y x)) (T (s x y) (T y x)))) (e731 x y)))
theorem e4696 [Identities X] (x y : X) : (K (b (T (s x y) (T y x)) (1:X)) (T (s x y) (T y x))) = (K (b x y) (T (s x y) (T y x))) :=
  (Eq.trans (e4695 x y) (congrArg (fun j : X => (K j (T (s x y) (T y x)))) (e4694 y x)))
theorem e4697 [Identities X] (x y : X) : (K (b x y) (b (T y x) (s (y*x) y))) = (K (b x y) (b (b x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) (b j (s (y*x) y)))) (Eq.symm (e422 y x)))) (e694 (b x y) (s (y*x) y)))
theorem e4698 [Identities X] (x y : X) : (K (b x y) (T (s x y) (T y x))) = (K (b x y) (b (b x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) j)) (e3812 y x))) (e4697 x y))
theorem e4699 [Identities X] (x y : X) : (K (b x y) (T (s x y) (T y x))) = (K (b x y) (b y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4698 x y))) (e818 x y))
theorem e4700 [Identities X] (x y : X) : (K (b (T (s x y) (T y x)) (1:X)) (T (s x y) (T y x))) = (K (b x y) (b y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4696 x y))) (e4699 x y))
theorem e4701 [Identities X] (x y : X) : (K (b (s x y) (1:X)) (s x y)) = (K (b x y) (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4700 x y)) (e1121 (s x y) (T y x))))
theorem e4702 [Identities X] (x y : X) : (K (s x y) (b (s x y) (1:X))) = (K (s x y) (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x y) (s y j))) (e17 x y))) (e935 (s x y) y)))
theorem e4703 [Identities X] (x y : X) : (K (b (s x y) (1:X)) (s x y)) = (K (s y x) (b (s y x) (1:X))) :=
  (Eq.symm (Eq.trans (e4702 y x) (Eq.symm (e870 x y))))
theorem e4704 [Identities X] (x y : X) : (K (s x y) (b (s x y) (1:X))) = (K (b y x) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4701 y x)) (e4703 y x)))
theorem e4705 [Identities X] (x y : X) : (x*(K (s x y) (b (s x y) (1:X)))) = (y*(b (b (b y x) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e4704 x y)))) (e1541 x y))
theorem e4706 [Identities X] (x y z : X) : (T x (y*(b (b (b y z) (1:X)) (1:X)))) = (T x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4705 z y))) (e2025 x z (s z y)))
theorem e4707 [Identities X] (x y : X) : (b (b (b x (s x y)) (1:X)) (1:X)) = (b x (s x (b (b y (1:X)) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e850 x y))) (e97 (1:X) (b x (s x (b (b y (1:X)) (1:X))))))
theorem e4708 [Identities X] (x y : X) : (x*(b (b (b y (s y x)) (1:X)) (1:X))) = ((b y (s y x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e853 y x))) (e23 x (b y (s y x))))
theorem e4709 [Identities X] (x y : X) : (x*(b y (s y (b (b x (1:X)) (1:X))))) = ((b y (s y x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4707 y x))) (e4708 x y))
theorem e4710 (x y z : X) : (b (R x (b x y) (b y z)) z) = ((b x y)*(b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (Eq.symm (e1386 x y (b y z))))) (e1772 y z ((b x y)*(b y z))))
theorem e4711 [Identities X] (x y z u : X) : (K (T (R x (b x y) (b y z)) z) u) = (K (b ((b x y)*(b y z)) z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) u)) (e4710 x y z))) (e2515 (R x (b x y) (b y z)) z u)))
theorem e4712 [Identities X] (x y z u : X) : (K (R (T x y) (b x z) (b z y)) u) = (K (b ((b x z)*(b z y)) y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e55 x y (b x z) (b z y))))) (e4711 x z y u))
theorem e4713 [Identities X] (x y z : X) : (K (R (T x (s y (b (b (b x y) (1:X)) (1:X)))) (b x y) (b y (s y (b (b (b x y) (1:X)) (1:X))))) z) = (K (b ((b y (s y (b x y)))*(b x y)) (s y (b (b (b x y) (1:X)) (1:X)))) z) :=
  (Eq.trans (e4712 x (s y (b (b (b x y) (1:X)) (1:X))) y z) (congrArg (fun j : X => (K (b j (s y (b (b (b x y) (1:X)) (1:X)))) z)) (e4709 (b x y) y)))
theorem e4714 [Identities X] (x y z : X) : (K (R (T x (y*(b (b (b y x) (1:X)) (1:X)))) (b x y) (b y (s y (b (b (b x y) (1:X)) (1:X))))) z) = (K (b ((b y (s y (b x y)))*(b x y)) (s y (b (b (b x y) (1:X)) (1:X)))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R (T x j) (b x y) (b y (s y (b (b (b x y) (1:X)) (1:X))))) z)) (e4686 y x))) (e4713 x y z))
theorem e4715 [Identities X] (x y z : X) : (K (R (T x x) (b x y) (b y (s y (b (b (b x y) (1:X)) (1:X))))) z) = (K (b ((b y (s y (b x y)))*(b x y)) (s y (b (b (b x y) (1:X)) (1:X)))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R j (b x y) (b y (s y (b (b (b x y) (1:X)) (1:X))))) z)) (e4706 x y x))) (e4714 x y z))
theorem e4716 [Identities X] (x y z : X) : (K (b ((b x (s x (b y x)))*(b y x)) (s x (b (b (b y x) (1:X)) (1:X)))) z) = (K (R y (b y x) (b x (s x (b (b (b y x) (1:X)) (1:X))))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R j (b y x) (b x (s x (b (b (b y x) (1:X)) (1:X))))) z)) (e14 y))) (e4715 y x z)))
theorem e4717 [Identities X] (x y z : X) : (K (b ((b x (s x (b y x)))*(b y x)) (s x (b (b (b y x) (1:X)) (1:X)))) z) = (K (R y (b y x) (b x (x*(b (b (b x y) (1:X)) (1:X))))) z) :=
  (Eq.trans (e4716 x y z) (congrArg (fun j : X => (K (R y (b y x) (b x j)) z)) (e4686 x y)))
theorem e4718 [Identities X] (x y z : X) : (K (b ((b x (s x (b y x)))*(b y x)) (s x (b (b (b y x) (1:X)) (1:X)))) z) = (K (R y (b y x) (b (b (b x y) (1:X)) (1:X))) z) :=
  (Eq.trans (e4717 x y z) (congrArg (fun j : X => (K (R y (b y x) j) z)) (e9 x (b (b (b x y) (1:X)) (1:X)))))
theorem e4719 [Identities X] (x y z : X) : (K (b ((b x (s x (b y x)))*(b y x)) (s x (b (b (b y x) (1:X)) (1:X)))) z) = (K (R y (b y x) (b x y)) z) :=
  (Eq.trans (e4718 x y z) (congrArg (fun j : X => (K j z)) (e4693 y (b y x) (b x y))))
theorem e4720 [Identities X] (x y z : X) : (K (b ((b x y)*(b y x)) (s x (b (b (b y x) (1:X)) (1:X)))) z) = (K (R y (b y x) (b x y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b ((b x j)*(b y x)) (s x (b (b (b y x) (1:X)) (1:X)))) z)) (e165 x y))) (e4719 x y z))
theorem e4721 [Identities X] (x y z : X) : (K (b ((b x y)*(b y x)) (x*(b (b (b x y) (1:X)) (1:X)))) z) = (K (R y (b y x) (b x y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b ((b x y)*(b y x)) j) z)) (e4686 x y))) (e4720 x y z))
theorem e4722 [Identities X] (x y : X) : ((K x (b x (1:X)))*(y*x)) = (y*(b (b x (1:X)) (1:X))) :=
  (Eq.trans (e944 x (y*x)) (e863 y x))
theorem e4723 [Identities X] (x y z : X) : (b (R x (b x y) (K z (b z (1:X)))) ((K z (b z (1:X)))*y)) = ((b x y)*(K z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (b x y) (K z (b z (1:X)))) j)) (Eq.symm (e944 z y)))) (e3411 x y (K z (b z (1:X)))))
theorem e4724 [Identities X] (x y z : X) : (b x ((K y (b y (1:X)))*z)) = ((b x z)*(K y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K y (b y (1:X)))*z))) (e2018 x (b x z) y))) (e4723 x z y))
theorem e4725 [Identities X] (x y z : X) : (K (x*(K y (b y (1:X)))) z) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e1961 y x))) (e3713 y (x*(K y (b y (1:X)))) z)))
theorem e4726 [Identities X] (x y z u : X) : (K (b x ((K y (b y (1:X)))*z)) u) = (K (b x z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e4724 x y z)))) (e4725 (b x z) y u))
theorem e4727 [Identities X] (x y z u : X) : (K (b x (y*(b (b z (1:X)) (1:X)))) u) = (K (b x (y*z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) u)) (e4722 z y))) (e4726 x z (y*z) u))
theorem e4728 [Identities X] (x y z u : X) : (K (b x (y*(b (b (b y z) (1:X)) (1:X)))) u) = (K (b x z) u) :=
  (Eq.trans (e4727 x y (b y z) u) (congrArg (fun j : X => (K (b x j) u)) (e3 y z)))
theorem e4729 [Identities X] (x y z : X) : (K (b ((b x y)*(b y x)) y) z) = (K (R y (b y x) (b x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e4721 x y z)) (e4728 ((b x y)*(b y x)) x y z)))
theorem e4730 [Identities X] (x y z : X) : (K (R (x*y) (b (x*y) y) (b y (x*y))) z) = (K (b ((T x y)*(b (x*y) y)) (x*y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (j*(b (x*y) y)) (x*y)) z)) (Eq.symm (e13 x y)))) (e4729 y (x*y) z)))
theorem e4731 [Identities X] (x y z : X) : (K (R (x*y) (b (x*y) y) (b y (x*y))) z) = (K (b (x*(b (y*x) y)) (x*y)) z) :=
  (Eq.trans (e4730 x y z) (congrArg (fun j : X => (K (b j (x*y)) z)) (e4685 x y)))
theorem e4732 [Identities X] (x y z u : X) : (K (b (x*(b y z)) (x*z)) u) = (L (K (T y z) u) z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z x)) (e2515 y z u))) (e2507 (b y z) z u x)))
theorem e4733 [Identities X] (x y z : X) : (K (R (x*y) (b (x*y) y) (b y (x*y))) z) = (L (K (T (y*x) y) z) y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4731 x y z))) (e4732 x (y*x) y z))
theorem e4734 [Identities X] (x y z : X) : (K (R (x*y) (b (x*y) y) (T x y)) z) = (L (K (T (y*x) y) z) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R (x*y) (b (x*y) y) j) z)) (Eq.symm (e13 x y)))) (e4733 x y z))
theorem e4735 [Identities X] (x y z : X) : (K (R (x*y) (b (x*y) y) (T x y)) z) = (L (K (y*x) (T z y)) y x) :=
  (Eq.trans (e4734 x y z) (congrArg (fun j : X => (L j y x)) (e2562 (y*x) y z)))
theorem e4736 [Identities X] (x y z : X) : (R (K (x*y) z) y (T x y)) = (L (K (y*x) (T z y)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e4735 x y z)) (e3990 (x*y) y (T x y) z)))
theorem e4737 [Identities X] (x y z : X) : ((x*y)*(K z y)) = (x*(s (z*y) z)) :=
  (Eq.trans (e2376 x y z) (congrArg (fun j : X => (x*j)) (Eq.symm (e2350 z y))))
theorem e4738 [Identities X] (x y z : X) : ((x*(s (y*z) y))*y) = ((x*z)*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e4737 x z y))) (e2445 (x*z) y z))
theorem e4739 [Identities X] (x y z : X) : ((x*y)*(R (K (x*y) z) y (T x y))) = (((K (x*y) z)*y)*(T x y)) :=
  (Eq.trans (Eq.symm (e4580 (x*y) z y (T x y))) (e2259 (K (x*y) z) y x))
theorem e4740 [Identities X] (x y z : X) : (((K (x*y) z)*(s (x*y) x))*x) = ((x*y)*(R (K (x*y) z) y (T x y))) :=
  (Eq.symm (Eq.trans (e4739 x y z) (Eq.symm (e4738 (K (x*y) z) x y))))
theorem e4741 [Identities X] (x y z : X) : (((K (x*y) z)*(s (x*y) x))*x) = ((x*y)*(L (K (y*x) (T z y)) y x)) :=
  (Eq.trans (e4740 x y z) (congrArg (fun j : X => ((x*y)*j)) (e4736 x y z)))
theorem e4742 [Identities X] (x y z : X) : (((K (x*y) z)*(s (x*y) x))*x) = (x*(y*(K (y*x) (T z y)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4741 x y z))) (e37 x y (K (y*x) (T z y))))
theorem e4743 [Identities X] (x y z : X) : (((K (x*y) z)*(s (x*y) x))*x) = (x*((K (y*x) z)*y)) :=
  (Eq.trans (e4742 x y z) (congrArg (fun j : X => (x*j)) (e2557 y (y*x) z)))
theorem e4744 [Identities X] (x y z : X) : (((K (x*y) z)*y)*(T x y)) = (x*((K (y*x) z)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4743 x y z)) (e4738 (K (x*y) z) x y)))
theorem e4745 [Identities X] (x y z : X) : ((K (x*y) z)*x) = (x*(K (y*x) z)) :=
  (e2 y (x*(K (y*x) z)) (((K (y*x) z)*x)*(T y x)) ((K (x*y) z)*x) (Eq.symm (e4626 y x z)) (Eq.symm (e4744 y x z)))
theorem e4746 [Identities X] (x y z : X) : (K (x*y) (T z x)) = (K (y*x) z) :=
  (e2957 (x*y) z x (K (y*x) z) (e4745 x y z))
theorem e4747 [Identities X] (x y z : X) : (T (T x y) (K z y)) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (e2623 (T x y) y z)) (e2581 x y z))
theorem e4748 [Identities X] (x y z : X) : (K x (T y (T z x))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4747 y z x))) (e2723 x (T y z) z))
theorem e4749 [Identities X] (x y z : X) : (K (x*y) (T z (T x y))) = (K (x*y) (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) j)) (e2678 z x y))) (e4748 (x*y) z x))
theorem e4750 [Identities X] (x y z : X) : ((T x y)*(K (x*y) (T z x))) = ((K (x*y) z)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e4749 x y z))) (e2557 (T x y) (x*y) z))
theorem e4751 [Identities X] (x y z : X) : ((K (x*y) z)*(T x y)) = ((T x y)*(K (y*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e4746 x y z))) (e4750 x y z)))
theorem e4752 [Identities X] (x y z : X) : (b ((K (x*y) z)*(T x y)) (T x y)) = (K z (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x y))) (Eq.symm (e4751 x y z)))) (e2475 (T x y) (y*x) z))
theorem e4753 [Identities X] (x y z : X) : ((K x (y*z))*(T y z)) = ((T y z)*(K x (z*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T y z)*j)) (e4752 y z x))) (e2636 (T y z) (y*z) x)))
theorem e4754 [Identities X] (x y z : X) : (K x (T (y*z) y)) = (K x (z*y)) :=
  (e3797 y z (K x (z*y)) x (Eq.symm (e4753 x y z)))
theorem e4755 [Identities X] (x y z : X) : (K (T x y) (s y z)) = (K x (b z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2521 x y (s y z)))) (e2837 x y z))
theorem e4756 [Identities X] (x y z : X) : (K x ((K y (b y (1:X)))*z)) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*z))) (e144 y))) (e3218 x y z))
theorem e4757 [Identities X] (x y z : X) : (K x (y*(b (b z (1:X)) (1:X)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4722 z y))) (e4756 x z (y*z)))
theorem e4758 [Identities X] (x y : X) : (R x (b (b y (1:X)) (1:X)) (b y (1:X))) = (R x y (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (b y (1:X)))) (e165 (1:X) y))) (e1079 x (b y (1:X)))))
theorem e4759 [Identities X] (x y z : X) : (K x (K y (b z (1:X)))) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3178 y z))) (e3353 x y z))
theorem e4760 [Identities X] (x y z : X) : (K x (K y (b z (1:X)))) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4759 x y z))) (e2620 x z y))
theorem e4761 [Identities X] (x y z u w : X) : (R (K (K x y) (b z (1:X))) u w) = (K x (K y (b (R z u w) (1:X)))) :=
  (Eq.trans (e3154 (K x y) z u w) (e2589 x y (b (R z u w) (1:X))))
theorem e4762 [Identities X] (x y z u w : X) : (R (K x (K y (b z (1:X)))) u w) = (K x (K y (b (R z u w) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e2589 x y (b z (1:X))))) (e4761 x y z u w))
theorem e4763 [Identities X] (x y z : X) : (K x (K y (b z (1:X)))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e165 (1:X) z))) (e4232 x y (b z (1:X)))))
theorem e4764 [Identities X] (x y z u w : X) : (R (K x (K y (b z (1:X)))) u w) = (K x (K y (R z u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4762 x y z u w))) (e4763 x y (R z u w)))
theorem e4765 [Identities X] (x y z u w : X) : (R (K x (K y z)) u w) = (K y (K z (R x u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e4760 y z x))) (e4764 y z x u w))
theorem e4766 [Identities X] (x y z u : X) : (K (b (R (b x (1:X)) y z) (1:X)) u) = (R (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e1141 x u))) (e3973 (b x (1:X)) u y z)))
theorem e4767 [Identities X] (x y z u w : X) : (K x (K (b (R (b y (1:X)) z u) (1:X)) w)) = (K (R (K y x) z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e4766 y z u x))) (e3683 (b (R (b y (1:X)) z u) (1:X)) x w)))
theorem e4768 [Identities X] (x y z u w : X) : (K (R (K x y) z u) w) = (K y (R (K x w) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y j)) (e4766 x z u w))) (e4767 y x z u w)))
theorem e4769 [Identities X] (x y z u w : X) : (K (K (b (R (b x (1:X)) y z) (1:X)) u) w) = (R (K x (K u w)) y z) :=
  (Eq.trans (Eq.symm (Eq.symm (e2589 (b (R (b x (1:X)) y z) (1:X)) u w))) (e4766 x y z (K u w)))
theorem e4770 [Identities X] (x y z u w : X) : (R (K x (K y z)) u w) = (K (R (K x y) u w) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e4766 x u w y))) (e4769 x u w y z)))
theorem e4771 [Identities X] (x y z u w : X) : (R (K x (K y z)) u w) = (K y (R (K x z) u w)) :=
  (Eq.trans (e4770 x y z u w) (e4768 x y u w z))
theorem e4772 [Identities X] (x y z u w : X) : (K x (R (K y z) u w)) = (K x (K z (R y u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4765 y x z u w)) (e4771 y x z u w)))
theorem e4773 (x y : X) : ((1:X)*x) = y → x = y :=
  fun h1 => (e24 (1:X) x y (Eq.trans h1 (Eq.symm (e8 y))))
theorem e4774 [Identities X] (x y : X) : (K (b x (s x y)) x) = (K (b y (1:X)) x) :=
  (Eq.trans (e1924 x y) (Eq.symm (e2347 (b y (1:X)) x)))
theorem e4775 [Identities X] (x y z : X) : ((b x y)*(K (b (b (b x y) (b x (1:X))) (1:X)) z)) = (b x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e4774 z (b (b x y) (b x (1:X)))))) (e2925 x y z))
theorem e4776 [Identities X] (x y z u w : X) : ((b x (R y z u))*(K (b (b (b x (R y z u)) (b x (1:X))) (1:X)) w)) = (b x (R (T y w) z u)) :=
  (Eq.trans (e4775 x (R y z u) w) (congrArg (fun j : X => (b x j)) (Eq.symm (e55 y w z u))))
theorem e4777 [Identities X] (x y z u : X) : ((b x (R x y z))*(K (b (b (R x y z) (1:X)) (1:X)) u)) = (b x (R (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (R x y z))*(K (b j (1:X)) u))) (e1519 x y z))) (e4776 x x y z u))
theorem e4778 [Identities X] (x y z u : X) : ((b x (R x y z))*(K (R x y z) u)) = (b x (R (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (R x y z))*j)) (e1141 (R x y z) u))) (e4777 x y z u))
theorem e4779 [Identities X] (x : X) : (K x (1:X)) = (1:X) :=
  (e0 x (1:X) (e525 x))
theorem e4780 [Identities X] (x y z u : X) : ((x*(K (b y (1:X)) y))*z) = (u*(x*z)) → (K (b y (1:X)) (R y x z)) = u :=
  fun h1 => (e18 (K (b y (1:X)) (R y x z)) (x*z) u (Eq.trans (e1559 y x z) h1))
theorem e4781 [Identities X] (x y z : X) : (K (b x (1:X)) (R x y z)) = (K (b x (1:X)) x) :=
  (e4780 y x z (K (b x (1:X)) x) (e1797 y x z))
theorem e4782 [Identities X] (x y z : X) : ((b x (R x y z))*(K (b x (1:X)) (R x y z))) = ((b x (1:X))*(R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (1:X)) (R x y z)))) (e767 x y z))) (e6 (R x y z) (b x (1:X))))
theorem e4783 [Identities X] (x y z : X) : ((b x (R x y z))*(K (b x (1:X)) x)) = ((b x (1:X))*(R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (R x y z))*j)) (e4781 x y z))) (e4782 x y z))
theorem e4784 [Identities X] (x y z : X) : ((s (1:X) x)*(R x y z)) = (b x (R x y z)) :=
  (Eq.symm (e16 ((s (1:X) x)*(R x y z)) (K (b x (1:X)) x) ((b x (1:X))*(R x y z)) (b x (R x y z)) (e1818 x (R x y z)) (e4783 x y z)))
theorem e4785 [Identities X] (x y z : X) : (s (R x y z) x) = (b x (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4784 x y z)) (e927 x y z)))
theorem e4786 [Identities X] (x y z : X) : ((b x (R x y z))*x) = (R x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e4785 x y z))) (e17 (R x y z) x))
theorem e4787 [Identities X] (x y z : X) : (T x (b x (R x y z))) = x :=
  (e1158 x (R x y z) x (e4786 x y z))
theorem e4788 [Identities X] (x y z u : X) : (b (R x y z) (R (T x u) y z)) = (K (R x y z) u) :=
  (Eq.symm (Eq.trans (e2348 (R x y z) u) (congrArg (fun j : X => (b (R x y z) j)) (Eq.symm (e55 x u y z)))))
theorem e4789 [Identities X] (x y z u w : X) : (K (R x y z) (b x (R x u w))) = (b (R x y z) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y z) (R j y z))) (e4787 x u w))) (e4788 x y z (b x (R x u w)))))
theorem e4790 [Identities X] (x y z u w : X) : (K (R x y z) (b x (R x u w))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e4789 x y z u w))) (e243 (R x y z)))
theorem e4791 [Identities X] (x y z : X) : ((K x (K y z))*(z*(K y x))) = ((K y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(K y x)))) (e3683 y x z))) (e2881 (K y x) z))
theorem e4792 [Identities X] (x y z : X) : ((K x (K y z))*(s z (K x y))) = ((K y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (Eq.symm (e2795 z x y)))) (e4791 x y z))
theorem e4793 [Identities X] (x y z u w v5 : X) : ((K x (1:X))*(s (b y (R y z u)) (K x (R y w v5)))) = ((K (R y w v5) x)*(b y (R y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(s (b y (R y z u)) (K x (R y w v5))))) (e4790 y w v5 z u))) (e4792 x (R y w v5) (b y (R y z u))))
theorem e4794 [Identities X] (x y z u w v5 : X) : ((1:X)*(s (b x (R x y z)) (K u (R x w v5)))) = ((K (R x w v5) u)*(b x (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (b x (R x y z)) (K u (R x w v5))))) (e4779 u))) (e4793 u x y z w v5))
theorem e4795 [Identities X] (x y z u w v5 : X) : ((1:X)*((b x (R x y z))*(K (R x u w) v5))) = ((K (R x u w) v5)*(b x (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((1:X)*j)) (e2795 (b x (R x y z)) v5 (R x u w)))) (e4794 x y z v5 u w))
theorem e4796 [Identities X] (x y z u : X) : ((K (R x y z) u)*(b x (R x y z))) = ((1:X)*(b x (R (T x u) y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((1:X)*j)) (e4778 x y z u))) (e4795 x y z y z u)))
theorem e4797 [Identities X] (x y z u : X) : ((K (R x y z) u)*(b x (R x y z))) = (b x (R (T x u) y z)) :=
  (Eq.symm (e4773 (b x (R (T x u) y z)) ((K (R x y z) u)*(b x (R x y z))) (Eq.symm (e4796 x y z u))))
theorem e4798 [Identities X] (x y z u : X) : ((K x (R y z u))*(b y (R (T y x) z u))) = (b y (R y z u)) :=
  (e2616 (R y z u) x (b y (R y z u)) (b y (R (T y x) z u)) (e4797 y z u x))
theorem e4799 [Identities X] (x y z u w : X) : ((K x (K y (R z u w)))*(b (K z y) (R (T (K z y) x) u w))) = (b (K z y) (R (K z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (K z y) (R (T (K z y) x) u w)))) (e4772 x z y u w))) (e4798 x (K z y) u w))
theorem e4800 [Identities X] (x y z u w : X) : ((K x (K y (R z u w)))*(b (K z y) (R (K z (T y x)) u w))) = (b (K z y) (R (K z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (R z u w)))*(b (K z y) (R j u w)))) (Eq.symm (e2558 z y x)))) (e4799 x y z u w))
theorem e4801 [Identities X] (x y z u w : X) : ((K x (K y (R z u w)))*((K y z)*(R (K z (T y x)) u w))) = (b (K z y) (R (K z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (R z u w)))*j)) (e2524 z y (R (K z (T y x)) u w)))) (e4800 x y z u w))
theorem e4802 [Identities X] (x y z u w v5 : X) : (x*((K y z)*(R (K z (T y u)) w v5))) = (b (K z y) (R (K z y) w v5)) → (K u (K y (R z w v5))) = x :=
  fun h1 => (e18 (K u (K y (R z w v5))) ((K y z)*(R (K z (T y u)) w v5)) x (Eq.trans (e4801 u y z w v5) (Eq.symm h1)))
theorem e4803 [Identities X] (x y : X) : (b (K (b x (1:X)) x) ((y*(b x (1:X)))*x)) = (R (T y ((b x (1:X))*x)) (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((y*(b x (1:X)))*x))) (Eq.symm (e27 x)))) (e2020 (b x (1:X)) x y))
theorem e4804 [Identities X] (x y : X) : (b (K (b x (1:X)) x) ((y*(b x (1:X)))*x)) = (R (T y (K (b x (1:X)) x)) (b x (1:X)) x) :=
  (Eq.trans (e4803 x y) (congrArg (fun j : X => (R (T y j) (b x (1:X)) x)) (Eq.symm (e27 x))))
theorem e4805 [Identities X] (x y : X) : (b (K (b x (1:X)) x) ((y*(b x (1:X)))*x)) = (R y (b x (1:X)) x) :=
  (Eq.trans (e4804 x y) (congrArg (fun j : X => (R j (b x (1:X)) x)) (e578 y x)))
theorem e4806 [Identities X] (x y z : X) : (L (b x (b (K (b y (1:X)) y) z)) x (K (b y (1:X)) y)) = (b (x*(K (b y (1:X)) y)) z) :=
  (Eq.trans (e212 x (K (b y (1:X)) y) z) (congrArg (fun j : X => (b j z)) (e579 y x)))
theorem e4807 (x y : X) : (b (x*(K (b y (1:X)) y)) ((x*(b y (1:X)))*y)) = (a x (b y (1:X)) y) :=
  (Eq.symm (Eq.trans (e267 x (b y (1:X)) y) (congrArg (fun j : X => (b (x*j) ((x*(b y (1:X)))*y))) (Eq.symm (e27 y)))))
theorem e4808 [Identities X] (x y : X) : (L (b x (b (K (b y (1:X)) y) ((x*(b y (1:X)))*y))) x (K (b y (1:X)) y)) = (a x (b y (1:X)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e4806 x y ((x*(b y (1:X)))*y)))) (e4807 x y))
theorem e4809 [Identities X] (x y : X) : (L (b x (R x (b y (1:X)) y)) x (K (b y (1:X)) y)) = (a x (b y (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x (K (b y (1:X)) y))) (e4805 y x))) (e4808 x y))
theorem e4810 [Identities X] (x y : X) : (b x (R x (b y (1:X)) y)) = (a x (b y (1:X)) y) :=
  (Eq.trans (Eq.symm (e1572 (b x (R x (b y (1:X)) y)) x y)) (e4809 x y))
theorem e4811 [Identities X] (x y z : X) : ((K x y)*(R (K y x) (b z (1:X)) z)) = (a (K y x) (b z (1:X)) z) :=
  (Eq.trans (Eq.symm (e2524 y x (R (K y x) (b z (1:X)) z))) (e4810 (K y x) z))
theorem e4812 (x y z : X) : (b (x*y) ((x*z)*(b z y))) = (a x z (b z y)) :=
  (Eq.symm (Eq.trans (e267 x z (b z y)) (congrArg (fun j : X => (b (x*j) ((x*z)*(b z y)))) (e3 z y))))
theorem e4813 (x y : X) : (b x ((x*y)*(b y (1:X)))) = (a x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*y)*(b y (1:X))))) (e11 x))) (e4812 x (1:X) y))
theorem e4814 [Identities X] (x y : X) : (a x (b y (1:X)) (b (b y (1:X)) (1:X))) = (b x (R x (b y (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e2415 x y))) (e4813 x (b y (1:X)))))
theorem e4815 [Identities X] (x y : X) : (a x (b y (1:X)) (b (b y (1:X)) (1:X))) = (a x (b y (1:X)) y) :=
  (Eq.trans (e4814 x y) (e4810 x y))
theorem e4816 (x y : X) : (b x (R x y (b y (1:X)))) = (a x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e314 x y))) (e4813 x y))
theorem e4817 [Identities X] (x y z : X) : ((K x y)*(R (K y x) z (b z (1:X)))) = (a (K y x) z (b z (1:X))) :=
  (Eq.trans (Eq.symm (e2524 y x (R (K y x) z (b z (1:X))))) (e4816 (K y x) z))
theorem e4818 [Identities X] (x y z u w : X) : ((R (K x y) z u)*(K y w)) = ((K y w)*(R (K x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y w)*(R j z u))) (e1299 x y w))) (e56 (K y w) (K x y) z u)))
theorem e4819 [Identities X] (x y z u w : X) : ((R x y z)*(z*(R (b z (y*z)) u w))) = (((R x y z)*(R (b (R x y z) (x*y)) u w))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*(z*(R (b z j) u w)))) (e809 x y z))) (e1595 (R x y z) z (x*y) u w))
theorem e4820 [Identities X] (x y z u w : X) : (((R x y z)*(R (b (R x y z) (x*y)) u w))*z) = ((R x y z)*(z*(R (T y z) u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*(z*(R j u w)))) (Eq.symm (e13 y z)))) (e4819 x y z u w)))
theorem e4821 [Identities X] (x y z u w : X) : (((R x y z)*(R (b (R x y z) (x*y)) u w))*z) = ((R x y z)*((R y u w)*z)) :=
  (Eq.trans (e4820 x y z u w) (congrArg (fun j : X => ((R x y z)*j)) (e56 z y u w)))
theorem e4822 [Identities X] (x y z u w v5 : X) : ((x*(R (b (R x (K y z) (K z u)) (x*(K y z))) w v5))*(K z u)) = ((R x (K y z) (K z u))*((R (K y z) w v5)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(R (b (R x (K y z) (K z u)) (x*(K y z))) w v5))*(K z u))) (e3063 x y z u))) (e4821 x (K y z) (K z u) w v5))
theorem e4823 [Identities X] (x y z u w v5 : X) : ((R x (K y z) (K z u))*((R (K y z) w v5)*(K z u))) = ((x*(R (b x (x*(K y z))) w v5))*(K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(R (b j (x*(K y z))) w v5))*(K z u))) (e3063 x y z u))) (e4822 x y z u w v5)))
theorem e4824 [Identities X] (x y z u w v5 : X) : ((R x (K y z) (K z u))*((R (K y z) w v5)*(K z u))) = ((x*(R (K y z) w v5))*(K z u)) :=
  (Eq.trans (e4823 x y z u w v5) (congrArg (fun j : X => ((x*(R j w v5))*(K z u))) (e9 x (K y z))))
theorem e4825 [Identities X] (x y z u w v5 : X) : ((x*(R (K y z) u w))*(K z v5)) = (x*((R (K y z) u w)*(K z v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((R (K y z) u w)*(K z v5)))) (e3063 x y z v5))) (e4824 x y z v5 u w)))
theorem e4826 [Identities X] (x y z u w v5 : X) : ((x*(R (K y z) u w))*(K z v5)) = (x*((K z v5)*(R (K y z) u w))) :=
  (Eq.trans (e4825 x y z u w v5) (congrArg (fun j : X => (x*j)) (e4818 y z u w v5)))
theorem e4827 [Identities X] (x y z u w : X) : (K x (R y (b y z) u)) = (b (w*(R (K y x) z u)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (w*j) w)) (e3990 y z u x))) (e2475 w (R y (b y z) u) x)))
theorem e4828 [Identities X] (x y z u w : X) : (b (x*(R (K y z) u w)) x) = (R (K z y) u w) :=
  (Eq.trans (Eq.symm (e4827 z y u w x)) (e3458 z y u w))
theorem e4829 [Identities X] (x y z u w : X) : ((x*(R (K y z) u w))*(R (K z y) u w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(R (K y z) u w))*j)) (e4828 x y z u w))) (e3 (x*(R (K y z) u w)) x))
theorem e4830 [Identities X] (x y z u w v5 : X) : ((x*(K y z))*(R (K z u) w v5)) = (x*((K y z)*(R (K z u) w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(R j w v5))) (e2664 z u y x))) (e284 x (K y z) (K z u) w v5))
theorem e4831 [Identities X] (x y z u w v5 : X) : ((x*(K y z))*((K z y)*(R (K y u) w v5))) = (x*(R (K y u) w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (K y u) w v5))) (e2474 x y z))) (e4830 (x*(K y z)) z y u w v5)))
theorem e4832 [Identities X] (x y z u w v5 : X) : (s (x*(R (K y z) u w)) ((K v5 y)*(R (K y z) u w))) = (x*(K y v5)) :=
  (e19 (x*(K y v5)) ((K v5 y)*(R (K y z) u w)) (x*(R (K y z) u w)) (e4831 x y v5 z u w))
theorem e4833 [Identities X] (x y z u w v5 : X) : (s x ((K y z)*(R (K z u) w v5))) = ((x*(R (K u z) w v5))*(K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((K y z)*(R (K z u) w v5)))) (e4829 x u z w v5))) (e4832 (x*(R (K u z) w v5)) z u w v5 y))
theorem e4834 [Identities X] (x y z u w v5 : X) : (s x ((K y z)*(R (K z u) w v5))) = (x*((K z y)*(R (K u z) w v5))) :=
  (Eq.trans (e4833 x y z u w v5) (e4826 x u z w v5 y))
theorem e4835 [Identities X] (x y z u : X) : (x*((K y z)*(R (K z y) u (b u (1:X))))) = (s x (a (K y z) u (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e4817 z y u))) (e4834 x z y z u (b u (1:X)))))
theorem e4836 [Identities X] (x y z u : X) : (s x (a (K y z) u (b u (1:X)))) = (x*(a (K z y) u (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4817 y z u))) (e4835 x y z u)))
theorem e4837 [Identities X] (x y z : X) : (b (a (K x y) z (b z (1:X))) (1:X)) = (a (K y x) z (b z (1:X))) :=
  (Eq.symm (e2 ((b (1:X) (a (K x y) z (b z (1:X))))*(1:X)) (b (a (K x y) z (b z (1:X))) (1:X)) (s ((b (1:X) (a (K x y) z (b z (1:X))))*(1:X)) (a (K x y) z (b z (1:X)))) (a (K y x) z (b z (1:X))) (e2206 (1:X) (a (K x y) z (b z (1:X)))) (Eq.symm (e4836 ((b (1:X) (a (K x y) z (b z (1:X))))*(1:X)) x y z))))
theorem e4838 [Identities X] (x y z : X) : (K x (y*(b (z*y) z))) = (1:X) :=
  (e0 x (y*(b (z*y) z)) (e4668 x y z))
theorem e4839 [Identities X] (x y z u w : X) : (K x (L (y*(b (z*y) z)) u w)) = (1:X) :=
  (Eq.trans (Eq.symm (e3750 x u (y*(b (z*y) z)) w)) (e4838 (L x ((b x u)*(y*(b (z*y) z))) w) y z))
theorem e4840 [Identities X] (x y : X) : (L (x*(b (y*x) y)) (b x (1:X)) (y*x)) = (b ((y*x)*(b x (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) (y*x))) (e670 x y))) (e212 (b x (1:X)) (y*x) y))
theorem e4841 [Identities X] (x y : X) : (L (x*(b (y*x) y)) (b x (1:X)) (y*x)) = (b (R y x (b x (1:X))) y) :=
  (Eq.trans (e4840 x y) (congrArg (fun j : X => (b j y)) (e314 y x)))
theorem e4842 [Identities X] (x y z : X) : (K x (b (R y z (b z (1:X))) y)) = (K x (b (a y z (b z (1:X))) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e4816 y z))) (e2484 x y (R y z (b z (1:X))))))
theorem e4843 [Identities X] (x y z : X) : (K x (L (y*(b (z*y) z)) (b y (1:X)) (z*y))) = (K x (b (a z y (b y (1:X))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e4841 y z)))) (e4842 x z y))
theorem e4844 [Identities X] (x y z : X) : (K x (b (a y z (b z (1:X))) (1:X))) = (1:X) :=
  (Eq.symm (Eq.trans (Eq.symm (e4839 x z y (b z (1:X)) (y*z))) (e4843 x z y)))
theorem e4845 [Identities X] (x y z u : X) : (K x (a (K y z) u (b u (1:X)))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4837 z y u))) (e4844 x (K z y) u))
theorem e4846 [Identities X] (x y z u : X) : (T x (a (K y z) u (b u (1:X)))) = x :=
  (e627 x (a (K y z) u (b u (1:X))) (e4845 x y z u))
theorem e4847 [Identities X] (x y z u : X) : (T x (a (K y z) (b u (1:X)) u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4815 (K y z) u))) (e4846 x y z (b u (1:X))))
theorem e4848 [Identities X] (x y z u : X) : (T (a (K x y) (b z (1:X)) z) u) = (a (K x y) (b z (1:X)) z) :=
  (e1 u (a (K x y) (b z (1:X)) z) (e4847 u x y z))
theorem e4849 [Identities X] (x y z u : X) : (T (a (K x y) (b z (1:X)) z) u) = (b (K x y) (R (K x y) (b z (1:X)) z)) :=
  (Eq.symm (Eq.trans (e4810 (K x y) z) (Eq.symm (e4848 x y z u))))
theorem e4850 [Identities X] (x y z u : X) : (T ((K x y)*(R (K y x) (b z (1:X)) z)) u) = (b (K y x) (R (K y x) (b z (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (Eq.symm (e4811 x y z)))) (e4849 y x z u))
theorem e4851 [Identities X] (x y z u w : X) : ((T (K x y) z)*(R (b (T (K x y) z) (1:X)) u w)) = (T ((K x y)*(R (K y x) u w)) z) :=
  (Eq.trans (e553 (K x y) z u w) (congrArg (fun j : X => (T ((K x y)*(R j u w)) z)) (e2399 x y)))
theorem e4852 [Identities X] (x y z u w : X) : ((T (K x y) z)*(R (T (K y x) z) u w)) = (T ((K x y)*(R (K y x) u w)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K x y) z)*(R j u w))) (e2667 x y z))) (e4851 x y z u w))
theorem e4853 [Identities X] (x y z u w : X) : ((K x (T y z))*(R (T (K y x) z) u w)) = (T ((K x y)*(R (K y x) u w)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (T (K y x) z) u w))) (Eq.symm (e2558 x y z)))) (e4852 x y z u w))
theorem e4854 [Identities X] (x y z u w : X) : ((K x (T y z))*(R (K y (T x z)) u w)) = (T ((K x y)*(R (K y x) u w)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*(R j u w))) (Eq.symm (e2558 y x z)))) (e4853 x y z u w))
theorem e4855 [Identities X] (x y z u : X) : ((K x (T y z))*(R (K y (T x z)) (b u (1:X)) u)) = (b (K y x) (R (K y x) (b u (1:X)) u)) :=
  (Eq.trans (e4854 x y z (b u (1:X)) u) (e4850 x y u z))
theorem e4856 [Identities X] (x y z u : X) : ((K x (K y z))*((K z y)*(R (K y (T z x)) (b u (1:X)) u))) = (b (K y z) (R (K y z) (b u (1:X)) u)) :=
  (Eq.trans (e4562 x y z (R (K y (T z x)) (b u (1:X)) u)) (e4855 z y x u))
theorem e4857 [Identities X] (x y z u : X) : (K x (K y (R z (b u (1:X)) u))) = (K x (K z y)) :=
  (e4802 (K x (K z y)) y z x (b u (1:X)) u (e4856 x z y u))
theorem e4858 [Identities X] (x y z u : X) : (K x (K y (R z u (b u (1:X))))) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e4758 z u))) (e4857 x y z (b u (1:X))))
theorem e4859 [Identities X] (x y z u : X) : (K x (K y (R z u (b u (1:X))))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4858 x y z u))) (e3184 x z y))
theorem e4860 [Identities X] (x y z u : X) : (K x (K y (z*(b u (1:X))))) = (K x (K y (s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e910 z u))) (e4859 x y (s z u) u))
theorem e4861 [Identities X] (x y z u : X) : (K x (K y (s z (b u (1:X))))) = (K x (K y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4757 y z u))) (e4860 x y z (b u (1:X)))))
theorem e4862 [Identities X] (x y z u : X) : (K x (K (T y z) (z*u))) = (K x (K y (b (b u (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4755 y z (b u (1:X))))) (e4861 x (T y z) z u)))
theorem e4863 [Identities X] (x y z u : X) : (K x (K y (T (z*u) z))) = (K x (K y (b (b u (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2562 y z (z*u)))) (e4862 x y z u))
theorem e4864 [Identities X] (x y z u : X) : (K x (K y (b (b z (1:X)) u))) = (K x (K y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4754 y u z))) (e4863 x y u z)))
theorem e4865 [Identities X] (x y z u : X) : (b x (T (x*y) (K z u))) = (y*(K z (K u (b (b x (1:X)) y)))) :=
  (Eq.trans (e3112 x y (K z u)) (congrArg (fun j : X => (y*j)) (Eq.symm (e2590 z u (b (b x (1:X)) y)))))
theorem e4866 [Identities X] (x y z u : X) : (b x (T (x*y) (K z u))) = (y*(K z (K u (x*y)))) :=
  (Eq.trans (e4865 x y z u) (congrArg (fun j : X => (y*j)) (e4864 z u x y)))
theorem e4867 [Identities X] (x y z u : X) : (x*(y*(K z (K u (x*y))))) = (T (x*y) (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4866 x y z u))) (e3 x (T (x*y) (K z u))))
theorem e4868 [Identities X] (x y z u w : X) : (K x (b (L (K y z) u w) (1:X))) = (L (K x (K z y)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x j) u w)) (e2399 y z))) (e2436 x (K y z) u w)))
theorem e4869 [Identities X] (x y z u w : X) : (L (K x (K y z)) u w) = (K x (L (K y z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2438 z y u w))) (e4868 x z y u w)))
theorem e4870 [Identities X] (x y z u w : X) : (L (K x (K y z)) u w) = (K x (L (K z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e3184 x z y))) (e4869 x z y u w))
theorem e4871 [Identities X] (x y z u w : X) : (L (K x (K y z)) u w) = (K x (K z (L y u w))) :=
  (Eq.trans (e4870 x y z u w) (congrArg (fun j : X => (K x j)) (e3793 z y u w)))
theorem e4872 [Identities X] (x y z u w : X) : (L (K x (K y z)) u w) = (K y (K z (L x u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e2620 y x z))) (e4871 y x z u w))
theorem e4873 [Identities X] (x y z u w : X) : ((x*y)*(K z (K u (L w y x)))) = (x*(y*(K w (K z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e4872 w z u y x))) (e37 x y (K w (K z u))))
theorem e4874 [Identities X] (x y z u w : X) : ((x*y)*(K z (K u (L w y x)))) = (x*(y*(K z (K u w)))) :=
  (Eq.trans (e4873 x y z u w) (congrArg (fun j : X => (x*(y*j))) (Eq.symm (e2590 z u w))))
theorem e4875 [Identities X] (x y z u w : X) : (K x (L (K y z) u w)) = (K x (K z (L y u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4871 x y z u w)) (e4869 x y z u w)))
theorem e4876 [Identities X] (x y z u w : X) : (K x (K y (L z u w))) = (K x (K z (L y u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3793 y z u w))) (e4875 x y z u w))
theorem e4877 [Identities X] (x y z u w : X) : (x*(K y (K z (L x u w)))) = (T x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4876 y x z u w))) (e3675 x y (L z u w)))
theorem e4878 [Identities X] (x y z u : X) : (x*(y*(K z (K u (x*y))))) = (T (x*y) (K z (L u y x))) :=
  (Eq.trans (Eq.symm (e4874 x y z u (x*y))) (e4877 (x*y) z u y x))
theorem e4879 [Identities X] (x y z u : X) : (T (x*y) (K z (L u y x))) = (T (x*y) (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4867 x y z u)) (e4878 x y z u)))
theorem e4880 (x y z : X) : (s (x*(y*z)) (T (x*y) (L z y x))) = (L z y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (x*y) (L z y x)))) (e37 x y z))) (e450 (x*y) (L z y x)))
theorem e4881 [Identities X] (x y z u : X) : (s (x*(y*(K z u))) (T (x*y) (K z (L u y x)))) = (L (K z u) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*(K z u))) (T (x*y) j))) (e3793 z u y x))) (e4880 x y (K z u)))
theorem e4882 [Identities X] (x y z u : X) : (s (x*(y*(K z u))) (T (x*y) (K z u))) = (L (K z u) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*(K z u))) j)) (e4879 x y z u))) (e4881 x y z u))
theorem e4883 [Identities X] (x y z u : X) : (b (T (x*y) (K z u)) (x*(y*(K z u)))) = (T (L (K z u) y x) (T (x*y) (K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T (x*y) (K z u)))) (e4882 x y z u))) (e43 (x*(y*(K z u))) (T (x*y) (K z u)))))
theorem e4884 [Identities X] (x y z u : X) : (T (L x y z) (T u x)) = (L (T x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e1744 x u))) (e41 x (T u x) y z)))
theorem e4885 [Identities X] (x y z u : X) : (b (T (x*y) (K z u)) (x*(y*(K z u)))) = (L (T (K z u) (x*y)) y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4883 x y z u))) (e4884 (K z u) y x (x*y)))
theorem e4886 [Identities X] (x y z u : X) : (b (T (x*y) (K z u)) (x*(y*(K z u)))) = (L (K z (T u (x*y))) y x) :=
  (Eq.trans (e4885 x y z u) (congrArg (fun j : X => (L j y x)) (Eq.symm (e2558 z u (x*y)))))
theorem e4887 [Identities X] (x y : X) : (s x (s y (s y x))) = (K x (b x y)) :=
  (Eq.symm (Eq.trans (e3045 x (b x y)) (congrArg (fun j : X => (s x j)) (e2255 x y))))
theorem e4888 [Identities X] (x y z u : X) : (K (T (x*y) (K z u)) (b (T (x*y) (K z u)) (x*(y*(K z u))))) = (s (T (x*y) (K z u)) (s (x*(y*(K z u))) (L (K z u) y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (x*y) (K z u)) (s (x*(y*(K z u))) j))) (e4882 x y z u))) (e4887 (T (x*y) (K z u)) (x*(y*(K z u))))))
theorem e4889 [Identities X] (x y z u : X) : (K (T (x*y) (K z u)) (b (T (x*y) (K z u)) (x*(y*(K z u))))) = (s (T (x*y) (K z u)) (x*y)) :=
  (Eq.trans (e4888 x y z u) (congrArg (fun j : X => (s (T (x*y) (K z u)) j)) (e1576 x y (K z u))))
theorem e4890 [Identities X] (x y : X) : (K x y) = (s (T x y) x) :=
  (Eq.symm (Eq.trans (e1128 x y) (Eq.symm (e2348 x y))))
theorem e4891 [Identities X] (x y z u : X) : (K (T (x*y) (K z u)) (b (T (x*y) (K z u)) (x*(y*(K z u))))) = (K (x*y) (K z u)) :=
  (Eq.symm (Eq.trans (e4890 (x*y) (K z u)) (Eq.symm (e4889 x y z u))))
theorem e4892 [Identities X] (x y z u : X) : (K (T (x*y) (K z u)) (b (T (x*y) (K z u)) (x*(y*(K z u))))) = (K z (K u (x*y))) :=
  (Eq.symm (Eq.trans (e2590 z u (x*y)) (Eq.symm (e4891 x y z u))))
theorem e4893 [Identities X] (x y z u : X) : (K (T (x*y) (K z u)) (L (K z (T u (x*y))) y x)) = (K z (K u (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T (x*y) (K z u)) j)) (e4886 x y z u))) (e4892 x y z u))
theorem e4894 [Identities X] (x y z u : X) : (K (T (x*y) (K z u)) (K z (L (T u (x*y)) y x))) = (K z (K u (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T (x*y) (K z u)) j)) (e3793 z (T u (x*y)) y x))) (e4893 x y z u))
theorem e4895 [Identities X] (x y z u : X) : (K x (K (T (y*z) (K x u)) (L (T u (y*z)) z y))) = (K x (K u (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4894 y z x u)) (e2620 (T (y*z) (K x u)) x (L (T u (y*z)) z y))))
theorem e4896 [Identities X] (x y z u : X) : (K x (K (T y (K x z)) u)) = (K x (K y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2521 y (K x z) u)))) (e2723 x (K y u) z))
theorem e4897 [Identities X] (x y z u : X) : (K x (K (y*z) (L (T u (y*z)) z y))) = (K x (K u (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4895 x y z u)) (e4896 x (y*z) u (L (T u (y*z)) z y))))
theorem e4898 [Identities X] (x y z u : X) : (K x (K (y*z) (L u z y))) = (K x (K u (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3794 (y*z) u z y))) (e4897 x y z u))
theorem e4899 [Identities X] (x y : X) : (T x (y*(K x y))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2592 y x))) (e1744 x (y*(K x y)))))
theorem e4900 [Identities X] (x y z : X) : ((T x y)*((T y x)*z)) = (x*(y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1778 y x z))) (e1742 x y ((T y x)*z))))
theorem e4901 [Identities X] (x y : X) : (x*(y*(K x y))) = ((T x y)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e2799 y x))) (e4900 x y (K x y))))
theorem e4902 [Identities X] (x y : X) : (T x (b (s x y) (1:X))) = (T x (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b x j))) (e97 x y))) (e1734 x (s x y))))
theorem e4903 [Identities X] (x y : X) : (b (s x y) (T x (b x y))) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e4902 x y))) (e4068 x y))
theorem e4904 [Identities X] (x y : X) : (b (s x (y*x)) (T x (b x (y*x)))) = (x*y) :=
  (Eq.trans (e4903 x (y*x)) (congrArg (fun j : X => (x*j)) (e15 y x)))
theorem e4905 [Identities X] (x y : X) : (b (s x (y*x)) (T x (T y x))) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x (y*x)) (T x j))) (Eq.symm (e13 y x)))) (e4904 x y))
theorem e4906 [Identities X] (x y : X) : (b (s x (y*x)) (T x y)) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x (y*x)) j)) (e1744 x y))) (e4905 x y))
theorem e4907 [Identities X] (x y : X) : (s (T x y) (x*y)) = (s x (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (e4906 x y))) (e165 (T x y) (s x (y*x))))
theorem e4908 [Identities X] (x y : X) : (s (T x (y*(K x y))) ((T x y)*y)) = (s x ((y*(K x y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (y*(K x y))) j)) (e4901 x y))) (e4907 x (y*(K x y))))
theorem e4909 [Identities X] (x y : X) : (s (T x y) ((T x y)*y)) = (s x ((y*(K x y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((T x y)*y))) (e4899 x y))) (e4908 x y))
theorem e4910 [Identities X] (x y : X) : (s (T x y) ((T x y)*y)) = (s x (x*y)) :=
  (Eq.trans (e4909 x y) (congrArg (fun j : X => (s x j)) (e2543 y x)))
theorem e4911 [Identities X] (x y : X) : (b (s x (x*y)) (T x y)) = ((T x y)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x y))) (e4910 x y))) (e97 (T x y) ((T x y)*y)))
theorem e4912 [Identities X] (x y z u : X) : (b (s (x*((K y z)*u)) (x*(T u (K y z)))) (T (x*((K y z)*u)) (L (K z y) u x))) = ((T (x*((K y z)*u)) (L (K z y) u x))*(L (K z y) u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*((K y z)*u)) j) (T (x*((K y z)*u)) (L (K z y) u x)))) (e2783 x y z u))) (e4911 (x*((K y z)*u)) (L (K z y) u x)))
theorem e4913 [Identities X] (x y z u : X) : (b (s (x*((K y z)*u)) (x*(T u (K y z)))) (T (x*((K y z)*u)) (K z (L y u x)))) = ((T (x*((K y z)*u)) (L (K z y) u x))*(L (K z y) u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*((K y z)*u)) (x*(T u (K y z)))) (T (x*((K y z)*u)) j))) (e3793 z y u x))) (e4912 x y z u))
theorem e4914 [Identities X] (x y z : X) : (K x (T ((b y (1:X))*z) y)) = (K x (z*(b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4754 x (b y (1:X)) z)) (e3362 x ((b y (1:X))*z) y)))
theorem e4915 [Identities X] (x y z : X) : (T x (T (T y x) z)) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e63 y z x))) (e1744 x (T y z)))
theorem e4916 [Identities X] (x y z : X) : (T x (T y (T z (T y x)))) = (T x (T (T y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e1744 (T y x) z))) (e4915 x y (T z (T y x)))))
theorem e4917 [Identities X] (x y z : X) : (T x (T y (T z (T y x)))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4916 x y z))) (e4915 x y z))
theorem e4918 [Identities X] (x y z : X) : (s (T x (T y z)) (b (T (T y x) z) x)) = (T y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (T y z)) (b j x))) (e63 y z x))) (e3800 x (T y z)))
theorem e4919 [Identities X] (x y z : X) : (s (T x (T y (T z (T y x)))) (b (T (T y x) z) x)) = (T y (T z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x (T y (T z (T y x)))) (b j x))) (e1744 (T y x) z))) (e4918 x y (T z (T y x))))
theorem e4920 [Identities X] (x y z : X) : (s (T x (T y z)) (b (T (T y x) z) x)) = (T y (T z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (T (T y x) z) x))) (e4917 x y z))) (e4919 x y z))
theorem e4921 [Identities X] (x y z : X) : (T x (T y (T x z))) = (T x y) :=
  (Eq.trans (Eq.symm (e4920 z x y)) (e4918 z x y))
theorem e4922 [Identities X] (x y z : X) : (T x (T y (T x z))) = (x*(K x y)) :=
  (Eq.trans (e4921 x y z) (e2349 x y))
theorem e4923 [Identities X] (x y z : X) : (K x (T y (T x z))) = (K x y) :=
  (e3144 x (T y (T x z)) (K x y) (e4922 x y z))
theorem e4924 [Identities X] (x y z : X) : ((K x y)*(T x z)) = ((T x y)*(K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (Eq.symm (e2348 x z)))) (e2768 x y (T x z))))
theorem e4925 [Identities X] (x y z : X) : ((K x y)*(T x z)) = ((K x z)*(T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4924 x y z))) (e2567 x y z))
theorem e4926 [Identities X] (x y z : X) : ((K x y)*(T x (T z y))) = (T (T x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2564 x z y)) (e4925 x (T z y) y)))
theorem e4927 [Identities X] (x y z : X) : (T (T x y) (T z y)) = ((K x y)*(T x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2640 x y z))) (e4925 x z y))
theorem e4928 [Identities X] (x y z : X) : (T x (T (T y z) z)) = (T x y) :=
  (Eq.symm (e2 (K x z) (T x (T (T y z) z)) (T (T x z) (T y z)) (T x y) (e4926 x z (T y z)) (Eq.symm (e4927 x z y))))
theorem e4929 [Identities X] (x y z : X) : (T x (s (y*z) y)) = (T x (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j y))) (e53 y z))) (e4928 x (s (y*z) y) y)))
theorem e4930 [Identities X] (x y z u : X) : (T x (K y (R z u (b u (1:X))))) = (x*(K y (K z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4858 y x z u))) (e3675 x y (R z u (b u (1:X))))))
theorem e4931 [Identities X] (x y z u : X) : (T x (K y (R z u (b u (1:X))))) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4930 x y z u))) (e2621 x y z))
theorem e4932 [Identities X] (x y : X) : (R (b x y) x (b x (1:X))) = (T (y*(b x (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e910 y x))) (e133 y x x (b x (1:X)))))
theorem e4933 [Identities X] (x y z u w : X) : (R (K x (K y z)) u w) = (K x (R (K y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e2620 y x z))) (e4771 y x z u w))
theorem e4934 [Identities X] (x y z : X) : ((K x (K y z))*x) = (T x (K z y)) :=
  (Eq.symm (Eq.trans (e2563 x (K z y)) (congrArg (fun j : X => (j*x)) (e3184 x z y))))
theorem e4935 [Identities X] (x y z u w : X) : ((R (K x (K y (b z (1:X)))) u w)*x) = (T x (K (b (R z u w) (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e4762 x y z u w)))) (e4934 x y (b (R z u w) (1:X))))
theorem e4936 [Identities X] (x y z u w : X) : (T x (K (b (R y z u) (1:X)) w)) = ((R (K x (K y w)) z u)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j z u)*x)) (e4759 x w y))) (e4935 x w y z u)))
theorem e4937 [Identities X] (x y z u w : X) : (T x (K (b (R y z u) (1:X)) w)) = ((K x (R (K y w) z u))*x) :=
  (Eq.trans (e4936 x y z u w) (congrArg (fun j : X => (j*x)) (e4933 x y w z u)))
theorem e4938 [Identities X] (x y z u w : X) : (T x (K (b (R y z u) (1:X)) w)) = (T x (R (K y w) z u)) :=
  (Eq.symm (Eq.trans (e2563 x (R (K y w) z u)) (Eq.symm (e4937 x y z u w))))
theorem e4939 [Identities X] (x y z : X) : (T x (K (b y (1:X)) z)) = (T x (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3358 x z y)) (e2623 x z (b y (1:X)))))
theorem e4940 [Identities X] (x y z u w : X) : (T x (R (K y z) u w)) = (T x (K z (R y u w))) :=
  (Eq.trans (Eq.symm (e4938 x y u w z)) (e4939 x (R y u w) z))
theorem e4941 [Identities X] (x y z u w : X) : (R (K x (K y z)) u w) = (K x (K y (R z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e4763 x y z))) (e4764 x y z u w))
theorem e4942 [Identities X] (x y z u w : X) : (x*(R (K x (K y z)) u w)) = (T x (K y (R z u w))) :=
  (Eq.symm (Eq.trans (e2349 x (K y (R z u w))) (congrArg (fun j : X => (x*j)) (Eq.symm (e4941 x y z u w)))))
theorem e4943 [Identities X] (x y z u w : X) : (x*(R (K x (K y z)) u w)) = (T x (R (K y z) u w)) :=
  (Eq.symm (Eq.trans (e2349 x (R (K y z) u w)) (congrArg (fun j : X => (x*j)) (Eq.symm (e4933 x y z u w)))))
theorem e4944 [Identities X] (x y z u w : X) : (T x (R (K y z) u w)) = (T x (K y (R z u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4942 x y z u w)) (e4943 x y z u w)))
theorem e4945 [Identities X] (x y z u w : X) : (T x (K y (R z u w))) = (T x (K z (R y u w))) :=
  (Eq.trans (Eq.symm (e4940 x z y u w)) (e4944 x z y u w))
theorem e4946 [Identities X] (x y z u : X) : (T x (K (b y z) (R u y (b y (1:X))))) = (T x (K u (T (z*(b y (1:X))) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K u j))) (e4932 y z))) (e4945 x u (b y z) y (b y (1:X)))))
theorem e4947 [Identities X] (x y z u : X) : (T x (K y (T (z*(b u (1:X))) u))) = (T x (K y (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4931 x (b u z) y u)) (e4946 x u z y)))
theorem e4948 [Identities X] (x y z u : X) : (T x (K (T y z) (b z u))) = (T x (K y (u*(b z (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2600 y z (u*(b z (1:X)))))) (e4947 x (T y z) u z)))
theorem e4949 [Identities X] (x y z u : X) : (T x (K y (z*(b u (1:X))))) = (T x (K y (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4018 y u z))) (e4948 x y u z)))
theorem e4950 [Identities X] (x y z u : X) : (T (T x y) (K y (s z u))) = (T x (T y (b (z*(b u (1:X))) (1:X)))) :=
  (Eq.trans (Eq.symm (e4949 (T x y) y z u)) (e3359 x y (z*(b u (1:X)))))
theorem e4951 [Identities X] (x y z u : X) : (T x (T y (b (z*(b u (1:X))) (1:X)))) = (T x (T y (s z u))) :=
  (Eq.trans (Eq.symm (e4950 x y z u)) (e2581 x y (s z u)))
theorem e4952 [Identities X] (x y z u : X) : (T x (T y (z*(b u (1:X))))) = (T x (T y (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4951 x y z u)) (e3360 x y (z*(b u (1:X))))))
theorem e4953 [Identities X] (x y z u : X) : (T x (T y (z*(b u (1:X))))) = (x*(K x (T y (s z u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4952 x y z u))) (e2349 x (T y (s z u))))
theorem e4954 [Identities X] (x y z u : X) : (K x (T y (z*(b u (1:X))))) = (K x (T y (s z u))) :=
  (e3144 x (T y (z*(b u (1:X)))) (K x (T y (s z u))) (e4953 x y z u))
theorem e4955 [Identities X] (x y z u w : X) : (K (s x ((y*(K z u))*w)) u) = (K (s x (y*w)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x j) u)) (e3026 y z u w))) (e4505 x ((y*(K z u))*w) u (b ((s y z)*w) (y*w)))))
theorem e4956 [Identities X] (x y z u w : X) : (K (s x (((K y z)*u)*w)) y) = (K (s x (u*w)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x (j*w)) y)) (e2556 y z u))) (e4955 x ((K y z)*u) (T z u) y w)))
theorem e4957 [Identities X] (x y z : X) : (K x (s (y*z) y)) = (K (T x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) j)) (e53 y z))) (e2600 x y (s (y*z) y))))
theorem e4958 [Identities X] (x y z : X) : (s (x*(s (y*(b x z)) y)) x) = (s (y*(s z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e67 y z x))) (e65 x (s (y*(s z x)) y)))
theorem e4959 [Identities X] (x y z : X) : (s (x*(s (y*z) y)) x) = (s (y*(s (x*z) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(s (y*j) y)) x)) (e9 x z))) (e4958 x y (x*z)))
theorem e4960 [Identities X] (x y z : X) : (s (s (x*(s (y*z) y)) x) (s (x*z) x)) = (K y (s (x*z) x)) :=
  (Eq.symm (Eq.trans (e3132 y (s (x*z) x)) (congrArg (fun j : X => (s j (s (x*z) x))) (e4959 y x z))))
theorem e4961 [Identities X] (x y z : X) : (s (s (x*(s (y*z) y)) x) (s (x*z) x)) = (K (T y x) z) :=
  (Eq.trans (e4960 x y z) (e4957 y x z))
theorem e4962 [Identities X] (x y z : X) : (s (s (x*(y*(K z y))) x) (s (x*y) x)) = (K (T z x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (x*j) x) (s (x*y) x))) (e2350 z y))) (e4961 x z y))
theorem e4963 [Identities X] (x y z : X) : ((K (T x y) z)*(s (y*z) y)) = (s (y*(z*(K x z))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (y*z) y))) (e4962 y z x))) (e17 (s (y*(z*(K x z))) y) (s (y*z) y)))
theorem e4964 [Identities X] (x y z : X) : (s (s (x*y) x) (s (x*(y*(K z y))) x)) = (K y (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (x*y) x) j)) (e4963 z x y))) (e2831 (s (x*y) x) (T z x) y))
theorem e4965 [Identities X] (x y z u w v5 : X) : (K x (T (s y (((K x z)*u)*w)) v5)) = (s (s (v5*x) v5) (s (v5*(x*(K (s y (u*w)) x))) v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (v5*x) v5) (s (v5*(x*j)) v5))) (e4956 y x z u w))) (e4964 v5 x (s y (((K x z)*u)*w)))))
theorem e4966 [Identities X] (x y z u w v5 : X) : (K x (T (s y (((K x z)*u)*w)) v5)) = (K x (T (s y (u*w)) v5)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4965 x y z u w v5))) (e4964 v5 x (s y (u*w))))
theorem e4967 [Identities X] (x y z u w v5 : X) : (K x (T (s y ((z*(T x u))*w)) v5)) = (K x (T (s y ((z*x)*w)) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (s y (j*w)) v5))) (e2760 x u z))) (e4966 x y (T u z) (z*x) w v5))
theorem e4968 [Identities X] (x y z u : X) : (K (T x (y*z)) (s u ((y*(T x (y*z)))*z))) = (K (T x (y*z)) (s u (x*(y*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x (y*z)) (s u j))) (e23 (y*z) x))) (e4042 (T x (y*z)) u y z)))
theorem e4969 [Identities X] (x y z u : X) : (K (T x (y*z)) (s u ((y*(T x (y*z)))*z))) = (K x (T (s u (x*(y*z))) (y*z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4968 x y z u))) (e2562 x (y*z) (s u (x*(y*z)))))
theorem e4970 [Identities X] (x y z : X) : (K x (T (s y (x*z)) z)) = (K x (b (x*z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e43 y (x*z)))) (e3370 x (s y (x*z)) z)))
theorem e4971 [Identities X] (x y z : X) : (K x (T (s y (x*z)) z)) = (K x (b z (b x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4970 x y z))) (e2878 x z y))
theorem e4972 [Identities X] (x y z u : X) : (K (T x (y*z)) (s u ((y*(T x (y*z)))*z))) = (K x (b (y*z) (b x u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4969 x y z u))) (e4971 x u (y*z)))
theorem e4973 [Identities X] (x y z u : X) : (K x (T (s y ((z*(T x (z*u)))*u)) (z*u))) = (K x (b (z*u) (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4972 x z u y)) (e2562 x (z*u) (s y ((z*(T x (z*u)))*u)))))
theorem e4974 [Identities X] (x y z u : X) : (K x (T (s y ((z*x)*u)) (z*u))) = (K x (b (z*u) (b x y))) :=
  (Eq.trans (Eq.symm (e4967 x y z (z*u) u (z*u))) (e4973 x y z u))
theorem e4975 [Identities X] (x y z u : X) : (K x (T y ((x*z)*u))) = (K x (T y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e809 x z u))) (e3995 x y z u ((x*z)*u))))
theorem e4976 [Identities X] (x y z u : X) : (K x (T y (z*(K x u)))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e2474 z x u))) (e3947 x y (z*(K x u)) u)))
theorem e4977 [Identities X] (x y z u w : X) : (K x (T y ((z*(K u x))*w))) = (K x (T y (z*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e3026 z u x w))) (e4976 x y ((z*(K u x))*w) (b ((s z u)*w) (z*w)))))
theorem e4978 [Identities X] (x y z u : X) : (K x (T y ((z*x)*u))) = (K x (T y ((x*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (j*u)))) (e6 x z))) (e4977 x y (x*z) z u))
theorem e4979 [Identities X] (x y z u : X) : (K x (T y ((z*x)*u))) = (K x (T y (z*u))) :=
  (Eq.trans (e4978 x y z u) (e4975 x y z u))
theorem e4980 [Identities X] (x y z u : X) : (K x (T (s y ((z*x)*u)) (z*u))) = (K x (b ((z*x)*u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e43 y ((z*x)*u)))) (e4979 x (s y ((z*x)*u)) z u)))
theorem e4981 [Identities X] (x y z u : X) : (K x (b ((y*x)*z) u)) = (K x (b (y*z) (b x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4974 x u y z)) (e4980 x u y z)))
theorem e4982 [Identities X] (x y z : X) : (K x (b ((y*x)*(b y (1:X))) z)) = (K x (b x z)) :=
  (Eq.trans (e4981 x y (b y (1:X)) z) (congrArg (fun j : X => (K x j)) (e26 y (b x z))))
theorem e4983 [Identities X] (x y : X) : (R (x*(K y x)) y (b y (1:X))) = ((y*x)*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (b y (1:X)))) (e2350 y x))) (e910 (y*x) y))
theorem e4984 [Identities X] (x y z : X) : (((K x y)*z)*(b x (1:X))) = ((K x y)*(z*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (e4141 x z y))) (e37 (K x y) z (b x (1:X))))
theorem e4985 [Identities X] (x y z : X) : (R (K x y) z (b x (1:X))) = (K x y) :=
  (e830 (K x y) z (b x (1:X)) (K x y) (e4984 x y z))
theorem e4986 [Identities X] (x y z : X) : (K x (R y z (b x (1:X)))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e4985 x y (y*z))) (e3472 x y z (b x (1:X)))))
theorem e4987 [Identities X] (x y z u : X) : (R (x*(K y x)) z u) = (s (y*(R x z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e2350 y x))) (e58 y x z u))
theorem e4988 [Identities X] (x y z u : X) : ((R x y z)*(K u (R x y z))) = (R (x*(K u x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e4987 x u y z))) (e2350 u (R x y z))))
theorem e4989 [Identities X] (x y z : X) : (R (x*(K y x)) z (b y (1:X))) = ((R x z (b y (1:X)))*(K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x z (b y (1:X)))*j)) (e4986 y x z))) (e4988 x z (b y (1:X)) y)))
theorem e4990 [Identities X] (x y z u : X) : ((R x y z)*(K u x)) = ((K u x)*(R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K u x)*(R j y z))) (e1070 x u))) (e56 (K u x) x y z)))
theorem e4991 [Identities X] (x y z : X) : (R (x*(K y x)) z (b y (1:X))) = ((K y x)*(R x z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4989 x y z))) (e4990 x z (b y (1:X)) y))
theorem e4992 [Identities X] (x y z : X) : (b x ((K y x)*z)) = (b (T x y) z) :=
  (e117 x (b (T x y) z) ((K y x)*z) (e2523 x y z))
theorem e4993 [Identities X] (x y z : X) : (b x ((K y x)*z)) = ((K y x)*(b x z)) :=
  (Eq.trans (e4992 x y z) (Eq.symm (e2842 y x z)))
theorem e4994 [Identities X] (x y z : X) : (b x (R (x*(K y x)) z (b y (1:X)))) = ((K y x)*(b x (R x z (b y (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e4991 x y z)))) (e4993 x y (R x z (b y (1:X)))))
theorem e4995 [Identities X] (x y : X) : (b x (R (x*(K y x)) y (b y (1:X)))) = ((K y x)*(a x y (b y (1:X)))) :=
  (Eq.trans (e4994 x y y) (congrArg (fun j : X => ((K y x)*j)) (e4816 x y)))
theorem e4996 [Identities X] (x y : X) : ((K x y)*(a y x (b x (1:X)))) = (b y ((x*y)*(b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e4983 y x))) (e4995 y x)))
theorem e4997 [Identities X] (x y z : X) : (K x (b (b x ((y*x)*(b y (1:X)))) z)) = (K x (b (a x y (b y (1:X))) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (e4996 y x))) (e2885 x y (a x y (b y (1:X))) z))
theorem e4998 [Identities X] (x y z : X) : (K x (b ((y*x)*(b y (1:X))) (x*z))) = (K x (b (a x y (b y (1:X))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4997 x y z)) (e2900 x ((y*x)*(b y (1:X))) z)))
theorem e4999 [Identities X] (x y z : X) : (K x (b (a x y (b y (1:X))) z)) = (K x (b x (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4982 x y (x*z))) (e4998 x y z)))
theorem e5000 [Identities X] (x y z : X) : (K x (b (a x y (b y (1:X))) z)) = (K x z) :=
  (Eq.trans (e4999 x y z) (congrArg (fun j : X => (K x j)) (e9 x z)))
theorem e5001 (x y : X) : (x*(a x y (b y (1:X)))) = (R x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4816 x y))) (e3 x (R x y (b y (1:X)))))
theorem e5002 [Identities X] (x y z : X) : (K x (s (x*y) z)) = (K x (s y (b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j z))) (e23 y x))) (e4526 x y y z))
theorem e5003 [Identities X] (x y z : X) : (K x (s (x*y) z)) = (K x (b (s z y) x)) :=
  (Eq.trans (Eq.symm (e3159 x z y)) (e3170 x (b (s z y) x) y))
theorem e5004 [Identities X] (x y z : X) : (K x (s y (b x z))) = (K x (b (s z y) x)) :=
  (Eq.trans (Eq.symm (e5002 x y z)) (e5003 x y z))
theorem e5005 [Identities X] (x y z : X) : (K x (b (s (x*y) z) x)) = (K x (s z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s z j))) (e9 x y))) (e5004 x z (x*y))))
theorem e5006 [Identities X] (x y z : X) : (K x (s (b y (x*z)) z)) = (K x (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (e165 (x*z) y))) (e5005 x z (b y (x*z)))))
theorem e5007 [Identities X] (x y z : X) : (K x (s (b y (R x z (b z (1:X)))) (a x z (b z (1:X))))) = (K x (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (b y j) (a x z (b z (1:X)))))) (e5001 x z))) (e5006 x y (a x z (b z (1:X)))))
theorem e5008 [Identities X] (x y z u : X) : (K x (T y (b (x*z) u))) = (K x (T y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (b j u)))) (e9 x z))) (e4238 x y (x*z) u)))
theorem e5009 [Identities X] (x y z u : X) : (K x (T y (b (z*u) ((x*z)*u)))) = (K x (T y (a x z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (Eq.symm (e267 x z u)))) (e5008 x y (z*u) ((x*z)*u))))
theorem e5010 [Identities X] (x y z u : X) : (K x (T y (R (T x (z*u)) z u))) = (K x (T y (a x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e2020 z u x))) (e5009 x y z u))
theorem e5011 [Identities X] (x y z u : X) : ((R (T x y) z u)*x) = (x*(R (T x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j z u))) (e407 x y))) (e56 x (T x y) z u)))
theorem e5012 [Identities X] (x y z u : X) : (T x (R (T x y) z u)) = x :=
  (e25 (R (T x y) z u) x x (e5011 x y z u))
theorem e5013 [Identities X] (x y z u w : X) : (K x (T y (R (T x z) u w))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e5012 x z u w))) (e2562 x (R (T x z) u w) y)))
theorem e5014 [Identities X] (x y z u : X) : (K x (T y (a x z u))) = (K x y) :=
  (Eq.trans (Eq.symm (e5010 x y z u)) (e5013 x y (z*u) z u))
theorem e5015 [Identities X] (x y z u : X) : (K x (s y (a x z u))) = (K x (b (a x z u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e43 y (a x z u)))) (e5014 x (s y (a x z u)) z u)))
theorem e5016 [Identities X] (x y z : X) : (K x (b (a x y (b y (1:X))) (b z (R x y (b y (1:X)))))) = (K x (b z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5007 x z y)) (e5015 x (b z (R x y (b y (1:X)))) y (b y (1:X)))))
theorem e5017 [Identities X] (x y z : X) : (K x (b y (R x z (b z (1:X))))) = (K x (b y x)) :=
  (Eq.trans (Eq.symm (e5000 x z (b y (R x z (b z (1:X)))))) (e5016 x z y))
theorem e5018 [Identities X] (x y : X) : (T ((x*y)*(b x (1:X))) x) = (R y x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x (b x (1:X)))) (e9 x y))) (e4932 x (x*y))))
theorem e5019 [Identities X] (x y : X) : (K x ((x*y)*(b x (1:X)))) = (K x (R y x (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5018 x y))) (e2801 x ((x*y)*(b x (1:X))))))
theorem e5020 [Identities X] (x y : X) : (K x (R y x (b x (1:X)))) = (K x (b x (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3213 x (x*y))) (e5019 x y)))
theorem e5021 [Identities X] (x y : X) : (K x (R y x (b x (1:X)))) = (K x y) :=
  (Eq.trans (e5020 x y) (congrArg (fun j : X => (K x j)) (e9 x y)))
theorem e5022 [Identities X] (x y : X) : (K x y) = (b x (T x (R y x (b x (1:X))))) :=
  (Eq.trans (Eq.symm (e5021 x y)) (e2348 x (R y x (b x (1:X)))))
theorem e5023 [Identities X] (x y : X) : (s (x*(R y x (b x (1:X)))) x) = ((x*y)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e5018 x y))) (e65 x ((x*y)*(b x (1:X)))))
theorem e5024 [Identities X] (x y : X) : (b (R x y (b y (1:X))) ((y*x)*(b y (1:X)))) = (b y (T y (R x y (b y (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y (b y (1:X))) j)) (e5023 y x))) (e1662 (R x y (b y (1:X))) y))
theorem e5025 [Identities X] (x y : X) : (K x y) = (b (R y x (b x (1:X))) ((x*y)*(b x (1:X)))) :=
  (Eq.symm (Eq.trans (e5024 y x) (Eq.symm (e5022 x y))))
theorem e5026 [Identities X] (x y : X) : ((R x y (b y (1:X)))*(K y x)) = ((y*x)*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y (b y (1:X)))*j)) (Eq.symm (e5025 y x)))) (e3 (R x y (b y (1:X))) ((y*x)*(b y (1:X)))))
theorem e5027 [Identities X] (x y z u : X) : ((K x y)*((R x z u)*(K y x))) = (R x z u) :=
  (e2 (K y x) (R x z u) ((R x z u)*(K y x)) ((K x y)*((R x z u)*(K y x))) (Eq.symm (e4990 x z u y)) (e2615 y x ((R x z u)*(K y x))))
theorem e5028 [Identities X] (x y : X) : ((K x y)*((y*x)*(b y (1:X)))) = (R x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5026 x y))) (e5027 x y y (b y (1:X))))
theorem e5029 [Identities X] (x y z : X) : (K x (b y ((z*x)*(b z (1:X))))) = (K x (b y (R x z (b z (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e5028 x z))) (e2895 x y z ((z*x)*(b z (1:X))))))
theorem e5030 [Identities X] (x y z : X) : (K x (b y ((z*x)*(b z (1:X))))) = (K x (b y x)) :=
  (Eq.trans (e5029 x y z) (e5017 x y z))
theorem e5031 [Identities X] (x y z u : X) : (T (s (x*y) (z*y)) u) = (R (T (s x z) u) z y) :=
  (Eq.symm (Eq.trans (e55 (s x z) u z y) (congrArg (fun j : X => (T j u)) (e49 x z y))))
theorem e5032 [Identities X] (x y z : X) : (K x (T (s y z) y)) = (K x (b z y)) :=
  (e2 y (K x (b z y)) ((K x (s y z))*y) (K x (T (s y z) y)) (Eq.symm (e2836 x y z)) (e2557 y x (s y z)))
theorem e5033 [Identities X] (x y z u : X) : (K x (R (T (s y z) (y*u)) z u)) = (K x (b (z*u) (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5031 y u z (y*u)))) (e5032 x (y*u) (z*u)))
theorem e5034 [Identities X] (x y z u : X) : (K x (R (T y (z*u)) (b y z) u)) = (K x (b ((b y z)*u) (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R (T j (z*u)) (b y z) u))) (e165 z y))) (e5033 x z (b y z) u))
theorem e5035 [Identities X] (x y z u w : X) : (R (T (K x y) z) (y*u) w) = (T (K x (R y u w)) z) :=
  (Eq.trans (e55 (K x y) z (y*u) w) (congrArg (fun j : X => (T j z)) (e3472 x y u w)))
theorem e5036 [Identities X] (x y z u w : X) : (R (T (K x y) z) (y*u) w) = (K x (T (R y u w) z)) :=
  (Eq.trans (e5035 x y z u w) (Eq.symm (e2558 x (R y u w) z)))
theorem e5037 [Identities X] (x y z u w : X) : (R (T (K x y) z) (y*u) w) = (K x (R (T y z) u w)) :=
  (Eq.trans (e5036 x y z u w) (congrArg (fun j : X => (K x j)) (Eq.symm (e55 y z u w))))
theorem e5038 [Identities X] (x y z u w : X) : (R (K x (T y z)) (y*u) w) = (K x (R (T y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (y*u) w)) (Eq.symm (e2558 x y z)))) (e5037 x y z u w))
theorem e5039 [Identities X] (x y z u w : X) : (K x (R (T y z) (b y u) w)) = (R (K x (T y z)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x (T y z)) j w)) (e3 y u))) (e5038 x y z (b y u) w)))
theorem e5040 [Identities X] (x y z u : X) : (K x (b ((b y z)*u) (z*u))) = (R (K x (T y (z*u))) z u) :=
  (Eq.trans (Eq.symm (e5034 x y z u)) (e5039 x y (z*u) z u))
theorem e5041 [Identities X] (x y z : X) : (R (K x (T y ((z*x)*(b z (1:X))))) (z*x) (b z (1:X))) = (K x (b ((b y (z*x))*(b z (1:X))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5030 x ((b y (z*x))*(b z (1:X))) z)) (e5040 x y (z*x) (b z (1:X)))))
theorem e5042 [Identities X] (x y z : X) : (R (K x (T y (s (z*x) z))) (z*x) (b z (1:X))) = (K x (b ((b y (z*x))*(b z (1:X))) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (z*x) (b z (1:X)))) (e4954 x y (z*x) z))) (e5041 x y z))
theorem e5043 [Identities X] (x y z : X) : (R (K x (T y (T x z))) (z*x) (b z (1:X))) = (K x (b ((b y (z*x))*(b z (1:X))) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x j) (z*x) (b z (1:X)))) (e4929 y z x))) (e5042 x y z))
theorem e5044 [Identities X] (x y z : X) : (K x (b ((b y (z*x))*(b z (1:X))) x)) = (R (K x y) (z*x) (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (z*x) (b z (1:X)))) (e4923 x y z))) (e5043 x y z)))
theorem e5045 [Identities X] (x y z : X) : (K x (b ((b y (z*x))*(b z (1:X))) x)) = (K (R x z (b z (1:X))) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e5044 x y z))) (e4421 x y z (b z (1:X))))
theorem e5046 [Identities X] (x y z : X) : (K (R x y (b y (1:X))) (R z (b z y) x)) = (K x (b (((b z y)*x)*(b y (1:X))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*(b y (1:X))) x))) (e3411 z y x))) (e5045 x (R z (b z y) x) y)))
theorem e5047 [Identities X] (x y z : X) : (R (K (R x y (b y (1:X))) z) y x) = (K x (b (((b z y)*x)*(b y (1:X))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5046 x y z)) (e3458 (R x y (b y (1:X))) z y x)))
theorem e5048 [Identities X] (x y z u : X) : (K x (b (R (b y (1:X)) z u) (1:X))) = (R (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e2432 x y))) (e3154 x (b y (1:X)) z u)))
theorem e5049 [Identities X] (x y z u w : X) : (L x y (R (K x z) u w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e5048 x z u w))) (e2891 x y (b (R (b z (1:X)) u w) (1:X))))
theorem e5050 [Identities X] (x y z u w : X) : (L x y (K (R x z u) w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e3991 x w z u))) (e5049 x y w (x*z) u))
theorem e5051 (x y z : X) : (s (x*(y*z)) (y*(L z y x))) = (R x y (L z y x)) :=
  (Eq.symm (Eq.trans (e48 x y (L z y x)) (congrArg (fun j : X => (s j (y*(L z y x)))) (e37 x y z))))
theorem e5052 [Identities X] (x y z u w : X) : (R (K (R x y z) u) w (L x w (K (R x y z) u))) = (s ((K (R x y z) u)*(w*x)) (w*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K (R x y z) u)*(w*x)) (w*j))) (e5050 x w y z u))) (e5051 (K (R x y z) u) w x)))
theorem e5053 [Identities X] (x y z u w : X) : (R (K (R x y z) u) w (L x w (K (R x y z) u))) = (K (R x y z) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5052 x y z u w))) (e15 (K (R x y z) u) (w*x)))
theorem e5054 [Identities X] (x y z u w : X) : (R (K (R x y z) u) w x) = (K (R x y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K (R x y z) u) w j)) (e5050 x w y z u))) (e5053 x y z u w))
theorem e5055 [Identities X] (x y z : X) : (K x (b (((b y z)*x)*(b z (1:X))) x)) = (K (R x z (b z (1:X))) y) :=
  (Eq.trans (Eq.symm (e5047 x z y)) (e5054 x z (b z (1:X)) y z))
theorem e5056 [Identities X] (x y z : X) : (K x (b ((b y z)*(b z (1:X))) (b x x))) = (K (R x z (b z (1:X))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5055 x y z)) (e4981 x (b y z) (b z (1:X)) x)))
theorem e5057 [Identities X] (x y z : X) : (K x (b ((b y z)*(b z (1:X))) (1:X))) = (K (R x z (b z (1:X))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b ((b y z)*(b z (1:X))) j))) (e243 x))) (e5056 x y z))
theorem e5058 [Identities X] (x y z : X) : (R (K x (s y z)) y (b y (1:X))) = (K x (b (z*(b y (1:X))) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e910 z y))) (e3155 x z y y (b y (1:X)))))
theorem e5059 [Identities X] (x y z : X) : (K x (b ((b y z)*(b z (1:X))) (1:X))) = (R (K x y) z (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x j) z (b z (1:X)))) (e165 z y))) (e5058 x z (b y z))))
theorem e5060 [Identities X] (x y z : X) : (R (K x y) z (b z (1:X))) = (K (R x z (b z (1:X))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5057 x y z)) (e5059 x y z)))
theorem e5061 [Identities X] (x y z : X) : (b (R (K x y) z (b z (1:X))) (1:X)) = (K y (R x z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e5060 x y z)))) (e2399 (R x z (b z (1:X))) y))

end AimBound.Cert
