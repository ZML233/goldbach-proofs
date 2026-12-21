import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq017

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:7565. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e10402 [Identities X] (x y z : X) : (T x (K y (b x z))) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7845 x y z))) (e2623 x y z))
theorem e10403 [Identities X] (x y z : X) : (T x (K y (s z x))) = (T x (K z y)) :=
  (Eq.trans (e7846 x y z) (e10402 x y z))
theorem e10404 [Identities X] (x y z : X) : ((T (s x y) z)*(T y (K (s x y) z))) = (x*(K (s x y) z)) :=
  (Eq.trans (e2576 (s x y) z y) (congrArg (fun j : X => (j*(K (s x y) z))) (e17 x y)))
theorem e10405 [Identities X] (x y z : X) : ((T (s x y) z)*(T y (K z (s x y)))) = (x*(K (s x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s x y) z)*j)) (e2623 y (s x y) z))) (e10404 x y z))
theorem e10406 [Identities X] (x y z : X) : ((T (s x y) z)*(T y (K x z))) = (x*(K (s x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s x y) z)*j)) (e10403 y z x))) (e10405 x y z))
theorem e10407 [Identities X] (x y z : X) : ((T (s x (T y x)) z)*(T (T y x) (K x z))) = (x*(K (s (T x y) y) z)) :=
  (Eq.trans (e10406 x (T y x) z) (congrArg (fun j : X => (x*(K j z))) (Eq.symm (e2551 x y))))
theorem e10408 [Identities X] (x y z : X) : (K (s (T x y) y) z) = (K (s x (T y x)) z) :=
  (e2 x (K (s x (T y x)) z) ((T (s x (T y x)) z)*(T (T y x) (K x z))) (K (s (T x y) y) z) (Eq.symm (e10406 x (T y x) z)) (Eq.symm (e10407 x y z)))
theorem e10409 [Identities X] (x y z u : X) : (K (s (T (x*(K y x)) z) z) u) = (K (s (s (y*x) y) (T z (s (y*x) y))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s j z) u)) (e10401 y x z))) (e10408 (s (y*x) y) z u))
theorem e10410 [Identities X] (x y z u : X) : (K (s (T (x*(K y x)) z) z) u) = (K (s (s (y*x) y) (T z (T x y))) u) :=
  (Eq.trans (e10409 x y z u) (congrArg (fun j : X => (K (s (s (y*x) y) j) u)) (e4929 z y x)))
theorem e10411 [Identities X] (x y z u : X) : (K (s (T (x*(K y x)) z) z) u) = (K (s (T x y) (T z (T x y))) u) :=
  (Eq.trans (e10410 x y z u) (e10400 y x (T z (T x y)) u))
theorem e10412 [Identities X] (x y z u : X) : ((K x (K y (T z u)))*(K (x*(T y u)) x)) = (K (x*(T y u)) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (x*(T y u)) x))) (Eq.symm (e7956 x y z u)))) (e9394 z x (T y u)))
theorem e10413 [Identities X] (x y z u w : X) : (x*(K y (T z u))) = w → (w*(K z (T y u))) = x :=
  fun h1 => (e2501 x (T y u) z w (Eq.trans (congrArg (fun j : X => (x*j)) (e2562 y u z)) h1))
theorem e10414 [Identities X] (x y z : X) : ((a (T x (y*z)) z (T x (y*z)))*(K z (T x y))) = (K ((T x (y*z))*z) (T x (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (T x (y*z)) z (T x (y*z)))*j)) (e3365 z x y))) (e8053 (T x (y*z)) z))
theorem e10415 [Identities X] (x y z : X) : (K ((T x (y*z))*z) (T x (y*z))) = ((a x z x)*(K z (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (T x y)))) (e6324 x (y*z) z))) (e10414 x y z)))
theorem e10416 [Identities X] (x y z u : X) : (K ((K x y)*z) (T y u)) = (K z (T y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) (T y u))) (e3587 u x y))) (e5275 (s (u*x) u) (T y u) z))
theorem e10417 [Identities X] (x y z u : X) : (K ((T x y)*z) (T x u)) = (K (x*z) (T x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T x u))) (e5440 y x z))) (e10416 y x ((T x y)*z) u)))
theorem e10418 [Identities X] (x y z : X) : (T x (y*(z*x))) = (T x (y*(x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2796 y z x))) (e2651 x (y*(z*x)) (L z x y))))
theorem e10419 [Identities X] (x y z u : X) : (K x (T y (z*(y*u)))) = (K x (T y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10418 y z u))) (e3892 x y z u))
theorem e10420 [Identities X] (x y z : X) : (K (x*y) (T x (z*y))) = (K (x*y) (T x z)) :=
  (Eq.trans (Eq.symm (e10419 (x*y) x z y)) (e3365 (x*y) x z))
theorem e10421 [Identities X] (x y z u : X) : (K ((T x y)*z) (T x (u*z))) = (K (x*z) (T x u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10417 x y z (u*z)))) (e10420 x z u))
theorem e10422 [Identities X] (x y z : X) : ((a x y x)*(K y (T x z))) = (K (x*y) (T x z)) :=
  (Eq.trans (Eq.symm (e10415 x z y)) (e10421 x (z*y) y z))
theorem e10423 [Identities X] (x y z : X) : ((K (x*y) (T x z))*(K x (T y z))) = (a x y x) :=
  (e10413 (a x y x) y x z (K (x*y) (T x z)) (e10422 x y z))
theorem e10424 [Identities X] (x y z u : X) : ((K (x*(T y z)) (T x u))*(K x (T (T y u) z))) = (a x (T y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*(T y z)) (T x u))*(K x j))) (e63 y z u))) (e10423 x (T y z) u))
theorem e10425 [Identities X] (x y z u w : X) : (a x (T y z) x) = (u*(K x (T (T y w) z))) → (K (x*(T y z)) (T x w)) = u :=
  fun h1 => (e18 (K (x*(T y z)) (T x w)) (K x (T (T y w) z)) u (Eq.trans (e10424 x y z w) h1))
theorem e10426 [Identities X] (x y z u w : X) : (K ((T x y)*z) (T (T x u) w)) = (b (T (T x u) w) (T ((T x u)*(K (x*z) (T x u))) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (T x u) w) (T ((T x u)*j) w))) (e10417 x y z u))) (e7182 (T x u) w ((T x y)*z))))
theorem e10427 [Identities X] (x y z u w : X) : (K ((T x y)*z) (T (T x u) w)) = (K (x*z) (T (T x u) w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10426 x y z u w))) (e7182 (T x u) w (x*z)))
theorem e10428 [Identities X] (x y z u w : X) : (K ((b (b x y) y)*z) (T (T x u) w)) = (K (x*z) (T (T x u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) (T (T x u) w))) (e145 x y))) (e10427 x (b x y) z u w))
theorem e10429 [Identities X] (x y z : X) : (b (b (T x y) z) z) = (T (b (b x z) z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e3848 z x y))) (e97 z (T (b (b x z) z) y)))
theorem e10430 [Identities X] (x y z u : X) : (K x (T (b (b y z) z) u)) = (K x (T (T y u) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10429 y u z))) (e2839 x (T y u) z))
theorem e10431 [Identities X] (x y z u : X) : (K x (T (b (b y z) z) u)) = (K x (T (T y z) u)) :=
  (Eq.trans (e10430 x y z u) (congrArg (fun j : X => (K x j)) (e63 y u z)))
theorem e10432 [Identities X] (x y z u : X) : ((K ((b (b x y) y)*z) (T (T x y) u))*(K (b (b x y) y) (T z u))) = (a (b (b x y) y) z (b (b x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (b x y) y) (T z u)))) (e10431 ((b (b x y) y)*z) x y u))) (e10423 (b (b x y) y) z u))
theorem e10433 [Identities X] (x y z u : X) : (a (b (b x y) y) z (b (b x y) y)) = ((K (x*z) (T (T x y) u))*(K (b (b x y) y) (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (b x y) y) (T z u)))) (e10428 x y z y u))) (e10432 x y z u)))
theorem e10434 [Identities X] (x y z u : X) : (a (b (b x y) y) z (b (b x y) y)) = ((K (x*z) (T (T x y) u))*(K x (T (T z u) y))) :=
  (Eq.trans (e10433 x y z u) (congrArg (fun j : X => ((K (x*z) (T (T x y) u))*j)) (e6497 x y (T z u))))
theorem e10435 [Identities X] (x y z : X) : (R x y (T x z)) = (R x y x) :=
  (Eq.trans (Eq.symm (e4266 x y x z)) (e5656 x y x (y*x) z))
theorem e10436 [Identities X] (x y z : X) : (R x y (b (b x z) z)) = (R x y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e145 x z))) (e10435 x y (b x z)))
theorem e10437 [Identities X] (x y z u : X) : (L (a x y x) z x) = (b (u*x) (u*(R x y x))) :=
  (Eq.symm (Eq.trans (e8886 u x y) (Eq.symm (e6115 x y z))))
theorem e10438 [Identities X] (x y z u : X) : (L (a (b x y) z (b x y)) u (b x y)) = (b y (x*(R (b x y) z (b x y)))) :=
  (Eq.trans (e10437 (b x y) z u x) (congrArg (fun j : X => (b j (x*(R (b x y) z (b x y))))) (e3 x y)))
theorem e10439 [Identities X] (x y z u : X) : (L (a (b (b x y) y) z (b (b x y) y)) u (b (b x y) y)) = (b y ((R x z (b (b x y) y))*(b x y))) :=
  (Eq.trans (e10438 (b x y) y z u) (congrArg (fun j : X => (b y j)) (e1367 x y z (b (b x y) y))))
theorem e10440 [Identities X] (x y z u : X) : (L (a (b (b x y) y) z (b (b x y) y)) u (b (b x y) y)) = (b y ((R x z x)*(b x y))) :=
  (Eq.trans (e10439 x y z u) (congrArg (fun j : X => (b y (j*(b x y)))) (e10436 x z y)))
theorem e10441 [Identities X] (x y z u : X) : (L (a (b (b x y) y) z (b (b x y) y)) u (b (b x y) y)) = (b y (y*(a x z x))) :=
  (Eq.trans (e10440 x y z u) (congrArg (fun j : X => (b y j)) (e6106 x z y)))
theorem e10442 [Identities X] (x y z u : X) : (L (a (b (b x y) y) z (b (b x y) y)) u (b (b x y) y)) = (a x z x) :=
  (Eq.trans (Eq.symm (Eq.symm (e10441 x y z u))) (e9 y (a x z x)))
theorem e10443 [Identities X] (x y z : X) : (a (b (b x y) y) z (b (b x y) y)) = (a x z x) :=
  (Eq.symm (Eq.trans (Eq.symm (e10442 x y z (1:X))) (e2343 (a (b (b x y) y) z (b (b x y) y)) (b (b x y) y))))
theorem e10444 [Identities X] (x y z u : X) : ((K (x*y) (T (T x z) u))*(K x (T (T y u) z))) = (a x y x) :=
  (Eq.trans (Eq.symm (e10434 x z y u)) (e10443 x z y))
theorem e10445 [Identities X] (x y z u : X) : ((K (x*y) (T (T x z) u))*(K x (T (T y z) u))) = (a x y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) j)*(K x (T (T y z) u)))) (e63 x u z))) (e10444 x y u z))
theorem e10446 [Identities X] (x y z u w : X) : (a x (T y z) x) = ((K (x*y) (T (T x u) w))*(K x (T (T y u) w))) :=
  (Eq.symm (Eq.trans (e10445 x y u w) (Eq.symm (e8920 x y z))))
theorem e10447 [Identities X] (x y z u : X) : (K (x*(T y z)) (T x u)) = (K (x*y) (T (T x u) z)) :=
  (e10425 x y z (K (x*y) (T (T x u) z)) u (e10446 x y z u z))
theorem e10448 [Identities X] (x y z u : X) : (K (x*(T y z)) (T x u)) = (T (K (x*y) (T x u)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e10447 x y z u))) (e2558 (x*y) (T x u) z))
theorem e10449 [Identities X] (x y z u : X) : (T ((K (x*y) x)*(K x (K y z))) u) = (K (x*(T y u)) (T x z)) :=
  (Eq.symm (Eq.trans (e10448 x y u z) (congrArg (fun j : X => (T j u)) (Eq.symm (e9540 x y z)))))
theorem e10450 [Identities X] (x y z u : X) : (T ((K (x*y) y)*(K y (K x z))) u) = (K (y*(T x u)) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*(K y (K x z))) u)) (Eq.symm (e5463 x y)))) (e10449 y x z u))
theorem e10451 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (T (K x (K y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2558 y z u)))) (e2558 x (K y z) u))
theorem e10452 [Identities X] (x y z u w : X) : (L x (K y z) (K u (K z w))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (K y z) j)) (e2620 z u w))) (e6283 x y z (K u w)))
theorem e10453 [Identities X] (x y z u w : X) : (((K x (K y z))*(K u y))*w) = ((K x (K y z))*((K u y)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (K y z))*(K u y))*j)) (e10452 w u y x z))) (e37 (K x (K y z)) (K u y) w))
theorem e10454 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (T (K u (K z w)) ((K y z)*x))) (((K u (K z w))*(K y z))*x)) = ((T (K y z) x)*(T (K u (K z w)) ((K y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (T (K y z) x) (T (K u (K z w)) ((K y z)*x))) j)) (Eq.symm (e10453 u z w y x)))) (e6154 x (K y z) (K u (K z w))))
theorem e10455 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (T (K z (K u w)) ((K y z)*x))) (((K u (K z w))*(K y z))*x)) = ((T (K y z) x)*(T (K u (K z w)) ((K y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (T (K y z) x) (T j ((K y z)*x))) (((K u (K z w))*(K y z))*x))) (e2620 u z w))) (e10454 x y z u w))
theorem e10456 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (T (K z (K u w)) x)) (((K u (K z w))*(K y z))*x)) = ((T (K y z) x)*(T (K u (K z w)) ((K y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (T (K y z) x) j) (((K u (K z w))*(K y z))*x))) (e3944 z (K u w) y x))) (e10455 x y z u w))
theorem e10457 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (K z (K u (T w x)))) (((K u (K z w))*(K y z))*x)) = ((T (K y z) x)*(T (K u (K z w)) ((K y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (T (K y z) x) j) (((K u (K z w))*(K y z))*x))) (Eq.symm (e10451 z u w x)))) (e10456 x y z u w))
theorem e10458 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (K z (K u (T w x)))) (((K z (K u w))*(K y z))*x)) = ((T (K y z) x)*(T (K u (K z w)) ((K y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (T (K y z) x) (K z (K u (T w x)))) ((j*(K y z))*x))) (e2620 u z w))) (e10457 x y z u w))
theorem e10459 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (K z (K u (T w x)))) ((K y z)*((K z (K u w))*x))) = ((T (K y z) x)*(T (K u (K z w)) ((K y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (T (K y z) x) (K z (K u (T w x)))) j)) (e6138 z (K u w) y x))) (e10458 x y z u w))
theorem e10460 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (K z (K u (T w x)))) ((K y z)*((K z (K u w))*x))) = ((T (K y z) x)*(T (K z (K u w)) ((K y z)*x))) :=
  (Eq.trans (e10459 x y z u w) (congrArg (fun j : X => ((T (K y z) x)*(T j ((K y z)*x)))) (e2620 u z w)))
theorem e10461 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (K z (K u (T w x)))) ((K y z)*((K z (K u w))*x))) = ((T (K y z) x)*(T (K z (K u w)) x)) :=
  (Eq.trans (e10460 x y z u w) (congrArg (fun j : X => ((T (K y z) x)*j)) (e3944 z (K u w) y x)))
theorem e10462 [Identities X] (x y z u w : X) : (b (R x (T (K y z) x) (K z (K u (T w x)))) ((K y z)*((K z (K u w))*x))) = ((T (K y z) x)*(K z (K u (T w x)))) :=
  (Eq.trans (e10461 x y z u w) (congrArg (fun j : X => ((T (K y z) x)*j)) (Eq.symm (e10451 z u w x))))
theorem e10463 [Identities X] (x y z u w : X) : (b x ((K y z)*((K z (K u w))*x))) = ((T (K y z) x)*(K z (K u (T w x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K y z)*((K z (K u w))*x)))) (e6151 x y z x (K u (T w x))))) (e10462 x y z u w))
theorem e10464 [Identities X] (x y z u : X) : (b x ((K y z)*((K z u)*x))) = (T ((K y z)*(K z u)) x) :=
  (Eq.symm (Eq.trans (e13 ((K y z)*(K z u)) x) (congrArg (fun j : X => (b x j)) (e6137 y z u x))))
theorem e10465 [Identities X] (x y z u w : X) : ((T (K x y) z)*(K y (K u (T w z)))) = (T ((K x y)*(K y (K u w))) z) :=
  (Eq.trans (Eq.symm (e10463 z x y u w)) (e10464 z x y (K u w)))
theorem e10466 [Identities X] (x y z u : X) : ((T (K x y) z)*(K y u)) = ((K y u)*(T (K x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y u)*(T j z))) (e1299 x y u))) (e99 (K y u) (K x y) z)))
theorem e10467 [Identities X] (x y z u w : X) : ((K x (K y (T z u)))*(T (K w x) u)) = (T ((K w x)*(K x (K y z))) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e10465 w x u y z)) (e10466 w x u (K y (T z u)))))
theorem e10468 [Identities X] (x y z u w : X) : ((K x (K y (T z u)))*(K w (T x u))) = (T ((K w x)*(K x (K y z))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (T z u)))*j)) (Eq.symm (e2558 w x u)))) (e10467 x y z u w))
theorem e10469 [Identities X] (x y z u : X) : ((K x (K y (T z u)))*(K (y*x) (T x u))) = (K (x*(T y u)) (T x z)) :=
  (Eq.trans (e10468 x y z u (y*x)) (e10450 y x z u))
theorem e10470 [Identities X] (x y z : X) : (K (x*(T y z)) x) = (K (y*x) (T x z)) :=
  (Eq.symm (e2 (K x (K y (T (1:X) z))) (K (x*(T y z)) x) (K (x*(T y z)) (T x (1:X))) (K (y*x) (T x z)) (e10412 x y (1:X) z) (e10469 x y (1:X) z)))
theorem e10471 [Identities X] (x y z : X) : (s (1:X) (b x (K (y*x) (T x z)))) = (T x (x*(T y z))) :=
  (Eq.symm (Eq.trans (e2950 x (x*(T y z))) (congrArg (fun j : X => (s (1:X) (b x j))) (e10470 x y z))))
theorem e10472 [Identities X] (x y z : X) : (s (1:X) (b x (K y (T x z)))) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (e2950 x (T y z)) (congrArg (fun j : X => (s (1:X) (b x j))) (e2562 y z x))))
theorem e10473 [Identities X] (x y z : X) : (T x (T (y*x) z)) = (T x (x*(T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10471 x y z)) (e10472 x (y*x) z)))
theorem e10474 [Identities X] (x y z : X) : (T x (T (x*y) z)) = (T x (x*(T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10473 x y z)) (e8195 x y z)))
theorem e10475 [Identities X] (x y z : X) : (T x (x*(T (s y x) z))) = (T x (x*(T (b x y) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e100 y x z))) (e2674 x (T (s y x) z))))
theorem e10476 [Identities X] (x y z : X) : (T x (x*(T (b (T x y) y) z))) = (T x (x*(T (s (T y x) x) z))) :=
  (Eq.symm (Eq.trans (e10475 x (T y x) z) (congrArg (fun j : X => (T x (x*(T j z)))) (Eq.symm (e3836 x y)))))
theorem e10477 [Identities X] (x y z : X) : (T x (T (x*(T (s y x) z)) x)) = (T x (x*(T (b (T x y) y) z))) :=
  (Eq.symm (Eq.trans (e10476 x y z) (congrArg (fun j : X => (T x j)) (Eq.symm (e1834 x y z)))))
theorem e10478 [Identities X] (x y z : X) : (T x (x*(T (b (T x y) y) z))) = (T x (x*(T (s y x) z))) :=
  (Eq.trans (Eq.symm (e10477 x y z)) (e1744 x (x*(T (s y x) z))))
theorem e10479 [Identities X] (x y z : X) : (T x (x*(T (b (T x y) y) z))) = (T x (x*(T (b x y) z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10478 x y z))) (e10475 x y z))
theorem e10480 [Identities X] (x y : X) : (T (s x (T y x)) y) = (b (T y x) x) :=
  (Eq.trans (Eq.symm (e4928 (s x (T y x)) y x)) (e3813 x (T y x)))
theorem e10481 [Identities X] (x y z : X) : ((T (s x (T y x)) z)*y) = (y*(T (b (T y x) x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(T j z))) (e10480 x y))) (e99 y (s x (T y x)) z)))
theorem e10482 [Identities X] (x y z : X) : ((T (s x (T y x)) z)*(T y (y*(T (b (T y x) x) z)))) = ((L y (T (s x (T y x)) z) y)*(T (s x (T y x)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s x (T y x)) z)*(T y j))) (e10481 x y z))) (e2304 (T (s x (T y x)) z) y))
theorem e10483 [Identities X] (x y z : X) : ((L x (T (s y (T x y)) z) x)*(T (s y (T x y)) z)) = ((T (s y (T x y)) z)*(T x (x*(T (b x y) z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s y (T x y)) z)*j)) (e10479 x y z))) (e10482 y x z)))
theorem e10484 [Identities X] (x y : X) : (b (T x (b x y)) (s y x)) = (b x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (b x y)) (s j x))) (e3 x y))) (e3811 x (b x y)))
theorem e10485 [Identities X] (x y z : X) : (x*(x*(T (b (T x (b x (y*x))) (s (y*x) x)) z))) = ((x*(T (b x y) z))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(x*(T j z)))) (Eq.symm (e10484 x (y*x))))) (e361 x x y z))
theorem e10486 [Identities X] (x y z : X) : (x*(x*(T (b (T x (T y x)) (s (y*x) x)) z))) = ((x*(T (b x y) z))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(x*(T (b (T x j) (s (y*x) x)) z)))) (Eq.symm (e13 y x)))) (e10485 x y z))
theorem e10487 [Identities X] (x y z : X) : (x*(x*(T (b (T x y) (s (y*x) x)) z))) = ((x*(T (b x y) z))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(x*(T (b j (s (y*x) x)) z)))) (e1744 x y))) (e10486 x y z))
theorem e10488 [Identities X] (x y z : X) : (x*(x*(T (b (T x y) y) z))) = ((x*(T (b x y) z))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(x*(T (b (T x y) j) z)))) (e15 y x))) (e10487 x y z))
theorem e10489 [Identities X] (x y z : X) : ((L x (T (s y (T x y)) z) x)*(T (s y (T x y)) z)) = (s (x*(x*(T (b (T x y) y) z))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e10481 y x z))) (e2297 x (T (s y (T x y)) z))))
theorem e10490 [Identities X] (x y z : X) : ((L x (T (s y (T x y)) z) x)*(T (s y (T x y)) z)) = (s ((x*(T (b x y) z))*x) x) :=
  (Eq.trans (e10489 x y z) (congrArg (fun j : X => (s j x)) (e10488 x y z)))
theorem e10491 [Identities X] (x y z : X) : ((L x (T (s y (T x y)) z) x)*(T (s y (T x y)) z)) = (x*(T (b x y) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10490 x y z))) (e15 (x*(T (b x y) z)) x))
theorem e10492 [Identities X] (x y z : X) : ((T (s x (T y x)) z)*(T y (y*(T (b y x) z)))) = (y*(T (b y x) z)) :=
  (Eq.trans (Eq.symm (e10483 y x z)) (e10491 y x z))
theorem e10493 [Identities X] (x y z : X) : ((T (s x (T y x)) z)*(T y (T (y*(b y x)) z))) = (y*(T (b y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s x (T y x)) z)*j)) (Eq.symm (e10474 y (b y x) z)))) (e10492 x y z))
theorem e10494 [Identities X] (x y z : X) : ((T (s x (T y x)) z)*(T y (T x z))) = (y*(T (b y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s x (T y x)) z)*(T y (T j z)))) (e3 y x))) (e10493 x y z))
theorem e10495 [Identities X] (x y z : X) : ((T (s x (T y x)) z)*(T y (T x z))) = (x*(K (s (T x y) y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s x (T y x)) z)*j)) (e2581 y x z))) (e10407 x y z))
theorem e10496 [Identities X] (x y z : X) : (x*(K (s (T x y) y) z)) = (y*(T (b y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10494 x y z)) (e10495 x y z)))
theorem e10497 [Identities X] (x y z : X) : (K (s (T x y) y) z) = (K (b y x) z) :=
  (e2 x (K (b y x) z) (y*(T (b y x) z)) (K (s (T x y) y) z) (Eq.symm (e2516 y x z)) (e10496 x y z))
theorem e10498 [Identities X] (x y z u : X) : (K (s (T x y) (T z (T x y))) u) = (K (b z (x*(K y x))) u) :=
  (Eq.trans (Eq.symm (e10411 x y z u)) (e10497 (x*(K y x)) z u))
theorem e10499 [Identities X] (x y z : X) : (K (s x (T y x)) z) = (K (b y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2551 x y))) (e10497 x y z))
theorem e10500 [Identities X] (x y z u : X) : (K (b x (y*(K z y))) u) = (K (b x (T y z)) u) :=
  (Eq.trans (Eq.symm (e10498 y z x u)) (e10499 (T y z) x u))
theorem e10501 [Identities X] (x y z u : X) : (K (b x (T (T y z) z)) u) = (K (b x y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) u)) (e2800 y z))) (e10500 x (T y z) z u)))
theorem e10502 [Identities X] (x y z u : X) : (K x (b y (T (T z u) u))) = (s (1:X) (K (b y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e10501 y z u x))) (e2533 (b y (T (T z u) u)) x)))
theorem e10503 [Identities X] (x y z u : X) : (K x (b y (T (T z u) u))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10502 x y z u))) (e2533 (b y z) x))
theorem e10504 [Identities X] (x y z u : X) : (K x (b y (T (z*(s u (T z u))) z))) = (K x (b y (z*(s u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (T j z)))) (e3857 z u))) (e10503 x y (z*(s u z)) z))
theorem e10505 [Identities X] (x y z : X) : (x*(b y (R y z y))) = ((a y z y)*x) :=
  (Eq.symm (Eq.trans (e5398 y z x) (congrArg (fun j : X => (x*j)) (Eq.symm (e5334 y z)))))
theorem e10506 [Identities X] (x y z : X) : (s x (b y (R y z y))) = (b (b y (R y z y)) x) :=
  (Eq.symm (e7274 x (b y (R y z y)) (s x (b y (R y z y))) (e7319 ((s x (b y (R y z y)))*(K (b y (R y z y)) (b (b y (R y z y)) (1:X)))) y z)))
theorem e10507 [Identities X] (x y z u : X) : (K (L x y z) (T u x)) = (K (L x y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e3575 x y z))) (e2562 (L x y z) x u)))
theorem e10508 [Identities X] (x y z u : X) : (K (L (b x (1:X)) y z) (b (b (u*x) u) u)) = (K (L (b x (1:X)) y z) (u*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L (b x (1:X)) y z) j)) (e5639 u x))) (e10507 (b x (1:X)) y z (u*x)))
theorem e10509 [Identities X] (x y z : X) : (K (L (b x (1:X)) x y) z) = (K (b x (1:X)) z) :=
  (Eq.trans (Eq.symm (e3699 x (1:X) z y)) (e2343 (K (b x (1:X)) z) y))
theorem e10510 [Identities X] (x y z : X) : (K (L (b x (1:X)) x y) (b (b (z*x) z) z)) = (K (b x (1:X)) (z*x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10508 x x y z))) (e10509 x y (z*x)))
theorem e10511 [Identities X] (x y z : X) : (K (L (b x (1:X)) x y) (b (L (b x (1:X)) x z) z)) = (K (b x (1:X)) (z*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L (b x (1:X)) x y) (b j z))) (Eq.symm (e38 x z)))) (e10510 x y z))
theorem e10512 [Identities X] (x y z u : X) : (K x ((K (b y z) y)*u)) = (b x (T x ((K z y)*u))) :=
  (Eq.trans (e2348 x ((K (b y z) y)*u)) (congrArg (fun j : X => (b x j)) (e10323 x y z u)))
theorem e10513 [Identities X] (x y z u : X) : (K x ((K (b y z) y)*u)) = (K x ((K z y)*u)) :=
  (Eq.symm (Eq.trans (e2348 x ((K z y)*u)) (Eq.symm (e10512 x y z u))))
theorem e10514 [Identities X] (x y z u : X) : (K x ((K y (b y z))*u)) = (K x ((K z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10513 x y z u)) (e10376 x (b y z) y u)))
theorem e10515 [Identities X] (x y z u : X) : (K x ((K y z)*(T u (K z (b z y))))) = (K x (u*(K z (b z y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e23 (K z (b z y)) u))) (e10514 x z y (T u (K z (b z y))))))
theorem e10516 [Identities X] (x y z u : X) : (K x ((K y z)*(T u (K z y)))) = (K x (u*(K z (b z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K y z)*j))) (e6421 u z y))) (e10515 x y z u))
theorem e10517 [Identities X] (x y z u : X) : (K x (y*(K z (b z u)))) = (K x (y*(K u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10351 u z y))) (e10516 x u z y)))
theorem e10518 [Identities X] (x y z u : X) : (K x (y*(K z (L (b u (1:X)) u z)))) = (K x (y*(K (b u (1:X)) (z*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e10511 u z z))) (e10517 x y (L (b u (1:X)) u z) z)))
theorem e10519 [Identities X] (x y z u : X) : (K x (y*(K z (L (b u (1:X)) u z)))) = (K x (y*(K u (z*u)))) :=
  (Eq.trans (e10518 x y z u) (e10368 x y u (z*u)))
theorem e10520 [Identities X] (x y z u : X) : (K x (y*(K z (L (b u (1:X)) u z)))) = (K x (y*(K u (u*z)))) :=
  (Eq.trans (e10519 x y z u) (congrArg (fun j : X => (K x (y*j))) (e3050 u z)))
theorem e10521 [Identities X] (x y z u w v5 : X) : (K x (y*(K z (b (b (L (b u (1:X)) w v5) (1:X)) (1:X))))) = (K x (y*(L (K u z) w v5))) :=
  (Eq.trans (e10379 x y z (b (L (b u (1:X)) w v5) (1:X))) (congrArg (fun j : X => (K x (y*j))) (e2384 u w v5 z)))
theorem e10522 [Identities X] (x y z u w v5 : X) : (K x (y*(K z (L (b u (1:X)) w v5)))) = (K x (y*(L (K u z) w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2432 z (L (b u (1:X)) w v5)))) (e10521 x y z u w v5))
theorem e10523 [Identities X] (x y z u : X) : (K x (y*(L (K z u) z u))) = (K x (y*(K z (z*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10520 x y u z)) (e10522 x y u z z u)))
theorem e10524 [Identities X] (x y z u : X) : (K x (y*(K z (z*u)))) = (K x (y*(K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2440 z u u))) (e10523 x y z u)))
theorem e10525 [Identities X] (x y z u : X) : (K x ((y*(K (z*u) z))*(K z u))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2474 y (z*u) z))) (e10524 x (y*(K (z*u) z)) z u)))
theorem e10526 [Identities X] (x y z u : X) : (K x (y*((K (z*u) z)*(K z u)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2665 y (z*u) z u))) (e10525 x y z u))
theorem e10527 [Identities X] (x y z u : X) : (K x (y*(b z (R z u z)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e5329 z u))) (e10526 x y z u))
theorem e10528 [Identities X] (x y z u : X) : (K x (s y (b z (R z u z)))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e17 y (b z (R z u z))))) (e10527 x (s y (b z (R z u z))) z u)))
theorem e10529 [Identities X] (x y z u : X) : (K x (b (b y (R y z y)) u)) = (K x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10506 u y z))) (e10528 x u y z))
theorem e10530 [Identities X] (x y z u w : X) : (L (K x (b y z)) (b y z) y) = (K x (b (y*(b u (R u w u))) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y z) y)) (e10529 x u w (b y z)))) (e2873 x (b u (R u w u)) y z))
theorem e10531 [Identities X] (x y z u w : X) : (K x (b (y*(b z (R z u z))) w)) = (K x (b y w)) :=
  (Eq.trans (Eq.symm (e10530 x y w z u)) (e2377 x (b y w) y))
theorem e10532 [Identities X] (x y z u w : X) : (K x (b ((a y z y)*u) w)) = (K x (b u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e10505 u y z))) (e10531 x u y z w))
theorem e10533 [Identities X] (x y z u w : X) : (L (K x (b y z)) z (a u w u)) = (K x (b y ((a u w u)*z))) :=
  (Eq.trans (e2487 x y z (a u w u)) (e10532 x u w y ((a u w u)*z)))
theorem e10534 [Identities X] (x y z u w : X) : (K x (b y ((a z u z)*w))) = (K x (b y w)) :=
  (Eq.trans (Eq.symm (e10533 x y w z u)) (e7302 (K x (b y w)) w z u))
theorem e10535 [Identities X] (x y z u w : X) : (K x (b y (z*(R u w u)))) = (K x (b y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e9328 u w z))) (e10534 x y u w (z*u)))
theorem e10536 [Identities X] (x y z u : X) : (K x (b y (T (z*u) z))) = (K x (b y (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e2315 u z))) (e10535 x y u z u))
theorem e10537 [Identities X] (x y z u : X) : (K x (b y ((s z (T u z))*u))) = (K x (b y (u*(s z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10504 x y u z)) (e10536 x y u (s z (T u z)))))
theorem e10538 [Identities X] (x y z u : X) : (K x (b y (z*(s u z)))) = (K x (b y (T u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e2550 u z))) (e10537 x y u z)))
theorem e10539 [Identities X] (x y z : X) : ((K (b x (K x y)) z)*y) = (y*(K (b x (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e3631 x y z))) (e23 y (K (b x (K x y)) z))))
theorem e10540 [Identities X] (x y z u w : X) : (L (K x ((K y z)*(b u w))) (b u w) u) = (K x (b (u*(K z y)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x j) (b u w) u)) (e2524 z y (b u w)))) (e2873 x (K z y) u w))
theorem e10541 [Identities X] (x y z u w : X) : (L (K x ((K y (b z (1:X)))*(b u w))) (b u w) u) = (K x (b ((K (b z (K z u)) y)*u) w)) :=
  (Eq.trans (e10540 x y (b z (1:X)) u w) (congrArg (fun j : X => (K x (b j w))) (Eq.symm (e10539 z u y))))
theorem e10542 [Identities X] (x y z u w : X) : (L (K x ((K y z)*(b u w))) (b u w) u) = (K x (b ((K (b y (K y u)) z)*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b u w) u)) (e10377 x z y (b u w)))) (e10541 x z y u w))
theorem e10543 [Identities X] (x y z u w : X) : (K x (b ((K (b y (K y z)) u)*z) w)) = (K x (b (z*(K u y)) w)) :=
  (Eq.trans (Eq.symm (e10542 x y u z w)) (e10540 x y u z w))
theorem e10544 [Identities X] (x y z u w : X) : (K x (b (y*(K (b z (1:X)) u)) w)) = (K x (b (y*(K u z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e10539 z y u))) (e10543 x z y u w))
theorem e10545 [Identities X] (x y z u w : X) : (K x (b (y*(K (b (b z (1:X)) (1:X)) (b (b z (1:X)) u))) w)) = (K x (b (y*(K (z*u) (b z (1:X)))) w)) :=
  (Eq.trans (e10544 x y (b z (1:X)) (b (b z (1:X)) u) w) (congrArg (fun j : X => (K x (b (y*j) w))) (e3294 z u)))
theorem e10546 [Identities X] (x y z u w : X) : (K x (b (y*(K (z*u) (b z (1:X)))) w)) = (K x (b (y*(K z (b (b z (1:X)) u))) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) w))) (e1141 z (b (b z (1:X)) u)))) (e10545 x y z u w)))
theorem e10547 [Identities X] (x y z u w : X) : (L (K x ((K (b y (1:X)) z)*(b u w))) (b u w) u) = (K x (b ((K z (b y (K y u)))*u) w)) :=
  (Eq.trans (e10540 x (b y (1:X)) z u w) (congrArg (fun j : X => (K x (b j w))) (Eq.symm (e2606 z y u))))
theorem e10548 [Identities X] (x y z u w : X) : (L (K x ((K y z)*(b u w))) (b u w) u) = (K x (b ((K z (b y (K y u)))*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b u w) u)) (e10361 x y z (b u w)))) (e10547 x y z u w))
theorem e10549 [Identities X] (x y z u w : X) : (K x (b ((K y (b z (K z u)))*u) w)) = (K x (b (u*(K y z)) w)) :=
  (Eq.trans (Eq.symm (e10548 x z y u w)) (e10540 x z y u w))
theorem e10550 [Identities X] (x y z u w : X) : (K x (b (y*(K z (b u (1:X)))) w)) = (K x (b (y*(K z u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e2606 z u y))) (e10549 x z u y w))
theorem e10551 [Identities X] (x y z u w : X) : (K x (b (y*(K z (b (b z (1:X)) u))) w)) = (K x (b (y*(K (z*u) z)) w)) :=
  (Eq.trans (Eq.symm (e10546 x y z u w)) (e10550 x y (z*u) z w))
theorem e10552 [Identities X] (x y : X) : (K x (b x (b (b x (1:X)) y))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3 (b x (1:X)) y))) (e4323 x (b (b x (1:X)) y))))
theorem e10553 [Identities X] (x y z u : X) : (K x ((K (b (b y (1:X)) z) y)*u)) = (K x ((K y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e10552 y z))) (e10514 x y (b (b y (1:X)) z) u)))
theorem e10554 [Identities X] (x y z u w : X) : (L (K x ((K y z)*(b u w))) (b u w) u) = (K x (b (u*(K y (b (b y (1:X)) z))) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b u w) u)) (e10553 x y z (b u w)))) (e10540 x (b (b y (1:X)) z) y u w))
theorem e10555 [Identities X] (x y z u w : X) : (K x (b (y*(K z (b (b z (1:X)) u))) w)) = (K x (b (y*(K u z)) w)) :=
  (Eq.trans (Eq.symm (e10554 x z u y w)) (e10540 x z u y w))
theorem e10556 [Identities X] (x y z u w : X) : (K x (b (y*(K (z*u) z)) w)) = (K x (b (y*(K u z)) w)) :=
  (Eq.trans (Eq.symm (e10551 x y z u w)) (e10555 x y z u w))
theorem e10557 [Identities X] (x y z u w : X) : (K x (b (y*(K (z*u) u)) w)) = (K x (b (y*(K z u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) w))) (Eq.symm (e5463 z u)))) (e10556 x y u z w))
theorem e10558 [Identities X] (x y z : X) : ((K x (b y z))*(T x z)) = (T (T x z) (s z y)) :=
  (Eq.symm (Eq.trans (e2563 (T x z) (s z y)) (congrArg (fun j : X => (j*(T x z))) (e4755 x z y))))
theorem e10559 [Identities X] (x y z : X) : ((K (s (T x (b y x)) y) (b z x))*(s x y)) = (T (T (s (T x (b y x)) y) x) (s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (s (T x (b y x)) y) (b z x))*j)) (e10175 x y))) (e10558 (s (T x (b y x)) y) z x))
theorem e10560 [Identities X] (x y z : X) : (T (T (s (T x (b y x)) y) x) (s x z)) = ((K (b y x) (b z x))*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s x y))) (e10148 x y (b z x)))) (e10559 x y z)))
theorem e10561 [Identities X] (x y z : X) : ((K (b x y) z)*(s y x)) = (T (s y x) (T z x)) :=
  (Eq.symm (Eq.trans (e2563 (s y x) (T z x)) (congrArg (fun j : X => (j*(s y x))) (e2937 y x z))))
theorem e10562 [Identities X] (x y z : X) : (T (T (s (T x (b y x)) y) x) (s x z)) = (T (s x y) (T (b z x) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10560 x y z))) (e10561 y x (b z x)))
theorem e10563 [Identities X] (x y z : X) : (T (s x y) (T (b z x) y)) = (T (s x y) (s x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s x z))) (e10175 x y))) (e10562 x y z)))
theorem e10564 [Identities X] (x y z : X) : (K (b x y) (b (x*z) y)) = (K (b x y) (b z (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2440 (b x y) (b z (b x y)) x)) (e2873 (b x y) z x y)))
theorem e10565 [Identities X] (x y z : X) : ((K (b x y) (b z (b x y)))*(s y x)) = (T (s y x) (T (b (x*z) y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (e10564 x y z))) (e10561 x y (b (x*z) y)))
theorem e10566 [Identities X] (x y z : X) : (T (s x y) (T (b (y*z) x) y)) = (T (s x y) (T (b z (b y x)) y)) :=
  (Eq.trans (Eq.symm (e10565 y x z)) (e10561 y x (b z (b y x))))
theorem e10567 [Identities X] (x y z : X) : (T (s x y) (T (b z (b y x)) y)) = (T (s x y) (s x (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10563 x y (y*z))) (e10566 x y z)))
theorem e10568 [Identities X] (x y z u w : X) : (K x ((K (b y z) u)*w)) = (K x ((K u (b z y))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*w))) (e2484 u y z))) (e10377 x u (b y z) w)))
theorem e10569 [Identities X] (x y z u : X) : (K x ((K y (b z y))*u)) = (K x ((K z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10513 x y z u)) (e10568 x y z y u)))
theorem e10570 [Identities X] (x y z u : X) : (K x (T (s y z) (T (b u (b z y)) z))) = (K x ((K u (b z y))*(s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10561 z y (b u (b z y))))) (e10569 x (b z y) u (s y z)))
theorem e10571 [Identities X] (x y z u : X) : (K x ((K y (b z u))*(s u z))) = (K x (T (s u z) (T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10561 z u y))) (e10376 x (b z u) y (s u z))))
theorem e10572 [Identities X] (x y z u : X) : (K x (T (s y z) (T (b u (b z y)) z))) = (K x (T (s y z) (T u z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10570 x y z u))) (e10571 x u z y))
theorem e10573 [Identities X] (x y z u : X) : (K x (T (s y z) (s y (z*u)))) = (K x (T (s y z) (T u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10567 y z u))) (e10572 x y z u))
theorem e10574 [Identities X] (x y : X) : (b x (T x (b y (1:X)))) = (K x (s (1:X) y)) :=
  (Eq.symm (Eq.trans (e2348 x (s (1:X) y)) (congrArg (fun j : X => (b x j)) (e3199 x y))))
theorem e10575 [Identities X] (x y : X) : (K x (s (s x y) x)) = (K x (s (1:X) y)) :=
  (Eq.trans (e1624 x y) (e10574 x y))
theorem e10576 [Identities X] (x y : X) : (K (x*y) (s x (x*y))) = (K (x*y) (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) (s j (x*y)))) (e15 x y))) (e10575 (x*y) y))
theorem e10577 [Identities X] (x y : X) : ((x*y)*(s x (x*y))) = (x*(K (x*y) (s (1:X) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e10576 x y))) (e3194 x (x*y))))
theorem e10578 [Identities X] (x y : X) : ((x*y)*(s x (x*y))) = (x*(K (x*y) (b y (1:X)))) :=
  (Eq.trans (e10577 x y) (congrArg (fun j : X => (x*j)) (e3178 (x*y) y)))
theorem e10579 [Identities X] (x y z u : X) : (L (K (b x (1:X)) y) z u) = (K (b (R x z u) (1:X)) y) :=
  (Eq.trans (Eq.symm (e10255 (b x (1:X)) y z u)) (e3973 x y z u))
theorem e10580 [Identities X] (x y z u : X) : (K (b (R x y z) (1:X)) u) = (K (b (L x y z) (1:X)) u) :=
  (Eq.trans (Eq.symm (e10579 x u y z)) (e2383 x u y z))
theorem e10581 [Identities X] (x y : X) : (b (b (b x (1:X)) (K y x)) (b (b x (1:X)) (1:X))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (b x (1:X)) (1:X)))) (e6967 x y))) (e2475 (b (b x (1:X)) (1:X)) y x))
theorem e10582 [Identities X] (x y z u : X) : (b (b (b x (1:X)) (K (b (L y z u) (1:X)) x)) (b (b x (1:X)) (1:X))) = (K x (b (R y z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x (1:X)) j) (b (b x (1:X)) (1:X)))) (e10580 y z u x))) (e10581 x (b (R y z u) (1:X))))
theorem e10583 [Identities X] (x y z u : X) : (K x (b (R y z u) (1:X))) = (K x (b (L y z u) (1:X))) :=
  (Eq.trans (Eq.symm (e10582 x y z u)) (e10581 x (b (L y z u) (1:X))))
theorem e10584 [Identities X] (x y z u : X) : (K x (b (L (b (s y z) u) (s y z) z) (1:X))) = (K x (b (T (s (u*z) y) (s y z)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e3471 y z u))) (e10583 x (b (s y z) u) (s y z) z)))
theorem e10585 [Identities X] (x y z u : X) : (K x (b (L (b (s y z) u) (s y z) z) (1:X))) = (K x (T (b (s (u*z) y) (1:X)) (s y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10584 x y z u))) (e10295 x (s (u*z) y) (s y z)))
theorem e10586 [Identities X] (x y z u : X) : (K x (T (s (b y z) z) u)) = (s (s (u*x) u) (s (u*(x*(K (b y (1:X)) x))) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (u*x) u) (s (u*(x*j)) u))) (e2941 y z x))) (e4964 u x (s (b y z) z))))
theorem e10587 [Identities X] (x y z u : X) : (K x (T (s (b y z) z) u)) = (K x (T (b y (1:X)) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10586 x y z u))) (e4964 u x (b y (1:X))))
theorem e10588 [Identities X] (x y z u : X) : (K x (T (b (s y z) (1:X)) u)) = (K x (T (s z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (s j y) u))) (e97 y z))) (e10587 x (s y z) y u)))
theorem e10589 [Identities X] (x y z u : X) : (K x (b (L (b (s y z) u) (s y z) z) (1:X))) = (K x (T (s y (u*z)) (s y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10585 x y z u))) (e10588 x (u*z) y (s y z)))
theorem e10590 [Identities X] (x y z u : X) : (K x (T (s y (z*u)) (s y u))) = (K x (b (u*z) (u*(s y u)))) :=
  (Eq.trans (Eq.symm (e10589 x y u z)) (e2485 x (s y u) z u))
theorem e10591 [Identities X] (x y z u : X) : (K x (T (s y ((s z (z*u))*(z*u))) (s y (z*u)))) = (K x (b (z*(K (z*u) (b u (1:X)))) ((z*u)*(s y (z*u))))) :=
  (Eq.trans (e10590 x y (s z (z*u)) (z*u)) (congrArg (fun j : X => (K x (b j ((z*u)*(s y (z*u)))))) (e10578 z u)))
theorem e10592 [Identities X] (x y z u : X) : (K x (T (s y z) (s y (z*u)))) = (K x (b (z*(K (z*u) (b u (1:X)))) ((z*u)*(s y (z*u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (s y j) (s y (z*u))))) (e17 z (z*u)))) (e10591 x y z u))
theorem e10593 [Identities X] (x y z u : X) : (K x (b (y*(K (y*z) (b z (1:X)))) ((y*z)*(s u (y*z))))) = (K x (T (s u y) (T z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10573 x u y z)) (e10592 x u y z)))
theorem e10594 [Identities X] (x y z u : X) : (K x (b (y*(K (y*z) z)) ((y*z)*(s u (y*z))))) = (K x (T (s u y) (T z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10593 x y z u)) (e10550 x y (y*z) z ((y*z)*(s u (y*z))))))
theorem e10595 [Identities X] (x y z u : X) : (K x (b (y*(K y z)) ((y*z)*(s u (y*z))))) = (K x (T (s u y) (T z y))) :=
  (Eq.trans (Eq.symm (e10557 x y y z ((y*z)*(s u (y*z))))) (e10594 x y z u))
theorem e10596 [Identities X] (x y z u : X) : (K x (b (T y z) ((y*z)*(s u (y*z))))) = (K x (T (s u y) (T z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j ((y*z)*(s u (y*z)))))) (Eq.symm (e2349 y z)))) (e10595 x y z u))
theorem e10597 [Identities X] (x y z u : X) : (K x (b (T y z) ((y*(T z y))*(s u (y*(T z y)))))) = (K x (T (s u y) (T (T z y) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j ((y*(T z y))*(s u (y*(T z y))))))) (e1744 y z))) (e10596 x y (T z y) u))
theorem e10598 [Identities X] (x y z u : X) : (K x (b (T y z) ((z*y)*(s u (y*(T z y)))))) = (K x (T (s u y) (T (T z y) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (T y z) (j*(s u (y*(T z y))))))) (e23 y z))) (e10597 x y z u))
theorem e10599 [Identities X] (x y z u : X) : (K x (b (T y z) ((z*y)*(s u (z*y))))) = (K x (T (s u y) (T (T z y) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (T y z) ((z*y)*(s u j))))) (e23 y z))) (e10598 x y z u))
theorem e10600 [Identities X] (x y z u : X) : (K x (b (T y z) ((z*y)*(s u (z*y))))) = (K x (T (s u y) z)) :=
  (Eq.trans (e10599 x y z u) (congrArg (fun j : X => (K x j)) (e4928 (s u y) z y)))
theorem e10601 [Identities X] (x y z u : X) : (K x (b (T y z) (T u (z*y)))) = (K x (T (s u y) z)) :=
  (Eq.trans (Eq.symm (e10538 x (T y z) (z*y) u)) (e10600 x y z u))
theorem e10602 [Identities X] (x y z u : X) : (K x (b (T (y*z) (b (y*z) z)) (T u (z*(K (b y (1:X)) (z*y)))))) = (K x (T (s u (y*z)) (b (y*z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (T (y*z) (b (y*z) z)) (T u j)))) (e10357 y z))) (e10601 x (y*z) (b (y*z) z) u))
theorem e10603 [Identities X] (x y z u : X) : (K x (b (b (b (y*z) z) z) (T u (z*(K (b y (1:X)) (z*y)))))) = (K x (T (s u (y*z)) (b (y*z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (T u (z*(K (b y (1:X)) (z*y))))))) (e145 (y*z) z))) (e10602 x y z u))
theorem e10604 [Identities X] (x y z u : X) : (K x (b (b (b (y*z) z) z) (T u (z*(K y (z*y)))))) = (K x (T (s u (y*z)) (b (y*z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b (b (y*z) z) z) j))) (e10354 u z y (z*y)))) (e10603 x y z u))
theorem e10605 [Identities X] (x y z u : X) : (K x (b (b (b (y*z) z) z) (T u (z*(K y (y*z)))))) = (K x (T (s u (y*z)) (b (y*z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b (b (y*z) z) z) (T u (z*j))))) (e3050 y z))) (e10604 x y z u))
theorem e10606 [Identities X] (x y z u : X) : (K x (b (b (b (y*z) z) z) (T u (z*(K z y))))) = (K x (T (s u (y*z)) (b (y*z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b (b (y*z) z) z) j))) (e10348 u z y z))) (e10605 x y z u))
theorem e10607 [Identities X] (x y z u : X) : (K x (b (b (b (y*z) z) z) (T u (T z y)))) = (K x (T (s u (y*z)) (b (y*z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b (b (y*z) z) z) (T u j)))) (Eq.symm (e2349 z y)))) (e10606 x y z u))
theorem e10608 [Identities X] (x y z u : X) : (K x (b (R y z y) u)) = (K x (b y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e3 y (R y z y)))) (e10531 x y y z u))
theorem e10609 [Identities X] (x y z u : X) : (K x (b (T y (b y z)) u)) = (K x (b (T y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2310 y z))) (e10608 x (T y z) (b y z) u))
theorem e10610 [Identities X] (x y z u : X) : (K x (b (b (b y z) z) u)) = (K x (b (T y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e145 y z))) (e10609 x y z u))
theorem e10611 [Identities X] (x y z u : X) : (K x (b (T (y*z) z) (T u (T z y)))) = (K x (T (s u (y*z)) (b (y*z) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10607 x y z u)) (e10610 x (y*z) z (T u (T z y)))))
theorem e10612 [Identities X] (x y z u : X) : (K x (b (T y (y*z)) u)) = (K x (b (T y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2677 y z))) (e10608 x (T y (y*z)) z u)))
theorem e10613 [Identities X] (x y z u : X) : (L (K x (b (T y (y*z)) (b z u))) (b z u) z) = (K x (b ((L y z y)*z) u)) :=
  (Eq.trans (e2873 x (T y (y*z)) z u) (congrArg (fun j : X => (K x (b j u))) (e175 z y)))
theorem e10614 [Identities X] (x y z u : X) : (L (K x (b (T y z) (b z u))) (b z u) z) = (K x (b ((L y z y)*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e10612 x y z (b z u)))) (e10613 x y z u))
theorem e10615 [Identities X] (x y z u : X) : (K x (b ((L y z y)*z) u)) = (K x (b (z*(T y z)) u)) :=
  (Eq.trans (Eq.symm (e10614 x y z u)) (e2873 x (T y z) z u))
theorem e10616 [Identities X] (x y z u : X) : (K x (b ((L y z y)*z) u)) = (K x (b (y*z) u)) :=
  (Eq.trans (e10615 x y z u) (congrArg (fun j : X => (K x (b j u))) (e23 z y)))
theorem e10617 [Identities X] (x y z u : X) : (K x ((K y z)*(b y u))) = (K x (b (T y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2842 z y u))) (e10376 x z y (b y u))))
theorem e10618 [Identities X] (x y z u : X) : (K x (b (s (y*z) y) u)) = (K x (b (T z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2903 y z u)))) (e10617 x z y u))
theorem e10619 [Identities X] (x y z u : X) : (K x (b ((L y z y)*z) u)) = (K x (b (T (z*y) y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2297 y z))) (e10618 x y (z*y) u))
theorem e10620 [Identities X] (x y z u : X) : (K x (b (T (y*z) z) u)) = (K x (b (z*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10616 x z y u)) (e10619 x z y u)))
theorem e10621 [Identities X] (x y z u : X) : (K x (T (s y (z*u)) (b (z*u) u))) = (K x (b (u*z) (T y (T u z)))) :=
  (Eq.trans (Eq.symm (e10611 x z u y)) (e10620 x z u (T y (T u z))))
theorem e10622 [Identities X] (x y z u : X) : (K x (T (s y (z*u)) (b u (b z u)))) = (K x (b (u*z) (T y (T u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2952 (s y (z*u)) z u))) (e10621 x y z u))
theorem e10623 [Identities X] (x y z u : X) : (K x (T y (b z (b u z)))) = (K x (T y (T u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7786 y u z))) (e3362 x y (T u z)))
theorem e10624 [Identities X] (x y z u : X) : (K x (b (y*z) (T u (T y z)))) = (K x (T (s u (z*y)) (T z y))) :=
  (Eq.trans (Eq.symm (e10622 x u z y)) (e10623 x (s u (z*y)) y z))
theorem e10625 [Identities X] (x y z u : X) : (K x (T (s y ((z*u)*(b (z*u) z))) (T (z*u) (b (z*u) z)))) = (K x (b (z*(K (b u (1:X)) (z*u))) (T y (T (b (z*u) z) (z*u))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (T y (T (b (z*u) z) (z*u)))))) (e10344 z u))) (e10624 x (b (z*u) z) (z*u) y)))
theorem e10626 [Identities X] (x y z u : X) : (K x (T (s y ((z*u)*(b (z*u) z))) (T (z*u) (b (z*u) z)))) = (K x (b (z*(K (b u (1:X)) (z*u))) (T y (s z (z*u))))) :=
  (Eq.trans (e10625 x y z u) (congrArg (fun j : X => (K x (b (z*(K (b u (1:X)) (z*u))) j))) (e7506 y (z*u) z)))
theorem e10627 [Identities X] (x y z u : X) : (K x (T (s y ((z*u)*(b (z*u) z))) (T (z*u) (b (z*u) z)))) = (K x (b (z*(K (b u (1:X)) (z*u))) (T y (b z (b u z))))) :=
  (Eq.trans (e10626 x y z u) (congrArg (fun j : X => (K x (b (z*(K (b u (1:X)) (z*u))) j))) (e10342 y z u)))
theorem e10628 [Identities X] (x y : X) : (((b x y)*x)*(b y (1:X))) = (K (b x y) x) :=
  (Eq.trans (e2176 x y) (e7944 y x))
theorem e10629 [Identities X] (x y : X) : (K (b x (x*y)) x) = ((y*x)*(b (x*y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*x)*(b (x*y) (1:X)))) (e9 x y))) (e10628 x (x*y))))
theorem e10630 [Identities X] (x y : X) : (K x y) = ((x*y)*(b (y*x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e9 y x))) (e10629 y x))
theorem e10631 [Identities X] (x y : X) : (b (x*y) (K x y)) = (b (y*x) (1:X)) :=
  (e117 (x*y) (b (y*x) (1:X)) (K x y) (Eq.symm (e10630 x y)))
theorem e10632 [Identities X] (x y z : X) : (b (x*(K (b y (1:X)) z)) (K x (K y z))) = (b ((K (b y (1:X)) z)*x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K (b y (1:X)) z)) j)) (e5098 x y z))) (e10631 x (K (b y (1:X)) z)))
theorem e10633 [Identities X] (x y : X) : (b (x*y) (K (x*y) y)) = (b ((L y x y)*x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2297 y x))) (e2604 y (x*y))))
theorem e10634 [Identities X] (x y z : X) : (b (x*(K y z)) (K y (K (x*(K y z)) z))) = (b ((L (K y z) x (K y z))*x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K y z)) j)) (e2620 (x*(K y z)) y z))) (e10633 x (K y z)))
theorem e10635 [Identities X] (x y z u : X) : (K x (b (y*(K (b z (1:X)) u)) (K u (K (y*(K u z)) z)))) = (K x (b ((L (K u z) y (K u z))*y) (1:X))) :=
  (Eq.trans (e10544 x y z u (K u (K (y*(K u z)) z))) (congrArg (fun j : X => (K x j)) (e10634 y u z)))
theorem e10636 [Identities X] (x y z u : X) : (K x (b (y*(K (b z (1:X)) u)) (K u (K y z)))) = (K x (b ((L (K u z) y (K u z))*y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*(K (b z (1:X)) u)) (K u j)))) (e2747 y u z))) (e10635 x y z u))
theorem e10637 [Identities X] (x y z u : X) : (K x (b (y*(K (b z (1:X)) u)) (K y (K z u)))) = (K x (b ((L (K u z) y (K u z))*y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*(K (b z (1:X)) u)) j))) (Eq.symm (e2590 y z u)))) (e10636 x y z u))
theorem e10638 [Identities X] (x y z u : X) : (K x (b ((L (K y z) u (K y z))*u) (1:X))) = (K x (b ((K (b z (1:X)) y)*u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10632 u z y))) (e10637 x u z y)))
theorem e10639 [Identities X] (x y z u : X) : (K x (b ((L (K y z) u (K y z))*u) (1:X))) = (K x (b u (K y (b z (1:X))))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10638 x y z u))) (e8698 x (b z (1:X)) y u))
theorem e10640 [Identities X] (x y z u : X) : (K x (b ((K y z)*u) (1:X))) = (K x (b u (K y (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*u) (1:X)))) (e8522 y z u))) (e10639 x y z u))
theorem e10641 [Identities X] (x y z u : X) : (K x (b y (K z (b u (1:X))))) = (K x (b y (K u z))) :=
  (Eq.trans (Eq.symm (e10640 x z u y)) (e8698 x z u y))
theorem e10642 [Identities X] (x y z u : X) : (K (x*(s (y*z) y)) u) = (s u (T u (x*(T z y)))) :=
  (Eq.trans (e3296 (x*(s (y*z) y)) u) (congrArg (fun j : X => (s u j)) (e10291 u x y z)))
theorem e10643 [Identities X] (x y z u : X) : (K (x*(s (y*z) y)) u) = (K (x*(T z y)) u) :=
  (Eq.symm (Eq.trans (e3296 (x*(T z y)) u) (Eq.symm (e10642 x y z u))))
theorem e10644 [Identities X] (x y z u w : X) : (K ((b x y)*(s (z*(b (b x y) (b x u))) z)) w) = (K (b x (y*(T (b y u) z))) w) :=
  (Eq.trans (e10643 (b x y) z (b (b x y) (b x u)) w) (congrArg (fun j : X => (K j w)) (e528 x y u z)))
theorem e10645 [Identities X] (x y z u w : X) : (K (b x (y*(s (z*(b y u)) z))) w) = (K (b x (y*(T (b y u) z))) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e10385 x y z u))) (e10644 x y z u w))
theorem e10646 [Identities X] (x y z u : X) : (K (b x (y*(T (b y (1:X)) z))) u) = (K (b x (K z (b y (1:X)))) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) u)) (e2609 y z))) (e10645 x y z (1:X) u)))
theorem e10647 [Identities X] (x y z u : X) : (K (b x (K (b y (1:X)) z)) u) = (K (b x (K z (b y (1:X)))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) u)) (e2360 y z))) (e10646 x y z u))
theorem e10648 [Identities X] (x y z u : X) : (b (b (b x (1:X)) (K (b y (K z (b u (1:X)))) x)) (b (b x (1:X)) (1:X))) = (K x (b y (K (b u (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x (1:X)) j) (b (b x (1:X)) (1:X)))) (e10647 y u z x))) (e10581 x (b y (K (b u (1:X)) z))))
theorem e10649 [Identities X] (x y z u : X) : (K x (b y (K (b z (1:X)) u))) = (K x (b y (K u (b z (1:X))))) :=
  (Eq.trans (Eq.symm (e10648 x y u z)) (e10581 x (b y (K u (b z (1:X))))))
theorem e10650 [Identities X] (x y z u : X) : (K x (b y (K (b z (1:X)) u))) = (K x (b y (K z u))) :=
  (Eq.trans (e10649 x y z u) (e10641 x y u z))
theorem e10651 [Identities X] (x y z u : X) : (K x (b y (z*(K u z)))) = (K x (b y (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (T j u)))) (e2592 z u))) (e10503 x y (z*(K u z)) u)))
theorem e10652 [Identities X] (x y z u : X) : (K x (b (b y z) (K u y))) = (K x (b z (y*(K u y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2897 x y z (K u y))) (e9796 (K x (b (b y z) (K u y))) u y)))
theorem e10653 [Identities X] (x y z u : X) : (K x (b (b y z) (K u y))) = (K x (b z (T y u))) :=
  (Eq.trans (e10652 x y z u) (e10651 x z y u))
theorem e10654 [Identities X] (x y z u : X) : (K x (b (b y z) (K (b u (1:X)) y))) = (K x (b z (T y (s (1:X) u)))) :=
  (Eq.trans (e10653 x y z (b u (1:X))) (congrArg (fun j : X => (K x (b z j))) (Eq.symm (e3199 y u))))
theorem e10655 [Identities X] (x y z u : X) : (K x (b (b y z) (K u y))) = (K x (b z (T y (s (1:X) u)))) :=
  (Eq.trans (Eq.symm (e10650 x (b y z) u y)) (e10654 x y z u))
theorem e10656 [Identities X] (x y z u : X) : (K x (b y (T z (s (1:X) u)))) = (K x (b y (T z u))) :=
  (Eq.trans (Eq.symm (e10655 x z y u)) (e10653 x z y u))
theorem e10657 [Identities X] (x y z u : X) : (K x (b y (T z (b u (1:X))))) = (K x (b y (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (T z j)))) (e165 (1:X) u))) (e10656 x y z (b u (1:X)))))
theorem e10658 [Identities X] (x y z u w : X) : (K x (b y (T z (b u (b w u))))) = (K x (b y (T z (T w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e7786 z w u))) (e10657 x y z (T w u)))
theorem e10659 [Identities X] (x y z u : X) : (K x (T (s y ((z*u)*(b (z*u) z))) (T (z*u) (b (z*u) z)))) = (K x (b (z*(K (b u (1:X)) (z*u))) (T y (T u z)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10627 x y z u))) (e10658 x (z*(K (b u (1:X)) (z*u))) y z u))
theorem e10660 [Identities X] (x y z u : X) : (K x (T (s y ((z*u)*(b (z*u) z))) (T (z*u) (b (z*u) z)))) = (K x (b (z*(K (z*u) u)) (T y (T u z)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10659 x y z u))) (e10544 x z u (z*u) (T y (T u z))))
theorem e10661 [Identities X] (x y z u : X) : (K x (T (s y ((z*u)*(b (z*u) z))) (T (z*u) (b (z*u) z)))) = (K x (b (z*(K z u)) (T y (T u z)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10660 x y z u))) (e10557 x z z u (T y (T u z))))
theorem e10662 [Identities X] (x y z u : X) : (K x (T (s y ((z*u)*(b (z*u) z))) (T (z*u) (b (z*u) z)))) = (K x (b (T z u) (T y (T u z)))) :=
  (Eq.trans (e10661 x y z u) (congrArg (fun j : X => (K x (b j (T y (T u z))))) (Eq.symm (e2349 z u))))
theorem e10663 [Identities X] (x y z : X) : (K (L (b x (1:X)) x y) z) = (K (s (1:X) x) z) :=
  (Eq.symm (Eq.trans (e1140 x z) (Eq.symm (e10509 x y z))))
theorem e10664 [Identities X] (x y z u : X) : (K (L (s (1:X) x) y z) u) = (K (L (b x (1:X)) y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e5804 x y z))) (e1141 (L (s (1:X) x) y z) u)))
theorem e10665 [Identities X] (x y z : X) : (K (L (s (1:X) x) x y) z) = (K (s (1:X) x) z) :=
  (Eq.trans (e10664 x x y z) (e10663 x y z))
theorem e10666 [Identities X] (x y z : X) : (K (L x (b x (1:X)) y) z) = (K (s (1:X) (b x (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L j (b x (1:X)) y) z)) (e165 (1:X) x))) (e10665 (b x (1:X)) y z))
theorem e10667 [Identities X] (x y z : X) : (K (L x (b x (1:X)) y) z) = (K x z) :=
  (Eq.trans (e10666 x y z) (congrArg (fun j : X => (K j z)) (e165 (1:X) x)))
theorem e10668 [Identities X] (x y z : X) : (K x (L y (b y (1:X)) z)) = (s (1:X) (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e10667 y z x))) (e2533 (L y (b y (1:X)) z) x)))
theorem e10669 [Identities X] (x y z : X) : (K x (L y (b y (1:X)) z)) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e10668 x y z))) (e2533 y x))
theorem e10670 [Identities X] (x y z : X) : ((T x y)*(b x z)) = (z*(K (b (b z (b x z)) (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2361 (b x z) z y)) (e459 x z y)))
theorem e10671 [Identities X] (x y z u : X) : ((T x y)*(b x z)) = (z*(K (b (b z (b x z)) (1:X)) (L y (b y (1:X)) u))) :=
  (Eq.trans (e10670 x y z) (congrArg (fun j : X => (z*j)) (Eq.symm (e10669 (b (b z (b x z)) (1:X)) y u))))
theorem e10672 [Identities X] (x y z u : X) : ((x*y)*(K (b (L z y x) (1:X)) u)) = (x*(y*(K (b z (1:X)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2382 x y z u))) (e3 (x*y) (x*(y*(K (b z (1:X)) u)))))
theorem e10673 [Identities X] (x y z u w : X) : (K ((x*y)*(K z (b (b (L u y x) (1:X)) (1:X)))) w) = (K (x*(y*(K (b u (1:X)) z))) w) :=
  (Eq.trans (e10381 (x*y) z (b (L u y x) (1:X)) w) (congrArg (fun j : X => (K j w)) (e10672 x y u z)))
theorem e10674 [Identities X] (x y z u w : X) : (K ((x*y)*(K z (L u y x))) w) = (K (x*(y*(K (b u (1:X)) z))) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((x*y)*j) w)) (e2432 z (L u y x)))) (e10673 x y z u w))
theorem e10675 [Identities X] (x y z u : X) : (K ((T x y)*(b x (z*(b y (1:X))))) u) = (K (z*((b y (1:X))*(K (b y (1:X)) (b (b (z*(b y (1:X))) (b x (z*(b y (1:X))))) (1:X))))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e10671 x y (z*(b y (1:X))) z)))) (e10674 z (b y (1:X)) (b (b (z*(b y (1:X))) (b x (z*(b y (1:X))))) (1:X)) y u))
theorem e10676 [Identities X] (x y z : X) : (K (x*((b y (1:X))*(K (b y (1:X)) (b (b (x*(b y (1:X))) (b x (x*(b y (1:X))))) (1:X))))) z) = (K ((T x y)*(b y (1:X))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((T x y)*j) z)) (e9 x (b y (1:X))))) (e10675 x y x z)))
theorem e10677 [Identities X] (x y z : X) : (K (x*((b y (1:X))*(K (b y (1:X)) (b (b (x*(b y (1:X))) (b y (1:X))) (1:X))))) z) = (K ((T x y)*(b y (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*((b y (1:X))*(K (b y (1:X)) (b (b (x*(b y (1:X))) j) (1:X))))) z)) (e9 x (b y (1:X))))) (e10676 x y z))
theorem e10678 [Identities X] (x y z : X) : (K (x*((b y (1:X))*(K (b y (1:X)) (b (b y (1:X)) (x*(b y (1:X))))))) z) = (K ((T x y)*(b y (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*((b y (1:X))*j)) z)) (e2484 (b y (1:X)) (x*(b y (1:X))) (b y (1:X))))) (e10677 x y z))
theorem e10679 [Identities X] (x y z : X) : (K (x*((b y (1:X))*(K (b y (1:X)) (T x (b y (1:X)))))) z) = (K ((T x y)*(b y (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*((b y (1:X))*(K (b y (1:X)) j))) z)) (Eq.symm (e13 x (b y (1:X)))))) (e10678 x y z))
theorem e10680 [Identities X] (x y z : X) : (K (x*((b y (1:X))*(K (b y (1:X)) x))) z) = (K ((T x y)*(b y (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*((b y (1:X))*j)) z)) (e2801 (b y (1:X)) x))) (e10679 x y z))
theorem e10681 [Identities X] (x y z : X) : (K ((T x y)*(b y (1:X))) z) = (K (x*(T (b y (1:X)) x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) z)) (Eq.symm (e2349 (b y (1:X)) x)))) (e10680 x y z)))
theorem e10682 [Identities X] (x y z : X) : (K ((T x y)*(b y (1:X))) z) = (K ((b y (1:X))*x) z) :=
  (Eq.trans (e10681 x y z) (congrArg (fun j : X => (K j z)) (e23 x (b y (1:X)))))
theorem e10683 [Identities X] (x y : X) : (T (b x (1:X)) (T y x)) = (T (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e4486 x y))) (e7733 (b x (1:X)) y x)))
theorem e10684 [Identities X] (x y z : X) : (K ((T x y)*y) z) = (K (y*x) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e5157 x y z))) (e4746 x y z))
theorem e10685 [Identities X] (x y z : X) : (K ((T (b x (1:X)) y)*(T y x)) z) = (K ((T y x)*(b x (1:X))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*(T y x)) z)) (e10683 x y))) (e10684 (b x (1:X)) (T y x) z))
theorem e10686 [Identities X] (x y z u : X) : (K ((T x y)*(T y z)) u) = (K (x*(T y z)) (T u y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e2712 y x z))) (e5158 y (x*(T y z)) u))
theorem e10687 [Identities X] (x y z : X) : (K ((b x (1:X))*(T y x)) (T z y)) = (K ((T y x)*(b x (1:X))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e10685 x y z)) (e10686 (b x (1:X)) y x z)))
theorem e10688 [Identities X] (x y z : X) : (K ((b x (1:X))*(T y x)) (T z y)) = (K ((b x (1:X))*y) z) :=
  (Eq.trans (e10687 x y z) (e10682 y x z))
theorem e10689 [Identities X] (x y z : X) : (T (T x (K y z)) (T y z)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e6146 x y z))) (e7733 (T x (K y z)) y z)))
theorem e10690 [Identities X] (x y z u : X) : (K ((T x y)*z) (T u (K x y))) = (K (z*(T x y)) (T u x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (z*(T x y)) j)) (e10689 u x y))) (e5155 z (T x y) (T u (K x y)))))
theorem e10691 [Identities X] (x y z : X) : (T (T x (K y z)) (y*(b z (1:X)))) = (T x ((b z (1:X))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (y*(b z (1:X))))) (e4939 x z y))) (e10286 x (b z (1:X)) y))
theorem e10692 [Identities X] (x y z : X) : (T (T x (K y z)) ((T y z)*(b z (1:X)))) = (T x ((b z (1:X))*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) ((T y z)*(b z (1:X))))) (e3901 y z))) (e10691 x (T y z) z))
theorem e10693 [Identities X] (x y z : X) : (b (K ((T x y)*(b y (1:X))) (T z (K x y))) (T z (K x y))) = (T z ((b y (1:X))*(T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10692 z x y)) (e5982 (T z (K x y)) ((T x y)*(b y (1:X))))))
theorem e10694 [Identities X] (x y z : X) : (b (K ((b x (1:X))*(T y x)) (T z y)) (T z (K y x))) = (T z ((b x (1:X))*(T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T z (K y x)))) (e10690 y x (b x (1:X)) z))) (e10693 y x z))
theorem e10695 [Identities X] (x y z : X) : (b (K ((b x (1:X))*y) z) (T z (K y x))) = (T z ((b x (1:X))*(T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T z (K y x)))) (e10688 x y z))) (e10694 x y z))
theorem e10696 [Identities X] (x y z : X) : ((K x ((b y (1:X))*z))*(T x (K z y))) = (T x ((b y (1:X))*(T z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10695 y z x)) (e2524 ((b y (1:X))*z) x (T x (K z y)))))
theorem e10697 [Identities X] (x y : X) : (T ((b x (1:X))*y) (K y x)) = ((b x (1:X))*y) :=
  (Eq.trans (e2686 (b x (1:X)) y x) (congrArg (fun j : X => (j*y)) (e4486 x y)))
theorem e10698 [Identities X] (x y z : X) : (T (T x (K y z)) ((b z (1:X))*y)) = (T x (y*(b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j ((b z (1:X))*y))) (e3358 x y z))) (e10286 x y (b z (1:X))))
theorem e10699 [Identities X] (x y z : X) : ((K x (T ((b y (1:X))*z) (K z y)))*(T x (K z y))) = (T x (z*(b y (1:X)))) :=
  (Eq.trans (e2564 x ((b y (1:X))*z) (K z y)) (e10698 x z y))
theorem e10700 [Identities X] (x y z : X) : ((K x ((b y (1:X))*z))*(T x (K z y))) = (T x (z*(b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(T x (K z y)))) (e10697 y z))) (e10699 x y z))
theorem e10701 [Identities X] (x y z : X) : (T x ((b y (1:X))*(T z y))) = (T x (z*(b y (1:X)))) :=
  (Eq.trans (Eq.symm (e10696 x y z)) (e10700 x y z))
theorem e10702 [Identities X] (x y z : X) : (T x ((T y z)*(b z (1:X)))) = (T x ((b z (1:X))*y)) :=
  (Eq.trans (Eq.symm (e10701 x z (T y z))) (e10289 x (b z (1:X)) y z))
theorem e10703 [Identities X] (x y z : X) : (T (T x (K (b (b y (1:X)) (b y z)) y)) ((T (b (b y (1:X)) (b y z)) y)*(b y (1:X)))) = (T x (b y ((1:X)*(T (b (1:X) z) y)))) :=
  (Eq.trans (e10692 x (b (b y (1:X)) (b y z)) y) (congrArg (fun j : X => (T x j)) (e528 y (1:X) z y)))
theorem e10704 [Identities X] (x y z : X) : (T (T x (K y (b (b y (1:X)) (b y z)))) ((T (b (b y (1:X)) (b y z)) y)*(b y (1:X)))) = (T x (b y ((1:X)*(T (b (1:X) z) y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j ((T (b (b y (1:X)) (b y z)) y)*(b y (1:X))))) (e2623 x (b (b y (1:X)) (b y z)) y))) (e10703 x y z))
theorem e10705 [Identities X] (x y z : X) : (T (T x (K y (b (b y (1:X)) (b y z)))) ((b y (1:X))*(b (b y (1:X)) (b y z)))) = (T x (b y ((1:X)*(T (b (1:X) z) y)))) :=
  (Eq.trans (Eq.symm (e10702 (T x (K y (b (b y (1:X)) (b y z)))) (b (b y (1:X)) (b y z)) y)) (e10704 x y z))
theorem e10706 [Identities X] (x y z : X) : (T (T x (K y (b (b y (1:X)) (b y z)))) (b y z)) = (T x (b y ((1:X)*(T (b (1:X) z) y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (K y (b (b y (1:X)) (b y z)))) j)) (e3 (b y (1:X)) (b y z)))) (e10705 x y z))
theorem e10707 [Identities X] (x y z : X) : (T (T x (b y z)) (K y (b (b y (1:X)) (b y z)))) = (T x (b y ((1:X)*(T (b (1:X) z) y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10706 x y z)) (e63 x (K y (b (b y (1:X)) (b y z))) (b y z))))
theorem e10708 [Identities X] (x y z : X) : (x*(y*(K z (b (b x (1:X)) y)))) = ((x*y)*(K z (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(K z j))) (e10 (x*y)))) (e2898 x y z (1:X))))
theorem e10709 [Identities X] (x y z u : X) : ((x*y)*z) = (x*(y*(K u (b (b x (1:X)) y)))) → (K u (x*y)) = z :=
  fun h1 => (e24 (x*y) (K u (x*y)) z (Eq.trans (Eq.symm (e10708 x y u)) (Eq.symm h1)))
theorem e10710 [Identities X] (x y : X) : (K x (b (b x (1:X)) y)) = (K x (x*y)) :=
  (Eq.symm (e10709 x y (K x (b (b x (1:X)) y)) x (e2463 x y (b (b x (1:X)) y))))
theorem e10711 [Identities X] (x y z : X) : (T (T x y) (K z (z*y))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2685 (T x y) z y))) (e4747 x y z))
theorem e10712 [Identities X] (x y z : X) : (T (T x y) (K z (b (b z (1:X)) y))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x y) j)) (Eq.symm (e10710 z y)))) (e10711 x y z))
theorem e10713 [Identities X] (x y z : X) : (T x (b y ((1:X)*(T (b (1:X) z) y)))) = (T x (T (b y z) y)) :=
  (Eq.trans (Eq.symm (e10707 x y z)) (e10712 x (b y z) y))
theorem e10714 [Identities X] (x y z : X) : (T x (b y ((1:X)*(T (b (1:X) z) y)))) = (T x (s z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10713 x y z))) (e7506 x y z))
theorem e10715 [Identities X] (x y z : X) : (T x (b y ((1:X)*(T z y)))) = (T x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y ((1:X)*(T j y))))) (e10 z))) (e10714 x y z))
theorem e10716 [Identities X] (x y z : X) : (T x (b y (T z y))) = (T x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y j))) (e8 (T z y)))) (e10715 x y z))
theorem e10717 [Identities X] (x y z u : X) : (T x (K (b y z) u)) = (T x (K u (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2484 u y z))) (e10350 x u (b y z))))
theorem e10718 [Identities X] (x y z : X) : (T x (K (b y z) z)) = (T x (K z y)) :=
  (Eq.trans (e10717 x y z z) (e6421 x z y))
theorem e10719 [Identities X] (x y z : X) : ((T x (K y z))*(K y x)) = (x*(K y (T x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4002 x y z))) (e2560 x (K y z) (K y x))))
theorem e10720 [Identities X] (x y z : X) : ((T x (K y z))*(K y x)) = (x*(T (K y x) z)) :=
  (Eq.trans (e10719 x y z) (congrArg (fun j : X => (x*j)) (e2558 y x z)))
theorem e10721 [Identities X] (x y z : X) : (T ((T x (K y z))*(K y x)) y) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((T x (K y z))*j) y)) (e2723 y x z))) (e2592 (T x (K y z)) y))
theorem e10722 [Identities X] (x y z : X) : (T (x*(T (K y x) z)) y) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e10720 x y z))) (e10721 x y z))
theorem e10723 [Identities X] (x y z : X) : (T (x*(K (s y z) x)) (b z y)) = (T x (K (b z y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (b z y))) (e9477 z y x))) (e10722 x (b z y) y))
theorem e10724 [Identities X] (x y z : X) : (T (x*(K (s y z) x)) (b z y)) = (T x (K y z)) :=
  (Eq.trans (e10723 x y z) (e10718 x z y))
theorem e10725 [Identities X] (x y z : X) : (T (T x (K y z)) (s y z)) = (T x (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s y z))) (e10724 x y z))) (e2979 x (s y z) (b z y)))
theorem e10726 [Identities X] (x y z : X) : (T (T x (K y z)) (b z y)) = (T x (s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s y z))) (e6146 x y z))) (e10725 (T x (K y z)) y z)))
theorem e10727 [Identities X] (x y z u : X) : (T (T x (K y (T z u))) (b z (T y u))) = (T x (s (T y u) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) (b z (T y u)))) (e2562 y u z))) (e10726 x (T y u) z))
theorem e10728 [Identities X] (x y z : X) : (T (T x (K y (T z z))) (b z (T y z))) = (T x (s y (T z y))) :=
  (Eq.trans (e10727 x y z z) (congrArg (fun j : X => (T x j)) (e2551 y z)))
theorem e10729 [Identities X] (x y z : X) : (T (T x (K y z)) (b z (T y z))) = (T x (s y (T z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (K y j)) (b z (T y z)))) (e14 z))) (e10728 x y z))
theorem e10730 [Identities X] (x y z : X) : (T (T x (K y z)) (s y z)) = (T x (s y (T z y))) :=
  (Eq.trans (Eq.symm (e10716 (T x (K y z)) z y)) (e10729 x y z))
theorem e10731 [Identities X] (x y z : X) : (T x (s y (T z y))) = (T x (b z y)) :=
  (Eq.trans (Eq.symm (e10730 x y z)) (e10725 x y z))
theorem e10732 [Identities X] (x y z : X) : (T x (s (T y z) z)) = (T x (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e2551 y z)))) (e10731 x y z))
theorem e10733 [Identities X] (x y z : X) : (K x (s (T x y) z)) = (K x (b z (T x y))) :=
  (e16 (K x (b z (T x y))) (T x y) ((T x y)*(K x (b z (T x y)))) (K x (s (T x y) z)) (Eq.symm (e2567 x y (b z (T x y)))) (e2836 x (T x y) z))
theorem e10734 [Identities X] (x y : X) : (T x y) = (b (s (1:X) x) (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (Eq.symm (e4890 x y)))) (e948 x y)))
theorem e10735 [Identities X] (x y z : X) : (b (s (1:X) x) (K x (s (T x y) z))) = (T x (b z (T x y))) :=
  (Eq.symm (Eq.trans (e10734 x (b z (T x y))) (congrArg (fun j : X => (b (s (1:X) x) j)) (Eq.symm (e10733 x y z)))))
theorem e10736 [Identities X] (x y z : X) : (T x (s (T x y) z)) = (T x (b z (T x y))) :=
  (Eq.trans (e10734 x (s (T x y) z)) (e10735 x y z))
theorem e10737 [Identities X] (x y z : X) : (T x (s (T x y) z)) = (T x (b z x)) :=
  (Eq.trans (e10736 x y z) (e8371 x z y))
theorem e10738 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(b x y)) = (y*(T (b y (b x y)) (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x y))) (e1878 x z))) (e2849 x (T x z) y))
theorem e10739 [Identities X] (x y z : X) : (x*(T (b x (b y x)) (T y z))) = (b (b (b y (1:X)) (1:X)) x) :=
  (Eq.trans (Eq.symm (e10738 y x z)) (e1954 y x))
theorem e10740 [Identities X] (x y z u : X) : (T x (T (T (b y (b z y)) (T z u)) y)) = (T x (s (b (b (b z (1:X)) (1:X)) y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j y))) (e10739 y z u))) (e4929 x y (T (b y (b z y)) (T z u)))))
theorem e10741 [Identities X] (x y z u : X) : (T x (T (T (b y z) u) y)) = (T x (T (s z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j y))) (e467 z y u))) (e4928 x (T (s z y) u) y))
theorem e10742 [Identities X] (x y z u : X) : (T x (T (s (b y z) z) (T y u))) = (T x (s (b (b (b y (1:X)) (1:X)) z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10740 x z y u)) (e10741 x z (b y z) (T y u))))
theorem e10743 [Identities X] (x y z u : X) : (T x (T (s (b y z) z) (T y u))) = (T x (b (b (b y (1:X)) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10742 x y z u))) (e1751 x (b (b y (1:X)) (1:X)) z))
theorem e10744 [Identities X] (x y z u : X) : (T x (T (s (b y z) z) (T y u))) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10743 x y z u))) (e1479 x (b y (1:X))))
theorem e10745 [Identities X] (x y z u : X) : (T (T x (K y (b z u))) (b (b (b (b z (1:X)) (1:X)) u) y)) = (T x (s y (b (b (b z (1:X)) (1:X)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) (b (b (b (b z (1:X)) (1:X)) u) y))) (e8653 y z u))) (e10726 x y (b (b (b z (1:X)) (1:X)) u)))
theorem e10746 [Identities X] (x y z u : X) : (T x (b (b (b (b y (1:X)) (1:X)) z) u)) = (T x (b (b y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j u))) (e1955 y z))) (e8340 x y (b (b (b y (1:X)) (1:X)) z) u)))
theorem e10747 [Identities X] (x y z u : X) : (T (T x (K y (b z u))) (b (b z u) y)) = (T x (s y (b (b (b z (1:X)) (1:X)) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10745 x y z u)) (e10746 (T x (K y (b z u))) z u y)))
theorem e10748 [Identities X] (x y z u : X) : (T x (s y (b (b (b z (1:X)) (1:X)) u))) = (T x (s y (b z u))) :=
  (Eq.trans (Eq.symm (e10747 x y z u)) (e10726 x y (b z u)))
theorem e10749 [Identities X] (x y z u w : X) : (K x (T (s y z) (T (T (b z (b u z)) (T u w)) z))) = (K x (T (s y z) (s y (b (b (b u (1:X)) (1:X)) z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (s y z) (s y j)))) (e10739 z u w))) (e10573 x y z (T (b z (b u z)) (T u w)))))
theorem e10750 [Identities X] (x y z u w : X) : (K x (T (s y z) (T (T (b z (b u z)) (T u w)) z))) = (K x (T (s y z) (s y (b u z)))) :=
  (Eq.trans (e10749 x y z u w) (congrArg (fun j : X => (K x j)) (e10748 (s y z) y u z)))
theorem e10751 [Identities X] (x y z u w : X) : (K x (T (s y z) (T (s (b u z) z) (T u w)))) = (K x (T (s y z) (s y (b u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10741 (s y z) z (b u z) (T u w)))) (e10750 x y z u w))
theorem e10752 [Identities X] (x y z u : X) : (K x (T (s y z) (s y (b u z)))) = (K x (T (s y z) (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10744 (s y z) u z (1:X)))) (e10751 x y z u (1:X))))
theorem e10753 [Identities X] (x y z u : X) : (K x (T (s y z) (s y (b u z)))) = (K x (T (s y z) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10752 x y z u))) (e3362 x (s y z) u))
theorem e10754 [Identities X] (x y z u : X) : (L (K x (b (R y z y) (b z u))) (b z u) z) = (K x (b (T (y*z) y) u)) :=
  (Eq.trans (e2873 x (R y z y) z u) (congrArg (fun j : X => (K x (b j u))) (e2315 z y)))
theorem e10755 [Identities X] (x y z u : X) : (L (K x (b y (b z u))) (b z u) z) = (K x (b (T (y*z) y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e10608 x y z (b z u)))) (e10754 x y z u))
theorem e10756 [Identities X] (x y z u : X) : (K x (b (T (y*z) y) u)) = (K x (b (z*y) u)) :=
  (Eq.trans (Eq.symm (e10755 x y z u)) (e2873 x y z u))
theorem e10757 [Identities X] (x y z u : X) : (K x (b ((b y z)*y) u)) = (K x (b (T z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (T j y) u))) (e3 y z))) (e10756 x y (b y z) u)))
theorem e10758 [Identities X] (x y z u : X) : (K x (T (s y (z*(b z u))) (s y (b z u)))) = (K x (b (T u z) ((b z u)*(s y (b z u))))) :=
  (Eq.trans (e10590 x y z (b z u)) (e10757 x z u ((b z u)*(s y (b z u)))))
theorem e10759 [Identities X] (x y z u : X) : (K x (T (s y z) (s y (b u z)))) = (K x (b (T z u) ((b u z)*(s y (b u z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (s y j) (s y (b u z))))) (e3 u z))) (e10758 x y u z))
theorem e10760 [Identities X] (x y z u : X) : (K x (b (T y z) ((b z y)*(s u (b z y))))) = (K x (T (s u y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10753 x u y z)) (e10759 x u y z)))
theorem e10761 [Identities X] (x y z u : X) : (K x (b (T y (s (T y z) z)) ((T z y)*(s u (b (s (T y z) z) y))))) = (K x (T (s u y) (s (T y z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (T y (s (T y z) z)) (j*(s u (b (s (T y z) z) y)))))) (e2552 y z))) (e10760 x y (s (T y z) z) u))
theorem e10762 [Identities X] (x y z u : X) : (K x (b (T y (b z y)) ((T z y)*(s u (b (s (T y z) z) y))))) = (K x (T (s u y) (s (T y z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j ((T z y)*(s u (b (s (T y z) z) y)))))) (e10737 y z z))) (e10761 x y z u))
theorem e10763 [Identities X] (x y z u : X) : (K x (b (T y (b z y)) ((T z y)*(s u (T z y))))) = (K x (T (s u y) (s (T y z) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (T y (b z y)) ((T z y)*(s u j))))) (e2552 y z))) (e10762 x y z u))
theorem e10764 [Identities X] (x y z u : X) : (K x (b (T y (b z y)) u)) = (K x ((K z y)*(b y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10569 x y z (b y u))) (e10617 x y (b z y) u)))
theorem e10765 [Identities X] (x y z u : X) : (K x (b (T y (b z y)) u)) = (K x (b (T y z) u)) :=
  (Eq.trans (e10764 x y z u) (congrArg (fun j : X => (K x j)) (e2842 z y u)))
theorem e10766 [Identities X] (x y z u : X) : (K x (b (T y z) ((T z y)*(s u (T z y))))) = (K x (T (s u y) (s (T y z) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10763 x y z u)) (e10765 x y z ((T z y)*(s u (T z y))))))
theorem e10767 [Identities X] (x y z u : X) : (K x (b (T y z) ((T z y)*(s u (T z y))))) = (K x (T (s u y) (b z y))) :=
  (Eq.trans (e10766 x y z u) (congrArg (fun j : X => (K x j)) (e10732 (s u y) y z)))
theorem e10768 [Identities X] (x y z u : X) : (K x (b (T y z) (T u (T z y)))) = (K x (T (s u y) (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10767 x y z u)) (e10538 x (T y z) (T z y) u)))
theorem e10769 [Identities X] (x y z u : X) : (K x (T (s y ((z*u)*(b (z*u) z))) (T (z*u) (b (z*u) z)))) = (K x (T (s y z) (b u z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10662 x y z u))) (e10768 x z u y))
theorem e10770 [Identities X] (x y z u : X) : (K x (T (s y z) (T (z*u) (b (z*u) z)))) = (K x (T (s y z) (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (s y j) (T (z*u) (b (z*u) z))))) (e3 (z*u) z))) (e10769 x y z u))
theorem e10771 [Identities X] (x y z u : X) : (K x (T (s y z) (T (z*u) z))) = (K x (T (s y z) (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2495 (s y z) (z*u) z))) (e10770 x y z u))
theorem e10772 [Identities X] (x y z u : X) : (K x (T (s y z) (b u z))) = (K x (T (s y z) (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8978 (s y z) z u))) (e10771 x y z u)))
theorem e10773 [Identities X] (x y z u : X) : (K x (T (s y z) ((s z u)*z))) = (K x (T (s y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (s y z) j))) (e97 z u))) (e10772 x y z (s z u))))
theorem e10774 [Identities X] (x y z u : X) : (K x (T (s y z) (z*(b u z)))) = (K x (T (s y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10338 (s y z) z u))) (e10773 x y z u))
theorem e10775 [Identities X] (x y z u : X) : (K x (T (s (y*z) z) (u*z))) = (K x (T y (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (b u z)))) (e15 y z))) (e10772 x (y*z) z u)))
theorem e10776 [Identities X] (x y z u : X) : (K x (T y (b z u))) = (K x (T y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (z*u)))) (e15 y u))) (e10775 x y u z)))
theorem e10777 [Identities X] (x y z u : X) : (K x (T y (z*(b u z)))) = (K x (T y (T u z))) :=
  (Eq.trans (Eq.symm (e10776 x y z (b u z))) (e10623 x y z u))
theorem e10778 [Identities X] (x y z u : X) : (K x (T (s y z) (T u z))) = (K x (T (s y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10774 x y z u)) (e10777 x (s y z) z u)))
theorem e10779 [Identities X] (x y z u : X) : ((K x (s y z))*(K x (K u (b z y)))) = (K x (T (s y z) (T u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s y z))*(K x j))) (e6445 u z y))) (e4216 x (s y z) (T u z)))
theorem e10780 [Identities X] (x y z : X) : (s ((x*y)*(K y z)) (T y z)) = (R x y (K y z)) :=
  (Eq.symm (Eq.trans (e48 x y (K y z)) (congrArg (fun j : X => (s ((x*y)*(K y z)) j)) (Eq.symm (e2349 y z)))))
theorem e10781 [Identities X] (x y z u : X) : (s ((K x (s y z))*(K (K x (b z y)) u)) (T (K x (b z y)) u)) = (R (K x (K z y)) (K x (b z y)) (K (K x (b z y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*(K (K x (b z y)) u)) (T (K x (b z y)) u))) (e3339 x z y))) (e10780 (K x (K z y)) (K x (b z y)) u))
theorem e10782 [Identities X] (x y z u : X) : (s ((K x (s y z))*(K x (K u (b z y)))) (T (K x (b z y)) u)) = (R (K x (K z y)) (K x (b z y)) (K (K x (b z y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x (s y z))*j) (T (K x (b z y)) u))) (e3183 x (b z y) u))) (e10781 x y z u))
theorem e10783 [Identities X] (x y z u : X) : (R (K x (K y z)) (K x (b y z)) (K (K x (b y z)) u)) = (s (K x (T (s z y) (T u y))) (T (K x (b y z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (K x (b y z)) u))) (e10779 x z y u))) (e10782 x z y u)))
theorem e10784 [Identities X] (x y z u : X) : (R (K x (K y z)) (K x (b y z)) (K (K x (b y z)) u)) = (s (K x (T (s z y) (T u y))) (K x (T (b y z) u))) :=
  (Eq.trans (e10783 x y z u) (congrArg (fun j : X => (s (K x (T (s z y) (T u y))) j)) (Eq.symm (e2558 x (b y z) u))))
theorem e10785 [Identities X] (x y z u : X) : (R (K x (K y z)) (K x (b y z)) (K (K x (b y z)) u)) = ((K x (T (s z y) (T u y)))*(K (b y z) (T x u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10784 x y z u))) (e6185 (K x (T (s z y) (T u y))) x (b y z) u))
theorem e10786 [Identities X] (x y z u : X) : (R (K x (K y z)) (K x (b z y)) (K (K x (b z y)) u)) = ((K x (T (s y z) (T u z)))*(K (b z y) (T x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (K x (b z y)) (K (K x (b z y)) u))) (e3184 x z y))) (e10785 x z y u))
theorem e10787 [Identities X] (x y z u : X) : ((K x (T (s y z) (T u z)))*(K (b z y) (T x u))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (e10786 x y z u)) (e7681 (K x (K y z)) (K x (b z y)) u))
theorem e10788 [Identities X] (x y z u : X) : ((K x (T (s y z) u))*(K (b z y) (T x u))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b z y) (T x u)))) (e10778 x y z u))) (e10787 x y z u))
theorem e10789 [Identities X] (x y z : X) : (b (b (K x y) z) z) = (K x (T y z)) :=
  (Eq.trans (e2553 x y z) (Eq.symm (e2558 x y z)))
theorem e10790 [Identities X] (x y z : X) : (s x (K y (T z x))) = (b (K y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e10789 y z x))) (e165 x (b (K y z) x)))
theorem e10791 [Identities X] (x y z : X) : (s x (K (s x y) z)) = (b (K (b y x) z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2882 y x z))) (e10790 x (b y x) z))
theorem e10792 [Identities X] (x y z : X) : (b (T x y) (T (s z (s z x)) y)) = (K (b x z) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (T j y))) (Eq.symm (e2236 z x)))) (e7182 x y (b x z)))
theorem e10793 [Identities X] (x y z u : X) : (b (K x (T y z)) (T (s u (s u (K x y))) z)) = (K (b (K x y) u) (T (K x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T (s u (s u (K x y))) z))) (Eq.symm (e2558 x y z)))) (e10792 (K x y) z u))
theorem e10794 [Identities X] (x y z u : X) : (b (K (s x y) (T z u)) (T (s x (b (K (b y x) z) x)) u)) = (K (b (K (s x y) z) x) (T (K (s x y) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K (s x y) (T z u)) (T (s x j) u))) (e10791 x y z))) (e10793 (s x y) z u x))
theorem e10795 [Identities X] (x y z u : X) : (K (b (K (s x y) z) x) (T (K (s x y) z) u)) = (b (K (s x y) (T z u)) (T (K (b y x) z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K (s x y) (T z u)) (T j u))) (e165 x (K (b y x) z)))) (e10794 x y z u)))
theorem e10796 [Identities X] (x y z u : X) : (K (b (K (s x y) z) x) (T (K (s x y) z) u)) = (b (K (s x y) (T z u)) (K (b y x) (T z u))) :=
  (Eq.trans (e10795 x y z u) (congrArg (fun j : X => (b (K (s x y) (T z u)) j)) (Eq.symm (e2558 (b y x) z u))))
theorem e10797 [Identities X] (x y z u : X) : (K (b (K (s x y) z) x) (T (K (s x y) z) u)) = ((K z (T (s x y) u))*(K (b y x) (T z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10796 x y z u))) (e8220 (s x y) z u (K (b y x) (T z u))))
theorem e10798 [Identities X] (x y z u : X) : (L (K (b (K x y) z) (K x u)) (b (K x y) z) (K x y)) = (b z (T z (K x u))) :=
  (Eq.trans (e2502 (K x y) z (K x u)) (congrArg (fun j : X => (b z j)) (e6139 x y z u)))
theorem e10799 [Identities X] (x y z u : X) : (L (K (b (K x y) z) (K x u)) (b (K x y) z) (K x y)) = (K z (K x u)) :=
  (Eq.symm (Eq.trans (e2348 z (K x u)) (Eq.symm (e10798 x y z u))))
theorem e10800 [Identities X] (x y z u : X) : (L (K (b (K x y) z) (K x u)) (b (K x y) z) (K x y)) = (K x (K z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10799 x y z u))) (e2620 z x u))
theorem e10801 [Identities X] (x y z u : X) : (K (b (K x y) z) (K x u)) = (K x (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10800 x y z u)) (e2440 (b (K x y) z) (K x u) (K x y))))
theorem e10802 [Identities X] (x y z u w : X) : (K (b (K x y) z) (T (K x u) w)) = (K x (K z (T u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (K x y) z) j)) (e2558 x u w))) (e10801 x y z (T u w)))
theorem e10803 [Identities X] (x y z u : X) : ((K x (T (s y z) u))*(K (b z y) (T x u))) = (K (s y z) (K y (T x u))) :=
  (Eq.trans (Eq.symm (e10797 y z x u)) (e10802 (s y z) x y x u))
theorem e10804 [Identities X] (x y z : X) : (K x (K (s x y) z)) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3349 x y z))) (e3184 x z y))
theorem e10805 [Identities X] (x y z : X) : (K (s x y) (K x z)) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10804 x y z)) (e2620 x (s x y) z)))
theorem e10806 [Identities X] (x y z u : X) : ((K x (T (s y z) u))*(K (b z y) (T x u))) = (K y (K z (T x u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10803 x y z u))) (e10805 y z (T x u)))
theorem e10807 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (K z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10788 z x y u)) (e10806 z x y u)))
theorem e10808 [Identities X] (x y z u : X) : (K (T x y) (K z u)) = (K x (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10807 z u x y)) (e2590 z u (T x y))))
theorem e10809 [Identities X] (x y z u : X) : (T (K x (K y z)) u) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10808 x u y z)) (e2521 x u (K y z))))
theorem e10810 [Identities X] (x y z u : X) : (T x (K y (K z u))) = x :=
  (e1 (K y (K z u)) x (e10809 y z u x))

/-- Equational goal from nil3_2K.pf, goal 1. -/
theorem e10811 [Identities X] (x y z u : X) : (K x (K y (K z u))) = (1:X) :=
  (e0 x (K y (K z u)) (e10810 x y z u))
theorem e10812 [Identities X] (x y z : X) : (K x (L (s (1:X) y) y z)) = (K x (s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (s (1:X) y) j z))) (e97 (1:X) y))) (e10669 x (s (1:X) y) z))
theorem e10813 [Identities X] (x y z u : X) : (K x (s (y*(z*u)) (y*z))) = (K x (T (L u z y) (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (y*z)))) (Eq.symm (e30 u z y)))) (e3182 x (y*z) (y*(z*u)))))
theorem e10814 (x y z u : X) : (L (L x y z) (z*y) (s u (z*y))) = (b u ((s u (z*y))*(z*(y*x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b u ((s u (z*y))*j))) (e37 z y x))) (e3768 u (z*y) (L x y z))))
theorem e10815 [Identities X] (x y z : X) : (s x (s y (s y z))) = ((s x z)*(K z (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e4380 y z)))) (e5197 x z (s y z)))
theorem e10816 [Identities X] (x y z : X) : (K x (y*(K z (s x z)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(K j (s x z))))) (e97 x z))) (e3932 x y (s x z)))
theorem e10817 [Identities X] (x y z : X) : (K x (s y (s x (s x z)))) = (K x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e10815 y x z)))) (e10816 x (s y z) z))
theorem e10818 [Identities X] (x y z : X) : (L x y (K z (s (1:X) z))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e144 z)))) (e1571 x y z))
theorem e10819 [Identities X] (x y : X) : ((K x (s (1:X) x))*(s (1:X) y)) = (s (K x (s (1:X) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K x (s (1:X) x)) j)) (e10818 y (s (1:X) y) x))) (e1665 (K x (s (1:X) x)) y)))
theorem e10820 [Identities X] (x y z : X) : (K x (s (K y (s (1:X) y)) z)) = (K x (s (1:X) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10819 y z))) (e3218 x y (s (1:X) z)))
theorem e10821 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10807 x y z u))) (e2620 z x y))
theorem e10822 [Identities X] (x y z u : X) : (K x (K (s y z) (T u z))) = (K x (K u (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2937 y z u)))) (e3184 x (b z y) u))
theorem e10823 [Identities X] (x y z u : X) : (K x (K y (s z u))) = (K x (K y (b u z))) :=
  (Eq.trans (Eq.symm (e10821 x (s z u) y u)) (e10822 x z u y))
theorem e10824 (x y : X) : (L (b x (s (1:X) y)) x y) = (b (y*x) (K y (s (1:X) y))) :=
  (Eq.trans (e209 x (s (1:X) y) y) (congrArg (fun j : X => (b (y*x) j)) (Eq.symm (e141 y))))
theorem e10825 [Identities X] (x y z u w : X) : (K x (K (s y z) (L u y w))) = (K x (K u (L (s y z) z w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10252 u y z w))) (e4875 x u (s y z) y w)))
theorem e10826 [Identities X] (x y z u : X) : (K x (K (b y (s (1:X) z)) (L (s y u) u z))) = (K x (K (s y u) (b (z*y) (K z (s (1:X) z))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (s y u) j))) (e10824 y z))) (e10825 x y u (b y (s (1:X) z)) z)))
theorem e10827 [Identities X] (x y z u : X) : (K x (K (b y (s (1:X) z)) (L (s y u) u z))) = (K x (K (s y u) (s (K z (s (1:X) z)) (z*y)))) :=
  (Eq.trans (e10826 x y z u) (Eq.symm (e10823 x (s y u) (K z (s (1:X) z)) (z*y))))
theorem e10828 [Identities X] (x y z u : X) : (K x (K (b y (s (1:X) z)) (L (s y u) u z))) = (K x (K (s y u) (s (1:X) (z*y)))) :=
  (Eq.trans (e10827 x y z u) (congrArg (fun j : X => (K x j)) (e10820 (s y u) z (z*y))))
theorem e10829 [Identities X] (x y z u : X) : (K x (K (b y (s (1:X) z)) (L (s y u) u z))) = (K x (K (z*y) (s y u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10828 x y z u))) (e3353 x (s y u) (z*y)))
theorem e10830 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (e2590 x y z) (Eq.symm (e10807 x y z u))))
theorem e10831 [Identities X] (x y z u : X) : (K x (K (s y z) u)) = (K x (K (b z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4416 y z u))) (e10830 x (s y z) u y)))
theorem e10832 [Identities X] (x y z u : X) : (K x (K (s (s (1:X) y) z) (L (s z u) u y))) = (K x (K (y*z) (s z u))) :=
  (Eq.trans (e10831 x (s (1:X) y) z (L (s z u) u y)) (e10829 x z y u))
theorem e10833 [Identities X] (x y z : X) : (T x (K y (s x z))) = (T x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K y j))) (e97 x z))) (e3345 x y (s x z))))
theorem e10834 [Identities X] (x y z : X) : (s (x*(T (b x y) z)) y) = (K (s (1:X) (s x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2525 (s x y) z)) (e756 x y z)))
theorem e10835 [Identities X] (x y z : X) : (K (s (1:X) (s (s (1:X) x) y)) z) = (s (s (T (y*x) z) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e102 x y z))) (e10834 (s (1:X) x) y z)))
theorem e10836 [Identities X] (x y z u : X) : (K (s (1:X) (s (s (1:X) x) y)) (K z (s (y*x) u))) = (s (s (T (y*x) (K z u)) x) y) :=
  (Eq.trans (e10835 x y (K z (s (y*x) u))) (congrArg (fun j : X => (s (s j x) y)) (e10833 (y*x) z u)))
theorem e10837 [Identities X] (x y z : X) : (K (s (1:X) x) (K y z)) = (K y (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3353 y z x)) (e2590 y z (s (1:X) x))))
theorem e10838 [Identities X] (x y z u : X) : (K x (K (s (s (1:X) y) z) (s (z*y) u))) = (s (s (T (z*y) (K x u)) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e10836 y z x u)) (e10837 (s (s (1:X) y) z) x (s (z*y) u))))
theorem e10839 [Identities X] (x y z u : X) : (s (s (T (x*y) (K z u)) y) x) = (K z (K u (s (s (1:X) y) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8478 (s (s (1:X) y) x) z u)) (e10835 y x (K z u))))
theorem e10840 [Identities X] (x y z u : X) : (K x (K (s (s (1:X) y) z) (s (z*y) u))) = (K x (K u (s (s (1:X) y) z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10838 x y z u))) (e10839 z y x u))
theorem e10841 [Identities X] (x y z u : X) : (K x (K (s (s (1:X) (b y z)) u) (R (s u y) y (b y z)))) = (K x (K z (s (s (1:X) (b y z)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (s (s (1:X) (b y z)) u) j))) (Eq.symm (e1179 u y z)))) (e10840 x (b y z) u z))
theorem e10842 [Identities X] (x y z u : X) : (K x (K (s (s (1:X) (b y z)) u) (L (s u y) y (b y z)))) = (K x (K z (s (s (1:X) (b y z)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10250 (s (s (1:X) (b y z)) u) (s u y) y (b y z)))) (e10841 x y z u))
theorem e10843 [Identities X] (x y z u : X) : (K x (K ((b y z)*u) (s u y))) = (K x (K z (s (s (1:X) (b y z)) u))) :=
  (Eq.trans (Eq.symm (e10832 x (b y z) u y)) (e10842 x y z u))
theorem e10844 [Identities X] (x y z u : X) : (K x (K (s y z) ((b z u)*y))) = (K x (K u (s (s (1:X) (b z u)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10843 x z u y)) (e3184 x ((b z u)*y) (s y z))))
theorem e10845 [Identities X] (x y z : X) : (K (s x y) (z*(y*(s x y)))) = (K (s x y) (z*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x y) (z*j))) (e3194 x y))) (e8546 (s x y) z x y))
theorem e10846 [Identities X] (x y z u : X) : (K x (K y (z*u))) = (K x (K y (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4754 y u z))) (e10830 x y (u*z) u))
theorem e10847 [Identities X] (x y z u w : X) : (K x (K y (z*(L y u w)))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (e10846 x y (L y u w) z)) (e8446 x y u w z))
theorem e10848 [Identities X] (x y z u : X) : (K x (K y (z*(u*y)))) = (K x (K y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e37 z u y))) (e10847 x y (z*u) u z))
theorem e10849 [Identities X] (x y z u : X) : (K x (K (s y z) (u*z))) = (K x (K (s y z) (u*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10845 y z u))) (e10848 x (s y z) u z)))
theorem e10850 [Identities X] (x y z : X) : (K x ((b y z)*y)) = (K x (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j y))) (e3 y z))) (e4754 x y (b y z))))
theorem e10851 [Identities X] (x y z u : X) : (K x (K y ((b z u)*z))) = (K x (K u y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e10850 y z u)))) (e10821 x y u z))
theorem e10852 [Identities X] (x y z u : X) : (K x (K (s y z) ((b z u)*y))) = (K x (K u (s y z))) :=
  (Eq.trans (Eq.symm (e10849 x y z (b z u))) (e10851 x (s y z) z u))
theorem e10853 [Identities X] (x y z u : X) : (K x (K y (s (s (1:X) (b z y)) u))) = (K x (K y (s u z))) :=
  (Eq.trans (Eq.symm (e10844 x u z y)) (e10852 x u z y))
theorem e10854 [Identities X] (x y z u : X) : (K x (K y (s (s (1:X) z) u))) = (K x (K y (s u (s y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s (s (1:X) j) u)))) (e97 y z))) (e10853 x y (s y z) u))
theorem e10855 [Identities X] (x y z u : X) : (K x (K y (s z (s (1:X) u)))) = (K x (K y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (z*j)))) (e97 (1:X) u))) (e4860 x y z (s (1:X) u))))
theorem e10856 [Identities X] (x y z u : X) : (K x (K y (s (s (1:X) z) u))) = (K x (K y (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10855 x y u z)) (e7406 x y u (s (1:X) z))))
theorem e10857 [Identities X] (x y z u : X) : (K x (K y (s z (s y u)))) = (K x (K y (z*u))) :=
  (Eq.trans (Eq.symm (e10854 x y u z)) (e10856 x y u z))
theorem e10858 [Identities X] (x y z u : X) : (K x (K y (z*(s y u)))) = (K x (K y (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10817 y z u))) (e10857 x y z (s y u))))
theorem e10859 [Identities X] (x y z u : X) : (K x (K y (z*(s x u)))) = (K y (K x (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10858 y x z u)) (e2620 y x (z*(s x u)))))
theorem e10860 [Identities X] (x y z u : X) : (K x (K y (z*(s x u)))) = (K x (K y (s z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10859 x y z u))) (e2620 y x (s z u)))
theorem e10861 [Identities X] (x y z : X) : ((s x (K y z))*(K x (K y z))) = (b (K y z) x) :=
  (Eq.trans (e7315 x (K y z)) (e2547 x y z))
theorem e10862 [Identities X] (x y z u : X) : (x*(b (T x (K y z)) u)) = ((K x (K y z))*u) :=
  (Eq.trans (e2523 x (K y z) u) (congrArg (fun j : X => (j*u)) (e3652 y z x)))
theorem e10863 [Identities X] (x y z u : X) : (x*(T y (T x (K z u)))) = (y*x) :=
  (Eq.symm (Eq.trans (Eq.symm (e10810 (y*x) x z u)) (e2572 y x (K z u))))
theorem e10864 [Identities X] (x y z u : X) : ((s x (T y (K z u)))*y) = (y*(b (T y (K z u)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e43 x (T y (K z u))))) (e10863 y (s x (T y (K z u))) z u)))
theorem e10865 [Identities X] (x y z u : X) : (s (x*y) (T y (K z u))) = (y*(b (T y (K z u)) x)) :=
  (Eq.trans (e1057 x y (K z u)) (e10864 x y z u))
theorem e10866 [Identities X] (x y z u : X) : (T x ((K y z)*u)) = (T x (u*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j ((K y z)*u))) (e10810 x u y z))) (e10286 x u (K y z)))
theorem e10867 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K z u))) = (T y (x*(K u z))) :=
  (Eq.trans (e10277 x y z u) (e10866 y u z x))
theorem e10868 [Identities X] (x y z u : X) : (T (s x (T y (K z u))) (y*(K u z))) = (b y (T x (K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y (T j (K z u)))) (e17 x (T y (K z u))))) (e10867 y (s x (T y (K z u))) z u)))
theorem e10869 [Identities X] (x y z u : X) : (T (s x (T y (K z u))) (s y (K z u))) = (b y (T x (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x (T y (K z u))) j)) (Eq.symm (e2795 y z u)))) (e10868 x y z u))
theorem e10870 [Identities X] (x y z u : X) : (T (x*(b (T x (K y z)) u)) (s x (K y z))) = (b x (T (u*x) (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s x (K y z)))) (e10865 u x y z))) (e10869 (u*x) x y z))
theorem e10871 [Identities X] (x y z u : X) : (T ((K x (K y z))*u) (s x (K y z))) = (b x (T (u*x) (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s x (K y z)))) (e10862 x y z u))) (e10870 x y z u))
theorem e10872 [Identities X] (x y z u : X) : (R x y (K z (T u y))) = (R x y (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (Eq.symm (e2558 z u y)))) (e4283 x y (K z u)))
theorem e10873 [Identities X] (x y z u w v5 : X) : ((x*(K y z))*u) = (x*(L (K y z) w v5)) → (a v5 w (K z y)) = u :=
  fun h1 => (e24 (x*(K y z)) (a v5 w (K z y)) u (Eq.trans (e8959 x y z v5 w) (Eq.symm h1)))
theorem e10874 [Identities X] (x y z u : X) : (((K x (T y z))*u)*(b u z)) = (z*(R (K x y) u (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*(R j u (b u z)))) (e2594 x y z))) (e1183 z (K x (T y z)) u)))
theorem e10875 [Identities X] (x y z u : X) : (((K x (T y z))*u)*(b u z)) = (z*(L (K x y) u (b u z))) :=
  (Eq.trans (e10874 x y z u) (congrArg (fun j : X => (z*j)) (e10255 x y u (b u z))))
theorem e10876 [Identities X] (x y z u : X) : ((x*(K y z))*(a (K y (T z x)) u (b u x))) = (((K y (T z x))*u)*(b u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a (K y (T z x)) u (b u x)))) (e2595 y z x))) (e4588 (K y (T z x)) x u))
theorem e10877 [Identities X] (x y z u : X) : ((x*(K y z))*(a y u (K (b u x) (T z x)))) = (((K y (T z x))*u)*(b u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (e9065 y (T z x) u (b u x)))) (e10876 x y z u))
theorem e10878 [Identities X] (x y z u : X) : ((x*(K y z))*(a y u (K (s x u) z))) = (((K y (T z x))*u)*(b u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(a y u j))) (e2882 u x z))) (e10877 x y z u))
theorem e10879 [Identities X] (x y z u : X) : ((x*(K y z))*(a y u (K (s x u) z))) = (x*(L (K y z) u (b u x))) :=
  (Eq.trans (e10878 x y z u) (e10875 y z x u))
theorem e10880 [Identities X] (x y z u : X) : (a (b x y) x (K z u)) = (a u x (K (s y x) z)) :=
  (e10873 y u z (a u x (K (s y x) z)) x (b x y) (e10879 y u z x))
theorem e10881 [Identities X] (x y z u : X) : (a x y (K (s (y*z) y) u)) = (a z y (K u x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y (K u x))) (e9 y z))) (e10880 y (y*z) u x)))
theorem e10882 [Identities X] (x y z u : X) : (a x y (K z (T u y))) = (a z y (K u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2601 y z u))) (e10881 x y z u))
theorem e10883 [Identities X] (x y z : X) : (K x (b y ((y*z)*x))) = (K x (z*x)) :=
  (Eq.symm (Eq.trans (e3050 x z) (Eq.symm (e3381 x y z))))
theorem e10884 [Identities X] (x y z : X) : (L (K x (y*x)) y z) = (K x (y*x)) :=
  (Eq.trans (e3120 x y z) (e10883 x z y))
theorem e10885 [Identities X] (x y z : X) : (a x y (K z (y*z))) = (1:X) :=
  (e2736 (K z (y*z)) y x (e10884 z y x))
theorem e10886 [Identities X] (x y z : X) : (a x y (K (y*x) z)) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e9066 x y (y*x) z))) (e10885 z y x))
theorem e10887 [Identities X] (x y z : X) : (L (K (x*y) z) x y) = (K (x*y) z) :=
  (e265 y x (K (x*y) z) (e10886 y x z))
theorem e10888 [Identities X] (x y z : X) : (K (x*y) (L z x y)) = (K (x*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e10887 x y z)) (e3793 (x*y) z x y)))
theorem e10889 [Identities X] (x y z u : X) : (((x*y)*z)*(K (y*z) u)) = ((R x y z)*(T (y*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (y*z) u))) (e72 x y z))) (e2442 (R x y z) (y*z) u))
theorem e10890 [Identities X] (x y z : X) : (((x*y)*z)*(K (y*z) (L x y z))) = ((y*z)*(R x y z)) :=
  (Eq.trans (e10889 x y z (L x y z)) (e10248 x y z (y*z)))
theorem e10891 [Identities X] (x y z : X) : (((x*y)*z)*(K (y*z) x)) = ((y*z)*(R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*z)*j)) (e10888 y z x))) (e10890 x y z))
theorem e10892 [Identities X] (x y z : X) : ((R x y z)*(T (y*z) x)) = ((y*z)*(R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10891 x y z)) (e10889 x y z x)))
theorem e10893 [Identities X] (x y z u : X) : (b (x*y) ((T x y)*(R (b (T x y) (x*y)) z u))) = ((b (y*x) x)*(R (b (b (x*y) (T x y)) (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (b (x*y) (T x y)) (1:X)) z u))) (e5897 x y))) (e7311 (x*y) (T x y) z u)))
theorem e10894 [Identities X] (x y z u : X) : (b (x*y) ((T x y)*(R (b (T x y) (x*y)) z u))) = ((b (y*x) x)*(R (b (b (y*x) x) (1:X)) z u)) :=
  (Eq.trans (e10893 x y z u) (congrArg (fun j : X => ((b (y*x) x)*(R (b j (1:X)) z u))) (e5897 x y)))
theorem e10895 [Identities X] (x y z u : X) : (b (x*y) ((T x y)*(R (b (T x y) (x*y)) z u))) = (b (y*x) (x*(R (b x (y*x)) z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10894 x y z u))) (e7311 (y*x) x z u))
theorem e10896 [Identities X] (x y z u : X) : (b (x*y) ((T x y)*(R (b (T x y) (x*y)) z u))) = (b (y*x) (x*(R (T y x) z u))) :=
  (Eq.trans (e10895 x y z u) (congrArg (fun j : X => (b (y*x) (x*(R j z u)))) (Eq.symm (e13 y x))))
theorem e10897 [Identities X] (x y z u : X) : (b (x*y) ((T x y)*(R (b (T x y) (x*y)) z u))) = (b (y*x) ((R y z u)*x)) :=
  (Eq.trans (e10896 x y z u) (congrArg (fun j : X => (b (y*x) j)) (e56 x y z u)))
theorem e10898 [Identities X] (x y z u : X) : (b (x*y) ((T x y)*(R (T y x) z u))) = (b (y*x) ((R y z u)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) ((T x y)*(R j z u)))) (e9330 x y))) (e10897 x y z u))
theorem e10899 [Identities X] (x y z u : X) : (b (x*y) ((R y z u)*(T x y))) = (b (y*x) ((R y z u)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e2311 x y z u))) (e10898 x y z u))
theorem e10900 [Identities X] (x y z : X) : (b ((x*y)*z) ((R z x y)*(T (x*y) z))) = (b (z*(x*y)) ((z*x)*y)) :=
  (Eq.trans (e10899 (x*y) z x y) (congrArg (fun j : X => (b (z*(x*y)) j)) (e72 z x y)))
theorem e10901 [Identities X] (x y z : X) : (b ((x*y)*z) ((x*y)*(R z x y))) = (b (z*(x*y)) ((z*x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) j)) (e10892 z x y))) (e10900 x y z))
theorem e10902 [Identities X] (x y z : X) : (((x*y)*z)*(a (z*(K (x*y) z)) x y)) = (((z*(K (x*y) z))*x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a (z*(K (x*y) z)) x y))) (e2543 z (x*y)))) (e4587 (z*(K (x*y) z)) x y))
theorem e10903 [Identities X] (x y z : X) : (((x*(K (y*z) x))*y)*z) = ((y*z)*(R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*z)*(R j y z))) (e2592 x (y*z)))) (e138 y z (x*(K (y*z) x)))))
theorem e10904 [Identities X] (x y z : X) : (((x*y)*z)*(a (z*(K (x*y) z)) x y)) = ((x*y)*(R z x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10902 x y z))) (e10903 z x y))
theorem e10905 [Identities X] (x y z : X) : (b ((x*y)*z) ((x*y)*(R z x y))) = (a (z*(K (x*y) z)) x y) :=
  (e117 ((x*y)*z) (a (z*(K (x*y) z)) x y) ((x*y)*(R z x y)) (e10904 x y z))
theorem e10906 [Identities X] (x y z : X) : (b (x*(y*z)) ((x*y)*z)) = (a (x*(K (y*z) x)) y z) :=
  (Eq.trans (Eq.symm (e10901 y z x)) (e10905 y z x))
theorem e10907 [Identities X] (x y z : X) : (a (x*(K (y*z) x)) y z) = (a x y z) :=
  (Eq.symm (Eq.trans (e267 x y z) (e10906 x y z)))
theorem e10908 [Identities X] (x y z : X) : (((x*y)*z)*(a z x y)) = ((x*y)*(R z x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*z)*j)) (e10907 z x y))) (e10904 x y z))
theorem e10909 [Identities X] (x y z u : X) : ((((K x y)*z)*u)*(a u z (K x (T y z)))) = ((z*(K x (T y z)))*(R u z (K x (T y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*u)*(a u z (K x (T y z))))) (e2557 z x y))) (e10908 z (K x (T y z)) u))
theorem e10910 [Identities X] (x y z u : X) : ((((K x y)*z)*u)*(a x z (K y u))) = ((z*(K x (T y z)))*(R u z (K x (T y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((((K x y)*z)*u)*j)) (e10882 u z x y))) (e10909 x y z u))
theorem e10911 [Identities X] (x y z u : X) : (s (((K x y)*z)*u) (a x z (K u y))) = ((K x y)*(z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (((K x y)*z)*u) j)) (e9065 x y z u))) (e4623 (K x y) z u))
theorem e10912 [Identities X] (x y z u : X) : ((((K x y)*z)*u)*(a x z (K y u))) = ((K x y)*(z*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10911 x y z u)) (e4622 (((K x y)*z)*u) x z u y)))
theorem e10913 [Identities X] (x y z u : X) : ((x*(K y (T z x)))*(R u x (K y (T z x)))) = ((K y z)*(x*u)) :=
  (Eq.trans (Eq.symm (e10910 y z x u)) (e10912 y z x u))
theorem e10914 [Identities X] (x y z u : X) : (((K x y)*z)*(R u z (K x (T y z)))) = ((K x y)*(z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R u z (K x (T y z))))) (e2557 z x y))) (e10913 z x y u))
theorem e10915 [Identities X] (x y z u : X) : (((K x y)*z)*(R u z (K x y))) = ((K x y)*(z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (e10872 u z x y))) (e10914 x y z u))
theorem e10916 [Identities X] (x y z u : X) : (R x y (K z u)) = (L x y (K z u)) :=
  (Eq.symm (e230 (K z u) y (R x y (K z u)) x (e10915 z u y x)))
theorem e10917 [Identities X] (x y z u : X) : (L (s x y) y (K z u)) = (s (x*(K z u)) (y*(K z u))) :=
  (Eq.trans (Eq.symm (e10916 (s x y) y z u)) (e49 x y (K z u)))
theorem e10918 [Identities X] (x y z : X) : (L (s x (y*z)) (y*z) (K z y)) = (s (x*(K z y)) (z*y)) :=
  (Eq.trans (e10917 x (y*z) z y) (congrArg (fun j : X => (s (x*(K z y)) j)) (e6 y z)))
theorem e10919 [Identities X] (x y z : X) : (s ((x*(y*z))*(K z y)) (z*y)) = (L x (y*z) (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (y*z) (K z y))) (e15 x (y*z)))) (e10918 (x*(y*z)) y z)))
theorem e10920 [Identities X] (x y z u w : X) : (s ((x*((K y (K z u))*w))*(1:X)) (w*(K y (K z u)))) = (L x ((K y (K z u))*w) (K w (K y (K z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*((K y (K z u))*w))*j) (w*(K y (K z u))))) (e10811 w y z u))) (e10919 x (K y (K z u)) w))
theorem e10921 [Identities X] (x y z u w : X) : (s (x*((K y (K z u))*w)) (w*(K y (K z u)))) = (L x ((K y (K z u))*w) (K w (K y (K z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (w*(K y (K z u))))) (e11 (x*((K y (K z u))*w))))) (e10920 x y z u w))
theorem e10922 [Identities X] (x y z u w : X) : (s (x*((K y (K z u))*w)) (w*(K y (K z u)))) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e10921 x y z u w))) (e5141 x (K y (K z u)) w))
theorem e10923 [Identities X] (x y z u : X) : (L (b x (s y (K z u))) x (K z u)) = (T (s y (x*(K z u))) x) :=
  (Eq.trans (Eq.symm (e10916 (b x (s y (K z u))) x z u)) (e1187 x y (K z u)))
theorem e10924 [Identities X] (x y z : X) : (b (K x (T y z)) z) = (s z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s z j)) (e3181 x y z))) (e10790 z x (T y z))))
theorem e10925 [Identities X] (x y z : X) : (b (T (K x y) z) z) = (s z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e2558 x y z))) (e10924 x y z))
theorem e10926 [Identities X] (x y z : X) : ((K x y)*(s z (K x y))) = (T z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e10925 x y z))) (e3799 (K x y) z))
theorem e10927 [Identities X] (x y z u : X) : (L (b x (s y (K z u))) x (K z u)) = (b ((K z u)*x) (T y (K z u))) :=
  (Eq.trans (e209 x (s y (K z u)) (K z u)) (congrArg (fun j : X => (b ((K z u)*x) j)) (e10926 z u y)))
theorem e10928 [Identities X] (x y z u : X) : (T (s x (y*(K z u))) y) = (b ((K z u)*y) (T x (K z u))) :=
  (Eq.trans (Eq.symm (e10923 y x z u)) (e10927 y x z u))
theorem e10929 [Identities X] (x y z u w : X) : (T (s x (y*(K z (K u w)))) y) = (b ((K z (K u w))*y) x) :=
  (Eq.trans (e10928 x y z (K u w)) (congrArg (fun j : X => (b ((K z (K u w))*y) j)) (e10810 x z u w)))
theorem e10930 [Identities X] (x y z u w : X) : (T (s (x*((K y (K z u))*w)) (w*(K y (K z u)))) w) = (T x ((K y (K z u))*w)) :=
  (Eq.symm (Eq.trans (e13 x ((K y (K z u))*w)) (Eq.symm (e10929 (x*((K y (K z u))*w)) w y z u))))
theorem e10931 [Identities X] (x y z u w : X) : (T x ((K y (K z u))*w)) = (T x w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j w)) (e10922 x y z u w))) (e10930 x y z u w)))
theorem e10932 [Identities X] (x y z u w : X) : (T x (y*(K z (K u w)))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2933 z y (K u w)))) (e10931 x (T z y) u w y))
theorem e10933 [Identities X] (x y z u : X) : (b (K x (K y z)) u) = ((K x (K y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e3652 y z x))) (e2524 (K y z) x u))
theorem e10934 [Identities X] (x y z u : X) : ((T x y)*z) = (x*((K x y)*u)) → (L u (K x y) x) = z :=
  fun h1 => (e230 x (K x y) z u (Eq.trans (congrArg (fun j : X => (j*z)) (Eq.symm (e2349 x y))) h1))
theorem e10935 [Identities X] (x y z : X) : ((T x y)*(L z x (K x y))) = ((K x y)*(x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L z x (K x y)))) (Eq.symm (e2563 x y)))) (e37 (K x y) x z))
theorem e10936 [Identities X] (x y z : X) : ((K x y)*(x*z)) = (x*((K x y)*z)) :=
  (Eq.symm (Eq.trans (e2560 x y z) (Eq.symm (e2577 x y z))))
theorem e10937 [Identities X] (x y z : X) : ((T x y)*(L z x (K x y))) = (x*((K x y)*z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e10935 x y z))) (e10936 x y z))
theorem e10938 [Identities X] (x y z : X) : (L x (K y z) y) = (L x y (K y z)) :=
  (e10934 y z (L x y (K y z)) x (e10937 y z x))
theorem e10939 [Identities X] (x y z : X) : (L x (s y z) (b (z*(s y z)) y)) = (L x (K (s y z) z) (s y z)) :=
  (Eq.symm (Eq.trans (e10938 x (s y z) z) (congrArg (fun j : X => (L x (s y z) j)) (Eq.symm (e1085 z y)))))
theorem e10940 [Identities X] (x y z u : X) : (L x (s y (K z u)) (b ((K z u)*(s y (K z u))) y)) = (L x (K z (K u (s y (K z u)))) (s y (K z u))) :=
  (Eq.trans (e10939 x y (K z u)) (congrArg (fun j : X => (L x j (s y (K z u)))) (Eq.symm (e2590 z u (s y (K z u))))))
theorem e10941 [Identities X] (x y z u : X) : (L x (s y (K z u)) (b ((K z u)*(s y (K z u))) y)) = (L x (K z (K u y)) (s y (K z u))) :=
  (Eq.trans (e10940 x y z u) (congrArg (fun j : X => (L x (K z j) (s y (K z u)))) (e2744 u y z)))
theorem e10942 [Identities X] (x y z u : X) : (L x (s y (K z u)) (b ((K z u)*(s y (K z u))) y)) = (L x (K y (K z u)) (s y (K z u))) :=
  (Eq.trans (e10941 x y z u) (congrArg (fun j : X => (L x j (s y (K z u)))) (e2590 z u y)))
theorem e10943 [Identities X] (x y z : X) : (L x (s y z) (b (z*(s y z)) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (s y z) j)) (Eq.symm (e1085 z y)))) (e4101 x (s y z) z))
theorem e10944 [Identities X] (x y z u : X) : (L x (K y (K z u)) (s y (K z u))) = x :=
  (Eq.trans (Eq.symm (e10942 x y z u)) (e10943 x y (K z u)))
theorem e10945 [Identities X] (x y z u : X) : (K x (T (L (b y z) y u) (u*y))) = (K x (s (u*z) (u*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (u*y)))) (Eq.symm (e209 y z u)))) (e3182 x (u*y) (u*z)))
theorem e10946 [Identities X] (x y z u w : X) : (K x (s ((s y (K z u))*w) ((s y (K z u))*(K y (K z u))))) = (K x (T (b (K y (K z u)) w) ((s y (K z u))*(K y (K z u))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j ((s y (K z u))*(K y (K z u)))))) (e10944 (b (K y (K z u)) w) y z u))) (e10945 x (K y (K z u)) w (s y (K z u)))))
theorem e10947 [Identities X] (x y z u w : X) : (K x (s ((s y (K z u))*w) ((s y (K z u))*(K y (K z u))))) = (K x (T ((K y (K z u))*w) ((s y (K z u))*(K y (K z u))))) :=
  (Eq.trans (e10946 x y z u w) (congrArg (fun j : X => (K x (T j ((s y (K z u))*(K y (K z u)))))) (e10933 y z u w)))
theorem e10948 [Identities X] (x y z u w : X) : (K x (s ((s y (K z u))*w) ((s y (K z u))*(K y (K z u))))) = (K x (T ((K y (K z u))*w) (s y (K z u)))) :=
  (Eq.trans (e10947 x y z u w) (congrArg (fun j : X => (K x j)) (e10932 ((K y (K z u))*w) (s y (K z u)) y z u)))
theorem e10949 [Identities X] (x y z u w : X) : (K x (s ((s y (K z u))*w) ((s y (K z u))*(K y (K z u))))) = (K x (b y (T (w*y) (K z u)))) :=
  (Eq.trans (e10948 x y z u w) (congrArg (fun j : X => (K x j)) (e10871 y z u w)))
theorem e10950 [Identities X] (x y z u w : X) : (K x ((K y (K z u))*w)) = (b x (T x w)) :=
  (Eq.trans (e2348 x ((K y (K z u))*w)) (congrArg (fun j : X => (b x j)) (e10931 x y z u w)))
theorem e10951 [Identities X] (x y z u w : X) : (K x ((K y (K z u))*w)) = (K x w) :=
  (Eq.symm (Eq.trans (e2348 x w) (Eq.symm (e10950 x y z u w))))
theorem e10952 [Identities X] (x y z u w : X) : (K x (b y (T z (K u w)))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e9505 y z (K u w)))) (e10951 x (b (s (b y (1:X)) (b y z)) (1:X)) u w (b y z)))
theorem e10953 [Identities X] (x y z u w : X) : (K x (s ((s y (K z u))*w) ((s y (K z u))*(K y (K z u))))) = (K x (b y (w*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e10949 x y z u w))) (e10952 x y (w*y) z u))
theorem e10954 [Identities X] (x y z u w : X) : (K x (s ((s y (K z u))*w) ((s y (K z u))*(K y (K z u))))) = (K x (T w y)) :=
  (Eq.trans (e10953 x y z u w) (congrArg (fun j : X => (K x j)) (Eq.symm (e13 w y))))
theorem e10955 [Identities X] (x y z u w : X) : (K x (s ((s y (K z u))*w) (b (K z u) y))) = (K x (T w y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s ((s y (K z u))*w) j))) (e10861 y z u))) (e10954 x y z u w))
theorem e10956 [Identities X] (x y z u w : X) : (K x (y*(K z (K u w)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2933 z y (K u w)))) (e10951 x (T z y) u w y))
theorem e10957 [Identities X] (x y z u w : X) : (K x (s y (s z (K u w)))) = (K x (s y (b (K u w) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4522 y (K u w) z))) (e10956 x (s y (b (K u w) z)) (s z (K u w)) u w))
theorem e10958 [Identities X] (x y z u w : X) : (K x (s ((s y (K z u))*w) (s y (K z u)))) = (K x (T w y)) :=
  (Eq.trans (e10957 x ((s y (K z u))*w) y z u) (e10955 x y z u w))
theorem e10959 [Identities X] (x y z u w : X) : (K x (T y (s z (K u w)))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10958 x z u w y)) (e8303 x (s z (K u w)) y)))
theorem e10960 [Identities X] (x y z u w : X) : (K x (T y (z*(K u w)))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e15 z (K u w)))) (e10959 x y (z*(K u w)) u w)))
theorem e10961 [Identities X] (x y z u w : X) : (K x (T y (s z (s u w)))) = (K x (T y (s z (b w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e4522 z w u))) (e10960 x y (s z (b w u)) (s u w) w))
theorem e10962 [Identities X] (x y z u w : X) : ((K x y)*(K x (K y (s z (s u w))))) = (K x (T y (s z (b w u)))) :=
  (Eq.trans (e3968 x y (s z (s u w))) (e10961 x y z u w))
theorem e10963 [Identities X] (x y : X) : ((R x y (s (1:X) y))*(K y (b y (1:X)))) = ((x*y)*(s (1:X) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y (s (1:X) y))*j)) (Eq.symm (e166 y)))) (e72 x y (s (1:X) y)))
theorem e10964 [Identities X] (x y : X) : (s (R x y (s (1:X) y)) (b y (1:X))) = (x*y) :=
  (e16 (x*y) (s (1:X) y) ((R x y (s (1:X) y))*(K y (b y (1:X)))) (s (R x y (s (1:X) y)) (b y (1:X))) (Eq.symm (e10963 x y)) (e4326 (R x y (s (1:X) y)) y))
theorem e10965 [Identities X] (x y z : X) : (s (T (R x y (s (1:X) y)) z) (b y (1:X))) = ((T x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (1:X)))) (e55 x z y (s (1:X) y)))) (e10964 (T x z) y))
theorem e10966 [Identities X] (x y z : X) : (b (T x y) (z*(s x z))) = ((K y x)*(K z (s x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e3194 x z))) (e3473 x y (K z (s x z))))
theorem e10967 [Identities X] (x y z u w : X) : (K x (s (T y (K z u)) w)) = (K x (s y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7417 w y (K z u)))) (e10951 x (b (s (s (1:X) w) (s y w)) (1:X)) z u (s y w)))
theorem e10968 [Identities X] (x y z u w : X) : (K x (s (T y (T z u)) w)) = (K x (s (T y z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j w))) (e2581 y z u))) (e10967 x (T y z) z u w))
theorem e10969 [Identities X] (x y z : X) : ((K (x*y) z)*(y*x)) = (T (y*x) (T z y)) :=
  (Eq.symm (Eq.trans (e2563 (y*x) (T z y)) (congrArg (fun j : X => (j*(y*x))) (e4746 y x z))))
theorem e10970 [Identities X] (x y z : X) : (T (x*(s y x)) (T z x)) = ((K y z)*(x*(s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j z)*(x*(s y x)))) (e17 y x))) (e10969 (s y x) x z)))
theorem e10971 [Identities X] (x y z : X) : ((K x y)*(z*(s x z))) = (z*(s (T x (T y z)) z)) :=
  (Eq.trans (Eq.symm (e10970 z x y)) (e2136 z x (T y z)))
theorem e10972 [Identities X] (x y z : X) : (b (T x (T y z)) ((K x y)*(z*(s x z)))) = (K z (s (T x (T y z)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (T y z)) j)) (Eq.symm (e10971 x y z)))) (e205 (T x (T y z)) z))
theorem e10973 [Identities X] (x y z u : X) : (T (((K x y)*z)*(K y x)) u) = (((K x y)*(T z u))*(K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(T j u))*(K y x))) (e9 (K x y) z))) (e2703 x y ((K x y)*z) u)))
theorem e10974 [Identities X] (x y z u w : X) : (T (((K x y)*z)*(K y x)) u) = (w*(K y x)) → ((K x y)*(T z u)) = w :=
  fun h1 => (e18 ((K x y)*(T z u)) (K y x) w (Eq.trans (Eq.symm (e10973 x y z u)) h1))
theorem e10975 [Identities X] (x y z u : X) : (T ((T x y)*(K z y)) (K y u)) = (T (x*(K z y)) (T y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y u))) (e3548 x z y))) (e2581 (x*(K z y)) y u))
theorem e10976 [Identities X] (x y z u : X) : ((T (T x y) (K y z))*(K u y)) = (T (x*(K u y)) (T y z)) :=
  (Eq.trans (Eq.symm (e2763 (T x y) u y z)) (e10975 x y u z))
theorem e10977 [Identities X] (x y z u : X) : (T (x*(K y z)) (T z u)) = ((T x (T z u))*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y z))) (e2581 x z u))) (e10976 x z u y)))
theorem e10978 [Identities X] (x y z u : X) : (T ((K x y)*z) (T x u)) = ((K x y)*(T z (T x u))) :=
  (Eq.symm (e10974 x y z (T x u) (T ((K x y)*z) (T x u)) (e10977 ((K x y)*z) y x u)))
theorem e10979 [Identities X] (x y z u : X) : (s (x*y) (T (L z (s y (T z u)) x) u)) = (x*(s y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e41 z u (s y (T z u)) x))) (e1577 x y (T z u)))
theorem e10980 [Identities X] (x y z u : X) : (s ((K x y)*z) (T x u)) = ((K x y)*(s z (T x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x y)*z) (T j u))) (e2891 x (s z (T x u)) y))) (e10979 (K x y) z x u))
theorem e10981 [Identities X] (x y z u : X) : (T ((K x y)*(s z (T x u))) (T x u)) = (b (T x u) ((K x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T x u))) (e10980 x y z u))) (e43 ((K x y)*z) (T x u)))
theorem e10982 [Identities X] (x y z u : X) : ((K x y)*(T (s z (T x u)) (T x u))) = (b (T x u) ((K x y)*z)) :=
  (Eq.trans (Eq.symm (e10978 x y (s z (T x u)) u)) (e10981 x y z u))
theorem e10983 [Identities X] (x y z u : X) : (b (T x y) ((K x z)*u)) = ((K x z)*(b (T x y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x z)*j)) (e43 u (T x y)))) (e10982 x z u y)))
theorem e10984 [Identities X] (x y z : X) : ((K x y)*(b (T x (T y z)) (z*(s x z)))) = (K z (s (T x (T y z)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10972 x y z)) (e10983 x (T y z) y (z*(s x z)))))
theorem e10985 [Identities X] (x y z : X) : ((K x y)*(b (T x (T y z)) (z*(s x z)))) = (K z (s (T x y) z)) :=
  (Eq.trans (e10984 x y z) (e10968 z x y z z))

end AimBound.Cert
