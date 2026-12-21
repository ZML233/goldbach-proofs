import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq032

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:11193. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e18396 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(s z (b u (1:X))))*(b u (1:X))) = (u*(b ((K y x)*u) z)) :=
  (Eq.symm (e12439 (u*(b ((K y x)*u) z)) (((K x y)*u)*(b u z)) (((K x y)*(s z (b u (1:X))))*(b u (1:X))) (Eq.symm (e18351 x y u z)) (e18395 x y z u)))
theorem e18397 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(K y z)) (K u (T w x))) = (s (K u w) (x*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K y z)) j)) (e10960 u w x y z))) (e15394 (x*(K y z)) u w))
theorem e18398 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(b z (K u (T w z)))) = (s (K u w) (z*(K y x))) :=
  (Eq.symm (e12526 (s (K u w) (z*(K y x))) (b (z*(K y x)) (K u (T w z))) ((K x y)*(b z (K u (T w z)))) (Eq.symm (e18397 z y x u w)) (e15463 z y x u (T w z))))
theorem e18399 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (K x y) (z*(K u w))) = ((K w u)*(s (K x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K w u)*j)) (e15394 z x y))) (e18398 w u z x y)))
theorem e18400 [Identities X] [FlexibleAll X] (x y z u : X) : (((x*y)*z)*(a z x y)) = ((x*y)*u) → (R z x y) = u :=
  fun h1 => (e13132 ((x*y)*z) (x*y) (R z x y) u (Eq.trans (congrArg (fun j : X => (((x*y)*z)*j)) (Eq.symm (e13258 z x y))) h1))
theorem e18401 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (K z u)) = (T x (a u y z)) :=
  (e18400 y (K z u) x (T x (a u y z)) (e12607 (y*(K z u)) x y z u))
theorem e18402 [Identities X] [FlexibleAll X] (x y z u w : X) : (R x y (K z u)) = w → (L x y (K z u)) = w :=
  fun h1 => (e13414 x u y z w (Eq.trans (Eq.symm (e18401 x y z u)) h1))
theorem e18403 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (x*(b y (1:X))) z) y (b y (1:X))) = (L (y*(b x z)) (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y (1:X)) x)) (e12777 y (b x z)))) (e2220 (b y (1:X)) x z y (b y (1:X)))))
theorem e18404 [Identities X] [FlexibleAll X] (x y z u : X) : (R (x*(b (K y z) u)) (b x (1:X)) (K y z)) = (L (b ((K y z)*(b x (1:X))) u) x (b x (1:X))) :=
  (Eq.symm (e12439 (L (b ((K y z)*(b x (1:X))) u) x (b x (1:X))) (L (x*(b (K y z) u)) (b x (1:X)) (K y z)) (R (x*(b (K y z) u)) (b x (1:X)) (K y z)) (e18403 (K y z) x u) (e10916 (x*(b (K y z) u)) (b x (1:X)) y z)))
theorem e18405 [Identities X] [FlexibleAll X] (x y z u : X) : (R (x*(b (K y z) u)) (b x (1:X)) (K y z)) = (L (b (s (K y z) x) u) x (b x (1:X))) :=
  (Eq.trans (e18404 x y z u) (congrArg (fun j : X => (L (b j u) x (b x (1:X)))) (e13365 y z x)))
theorem e18406 [Identities X] [FlexibleAll X] (x y z u : X) : (R (x*((K y z)*u)) (b x (1:X)) (K z y)) = (L (b (s (K z y) x) u) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*j) (b x (1:X)) (K z y))) (e2524 z y u))) (e18405 x z y u))
theorem e18407 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (s (K x y) z) u) z (b z (1:X))) = (L (z*((K y x)*u)) (b z (1:X)) (K x y)) :=
  (Eq.symm (e18402 (z*((K y x)*u)) (b z (1:X)) x y (L (b (s (K x y) z) u) z (b z (1:X))) (e18406 z y x u)))
theorem e18408 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (1:X)) (K z u)) = (L x u (K z y)) :=
  (Eq.symm (e12439 (L x u (K z y)) (L x u (K (b y (1:X)) z)) (L x (b y (1:X)) (K z u)) (Eq.symm (e15857 x u y z)) (e15516 x (b y (1:X)) z u)))
theorem e18409 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (s (K x y) z) u) z (b z (1:X))) = (L (z*((K y x)*u)) y (K x z)) :=
  (e12526 (L (b (s (K x y) z) u) z (b z (1:X))) (L (z*((K y x)*u)) (b z (1:X)) (K x y)) (L (z*((K y x)*u)) y (K x z)) (e18407 x y z u) (e18408 (z*((K y x)*u)) z x y))
theorem e18410 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) u) = (L x u (K z y)) :=
  (Eq.symm (e12439 (L x u (K z y)) (T x (a y u z)) (L x (K y z) u) (e13160 x u z y) (e16822 x y z u)))
theorem e18411 [Identities X] (x y z : X) : ((L x y z)*(T z x)) = (z*(L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e15518 z x y))) (e23 (L x y z) z))
theorem e18412 [Identities X] [FlexibleAll X] (x y z : X) : (T ((L x y z)*z) x) = (z*(L x y z)) :=
  (e12526 (T ((L x y z)*z) x) ((L x y z)*(T z x)) (z*(L x y z)) (e17916 x y z z) (e18411 x y z))
theorem e18413 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((L x (K y z) u)*u) x) = (u*(L x u (K z y))) :=
  (Eq.trans (e18412 x (K y z) u) (congrArg (fun j : X => (u*j)) (e18410 x y z u)))
theorem e18414 [Identities X] [FlexibleAll X] (x y z u : X) : (T (L (x*y) (K z u) y) x) = (y*(L x y (K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e16875 x y z u)))) (e18413 x z u y))
theorem e18415 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (x*y) x) (K z u) y) = (y*(L x y (K u z))) :=
  (e12526 (L (T (x*y) x) (K z u) y) (T (L (x*y) (K z u) y) x) (y*(L x y (K u z))) (e41 (x*y) x (K z u) y) (e18414 x y z u))
theorem e18416 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*y) (K z u) x) = (x*(L y x (K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K z u) x)) (e12464 y x))) (e18415 y x z u))
theorem e18417 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K z u)) = w → (L x u (K y z)) = w :=
  fun h1 => (e13414 x z u y w (Eq.trans (Eq.symm (e15531 x y z u)) h1))
theorem e18418 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (a y z u)) = w → (L x u (K y z)) = w :=
  fun h1 => (e18417 x y z u w (Eq.trans (e15515 x y z u) h1))
theorem e18419 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (K y z) u) = w → (L x z (K y u)) = w :=
  fun h1 => (e18418 x y u z w (Eq.trans (Eq.symm (e16822 x y z u)) h1))
theorem e18420 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(L y x (K z u))) = w → (L (x*y) z (K u x)) = w :=
  fun h1 => (e18419 (x*y) u z x w (Eq.trans (e18416 x y u z) h1))
theorem e18421 [FlexibleAll X] (x y z u : X) : (b (x*(y*x)) ((x*y)*z)) = u → (L (b x z) x (x*y)) = u :=
  fun h1 => (e12500 (x*y) x z u (Eq.trans (congrArg (fun j : X => (b j ((x*y)*z))) (e12435 x y)) h1))
theorem e18422 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (K x y) z)*(K y x)) ((b (K x y) z)*u)) = (b (b (K x y) z) ((T z (K x y))*u)) :=
  (Eq.trans (e16818 (b (K x y) z) y x u) (congrArg (fun j : X => (b (b (K x y) z) (j*u))) (Eq.symm (e12473 z (K x y)))))
theorem e18423 [Identities X] [FlexibleAll X] (x y z u : X) : (b (((K x y)*z)*(K x y)) ((b (K y x) z)*u)) = (b (b (K y x) z) ((T z (K y x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(K x y)) ((b (K y x) z)*u))) (e2524 y x z))) (e18422 y x z u))
theorem e18424 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K x y)*(z*(K x y))) ((b (K y x) z)*u)) = (b (b (K y x) z) ((T z (K y x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (K y x) z)*u))) (e12435 (K x y) z))) (e18423 x y z u))
theorem e18425 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K x y)*(z*(K x y))) (((K x y)*z)*u)) = (b (b (K y x) z) ((T z (K y x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K x y)*(z*(K x y))) (j*u))) (e2524 y x z))) (e18424 x y z u))
theorem e18426 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (K x y) z) (K x y) ((K x y)*u)) = (b (b (K y x) u) ((T u (K y x))*z)) :=
  (e18421 (K x y) u z (b (b (K y x) u) ((T u (K y x))*z)) (e18425 x y u z))
theorem e18427 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) (K y x) ((K y x)*u)) = (b (b (K x y) u) ((T u (K x y))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K y x) ((K y x)*u))) (e2524 y x z))) (e18426 y x z u))
theorem e18428 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) (K y x) ((K y x)*u)) = (b ((K y x)*u) ((T u (K x y))*z)) :=
  (Eq.trans (e18427 x y z u) (congrArg (fun j : X => (b j ((T u (K x y))*z))) (e2524 x y u)))
theorem e18429 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (((K x y)*z)*(a u w (K v5 v6))) = ((K x y)*(z*(a u w (K v5 v6)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(z*j))) (e13179 u w v5 v6 (a x z y)))) (e13158 x y z (a u w (K v5 v6)))))
theorem e18430 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x (T y z) (K u w)) = (a u w (K x y)) :=
  (Eq.symm (e13302 y z w u x (a x (T y z) (K u w)) (e15513 (T y z) w u x)))
theorem e18431 [Identities X] (x y z u w : X) : (((K x y)*((T z u)*w))*(a (K x y) (T z u) w)) = (((T (T z (K y x)) u)*(K x y))*w) :=
  (Eq.trans (e4587 (K x y) (T z u) w) (congrArg (fun j : X => (j*w)) (Eq.symm (e13910 z y x u))))
theorem e18432 [Identities X] (x y z u w : X) : (((K x y)*((T z u)*w))*(a x (T z u) (K w y))) = (((T (T z (K y x)) u)*(K x y))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*((T z u)*w))*j)) (e9065 x y (T z u) w))) (e18431 x y z u w))
theorem e18433 [Identities X] [FlexibleAll X] (x y z u w : X) : (((K x y)*((T z u)*w))*(a w y (K x z))) = (((T (T z (K y x)) u)*(K x y))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*((T z u)*w))*j)) (e18430 x z u w y))) (e18432 x y z u w))
theorem e18434 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(((T z u)*w)*(a w y (K x z)))) = (((T (T z (K y x)) u)*(K x y))*w) :=
  (e12526 ((K x y)*(((T z u)*w)*(a w y (K x z)))) (((K x y)*((T z u)*w))*(a w y (K x z))) (((T (T z (K y x)) u)*(K x y))*w) (Eq.symm (e18429 x y ((T z u)*w) w y x z)) (e18433 x y z u w))
theorem e18435 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*((T z u)*(T w (a z y x)))) = (((T (T z (K y x)) u)*(K x y))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e12607 (T z u) w y x z))) (e18434 x y z u w))
theorem e18436 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*((T z u)*(T w (a z y x)))) = (((K x y)*(T z u))*w) :=
  (Eq.trans (e18435 x y z u w) (congrArg (fun j : X => (j*w)) (e13910 z y x u)))
theorem e18437 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K w y))) = (x*(T y (a w u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e9066 w u y z))) (e12606 x y w u z))
theorem e18438 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x y (K z u)) = w → (a x y (K ((K v5 v6)*z) u)) = w :=
  fun h1 => (e13295 u y x ((K v5 v6)*z) w (Eq.trans (e14592 u y x v5 v6 z) h1))
theorem e18439 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K ((K z u)*w) v5)) = (a x v5 (K y w)) :=
  (e18438 x y w v5 (a x v5 (K y w)) z u (e15583 x y w v5))
theorem e18440 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (((K y z)*x)*((K x u)*w))) = (b ((K z y)*x) ((T x u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K z y)*x) j)) (e2560 x u w))) (e16815 z y x ((K x u)*w))))
theorem e18441 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (((K y z)*(x*((K x u)*w)))*(a (K y z) x ((K x u)*w)))) = (b ((K z y)*x) ((T x u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e4587 (K y z) x ((K x u)*w))))) (e18440 x y z u w))
theorem e18442 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (((K y z)*((T x u)*w))*(a (K y z) x ((K x u)*w)))) = (b ((K z y)*x) ((T x u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (((K y z)*j)*(a (K y z) x ((K x u)*w))))) (e2560 x u w))) (e18441 x y z u w))
theorem e18443 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (((K y z)*((T x u)*w))*(a y x (K ((K x u)*w) z)))) = (b ((K z y)*x) ((T x u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (((K y z)*((T x u)*w))*j))) (e9065 y z x ((K x u)*w)))) (e18442 x y z u w))
theorem e18444 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (((K y z)*((T x u)*w))*(a y z (K x w)))) = (b ((K z y)*x) ((T x u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (((K y z)*((T x u)*w))*j))) (e18439 y x x u w z))) (e18443 x y z u w))
theorem e18445 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x ((K y z)*(((T x u)*w)*(a y z (K x w))))) = (b ((K z y)*x) ((T x u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e18429 y z ((T x u)*w) y z x w))) (e18444 x y z u w))
theorem e18446 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x ((K y z)*((T x u)*(T w (a x z y))))) = (b ((K z y)*x) ((T x u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((K y z)*j))) (e18437 (T x u) w y z x))) (e18445 x y z u w))
theorem e18447 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((K x y)*z) ((T z u)*w)) = (b z (((K y x)*(T z u))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b z j)) (e18436 y x z u w))) (e18446 z y x u w)))
theorem e18448 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) (K y x) ((K y x)*u)) = (b u (((K x y)*(T u (K x y)))*z)) :=
  (e12526 (L ((K x y)*z) (K y x) ((K y x)*u)) (b ((K y x)*u) ((T u (K x y))*z)) (b u (((K x y)*(T u (K x y)))*z)) (e18428 x y z u) (e18447 y x u (K x y) z))
theorem e18449 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) (K y x) ((K y x)*u)) = (b u ((u*(K x y))*z)) :=
  (Eq.trans (e18448 x y z u) (congrArg (fun j : X => (b u (j*z))) (e23 (K x y) u)))
theorem e18450 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) x (K y ((K y x)*u))) = (b u ((u*(K x y))*z)) :=
  (Eq.symm (e12526 (b u ((u*(K x y))*z)) (L ((K x y)*z) (K y x) ((K y x)*u)) (L ((K x y)*z) x (K y ((K y x)*u))) (Eq.symm (e18449 x y z u)) (e16823 ((K x y)*z) y x ((K y x)*u))))
theorem e18451 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*z) x (K y u)) = (b u ((u*(K x y))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((K x y)*z) x j)) (e12979 y x u))) (e18450 x y z u))
theorem e18452 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(L ((K y z)*u) y (K z x))) = ((x*(K y z))*u) :=
  (e12642 x ((x*(K y z))*u) (L ((K y z)*u) y (K z x)) (Eq.symm (e18451 y z u x)))
theorem e18453 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(L ((K y z)*u) x (K y z))) = ((x*(K y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e15516 ((K y z)*u) y z x))) (e18452 x y z u))
theorem e18454 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*((K y z)*u)) y (K z x)) = ((x*(K y z))*u) :=
  (e18420 x ((K y z)*u) y z ((x*(K y z))*u) (e18453 x y z u))
theorem e18455 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (s (K x y) z) u) z (b z (1:X))) = ((z*(K y x))*u) :=
  (e12526 (L (b (s (K x y) z) u) z (b z (1:X))) (L (z*((K y x)*u)) y (K x z)) ((z*(K y x))*u) (e18409 x y z u) (e18454 z y x u))
theorem e18456 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(b (s (K y z) x) u)) = (b x ((x*(K z y))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e18455 y z x u))) (e12703 x (b (s (K y z) x) u))))
theorem e18457 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (s x (K y z)) (1:X))*(b (s (K z y) (s x (K y z))) u)) = (b (s x (K y z)) (x*u)) :=
  (Eq.trans (e18456 (s x (K y z)) z y u) (congrArg (fun j : X => (b (s x (K y z)) (j*u))) (e17 x (K y z))))
theorem e18458 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) z)*(b (s (K y x) (s z (K x y))) u)) = (b (s z (K x y)) (z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (s (K y x) (s z (K x y))) u))) (e15453 z x y))) (e18457 z x y u))
theorem e18459 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) z)*(b (s (K y x) (z*(K y x))) u)) = (b (s z (K x y)) (z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) z)*(b (s (K y x) j) u))) (e2795 z x y))) (e18458 x y z u))
theorem e18460 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) z)*(b ((K x y)*(s (K y x) z)) u)) = (b (s z (K x y)) (z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) z)*(b j u))) (e18399 y x z y x))) (e18459 x y z u))
theorem e18461 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) z)*(b (b z (1:X)) u)) = (b (s z (K x y)) (z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) z)*(b j u))) (e13366 x y z))) (e18460 x y z u))
theorem e18462 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(b y (K z u))) (1:X)) = w → (((K u z)*y)*(b x (1:X))) = w :=
  fun h1 => (e17110 x ((K u z)*y) w (Eq.trans (congrArg (fun j : X => (b (x*j) (1:X))) (e13860 u z y)) h1))
theorem e18463 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (b x (1:X)) (b (b y (1:X)) (1:X)))*(b (b y (1:X)) (K z u))) = ((b y (1:X))*((b (s x y) (1:X))*(K z u))) :=
  (Eq.trans (e18387 (b x (1:X)) (b y (1:X)) z u) (congrArg (fun j : X => ((b y (1:X))*(j*(K z u)))) (e13112 y x)))
theorem e18464 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (b x (1:X)) y)*(b (b y (1:X)) (K z u))) = ((b y (1:X))*((b (s x y) (1:X))*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (b x (1:X)) j)*(b (b y (1:X)) (K z u)))) (e12437 y))) (e18463 x y z u))
theorem e18465 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((b (s y x) (1:X))*(K z u))) = ((s (b y (1:X)) x)*(x*(K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (b y (1:X)) x)*j)) (e18192 x z u))) (e18464 y x z u)))
theorem e18466 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (b x (1:X)) y)*(y*(K z u))) = ((b y (1:X))*(b (s x y) (K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (1:X))*j)) (e13812 (s x y) z u))) (e18465 y x z u)))
theorem e18467 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*(b (s y x) (K z u))) (1:X)) = ((s (K u z) x)*(b (s (b y (1:X)) x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e18466 y x z u))) (e18353 (s (b y (1:X)) x) x z u))
theorem e18468 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*(b (s y x) (K z u))) (1:X)) = ((s (K u z) x)*(b (b x (1:X)) y)) :=
  (Eq.trans (e18467 x y z u) (congrArg (fun j : X => ((s (K u z) x)*j)) (e17040 y x)))
theorem e18469 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(s z u))*(b (b u (1:X)) (1:X))) = ((s (K x y) u)*(b (b u (1:X)) z)) :=
  (e18462 (b u (1:X)) (s z u) y x ((s (K x y) u)*(b (b u (1:X)) z)) (e18468 u z y x))
theorem e18470 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (K x y) z)*(b (b z (1:X)) u)) = (((K x y)*(s u z))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(s u z))*j)) (e12437 z))) (e18469 x y u z)))
theorem e18471 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x (K y z)) (x*u)) = (((K y z)*(s u x))*x) :=
  (e12526 (b (s x (K y z)) (x*u)) ((s (K y z) x)*(b (b x (1:X)) u)) (((K y z)*(s u x))*x) (Eq.symm (e18461 y z x u)) (e18470 y z x u))
theorem e18472 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(K y z)) (x*u)) = (((K z y)*(s u x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*u))) (e2795 x z y))) (e18471 x z y u))
theorem e18473 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((x*(K y z))*u)) = (((K y z)*(s u x))*x) :=
  (e12526 (b x ((x*(K y z))*u)) (b (x*(K z y)) (x*u)) (((K y z)*(s u x))*x) (Eq.symm (e16818 x z y u)) (e18472 x z y u))
theorem e18474 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (((K x y)*(s z u))*u) w u) = (a ((u*(K x y))*z) w u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w u)) (e18473 u x y z))) (e17294 u ((u*(K x y))*z) w))
theorem e18475 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (((b x (1:X))*(K y z))*u) w (b x (1:X))) = (a (x*(b ((K z y)*x) u)) w (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w (b x (1:X)))) (e18396 y z u x))) (e18474 y z u (b x (1:X)) w)))
theorem e18476 [Identities X] [FlexibleAll X] (x y z u : X) : (a (((b x (1:X))*(K y z))*u) x (b x (1:X))) = (a (b ((K z y)*x) u) x (b x (1:X))) :=
  (Eq.symm (e12439 (a (b ((K z y)*x) u) x (b x (1:X))) (a (x*(b ((K z y)*x) u)) x (b x (1:X))) (a (((b x (1:X))*(K y z))*u) x (b x (1:X))) (Eq.symm (e17563 x (b ((K z y)*x) u))) (e18475 x y z u x)))
theorem e18477 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b ((K x y)*z) u) z (b z (1:X))) = (a ((b z (K y x))*u) z (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (j*u) z (b z (1:X)))) (e13812 z y x))) (e18476 z y x u)))
theorem e18478 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x ((K y z)*u)) x (b x (1:X))) = (a ((b x (K y z))*u) x (b x (1:X))) :=
  (e12526 (a (b x ((K y z)*u)) x (b x (1:X))) (a (b ((K z y)*x) u) x (b x (1:X))) (a ((b x (K y z))*u) x (b x (1:X))) (Eq.symm (e18321 z y x u x)) (e18477 z y x u))
theorem e18479 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((b x (K y z))*u) x (b x (1:X))) = (a ((K y z)*u) x (b x (1:X))) :=
  (Eq.symm (e18319 x ((K y z)*u) (a ((b x (K y z))*u) x (b x (1:X))) (e18478 x y z u)))
theorem e18480 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x y)*(b z u)) x (K y z)) = (b (z*(K y x)) u) :=
  (Eq.symm (e12526 (b (z*(K y x)) u) (L ((K x y)*(b z u)) (K y x) z) (L ((K x y)*(b z u)) x (K y z)) (Eq.symm (e5408 x y z u)) (e16823 ((K x y)*(b z u)) y x z)))
theorem e18481 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b (x*(K y z)) u) w (b w (1:X))) = (a ((K z y)*(b x u)) w (b w (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w (b w (1:X)))) (e18480 z y x u))) (e18320 ((K z y)*(b x u)) z y x w))
theorem e18482 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*(K y z)) u) x (b x (1:X))) = (a ((b x (K z y))*u) x (b x (1:X))) :=
  (e17657 (K y z) x u (a ((b x (K z y))*u) x (b x (1:X))) (e18477 y z x u))
theorem e18483 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((b x (K y z))*u) x (b x (1:X))) = (a ((K y z)*(b x u)) x (b x (1:X))) :=
  (Eq.symm (e12526 (a ((K y z)*(b x u)) x (b x (1:X))) (a (b (x*(K z y)) u) x (b x (1:X))) (a ((b x (K y z))*u) x (b x (1:X))) (Eq.symm (e18481 x z y u x)) (e18482 x z y u)))
theorem e18484 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((K x y)*(b z u)) z (b z (1:X))) = (a ((K x y)*u) z (b z (1:X))) :=
  (Eq.symm (e12526 (a ((K x y)*u) z (b z (1:X))) (a ((b z (K x y))*u) z (b z (1:X))) (a ((K x y)*(b z u)) z (b z (1:X))) (Eq.symm (e18479 z x y u)) (e18483 z x y u)))
theorem e18485 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((K x y)*z) u (b u (1:X))) = (a u u ((K x y)*(b u z))) :=
  (Eq.symm (e17430 ((K x y)*(b u z)) u (a ((K x y)*z) u (b u (1:X))) (e18484 x y u z)))
theorem e18486 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x ((K y z)*(b x u))) = w → (a x x ((K y z)*u)) = w :=
  fun h1 => (e17430 ((K y z)*u) x w (Eq.trans (e18485 y z u x) h1))
theorem e18487 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x (y*(K z u)) (s (K u z) y)) = w → (a (y*(K z u)) (y*(K z u)) x) = w :=
  fun h1 => (e17430 x (y*(K z u)) w (Eq.trans (congrArg (fun j : X => (a x (y*(K z u)) j)) (e15454 y z u)) h1))
theorem e18488 [Identities X] [FlexibleAll X] (x y z : X) : (T (s (K x y) z) (K y x)) = (b z (K x y)) :=
  (Eq.symm (e15704 (K x y) z (T (s (K x y) z) (K y x)) (e2623 (s (K x y) z) x y)))
theorem e18489 [Identities X] [FlexibleAll X] (x y z : X) : (a x (T y z) (T (b y (1:X)) z)) = (a x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) j)) (Eq.symm (e13229 y z)))) (e17653 x y z))
theorem e18490 [Identities X] [FlexibleAll X] (x y z u : X) : (a x ((K y z)*u) (T (b (u*(K y z)) (1:X)) (K y z))) = (a x (u*(K y z)) (b (u*(K y z)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (T (b (u*(K y z)) (1:X)) (K y z)))) (e3617 u y z))) (e18489 x (u*(K y z)) (K y z)))
theorem e18491 [Identities X] [FlexibleAll X] (x y z u : X) : (a x ((K y z)*u) (T (s (K z y) u) (K y z))) = (a x (u*(K y z)) (b (u*(K y z)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x ((K y z)*u) (T j (K y z)))) (e15454 u y z))) (e18490 x y z u))
theorem e18492 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (y*(K z u)) (b (y*(K z u)) (1:X))) = (a x ((K z u)*y) (b y (K u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x ((K z u)*y) j)) (e18488 u z y))) (e18491 x z u y)))
theorem e18493 [Identities X] [FlexibleAll X] (x y z u : X) : (a x ((K y z)*u) (b u (K z y))) = (a x (u*(K y z)) (s (K z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (u*(K y z)) j)) (e15454 u y z))) (e18492 x u y z)))
theorem e18494 [Identities X] [FlexibleAll X] (x y z u w : X) : (a ((b x (K y z))*u) x (b x (1:X))) = w → (a ((K y z)*u) x (b x (1:X))) = w :=
  fun h1 => (e18319 x ((K y z)*u) w (Eq.trans (e18478 x y z u) h1))
theorem e18495 [Identities X] [FlexibleAll X] (x y : X) : (a (b (b x (1:X)) y) x (b x (1:X))) = (b (b x (b (b x (1:X)) y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (b (b x (1:X)) y)) j)) (e3 (b x (1:X)) y))) (e17015 x (b (b x (1:X)) y))))
theorem e18496 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (b x (1:X)) y)) y) = (a y x (b x (1:X))) :=
  (e12526 (b (b x (b (b x (1:X)) y)) y) (a (b (b x (1:X)) y) x (b x (1:X))) (a y x (b x (1:X))) (Eq.symm (e18495 x y)) (e17294 (b x (1:X)) y x))
theorem e18497 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (((K y z)*(s u (b x (1:X))))*(b x (1:X)))) (((b x (1:X))*(K y z))*u)) = (a (((b x (1:X))*(K y z))*u) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) (((b x (1:X))*(K y z))*u))) (e18473 (b x (1:X)) y z u))) (e18496 x (((b x (1:X))*(K y z))*u)))
theorem e18498 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (x*(b ((K y z)*x) u))) (((b x (1:X))*(K z y))*u)) = (a (((b x (1:X))*(K z y))*u) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) (((b x (1:X))*(K z y))*u))) (e18396 z y u x))) (e18497 x z y u))
theorem e18499 [Identities X] [FlexibleAll X] (x y z u : X) : (a (((b x (1:X))*(K y z))*u) x (b x (1:X))) = (b (b ((K z y)*x) u) (((b x (1:X))*(K y z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((b x (1:X))*(K y z))*u))) (e9 x (b ((K z y)*x) u)))) (e18498 x z y u)))
theorem e18500 [Identities X] [FlexibleAll X] (x y : X) : (a (s (1:X) x) (b (s (1:X) x) (1:X)) y) = (a (s (1:X) x) x (b (s (1:X) x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (s (1:X) x) j (b (s (1:X) x) y))) (e97 (1:X) x))) (e17602 (s (1:X) x) y)))
theorem e18501 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) x (b (s (1:X) x) y)) = (a (s (1:X) x) (b (s (1:X) x) (1:X)) y) :=
  (e12439 (a (b x (1:X)) x (b (s (1:X) x) y)) (a (s (1:X) x) x (b (s (1:X) x) y)) (a (s (1:X) x) (b (s (1:X) x) (1:X)) y) (Eq.symm (e11410 x x (b (s (1:X) x) y))) (e18500 x y))
theorem e18502 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) x (b (b x (1:X)) y)) = (a (s (1:X) x) (b (s (1:X) x) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) x (b j y))) (e12528 x))) (e18501 x y))
theorem e18503 [Identities X] [FlexibleAll X] (x y : X) : (a (s (1:X) x) (b (s (1:X) x) (1:X)) y) = (a x (b x (1:X)) (b (b x (1:X)) y)) :=
  (Eq.symm (e17185 x (b (b x (1:X)) y) (a (s (1:X) x) (b (s (1:X) x) (1:X)) y) (e18502 x y)))
theorem e18504 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b (s (1:X) x) (1:X)) y) = (a x (b x (1:X)) (b (b x (1:X)) y)) :=
  (e12526 (a (b x (1:X)) (b (s (1:X) x) (1:X)) y) (a (s (1:X) x) (b (s (1:X) x) (1:X)) y) (a x (b x (1:X)) (b (b x (1:X)) y)) (Eq.symm (e11410 x (b (s (1:X) x) (1:X)) y)) (e18503 x y))
theorem e18505 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (b (b x (1:X)) y)) = (a (b x (1:X)) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) j y)) (e97 (1:X) x))) (e18504 x y)))
theorem e18506 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b (b x (1:X)) y)) = z → (a x (b x (1:X)) y) = z :=
  fun h1 => (e17185 x y z (Eq.trans (Eq.symm (e18505 x y)) h1))
theorem e18507 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (s y z)) = (a x (b x (1:X)) (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) j)) (e43 y z))) (e17068 x (s y z) z)))
theorem e18508 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (s x y) z (b z (1:X))) (s x y)) = (a z (b z (1:X)) (b y x)) :=
  (e12526 (b (L (s x y) z (b z (1:X))) (s x y)) (a z (b z (1:X)) (s x y)) (a z (b z (1:X)) (b y x)) (e12734 (s x y) z) (e18507 z x y))
theorem e18509 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (b (b x (1:X)) y)) = (b (y*x) (s y (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s y (b x (1:X))))) (e13369 y x))) (e18508 y (b x (1:X)) x)))
theorem e18510 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (s x (b y (1:X)))) = (a y (b y (1:X)) x) :=
  (Eq.symm (e18506 y x (b (x*y) (s x (b y (1:X)))) (e18509 y x)))
theorem e18511 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(a y (b y (1:X)) x)) = (s x (b y (1:X))) :=
  (e12642 (x*y) (s x (b y (1:X))) (a y (b y (1:X)) x) (e18510 x y))
theorem e18512 [Identities X] [FlexibleAll X] (x y : X) : (((b x (1:X))*y)*(a y (b y (1:X)) (b x (1:X)))) = (b (b y x) (1:X)) :=
  (e12526 (((b x (1:X))*y)*(a y (b y (1:X)) (b x (1:X)))) (s (b x (1:X)) (b y (1:X))) (b (b y x) (1:X)) (e18511 (b x (1:X)) y) (e17221 x y))
theorem e18513 [Identities X] [FlexibleAll X] (x y : X) : (((b x (1:X))*y)*(a x y (b y (1:X)))) = (b (b y x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*y)*j)) (e17186 y x))) (e18512 x y))
theorem e18514 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*y) (b (b y x) (1:X))) = (a x y (b y (1:X))) :=
  (e117 ((b x (1:X))*y) (a x y (b y (1:X))) (b (b y x) (1:X)) (e18513 x y))
theorem e18515 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (K y z))*u) (1:X)) = ((b u (1:X))*((K z y)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*u) (1:X))) (e13860 z y x))) (e13108 ((K z y)*x) u))
theorem e18516 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (b (s (K x y) (b z (1:X))) u) (1:X)) z (b (b (b z (1:X)) (1:X)) (1:X))) = (b (((b z (1:X))*(K y x))*u) (1:X)) :=
  (Eq.trans (e17433 (b (s (K x y) (b z (1:X))) u) z (b (b z (1:X)) (1:X))) (congrArg (fun j : X => (b j (1:X))) (e18455 x y (b z (1:X)) u)))
theorem e18517 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (b (s (K x y) (b z (1:X))) u) (1:X)) z (b (b (b z (1:X)) (1:X)) (1:X))) = (b ((b z (K y x))*u) (1:X)) :=
  (Eq.trans (e18516 x y z u) (congrArg (fun j : X => (b (j*u) (1:X))) (e13812 z y x)))
theorem e18518 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (b (s (K x y) (b z (1:X))) u) (1:X)) z (b (b (b z (1:X)) (1:X)) (1:X))) = ((b u (1:X))*((K x y)*z)) :=
  (Eq.symm (e12439 ((b u (1:X))*((K x y)*z)) (b ((b z (K y x))*u) (1:X)) (R (b (b (s (K x y) (b z (1:X))) u) (1:X)) z (b (b (b z (1:X)) (1:X)) (1:X))) (Eq.symm (e18515 z y x u)) (e18517 x y z u)))
theorem e18519 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (b ((K x y)*z) u) (1:X)) z (b (b (b z (1:X)) (1:X)) (1:X))) = ((b u (1:X))*((K x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (b (b j u) (1:X)) z (b (b (b z (1:X)) (1:X)) (1:X)))) (e15452 x y z))) (e18518 x y z u))
theorem e18520 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (b ((K x y)*z) u) (1:X)) z (b z (1:X))) = ((b u (1:X))*((K x y)*z)) :=
  (e12526 (R (b (b ((K x y)*z) u) (1:X)) z (b z (1:X))) (R (b (b ((K x y)*z) u) (1:X)) z (b (b (b z (1:X)) (1:X)) (1:X))) ((b u (1:X))*((K x y)*z)) (Eq.symm (e4693 (b (b ((K x y)*z) u) (1:X)) z (b z (1:X)))) (e18519 x y z u))
theorem e18521 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(R (b x (1:X)) y z)) (1:X)) = (b (R (b x (1:X)) y z) (b x (1:X))) :=
  (Eq.symm (e12526 (b (R (b x (1:X)) y z) (b x (1:X))) ((b (R (b x (1:X)) y z) (1:X))*(b x (1:X))) (b (x*(R (b x (1:X)) y z)) (1:X)) (Eq.symm (e12823 (b x (1:X)) y z)) (e13109 (R (b x (1:X)) y z) x)))
theorem e18522 [Identities X] [FlexibleAll X] (x y z : X) : (b (R (b x (1:X)) y z) (b x (1:X))) = (b x (L x (b y (1:X)) (b z (1:X)))) :=
  (e12526 (b (R (b x (1:X)) y z) (b x (1:X))) (b (x*(R (b x (1:X)) y z)) (1:X)) (b x (L x (b y (1:X)) (b z (1:X)))) (Eq.symm (e18521 x y z)) (e17445 x y z))
theorem e18523 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (b (b (s (K x y) (b z (1:X))) u) (1:X)) z (b z (1:X))) (b (b (s (K x y) (b z (1:X))) u) (1:X))) = (b (b (s (K x y) (b z (1:X))) u) (((b z (1:X))*(K y x))*u)) :=
  (Eq.trans (e18522 (b (s (K x y) (b z (1:X))) u) z (b z (1:X))) (congrArg (fun j : X => (b (b (s (K x y) (b z (1:X))) u) j)) (e18455 x y (b z (1:X)) u)))
theorem e18524 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (b (b ((K x y)*z) u) (1:X)) z (b z (1:X))) (b (b (s (K x y) (b z (1:X))) u) (1:X))) = (b (b (s (K x y) (b z (1:X))) u) (((b z (1:X))*(K y x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (b (b j u) (1:X)) z (b z (1:X))) (b (b (s (K x y) (b z (1:X))) u) (1:X)))) (e15452 x y z))) (e18523 x y z u))
theorem e18525 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*((K y z)*u)) (b (b (s (K y z) (b u (1:X))) x) (1:X))) = (b (b (s (K y z) (b u (1:X))) x) (((b u (1:X))*(K z y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (b (s (K y z) (b u (1:X))) x) (1:X)))) (e18520 y z u x))) (e18524 y z u x))
theorem e18526 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (s (K x y) (b z (1:X))) u) (((b z (1:X))*(K y x))*u)) = (b ((b u (1:X))*((K x y)*z)) (b (b ((K x y)*z) u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b u (1:X))*((K x y)*z)) (b (b j u) (1:X)))) (e15452 x y z))) (e18525 u x y z)))
theorem e18527 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (s (K x y) (b z (1:X))) u) (((b z (1:X))*(K y x))*u)) = (a u ((K x y)*z) (b ((K x y)*z) (1:X))) :=
  (Eq.symm (e12439 (a u ((K x y)*z) (b ((K x y)*z) (1:X))) (b ((b u (1:X))*((K x y)*z)) (b (b ((K x y)*z) u) (1:X))) (b (b (s (K x y) (b z (1:X))) u) (((b z (1:X))*(K y x))*u)) (Eq.symm (e18514 u ((K x y)*z))) (e18526 x y z u)))
theorem e18528 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (s (K x y) (b z (1:X))) u) (((b z (1:X))*(K y x))*u)) = (a u ((K x y)*z) (b z (K y x))) :=
  (Eq.trans (e18527 x y z u) (congrArg (fun j : X => (a u ((K x y)*z) j)) (e13860 x y z)))
theorem e18529 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b ((K x y)*z) u) (((b z (1:X))*(K y x))*u)) = (a u ((K x y)*z) (b z (K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j u) (((b z (1:X))*(K y x))*u))) (e15452 x y z))) (e18528 x y z u))
theorem e18530 [Identities X] [FlexibleAll X] (x y z u : X) : (a (((b x (1:X))*(K y z))*u) x (b x (1:X))) = (a u ((K z y)*x) (b x (K y z))) :=
  (e12526 (a (((b x (1:X))*(K y z))*u) x (b x (1:X))) (b (b ((K z y)*x) u) (((b x (1:X))*(K y z))*u)) (a u ((K z y)*x) (b x (K y z))) (e18499 x y z u) (e18529 z y x u))
theorem e18531 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((b x (K y z))*u) x (b x (1:X))) = (a u ((K z y)*x) (b x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (j*u) x (b x (1:X)))) (e13812 x y z))) (e18530 x y z u))
theorem e18532 [Identities X] [FlexibleAll X] (x y z u : X) : (a x ((K y z)*u) (b u (K z y))) = (a ((K z y)*x) u (b u (1:X))) :=
  (Eq.symm (e18494 u z y x (a x ((K y z)*u) (b u (K z y))) (e18531 u z y x)))
theorem e18533 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (y*(K z u)) (s (K u z) y)) = (a ((K u z)*x) y (b y (1:X))) :=
  (e12526 (a x (y*(K z u)) (s (K u z) y)) (a x ((K z u)*y) (b y (K u z))) (a ((K u z)*x) y (b y (1:X))) (Eq.symm (e18493 x z u y)) (e18532 x z u y))
theorem e18534 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (y*(K z u)) (s (K u z) y)) = (a y y ((K u z)*x)) :=
  (Eq.symm (e12439 (a y y ((K u z)*x)) (a ((K u z)*x) y (b y (1:X))) (a x (y*(K z u)) (s (K u z) y)) (Eq.symm (e17036 ((K u z)*x) y)) (e18533 x y z u)))
theorem e18535 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*(K y z)) (x*(K y z)) u) = (a x x ((K z y)*u)) :=
  (e18487 u x y z (a x x ((K z y)*u)) (e18534 u x y z))
theorem e18536 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (L y z (K u w))) = (a x x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (Eq.symm (e13160 y z u w)))) (e17072 x y (a w z u)))
theorem e18537 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (b (y*(K z u)) w)) = (a x x ((K u z)*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e18480 u z y w))) (e18536 x ((K u z)*(b y w)) u z y))
theorem e18538 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x ((K y z)*(b (u*(K y z)) w))) = (a x x (b u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (b j w))) (e2474 u y z))) (e18537 x (u*(K y z)) z y w)))
theorem e18539 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x ((K y z)*(b x u))) = (a x x ((K y z)*u)) :=
  (Eq.symm (e17430 ((K y z)*u) x (a x x ((K y z)*(b x u))) (e18485 y z u x)))
theorem e18540 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x ((K y z)*(x*u))) = (a x x ((K y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x ((K y z)*j))) (e9 x u))) (e18539 x y z (x*u))))
theorem e18541 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(K y z))*(b x u)) = (x*(b (x*(K z y)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18480 y z x u))) (e18452 x y z (b x u))))
theorem e18542 [Identities X] [FlexibleAll X] (x y : X) : (a x x (x*y)) = (a x x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e9 x y))) (e17770 x (x*y))))
theorem e18543 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*(K y z)) (x*(K y z)) (x*(b (x*(K z y)) u))) = (a (x*(K y z)) (x*(K y z)) (b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (x*(K y z)) (x*(K y z)) j)) (e18541 x y z u))) (e18542 (x*(K y z)) (b x u)))
theorem e18544 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x ((K y z)*(x*(b (x*(K y z)) u)))) = (a (x*(K z y)) (x*(K z y)) (b x u)) :=
  (Eq.symm (e12526 (a (x*(K z y)) (x*(K z y)) (b x u)) (a (x*(K z y)) (x*(K z y)) (x*(b (x*(K y z)) u))) (a x x ((K y z)*(x*(b (x*(K y z)) u)))) (Eq.symm (e18543 x z y u)) (e18535 x z y (x*(b (x*(K y z)) u)))))
theorem e18545 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*(K y z)) (x*(K y z)) (b x u)) = (a x x ((K z y)*(b (x*(K z y)) u))) :=
  (Eq.symm (e12526 (a x x ((K z y)*(b (x*(K z y)) u))) (a x x ((K z y)*(x*(b (x*(K z y)) u)))) (a (x*(K y z)) (x*(K y z)) (b x u)) (Eq.symm (e18540 x z y (b (x*(K z y)) u))) (e18544 x z y u)))
theorem e18546 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*(K y z)) (x*(K y z)) (b x u)) = (a x x (b x u)) :=
  (Eq.symm (e12439 (a x x (b x u)) (a x x ((K z y)*(b (x*(K z y)) u))) (a (x*(K y z)) (x*(K y z)) (b x u)) (Eq.symm (e18538 x z y x u)) (e18545 x y z u)))
theorem e18547 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*(K y z)) (x*(K y z)) (b x u)) = (a x x u) :=
  (Eq.symm (e12439 (a x x u) (a x x (b x u)) (a (x*(K y z)) (x*(K y z)) (b x u)) (Eq.symm (e17770 x u)) (e18546 x y z u)))
theorem e18548 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x ((K y z)*(b x u))) = (a x x u) :=
  (e12526 (a x x ((K y z)*(b x u))) (a (x*(K z y)) (x*(K z y)) (b x u)) (a x x u) (Eq.symm (e18535 x z y (b x u))) (e18547 x z y u))
theorem e18549 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x ((K y z)*u)) = (a x x u) :=
  (e18486 x y z u (a x x u) (e18548 x y z u))
theorem e18550 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (y*(K z u))) = (a x x y) :=
  (e18318 x z u (1:X) y (a x x y) (e18549 x z (T u (1:X)) y))
theorem e18551 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L (x*(K y z)) u w) v5 v5) = (b (L (a v5 v5 x) u w) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j u w) (1:X))) (e18550 v5 x y z))) (e17853 v5 (x*(K y z)) u w)))
theorem e18552 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L (x*(K y z)) u w) v5 v5) = (a (L x u w) v5 v5) :=
  (Eq.symm (e12439 (a (L x u w) v5 v5) (b (L (a v5 v5 x) u w) (1:X)) (a (L (x*(K y z)) u w) v5 v5) (Eq.symm (e17853 v5 x u w)) (e18551 x y z u w v5)))
theorem e18553 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x (L (b y (K z u)) w v5)) = (a (L y w v5) x x) :=
  (e18306 y u z w v5 x (a (L y w v5) x x) (e18552 y u z w v5 x))
theorem e18554 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (R (s y z) u w)) = (a x x (R (b z y) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e133 y z u w))) (e17072 x (R (s y z) u w) z)))
theorem e18555 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R (b y (1:X)) z u)) = (a x x (b (R y z u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e13124 y z u))) (e17619 x (b y (1:X)) z u)))
theorem e18556 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R (b y (1:X)) z u)) = (a (R y z u) x x) :=
  (e12526 (a x x (R (b y (1:X)) z u)) (a x x (b (R y z u) (1:X))) (a (R y z u) x x) (e18555 x y z u) (e17488 x (R y z u)))
theorem e18557 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (R (x*(K y z)) u w) v5 v5) = (a v5 v5 (R (s (K z y) x) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a v5 v5 (R j u w))) (e15454 x y z))) (e18556 v5 (x*(K y z)) u w)))
theorem e18558 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (R (x*(K y z)) u w) v5 v5) = (a v5 v5 (R (b x (K z y)) u w)) :=
  (Eq.symm (e12439 (a v5 v5 (R (b x (K z y)) u w)) (a v5 v5 (R (s (K z y) x) u w)) (a (R (x*(K y z)) u w) v5 v5) (Eq.symm (e18554 v5 (K z y) x u w)) (e18557 x y z u w v5)))
theorem e18559 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (a x x y) z u) (1:X)) = (a (R y z u) x x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17620 x y z u))) (e17489 x (R y z u)))
theorem e18560 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (R (x*(K y z)) u w) v5 v5) = (b (R (a v5 v5 x) u w) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j u w) (1:X))) (e18550 v5 x y z))) (e18559 v5 (x*(K y z)) u w)))
theorem e18561 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (R (x*(K y z)) u w) v5 v5) = (a (R x u w) v5 v5) :=
  (Eq.symm (e12439 (a (R x u w) v5 v5) (b (R (a v5 v5 x) u w) (1:X)) (a (R (x*(K y z)) u w) v5 v5) (Eq.symm (e18559 v5 x u w)) (e18560 x y z u w v5)))
theorem e18562 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x (R (b y (K z u)) w v5)) = (a (R y w v5) x x) :=
  (e12526 (a x x (R (b y (K z u)) w v5)) (a (R (y*(K u z)) w v5) x x) (a (R y w v5) x x) (Eq.symm (e18558 y u z w v5 x)) (e18561 y u z w v5 x))
theorem e18563 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L (s (K x y) z) u w) v5 v5) = (a v5 v5 (L (z*(K y x)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a v5 v5 (L j u w))) (e12158 x y z))) (e17717 v5 (s (K x y) z) u w)))
theorem e18564 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (L x y z) (1:X)) u) = (b (L (T x u) y z) (1:X)) :=
  (Eq.trans (e13229 (L x y z) u) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e41 x u y z))))
theorem e18565 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (T (b (L y z u) (1:X)) w)) = (a x x (b (L (T y w) z u) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (Eq.symm (e18564 y z u w)))) (e17771 x (L (T y w) z u)))
theorem e18566 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (b (L (T y z) u w) x)) = (a x x (b (L y u w) (1:X))) :=
  (Eq.symm (e17429 x (b (L y u w) (1:X)) z (a x x (b (L (T y z) u w) x)) (e18565 x y u w z)))
theorem e18567 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (b (L (T y z) u w) x)) = (a x x (L (b y (1:X)) u w)) :=
  (Eq.symm (e12439 (a x x (L (b y (1:X)) u w)) (a x x (b (L y u w) (1:X))) (a x x (b (L (T y z) u w) x)) (e17463 x y u w) (e18566 x y z u w)))
theorem e18568 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (L (T x y) z u) w w) = (a w w (L (b x (1:X)) z u)) :=
  (Eq.symm (e12526 (a w w (L (b x (1:X)) z u)) (a w w (b (L (T x y) z u) w)) (a (L (T x y) z u) w w) (Eq.symm (e18567 w x y z u)) (e17775 w (L (T x y) z u))))
theorem e18569 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L (T x y) z u) w w) = v5 → (a (L x z u) w w) = v5 :=
  fun h1 => (e17589 w x z u v5 (Eq.trans (Eq.symm (e18568 x y z u w)) h1))
theorem e18570 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L (s x y) z u) w w) = v5 → (a (L (b y x) z u) w w) = v5 :=
  fun h1 => (e18569 (b y x) (b y (s x y)) z u w v5 (Eq.trans (congrArg (fun j : X => (a (L j z u) w w)) (e12944 y x)) h1))
theorem e18571 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x x (L (y*(K z u)) w v5)) = v6 → (a (L (b y (K u z)) w v5) x x) = v6 :=
  fun h1 => (e18570 (K u z) y w v5 x v6 (Eq.trans (e18563 u z y w v5 x) h1))
theorem e18572 [Identities X] [FlexibleAll X] (x y z : X) : (a x y y) = (b z (1:X)) → (a y y x) = z :=
  fun h1 => (e12494 (a y y x) (1:X) z (Eq.trans (e17489 y x) h1))
theorem e18573 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L (x*(K y z)) u w) v5 v5) = (b (a v5 v5 (L x u w)) (1:X)) :=
  (Eq.trans (e18551 x y z u w v5) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e17590 v5 x u w))))
theorem e18574 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x (L (y*(K z u)) w v5)) = (a x x (L y w v5)) :=
  (e18572 (L (y*(K z u)) w v5) x (a x x (L y w v5)) (e18573 y z u w v5 x))
theorem e18575 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L (b x (K y z)) u w) v5 v5) = (a v5 v5 (L x u w)) :=
  (e18571 v5 x z y u w (a v5 v5 (L x u w)) (e18574 v5 x z y u w))
theorem e18576 [Identities X] [FlexibleAll X] (x y z : X) : (s (K x (y*z)) z) = (b z (K x (z*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b z j)) (e11098 x y z))) (e15394 z x (y*z))))
theorem e18577 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*(K (y*x) z)) y z) = (b (z*y) ((y*x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e12537 y x z))) (e513 y (y*x) z))
theorem e18578 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (s (K x (y*z)) z) y x) u u) = (a u u (b (x*y) ((y*z)*x))) :=
  (Eq.trans (e18563 x (y*z) z y x u) (congrArg (fun j : X => (a u u j)) (e18577 z y x)))
theorem e18579 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (b x (K y (x*z))) z y) u u) = (a u u (b (y*z) ((z*x)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (L j z y) u u)) (e18576 y z x))) (e18578 y z x u))
theorem e18580 [Identities X] (x y z : X) : (K ((T x y)*z) y) = (K (x*z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e5440 y x z))) (e2748 y x ((T x y)*z))))
theorem e18581 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*(K ((T y z)*x) z)) (T y z) z) = (b (y*z) (((T y z)*x)*z)) :=
  (Eq.trans (e18577 x (T y z) z) (congrArg (fun j : X => (b j (((T y z)*x)*z))) (e23 z y)))
theorem e18582 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*(K (y*x) z)) (T y z) z) = (b (y*z) (((T y z)*x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) (T y z) z)) (e18580 y z x))) (e18581 x y z))
theorem e18583 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*(K (y*x) z)) y z) = (b (y*z) (((T y z)*x)*z)) :=
  (e12851 (x*(K (y*x) z)) y z (b (y*z) (((T y z)*x)*z)) (e18582 x y z))
theorem e18584 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (((T x y)*z)*y)) = (b (y*x) ((x*z)*y)) :=
  (Eq.symm (e12526 (b (y*x) ((x*z)*y)) (L (z*(K (x*z) y)) x y) (b (x*y) (((T x y)*z)*y)) (Eq.symm (e18577 z x y)) (e18583 z x y)))
theorem e18585 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R (b y z) y u)) = (a x x (s (z*u) (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e134 z u y))) (e17072 x (s (z*u) (y*u)) y))
theorem e18586 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R (b y z) y u)) = (a x x (b (y*u) (z*u))) :=
  (Eq.symm (e12439 (a x x (b (y*u) (z*u))) (a x x (s (z*u) (y*u))) (a x x (R (b y z) y u)) (Eq.symm (e18308 x (z*u) (y*u))) (e18585 x y z u)))
theorem e18587 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (y*z) ((y*u)*z))) = (a x x (R u y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (R j y z))) (e9 y u))) (e18586 x y (y*u) z)))
theorem e18588 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (T (y*z) z) (((T y z)*u)*z))) = (a x x (R u (T y z) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (b j (((T y z)*u)*z)))) (Eq.symm (e12921 y z)))) (e18587 x (T y z) z u))
theorem e18589 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (T (y*z) z) (((T y z)*u)*z))) = (a x x (R u y z)) :=
  (Eq.trans (e18588 x y z u) (congrArg (fun j : X => (a x x j)) (e17304 u y z)))
theorem e18590 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (T y z) u)) = (a x x (b y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e2705 y z u))) (e18549 x y z (b (T y z) u))))
theorem e18591 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (y*z) (((T y z)*u)*z))) = (a x x (R u y z)) :=
  (Eq.symm (e12526 (a x x (R u y z)) (a x x (b (T (y*z) z) (((T y z)*u)*z))) (a x x (b (y*z) (((T y z)*u)*z))) (Eq.symm (e18589 x y z u)) (e18590 x (y*z) z (((T y z)*u)*z))))
theorem e18592 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (y*z) ((z*u)*y))) = (a x x (R u z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e18584 z y u))) (e18591 x z y u))
theorem e18593 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (b x (K y (x*z))) z y) u u) = (a u u (R x z y)) :=
  (e12526 (a (L (b x (K y (x*z))) z y) u u) (a u u (b (y*z) ((z*x)*y))) (a u u (R x z y)) (e18579 x y z u) (e18592 u y z x))
theorem e18594 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R y z u)) = (a x x (L y z u)) :=
  (Eq.symm (e12526 (a x x (L y z u)) (a (L (b y (K u (y*z))) z u) x x) (a x x (R y z u)) (Eq.symm (e18575 y u (y*z) z u x)) (e18593 y u z x)))
theorem e18595 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x (L (b y (K z u)) w v5)) = (a (R y w v5) x x) :=
  (Eq.symm (e12526 (a (R y w v5) x x) (a x x (R (b y (K z u)) w v5)) (a x x (L (b y (K z u)) w v5)) (Eq.symm (e18562 x y z u w v5)) (e18594 x (b y (K z u)) w v5)))
theorem e18596 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R x y z) u u) = (a (L x y z) u u) :=
  (Eq.symm (e12526 (a (L x y z) u u) (a u u (L (b x (K (1:X) (1:X))) y z)) (a (R x y z) u u) (Eq.symm (e18553 u x (1:X) (1:X) y z)) (e18595 u x (1:X) (1:X) y z)))
theorem e18597 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x x y) (b z (1:X)) (b u (1:X))) = (b (R (a y x x) z u) (1:X)) :=
  (Eq.trans (e13123 (a x x y) z u) (congrArg (fun j : X => (b (R j z u) (1:X))) (e17489 x y)))
theorem e18598 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L y (b z (1:X)) (b u (1:X)))) = (b (R (a y x x) z u) (1:X)) :=
  (e17481 x y (b z (1:X)) (b u (1:X)) (b (R (a y x x) z u) (1:X)) (e18597 x y z u))
theorem e18599 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (a x y y) z u) (1:X)) = (a y y (R x z u)) :=
  (Eq.symm (e12526 (a y y (R x z u)) (a y y (L x (b z (1:X)) (b u (1:X)))) (b (R (a x y y) z u) (1:X)) (Eq.symm (e17619 y x z u)) (e18598 y x z u)))
theorem e18600 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R x y z) u u) = (R (a x u u) y z) :=
  (e16899 (a (R x y z) u u) (1:X) (a u u (R x y z)) (R (a x u u) y z) (e17490 (R x y z) u) (e18599 x u y z))
theorem e18601 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (a y z z)) = u → x = u :=
  fun h1 => (e12483 x (a y z z) u (Eq.trans h1 (Eq.symm (e17798 u y z))))
theorem e18602 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((x*(a y z z))*(T u x)) (a y z z)) = ((u*x)*(R (a y z z) x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*(T u x)) (a y z z))) (e17799 y z x))) (e15195 (a y z z) x u))
theorem e18603 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(R (a z u u) y x)) = ((y*(a z u u))*(T x y)) :=
  (Eq.symm (e18601 ((y*(a z u u))*(T x y)) z u ((x*y)*(R (a z u u) y x)) (e18602 y z u x)))
theorem e18604 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a (R z y x) u u)) = ((y*(a z u u))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e18600 z y x u)))) (e18603 x y z u))
theorem e18605 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a (L z y x) u u)) = ((y*(a z u u))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e18596 z y x u))) (e18604 x y z u))
theorem e18606 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(a y z z))*(T u x)) = (u*(x*(a y z z))) :=
  (Eq.symm (e18302 u x y z ((x*(a y z z))*(T u x)) (e18605 u x y z)))
theorem e18607 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(a z u u))) = (T x y) :=
  (Eq.symm (e448 (y*(a z u u)) x y (T x (y*(a z u u))) (e18606 y z u (T x (y*(a z u u))))))
theorem e18608 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((a y z z)*u)) = (T x u) :=
  (e18301 x u y z z (T x u) (e18607 x u y z))
theorem e18609 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((L y z (b z (1:X)))*u)) = (T x (y*u)) :=
  (Eq.symm (e12526 (T x (y*u)) (T x ((a y z z)*((L y z (b z (1:X)))*u))) (T x ((L y z (b z (1:X)))*u)) (Eq.symm (e18299 x y z u)) (e18608 x y z ((L y z (b z (1:X)))*u))))
theorem e18610 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (((b y (1:X))*z)*u)) = (T x ((b y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*u))) (e12530 y z))) (e18609 x (b y z) y u))
theorem e18611 [Identities X] (x y z : X) : (b (b x (L x y z)) (1:X)) = (x*(b (L x y z) (1:X))) :=
  (Eq.symm (e12439 (x*(b (L x y z) (1:X))) (b (L x y z) x) (b (b x (L x y z)) (1:X)) (e3420 x y z) (e5925 x y z)))
theorem e18612 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*(b (L (b x y) x (b y (1:X))) (1:X))) = (b (b (b x y) ((b x (1:X))*y)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x y) j) (1:X))) (e16922 x y))) (e18611 (b x y) x (b y (1:X)))))
theorem e18613 [Identities X] [FlexibleAll X] (x y : X) : (b (b (b x y) ((b x (1:X))*y)) (1:X)) = ((b x y)*(b ((b x (1:X))*y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(b j (1:X)))) (e16922 x y))) (e18612 x y)))
theorem e18614 [Identities X] [FlexibleAll X] (x y : X) : (b (b (b x y) ((b x (1:X))*y)) (1:X)) = ((b x y)*((b y (1:X))*x)) :=
  (Eq.trans (e18613 x y) (congrArg (fun j : X => ((b x y)*j)) (e13108 x y)))
theorem e18615 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*((b y (1:X))*x)) = (b (a y x (b x (1:X))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17015 x y))) (e18614 x y)))
theorem e18616 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*((b y (1:X))*x)) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12439 (a x (b x (1:X)) y) (b (a y x (b x (1:X))) (1:X)) ((b x y)*((b y (1:X))*x)) (Eq.symm (e17151 y x)) (e18615 x y)))
theorem e18617 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (a x (b x (1:X)) y)) = ((b y (1:X))*x) :=
  (e117 (b x y) ((b y (1:X))*x) (a x (b x (1:X)) y) (e18616 x y))
theorem e18618 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (a x x (b y (1:X)))) = ((b y (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e17154 x y))) (e18617 x y))
theorem e18619 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (a y x x)) = ((b y (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e17488 x y))) (e18618 x y))
theorem e18620 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b ((b y (1:X))*z) u)) = (T x (((b z (1:X))*y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*u))) (e13108 y z))) (e14155 x ((b y (1:X))*z) u)))
theorem e18621 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K (b z (1:X)) u)) = w → (L x y (K u z)) = w :=
  fun h1 => (e17938 x y z u w (Eq.trans (Eq.symm (e15856 x y z u)) h1))
theorem e18622 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (b y (1:X)) (K z u)) = w → (L x u (K z y)) = w :=
  fun h1 => (e18621 x u y z w (Eq.trans (Eq.symm (e15516 x (b y (1:X)) z u)) h1))
theorem e18623 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (b (b y (1:X)) (b (z*y) u))) (b y (1:X)) (K (z*y) u)) = (T x (b (L z y (b y (1:X))) u)) :=
  (Eq.trans (e18287 x (b y (1:X)) (z*y) u) (congrArg (fun j : X => (T x (b j u))) (e12698 z y)))
theorem e18624 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b (z*y) u))) (b y (1:X)) (K (z*y) u)) = (T x (b (L z y (b y (1:X))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y (1:X)) (K (z*y) u))) (e14050 x y (b (z*y) u)))) (e18623 x y z u))
theorem e18625 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b (z*y) u))) u (K (z*y) y)) = (T x (b (L z y (b y (1:X))) u)) :=
  (e18622 (T x (y*(b (z*y) u))) y (z*y) u (T x (b (L z y (b y (1:X))) u)) (e18624 x y z u))
theorem e18626 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b (z*y) u))) u (K z y)) = (T x (b (L z y (b y (1:X))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x (y*(b (z*y) u))) u j)) (e16869 z y))) (e18625 x y z u))
theorem e18627 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b ((b y z)*y) u))) u (K (b y z) y)) = (T x (b (b ((b y (1:X))*y) ((b y (1:X))*z)) u)) :=
  (Eq.trans (e18626 x y (b y z) u) (congrArg (fun j : X => (T x (b j u))) (e209 y z (b y (1:X)))))
theorem e18628 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b (T z y) u))) u (K (b y z) y)) = (T x (b (b ((b y (1:X))*y) ((b y (1:X))*z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x (y*(b j u))) u (K (b y z) y))) (Eq.symm (e12473 z y)))) (e18627 x y z u))
theorem e18629 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (b ((b y (1:X))*y) ((b y (1:X))*z)) u)) = (L (T x (y*(b (T z y) u))) u (K z y)) :=
  (Eq.symm (e17937 (T x (y*(b (T z y) u))) u y z (T x (b (b ((b y (1:X))*y) ((b y (1:X))*z)) u)) (e18628 x y z u)))
theorem e18630 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b (T z y) u))) u (K z y)) = (T x (b (b (1:X) ((b y (1:X))*z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (b j ((b y (1:X))*z)) u))) (e12436 y))) (e18629 x y z u)))
theorem e18631 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b (T z y) u))) u (K z y)) = (T x (b ((b y (1:X))*z) u)) :=
  (Eq.trans (e18630 x y z u) (congrArg (fun j : X => (T x (b j u))) (e10 ((b y (1:X))*z))))
theorem e18632 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b (T z y) u))) u (K z y)) = (T x (((b z (1:X))*y)*u)) :=
  (Eq.symm (e12439 (T x (((b z (1:X))*y)*u)) (T x (b ((b y (1:X))*z) u)) (L (T x (y*(b (T z y) u))) u (K z y)) (Eq.symm (e18620 x y z u)) (e18631 x y z u)))
theorem e18633 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (y*(b (T z y) u))) u (K z y)) = (T x ((b z y)*u)) :=
  (e12526 (L (T x (y*(b (T z y) u))) u (K z y)) (T x (((b z (1:X))*y)*u)) (T x ((b z y)*u)) (e18632 x y z u) (e18610 x z y u))
theorem e18634 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x ((a y z z)*(b (T (b z y) (a y z z)) u))) u (K (b z y) (a y z z))) = (T x (((b y (1:X))*z)*u)) :=
  (Eq.trans (e18633 x (a y z z) (b z y) u) (congrArg (fun j : X => (T x (j*u))) (e18619 z y)))
theorem e18635 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x ((a y z z)*(b (b z y) u))) u (K (b z y) (a y z z))) = (T x (((b y (1:X))*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x ((a y z z)*(b j u))) u (K (b z y) (a y z z)))) (e17798 (b z y) y z))) (e18634 x y z u))
theorem e18636 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x ((a y z z)*(b (b z y) u))) u (a (b z y) z (K z y))) = (T x (((b y (1:X))*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x ((a y z z)*(b (b z y) u))) u j)) (Eq.symm (e13311 (b z y) z z y)))) (e18635 x y z u))
theorem e18637 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x ((a y z z)*(b (b z y) u))) u (1:X)) = (T x (((b y (1:X))*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x ((a y z z)*(b (b z y) u))) u j)) (e17795 (b z y) z y))) (e18636 x y z u))
theorem e18638 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((a y z z)*(b (b z y) u))) = (T x (((b y (1:X))*z)*u)) :=
  (e12849 (T x ((a y z z)*(b (b z y) u))) u (T x (((b y (1:X))*z)*u)) (e18637 x y z u))
theorem e18639 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (((b y (1:X))*z)*u)) = (T x (b (b z y) u)) :=
  (Eq.symm (e12526 (T x (b (b z y) u)) (T x ((a y z z)*(b (b z y) u))) (T x (((b y (1:X))*z)*u)) (Eq.symm (e18608 x y z (b (b z y) u))) (e18638 x y z u)))
theorem e18640 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (b y z) u)) = (T x ((b z y)*u)) :=
  (Eq.symm (e12526 (T x ((b z y)*u)) (T x (((b z (1:X))*y)*u)) (T x (b (b y z) u)) (Eq.symm (e18610 x z y u)) (e18639 x z y u)))
theorem e18641 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b ((b y (1:X))*((b z (1:X))*u)) ((b (z*y) (1:X))*u)) w)) = (T x ((b (a (b u (1:X)) z y) (1:X))*w)) :=
  (Eq.trans (e18640 x ((b y (1:X))*((b z (1:X))*u)) ((b (z*y) (1:X))*u) w) (congrArg (fun j : X => (T x (j*w))) (e18238 z y u)))
theorem e18642 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (a (b y (1:X)) (b z (1:X)) u) w)) = (T x ((b (a (b u (1:X)) z y) (1:X))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j w))) (e17385 y z u))) (e18641 x y z u w))
theorem e18643 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (a (b y (1:X)) (b z (1:X)) u) w)) = (T x (b (a (b u (1:X)) z y) w)) :=
  (Eq.symm (e12439 (T x (b (a (b u (1:X)) z y) w)) (T x ((b (a (b u (1:X)) z y) (1:X))*w)) (T x (b (a (b y (1:X)) (b z (1:X)) u) w)) (Eq.symm (e14155 x (a (b u (1:X)) z y) w)) (e18642 x y z u w)))
theorem e18644 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (x*y) (s (x*(y*z)) z)) (b (a (b (b x (1:X)) (1:X)) y z) (a x y z))) = (b (a x y z) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) :=
  (Eq.symm (e12526 (b (a x y z) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) (T (b (x*y) (s (x*(y*z)) z)) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) (T (b (x*y) (s (x*(y*z)) z)) (b (a (b (b x (1:X)) (1:X)) y z) (a x y z))) (Eq.symm (e18231 x y z)) (e18643 (b (x*y) (s (x*(y*z)) z)) z y (b x (1:X)) (a x y z))))
theorem e18645 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (x*y) (s (x*(y*z)) z)) (b (a x y z) (a x y z))) = (b (a x y z) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (x*y) (s (x*(y*z)) z)) (b (a j y z) (a x y z)))) (e12437 x))) (e18644 x y z))
theorem e18646 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y z) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) = (T (b (x*y) (s (x*(y*z)) z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (x*y) (s (x*(y*z)) z)) j)) (e243 (a x y z)))) (e18645 x y z)))
theorem e18647 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y z) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) = (b (x*y) (s (x*(y*z)) z)) :=
  (Eq.symm (e12439 (b (x*y) (s (x*(y*z)) z)) (T (b (x*y) (s (x*(y*z)) z)) (1:X)) (b (a x y z) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) (Eq.symm (e525 (b (x*y) (s (x*(y*z)) z)))) (e18646 x y z)))
theorem e18648 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (L x y z) u u) (b (a (b x (1:X)) (b (L (b u (1:X)) y z) (1:X)) (b u (1:X))) (a u (L (b u (1:X)) y z) x))) = (b (u*(L (b u (1:X)) y z)) (s (u*((L (b u (1:X)) y z)*x)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (a (b x (1:X)) (b (L (b u (1:X)) y z) (1:X)) (b u (1:X))) (a u (L (b u (1:X)) y z) x)))) (e17863 u y z x))) (e18647 u (L (b u (1:X)) y z) x))
theorem e18649 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (L x y z) u u) (b (a (L x y z) u u) (a u (L (b u (1:X)) y z) x))) = (b (u*(L (b u (1:X)) y z)) (s (u*((L (b u (1:X)) y z)*x)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (L x y z) u u) (b j (a u (L (b u (1:X)) y z) x)))) (e18222 x u y z))) (e18648 x y z u))
theorem e18650 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (L x y z) u u) (b (a (L x y z) u u) (a (L x y z) u u))) = (b (u*(L (b u (1:X)) y z)) (s (u*((L (b u (1:X)) y z)*x)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (L x y z) u u) (b (a (L x y z) u u) j))) (e17863 u y z x))) (e18649 x y z u))
theorem e18651 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(L (b x (1:X)) y z)) (s (x*((L (b x (1:X)) y z)*u)) u)) = (a x x (L u y z)) :=
  (Eq.symm (e18214 (L u y z) x (a (L u y z) x x) (b (x*(L (b x (1:X)) y z)) (s (x*((L (b x (1:X)) y z)*u)) u)) (e18650 u y z x)))
theorem e18652 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(L (b x (1:X)) y z)) (b u ((u*x)*(L (b x (1:X)) y z)))) = (a x x (L u y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(L (b x (1:X)) y z)) j)) (e18213 x y z u))) (e18651 x y z u))
theorem e18653 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (L (b y (1:X)) z u)) = (a y y (L x z u)) :=
  (e14855 y (L (b y (1:X)) z u) x (a y y (L x z u)) (e18652 y z u x))
theorem e18654 [Identities X] (x y : X) : (K x (T x y)) = (1:X) :=
  (e0 x (T x y) (e1035 x y))
theorem e18655 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (K (b z u) w)) = v5 → (L x y (K w (b u z))) = v5 :=
  fun h1 => (e18621 x y (b u z) w v5 (Eq.trans (congrArg (fun j : X => (L x y j)) (e2504 u z w)) h1))
theorem e18656 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (y*(b z (b y z))) (K z (b y z))) = (L x y (s (b y z) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L x y (b z (b y z))) j (K z (b y z)))) (e13042 z y))) (e14654 x y z (b y z)))
theorem e18657 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (y*(b z (b y z))) (K y z)) = (L x y (s (b y z) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L x y (b z (b y z))) (y*(b z (b y z))) j)) (e12562 z y))) (e18656 x y z))
theorem e18658 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (y*(b z (b y z))) (K y z)) = (L x y (b z (s z y))) :=
  (Eq.trans (e18657 x y z) (congrArg (fun j : X => (L x y j)) (e13024 y z)))
theorem e18659 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (y*z) (K y u)) = (L x u (K z y)) :=
  (Eq.symm (e12439 (L x u (K z y)) (L x u (K (y*z) y)) (L x (y*z) (K y u)) (Eq.symm (e8129 x u y z)) (e15516 x (y*z) y u)))
theorem e18660 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) z (K (b z (b y z)) y)) = (L x y (b z (s z y))) :=
  (Eq.symm (e12526 (L x y (b z (s z y))) (L (L x y (b z (b y z))) (y*(b z (b y z))) (K y z)) (L (L x y (b z (b y z))) z (K (b z (b y z)) y)) (Eq.symm (e18658 x y z)) (e18659 (L x y (b z (b y z))) y (b z (b y z)) z)))
theorem e18661 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) z (K y (b (b y z) z))) = (L x y (b z (s z y))) :=
  (e18655 (L x y (b z (b y z))) z z (b y z) y (L x y (b z (s z y))) (e18660 x y z))
theorem e18662 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) z (K y (T y z))) = (L x y (b z (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L x y (b z (b y z))) z (K y j))) (Eq.symm (e12460 y z)))) (e18661 x y z))
theorem e18663 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) z (1:X)) = (L x y (b z (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L x y (b z (b y z))) z j)) (e18654 y z))) (e18662 x y z))
theorem e18664 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b z (s z y))) = (L x y (b z (b y z))) :=
  (Eq.symm (e12849 (L x y (b z (b y z))) z (L x y (b z (s z y))) (e18663 x y z)))
theorem e18665 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (L (b y (1:X)) y z)) = (L x y (b z (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e12728 y z)))) (e18664 x y z))
theorem e18666 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(K (y*x) (a z u y))) y (a z u y)) = (b ((a z u y)*y) (y*(x*(a z u y)))) :=
  (Eq.trans (e18577 x y (a z u y)) (congrArg (fun j : X => (b ((a z u y)*y) j)) (e17749 y x z u)))
theorem e18667 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(a (y*x) z (K y u))) y (a u z y)) = (b ((a u z y)*y) (y*(x*(a u z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) y (a u z y))) (Eq.symm (e13311 (y*x) z y u)))) (e18666 x y u z))
theorem e18668 [Identities X] [FlexibleAll X] (x y z : X) : (b ((a x y y)*y) (y*(z*(a x y y)))) = (L (z*(1:X)) y (a x y y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (z*j) y (a x y y))) (e17795 (y*z) y x))) (e18667 z y y x)))
theorem e18669 [Identities X] [FlexibleAll X] (x y z : X) : (b ((a x y y)*y) (y*(z*(a x y y)))) = (L z y (a x y y)) :=
  (Eq.trans (e18668 x y z) (congrArg (fun j : X => (L j y (a x y y))) (e11 z)))
theorem e18670 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a y x x)) (x*(z*(a y x x)))) = (L z x (a y x x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(z*(a y x x))))) (e17794 y x x))) (e18669 y x z))
theorem e18671 [Identities X] [FlexibleAll X] (x y z : X) : (L (T x (a y z z)) (a y z z) z) = (L x z (a y z z)) :=
  (e17883 z (a y z z) x (L x z (a y z z)) (e18670 z y x))
theorem e18672 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a y z z) z) = (L x z (a y z z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a y z z) z)) (e17798 x y z))) (e18671 x y z))
theorem e18673 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x (b y x))*(L z (a y x x) x)) = (x*((a y x x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L z (a y x x) x))) (Eq.symm (e17793 x y)))) (e37 x (a y x x) z))
theorem e18674 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x (b y x))*(L z x (a y x x))) = (x*((a y x x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x x (b y x))*j)) (e18672 z y x))) (e18673 x y z))
theorem e18675 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x x (b y x))*z) = (x*((a y x x)*u)) → (L u x (a y x x)) = z :=
  fun h1 => (e24 (L x x (b y x)) (L u x (a y x x)) z (Eq.trans (e18674 x y u) (Eq.symm h1)))
theorem e18676 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (a z y y)) = x :=
  (e18675 y z x x (e17808 y z x))
theorem e18677 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b y (1:X)) (a z y y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y (1:X)) j)) (e17587 z y))) (e18676 x (b y (1:X)) z))
theorem e18678 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (1:X)) (a z y y)) = u → x = u :=
  fun h1 => (e12492 x (b y (1:X)) (a z y y) u (Eq.trans h1 (Eq.symm (e18677 u y z))))
theorem e18679 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b y (1:X)) (a z (b y (1:X)) (b y (1:X)))) = (L x (a z y y) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (b y (1:X)))) (e17587 z y))) (e18672 x z (b y (1:X)))))
theorem e18680 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a y z z) (b z (1:X))) = (L x (b z (1:X)) (a y z z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b z (1:X)) j)) (e17587 y z))) (e18679 x z y)))
theorem e18681 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(b y (1:X))) = z → (L x y (b y (1:X))) = z :=
  fun h1 => (e12593 (L x y (b y (1:X))) (b y (1:X)) z (Eq.trans (congrArg (fun j : X => (j*(b y (1:X)))) (e15451 x y)) h1))
theorem e18682 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y z) (u*x)) = ((b (L (b x (1:X)) y z) u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x (1:X)) y z) (u*j))) (e17224 x (b (L (b x (1:X)) y z) u) y z))) (e15602 (L (b x (1:X)) y z) u x))
theorem e18683 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (u*x)) = ((b (L x y z) u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) (u*j))) (e13094 x (b (L x y z) u) y z))) (e15602 (L x y z) u x))
theorem e18684 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L (b x (1:X)) y z) (u*x))*(b x (1:X))) = (b (L (b x (1:X)) y z) (L u x (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x (1:X)) y z) j)) (e12698 u x))) (e18683 (b x (1:X)) y z (u*x))))
theorem e18685 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (L (b x (1:X)) y z) u)*x)*(b x (1:X))) = (b (L (b x (1:X)) y z) (L u x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e18682 x y z u))) (e18684 x y z u))
theorem e18686 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L (b x (1:X)) y z) u) x (b x (1:X))) = (b (L (b x (1:X)) y z) (L u x (b x (1:X)))) :=
  (e18681 (b (L (b x (1:X)) y z) u) x (b (L (b x (1:X)) y z) (L u x (b x (1:X)))) (e18685 x y z u))
theorem e18687 [Identities X] [FlexibleAll X] (x y z : X) : (K ((b x (s x y))*z) (b x (s x y))) = (K y z) :=
  (e12526 (K ((b x (s x y))*z) (b x (s x y))) (K z (b x (s x y))) (K y z) (e12585 (b x (s x y)) z) (e16426 z x y))
theorem e18688 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((b y (s y x))*z)) = (K x z) :=
  (e12526 (K x ((b y (s y x))*z)) (K ((b y (s y x))*z) (b y (s y x))) (K x z) (Eq.symm (e16426 ((b y (s y x))*z) y x)) (e18687 y x z))
theorem e18689 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(y*z))*(K z (x*y))) = ((L z y x)*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*y))) (Eq.symm (e13961 z y x)))) (e2709 (x*(y*z)) (x*y) z)))
theorem e18690 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b z (s z x)))*((b z (s z x))*y)) = (((b z (s z x))*(y*x))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b z (s z x))*(y*x))*j)) (e18688 x z y))) (e18689 (b z (s z x)) y x)))
theorem e18691 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b z (s z x)))*((b z (s z x))*y)) = ((b z (s z x))*(x*y)) :=
  (Eq.symm (e12439 ((b z (s z x))*(x*y)) (((b z (s z x))*(y*x))*(K x y)) ((L x y (b z (s z x)))*((b z (s z x))*y)) (Eq.symm (e3019 (b z (s z x)) y x)) (e18690 x y z)))
theorem e18692 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*(y*z)) = (y*((b x (s x y))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b x (s x y))*z))) (e17225 y z x))) (e18691 y z x)))
theorem e18693 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x (s x y))*y) (y*((b x (s x y))*z))) = (L z y (b x (s x y))) :=
  (Eq.symm (Eq.trans (e30 z y (b x (s x y))) (congrArg (fun j : X => (b ((b x (s x y))*y) j)) (e18692 x y z))))
theorem e18694 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(b y (s y x))) (x*((b y (s y x))*z))) = (L z x (b y (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*((b y (s y x))*z)))) (e13031 y x))) (e18693 y x z))
theorem e18695 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b y (s y z)) z) = (L x z (b y (s y z))) :=
  (e12499 z (b y (s y z)) x (L x z (b y (s y z))) (e18694 z y x))
theorem e18696 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (s x y)) y (b y z)) = (L (L (b y (1:X)) y z) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e12720 y z))) (e17341 y y (b y z) x)))
theorem e18697 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x y (b y (1:X))) ((b y (1:X))*(y*(x*z)))) = (L (L z x y) (y*x) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b y (1:X))*(y*(x*z))))) (e12529 y x))) (e1800 (b y (1:X)) y x z))
theorem e18698 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x y (b y (1:X))) (L (x*z) y (b y (1:X)))) = (L (L z x y) (y*x) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y (b y (1:X))) j)) (e12529 y (x*z)))) (e18697 x y z))
theorem e18699 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (s x y)) y (b y (1:X))) (L ((b x (s x y))*z) y (b y (1:X)))) = (L (L z (b x (s x y)) y) ((b x (s x y))*y) (b y (1:X))) :=
  (Eq.trans (e18698 (b x (s x y)) y z) (congrArg (fun j : X => (L (L z (b x (s x y)) y) j (b y (1:X)))) (Eq.symm (e13031 x y))))
theorem e18700 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x (b y (s y z)) z) ((b y (s y z))*z) (b z (1:X))) = (b (L (L (b z (1:X)) z (1:X)) z y) (L ((b y (s y z))*x) z (b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L ((b y (s y z))*x) z (b z (1:X))))) (e18696 y z (1:X)))) (e18699 y z x)))
theorem e18701 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x (b y (s y z)) z) ((b y (s y z))*z) (b z (1:X))) = (b (L (b z (1:X)) z y) (L ((b y (s y z))*x) z (b z (1:X)))) :=
  (Eq.trans (e18700 x y z) (congrArg (fun j : X => (b (L j z y) (L ((b y (s y z))*x) z (b z (1:X))))) (e12848 (b z (1:X)) z)))
theorem e18702 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (s z y))) ((b z (s z y))*y) (b y (1:X))) = (b (L (b y (1:X)) y z) (L ((b z (s z y))*x) y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j ((b z (s z y))*y) (b y (1:X)))) (e18695 x z y))) (e18701 x z y))
theorem e18703 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (s z y))) (y*(b z (s z y))) (b y (1:X))) = (b (L (b y (1:X)) y z) (L ((b z (s z y))*x) y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L x y (b z (s z y))) j (b y (1:X)))) (e13031 z y))) (e18702 x y z))
theorem e18704 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (y*(b z (s z y))) (b y (1:X))) = (b (L (b y (1:X)) y z) (L ((b z (s z y))*x) y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (y*(b z (s z y))) (b y (1:X)))) (e18664 x y z))) (e18703 x y z))
theorem e18705 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (y*(b z (s z y))) (b y (1:X))) = (L (b (L (b y (1:X)) y z) ((b z (s z y))*x)) y (b y (1:X))) :=
  (Eq.symm (e12439 (L (b (L (b y (1:X)) y z) ((b z (s z y))*x)) y (b y (1:X))) (b (L (b y (1:X)) y z) (L ((b z (s z y))*x) y (b y (1:X)))) (L (L x y (b z (b y z))) (y*(b z (s z y))) (b y (1:X))) (e18686 y y z ((b z (s z y))*x)) (e18704 x y z)))
theorem e18706 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (y*(b z (s z y))) (b y (1:X))) = (L x y (b y (1:X))) :=
  (Eq.trans (e18705 x y z) (congrArg (fun j : X => (L j y (b y (1:X)))) (e13134 y z x)))
theorem e18707 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (a y y (b z (1:X))) (b y (1:X))) = (L x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L x y (b z (b y z))) j (b y (1:X)))) (e18246 y z))) (e18706 x y z))
theorem e18708 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (a z y y) (b y (1:X))) = (L x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L x y (b z (b y z))) j (b y (1:X)))) (e17488 y z))) (e18707 x y z))
theorem e18709 [Identities X] [FlexibleAll X] (x y z : X) : (L (L x y (b z (b y z))) (b y (1:X)) (a z y y)) = (L x y (b y (1:X))) :=
  (e12526 (L (L x y (b z (b y z))) (b y (1:X)) (a z y y)) (L (L x y (b z (b y z))) (a z y y) (b y (1:X))) (L x y (b y (1:X))) (Eq.symm (e18680 (L x y (b z (b y z))) z y)) (e18708 x y z))
theorem e18710 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b z (b y z))) = (L x y (b y (1:X))) :=
  (e18678 (L x y (b z (b y z))) y z (L x y (b y (1:X))) (e18709 x y z))
theorem e18711 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (L (b y (1:X)) y z)) = (L x y (b y (1:X))) :=
  (e12526 (L x y (L (b y (1:X)) y z)) (L x y (b z (b y z))) (L x y (b y (1:X))) (e18665 x y z) (e18710 x y z))
theorem e18712 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y y z)) = u → ((a y y z)*x) = u :=
  fun h1 => (e12580 x (a y y z) u (Eq.trans (congrArg (fun j : X => (x*j)) (e17208 y z x)) h1))
theorem e18713 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) u u) = (R (a x u u) y z) :=
  (Eq.symm (e12526 (R (a x u u) y z) (a (R x y z) u u) (a (L x y z) u u) (Eq.symm (e18600 x y z u)) (e18596 x y z u)))
theorem e18714 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (L y z u)) = (R (a x y y) z u) :=
  (e12526 (a x y (L y z u)) (a (L x z u) y y) (R (a x y y) z u) (Eq.symm (e18017 x z u y)) (e18713 x z u y))
theorem e18715 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b (y*z) (1:X))) = (T x (b z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13109 z y))) (e14155 x z (b y (1:X))))
theorem e18716 [Identities X] (x y z u w : X) : ((T (R x y z) u)*(y*z)) = w → (((T x u)*y)*z) = w :=
  fun h1 => (e12681 (T x u) y z w (Eq.trans (congrArg (fun j : X => (j*(y*z))) (e55 x u y z)) h1))
theorem e18717 [Identities X] [FlexibleAll X] (x y z : X) : ((T x (b y (b z (1:X))))*(z*y)) = ((z*y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*y))) (e18715 x z y))) (e13243 x (z*y)))
theorem e18718 [Identities X] [FlexibleAll X] (x y z : X) : (((T x (b y (b z (1:X))))*z)*y) = ((z*y)*(R x z y)) :=
  (e18716 x z y (b y (b z (1:X))) ((z*y)*(R x z y)) (e18717 (R x z y) y z))
theorem e18719 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) (((T z (b (x*y) (1:X)))*x)*y)) = (a (T z (b (x*y) (1:X))) x y) :=
  (Eq.symm (Eq.trans (e267 (T z (b (x*y) (1:X))) x y) (congrArg (fun j : X => (b j (((T z (b (x*y) (1:X)))*x)*y))) (e13243 z (x*y)))))
theorem e18720 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) (((T z (b y (b x (1:X))))*x)*y)) = (a (T z (b (x*y) (1:X))) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) ((j*x)*y))) (e18715 z x y))) (e18719 x y z))
theorem e18721 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) ((x*y)*(R z x y))) = (a (T z (b (x*y) (1:X))) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*z) j)) (e18718 z y x))) (e18720 x y z))
theorem e18722 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) ((x*y)*(R z x y))) = (a (T z (b y (b x (1:X)))) x y) :=
  (Eq.trans (e18721 x y z) (congrArg (fun j : X => (a j x y)) (e18715 z x y)))
theorem e18723 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (b z (1:X)))) z y) = (a x z y) :=
  (e12439 (a (T x (b y (b z (1:X)))) z y) (b ((z*y)*x) ((z*y)*(R x z y))) (a x z y) (Eq.symm (e18722 z y x)) (e13258 x z y))
theorem e18724 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b (b y (1:X)) z)) y z) = (a x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e12840 x (b y (1:X)) z))) (e18723 (T x (b (b y (1:X)) z)) z y)))
theorem e18725 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (y*z)) y z) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e14050 x y z))) (e18724 x y z))
theorem e18726 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (1:X)) x (y*z)) (((L (b x (1:X)) x (y*z))*y)*z)) = (((y*z)*x)*(R (L (b x (1:X)) x (y*z)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (L (b x (1:X)) x (y*z)) y z))) (e349 (y*z) x))) (e13260 y z (L (b x (1:X)) x (y*z)))))
theorem e18727 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (1:X)) x (y*z)) (((L (b x (1:X)) x (y*z))*y)*z)) = ((y*z)*(x*(R (b x (1:X)) y z))) :=
  (Eq.symm (e12439 ((y*z)*(x*(R (b x (1:X)) y z))) (((y*z)*x)*(R (L (b x (1:X)) x (y*z)) y z)) (b (L (b x (1:X)) x (y*z)) (((L (b x (1:X)) x (y*z))*y)*z)) (Eq.symm (e284 (y*z) x (b x (1:X)) y z)) (e18726 x y z)))
theorem e18728 [Identities X] [FlexibleAll X] (x y z : X) : (a (L (b x (1:X)) x (y*z)) y z) = (a (b (y*z) (b x (y*z))) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e12749 x (y*z)))) (e18725 (L (b x (1:X)) x (y*z)) y z)))
theorem e18729 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b (L (b z (1:X)) z (x*y)) (((L (b z (1:X)) z (x*y))*x)*y))) = (a (b (x*y) (b z (x*y))) x y) :=
  (e12526 (b (x*y) (b (L (b z (1:X)) z (x*y)) (((L (b z (1:X)) z (x*y))*x)*y))) (a (L (b z (1:X)) z (x*y)) x y) (a (b (x*y) (b z (x*y))) x y) (Eq.symm (e13206 (L (b z (1:X)) z (x*y)) x y)) (e18728 z x y))
theorem e18730 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) ((x*y)*(z*(R (b z (1:X)) x y)))) = (a (b (x*y) (b z (x*y))) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e18727 z x y))) (e18729 x y z))
theorem e18731 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) (b z (x*y))) x y) = (z*(R (b z (1:X)) x y)) :=
  (Eq.symm (e12442 (x*y) (z*(R (b z (1:X)) x y)) (a (b (x*y) (b z (x*y))) x y) (e18730 x y z)))
theorem e18732 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x y)*z) = (z*(a x x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e17208 x y z))) (e23 z (a x x y))))
theorem e18733 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (b (a z z u) (x*y))) x y) = ((R (b (a z z u) (1:X)) x y)*(a z z u)) :=
  (e12526 (a (b (x*y) (b (a z z u) (x*y))) x y) ((a z z u)*(R (b (a z z u) (1:X)) x y)) ((R (b (a z z u) (1:X)) x y)*(a z z u)) (e18731 x y (a z z u)) (e18732 z u (R (b (a z z u) (1:X)) x y)))
theorem e18734 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) ((a z u u)*(x*y))) x y) = ((R (b (a u u z) (1:X)) x y)*(a u u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (x*y) j) x y)) (e18281 u z (x*y)))) (e18733 x y u z))
theorem e18735 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T (a x y y) (z*u)) z u) = ((R (b (a y y x) (1:X)) z u)*(a y y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (Eq.symm (e13 (a x y y) (z*u))))) (e18734 z u x y))
theorem e18736 [Identities X] [FlexibleAll X] (x y z u : X) : ((R (b (a x x y) (1:X)) z u)*(a x x y)) = (a (a y x x) z u) :=
  (Eq.symm (e12526 (a (a y x x) z u) (a (T (a y x x) (z*u)) z u) ((R (b (a x x y) (1:X)) z u)*(a x x y)) (Eq.symm (e18725 (a y x x) z u)) (e18735 y x z u)))
theorem e18737 [Identities X] [FlexibleAll X] (x y z u : X) : ((R (a x y y) z u)*(a y y x)) = (a (a x y y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j z u)*(a y y x))) (e17489 y x))) (e18736 y x z u))
theorem e18738 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*(a y y x)) = (a (a x y y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y y x))) (Eq.symm (e18714 x y z u)))) (e18737 x y z u))
theorem e18739 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(a y x (L x z u))) = (a (a y x x) z u) :=
  (e18712 (a y x (L x z u)) x y (a (a y x x) z u) (e18738 y x z u))
theorem e18740 [Identities X] [FlexibleAll X] (x y z : X) : ((s x (b (b y z) (1:X)))*(b z y)) = ((b z y)*(b (b (b y z) (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b z y))) (e13442 (b y z) x))) (e12841 (b (b (b y z) (1:X)) x) y z))
theorem e18741 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*(b (b (b (s x y) x) (1:X)) z)) = ((s z (b (b (s x y) x) (1:X)))*(L (b y (1:X)) y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s z (b (b (s x y) x) (1:X)))*j)) (Eq.symm (e12728 y x)))) (e18740 z (s x y) x)))
theorem e18742 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*(b (b (b (s x y) x) (1:X)) z)) = ((s z (b y (1:X)))*(L (b y (1:X)) y x)) :=
  (Eq.trans (e18741 x y z) (congrArg (fun j : X => ((s z (b j (1:X)))*(L (b y (1:X)) y x))) (e97 x y)))
theorem e18743 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*(b (b y (1:X)) z)) = ((s z (b y (1:X)))*(L (b y (1:X)) y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s x y))*(b (b j (1:X)) z))) (e97 x y))) (e18742 x y z))
theorem e18744 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x (1:X)) x y)*(b (b x (1:X)) z)) = ((s z (b x (1:X)))*(L (b x (1:X)) x y)) :=
  (e12526 ((L (b x (1:X)) x y)*(b (b x (1:X)) z)) ((b y (s y x))*(b (b x (1:X)) z)) ((s z (b x (1:X)))*(L (b x (1:X)) x y)) (e13133 x y (b (b x (1:X)) z)) (e18743 y x z))
theorem e18745 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L y (b x (1:X)) z)) = (a x x (L y x (b z (1:X)))) :=
  (e17438 x y x z (a x x (L y x (b z (1:X)))) (Eq.symm (e17611 x y (b z (1:X)))))
theorem e18746 (x y z : X) : (x*(b y (y*z))) = (x*z) :=
  (e636 (b y (y*z)) z x (e9 y z))
theorem e18747 [Identities X] [FlexibleAll X] (x y : X) : (s (x*y) (b (x*y) x)) = ((x*y)*y) :=
  (Eq.symm (e12439 ((x*y)*y) ((x*y)*(b x (x*y))) (s (x*y) (b (x*y) x)) (Eq.symm (e18746 (x*y) x y)) (e12762 (x*y) x)))
theorem e18748 [Identities X] [FlexibleAll X] (x y : X) : (s (x*y) (b x (s x y))) = ((x*y)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e12760 x y))) (e18747 x y))
theorem e18749 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) (b (b (x*y) (s (x*y) (b x (s x y)))) (1:X))) = (b ((b x (s x y))*(b (x*y) ((x*y)*y))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (s x y))*(b (x*y) j)) (1:X))) (e18748 x y))) (e17235 (b x (s x y)) (x*y))))
theorem e18750 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) (b (b (x*y) (s (x*y) (b x (s x y)))) (1:X))) = (b ((b x (s x y))*y) (1:X)) :=
  (Eq.trans (e18749 x y) (congrArg (fun j : X => (b ((b x (s x y))*j) (1:X))) (e9 (x*y) y)))
theorem e18751 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) (b (b (x*y) (s (x*y) (b x (s x y)))) (1:X))) = (b (y*(b x (s x y))) (1:X)) :=
  (Eq.trans (e18750 x y) (congrArg (fun j : X => (b j (1:X))) (e13031 x y)))
theorem e18752 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) (b (b (x*y) (s (x*y) (b x (s x y)))) (1:X))) = (b y (b (b x (s x y)) (1:X))) :=
  (Eq.symm (e12439 (b y (b (b x (s x y)) (1:X))) (b (y*(b x (s x y))) (1:X)) (b (b x (s x y)) (b (b (x*y) (s (x*y) (b x (s x y)))) (1:X))) (Eq.symm (e17235 y x)) (e18751 x y)))
theorem e18753 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) (b (b (x*y) ((x*y)*y)) (1:X))) = (b y (b (b x (s x y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (s x y)) (b (b (x*y) j) (1:X)))) (e18748 x y))) (e18752 x y))
theorem e18754 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) (b y (1:X))) = (b y (b (b x (s x y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (s x y)) (b j (1:X)))) (e9 (x*y) y))) (e18753 x y))
theorem e18755 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) (b y (1:X))) = (a y y x) :=
  (e12526 (b (b x (s x y)) (b y (1:X))) (b y (b (b x (s x y)) (1:X))) (a y y x) (e18754 x y) (e17324 y x))
theorem e18756 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (1:X)) (L (b x (1:X)) x y)) (b x (1:X)) z) = (b (L (b (b y (s y x)) (b x (1:X))) (b x (1:X)) z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b j (b x (1:X))) (b x (1:X)) z) (1:X))) (e12728 x y))) (e17404 (b x (1:X)) x y z)))
theorem e18757 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (1:X)) (L (b x (1:X)) x y)) (b x (1:X)) z) = (b (L (a x x y) (b x (1:X)) z) (1:X)) :=
  (Eq.trans (e18756 x y z) (congrArg (fun j : X => (b (L j (b x (1:X)) z) (1:X))) (e18755 y x)))
theorem e18758 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (1:X)) (L (b x (1:X)) x y)) (b x (1:X)) z) = (b (a x x (L y (b x (1:X)) z)) (1:X)) :=
  (Eq.trans (e18757 x y z) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e17590 x y (b x (1:X)) z))))
theorem e18759 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (1:X)) (L (b x (1:X)) x y)) (b x (1:X)) z) = (b (a x x (L y x (b z (1:X)))) (1:X)) :=
  (Eq.trans (e18758 x y z) (congrArg (fun j : X => (b j (1:X))) (e18745 x y z)))
theorem e18760 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (1:X)) (L (b x (1:X)) x y)) (b x (1:X)) z) = (a (L y x (b z (1:X))) x x) :=
  (Eq.symm (e12439 (a (L y x (b z (1:X))) x x) (b (a x x (L y x (b z (1:X)))) (1:X)) (L (b (b x (1:X)) (L (b x (1:X)) x y)) (b x (1:X)) z) (Eq.symm (e17489 x (L y x (b z (1:X))))) (e18759 x y z)))
theorem e18761 [Identities X] [FlexibleAll X] (x y z : X) : ((s x (b y (1:X)))*(L (b y (1:X)) y z)) = (x*(a (L z y (b x (1:X))) y y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18760 y z x))) (e16963 x (b y (1:X)) y z)))
theorem e18762 [Identities X] [FlexibleAll X] (x y z : X) : ((s x (b y (1:X)))*(L (b y (1:X)) y z)) = (x*(a z y y)) :=
  (Eq.trans (e18761 x y z) (congrArg (fun j : X => (x*j)) (e17767 z y (b x (1:X)))))
theorem e18763 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x (1:X)) x y)*(b (b x (1:X)) z)) = (z*(a y x x)) :=
  (e12526 ((L (b x (1:X)) x y)*(b (b x (1:X)) z)) ((s z (b x (1:X)))*(L (b x (1:X)) x y)) (z*(a y x x)) (e18744 x y z) (e18762 z x y))
theorem e18764 [Identities X] (x y z u w : X) : (L x (K y (L z u w)) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e3750 y u z w))) (e9796 x (L y ((b y u)*z) w) z))
theorem e18765 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(L u (K x z) y)) = (u*(a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (Eq.symm (e16822 u x z y)))) (e23 (a x y z) u))
theorem e18766 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (L y z u))*w) = (w*(a x y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (L y z u))*j)) (e18764 w x y z u))) (e18765 x y (L y z u) w))
theorem e18767 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(y*(a z x x))) = ((L (b x (1:X)) x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e18763 x z y))) (e3884 (b x (1:X)) x z y))
theorem e18768 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x (1:X))*(y*(a z x (L x u w)))) = ((L (b x (1:X)) x (L z u w))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(y*j))) (e18017 z u w x))) (e18767 x y (L z u w)))
theorem e18769 [Identities X] [FlexibleAll X] (x y z u w : X) : (((b x (1:X))*y)*(a z x (L x u w))) = ((L (b x (1:X)) x (L z u w))*y) :=
  (Eq.symm (e12425 (b x (1:X)) ((L (b x (1:X)) x (L z u w))*y) ((L (b x (1:X)) x (L z u w))*((b x (1:X))*y)) (((b x (1:X))*y)*(a z x (L x u w))) (Eq.symm (e625 (b x (1:X)) x (L z u w) y)) (e18768 x ((b x (1:X))*y) z u w)))
theorem e18770 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (L y z u))*((b y (1:X))*w)) = ((L (b y (1:X)) y (L x z u))*w) :=
  (e12526 ((a x y (L y z u))*((b y (1:X))*w)) (((b y (1:X))*w)*(a x y (L y z u))) ((L (b y (1:X)) y (L x z u))*w) (e18766 x y z u ((b y (1:X))*w)) (e18769 y w x z u))
theorem e18771 [Identities X] (x y z u w : X) : (x*(b (L x y z) (b x u))) = w → (b (L x y z) u) = w :=
  fun h1 => (e12609 x (b (L x y z) u) w (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e9143 x y z u))) h1))
theorem e18772 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y y)*(b y z)) = (b (L y y x) z) :=
  (Eq.symm (e18771 y y x z ((a x y y)*(b y z)) (e18159 y x (b y z))))
theorem e18773 [Identities X] [FlexibleAll X] (x y z u : X) : (R ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) u x) = ((b x (1:X))*(R (b (R (b x (1:X)) u x) (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (R (b x (1:X)) u x) (1:X)) y z))) (e17222 x u))) (e1514 (b x (1:X)) u x y z)))
theorem e18774 [Identities X] [FlexibleAll X] (x y z u : X) : (R ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) u x) = ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) :=
  (Eq.trans (e18773 x y z u) (congrArg (fun j : X => ((b x (1:X))*(R (b j (1:X)) y z))) (e17222 x u)))
theorem e18775 [Identities X] [FlexibleAll X] (x y z u : X) : (R ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) u x) = (b x (R x y z)) :=
  (Eq.symm (e12439 (b x (R x y z)) ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) (R ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) u x) (Eq.symm (e1368 x y z)) (e18774 x y z u)))
theorem e18776 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b x (R x y z)) u x) = (b x (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u x)) (e1368 x y z))) (e18775 x y z u))
theorem e18777 [Identities X] [FlexibleAll X] (x y z u : X) : (R (a x y z) u x) = (L (b x (R x y z)) x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (y*z))) (e18776 x y z u))) (e17608 x y z u x)))
theorem e18778 [Identities X] [FlexibleAll X] (x y z u : X) : (R (a x y z) u x) = (a x y z) :=
  (Eq.symm (e12439 (a x y z) (L (b x (R x y z)) x (y*z)) (R (a x y z) u x) (e13151 x y z) (e18777 x y z u)))
theorem e18779 [Identities X] [FlexibleAll X] (x y z u : X) : (((a x y z)*u)*x) = ((a x y z)*(u*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(u*x))) (e18778 x y z u))) (e72 (a x y z) u x)))
theorem e18780 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y y)*((b y z)*x)) = ((b (L y y x) z)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e18772 x y z))) (e18779 x y y (b y z))))
theorem e18781 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((b x (L x y z))*u)) = ((b x (L x y z))*(b x u)) :=
  (e874 (b x (L x y z)) x u x ((b x (L x y z))*(b x u)) (e18276 x y z (b x u)))
theorem e18782 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (L x y (b y (1:X))))*(b x z)) = (b x ((a x y (b y (1:X)))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*z))) (e16982 x y))) (e18781 x y (b y (1:X)) z)))
theorem e18783 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((a x y (b y (1:X)))*z)) = ((a x y (b y (1:X)))*(b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e16982 x y))) (e18782 x y z)))
theorem e18784 [Identities X] [FlexibleAll X] (x y z : X) : ((a ((b x (1:X))*y) x (b x (1:X)))*(b ((b x (1:X))*y) z)) = (b ((b x (1:X))*y) ((a y x (b x (1:X)))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (1:X))*y) (j*z))) (e17715 (b x (1:X)) y x))) (e18783 ((b x (1:X))*y) x z)))
theorem e18785 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x (1:X))*y) ((a y x (b x (1:X)))*z)) = ((a y x (b x (1:X)))*(b ((b x (1:X))*y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b ((b x (1:X))*y) z))) (e17715 (b x (1:X)) y x))) (e18784 x y z)))
theorem e18786 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y (b y (1:X)))*(b ((b y (1:X))*x) z)) = (b ((b y (1:X))*x) ((a y y x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b y (1:X))*x) (j*z))) (e17036 x y))) (e18785 y x z)))
theorem e18787 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x (1:X))*y) ((a x x y)*z)) = ((a x x y)*(b ((b x (1:X))*y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b ((b x (1:X))*y) z))) (e17036 y x))) (e18786 y x z)))
theorem e18788 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b x ((s x (L y z u))*y)) x) = w → (b x (y*(b (L y z u) x))) = w :=
  fun h1 => (e12952 (y*(b (L y z u) x)) x w (Eq.trans (congrArg (fun j : X => (T j x)) (e18040 y z u x)) h1))
theorem e18789 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (s x (L (b y (L y z u)) y x))) = (b ((s x y)*(L y z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e16963 x y z u))) (e12760 x (L (b y (L y z u)) y x))))
theorem e18790 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((s x y)*(L y z u)) x) = (b x ((s x (L y z u))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e17355 x y z u))) (e18789 x y z u)))
theorem e18791 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (x*(b (L x z u) (b x y)))) = (b ((L x z u)*(b x y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((L x z u)*(b x y)) j)) (e3 x y))) (e13200 x z u (b x y))))
theorem e18792 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*(b x u)) u) = (b (b x u) (b (L x y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x u) j)) (e15338 x y z u))) (e18791 x u y z)))
theorem e18793 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b ((s x y)*(L y z u)) x) x) = (b ((L y z u)*(b y x)) x) :=
  (Eq.trans (e12461 ((s x y)*(L y z u)) x) (congrArg (fun j : X => (b j x)) (e18034 x y z u)))
theorem e18794 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b ((s x y)*(L y z u)) x) x) = (b (b y x) (b (L y z u) x)) :=
  (Eq.symm (e12439 (b (b y x) (b (L y z u) x)) (b ((L y z u)*(b y x)) x) (T (b ((s x y)*(L y z u)) x) x) (Eq.symm (e18792 y z u x)) (e18793 x y z u)))
theorem e18795 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x ((s x (L y z u))*y)) x) = (b (b y x) (b (L y z u) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e18790 x y z u))) (e18794 x y z u))
theorem e18796 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (b (L x z u) y)) = (b y (x*(b (L x z u) y))) :=
  (Eq.symm (e18788 y x z u (b (b x y) (b (L x z u) y)) (e18795 y x z u)))
theorem e18797 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (a x x y) ((b x (1:X))*y)) (b (L (a x x y) z u) ((b x (1:X))*y))) = ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) :=
  (Eq.symm (e12439 ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) (b ((b x (1:X))*y) ((a x x y)*(b (L (a x x y) z u) ((b x (1:X))*y)))) (b (b (a x x y) ((b x (1:X))*y)) (b (L (a x x y) z u) ((b x (1:X))*y))) (Eq.symm (e18787 x y (b (L (a x x y) z u) ((b x (1:X))*y)))) (e18796 (a x x y) ((b x (1:X))*y) z u)))
theorem e18798 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((a x y y)*((b y (1:X))*x)) (b (L (a y y x) z u) ((b y (1:X))*x))) = ((a y y x)*(b ((b y (1:X))*x) (b (L (a y y x) z u) ((b y (1:X))*x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (L (a y y x) z u) ((b y (1:X))*x)))) (e18281 y x ((b y (1:X))*x)))) (e18797 y x z u))
theorem e18799 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) = (b ((b (L x x y) (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (L (a x x y) z u) ((b x (1:X))*y)))) (e18780 y x (1:X)))) (e18798 y x z u)))
theorem e18800 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) = (b ((L (b x (1:X)) x y)*y) (b (L (a x x y) z u) ((b x (1:X))*y))) :=
  (Eq.trans (e18799 x y z u) (congrArg (fun j : X => (b (j*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) (Eq.symm (e17398 x y))))
theorem e18801 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) = (b (b x y) (b (L (a x x y) z u) ((b x (1:X))*y))) :=
  (Eq.trans (e18800 x y z u) (congrArg (fun j : X => (b j (b (L (a x x y) z u) ((b x (1:X))*y)))) (e12750 x y)))
theorem e18802 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) = (b (b x y) (b (a x x (L y z u)) ((b x (1:X))*y))) :=
  (Eq.trans (e18801 x y z u) (congrArg (fun j : X => (b (b x y) (b j ((b x (1:X))*y)))) (Eq.symm (e17590 x y z u))))
theorem e18803 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) = (b (b x y) ((a (L y z u) x x)*((b x (1:X))*y))) :=
  (Eq.trans (e18802 x y z u) (congrArg (fun j : X => (b (b x y) j)) (e18281 x (L y z u) ((b x (1:X))*y))))
theorem e18804 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) = (b (b x y) ((a y x (L x z u))*((b x (1:X))*y))) :=
  (Eq.trans (e18803 x y z u) (congrArg (fun j : X => (b (b x y) (j*((b x (1:X))*y)))) (e18017 y z u x)))
theorem e18805 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) (b (L (a x x y) z u) ((b x (1:X))*y)))) = (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) :=
  (Eq.trans (e18804 x y z u) (congrArg (fun j : X => (b (b x y) j)) (e18770 y x z u y)))
theorem e18806 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) (b (a x x (L y z u)) ((b x (1:X))*y)))) = (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b ((b x (1:X))*y) (b j ((b x (1:X))*y))))) (Eq.symm (e17590 x y z u)))) (e18805 x y z u))
theorem e18807 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) ((a (L y z u) x x)*((b x (1:X))*y)))) = (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b ((b x (1:X))*y) j))) (e18281 x (L y z u) ((b x (1:X))*y)))) (e18806 x y z u))
theorem e18808 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) ((a y x (L x z u))*((b x (1:X))*y)))) = (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b ((b x (1:X))*y) (j*((b x (1:X))*y))))) (e18017 y z u x))) (e18807 x y z u))
theorem e18809 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b ((b x (1:X))*y) ((L (b x (1:X)) x (L y z u))*y))) = (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b ((b x (1:X))*y) j))) (e18770 y x z u y))) (e18808 x y z u))
theorem e18810 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b y ((L (b x (1:X)) x (L y z u))*(b (b x (1:X)) y)))) = (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*j)) (e12773 (b x (1:X)) y x (L y z u)))) (e18809 x y z u))
theorem e18811 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b y (y*(a (L y z u) x x)))) = (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b y j))) (e18763 x (L y z u) y))) (e18810 x y z u))
theorem e18812 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(b y (y*(a y x (L x z u))))) = (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b y (y*j)))) (e18017 y z u x))) (e18811 x y z u))
theorem e18813 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) = ((a x x y)*(a y x (L x z u))) :=
  (Eq.symm (e12649 (a x x y) y (a y x (L x z u)) (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) (e18812 x y z u)))
theorem e18814 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) = (a (a y x x) z u) :=
  (Eq.symm (e12439 (a (a y x x) z u) ((a x x y)*(a y x (L x z u))) (b (b x y) ((L (b x (1:X)) x (L y z u))*y)) (Eq.symm (e18739 x y z u)) (e18813 x y z u)))
theorem e18815 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (L y z u)) = (L (a x y y) z u) :=
  (Eq.symm (e12526 (L (a x y y) z u) (a (L x z u) y y) (a x y (L y z u)) (Eq.symm (e17719 x z u y)) (e18017 x z u y)))
theorem e18816 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L y (b z (1:X)) u)) = (T x (L y z (b u (1:X)))) :=
  (Eq.symm (e12439 (T x (L y z (b u (1:X)))) (T x (L y u z)) (T x (L y (b z (1:X)) u)) (e17099 x y z u) (e17100 x y z u)))
theorem e18817 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (R y (b z (1:X)) (b u (1:X))))*(L (b y (1:X)) z u)) = ((L (b y (1:X)) z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x j)*(L (b y (1:X)) z u))) (Eq.symm (e13119 y z u)))) (e13243 x (L (b y (1:X)) z u)))
theorem e18818 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (L y (b z (1:X)) (b u (1:X))))*(L (b y (1:X)) z u)) = ((L (b y (1:X)) z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b y (1:X)) z u))) (e10247 x y (b z (1:X)) (b u (1:X))))) (e18817 x y z u))
theorem e18819 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (L y z (b (b u (1:X)) (1:X))))*(L (b y (1:X)) z u)) = ((L (b y (1:X)) z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b y (1:X)) z u))) (e18816 x y z (b u (1:X))))) (e18818 x y z u))
theorem e18820 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (L y z u))*(L (b y (1:X)) z u)) = ((L (b y (1:X)) z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (L y z j))*(L (b y (1:X)) z u))) (e12437 u))) (e18819 x y z u))
theorem e18821 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x (L (b y x) z u))*w) = (x*((K y (L x z u))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*w))) (e16930 x y z u))) (e2560 x (L (b y x) z u) w)))
theorem e18822 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x (L (b y x) z u))*w) = ((K y (L x z u))*(x*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*w))) (e16930 x y z u))) (e2577 x (L (b y x) z u) w)))
theorem e18823 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (L y z u))*(y*w)) = (y*((K x (L y z u))*w)) :=
  (Eq.symm (e12526 (y*((K x (L y z u))*w)) ((T y (L (b x y) z u))*w) ((K x (L y z u))*(y*w)) (Eq.symm (e18821 y x z u w)) (e18822 y x z u w)))
theorem e18824 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (y*z) y)) = u → (K z x) = u :=
  fun h1 => (e13593 y z x u (Eq.trans (e12525 y (y*z) x) h1))
theorem e18825 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (L x z u)) = (K y (L x z u)) :=
  (Eq.symm (e18824 (L x z u) x y (K (x*y) (L x z u)) (e16929 x z u (x*y))))
theorem e18826 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (L (b x (1:X)) y z) (x*u))*(x*(u*(L (b x (1:X)) y z)))) = ((L (b x (1:X)) y z)*(x*u)) :=
  (Eq.trans (e16884 (L (b x (1:X)) y z) x u) (congrArg (fun j : X => (j*(x*u))) (e12714 x y z u)))
theorem e18827 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (b x (1:X)) (L (x*y) z u))*(x*(y*(L (b x (1:X)) z u)))) = ((L (b x (1:X)) z u)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(y*(L (b x (1:X)) z u))))) (e7216 (b x (1:X)) z u (x*y)))) (e18826 x z u y))
theorem e18828 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (x*y) (L x z u))*(x*(y*(L (b x (1:X)) z u)))) = ((L (b x (1:X)) z u)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(y*(L (b x (1:X)) z u))))) (e15862 x (x*y) z u))) (e18827 x y z u))
theorem e18829 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (L y z u))*(y*(x*(L (b y (1:X)) z u)))) = ((L (b y (1:X)) z u)*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(x*(L (b y (1:X)) z u))))) (e18825 y x z u))) (e18828 y x z u))
theorem e18830 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((K y (L x z u))*(y*(L (b x (1:X)) z u)))) = ((L (b x (1:X)) z u)*(x*y)) :=
  (e12526 (x*((K y (L x z u))*(y*(L (b x (1:X)) z u)))) ((K y (L x z u))*(x*(y*(L (b x (1:X)) z u)))) ((L (b x (1:X)) z u)*(x*y)) (Eq.symm (e18823 y x z u (y*(L (b x (1:X)) z u)))) (e18829 y x z u))
theorem e18831 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((T y (L x z u))*(L (b x (1:X)) z u))) = ((L (b x (1:X)) z u)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2577 y (L x z u) (L (b x (1:X)) z u)))) (e18830 x y z u))
theorem e18832 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (1:X)) y z)*(x*u)) = (x*((L (b x (1:X)) y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18820 u x y z))) (e18831 x u y z)))
theorem e18833 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((L (b x (1:X)) y z)*(b x u))) = ((L (b x (1:X)) y z)*u) :=
  (Eq.symm (e12527 (L (b x (1:X)) y z) x u (x*((L (b x (1:X)) y z)*(b x u))) (e18832 x y z (b x u))))
theorem e18834 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((L (b x (1:X)) y z)*(b x u))) (b x u)) = (b (b x u) ((T u x)*(L (b x (1:X)) y z))) :=
  (Eq.trans (e18213 x y z (b x u)) (congrArg (fun j : X => (b (b x u) (j*(L (b x (1:X)) y z)))) (Eq.symm (e12473 u x))))
theorem e18835 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) ((T y x)*(L (b x (1:X)) z u))) = (s ((L (b x (1:X)) z u)*y) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x y))) (e18833 x z u y))) (e18834 x z u y)))
theorem e18836 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((L (b x (1:X)) y z)*u) (b x u)) = (b (s u x) (u*(L (b x (1:X)) y z))) :=
  (Eq.symm (e12526 (b (s u x) (u*(L (b x (1:X)) y z))) (b (b x u) ((T u x)*(L (b x (1:X)) y z))) (s ((L (b x (1:X)) y z)*u) (b x u)) (Eq.symm (e14864 x u (L (b x (1:X)) y z))) (e18835 x u y z)))
theorem e18837 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y y)*z) = u → (z*(a x y y)) = u :=
  fun h1 => (e12580 (a x y y) z u (Eq.trans (congrArg (fun j : X => ((a x y y)*j)) (e17798 z x y)) h1))
theorem e18838 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(a z x x)) = (b (L x x z) y) :=
  (e18837 z x (b x y) (b (L x x z) y) (e18772 z x y))
theorem e18839 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*(a z u x))) = ((b x y)*(a z u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(a z u x)))) (e17748 x (b x y) z u))) (e3411 x y (a z u x)))
theorem e18840 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x x (b y x)) z) = ((a x x y)*(b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e17579 y x))) (e18772 (b y x) x z)))
theorem e18841 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (a y z x)) = (x*(a y z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y z x))) (e17128 x (b x (1:X)) y z))) (e12751 x (a y z x))))
theorem e18842 [Identities X] [FlexibleAll X] (x y : X) : (x*(L (b x (1:X)) x y)) = (a y x x) :=
  (e12526 (x*(L (b x (1:X)) x y)) (a x x (b y (1:X))) (a y x x) (e17394 x y) (e17488 x y))
theorem e18843 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) u) x x) = (x*(L (b x (1:X)) x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e17347 x y z u))) (e18842 x (b (L x y z) u))))
theorem e18844 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) x y) = (b x (a y x x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e17488 x y))) (e17395 x y)))
theorem e18845 [Identities X] [FlexibleAll X] (x y z : X) : (x*(L (b x (1:X)) x y)) = z → (a y x x) = z :=
  fun h1 => (e12609 x (a y x x) z (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e18844 x y))) h1))
theorem e18846 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b (L x y z) u) x x) = w → (a u x x) = w :=
  fun h1 => (e18845 x u w (Eq.trans (Eq.symm (e18843 x y z u)) h1))
theorem e18847 [Identities X] [FlexibleAll X] (x y z u w : X) : (a ((b x y)*(a z u x)) w x) = (a (y*(a z u x)) w x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w x)) (e18839 x y z u))) (e17294 x (y*(a z u x)) w))
theorem e18848 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x x y) z) u x) = (a (z*(a y x x)) u x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u x)) (e18838 x z y))) (e18847 x z y x u))
theorem e18849 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*(a y z z)) z z) = (a x z z) :=
  (Eq.symm (e18846 z z y x (a (x*(a y z z)) z z) (e18848 z y x z)))
theorem e18850 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (a y x x)) y) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e18844 x y))) (e13135 x y))
theorem e18851 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (b x (1:X)) (a (y*(a z x x)) (b x (1:X)) (b x (1:X)))) (y*(a z x x))) = ((L (b x (1:X)) x z)*y) :=
  (e12526 (b (b (b x (1:X)) (a (y*(a z x x)) (b x (1:X)) (b x (1:X)))) (y*(a z x x))) ((b x (1:X))*(y*(a z x x))) ((L (b x (1:X)) x z)*y) (e18850 (b x (1:X)) (y*(a z x x))) (e18767 x y z))
theorem e18852 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (b x (1:X)) (a (y*(a z x x)) x x)) (y*(a z x x))) = ((L (b x (1:X)) x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x (1:X)) j) (y*(a z x x)))) (e17587 (y*(a z x x)) x))) (e18851 x y z))
theorem e18853 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (b x (1:X)) (a y x x)) (y*(a z x x))) = ((L (b x (1:X)) x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x (1:X)) j) (y*(a z x x)))) (e18849 y z x))) (e18852 x y z))
theorem e18854 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a y x x)) (y*(a z x x))) = ((L (b x (1:X)) x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(a z x x)))) (e18841 x y x))) (e18853 x y z))
theorem e18855 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x x (b y x)) (y*(a z x x))) = ((L (b x (1:X)) x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(a z x x)))) (Eq.symm (e17793 x y)))) (e18854 x y z))
theorem e18856 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x y)*(b x (y*(a z x x)))) = ((L (b x (1:X)) x z)*y) :=
  (e12526 ((a x x y)*(b x (y*(a z x x)))) (b (L x x (b y x)) (y*(a z x x))) ((L (b x (1:X)) x z)*y) (Eq.symm (e18840 x y (y*(a z x x)))) (e18855 x y z))
theorem e18857 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x y)*((b x y)*(a z x x))) = ((L (b x (1:X)) x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*j)) (e18839 x y z x))) (e18856 x y z))
theorem e18858 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x y)*(b (L x x z) y)) = ((L (b x (1:X)) x z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*j)) (e18838 x y z))) (e18857 x y z))
theorem e18859 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(a z x (L x u w))) = (b (L x x (L z u w)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e18017 z u w x))) (e18838 x y (L z u w)))
theorem e18860 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) x (K y z)) = (b x y) :=
  (e12526 (L (b x y) x (K y z)) (L (b x y) x (K (b z (1:X)) y)) (b x y) (Eq.symm (e15857 (b x y) x z y)) (e15816 x y (b z (1:X))))
theorem e18861 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y z)*(b y x)) = ((b y x)*(a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a x y z))) (e18860 y x z))) (e13393 (b y x) y x z)))
theorem e18862 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*(a y x (b x (1:X)))) = ((b x (1:X))*y) :=
  (e12642 (b x y) ((b x (1:X))*y) (a y x (b x (1:X))) (e17015 x y))
theorem e18863 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*(a x x y)) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e17036 y x))) (e18862 x y))
theorem e18864 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((a x x y)*((L (b (a x x y) (1:X)) z u)*(b x y))) (b x y)) = (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) :=
  (Eq.trans (e18213 (a x x y) z u (b x y)) (congrArg (fun j : X => (b (b x y) (j*(L (b (a x x y) (1:X)) z u)))) (e18863 x y)))
theorem e18865 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((a x x y)*((L (a y x x) z u)*(b x y))) (b x y)) = (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((a x x y)*((L j z u)*(b x y))) (b x y))) (e17489 x y))) (e18864 x y z u))
theorem e18866 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((a x x y)*((a y x (L x z u))*(b x y))) (b x y)) = (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((a x x y)*(j*(b x y))) (b x y))) (Eq.symm (e18815 y x z u)))) (e18865 x y z u))
theorem e18867 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((a x x y)*((b x y)*(a y x (L x z u)))) (b x y)) = (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((a x x y)*j) (b x y))) (e18861 y x (L x z u)))) (e18866 x y z u))
theorem e18868 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) = (s ((a x x y)*(b (L x x (L y z u)) y)) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((a x x y)*j) (b x y))) (e18859 x y y z u))) (e18867 x y z u)))
theorem e18869 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) = (s ((L (b x (1:X)) x (L y z u))*y) (b x y)) :=
  (Eq.trans (e18868 x y z u) (congrArg (fun j : X => (s j (b x y))) (e18858 x y (L y z u))))
theorem e18870 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) = (b (s y x) (y*(L (b x (1:X)) x (L y z u)))) :=
  (Eq.symm (e12439 (b (s y x) (y*(L (b x (1:X)) x (L y z u)))) (s ((L (b x (1:X)) x (L y z u))*y) (b x y)) (b (b x y) (((b x (1:X))*y)*(L (b (a x x y) (1:X)) z u))) (Eq.symm (e18836 x x (L y z u) y)) (e18869 x y z u)))
theorem e18871 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b (b x z) ((T z x)*y))) = (a (b x z) x y) :=
  (Eq.symm (Eq.trans (e13206 (b x z) x y) (congrArg (fun j : X => (b (x*y) (b (b x z) (j*y)))) (Eq.symm (e12473 z x)))))
theorem e18872 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b (s z x) (z*y))) = (a (b x z) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e14864 x z y))) (e18871 x y z))
theorem e18873 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x y) x (b x z)) = (b z (b (s y x) (y*(b x z)))) :=
  (Eq.symm (e12526 (b z (b (s y x) (y*(b x z)))) (b (x*(b x z)) (b (s y x) (y*(b x z)))) (a (b x y) x (b x z)) (Eq.symm (e13058 x z (b (s y x) (y*(b x z))))) (e18872 x (b x z) y)))
theorem e18874 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((b x (L x y z))*(b x u))) = ((b x (L x y z))*u) :=
  (Eq.symm (e12527 (b x (L x y z)) x u (x*((b x (L x y z))*(b x u))) (e18276 x y z (b x u))))
theorem e18875 [Identities X] [FlexibleAll X] (x y z : X) : ((L x (b y z) y)*(b x z)) = (s (y*((b y z)*x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x (b y z) y)*(b x j))) (e3 y z))) (e17520 x (b y z) y))

end AimBound.Cert
