import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq004

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:4755. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e2522 [Identities X] (x y z : X) : (x*(b (T x y) z)) = (b (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (Eq.symm (e2348 x y)))) (e2028 x y z)))
theorem e2523 [Identities X] (x y z : X) : (x*(b (T x y) z)) = ((K y x)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (Eq.symm (e2347 y x)))) (e2029 x y z)))
theorem e2524 [Identities X] (x y z : X) : (b (K x y) z) = ((K y x)*z) :=
  (Eq.trans (Eq.symm (e2522 x y z)) (e2523 x y z))
theorem e2525 [Identities X] (x y : X) : (x*(T (b x (1:X)) y)) = (K (s (1:X) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2348 (s (1:X) x) y))) (e949 x y)))
theorem e2526 [Identities X] (x y z : X) : (x*(T (b x y) z)) = (y*(K (s (1:X) (b y x)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e2525 (b y x) z))) (e254 y x z)))
theorem e2527 [Identities X] (x y z : X) : ((x*y)*(T (b (x*y) y) z)) = (y*(K (s (1:X) (T x y)) z)) :=
  (Eq.trans (e2526 (x*y) y z) (congrArg (fun j : X => (y*(K (s (1:X) j) z))) (Eq.symm (e13 x y))))
theorem e2528 [Identities X] (x y z : X) : ((x*y)*(T (b (x*y) y) z)) = ((K (s (1:X) x) z)*y) :=
  (Eq.trans (e484 x y z) (congrArg (fun j : X => (j*y)) (e2525 x z)))
theorem e2529 [Identities X] (x y z : X) : (x*(K (s (1:X) (T y x)) z)) = ((K (s (1:X) y) z)*x) :=
  (Eq.trans (Eq.symm (e2527 y x z)) (e2528 y x z))
theorem e2530 [Identities X] (x y z : X) : (K (s (1:X) (T x y)) z) = (T (K (s (1:X) x) z) y) :=
  (Eq.symm (e25 y (K (s (1:X) (T x y)) z) (K (s (1:X) x) z) (e2529 y x z)))
theorem e2531 [Identities X] (x y z : X) : (K (s (1:X) (T (b x (1:X)) y)) z) = (T (K x z) y) :=
  (Eq.trans (e2530 (b x (1:X)) y z) (congrArg (fun j : X => (T (K j z) y)) (e165 (1:X) x)))
theorem e2532 [Identities X] (x y z : X) : (K (b (T (b x (1:X)) y) (1:X)) z) = (T (K x z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2531 x y z)) (e1140 (T (b x (1:X)) y) z)))
theorem e2533 [Identities X] (x y : X) : (s (1:X) (K x y)) = (K y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e2399 y x))) (e165 (1:X) (K y x)))
theorem e2534 [Identities X] (x y z : X) : (K x (b (T (b y (1:X)) z) (1:X))) = (s (1:X) (T (K y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e2532 y z x))) (e2533 (b (T (b y (1:X)) z) (1:X)) x)))
theorem e2535 [Identities X] (x y z : X) : (K x (b (T (b y (1:X)) z) (1:X))) = (T (K x y) z) :=
  (Eq.trans (e2498 x (b y (1:X)) z) (congrArg (fun j : X => (T j z)) (e2432 x y)))
theorem e2536 [Identities X] (x y z : X) : (s (1:X) (T (K x y) z)) = (T (K y x) z) :=
  (Eq.trans (Eq.symm (e2534 y x z)) (e2535 y x z))
theorem e2537 [Identities X] (x y : X) : (K x y) = ((s (1:X) (T y x))*y) :=
  (Eq.symm (Eq.trans (e1027 y x) (Eq.symm (e2347 x y))))
theorem e2538 [Identities X] (x y z : X) : ((T (K x y) z)*(K y x)) = (K z (K y x)) :=
  (Eq.symm (Eq.trans (e2537 z (K y x)) (congrArg (fun j : X => (j*(K y x))) (e2536 y x z))))
theorem e2539 [Identities X] (x y : X) : (K x y) = ((T x y)*(b x (1:X))) :=
  (Eq.symm (Eq.trans (e460 x y) (Eq.symm (e2348 x y))))
theorem e2540 [Identities X] (x y z : X) : ((T (K x y) z)*(K y x)) = (K (K x y) z) :=
  (Eq.symm (Eq.trans (e2539 (K x y) z) (congrArg (fun j : X => ((T (K x y) z)*j)) (e2399 x y))))
theorem e2541 [Identities X] (x y z : X) : (K (K x y) z) = (K z (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2538 x y z)) (e2540 x y z)))
theorem e2542 [Identities X] (x y z : X) : (x*(K (K y z) x)) = (T x (K z y)) :=
  (Eq.symm (Eq.trans (e2349 x (K z y)) (congrArg (fun j : X => (x*j)) (Eq.symm (e2541 y z x)))))
theorem e2543 [Identities X] (x y : X) : ((x*(K y x))*y) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*y)) (Eq.symm (e2348 y x)))) (e1617 x y))
theorem e2544 [Identities X] (x y z : X) : ((T x (K y z))*(K z y)) = ((K z y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z y))) (e2542 x z y))) (e2543 x (K z y)))
theorem e2545 [Identities X] (x y z : X) : (((K x y)*z)*(K y x)) = (T z (K y x)) :=
  (e16 (T z (K y x)) (K x y) ((K x y)*z) (((K x y)*z)*(K y x)) (e2544 z y x) (e2474 ((K x y)*z) y x))
theorem e2546 [Identities X] (x y z : X) : ((b (K x y) z)*(K x y)) = (T z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (Eq.symm (e2524 x y z)))) (e2545 y x z))
theorem e2547 [Identities X] (x y z : X) : (s (T x (K y z)) (K y z)) = (b (K y z) x) :=
  (e19 (b (K y z) x) (K y z) (T x (K y z)) (e2546 y z x))
theorem e2548 [Identities X] (x y z u : X) : ((x*(T y z))*y) = (u*(T y z)) → (x*y) = u :=
  fun h1 => (e18 (x*y) (T y z) u (Eq.trans (Eq.symm (e393 x y z)) h1))
theorem e2549 [Identities X] (x y z u : X) : (x*(T y z)) = (u*y) → ((s u (T y z))*y) = x :=
  fun h1 => (e2548 (s u (T y z)) y z x (Eq.trans (congrArg (fun j : X => (j*y)) (e17 u (T y z))) (Eq.symm h1)))
theorem e2550 [Identities X] (x y : X) : ((s x (T y x))*y) = (T x y) :=
  (e2549 (T x y) y x x (e1743 x y))
theorem e2551 [Identities X] (x y : X) : (s (T x y) y) = (s x (T y x)) :=
  (e19 (s x (T y x)) y (T x y) (e2550 x y))
theorem e2552 [Identities X] (x y : X) : (b (s (T x y) y) x) = (T y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (Eq.symm (e2551 x y)))) (e97 x (T y x)))
theorem e2553 [Identities X] (x y z : X) : (b (b (K x y) z) z) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e2547 z x y))) (e2552 z (K x y)))
theorem e2554 [Identities X] (x y z : X) : (b ((K x y)*z) z) = (T (K y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e2524 y x z))) (e2553 y x z))
theorem e2555 [Identities X] (x y z : X) : (((K x y)*z)*(T (K y x) z)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (e2554 x y z))) (e3 ((K x y)*z) z))
theorem e2556 [Identities X] (x y z : X) : (((K x y)*z)*(K (T y z) x)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (Eq.symm (e2521 y z x)))) (e2555 x y z))
theorem e2557 [Identities X] (x y z : X) : (x*(K y (T z x))) = ((K y z)*x) :=
  (e2501 ((K y z)*x) (T z x) y x (e2556 y z x))
theorem e2558 [Identities X] (x y z : X) : (K x (T y z)) = (T (K x y) z) :=
  (Eq.symm (e25 z (K x (T y z)) (K x y) (e2557 z x y)))
theorem e2559 [Identities X] (x y z : X) : ((K x y)*(K z (K y x))) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (e2349 (K x y) z) (congrArg (fun j : X => ((K x y)*j)) (e2541 x y z))))
theorem e2560 [Identities X] (x y z : X) : (x*((K x y)*z)) = ((T x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*z))) (Eq.symm (e2347 x y)))) (e1742 x y z))
theorem e2561 [Identities X] (x y z u : X) : ((T x y)*z) = (x*u) → ((K x y)*z) = u :=
  fun h1 => (e24 x ((K x y)*z) u (Eq.trans (e2560 x y z) h1))
theorem e2562 [Identities X] (x y z : X) : (K (T x y) z) = (K x (T z y)) :=
  (Eq.trans (e2521 x y z) (Eq.symm (e2558 x z y)))
theorem e2563 [Identities X] (x y : X) : (T x y) = ((K x y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e2348 x y)))) (e1159 x y)))
theorem e2564 [Identities X] (x y z : X) : ((K x (T y z))*(T x z)) = (T (T x z) y) :=
  (Eq.symm (Eq.trans (e2563 (T x z) y) (congrArg (fun j : X => (j*(T x z))) (e2562 x z y))))
theorem e2565 [Identities X] (x y z : X) : ((K x (K y z))*(T x y)) = (T (T x y) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(T x y))) (e1888 y z))) (e2564 x (K y z) y))
theorem e2566 [Identities X] (x y : X) : (T x (K x y)) = x :=
  (e1 (K x y) x (e1888 x y))
theorem e2567 [Identities X] (x y z : X) : ((T x y)*(K x z)) = ((K x z)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x z)*(T j y))) (e2566 x z))) (e99 (K x z) x y)))
theorem e2568 [Identities X] (x y z : X) : ((T x y)*(K x (K y z))) = (T (T x y) (K y z)) :=
  (Eq.trans (e2567 x y (K y z)) (e2565 x y z))
theorem e2569 [Identities X] (x y z : X) : (x*(T (K x y) z)) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (e2349 x (T y z)) (congrArg (fun j : X => (x*j)) (e2558 x y z))))
theorem e2570 [Identities X] (x y z : X) : (b (K x y) (z*(T x y))) = (T (z*x) (K x y)) :=
  (Eq.symm (Eq.trans (e13 (z*x) (K x y)) (congrArg (fun j : X => (b (K x y) j)) (e2442 z x y))))
theorem e2571 [Identities X] (x y z : X) : (b (K x y) (z*(T x y))) = (x*(T z (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e13 z (T x y))))) (e2522 x y (z*(T x y)))))
theorem e2572 [Identities X] (x y z : X) : (T (x*y) (K y z)) = (y*(T x (T y z))) :=
  (Eq.trans (Eq.symm (e2570 y z x)) (e2571 y z x))
theorem e2573 [Identities X] (x y z : X) : (x*(T (s y x) (T x z))) = (T y (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K x z))) (e17 y x))) (e2572 (s y x) x z)))
theorem e2574 [Identities X] (x y z u : X) : (T x (K y z)) = (y*u) → (T (s x y) (T y z)) = u :=
  fun h1 => (e24 y (T (s x y) (T y z)) u (Eq.trans (e2573 y x z) h1))
theorem e2575 [Identities X] (x y z : X) : ((T x y)*(T z (K x y))) = (x*(z*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e23 (K x y) z))) (e2560 x y (T z (K x y)))))
theorem e2576 [Identities X] (x y z : X) : ((T x y)*(T z (K x y))) = ((x*z)*(K x y)) :=
  (Eq.trans (e2575 x y z) (Eq.symm (e2463 x z y)))
theorem e2577 [Identities X] (x y z : X) : ((K x y)*(x*z)) = ((T x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*z))) (Eq.symm (e2348 x y)))) (e1653 x y z))
theorem e2578 [Identities X] (x y z : X) : ((K x y)*(x*(T z (K x y)))) = ((x*z)*(K x y)) :=
  (Eq.trans (e2577 x y (T z (K x y))) (e2576 x y z))
theorem e2579 [Identities X] (x y z : X) : (T (x*y) (K x z)) = (x*(T y (K x z))) :=
  (e25 (K x z) (x*(T y (K x z))) (x*y) (e2578 x z y))
theorem e2580 [Identities X] (x y z : X) : (T (s (x*y) x) (T x z)) = (T y (K x z)) :=
  (e2574 (x*y) x z (T y (K x z)) (e2579 x y z))
theorem e2581 [Identities X] (x y z : X) : (T (T x y) (K y z)) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T y z))) (e65 y x))) (e2580 y (T x y) z)))
theorem e2582 [Identities X] (x y z : X) : (T (T x y) (K y z)) = (x*(T (K x y) z)) :=
  (Eq.trans (e2581 x y z) (Eq.symm (e2569 x y z)))
theorem e2583 [Identities X] (x y z : X) : ((T x y)*(K x (K y z))) = (x*(T (K x y) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2568 x y z))) (e2582 x y z))
theorem e2584 [Identities X] (x y z : X) : ((K x y)*(K x (K y z))) = (T (K x y) z) :=
  (e2561 x y (K x (K y z)) (T (K x y) z) (e2583 x y z))
theorem e2585 [Identities X] (x y z : X) : (K x (K y z)) = (K z (K y x)) :=
  (e2 (K x y) (K z (K y x)) (T (K x y) z) (K x (K y z)) (e2559 x y z) (e2584 x y z))
theorem e2586 [Identities X] (x y z : X) : (b (K x (K y z)) (1:X)) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2541 z y x))) (e2399 (K z y) x))
theorem e2587 [Identities X] (x y z : X) : (b (K x (K y z)) (1:X)) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2585 z y x))) (e2586 z y x))
theorem e2588 [Identities X] (x y z : X) : (K (K x y) z) = (K y (K z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2587 z x y)) (e2399 z (K x y))))
theorem e2589 [Identities X] (x y z : X) : (K (K x y) z) = (K x (K y z)) :=
  (Eq.symm (e2 (K x y) (K (K x y) z) (T (K x y) z) (K x (K y z)) (Eq.symm (e2349 (K x y) z)) (e2584 x y z)))
theorem e2590 [Identities X] (x y z : X) : (K x (K y z)) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (e2588 z x y)) (e2589 z x y))
theorem e2591 [Identities X] (x y z : X) : ((K x y)*(K z (K x y))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2590 x y z))) (e2584 x y z))
theorem e2592 [Identities X] (x y : X) : (T (x*(K y x)) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) y)) (Eq.symm (e2347 y x)))) (e2244 x y))
theorem e2593 [Identities X] (x y z : X) : (T (T (K x y) z) z) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e2591 x y z))) (e2592 (K x y) z))
theorem e2594 [Identities X] (x y z : X) : (T (K x (T y z)) z) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (Eq.symm (e2558 x y z)))) (e2593 x y z))
theorem e2595 [Identities X] (x y z : X) : ((K x (T y z))*z) = (z*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e2594 x y z))) (e23 z (K x (T y z)))))
theorem e2596 [Identities X] (x y z : X) : (K x (T (b (b y z) (1:X)) y)) = (K x (b (s z y) (1:X))) :=
  (e16 (K x (b (s z y) (1:X))) y (y*(K x (b (b y z) (1:X)))) (K x (T (b (b y z) (1:X)) y)) (e2500 x z y) (e2595 x (b (b y z) (1:X)) y))
theorem e2597 [Identities X] (x y z : X) : (T x (T (b (b y z) (1:X)) y)) = (x*(K x (b (s z y) (1:X)))) :=
  (Eq.trans (e2349 x (T (b (b y z) (1:X)) y)) (congrArg (fun j : X => (x*j)) (e2596 x y z)))
theorem e2598 [Identities X] (x y z : X) : (T x (T (b (b y z) (1:X)) y)) = (T x (b (s z y) (1:X))) :=
  (Eq.symm (Eq.trans (e2349 x (b (s z y) (1:X))) (Eq.symm (e2597 x y z))))
theorem e2599 [Identities X] (x y z : X) : (T x (b (s (y*z) y) (1:X))) = (T x (T (b z (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T (b j (1:X)) y))) (e9 y z))) (e2598 x y (y*z))))
theorem e2600 [Identities X] (x y z : X) : (K (T x y) (T z y)) = (K x z) :=
  (Eq.trans (e2521 x y (T z y)) (e2594 x z y))
theorem e2601 [Identities X] (x y z : X) : (K (s (x*y) x) z) = (K y (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T z x))) (e53 x y))) (e2600 (s (x*y) x) x z)))
theorem e2602 [Identities X] (x y z : X) : ((x*(s (y*z) y))*(K z (T x y))) = ((s (y*z) y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s (y*z) y))*j)) (e2601 y z x))) (e6 x (s (y*z) y)))
theorem e2603 [Identities X] (x y : X) : (K x y) = (x*(b (s (y*x) y) (1:X))) :=
  (Eq.symm (Eq.trans (e966 x y) (Eq.symm (e2385 x y))))
theorem e2604 [Identities X] (x y : X) : (b (s (x*y) x) (1:X)) = (b y (K y x)) :=
  (Eq.symm (e117 y (b (s (x*y) x) (1:X)) (K y x) (Eq.symm (e2603 y x))))
theorem e2605 [Identities X] (x y z : X) : ((K x (b y (K y z)))*z) = (z*(K x (b (b z (z*y)) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*z)) (e2604 z y))) (e2500 x (z*y) z))
theorem e2606 [Identities X] (x y z : X) : ((K x (b y (K y z)))*z) = (z*(K x (b y (1:X)))) :=
  (Eq.trans (e2605 x y z) (congrArg (fun j : X => (z*(K x (b j (1:X))))) (e9 z y)))
theorem e2607 [Identities X] (x y z : X) : (K x (T (b y (1:X)) z)) = (K x (b y (K y z))) :=
  (e16 (K x (b y (K y z))) z (z*(K x (b y (1:X)))) (K x (T (b y (1:X)) z)) (e2606 x y z) (e2595 x (b y (1:X)) z))
theorem e2608 [Identities X] (x y z : X) : (K x (b (s (y*z) y) (1:X))) = (K x (T (b z (1:X)) y)) :=
  (Eq.symm (Eq.trans (e2607 x z y) (congrArg (fun j : X => (K x j)) (Eq.symm (e2604 y z)))))
theorem e2609 [Identities X] (x y : X) : (x*(s (y*(b x (1:X))) y)) = (K y (b x (1:X))) :=
  (Eq.trans (e1623 x y) (Eq.symm (e2348 y (b x (1:X)))))
theorem e2610 [Identities X] (x y z : X) : ((x*y)*(s (z*(b (x*y) x)) z)) = (x*(K z (b y (1:X)))) :=
  (Eq.trans (e81 x y z) (congrArg (fun j : X => (x*j)) (e2609 y z)))
theorem e2611 [Identities X] (x y z : X) : (((x*y)*(s (z*(b (x*y) x)) z))*y) = ((x*y)*(K z (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2610 (x*y) y z)) (e75 (x*y) y z x)))
theorem e2612 [Identities X] (x y z : X) : ((x*(K y (b z (1:X))))*z) = ((x*z)*(K y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e2610 x z y))) (e2611 x z y))
theorem e2613 [Identities X] (x y : X) : ((x*y)*(K x (b y (1:X)))) = ((T x (b y (1:X)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e2349 x (b y (1:X)))))) (e2612 x x y)))
theorem e2614 (x y z u : X) : (b x (x*(y*z))) = (y*u) → u = z :=
  fun h1 => (e24 y u z (Eq.trans (Eq.symm h1) (Eq.symm (Eq.symm (e9 x (y*z))))))
theorem e2615 [Identities X] (x y z : X) : ((K x y)*((K y x)*z)) = z :=
  (e2614 (K x y) (K y x) z ((K x y)*((K y x)*z)) (e2524 x y ((K x y)*((K y x)*z))))
theorem e2616 [Identities X] (x y z u : X) : ((K x y)*z) = u → ((K y x)*u) = z :=
  fun h1 => (e24 (K x y) ((K y x)*u) z (Eq.trans (e2615 x y u) (Eq.symm h1)))
theorem e2617 [Identities X] (x y z : X) : (x*(b (s (y*x) y) z)) = ((K x y)*z) :=
  (Eq.trans (e1717 x y z) (congrArg (fun j : X => (j*z)) (Eq.symm (e2347 x y))))
theorem e2618 [Identities X] (x y z : X) : ((K x y)*((s (y*x) y)*z)) = (x*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e9 (s (y*x) y) z))) (e2617 x y ((s (y*x) y)*z))))
theorem e2619 [Identities X] (x y z : X) : ((K x y)*(y*z)) = ((s (x*y) x)*z) :=
  (e2616 y x ((s (x*y) x)*z) (y*z) (e2618 y x z))
theorem e2620 [Identities X] (x y z : X) : (K x (K y z)) = (K y (K x z)) :=
  (Eq.trans (Eq.symm (e2587 y z x)) (e2586 y z x))
theorem e2621 [Identities X] (x y z : X) : (x*(K y (K z x))) = (T x (K z y)) :=
  (Eq.symm (Eq.trans (e2349 x (K z y)) (congrArg (fun j : X => (x*j)) (e2585 x z y))))
theorem e2622 [Identities X] (x y z : X) : (x*(K y (K z x))) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2620 z y x))) (e2621 x z y))
theorem e2623 [Identities X] (x y z : X) : (T x (K y z)) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (e2622 x y z)) (e2621 x y z))
theorem e2624 [Identities X] (x y z : X) : (K x (b (y*z) y)) = (K x (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e9 y z))) (e2484 x y (y*z))))
theorem e2625 [Identities X] (x y z : X) : (((b (x*y) x)*z)*(K z (b y (1:X)))) = (z*(b (x*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b (x*y) x)*z)*j)) (e2624 z x y))) (e6 (b (x*y) x) z))
theorem e2626 [Identities X] (x y z : X) : ((b (x*y) x)*(T z (b y (1:X)))) = (z*(b (x*y) x)) :=
  (Eq.trans (Eq.symm (e2442 (b (x*y) x) z (b y (1:X)))) (e2625 x y z))
theorem e2627 [Identities X] (x y z : X) : (T x (b (y*z) y)) = (T x (b z (1:X))) :=
  (Eq.symm (e448 (b (y*z) y) x (b z (1:X)) (T x (b (y*z) y)) (e2626 y z (T x (b (y*z) y)))))
theorem e2628 [Identities X] (x y z : X) : (T x (b (b y z) (1:X))) = (T x (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j y))) (e3 y z))) (e2627 x y (b y z))))
theorem e2629 [Identities X] (x y : X) : (s (T x (b y (1:X))) y) = (x*(s (s x y) x)) :=
  (e19 (x*(s (s x y) x)) y (T x (b y (1:X))) (e1630 x y))
theorem e2630 [Identities X] (x y : X) : (s (T x (b (b y x) (1:X))) (b y x)) = (x*(s y x)) :=
  (Eq.trans (e2629 x (b y x)) (congrArg (fun j : X => (x*(s j x))) (e165 x y)))
theorem e2631 [Identities X] (x y : X) : (s (T x (b x y)) (b y x)) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y x))) (e2628 x y x))) (e2630 x y))
theorem e2632 [Identities X] (x y : X) : (s (T x (b x (y*x))) (b (y*x) x)) = (x*y) :=
  (Eq.trans (e2631 x (y*x)) (congrArg (fun j : X => (x*j)) (e15 y x)))
theorem e2633 [Identities X] (x y : X) : (s (T x (T y x)) (b (y*x) x)) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x j) (b (y*x) x))) (Eq.symm (e13 y x)))) (e2632 x y))
theorem e2634 [Identities X] (x y : X) : (s (T x y) (b (y*x) x)) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (y*x) x))) (e1744 x y))) (e2633 x y))
theorem e2635 [Identities X] (x y : X) : (T x y) = ((x*y)*(b (y*x) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (y*x) x))) (e2634 x y))) (e17 (T x y) (b (y*x) x))))
theorem e2636 [Identities X] (x y z : X) : (x*(b ((K y z)*x) x)) = ((K z y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2554 y z x)))) (e23 x (K z y)))
theorem e2637 [Identities X] (x y z : X) : (b ((K x y)*z) z) = (K y (T x z)) :=
  (Eq.symm (e2 z (b ((K x y)*z) z) ((K y x)*z) (K y (T x z)) (e2636 z x y) (e2557 z y x)))
theorem e2638 [Identities X] (x y z u : X) : ((x*y)*(K z (K u y))) = (x*(T y (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e2590 z u y)))) (e2442 x y (K z u)))
theorem e2639 [Identities X] (x y z : X) : ((T (K x y) z)*(T x z)) = (T (T x z) y) :=
  (Eq.symm (Eq.trans (e2563 (T x z) y) (congrArg (fun j : X => (j*(T x z))) (e2521 x z y))))
theorem e2640 [Identities X] (x y z : X) : (T (T x y) (T z y)) = ((K x z)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e2594 x z y))) (e2639 x (T z y) y)))
theorem e2641 [Identities X] (x y z : X) : (x*((K y z)*(T y x))) = ((T y (T z x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2640 y x z))) (e99 x y (T z x)))
theorem e2642 [Identities X] (x y z : X) : ((T x (T y z))*z) = (x*(z*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2595 x y z))) (e2560 x (T y z) z)))
theorem e2643 [Identities X] (x y z : X) : (x*((K y z)*(T y x))) = (y*(x*(K y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e2641 x y z))) (e2642 y z x))
theorem e2644 [Identities X] (x y z u : X) : (b x (y*(x*(K y z)))) = ((K y z)*u) → (T y x) = u :=
  fun h1 => (Eq.symm (e2614 x (K y z) (T y x) u (Eq.trans (congrArg (fun j : X => (b x j)) (e2643 x y z)) h1)))
theorem e2645 [Identities X] (x y z : X) : (s (x*(T y z)) y) = (x*(K y z)) :=
  (Eq.trans (e402 x y z) (e2443 x y z))
theorem e2646 [Identities X] (x y z : X) : (b (x*(K y z)) (x*(T y z))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(T y z)))) (e2645 x y z))) (e97 (x*(T y z)) y))
theorem e2647 [Identities X] (x y z : X) : (b (x*(K y z)) (x*(T y z))) = (L y (K y z) x) :=
  (Eq.symm (Eq.trans (e30 y (K y z) x) (congrArg (fun j : X => (b (x*(K y z)) (x*j))) (Eq.symm (e2563 y z)))))
theorem e2648 [Identities X] (x y z : X) : (L x (K x y) z) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e2646 z x y)) (e2647 z x y)))
theorem e2649 [Identities X] (x y z : X) : (b x ((L y z x)*(x*z))) = (z*(T y (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e77 (x*z) y z x))) (e2156 x z (T y (x*z))))
theorem e2650 [Identities X] (x y z : X) : (b x (y*(x*(K y z)))) = ((K y z)*(T y (x*(K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*(x*(K y z))))) (e2648 y z x))) (e2649 x y (K y z)))
theorem e2651 [Identities X] (x y z : X) : (T x (y*(K x z))) = (T x y) :=
  (Eq.symm (e2644 y x z (T x (y*(K x z))) (e2650 y x z)))
theorem e2652 [Identities X] (x y z u : X) : (T x (y*(T z (K x u)))) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2638 y z x u))) (e2651 x (y*z) (K u z)))
theorem e2653 [Identities X] (x y z : X) : ((K x y)*(K z x)) = ((K z x)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e1299 z x y))) (e23 (K x y) (K z x)))
theorem e2654 [Identities X] (x y z u w : X) : (K (L (T x y) z u) (T w y)) = (K (L x z u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T w y))) (Eq.symm (e41 x y z u)))) (e2600 (L x z u) y w))
theorem e2655 [Identities X] (x y z u w : X) : (L (K (T x y) (T z y)) u w) = (K (L x (s u (T x y)) w) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2654 x y (s u (T x y)) w z)) (e2509 (T x y) u w (T z y))))
theorem e2656 [Identities X] (x y z u w : X) : (K (L x (s y (T x z)) u) w) = (L (K x w) y u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y u)) (e2600 x z w))) (e2655 x z w y u)))
theorem e2657 [Identities X] (x y z u : X) : (L (K x y) (x*z) u) = (K (L x z u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x j u) y)) (e450 x z))) (e2656 x (x*z) z u y)))
theorem e2658 [Identities X] (x y z u w : X) : (L (K x y) ((T x z)*u) w) = (K (L (T x z) u w) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j ((T x z)*u) w)) (e2600 x z y))) (e2657 (T x z) (T y z) u w))
theorem e2659 [Identities X] (x y z u w : X) : (L (K x y) ((T x z)*u) w) = (K (L x u w) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2658 x y z u w))) (e2654 x z u w y))
theorem e2660 [Identities X] (x y z u w : X) : (K (L x (b (T x y) z) u) w) = (L (K x w) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x w) j u)) (e3 (T x y) z))) (e2659 x w y (b (T x y) z) u)))
theorem e2661 [Identities X] (x y z u : X) : (K (L x (b (T x y) (1:X)) z) u) = (K x u) :=
  (Eq.trans (Eq.symm (Eq.symm (e2660 x y (1:X) z u))) (e2343 (K x u) z))
theorem e2662 [Identities X] (x y : X) : (K x y) = (y*(b (T y x) (1:X))) :=
  (Eq.symm (Eq.trans (e375 y x) (Eq.symm (e2347 x y))))
theorem e2663 [Identities X] (x y z u : X) : (K (L x (b (T x y) (1:X)) z) u) = (L (K x u) (K y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x u) j z)) (Eq.symm (e2662 y x)))) (e2657 x u (b (T x y) (1:X)) z)))
theorem e2664 [Identities X] (x y z u : X) : (L (K x y) (K z x) u) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2661 x z u y)) (e2663 x z u y)))
theorem e2665 [Identities X] (x y z u : X) : ((x*(K y z))*(K z u)) = (x*((K y z)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (e2664 z u y x))) (e37 x (K y z) (K z u)))
theorem e2666 [Identities X] (x y z u : X) : ((x*(K y z))*(K z u)) = (x*((K z u)*(K y z))) :=
  (Eq.trans (e2665 x y z u) (congrArg (fun j : X => (x*j)) (Eq.symm (e2653 z u y))))
theorem e2667 [Identities X] (x y z : X) : (b (T (K x y) z) (1:X)) = (T (K y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2536 y x z))) (e97 (1:X) (T (K y x) z)))
theorem e2668 [Identities X] (x y z : X) : ((K x y)*(T (K y x) z)) = (K z (K x y)) :=
  (Eq.symm (Eq.trans (e2662 z (K x y)) (congrArg (fun j : X => ((K x y)*j)) (e2667 x y z))))
theorem e2669 [Identities X] (x y z : X) : ((K x y)*(K y (T x z))) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e2558 y x z)))) (e2668 x y z))
theorem e2670 [Identities X] (x y z : X) : ((K x y)*(K y (T x z))) = (K x (K y z)) :=
  (Eq.trans (e2669 x y z) (Eq.symm (e2590 x y z)))
theorem e2671 [Identities X] (x y z : X) : ((K x (T y z))*(K y x)) = (K y (K x z)) :=
  (Eq.trans (e2653 x (T y z) y) (e2670 y x z))
theorem e2672 [Identities X] (x y : X) : (T ((L x y x)*y) x) = (y*x) :=
  (e25 x (y*x) ((L x y x)*y) (Eq.symm (e2296 x y)))
theorem e2673 [Identities X] (x y : X) : (T x ((L x y x)*y)) = (T x (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2672 x y))) (e1744 x ((L x y x)*y))))
theorem e2674 [Identities X] (x y : X) : (T x (y*x)) = (T x (x*y)) :=
  (e2 y (T x (x*y)) ((L x y x)*y) (T x (y*x)) (e175 y x) (e2304 y x))
theorem e2675 [Identities X] (x y : X) : (T x ((L x y x)*y)) = (T x (x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2673 x y))) (e2674 x y))
theorem e2676 [Identities X] (x y : X) : (R (T x ((L x y x)*y)) y (T x (x*y))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T x j) y (T x (x*y)))) (e175 y x))) (e2309 x y (x*y)))
theorem e2677 [Identities X] (x y : X) : (R (T x (x*y)) y (T x (x*y))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (T x (x*y)))) (e2675 x y))) (e2676 x y))
theorem e2678 [Identities X] (x y z : X) : (T x (T y (y*z))) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2677 y z))) (e2494 x (T y (y*z)) z)))
theorem e2679 [Identities X] (x y z : X) : (T (s x y) (T y z)) = (T (b y x) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j y) (T y z))) (e3 y x))) (e2580 y (b y x) z))
theorem e2680 [Identities X] (x y z : X) : (T (s x y) (T y (y*z))) = (T (b y x) (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2678 (s x y) y z))) (e2679 x y z))
theorem e2681 [Identities X] (x y z : X) : (x*(T (b x y) (K x z))) = (T y (K x (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2680 y x z))) (e2573 x y (x*z)))
theorem e2682 [Identities X] (x y z : X) : (T (x*y) (K y (y*z))) = ((T x (K y z))*y) :=
  (Eq.trans (Eq.symm (e2681 y (x*y) z)) (e887 y x (K y z)))
theorem e2683 [Identities X] (x y z u : X) : (T (x*y) (K x z)) = (x*u) → (T y (K x z)) = u :=
  fun h1 => (e24 x (T y (K x z)) u (Eq.trans (Eq.symm (e2579 x y z)) h1))
theorem e2684 [Identities X] (x y z : X) : (T (x*y) (K x (x*z))) = (x*(T y (K x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T j (K x z)))) (e9 x y))) (e2681 x (x*y) z)))
theorem e2685 [Identities X] (x y z : X) : (T x (K y (y*z))) = (T x (K y z)) :=
  (e2683 y x (y*z) (T x (K y z)) (e2684 y x z))
theorem e2686 [Identities X] (x y z : X) : (T (x*y) (K y z)) = ((T x (K y z))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2682 x y z)) (e2685 (x*y) y z)))
theorem e2687 [Identities X] (x y z : X) : (((K x y)*z)*(K y x)) = (T z (K x y)) :=
  (Eq.trans (e2545 x y z) (e2623 z y x))
theorem e2688 [Identities X] (x y z u w : X) : (K (T x y) (L (T z y) u w)) = (K x (L z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) j)) (Eq.symm (e41 z y u w)))) (e2600 x y (L z u w)))
theorem e2689 [Identities X] (x y z u w : X) : (L (K (T x y) (T z y)) u w) = (K x (L z (s u (T z y)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2688 x y z (s u (T z y)) w)) (e2489 (T x y) (T z y) u w)))
theorem e2690 [Identities X] (x y z u w : X) : (K x (L y (s z (T y u)) w)) = (L (K x y) z w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z w)) (e2600 x u y))) (e2689 x u y z w)))
theorem e2691 [Identities X] (x y z u : X) : (K x (L y (b y z) u)) = (L (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j u))) (e451 z y))) (e2690 x y z (b y z) u))
theorem e2692 [Identities X] (x y z u w : X) : (L (K x y) (z*(T x u)) w) = (K (L x z w) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x j w) y)) (e15 z (T x u)))) (e2656 x (z*(T x u)) u w y)))
theorem e2693 [Identities X] (x y z u w : X) : (L (K x y) (z*(T x u)) w) = (K (L x (z*(K x u)) w) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x j w) y)) (e2645 z x u))) (e2509 x (z*(T x u)) w y)))
theorem e2694 [Identities X] (x y z u w : X) : (K (L x (y*(K x z)) u) w) = (K (L x y u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (e2692 x w y z u)) (e2693 x w y z u)))
theorem e2695 [Identities X] (x y z : X) : ((x*y)*(K (b (b (x*y) y) (1:X)) z)) = ((T x z)*y) :=
  (Eq.trans (Eq.symm (e2361 y (x*y) z)) (e887 y x z))
theorem e2696 [Identities X] (x y z u : X) : ((K x y)*(T ((K y x)*z) u)) = (z*(K (b (b z (K x y)) (1:X)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(T j u))) (e2524 x y z))) (e2361 (K x y) z u))
theorem e2697 [Identities X] (x y z u : X) : ((K x y)*(z*(K (b (b z (K y x)) (1:X)) u))) = (T ((K x y)*z) u) :=
  (e2616 y x (T ((K x y)*z) u) (z*(K (b (b z (K y x)) (1:X)) u)) (e2696 y x z u))
theorem e2698 [Identities X] (x y z u : X) : (T ((K x y)*(z*(K y x))) u) = ((K x y)*((T z u)*(K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2695 z (K y x) u))) (e2697 x y (z*(K y x)) u)))
theorem e2699 [Identities X] (x y z u w : X) : (T ((K x y)*(z*(K y x))) u) = ((K x y)*w) → ((T z u)*(K y x)) = w :=
  fun h1 => (e24 (K x y) ((T z u)*(K y x)) w (Eq.trans (Eq.symm (e2698 x y z u)) h1))
theorem e2700 [Identities X] (x y z u : X) : ((K x y)*((K y x)*(T (b (K y x) z) u))) = (T ((K x y)*z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e2361 (K y x) z u)))) (e2697 x y z u))
theorem e2701 [Identities X] (x y z u : X) : (b (K x y) (T ((K x y)*z) u)) = ((K y x)*(T (b (K y x) z) u)) :=
  (e117 (K x y) ((K y x)*(T (b (K y x) z) u)) (T ((K x y)*z) u) (e2700 x y z u))
theorem e2702 [Identities X] (x y z : X) : ((b x (T (x*y) z))*x) = (T (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e2042 y x z))) (e17 (T (y*x) z) x))
theorem e2703 [Identities X] (x y z u : X) : (((K x y)*(T (b (K x y) z) u))*(K y x)) = (T (z*(K y x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (e2701 y x z u))) (e2702 (K y x) z u))
theorem e2704 [Identities X] (x y z : X) : (b x ((T x y)*z)) = ((K x y)*z) :=
  (e117 x ((K x y)*z) ((T x y)*z) (e2560 x y z))
theorem e2705 [Identities X] (x y z : X) : ((K x y)*(b (T x y) z)) = (b x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3 (T x y) z))) (e2704 x y (b (T x y) z))))
theorem e2706 [Identities X] (x y z : X) : (T x ((K x y)*z)) = (T x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2557 z x y))) (e2651 x z (T y z)))
theorem e2707 [Identities X] (x y z : X) : (T x (b (T x y) z)) = (T x (b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2705 x y z))) (e2706 x y (b (T x y) z))))
theorem e2708 [Identities X] (x y z : X) : (s x (T y (b (T y z) x))) = (b y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e2707 y z x)))) (e451 x y))
theorem e2709 [Identities X] (x y z : X) : ((s x (T y z))*y) = (x*(K z y)) :=
  (e2549 (x*(K z y)) y z x (e2473 x z y))
theorem e2710 [Identities X] (x y z : X) : (x*(K (b (T y z) x) y)) = ((b y x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e2708 x y z))) (e2709 x y (b (T y z) x))))
theorem e2711 [Identities X] (x y z : X) : ((T x y)*(T (b (T x y) z) x)) = ((b x z)*x) :=
  (Eq.trans (e2516 (T x y) z x) (e2710 z x y))
theorem e2712 [Identities X] (x y z : X) : ((b x (y*(T x z)))*x) = ((T y x)*(T x z)) :=
  (Eq.trans (Eq.symm (e2711 x z (y*(T x z)))) (e887 (T x z) y x))
theorem e2713 [Identities X] (x y z : X) : (b x (y*(T x z))) = ((T y x)*(K x z)) :=
  (e16 ((T y x)*(K x z)) x ((T y x)*(T x z)) (b x (y*(T x z))) (e2445 (T y x) x z) (e2712 x y z))
theorem e2714 [Identities X] (x y z : X) : (b x (y*(T x z))) = (T (y*(K x z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e2645 y x z))) (e43 (y*(T x z)) x)))
theorem e2715 [Identities X] (x y z : X) : (T (x*(K y z)) y) = ((T x y)*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2713 y x z)) (e2714 y x z)))
theorem e2716 [Identities X] (x y z : X) : ((K x y)*(T (b (K x y) z) y)) = (T z y) :=
  (Eq.symm (e16 ((K x y)*(T (b (K x y) z) y)) (K y x) (T (z*(K y x)) y) (T z y) (e2703 x y z y) (Eq.symm (e2715 z y x))))
theorem e2717 [Identities X] (x y : X) : ((b x y)*(K x (b x y))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (Eq.symm (e2348 x (b x y))))) (e1722 x y))
theorem e2718 [Identities X] (x y z : X) : (T (b (K x y) z) (K y x)) = (s z (K x y)) :=
  (Eq.trans (Eq.symm (e2542 (b (K x y) z) x y)) (e2717 (K x y) z))
theorem e2719 [Identities X] (x y z : X) : (T (K x y) (K z x)) = (K x y) :=
  (e1 (K z x) (K x y) (e1299 z x y))
theorem e2720 [Identities X] (x y z : X) : (T (T x (K y z)) (K z y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z y))) (e2542 x z y))) (e2592 x (K z y)))
theorem e2721 [Identities X] (x y z : X) : (T (K x y) (K x z)) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K x z))) (e2719 x y z))) (e2720 (K x y) z x))
theorem e2722 [Identities X] (x y z : X) : ((K x y)*(K x z)) = ((K x z)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2721 x z y))) (e23 (K x y) (K x z)))
theorem e2723 [Identities X] (x y z : X) : (K x (T y (K x z))) = (K x y) :=
  (e2 (K x z) (K x y) ((K x y)*(K x z)) (K x (T y (K x z))) (e2722 x z y) (e2557 (K x z) x y))
theorem e2724 [Identities X] (x y z : X) : (K x (s y (K z x))) = (K x (b (K z x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2718 z x y))) (e2723 x (b (K z x) y) z))
theorem e2725 [Identities X] (x y z : X) : (b (x*(T (b x y) z)) y) = (K z (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e2516 x y z)))) (e2475 y (b x y) z))
theorem e2726 [Identities X] (x y : X) : ((T x y)*(b x y)) = (s (x*y) x) :=
  (e2266 x y y (s (x*y) x) (e1650 x y))
theorem e2727 [Identities X] (x y : X) : (L (s (b x ((T x y)*y)) y) y x) = (s (y*(K (T x y) y)) y) :=
  (Eq.trans (e2081 x ((T x y)*y) y) (congrArg (fun j : X => (s (y*j) y)) (e905 x y)))
theorem e2728 [Identities X] (x y : X) : (L (s ((T x y)*(b x y)) y) y x) = (s (y*(K (T x y) y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s j y) y x)) (e875 x y y))) (e2727 x y))
theorem e2729 [Identities X] (x y : X) : (L (s ((T x y)*(b x y)) y) y x) = (K (T x y) y) :=
  (Eq.trans (e2728 x y) (e1304 y (T x y)))
theorem e2730 [Identities X] (x y : X) : (L (s (s (x*y) x) y) y x) = (K (T x y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s j y) y x)) (e2726 x y))) (e2729 x y))
theorem e2731 [Identities X] (x y : X) : (L (b x (T x y)) y x) = (K (T x y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e1619 x y))) (e2730 x y))
theorem e2732 (x y : X) : (L (b x (s (y*x) y)) x y) = (K y (s (y*x) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e209 x (s (y*x) y) y))) (e205 (y*x) y))
theorem e2733 [Identities X] (x y : X) : (L (b x (T x y)) y x) = (K x (s (x*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e1662 y x))) (e2732 y x))
theorem e2734 [Identities X] (x y : X) : (K x y) = (L (b x (T x (T y x))) (T y x) x) :=
  (Eq.symm (Eq.trans (e2733 x (T y x)) (congrArg (fun j : X => (K x j)) (e65 x y))))
theorem e2735 [Identities X] (x y : X) : (K (T x (T y x)) (T y x)) = (K x y) :=
  (Eq.symm (Eq.trans (e2734 x y) (e2731 x (T y x))))
theorem e2736 (x y z : X) : (L x y z) = x → (a z y x) = (1:X) :=
  la
theorem e2737 [Identities X] (x y z : X) : (a x y (K z y)) = (1:X) :=
  (e2736 (K z y) y x (e2377 z y x))
theorem e2738 [Identities X] (x y z : X) : (a x (T y z) (K z y)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) j)) (e2735 z y))) (e2737 x (T y z) (T z (T y z))))
theorem e2739 [Identities X] (x y z : X) : (L (K x y) (T y x) z) = (K x y) :=
  (e265 z (T y x) (K x y) (e2738 z y x))
theorem e2740 [Identities X] (x y z u : X) : (L (K x (b y z)) (T (b y z) x) u) = (b (y*(T (b y z) x)) z) :=
  (Eq.trans (e2739 x (b y z) u) (Eq.symm (e2725 y z x)))
theorem e2741 [Identities X] (x y z u : X) : (L (K x (s y (K z x))) (T (b (K z x) y) x) u) = (b ((K z x)*(T (b (K z x) y) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (T (b (K z x) y) x) u)) (Eq.symm (e2724 x y z)))) (e2740 x (K z x) y u))
theorem e2742 [Identities X] (x y z u : X) : (L (K x (s y (K z x))) (T (b (K z x) y) x) u) = (b (T y x) y) :=
  (Eq.trans (e2741 x y z u) (congrArg (fun j : X => (b j y)) (e2716 z x y)))
theorem e2743 [Identities X] (x y z u : X) : (L (K x (s y (K z x))) (T (b (K z x) y) x) u) = (K x y) :=
  (Eq.symm (Eq.trans (e2347 x y) (Eq.symm (e2742 x y z u))))
theorem e2744 [Identities X] (x y z : X) : (K x (s y (K z x))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2743 x y z (K (K x (s y (K z x))) (b (K x (s y (K z x))) (1:X))))) (e2120 (K x (s y (K z x))) (T (b (K z x) y) x))))
theorem e2745 [Identities X] (x y z : X) : (K x (y*(K z x))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e15 y (K z x)))) (e2744 x (y*(K z x)) z)))
theorem e2746 [Identities X] (x y z : X) : (K (x*(K y z)) z) = (s (1:X) (K z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e2745 z x y))) (e2533 z (x*(K y z)))))
theorem e2747 [Identities X] (x y z : X) : (K (x*(K y z)) z) = (K x z) :=
  (Eq.trans (Eq.symm (Eq.symm (e2746 x y z))) (e2533 z x))
theorem e2748 [Identities X] (x y z : X) : (K ((K x y)*z) x) = (K z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e2556 x y z))) (e2747 ((K x y)*z) (T y z) x)))
theorem e2749 [Identities X] (x y z u : X) : (K ((K x y)*z) (K x u)) = (K (K z x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e2748 x y z))) (e2589 ((K x y)*z) x u)))
theorem e2750 [Identities X] (x y z u : X) : (K ((K x y)*z) (K x u)) = (K z (K x u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2749 x y z u))) (e2589 z x u))
theorem e2751 [Identities X] (x y z u : X) : ((K x (K y z))*((K y u)*x)) = (T ((K y u)*x) (K y z)) :=
  (Eq.symm (Eq.trans (e2563 ((K y u)*x) (K y z)) (congrArg (fun j : X => (j*((K y u)*x))) (e2750 y u x z))))
theorem e2752 [Identities X] (x y z : X) : ((x*(T y z))*(T z y)) = ((x*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T z y))) (e2442 x y z))) (e2473 (x*y) y z))
theorem e2753 [Identities X] (x y z u : X) : ((x*y)*z) = (u*(T z y)) → (x*(T y z)) = u :=
  fun h1 => (e18 (x*(T y z)) (T z y) u (Eq.trans (e2752 x y z) h1))
theorem e2754 [Identities X] (x y z : X) : ((x*(y*(K x z)))*x) = ((x*y)*(T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e2463 x y z))) (e2445 (x*y) x z))
theorem e2755 [Identities X] (x y z : X) : (((T x (T y z))*z)*x) = ((x*z)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e2642 x y z)))) (e2754 x z y))
theorem e2756 [Identities X] (x y z : X) : ((x*(T y z))*(T y x)) = ((y*x)*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T y z))*j)) (e2309 y x z))) (e138 x (T y z) y))
theorem e2757 [Identities X] (x y z : X) : (((T x (T y z))*z)*x) = ((z*(T x y))*(T x z)) :=
  (Eq.symm (Eq.trans (e2756 z x y) (Eq.symm (e2755 x y z))))
theorem e2758 [Identities X] (x y z : X) : ((T x (T y z))*(T z x)) = (z*(T x y)) :=
  (e2753 (T x (T y z)) z x (z*(T x y)) (e2757 x y z))
theorem e2759 [Identities X] (x y z : X) : ((K x y)*(z*x)) = ((T x y)*(T z x)) :=
  (e2 x ((T x y)*(T z x)) ((T x y)*(z*x)) ((K x y)*(z*x)) (e1047 x y z) (e2560 x y (z*x)))
theorem e2760 [Identities X] (x y z : X) : ((K x (T y z))*(z*x)) = (z*(T x y)) :=
  (Eq.trans (e2759 x (T y z) z) (e2758 x y z))
theorem e2761 [Identities X] (x y z u : X) : ((K x (K y z))*((K y u)*x)) = ((K y u)*(T x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*((K y u)*x))) (e2721 y z u))) (e2760 x (K y z) (K y u)))
theorem e2762 [Identities X] (x y z u : X) : (T ((K x y)*z) (K x u)) = ((K x y)*(T z (K x u))) :=
  (Eq.trans (Eq.symm (e2751 z x u y)) (e2761 z x u y))
theorem e2763 [Identities X] (x y z u : X) : (T (x*(K y z)) (K z u)) = ((T x (K z u))*(K y z)) :=
  (Eq.symm (e2699 z y x (K z u) (T (x*(K y z)) (K z u)) (e2762 z y (x*(K y z)) u)))
theorem e2764 [Identities X] (x y z u : X) : (b (T (x*(K y z)) (K z u)) (T x (K z u))) = (K z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x (K z u)))) (Eq.symm (e2763 x y z u)))) (e2475 (T x (K z u)) y z))
theorem e2765 [Identities X] (x y z u w v5 v6 : X) : (K x (L y (z*(K y u)) w)) = (b (T (v5*(K (L y z w) x)) (K x v6)) (T v5 (K x v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (v5*j) (K x v6)) (T v5 (K x v6)))) (e2694 y z u w x))) (e2764 v5 (L y (z*(K y u)) w) x v6)))
theorem e2766 [Identities X] (x y z u w : X) : (K x (L y (z*(K y u)) w)) = (K x (L y z w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2765 x y z u w (1:X) (1:X)))) (e2764 (1:X) (L y z w) x (1:X)))
theorem e2767 [Identities X] (x y z u w : X) : (K x (L y ((K y z)*u) w)) = (K x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j w))) (e2557 u y z))) (e2766 x y u (T z u) w))
theorem e2768 [Identities X] (x y z : X) : ((T x y)*(b x z)) = ((K x y)*z) :=
  (Eq.trans (e1781 x y z) (congrArg (fun j : X => (j*z)) (Eq.symm (e2347 x y))))
theorem e2769 [Identities X] (x y z : X) : (x*((K x y)*(b x z))) = ((K x y)*z) :=
  (Eq.trans (e2560 x y (b x z)) (e2768 x y z))
theorem e2770 [Identities X] (x y z : X) : ((x*y)*(K z x)) = (x*(y*(K z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2481 z x y))) (e37 x y (K z x)))
theorem e2771 [Identities X] (x y z u : X) : (L (K x y) (y*z) u) = (K x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j u))) (e450 y z))) (e2690 x y (y*z) z u)))
theorem e2772 [Identities X] (x y z u : X) : ((x*(y*z))*(K u (L y z x))) = (x*((y*z)*(K u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*z))*j)) (e2771 u y z x))) (e37 x (y*z) (K u y)))
theorem e2773 [Identities X] (x y z u : X) : ((x*(y*z))*(K u (L y z x))) = (x*(y*(z*(K u y)))) :=
  (Eq.trans (e2772 x y z u) (congrArg (fun j : X => (x*j)) (e2770 y z u)))
theorem e2774 [Identities X] (x y z u : X) : ((x*(y*(b (K z y) (b y u))))*(K z (L y (b (K z y) (b y u)) x))) = (x*(((b (K z y) (s u y))*(K z y))*y)) :=
  (Eq.trans (e2773 x y (b (K z y) (b y u)) z) (congrArg (fun j : X => (x*j)) (Eq.symm (e2363 (K z y) u y))))
theorem e2775 [Identities X] (x y z u : X) : ((x*(y*((K y z)*(b y u))))*(K z (L y (b (K z y) (b y u)) x))) = (x*(((b (K z y) (s u y))*(K z y))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*j))*(K z (L y (b (K z y) (b y u)) x)))) (e2524 z y (b y u)))) (e2774 x y z u))
theorem e2776 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(K z (L y (b (K z y) (b y u)) x))) = (x*(((b (K z y) (s u y))*(K z y))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K z (L y (b (K z y) (b y u)) x)))) (e2769 y z u))) (e2775 x y z u))
theorem e2777 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(K z (L y ((K y z)*(b y u)) x))) = (x*(((b (K z y) (s u y))*(K z y))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((K y z)*u))*(K z (L y j x)))) (e2524 z y (b y u)))) (e2776 x y z u))
theorem e2778 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(K z (L y (b y u) x))) = (x*(((b (K z y) (s u y))*(K z y))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((K y z)*u))*j)) (e2767 z y z (b y u) x))) (e2777 x y z u))
theorem e2779 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(L (K z y) u x)) = (x*(((b (K z y) (s u y))*(K z y))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((K y z)*u))*j)) (e2691 z y u x))) (e2778 x y z u))
theorem e2780 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(L (K z y) u x)) = (x*((((K y z)*(s u y))*(K z y))*y)) :=
  (Eq.trans (e2779 x y z u) (congrArg (fun j : X => (x*((j*(K z y))*y))) (e2524 z y (s u y))))
theorem e2781 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(L (K z y) u x)) = (x*((T (s u y) (K y z))*y)) :=
  (Eq.trans (e2780 x y z u) (congrArg (fun j : X => (x*(j*y))) (e2687 y z (s u y))))
theorem e2782 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(L (K z y) u x)) = (x*(T ((s u y)*y) (K y z))) :=
  (Eq.trans (e2781 x y z u) (congrArg (fun j : X => (x*j)) (Eq.symm (e2686 (s u y) y z))))
theorem e2783 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(L (K z y) u x)) = (x*(T u (K y z))) :=
  (Eq.trans (e2782 x y z u) (congrArg (fun j : X => (x*(T j (K y z)))) (e17 u y)))
theorem e2784 (x y z : X) : ((x*y)*(1:X)) = (x*z) → z = y :=
  fun h1 => (e24 x z y (Eq.trans (Eq.symm h1) (Eq.symm (Eq.symm (e11 (x*y))))))
theorem e2785 (x y z : X) : (x*y) = (x*z) → z = y :=
  fun h1 => (e2784 x y z (Eq.trans (e11 (x*y)) h1))
theorem e2786 (x y z u : X) : (x*(b x (y*z))) = (y*u) → u = z :=
  fun h1 => (e24 y u z (Eq.trans (Eq.symm h1) (Eq.symm (Eq.symm (e3 x (y*z))))))
theorem e2787 (x y z u : X) : ((x*y)*(L z y x)) = (x*u) → (y*z) = u :=
  fun h1 => (Eq.symm (e2786 (x*y) x (y*z) u (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e30 z y x))) h1)))
theorem e2788 [Identities X] (x y z : X) : ((T (x*(K y x)) z)*y) = (y*(T x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(T j z))) (e2592 x y))) (e99 y (x*(K y x)) z)))
theorem e2789 [Identities X] (x y : X) : (T (x*(K (x*y) x)) y) = (R x y x) :=
  (e16 (R x y x) (x*y) ((x*y)*(T x y)) (T (x*(K (x*y) x)) y) (e2285 x y) (e2788 x (x*y) y))
theorem e2790 [Identities X] (x y z u : X) : ((L (x*(K y x)) z u)*y) = (y*(L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(L j z u))) (e2592 x y))) (e77 y (x*(K y x)) z u)))
theorem e2791 [Identities X] (x y z u : X) : ((L x y z)*(K u (L x y z))) = (L (x*(K u x)) y z) :=
  (Eq.symm (e16 ((L x y z)*(K u (L x y z))) u (u*(L x y z)) (L (x*(K u x)) y z) (e2543 (L x y z) u) (e2790 x u y z)))
theorem e2792 [Identities X] (x y z : X) : (K (L x y z) (x*y)) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (e2657 x (x*y) y z)) (e2377 x (x*y) z))
theorem e2793 (x y z : X) : (s (x*(y*z)) (L (K y z) (z*y) x)) = (x*(z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (L (K y z) (z*y) x))) (e6 z y))) (e1576 x (z*y) (K y z)))
theorem e2794 [Identities X] (x y z : X) : (s (x*(y*z)) (K (L y z x) z)) = (x*(z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*z)) j)) (e2510 y z z x))) (e2793 x y z))
theorem e2795 [Identities X] (x y z : X) : (s x (K y z)) = (x*(K z y)) :=
  (e19 (x*(K z y)) (K y z) x (e2474 x z y))
theorem e2796 [Identities X] (x y z : X) : ((x*(y*z))*(K z (L y z x))) = (x*(z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2794 x y z)) (e2795 (x*(y*z)) (L y z x) z)))
theorem e2797 [Identities X] (x y z u : X) : ((x*(y*z))*u) = (x*(z*y)) → (K z (L y z x)) = u :=
  fun h1 => (e24 (x*(y*z)) (K z (L y z x)) u (Eq.trans (e2796 x y z) (Eq.symm h1)))
theorem e2798 (x y z u : X) : ((x*y)*(K (b z y) z)) = (u*((b z y)*z)) → (R x y (K (b z y) z)) = u :=
  fun h1 => (e830 x y (K (b z y) z) u (Eq.trans h1 (Eq.symm (congrArg (fun j : X => (u*j)) (e7 y z)))))
theorem e2799 [Identities X] (x y : X) : ((T x y)*(K y x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (Eq.symm (e2347 y x)))) (e3 (T x y) x))
theorem e2800 [Identities X] (x y : X) : ((T x y)*(K y (T x y))) = x :=
  (Eq.trans (Eq.symm (e2350 y (T x y))) (e65 y x))
theorem e2801 [Identities X] (x y : X) : (K x (T y x)) = (K x y) :=
  (e2 (T y x) (K x y) y (K x (T y x)) (e2799 y x) (e2800 y x))
theorem e2802 [Identities X] (x y : X) : (K (b x y) (b (b x y) y)) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) j)) (e145 x y))) (e2801 (b x y) x))
theorem e2803 [Identities X] (x y z : X) : ((x*(b y z))*(K y (b y z))) = (x*(s z y)) :=
  (Eq.trans (e2376 x (b y z) y) (congrArg (fun j : X => (x*j)) (e2717 y z)))
theorem e2804 [Identities X] (x y z : X) : ((x*(s y z))*(K (b z y) z)) = (x*(b z y)) :=
  (e16 (x*(b z y)) (K z (b z y)) (x*(s y z)) ((x*(s y z))*(K (b z y) z)) (e2803 x z y) (e2474 (x*(s y z)) (b z y) z))
theorem e2805 [Identities X] (x y z u : X) : (L (K x y) ((K y z)*x) u) = (K ((K y z)*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j ((K y z)*x) u)) (e2748 y z x))) (e2440 ((K y z)*x) y u))
theorem e2806 [Identities X] (x y z u : X) : (K (L x (K y z) u) y) = (K ((K y z)*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2805 x y z u)) (e2510 x y (K y z) u)))
theorem e2807 [Identities X] (x y z u : X) : (K (L x (K y z) u) y) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2806 x y z u))) (e2748 y z x))
theorem e2808 [Identities X] (x y z u : X) : (K (b (x*(K y z)) u) y) = (K (b (K y z) (b x u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e212 (K y z) x u))) (e2807 (b (K y z) (b x u)) y z x))
theorem e2809 [Identities X] (x y z : X) : (K (b (K x y) z) x) = (K z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e3 (K x y) z))) (e2748 x y (b (K x y) z))))
theorem e2810 [Identities X] (x y z u : X) : (K (b (x*(K y z)) u) y) = (K (b x u) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2808 x y z u))) (e2809 y z (b x u)))
theorem e2811 [Identities X] (x y z u : X) : (K (b (x*(K y z)) u) z) = (K (b x u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) z)) (e2474 x y z))) (e2810 (x*(K y z)) z y u)))
theorem e2812 [Identities X] (x y z u w : X) : (K x (b (y*(K z x)) u)) = (b (w*(K (b y u) x)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (w*j) w)) (e2811 y z x u))) (e2475 w (b (y*(K z x)) u) x)))
theorem e2813 [Identities X] (x y z u : X) : (K x (b (y*(K z x)) u)) = (K x (b y u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2812 x y z u x))) (e2386 x (b y u)))
theorem e2814 [Identities X] (x y z u : X) : (K x (b (y*(s z x)) u)) = (K x (b (y*(b x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2804 y z x))) (e2813 x (y*(s z x)) (b x z) u)))
theorem e2815 [Identities X] (x y z u : X) : (L ((b x (b y (b z u)))*x) y z) = ((b x (b (z*y) u))*x) :=
  (Eq.trans (e2230 x (b y (b z u)) y z) (congrArg (fun j : X => ((b x j)*x)) (e212 y z u)))
theorem e2816 [Identities X] (x y z u : X) : ((x*y)*((b z (b (x*y) u))*z)) = (x*(y*((b z (b y (b x u)))*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2815 z y x u))) (e37 x y ((b z (b y (b x u)))*z)))
theorem e2817 [Identities X] (x y z u : X) : (b (x*(y*(T (b y (b x z)) u))) z) = (K u (b (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e357 x y z u))) (e2725 (x*y) z u))
theorem e2818 [Identities X] (x y z u w : X) : (b (x*(y*(z*(T (b z (b y (b x u))) w)))) u) = (K w (b (x*(y*z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) u)) (e357 y z (b x u) w))) (e2817 x (y*z) u w))
theorem e2819 [Identities X] (x y z u : X) : (b (x*(y*((b z (b y (b x u)))*z))) u) = (K z (b (x*(y*z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*j)) u)) (e23 z (b z (b y (b x u)))))) (e2818 x y z u z))
theorem e2820 [Identities X] (x y z u : X) : (b ((x*y)*((b z (b (x*y) u))*z)) u) = (K z (b (x*(y*z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (Eq.symm (e2816 x y z u)))) (e2819 x y z u))
theorem e2821 [Identities X] (x y z u : X) : (L (K (b x (b y z)) u) (b y z) y) = (K (b (y*x) z) u) :=
  (Eq.trans (e2507 x (b y z) u y) (congrArg (fun j : X => (K (b (y*x) j) u)) (e3 y z)))
theorem e2822 [Identities X] (x y z : X) : (K (b (x*y) z) x) = (K (b y (b x z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e2481 (b y (b x z)) x (b x z))) (e2821 y x z x)))
theorem e2823 [Identities X] (x y z : X) : (x*(K (b (y*z) x) y)) = (z*((b y (b z x))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2504 x (y*z) y))) (e2364 x y z))
theorem e2824 [Identities X] (x y z : X) : (x*(K (b y (b z x)) z)) = (y*((b z (b y x))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2822 z y x))) (e2823 x z y))
theorem e2825 [Identities X] (x y z : X) : (b (x*((b y (b x z))*y)) z) = (K y (b x (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e2824 z x y))) (e2475 z (b x (b y z)) y))
theorem e2826 [Identities X] (x y z u : X) : (K x (b (y*(z*x)) u)) = (K x (b (y*z) (b x u))) :=
  (Eq.trans (Eq.symm (e2820 y z x u)) (e2825 (y*z) x u))
theorem e2827 [Identities X] (x y z u : X) : (K x (b (y*(s z x)) (b x u))) = (K x (b (y*z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) u))) (e17 z x))) (e2826 x y (s z x) u)))
theorem e2828 [Identities X] (x y z u : X) : (K x (b (y*(b x z)) (b x u))) = (K x (b (y*z) u)) :=
  (Eq.trans (Eq.symm (e2814 x y z (b x u))) (e2827 x y z u))
theorem e2829 [Identities X] (x y z : X) : (K x (b (y*(b x (1:X))) (b x z))) = (K x (b y z)) :=
  (Eq.trans (e2828 x y (1:X) z) (congrArg (fun j : X => (K x (b j z))) (e11 y)))
theorem e2830 [Identities X] (x y z : X) : ((K (b (s x y) (1:X)) z)*y) = (x*(T (b x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e2360 (s x y) z))) (e937 x y z))
theorem e2831 [Identities X] (x y z : X) : (s x ((K y z)*x)) = (K z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2524 z y x))) (e165 x (K z y)))
theorem e2832 [Identities X] (x y z : X) : (s x (y*(T (b y x) z))) = (K z (b (s y x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2830 y x z))) (e2831 x (b (s y x) (1:X)) z))
theorem e2833 [Identities X] (x y z : X) : (s x (y*(T (b y x) z))) = (K z (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2517 x y z))) (e2831 x (s x y) z))
theorem e2834 [Identities X] (x y z : X) : (K x (b (s y z) (1:X))) = (K x (s z y)) :=
  (Eq.trans (Eq.symm (e2832 z y x)) (e2833 z y x))
theorem e2835 [Identities X] (x y z : X) : (x*(K y (b (b x z) (1:X)))) = ((K y (s x z))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e2834 y z x))) (e2500 y z x)))
theorem e2836 [Identities X] (x y z : X) : ((K x (s y z))*y) = (y*(K x (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e2484 x y z))) (e2835 y x z)))
theorem e2837 [Identities X] (x y z : X) : (T (K x (s y z)) y) = (K x (b z y)) :=
  (e25 y (K x (b z y)) (K x (s y z)) (Eq.symm (e2836 x y z)))
theorem e2838 [Identities X] (x y z : X) : (K x (b (b y z) z)) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x j) z)) (e165 z y))) (e2837 x z (b y z))))
theorem e2839 [Identities X] (x y z : X) : (K x (b (b y z) z)) = (K x (T y z)) :=
  (Eq.trans (e2838 x y z) (Eq.symm (e2558 x y z)))
theorem e2840 [Identities X] (x y z : X) : (K x (T y (b y z))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e145 y z)))) (e2839 x y z))
theorem e2841 [Identities X] (x y z : X) : ((b x y)*(K z (T x y))) = ((K z x)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e2840 z x y))) (e2557 (b x y) z x))
theorem e2842 [Identities X] (x y z : X) : ((K x y)*(b y z)) = (b (T y x) z) :=
  (Eq.trans (Eq.symm (e2523 y x (b y z))) (e1176 y x z))
theorem e2843 [Identities X] (x y z : X) : ((b x y)*(K z (T x y))) = (b (T x z) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2841 x y z))) (e2842 z x y))
theorem e2844 [Identities X] (x y z : X) : (b x (T y (K x z))) = (T (s y x) (T x z)) :=
  (e117 x (T (s y x) (T x z)) (T y (K x z)) (e2573 x y z))
theorem e2845 [Identities X] (x y z : X) : (b x (T y (K x z))) = (T (b x y) (K x z)) :=
  (Eq.trans (e2844 x y z) (e2679 y x z))
theorem e2846 [Identities X] (x y z : X) : (b x (T (L y (b x (1:X)) x) (K x z))) = (T ((b x (1:X))*y) (K x z)) :=
  (Eq.trans (e2845 x (L y (b x (1:X)) x) z) (congrArg (fun j : X => (T j (K x z))) (e247 x y)))
theorem e2847 [Identities X] (x y z : X) : (b x (T (L y (b x (1:X)) x) z)) = ((b x (1:X))*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e41 y z (b x (1:X)) x))) (e247 x (T y z)))
theorem e2848 [Identities X] (x y z : X) : (T ((b x (1:X))*y) (K x z)) = ((b x (1:X))*(T y (K x z))) :=
  (Eq.trans (Eq.symm (e2846 x y z)) (e2847 x y (K x z)))
theorem e2849 [Identities X] (x y z : X) : ((K (b x (1:X)) y)*(b x z)) = (z*(T (b z (b x z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e2360 x y))) (e1235 x y z))
theorem e2850 [Identities X] (x y z : X) : (x*(y*(T (b y (b x y)) z))) = ((K (b x (1:X)) z)*y) :=
  (Eq.trans (e1401 x y z) (congrArg (fun j : X => (j*y)) (e2360 x z)))
theorem e2851 [Identities X] (x y z : X) : (x*((K (b x (1:X)) y)*(b x z))) = ((K (b x (1:X)) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2849 x y z)))) (e2850 x z y))
theorem e2852 [Identities X] (x y z : X) : ((b x (1:X))*((K x y)*(b (b x (1:X)) z))) = ((K (b (b x (1:X)) (1:X)) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*(b (b x (1:X)) z)))) (e1141 x y))) (e2851 (b x (1:X)) y z))
theorem e2853 [Identities X] (x y z : X) : ((b x (1:X))*((K x y)*(b (b x (1:X)) z))) = ((K x y)*z) :=
  (Eq.trans (e2852 x y z) (congrArg (fun j : X => (j*z)) (e1141 x y)))
theorem e2854 [Identities X] (x y z : X) : ((K x y)*((b x (1:X))*z)) = ((b x (1:X))*((K x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((K x y)*j))) (e9 (b x (1:X)) z))) (e2853 x y ((b x (1:X))*z))))
theorem e2855 [Identities X] (x y z : X) : ((K x y)*((b x (1:X))*(T z (K x y)))) = ((b x (1:X))*(z*(K x y))) :=
  (Eq.trans (e2854 x y (T z (K x y))) (congrArg (fun j : X => ((b x (1:X))*j)) (e23 (K x y) z)))
theorem e2856 [Identities X] (x y z : X) : ((K x y)*(T ((b x (1:X))*z) (K x y))) = ((b x (1:X))*(z*(K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e2848 x z y)))) (e2855 x y z))
theorem e2857 [Identities X] (x y z : X) : (((b x (1:X))*y)*(K x z)) = ((b x (1:X))*(y*(K x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2856 x z y)) (e23 (K x z) ((b x (1:X))*y))))
theorem e2858 [Identities X] (x y z : X) : (L (K x y) z (b x (1:X))) = (K x y) :=
  (e230 (b x (1:X)) z (K x y) (K x y) (e2857 x z y))
theorem e2859 [Identities X] (x y z : X) : (L (K (b x (1:X)) y) z x) = (K (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2858 (b x (1:X)) y z)) (e1803 (K (b x (1:X)) y) z x)))
theorem e2860 [Identities X] (x y z : X) : ((x*y)*(K (b x (1:X)) z)) = (x*(y*(K (b x (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2859 x z y))) (e37 x y (K (b x (1:X)) z)))
theorem e2861 [Identities X] (x y z : X) : (R x y (K (b x (1:X)) z)) = x :=
  (e830 x y (K (b x (1:X)) z) x (e2860 x y z))
theorem e2862 [Identities X] (x y z u : X) : (R (T x y) z (K (b x (1:X)) u)) = (T x y) :=
  (Eq.trans (e55 x y z (K (b x (1:X)) u)) (congrArg (fun j : X => (T j y)) (e2861 x z u)))
theorem e2863 [Identities X] (x y z : X) : (((x*y)*(T (b (x*y) x) z))*y) = ((x*y)*(y*(T (b y (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(y*(T (b y j) z)))) (e243 (x*y)))) (e361 (x*y) y x z)))
theorem e2864 [Identities X] (x y z : X) : ((x*(y*(T (b y (1:X)) z)))*y) = ((x*y)*(y*(T (b y (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e251 x y z))) (e2863 x y z))
theorem e2865 [Identities X] (x y z : X) : ((x*(y*(T (b y (1:X)) z)))*y) = ((x*y)*(K (b y (1:X)) z)) :=
  (Eq.trans (e2864 x y z) (congrArg (fun j : X => ((x*y)*j)) (e2360 y z)))
theorem e2866 [Identities X] (x y z : X) : ((x*(K (b y (1:X)) z))*y) = ((x*y)*(K (b y (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*y)) (e2360 y z))) (e2865 x y z))
theorem e2867 [Identities X] (x y z : X) : (b (x*(K (b y (1:X)) z)) ((x*y)*(K (b y (1:X)) z))) = y :=
  (e117 (x*(K (b y (1:X)) z)) y ((x*y)*(K (b y (1:X)) z)) (e2866 x y z))
theorem e2868 [Identities X] (x y z : X) : (R (T x (y*(K (b x (1:X)) z))) y (K (b x (1:X)) z)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2867 y x z))) (e901 y (K (b x (1:X)) z) x)))
theorem e2869 [Identities X] (x y z : X) : (T x (y*(K (b x (1:X)) z))) = (T x y) :=
  (Eq.trans (Eq.symm (e2862 x (y*(K (b x (1:X)) z)) y z)) (e2868 x y z))
theorem e2870 [Identities X] (x y z : X) : (K x (y*(K (b x (1:X)) z))) = (b x (T x y)) :=
  (Eq.trans (e2348 x (y*(K (b x (1:X)) z))) (congrArg (fun j : X => (b x j)) (e2869 x y z)))
theorem e2871 [Identities X] (x y z : X) : (K x (y*(K (b x (1:X)) z))) = (K x y) :=
  (Eq.symm (Eq.trans (e2348 x y) (Eq.symm (e2870 x y z))))
theorem e2872 [Identities X] (x y z : X) : (K x (b (T y (b x (1:X))) z)) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2843 y z (b x (1:X))))) (e2871 x (b y z) (T y z)))
theorem e2873 [Identities X] (x y z u : X) : (L (K x (b y (b z u))) (b z u) z) = (K x (b (z*y) u)) :=
  (Eq.trans (e2487 x y (b z u) z) (congrArg (fun j : X => (K x (b (z*y) j))) (e3 z u)))
theorem e2874 [Identities X] (x y z u : X) : (L (K x (b y (b z u))) (b z u) z) = (K x (b (z*(T y (b x (1:X)))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e2872 x y (b z u)))) (e2873 x (T y (b x (1:X))) z u))
theorem e2875 [Identities X] (x y z u : X) : (K x (b (y*(T z (b x (1:X)))) u)) = (K x (b (y*z) u)) :=
  (Eq.trans (Eq.symm (e2874 x z y u)) (e2873 x z y u))
theorem e2876 [Identities X] (x y z : X) : (K x (b ((b x (1:X))*y) z)) = (K x (b (y*(b x (1:X))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (e23 (b x (1:X)) y))) (e2875 x (b x (1:X)) y z)))
theorem e2877 [Identities X] (x y z : X) : (K x (b ((b x (1:X))*y) (b x z))) = (K x (b y z)) :=
  (Eq.trans (e2876 x y (b x z)) (e2829 x y z))
theorem e2878 [Identities X] (x y z : X) : (K x (b (x*y) z)) = (K x (b y (b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2511 x (b y (b x z)) (b x z))) (e2873 x y x z)))
theorem e2879 [Identities X] (x y z : X) : (K x (b ((b x (1:X))*y) (b x z))) = (K x (b (L y (b x (1:X)) x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (e246 x y))) (e2878 x ((b x (1:X))*y) z)))
theorem e2880 [Identities X] (x y z : X) : (K x (b (L y (b x (1:X)) x) z)) = (K x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2877 x y z)) (e2879 x y z)))
theorem e2881 [Identities X] (x y : X) : ((K x y)*(y*x)) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (Eq.symm (e2347 x y)))) (e1718 y x))
theorem e2882 [Identities X] (x y z : X) : (K (b x y) (T z y)) = (K (s y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2594 (s y x) z y)) (e2519 y x (T z y))))
theorem e2883 [Identities X] (x y z : X) : (K (s x (s x y)) z) = (K y (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T z x))) (e97 x y))) (e2882 (s x y) x z)))
theorem e2884 [Identities X] (x y z : X) : (x*(K (s x (s x y)) z)) = ((K y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2883 x y z)))) (e2557 x y z))
theorem e2885 [Identities X] (x y z u : X) : (K x (b ((K y x)*z) u)) = (K x (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2884 z y x))) (e2813 x z (s z (s z y)) u))
theorem e2886 [Identities X] (x y z u : X) : (L (b ((K x y)*z) u) ((K x y)*z) (K y x)) = (b z ((K y x)*u)) :=
  (Eq.trans (e209 ((K x y)*z) u (K y x)) (congrArg (fun j : X => (b j ((K y x)*u))) (e2615 y x z)))
theorem e2887 [Identities X] (x y z : X) : (T ((K x y)*z) x) = ((K x y)*(T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2716 y x z))) (e2700 x y z x)))
theorem e2888 [Identities X] (x y z : X) : (x*((K x y)*(T z x))) = (((K x y)*z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2887 x y z))) (e23 x ((K x y)*z)))
theorem e2889 [Identities X] (x y z : X) : (((K x y)*z)*x) = ((T x y)*(T z x)) :=
  (Eq.trans (Eq.symm (e2888 x y z)) (e2560 x y (T z x)))
theorem e2890 [Identities X] (x y z : X) : (((K x y)*z)*x) = ((K x y)*(z*x)) :=
  (Eq.symm (Eq.trans (e2759 x y z) (Eq.symm (e2889 x y z))))
theorem e2891 [Identities X] (x y z : X) : (L x y (K x z)) = x :=
  (e230 (K x z) y x x (e2890 x z y))
theorem e2892 [Identities X] (x y z u : X) : (L (K x y) z (K x u)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e2891 x (s z x) u))) (e2509 x z (K x u) y)))
theorem e2893 [Identities X] (x y z u : X) : (K x (L y z (K x u))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2892 x y (z*y) u)) (e2490 x y z (K x u))))
theorem e2894 [Identities X] (x y z u : X) : (K x (b ((K y x)*z) u)) = (K x (b z ((K x y)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2886 y x z u))) (e2893 x (b ((K y x)*z) u) ((K y x)*z) y)))
theorem e2895 [Identities X] (x y z u : X) : (K x (b y ((K x z)*u))) = (K x (b y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2885 x z y u)) (e2894 x z y u)))
theorem e2896 [Identities X] (x y z : X) : (K x (b y (z*x))) = (K x (b y (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e2881 x z))) (e2895 x y z (z*x))))
theorem e2897 [Identities X] (x y z u : X) : (L (K x (b (b y z) u)) u y) = (K x (b z (y*u))) :=
  (Eq.trans (e2487 x (b y z) u y) (congrArg (fun j : X => (K x (b j (y*u)))) (e3 y z)))
theorem e2898 [Identities X] (x y z u : X) : ((x*y)*(K z (b u (x*y)))) = (x*(y*(K z (b (b x u) y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2897 z x u y))) (e37 x y (K z (b (b x u) y))))
theorem e2899 [Identities X] (x y z u w : X) : ((x*y)*z) = (x*(y*(K u (b (b x w) y)))) → (K u (b w (x*y))) = z :=
  fun h1 => (e24 (x*y) (K u (b w (x*y))) z (Eq.trans (e2898 x y u w) (Eq.symm h1)))
theorem e2900 [Identities X] (x y z : X) : (K x (b (b x y) z)) = (K x (b y (x*z))) :=
  (Eq.symm (e2899 x z (K x (b (b x y) z)) x y (e2463 x z (b (b x y) z))))
theorem e2901 [Identities X] (x y z : X) : (K x (b (b x y) z)) = (K x (b y (z*x))) :=
  (Eq.trans (e2900 x y z) (Eq.symm (e2896 x y z)))
theorem e2902 [Identities X] (x y z : X) : (x*(b (s (y*x) y) z)) = ((T x y)*(b x z)) :=
  (Eq.trans (e1717 x y z) (Eq.symm (e1781 x y z)))
theorem e2903 [Identities X] (x y z : X) : (b (s (x*y) x) z) = ((K y x)*(b y z)) :=
  (Eq.symm (e2 y (b (s (x*y) x) z) ((T y x)*(b y z)) ((K y x)*(b y z)) (e2902 y x z) (e2560 y x (b y z))))
theorem e2904 [Identities X] (x y z : X) : ((K (b x y) x)*(b (b x y) z)) = (b (s y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j x) z)) (e3 x y))) (e2903 x (b x y) z)))
theorem e2905 [Identities X] (x y z : X) : (K x ((K y x)*z)) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2884 z y x))) (e2745 x z (s z (s z y))))
theorem e2906 [Identities X] (x y z : X) : (K x (b (s y x) z)) = (K x (b (b x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2904 x y z))) (e2905 x (b x y) (b (b x y) z)))
theorem e2907 [Identities X] (x y z : X) : (K x (b (s y x) z)) = (K x (b y (z*x))) :=
  (Eq.trans (e2906 x y z) (e2901 x y z))
theorem e2908 [Identities X] (x y z u : X) : (L (K x (b y ((b z u)*x))) (b z u) z) = (K x (b (z*(s y x)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e2907 x y (b z u)))) (e2873 x (s y x) z u))
theorem e2909 [Identities X] (x y z u : X) : (L (K x (b y ((b z u)*x))) (b z u) z) = (K (b (b x (1:X)) (1:X)) (b (z*(s y x)) u)) :=
  (Eq.symm (Eq.trans (e1141 x (b (z*(s y x)) u)) (Eq.symm (e2908 x y z u))))
theorem e2910 [Identities X] (x y z u : X) : (L (K x (b y ((b z u)*x))) (b z u) z) = (K (b (b x (1:X)) (1:X)) (b (z*(s (L y (b x (1:X)) x) x)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e2880 x y ((b z u)*x)))) (e2909 x (L y (b x (1:X)) x) z u))
theorem e2911 [Identities X] (x y z u : X) : (L (K x (b y ((b z u)*x))) (b z u) z) = (K x (b (z*(b x y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e2901 x y (b z u)))) (e2873 x (b x y) z u))
theorem e2912 [Identities X] (x y z u : X) : (K (b (b x (1:X)) (1:X)) (b (y*(s (L z (b x (1:X)) x) x)) u)) = (K x (b (y*(b x z)) u)) :=
  (Eq.trans (Eq.symm (e2910 x z y u)) (e2911 x z y u))
theorem e2913 [Identities X] (x y z u : X) : (K x (b (y*(s (L z (b x (1:X)) x) x)) u)) = (K x (b (y*(b x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2912 x y z u)) (e1141 x (b (y*(s (L z (b x (1:X)) x) x)) u))))
theorem e2914 [Identities X] (x y z u : X) : (K x (b (y*(b x (L z (b x (1:X)) x))) u)) = (K x (b (y*(b x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2913 x y z u)) (e2814 x y (L z (b x (1:X)) x) u)))
theorem e2915 [Identities X] (x y z u : X) : (K x (b (y*((b x (1:X))*z)) u)) = (K x (b (y*(b x z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) u))) (e247 x z))) (e2914 x y z u))
theorem e2916 [Identities X] (x y z : X) : (K x (b (s y (b x (1:X))) z)) = (K x (b y (b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (b x z)))) (e17 y (b x (1:X))))) (e2829 x (s y (b x (1:X))) z)))
theorem e2917 [Identities X] (x y z u : X) : (L (K x (b y (b x (b z u)))) (b z u) z) = (K x (b (z*(s y (b x (1:X)))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e2916 x y (b z u)))) (e2873 x (s y (b x (1:X))) z u))
theorem e2918 [Identities X] (x y z u : X) : (K x (b (y*(x*z)) u)) = (K x (b (y*z) (b x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) (b x u)))) (e9 x z))) (e2828 x y (x*z) u)))
theorem e2919 [Identities X] (x y z u : X) : (L (K x (b y (b x (b z u)))) (b z u) z) = (K x (b (z*(x*y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e2878 x y (b z u)))) (e2873 x (x*y) z u))
theorem e2920 [Identities X] (x y z u : X) : (L (K x (b y (b x (b z u)))) (b z u) z) = (K x (b (z*y) (b x u))) :=
  (Eq.trans (e2919 x y z u) (e2918 x z y u))
theorem e2921 [Identities X] (x y z u : X) : (K x (b (y*(s z (b x (1:X)))) u)) = (K x (b (y*z) (b x u))) :=
  (Eq.trans (Eq.symm (e2917 x z y u)) (e2920 x z y u))
theorem e2922 [Identities X] (x y z u : X) : (K x (b (y*(s ((b x (1:X))*z) (b x (1:X)))) u)) = (K x (b (y*z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) u))) (e53 (b x (1:X)) z))) (e2875 x y (s ((b x (1:X))*z) (b x (1:X))) u)))
theorem e2923 [Identities X] (x y z u : X) : (K x (b (y*((b x (1:X))*z)) (b x u))) = (K x (b (y*z) u)) :=
  (Eq.trans (Eq.symm (e2921 x y ((b x (1:X))*z) u)) (e2922 x y z u))
theorem e2924 [Identities X] (x y z u : X) : (K x (b (y*((b x (1:X))*z)) (T u x))) = (K x (b (y*z) (u*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*((b x (1:X))*z)) j))) (Eq.symm (e13 u x)))) (e2923 x y z (u*x)))
theorem e2925 [Identities X] (x y z : X) : ((b x y)*(K (b z (s z (b (b x y) (b x (1:X))))) z)) = (b x (T y z)) :=
  (Eq.trans (Eq.symm (e255 (b x (1:X)) (b x y) z)) (e466 x y z))
theorem e2926 [Identities X] (x y z : X) : (K x (b y (T z x))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2925 y z x))) (e2745 x (b y z) (b x (s x (b (b y z) (b y (1:X)))))))
theorem e2927 [Identities X] (x y z u : X) : (K x (b (y*((b x (1:X))*z)) u)) = (K x (b (y*z) (u*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2924 x y z u)) (e2926 x (y*((b x (1:X))*z)) u)))
theorem e2928 [Identities X] (x y z u : X) : (K x (b (y*(b x z)) u)) = (K x (b (y*z) (u*x))) :=
  (Eq.trans (Eq.symm (e2915 x y z u)) (e2927 x y z u))
theorem e2929 [Identities X] (x y z u w : X) : (L (K x (b (y*(b x z)) (b u w))) (b u w) u) = (K x (b (u*(y*(s z x))) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b u w) u)) (e2814 x y z (b u w)))) (e2873 x (y*(s z x)) u w))
theorem e2930 [Identities X] (x y z u w : X) : (L (K x (b (y*z) ((b u w)*x))) (b u w) u) = (K x (b (u*(y*(s z x))) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b u w) u)) (e2928 x y z (b u w)))) (e2929 x y z u w))
theorem e2931 [Identities X] (x y z u : X) : (L (K x (b y ((b z u)*x))) (b z u) z) = (K x (b (z*y) (u*x))) :=
  (Eq.trans (e2911 x y z u) (e2928 x z y u))
theorem e2932 [Identities X] (x y z u w : X) : (K x (b (y*(z*(s u x))) w)) = (K x (b (y*(z*u)) (w*x))) :=
  (Eq.trans (Eq.symm (e2930 x z u y w)) (e2931 x (z*u) y w))
theorem e2933 [Identities X] (x y z : X) : ((K (T x y) z)*y) = (y*(K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e2600 x y z))) (e2557 y (T x y) z)))
theorem e2934 [Identities X] (x y z : X) : ((K x (T y z))*(z*(K y x))) = z :=
  (e2616 (T y z) x z (z*(K y x)) (e2933 y z x))
theorem e2935 [Identities X] (x y z u : X) : (K x (b y (z*(K u x)))) = (K x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e2934 x u z))) (e2895 x y (T u z) (z*(K u x)))))
theorem e2936 [Identities X] (x y z u : X) : (K x (b y (z*(s u x)))) = (K x (b y (z*(b x u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e2804 z u x))) (e2935 x y (z*(s u x)) (b x u))))
theorem e2937 [Identities X] (x y z : X) : (K (s x y) (T z y)) = (K (b y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e43 x y))) (e2562 (s x y) y z)))
theorem e2938 [Identities X] (x y z : X) : (s (x*(T (b x y) z)) y) = (K (b (s x y) (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2360 (s x y) z)) (e756 x y z)))
theorem e2939 [Identities X] (x y z : X) : (s (x*(T (b x y) z)) y) = (K (s y x) z) :=
  (Eq.trans (e1659 x y z) (Eq.symm (e2348 (s y x) z)))
theorem e2940 [Identities X] (x y z : X) : (K (b (s x y) (1:X)) z) = (K (s y x) z) :=
  (Eq.trans (Eq.symm (e2938 x y z)) (e2939 x y z))
theorem e2941 [Identities X] (x y z : X) : (K (s (b x y) y) z) = (K (b x (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) z)) (e165 y x))) (e2940 y (b x y) z)))
theorem e2942 [Identities X] (x y z : X) : (K (b x (b y x)) z) = (K (b y (1:X)) (T z x)) :=
  (Eq.trans (Eq.symm (e2937 (b y x) x z)) (e2941 y x (T z x)))
theorem e2943 [Identities X] (x y : X) : (s (1:X) (T (b (b x (1:X)) (1:X)) y)) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (T j y))) (e145 x (1:X)))) (e561 x y))
theorem e2944 [Identities X] (x y z : X) : (K (b (T x y) (1:X)) z) = (T (K (b x (1:X)) z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2943 x y))) (e2531 (b x (1:X)) y z))
theorem e2945 [Identities X] (x y z : X) : (K (b (T x y) (1:X)) z) = (K (b x (1:X)) (T z y)) :=
  (Eq.trans (e2944 x y z) (Eq.symm (e2558 (b x (1:X)) z y)))
theorem e2946 [Identities X] (x y z : X) : (K (b (T x y) (1:X)) z) = (K (b y (b x y)) z) :=
  (Eq.trans (e2945 x y z) (Eq.symm (e2942 y x z)))
theorem e2947 [Identities X] (x y z : X) : (K (b (T x y) (1:X)) z) = (K (b (x*y) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) z)) (Eq.symm (e13 x y)))) (e2504 y (x*y) z))
theorem e2948 [Identities X] (x y z : X) : (K (b (x*y) y) z) = (K (b y (b x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2946 x y z)) (e2947 x y z)))
theorem e2949 [Identities X] (x y : X) : (b (T x y) (1:X)) = (b x (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e2347 y x)))) (e1109 x y)))
theorem e2950 [Identities X] (x y : X) : (T x y) = (s (1:X) (b x (K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e2949 x y))) (e165 (1:X) (T x y))))
theorem e2951 [Identities X] (x y z : X) : (s (1:X) (b x (K (b y (b z y)) x))) = (T x (b (z*y) y)) :=
  (Eq.symm (Eq.trans (e2950 x (b (z*y) y)) (congrArg (fun j : X => (s (1:X) (b x j))) (e2948 z y x))))
theorem e2952 [Identities X] (x y z : X) : (T x (b (y*z) z)) = (T x (b z (b y z))) :=
  (Eq.symm (Eq.trans (e2950 x (b z (b y z))) (e2951 x z y)))
theorem e2953 [Identities X] (x y z : X) : (x*(K x (b y (b z y)))) = (T x (b (z*y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2952 x z y))) (e2349 x (b y (b z y)))))
theorem e2954 [Identities X] (x y z : X) : (K x (b (y*z) z)) = (K x (b z (b y z))) :=
  (Eq.symm (e2 x (K x (b (y*z) z)) (T x (b (y*z) z)) (K x (b z (b y z))) (Eq.symm (e2349 x (b (y*z) z))) (e2953 x z y)))
theorem e2955 [Identities X] (x y z u : X) : (K x (b (y*(z*(s u x))) (z*(b x u)))) = (K x (b (z*(s u x)) (b y (z*(s u x))))) :=
  (Eq.trans (Eq.symm (e2936 x (y*(z*(s u x))) z u)) (e2954 x y (z*(s u x))))
theorem e2956 [Identities X] (x y z u : X) : (K x (b (y*(s z x)) (b u (y*(s z x))))) = (K x (b (u*(y*z)) ((y*(b x z))*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2932 x u y z (y*(b x z)))) (e2955 x u y z)))
theorem e2957 [Identities X] (x y z u : X) : ((K x y)*z) = (z*u) → (K x (T y z)) = u :=
  fun h1 => (e24 z (K x (T y z)) u (Eq.trans (e2557 z x y) h1))
theorem e2958 [Identities X] (x y z : X) : ((K x (s y z))*z) = (z*(K x (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*(K x j))) (e43 y z))) (e2557 z x (s y z))))
theorem e2959 [Identities X] (x y z : X) : ((K x (b (s y z) (1:X)))*y) = (y*(K x (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e2834 x y z)))) (e2958 x z y))
theorem e2960 [Identities X] (x y z : X) : (K x (T (b (s y z) (1:X)) y)) = (K x (b y z)) :=
  (e2957 x (b (s y z) (1:X)) y (K x (b y z)) (e2959 x y z))
theorem e2961 [Identities X] (x y z : X) : (K x (T (b y (1:X)) z)) = (K x (b z (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b j (1:X)) z))) (e165 z y))) (e2960 x z (b y z)))
theorem e2962 [Identities X] (x y z u : X) : (K x (b (y*(z*u)) ((z*(b x u))*x))) = (K x (T (b y (1:X)) (z*(s u x)))) :=
  (Eq.symm (Eq.trans (e2961 x y (z*(s u x))) (e2956 x z u y)))
theorem e2963 [Identities X] (x y z : X) : ((K (L x y z) (z*y))*(z*(y*x))) = ((L x y z)*(z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (L x y z) (z*y))*j)) (e37 z y x))) (e2881 (L x y z) (z*y)))
theorem e2964 [Identities X] (x y z u : X) : (K x (b (L (s (1:X) y) z u) (1:X))) = (L (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x j) z u)) (e97 (1:X) y))) (e2436 x (s (1:X) y) z u)))
theorem e2965 [Identities X] (x y z : X) : (K (x*(K y z)) y) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e2474 x y z))) (e2747 (x*(K y z)) z y)))
theorem e2966 [Identities X] (x y z u w : X) : (K (x*(L (K y z) u w)) y) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) y)) (e2964 y z u w))) (e2965 x y (b (L (s (1:X) z) u w) (1:X))))
theorem e2967 [Identities X] (x y z u w : X) : (K (x*(K (L y z u) w)) y) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) y)) (e2510 y w z u))) (e2966 x y w (z*y) u))
theorem e2968 [Identities X] (x y z u w : X) : (K ((K (L x y z) u)*w) x) = (K w x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e2557 w (L x y z) u))) (e2967 w x y z (T u w)))
theorem e2969 [Identities X] (x y z : X) : (K (x*(K y x)) z) = (K x (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T z y))) (e2592 x y))) (e2600 (x*(K y x)) y z)))
theorem e2970 [Identities X] (x y z u w v5 : X) : (K x (T y ((K (L x z u) w)*v5))) = (K (x*(K v5 x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) y)) (e2968 x z u w v5))) (e2969 x ((K (L x z u) w)*v5) y)))
theorem e2971 [Identities X] (x y z u w v5 : X) : (K x (T y ((K (L x z u) w)*v5))) = (K x (T y v5)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2970 x y z u w v5))) (e2969 x v5 y))
theorem e2972 [Identities X] (x y z u : X) : (K x (T y ((L x z u)*(u*z)))) = (K x (T y (u*(z*x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e2963 x z u))) (e2971 x y z u (u*z) (u*(z*x))))
theorem e2973 [Identities X] (x y z u : X) : (b (L x y z) (x*((L x y z)*u))) = (x*u) :=
  (e117 (L x y z) (x*u) (x*((L x y z)*u)) (e625 x y z u))
theorem e2974 [Identities X] (x y z : X) : (L (s (b x (y*(x*z))) z) z x) = (s (z*(T y (x*z))) z) :=
  (Eq.trans (e2081 x (y*(x*z)) z) (congrArg (fun j : X => (s (z*j) z)) (Eq.symm (e13 y (x*z)))))
theorem e2975 [Identities X] (x y z : X) : (L (s (b x (y*(x*z))) z) z x) = (T (s (z*y) z) (x*z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2974 x y z))) (e66 z y (x*z)))
theorem e2976 [Identities X] (x y z u : X) : (T (s (x*y) x) ((L y z u)*x)) = (L (s (y*x) x) x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s j x) x (L y z u))) (e2973 y z u x))) (e2975 (L y z u) y x)))
theorem e2977 [Identities X] (x y z u : X) : (T (s (x*y) x) ((L y z u)*x)) = (L y x (L y z u)) :=
  (Eq.trans (e2976 x y z u) (congrArg (fun j : X => (L j x (L y z u))) (e15 y x)))
theorem e2978 [Identities X] (x y z u : X) : (T (x*(K y x)) ((L x z u)*y)) = (L x y (L x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j ((L x z u)*y))) (e2350 y x))) (e2977 y x z u))
theorem e2979 [Identities X] (x y z : X) : (T (T (x*(K y x)) z) y) = (T x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e2592 x y))) (e63 (x*(K y x)) y z)))
theorem e2980 [Identities X] (x y z u : X) : (K (T (x*(K y x)) z) u) = (K (T x z) (T u y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u y))) (e2979 x y z))) (e2600 (T (x*(K y x)) z) y u)))
theorem e2981 [Identities X] (x y z u w : X) : (K (T x ((L x y z)*u)) (T w u)) = (K (L x u (L x y z)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e2978 x u y z))) (e2980 x u ((L x y z)*u) w)))
theorem e2982 [Identities X] (x y z u : X) : (K (T x y) (T (T z y) u)) = (K x (T z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) j)) (e63 z u y))) (e2600 x y (T z u)))
theorem e2983 [Identities X] (x y z u w : X) : (K (L x y (L x z u)) (T w ((L x z u)*y))) = (K x (T w y)) :=
  (Eq.trans (Eq.symm (e2981 x z u y (T w ((L x z u)*y)))) (e2982 x ((L x z u)*y) w y))
theorem e2984 [Identities X] (x y z u w : X) : (L (K x y) z (L x u w)) = (K x y) :=
  (e230 (L x u w) z (K x y) (K x y) (e2465 x u w z y))
theorem e2985 [Identities X] (x y z u w : X) : (K (L x y (L x z u)) w) = (K x w) :=
  (Eq.symm (Eq.trans (Eq.symm (e2984 x w (y*x) z u)) (e2510 x w y (L x z u))))
theorem e2986 [Identities X] (x y z u w : X) : (K x (T y ((L x z u)*w))) = (K x (T y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2983 x w z u y)) (e2985 x w z u (T y ((L x z u)*w)))))
theorem e2987 [Identities X] (x y z u : X) : (K x (T y (z*(u*x)))) = (K x (T y (z*u))) :=
  (Eq.trans (Eq.symm (e2972 x y u z)) (e2986 x y u z (z*u)))
theorem e2988 [Identities X] (x y z u : X) : (K x (T y (z*(s u x)))) = (K x (T y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (z*j)))) (e17 u x))) (e2987 x y z (s u x))))
theorem e2989 [Identities X] (x y z u : X) : (K x (b (y*(z*u)) ((z*(b x u))*x))) = (K x (T (b y (1:X)) (z*u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e2962 x y z u))) (e2988 x (b y (1:X)) z u))
theorem e2990 [Identities X] (x y z u : X) : (K x (T (b (s y (z*u)) (1:X)) (z*u))) = (K x (b y ((z*(b x u))*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j ((z*(b x u))*x)))) (e17 y (z*u)))) (e2989 x (s y (z*u)) z u)))
theorem e2991 [Identities X] (x y z : X) : (K x (T (b (s y z) (1:X)) z)) = (K x (b (b z y) (1:X))) :=
  (e2 z (K x (b (b z y) (1:X))) ((K x (b (s y z) (1:X)))*z) (K x (T (b (s y z) (1:X)) z)) (Eq.symm (e2500 x y z)) (e2557 z x (b (s y z) (1:X))))
theorem e2992 [Identities X] (x y z u : X) : (K x (b y ((z*(b x u))*x))) = (K x (b (b (z*u) y) (1:X))) :=
  (Eq.trans (Eq.symm (e2990 x y z u)) (e2991 x y (z*u)))
theorem e2993 [Identities X] (x y z u : X) : (K x (b y ((z*(b x u))*x))) = (K x (b y (z*u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e2992 x y z u))) (e2484 x (z*u) y))
theorem e2994 [Identities X] (x y z : X) : (K x (b y (((b x y)*z)*x))) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e9 (b x y) z))) (e2901 x y ((b x y)*z))))
theorem e2995 [Identities X] (x y z : X) : (K x (b y ((b x y)*z))) = (K x (b x z)) :=
  (Eq.trans (Eq.symm (e2993 x y (b x y) z)) (e2994 x y (b x z)))
theorem e2996 [Identities X] (x y z u : X) : (x*(K (b (b x (y*z)) (1:X)) u)) = (y*(z*(T (b z (b y x)) u))) :=
  (Eq.trans (Eq.symm (e2361 (y*z) x u)) (e357 y z x u))
theorem e2997 [Identities X] (x y z : X) : (x*(K (b (b x (y*z)) (1:X)) z)) = (y*((b z (b y x))*z)) :=
  (Eq.trans (e2996 x y z z) (congrArg (fun j : X => (y*j)) (e23 z (b z (b y x)))))
theorem e2998 [Identities X] (x y z : X) : (x*(K (b (y*z) x) z)) = (y*((b z (b y x))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2504 x (y*z) z))) (e2997 x y z))
theorem e2999 [Identities X] (x y z : X) : (K (b (x*y) z) y) = (K (b (y*x) z) y) :=
  (e2 z (K (b (y*x) z) y) (x*((b y (b x z))*y)) (K (b (x*y) z) y) (e2823 z y x) (e2998 z x y))
theorem e3000 [Identities X] (x y z : X) : (s (1:X) (K (b (x*y) z) x)) = (K x (b (y*x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e2999 y x z))) (e2533 (b (y*x) z) x))
theorem e3001 [Identities X] (x y z : X) : (K x (b (y*x) z)) = (K x (b (x*y) z)) :=
  (Eq.trans (Eq.symm (e3000 x y z)) (e2533 (b (x*y) z) x))
theorem e3002 [Identities X] (x y z : X) : (K x (b (y*x) z)) = (K x (b y (b x z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3001 x y z))) (e2878 x y z))
theorem e3003 [Identities X] (x y z : X) : (L (K x (b x y)) y z) = (K x (b z (b x (z*y)))) :=
  (Eq.trans (e2487 x x y z) (e3002 x z (z*y)))
theorem e3004 [Identities X] (x y z : X) : (K x (b (b x y) (b x z))) = (K x (b y z)) :=
  (Eq.trans (e2900 x y (b x z)) (congrArg (fun j : X => (K x (b y j))) (e3 x z)))
theorem e3005 [Identities X] (x y z : X) : (L (K x (b x y)) y (b x z)) = (K x (b z ((b x z)*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3003 x y (b x z)))) (e3004 x z ((b x z)*y)))
theorem e3006 [Identities X] (x y z : X) : (L (K x (b x y)) y (b x z)) = (K x (b x y)) :=
  (Eq.trans (e3005 x y z) (e2995 x z y))
theorem e3007 [Identities X] (x y z : X) : (L (K x (b x y)) y z) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x (b x y)) y j)) (e9 x z))) (e3006 x y (x*z)))
theorem e3008 [Identities X] (x y z : X) : (a x y (K z (b z y))) = (1:X) :=
  (e2736 (K z (b z y)) y x (e3007 z y x))
theorem e3009 [Identities X] (x y z : X) : (a x y (K (b z y) z)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2802 z y))) (e3008 x y (b z y)))
theorem e3010 [Identities X] (x y z : X) : (L (K (b x y) x) y z) = (K (b x y) x) :=
  (e265 z y (K (b x y) x) (e3009 z y x))
theorem e3011 [Identities X] (x y z : X) : (K (b (x*y) z) y) = (K (b x (b y z)) y) :=
  (Eq.trans (e2999 x y z) (e2822 y x z))
theorem e3012 [Identities X] (x y z : X) : (L (K (b x y) x) y z) = (K (b z (b x (z*y))) x) :=
  (Eq.trans (e2507 x y x z) (e3011 z x (z*y)))
theorem e3013 [Identities X] (x y z : X) : (K (b x (b y (x*z))) y) = (K (b y z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3010 y z x)) (e3012 y z x)))
theorem e3014 [Identities X] (x y z : X) : ((x*y)*(K (b x (b z (x*y))) z)) = (x*((b z y)*z)) :=
  (Eq.trans (e2824 (x*y) x z) (congrArg (fun j : X => (x*((b z j)*z))) (e9 x y)))
theorem e3015 [Identities X] (x y z : X) : ((x*y)*(K (b z y) z)) = (x*((b z y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e3013 x z y))) (e3014 x y z))
theorem e3016 [Identities X] (x y z : X) : (R x y (K (b z y) z)) = x :=
  (e2798 x y z x (e3015 x y z))
theorem e3017 [Identities X] (x y z : X) : (R x (y*z) (K z y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (y*z) (K j y))) (e9 y z))) (e3016 x (y*z) y))
theorem e3018 (x y z : X) : ((R x (y*z) (K z y))*(z*y)) = ((x*(y*z))*(K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (y*z) (K z y))*j)) (e6 y z))) (e72 x (y*z) (K z y)))
theorem e3019 [Identities X] (x y z : X) : ((x*(y*z))*(K z y)) = (x*(z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*y))) (e3017 x y z))) (e3018 x y z)))
theorem e3020 [Identities X] (x y z : X) : (K x (L y x z)) = (K x y) :=
  (e2797 z y x (K x y) (e3019 z y x))
theorem e3021 [Identities X] (x y z : X) : (K (L x y z) y) = (K x (L y x z)) :=
  (Eq.trans (Eq.symm (e2657 x y y z)) (e2490 x y x z))
theorem e3022 [Identities X] (x y z : X) : (b ((s x y)*(K y z)) (x*(K y z))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x y)*(K y z)) j)) (e2443 x y z))) (e2646 (s x y) y z))
theorem e3023 [Identities X] (x y z u : X) : (b ((x*(T (b x y) z))*u) (y*u)) = (K z (b (x*u) (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*u))) (e391 x u y z))) (e2725 (x*u) (y*u) z))
theorem e3024 [Identities X] (x y z u : X) : (b (((s x y)*(T y z))*u) (x*u)) = (K z (b ((s x y)*u) (x*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (((s x y)*(T j z))*u) (x*u))) (e97 x y))) (e3023 (s x y) x z u))
theorem e3025 [Identities X] (x y z u : X) : (K x (b ((s y z)*u) (y*u))) = (b ((y*(K z x))*u) (y*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*u) (y*u))) (e2443 y z x))) (e3024 y z x u)))
theorem e3026 [Identities X] (x y z u : X) : (((x*(K y z))*u)*(K z (b ((s x y)*u) (x*u)))) = (x*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*(K y z))*u)*j)) (Eq.symm (e3025 z x y u)))) (e3 ((x*(K y z))*u) (x*u)))
theorem e3027 [Identities X] (x y z u : X) : (((x*(K y z))*(K y u))*(K z y)) = (x*(K y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*(K y z))*(K y u))*(K z j))) (e3022 x y u))) (e3026 x y z (K y u)))
theorem e3028 [Identities X] (x y z u : X) : ((x*(K y z))*(K u y)) = ((x*(K u y))*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(K y z))*(K u y))) (e2474 x u y))) (e3027 (x*(K u y)) y u z))
theorem e3029 [Identities X] (x y z u : X) : ((x*(K y z))*(K u y)) = (x*((K u y)*(K y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3028 x y z u))) (e2665 x u y z))
theorem e3030 [Identities X] (x y z : X) : (b (x*(K y z)) (x*z)) = (T z y) :=
  (e117 (x*(K y z)) (T z y) (x*z) (e2473 x y z))
theorem e3031 [Identities X] (x y z u : X) : (b ((x*(K y z))*(K u y)) (x*(T y z))) = (T y u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(K y z))*(K u y)) j)) (e2445 x y z))) (e3030 (x*(K y z)) u y))
theorem e3032 [Identities X] (x y z u : X) : (b (x*((K y z)*(K z u))) (x*(T z u))) = (T z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(T z u)))) (e3029 x z u y))) (e3031 x z u y))
theorem e3033 [Identities X] (x y z u w : X) : (b (x*((K y (L z y u))*(K z w))) (x*(T z w))) = (T z (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(j*(K z w))) (x*(T z w)))) (e3021 y z u))) (e3032 x (L y z u) z w))
theorem e3034 [Identities X] (x y z u w : X) : (T x (L y x z)) = (b (u*((K y x)*(K x w))) (u*(T x w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*(j*(K x w))) (u*(T x w)))) (e3020 y x z))) (e3033 u y x z w)))
theorem e3035 [Identities X] (x y z : X) : (T x (L y x z)) = (T x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3034 x y z (1:X) (1:X)))) (e3032 (1:X) y x (1:X)))
theorem e3036 [Identities X] (x y z : X) : ((L x y z)*(T y x)) = (y*(L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e3035 y x z))) (e23 (L x y z) y))
theorem e3037 [Identities X] (x y z u : X) : (b ((x*y)*(L x z u)) (x*((L x z u)*y))) = (K (L x z u) (x*y)) :=
  (Eq.symm (Eq.trans (e5 (L x z u) (x*y)) (congrArg (fun j : X => (b ((x*y)*(L x z u)) j)) (e625 x z u y))))
theorem e3038 [Identities X] (x y z : X) : (b ((x*(T y x))*(L x y z)) (x*(y*(L x y z)))) = (K (L x y z) (x*(T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(T y x))*(L x y z)) (x*j))) (e3036 x y z))) (e3037 x (T y x) y z))
theorem e3039 [Identities X] (x y z : X) : (b ((x*y)*(L y x z)) (y*(x*(L y x z)))) = (K (L y x z) (y*(T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(L y x z)) (y*(x*(L y x z))))) (e23 y x))) (e3038 y x z))
theorem e3040 [Identities X] (x y z u : X) : (b ((x*y)*(L y z u)) (y*(x*(L y z u)))) = (K y (x*(L y z u))) :=
  (Eq.symm (Eq.trans (e5 y (x*(L y z u))) (congrArg (fun j : X => (b j (y*(x*(L y z u))))) (e172 x y z u))))
theorem e3041 [Identities X] (x y z : X) : (K (L x y z) (x*(T y x))) = (K x (y*(L x y z))) :=
  (Eq.trans (Eq.symm (e3039 y x z)) (e3040 y x y z))
theorem e3042 [Identities X] (x y z : X) : (K (L x y z) (y*x)) = (K x (y*(L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) j)) (e23 x y))) (e3041 x y z))
theorem e3043 [Identities X] (x y z : X) : (K (L x y z) (y*x)) = (K x (y*x)) :=
  (Eq.trans (Eq.symm (e2510 x (y*x) y z)) (e2377 x (y*x) z))
theorem e3044 [Identities X] (x y : X) : ((K x y)*(s (y*x) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (y*x) y))) (Eq.symm (e2347 x y)))) (e2058 y x))
theorem e3045 [Identities X] (x y : X) : (K x y) = (s x (s (y*x) y)) :=
  (Eq.symm (e19 (K x y) (s (y*x) y) x (e3044 x y)))
theorem e3046 [Identities X] (x y : X) : (s x (s (T (x*y) x) y)) = (K x (x*y)) :=
  (Eq.symm (Eq.trans (e3045 x (x*y)) (congrArg (fun j : X => (s x j)) (e2288 x y))))
theorem e3047 [Identities X] (x y : X) : (s x (s (y*(R x y x)) y)) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (s j y))) (Eq.symm (e2315 y x)))) (e3046 x y))
theorem e3048 [Identities X] (x y : X) : (s x (R (s (y*x) y) y x)) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e58 y x y x)))) (e3047 x y))
theorem e3049 [Identities X] (x y : X) : (s x (R (s (y*x) y) y x)) = (K x (y*x)) :=
  (Eq.symm (Eq.trans (e3045 x (y*x)) (congrArg (fun j : X => (s x j)) (Eq.symm (e49 (y*x) y x)))))
theorem e3050 [Identities X] (x y : X) : (K x (y*x)) = (K x (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3048 x y)) (e3049 x y)))
theorem e3051 [Identities X] (x y z : X) : (K (L x y z) (y*x)) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3043 x y z))) (e3050 x y))
theorem e3052 [Identities X] (x y z : X) : (K x (y*(L x y z))) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (e3042 x y z)) (e3051 x y z))
theorem e3053 [Identities X] (x y z u w : X) : (L (K x (x*y)) (z*x) u) = (K (L x z u) (y*(L x y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (z*x) u)) (e3052 x y w))) (e2510 x (y*(L x y w)) z u))
theorem e3054 [Identities X] (x y z u w : X) : (K (L x y z) (u*(L x u w))) = (K (L x y z) (x*u)) :=
  (Eq.trans (Eq.symm (e3053 x u y z w)) (e2510 x (x*u) y z))
theorem e3055 [Identities X] (x y z : X) : (s (x*(K y z)) (T y z)) = (s x y) :=
  (e718 x y (K y z) (s x y) (T y z) (e2442 (s x y) y z))
theorem e3056 [Identities X] (x y z u w : X) : (L (K x y) (z*(K y u)) w) = (K x (L y (s z y) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j w))) (e3055 z y u))) (e2690 x y (z*(K y u)) u w)))
theorem e3057 [Identities X] (x y z u w : X) : (L (K x y) (z*(K y u)) w) = (L (K x y) z w) :=
  (Eq.trans (Eq.symm (Eq.symm (e3056 x y z u w))) (e2489 x y z w))
theorem e3058 [Identities X] (x y z u : X) : ((x*y)*((L z y x)*(T (b (L z y x) (1:X)) u))) = (x*(y*(z*(T (b z (1:X)) u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e122 u (L z y x)))) (e259 x y u z))
theorem e3059 [Identities X] (x y z u : X) : ((x*y)*(K (s (1:X) (L z y x)) u)) = (x*(y*(z*(T (b z (1:X)) u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2525 (L z y x) u))) (e3058 x y z u))
theorem e3060 [Identities X] (x y z u : X) : ((x*y)*(K (s (1:X) (L z y x)) u)) = (x*(y*(K (s (1:X) z) u))) :=
  (Eq.trans (e3059 x y z u) (congrArg (fun j : X => (x*(y*j))) (e2525 z u)))
theorem e3061 [Identities X] (x y z u : X) : (L (K (s (1:X) x) y) z u) = (K (s (1:X) (L x z u)) y) :=
  (e230 u z (K (s (1:X) (L x z u)) y) (K (s (1:X) x) y) (e3060 u z x y))
theorem e3062 [Identities X] (x y z u : X) : (K (s (1:X) (L (s (1:X) x) y z)) u) = (L (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e1882 x u))) (e3061 (s (1:X) x) u y z)))
theorem e3063 [Identities X] (x y z u : X) : (R x (K y z) (K z u)) = x :=
  (e830 x (K y z) (K z u) x (e2665 x y z u))
theorem e3064 [Identities X] (x y z u w v5 : X) : (R x (L (K y z) u w) (K z v5)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j (K z v5))) (e3062 y u w z))) (e3063 x (s (1:X) (L (s (1:X) y) u w)) z v5))
theorem e3065 [Identities X] (x y z u w : X) : (b (x*y) ((x*(y*(K z u)))*(K u w))) = ((L (K z u) y x)*(K u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*(y*(K z u)))*(K u w)))) (e3064 (x*y) z u y x w))) (e2214 x y (K z u) (K u w)))
theorem e3066 [Identities X] (x y z u : X) : (b (x*y) ((x*(y*(K z u)))*(K u z))) = (a x (y*(K z u)) (K u z)) :=
  (Eq.symm (Eq.trans (e267 x (y*(K z u)) (K u z)) (congrArg (fun j : X => (b (x*j) ((x*(y*(K z u)))*(K u z)))) (e2474 y z u))))
theorem e3067 [Identities X] (x y z u : X) : (a x (y*(K z u)) (K u z)) = ((L (K z u) y x)*(K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3065 x y z u z)) (e3066 x y z u)))
theorem e3068 [Identities X] (x y z u w : X) : ((L (K x y) z u)*(K y w)) = ((K y w)*(L (K x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y w)*(L j z u))) (e1299 x y w))) (e77 (K y w) (K x y) z u)))
theorem e3069 [Identities X] (x y z u : X) : (a x (y*(K z u)) (K u z)) = ((K u z)*(L (K z u) y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3067 x y z u))) (e3068 z u y x z))
theorem e3070 [Identities X] (x y z u : X) : ((K x y)*(L (K y x) (z*(K x y)) u)) = (a u z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a u j (K x y))) (e2474 z x y))) (e3069 u (z*(K x y)) y x)))
theorem e3071 [Identities X] (x y z u : X) : ((K x y)*(L (K y x) z u)) = (a u z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e3057 y x z y u))) (e3070 x y z u))
theorem e3072 [Identities X] (x y z u w : X) : ((K x (b (L (b y (1:X)) z u) (1:X)))*w) = (b (L (K y x) z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e2384 y z u x))) (e2524 (b (L (b y (1:X)) z u) (1:X)) x w)))
theorem e3073 [Identities X] (x y z u w : X) : (b (L (K x y) z u) w) = ((L (K y x) z u)*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e2437 y x z u))) (e3072 y x z u w)))
theorem e3074 [Identities X] (x y z u w : X) : (b (L (K x y) z u) (K x w)) = ((K x w)*(L (K y x) z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3073 x y z u (K x w)))) (e3068 y x z u w))
theorem e3075 [Identities X] (x y z u : X) : (b (L (K x y) z u) (K x y)) = (a u z (K x y)) :=
  (Eq.trans (e3074 x y z u y) (e3071 x y z u))
theorem e3076 [Identities X] (x y z u w : X) : (x*(a y z (K u w))) = (K u w) → (L (K u w) z y) = x :=
  fun h1 => (Eq.symm (e698 x (L (K u w) z y) (K u w) (Eq.trans (congrArg (fun j : X => (x*j)) (e3075 u w z y)) h1)))
theorem e3077 [Identities X] (x y z u : X) : (K x (b (y*(s z x)) u)) = (K x (b (y*z) (u*x))) :=
  (Eq.trans (e2814 x y z u) (e2928 x y z u))
theorem e3078 [Identities X] (x y : X) : ((b x (T x y))*(b x (1:X))) = ((b x (1:X))*(b x (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (T x y))*j)) (e510 x y))) (e23 (b x (T x y)) (b x (1:X))))
theorem e3079 [Identities X] (x y : X) : (b (T x y) (K x (b x (1:X)))) = (x*(b (T x y) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (Eq.symm (e166 x)))) (e416 x y (s (1:X) x)))
theorem e3080 [Identities X] (x y : X) : (x*(b (T x y) (s (1:X) x))) = (s (1:X) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e1014 x y)) (e3079 x y)))
theorem e3081 [Identities X] (x y : X) : (L (s (1:X) x) (b x (T x y)) x) = ((b x (T x y))*(s (1:X) (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (T x y))*j)) (e3080 x y))) (e1267 x y (s (1:X) x))))
theorem e3082 [Identities X] (x y : X) : ((s (T x y) x)*(s (1:X) (T x y))) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (T x y) x)*j)) (e504 x y))) (e3 (s (T x y) x) (s (1:X) x)))
theorem e3083 [Identities X] (x y : X) : ((b x (T x y))*(s (1:X) (T x y))) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) (T x y)))) (e1128 x y))) (e3082 x y))
theorem e3084 [Identities X] (x y : X) : (L (s (1:X) x) (b x (T x y)) x) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e3081 x y))) (e3083 x y))
theorem e3085 [Identities X] (x y z : X) : (x*(y*(T z (x*y)))) = ((L z y x)*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e77 (x*y) z y x)) (e37 x y (T z (x*y)))))
theorem e3086 [Identities X] (x y : X) : (x*((b x (T x y))*(T (s (1:X) x) (x*(b x (T x y)))))) = ((s (1:X) x)*(x*(b x (T x y)))) :=
  (Eq.trans (e3085 x (b x (T x y)) (s (1:X) x)) (congrArg (fun j : X => (j*(x*(b x (T x y))))) (e3084 x y)))
theorem e3087 [Identities X] (x y : X) : (x*((b x (T x y))*(T (s (1:X) x) (T x y)))) = ((s (1:X) x)*(x*(b x (T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((b x (T x y))*(T (s (1:X) x) j)))) (e3 x (T x y)))) (e3086 x y))
theorem e3088 [Identities X] (x y : X) : ((s (1:X) x)*(x*(b x (T x y)))) = (x*((b x (T x y))*(b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((b x (T x y))*j))) (e1755 x y))) (e3087 x y)))
theorem e3089 [Identities X] (x y : X) : ((s (1:X) x)*(x*(b x (T x y)))) = (x*((b x (1:X))*(b x (T x y)))) :=
  (Eq.trans (e3088 x y) (congrArg (fun j : X => (x*j)) (e3078 x y)))
theorem e3090 [Identities X] (x y : X) : ((s (1:X) x)*(x*(b x (T x y)))) = (L (b x (T x y)) (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e3089 x y))) (e246 x (b x (T x y))))
theorem e3091 [Identities X] (x y : X) : (L (b x (T x y)) (b x (1:X)) x) = ((s (1:X) x)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e3 x (T x y)))) (e3090 x y)))
theorem e3092 [Identities X] (x y : X) : (L (b x (T x y)) (b x (1:X)) x) = (b x (T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3091 x y))) (e1753 x y))
theorem e3093 [Identities X] (x y : X) : (L (b x (x*(K x y))) (b x (1:X)) x) = (b x (T x (R y x (b (y*x) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) (b x (1:X)) x)) (e1171 x y))) (e3092 x (R y x (b (y*x) x))))
theorem e3094 [Identities X] (x y : X) : (b x (T x (R y x (b (y*x) x)))) = (L (K x y) (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) x)) (e9 x (K x y)))) (e3093 x y)))
theorem e3095 [Identities X] (x y : X) : (L (K x y) (b x (1:X)) x) = (b x (x*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e1171 x y))) (e3094 x y)))
theorem e3096 [Identities X] (x y : X) : (L (K x y) (b x (1:X)) x) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3095 x y))) (e9 x (K x y)))
theorem e3097 [Identities X] (x y : X) : ((b x (1:X))*(K x y)) = (b x (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3096 x y))) (e247 x (K x y))))
theorem e3098 [Identities X] (x y : X) : ((K x y)*(b x (1:X))) = (b x (K x y)) :=
  (Eq.trans (e802 x y) (e3097 x y))
theorem e3099 [Identities X] (x y : X) : (s (b x (1:X)) (b x (K x y))) = (K y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x (1:X)) j)) (e3098 x y))) (e2831 (b x (1:X)) x y))
theorem e3100 [Identities X] (x y z u : X) : (s (b x (1:X)) (b x (K x (b (y*z) (u*x))))) = (K (b (y*(s z x)) u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x (1:X)) (b x j))) (e3077 x y z u))) (e3099 x (b (y*(s z x)) u)))
theorem e3101 [Identities X] (x y z u : X) : (K (b (x*(s y z)) u) z) = (K (b (x*y) (u*z)) z) :=
  (Eq.trans (Eq.symm (e3100 z x y u)) (e3099 z (b (x*y) (u*z))))
theorem e3102 [Identities X] (x y z u : X) : (K (b (x*(s y z)) u) z) = (K (b (x*(b z y)) u) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) z)) (e2803 x z y))) (e2810 (x*(b z y)) z (b z y) u))
theorem e3103 [Identities X] (x y z u : X) : (K (b (x*(b y z)) u) y) = (K (b (x*z) (u*y)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3101 x z y u)) (e3102 x z y u)))
theorem e3104 [Identities X] (x y z : X) : (K (b (x*(b y (1:X))) z) y) = (K (b x (z*y)) y) :=
  (Eq.trans (e3103 x y (1:X) z) (congrArg (fun j : X => (K (b j (z*y)) y)) (e11 x)))
theorem e3105 [Identities X] (x y : X) : ((s ((b x y)*x) (T x y))*x) = (T ((b x y)*x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s ((b x y)*x) j)*x)) (e2305 x y))) (e2550 ((b x y)*x) x))
theorem e3106 [Identities X] (x y : X) : (s ((b x y)*x) (T x y)) = (b x (T y x)) :=
  (e16 (b x (T y x)) x (T ((b x y)*x) x) (s ((b x y)*x) (T x y)) (Eq.symm (e2047 x y)) (e3105 x y))
theorem e3107 [Identities X] (x y : X) : ((b x (T y x))*(T x y)) = ((b x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e3106 x y))) (e17 ((b x y)*x) (T x y)))
theorem e3108 [Identities X] (x y : X) : ((b x y)*(K y x)) = (b x (T y x)) :=
  (e16 (b x (T y x)) (T x y) ((b x y)*x) ((b x y)*(K y x)) (e3107 x y) (e2473 (b x y) y x))
theorem e3109 [Identities X] (x y : X) : (b x (T (x*y) x)) = (y*(K (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (x*y) x))) (e9 x y))) (e3108 x (x*y))))
theorem e3110 [Identities X] (x y z : X) : (b x (T (x*y) x)) = (y*z) → (K (x*y) x) = z :=
  fun h1 => (e24 y (K (x*y) x) z (Eq.trans (Eq.symm (e3109 x y)) h1))
theorem e3111 [Identities X] (x y z : X) : (b x (T (x*y) z)) = (y*(K (b (b y (b x (1:X))) (1:X)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2361 (b x (1:X)) y z)) (e248 x y z)))
theorem e3112 [Identities X] (x y z : X) : (b x (T (x*y) z)) = (y*(K (b (b x (1:X)) y) z)) :=
  (Eq.trans (e3111 x y z) (congrArg (fun j : X => (y*j)) (e2504 y (b x (1:X)) z)))
theorem e3113 [Identities X] (x y : X) : (K (b (b x (1:X)) y) x) = (K (x*y) x) :=
  (Eq.symm (e3110 x y (K (b (b x (1:X)) y) x) (e3112 x y x)))
theorem e3114 [Identities X] (x y z : X) : (L (K (x*y) x) y z) = (K (b (z*(b x (1:X))) (z*y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e3113 x y))) (e2507 (b x (1:X)) y x z))
theorem e3115 [Identities X] (x y z : X) : (L (K (x*y) x) y z) = (K (b z ((z*y)*x)) x) :=
  (Eq.trans (e3114 x y z) (e3104 z x (z*y)))
theorem e3116 [Identities X] (x y z : X) : ((K x (x*y))*(K (b z ((z*y)*x)) x)) = (a z y (K x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (x*y))*j)) (e3115 x y z))) (e3071 x (x*y) y z))
theorem e3117 [Identities X] (x y z : X) : ((K x y)*((K x z)*(K y x))) = (K x z) :=
  (e2 (K y x) (K x z) ((K x z)*(K y x)) ((K x y)*((K x z)*(K y x))) (Eq.symm (e2653 x z y)) (e2615 y x ((K x z)*(K y x))))
theorem e3118 [Identities X] (x y z : X) : ((K x (b y ((y*z)*x)))*(a y z (K x (x*z)))) = (K x (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y ((y*z)*x)))*j)) (e3116 x z y))) (e3117 x (b y ((y*z)*x)) (x*z)))
theorem e3119 [Identities X] (x y z : X) : (L (K x (x*y)) y z) = (K x (b z ((z*y)*x))) :=
  (e3076 (K x (b z ((z*y)*x))) z y x (x*y) (e3118 x z y))
theorem e3120 [Identities X] (x y z : X) : (L (K x (y*x)) y z) = (K x (b z ((z*y)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (Eq.symm (e3050 x y)))) (e3119 x y z))
theorem e3121 [Identities X] (x y z : X) : (L (K (L x y z) (y*(L x y z))) y z) = (K (L x y z) (y*x)) :=
  (Eq.trans (e3120 (L x y z) y z) (congrArg (fun j : X => (K (L x y z) j)) (e2156 z y x)))
theorem e3122 [Identities X] (x y z : X) : (L (K (L x y z) (y*(L x y z))) y z) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3121 x y z))) (e3051 x y z))
theorem e3123 [Identities X] (x y z : X) : (L (K (L x y z) (x*y)) y z) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e3054 x y z y z))) (e3122 x y z))
theorem e3124 [Identities X] (x y z : X) : (L (K x (x*y)) y z) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e2792 x y z))) (e3123 x y z))
theorem e3125 [Identities X] (x y z : X) : (s (1:X) (L (K x (x*y)) y z)) = (K (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (Eq.symm (e3124 x y z)))) (e2533 x (x*y)))
theorem e3126 [Identities X] (x y z u : X) : (s (1:X) (L (K x y) z u)) = (L (K y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e2438 y x z u))) (e165 (1:X) (L (K y x) z u)))
theorem e3127 [Identities X] (x y z : X) : (L (K (x*y) x) y z) = (K (x*y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e3125 x y z)) (e3126 x (x*y) y z)))
theorem e3128 [Identities X] (x y z : X) : (L (K (x*(b y z)) x) (b y z) y) = (K (b (y*(b x (1:X))) z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y z) y)) (e3113 x (b y z)))) (e2821 (b x (1:X)) y z x))
theorem e3129 [Identities X] (x y z : X) : (L (K (x*(b y z)) x) (b y z) y) = (K (b y (z*x)) x) :=
  (Eq.trans (e3128 x y z) (e3104 y x z))
theorem e3130 [Identities X] (x y z : X) : (K (b x (y*z)) z) = (K (z*(b x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3127 z (b x y) x)) (e3129 z x y)))
theorem e3131 [Identities X] (x y z u : X) : (L (x*(K y x)) z u) = (s (y*(L x z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e2350 y x))) (e79 y x z u))
theorem e3132 [Identities X] (x y : X) : (K x y) = (s (s (x*y) x) y) :=
  (Eq.symm (Eq.trans (e1619 x y) (Eq.symm (e2348 x y))))
theorem e3133 [Identities X] (x y z u : X) : (s (L (x*(K y x)) z u) (L x z u)) = (K y (L x z u)) :=
  (Eq.symm (Eq.trans (e3132 y (L x z u)) (congrArg (fun j : X => (s j (L x z u))) (Eq.symm (e3131 x y z u)))))
theorem e3134 [Identities X] (x y z u w : X) : (s (L (x*(K (x*(b y z)) x)) u w) (L x u w)) = (K (b y (z*x)) (L x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L (x*j) u w) (L x u w))) (e3130 y z x))) (e3133 x (b y (z*x)) u w))
theorem e3135 [Identities X] (x y z u w : X) : (K (b x (y*z)) (L z u w)) = (K (z*(b x y)) (L z u w)) :=
  (Eq.trans (Eq.symm (e3134 z x y u w)) (e3133 z (z*(b x y)) u w))
theorem e3136 [Identities X] (x y z u : X) : (L (K (b (b x y) z) u) z x) = (K (b y (x*z)) u) :=
  (Eq.trans (e2507 (b x y) z u x) (congrArg (fun j : X => (K (b j (x*z)) u)) (e3 x y)))
theorem e3137 [Identities X] (x y z u w : X) : (L (L (K x y) z u) y w) = (L (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e2377 x y w))) (e190 (K x y) y w z u)))
theorem e3138 [Identities X] (x y z u w : X) : (L (L (K x y) (z*y) u) y w) = (K x (L y z u)) :=
  (Eq.trans (e3137 x y (z*y) u w) (e2490 x y z u))
theorem e3139 [Identities X] (x y z u w : X) : (L (K x (L y z u)) y w) = (K x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y w)) (e2490 x y z u))) (e3138 x y z u w))
theorem e3140 [Identities X] (x y z u w : X) : (K (b (b x y) z) (L z u w)) = (K (b y (x*z)) (L z u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3136 x y z (L z u w))) (e3139 (b (b x y) z) z u w x)))
theorem e3141 [Identities X] (x y z u w : X) : (K (b (b x y) z) (L z u w)) = (K (z*(b y x)) (L z u w)) :=
  (Eq.trans (e3140 x y z u w) (e3135 y x z u w))
theorem e3142 [Identities X] (x y z u : X) : (T (L (K x y) z u) y) = (L (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e1069 x y))) (e41 (K x y) y z u)))
theorem e3143 [Identities X] (x y z u : X) : (T x (L (K y x) z u)) = x :=
  (e1 (L (K y x) z u) x (e3142 y x z u))
theorem e3144 [Identities X] (x y z : X) : (T x y) = (x*z) → (K x y) = z :=
  fun h1 => (e24 x (K x y) z (Eq.trans (Eq.symm (e2349 x y)) h1))
theorem e3145 [Identities X] (x y : X) : (T x (b (b y x) x)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e815 x x y))) (e2265 x (b (b y x) x))))
theorem e3146 [Identities X] (x y : X) : (T x (T y (s x y))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e2239 y x)))) (e3145 x y))
theorem e3147 [Identities X] (x y : X) : (T x (T y (s x y))) = (x*(K x y)) :=
  (Eq.trans (e3146 x y) (e2349 x y))
theorem e3148 [Identities X] (x y : X) : (K x (T y (s x y))) = (K x y) :=
  (e3144 x (T y (s x y)) (K x y) (e3147 x y))
theorem e3149 [Identities X] (x y : X) : (K x (b (b y x) x)) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2239 y x))) (e3148 x y))
theorem e3150 [Identities X] (x y : X) : (K x (s x y)) = (K x (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (e97 x y))) (e3149 x (s x y))))
theorem e3151 [Identities X] (x y z : X) : ((x*y)*(s (z*(b (x*y) y)) z)) = ((K z (b x (1:X)))*y) :=
  (Eq.trans (e76 x y z) (congrArg (fun j : X => (j*y)) (e2609 x z)))
theorem e3152 [Identities X] (x y z u : X) : ((K x (b (R y z u) (1:X)))*(z*u)) = (((y*z)*(s (x*(b (y*z) z)) x))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e2609 (R y z u) x))) (e1442 y z u x))
theorem e3153 [Identities X] (x y z u : X) : ((K x (b (R y z u) (1:X)))*(z*u)) = (((K x (b y (1:X)))*z)*u) :=
  (Eq.trans (e3152 x y z u) (congrArg (fun j : X => (j*u)) (e3151 y z x)))
theorem e3154 [Identities X] (x y z u : X) : (R (K x (b y (1:X))) z u) = (K x (b (R y z u) (1:X))) :=
  (Eq.symm (e16 (R (K x (b y (1:X))) z u) (z*u) (((K x (b y (1:X)))*z)*u) (K x (b (R y z u) (1:X))) (e72 (K x (b y (1:X))) z u) (e3153 x y z u)))
theorem e3155 [Identities X] (x y z u w : X) : (K x (b (R (s y z) u w) (1:X))) = (R (K x (s z y)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e2834 x y z))) (e3154 x (s y z) u w)))
theorem e3156 [Identities X] (x y z u : X) : (K x (b (R (s y z) z u) (1:X))) = (K x (s (z*u) (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (Eq.symm (e49 y z u)))) (e2834 x (y*u) (z*u)))
theorem e3157 [Identities X] (x y z u : X) : (R (K x (s y z)) y u) = (K x (s (y*u) (z*u))) :=
  (Eq.trans (Eq.symm (e3155 x z y y u)) (e3156 x z y u))
theorem e3158 [Identities X] (x y z u : X) : (R (K x (s y (s z u))) y u) = (K x (s (y*u) z)) :=
  (Eq.trans (e3157 x y (s z u) u) (congrArg (fun j : X => (K x (s (y*u) j))) (e17 z u)))
theorem e3159 [Identities X] (x y z : X) : (R (K x (b (s y z) x)) x z) = (K x (s (x*z) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x z)) (e3150 x (s y z)))) (e3158 x x y z))
theorem e3160 [Identities X] (x y z : X) : (R (K x (b (s y z) x)) x z) = (K x (b (s y (x*z)) (1:X))) :=
  (Eq.symm (Eq.trans (e2834 x y (x*z)) (Eq.symm (e3159 x y z))))
theorem e3161 [Identities X] (x y z u : X) : (R (T (K x (b (s y z) x)) u) x z) = (T (K x (b (s y (x*z)) (1:X))) u) :=
  (Eq.trans (e55 (K x (b (s y z) x)) u x z) (congrArg (fun j : X => (T j u)) (e3160 x y z)))
theorem e3162 [Identities X] (x y z u : X) : (R (T (K x (b (s y z) x)) u) x z) = (K x (T (b (s y (x*z)) (1:X)) u)) :=
  (Eq.trans (e3161 x y z u) (Eq.symm (e2558 x (b (s y (x*z)) (1:X)) u)))
theorem e3163 [Identities X] (x y z u : X) : (R (K x (T (b (s y z) x) u)) x z) = (K x (T (b (s y (x*z)) (1:X)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x z)) (Eq.symm (e2558 x (b (s y z) x) u)))) (e3162 x y z u))
theorem e3164 [Identities X] (x y : X) : (b (T x y) x) = (b y (T y (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e65 y x))) (e1662 (T x y) y))
theorem e3165 [Identities X] (x y z : X) : (R (b (T x y) x) y z) = (s ((T y (T x y))*z) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (Eq.symm (e3164 x y)))) (e1655 y (T x y) z))
theorem e3166 [Identities X] (x y z u w : X) : (L (R (b (T x y) z) u w) (T x y) y) = (R (b (x*y) (y*z)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e493 x y z))) (e168 (b (T x y) z) (T x y) y u w)))
theorem e3167 [Identities X] (x y z : X) : (L (s ((T x (T y x))*z) (x*z)) (T y x) x) = (R (b (y*x) (x*y)) x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (T y x) x)) (e3165 y x z))) (e3166 y x y x z))
theorem e3168 [Identities X] (x y z : X) : (L (s ((T x (T y x))*z) (x*z)) (T y x) x) = (R (K x y) x z) :=
  (Eq.trans (e3167 x y z) (congrArg (fun j : X => (R j x z)) (Eq.symm (e5 x y))))
theorem e3169 [Identities X] (x y z : X) : (R (K x y) x z) = (L (b x (T x (T y x))) (T y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (T y x) x)) (e1654 x (T y x) z))) (e3168 x y z)))
theorem e3170 [Identities X] (x y z : X) : (R (K x y) x z) = (K x y) :=
  (Eq.symm (Eq.trans (e2734 x y) (Eq.symm (e3169 x y z))))
theorem e3171 [Identities X] (x y z u : X) : (K x (T (b (s y (x*z)) (1:X)) u)) = (K x (T (b (s y z) x) u)) :=
  (Eq.trans (Eq.symm (e3163 x y z u)) (e3170 x (T (b (s y z) x) u) z))
theorem e3172 [Identities X] (x y z : X) : (K x (T (b (s y z) x) y)) = (K x (b y (x*z))) :=
  (Eq.trans (Eq.symm (e3171 x y z y)) (e2960 x y (x*z)))
theorem e3173 [Identities X] (x y z : X) : (K x (b y (x*(b z y)))) = (K x (T (b z x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b j x) y))) (e165 y z))) (e3172 x y (b z y))))
theorem e3174 [Identities X] (x y z : X) : (K x (b y ((b z y)*x))) = (K x (T (b z x) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2896 x y (b z y)))) (e3173 x y z))
theorem e3175 [Identities X] (x y z : X) : (K x (b (x*y) (z*x))) = (K x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (e9 x y))) (e2901 x (x*y) z)))
theorem e3176 [Identities X] (x y z : X) : (K x (T (b y x) (x*z))) = (K x (b z (b y (x*z)))) :=
  (Eq.trans (Eq.symm (e3174 x (x*z) y)) (e3175 x z (b y (x*z))))
theorem e3177 [Identities X] (x y z : X) : (K x (s y (z*y))) = (K x (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e15 z y))) (e2834 x (z*y) y)))
theorem e3178 [Identities X] (x y : X) : (K x (s (1:X) y)) = (K x (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e97 (1:X) y))) (e2432 x (s (1:X) y))))
theorem e3179 [Identities X] (x y z : X) : (K x (s y (z*y))) = (K x (s (1:X) z)) :=
  (Eq.symm (Eq.trans (e3178 x z) (Eq.symm (e3177 x y z))))
theorem e3180 [Identities X] (x y z : X) : ((T x (K y z))*(K y z)) = ((K y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y z))) (e2623 x z y))) (e2544 x z y))
theorem e3181 [Identities X] (x y z : X) : (K x (T (T y z) z)) = (K x y) :=
  (Eq.trans (e2558 x (T y z) z) (e2594 x y z))
theorem e3182 [Identities X] (x y z : X) : (K x (T (b y z) y)) = (K x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j y))) (e43 z y))) (e3181 x (s z y) y))
theorem e3183 [Identities X] (x y z : X) : (K (K x y) z) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2588 x y z))) (e2585 y z x))
theorem e3184 [Identities X] (x y z : X) : (K x (K y z)) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (e3183 x z y)) (e2589 x z y))
theorem e3185 [Identities X] (x y z : X) : ((K x y)*(K y (T x z))) = (K z (K y x)) :=
  (Eq.trans (e2669 x y z) (e3184 z x y))
theorem e3186 [Identities X] (x y z : X) : ((K (b x y) z)*(K z (s y x))) = (K x (K z (b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x y) z)*j)) (e3182 z x y))) (e3185 (b x y) z x))
theorem e3187 [Identities X] (x y z : X) : ((K (b x y) z)*(K z (s y x))) = (K z (K x (b x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3186 x y z))) (e2620 x z (b x y)))
theorem e3188 [Identities X] (x y z : X) : ((K x (s y z))*(K (b z y) x)) = (K x (K z (b z y))) :=
  (Eq.trans (e2653 x (s y z) (b z y)) (e3187 z y x))
theorem e3189 [Identities X] (x y : X) : (K x (s y x)) = (K x (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e43 y x))) (e2801 x (s y x))))
theorem e3190 [Identities X] (x y z : X) : (K x (T y (s z y))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2239 y z)))) (e2838 x y z))
theorem e3191 [Identities X] (x y z : X) : (T (K x y) (y*z)) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2301 y z))) (e3190 x y (y*z))))

end AimBound.Cert
