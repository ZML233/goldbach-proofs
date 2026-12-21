import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq028

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:9161. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e16355 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (K x y)) (K z (u*(L y x (b x (1:X)))))) = (K (s (K x y) x) (K z ((y*x)*u))) :=
  (e16342 (K x y) x z (u*(L y x (b x (1:X)))) (K (s (K x y) x) (K z ((y*x)*u))) (e16354 x y z u))
theorem e16356 [Identities X] [FlexibleAll X] (x y z u : X) : (K (s (K x y) x) (K z ((y*x)*u))) = (K (u*(L y x (b x (1:X)))) (K z x)) :=
  (Eq.symm (e12526 (K (u*(L y x (b x (1:X)))) (K z x)) (K (b x (K x y)) (K z (u*(L y x (b x (1:X)))))) (K (s (K x y) x) (K z ((y*x)*u))) (Eq.symm (e16340 x x y z (u*(L y x (b x (1:X)))))) (e16355 x y z u)))
theorem e16357 [Identities X] [FlexibleAll X] (x y z u : X) : (K (s (K x y) x) (K z ((y*x)*u))) = (K x (K (u*(L y x (b x (1:X)))) z)) :=
  (Eq.symm (e12439 (K x (K (u*(L y x (b x (1:X)))) z)) (K (u*(L y x (b x (1:X)))) (K z x)) (K (s (K x y) x) (K z ((y*x)*u))) (Eq.symm (e2590 (u*(L y x (b x (1:X)))) z x)) (e16356 x y z u)))
theorem e16358 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (K x y)) (K z ((y*x)*u))) = (K x (K (u*(L y x (b x (1:X)))) z)) :=
  (e16342 (K x y) x z ((y*x)*u) (K x (K (u*(L y x (b x (1:X)))) z)) (e16357 x y z u))
theorem e16359 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (y*(L z x (b x (1:X)))) u)) = (K ((z*x)*y) (K u x)) :=
  (Eq.symm (e12526 (K ((z*x)*y) (K u x)) (K (b x (K x z)) (K u ((z*x)*y))) (K x (K (y*(L z x (b x (1:X)))) u)) (Eq.symm (e16340 x x z u ((z*x)*y))) (e16358 x z u y)))
theorem e16360 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (y*(L z x (b x (1:X)))) u)) = (K x (K ((z*x)*y) u)) :=
  (Eq.symm (e12439 (K x (K ((z*x)*y) u)) (K ((z*x)*y) (K u x)) (K x (K (y*(L z x (b x (1:X)))) u)) (Eq.symm (e2590 ((z*x)*y) u x)) (e16359 x y z u)))
theorem e16361 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (y*(L z x (b x (1:X)))) u)) = (K (z*y) (K u x)) :=
  (Eq.symm (e12439 (K (z*y) (K u x)) (K x (K ((z*x)*y) u)) (K x (K (y*(L z x (b x (1:X)))) u)) (Eq.symm (e16339 x z y u)) (e16360 x y z u)))
theorem e16362 (x y z u : X) : (s x y) = z → (s x u) = z → y = u :=
  fun h k => canS₂ (h.trans k.symm)
theorem e16363 [Identities X] (x y z u : X) : (R (K x y) ((T y x)*z) u) = (s ((y*z)*u) (((T y x)*z)*u)) :=
  (Eq.trans (e48 (K x y) ((T y x)*z) u) (congrArg (fun j : X => (s (j*u) (((T y x)*z)*u))) (e5440 x y z)))
theorem e16364 [Identities X] (x y z u : X) : (s ((x*y)*z) (((T x u)*y)*z)) = (K u (R x y z)) :=
  (e12526 (s ((x*y)*z) (((T x u)*y)*z)) (R (K u x) ((T x u)*y) z) (K u (R x y z)) (Eq.symm (e16363 u x y z)) (e5223 u x u y z))
theorem e16365 [Identities X] (x y z u : X) : ((K (R x y z) u)*((x*y)*z)) = (((T x u)*y)*z) :=
  (e16362 ((x*y)*z) ((K (R x y z) u)*((x*y)*z)) (K u (R x y z)) (((T x u)*y)*z) (e2831 ((x*y)*z) (R x y z) u) (e16364 x y z u))
theorem e16366 [Identities X] (x y z u w v5 : X) : (K x (K (y*((K z u)*w)) v5)) = (K x (K v5 (y*w))) :=
  (e13335 x v5 (y*((K z u)*w)) (K x (K v5 (y*w))) (e11541 x v5 y z u w))
theorem e16367 [Identities X] (x y z u w v5 v6 : X) : (K x (K (y*(((T z u)*w)*v5)) v6)) = (K x (K v6 (y*((z*w)*v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (y*j) v6))) (e16365 z w v5 u))) (e16366 x y (R z w v5) u ((z*w)*v5) v6))
theorem e16368 [Identities X] (x y z u w : X) : (K x (K (y*(z*u)) w)) = (K x (K (y*(u*z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K j w))) (e3019 y u z))) (e11812 x (y*(u*z)) z u w))
theorem e16369 [Identities X] (x y z u w : X) : (K x (K (y*(((T z (b z (1:X)))*u)*(b z (1:X)))) w)) = (K x (K (y*(L u z (b z (1:X)))) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (y*j) w))) (e14429 z u))) (e16368 x y (b z (1:X)) ((T z (b z (1:X)))*u) w)))
theorem e16370 [Identities X] (x y z u w : X) : (K x (K y (z*((u*w)*(b u (1:X)))))) = (K x (K (z*(L w u (b u (1:X)))) y)) :=
  (e12526 (K x (K y (z*((u*w)*(b u (1:X)))))) (K x (K (z*(((T u (b u (1:X)))*w)*(b u (1:X)))) y)) (K x (K (z*(L w u (b u (1:X)))) y)) (Eq.symm (e16367 x z u (b u (1:X)) w (b u (1:X)) y)) (e16369 x z u w y))
theorem e16371 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (L (T y z) u w))*(K (L y u w) x)) = (K z (K x y)) :=
  (e2501 (K z (K x y)) x (L y u w) (K x (L (T y z) u w)) (e16296 z x y u w))
theorem e16372 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (L (T y z) u w))*(K y (L x u w))) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (L (T y z) u w))*j)) (e7216 y u w x))) (e16371 x y z u w))
theorem e16373 [Identities X] (x y z u w v5 : X) : (K x (L (T y (s z u)) w v5)) = (K x (L (T y (b u z)) w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j w v5))) (e14070 y z u))) (e14636 x (T y (s z u)) (s z u) z w v5)))
theorem e16374 [Identities X] (x y z u : X) : (b x (T x (L y z u))) = (K x (R y z u)) :=
  (e12439 (b x (T x (L y z u))) (K x (L y z u)) (K x (R y z u)) (Eq.symm (e2348 x (L y z u))) (e10250 x y z u))
theorem e16375 [Identities X] (x y z u w : X) : (K x (R y z u)) = w → (K x (L y z u)) = w :=
  fun h1 => (e12625 x (L y z u) w (Eq.trans (e16374 x y z u) h1))
theorem e16376 [Identities X] (x y z u : X) : (K x (b (T y z) (T (u*y) z))) = (K x (T u (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (b z y)))) (e15 u y))) (e14164 x (u*y) y z)))
theorem e16377 [Identities X] (x y z u w : X) : (K x (b (T y z) (T (u*y) z))) = w → (K x (T u (y*z))) = w :=
  fun h1 => (e14154 x u z y w (Eq.trans (Eq.symm (e16376 x y z u)) h1))
theorem e16378 [FlexibleAll X] (x y z u : X) : (s (T (x*y) x) x) = (y*(a z u z)) :=
  (Eq.trans (e13790 (x*y) x z u) (congrArg (fun j : X => (j*(a z u z))) (e9 x y)))
theorem e16379 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (R ((a x y x)*z) u w) = (s (((a v5 v6 v5)*(z*u))*w) (u*w)) :=
  (Eq.trans (e48 ((a x y x)*z) u w) (congrArg (fun j : X => (s (j*w) (u*w))) (Eq.symm (e12667 v5 v6 z u x y))))
theorem e16380 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (R ((a x y x)*z) u w) = (s ((a v5 v6 v5)*((z*u)*w)) (u*w)) :=
  (Eq.trans (e16379 x y z u w (1:X) (1:X)) (congrArg (fun j : X => (s j (u*w))) (Eq.symm (e12667 v5 v6 (z*u) w (1:X) (1:X)))))
theorem e16381 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (R ((a x y x)*z) u w) = ((a v5 v6 v5)*(s ((z*u)*w) (u*w))) :=
  (Eq.symm (e12439 ((a v5 v6 v5)*(s ((z*u)*w) (u*w))) (s ((a v5 v6 v5)*((z*u)*w)) (u*w)) (R ((a x y x)*z) u w) (Eq.symm (e7307 v5 v6 ((z*u)*w) (u*w))) (e16380 x y z u w v5 v6)))
theorem e16382 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (R ((a x y x)*z) u w) = ((a v5 v6 v5)*(R z u w)) :=
  (Eq.trans (e16381 x y z u w v5 v6) (congrArg (fun j : X => ((a v5 v6 v5)*j)) (Eq.symm (e48 z u w))))
theorem e16383 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b (a x y x) (R ((a z u z)*w) v5 v6)) = (R w v5 v6) :=
  (e117 (a x y x) (R w v5 v6) (R ((a z u z)*w) v5 v6) (Eq.symm (e16382 z u w v5 v6 x y)))
theorem e16384 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (x*(a y z y)) u w) = ((R x u w)*(a y z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y z y))) (e16383 y z y z x u w))) (e1601 (a y z y) x u w)))
theorem e16385 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (s (T (x*y) x) x) z u) = ((R y z u)*(a w v5 w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (Eq.symm (e16378 x y w v5)))) (e16384 y w v5 z u))
theorem e16386 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (s (T (x*y) x) x) z u) = (s (T (w*(R y z u)) w) w) :=
  (Eq.symm (e12439 (s (T (w*(R y z u)) w) w) ((R y z u)*(a (1:X) (1:X) (1:X))) (R (s (T (x*y) x) x) z u) (e16378 w (R y z u) (1:X) (1:X)) (e16385 x y z u (1:X) (1:X))))
theorem e16387 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (T (R (s (T (y*z) y) y) u w) (b v5 v6))) = (K x (b (T v6 v5) (T (T (v6*(R z u w)) v6) v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (b v5 v6)))) (Eq.symm (e16386 y z u w v6)))) (e14164 x (T (v6*(R z u w)) v6) v6 v5))
theorem e16388 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (R (T (s (T (y*z) y) y) (b u w)) v5 v6)) = (K x (b (T w u) (T (T (w*(R z v5 v6)) w) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e55 (s (T (y*z) y) y) (b u w) v5 v6)))) (e16387 x y z v5 v6 u w))
theorem e16389 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L (T (s (T (y*z) y) y) (b u w)) v5 v6)) = (K x (b (T w u) (T (T (w*(R z v5 v6)) w) u))) :=
  (e16375 x (T (s (T (y*z) y) y) (b u w)) v5 v6 (K x (b (T w u) (T (T (w*(R z v5 v6)) w) u))) (e16388 x y z u w v5 v6))
theorem e16390 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L (T (b y (y*z)) (b u w)) v5 v6)) = (K x (b (T w u) (T (T (w*(R z v5 v6)) w) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (T j (b u w)) v5 v6))) (e12875 (y*z) y))) (e16389 x y z u w v5 v6))
theorem e16391 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (T y z) (T (T (y*(R u w v5)) y) z))) = (K x (L (T u (b z y)) w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (T j (b z y)) w v5))) (e9 (1:X) u))) (e16390 x (1:X) u z y w v5)))
theorem e16392 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (T y z) (T ((R u w v5)*y) z))) = (K x (L (T u (b z y)) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (T y z) (T j z)))) (e12464 y (R u w v5)))) (e16391 x y z u w v5))
theorem e16393 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L (T y (b z u)) w v5)) = (K x (T (R y w v5) (u*z))) :=
  (Eq.symm (e16377 x u z (R y w v5) (K x (L (T y (b z u)) w v5)) (e16392 x u z y w v5)))
theorem e16394 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (R (T y (z*u)) w v5)) = (K x (L (T y (b u z)) w v5)) :=
  (Eq.symm (Eq.trans (e16393 x y u z w v5) (congrArg (fun j : X => (K x j)) (Eq.symm (e55 y (z*u) w v5)))))
theorem e16395 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L (T y (b z u)) w v5)) = (K x (L (T y (u*z)) w v5)) :=
  (Eq.symm (e16375 x (T y (u*z)) w v5 (K x (L (T y (b z u)) w v5)) (e16394 x y u z w v5)))
theorem e16396 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L (T y (s z u)) w v5)) = (K x (L (T y (z*u)) w v5)) :=
  (e12526 (K x (L (T y (s z u)) w v5)) (K x (L (T y (b u z)) w v5)) (K x (L (T y (z*u)) w v5)) (e16373 x y z u w v5) (e16395 x y u z w v5))
theorem e16397 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (b (y*z) u) w)) = (K x (K (b z (b y u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14935 z y u w))) (e13578 x (b z (b y u)) w z y))
theorem e16398 [Identities X] (x y z u : X) : (K (s x y) (K z u)) = (K z (K (b y x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K z j)) (e2937 x y u))) (e13760 z (s x y) u y)))
theorem e16399 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x (L (T y (s z u)) w v5))*(K y (L x w v5))) = (K x (K (b u z) y)) :=
  (Eq.symm (e12439 (K x (K (b u z) y)) (K (s z u) (K x y)) ((K x (L (T y (s z u)) w v5))*(K y (L x w v5))) (Eq.symm (e16398 z u x y)) (e16372 x y (s z u) w v5)))
theorem e16400 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((K x (L (T y (s z (u*w))) v5 v6))*(K y (L x v5 v6))) = (K x (K (b w (b u z)) y)) :=
  (Eq.symm (e12439 (K x (K (b w (b u z)) y)) (K x (K (b (u*w) z) y)) ((K x (L (T y (s z (u*w))) v5 v6))*(K y (L x v5 v6))) (Eq.symm (e16397 x u w z y)) (e16399 x y z (u*w) v5 v6)))
theorem e16401 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((K x (L (T y (s z (u*(b w (1:X))))) v5 v6))*(K y (L x v5 v6))) = (K x (K (w*(b u z)) y)) :=
  (Eq.trans (e16400 x y z u (b w (1:X)) v5 v6) (congrArg (fun j : X => (K x j)) (e14848 w (b u z) y)))
theorem e16402 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((K x (L (T y (z*(u*(b w (1:X))))) v5 v6))*(K y (L x v5 v6))) = (K x (K (w*(b u z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (L x v5 v6)))) (e16396 x y z (u*(b w (1:X))) v5 v6))) (e16401 x y z u w v5 v6))
theorem e16403 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(y*(b z (1:X)))) (K u w)) = (K u (K (z*(b y x)) w)) :=
  (e12526 (K (x*(y*(b z (1:X)))) (K u w)) ((K u (L (T w (x*(y*(b z (1:X))))) (1:X) (1:X)))*(K w (L u (1:X) (1:X)))) (K u (K (z*(b y x)) w)) (Eq.symm (e16372 u w (x*(y*(b z (1:X)))) (1:X) (1:X))) (e16402 u w x y z (1:X) (1:X)))
theorem e16404 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (z*(u*(b w (1:X)))))) = (K x (K (w*(b u z)) y)) :=
  (e13559 (z*(u*(b w (1:X)))) x y (K x (K (w*(b u z)) y)) (e16403 z u w x y))
theorem e16405 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (y*(L z u (b u (1:X)))) w)) = (K x (K (u*(b (u*z) y)) w)) :=
  (e12526 (K x (K (y*(L z u (b u (1:X)))) w)) (K x (K w (y*((u*z)*(b u (1:X)))))) (K x (K (u*(b (u*z) y)) w)) (Eq.symm (e16370 x w y u z)) (e16404 x w y (u*z) u))
theorem e16406 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (x*(b (x*y) z)) u)) = (K (y*z) (K u x)) :=
  (Eq.symm (e12526 (K (y*z) (K u x)) (K x (K (z*(L y x (b x (1:X)))) u)) (K x (K (x*(b (x*y) z)) u)) (Eq.symm (e16361 x z y u)) (e16405 x z y x u)))
theorem e16407 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (x*y) z) (K u x)) = (K (y*z) (K u x)) :=
  (e12526 (K (b (x*y) z) (K u x)) (K x (K (x*(b (x*y) z)) u)) (K (y*z) (K u x)) (Eq.symm (e16299 x (b (x*y) z) u)) (e16406 x y z u))
theorem e16408 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (b (x*y) z) u)) = (K (y*z) (K u x)) :=
  (e14951 (b (x*y) z) u x (K (y*z) (K u x)) (e16407 x y z u))
theorem e16409 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (b y (b x z)) u)) = (K (y*z) (K u x)) :=
  (e16289 x x y z u (K (y*z) (K u x)) (e16408 x y z u))
theorem e16410 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x y) (K z u)) = (K (x*y) (K u z)) :=
  (e16288 z x y u (K (x*y) (K u z)) (e16409 z x y u))
theorem e16411 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (K z (b x (y*u)))) = (K u (K (b x y) z)) :=
  (Eq.symm (e12526 (K u (K (b x y) z)) (K (b x y) (K (b x (y*u)) z)) (K (x*y) (K z (b x (y*u)))) (Eq.symm (e16286 x y u z)) (e16410 x y (b x (y*u)) z)))
theorem e16412 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (K z (x*(y*u)))) = (K u (K (b x y) z)) :=
  (e13518 (x*y) z x (y*u) (K u (K (b x y) z)) (e16411 x y z u))
theorem e16413 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (b y z) u)) = (K x (K (y*z) u)) :=
  (Eq.symm (e12526 (K x (K (y*z) u)) (K (y*z) (K u (y*(z*x)))) (K x (K (b y z) u)) (Eq.symm (e16267 y z u x)) (e16412 y z u x)))
theorem e16414 [Identities X] (x y z u : X) : ((K x (K (b y z) u))*(K x (s (s z y) u))) = (K x (b u (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (s z y) u)))) (Eq.symm (e12255 x y z u)))) (e11125 x u (s z y)))
theorem e16415 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K (y*z) u))*(K x (s (s z y) u))) = (K x (b u (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (s z y) u)))) (e16413 x y z u))) (e16414 x y z u))
theorem e16416 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (z*u)))*(K x (s (s u z) y))) = (K x (b y (s u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (s u z) y)))) (e3184 x (z*u) y))) (e16415 x z u y))
theorem e16417 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K (b y z) u))*(K x (s (z*(b y (1:X))) u))) = (K x (b u (z*(b y (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (z*(b y (1:X))) u)))) (e13533 x z y u))) (e13762 x (z*(b y (1:X))) u))
theorem e16418 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K (y*z) u))*(K x (s (z*(b y (1:X))) u))) = (K x (b u (z*(b y (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (z*(b y (1:X))) u)))) (e16413 x y z u))) (e16417 x y z u))
theorem e16419 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (z*u)))*(K x (s (u*(b z (1:X))) y))) = (K x (b y (u*(b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (u*(b z (1:X))) y)))) (e3184 x (z*u) y))) (e16418 x z u y))
theorem e16420 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (z*u)))*(K x (s (s u z) y))) = (K x (b y (u*(b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (z*u)))*j)) (e14833 x u z y))) (e16419 x y z u))
theorem e16421 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(b u (1:X))))) = (K x (b y (s z u))) :=
  (Eq.symm (e12526 (K x (b y (s z u))) ((K x (K y (u*z)))*(K x (s (s z u) y))) (K x (b y (z*(b u (1:X))))) (Eq.symm (e16416 x y u z)) (e16420 x y u z)))
theorem e16422 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(s (1:X) u)))) = (K x (b y (s z u))) :=
  (e12526 (K x (b y (z*(s (1:X) u)))) (K x (b y (z*(b u (1:X))))) (K x (b y (s z u))) (e16257 x y z u) (e16421 x y z u))
theorem e16423 [Identities X] (x y z : X) : ((x*y)*(s (K y x) z)) = ((y*x)*(s (1:X) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e12200 y x z))) (e4058 x y (s (1:X) z)))
theorem e16424 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (y*z) y u)) = (K x ((y*u)*(b u z))) :=
  (e12526 (K x (L (y*z) y u)) (K x (s (y*u) ((b z (1:X))*u))) (K x ((y*u)*(b u z))) (e13692 x y z u) (e15335 x (y*u) z u))
theorem e16425 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((T y z)*u) y w)) = (K x (((T y z)*w)*(b w u))) :=
  (e12526 (K x (L ((T y z)*u) y w)) (K x (L ((T y z)*u) (T y z) w)) (K x (((T y z)*w)*(b w u))) (Eq.symm (e14604 x ((T y z)*u) y z w)) (e16424 x (T y z) u w))
theorem e16426 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (s y z))) = (K z x) :=
  (Eq.symm (e12526 (K z x) (K (b (s y z) y) x) (K x (b y (s y z))) (Eq.symm (e729 y z x)) (e12525 (s y z) y x)))
theorem e16427 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b u (s u w)))) = ((K x y)*(a y z (K w x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a y z j))) (e16426 x u w))) (e15505 x y z (b u (s u w)))))
theorem e16428 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(a y z (K u x))) = (K x (L y u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e15583 y u x z))) (e15505 x y u z))
theorem e16429 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b u (s u w)))) = (K x (L y w z)) :=
  (e12526 (K x (L y z (b u (s u w)))) ((K x y)*(a y z (K w x))) (K x (L y w z)) (e16427 x y z u w) (e16428 x y z w))
theorem e16430 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y z (b u (1:X)))) = (K x (L y u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z (b u j)))) (e299 u))) (e16429 x y z u u))
theorem e16431 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((T y z)*u) w y)) = (K x (((T y z)*(b w (1:X)))*(b (b w (1:X)) u))) :=
  (Eq.symm (e12526 (K x (((T y z)*(b w (1:X)))*(b (b w (1:X)) u))) (K x (L ((T y z)*u) y (b w (1:X)))) (K x (L ((T y z)*u) w y)) (Eq.symm (e16425 x y z u (b w (1:X)))) (e16430 x ((T y z)*u) y w)))
theorem e16432 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((T y z)*u) w y)) = (K x (((T y z)*(b w (1:X)))*((b (1:X) w)*u))) :=
  (Eq.symm (e12439 (K x (((T y z)*(b w (1:X)))*((b (1:X) w)*u))) (K x (((T y z)*(b w (1:X)))*(b (b w (1:X)) u))) (K x (L ((T y z)*u) w y)) (Eq.symm (e15496 x ((T y z)*(b w (1:X))) w (1:X) u)) (e16431 x y z u w)))
theorem e16433 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((T y z)*u) w y)) = (K x (((T y z)*(b w (1:X)))*(w*u))) :=
  (Eq.trans (e16432 x y z u w) (congrArg (fun j : X => (K x (((T y z)*(b w (1:X)))*(j*u)))) (e10 w)))
theorem e16434 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((T y z)*u) w y)) = (K x ((s (T y z) w)*(w*u))) :=
  (Eq.symm (e12439 (K x ((s (T y z) w)*(w*u))) (K x (((T y z)*(b w (1:X)))*(w*u))) (K x (L ((T y z)*u) w y)) (Eq.symm (e14827 x (T y z) w (w*u))) (e16433 x y z u w)))
theorem e16435 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L ((T y z)*u) z y)) = (K x ((b z y)*(z*u))) :=
  (Eq.symm (e12439 (K x ((b z y)*(z*u))) (K x ((s (T y z) z)*(z*u))) (K x (L ((T y z)*u) z y)) (Eq.symm (e13792 x y z (z*u))) (e16434 x y z u z)))
theorem e16436 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (y*z) y)*((y*z)*u))) = (K x (L ((T y z)*u) (y*z) y)) :=
  (Eq.symm (Eq.trans (e16434 x y z u (y*z)) (congrArg (fun j : X => (K x (j*((y*z)*u)))) (e13059 y z))))
theorem e16437 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (y*z) y)*((y*z)*u))) = (K x (L ((T y z)*u) z y)) :=
  (Eq.symm (e12439 (K x (L ((T y z)*u) z y)) (K x (L ((T y z)*u) (y*z) y)) (K x ((b (y*z) y)*((y*z)*u))) (Eq.symm (e15272 x ((T y z)*u) y z)) (e16436 x y z u)))
theorem e16438 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (y*z) y)*((y*z)*u))) = (K x ((b z y)*(z*u))) :=
  (Eq.symm (e12439 (K x ((b z y)*(z*u))) (K x (L ((T y z)*u) z y)) (K x ((b (y*z) y)*((y*z)*u))) (Eq.symm (e16435 x y z u)) (e16437 x y z u)))
theorem e16439 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((z*y)*u))) = (K x ((b y z)*(y*u))) :=
  (e12526 (K x (b y ((z*y)*u))) (K x ((b (z*y) z)*((z*y)*u))) (K x ((b y z)*(y*u))) (Eq.symm (e15216 x z y ((z*y)*u))) (e16438 x z y u))
theorem e16440 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y z)*(y*(s (K y z) u)))) = (K x (b y ((y*z)*(s (1:X) u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e16423 z y u))) (e16439 x y z (s (K y z) u))))
theorem e16441 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y z)*(y*(s (K y z) u)))) = (K x (b y (s (y*z) u))) :=
  (Eq.symm (e12439 (K x (b y (s (y*z) u))) (K x (b y ((y*z)*(s (1:X) u)))) (K x ((b y z)*(y*(s (K y z) u)))) (Eq.symm (e16422 x y (y*z) u)) (e16440 x y z u)))
theorem e16442 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y z)*(y*(s (K y z) u)))) = (K x ((s z (y*u))*y)) :=
  (Eq.symm (e12439 (K x ((s z (y*u))*y)) (K x (b y (s (y*z) u))) (K x ((b y z)*(y*(s (K y z) u)))) (Eq.symm (e16256 x y z u)) (e16441 x y z u)))
theorem e16443 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y z)*(y*(b u (K y z))))) = (K x ((s z (y*u))*y)) :=
  (e16229 x (b y z) y y z u (K x ((s z (y*u))*y)) (e16442 x y z u))
theorem e16444 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y z)*(s (T y z) u))) = (K x ((s z (y*u))*y)) :=
  (e16228 x (b y z) y u z (K x ((s z (y*u))*y)) (e16443 x y z u))
theorem e16445 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((s y (z*u))*z)) = (K x ((s y z)*(s z u))) :=
  (Eq.symm (e12526 (K x ((s y z)*(s z u))) (K x ((b z y)*(s (T z y) u))) (K x ((s y (z*u))*z)) (Eq.symm (e16134 x z y u)) (e16444 x z y u)))
theorem e16446 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((R (y*(K z y)) z u)*z)) = (K x ((s ((z*y)*u) z)*(s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*z))) (Eq.symm (e8404 y z u)))) (e16445 x ((z*y)*u) z u))
theorem e16447 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((s ((y*z)*u) y)*(s y u))) = (K x (y*(R z y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e16130 z y y u))) (e16446 x z y u)))
theorem e16448 [Identities X] (x y z u w : X) : (K x (R y z (T u w))) = (K x (L y z u)) :=
  (e12526 (K x (R y z (T u w))) (K x (L y z (T u w))) (K x (L y z u)) (e10250 x y z (T u w)) (e14481 x y z u w))
theorem e16449 [Identities X] [FlexibleAll X] (x y z : X) : (s x (y*(K x z))) = ((K z x)*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z x)*j)) (e13506 x z y))) (e12542 z x (y*(K x z)))))
theorem e16450 [Identities X] [FlexibleAll X] (x y z : X) : (s x (y*(K (x*(K z x)) z))) = (s (x*(K z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (y*(K (x*(K z x)) z)))) (e2592 x z))) (e13506 (x*(K z x)) z y))
theorem e16451 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(K y x)) z) = (s x (z*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (z*j))) (e5192 x y))) (e16450 x z y)))
theorem e16452 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(K y x)) z) = ((K y x)*(s x z)) :=
  (Eq.symm (e12439 ((K y x)*(s x z)) (s x (z*(K x y))) (s (x*(K y x)) z) (Eq.symm (e16449 x z y)) (e16451 x y z)))
theorem e16453 [Identities X] [FlexibleAll X] (x y z : X) : (s (s x (s x y)) z) = ((K (b y x) y)*(s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (Eq.symm (e2236 x y)))) (e16452 y (b y x) z))
theorem e16454 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s y (s y z)) u)) = (K x ((K y z)*(s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e16453 y z u)))) (e10513 x z y (s z u)))
theorem e16455 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(s z y)) u)) = (K x ((K y z)*(s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (e13231 y z))) (e16454 x y z u))
theorem e16456 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (s y x))*(s (b x y) z)) = (s (s y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s y x))*(s j z))) (e43 y x))) (e12542 x (s y x) z))
theorem e16457 [Identities X] (x y z u w : X) : (K x ((K y (T z u))*w)) = (K x ((K y z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4562 u z y w))) (e10951 x u z y ((K y z)*w)))
theorem e16458 [Identities X] (x y z u w : X) : (K x ((K y (s z u))*w)) = (K x ((K y (b u z))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K y j)*w))) (e43 z u))) (e16457 x y (s z u) u w)))
theorem e16459 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((K y (b y z))*(s (b y z) u))) = (K x (s (s z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e16456 y z u))) (e16458 x y z y (s (b y z) u))))
theorem e16460 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(s (b y z) y)) u)) = (K x (s (s z y) u)) :=
  (e12526 (K x (s (y*(s (b y z) y)) u)) (K x ((K y (b y z))*(s (b y z) u))) (K x (s (s z y) u)) (e16455 x y (b y z) u) (e16459 x y z u))
theorem e16461 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T (b y z) y) u)) = (K x (s (s z y) u)) :=
  (Eq.symm (e12526 (K x (s (s z y) u)) (K x (s (y*(s (b y z) y)) u)) (K x (s (T (b y z) y) u)) (Eq.symm (e16460 x y z u)) (e13785 x y (b y z) u)))
theorem e16462 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (b y (T z y)) u)) = (K x (s (s z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (e12747 y z))) (e16461 x y z u))
theorem e16463 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((b y (1:X))*z) (u*(b y (1:X))))) = (K x (s (b y z) (s u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j (u*(b y (1:X)))))) (e12530 y z))) (e15287 x (b y z) y u))
theorem e16464 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (y*z) ((K u z)*w))) = (K x (b (y*(T z u)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e2442 y z u))) (e15890 x (y*z) z u w)))
theorem e16465 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (y*(T z u)) ((T z u)*w))) = (K x (b (y*z) (z*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*z) j))) (e5440 u z w))) (e16464 x y z u ((T z u)*w))))
theorem e16466 [Identities X] (x y z u w : X) : (K ((T x y)*z) (K u w)) = (K (x*z) (K u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (K u w))) (e2577 x y z))) (e13475 x y (x*z) u w))
theorem e16467 [Identities X] (x y z u w : X) : (K x (K y (z*(T u w)))) = (K x (K y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e6407 z u w))) (e11540 x y (b (s z (z*u)) (1:X)) w (z*u)))
theorem e16468 [Identities X] (x y z u w : X) : ((K x (K y (z*u)))*(K y (b (z*(T u w)) x))) = (K y (s x (z*(T u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (b (z*(T u w)) x)))) (e16467 x y z u w))) (e13604 x y (z*(T u w))))
theorem e16469 [Identities X] (x y z u w v5 v6 : X) : ((K (x*y) (K z (u*w)))*(K z (b (u*(T w v5)) ((T x v6)*y)))) = (K z (s ((T x v6)*y) (u*(T w v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (b (u*(T w v5)) ((T x v6)*y))))) (e16466 x v6 y z (u*w)))) (e16468 ((T x v6)*y) z u w v5))
theorem e16470 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s ((T y z)*u) (w*(T y z)))) = ((K (y*u) (K x (w*y)))*(K x (b (w*y) (y*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (y*u) (K x (w*y)))*j)) (e16465 x w y z u))) (e16469 y u x w y z z)))
theorem e16471 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s ((T y z)*u) (w*(T y z)))) = (K x (s (y*u) (w*y))) :=
  (Eq.symm (e12439 (K x (s (y*u) (w*y))) ((K (y*u) (K x (w*y)))*(K x (b (w*y) (y*u)))) (K x (s ((T y z)*u) (w*(T y z)))) (Eq.symm (e13604 (y*u) x (w*y))) (e16470 x y z u w)))
theorem e16472 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x ((a y z y)*u)) = ((a w v5 w)*(b x u)) :=
  (e874 (a y z y) x u x ((a w v5 w)*(b x u)) (e12648 y z x (b x u) w v5))
theorem e16473 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (b (a x y x) z) u) = (b z ((a w v5 w)*u)) :=
  (Eq.symm (e12526 (b z ((a w v5 w)*u)) (b ((a x y x)*(b (a x y x) z)) ((a w v5 w)*u)) (b (b (a x y x) z) u) (Eq.symm (e13058 (a x y x) z ((a w v5 w)*u))) (e15849 x y (b (a x y x) z) w v5 u)))
theorem e16474 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (b (a x y x) z) u) = ((a w v5 w)*(b z u)) :=
  (Eq.symm (e12439 ((a w v5 w)*(b z u)) (b z ((a (1:X) (1:X) (1:X))*u)) (b (b (a x y x) z) u) (Eq.symm (e16472 z (1:X) (1:X) u w v5)) (e16473 x y z u (1:X) (1:X))))
theorem e16475 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a x y x) z) = (s u ((a w v5 w)*(b z u))) :=
  (Eq.symm (e12495 (b (a x y x) z) u ((a w v5 w)*(b z u)) (e16474 x y z u w v5)))
theorem e16476 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a x y x) (s z u)) = (s z ((a w v5 w)*u)) :=
  (Eq.trans (e16475 x y (s z u) z w v5) (congrArg (fun j : X => (s z ((a w v5 w)*j))) (e97 z u)))
theorem e16477 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (x*y))*((a z u z)*w)) = ((K x y)*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e13426 x y (1:X) (1:X)))) (e12669 (K x (x*y)) (1:X) (1:X) w z u)))
theorem e16478 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K (x*y) x)*((K x y)*z)) = ((a u w u)*z) :=
  (e2616 x (x*y) ((a u w u)*z) ((K x y)*z) (e16477 x y u w z))
theorem e16479 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (s y ((a z u z)*w))) = (K x (y*(b ((K v5 v6)*w) (K v5 (v5*v6))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e16478 v5 v6 w z u))) (e13371 x y (v5*v6) v5 ((K v5 v6)*w)))
theorem e16480 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (b (a y z y) (s u w))) = (K x (u*(b ((K v5 v6)*w) (K v5 (v5*v6))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e16476 y z u w (1:X) (1:X))))) (e16479 x u (1:X) (1:X) w v5 v6))
theorem e16481 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (a y z y) u)) = w → (K x u) = w :=
  fun h1 => (e16261 x u (1:X) w (Eq.trans (congrArg (fun j : X => (K x j)) (e13707 u (1:X) y z)) h1))
theorem e16482 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b ((K z u)*w) (K z (z*u))))) = v5 → (K x (s y w)) = v5 :=
  fun h1 => (e16481 x (1:X) (1:X) (s y w) v5 (Eq.trans (e16480 x (1:X) (1:X) y w z u) h1))
theorem e16483 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b ((K z u)*w) v5))) = (K x (y*((K u z)*(b w v5)))) :=
  (e12526 (K x (y*(b ((K z u)*w) v5))) (K x (y*(b w ((K u z)*v5)))) (K x (y*((K u z)*(b w v5)))) (e14594 x y z u w v5) (e13836 x y w u z v5))
theorem e16484 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((K z u)*(b w (K u (u*z)))))) = (K x (s y w)) :=
  (Eq.symm (e16482 x y u z w (K x (y*((K z u)*(b w (K u (u*z)))))) (e16483 x y u z w (K u (u*z)))))
theorem e16485 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((K z u)*(b w (K u (u*z)))))) = v5 → (K x (s y w)) = v5 :=
  fun h1 => (e16482 x y u z w v5 (Eq.trans (e16483 x y u z w (K u (u*z))) h1))
theorem e16486 [Identities X] (x y z : X) : (T x ((b y z)*y)) = (T x (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j y))) (e3 y z))) (e8978 x y (b y z))))
theorem e16487 [Identities X] (x y z : X) : ((K x y)*((b (T x y) z)*x)) = ((b x z)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e2705 x y z))) (e2890 x y (b (T x y) z))))
theorem e16488 [Identities X] (x y z u : X) : (T x ((K y z)*(u*y))) = (T x (u*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13854 u y z))) (e11788 x (u*(T y z)) z y))
theorem e16489 [Identities X] (x y z u : X) : (T x ((b (T y z) u)*(T y z))) = (T x ((b y u)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e16487 y z u))) (e16488 x y z (b (T y z) u))))
theorem e16490 [Identities X] (x y z u : X) : (T x ((b (T y z) u)*(T y z))) = (T x (T u y)) :=
  (Eq.symm (e12439 (T x (T u y)) (T x ((b y u)*y)) (T x ((b (T y z) u)*(T y z))) (Eq.symm (e16486 x y u)) (e16489 x y z u)))
theorem e16491 [Identities X] (x y z u : X) : (T x (T ((K y z)*u) y)) = (T x ((b y u)*(T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*(T y z)))) (e8780 y z u))) (e16490 x y z ((K y z)*u))))
theorem e16492 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b (L y z y) u)*w)) = (K x ((b y u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*w))) (Eq.symm (e15339 y z u (1:X) (1:X))))) (e13791 x (b y u) (1:X) (1:X) w))
theorem e16493 [Identities X] (x y z u : X) : ((K x y)*((K y z)*(b y u))) = ((K y z)*(b (T y x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y z)*j)) (e2842 x y u))) (e6148 y z x (b y u))))
theorem e16494 [Identities X] (x y z : X) : (K x (y*(K z y))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j z))) (e2592 y z))) (e3181 x (y*(K z y)) z)))
theorem e16495 [Identities X] (x y z : X) : ((K x (y*(K (b y x) y)))*(b (y*(K (b y x) y)) z)) = (b (L y (b y x) y) z) :=
  (Eq.trans (e2842 x (y*(K (b y x) y)) z) (congrArg (fun j : X => (b j z)) (e4115 y x)))
theorem e16496 [Identities X] (x y z : X) : ((K x (T y (b y x)))*(b (y*(K (b y x) y)) z)) = (b (L y (b y x) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (y*(K (b y x) y)) z))) (e16494 x y (b y x)))) (e16495 x y z))
theorem e16497 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (T y x))*(b (y*(K (b y x) y)) z)) = (b (L y (b y x) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(b (y*(K (b y x) y)) z))) (e12459 y x))) (e16496 x y z))
theorem e16498 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b (y*(K (b y x) y)) z)) = (b (L y (b y x) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (y*(K (b y x) y)) z))) (e2801 x y))) (e16497 x y z))
theorem e16499 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((K y (b y x))*(b y z))) = (b (L y (b y x) y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e7034 y (b y x) z))) (e16498 x y z))
theorem e16500 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b x y))*(b (T x y) z)) = (b (L x (b x y) x) z) :=
  (e12526 ((K x (b x y))*(b (T x y) z)) ((K y x)*((K x (b x y))*(b x z))) (b (L x (b x y) x) z) (Eq.symm (e16493 y x (b x y) z)) (e16499 y x z))
theorem e16501 [Identities X] (x y z : X) : (T ((K (b (b x y) y) (b x y))*z) (b (b x y) y)) = (b x (z*(b (b x y) y))) :=
  (Eq.trans (e7490 (b x y) y z) (congrArg (fun j : X => (b j (z*(b (b x y) y)))) (e165 y x)))
theorem e16502 [Identities X] (x y z : X) : (T ((K x (b x y))*z) (b (b x y) y)) = (b x (z*(b (b x y) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*z) (b (b x y) y))) (e3902 x y))) (e16501 x y z))
theorem e16503 [Identities X] (x y z : X) : (T ((K x (b x y))*z) (T x y)) = (b x (z*(b (b x y) y))) :=
  (e12526 (T ((K x (b x y))*z) (T x y)) (T ((K x (b x y))*z) (b (b x y) y)) (b x (z*(b (b x y) y))) (Eq.symm (e6783 ((K x (b x y))*z) x y)) (e16502 x y z))
theorem e16504 [Identities X] (x y z u : X) : (K x ((b (T y z) ((K y (b y z))*u))*(T y z))) = (K x (b y (u*(b (b y z) z)))) :=
  (Eq.trans (e10850 x (T y z) ((K y (b y z))*u)) (congrArg (fun j : X => (K x j)) (e16503 y z u)))
theorem e16505 [Identities X] (x y z u : X) : (K x (((K y (b y z))*(b (T y z) u))*(T y z))) = (K x (b y (u*(b (b y z) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(T y z)))) (e10983 y z (b y z) u))) (e16504 x y z u))
theorem e16506 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (L y (b y z) y) u)*(T y z))) = (K x (b y (u*(b (b y z) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(T y z)))) (e16500 y z u))) (e16505 x y z u))
theorem e16507 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(b (b y u) u)))) = (K x ((b y z)*(T y u))) :=
  (Eq.symm (e12526 (K x ((b y z)*(T y u))) (K x ((b (L y (b y u) y) z)*(T y u))) (K x (b y (z*(b (b y u) u)))) (Eq.symm (e16492 x y (b y u) z (T y u))) (e16506 x y u z)))
theorem e16508 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(b (b y u) u)))) = (K x (T (z*(K y u)) y)) :=
  (Eq.trans (e16507 x y z u) (congrArg (fun j : X => (K x j)) (Eq.symm (e15662 z y u))))
theorem e16509 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(K z u)) z)) = (K x ((b z y)*(T z u))) :=
  (Eq.symm (e12526 (K x ((b z y)*(T z u))) (K x (b z (y*(b (b z u) u)))) (K x (T (y*(K z u)) z)) (Eq.symm (e16507 x z y u)) (e16508 x z y u)))
theorem e16510 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*z)*(u*(K z (T (w*(K v5 v6)) v5))))) = (K x ((y*(T z ((b v5 w)*(T v5 v6))))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*z)*(u*j)))) (Eq.symm (e16509 z w v5 v6)))) (e14177 x y z u ((b v5 w)*(T v5 v6))))
theorem e16511 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*(T z ((b u w)*(T u v5))))*v6)) = (K x ((y*z)*((K z (w*(K u v5)))*v6))) :=
  (Eq.symm (e16178 x (y*z) v6 z (w*(K u v5)) u (K x ((y*(T z ((b u w)*(T u v5))))*v6)) (e16510 x y z v6 w u v5)))
theorem e16512 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(K u w)))) = v5 → (K x (y*((K u w)*z))) = v5 :=
  fun h1 => (e13826 x (y*((K u w)*z)) z u w v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e3019 y (K u w) z)) h1))
theorem e16513 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*z)*(K u w))) = v5 → (K x (y*((K u w)*z))) = v5 :=
  fun h1 => (e16512 x y z u w v5 (Eq.trans (Eq.symm (e13844 x y z u w)) h1))
theorem e16514 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(z*((K u w)*(K y x)))) = (T (z*(K u w)) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e14104 z u w y x))) (e3615 x y (z*(K u w))))
theorem e16515 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (((K x y)*(z*(K u w)))*(K v5 v6)) = (((K x y)*z)*((K u w)*(K v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K v5 v6))) (e14352 x y z u w))) (e14104 ((K x y)*z) u w v5 v6))
theorem e16516 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (((K x y)*z)*((K u w)*(K v5 v6))) = ((K x y)*((z*(K u w))*(K v5 v6))) :=
  (Eq.symm (e12526 ((K x y)*((z*(K u w))*(K v5 v6))) (((K x y)*(z*(K u w)))*(K v5 v6)) (((K x y)*z)*((K u w)*(K v5 v6))) (Eq.symm (e14352 x y (z*(K u w)) v5 v6)) (e16515 x y z u w v5 v6)))
theorem e16517 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (((K x y)*z)*((K u w)*(K v5 v6))) = ((K x y)*(z*((K u w)*(K v5 v6)))) :=
  (Eq.trans (e16516 x y z u w v5 v6) (congrArg (fun j : X => ((K x y)*j)) (e14104 z u w v5 v6)))
theorem e16518 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(u*w))) = v5 → (K x (u*(w*(K y z)))) = v5 :=
  fun h1 => (e14210 x u y z w v5 (Eq.trans (Eq.symm (e14244 x y z u w)) h1))
theorem e16519 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(K z u))*w)) = v5 → (K x (y*(w*(K z u)))) = v5 :=
  fun h1 => (e16518 x z u y w v5 (Eq.trans (Eq.symm (e14175 x y z u w)) h1))
theorem e16520 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*z)*(K u w))) = v5 → (K x (y*(z*(K u w)))) = v5 :=
  fun h1 => (e16518 x u w y z v5 (Eq.trans (e13446 x u w (y*z)) h1))
theorem e16521 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((((K y z)*u)*w)*v5)) = (K x (((u*(K y z))*w)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*v5))) (e12831 (K y z) u w))) (e15673 x y z u ((u*(K y z))*w) v5))
theorem e16522 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (((y*(K z u))*w)*v5)) = (K x ((y*w)*(v5*(K z u)))) :=
  (e12526 (K x (((y*(K z u))*w)*v5)) (K x ((((K z u)*y)*w)*v5)) (K x ((y*w)*(v5*(K z u)))) (Eq.symm (e16521 x z u y w v5)) (e16181 x z u y w v5))
theorem e16523 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*(K z u))*(w*(K v5 v6)))) = (K x ((y*w)*((K v5 v6)*(K z u)))) :=
  (e16520 x (y*(K z u)) w v5 v6 (K x ((y*w)*((K v5 v6)*(K z u)))) (e16522 x y z u w (K v5 v6)))
theorem e16524 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*z)*((K u w)*(K v5 v6)))) = (K x (y*((z*(K u w))*(K v5 v6)))) :=
  (Eq.symm (e16519 x y v5 v6 (z*(K u w)) (K x ((y*z)*((K u w)*(K v5 v6)))) (e16523 x y v5 v6 z u w)))
theorem e16525 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*z)*((K u w)*(K v5 v6)))) = (K x (y*(z*((K u w)*(K v5 v6))))) :=
  (Eq.trans (e16524 x y z u w v5 v6) (congrArg (fun j : X => (K x (y*j))) (e14104 z u w v5 v6)))
theorem e16526 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x (y*(K z u)))*(K w v5)) = ((K w v5)*(K x ((K z u)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K w v5))) (e13446 x z u y))) (e11088 x ((K z u)*y) w v5))
theorem e16527 [Identities X] (x y z : X) : (s x (x*(K y z))) = (K z (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2933 y x z))) (e2831 x (T y x) z))
theorem e16528 [Identities X] (x y z u : X) : (T (x*(K y z)) (T u x)) = (T (x*(K y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T u x))) (e14427 x y z u))) (e13917 (x*(K y z)) x u))
theorem e16529 [Identities X] (x y z : X) : (T (K (T x y) z) y) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (Eq.symm (e2562 x y z)))) (e2594 x z y))
theorem e16530 [Identities X] (x y z : X) : (s x (T y (T z x))) = ((K z y)*(s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s x y))) (e16529 z x y))) (e9726 (T z x) y x)))
theorem e16531 [Identities X] (x y z u : X) : ((K x (y*(K z u)))*(s y (y*(K z u)))) = (s y (T (y*(K z u)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (e16528 y z u x))) (e16530 y (y*(K z u)) x)))
theorem e16532 [Identities X] (x y z u : X) : ((K x (y*(K z u)))*(K u (T z y))) = (s y (T (y*(K z u)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (y*(K z u)))*j)) (e16527 y z u))) (e16531 x y z u))
theorem e16533 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (T y z))*(K u ((K y x)*z))) = (s z (T (z*(K y x)) u)) :=
  (e12526 ((K x (T y z))*(K u ((K y x)*z))) ((K u (z*(K y x)))*(K x (T y z))) (s z (T (z*(K y x)) u)) (Eq.symm (e16526 u z y x x (T y z))) (e16532 u z y x))
theorem e16534 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (T z u) (K w (z*u))))) = (K x (s y (b u (T (z*u) w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e15004 z u w))) (e13373 x y (T z u) (z*u) w)))
theorem e16535 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b (K z (T u w)) (K v5 ((K z u)*w))))) = (K x (s y (b w (T ((K z u)*w) v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b j (K v5 ((K z u)*w)))))) (Eq.symm (e2558 z u w)))) (e16534 x y (K z u) w v5))
theorem e16536 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((K z (T u w))*(K v5 ((K u z)*w))))) = (K x (s y (b w (T ((K u z)*w) v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e8220 u z w (K v5 ((K u z)*w))))) (e16535 x y u z w v5))
theorem e16537 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (b z (T ((K u w)*z) v5)))) = (K x (y*(s z (T (z*(K u w)) v5)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e16533 w u z v5))) (e16536 x y w u z v5)))
theorem e16538 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b (K z (T (T u (w*v5)) w)) (K v5 ((K z (T u (w*v5)))*w))))) = (K x (s y (b w ((T w v5)*(K z u))))) :=
  (Eq.trans (e16535 x y z (T u (w*v5)) w v5) (congrArg (fun j : X => (K x (s y (b w j)))) (e13888 z u w v5)))
theorem e16539 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b (K z (T (T u w) (w*v5))) (K v5 ((K z (T u (w*v5)))*w))))) = (K x (s y (b w ((T w v5)*(K z u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b (K z j) (K v5 ((K z (T u (w*v5)))*w)))))) (e63 u (w*v5) w))) (e16538 x y z u w v5))
theorem e16540 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b (K z (T (T u w) (w*v5))) (K v5 ((K z u)*w))))) = (K x (s y (b w ((T w v5)*(K z u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b (K z (T (T u w) (w*v5))) j)))) (e16457 v5 z u (w*v5) w))) (e16539 x y z u w v5))
theorem e16541 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((K (T z u) (T w (u*v5)))*(K v5 ((K w z)*u))))) = (K x (s y (b u ((T u v5)*(K w z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e8220 w (T z u) (u*v5) (K v5 ((K w z)*u))))) (e16540 x y w z u v5))
theorem e16542 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((K z (T (T u w) (w*v5)))*(K v5 ((K u z)*w))))) = (K x (s y (b w ((T w v5)*(K u z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*(K v5 ((K u z)*w)))))) (e11805 z w u (w*v5)))) (e16541 x y z w u v5))
theorem e16543 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((K z (T u w))*(K v5 ((K u z)*w))))) = (K x (s y (b w ((T w v5)*(K u z))))) :=
  (e16177 x y z (T u w) (w*v5) (K v5 ((K u z)*w)) (K x (s y (b w ((T w v5)*(K u z))))) (e16542 x y z u w v5))
theorem e16544 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (b z ((T z u)*(K w v5))))) = (K x (y*(s z (T (z*(K w v5)) u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e16533 v5 w z u))) (e16543 x y v5 w z u)))
theorem e16545 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(s z (T (z*(K u w)) v5)))) = (K x (s y ((K z v5)*(K u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e2704 z v5 (K u w)))) (e16544 x y z v5 u w)))
theorem e16546 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(s z (T (z*(K u w)) v5)))) = (K x (y*(b (K z v5) (K w u)))) :=
  (Eq.symm (e12439 (K x (y*(b (K z v5) (K w u)))) (K x (s y ((K z v5)*(K u w)))) (K x (y*(s z (T (z*(K u w)) v5)))) (Eq.symm (e13373 x y (K z v5) u w)) (e16545 x y z u w v5)))
theorem e16547 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(s z (T (z*(K u w)) v5)))) = (K x (y*((K v5 z)*(K w u)))) :=
  (Eq.trans (e16546 x y z u w v5) (congrArg (fun j : X => (K x (y*j))) (e2524 z v5 (K w u))))
theorem e16548 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (b z (T ((K u w)*z) v5)))) = (K x (y*((K v5 z)*(K w u)))) :=
  (e12526 (K x (s y (b z (T ((K u w)*z) v5)))) (K x (y*(s z (T (z*(K u w)) v5)))) (K x (y*((K v5 z)*(K w u)))) (e16537 x y z u w v5) (e16547 x y z u w v5))
theorem e16549 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((K x y)*(K ((K x y)*z) u)) z) = (b z (T ((K x y)*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((K x y)*j) z)) (Eq.symm (e13853 x y z u)))) (e13990 (K x y) z u))
theorem e16550 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(K (x*y) z)) (T y x)) = (b (T y x) (T (x*(T y x)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (T y x))) (e10684 y x z))) (e13990 x (T y x) z))
theorem e16551 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x y) (T (y*(T x y)) z)) = (T (y*(K (y*x) z)) x) :=
  (e12526 (b (T x y) (T (y*(T x y)) z)) (T (y*(K (y*x) z)) (T x y)) (T (y*(K (y*x) z)) x) (Eq.symm (e16550 y x z)) (e16528 y (y*x) z x))
theorem e16552 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(K (x*y) z)) y) = (b (T y x) (T (y*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T y x) (T j z))) (e23 x y))) (e16551 y x z)))
theorem e16553 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (T ((K z u)*(K ((K z u)*w) v5)) w))) = (K x (s y (b w (T (w*(K z u)) v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (Eq.symm (e16552 (K z u) w v5)))) (e14737 x y w z u (T (w*(K z u)) v5)))
theorem e16554 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (b z (T ((K u w)*z) v5)))) = (K x (s y (b z (T (z*(K u w)) v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e16549 u w z v5))) (e16553 x y u w z v5))
theorem e16555 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (b z (T (z*(K u w)) v5)))) = (K x (y*((K v5 z)*(K w u)))) :=
  (Eq.symm (e12526 (K x (y*((K v5 z)*(K w u)))) (K x (s y (b z (T ((K u w)*z) v5)))) (K x (s y (b z (T (z*(K u w)) v5)))) (Eq.symm (e16548 x y z u w v5)) (e16554 x y z u w v5)))
theorem e16556 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (T (x*y) z)) y) = (K z (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e12537 x y z)))) (e2475 y (x*y) z))
theorem e16557 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(b z (K u (K w v5))))) = v6 → (K x (s y z)) = v6 :=
  fun h1 => (e13826 x (s y z) u w v5 v6 (Eq.trans (e14194 x y z u (K w v5)) h1))
theorem e16558 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*((K z u)*w))*v5)) = (K x ((y*(w*(K z u)))*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*j)*v5))) (e12464 (K z u) w))) (e14178 x y ((K z u)*w) z u v5)))
theorem e16559 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 : X) : (K x ((y*(z*(K u w)))*(b v5 (K v6 (K v7 v8))))) = (K x (s (y*((K u w)*z)) v5)) :=
  (e12526 (K x ((y*(z*(K u w)))*(b v5 (K v6 (K v7 v8))))) (K x ((y*((K u w)*z))*(b v5 (K v6 (K v7 v8))))) (K x (s (y*((K u w)*z)) v5)) (Eq.symm (e16558 x y u w z (b v5 (K v6 (K v7 v8))))) (e15385 x (y*((K u w)*z)) v5 v6 v7 v8))
theorem e16560 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s (y*((K z u)*w)) v5)) = (K x (s (y*(w*(K z u))) v5)) :=
  (Eq.symm (e16557 x (y*(w*(K z u))) v5 (1:X) (1:X) (1:X) (K x (s (y*((K z u)*w)) v5)) (e16559 x y w z u v5 (1:X) (1:X) (1:X))))
theorem e16561 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s (y*((K z u)*w)) v5)) = (K x ((y*w)*(b v5 (K z u)))) :=
  (e12526 (K x (s (y*((K z u)*w)) v5)) (K x (s (y*(w*(K z u))) v5)) (K x ((y*w)*(b v5 (K z u)))) (e16560 x y z u w v5) (e13610 x y w z u v5))
theorem e16562 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (s (y*((K z u)*w)) (b v5 (T (v5*(K z u)) v6)))) = (K x ((y*w)*(K v6 (v5*(K z u))))) :=
  (Eq.trans (e16561 x y z u w (b v5 (T (v5*(K z u)) v6))) (congrArg (fun j : X => (K x ((y*w)*j))) (e16556 v5 (K z u) v6)))
theorem e16563 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*((K z u)*w))*((K v5 v6)*(K u z)))) = (K x ((y*w)*(K v5 (v6*(K z u))))) :=
  (e12526 (K x ((y*((K z u)*w))*((K v5 v6)*(K u z)))) (K x (s (y*((K z u)*w)) (b v6 (T (v6*(K z u)) v5)))) (K x ((y*w)*(K v5 (v6*(K z u))))) (Eq.symm (e16555 x (y*((K z u)*w)) v6 z u v5)) (e16562 x y z u w v6 v5))
theorem e16564 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(((K z u)*w)*((K v5 v6)*(K u z))))) = (K x ((y*w)*(K v5 (v6*(K z u))))) :=
  (e12526 (K x (y*(((K z u)*w)*((K v5 v6)*(K u z))))) (K x ((y*((K z u)*w))*((K v5 v6)*(K u z)))) (K x ((y*w)*(K v5 (v6*(K z u))))) (Eq.symm (e16525 x y ((K z u)*w) v5 v6 u z)) (e16563 x y z u w v5 v6))
theorem e16565 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*((K z u)*(w*((K v5 v6)*(K u z)))))) = (K x ((y*w)*(K v5 (v6*(K z u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e16517 z u w v5 v6 u z))) (e16564 x y z u w v5 v6))
theorem e16566 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*z)*(K u (w*(K v5 v6))))) = (K x (y*(T (z*(K u w)) (K v6 v5)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e16514 v5 v6 z u w))) (e16565 x y v5 v6 z u w)))
theorem e16567 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*z)*(K u (w*(K v5 v6))))) = (K x (y*(z*(K u w)))) :=
  (Eq.symm (e12439 (K x (y*(z*(K u w)))) (K x (y*(T (z*(K u w)) (K v6 v5)))) (K x ((y*z)*(K u (w*(K v5 v6))))) (Eq.symm (e11065 x y (z*(K u w)) v6 v5)) (e16566 x y z u w v5 v6)))
theorem e16568 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*((K z (u*(K w v5)))*v6))) = (K x (y*(v6*(K z u)))) :=
  (e16513 x y v6 z (u*(K w v5)) (K x (y*(v6*(K z u)))) (e16567 x y v6 z u w v5))
theorem e16569 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*(T z ((b u w)*(T u v5))))*v6)) = (K x ((y*z)*(v6*(K z w)))) :=
  (e12526 (K x ((y*(T z ((b u w)*(T u v5))))*v6)) (K x ((y*z)*((K z (w*(K u v5)))*v6))) (K x ((y*z)*(v6*(K z w)))) (e16511 x y z u w v5 v6) (e16568 x (y*z) z w u v5 v6))
theorem e16570 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*(T z ((b u w)*(T u v5))))*v6)) = (K x ((y*(T z w))*v6)) :=
  (Eq.symm (e12439 (K x ((y*(T z w))*v6)) (K x ((y*z)*(v6*(K z w)))) (K x ((y*(T z ((b u w)*(T u v5))))*v6)) (Eq.symm (e14177 x y z v6 w)) (e16569 x y z u w v5 v6)))
theorem e16571 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*(T z (T ((K u w)*v5) u)))*v6)) = (K x ((y*(T z v5))*v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*j)*v6))) (Eq.symm (e16491 z u w v5)))) (e16570 x y z u v5 w v6))
theorem e16572 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((y*(T z ((K u w)*v5)))*v6)) = (K x ((y*(T z v5))*v6)) :=
  (e12526 (K x ((y*(T z ((K u w)*v5)))*v6)) (K x ((y*(T z (T ((K u w)*v5) u)))*v6)) (K x ((y*(T z v5))*v6)) (Eq.symm (e14179 x y z ((K u w)*v5) u v6)) (e16571 x y z u w v5 v6))
theorem e16573 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(K z (b u (1:X))))) = (T x ((K u z)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*y))) (e12487 z u))) (e10866 x z (b u (1:X)) y)))
theorem e16574 [Identities X] (x y z : X) : ((R x (b y z) y)*z) = ((x*(s z y))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e6651 x z y))) (e751 x z y))
theorem e16575 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((y*(b y z))*(R (T u z) (b y z) y))) = (K x ((L u (b y z) y)*z)) :=
  (Eq.trans (e15186 x y (b y z) (T u z)) (congrArg (fun j : X => (K x j)) (e5963 y z u)))
theorem e16576 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(R (T z y) (b u y) u))) = (K x ((L z (b u y) u)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(R (T z y) (b u y) u)))) (e3 u y))) (e16575 x u y z))
theorem e16577 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((R y (b z u) z)*u)) = (K x ((L y (b z u) z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e56 u y (b z u) z))) (e16576 x u y z))
theorem e16578 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((L y (b z u) z)*u)) = (K x ((y*(s u z))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e16574 y z u))) (e16577 x y z u)))
theorem e16579 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((L x (b y z) y)*z) u) = (s w ((K u ((x*(s z y))*y))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e16578 u x y z))) (e2831 w u ((L x (b y z) y)*z))))
theorem e16580 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((L x (b y z) y)*z) u) = w → (K ((x*(s z y))*y) u) = w :=
  fun h1 => (e13732 (K ((x*(s z y))*y) u) u ((x*(s z y))*y) w (Eq.trans (Eq.symm (e16579 x y z u (K ((x*(s z y))*y) u))) h1))
theorem e16581 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (y*(L z u w)) z)) = (K x ((L z u w)*y)) :=
  (Eq.symm (e13445 x y (L z u w) (K x (T (y*(L z u w)) z)) (e15829 x (y*(L z u w)) z u w)))
theorem e16582 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*((b y z)*u)) u)) = (K x ((L u (b y z) y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j u))) (e217 z u y))) (e16581 x z u (b y z) y))
theorem e16583 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (T (x*((b x y)*z)) z) u) = (s w ((K u ((L z (b x y) x)*y))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e16582 u x y z))) (e2831 w u (T (x*((b x y)*z)) z))))
theorem e16584 [Identities X] [FlexibleAll X] (x y z u : X) : (K (T (x*((b x y)*z)) z) u) = (K ((L z (b x y) x)*y) u) :=
  (Eq.symm (e12439 (K ((L z (b x y) x)*y) u) (s (1:X) ((K u ((L z (b x y) x)*y))*(1:X))) (K (T (x*((b x y)*z)) z) u) (Eq.symm (e2831 (1:X) u ((L z (b x y) x)*y))) (e16583 x y z u (1:X))))
theorem e16585 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x (b y z) y)*z) u) = (K (y*((b y z)*x)) (T u x)) :=
  (Eq.symm (e13652 (y*((b y z)*x)) x u (K ((L x (b y z) y)*z) u) (e16584 y z x u)))
theorem e16586 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*((b x y)*z)) (T u z)) = (K ((z*(s y x))*x) u) :=
  (Eq.symm (e16580 z x y u (K (x*((b x y)*z)) (T u z)) (e16585 z x y u)))
theorem e16587 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*((b x (y*x))*z)) (T u z)) = (K ((z*y)*x) u) :=
  (Eq.trans (e16586 x (y*x) z u) (congrArg (fun j : X => (K ((z*j)*x) u)) (e15 y x)))
theorem e16588 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*((T y x)*z)) (T u z)) = (K ((z*y)*x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(j*z)) (T u z))) (Eq.symm (e13 y x)))) (e16587 x y z u))
theorem e16589 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x (T y z) z)*(y*z)) u) = (K (z*((b z (y*z))*x)) (T u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((L x j z)*(y*z)) u)) (Eq.symm (e13 y z)))) (e16585 x z (y*z) u))
theorem e16590 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x (T y z) z)*(y*z)) u) = (K (z*((T y z)*x)) (T u x)) :=
  (Eq.trans (e16589 x y z u) (congrArg (fun j : X => (K (z*(j*x)) (T u x))) (Eq.symm (e13 y z))))
theorem e16591 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x y z)*(y*z)) u) = (K (z*((T y z)*x)) (T u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*(y*z)) u)) (e6362 x y z))) (e16590 x y z u))
theorem e16592 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((L x y z)*(y*z)) u) = (K ((x*y)*z) u) :=
  (Eq.symm (e12439 (K ((x*y)*z) u) (K (z*((T y z)*x)) (T u x)) (K ((L x y z)*(y*z)) u) (Eq.symm (e16588 z y x u)) (e16591 x y z u)))
theorem e16593 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (T ((x*y)*(T z y)) x) u) = (s w ((K u (z*(y*x)))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e15196 u x y z))) (e2831 w u (T ((x*y)*(T z y)) x))))
theorem e16594 [Identities X] [FlexibleAll X] (x y z u : X) : (K (T ((x*y)*(T z y)) x) u) = (K (z*(y*x)) u) :=
  (Eq.symm (e12439 (K (z*(y*x)) u) (s (1:X) ((K u (z*(y*x)))*(1:X))) (K (T ((x*y)*(T z y)) x) u) (Eq.symm (e2831 (1:X) u (z*(y*x)))) (e16593 x y z u (1:X))))
theorem e16595 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*y)*(T z y)) (T u x)) = (K (z*(y*x)) u) :=
  (e13652 ((x*y)*(T z y)) x u (K (z*(y*x)) u) (e16594 x y z u))
theorem e16596 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b z (u*w)))) = (K x (T y (b z (w*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e13823 z w u))) (e10960 x y (b z (w*u)) u w))
theorem e16597 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b (z*u) w))) = (K x (T y (b u (b z w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e212 u z w))) (e15829 x y (b u (b z w)) u z))
theorem e16598 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T y (b (z*u) (w*v5)))) = (K x (T y (b u (b z (v5*w))))) :=
  (e12526 (K x (T y (b (z*u) (w*v5)))) (K x (T y (b (z*u) (v5*w)))) (K x (T y (b u (b z (v5*w))))) (e16596 x y (z*u) w v5) (e16597 x y z u (v5*w)))
theorem e16599 [Identities X] (x y z u w v5 : X) : (K x (T y (z*(u*(K w v5))))) = (K x (T y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e12559 z u w v5))) (e10960 x y (z*u) w (L v5 u z)))
theorem e16600 [Identities X] (x y z u w v5 : X) : (K x (T y (z*(b (T u w) v5)))) = (K x (T y (z*(b u v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (z*j)))) (e15104 u v5 w))) (e16599 x y z (b u v5) w (T u (b u v5))))
theorem e16601 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b (b z u) w))) = (K x (T y (b u (z*w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e215 z u w))) (e15829 x y (b (b z u) w) (b z u) z)))
theorem e16602 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T y (b (K (z*u) w) (b (T z u) v5)))) = (K x (T y (b (b u (T (z*u) w)) v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (b j v5)))) (e15004 z u w))) (e16597 x y (T z u) (K (z*u) w) v5)))
theorem e16603 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T y (b (K (z*u) w) (b (T z u) v5)))) = (K x (T y (b (T (z*u) w) (u*v5)))) :=
  (Eq.symm (e12439 (K x (T y (b (T (z*u) w) (u*v5)))) (K x (T y (b (b u (T (z*u) w)) v5))) (K x (T y (b (K (z*u) w) (b (T z u) v5)))) (Eq.symm (e16601 x y u (T (z*u) w) v5)) (e16602 x y z u w v5)))
theorem e16604 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T y (b (K (z*u) w) (b (T z u) v5)))) = (K x (T y (b (z*u) (u*v5)))) :=
  (Eq.symm (e12439 (K x (T y (b (z*u) (u*v5)))) (K x (T y (b (T (z*u) w) (u*v5)))) (K x (T y (b (K (z*u) w) (b (T z u) v5)))) (Eq.symm (e15105 x y (z*u) w (u*v5))) (e16603 x y z u w v5)))
theorem e16605 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T y (b (K (z*u) w) (b (T z u) v5)))) = (K x (T y (b u (b z (u*v5))))) :=
  (Eq.symm (e12439 (K x (T y (b u (b z (u*v5))))) (K x (T y (b (z*u) (u*v5)))) (K x (T y (b (K (z*u) w) (b (T z u) v5)))) (Eq.symm (e16597 x y z u (u*v5))) (e16604 x y z u w v5)))
theorem e16606 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T y ((K z (u*w))*(b (T u w) v5)))) = (K x (T y (b w (b u (w*v5))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e2524 (u*w) z (b (T u w) v5)))) (e16605 x y u w z v5))
theorem e16607 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T y (b z (b u (z*w))))) = (K x (T y ((K v5 (u*z))*(b u w)))) :=
  (Eq.symm (e12526 (K x (T y ((K v5 (u*z))*(b u w)))) (K x (T y ((K v5 (u*z))*(b (T u z) w)))) (K x (T y (b z (b u (z*w))))) (Eq.symm (e16600 x y (K v5 (u*z)) u z w)) (e16606 x y v5 u z w)))
theorem e16608 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b z (b u (z*w))))) = (K x (T y (b u w))) :=
  (Eq.symm (e12439 (K x (T y (b u w))) (K x (T y ((K (1:X) (u*z))*(b u w)))) (K x (T y (b z (b u (z*w))))) (Eq.symm (e13995 x y (1:X) (u*z) (b u w))) (e16607 x y z u w (1:X))))
theorem e16609 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b (z*u) (w*u)))) = (K x (T y (b z w))) :=
  (e12526 (K x (T y (b (z*u) (w*u)))) (K x (T y (b u (b z (u*w))))) (K x (T y (b z w))) (e16598 x y z u w u) (e16608 x y u z w))
theorem e16610 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b (z*(b u w)) w))) = (K x (T y (b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (b (z*(b u w)) j)))) (e3 u w))) (e16609 x y z (b u w) u))
theorem e16611 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(b z u)) (b y z))) = (K x (T (y*(b z u)) u)) :=
  (Eq.symm (e12526 (K x (T (y*(b z u)) u)) (K x (T (y*(b z u)) (b (y*(b z u)) u))) (K x (T (y*(b z u)) (b y z))) (Eq.symm (e2840 x (y*(b z u)) u)) (e16610 x (y*(b z u)) y z u)))
theorem e16612 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(b z u)) (z*y))) = (K x (T (y*(b z u)) u)) :=
  (e14154 x (y*(b z u)) y z (K x (T (y*(b z u)) u)) (e16611 x y z u))
theorem e16613 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(T z u)) (u*y))) = (K x (T (y*(b u (z*u))) (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (y*j) (u*y)))) (Eq.symm (e13 z u)))) (e16612 x y u (z*u)))
theorem e16614 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(T z u)) (u*y))) = (K x (T (y*(T z u)) (z*u))) :=
  (Eq.trans (e16613 x y z u) (congrArg (fun j : X => (K x (T (y*j) (z*u)))) (Eq.symm (e13 z u))))
theorem e16615 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(T z u)) (u*z))) = (K x (T (y*(T z u)) (u*y))) :=
  (e12439 (K x (T (y*(T z u)) (u*z))) (K x (T (y*(T z u)) (z*u))) (K x (T (y*(T z u)) (u*y))) (e11562 x (y*(T z u)) u z) (e16614 x y z u))
theorem e16616 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(T z u)) (u*y))) = (K x (z*(T y (b u (1:X))))) :=
  (Eq.symm (e12526 (K x (z*(T y (b u (1:X))))) (K x (T (y*(T z u)) (u*z))) (K x (T (y*(T z u)) (u*y))) (Eq.symm (e15184 x y z u)) (e16615 x y z u)))
theorem e16617 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (T (x*(T y z)) (y*z)) u) = (s w ((K u (T (x*(T y z)) (z*x)))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (Eq.symm (e16614 u x y z)))) (e2831 w u (T (x*(T y z)) (y*z)))))
theorem e16618 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (T (x*(T y z)) (y*z)) u) = (s w ((K u (y*(T x (b z (1:X)))))*w)) :=
  (Eq.trans (e16617 x y z u w) (congrArg (fun j : X => (s w (j*w))) (e16616 u x y z)))
theorem e16619 [Identities X] [FlexibleAll X] (x y z u : X) : (K (T (x*(T y z)) (y*z)) u) = (K (y*(T x (b z (1:X)))) u) :=
  (Eq.symm (e12439 (K (y*(T x (b z (1:X)))) u) (s (1:X) ((K u (y*(T x (b z (1:X)))))*(1:X))) (K (T (x*(T y z)) (y*z)) u) (Eq.symm (e2831 (1:X) u (y*(T x (b z (1:X)))))) (e16618 x y z u (1:X))))
theorem e16620 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(T y z)) (T u (y*z))) = (K (y*(T x (b z (1:X)))) u) :=
  (e13652 (x*(T y z)) (y*z) u (K (y*(T x (b z (1:X)))) u) (e16619 x y z u))
theorem e16621 [Identities X] (x y z u : X) : (K ((K x y)*z) u) = (K ((K y x)*z) u) :=
  (e13868 u ((K x y)*z) (K ((K y x)*z) u) (e13870 u x y z))
theorem e16622 [Identities X] (x y z u : X) : (K ((K x y)*z) (T u z)) = (K (z*(K y x)) u) :=
  (Eq.symm (e13596 (K y x) z u (K ((K x y)*z) (T u z)) (e16621 y x z (T u z))))
theorem e16623 [Identities X] (x y z u : X) : (K (x*(K y z)) u) = (K (x*(K z y)) u) :=
  (e13596 (K y z) x u (K (x*(K z y)) u) (e16622 y z x u))
theorem e16624 [Identities X] (x y z u : X) : (K ((x*y)*(K z y)) u) = (K (x*(T y z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e2442 x y z))) (e16623 (x*y) y z u)))
theorem e16625 [Identities X] (x y z : X) : ((s x (y*z))*(z*y)) = (x*(K z y)) :=
  (Eq.symm (e12650 x (y*z) (K z y) ((s x (y*z))*(z*y)) (e3019 (s x (y*z)) y z)))
theorem e16626 [Identities X] (x y z u : X) : (K (x*(y*z)) (T u (z*y))) = (K ((y*z)*x) u) :=
  (Eq.symm (e13596 x (y*z) u (K (x*(y*z)) (T u (z*y))) (e11562 (x*(y*z)) u y z)))
theorem e16627 [Identities X] (x y z u : X) : (K ((x*y)*(s z (y*x))) u) = (K (z*(K x y)) (T u (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u (y*x)))) (e16625 z y x))) (e16626 (s z (y*x)) x y u)))
theorem e16628 [Identities X] (x y z : X) : (T (s x (y*z)) (z*y)) = (T (b (y*z) x) (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y z))) (e43 x (y*z)))) (e13398 (s x (y*z)) y z)))
theorem e16629 [Identities X] (x y z u : X) : (K ((T (b (x*y) z) (K x y))*(y*x)) u) = (K ((y*x)*(s z (x*y))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*(y*x)) u)) (e16628 z x y))) (e10684 (s z (x*y)) (y*x) u))
theorem e16630 [Identities X] (x y z u w : X) : (K ((T x (K y z))*u) w) = (K (x*u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e2577 x (K y z) u))) (e14576 x y z (x*u) w))
theorem e16631 [Identities X] (x y z u : X) : (K ((b (x*y) z)*(y*x)) u) = (K ((y*x)*(s z (x*y))) u) :=
  (Eq.symm (e12526 (K ((y*x)*(s z (x*y))) u) (K ((T (b (x*y) z) (K x y))*(y*x)) u) (K ((b (x*y) z)*(y*x)) u) (Eq.symm (e16629 x y z u)) (e16630 (b (x*y) z) x y (y*x) u)))
theorem e16632 [Identities X] (x y z u : X) : (K ((b (x*y) z)*(y*x)) u) = (K (z*(K y x)) (T u (x*y))) :=
  (Eq.symm (e12439 (K (z*(K y x)) (T u (x*y))) (K ((y*x)*(s z (x*y))) u) (K ((b (x*y) z)*(y*x)) u) (Eq.symm (e16627 y x z u)) (e16631 x y z u)))
theorem e16633 [Identities X] (x y z : X) : (s (x*(K (b y x) z)) y) = (T (s x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e2516 y x z))) (e468 y x z))
theorem e16634 [Identities X] (x y z u : X) : (K (x*(K (b y x) z)) (T u y)) = (K (y*(T (s x y) z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (y*j) u)) (e16633 x y z))) (e5156 y (x*(K (b y x) z)) u)))
theorem e16635 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y x) (K (z*u) z)) = (K u z) :=
  (e12526 (b (a x y x) (K (z*u) z)) (K (z*u) z) (K u z) (e12573 x y (K (z*u) z)) (e12585 z u))
theorem e16636 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(K (y*z) y)) u) = (K (x*(K z y)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) u)) (e16635 (1:X) (1:X) y z))) (e16029 x (1:X) (1:X) (K (y*z) y) u)))
theorem e16637 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(K (b y (b z u)) z)) w) = (K (x*(K (b y u) z)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) w)) (e8970 z y u))) (e16636 x z (b y (b z u)) w)))
theorem e16638 [Identities X] (x y z u w v5 : X) : (K x (T y ((z*(K u w))*v5))) = (K x (T y (z*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e13665 w z v5 u))) (e13995 x y (L w z v5) (T u z) ((z*(K u w))*v5))))
theorem e16639 [Identities X] (x y z : X) : (K x (T y (x*z))) = (K (T x z) y) :=
  (e12467 (K (T x z) y) (T (K x y) (x*z)) (K x (T y (x*z))) (Eq.symm (e15119 x y z)) (e2558 x y (x*z)))
theorem e16640 [Identities X] (x y z u : X) : (K x (T y (x*z))) = u → (K x (T y z)) = u :=
  fun h1 => (e13652 x z y u (Eq.trans (Eq.symm (e16639 x y z)) h1))
theorem e16641 [Identities X] (x y z u w v5 : X) : (K (x*(K y z)) (T u (x*w))) = v5 → (K (x*(K y z)) (T u w)) = v5 :=
  fun h1 => (e16640 (x*(K y z)) u w v5 (Eq.trans (e16638 (x*(K y z)) u x y z w) h1))
theorem e16642 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*y)*(R z y x)) u) = (K (x*(y*z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e15195 z y x))) (e16594 z y x u))
theorem e16643 [Identities X] [FlexibleAll X] (x y z u : X) : (K (((b (x*y) z)*y)*(s z (y*(b (x*y) z)))) u) = (K ((b (x*y) z)*(y*x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (((b (x*y) z)*y)*j) u)) (e1167 x y z))) (e16642 (b (x*y) z) y x u))
theorem e16644 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(K (b (y*z) x) z)) (T u (z*(b (y*z) x)))) = (K ((b (y*z) x)*(z*y)) u) :=
  (e12526 (K (x*(K (b (y*z) x) z)) (T u (z*(b (y*z) x)))) (K (((b (y*z) x)*z)*(s x (z*(b (y*z) x)))) u) (K ((b (y*z) x)*(z*y)) u) (Eq.symm (e16627 (b (y*z) x) z x u)) (e16643 y z x u))
theorem e16645 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(K (b y (b z x)) z)) (T u (z*(b (y*z) x)))) = (K ((b (y*z) x)*(z*y)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) (T u (z*(b (y*z) x))))) (e3011 y z x))) (e16644 x y z u))
theorem e16646 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b z (u*w)))) = (K x (T y (w*(b u z)))) :=
  (Eq.symm (e14154 x y (b u z) w (K x (T y (b z (u*w)))) (e16601 x y u z w)))
theorem e16647 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T y (b z (u*(T w v5))))) = (K x (T y (b w (b u z)))) :=
  (Eq.symm (e12526 (K x (T y (b w (b u z)))) (K x (T y (b (b u z) (T w v5)))) (K x (T y (b z (u*(T w v5))))) (Eq.symm (e16095 x y (b u z) w v5)) (e16601 x y u z (T w v5))))
theorem e16648 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b z (b u w)))) = (K x (T y (b w (z*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (b w j)))) (e23 u z))) (e16647 x y w u z u)))
theorem e16649 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b z ((b u (1:X))*w)))) = (K x (T y (u*(b w z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14050 y u (b w z)))) (e16648 x y (b u (1:X)) w z)))
theorem e16650 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (z*(b (b u (1:X)) w)))) = (K x (T y (u*(b z w)))) :=
  (e12526 (K x (T y (z*(b (b u (1:X)) w)))) (K x (T y (b w ((b u (1:X))*z)))) (K x (T y (u*(b z w)))) (Eq.symm (e16646 x y w (b u (1:X)) z)) (e16649 x y w u z))
theorem e16651 [Identities X] (x y : X) : (x*(y*(K y x))) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*j))) (Eq.symm (e2348 y x)))) (e512 x y y))
theorem e16652 [Identities X] (x y z u w v5 v6 : X) : (K x (T y (z*(u*(w*(K v5 v6)))))) = (K x (T y (z*(u*w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (z*j)))) (e12559 u w v5 v6))) (e16599 x y z (u*w) v5 (L v6 w u)))
theorem e16653 [Identities X] (x y z u w v5 v6 : X) : (K x (T y ((z*(u*(K w v5)))*v6))) = (K x (T y (v6*(z*u)))) :=
  (e13994 x y v6 (z*(u*(K w v5))) (K x (T y (v6*(z*u)))) (e16652 x y v6 z u w v5))
theorem e16654 [Identities X] (x y z u w : X) : (K x (T y ((z*u)*w))) = (K x (T y (w*(u*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (j*w)))) (e16651 u z))) (e16653 x y u z z u w))
theorem e16655 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y ((z*u)*w))) = (K x (T y (u*(b z w)))) :=
  (e14154 x y w (z*u) (K x (T y (u*(b z w)))) (e16646 x y w z u))
theorem e16656 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (z*(b u w)))) = (K x (T y (w*(z*u)))) :=
  (Eq.symm (e12526 (K x (T y (w*(z*u)))) (K x (T y ((u*z)*w))) (K x (T y (z*(b u w)))) (Eq.symm (e16654 x y u z w)) (e16655 x y u z w)))
theorem e16657 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y ((z*u)*(b (b u (1:X)) w)))) = (K x (T y (w*(R z u (b u (1:X)))))) :=
  (Eq.trans (e16656 x y (z*u) (b u (1:X)) w) (congrArg (fun j : X => (K x (T y (w*j)))) (e314 z u)))
theorem e16658 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (z*(R u w (b w (1:X)))))) = (K x (T y (w*(b (u*w) z)))) :=
  (Eq.symm (e12526 (K x (T y (w*(b (u*w) z)))) (K x (T y ((u*w)*(b (b w (1:X)) z)))) (K x (T y (z*(R u w (b w (1:X)))))) (Eq.symm (e16650 x y (u*w) w z)) (e16657 x y u w z)))
theorem e16659 [Identities X] (x y z u : X) : (K x (T y (b z u))) = (K x (T y (u*z))) :=
  (e16094 x y u z (K x (T y (u*z))) (e10776 x y u z))
theorem e16660 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b z (b u w)))) = (K x (T y (w*(u*z)))) :=
  (Eq.symm (e14154 x y (u*z) w (K x (T y (b z (b u w)))) (e16597 x y u z w)))
theorem e16661 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y ((b z u)*w))) = (K x (T y (u*(z*w)))) :=
  (e14154 x y w (b z u) (K x (T y (u*(z*w)))) (e16660 x y w z u))
theorem e16662 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y ((b z u)*(a z w (b w (1:X)))))) = (K x (T y (u*(R z w (b w (1:X)))))) :=
  (Eq.trans (e16661 x y z u (a z w (b w (1:X)))) (congrArg (fun j : X => (K x (T y (u*j)))) (e5001 z w)))
theorem e16663 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) x) = z → (T y (b x (1:X))) = z :=
  fun h1 => (e12595 x (T y (b x (1:X))) z (Eq.trans (congrArg (fun j : X => (s (x*j) x)) (e13862 y x)) h1))
theorem e16664 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b y x)) = z → (T x (b y (1:X))) = z :=
  fun h1 => (e16663 y x z (Eq.trans (Eq.symm (e12557 x y)) h1))
theorem e16665 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (a y z u) (1:X))) = (T x (a u z y)) :=
  (e16664 x (a y z u) (T x (a u z y)) (e12604 x y z u))
theorem e16666 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (a y z u) (1:X))) = (L x y (K u z)) :=
  (e12439 (T x (b (a y z u) (1:X))) (T x (a u z y)) (L x y (K u z)) (e16665 x y z u) (e15531 x y u z))
theorem e16667 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b (a y z (b z (1:X))) (1:X))) = x :=
  (Eq.symm (e12439 x (L x y (K (b z (1:X)) z)) (T x (b (a y z (b z (1:X))) (1:X))) (Eq.symm (e1572 x y z)) (e16666 x y z (b z (1:X)))))
theorem e16668 [Identities X] (x y z u : X) : ((K x y)*(K z (T u (x*y)))) = (b x (T ((K z u)*x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e16189 x y z u))) (e2704 x y (K z (T u (x*y))))))
theorem e16669 [Identities X] (x y z u w : X) : (b x (T ((K y z)*x) (b (a u w (b w (1:X))) (1:X)))) = ((1:X)*(K y (T z (x*(b (a u w (b w (1:X))) (1:X)))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (T z (x*(b (a u w (b w (1:X))) (1:X))))))) (e4844 x u w))) (e16668 x (b (a u w (b w (1:X))) (1:X)) y z)))
theorem e16670 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (T ((K y z)*x) (b (a u w (b w (1:X))) (1:X)))) = ((1:X)*(K y (T z (s x (a u w (b w (1:X))))))) :=
  (Eq.trans (e16669 x y z u w) (congrArg (fun j : X => ((1:X)*(K y j))) (e13924 z x (a u w (b w (1:X))))))
theorem e16671 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (T ((K y z)*x) (b (a u w (b w (1:X))) (1:X)))) = ((1:X)*(K y (T z (b (a u w (b w (1:X))) x)))) :=
  (Eq.trans (e16670 x y z u w) (congrArg (fun j : X => ((1:X)*j)) (e11497 y z x (a u w (b w (1:X))))))
theorem e16672 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x (T ((K y z)*x) (b (a u w (b w (1:X))) (1:X)))) = (K y (T z (b (a u w (b w (1:X))) x))) :=
  (Eq.symm (e12439 (K y (T z (b (a u w (b w (1:X))) x))) ((1:X)*(K y (T z (b (a u w (b w (1:X))) x)))) (b x (T ((K y z)*x) (b (a u w (b w (1:X))) (1:X)))) (Eq.symm (e8 (K y (T z (b (a u w (b w (1:X))) x))))) (e16671 x y z u w)))
theorem e16673 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b (a z u (b u (1:X))) w))) = (b w ((K x y)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b w j)) (e16667 ((K x y)*w) z u))) (e16672 w x y z u)))
theorem e16674 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b (a z u (b u (1:X))) w))) = (T (K x y) w) :=
  (Eq.symm (e12439 (T (K x y) w) (b w ((K x y)*w)) (K x (T y (b (a z u (b u (1:X))) w))) (e13 (K x y) w) (e16673 x y z u w)))
theorem e16675 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (b (a z u (b u (1:X))) w))) = (K x (T y w)) :=
  (Eq.symm (e12439 (K x (T y w)) (T (K x y) w) (K x (T y (b (a z u (b u (1:X))) w))) (e2558 x y w) (e16674 x y z u w)))
theorem e16676 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (z*(a u w (b w (1:X)))))) = (K x (T y z)) :=
  (e14154 x y (a u w (b w (1:X))) z (K x (T y z)) (e16675 x y u w z))
theorem e16677 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (z*(R u w (b w (1:X)))))) = (K x (T y (b u z))) :=
  (e12526 (K x (T y (z*(R u w (b w (1:X)))))) (K x (T y ((b u z)*(a u w (b w (1:X)))))) (K x (T y (b u z))) (Eq.symm (e16662 x y u z w)) (e16676 x y (b u z) u w))
theorem e16678 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (z*(R u w (b w (1:X)))))) = (K x (T y (z*u))) :=
  (Eq.symm (e12439 (K x (T y (z*u))) (K x (T y (b u z))) (K x (T y (z*(R u w (b w (1:X)))))) (Eq.symm (e16659 x y u z)) (e16677 x y z u w)))
theorem e16679 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (z*(b (u*z) w)))) = (K x (T y (w*u))) :=
  (e12526 (K x (T y (z*(b (u*z) w)))) (K x (T y (w*(R u z (b z (1:X)))))) (K x (T y (w*u))) (Eq.symm (e16658 x y w u z)) (e16678 x y w u z))
theorem e16680 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(K (b y (b z x)) z)) (T u (x*y))) = (K ((b (y*z) x)*(z*y)) u) :=
  (Eq.symm (e12526 (K ((b (y*z) x)*(z*y)) u) (K (x*(K (b y (b z x)) z)) (T u (z*(b (y*z) x)))) (K (x*(K (b y (b z x)) z)) (T u (x*y))) (Eq.symm (e16645 x y z u)) (e16679 (x*(K (b y (b z x)) z)) u z y x)))
theorem e16681 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(K (b y (b z x)) z)) (T u y)) = (K ((b (y*z) x)*(z*y)) u) :=
  (e16641 x (b y (b z x)) z u y (K ((b (y*z) x)*(z*y)) u) (e16680 x y z u))
theorem e16682 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*(y*x)) u) = (K (z*(K (b x z) y)) (T u x)) :=
  (Eq.symm (e12526 (K (z*(K (b x z) y)) (T u x)) (K (z*(K (b x (b y z)) y)) (T u x)) (K ((b (x*y) z)*(y*x)) u) (Eq.symm (e16637 z x y z (T u x))) (e16681 z x y u)))
theorem e16683 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*(y*x)) u) = (K (x*(T (s z x) y)) u) :=
  (Eq.symm (e12439 (K (x*(T (s z x) y)) u) (K (z*(K (b x z) y)) (T u x)) (K ((b (x*y) z)*(y*x)) u) (Eq.symm (e16634 z x y u)) (e16682 x y z u)))
theorem e16684 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(K y z)) (T u (z*y))) = (K (z*(T (s x z) y)) u) :=
  (e12526 (K (x*(K y z)) (T u (z*y))) (K ((b (z*y) x)*(y*z)) u) (K (z*(T (s x z) y)) u) (Eq.symm (e16632 z y x u)) (e16683 z y x u))
theorem e16685 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*y)*(K z y)) (T u (y*z))) = (K (y*(T x z)) u) :=
  (Eq.trans (e16684 (x*y) z y u) (congrArg (fun j : X => (K (y*(T j z)) u)) (e15 x y)))
theorem e16686 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(T y z)) (T u (y*z))) = (K (y*(T x z)) u) :=
  (e12526 (K (x*(T y z)) (T u (y*z))) (K ((x*y)*(K z y)) (T u (y*z))) (K (y*(T x z)) u) (Eq.symm (e16624 x y z (T u (y*z)))) (e16685 x y z u))
theorem e16687 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(T y (b z (1:X)))) u) = (K (x*(T y z)) u) :=
  (e12526 (K (x*(T y (b z (1:X)))) u) (K (y*(T x z)) (T u (x*z))) (K (x*(T y z)) u) (Eq.symm (e16620 y x z u)) (e16686 y x z u))
theorem e16688 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*(b y (1:X)))*(T z y)) (T u x)) = (K (z*((b y (1:X))*x)) u) :=
  (Eq.symm (e12526 (K (z*((b y (1:X))*x)) u) (K ((x*(b y (1:X)))*(T z (b y (1:X)))) (T u x)) (K ((x*(b y (1:X)))*(T z y)) (T u x)) (Eq.symm (e16595 x (b y (1:X)) z u)) (e16687 (x*(b y (1:X))) z y (T u x))))
theorem e16689 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*(b y (1:X)))*(T (L z (b y (1:X)) x) y)) (T u x)) = (K ((z*(b y (1:X)))*x) u) :=
  (Eq.symm (e12439 (K ((z*(b y (1:X)))*x) u) (K ((L z (b y (1:X)) x)*((b y (1:X))*x)) u) (K ((x*(b y (1:X)))*(T (L z (b y (1:X)) x) y)) (T u x)) (Eq.symm (e16592 z (b y (1:X)) x u)) (e16688 x y (L z (b y (1:X)) x) u)))
theorem e16690 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*((b y (1:X))*(T z y))) (T u x)) = (K ((z*(b y (1:X)))*x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u x))) (e153 x (b y (1:X)) z y))) (e16689 x y z u))
theorem e16691 [Identities X] [FlexibleAll X] (x y z u : X) : (K (((b x (1:X))*(T y x))*z) u) = (K ((y*(b x (1:X)))*z) u) :=
  (e13852 z ((b x (1:X))*(T y x)) u (K ((y*(b x (1:X)))*z) u) (e16690 z x y u))
theorem e16692 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((b y (1:X))*(T z y))*u)) = (s w ((K ((z*(b y (1:X)))*u) x)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e16691 y z u x))) (e2831 w (((b y (1:X))*(T z y))*u) x)))
theorem e16693 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (((b y (1:X))*(T z y))*u)) = (K x ((z*(b y (1:X)))*u)) :=
  (Eq.symm (e12439 (K x ((z*(b y (1:X)))*u)) (s (1:X) ((K ((z*(b y (1:X)))*u) x)*(1:X))) (K x (((b y (1:X))*(T z y))*u)) (Eq.symm (e2831 (1:X) ((z*(b y (1:X)))*u) x)) (e16692 x y z u (1:X))))
theorem e16694 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((T (b y (1:X)) z)*(T u (y*(K z (b y (1:X))))))*w)) = (K x ((u*(b (y*(K z (b y (1:X)))) (1:X)))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((j*(T u (y*(K z (b y (1:X))))))*w))) (e14886 y z (1:X)))) (e16693 x (y*(K z (b y (1:X)))) u w))
theorem e16695 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((T (b y (1:X)) z)*(T u ((K y z)*y)))*w)) = (K x ((u*(b (y*(K z (b y (1:X)))) (1:X)))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (((T (b y (1:X)) z)*j)*w))) (e16573 u y z y))) (e16694 x y z u w))
theorem e16696 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(b (z*(K u (b z (1:X)))) (1:X)))*w)) = (K x (((T (b z (1:X)) u)*(T y z))*w)) :=
  (Eq.symm (e12526 (K x (((T (b z (1:X)) u)*(T y z))*w)) (K x (((T (b z (1:X)) u)*(T y ((K z u)*z)))*w)) (K x ((y*(b (z*(K u (b z (1:X)))) (1:X)))*w)) (Eq.symm (e16572 x (T (b z (1:X)) u) y z u z w)) (e16695 x z u y w)))
theorem e16697 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((T (b y (1:X)) z)*(T u y))*w)) = (K x ((u*(T (b y (1:X)) z))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((u*j)*w))) (e14886 y z (1:X)))) (e16696 x u y z w)))
theorem e16698 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (s ((T (b y (1:X)) z)*(T u y)) w)) = (K x ((u*(T (b y (1:X)) z))*((K v5 v6)*(b w (K v6 (v6*v5)))))) :=
  (e16485 x ((T (b y (1:X)) z)*(T u y)) v5 v6 w (K x ((u*(T (b y (1:X)) z))*((K v5 v6)*(b w (K v6 (v6*v5)))))) (e16697 x y z u ((K v5 v6)*(b w (K v6 (v6*v5))))))
theorem e16699 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s ((T (b y (1:X)) z)*(T u y)) w)) = (K x (s (u*(T (b y (1:X)) z)) w)) :=
  (Eq.symm (e12439 (K x (s (u*(T (b y (1:X)) z)) w)) (K x ((u*(T (b y (1:X)) z))*((K (1:X) (1:X))*(b w (K (1:X) ((1:X)*(1:X))))))) (K x (s ((T (b y (1:X)) z)*(T u y)) w)) (Eq.symm (e16484 x (u*(T (b y (1:X)) z)) (1:X) (1:X) w)) (e16698 x y z u w (1:X) (1:X))))
theorem e16700 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s ((T (b y (1:X)) z)*(T (u*w) y)) (w*(T (b y (1:X)) z)))) = (K x (R u w (T (b y (1:X)) z))) :=
  (Eq.trans (e16699 x y z (u*w) (w*(T (b y (1:X)) z))) (congrArg (fun j : X => (K x j)) (Eq.symm (e48 u w (T (b y (1:X)) z)))))
theorem e16701 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (R y z (T (b u (1:X)) w))) = (K x (s ((b u (1:X))*(T (y*z) u)) (z*(b u (1:X))))) :=
  (Eq.symm (e12526 (K x (s ((b u (1:X))*(T (y*z) u)) (z*(b u (1:X))))) (K x (s ((T (b u (1:X)) w)*(T (y*z) u)) (z*(T (b u (1:X)) w)))) (K x (R y z (T (b u (1:X)) w))) (Eq.symm (e16471 x (b u (1:X)) w (T (y*z) u) z)) (e16700 x u w y z)))
theorem e16702 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (R y z (T (b u (1:X)) w))) = (K x (s (b u (T (y*z) u)) (s z u))) :=
  (Eq.symm (e12439 (K x (s (b u (T (y*z) u)) (s z u))) (K x (s ((b u (1:X))*(T (y*z) u)) (z*(b u (1:X))))) (K x (R y z (T (b u (1:X)) w))) (Eq.symm (e16463 x u (T (y*z) u) z)) (e16701 x y z u w)))
theorem e16703 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (R y z (T (b u (1:X)) w))) = (K x (s (s (y*z) u) (s z u))) :=
  (Eq.symm (e12439 (K x (s (s (y*z) u) (s z u))) (K x (s (b u (T (y*z) u)) (s z u))) (K x (R y z (T (b u (1:X)) w))) (Eq.symm (e16462 x u (y*z) (s z u))) (e16702 x y z u w)))
theorem e16704 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s (y*z) u) (s z u))) = (K x (L y z (b u (1:X)))) :=
  (Eq.symm (e12526 (K x (L y z (b u (1:X)))) (K x (R y z (T (b u (1:X)) (1:X)))) (K x (s (s (y*z) u) (s z u))) (Eq.symm (e16448 x y z (b u (1:X)) (1:X))) (e16703 x y z u (1:X))))
theorem e16705 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((s (y*z) u)*(s u z))) = (K x (L y z (b u (1:X)))) :=
  (e12526 (K x ((s (y*z) u)*(s u z))) (K x (s (s (y*z) u) (s z u))) (K x (L y z (b u (1:X)))) (Eq.symm (e15220 x (s (y*z) u) z u)) (e16704 x y z u))
theorem e16706 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((s (y*z) u)*(s u z))) = (K x (L y u z)) :=
  (Eq.symm (e12439 (K x (L y u z)) (K x (L y z (b u (1:X)))) (K x ((s (y*z) u)*(s u z))) (Eq.symm (e16430 x y z u)) (e16705 x y z u)))
theorem e16707 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (y*z) y u)) = (K x (y*(R z y u))) :=
  (Eq.symm (e12526 (K x (y*(R z y u))) (K x ((s ((y*z)*u) y)*(s y u))) (K x (L (y*z) y u)) (Eq.symm (e16447 x y z u)) (e16706 x (y*z) u y)))
theorem e16708 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (y*(s z y)) y u)) = (K x (y*(s (z*u) (y*u)))) :=
  (Eq.trans (e16707 x y (s z y) u) (congrArg (fun j : X => (K x (y*j))) (e49 z y u)))
theorem e16709 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s (z*u) (y*u)))) = (K x (L (T z y) y u)) :=
  (Eq.symm (e12526 (K x (L (T z y) y u)) (K x (L (y*(s z y)) y u)) (K x (y*(s (z*u) (y*u)))) (Eq.symm (e16129 x y z y u)) (e16708 x y z u)))
theorem e16710 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (y*z) (y*u))*z)) = (K x (L (T u z) z y)) :=
  (e12526 (K x ((b (y*z) (y*u))*z)) (K x (z*(s (u*y) (z*y)))) (K x (L (T u z) z y)) (e16128 x y z u) (e16709 x z u y))
theorem e16711 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (b z (u*y)))) = (K x ((b (z*y) u)*y)) :=
  (e12526 (K x (b y (b z (u*y)))) (K x (b (b u (z*y)) y)) (K x ((b (z*y) u)*y)) (Eq.symm (e16024 x u z y)) (e15069 x u (z*y) y))
theorem e16712 [Identities X] (x y z u : X) : ((x*y)*(K z (b (x*y) u))) = (x*(y*(K z (b y (b x u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(K z j))) (e212 y x u))) (e12559 x y z (b y (b x u))))
theorem e16713 [Identities X] (x y z u : X) : (s ((x*(K y z))*u) (x*u)) = (R (K y (T z x)) x u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x u)) (e3957 y z x))) (e8404 (K y z) x u)))
theorem e16714 [Identities X] (x y z u : X) : (s ((x*(K y z))*u) (x*u)) = (K y (L (T z x) x u)) :=
  (e12526 (s ((x*(K y z))*u) (x*u)) (R (K y (T z x)) x u) (K y (L (T z x) x u)) (e16713 x y z u) (e13479 y (T z x) x u))
theorem e16715 (x y z : X) : (b x y) = ((b x (1:X))*z) → (L z (b x (1:X)) x) = y :=
  fun h1 => (e12576 x (L z (b x (1:X)) x) y (Eq.trans (e247 x z) (Eq.symm h1)))
theorem e16716 [Identities X] [FlexibleAll X] (x y : X) : (L x (b y (1:X)) y) = (L x y (b y (1:X))) :=
  (e16715 y (L x y (b y (1:X))) x (e12703 y x))
theorem e16717 [Identities X] [FlexibleAll X] (x y : X) : ((x*(b y (1:X)))*y) = (L x y (b y (1:X))) :=
  (e12802 (L x y (b y (1:X))) y (x*(b y (1:X))) (e13364 x y))
theorem e16718 [Identities X] [FlexibleAll X] (x y : X) : ((x*(b y (1:X)))*y) = (L x (b y (1:X)) y) :=
  (Eq.symm (e12439 (L x (b y (1:X)) y) (L x y (b y (1:X))) ((x*(b y (1:X)))*y) (e16716 x y) (e16717 x y)))
theorem e16719 [Identities X] [FlexibleAll X] (x y : X) : (((b (s x y) (1:X))*x)*(b y x)) = (L x (b (b y x) (1:X)) (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y x))) (Eq.symm (e14835 x y)))) (e16718 x (b y x)))
theorem e16720 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (s ((x*(K y z))*u) (x*u)) (1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u)))) = (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b (s ((x*(K y z))*u) (x*u)) (1:X))*((x*(K y z))*u))*j)) (Eq.symm (e15630 y x u z)))) (e16719 ((x*(K y z))*u) (x*u)))
theorem e16721 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = (((b (K y (L (T z x) x u)) (1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b j (1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u))))) (e16714 x y z u))) (e16720 x y z u)))
theorem e16722 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = ((((K (L (T z x) x u) y)*(1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u)))) :=
  (Eq.trans (e16721 x y z u) (congrArg (fun j : X => ((j*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u))))) (e2524 y (L (T z x) x u) (1:X))))
theorem e16723 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = ((((K (T z x) (L y x u))*(1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u)))) :=
  (Eq.trans (e16722 x y z u) (congrArg (fun j : X => (((j*(1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u))))) (e7216 (T z x) x u y)))
theorem e16724 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = ((((K z (T (L y x u) x))*(1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u)))) :=
  (Eq.trans (e16723 x y z u) (congrArg (fun j : X => (((j*(1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u))))) (e2562 z x (L y x u))))
theorem e16725 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = ((((K z (L (T y x) x u))*(1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u)))) :=
  (Eq.trans (e16724 x y z u) (congrArg (fun j : X => ((((K z j)*(1:X))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u))))) (Eq.symm (e41 y x x u))))
theorem e16726 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = (((K z (L (T y x) x u))*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u)))) :=
  (Eq.trans (e16725 x y z u) (congrArg (fun j : X => ((j*((x*(K y z))*u))*(K y (b (x*u) ((x*z)*u))))) (e11 (K z (L (T y x) x u)))))
theorem e16727 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = ((x*u)*(K y (b (x*u) ((x*z)*u)))) :=
  (Eq.trans (e16726 x y z u) (congrArg (fun j : X => (j*(K y (b (x*u) ((x*z)*u))))) (e13666 z y x u)))
theorem e16728 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = (x*(u*(K y (b u (b x ((x*z)*u)))))) :=
  (Eq.symm (e12439 (x*(u*(K y (b u (b x ((x*z)*u)))))) ((x*u)*(K y (b (x*u) ((x*z)*u)))) (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) (Eq.symm (e16712 x u y ((x*z)*u))) (e16727 x y z u)))
theorem e16729 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = (x*(u*(K y ((b (x*u) (x*z))*u)))) :=
  (Eq.trans (e16728 x y z u) (congrArg (fun j : X => (x*(u*j))) (e16711 y u x (x*z))))
theorem e16730 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = (x*(u*(K y (L (T z u) u x)))) :=
  (Eq.trans (e16729 x y z u) (congrArg (fun j : X => (x*(u*j))) (e16710 y x u z)))
theorem e16731 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (b (x*u) ((x*(K y z))*u)) (1:X)) (b (x*u) ((x*(K y z))*u))) = (x*((K y (L z u x))*u)) :=
  (Eq.trans (e16730 x y z u) (congrArg (fun j : X => (x*j)) (e5071 u y z u x)))
theorem e16732 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (b (K y (b (x*u) ((x*z)*u))) (1:X)) (b (x*u) ((x*(K y z))*u))) = (x*((K y (L z u x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((x*(K y z))*u) (b j (1:X)) (b (x*u) ((x*(K y z))*u)))) (Eq.symm (e15630 y x u z)))) (e16731 x y z u))
theorem e16733 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (K (b (x*u) ((x*z)*u)) y) (b (x*u) ((x*(K y z))*u))) = (x*((K y (L z u x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((x*(K y z))*u) j (b (x*u) ((x*(K y z))*u)))) (e2399 y (b (x*u) ((x*z)*u))))) (e16732 x y z u))
theorem e16734 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((x*(K y z))*u) (K (b (x*u) ((x*z)*u)) y) (K y (b (x*u) ((x*z)*u)))) = (x*((K y (L z u x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((x*(K y z))*u) (K (b (x*u) ((x*z)*u)) y) j)) (Eq.symm (e15630 y x u z)))) (e16733 x y z u))
theorem e16735 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((K y (L z u x))*u)) = ((x*(K y z))*u) :=
  (Eq.symm (e15618 ((x*(K y z))*u) (b (x*u) ((x*z)*u)) y y (b (x*u) ((x*z)*u)) (x*((K y (L z u x))*u)) (e16734 x y z u)))
theorem e16736 [Identities X] (x y z u w : X) : (x*(L (K y (T z x)) u w)) = ((K y (L z u w))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e3793 y (T z x) u w)))) (e5071 x y z u w))
theorem e16737 (x y z : X) : (b (x*(y*(L z y x))) (x*(y*z))) = (a x y (L z y x)) :=
  (Eq.symm (Eq.trans (e267 x y (L z y x)) (congrArg (fun j : X => (b (x*(y*(L z y x))) j)) (e37 x y z))))
theorem e16738 [Identities X] (x y z u : X) : (b (x*(y*(L (K z (T u y)) y x))) (x*((K z u)*y))) = (a x y (L (K z (T u y)) y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(L (K z (T u y)) y x))) (x*j))) (e2557 y z u))) (e16737 x y (K z (T u y))))
theorem e16739 [Identities X] (x y z u : X) : (b (x*((K y (L z u x))*u)) (x*((K y z)*u))) = (a x u (L (K y (T z u)) u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*((K y z)*u)))) (e16736 u y z u x))) (e16738 x u y z))
theorem e16740 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (L (K z (T u y)) y x)) = (b ((x*(K z u))*y) (x*((K z u)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*((K z u)*y)))) (e16735 x z u y))) (e16739 x z u y)))
theorem e16741 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (L (K z (T u y)) y x)) = (a y (K z u) x) :=
  (Eq.symm (e12439 (a y (K z u) x) (b ((x*(K z u))*y) (x*((K z u)*y))) (a x y (L (K z (T u y)) y x)) (Eq.symm (e15617 x z u y)) (e16740 x y z u)))
theorem e16742 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (L (T u y) y x))) = (a y (K z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e3793 z (T u y) y x))) (e16741 x y z u))
theorem e16743 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (T y z) (K z u)) = (a z (K u y) x) :=
  (e15594 x z u (T y z) x (a z (K u y) x) (e16742 x z u y))
theorem e16744 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (K y z) u) = (a x y (K u z)) :=
  (Eq.symm (e15562 u z x x y (a x (K y z) u) (e16743 u z x y)))
theorem e16745 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (z*x))) = (K x (b y z)) :=
  (e12526 (K x (b y (z*x))) (K x (b y (x*z))) (K x (b y z)) (e2896 x y z) (e15801 x y z))
theorem e16746 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b u (w*y)))) = (a x (K y (b u w)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j z)) (e16745 y u w))) (e16744 x y (b u (w*y)) z)))
theorem e16747 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (b u (w*y)))) = (a x y (K z (b u w))) :=
  (Eq.symm (e12439 (a x y (K z (b u w))) (a x (K y (b u w)) z) (a x y (K z (b u (w*y)))) (Eq.symm (e16744 x y (b u w) z)) (e16746 x y z u w)))
theorem e16748 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(u*(b (z*u) y))))) = (a z u (K x (b y z))) :=
  (e12526 (K x (b y (z*(u*(b (z*u) y))))) (a z u (K x (b y (z*u)))) (a z u (K x (b y z))) (e15561 x y z u) (e16747 z u x y z))
theorem e16749 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(u*(b (z*u) y))))) = (a x u (K z y)) :=
  (Eq.symm (e12439 (a x u (K z y)) (a z u (K x (b y z))) (K x (b y (z*(u*(b (z*u) y))))) (Eq.symm (e15557 z u x y)) (e16748 x y z u)))
theorem e16750 [Identities X] (x y z u w : X) : ((x*y)*(T (b (x*y) z) u)) = w → (x*(y*(T (b y (b x z)) u))) = w :=
  fun h1 => (e13194 x y (T (b y (b x z)) u) w (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (e15114 y x z u)) h1))
theorem e16751 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b y z))*(K u (b z y))) = (x*(T (b y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(b y z))*j)) (e12525 y z u))) (e2442 x (b y z) u))
theorem e16752 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T (b x y) z)) = u → (y*(K z (b y x))) = u :=
  fun h1 => (e13711 x y (K z (b y x)) u (Eq.trans (e16751 x x y z) h1))
theorem e16753 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(y*(b (x*y) z)))*(T (a x y (b (x*y) z)) u)) = w → (z*(K u (b z (x*(y*(b (x*y) z)))))) = w :=
  fun h1 => (e16752 (x*(y*(b (x*y) z))) z u w (Eq.trans (congrArg (fun j : X => ((x*(y*(b (x*y) z)))*(T j u))) (e15558 x y z)) h1))
theorem e16754 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*y)*(a z u (K y w))) = v5 → (x*(T y (a z u w))) = v5 :=
  fun h1 => (e12930 x y (a z u w) v5 (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e12601 z u y w))) h1))
theorem e16755 [Identities X] (x y z u : X) : (((x*y)*z)*(K (a x y z) u)) = ((x*(y*z))*(T (a x y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (a x y z) u))) (e4623 x y z))) (e2443 ((x*y)*z) (a x y z) u)))
theorem e16756 [Identities X] [FlexibleAll X] (x y z u : X) : (((x*y)*z)*(a x y (K z u))) = ((x*(y*z))*(T (a x y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*z)*j)) (Eq.symm (e12590 x y z u)))) (e16755 x y z u))
theorem e16757 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(y*z))*(T (a x y z) u)) = ((x*y)*(T z (a x y u))) :=
  (Eq.symm (e16754 (x*y) z x y u ((x*(y*z))*(T (a x y z) u)) (e16756 x y z u)))
theorem e16758 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(T (b (x*y) z) (a x y u))) = (z*(K u (b z (x*(y*(b (x*y) z)))))) :=
  (Eq.symm (e16753 x y z u ((x*y)*(T (b (x*y) z) (a x y u))) (e16757 x y (b (x*y) z) u)))
theorem e16759 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (b x (z*(u*(b (z*u) x)))))) = (z*(u*(T (b u (b z x)) (a z u y)))) :=
  (Eq.symm (e16750 z u x (a z u y) (x*(K y (b x (z*(u*(b (z*u) x)))))) (e16758 z u x y)))
theorem e16760 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y z (K u x))) = (u*(z*(T (b z (b u x)) (a u z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e16749 y x u z))) (e16759 x y u z))
theorem e16761 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(y*(T (b y (b x z)) (a x y u)))) = (T z (a x y u)) :=
  (Eq.symm (e15556 z u y x (x*(y*(T (b y (b x z)) (a x y u)))) (e16760 z u y x)))
theorem e16762 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T (b x y) (a z u x))) = (T y (a x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e15555 z (b x y) x u))) (e16761 x z y u))
theorem e16763 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((x*(K y z))*((T z y)*u))) = ((z*u)*(a x (K y z) ((T z y)*u))) :=
  (Eq.trans (e13205 x (K y z) ((T z y)*u)) (congrArg (fun j : X => (j*(a x (K y z) ((T z y)*u)))) (e5440 y z u)))
theorem e16764 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((x*(K y z))*((T z y)*u))) = ((z*u)*(a x y (K ((T z y)*u) z))) :=
  (Eq.trans (e16763 x y z u) (congrArg (fun j : X => ((z*u)*j)) (e16744 x y z ((T z y)*u))))
theorem e16765 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((x*(K y z))*((T z y)*u))) = ((z*u)*(a x y (K u z))) :=
  (Eq.trans (e16764 x y z u) (congrArg (fun j : X => ((z*u)*(a x y j))) (e14042 z y u)))
theorem e16766 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x ((x*(K y z))*((T z y)*u))) = w → (z*(T u (a x y z))) = w :=
  fun h1 => (e16754 z u x y z w (Eq.trans (Eq.symm (e16765 x y z u)) h1))
theorem e16767 [Identities X] (x y z u w : X) : (b (x*(K y z)) (x*((T y z)*u))) = w → (L (y*u) (K y z) x) = w :=
  fun h1 => (e12499 x (K y z) (y*u) w (Eq.trans (congrArg (fun j : X => (b (x*(K y z)) (x*j))) (e2577 y z u)) h1))
theorem e16768 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b x ((y*x)*z))) = (b x ((x*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e12831 x y z))) (e5228 x y ((y*x)*z))))
theorem e16769 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*y) x) ((x*y)*z)) = (b y ((y*x)*z)) :=
  (e12526 (b (s (x*y) x) ((x*y)*z)) ((K y x)*(b y ((x*y)*z))) (b y ((y*x)*z)) (e2903 x y ((x*y)*z)) (e16768 y x z))
theorem e16770 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x (K y z)) (((K z y)*x)*u)) = (b x ((x*(K z y))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (((K z y)*x)*u))) (e13399 z y x))) (e16769 (K z y) x u))
theorem e16771 [Identities X] (x y z u w : X) : ((K x (K y z))*(b z u)) = w → (b (T z (K x y)) u) = w :=
  fun h1 => (e14019 (K x y) z u w (Eq.trans (congrArg (fun j : X => (j*(b z u))) (e2589 x y z)) h1))
theorem e16772 [Identities X] (x y z u w : X) : ((b x y)*(K z (K u x))) = w → (b (T x (K z u)) y) = w :=
  fun h1 => (e16771 z u x y w (Eq.trans (e10988 z u x (b x y)) h1))
theorem e16773 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (K y (T z u)) u) = w → (L x (K y z) u) = w :=
  fun h1 => (e12851 x (K y z) u w (Eq.trans (congrArg (fun j : X => (L x j u)) (Eq.symm (e2558 y z u))) h1))
theorem e16774 [Identities X] (x y z u : X) : (b ((K x y)*z) (z*((K x (T y z))*u))) = (L u (K x (T y z)) z) :=
  (Eq.symm (Eq.trans (e30 u (K x (T y z)) z) (congrArg (fun j : X => (b j (z*((K x (T y z))*u)))) (e2557 z x y))))
theorem e16775 [Identities X] (x y z u : X) : (L ((K x (T y z))*u) (K y (T x z)) z) = (b ((K y x)*z) (z*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K y x)*z) (z*j))) (e14035 y x z u))) (e16774 y x z ((K x (T y z))*u))))
theorem e16776 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x (T y z))*u) (K y x) z) = (b ((K y x)*z) (z*u)) :=
  (e16773 ((K x (T y z))*u) y x z (b ((K y x)*z) (z*u)) (e16775 x y z u))
theorem e16777 [Identities X] (x y z u : X) : (b (T (K x y) z) u) = ((K (T y z) x)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e2558 x y z))) (e2524 x (T y z) u))
theorem e16778 [Identities X] (x y z u : X) : (L (b (T (K x y) z) u) (b ((K y x)*z) z) ((K y x)*z)) = (b z (((K y x)*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j u) (b ((K y x)*z) z) ((K y x)*z))) (e2554 y x z))) (e215 ((K y x)*z) z u))
theorem e16779 [Identities X] (x y z u : X) : (L (b (T (K x y) z) u) (T (K x y) z) ((K y x)*z)) = (b z (((K y x)*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (T (K x y) z) u) j ((K y x)*z))) (e2554 y x z))) (e16778 x y z u))
theorem e16780 [Identities X] (x y z u : X) : (L ((K (T x y) z)*u) (T (K z x) y) ((K x z)*y)) = (b y (((K x z)*y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (T (K z x) y) ((K x z)*y))) (e16777 z x y u))) (e16779 z x y u))
theorem e16781 [Identities X] (x y z u : X) : (L ((K x (T y z))*u) (T (K y x) z) ((K x y)*z)) = (b z (((K x y)*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (j*u) (T (K y x) z) ((K x y)*z))) (e2562 x z y))) (e16780 x z y u))
theorem e16782 [Identities X] (x y z u : X) : (L ((K x (T y z))*u) (K y (T x z)) ((K x y)*z)) = (b z (((K x y)*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((K x (T y z))*u) j ((K x y)*z))) (Eq.symm (e2558 y x z)))) (e16781 x y z u))
theorem e16783 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (a y (b z u) z)) = (x*(a x u (K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e15072 y z u x))) (e12602 x y (b z u) z)))
theorem e16784 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (a y (b z u) z)) = (T x (a y u z)) :=
  (Eq.symm (e12439 (T x (a y u z)) (x*(a x u (K z y))) (T x (a y (b z u) z)) (Eq.symm (e15535 x u z y)) (e16783 x y z u)))
theorem e16785 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y z) (K y u)) = (T x (a u z y)) :=
  (Eq.symm (e12439 (T x (a u z y)) (T x (a u (b y z) y)) (L x (b y z) (K y u)) (Eq.symm (e16784 x u y z)) (e13160 x (b y z) y u)))
theorem e16786 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y z) (K y u)) = (L x z (K y u)) :=
  (Eq.symm (e12439 (L x z (K y u)) (T x (a u z y)) (L x (b y z) (K y u)) (e13160 x z y u) (e16785 x y z u)))
theorem e16787 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (y*z) (K y u)) = (L x z (K y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (K y u))) (e9 y z))) (e16786 x y (y*z) u)))
theorem e16788 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (L x y z) y (K z u)) = w → (L x y (T z u)) = w :=
  fun h1 => (e15520 x y z u w (Eq.trans (e16787 (L x y z) z y u) h1))
theorem e16789 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (T z (K u w))) = (L x y z) :=
  (e16788 x y z (K u w) (L x y z) (e13177 (L x y z) y z u w))
theorem e16790 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y ((K z u)*w)) = (L x y (w*(K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e12464 (K z u) w))) (e16789 x y ((K z u)*w) z u)))
theorem e16791 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (L x (K y (T z u)) ((K w v5)*v6)) = (L x (K y z) (v6*(K w v5))) :=
  (Eq.symm (e12439 (L x (K y z) (v6*(K w v5))) (L x (K y z) ((K w v5)*v6)) (L x (K y (T z u)) ((K w v5)*v6)) (Eq.symm (e16790 x (K y z) w v5 v6)) (e16077 x y z u ((K w v5)*v6))))
theorem e16792 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x (T y z))*u) (K y x) (z*(K x y))) = (b z (((K x y)*z)*u)) :=
  (Eq.symm (e12526 (b z (((K x y)*z)*u)) (L ((K x (T y z))*u) (K y (T x z)) ((K x y)*z)) (L ((K x (T y z))*u) (K y x) (z*(K x y))) (Eq.symm (e16782 x y z u)) (e16791 ((K x (T y z))*u) y x z x y z)))
theorem e16793 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y z) y (K z u)) = (L x y (T z u)) :=
  (Eq.symm (e15520 x y z u (L (L x y z) y (K z u)) (e16787 (L x y z) z y u)))
theorem e16794 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (T z u)) = (L w y (K z u)) → (L x y z) = w :=
  fun h1 => (e12492 (L x y z) y (K z u) w (Eq.trans (e16793 x y z u) h1))
theorem e16795 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (T z (K u w))) = v5 → (L x y z) = v5 :=
  fun h1 => (e16794 x y z (K u w) v5 (Eq.trans h1 (Eq.symm (e13177 v5 y z u w))))
theorem e16796 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y ((K z u)*w)) = v5 → (L x y (w*(K z u))) = v5 :=
  fun h1 => (e16795 x y (w*(K z u)) u z v5 (Eq.trans (congrArg (fun j : X => (L x y j)) (e3616 w z u)) h1))
theorem e16797 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(K y z))*u) ((K y z)*u)) = (L x (K y z) u) :=
  (e12526 (s ((x*(K y z))*u) ((K y z)*u)) (R x (K y z) u) (L x (K y z) u) (Eq.symm (e48 x (K y z) u)) (e14101 x y z u))
theorem e16798 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(K y z))*((K z y)*u)) u) = (L x (K y z) ((K z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*(K y z))*((K z y)*u)) j)) (e2615 y z u))) (e16797 x y z ((K z y)*u)))
theorem e16799 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(y*(K z u))) = (x*(K z (L u x (b y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e14980 z u x y)))) (e14663 x z u y)))
theorem e16800 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (L (T z u) x (b u x)))) = ((s x u)*((K y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x u)*j)) (e2557 u y z))) (e16799 x u y (T z u))))
theorem e16801 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L y z (b ((K u w)*v5) v6))) = (K x (L y z (b v5 v6))) :=
  (e12526 (K x (L y z (b ((K u w)*v5) v6))) (K x (L y z ((K (1:X) (1:X))*(b ((K u w)*v5) v6)))) (K x (L y z (b v5 v6))) (Eq.symm (e14616 x y z (1:X) (1:X) (b ((K u w)*v5) v6))) (e14600 x y z (1:X) (1:X) u w v5 v6))
theorem e16802 [Identities X] (x y z : X) : (T x (b (K y x) z)) = (T x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e2524 y x z)))) (e2706 x y z))
theorem e16803 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (L (T z (b (K y z) u)) x (b (b (K y z) u) x)))) = ((s x (b (K y z) u))*u) :=
  (Eq.symm (e12439 ((s x (b (K y z) u))*u) ((s x (b (K y z) u))*((K y z)*(b (K y z) u))) (x*(K y (L (T z (b (K y z) u)) x (b (b (K y z) u) x)))) (Eq.symm (e637 (s x (b (K y z) u)) (K y z) u)) (e16800 x y z (b (K y z) u))))
theorem e16804 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (L (T z u) x (b (b (K y z) u) x)))) = ((s x (b (K y z) u))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K y (L j x (b (b (K y z) u) x))))) (e16802 z y u))) (e16803 x y z u))
theorem e16805 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (L (T z u) x (b ((K z y)*u) x)))) = ((s x (b (K y z) u))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K y (L (T z u) x (b j x))))) (e2524 y z u))) (e16804 x y z u))
theorem e16806 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (L (T z u) x (b u x)))) = ((s x (b (K y z) u))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e16801 y (T z u) x z y u x))) (e16805 x y z u))
theorem e16807 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (b (K y z) u))*u) = ((s x u)*((K y z)*u)) :=
  (Eq.symm (e12526 ((s x u)*((K y z)*u)) (x*(K y (L (T z u) x (b u x)))) ((s x (b (K y z) u))*u) (Eq.symm (e16800 x y z u)) (e16806 x y z u)))
theorem e16808 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x ((K y z)*u))*u) = ((s x u)*((K z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*u)) (e2524 z y u))) (e16807 x z y u))
theorem e16809 [Identities X] [FlexibleAll X] (x y z u : X) : ((s ((x*(K y z))*u) u)*((K z y)*u)) = ((L x (K y z) u)*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e16797 x y z u))) (e16808 ((x*(K y z))*u) y z u)))
theorem e16810 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x (K y z) u)*u) = ((x*(K y z))*((K z y)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z y)*u))) (e15 (x*(K y z)) u))) (e16809 x y z u)))
theorem e16811 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(K y z))*((K z y)*u)) u) = (L x (K y z) u) :=
  (e19 (L x (K y z) u) u ((x*(K y z))*((K z y)*u)) (e16810 x y z u))
theorem e16812 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) ((K z y)*u)) = (L x (K y z) u) :=
  (e12526 (L x (K y z) ((K z y)*u)) (s ((x*(K y z))*((K z y)*u)) u) (L x (K y z) u) (Eq.symm (e16798 x y z u)) (e16811 x y z u))
theorem e16813 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) (u*(K z y))) = (L x (K y z) u) :=
  (e16796 x (K y z) z y u (L x (K y z) u) (e16812 x y z u))
theorem e16814 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x (T y z))*u) (K y x) z) = (b z (((K x y)*z)*u)) :=
  (Eq.symm (e12526 (b z (((K x y)*z)*u)) (L ((K x (T y z))*u) (K y x) (z*(K x y))) (L ((K x (T y z))*u) (K y x) z) (Eq.symm (e16792 x y z u)) (e16813 ((K x (T y z))*u) y x z)))
theorem e16815 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K x y)*z) (z*u)) = (b z (((K y x)*z)*u)) :=
  (e12526 (b ((K x y)*z) (z*u)) (L ((K y (T x z))*u) (K x y) z) (b z (((K y x)*z)*u)) (Eq.symm (e16776 y x z u)) (e16814 y x z u))
theorem e16816 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (((K y z)*x)*u))*(K z (K y x))) = (b (x*(K z y)) (x*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (K y x)))) (e16815 z y x u))) (e14221 z y x (x*u)))
theorem e16817 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x (K y z)) (((K z y)*x)*u)) = (b (x*(K y z)) (x*u)) :=
  (e16772 x (((K z y)*x)*u) y z (b (x*(K y z)) (x*u)) (e16816 x z y u))
theorem e16818 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(K y z)) (x*u)) = (b x ((x*(K z y))*u)) :=
  (Eq.symm (e12526 (b x ((x*(K z y))*u)) (b (T x (K y z)) (((K z y)*x)*u)) (b (x*(K y z)) (x*u)) (Eq.symm (e16770 x y z u)) (e16817 x y z u)))
theorem e16819 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((x*(K y z))*((T z y)*u))) = (L (z*u) (K z y) x) :=
  (Eq.symm (e16767 x z y u (b x ((x*(K y z))*((T z y)*u))) (e16818 x z y ((T z y)*u))))
theorem e16820 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*y) (K x z) u) = (x*(T y (a u z x))) :=
  (Eq.symm (e16766 u z x y (L (x*y) (K x z) u) (e16819 u z x y)))
theorem e16821 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(b x y)) (K x z) u) = (T y (a x u z)) :=
  (Eq.symm (e12439 (T y (a x u z)) (x*(T (b x y) (a u z x))) (L (x*(b x y)) (K x z) u) (Eq.symm (e16762 x y u z)) (e16820 x (b x y) z u)))
theorem e16822 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) u) = (T x (a y u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K y z) u)) (e3 y x))) (e16821 y x z u))
theorem e16823 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) u) = (L x z (K y u)) :=
  (Eq.symm (e12439 (L x z (K y u)) (T x (a y u z)) (L x (K y z) u) (e15531 x z y u) (e16822 x y z u)))
theorem e16824 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) u) = (L x y (K u z)) :=
  (Eq.symm (e12439 (L x y (K u z)) (T x (a y u z)) (L x (K y z) u) (e15515 x y u z) (e16822 x y z u)))
theorem e16825 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z (u*y))) = (L x (K y u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e12723 y u))) (e16824 x y (u*y) z)))
theorem e16826 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (K y z) (u*z)) = (L x (K z u) y) :=
  (e12526 (L x (K y z) (u*z)) (L x z (K y (u*z))) (L x (K z u) y) (e16823 x y z (u*z)) (e16825 x z y u))
theorem e16827 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y (K z u))*(x*w)) = v5 → ((T x (a u y z))*w) = v5 :=
  fun h1 => (e13392 u y x z w v5 (Eq.trans (congrArg (fun j : X => (j*(x*w))) (Eq.symm (e9066 x y z u))) h1))
theorem e16828 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*y)*(a x z (K u w))) = v5 → ((T x (a w z u))*y) = v5 :=
  fun h1 => (e16827 x z u w y v5 (Eq.trans (e13394 x z u w (x*y)) h1))
theorem e16829 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*((K y z)*u))*(a x y (K u z))) = ((x*(K y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((K y z)*u))*j)) (e16744 x y z u))) (e4587 x (K y z) u))
theorem e16830 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (a y z u))*((K z y)*u)) = ((x*(K z y))*u) :=
  (e16828 x ((K z y)*u) z u y ((x*(K z y))*u) (e16829 x z y u))
theorem e16831 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x (K y z) u)*((K u y)*z)) = ((x*(K u y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K u y)*z))) (Eq.symm (e16822 x y z u)))) (e16830 x y u z))
theorem e16832 [Identities X] (x y z u : X) : (b ((R x (K y z) (u*z))*((K y z)*u)) ((x*(K y z))*(u*z))) = (L z ((K y z)*u) (R x (K y z) (u*z))) :=
  (Eq.trans (e8121 x (K y z) u z) (congrArg (fun j : X => (L j ((K y z)*u) (R x (K y z) (u*z)))) (e3461 z u y)))
theorem e16833 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x (K y z) (u*z))*((K y z)*u)) ((x*(K y z))*(u*z))) = (L z ((K y z)*u) (R x (K y z) (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*((K y z)*u)) ((x*(K y z))*(u*z)))) (e14101 x y z (u*z)))) (e16832 x y z u))
theorem e16834 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x (K y z) (u*z))*((K y z)*u)) ((x*(K y z))*(u*z))) = (L z ((K y z)*u) (L x (K y z) (u*z))) :=
  (Eq.trans (e16833 x y z u) (congrArg (fun j : X => (L z ((K y z)*u) j)) (e14101 x y z (u*z))))
theorem e16835 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x (K y z) u)*((K u y)*z)) ((x*(K u y))*(z*y))) = (L y ((K u y)*z) (L x (K u y) (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*((K u y)*z)) ((x*(K u y))*(z*y)))) (e16826 x u y z))) (e16834 x u y z))
theorem e16836 [Identities X] [FlexibleAll X] (x y z u : X) : (L x ((K y x)*z) (L u (K y x) (z*x))) = (b ((u*(K y x))*z) ((u*(K y x))*(z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((u*(K y x))*(z*x)))) (e16831 u x z y))) (e16835 u x z y)))
theorem e16837 [Identities X] [FlexibleAll X] (x y z u : X) : (L x ((K y x)*z) (L u (K y x) (z*x))) = (L x z (u*(K y x))) :=
  (Eq.symm (e12439 (L x z (u*(K y x))) (b ((u*(K y x))*z) ((u*(K y x))*(z*x))) (L x ((K y x)*z) (L u (K y x) (z*x))) (e30 x z (u*(K y x))) (e16836 x y z u)))
theorem e16838 [Identities X] [FlexibleAll X] (x y z u : X) : (L x ((K y x)*z) (L u (K x z) y)) = (L x z (u*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x ((K y x)*z) j)) (e16826 u y x z))) (e16837 x y z u))
theorem e16839 [Identities X] [FlexibleAll X] (x y z u : X) : (L x ((K y x)*z) (L u z (K x y))) = (L x z (u*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x ((K y x)*z) j)) (e16823 u x z y))) (e16838 x y z u))
theorem e16840 [Identities X] [FlexibleAll X] (x y z u : X) : (L x ((K y x)*z) u) = (L x z (u*(K y x))) :=
  (e12526 (L x ((K y x)*z) u) (L x ((K y x)*z) (L u z (K x y))) (L x z (u*(K y x))) (Eq.symm (e15530 x ((K y x)*z) u z y)) (e16839 x y z u))
theorem e16841 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (z*(K u x))) = (L x y z) :=
  (Eq.symm (e12526 (L x y z) (L x ((K u x)*y) z) (L x y (z*(K u x))) (Eq.symm (e12570 x u y z)) (e16840 x u y z)))
theorem e16842 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (b z (T u x))) = (L x y (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e2925 z u x))) (e16841 x y (b z u) (b x (s x (b (b z u) (b z (1:X)))))))
theorem e16843 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (b z (s u x))) = (L x y (b z (b x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y (b z j))) (e43 u x))) (e16842 x y z (s u x))))
theorem e16844 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b (y*x) z)) = (b ((s z (y*x))*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (b (y*x) z))) (e9 y x))) (e12546 y (y*x) z))

end AimBound.Cert
