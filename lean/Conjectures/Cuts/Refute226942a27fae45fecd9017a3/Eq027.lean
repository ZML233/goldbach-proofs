import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq026

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:4160. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e15366 [Identities X] (x y z u : X) : (T x (T (b y (s y z)) u)) = (T x (T (b z (1:X)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T (b j (1:X)) u))) (e97 y z))) (e15365 x (s y z) y u)))
theorem e15367 [Identities X] (x y z u w : X) : (T x (T (b (s y z) (K z (T u y))) w)) = (T x (T (b (s y (T z u)) (1:X)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T (b (s y z) j) w))) (e15362 y z u))) (e15366 x (s y z) (s y (T z u)) w))
theorem e15368 [Identities X] (x y z u w : X) : (b x ((K y (K z u))*w)) = ((K z (K y u))*(b x w)) :=
  (Eq.symm (e12439 ((K z (K y u))*(b x w)) ((b x w)*(K y (K z u))) (b x ((K y (K z u))*w)) (e11724 z y u (b x w)) (e13346 x y z u w)))
theorem e15369 [Identities X] (x y z u : X) : ((K x (K y z))*(b u (K y z))) = (b u (K y (T z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b u j)) (e10997 y x z))) (e15368 u y x z (K y z))))
theorem e15370 [Identities X] (x y z u w : X) : (K (b x (K y (T z u))) w) = (K (b x (K y z)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e15369 u y z x))) (e14576 u y z (b x (K y z)) w))
theorem e15371 [Identities X] (x y z u w v5 : X) : (K x (y*(b z (K u (T w v5))))) = (K x (y*(b z (K u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e15369 v5 u w z))) (e14313 x y v5 u w (b z (K u w))))
theorem e15372 [Identities X] (x y z u w v5 : X) : (T x (y*(b z (K u (T w v5))))) = (x*(K x (y*(b z (K u w))))) :=
  (Eq.trans (e2349 x (y*(b z (K u (T w v5))))) (congrArg (fun j : X => (x*j)) (e15371 x y z u w v5)))
theorem e15373 [Identities X] (x y z u w v5 : X) : (T x (y*(b z (K u (T w v5))))) = (T x (y*(b z (K u w)))) :=
  (Eq.symm (e12439 (T x (y*(b z (K u w)))) (x*(K x (y*(b z (K u w))))) (T x (y*(b z (K u (T w v5))))) (e2349 x (y*(b z (K u w)))) (e15372 x y z u w v5)))
theorem e15374 [Identities X] (x y z u w v5 : X) : (T x ((K (b y (K z (T u w))) v5)*(b y (K z u)))) = (T x (T (b y (K z (T u w))) v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e2563 (b y (K z (T u w))) v5)))) (e15373 x (K (b y (K z (T u w))) v5) y z u w)))
theorem e15375 [Identities X] (x y z u w v5 : X) : (T x (T (b y (K z (T u w))) v5)) = (T x ((K (b y (K z u)) v5)*(b y (K z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*(b y (K z u))))) (e15370 y z u w v5))) (e15374 x y z u w v5)))
theorem e15376 [Identities X] (x y z u w v5 : X) : (T x (T (b y (K z (T u w))) v5)) = (T x (T (b y (K z u)) v5)) :=
  (Eq.trans (e15375 x y z u w v5) (congrArg (fun j : X => (T x j)) (Eq.symm (e2563 (b y (K z u)) v5))))
theorem e15377 [Identities X] (x y z u w : X) : (T x (T (b (s y (T z u)) (1:X)) w)) = (T x (T (b (s y z) (K z u)) w)) :=
  (e12526 (T x (T (b (s y (T z u)) (1:X)) w)) (T x (T (b (s y z) (K z (T u y))) w)) (T x (T (b (s y z) (K z u)) w)) (Eq.symm (e15367 x y z u w)) (e15376 x (s y z) z u y w))
theorem e15378 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (T (b (s y (T z (K u w))) (1:X)) v5)) = (T x (T (b (s y z) (1:X)) v5)) :=
  (Eq.symm (e12439 (T x (T (b (s y z) (1:X)) v5)) (T x (T (b (s y z) (K z (K u w))) v5)) (T x (T (b (s y (T z (K u w))) (1:X)) v5)) (Eq.symm (e15347 x (s y z) z u w v5)) (e15377 x y z (K u w) v5)))
theorem e15379 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(b z (K y u)))) = (T x (s (T y u) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j z))) (Eq.symm (e2563 y u)))) (e13948 x y u y z)))
theorem e15380 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (T x (y*(b z (K y u)))) (K w (s (T y u) z))) = (T x (T (y*(b z (K y u))) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (y*(b z (K y u)))) j)) (e15162 w y z u))) (e4747 x (y*(b z (K y u))) w))
theorem e15381 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (T x (s (T y z) u)) (K w (s (T y z) u))) = (T x (T (y*(b u (K y z))) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K w (s (T y z) u)))) (e15379 x y u z))) (e15380 x y u z w))
theorem e15382 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (T (y*(b z (K y u))) w)) = (T x (T (s (T y u) z) w)) :=
  (Eq.symm (e12526 (T x (T (s (T y u) z) w)) (T (T x (s (T y u) z)) (K w (s (T y u) z))) (T x (T (y*(b z (K y u))) w)) (Eq.symm (e4747 x (s (T y u) z) w)) (e15381 x y u z w)))
theorem e15383 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (K y z)) (K z y)) = ((K y z)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z y))) (e13812 x y z))) (e3616 (b x (1:X)) y z))
theorem e15384 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((K y z)*(b u (1:X)))) = (T x (b u (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e15383 u y z))) (e11788 x (b u (K y z)) z y))
theorem e15385 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b z (K u (K w v5))))) = (K x (s y z)) :=
  (Eq.symm (e13826 x (s y z) u w v5 (K x (y*(b z (K u (K w v5))))) (e14194 x y z u (K w v5))))
theorem e15386 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (z*(T u (K w v5))))) = (K x (s y (z*u))) :=
  (Eq.symm (e12526 (K x (s y (z*u))) (K x (y*(b (z*(T u (K w v5))) (K u (K w v5))))) (K x (s y (z*(T u (K w v5))))) (Eq.symm (e13374 x y z u (K w v5))) (e15385 x y (z*(T u (K w v5))) u w v5)))
theorem e15387 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (s y (z*(T u (K w v5))))) = (x*(K x (s y (z*u)))) :=
  (Eq.trans (e2349 x (s y (z*(T u (K w v5))))) (congrArg (fun j : X => (x*j)) (e15386 x y z u w v5)))
theorem e15388 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (s y (z*(T u (K w v5))))) = (T x (s y (z*u))) :=
  (Eq.symm (e12439 (T x (s y (z*u))) (x*(K x (s y (z*u)))) (T x (s y (z*(T u (K w v5))))) (e2349 x (s y (z*u))) (e15387 x y z u w v5)))
theorem e15389 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (s y (z*((K u w)*(b v5 (1:X)))))) = (T x (s y (z*(b v5 (K u w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s y (z*j)))) (e15383 v5 u w))) (e15388 x y z (b v5 (K u w)) w u))
theorem e15390 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(T (s z u) z))) = (T x (y*(b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e15337 u z (1:X)))) (e10335 x y (b u z) (1:X)))
theorem e15391 [Identities X] (x y z u w : X) : (T x (y*(T z (K u w)))) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2442 y z (K u w)))) (e10932 x (y*z) z u w))
theorem e15392 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (y*(s (K z u) w))) = (T x (y*(b w (K z u)))) :=
  (Eq.symm (e12526 (T x (y*(b w (K z u)))) (T x (y*(T (s (K z u) w) (K z u)))) (T x (y*(s (K z u) w))) (Eq.symm (e15390 x y (K z u) w)) (e15391 x y (s (K z u) w) z u)))
theorem e15393 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s y ((K z u)*w))) = (T x (y*(s (K u z) w))) :=
  (e12439 (T x (s y ((K z u)*w))) (T x (y*(b w (K u z)))) (T x (y*(s (K u z) w))) (e13925 x y z u w) (e15392 x y u z w))
theorem e15394 [Identities X] [FlexibleAll X] (x y z : X) : (b x (K y (T z x))) = (s (K y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e2594 y z x))) (e12875 (K y (T z x)) x)))
theorem e15395 [Identities X] (x y z u w v5 v6 : X) : (T x (y*(b z (K u (T w v5))))) = v6 → (T x (y*(b z (K u w)))) = v6 :=
  fun h1 => (e12992 x (y*(b z (K u w))) v6 (Eq.trans (Eq.symm (e15372 x y z u w v5)) h1))
theorem e15396 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (y*(s (K z u) w))) = v5 → (T x (y*(b w (K z u)))) = v5 :=
  fun h1 => (e15395 x y w z u w v5 (Eq.trans (congrArg (fun j : X => (T x (y*j))) (e15394 w z u)) h1))
theorem e15397 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (s y ((K z u)*w))) = v5 → (T x (y*(b w (K u z)))) = v5 :=
  fun h1 => (e15396 x y u z w v5 (Eq.trans (Eq.symm (e15393 x y z u w)) h1))
theorem e15398 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (s ((K y z)*u) w)) = v5 → (T x (u*(b w (K y z)))) = v5 :=
  fun h1 => (e15397 x u z y w v5 (Eq.trans (Eq.symm (e13947 x y z u w)) h1))
theorem e15399 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (T x (K y z)) ((K u w)*(b z y))) = v5 → (T x (y*(b z (K u w)))) = v5 :=
  fun h1 => (e15398 x u w y z v5 (Eq.trans (Eq.symm (e14110 x y z u w)) h1))
theorem e15400 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(K z (L (T y u) u x))) = (x*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((K y z)*u))*j)) (e3793 z (T y u) u x))) (e3951 x y z u))
theorem e15401 [Identities X] (x y z u w v5 : X) : (T x (K y (z*((K u w)*v5)))) = (T x (K y (z*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K y j))) (e15400 z u w v5))) (e13875 x y (z*((K u w)*v5)) w (L (T u v5) v5 z))))
theorem e15402 [Identities X] (x y z u w v5 : X) : (T (T x (K y (z*u))) (b (z*((K w v5)*u)) y)) = (T x (s y (z*((K w v5)*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (z*((K w v5)*u)) y))) (e15401 x y z w v5 u))) (e10726 x y (z*((K w v5)*u))))
theorem e15403 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((K (L y z u) w)*(b (u*z) v5))) = (T x (b (u*(z*(K w y))) v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j v5))) (e12559 u z w y))) (e14107 x (u*z) w (L y z u) v5)))
theorem e15404 [Identities X] (x y z u : X) : (R (K x y) z u) = (K (L x z u) y) :=
  (Eq.symm (e12439 (K (L x z u) y) (L (K x y) z u) (R (K x y) z u) (Eq.symm (e13558 x y z u)) (e10255 x y z u)))
theorem e15405 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((K (L y z u) w)*v5)) = (T x ((K y w)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*v5))) (e15404 y w z u))) (e13586 x y w z u v5))
theorem e15406 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (b (y*(z*(K u w))) v5)) = (T x ((K w u)*(b (y*z) v5))) :=
  (e12526 (T x (b (y*(z*(K u w))) v5)) (T x ((K (L w z y) u)*(b (y*z) v5))) (T x ((K w u)*(b (y*z) v5))) (Eq.symm (e15403 x w z y u v5)) (e15405 x w z y u (b (y*z) v5)))
theorem e15407 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (y*((K z u)*w)) v5)) = (K x ((K u z)*(b (y*w) v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K u z)*(b (y*j) v5)))) (e2615 z u w))) (e14571 x u z y (K z u) w v5)))
theorem e15408 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (y*((K z u)*w)) v5)) = (K x (b (y*(w*(K z u))) v5)) :=
  (Eq.symm (e12439 (K x (b (y*(w*(K z u))) v5)) (K x ((K u z)*(b (y*w) v5))) (K x (b (y*((K z u)*w)) v5)) (e14583 x y w z u v5) (e15407 x y z u w v5)))
theorem e15409 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*(K x (b (y*(z*(K u w))) v5))) = (T x (b (y*((K u w)*z)) v5)) :=
  (Eq.symm (Eq.trans (e2349 x (b (y*((K u w)*z)) v5)) (congrArg (fun j : X => (x*j)) (e15408 x y u w z v5))))
theorem e15410 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (b (y*((K z u)*w)) v5)) = (T x (b (y*(w*(K z u))) v5)) :=
  (Eq.symm (e12992 x (b (y*(w*(K z u))) v5) (T x (b (y*((K z u)*w)) v5)) (e15409 x y w z u v5)))
theorem e15411 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (b (y*((K z u)*w)) v5)) = (T x ((K u z)*(b (y*w) v5))) :=
  (Eq.symm (e12439 (T x ((K u z)*(b (y*w) v5))) (T x (b (y*(w*(K z u))) v5)) (T x (b (y*((K z u)*w)) v5)) (Eq.symm (e15406 x y w z u v5)) (e15410 x y z u w v5)))
theorem e15412 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (T x (K y (z*u))) ((K w v5)*(b (z*u) y))) = (T x (s y (z*((K v5 w)*u)))) :=
  (Eq.symm (e12526 (T x (s y (z*((K v5 w)*u)))) (T (T x (K y (z*u))) (b (z*((K v5 w)*u)) y)) (T (T x (K y (z*u))) ((K w v5)*(b (z*u) y))) (Eq.symm (e15402 x y z u v5 w)) (e15411 (T x (K y (z*u))) z v5 w u y)))
theorem e15413 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (s y (z*((K u w)*v5)))) = (T x (y*(b (z*v5) (K w u)))) :=
  (Eq.symm (e15399 x y (z*v5) w u (T x (s y (z*((K u w)*v5)))) (e15412 x y z v5 w u)))
theorem e15414 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (y*(b (z*(b u (1:X))) (K w v5)))) = (T x (s y (z*(b u (K v5 w))))) :=
  (Eq.symm (e12526 (T x (s y (z*(b u (K v5 w))))) (T x (s y (z*((K v5 w)*(b u (1:X)))))) (T x (y*(b (z*(b u (1:X))) (K w v5)))) (Eq.symm (e15389 x y z v5 w u)) (e15413 x y z v5 w (b u (1:X)))))
theorem e15415 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((T y ((K z u)*w))*(b (y*w) (K u z)))) = (T x (s y (((K z u)*w)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4907 y ((K z u)*w)))) (e15413 x (T y ((K z u)*w)) y z u w)))
theorem e15416 [Identities X] (x y z u w v5 : X) : (T x (K y (z*(u*(K w v5))))) = (T x (K y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K y j))) (e12559 z u w v5))) (e13875 x y (z*u) w (L v5 u z)))
theorem e15417 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (T x (K y (z*(u*(K w v5))))) (b (((K w v5)*z)*u) y)) = (T x (s y (((K w v5)*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) (b (((K w v5)*z)*u) y))) (e13846 y w v5 z u))) (e10726 x y (((K w v5)*z)*u)))
theorem e15418 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (T x (K y (z*u))) (b (((K w v5)*z)*u) y)) = (T x (s y (((K w v5)*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (((K w v5)*z)*u) y))) (e15416 x y z u w v5))) (e15417 x y z u w v5))
theorem e15419 [Identities X] (x y z u : X) : (K x (L y (x*z) u)) = (K (L x z u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x j u) y)) (e9 x z))) (e3791 x (x*z) u y)))
theorem e15420 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(K (L z u w) v5))) = v6 → (K x ((K z v5)*y)) = v6 :=
  fun h1 => (e14286 x y z v5 (z*u) w v6 (Eq.trans (congrArg (fun j : X => (K x (y*j))) (e15419 z v5 u w)) h1))
theorem e15421 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b ((K y z)*u) w)) = v5 → (K x ((b u w)*(K z y))) = v5 :=
  fun h1 => (e14217 x z y (b u w) v5 (Eq.trans (Eq.symm (e14223 x y z u w)) h1))
theorem e15422 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (K x (b ((K y (L z u (w*(K v5 v6))))*(u*w)) v7)) = (K x ((K v5 v6)*(b (((K y z)*u)*(w*(K v5 v6))) v7))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K v5 v6)*(b j v7)))) (e13663 y z u (w*(K v5 v6))))) (e14569 x v5 v6 (K y (L z u (w*(K v5 v6)))) u w v7)))
theorem e15423 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (K x (b ((K y (L z u (w*(K v5 v6))))*(u*w)) v7)) = (K x (b (((K y z)*u)*w) v7)) :=
  (Eq.symm (e12439 (K x (b (((K y z)*u)*w) v7)) (K x ((K v5 v6)*(b (((K y z)*u)*(w*(K v5 v6))) v7))) (K x (b ((K y (L z u (w*(K v5 v6))))*(u*w)) v7)) (Eq.symm (e14567 x v5 v6 ((K y z)*u) w v7)) (e15422 x y z u w v5 v6 v7)))
theorem e15424 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (K x ((b (y*z) u)*(K (L w y (z*(K v5 v6))) v7))) = (K x (b (((K v7 w)*y)*z) u)) :=
  (e15421 x v7 (L w y (z*(K v5 v6))) (y*z) u (K x (b (((K v7 w)*y)*z) u)) (e15423 x v7 w y z v5 v6 u))
theorem e15425 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b (((K y z)*u)*w) v5)) = (K x ((K z y)*(b (u*w) v5))) :=
  (Eq.symm (e15420 x (b (u*w) v5) z u (w*(K (1:X) (1:X))) y (K x (b (((K y z)*u)*w) v5)) (e15424 x u w v5 z (1:X) (1:X) y)))
theorem e15426 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*(K x ((K y z)*(b (u*w) v5)))) = (T x (b (((K z y)*u)*w) v5)) :=
  (Eq.symm (Eq.trans (e2349 x (b (((K z y)*u)*w) v5)) (congrArg (fun j : X => (x*j)) (e15425 x z y u w v5))))
theorem e15427 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (b (((K y z)*u)*w) v5)) = (T x ((K z y)*(b (u*w) v5))) :=
  (Eq.symm (e12992 x ((K z y)*(b (u*w) v5)) (T x (b (((K y z)*u)*w) v5)) (e15426 x z y u w v5)))
theorem e15428 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (T x (K y (z*u))) ((K w v5)*(b (z*u) y))) = (T x (s y (((K v5 w)*z)*u))) :=
  (Eq.symm (e12526 (T x (s y (((K v5 w)*z)*u))) (T (T x (K y (z*u))) (b (((K v5 w)*z)*u) y)) (T (T x (K y (z*u))) ((K w v5)*(b (z*u) y))) (Eq.symm (e15418 x y z u v5 w)) (e15427 (T x (K y (z*u))) v5 w z u y)))
theorem e15429 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (s y (((K z u)*w)*v5))) = (T x (y*(b (w*v5) (K u z)))) :=
  (Eq.symm (e15399 x y (w*v5) u z (T x (s y (((K z u)*w)*v5))) (e15428 x y w v5 u z)))
theorem e15430 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((T y ((K z u)*w))*(b (y*w) (K u z)))) = (T x (y*(b (w*y) (K u z)))) :=
  (e12526 (T x ((T y ((K z u)*w))*(b (y*w) (K u z)))) (T x (s y (((K z u)*w)*y))) (T x (y*(b (w*y) (K u z)))) (e15415 x y z u w) (e15429 x y z u w y))
theorem e15431 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((T y (b z (K u w)))*(b (y*(b z (1:X))) (K w u)))) = (T x (y*(b ((b z (1:X))*y) (K w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*(b (y*(b z (1:X))) (K w u))))) (e15384 y u w z))) (e15430 x y u w (b z (1:X))))
theorem e15432 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s (T y (b z (K u w))) (y*(b z (K u w))))) = (T x (y*(b ((b z (1:X))*y) (K w u)))) :=
  (e12526 (T x (s (T y (b z (K u w))) (y*(b z (K u w))))) (T x ((T y (b z (K u w)))*(b (y*(b z (1:X))) (K w u)))) (T x (y*(b ((b z (1:X))*y) (K w u)))) (Eq.symm (e15414 x (T y (b z (K u w))) y z w u)) (e15431 x y z u w))
theorem e15433 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (y*(b ((b z (1:X))*y) (K u w)))) = (T x (s y ((b z (K w u))*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4907 y (b z (K w u))))) (e15432 x y z w u)))
theorem e15434 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s y ((b (b z (1:X)) (K u w))*y))) = (T x (y*(b (z*y) (K w u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(b (j*y) (K w u))))) (e12437 z))) (e15433 x y (b z (1:X)) w u)))
theorem e15435 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b (b y (1:X)) (K z u)) (1:X))) = (T x (w*(b (y*w) (K u z)))) :=
  (e12526 (T x (b (b (b y (1:X)) (K z u)) (1:X))) (T x (s w ((b (b y (1:X)) (K z u))*w))) (T x (w*(b (y*w) (K u z)))) (Eq.symm (e3577 x w (b (b y (1:X)) (K z u)))) (e15434 x w y z u))
theorem e15436 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (y*(b (z*y) (K u w)))) = (T x ((K u w)*(b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13367 (b z (1:X)) w u))) (e15435 x z w u y)))
theorem e15437 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (y*(b (z*y) (K u w)))) = (T x (b z (K u w))) :=
  (Eq.symm (e12439 (T x (b z (K u w))) (T x ((K u w)*(b z (1:X)))) (T x (y*(b (z*y) (K u w)))) (Eq.symm (e15384 x u w z)) (e15436 x y z u w)))
theorem e15438 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (s y z) (K u w))) = (T x (z*(b y (K u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (z*(b j (K u w))))) (e17 y z))) (e15437 x z (s y z) u w)))
theorem e15439 [Identities X] (x y z u w : X) : (K x (b ((K y z)*u) (1:X))) = w → (K x (b u (K z y))) = w :=
  fun h1 => (e14535 x (K z y) u w (Eq.trans (congrArg (fun j : X => (K x (b j (1:X)))) (e2524 z y u)) h1))
theorem e15440 [Identities X] (x y z u : X) : (x*(K y (L z (b u x) u))) = (u*((b u x)*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3793 y z (b u x) u))) (e217 x (K y z) u))
theorem e15441 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (L z x u))) = (u*((b u x)*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e13554 y z u x))) (e15440 x y z u))
theorem e15442 (x y z : X) : (T x y) = z → (s (y*z) y) = x :=
  fun h1 => (e12483 (s (y*z) y) y x (Eq.trans (e53 y z) (Eq.symm h1)))
theorem e15443 [Identities X] (x y z u : X) : (s (x*((b x y)*(K z u))) x) = ((K z (T u y))*(s y x)) :=
  (e15442 ((K z (T u y))*(s y x)) x ((b x y)*(K z u)) (e13890 z u y x))
theorem e15444 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(K y (L z x u))) u) = ((K y (T z x))*(s x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j u)) (Eq.symm (e15441 x y z u)))) (e15443 u x y z))
theorem e15445 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((K x (L y z u))*z) u) = ((K x (T (T y z) z))*(s z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j u)) (e5071 z x y z u))) (e15444 z x (T y z) u))
theorem e15446 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((K x (L y z u))*z) u) = ((K x y)*(s z u)) :=
  (Eq.trans (e15445 x y z u) (congrArg (fun j : X => (j*(s z u))) (e3181 x y z)))
theorem e15447 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y ((K z (L u w y))*w))) = (K x (b ((K z u)*(s w y)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e15446 z u w y))) (e2834 x ((K z (L u w y))*w) y)))
theorem e15448 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z (K (L u z y) w)))) = (K x (b ((K w u)*(s z y)) (1:X))) :=
  (e12526 (K x (y*(b z (K (L u z y) w)))) (K x (s y ((K w (L u z y))*z))) (K x (b ((K w u)*(s z y)) (1:X))) (Eq.symm (e13371 x y w (L u z y) z)) (e15447 x y w u z))
theorem e15449 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*((a z u (K w v5))*v6))) = (K x (y*v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e13394 z u w v5 v6)))) (e13833 x y v6 z u w v5))
theorem e15450 [Identities X] [FlexibleAll X] (x y z : X) : (s x y) = (x*(s z x)) → (s x z) = y :=
  fun h1 => (e12518 x (s x z) y (Eq.trans (e13231 x z) (Eq.symm h1)))
theorem e15451 [Identities X] [FlexibleAll X] (x y : X) : (s (L x y (b y (1:X))) (b y (1:X))) = (x*y) :=
  (e19 (x*y) (b y (1:X)) (L x y (b y (1:X))) (e12698 x y))
theorem e15452 [Identities X] [FlexibleAll X] (x y z : X) : (s (K x y) (b z (1:X))) = ((K x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b z (1:X)))) (e9068 x y z))) (e15451 (K x y) z))
theorem e15453 [Identities X] [FlexibleAll X] (x y z : X) : (b (s x (K y z)) (1:X)) = (s (K y z) x) :=
  (Eq.symm (e15450 (K y z) (b (s x (K y z)) (1:X)) x (e15452 y z (s x (K y z)))))
theorem e15454 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(K y z)) (1:X)) = (s (K z y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2795 x z y))) (e15453 x z y))
theorem e15455 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(K y z)) (K u w)) = ((s (K z y) x)*(K u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u w))) (e15454 x y z))) (e13812 (x*(K y z)) u w)))
theorem e15456 [Identities X] [FlexibleAll X] (x y z u : X) : (R (K x y) (b z (1:X)) u) = (K x (L y z (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13122 y z u))) (e5048 x y (b z (1:X)) u)))
theorem e15457 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (b z (1:X)) u)) = (K x (L y z (b u (1:X)))) :=
  (Eq.symm (e12526 (K x (L y z (b u (1:X)))) (R (K x y) (b z (1:X)) u) (K x (L y (b z (1:X)) u)) (Eq.symm (e15456 x y z u)) (e13479 x y (b z (1:X)) u)))
theorem e15458 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s (K x y) z)*(K u (L w (b z (1:X)) (K x y)))) = ((K x y)*((b z (1:X))*(K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (L w (b z (1:X)) (K x y))))) (e13365 x y z))) (e12559 (K x y) (b z (1:X)) u w))
theorem e15459 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s (K x y) z)*(K u (L w z (b (K x y) (1:X))))) = ((K x y)*((b z (1:X))*(K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) z)*j)) (e15457 u w z (K x y)))) (e15458 x y z u w))
theorem e15460 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s (K x y) z)*(K u (L w z (K y x)))) = ((K x y)*((b z (1:X))*(K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) z)*(K u (L w z j)))) (e2399 x y))) (e15459 x y z u w))
theorem e15461 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s (K x y) z)*(K u (L w z (K y x)))) = ((K x y)*(b z (K u w))) :=
  (Eq.trans (e15460 x y z u w) (congrArg (fun j : X => ((K x y)*j)) (e13812 z u w)))
theorem e15462 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s (K x y) z)*(K u w)) = ((K x y)*(b z (K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) z)*j)) (e13460 u w z y x))) (e15461 x y z u w))
theorem e15463 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(K y z)) (K u w)) = ((K z y)*(b x (K u w))) :=
  (e12526 (b (x*(K y z)) (K u w)) ((s (K z y) x)*(K u w)) ((K z y)*(b x (K u w))) (e15455 x y z u w) (e15462 z y x u w))
theorem e15464 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b (x*(a y z (K u w))) (K v5 v6)) = ((K (a w z u) y)*(b x (K v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (K v5 v6))) (Eq.symm (e13311 y z u w)))) (e15463 x y (a w z u) v5 v6))
theorem e15465 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b (x*(a y z (K u w))) (K v5 v6)) = ((a w z (K u y))*(b x (K v5 v6))) :=
  (Eq.trans (e15464 x y z u w v5 v6) (congrArg (fun j : X => (j*(b x (K v5 v6)))) (Eq.symm (e12590 w z u y))))
theorem e15466 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (z*((K u w)*v5)))) = (K x (s y (z*(v5*(K u w))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (z*j)))) (e12464 (K u w) v5))) (e15386 x y z ((K u w)*v5) u w)))
theorem e15467 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K z ((K u w)*(b y x)))) = (K z (x*(b y (K u w)))) :=
  (e14126 z y x (K z (x*(b y (K u w)))) (K z ((K u w)*(b y x))) (e14129 z y x u w))
theorem e15468 [Identities X] (x y z u w v5 : X) : ((K x (K y (z*u)))*(K y (b (z*(u*(K w v5))) x))) = (K y (s x (z*(u*(K w v5))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (b (z*(u*(K w v5))) x)))) (e12263 x y z u w v5))) (e13604 x y (z*(u*(K w v5)))))
theorem e15469 [Identities X] (x y z u w v5 : X) : ((K x (K (y*z) u))*(K u (b (y*(z*(K w v5))) x))) = (K u (s x (y*(z*(K w v5))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (b (y*(z*(K w v5))) x)))) (e3184 x u (y*z)))) (e15468 x u y z w v5))
theorem e15470 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x (K (y*z) u))*(K u ((K w v5)*(b (y*z) x)))) = (K u (s x (y*(z*(K v5 w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K (y*z) u))*j)) (e14583 u y z v5 w x))) (e15469 x y z u v5 w))
theorem e15471 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (z*(u*(K w v5))))) = (K x (y*(b (z*u) (K v5 w)))) :=
  (Eq.symm (e12526 (K x (y*(b (z*u) (K v5 w)))) ((K y (K (z*u) x))*(K x ((K v5 w)*(b (z*u) y)))) (K x (s y (z*(u*(K w v5))))) (Eq.symm (e15467 y (z*u) x v5 w)) (e15470 y z u x v5 w)))
theorem e15472 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s y (z*((K u w)*v5)))) = (K x (y*(b (z*v5) (K w u)))) :=
  (e12526 (K x (s y (z*((K u w)*v5)))) (K x (s y (z*(v5*(K u w))))) (K x (y*(b (z*v5) (K w u)))) (e15466 x y z u w v5) (e15471 x y z v5 u w))
theorem e15473 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(b (z*(a u w (K v5 v6))) (K v5 v6)))) = (K x (s y (z*(L (K v6 v5) w u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (z*j)))) (e3667 v6 v5 u w))) (e15472 x y z v6 v5 (a u w (K v5 v6)))))
theorem e15474 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*((a z u (K w v5))*(b v6 (K w z))))) = (K x (s y (v6*(L (K z w) u v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e15465 v6 v5 u w z w z))) (e15473 x y v6 v5 u w z))
theorem e15475 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (s y (z*(L (K u w) v5 v6)))) = (K x (y*(b z (K w u)))) :=
  (Eq.symm (e12526 (K x (y*(b z (K w u)))) (K x (y*((a u v5 (K w v6))*(b z (K w u))))) (K x (s y (z*(L (K u w) v5 v6)))) (Eq.symm (e15449 x y u v5 w v6 (b z (K w u)))) (e15474 x y u v5 w v6 z)))
theorem e15476 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (s y (z*(K u (L w v5 v6))))) = (K x (y*(b z (K w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (z*j)))) (e2490 u w v5 v6))) (e15475 x y z u w (v5*w) v6))
theorem e15477 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(b z (K (L u w v5) v6)))) = (K x (y*(b z (K u v6)))) :=
  (e12526 (K x (y*(b z (K (L u w v5) v6)))) (K x (s y (z*(K v6 (L u w v5))))) (K x (y*(b z (K u v6)))) (Eq.symm (e13373 x y z v6 (L u w v5))) (e15476 x y z v6 u w v5))
theorem e15478 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((K y z)*(s u w)) (1:X))) = (K x (w*(b u (K z y)))) :=
  (e12526 (K x (b ((K y z)*(s u w)) (1:X))) (K x (w*(b u (K (L z u w) y)))) (K x (w*(b u (K z y)))) (Eq.symm (e15448 x w u z y)) (e15477 x w u z u w y))
theorem e15479 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (s y z) (K u w))) = (K x (z*(b y (K u w)))) :=
  (e15439 x w u (s y z) (K x (z*(b y (K u w)))) (e15478 x w u y z))
theorem e15480 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (T x (b (s y z) (K u w))) (K v5 (z*(b y (K u w))))) = (T x (T (b (s y z) (K u w)) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (b (s y z) (K u w))) j)) (e15479 v5 y z u w))) (e4747 x (b (s y z) (K u w)) v5))
theorem e15481 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (T x (y*(b z (K u w)))) (K v5 (y*(b z (K u w))))) = (T x (T (b (s z y) (K u w)) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K v5 (y*(b z (K u w)))))) (e15438 x z y u w))) (e15480 x z y u w v5))
theorem e15482 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (T (b (s y z) (K u w)) v5)) = (T x (T (z*(b y (K u w))) v5)) :=
  (Eq.symm (e12526 (T x (T (z*(b y (K u w))) v5)) (T (T x (z*(b y (K u w)))) (K v5 (z*(b y (K u w))))) (T x (T (b (s y z) (K u w)) v5)) (Eq.symm (e4747 x (z*(b y (K u w))) v5)) (e15481 x z y u w v5)))
theorem e15483 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (T (b (s y (T z u)) (1:X)) w)) = (T x (T (z*(b y (K z u))) w)) :=
  (e12526 (T x (T (b (s y (T z u)) (1:X)) w)) (T x (T (b (s y z) (K z u)) w)) (T x (T (z*(b y (K z u))) w)) (e15377 x y z u w) (e15482 x y z z u w))
theorem e15484 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (T (b (s y (T z u)) (1:X)) w)) = (T x (T (s (T z u) y) w)) :=
  (Eq.symm (e12439 (T x (T (s (T z u) y) w)) (T x (T (z*(b y (K z u))) w)) (T x (T (b (s y (T z u)) (1:X)) w)) (Eq.symm (e15382 x z y u w)) (e15483 x y z u w)))
theorem e15485 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (T (s (T y (K z u)) w) v5)) = (T x (T (b (s w y) (1:X)) v5)) :=
  (Eq.symm (e12526 (T x (T (b (s w y) (1:X)) v5)) (T x (T (b (s w (T y (K z u))) (1:X)) v5)) (T x (T (s (T y (K z u)) w) v5)) (Eq.symm (e15378 x w y z u v5)) (e15484 x w y (K z u) v5)))
theorem e15486 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (T (b (s y z) (1:X)) u)) = (T x (T (s z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T (s j y) u))) (e578 z (1:X)))) (e15485 x z (b (1:X) (1:X)) (1:X) y u)))
theorem e15487 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s z (T (s u w) u)))) = (K x (y*(s z (b w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(s z j)))) (e15337 w u (1:X)))) (e13720 x y z (b w u) (1:X)))
theorem e15488 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s (T z (b (T (s u w) u) (1:X))) (b w u)))) = (K x (y*(z*(s (s z (T (s u w) u)) z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2629 z (T (s u w) u)))) (e15487 x y (T z (b (T (s u w) u) (1:X))) u w)))
theorem e15489 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s (T z (T (b (s u w) (1:X)) u)) (b w u)))) = (K x (y*(z*(s (s z (T (s u w) u)) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(s (T z j) (b w u))))) (Eq.symm (e13229 (s u w) u)))) (e15488 x y z u w))
theorem e15490 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s (T z (T (s u w) w)) (b u w)))) = (K x (y*(z*(s (s z (T (s w u) w)) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(s j (b u w))))) (e15486 z w u w))) (e15489 x y z w u))
theorem e15491 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s (T z (b u w)) (b w u)))) = (K x (y*(z*(s (s z (T (s u w) u)) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(s (T z j) (b w u))))) (e43 w u))) (e15490 x y z w u))
theorem e15492 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T (s z (T (s u w) u)) z))) = (K x (y*(s (T z (b u w)) (b w u)))) :=
  (e12439 (K x (y*(T (s z (T (s u w) u)) z))) (K x (y*(z*(s (s z (T (s u w) u)) z)))) (K x (y*(s (T z (b u w)) (b w u)))) (Eq.symm (e14284 x y z (s z (T (s u w) u)))) (e15491 x y z u w))
theorem e15493 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s (T z (b u w)) (b w u)))) = (K x (y*(b (T (s u w) u) z))) :=
  (Eq.symm (e12526 (K x (y*(b (T (s u w) u) z))) (K x (y*(T (s z (T (s u w) u)) z))) (K x (y*(s (T z (b u w)) (b w u)))) (Eq.symm (e15345 x y z (T (s u w) u))) (e15492 x y z u w)))
theorem e15494 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s (T z (b u w)) (b w u)))) = (K x (y*(b (b w u) z))) :=
  (Eq.symm (e12439 (K x (y*(b (b w u) z))) (K x (y*(b (T (s u w) u) z))) (K x (y*(s (T z (b u w)) (b w u)))) (Eq.symm (e15341 x y u w z)) (e15493 x y z u w)))
theorem e15495 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((T z (b u w))*(b u w)))) = (K x (y*(b (b w u) z))) :=
  (Eq.symm (e12526 (K x (y*(b (b w u) z))) (K x (y*(s (T z (b u w)) (b w u)))) (K x (y*((T z (b u w))*(b u w)))) (Eq.symm (e15494 x y z u w)) (e15329 x y (T z (b u w)) w u)))
theorem e15496 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (b z u) w))) = (K x (y*((b u z)*w))) :=
  (Eq.symm (e12526 (K x (y*((b u z)*w))) (K x (y*((T w (b u z))*(b u z)))) (K x (y*(b (b z u) w))) (Eq.symm (e14282 x y w (b u z))) (e15495 x y w u z)))
theorem e15497 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((b z u)*(b w (1:X))))) = (K x (s y (w*(b u z)))) :=
  (Eq.symm (e12526 (K x (s y (w*(b u z)))) (K x (y*(b (b u z) (b w (1:X))))) (K x (y*((b z u)*(b w (1:X))))) (Eq.symm (e15336 x y (b u z) w)) (e15496 x y u z (b w (1:X)))))
theorem e15498 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (z*(b u w)))) = (K x (y*(s (b w u) z))) :=
  (Eq.symm (e12526 (K x (y*(s (b w u) z))) (K x (y*((b w u)*(b z (1:X))))) (K x (s y (z*(b u w)))) (Eq.symm (e14825 x y (b w u) z)) (e15497 x y w u z)))
theorem e15499 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(s (b z (a u w u)) v5))) = (K x (s y (v5*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (v5*j)))) (e12573 u w z))) (e15498 x y v5 (a u w u) z)))
theorem e15500 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*((b z (a u w u))*(b v5 v6)))) = (K x (s y ((b v6 v5)*z))) :=
  (e12526 (K x (y*((b z (a u w u))*(b v5 v6)))) (K x (y*(s (b z (a u w u)) (b v6 v5)))) (K x (s y ((b v6 v5)*z))) (Eq.symm (e15329 x y (b z (a u w u)) v6 v5)) (e15499 x y z u w (b v6 v5)))
theorem e15501 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y ((b z u)*w))) = (K x (y*(b w (b u z)))) :=
  (Eq.symm (e12526 (K x (y*(b w (b u z)))) (K x (y*((b w (a (1:X) (1:X) (1:X)))*(b u z)))) (K x (s y ((b z u)*w))) (Eq.symm (e15090 x y w (1:X) (1:X) (b u z))) (e15500 x y w (1:X) (1:X) u z)))
theorem e15502 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y (z*u))*(b u (b z y)))) = (a u z (K y x)) :=
  (Eq.symm (e12526 (a u z (K y x)) (K x (s (b y (z*u)) ((b y z)*u))) (K x ((b y (z*u))*(b u (b z y)))) (Eq.symm (e15085 x y z u)) (e15501 x (b y (z*u)) y z u)))
theorem e15503 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x y) x (K z u)) = (a x z (K y u)) :=
  (e12526 (a (b x y) x (K z u)) (K u ((b y (z*x))*(b x (b z y)))) (a x z (K y u)) (Eq.symm (e15070 u y z x)) (e15502 u y z x))
theorem e15504 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (b u y))) = (a u x (K y z)) :=
  (e12526 (a x y (K z (b u y))) (a (b u y) u (K x z)) (a u x (K y z)) (Eq.symm (e13310 u y x z)) (e15503 u y x z))
theorem e15505 [Identities X] (x y z u : X) : ((K x y)*(a y z (K x u))) = (K x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e9066 y z x u)))) (e12633 x y u z))
theorem e15506 [Identities X] (x y z u : X) : (K x (L y (b y z) u)) = (K x (L y z u)) :=
  (e12526 (K x (L y (b y z) u)) (L (K x y) z u) (K x (L y z u)) (e2691 x y z u) (e3793 x y z u))
theorem e15507 [Identities X] (x y z u : X) : ((K x y)*(a y z (K x u))) = (K x (L y (b y z) u)) :=
  (Eq.symm (e12439 (K x (L y (b y z) u)) (K x (L y z u)) ((K x y)*(a y z (K x u))) (e15506 x y z u) (e15505 x y z u)))
theorem e15508 [Identities X] (x y z u : X) : (a x (b x y) (K z u)) = (a x y (K z u)) :=
  (e12425 (K z x) (a x (b x y) (K z u)) (K z (L x (b x y) u)) (a x y (K z u)) (e15505 z x (b x y) u) (e15507 z x y u))
theorem e15509 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (b y z) u)) = (a u z (K x (b y z))) :=
  (e13301 x y (b y z) u (1:X) (a u z (K x (b y z))) (e13309 x y z u (1:X)))
theorem e15510 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (b z u) (b z y))) = (a z (b z y) (K u x)) :=
  (e12526 (a x y (K (b z u) (b z y))) (a (b z u) z (K (b z y) x)) (a z (b z y) (K u x)) (Eq.symm (e15509 (b z u) z y x)) (e15503 z u (b z y) x))
theorem e15511 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (b z u) (b z y))) = (a z y (K u x)) :=
  (Eq.symm (e12439 (a z y (K u x)) (a z (b z y) (K u x)) (a x y (K (b z u) (b z y))) (Eq.symm (e15508 z y u x)) (e15510 x y z u)))
theorem e15512 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (b x u))) = (a x z (K u y)) :=
  (e12526 (a x y (K z (b x u))) (a y z (K (b x u) (b x z))) (a x z (K u y)) (Eq.symm (e15504 y z (b x u) x)) (e15511 y z x u))
theorem e15513 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z u)) = (a u x (K z y)) :=
  (e13175 u y x z (a u x (K z y)) (e15512 u y x z))
theorem e15514 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y z (K x u))) = (T x (a z u y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e15513 z u x y))) (e12602 x z u y))
theorem e15515 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z u)) = (T x (a y z u)) :=
  (e13163 x u y z (T x (a y z u)) (e15514 x u y z))
theorem e15516 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z u)) = (L x u (K y z)) :=
  (e12439 (L x y (K z u)) (T x (a u y z)) (L x u (K y z)) (e13160 x y z u) (e15515 x u y z))
theorem e15517 [Identities X] (x y z : X) : (T (x*(K y x)) (L y z x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (L y z x))) (e3737 y z x))) (e2592 x (L y z x)))
theorem e15518 [Identities X] (x y z : X) : (T x (L y z x)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e15517 x y z))) (e2979 x y (L y z x))))
theorem e15519 [Identities X] (x y z u w : X) : (T x (L (L y z x) u w)) = (T x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e190 y u w z x))) (e15518 x (L y u w) z))
theorem e15520 [Identities X] (x y z u w : X) : (L (L x y z) (z*y) (K z u)) = w → (L x y (T z u)) = w :=
  fun h1 => (e12499 (T z u) y x w (Eq.trans (Eq.symm (e14479 x y z u)) h1))
theorem e15521 [Identities X] (x y z u w : X) : (L x y (K z (L x u w))) = x :=
  (e13093 x u w y (K z (L x u w)) x (e3461 (L x u w) y z))
theorem e15522 [Identities X] (x y z u w : X) : (L x y (T z (L (L x y z) u w))) = (L x y z) :=
  (e15520 x y z (L (L x y z) u w) (L x y z) (e15521 (L x y z) (z*y) z u w))
theorem e15523 [Identities X] (x y z u w : X) : (L x y (T z (L x u w))) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e15519 z x y u w))) (e15522 x y z u w))
theorem e15524 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x y) y (K z u)) = (T x (L y z u)) :=
  (Eq.symm (e12439 (T x (L y z u)) (T (T x y) (a y z u)) (L (T x y) y (K z u)) (Eq.symm (e13545 x y z u)) (e15515 (T x y) y z u)))
theorem e15525 [Identities X] (x y z : X) : (L x y (T z (L x y z))) = (L x y z) :=
  (e15520 x y z (L x y z) (L x y z) (e3461 (L x y z) (z*y) z))
theorem e15526 [Identities X] (x y z : X) : (L x y (T z x)) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e15518 z x y))) (e15525 x y z))
theorem e15527 [Identities X] (x y z u w : X) : (L x y (L (T z x) u w)) = (L x y (L z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e41 z x u w)))) (e15526 x y (L z u w)))
theorem e15528 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (L z x (K u w))) = (L x y (T z (L x u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e15524 z x u w))) (e15527 x y z x (K u w))))
theorem e15529 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (L z x (K u w))) = (L x y z) :=
  (Eq.symm (e12439 (L x y z) (L x y (T z (L x u w))) (L x y (L z x (K u w))) (Eq.symm (e15523 x y z u w)) (e15528 x y z u w)))
theorem e15530 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (L z u (K x w))) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e15516 z x w u))) (e15529 x y z w u))
theorem e15531 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z u)) = (T x (a z u y)) :=
  (Eq.symm (e12439 (T x (a z u y)) (L x u (K y z)) (L x y (K z u)) (Eq.symm (e13160 x u y z)) (e15516 x y z u)))
theorem e15532 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z u)) = (K u (a z y x)) :=
  (Eq.symm (e12526 (K u (a z y x)) (a z y (K u x)) (a x y (K z u)) (Eq.symm (e12601 z y u x)) (e9066 z y u x)))
theorem e15533 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*u) = w → (T u (a z y x)) = w :=
  fun h1 => (e12471 u (a z y x) w (Eq.trans (congrArg (fun j : X => (j*u)) (Eq.symm (e15532 x y z u))) h1))
theorem e15534 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (b u y))) = (a x z (K y u)) :=
  (e12439 (a x y (K z (b u y))) (a u x (K y z)) (a x z (K y u)) (e15504 x y z u) (e15513 x z y u))
theorem e15535 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x y (K z u))) = (T x (a u y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e9066 x y z u)))) (e12602 x u y z))
theorem e15536 [Identities X] (x y z u : X) : (a x (b y z) (K u y)) = (a x z (K u y)) :=
  (Eq.symm (e12439 (a x z (K u y)) (a u z (K y x)) (a x (b y z) (K u y)) (Eq.symm (e9066 u z y x)) (e15072 x y z u)))
theorem e15537 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (y*((b y z)*u)) (z*u))) = (x*(a x (b y z) (K u y))) :=
  (Eq.symm (Eq.trans (e15535 x (b y z) u y) (congrArg (fun j : X => (T x j)) (Eq.symm (e5954 y z u)))))
theorem e15538 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (y*((b y z)*u)) (z*u))) = (x*(a x z (K u y))) :=
  (Eq.trans (e15537 x y z u) (congrArg (fun j : X => (x*j)) (e15536 x y z u)))
theorem e15539 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (y*((b y z)*u)) (z*u))) = (T x (a y z u)) :=
  (Eq.symm (e12439 (T x (a y z u)) (x*(a x z (K u y))) (T x (b (y*((b y z)*u)) (z*u))) (Eq.symm (e15535 x z u y)) (e15538 x y z u)))
theorem e15540 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (a y (b y z) u)) = (T x (a y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e5954 y z u))) (e15539 x y z u))
theorem e15541 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (z*((b z x)*y))) = (a z (b z x) y) :=
  (Eq.symm (Eq.trans (e12675 z (b z x) y) (congrArg (fun j : X => (s (j*y) (z*((b z x)*y)))) (e3 z x))))
theorem e15542 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x (b x y) (b y z)) z) = (x*((b x y)*(b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e15541 y (b y z) x))) (e1772 y z (x*((b x y)*(b y z)))))
theorem e15543 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T (a x (b x y) (b y z)) u)*(x*((b x y)*(b y z)))) = w → ((K (a x (b x y) (b y z)) u)*z) = w :=
  fun h1 => (e13022 (a x (b x y) (b y z)) u z w (Eq.trans (congrArg (fun j : X => ((T (a x (b x y) (b y z)) u)*j)) (e15542 x y z)) h1))
theorem e15544 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (a x y z) u)*((x*y)*z)) = ((T (a x y z) u)*(x*(y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (a x y z) u)*j)) (e12676 x y z))) (e2768 (a x y z) u ((x*y)*z))))
theorem e15545 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z u))*((x*y)*z)) = ((T (a x y z) u)*(x*(y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((x*y)*z))) (Eq.symm (e12590 x y z u)))) (e15544 x y z u))
theorem e15546 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(w*z)) = (w*(T z (a x y u))) :=
  (Eq.symm (e12439 (w*(T z (a x y u))) ((w*z)*(a x y (K z u))) ((a x y (K z u))*(w*z)) (Eq.symm (e12606 w z x y u)) (e13394 x y z u (w*z))))
theorem e15547 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (a x y z) u)*(x*(y*z))) = ((x*y)*(T z (a x y u))) :=
  (e12526 ((T (a x y z) u)*(x*(y*z))) ((a x y (K z u))*((x*y)*z)) ((x*y)*(T z (a x y u))) (Eq.symm (e15545 x y z u)) (e15546 x y z u (x*y)))
theorem e15548 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (a x (b x y) (b y z)) u)*z) = ((x*(b x y))*(T (b y z) (a x (b x y) u))) :=
  (e15543 x y z u ((x*(b x y))*(T (b y z) (a x (b x y) u))) (e15547 x (b x y) (b y z) u))
theorem e15549 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (a x (b x y) (b y z)) u)*z) = (y*(T (b y z) (a x (b x y) u))) :=
  (Eq.symm (e12439 (y*(T (b y z) (a x (b x y) u))) ((x*(b x y))*(T (b y z) (a x (b x y) u))) ((K (a x (b x y) (b y z)) u)*z) (Eq.symm (e1705 x y (T (b y z) (a x (b x y) u)))) (e15548 x y z u)))
theorem e15550 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (a x (b x y) (b y z)) u)*z) = (y*(T (b y z) (a x y u))) :=
  (Eq.trans (e15549 x y z u) (congrArg (fun j : X => (y*j)) (e15540 (b y z) x y u)))
theorem e15551 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (b x y) (K (b y z) u))*z) = (y*(T (b y z) (a x y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (Eq.symm (e12590 x (b x y) (b y z) u)))) (e15550 x y z u))
theorem e15552 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x (b x y) (K z (b u y)))*u) = (y*(T (b y u) (a x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x (b x y) j)*u)) (e12525 y u z))) (e15551 x y u z))
theorem e15553 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z (b u y)))*u) = (y*(T (b y u) (a x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e15508 x y z (b u y)))) (e15552 x y z u))
theorem e15554 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z u))*u) = (z*(T (b z u) (a x z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e15534 x z y u))) (e15553 x z y u))
theorem e15555 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T (b x y) (a z x u))) = (T y (a x u z)) :=
  (Eq.symm (e15533 z u x y (x*(T (b x y) (a z x u))) (e15554 z u x y)))
theorem e15556 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(a y z (K u x))) = w → (T x (a u z y)) = w :=
  fun h1 => (e13548 x u z y w (Eq.trans (congrArg (fun j : X => (x*j)) (e9066 u z x y)) h1))
theorem e15557 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (b u x))) = (a z y (K x u)) :=
  (Eq.symm (e13292 z y u x (a x y (K z (b u x))) (e9066 z y (b u x) x)))
theorem e15558 (x y z : X) : (b (x*(y*(b (x*y) z))) z) = (a x y (b (x*y) z)) :=
  (Eq.symm (Eq.trans (e267 x y (b (x*y) z)) (congrArg (fun j : X => (b (x*(y*(b (x*y) z))) j)) (e3 (x*y) z))))
theorem e15559 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (a x y (b (x*y) z)) u) = w → (K u (b z (x*(y*(b (x*y) z))))) = w :=
  fun h1 => (e14032 (x*(y*(b (x*y) z))) z u w (Eq.trans (congrArg (fun j : X => (K j u)) (e15558 x y z)) h1))
theorem e15560 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(u*(b (z*u) y))))) = (a z u (K (b (z*u) y) x)) :=
  (e15559 z u y x (a z u (K (b (z*u) y) x)) (Eq.symm (e12590 z u (b (z*u) y) x)))
theorem e15561 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(u*(b (z*u) y))))) = (a z u (K x (b y (z*u)))) :=
  (Eq.trans (e15560 x y z u) (congrArg (fun j : X => (a z u j)) (e12525 (z*u) y x)))
theorem e15562 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x (T y z) (K u w)) = v5 → (a u w (K x y)) = v5 :=
  fun h1 => (e13302 y z w u x v5 (Eq.trans (e15513 (T y z) w u x) h1))
theorem e15563 (x y : X) : (x*(K y y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e13728 y)))) (e11 x))
theorem e15564 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u w v5))) = (L (K (a x y z) u) w v5) :=
  (Eq.symm (e12439 (L (K (a x y z) u) w v5) (K (a x y z) (L u w v5)) (a x y (K z (L u w v5))) (e3793 (a x y z) u w v5) (e12590 x y z (L u w v5))))
theorem e15565 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u w v5))) = (L (a x y (K z u)) w v5) :=
  (Eq.trans (e15564 x y z u w v5) (congrArg (fun j : X => (L j w v5)) (Eq.symm (e12590 x y z u))))
theorem e15566 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u w v5))) = (R (K (a x y z) u) w v5) :=
  (e12439 (a x y (K z (L u w v5))) (L (K (a x y z) u) w v5) (R (K (a x y z) u) w v5) (e15564 x y z u w v5) (e10255 (a x y z) u w v5))
theorem e15567 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u w v5))) = (R (a x y (K z u)) w v5) :=
  (Eq.trans (e15566 x y z u w v5) (congrArg (fun j : X => (R j w v5)) (Eq.symm (e12590 x y z u))))
theorem e15568 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (a x y (K z u)) (b w (1:X)) (b v5 (1:X))) = (b (L ((a u y (K z x))*(1:X)) w v5) (1:X)) :=
  (Eq.trans (e13119 (a x y (K z u)) w v5) (congrArg (fun j : X => (b (L j w v5) (1:X))) (e14546 x y z u (1:X))))
theorem e15569 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (a x y (K z u)) (b w (1:X)) (b v5 (1:X))) = (b (L (a u y (K z x)) w v5) (1:X)) :=
  (Eq.trans (e15568 x y z u w v5) (congrArg (fun j : X => (b (L j w v5) (1:X))) (e11 (a u y (K z x)))))
theorem e15570 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (a x y (K z u)) (b w (1:X)) (b v5 (1:X))) = (b (a u y (K z (L x w v5))) (1:X)) :=
  (Eq.trans (e15569 x y z u w v5) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e15565 u y z x w v5))))
theorem e15571 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (a x y (K z u)) (b w (1:X)) (b v5 (1:X))) = ((a (L x w v5) y (K z u))*(1:X)) :=
  (Eq.symm (e12439 ((a (L x w v5) y (K z u))*(1:X)) (b (a u y (K z (L x w v5))) (1:X)) (R (a x y (K z u)) (b w (1:X)) (b v5 (1:X))) (Eq.symm (e14546 u y z (L x w v5) (1:X))) (e15570 x y z u w v5)))
theorem e15572 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (a x y (K z u)) (b w (1:X)) (b v5 (1:X))) = (a (L x w v5) y (K z u)) :=
  (Eq.symm (e12439 (a (L x w v5) y (K z u)) ((a (L x w v5) y (K z u))*(1:X)) (R (a x y (K z u)) (b w (1:X)) (b v5 (1:X))) (Eq.symm (e11 (a (L x w v5) y (K z u)))) (e15571 x y z u w v5)))
theorem e15573 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u (b w (1:X)) (b v5 (1:X))))) = (a (L x w v5) y (K z u)) :=
  (e12526 (a x y (K z (L u (b w (1:X)) (b v5 (1:X))))) (R (a x y (K z u)) (b w (1:X)) (b v5 (1:X))) (a (L x w v5) y (K z u)) (e15567 x y z u (b w (1:X)) (b v5 (1:X))) (e15572 x y z u w v5))
theorem e15574 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u w (b (b v5 (1:X)) (1:X))))) = (a (L x w v5) y (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e15457 z u w (b v5 (1:X))))) (e15573 x y z u w v5))
theorem e15575 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L x y z) u (K w v5)) = (a x u (K w (L v5 y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x u (K w (L v5 y j)))) (e12437 z))) (e15574 x u w v5 y z)))
theorem e15576 [Identities X] (x y z u : X) : (K x (L y (y*z) u)) = (K x (L y z u)) :=
  (Eq.symm (e12526 (K x (L y z u)) (L (K x y) (y*z) u) (K x (L y (y*z) u)) (Eq.symm (e2771 x y z u)) (e3793 x y (y*z) u)))
theorem e15577 [Identities X] (x y z u w v5 : X) : (a (L x (x*y) z) u (K w v5)) = (a (K w (L x y z)) u v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u v5)) (e15576 w x y z))) (e9057 w (L x (x*y) z) u v5)))
theorem e15578 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (K x y) z u) = w → (a y z (K x u)) = w :=
  fun h1 => (e13295 u z y x w (Eq.trans (Eq.symm (e12608 x y z u)) h1))
theorem e15579 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a (L x (x*y) z) u (K w v5)) = v6 → (a (L x y z) u (K w v5)) = v6 :=
  fun h1 => (e15578 w (L x y z) u v5 v6 (Eq.trans (Eq.symm (e15577 x y z u w v5)) h1))
theorem e15580 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u (x*w) v5))) = (a (L x w v5) y (K z u)) :=
  (Eq.symm (e15579 x w v5 y z u (a x y (K z (L u (x*w) v5))) (e15575 x (x*w) v5 y z u)))
theorem e15581 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u (x*w) v5))) = (a x y (K z (L u w v5))) :=
  (Eq.symm (e12439 (a x y (K z (L u w v5))) (a (L x w v5) y (K z u)) (a x y (K z (L u (x*w) v5))) (Eq.symm (e15575 x w v5 y z u)) (e15580 x y z u w v5)))
theorem e15582 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L y (z*(u*(K w v5))) v6)) = (K x (L y (z*u) v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j v6))) (e12559 z u w v5))) (e14586 x y (z*u) w (L v5 u z) v6))
theorem e15583 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z u)) = (a x u (K y z)) :=
  (Eq.symm (e13299 x u y z (a x y (K z u)) (e15512 x u y z)))
theorem e15584 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u w v5))) = (L (a x u (K y z)) w v5) :=
  (Eq.trans (e15565 x y z u w v5) (congrArg (fun j : X => (L j w v5)) (e15583 x y z u)))
theorem e15585 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 v8 : X) : (L (a x y (K z u)) (w*(v5*(K v6 v7))) v8) = (a x z (K u (L y (w*v5) v8))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x z j)) (e15582 u y w v5 v6 v7 v8))) (e15584 x z u y (w*(v5*(K v6 v7))) v8)))
theorem e15586 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (L (a x y (K z u)) (x*(w*(K v5 v6))) v7) = (a x z (K u (L y w v7))) :=
  (Eq.symm (e12439 (a x z (K u (L y w v7))) (a x z (K u (L y (x*w) v7))) (L (a x y (K z u)) (x*(w*(K v5 v6))) v7) (Eq.symm (e15581 x z u y w v7)) (e15585 x y z u x w v5 v6 v7)))
theorem e15587 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a x y (K z (L u (x*(w*(K v5 v6))) v7))) = (a x z (K u (L y w v7))) :=
  (e12526 (a x y (K z (L u (x*(w*(K v5 v6))) v7))) (L (a x y (K z u)) (x*(w*(K v5 v6))) v7) (a x z (K u (L y w v7))) (e15565 x y z u (x*(w*(K v5 v6))) v7) (e15586 x y z u w v5 v6 v7))
theorem e15588 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u (x*w) v5))) = (a x z (K u (L y w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K z (L u (x*j) v5)))) (e15563 w (1:X)))) (e15587 x y z u w (1:X) (1:X) v5))
theorem e15589 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (L u y w))) = (a x u (K y (L z x w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x u j)) (e9103 y z x w))) (e15588 x u y z y w)))
theorem e15590 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (a x y (K z u)) w v5) = (K x (L (a u y z) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j w v5)) (Eq.symm (e13311 x y z u)))) (e13479 x (a u y z) w v5))
theorem e15591 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u w v5))) = (K x (L (a u y z) w v5)) :=
  (Eq.symm (e12439 (K x (L (a u y z) w v5)) (R (a x y (K z u)) w v5) (a x y (K z (L u w v5))) (Eq.symm (e15590 x y z u w v5)) (e15567 x y z u w v5)))
theorem e15592 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (L u x w))) = (K x (a u y z)) :=
  (Eq.symm (e12439 (K x (a u y z)) (K x (L (a u y z) x w)) (a x y (K z (L u x w))) (Eq.symm (e3020 x (a u y z) w)) (e15591 x y z u x w)))
theorem e15593 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u x w))) = v5 → (a x y (K z u)) = v5 :=
  fun h1 => (e14526 x u y z v5 (Eq.trans (Eq.symm (e15592 x y z u w)) h1))
theorem e15594 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (K z (L u y w))) = v5 → (a x u (K y z)) = v5 :=
  fun h1 => (e15593 x u y z w v5 (Eq.trans (Eq.symm (e15589 x y z u w)) h1))
theorem e15595 [Identities X] (x y z u : X) : (L x (K y (T z u)) u) = (L x (K y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j u)) (Eq.symm (e2558 y z u)))) (e6362 x (K y z) u))
theorem e15596 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*(K y z))*u) (((K y (T z x))*x)*(R u (K y (T z x)) x))) = (a u (K y (T z x)) x) :=
  (Eq.symm (Eq.trans (e13258 u (K y (T z x)) x) (congrArg (fun j : X => (b (j*u) (((K y (T z x))*x)*(R u (K y (T z x)) x)))) (e2595 y z x))))
theorem e15597 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*(K y z))*u) ((x*(K y z))*(R u (K y (T z x)) x))) = (a u (K y (T z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(K y z))*u) (j*(R u (K y (T z x)) x)))) (e2595 y z x))) (e15596 x y z u))
theorem e15598 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*(K y z))*u) ((x*(K y z))*(L u (K y (T z x)) x))) = (a u (K y (T z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(K y z))*u) ((x*(K y z))*j))) (e14101 u y (T z x) x))) (e15597 x y z u))
theorem e15599 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*(K y z))*u) ((x*(K y z))*(L u (K y z) x))) = (a u (K y (T z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(K y z))*u) ((x*(K y z))*j))) (e15595 u y z x))) (e15598 x y z u))
theorem e15600 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*(K y z))*u) (x*((K y z)*u))) = (a u (K y (T z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(K y z))*u) j)) (e37 x (K y z) u))) (e15599 x y z u))
theorem e15601 [Identities X] (x y z u w : X) : (b (b (K x (K y z)) u) (b (K x (K y z)) w)) = (b u w) :=
  (Eq.trans (e13344 x y z u (b (K x (K y z)) w)) (congrArg (fun j : X => (b u j)) (e3 (K x (K y z)) w)))
theorem e15602 (x y z : X) : (b x (y*(L z (b x y) x))) = ((b x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*(L z (b x y) x)))) (e3 x y))) (e2156 x (b x y) z))
theorem e15603 [Identities X] (x y z u w : X) : (b (K x (K y z)) (u*w)) = ((b (K x (K y z)) u)*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (K y z)) (u*j))) (e13177 w (b (K x (K y z)) u) x y z))) (e15602 (K x (K y z)) u w))
theorem e15604 [Identities X] (x y z u : X) : ((K x y)*((K y x)*z)) = u → z = u :=
  fun h1 => (e12609 (K x y) z u (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e2524 x y z)) h1))
theorem e15605 [Identities X] (x y z u : X) : ((K x y)*z) = u → (b (K y x) z) = u :=
  fun h1 => (e15604 x y (b (K y x) z) u (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e3 (K y x) z)) h1))
theorem e15606 [Identities X] (x y z u w : X) : ((K x (K y z))*u) = w → (b (K x (K y z)) u) = w :=
  fun h1 => (e15605 (K y z) x u w (Eq.trans (congrArg (fun j : X => (j*u)) (e3652 y z x)) h1))
theorem e15607 [Identities X] (x y z u w : X) : (b (K x (K y z)) (u*w)) = (u*((K x (K y z))*w)) :=
  (e15606 x y z (u*w) (u*((K x (K y z))*w)) (e13343 x y z u w))
theorem e15608 (x y z u : X) : (b (x*(y*(z*u))) ((x*(y*z))*(L u z y))) = (a x (y*z) (L u z y)) :=
  (Eq.symm (Eq.trans (e267 x (y*z) (L u z y)) (congrArg (fun j : X => (b (x*j) ((x*(y*z))*(L u z y)))) (e37 y z u))))
theorem e15609 [Identities X] (x y z u w v5 : X) : (b (x*((K y (K z u))*(w*v5))) ((x*((K y (K z u))*w))*v5)) = (a x ((K y (K z u))*w) (L v5 w (K y (K z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((K y (K z u))*(w*v5))) ((x*((K y (K z u))*w))*j))) (e13177 v5 w y z u))) (e15608 x (K y (K z u)) w v5))
theorem e15610 [Identities X] (x y z u w v5 : X) : (b (b (K x (K y z)) (u*(w*v5))) ((u*((K x (K y z))*w))*v5)) = (a u ((K x (K y z))*w) (L v5 w (K x (K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((u*((K x (K y z))*w))*v5))) (Eq.symm (e15607 x y z u (w*v5))))) (e15609 u x y z w v5))
theorem e15611 [Identities X] (x y z u w v5 : X) : (b (b (K x (K y z)) (u*(w*v5))) ((b (K x (K y z)) (u*w))*v5)) = (a u ((K x (K y z))*w) (L v5 w (K x (K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (K x (K y z)) (u*(w*v5))) (j*v5))) (Eq.symm (e15607 x y z u w)))) (e15610 x y z u w v5))
theorem e15612 [Identities X] (x y z u w v5 : X) : (b (b (K x (K y z)) (u*(w*v5))) (b (K x (K y z)) ((u*w)*v5))) = (a u ((K x (K y z))*w) (L v5 w (K x (K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (K x (K y z)) (u*(w*v5))) j)) (Eq.symm (e15603 x y z (u*w) v5)))) (e15611 x y z u w v5))
theorem e15613 [Identities X] (x y z u w v5 : X) : (a x ((K y (K z u))*w) (L v5 w (K y (K z u)))) = (b (x*(w*v5)) ((x*w)*v5)) :=
  (Eq.symm (e12526 (b (x*(w*v5)) ((x*w)*v5)) (b (b (K y (K z u)) (x*(w*v5))) (b (K y (K z u)) ((x*w)*v5))) (a x ((K y (K z u))*w) (L v5 w (K y (K z u)))) (Eq.symm (e15601 y z u (x*(w*v5)) ((x*w)*v5))) (e15612 y z u x w v5)))
theorem e15614 [Identities X] (x y z u w v5 : X) : (a x ((K y (K z u))*w) (L v5 w (K y (K z u)))) = (a x w v5) :=
  (Eq.symm (e12439 (a x w v5) (b (x*(w*v5)) ((x*w)*v5)) (a x ((K y (K z u))*w) (L v5 w (K y (K z u)))) (e267 x w v5) (e15613 x y z u w v5)))
theorem e15615 [Identities X] (x y z u w v5 : X) : (a x ((K y (K z u))*w) v5) = (a x w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x ((K y (K z u))*w) j)) (e13177 v5 w y z u))) (e15614 x y z u w v5))
theorem e15616 [Identities X] (x y z u w : X) : (a x (K y (T z u)) w) = (a x (K y z) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j w)) (e4001 u z y))) (e15615 x u z y (K y z) w))
theorem e15617 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*(K y z))*u) (x*((K y z)*u))) = (a u (K y z) x) :=
  (e12526 (b ((x*(K y z))*u) (x*((K y z)*u))) (a u (K y (T z x)) x) (a u (K y z) x) (e15600 x y z u) (e15616 u y z x x))
theorem e15618 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x (K y z) (K u w)) = v5 → x = v5 :=
  fun h1 => (e12492 x (K y z) (K u w) v5 (Eq.trans h1 (Eq.symm (e14105 v5 y z u w))))
theorem e15619 [Identities X] (x y z : X) : (b x (b (T (s y x) z) y)) = (K z (b x y)) :=
  (e117 x (K z (b x y)) (b (T (s y x) z) y) (Eq.symm (e10160 y x z)))
theorem e15620 [Identities X] (x y z u : X) : (b (x*y) (b (T (R (z*(K x z)) x y) u) ((x*z)*y))) = (K u (b (x*y) ((x*z)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (b (T j u) ((x*z)*y)))) (Eq.symm (e8404 z x y)))) (e15619 (x*y) ((x*z)*y) u))
theorem e15621 [Identities X] (x y z u : X) : (b (x*y) (b (R (T (z*(K x z)) u) x y) ((x*z)*y))) = (K u (b (x*y) ((x*z)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (b j ((x*z)*y)))) (Eq.symm (e55 (z*(K x z)) u x y)))) (e15620 x y z u))
theorem e15622 [Identities X] (x y z u w : X) : ((x*y)*(K z (b (x*y) ((x*u)*y)))) = w → (b (R (T (u*(K x u)) z) x y) ((x*u)*y)) = w :=
  fun h1 => (e12609 (x*y) (b (R (T (u*(K x u)) z) x y) ((x*u)*y)) w (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (e15621 x y u z)) h1))
theorem e15623 [Identities X] (x y z u : X) : (K x (L (s y z) z u)) = (K x (L (s y z) y u)) :=
  (e12526 (K x (L (s y z) z u)) (L (K x (s y z)) y u) (K x (L (s y z) y u)) (Eq.symm (e10252 x y z u)) (e3793 x (s y z) y u))
theorem e15624 [Identities X] (x y z u : X) : ((K x (L (s y z) y u))*(z*u)) = (((K x (s y z))*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e15623 x y z u))) (e13663 x (s y z) z u))
theorem e15625 [Identities X] (x y z u : X) : ((K x (L (s y z) y u))*(z*u)) = ((z*(K x (b z y)))*u) :=
  (Eq.trans (e15624 x y z u) (congrArg (fun j : X => (j*u)) (e2958 x y z)))
theorem e15626 [Identities X] (x y z u : X) : ((K x (L (s y z) y u))*(z*u)) = ((z*u)*(K x (b (z*u) (y*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (Eq.symm (e13691 x y z u)))) (e2958 x (y*u) (z*u)))
theorem e15627 [Identities X] (x y z u : X) : ((x*y)*(K z (b (x*y) (u*y)))) = ((x*(K z (b x u)))*y) :=
  (Eq.symm (e12526 ((x*(K z (b x u)))*y) ((K z (L (s u x) u y))*(x*y)) ((x*y)*(K z (b (x*y) (u*y)))) (Eq.symm (e15625 z u x y)) (e15626 z u x y)))
theorem e15628 [Identities X] (x y z u : X) : (b (R (T (x*(K y x)) z) y u) ((y*x)*u)) = ((y*(K z (b y (y*x))))*u) :=
  (e15622 y u z x ((y*(K z (b y (y*x))))*u) (e15627 y u z (y*x)))
theorem e15629 [Identities X] (x y z u : X) : (b (R (T (x*(K y x)) z) y u) ((y*x)*u)) = ((y*(K z x))*u) :=
  (Eq.trans (e15628 x y z u) (congrArg (fun j : X => ((y*(K z j))*u)) (e9 y x)))
theorem e15630 [Identities X] (x y z u : X) : (K x (b (y*z) ((y*u)*z))) = (b (y*z) ((y*(K x u))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (y*z) j)) (e15629 u y x z))) (e15621 y z u x)))
theorem e15631 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s (T y (K z u)) w)) = (T x (s y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e12542 (K z u) y w))) (e13957 x z u y (s (T y (K z u)) w))))
theorem e15632 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s (T y (T z u)) w)) = (T x (s (T y z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j w))) (e2581 y z u))) (e15631 x (T y z) z u w))
theorem e15633 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s (T y z) (T z u))) = (T x (b (T z u) y)) :=
  (Eq.symm (e12526 (T x (b (T z u) y)) (T x (s (T y (T z u)) (T z u))) (T x (s (T y z) (T z u))) (Eq.symm (e10732 x y (T z u))) (e15632 x y z u (T z u))))
theorem e15634 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s (T y (T z u)) (u*(s z u)))) = (T x (b (u*(s z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j (u*(s z u))))) (e13067 y u z))) (e10732 x y (u*(s z u))))
theorem e15635 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s (T y z) (u*(s z u)))) = (T x (b (u*(s z u)) y)) :=
  (Eq.symm (e12526 (T x (b (u*(s z u)) y)) (T x (s (T y (T z u)) (u*(s z u)))) (T x (s (T y z) (u*(s z u)))) (Eq.symm (e15634 x y z u)) (e15632 x y z u (u*(s z u)))))
theorem e15636 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s y (T (z*u) z))) = (T x (s y (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s y j))) (e12959 z u))) (e15110 x y (z*u) z (z*u))))
theorem e15637 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s y (T (z*u) (b u (1:X))))) = (T x (s y (T (z*u) z))) :=
  (Eq.symm (Eq.trans (e15636 x y z u) (congrArg (fun j : X => (T x (s y j))) (Eq.symm (e15093 z u)))))
theorem e15638 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s y (T (z*u) (b u (1:X))))) = (T x (s y (u*z))) :=
  (Eq.symm (e12439 (T x (s y (u*z))) (T x (s y (T (z*u) z))) (T x (s y (T (z*u) (b u (1:X))))) (Eq.symm (e15636 x y z u)) (e15637 x y z u)))
theorem e15639 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s y (T z (b u (1:X))))) = (T x (s y (u*(s z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s y (T j (b u (1:X)))))) (e17 z u))) (e15638 x y (s z u) u))
theorem e15640 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(T (b z (1:X)) u))) = (T x (s y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (Eq.symm (e13229 z u)))) (e13924 x y (T z u)))
theorem e15641 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(T (s (1:X) z) u))) = (T x (s y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(T j u)))) (Eq.symm (e12528 z)))) (e15640 x y z u))
theorem e15642 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(z*(s (s (1:X) u) z)))) = (T x (s y (T u (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e13233 (s (1:X) u) z))) (e15641 x y u (b z (1:X))))
theorem e15643 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(z*(s u z)))) = (x*(K x (y*(T u z)))) :=
  (Eq.trans (e2349 x (y*(z*(s u z)))) (congrArg (fun j : X => (x*j)) (e14284 x y z u)))
theorem e15644 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(z*(s u z)))) = (T x (y*(T u z))) :=
  (Eq.symm (e12439 (T x (y*(T u z))) (x*(K x (y*(T u z)))) (T x (y*(z*(s u z)))) (e2349 x (y*(T u z))) (e15643 x y z u)))
theorem e15645 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s y (T z (b u (1:X))))) = (T x (y*(T (s (1:X) z) u))) :=
  (e12526 (T x (s y (T z (b u (1:X))))) (T x (y*(u*(s (s (1:X) z) u)))) (T x (y*(T (s (1:X) z) u))) (Eq.symm (e15642 x y u z)) (e15644 x y u (s (1:X) z)))
theorem e15646 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s y (T z (b u (1:X))))) = (T x (s y (T z u))) :=
  (Eq.symm (e12439 (T x (s y (T z u))) (T x (y*(T (s (1:X) z) u))) (T x (s y (T z (b u (1:X))))) (Eq.symm (e15641 x y z u)) (e15645 x y z u)))
theorem e15647 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (s y (z*(s u z)))) = (T x (s y (T u z))) :=
  (e12526 (T x (s y (z*(s u z)))) (T x (s y (T u (b z (1:X))))) (T x (s y (T u z))) (Eq.symm (e15639 x y u z)) (e15646 x y u z))
theorem e15648 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (y*(s z y)) u)) = (T x (s (T u z) (T z y))) :=
  (e12526 (T x (b (y*(s z y)) u)) (T x (s (T u z) (y*(s z y)))) (T x (s (T u z) (T z y))) (Eq.symm (e15635 x u z y)) (e15647 x (T u z) y z))
theorem e15649 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (y*(s z y)) u)) = (T x (b (T z y) u)) :=
  (Eq.symm (e12439 (T x (b (T z y) u)) (T x (s (T u z) (T z y))) (T x (b (y*(s z y)) u)) (Eq.symm (e15633 x u z y)) (e15648 x y z u)))
theorem e15650 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (T (y*z) z) u)) = (T x (b (z*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (z*j) u))) (e15 y z))) (e15649 x z (y*z) u)))
theorem e15651 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b ((T y z)*z) u)) = (T x (b (z*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j u))) (e12921 y z))) (e15650 x y z u))
theorem e15652 [FlexibleAll X] (x : X) : (T (b x (1:X)) x) = (b x (1:X)) :=
  (Eq.trans (e13 (b x (1:X)) x) (congrArg (fun j : X => (b x j)) (e12436 x)))
theorem e15653 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b (T (b y (1:X)) y) z)) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (Eq.symm (e15652 y)))) (e9073 x y z))
theorem e15654 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (T (b (b y z) (1:X)) (b y z)) u)) = (K x ((T u (b z y))*(b y z))) :=
  (Eq.trans (e15653 x (b y z) u) (congrArg (fun j : X => (K x j)) (Eq.symm (e12841 u z y))))
theorem e15655 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (T (b y (1:X)) y) z)) = u → (K x (y*z)) = u :=
  fun h1 => (e13384 x y z u (Eq.trans (congrArg (fun j : X => (K x (b j z))) (Eq.symm (e15652 y))) h1))
theorem e15656 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((T y (b z u))*(b u z))) = w → (K x ((b u z)*y)) = w :=
  fun h1 => (e15655 x (b u z) y w (Eq.trans (e15654 x u z y) h1))
theorem e15657 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((K z u)*(b w z)))) = (K x (y*(b w (T z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e14017 w z u))) (e11065 x y (b w (T z u)) u z))
theorem e15658 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T (s (T z u) w) z))) = (K x (y*(b w (T z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e13236 z u w)))) (e15657 x y z u w))
theorem e15659 [Identities X] (x y z u : X) : (s x y) = (z*(K y u)) → (z*(T y u)) = x :=
  fun h1 => (e12801 (z*(T y u)) y x (Eq.trans (e2645 z y u) (Eq.symm h1)))
theorem e15660 [FlexibleAll X] (x y z : X) : (b x y) = z → (s (T y x) x) = z :=
  fun h1 => (e12442 x (s (T y x) x) z (Eq.trans (congrArg (fun j : X => (b x j)) (e12874 x y)) h1))
theorem e15661 [Identities X] [FlexibleAll X] (x y z : X) : (s (T (x*(K y z)) y) y) = ((b y x)*(K y z)) :=
  (e15660 y (x*(K y z)) ((b y x)*(K y z)) (e2461 y x z))
theorem e15662 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(K y z)) y) = ((b y x)*(T y z)) :=
  (Eq.symm (e15659 (T (x*(K y z)) y) y (b y x) z (e15661 x y z)))
theorem e15663 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T ((K z u)*w) z))) = (K x (y*((b z w)*(T z u)))) :=
  (Eq.trans (e14299 x y z u w z) (congrArg (fun j : X => (K x (y*j))) (e15662 w z u)))
theorem e15664 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x y) (s (T x y) z)) = (b x (s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e12541 x y z))) (e8780 x y (s x z)))
theorem e15665 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) (s (T (s y x) x) z)) = (b (s y x) (s (s y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (T (s y x) x) z))) (e43 y x))) (e15664 (s y x) x z))
theorem e15666 [Identities X] [FlexibleAll X] (x y z : X) : (b (s x y) (s (s x y) z)) = (b (b y x) (s (b y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b y x) (s j z))) (e43 x y))) (e15665 y x z)))
theorem e15667 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(z*(K y z)))) = u → (K x (z*y)) = u :=
  fun h1 => (e14173 x y z u (Eq.trans (Eq.symm (e14447 x y z z)) h1))
theorem e15668 [Identities X] (x y z u : X) : (K (s (s (x*y) x) (T z (T y x))) u) = (K (b z (s (x*y) x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (s (x*y) x) j) u)) (e4929 z x y))) (e10499 (s (x*y) x) z u))
theorem e15669 [Identities X] (x y z u w : X) : (K (s x (T y (T z u))) w) = (s w (T w (s x (T y z)))) :=
  (Eq.trans (e3296 (s x (T y (T z u))) w) (congrArg (fun j : X => (s w j)) (e15110 w x y z u)))
theorem e15670 [Identities X] (x y z u w : X) : (K (s x (T y (T z u))) w) = (K (s x (T y z)) w) :=
  (Eq.symm (e12439 (K (s x (T y z)) w) (s w (T w (s x (T y z)))) (K (s x (T y (T z u))) w) (e3296 (s x (T y z)) w) (e15669 x y z u w)))
theorem e15671 [Identities X] (x y z u : X) : (K (s (s (x*y) x) (T z y)) u) = (K (b z (s (x*y) x)) u) :=
  (Eq.symm (e12526 (K (b z (s (x*y) x)) u) (K (s (s (x*y) x) (T z (T y x))) u) (K (s (s (x*y) x) (T z y)) u) (Eq.symm (e15668 x y z u)) (e15670 (s (x*y) x) z y x u)))
theorem e15672 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s (s (y*z) y) (T u (T z y)))*w)) = (K x ((b u (s (y*z) y))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((s (s (y*z) y) j)*w))) (e4929 u y z))) (e13793 x (s (y*z) y) u w))
theorem e15673 [Identities X] (x y z u w v5 : X) : (K x (((K (K y z) u)*w)*v5)) = (K x (w*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13664 u w v5 (K y z)))) (e10951 x (L u w v5) y z (((K (K y z) u)*w)*v5))))
theorem e15674 [Identities X] (x y z u w v5 : X) : (K x ((s y (T z (K u w)))*v5)) = (K x ((s y z)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*v5))) (e15108 (K u w) z y))) (e15673 x u w (T z y) (s y z) v5))
theorem e15675 [Identities X] (x y z u w v5 : X) : (K x ((s y (T z (T u w)))*v5)) = (K x ((s y (T z u))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((s y j)*v5))) (e2581 z u w))) (e15674 x y (T z u) u w v5))
theorem e15676 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s (s (y*z) y) (T u z))*w)) = (K x ((b u (s (y*z) y))*w)) :=
  (Eq.symm (e12526 (K x ((b u (s (y*z) y))*w)) (K x ((s (s (y*z) y) (T u (T z y)))*w)) (K x ((s (s (y*z) y) (T u z))*w)) (Eq.symm (e15672 x y z u w)) (e15675 x (s (y*z) y) u z y w)))
theorem e15677 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b y (s (z*u) z))*(w*(K (s (s (z*u) z) (T y u)) w)))) = (K x (w*(s (s (z*u) z) (T y u)))) :=
  (Eq.symm (e15667 x (s (s (z*u) z) (T y u)) w (K x ((b y (s (z*u) z))*(w*(K (s (s (z*u) z) (T y u)) w)))) (e15676 x z u y (w*(K (s (s (z*u) z) (T y u)) w)))))
theorem e15678 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b y (s (z*u) z))*(w*(K (b y (s (z*u) z)) w)))) = (K x (w*(s (s (z*u) z) (T y u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((b y (s (z*u) z))*(w*j)))) (e15671 z u y w))) (e15677 x y z u w))
theorem e15679 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s (s (z*u) z) (T w u)))) = (K x (y*(b w (s (z*u) z)))) :=
  (Eq.symm (e15667 x (b w (s (z*u) z)) y (K x (y*(s (s (z*u) z) (T w u)))) (e15678 x w z u y)))
theorem e15680 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((K (b z (1:X)) u)*w))) = v5 → (K x (y*(w*(K u z)))) = v5 :=
  fun h1 => (e14210 x y u z w v5 (Eq.trans (congrArg (fun j : X => (K x (y*(j*w)))) (Eq.symm (e12488 z u))) h1))
theorem e15681 [Identities X] (x y z u w v5 : X) : (K x (y*((K z (T u w))*v5))) = (K x (y*((K z u)*v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e10989 z u v5 w))) (e14212 x y ((K z u)*v5) z u w))
theorem e15682 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(K u (T w v5))))) = (K x (y*((K u w)*z))) :=
  (e12526 (K x (y*(z*(K u (T w v5))))) (K x (y*((K u (T w v5))*z))) (K x (y*((K u w)*z))) (Eq.symm (e13829 x y u (T w v5) z)) (e15681 x y u w v5 z))
theorem e15683 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(z*(s (u*w) u)))) = (K x (y*(z*(T w u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*(T j u))))) (e53 u w))) (e14281 x y z (s (u*w) u) u)))
theorem e15684 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((b (s (z*u) z) (s (s (z*u) z) w))*(T u z)))) = (K x (y*((s (s (z*u) z) w)*(K (b w (1:X)) (s (z*u) z))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e6846 (s (z*u) z) w))) (e15683 x y (b (s (z*u) z) (s (s (z*u) z) w)) z u)))
theorem e15685 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((b (s (z*u) z) (s (s (z*u) z) w))*(T u z)))) = (K x (y*((s (s (z*u) z) w)*(K (b w (1:X)) (T u z))))) :=
  (Eq.trans (e15684 x y z u w) (congrArg (fun j : X => (K x (y*((s (s (z*u) z) w)*j)))) (e8303 (b w (1:X)) z u)))
theorem e15686 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((K (b z (1:X)) u)*(s (s (w*u) w) z)))) = (K x (y*((b (s (w*u) w) (s (s (w*u) w) z))*(T u w)))) :=
  (e12439 (K x (y*((K (b z (1:X)) u)*(s (s (w*u) w) z)))) (K x (y*((s (s (w*u) w) z)*(K (b z (1:X)) (T u w))))) (K x (y*((b (s (w*u) w) (s (s (w*u) w) z))*(T u w)))) (Eq.symm (e15682 x y (s (s (w*u) w) z) (b z (1:X)) u w)) (e15685 x y w u z))
theorem e15687 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((b (s (z*u) z) (s (s (z*u) z) w))*(T u z)))) = (K x (y*((s (s (z*u) z) w)*(K u w)))) :=
  (Eq.symm (e15680 x y w u (s (s (z*u) z) w) (K x (y*((b (s (z*u) z) (s (s (z*u) z) w))*(T u z)))) (e15686 x y w u z)))
theorem e15688 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((b (s (z*u) z) (s (s (z*u) z) w))*(T u z)))) = (K x (y*(s (s (z*u) z) (T w u)))) :=
  (Eq.trans (e15687 x y z u w) (congrArg (fun j : X => (K x (y*j))) (e5349 (s (z*u) z) w u)))
theorem e15689 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((b (s (z*u) z) (s (s (z*u) z) w))*(T u z)))) = (K x (y*(b w (s (z*u) z)))) :=
  (Eq.symm (e12439 (K x (y*(b w (s (z*u) z)))) (K x (y*(s (s (z*u) z) (T w u)))) (K x (y*((b (s (z*u) z) (s (s (z*u) z) w))*(T u z)))) (Eq.symm (e15679 x y z u w)) (e15688 x y z u w)))
theorem e15690 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((b (b z (z*u)) (s (b z (z*u)) w))*(T u z)))) = (K x (y*(b w (s (z*u) z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*(T u z))))) (e15666 (z*u) z w))) (e15689 x y z u w))
theorem e15691 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((b z (s (b u (u*z)) w))*(T z u)))) = (K x (y*(b w (s (u*z) u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*((b j (s (b u (u*z)) w))*(T z u))))) (e9 u z))) (e15690 x y u z w))
theorem e15692 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z (s (u*w) u)))) = (K x (y*((b w (s w z))*(T w u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*((b w (s j z))*(T w u))))) (e9 u w))) (e15691 x y w u z)))
theorem e15693 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T ((K z u)*(s z w)) z))) = (K x (y*(b w (s (u*z) u)))) :=
  (e12439 (K x (y*(T ((K z u)*(s z w)) z))) (K x (y*((b z (s z w))*(T z u)))) (K x (y*(b w (s (u*z) u)))) (e15663 x y z u (s z w)) (e15692 x y w u z))
theorem e15694 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T (s (T z u) w) z))) = (K x (y*(b w (s (u*z) u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(T j z)))) (e12541 z u w))) (e15693 x y z u w))
theorem e15695 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z (s (u*w) u)))) = (K x (y*(b z (T w u)))) :=
  (Eq.symm (e12526 (K x (y*(b z (T w u)))) (K x (y*(T (s (T w u) z) w))) (K x (y*(b z (s (u*w) u)))) (Eq.symm (e15658 x y w u z)) (e15694 x y w u z)))
theorem e15696 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z (T u (b w (1:X)))))) = (K x (y*(b z (T u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b z j)))) (Eq.symm (e12481 u w)))) (e15695 x y z w u))
theorem e15697 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z (T (u*w) (b w (1:X)))))) = (K x (y*(b z ((T u w)*w)))) :=
  (Eq.trans (e15696 x y z (u*w) w) (congrArg (fun j : X => (K x (y*(b z j)))) (e12921 u w)))
theorem e15698 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z ((T u w)*w)))) = (K x (y*(b z (w*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b z j)))) (e15093 u w))) (e15697 x y z u w)))
theorem e15699 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((T y (b ((T z u)*u) w))*(b w (u*z)))) = (K x ((b w ((T z u)*u))*y)) :=
  (Eq.symm (e15656 x y ((T z u)*u) w (K x ((T y (b ((T z u)*u) w))*(b w (u*z)))) (e15698 x (T y (b ((T z u)*u) w)) w z u)))
theorem e15700 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((T y (b (z*u) w))*(b w (z*u)))) = (K x ((b w ((T u z)*z))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(b w (z*u))))) (e15651 y u z w))) (e15699 x y u z w))
theorem e15701 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((b y ((T z u)*u))*w)) = v5 → (K x ((b y (u*z))*w)) = v5 :=
  fun h1 => (e15656 x w (u*z) y v5 (Eq.trans (e15700 x w u z y) h1))
theorem e15702 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (((K x y)*z)*u) w) = (K ((z*(K x y))*u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e12831 z (K x y) u))) (e14576 z x y (((K x y)*z)*u) w)))
theorem e15703 (x y z : X) : (L x (1:X) y) = z → x = z :=
  fun h1 => (e12492 x (1:X) y z (Eq.trans h1 (Eq.symm (e2343 z y))))
theorem e15704 [Identities X] [FlexibleAll X] (x y z : X) : (T (s x y) x) = z → (b y x) = z :=
  fun h1 => (e15703 (b y x) (b y x) z (Eq.trans (e15337 y x (1:X)) h1))
theorem e15705 [Identities X] [FlexibleAll X] (x y z u : X) : (T (K x y) z) = u → (b ((K y x)*z) z) = u :=
  fun h1 => (e15704 z ((K y x)*z) u (Eq.trans (congrArg (fun j : X => (T j z)) (e2831 z y x)) h1))
theorem e15706 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K x y)*(K z u)) (K z u)) = (K y x) :=
  (e15705 y x (K z u) (K y x) (e13992 y x z u))
theorem e15707 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((K x y)*(K z u)) w) = (K y x) → (K z u) = w :=
  fun h1 => (e12576 ((K x y)*(K z u)) (K z u) w (Eq.trans (e15706 x y z u) (Eq.symm h1)))
theorem e15708 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (s ((K x y)*z) u) w) = (K (s z ((K y x)*u)) w) :=
  (Eq.symm (e15707 (s ((K x y)*z) u) w (s z ((K y x)*u)) w (K (s ((K x y)*z) u) w) (e13943 (K (s ((K x y)*z) u) w) z y x u w)))
theorem e15709 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (s ((K x y)*z) u) w) = (K (z*(b u (K x y))) w) :=
  (Eq.symm (e12439 (K (z*(b u (K x y))) w) (K (s z ((K y x)*u)) w) (K (s ((K x y)*z) u) w) (Eq.symm (e13867 z y x u w)) (e15708 x y z u w)))
theorem e15710 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(b (s (1:X) y) (K z u))) w) = (K (((K z u)*x)*y) w) :=
  (Eq.symm (e12526 (K (((K z u)*x)*y) w) (K (s ((K z u)*x) (s (1:X) y)) w) (K (x*(b (s (1:X) y) (K z u))) w) (Eq.symm (e11969 ((K z u)*x) y w)) (e15709 z u x (s (1:X) y) w)))
theorem e15711 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (((K x y)*z)*u) w) = (K (z*(u*(K x y))) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (z*j) w)) (e9074 u x y))) (e15710 z u x y w)))
theorem e15712 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((x*(K y z))*u) w) = (K (x*(u*(K y z))) w) :=
  (e12526 (K ((x*(K y z))*u) w) (K (((K y z)*x)*u) w) (K (x*(u*(K y z))) w) (Eq.symm (e15702 y z x u w)) (e15711 y z x u w))
theorem e15713 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (y*z))*(u*(K z y))) w) = (K ((b x (z*y))*u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*u) w)) (e13823 x y z))) (e15712 (b x (y*z)) z y u w)))
theorem e15714 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x y)*(z*(K y u))) w) = (K ((b x (T y u))*z) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) w)) (e12933 x y u))) (e15712 (b x y) y u z w)))
theorem e15715 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (y*z))*(u*(K z y))) w) = (K ((b x (T (y*z) y))*u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b x (y*z))*(u*j)) w)) (e12585 y z))) (e15714 x (y*z) u y w))
theorem e15716 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T (y*z) y))*u) w) = (K ((b x (z*y))*u) w) :=
  (Eq.symm (e12526 (K ((b x (z*y))*u) w) (K ((b x (y*z))*(u*(K z y))) w) (K ((b x (T (y*z) y))*u) w) (Eq.symm (e15713 x y z u w)) (e15715 x y z u w)))
theorem e15717 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (x*(y*(K z u))) w) = v5 → (K ((K z u)*(x*y)) w) = v5 :=
  fun h1 => (e13597 (x*y) z u w v5 (Eq.trans (e13602 x y z u w) h1))
theorem e15718 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*((b z x)*u)) w) = (K ((b z (T x y))*u) w) :=
  (e15717 (b z x) u x y w (K ((b z (T x y))*u) w) (e15714 z x u y w))
theorem e15719 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*((b z y)*u)) w) = (K ((b z (T y x))*u) w) :=
  (e13871 y x ((b z y)*u) w (K ((b z (T y x))*u) w) (e15718 y x z u w))
theorem e15720 [Identities X] (x y z u w : X) : ((x*y)*(K z (K u (L w y x)))) = (x*((K z (K u w))*y)) :=
  (Eq.trans (e4874 x y z u w) (congrArg (fun j : X => (x*j)) (Eq.symm (e10988 z u w y))))
theorem e15721 [Identities X] (x y z u w v5 : X) : (K (x*((K y (K z u))*w)) v5) = (K (x*w) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j v5)) (e15720 x w y z u))) (e14306 (x*w) y z (L u w x) v5))
theorem e15722 [Identities X] (x y z u w v5 : X) : (K (x*((K y (T z u))*w)) v5) = (K (x*((K y z)*w)) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) v5)) (e4562 u z y w))) (e15721 x u z y ((K y z)*w) v5))
theorem e15723 [Identities X] (x y z u w v5 : X) : (K (x*((K y (T (z*y) u))*w)) v5) = (K (x*((K y (y*z))*w)) v5) :=
  (Eq.trans (e15722 x y (z*y) u w v5) (congrArg (fun j : X => (K (x*(j*w)) v5)) (e3050 y z)))
theorem e15724 [Identities X] (x y z u w : X) : (K (x*((K y (y*z))*u)) w) = (K (x*(u*(K y (z*y)))) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) w)) (e2595 y (z*y) u))) (e15723 x y z u u w)))
theorem e15725 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(y*(K z (u*z)))) w) = (K ((K z u)*(x*y)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*(x*y)) w)) (e12723 z u))) (e13603 z (u*z) x y w)))
theorem e15726 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*((K y (y*z))*u)) w) = (K ((K y z)*(x*u)) w) :=
  (e12526 (K (x*((K y (y*z))*u)) w) (K (x*(u*(K y (z*y)))) w) (K ((K y z)*(x*u)) w) (e15724 x y z u w) (e15725 x u y z w))
theorem e15727 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x (b y (1:X)))*(z*u)) w) = (K (z*((K x (b y x))*u)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (z*(j*u)) w)) (e7745 x y))) (e15726 z x (b y (1:X)) u w)))
theorem e15728 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*((K y (b z y))*u)) w) = (K ((K z y)*(x*u)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*(x*u)) w)) (e12487 y z))) (e15727 y z x u w)))
theorem e15729 [Identities X] (x y z : X) : (K x (b (y*z) (z*x))) = (K x (b (T y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (Eq.symm (e13 y z)))) (e4217 x z (y*z))))
theorem e15730 [Identities X] (x y z : X) : (T (b x y) (b (b x y) z)) = (T (b x y) (b y (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) j)) (e215 x y z))) (e3035 (b x y) (b (b x y) z) x)))
theorem e15731 [Identities X] (x y z : X) : (T (b x y) (b y (x*z))) = (b (b (b x y) z) z) :=
  (Eq.symm (e12456 (b x y) z (T (b x y) (b y (x*z))) (e15730 x y z)))
theorem e15732 [Identities X] (x y z : X) : (K x (T (b y x) (y*z))) = (K x (b (b (b y x) z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e15731 y x z))) (e3369 x (b y x) (y*z))))
theorem e15733 [Identities X] (x y z : X) : (K x (T (b y x) (y*z))) = (K x (T (b y x) z)) :=
  (Eq.symm (e12439 (K x (T (b y x) z)) (K x (b (b (b y x) z) z)) (K x (T (b y x) (y*z))) (Eq.symm (e2839 x (b y x) z)) (e15732 x y z)))
theorem e15734 [Identities X] (x y z : X) : (K x (T (b y x) (y*z))) = (K x (b (y*z) (z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*z) (j*x)))) (e9 y z))) (e3174 x (y*z) y)))
theorem e15735 [Identities X] (x y z : X) : (K x (b (y*z) (z*x))) = (K x (T (b y x) z)) :=
  (Eq.symm (e12526 (K x (T (b y x) z)) (K x (T (b y x) (y*z))) (K x (b (y*z) (z*x))) (Eq.symm (e15733 x y z)) (e15734 x y z)))
theorem e15736 [Identities X] (x y z : X) : (K x (T (b y x) z)) = (K x (b (T y z) x)) :=
  (Eq.symm (e12526 (K x (b (T y z) x)) (K x (b (y*z) (z*x))) (K x (T (b y x) z)) (Eq.symm (e15729 x y z)) (e15735 x y z)))
theorem e15737 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(b (z*u) u))) = (K x (s y (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (Eq.symm (e13 z u)))) (e15334 x y u (z*u))))
theorem e15738 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (b z u))*((b z (1:X))*u))) = (K x (((b z (1:X))*u)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*((b z (1:X))*u)))) (e14155 y z u))) (e14516 x y ((b z (1:X))*u)))
theorem e15739 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((y*x)*z)) = (K x ((x*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12831 x y z))) (e12979 x y ((y*x)*z))))
theorem e15740 [Identities X] [FlexibleAll X] (x y z : X) : (K ((x*y)*z) y) = (K ((y*x)*z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e12831 y x z))) (e2748 y x ((x*y)*z))))
theorem e15741 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (y*z)) z) = (K (b x (z*y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) z)) (e12464 z y))) (e3724 x (z*y) z))
theorem e15742 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (y*z)) y) = (K (y*(b x z)) y) :=
  (e12526 (K (b x (y*z)) y) (K (b x (z*y)) y) (K (y*(b x z)) y) (Eq.symm (e15741 x z y)) (e3130 x z y))
theorem e15743 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b (b y (1:X)) z)) x) = (K (y*(x*z)) x) :=
  (e12526 (K (x*(b (b y (1:X)) z)) x) (K (b (b y (1:X)) (x*z)) x) (K (y*(x*z)) x) (Eq.symm (e15742 (b y (1:X)) x z)) (e14848 y (x*z) x))
theorem e15744 [Identities X] (x y z u : X) : (K (x*(b (T y z) u)) z) = (K (x*(b y u)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) z)) (e15104 y u z))) (e3373 x (b y u) z (T y (b y u))))
theorem e15745 [Identities X] (x y z : X) : (K (b x (y*(z*x))) x) = (K (y*z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e1576 y z x))) (e8973 (y*(z*x)) x z y)))
theorem e15746 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (y*(z*x))) x) = (K (x*(b (b y x) z)) x) :=
  (Eq.symm (e12526 (K (x*(b (b y x) z)) x) (K (b (b y x) (z*x)) x) (K (b x (y*(z*x))) x) (Eq.symm (e3130 (b y x) z x)) (e13633 y x (z*x))))
theorem e15747 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b (b y x) z)) x) = (K (y*z) x) :=
  (Eq.symm (e12526 (K (y*z) x) (K (b x (y*(z*x))) x) (K (x*(b (b y x) z)) x) (Eq.symm (e15745 x y z)) (e15746 x y z)))
theorem e15748 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b (T y x) z)) x) = (K ((b y x)*z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(b j z)) x)) (Eq.symm (e12460 y x)))) (e15747 x (b y x) z))
theorem e15749 [Identities X] [FlexibleAll X] (x y z : X) : (K ((b x y)*z) y) = (K (y*(b x z)) y) :=
  (Eq.symm (e12526 (K (y*(b x z)) y) (K (y*(b (T x y) z)) y) (K ((b x y)*z) y) (Eq.symm (e15744 y x y z)) (e15748 y x z)))
theorem e15750 [Identities X] [FlexibleAll X] (x y z : X) : (K (s x (b y (1:X))) z) = (K (x*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) z)) (e12437 y))) (e13866 x (b y (1:X)) z)))
theorem e15751 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x ((b y x)*z)) x) = u → (K (b y z) x) = u :=
  fun h1 => (e13732 (K (b y z) x) x (b y z) u (Eq.trans (Eq.symm (e13630 x y z (K (b y z) x))) h1))
theorem e15752 [Identities X] [FlexibleAll X] (x y z : X) : (K (s (b x y) z) y) = (K (b x (b z y)) y) :=
  (Eq.symm (e15751 y x (b z y) (K (s (b x y) z) y) (e14988 y (b x y) z)))
theorem e15753 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (b (b y (1:X)) z)) z) = (K ((b x z)*y) z) :=
  (Eq.symm (e12526 (K ((b x z)*y) z) (K (s (b x z) (b y (1:X))) z) (K (b x (b (b y (1:X)) z)) z) (Eq.symm (e15750 (b x z) y z)) (e15752 x z (b y (1:X)))))
theorem e15754 [Identities X] [FlexibleAll X] (x y z : X) : (K ((b (b x (1:X)) y)*z) y) = (K (x*(b (b z (1:X)) y)) y) :=
  (Eq.symm (e12526 (K (x*(b (b z (1:X)) y)) y) (K (b (b x (1:X)) (b (b z (1:X)) y)) y) (K ((b (b x (1:X)) y)*z) y) (Eq.symm (e14848 x (b (b z (1:X)) y) y)) (e15753 (b x (1:X)) z y)))
theorem e15755 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b (b y (1:X)) z)) z) = (K (z*(b (b x (1:X)) y)) z) :=
  (Eq.symm (e12526 (K (z*(b (b x (1:X)) y)) z) (K ((b (b x (1:X)) z)*y) z) (K (x*(b (b y (1:X)) z)) z) (Eq.symm (e15749 (b x (1:X)) z y)) (e15754 x z y)))
theorem e15756 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b (b y (1:X)) z)) z) = (K (x*(z*y)) z) :=
  (Eq.symm (e12439 (K (x*(z*y)) z) (K (z*(b (b x (1:X)) y)) z) (K (x*(b (b y (1:X)) z)) z) (Eq.symm (e15743 z x y)) (e15755 x y z)))
theorem e15757 [Identities X] [FlexibleAll X] (x y z : X) : ((K (x*y) x)*(K z (K x y))) = (K (x*y) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) x)*(K z j))) (e12907 x y))) (e3956 (x*y) x z))
theorem e15758 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (x*(b x ((b y x)*z))) x)*(K u (K x (b y z)))) = (K (x*(b x ((b y x)*z))) (T x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*(b x ((b y x)*z))) x)*(K u j))) (e13629 x y z))) (e15757 x (b x ((b y x)*z)) u))
theorem e15759 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(b x ((b y x)*z))) (T x u)) = ((K ((b y x)*z) x)*(K u (K x (b y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j x)*(K u (K x (b y z))))) (e3 x ((b y x)*z)))) (e15758 x y z u)))
theorem e15760 [Identities X] [FlexibleAll X] (x y z u : X) : ((K ((b x y)*z) y)*(K u (K y (b x z)))) = (K ((b x y)*z) (T y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T y u))) (e3 y ((b x y)*z)))) (e15759 y x z u)))
theorem e15761 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (x*(b y z)) x)*(K u (K x (b y z)))) = (K ((b y x)*z) (T x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (K x (b y z))))) (e15749 y x z))) (e15760 y x z u))
theorem e15762 [Identities X] (x y z : X) : (K (x*y) (K x z)) = (K z (K x y)) :=
  (e12439 (K (x*y) (K x z)) (K y (K x z)) (K z (K x y)) (e3193 x y z) (e2585 z x y))
theorem e15763 [Identities X] (x y z u : X) : ((K x y)*(K x (K y z))) = u → (K x (T y z)) = u :=
  fun h1 => (e13651 x y z u (Eq.trans (Eq.symm (e2584 x y z)) h1))
theorem e15764 [Identities X] (x y z u : X) : ((K (x*y) x)*(K z (K x y))) = u → (K (x*y) (T x z)) = u :=
  fun h1 => (e15763 (x*y) x z u (Eq.trans (congrArg (fun j : X => ((K (x*y) x)*j)) (e15762 x y z)) h1))
theorem e15765 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x y)*z) (T y u)) = w → (K (y*(b x z)) (T y u)) = w :=
  fun h1 => (e15764 y (b x z) u w (Eq.trans (e15761 y x z u) h1))
theorem e15766 [Identities X] (x y : X) : ((b x (b (s (1:X) y) x))*(T x y)) = (b (s (1:X) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (b (s (1:X) y) x))*(T x j))) (e97 (1:X) y))) (e15147 x (s (1:X) y)))
theorem e15767 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x (1:X)) x)*((K y (b y (1:X)))*z)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(j*z))) (Eq.symm (e12688 y (1:X))))) (e12689 x (1:X) z))
theorem e15768 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (b x (1:X)))*(b (s (1:X) y) z)) = (b (b y (1:X)) z) :=
  (e12425 (K (b y (1:X)) y) ((K x (b x (1:X)))*(b (s (1:X) y) z)) (b (s (1:X) y) z) (b (b y (1:X)) z) (e15767 y x (b (s (1:X) y) z)) (e2904 y (1:X) z))
theorem e15769 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (b x (1:X)))*(y*(b (s (1:X) z) u))) = (y*(b (b z (1:X)) u)) :=
  (Eq.trans (e3408 x y (b (s (1:X) z) u)) (congrArg (fun j : X => (y*j)) (e15768 x z u)))
theorem e15770 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((a x y x)*z) u) = (K z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e12646 z (1:X) x y))) (e2513 z (1:X) u))
theorem e15771 [Identities X] [FlexibleAll X] (x y z : X) : (K ((K x (b x (1:X)))*y) z) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*y) z)) (Eq.symm (e13814 x (1:X) (1:X))))) (e15770 (1:X) (1:X) y z))
theorem e15772 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(b (s (1:X) y) z)) u) = (K (x*(b (b y (1:X)) z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e15769 (1:X) x y z))) (e15771 (1:X) (x*(b (s (1:X) y) z)) u)))
theorem e15773 [Identities X] (x y z : X) : (b ((K x y)*z) (y*z)) = (T (T y z) x) :=
  (e12519 (y*z) (T (T y z) x) ((K x y)*z) (e10204 y z x))
theorem e15774 [Identities X] (x y z : X) : (T (T x y) (b x (b z x))) = (b ((K (b z (1:X)) x)*y) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*y) (x*y))) (e9673 x z))) (e15773 (b x (b z x)) x y)))
theorem e15775 [Identities X] (x y z : X) : (T (T x y) (b x (b z x))) = (T (T x y) (b z (1:X))) :=
  (Eq.symm (e12439 (T (T x y) (b z (1:X))) (b ((K (b z (1:X)) x)*y) (x*y)) (T (T x y) (b x (b z x))) (Eq.symm (e15773 (b z (1:X)) x y)) (e15774 x y z)))
theorem e15776 [Identities X] (x y z : X) : (K (x*(y*z)) (T z y)) = (K ((y*z)*x) z) :=
  (e12526 (K (x*(y*z)) (T z y)) (K (x*(y*z)) (T z (y*z))) (K ((y*z)*x) z) (Eq.symm (e9401 (x*(y*z)) z y)) (e5155 x (y*z) z))
theorem e15777 [Identities X] (x y z : X) : (K (x*(b (s (1:X) y) z)) (T (T z y) (b z (b (s (1:X) y) z)))) = (K (((b z (b (s (1:X) y) z))*(T z y))*x) (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) (T (T z y) (b z (b (s (1:X) y) z))))) (e15766 z y))) (e15776 x (b z (b (s (1:X) y) z)) (T z y)))
theorem e15778 [Identities X] (x y z : X) : (K (((b x (b (s (1:X) y) x))*(T x y))*z) (T x y)) = (K (z*(b (s (1:X) y) x)) (T (T x y) (b (s (1:X) y) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (z*(b (s (1:X) y) x)) j)) (e15775 x y (s (1:X) y)))) (e15777 z y x)))
theorem e15779 [Identities X] (x y z : X) : (K (((b x (b (s (1:X) y) x))*(T x y))*z) (T x y)) = (K (z*(b (s (1:X) y) x)) (T (T x y) y)) :=
  (Eq.trans (e15778 x y z) (congrArg (fun j : X => (K (z*(b (s (1:X) y) x)) (T (T x y) j))) (e97 (1:X) y)))
theorem e15780 [Identities X] (x y z : X) : (K (((b x (b (s (1:X) y) x))*(T x y))*z) (T x y)) = (K (z*(b (s (1:X) y) x)) x) :=
  (Eq.symm (e12439 (K (z*(b (s (1:X) y) x)) x) (K (z*(b (s (1:X) y) x)) (T (T x y) y)) (K (((b x (b (s (1:X) y) x))*(T x y))*z) (T x y)) (Eq.symm (e3181 (z*(b (s (1:X) y) x)) x y)) (e15779 x y z)))
theorem e15781 [Identities X] [FlexibleAll X] (x y z : X) : (K (((b x (b (s (1:X) y) x))*(T x y))*z) (T x y)) = (K (z*(b (b y (1:X)) x)) x) :=
  (Eq.symm (e12439 (K (z*(b (b y (1:X)) x)) x) (K (z*(b (s (1:X) y) x)) x) (K (((b x (b (s (1:X) y) x))*(T x y))*z) (T x y)) (Eq.symm (e15772 z y x x)) (e15780 x y z)))
theorem e15782 [Identities X] [FlexibleAll X] (x y z : X) : (K ((b (s (1:X) x) y)*z) (T y x)) = (K (z*(b (b x (1:X)) y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) (T y x))) (e15766 y x))) (e15781 y x z))
theorem e15783 [Identities X] [FlexibleAll X] (x y z : X) : (K ((b (b x (1:X)) y)*z) (T y x)) = (K (z*(b (b x (1:X)) y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b j y)*z) (T y x))) (e12528 x))) (e15782 x y z))
theorem e15784 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b (b y (1:X)) z)) (T x y)) = (K (z*(b (b y (1:X)) x)) x) :=
  (e15765 (b y (1:X)) x z y (K (z*(b (b y (1:X)) x)) x) (e15783 y x z))
theorem e15785 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K ((K x y)*(b z (u*x))) w) = (s v5 ((K w (b z (u*(T x y))))*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s v5 (j*v5))) (e14521 w x y z u))) (e2831 v5 w ((K x y)*(b z (u*x))))))
theorem e15786 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(b z (u*x))) w) = (K (b z (u*(T x y))) w) :=
  (Eq.symm (e12439 (K (b z (u*(T x y))) w) (s (1:X) ((K w (b z (u*(T x y))))*(1:X))) (K ((K x y)*(b z (u*x))) w) (Eq.symm (e2831 (1:X) w (b z (u*(T x y))))) (e15785 x y z u w (1:X))))
theorem e15787 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x (y*(T z u))) (T z w)) = (K (b x (y*z)) (T z w)) :=
  (Eq.symm (e12526 (K (b x (y*z)) (T z w)) (K ((K z u)*(b x (y*z))) (T z w)) (K (b x (y*(T z u))) (T z w)) (Eq.symm (e14700 z u (b x (y*z)) w)) (e15786 z u x y (T z w))))
theorem e15788 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((T x y)*(b z u)) (T x y)) = (K (b z (u*x)) (T x y)) :=
  (e12526 (K ((T x y)*(b z u)) (T x y)) (K (b z (u*(T x y))) (T x y)) (K (b z (u*x)) (T x y)) (Eq.symm (e3130 z u (T x y))) (e15787 z u x y y))
theorem e15789 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (y*z)) (T z u)) = (K (z*(b x y)) (T z u)) :=
  (Eq.symm (e12526 (K (z*(b x y)) (T z u)) (K ((T z u)*(b x y)) (T z u)) (K (b x (y*z)) (T z u)) (Eq.symm (e10417 z u (b x y) u)) (e15788 z u x y)))
theorem e15790 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(b (b y (1:X)) z)) (T x u)) = (K (y*(z*x)) (T x u)) :=
  (Eq.symm (e12526 (K (y*(z*x)) (T x u)) (K (b (b y (1:X)) (z*x)) (T x u)) (K (x*(b (b y (1:X)) z)) (T x u)) (Eq.symm (e14848 y (z*x) (T x u))) (e15789 (b y (1:X)) z x u)))
theorem e15791 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b (b y (1:X)) z)) z) = (K (y*(x*z)) (T z y)) :=
  (e12526 (K (x*(b (b y (1:X)) z)) z) (K (z*(b (b y (1:X)) x)) (T z y)) (K (y*(x*z)) (T z y)) (Eq.symm (e15784 z y x)) (e15790 z y x y))
theorem e15792 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(b (b y (1:X)) z)) z) = (K ((x*z)*y) z) :=
  (Eq.symm (e12439 (K ((x*z)*y) z) (K (y*(x*z)) (T z y)) (K (x*(b (b y (1:X)) z)) z) (Eq.symm (e4746 y (x*z) z)) (e15791 x y z)))
theorem e15793 [Identities X] [FlexibleAll X] (x y z : X) : (K ((x*y)*z) y) = (K (x*(y*z)) y) :=
  (Eq.symm (e12526 (K (x*(y*z)) y) (K (x*(b (b z (1:X)) y)) y) (K ((x*y)*z) y) (Eq.symm (e15756 x z y)) (e15792 x z y)))
theorem e15794 [Identities X] [FlexibleAll X] (x y z : X) : (K ((x*y)*z) x) = (K (y*(x*z)) x) :=
  (e12526 (K ((x*y)*z) x) (K ((y*x)*z) x) (K (y*(x*z)) x) (Eq.symm (e15740 y x z)) (e15793 y x z))
theorem e15795 [Identities X] [FlexibleAll X] (x y z u : X) : (s x ((K (y*(z*u)) z)*x)) = (K z ((z*y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*x))) (e15794 z y u))) (e2831 x ((z*y)*u) z))
theorem e15796 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((x*y)*z)) = (K x (y*(x*z))) :=
  (Eq.symm (e13653 (1:X) (y*(x*z)) x (K x ((x*y)*z)) (e15795 (1:X) y x z)))
theorem e15797 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((y*x)*z)) = (K x (y*(x*z))) :=
  (e12526 (K x ((y*x)*z)) (K x ((x*y)*z)) (K x (y*(x*z))) (e15739 x y z) (e15796 x y z))
theorem e15798 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((T y (b z x))*((b z (1:X))*x))) = (K x ((b z (1:X))*(x*y))) :=
  (e12526 (K x ((T y (b z x))*((b z (1:X))*x))) (K x (((b z (1:X))*x)*y)) (K x ((b z (1:X))*(x*y))) (e15738 x y z x) (e15797 x (b z (1:X)) y))
theorem e15799 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((T y (b z x))*((b z (1:X))*x))) = (K x (b z (x*y))) :=
  (Eq.symm (e12439 (K x (b z (x*y))) (K x ((b z (1:X))*(x*y))) (K x ((T y (b z x))*((b z (1:X))*x))) (Eq.symm (e14151 x z (x*y))) (e15798 x y z)))
theorem e15800 [Identities X] (x y z : X) : (K x (b x (b y (x*z)))) = (K x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e9 x z))) (e3449 x y (x*z))))
theorem e15801 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (x*z))) = (K x (b y z)) :=
  (e14038 x (b y (x*z)) (K x (b y z)) (e15800 x y z))
theorem e15802 [Identities X] [FlexibleAll X] (x y z : X) : (K x y) = z → (K x (x*y)) = z :=
  fun h1 => (e14038 x (x*y) z (Eq.trans (congrArg (fun j : X => (K x j)) (e9 x y)) h1))
theorem e15803 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (x*z))) = u → (K x (x*(b y z))) = u :=
  fun h1 => (e15802 x (b y z) u (Eq.trans (Eq.symm (e15801 x y z)) h1))
theorem e15804 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (b z x))*((b z (1:X))*x))) = u → (K x (x*(b z y))) = u :=
  fun h1 => (e15803 x z y u (Eq.trans (Eq.symm (e15799 x y z)) h1))
theorem e15805 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((T y (b z x))*(b z x))) = (K x (x*(b z y))) :=
  (Eq.symm (e15804 x y z (K x ((T y (b z x))*(b z x))) (e15089 x (T y (b z x)) z x)))
theorem e15806 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((b y x)*z)) = (K x (x*(b y z))) :=
  (e14173 x z (b y x) (K x (x*(b y z))) (e15805 x z y))
theorem e15807 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(y*(K z (x*y)))) u) = (K (x*y) (T u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e14207 z x y))) (e2601 z (x*y) u))
theorem e15808 [Identities X] (x y z : X) : (L (b x (y*z)) x (K z y)) = (b ((K z y)*x) (z*y)) :=
  (Eq.trans (e209 x (y*z) (K z y)) (congrArg (fun j : X => (b ((K z y)*x) j)) (e2881 z y)))
theorem e15809 [Identities X] [FlexibleAll X] (x y z : X) : (b ((K x y)*z) y) = ((b z y)*(K y x)) :=
  (e12439 (b ((K x y)*z) y) (b z (T y x)) ((b z y)*(K y x)) (e12544 x y z) (e12933 z y x))
theorem e15810 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x y) (K z y)) = (b ((K z y)*x) y) :=
  (e12439 (s (b x y) (K z y)) ((b x y)*(K y z)) (b ((K z y)*x) y) (e2795 (b x y) z y) (e15809 z y x))
theorem e15811 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y x)) = ((K y x)*x) :=
  (e12596 y x ((K y x)*x) (e6762 y x))
theorem e15812 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K x y)*z) (T y (b x y))) = u → (L (b z y) z (K x y)) = u :=
  fun h1 => (e12500 (K x y) z y u (Eq.trans (congrArg (fun j : X => (b ((K x y)*z) j)) (Eq.symm (e15811 y x))) h1))
theorem e15813 [Identities X] [FlexibleAll X] (x y z : X) : (b x (T y (b z y))) = ((b x y)*(K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e12562 y z))) (e12933 x y (b z y))))
theorem e15814 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) x (K z y)) = ((b ((K z y)*x) y)*(K z y)) :=
  (e15812 z y x ((b ((K z y)*x) y)*(K z y)) (e15813 ((K z y)*x) y z))
theorem e15815 [Identities X] [FlexibleAll X] (x y z : X) : (s (L (b x y) x (K z y)) (K z y)) = (b ((K z y)*x) y) :=
  (e19 (b ((K z y)*x) y) (K z y) (L (b x y) x (K z y)) (Eq.symm (e15814 x y z)))
theorem e15816 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) x (K z y)) = (b x y) :=
  (Eq.symm (e13025 (b x y) (K z y) (b ((K z y)*x) y) (L (b x y) x (K z y)) (e15810 x y z) (e15815 x y z)))
theorem e15817 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (y*z)) x (K z y)) = (b x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (y*z)) x j)) (e12723 z y))) (e15816 x (y*z) z))
theorem e15818 [Identities X] [FlexibleAll X] (x y z : X) : (b ((K x y)*z) (x*y)) = (b z (y*x)) :=
  (e12526 (b ((K x y)*z) (x*y)) (L (b z (y*x)) z (K x y)) (b z (y*x)) (Eq.symm (e15808 z y x)) (e15817 z y x))
theorem e15819 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (b z (y*x))) = ((K x y)*z) :=
  (e12495 ((K x y)*z) (x*y) (b z (y*x)) (e15818 x y z))
theorem e15820 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(s (y*x) z)) = (s (x*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e97 (y*x) z))) (e15819 x y (s (y*x) z))))
theorem e15821 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(s (s (y*x) z) x)) = (s (s (x*y) z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e15820 x y z))) (e10048 x y (s (y*x) z))))
theorem e15822 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (T (b y z) z) u)) = w → (K x (s (s z y) u)) = w :=
  fun h1 => (e13736 x z y u w (Eq.trans (e13785 x z (b y z) u) h1))
theorem e15823 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (T (s z u) z))) = (K x (y*(b (b u z) (K x w)))) :=
  (Eq.symm (e12526 (K x (y*(b (b u z) (K x w)))) (K x (y*(b (T (s z u) z) (K x w)))) (K x (s y (T (s z u) z))) (Eq.symm (e15341 x y z u (K x w))) (e13803 x y (T (s z u) z) w)))
theorem e15824 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (T (s z u) z))) = (K x (s y (b u z))) :=
  (Eq.symm (e12439 (K x (s y (b u z))) (K x (y*(b (b u z) (K x (1:X))))) (K x (s y (T (s z u) z))) (Eq.symm (e13803 x y (b u z) (1:X))) (e15823 x y z u (1:X))))
theorem e15825 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (b (T z u) (z*u)))) = (K x (s y (T u (z*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (T j (z*u))))) (e450 z u))) (e15824 x y (z*u) (T z u))))
theorem e15826 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (T z (u*z)))) = (K x (s y (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e9330 u z))) (e15825 x y u z)))
theorem e15827 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T (b z (1:X)) u))) = w → (K x (s y (T z u))) = w :=
  fun h1 => (e13735 x y (T z u) w (Eq.trans (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e13229 z u))) h1))
theorem e15828 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T ((b y (1:X))*z) u)) = (K x (T (b y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b j z) u))) (e12437 y))) (e9078 x (b y (1:X)) z u)))
theorem e15829 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T y (L z u w))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13960 y z u w))) (e13460 x (T y z) u w z))
theorem e15830 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (z*u))*(T (b u (1:X)) (z*u)))) = (K x (T ((b u (1:X))*y) (L z u (b u (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T ((b u (1:X))*y) j))) (e12698 z u))) (e14184 x (b u (1:X)) y (z*u))))
theorem e15831 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (z*u))*(T (b u (1:X)) (z*u)))) = (K x (T ((b u (1:X))*y) z)) :=
  (Eq.symm (e12439 (K x (T ((b u (1:X))*y) z)) (K x (T ((b u (1:X))*y) (L z u (b u (1:X))))) (K x ((T y (z*u))*(T (b u (1:X)) (z*u)))) (Eq.symm (e15829 x ((b u (1:X))*y) z u (b u (1:X)))) (e15830 x y z u)))
theorem e15832 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T y (z*u))*(T (b u (1:X)) (z*u)))) = (K x (T (b u y) z)) :=
  (Eq.symm (e12439 (K x (T (b u y) z)) (K x (T ((b u (1:X))*y) z)) (K x ((T y (z*u))*(T (b u (1:X)) (z*u)))) (Eq.symm (e15828 x u y z)) (e15831 x y z u)))
theorem e15833 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (z*u)) (T u (z*u)))) = (K x (T (b u y) z)) :=
  (e15827 x (T y (z*u)) u (z*u) (K x (T (b u y) z)) (e15832 x y z u))
theorem e15834 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y (z*u)) (T u z))) = (K x (T (b u y) z)) :=
  (e12526 (K x (s (T y (z*u)) (T u z))) (K x (s (T y (z*u)) (T u (z*u)))) (K x (T (b u y) z)) (Eq.symm (e15826 x (T y (z*u)) u z)) (e15833 x y z u))
theorem e15835 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b y (b z (u*y))) u)) = (K x (s (s (u*y) z) (T y u))) :=
  (Eq.symm (e15822 x z (u*y) (T y u) (K x (T (b y (b z (u*y))) u)) (e15834 x (b z (u*y)) u y)))
theorem e15836 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((K y z)*(s (s (z*y) u) y))) = (K x (T (b y (b u (z*y))) z)) :=
  (e12439 (K x ((K y z)*(s (s (z*y) u) y))) (K x (s (s (z*y) u) (T y z))) (K x (T (b y (b u (z*y))) z)) (e13770 x y z (s (z*y) u)) (e15835 x y u z))
theorem e15837 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b y (b z (u*y))) u)) = (K x (s (s (y*u) z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e15821 y u z))) (e15836 x y u z)))
theorem e15838 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (b y (T z (b y (1:X)))) u)) = w → (K x (s (s z y) u)) = w :=
  fun h1 => (e13736 x z y u w (Eq.trans (congrArg (fun j : X => (K x (s j u))) (Eq.symm (e2158 y z))) h1))
theorem e15839 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y (b z (u*w))))*(K x (b y (b (b u z) w)))) = (K x (s (b (b u z) w) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (b y (b (b u z) w))))) (e14965 x y u z w))) (e3339 x y (b (b u z) w)))
theorem e15840 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (b z u)))*(K x (b y (b (b y z) u)))) = (K x (s (b (b y z) u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(K x (b y (b (b y z) u))))) (e15801 y z u))) (e15839 x y z y u))
theorem e15841 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (b z u)))*(K x (b y (b (b y y) ((b z y)*u))))) = (K x (s (b (b y y) ((b z y)*u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(K x (b y (b (b y y) ((b z y)*u)))))) (e13629 y z u))) (e15840 x y y ((b z y)*u)))
theorem e15842 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (b (b y y) ((b z y)*u)) y)) = ((K x (K y (b z u)))*(K x (b y (b (1:X) ((b z y)*u))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (b z u)))*(K x (b y (b j ((b z y)*u)))))) (e243 y))) (e15841 x y z u)))
theorem e15843 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (b (b y y) ((b z y)*u)) y)) = ((K x (K y (b z u)))*(K x (b y ((b z y)*u)))) :=
  (Eq.trans (e15842 x y z u) (congrArg (fun j : X => ((K x (K y (b z u)))*(K x (b y j)))) (e10 ((b z y)*u))))
theorem e15844 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (b z u)))*(K x (b y ((b z y)*u)))) = (K x (s (b (1:X) ((b z y)*u)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (b j ((b z y)*u)) y))) (e243 y))) (e15843 x y z u)))
theorem e15845 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (b z u)))*(K x (b y ((b z y)*u)))) = (K x (s ((b z y)*u) y)) :=
  (Eq.trans (e15844 x y z u) (congrArg (fun j : X => (K x (s j y))) (e10 ((b z y)*u))))
theorem e15846 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y x) = ((K z u)*(K (z*u) z)) :=
  (e12425 (K u z) (a x y x) (K (z*u) z) ((K z u)*(K (z*u) z)) (Eq.symm (e12586 z u x y)) (e2615 u z (K (z*u) z)))
theorem e15847 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y x) = ((K z (b z u))*(K u z)) :=
  (Eq.trans (e15846 x y z (b z u)) (congrArg (fun j : X => ((K z (b z u))*(K j z))) (e3 z u)))
theorem e15848 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b x y)) = ((a z u z)*(K x y)) :=
  (Eq.symm (e2501 (K x (b x y)) y x (a z u z) (Eq.symm (e15847 z u x y))))
theorem e15849 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b ((a x y x)*z) ((a u w u)*v5)) = (b z v5) :=
  (e874 (a u w u) z v5 ((a x y x)*z) (b z v5) (e12667 u w z (b z v5) x y))
theorem e15850 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b ((a x y x)*z) (((a u w u)*v5)*v6)) = (b z (v5*v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x y x)*z) j)) (e12667 (1:X) (1:X) v5 v6 u w))) (e15849 x y z (1:X) (1:X) (v5*v6)))
theorem e15851 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b ((a x y x)*(z*u)) (((a w v5 w)*z)*(u*v6))) = (L v6 u ((a w v5 w)*z)) :=
  (Eq.symm (Eq.trans (e30 v6 u ((a w v5 w)*z)) (congrArg (fun j : X => (b j (((a w v5 w)*z)*(u*v6)))) (Eq.symm (e12667 x y z u w v5)))))
theorem e15852 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y ((a z u z)*w)) = (b (w*y) (w*(y*x))) :=
  (Eq.symm (e12526 (b (w*y) (w*(y*x))) (b ((a (1:X) (1:X) (1:X))*(w*y)) (((a z u z)*w)*(y*x))) (L x y ((a z u z)*w)) (Eq.symm (e15850 (1:X) (1:X) (w*y) z u w (y*x))) (e15851 (1:X) (1:X) w y z u x)))
theorem e15853 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y ((a z u z)*w)) = (L x y w) :=
  (Eq.symm (e12439 (L x y w) (b (w*y) (w*(y*x))) (L x y ((a z u z)*w)) (e30 x y w) (e15852 x y z u w)))
theorem e15854 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z (b z u))) = (L x y (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e15848 z u (1:X) (1:X))))) (e15853 x y (1:X) (1:X) (K z u)))
theorem e15855 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K (b z u) u)) = (L x y (K u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e12525 z u u)))) (e15854 x y u z))
theorem e15856 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K (b z (1:X)) u)) = (L x y (K (b z u) u)) :=
  (Eq.symm (Eq.trans (e15855 x y z u) (congrArg (fun j : X => (L x y j)) (Eq.symm (e12488 z u)))))
theorem e15857 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K (b z (1:X)) u)) = (L x y (K u z)) :=
  (Eq.symm (e12439 (L x y (K u z)) (L x y (K (b z u) u)) (L x y (K (b z (1:X)) u)) (Eq.symm (e15855 x y z u)) (e15856 x y z u)))
theorem e15858 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z (b u (1:X)))) = (L x y (K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y (K j z))) (e12437 u))) (e15857 x y (b u (1:X)) z)))
theorem e15859 [Identities X] (x y z u : X) : ((T x y)*(K z (T u x))) = ((K z u)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e11255 z u x y))) (e2557 (T x y) z u))
theorem e15860 [Identities X] [FlexibleAll X] (x y : X) : (K (b x (1:X)) (b y (1:X))) = (K x y) :=
  (Eq.symm (e12439 (K x y) (K y (b x (1:X))) (K (b x (1:X)) (b y (1:X))) (Eq.symm (e12487 y x)) (e12487 (b x (1:X)) y)))
theorem e15861 [Identities X] [FlexibleAll X] (x y z : X) : (K x y) = z → (K (b y (1:X)) x) = z :=
  fun h1 => (e12524 x (b y (1:X)) z (Eq.trans (e15860 x y) h1))
theorem e15862 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (1:X)) (L y z u)) = (K y (L x z u)) :=
  (e15861 (L y z u) x (K y (L x z u)) (e7216 y z u x))
theorem e15863 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z u)) = w → (K (L x z u) y) = w :=
  fun h1 => (e12524 y (L x z u) w (Eq.trans (e15862 y x z u) h1))
theorem e15864 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (L x (K y z) u) w) = (K x w) :=
  (e15863 x w (K y z) u (K x w) (e13467 x w y z u))
theorem e15865 [Identities X] (x y z u w : X) : ((K (L x (K y (T z x)) u) w)*(((K y z)*x)*u)) = (((T x w)*(K y (T z x)))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (L x (K y (T z x)) u) w)*(j*u))) (e2557 x y z))) (e12032 x (K y (T z x)) u w))
theorem e15866 [Identities X] [FlexibleAll X] (x y z u w : X) : (((T x y)*(K z (T u x)))*w) = ((K x y)*(((K z u)*x)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(((K z u)*x)*w))) (e15864 x z (T u x) w y))) (e15865 x z u w y)))
theorem e15867 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(((K z u)*x)*w)) = (((K z u)*(T x y))*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e15859 x y z u))) (e15866 x y z u w)))
theorem e15868 [Identities X] (x y z u : X) : ((K x y)*((K z u)*x)) = ((K z u)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z u)*x))) (e11087 x y z u))) (e2760 x y (K z u)))
theorem e15869 [Identities X] (x y z u w : X) : (b ((K x y)*(T z u)) ((K z u)*(((K x y)*z)*w))) = (L w ((K x y)*z) (K z u)) :=
  (Eq.symm (Eq.trans (e30 w ((K x y)*z) (K z u)) (congrArg (fun j : X => (b j ((K z u)*(((K x y)*z)*w)))) (e15868 z u x y))))
theorem e15870 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((K x y)*(T z u)) (((K x y)*(T z u))*w)) = (L w ((K x y)*z) (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K x y)*(T z u)) j)) (e15867 z u x y w))) (e15869 x y z u w))
theorem e15871 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x ((K y z)*u) (K u w)) = v5 → x = v5 :=
  fun h1 => (e12442 ((K y z)*(T u w)) x v5 (Eq.trans (e15870 y z u w x) h1))

end AimBound.Cert
