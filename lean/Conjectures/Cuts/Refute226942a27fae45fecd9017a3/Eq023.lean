import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq022

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:6729. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e13312 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (L y z u) y)) = (a x z (K y u)) :=
  (e12439 (K x (b (L y z u) y)) (K x (a u z y)) (a x z (K y u)) (e9042 x y z u) (e13311 x z y u))
theorem e13313 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (b (y*z) u) (b z (b y u)))) = (a x z (K (b z (b y u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (b z (b y u))))) (e212 z y u))) (e13312 x (b z (b y u)) z y))
theorem e13314 [Identities X] (x y z u : X) : (a x y (K (b z u) z)) = (a u y (K z x)) :=
  (e12439 (a x y (K (b z u) z)) (a x y (K u z)) (a u y (K z x)) (e7526 x y z u) (e9066 u y z x))
theorem e13315 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (b x (1:X)) x)*(b y ((z*(s (1:X) z))*u))) = (b y u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e12689 x z u))) (e8249 y x ((z*(s (1:X) z))*u))))
theorem e13316 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K (b x (1:X)) x)*y) z) = (b y ((u*(s (1:X) u))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K (b x (1:X)) x)*y) j)) (e12689 x u z))) (e1997 x y ((u*(s (1:X) u))*z)))
theorem e13317 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*((K (b y (1:X)) y)*z)) u) = (b (x*z) ((w*(s (1:X) w))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e3415 y x z))) (e13316 y (x*z) u w))
theorem e13318 [Identities X] (x y z : X) : (b x (y*(K (b z (1:X)) z))) = ((K (b z (1:X)) z)*(b x y)) :=
  (e12467 ((K (b z (1:X)) z)*(b x y)) ((b x y)*(K (b z (1:X)) z)) (b x (y*(K (b z (1:X)) z))) (e579 z (b x y)) (e3412 x y z))
theorem e13319 [Identities X] (x y z u : X) : (b x (y*((K (b z (1:X)) z)*u))) = ((K (b z (1:X)) z)*(b x (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3410 y u z))) (e13318 x (y*u) z))
theorem e13320 [Identities X] (x y z u : X) : (b (x*((K (b y (1:X)) y)*(z*u))) ((x*z)*((K (b y (1:X)) y)*u))) = (a x z ((K (b y (1:X)) y)*u)) :=
  (Eq.symm (Eq.trans (e267 x z ((K (b y (1:X)) y)*u)) (congrArg (fun j : X => (b (x*j) ((x*z)*((K (b y (1:X)) y)*u)))) (Eq.symm (e3415 y z u)))))
theorem e13321 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(b (y*((K (b x (1:X)) x)*(z*u))) ((y*z)*u))) = (a y z ((K (b x (1:X)) x)*u)) :=
  (e12526 ((K (b x (1:X)) x)*(b (y*((K (b x (1:X)) x)*(z*u))) ((y*z)*u))) (b (y*((K (b x (1:X)) x)*(z*u))) ((y*z)*((K (b x (1:X)) x)*u))) (a y z ((K (b x (1:X)) x)*u)) (Eq.symm (e13319 (y*((K (b x (1:X)) x)*(z*u))) (y*z) x u)) (e13320 y x z u))
theorem e13322 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K (b x (1:X)) x)*(b (y*(z*u)) ((w*(s (1:X) w))*((y*z)*u)))) = (a y z ((K (b x (1:X)) x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e13317 y x (z*u) ((y*z)*u) w))) (e13321 x y z u))
theorem e13323 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y ((K (b z (1:X)) z)*u)) = (b (x*(y*u)) ((x*y)*u)) :=
  (Eq.symm (e12526 (b (x*(y*u)) ((x*y)*u)) ((K (b z (1:X)) z)*(b (x*(y*u)) (((1:X)*(s (1:X) (1:X)))*((x*y)*u)))) (a x y ((K (b z (1:X)) z)*u)) (Eq.symm (e13315 z (x*(y*u)) (1:X) ((x*y)*u))) (e13322 z x y u (1:X))))
theorem e13324 (x y z u : X) : (b (x*(y*z)) ((x*y)*z)) = u → (a x y z) = u :=
  fun h1 => (Eq.symm (e12498 (x*(y*z)) (a x y z) u (Eq.trans (congrArg (fun j : X => (b (x*(y*z)) j)) (e4587 x y z)) h1)))
theorem e13325 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y ((K (b z (1:X)) z)*u)) = w → (a x y u) = w :=
  fun h1 => (e13324 x y u w (Eq.trans (Eq.symm (e13323 x y z u)) h1))
theorem e13326 (x y z : X) : (s (x*y) y) = z → z = x :=
  fun h1 => (e12469 x (1:X) z (Eq.trans (Eq.symm (e22 x y (1:X))) h1))
theorem e13327 (x y z : X) : (s x (b y x)) = z → z = y :=
  fun h1 => (e13326 y (b y x) z (Eq.trans (congrArg (fun j : X => (s j (b y x))) (e3 y x)) h1))
theorem e13328 [Identities X] (x y z u : X) : (s x (K y z)) = u → (x*(K z y)) = u :=
  fun h1 => (Eq.symm (e13327 x (x*(K z y)) u (Eq.trans (congrArg (fun j : X => (s x j)) (e2475 x z y)) h1)))
theorem e13329 [Identities X] (x y z u : X) : (s x (K y (b y (b z u)))) = (x*(K (b z (b y u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e3449 y z u))) (e2795 x y (b z (b y u))))
theorem e13330 [Identities X] (x y z u : X) : (x*(K (b y (b z u)) z)) = (x*(K (b z (b y u)) z)) :=
  (Eq.symm (e13328 x z (b z (b y u)) (x*(K (b y (b z u)) z)) (e13329 x z y u)))
theorem e13331 [Identities X] (x y z u w v5 : X) : ((x*y)*(K z (K u w))) = v5 → (x*(y*(K z (K u w)))) = v5 :=
  fun h1 => (e13194 x y (K z (K u w)) v5 (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (e12419 z u w y x)) h1))
theorem e13332 [Identities X] (x y z u : X) : ((K x y)*(T (K y x) z)) = u → (K z (K x y)) = u :=
  fun h1 => (Eq.symm (e12453 x y (K z (K x y)) u (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e2559 y x z)) h1)))
theorem e13333 [Identities X] (x y z u : X) : ((T (K x y) z)*(K y x)) = u → (K z (K y x)) = u :=
  fun h1 => (e13332 y x z u (Eq.trans (Eq.symm (e10466 x y z x)) h1))
theorem e13334 [Identities X] (x y z u : X) : (K (K x y) z) = u → (K z (K y x)) = u :=
  fun h1 => (e13333 x y z u (Eq.trans (e2540 x y z) h1))
theorem e13335 [Identities X] (x y z u : X) : (K x (K y z)) = u → (K x (K z y)) = u :=
  fun h1 => (e13334 y z x u (Eq.trans (e3652 y z x) h1))
theorem e13336 [Identities X] (x y z u : X) : (K x (K (T y z) u)) = (K x (K y u)) :=
  (e13335 x u (T y z) (K x (K y u)) (e10821 x u y z))
theorem e13337 [Identities X] (x y z u : X) : (K x (T (K y z) u)) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2521 y u z))) (e13336 x y u z))
theorem e13338 [Identities X] (x y z u : X) : (x*(K y (T z x))) = u → ((K y z)*x) = u :=
  fun h1 => (e12580 x (K y z) u (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e2558 y z x))) h1))
theorem e13339 [Identities X] (x y z u w : X) : (x*(K y (K z u))) = w → ((K y (K z u))*x) = w :=
  fun h1 => (e13338 x y (K z u) w (Eq.trans (congrArg (fun j : X => (x*j)) (e13337 y z u x)) h1))
theorem e13340 [Identities X] (x y z u : X) : ((L x y (K z u))*(y*(K z u))) = ((x*y)*(K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(K z u)))) (e10916 x y z u))) (e72 x y (K z u)))
theorem e13341 [Identities X] (x y z u w : X) : ((x*y)*(K z (K u w))) = (x*(y*(K z (K u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(K z (K u w))))) (e13177 x y z u w))) (e13340 x y z (K u w))))
theorem e13342 [Identities X] (x y z u w : X) : ((K x (K y z))*(u*w)) = (u*(w*(K x (K y z)))) :=
  (e13339 (u*w) x y z (u*(w*(K x (K y z)))) (e13341 u w x y z))
theorem e13343 [Identities X] (x y z u w : X) : ((K x (K y z))*(u*w)) = (u*((K x (K y z))*w)) :=
  (Eq.trans (e13342 x y z u w) (congrArg (fun j : X => (u*j)) (Eq.symm (e10988 x y z w))))
theorem e13344 [Identities X] (x y z u w : X) : (b (b (K x (K y z)) u) w) = (b u ((K x (K y z))*w)) :=
  (Eq.symm (e12526 (b u ((K x (K y z))*w)) (L (b (b (K x (K y z)) u) w) (b (K x (K y z)) u) (K x (K y z))) (b (b (K x (K y z)) u) w) (Eq.symm (e215 (K x (K y z)) u w)) (e13177 (b (b (K x (K y z)) u) w) (b (K x (K y z)) u) x y z)))
theorem e13345 [Identities X] (x y z u w : X) : (b ((K x (K y z))*u) w) = (b u ((K x (K y z))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e10933 x y z u))) (e13344 x y z u w))
theorem e13346 [Identities X] (x y z u w : X) : (b x ((K y (K z u))*w)) = ((b x w)*(K y (K z u))) :=
  (e874 (K y (K z u)) x w x ((b x w)*(K y (K z u))) (e13342 y z u x (b x w)))
theorem e13347 [Identities X] (x y z u w : X) : (b ((K x (K y z))*u) w) = ((b u w)*(K x (K y z))) :=
  (e12526 (b ((K x (K y z))*u) w) (b u ((K x (K y z))*w)) ((b u w)*(K x (K y z))) (e13345 x y z u w) (e13346 u x y z w))
theorem e13348 [Identities X] (x y z u w v5 : X) : (b (x*((K y (K z u))*w)) v5) = ((b (x*w) v5)*(K y (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j v5)) (e13343 y z u x w))) (e13347 y z u (x*w) v5))
theorem e13349 [Identities X] (x y z u w v5 : X) : (b x (y*(z*(K u (K w v5))))) = ((b x (y*z))*(K u (K w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e13342 u w v5 y z))) (e13346 x u w v5 (y*z)))
theorem e13350 [Identities X] (x y z u w v5 : X) : (b (x*((K y (K z u))*(w*v5))) ((x*w)*(v5*(K y (K z u))))) = (a x w (v5*(K y (K z u)))) :=
  (Eq.symm (Eq.trans (e267 x w (v5*(K y (K z u)))) (congrArg (fun j : X => (b (x*j) ((x*w)*(v5*(K y (K z u)))))) (Eq.symm (e13342 y z u w v5)))))
theorem e13351 [Identities X] (x y z u w v5 : X) : ((b (x*((K y (K z u))*(w*v5))) ((x*w)*v5))*(K y (K z u))) = (a x w (v5*(K y (K z u)))) :=
  (e12526 ((b (x*((K y (K z u))*(w*v5))) ((x*w)*v5))*(K y (K z u))) (b (x*((K y (K z u))*(w*v5))) ((x*w)*(v5*(K y (K z u))))) (a x w (v5*(K y (K z u)))) (Eq.symm (e13349 (x*((K y (K z u))*(w*v5))) (x*w) v5 y z u)) (e13350 x y z u w v5))
theorem e13352 [Identities X] (x y z u w v5 : X) : (((b (x*(y*z)) ((x*y)*z))*(K u (K w v5)))*(K u (K w v5))) = (a x y (z*(K u (K w v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (K w v5)))) (e13348 x u w v5 (y*z) ((x*y)*z)))) (e13351 x u w v5 y z))
theorem e13353 [Identities X] (x y z u w v5 : X) : (((a x y z)*(K u (K w v5)))*(K u (K w v5))) = (a x y (z*(K u (K w v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(K u (K w v5)))*(K u (K w v5)))) (Eq.symm (e267 x y z)))) (e13352 x y z u w v5))
theorem e13354 [Identities X] (x y z u w v5 : X) : ((a x y z)*((K u (K w v5))*(K u (K w v5)))) = (a x y (z*(K u (K w v5)))) :=
  (e13331 (a x y z) (K u (K w v5)) u w v5 (a x y (z*(K u (K w v5)))) (e13353 x y z u w v5))
theorem e13355 [Identities X] (x y z u w v5 : X) : (a x y (z*(K u (K w v5)))) = ((a x y z)*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (e7437 u w v5))) (e13354 x y z u w v5)))
theorem e13356 [Identities X] (x y z u w v5 : X) : (a x y (z*(K u (K w v5)))) = (a x y z) :=
  (Eq.symm (e12439 (a x y z) ((a x y z)*(1:X)) (a x y (z*(K u (K w v5)))) (Eq.symm (e11 (a x y z))) (e13355 x y z u w v5)))
theorem e13357 [Identities X] (x y z u w v5 : X) : (a x y ((K z (K u w))*v5)) = (a x y v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12554 v5 z (K u w)))) (e13356 x y v5 (T z v5) u w))
theorem e13358 [Identities X] (x y z u w v5 v6 v7 : X) : (a x y ((K z (K u w))*(K (b v5 (b v6 v7)) v5))) = (a x y (K (b v6 (b v5 v7)) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e13330 (K z (K u w)) v6 v5 v7))) (e13357 x y z u w (K (b v6 (b v5 v7)) v5)))
theorem e13359 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z (b u w)) u)) = (a x y (K (b u (b z w)) u)) :=
  (Eq.symm (e13325 x y (K (1:X) (1:X)) (K (b u (b z w)) u) (a x y (K (b z (b u w)) u)) (e13358 x y (b (K (1:X) (1:X)) (1:X)) (1:X) (1:X) u z w)))
theorem e13360 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z (b u w)) u)) = (a (b z w) y (K u x)) :=
  (Eq.symm (e12439 (a (b z w) y (K u x)) (a x y (K (b u (b z w)) u)) (a x y (K (b z (b u w)) u)) (Eq.symm (e13314 x y u (b z w))) (e13359 x y z u w)))
theorem e13361 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (b (y*z) u) (b z (b y u)))) = (a (b z u) z (K y x)) :=
  (e12526 (K x (b (b (y*z) u) (b z (b y u)))) (a x z (K (b z (b y u)) y)) (a (b z u) z (K y x)) (e13313 x y z u) (e13360 x z z y u))
theorem e13362 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (x*y) z (K u w)) = (a w z (K (y*x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a w z j)) (e4746 x y u))) (e13297 w z (x*y) u x)))
theorem e13363 [Identities X] [FlexibleAll X] (x y : X) : (T ((b x (1:X))*y) (b x (1:X))) = (s (L y x (b x (1:X))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e12703 x y))) (e12803 x (L y x (b x (1:X)))))
theorem e13364 [Identities X] [FlexibleAll X] (x y : X) : (s (L x y (b y (1:X))) y) = (x*(b y (1:X))) :=
  (Eq.symm (e12581 (b y (1:X)) x (s (L x y (b y (1:X))) y) (e13363 y x)))
theorem e13365 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b z (1:X))) = (s (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e9068 x y z))) (e13364 (K x y) z)))
theorem e13366 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(s (K y x) z)) = (b z (1:X)) :=
  (e2616 y x (b z (1:X)) (s (K y x) z) (e13365 y x z))
theorem e13367 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (K y z)) (1:X)) = ((K z y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z y)*j)) (e165 (K y z) x))) (e13366 z y (b x (K y z)))))
theorem e13368 (x y z u : X) : (s x y) = ((s z u)*u) → (z*y) = x :=
  fun h1 => (e12801 (z*y) y x (Eq.trans (e22 z y u) (Eq.symm h1)))
theorem e13369 [Identities X] [FlexibleAll X] (x y : X) : (L (s x (b y (1:X))) y (b y (1:X))) = (x*y) :=
  (Eq.symm (e13368 (L (s x (b y (1:X))) y (b y (1:X))) y x (b y (1:X)) (e13364 (s x (b y (1:X))) y)))
theorem e13370 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s y (b z (1:X)))) = (K x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13369 y z))) (e9072 x (s y (b z (1:X))) z)))
theorem e13371 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y ((K z u)*w))) = (K x (y*(b w (K u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e13367 w u z))) (e13370 x y (b w (K u z))))
theorem e13372 [Identities X] (x y z u w : X) : (K x (s y ((K z u)*w))) = (K x (s y (w*(K z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6913 y w (K z u)))) (e10956 x (s y (w*(K z u))) w z u))
theorem e13373 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (z*(K u w)))) = (K x (y*(b z (K w u)))) :=
  (Eq.symm (e12526 (K x (y*(b z (K w u)))) (K x (s y ((K u w)*z))) (K x (s y (z*(K u w)))) (Eq.symm (e13371 x y u w z)) (e13372 x y u w z)))
theorem e13374 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (z*(T u w)) (K u w)))) = (K x (s y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e5592 z u w))) (e13373 x y (z*(T u w)) w u)))
theorem e13375 [Identities X] (x y z u w : X) : ((K x (K y z))*u) = w → (u*(K x (K y z))) = w :=
  fun h1 => (e12580 (K x (K y z)) u w (Eq.trans (congrArg (fun j : X => ((K x (K y z))*j)) (e10810 u x y z)) h1))
theorem e13376 [Identities X] (x y z u w : X) : ((K x (K y z))*u) = w → (u*(K y (K x z))) = w :=
  fun h1 => (e13375 y x z u w (Eq.trans (congrArg (fun j : X => (j*u)) (e2620 y x z)) h1))
theorem e13377 [Identities X] (x y z u w : X) : ((K x (K y z))*u) = w → ((K y (K z x))*w) = u :=
  fun h1 => (e2616 (K z x) y u w (Eq.trans (congrArg (fun j : X => (j*u)) (e2588 z x y)) h1))
theorem e13378 [Identities X] (x y z u w : X) : (K x (K (y*(K z u)) w)) = (K y (K x w)) :=
  (Eq.symm (e12439 (K y (K x w)) (K x (K y w)) (K x (K (y*(K z u)) w)) (e2620 y x w) (e11812 x y z u w)))
theorem e13379 [Identities X] (x y z u w : X) : ((K x (K y z))*(K y (s z (x*(K u w))))) = (K y (b (x*(K u w)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (s z (x*(K u w)))))) (e13378 y x u w z))) (e11125 y (x*(K u w)) z))
theorem e13380 (x y z : X) : (x*((b x (1:X))*y)) = z → (L y (b x (1:X)) x) = z :=
  fun h1 => (Eq.symm (e12452 x (L y (b x (1:X)) x) z (Eq.trans (congrArg (fun j : X => (x*j)) (e247 x y)) h1)))
theorem e13381 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b y (1:X))) = z → (L x (b y (1:X)) y) = z :=
  fun h1 => (e13380 y x z (Eq.trans (e12732 y x) h1))
theorem e13382 [Identities X] [FlexibleAll X] (x y z : X) : (L (K x y) (b z (1:X)) z) = (K x y) :=
  (e13381 (K x y) z (K x y) (e9068 x y z))
theorem e13383 [Identities X] [FlexibleAll X] (x y z u : X) : (L (K x (y*z)) (b u (1:X)) u) = (K x (b (b y (1:X)) z)) :=
  (e12439 (L (K x (y*z)) (b u (1:X)) u) (K x (y*z)) (K x (b (b y (1:X)) z)) (e13382 x (y*z) u) (e9073 x y z))
theorem e13384 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (b y (1:X)) z)) = u → (K x (y*z)) = u :=
  fun h1 => (e12849 (K x (y*z)) (b (1:X) (1:X)) u (Eq.trans (e13383 x y z (1:X)) h1))
theorem e13385 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b ((K y z)*u) w)) = v5 → (K x ((b u (K z y))*w)) = v5 :=
  fun h1 => (e13384 x (b u (K z y)) w v5 (Eq.trans (congrArg (fun j : X => (K x (b j w))) (e13367 u z y)) h1))
theorem e13386 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((K y z)*u) w)) = (K x (b (u*(K y z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12909 u (K y z) w))) (e10951 x u y z (b (u*(K y z)) w)))
theorem e13387 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (y*(K z u)) w)) = (K x ((b y (K u z))*w)) :=
  (Eq.symm (e13385 x z u y w (K x (b (y*(K z u)) w)) (e13386 x z u y w)))
theorem e13388 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b y (K z u))*(y*((K u z)*w)))) = (K x (L w (K u z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e30 w (K u z) y)))) (e13387 x y u z (y*((K u z)*w)))))
theorem e13389 [Identities X] (x y z u : X) : (K x ((K y z)*((K y z)*u))) = (K x u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2615 z y u))) (e10376 x z y ((K y z)*u))))
theorem e13390 [Identities X] (x y z : X) : (s ((T x y)*z) (x*z)) = (K x y) :=
  (Eq.symm (e12467 (s ((T x y)*z) (x*z)) (b x (T x y)) (K x y) (e1654 x y z) (e2348 x y)))
theorem e13391 [Identities X] (x y z u : X) : ((K x y)*(x*z)) = u → ((T x y)*z) = u :=
  fun h1 => (Eq.symm (e12469 ((T x y)*z) (x*z) u (Eq.trans (congrArg (fun j : X => (j*(x*z))) (e13390 x y z)) h1)))
theorem e13392 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y (K z u))*(z*w)) = v5 → ((T z (a x y u))*w) = v5 :=
  fun h1 => (e13391 z (a x y u) w v5 (Eq.trans (congrArg (fun j : X => (j*(z*w))) (Eq.symm (e12601 x y z u))) h1))
theorem e13393 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y (K z u))*(a z y u)) = ((a z y u)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a z y u)*j)) (e13159 x z y u))) (e77 (a z y u) x y (K z u))))
theorem e13394 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*w) = (w*(a x y (K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a x y (K z u)))) (e13177 w y x z u))) (e13393 w y x (K z u))))
theorem e13395 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K x w))) = ((T x (a z u w))*y) :=
  (Eq.symm (e13392 z u x w y ((x*y)*(a z u (K x w))) (e13394 z u x w (x*y))))
theorem e13396 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K x w))) = ((L x u (K w z))*y) :=
  (Eq.trans (e13395 x y z u w) (congrArg (fun j : X => (j*y)) (Eq.symm (e13160 x u w z))))
theorem e13397 [Identities X] (x y z : X) : (T (T x (y*z)) (K y z)) = (T x (T (y*z) y)) :=
  (e12526 (T (T x (y*z)) (K y z)) (T (T x (y*z)) (K y (y*z))) (T x (T (y*z) y)) (Eq.symm (e2685 (T x (y*z)) y z)) (e4747 x (y*z) y))
theorem e13398 [Identities X] (x y z : X) : (T (T x (y*z)) (K y z)) = (T x (z*y)) :=
  (Eq.symm (e12439 (T x (z*y)) (T x (T (y*z) y)) (T (T x (y*z)) (K y z)) (Eq.symm (e8978 x y z)) (e13397 x y z)))
theorem e13399 [Identities X] [FlexibleAll X] (x y z : X) : (s ((K x y)*z) (K x y)) = (T z (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T z j)) (e2399 x y))) (e12481 z (K x y))))
theorem e13400 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (K y z)) (K z y)) = u → x = u :=
  fun h1 => (e12595 (K y z) x u (Eq.trans (e13399 y z (T x (K y z))) h1))
theorem e13401 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (y*z)) (K y z)) = u → (T x (z*y)) = u :=
  fun h1 => (e13400 (T x (z*y)) z y u (Eq.trans (congrArg (fun j : X => (T j (K y z))) (e13398 x z y)) h1))
theorem e13402 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (T (y*z) y)) = u → (T x (z*y)) = u :=
  fun h1 => (e13401 x y z u (Eq.trans (e13397 x y z) h1))
theorem e13403 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((K y z)*u)) = w → (T x (u*(K y z))) = w :=
  fun h1 => (e13402 x (K y z) u w (Eq.trans (e11788 x ((K y z)*u) y z) h1))
theorem e13404 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((K y z)*u)) = w → (T x (u*(K z y))) = w :=
  fun h1 => (e13403 x z y u w (Eq.trans (e10280 x z y u) h1))
theorem e13405 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (K (a y z u) w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e12590 y z u w))) (e13178 x y z u w))
theorem e13406 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x (T (y*x) (K (a z u w) v5))) = (T y ((K v5 (a z u w))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (y*j) (K (a z u w) v5)))) (e13405 x z u w v5))) (e10277 x y (a z u w) v5))
theorem e13407 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((K y (a z u w))*v5)) = (b v5 (x*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b v5 j)) (e13405 (x*v5) z u w y))) (e13406 v5 x z u w y)))
theorem e13408 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((K y (a z u w))*v5)) = (T x v5) :=
  (Eq.symm (e12439 (T x v5) (b v5 (x*v5)) (T x ((K y (a z u w))*v5)) (e13 x v5) (e13407 x y z u w v5)))
theorem e13409 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (y*(K (a z u w) v5))) = (T x y) :=
  (e13404 x v5 (a z u w) y (T x y) (e13408 x v5 z u w y))
theorem e13410 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (y*(a z u (K w v5)))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (Eq.symm (e12590 z u w v5)))) (e13409 x y z u w v5))
theorem e13411 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(a z u (K w v5)))) = (b x (T x y)) :=
  (Eq.trans (e2348 x (y*(a z u (K w v5)))) (congrArg (fun j : X => (b x j)) (e13410 x y z u w v5)))
theorem e13412 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(a z u (K w v5)))) = (K x y) :=
  (Eq.symm (e12439 (K x y) (b x (T x y)) (K x (y*(a z u (K w v5)))) (e2348 x y) (e13411 x y z u w v5)))
theorem e13413 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((L y z (K u w))*v5)) = (K x (y*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13396 y v5 w z u))) (e13412 x (y*v5) w z y u))
theorem e13414 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (a y z u)) = w → (L x z (K u y)) = w :=
  fun h1 => (e13163 x y z u w (Eq.trans (e12602 x y z u) h1))
theorem e13415 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (s x (T y (a z u w))) y) = ((b y x)*(a z u (K w y))) :=
  (Eq.trans (e8813 x y (a z u w)) (congrArg (fun j : X => ((b y x)*j)) (Eq.symm (e12590 z u w y))))
theorem e13416 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x (K y z))*(a u w (K (b x (1:X)) y))) = (T (b x (K y z)) (a u w y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (K y z))*(a u w j))) (e3551 x y z))) (e12602 (b x (K y z)) u w y))
theorem e13417 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x (K y z))*(a u w (K y x))) = (T (b x (K y z)) (a u w y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (K y z))*(a u w j))) (e12488 x y))) (e13416 x y z u w))
theorem e13418 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (s (K x y) (T z (a u w x))) z) = (T (b z (K x y)) (a u w x)) :=
  (e12526 (T (s (K x y) (T z (a u w x))) z) ((b z (K x y))*(a u w (K x z))) (T (b z (K x y)) (a u w x)) (e13415 (K x y) z u w x) (e13417 z x y u w))
theorem e13419 [Identities X] (x y z u : X) : (T (s (K x y) (T z u)) z) = (b (T z u) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (K x y) j) z)) (e11788 z u x y))) (e9347 (K x y) z u))
theorem e13420 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b x (K y z)) (a u w y)) = (b (T x (a u w y)) (K y z)) :=
  (e12526 (T (b x (K y z)) (a u w y)) (T (s (K y z) (T x (a u w y))) x) (b (T x (a u w y)) (K y z)) (Eq.symm (e13418 y z x u w)) (e13419 y z x (a u w y)))
theorem e13421 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b x (K y z)) (a u w y)) = (b (L x w (K y u)) (K y z)) :=
  (Eq.trans (e13420 x y z u w) (congrArg (fun j : X => (b j (K y z))) (Eq.symm (e13160 x w y u))))
theorem e13422 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (K y z)) u (K y w)) = (b (L x u (K y w)) (K y z)) :=
  (e13414 (b x (K y z)) w u y (b (L x u (K y w)) (K y z)) (e13421 x y z w u))
theorem e13423 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((K y z)*u) w)) = (K x ((b u (K z y))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e13367 u z y))) (e9073 x (b u (K z y)) w))
theorem e13424 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((K (y*z) y)*u) w)) = (K x ((b u (K y z))*w)) :=
  (Eq.trans (e13423 x (y*z) y u w) (congrArg (fun j : X => (K x ((b u j)*w))) (e12907 y z)))
theorem e13425 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b y (K z (z*u)))*w)) = (K x ((b y (K z u))*w)) :=
  (e12526 (K x ((b y (K z (z*u)))*w)) (K x (b ((K (z*u) z)*y) w)) (K x ((b y (K z u))*w)) (Eq.symm (e13423 x (z*u) z y w)) (e13424 x z u y w))
theorem e13426 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (x*y))*(a z u z)) = (K x y) :=
  (e12526 ((K x (x*y))*(a z u z)) (K x (x*y)) (K x y) (e12574 (K x (x*y)) z u) (e12907 x y))
theorem e13427 (x y z u : X) : (s ((x*y)*z) (y*z)) = u → (R x y z) = u :=
  fun h1 => (Eq.symm (e13326 (R x y z) (y*z) u (Eq.trans (congrArg (fun j : X => (s j (y*z))) (e72 x y z)) h1)))
theorem e13428 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*y)*(a z u z)) = (x*((a w v5 w)*y)) :=
  (Eq.trans (e12651 x y z u (1:X)) (congrArg (fun j : X => (x*j)) (e12646 y (1:X) w v5)))
theorem e13429 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*y)*(a z u z)) = (x*(y*(a w v5 w))) :=
  (Eq.trans (e13428 x y z u w v5) (congrArg (fun j : X => (x*j)) (e5398 w v5 y)))
theorem e13430 [Identities X] (x y z u w : X) : (s (((x*y)*z)*(a u w u)) ((y*z)*(a u w u))) = (R x y z) :=
  (e12526 (s (((x*y)*z)*(a u w u)) ((y*z)*(a u w u))) (R (R x y z) (y*z) (a u w u)) (R x y z) (e4263 x y z (a u w u)) (e9656 (R x y z) (y*z) u w))
theorem e13431 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (s ((x*y)*(z*(a u w u))) ((y*z)*(a v5 v6 v5))) = (R x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((y*z)*(a v5 v6 v5)))) (e13429 (x*y) z v5 v6 u w))) (e13430 x y z v5 v6))
theorem e13432 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (s ((x*y)*(z*(a u w u))) (y*(z*(a v5 v6 v5)))) = (R x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*(z*(a u w u))) j)) (e13429 y z (1:X) (1:X) v5 v6))) (e13431 x y z u w (1:X) (1:X)))
theorem e13433 [Identities X] [FlexibleAll X] (x y z u w : X) : (R x y (z*(a u w u))) = (R x y z) :=
  (e13427 x y (z*(a u w u)) (R x y z) (e13432 x y z u w u w))
theorem e13434 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (K z (z*u))) = (R x y (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e13426 z u (1:X) (1:X)))) (e13433 x y (K z (z*u)) (1:X) (1:X))))
theorem e13435 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (K z (z*u))) = (L x y (K z u)) :=
  (e12526 (R x y (K z (z*u))) (R x y (K z u)) (L x y (K z u)) (e13434 x y z u) (e10916 x y z u))
theorem e13436 [Identities X] (x y z u w : X) : (K x ((K y z)*u)) = w → (K x ((K z y)*u)) = w :=
  fun h1 => (e12625 x ((K z y)*u) w (Eq.trans (e10375 x z y u) h1))
theorem e13437 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y (y*z))*u)) = w → (K x ((K z y)*u)) = w :=
  fun h1 => (e13436 x y z u w (Eq.trans (congrArg (fun j : X => (K x (j*u))) (Eq.symm (e12907 y z))) h1))
theorem e13438 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (s x y) z) y (b y (1:X))) = (T (x*(b y (1:X))) z) :=
  (Eq.trans (e41 (s x y) z y (b y (1:X))) (congrArg (fun j : X => (T j z)) (e12697 x y)))
theorem e13439 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*(b z (1:X))) u)) = (K x (T (s y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13438 y z u))) (e9072 x (T (s y z) u) z))
theorem e13440 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (s y (b z (1:X))) u)) = (K x (T (y*z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (y*j) u))) (e12437 z))) (e13439 x y (b z (1:X)) u)))
theorem e13441 (x y z : X) : (T x y) = (b y z) → (s z y) = x :=
  fun h1 => (e12483 (s z y) y x (Eq.trans (e43 z y) (Eq.symm h1)))
theorem e13442 [Identities X] [FlexibleAll X] (x y : X) : (T (b (b x (1:X)) y) x) = (s y (b x (1:X))) :=
  (Eq.symm (e13441 (T (b (b x (1:X)) y) x) (b x (1:X)) y (e12482 (b (b x (1:X)) y) x)))
theorem e13443 [Identities X] [FlexibleAll X] (x y z : X) : (K x (T (s y (b z (1:X))) z)) = (K x (b (b z (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j z))) (e13442 z y))) (e3181 x (b (b z (1:X)) y) z))
theorem e13444 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (s y (b z (1:X))) z)) = u → (K x (z*y)) = u :=
  fun h1 => (e13384 x z y u (Eq.trans (Eq.symm (e13443 x y z)) h1))
theorem e13445 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (y*z) z)) = u → (K x (z*y)) = u :=
  fun h1 => (e13444 x y z u (Eq.trans (e13440 x y z z) h1))
theorem e13446 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((K y z)*u)) = (K x (u*(K y z))) :=
  (e13445 x u (K y z) (K x (u*(K y z))) (e11087 x (u*(K y z)) y z))
theorem e13447 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(K z (z*u)))) = (K x ((K u z)*y)) :=
  (Eq.symm (e13437 x z u y (K x (y*(K z (z*u)))) (e13446 x z (z*u) y)))
theorem e13448 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (R y z (K u (u*w))) ((y*z)*(K u (u*w))))) = (K x ((K w u)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e809 y z (K u (u*w)))))) (e13447 x z u w))
theorem e13449 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (L y z (K u w)) ((y*z)*(K u (u*w))))) = (K x ((K w u)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j ((y*z)*(K u (u*w)))))) (e13435 y z u w))) (e13448 x y z u w))
theorem e13450 [Identities X] (x y z u : X) : (L (b x (y*(K z u))) x (K u z)) = (b ((K u z)*x) (T y (K z u))) :=
  (Eq.trans (e209 x (y*(K z u)) (K u z)) (congrArg (fun j : X => (b ((K u z)*x) j)) (e3615 u z y)))
theorem e13451 [Identities X] (x y z u w : X) : (b (x*y) (x*(y*(K z u)))) = w → (K z (L u y x)) = w :=
  fun h1 => (e12442 (x*y) (K z (L u y x)) w (Eq.trans (congrArg (fun j : X => (b (x*y) j)) (e12559 x y z u)) h1))
theorem e13452 [Identities X] (x y z u w : X) : (L (K x y) z u) = w → (K x (L y z u)) = w :=
  fun h1 => (e13451 u z x y w (Eq.trans (Eq.symm (e30 (K x y) z u)) h1))
theorem e13453 [Identities X] (x y z u w : X) : (K x (L (b y z) y u)) = w → (K x (L (b y z) z u)) = w :=
  fun h1 => (e13452 x (b y z) z u w (Eq.trans (e7176 x y z u) h1))
theorem e13454 [Identities X] (x y z u w v5 : X) : (K x (b ((K y z)*u) (T w (K z y)))) = v5 → (K x (L (b u (w*(K z y))) (w*(K z y)) (K y z))) = v5 :=
  fun h1 => (e13453 x u (w*(K z y)) (K y z) v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e13450 u w z y)) h1))
theorem e13455 [Identities X] (x y z u w : X) : (K x (L (b y (z*(K u w))) (z*(K u w)) (K w u))) = (K x (b ((K w u)*y) z)) :=
  (e13454 x w u y z (K x (b ((K w u)*y) z)) (e10952 x ((K w u)*y) z u w))
theorem e13456 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L (b y (z*(K u w))) (z*(K u w)) (K w u))) = v5 → (K x ((b y (K u w))*z)) = v5 :=
  fun h1 => (e13385 x w u y z v5 (Eq.trans (Eq.symm (e13455 x y z u w)) h1))
theorem e13457 [Identities X] (x y z u w : X) : ((a x y (K z u))*(K x u)) = w → (K x (L u y z)) = w :=
  fun h1 => (e13452 x u y z w (Eq.trans (Eq.symm (e11991 x y z u)) h1))
theorem e13458 [Identities X] (x y z u w : X) : ((a x y (K z u))*(K z x)) = w → (K z (L x y u)) = w :=
  fun h1 => (e13457 z y u x w (Eq.trans (congrArg (fun j : X => (j*(K z x))) (e9066 z y u x)) h1))
theorem e13459 [Identities X] (x y z u w v5 : X) : ((a x y (K z (K u w)))*v5) = v5 :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (Eq.symm (e12420 x y z u w)))) (e8 v5))
theorem e13460 [Identities X] (x y z u w : X) : (K x (L y z (K u w))) = (K x y) :=
  (e13458 y z x (K u w) (K x y) (e13459 y z x u w (K x y)))
theorem e13461 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y (z*(K u w)))) = (K x ((b y (K u w))*z)) :=
  (Eq.symm (e13456 x y z u w (K x (b y (z*(K u w)))) (e13460 x (b y (z*(K u w))) (z*(K u w)) w u)))
theorem e13462 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b (L y z (K u w)) (K u (u*w)))*(y*z))) = (K x ((K w u)*z)) :=
  (Eq.symm (e12526 (K x ((K w u)*z)) (K x (b (L y z (K u w)) ((y*z)*(K u (u*w))))) (K x ((b (L y z (K u w)) (K u (u*w)))*(y*z))) (Eq.symm (e13449 x y z u w)) (e13461 x (L y z (K u w)) (y*z) u (u*w))))
theorem e13463 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b (L y z (K u w)) (K u w))*(y*z))) = (K x ((K w u)*z)) :=
  (e12526 (K x ((b (L y z (K u w)) (K u w))*(y*z))) (K x ((b (L y z (K u w)) (K u (u*w)))*(y*z))) (K x ((K w u)*z)) (Eq.symm (e13425 x (L y z (K u w)) u w (y*z))) (e13462 x y z u w))
theorem e13464 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((L (b y (K z u)) w (K z u))*(y*w))) = (K x ((K u z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(y*w)))) (Eq.symm (e13422 y z u w u)))) (e13463 x y w z u))
theorem e13465 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b y (K z u))*(y*w))) = (K x ((K u z)*w)) :=
  (e12526 (K x ((b y (K z u))*(y*w))) (K x ((L (b y (K z u)) w (K z u))*(y*w))) (K x ((K u z)*w)) (Eq.symm (e13413 x (b y (K z u)) w z u (y*w))) (e13464 x y z u w))
theorem e13466 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b y (K z u))*(y*((K u z)*w)))) = (K x w) :=
  (Eq.symm (e12439 (K x w) (K x ((K u z)*((K u z)*w))) (K x ((b y (K z u))*(y*((K u z)*w)))) (Eq.symm (e13389 x u z w)) (e13465 x y z u ((K u z)*w))))
theorem e13467 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y (K z u) w)) = (K x y) :=
  (e12526 (K x (L y (K z u) w)) (K x ((b w (K u z))*(w*((K z u)*y)))) (K x y) (Eq.symm (e13388 x w u z y)) (e13466 x w u z y))
theorem e13468 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (y*(K z u)) w)) = (K x ((K u z)*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5408 u z y w))) (e13467 x ((K u z)*(b y w)) z u y))
theorem e13469 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K y (s z (x*(K u w))))) = (K y ((K w u)*(b x z))) :=
  (e12526 ((K x (K y z))*(K y (s z (x*(K u w))))) (K y (b (x*(K u w)) z)) (K y ((K w u)*(b x z))) (e13379 x y z u w) (e13468 y x u w z))
theorem e13470 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K x ((K u w)*(b z y)))) = (K x (s y (z*(K w u)))) :=
  (e13377 z x y (K x (s y (z*(K w u)))) (K x ((K u w)*(b z y))) (e13469 z x y w u))
theorem e13471 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x ((K y z)*(b u w)))*(K w (K x u))) = (K x (s w (u*(K z y)))) :=
  (e13376 x w u (K x ((K y z)*(b u w))) (K x (s w (u*(K z y)))) (e13470 x w u y z))
theorem e13472 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x ((K y z)*(b u w)))*(K w (K x u))) = (K x (s w ((K z y)*u))) :=
  (Eq.symm (e12439 (K x (s w ((K z y)*u))) (K x (s w (u*(K z y)))) ((K x ((K y z)*(b u w)))*(K w (K x u))) (e13372 x w z y u) (e13471 x y z u w)))
theorem e13473 [Identities X] (x y z u w : X) : ((K x (K y z))*(K ((K u w)*z) y)) = (K ((K u w)*z) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K ((K u w)*z) y))) (e11540 x y u w z))) (e4001 x y ((K u w)*z)))
theorem e13474 [Identities X] (x y z u w : X) : ((K x (K y z))*(K ((K u w)*x) z)) = (K ((K u w)*x) (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K ((K u w)*x) z))) (e2590 y z x))) (e13473 y z x u w))
theorem e13475 [Identities X] (x y z u w : X) : (K ((K x y)*z) (K u w)) = (K z (K u w)) :=
  (e12612 (K ((K x y)*z) (K u w)) (K ((K x y)*z) w) (K ((K x y)*z) (T w u)) (K z (K u w)) (e10997 ((K x y)*z) u w) (e13474 z u w x y))
theorem e13476 [Identities X] [FlexibleAll X] (x y z : X) : (((b x y)*z)*(a x (b x y) z)) = (b x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*z))) (e3 x y))) (e13205 x (b x y) z)))
theorem e13477 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y (z*(K u w)))) = (K x ((b y z)*(K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13476 y z (K u w)))) (e13412 x ((b y z)*(K u w)) y (b y z) u w))
theorem e13478 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((b y (z*u))*(K w (L v5 u z)))) = (K x (b y (z*(u*(K w v5))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e12559 z u w v5))) (e13477 x y (z*u) w (L v5 u z))))
theorem e13479 [Identities X] (x y z u : X) : (R (K x y) z u) = (K x (L y z u)) :=
  (Eq.symm (e12439 (K x (L y z u)) (L (K x y) z u) (R (K x y) z u) (Eq.symm (e3793 x y z u)) (e10255 x y z u)))
theorem e13480 [Identities X] (x y z u : X) : ((x*y)*(K z (K u y))) = (x*(T y (K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e2585 y u z))) (e2442 x y (K u z)))
theorem e13481 [Identities X] (x y z u : X) : ((x*(T (K y z) u))*(K z y)) = (x*(K (K y z) u)) :=
  (e13328 (x*(T (K y z) u)) y z (x*(K (K y z) u)) (e2645 x (K y z) u))
theorem e13482 [Identities X] (x y z u : X) : ((x*(K y (T z u)))*(K z y)) = (x*(K (K y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K z y))) (Eq.symm (e2558 y z u)))) (e13481 x y z u))
theorem e13483 [Identities X] (x y z u : X) : ((x*(K y (T z u)))*(K z y)) = (x*(K y (K z u))) :=
  (Eq.trans (e13482 x y z u) (congrArg (fun j : X => (x*j)) (e2589 y z u)))
theorem e13484 [Identities X] (x y z u : X) : (T (x*(K y (K z u))) (K y z)) = ((K z y)*(x*(K y (T z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y z))) (e13483 x y z u))) (e3616 (x*(K y (T z u))) z y))
theorem e13485 [Identities X] (x y z u : X) : (L x y (K z (T u y))) = (L x y (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e2558 z u y)))) (e5149 x y (K z u)))
theorem e13486 [Identities X] (x y z u : X) : ((L x y (K z (T u y)))*((K z u)*y)) = ((x*y)*(K z (T u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y (K z (T u y)))*j)) (e2557 y z u))) (e13340 x y z (T u y)))
theorem e13487 [Identities X] (x y z u : X) : ((L x y (K z u))*((K z u)*y)) = ((x*y)*(K z (T u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z u)*y))) (e13485 x y z u))) (e13486 x y z u))
theorem e13488 [Identities X] (x y z u : X) : ((K x y)*((L z u (K y x))*((K y x)*u))) = (u*(T z ((K y x)*u))) :=
  (Eq.symm (e12425 (K y x) (u*(T z ((K y x)*u))) ((L z u (K y x))*((K y x)*u)) ((K x y)*((L z u (K y x))*((K y x)*u))) (e3085 (K y x) u z) (e2615 y x ((L z u (K y x))*((K y x)*u)))))
theorem e13489 [Identities X] (x y z u : X) : ((K x y)*((z*u)*(K y (T x u)))) = (u*(T z ((K y x)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e13487 z u y x))) (e13488 x y z u))
theorem e13490 [Identities X] (x y z u : X) : (T ((x*y)*(K z (K u y))) (K z u)) = (y*(T x ((K z u)*y))) :=
  (e12526 (T ((x*y)*(K z (K u y))) (K z u)) ((K u z)*((x*y)*(K z (T u y)))) (y*(T x ((K z u)*y))) (e13484 (x*y) z u y) (e13489 u z x y))
theorem e13491 [Identities X] (x y z u : X) : (T (x*(T y (K z u))) (K u z)) = (y*(T x ((K u z)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K u z))) (e13480 x y u z))) (e13490 x y u z))
theorem e13492 [Identities X] (x y z u : X) : (b x (T (y*(T x (K z u))) (K u z))) = (T y ((K u z)*x)) :=
  (e117 x (T y ((K u z)*x)) (T (y*(T x (K z u))) (K u z)) (Eq.symm (e13491 y x z u)))
theorem e13493 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y ((s z u)*w))) = (K x (K y ((b u z)*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e12517 u z w))) (e11540 x y u z ((b u z)*w)))
theorem e13494 [Identities X] (x y z u w v5 v6 v7 : X) : (K x (K y ((z*(K u w))*v5))) = (K x (K y (v5*((K v6 v7)*z)))) :=
  (Eq.symm (e12439 (K x (K y (v5*((K v6 v7)*z)))) (K x (K y (v5*z))) (K x (K y ((z*(K u w))*v5))) (e11541 x y v5 v6 v7 z) (e12013 x y z u w v5)))
theorem e13495 [Identities X] (x y z u w v5 v6 v7 v8 : X) : (K x (K y ((z*(u*(K w v5)))*v6))) = (K x (K y (v6*((K v7 v8)*(z*u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (j*v6)))) (e12559 z u w v5))) (e13494 x y (z*u) w (L v5 u z) v6 v7 v8))
theorem e13496 [Identities X] (x y z u w v5 v6 : X) : (K x (K y ((z*(u*(K w v5)))*v6))) = (K x (K y (v6*(u*z)))) :=
  (Eq.trans (e13495 x y z u w v5 v6 u z) (congrArg (fun j : X => (K x (K y (v6*j)))) (e2881 u z)))
theorem e13497 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (b y z))*(K y (s z y))) = (b x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*(K y (s z y)))) (e43 z y))) (e12937 x (s z y) y))
theorem e13498 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K y (z*(b u (s w v5))))) = (K x (K y (z*(b u (b v5 w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (z*j)))) (e13497 u v5 w))) (e12263 x y z (b u (b v5 w)) v5 (s w v5)))
theorem e13499 [Identities X] (x y z u w : X) : (K x (K y (z*(s u w)))) = (K x (K y (z*(b w u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e2804 z u w))) (e11539 x y (z*(s u w)) (b w u) w)))
theorem e13500 [Identities X] (x y z u w : X) : (K x (L (K y z) u w)) = (K z (K x (L y u w))) :=
  (Eq.symm (e12439 (K z (K x (L y u w))) (K x (K z (L y u w))) (K x (L (K y z) u w)) (e2620 z x (L y u w)) (e4875 x y z u w)))
theorem e13501 [Identities X] (x y z u : X) : (K x (K y z)) = u → (K y (K x z)) = u :=
  fun h1 => (e13334 z x y u (Eq.trans (e2588 z x y) h1))
theorem e13502 [Identities X] (x y z u w v5 : X) : (K x (L (K y z) u w)) = v5 → (K x (K z (L y u w))) = v5 :=
  fun h1 => (e13501 z x (L y u w) v5 (Eq.trans (Eq.symm (e13500 x y z u w)) h1))
theorem e13503 [Identities X] (x y z u w v5 : X) : (K x (K y (L z u w))) = v5 → (K x (K z (L y u w))) = v5 :=
  fun h1 => (e13502 x y z u w v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e3793 y z u w)) h1))
theorem e13504 [Identities X] (x y z u w v5 v6 : X) : (K x (K (T y z) (L u w v5))) = v6 → (K x (K u (L y w v5))) = v6 :=
  fun h1 => (e13503 x y u w v5 v6 (Eq.trans (Eq.symm (e13336 x y z (L u w v5))) h1))
theorem e13505 [Identities X] [FlexibleAll X] (x y z : X) : (s x (y*(K z x))) = (s (T x z) y) :=
  (e12495 (s (T x z) y) x (y*(K z x)) (e12938 x z y))
theorem e13506 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (z*(K x y))) = (s x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2474 z x y))) (e13505 x (z*(K x y)) y)))
theorem e13507 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K (T y z) (L u (w*(K y z)) v5))) = (K x (K u ((v5*(w*(K y z)))*(s (s y w) v5)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K u ((v5*(w*(K y z)))*(s j v5))))) (e13506 y z w))) (e12291 x u v5 (w*(K y z)) (T y z))))
theorem e13508 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K y ((z*(u*(K w v5)))*(s (s w u) z)))) = (K x (K y (L w (u*(K w v5)) z))) :=
  (Eq.symm (e13504 x w v5 y (u*(K w v5)) z (K x (K y ((z*(u*(K w v5)))*(s (s w u) z)))) (e13507 x w v5 y u z)))
theorem e13509 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K y ((z*(u*(K w v5)))*(b z (s w u))))) = (K x (K y (L w (u*(K w v5)) z))) :=
  (e12526 (K x (K y ((z*(u*(K w v5)))*(b z (s w u))))) (K x (K y ((z*(u*(K w v5)))*(s (s w u) z)))) (K x (K y (L w (u*(K w v5)) z))) (Eq.symm (e13499 x y (z*(u*(K w v5))) (s w u) z)) (e13508 x y z u w v5))
theorem e13510 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K y ((z*(u*(K w v5)))*(b z (s w u))))) = (K x (K y (L w u z))) :=
  (Eq.trans (e13509 x y z u w v5) (congrArg (fun j : X => (K x j)) (e2766 y w u v5 z)))
theorem e13511 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K y ((z*(u*(K w v5)))*(b z (b u w))))) = (K x (K y (L w u z))) :=
  (e12526 (K x (K y ((z*(u*(K w v5)))*(b z (b u w))))) (K x (K y ((z*(u*(K w v5)))*(b z (s w u))))) (K x (K y (L w u z))) (Eq.symm (e13498 x y (z*(u*(K w v5))) z w u)) (e13510 x y z u w v5))
theorem e13512 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y ((b z (b u w))*(u*z)))) = (K x (K y (L w u z))) :=
  (e12526 (K x (K y ((b z (b u w))*(u*z)))) (K x (K y ((z*(u*(K w (1:X))))*(b z (b u w))))) (K x (K y (L w u z))) (Eq.symm (e13496 x y z u w (1:X) (b z (b u w)))) (e13511 x y z u w (1:X)))
theorem e13513 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y ((s (b z u) w)*(z*w)))) = (K x (K y (L u z w))) :=
  (e12526 (K x (K y ((s (b z u) w)*(z*w)))) (K x (K y ((b w (b z u))*(z*w)))) (K x (K y (L u z w))) (e13493 x y (b z u) w (z*w)) (e13512 x y w z u))
theorem e13514 [Identities X] (x y z : X) : ((K x y)*(K y (T x z))) = (K y (K x z)) :=
  (e12439 ((K x y)*(K y (T x z))) (K z (K x y)) (K y (K x z)) (e2669 x y z) (e2585 y x z))
theorem e13515 [Identities X] (x y z u : X) : ((K x y)*(K y (T x (z*u)))) = (K y (K x (b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e10776 y x z u))) (e13514 x y (b z u)))
theorem e13516 [Identities X] (x y z u : X) : (K x (K y z)) = u → (K z (K y x)) = u :=
  fun h1 => (e13334 x y z u (Eq.trans (e2589 x y z) h1))
theorem e13517 [Identities X] (x y z u : X) : ((K x y)*(K y (T x z))) = u → (K y (K x z)) = u :=
  fun h1 => (e13516 z x y u (Eq.trans (Eq.symm (e2669 x y z)) h1))
theorem e13518 [Identities X] (x y z u w : X) : (K x (K y (b z u))) = w → (K x (K y (z*u))) = w :=
  fun h1 => (e13517 y x (z*u) w (Eq.trans (e13515 y x z u) h1))
theorem e13519 [Identities X] (x y z u : X) : (K x (K y (b z u))) = (K x (K y (z*u))) :=
  (Eq.symm (e13517 y x (z*u) (K x (K y (b z u))) (e13515 y x z u)))
theorem e13520 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (x*y) x) z) = (K (b y (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e12880 x y))) (e4379 x y z))
theorem e13521 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (x*(b y z)) x) u) = (K (b z y) u) :=
  (e12526 (K (b (x*(b y z)) x) u) (K (b (b y z) (1:X)) u) (K (b z y) u) (e13520 x (b y z) u) (e2504 y z u))
theorem e13522 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (b x y) (K x z)) u) = (K (b y (T x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (K x z)) u)) (e2705 x z y))) (e13521 (K x z) (T x z) y u))
theorem e13523 [Identities X] (x y z u w : X) : (K x (K y (b z u))) = w → (K x (K y (b u z))) = w :=
  fun h1 => (e13335 x (b u z) y w (Eq.trans (e7892 x u z y) h1))
theorem e13524 [Identities X] (x y z u w : X) : (K x (K y (z*u))) = w → (K x (K y (b u z))) = w :=
  fun h1 => (e13523 x y z u w (Eq.trans (e13519 x y z u) h1))
theorem e13525 [Identities X] (x y z u w : X) : (K x (K y (b z (K u w)))) = (K x (K y z)) :=
  (e13524 x y (K u w) z (K x (K y z)) (e11540 x y u w z))
theorem e13526 [Identities X] (x y z u w : X) : (K x (K (b y (K z u)) w)) = (K x (K w y)) :=
  (e13335 x w (b y (K z u)) (K x (K w y)) (e13525 x w y z u))
theorem e13527 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (b y (T z u)) w)) = (K x (K w (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13522 z y u w))) (e13526 x (b z y) z u w))
theorem e13528 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (b y (z*u)) w)) = (K x (K w (b (u*z) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (b y j) w))) (e12464 u z))) (e13527 x y (u*z) u w))
theorem e13529 [Identities X] (x y z u : X) : (K x (K (y*z) u)) = (K x (K u (z*y))) :=
  (e13335 x u (y*z) (K x (K u (z*y))) (e10846 x u y z))
theorem e13530 [Identities X] (x y z u w : X) : (K x (K y (z*u))) = w → (K x (K y (u*z))) = w :=
  fun h1 => (e13335 x (u*z) y w (Eq.trans (e13529 x u z y) h1))
theorem e13531 [Identities X] (x y z u w : X) : (K x (K y (b z u))) = w → (K x (K y (u*z))) = w :=
  fun h1 => (e13530 x y z u w (Eq.trans (Eq.symm (e13519 x y z u)) h1))
theorem e13532 [Identities X] (x y z u : X) : (K x (K (b y z) u)) = (K u (K x (b z y))) :=
  (Eq.symm (e12439 (K u (K x (b z y))) (K u (K (b y z) x)) (K x (K (b y z) u)) (Eq.symm (e7892 u y z x)) (e2585 x (b y z) u)))
theorem e13533 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (y*(b z (1:X))) u)) = (K x (K (b z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12532 z y u))) (e11807 x (b z (1:X)) y u)))
theorem e13534 [Identities X] (x y z u w : X) : (K x (K ((K y z)*u) w)) = (K x (K w u)) :=
  (e13335 x w ((K y z)*u) (K x (K w u)) (e11540 x w y z u))
theorem e13535 [Identities X] (x y z u w : X) : (K x (K ((K y z)*u) w)) = (K x (K u w)) :=
  (Eq.symm (e12439 (K x (K u w)) (K x (K w u)) (K x (K ((K y z)*u) w)) (e3184 x u w) (e13534 x y z u w)))
theorem e13536 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K ((s y z)*u) w)) = (K x (K ((b z y)*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K j w))) (e12517 z y u))) (e13535 x z y ((b z y)*u) w))
theorem e13537 [Identities X] (x y z u w : X) : (K x (K (s y z) (T u z))) = w → (K x (K u (b z y))) = w :=
  fun h1 => (e13335 x (b z y) u w (Eq.trans (congrArg (fun j : X => (K x j)) (Eq.symm (e2937 y z u))) h1))
theorem e13538 [Identities X] (x y z u w : X) : (K x (K y (s z u))) = w → (K x (K y (b u z))) = w :=
  fun h1 => (e13537 x z u y w (Eq.trans (e10821 x (s z u) y u) h1))
theorem e13539 [Identities X] (x y z u w : X) : (K x (K y (s (z*u) w))) = (K x (K y (b w (u*z)))) :=
  (Eq.symm (e13538 x y (u*z) w (K x (K y (s (z*u) w))) (e12002 x y u z w)))
theorem e13540 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w z y))) = (K x (K w (b z (y*u)))) :=
  (Eq.symm (e12439 (K x (K w (b z (y*u)))) (K x (K w (s (u*y) z))) (K x (K ((s y z)*u) (L w z y))) (Eq.symm (e13539 x w u y z)) (e11999 x y z u w)))
theorem e13541 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K ((b y z)*u) (L w y z))) = (K x (K w (b y (z*u)))) :=
  (e12526 (K x (K ((b y z)*u) (L w y z))) (K x (K ((s z y)*u) (L w y z))) (K x (K w (b y (z*u)))) (Eq.symm (e13536 x z y u (L w y z))) (e13540 x z y u w))
theorem e13542 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (b y (b z u)) (L w z u))) = (K x (K w (b z (u*(b y (1:X)))))) :=
  (e12526 (K x (K (b y (b z u)) (L w z u))) (K x (K ((b z u)*(b y (1:X))) (L w z u))) (K x (K w (b z (u*(b y (1:X)))))) (Eq.symm (e13533 x (b z u) y (L w z u))) (e13541 x z u (b y (1:X)) w))
theorem e13543 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (L (b z (b u w)) u w))) = (K x (K y (b u (w*(b z (1:X)))))) :=
  (e13503 x (b z (b u w)) y u w (K x (K y (b u (w*(b z (1:X)))))) (e13542 x z u w y))
theorem e13544 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (a y z u)) y) = (T x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e12603 x u z y))) (e10239 x u z y))
theorem e13545 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x y) (a y z u)) = (T x (L y z u)) :=
  (e12472 x (a y z u) y (T x (L y z u)) (e13544 x y z u))
theorem e13546 [Identities X] (x y z u : X) : (a x (s y z) (K u z)) = (a x y (K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K u z))) (e17 y z))) (e7499 x (s y z) z u)))
theorem e13547 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (a y (s z u) u)) = (x*(a y z (K x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e13546 y z u x))) (e12602 x y (s z u) u)))
theorem e13548 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(a y z (K x u))) = w → (T x (a y z u)) = w :=
  fun h1 => (e12992 x (a y z u) w (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e12601 y z x u))) h1))
theorem e13549 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (a y (s z u) u)) = w → (T x (a y z u)) = w :=
  fun h1 => (e13548 x y z u w (Eq.trans (Eq.symm (e13547 x y z u)) h1))
theorem e13550 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x y) (a y z u)) = (T x (L y (s z u) u)) :=
  (e13549 (T x y) y z u (T x (L y (s z u) u)) (e13545 x y (s z u) u))
theorem e13551 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L y (s z u) u)) = (T x (L y z u)) :=
  (Eq.symm (e12526 (T x (L y z u)) (T (T x y) (a y z u)) (T x (L y (s z u) u)) (Eq.symm (e13545 x y z u)) (e13550 x y z u)))
theorem e13552 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L y (b z u) z)) = (T x (L y u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e7228 y u z))) (e13551 x y u z))
theorem e13553 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (b z u) z)) = (b x (T x (L y u z))) :=
  (Eq.trans (e2348 x (L y (b z u) z)) (congrArg (fun j : X => (b x j)) (e13552 x y z u)))
theorem e13554 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (b z u) z)) = (K x (L y u z)) :=
  (Eq.symm (e12439 (K x (L y u z)) (b x (T x (L y u z))) (K x (L y (b z u) z)) (e2348 x (L y u z)) (e13553 x y z u)))
theorem e13555 [Identities X] (x y z u w : X) : (K (b x (b y z)) (K u (L w (b y z) y))) = (K u (K w (b (y*x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K u j)) (e2873 w x y z))) (e13500 u w (b x (b y z)) (b y z) y)))
theorem e13556 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x (b y z)) (K u (L w z y))) = (K u (K w (b (y*x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (b y z)) j)) (e13554 u w y z))) (e13555 x y z u w))
theorem e13557 [Identities X] (x y z u : X) : ((K (L x y z) u)*(K u x)) = (a z y (K u x)) :=
  (e2616 u (L x y z) (a z y (K u x)) (K u x) (e7215 u x y z))
theorem e13558 [Identities X] (x y z u : X) : (L (K x y) z u) = (K (L x z u) y) :=
  (e12612 (L (K x y) z u) (K y x) (a u z (K y x)) (K (L x z u) y) (e3676 x y z u) (e13557 x z u y))
theorem e13559 [Identities X] (x y z u : X) : (K x (K y z)) = u → (K y (K z x)) = u :=
  fun h1 => (e13334 x z y u (Eq.trans (e3183 x z y) h1))
theorem e13560 [Identities X] (x y z u w v5 : X) : (L (K x (K y z)) u w) = v5 → (K y (K z (L x u w))) = v5 :=
  fun h1 => (e13559 (L x u w) y z v5 (Eq.trans (Eq.symm (e13558 x (K y z) u w)) h1))
theorem e13561 [Identities X] (x y z u w : X) : (K x (K y (L z u w))) = (K z (K y (L x w u))) :=
  (e13560 z x y u w (K z (K y (L x w u))) (e12390 z x y u w))
theorem e13562 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (L (b z (b u w)) u w))) = (K y (K x (b (u*z) w))) :=
  (Eq.symm (e12439 (K y (K x (b (u*z) w))) (K (b z (b u w)) (K y (L x w u))) (K x (K y (L (b z (b u w)) u w))) (Eq.symm (e13556 z u w y x)) (e13561 x y (b z (b u w)) u w)))
theorem e13563 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b z (u*(b w (1:X)))))) = (K y (K x (b (z*w) u))) :=
  (e12526 (K x (K y (b z (u*(b w (1:X)))))) (K x (K y (L (b w (b z u)) z u))) (K y (K x (b (z*w) u))) (Eq.symm (e13543 x y w z u)) (e13562 x y w z u))
theorem e13564 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b (z*(b u (1:X))) w))) = (K y (K x (b (w*u) z))) :=
  (e13523 x y w (z*(b u (1:X))) (K y (K x (b (w*u) z))) (e13563 x y w z u))
theorem e13565 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b (z*(b u (1:X))) w))) = (K x (K (b z (w*u)) y)) :=
  (Eq.symm (e12439 (K x (K (b z (w*u)) y)) (K y (K x (b (w*u) z))) (K x (K y (b (z*(b u (1:X))) w))) (e13532 x z (w*u) y) (e13564 x y z u w)))
theorem e13566 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (z*(u*(b w (1:X)))))) = (K x (K (b u (z*w)) y)) :=
  (e13531 x y (u*(b w (1:X))) z (K x (K (b u (z*w)) y)) (e13565 x y u w z))
theorem e13567 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (z*(u*(b w (1:X)))))) = (K x (K y (b (w*z) u))) :=
  (Eq.symm (e12439 (K x (K y (b (w*z) u))) (K x (K (b u (z*w)) y)) (K x (K y (z*(u*(b w (1:X)))))) (Eq.symm (e13528 x u z w y)) (e13566 x y z u w)))
theorem e13568 [Identities X] (x y z u w : X) : (K x (K y (b z (u*w)))) = (K x (K y ((s u z)*w))) :=
  (e13538 x y (u*w) z (K x (K y ((s u z)*w))) (e12401 x y u w z))
theorem e13569 [Identities X] (x y z u w : X) : (K x (K y (z*(u*(s (1:X) w))))) = (K x (K y (b w (u*z)))) :=
  (e12439 (K x (K y (z*(u*(s (1:X) w))))) (K x (K y ((s u w)*z))) (K x (K y (b w (u*z)))) (e12261 x y z u w) (e13568 x y w u z))
theorem e13570 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (z*(u*(b w (1:X)))))) = (K x (K y (b w (u*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (z*(u*j))))) (e12528 w))) (e13569 x y z u w))
theorem e13571 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b (z*u) w))) = (K x (K y (b z (w*u)))) :=
  (e12526 (K x (K y (b (z*u) w))) (K x (K y (u*(w*(b z (1:X)))))) (K x (K y (b z (w*u)))) (Eq.symm (e13567 x y u w z)) (e13570 x y u w z))
theorem e13572 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b (z*u) w))) = (K y (K x (b z (w*u)))) :=
  (e13501 y x (b (z*u) w) (K y (K x (b z (w*u)))) (e13571 y x z u w))
theorem e13573 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b (z*u) w))) = (K y (K x (z*(w*u)))) :=
  (Eq.symm (e12439 (K y (K x (z*(w*u)))) (K y (K x (b z (w*u)))) (K x (K y (b (z*u) w))) (Eq.symm (e13519 y x z (w*u))) (e13572 x y z u w)))
theorem e13574 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y ((z*u)*w))) = (K y (K x (z*(w*u)))) :=
  (e13518 x y (z*u) w (K y (K x (z*(w*u)))) (e13573 x y z u w))
theorem e13575 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y ((s z u)*(w*u)))) = (K y (K x (z*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y (K x (j*w)))) (e17 z u))) (e13574 y x (s z u) u w)))
theorem e13576 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (L z u w))) = (K y (K x ((b u z)*u))) :=
  (e12526 (K x (K y (L z u w))) (K x (K y ((s (b u z) w)*(u*w)))) (K y (K x ((b u z)*u))) (Eq.symm (e13513 x y u z w)) (e13575 x y (b u z) w u))
theorem e13577 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (L z u w))) = (K y (K z x)) :=
  (Eq.symm (e12439 (K y (K z x)) (K y (K x ((b u z)*u))) (K x (K y (L z u w))) (Eq.symm (e10851 y x u z)) (e13576 x y z u w)))
theorem e13578 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (L z u w))) = (K x (K y z)) :=
  (Eq.symm (e12439 (K x (K y z)) (K y (K z x)) (K x (K y (L z u w))) (Eq.symm (e2590 y z x)) (e13577 x y z u w)))
theorem e13579 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (K y (L z u w))) = (x*(K y (K x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e13578 y x z u w))) (e3675 x y (L z u w))))
theorem e13580 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (K y (L z u w))) = (T x (K y z)) :=
  (Eq.symm (e12439 (T x (K y z)) (x*(K y (K x z))) (T x (K y (L z u w))) (Eq.symm (e3675 x y z)) (e13579 x y z u w)))
theorem e13581 [Identities X] (x y z u w v5 : X) : (b x (T (y*(T x (K z (L u w v5)))) (K (L u w v5) z))) = (T y ((R (K z u) w v5)*x)) :=
  (Eq.trans (e10278 x y z (L u w v5)) (congrArg (fun j : X => (T y (j*x))) (Eq.symm (e13479 z u w v5))))
theorem e13582 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x (T (y*(T x (K z u))) (K (L u w v5) z))) = (T y ((R (K z u) w v5)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (y*j) (K (L u w v5) z)))) (e13580 x z u w v5))) (e13581 x y z u w v5))
theorem e13583 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x (T (y*(T x (K z u))) (K (L z w v5) u))) = (T y ((R (K u z) w v5)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (y*j) (K (L z w v5) u)))) (e2623 x u z))) (e13582 x y u z w v5))
theorem e13584 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x (T (y*(T x (K z u))) (K u (L z w v5)))) = (T y ((R (K u z) w v5)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e2623 (y*(T x (K z u))) (L z w v5) u))) (e13583 x y z u w v5))
theorem e13585 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((R (K y z) u w)*v5)) = (b v5 (T (x*(T v5 (K z y))) (K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b v5 j)) (e13580 (x*(T v5 (K z y))) y z u w))) (e13584 v5 x z y u w)))
theorem e13586 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((R (K y z) u w)*v5)) = (T x ((K y z)*v5)) :=
  (Eq.symm (e12439 (T x ((K y z)*v5)) (b v5 (T (x*(T v5 (K z y))) (K y z))) (T x ((R (K y z) u w)*v5)) (Eq.symm (e13492 v5 x z y)) (e13585 x y z u w v5)))
theorem e13587 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((K y (L z u w))*v5)) = (T x ((K y z)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*v5))) (e13479 y z u w))) (e13586 x y z u w v5))
theorem e13588 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y (L z u w))*v5)) = (b x (T x ((K y z)*v5))) :=
  (Eq.trans (e2348 x ((K y (L z u w))*v5)) (congrArg (fun j : X => (b x j)) (e13587 x y z u w v5)))
theorem e13589 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x ((K y (L z u w))*v5)) = v6 → (K x ((K y z)*v5)) = v6 :=
  fun h1 => (e12625 x ((K y z)*v5) v6 (Eq.trans (Eq.symm (e13588 x y z u w v5)) h1))
theorem e13590 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(K z (L u w v5)))) = (K x ((K z u)*y)) :=
  (Eq.symm (e13589 x z u w v5 y (K x (y*(K z (L u w v5)))) (e13446 x z (L u w v5) y)))
theorem e13591 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (z*(u*(K w v5))))) = (K x ((K w v5)*(b y (z*u)))) :=
  (e12526 (K x (b y (z*(u*(K w v5))))) (K x ((b y (z*u))*(K w (L v5 u z)))) (K x ((K w v5)*(b y (z*u)))) (Eq.symm (e13478 x y z u w v5)) (e13590 x (b y (z*u)) w v5 u z))
theorem e13592 [Identities X] (x y z u : X) : (K (b (s x y) x) z) = u → (K y z) = u :=
  fun h1 => (e12849 (K y z) (b x (s x y)) u (Eq.trans (e11155 y z x (1:X)) h1))
theorem e13593 [Identities X] (x y z u : X) : (K (b x (x*y)) z) = u → (K y z) = u :=
  fun h1 => (e13592 (x*y) y z u (Eq.trans (congrArg (fun j : X => (K (b j (x*y)) z)) (e15 x y)) h1))
theorem e13594 [Identities X] (x y z u : X) : (K (s (x*y) x) (T z x)) = u → (K y z) = u :=
  fun h1 => (e13593 x y z u (Eq.trans (Eq.symm (e2937 (x*y) x z)) h1))
theorem e13595 [Identities X] (x y z u : X) : (K x (T (T y z) z)) = u → (K x y) = u :=
  fun h1 => (e13594 z x y u (Eq.trans (e2601 z x (T y z)) h1))
theorem e13596 [Identities X] (x y z u : X) : (K (x*y) (T z y)) = u → (K (y*x) z) = u :=
  fun h1 => (e13595 (y*x) z y u (Eq.trans (e4746 y x (T z y)) h1))
theorem e13597 [Identities X] (x y z u w : X) : (K (x*(K y z)) u) = w → (K ((K y z)*x) u) = w :=
  fun h1 => (e13596 x (K y z) u w (Eq.trans (e11087 (x*(K y z)) u y z) h1))
theorem e13598 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y z)*(x*(y*z))) = ((x*y)*z) :=
  (e12802 ((x*y)*z) (x*(y*z)) (a x y z) (Eq.symm (e12675 x y z)))
theorem e13599 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((a y z (K u w))*v5)) = (K x v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e13394 y z u w v5)))) (e13412 x v5 y z u w))
theorem e13600 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K ((a x y (K z u))*w) v5) = (s (1:X) (K v5 w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e13599 v5 x y z u w))) (e2533 v5 ((a x y (K z u))*w))))
theorem e13601 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K ((a x y (K z u))*w) v5) = (K w v5) :=
  (Eq.symm (e12439 (K w v5) (s (1:X) (K v5 w)) (K ((a x y (K z u))*w) v5) (Eq.symm (e2533 v5 w)) (e13600 x y z u w v5)))
theorem e13602 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((x*y)*(K z u)) w) = (K (x*(y*(K z u))) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e13598 x y (K z u)))) (e13601 x y z u (x*(y*(K z u))) w))
theorem e13603 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(z*u)) w) = (K (z*(u*(K x y))) w) :=
  (e13597 (z*u) x y w (K (z*(u*(K x y))) w) (e13602 z u x y w))
theorem e13604 [Identities X] (x y z : X) : ((K x (K y z))*(K y (b z x))) = (K y (s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (b z x)))) (e2590 y z x))) (e3339 y z x))
theorem e13605 [Identities X] (x y z : X) : ((K x (b y z))*(K z (K x y))) = (K x (s z y)) :=
  (Eq.symm (e12526 (K x (s z y)) ((K z (K x y))*(K x (b y z))) ((K x (b y z))*(K z (K x y))) (Eq.symm (e13604 z x y)) (e10988 z x y (K x (b y z)))))
theorem e13606 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x (b y (z*(u*(K w v5)))))*(K ((K w v5)*(z*u)) (K x y))) = (K x (s (z*(u*(K w v5))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y (z*(u*(K w v5)))))*j)) (Eq.symm (e13603 w v5 z u (K x y))))) (e13605 x y (z*(u*(K w v5)))))
theorem e13607 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x ((K y z)*(b u (w*v5))))*(K ((K y z)*(w*v5)) (K x u))) = (K x (s (w*(v5*(K y z))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K ((K y z)*(w*v5)) (K x u)))) (e13591 x u w v5 y z))) (e13606 x u w v5 y z))
theorem e13608 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x ((K y z)*(b u (w*v5))))*(K (w*v5) (K x u))) = (K x (s (w*(v5*(K y z))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x ((K y z)*(b u (w*v5))))*j)) (e13475 y z (w*v5) x u))) (e13607 x y z u w v5))
theorem e13609 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s (y*(z*(K u w))) v5)) = (K x (s (y*z) ((K w u)*v5))) :=
  (Eq.symm (e12526 (K x (s (y*z) ((K w u)*v5))) ((K x ((K u w)*(b v5 (y*z))))*(K (y*z) (K x v5))) (K x (s (y*(z*(K u w))) v5)) (Eq.symm (e13472 x u w v5 (y*z))) (e13608 x u w v5 y z)))
theorem e13610 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s (y*(z*(K u w))) v5)) = (K x ((y*z)*(b v5 (K u w)))) :=
  (Eq.symm (e12439 (K x ((y*z)*(b v5 (K u w)))) (K x (s (y*z) ((K w u)*v5))) (K x (s (y*(z*(K u w))) v5)) (Eq.symm (e13371 x (y*z) w u v5)) (e13609 x y z u w v5)))
theorem e13611 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*z)*(b u (K z w)))) = (K x (s (y*(T z w)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (y*j) u))) (Eq.symm (e2349 z w)))) (e13610 x y z z w u)))
theorem e13612 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (y*(T z u)) (w*(T z u)))) = (K x (s (y*z) (w*z))) :=
  (Eq.symm (e12526 (K x (s (y*z) (w*z))) (K x ((y*z)*(b (w*(T z u)) (K z u)))) (K x (s (y*(T z u)) (w*(T z u)))) (Eq.symm (e13374 x (y*z) w z u)) (e13611 x y z (w*(T z u)) u)))
theorem e13613 [FlexibleAll X] (x y z : X) : ((b x y)*x) = z → (T y x) = z :=
  fun h1 => (e12593 (T y x) x z (Eq.trans (congrArg (fun j : X => (j*x)) (e12875 y x)) h1))
theorem e13614 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*z)*(K y x)) = u → (T z (K y x)) = u :=
  fun h1 => (e13613 (K y x) z u (Eq.trans (congrArg (fun j : X => (j*(K y x))) (e2524 y x z)) h1))
theorem e13615 [Identities X] (x y z : X) : ((s (x*y) x)*(T z y)) = ((K x y)*(z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e23 y z))) (e2619 x y (T z y))))
theorem e13616 [Identities X] (x y z : X) : (((s (x*y) x)*(T (b (s (x*y) x) z) y))*(b (s (x*y) x) y)) = ((b y (z*(K y x)))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (z*j))*y)) (Eq.symm (e2385 y x)))) (e2452 y z (s (x*y) x))))
theorem e13617 [Identities X] (x y z : X) : (((s (x*y) x)*(T (b (s (x*y) x) z) y))*(b (s (x*y) x) y)) = (((b y z)*(K y x))*y) :=
  (Eq.trans (e13616 x y z) (congrArg (fun j : X => (j*y)) (e2461 y z x)))
theorem e13618 [Identities X] (x y z : X) : (((s (x*y) x)*(T (b (s (x*y) x) z) y))*(b (s (x*y) x) y)) = ((b y z)*(T y x)) :=
  (Eq.symm (e12439 ((b y z)*(T y x)) (((b y z)*(K y x))*y) (((s (x*y) x)*(T (b (s (x*y) x) z) y))*(b (s (x*y) x) y)) (Eq.symm (e2445 (b y z) y x)) (e13617 x y z)))
theorem e13619 [Identities X] (x y z : X) : (((K x y)*((b (s (x*y) x) z)*y))*(b (s (x*y) x) y)) = ((b y z)*(T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (s (x*y) x) y))) (e13615 x y (b (s (x*y) x) z)))) (e13618 x y z))
theorem e13620 [Identities X] (x y z : X) : (((K x y)*((b (s (x*y) x) z)*y))*(K y x)) = ((b y z)*(T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*((b (s (x*y) x) z)*y))*j)) (Eq.symm (e2385 y x)))) (e13619 x y z))
theorem e13621 [Identities X] [FlexibleAll X] (x y z : X) : (T ((b (s (x*y) x) z)*y) (K y x)) = ((b y z)*(T y x)) :=
  (e13614 x y ((b (s (x*y) x) z)*y) ((b y z)*(T y x)) (e13620 x y z))
theorem e13622 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z u) z)) = w → (a u y (K z x)) = w :=
  fun h1 => (e13295 x y u z w (Eq.trans (congrArg (fun j : X => (a x y j)) (Eq.symm (e12584 z u))) h1))
theorem e13623 [Identities X] [FlexibleAll X] (x y z : X) : (K x (L y z (s x z))) = (K ((s x z)*z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (L y z (s x z)))) (e17 x z))) (e12632 (s x z) z y))
theorem e13624 [Identities X] [FlexibleAll X] (x y z : X) : (K x (L y z (s x z))) = (K x y) :=
  (Eq.trans (e13623 x y z) (congrArg (fun j : X => (K j y)) (e17 x z)))
theorem e13625 [Identities X] [FlexibleAll X] (x y z : X) : (K x (L y (b z x) z)) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y (b z x) j))) (e165 x z))) (e13624 x y (b z x)))
theorem e13626 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b (b y x) z)) = (K x (b x (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e215 y x z))) (e13625 x (b (b y x) z) y)))
theorem e13627 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (K x (b x (y*z))) u w) = (a (b (b y x) z) u (K x w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u w)) (e13626 x y z))) (e9057 x (b (b y x) z) u w))
theorem e13628 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b (b x y) z) u (K y w)) = (a (b y (x*z)) u (K y w)) :=
  (Eq.symm (e12526 (a (b y (x*z)) u (K y w)) (a (K y (b y (x*z))) u w) (a (b (b x y) z) u (K y w)) (Eq.symm (e9057 y (b y (x*z)) u w)) (e13627 y x z u w)))
theorem e13629 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b x ((b y x)*z))) = (K x (b y z)) :=
  (Eq.symm (e12526 (K x (b y z)) (K x (b (b (b y x) x) z)) (K x (b x ((b y x)*z))) (Eq.symm (e6669 x y z)) (e13626 x (b y x) z)))
theorem e13630 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x ((b y x)*z)) x) = (s u ((K x (b y z))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s u (j*u))) (e13629 x y z))) (e2831 u x (b x ((b y x)*z)))))
theorem e13631 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x ((b y x)*z)) x) = (K (b y z) x) :=
  (Eq.symm (e12439 (K (b y z) x) (s (1:X) ((K x (b y z))*(1:X))) (K (b x ((b y x)*z)) x) (Eq.symm (e2831 (1:X) x (b y z))) (e13630 x y z (1:X))))
theorem e13632 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (s x y) z) x) = (K (b x (y*z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (j*z)) x)) (e97 x y))) (e13631 x (s x y) z)))
theorem e13633 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (b x y) z) y) = (K (b y (x*z)) y) :=
  (e12526 (K (b (b x y) z) y) (K (b (s y x) z) y) (K (b y (x*z)) y) (Eq.symm (e4300 y x z)) (e13632 y x z))
theorem e13634 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z (u*(b z w))) z)) = (a (b (b u z) w) y (K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e13633 u z (b z w)))) (e13360 x y (b u z) z w))
theorem e13635 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z (u*(b z w))) z)) = (a (b z (u*w)) y (K z x)) :=
  (Eq.symm (e12439 (a (b z (u*w)) y (K z x)) (a (b (b u z) w) y (K z x)) (a x y (K (b z (u*(b z w))) z)) (Eq.symm (e13628 u z w y x)) (e13634 x y z u w)))
theorem e13636 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K (b z (u*(b z w))) z)) = (a (u*w) y (K z x)) :=
  (Eq.symm (e12439 (a (u*w) y (K z x)) (a (b z (u*w)) y (K z x)) (a x y (K (b z (u*(b z w))) z)) (Eq.symm (e13186 z (u*w) y x)) (e13635 x y z u w)))
theorem e13637 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (x*(b y z)) u (K y w)) = (a (x*z) u (K y w)) :=
  (e13622 w u y (x*(b y z)) (a (x*z) u (K y w)) (e13636 w u y x z))
theorem e13638 [Identities X] (x y z u : X) : ((K x y)*(K y (L x z u))) = (a u (x*z) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2771 y x z u))) (e3071 x y (x*z) u))
theorem e13639 [Identities X] (x y z u : X) : ((K x y)*(K y (L x z u))) = (a u z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e3793 y x z u))) (e3071 x y z u))
theorem e13640 [Identities X] (x y z u : X) : (a x (y*z) (K y u)) = (a x z (K y u)) :=
  (e12526 (a x (y*z) (K y u)) ((K y u)*(K u (L y z x))) (a x z (K y u)) (Eq.symm (e13638 y u z x)) (e13639 y u z x))
theorem e13641 [Identities X] (x y z u : X) : (a x (b y z) (K y u)) = (a x z (K y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K y u))) (e3 y z))) (e13640 x y (b y z) u)))
theorem e13642 [Identities X] (x y z : X) : (T (K x y) ((T y x)*z)) = (b ((T y x)*z) (y*z)) :=
  (e12444 (K x y) ((T y x)*z) (y*z) (b ((T y x)*z) (y*z)) (e5440 x y z) (e3 ((T y x)*z) (y*z)))
theorem e13643 [Identities X] (x y z : X) : (b ((T x y)*z) (x*z)) = (K y (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*z))) (e11762 x z y))) (e2475 (x*z) (T x z) y))
theorem e13644 [Identities X] (x y z : X) : (T (K x y) ((T y x)*z)) = (K x (T y z)) :=
  (Eq.symm (e12467 (T (K x y) ((T y x)*z)) (b ((T y x)*z) (y*z)) (K x (T y z)) (e13642 x y z) (Eq.symm (e13643 y x z))))
theorem e13645 [Identities X] (x y z : X) : (K x (T y (b (T y x) z))) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e3 (T y x) z))) (e13644 x y (b (T y x) z))))
theorem e13646 [Identities X] (x y z : X) : (K x (T y (b y z))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2707 y x z))) (e13645 x y z))
theorem e13647 [Identities X] (x y z : X) : (K x (R y z y)) = (s (1:X) (K y x)) :=
  (e12467 (s (1:X) (K y x)) (K x y) (K x (R y z y)) (e2533 y x) (e3456 x y z))
theorem e13648 [Identities X] (x y z : X) : (s (1:X) (K x y)) = z → (K y x) = z :=
  fun h1 => (Eq.symm (e13327 (1:X) (K y x) z (Eq.trans (congrArg (fun j : X => (s (1:X) j)) (e2399 y x)) h1)))
theorem e13649 [Identities X] (x y z u : X) : (K x (R y z y)) = u → (K x y) = u :=
  fun h1 => (e13648 y x u (Eq.trans (Eq.symm (e13647 x y z)) h1))
theorem e13650 [Identities X] (x y z u : X) : (K x (T y (b y z))) = u → (K x (T y z)) = u :=
  fun h1 => (e13649 x (T y z) (b y z) u (Eq.trans (congrArg (fun j : X => (K x j)) (e2310 y z)) h1))
theorem e13651 [Identities X] (x y z u : X) : (T (K x y) z) = u → (K x (T y z)) = u :=
  fun h1 => (e13650 x y z u (Eq.trans (e13646 x y z) h1))
theorem e13652 [Identities X] (x y z u : X) : (K (T x y) z) = u → (K x (T z y)) = u :=
  fun h1 => (e13651 x z y u (Eq.trans (Eq.symm (e2521 x y z)) h1))
theorem e13653 [Identities X] (x y z u : X) : (s x ((K y z)*x)) = u → (K z y) = u :=
  fun h1 => (Eq.symm (e13326 (K z y) ((K y z)*x) u (Eq.trans (congrArg (fun j : X => (s j ((K y z)*x))) (e2615 z y x)) h1)))
theorem e13654 [Identities X] (x y z u : X) : (K x (y*((K z x)*u))) = (K x (y*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3942 x y u z))) (e12979 x (s (y*u) (y*(b z u))) (y*((K z x)*u)))))
theorem e13655 [Identities X] (x y z u w : X) : (K (T x y) (z*(b (T x (T u y)) w))) = (K (T x y) (z*(b x w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) (z*j))) (e8214 u x y w))) (e13654 (T x y) z u (b x w)))
theorem e13656 [Identities X] (x y z u w : X) : (K (T x y) (z*(b (T x u) w))) = (K (T x y) (z*(b x w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) (z*(b (T x j) w)))) (e53 y u))) (e13655 x y z (s (y*u) y) w))
theorem e13657 [Identities X] (x y z u w : X) : (K x (T (y*(b (T x z) u)) w)) = (K (T x w) (y*(b x u))) :=
  (e13652 x w (y*(b (T x z) u)) (K (T x w) (y*(b x u))) (e13656 x w y z u))
theorem e13658 [Identities X] (x y z u w v5 : X) : (K x (T (y*(b (T x z) u)) w)) = v5 → (K x (T (y*(b x u)) w)) = v5 :=
  fun h1 => (e13652 x w (y*(b x u)) v5 (Eq.trans (Eq.symm (e13657 x y z u w)) h1))
theorem e13659 [Identities X] (x y z : X) : (K x (b x (y*z))) = (K x ((b x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3411 x y z))) (e6427 x (b x y) z (y*z))))
theorem e13660 [Identities X] (x y z : X) : (K x ((b x y)*z)) = (K x (y*(b x z))) :=
  (e12526 (K x ((b x y)*z)) (K x (b x (y*z))) (K x (y*(b x z))) (Eq.symm (e13659 x y z)) (e10086 x y z))
theorem e13661 [Identities X] (x y z u : X) : (K (T x y) (z*(b (T x y) u))) = (K x (T ((b (T x y) z)*u) y)) :=
  (Eq.symm (e13652 x y ((b (T x y) z)*u) (K (T x y) (z*(b (T x y) u))) (e13660 (T x y) z u)))
theorem e13662 [Identities X] (x y z : X) : ((b x y)*(K (T z y) x)) = (b (T x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (Eq.symm (e2562 z y x)))) (e2843 x y z))
theorem e13663 [Identities X] (x y z u : X) : ((K x (L y z u))*(z*u)) = (((K x y)*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e13479 x y z u))) (e72 (K x y) z u))
theorem e13664 [Identities X] (x y z u : X) : ((K (L x y z) u)*(((K u x)*y)*z)) = (y*z) :=
  (e2616 u (L x y z) (y*z) (((K u x)*y)*z) (e13663 u x y z))
theorem e13665 [Identities X] (x y z u : X) : ((K (L x y z) (T u y))*((y*(K u x))*z)) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (L x y z) (T u y))*(j*z))) (e2933 u y x))) (e13664 x y z (T u y)))
theorem e13666 [Identities X] (x y z u : X) : ((K x (L (T y z) z u))*((z*(K y x))*u)) = (z*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((z*(K y x))*u))) (e7216 x z u (T y z)))) (e13665 x z u y))
theorem e13667 [Identities X] (x y z u w : X) : (K x (T ((y*(K z x))*u) w)) = (K x (T (y*u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j w))) (e13666 x z y u))) (e9238 x (L (T z y) y u) ((y*(K z x))*u) w)))
theorem e13668 [Identities X] (x y z u w : X) : (K x (T ((b (T x y) z)*u) w)) = (K x (T ((b x z)*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (j*u) w))) (e13662 x z y))) (e13667 x (b x z) (T y z) u w))
theorem e13669 [Identities X] (x y z u : X) : (K (T x y) (z*(b (T x y) u))) = (K x (T ((b x z)*u) y)) :=
  (e12526 (K (T x y) (z*(b (T x y) u))) (K x (T ((b (T x y) z)*u) y)) (K x (T ((b x z)*u) y)) (e13661 x y z u) (e13668 x y z u y))
theorem e13670 [Identities X] (x y z u : X) : (K x (T (y*(b (T x z) u)) z)) = (K x (T ((b x y)*u) z)) :=
  (e13652 x z (y*(b (T x z) u)) (K x (T ((b x y)*u) z)) (e13669 x z y u))
theorem e13671 [Identities X] (x y z u : X) : (K x (T ((b x y)*z) u)) = (K x (T (y*(b x z)) u)) :=
  (Eq.symm (e13658 x y u z u (K x (T ((b x y)*z) u)) (e13670 x y u z)))
theorem e13672 [Identities X] (x y z u w : X) : (s x ((K y (T (z*(b y u)) w))*x)) = (K (T ((b y z)*u) w) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*x))) (e13671 y z u w))) (e2831 x y (T ((b y z)*u) w)))
theorem e13673 [Identities X] (x y z u : X) : (K (T ((b x y)*z) u) x) = (K (T (y*(b x z)) u) x) :=
  (Eq.symm (e13653 (1:X) x (T (y*(b x z)) u) (K (T ((b x y)*z) u) x) (e13672 (1:X) x y z u)))
theorem e13674 [Identities X] (x y z u : X) : (K (T ((b x y)*z) u) x) = (K (y*(b x z)) (T x u)) :=
  (Eq.symm (e12439 (K (y*(b x z)) (T x u)) (K (T (y*(b x z)) u) x) (K (T ((b x y)*z) u) x) (Eq.symm (e2562 (y*(b x z)) u x)) (e13673 x y z u)))
theorem e13675 [Identities X] (x y z u : X) : (K ((b x y)*z) (T x u)) = (K (y*(b x z)) (T x u)) :=
  (e13652 ((b x y)*z) u x (K (y*(b x z)) (T x u)) (e13674 x y z u))
theorem e13676 [Identities X] (x y z u w : X) : (K x (L (L y z (b z (1:X))) u w)) = (K x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e190 y u w z (b z (1:X))))) (e9072 x (L y u w) z))
theorem e13677 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (s y (b z (1:X))) u w)) = (K x (L (y*z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u w))) (e13369 y z))) (e13676 x (s y (b z (1:X))) z u w)))
theorem e13678 [Identities X] (x y z : X) : (K x (b (s y z) (1:X))) = (b (K (s z y) x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2940 y z x))) (e2399 (b (s y z) (1:X)) x)))
theorem e13679 [Identities X] (x y : X) : (K (T x y) y) = (b (K y x) (1:X)) :=
  (Eq.symm (e12467 (K (T x y) y) (K x (s (x*y) x)) (b (K y x) (1:X)) (e3900 x y) (Eq.symm (e1930 x y))))
theorem e13680 [Identities X] (x y : X) : (s (1:X) (T (K x y) (b (x*y) (y*x)))) = (b (b (y*x) (x*y)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (T j (b (x*y) (y*x))))) (Eq.symm (e5 x y)))) (e7266 (y*x) (x*y)))
theorem e13681 [Identities X] (x y : X) : (s (1:X) (T (K x y) (K y x))) = (b (b (y*x) (x*y)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (T (K x y) j))) (Eq.symm (e5 y x)))) (e13680 x y))
theorem e13682 [Identities X] (x y : X) : (s (1:X) (T (K x y) (K y x))) = (b (K x y) (1:X)) :=
  (Eq.trans (e13681 x y) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e5 x y))))
theorem e13683 [Identities X] (x y : X) : (s (1:X) (K x y)) = (b (K x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e2719 x y y))) (e13682 x y))
theorem e13684 [Identities X] (x y : X) : ((b (K x y) (1:X))*(K x y)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e13683 x y))) (e17 (1:X) (K x y)))
theorem e13685 [Identities X] (x y : X) : ((K (T x y) y)*(K y x)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (Eq.symm (e13679 x y)))) (e13684 y x))
theorem e13686 [Identities X] (x y z : X) : (b (K (T x y) y) (1:X)) = z → (K y x) = z :=
  fun h1 => (Eq.symm (e12498 (K (T x y) y) (K y x) z (Eq.trans (congrArg (fun j : X => (b (K (T x y) y) j)) (e13685 x y)) h1)))
theorem e13687 [Identities X] (x y z : X) : (b (K x y) (1:X)) = z → (K y x) = z :=
  fun h1 => (e13686 x y z (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e3901 x y)) h1))
theorem e13688 [Identities X] (x y z u : X) : (K x (b (s y z) (1:X))) = u → (K x (s z y)) = u :=
  fun h1 => (e13687 (s z y) x u (Eq.trans (Eq.symm (e13678 x y z)) h1))
theorem e13689 [Identities X] (x y z u w : X) : (K x (b (R (s y z) z u) (1:X))) = w → (K x (s (z*u) (y*u))) = w :=
  fun h1 => (e13688 x (y*u) (z*u) w (Eq.trans (congrArg (fun j : X => (K x (b j (1:X)))) (Eq.symm (e49 y z u))) h1))
theorem e13690 [Identities X] (x y z u w : X) : (R (K x (s y z)) y u) = w → (K x (s (y*u) (z*u))) = w :=
  fun h1 => (e13689 x z y u w (Eq.trans (e3155 x z y y u) h1))
theorem e13691 [Identities X] (x y z u : X) : (K x (L (s y z) y u)) = (K x (s (y*u) (z*u))) :=
  (Eq.symm (e13690 x y z u (K x (L (s y z) y u)) (e13479 x (s y z) y u)))
theorem e13692 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (y*z) y u)) = (K x (s (y*u) ((b z (1:X))*u))) :=
  (e12526 (K x (L (y*z) y u)) (K x (L (s y (b z (1:X))) y u)) (K x (s (y*u) ((b z (1:X))*u))) (Eq.symm (e13677 x y z y u)) (e13691 x y (b z (1:X)) u))
theorem e13693 [Identities X] (x y z u w v5 : X) : ((a x y (K z u))*w) = v5 → ((a x y (K u z))*v5) = w :=
  fun h1 => (e12642 (a x y (K u z)) w v5 (Eq.trans (e8539 x y u z w) h1))
theorem e13694 [Identities X] (x y z u : X) : ((a x y (K z u))*(K u z)) = (K u (L z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u z))) (e13639 z u y x))) (e6372 z u (L z y x)))
theorem e13695 [Identities X] (x y z u : X) : ((a x y (K z u))*(K x u)) = (K x (L u y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x u))) (e9066 z y u x))) (e13694 z y u x))
theorem e13696 [Identities X] (x y z u : X) : ((a x y (K z u))*(K x (L z y u))) = (K x z) :=
  (e13693 x y u z (K x z) (K x (L z y u)) (e13695 x y u z))
theorem e13697 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (y*z) u))*(K x (s (y*u) ((b z (1:X))*u)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K (y*z) u))*j)) (e13692 x y z u))) (e13696 x y (y*z) u))
theorem e13698 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x (b y z) (K ((b y z)*u) (T y w)))*(K x (s (T ((b (s (w*y) w) z)*y) (K y w)) ((b u (1:X))*(T y w))))) = (K x ((b y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x (b y z) (K ((b y z)*u) (T y w)))*(K x (s j ((b u (1:X))*(T y w)))))) (Eq.symm (e13621 w y z)))) (e13697 x (b y z) u (T y w)))
theorem e13699 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x (b y z) (K (z*(b y u)) (T y w)))*(K x (s (T ((b (s (w*y) w) z)*y) (K y w)) ((b u (1:X))*(T y w))))) = (K x ((b y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x (b y z) j)*(K x (s (T ((b (s (w*y) w) z)*y) (K y w)) ((b u (1:X))*(T y w)))))) (e13675 y z u w))) (e13698 x y z u w))
theorem e13700 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (x*(b y z)) (b y x) (K y u))*(K u (s (T ((b (s (w*y) w) x)*y) (K y w)) ((b z (1:X))*(T y w))))) = (K u ((b y x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (s (T ((b (s (w*y) w) x)*y) (K y w)) ((b z (1:X))*(T y w)))))) (e13297 u (b y x) (x*(b y z)) y w))) (e13699 u y x z w))
theorem e13701 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (x*(b y z)) x (K y u))*(K u (s (T ((b (s (w*y) w) x)*y) (K y w)) ((b z (1:X))*(T y w))))) = (K u ((b y x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (s (T ((b (s (w*y) w) x)*y) (K y w)) ((b z (1:X))*(T y w)))))) (e13641 (x*(b y z)) y x u))) (e13700 x y z u w))
theorem e13702 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (x*y) x (K z u))*(K u (s (T ((b (s (w*z) w) x)*z) (K z w)) ((b y (1:X))*(T z w))))) = (K u ((b z x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (s (T ((b (s (w*z) w) x)*z) (K z w)) ((b y (1:X))*(T z w)))))) (e13637 x z y x u))) (e13701 x z y u w))
theorem e13703 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (x*y) x (K z u))*(K u (s ((b z x)*(T z w)) ((b y (1:X))*(T z w))))) = (K u ((b z x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (x*y) x (K z u))*(K u (s j ((b y (1:X))*(T z w)))))) (e13621 w z x))) (e13702 x y z u w))
theorem e13704 [Identities X] [FlexibleAll X] (x y z u : X) : ((a (x*y) x (K z u))*(K u (s ((b z x)*z) ((b y (1:X))*z)))) = (K u ((b z x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (x*y) x (K z u))*j)) (e13612 u (b z x) z (1:X) (b y (1:X))))) (e13703 x y z u (1:X)))
theorem e13705 [Identities X] [FlexibleAll X] (x y z u : X) : ((a (x*y) x (K z u))*(K u (s (T x z) ((b y (1:X))*z)))) = (K u ((b z x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (x*y) x (K z u))*(K u (s j ((b y (1:X))*z))))) (Eq.symm (e12473 x z)))) (e13704 x y z u))
theorem e13706 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K (z*y) u))*(K x (s (T y u) ((b z (1:X))*u)))) = (K x ((b u y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (s (T y u) ((b z (1:X))*u))))) (e13362 y z y u x))) (e13705 y z u x))
theorem e13707 [FlexibleAll X] (x y z u : X) : (L x y x) = (b (a z u z) x) :=
  (e12439 (L x y x) x (b (a z u z) x) (e12457 x y) (e12573 z u x))
theorem e13708 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a x y x) (z*u)) = ((b (a w v5 w) z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*u))) (e12666 w v5 (b (a w v5 w) z) u x y))) (e3411 (a w v5 w) z u))
theorem e13709 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x y x) (z*u)) = ((L z w z)*u) :=
  (Eq.trans (e13708 x y z u (1:X) (1:X)) (congrArg (fun j : X => (j*u)) (Eq.symm (e13707 z w (1:X) (1:X)))))
theorem e13710 [Identities X] [FlexibleAll X] (x y z u w : X) : (((L x y x)*z)*(a u w u)) = (x*z) :=
  (e12577 (1:X) (1:X) (x*z) ((L x y x)*z) u w (e13709 (1:X) (1:X) x z y))
theorem e13711 (x y z u : X) : ((x*(b x y))*z) = u → (y*z) = u :=
  fun h1 => (e12650 y (b x y) z u (Eq.trans (congrArg (fun j : X => ((j*(b x y))*z)) (e165 y x)) h1))
theorem e13712 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*(b (L x y x) z)) = u → (z*(a w v5 w)) = u :=
  fun h1 => (e13711 (L x y x) z (a w v5 w) u (Eq.trans (e13710 x y (b (L x y x) z) w v5) h1))
theorem e13713 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((s x (L y z y))*y) = u → (x*(a w v5 w)) = u :=
  fun h1 => (e13712 y z x u w v5 (Eq.trans (Eq.symm (e5347 x y z)) h1))
theorem e13714 (x y z : X) : (s ((s x y)*y) z) = (s x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((s j y)*y) z)) (e17 x z))) (e400 (s x z) z y))
theorem e13715 [Identities X] (x y z u : X) : ((s (s x y) (L y z u))*y) = (s x (L y z u)) :=
  (Eq.symm (e12526 (s x (L y z u)) (s ((s x y)*y) (L y z u)) ((s (s x y) (L y z u))*y) (Eq.symm (e13714 x y (L y z u))) (e5365 (s x y) y z u)))
theorem e13716 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (L y z y)) = ((s x y)*(a u w u)) :=
  (Eq.symm (e13713 (s x y) y z (s x (L y z y)) u w (e13715 x y z y)))
theorem e13717 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y x)*(z*u)) = (z*(u*(a w v5 w))) :=
  (Eq.trans (e12648 x y z u w v5) (congrArg (fun j : X => (z*j)) (e5398 w v5 u)))
theorem e13718 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((a y z y)*u)) = (K x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12646 u (1:X) y z))) (e3456 x u (1:X)))
theorem e13719 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(z*(a u w u)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13717 (1:X) (1:X) y z u w))) (e13718 x (1:X) (1:X) (y*z)))
theorem e13720 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(s z (L u w u)))) = (K x (y*(s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e13716 z u w (1:X) (1:X))))) (e13719 x y (s z u) (1:X) (1:X)))
theorem e13721 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s (z*u) z))) = (K x (y*(z*(s u z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e1577 z u z))) (e13720 x y (z*u) z (s u z))))
theorem e13722 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s (z*(b u z)) z))) = (K x (y*(s z u))) :=
  (Eq.trans (e13721 x y z (b u z)) (congrArg (fun j : X => (K x (y*j))) (e13230 z u)))
theorem e13723 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(z*(s (b u z) z)))) = (K x (y*(s z u))) :=
  (e12526 (K x (y*(z*(s (b u z) z)))) (K x (y*(s (z*(b u z)) z))) (K x (y*(s z u))) (Eq.symm (e13721 x y z (b u z))) (e13722 x y z u))
theorem e13724 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y (K (z*(s (b u z) z)) (b y (1:X))))*(s z u))) = (K x ((z*(s (b u z) z))*(b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12981 y (z*(s (b u z) z))))) (e13723 x (b y (K (z*(s (b u z) z)) (b y (1:X)))) z u)))
theorem e13725 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y (K (z*(s (b u z) z)) (b y (1:X))))*(s z u))) = (K x (s (z*(s (b u z) z)) y)) :=
  (e12526 (K x ((b y (K (z*(s (b u z) z)) (b y (1:X))))*(s z u))) (K x ((z*(s (b u z) z))*(b y (1:X)))) (K x (s (z*(s (b u z) z)) y)) (e13724 x y z u) (e11556 x (z*(s (b u z) z)) y))
theorem e13726 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(s (b z y) y)) u)) = (K x ((b u (K (s y z) (b u (1:X))))*(s y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((b u (K j (b u (1:X))))*(s y z)))) (e13230 y z))) (e13725 x u y z)))
theorem e13727 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(s (b z y) y)) u)) = (K x ((s y z)*(b u (1:X)))) :=
  (Eq.trans (e13726 x y z u) (congrArg (fun j : X => (K x j)) (e12981 u (s y z))))
theorem e13728 (x : X) : (K x x) = (1:X) :=
  (e12526 (K x x) (b (x*x) (x*x)) (1:X) (e5 x x) (e243 (x*x)))
theorem e13729 [Identities X] (x y z u : X) : (K (s x ((K y z)*u)) z) = (K (s x u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x j) z)) (e3729 y z u))) (e4505 x ((K y z)*u) z (T y u))))
theorem e13730 [Identities X] (x y z u w : X) : (K x (s y ((K z x)*u))) = (s w ((K (s y u) x)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e13729 y z x u))) (e2831 w (s y ((K z x)*u)) x)))
theorem e13731 (x y : X) : (s x (1:X)) = y → x = y :=
  fun h1 => (e4773 x y (Eq.trans (Eq.symm (e12449 x)) h1))
theorem e13732 [Identities X] (x y z u : X) : (s x ((K y z)*(K z y))) = u → x = u :=
  fun h1 => (e13731 x u (Eq.trans (congrArg (fun j : X => (s x j)) (Eq.symm (e3385 y z))) h1))
theorem e13733 [Identities X] (x y z u w : X) : (K x (s y ((K z x)*u))) = w → (K x (s y u)) = w :=
  fun h1 => (e13732 (K x (s y u)) (s y u) x w (Eq.trans (Eq.symm (e13730 x y z u (K x (s y u)))) h1))
theorem e13734 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b z (K x u)))) = w → (K x (s y z)) = w :=
  fun h1 => (e13733 x y u z w (Eq.trans (e13371 x y u x z) h1))
theorem e13735 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(b z (1:X)))) = u → (K x (s y z)) = u :=
  fun h1 => (e13734 x y z x u (Eq.trans (congrArg (fun j : X => (K x (y*(b z j)))) (e13728 x)) h1))
theorem e13736 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (y*(s (b z y) y)) u)) = w → (K x (s (s y z) u)) = w :=
  fun h1 => (e13735 x (s y z) u w (Eq.trans (Eq.symm (e13727 x y z u)) h1))
theorem e13737 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (y*(s z y)) u)) = w → (K x (s (s y (s y z)) u)) = w :=
  fun h1 => (e13736 x y (s y z) u w (Eq.trans (congrArg (fun j : X => (K x (s (y*(s j y)) u))) (e97 y z)) h1))
theorem e13738 [Identities X] (x y z u w : X) : (K x (b (T y (K z u)) w)) = (K x (b y w)) :=
  (e12526 (K x (b (T y (K z u)) w)) (K x ((K y (K z u))*(b y w))) (K x (b y w)) (Eq.symm (e10617 x y (K z u) w)) (e10951 x y z u (b y w)))
theorem e13739 [Identities X] (x y z u w : X) : (K x (b (T y (T z u)) w)) = (K x (b (T y z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e2581 y z u))) (e13738 x (T y z) z u w))
theorem e13740 [Identities X] [FlexibleAll X] (x y : X) : (T (b x y) x) = (b (T x y) y) :=
  (e12439 (T (b x y) x) (b x (T y x)) (b (T x y) y) (e12747 x y) (e3836 x y))
theorem e13741 [Identities X] (x y z u : X) : (K x (T (b y z) y)) = u → (K x (s z y)) = u :=
  fun h1 => (e13595 x (s z y) y u (Eq.trans (congrArg (fun j : X => (K x (T j y))) (e43 z y)) h1))
theorem e13742 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (T y z) z)) = u → (K x (s z y)) = u :=
  fun h1 => (e13741 x y z u (Eq.trans (congrArg (fun j : X => (K x j)) (e13740 y z)) h1))
theorem e13743 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (T y z) (T z u))) = w → (K x (s (T z u) y)) = w :=
  fun h1 => (e13742 x y (T z u) w (Eq.trans (e13739 x y z u (T z u)) h1))
theorem e13744 [Identities X] (x y z : X) : (K x (K y (b y z))) = (K z (K y x)) :=
  (e12439 (K x (K y (b y z))) (K x (K y z)) (K z (K y x)) (e3337 x y z) (e2585 z y x))
theorem e13745 [Identities X] (x y z : X) : (K x (K (b x y) z)) = (K y (K x z)) :=
  (Eq.symm (e12439 (K y (K x z)) (K z (K x (b x y))) (K x (K (b x y) z)) (Eq.symm (e13744 z x y)) (e2590 x (b x y) z)))
theorem e13746 [Identities X] (x y z u : X) : ((K x (K y z))*(K z (b (T x u) y))) = (K z (s y (T x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (b (T x u) y)))) (e10807 y z x u))) (e13604 y z (T x u)))
theorem e13747 [Identities X] (x y z u w : X) : ((K x (K (b y z) u))*(K u (b (T x w) (s z y)))) = (K u (s (s z y) (T x w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (b (T x w) (s z y))))) (e10831 x z y u))) (e13746 x (s z y) u w))
theorem e13748 [Identities X] (x y z u : X) : ((K x (K y z))*(K z (b (T y u) (s x y)))) = (K z (s (s x y) (T y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (b (T y u) (s x y))))) (e13745 y x z))) (e13747 y y x z u))
theorem e13749 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s ((a y z y)*u) w)) = (K x (s u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e7307 y z u w)))) (e13718 x y z (s u w)))
theorem e13750 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T (y*z) y) u)) = (K x (s (z*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (Eq.symm (e12645 y z (1:X) (1:X))))) (e13749 x (1:X) (1:X) (z*y) u))
theorem e13751 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((b y z)*y) u)) = (K x (s (T z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (T j y) u))) (e3 y z))) (e13750 x y (b y z) u)))
theorem e13752 [Identities X] [FlexibleAll X] (x y z : X) : (K x (s (T y z) z)) = (K x (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e15 (b z y) z))) (e13751 x z y z)))
theorem e13753 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (T y z) (T z u))) = (K x (b (T z u) y)) :=
  (Eq.symm (e12526 (K x (b (T z u) y)) (K x (s (T y (T z u)) (T z u))) (K x (s (T y z) (T z u))) (Eq.symm (e13752 x y (T z u))) (e10968 x y z u (T z u))))
theorem e13754 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (b y z) (T y u))) = (K x (b (T y u) (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j (T y u)))) (e43 z y))) (e13753 x (s z y) y u))
theorem e13755 (x y z : X) : (x*(1:X)) = (y*z) → (b y x) = z :=
  fun h1 => (e24 y (b y x) z (Eq.trans (e35 y x) h1))
theorem e13756 (x y z u : X) : (x*(b x y)) = (z*u) → (b z y) = u :=
  fun h1 => (e13755 y z u (Eq.trans (Eq.symm (e35 x y)) h1))
theorem e13757 (x y z u w : X) : (x*(y*(b y (b x z)))) = (u*w) → (b u z) = w :=
  fun h1 => (e13756 x z u w (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e3 y (b x z)))) h1))
theorem e13758 [Identities X] (x y z : X) : ((T x y)*(b x (b (T x y) z))) = (b x z) :=
  (Eq.symm (e13757 (T x y) x z x ((T x y)*(b x (b (T x y) z))) (e156 x y (b x (b (T x y) z)))))
theorem e13759 [Identities X] (x y z : X) : (b (T x y) (b x z)) = (b x (b (T x y) z)) :=
  (e117 (T x y) (b x (b (T x y) z)) (b x z) (e13758 x y z))
theorem e13760 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (K y (K x z)) :=
  (Eq.symm (e12439 (K y (K x z)) (K x (K z y)) (K x (K y (T z u))) (Eq.symm (e2590 x z y)) (e10821 x y z u)))
theorem e13761 [Identities X] (x y z u w : X) : ((K x (K y z))*u) = w → ((K x (K z y))*w) = u :=
  fun h1 => (e2616 (K z y) x u w (Eq.trans (congrArg (fun j : X => (j*u)) (e2541 z y x)) h1))
theorem e13762 [Identities X] (x y z : X) : ((K x (K y z))*(K x (s y z))) = (K x (b z y)) :=
  (e13761 x z y (K x (b z y)) (K x (s y z)) (e3339 x z y))
theorem e13763 [Identities X] (x y z u : X) : ((K x (K y z))*(K y (s x (T z u)))) = (K y (b (T z u) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (s x (T z u))))) (e13760 y x z u))) (e13762 y x (T z u)))
theorem e13764 [Identities X] (x y z u : X) : ((K (b x y) (K z x))*(K z (s (b x y) (T x u)))) = (K z (b x (b (T x u) y))) :=
  (Eq.trans (e13763 (b x y) z x u) (congrArg (fun j : X => (K z j)) (e13759 x u y)))
theorem e13765 [Identities X] (x y z u : X) : ((K x (K (b x y) z))*(K z (s (b x y) (T x u)))) = (K z (b x (b (T x u) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s (b x y) (T x u))))) (e2590 (b x y) z x))) (e13764 x y z u))
theorem e13766 [Identities X] (x y z u : X) : ((K x (K y z))*(K z (s (b y x) (T y u)))) = (K z (b y (b (T y u) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s (b y x) (T y u))))) (e13745 y x z))) (e13765 y x z u))
theorem e13767 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y z))*(K z (b (T y u) (s x y)))) = (K z (b y (b (T y u) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (e13754 z y x u))) (e13766 x y z u))
theorem e13768 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s y z) (T z u))) = (K x (b z (b (T z u) y))) :=
  (e12526 (K x (s (s y z) (T z u))) ((K y (K z x))*(K x (b (T z u) (s y z)))) (K x (b z (b (T z u) y))) (Eq.symm (e13748 y z x u)) (e13767 y z x u))
theorem e13769 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((K y z)*u)) = (K x (u*(K z y))) :=
  (e13436 x z y u (K x (u*(K z y))) (e13446 x z y u))
theorem e13770 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((K y z)*(s u y))) = (K x (s u (T y z))) :=
  (Eq.trans (e13769 x y z (s u y)) (congrArg (fun j : X => (K x j)) (e5349 u y z)))
theorem e13771 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (T z (K u w)))) = (K x (s y z)) :=
  (e12526 (K x (s y (T z (K u w)))) (K x ((K z (K u w))*(s y z))) (K x (s y z)) (Eq.symm (e13770 x z (K u w) y)) (e10951 x z u w (s y z)))
theorem e13772 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s y (T z (T u w)))) = (K x (s y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e2581 z u w))) (e13771 x y (T z u) u w))
theorem e13773 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b y z) z)) = u → (K x (s z y)) = u :=
  fun h1 => (e13595 x (s z y) z u (Eq.trans (congrArg (fun j : X => (K x (T j z))) (e12746 z y)) h1))
theorem e13774 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b y (z*u)) (u*z))) = (K x (s (z*u) y)) :=
  (Eq.symm (e13773 x y (z*u) (K x (T (b y (z*u)) (u*z))) (e11562 x (b y (z*u)) z u)))
theorem e13775 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b y (z*(s u z))) u)) = (K x (s (z*(s u z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b y (z*(s u z))) j))) (e17 u z))) (e13774 x y z (s u z)))
theorem e13776 [Identities X] (x y : X) : (s (s (x*y) x) (T x y)) = (s y x) :=
  (e19 (s y x) (T x y) (s (x*y) x) (e731 y x))
theorem e13777 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s (y*(z*(s u z))) y) (T y (z*(s u z))))) = (K x (T (b y (z*(s u z))) u)) :=
  (Eq.symm (Eq.trans (e13775 x y z u) (congrArg (fun j : X => (K x j)) (Eq.symm (e13776 y (z*(s u z)))))))
theorem e13778 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s (y*(z*(s u z))) y) (T y (z*(s u z))))) = (K x (s (z*(s u z)) y)) :=
  (Eq.symm (e12439 (K x (s (z*(s u z)) y)) (K x (T (b y (z*(s u z))) u)) (K x (s (s (y*(z*(s u z))) y) (T y (z*(s u z))))) (Eq.symm (e13775 x y z u)) (e13777 x y z u)))
theorem e13779 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s (y*(z*(s u z))) y) (T y (T u z)))) = (K x (s (z*(s u z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (s (y*(z*(s u z))) y) j))) (e13067 y z u))) (e13778 x y z u))
theorem e13780 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s (y*(z*(s u z))) y) (T y u))) = (K x (s (z*(s u z)) y)) :=
  (e12526 (K x (s (s (y*(z*(s u z))) y) (T y u))) (K x (s (s (y*(z*(s u z))) y) (T y (T u z)))) (K x (s (z*(s u z)) y)) (Eq.symm (e13772 x (s (y*(z*(s u z))) y) y u z)) (e13779 x y z u))
theorem e13781 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (b (T y z) (y*(u*(s z u)))))) = (K x (s (u*(s z u)) y)) :=
  (e12526 (K x (b y (b (T y z) (y*(u*(s z u)))))) (K x (s (s (y*(u*(s z u))) y) (T y z))) (K x (s (u*(s z u)) y)) (Eq.symm (e13768 x (y*(u*(s z u))) y z)) (e13780 x y u z))
theorem e13782 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((K z y)*(u*(s z u))))) = (K x (s (u*(s z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e3473 y z (u*(s z u))))) (e13781 x y z u))
theorem e13783 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (T y z) (u*(s z u)))) = (K x (s (u*(s z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4992 y z (u*(s z u))))) (e13782 x y z u))
theorem e13784 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (T y z) (T z u))) = (K x (s (u*(s z u)) y)) :=
  (e12526 (K x (b (T y z) (T z u))) (K x (b (T y z) (u*(s z u)))) (K x (s (u*(s z u)) y)) (Eq.symm (e10538 x (T y z) u z)) (e13783 x y z u))
theorem e13785 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(s z y)) u)) = (K x (s (T z y) u)) :=
  (Eq.symm (e13743 x u z y (K x (s (y*(s z y)) u)) (e13784 x u z y)))
theorem e13786 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s y (s y z)) u)) = (K x (s (T z y) u)) :=
  (e13737 x y z u (K x (s (T z y) u)) (e13785 x y z u))
theorem e13787 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s (1:X) z))) = u → (K x (s y z)) = u :=
  fun h1 => (e13734 x y z (b x (1:X)) u (Eq.trans (congrArg (fun j : X => (K x (y*j))) (e12687 z x)) h1))
theorem e13788 [Identities X] (x y : X) : (T (x*(s (1:X) y)) y) = (b (b (x*(s (1:X) y)) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(s (1:X) y)) j)) (e97 (1:X) y))) (e5639 x (s (1:X) y)))
theorem e13789 [Identities X] [FlexibleAll X] (x y : X) : (s x (T (b y x) x)) = (T y x) :=
  (Eq.symm (e12439 (T y x) (b (b y x) x) (s x (T (b y x) x)) (e12460 y x) (e12756 x (b y x))))
theorem e13790 [FlexibleAll X] (x y z u : X) : (s (T x y) y) = ((b y x)*(a z u z)) :=
  (Eq.symm (e12439 ((b y x)*(a z u z)) (b y x) (s (T x y) y) (e12574 (b y x) z u) (e12875 x y)))
theorem e13791 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(a z u z))*w)) = (K x (y*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12668 (1:X) (1:X) y w z u))) (e13718 x (1:X) (1:X) (y*w)))
theorem e13792 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((s (T y z) z)*u)) = (K x ((b z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (Eq.symm (e13790 y z (1:X) (1:X))))) (e13791 x (b z y) (1:X) (1:X) u))
theorem e13793 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((s y (T z y))*u)) = (K x ((b z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e2551 y z))) (e13792 x y z u))
theorem e13794 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (b y z) z)*u)) = (K x ((T y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e13789 z y))) (e13793 x z (b y z) u)))
theorem e13795 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T (y*(s (1:X) z)) z)*u)) = (K x ((T (y*(s (1:X) z)) y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (Eq.symm (e13788 y z)))) (e13794 x (y*(s (1:X) z)) y u))
theorem e13796 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T (y*(s (1:X) z)) z)*u)) = (K x (((s (1:X) z)*y)*u)) :=
  (Eq.trans (e13795 x y z u) (congrArg (fun j : X => (K x (j*u))) (e12464 y (s (1:X) z))))
theorem e13797 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((T (y*(s (1:X) z)) z)*u)) = (K x (((b z (1:X))*y)*u)) :=
  (Eq.trans (e13796 x y z u) (congrArg (fun j : X => (K x ((j*y)*u))) (e12528 z)))
theorem e13798 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (((s (1:X) y)*z)*u)) = (K x (((b y (1:X))*z)*u)) :=
  (e12526 (K x (((s (1:X) y)*z)*u)) (K x ((T (z*(s (1:X) y)) y)*u)) (K x (((b y (1:X))*z)*u)) (Eq.symm (e13796 x z y u)) (e13797 x z y u))
theorem e13799 [Identities X] (x y z : X) : (K x (y*(s (1:X) z))) = (K x (s y z)) :=
  (e12526 (K x (y*(s (1:X) z))) (K x (y*(b z (1:X)))) (K x (s y z)) (e3220 x y z) (e11556 x y z))
theorem e13800 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (((b y (1:X))*z)*(s (1:X) u))) = (K x (s ((s (1:X) y)*z) u)) :=
  (e12526 (K x (((b y (1:X))*z)*(s (1:X) u))) (K x (((s (1:X) y)*z)*(s (1:X) u))) (K x (s ((s (1:X) y)*z) u)) (Eq.symm (e13798 x y z (s (1:X) u))) (e13799 x ((s (1:X) y)*z) u))
theorem e13801 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((s (1:X) y)*z) u)) = (K x (s ((b y (1:X))*z) u)) :=
  (Eq.symm (e13787 x ((b y (1:X))*z) u (K x (s ((s (1:X) y)*z) u)) (e13800 x y z u)))
theorem e13802 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((b y (1:X))*(y*z)) u)) = (K x (s (L z y (b y (1:X))) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (e2066 y z))) (e13801 x y (y*z) u)))
theorem e13803 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(b z (K x u)))) = (K x (s y z)) :=
  (Eq.symm (e13733 x y u z (K x (y*(b z (K x u)))) (e13371 x y u x z)))
theorem e13804 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((K y z)*u)*w)) = (K x ((u*(K y z))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12831 u (K y z) w))) (e10951 x u y z (((K y z)*u)*w))))
theorem e13805 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((K y z)*(s u z))*w)) = (K x ((s u (T z y))*w)) :=
  (Eq.trans (e13804 x y z (s u z) w) (congrArg (fun j : X => (K x (j*w))) (e5349 u z y)))
theorem e13806 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s y (T z (b z u)))*w)) = (K x (((K u z)*(s y z))*w)) :=
  (Eq.symm (Eq.trans (e13805 x u z y w) (congrArg (fun j : X => (K x ((s y j)*w))) (Eq.symm (e12459 z u)))))
theorem e13807 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s y (T z (b z u)))*w)) = (K x ((s y (T z u))*w)) :=
  (Eq.symm (e12439 (K x ((s y (T z u))*w)) (K x (((K u z)*(s y z))*w)) (K x ((s y (T z (b z u)))*w)) (Eq.symm (e13805 x u z y w)) (e13806 x y z u w)))
theorem e13808 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((s y (b (b z u) u))*w)) = (K x ((s y (T z u))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((s y j)*w))) (e145 z u))) (e13807 x y z u w))
theorem e13809 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (s (s y (b (b z u) u)) w)) = (K x ((s y (T z u))*(b w (K x v5)))) :=
  (e13734 x (s y (b (b z u) u)) w v5 (K x ((s y (T z u))*(b w (K x v5)))) (e13808 x y z u (b w (K x v5))))
theorem e13810 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (s (s y (b (b z u) u)) w)) = (K x (s (s y (T z u)) w)) :=
  (Eq.symm (e12439 (K x (s (s y (T z u)) w)) (K x ((s y (T z u))*(b w (K x (1:X))))) (K x (s (s y (b (b z u) u)) w)) (Eq.symm (e13803 x (s y (T z u)) w (1:X))) (e13809 x y z u w (1:X))))
theorem e13811 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s y (T z y)) u)) = (K x (s (b z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (e165 y (b z y)))) (e13810 x y z y u)))
theorem e13812 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(K y z)) = (b x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e9068 y z x))) (e12703 x (K y z))))
theorem e13813 [Identities X] (x y z : X) : ((K x (b x y))*((b x y)*z)) = ((s y x)*z) :=
  (Eq.trans (e2619 x (b x y) z) (congrArg (fun j : X => ((s j x)*z)) (e3 x y)))
theorem e13814 [FlexibleAll X] (x y z : X) : (K x (b x (1:X))) = (a y z y) :=
  (Eq.symm (e12439 (a y z y) (1:X) (K x (b x (1:X))) (e12572 y z) (e12686 x)))
theorem e13815 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((a z u z)*w))) = (K x (y*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12648 (1:X) (1:X) y w z u))) (e13718 x (1:X) (1:X) (y*w)))
theorem e13816 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*((K z (b z (1:X)))*u))) = (K x (y*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(j*u)))) (Eq.symm (e13814 z (1:X) (1:X))))) (e13815 x y (1:X) (1:X) u))
theorem e13817 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*((s (1:X) z)*u))) = (K x (y*((b z (1:X))*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13813 z (1:X) u))) (e13816 x y z ((b z (1:X))*u)))
theorem e13818 [Identities X] (x y z u : X) : (K (x*(K y x)) z) = (K x (T (T (T z u) u) y)) :=
  (e12526 (K (x*(K y x)) z) (K (x*(K y x)) (T (T z u) u)) (K x (T (T (T z u) u) y)) (Eq.symm (e3181 (x*(K y x)) z u)) (e2969 x y (T (T z u) u)))
theorem e13819 [Identities X] (x y z u : X) : (K (x*(K y x)) z) = u → (K x (T z y)) = u :=
  fun h1 => (e13595 x (T z y) y u (Eq.trans (Eq.symm (e13818 x y z y)) h1))
theorem e13820 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(s y x)) z) = u → (K y (T z x)) = u :=
  fun h1 => (e13819 y x z u (Eq.trans (congrArg (fun j : X => (K j z)) (e13066 y x)) h1))
theorem e13821 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*y) z) (y*x)) = (z*(K y (y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j z) (y*x))) (e12464 y x))) (e12938 (y*x) y z))
theorem e13822 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*y) z) (y*x)) = (z*(K y x)) :=
  (Eq.trans (e13821 x y z) (congrArg (fun j : X => (z*j)) (e12907 y x)))
theorem e13823 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (y*z))*(K z y)) = (b x (z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*y))) (e165 (y*z) x))) (e13822 y z (b x (y*z)))))
theorem e13824 [Identities X] (x y z : X) : ((K (s (x*y) x) z)*x) = (x*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3587 x y z))) (e2557 x (s (x*y) x) z)))
theorem e13825 [Identities X] (x y z u w v5 : X) : (K x ((K y (K z u))*w)) = v5 → (K x w) = v5 :=
  fun h1 => (e12625 x w v5 (Eq.trans (Eq.symm (e10950 x y z u w)) h1))
theorem e13826 [Identities X] (x y z u w v5 : X) : (K x (y*(K z (K u w)))) = v5 → (K x y) = v5 :=
  fun h1 => (e13825 x (s (y*z) y) u w y v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e13824 y z (K u w))) h1))
theorem e13827 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(K u (K w v5))))) = v6 → (K x (y*z)) = v6 :=
  fun h1 => (e13826 x (y*z) u w (L v5 z y) v6 (Eq.trans (congrArg (fun j : X => (K x j)) (e4874 y z u w v5)) h1))
theorem e13828 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(b z (u*(K w v5))))) = v6 → (K x (y*(b z ((K w v5)*u)))) = v6 :=
  fun h1 => (e13827 x y (b z ((K w v5)*u)) u w v5 v6 (Eq.trans (congrArg (fun j : X => (K x (y*j))) (e13823 z (K w v5) u)) h1))
theorem e13829 [Identities X] (x y z u w : X) : (K x (y*((K z u)*w))) = (K x (y*(w*(K z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3019 y (K z u) w))) (e10956 x (y*((K z u)*w)) w z u)))
theorem e13830 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y (L z u w))*(w*u))) = (K x (w*(u*(K y z)))) :=
  (Eq.trans (e13446 x y (L z u w) (w*u)) (congrArg (fun j : X => (K x j)) (e12559 w u y z)))
theorem e13831 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K (a y z u) w)*v5)) = (K x v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*v5))) (e12590 y z u w))) (e13599 x y z u w v5))
theorem e13832 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*(K (a u w v5) v6)))) = (K x (y*z)) :=
  (e12526 (K x (y*(z*(K (a u w v5) v6)))) (K x ((K (a u w v5) (L v6 z y))*(y*z))) (K x (y*z)) (Eq.symm (e13830 x (a u w v5) v6 z y)) (e13831 x u w v5 (L v6 z y) (y*z)))
theorem e13833 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*(a u w (K v5 v6))))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (Eq.symm (e12590 u w v5 v6)))) (e13832 x y z u w v5 v6))
theorem e13834 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b z (u*(K w v5))))) = (K x (y*((b z u)*(K w v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13476 z u (K w v5)))) (e13833 x y ((b z u)*(K w v5)) z (b z u) w v5))
theorem e13835 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b z (u*(K w v5))))) = (K x (y*((K w v5)*(b z u)))) :=
  (Eq.symm (e12439 (K x (y*((K w v5)*(b z u)))) (K x (y*((b z u)*(K w v5)))) (K x (y*(b z (u*(K w v5))))) (e13829 x y w v5 (b z u)) (e13834 x y z u w v5)))
theorem e13836 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(b z ((K u w)*v5)))) = (K x (y*((K u w)*(b z v5)))) :=
  (e13828 x y z v5 u w (K x (y*((K u w)*(b z v5)))) (e13835 x y z v5 u w))
theorem e13837 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K (x*(s y x)) (z*((K u w)*(b v5 v6)))) = (K y (T (z*(b v5 ((K u w)*v6))) x)) :=
  (Eq.symm (e13820 x y (z*(b v5 ((K u w)*v6))) (K (x*(s y x)) (z*((K u w)*(b v5 v6)))) (e13836 (x*(s y x)) z v5 u w v6)))
theorem e13838 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (K x (T (y*(b z ((K u w)*v5))) v6)) = v7 → (K x (T (y*((K u w)*(b z v5))) v6)) = v7 :=
  fun h1 => (e13820 v6 x (y*((K u w)*(b z v5))) v7 (Eq.trans (e13837 v6 x y u w z v5) h1))
theorem e13839 [Identities X] (x y z u : X) : (K x (T ((s (1:X) y)*z) u)) = (K x (T (b y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b j z) u))) (e97 (1:X) y))) (e9078 x (s (1:X) y) z u)))
theorem e13840 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K y w))) = (x*(L y u (K w z))) :=
  (Eq.trans (e12606 x y z u w) (congrArg (fun j : X => (x*j)) (Eq.symm (e13160 y u w z))))
theorem e13841 [Identities X] [FlexibleAll X] (x y z u : X) : ((((K x y)*z)*u)*(a y z (K u x))) = ((K x y)*(z*u)) :=
  (Eq.symm (e12439 ((K x y)*(z*u)) (((K x y)*z)*(L u z (K x y))) ((((K x y)*z)*u)*(a y z (K u x))) (Eq.symm (e37 (K x y) z u)) (e13840 ((K x y)*z) u y z x)))
theorem e13842 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((K y z)*u)*w)) = (K x ((K y z)*(u*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13841 y z u w))) (e13412 x (((K y z)*u)*w) z u w y)))
theorem e13843 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(K z u))) = w → (K x ((K z u)*y)) = w :=
  fun h1 => (e13445 x y (K z u) w (Eq.trans (e11087 x (y*(K z u)) z u) h1))
theorem e13844 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*z)*(K u w))) = (K x (y*(z*(K u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4587 y z (K u w)))) (e13412 x (y*(z*(K u w))) y z u w))
theorem e13845 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(u*w))) = (K x (u*(w*(K y z)))) :=
  (e13843 x (u*w) y z (K x (u*(w*(K y z)))) (e13844 x u w y z))
theorem e13846 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((K y z)*u)*w)) = (K x (u*(w*(K y z)))) :=
  (e12526 (K x (((K y z)*u)*w)) (K x ((K y z)*(u*w))) (K x (u*(w*(K y z)))) (e13842 x y z u w) (e13845 x y z u w))
theorem e13847 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K (x*(s y x)) (z*(u*(K w v5)))) = (K y (T (((K w v5)*z)*u) x)) :=
  (Eq.symm (e13820 x y (((K w v5)*z)*u) (K (x*(s y x)) (z*(u*(K w v5)))) (e13846 (x*(s y x)) w v5 z u)))
theorem e13848 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T (((K y z)*u)*w) v5)) = (K x (T (u*(w*(K y z))) v5)) :=
  (Eq.symm (e13820 v5 x (u*(w*(K y z))) (K x (T (((K y z)*u)*w) v5)) (e13847 v5 x u w y z)))
theorem e13849 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T ((s (1:X) y)*(z*(K u w))) v5)) = (K x (T ((s (K u w) y)*z) v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (j*z) v5))) (e12200 u w y))) (e13848 x u w (s (1:X) y) z v5)))
theorem e13850 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T (b y (z*(K u w))) v5)) = (K x (T ((s (K u w) y)*z) v5)) :=
  (e12526 (K x (T (b y (z*(K u w))) v5)) (K x (T ((s (1:X) y)*(z*(K u w))) v5)) (K x (T ((s (K u w) y)*z) v5)) (Eq.symm (e13839 x y (z*(K u w)) v5)) (e13849 x y z u w v5))
theorem e13851 [Identities X] (x y z u : X) : ((T (x*(K y z)) u)*(K z y)) = ((K z y)*(T ((K y z)*x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z y)*(T j u))) (e3616 x y z))) (e99 (K z y) (x*(K y z)) u)))
theorem e13852 [Identities X] (x y z u : X) : (K (x*y) (T z x)) = u → (K (y*x) z) = u :=
  fun h1 => (e13595 (y*x) z x u (Eq.trans (e5155 y x (T z x)) h1))
theorem e13853 [Identities X] (x y z u : X) : (K ((K x y)*z) u) = (K (z*(K x y)) u) :=
  (Eq.symm (e13852 (K x y) z u (K ((K x y)*z) u) (e11087 ((K x y)*z) u x y)))
theorem e13854 [Identities X] (x y z : X) : (T (x*(T y z)) (K z y)) = ((K y z)*(x*y)) :=
  (e12444 (x*(T y z)) (K z y) (x*y) ((K y z)*(x*y)) (e5592 x y z) (e2615 z y (x*y)))
theorem e13855 [Identities X] (x y z u : X) : (K ((K x y)*(z*x)) u) = (K (z*(T x y)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e13854 z x y))) (e11190 (z*(T x y)) y x u))
theorem e13856 [Identities X] (x y z u w : X) : (K ((K ((K x y)*z) u)*((K y x)*((K x y)*z))) w) = (K ((T (z*(K x y)) u)*(K y x)) w) :=
  (Eq.trans (e13855 ((K x y)*z) u (K y x) w) (congrArg (fun j : X => (K j w)) (Eq.symm (e13851 z x y u))))
theorem e13857 [Identities X] (x y z u w : X) : (K ((T (x*(K y z)) u)*(K z y)) w) = (K ((K ((K y z)*x) u)*x) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K ((K y z)*x) u)*j) w)) (e2615 z y x))) (e13856 y z x u w)))
theorem e13858 [Identities X] (x y z u w : X) : (K ((T (x*(K y z)) u)*(K z y)) w) = (K (x*(K ((K y z)*x) u)) w) :=
  (Eq.symm (e12439 (K (x*(K ((K y z)*x) u)) w) (K ((K ((K y z)*x) u)*x) w) (K ((T (x*(K y z)) u)*(K z y)) w) (Eq.symm (e13853 ((K y z)*x) u x w)) (e13857 x y z u w)))
theorem e13859 [Identities X] (x y z u w : X) : (K ((K x y)*(T ((K y x)*z) u)) w) = (K (z*(K ((K y x)*z) u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e13851 z y x u))) (e13858 z y x u w))
theorem e13860 [Identities X] [FlexibleAll X] (x y z : X) : (b ((K x y)*z) (1:X)) = (b z (K y x)) :=
  (e12731 (b z (K y x)) ((K x y)*z) (e13367 z y x))
theorem e13861 (x y z u : X) : (T x y) = (s (z*(T (T u y) z)) z) → u = x :=
  fun h1 => (e12483 u y x (Eq.trans (Eq.symm (e65 z (T u y))) (Eq.symm h1)))

end AimBound.Cert
