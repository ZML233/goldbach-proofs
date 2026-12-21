import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq040

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is mbol_KK_to_aK1@1:6460. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e22333 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y ((y*z)*u))) = (T x (y*(b (b u y) z))) :=
  (Eq.symm (e12526 (T x (y*(b (b u y) z))) (T x (b (b z (b u y)) y)) (T x (b y ((y*z)*u))) (Eq.symm (e21091 x z (b u y) y)) (e22332 x z u y)))
theorem e22334 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*z)*(b y u))) = (T x (y*(b (b z y) u))) :=
  (e12526 (T x ((y*z)*(b y u))) (T x (b y ((y*u)*z))) (T x (y*(b (b z y) u))) (Eq.symm (e22315 x y u z)) (e22333 x y u z))
theorem e22335 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((L (b y (b z y)) u w)*y)) = (T x ((z*(L (b z (1:X)) u w))*(b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e643 z u w y)))) (e21039 x y (L (b y (b z y)) u w))))
theorem e22336 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((y*(L (b y (1:X)) z u))*(b y w))) = v5 → (T x (w*(L (b w (b y w)) z u))) = v5 :=
  fun h1 => (e22119 x (L (b w (b y w)) z u) w v5 (Eq.trans (e22335 x w y z u) h1))
theorem e22337 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(b (b (L (b y (1:X)) z u) y) w))) = v5 → (T x (w*(L (b w (b y w)) z u))) = v5 :=
  fun h1 => (e22336 x y z u w v5 (Eq.trans (e22334 x y (L (b y (1:X)) z u) w) h1))
theorem e22338 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((b y z)*(y*(L (b y (1:X)) u w)))) = (T x (b (L y (b u (1:X)) (b w (1:X))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e21934 y u w z))) (e21039 x (y*(L (b y (1:X)) u w)) (b y z))))
theorem e22339 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (b (L y (b z (1:X)) (b u (1:X))) w)) = v5 → (T x (w*(L (b y (1:X)) z u))) = v5 :=
  fun h1 => (e22120 x (L (b y (1:X)) z u) w v5 (Eq.trans (congrArg (fun j : X => (T x (b j w))) (Eq.symm (e22241 y z u))) h1))
theorem e22340 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((b y z)*(y*(L (b y (1:X)) u w)))) = v5 → (T x (z*(L (b y (1:X)) u w))) = v5 :=
  fun h1 => (e22339 x y u w z v5 (Eq.trans (Eq.symm (e22338 x y z u w)) h1))
theorem e22341 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b y z)*(y*u))) = (T x (y*(b (b u y) z))) :=
  (e22119 x (y*u) (b y z) (T x (y*(b (b u y) z))) (e22334 x y u z))
theorem e22342 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (b (L (b y (1:X)) z u) y) w))) = (T x (w*(L (b y (1:X)) z u))) :=
  (Eq.symm (e22340 x y w z u (T x (y*(b (b (L (b y (1:X)) z u) y) w))) (e22341 x y w (L (b y (1:X)) z u))))
theorem e22343 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(L (b y (b z y)) u w))) = (T x (y*(L (b z (1:X)) u w))) :=
  (e22337 x z u w y (T x (y*(L (b z (1:X)) u w))) (e22342 x z u w y))
theorem e22344 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((b y z)*((b z (y*(L (b y z) u w)))*v5))) = (T x (v5*(L (b (b z y) (1:X)) u w))) :=
  (e12526 (T x ((b y z)*((b z (y*(L (b y z) u w)))*v5))) (T x (v5*(L (b v5 (b (b z y) v5)) u w))) (T x (v5*(L (b (b z y) (1:X)) u w))) (e22297 x y z u w v5) (e22343 x v5 (b z y) u w))
theorem e22345 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((b y z)*((a (b (b z y) (1:X)) u w)*v5))) = (T x (v5*(L (b (b z y) (1:X)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((b y z)*(j*v5)))) (e22295 z y u w))) (e22344 x y z u w v5))
theorem e22346 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((b y z)*((a (b y z) u w)*v5))) = (T x (v5*(L (b (b z y) (1:X)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((b y z)*(j*v5)))) (e22240 z y u w))) (e22345 x y z u w v5))
theorem e22347 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(L (b (b z u) (1:X)) w v5))) = (T x ((L (b u z) w v5)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e21795 (b u z) w v5 y))) (e22346 x u z w v5 y)))
theorem e22348 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(L (b (b z u) (1:X)) w v5))) = (T x (y*(L (b u z) w v5))) :=
  (Eq.symm (e12439 (T x (y*(L (b u z) w v5))) (T x ((L (b u z) w v5)*y)) (T x (y*(L (b (b z u) (1:X)) w v5))) (e21039 x y (L (b u z) w v5)) (e22347 x y z u w v5)))
theorem e22349 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(L (b (s z u) (1:X)) w v5))) = (T x (y*(L (b z u) w v5))) :=
  (e12526 (T x (y*(L (b (s z u) (1:X)) w v5))) (T x (y*(L (b (b u z) (1:X)) w v5))) (T x (y*(L (b z u) w v5))) (e22293 x y z u w v5) (e22348 x y u z w v5))
theorem e22350 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((a (b (s y z) (1:X)) u w)*(b (b z y) v5))) = (T x (v5*(L (b y z) u w))) :=
  (e12526 (T x ((a (b (s y z) (1:X)) u w)*(b (b z y) v5))) (T x (v5*(L (b (s y z) (1:X)) u w))) (T x (v5*(L (b y z) u w))) (e22283 x y z u w v5) (e22349 x v5 y z u w))
theorem e22351 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((a (s y z) u w)*(b (b y z) v5))) = (T x (v5*(L (b z y) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*(b (b y z) v5)))) (e22268 z y u w))) (e22350 x z y u w v5))
theorem e22352 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((y*z)*(L (b u w) y z))) = (T x (z*(b (b w u) y))) :=
  (Eq.symm (e12526 (T x (z*(b (b w u) y))) (T x ((a (s w u) y z)*(b (b w u) (y*z)))) (T x ((y*z)*(L (b u w) y z))) (Eq.symm (e22277 x w u y z)) (e22351 x w u y z (y*z))))
theorem e22353 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*((T z y)*(b u w)))) = (T x (y*(b (b w u) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e6363 z y (b u w)))) (e22352 x z y u w))
theorem e22354 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (b z u) w))) = (T x (y*(w*(b u z)))) :=
  (Eq.symm (e12526 (T x (y*(w*(b u z)))) (T x (y*((T w y)*(b u z)))) (T x (y*(b (b z u) w))) (Eq.symm (e22199 x y w y (b u z))) (e22353 x y w u z)))
theorem e22355 [Identities X] [FlexibleAll X] (x : X) : ((b x (1:X))*(b x (1:X))) = (b x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e26 x (b x (1:X))))) (e12764 (b x (1:X)) x))
theorem e22356 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((s y z)*u)) = (T x (u*(b z y))) :=
  (e22119 x u (s y z) (T x (u*(b z y))) (e21034 x u y z))
theorem e22357 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y y) (s x (b y (1:X)))) = y :=
  (e117 (L x y y) y (s x (b y (1:X))) (e21501 x y))
theorem e22358 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(b (b z y) z))) = (T x (z*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (z*j))) (e12440 z (b z y)))) (e22174 x z (b z y) y)))
theorem e22359 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*((b y z)*z))) = (T x (z*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e17289 z y))) (e22358 x y z))
theorem e22360 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*(z*(s y (b z (1:X)))))) = (T x ((s y (b z (1:X)))*(s y (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((L y z z)*(j*(s y (b z (1:X))))))) (e22357 y z))) (e22359 x (L y z z) (s y (b z (1:X)))))
theorem e22361 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*(z*(b (b z (1:X)) y)))) = (T x ((s y (b z (1:X)))*(s y (b z (1:X))))) :=
  (e22286 x (L y z z) z y (b z (1:X)) (T x ((s y (b z (1:X)))*(s y (b z (1:X))))) (e22360 x y z))
theorem e22362 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((L y z z)*(z*(b (b z (1:X)) y)))) = u → (T x ((s y (b z (1:X)))*(s y (b z (1:X))))) = u :=
  fun h1 => (e22119 x (s y (b z (1:X))) (s y (b z (1:X))) u (Eq.trans (Eq.symm (e22361 x y z)) h1))
theorem e22363 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (s z u) w))) = (T x (y*(w*(b z u)))) :=
  (e12526 (T x (y*(b (s z u) w))) (T x (y*(b (b u z) w))) (T x (y*(w*(b z u)))) (e22281 x y z u w) (e22354 x y u z w))
theorem e22364 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((T (b x y) (b z (b u w)))*(T x (b z (b (b w u) (1:X))))) = (T y (x*(b z (b (b w u) (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x (b z (b (b w u) (1:X)))))) (e21088 (b x y) z w u))) (e21175 x y (b z (b (b w u) (1:X)))))
theorem e22365 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((T (b x y) (b z (b u w)))*(T x (b z (b u w)))) = (T y (x*(b z (b (b w u) (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x y) (b z (b u w)))*j)) (e21088 x z w u))) (e22364 x y z u w))
theorem e22366 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b z (b (b u w) (1:X))))) = (T x (y*(b z (b w u)))) :=
  (Eq.symm (e12526 (T x (y*(b z (b w u)))) ((T (b y x) (b z (b w u)))*(T y (b z (b w u)))) (T x (y*(b z (b (b u w) (1:X))))) (Eq.symm (e21175 y x (b z (b w u)))) (e22365 y x z w u)))
theorem e22367 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*((b z (1:X))*u))) = w → (T x (b ((b u (1:X))*z) y)) = w :=
  fun h1 => (e22143 x y ((b u (1:X))*z) w (Eq.trans (congrArg (fun j : X => (T x (y*j))) (e13108 u z)) h1))
theorem e22368 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b ((b y (1:X))*z) u)) = (T x (u*(b z y))) :=
  (e22367 x u z y (T x (u*(b z y))) (e22128 x u z y))
theorem e22369 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(b z (b u (1:X))))) = (T x (b (u*z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (j*z) y))) (e12437 u))) (e22368 x (b u (1:X)) z y)))
theorem e22370 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b ((b y z)*u) w)) = (T x (w*(b u (b z y)))) :=
  (Eq.symm (e12526 (T x (w*(b u (b z y)))) (T x (w*(b u (b (b y z) (1:X))))) (T x (b ((b y z)*u) w)) (Eq.symm (e22366 x w u y z)) (e22369 x w u (b y z))))
theorem e22371 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x (1:X)) y)*(b z (1:X))) = (b (z*(T x y)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b z (1:X)))) (Eq.symm (e13229 x y)))) (e13109 (T x y) z))
theorem e22372 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*((T (b z (1:X)) u)*(b w (1:X))))) = (T x (y*(b (w*z) (1:X)))) :=
  (Eq.trans (e22199 x y (b z (1:X)) u (b w (1:X))) (congrArg (fun j : X => (T x (y*j))) (e13109 z w)))
theorem e22373 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (z*(T u w)) (1:X)))) = (T x (y*(b (z*u) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e22371 u w z))) (e22372 x y u w z))
theorem e22374 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (y*(T z u)) w)) = (T x (w*(b (y*z) (1:X)))) :=
  (Eq.symm (e12526 (T x (w*(b (y*z) (1:X)))) (T x (w*(b (y*(T z u)) (1:X)))) (T x (b (y*(T z u)) w)) (Eq.symm (e22373 x w y z u)) (e21048 x w (y*(T z u)))))
theorem e22375 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (y*(T z u)) w)) = (T x (b (y*z) w)) :=
  (Eq.symm (e12439 (T x (b (y*z) w)) (T x (w*(b (y*z) (1:X)))) (T x (b (y*(T z u)) w)) (Eq.symm (e21048 x w (y*z))) (e22374 x y z u w)))
theorem e22376 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (y*(s z u)) w)) = (T x (b (y*(b u z)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (y*j) w))) (e43 z u))) (e22375 x y (s z u) u w)))
theorem e22377 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (T y z) u)) = (T x (b y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e21019 y z u))) (e21030 x (b (T y z) u) y z)))
theorem e22378 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (y*z) u)) = (T x (b (z*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j u))) (e12464 z y))) (e22377 x (z*y) z u))
theorem e22379 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (y*(b z u)) w)) = (T x (w*(b y (b u z)))) :=
  (e12526 (T x (b (y*(b z u)) w)) (T x (b ((b z u)*y) w)) (T x (w*(b y (b u z)))) (e22378 x y (b z u) w) (e22370 x z u y w))
theorem e22380 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (y*(s z u)) w)) = (T x (w*(b y (b z u)))) :=
  (e12526 (T x (b (y*(s z u)) w)) (T x (b (y*(b u z)) w)) (T x (w*(b y (b z u)))) (e22376 x y z u w) (e22379 x y u z w))
theorem e22381 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(b (b z u) (b w v5)))) = (T x (y*(b (s w v5) (b u z)))) :=
  (Eq.symm (e12526 (T x (y*(b (s w v5) (b u z)))) (T x (b ((b z u)*(s w v5)) y)) (T x (y*(b (b z u) (b w v5)))) (Eq.symm (e22370 x z u (s w v5) y)) (e22380 x (b z u) w v5 y)))
theorem e22382 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((T (b x y) (b z (u*w)))*(T x (b z (b (b u (1:X)) w)))) = (T y (x*(b z (b (b u (1:X)) w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x (b z (b (b u (1:X)) w))))) (e22131 (b x y) z u w))) (e21175 x y (b z (b (b u (1:X)) w))))
theorem e22383 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((T (b x y) (b z (u*w)))*(T x (b z (u*w)))) = (T y (x*(b z (b (b u (1:X)) w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x y) (b z (u*w)))*j)) (e22131 x z u w))) (e22382 x y z u w))
theorem e22384 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b z (b (b u (1:X)) w)))) = (T x (y*(b z (u*w)))) :=
  (Eq.symm (e12526 (T x (y*(b z (u*w)))) ((T (b y x) (b z (u*w)))*(T y (b z (u*w)))) (T x (y*(b z (b (b u (1:X)) w)))) (Eq.symm (e21175 y x (b z (u*w)))) (e22383 y x z u w)))
theorem e22385 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(b (s (b z (1:X)) u) (b w v5)))) = (T x (y*(b (b v5 w) (z*u)))) :=
  (e12526 (T x (y*(b (s (b z (1:X)) u) (b w v5)))) (T x (y*(b (b v5 w) (b (b z (1:X)) u)))) (T x (y*(b (b v5 w) (z*u)))) (Eq.symm (e22381 x y v5 w (b z (1:X)) u)) (e22384 x y (b v5 w) z u))
theorem e22386 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(b (s (b z (1:X)) u) (b w v5)))) = (T x (y*((z*u)*(b w v5)))) :=
  (e12526 (T x (y*(b (s (b z (1:X)) u) (b w v5)))) (T x (y*(b (b v5 w) (z*u)))) (T x (y*((z*u)*(b w v5)))) (e22385 x y z u w v5) (e22354 x y v5 w (z*u)))
theorem e22387 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (s (b z (1:X)) u) (b (1:X) w)))) = (T x (y*((z*u)*w))) :=
  (Eq.trans (e22386 x y z u (1:X) w) (congrArg (fun j : X => (T x (y*((z*u)*j)))) (e10 w)))
theorem e22388 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (s (b z (1:X)) u) w))) = (T x (y*((z*u)*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(b (s (b z (1:X)) u) j)))) (e10 w))) (e22387 x y z u w))
theorem e22389 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(z*(b (b u (1:X)) w)))) = (T x (y*((u*w)*z))) :=
  (e12526 (T x (y*(z*(b (b u (1:X)) w)))) (T x (y*(b (s (b u (1:X)) w) z))) (T x (y*((u*w)*z))) (Eq.symm (e22363 x y (b u (1:X)) w z)) (e22388 x y u w z))
theorem e22390 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*((z*y)*z))) = (T x ((s y (b z (1:X)))*(s y (b z (1:X))))) :=
  (Eq.symm (e22362 x y z (T x ((L y z z)*((z*y)*z))) (e22389 x (L y z z) z z y)))
theorem e22391 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*(z*(y*z)))) = (T x ((s y (b z (1:X)))*(s y (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((L y z z)*j))) (e12435 z y))) (e22390 x y z))
theorem e22392 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*(z*(y*z)))) = (T x ((s y (b z (1:X)))*(b (b z (1:X)) y))) :=
  (Eq.symm (e12439 (T x ((s y (b z (1:X)))*(b (b z (1:X)) y))) (T x ((s y (b z (1:X)))*(s y (b z (1:X))))) (T x ((L y z z)*(z*(y*z)))) (Eq.symm (e22356 x y (b z (1:X)) (s y (b z (1:X))))) (e22391 x y z)))
theorem e22393 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*(z*(y*z)))) = (T x (y*(b ((b z (1:X))*(b z (1:X))) y))) :=
  (Eq.trans (e22392 x y z) (congrArg (fun j : X => (T x j)) (e21005 y (b z (1:X)) (b z (1:X)))))
theorem e22394 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*(z*(y*z)))) = (T x (y*(b (b z (b z (1:X))) y))) :=
  (Eq.trans (e22393 x y z) (congrArg (fun j : X => (T x (y*(b j y)))) (e22355 z)))
theorem e22395 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*(z*(y*z)))) = (T x (y*(y*(b (b z (1:X)) z)))) :=
  (Eq.symm (e12439 (T x (y*(y*(b (b z (1:X)) z)))) (T x (y*(b (b z (b z (1:X))) y))) (T x ((L y z z)*(z*(y*z)))) (Eq.symm (e22354 x y z (b z (1:X)) y)) (e22394 x y z)))
theorem e22396 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x ((L y z z)*(z*(y*z)))) = (T x (y*(y*(z*z)))) :=
  (Eq.trans (e22395 x y z) (congrArg (fun j : X => (T x (y*(y*j)))) (e22059 z)))
theorem e22397 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (T x (((y*z)*y)*(L z y (y*z)))) u) = (T x ((y*z)*((y*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) u)) (Eq.symm (e37 (y*z) y z)))) (e22036 x (y*z) u))
theorem e22398 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (T x ((y*(z*y))*(L z y (y*z)))) u) = (T x ((y*z)*((y*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x (j*(L z y (y*z)))) u)) (e12435 y z))) (e22397 x y z u))
theorem e22399 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (T x ((y*(z*y))*(L z y y))) u) = (T x ((y*z)*((y*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x ((y*(z*y))*j)) u)) (e21614 z y))) (e22398 x y z u))
theorem e22400 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (T x ((L y z z)*(z*(y*z)))) u) = (T x ((z*y)*((z*y)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e21039 x (z*(y*z)) (L y z z)))) (e22399 x z y u))
theorem e22401 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (T x (y*(y*(z*z)))) u) = (T x ((z*y)*((z*y)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e22396 x y z))) (e22400 x y z u))
theorem e22402 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (T x (y*y)) (z*(z*u))) = (T x ((y*z)*((y*z)*u))) :=
  (e12526 (T (T x (y*y)) (z*(z*u))) (T (T x (z*(z*(y*y)))) u) (T x ((y*z)*((y*z)*u))) (Eq.symm (e22198 x z (y*y) u)) (e22401 x z y u))
theorem e22403 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*z)*((y*z)*u))) = (T x (y*(y*(z*(z*u))))) :=
  (Eq.symm (e12526 (T x (y*(y*(z*(z*u))))) (T (T x (y*y)) (z*(z*u))) (T x ((y*z)*((y*z)*u))) (Eq.symm (e22036 x y (z*(z*u)))) (e22402 x y z u)))
theorem e22404 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(y*(z*(z*(b u (b z (b y (1:X))))))))) = (T x (b u (y*z))) :=
  (Eq.symm (e12526 (T x (b u (y*z))) (T x ((y*z)*((y*z)*(b u (b z (b y (1:X))))))) (T x (y*(y*(z*(z*(b u (b z (b y (1:X))))))))) (Eq.symm (e22195 x y z u)) (e22403 x y z (b u (b z (b y (1:X)))))))
theorem e22405 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(y*((b y (1:X))*(b z u))))) = (T x (b z (y*u))) :=
  (e12526 (T x (y*(y*((b y (1:X))*(b z u))))) (T x (y*(y*(u*(u*(b z (b u (b y (1:X))))))))) (T x (b z (y*u))) (Eq.symm (e22176 x y u z (b y (1:X)))) (e22404 x y u z))
theorem e22406 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(L (b z u) y (b y (1:X))))) = (T x (b z (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e12732 y (b z u)))) (e22405 x y z u))
theorem e22407 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*y)*(b y (b z u)))) = (T x (b z (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e22023 y (b z u)))) (e22406 x y z u))
theorem e22408 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(y*(b y (b z u))))) = (T x (b z (y*u))) :=
  (e12526 (T x (y*(y*(b y (b z u))))) (T x ((y*y)*(b y (b z u)))) (T x (b z (y*u))) (Eq.symm (e21233 x y (b y (b z u)))) (e22407 x y z u))
theorem e22409 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (z*u))) = (T x (z*(b y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (z*j))) (e3 z (b y u)))) (e22408 x z y u)))
theorem e22410 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s x y) z) u)*(T (s x y) w)) = v5 → ((T (b (b y x) z) u)*(T (b y x) w)) = v5 :=
  fun h1 => (e21185 (b y x) w (T (b (b y x) z) u) v5 (Eq.trans (e21224 y x w z u) h1))
theorem e22411 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y (T z u) w)) = (x*(K x (L y z w))) :=
  (Eq.symm (e21070 (K x (L y z w)) (K x (L y (T z u) w)) x (T x (L y (T z u) w)) (Eq.symm (e14604 x y z u w)) (e22096 x (L y (T z u) w))))
theorem e22412 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y (T z u) w)) = (T x (L y z w)) :=
  (Eq.symm (e12439 (T x (L y z w)) (x*(K x (L y z w))) (T x (L y (T z u) w)) (e2349 x (L y z w)) (e22411 x y z u w)))
theorem e22413 [Identities X] (x y z : X) : (T x (b (b x y) z)) = (T x (b y (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e215 x y z))) (e15518 x (b (b x y) z) (b x y))))
theorem e22414 [Identities X] (x y z : X) : (T x (b (y*x) z)) = (T x (b x (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e212 x y z))) (e3035 x (b x (b y z)) y))
theorem e22415 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b (y*x) z)) = (T x (b y z)) :=
  (Eq.symm (e12439 (T x (b y z)) (T x (b x (b y z))) (T x (b (y*x) z)) (Eq.symm (e12459 x (b y z))) (e22414 x y z)))
theorem e22416 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (b (x*y) z)) = (T x (b y z)) :=
  (e12526 (T x (b (x*y) z)) (T x (b (y*x) z)) (T x (b y z)) (e22378 x x y z) (e22415 x y z))
theorem e22417 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (b (b x y) z)) = (T x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j z))) (e3 x y))) (e22416 x (b x y) z)))
theorem e22418 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (b y (x*z))) = (T x (b y z)) :=
  (e12526 (T x (b y (x*z))) (T x (b (b x y) z)) (T x (b y z)) (Eq.symm (e22413 x y z)) (e22417 x y z))
theorem e22419 (x y z : X) : (L (T x y) y (s z y)) = (b z ((s z y)*(x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b z ((s z y)*j))) (e23 y x))) (e3768 z y (T x y))))
theorem e22420 [Identities X] (x y z : X) : (L (T x y) y (b y z)) = (b z ((s z y)*(x*y))) :=
  (Eq.symm (e12526 (b z ((s z y)*(x*y))) (L (T x y) y (s z y)) (L (T x y) y (b y z)) (Eq.symm (e22419 x y z)) (e12552 (T x y) y z)))
theorem e22421 [Identities X] (x y z : X) : (T (b x y) (b y ((s y x)*(z*x)))) = (T (b x y) (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) j)) (e22420 z x y))) (e15518 (b x y) (T z x) x))
theorem e22422 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (T y z)) = u → (T x (T y w)) = u :=
  fun h1 => (e22043 x y u w (Eq.trans (Eq.symm (e21042 x y z)) h1))
theorem e22423 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T (b x y) (b y ((s y x)*(z*x)))) = u → (T (b x y) (T z w)) = u :=
  fun h1 => (e22422 (b x y) z x u w (Eq.trans (Eq.symm (e22421 x y z)) h1))
theorem e22424 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b y ((T z u)*w))) = (T x ((b y x)*(z*w))) :=
  (Eq.symm (e12526 (T x ((b y x)*(z*w))) (T x ((b y x)*((T z u)*w))) (T x (b y ((T z u)*w))) (Eq.symm (e22199 x (b y x) z u w)) (e17733 x y ((T z u)*w))))
theorem e22425 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b y ((T z u)*w))) = (T x (b y (z*w))) :=
  (Eq.symm (e12439 (T x (b y (z*w))) (T x ((b y x)*(z*w))) (T x (b y ((T z u)*w))) (Eq.symm (e17733 x y (z*w))) (e22424 x y z u w)))
theorem e22426 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b y ((s z u)*w))) = (T x (b y ((b u z)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y (j*w)))) (e43 z u))) (e22425 x y (s z u) u w)))
theorem e22427 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (b x y) (T z u)) = (T (b x y) (b y ((b x y)*(z*x)))) :=
  (e22423 x y z (T (b x y) (b y ((b x y)*(z*x)))) u (e22426 (b x y) y y x (z*x)))
theorem e22428 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (b x y) (T z u)) = (T (b x y) (b y (z*x))) :=
  (Eq.symm (e12439 (T (b x y) (b y (z*x))) (T (b x y) (b y ((b x y)*(z*x)))) (T (b x y) (T z u)) (Eq.symm (e22418 (b x y) y (z*x))) (e22427 x y z u)))
theorem e22429 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T (b x y) (b y (z*x))) = (T (b x y) z) :=
  (Eq.symm (e21044 (b x y) z (1:X) (T (b x y) (b y (z*x))) (e22428 x y z (1:X))))
theorem e22430 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((T (b (b x y) z) (b y (u*x)))*(T (b x y) u)) = (T z ((b x y)*(b y (u*x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b (b x y) z) (b y (u*x)))*j)) (e22429 x y u))) (e21175 (b x y) z (b y (u*x))))
theorem e22431 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (L (T y z) u w)) = (T x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e41 y z u w)))) (e21042 x (L y u w) z))
theorem e22432 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y ((b z (1:X))*u))) = (T x (b y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y (b j u)))) (e12437 z))) (e22131 x y (b z (1:X)) u)))
theorem e22433 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b ((b y (1:X))*z) (b y (u*z)))) = (T x (L (T u z) z (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e151 (b y (1:X)) z u))) (e22432 x ((b y (1:X))*z) y (u*z))))
theorem e22434 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b ((b y (1:X))*z) (b y (u*z)))) = (T x (L (T u z) y z)) :=
  (e12526 (T x (b ((b y (1:X))*z) (b y (u*z)))) (T x (L (T u z) z (b y (1:X)))) (T x (L (T u z) y z)) (e22433 x y z u) (e17099 x (T u z) z y))
theorem e22435 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b ((b y (1:X))*z) (b y (u*z)))) = (T x (L u y z)) :=
  (Eq.symm (e12439 (T x (L u y z)) (T x (L (T u z) y z)) (T x (b ((b y (1:X))*z) (b y (u*z)))) (Eq.symm (e22431 x u z y z)) (e22434 x y z u)))
theorem e22436 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b y (z*u))*(b u y))) = (T x (L z y u)) :=
  (e12526 (T x ((b y (z*u))*(b u y))) (T x (b ((b y (1:X))*u) (b y (z*u)))) (T x (L z y u)) (Eq.symm (e22368 x y u (b y (z*u)))) (e22435 x y u z))
theorem e22437 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b y z)*(b z (u*y)))) = (T x (L u z y)) :=
  (e22119 x (b z (u*y)) (b y z) (T x (L u z y)) (e22436 x z u y))
theorem e22438 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((T (b (b x y) z) (b y (u*x)))*(T (b x y) u)) = (T z (L u y x)) :=
  (e12526 ((T (b (b x y) z) (b y (u*x)))*(T (b x y) u)) (T z ((b x y)*(b y (u*x)))) (T z (L u y x)) (e22430 x y z u) (e22437 z x y u))
theorem e22439 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (b (T (T (T x (b u (1:X))) y) z) (v5*u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w (L v5 (T (T (T x (b u (1:X))) y) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b j w) (b (T (T (T x (b u (1:X))) y) z) (v5*u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e21011 u x y z))) (e22438 u (T (T (T x (b u (1:X))) y) z) w v5))
theorem e22440 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (b (T (T x (b u (1:X))) y) (v5*u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w (L v5 (T (T (T x (b u (1:X))) y) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e22377 (b (s (T (T x y) z) u) w) (T (T x (b u (1:X))) y) z (v5*u)))) (e22439 x y z u w v5))
theorem e22441 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (b (T x (b u (1:X))) (v5*u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w (L v5 (T (T (T x (b u (1:X))) y) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e22377 (b (s (T (T x y) z) u) w) (T x (b u (1:X))) y (v5*u)))) (e22440 x y z u w v5))
theorem e22442 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w (L v5 (T (T (T x (b u (1:X))) y) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e22377 (b (s (T (T x y) z) u) w) x (b u (1:X)) (v5*u)))) (e22441 x y z u w v5))
theorem e22443 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T (s (T (T x y) z) u) v5)) = (T w (L v5 (T (T (T x (b u (1:X))) y) z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T j v5))) (e21011 u x y z))) (e22442 x y z u w v5))
theorem e22444 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T (s (T (T x y) z) u) v5)) = (T w (L v5 (T (T x (b u (1:X))) y) u)) :=
  (Eq.symm (e12439 (T w (L v5 (T (T x (b u (1:X))) y) u)) (T w (L v5 (T (T (T x (b u (1:X))) y) z) u)) ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T (s (T (T x y) z) u) v5)) (Eq.symm (e22412 w v5 (T (T x (b u (1:X))) y) z u)) (e22443 x y z u w v5)))
theorem e22445 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T (s (T (T x y) z) u) v5)) = (T w (L v5 (T x (b u (1:X))) u)) :=
  (Eq.symm (e12439 (T w (L v5 (T x (b u (1:X))) u)) (T w (L v5 (T (T x (b u (1:X))) y) u)) ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T (s (T (T x y) z) u) v5)) (Eq.symm (e22412 w v5 (T x (b u (1:X))) y u)) (e22444 x y z u w v5)))
theorem e22446 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T (s (T (T x y) z) u) v5)) = (T w (L v5 x u)) :=
  (Eq.symm (e12439 (T w (L v5 x u)) (T w (L v5 (T x (b u (1:X))) u)) ((T (b (s (T (T x y) z) u) w) (b x (v5*u)))*(T (s (T (T x y) z) u) v5)) (Eq.symm (e22412 w v5 x (b u (1:X)) u)) (e22445 x y z u w v5)))
theorem e22447 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (b x (T (T y z) u)) w) (b y (v5*x)))*(T (b x (T (T y z) u)) v5)) = (T w (L v5 y x)) :=
  (e22410 (T (T y z) u) x w (b y (v5*x)) v5 (T w (L v5 y x)) (e22446 y z u x w v5))
theorem e22448 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (b x (T (T y z) u)) w) (v5*(b y x)))*(T (b x (T (T y z) u)) v5)) = (T w (L v5 y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b x (T (T y z) u)) v5))) (e22409 (b (b x (T (T y z) u)) w) y v5 x))) (e22447 x y z u w v5))
theorem e22449 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (L y z u)) = (T x y) :=
  (Eq.symm (e12526 (T x y) ((T (b (b u (T (T z (1:X)) (1:X))) x) (y*(b z u)))*(T (b u (T (T z (1:X)) (1:X))) y)) (T x (L y z u)) (Eq.symm (e21226 u z (1:X) (1:X) x y)) (e22448 u z (1:X) (1:X) x y)))
theorem e22450 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (a y z u)) = x :=
  (e21010 x u y z x (e22449 x u y z))
theorem e22451 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K (a x y z) u) = (1:X) :=
  (e21007 u (a x y z) (1:X) (e22450 (b u (1:X)) x y z))

/-- Equational goal from mbol_KK_to_aK1.pf, goal 1. -/
theorem e22452 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (K x y) z u) = (1:X) :=
  (e12526 (a (K x y) z u) (K (a u z y) x) (1:X) (e21006 x y z u) (e22451 u z y x))

end AimBound.Cert
