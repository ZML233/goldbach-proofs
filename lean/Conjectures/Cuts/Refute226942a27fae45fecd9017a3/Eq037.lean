import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq036

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:12290. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e20311 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = ((b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*(x*(a (a (z*y) x x) y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*(x*j))) (e19127 (z*y) x y z))) (e20310 x y z)))
theorem e20312 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = ((b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*(x*(a z y (a x x y)))) :=
  (Eq.trans (e20311 x y z) (congrArg (fun j : X => ((b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*(x*j))) (e20295 z y x)))
theorem e20313 [Identities X] [FlexibleAll X] (x y z : X) : ((b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*(L x x (a z y y))) = (L x y z) :=
  (Eq.symm (Eq.trans (e20312 x y z) (congrArg (fun j : X => ((b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*j)) (e19150 x z y))))
theorem e20314 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L x x (a z y y))) = (L x y z) :=
  (e12526 (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L x x (a z y y))) ((b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*(L x x (a z y y))) (L x y z) (Eq.symm (e18203 x (b y (1:X)) (b z (1:X)) x (a z y y))) (e20313 x y z))
theorem e20315 [Identities X] (x y z : X) : (b (x*y) (y*(x*z))) = (L ((K y x)*z) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e3473 x y z))) (e12753 x y (x*z))))
theorem e20316 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) (b (a y x x) u)) = (b u (b (s z (a y x x)) (z*(b (a y x x) u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (a y x x) (b (a y x x) u))) (e18161 y x z))) (e18873 (a y x x) z u))
theorem e20317 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b u (b (s z (a y x x)) (z*(b (a y x x) u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a ((a x x y)*z) (a y x x) j)) (e18161 y x u))) (e20316 x y z u))
theorem e20318 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b u (b ((a x x y)*z) (z*(b (a y x x) u)))) :=
  (Eq.trans (e20317 x y z u) (congrArg (fun j : X => (b u (b j (z*(b (a y x x) u))))) (e20122 z y x)))
theorem e20319 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b u (b ((a x x y)*z) (z*((a x x y)*u)))) :=
  (Eq.trans (e20318 x y z u) (congrArg (fun j : X => (b u (b ((a x x y)*z) (z*j)))) (e18161 y x u)))
theorem e20320 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b u (L ((K z (a x x y))*u) (a x x y) z)) :=
  (Eq.trans (e20319 x y z u) (congrArg (fun j : X => (b u j)) (e20315 (a x x y) z u)))
theorem e20321 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b u (L ((a z x (K y x))*u) (a x x y) z)) :=
  (Eq.trans (e20320 x y z u) (congrArg (fun j : X => (b u (L (j*u) (a x x y) z))) (Eq.symm (e13311 z x y x))))
theorem e20322 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b u (L ((1:X)*u) (a x x y) z)) :=
  (Eq.trans (e20321 x y z u) (congrArg (fun j : X => (b u (L (j*u) (a x x y) z))) (e2737 z x y)))
theorem e20323 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b u (L u (a x x y) z)) :=
  (Eq.trans (e20322 x y z u) (congrArg (fun j : X => (b u (L j (a x x y) z))) (e8 u)))
theorem e20324 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b z ((z*y)*x))) = ((K y x)*(a z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (Eq.symm (e13205 z y x)))) (e12614 x y (a z y x)))
theorem e20325 [Identities X] (x y z : X) : ((s (x*y) z)*(L z x y)) = (s (y*((T x y)*z)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e6363 x y z))) (e3598 (x*y) z x y)))
theorem e20326 [Identities X] [FlexibleAll X] (x y z : X) : (((a x x y)*z)*(a y x x)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y x x))) (e18161 y x z))) (e18109 y x z))
theorem e20327 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((a y y z)*u)) = (T x u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e20326 y z u))) (e18607 x ((a y y z)*u) z y)))
theorem e20328 [Identities X] [FlexibleAll X] (x y z u : X) : (T (((a x x y)*z)*u) z) = (u*((a x x y)*z)) :=
  (Eq.symm (e12581 ((a x x y)*z) u (T (((a x x y)*z)*u) z) (e20327 (((a x x y)*z)*u) x y z)))
theorem e20329 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((a x x y)*z) (T (((a x x y)*u)*z) u)) = (R u (a x x y) z) :=
  (Eq.symm (Eq.trans (e17309 u (a x x y) z) (congrArg (fun j : X => (b ((a x x y)*z) (T (j*z) u))) (Eq.symm (e18732 x y u)))))
theorem e20330 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((a x x y)*z) (z*((a x x y)*u))) = (R u (a x x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x x y)*z) j)) (e20328 x y u z))) (e20329 x y z u))
theorem e20331 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((K x (a y y z))*u) (a y y z) x) = (R u (a y y z) x) :=
  (e12526 (L ((K x (a y y z))*u) (a y y z) x) (b ((a y y z)*x) (x*((a y y z)*u))) (R u (a y y z) x) (Eq.symm (e20315 (a y y z) x u)) (e20330 y z x u))
theorem e20332 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((a x y (K z y))*u) (a y y z) x) = (R u (a y y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (j*u) (a y y z) x)) (Eq.symm (e13311 x y z y)))) (e20331 x y z u))
theorem e20333 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((1:X)*x) (a y y z) u) = (R x (a y y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (j*x) (a y y z) u)) (e2737 u y z))) (e20332 u y z x))
theorem e20334 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (a y y z) u) = (L x (a y y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a y y z) u)) (e8 x))) (e20333 x y z u)))
theorem e20335 [Identities X] [FlexibleAll X] (x y z u : X) : ((s ((a x x y)*z) u)*(L u (a x x y) z)) = (b u ((u*(a x x y))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s ((a x x y)*z) u)*j)) (e20334 u x y z))) (e13260 (a x x y) z u))
theorem e20336 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((T (a y y z) x)*u)) u) = (b u ((u*(a y y z))*x)) :=
  (e12526 (s (x*((T (a y y z) x)*u)) u) ((s ((a y y z)*x) u)*(L u (a y y z) x)) (b u ((u*(a y y z))*x)) (Eq.symm (e20325 (a y y z) x u)) (e20335 y z x u))
theorem e20337 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((a y y z)*u)) u) = (b u ((u*(a y y z))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(j*u)) u)) (e17208 y z x))) (e20336 x y z u))
theorem e20338 [Identities X] [FlexibleAll X] (x y z u : X) : (b (((a x x y)*z)*u) (z*((a x x y)*u))) = (b (z*(a x x y)) (s (z*((a x x y)*u)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*u) (z*((a x x y)*u)))) (Eq.symm (e18732 x y z)))) (e17381 z (a x x y) u))
theorem e20339 [Identities X] [FlexibleAll X] (x y z u : X) : (b (((a x x y)*z)*u) (z*((a x x y)*u))) = (b (z*(a x x y)) (b u ((u*(a x x y))*z))) :=
  (Eq.trans (e20338 x y z u) (congrArg (fun j : X => (b (z*(a x x y)) j)) (e20337 z x y u)))
theorem e20340 [Identities X] [FlexibleAll X] (x y z u : X) : (b (((a x x y)*z)*u) (z*((a x x y)*u))) = ((K (a x x y) z)*(a u (a x x y) z)) :=
  (Eq.symm (e12439 ((K (a x x y) z)*(a u (a x x y) z)) (b (z*(a x x y)) (b u ((u*(a x x y))*z))) (b (((a x x y)*z)*u) (z*((a x x y)*u))) (Eq.symm (e20324 z (a x x y) u)) (e20339 x y z u)))
theorem e20341 [Identities X] [FlexibleAll X] (x y z u : X) : (b (((a x x y)*z)*u) (z*((a x x y)*u))) = ((1:X)*(a u (a x x y) z)) :=
  (Eq.trans (e20340 x y z u) (congrArg (fun j : X => (j*(a u (a x x y) z))) (e17207 x y z)))
theorem e20342 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x y)*z) (((s x y)*y)*(b y z))) = (a (b y x) y (b y z)) :=
  (e12526 (b ((s x y)*z) (((s x y)*y)*(b y z))) (a (s x y) y (b y z)) (a (b y x) y (b y z)) (e4812 (s x y) z y) (e18909 x y (b y z)))
theorem e20343 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x y) x (b x z)) = (b ((s y x)*z) (y*(b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s y x)*z) (j*(b x z)))) (e17 y x))) (e20342 y x z)))
theorem e20344 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) (b (a y x x) u)) = (b ((s z (a y x x))*u) (z*(b (a y x x) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (a y x x) (b (a y x x) u))) (e18161 y x z))) (e20343 (a y x x) z u))
theorem e20345 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b ((s z (a y x x))*u) (z*(b (a y x x) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a ((a x x y)*z) (a y x x) j)) (e18161 y x u))) (e20344 x y z u))
theorem e20346 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b (((a x x y)*z)*u) (z*(b (a y x x) u))) :=
  (Eq.trans (e20345 x y z u) (congrArg (fun j : X => (b (j*u) (z*(b (a y x x) u)))) (e20122 z y x)))
theorem e20347 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (b (((a x x y)*z)*u) (z*((a x x y)*u))) :=
  (Eq.trans (e20346 x y z u) (congrArg (fun j : X => (b (((a x x y)*z)*u) (z*j))) (e18161 y x u)))
theorem e20348 [Identities X] [FlexibleAll X] (x y z u : X) : (a ((a x x y)*z) (a y x x) ((a x x y)*u)) = (a u (a x x y) z) :=
  (Eq.symm (e12611 (a u (a x x y) z) (b (((a x x y)*z)*u) (z*((a x x y)*u))) (a ((a x x y)*z) (a y x x) ((a x x y)*u)) (Eq.symm (e20341 x y z u)) (e20347 x y z u)))
theorem e20349 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (L x (a y y z) u)) = (a x (a y y z) u) :=
  (e12526 (b x (L x (a y y z) u)) (a ((a y y z)*u) (a z y y) ((a y y z)*x)) (a x (a y y z) u) (Eq.symm (e20323 y z u x)) (e20348 y z u x))
theorem e20350 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x (a y y z) u)) = (L x (a y y z) u) :=
  (e12642 x (L x (a y y z) u) (a x (a y y z) u) (e20349 x y z u))
theorem e20351 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (a y y (b z (1:X))) u) = (x*(a x (a z y y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(a x j u))) (e17488 y z))) (e20350 x y (b z (1:X)) u)))
theorem e20352 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x (a y z z) u)) = (L x (a y z z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j u)) (e17488 z y))) (e20351 x z y u)))
theorem e20353 [Identities X] (x y z u : X) : ((a x y z)*x) = u → (x*(a x y z)) = u :=
  fun h1 => (e12580 (a x y z) x u (Eq.trans (congrArg (fun j : X => ((a x y z)*j)) (e17158 x y z)) h1))
theorem e20354 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(a y z x)) (s ((a y z x)*(x*u)) u)) = (a (a y z x) x u) :=
  (Eq.symm (Eq.trans (e17362 (a y z x) x u) (congrArg (fun j : X => (s j (s ((a y z x)*(x*u)) u))) (e17794 y z x))))
theorem e20355 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(a y z x)) (s (x*((a y z x)*u)) u)) = (a (a y z x) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(a y z x)) (s j u))) (e19708 y z x u))) (e20354 x y z u))
theorem e20356 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x y z) z u) = (a z (a x y z) u) :=
  (Eq.symm (e17496 z (a x y z) u (a (a x y z) z u) (e20355 z x y u)))
theorem e20357 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (a y y x) z) u) = ((a (a x y y) x z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e20356 y y x z))) (e20284 y x x z u))
theorem e20358 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (a y y x) z) u) = ((a x (a x y y) z)*u) :=
  (Eq.trans (e20357 x y z u) (congrArg (fun j : X => (j*u)) (e19374 x y y z)))
theorem e20359 [Identities X] [FlexibleAll X] (x y z : X) : ((L x (T y z) z)*(b x (y*z))) = (s (z*((T y z)*x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x (T y z) z)*(b x j))) (e23 z y))) (e17520 x (T y z) z))
theorem e20360 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y z)*(b x (y*z))) = (s (z*((T y z)*x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (y*z)))) (e6362 x y z))) (e20359 x y z))
theorem e20361 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (a x y z) x u) (u*(x*(a x y z)))) = (x*(T u ((a x y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (a x y z) x u) (u*j))) (e8514 x y z))) (e14098 (a x y z) x u))
theorem e20362 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (a x y z) x u) (u*(x*(a x y z)))) = (x*(T u (x*(a x y z)))) :=
  (Eq.trans (e20361 x y z u) (congrArg (fun j : X => (x*(T u j))) (e8514 x y z)))
theorem e20363 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (a x y z) x u) (u*(x*(a x y z)))) = (x*(T u (x*(a x y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (u*(x*(a x y z))))) (e17610 x y z u))) (e20362 x y z u))
theorem e20364 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T y (x*(a x z u)))) = (T (y*x) (a x z u)) :=
  (Eq.symm (e17499 (a x z u) x y (x*(T y (x*(a x z u)))) (e20363 x z u y)))
theorem e20365 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T y (x*(a x z u)))) = (L (y*x) u (K x z)) :=
  (e12439 (x*(T y (x*(a x z u)))) (T (y*x) (a x z u)) (L (y*x) u (K x z)) (e20364 x y z u) (e15531 (y*x) u x z))
theorem e20366 [Identities X] (x y z u : X) : ((a x y z)*(x*(T u (x*(a x y z))))) = ((L u x (a x y z))*((a x y z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*(x*(T u j)))) (e8514 x y z))) (e3085 (a x y z) x u))
theorem e20367 [Identities X] (x y z u : X) : ((a x y z)*(x*(T u (x*(a x y z))))) = ((L u x (a x y z))*(x*(a x y z))) :=
  (Eq.trans (e20366 x y z u) (congrArg (fun j : X => ((L u x (a x y z))*j)) (e8514 x y z)))
theorem e20368 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y (a y z u))*(y*(a y z u))) = ((a y z u)*(L (x*y) u (K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a y z u)*j)) (e20365 y x z u))) (e20367 y z u x)))
theorem e20369 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y (a y z u))*(y*(a y z u))) = ((x*y)*(a y z u)) :=
  (Eq.symm (e12439 ((x*y)*(a y z u)) ((a y z u)*(L (x*y) u (K y z))) ((L x y (a y z u))*(y*(a y z u))) (Eq.symm (e16878 y z u (x*y))) (e20368 x y z u)))
theorem e20370 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y (a y z u))*(b x (y*(a y z u)))) = (b x ((x*y)*(a y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e20369 x y z u))) (e7468 x y (a y z u) (y*(a y z u)))))
theorem e20371 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((a x y z)*((T x (a x y z))*u)) u) = (b u ((u*x)*(a x y z))) :=
  (e12526 (s ((a x y z)*((T x (a x y z))*u)) u) ((L u x (a x y z))*(b u (x*(a x y z)))) (b u ((u*x)*(a x y z))) (Eq.symm (e20360 u x (a x y z))) (e20370 u x y z))
theorem e20372 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((a x y z)*(x*u)) u) = (b u ((u*x)*(a x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((a x y z)*(j*u)) u)) (e17158 x y z))) (e20371 x y z u))
theorem e20373 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L x y (a y z u))) x (y*(a y z u))) = (b (y*(a y z u)) (s ((a y z u)*(y*x)) x)) :=
  (Eq.trans (e17987 x y (a y z u)) (congrArg (fun j : X => (b j (s ((a y z u)*(y*x)) x))) (e8514 y z u)))
theorem e20374 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L x y (a y z u))) x (y*(a y z u))) = (b (y*(a y z u)) (b x ((x*y)*(a y z u)))) :=
  (Eq.trans (e20373 x y z u) (congrArg (fun j : X => (b (y*(a y z u)) j)) (e20372 y z u x)))
theorem e20375 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L x y (a y z u))) x (y*(a y z u))) = (a x y (a y z u)) :=
  (Eq.symm (e12439 (a x y (a y z u)) (b (y*(a y z u)) (b x ((x*y)*(a y z u)))) (L (b x (L x y (a y z u))) x (y*(a y z u))) (e13206 x y (a y z u)) (e20374 x y z u)))
theorem e20376 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (a x y z) x u) x) = (x*(a u x (a x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e20375 u x y z))) (e19741 x u (a x y z))))
theorem e20377 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (a x y z) u) x) = (x*(a u x (a x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e19374 x y z u))) (e20376 x y z u))
theorem e20378 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a y x (a x z (b z (1:X))))) = (b (a x (a z z x) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x j y) x)) (e17036 x z))) (e20377 x z (b z (1:X)) y)))
theorem e20379 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x (a y y x) z) x) = (x*(a z x (a y y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(a z x j))) (e17036 x y))) (e20378 x z y)))
theorem e20380 [Identities X] [FlexibleAll X] (x y z : X) : ((a x (a x y y) z)*x) = (x*(a z x (a y y x))) :=
  (e12526 ((a x (a x y y) z)*x) (b (a x (a y y x) z) x) (x*(a z x (a y y x))) (Eq.symm (e20358 x y z x)) (e20379 x y z))
theorem e20381 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a y x (a z z x))) = (x*(a x (a x z z) y)) :=
  (Eq.symm (e20353 x (a x z z) y (x*(a y x (a z z x))) (e20380 x z y)))
theorem e20382 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a y x (a z z x))) = (L x (a x z z) y) :=
  (Eq.symm (e12439 (L x (a x z z) y) (x*(a x (a x z z) y)) (x*(a y x (a z z x))) (Eq.symm (e20352 x x z y)) (e20381 x y z)))
theorem e20383 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) (x*z)) x x) = (a (b y z) x x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j x x)) (e209 y z x))) (e17750 (b y z) y x))
theorem e20384 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T x y) (b (T x y) (1:X)) z) = u → (a x (b x (1:X)) z) = u :=
  fun h1 => (e17038 z x u (Eq.trans (Eq.symm (e17650 x y z)) h1))
theorem e20385 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (y*x)) = (a x (b x (1:X)) y) :=
  (Eq.symm (e20060 x y (a x (b x (1:X)) (y*x)) (e20058 x x y)))
theorem e20386 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T x y) (T (b x (1:X)) y) z) = u → (a x (b x (1:X)) z) = u :=
  fun h1 => (e20384 x y z u (Eq.trans (congrArg (fun j : X => (a (T x y) j z)) (Eq.symm (e13229 x y))) h1))
theorem e20387 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K y z))*z) = (x*(T z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*z)) (e12487 z y))) (e2445 x z (b y (1:X))))
theorem e20388 [Identities X] [FlexibleAll X] (x y z : X) : ((s x (y*z))*(T z (b y (1:X)))) = ((s x (z*y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e6913 x y z))) (e20387 (s x (y*z)) y z)))
theorem e20389 [Identities X] [FlexibleAll X] (x y z : X) : (s x (L y (T z (b y (1:X))) (b (y*z) x))) = ((s x ((T z (b y (1:X)))*y))*(T z (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L y (T z (b y (1:X))) (b j x)))) (e13243 z y))) (e19258 x y (T z (b y (1:X)))))
theorem e20390 [Identities X] [FlexibleAll X] (x y z : X) : (s x (L y (T z (b y (1:X))) (b (y*z) x))) = ((s x (y*z))*(T z (b y (1:X)))) :=
  (Eq.trans (e20389 x y z) (congrArg (fun j : X => ((s x j)*(T z (b y (1:X))))) (e13243 z y)))
theorem e20391 [Identities X] [FlexibleAll X] (x y z : X) : (b (((s x (y*z))*(T z (b y (1:X))))*y) (x*y)) = (L y (T z (b y (1:X))) (b (y*z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*y) (x*y))) (e20390 x y z))) (e17887 x y (T z (b y (1:X))) (b (y*z) x)))
theorem e20392 [Identities X] [FlexibleAll X] (x y z : X) : (b (((s x (y*z))*y)*z) (x*z)) = (L z (T y (b z (1:X))) (b (z*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*z) (x*z))) (e20388 x z y))) (e20391 x z y))
theorem e20393 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y (b x (1:X))) (b (x*y) z)) = (L x y (b (y*x) z)) :=
  (Eq.symm (e12526 (L x y (b (y*x) z)) (b (((s z (y*x))*y)*x) (z*x)) (L x (T y (b x (1:X))) (b (x*y) z)) (Eq.symm (e19259 z y x)) (e20392 z y x)))
theorem e20394 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (L y (T x (b y (1:X))) (b (y*x) z)))) = (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) j)) (Eq.symm (e20390 z y x)))) (e20385 (T x (b y (1:X))) (s z (y*x))))
theorem e20395 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) (T (b x (1:X)) (b y (1:X))) (s z (L y (T x (b y (1:X))) (b (y*x) z)))) = (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (T x (b y (1:X))) j (s z (L y (T x (b y (1:X))) (b (y*x) z))))) (Eq.symm (e13229 x (b y (1:X)))))) (e20394 x y z))
theorem e20396 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) (T (b x (1:X)) (b y (1:X))) (s z (L y x (b (x*y) z)))) = (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (T x (b y (1:X))) (T (b x (1:X)) (b y (1:X))) (s z j))) (e20393 y x z))) (e20395 x y z))
theorem e20397 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) (T (b x (1:X)) (b y (1:X))) ((s z (x*y))*x)) = (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (T x (b y (1:X))) (T (b x (1:X)) (b y (1:X))) j)) (e19258 z y x))) (e20396 x y z))
theorem e20398 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) = (a x (b x (1:X)) ((s z (x*y))*x)) :=
  (Eq.symm (e20386 x (b y (1:X)) ((s z (x*y))*x) (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) (e20397 x y z)))
theorem e20399 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) = (a x (b x (1:X)) (s z (x*y))) :=
  (Eq.symm (e12439 (a x (b x (1:X)) (s z (x*y))) (a x (b x (1:X)) ((s z (x*y))*x)) (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) (Eq.symm (e20385 x (s z (x*y)))) (e20398 x y z)))
theorem e20400 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) = (a x (b x (1:X)) (b (x*y) z)) :=
  (Eq.symm (e12439 (a x (b x (1:X)) (b (x*y) z)) (a x (b x (1:X)) (s z (x*y))) (a (T x (b y (1:X))) (b (T x (b y (1:X))) (1:X)) (s z (y*x))) (Eq.symm (e18507 x z (x*y))) (e20399 x y z)))
theorem e20401 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (s y (z*x))) = (a x (b x (1:X)) (b (x*z) y)) :=
  (e20384 x (b z (1:X)) (s y (z*x)) (a x (b x (1:X)) (b (x*z) y)) (e20400 x z y))
theorem e20402 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b (y*x) z)) = (a x (b x (1:X)) (b (x*y) z)) :=
  (e12526 (a x (b x (1:X)) (b (y*x) z)) (a x (b x (1:X)) (s z (y*x))) (a x (b x (1:X)) (b (x*y) z)) (Eq.symm (e18507 x z (y*x))) (e20401 x z y))
theorem e20403 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b (x*y) z)) = (a x x (b (b (y*x) z) (1:X))) :=
  (e12526 (a x (b x (1:X)) (b (x*y) z)) (a x (b x (1:X)) (b (y*x) z)) (a x x (b (b (y*x) z) (1:X))) (Eq.symm (e20402 x y z)) (e17154 x (b (y*x) z)))
theorem e20404 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (b (y*x) z) (1:X))) = u → (a x x (b (b (x*y) z) (1:X))) = u :=
  fun h1 => (e17431 x (b (x*y) z) u (Eq.trans (e20403 x y z) h1))
theorem e20405 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (b (x*y) z) (1:X))) = (a (b (y*x) z) x x) :=
  (e20404 x y z (a (b (y*x) z) x x) (e17488 x (b (y*x) z)))
theorem e20406 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) z) y y) = u → (a (b (y*x) z) y y) = u :=
  fun h1 => (e17588 y (b (y*x) z) u (Eq.trans (e20405 y x z) h1))
theorem e20407 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) x y) = (a x (b x (1:X)) y) :=
  (e12526 (a (b x (1:X)) x y) (b (L y x (b x (1:X))) ((1:X)*y)) (a x (b x (1:X)) y) (Eq.symm (e17184 y x)) (e12733 y x))
theorem e20408 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (b (b x (1:X)) y)) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12439 (a x (b x (1:X)) y) (a (b x (1:X)) x y) (a x (b x (1:X)) (b (b x (1:X)) y)) (Eq.symm (e20407 x y)) (e18505 x y)))
theorem e20409 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (L ((b x (1:X))*(b y z)) (b (b x (1:X)) (1:X)) y)) = (a x (b x (1:X)) ((b (b x (1:X)) (1:X))*(b (y*(b (b x (1:X)) (1:X))) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) j)) (e8238 (b x (1:X)) y z))) (e20408 x (L ((b x (1:X))*(b y z)) (b (b x (1:X)) (1:X)) y))))
theorem e20410 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (L ((b x (1:X))*(b y z)) (b (b x (1:X)) (1:X)) y)) = (a x (b x (1:X)) (x*(b (y*(b (b x (1:X)) (1:X))) z))) :=
  (Eq.trans (e20409 x y z) (congrArg (fun j : X => (a x (b x (1:X)) (j*(b (y*(b (b x (1:X)) (1:X))) z)))) (e12437 x)))
theorem e20411 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (L ((b x (1:X))*(b y z)) (b (b x (1:X)) (1:X)) y)) = (a x (b x (1:X)) (x*(b (y*x) z))) :=
  (Eq.trans (e20410 x y z) (congrArg (fun j : X => (a x (b x (1:X)) (x*(b (y*j) z)))) (e12437 x)))
theorem e20412 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (L ((b x (1:X))*(b y z)) (b (b x (1:X)) (1:X)) y)) = (a x (b x (1:X)) (b (y*x) z)) :=
  (Eq.symm (e12439 (a x (b x (1:X)) (b (y*x) z)) (a x (b x (1:X)) (x*(b (y*x) z))) (a x (b x (1:X)) (L ((b x (1:X))*(b y z)) (b (b x (1:X)) (1:X)) y)) (Eq.symm (e17601 x (b (y*x) z))) (e20411 x y z)))
theorem e20413 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (L ((b x (1:X))*(b y z)) x y)) = (a x (b x (1:X)) (b (y*x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) (L ((b x (1:X))*(b y z)) j y))) (e12437 x))) (e20412 x y z))
theorem e20414 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) ((b x (1:X))*y)) = (a x (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) j)) (e9 (b x (1:X)) y))) (e20408 x ((b x (1:X))*y))))
theorem e20415 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (L ((b x (1:X))*y) z u)) = (L (a x (b x (1:X)) y) z u) :=
  (Eq.trans (e17425 x ((b x (1:X))*y) z u) (congrArg (fun j : X => (L j z u)) (e20414 x y)))
theorem e20416 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (L ((b x (1:X))*y) z u)) = (a x (b x (1:X)) (L y z u)) :=
  (Eq.symm (e12439 (a x (b x (1:X)) (L y z u)) (L (a x (b x (1:X)) y) z u) (a x (b x (1:X)) (L ((b x (1:X))*y) z u)) (e17425 x y z u) (e20415 x y z u)))
theorem e20417 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (L (b y z) x y)) = (a x (b x (1:X)) (b (y*x) z)) :=
  (Eq.symm (e12526 (a x (b x (1:X)) (b (y*x) z)) (a x (b x (1:X)) (L ((b x (1:X))*(b y z)) x y)) (a x (b x (1:X)) (L (b y z) x y)) (Eq.symm (e20413 x y z)) (e20416 x (b y z) x y)))
theorem e20418 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (L (b y z) x y) (1:X))) = (a x (b x (1:X)) (b (y*x) z)) :=
  (Eq.symm (e12526 (a x (b x (1:X)) (b (y*x) z)) (a x (b x (1:X)) (L (b y z) x y)) (a x x (b (L (b y z) x y) (1:X))) (Eq.symm (e20417 x y z)) (e17154 x (L (b y z) x y))))
theorem e20419 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (L (b y z) x y) (1:X))) = u → (a x x (b (b (y*x) z) (1:X))) = u :=
  fun h1 => (e17431 x (b (y*x) z) u (Eq.trans (Eq.symm (e20418 x y z)) h1))
theorem e20420 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L (b (b y z) (1:X)) x y)) = (a x x (b (b (y*x) z) (1:X))) :=
  (Eq.symm (e20419 x y z (a x x (L (b (b y z) (1:X)) x y)) (Eq.symm (e17463 x (b y z) x y))))
theorem e20421 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L (b (b y z) (1:X)) x y)) = (a (b (y*x) z) x x) :=
  (e12526 (a x x (L (b (b y z) (1:X)) x y)) (a x x (b (b (y*x) z) (1:X))) (a (b (y*x) z) x x) (e20420 x y z) (e17488 x (b (y*x) z)))
theorem e20422 [Identities X] [FlexibleAll X] (x y z : X) : (a (L (b x y) z x) z z) = (a (b (x*z) y) z z) :=
  (e12526 (a (L (b x y) z x) z z) (a z z (L (b (b x y) (1:X)) z x)) (a (b (x*z) y) z z) (Eq.symm (e17717 z (b x y) z x)) (e20421 z x y))
theorem e20423 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) z) y y) = (a (b x z) y y) :=
  (e12526 (a (b (x*y) z) y y) (a (L (b x z) y x) y y) (a (b x z) y y) (Eq.symm (e20422 x z y)) (e17767 (b x z) y x))
theorem e20424 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) z) x x) = (a (b y z) x x) :=
  (e20406 y x z (a (b y z) x x) (e20423 y x z))
theorem e20425 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (y*z)) y y) = (a (b x z) y y) :=
  (Eq.symm (e12526 (a (b x z) y y) (a (b (y*x) (y*z)) y y) (a (b x (y*z)) y y) (Eq.symm (e20383 y x z)) (e20424 y x (y*z))))
theorem e20426 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) x x) = (a y x x) :=
  (e12526 (a (b x y) x x) (a (s y x) x x) (a y x x) (Eq.symm (e18909 y x x)) (e17909 y x x))
theorem e20427 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (1:X)) y) = (b z (1:X)) → (T x y) = z :=
  fun h1 => (e12494 (T x y) (1:X) z (Eq.trans (Eq.symm (e13229 x y)) h1))
theorem e20428 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b x ((s x (T y z))*(L (T y z) u w))) = v5 → (T (b x ((s x y)*(L y u w))) z) = v5 :=
  fun h1 => (e12442 x (T (b x ((s x y)*(L y u w))) z) v5 (Eq.trans (congrArg (fun j : X => (b x j)) (Eq.symm (e18951 x y z u w))) h1))
theorem e20429 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x ((s x y)*(L y x z))) u) = (b (a z x (T y u)) (1:X)) :=
  (e20428 x y u x z (b (a z x (T y u)) (1:X)) (e19925 x (T y u) z))
theorem e20430 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (a x y z) (1:X)) u) = (b (a x y (T z u)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e19925 y z x))) (e20429 y z x u))
theorem e20431 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (T z u)) = (T (a x y z) u) :=
  (Eq.symm (e20427 (a x y z) u (a x y (T z u)) (e20430 x y z u)))
theorem e20432 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T x y) z u) = (a x z (T u y)) :=
  (e12439 (a (T x y) z u) (T (a x z u) y) (a x z (T u y)) (e19689 x y z u) (e20431 x z u y))
theorem e20433 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b (s (y*(z*u)) u) (y*z)) w)) = (T x ((L (b u (L u z y)) u (z*y))*w)) :=
  (Eq.trans (e18640 x (s (y*(z*u)) u) (y*z) w) (congrArg (fun j : X => (T x (j*w))) (Eq.symm (e17987 u z y))))
theorem e20434 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((L (b y (L y z u)) y (z*u))*w)) = (T x (b (a u z y) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j w))) (Eq.symm (e17530 u z y)))) (e20433 x u z y w)))
theorem e20435 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b (L y z u) y) w)) = (T x ((b y (L y z u))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*w))) (e17008 y z u))) (e14155 x (b (L y z u) y) w)))
theorem e20436 [Identities X] (x y z : X) : (K x (L x y z)) = (1:X) :=
  (e0 x (L x y z) (e3576 x y z))
theorem e20437 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x (b (b (L y z u) (1:X)) (b y w))) (b (L y z u) (1:X)) (K y w)) = (T x (b (b (L y z u) y) w)) :=
  (Eq.trans (e18287 x (b (L y z u) (1:X)) y w) (congrArg (fun j : X => (T x (b j w))) (e3420 y z u)))
theorem e20438 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x ((L y z u)*(b y w))) (b (L y z u) (1:X)) (K y w)) = (T x (b (b (L y z u) y) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (L y z u) (1:X)) (K y w))) (e14050 x (L y z u) (b y w)))) (e20437 x y z u w))
theorem e20439 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x ((L y z u)*(b y w))) w (K y (L y z u))) = (T x (b (b (L y z u) y) w)) :=
  (e18622 (T x ((L y z u)*(b y w))) (L y z u) y w (T x (b (b (L y z u) y) w)) (e20438 x y z u w))
theorem e20440 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x ((L y z u)*(b y w))) w (1:X)) = (T x (b (b (L y z u) y) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x ((L y z u)*(b y w))) w j)) (e20436 y z u))) (e20439 x y z u w))
theorem e20441 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b (L y z u) y) w)) = (T x ((L y z u)*(b y w))) :=
  (Eq.symm (e12849 (T x ((L y z u)*(b y w))) w (T x (b (b (L y z u) y) w)) (e20440 x y z u w)))
theorem e20442 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((b y (L y z u))*w)) = (T x ((L y z u)*(b y w))) :=
  (e12526 (T x ((b y (L y z u))*w)) (T x (b (b (L y z u) y) w)) (T x ((L y z u)*(b y w))) (Eq.symm (e20435 x y z u w)) (e20441 x y z u w))
theorem e20443 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x ((s x y)*(L y z u))) (x*y) w) = (b (w*(x*y)) (w*(x*(L y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (x*y) w)) (e16961 x y z u))) (e209 (x*y) (x*(L y z u)) w))
theorem e20444 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((b ((b (y*z) (1:X))*(y*z)) ((b (y*z) (1:X))*(y*(L z u w))))*v5)) = (T x ((b y ((s y z)*(L z u w)))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*v5))) (e20443 y z u w (b (y*z) (1:X))))) (e18609 x (b y ((s y z)*(L z u w))) (y*z) v5))
theorem e20445 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((b (1:X) ((b (y*z) (1:X))*(y*(L z u w))))*v5)) = (T x ((b y ((s y z)*(L z u w)))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((b j ((b (y*z) (1:X))*(y*(L z u w))))*v5))) (e12436 (y*z)))) (e20444 x y z u w v5))
theorem e20446 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((b (1:X) (L (b y (L y z u)) w (b w (1:X))))*v5)) = (T x ((b w ((s w y)*(L y z u)))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((b (1:X) j)*v5))) (e19902 w y z u))) (e20445 x w y z u v5))
theorem e20447 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((L (b y (L y z u)) w (b w (1:X)))*v5)) = (T x ((b w ((s w y)*(L y z u)))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*v5))) (e10 (L (b y (L y z u)) w (b w (1:X)))))) (e20446 x y z u w v5))
theorem e20448 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((b y ((s y z)*(L z u w)))*v5)) = (T x ((b z (L z u w))*v5)) :=
  (Eq.symm (e12526 (T x ((b z (L z u w))*v5)) (T x ((L (b z (L z u w)) y (b y (1:X)))*v5)) (T x ((b y ((s y z)*(L z u w)))*v5)) (Eq.symm (e18609 x (b z (L z u w)) y v5)) (e20447 x z u w y v5)))
theorem e20449 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((b y ((s y z)*(L z u w)))*v5)) = (T x ((L z u w)*(b z v5))) :=
  (Eq.symm (e12439 (T x ((L z u w)*(b z v5))) (T x ((b z (L z u w))*v5)) (T x ((b y ((s y z)*(L z u w)))*v5)) (Eq.symm (e20442 x z u w v5)) (e20448 x y z u w v5)))
theorem e20450 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x ((L (b y (L y z u)) y w)*v5)) = (T x ((L y z u)*(b y v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*v5))) (Eq.symm (e16962 y z u w)))) (e20449 x w y z u v5))
theorem e20451 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((L y z u)*(b y w))) = (T x (b (a u z y) w)) :=
  (Eq.symm (e12526 (T x (b (a u z y) w)) (T x ((L (b y (L y z u)) y (z*u))*w)) (T x ((L y z u)*(b y w))) (Eq.symm (e20434 x y z u w)) (e20450 x y z u (z*u) w)))
theorem e20452 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (y*z) (z*(L (T y z) u w)))) = (T x (b (T y z) (L (T y z) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e493 y z (L (T y z) u w)))) (e17101 x (T y z) u w z))
theorem e20453 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (T y z) (L (T y z) u w))) = (T x (b (y*z) ((L y u w)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (y*z) j))) (e77 z y u w))) (e20452 x y z u w)))
theorem e20454 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (y*z) ((L y u w)*z))) = (T x (a (T y z) u w)) :=
  (Eq.symm (e12526 (T x (a (T y z) u w)) (T x (b (T y z) (L (T y z) u w))) (T x (b (y*z) ((L y u w)*z))) (Eq.symm (e17103 x (T y z) u w)) (e20453 x y z u w)))
theorem e20455 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (y*z) ((L y u w)*z))) = (T x (a y u w)) :=
  (Eq.symm (e12439 (T x (a y u w)) (T x (a (T y z) u w)) (T x (b (y*z) ((L y u w)*z))) (Eq.symm (e19698 x y z u w)) (e20454 x y z u w)))
theorem e20456 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (y*z) ((L y u w)*z))) = (L x (K y w) u) :=
  (e12439 (T x (b (y*z) ((L y u w)*z))) (T x (a y u w)) (L x (K y w) u) (e20455 x y z u w) (e16822 x y w u))
theorem e20457 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b y ((L z u w)*(b z y)))) = (L x (K z w) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j ((L z u w)*(b z y))))) (e3 z y))) (e20456 x z (b z y) u w))
theorem e20458 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b y ((L z u w)*(b z y)))) = (L x w (K z u)) :=
  (Eq.symm (e12439 (L x w (K z u)) (L x (K z w) u) (T x (b y ((L z u w)*(b z y)))) (Eq.symm (e16823 x z w u)) (e20457 x y z u w)))
theorem e20459 [Identities X] (x y z u w : X) : (L (T (b (L x y z) u) w) (L x y z) (z*y)) = (T (b (z*(y*x)) ((z*y)*u)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b j ((z*y)*u)) w)) (e37 z y x))) (e18913 (z*y) (L x y z) u w)))
theorem e20460 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T x y) z u) (T x (b x y))) = (T (b (L x z u) x) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j z u) (T x (b x y)))) (e12459 x y))) (e19562 x (b x y) z u))
theorem e20461 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (L x y z) x) (b x u)) = (b (L (T x u) y z) (T x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (T x u) y z) j)) (e12459 x u))) (e20460 x u y z)))
theorem e20462 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (L x y z) x) (b x u)) = (T (b (L x y z) x) u) :=
  (Eq.symm (e12439 (T (b (L x y z) x) u) (b (L (T x u) y z) (T x u)) (T (b (L x y z) x) (b x u)) (Eq.symm (e19562 x u y z)) (e20461 x y z u)))
theorem e20463 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (b (L x y z) x) u) (L x y z) (z*y)) = (T (b (z*(y*x)) ((z*y)*x)) (b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L x y z) (z*y))) (e20462 x y z u))) (e20459 x y z x (b x u)))
theorem e20464 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (x*(y*z)) ((x*y)*z)) (b z u)) = (T (b (x*(y*z)) ((x*y)*z)) u) :=
  (Eq.symm (e12526 (T (b (x*(y*z)) ((x*y)*z)) u) (L (T (b (L z y x) z) u) (L z y x) (x*y)) (T (b (x*(y*z)) ((x*y)*z)) (b z u)) (Eq.symm (e20459 z y x z u)) (e20463 z y x u)))
theorem e20465 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (x*(y*z)) ((x*y)*z)) (b z u)) = (T (a x y z) u) :=
  (Eq.trans (e20464 x y z u) (congrArg (fun j : X => (T j u)) (Eq.symm (e267 x y z))))
theorem e20466 [Identities X] [FlexibleAll X] (x y z u : X) : (T (a x y z) (b z u)) = (T (a x y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b z u))) (Eq.symm (e267 x y z)))) (e20465 x y z u))
theorem e20467 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T x (b y z)) u y) = (T (a x u y) z) :=
  (Eq.symm (e12439 (T (a x u y) z) (T (a x u y) (b y z)) (a (T x (b y z)) u y) (Eq.symm (e20466 x u y z)) (e19689 x (b y z) u y)))
theorem e20468 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T x (b y z)) u y) = (a (T x z) u y) :=
  (Eq.symm (e12439 (a (T x z) u y) (T (a x u y) z) (a (T x (b y z)) u y) (e19689 x z u y) (e20467 x y z u)))
theorem e20469 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (T x ((L y z u)*(b y w))) v5 w) = (a (L x u (K y z)) v5 w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j v5 w)) (e20458 x w y z u))) (e20468 x w ((L y z u)*(b y w)) v5)))
theorem e20470 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (T x (b (a y z u) w)) v5 w) = (a (L x y (K u z)) v5 w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j v5 w)) (e20451 x u z y w))) (e20469 x u z y w v5))
theorem e20471 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (T z (b (a u w v5) z))) = (a (L x u (K v5 w)) y z) :=
  (e12526 (a x y (T z (b (a u w v5) z))) (a (T x (b (a u w v5) z)) y z) (a (L x u (K v5 w)) y z) (Eq.symm (e20432 x (b (a u w v5) z) y z)) (e20470 x u w v5 z y))
theorem e20472 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L x y (K z u)) w v5) = (a x w (L v5 y (K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x w j)) (e18194 v5 y u z))) (e20471 x w v5 y u z)))
theorem e20473 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (L z u (K w x))) = (a x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e3461 x u w))) (e20472 x u w x y z)))
theorem e20474 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (T y z)) = (a x y y) :=
  (Eq.symm (e12439 (a x y y) (T (a x y y) z) (a x y (T y z)) (Eq.symm (e17797 x y z)) (e20431 x y y z)))
theorem e20475 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (L y z (K u w))) = (a x y y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e13160 y z u w)))) (e20474 x y (a w z u)))
theorem e20476 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (b y (1:X))) (L y z u)) = (L x z (K u y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z (K u y))) (e13862 x y))) (e13960 (T x (b y (1:X))) y z u)))
theorem e20477 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (a (T x (b y (1:X))) z u) (L y w v5)) = (L (a x z u) w (K v5 y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (L y w v5))) (Eq.symm (e19689 x (b y (1:X)) z u)))) (e20476 (a x z u) y w v5))
theorem e20478 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (T (T x (b y (1:X))) (L y z u)) w v5) = (L (a x w v5) z (K u y)) :=
  (e12526 (a (T (T x (b y (1:X))) (L y z u)) w v5) (T (a (T x (b y (1:X))) w v5) (L y z u)) (L (a x w v5) z (K u y)) (e19689 (T x (b y (1:X))) (L y z u) w v5) (e20477 x y w v5 z u))
theorem e20479 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L x y (K z u)) w v5) = (L (a x w v5) y (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w v5)) (e20476 x u y z))) (e20478 x u y z w v5))
theorem e20480 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (L z u (K w v5))) = (L (a x y z) u (K w v5)) :=
  (Eq.symm (e12526 (L (a x y z) u (K w v5)) (a (L x u (K w v5)) y z) (a x y (L z u (K w v5))) (Eq.symm (e20479 x u w v5 y z)) (e20472 x u w v5 y z)))
theorem e20481 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a (a x y (L z u (K w v5))) v6 v7) = (a (a x y z) v6 (L v7 u (K w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j v6 v7)) (Eq.symm (e20480 x y z u w v5)))) (e20472 (a x y z) u w v5 v6 v7))
theorem e20482 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b x (b (T y (b z (1:X))) x)) (L z u w)) = (b x (b (L y u (K w z)) x)) :=
  (Eq.trans (e13055 x (T y (b z (1:X))) (L z u w)) (congrArg (fun j : X => (b x (b j x))) (e20476 y z u w)))
theorem e20483 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (T (b x (b y x)) (b z (1:X))) (L z u w)) = (b x (b (L y u (K w z)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (L z u w))) (Eq.symm (e13055 x y (b z (1:X)))))) (e20482 x y z u w))
theorem e20484 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (b y x)) z (K u w)) = (b x (b (L y z (K u w)) x)) :=
  (e12526 (L (b x (b y x)) z (K u w)) (T (T (b x (b y x)) (b w (1:X))) (L w z u)) (b x (b (L y z (K u w)) x)) (Eq.symm (e20476 (b x (b y x)) w z u)) (e20483 x y w z u))
theorem e20485 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (x*(R (b x (1:X)) y z)) u (K w v5)) = (a (b (y*z) (b (L x w (K v5 u)) (y*z))) y z) :=
  (Eq.symm (e12526 (a (b (y*z) (b (L x w (K v5 u)) (y*z))) y z) (L (x*(R (b x (1:X)) y z)) w (K v5 u)) (L (x*(R (b x (1:X)) y z)) u (K w v5)) (Eq.symm (e20177 x y z w (K v5 u))) (e15516 (x*(R (b x (1:X)) y z)) w v5 u)))
theorem e20486 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (x*(R (b x (1:X)) y z)) u (K w v5)) = (a (L (b (y*z) (b x (y*z))) w (K v5 u)) y z) :=
  (Eq.trans (e20485 x y z u w v5) (congrArg (fun j : X => (a j y z)) (Eq.symm (e20484 (y*z) x w v5 u))))
theorem e20487 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (x*(R (b x (1:X)) y z)) u (K w v5)) = (a (b (y*z) (b x (y*z))) y (L z w (K v5 u))) :=
  (e12526 (L (x*(R (b x (1:X)) y z)) u (K w v5)) (a (L (b (y*z) (b x (y*z))) w (K v5 u)) y z) (a (b (y*z) (b x (y*z))) y (L z w (K v5 u))) (e20486 x y z u w v5) (e20472 (b (y*z) (b x (y*z))) w v5 u y z))
theorem e20488 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a (a (b (x*y) (b z (x*y))) x (L y u (K w v5))) v6 v7) = (a (z*(R (b z (1:X)) x y)) v6 (L v7 v5 (K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j v6 v7)) (e20487 z x y v5 u w))) (e20472 (z*(R (b z (1:X)) x y)) v5 u w v6 v7))
theorem e20489 [Identities X] [FlexibleAll X] (x y z u w v5 v6 v7 : X) : (a (a (b (x*y) (b z (x*y))) x y) u (L w v5 (K v6 v7))) = (a (z*(R (b z (1:X)) x y)) u (L w v7 (K v5 v6))) :=
  (e12526 (a (a (b (x*y) (b z (x*y))) x y) u (L w v5 (K v6 v7))) (a (a (b (x*y) (b z (x*y))) x (L y v5 (K v6 v7))) u w) (a (z*(R (b z (1:X)) x y)) u (L w v7 (K v5 v6))) (Eq.symm (e20481 (b (x*y) (b z (x*y))) x y v5 v6 v7 u w)) (e20488 x y z v5 v6 v7 u w))
theorem e20490 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a (a (b (x*y) (b z (x*y))) x y) u u) = (a (z*(R (b z (1:X)) x y)) u (L u w (K v5 v6))) :=
  (e12526 (a (a (b (x*y) (b z (x*y))) x y) u u) (a (a (b (x*y) (b z (x*y))) x y) u (L u v5 (K v6 w))) (a (z*(R (b z (1:X)) x y)) u (L u w (K v5 v6))) (Eq.symm (e20475 (a (b (x*y) (b z (x*y))) x y) u v5 v6 w)) (e20489 x y z u u v5 v6 w))
theorem e20491 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a (b (x*y) (b z (x*y))) x y) u u) = (a (z*(R (b z (1:X)) x y)) u u) :=
  (Eq.symm (e12439 (a (z*(R (b z (1:X)) x y)) u u) (a (z*(R (b z (1:X)) x y)) u (L u (1:X) (K (1:X) (z*(R (b z (1:X)) x y))))) (a (a (b (x*y) (b z (x*y))) x y) u u) (Eq.symm (e20473 (z*(R (b z (1:X)) x y)) u u (1:X) (1:X))) (e20490 x y z u (1:X) (1:X) (z*(R (b z (1:X)) x y)))))
theorem e20492 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (x*y) ((a z z u)*(x*(y*(a u z z))))) (1:X)) = (a (b (a u z z) (1:X)) (b y (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (x*y) j) (1:X))) (e20122 (x*(y*(a u z z))) u z))) (e17390 x y (a u z z)))
theorem e20493 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (a x y y) (1:X)) (b z (1:X)) (b u (1:X))) = (b (a (a x y y) z u) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e20200 u z y x))) (e20492 u z y x)))
theorem e20494 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x x y) (b z (1:X)) (b u (1:X))) = (b (a (a y x x) z u) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (b z (1:X)) (b u (1:X)))) (e17490 y x))) (e20493 y x z u))
theorem e20495 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (a x y y) (b z (1:X)) u) (1:X)) = (a (a y y x) z (b u (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (a y y x) j (b u (1:X)))) (e12437 z))) (e20494 y x (b z (1:X)) u)))
theorem e20496 [Identities X] [FlexibleAll X] (x y z u : X) : ((a (a x x y) (b z (1:X)) u)*(1:X)) = (a (a x x y) z (b u (1:X))) :=
  (Eq.symm (e12526 (a (a x x y) z (b u (1:X))) (b (a (a y x x) (b z (1:X)) u) (1:X)) ((a (a x x y) (b z (1:X)) u)*(1:X)) (Eq.symm (e20495 y x z u)) (e20285 y x (b z (1:X)) u (1:X))))
theorem e20497 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x x y) (b z (1:X)) u) = (a (a x x y) z (b u (1:X))) :=
  (e111 (a (a x x y) (b z (1:X)) u) (a (a x x y) z (b u (1:X))) (e20496 x y z u))
theorem e20498 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (b y (L y (b z (1:X)) (b u (1:X))))) = w → (a (y*(R (b y (1:X)) z u)) x x) = w :=
  fun h1 => (e17588 x (y*(R (b y (1:X)) z u)) w (Eq.trans (congrArg (fun j : X => (a x x j)) (e17445 y z u)) h1))
theorem e20499 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (L x y z)) u u) = (b (a (a u u x) y z) (1:X)) :=
  (Eq.symm (e12439 (b (a (a u u x) y z) (1:X)) (a (a x u u) y z) (a (b x (L x y z)) u u) (e20191 u x y z) (e20119 x y z u)))
theorem e20500 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b y (L y z u))) = (a (a x x y) z u) :=
  (e18572 (b y (L y z u)) x (a (a x x y) z u) (e20499 y z u x))
theorem e20501 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x x y) (b z (1:X)) (b u (1:X))) = (a (y*(R (b y (1:X)) z u)) x x) :=
  (Eq.symm (e20498 x y z u (a (a x x y) (b z (1:X)) (b u (1:X))) (e20500 x y (b z (1:X)) (b u (1:X)))))
theorem e20502 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x x y) z (b (b u (1:X)) (1:X))) = (a (y*(R (b y (1:X)) z u)) x x) :=
  (e12526 (a (a x x y) z (b (b u (1:X)) (1:X))) (a (a x x y) (b z (1:X)) (b u (1:X))) (a (y*(R (b y (1:X)) z u)) x x) (Eq.symm (e20497 x y z (b u (1:X)))) (e20501 x y z u))
theorem e20503 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*(R (b x (1:X)) y z)) u u) = (a (a u u x) y z) :=
  (Eq.symm (e12526 (a (a u u x) y z) (a (a u u x) y (b (b z (1:X)) (1:X))) (a (x*(R (b x (1:X)) y z)) u u) (Eq.symm (e17685 (a u u x) y z)) (e20502 u x y z)))
theorem e20504 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a (b (x*y) (b z (x*y))) x y) u u) = (a (a u u z) x y) :=
  (e12526 (a (a (b (x*y) (b z (x*y))) x y) u u) (a (z*(R (b z (1:X)) x y)) u u) (a (a u u z) x y) (e20491 x y z u) (e20503 z x y u))
theorem e20505 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a (a (b (x*x) (b y (x*x))) x x) z z)) = (L x x (b (a z z y) x)) :=
  (Eq.symm (Eq.trans (e17793 x (a z z y)) (congrArg (fun j : X => (x*j)) (Eq.symm (e20504 x x y z)))))
theorem e20506 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a (a (b x (b y (x*x))) x x) z z)) = (L x x (b (a z z y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(a j z z))) (e20423 x x (b y (x*x))))) (e20505 x y z))
theorem e20507 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a (a (b y (x*x)) x x) z z)) = (L x x (b (a z z y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(a j z z))) (e20426 x (b y (x*x))))) (e20506 x y z))
theorem e20508 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a (a (b y x) x x) z z)) = (L x x (b (a z z y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(a j z z))) (e20425 y x x))) (e20507 x y z))
theorem e20509 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (b (a y y z) x)) = (x*(a (a x x z) y y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(a j y y))) (e17579 z x))) (e20508 x z y)))
theorem e20510 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (b (a y y z) x)) = (x*(a z x (a y y x))) :=
  (Eq.trans (e20509 x y z) (congrArg (fun j : X => (x*j)) (e20294 x z y)))
theorem e20511 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (b (a y y z) x)) = (L x (a x y y) z) :=
  (Eq.symm (e12439 (L x (a x y y) z) (x*(a z x (a y y x))) (L x x (b (a y y z) x)) (Eq.symm (e20382 x z y)) (e20510 x y z)))
theorem e20512 [Identities X] [FlexibleAll X] (x y z : X) : (L x x ((a y z z)*x)) = (L x (a x z z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x x j)) (e18281 z y x))) (e20511 x z y))
theorem e20513 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a x y y) z) = (L x x (a z y y)) :=
  (Eq.symm (e20030 x (a z y y) (L x (a x y y) z) (e20512 x z y)))
theorem e20514 [Identities X] (x y z : X) : (L x y (s z x)) = (L x y (b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e43 z x))) (e15526 x y (s z x))))
theorem e20515 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x y y)*(K z u))*w) = ((a x y y)*((K z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*(j*w))) (e19838 z u w x y))) (e16735 (a x y y) z u w)))
theorem e20516 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y y)*((K z u)*w)) = (((a x y y)*(K z u))*v5) → w = v5 :=
  fun h1 => (e24 ((a x y y)*(K z u)) w v5 (Eq.trans (e20515 x y z u w) h1))
theorem e20517 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (a y z z) (K u w)) = x :=
  (e20516 y z u w (L x (a y z z) (K u w)) x (e19579 (a y z z) u w x))
theorem e20518 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x (a y z z) (T u w)) = v5 → (L x (a y z z) u) = v5 :=
  fun h1 => (e16794 x (a y z z) u w v5 (Eq.trans h1 (Eq.symm (e20517 v5 y z u w))))
theorem e20519 [Identities X] [FlexibleAll X] (x y z : X) : (L (T x (a x y y)) (a x y y) z) = (b (z*(a x y y)) (z*(L x y y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (z*(a x y y)) (z*j))) (e19272 x y))) (e151 z (a x y y) x)))
theorem e20520 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a y z z)) (x*(L y z z))) = (L y (a y z z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a y z z) x)) (e17158 y z z))) (e20519 y z x)))
theorem e20521 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (a y z z) (T u w)) = (L x (a y z z) u) :=
  (e16788 x (a y z z) u w (L x (a y z z) u) (e20517 (L x (a y z z) u) y z u w))
theorem e20522 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (a x y y) (T z u)) = (b ((z*x)*(a x y y)) ((z*(x*(a x y y)))*x)) :=
  (e12439 (L x (a x y y) (T z u)) (L x (a x y y) z) (b ((z*x)*(a x y y)) ((z*(x*(a x y y)))*x)) (e20521 x x y z u) (e20169 z x y y))
theorem e20523 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (a x y y) (T z u)) = (b ((z*x)*(a x y y)) ((z*(L x y y))*x)) :=
  (Eq.trans (e20522 x y z u) (congrArg (fun j : X => (b ((z*x)*(a x y y)) ((z*j)*x))) (e19272 x y)))
theorem e20524 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (a x y y) (T z u)) = (b ((z*x)*(a x y y)) ((z*x)*(L x y y))) :=
  (Eq.trans (e20523 x y z u) (congrArg (fun j : X => (b ((z*x)*(a x y y)) j)) (e172 z x y y)))
theorem e20525 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (a x y y) (T z u)) = (L x (a x y y) (z*x)) :=
  (Eq.symm (e12439 (L x (a x y y) (z*x)) (b ((z*x)*(a x y y)) ((z*x)*(L x y y))) (L x (a x y y) (T z u)) (Eq.symm (e20520 (z*x) x y)) (e20524 x y z u)))
theorem e20526 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a x y y) (z*x)) = (L x (a x y y) z) :=
  (Eq.symm (e20518 x x y z (1:X) (L x (a x y y) (z*x)) (e20525 x y z (1:X))))
theorem e20527 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a x y y) (s z x)) = (L x (a x y y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (a x y y) j)) (e17 z x))) (e20526 x y (s z x))))
theorem e20528 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a x y y) (b x z)) = (L x (a x y y) z) :=
  (e12526 (L x (a x y y) (b x z)) (L x (a x y y) (s z x)) (L x (a x y y) z) (Eq.symm (e20514 x (a x y y) z)) (e20527 x y z))
theorem e20529 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (a (b x y) z z)) = (L x (a x z z) y) :=
  (Eq.symm (e12526 (L x (a x z z) y) (L x (a x z z) (b x y)) (L x x (a (b x y) z z)) (Eq.symm (e20528 x z y)) (e20513 x z (b x y))))
theorem e20530 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (a (b x y) z z)) = (L x x (a y z z)) :=
  (Eq.symm (e12439 (L x x (a y z z)) (L x (a x z z) y) (L x x (a (b x y) z z)) (Eq.symm (e20513 x z y)) (e20529 x y z)))
theorem e20531 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) y (b (s z x) (1:X))) = (a (b x (1:X)) y (b (b x z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) y j)) (e19171 x z))) (e13287 (b x (1:X)) y (b (b x z) (1:X))))
theorem e20532 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (b (a x y z) (1:X)) (b (b x ((x*y)*z)) (1:X))) = (b (b (b x ((x*y)*z)) (y*z)) (1:X)) :=
  (Eq.trans (e17220 (a x y z) (b x ((x*y)*z))) (congrArg (fun j : X => (b (b (b x ((x*y)*z)) j) (1:X))) (e19381 x y z)))
theorem e20533 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) (b x ((x*y)*z))) = (b (b (b x ((x*y)*z)) (y*z)) (1:X)) :=
  (Eq.symm (e12526 (b (b (b x ((x*y)*z)) (y*z)) (1:X)) (L (a x y z) (b (a x y z) (1:X)) (b (b x ((x*y)*z)) (1:X))) (L (a x y z) (a x y z) (b x ((x*y)*z))) (Eq.symm (e20532 x y z)) (e17326 (a x y z) (b x ((x*y)*z)))))
theorem e20534 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y z) (a x y z) (b x ((x*y)*z))) = u → (L (a x y z) (a x y z) (y*z)) = u :=
  fun h1 => (e20030 (a x y z) (y*z) u (Eq.trans (congrArg (fun j : X => (L (a x y z) (a x y z) j)) (Eq.symm (e13205 x y z))) h1))
theorem e20535 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (b x ((x*y)*z)) (y*z)) (1:X)) = u → (L (a x y z) (a x y z) (y*z)) = u :=
  fun h1 => (e20534 x y z u (Eq.trans (e20533 x y z) h1))
theorem e20536 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) (y*z)) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (e20535 x y z (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (e17549 x y z))
theorem e20537 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a (s x z) y z) (y*z)) = (a (b z (1:X)) (b y (1:X)) (b (s x z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a (s x z) y z) (y*z))) (e17909 x z y))) (e20536 (s x z) y z))
theorem e20538 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) (y*z)) = (a (b z (1:X)) (b y (1:X)) (b (s x z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x y z) j (y*z))) (e17909 x z y))) (e20537 x y z))
theorem e20539 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) (b y (1:X)) (b (s z x) (1:X))) = (a (b x (1:X)) (b y (1:X)) (b z (1:X))) :=
  (Eq.symm (e12526 (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L (a z y x) (a z y x) (y*x)) (a (b x (1:X)) (b y (1:X)) (b (s z x) (1:X))) (Eq.symm (e20536 z y x)) (e20538 z y x)))
theorem e20540 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) (b y (1:X)) (b (b x z) (1:X))) = (a (b x (1:X)) (b y (1:X)) (b z (1:X))) :=
  (e12526 (a (b x (1:X)) (b y (1:X)) (b (b x z) (1:X))) (a (b x (1:X)) (b y (1:X)) (b (s z x) (1:X))) (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (Eq.symm (e20531 x (b y (1:X)) z)) (e20539 x y z))
theorem e20541 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L x x (a (b x z) y y))) = (L x y (b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x x (a (b x z) y y)))) (e20540 x y z))) (e20314 x y (b x z)))
theorem e20542 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L x x (a z y y))) = (L x y (b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) j)) (e20530 x z y))) (e20541 x y z))
theorem e20543 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b x z)) = (L x y z) :=
  (Eq.symm (e12526 (L x y z) (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L x x (a z y y))) (L x y (b x z)) (Eq.symm (e20314 x y z)) (e20542 x y z)))
theorem e20544 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (x*z)) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e9 x z))) (e20543 x y (x*z))))
theorem e20545 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) (b y (1:X)) (b (z*x) (1:X))) = (a (b x (1:X)) (b y (1:X)) (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) (b y (1:X)) (b j (1:X)))) (e15 z x))) (e20539 x y (z*x))))
theorem e20546 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (z*x)) = (L x y (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e12464 x z))) (e15526 x y (x*z)))
theorem e20547 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (b x (1:X)) (b y (1:X)) (b (z*x) (1:X))) (L x x (a (z*x) y y))) = (L x y (x*z)) :=
  (Eq.symm (e12439 (L x y (x*z)) (L x y (z*x)) (b (a (b x (1:X)) (b y (1:X)) (b (z*x) (1:X))) (L x x (a (z*x) y y))) (Eq.symm (e20546 x y z)) (e20314 x y (z*x))))
theorem e20548 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L x x (a (z*x) y y))) = (L x y (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x x (a (z*x) y y)))) (e20545 x y z))) (e20547 x y z))
theorem e20549 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L x x (a (z*x) y y))) = (L x y z) :=
  (Eq.symm (e12439 (L x y z) (L x y (x*z)) (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L x x (a (z*x) y y))) (Eq.symm (e20544 x y z)) (e20548 x y z)))
theorem e20550 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x x (L (b y (1:X)) z u)) (L x x (a (y*x) (L x z u) (L x z u)))) = (L x (L x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x x (a (y*x) (L x z u) (L x z u))))) (e18179 x z u (b y (1:X))))) (e20549 x (L x z u) y))
theorem e20551 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y (L y z u)) (L y y (a (x*y) (L y z u) (L y z u)))) = (L y (L y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L y y (a (x*y) (L y z u) (L y z u))))) (e18166 y x z u))) (e20550 y x z u))
theorem e20552 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y (L y z u)) y) = (L y (L y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x y (L y z u)) j)) (e18165 y y (x*y) (L y z u) z u))) (e20551 x y z u))
theorem e20553 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x (L y z u))*x) = (L x (L x z u) y) :=
  (e18164 y x z u x (L x (L x z u) y) (e20552 y x z u))
theorem e20554 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x x (L y z u))) = (L x (L x z u) y) :=
  (e17409 x (L y z u) x (L x (L x z u) y) (e20553 x y z u))
theorem e20555 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (L x y z) u) = (L x x (L u y z)) :=
  (Eq.symm (e17407 x (L u y z) (L x (L x y z) u) (e20554 x u y z)))
theorem e20556 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (L (L x x (L y z u)) w v5) (L x (L x z u) y)) = (L (b (L x w v5) x) (L x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j w v5) (L x (L x z u) y))) (e20555 x z u y))) (e13130 x (L x z u) y w v5))
theorem e20557 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (L (L x x (L y z u)) w v5) (L x x (L y z u))) = (L (b (L x w v5) x) (L x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (L x x (L y z u)) w v5) j)) (e20555 x z u y))) (e20556 x y z u w v5))
theorem e20558 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b (L x y z) x) (L x u w) v5) = (L (b (L x y z) x) x (L v5 u w)) :=
  (Eq.symm (e12526 (L (b (L x y z) x) x (L v5 u w)) (b (L (L x x (L v5 u w)) y z) (L x x (L v5 u w))) (L (b (L x y z) x) (L x u w) v5) (Eq.symm (e13130 x x (L v5 u w) y z)) (e20557 x v5 u w y z)))
theorem e20559 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) x) x (L (z*y) y z)) = u → (a z y x) = u :=
  fun h1 => (e17277 x y z u (Eq.trans (e20558 x y z y z (z*y)) h1))
theorem e20560 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) u x) = (1:X) :=
  (e2736 x u (L x y z) (e13094 x u y z))
theorem e20561 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) (b x y) (a z x x)) = (L (b x y) (a y x x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x y) j z)) (e20426 x y))) (e20513 (b x y) x z)))
theorem e20562 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) u) x x) = (a u x x) :=
  (Eq.symm (e12439 (a u x x) (x*(L (b x (1:X)) x u)) (a (b (L x y z) u) x x) (Eq.symm (e18842 x u)) (e18843 x y z u)))
theorem e20563 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b y ((y*z)*(b z x)))) = (a y z (b z x)) :=
  (e12439 (b x (b y ((y*z)*(b z x)))) (b (z*(b z x)) (b y ((y*z)*(b z x)))) (a y z (b z x)) (Eq.symm (e13058 z x (b y ((y*z)*(b z x))))) (e13206 y z (b z x)))
theorem e20564 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (x*(b x (L x y z))) (s (x*((b x (L x y z))*u)) u)) (b (x*(b x (L x y z))) (s (x*((b x (L x y z))*u)) u)) ((x*(b x (L x y z)))*u)) = (b (b (a u x (b x (L x y z))) (1:X)) (1:X)) :=
  (Eq.trans (e17993 x (b x (L x y z)) u) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e18986 u x y z))))
theorem e20565 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) (s (x*((b x (L x y z))*u)) u)) (b (x*(b x (L x y z))) (s (x*((b x (L x y z))*u)) u)) ((x*(b x (L x y z)))*u)) = (b (b (a u x (b x (L x y z))) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j (s (x*((b x (L x y z))*u)) u)) (b (x*(b x (L x y z))) (s (x*((b x (L x y z))*u)) u)) ((x*(b x (L x y z)))*u))) (e3 x (L x y z)))) (e20564 x y z u))
theorem e20566 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) (b u ((u*x)*(b x (L x y z))))) (b (x*(b x (L x y z))) (s (x*((b x (L x y z))*u)) u)) ((x*(b x (L x y z)))*u)) = (b (b (a u x (b x (L x y z))) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (L x y z) j) (b (x*(b x (L x y z))) (s (x*((b x (L x y z))*u)) u)) ((x*(b x (L x y z)))*u))) (e18903 x y z u))) (e20565 x y z u))
theorem e20567 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (b y (L y z u))) (b (y*(b y (L y z u))) (s (y*((b y (L y z u))*x)) x)) ((y*(b y (L y z u)))*x)) = (b (b (a x y (b y (L y z u))) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (y*(b y (L y z u))) (s (y*((b y (L y z u))*x)) x)) ((y*(b y (L y z u)))*x))) (e20563 (L y z u) x y))) (e20566 y z u x))
theorem e20568 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (b y (L y z u))) (b (L y z u) (s (y*((b y (L y z u))*x)) x)) ((y*(b y (L y z u)))*x)) = (b (b (a x y (b y (L y z u))) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x y (b y (L y z u))) (b j (s (y*((b y (L y z u))*x)) x)) ((y*(b y (L y z u)))*x))) (e3 y (L y z u)))) (e20567 x y z u))
theorem e20569 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (b y (L y z u))) (b (L y z u) (b x ((x*y)*(b y (L y z u))))) ((y*(b y (L y z u)))*x)) = (b (b (a x y (b y (L y z u))) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x y (b y (L y z u))) (b (L y z u) j) ((y*(b y (L y z u)))*x))) (e18903 y z u x))) (e20568 x y z u))
theorem e20570 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (b y (L y z u))) (a x y (b y (L y z u))) ((y*(b y (L y z u)))*x)) = (b (b (a x y (b y (L y z u))) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x y (b y (L y z u))) j ((y*(b y (L y z u)))*x))) (e20563 (L y z u) x y))) (e20569 x y z u))
theorem e20571 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (b x (L x y z)) (1:X)) (b x (1:X)) (b u (1:X))) = (b (b (a u x (b x (L x y z))) (1:X)) (1:X)) :=
  (e17990 u x (b x (L x y z)) (b (b (a u x (b x (L x y z))) (1:X)) (1:X)) (e20570 u x y z))
theorem e20572 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) x) (b x (1:X)) (b u (1:X))) = (b (b (a u x (b x (L x y z))) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (b x (1:X)) (b u (1:X)))) (e5925 x y z))) (e20571 x y z u))
theorem e20573 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) x) (b x (1:X)) (b u (1:X))) = (a u x (b x (L x y z))) :=
  (Eq.symm (e12439 (a u x (b x (L x y z))) (b (b (a u x (b x (L x y z))) (1:X)) (1:X)) (a (b (L x y z) x) (b x (1:X)) (b u (1:X))) (Eq.symm (e12437 (a u x (b x (L x y z))))) (e20572 x y z u)))
theorem e20574 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) x) (b x (1:X)) u) = (a (b u (1:X)) x (b x (L x y z))) :=
  (e12526 (a (b (L x y z) x) (b x (1:X)) u) (a (b (L x y z) x) (b x (1:X)) (b (b u (1:X)) (1:X))) (a (b u (1:X)) x (b x (L x y z))) (Eq.symm (e17685 (b (L x y z) x) (b x (1:X)) u)) (e20573 x y z (b u (1:X))))
theorem e20575 [Identities X] [FlexibleAll X] (x y z u : X) : (b x y) = (y*(R (b y (1:X)) z u)) → (L y (b z (1:X)) (b u (1:X))) = x :=
  fun h1 => (e12494 (L y (b z (1:X)) (b u (1:X))) y x (Eq.trans (e17447 y z u) (Eq.symm h1)))
theorem e20576 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (L y z u)) y) = (L x y (b y (L y z u))) :=
  (e17565 (L y z u) y x (L x y (b y (L y z u))) (e19041 y z u x))
theorem e20577 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (b y (L y z u))) = (L x (b y (L y z u)) y) :=
  (Eq.symm (e230 y (b y (L y z u)) (R x y (b y (L y z u))) x (e19090 y z u x)))
theorem e20578 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (b y (L y z u))) = (L x y (b y (L y z u))) :=
  (Eq.symm (e12439 (L x y (b y (L y z u))) (L x (b y (L y z u)) y) (R x y (b y (L y z u))) (Eq.symm (e20576 x y z u)) (e20577 x y z u)))
theorem e20579 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R x (b y (1:X)) (b (b y (L y z u)) (1:X))) x) = (x*(R (b x (1:X)) y (b y (L y z u)))) :=
  (Eq.trans (e20085 x y (b y (L y z u))) (congrArg (fun j : X => (x*j)) (Eq.symm (e20578 (b x (1:X)) y z u))))
theorem e20580 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R x (b y (1:X)) (b (L y z u) y)) x) = (x*(R (b x (1:X)) y (b y (L y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (b y (1:X)) j) x)) (e5925 y z u))) (e20579 x y z u))
theorem e20581 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (1:X)) (b (b y (L y z u)) (1:X))) = (R x (b y (1:X)) (b (L y z u) y)) :=
  (e20575 (R x (b y (1:X)) (b (L y z u) y)) x y (b y (L y z u)) (e20580 x y z u))
theorem e20582 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (b y (1:X)) (b (L y z u) y)) = (L x (b y (1:X)) (b (L y z u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y (1:X)) j)) (e5925 y z u))) (e20581 x y z u)))
theorem e20583 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (L (L y x z) u w)) = (a x x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e190 y u w x z))) (e19148 x (L y u w) z))
theorem e20584 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (L x y z) (L u x (L x y z))) (x*u)) = (x*(L u x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*u))) (e19434 x y z (L u x (L x y z))))) (e19384 (L x y z) x u))
theorem e20585 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x x (L (L y x (L x z u)) z u)) (x*y)) = (x*(L y x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e18008 x z u (L y x (L x z u))))) (e20584 x z u y))
theorem e20586 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x x (L y z u)) (x*y)) = (x*(L y x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e20583 x y (L x z u) z u))) (e20585 x y z u))
theorem e20587 [Identities X] [FlexibleAll X] (x y z u : X) : ((a (L x y z) u u)*(u*x)) = (u*(L x u (L u y z))) :=
  (e19482 u (L x y z) (u*x) (u*(L x u (L u y z))) (e20586 u x y z))
theorem e20588 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*(y*x)) = (y*(L x y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*x))) (e18017 x z u y))) (e20587 x z u y))
theorem e20589 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a y x (L x z u))) = (x*(L y x (L x z u))) :=
  (e12526 ((x*y)*(a y x (L x z u))) ((a y x (L x z u))*(x*y)) (x*(L y x (L x z u))) (Eq.symm (e18766 y x z u (x*y))) (e20588 y x z u))
theorem e20590 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (b x (L x y z)) (b u ((u*(b x (1:X)))*(L x y z)))) = w → (a u (b x (1:X)) (L x y z)) = w :=
  fun h1 => (e14855 (b x (1:X)) (L x y z) u w (Eq.trans (congrArg (fun j : X => (b j (b u ((u*(b x (1:X)))*(L x y z))))) (e16974 x y z)) h1))
theorem e20591 [Identities X] [FlexibleAll X] (x y z u : X) : (((L x y z)*u)*(b x (1:X))) = ((L x y z)*(u*(b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*(u*(b x (1:X))))) (e17879 x u))) (e169 x u (b x (1:X)) y z)))
theorem e20592 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (L x y z) u u) (a (b u (1:X)) (L u y z) x) (((L u y z)*x)*(b u (1:X)))) = (a (b x (1:X)) (b (L u y z) (1:X)) (b (b u (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a (b u (1:X)) (L u y z) x) (((L u y z)*x)*(b u (1:X))))) (e17865 u y z x))) (e18009 (b u (1:X)) (L u y z) x))
theorem e20593 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (L x y z) u u) (a (L x y z) u u) (((L u y z)*x)*(b u (1:X)))) = (a (b x (1:X)) (b (L u y z) (1:X)) (b (b u (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a (L x y z) u u) j (((L u y z)*x)*(b u (1:X))))) (e17865 u y z x))) (e20592 x y z u))
theorem e20594 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (L x y z) u u) (a (L x y z) u u) ((L u y z)*(x*(b u (1:X))))) = (a (b x (1:X)) (b (L u y z) (1:X)) (b (b u (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a (L x y z) u u) (a (L x y z) u u) j)) (e20591 u y z x))) (e20593 x y z u))
theorem e20595 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (L x y z) (a (L x y z) u u) ((L u y z)*(x*(b u (1:X))))) u u) = (a (b x (1:X)) (b (L u y z) (1:X)) (b (b u (1:X)) (1:X))) :=
  (e18217 (L x y z) u (a (L x y z) u u) ((L u y z)*(x*(b u (1:X)))) (a (b x (1:X)) (b (L u y z) (1:X)) (b (b u (1:X)) (1:X))) (e20594 x y z u))
theorem e20596 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b (L y z u) (1:X)) (b (b y (1:X)) (1:X))) = (a (L x z u) y y) :=
  (Eq.symm (e18216 (L x z u) (L x z u) y ((L y z u)*(x*(b y (1:X)))) (a (b x (1:X)) (b (L y z u) (1:X)) (b (b y (1:X)) (1:X))) (e20595 x z u y)))
theorem e20597 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (L x y z) u u) (b (a (b x (1:X)) (b (L u y z) (1:X)) (b (b u (1:X)) (1:X))) (a (b u (1:X)) (L u y z) x))) = (b ((b u (1:X))*(L u y z)) (s ((b u (1:X))*((L u y z)*x)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (a (b x (1:X)) (b (L u y z) (1:X)) (b (b u (1:X)) (1:X))) (a (b u (1:X)) (L u y z) x)))) (e17865 u y z x))) (e18647 (b u (1:X)) (L u y z) x))
theorem e20598 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (L x y z) u u) (b (a (L x y z) u u) (a (b u (1:X)) (L u y z) x))) = (b ((b u (1:X))*(L u y z)) (s ((b u (1:X))*((L u y z)*x)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (L x y z) u u) (b j (a (b u (1:X)) (L u y z) x)))) (e20596 x u y z))) (e20597 x y z u))
theorem e20599 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (L x y z) u u) (b (a (L x y z) u u) (a (L x y z) u u))) = (b ((b u (1:X))*(L u y z)) (s ((b u (1:X))*((L u y z)*x)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (L x y z) u u) (b (a (L x y z) u u) j))) (e17865 u y z x))) (e20598 x y z u))
theorem e20600 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*(L x y z)) (s ((b x (1:X))*((L x y z)*u)) u)) = (a x x (L u y z)) :=
  (Eq.symm (e18214 (L u y z) x (a (L u y z) x x) (b ((b x (1:X))*(L x y z)) (s ((b x (1:X))*((L x y z)*u)) u)) (e20599 u y z x)))
theorem e20601 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (s ((b x (1:X))*((L x y z)*u)) u)) = (a x x (L u y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s ((b x (1:X))*((L x y z)*u)) u))) (e16974 x y z))) (e20600 x y z u))
theorem e20602 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (L x y z)) (b u ((u*(b x (1:X)))*(L x y z)))) = (a x x (L u y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (L x y z)) j)) (e18209 x y z u))) (e20601 x y z u))
theorem e20603 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (L y z u)) = (a y y (L x z u)) :=
  (e20590 y z u x (a y y (L x z u)) (e20602 y z u x))
theorem e20604 [Identities X] (x y z u w : X) : (b (x*((b (L x y z) (1:X))*u)) ((b (b x (L x y z)) (1:X))*u)) = w → (a x (b (L x y z) (1:X)) u) = w :=
  fun h1 => (e13324 x (b (L x y z) (1:X)) u w (Eq.trans (congrArg (fun j : X => (b (x*((b (L x y z) (1:X))*u)) (j*u))) (Eq.symm (e18611 x y z))) h1))
theorem e20605 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (L x y z) (1:X))*((b (b x (1:X)) (1:X))*u)) ((b (b x (L x y z)) (1:X))*u)) = (a (b (L x y z) (1:X)) (b (b x (1:X)) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b (L x y z) (1:X))*((b (b x (1:X)) (1:X))*u)) ((b j (1:X))*u))) (e16974 x y z))) (e17385 (L x y z) (b x (1:X)) u))
theorem e20606 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (L x y z) (1:X))*(x*u)) ((b (b x (L x y z)) (1:X))*u)) = (a (b (L x y z) (1:X)) (b (b x (1:X)) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b (L x y z) (1:X))*(j*u)) ((b (b x (L x y z)) (1:X))*u))) (e12437 x))) (e20605 x y z u))
theorem e20607 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*((b (L x y z) (1:X))*u)) ((b (b x (L x y z)) (1:X))*u)) = (a (b (L x y z) (1:X)) (b (b x (1:X)) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (b x (L x y z)) (1:X))*u))) (e19020 x y z u))) (e20606 x y z u))
theorem e20608 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) (1:X)) (b (b x (1:X)) (1:X)) u) = (a x (b (L x y z) (1:X)) u) :=
  (Eq.symm (e20604 x y z u (a (b (L x y z) (1:X)) (b (b x (1:X)) (1:X)) u) (e20607 x y z u)))
theorem e20609 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) (1:X)) x u) = (a x (b (L x y z) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (L x y z) (1:X)) j u)) (e12437 x))) (e20608 x y z u))
theorem e20610 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x (b (L x y z) (1:X)) u) (a (b (L x y z) (1:X)) x u) x) = (a (b u (1:X)) (b x (1:X)) (b (b (L x y z) (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a (b (L x y z) (1:X)) x u) x)) (e20609 x y z u))) (e19748 (b (L x y z) (1:X)) x u))
theorem e20611 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (b (b (L y z u) (1:X)) (1:X))) = (a y (b (L y z u) (1:X)) x) :=
  (Eq.symm (e17314 y (b (L y z u) (1:X)) x (a (b (L y z u) (1:X)) y x) (a (b x (1:X)) (b y (1:X)) (b (b (L y z u) (1:X)) (1:X))) (e20610 y z u x)))
theorem e20612 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (L y z u)) = (a y (b (L y z u) (1:X)) x) :=
  (e12526 (a (b x (1:X)) (b y (1:X)) (L y z u)) (a (b x (1:X)) (b y (1:X)) (b (b (L y z u) (1:X)) (1:X))) (a y (b (L y z u) (1:X)) x) (Eq.symm (e17685 (b x (1:X)) (b y (1:X)) (L y z u))) (e20611 x y z u))
theorem e20613 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b (L x y z) (1:X)) u) = (a x x (L (b u (1:X)) y z)) :=
  (Eq.symm (e12526 (a x x (L (b u (1:X)) y z)) (a (b u (1:X)) (b x (1:X)) (L x y z)) (a x (b (L x y z) (1:X)) u) (Eq.symm (e20603 (b u (1:X)) x y z)) (e20612 u x y z)))
theorem e20614 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b (L x y z) (1:X)) u) = (a u x (L x y z)) :=
  (Eq.symm (e12439 (a u x (L x y z)) (a x x (L (b u (1:X)) y z)) (a x (b (L x y z) (1:X)) u) (Eq.symm (e18166 x u y z)) (e20613 x y z u)))
theorem e20615 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (1:X)) ((b (L x y z) x)*u)) = ((x*u)*(a (b (L x y z) (1:X)) x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L x y z) (1:X)) (j*u))) (e19012 x y z))) (e13205 (b (L x y z) (1:X)) x u))
theorem e20616 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (1:X)) ((b (L x y z) x)*u)) = ((x*u)*(a x (b (L x y z) (1:X)) u)) :=
  (Eq.trans (e20615 x y z u) (congrArg (fun j : X => ((x*u)*j)) (e20609 x y z u)))
theorem e20617 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (1:X)) ((b (L x y z) x)*u)) = ((x*u)*(a u x (L x y z))) :=
  (Eq.trans (e20616 x y z u) (congrArg (fun j : X => ((x*u)*j)) (e20614 x y z u)))
theorem e20618 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (1:X)) ((b (L x y z) x)*u)) = (x*(L u x (L x y z))) :=
  (Eq.symm (e12439 (x*(L u x (L x y z))) ((x*u)*(a u x (L x y z))) (b (b (L x y z) (1:X)) ((b (L x y z) x)*u)) (Eq.symm (e20589 x u y z)) (e20617 x y z u)))
theorem e20619 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (1:X)) ((b x (1:X))*u)) = ((b x (1:X))*(b (b (L x y z) (1:X)) u)) :=
  (e12425 (b (L x y z) (1:X)) (b (b (L x y z) (1:X)) ((b x (1:X))*u)) ((b x (1:X))*((b (L x y z) (1:X))*(b (b (L x y z) (1:X)) u))) ((b x (1:X))*(b (b (L x y z) (1:X)) u)) (e415 (b (L x y z) (1:X)) (b x (1:X)) u (b (L x y z) (1:X))) (e18169 x y z (b (b (L x y z) (1:X)) u)))
theorem e20620 [Identities X] [FlexibleAll X] (x y z : X) : (s (L x y z) (b x (1:X))) = ((L x y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (1:X)))) (e16975 x y z x))) (e15451 (L x y z) x))
theorem e20621 [Identities X] [FlexibleAll X] (x y z : X) : (s (L x y z) (b x (1:X))) = (x*(L x y z)) :=
  (Eq.symm (e12439 (x*(L x y z)) ((L x y z)*x) (s (L x y z) (b x (1:X))) (Eq.symm (e17491 x y z)) (e20620 x y z)))
theorem e20622 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(L x y z)) (1:X)) = (b x (b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e20621 x y z))) (e13113 (L x y z) x))
theorem e20623 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (x*(L x y z)) (1:X))) = (b (L x y z) (1:X)) :=
  (e12642 x (b (L x y z) (1:X)) (b (x*(L x y z)) (1:X)) (Eq.symm (e20622 x y z)))
theorem e20624 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x y (b y (1:X))) ((b y (1:X))*((y*x)*z))) = (L z (y*x) (b y (1:X))) :=
  (Eq.symm (Eq.trans (e30 z (y*x) (b y (1:X))) (congrArg (fun j : X => (b j ((b y (1:X))*((y*x)*z)))) (e12529 y x))))
theorem e20625 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (L x y z) (1:X)) x (b x (1:X))) ((b x (1:X))*((b (L x y z) x)*u))) = (L u (x*(b (L x y z) (1:X))) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b (L x y z) (1:X)) x (b x (1:X))) ((b x (1:X))*(j*u)))) (e3420 x y z))) (e20624 (b (L x y z) (1:X)) x u))
theorem e20626 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b ((L x y z)*x) (1:X))) ((b x (1:X))*((b (L x y z) x)*u))) = (L u (x*(b (L x y z) (1:X))) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b x (1:X))*((b (L x y z) x)*u)))) (e17043 (L x y z) x))) (e20625 x y z u))
theorem e20627 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (x*(L x y z)) (1:X))) ((b x (1:X))*((b (L x y z) x)*u))) = (L u (x*(b (L x y z) (1:X))) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b j (1:X))) ((b x (1:X))*((b (L x y z) x)*u)))) (e17491 x y z))) (e20626 x y z u))
theorem e20628 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (1:X)) ((b x (1:X))*((b (L x y z) x)*u))) = (L u (x*(b (L x y z) (1:X))) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b x (1:X))*((b (L x y z) x)*u)))) (e20623 x y z))) (e20627 x y z u))
theorem e20629 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(b (b (L x y z) (1:X)) ((b (L x y z) x)*u))) = (L u (x*(b (L x y z) (1:X))) (b x (1:X))) :=
  (e12526 ((b x (1:X))*(b (b (L x y z) (1:X)) ((b (L x y z) x)*u))) (b (b (L x y z) (1:X)) ((b x (1:X))*((b (L x y z) x)*u))) (L u (x*(b (L x y z) (1:X))) (b x (1:X))) (Eq.symm (e20619 x y z ((b (L x y z) x)*u))) (e20628 x y z u))
theorem e20630 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(b (b (L x y z) (1:X)) ((b (L x y z) x)*u))) = (L u (b (L x y z) x) (b x (1:X))) :=
  (Eq.trans (e20629 x y z u) (congrArg (fun j : X => (L u j (b x (1:X)))) (e3420 x y z)))
theorem e20631 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(x*(L y x (L x z u)))) = (L y (b (L x z u) x) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e20618 x z u y))) (e20630 x z u y))
theorem e20632 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (b (L y z u) y) (b y (1:X))) = w → (L (L x y (L y z u)) y (b y (1:X))) = w :=
  fun h1 => (e12694 y (L x y (L y z u)) w (Eq.trans (e20631 y x z u) h1))
theorem e20633 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (b x (R x z u))) = (1:X) :=
  (e2736 (b x (R x z u)) y x (e12712 x z u y))
theorem e20634 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(y*z))*(a x z y)) = ((x*z)*(T y z)) :=
  (e12642 (x*(y*z)) ((x*z)*(T y z)) (a x z y) (Eq.symm (e19174 x z y)))
theorem e20635 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*((b x (R x y z))*u))*(1:X)) = ((x*u)*(T (b x (R x y z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((b x (R x y z))*u))*j)) (e20633 x u y z))) (e20634 x (b x (R x y z)) u))
theorem e20636 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(T (b x (R x z u)) y)) = w → (x*((b x (R x z u))*y)) = w :=
  fun h1 => (e111 (x*((b x (R x z u))*y)) w (Eq.trans (e20635 x z u y) h1))
theorem e20637 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(R (T (b x (1:X)) y) z u)) = (T (x*(R (b x (1:X)) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(R j z u))) (Eq.symm (e13229 x y)))) (e553 x y z u))
theorem e20638 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b x (1:X)) y)*(R (T (b (b x (1:X)) (1:X)) (x*y)) z u)) = (T ((b x (1:X))*(R (b (b x (1:X)) (1:X)) z u)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (T (b (b x (1:X)) (1:X)) (x*y)) z u))) (e17253 x y))) (e20637 (b x (1:X)) (x*y) z u))
theorem e20639 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) (x*u)) = ((T (b x (1:X)) u)*(R (T x (x*u)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) u)*(R (T j (x*u)) y z))) (e12437 x))) (e20638 x u y z)))
theorem e20640 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) (x*u)) = ((T (b x (1:X)) u)*(R (T x u) y z)) :=
  (Eq.trans (e20639 x y z u) (congrArg (fun j : X => ((T (b x (1:X)) u)*(R j y z))) (e12458 x u)))
theorem e20641 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b x (1:X)) y)*(R (T x y) z u)) = (T (b x (R x z u)) y) :=
  (e12526 ((T (b x (1:X)) y)*(R (T x y) z u)) (b (T x y) (R (T x y) z u)) (T (b x (R x z u)) y) (e19527 x y z u) (e19566 x y z u))
theorem e20642 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) (x*u)) = (T (b x (R x y z)) u) :=
  (e12526 (T ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) (x*u)) ((T (b x (1:X)) u)*(R (T x u) y z)) (T (b x (R x y z)) u) (e20640 x y z u) (e20641 x u y z))
theorem e20643 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x (R x y z)) (x*u)) = (T (b x (R x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*u))) (e1368 x y z))) (e20642 x y z u))
theorem e20644 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(T (b x (R x z u)) y)) = ((b x (R x z u))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e20643 x z u y))) (e23 (x*y) (b x (R x z u))))
theorem e20645 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (R x y z))*(x*u)) = (x*((b x (R x y z))*u)) :=
  (Eq.symm (e20636 x u y z ((b x (R x y z))*(x*u)) (e20644 x u y z)))
theorem e20646 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (R x y z))*x) (x*((b x (R x y z))*u))) = (L u x (b x (R x y z))) :=
  (Eq.symm (Eq.trans (e30 u x (b x (R x y z))) (congrArg (fun j : X => (b ((b x (R x y z))*x) j)) (e20645 x y z u))))
theorem e20647 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R x y z) (x*((b x (R x y z))*u))) = (L u x (b x (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*((b x (R x y z))*u)))) (e4786 x y z))) (e20646 x y z u))
theorem e20648 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (R y z u)) y) = (L x y (b y (R y z u))) :=
  (e17565 (R y z u) y x (L x y (b y (R y z u))) (e20647 y z u x))
theorem e20649 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (1:X)) (b (b y (1:X)) (R (b y (1:X)) (b z (1:X)) (b u (1:X))))) = (L x (b (b y (1:X)) (b (L y z u) (1:X))) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b (b y (1:X)) j) (b y (1:X)))) (e13120 y z u))) (e20648 x (b y (1:X)) (b z (1:X)) (b u (1:X)))))
theorem e20650 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (1:X)) (b (b y (1:X)) (R (b y (1:X)) (b z (1:X)) (b u (1:X))))) = (L x (b (L y z u) y) (b y (1:X))) :=
  (Eq.trans (e20649 x y z u) (congrArg (fun j : X => (L x j (b y (1:X)))) (e7007 y z u)))
theorem e20651 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (1:X)) (b (b y (1:X)) (b (L y z u) (1:X)))) = (L x (b (L y z u) y) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y (1:X)) (b (b y (1:X)) j))) (e13120 y z u))) (e20650 x y z u))
theorem e20652 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b (L y z u) y) (b y (1:X))) = (L x (b y (1:X)) (b (L y z u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y (1:X)) j)) (e7007 y z u))) (e20651 x y z u)))
theorem e20653 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (L y z u)) y (b y (1:X))) = (L x (b y (1:X)) (b (L y z u) y)) :=
  (e20632 x y z u (L x (b y (1:X)) (b (L y z u) y)) (e20652 x y z u))
theorem e20654 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z x (L x u w))) = (x*(y*(a (L z u w) x x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e18017 z u w x))) (e17749 x y (L z u w) x))
theorem e20655 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z x (L x u w))) = (x*(y*(a z x (L x u w)))) :=
  (Eq.trans (e20654 x y z u w) (congrArg (fun j : X => (x*(y*j))) (e18017 z u w x)))
theorem e20656 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x y (L y z u))) = (L x y (L y z u)) :=
  (Eq.symm (e12425 y (L x y (L y z u)) ((y*x)*(a x y (L y z u))) (x*(a x y (L y z u))) (Eq.symm (e20589 y x z u)) (Eq.symm (e20655 y x x z u))))
theorem e20657 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (L (b y (1:X)) z u)) = (a (L x z u) y y) :=
  (Eq.symm (e17687 (L x z u) y (a x (b y (1:X)) (L (b y (1:X)) z u)) (e18017 x z u (b y (1:X)))))
theorem e20658 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (L (b y (1:X)) z u)) = (a x y (L y z u)) :=
  (Eq.symm (e12439 (a x y (L y z u)) (a (L x z u) y y) (a x (b y (1:X)) (L (b y (1:X)) z u)) (Eq.symm (e18017 x z u y)) (e20657 x y z u)))
theorem e20659 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (b (R y z u) (1:X))) = (a x y (L y (b z (1:X)) (b u (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y (1:X)) j)) (e13124 y z u))) (e20658 x y (b z (1:X)) (b u (1:X))))
theorem e20660 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R y (b z (1:X)) u)) = (a x x (L y z (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (L y j (b u (1:X))))) (e12437 z))) (e17619 x y (b z (1:X)) u)))
theorem e20661 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y (1:X)) z (b u (1:X)))) = (a (R y (b z (1:X)) u) x x) :=
  (e12526 (a x x (L (b y (1:X)) z (b u (1:X)))) (a x x (R (b y (1:X)) (b z (1:X)) u)) (a (R y (b z (1:X)) u) x x) (Eq.symm (e20660 x (b y (1:X)) z u)) (e18556 x y (b z (1:X)) u))
theorem e20662 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (R x (b y (1:X)) z) u u) = w → (a (L x y (b z (1:X))) u u) = w :=
  fun h1 => (e17589 u x y (b z (1:X)) w (Eq.trans (e20661 u x y z) h1))
theorem e20663 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x (b y (1:X)) z) u u) = (a (L x y (b z (1:X))) u u) :=
  (Eq.symm (e20662 x y z u (a (L x (b y (1:X)) z) u u) (e18596 x (b y (1:X)) z u)))
theorem e20664 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y (b z (1:X))) u u) = (a x u (L u (b y (1:X)) z)) :=
  (Eq.symm (e12526 (a x u (L u (b y (1:X)) z)) (a (L x (b y (1:X)) z) u u) (a (L x y (b z (1:X))) u u) (Eq.symm (e18017 x (b y (1:X)) z u)) (e20663 x y z u)))
theorem e20665 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (L y (b z (1:X)) u)) = (a x y (L y z (b u (1:X)))) :=
  (Eq.symm (e12526 (a x y (L y z (b u (1:X)))) (a (L x z (b u (1:X))) y y) (a x y (L y (b z (1:X)) u)) (Eq.symm (e18017 x z (b u (1:X)) y)) (e20664 x z u y)))
theorem e20666 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (b (R y z u) (1:X))) = (a x y (L y z (b (b u (1:X)) (1:X)))) :=
  (e12526 (a x (b y (1:X)) (b (R y z u) (1:X))) (a x y (L y (b z (1:X)) (b u (1:X)))) (a x y (L y z (b (b u (1:X)) (1:X)))) (e20659 x y z u) (e20665 x y z (b u (1:X))))
theorem e20667 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (b (R y z u) (1:X))) = (a x y (L y z u)) :=
  (Eq.trans (e20666 x y z u) (congrArg (fun j : X => (a x y (L y z j))) (e12437 u)))
theorem e20668 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (L (b y (1:X)) (b z (1:X)) (b u (1:X)))) = (a (b y (1:X)) (b (b (R y z u) (1:X)) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b y (1:X)) (b j (1:X)) x)) (e13124 y z u))) (e20614 (b y (1:X)) (b z (1:X)) (b u (1:X)) x)))
theorem e20669 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (L (b y (1:X)) (b z (1:X)) (b u (1:X)))) = (a (b y (1:X)) (R y z u) x) :=
  (Eq.trans (e20668 x y z u) (congrArg (fun j : X => (a (b y (1:X)) j x)) (e12437 (R y z u))))
theorem e20670 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y (1:X)) (b (R y z u) (1:X))) = (a (b y (1:X)) (R y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y (1:X)) j)) (e13124 y z u))) (e20669 x y z u))
theorem e20671 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (R x y z) u) = (a u x (L x y z)) :=
  (Eq.symm (e12526 (a u x (L x y z)) (a u (b x (1:X)) (b (R x y z) (1:X))) (a (b x (1:X)) (R x y z) u) (Eq.symm (e20667 u x y z)) (e20670 u x y z)))
theorem e20672 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((b x (1:X))*((R x y z)*u)) ((b x (R x y z))*u)) = w → (a (b x (1:X)) (R x y z) u) = w :=
  fun h1 => (e13324 (b x (1:X)) (R x y z) u w (Eq.trans (congrArg (fun j : X => (b ((b x (1:X))*((R x y z)*u)) (j*u))) (e17441 x y z)) h1))
theorem e20673 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((b (L (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*u)) = ((b (b (R x y z) (1:X)) (1:X))*((b x (1:X))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*((b x (1:X))*u))) (e13124 x y z))) (e19020 (b x (1:X)) (b y (1:X)) (b z (1:X)) u)))
theorem e20674 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((b (L (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*u)) = ((R x y z)*((b x (1:X))*u)) :=
  (Eq.trans (e20673 x y z u) (congrArg (fun j : X => (j*((b x (1:X))*u))) (e12437 (R x y z))))
theorem e20675 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((b (b (R x y z) (1:X)) (1:X))*u)) = ((R x y z)*((b x (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((b j (1:X))*u))) (e13124 x y z))) (e20674 x y z u))
theorem e20676 [Identities X] [FlexibleAll X] (x y z u : X) : ((R x y z)*((b x (1:X))*u)) = ((b x (1:X))*((R x y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*u))) (e12437 (R x y z)))) (e20675 x y z u)))
theorem e20677 [Identities X] (x y z u : X) : (b ((R x y z)*((b x (1:X))*u)) ((b x (R x y z))*u)) = (a (R x y z) (b x (1:X)) u) :=
  (Eq.symm (Eq.trans (e267 (R x y z) (b x (1:X)) u) (congrArg (fun j : X => (b ((R x y z)*((b x (1:X))*u)) (j*u))) (e767 x y z))))
theorem e20678 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*((R x y z)*u)) ((b x (R x y z))*u)) = (a (R x y z) (b x (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b x (R x y z))*u))) (e20676 x y z u))) (e20677 x y z u))
theorem e20679 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R x y z) (b x (1:X)) u) = (a (b x (1:X)) (R x y z) u) :=
  (Eq.symm (e20672 x y z u (a (R x y z) (b x (1:X)) u) (e20678 x y z u)))
theorem e20680 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R x y z) ((b x (R x y z))*u)) = (((b x (1:X))*u)*(a (R x y z) (b x (1:X)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y z) (j*u))) (e767 x y z))) (e13205 (R x y z) (b x (1:X)) u))
theorem e20681 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R x y z) ((b x (R x y z))*u)) = (((b x (1:X))*u)*(a (b x (1:X)) (R x y z) u)) :=
  (Eq.trans (e20680 x y z u) (congrArg (fun j : X => (((b x (1:X))*u)*j)) (e20679 x y z u)))
theorem e20682 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R x y z) ((b x (R x y z))*u)) = ((b x (1:X))*(u*(a (b x (1:X)) (R x y z) u))) :=
  (Eq.symm (e12439 ((b x (1:X))*(u*(a (b x (1:X)) (R x y z) u))) (((b x (1:X))*u)*(a (b x (1:X)) (R x y z) u)) (b (R x y z) ((b x (R x y z))*u)) (Eq.symm (e13155 (b x (1:X)) u (R x y z) u)) (e20681 x y z u)))
theorem e20683 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R x y z) ((b x (R x y z))*u)) = ((b x (1:X))*(u*(a u x (L x y z)))) :=
  (Eq.trans (e20682 x y z u) (congrArg (fun j : X => ((b x (1:X))*(u*j))) (e20671 x y z u)))
theorem e20684 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R x y z) ((b x (R x y z))*u)) = ((b x (1:X))*(L u x (L x y z))) :=
  (Eq.trans (e20683 x y z u) (congrArg (fun j : X => ((b x (1:X))*j)) (e20656 u x y z)))
theorem e20685 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (R x y z) ((b x (R x y z))*u))) = (L u x (b x (R x y z))) :=
  (e19375 x y z ((b x (R x y z))*u) (L u x (b x (R x y z))) (e20647 x y z u))
theorem e20686 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((b x (1:X))*(L y x (L x z u)))) = (L y x (b x (R x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e20684 x z u y))) (e20685 x z u y))
theorem e20687 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (L y z u)) y (b y (1:X))) = (L x y (b y (R y z u))) :=
  (e19890 y (L x y (L y z u)) (L x y (b y (R y z u))) (e20686 y x z u))
theorem e20688 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (1:X)) (b (L y z u) y)) = (L x y (b y (R y z u))) :=
  (e12526 (L x (b y (1:X)) (b (L y z u) y)) (L (L x y (L y z u)) y (b y (1:X))) (L x y (b y (R y z u))) (Eq.symm (e20653 x y z u)) (e20687 x y z u))
theorem e20689 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (b y (1:X)) (b (L y z u) y)) = (L x y (b y (R y z u))) :=
  (e12526 (R x (b y (1:X)) (b (L y z u) y)) (L x (b y (1:X)) (b (L y z u) y)) (L x y (b y (R y z u))) (e20582 x y z u) (e20688 x y z u))
theorem e20690 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(R (b x (1:X)) y (b y (L y z u)))) = (b (L x y (b y (R y z u))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e20689 x y z u))) (e20580 x y z u)))
theorem e20691 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (1:X)) (L (b x (1:X)) y (b y (L y z u)))) = (x*(R (b x (1:X)) y (b y (L y z u)))) :=
  (Eq.trans (e12872 x y (b y (L y z u))) (congrArg (fun j : X => (x*j)) (Eq.symm (e20578 (b x (1:X)) y z u))))
theorem e20692 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(R (b x (1:X)) y (b y (L y z u)))) = (a (b x (1:X)) y (b y (L y z u))) :=
  (e12526 (x*(R (b x (1:X)) y (b y (L y z u)))) (b (b x (1:X)) (L (b x (1:X)) y (b y (L y z u)))) (a (b x (1:X)) y (b y (L y z u))) (Eq.symm (e20691 x y z u)) (e19109 (b x (1:X)) y z u))
theorem e20693 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) y (b y (L y z u))) = (b (L x y (b y (R y z u))) x) :=
  (Eq.symm (e12526 (b (L x y (b y (R y z u))) x) (x*(R (b x (1:X)) y (b y (L y z u)))) (a (b x (1:X)) y (b y (L y z u))) (Eq.symm (e20690 x y z u)) (e20692 x y z u)))
theorem e20694 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (b (b y (1:X)) (L (b y (1:X)) (b z (1:X)) (b u (1:X))))) = (a (b (b (R y z u) y) (1:X)) (b (b y (1:X)) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (b (b y (1:X)) (1:X)) x)) (e13126 y z u))) (e20574 (b y (1:X)) (b z (1:X)) (b u (1:X)) x)))
theorem e20695 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (b (b y (1:X)) (L (b y (1:X)) (b z (1:X)) (b u (1:X))))) = (a (b y (R y z u)) (b (b y (1:X)) (1:X)) x) :=
  (Eq.trans (e20694 x y z u) (congrArg (fun j : X => (a j (b (b y (1:X)) (1:X)) x)) (e12730 y z u)))
theorem e20696 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (b (b y (1:X)) (L (b y (1:X)) (b z (1:X)) (b u (1:X))))) = (a (b y (R y z u)) y x) :=
  (Eq.trans (e20695 x y z u) (congrArg (fun j : X => (a (b y (R y z u)) j x)) (e12437 y)))
theorem e20697 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*((b x (R x y z))*u)) (((b x (R x y z))*x)*u)) = (a (b x (R x y z)) x u) :=
  (Eq.symm (Eq.trans (e267 (b x (R x y z)) x u) (congrArg (fun j : X => (b j (((b x (R x y z))*x)*u))) (e20645 x y z u))))
theorem e20698 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*((b x (R x y z))*u)) ((R x y z)*u)) = (a (b x (R x y z)) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((b x (R x y z))*u)) (j*u))) (e4786 x y z))) (e20697 x y z u))
theorem e20699 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b x (R x y z)) x u) = w → (a x (b x (R x y z)) u) = w :=
  fun h1 => (e17037 x (R x y z) u w (Eq.trans (e20698 x y z u) h1))
theorem e20700 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b x (1:X)) (b y (1:X)) (b (b y (1:X)) (L (b y (1:X)) (b z (1:X)) (b u (1:X))))) = w → (a y (b y (R y z u)) x) = w :=
  fun h1 => (e20699 y z u x w (Eq.trans (Eq.symm (e20696 x y z u)) h1))
theorem e20701 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (b (b y (1:X)) (L (b y (1:X)) (b z (1:X)) (b u (1:X))))) = (b (L x (b y (1:X)) (b (b y (1:X)) (b (L y z u) (1:X)))) x) :=
  (Eq.trans (e20693 x (b y (1:X)) (b z (1:X)) (b u (1:X))) (congrArg (fun j : X => (b (L x (b y (1:X)) (b (b y (1:X)) j)) x)) (e13120 y z u)))
theorem e20702 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x (b y (1:X)) (b (b y (1:X)) (b (L y z u) (1:X)))) x) = (a y (b y (R y z u)) x) :=
  (Eq.symm (e20700 x y z u (b (L x (b y (1:X)) (b (b y (1:X)) (b (L y z u) (1:X)))) x) (e20701 x y z u)))
theorem e20703 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x (b y (1:X)) (b (L y z u) y)) x) = (a y (b y (R y z u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x (b y (1:X)) j) x)) (e7007 y z u))) (e20702 x y z u))
theorem e20704 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y (b y (R y z u))) x) = (a y (b y (R y z u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e20688 x y z u))) (e20703 x y z u))
theorem e20705 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) y (b y (L y z u))) = (a y (b y (R y z u)) x) :=
  (e12526 (a (b x (1:X)) y (b y (L y z u))) (b (L x y (b y (R y z u))) x) (a y (b y (R y z u)) x) (e20693 x y z u) (e20704 x y z u))
theorem e20706 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) x) (b x (1:X)) u) = (a x (b x (R x y z)) u) :=
  (e12526 (a (b (L x y z) x) (b x (1:X)) u) (a (b u (1:X)) x (b x (L x y z))) (a x (b x (R x y z)) u) (e20574 x y z u) (e20705 u x y z))
theorem e20707 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x ((K y z)*u)) = w → (a (b u (K z y)) x x) = w :=
  fun h1 => (e17588 x (b u (K z y)) w (Eq.trans (congrArg (fun j : X => (a x x j)) (e13367 u z y)) h1))
theorem e20708 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (K y z)) u u) = (a u u x) :=
  (e20707 u z y x (a u u x) (e18549 u z y x))
theorem e20709 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (T x y) z (b z (L z u w))) = (a x z (b z (L z u w))) :=
  (Eq.symm (e12439 (a x z (b z (L z u w))) (a x z (T (b z (L z u w)) y)) (a (T x y) z (b z (L z u w))) (Eq.symm (e18976 x z u w y)) (e20432 x y z (b z (L z u w)))))
theorem e20710 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b x (K y x)) z (b z (L z u w))) = (a (b x (1:X)) z (b z (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z (b z (L z u w)))) (e12955 x y))) (e20709 (b x (1:X)) y z u w))
theorem e20711 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b x (K y x)) z (b z (L z u w))) = (a z (b z (R z u w)) x) :=
  (e12526 (a (b x (K y x)) z (b z (L z u w))) (a (b x (1:X)) z (b z (L z u w))) (a z (b z (R z u w)) x) (e20710 x y z u w) (e20705 x z u w))
theorem e20712 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (a (b x (K y x)) z z) u w) = (a z (b z (R z u w)) x) :=
  (Eq.symm (e12526 (a z (b z (R z u w)) x) (a (b x (K y x)) z (b z (L z u w))) (a (a (b x (K y x)) z z) u w) (Eq.symm (e20711 x y z u w)) (e19127 (b x (K y x)) z u w)))
theorem e20713 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (R x y z)) u) = (a (a x x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e20708 u (1:X) u x))) (e20712 u (1:X) x y z)))
theorem e20714 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) x) (b x (1:X)) u) = (a (a x x u) y z) :=
  (e12526 (a (b (L x y z) x) (b x (1:X)) u) (a x (b x (R x y z)) u) (a (a x x u) y z) (e20706 x y z u) (e20713 x y z u))
theorem e20715 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a (b (b x (L x y z)) (1:X)) (b x (1:X)) (b (b (L x u w) v5) (1:X))) (L (b x (L x y z)) (b x (L x y z)) (a (b (L x u w) v5) x x))) = (L (b x (L x y z)) x v5) :=
  (Eq.symm (e12439 (L (b x (L x y z)) x v5) (L (b x (L x y z)) x (b (L x u w) v5)) (b (a (b (b x (L x y z)) (1:X)) (b x (1:X)) (b (b (L x u w) v5) (1:X))) (L (b x (L x y z)) (b x (L x y z)) (a (b (L x u w) v5) x x))) (Eq.symm (e17354 x y z u w v5)) (e20314 (b x (L x y z)) x (b (L x u w) v5))))
theorem e20716 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a (b (L x y z) x) (b x (1:X)) (b (b (L x u w) v5) (1:X))) (L (b x (L x y z)) (b x (L x y z)) (a (b (L x u w) v5) x x))) = (L (b x (L x y z)) x v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a j (b x (1:X)) (b (b (L x u w) v5) (1:X))) (L (b x (L x y z)) (b x (L x y z)) (a (b (L x u w) v5) x x)))) (e5925 x y z))) (e20715 x y z u w v5))
theorem e20717 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a (a x x (b (b (L x y z) u) (1:X))) w v5) (L (b x (L x w v5)) (b x (L x w v5)) (a (b (L x y z) u) x x))) = (L (b x (L x w v5)) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L (b x (L x w v5)) (b x (L x w v5)) (a (b (L x y z) u) x x)))) (e20714 x w v5 (b (b (L x y z) u) (1:X))))) (e20716 x w v5 y z u))
theorem e20718 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a (a (b (L x y z) u) x x) w v5) (L (b x (L x w v5)) (b x (L x w v5)) (a (b (L x y z) u) x x))) = (L (b x (L x w v5)) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a j w v5) (L (b x (L x w v5)) (b x (L x w v5)) (a (b (L x y z) u) x x)))) (e17488 x (b (L x y z) u)))) (e20717 x y z u w v5))
theorem e20719 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a (a x y y) z u) (L (b y (L y z u)) (b y (L y z u)) (a (b (L y w v5) x) y y))) = (L (b y (L y z u)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a j z u) (L (b y (L y z u)) (b y (L y z u)) (a (b (L y w v5) x) y y)))) (e20562 y w v5 x))) (e20718 y w v5 x z u))
theorem e20720 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (a x y y) z u) (L (b y (L y z u)) (b y (L y z u)) (a x y y))) = (L (b y (L y z u)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (a x y y) z u) (L (b y (L y z u)) (b y (L y z u)) j))) (e20562 y (1:X) (1:X) x))) (e20719 x y z u (1:X) (1:X)))
theorem e20721 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (a x y y) z u) (L (b y (L y z u)) (a (L y z u) y y) x)) = (L (b y (L y z u)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (a x y y) z u) j)) (e20561 y (L y z u) x))) (e20720 x y z u))
theorem e20722 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (a x y y) z u) (L (b y (L y z u)) (1:X) x)) = (L (b y (L y z u)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (a x y y) z u) (L (b y (L y z u)) j x))) (e20560 y z u y))) (e20721 x y z u))
theorem e20723 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (a x y y) z u) (b y (L y z u))) = (L (b y (L y z u)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (a x y y) z u) j)) (e2343 (b y (L y z u)) x))) (e20722 x y z u))
theorem e20724 [Identities X] [FlexibleAll X] (x y z u : X) : ((a (a x x y) z u)*(b x (L x z u))) = (L (b x (L x z u)) x y) :=
  (e12526 ((a (a x x y) z u)*(b x (L x z u))) (b (a (a y x x) z u) (b x (L x z u))) (L (b x (L x z u)) x y) (Eq.symm (e20285 y x z u (b x (L x z u)))) (e20723 y x z u))
theorem e20725 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((a y z z)*u)) = (x*(u*(a y z z))) :=
  (e636 ((a y z z)*u) (u*(a y z z)) x (e17799 y z u))
theorem e20726 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y y)*((L (T (b (a x y y) (1:X)) z) u w)*v5)) = ((L (T (a y y x) z) u w)*((a x y y)*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (T j z) u w)*((a x y y)*v5))) (e17490 x y))) (e17256 (a x y y) z u w v5)))
theorem e20727 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y y)*((L (T (b (a x y y) (1:X)) z) u w)*v5)) = ((L (a y y x) u w)*((a x y y)*v5)) :=
  (Eq.trans (e20726 x y z u w v5) (congrArg (fun j : X => ((L j u w)*((a x y y)*v5))) (e17208 y x z)))
theorem e20728 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y y)*((L (T (b (a x y y) (1:X)) z) u w)*v5)) = ((a y y (L x u w))*((a x y y)*v5)) :=
  (Eq.trans (e20727 x y z u w v5) (congrArg (fun j : X => (j*((a x y y)*v5))) (Eq.symm (e17590 y x u w))))
theorem e20729 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y y)*((L (T (a y y x) z) u w)*v5)) = ((a y y (L x u w))*((a x y y)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*((L (T j z) u w)*v5))) (e17490 x y))) (e20728 x y z u w v5))
theorem e20730 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x x (L y z u))*((a y x x)*w)) = ((a y x x)*((L (a x x y) z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a y x x)*((L j z u)*w))) (e14 (a x x y)))) (e20729 y x (a x x y) z u w)))
theorem e20731 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x x (L y z u))*((a y x x)*w)) = ((a y x x)*((a x x (L y z u))*w)) :=
  (Eq.trans (e20730 x y z u w) (congrArg (fun j : X => ((a y x x)*(j*w))) (Eq.symm (e17590 x y z u))))
theorem e20732 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x x (L y z u))*(w*(a y x x))) = ((a y x x)*((a x x (L y z u))*w)) :=
  (e12526 ((a x x (L y z u))*(w*(a y x x))) ((a x x (L y z u))*((a y x x)*w)) ((a y x x)*((a x x (L y z u))*w)) (Eq.symm (e20725 (a x x (L y z u)) y x w)) (e20731 x y z u w))
theorem e20733 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x (L y z u))*(a y x x)) = (a (a x x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y x x))) (Eq.symm (e20124 x y z u)))) (e20176 x y z u))
theorem e20734 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (a x y (b (x*y) (1:X))) (1:X))*((L (a x y (b (x*y) (1:X))) z u)*w)) = (((a y y (L x z u))*(a x y y))*w) :=
  (Eq.symm (e12581 w ((a y y (L x z u))*(a x y y)) ((b (a x y (b (x*y) (1:X))) (1:X))*((L (a x y (b (x*y) (1:X))) z u)*w)) (e20240 w y x z u)))
theorem e20735 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (a x x y) (1:X))*((L (a y x (b (y*x) (1:X))) z u)*w)) = (((a x x (L y z u))*(a y x x))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*((L (a y x (b (y*x) (1:X))) z u)*w))) (e19846 y x))) (e20734 y x z u w))
theorem e20736 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y y)*((L (a x y (b (x*y) (1:X))) z u)*w)) = (((a y y (L x z u))*(a x y y))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((L (a x y (b (x*y) (1:X))) z u)*w))) (e17489 y x))) (e20735 y x z u w))
theorem e20737 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x (L y z u))*(a y x x))*w) = ((a y x x)*((L (a x x y) z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a y x x)*((L j z u)*w))) (e19846 y x))) (e20736 y x z u w)))
theorem e20738 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x (L y z u))*(a y x x))*w) = ((a y x x)*((a x x (L y z u))*w)) :=
  (Eq.trans (e20737 x y z u w) (congrArg (fun j : X => ((a y x x)*(j*w))) (Eq.symm (e17590 x y z u))))
theorem e20739 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y y)*((a y y (L x z u))*w)) = ((a (a y y x) z u)*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e20733 y x z u))) (e20738 y x z u w)))
theorem e20740 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x x (L y z u))*(w*(a y x x))) = ((a (a x x y) z u)*w) :=
  (e12526 ((a x x (L y z u))*(w*(a y x x))) ((a y x x)*((a x x (L y z u))*w)) ((a (a x x y) z u)*w) (e20732 x y z u w) (e20739 y x z u w))
theorem e20741 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a z u (L u y x))) = (x*(y*(a z u u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e18017 z y x u))) (e17720 x y z u))
theorem e20742 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x y z)*u)*(a w x x)) = ((a x y z)*(u*(a w x x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((a x y z)*u)*(a w x j))) (e19204 x u y z))) (e20741 (a x y z) u w x))
theorem e20743 [Identities X] (x y z : X) : (L x y z) = (b (y*z) (z*((T y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e9 (T y z) x))) (e12753 y z ((T y z)*x)))
theorem e20744 [Identities X] (x y z u : X) : ((x*y)*(L z x y)) = u → (y*((T x y)*z)) = u :=
  fun h1 => (e12609 (x*y) (y*((T x y)*z)) u (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e20743 z x y))) h1))
theorem e20745 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a (L z x y) u u)) = w → (y*((T x y)*(a z u u))) = w :=
  fun h1 => (e20744 x y (a z u u) w (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e17719 z x y u))) h1))
theorem e20746 [Identities X] [FlexibleAll X] (x y z : X) : (T (T (x*y) (b z (1:X))) (L z x y)) = (x*y) :=
  (Eq.symm (e12439 (x*y) (L (x*y) x (K y z)) (T (T (x*y) (b z (1:X))) (L z x y)) (Eq.symm (e19710 x y z)) (e20476 (x*y) z x y)))
theorem e20747 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T (x*y) (b z (1:X))) (L z x y)) = (b (R u x y) ((u*x)*y)) :=
  (Eq.symm (e12439 (b (R u x y) ((u*x)*y)) (x*y) (T (T (x*y) (b z (1:X))) (L z x y)) (e809 u x y) (e20746 x y z)))
theorem e20748 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T (x*y) (b z (1:X))) (R z x y)) = (b (R u x y) ((u*x)*y)) :=
  (e12526 (T (T (x*y) (b z (1:X))) (R z x y)) (T (T (x*y) (b z (1:X))) (L z x y)) (b (R u x y) ((u*x)*y)) (e10247 (T (x*y) (b z (1:X))) z x y) (e20747 x y z u))
theorem e20749 [Identities X] [FlexibleAll X] (x y z : X) : ((T (x*y) (b z (1:X)))*(R z x y)) = ((z*x)*y) :=
  (e12745 (T (x*y) (b z (1:X))) (R z x y) ((z*x)*y) (e20748 x y z z))
theorem e20750 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (x*y) (b (a z u u) (1:X)))*(R (a z u u) x y)) = ((x*(a z u u))*y) :=
  (Eq.trans (e20749 x y (a z u u)) (congrArg (fun j : X => (j*y)) (e17799 z u x)))
theorem e20751 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (x*y) (a z z u))*(R (a u z z) x y)) = ((x*(a u z z))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (a u z z) x y))) (e16665 (x*y) u z z))) (e20750 x y u z))
theorem e20752 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(R (a z u u) x y)) = ((x*(a z u u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (a z u u) x y))) (e17408 (x*y) u z))) (e20751 x y u z))
theorem e20753 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a (R z x y) u u)) = ((x*(a z u u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e18600 z x y u)))) (e20752 x y z u))
theorem e20754 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a (L z x y) u u)) = ((x*(a z u u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e18596 z x y u))) (e20753 x y z u))
theorem e20755 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((T y x)*(a z u u))) = ((y*(a z u u))*x) :=
  (e20745 y x z u ((y*(a z u u))*x) (e20754 y x z u))
theorem e20756 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((a y z z)*(T u x))) = ((u*(a y z z))*x) :=
  (e12526 (x*((a y z z)*(T u x))) (x*((T u x)*(a y z z))) ((u*(a y z z))*x) (e20725 x y z (T u x)) (e20755 x u y z))
theorem e20757 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(a y z z)) u) = ((a y z z)*(T x u)) :=
  (e25 u ((a y z z)*(T x u)) (x*(a y z z)) (e20756 u y z x))
theorem e20758 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*(a y z z)) u)*(x*(a y z z))) = (u*(K x (b u (x*(a y z z))))) :=
  (Eq.symm (e16752 (x*(a y z z)) u x ((b (x*(a y z z)) u)*(x*(a y z z))) (e18606 x y z (b (x*(a y z z)) u))))
theorem e20759 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*(a y z z)) u)*(x*(a y z z))) = (u*(K x (b u (a y z z)))) :=
  (Eq.trans (e20758 x y z u) (congrArg (fun j : X => (u*j)) (e15801 x u (a y z z))))
theorem e20760 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (b x (a z u u)))) = (T x y) :=
  (Eq.symm (e12526 (T x y) ((b (y*(a z u u)) x)*(y*(a z u u))) (x*(K y (b x (a z u u)))) (Eq.symm (e19881 y z u x)) (e20759 y z u x)))
theorem e20761 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((a x x y)*z) u) = ((a x x y)*(T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*j)) (e20760 z u y x))) (e20270 x y z u)))
theorem e20762 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y y)*(T ((a y y (L x z u))*w) v5)) = ((a (a y y x) z u)*(T w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*j)) (Eq.symm (e20761 y (L x z u) w v5)))) (e20739 x y z u (T w v5)))
theorem e20763 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (((a x x (L y z u))*w)*(a y x x)) v5) = ((a (a x x y) z u)*(T w v5)) :=
  (e12526 (T (((a x x (L y z u))*w)*(a y x x)) v5) ((a y x x)*(T ((a x x (L y z u))*w) v5)) ((a (a x x y) z u)*(T w v5)) (e20757 ((a x x (L y z u))*w) y x v5) (e20762 y x z u w v5))
theorem e20764 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((a x x (L y z u))*(w*(a y x x))) v5) = ((a (a x x y) z u)*(T w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j v5)) (e20742 x x (L y z u) w y))) (e20763 x y z u w v5))
theorem e20765 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T ((a (a x x y) z u)*w) v5) = ((a (a x x y) z u)*(T w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j v5)) (e20740 x y z u w))) (e20764 x y z u w v5))
theorem e20766 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*(K x (L y z (L u w v5)))) = (T x (L y (L z w v5) u)) :=
  (Eq.symm (Eq.trans (e2349 x (L y (L z w v5) u)) (congrArg (fun j : X => (x*j)) (e19804 x y z w v5 u))))
theorem e20767 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (L y (L z u w) v5)) = (T x (L y z (L v5 u w))) :=
  (Eq.symm (e12992 x (L y z (L v5 u w)) (T x (L y (L z u w) v5)) (e20766 x y z v5 u w)))
theorem e20768 [Identities X] (x y z u : X) : (T x (L y (b y z) u)) = (x*(K x (L y z u))) :=
  (Eq.trans (e2349 x (L y (b y z) u)) (congrArg (fun j : X => (x*j)) (e15506 x y z u)))
theorem e20769 [Identities X] (x y z u : X) : (T x (L y (b y z) u)) = (T x (L y z u)) :=
  (Eq.symm (e12439 (T x (L y z u)) (x*(K x (L y z u))) (T x (L y (b y z) u)) (e2349 x (L y z u)) (e20768 x y z u)))
theorem e20770 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (L x y z)) u) = (b (a (a u x x) y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e19127 u x y z))) (e18986 u x y z)))
theorem e20771 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (L x y z)) u) = ((a (a x x u) y z)*(1:X)) :=
  (Eq.symm (e12439 ((a (a x x u) y z)*(1:X)) (b (a (a u x x) y z) (1:X)) (a x (b x (L x y z)) u) (Eq.symm (e20285 u x y z (1:X))) (e20770 x y z u)))
theorem e20772 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (L x y z)) u) = (a (a x x u) y z) :=
  (Eq.symm (e12439 (a (a x x u) y z) ((a (a x x u) y z)*(1:X)) (a x (b x (L x y z)) u) (Eq.symm (e11 (a (a x x u) y z))) (e20771 x y z u)))
theorem e20773 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*((b x (L x y z))*u)) (((b x (L x y z))*x)*u)) = (a (b x (L x y z)) x u) :=
  (Eq.symm (Eq.trans (e267 (b x (L x y z)) x u) (congrArg (fun j : X => (b j (((b x (L x y z))*x)*u))) (e18276 x y z u))))
theorem e20774 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*((b x (L x y z))*u)) ((L x y z)*u)) = (a (b x (L x y z)) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((b x (L x y z))*u)) (j*u))) (e6688 x y z))) (e20773 x y z u))
theorem e20775 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (L x y z)) x u) = (a x (b x (L x y z)) u) :=
  (Eq.symm (e17037 x (L x y z) u (a (b x (L x y z)) x u) (e20774 x y z u)))
theorem e20776 [Identities X] [FlexibleAll X] (x y z u w : X) : (a ((b x (L x y z))*u) w (a x (b x (L x y z)) u)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a ((b x (L x y z))*u) w j)) (e20775 x y z u))) (e19455 (b x (L x y z)) u w x))
theorem e20777 [Identities X] [FlexibleAll X] (x y z u : X) : (s (R (T x y) z u) y) = (b y (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (Eq.symm (e55 x y z u)))) (e12875 (R x z u) y))

end AimBound.Cert
