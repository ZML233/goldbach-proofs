import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq038

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is mbol_KK_to_aK1@1:697. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e21305 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x (b x (1:X)) y) z) = (b (b y (s y (b x (1:X)))) z) :=
  (e12754 (L x (b x (1:X)) y) (b y (s y (b x (1:X)))) z (e16996 x y))
theorem e21306 [Identities X] [FlexibleAll X] (x y : X) : (s (b x y) y) = (b (y*x) y) :=
  (Eq.symm (e12439 (b (y*x) y) (b y (s y x)) (s (b x y) y) (e12760 y x) (e13024 x y)))
theorem e21307 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(b x (s x y))) = x :=
  (e12642 (x*y) x (b x (s x y)) (e12760 x y))
theorem e21308 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) x) = z → (b x (s x y)) = z :=
  fun h1 => (Eq.symm (e12498 (x*y) (b x (s x y)) z (Eq.trans (congrArg (fun j : X => (b (x*y) j)) (e21307 x y)) h1)))
theorem e21309 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x y) y) = z → (b y (s y x)) = z :=
  fun h1 => (e21308 y x z (Eq.trans (Eq.symm (e21306 x y)) h1))
theorem e21310 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x (b y (1:X))) (b z (1:X))) = (b (b z (s y (b x (1:X)))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b z j) (1:X))) (e13114 x y))) (e13114 z (b x (b y (1:X))))))
theorem e21311 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x (b y (1:X)))) (1:X)) = (b (b x (1:X)) (s (b x (1:X)) y)) :=
  (Eq.symm (e21309 y (b x (1:X)) (b (b x (s x (b y (1:X)))) (1:X)) (e21310 y x x)))
theorem e21312 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (b (b y (s y (b x (1:X)))) (1:X))) = (b (b y (s y (b x (1:X)))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b y (s y (b x (1:X)))) j)) (e12437 x))) (e18754 y (b x (1:X)))))
theorem e21313 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (b (b y (1:X)) (s (b y (1:X)) x))) = (b (b y (s y (b x (1:X)))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e21311 y x))) (e21312 x y))
theorem e21314 [Identities X] [FlexibleAll X] (x y : X) : (L (b (s x y) (1:X)) (s x y) x) = (s y x) :=
  (e12425 x (L (b (s x y) (1:X)) (s x y) x) (s x (s x y)) (s y x) (e13250 x (s x y)) (Eq.symm (e13231 x y)))
theorem e21315 [Identities X] [FlexibleAll X] (x y : X) : (b (b (s x y) (1:X)) (L (b (s x y) (1:X)) (s x y) x)) = ((s x y)*(s y x)) :=
  (Eq.trans (e12872 (s x y) (s x y) x) (congrArg (fun j : X => ((s x y)*j)) (e21314 x y)))
theorem e21316 [Identities X] [FlexibleAll X] (x y : X) : (b (b (s x y) (1:X)) (s y x)) = ((s x y)*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s x y) (1:X)) j)) (e21314 x y))) (e21315 x y))
theorem e21317 [Identities X] [FlexibleAll X] (x y : X) : ((s (x*y) y)*(s y (x*y))) = (b (b x (1:X)) (s y (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (1:X)) (s y (x*y)))) (e15 x y))) (e21316 (x*y) y)))
theorem e21318 [Identities X] [FlexibleAll X] (x y : X) : ((s (x*y) y)*(s y (x*y))) = (b (b x (1:X)) (b y (s y x))) :=
  (Eq.trans (e21317 x y) (congrArg (fun j : X => (b (b x (1:X)) j)) (e12881 y x)))
theorem e21319 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (b y (s y x))) = (x*(s y (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y (x*y)))) (e15 x y))) (e21318 x y)))
theorem e21320 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (b y (s y x))) = (x*(b y (s y x))) :=
  (Eq.trans (e21319 x y) (congrArg (fun j : X => (x*j)) (e12881 y x)))
theorem e21321 [Identities X] [FlexibleAll X] (x y : X) : (x*(b (b y (1:X)) (s (b y (1:X)) x))) = (b (b y (s y (b x (1:X)))) x) :=
  (Eq.symm (e12526 (b (b y (s y (b x (1:X)))) x) (b (b x (1:X)) (b (b y (1:X)) (s (b y (1:X)) x))) (x*(b (b y (1:X)) (s (b y (1:X)) x))) (Eq.symm (e21313 x y)) (e21320 x (b y (1:X)))))
theorem e21322 [Identities X] [FlexibleAll X] (x y z : X) : (s ((s x y)*z) x) = (s x ((s x z)*y)) :=
  (Eq.symm (e21049 ((s x z)*y) (x*(b ((s x y)*z) x)) (s ((s x y)*z) x) x (Eq.symm (e21059 x y z)) (e12763 ((s x y)*z) x)))
theorem e21323 [Identities X] (x y : X) : (s ((s x y)*(y*x)) ((s x y)*y)) = (L ((s x y)*y) y (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((s x y)*(y*j)) ((s x y)*y))) (e17 x y))) (e19178 (s x y) y))
theorem e21324 [Identities X] (x y : X) : (L ((s x y)*y) y (s x y)) = (s ((s x y)*(y*x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((s x y)*(y*x)) j)) (e17 x y))) (e21323 x y)))
theorem e21325 [Identities X] [FlexibleAll X] (x y : X) : (L ((s x y)*y) y (s x y)) = (s x ((s x (y*x))*y)) :=
  (Eq.symm (e12439 (s x ((s x (y*x))*y)) (s ((s x y)*(y*x)) x) (L ((s x y)*y) y (s x y)) (Eq.symm (e21322 x y (y*x))) (e21324 x y)))
theorem e21326 [Identities X] [FlexibleAll X] (x y : X) : (L ((s x y)*y) y (s x y)) = (s x ((b x (s x y))*y)) :=
  (Eq.trans (e21325 x y) (congrArg (fun j : X => (s x (j*y))) (e12881 x y)))
theorem e21327 [Identities X] [FlexibleAll X] (x y : X) : (s x ((b x (s x y))*y)) = (L x y (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (s x y))) (e17 x y))) (e21326 x y)))
theorem e21328 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (s x y)) x) = ((b x (s x y))*y) :=
  (e12519 x ((b x (s x y))*y) (L x y (s x y)) (e21327 x y))
theorem e21329 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (s x y)) x) = (y*(b x (s x y))) :=
  (Eq.symm (e12439 (y*(b x (s x y))) ((b x (s x y))*y) (b (L x y (s x y)) x) (Eq.symm (e13031 x y)) (e21328 x y)))
theorem e21330 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (b y x)) x) = (y*(b x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e12552 x y x))) (e21329 x y))
theorem e21331 [Identities X] [FlexibleAll X] (x y : X) : (s x (y*(b x (s x y)))) = (L x y (b y x)) :=
  (e12495 (L x y (b y x)) x (y*(b x (s x y))) (e21330 x y))
theorem e21332 (x y z : X) : ((s x y)*z) = x → y = z :=
  fun h1 => (e24 (s x y) y z (Eq.trans (e17 x y) (Eq.symm h1)))
theorem e21333 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b y x))*z) = x → (y*(b x (s x y))) = z :=
  fun h1 => (e21332 x (y*(b x (s x y))) z (Eq.trans (congrArg (fun j : X => (j*z)) (e21331 x y)) h1))
theorem e21334 (x y : X) : (b (x*((b x (1:X))*y)) y) = (a x (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (e267 x (b x (1:X)) y) (congrArg (fun j : X => (b (x*((b x (1:X))*y)) j)) (e2072 x y))))
theorem e21335 (x y : X) : (b (L x (b y (1:X)) y) x) = (a y (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e246 y x))) (e21334 y x))
theorem e21336 (x y : X) : ((L x (b y (1:X)) y)*(a y (b y (1:X)) x)) = x :=
  (e12642 (L x (b y (1:X)) y) x (a y (b y (1:X)) x) (e21335 x y))
theorem e21337 [Identities X] [FlexibleAll X] (x y : X) : ((L x y (b y (1:X)))*(a y (b y (1:X)) x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y (b y (1:X)) x))) (e16716 x y))) (e21336 x y))
theorem e21338 [Identities X] [FlexibleAll X] (x y : X) : ((L x y (b y x))*(a y (b y (1:X)) x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y (b y (1:X)) x))) (e19834 x y))) (e21337 x y))
theorem e21339 [Identities X] [FlexibleAll X] (x y : X) : (x*(b y (s y x))) = (a x (b x (1:X)) y) :=
  (e21333 y x (a x (b x (1:X)) y) (e21338 y x))
theorem e21340 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x (b y (1:X)))) y) = (a y (b y (1:X)) (b x (1:X))) :=
  (e12526 (b (b x (s x (b y (1:X)))) y) (y*(b (b x (1:X)) (s (b x (1:X)) y))) (a y (b y (1:X)) (b x (1:X))) (Eq.symm (e21321 y x)) (e21339 y (b x (1:X))))
theorem e21341 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x (b y (1:X)))) y) = (a x y (b y (1:X))) :=
  (Eq.symm (e12439 (a x y (b y (1:X))) (a y (b y (1:X)) (b x (1:X))) (b (b x (s x (b y (1:X)))) y) (Eq.symm (e17186 y x)) (e21340 x y)))
theorem e21342 [Identities X] [FlexibleAll X] (x y : X) : (b (L x (b x (1:X)) y) x) = (a y x (b x (1:X))) :=
  (e12526 (b (L x (b x (1:X)) y) x) (b (b y (s y (b x (1:X)))) x) (a y x (b x (1:X))) (e21305 x y x) (e21341 y x))
theorem e21343 [Identities X] [FlexibleAll X] (x y z : X) : (b (R (L x (b x (1:X)) y) (a y x (b x (1:X))) z) (x*z)) = ((b (L x (b x (1:X)) y) x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (L x (b x (1:X)) y) j z) (x*z))) (e21342 x y))) (e3411 (L x (b x (1:X)) y) x z))
theorem e21344 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (R x (a y x (b x (1:X))) z) (b x (1:X)) y) (x*z)) = ((b (L x (b x (1:X)) y) x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*z))) (e168 x (b x (1:X)) y (a y x (b x (1:X))) z))) (e21343 x y z))
theorem e21345 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (R x (a y x (b x (1:X))) z) (b x (1:X)) y) (x*z)) = ((a y x (b x (1:X)))*z) :=
  (Eq.trans (e21344 x y z) (congrArg (fun j : X => (j*z)) (e21342 x y)))
theorem e21346 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (R x (a y x (b x (1:X))) (b x z)) (b x (1:X)) y) z) = ((a y x (b x (1:X)))*(b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (R x (a y x (b x (1:X))) (b x z)) (b x (1:X)) y) j)) (e3 x z))) (e21345 x y (b x z)))
theorem e21347 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y (b y (1:X)))*(b y z)) = (b (L y (b y (1:X)) x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j (b y (1:X)) x) z)) (e21304 y x (b y z)))) (e21346 y x z)))
theorem e21348 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x (b x (1:X)) (b y (1:X))) z) = ((a y x x)*(b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e21302 y x))) (e21347 (b y (1:X)) x z)))
theorem e21349 [Identities X] [FlexibleAll X] (x y z : X) : ((L x (b x (1:X)) (b y (1:X)))*z) = (x*(b (a y x x) z)) :=
  (e21300 (L x (b x (1:X)) (b y (1:X))) (x*(b (a y x x) z)) (a y x x) x z (e21348 x y (x*(b (a y x x) z))))
theorem e21350 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (a y x x) z)) = ((L x x y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e17326 x y))) (e21349 x y z)))
theorem e21351 [Identities X] [FlexibleAll X] (x y z : X) : ((s x y)*(L y y z)) = (b (a z y y) x) :=
  (e12425 y ((s x y)*(L y y z)) ((L y y z)*x) (b (a z y y) x) (e21299 y x z) (e21350 y z x))
theorem e21352 [Identities X] (x y z u w : X) : (b x (y*(L z u w))) = z → ((s y z)*(L z u w)) = x :=
  fun h1 => (e12494 ((s y z)*(L z u w)) (y*(L z u w)) x (Eq.trans (e3599 y z u w) (Eq.symm h1)))
theorem e21353 [Identities X] [FlexibleAll X] (x y z : X) : (L (T x (a x x y)) (a x x y) z) = (b (z*(a x x y)) (z*(L x x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (z*(a x x y)) (z*j))) (e17217 x y))) (e151 z (a x x y) x)))
theorem e21354 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a y y z)) (x*(L y y z))) = (L y (a y y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a y y z) x)) (e17158 y y z))) (e21353 y z x)))
theorem e21355 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a y y z)) (x*(L y y z))) = y :=
  (e12526 (b (x*(a y y z)) (x*(L y y z))) (L y (a y y z) x) y (e21354 x y z) (e17814 y z x))
theorem e21356 [Identities X] [FlexibleAll X] (x y z : X) : ((s x y)*(L y y z)) = (x*(a y y z)) :=
  (e21352 (x*(a y y z)) x y y z (e21355 x y z))
theorem e21357 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b (a y z z) x)) = (a z z y) :=
  (e12977 (b (a y z z) x) ((s x z)*(L z z y)) x (a z z y) (Eq.symm (e21351 x z y)) (Eq.symm (e21356 x z y)))
theorem e21358 [Identities X] (x y z : X) : (s (x*(y*(s z y))) (s z y)) = (s (x*z) (b y z)) :=
  (e12962 (x*(y*(s z y))) ((x*z)*(K y (b y z))) (s (x*z) (b y z)) (s z y) (Eq.symm (e4200 x z y)) (e9625 (x*z) y z))
theorem e21359 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*(y*(s z y))) (s z y)) (x*y)) = (a x y (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (Eq.symm (e21358 x y z)))) (e18974 x z y))
theorem e21360 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (s z y)) = (a x y (b y z)) :=
  (e17497 x y (s z y) (a x y (b y z)) (e21359 x y z))
theorem e21361 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (s y z))) = (a x y (b y (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e13024 z y))) (e21360 x y (b z y)))
theorem e21362 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s x y)*(R y x z))) = u → (a (R y x z) x z) = u :=
  fun h1 => (Eq.symm (e12498 x (a (R y x z) x z) u (Eq.trans (congrArg (fun j : X => (b x j)) (Eq.symm (e19470 x y z))) h1)))
theorem e21363 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (s y z)) = (a x y (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12746 y z))) (e19175 x y (s y z))))
theorem e21364 [Identities X] [FlexibleAll X] (x y : X) : (s (x*y) x) = (s x (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e12761 x y))) (e12922 x (x*y))))
theorem e21365 [Identities X] [FlexibleAll X] (x y : X) : (s (x*(b y x)) x) = (s x y) :=
  (Eq.trans (e21364 x (b y x)) (congrArg (fun j : X => (s x j)) (e165 x y)))
theorem e21366 [Identities X] [FlexibleAll X] (x y : X) : ((s x y)*x) = (x*(b y x)) :=
  (e12802 (x*(b y x)) x (s x y) (e21365 x y))
theorem e21367 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(b y x)) x) = z → (s x y) = z :=
  fun h1 => (Eq.symm (e13326 (s x y) x z (Eq.trans (congrArg (fun j : X => (s j x)) (e21366 x y)) h1)))
theorem e21368 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((s x y)*z) x) = u → (s x ((s x z)*y)) = u :=
  fun h1 => (e21367 x ((s x z)*y) u (Eq.trans (congrArg (fun j : X => (s j x)) (e21059 x z y)) h1))
theorem e21369 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L x y z) = (R x y z) :=
  (e12612 (L x y z) (y*z) ((x*y)*z) (R x y z) (e21170 x y z) (e72 x y z))
theorem e21370 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((L x y z)*(R (b (L x y z) (1:X)) u w)) = (R (x*(R (b x (1:X)) u w)) y z) :=
  (Eq.symm (e12439 (R (x*(R (b x (1:X)) u w)) y z) (L (x*(R (b x (1:X)) u w)) y z) ((L x y z)*(R (b (L x y z) (1:X)) u w)) (e21171 (x*(R (b x (1:X)) u w)) y z) (e288 x y z u w)))
theorem e21371 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((L (b x (1:X)) y z)*(R (b (L (b x (1:X)) y z) (1:X)) u w)) = (R (b x (R x u w)) y z) :=
  (Eq.trans (e21370 (b x (1:X)) y z u w) (congrArg (fun j : X => (R j y z)) (e1368 x u w)))
theorem e21372 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (1:X)) x y)*(R (b (L (b x (1:X)) x (b x y)) (1:X)) z u)) = (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) z u)) x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (L (b x (1:X)) x (b x y)) (1:X)) z u))) (e12720 x y))) (e288 (b x (1:X)) x (b x y) z u))
theorem e21373 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (1:X)) x y)*(R (b (L (b x (1:X)) x y) (1:X)) z u)) = (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) z u)) x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) x y)*(R (b j (1:X)) z u))) (e12720 x y))) (e21372 x y z u))
theorem e21374 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) x (b x u)) = (R (b x (R x y z)) x u) :=
  (Eq.symm (e12526 (R (b x (R x y z)) x u) ((L (b x (1:X)) x u)*(R (b (L (b x (1:X)) x u) (1:X)) y z)) (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) x (b x u)) (Eq.symm (e21371 x x u y z)) (e21373 x u y z)))
theorem e21375 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) x (b x u)) = (L (b x (R x y z)) x u) :=
  (Eq.symm (e12439 (L (b x (R x y z)) x u) (R (b x (R x y z)) x u) (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) x (b x u)) (e21369 (b x (R x y z)) x u) (e21374 x y z u)))
theorem e21376 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b x (R x y z)) x (b x u)) = (L (b x (R x y z)) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (b x u))) (e1368 x y z))) (e21375 x y z u))
theorem e21377 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L (b x (R x y z)) x u)*u) = (T ((s u x)*(R x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e21376 x y z u))) (e19213 x (R x y z) u))
theorem e21378 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((L x y (b y z))*z) = ((x*y)*(b y z)) :=
  (e12527 (L x y (b y z)) y z ((x*y)*(b y z)) (e21170 x y (b y z)))
theorem e21379 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L (b x (R x y z)) x u)*u) = (((b x (R x y z))*x)*(b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e21376 x y z u))) (e21378 (b x (R x y z)) x u))
theorem e21380 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L (b x (R x y z)) x u)*u) = ((R x y z)*(b x u)) :=
  (Eq.trans (e21379 x y z u) (congrArg (fun j : X => (j*(b x u))) (e4786 x y z)))
theorem e21381 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T ((s x y)*(R y z u)) x) = ((R y z u)*(b y x)) :=
  (e12526 (T ((s x y)*(R y z u)) x) ((L (b y (R y z u)) y x)*x) ((R y z u)*(b y x)) (Eq.symm (e21377 y z u x)) (e21380 y z u x))
theorem e21382 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s ((R x y z)*(b x u)) u) = (b u ((s u x)*(R x y z))) :=
  (e12962 ((R x y z)*(b x u)) (T ((s u x)*(R x y z)) u) (b u ((s u x)*(R x y z))) u (Eq.symm (e21381 u x y z)) (Eq.symm (e12473 ((s u x)*(R x y z)) u)))
theorem e21383 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (s ((s x y)*(R y x z)) x) = (b x ((s x y)*(R y x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e17371 y x z))) (e21382 y x z x))
theorem e21384 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (s x ((s x (R y x z))*y)) = (b x ((s x y)*(R y x z))) :=
  (e21368 x y (R y x z) (b x ((s x y)*(R y x z))) (e21383 x y z))
theorem e21385 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (x*(s y x)) z u) x) = (s x (R y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (Eq.symm (e1633 x y z u)))) (e12919 x (R y z u)))
theorem e21386 (x y z u : X) : ((s (x*y) z)*z) = (u*y) → u = x :=
  fun h1 => (e18 u y x (Eq.trans (Eq.symm h1) (Eq.symm (Eq.symm (e17 (x*y) z)))))
theorem e21387 (x y z u : X) : ((s x y)*y) = (z*u) → (s x u) = z :=
  fun h1 => (Eq.symm (e21386 (s x u) u y z (Eq.trans (congrArg (fun j : X => ((s j y)*y)) (e17 x u)) h1)))
theorem e21388 (x y z u w : X) : (((s (s x y) z)*z)*y) = (u*w) → (s x w) = u :=
  fun h1 => (e21387 x y u w (Eq.trans (congrArg (fun j : X => (j*y)) (Eq.symm (e17 (s x y) z))) h1))
theorem e21389 [Identities X] (x y z u : X) : ((s (s x y) (R y z u))*y) = (s x (R y z u)) :=
  (Eq.symm (e21388 x y (R y z u) ((s (s x y) (R y z u))*y) (R y z u) (e926 (s (s x y) (R y z u)) y z u)))
theorem e21390 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (s x y) x)*(R (b (s (s x y) x) (1:X)) z u)) = (s x ((s x (R (b (s x y) x) z u))*y)) :=
  (Eq.symm (e12439 (s x ((s x (R (b (s x y) x) z u))*y)) (s ((s x y)*(R (b (s x y) x) z u)) x) ((s (s x y) x)*(R (b (s (s x y) x) (1:X)) z u)) (Eq.symm (e21322 x y (R (b (s x y) x) z u))) (e1509 (s x y) x z u)))
theorem e21391 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (x*y))*(R (b (s (s x y) x) (1:X)) z u)) = (s x ((s x (R (b (s x y) x) z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (s (s x y) x) (1:X)) z u))) (e12923 x y))) (e21390 x y z u))
theorem e21392 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (x*y))*(R (b (s x (x*y)) (1:X)) z u)) = (s x ((s x (R (b (s x y) x) z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (x*y))*(R (b j (1:X)) z u))) (e12923 x y))) (e21391 x y z u))
theorem e21393 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(R (b x (x*y)) z u)) (x*y)) = (s x ((s x (R (b (s x y) x) z u))*y)) :=
  (e12526 (s (x*(R (b x (x*y)) z u)) (x*y)) ((s x (x*y))*(R (b (s x (x*y)) (1:X)) z u)) (s x ((s x (R (b (s x y) x) z u))*y)) (Eq.symm (e1509 x (x*y) z u)) (e21392 x y z u))
theorem e21394 [Identities X] [FlexibleAll X] (x y z u : X) : (s x ((s x (R (b (s x y) x) z u))*y)) = (s (x*(R y z u)) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(R j z u)) (x*y))) (e9 x y))) (e21393 x y z u)))
theorem e21395 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(R y z u)) (x*y)) = (s x ((s x (R y z u))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x ((s x (R j z u))*y))) (e97 x y))) (e21394 x y z u)))
theorem e21396 [Identities X] [FlexibleAll X] (x y z u : X) : (s (s x y) ((s (s x y) (R y z u))*y)) = (s ((s x y)*(R y z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((s x y)*(R y z u)) j)) (e17 x y))) (e21395 (s x y) y z u)))
theorem e21397 [Identities X] [FlexibleAll X] (x y z u : X) : (s (s x y) ((s (s x y) (R y z u))*y)) = (s x ((s x (R y z u))*y)) :=
  (Eq.symm (e12439 (s x ((s x (R y z u))*y)) (s ((s x y)*(R y z u)) x) (s (s x y) ((s (s x y) (R y z u))*y)) (Eq.symm (e21322 x y (R y z u))) (e21396 x y z u)))
theorem e21398 [Identities X] [FlexibleAll X] (x y z u : X) : (s (s x y) (s x (R y z u))) = (s x ((s x (R y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s x y) j)) (e21389 x y z u))) (e21397 x y z u))
theorem e21399 [Identities X] [FlexibleAll X] (x y z u : X) : (s (s x y) (b (R (x*(s y x)) z u) x)) = (s x ((s x (R y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s x y) j)) (Eq.symm (e21385 x y z u)))) (e21398 x y z u))
theorem e21400 [Identities X] (x y z u : X) : (s x (R (b y x) z u)) = (b (R (s x y) z u) x) :=
  (e12495 (b (R (s x y) z u) x) x (R (b y x) z u) (e6663 x y z u))
theorem e21401 (x y z u w : X) : (((s x y)*y)*(b x z)) = (u*w) → (s z w) = u :=
  fun h1 => (e699 x z u w (Eq.trans (Eq.symm (e21 x y (b x z))) h1))
theorem e21402 [Identities X] (x y z u : X) : ((s x (R (b x y) z u))*(b x y)) = (s y (R (b x y) z u)) :=
  (Eq.symm (e21401 x (R (b x y) z u) y ((s x (R (b x y) z u))*(b x y)) (R (b x y) z u) (e926 (s x (R (b x y) z u)) (b x y) z u)))
theorem e21403 [Identities X] (x y z u : X) : ((s x (R (b x y) z u))*(b x y)) = (b (R (s y x) z u) y) :=
  (Eq.symm (e12439 (b (R (s y x) z u) y) (s y (R (b x y) z u)) ((s x (R (b x y) z u))*(b x y)) (Eq.symm (e21400 y x z u)) (e21402 x y z u)))
theorem e21404 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(b y x))*z) x) = u → (s x ((s x z)*(b x y))) = u :=
  fun h1 => (e21368 x (b x y) z u (Eq.trans (congrArg (fun j : X => (s (j*z) x)) (e12762 x y)) h1))
theorem e21405 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(R (b y (b x y)) z u)) = ((x*(R (b x (1:X)) z u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(R j z u))) (e12765 x y))) (e551 x y z u))
theorem e21406 [Identities X] [FlexibleAll X] (x y z u : X) : (((s x y)*(R (b (s x y) (1:X)) z u))*x) = (((s x y)*x)*(R (b x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((s x y)*x)*(R (b x j) z u))) (e97 x y))) (e21405 (s x y) x z u)))
theorem e21407 [Identities X] [FlexibleAll X] (x y z u : X) : (((s x y)*(R (b (s x y) (1:X)) z u))*x) = ((x*(b y x))*(R (b x y) z u)) :=
  (Eq.trans (e21406 x y z u) (congrArg (fun j : X => (j*(R (b x y) z u))) (e21366 x y)))
theorem e21408 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(b y x))*(R (b x y) z u)) x) = ((s x y)*(R (b (s x y) (1:X)) z u)) :=
  (e19 ((s x y)*(R (b (s x y) (1:X)) z u)) x ((x*(b y x))*(R (b x y) z u)) (e21407 x y z u))
theorem e21409 [Identities X] [FlexibleAll X] (x y z u : X) : (s x ((s x (R (b x y) z u))*(b x y))) = ((s x y)*(R (b (s x y) (1:X)) z u)) :=
  (e21404 x y (R (b x y) z u) ((s x y)*(R (b (s x y) (1:X)) z u)) (e21408 x y z u))
theorem e21410 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(R (b (s x y) (1:X)) z u)) = (s x (b (R (s y x) z u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e21403 x y z u))) (e21409 x y z u)))
theorem e21411 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (b (s z u) (x*y))) x y) = (s z (b (R (s u z) x y) u)) :=
  (Eq.symm (e12439 (s z (b (R (s u z) x y) u)) ((s z u)*(R (b (s z u) (1:X)) x y)) (a (b (x*y) (b (s z u) (x*y))) x y) (Eq.symm (e21410 z u x y)) (e18731 x y (s z u))))
theorem e21412 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (b (s (s z u) z) (x*y))) x y) = (s (s z u) (b (R (z*(s u z)) x y) z)) :=
  (Eq.trans (e21411 x y (s z u) z) (congrArg (fun j : X => (s (s z u) (b (R j x y) z))) (e13231 z u)))
theorem e21413 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (b (s z (z*u)) (x*y))) x y) = (s (s z u) (b (R (z*(s u z)) x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (x*y) (b j (x*y))) x y)) (e12923 z u))) (e21412 x y z u))
theorem e21414 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (b (s z (z*u)) (x*y))) x y) = (s z ((s z (R u x y))*u)) :=
  (Eq.symm (e12439 (s z ((s z (R u x y))*u)) (s (s z u) (b (R (z*(s u z)) x y) z)) (a (b (x*y) (b (s z (z*u)) (x*y))) x y) (Eq.symm (e21399 z u x y)) (e21413 x y z u)))
theorem e21415 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b x (b (s y (y*z)) (x*u))) x u) = (s y ((s y (R z x u))*z)) :=
  (e21263 x u (b (s y (y*z)) (x*u)) (s y ((s y (R z x u))*z)) (e21414 x u y z))
theorem e21416 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x ((s x (R y z u))*y)) = (a u z (s x (x*y))) :=
  (e12526 (s x ((s x (R y z u))*y)) (a (b z (b (s x (x*y)) (z*u))) z u) (a u z (s x (x*y))) (Eq.symm (e21415 z x y u)) (e21291 z (s x (x*y)) u))
theorem e21417 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b x ((s x y)*(R y x z))) = (a z x (s x (x*y))) :=
  (e12526 (b x ((s x y)*(R y x z))) (s x ((s x (R y x z))*y)) (a z x (s x (x*y))) (Eq.symm (e21384 x y z)) (e21416 x y x z))
theorem e21418 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b x ((s x y)*(R y x z))) = (a z x (b (x*y) x)) :=
  (Eq.symm (e12439 (a z x (b (x*y) x)) (a z x (s x (x*y))) (b x ((s x y)*(R y x z))) (Eq.symm (e21363 z x (x*y))) (e21417 x y z)))
theorem e21419 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (R x y z) y z) = (a z y (b (y*x) y)) :=
  (e21362 y x z (a z y (b (y*x) y)) (e21418 y x z))
theorem e21420 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (R x y z) y z) = (a z y (b y (s y x))) :=
  (Eq.trans (e21419 x y z) (congrArg (fun j : X => (a z y j)) (e12760 y x)))
theorem e21421 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (R x y z) y z) = (a z y (b y (b x y))) :=
  (Eq.symm (e12439 (a z y (b y (b x y))) (a z y (b y (s y x))) (a (R x y z) y z) (Eq.symm (e21361 z y x)) (e21420 x y z)))
theorem e21422 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b y (b z y))) = (a z y x) :=
  (e12526 (a x y (b y (b z y))) (a (R z y x) y x) (a z y x) (Eq.symm (e21421 z y x)) (e20861 z y x))
theorem e21423 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (a x y y) z u) = (a u z (a y y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a u z j)) (e21357 z x y))) (e21422 u z (a x y y))))
theorem e21424 [Identities X] (x y z : X) : (b (x*y) ((y*x)*z)) = (b (K x y) z) :=
  (e12526 (b (x*y) ((y*x)*z)) (L (b (K x y) z) (K x y) (y*x)) (b (K x y) z) (Eq.symm (e8361 x y z)) (e5131 (b (K x y) z) x y))
theorem e21425 [Identities X] (x y z : X) : ((x*y)*((T y x)*z)) = ((y*x)*(y*z)) :=
  (e21070 ((T y x)*z) (b (K x y) (y*z)) (x*y) ((y*x)*(y*z)) (Eq.symm (e6598 x y z)) (e21424 x y (y*z)))
theorem e21426 [Identities X] (x y z : X) : (b (x*((T y x)*((T x y)*z))) ((x*y)*(x*z))) = (a x (T y x) ((T x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((T y x)*((T x y)*z))) j)) (e21425 y x z))) (e3394 x y ((T x y)*z)))
theorem e21427 [Identities X] (x y z : X) : (b (x*(y*(x*z))) ((x*y)*(x*z))) = (a x (T y x) ((T x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) ((x*y)*(x*z)))) (e4900 y x z))) (e21426 x y z))
theorem e21428 [Identities X] (x y z u : X) : (a x (T y x) ((T x y)*z)) = u → (a x y (x*z)) = u :=
  fun h1 => (e13324 x y (x*z) u (Eq.trans (e21427 x y z) h1))
theorem e21429 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y ((T x y)*z)) = u → (a x y (x*z)) = u :=
  fun h1 => (e21428 x y z u (Eq.trans (e14871 x y ((T x y)*z)) h1))
theorem e21430 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(b x z))) = (T x (z*y)) :=
  (Eq.symm (e12439 (T x (z*y)) (T x ((b x z)*y)) (T x (y*(b x z))) (Eq.symm (e17839 x z y)) (e21039 x y (b x z))))
theorem e21431 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(b x z))) = (T x (y*z)) :=
  (Eq.symm (e12439 (T x (y*z)) (T x (z*y)) (T x (y*(b x z))) (e21039 x y z) (e21430 x y z)))
theorem e21432 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(x*z))) = (T x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e9 x z))) (e21431 x y (x*z))))
theorem e21433 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(x*z))) = (T x (z*y)) :=
  (Eq.symm (e12439 (T x (z*y)) (T x (y*z)) (T x (y*(x*z))) (e21039 x z y) (e21432 x y z)))
theorem e21434 [Identities X] (x y z : X) : (T x y) = z → (b y (x*y)) = z :=
  fun h1 => (e12952 (x*y) y z (Eq.trans (congrArg (fun j : X => (T j y)) (e15 x y)) h1))
theorem e21435 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b (x*y) (z*(x*y))) = (T z (y*x)) :=
  (e21434 z (x*y) (T z (y*x)) (e21039 z x y))
theorem e21436 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (((x*y)*z)*(T x (y*z))) = (x*((x*y)*z)) :=
  (e21070 (T x (y*z)) (T x (z*(x*y))) ((x*y)*z) (x*((x*y)*z)) (Eq.symm (e21433 x z y)) (e21435 (x*y) z x))
theorem e21437 [Identities X] (x y z : X) : (s ((x*y)*z) (R (T x (y*z)) y z)) = (y*z) :=
  (e12962 ((x*y)*z) ((R x y z)*(y*z)) (y*z) (R (T x (y*z)) y z) (Eq.symm (e72 x y z)) (e56 (y*z) x y z))
theorem e21438 [Identities X] [FlexibleAll X] (x y z : X) : (((x*y)*z)*(R (T x (y*z)) y z)) = ((x*y)*(b y ((x*y)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*z)*j)) (e2020 y z x))) (e21279 (x*y) z y))
theorem e21439 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*z) ((s ((x*y)*z) (R (T x (y*z)) y z))*(T x (y*z)))) = (s ((x*y)*(b y ((x*y)*z))) (((x*y)*z)*(T x (y*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (((x*y)*z)*(T x (y*z))))) (e21438 x y z))) (e21395 ((x*y)*z) (T x (y*z)) y z)))
theorem e21440 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*(b y ((x*y)*z))) (((x*y)*z)*(T x (y*z)))) = (s ((x*y)*z) ((y*z)*(T x (y*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*z) (j*(T x (y*z))))) (e21437 x y z))) (e21439 x y z)))
theorem e21441 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*(b y ((x*y)*z))) (((x*y)*z)*(T x (y*z)))) = (s ((x*y)*z) (x*(y*z))) :=
  (Eq.trans (e21440 x y z) (congrArg (fun j : X => (s ((x*y)*z) j)) (e23 (y*z) x)))
theorem e21442 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (s ((x*y)*(b y ((x*y)*z))) (((x*y)*z)*(T x (y*z)))) :=
  (e12439 (a x y z) (s ((x*y)*z) (x*(y*z))) (s ((x*y)*(b y ((x*y)*z))) (((x*y)*z)*(T x (y*z)))) (e12675 x y z) (e21441 x y z))
theorem e21443 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (s ((x*y)*(b y ((x*y)*z))) (x*((x*y)*z))) :=
  (Eq.trans (e21442 x y z) (congrArg (fun j : X => (s ((x*y)*(b y ((x*y)*z))) j)) (e21436 x y z)))
theorem e21444 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b y ((x*y)*z))) = (a x y z) :=
  (e12439 (a x y (b y ((x*y)*z))) (s ((x*y)*(b y ((x*y)*z))) (x*((x*y)*z))) (a x y z) (Eq.symm (e19847 x y ((x*y)*z))) (e21443 x y z))
theorem e21445 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b y (y*((T x y)*z)))) = (a x y (L z x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (b y j))) (e6363 x y z))) (e21444 x y (L z x y)))
theorem e21446 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y ((T x y)*z)) = (a x y (L z x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e9 y ((T x y)*z)))) (e21445 x y z))
theorem e21447 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (L z x y)) = (a x y (x*z)) :=
  (Eq.symm (e21429 x y z (a x y (L z x y)) (e21446 x y z)))
theorem e21448 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L (L z x y) u w)) = (a x y (x*(L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e190 z u w x y))) (e21447 x y (L z u w)))
theorem e21449 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (a x y (L z x y)) u w) = (a x y (x*(L z u w))) :=
  (e12526 (L (a x y (L z x y)) u w) (a x y (L (L z x y) u w)) (a x y (x*(L z u w))) (Eq.symm (e21294 x y (L z x y) u w)) (e21448 x y z u w))
theorem e21450 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (x*(L z u w))) = (L (a x y (x*z)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e21447 x y z))) (e21449 x y z u w)))
theorem e21451 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L (x*z) u w)) = (a x y (x*(L z u w))) :=
  (e12439 (a x y (L (x*z) u w)) (L (a x y (x*z)) u w) (a x y (x*(L z u w))) (e21294 x y (x*z) u w) (e21450 x y z u w))
theorem e21452 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (L z x y)) = u → (a x y (x*z)) = u :=
  fun h1 => (e21429 x y z u (Eq.trans (e21446 x y z) h1))
theorem e21453 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (T y z) (L z x y)) = u → (a x (T y z) (x*z)) = u :=
  fun h1 => (e21452 x (T y z) z u (Eq.trans (congrArg (fun j : X => (a x (T y z) j)) (e15526 z x y)) h1))
theorem e21454 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*(s y x)) x z) = (a y (T x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j x z)) (e13232 x y))) (e21256 x y z))
theorem e21455 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (x*(s y x)) x z) = u → (a y x z) = u :=
  fun h1 => (e21260 y x z u (Eq.trans (Eq.symm (e21454 x y z)) h1))
theorem e21456 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (x*(s y x)) x z) = (a y x (T z x)) :=
  (Eq.symm (e21455 x y (T z x) (a (x*(s y x)) x z) (e19175 (x*(s y x)) x z)))
theorem e21457 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (T z y)) = u → (a x y z) = u :=
  fun h1 => (e21455 y x z u (Eq.trans (e21456 y x z) h1))
theorem e21458 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x (T y z) (T u y)) = w → (a x (T y z) u) = w :=
  fun h1 => (e21457 x (T y z) u w (Eq.trans (congrArg (fun j : X => (a x (T y z) j)) (e21042 u y z)) h1))
theorem e21459 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y z) = u → (a x (T y z) z) = u :=
  fun h1 => (e21458 x y z z u (Eq.trans (e3620 x y z) h1))
theorem e21460 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y (L z x y)) (L z x y)) = (a x y (x*z)) :=
  (e21459 x y (L z x y) (a x y (x*z)) (e21447 x y z))
theorem e21461 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (L z x y)) = (a x y (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (L z x y))) (e15518 y z x))) (e21460 x y z))
theorem e21462 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (x*z)) = (a x y (x*z)) :=
  (e21453 x y z (a x y (x*z)) (e21461 x y z))
theorem e21463 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (T x y) z (L u x z)) = (T (a x z (x*u)) y) :=
  (Eq.trans (e19689 x y z (L u x z)) (congrArg (fun j : X => (T j y)) (e21447 x z u)))
theorem e21464 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (T x y) z (L u x z)) = (a (T x y) z (x*u)) :=
  (Eq.symm (e12439 (a (T x y) z (x*u)) (T (a x z (x*u)) y) (a (T x y) z (L u x z)) (e19689 x y z (x*u)) (e21463 x y z u)))
theorem e21465 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (T (L z x y) u)) = (a (T x u) y (x*z)) :=
  (Eq.symm (e12526 (a (T x u) y (x*z)) (a (T x u) y (L z x y)) (a x y (T (L z x y) u)) (Eq.symm (e21464 x u y z)) (e20432 x u y (L z x y))))
theorem e21466 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (L (T z u) x y)) = (a (T x u) y (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e41 z u x y)))) (e21465 x y z u))
theorem e21467 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (T x y) z (x*u)) = (a x z (x*(T u y))) :=
  (Eq.symm (e21452 x z (T u y) (a (T x y) z (x*u)) (e21466 x z u y)))
theorem e21468 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(T y x)) (b z x)) = (s x (b z (b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (b z x))) (Eq.symm (e12460 y x)))) (e21061 x (b y x) z))
theorem e21469 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (b z y)) = (s y (b z (b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b z y))) (e23 y x))) (e21468 y x z))
theorem e21470 [Identities X] [FlexibleAll X] (x y z : X) : (b (s x (b y (b z x))) (z*y)) = (a z y (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*y))) (e21469 z x y))) (e18974 z x y))
theorem e21471 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*y) (b z y)) (x*z)) = (a x z (b z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*y) (b z j)) (x*z))) (e9 x y))) (e21470 (x*y) z x))
theorem e21472 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (x*z))) = (a x y (b y z)) :=
  (Eq.symm (e12526 (a x y (b y z)) (b (s (x*z) (b y z)) (x*y)) (a x y (b y (x*z))) (Eq.symm (e18974 x z y)) (e21471 x z y)))
theorem e21473 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (z*x))) = (a x y (b y (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (b y j))) (e12464 x z))) (e20931 x y (x*z)))
theorem e21474 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (z*x))) = (a x y (b y z)) :=
  (Eq.symm (e12439 (a x y (b y z)) (a x y (b y (x*z))) (a x y (b y (z*x))) (Eq.symm (e21472 x y z)) (e21473 x y z)))
theorem e21475 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x (b y (1:X))) ((y*x)*z)) = (b x ((x*y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((y*x)*z))) (Eq.symm (e12481 x y)))) (e16769 y x z))
theorem e21476 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x (b y (1:X))) (((T x (b y (1:X)))*y)*z)) = (b x ((x*y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (b y (1:X))) (j*z))) (Eq.symm (e13243 x y)))) (e21475 x y z))
theorem e21477 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b z ((z*x)*y))) = (a (T z (b x (1:X))) x y) :=
  (Eq.symm (Eq.trans (e13206 (T z (b x (1:X))) x y) (congrArg (fun j : X => (b (x*y) j)) (e21476 z x y))))
theorem e21478 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) y z) = (a x y z) :=
  (Eq.symm (e12526 (a x y z) (b (y*z) (b x ((x*y)*z))) (a (T x (b y (1:X))) y z) (e13206 x y z) (e21477 y z x)))
theorem e21479 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (T x (b y (1:X))) y (b y ((y*x)*z))) = (a (T x (b y (1:X))) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (T x (b y (1:X))) y (b y (j*z)))) (e13243 x y))) (e21444 (T x (b y (1:X))) y z))
theorem e21480 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b y ((y*x)*z))) = (a (T x (b y (1:X))) y z) :=
  (e21261 x y (b y ((y*x)*z)) (a (T x (b y (1:X))) y z) (e21479 x y z))
theorem e21481 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b y ((y*x)*z))) = (a x y z) :=
  (Eq.symm (e12439 (a x y z) (a (T x (b y (1:X))) y z) (a x y (b y ((y*x)*z))) (Eq.symm (e21478 x y z)) (e21480 x y z)))
theorem e21482 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b y (((y*x)*z)*x))) = (a x y z) :=
  (e12526 (a x y (b y (((y*x)*z)*x))) (a x y (b y ((y*x)*z))) (a x y z) (e21474 x y ((y*x)*z)) (e21481 x y z))
theorem e21483 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b y (((y*x)*z)*x))) = (z*(R (b z (1:X)) y x)) :=
  (Eq.symm (e12439 (z*(R (b z (1:X)) y x)) (a x y z) (a x y (b y (((y*x)*z)*x))) (Eq.symm (e21292 x y z)) (e21482 x y z)))
theorem e21484 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (x*(R (b x (1:X)) y z)) u) = (a z y (b y (((y*z)*(T x u))*z))) :=
  (e12439 (T (x*(R (b x (1:X)) y z)) u) ((T x u)*(R (b (T x u) (1:X)) y z)) (a z y (b y (((y*z)*(T x u))*z))) (Eq.symm (e553 x u y z)) (e21483 z y (T x u)))
theorem e21485 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b y (((y*x)*(T z u))*x))) = (T (a x y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (Eq.symm (e21292 x y z)))) (e21484 z y x u)))
theorem e21486 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b y ((y*x)*z))) = u → (a x y z) = u :=
  fun h1 => (e21261 x y z u (Eq.trans (Eq.symm (e21480 x y z)) h1))
theorem e21487 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b y (((y*x)*z)*x))) = u → (a x y z) = u :=
  fun h1 => (e21486 x y z u (Eq.trans (Eq.symm (e21474 x y ((y*x)*z))) h1))
theorem e21488 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T (a x y z) u) = w → (a x y (T z u)) = w :=
  fun h1 => (e21487 x y (T z u) w (Eq.trans (e21485 x y z u) h1))
theorem e21489 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a (T x y) z u) = w → (a x z (T u y)) = w :=
  fun h1 => (e21488 x z u y w (Eq.trans (Eq.symm (e19689 x y z u)) h1))
theorem e21490 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (x*(T z u))) = w → (a x y (T (x*z) u)) = w :=
  fun h1 => (e21489 x u y (x*z) w (Eq.trans (e21467 x u y z) h1))
theorem e21491 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b y (z*y))) = u → (a x y z) = u :=
  fun h1 => (e21457 x y z u (Eq.trans (congrArg (fun j : X => (a x y j)) (e13 z y)) h1))
theorem e21492 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (a x y (x*y)) = (a x y y) :=
  (e21491 x y (x*y) (a x y y) (e21444 x y y))
theorem e21493 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (a x (b x y) (b x y)) = (a x (b x y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x y) j)) (e3 x y))) (e21492 x (b x y))))
theorem e21494 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x y) (b x y)) = ((b x y)*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e164 x y))) (e18842 (b x y) x)))
theorem e21495 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (b x y) (a x (b x y) y)) = (b y x) :=
  (e12977 (a x (b x y) y) (a x (b x y) (b x y)) (b x y) (b y x) (Eq.symm (e21493 x y)) (Eq.symm (e21494 x y)))
theorem e21496 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (L (x*(b z (1:X))) z u)) = (a x y (x*(b z (a u z z)))) :=
  (Eq.trans (e21451 x y (b z (1:X)) z u) (congrArg (fun j : X => (a x y (x*j))) (e18844 z u)))
theorem e21497 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (L (T z x) u w)) = (a x y (L z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e41 z x u w)))) (e13287 x y (L z u w)))
theorem e21498 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (L (s x z) u w)) = (a x y (L (b z x) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (L j u w))) (e12746 x z))) (e21497 x y (s x z) u w)))
theorem e21499 [Identities X] (x y z u : X) : (s (L (x*(b y (1:X))) z u) (b y (1:X))) = ((L (s x y) z u)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L j z u) (b y (1:X)))) (e910 x y))) (e316 (s x y) y z u))
theorem e21500 [Identities X] [FlexibleAll X] (x y : X) : (s (s x (b y (1:X))) y) = (b y (b (b y (1:X)) x)) :=
  (Eq.symm (e12977 (b (b y (1:X)) x) (T (s x (b y (1:X))) (b y (1:X))) y (s (s x (b y (1:X))) y) (Eq.symm (e43 x (b y (1:X)))) (Eq.symm (e13233 (s x (b y (1:X))) y))))
theorem e21501 [Identities X] [FlexibleAll X] (x y : X) : ((L x y y)*y) = (s x (b y (1:X))) :=
  (e21071 (L x y y) (b y (b (b y (1:X)) x)) (s x (b y (1:X))) y (Eq.symm (e19221 y x)) (e21500 x y))
theorem e21502 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (x*(b y (1:X))) z u) y y) = (L (s x y) z u) :=
  (Eq.symm (e12612 (L (s x y) z u) y (s (L (x*(b y (1:X))) z u) (b y (1:X))) (L (L (x*(b y (1:X))) z u) y y) (Eq.symm (e21499 x y z u)) (e21501 (L (x*(b y (1:X))) z u) y)))
theorem e21503 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 v6 : X) : (a x y (L (x*(L z u w)) v5 v6)) = (L (a x y (L (x*z) u w)) v5 v6) :=
  (Eq.trans (e21294 x y (x*(L z u w)) v5 v6) (congrArg (fun j : X => (L j v5 v6)) (Eq.symm (e21451 x y z u w))))
theorem e21504 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 v6 : X) : (a x y (L (L (x*z) u w) v5 v6)) = (a x y (L (x*(L z u w)) v5 v6)) :=
  (e12439 (a x y (L (L (x*z) u w) v5 v6)) (L (a x y (L (x*z) u w)) v5 v6) (a x y (L (x*(L z u w)) v5 v6)) (e21294 x y (L (x*z) u w) v5 v6) (e21503 x y z u w v5 v6))
theorem e21505 (x y z u w : X) : ((x*(b x y))*z) = (u*w) → (b u (y*z)) = w :=
  fun h1 => (e21100 y z u w (Eq.trans (Eq.symm (e1705 x y z)) h1))
theorem e21506 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(L (b x (1:X)) z u)) = (x*(y*(L (b x (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(L j z u))) (e12708 x y))) (e213 x y (b x (1:X)) z u))
theorem e21507 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*(L (b x (1:X)) z u))) = ((b x y)*(L (b x (1:X)) z u)) :=
  (e21505 x y (L (b x (1:X)) z u) x ((b x y)*(L (b x (1:X)) z u)) (e21506 x (b x y) z u))
theorem e21508 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((b x y)*(L x z u))) = (y*(L x z u)) :=
  (Eq.symm (e21070 (L x z u) (L (L x z u) (b x y) x) y (x*((b x y)*(L x z u))) (Eq.symm (e12871 x z u (b x y))) (e1253 y x (L x z u))))
theorem e21509 [Identities X] [FlexibleAll X] (x y : X) : (L ((b x (1:X))*y) x x) = (b x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e9 (b x (1:X)) y))) (e19221 x ((b x (1:X))*y))))
theorem e21510 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (R ((b x (1:X))*y) x x) = (b x y) :=
  (e12526 (R ((b x (1:X))*y) x x) (L ((b x (1:X))*y) x x) (b x y) (e21171 ((b x (1:X))*y) x x) (e21509 x y))
theorem e21511 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x ((b (b x (1:X)) y)*(L (b x (1:X)) z u))) = (R (y*(L (b x (1:X)) z u)) x x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x x)) (e21508 (b x (1:X)) y z u))) (e21510 x ((b (b x (1:X)) y)*(L (b x (1:X)) z u)))))
theorem e21512 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((b x (b (b x (1:X)) y))*(L (b x (1:X)) z u)) = (R (y*(L (b x (1:X)) z u)) x x) :=
  (e12526 ((b x (b (b x (1:X)) y))*(L (b x (1:X)) z u)) (b x ((b (b x (1:X)) y)*(L (b x (1:X)) z u))) (R (y*(L (b x (1:X)) z u)) x x) (Eq.symm (e21507 x (b (b x (1:X)) y) z u)) (e21511 x y z u))
theorem e21513 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (R (x*(L (b y (1:X)) z u)) y y) = ((L x y y)*(L (b y (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b y (1:X)) z u))) (e19221 y x))) (e21512 y x z u)))
theorem e21514 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(L (b y (1:X)) z u)) y y) = ((L x y y)*(L (b y (1:X)) z u)) :=
  (e12526 (L (x*(L (b y (1:X)) z u)) y y) (R (x*(L (b y (1:X)) z u)) y y) ((L x y y)*(L (b y (1:X)) z u)) (e21369 (x*(L (b y (1:X)) z u)) y y) (e21513 x y z u))
theorem e21515 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y ((L x z z)*(L (b z (1:X)) u w))) = (a x y (x*(L (L (b z (1:X)) u w) z z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e21514 x z u w))) (e21451 x y (L (b z (1:X)) u w) z z))
theorem e21516 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y ((L x z z)*(L (b z (1:X)) u w))) = (a x y (x*(L (b z (1:X)) u w))) :=
  (Eq.trans (e21515 x y z u w) (congrArg (fun j : X => (a x y (x*j))) (e12714 z u w z)))
theorem e21517 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y ((L x z z)*(L (b z (1:X)) u w))) = (a x y (L (x*(b z (1:X))) u w)) :=
  (Eq.symm (e12439 (a x y (L (x*(b z (1:X))) u w)) (a x y (x*(L (b z (1:X)) u w))) (a x y ((L x z z)*(L (b z (1:X)) u w))) (e21451 x y (b z (1:X)) u w) (e21516 x y z u w)))
theorem e21518 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L (x*(L (b z (1:X)) u w)) z z)) = (a x y (L (x*(b z (1:X))) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e21514 x z u w)))) (e21517 x y z u w))
theorem e21519 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L (L (x*(b z (1:X))) u w) z z)) = (a x y (L (x*(b z (1:X))) u w)) :=
  (e12526 (a x y (L (L (x*(b z (1:X))) u w) z z)) (a x y (L (x*(L (b z (1:X)) u w)) z z)) (a x y (L (x*(b z (1:X))) u w)) (e21504 x y (b z (1:X)) u w z z) (e21518 x y z u w))
theorem e21520 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L (x*(b z (1:X))) u w)) = (a x y (L (s x z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e21502 x z u w))) (e21519 x y z u w)))
theorem e21521 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L (x*(b z (1:X))) u w)) = (a x y (L (b z x) u w)) :=
  (Eq.symm (e12439 (a x y (L (b z x) u w)) (a x y (L (s x z) u w)) (a x y (L (x*(b z (1:X))) u w)) (Eq.symm (e21498 x y z u w)) (e21520 x y z u w)))
theorem e21522 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (x*(b z (a u z z)))) = (a x y (L (b z x) z u)) :=
  (e12526 (a x y (x*(b z (a u z z)))) (a x y (L (x*(b z (1:X))) z u)) (a x y (L (b z x) z u)) (Eq.symm (e21496 x y z u)) (e21521 x y z z u))
theorem e21523 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (x*(b (b z u) (a z (b z u) (b z u))))) = (a x y (b u (z*x))) :=
  (Eq.trans (e21522 x y (b z u) z) (congrArg (fun j : X => (a x y j)) (e215 z u x)))
theorem e21524 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (x*(b (b z u) (a z (b z u) u)))) = (a x y (b u (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (x*(b (b z u) j)))) (e21493 z u))) (e21523 x y z u))
theorem e21525 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b z (u*x))) = (a x y (x*(b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (x*j))) (e21495 u z))) (e21524 x y u z)))
theorem e21526 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (L z u x)) = (a x y z) :=
  (e12526 (a x y (L z u x)) (L (a x y z) u x) (a x y z) (e21294 x y z u x) (e13154 x y z u))
theorem e21527 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x y) ((x*y)*z)) = (b x ((y*x)*z)) :=
  (Eq.symm (e12977 ((y*x)*z) ((K y x)*((x*y)*z)) x (b (T x y) ((x*y)*z)) (Eq.symm (e12831 y x z)) (e2523 x y ((x*y)*z))))
theorem e21528 [Twice X] (x y z : X) : (b (b (K x y) z) z) = (K x y) :=
  (Eq.symm (e12526 (K x y) (T (K x y) (b (K x y) z)) (b (b (K x y) z) z) (Eq.symm (e21013 x y (b (K x y) z))) (e145 (K x y) z)))
theorem e21529 [Identities X] [Twice X] (x y z : X) : (b (K x y) z) = (z*(K y x)) :=
  (e16899 (b (K x y) z) z (K x y) (z*(K y x)) (e21528 x y z) (e2475 z y x))
theorem e21530 [Identities X] [Twice X] (x y z : X) : (x*(b (T x y) z)) = (z*(K y x)) :=
  (e12526 (x*(b (T x y) z)) (b (K x y) z) (z*(K y x)) (e2522 x y z) (e21529 x y z))
theorem e21531 [Identities X] [Twice X] (x y z : X) : (b (T x y) (z*(x*y))) = (b x (z*(y*x))) :=
  (Eq.symm (e12977 (z*(y*x)) ((z*(x*y))*(K y x)) x (b (T x y) (z*(x*y))) (Eq.symm (e3019 z x y)) (e21530 x y (z*(x*y)))))
theorem e21532 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (b (T y z) ((y*z)*x))) = (a x (T y z) (b y (x*(z*y)))) :=
  (Eq.trans (e21473 x (T y z) (y*z)) (congrArg (fun j : X => (a x (T y z) j)) (e21531 y z x)))
theorem e21533 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (b y ((z*y)*x))) = (a x (T y z) (b y (x*(z*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) j)) (e21527 y z x))) (e21532 x y z))
theorem e21534 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (T y z) (L z y u)) = (a x y (L z y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (L z y u))) (e3035 y z u))) (e17318 x y (L z y u)))
theorem e21535 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (L (T z y) u w)) = (a x y (L z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e41 z y u w)))) (e19175 x y (L z u w)))
theorem e21536 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (a x (T y z) (L (T u y) w v5)) = (a x (T y z) (L u w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) (L j w v5))) (e21042 u y z))) (e21535 x (T y z) u w v5))
theorem e21537 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (T x y) (T z x) u) = (L (T x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x y) j u)) (e21042 z x y))) (e9098 (T x y) z u))
theorem e21538 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (L (b y z) y x)) = (a x y (b y (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e209 y z x)))) (e20934 x y (x*z)))
theorem e21539 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (L (b (T y z) (y*z)) (T y z) x)) = (a x (T y z) (b y (x*(z*y)))) :=
  (Eq.trans (e21538 x (T y z) (y*z)) (congrArg (fun j : X => (a x (T y z) j)) (e21531 y z x)))
theorem e21540 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (L (T z y) (T y z) x)) = (a x (T y z) (b y (x*(z*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) (L j (T y z) x))) (e9330 y z))) (e21539 x y z))
theorem e21541 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (b y (x*(z*y)))) = (a x (T y z) (L (T z y) y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) j)) (e21537 z y y x))) (e21540 x y z)))
theorem e21542 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (b y (x*(z*y)))) = (a x (T y z) (L z y x)) :=
  (Eq.symm (e12439 (a x (T y z) (L z y x)) (a x (T y z) (L (T z y) y x)) (a x (T y z) (b y (x*(z*y)))) (Eq.symm (e21536 x y z z y x)) (e21541 x y z)))
theorem e21543 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (b y (x*(z*y)))) = (a x y (L z y x)) :=
  (Eq.symm (e12439 (a x y (L z y x)) (a x (T y z) (L z y x)) (a x (T y z) (b y (x*(z*y)))) (Eq.symm (e21534 x y z x)) (e21542 x y z)))
theorem e21544 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (b y ((z*y)*x))) = (a x y (L z y x)) :=
  (e12526 (a x (T y z) (b y ((z*y)*x))) (a x (T y z) (b y (x*(z*y)))) (a x y (L z y x)) (e21533 x y z) (e21543 x y z))
theorem e21545 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (b y ((z*y)*x))) = (a x y z) :=
  (Eq.symm (e12439 (a x y z) (a x y (L z y x)) (a x (T y z) (b y ((z*y)*x))) (Eq.symm (e21526 x y z y)) (e21544 x y z)))
theorem e21546 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (x*(b y (z*y)))) = (a x y z) :=
  (e12526 (a x (T y z) (x*(b y (z*y)))) (a x (T y z) (b y ((z*y)*x))) (a x y z) (Eq.symm (e21525 x (T y z) y (z*y))) (e21545 x y z))
theorem e21547 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (x*(T z y))) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) (x*j))) (Eq.symm (e13 z y)))) (e21546 x y z))
theorem e21548 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (T (x*z) y)) = (a x y z) :=
  (e21490 x (T y z) z y (a x y z) (e21547 x y z))
theorem e21549 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y z) (x*z)) = (a x y z) :=
  (e21458 x y z (x*z) (a x y z) (e21548 x y z))
theorem e21550 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (x*z)) = (a x y z) :=
  (e12526 (a x y (x*z)) (a x (T y z) (x*z)) (a x y z) (Eq.symm (e21462 x y z)) (e21549 x y z))
theorem e21551 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L (x*z) u w)) = (a x y (L z u w)) :=
  (e12526 (a x y (L (x*z) u w)) (a x y (x*(L z u w))) (a x y (L z u w)) (e21451 x y z u w) (e21550 x y (L z u w)))
theorem e21552 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L (b x z) u w)) = (a x y (L z u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (L j u w))) (e3 x z))) (e21551 x y (b x z) u w)))
theorem e21553 (x y z : X) : (L (b x (b y ((y*x)*z))) x y) = z :=
  (Eq.symm (e12425 (y*x) z (y*(x*(b x (b y ((y*x)*z))))) (L (b x (b y ((y*x)*z))) x y) (Eq.symm (e211 y x ((y*x)*z))) (e37 y x (b x (b y ((y*x)*z))))))
theorem e21554 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b z (b x ((x*z)*u)))) = (a x y u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e21553 z x u))) (e21526 x y (b z (b x ((x*z)*u))) z)))
theorem e21555 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b (b z y) y)) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12460 z y))) (e19175 x y z))
theorem e21556 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b y (b z y))) = u → (a x y (L (b z (1:X)) z y)) = u :=
  fun h1 => (e21457 x y (L (b z (1:X)) z y) u (Eq.trans (congrArg (fun j : X => (a x y j)) (e12749 z y)) h1))
theorem e21557 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (L (b z (1:X)) z y)) = (a z y x) :=
  (e21556 x y z (a z y x) (e21422 x y z))
theorem e21558 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (b x y) x z) = (a z x (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a z x j)) (e164 x y))) (e21557 z x (b x y))))
theorem e21559 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (b x (b y x)) x z) = (a z x y) :=
  (Eq.symm (e12439 (a z x y) (a z x (b (b y x) x)) (a (b x (b y x)) x z) (Eq.symm (e21555 z x y)) (e21558 x (b y x) z)))
theorem e21560 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (a (b x (b y x)) x z) u w) = (a (L z u w) x y) :=
  (e12526 (L (a (b x (b y x)) x z) u w) (a (b x (b y x)) x (L z u w)) (a (L z u w) x y) (Eq.symm (e21294 (b x (b y x)) x z u w)) (e21559 x y (L z u w)))
theorem e21561 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a (L x y z) u w) = (L (a x u w) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e21559 u w x))) (e21560 u w x y z)))
theorem e21562 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a (L x y z) u w) = (a x u (L w y z)) :=
  (Eq.symm (e12439 (a x u (L w y z)) (L (a x u w) y z) (a (L x y z) u w) (e21294 x u w y z) (e21561 x y z u w)))
theorem e21563 [Identities X] [FlexibleAll X] (x y : X) : (L x x (x*y)) = (L x x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x x j)) (e9 x y))) (e19496 x (x*y))))
theorem e21564 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (L z x (x*u))) = (a (L x x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e21563 x u))) (e21562 x x (x*u) y z)))
theorem e21565 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (L z x (x*u))) = (a x y (L z x u)) :=
  (Eq.symm (e12439 (a x y (L z x u)) (a (L x x u) y z) (a x y (L z x (x*u))) (Eq.symm (e21562 x x u y z)) (e21564 x y z u)))
theorem e21566 [FlexibleAll X] (x y z : X) : (b (x*(y*x)) ((x*y)*z)) = (L (b x z) x (x*y)) :=
  (Eq.symm (Eq.trans (e209 x z (x*y)) (congrArg (fun j : X => (b j ((x*y)*z))) (e12435 x y))))
theorem e21567 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b (x*z) u)) = (a x y (b z (b x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e212 z x u))) (e21526 x y (b z (b x u)) z))
theorem e21568 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b (z*x) (b x ((x*z)*u)))) = (a x y (L (b x u) x (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e21566 x z u))) (e21567 x y (z*x) ((x*z)*u))))
theorem e21569 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b (z*x) (b x ((x*z)*u)))) = (a x y (L (b x u) x z)) :=
  (Eq.symm (e12439 (a x y (L (b x u) x z)) (a x y (L (b x u) x (x*z))) (a x y (b (z*x) (b x ((x*z)*u)))) (Eq.symm (e21565 x y (b x u) z)) (e21568 x y z u)))
theorem e21570 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (T z (x*u))) = (a (T x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e12458 x u))) (e20432 x (x*u) y z)))
theorem e21571 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (T z (x*u))) = w → (a x y (T z u)) = w :=
  fun h1 => (e21489 x u y z w (Eq.trans (Eq.symm (e21570 x y z u)) h1))
theorem e21572 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T (s (x*y) z) (y*x)) = (b z (x*y)) :=
  (Eq.symm (e15704 (x*y) z (T (s (x*y) z) (y*x)) (e21039 (s (x*y) z) x y)))
theorem e21573 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (R (T (s x y) (z*x)) y z) = (b (y*z) (x*z)) :=
  (e12526 (R (T (s x y) (z*x)) y z) (T (s (x*z) (y*z)) (z*x)) (b (y*z) (x*z)) (Eq.symm (e5031 x z y (z*x))) (e21572 x z (y*z)))
theorem e21574 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (R z u x)) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (Eq.symm (e21171 z u x)))) (e21526 x y z u))
theorem e21575 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (T (s z u) (x*z))) = (a x y (b (u*x) (z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e21573 z u x))) (e21574 x y (T (s z u) (x*z)) u)))
theorem e21576 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (T (s z u) z)) = (a x y (b (u*x) (z*x))) :=
  (e21571 x y (s z u) z (a x y (b (u*x) (z*x))) (e21575 x y z u))
theorem e21577 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b (z*x) (u*x))) = (a x y (b z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12746 u z))) (e21576 x y u z)))
theorem e21578 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (x*(b (z*x) u))) = (a x y (b z u)) :=
  (Eq.symm (e12526 (a x y (b z u)) (a x y (b (z*x) (u*x))) (a x y (x*(b (z*x) u))) (Eq.symm (e21577 x y z u)) (e21525 x y (z*x) u)))
theorem e21579 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b (z*x) u)) = (a x y (b z u)) :=
  (Eq.symm (e12526 (a x y (b z u)) (a x y (x*(b (z*x) u))) (a x y (b (z*x) u)) (Eq.symm (e21578 x y z u)) (e21550 x y (b (z*x) u))))
theorem e21580 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b z (b x ((x*z)*u)))) = (a x y (L (b x u) x z)) :=
  (Eq.symm (e12526 (a x y (L (b x u) x z)) (a x y (b (z*x) (b x ((x*z)*u)))) (a x y (b z (b x ((x*z)*u)))) (Eq.symm (e21569 x y z u)) (e21579 x y z (b x ((x*z)*u)))))
theorem e21581 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (L (b x z) x u)) = (a x y z) :=
  (Eq.symm (e12526 (a x y z) (a x y (b u (b x ((x*u)*z)))) (a x y (L (b x z) x u)) (Eq.symm (e21554 x y u z)) (e21580 x y u z)))
theorem e21582 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (L z x u)) = (a x y z) :=
  (e12526 (a x y (L z x u)) (a x y (L (b x z) x u)) (a x y z) (Eq.symm (e21552 x y z x u)) (e21581 x y z u))
theorem e21583 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (a x y z) x u) = (a x y z) :=
  (e12526 (L (a x y z) x u) (a x y (L z x u)) (a x y z) (Eq.symm (e21294 x y z x u)) (e21582 x y z u))
theorem e21584 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (a y z u)) = (1:X) :=
  (e2736 (a y z u) y x (e21583 y z u x))
theorem e21585 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b z (1:X))) = (b z (R z y x)) :=
  (Eq.symm (e12439 (b z (R z y x)) ((b z (1:X))*(R (b (b z (1:X)) (1:X)) y x)) (a x y (b z (1:X))) (Eq.symm (e1368 z y x)) (e21292 x y (b z (1:X)))))
theorem e21586 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (a x y (b z (1:X))) z y) = (a z y x) :=
  (e12526 (L (a x y (b z (1:X))) z y) (a x y (L (b z (1:X)) z y)) (a z y x) (Eq.symm (e21294 x y (b z (1:X)) z y)) (e21557 x y z))
theorem e21587 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x y z) = (a y z u) → (a u z (b y (1:X))) = x :=
  fun h1 => (e12492 (a u z (b y (1:X))) y z x (Eq.trans (e21586 u z y) (Eq.symm h1)))
theorem e21588 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b z (1:X))) = (a z y x) :=
  (e21587 (a z y x) z y x (e21583 z y x y))
theorem e21589 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (R x y z) = (x*(a x y z)) :=
  (Eq.symm (e21070 (a x y z) (a z y (b x (1:X))) x (R x y z) (Eq.symm (e21588 z y x)) (Eq.symm (e21585 z y x))))
theorem e21590 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x (R x y z)) = u → (a x y z) = u :=
  fun h1 => (Eq.symm (e12498 x (a x y z) u (Eq.trans (congrArg (fun j : X => (b x j)) (Eq.symm (e21589 x y z))) h1)))
theorem e21591 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b z (1:X))) = u → (a z y x) = u :=
  fun h1 => (e21590 z y x u (Eq.trans (Eq.symm (e21585 x y z)) h1))
theorem e21592 [Identities X] [FlexibleAll X] (x y z : X) : (s (L x y (b y (1:X))) x) = z → (a x y (b y (1:X))) = z :=
  fun h1 => (e17021 x y z (Eq.trans (Eq.symm (e9021 x y (b y (1:X)))) h1))
theorem e21593 [Identities X] (x y z u : X) : (s (x*(L (b x (b y x)) z u)) (b y x)) = (y*(L (b y (1:X)) z u)) :=
  (e19 (y*(L (b y (1:X)) z u)) (b y x) (x*(L (b x (b y x)) z u)) (e643 y z u x))
theorem e21594 [Identities X] [FlexibleAll X] (x y : X) : (s ((b x (1:X))*(x*(b y (b x (1:X))))) (b y (b x (1:X)))) = (y*(L (b y (1:X)) x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (1:X))*j) (b y (b x (1:X))))) (e12777 x (b y (b x (1:X)))))) (e21593 (b x (1:X)) y x (b x (1:X))))
theorem e21595 [Identities X] [FlexibleAll X] (x y : X) : (s (L (b x (b y (1:X))) y (b y (1:X))) (b x (b y (1:X)))) = (x*(L (b x (1:X)) y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (b y (1:X))))) (e12529 y (b x (b y (1:X)))))) (e21594 y x))
theorem e21596 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (b y (1:X))) y (b y (1:X))) = (x*(L (b x (1:X)) y (b y (1:X)))) :=
  (e21592 (b x (b y (1:X))) y (x*(L (b x (1:X)) y (b y (1:X)))) (e21595 x y))
theorem e21597 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (b y (1:X))) y (b y (1:X))) = (x*(y*(b (x*y) (1:X)))) :=
  (Eq.trans (e21596 x y) (congrArg (fun j : X => (x*j)) (e17043 x y)))
theorem e21598 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (b y (1:X))) y (b y (1:X))) = (a y (b y (1:X)) x) :=
  (Eq.symm (e12439 (a y (b y (1:X)) x) (x*(y*(b (x*y) (1:X)))) (a (b x (b y (1:X))) y (b y (1:X))) (Eq.symm (e17417 x y)) (e21597 x y)))
theorem e21599 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (b y (1:X))) y (b y (1:X))) = z → (a x y y) = z :=
  fun h1 => (e18215 y x z (Eq.trans (Eq.symm (e21598 x y)) h1))
theorem e21600 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b y (b x (1:X)))) = (a y x x) :=
  (Eq.symm (e21599 y x (a x x (b y (b x (1:X)))) (e17036 (b y (b x (1:X))) x)))
theorem e21601 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (s x z)) = (a x y (b z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12746 x z))) (e13287 x y (s x z))))
theorem e21602 (x y z u w : X) : (L x y z) = u → (L w y z) = u → x = w :=
  fun h k => canLeft (h.trans k.symm)
theorem e21603 [Identities X] [FlexibleAll X] (x y z u : X) : x = y → (L z u (b x (1:X))) = y → x = z :=
  fun h1 h2 => (e21602 x u (b x (1:X)) y z (Eq.trans (e12707 x u) h1) h2)
theorem e21604 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(x*(s y x))) = (y*(b x (1:X))) :=
  (e21070 (x*(s y x)) (T y (b x (1:X))) (b x (1:X)) (y*(b x (1:X))) (Eq.symm (e13233 y x)) (Eq.symm (e13 y (b x (1:X)))))
theorem e21605 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (y*(s z y))) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e12465 y z))) (e5149 x y (y*(s z y)))))
theorem e21606 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y z) z) = (L x y (y*(s z y))) :=
  (e12439 (L x (T y z) z) (L x y z) (L x y (y*(s z y))) (e6362 x y z) (e21605 x y z))
theorem e21607 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (y*(s z y))) = u → (L x y z) = u :=
  fun h1 => (e12851 x y z u (Eq.trans (e21606 x y z) h1))
theorem e21608 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (s (y*z) y)) = u → (L x y z) = u :=
  fun h1 => (e21607 x y z u (Eq.trans (congrArg (fun j : X => (L x y j)) (Eq.symm (e13232 y z))) h1))
theorem e21609 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (b y z)) x (s z x)) = (b z (z*(b (y*x) z))) :=
  (Eq.trans (e1016 x (b y z) z) (congrArg (fun j : X => (b z j)) (e21005 z x y)))
theorem e21610 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (b y z)) x (s z x)) = (b (y*x) z) :=
  (Eq.symm (e12439 (b (y*x) z) (b z (z*(b (y*x) z))) (L (b x (b y z)) x (s z x)) (Eq.symm (e9 z (b (y*x) z))) (e21609 x y z)))
theorem e21611 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (b y (x*z))) x z) = (b (y*x) (x*z)) :=
  (e21608 (b x (b y (x*z))) x z (b (y*x) (x*z)) (e21610 x y (x*z)))
theorem e21612 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (b x (x*(x*y)))) x (x*y)) = (L y x x) :=
  (Eq.symm (e12439 (L y x x) (b (x*x) (x*(x*y))) (L (b x (b x (x*(x*y)))) x (x*y)) (e30 y x x) (e21611 x x (x*y))))
theorem e21613 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (x*y)) x (x*y)) = (L y x x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x (x*y))) (e9 x (x*y)))) (e21612 x y))
theorem e21614 [Identities X] [FlexibleAll X] (x y : X) : (L x y (y*x)) = (L x y y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (y*x))) (e9 y x))) (e21613 y x))
theorem e21615 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) x y) = (L (b x y) x x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x y) x j)) (e3 x y))) (e21614 (b x y) x))
theorem e21616 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L ((b x (1:X))*y) z u) x x) = (L (b x y) z u) :=
  (Eq.symm (e12425 x (L (b x y) z u) (b (b x (1:X)) (L ((b x (1:X))*y) z u)) (L (L ((b x (1:X))*y) z u) x x) (Eq.symm (e19027 x y z u)) (e18267 x (L ((b x (1:X))*y) z u))))
theorem e21617 [Identities X] [FlexibleAll X] (x y : X) : (L ((b x (1:X))*y) x y) = (b x y) :=
  (Eq.symm (e21602 (b x y) x x (L (b x y) x y) (L ((b x (1:X))*y) x y) (Eq.symm (e21615 x y)) (e21616 x y x y)))
theorem e21618 [Identities X] [FlexibleAll X] (x y : X) : (L ((b x (1:X))*(x*(s y x))) x y) = (b x (x*(s y x))) :=
  (e21607 ((b x (1:X))*(x*(s y x))) x y (b x (x*(s y x))) (e21617 x (x*(s y x))))
theorem e21619 [Identities X] [FlexibleAll X] (x y : X) : (L (x*(b y (1:X))) y x) = (b y (y*(s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e21604 y x))) (e21618 y x))
theorem e21620 [Identities X] (x y z u w : X) : (L x (b y (R (T y z) u y)) y) = (b w (w*x)) :=
  (Eq.symm (e12439 (b w (w*x)) x (L x (b y (R (T y z) u y)) y) (e9 w x) (e8837 x y z u)))
theorem e21621 [Identities X] [FlexibleAll X] (x y : X) : (L (x*(b y (1:X))) y x) = (s x y) :=
  (e21603 (L (x*(b y (1:X))) y x) (b y (y*(s x y))) (s x y) (b (b (L (x*(b y (1:X))) y x) (1:X)) (R (T (b (L (x*(b y (1:X))) y x) (1:X)) (1:X)) (1:X) (b (L (x*(b y (1:X))) y x) (1:X)))) (e21619 x y) (e21620 (s x y) (b (L (x*(b y (1:X))) y x) (1:X)) (1:X) (1:X) y))
theorem e21622 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (x*(b z (1:X)))) = (a x y (s x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e21621 x z))) (e21526 x y (x*(b z (1:X))) z)))
theorem e21623 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (x*(b z (1:X)))) = (a x y (b z x)) :=
  (Eq.symm (e12439 (a x y (b z x)) (a x y (s x z)) (a x y (x*(b z (1:X)))) (Eq.symm (e21601 x y z)) (e21622 x y z)))
theorem e21624 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (x*(b z (1:X)))) = (a z y x) :=
  (e12526 (a x y (x*(b z (1:X)))) (a x y (b z (1:X))) (a z y x) (e21550 x y (b z (1:X))) (e21588 x y z))
theorem e21625 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (b z x)) = (a z y x) :=
  (e12526 (a x y (b z x)) (a x y (x*(b z (1:X)))) (a z y x) (Eq.symm (e21623 x y z)) (e21624 x y z))
theorem e21626 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (R (b x (1:X)) y z)) = (x*(R (b x (1:X)) y z)) :=
  (e12977 (R (b x (1:X)) y z) (L (R (b x (1:X)) y z) x (b x (1:X))) (b x (1:X)) (x*(R (b x (1:X)) y z)) (Eq.symm (e12638 (b x (1:X)) y z x)) (e12529 x (R (b x (1:X)) y z)))
theorem e21627 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (x*(R (b x (1:X)) y z)) u) = (a (a (b x (1:X)) (b x (1:X)) u) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) j u)) (e21626 x y z))) (e20713 (b x (1:X)) y z u))
theorem e21628 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (x*(R (b x (1:X)) y z)) u) = (a (a x x u) y z) :=
  (Eq.trans (e21627 x y z u) (congrArg (fun j : X => (a j y z)) (e17196 x u)))
theorem e21629 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (y*(R (b y (1:X)) z u)) (b y (1:X))) = (a (a y y (b x (b y (1:X)))) z u) :=
  (e12526 (a x (y*(R (b y (1:X)) z u)) (b y (1:X))) (a (b y (1:X)) (y*(R (b y (1:X)) z u)) (b x (b y (1:X)))) (a (a y y (b x (b y (1:X)))) z u) (Eq.symm (e21625 (b y (1:X)) (y*(R (b y (1:X)) z u)) x)) (e21628 y z u (b x (b y (1:X)))))
theorem e21630 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (y*(R (b y (1:X)) z u)) (b y (1:X))) = (a (a x y y) z u) :=
  (Eq.trans (e21629 x y z u) (congrArg (fun j : X => (a j z u)) (e21600 y x)))
theorem e21631 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (a y z u) (b u (1:X))) = (a (a x u u) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (b u (1:X)))) (Eq.symm (e21292 y z u)))) (e21630 x u z y))
theorem e21632 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (a x y y) z u) = (a y (a u z y) x) :=
  (Eq.symm (e21591 x (a u z y) y (a (a x y y) z u) (e21631 x u z y)))
theorem e21633 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (b x (s x y)) x z) = (a z x y) :=
  (Eq.trans (e21558 x (s x y) z) (congrArg (fun j : X => (a z x j)) (e97 x y)))
theorem e21634 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (a x y y) z (b z u)) = (a (a y y x) z (b u z)) :=
  (Eq.symm (e12439 (a (a y y x) z (b u z)) (a (b z u) z (a y y x)) (a (a x y y) z (b z u)) (Eq.symm (e21558 z u (a y y x))) (e21423 x y z (b z u))))
theorem e21635 [Identities X] (x y z u : X) : (((x*y)*(R (b (x*y) x) z u))*y) = ((x*y)*(y*(R (b y (1:X)) z u))) :=
  (Eq.symm (e12526 ((x*y)*(y*(R (b y (1:X)) z u))) (((x*y)*y)*(R (b ((x*y)*y) (x*y)) z u)) (((x*y)*(R (b (x*y) x) z u))*y) (Eq.symm (e281 (x*y) y z u)) (e924 (x*y) y x z u)))
theorem e21636 [Identities X] (x y z u : X) : ((x*(y*(R (b y (1:X)) z u)))*y) = ((x*y)*(y*(R (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e281 x y z u))) (e21635 x y z u))
theorem e21637 [Identities X] (x y z u : X) : (b (x*((y*(R (b y (1:X)) z u))*y)) ((x*y)*(y*(R (b y (1:X)) z u)))) = (a x (y*(R (b y (1:X)) z u)) y) :=
  (e12977 ((x*y)*(y*(R (b y (1:X)) z u))) ((x*(y*(R (b y (1:X)) z u)))*y) (x*((y*(R (b y (1:X)) z u))*y)) (a x (y*(R (b y (1:X)) z u)) y) (Eq.symm (e21636 x y z u)) (e4587 x (y*(R (b y (1:X)) z u)) y))
theorem e21638 [Identities X] (x y z u : X) : (b (x*(y*(y*(R (b y (1:X)) z u)))) ((x*y)*(y*(R (b y (1:X)) z u)))) = (a x (y*(R (b y (1:X)) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) ((x*y)*(y*(R (b y (1:X)) z u))))) (e736 y z u))) (e21637 x y z u))
theorem e21639 [Identities X] (x y z u : X) : (a x (y*(R (b y (1:X)) z u)) y) = (a x y (y*(R (b y (1:X)) z u))) :=
  (Eq.symm (e13324 x y (y*(R (b y (1:X)) z u)) (a x (y*(R (b y (1:X)) z u)) y) (e21638 x y z u)))
theorem e21640 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (y*(R (b y (1:X)) z u))) = (a x (a u z y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j y)) (Eq.symm (e21292 u z y)))) (e21639 x y z u)))
theorem e21641 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (a y z u) u) = (a x u (a y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x u j)) (Eq.symm (e21292 y z u)))) (e21640 x u z y)))
theorem e21642 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) x) = (y*x) :=
  (e12519 x (y*x) (b x (s x y)) (e12881 x y))
theorem e21643 [Identities X] [FlexibleAll X] (x y z : X) : (b x y) = (z*y) → (b y (s y z)) = x :=
  fun h1 => (e12494 (b y (s y z)) y x (Eq.trans (e21642 y z) (Eq.symm h1)))
theorem e21644 [Identities X] [FlexibleAll X] (x y z : X) : (b x (1:X)) = ((b y (1:X))*z) → ((b z (1:X))*y) = x :=
  fun h1 => (e12494 ((b z (1:X))*y) (1:X) x (Eq.trans (e13108 z y) (Eq.symm h1)))
theorem e21645 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (a x y z)) = (1:X) :=
  (Eq.symm (e12426 (L (a x y z) (b x (1:X)) x) (a x y z) (a x (b x (1:X)) (a x y z)) (e13154 x y z (b x (1:X))) (e21336 (a x y z) x)))
theorem e21646 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (a y z x)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) j)) (e21286 x z y))) (e21645 x z (b (y*z) (x*z))))
theorem e21647 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (a y z x)) (1:X)) = ((b (a y z x) (1:X))*x) :=
  (e12977 (1:X) (a x (b x (1:X)) (a y z x)) (b x (a y z x)) ((b (a y z x) (1:X))*x) (Eq.symm (e21646 x y z)) (e18616 x (a y z x)))
theorem e21648 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(a y z x)) = (b x (a y z x)) :=
  (e21644 (b x (a y z x)) (a y z x) x (e21647 x y z))
theorem e21649 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y z) (s (a x y z) (b z (1:X)))) = z :=
  (e21643 z (a x y z) (b z (1:X)) (Eq.symm (e21648 z x y)))
theorem e21650 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (R (b x (1:X)) (a y z x) u) (a y z x) u) = (a u (a y z x) x) :=
  (Eq.trans (e21420 (b x (1:X)) (a y z x) u) (congrArg (fun j : X => (a u (a y z x) j)) (e21649 y z x)))
theorem e21651 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b x (1:X)) (a y z x) u) = (a u (a y z x) x) :=
  (e12526 (a (b x (1:X)) (a y z x) u) (a (R (b x (1:X)) (a y z x) u) (a y z x) u) (a u (a y z x) x) (Eq.symm (e20861 (b x (1:X)) (a y z x) u)) (e21650 x y z u))
theorem e21652 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b x (1:X)) (a y z x) u) = (a u x (a y z x)) :=
  (Eq.symm (e12439 (a u x (a y z x)) (a u (a y z x) x) (a (b x (1:X)) (a y z x) u) (Eq.symm (e21641 u y z x)) (e21651 x y z u)))
theorem e21653 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b x (1:X)) (a y z x) u) = (a (a x x u) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) j u)) (Eq.symm (e21292 y z x)))) (e21628 x z y u))
theorem e21654 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (a x x y) z u) = (a y x (a u z x)) :=
  (Eq.symm (e12526 (a y x (a u z x)) (a (b x (1:X)) (a u z x) y) (a (a x x y) z u) (Eq.symm (e21652 x u z y)) (e21653 x u z y)))
theorem e21655 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (a x y y) z (b z u)) = (a x y (a (b u z) z y)) :=
  (e12526 (a (a x y y) z (b z u)) (a (a y y x) z (b u z)) (a x y (a (b u z) z y)) (e21634 x y z u) (e21654 y x z (b u z)))
theorem e21656 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (a (b y z) y x) u) = (a u x (a (b z y) y x)) :=
  (Eq.symm (e12526 (a u x (a (b z y) y x)) (a (a u x x) y (b y z)) (a x (a (b y z) y x) u) (Eq.symm (e21655 u x y z)) (e21632 u x y (b y z))))
theorem e21657 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (a (b (z*u) z) z y)) = (a y (a u z y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a y (a j z y) x)) (e9 z u))) (e21656 y z (z*u) x)))
theorem e21658 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (a (b z (s z u)) z y)) = (a y (a u z y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (a j z y))) (e12760 z u))) (e21657 x y z u))
theorem e21659 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (a y z x) u) = (a u x (a x z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a u x j)) (e21633 z y x))) (e21658 u x z y)))
theorem e21660 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (a x y y) z u) = (a x y (a y z u)) :=
  (e12526 (a (a x y y) z u) (a y (a u z y) x) (a x y (a y z u)) (e21632 x y z u) (e21659 y u z x))
theorem e21661 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (a x y y) z u) = (1:X) :=
  (Eq.symm (e12439 (1:X) (a x y (a y z u)) (a (a x y y) z u) (Eq.symm (e21584 x y z u)) (e21660 x y z u)))
theorem e21662 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (a z z u)) = (1:X) :=
  (e12526 (a x y (a z z u)) (a (a u z z) y x) (1:X) (Eq.symm (e21423 u z y x)) (e21661 u z y x))
theorem e21663 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (a x x y) z u) = (a x x y) :=
  (e265 u z (a x x y) (e21662 u z x y))
theorem e21664 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x x (L y z u)) = (a x x y) :=
  (e12526 (a x x (L y z u)) (L (a x x y) z u) (a x x y) (e21294 x x y z u) (e21663 x y z u))
theorem e21665 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x y (a z u u)) = x :=
  (e265 (a z u u) y x (e21661 z u y x))
theorem e21666 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x y (a z z u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e21290 z z u))) (e21665 x y (b z (s (z*z) u)) z))
theorem e21667 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((b x (1:X))*(a y y z)) = (b x (a y y z)) :=
  (Eq.symm (e12526 (b x (a y y z)) (L ((b x (1:X))*(a y y z)) x (a y y z)) ((b x (1:X))*(a y y z)) (Eq.symm (e21617 x (a y y z))) (e21666 ((b x (1:X))*(a y y z)) x y z)))
theorem e21668 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((a x x y)*(b z (1:X))) = (b z (a x x y)) :=
  (e18712 (b z (1:X)) x y (b z (a x x y)) (e21667 z x y))
theorem e21669 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (((a x x y)*z)*u) = ((a x x y)*(z*u)) :=
  (e21070 u (L u (z*(K (b (1:X) (1:X)) (1:X))) (a x x y)) ((a x x y)*z) ((a x x y)*(z*u)) (Eq.symm (e21666 u (z*(K (b (1:X) (1:X)) (1:X))) x y)) (Eq.symm (e8388 u z (1:X) (a x x y))))
theorem e21670 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a x x y)*((b z (1:X))*u)) = ((b z (a x x y))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e21668 x y z))) (e21669 x y (b z (1:X)) u)))
theorem e21671 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a x x y)*(L z u (b u (1:X)))) = ((b u (a x x y))*(u*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*j)) (e12529 u z))) (e21670 x y u (u*z)))
theorem e21672 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (((a x x y)*z)*u) = w → ((a x x y)*(z*u)) = w :=
  fun h1 => (e13194 (a x x y) z u w (Eq.trans (congrArg (fun j : X => (((a x x y)*z)*j)) (e21666 u z x y)) h1))
theorem e21673 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (((a x x y)*(z*u))*(b u (1:X))) = (L ((a x x y)*z) u (b u (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b u (1:X)))) (e21669 x y z u))) (e12698 ((a x x y)*z) u))
theorem e21674 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a x x y)*((z*u)*(b u (1:X)))) = (L ((a x x y)*z) u (b u (1:X))) :=
  (e21672 x y (z*u) (b u (1:X)) (L ((a x x y)*z) u (b u (1:X))) (e21673 x y z u))
theorem e21675 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((a x x y)*z) u (b u (1:X))) = ((a x x y)*(L z u (b u (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*j)) (e12698 z u))) (e21674 x y z u)))
theorem e21676 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((a x x y)*z) u (b u (1:X))) = ((b u (a x x y))*(u*z)) :=
  (Eq.symm (e12439 ((b u (a x x y))*(u*z)) ((a x x y)*(L z u (b u (1:X)))) (L ((a x x y)*z) u (b u (1:X))) (Eq.symm (e21671 x y z u)) (e21675 x y z u)))
theorem e21677 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*(a z u u))) ((a z u u)*(x*y))) = (a x y (a z u u)) :=
  (e12977 ((a z u u)*(x*y)) ((x*y)*(a z u u)) (x*(y*(a z u u))) (a x y (a z u u)) (e17799 z u (x*y)) (e4587 x y (a z u u)))
theorem e21678 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (a z u u)) = (1:X) :=
  (e21591 (a z u u) y x (1:X) (e21661 z u y (b x (1:X))))
theorem e21679 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (x*(y*(a z u u))) ((a z u u)*(x*y))) = (1:X) :=
  (e12526 (b (x*(y*(a z u u))) ((a z u u)*(x*y))) (a x y (a z u u)) (1:X) (e21677 x y z u) (e21678 x y z u))
theorem e21680 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (((a x y y)*z)*u) = ((a x y y)*(z*u)) :=
  (e21070 u (L u (z*(K (b (1:X) (1:X)) (1:X))) (a x y y)) ((a x y y)*z) ((a x y y)*(z*u)) (Eq.symm (e21665 u (z*(K (b (1:X) (1:X)) (1:X))) x y)) (Eq.symm (e8388 u z (1:X) (a x y y))))
theorem e21681 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(a y z z))*u) = ((a y z z)*(x*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e17799 y z x))) (e21680 y z x u))
theorem e21682 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*(a z u u))) ((x*(a z u u))*y)) = (a x (a z u u) y) :=
  (Eq.symm (Eq.trans (e267 x (a z u u) y) (congrArg (fun j : X => (b (x*j) ((x*(a z u u))*y))) (e17799 z u y))))
theorem e21683 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (x*(y*(a z u u))) ((a z u u)*(x*y))) = (a x (a z u u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(a z u u))) j)) (e21681 x z u y))) (e21682 x y z u))
theorem e21684 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (a y z z) u) = (1:X) :=
  (Eq.symm (e12526 (1:X) (b (x*(u*(a y z z))) ((a y z z)*(x*u))) (a x (a y z z) u) (Eq.symm (e21679 x u y z)) (e21683 x u y z)))
theorem e21685 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x (a y z z) u) = x :=
  (e265 u (a y z z) x (e21684 u y z x))
theorem e21686 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x (a y y z) u) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j u)) (e21290 y y z))) (e21685 x (b y (s (y*y) z)) y u))
theorem e21687 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(a y y z))*u) = (x*((a y y z)*u)) :=
  (e21070 u (L u (a y y z) x) (x*(a y y z)) (x*((a y y z)*u)) (Eq.symm (e21686 u y z x)) (Eq.symm (e30 u (a y y z) x)))
theorem e21688 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((b x (1:X))*((a y y z)*u)) = ((b x (a y y z))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e21667 x y z))) (e21687 (b x (1:X)) y z u)))
theorem e21689 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((a x x y)*z) u (b u (1:X))) = (u*((b u (a x x y))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (u*j)) (e21688 u x y z))) (e12732 u ((a x x y)*z))))
theorem e21690 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((b x (a y y z))*(x*u)) = (x*((b x (a y y z))*u)) :=
  (e12526 ((b x (a y y z))*(x*u)) (L ((a y y z)*u) x (b x (1:X))) (x*((b x (a y y z))*u)) (Eq.symm (e21676 y z u x)) (e21689 y z u x))
theorem e21691 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (b x (s y x))) = (b y (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e12876 x y))) (e20142 x y))
theorem e21692 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b y (s z y))) = (b z (s z y)) → (b y z) = x :=
  fun h1 => (e12494 (b y z) (b y (s z y)) x (Eq.trans (e21691 y z) (Eq.symm h1)))
theorem e21693 [FlexibleAll X] (x y z : X) : (s (T x y) y) = z → (b y x) = z :=
  fun h1 => (Eq.symm (e13326 (b y x) y z (Eq.trans (congrArg (fun j : X => (s j y)) (Eq.symm (e12473 x y))) h1)))
theorem e21694 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T ((a x x y)*z) u) = ((T z u)*(a x x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T z u)*j)) (e17208 x y (u*z)))) (e21168 z u (a x x y))))
theorem e21695 [Identities X] (x y z : X) : (T ((s x y)*(K y z)) y) = ((b y x)*(K y z)) :=
  (Eq.trans (e2715 (s x y) y z) (congrArg (fun j : X => (j*(K y z))) (e43 x y)))
theorem e21696 [Identities X] (x y z u : X) : (T ((s x y)*(K y z)) y) = (u*(K y z)) → (b y x) = u :=
  fun h1 => (e18 (b y x) (K y z) u (Eq.trans (Eq.symm (e21695 x y z)) h1))
theorem e21697 [Identities X] [FlexibleAll X] (x y z : X) : (s x (a y y z)) = (b (a y y z) x) :=
  (Eq.symm (e21696 x (a y y z) (1:X) (s x (a y y z)) (e17408 ((s x (a y y z))*(K (a y y z) (1:X))) y z)))
theorem e21698 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (b y (b (a z z u) x))) = ((a z z u)*y) :=
  (e21049 (b y (b (a z z u) x)) (L (b y (b (a z z u) x)) y (a z z u)) ((a z z u)*y) x (Eq.symm (e21666 (b y (b (a z z u) x)) y z u)) (Eq.symm (e212 y (a z z u) x)))
theorem e21699 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (b y (s x (a z z u)))) = ((a z z u)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (b y j))) (Eq.symm (e21697 x z u)))) (e21698 x y z u))
theorem e21700 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (x*(a y y z)) (b u x)) = ((a y y z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(a y y z)) (b u j))) (e15 x (a y y z)))) (e21699 (x*(a y y z)) u y z))
theorem e21701 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s ((T x y)*(a z z u)) y) = ((a z z u)*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((T x y)*(a z z u)) j)) (e18021 y x))) (e21700 (T x y) z u (b y x)))
theorem e21702 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (T ((a x x y)*z) u) u) = ((a x x y)*(b u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j u)) (Eq.symm (e21694 x y z u)))) (e21701 z u x y))
theorem e21703 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x ((a y y z)*u)) = ((a y y z)*(b x u)) :=
  (e21693 ((a y y z)*u) x ((a y y z)*(b x u)) (e21702 y z u x))
theorem e21704 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a x x y)*(b z (b (a x x y) u))) = (b z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b z j)) (e3 (a x x y) u))) (e21703 z x y (b (a x x y) u))))
theorem e21705 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x x y) (b z u)) = (b z (b (a x x y) u)) :=
  (e117 (a x x y) (b z (b (a x x y) u)) (b z u) (e21704 x y z u))
theorem e21706 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (b x (b (a y y z) (b u w))) x u) = (b (u*x) (b (a y y z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x u)) (Eq.symm (e21705 y z u w)))) (e212 x u (b (a y y z) w)))
theorem e21707 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L x y (a z z u)) = w → x = w :=
  fun h1 => (e12492 x y (a z z u) w (Eq.trans h1 (Eq.symm (e21666 w y z u))))
theorem e21708 (x y z u w : X) : (b (x*(y*z)) (x*(y*(z*u)))) = w → (L (L u z y) (y*z) x) = w :=
  fun h1 => (e12499 x (y*z) (L u z y) w (Eq.trans (congrArg (fun j : X => (b (x*(y*z)) (x*j))) (e37 y z u)) h1))
theorem e21709 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b ((a x x y)*(z*u)) (((a x x y)*z)*(u*w))) = (L w u ((a x x y)*z)) :=
  (Eq.symm (Eq.trans (e30 w u ((a x x y)*z)) (congrArg (fun j : X => (b j (((a x x y)*z)*(u*w)))) (e21669 x y z u))))
theorem e21710 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b ((a x x y)*(z*u)) ((a x x y)*(z*(u*w)))) = (L w u ((a x x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x x y)*(z*u)) j)) (e21669 x y z (u*w)))) (e21709 x y z u w))
theorem e21711 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (L x y z) (z*y) (a u u w)) = (L x y ((a u u w)*z)) :=
  (e21708 (a u u w) z y x (L x y ((a u u w)*z)) (e21710 u w z y x))
theorem e21712 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L x y ((a z z u)*w)) = (L x y w) :=
  (Eq.symm (e21707 (L x y w) (w*y) z u (L x y ((a z z u)*w)) (e21711 x y w z u)))
theorem e21713 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L x y (z*(a u u w))) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e18732 u w z))) (e21712 x y u w z))
theorem e21714 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b ((a x x y)*z) u) = (b z (b (a x x y) u)) :=
  (e12526 (b ((a x x y)*z) u) (L (b z (b (a x x y) u)) z (a x x y)) (b z (b (a x x y) u)) (Eq.symm (e212 z (a x x y) u)) (e21666 (b z (b (a x x y) u)) z x y))
theorem e21715 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (b (x*((a y y z)*u)) (x*((a y y z)*(u*w)))) = v5 → (L w ((a y y z)*u) x) = v5 :=
  fun h1 => (e12499 x ((a y y z)*u) w v5 (Eq.trans (congrArg (fun j : X => (b (x*((a y y z)*u)) (x*j))) (e21669 y z u w)) h1))
theorem e21716 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*((a y y z)*u)) ((x*(a y y z))*(u*w))) = (L w u (x*(a y y z))) :=
  (Eq.symm (Eq.trans (e30 w u (x*(a y y z))) (congrArg (fun j : X => (b j ((x*(a y y z))*(u*w)))) (e21687 x y z u))))
theorem e21717 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*((a y y z)*u)) (x*((a y y z)*(u*w)))) = (L w u (x*(a y y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((a y y z)*u)) j)) (e21687 x y z (u*w)))) (e21716 x y z u w))
theorem e21718 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L x ((a y y z)*u) w) = (L x u (w*(a y y z))) :=
  (e21715 w y z u x (L x u (w*(a y y z))) (e21717 w y z u x))
theorem e21719 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (b ((a x x y)*z) (b u w)) z (u*(a x x y))) = (b (u*((a x x y)*z)) w) :=
  (Eq.symm (e12526 (b (u*((a x x y)*z)) w) (L (b ((a x x y)*z) (b u w)) ((a x x y)*z) u) (L (b ((a x x y)*z) (b u w)) z (u*(a x x y))) (Eq.symm (e212 ((a x x y)*z) u w)) (e21718 (b ((a x x y)*z) (b u w)) x y z u)))
theorem e21720 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (b x (b (a y y z) (b u w))) x (u*(a y y z))) = (b (u*((a y y z)*x)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (u*(a y y z)))) (e21714 y z x (b u w)))) (e21719 y z x u w))
theorem e21721 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (b x (b (a y y z) (b u w))) x u) = (b (u*((a y y z)*x)) w) :=
  (e12526 (L (b x (b (a y y z) (b u w))) x u) (L (b x (b (a y y z) (b u w))) x (u*(a y y z))) (b (u*((a y y z)*x)) w) (Eq.symm (e21713 (b x (b (a y y z) (b u w))) x u y z)) (e21720 x y z u w))
theorem e21722 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*((a y y z)*u)) w) = (b (x*u) (b (a y y z) w)) :=
  (Eq.symm (e12526 (b (x*u) (b (a y y z) w)) (L (b u (b (a y y z) (b x w))) u x) (b (x*((a y y z)*u)) w) (Eq.symm (e21706 u y z x w)) (e21721 u y z x w)))
theorem e21723 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x x y) (z*((a x x y)*u))) = (z*u) :=
  (e21692 (z*u) (a x x y) (z*((a x x y)*u)) (Eq.symm (e21722 z x y u (s (z*((a x x y)*u)) (a x x y)))))
theorem e21724 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x x y) (z*u)) = (z*(b (a x x y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x x y) (z*j))) (e3 (a x x y) u))) (e21723 x y z (b (a x x y) u)))
theorem e21725 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (a x x y) z) = (u*(b (a x x y) w)) → (u*w) = z :=
  fun h1 => (e12576 (a x x y) (u*w) z (Eq.trans (e21724 x y u w) (Eq.symm h1)))
theorem e21726 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((a x x y)*(b z (b (a x x y) u))) = w → (b z u) = w :=
  fun h1 => (Eq.symm (e12452 (a x x y) (b z u) w (Eq.trans (congrArg (fun j : X => ((a x x y)*j)) (e21705 x y z u)) h1)))
theorem e21727 [Identities X] [FlexibleAll X] (x y z u : X) : (s (L (x*y) z u) y) = (b y (L (y*x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L j z u) y)) (e12464 y x))) (e19780 (y*x) y z u))
theorem e21728 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((a x x y)*(b z (s (L (u*(a x x y)) w v5) (a x x y)))) = (b z (L ((a x x y)*u) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b z j))) (Eq.symm (e21727 u (a x x y) w v5)))) (e21704 x y z (L ((a x x y)*u) w v5)))
theorem e21729 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((a x x y)*(b z (b (a x x y) (L (u*(a x x y)) w v5)))) = (b z (L ((a x x y)*u) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b z j))) (e21697 (L (u*(a x x y)) w v5) x y))) (e21728 x y z u w v5))
theorem e21730 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (b x (L ((a y y z)*u) w v5)) = (b x (L (u*(a y y z)) w v5)) :=
  (Eq.symm (e21726 y z x (L (u*(a y y z)) w v5) (b x (L ((a y y z)*u) w v5)) (e21729 y z x u w v5)))
theorem e21731 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*y) (b (a z z u) (x*(y*w)))) = (b (a z z u) (L w y x)) :=
  (Eq.symm (e12977 (L w y x) (b (x*y) (x*(y*w))) (a z z u) (b (x*y) (b (a z z u) (x*(y*w)))) (e30 w y x) (e21704 z u (x*y) (x*(y*w)))))
theorem e21732 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*y) (x*(b (a z z u) (y*w)))) = (b (a z z u) (L w y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e21724 z u x (y*w)))) (e21731 x y z u w))
theorem e21733 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*y) (x*(y*(b (a z z u) w)))) = (b (a z z u) (L w y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (x*j))) (e21724 z u y w))) (e21732 x y z u w))
theorem e21734 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (b (a x x y) z) u w) = (b (a x x y) (L z u w)) :=
  (e12499 w u (b (a x x y) z) (b (a x x y) (L z u w)) (e21733 w u x y z))
theorem e21735 (x y z : X) : (b (x*((T y x)*(T z (y*x)))) (z*(y*x))) = (a x (T y x) (T z (y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((T y x)*(T z (y*x)))) j)) (e23 (y*x) z))) (e3394 x y (T z (y*x))))
theorem e21736 [Identities X] (x y z : X) : (b ((L x (T y z) z)*(y*z)) (x*(y*z))) = (a z (T y z) (T x (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(y*z)))) (e7063 z y x))) (e21735 z y x))
theorem e21737 [Identities X] (x y z : X) : (b ((L x y z)*(y*z)) (x*(y*z))) = (a z (T y z) (T x (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(y*z)) (x*(y*z)))) (e6362 x y z))) (e21736 x y z))
theorem e21738 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y x) (T z (y*x))) = (b ((z*y)*x) (z*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*(y*x)))) (e21170 z y x))) (e21737 z y x)))
theorem e21739 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y x) (T z (y*x))) = (b (z*y) (s (z*(y*x)) x)) :=
  (Eq.symm (e12439 (b (z*y) (s (z*(y*x)) x)) (b ((z*y)*x) (z*(y*x))) (a x (T y x) (T z (y*x))) (Eq.symm (e17381 z y x)) (e21738 x y z)))
theorem e21740 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x (T y x) (T z (x*y))) = (b (z*y) (s (z*(y*x)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y x) j)) (e21039 z y x))) (e21739 x y z))
theorem e21741 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b (x*y) (s (x*(y*z)) z)) = (a z y (T x (z*y))) :=
  (e12526 (b (x*y) (s (x*(y*z)) z)) (a z (T y z) (T x (z*y))) (a z y (T x (z*y))) (Eq.symm (e21740 z y x)) (e14871 z y (T x (z*y))))
theorem e21742 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (b (z*y) (s (z*(y*x)) x)) :=
  (e12439 (a x y z) (a x y (T z (x*y))) (b (z*y) (s (z*(y*x)) x)) (Eq.symm (e17834 x y z)) (e21741 z y x))
theorem e21743 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (L (b x (L x y z)) x (z*y)) :=
  (Eq.symm (e12439 (L (b x (L x y z)) x (z*y)) (b (z*y) (s (z*(y*x)) x)) (a x y z) (e17380 x y z) (e21742 x y z)))
theorem e21744 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x y (z*u)) = (a y u z) → (b y (L y u z)) = x :=
  fun h1 => (e12492 (b y (L y u z)) y (z*u) x (Eq.trans (Eq.symm (e21743 y u z)) (Eq.symm h1)))
theorem e21745 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (b x (L x y z)) :=
  (Eq.symm (e21744 (a x y z) x z y (e21583 x y z (z*y))))
theorem e21746 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L x y z) = (x*(a x y z)) :=
  (Eq.symm (e21070 (a x y z) (b x (L x y z)) x (L x y z) (e21745 x y z) rfl))
theorem e21747 [Identities X] (x y z u : X) : ((R x y z)*(b x (1:X))) = u → (b x (R x y z)) = u :=
  fun h1 => (Eq.symm (e12469 (b x (R x y z)) (b x (1:X)) u (Eq.trans (congrArg (fun j : X => (j*(b x (1:X)))) (e1366 x y z)) h1)))
theorem e21748 [Identities X] (x y z u : X) : ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) = u → (b x (R x y z)) = u :=
  fun h1 => (e21747 x y z u (Eq.trans (Eq.symm (e1367 x (1:X) y z)) h1))
theorem e21749 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y (b z (1:X))) = u → (b z (R z y x)) = u :=
  fun h1 => (e21748 z y x u (Eq.trans (Eq.symm (e21292 x y (b z (1:X)))) h1))
theorem e21750 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (b x (R x y z)) :=
  (Eq.symm (e21749 z y x (a x y z) (e21588 z y x)))
theorem e21751 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*(a x y z)) = u → (R x y z) = u :=
  fun h1 => (Eq.symm (e12452 x (R x y z) u (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e21750 x y z))) h1)))
theorem e21752 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x y z) = u → (R x y z) = u :=
  fun h1 => (e21751 x y z u (Eq.trans (Eq.symm (e21746 x y z)) h1))
theorem e21753 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (R (a x x y) z u) = (a x x y) :=
  (e21752 (a x x y) z u (a x x y) (e21663 x y z u))
theorem e21754 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x x y) (z*u)) = ((b (a x x y) z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*u))) (e21753 x y (b (a x x y) z) u))) (e3411 (a x x y) z u))
theorem e21755 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (a x x y) z) = ((b (a x x y) u)*w) → (u*w) = z :=
  fun h1 => (e12576 (a x x y) (u*w) z (Eq.trans (e21754 x y u w) (Eq.symm h1)))
theorem e21756 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((b (a x x y) z)*u) = (z*(b (a x x y) u)) :=
  (Eq.symm (e21755 x y ((b (a x x y) z)*u) z (b (a x x y) u) (e21724 x y (b (a x x y) z) u)))
theorem e21757 (x y z u w : X) : ((b x (x*(s y z)))*z) = (u*w) → (s y w) = u :=
  fun h1 => (e21387 y z u w (Eq.trans (congrArg (fun j : X => (j*z)) (Eq.symm (e9 x (s y z)))) h1))
theorem e21758 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (b (a y y z) u)) = ((a y y z)*(s x u)) :=
  (e21757 (a y y z) x u ((a y y z)*(s x u)) (b (a y y z) u) (e21756 y z ((a y y z)*(s x u)) u))
theorem e21759 [Identities X] (x y z u : X) : ((b x (1:X))*(L (b (b x (1:X)) (T y x)) z u)) = (b x (L (y*x) z u)) :=
  (Eq.trans (e290 x (T y x) z u) (congrArg (fun j : X => (b x (L j z u))) (e23 x y)))
theorem e21760 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(L (s y (b x (1:X))) z u)) = (b x (L (y*x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(L j z u))) (e17159 x y))) (e21759 x y z u))
theorem e21761 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((a x x y)*(b z ((b (a x x y) (1:X))*(L (s u (b (a x x y) (1:X))) w v5)))) = (b z (L (u*(a x x y)) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b z j))) (Eq.symm (e21760 (a x x y) u w v5)))) (e21704 x y z (L (u*(a x x y)) w v5)))
theorem e21762 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((a x x y)*(b z ((b (a x x y) (1:X))*(L ((a x x y)*(s u (1:X))) w v5)))) = (b z (L (u*(a x x y)) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b z ((b (a x x y) (1:X))*(L j w v5))))) (e21758 u x y (1:X)))) (e21761 x y z u w v5))
theorem e21763 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((a x x y)*(b z ((b (a x x y) (1:X))*(L ((a x x y)*u) w v5)))) = (b z (L (u*(a x x y)) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b z ((b (a x x y) (1:X))*(L ((a x x y)*j) w v5))))) (e50 u))) (e21762 x y z u w v5))
theorem e21764 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((a x x y)*(b z ((1:X)*(b (a x x y) (L ((a x x y)*u) w v5))))) = (b z (L (u*(a x x y)) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b z j))) (e21756 x y (1:X) (L ((a x x y)*u) w v5)))) (e21763 x y z u w v5))
theorem e21765 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((a x x y)*(b z ((1:X)*(L (b (a x x y) ((a x x y)*u)) w v5)))) = (b z (L (u*(a x x y)) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b z ((1:X)*j)))) (Eq.symm (e21734 x y ((a x x y)*u) w v5)))) (e21764 x y z u w v5))
theorem e21766 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((a x x y)*(b z ((1:X)*(L u w v5)))) = (b z (L (u*(a x x y)) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(b z ((1:X)*(L j w v5))))) (e9 (a x x y) u))) (e21765 x y z u w v5))
theorem e21767 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (b x (L (y*(a z z u)) w v5)) = ((a z z u)*(b x (L y w v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a z z u)*(b x j))) (e8 (L y w v5)))) (e21766 z u x y w v5)))
theorem e21768 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (b x (L ((a y y z)*u) w v5)) = ((a y y z)*(b x (L u w v5))) :=
  (e12526 (b x (L ((a y y z)*u) w v5)) (b x (L (u*(a y y z)) w v5)) ((a y y z)*(b x (L u w v5))) (e21730 x y z u w v5) (e21767 x u y z w v5))
theorem e21769 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L ((a x x y)*z) u w) = ((a x x y)*(L z u w)) :=
  (Eq.symm (e21725 (1:X) (1:X) (L ((a x x y)*z) u w) (a x x y) (L z u w) (e21768 (a (1:X) (1:X) (1:X)) x y z u w)))
theorem e21770 [Identities X] [FlexibleAll X] (x y : X) : ((a x x y)*(L y x x)) = y :=
  (e21071 (a x x y) (b (L y x x) y) y (L y x x) (Eq.symm (e19212 y x)) (e5824 y x x))
theorem e21771 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (L ((a x x y)*y) x x) = y :=
  (Eq.symm (e12439 y ((a x x y)*(L y x x)) (L ((a x x y)*y) x x) (Eq.symm (e21770 x y)) (e21769 x y y x x)))
theorem e21772 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (L ((a x x (L y z u))*y) z u) x x) = (L y z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x x)) (Eq.symm (e21769 x (L y z u) y z u)))) (e21771 x (L y z u)))
theorem e21773 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (x*((b x (a y y (L z x (b x (1:X)))))*z)) y y) = (L z x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y y)) (e21689 y (L z x (b x (1:X))) z x))) (e21772 y z x (b x (1:X))))
theorem e21774 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (x*(x*((b x (a y y (L (x*z) x (b x (1:X)))))*z))) y y) = (L (x*z) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) y y)) (e21690 x y (L (x*z) x (b x (1:X))) z))) (e21773 x y (x*z)))
theorem e21775 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (x*(x*((b x (a y y (x*z)))*z))) y y) = (L (x*z) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*(x*((b x j)*z))) y y)) (e21664 y (x*z) x (b x (1:X))))) (e21774 x y z))
theorem e21776 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (R (x*(R (b x (1:X)) y z)) u w) = (a z y (R x u w)) :=
  (e12439 (R (x*(R (b x (1:X)) y z)) u w) ((R x u w)*(R (b (R x u w) (1:X)) y z)) (a z y (R x u w)) (Eq.symm (e1514 x u w y z)) (e21292 z y (R x u w)))
theorem e21777 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (R z u w)) = (R (a x y z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (Eq.symm (e21292 x y z)))) (e21776 z y x u w)))
theorem e21778 [Identities X] (x y z u : X) : ((x*y)*z) = ((u*x)*y) → (R (T u (x*y)) x y) = z :=
  fun h1 => (e24 (x*y) (R (T u (x*y)) x y) z (Eq.trans (e138 x y u) (Eq.symm h1)))
theorem e21779 [Identities X] (x y z u : X) : (b (x*y) ((x*(a x z u))*y)) = (R (T (a x z u) (x*y)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (j*y))) (e8514 x z u))) (e2020 x y (a x z u)))
theorem e21780 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) ((x*(a x z u))*y)) = (R (a (T x (x*y)) z u) x y) :=
  (Eq.trans (e21779 x y z u) (congrArg (fun j : X => (R j x y)) (Eq.symm (e19689 x (x*y) z u))))
theorem e21781 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) ((x*(a x z u))*y)) = (R (a (T x y) z u) x y) :=
  (Eq.trans (e21780 x y z u) (congrArg (fun j : X => (R (a j z u) x y)) (e12458 x y)))
theorem e21782 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(R (a (T x y) z u) x y)) = ((x*(a x z u))*y) :=
  (e12642 (x*y) ((x*(a x z u))*y) (R (a (T x y) z u) x y) (e21781 x y z u))
theorem e21783 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(R (T (a x z u) y) x y)) = ((x*(a x z u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(R j x y))) (e19689 x y z u))) (e21782 x y z u))
theorem e21784 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(R (T (a x z u) y) x y)) = (((a x z u)*x)*y) :=
  (Eq.trans (e21783 x y z u) (congrArg (fun j : X => (j*y)) (Eq.symm (e8514 x z u))))
theorem e21785 [Identities X] [FlexibleAll X] (x y z u : X) : (R (T (a x y z) (x*u)) x u) = (R (T (a x y z) u) x u) :=
  (e21778 x u (R (T (a x y z) u) x u) (a x y z) (e21784 x u y z))
theorem e21786 [Identities X] (x y z : X) : (x*(y*(b (x*y) ((x*z)*y)))) = ((x*(L z y x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(L j y x))*y)) (e9 x z))) (e13195 x (x*z) y)))
theorem e21787 [Identities X] (x y z u : X) : (x*(y*(R (T (a x z u) (x*y)) x y))) = ((x*(L (a x z u) y x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*j))) (e21779 x y z u))) (e21786 x y (a x z u)))
theorem e21788 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(y*(R (T (a x z u) y) x y))) = ((x*(L (a x z u) y x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*j))) (e21785 x z u y))) (e21787 x y z u))
theorem e21789 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(L (a x y z) u x))*u) = (x*((R (a x y z) x u)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e56 u (a x y z) x u))) (e21788 x u y z)))
theorem e21790 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(a x y (L z u x)))*u) = (x*((R (a x y z) x u)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*u)) (Eq.symm (e21294 x y z u x)))) (e21789 x y z u))
theorem e21791 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(a x y (L z u x)))*u) = (x*((a x y (R z x u))*u)) :=
  (Eq.trans (e21790 x y z u) (congrArg (fun j : X => (x*(j*u))) (Eq.symm (e21777 x y z x u))))
theorem e21792 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*((a x y (R z x u))*u)) = ((x*(a x y z))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*u)) (e21526 x y z u))) (e21791 x y z u)))
theorem e21793 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*((a x y (L z x u))*u)) = ((x*(a x y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((a x y j)*u))) (e21171 z x u))) (e21792 x y z u))
theorem e21794 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(a x y z))*u) = (x*((a x y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*u))) (e21582 x y z u))) (e21793 x y z u)))
theorem e21795 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*((a x y z)*u)) = ((L x y z)*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (Eq.symm (e21746 x y z)))) (e21794 x y z u)))
theorem e21796 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L x y (b z x))*u) = (x*((a z y x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*u))) (e21625 x y z))) (e21795 x y (b z x) u)))
theorem e21797 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x (y*(a z z u))) = ((a z z u)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e18732 z u y))) (e21703 x z u y))
theorem e21798 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b x y) = ((a z z u)*(b x w)) → (w*(a z z u)) = y :=
  fun h1 => (e12576 x (w*(a z z u)) y (Eq.trans (e21797 x w z u) (Eq.symm h1)))
theorem e21799 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L ((a x x y)*z) u w) = ((L z u w)*(a x x y)) :=
  (Eq.symm (e21798 (1:X) (L ((a x x y)*z) u w) x y (L z u w) (e21768 (1:X) x y z u w)))
theorem e21800 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L ((a x x y)*z) u (b w z)) = (z*((a w u z)*(a x x y))) :=
  (Eq.symm (e12439 (z*((a w u z)*(a x x y))) ((L z u (b w z))*(a x x y)) (L ((a x x y)*z) u (b w z)) (Eq.symm (e21796 z u w (a x x y))) (e21799 x y z u (b w z))))
theorem e21801 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(a y y z)) u (b u (1:X))) = (u*((b u (a y y z))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u (b u (1:X)))) (e18732 y z x))) (e21689 y z x u))
theorem e21802 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y y)*z) = (u*(a x y y)) → u = z :=
  fun h1 => (e447 (a x y y) z u (Eq.trans (congrArg (fun j : X => ((a x y y)*j)) (e17798 z x y)) h1))
theorem e21803 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y y)*(z*(a y y x))) = z :=
  (e21070 (z*(a y y x)) ((s z y)*(L y y x)) (a x y y) z (Eq.symm (e21356 z y x)) (Eq.symm (e21351 z y x)))
theorem e21804 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(a y z z))*(a z z y)) = x :=
  (Eq.symm (e21802 y z ((x*(a y z z))*(a z z y)) x (e21803 y z (x*(a y z z)))))
theorem e21805 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x x y) z) = (z*(a y x x)) :=
  (e12977 z ((z*(a y x x))*(a x x y)) (a x x y) (z*(a y x x)) (Eq.symm (e21804 z y x)) (e18732 x y (z*(a y x x))))
theorem e21806 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b ((a x x y)*z) u) = (b (a x x y) (b z u)) :=
  (e12439 (b ((a x x y)*z) u) (b z (b (a x x y) u)) (b (a x x y) (b z u)) (e21714 x y z u) (e21705 x y z u))
theorem e21807 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x ((b y x)*(a z u u))) = ((a u u z)*y) :=
  (e21049 ((b y x)*(a z u u)) (b (a u u z) (b y x)) ((a u u z)*y) x (Eq.symm (e21805 u z (b y x))) (e21806 u z y x))
theorem e21808 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (s x y) = ((a z z u)*w) → ((b w x)*(a u z z)) = y :=
  fun h1 => (e12518 x ((b w x)*(a u z z)) y (Eq.trans (e21807 x w u z) (Eq.symm h1)))
theorem e21809 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (s (L x y z) (b u (L (b (a w w v5) x) y z))) = ((a w w v5)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L x y z) (b u j))) (Eq.symm (e21734 w v5 x y z)))) (e21698 (L x y z) u w v5))
theorem e21810 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (s (L x y z) (b u (L (x*(a w v5 v5)) y z))) = ((a v5 v5 w)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L x y z) (b u (L j y z)))) (e21805 v5 w x))) (e21809 x y z u v5 w))
theorem e21811 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (b x (L (y*(a z u u)) w v5)) = ((b x (L y w v5))*(a z u u)) :=
  (Eq.symm (e21808 (L y w v5) (b x (L (y*(a z u u)) w v5)) u z x (e21810 y w v5 x z u)))
theorem e21812 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (b x (L ((a y z z)*u) w v5)) = ((b x (L u w v5))*(a y z z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (L j w v5))) (Eq.symm (e17799 y z u)))) (e21811 x u y z w v5))
theorem e21813 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L ((a x y y)*z) u w) = ((L z u w)*(a x y y)) :=
  (Eq.symm (e21755 (1:X) (1:X) (L ((a x y y)*z) u w) (L z u w) (a x y y) (e21812 (a (1:X) (1:X) (1:X)) x y z u w)))
theorem e21814 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L ((a x y y)*z) u w) = ((a x y y)*(L z u w)) :=
  (Eq.symm (e12439 ((a x y y)*(L z u w)) ((L z u w)*(a x y y)) (L ((a x y y)*z) u w) (e17799 x y (L z u w)) (e21813 x y z u w)))
theorem e21815 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((a x y y)*(L (b (a x y y) z) u w)) = (L z u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e3 (a x y y) z))) (e21814 x y (b (a x y y) z) u w)))
theorem e21816 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (b (a x y y) z) u w) = (b (a x y y) (L z u w)) :=
  (Eq.symm (e117 (a x y y) (L (b (a x y y) z) u w) (L z u w) (e21815 x y z u w)))
theorem e21817 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a x y y)*(s (b (a x y y) z) u)) = (s z u) :=
  (Eq.symm (e21049 u (L u (b u (b (a x y y) z)) (a x y y)) ((a x y y)*(s (b (a x y y) z) u)) z (Eq.symm (e21665 u (b u (b (a x y y) z)) x y)) (Eq.symm (e9101 u (a x y y) z))))
theorem e21818 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (b (a x y y) z) u) = (b (a x y y) (s z u)) :=
  (Eq.symm (e117 (a x y y) (s (b (a x y y) z) u) (s z u) (e21817 x y z u)))
theorem e21819 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*y)*(a z u u)) = (x*(y*(a z u u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(a z u u)))) (e21665 x y z u))) (e21170 x y (a z u u))))
theorem e21820 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (R (s (s x (a y z z)) (u*w)) (u*w) (a y z z)) = (s x (u*(w*(a y z z)))) :=
  (Eq.trans (e87 x (a y z z) (u*w)) (congrArg (fun j : X => (s x j)) (e21819 u w y z)))
theorem e21821 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (R (s (b (a x y y) z) (u*w)) (u*w) (a x y y)) = (s z (u*(w*(a x y y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s j (u*w)) (u*w) (a x y y))) (e20141 z x y))) (e21820 z x y u w))
theorem e21822 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (R (b (a x y y) (s z (u*w))) (u*w) (a x y y)) = (s z (u*(w*(a x y y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (u*w) (a x y y))) (e21818 x y z (u*w)))) (e21821 x y z u w))
theorem e21823 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (R x y (a z u u)) = x :=
  (e21752 x y (a z u u) x (e21665 x y z u))
theorem e21824 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (R x y (a z u u)) = w → x = w :=
  fun h1 => (e12658 x y (a z u u) w (Eq.trans h1 (Eq.symm (e21823 w y z u))))
theorem e21825 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (s x (y*(z*(a u w w)))) = v5 → (b (a u w w) (s x (y*z))) = v5 :=
  fun h1 => (e21824 (b (a u w w) (s x (y*z))) (y*z) u w v5 (Eq.trans (e21822 u w x y z) h1))
theorem e21826 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x (y*(a z u u))) = ((b x y)*(a z u u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(a z u u)))) (e21823 x (b x y) z u))) (e3411 x y (a z u u)))
theorem e21827 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (L x y (b z (b (a u u w) v5))) = (L x y (b z v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e21704 u w z v5))) (e21712 x y u w (b z (b (a u u w) v5)))))
theorem e21828 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b y z)*y)) = u → (T x z) = u :=
  fun h1 => (e21044 x z y u (Eq.trans (congrArg (fun j : X => (T x j)) (e12473 z y)) h1))
theorem e21829 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (a y y z) u)) = (T x u) :=
  (Eq.symm (e21828 x (a y y z) u (T x (b (a y y z) u)) (e21232 x (b (a y y z) u) y z)))
theorem e21830 [Identities X] [FlexibleAll X] (x y z : X) : (b x (T y (b x (1:X)))) = z → (s y x) = z :=
  fun h1 => (Eq.symm (e12498 x (s y x) z (Eq.trans (congrArg (fun j : X => (b x j)) (Eq.symm (e13233 y x))) h1)))
theorem e21831 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (x*(a y y z)) u) = (b (a y y z) (b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e18732 y z x))) (e21806 y z x u))
theorem e21832 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x x y) (b z (T u (b (z*(a x x y)) (1:X))))) = (s u (z*(a x x y))) :=
  (Eq.symm (e21830 (z*(a x x y)) u (b (a x x y) (b z (T u (b (z*(a x x y)) (1:X))))) (e21831 z x y (T u (b (z*(a x x y)) (1:X))))))
theorem e21833 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x x y) (b z (T u (b (a x x y) (b z (1:X)))))) = (s u (z*(a x x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x x y) (b z j))) (e18715 u z (a x x y)))) (e21832 x y z u))

end AimBound.Cert
