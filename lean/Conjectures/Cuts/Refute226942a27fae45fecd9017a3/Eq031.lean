import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq030

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:5594. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e17385 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x (1:X))*((b y (1:X))*z)) ((b (y*x) (1:X))*z)) = (a (b x (1:X)) (b y (1:X)) z) :=
  (Eq.symm (Eq.trans (e267 (b x (1:X)) (b y (1:X)) z) (congrArg (fun j : X => (b ((b x (1:X))*((b y (1:X))*z)) (j*z))) (e13109 x y))))
theorem e17386 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x (1:X))*(b (y*z) (1:X))) ((b (z*x) (1:X))*(b y (1:X)))) = (a (b x (1:X)) (b z (1:X)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (1:X))*j) ((b (z*x) (1:X))*(b y (1:X))))) (e13109 z y))) (e17385 x z (b y (1:X))))
theorem e17387 [Identities X] [FlexibleAll X] (x y z : X) : (b (b ((x*y)*z) (1:X)) ((b (y*z) (1:X))*(b x (1:X)))) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (y*z) (1:X))*(b x (1:X))))) (e13109 z (x*y)))) (e17386 z x y))
theorem e17388 [Identities X] [FlexibleAll X] (x y z : X) : (b (b ((x*y)*z) (1:X)) (b (x*(y*z)) (1:X))) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b ((x*y)*z) (1:X)) j)) (e13109 (y*z) x))) (e17387 x y z))
theorem e17389 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*(y*z)) ((x*y)*z)) (1:X)) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (e12526 (b (s (x*(y*z)) ((x*y)*z)) (1:X)) (b (b ((x*y)*z) (1:X)) (b (x*(y*z)) (1:X))) (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (Eq.symm (e13112 ((x*y)*z) (x*(y*z)))) (e17388 x y z))
theorem e17390 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (x*y) (s (x*(y*z)) z)) (1:X)) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17384 x y z))) (e17389 x y z))
theorem e17391 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (L x y z)) x (z*y)) (1:X)) = (a (b x (1:X)) (b y (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e17380 x y z)))) (e17390 z y x))
theorem e17392 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) y) = (b (a x x y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17036 y x))) (e17151 y x)))
theorem e17393 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b y (1:X))) = (b (a x x y) (1:X)) :=
  (e12526 (a x x (b y (1:X))) (a x (b x (1:X)) y) (b (a x x y) (1:X)) (Eq.symm (e17154 x y)) (e17392 x y))
theorem e17394 [Identities X] [FlexibleAll X] (x y : X) : (x*(L (b x (1:X)) x y)) = (a x x (b y (1:X))) :=
  (e12526 (x*(L (b x (1:X)) x y)) (a x (b x (1:X)) y) (a x x (b y (1:X))) (e12906 x y) (e17154 x y))
theorem e17395 [Identities X] [FlexibleAll X] (x y : X) : (b x (a x x (b y (1:X)))) = (L (b x (1:X)) x y) :=
  (e117 x (L (b x (1:X)) x y) (a x x (b y (1:X))) (e17394 x y))
theorem e17396 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (a x x y) (1:X))) = (L (b x (1:X)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e17393 x y))) (e17395 x y))
theorem e17397 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) x y) = (b (R x x y) (1:X)) :=
  (e12526 (L (b x (1:X)) x y) (b x (b (a x x y) (1:X))) (b (R x x y) (1:X)) (Eq.symm (e17396 x y)) (e17211 x y))
theorem e17398 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) x y) = (b (L x x y) (1:X)) :=
  (Eq.trans (e17397 x y) (congrArg (fun j : X => (b j (1:X))) (e17216 x y)))
theorem e17399 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (1:X)) x y)*(L (L x x y) z u)) = (b (L x x y) (L (L x x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (L x x y) z u))) (Eq.symm (e17398 x y)))) (e16974 (L x x y) z u))
theorem e17400 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L x y z) (L (L x y z) u w)) = (b (L (b (L x u w) x) y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e13130 x y z u w))) (e17008 (L x y z) u w)))
theorem e17401 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L x y z)*(b (L (b (L x u w) x) y z) (1:X))) = (L (L x y z) u w) :=
  (e12642 (L x y z) (L (L x y z) u w) (b (L (b (L x u w) x) y z) (1:X)) (e17400 x y z u w))
theorem e17402 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (L x y z) (L (L x y z) u w)) = v5 → (b (L (b (L x u w) x) y z) (1:X)) = v5 :=
  fun h1 => (e12442 (L x y z) (b (L (b (L x u w) x) y z) (1:X)) v5 (Eq.trans (congrArg (fun j : X => (b (L x y z) j)) (e17401 x y z u w)) h1))
theorem e17403 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (b x (1:X)) x y)*(L (L x x y) z u)) = w → (b (L (b (L x z u) x) x y) (1:X)) = w :=
  fun h1 => (e17402 x x y z u w (Eq.trans (Eq.symm (e17399 x y z u)) h1))
theorem e17404 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (L x y z) x) x u) (1:X)) = (L (b x (L x y z)) x u) :=
  (e17403 x u y z (L (b x (L x y z)) x u) (e17337 x u y z))
theorem e17405 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (L x y z)) x u) (1:X)) = (L (b (L x y z) x) x u) :=
  (e12731 (L (b (L x y z) x) x u) (L (b x (L x y z)) x u) (e17404 x y z u))
theorem e17406 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (L x y z) x) x (z*y)) = (a (b x (1:X)) (b y (1:X)) (b z (1:X))) :=
  (Eq.symm (e12526 (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (b (L (b x (L x y z)) x (z*y)) (1:X)) (L (b (L x y z) x) x (z*y)) (Eq.symm (e17391 x y z)) (e17405 x y z (z*y))))
theorem e17407 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a x x y)) = z → (L x x y) = z :=
  fun h1 => (e12609 x (L x x y) z (Eq.trans (congrArg (fun j : X => (x*j)) (e17218 x y)) h1))
theorem e17408 [Identities X] [FlexibleAll X] (x y z : X) : (T x (a y y z)) = x :=
  (e1 (a y y z) x (e17208 y z x))
theorem e17409 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*z) = u → (z*(a x x y)) = u :=
  fun h1 => (e12580 (a x x y) z u (Eq.trans (congrArg (fun j : X => ((a x x y)*j)) (e17408 z x y)) h1))
theorem e17410 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (y*(b (x*y) (1:X)))) = (x*(L (b x (1:X)) y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e17043 x y))) (e12872 x y (b y (1:X))))
theorem e17411 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(b (y*x) (1:X))) (1:X)) = (L y x (b x (1:X))) :=
  (Eq.symm (e12439 (L y x (b x (1:X))) ((y*x)*(b x (1:X))) (b (x*(b (y*x) (1:X))) (1:X)) (Eq.symm (e12698 y x)) (e13110 x (y*x))))
theorem e17412 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (y*(b (z*y) (1:X)))) = (b (s (L z y (b y (1:X))) x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j x) (1:X))) (e17411 y z))) (e17040 (y*(b (z*y) (1:X))) x)))
theorem e17413 [Identities X] [FlexibleAll X] (x y : X) : (b (s (L x y (b y (1:X))) x) (1:X)) = (x*(L (b x (1:X)) y (b y (1:X)))) :=
  (Eq.symm (e12526 (x*(L (b x (1:X)) y (b y (1:X)))) (b (b x (1:X)) (y*(b (x*y) (1:X)))) (b (s (L x y (b y (1:X))) x) (1:X)) (Eq.symm (e17410 x y)) (e17412 x y x)))
theorem e17414 [Identities X] [FlexibleAll X] (x y : X) : (b (s (L x y (b y (1:X))) x) (1:X)) = (x*(y*(b (x*y) (1:X)))) :=
  (Eq.trans (e17413 x y) (congrArg (fun j : X => (x*j)) (e17043 x y)))
theorem e17415 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (L x y (b y (1:X)))) (1:X)) = (x*(y*(b (x*y) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e9021 x y (b y (1:X))))) (e17414 x y))
theorem e17416 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(b (x*y) (1:X)))) = (b (a x y (b y (1:X))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e16982 x y))) (e17415 x y)))
theorem e17417 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(b (x*y) (1:X)))) = (a y (b y (1:X)) x) :=
  (Eq.symm (e12439 (a y (b y (1:X)) x) (b (a x y (b y (1:X))) (1:X)) (x*(y*(b (x*y) (1:X)))) (Eq.symm (e17151 x y)) (e17416 x y)))
theorem e17418 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y (b y (1:X))) (1:X)) = z → (a y (b y (1:X)) x) = z :=
  fun h1 => (e17109 (a y (b y (1:X)) x) z (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e17010 y x)) h1))
theorem e17419 [Identities X] [FlexibleAll X] (x y z : X) : (x*(y*(b (x*y) (1:X)))) = z → (a y (b y (1:X)) x) = z :=
  fun h1 => (e17418 x y z (Eq.trans (Eq.symm (e17416 x y)) h1))
theorem e17420 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(L (b (L x y z) (1:X)) u (b u (1:X)))) = (L (x*(R (b x (1:X)) u (b u (1:X)))) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e15245 (b (L x y z) (1:X)) u))) (e288 x y z u (b u (1:X))))
theorem e17421 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(u*(b ((L x y z)*u) (1:X)))) = (L (x*(R (b x (1:X)) u (b u (1:X)))) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e17043 (L x y z) u))) (e17420 x y z u))
theorem e17422 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(R (b x (1:X)) y (b y (1:X)))) z u) = (a y (b y (1:X)) (L x z u)) :=
  (Eq.symm (e17419 (L x z u) y (L (x*(R (b x (1:X)) y (b y (1:X)))) z u) (e17421 x z u y)))
theorem e17423 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(L (b x (1:X)) y (b y (1:X)))) z u) = (a y (b y (1:X)) (L x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) z u)) (e15245 (b x (1:X)) y))) (e17422 x y z u))
theorem e17424 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(y*(b (x*y) (1:X)))) z u) = (a y (b y (1:X)) (L x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) z u)) (e17043 x y))) (e17423 x y z u))
theorem e17425 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (L y z u)) = (L (a x (b x (1:X)) y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e17417 y x))) (e17424 y x z u)))
theorem e17426 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (L y z u)) = (L (a x x (b y (1:X))) z u) :=
  (Eq.trans (e17425 x y z u) (congrArg (fun j : X => (L j z u)) (e17154 x y)))
theorem e17427 [Identities X] [FlexibleAll X] (x y z u : X) : (T (a x x y) z) = (a x x (T y u)) :=
  (Eq.symm (e12439 (a x x (T y u)) (a x x y) (T (a x x y) z) (e17072 x y u) (e17208 x y z)))
theorem e17428 [Identities X] (x y : X) : (T x (1:X)) = y → x = y :=
  fun h1 => (e12483 x (1:X) y (Eq.trans h1 (Eq.symm (e525 y))))
theorem e17429 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (T y z)) = u → (a x x y) = u :=
  fun h1 => (e17428 (a x x y) u (Eq.trans (e17427 x y (1:X) z) h1))
theorem e17430 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (1:X))) = z → (a y y x) = z :=
  fun h1 => (e17429 y x (1:X) z (Eq.trans (Eq.symm (e17071 x y (1:X))) h1))
theorem e17431 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) y) = z → (a x x (b y (1:X))) = z :=
  fun h1 => (e17430 (b y (1:X)) x z (Eq.trans (e17153 y x) h1))
theorem e17432 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (a x x (b y (1:X))) z u) = w → (a x x (b (L y z u) (1:X))) = w :=
  fun h1 => (e17431 x (L y z u) w (Eq.trans (e17426 x y z u) h1))
theorem e17433 [Identities X] [FlexibleAll X] (x y z : X) : (R (b x (1:X)) y (b z (1:X))) = (b (L x (b y (1:X)) z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (b x (1:X)) j (b z (1:X)))) (e12437 y))) (e13120 x (b y (1:X)) z))
theorem e17434 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (a x (b x (1:X)) y) (1:X)) z (b u (1:X))) = (b (a x (b x (1:X)) (L y (b z (1:X)) u)) (1:X)) :=
  (Eq.trans (e17433 (a x (b x (1:X)) y) z u) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e17425 x y (b z (1:X)) u))))
theorem e17435 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (a x (b x (1:X)) y) (1:X)) z (b u (1:X))) = (a (L y (b z (1:X)) u) x (b x (1:X))) :=
  (Eq.symm (e12439 (a (L y (b z (1:X)) u) x (b x (1:X))) (b (a x (b x (1:X)) (L y (b z (1:X)) u)) (1:X)) (R (b (a x (b x (1:X)) y) (1:X)) z (b u (1:X))) (Eq.symm (e17010 x (L y (b z (1:X)) u))) (e17434 x y z u)))
theorem e17436 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x (b y (1:X)) z) u (b u (1:X))) = (R (a x u (b u (1:X))) y (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (b z (1:X)))) (e17010 u x))) (e17435 u x y z)))
theorem e17437 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x (b y (1:X)) z) u (b u (1:X))) = (R (a u u x) y (b z (1:X))) :=
  (Eq.trans (e17436 x y z u) (congrArg (fun j : X => (R j y (b z (1:X)))) (e17036 x u)))
theorem e17438 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (a x x y) z (b u (1:X))) = w → (a x x (L y (b z (1:X)) u)) = w :=
  fun h1 => (e17430 (L y (b z (1:X)) u) x w (Eq.trans (e17437 y z u x) h1))
theorem e17439 [Identities X] [FlexibleAll X] (x y : X) : (R (b x (1:X)) x y) = (L (b x (1:X)) x y) :=
  (Eq.symm (e16899 (L (b x (1:X)) x y) (1:X) (L x (b x (1:X)) (b y (1:X))) (R (b x (1:X)) x y) (Eq.symm (e17219 x y)) (Eq.symm (e13123 x x y))))
theorem e17440 [Identities X] (x y z u : X) : (s (L x y z) x) = u → (b x (L x y z)) = u :=
  fun h1 => (e12594 (b x (L x y z)) x u (Eq.trans (congrArg (fun j : X => (s j x)) (e6688 x y z)) h1))
theorem e17441 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(R x y z)) = (b x (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(R j y z))) (e12437 x))) (e1368 x y z))
theorem e17442 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b (b x (1:X)) (1:X))*(R (b x (1:X)) y z)) (1:X)) = (s (b (R (b x (1:X)) y z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e17441 (b x (1:X)) y z)))) (e17041 x (R (b x (1:X)) y z)))
theorem e17443 [Identities X] [FlexibleAll X] (x y z : X) : (s (b (R (b x (1:X)) y z) (1:X)) x) = (b (x*(R (b x (1:X)) y z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(R (b x (1:X)) y z)) (1:X))) (e12437 x))) (e17442 x y z)))
theorem e17444 [Identities X] [FlexibleAll X] (x y z : X) : (s (L x (b y (1:X)) (b z (1:X))) x) = (b (x*(R (b x (1:X)) y z)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (Eq.symm (e13123 x y z)))) (e17443 x y z))
theorem e17445 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(R (b x (1:X)) y z)) (1:X)) = (b x (L x (b y (1:X)) (b z (1:X)))) :=
  (Eq.symm (e17440 x (b y (1:X)) (b z (1:X)) (b (x*(R (b x (1:X)) y z)) (1:X)) (e17444 x y z)))
theorem e17446 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (x*(R (b x (1:X)) y z)) (b u (1:X)) (b w (1:X))) = (b (L (b x (L x (b y (1:X)) (b z (1:X)))) u w) (1:X)) :=
  (Eq.trans (e13119 (x*(R (b x (1:X)) y z)) u w) (congrArg (fun j : X => (b (L j u w) (1:X))) (e17445 x y z)))
theorem e17447 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x (b y (1:X)) (b z (1:X))) x) = (x*(R (b x (1:X)) y z)) :=
  (e16899 (b (L x (b y (1:X)) (b z (1:X))) x) (1:X) (b x (L x (b y (1:X)) (b z (1:X)))) (x*(R (b x (1:X)) y z)) (e17008 x (b y (1:X)) (b z (1:X))) (e17445 x y z))
theorem e17448 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (L x y z) u w) (L x u w)) = (L (b (L x y z) x) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x u w))) (e190 x u w y z))) (e13130 x u w y z))
theorem e17449 [Identities X] [FlexibleAll X] (x y : X) : (L (b (L (b x (1:X)) x y) (1:X)) (L (b x (1:X)) x y) y) = x :=
  (Eq.symm (e12425 y x (s y (L (b x (1:X)) x y)) (L (b (L (b x (1:X)) x y) (1:X)) (L (b x (1:X)) x y) y) (Eq.symm (e349 y x)) (e13250 y (L (b x (1:X)) x y))))
theorem e17450 [Identities X] [FlexibleAll X] (x y : X) : (L (L x (b x (1:X)) (b y (1:X))) (L (b x (1:X)) x y) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L (b x (1:X)) x y) y)) (Eq.symm (e17219 x y)))) (e17449 x y))
theorem e17451 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (L x (b x (1:X)) (b y (1:X))) z u) (L (b x (1:X)) x y) y) = (L x z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e17450 x y))) (e190 (L x (b x (1:X)) (b y (1:X))) (L (b x (1:X)) x y) y z u)))
theorem e17452 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (L x (b x (1:X)) (b y (1:X))) z u) (L (L (L x (b x (1:X)) (b y (1:X))) z u) (L (b x (1:X)) x y) y)) = (b (L (b x (L x (b x (1:X)) (b y (1:X)))) z u) (1:X)) :=
  (Eq.trans (e17400 (L x (b x (1:X)) (b y (1:X))) z u (L (b x (1:X)) x y) y) (congrArg (fun j : X => (b (L (b j (L x (b x (1:X)) (b y (1:X)))) z u) (1:X))) (e17450 x y)))
theorem e17453 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (L x (b x (1:X)) (b y (1:X))) z u) (L x z u)) = (b (L (b x (L x (b x (1:X)) (b y (1:X)))) z u) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (L x (b x (1:X)) (b y (1:X))) z u) j)) (e17451 x y z u))) (e17452 x y z u))
theorem e17454 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (L x (b x (1:X)) (b y (1:X)))) z u) (1:X)) = (L (b (L x (b x (1:X)) (b y (1:X))) x) z u) :=
  (Eq.symm (e12526 (L (b (L x (b x (1:X)) (b y (1:X))) x) z u) (b (L (L x (b x (1:X)) (b y (1:X))) z u) (L x z u)) (b (L (b x (L x (b x (1:X)) (b y (1:X)))) z u) (1:X)) (Eq.symm (e17448 x (b x (1:X)) (b y (1:X)) z u)) (e17453 x y z u)))
theorem e17455 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (L x (b x (1:X)) (b y (1:X)))) z u) (1:X)) = (L (x*(R (b x (1:X)) x y)) z u) :=
  (Eq.trans (e17454 x y z u) (congrArg (fun j : X => (L j z u)) (e17447 x x y)))
theorem e17456 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (L x (b x (1:X)) (b y (1:X)))) z u) (1:X)) = (L (x*(L (b x (1:X)) x y)) z u) :=
  (Eq.trans (e17455 x y z u) (congrArg (fun j : X => (L (x*j) z u)) (e17439 x y)))
theorem e17457 [Identities X] [FlexibleAll X] (x y z u : X) : (R (x*(R (b x (1:X)) x y)) (b z (1:X)) (b u (1:X))) = (L (x*(L (b x (1:X)) x y)) z u) :=
  (e12526 (R (x*(R (b x (1:X)) x y)) (b z (1:X)) (b u (1:X))) (b (L (b x (L x (b x (1:X)) (b y (1:X)))) z u) (1:X)) (L (x*(L (b x (1:X)) x y)) z u) (e17446 x x y z u) (e17456 x y z u))
theorem e17458 [Identities X] [FlexibleAll X] (x y z u : X) : (R (x*(L (b x (1:X)) x y)) (b z (1:X)) (b u (1:X))) = (L (x*(L (b x (1:X)) x y)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*j) (b z (1:X)) (b u (1:X)))) (e17439 x y))) (e17457 x y z u))
theorem e17459 [Identities X] [FlexibleAll X] (x y z u : X) : (R (a x x (b y (1:X))) (b z (1:X)) (b u (1:X))) = (L (x*(L (b x (1:X)) x y)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b z (1:X)) (b u (1:X)))) (e17394 x y))) (e17458 x y z u))
theorem e17460 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(L (b x (1:X)) x y)) z u) = (a x x (L (b y (1:X)) (b (b z (1:X)) (1:X)) u)) :=
  (Eq.symm (e17438 x (b y (1:X)) (b z (1:X)) u (L (x*(L (b x (1:X)) x y)) z u) (e17459 x y z u)))
theorem e17461 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(L (b x (1:X)) x y)) z u) = (a x x (L (b y (1:X)) z u)) :=
  (Eq.trans (e17460 x y z u) (congrArg (fun j : X => (a x x (L (b y (1:X)) j u))) (e12437 z)))
theorem e17462 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y (1:X)) z u)) = (L (a x x (b y (1:X))) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e17394 x y))) (e17461 x y z u)))
theorem e17463 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y (1:X)) z u)) = (a x x (b (L y z u) (1:X))) :=
  (Eq.symm (e17432 x y z u (a x x (L (b y (1:X)) z u)) (Eq.symm (e17462 x y z u))))
theorem e17464 [Identities X] [FlexibleAll X] (x y z : X) : (L ((x*y)*(L (b (x*y) (1:X)) y x)) z (x*y)) = (x*(y*(b (x*y) (1:X)))) :=
  (Eq.symm (e12439 (x*(y*(b (x*y) (1:X)))) ((x*y)*(L (b (x*y) (1:X)) y x)) (L ((x*y)*(L (b (x*y) (1:X)) y x)) z (x*y)) (Eq.symm (e37 x y (b (x*y) (1:X)))) (e12863 (x*y) y x z)))
theorem e17465 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*(y*(b (x*y) (1:X)))) z (x*y)) = (x*(y*(b (x*y) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z (x*y))) (e37 x y (b (x*y) (1:X))))) (e17464 x y z))
theorem e17466 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (L y z (y*x))) = (y*(x*(b (y*x) (1:X)))) :=
  (Eq.symm (e12526 (y*(x*(b (y*x) (1:X)))) (L (y*(x*(b (y*x) (1:X)))) z (y*x)) (a x (b x (1:X)) (L y z (y*x))) (Eq.symm (e17465 y x z)) (e17424 y x z (y*x))))
theorem e17467 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (L y z (y*x))) = u → (a x (b x (1:X)) y) = u :=
  fun h1 => (e17419 y x u (Eq.trans (Eq.symm (e17466 x y z)) h1))
theorem e17468 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (L y z (y*x)) (1:X))) = (a x (b x (1:X)) y) :=
  (Eq.symm (e17467 x y z (a x x (b (L y z (y*x)) (1:X))) (e17154 x (L y z (y*x)))))
theorem e17469 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (L y z (y*x)) (1:X))) = u → (a x x (b y (1:X))) = u :=
  fun h1 => (e17431 x y u (Eq.trans (Eq.symm (e17468 x y z)) h1))
theorem e17470 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y (1:X)) z (y*x))) = u → (a x x (b y (1:X))) = u :=
  fun h1 => (e17469 x y z u (Eq.trans (Eq.symm (e17463 x y z (y*x))) h1))
theorem e17471 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (K x y)) (1:X)) = (T x (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e12956 x y))) (e14150 x (b y x)))
theorem e17472 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x (b x (1:X)) (L (T y z) u w)) = (a x (b x (1:X)) (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) j)) (Eq.symm (e41 y z u w)))) (e17068 x (L y u w) z))
theorem e17473 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x (b x (1:X)) (L (b y (K y z)) u w)) = (a x (b x (1:X)) (L (b y (1:X)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) (L j u w))) (e12956 y z))) (e17472 x (b y (1:X)) (b z y) u w))
theorem e17474 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (L (b y (1:X)) z u)) = (L (a y x (b x (1:X))) z u) :=
  (Eq.trans (e17425 x (b y (1:X)) z u) (congrArg (fun j : X => (L j z u)) (e17186 x y)))
theorem e17475 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x (b x (1:X)) (L (b y (K y z)) u w)) = (L (a y x (b x (1:X))) u w) :=
  (e12526 (a x (b x (1:X)) (L (b y (K y z)) u w)) (a x (b x (1:X)) (L (b y (1:X)) u w)) (L (a y x (b x (1:X))) u w) (e17473 x y z u w) (e17474 x y u w))
theorem e17476 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x (b x (1:X)) (L (b y (K y z)) u w)) = (L (a x x y) u w) :=
  (Eq.trans (e17475 x y z u w) (congrArg (fun j : X => (L j u w)) (e17036 y x)))
theorem e17477 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (b (L (b y (K y z)) u w) (1:X))) = (L (a x x y) u w) :=
  (e12526 (a x x (b (L (b y (K y z)) u w) (1:X))) (a x (b x (1:X)) (L (b y (K y z)) u w)) (L (a x x y) u w) (Eq.symm (e17154 x (L (b y (K y z)) u w))) (e17476 x y z u w))
theorem e17478 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (L (b (b y (K y z)) (1:X)) u w)) = (L (a x x y) u w) :=
  (Eq.symm (e12439 (L (a x x y) u w) (a x x (b (L (b y (K y z)) u w) (1:X))) (a x x (L (b (b y (K y z)) (1:X)) u w)) (Eq.symm (e17477 x y z u w)) (e17463 x (b y (K y z)) u w)))
theorem e17479 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (L (T y (b z y)) u w)) = (L (a x x y) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (L j u w))) (e17471 y z))) (e17478 x y z u w))
theorem e17480 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x (L (T y z) u w)) = v5 → (a x x (L y u w)) = v5 :=
  fun h1 => (e17429 x (L y u w) z v5 (Eq.trans (congrArg (fun j : X => (a x x j)) (Eq.symm (e41 y z u w))) h1))
theorem e17481 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (a x x y) z u) = w → (a x x (L y z u)) = w :=
  fun h1 => (e17480 x y (b (1:X) y) z u w (Eq.trans (e17479 x y (1:X) z u) h1))
theorem e17482 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (x*(L (b x (1:X)) x y)) z u) = w → (a x x (L (b y (1:X)) z u)) = w :=
  fun h1 => (e17481 x (b y (1:X)) z u w (Eq.trans (congrArg (fun j : X => (L j z u)) (Eq.symm (e17394 x y))) h1))
theorem e17483 [Identities X] (x y z u : X) : (L (x*(b (L x y z) u)) (L x y z) (z*y)) = (b (z*(y*x)) ((z*y)*(x*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L x y z) (z*y))) (e674 x y z u))) (e3506 x y z (x*u)))
theorem e17484 [Identities X] [FlexibleAll X] (x y : X) : (L (x*(L (b x (1:X)) x y)) (L x x y) (y*x)) = (b (y*(x*x)) ((y*x)*(x*(1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) (L x x y) (y*x))) (Eq.symm (e17398 x y)))) (e17483 x x y (1:X)))
theorem e17485 [Identities X] [FlexibleAll X] (x y : X) : (a x x (L (b y (1:X)) (L x x y) (y*x))) = (b (y*(x*x)) ((y*x)*(x*(1:X)))) :=
  (e17482 x y (L x x y) (y*x) (b (y*(x*x)) ((y*x)*(x*(1:X)))) (e17484 x y))
theorem e17486 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(y*y)) ((x*y)*(y*(1:X)))) = (a y y (b x (1:X))) :=
  (Eq.symm (e17470 y x (L y y x) (b (x*(y*y)) ((x*y)*(y*(1:X)))) (e17485 y x)))
theorem e17487 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(y*y)) ((x*y)*y)) = (a y y (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*y)) ((x*y)*j))) (e11 y))) (e17486 x y))
theorem e17488 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b y (1:X))) = (a y x x) :=
  (Eq.symm (e13324 y x x (a x x (b y (1:X))) (e17487 y x)))
theorem e17489 [Identities X] [FlexibleAll X] (x y : X) : (b (a x x y) (1:X)) = (a y x x) :=
  (e12526 (b (a x x y) (1:X)) (a x x (b y (1:X))) (a y x x) (Eq.symm (e17393 x y)) (e17488 x y))
theorem e17490 [Identities X] [FlexibleAll X] (x y : X) : (b (a x y y) (1:X)) = (a y y x) :=
  (e12731 (a y y x) (a x y y) (e17489 y x))
theorem e17491 [Identities X] (x y z : X) : ((L x y z)*x) = (x*(L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e3576 x y z))) (e23 (L x y z) x))
theorem e17492 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*(L x z u))) = ((b x y)*(L x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(L x z u)))) (e16973 x (b x y) z u))) (e3411 x y (L x z u)))
theorem e17493 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (y*z))*(L x z y)) = (b x (y*(z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e37 y z x))) (e17492 x (y*z) z y)))
theorem e17494 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (y*(z*x))) (T (y*z) x)) = (b ((s (y*z) x)*(L x z y)) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T (y*z) x))) (e17493 x y z))) (e12545 x (y*z) (L x z y)))
theorem e17495 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (y*(z*x))) (T (y*z) x)) = (b (s (y*(z*x)) x) (y*z)) :=
  (Eq.trans (e17494 x y z) (congrArg (fun j : X => (b j (y*z))) (e5354 y z x)))
theorem e17496 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*y) (s (x*(y*z)) z)) = u → (a x y z) = u :=
  fun h1 => (e12609 (x*y) (a x y z) u (Eq.trans (Eq.symm (e17361 x y z)) h1))
theorem e17497 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s (x*(y*z)) z) (x*y)) = u → (a x y z) = u :=
  fun h1 => (e17496 x y z u (Eq.trans (e17367 x y z) h1))
theorem e17498 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (y*(z*x))) (T (y*z) x)) = u → (a y z x) = u :=
  fun h1 => (e17497 y z x u (Eq.trans (Eq.symm (e17495 x y z)) h1))
theorem e17499 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (z*(y*x))) = u → (T (z*y) x) = u :=
  fun h1 => (e13049 (z*(y*x)) (T (z*y) x) u (Eq.trans (congrArg (fun j : X => (b j (z*(y*x)))) (Eq.symm (e13961 x y z))) h1))
theorem e17500 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (L (L x y z) u w) (z*(y*(L x u w)))) = v5 → (T (z*y) (L x u w)) = v5 :=
  fun h1 => (e17499 (L x u w) y z v5 (Eq.trans (congrArg (fun j : X => (b j (z*(y*(L x u w))))) (e190 x u w y z)) h1))
theorem e17501 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (L x y z) x u) (u*(x*(L x y z)))) = (x*(T u ((L x y z)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (L x y z) x u) (u*j))) (e17491 x y z))) (e14098 (L x y z) x u))
theorem e17502 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (R x x y) z u) (y*(x*(L x z u)))) = (x*(T y ((L x z u)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(x*(L x z u))))) (e168 x z u x y))) (e17501 x z u y))
theorem e17503 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (R x x y) z u) (y*(x*(L x z u)))) = (x*(T y (x*(L x z u)))) :=
  (Eq.trans (e17502 x y z u) (congrArg (fun j : X => (x*(T y j))) (e17491 x z u)))
theorem e17504 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (L x x y) z u) (y*(x*(L x z u)))) = (x*(T y (x*(L x z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j z u) (y*(x*(L x z u))))) (e17216 x y))) (e17503 x y z u))
theorem e17505 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T y (x*(L x z u)))) = (T (y*x) (L x z u)) :=
  (Eq.symm (e17500 x x y z u (x*(T y (x*(L x z u)))) (e17504 x y z u)))
theorem e17506 [Identities X] (x y z u w : X) : (b x ((L x y z)*u)) = w → ((L x y z)*(b x u)) = w :=
  fun h1 => (e12442 x ((L x y z)*(b x u)) w (Eq.trans (congrArg (fun j : X => (b x j)) (e3884 x y z u)) h1))
theorem e17507 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (x*(b (L x y z) u))) = (T x u) :=
  (e14436 x (b (L x y z) u) (T x u) (e17252 x y z u))
theorem e17508 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((L x y z)*u)) = (T x (x*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (x*j))) (e9 (L x y z) u))) (e17507 x y z ((L x y z)*u))))
theorem e17509 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((L x y z)*u)) = (b x (T x (x*u))) :=
  (Eq.trans (e2348 x ((L x y z)*u)) (congrArg (fun j : X => (b x j)) (e17508 x y z u)))
theorem e17510 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((L x y z)*u)) = w → (K x (x*u)) = w :=
  fun h1 => (e12625 x (x*u) w (Eq.trans (Eq.symm (e17509 x y z u)) h1))
theorem e17511 [Identities X] (x y z u : X) : (K x (T y (L x z u))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e3576 x z u))) (e2562 x (L x z u) y)))
theorem e17512 [Identities X] (x y z u : X) : (K x ((L x y z)*u)) = (K x (u*(L x y z))) :=
  (Eq.symm (e12526 (K x (u*(L x y z))) (K x (T ((L x y z)*u) (L x y z))) (K x ((L x y z)*u)) (Eq.symm (e4754 x (L x y z) u)) (e17511 x ((L x y z)*u) y z)))
theorem e17513 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(L x z u))) = (K x (x*y)) :=
  (Eq.symm (e17510 x z u y (K x (y*(L x z u))) (e17512 x z u y)))
theorem e17514 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(L x z u))) = (K x y) :=
  (Eq.symm (e12439 (K x y) (K x (x*y)) (K x (y*(L x z u))) (Eq.symm (e12907 x y)) (e17513 x y z u)))
theorem e17515 [Identities X] [FlexibleAll X] (x y z : X) : (K x (y*(z*x))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e37 y z x))) (e17514 x (y*z) z y))
theorem e17516 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (y*(z*x)))*(K x (y*z))) = (s (y*(z*x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (y*(z*x)))*j)) (e17515 x y z))) (e16131 x (y*(z*x))))
theorem e17517 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (y*(z*u)))*(K (y*(z*u)) (y*z))) = (b x ((L u z y)*(y*z))) :=
  (Eq.trans (e12933 x (y*(z*u)) (y*z)) (congrArg (fun j : X => (b x j)) (e14202 y z u)))
theorem e17518 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (y*(z*u)))*(K u (y*z))) = (b x ((L u z y)*(y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (y*(z*u)))*j)) (e14204 y z u))) (e17517 x y z u))
theorem e17519 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((L x y z)*(z*y))) = (s (z*(y*x)) x) :=
  (Eq.symm (e12526 (s (z*(y*x)) x) ((b x (z*(y*x)))*(K x (z*y))) (b x ((L x y z)*(z*y))) (Eq.symm (e17516 x z y)) (e17518 x z y x)))
theorem e17520 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y z)*(b x (z*y))) = (s (z*(y*x)) x) :=
  (e17506 x y z (z*y) (s (z*(y*x)) x) (e17519 x y z))
theorem e17521 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x y) z (L x u w)) = (T x y) :=
  (Eq.trans (e41 x y z (L x u w)) (congrArg (fun j : X => (T j y)) (e13094 x z u w)))
theorem e17522 [Identities X] [FlexibleAll X] (x y z u w : X) : (s ((L x y z)*u) (T x w)) = ((L x y z)*(s u (T x w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((L x y z)*u) j)) (e17521 x w (s u (T x w)) y z))) (e1577 (L x y z) u (T x w)))
theorem e17523 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (L x (T y z) z)) x (y*z)) (1:X)) = (a (b x (1:X)) (b (T y z) (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x (L x (T y z) z)) x j) (1:X))) (e23 z y))) (e17391 x (T y z) z))
theorem e17524 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (L x y z)) x (y*z)) (1:X)) = (a (b x (1:X)) (b (T y z) (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x j) x (y*z)) (1:X))) (e6362 x y z))) (e17523 x y z))
theorem e17525 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (L x y z)) x (y*z)) (1:X)) = (a (b x (1:X)) (T (b y (1:X)) z) (b z (1:X))) :=
  (Eq.trans (e17524 x y z) (congrArg (fun j : X => (a (b x (1:X)) j (b z (1:X)))) (Eq.symm (e13229 y z))))
theorem e17526 [Identities X] [FlexibleAll X] (x y z : X) : (a x (T y z) (b z (1:X))) = (a x y (b z (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (b z (1:X)))) (e12482 y z))) (e17318 x (T y z) (b z (1:X)))))
theorem e17527 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (L x y z)) x (y*z)) (1:X)) = (a (b x (1:X)) (b y (1:X)) (b z (1:X))) :=
  (e12526 (b (L (b x (L x y z)) x (y*z)) (1:X)) (a (b x (1:X)) (T (b y (1:X)) z) (b z (1:X))) (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (e17525 x y z) (e17526 (b x (1:X)) (b y (1:X)) z))
theorem e17528 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (b x (L x y z)) x u) (1:X)) = w → (L (b (L x y z) x) x u) = w :=
  fun h1 => (e17109 (L (b (L x y z) x) x u) w (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e17404 x y z u)) h1))
theorem e17529 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (b z (1:X))) = u → (L (b (L x y z) x) x (y*z)) = u :=
  fun h1 => (e17528 x y z (y*z) u (Eq.trans (e17527 x y z) h1))
theorem e17530 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b (s (x*(y*z)) z) (x*y)) :=
  (e17496 x y z (b (s (x*(y*z)) z) (x*y)) (e17367 x y z))
theorem e17531 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (L x y z) x) x (y*z)) = (b (s ((b x (1:X))*((b y (1:X))*(b z (1:X)))) (b z (1:X))) ((b x (1:X))*(b y (1:X)))) :=
  (e17529 x y z (b (s ((b x (1:X))*((b y (1:X))*(b z (1:X)))) (b z (1:X))) ((b x (1:X))*(b y (1:X)))) (e17530 (b x (1:X)) (b y (1:X)) (b z (1:X))))
theorem e17532 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) x) x (y*z)) = u → (a (b x (1:X)) (b y (1:X)) (b z (1:X))) = u :=
  fun h1 => (e17497 (b x (1:X)) (b y (1:X)) (b z (1:X)) u (Eq.trans (Eq.symm (e17531 x y z)) h1))
theorem e17533 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (x*y) (b z ((z*x)*y))) (b z ((z*x)*y))) = (T (a z x y) (b z ((z*x)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b z ((z*x)*y)))) (Eq.symm (e13206 z x y)))) (e12461 (x*y) (b z ((z*x)*y)))))
theorem e17534 [Identities X] [FlexibleAll X] (x y z u : X) : (T (a x y z) (b x ((x*y)*z))) = (b u (b x ((x*y)*z))) → (T (y*z) (b x ((x*y)*z))) = u :=
  fun h1 => (e12494 (T (y*z) (b x ((x*y)*z))) (b x ((x*y)*z)) u (Eq.trans (e17533 y z x) h1))
theorem e17535 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(T (a z x y) (b z ((z*x)*y)))) = (T (b z ((z*x)*y)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(T j (b z ((z*x)*y))))) (Eq.symm (e13206 z x y)))) (e12462 (x*y) (b z ((z*x)*y))))
theorem e17536 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x ((x*y)*z)) (y*z)) = ((y*z)*u) → (T (a x y z) (b x ((x*y)*z))) = u :=
  fun h1 => (e24 (y*z) (T (a x y z) (b x ((x*y)*z))) u (Eq.trans (e17535 y z x) h1))
theorem e17537 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(y*z)) = u → (T (b x ((x*y)*z)) (y*z)) = u :=
  fun h1 => (e13613 (y*z) (b x ((x*y)*z)) u (Eq.trans (congrArg (fun j : X => (j*(y*z))) (Eq.symm (e13206 x y z))) h1))
theorem e17538 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x ((x*y)*z)) (y*z)) = ((y*z)*(a x y z)) :=
  (e17537 x y z ((y*z)*(a x y z)) (e17143 x y z))
theorem e17539 [Identities X] [FlexibleAll X] (x y z : X) : (T (a x y z) (b x ((x*y)*z))) = (a x y z) :=
  (e17536 x y z (a x y z) (e17538 x y z))
theorem e17540 [Identities X] [FlexibleAll X] (x y z : X) : (T (a x y z) (b x ((x*y)*z))) = (b (y*z) (b x ((x*y)*z))) :=
  (Eq.symm (e12439 (b (y*z) (b x ((x*y)*z))) (a x y z) (T (a x y z) (b x ((x*y)*z))) (Eq.symm (e13206 x y z)) (e17539 x y z)))
theorem e17541 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b z ((z*x)*y))) = (x*y) :=
  (e17534 z x y (x*y) (e17540 z x y))
theorem e17542 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (b z ((z*x)*y))) = (b (b z ((z*x)*y)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b z ((z*x)*y)))) (e17541 x y z))) (e12875 (x*y) (b z ((z*x)*y))))
theorem e17543 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (L x y z) x) x (y*z)) = (b (s ((b x (1:X))*(b (z*y) (1:X))) (b z (1:X))) ((b x (1:X))*(b y (1:X)))) :=
  (Eq.trans (e17531 x y z) (congrArg (fun j : X => (b (s ((b x (1:X))*j) (b z (1:X))) ((b x (1:X))*(b y (1:X))))) (e13109 y z)))
theorem e17544 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (L x y z) x) x (y*z)) = (b (s (b ((z*y)*x) (1:X)) (b z (1:X))) ((b x (1:X))*(b y (1:X)))) :=
  (Eq.trans (e17543 x y z) (congrArg (fun j : X => (b (s j (b z (1:X))) ((b x (1:X))*(b y (1:X))))) (e13109 x (z*y))))
theorem e17545 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (L x y z) x) x (y*z)) = (b (b (b z ((z*y)*x)) (1:X)) ((b x (1:X))*(b y (1:X)))) :=
  (Eq.trans (e17544 x y z) (congrArg (fun j : X => (b j ((b x (1:X))*(b y (1:X))))) (e17221 ((z*y)*x) z)))
theorem e17546 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (L x y z) x) x (y*z)) = (b (b (b z ((z*y)*x)) (1:X)) (b (y*x) (1:X))) :=
  (Eq.trans (e17545 x y z) (congrArg (fun j : X => (b (b (b z ((z*y)*x)) (1:X)) j)) (e13109 x y)))
theorem e17547 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (L x y z) x) x (y*z)) = (b (s (y*x) (b z ((z*y)*x))) (1:X)) :=
  (Eq.symm (e12439 (b (s (y*x) (b z ((z*y)*x))) (1:X)) (b (b (b z ((z*y)*x)) (1:X)) (b (y*x) (1:X))) (L (b (L x y z) x) x (y*z)) (Eq.symm (e13112 (b z ((z*y)*x)) (y*x))) (e17546 x y z)))
theorem e17548 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (L x y z) x) x (y*z)) = (b (b (b z ((z*y)*x)) (y*x)) (1:X)) :=
  (Eq.trans (e17547 x y z) (congrArg (fun j : X => (b j (1:X))) (e17542 y x z)))
theorem e17549 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (b x ((x*y)*z)) (y*z)) (1:X)) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (Eq.symm (e17532 z y x (b (b (b x ((x*y)*z)) (y*z)) (1:X)) (e17548 z y x)))
theorem e17550 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x ((x*y)*z)) (y*z)) = (b (x*y) (s (x*(y*z)) z)) :=
  (Eq.symm (e16899 (b (x*y) (s (x*(y*z)) z)) (1:X) (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (b (b x ((x*y)*z)) (y*z)) (e17390 x y z) (e17549 x y z)))
theorem e17551 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (s (x*(y*(T z (x*y)))) (T z (x*y)))) = (b (b x (z*(x*y))) (y*(T z (x*y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) (y*(T z (x*y))))) (e23 (x*y) z))) (e17550 x y (T z (x*y)))))
theorem e17552 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (s ((L z y x)*(x*y)) (T z (x*y)))) = (b (b x (z*(x*y))) (y*(T z (x*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (s j (T z (x*y))))) (e3085 x y z))) (e17551 x y z))
theorem e17553 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) ((L z y x)*(s (x*y) (T z (x*y))))) = (b (b x (z*(x*y))) (y*(T z (x*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e17522 z y x (x*y) (x*y)))) (e17552 x y z))
theorem e17554 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (y*(x*z))) (z*(T y (x*z)))) = (b (x*z) ((L y z x)*(b y (x*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*z) ((L y z x)*j))) (e12756 (x*z) y))) (e17553 x z y)))
theorem e17555 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (y*(x*z))) (z*(T y (x*z)))) = (b (x*z) (s (x*(z*y)) y)) :=
  (Eq.trans (e17554 x y z) (congrArg (fun j : X => (b (x*z) j)) (e17520 y z x)))
theorem e17556 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (u*((L x y z)*x))) (x*(T u ((L x y z)*x)))) = (b ((L x y z)*x) (s (x*((L x y z)*u)) u)) :=
  (Eq.trans (e17555 (L x y z) u x) (congrArg (fun j : X => (b ((L x y z)*x) (s j u))) (e625 x y z u)))
theorem e17557 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (u*(x*(L x y z)))) (x*(T u ((L x y z)*x)))) = (b ((L x y z)*x) (s (x*((L x y z)*u)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L x y z) (u*j)) (x*(T u ((L x y z)*x))))) (e17491 x y z))) (e17556 x y z u))
theorem e17558 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (u*(x*(L x y z)))) (x*(T u (x*(L x y z))))) = (b ((L x y z)*x) (s (x*((L x y z)*u)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L x y z) (u*(x*(L x y z)))) (x*(T u j)))) (e17491 x y z))) (e17557 x y z u))
theorem e17559 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L x y z) (u*(x*(L x y z)))) (T (u*x) (L x y z))) = (b ((L x y z)*x) (s (x*((L x y z)*u)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L x y z) (u*(x*(L x y z)))) j)) (e17505 x u y z))) (e17558 x y z u))
theorem e17560 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*x) (s (x*((L x y z)*u)) u)) = (a u x (L x y z)) :=
  (Eq.symm (e17498 (L x y z) u x (b ((L x y z)*x) (s (x*((L x y z)*u)) u)) (e17559 x y z u)))
theorem e17561 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(L x y z)) (s (x*((L x y z)*u)) u)) = (a u x (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (x*((L x y z)*u)) u))) (e17491 x y z))) (e17560 x y z u))
theorem e17562 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b (L y z u) (1:X)) (b y (1:X))) = (b (a x y (L y z u)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17561 y z u x))) (e17390 y (L y z u) x)))
theorem e17563 [Identities X] [FlexibleAll X] (x y : X) : (a (x*y) x (b x (1:X))) = (a y x (b x (1:X))) :=
  (Eq.symm (e12439 (a y x (b x (1:X))) (b y (L y x (b x (1:X)))) (a (x*y) x (b x (1:X))) (Eq.symm (e16982 y x)) (e17019 x y)))
theorem e17564 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) x (b x (1:X))) = (a y x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j x (b x (1:X)))) (e3 x y))) (e17563 x (b x y))))
theorem e17565 (x y z u : X) : (b x (y*((b y x)*z))) = u → (L z (b y x) y) = u :=
  fun h1 => (Eq.symm (e12498 x (L z (b y x) y) u (Eq.trans (congrArg (fun j : X => (b x j)) (e217 x z y)) h1)))
theorem e17566 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*(L (b y x) z (b z (1:X))))) = u → (L (a (b y x) z (b z (1:X))) (b y x) y) = u :=
  fun h1 => (e17565 x y (a (b y x) z (b z (1:X))) u (Eq.trans (congrArg (fun j : X => (b x (y*j))) (e17020 (b y x) z)) h1))
theorem e17567 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(L (b (b x y) (1:X)) z (b z (1:X)))) = (b x (y*(R (b y x) z (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e15245 (b (b x y) (1:X)) z))) (e7311 x y z (b z (1:X))))
theorem e17568 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(z*(b ((b x y)*z) (1:X)))) = (b x (y*(R (b y x) z (b z (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e17043 (b x y) z))) (e17567 x y z))
theorem e17569 [Identities X] [FlexibleAll X] (x y z : X) : (b x (y*(R (b y x) z (b z (1:X))))) = (a z (b z (1:X)) (b x y)) :=
  (Eq.symm (e17419 (b x y) z (b x (y*(R (b y x) z (b z (1:X))))) (e17568 x y z)))
theorem e17570 [Identities X] [FlexibleAll X] (x y z : X) : (b x (y*(L (b y x) z (b z (1:X))))) = (a z (b z (1:X)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*j))) (e15245 (b y x) z))) (e17569 x y z))
theorem e17571 [Identities X] [FlexibleAll X] (x y z : X) : (L (a (b x y) z (b z (1:X))) (b x y) x) = (a z (b z (1:X)) (b y x)) :=
  (e17566 y x z (a z (b z (1:X)) (b y x)) (e17570 y x z))
theorem e17572 [Identities X] [FlexibleAll X] (x y : X) : (L (a x y (b y (1:X))) (b y x) y) = (a y (b y (1:X)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y x) y)) (e17564 y x))) (e17571 y x y))
theorem e17573 [Identities X] [FlexibleAll X] (x y : X) : (L (a x y (b y (1:X))) (b y x) y) = (b x (y*((b y (1:X))*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y x) y)) (e17015 y x))) (e215 y x ((b y (1:X))*x)))
theorem e17574 [Identities X] [FlexibleAll X] (x y : X) : (L (a x y (b y (1:X))) (b y x) y) = (b x (L x y (b y (1:X)))) :=
  (Eq.trans (e17573 x y) (congrArg (fun j : X => (b x j)) (e12732 y x)))
theorem e17575 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y (b y (1:X))) (b y x) y) = z → (a x y (b y (1:X))) = z :=
  fun h1 => (e17021 x y z (Eq.trans (Eq.symm (e17574 x y)) h1))
theorem e17576 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b y x)) = z → (a y x (b x (1:X))) = z :=
  fun h1 => (e17575 y x z (Eq.trans (e17572 y x) h1))
theorem e17577 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b (b y x) (1:X))) = (a y x (b x (1:X))) :=
  (Eq.symm (e17576 x y (a x x (b (b y x) (1:X))) (e17154 x (b y x))))
theorem e17578 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (b y x) (1:X))) = z → (a x x y) = z :=
  fun h1 => (e17430 y x z (Eq.trans (Eq.symm (e17577 x y)) h1))
theorem e17579 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) y y) = (a y y x) :=
  (Eq.symm (e17578 y x (a (b x y) y y) (e17488 y (b x y))))
theorem e17580 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (b y (1:X))) x) = (a y y (b x (1:X))) :=
  (e12526 (b (L x y (b y (1:X))) x) (a y (b y (1:X)) x) (a y y (b x (1:X))) (e12734 x y) (e17154 y x))
theorem e17581 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y (1:X))) = z → (a x (b x (1:X)) y) = z :=
  fun h1 => (e17039 y x z (Eq.trans (e17580 y x) h1))
theorem e17582 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) y) = (a y x x) :=
  (e17581 x y (a y x x) (e17488 x y))
theorem e17583 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b x (1:X)) y (b z (1:X))) = (b u (1:X)) → (L x (b y (1:X)) z) = u :=
  fun h1 => (e12494 (L x (b y (1:X)) z) (1:X) u (Eq.trans (Eq.symm (e17433 x y z)) h1))
theorem e17584 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b y (1:X)) (b (b y (1:X)) x)) = z → (a y y x) = z :=
  fun h1 => (e17430 x y z (Eq.trans (Eq.symm (e17194 x y)) h1))
theorem e17585 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) (b x (1:X)) y) = z → (a x x y) = z :=
  fun h1 => (e17584 y x z (Eq.trans (e17171 y (b x (1:X))) h1))
theorem e17586 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y (1:X)) (b y (1:X))) = (a y y (b x (1:X))) :=
  (Eq.symm (e17585 y (b x (1:X)) (a x (b y (1:X)) (b y (1:X))) (e17488 (b y (1:X)) x)))
theorem e17587 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y (1:X)) (b y (1:X))) = (a x y y) :=
  (Eq.symm (e12439 (a x y y) (a y y (b x (1:X))) (a x (b y (1:X)) (b y (1:X))) (Eq.symm (e17488 y x)) (e17586 x y)))
theorem e17588 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y (1:X))) = z → (a y x x) = z :=
  fun h1 => (e13324 y x x z (Eq.trans (e17487 y x) h1))
theorem e17589 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (L (b y (1:X)) z u)) = w → (a (L y z u) x x) = w :=
  fun h1 => (e17588 x (L y z u) w (Eq.trans (Eq.symm (e17463 x y z u)) h1))
theorem e17590 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L y z u)) = (L (a x x y) z u) :=
  (e17480 x y (b (1:X) y) z u (L (a x x y) z u) (e17479 x y (1:X) z u))
theorem e17591 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L y z x)) = (a x x y) :=
  (Eq.symm (e12439 (a x x y) (L (a x x y) z x) (a x x (L y z x)) (Eq.symm (e13154 x x y z)) (e17590 x y z x)))
theorem e17592 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (x*y) z)) = (a x x (b y (b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e212 y x z))) (e17591 x (b y (b x z)) y))
theorem e17593 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) z (b z (1:X))) = (a x z (b z (1:X))) :=
  (Eq.symm (e12439 (a x z (b z (1:X))) (a z (b z (1:X)) (b x (1:X))) (a (T x y) z (b z (1:X))) (Eq.symm (e17186 z x)) (e17069 x y z)))
theorem e17594 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R (b x y) x z) u (b u (1:X))) = (a (s (y*z) (x*z)) u (b u (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u (b u (1:X)))) (e134 y z x))) (e17593 (s (y*z) (x*z)) x u))
theorem e17595 [Identities X] [FlexibleAll X] (x y z u : X) : (a (s x y) z (b z (1:X))) = u → (a (b y x) z (b z (1:X))) = u :=
  fun h1 => (e17070 (b y x) (b y (s x y)) z u (Eq.trans (congrArg (fun j : X => (a j z (b z (1:X)))) (e12944 y x)) h1))
theorem e17596 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (R (b x y) x z) u (b u (1:X))) = w → (a (b (x*z) (y*z)) u (b u (1:X))) = w :=
  fun h1 => (e17595 (y*z) (x*z) u w (Eq.trans (Eq.symm (e17594 x y z u)) h1))
theorem e17597 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (b y (1:X))) (b z (1:X)) (b u (1:X))) = (b (R (a y (b y (1:X)) x) z u) (1:X)) :=
  (Eq.trans (e13123 (a x y (b y (1:X))) z u) (congrArg (fun j : X => (b (R j z u) (1:X))) (e17151 x y)))
theorem e17598 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (b y (1:X))) (b z (1:X)) (b u (1:X))) = (a y (b y (1:X)) (b (R x z u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a y (b y (1:X)) j)) (e13124 x z u))) (e17474 y x (b z (1:X)) (b u (1:X)))))
theorem e17599 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (b (R y z u) (1:X))) = (b (R (a x (b x (1:X)) y) z u) (1:X)) :=
  (Eq.symm (e12526 (b (R (a x (b x (1:X)) y) z u) (1:X)) (L (a y x (b x (1:X))) (b z (1:X)) (b u (1:X))) (a x (b x (1:X)) (b (R y z u) (1:X))) (Eq.symm (e17597 y x z u)) (e17598 y x z u)))
theorem e17600 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (a x (b x (1:X)) y) z u) (1:X)) = (a (R y z u) x (b x (1:X))) :=
  (Eq.symm (e17050 x (R y z u) (b (R (a x (b x (1:X)) y) z u) (1:X)) (e17599 x y z u)))
theorem e17601 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (x*y)) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12526 (a x (b x (1:X)) y) (b (x*y) (b x (b (b x (1:X)) (x*y)))) (a x (b x (1:X)) (x*y)) (Eq.symm (e12790 x y)) (e12793 (x*y) x)))
theorem e17602 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (b x y)) = (a x (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) j)) (e3 x y))) (e17601 x (b x y))))
theorem e17603 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R (b x y) z u) x (b x (1:X))) = (b (R (a x (b x (1:X)) y) z u) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j z u) (1:X))) (e17602 x y))) (e17600 x (b x y) z u)))
theorem e17604 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R (b x y) z u) x (b x (1:X))) = (a (R y z u) x (b x (1:X))) :=
  (Eq.symm (e12439 (a (R y z u) x (b x (1:X))) (b (R (a x (b x (1:X)) y) z u) (1:X)) (a (R (b x y) z u) x (b x (1:X))) (Eq.symm (e17600 x y z u)) (e17603 x y z u)))
theorem e17605 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) (z*y)) x (b x (1:X))) = (a (R z x y) x (b x (1:X))) :=
  (e17596 x z y x (a (R z x y) x (b x (1:X))) (e17604 x z x y))
theorem e17606 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R x y z) y (b y (1:X))) = u → (a y y (b (y*z) (x*z))) = u :=
  fun h1 => (e17430 (b (y*z) (x*z)) y u (Eq.trans (e17605 y z x) h1))
theorem e17607 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R y x z)) = u → (a x x (b (x*z) (y*z))) = u :=
  fun h1 => (e17606 y x z u (Eq.trans (e17036 (R y x z) x) h1))
theorem e17608 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (R (b x (R x y z)) u w) x (y*z)) = (R (a x y z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (Eq.symm (e13151 x y z)))) (e168 (b x (R x y z)) x (y*z) u w)))
theorem e17609 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (b x (R x y z)) x u) x (y*z)) = (R (a x y z) x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (y*z))) (e13150 x y z u))) (e17608 x y z x u))
theorem e17610 [Identities X] [FlexibleAll X] (x y z u : X) : (R (a x y z) x u) = (L (a x y z) x u) :=
  (Eq.symm (e12526 (L (a x y z) x u) (L (L (b x (R x y z)) x u) x (y*z)) (R (a x y z) x u) (Eq.symm (e13152 x y z x u)) (e17609 x y z u)))
theorem e17611 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L y x z)) = (R (a x x y) x z) :=
  (Eq.symm (e12439 (R (a x x y) x z) (L (a x x y) x z) (a x x (L y x z)) (e17610 x x y z) (e17590 x y x z)))
theorem e17612 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L y (b z (1:X)) (b u (1:X)))) = (R (a x x y) z u) :=
  (e17438 x y z (b u (1:X)) (R (a x x y) z u) (e4693 (a x x y) z u))
theorem e17613 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (1:X)) (b y (1:X)) z) = (b (R x y (b z (1:X))) (1:X)) :=
  (e12526 (L (b x (1:X)) (b y (1:X)) z) (L (b x (1:X)) (b y (1:X)) (b (b z (1:X)) (1:X))) (b (R x y (b z (1:X))) (1:X)) (Eq.symm (e1803 (b x (1:X)) (b y (1:X)) z)) (e13124 x y (b z (1:X))))
theorem e17614 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (a x (b x (1:X)) y) (1:X)) (b z (1:X)) u) = (a (R y z (b u (1:X))) x (b x (1:X))) :=
  (e12526 (L (b (a x (b x (1:X)) y) (1:X)) (b z (1:X)) u) (b (R (a x (b x (1:X)) y) z (b u (1:X))) (1:X)) (a (R y z (b u (1:X))) x (b x (1:X))) (e17613 (a x (b x (1:X)) y) z u) (e17600 x y z (b u (1:X))))
theorem e17615 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R x y (b z (1:X))) u (b u (1:X))) = (L (a x u (b u (1:X))) (b y (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y (1:X)) z)) (e17010 u x))) (e17614 u x y z)))
theorem e17616 [Identities X] [FlexibleAll X] (x y z u : X) : (a (R x y (b z (1:X))) u (b u (1:X))) = (L (a u u x) (b y (1:X)) z) :=
  (Eq.trans (e17615 x y z u) (congrArg (fun j : X => (L j (b y (1:X)) z)) (e17036 x u)))
theorem e17617 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (a x x y) (b z (1:X)) u) = w → (a x x (R y z (b u (1:X)))) = w :=
  fun h1 => (e17430 (R y z (b u (1:X))) x w (Eq.trans (e17616 y z u x) h1))
theorem e17618 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R y z (b u (1:X)))) = (a x x (L y (b z (1:X)) u)) :=
  (e17617 x y z u (a x x (L y (b z (1:X)) u)) (Eq.symm (e17590 x y (b z (1:X)) u)))
theorem e17619 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L y (b z (1:X)) (b u (1:X)))) = (a x x (R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (R y z j))) (e12437 u))) (e17618 x y z (b u (1:X)))))
theorem e17620 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (R y z u)) = (R (a x x y) z u) :=
  (Eq.symm (e12526 (R (a x x y) z u) (a x x (L y (b z (1:X)) (b u (1:X)))) (a x x (R y z u)) (Eq.symm (e17612 x y z u)) (e17619 x y z u)))
theorem e17621 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (R y x z)) = (a x x (L y x z)) :=
  (Eq.symm (e12439 (a x x (L y x z)) (R (a x x y) x z) (a x x (R y x z)) (e17611 x y z) (e17620 x y x z)))
theorem e17622 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (x*y) (z*y))) = (a x x (L z x y)) :=
  (e17607 x z y (a x x (L z x y)) (e17621 x z y))
theorem e17623 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y (b x (z*y)))) = (a x x (L z x y)) :=
  (e12526 (a x x (b y (b x (z*y)))) (a x x (b (x*y) (z*y))) (a x x (L z x y)) (Eq.symm (e17592 x y (z*y))) (e17622 x y z))
theorem e17624 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(b (x*y) z)) = (x*(b (y*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e12909 x y z))) (e2560 x y (b (x*y) z))))
theorem e17625 [Identities X] [FlexibleAll X] (x y z u : X) : (a (x*(b (y*x) z)) (T x y) (b (T x y) (1:X))) = u → (a (b (x*y) z) (T x y) (b (T x y) (1:X))) = u :=
  fun h1 => (e17022 (T x y) (b (x*y) z) u (Eq.trans (congrArg (fun j : X => (a j (T x y) (b (T x y) (1:X)))) (e17624 x y z)) h1))
theorem e17626 [Identities X] (x y z : X) : (b (K (b x (1:X)) y) (x*((T (b x (1:X)) y)*z))) = (L z (T (b x (1:X)) y) x) :=
  (Eq.symm (Eq.trans (e30 z (T (b x (1:X)) y) x) (congrArg (fun j : X => (b j (x*((T (b x (1:X)) y)*z)))) (e2360 x y))))
theorem e17627 [Identities X] (x y z : X) : ((K x (b y (1:X)))*(y*((T (b y (1:X)) x)*z))) = (L z (T (b y (1:X)) x) y) :=
  (e13891 (b y (1:X)) x (y*((T (b y (1:X)) x)*z)) (L z (T (b y (1:X)) x) y) (e17626 y x z))
theorem e17628 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(x*((T (b x (1:X)) y)*z))) = (L z (T (b x (1:X)) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*((T (b x (1:X)) y)*z)))) (e12487 y x))) (e17627 y x z))
theorem e17629 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (T (b y (1:X)) z) y) = u → ((T y z)*((T (b y (1:X)) z)*x)) = u :=
  fun h1 => (e13391 y z ((T (b y (1:X)) z)*x) u (Eq.trans (e17628 y z x) h1))
theorem e17630 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (T (b z (1:X)) u)) = (L x y (b (T z u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y (b j (1:X)))) (e14150 z u))) (e1803 x y (T (b z (1:X)) u))))
theorem e17631 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T (b y (1:X)) z) (T y z)) = (L x (T y z) (b (T y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (T y z))) (Eq.symm (e13229 y z)))) (e16716 x (T y z)))
theorem e17632 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T (b y (1:X)) z) (T y z)) = (L x (b (T y z) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (T y z))) (Eq.symm (e13229 y z)))) (e7095 x y z))
theorem e17633 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T (b y (1:X)) z) (T y z)) = (L x (T (b y (1:X)) z) y) :=
  (Eq.trans (e17632 x y z) (congrArg (fun j : X => (L x j y)) (Eq.symm (e13229 y z))))
theorem e17634 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y z) (b (T y z) (1:X))) = (L x (T (b y (1:X)) z) y) :=
  (e12526 (L x (T y z) (b (T y z) (1:X))) (L x (T (b y (1:X)) z) (T y z)) (L x (T (b y (1:X)) z) y) (Eq.symm (e17631 x y z)) (e17633 x y z))
theorem e17635 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y z) (T (b y (1:X)) z)) = (L x (T (b y (1:X)) z) y) :=
  (e12526 (L x (T y z) (T (b y (1:X)) z)) (L x (T y z) (b (T y z) (1:X))) (L x (T (b y (1:X)) z) y) (e17630 x (T y z) y z) (e17634 x y z))
theorem e17636 [Identities X] [FlexibleAll X] (x y : X) : (b ((b (x*y) (1:X))*x) (1:X)) = (L y x (b x (1:X))) :=
  (Eq.symm (e12439 (L y x (b x (1:X))) ((b x (1:X))*(x*y)) (b ((b (x*y) (1:X))*x) (1:X)) (Eq.symm (e12529 x y)) (e13108 (x*y) x)))
theorem e17637 [Identities X] [FlexibleAll X] (x y : X) : ((b (x*y) (1:X))*x) = (x*(b (y*x) (1:X))) :=
  (e16899 ((b (x*y) (1:X))*x) (1:X) (L y x (b x (1:X))) (x*(b (y*x) (1:X))) (e17636 x y) (e17411 x y))
theorem e17638 [Identities X] [FlexibleAll X] (x y z : X) : (b ((K x y)*z) (1:X)) = ((b z (1:X))*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e15452 x y z))) (e12158 x y (b z (1:X))))
theorem e17639 [Identities X] [FlexibleAll X] (x y z : X) : ((b ((T x y)*z) (1:X))*(K x y)) = (b (x*z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5440 y x z))) (e17638 y x ((T x y)*z))))
theorem e17640 [Identities X] (x y z u : X) : (x*(T y z)) = u → ((x*(K y z))*y) = u :=
  fun h1 => (e12580 y (x*(K y z)) u (Eq.trans (e4049 y x z) h1))
theorem e17641 [Identities X] [FlexibleAll X] (x y z : X) : (((b ((T x y)*z) (1:X))*(K x y))*x) = ((T x y)*(b (z*(T x y)) (1:X))) :=
  (e17640 (b ((T x y)*z) (1:X)) x y ((T x y)*(b (z*(T x y)) (1:X))) (e17637 (T x y) z))
theorem e17642 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(b (z*(T x y)) (1:X))) = ((b (x*z) (1:X))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e17639 x y z))) (e17641 x y z)))
theorem e17643 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(b (z*(T x y)) (1:X))) = (x*(b (z*x) (1:X))) :=
  (Eq.symm (e12439 (x*(b (z*x) (1:X))) ((b (x*z) (1:X))*x) ((T x y)*(b (z*(T x y)) (1:X))) (Eq.symm (e17637 x z)) (e17642 x y z)))
theorem e17644 [Identities X] [FlexibleAll X] (x y z : X) : (b ((T x y)*(b (z*(T x y)) (1:X))) (1:X)) = (L z (T x y) (T (b x (1:X)) y)) :=
  (Eq.symm (e12439 (L z (T x y) (T (b x (1:X)) y)) (L z (T x y) (b (T x y) (1:X))) (b ((T x y)*(b (z*(T x y)) (1:X))) (1:X)) (e17630 z (T x y) x y) (e17411 (T x y) z)))
theorem e17645 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y z) (T (b y (1:X)) z)) = (b (y*(b (x*y) (1:X))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17643 y z x))) (e17644 y z x)))
theorem e17646 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y z) (T (b y (1:X)) z)) = (L x y (b y (1:X))) :=
  (Eq.symm (e12439 (L x y (b y (1:X))) (b (y*(b (x*y) (1:X))) (1:X)) (L x (T y z) (T (b y (1:X)) z)) (Eq.symm (e17411 y x)) (e17645 x y z)))
theorem e17647 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T (b y (1:X)) z) y) = (L x y (b y (1:X))) :=
  (e12526 (L x (T (b y (1:X)) z) y) (L x (T y z) (T (b y (1:X)) z)) (L x y (b y (1:X))) (Eq.symm (e17635 x y z)) (e17646 x y z))
theorem e17648 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*((T (b x (1:X)) y)*z)) = (L z x (b x (1:X))) :=
  (e17629 z x y (L z x (b x (1:X))) (e17647 z x y))
theorem e17649 [Identities X] [FlexibleAll X] (x y z : X) : (b ((T x y)*((T (b x (1:X)) y)*z)) ((1:X)*z)) = (a (T x y) (b (T x y) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T x y)*(j*z)) ((1:X)*z))) (Eq.symm (e13229 x y)))) (e5954 (T x y) (1:X) z))
theorem e17650 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) (b (T x y) (1:X)) z) = (b (L z x (b x (1:X))) ((1:X)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((1:X)*z))) (e17648 x y z))) (e17649 x y z)))
theorem e17651 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) (b (T x y) (1:X)) z) = (a x (b x (1:X)) z) :=
  (Eq.symm (e12439 (a x (b x (1:X)) z) (b (L z x (b x (1:X))) ((1:X)*z)) (a (T x y) (b (T x y) (1:X)) z) (Eq.symm (e12733 z x)) (e17650 x y z)))
theorem e17652 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (T y z) (b (T y z) (1:X))) = (a y (b y (1:X)) (b x (K u x))) :=
  (e17182 (T y z) x u (a y (b y (1:X)) (b x (K u x))) (e17651 y z (b x (K u x))))
theorem e17653 [Identities X] [FlexibleAll X] (x y z : X) : (a x (T y z) (b (T y z) (1:X))) = (a x y (b y (1:X))) :=
  (Eq.symm (e12439 (a x y (b y (1:X))) (a y (b y (1:X)) (b x (K (1:X) x))) (a x (T y z) (b (T y z) (1:X))) (Eq.symm (e17187 y x (1:X))) (e17652 x y z (1:X))))
theorem e17654 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) z) (T x y) (b (T x y) (1:X))) = (a (x*(b (y*x) z)) x (b x (1:X))) :=
  (e17625 x y z (a (x*(b (y*x) z)) x (b x (1:X))) (e17653 (x*(b (y*x) z)) x y))
theorem e17655 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) z) (T x y) (b (T x y) (1:X))) = (a (b (y*x) z) x (b x (1:X))) :=
  (Eq.symm (e12439 (a (b (y*x) z) x (b x (1:X))) (a (x*(b (y*x) z)) x (b x (1:X))) (a (b (x*y) z) (T x y) (b (T x y) (1:X))) (Eq.symm (e17563 x (b (y*x) z))) (e17654 x y z)))
theorem e17656 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (T y z) (b (T y z) (1:X))) = u → (a x y (b y (1:X))) = u :=
  fun h1 => (e17182 y x (1:X) u (Eq.trans (Eq.symm (e17652 x y z (1:X))) h1))
theorem e17657 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) z) y (b y (1:X))) = u → (a (b (y*x) z) y (b y (1:X))) = u :=
  fun h1 => (e17656 (b (y*x) z) y x u (Eq.trans (e17655 y x z) h1))
theorem e17658 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) z) x (b x (1:X))) = (a x x (b (y*x) z)) :=
  (e17657 y x z (a x x (b (y*x) z)) (e17036 (b (y*x) z) x))
theorem e17659 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (y*x) z)) = (a x x (b (x*y) z)) :=
  (Eq.symm (e12526 (a x x (b (x*y) z)) (a (b (x*y) z) x (b x (1:X))) (a x x (b (y*x) z)) (Eq.symm (e17036 (b (x*y) z) x)) (e17658 x y z)))
theorem e17660 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (y*x) z)) = (a x x (b y (b x z))) :=
  (e12526 (a x x (b (y*x) z)) (a x x (b (x*y) z)) (a x x (b y (b x z))) (e17659 x y z) (e17592 x y z))
theorem e17661 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (s y z)) = u → (a x x (b z y)) = u :=
  fun h1 => (e17429 x (b z y) (b z (s y z)) u (Eq.trans (congrArg (fun j : X => (a x x j)) (e12944 z y)) h1))
theorem e17662 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x y) z u) (L (b ((b x (1:X))*x) ((b x (1:X))*y)) z u)) = (a (L (b x y) z u) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x y) z u) j)) (e17327 x y z u (b x (1:X))))) (e16982 (L (b x y) z u) x))
theorem e17663 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (b x y) z u) x (b x (1:X))) = (b (L (b x y) z u) (L (b (1:X) ((b x (1:X))*y)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x y) z u) (L (b j ((b x (1:X))*y)) z u))) (e12436 x))) (e17662 x y z u)))
theorem e17664 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (b x y) z u) x (b x (1:X))) = (b (L (b x y) z u) (L ((b x (1:X))*y) z u)) :=
  (Eq.trans (e17663 x y z u) (congrArg (fun j : X => (b (L (b x y) z u) (L j z u))) (e10 ((b x (1:X))*y))))
theorem e17665 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (b (b x (1:X)) y) z u) x (b x (1:X))) = (L (x*y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e12777 x y))) (e190 (b (b x (1:X)) y) x (b x (1:X)) z u)))
theorem e17666 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (L (b (b x (1:X)) y) z u) x (b x (1:X))) (L (b (b x (1:X)) y) z u)) = (L (b (x*y) (b (b x (1:X)) y)) z u) :=
  (Eq.trans (e13130 (b (b x (1:X)) y) z u x (b x (1:X))) (congrArg (fun j : X => (L (b j (b (b x (1:X)) y)) z u)) (e12777 x y)))
theorem e17667 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (x*y) z u) (L (b (b x (1:X)) y) z u)) = (L (b (x*y) (b (b x (1:X)) y)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L (b (b x (1:X)) y) z u))) (e17665 x y z u))) (e17666 x y z u))
theorem e17668 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (x*y) z u) (L (b (b x (1:X)) y) z u)) = (L (a x (b x (1:X)) y) z u) :=
  (Eq.trans (e17667 x y z u) (congrArg (fun j : X => (L j z u)) (e12792 x y)))
theorem e17669 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (x*y) z u) (L (b (b x (1:X)) y) z u)) = (a x (b x (1:X)) (L y z u)) :=
  (Eq.symm (e12439 (a x (b x (1:X)) (L y z u)) (L (a x (b x (1:X)) y) z u) (b (L (x*y) z u) (L (b (b x (1:X)) y) z u)) (e17425 x y z u) (e17668 x y z u)))
theorem e17670 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (b x (1:X)) y) z u) (L (L (b (b x (1:X)) y) z u) x (b x (1:X)))) = (b (b (L (x*y) z u) (L (b (b x (1:X)) y) z u)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (L (b (b x (1:X)) y) z u)) (1:X))) (e17665 x y z u))) (e17008 (L (b (b x (1:X)) y) z u) x (b x (1:X)))))
theorem e17671 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (L (x*y) z u) (L (b (b x (1:X)) y) z u)) (1:X)) = (b (L (b (b x (1:X)) y) z u) (L (x*y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b (b x (1:X)) y) z u) j)) (e17665 x y z u))) (e17670 x y z u)))
theorem e17672 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (b x (1:X)) y) z u) (L (x*y) z u)) = (b (a x (b x (1:X)) (L y z u)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17669 x y z u))) (e17671 x y z u)))
theorem e17673 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (b x (1:X)) y) z u) (L (x*y) z u)) = (a (L y z u) x (b x (1:X))) :=
  (Eq.symm (e12439 (a (L y z u) x (b x (1:X))) (b (a x (b x (1:X)) (L y z u)) (1:X)) (b (L (b (b x (1:X)) y) z u) (L (x*y) z u)) (Eq.symm (e17010 x (L y z u))) (e17672 x y z u)))
theorem e17674 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x y) z u) (L ((b x (1:X))*y) z u)) = (a (L y z u) (b x (1:X)) (b (b x (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b j y) z u) (L ((b x (1:X))*y) z u))) (e12437 x))) (e17673 (b x (1:X)) y z u))
theorem e17675 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x y) z u) (L ((b x (1:X))*y) z u)) = (a (L y z u) x (b x (1:X))) :=
  (Eq.symm (e12439 (a (L y z u) x (b x (1:X))) (a (L y z u) (b x (1:X)) (b (b x (1:X)) (1:X))) (b (L (b x y) z u) (L ((b x (1:X))*y) z u)) (Eq.symm (e17193 (L y z u) x)) (e17674 x y z u)))
theorem e17676 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (b x y) z u) x (b x (1:X))) = (a (L y z u) x (b x (1:X))) :=
  (e12526 (a (L (b x y) z u) x (b x (1:X))) (b (L (b x y) z u) (L ((b x (1:X))*y) z u)) (a (L y z u) x (b x (1:X))) (e17664 x y z u) (e17675 x y z u))
theorem e17677 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) u (b u (1:X))) = (a u u (L (b u x) y z)) :=
  (e12526 (a (L x y z) u (b u (1:X))) (a (L (b u x) y z) u (b u (1:X))) (a u u (L (b u x) y z)) (Eq.symm (e17676 u x y z)) (e17036 (L (b u x) y z) u))
theorem e17678 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b x y) z u)) = (a x x (L y z u)) :=
  (Eq.symm (e12526 (a x x (L y z u)) (a (L y z u) x (b x (1:X))) (a x x (L (b x y) z u)) (Eq.symm (e17036 (L y z u) x)) (e17677 y z u x)))
theorem e17679 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (T (b x (1:X)) y) z u) x y) = (L (b y (b x y)) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e17246 x y))) (e190 (T (b x (1:X)) y) x y z u)))
theorem e17680 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (T (b y (1:X)) x) z u)) = (a x x (L (b x (b y x)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e17679 y x z u))) (e17591 x (L (T (b y (1:X)) x) z u) y)))
theorem e17681 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (T (b y (1:X)) x) z u)) = (a x x (L (b y x) z u)) :=
  (Eq.symm (e12439 (a x x (L (b y x) z u)) (a x x (L (b x (b y x)) z u)) (a x x (L (T (b y (1:X)) x) z u)) (Eq.symm (e17678 x (b y x) z u)) (e17680 x y z u)))
theorem e17682 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y (1:X)) z u)) = (a x x (L (b y x) z u)) :=
  (e17480 x (b y (1:X)) x z u (a x x (L (b y x) z u)) (e17681 x y z u))
theorem e17683 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L (b (b y z) x) (b y z) y)) = (a x x (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e164 y z))) (e17682 x (b y z) (b y z) y)))
theorem e17684 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y (z*x))) = (a x x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e215 z y x))) (e17683 x z y))
theorem e17685 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b (b z (1:X)) (1:X))) = (a x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e12690 (1:X) z))) (e17178 x y (1:X) (b (b z (1:X)) (1:X)))))
theorem e17686 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) y y) = (a y y x) :=
  (Eq.symm (e12526 (a y y x) (a y y (b (b x (1:X)) (1:X))) (a (b x (1:X)) y y) (Eq.symm (e17685 y y x)) (e17488 y (b x (1:X)))))
theorem e17687 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b y (1:X)) (b y (1:X))) = z → (a x y y) = z :=
  fun h1 => (e17588 y x z (Eq.trans (Eq.symm (e17586 x y)) h1))
theorem e17688 [Identities X] (x y z u : X) : (s (T ((b x y)*x) z) x) = u → (b x (T y z)) = u :=
  fun h1 => (e12594 (b x (T y z)) x u (Eq.trans (congrArg (fun j : X => (s j x)) (Eq.symm (e2044 x y z))) h1))
theorem e17689 [Identities X] (x y z : X) : (x*(T (b x (b (b x (1:X)) y)) z)) = (b (b x (1:X)) (T y z)) :=
  (Eq.symm (e17688 (b x (1:X)) y z (x*(T (b x (b (b x (1:X)) y)) z)) (e1103 (b (b x (1:X)) y) x z)))
theorem e17690 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*(b y (1:X))) z) (1:X)) = (b (b z (1:X)) (y*(b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b z (1:X)) j)) (e13110 x y))) (e13112 z (x*(b y (1:X))))))
theorem e17691 [Identities X] [FlexibleAll X] (x y : X) : (T (x*(b y (1:X))) y) = ((b y (1:X))*x) :=
  (Eq.symm (e15241 (T (x*(b y (1:X))) y) (b y (1:X)) x (e12482 (x*(b y (1:X))) y)))
theorem e17692 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(s (y*(b z (1:X))) x)) z) = (x*(s ((b z (1:X))*y) x)) :=
  (Eq.trans (e2136 x (y*(b z (1:X))) z) (congrArg (fun j : X => (x*(s j x))) (e17691 y z)))
theorem e17693 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x (1:X))*(T (b (b x (1:X)) y) z)) (1:X)) = (x*(b (T (s y (b x (1:X))) z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e100 y (b x (1:X)) z))) (e13110 (T (s y (b x (1:X))) z) x))
theorem e17694 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (T (s y (b x (1:X))) z) (1:X))) = (b (b x (T (x*y) z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e248 x y z))) (e17693 x y z)))
theorem e17695 [Identities X] [FlexibleAll X] (x y z : X) : (x*(T (b (s y (b x (1:X))) (1:X)) z)) = (b (b x (T (x*y) z)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e13229 (s y (b x (1:X))) z)))) (e17694 x y z))
theorem e17696 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (T (x*y) z)) (1:X)) = (x*(T (b x (b y (1:X))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T j z))) (e13113 y x))) (e17695 x y z)))
theorem e17697 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(y*(T (b y (b z (1:X))) u))) = (b ((b y (T (y*z) u))*x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e17696 y z u))) (e13109 x (b y (T (y*z) u))))
theorem e17698 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(y*(T (b y (b (s (z*(b u (1:X))) y) (1:X))) u))) = (b ((b y (y*(s ((b u (1:X))*z) y)))*x) (1:X)) :=
  (Eq.trans (e17697 x y (s (z*(b u (1:X))) y) u) (congrArg (fun j : X => (b ((b y j)*x) (1:X))) (e17692 y z u)))
theorem e17699 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(y*(T (b y (b (b y (1:X)) (z*(b u (1:X))))) z))) = (b ((b y (y*(s ((b z (1:X))*u) y)))*x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(y*(T (b y j) z)))) (e17690 u z y))) (e17698 x y u z))
theorem e17700 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (x*(s ((b y (1:X))*z) x)))*u) (1:X)) = ((b u (1:X))*(b (b x (1:X)) (T (y*(b z (1:X))) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b u (1:X))*j)) (e17689 x (y*(b z (1:X))) y))) (e17699 u x y z)))
theorem e17701 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (x*(s ((b y (1:X))*z) x)))*u) (1:X)) = ((b u (1:X))*(b (b x (1:X)) ((b z (1:X))*y))) :=
  (Eq.trans (e17700 x y z u) (congrArg (fun j : X => ((b u (1:X))*(b (b x (1:X)) j))) (e12464 y (b z (1:X)))))
theorem e17702 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(b (b y (1:X)) ((b z (1:X))*u))) = (b ((s ((b u (1:X))*z) y)*x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*x) (1:X))) (e9 y (s ((b u (1:X))*z) y)))) (e17701 y u z x)))
theorem e17703 [Identities X] (x y z u : X) : (s (x*(y*(b (x*y) (z*y)))) y) = u → (x*(L (b x z) y x)) = u :=
  fun h1 => (e12594 (x*(L (b x z) y x)) y u (Eq.trans (congrArg (fun j : X => (s j y)) (e13195 x z y)) h1))
theorem e17704 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b (T (x*y) y) z)) = (b (x*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T (x*y) y) z))) (e16869 x y))) (e2705 (x*y) y z))
theorem e17705 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(y*(b (T (x*y) y) z))) = (x*(y*(b (x*y) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*j))) (e17704 x y z))) (e13033 x y (b (T (x*y) y) z))))
theorem e17706 [Identities X] (x y z : X) : (x*((T y x)*(L z x y))) = (y*(x*(L z y x))) :=
  (Eq.symm (e16984 y x z y x (x*((T y x)*(L z x y))) (e6363 y x (L z x y))))
theorem e17707 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(y*(L z x y))) y) = (((T x y)*(L z y x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e17706 y x z))) (e12464 y ((T x y)*(L z y x))))
theorem e17708 [Identities X] [FlexibleAll X] (x y z : X) : (((T x y)*(L (b (T x y) z) y (T x y)))*y) = ((T x y)*(y*(b (T (x*y) y) (z*y)))) :=
  (Eq.trans (e13195 (T x y) z y) (congrArg (fun j : X => ((T x y)*(y*(b j (z*y))))) (Eq.symm (e12921 x y))))
theorem e17709 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(y*(b (T (x*y) y) (z*y)))) = (((T x y)*(L (b (T x y) z) y x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*j)*y)) (e5149 (b (T x y) z) y x))) (e17708 x y z)))
theorem e17710 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(y*(L (b (T x y) z) x y))) y) = ((T x y)*(y*(b (T (x*y) y) (z*y)))) :=
  (e12439 (T (x*(y*(L (b (T x y) z) x y))) y) (((T x y)*(L (b (T x y) z) y x))*y) ((T x y)*(y*(b (T (x*y) y) (z*y)))) (e17707 x y (b (T x y) z)) (e17709 x y z))
theorem e17711 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*(y*(b (T (x*y) y) (z*y)))) = (T (x*(y*(b (x*y) (y*z)))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(y*j)) y)) (e12753 x y z))) (e17710 x y z)))
theorem e17712 [Identities X] [FlexibleAll X] (x y z : X) : (s ((T x y)*(y*(b (T (x*y) y) (z*y)))) y) = (b y (x*(y*(b (x*y) (y*z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (Eq.symm (e17711 x y z)))) (e12875 (x*(y*(b (x*y) (y*z)))) y))
theorem e17713 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(y*(b (x*y) (z*y)))) y) = (b y (x*(y*(b (x*y) (y*z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e17705 x y (z*y)))) (e17712 x y z))
theorem e17714 [Identities X] [FlexibleAll X] (x y z : X) : (b x (y*(x*(b (y*x) (x*z))))) = (y*(L (b y z) x y)) :=
  (Eq.symm (e17703 y x z (b x (y*(x*(b (y*x) (x*z))))) (e17713 y x z)))
theorem e17715 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*y) z x) = (a y z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z x)) (e9 x y))) (e17294 x (x*y) z)))
theorem e17716 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (y*(x*(b (y*x) (x*z))))) u y) = (a (L (b y z) x y) u y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u y)) (Eq.symm (e17714 x y z)))) (e17715 y (L (b y z) x y) u))
theorem e17717 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y (1:X)) z u)) = (a (L y z u) x x) :=
  (e12526 (a x x (L (b y (1:X)) z u)) (a x x (b (L y z u) (1:X))) (a (L y z u) x x) (e17463 x y z u) (e17488 x (L y z u)))
theorem e17718 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y (1:X)) z u)) = (L (a y x x) z u) :=
  (Eq.trans (e17462 x y z u) (congrArg (fun j : X => (L j z u)) (e17488 x y)))
theorem e17719 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) u u) = (L (a x u u) y z) :=
  (e12526 (a (L x y z) u u) (a u u (L (b x (1:X)) y z)) (L (a x u u) y z) (Eq.symm (e17717 u x y z)) (e17718 u x y z))
theorem e17720 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a (L z y x) u u)) = (x*(y*(a z u u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e17719 z y x u)))) (e37 x y (a z u u)))
theorem e17721 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*z) = (x*(y*(a u w w))) → (a (L u y x) w w) = z :=
  fun h1 => (e24 (x*y) (a (L u y x) w w) z (Eq.trans (e17720 x y u w) (Eq.symm h1)))
theorem e17722 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((s x y)*z)) = ((b y x)*z) :=
  (e2616 y x ((b y x)*z) ((s x y)*z) (e12517 y x z))
theorem e17723 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((s x y)*z)) = (T x ((b y x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e17722 x y z))) (e2706 x y ((s x y)*z))))
theorem e17724 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b y z)) = u → (T u (b z y)) = x :=
  fun h1 => (e12483 (T u (b z y)) (b y z) x (Eq.trans (e12840 u z y) (Eq.symm h1)))
theorem e17725 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(b x y)) (b (b (b x y) z) (1:X))) = (T (x*(b x y)) (b (b y (x*z)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(b x y)) (b j (1:X)))) (e215 x y z))) (e16952 x (b x y) (b (b x y) z))))
theorem e17726 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(b x y)) (b (b (b x y) z) (1:X))) = (T y (b (b y (x*z)) (1:X))) :=
  (Eq.trans (e17725 x y z) (congrArg (fun j : X => (T j (b (b y (x*z)) (1:X)))) (e3 x y)))
theorem e17727 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(b x y)) (b (b (b x y) z) (1:X))) = (T y (b (x*z) y)) :=
  (Eq.symm (e12439 (T y (b (x*z) y)) (T y (b (b y (x*z)) (1:X))) (T (x*(b x y)) (b (b (b x y) z) (1:X))) (Eq.symm (e2628 y y (x*z))) (e17726 x y z)))
theorem e17728 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b (b (b y x) z) (1:X))) = (T x (b (y*z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (b (b y x) z) (1:X)))) (e3 y x))) (e17727 y x z))
theorem e17729 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b (y*z) x)) = (T x (b z (b y x))) :=
  (Eq.symm (e17093 x (b y x) z (T x (b (y*z) x)) (e17728 x y z)))
theorem e17730 [Identities X] [FlexibleAll X] (x y z : X) : (T (T x (y*z)) (b z (b y x))) = x :=
  (e12571 x (y*z) x (b z (b y x)) (e17729 x y z))
theorem e17731 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b (b y x) z)) = (T x (y*z)) :=
  (e17724 (T x (y*z)) z (b y x) x (e17730 x y z))
theorem e17732 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((s x y)*z)) = (T x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j z))) (e97 x y))) (e17731 x (s x y) z)))
theorem e17733 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((b y x)*z)) = (T x (b y z)) :=
  (e12526 (T x ((b y x)*z)) (T x ((s x y)*z)) (T x (b y z)) (Eq.symm (e17723 x y z)) (e17732 x y z))
theorem e17734 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) x)*(u*(T x ((b (L x y z) x)*u)))) = (x*((b (L x y z) x)*u)) :=
  (Eq.trans (e3085 (b (L x y z) x) u x) (congrArg (fun j : X => (j*((b (L x y z) x)*u))) (e17125 x u y z)))
theorem e17735 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) x)*(u*(T x (b (L x y z) u)))) = (x*((b (L x y z) x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) x)*(u*j))) (e17733 x (L x y z) u))) (e17734 x y z u))
theorem e17736 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) x)*(u*(T x u))) = (x*((b (L x y z) x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) x)*(u*j))) (e17252 x y z u))) (e17735 x y z u))
theorem e17737 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) x)*(x*u)) = (x*((b (L x y z) x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) x)*j)) (e23 u x))) (e17736 x y z u))
theorem e17738 [Identities X] (x y z u : X) : (b (R x y z) (x*u)) = (x*(b (R x y z) u)) :=
  (e12425 (R x y z) (b (R x y z) (x*u)) (x*((R x y z)*(b (R x y z) u))) (x*(b (R x y z) u)) (e415 (R x y z) x u (R x y z)) (e766 x y z (b (R x y z) u)))
theorem e17739 [Identities X] (x y z u : X) : (s (x*y) (x*(b (R x z u) y))) = (R x z u) :=
  (e12495 (R x z u) (x*y) (x*(b (R x z u) y)) (e17738 x z u y))
theorem e17740 [Identities X] [FlexibleAll X] (x y z : X) : (R x y z) = (s (x*(z*(x*y))) (x*(y*(T z (x*y))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(z*(x*y))) (x*j))) (e14098 x y z))) (e17739 x (z*(x*y)) y z)))
theorem e17741 [Identities X] [FlexibleAll X] (x y z : X) : (R x y z) = (s (x*(z*(x*y))) ((L z y x)*(x*y))) :=
  (Eq.trans (e17740 x y z) (congrArg (fun j : X => (s (x*(z*(x*y))) j)) (e3085 x y z)))
theorem e17742 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(x*((b (L x y z) x)*u))) ((L (b (L x y z) x) u x)*(x*u))) = (R x u (b (L x y z) x)) :=
  (Eq.symm (Eq.trans (e17741 x u (b (L x y z) x)) (congrArg (fun j : X => (s (x*j) ((L (b (L x y z) x) u x)*(x*u)))) (e17737 x y z u))))
theorem e17743 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(x*((b (L x y z) x)*u))) ((b (L x y z) x)*(x*u))) = (R x u (b (L x y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(x*((b (L x y z) x)*u))) (j*(x*u)))) (e17281 x y z u))) (e17742 x y z u))
theorem e17744 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(x*((b (L x y z) x)*u))) (x*((b (L x y z) x)*u))) = (R x u (b (L x y z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(x*((b (L x y z) x)*u))) j)) (e17737 x y z u))) (e17743 x y z u))
theorem e17745 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (b (L x z u) x)) = x :=
  (Eq.symm (e12594 x (x*((b (L x z u) x)*y)) (R x y (b (L x z u) x)) (e17744 x z u y)))
theorem e17746 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x y (b (L (L x z u) w v5) (L x z u))) = x :=
  (e16972 x z u y (b (L (L x z u) w v5) (L x z u)) x (e17745 (L x z u) y w v5))
theorem e17747 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x y (L (b (L x z u) x) w v5)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e13130 x w v5 z u))) (e17746 x y w v5 z u))
theorem e17748 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (a z u x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (Eq.symm (e16902 z u x)))) (e17747 x y u z (L x u z) (z*u)))
theorem e17749 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(a z u x)) = (x*(y*(a z u x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(a z u x)))) (e17748 x y z u))) (e72 x y (a z u x))))
theorem e17750 [Identities X] [FlexibleAll X] (x y z : X) : (a (L x y z) z z) = (a x z z) :=
  (e17721 z y (a x z z) x z (e17749 z y x z))
theorem e17751 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (y*(x*(b (y*x) (x*z))))) y y) = (a (b y z) y y) :=
  (e12526 (a (b x (y*(x*(b (y*x) (x*z))))) y y) (a (L (b y z) x y) y y) (a (b y z) y y) (e17716 x y z y) (e17750 (b y z) x y))
theorem e17752 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (y*(x*(b (y*x) (x*z))))) y y) = (a z y y) :=
  (Eq.symm (e12439 (a z y y) (a (b y z) y y) (a (b x (y*(x*(b (y*x) (x*z))))) y y) (Eq.symm (e17294 y z y)) (e17751 x y z)))
theorem e17753 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (b x (1:X)) ((b y (1:X))*((b x (1:X))*(b (b (x*y) (1:X)) ((b x (1:X))*z))))) (b y (1:X)) (b y (1:X))) = (a z (b y (1:X)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (b x (1:X)) ((b y (1:X))*((b x (1:X))*(b j ((b x (1:X))*z))))) (b y (1:X)) (b y (1:X)))) (e13109 y x))) (e17752 (b x (1:X)) (b y (1:X)) z))
theorem e17754 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (b x (1:X)) ((b y (1:X))*(b ((s ((b z (1:X))*x) (x*y))*x) (1:X)))) (b y (1:X)) (b y (1:X))) = (a z (b y (1:X)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (b x (1:X)) ((b y (1:X))*j)) (b y (1:X)) (b y (1:X)))) (e17702 x (x*y) x z))) (e17753 x y z))
theorem e17755 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (b x (1:X)) (b (((s ((b y (1:X))*x) (x*z))*x)*z) (1:X))) (b z (1:X)) (b z (1:X))) = (a y (b z (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (b x (1:X)) j) (b z (1:X)) (b z (1:X)))) (e13109 z ((s ((b y (1:X))*x) (x*z))*x)))) (e17754 x z y))
theorem e17756 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (s (((s ((b x (1:X))*y) (y*z))*y)*z) y) (1:X)) (b z (1:X)) (b z (1:X))) = (a x (b z (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (b z (1:X)) (b z (1:X)))) (e13112 y (((s ((b x (1:X))*y) (y*z))*y)*z)))) (e17755 y x z))
theorem e17757 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (s (((s ((b x (1:X))*y) (y*z))*y)*z) y) (1:X)) z z) = (a x (b z (1:X)) (b z (1:X))) :=
  (e17687 (b (s (((s ((b x (1:X))*y) (y*z))*y)*z) y) (1:X)) z (a x (b z (1:X)) (b z (1:X))) (e17756 x y z))
theorem e17758 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (s (((s ((b y (1:X))*z) (z*x))*z)*x) z)) = (a y (b x (1:X)) (b x (1:X))) :=
  (e12526 (a x x (s (((s ((b y (1:X))*z) (z*x))*z)*x) z)) (a (b (s (((s ((b y (1:X))*z) (z*x))*z)*x) z) (1:X)) x x) (a y (b x (1:X)) (b x (1:X))) (Eq.symm (e17686 (s (((s ((b y (1:X))*z) (z*x))*z)*x) z) x)) (e17757 y z x))
theorem e17759 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y (((s ((b z (1:X))*y) (y*x))*y)*x))) = (a z (b x (1:X)) (b x (1:X))) :=
  (e17661 x (((s ((b z (1:X))*y) (y*x))*y)*x) y (a z (b x (1:X)) (b x (1:X))) (e17758 x z y))
theorem e17760 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y ((s ((b z (1:X))*y) (y*x))*y))) = (a z (b x (1:X)) (b x (1:X))) :=
  (e12526 (a x x (b y ((s ((b z (1:X))*y) (y*x))*y))) (a x x (b y (((s ((b z (1:X))*y) (y*x))*y)*x))) (a z (b x (1:X)) (b x (1:X))) (Eq.symm (e17684 x y ((s ((b z (1:X))*y) (y*x))*y))) (e17759 x y z))
theorem e17761 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (T (s ((b y (1:X))*z) (z*x)) z)) = (a y (b x (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (Eq.symm (e13 (s ((b y (1:X))*z) (z*x)) z)))) (e17760 x z y))
theorem e17762 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (s ((b y (1:X))*z) (z*x))) = (a y (b x (1:X)) (b x (1:X))) :=
  (e17429 x (s ((b y (1:X))*z) (z*x)) z (a y (b x (1:X)) (b x (1:X))) (e17761 x y z))
theorem e17763 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b (y*x) ((b z (1:X))*y))) = (a z (b x (1:X)) (b x (1:X))) :=
  (e17661 x ((b z (1:X))*y) (y*x) (a z (b x (1:X)) (b x (1:X))) (e17762 x z y))
theorem e17764 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y (b x ((b z (1:X))*y)))) = (a z (b x (1:X)) (b x (1:X))) :=
  (e12526 (a x x (b y (b x ((b z (1:X))*y)))) (a x x (b (y*x) ((b z (1:X))*y))) (a z (b x (1:X)) (b x (1:X))) (Eq.symm (e17660 x y ((b z (1:X))*y))) (e17763 x y z))
theorem e17765 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (L (b y (1:X)) x z)) = (a y (b x (1:X)) (b x (1:X))) :=
  (e12526 (a x x (L (b y (1:X)) x z)) (a x x (b z (b x ((b y (1:X))*z)))) (a y (b x (1:X)) (b x (1:X))) (Eq.symm (e17623 x z (b y (1:X)))) (e17764 x z y))
theorem e17766 [Identities X] [FlexibleAll X] (x y z : X) : (a (L x y z) y y) = (a x (b y (1:X)) (b y (1:X))) :=
  (e17589 y x y z (a x (b y (1:X)) (b y (1:X))) (e17765 y x z))
theorem e17767 [Identities X] [FlexibleAll X] (x y z : X) : (a (L x y z) y y) = (a x y y) :=
  (Eq.symm (e12439 (a x y y) (a x (b y (1:X)) (b y (1:X))) (a (L x y z) y y) (Eq.symm (e17587 x y)) (e17766 x y z)))
theorem e17768 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y x) z u)) = (a (L y z u) x x) :=
  (e12526 (a x x (L (b y x) z u)) (a x x (L (b y (1:X)) z u)) (a (L y z u) x x) (Eq.symm (e17682 x y z u)) (e17717 x y z u))
theorem e17769 [Identities X] [FlexibleAll X] (x y : X) : (a x y (b y (1:X))) = (a y y (b y x)) :=
  (e12526 (a x y (b y (1:X))) (a (b y x) y (b y (1:X))) (a y y (b y x)) (Eq.symm (e17564 y x)) (e17036 (b y x) y))
theorem e17770 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b x y)) = (a x x y) :=
  (Eq.symm (e12526 (a x x y) (a y x (b x (1:X))) (a x x (b x y)) (Eq.symm (e17036 y x)) (e17769 y x)))
theorem e17771 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b y (1:X))) = (a x x (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (b y j))) (e8 x))) (e17684 x y (1:X))))
theorem e17772 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b x (b y x))) = (a x x (b y (1:X))) :=
  (e12439 (a x x (b x (b y x))) (a x x (b y x)) (a x x (b y (1:X))) (e17770 x (b y x)) (e17771 x y))
theorem e17773 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b x y)) = z → (a x x y) = z :=
  fun h1 => (e17430 y x z (Eq.trans (e17769 y x) h1))
theorem e17774 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y (1:X))) = z → (a x x (b y x)) = z :=
  fun h1 => (e17773 x (b y x) z (Eq.trans (e17772 x y) h1))
theorem e17775 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b y x)) = (a y x x) :=
  (e17774 x y (a y x x) (e17488 x y))
theorem e17776 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (L x y z)) x u) = (b u w) → ((s u x)*(L x y z)) = w :=
  fun h1 => (e12576 u ((s u x)*(L x y z)) w (Eq.trans (Eq.symm (e16962 x y z u)) h1))
theorem e17777 [Identities X] (x y z u : X) : ((K x (L y z u))*(L x z u)) = (T (L x z u) y) :=
  (Eq.symm (Eq.trans (e2563 (L x z u) y) (congrArg (fun j : X => (j*(L x z u))) (e7216 x z u y))))
theorem e17778 [Identities X] (x y z u : X) : ((K x (L y z u))*(L x z u)) = (L (T x y) z u) :=
  (Eq.symm (e12439 (L (T x y) z u) (T (L x z u) y) ((K x (L y z u))*(L x z u)) (e41 x y z u) (e17777 x y z u)))
theorem e17779 [Identities X] (x y z : X) : ((K x y)*(L x x z)) = (L (T x y) x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L x x z))) (e3020 x y z))) (e17778 x y x z))
theorem e17780 [Identities X] (x y z : X) : (b (T x y) (L (T x y) x z)) = (b x (L x x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e17779 x y z))) (e8780 x y (L x x z)))
theorem e17781 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (L x x y)) x z) = (b z ((L x x y)*(b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x z)) (e17780 x z y))) (e12771 x z x y))
theorem e17782 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x y)*(b x z)) = ((s z x)*(L x x y)) :=
  (Eq.symm (e17776 x x y z ((L x x y)*(b x z)) (e17781 x y z)))
theorem e17783 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((L y y z)*(b y x))) = (L (a y y z) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e17218 y z))) (e17781 y z x)))
theorem e17784 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((L y y z)*(b y x))) = (a y y (L z y x)) :=
  (Eq.symm (e12439 (a y y (L z y x)) (L (a y y z) y x) (b x ((L y y z)*(b y x))) (e17590 y z y x) (e17783 x y z)))
theorem e17785 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((s x y)*(L y y z))) = (a y y (L z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e17782 y z x))) (e17784 x y z))
theorem e17786 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T (s ((L x x y)*z) (x*z)) u) x) = (R (T (a x x y) u) x z) :=
  (Eq.trans (e5602 (L x x y) z x u) (congrArg (fun j : X => (R (T j u) x z)) (e17218 x y)))
theorem e17787 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T (b x ((s x y)*(L y y z))) u) y) = (R (T (a y y z) u) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j u) y)) (e12887 y y z x))) (e17786 y z x u))
theorem e17788 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T (a x x (L y x z)) u) x) = (R (T (a x x y) u) x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j u) x)) (e17785 z x y))) (e17787 z x y u))
theorem e17789 [Identities X] [FlexibleAll X] (x y z u : X) : (T (a x x (L y x z)) x) = (R (T (a x x y) u) x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e17208 x (L y x z) u))) (e17788 x y z u))
theorem e17790 [Identities X] [FlexibleAll X] (x y z u : X) : (T (a x x (L (b y x) x z)) x) = (R (T (a y x x) u) x z) :=
  (Eq.trans (e17789 x (b y x) z u) (congrArg (fun j : X => (R (T j u) x z)) (e17775 x y)))
theorem e17791 [Identities X] [FlexibleAll X] (x y z u : X) : (T (a (L x y z) y y) y) = (R (T (a x y y) u) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e17768 y x y z))) (e17790 y x z u))
theorem e17792 [Identities X] [FlexibleAll X] (x y z : X) : (a (L x y z) y y) = (R (a x y y) y z) :=
  (Eq.symm (e12836 (a (L x y z) y y) y (a x y y) y z (e17791 x y z y)))
theorem e17793 [Identities X] [FlexibleAll X] (x y : X) : (L x x (b y x)) = (x*(a y x x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e17775 x y))) (e17217 x (b y x))))
theorem e17794 [Identities X] (x y z : X) : ((a x y z)*z) = (z*(a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (e17243 z x y))) (e23 (a x y z) z))
theorem e17795 [Identities X] (x y z : X) : (a x y (K y z)) = (1:X) :=
  (e2736 (K y z) y x (e2440 y z x))
theorem e17796 [Identities X] [FlexibleAll X] (x y z : X) : (K (a x y y) z) = (1:X) :=
  (Eq.symm (e12526 (1:X) (a x y (K y z)) (K (a x y y) z) (Eq.symm (e17795 x y z)) (e12590 x y y z)))
theorem e17797 [Identities X] [FlexibleAll X] (x y z : X) : (T (a x y y) z) = (a x y y) :=
  (e627 (a x y y) z (e17796 x y z))
theorem e17798 [Identities X] [FlexibleAll X] (x y z : X) : (T x (a y z z)) = x :=
  (e1 (a y z z) x (e17797 y z x))
theorem e17799 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y y)*z) = (z*(a x y y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e17797 x y z))) (e23 z (a x y y))))
theorem e17800 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((a y z z)*u)) (T (x*u) (a y z z))) = (L (a y z z) u x) :=
  (Eq.symm (Eq.trans (e13961 (a y z z) u x) (congrArg (fun j : X => (s (x*j) (T (x*u) (a y z z)))) (Eq.symm (e17799 y z u)))))
theorem e17801 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((a y z z)*u)) (x*u)) = (L (a y z z) u x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*((a y z z)*u)) j)) (e17798 (x*u) y z))) (e17800 x y z u))
theorem e17802 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((a y z z)*u)) (x*u)) = (a (L y u x) z z) :=
  (e12439 (s (x*((a y z z)*u)) (x*u)) (L (a y z z) u x) (a (L y u x) z z) (e17801 x y z u) (e17719 y u x z))
theorem e17803 [Identities X] [FlexibleAll X] (x y z u : X) : (((a (L x y z) u u)*z)*y) = (z*((R (a x u u) z y)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*z)*y)) (e17802 z x u y))) (e7081 z (a x u u) y))
theorem e17804 [Identities X] [FlexibleAll X] (x y z : X) : (x*((R (a y x x) x z)*z)) = (((a y x x)*x)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*x)*z)) (e17750 y z x))) (e17803 y z x x)))
theorem e17805 [Identities X] [FlexibleAll X] (x y z : X) : (x*((R (a y x x) x z)*z)) = ((x*(a y x x))*z) :=
  (Eq.trans (e17804 x y z) (congrArg (fun j : X => (j*z)) (e17794 y x x)))
theorem e17806 [Identities X] [FlexibleAll X] (x y z : X) : (x*((R (a y x x) x z)*z)) = ((L x x (b y x))*z) :=
  (Eq.trans (e17805 x y z) (congrArg (fun j : X => (j*z)) (Eq.symm (e17793 x y))))
theorem e17807 [Identities X] [FlexibleAll X] (x y z : X) : (x*((a (L y x z) x x)*z)) = ((L x x (b y x))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*z))) (Eq.symm (e17792 y x z)))) (e17806 x y z))
theorem e17808 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x (b y x))*z) = (x*((a y x x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*z))) (e17767 y x z))) (e17807 x y z)))
theorem e17809 [Identities X] [FlexibleAll X] (x y z : X) : (s ((L x x (b y x))*z) ((a y x x)*z)) = (R x (a y x x) z) :=
  (Eq.symm (Eq.trans (e48 x (a y x x) z) (congrArg (fun j : X => (s (j*z) ((a y x x)*z))) (Eq.symm (e17793 x y)))))
theorem e17810 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*((a y x x)*z)) ((a y x x)*z)) = (R x (a y x x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((a y x x)*z))) (e17808 x y z))) (e17809 x y z))
theorem e17811 [Identities X] [FlexibleAll X] (x y z : X) : (R x (a y x x) z) = x :=
  (Eq.symm (e12594 x ((a y x x)*z) (R x (a y x x) z) (e17810 x y z)))
theorem e17812 [Identities X] [FlexibleAll X] (x y z : X) : (R (b x (1:X)) (a y x x) z) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (b x (1:X)) j z)) (e17587 y x))) (e17811 (b x (1:X)) y z))
theorem e17813 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b (a y x x) (1:X)) z) = x :=
  (e17583 x (a y x x) z x (e17812 x y (b z (1:X))))
theorem e17814 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a x x y) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e17490 y x))) (e17813 x y z))
theorem e17815 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a y x x) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e17488 x y))) (e17814 x (b y (1:X)) z))
theorem e17816 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((b x (1:X))*((L x y z)*u)) ((b x (L x y z))*u)) = w → (a (b x (1:X)) (L x y z) u) = w :=
  fun h1 => (e13324 (b x (1:X)) (L x y z) u w (Eq.trans (congrArg (fun j : X => (b ((b x (1:X))*((L x y z)*u)) (j*u))) (e16974 x y z)) h1))
theorem e17817 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((L (T (b (b x (1:X)) (1:X)) x) y z)*u)) = ((L (s (1:X) (b x (1:X))) y z)*((b x (1:X))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*((b x (1:X))*u))) (e13442 x (1:X)))) (e17256 (b x (1:X)) x y z u)))
theorem e17818 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((L (T (b (b x (1:X)) (1:X)) x) y z)*u)) = ((L x y z)*((b x (1:X))*u)) :=
  (Eq.trans (e17817 x y z u) (congrArg (fun j : X => ((L j y z)*((b x (1:X))*u))) (e165 (1:X) x)))
theorem e17819 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((L (T x x) y z)*u)) = ((L x y z)*((b x (1:X))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((L (T j x) y z)*u))) (e12437 x))) (e17818 x y z u))
theorem e17820 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*((b x (1:X))*u)) = ((b x (1:X))*((L x y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*((L j y z)*u))) (e14 x))) (e17819 x y z u)))
theorem e17821 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (b (L x y z) (1:X)) (1:X))*((b x (1:X))*u)) ((b (b (L x y z) x) (1:X))*u)) = (a (b (b (L x y z) (1:X)) (1:X)) (b x (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b (b (L x y z) (1:X)) (1:X))*((b x (1:X))*u)) ((b j (1:X))*u))) (e3420 x y z))) (e17385 (b (L x y z) (1:X)) x u))
theorem e17822 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*((b x (1:X))*u)) ((b (b (L x y z) x) (1:X))*u)) = (a (b (b (L x y z) (1:X)) (1:X)) (b x (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*((b x (1:X))*u)) ((b (b (L x y z) x) (1:X))*u))) (e12437 (L x y z)))) (e17821 x y z u))
theorem e17823 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*((L x y z)*u)) ((b (b (L x y z) x) (1:X))*u)) = (a (b (b (L x y z) (1:X)) (1:X)) (b x (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (b (L x y z) x) (1:X))*u))) (e17820 x y z u))) (e17822 x y z u))
theorem e17824 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*((L x y z)*u)) ((b x (L x y z))*u)) = (a (b (b (L x y z) (1:X)) (1:X)) (b x (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (1:X))*((L x y z)*u)) (j*u))) (e17008 x y z))) (e17823 x y z u))
theorem e17825 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (b (L x y z) (1:X)) (1:X)) (b x (1:X)) u) = (a (b x (1:X)) (L x y z) u) :=
  (Eq.symm (e17816 x y z u (a (b (b (L x y z) (1:X)) (1:X)) (b x (1:X)) u) (e17824 x y z u)))
theorem e17826 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) (b x (1:X)) u) = (a (b x (1:X)) (L x y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (b x (1:X)) u)) (e12437 (L x y z)))) (e17825 x y z u))
theorem e17827 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(L (b x (1:X)) y z))*(b x u)) u) = (u*(s (L (b u (b x u)) y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j u)) (Eq.symm (e643 x y z u)))) (e13232 u (L (b u (b x u)) y z)))
theorem e17828 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(s (b x (b y x)) x)) z u) = (s ((y*(L (b y (1:X)) z u))*(b y x)) x) :=
  (e12439 (L (x*(s (b x (b y x)) x)) z u) (x*(s (L (b x (b y x)) z u) x)) (s ((y*(L (b y (1:X)) z u))*(b y x)) x) (e4154 x (b x (b y x)) z u) (e17827 y z u x))
theorem e17829 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(b x (s (b y x) x))) z u) = (s ((y*(L (b y (1:X)) z u))*(b y x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) z u)) (e12876 x (b y x)))) (e17828 x y z u))
theorem e17830 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(b x (b x (s x y)))) z u) = (s ((y*(L (b y (1:X)) z u))*(b y x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*(b x j)) z u)) (e13024 y x))) (e17829 x y z u))
theorem e17831 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*(L (b x (1:X)) y z))*(b x u)) u) = (L (b u (s u x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e3 u (b u (s u x))))) (e17830 u x y z)))
theorem e17832 (x y z : X) : (b (x*(y*(T z (x*y)))) (z*(x*y))) = (a x y (T z (x*y))) :=
  (Eq.symm (Eq.trans (e267 x y (T z (x*y))) (congrArg (fun j : X => (b (x*(y*(T z (x*y)))) j)) (e23 (x*y) z))))
theorem e17833 [Identities X] (x y z : X) : (b ((L x y z)*(z*y)) (x*(z*y))) = (a z y (T x (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(z*y)))) (e3085 z y x))) (e17832 z y x))
theorem e17834 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (T z (x*y))) = (a x y z) :=
  (e12439 (a x y (T z (x*y))) (b ((L z y x)*(x*y)) (z*(x*y))) (a x y z) (Eq.symm (e17833 z y x)) (e16886 x y z))
theorem e17835 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x y) (T z y)) = (a x (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x y) (T z j))) (e3 x y))) (e17834 x (b x y) z))
theorem e17836 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(L (T (b x (1:X)) y) z u)) = (T (x*(L (b x (1:X)) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(L j z u))) (Eq.symm (e13229 x y)))) (e499 x y z u))
theorem e17837 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((x*y)*z)) = (x*(K x (y*z))) :=
  (Eq.trans (e2349 x ((x*y)*z)) (congrArg (fun j : X => (x*j)) (e17137 x y z)))
theorem e17838 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((x*y)*z)) = (T x (y*z)) :=
  (Eq.symm (e12439 (T x (y*z)) (x*(K x (y*z))) (T x ((x*y)*z)) (e2349 x (y*z)) (e17837 x y z)))
theorem e17839 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((b x y)*z)) = (T x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*z))) (e3 x y))) (e17838 x (b x y) z)))
theorem e17840 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x ((b x (1:X))*y))*(L (T (b x (1:X)) y) z u)) = (T (x*(L (b x (1:X)) z u)) ((b x (1:X))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x ((b x (1:X))*y))*(L j z u))) (e12458 (b x (1:X)) y))) (e17836 x ((b x (1:X))*y) z u))
theorem e17841 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(L (b x (1:X)) y z)) ((b x (1:X))*u)) = ((T x ((1:X)*u))*(L (T (b x (1:X)) u) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (T (b x (1:X)) u) y z))) (e17839 x (1:X) u))) (e17840 x u y z)))
theorem e17842 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(L (b x (1:X)) y z)) ((b x (1:X))*u)) = ((T x u)*(L (T (b x (1:X)) u) y z)) :=
  (Eq.trans (e17841 x y z u) (congrArg (fun j : X => ((T x j)*(L (T (b x (1:X)) u) y z))) (e8 u)))
theorem e17843 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(L (b x (1:X)) y z)) ((b x (1:X))*u)) = (T (x*(L (b x (1:X)) y z)) u) :=
  (Eq.symm (e12439 (T (x*(L (b x (1:X)) y z)) u) ((T x u)*(L (T (b x (1:X)) u) y z)) (T (x*(L (b x (1:X)) y z)) ((b x (1:X))*u)) (Eq.symm (e17836 x u y z)) (e17842 x y z u)))
theorem e17844 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(L (b x (1:X)) y z)) (b x u)) = (T (x*(L (b x (1:X)) y z)) u) :=
  (e14158 (x*(L (b x (1:X)) y z)) x u (T (x*(L (b x (1:X)) y z)) u) (e17843 x y z u))
theorem e17845 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x y)*(T (x*(L (b x (1:X)) z u)) y)) = ((x*(L (b x (1:X)) z u))*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e17844 x z u y))) (e23 (b x y) (x*(L (b x (1:X)) z u))))
theorem e17846 [Identities X] [FlexibleAll X] (x y z u : X) : (((x*(L (b x (1:X)) y z))*(b x u))*(a x (b x u) (T (x*(L (b x (1:X)) y z)) u))) = (b x (u*(T (x*(L (b x (1:X)) y z)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a x (b x u) (T (x*(L (b x (1:X)) y z)) u)))) (e17845 x u y z))) (e13476 x u (T (x*(L (b x (1:X)) y z)) u)))
theorem e17847 [Identities X] [FlexibleAll X] (x y z u : X) : (((x*(L (b x (1:X)) y z))*(b x u))*(a x (b x u) (x*(L (b x (1:X)) y z)))) = (b x (u*(T (x*(L (b x (1:X)) y z)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*(L (b x (1:X)) y z))*(b x u))*j)) (e17835 x u (x*(L (b x (1:X)) y z))))) (e17846 x y z u))
theorem e17848 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*(T (x*(L (b x (1:X)) z u)) y))) = (((x*(L (b x (1:X)) z u))*(b x y))*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*(L (b x (1:X)) z u))*(b x y))*j)) (e12864 x (b x y) z u))) (e17847 x z u y)))
theorem e17849 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*(T (x*(L (b x (1:X)) z u)) y))) = ((x*(L (b x (1:X)) z u))*(b x y)) :=
  (Eq.symm (e12439 ((x*(L (b x (1:X)) z u))*(b x y)) (((x*(L (b x (1:X)) z u))*(b x y))*(1:X)) (b x (y*(T (x*(L (b x (1:X)) z u)) y))) (Eq.symm (e11 ((x*(L (b x (1:X)) z u))*(b x y)))) (e17848 x y z u)))
theorem e17850 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((x*(L (b x (1:X)) y z))*u)) = ((x*(L (b x (1:X)) y z))*(b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e23 u (x*(L (b x (1:X)) y z))))) (e17849 x u y z))
theorem e17851 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y z) (s ((x*(L (b x (1:X)) y z))*(b x u)) u)) = (a x (L (b x (1:X)) y z) u) :=
  (Eq.symm (Eq.trans (e13211 x (L (b x (1:X)) y z) u) (congrArg (fun j : X => (b (L (b x (1:X)) y z) (s j u))) (e17850 x y z u))))
theorem e17852 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y z) (L (b u (s u x)) y z)) = (a x (L (b x (1:X)) y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x (1:X)) y z) j)) (e17831 x y z u))) (e17851 x y z u))
theorem e17853 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (a x x y) z u) (1:X)) = (a (L y z u) x x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17590 x y z u))) (e17489 x (L y z u)))
theorem e17854 [Identities X] [FlexibleAll X] (x y : X) : (b (a x y y) y) = (L y y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e17488 y x))) (e17215 y x))
theorem e17855 [Identities X] [FlexibleAll X] (x y : X) : (b (L x x y) x) = (a y x x) :=
  (e16899 (b (L x x y) x) x (L x x y) (a y x x) (e5825 x x y) (e17854 y x))
theorem e17856 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x (1:X)) x y) (b z (1:X))) = (b (s z (L x x y)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b z (1:X)))) (Eq.symm (e17398 x y)))) (e13112 (L x x y) z))
theorem e17857 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (L (b x (1:X)) x y) (b x (1:X))) z u) (1:X)) = (b (L (b x (1:X)) z u) (L (b y (s y x)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b x (1:X)) z u) j)) (e17341 x z u y))) (e17400 (b x (1:X)) z u x y)))
theorem e17858 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (s x (L x x y)) (1:X)) z u) (1:X)) = (b (L (b x (1:X)) z u) (L (b y (s y x)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j z u) (1:X))) (e17856 x y x))) (e17857 x y z u))
theorem e17859 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (b (L x x y) x) (1:X)) z u) (1:X)) = (b (L (b x (1:X)) z u) (L (b y (s y x)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b j (1:X)) z u) (1:X))) (e5824 x x y))) (e17858 x y z u))
theorem e17860 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y z) (L (b u (s u x)) y z)) = (b (L (b (a u x x) (1:X)) y z) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (b j (1:X)) y z) (1:X))) (e17855 x u))) (e17859 x u y z)))
theorem e17861 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y z) (L (b u (s u x)) y z)) = (b (L (a x x u) y z) (1:X)) :=
  (Eq.trans (e17860 x y z u) (congrArg (fun j : X => (b (L j y z) (1:X))) (e17490 u x)))
theorem e17862 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (1:X)) y z) (L (b u (s u x)) y z)) = (a (L u y z) x x) :=
  (Eq.symm (e12439 (a (L u y z) x x) (b (L (a x x u) y z) (1:X)) (b (L (b x (1:X)) y z) (L (b u (s u x)) y z)) (Eq.symm (e17853 x u y z)) (e17861 x y z u)))
theorem e17863 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (L (b x (1:X)) y z) u) = (a (L u y z) x x) :=
  (e12526 (a x (L (b x (1:X)) y z) u) (b (L (b x (1:X)) y z) (L (b u (s u x)) y z)) (a (L u y z) x x) (Eq.symm (e17852 x y z u)) (e17862 x y z u))
theorem e17864 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) (b u (1:X)) (b u (1:X))) = (a (b u (1:X)) (L u y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b u (1:X)) (L j y z) x)) (e12437 u))) (e17863 (b u (1:X)) y z x)))
theorem e17865 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (L x y z) u) = (a (L u y z) x x) :=
  (Eq.symm (e17687 (L u y z) x (a (b x (1:X)) (L x y z) u) (e17864 u y z x)))
theorem e17866 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) (b x (1:X)) u) = (a (L u y z) x x) :=
  (e12526 (a (L x y z) (b x (1:X)) u) (a (b x (1:X)) (L x y z) u) (a (L u y z) x x) (e17826 x y z u) (e17865 x y z u))
theorem e17867 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x (a y z z) u) z z) = (a z (b z (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (b z (1:X)) x)) (e17815 z y u))) (e17866 z (a y z z) u x)))
theorem e17868 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x (a y z z) u) z z) = (a x z z) :=
  (Eq.symm (e12439 (a x z z) (a z (b z (1:X)) x) (a (L x (a y z z) u) z z) (Eq.symm (e17582 z x)) (e17867 x y z u)))
theorem e17869 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x (a y y z) u) y y) = (a x y y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (L x j u) y y)) (e17579 z y))) (e17868 x (b z y) y u))
theorem e17870 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L y (a x x z) u)) = (b (a y x x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17869 y x z u))) (e17490 (L y (a x x z) u) x)))
theorem e17871 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y y) (1:X)) = z → (a y y x) = z :=
  fun h1 => (e17109 (a y y x) z (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e17489 y x)) h1))
theorem e17872 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (L y (a x x z) u)) = w → (a x x y) = w :=
  fun h1 => (e17871 y x w (Eq.trans (Eq.symm (e17870 x y z u)) h1))
theorem e17873 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (K z u)) y z) = (L x y (T z u)) :=
  (e12526 (L (L x y (K z u)) y z) (L (L x y z) y (K z u)) (L x y (T z u)) (e190 x y (K z u) y z) (e16793 x y z u))
theorem e17874 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (T y z)) = (L x x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e14325 x y z))) (e17873 x x y z)))
theorem e17875 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (y*z)) = (L x x (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x x j)) (e12464 z y))) (e17874 x (z*y) z))
theorem e17876 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x x ((y*z)*(L z u w))) = (L x x (z*(y*(L z u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x x j)) (e172 y z u w))) (e17875 x (y*(L z u w)) z))
theorem e17877 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x x ((L y z u)*(w*y))) = (L x x (y*(w*(L y z u)))) :=
  (e12526 (L x x ((L y z u)*(w*y))) (L x x ((w*y)*(L y z u))) (L x x (y*(w*(L y z u)))) (e17875 x (L y z u) (w*y)) (e17876 x w y z u))
theorem e17878 [Identities X] [FlexibleAll X] (x y z u : X) : (((L x y z)*u)*x) = ((L x y z)*(u*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*(u*x))) (e12637 x u))) (e169 x u x y z)))
theorem e17879 [Identities X] [FlexibleAll X] (x y : X) : (R x y (b x (1:X))) = x :=
  (e830 x y (b x (1:X)) x (e16986 x y))
theorem e17880 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (b (L x z u) (1:X))) = x :=
  (e16972 x z u y (b (L x z u) (1:X)) x (e17879 (L x z u) y))
theorem e17881 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(b (L x z u) (1:X))) = (x*(y*(b (L x z u) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(b (L x z u) (1:X))))) (e17880 x y z u))) (e72 x y (b (L x z u) (1:X)))))
theorem e17882 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) (1:X)) u x) = (b (L x y z) (1:X)) :=
  (e230 x u (b (L x y z) (1:X)) (b (L x y z) (1:X)) (e17881 x u y z))
theorem e17883 (x y z u : X) : (b (x*y) (x*(z*y))) = u → (L (T z y) y x) = u :=
  fun h1 => (Eq.symm (e12497 (x*(z*y)) (L (T z y) y x) u (Eq.trans (congrArg (fun j : X => (b j (x*(z*y)))) (e2123 x z y)) h1)))
theorem e17884 (x y z u : X) : ((s (x*y) z)*z) = (x*u) → u = y :=
  fun h1 => (e24 x u y (Eq.trans (Eq.symm h1) (Eq.symm (Eq.symm (e17 (x*y) z)))))
theorem e17885 (x y z u : X) : ((s x y)*y) = (z*u) → (b z x) = u :=
  fun h1 => (Eq.symm (e17884 z (b z x) y u (Eq.trans (congrArg (fun j : X => ((s j y)*y)) (e3 z x)) h1)))
theorem e17886 (x y z u w : X) : (((s x y)*y)*z) = (u*w) → (b u (x*z)) = w :=
  fun h1 => (e17885 (x*z) z u w (Eq.trans (congrArg (fun j : X => (j*z)) (e22 x z y)) h1))
theorem e17887 [Identities X] (x y z u : X) : (b ((s x (L y z u))*y) (x*y)) = (L y z u) :=
  (e17886 x (L y z u) y ((s x (L y z u))*y) (L y z u) (e172 (s x (L y z u)) y z u))
theorem e17888 [Identities X] (x y z : X) : (L x y z) = (b ((z*y)*x) ((z*(y*x))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*x) ((z*(y*x))*x))) (e1576 z y x))) (e17887 (z*(y*x)) x y z)))
theorem e17889 [Identities X] (x y z u w : X) : (((x*y)*(L (b (x*y) (x*(y*z))) u w))*z) = (((x*y)*z)*(L (L z y x) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*z)*(L j u w))) (Eq.symm (e17888 z y x)))) (e188 (x*y) z (x*(y*z)) u w)))
theorem e17890 [Identities X] (x y z u w : X) : (((x*y)*(L (L z y x) u w))*z) = (((x*y)*z)*(L (L z y x) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*(L j u w))*z)) (Eq.symm (e30 z y x)))) (e17889 x y z u w))
theorem e17891 [Identities X] (x y z u w : X) : (((x*y)*z)*(L (L z y x) u w)) = ((x*(y*(L z u w)))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e213 x y z u w))) (e17890 x y z u w)))
theorem e17892 [Identities X] [FlexibleAll X] (x y : X) : (L (b (b x (1:X)) (1:X)) (b x (1:X)) ((b x (1:X))*(b y (1:X)))) = (b (R (b x (1:X)) x y) (1:X)) :=
  (e12526 (L (b (b x (1:X)) (1:X)) (b x (1:X)) ((b x (1:X))*(b y (1:X)))) (L (b (b x (1:X)) (1:X)) (b x (1:X)) (b y (1:X))) (b (R (b x (1:X)) x y) (1:X)) (e12719 (b x (1:X)) (b y (1:X))) (e13124 (b x (1:X)) x y))
theorem e17893 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) ((b x (1:X))*(b y (1:X)))) = (b (R (b x (1:X)) x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) ((b x (1:X))*(b y (1:X))))) (e12437 x))) (e17892 x y))
theorem e17894 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) (b (y*x) (1:X))) = (b (R (b x (1:X)) x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b x (1:X)) j)) (e13109 x y))) (e17893 x y))
theorem e17895 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) (b (y*x) (1:X))) = (L x (b x (1:X)) (b y (1:X))) :=
  (Eq.symm (e12439 (L x (b x (1:X)) (b y (1:X))) (b (R (b x (1:X)) x y) (1:X)) (L x (b x (1:X)) (b (y*x) (1:X))) (e13123 x x y) (e17894 x y)))
theorem e17896 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) (b y (1:X))) = (L x x (y*x)) :=
  (e12526 (L x (b x (1:X)) (b y (1:X))) (L x (b x (1:X)) (b (y*x) (1:X))) (L x x (y*x)) (Eq.symm (e17895 x y)) (e17326 x (y*x)))
theorem e17897 [Identities X] [FlexibleAll X] (x y : X) : (L x x (y*x)) = (L x x y) :=
  (Eq.symm (e12526 (L x x y) (L x (b x (1:X)) (b y (1:X))) (L x x (y*x)) (Eq.symm (e17326 x y)) (e17896 x y)))
theorem e17898 [Identities X] [FlexibleAll X] (x y z u : X) : (((x*y)*y)*(L (L y y x) z u)) = ((x*y)*(y*(L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*y)*(L j z u))) (e17897 y x))) (e213 (x*y) y y z u))
theorem e17899 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(y*(L y z u)))*y) = ((x*y)*(y*(L y z u))) :=
  (e12526 ((x*(y*(L y z u)))*y) (((x*y)*y)*(L (L y y x) z u)) ((x*y)*(y*(L y z u))) (Eq.symm (e17891 x y y z u)) (e17898 x y z u))
theorem e17900 [Identities X] (x y z u : X) : (b ((x*(L y z u))*y) ((x*(y*(L y z u)))*y)) = (L y (L y z u) x) :=
  (Eq.symm (Eq.trans (e17888 y (L y z u) x) (congrArg (fun j : X => (b ((x*(L y z u))*y) ((x*j)*y))) (e17491 y z u))))

end AimBound.Cert
