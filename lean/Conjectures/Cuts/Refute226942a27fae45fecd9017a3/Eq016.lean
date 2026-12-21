import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq015

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:6886. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e9230 [Identities X] (x y z u : X) : (b (T (T (x*(K y x)) z) u) (T (T x z) u)) = (K (T x z) (T y u)) :=
  (Eq.trans (e9229 x y z u) (e2562 (T x z) u y))
theorem e9231 [Identities X] (x y z u : X) : (b (T (T (x*(K y x)) z) u) (T (T x z) u)) = (K x (T (T y u) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9230 x y z u))) (e2562 x z (T y u)))
theorem e9232 [Identities X] (x y z u w : X) : (b (T (T (x*(K (y*(T x z)) x)) u) w) (T (T x u) w)) = (K x (T (T ((T x z)*y) w) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (T (x*j) u) w) (T (T x u) w))) (e9227 x z y))) (e9231 x ((T x z)*y) u w))
theorem e9233 [Identities X] (x y z u w : X) : (K x (T (T ((T x y)*z) u) w)) = (K x (T (T (z*(T x y)) u) w)) :=
  (Eq.trans (Eq.symm (e9232 x z y w u)) (e9231 x (z*(T x y)) w u))
theorem e9234 [Identities X] (x y z u : X) : (b (T (x*(T (b x y) z)) u) (T y u)) = (K z (b (T x u) (T y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T y u))) (e536 x u y z))) (e2725 (T x u) (T y u) z))
theorem e9235 [Identities X] (x y z u : X) : (K x (b (T (b y z) u) (T z u))) = (b (T ((K y x)*z) u) (T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j u) (T z u))) (e3961 y z x))) (e9234 (b y z) z x u)))
theorem e9236 [Identities X] (x y z u : X) : ((T ((K x y)*z) u)*(K y (b (T (b x z) u) (T z u)))) = (T z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T ((K x y)*z) u)*j)) (Eq.symm (e9235 y x z u)))) (e3 (T ((K x y)*z) u) (T z u)))
theorem e9237 [Identities X] (x y z u : X) : (K x (T ((K y x)*z) u)) = (K x (T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e9236 y x z u))) (e6026 x (T ((K y x)*z) u) (b (T (b y z) u) (T z u)))))
theorem e9238 [Identities X] (x y z u : X) : (K x (T ((K x y)*z) u)) = (K x (T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j u))) (e2615 y x z))) (e9237 x y ((K x y)*z) u)))
theorem e9239 [Identities X] (x y z u : X) : (K x (T (y*(K x z)) u)) = (K x (T y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j u))) (e2595 x z y))) (e9238 x (T z y) y u))
theorem e9240 [Identities X] (x y z u w : X) : (K x (T (T ((K y x)*z) u) w)) = (K x (T (T z u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j w))) (e9236 y x z u))) (e9239 x (T ((K y x)*z) u) (b (T (b y z) u) (T z u)) w)))
theorem e9241 [Identities X] (x y z u w : X) : (K x (T (T ((T x y)*z) u) w)) = (K x (T (T (x*z) u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (T j u) w))) (e5440 y x z))) (e9240 x y ((T x y)*z) u w)))
theorem e9242 [Identities X] (x y z u w : X) : (K x (T (T (y*(T x z)) u) w)) = (K x (T (T (x*y) u) w)) :=
  (Eq.trans (Eq.symm (e9233 x z y u w)) (e9241 x z y u w))
theorem e9243 [Identities X] (x y z u : X) : (K x (T (b (s y (y*z)) x) u)) = (K x (T (T (x*z) y) u)) :=
  (Eq.trans (Eq.symm (e9226 x z u y)) (e9242 x z u y u))
theorem e9244 [Identities X] (x y z u : X) : (K x (T (b (s y (z*y)) x) u)) = (K x (T (T (x*(T z y)) y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b (s y j) x) u))) (e23 y z))) (e9243 x y (T z y) u))
theorem e9245 [Identities X] (x y : X) : (R (s (1:X) (s (1:X) (s (1:X) x))) x y) = (s (x*(s y (x*y))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x y)) (e6793 x (1:X)))) (e1436 x x y))
theorem e9246 [Identities X] (x y z : X) : (K x (T (b (s y (z*y)) x) z)) = (K x (b (R (s (1:X) (s (1:X) (s (1:X) z))) z y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (Eq.symm (e9245 z y)))) (e6432 x z (s y (z*y)))))
theorem e9247 [Identities X] (x y z : X) : (K x (T (T (x*(T y z)) z) y)) = (K x (b (R (s (1:X) (s (1:X) (s (1:X) y))) y z) x)) :=
  (Eq.trans (Eq.symm (e9244 x z y y)) (e9246 x z y))
theorem e9248 [Identities X] (x y z : X) : ((K x y)*(x*(K z x))) = ((K z x)*(T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2577 x y (K z x)))) (e3593 x y z))
theorem e9249 [Identities X] (x y : X) : (s ((b (L (b x (1:X)) x y) (1:X))*y) (b (L (b x (1:X)) x y) (1:X))) = (y*(K x y)) :=
  (Eq.trans (e5472 (L (b x (1:X)) x y) y) (congrArg (fun j : X => (y*j)) (Eq.symm (e1893 x y))))
theorem e9250 [Identities X] (x y z : X) : (T (s (x*y) x) (K y z)) = (s (x*y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e2566 y z))) (e66 x y (K y z))))
theorem e9251 [Identities X] (x y z : X) : (T (K x y) (s (z*x) z)) = (K x y) :=
  (e1 (s (z*x) z) (K x y) (e9250 z x y))
theorem e9252 [Identities X] (x y z : X) : (T (K x y) (x*(K z x))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e9249 z x))) (e9251 x y (b (L (b z (1:X)) z x) (1:X))))
theorem e9253 [Identities X] (x y z : X) : ((K x y)*(x*(K z x))) = ((x*(K z x))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K z x))*j)) (e9252 x y z))) (e23 (x*(K z x)) (K x y))))
theorem e9254 [Identities X] (x y z : X) : ((x*(K y x))*(K x z)) = ((K y x)*(T x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9248 x z y)) (e9253 x z y)))
theorem e9255 [Identities X] (x y : X) : (T (x*(K (x*y) x)) (y*x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (y*x))) (e5463 y x))) (e2592 x (y*x)))
theorem e9256 [Identities X] (x y z : X) : (T x (y*(K y z))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4922 y z x))) (e4917 x y z))
theorem e9257 [Identities X] (x y z u : X) : (T x (T y (z*(K u z)))) = (T x (y*(K (T y u) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e8420 y z u))) (e9256 x y (z*(K u z)))))
theorem e9258 [Identities X] (x y z u : X) : (K (T x (y*(K z y))) u) = (s u (T u (x*(K (T x z) y)))) :=
  (Eq.trans (e3296 (T x (y*(K z y))) u) (congrArg (fun j : X => (s u j)) (e9257 u x y z)))
theorem e9259 [Identities X] (x y z u : X) : (K (T x (y*(K z y))) u) = (K (x*(K (T x z) y)) u) :=
  (Eq.symm (Eq.trans (e3296 (x*(K (T x z) y)) u) (Eq.symm (e9258 x y z u))))
theorem e9260 [Identities X] (x y z u : X) : (K (T (x*(K (x*y) x)) (z*(K (y*x) z))) u) = (K ((x*(K (x*y) x))*(K x z)) u) :=
  (Eq.trans (e9259 (x*(K (x*y) x)) z (y*x) u) (congrArg (fun j : X => (K ((x*(K (x*y) x))*(K j z)) u)) (e9255 x y)))
theorem e9261 [Identities X] (x y z u : X) : (K (T x (y*(K (z*x) y))) (T u (x*z))) = (K ((x*(K (x*z) x))*(K x y)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e9260 x z y u)) (e2980 x (x*z) (y*(K (z*x) y)) u)))
theorem e9262 [Identities X] (x y z u : X) : (K (T (s x (s x y)) z) u) = (K (T y z) (T u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e3846 x y z))) (e2883 x (T y z) u))
theorem e9263 [Identities X] (x y z u : X) : (K (T (T x y) z) (T u y)) = (K (T x z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u y))) (e63 x z y))) (e2600 (T x z) y u))
theorem e9264 [Identities X] (x y z u : X) : (K (T (s x (s x y)) z) u) = (K (T y z) (T u (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T j z) (T u (b y x)))) (e2245 x y))) (e9263 (s x (s x y)) (b y x) z u)))
theorem e9265 [Identities X] (x y z u : X) : (K (T x y) (T z (b x u))) = (K (T x y) (T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9262 u x y z)) (e9264 u x y z)))
theorem e9266 [Identities X] (x y z u : X) : (K (T x y) (T z (x*u))) = (K (T x y) (T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) (T z j))) (e9 x u))) (e9265 x y z (x*u))))
theorem e9267 [Identities X] (x y z u : X) : (K (T x (y*(K (z*x) y))) (T u z)) = (K ((x*(K (x*z) x))*(K x y)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e9261 x y z u)) (e9266 x (y*(K (z*x) y)) u z)))
theorem e9268 [Identities X] (x y z : X) : (K (T x (x*y)) z) = (K (T x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2677 x y))) (e2513 (T x (x*y)) y z)))
theorem e9269 [Identities X] (x y z : X) : (K (T x (y*x)) z) = (K (T x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (Eq.symm (e2674 x y)))) (e9268 x y z))
theorem e9270 [Identities X] (x y z u : X) : (K (T x (y*(K (z*x) y))) u) = (K (x*(K (T x z) y)) u) :=
  (Eq.trans (e9259 x y (z*x) u) (congrArg (fun j : X => (K (x*j) u)) (e9269 x z y)))
theorem e9271 [Identities X] (x y z u : X) : (K ((x*(K (x*y) x))*(K x z)) u) = (K (x*(K (T x y) z)) (T u y)) :=
  (Eq.trans (Eq.symm (e9267 x z y u)) (e9270 x z y (T u y)))
theorem e9272 [Identities X] (x y z : X) : ((K x y)*((K y z)*(T y x))) = (T y z) :=
  (e2616 y x (T y z) ((K y z)*(T y x)) (e4925 y x z))
theorem e9273 [Identities X] (x y z : X) : ((K x y)*(T (T y z) x)) = (T y (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e9219 y z x))) (e9272 x y (T z x)))
theorem e9274 [Identities X] (x y z : X) : (T ((K x y)*(T y z)) x) = (T y (T z x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2887 x y (T y z)))) (e9273 x y z))
theorem e9275 [Identities X] (x y z : X) : (T ((K x y)*(T y z)) x) = (T y (s (x*z) x)) :=
  (Eq.symm (Eq.trans (e4929 y x z) (Eq.symm (e9274 x y z))))
theorem e9276 [Identities X] (x y z : X) : (T ((K x y)*(T y z)) x) = (y*(K (T y x) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9275 x y z))) (e5295 y x z))
theorem e9277 [Identities X] (x y z u : X) : (K (x*(K (T x y) z)) (T u y)) = (K ((K y x)*(T x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u y))) (e9276 y x z))) (e2600 ((K y x)*(T x z)) y u))
theorem e9278 [Identities X] (x y z u : X) : (K ((x*(K (x*y) x))*(K x z)) u) = (K ((K y x)*(T x z)) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e9271 x y z u))) (e9277 x y z u))
theorem e9279 [Identities X] (x y z u : X) : (K ((K (x*y) x)*(T x z)) u) = (K ((K y x)*(T x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e9254 x (x*y) z))) (e9278 x y z u))
theorem e9280 [Identities X] (x y z : X) : ((K x (T y z))*(T y z)) = (T (y*(K x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e7181 y x z))) (e6762 x (T y z))))
theorem e9281 [Identities X] (x y z : X) : (T (x*(K (T y z) x)) z) = ((K y x)*(T x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x z))) (e2600 y z x))) (e9280 (T y z) x z)))
theorem e9282 [Identities X] (x y z u : X) : (K ((K x y)*(T y z)) (T u z)) = (K (y*(K (T x z) y)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u z))) (e9281 y x z))) (e2600 (y*(K (T x z) y)) z u))
theorem e9283 [Identities X] (x y z u : X) : (K ((K x y)*(T y z)) (T u z)) = (K y (T u (T x z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9282 x y z u))) (e2969 y (T x z) u))
theorem e9284 [Identities X] (x y z u : X) : (K ((K (x*y) x)*(T x z)) (T u z)) = (K x (T u (T y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9279 x y z (T u z)))) (e9283 y x z u))
theorem e9285 [Identities X] (x y z u : X) : (K x (T y (T (x*z) u))) = (K x (T y (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9284 x z u y)) (e9283 (x*z) x u y)))
theorem e9286 [Identities X] (x y z : X) : (K x (T (x*y) (T y z))) = (K x (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1035 (x*y) z))) (e9285 x (x*y) y z)))
theorem e9287 [Identities X] (x y z : X) : (K x (T (x*(T y z)) y)) = (K x (x*(T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4928 (x*(T y z)) y z))) (e9286 x (T y z) z))
theorem e9288 [Identities X] (x y z u : X) : (K x (T (T (x*(T y z)) u) y)) = (T (K x (x*(T y z))) u) :=
  (Eq.trans (e4007 x (x*(T y z)) u y) (congrArg (fun j : X => (T j u)) (e9287 x y z)))
theorem e9289 [Identities X] (x y z u : X) : (K x (T (T (x*(T y z)) u) y)) = (K x (T (x*(T y z)) u)) :=
  (Eq.symm (Eq.trans (e2558 x (x*(T y z)) u) (Eq.symm (e9288 x y z u))))
theorem e9290 [Identities X] (x y z : X) : (K x (T (x*(T y z)) z)) = (K x (b (R (s (1:X) (s (1:X) (s (1:X) y))) y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9247 x y z)) (e9289 x y z z)))
theorem e9291 [Identities X] (x y z u w : X) : (K x (b (R (s (1:X) y) z u) w)) = (K x (b (R (b y (1:X)) z u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e1545 y z u))) (e8653 x (R (s (1:X) y) z u) w)))
theorem e9292 [Identities X] (x y z : X) : (K x (T (x*(T y z)) z)) = (K x (b (R (b (s (1:X) (s (1:X) y)) (1:X)) y z) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9290 x y z))) (e9291 x (s (1:X) (s (1:X) y)) y z x))
theorem e9293 [Identities X] (x y z : X) : (K x (T (x*(T y z)) z)) = (K x (b (R (s (1:X) y) y z) x)) :=
  (Eq.trans (e9292 x y z) (congrArg (fun j : X => (K x (b (R j y z) x))) (e97 (1:X) (s (1:X) y))))
theorem e9294 [Identities X] (x y z u : X) : (K x (b (R (s (1:X) y) z u) x)) = (R (K x (x*y)) z u) :=
  (Eq.trans (e9291 x y z u x) (e8138 x y z u))
theorem e9295 [Identities X] (x y z : X) : (R (K x (x*y)) y z) = (K x (T (x*(T y z)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e9293 x y z))) (e9294 x y y z)))
theorem e9296 [Identities X] (x y z u w : X) : (R (R (K x (x*y)) y z) (x*u) w) = (K (R x u w) (T (x*(T y z)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*u) w)) (Eq.symm (e9295 x y z)))) (e3991 x (T (x*(T y z)) z) u w))
theorem e9297 [Identities X] (x y z u w v5 : X) : (R (R (K x y) z u) (x*w) v5) = (R (K (R x w v5) y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e3991 x y w v5))) (e547 (K x y) (x*w) v5 z u)))
theorem e9298 [Identities X] (x y z u w : X) : (R (K (R x y z) (x*u)) u w) = (K (R x y z) (T (x*(T u w)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9296 x u w y z)) (e9297 x (x*u) u w y z)))
theorem e9299 [Identities X] (x y z u w : X) : (R (K (R x y z) (x*u)) u w) = (K (R x y z) (x*u)) :=
  (Eq.trans (e9298 x y z u w) (e9203 x y z u w))
theorem e9300 [Identities X] (x y z u w : X) : (R (K x (R (x*y) z u)) y w) = (K (R x z u) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y w)) (e6812 x z u (x*y)))) (e9299 x z u y w))
theorem e9301 [Identities X] (x y z u w : X) : (K x (R (R (x*y) z u) y w)) = (K (R x z u) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9300 x y z u w)) (e6811 x (R (x*y) z u) y w)))
theorem e9302 [Identities X] (x y z u w : X) : (K x (R (R (x*y) z u) y w)) = (K x (R (x*y) z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9301 x y z u w))) (e6812 x z u (x*y)))
theorem e9303 [Identities X] (x y z : X) : (K (x*y) (R x y z)) = (K (x*y) x) :=
  (Eq.trans (Eq.symm (e3472 (x*y) x y z)) (e3170 (x*y) x z))
theorem e9304 [Identities X] (x y z u : X) : (R (K (x*y) x) ((x*y)*z) u) = (K (x*y) (R (R x y z) (y*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j ((x*y)*z) u)) (e9303 x y z))) (e8086 (x*y) x y z u))
theorem e9305 [Identities X] (x y z u : X) : (K (x*y) (R (R x y z) (y*z) u)) = (K (R (x*y) z u) x) :=
  (Eq.trans (Eq.symm (e9304 x y z u)) (e3991 (x*y) x z u))
theorem e9306 [Identities X] (x y z u w : X) : (K (R (R x y z) (y*z) u) (x*y)) = (s w ((K (R (x*y) z u) x)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e9305 x y z u))) (e2831 w (x*y) (R (R x y z) (y*z) u))))
theorem e9307 [Identities X] (x y z u : X) : (K (R (R x y z) (y*z) u) (x*y)) = (K x (R (x*y) z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9306 x y z u (1:X)))) (e2831 (1:X) (R (x*y) z u) x))
theorem e9308 [Identities X] (x y z u : X) : (K (R x y z) (R (x*y) (y*z) u)) = (K x (R (x*y) z u)) :=
  (Eq.trans (Eq.symm (e6812 (R x y z) (y*z) u (x*y))) (e9307 x y z u))
theorem e9309 [Identities X] (x y z u : X) : (K x (R (R (x*y) (y*z) u) y z)) = (K x (R (x*y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9308 x y z u)) (e6812 x y z (R (x*y) (y*z) u))))
theorem e9310 [Identities X] (x y z u : X) : (K x (R (x*y) (y*z) u)) = (K x (R (x*y) z u)) :=
  (Eq.trans (Eq.symm (e9302 x y (y*z) u z)) (e9309 x y z u))
theorem e9311 [Identities X] (x y z : X) : (K x (b (R (b y (1:X)) y z) x)) = (K x (x*y)) :=
  (Eq.trans (e8138 x y y z) (e8137 x y z))
theorem e9312 (x y z : X) : (R (R (s (1:X) x) x y) (x*y) z) = (s (y*z) ((x*y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*y) z)) (Eq.symm (e293 x y)))) (e49 y (x*y) z))
theorem e9313 [Identities X] (x y z u : X) : (R (K x (b (R (s (1:X) y) y z) x)) (y*z) u) = (K x (b (s (z*u) ((y*z)*u)) x)) :=
  (Eq.trans (e6661 x (R (s (1:X) y) y z) (y*z) u) (congrArg (fun j : X => (K x (b j x))) (e9312 y z u)))
theorem e9314 [Identities X] (x y z u : X) : (R (K x (b (R (b y (1:X)) y z) x)) (y*z) u) = (K x (b (s (z*u) ((y*z)*u)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (y*z) u)) (e9291 x y y z x))) (e9313 x y z u))
theorem e9315 [Identities X] (x y z u : X) : (R (K x (x*y)) (y*z) u) = (K x (b (s (z*u) ((y*z)*u)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (y*z) u)) (e9311 x y z))) (e9314 x y z u))
theorem e9316 [Identities X] (x y z u : X) : (R (K x (x*y)) (y*z) u) = (K x (x*(s ((y*z)*u) (z*u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9315 x y z u))) (e9199 x (z*u) ((y*z)*u)))
theorem e9317 [Identities X] (x y z u : X) : (R (K x (x*y)) (y*z) u) = (K x (x*(R y z u))) :=
  (Eq.trans (e9316 x y z u) (congrArg (fun j : X => (K x (x*j))) (Eq.symm (e48 y z u))))
theorem e9318 [Identities X] (x y z u : X) : (K x (R (x*y) (y*z) u)) = (K x (x*(R y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9317 x y z u)) (e6811 x (x*y) (y*z) u)))
theorem e9319 [Identities X] (x y z u : X) : (K x (R (x*y) z u)) = (K x (x*(R y z u))) :=
  (Eq.trans (Eq.symm (e9310 x y z u)) (e9318 x y z u))
theorem e9320 [Identities X] (x y z u : X) : ((K x (R (x*y) z u))*x) = (T x (x*(R y z u))) :=
  (Eq.symm (Eq.trans (e2563 x (x*(R y z u))) (congrArg (fun j : X => (j*x)) (Eq.symm (e9319 x y z u)))))
theorem e9321 [Identities X] (x y z u : X) : (T x (R (x*y) z u)) = (T x (x*(R y z u))) :=
  (Eq.trans (e2563 x (R (x*y) z u)) (e9320 x y z u))
theorem e9322 [Identities X] (x y z u w v5 : X) : ((R ((a x y x)*z) u w)*v5) = ((a x y x)*((R z u w)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (Eq.symm (e7310 x y z u w)))) (e7303 x y (R z u w) v5))
theorem e9323 [Identities X] (x y z u w v5 : X) : ((R (x*(a y z y)) u w)*v5) = ((a y z y)*((R x u w)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j u w)*v5)) (e5398 y z x))) (e9322 y z x u w v5))
theorem e9324 [Identities X] (x y z u : X) : ((R (x*(a y x y)) z u)*y) = (y*(R (b y (T (y*x) y)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j z u)*y)) (e7342 y x))) (e546 (T (y*x) y) y z u))
theorem e9325 [Identities X] (x y z u : X) : (T (x*(R (b x (x*y)) z u)) x) = ((R (y*(a x y x)) z u)*x) :=
  (Eq.trans (e7543 x (x*y) z u) (Eq.symm (e9324 y x z u)))
theorem e9326 [Identities X] (x y z u : X) : ((R (x*(a y x y)) z u)*y) = (T (y*(R x z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (y*(R j z u)) y)) (e9 y x))) (e9325 y x z u)))
theorem e9327 [Identities X] (x y z u : X) : ((a x y x)*((R y z u)*x)) = (T (x*(R y z u)) x) :=
  (Eq.trans (Eq.symm (e9323 y x y z u x)) (e9326 y x z u))
theorem e9328 [Identities X] (x y z : X) : ((a x y x)*(z*x)) = (z*(R x y x)) :=
  (Eq.trans (e5398 x y (z*x)) (e8885 z x y))
theorem e9329 [Identities X] (x y z u : X) : ((R x y z)*(R u x u)) = (T (u*(R x y z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e9327 u x y z)) (e9328 u x (R x y z))))
theorem e9330 [Identities X] (x y : X) : (b (T x y) (x*y)) = (T y x) :=
  (e117 (T x y) (T y x) (x*y) (e1743 x y))
theorem e9331 [Identities X] (x y z u : X) : (b ((R x y z)*(R u x u)) ((u*(R x y z))*u)) = (T u (u*(R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((u*(R x y z))*u))) (Eq.symm (e9329 x y z u)))) (e9330 (u*(R x y z)) u))
theorem e9332 [Identities X] (x y z : X) : (b ((x*y)*(a (T y x) z (T y x))) ((y*x)*y)) = (L (T y x) z (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*(a (T y x) z (T y x))) j)) (e139 x y))) (e8217 (x*y) (T y x) z))
theorem e9333 [Identities X] (x y z : X) : (b ((x*y)*(a y z y)) ((y*x)*y)) = (L (T y x) z (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*j) ((y*x)*y))) (e6324 y x z))) (e9332 x y z))
theorem e9334 [Identities X] (x y z : X) : (b (x*(R y z y)) ((y*x)*y)) = (L (T y x) z (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((y*x)*y))) (e8885 x y z))) (e9333 x y z))
theorem e9335 [Identities X] (x y z u : X) : (L (T x (R y z u)) y (T x (R y z u))) = (T x (x*(R y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9331 y z u x)) (e9334 (R y z u) x y)))
theorem e9336 [Identities X] (x y z u : X) : (L (T x (R y z u)) y (T x (R y z u))) = (T x (R (x*y) z u)) :=
  (Eq.trans (e9335 x y z u) (Eq.symm (e9321 x y z u)))
theorem e9337 [Identities X] (x y z u : X) : (L (T x (R y z u)) y x) = (T x (R (x*y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9336 x y z u)) (e6322 x (R y z u) y (R y z u))))
theorem e9338 [Identities X] (x y z u w : X) : (L (T x (R (s y (T (s (1:X) (s (1:X) x)) z)) u w)) (s y (T (s (1:X) (s (1:X) x)) z)) x) = (T x (R ((b (b x (1:X)) (1:X))*(s y (T x z))) u w)) :=
  (Eq.trans (e9337 x (s y (T (s (1:X) (s (1:X) x)) z)) u w) (congrArg (fun j : X => (T x (R j u w))) (Eq.symm (e5218 x y z))))
theorem e9339 [Identities X] (x y z u w : X) : (L (T x (R (s y (T (b (s (1:X) x) (1:X)) z)) u w)) (s y (T (s (1:X) (s (1:X) x)) z)) x) = (T x (R ((b (b x (1:X)) (1:X))*(s y (T x z))) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (s y (T (s (1:X) (s (1:X) x)) z)) x)) (e5322 x y (s (1:X) x) z u w))) (e9338 x y z u w))
theorem e9340 [Identities X] (x y z u w : X) : (L (T x (R (s y (T x z)) u w)) (s y (T (s (1:X) (s (1:X) x)) z)) x) = (T x (R ((b (b x (1:X)) (1:X))*(s y (T x z))) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x (R (s y (T j z)) u w)) (s y (T (s (1:X) (s (1:X) x)) z)) x)) (e97 (1:X) x))) (e9339 x y z u w))
theorem e9341 [Identities X] (x y z u w : X) : (L (T x (R (b x y) z u)) (s y (T (s (1:X) (s (1:X) x)) w)) x) = (T x (R ((b (b x (1:X)) (1:X))*(s y (T x w))) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (s y (T (s (1:X) (s (1:X) x)) w)) x)) (e5284 x y w z u))) (e9340 x y w z u))
theorem e9342 [Identities X] (x y z u w : X) : (L x (s y (T (s (1:X) z) u)) w) = (L x (s y (T (b z (1:X)) u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j w)) (e5289 y z u))) (e8389 x (s y (T (b z (1:X)) u)) z w))
theorem e9343 [Identities X] (x y z u w : X) : (L (T x (R (b x y) z u)) (s y (T (b (s (1:X) x) (1:X)) w)) x) = (T x (R ((b (b x (1:X)) (1:X))*(s y (T x w))) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9341 x y z u w)) (e9342 (T x (R (b x y) z u)) y (s (1:X) x) w x)))
theorem e9344 [Identities X] (x y z u w : X) : (T x (R ((b (b x (1:X)) (1:X))*(s y (T x z))) u w)) = (L (T x (R (b x y) u w)) (s y (T x z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x (R (b x y) u w)) (s y (T j z)) x)) (e97 (1:X) x))) (e9343 x y u w z)))
theorem e9345 [Identities X] (x y z u : X) : (b x (y*(K z (T x u)))) = (T (s y (T x (T z u))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*j))) (e2562 z u x))) (e4598 x y (T z u)))
theorem e9346 [Identities X] (x y z : X) : (b x (y*(K z (T x y)))) = (b (T x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e2557 y z x)))) (e4992 x z y))
theorem e9347 [Identities X] (x y z : X) : (T (s x (T y (T z x))) y) = (b (T y z) x) :=
  (Eq.trans (Eq.symm (e9345 y x z x)) (e9346 y x z))
theorem e9348 [Identities X] (x y z : X) : (T (s x (T y z)) y) = (b (T y (T z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x j) y)) (e4928 y z x))) (e9347 x y (T z x)))
theorem e9349 [Identities X] (x y : X) : ((T x y)*(T y (x*y))) = (x*(L y x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (Eq.symm (e2674 y x)))) (e5359 x y))
theorem e9350 [Identities X] (x y : X) : ((K x y)*(T y (x*y))) = (L y x y) :=
  (e2 x (L y x y) ((T x y)*(T y (x*y))) ((K x y)*(T y (x*y))) (Eq.symm (e9349 x y)) (e2560 x y (T y (x*y))))
theorem e9351 [Identities X] (x y z : X) : ((K ((K x y)*z) y)*(T y ((K x y)*(z*y)))) = (L y ((K x y)*z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K ((K x y)*z) y)*(T y j))) (e3460 x y z))) (e9350 ((K x y)*z) y))
theorem e9352 [Identities X] (x y z : X) : ((K x y)*(T y ((K z y)*(x*y)))) = (L y ((K z y)*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T y ((K z y)*(x*y))))) (e5275 z y x))) (e9351 z y x))
theorem e9353 [Identities X] (x y z : X) : (L x ((K y x)*z) x) = ((K z x)*(T x (z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z x)*j)) (e5943 x y (z*x)))) (e9352 z x y)))
theorem e9354 [Identities X] (x y z : X) : (L x ((K y x)*z) x) = (L x z x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9353 x y z))) (e9350 z x))
theorem e9355 [Identities X] (x y z : X) : (L x (b (T x y) z) x) = (L x (b x z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (e2842 y x z))) (e9354 x y (b x z)))
theorem e9356 [Identities X] (x y z : X) : ((T x (x*(T y (K x z))))*(K y x)) = (L x (T y (K x z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (x*(T y (K x z))))*j)) (e7791 y x z))) (e5380 x (T y (K x z))))
theorem e9357 [Identities X] (x y z : X) : (L x (T y (K x z)) x) = ((T x (x*y))*(K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (e2652 x x y z))) (e9356 x y z)))
theorem e9358 [Identities X] (x y z : X) : (L x (T y (K x z)) x) = (L x y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9357 x y z))) (e5380 x y))
theorem e9359 [Identities X] (x y z : X) : (L x (T y (K x z)) x) = (L x (T y (T x z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (e7733 y x z))) (e8724 x (T y (K x z)))))
theorem e9360 [Identities X] (x y z : X) : (L x (T y (T x z)) x) = (L x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9358 x y z)) (e9359 x y z)))
theorem e9361 [Identities X] (x y z : X) : (L x (s y (T x z)) x) = (L x (b (T x z) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (e43 y (T x z)))) (e9360 x (s y (T x z)) z)))
theorem e9362 [Identities X] (x y z : X) : (L x (s y (T x z)) x) = (L x (b x y) x) :=
  (Eq.trans (e9361 x y z) (e9355 x z y))
theorem e9363 [Identities X] (x y z : X) : (T (s (x*(K y z)) (s x (T z y))) (x*(K y z))) = (L z (b z (x*(K y z))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (x*(K y z)) j) (x*(K y z)))) (e5191 x y z))) (e2256 (x*(K y z)) z))
theorem e9364 [Identities X] (x y z : X) : (T (s (x*(K y z)) (s x (T z y))) (x*(K y z))) = (L z (T (s x (T z y)) z) z) :=
  (Eq.trans (e9363 x y z) (congrArg (fun j : X => (L z j z)) (e4598 z x y)))
theorem e9365 [Identities X] (x y z : X) : (T (s (x*(K y z)) (s x (T z y))) (x*(K y z))) = (L z (s x (T z y)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e9364 x y z))) (e8724 z (s x (T z y))))
theorem e9366 [Identities X] (x y z : X) : (T (s (x*(K y z)) (s x (T z y))) (x*(K y z))) = (L z (b z x) z) :=
  (Eq.trans (e9365 x y z) (e9362 z x y))
theorem e9367 [Identities X] (x y z u : X) : (T (T (s (x*(K y z)) (s x (T z y))) (x*(K y z))) u) = (L (T z u) (b z (x*(K y z))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T (s (x*(K y z)) j) (x*(K y z))) u)) (e5191 x y z))) (e5571 (x*(K y z)) z u))
theorem e9368 [Identities X] (x y z u : X) : (L (T x y) (b x (z*(K u x))) x) = (T (L x (b x z) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e9366 z u x))) (e9367 z u x y)))
theorem e9369 [Identities X] (x y z u : X) : (L (T x y) (b x ((K z x)*u)) x) = (T (L x (b x u) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x y) (b x j) x)) (e2884 u z x))) (e9368 x y u (s u (s u z))))
theorem e9370 [Identities X] (x y z u : X) : (L (T x y) (b x ((K z x)*u)) x) = (L (T x y) (b x u) x) :=
  (Eq.symm (Eq.trans (e41 x y (b x u) x) (Eq.symm (e9369 x y z u))))
theorem e9371 [Identities X] (x y z u : X) : (L (T x y) (b (T x z) u) x) = (L (T x y) (b x u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x y) j x)) (e4992 x z u))) (e9370 x y z u))
theorem e9372 [Identities X] (x y z u : X) : (L (T x y) (T (s z (T x u)) x) x) = (L (T x y) (b x z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x y) j x)) (Eq.symm (e9348 z x u)))) (e9371 x y (T u z) z))
theorem e9373 [Identities X] (x y z : X) : (L (T x y) (T z x) x) = (L (T x y) z x) :=
  (Eq.trans (Eq.symm (e6322 x y (T z x) z)) (e7236 (T x y) z x))
theorem e9374 [Identities X] (x y z u : X) : (L (T x y) (s z (T x u)) x) = (L (T x y) (b x z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9372 x y z u)) (e9373 x y (s z (T x u)))))
theorem e9375 [Identities X] (x y z u w : X) : (T x (R ((b (b x (1:X)) (1:X))*(s y (T x z))) u w)) = (L (T x (R (b x y) u w)) (b x y) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9344 x y z u w))) (e9374 x (R (b x y) u w) y z))
theorem e9376 [Identities X] (x y z u w : X) : (T x (R ((b (b x (1:X)) (1:X))*(s y (T x z))) u w)) = (T x (R (x*(b x y)) u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9375 x y z u w))) (e9337 x (b x y) u w))
theorem e9377 [Identities X] (x y z u w : X) : (T x (R ((b (b x (1:X)) (1:X))*(s y (T x z))) u w)) = (T x (R y u w)) :=
  (Eq.trans (e9376 x y z u w) (congrArg (fun j : X => (T x (R j u w))) (e3 x y)))
theorem e9378 [Identities X] (x y z u w : X) : (T x (R (x*(s y (T (s (1:X) (s (1:X) x)) z))) u w)) = (T x (R y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j u w))) (e5218 x y z))) (e9377 x y z u w))
theorem e9379 [Identities X] (x : X) : (K (1:X) x) = (1:X) :=
  (e0 (1:X) x (e526 x))
theorem e9380 [Identities X] (x y z u : X) : ((K x (b x (1:X)))*(b (a y z u) (1:X))) = (s (K x (b x (1:X))) (a y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*j)) (e5939 y z u))) (e5311 x (a y z u)))
theorem e9381 [Identities X] (x y : X) : ((K x (b x (1:X)))*(b y (1:X))) = (b y (K x (b x (1:X)))) :=
  (Eq.trans (e944 x (b y (1:X))) (e6725 y x))
theorem e9382 [Identities X] (x y z u : X) : (s (K x (b x (1:X))) (a y z u)) = (b (a y z u) (K x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (e9380 x y z u)) (e9381 x (a y z u)))
theorem e9383 [Identities X] (x y z : X) : (b x (y*(K z (b z (1:X))))) = ((b x y)*(K z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(K z (b z (1:X)))))) (e2018 x (b x y) z))) (e3411 x y (K z (b z (1:X)))))
theorem e9384 [Identities X] (x y z u w : X) : (b x (L (y*(K z (b z (1:X)))) u w)) = ((b x (L y u w))*(K z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e2218 y z u w)))) (e9383 x (L y u w) z))
theorem e9385 [Identities X] (x y z u : X) : (b (x*((K y (b y (1:X)))*z)) u) = ((b (x*z) u)*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e3408 y x z))) (e3523 y (x*z) u))
theorem e9386 [Identities X] (x y z u : X) : (b x (y*((K z (b z (1:X)))*u))) = ((b x (y*u))*(K z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3408 z y u))) (e4724 x z (y*u)))
theorem e9387 [Identities X] (x y z u : X) : ((b (x*(y*((K z (b z (1:X)))*u))) ((x*y)*u))*(K z (b z (1:X)))) = (a x y ((K z (b z (1:X)))*u)) :=
  (Eq.symm (Eq.trans (e267 x y ((K z (b z (1:X)))*u)) (e9386 (x*(y*((K z (b z (1:X)))*u))) (x*y) z u)))
theorem e9388 [Identities X] (x y z u : X) : ((b (x*((K y (b y (1:X)))*(z*u))) ((x*z)*u))*(K y (b y (1:X)))) = (a x z ((K y (b y (1:X)))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*j) ((x*z)*u))*(K y (b y (1:X))))) (Eq.symm (e3408 y z u)))) (e9387 x z y u))
theorem e9389 [Identities X] (x y z u : X) : (((b (x*(y*z)) ((x*y)*z))*(K (b u (1:X)) u))*(K u (b u (1:X)))) = (a x y ((K u (b u (1:X)))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (b u (1:X))))) (e9385 x u (y*z) ((x*y)*z)))) (e9388 x u y z))
theorem e9390 [Identities X] (x y z u : X) : (((a x y z)*(K (b u (1:X)) u))*(K u (b u (1:X)))) = (a x y ((K u (b u (1:X)))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(K (b u (1:X)) u))*(K u (b u (1:X))))) (Eq.symm (e267 x y z)))) (e9389 x y z u))
theorem e9391 [Identities X] (x y z u : X) : (a x y ((K z (b z (1:X)))*u)) = (a x y u) :=
  (Eq.trans (Eq.symm (e9390 x y u z)) (e865 (a x y u) z))
theorem e9392 [Identities X] (x y z u : X) : ((b (x*(y*((K z (b z (1:X)))*u))) ((x*y)*u))*(K z (b z (1:X)))) = (a x y u) :=
  (Eq.trans (e9387 x y z u) (e9391 x y z u))
theorem e9393 [Identities X] (x y z u : X) : ((b (x*(y*(z*(K u (b u (1:X)))))) ((x*y)*z))*(K u (b u (1:X)))) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*(y*j)) ((x*y)*z))*(K u (b u (1:X))))) (e944 u z))) (e9392 x y u z))
theorem e9394 [Identities X] (x y z : X) : ((K x (K y z))*(K (y*z) y)) = (K (y*z) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (y*z) y))) (e4555 x y z))) (e4001 x y (y*z)))
theorem e9395 [Identities X] (x y z : X) : (b (x*(b y (T (y*z) y))) (x*z)) = (L (K y (y*z)) z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*z))) (Eq.symm (e3109 y z)))) (e2479 x z (y*z) y))
theorem e9396 [Identities X] (x y z : X) : (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) = (K (y*z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (Eq.symm (e9395 x y z)))) (e3125 y z x))
theorem e9397 [Identities X] (x y z u : X) : (T (K (x*y) (T x z)) z) = (s (1:X) (b (u*(b x (T (x*y) x))) (u*y))) :=
  (Eq.trans (e2594 (x*y) x z) (Eq.symm (e9396 u x y)))
theorem e9398 [Identities X] (x y z u : X) : (T ((K x (K y z))*(K (y*z) y)) x) = (s (1:X) (b (u*(b y (T (y*z) y))) (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e9394 x y z)))) (e9397 y z x u))
theorem e9399 [Identities X] (x y z u : X) : (T ((K x y)*(K z u)) x) = ((K x y)*(K z (T u x))) :=
  (Eq.trans (e2887 x y (K z u)) (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e2558 z u x))))
theorem e9400 [Identities X] (x y z u : X) : (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) = ((K u (K y z))*(K (y*z) (T y u))) :=
  (Eq.trans (Eq.symm (e9398 u y z x)) (e9399 u (K y z) (y*z) y))
theorem e9401 [Identities X] (x y z : X) : (K x (T y (z*y))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2558 x y (z*y)))) (e8196 x y z))
theorem e9402 [Identities X] (x y z : X) : (K x (T (x*y) (z*y))) = (K x (T (x*y) z)) :=
  (Eq.trans (Eq.symm (e6503 x (x*y) z y)) (e9401 x (x*y) z))
theorem e9403 [Identities X] (x y z : X) : (K x (T (x*y) (z*y))) = (K x (T (y*x) z)) :=
  (Eq.symm (Eq.trans (e9088 x y z) (Eq.symm (e9402 x y z))))
theorem e9404 [Identities X] (x y z u : X) : (T (K x y) (z*(K u x))) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e2934 x u z))) (e3613 x y (T u z) (z*(K u x)))))
theorem e9405 [Identities X] (x y z u w v5 : X) : (T (K x y) (z*(L (K u x) w v5))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) (z*j))) (e3062 u w v5 x))) (e9404 x y z (s (1:X) (L (s (1:X) u) w v5))))
theorem e9406 [Identities X] (x y z u w : X) : (T (K x y) (z*(u*(K w x)))) = (T (K x y) (z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e37 z u (K w x)))) (e9405 x y (z*u) w u z))
theorem e9407 [Identities X] (x y z u w : X) : (s (x*(L (K y z) u w)) x) = (L (T (K y z) x) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e2591 y z x))) (e3131 (K y z) x u w)))
theorem e9408 [Identities X] (x y z u : X) : (L (T (K x y) (z*(u*(K y x)))) u z) = (s (z*u) (z*(u*(K y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (z*(u*(K y x))))) (e8544 z u y x))) (e9407 (z*(u*(K y x))) x y u z)))
theorem e9409 [Identities X] (x y z u : X) : (s (x*y) (x*(y*(K z u)))) = (L (T (K u z) (x*y)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e9406 u z x y z))) (e9408 u z x y)))
theorem e9410 [Identities X] (x y z u : X) : (s (x*y) (x*(y*(K z u)))) = (L (K u (T z (x*y))) y x) :=
  (Eq.trans (e9409 x y z u) (congrArg (fun j : X => (L j y x)) (Eq.symm (e2558 u z (x*y)))))
theorem e9411 [Identities X] (x y z : X) : (L (K x (T (x*y) (z*y))) y z) = (s (z*y) (z*(b x (T (x*y) x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (z*y) (z*j))) (Eq.symm (e3109 x y)))) (e9410 z y (x*y) x)))
theorem e9412 [Identities X] (x y z : X) : (s (x*y) (x*(b z (T (z*y) z)))) = (L (K z (T (y*z) x)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e9403 z y x))) (e9411 z y x)))
theorem e9413 [Identities X] (x y z u : X) : (K (x*(b y (T z u))) u) = (K (x*(b y z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) u)) (e7112 y z u))) (e3373 x (b y (T z u)) u (b (b y (1:X)) (b y z)))))
theorem e9414 [Identities X] (x y z : X) : (K (x*y) (L x y z)) = (K (x*y) x) :=
  (Eq.trans (Eq.symm (e2771 (x*y) x y z)) (e2440 (x*y) x z))
theorem e9415 [Identities X] (x y : X) : (s (K x (b x y)) (s y x)) = (s (1:X) (b x y)) :=
  (e132 (b x y) (K x (b x y)) (s (1:X) (b x y)) (s y x) (e2803 (s (1:X) (b x y)) x y))
theorem e9416 [Identities X] (x y z : X) : (s (K (x*(b y (T (y*z) y))) (L (K y (y*z)) z x)) (s (x*z) (x*(b y (T (y*z) y))))) = (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K (x*(b y (T (y*z) y))) j) (s (x*z) (x*(b y (T (y*z) y)))))) (e9395 x y z))) (e9415 (x*(b y (T (y*z) y))) (x*z)))
theorem e9417 [Identities X] (x y z : X) : (s (K (x*(b y (T (y*z) y))) (K (y*z) (L y z x))) (s (x*z) (x*(b y (T (y*z) y))))) = (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (x*z) (x*(b y (T (y*z) y)))))) (e4875 (x*(b y (T (y*z) y))) y (y*z) z x))) (e9416 x y z))
theorem e9418 [Identities X] (x y z : X) : (s (K (x*(b y (T (y*z) y))) (K (y*z) y)) (s (x*z) (x*(b y (T (y*z) y))))) = (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K (x*(b y (T (y*z) y))) j) (s (x*z) (x*(b y (T (y*z) y)))))) (e9414 y z x))) (e9417 x y z))
theorem e9419 [Identities X] (x y z : X) : (s (K (x*y) (K (z*(b x (T (x*y) x))) x)) (s (z*y) (z*(b x (T (x*y) x))))) = (s (1:X) (b (z*(b x (T (x*y) x))) (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (z*y) (z*(b x (T (x*y) x)))))) (e2620 (z*(b x (T (x*y) x))) (x*y) x))) (e9418 z x y))
theorem e9420 [Identities X] (x y z : X) : (s (K (x*y) (K (z*(b x (x*y))) x)) (s (z*y) (z*(b x (T (x*y) x))))) = (s (1:X) (b (z*(b x (T (x*y) x))) (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K (x*y) j) (s (z*y) (z*(b x (T (x*y) x)))))) (e9413 z x (x*y) x))) (e9419 x y z))
theorem e9421 [Identities X] (x y z : X) : (s (K (x*y) (K (z*y) x)) (s (z*y) (z*(b x (T (x*y) x))))) = (s (1:X) (b (z*(b x (T (x*y) x))) (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K (x*y) (K (z*j) x)) (s (z*y) (z*(b x (T (x*y) x)))))) (e9 x y))) (e9420 x y z))
theorem e9422 [Identities X] (x y z : X) : (s (K x (K (x*y) (z*y))) (s (z*y) (z*(b x (T (x*y) x))))) = (s (1:X) (b (z*(b x (T (x*y) x))) (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (z*y) (z*(b x (T (x*y) x)))))) (e2590 (x*y) (z*y) x))) (e9421 x y z))
theorem e9423 [Identities X] (x y z : X) : (s (K x (K y (z*y))) (s (z*y) (z*(b x (T (x*y) x))))) = (s (1:X) (b (z*(b x (T (x*y) x))) (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (z*y) (z*(b x (T (x*y) x)))))) (e4559 x y (z*y)))) (e9422 x y z))
theorem e9424 [Identities X] (x y z : X) : (s (K x (K y z)) (s (y*z) (y*(b x (T (x*z) x))))) = (s (1:X) (b (y*(b x (T (x*z) x))) (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (y*z) (y*(b x (T (x*z) x)))))) (e3334 x z y))) (e9423 x z y))
theorem e9425 [Identities X] (x y z : X) : (s (K x (K y z)) (s (x*z) (x*(b y (T (y*z) y))))) = (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (x*z) (x*(b y (T (y*z) y)))))) (e2620 y x z))) (e9424 y x z))
theorem e9426 [Identities X] (x y z : X) : (s (K x (K y z)) (L (K y (T (z*y) x)) z x)) = (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K x (K y z)) j)) (e9412 x z y))) (e9425 x y z))
theorem e9427 [Identities X] (x y z : X) : ((K x (K y z))*(L (K (T (z*y) x) y) z x)) = (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9426 x y z)) (e4612 (K x (K y z)) y (T (z*y) x) z x)))
theorem e9428 [Identities X] (x y z : X) : ((K x (K y z))*(L (K (z*y) (T y x)) z x)) = (s (1:X) (b (x*(b y (T (y*z) y))) (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*(L j z x))) (e2562 (z*y) x y))) (e9427 x y z))
theorem e9429 [Identities X] (x y z : X) : (L (K (x*y) (T y z)) x z) = (K (y*x) (T y z)) :=
  (e2 (K z (K y x)) (K (y*x) (T y z)) (s (1:X) (b (z*(b y (T (y*x) y))) (z*x))) (L (K (x*y) (T y z)) x z) (Eq.symm (e9400 z y x z)) (e9428 z y x))
theorem e9430 [Identities X] (x y z u w : X) : (K x (L y z (L y u w))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2480 x y (z*y) u w)) (e2490 x y z (L y u w))))
theorem e9431 [Identities X] (x y z u w : X) : (((K x y)*(L x z u))*w) = ((L x z u)*((K x y)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e5406 x z u y))) (e5409 x z u y w))
theorem e9432 [Identities X] (x y z u : X) : (K x (T (y*(K z y)) u)) = (K (T x z) (T y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x z) j)) (e2979 y z u))) (e2600 x z (T (y*(K z y)) u))))
theorem e9433 [Identities X] (x y z u w : X) : (K (T x y) (T z ((L z u w)*y))) = (K x (L z y (L z u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2978 z y u w))) (e9432 x z y ((L z u w)*y))))
theorem e9434 [Identities X] (x y z u : X) : (b (R (K x y) z u) (z*u)) = (((K y x)*z)*u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5063 x y z u (z*u)))) (e72 (K y x) z u))
theorem e9435 [Identities X] (x y z u w v5 : X) : (T (K x y) ((R (K z x) u w)*v5)) = (T (K x y) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) (j*v5))) (e3974 z u w x))) (e3944 x y (b (R (s (1:X) z) u w) (1:X)) v5))
theorem e9436 [Identities X] (x y z u w : X) : (b (R (K x y) z u) (R (T (K x y) w) z u)) = (K w (R (K x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (K x y) z u) (R j z u))) (e2591 x y w))) (e5529 (K x y) z u w))
theorem e9437 [Identities X] (x y z u w : X) : ((R (K x y) z u)*(R (T (K y x) w) z u)) = (K w (R (K y x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9436 y x z u w)) (e5063 y x z u (R (T (K y x) w) z u))))
theorem e9438 [Identities X] (x y z u w : X) : (b (R (K x y) z u) (K w (R (K y x) z u))) = (R (T (K y x) w) z u) :=
  (e117 (R (K x y) z u) (R (T (K y x) w) z u) (K w (R (K y x) z u)) (e9437 x y z u w))
theorem e9439 [Identities X] (x y : X) : (b x (K (b (b x (1:X)) y) (b x (1:X)))) = (s y (s y (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2236 y (b x (1:X))))) (e1315 x (b (b x (1:X)) y))))
theorem e9440 [Identities X] (x y : X) : (b x (K (x*y) (b x (1:X)))) = (s y (s y (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3294 x y))) (e9439 x y))
theorem e9441 [Identities X] (x y : X) : (b (b x (K (x*y) (b x (1:X)))) y) = (s y (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e9440 x y)))) (e97 y (s y (b x (1:X)))))
theorem e9442 [Identities X] (x y z u w : X) : (b (b (R (K x y) z u) (K ((R (K x y) z u)*w) (R (K y x) z u))) w) = (s w (b (R (K x y) z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (R (K x y) z u) (K ((R (K x y) z u)*w) j)) w)) (e5064 x y z u))) (e9441 (R (K x y) z u) w))
theorem e9443 [Identities X] (x y z u w : X) : (b (R (T (K x y) ((R (K y x) z u)*w)) z u) w) = (s w (b (R (K y x) z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e9438 y x z u ((R (K y x) z u)*w)))) (e9442 y x z u w))
theorem e9444 [Identities X] (x y z u w : X) : (b (R (T (K x y) ((R (K y x) z u)*w)) z u) w) = (s w (R (K x y) z u)) :=
  (Eq.trans (e9443 x y z u w) (congrArg (fun j : X => (s w j)) (e5064 y x z u)))
theorem e9445 [Identities X] (x y z u w : X) : (b (R (T (K x y) z) u w) z) = (s z (R (K x y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j u w) z)) (e9435 x y y u w z))) (e9444 x y u w z))
theorem e9446 [Identities X] (x y z u w : X) : (s x (s x (R (K y z) u w))) = (R (T (K y z) x) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e9445 y z x u w))) (e165 x (R (T (K y z) x) u w)))
theorem e9447 [Identities X] (x y z : X) : ((T x (b x y))*(b x y)) = (x*z) → (s y x) = z :=
  fun h1 => (e24 x (s y x) z (Eq.trans (Eq.symm (e2133 x y)) h1))
theorem e9448 [Identities X] (x y z u w : X) : ((R (T (K x y) z) u w)*z) = (z*(R (K x y) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*(R j u w))) (e2593 x y z))) (e56 z (T (K x y) z) u w)))
theorem e9449 [Identities X] (x y z u w : X) : ((T (R (K x y) z u) w)*w) = (w*(R (K x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e55 (K x y) w z u))) (e9448 x y w z u))
theorem e9450 [Identities X] (x y z u w : X) : ((T (R (K x y) z u) w)*w) = ((R (K x y) z u)*(T w (R (K x y) z u))) :=
  (Eq.symm (Eq.trans (e23 (R (K x y) z u) w) (Eq.symm (e9449 x y z u w))))
theorem e9451 [Identities X] (x y z u w : X) : (T (b (R (K x y) z u) w) (R (K x y) z u)) = (s w (R (K x y) z u)) :=
  (Eq.symm (e9447 (R (K x y) z u) w (T (b (R (K x y) z u) w) (R (K x y) z u)) (e9450 x y z u (b (R (K x y) z u) w))))
theorem e9452 (x y : X) : (T (b x y) (T x (b x y))) = (b (b (b x y) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) j)) (Eq.symm (e145 x y)))) (e145 (b x y) y))
theorem e9453 [Identities X] (x y : X) : (T (b x y) x) = (b (b (b x y) y) y) :=
  (Eq.trans (Eq.symm (e1744 (b x y) x)) (e9452 x y))
theorem e9454 [Identities X] (x y : X) : (s x (T (b y x) y)) = (b (b y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e9453 y x)))) (e165 x (b (b y x) x)))
theorem e9455 [Identities X] (x y z u w : X) : (s x (s x (R (K y z) u w))) = (b (b (R (K y z) u w) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e9451 y z u w x))) (e9454 x (R (K y z) u w)))
theorem e9456 [Identities X] (x y z u w : X) : (b (b (R (K x y) z u) w) w) = (R (T (K x y) w) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (e9446 w x y z u)) (e9455 w x y z u)))
theorem e9457 [Identities X] (x y z u : X) : (b (((K x y)*z)*u) (z*u)) = (R (T (K y x) (z*u)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (z*u))) (e9434 y x z u))) (e9456 y x z u (z*u)))
theorem e9458 [Identities X] (x y z u : X) : (b (((K x y)*z)*u) (z*u)) = (R (K y (T x (z*u))) z u) :=
  (Eq.trans (e9457 x y z u) (congrArg (fun j : X => (R j z u)) (Eq.symm (e2558 y x (z*u)))))
theorem e9459 [Identities X] (x y z u w : X) : (b (((K x (T y z))*(L x u w))*z) ((L x u w)*z)) = (R (K y (L x z (L x u w))) (L x u w) z) :=
  (Eq.trans (e9458 x (T y z) (L x u w) z) (congrArg (fun j : X => (R j (L x u w) z)) (e9433 y z x u w)))
theorem e9460 [Identities X] (x y z u w : X) : (b ((L x y z)*((K x (T u w))*w)) ((L x y z)*w)) = (R (K u (L x w (L x y z))) (L x y z) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((L x y z)*w))) (e9431 x (T u w) y z w))) (e9459 x u w y z))
theorem e9461 [Identities X] (x y z u w : X) : (b ((L x y z)*(u*(K x w))) ((L x y z)*u)) = (R (K w (L x u (L x y z))) (L x y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((L x y z)*j) ((L x y z)*u))) (e2595 x w u))) (e9460 x y z w u))
theorem e9462 [Identities X] (x y z u w : X) : (R (K x (L y z (L y u w))) (L y u w) z) = (K x y) :=
  (Eq.trans (Eq.symm (e9461 y u w z x)) (e2476 y u w z x))
theorem e9463 [Identities X] (x y z u w : X) : (R (K x y) (L y z u) w) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (L y z u) w)) (e9430 x y w z u))) (e9462 x y w z u))
theorem e9464 [Identities X] (x y z u : X) : (R (K (s x (s y z)) u) x z) = (K (s (x*z) y) u) :=
  (Eq.trans (e4417 x (s y z) u z) (congrArg (fun j : X => (K (s (x*z) j) u)) (e17 y z)))
theorem e9465 [Identities X] (x y z u w : X) : (K (s ((L x y z)*u) w) x) = (K (s (L x y z) (s w u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9463 (s (L x y z) (s w u)) x y z u)) (e9464 (L x y z) w u x)))
theorem e9466 [Identities X] (x y z u : X) : ((L x y z)*(K u x)) = ((K u x)*(L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K u x)*(L j y z))) (e1070 x u))) (e77 (K u x) x y z)))
theorem e9467 [Identities X] (x y z u : X) : (K (s (L x y z) u) x) = (K (b u (L x y z)) x) :=
  (e16 (K (b u (L x y z)) x) (L x y z) ((L x y z)*(K (b u (L x y z)) x)) (K (s (L x y z) u) x) (Eq.symm (e9466 x y z (b u (L x y z)))) (e2518 (L x y z) u x))
theorem e9468 [Identities X] (x y z u w : X) : (K (s ((L x y z)*u) w) x) = (K (b (s w u) (L x y z)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9465 x y z u w))) (e9467 x y z (s w u)))
theorem e9469 [Identities X] (x y z : X) : (L (b (b (b (b x y) z) z) z) (b x y) x) = (T (b y (x*z)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x y) x)) (e9453 (b x y) z))) (e252 x y z (b x y)))
theorem e9470 [Identities X] (x y z u w : X) : (K (L x y (L z u w)) z) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2480 x z (y*x) u w)) (e2510 x z y (L z u w))))
theorem e9471 [Identities X] (x y z u w : X) : (K (T (b x ((L y z u)*w)) (b (L y z u) x)) y) = (K (b (b (b (b (L y z u) x) w) w) w) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e9469 (L y z u) x w))) (e9470 (b (b (b (b (L y z u) x) w) w) w) (b (L y z u) x) y z u))
theorem e9472 [Identities X] (x y z u w : X) : (K (b (b (b (b (L x y z) u) w) w) w) x) = (K (b u ((L x y z)*w)) (T x (b (L x y z) u))) :=
  (Eq.trans (Eq.symm (e9471 u x y z w)) (e2562 (b u ((L x y z)*w)) (b (L x y z) u) x))
theorem e9473 [Identities X] (x y z u w : X) : (K x (T y (b (L y z u) w))) = (K x (T y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e3 (L y z u) w))) (e3891 x y z u (b (L y z u) w))))
theorem e9474 [Identities X] (x y z u w : X) : (K (b (b (b (b (L x y z) u) w) w) w) x) = (K (b u ((L x y z)*w)) (T x u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9472 x y z u w))) (e9473 (b u ((L x y z)*w)) x y z u))
theorem e9475 [Identities X] (x y z u w : X) : (K (b (b (b (b (L x y z) u) w) w) w) x) = (K (s ((L x y z)*w) u) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9474 x y z u w))) (e4094 u ((L x y z)*w) x))
theorem e9476 [Identities X] (x y z u w : X) : (K (b (b (b (b (L x y z) u) w) w) w) x) = (K (b (s u w) (L x y z)) x) :=
  (Eq.trans (e9475 x y z u w) (e9468 x y z w u))
theorem e9477 [Identities X] (x y z : X) : (T (K (b x y) z) y) = (K (s y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2519 y x z))) (e2593 (s y x) z y))
theorem e9478 [Identities X] (x y z : X) : (K (b (b (b x y) y) y) z) = (K (s y x) z) :=
  (Eq.trans (e2520 (b x y) y z) (e9477 x y z))
theorem e9479 [Identities X] (x y z u w : X) : (K (s x (b (L y z u) w)) y) = (K (b (s w x) (L y z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9476 y z u w x)) (e9478 (b (L y z u) w) x y)))
theorem e9480 [Identities X] (x y z u w : X) : (K (s x (b (L y z u) w)) y) = (K (b (s w x) y) y) :=
  (Eq.trans (e9479 x y z u w) (e3716 (s w x) y z u))
theorem e9481 [Identities X] (x y z : X) : (K (s x (b y z)) y) = (K (b (s z x) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x (b j z)) y)) (e2343 y (1:X)))) (e9480 x y (1:X) (1:X) z))
theorem e9482 [Identities X] (x y : X) : (s (L x (b y (1:X)) y) (s (L x (b y (1:X)) y) y)) = (y*(K ((b y (1:X))*x) y)) :=
  (Eq.trans (e2236 (L x (b y (1:X)) y) y) (congrArg (fun j : X => (y*(K j y))) (e247 y x)))
theorem e9483 [Identities X] (x y : X) : (s (L x (b y (1:X)) y) (s (L x (b y (1:X)) y) y)) = (y*(K (b y x) y)) :=
  (Eq.trans (e9482 x y) (congrArg (fun j : X => (y*j)) (e3284 y x)))
theorem e9484 [Identities X] (x y z : X) : (K (s x (b y z)) (s z (s z y))) = (K (b (b y z) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b y z) x) j)) (e2245 z y))) (e4094 (b y z) x (s z (s z y)))))
theorem e9485 [Identities X] (x y z : X) : (K (s x ((b y (1:X))*z)) (s (L z (b y (1:X)) y) (s (L z (b y (1:X)) y) y))) = (K (b (b y (L z (b y (1:X)) y)) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x j) (s (L z (b y (1:X)) y) (s (L z (b y (1:X)) y) y)))) (e247 y z))) (e9484 x y (L z (b y (1:X)) y)))
theorem e9486 [Identities X] (x y z : X) : (K (s x ((b y (1:X))*z)) (y*(K (b y z) y))) = (K (b (b y (L z (b y (1:X)) y)) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x ((b y (1:X))*z)) j)) (e9483 z y))) (e9485 x y z))
theorem e9487 [Identities X] (x y z : X) : (K (T (s x ((b y (1:X))*z)) (b y z)) y) = (K (b (b y (L z (b y (1:X)) y)) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9486 x y z)) (e8420 (s x ((b y (1:X))*z)) y (b y z))))
theorem e9488 [Identities X] (x y z : X) : (K (T (s x ((b y (1:X))*z)) (b y z)) y) = (K (b ((b y (1:X))*z) x) y) :=
  (Eq.trans (e9487 x y z) (congrArg (fun j : X => (K (b j x) y)) (e247 y z)))
theorem e9489 [Identities X] (x y z : X) : (K (T (s x ((b y (1:X))*z)) z) y) = (K (b ((b y (1:X))*z) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9488 x y z)) (e7798 (s x ((b y (1:X))*z)) y z)))
theorem e9490 [Identities X] (x y z : X) : (K (b ((b (T x y) (1:X))*y) z) (T x y)) = (K (s z ((b (T x y) (1:X))*y)) x) :=
  (Eq.trans (Eq.symm (e9489 z (T x y) y)) (e2600 (s z ((b (T x y) (1:X))*y)) y x))
theorem e9491 [Identities X] (x y : X) : ((b x (1:X))*(K y x)) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e2347 y x)))) (e1230 x y))
theorem e9492 [Identities X] (x y z u : X) : (K (s x ((b (T y z) (1:X))*u)) y) = (K (s x ((b y (1:X))*u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x (j*u)) y)) (e9491 y z))) (e4955 x (b y (1:X)) z y u))
theorem e9493 [Identities X] (x y z : X) : (K (b ((b (T x y) (1:X))*y) z) (T x y)) = (K (s z ((b x (1:X))*y)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9490 x y z))) (e9492 z x y y))
theorem e9494 [Identities X] (x y z : X) : (b (x*(b y (1:X))) ((x*(K z y))*(b y (1:X)))) = (K z y) :=
  (e117 (x*(b y (1:X))) (K z y) ((x*(K z y))*(b y (1:X))) (Eq.symm (e4643 x z y)))
theorem e9495 [Identities X] (x y z : X) : (b (x*(b y (1:X))) (x*(b (T y z) (1:X)))) = (K z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b y (1:X))) j)) (e4640 x z y))) (e9494 x y z))
theorem e9496 [Identities X] (x y z : X) : (b (x*(b y (1:X))) (x*(b (T y z) (1:X)))) = (L (K z y) (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (e30 (K z y) (b y (1:X)) x) (congrArg (fun j : X => (b (x*(b y (1:X))) (x*j))) (e9491 y z))))
theorem e9497 [Identities X] (x y z : X) : (L (K x y) (b y (1:X)) z) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9495 z y x)) (e9496 z y x)))
theorem e9498 [Identities X] (x y z u : X) : (L (K (b (b x y) (b z (1:X))) z) (b z (1:X)) u) = (K (b y (b z x)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e9497 (b (b x y) (b z (1:X))) z u))) (e4181 x y z))
theorem e9499 [Identities X] (x y z : X) : (K (b x (y*(b z (1:X)))) z) = (K (b x (b z y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e9498 y x z y)) (e3136 y x (b z (1:X)) z)))
theorem e9500 [Identities X] (x y z : X) : (b ((b x (1:X))*(y*(K x z))) ((b x (1:X))*y)) = (K z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b x (1:X))*y))) (e2857 x y z))) (e2475 ((b x (1:X))*y) x z))
theorem e9501 [Identities X] (x y z : X) : (L (K x y) z (b y (1:X))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9500 y z x)) (e2479 (b y (1:X)) z y x)))
theorem e9502 [Identities X] (x y z u : X) : (L (K (b x (T y z)) u) (T y z) z) = (K (b (z*x) (y*z)) u) :=
  (Eq.trans (e2507 x (T y z) u z) (congrArg (fun j : X => (K (b (z*x) j) u)) (e23 z y)))
theorem e9503 [Identities X] (x y z : X) : (K (b ((b x (1:X))*y) (z*(b x (1:X)))) x) = (K (b y (T z (b x (1:X)))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9501 (b y (T z (b x (1:X)))) x (T z (b x (1:X))))) (e9502 y z (b x (1:X)) x)))
theorem e9504 [Identities X] (x y z : X) : (K (b ((b x (1:X))*y) (b x z)) x) = (K (b y (T z (b x (1:X)))) x) :=
  (Eq.trans (Eq.symm (e9499 ((b x (1:X))*y) z x)) (e9503 x y z))
theorem e9505 [Identities X] (x y z : X) : ((K (b (s (b x (1:X)) (b x y)) (1:X)) z)*(b x y)) = (b x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2830 (b x (1:X)) (b x y) z))) (e466 x y z))
theorem e9506 [Identities X] (x y z : X) : (T x ((K (s (1:X) x) y)*z)) = (T x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*z))) (Eq.symm (e1140 x y)))) (e7061 x y z))
theorem e9507 [Identities X] (x y z : X) : (T x ((K y (s (1:X) x))*z)) = (T x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2615 (s (1:X) x) y z))) (e9506 x y ((K y (s (1:X) x))*z))))
theorem e9508 [Identities X] (x y z : X) : (K ((K x (s (1:X) y))*z) y) = (s y (T y z)) :=
  (Eq.trans (e3296 ((K x (s (1:X) y))*z) y) (congrArg (fun j : X => (s y j)) (e9507 y x z)))
theorem e9509 [Identities X] (x y z : X) : (K ((K x (s (1:X) y))*z) y) = (K z y) :=
  (Eq.symm (Eq.trans (e3296 z y) (Eq.symm (e9508 x y z))))
theorem e9510 [Identities X] (x y z : X) : (K ((K x (b y (1:X)))*z) y) = (K z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*z) y)) (e3178 x y))) (e9509 x y z))
theorem e9511 [Identities X] (x y z : X) : (K (b x (T y (b z (1:X)))) z) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e9505 x y (b z (1:X))))) (e9510 (b (s (b x (1:X)) (b x y)) (1:X)) z (b x y)))
theorem e9512 [Identities X] (x y z : X) : (K (b ((b x (1:X))*y) (b x z)) x) = (K (b y z) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9504 x y z))) (e9511 y z x))
theorem e9513 [Identities X] (x y z : X) : (K (b ((b x (1:X))*y) z) x) = (K (b y (z*x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9512 x y (z*x))) (e3725 ((b x (1:X))*y) x z)))
theorem e9514 [Identities X] (x y z : X) : (K (b x (y*(T z x))) (T z x)) = (K (s y ((b z (1:X))*x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e9493 z x y)) (e9513 (T z x) x y)))
theorem e9515 [Identities X] (x y z : X) : (K (s (x*(T y z)) z) y) = (K (s x ((b y (1:X))*z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9514 z x y)) (e4094 z (x*(T y z)) y)))
theorem e9516 [Identities X] (x y z u : X) : (K (b x (y*z)) (T z u)) = (K (b x (z*y)) (T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) (T z u))) (e2881 z y))) (e4514 x z y (y*z) u)))
theorem e9517 [Identities X] (x y z u w : X) : (K (b x (y*(z*(K y u)))) (T y w)) = (K (b x (z*(T y u))) (T y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) (T y w))) (e2445 z y u))) (e9516 x (z*(K y u)) y w)))
theorem e9518 [Identities X] (x y z u w : X) : (K (b x ((y*z)*(K y u))) (T y w)) = (K (b x (z*(T y u))) (T y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) (T y w))) (Eq.symm (e2463 y z u)))) (e9517 x y z u w))
theorem e9519 [Identities X] (x y z u w : X) : (K (b x (y*(K z u))) (T z w)) = (K (b x y) (T z w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (y*j)) (T z w))) (e2600 z w u))) (e3734 x y (T z w) (T u w)))
theorem e9520 [Identities X] (x y z u w : X) : (K (b x (y*(T z u))) (T z w)) = (K (b x (z*y)) (T z w)) :=
  (Eq.trans (Eq.symm (e9518 x z y u w)) (e9519 x (z*y) z u w))
theorem e9521 [Identities X] (x y z : X) : (T x (s y (T x z))) = (T x (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4521 y x z))) (e2651 x (s y (T x z)) z)))
theorem e9522 [Identities X] (x y z u : X) : (K x (T y (s z (T y u)))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e9521 y z u)))) (e3190 x y z))
theorem e9523 [Identities X] (x y z u : X) : (T (K x y) (z*(T y u))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e15 z (T y u)))) (e9522 x y (z*(T y u)) u)))
theorem e9524 [Identities X] (x y z u : X) : (K (b x (y*(T z u))) (T z y)) = (K (s (y*(T z u)) x) z) :=
  (Eq.trans (Eq.symm (e9523 (b x (y*(T z u))) z y u)) (e9477 x (y*(T z u)) z))
theorem e9525 [Identities X] (x y z u : X) : (K (b x (y*z)) (T y z)) = (K (s (z*(T y u)) x) y) :=
  (Eq.trans (Eq.symm (e9520 x z y u z)) (e9524 x z y u))
theorem e9526 [Identities X] (x y z u : X) : (L (K x (T y z)) u y) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x (T y z)) u j)) (e2343 y (1:X)))) (e3883 x y z u (1:X) (1:X)))
theorem e9527 [Identities X] (x y z u : X) : (K (b (b x y) z) (T x u)) = (K (b y (x*z)) (T x u)) :=
  (Eq.trans (Eq.symm (e9526 (b (b x y) z) x u z)) (e3136 x y z (T x u)))
theorem e9528 [Identities X] (x y z : X) : (K (b x (y*z)) (T y z)) = (K (s z (b y x)) y) :=
  (Eq.trans (Eq.symm (e9527 y x z z)) (e2882 (b y x) z y))
theorem e9529 [Identities X] (x y z u : X) : (K (s (x*(T y z)) u) y) = (K (s x (b y u)) y) :=
  (Eq.trans (Eq.symm (e9525 u y x z)) (e9528 u y x))
theorem e9530 [Identities X] (x y z : X) : (K (s x ((b y (1:X))*z)) y) = (K (s x (b y z)) y) :=
  (Eq.trans (Eq.symm (e9515 x y z)) (e9529 x y z z))
theorem e9531 [Identities X] (x y z : X) : (K (s x (b y (T z (b y (1:X))))) y) = (K (s x (z*(b y (1:X)))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x j) y)) (e23 (b y (1:X)) z))) (e9530 x y (T z (b y (1:X))))))
theorem e9532 [Identities X] (x y z : X) : (K (b x (y*z)) (T y z)) = (K (s (y*z) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9477 x (y*z) y)) (e3191 (b x (y*z)) y z)))
theorem e9533 [Identities X] (x y z : X) : (K (s (x*y) z) x) = (K (s y (b x z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9528 z x y)) (e9532 z x y)))
theorem e9534 [Identities X] (x y z : X) : (K (x*(K y (b z (1:X)))) z) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2933 y x (b z (1:X))))) (e9510 (T y x) z x))
theorem e9535 [Identities X] (x y z : X) : (K (s x (T y (b z (1:X)))) z) = (K (s x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e4521 x y (b z (1:X))))) (e9534 (s x (T y (b z (1:X)))) y z)))
theorem e9536 [Identities X] (x y z : X) : (K (s x (b y (T z (b y (1:X))))) y) = (K (s (y*x) z) y) :=
  (Eq.trans (Eq.symm (e9533 y x (T z (b y (1:X))))) (e9535 (y*x) z y))
theorem e9537 [Identities X] (x y z : X) : (K (s x (b y (T z (b y (1:X))))) y) = (K (s x (b y z)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e9536 x y z))) (e9533 y x z))
theorem e9538 [Identities X] (x y z : X) : (K (s x (y*(b z (1:X)))) z) = (K (s x (b z y)) z) :=
  (Eq.trans (Eq.symm (e9531 x z y)) (e9537 x z y))
theorem e9539 [Identities X] (x y z : X) : ((K x y)*(K y (K x z))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e2590 y x z)))) (e3956 x y z))
theorem e9540 [Identities X] (x y z : X) : ((K (x*y) x)*(K x (K y z))) = (K (x*y) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) x)*j)) (e4559 x y z))) (e9539 (x*y) x z))
theorem e9541 [Identities X] (x y z : X) : (T x (b y (T z x))) = (T x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e7112 y z x))) (e2651 x (b y (T z x)) (b (b y (1:X)) (b y z)))))
theorem e9542 [Identities X] (x y : X) : (s (T x y) (T y (b y x))) = (b y (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (e9541 y y x))) (e451 (T x y) y))
theorem e9543 [Identities X] (x y : X) : (s (T (x*y) x) (T x y)) = (b x (T (x*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (x*y) x) (T x j))) (e9 x y))) (e9542 (x*y) x))
theorem e9544 [Identities X] (x y : X) : (s (T (x*y) x) (T x y)) = (y*(K (x*y) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9543 x y))) (e3109 x y))
theorem e9545 [Identities X] (x y z : X) : (L ((K (x*y) x)*(K (z*y) (K (x*y) x))) y z) = (s (z*(s (T (x*y) x) (T x y))) (z*y)) :=
  (Eq.trans (e3958 (K (x*y) x) z y) (congrArg (fun j : X => (s (z*j) (z*y))) (Eq.symm (e9544 x y))))
theorem e9546 [Identities X] (x y z : X) : (L ((K (x*y) x)*(K x (K (z*y) (x*y)))) y z) = (s (z*(s (T (x*y) x) (T x y))) (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((K (x*y) x)*j) y z)) (e2590 (z*y) (x*y) x))) (e9545 x y z))
theorem e9547 [Identities X] (x y z : X) : (L ((K (x*y) x)*(K x (K (z*y) y))) y z) = (s (z*(s (T (x*y) x) (T x y))) (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((K (x*y) x)*j) y z)) (e4557 x (z*y) y))) (e9546 x y z))
theorem e9548 [Identities X] (x y z : X) : (L ((K (x*y) x)*(K x (K (y*z) y))) y z) = (s (z*(s (T (x*y) x) (T x y))) (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((K (x*y) x)*(K x j)) y z)) (e5463 z y))) (e9547 x y z))
theorem e9549 [Identities X] (x y z : X) : (L ((K (x*y) x)*(K x (K y (y*z)))) y z) = (s (z*(s (T (x*y) x) (T x y))) (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((K (x*y) x)*j) y z)) (e3184 x (y*z) y))) (e9548 x y z))
theorem e9550 [Identities X] (x y z : X) : (s (x*(s (T (y*z) y) (T y z))) (x*z)) = (L ((K (y*z) y)*(K y (K z x))) z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((K (y*z) y)*j) z x)) (e4555 y z x))) (e9549 y z x)))
theorem e9551 [Identities X] (x y z : X) : (L ((K (x*y) x)*(K x (K y z))) y z) = (s (z*(b x (T (x*y) x))) (z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (z*j) (z*y))) (e9543 x y))) (e9550 z x y)))
theorem e9552 [Identities X] (x y z : X) : (s (x*(b y (T (y*z) y))) (x*z)) = (L (K (y*z) (T y x)) z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z x)) (e9540 y z x))) (e9551 y z x)))
theorem e9553 [Identities X] (x y z u : X) : (s (x*(b y (T (y*z) u))) (x*z)) = (K (s (x*z) (x*(b y (1:X)))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (x*z))) (e248 y z u))) (e3962 x (b y (1:X)) z u))
theorem e9554 [Identities X] (x y z : X) : (L (K (x*y) (T x z)) y z) = (K (s (z*y) (z*(b x (1:X)))) x) :=
  (Eq.trans (Eq.symm (e9552 z x y)) (e9553 z x y x))
theorem e9555 [Identities X] (x y z : X) : (L (K (x*y) (T x z)) y z) = (K (s (z*y) (b x z)) x) :=
  (Eq.trans (e9554 x y z) (e9538 (z*y) z x))
theorem e9556 [Identities X] (x y z : X) : (L (K (x*y) (T x z)) y z) = (K (b (s z (z*y)) x) x) :=
  (Eq.trans (e9555 x y z) (e9481 (z*y) x z))
theorem e9557 [Identities X] (x y z : X) : (L (K (x*y) (T y z)) x z) = (K (b (s z (z*x)) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x z)) (Eq.symm (e7464 x y z)))) (e9556 y x z))
theorem e9558 [Identities X] (x y z : X) : (K (b (s x (x*y)) z) z) = (K (z*y) (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9429 y z x)) (e9557 y z x)))
theorem e9559 [Identities X] (x y z : X) : (K (x*(b y z)) (T x y)) = (K (b (s y z) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (s y j) x) x)) (e3 y z))) (e9558 y (b y z) x)))
theorem e9560 [Identities X] (x y z : X) : (K ((b x y)*z) (T z x)) = (K (b (s x y) z) z) :=
  (Eq.trans (e7464 (b x y) z x) (e9559 z x y))
theorem e9561 [Identities X] (x y z : X) : ((K (s x y) z)*(a z (b y x) z)) = (K ((b y x)*z) (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a z (b y x) z))) (e4094 y x z))) (e8216 (b y x) z y))
theorem e9562 [Identities X] (x y z : X) : ((K (s x y) z)*(a z (b y x) z)) = (K (b (s y x) z) z) :=
  (Eq.trans (e9561 x y z) (e9560 y x z))
theorem e9563 [Identities X] (x y z : X) : ((K x (s y z))*(K (b (s z y) x) x)) = (a x (b z y) x) :=
  (e2616 (s y z) x (a x (b z y) x) (K (b (s z y) x) x) (e9562 y z x))
theorem e9564 [Identities X] (x y z : X) : (b (T x (b (s y z) x)) (T x (s z y))) = (a x (b y z) x) :=
  (Eq.trans (e5187 x (b (s y z) x) (s z y)) (e9563 x z y))
theorem e9565 [Identities X] (x y z : X) : (b (T x (b (s y z) x)) (T x (b (s y z) (1:X)))) = (a x (b y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (b (s y z) x)) j)) (Eq.symm (e1752 x y z)))) (e9564 x y z))
theorem e9566 [Identities X] (x y z : X) : (b (T x (b (s y z) x)) (T x (b x (b (s y z) x)))) = (a x (b y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (b (s y z) x)) j)) (Eq.symm (e1734 x (s y z))))) (e9565 x y z))
theorem e9567 [Identities X] (x y z : X) : (b (T x (b (s y z) x)) (b (b x (b (s y z) x)) (b (s y z) x))) = (a x (b y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (b (s y z) x)) j)) (e145 x (b (s y z) x)))) (e9566 x y z))
theorem e9568 [Identities X] (x y : X) : (R (T x y) (b x y) x) = (b (b x y) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e2326 x y))) (e145 x y))
theorem e9569 [Identities X] (x y : X) : (a x (b x y) x) = (b (T x y) (b (b x y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e9568 x y))) (e5450 x y (b x y))))
theorem e9570 [Identities X] (x y : X) : (T (x*(K (b y x) x)) (b y (1:X))) = (R x (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (b y (1:X)))) (e3715 x y))) (e2789 x (b y (1:X))))
theorem e9571 [Identities X] (x y : X) : ((x*(s y x))*x) = (y*(T x (b x y))) :=
  (Eq.trans (e3850 x y) (congrArg (fun j : X => (y*j)) (e2238 x y)))
theorem e9572 [Identities X] (x y : X) : ((b x y)*(T y (b y (b x y)))) = ((b x (T y (b x (1:X))))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e2158 x y)))) (e9571 y (b x y))))
theorem e9573 [Identities X] (x y : X) : ((b x (T y (b x (1:X))))*y) = ((b x y)*(T y (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e1734 y x))) (e9572 x y)))
theorem e9574 [Identities X] (x y : X) : (R x (s (b y x) x) x) = (s ((b y (T x (b y (1:X))))*x) (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*x) (b y x))) (Eq.symm (e2158 y x)))) (e7420 x (b y x) x)))
theorem e9575 [Identities X] (x y : X) : (R x (b x (b y x)) x) = (s ((b y (T x (b y (1:X))))*x) (b y x)) :=
  (Eq.trans (Eq.symm (e2328 x (b y x))) (e9574 x y))
theorem e9576 [Identities X] (x y : X) : (R x (b x (b y x)) x) = (s ((b y x)*(T x (b y (1:X)))) (b y x)) :=
  (Eq.trans (e9575 x y) (congrArg (fun j : X => (s j (b y x))) (e9573 y x)))
theorem e9577 [Identities X] (x y : X) : (T (x*(K (b y x) x)) (b y (1:X))) = (R x (b x (b y x)) x) :=
  (Eq.symm (Eq.trans (e9576 x y) (Eq.symm (e7181 x (b y x) (b y (1:X))))))
theorem e9578 [Identities X] (x y : X) : (R x (b x (b y x)) x) = (R x (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9570 x y)) (e9577 x y)))
theorem e9579 [Identities X] (x y : X) : (a x (b x (b y x)) x) = (b x (R x (b y (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e9578 x y))) (e5334 x (b x (b y x)))))
theorem e9580 [Identities X] (x y : X) : (a x (b x (b y x)) x) = (a x (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9579 x y))) (e5334 x (b y (1:X))))
theorem e9581 [Identities X] (x y : X) : (b (T x (b y x)) (b (b x (b y x)) (b y x))) = (a x (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (e9569 x (b y x))) (e9580 x y))
theorem e9582 [Identities X] (x y z : X) : (a x (b (s y z) (1:X)) x) = (a x (b y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9567 x y z)) (e9581 x (s y z))))
theorem e9583 [Identities X] (x y z : X) : (a x (b (y*z) z) x) = (a x (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b j (1:X)) x)) (e15 y z))) (e9582 x (y*z) z)))
theorem e9584 [Identities X] (x y z : X) : (a x (s y (z*y)) x) = (a x (b z (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8992 x y (z*y)))) (e9583 x z y))
theorem e9585 [Identities X] (x y z u w : X) : (a x (b (b (y*(z*(u*(K w (b w (1:X)))))) ((y*z)*u)) (1:X)) x) = (a x (s (K w (b w (1:X))) (a y z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (s (K w (b w (1:X))) j) x)) (e9393 y z u w))) (e9584 x (K w (b w (1:X))) (b (y*(z*(u*(K w (b w (1:X)))))) ((y*z)*u)))))
theorem e9586 [Identities X] (x y z : X) : (K x (b y (T (y*z) x))) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3111 y z x)))) (e2745 x z (b (b z (b y (1:X))) (1:X))))
theorem e9587 [Identities X] (x y : X) : (s x (y*(T (b y x) x))) = (K x (x*(s (1:X) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e3708 x y x))) (e3046 x (s (1:X) y)))
theorem e9588 [Identities X] (x y : X) : (K x (x*(s (1:X) y))) = (K x (s x y)) :=
  (Eq.trans (Eq.symm (e9587 x y)) (e2833 x y x))
theorem e9589 [Identities X] (x y : X) : (K x (x*(s (1:X) (b y x)))) = (K x y) :=
  (Eq.trans (e9588 x (b y x)) (congrArg (fun j : X => (K x j)) (e165 x y)))
theorem e9590 [Identities X] (x y z : X) : (T ((x*y)*(b x (1:X))) z) = ((x*(T y z))*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T j z))*(b x (1:X)))) (e9 x y))) (e1104 x (x*y) z)))
theorem e9591 [Identities X] (x y : X) : ((b x (1:X))*(R (x*y) (b x (1:X)) (x*y))) = ((x*(T y (x*y)))*(b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e2315 (b x (1:X)) (x*y)))) (e9590 x y (x*y)))
theorem e9592 [Identities X] (x y : X) : ((b x (1:X))*(R (x*y) (b x (1:X)) (x*y))) = (((L y x y)*x)*(b x (1:X))) :=
  (Eq.trans (e9591 x y) (congrArg (fun j : X => (j*(b x (1:X)))) (e2304 x y)))
theorem e9593 [Identities X] (x y : X) : ((b x (1:X))*(R (x*y) (b x (1:X)) (x*y))) = (R (L y x y) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9592 x y))) (e314 (L y x y) x))
theorem e9594 [Identities X] (x y : X) : ((b x (1:X))*(R (x*y) (b x (1:X)) (x*y))) = (L (R y x (b x (1:X))) x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e9593 x y))) (e168 y x y x (b x (1:X))))
theorem e9595 [Identities X] (x y : X) : (T ((x*y)*(b x (1:X))) (x*y)) = (L (R y x (b x (1:X))) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9594 x y)) (e2315 (b x (1:X)) (x*y))))
theorem e9596 [Identities X] (x y : X) : (b (x*y) (L (R y x (b x (1:X))) x y)) = (b x (K (b (x*(b (x*y) (1:X))) (1:X)) (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e9595 x y))) (e7332 (x*y) x (x*y)))
theorem e9597 [Identities X] (x y : X) : (b (x*y) (L (R y x (b x (1:X))) x y)) = (b x (K (b x (x*y)) (x*y))) :=
  (Eq.trans (e9596 x y) (congrArg (fun j : X => (b x j)) (e7330 x (x*y))))
theorem e9598 [Identities X] (x y : X) : (b (x*y) (L (R y x (b x (1:X))) x y)) = (b x (K y (x*y))) :=
  (Eq.trans (e9597 x y) (congrArg (fun j : X => (b x (K j (x*y)))) (e9 x y)))
theorem e9599 [Identities X] (x y : X) : (b (b x (T y x)) (K y x)) = (b (b x y) (1:X)) :=
  (e117 (b x (T y x)) (b (b x y) (1:X)) (K y x) (Eq.symm (e6614 y x)))
theorem e9600 [Identities X] (x y : X) : (b (b (x*y) (L (R y x (b x (1:X))) x y)) (K ((x*y)*(b x (1:X))) (x*y))) = (b (b (x*y) ((x*y)*(b x (1:X)))) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (x*y) j) (K ((x*y)*(b x (1:X))) (x*y)))) (e9595 x y))) (e9599 (x*y) ((x*y)*(b x (1:X)))))
theorem e9601 [Identities X] (x y : X) : (b (b x (K y (x*y))) (K ((x*y)*(b x (1:X))) (x*y))) = (b (b (x*y) ((x*y)*(b x (1:X)))) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K ((x*y)*(b x (1:X))) (x*y)))) (e9598 x y))) (e9600 x y))
theorem e9602 [Identities X] (x y : X) : (b (b x (K y (x*y))) (K (b x (x*y)) (x*y))) = (b (b (x*y) ((x*y)*(b x (1:X)))) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (K y (x*y))) j)) (e3715 (x*y) x))) (e9601 x y))
theorem e9603 [Identities X] (x y : X) : (b (b (x*y) ((x*y)*(b x (1:X)))) (1:X)) = (b (b x (K y (x*y))) (K y (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (K y (x*y))) (K j (x*y)))) (e9 x y))) (e9602 x y)))
theorem e9604 [Identities X] (x y : X) : (b (b (x*y) ((x*y)*(b x (1:X)))) (1:X)) = (T x (b x (K y (x*y)))) :=
  (Eq.symm (Eq.trans (e145 x (K y (x*y))) (Eq.symm (e9603 x y))))
theorem e9605 [Identities X] (x y : X) : (T x (b x (K y (x*y)))) = (b (b x (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e9 (x*y) (b x (1:X))))) (e9604 x y)))
theorem e9606 [Identities X] (x y : X) : (T x (b x (K y (y*x)))) = (b (b x (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b x j))) (e3050 y x))) (e9605 x y))
theorem e9607 [Identities X] (x y : X) : (T (s (1:X) (b x y)) (b (s (1:X) (b x y)) (K y x))) = (b (b (s (1:X) (b x y)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) (b x y)) (b (s (1:X) (b x y)) j))) (e9589 y x))) (e9606 (s (1:X) (b x y)) y))
theorem e9608 [Identities X] (x y : X) : (b (b (s (1:X) (b x y)) (K y x)) (K y x)) = (b (b (s (1:X) (b x y)) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9607 x y)) (e145 (s (1:X) (b x y)) (K y x))))
theorem e9609 [Identities X] (x y : X) : (b (b (s (1:X) (b x y)) (K y x)) (K y x)) = (b (b x y) (1:X)) :=
  (Eq.trans (e9608 x y) (congrArg (fun j : X => (b j (1:X))) (e97 (1:X) (b x y))))
theorem e9610 [Identities X] (x y : X) : ((K x y)*(b y x)) = (b y (T x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2842 x y x))) (e3836 y x))
theorem e9611 [Identities X] (x y : X) : ((T (s (1:X) x) y)*x) = (K (b x (1:X)) y) :=
  (Eq.trans (e100 (1:X) x y) (e2360 x y))
theorem e9612 [Identities X] (x y : X) : (K (b x (1:X)) (b (s (1:X) x) y)) = ((b (b (s (1:X) x) y) y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e145 (s (1:X) x) y))) (e9611 x (b (s (1:X) x) y))))
theorem e9613 [Identities X] (x y : X) : ((b (b (s (1:X) x) y) y)*x) = (K (b x (1:X)) (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3204 x y)) (e9612 x y)))
theorem e9614 [Identities X] (x y : X) : (T (s (1:X) x) (y*x)) = (b (b (s (1:X) x) y) y) :=
  (Eq.symm (e16 (T (s (1:X) x) (y*x)) x (K (b x (1:X)) (y*x)) (b (b (s (1:X) x) y) y) (e9611 x (y*x)) (e9613 x y)))
theorem e9615 [Identities X] (x y : X) : (b (b (s (1:X) (b x y)) (K y x)) (K y x)) = (T (s (1:X) (b x y)) (b x (T y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) (b x y)) j)) (e9610 y x))) (e9614 (b x y) (K y x))))
theorem e9616 [Identities X] (x y : X) : (T (s (1:X) (b x y)) (b x (T y x))) = (b (b x y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9609 x y)) (e9615 x y)))
theorem e9617 [Identities X] (x y : X) : ((T (s (1:X) x) y)*(K y (b x (1:X)))) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (s (1:X) x) y)*j)) (e3178 y x))) (e2799 (s (1:X) x) y))
theorem e9618 [Identities X] (x y : X) : ((b (b x y) (1:X))*(K (b x (T y x)) (b (b x y) (1:X)))) = (s (1:X) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (T y x)) (b (b x y) (1:X))))) (e9616 x y))) (e9617 (b x y) (b x (T y x))))
theorem e9619 [Identities X] (x y : X) : ((b (b x y) (1:X))*(K (b x (T y x)) (b (b x y) (1:X)))) = (s (K y x) (b x (T y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (T y x)))) (Eq.symm (e6614 y x)))) (e2350 (b x (T y x)) (b (b x y) (1:X)))))
theorem e9620 [Identities X] (x y : X) : (s (K x y) (b y (T x y))) = (s (1:X) (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9618 y x)) (e9619 y x)))
theorem e9621 [Identities X] (x y : X) : (s (K (b x y) y) (b y (T (y*(b x (1:X))) y))) = (s (1:X) (b y (y*(b x (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (T (y*(b x (1:X))) y)))) (e3715 y x))) (e9620 (y*(b x (1:X))) y))
theorem e9622 [Identities X] (x y : X) : (s (K (b x y) y) (b y (T (y*(b x (1:X))) y))) = (s (1:X) (b x (1:X))) :=
  (Eq.trans (e9621 x y) (congrArg (fun j : X => (s (1:X) j)) (e9 y (b x (1:X)))))
theorem e9623 [Identities X] (x y : X) : (s (K (b x y) y) (b y (T (y*(b x (1:X))) y))) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e9622 x y))) (e165 (1:X) x))
theorem e9624 [Identities X] (x y z : X) : (s (K (b x (y*z)) z) (b z (T (z*(b (b y x) (1:X))) z))) = (b y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b z (T (z*(b (b y x) (1:X))) z)))) (e3719 y x z))) (e9623 (b y x) z))
theorem e9625 [Identities X] (x y z : X) : ((s x (b y z))*(s z y)) = (x*(K y (b y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (b y z)))) (e17 x (b y z)))) (e2803 (s x (b y z)) y z)))
theorem e9626 [Identities X] (x y z : X) : ((K (b x (y*z)) z)*(K z (b z (T (z*(b (b y x) (1:X))) z)))) = ((b y x)*(s (T (z*(b (b y x) (1:X))) z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (T (z*(b (b y x) (1:X))) z) z))) (e9624 x y z))) (e9625 (K (b x (y*z)) z) z (T (z*(b (b y x) (1:X))) z))))
theorem e9627 [Identities X] (x y : X) : (x*(s (T (y*(b x (1:X))) y) y)) = (a y (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e7337 x y))) (e5334 y (b x (1:X))))
theorem e9628 [Identities X] (x y z : X) : ((K (b x (y*z)) z)*(K z (b z (T (z*(b (b y x) (1:X))) z)))) = (a z (b (b y x) (1:X)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e9626 x y z))) (e9627 (b y x) z))
theorem e9629 [Identities X] (x y z : X) : ((K (b x (y*z)) z)*(K z (b (b y x) (1:X)))) = (a z (b (b y x) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (y*z)) z)*j)) (e9586 z z (b (b y x) (1:X))))) (e9628 x y z))
theorem e9630 [Identities X] (x y z : X) : ((K (b x (y*z)) z)*(K z (b x y))) = (a z (b (b y x) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (y*z)) z)*j)) (e2484 z y x))) (e9629 x y z))
theorem e9631 [Identities X] (x y z : X) : ((K (x*(b y z)) x)*(K x (b y z))) = (a x (b (b z y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (b y z)))) (e3130 y z x))) (e9630 y z x))
theorem e9632 [Identities X] (x y z : X) : (a x (b (b y z) (1:X)) x) = (a x (b z y) x) :=
  (Eq.trans (Eq.symm (e9631 x z y)) (e8052 x (b z y)))
theorem e9633 [Identities X] (x y z u w : X) : (a x (b ((y*z)*u) (y*(z*(u*(K w (b w (1:X))))))) x) = (a x (s (K w (b w (1:X))) (a y z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9585 x y z u w)) (e9632 x (y*(z*(u*(K w (b w (1:X)))))) ((y*z)*u))))
theorem e9634 [Identities X] (x y z u : X) : (a x (b (y*z) u) x) = (a x (b z (b y u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (e212 z y u))) (e8995 x (b z (b y u)) z y))
theorem e9635 [Identities X] (x y z u w : X) : (a x (b y (b (z*u) (z*(u*(y*(K w (b w (1:X)))))))) x) = (a x (s (K w (b w (1:X))) (a z u y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9633 x z u y w)) (e9634 x (z*u) y (z*(u*(y*(K w (b w (1:X)))))))))
theorem e9636 [Identities X] (x y z u w : X) : (a x (b y (L (y*(K z (b z (1:X)))) u w)) x) = (a x (s (K z (b z (1:X))) (a w u y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y j) x)) (Eq.symm (e30 (y*(K z (b z (1:X)))) u w)))) (e9635 x y w u z))
theorem e9637 [Identities X] (x y z u w : X) : (a x ((b y (L y z u))*(K w (b w (1:X)))) x) = (a x (s (K w (b w (1:X))) (a u z y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (e9384 y y w z u))) (e9636 x y w z u))
theorem e9638 [Identities X] (x y z u : X) : (b (x*(((K y (b y (1:X)))*z)*u)) (((K y (b y (1:X)))*(x*z))*u)) = (a x ((K y (b y (1:X)))*z) u) :=
  (Eq.symm (Eq.trans (e267 x ((K y (b y (1:X)))*z) u) (congrArg (fun j : X => (b (x*(((K y (b y (1:X)))*z)*u)) (j*u))) (Eq.symm (e3408 y x z)))))
theorem e9639 [Identities X] (x y z u : X) : (b (x*((K y (b y (1:X)))*(z*u))) (((K y (b y (1:X)))*(x*z))*u)) = (a x ((K y (b y (1:X)))*z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (((K y (b y (1:X)))*(x*z))*u))) (e5713 y z u))) (e9638 x y z u))
theorem e9640 [Identities X] (x y z u : X) : (b (x*((K y (b y (1:X)))*(z*u))) ((K y (b y (1:X)))*((x*z)*u))) = (a x ((K y (b y (1:X)))*z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((K y (b y (1:X)))*(z*u))) j)) (e5713 y (x*z) u))) (e9639 x y z u))
theorem e9641 [Identities X] (x y z u : X) : ((b (x*((K y (b y (1:X)))*(z*u))) ((x*z)*u))*(K y (b y (1:X)))) = (a x ((K y (b y (1:X)))*z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e9640 x y z u)) (e4724 (x*((K y (b y (1:X)))*(z*u))) y ((x*z)*u))))
theorem e9642 [Identities X] (x y z u : X) : (((b (x*(y*z)) ((x*y)*z))*(K (b u (1:X)) u))*(K u (b u (1:X)))) = (a x ((K u (b u (1:X)))*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u (b u (1:X))))) (e9385 x u (y*z) ((x*y)*z)))) (e9641 x u y z))
theorem e9643 [Identities X] (x y z u : X) : (((a x y z)*(K (b u (1:X)) u))*(K u (b u (1:X)))) = (a x ((K u (b u (1:X)))*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(K (b u (1:X)) u))*(K u (b u (1:X))))) (Eq.symm (e267 x y z)))) (e9642 x y z u))
theorem e9644 [Identities X] (x y z u : X) : (a x ((K y (b y (1:X)))*z) u) = (a x z u) :=
  (Eq.trans (Eq.symm (e9643 x z u y)) (e865 (a x z u) y))
theorem e9645 [Identities X] (x y z u : X) : (a x (y*(K z (b z (1:X)))) u) = (a x y u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j u)) (e944 z y))) (e9644 x z y u))
theorem e9646 [Identities X] (x y z u w : X) : (a x (b y (L y z u)) x) = (a x (s (K w (b w (1:X))) (a u z y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9637 x y z u w)) (e9645 x (b y (L y z u)) w x)))
theorem e9647 [Identities X] (x y z u w : X) : (a x (b (a y z u) (K w (b w (1:X)))) x) = (a x (b u (L u z y)) x) :=
  (Eq.symm (Eq.trans (e9646 x u z y w) (congrArg (fun j : X => (a x j x)) (e9382 w y z u))))
theorem e9648 [Identities X] (x y z u : X) : (a x (b (a y z u) (1:X)) x) = (a x (b u (L u z y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b (a y z u) j) x)) (e9379 (b (1:X) (1:X))))) (e9647 x y z u (1:X)))
theorem e9649 [Identities X] (x y : X) : ((x*y)*(a y x y)) = (T (y*x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e8885 x y x))) (e2315 x y))
theorem e9650 [Identities X] (x y z : X) : (R (T x ((y*z)*(a x y z))) (y*z) (a x y z)) = (b ((y*z)*(a x y z)) ((x*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((y*z)*(a x y z)) j)) (e4587 x y z))) (e2020 (y*z) (a x y z) x)))
theorem e9651 [Identities X] (x y : X) : (R (T x (T (x*y) x)) (y*x) (a x y x)) = (b ((y*x)*(a x y x)) ((x*y)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T x j) (y*x) (a x y x))) (e9649 y x))) (e9650 x y x))
theorem e9652 [Identities X] (x y : X) : (b ((x*y)*(a y x y)) ((y*x)*y)) = (R (T y (y*x)) (x*y) (a y x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*y) (a y x y))) (e1744 y (y*x)))) (e9651 y x)))
theorem e9653 [Identities X] (x y z u : X) : (b (((b (a x y z) (1:X))*u)*(a u (b z (L z y x)) u)) ((u*(b (a x y z) (1:X)))*u)) = (R (T u (u*(b (a x y z) (1:X)))) ((b (a x y z) (1:X))*u) (a u (b (a x y z) (1:X)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (((b (a x y z) (1:X))*u)*j) ((u*(b (a x y z) (1:X)))*u))) (e9648 u x y z))) (e9652 (b (a x y z) (1:X)) u))
theorem e9654 [Identities X] (x y z u : X) : (b (((b (a x y z) (1:X))*u)*(a u (b z (L z y x)) u)) ((u*(b (a x y z) (1:X)))*u)) = (R (T u (b (a x y z) u)) ((b (a x y z) (1:X))*u) (a u (b (a x y z) (1:X)) u)) :=
  (Eq.trans (e9653 x y z u) (congrArg (fun j : X => (R j ((b (a x y z) (1:X))*u) (a u (b (a x y z) (1:X)) u))) (e4258 u (a x y z))))
theorem e9655 [Identities X] (x y z u : X) : ((x*y)*(a z u z)) = (x*(y*(a z u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e8908 z u y x))) (e37 x y (a z u z)))
theorem e9656 [Identities X] (x y z u : X) : (R x y (a z u z)) = x :=
  (e830 x y (a z u z) x (e9655 x y z u))
theorem e9657 [Identities X] (x y z u : X) : (b (((b (a x y z) (1:X))*u)*(a u (b z (L z y x)) u)) ((u*(b (a x y z) (1:X)))*u)) = (T u (b (a x y z) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9654 x y z u))) (e9656 (T u (b (a x y z) u)) ((b (a x y z) (1:X))*u) u (b (a x y z) (1:X))))
theorem e9658 [Identities X] (x y z u : X) : (b ((b (a x y z) (1:X))*(R u (b z (L z y x)) u)) ((u*(b (a x y z) (1:X)))*u)) = (T u (b (a x y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((u*(b (a x y z) (1:X)))*u))) (e8885 (b (a x y z) (1:X)) u (b z (L z y x))))) (e9657 x y z u))
theorem e9659 [Identities X] (x y z : X) : (b (x*(R y z y)) ((y*x)*y)) = (L (T y x) z y) :=
  (Eq.trans (Eq.symm (Eq.symm (e9334 x y z))) (e6322 y x z x))
theorem e9660 [Identities X] (x y z u : X) : (L (T x (b (a y z u) (1:X))) (b u (L u z y)) x) = (T x (b (a y z u) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9658 y z u x)) (e9659 (b (a y z u) (1:X)) x (b u (L u z y)))))
theorem e9661 [Identities X] (x y z u w v5 : X) : (a x (T y z) (a u w (K y v5))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) (a u w j))) (e2600 y z v5))) (e8965 x (T y z) u w (T v5 z)))
theorem e9662 [Identities X] (x y z u w : X) : (T x ((K x y)*(L (K z x) u w))) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e2706 x y (L (K z x) u w)))) (e3143 x z u w))
theorem e9663 [Identities X] (x y z u : X) : (T x (a y z (K x u))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3070 x u z y))) (e9662 x u u (z*(K x u)) y))
theorem e9664 [Identities X] (x y z u w : X) : ((K x y)*(a z u (K y w))) = ((a z u (K y w))*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a z u (K y w))*(K x j))) (e9663 y z u w))) (e2557 (a z u (K y w)) x y)))
theorem e9665 [Identities X] (x y z u w : X) : (b (a x y (K z u)) (K w u)) = ((K w u)*(a x y (K u z))) :=
  (Eq.symm (Eq.trans (e9664 w u x y z) (Eq.symm (e8539 x y z u (K w u)))))
theorem e9666 [Identities X] (x y z u w v5 : X) : (b (a x y (K z u)) (K w u)) = ((K w u)*v5) → (a x y (K u z)) = v5 :=
  fun h1 => (e24 (K w u) (a x y (K u z)) v5 (Eq.trans (Eq.symm (e9665 x y z u w)) h1))
theorem e9667 [Identities X] (x y z u w : X) : (b (a x y (K (z*u) z)) (K w z)) = ((K w z)*(a x y (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K w z))) (Eq.symm (e7527 x y z u)))) (e9665 x y u z w))
theorem e9668 [Identities X] (x y z u : X) : (a x y (K z (z*u))) = (a x y (K z u)) :=
  (e9666 x y (z*u) z (1:X) (a x y (K z u)) (e9667 x y z u (1:X)))
theorem e9669 [Identities X] (x y z u : X) : (a x y (K z (b z u))) = (a x y (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (K z j))) (e3 z u))) (e9668 x y z (b z u))))
theorem e9670 [Identities X] (x y z u : X) : (a x y (K z (b u z))) = (a x y (K u (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e3902 u z))) (e7526 x y (b u z) z)))
theorem e9671 [Identities X] (x y z u : X) : (a x y (K z (b u z))) = (a x y (K u z)) :=
  (Eq.trans (e9670 x y z u) (e9669 x y u z))
theorem e9672 [Identities X] (x y z u : X) : (a x y (K (b z u) u)) = (a x y (K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e3149 u z))) (e9671 x y u (b z u))))
theorem e9673 [Identities X] (x y : X) : (K (b x (b y x)) x) = (K (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e2941 y x x)) (e4081 (b y x) x)))
theorem e9674 [Identities X] (x y z u : X) : (a x y (K (b z (1:X)) u)) = (a x y (K (b z u) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e9673 u z))) (e7526 x y u (b z u)))
theorem e9675 [Identities X] (x y z u : X) : (a x y (K (b z (1:X)) u)) = (a x y (K u z)) :=
  (Eq.trans (e9674 x y z u) (e9672 x y z u))
theorem e9676 [Identities X] (x y z u w : X) : (a x y (K (b z u) w)) = (a x y (K w (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2504 u z w))) (e9675 x y (b u z) w))
theorem e9677 [Identities X] (x y z u w v5 : X) : (a x y (K z (b u (L u w v5)))) = (a x y (a v5 w (K u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9034 x y u w v5 z)) (e9676 x y (L u w v5) u z)))
theorem e9678 [Identities X] (x y z u w : X) : ((L (b x (1:X)) x y)*(L (b (L (b x (1:X)) (T x z) y) (1:X)) u w)) = (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) u w)) (T x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (L (b x (1:X)) (T x z) y) (1:X)) u w))) (e4149 x z y))) (e226 (b x (1:X)) (T x z) y u w))
theorem e9679 [Identities X] (x y z u w : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (T x u) w) = ((L (b x (1:X)) x w)*(L (b (L (b x (1:X)) x w) (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) x w)*(L (b j (1:X)) y z))) (e4149 x u w))) (e9678 x w u y z)))
theorem e9680 [Identities X] (x y z u w : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (T x u) w) = (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x w) :=
  (Eq.trans (Eq.symm (Eq.symm (e9679 x y z u w))) (e226 (b x (1:X)) x w y z))
theorem e9681 [Identities X] (x y z u w : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (T x u) w) = (L (b x (L x y z)) x w) :=
  (Eq.trans (e9680 x y z u w) (congrArg (fun j : X => (L j x w)) (e291 x y z)))
theorem e9682 [Identities X] (x y z u w : X) : (L (b x (L x y z)) (T x u) w) = (L (b x (L x y z)) x w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (T x u) w)) (e291 x y z))) (e9681 x y z u w))
theorem e9683 [Identities X] (x y z u w v5 : X) : ((a x (T y z) (K u (b y (L y w v5))))*(K u (L (b y (L y w v5)) y x))) = (K u (b y (L y w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x (T y z) (K u (b y (L y w v5))))*(K u j))) (e9682 y w v5 z x))) (e7496 x (T y z) u (b y (L y w v5))))
theorem e9684 [Identities X] (x y z u w v5 : X) : ((a x (T y z) (a u w (K y v5)))*(K v5 (L (b y (L y w u)) y x))) = (K v5 (b y (L y w u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K v5 (L (b y (L y w u)) y x)))) (e9677 x (T y z) v5 y w u))) (e9683 x y z v5 w u))
theorem e9685 [Identities X] (x y z u w : X) : ((1:X)*(K x (L (b y (L y z u)) y w))) = (K x (b y (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (L (b y (L y z u)) y w)))) (e9661 w y (1:X) u z x))) (e9684 w y (1:X) u z x))
theorem e9686 [Identities X] (x y z u w : X) : (K x (L (b y (L y z u)) y w)) = (K x (b y (L y z u))) :=
  (e4773 (K x (L (b y (L y z u)) y w)) (K x (b y (L y z u))) (e9685 x y z u w))
theorem e9687 (x y z u : X) : (L (b x (L y z u)) x (u*z)) = (b ((u*z)*x) (u*(z*y))) :=
  (Eq.trans (e209 x (L y z u) (u*z)) (congrArg (fun j : X => (b ((u*z)*x) j)) (e37 u z y)))
theorem e9688 [Identities X] (x y z u : X) : (K x (b ((y*z)*u) (y*(z*u)))) = (K x (b (a y z u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (Eq.symm (e267 y z u)))) (e2484 x (y*(z*u)) ((y*z)*u))))
theorem e9689 [Identities X] (x y z u : X) : (K x (L (b y (L y z u)) y (u*z))) = (K x (b (a u z y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e9687 y y z u)))) (e9688 x u z y))
theorem e9690 [Identities X] (x y z u : X) : (K x (b (a y z u) (1:X))) = (K x (b u (L u z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9686 x u z y (y*z))) (e9689 x u z y)))
theorem e9691 [Identities X] (x y z u : X) : (x*(K x (b y (L y z u)))) = (T x (b (a u z y) (1:X))) :=
  (Eq.symm (Eq.trans (e2349 x (b (a u z y) (1:X))) (congrArg (fun j : X => (x*j)) (e9690 x u z y))))
theorem e9692 [Identities X] (x y z u : X) : (T x (b (a y z u) (1:X))) = (T x (b u (L u z y))) :=
  (Eq.symm (Eq.trans (e2349 x (b u (L u z y))) (e9691 x u z y)))
theorem e9693 [Identities X] (x y z u : X) : (L (T x (b (a y z u) (1:X))) (b u (L u z y)) x) = (T x (x*(b u (L u z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b u (L u z y)) x)) (Eq.symm (e9692 x y z u)))) (e152 x (b u (L u z y))))
theorem e9694 [Identities X] (x y z u : X) : (K (s x (b (L y z u) y)) x) = (a u z (K (s x (b (L y z u) y)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x (b (L y z u) y)) j)) (e17 x (b (L y z u) y)))) (e9030 (s x (b (L y z u) y)) y z u))
theorem e9695 [Identities X] (x y z u : X) : (K (b (b (L x y z) x) u) u) = (a z y (K (s u (b (L x y z) x)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9694 u x y z)) (e4220 u (b (L x y z) x))))
theorem e9696 [Identities X] (x y z u : X) : (K (x*(b y (L y z u))) x) = (a u z (K (s x (b (L y z u) y)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9695 y z u x)) (e3720 (L y z u) y x)))
theorem e9697 [Identities X] (x y z u : X) : (K (x*(b y (L y z u))) x) = (a u z (K (b (s y x) y) y)) :=
  (Eq.trans (e9696 x y z u) (congrArg (fun j : X => (a u z j)) (e9480 x y z u y)))
theorem e9698 [Identities X] (x y z u : X) : (K (x*(b y (L y z u))) x) = (a u z (K x y)) :=
  (Eq.trans (e9697 x y z u) (congrArg (fun j : X => (a u z (K j y))) (e97 y x)))
theorem e9699 [Identities X] (x y z u w : X) : (K x (x*(b y (L y z u)))) = (s w ((a u z (K x y))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e9698 x y z u))) (e2831 w (x*(b y (L y z u))) x)))
theorem e9700 [Identities X] (x y z u : X) : (K x (x*(b y (L y z u)))) = (a u z (K y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9699 x y z u (1:X)))) (e9032 (1:X) u z x y))
theorem e9701 [Identities X] (x y z u : X) : (T x (x*(b y (L y z u)))) = (x*(a u z (K y x))) :=
  (Eq.trans (e2349 x (x*(b y (L y z u)))) (congrArg (fun j : X => (x*j)) (e9700 x y z u)))
theorem e9702 [Identities X] (x y z u : X) : (L (T x (b (a y z u) (1:X))) (b u (L u z y)) x) = (x*(a y z (K u x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9693 x y z u))) (e9701 x u z y))
theorem e9703 [Identities X] (x y z u : X) : (T x (b (a y z u) x)) = (x*(a y z (K u x))) :=
  (Eq.trans (Eq.symm (e9660 x y z u)) (e9702 x y z u))
theorem e9704 [Identities X] (x y z u : X) : (T x (b (a y z u) x)) = (x*(a x z (K y u))) :=
  (Eq.trans (e9703 x y z u) (congrArg (fun j : X => (x*j)) (e9066 y z u x)))
theorem e9705 [Identities X] (x y z u : X) : ((a (K x y) z u)*x) = (x*(a (K x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (K x y) z u)*j)) (e4585 x y z u))) (e23 (a (K x y) z u) x))
theorem e9706 [Identities X] (x y z u w : X) : ((K x y)*((R (K y x) z u)*w)) = ((a (K y x) z u)*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e7452 x y z u))) (e7982 x y z u w)))
theorem e9707 [Identities X] (x y z u w : X) : ((K x y)*((a (K x y) z u)*w)) = ((R (K x y) z u)*w) :=
  (e2616 y x ((R (K x y) z u)*w) ((a (K x y) z u)*w) (e9706 y x z u w))
theorem e9708 [Identities X] (x y z : X) : ((x*(L y z y))*(a y z y)) = (x*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e15 x (L y z y)))) (e5366 (x*(L y z y)) y z)))
theorem e9709 [Identities X] (x y z : X) : ((K x y)*(z*(L x y x))) = ((K x (x*y))*(z*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (x*y))*j)) (e9708 z x y))) (e5397 x y (z*(L x y x)))))
theorem e9710 [Identities X] (x y z u : X) : ((K x (x*y))*((a (K x y) z u)*x)) = ((R (K x y) z u)*(L x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9707 x y z u (L x y x))) (e9709 x y (a (K x y) z u))))
theorem e9711 [Identities X] (x y z u : X) : ((K x (x*y))*(x*(a (K x y) z u))) = ((R (K x y) z u)*(L x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (x*y))*j)) (e9705 x y z u))) (e9710 x y z u))
theorem e9712 [Identities X] (x y z u : X) : ((T x (x*y))*(a (K x y) z u)) = ((R (K x y) z u)*(L x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9711 x y z u)) (e2577 x (x*y) (a (K x y) z u))))
theorem e9713 [Identities X] (x y z u : X) : (T x (b (R (b y (1:X)) z u) (1:X))) = (x*(R (K x y) z u)) :=
  (Eq.trans (e2349 x (b (R (b y (1:X)) z u) (1:X))) (congrArg (fun j : X => (x*j)) (e5048 x y z u)))
theorem e9714 [Identities X] (x y z u w : X) : ((L x y x)*(K x (b (R (b z (1:X)) u w) (1:X)))) = (L (x*(R (K x z) u w)) y x) :=
  (Eq.trans (e5407 x y (b (R (b z (1:X)) u w) (1:X))) (congrArg (fun j : X => (L j y x)) (e9713 x z u w)))
theorem e9715 [Identities X] (x y z u w : X) : (L (x*(R (K x y) z u)) w x) = ((L x w x)*(R (K x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x w x)*j)) (e5048 x y z u))) (e9714 x w y z u)))
theorem e9716 [Identities X] (x y z u w v5 : X) : ((R (K x y) z u)*(L x w v5)) = ((L x w v5)*(R (K x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R (K x y) z u)*(L j w v5))) (e4581 x y z u))) (e77 (R (K x y) z u) x w v5))
theorem e9717 [Identities X] (x y z u w : X) : (L (x*(R (K x y) z u)) w x) = ((R (K x y) z u)*(L x w x)) :=
  (Eq.symm (Eq.trans (e9716 x y z u w x) (Eq.symm (e9715 x y z u w))))
theorem e9718 [Identities X] (x y z u : X) : ((T x (x*y))*(a (K x y) z u)) = (L (x*(R (K x y) z u)) y x) :=
  (Eq.symm (Eq.trans (e9717 x y z u y) (Eq.symm (e9712 x y z u))))
theorem e9719 [Identities X] (x y z u : X) : ((T x (x*y))*(a (K x y) z u)) = (L (x*(K x (R y z u))) y x) :=
  (Eq.trans (e9718 x y z u) (congrArg (fun j : X => (L (x*j) y x)) (e6811 x y z u)))
theorem e9720 [Identities X] (x y z u : X) : ((T x (x*y))*(a (K x y) z u)) = (L (T x (R y z u)) y x) :=
  (Eq.trans (e9719 x y z u) (congrArg (fun j : X => (L j y x)) (Eq.symm (e2349 x (R y z u)))))
theorem e9721 [Identities X] (x y z u : X) : ((T x (x*y))*(a (K x y) z u)) = (T x (R (x*y) z u)) :=
  (Eq.trans (e9720 x y z u) (e9337 x y z u))
theorem e9722 [Identities X] (x y z u : X) : ((T x (x*y))*(a x z (K u y))) = (T x (R (x*y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (x*y))*j)) (e9065 x y z u))) (e9721 x y z u))
theorem e9723 [Identities X] (x y z : X) : (x*(K (b y (1:X)) y)) = (z*y) → (z*(T y (b y (1:X)))) = x :=
  fun h1 => (e18 (z*(T y (b y (1:X)))) (K (b y (1:X)) y) x (Eq.trans (e1083 z y) (Eq.symm h1)))
theorem e9724 [Identities X] (x y : X) : ((b x (K x y))*(T x (b x (1:X)))) = (K x y) :=
  (e9723 (K x y) x (b x (K x y)) (e5623 x y))
theorem e9725 [Identities X] (x y z : X) : ((T (K x y) z)*(s z y)) = ((s z y)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s z y))) (e3190 x y z))) (e2595 x y (s z y)))
theorem e9726 [Identities X] (x y z : X) : ((T (K x y) z)*(s z y)) = (s z (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9725 x y z))) (e5349 z y x))
theorem e9727 [Identities X] (x y z : X) : ((K x y)*(s (K z y) y)) = (s (K z y) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (K z y) y))) (e7732 x y z))) (e9726 x y (K z y)))
theorem e9728 [Identities X] (x y z : X) : (x*(b (T x y) (s (K z x) x))) = (s (K z x) (T x y)) :=
  (Eq.trans (e2523 x y (s (K z x) x)) (e9727 y x z))
theorem e9729 [Identities X] (x y : X) : (b (T x (R y (b y (1:X)) x)) (1:X)) = (b x (b (s (x*y) x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e1694 x y))) (e1109 x (R y (b y (1:X)) x))))
theorem e9730 [Identities X] (x y : X) : (T x (b x (b (s (x*y) x) y))) = (T x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e9729 x y))) (e566 x (R y (b y (1:X)) x)))
theorem e9731 [Identities X] (x y : X) : (T x (b x (b y (T y x)))) = (T x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b x (b j (T y x))))) (e65 x y))) (e9730 x (T y x)))
theorem e9732 [Identities X] (x y : X) : (T x (b x (b (b (b (x*y) x) (1:X)) (b (b (x*y) x) (K y x))))) = (T x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b x (b (b (b (x*y) x) (1:X)) j)))) (e1889 x y))) (e9731 x (b (b (x*y) x) (1:X))))
theorem e9733 [Identities X] (x y : X) : (T x (b x (K y x))) = (T x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b x j))) (e1906 x y))) (e9732 x y))
theorem e9734 [Identities X] (x y : X) : (s (K x y) (T y (b y (1:X)))) = (b y (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K x y) j)) (e9733 y x))) (e451 (K x y) y))
theorem e9735 [Identities X] (x y : X) : ((b x (K y x))*(K x (b x (1:X)))) = (s (K y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (b x (1:X))))) (e9734 y x))) (e997 (K y x) x))
theorem e9736 [Identities X] (x y : X) : ((K x y)*(K y (b y (1:X)))) = (y*(s (K x y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e9735 y x))) (e892 y (K x y))))
theorem e9737 [Identities X] (x y : X) : (x*(x*(s (K y x) x))) = (b (b x (1:X)) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e9736 y x))) (e6968 x y))
theorem e9738 [Identities X] (x y z : X) : (x*(b (T x y) (x*(s (K z x) x)))) = (b (T x y) (b (b x (1:X)) (K z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e9737 x z))) (e416 x y (x*(s (K z x) x)))))
theorem e9739 [Identities X] (x y z : X) : (x*(x*(b (T x y) (s (K z x) x)))) = (b (T x y) (b (b x (1:X)) (K z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e416 x y (s (K z x) x)))) (e9738 x y z))
theorem e9740 [Identities X] (x y z : X) : (b (T x y) (b (b x (1:X)) (K z x))) = (x*(s (K z x) (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e9728 x y z))) (e9739 x y z)))
theorem e9741 [Identities X] (x y z : X) : ((T x (K y z))*z) = (z*(T x (T z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e4747 x z y))) (e99 z x (K y z))))
theorem e9742 [Identities X] (x y z : X) : (T (x*y) (K z y)) = (y*(T x (T y z))) :=
  (Eq.trans (Eq.symm (e2623 (x*y) y z)) (e2572 x y z))
theorem e9743 [Identities X] (x y z : X) : (T (x*y) (K z y)) = ((T x (K z y))*y) :=
  (Eq.trans (e9742 x y z) (Eq.symm (e9741 x z y)))
theorem e9744 [Identities X] (x y z : X) : (b x (T y (K z x))) = (T (b x y) (K z x)) :=
  (e5120 x y (K z x) (T (b x y) (K z x)) (e9743 (b x y) x z))
theorem e9745 [Identities X] (x y z : X) : (T (b x (K x y)) (K z x)) = (b x (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e2719 x y z))) (e9744 x (K x y) z)))
theorem e9746 [Identities X] (x y z : X) : (T (T x (K y z)) z) = (T x (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e2623 x z y))) (e7733 x z y))
theorem e9747 [Identities X] (x y z : X) : (T (b x (K x y)) (T x z)) = (T (b x (K x y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e9745 x y z))) (e9746 (b x (K x y)) z x)))
theorem e9748 [Identities X] (x y z : X) : (T x (b (b y (1:X)) (K z y))) = (T x (y*(K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e6966 y z))) (e2026 x (b (b y (1:X)) (K z y)) y)))
theorem e9749 [Identities X] (x y z : X) : (T x (b (b y (1:X)) (K z y))) = (T x (T y z)) :=
  (Eq.trans (e9748 x y z) (e8746 x y z))
theorem e9750 [Identities X] (x y : X) : (K x (T y (s (1:X) y))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e651 y)))) (e2432 x y))
theorem e9751 [Identities X] (x y z : X) : ((K (s (1:X) (x*(K y x))) z)*y) = (y*(K (s (1:X) x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(K (s (1:X) j) z))) (e2592 x y))) (e2529 y (x*(K y x)) z)))
theorem e9752 [Identities X] (x y : X) : (K (s (1:X) (x*(K y x))) x) = (K (s (1:X) x) x) :=
  (e16 (K (s (1:X) x) x) y (y*(K (s (1:X) x) x)) (K (s (1:X) (x*(K y x))) x) (e3388 x y) (e9751 x y x))
theorem e9753 [Identities X] (x y : X) : (K (s (K x y) x) x) = (K (s (1:X) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e3649 x y))) (e9752 x y))
theorem e9754 [Identities X] (x y : X) : (T x (s (K x y) x)) = (b (K (s (1:X) x) x) x) :=
  (Eq.trans (e5982 x (s (K x y) x)) (congrArg (fun j : X => (b j x)) (e9753 x y)))
theorem e9755 [Identities X] (x y : X) : (T x (s (K x y) x)) = (T x (s (1:X) x)) :=
  (Eq.symm (Eq.trans (e5982 x (s (1:X) x)) (Eq.symm (e9754 x y))))
theorem e9756 [Identities X] (x y z : X) : ((T x (s (1:X) x))*(K y (T x (s (K x z) x)))) = (T (x*(K y x)) (s (K x z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (T x (s (K x z) x))))) (e9755 x z))) (e3583 x (s (K x z) x) y))
theorem e9757 [Identities X] (x y z : X) : (T (x*(K y x)) (s (K x z) x)) = ((T x (s (1:X) x))*(K y (T x (s (1:X) x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (s (1:X) x))*(K y j))) (e9755 x z))) (e9756 x y z)))
theorem e9758 [Identities X] (x y z : X) : (T (x*(K y x)) (s (K x z) x)) = ((T x (s (1:X) x))*(K y x)) :=
  (Eq.trans (e9757 x y z) (congrArg (fun j : X => ((T x (s (1:X) x))*j)) (e9750 y x)))
theorem e9759 [Identities X] (x y : X) : ((T x (s (1:X) x))*(K y x)) = (b (b x (1:X)) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (Eq.symm (e651 x)))) (e6967 x y))
theorem e9760 [Identities X] (x y z : X) : (T (x*(K y x)) (s (K x z) x)) = (b (b x (1:X)) (K y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9758 x y z))) (e9759 x y))
theorem e9761 [Identities X] (x y : X) : (s (1:X) (b x (K x y))) = (x*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e4627 x y))) (e165 (1:X) (x*(K y x))))
theorem e9762 [Identities X] (x y : X) : (T (s (1:X) x) (s (y*x) y)) = (b (s (y*x) y) (K y x)) :=
  (Eq.trans (e13 (s (1:X) x) (s (y*x) y)) (congrArg (fun j : X => (b (s (y*x) y) j)) (Eq.symm (e6613 y x))))
theorem e9763 [Identities X] (x y : X) : (b (s (x*y) x) (K x y)) = (b y (1:X)) :=
  (e117 (s (x*y) x) (b y (1:X)) (K x y) (Eq.symm (e7328 x y)))
theorem e9764 [Identities X] (x y : X) : (T (s (1:X) x) (s (y*x) y)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9762 x y))) (e9763 y x))
theorem e9765 [Identities X] (x y : X) : (T (s (1:X) (b x y)) (s y x)) = (b (b x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (1:X) (b x y)) (s j x))) (e3 x y))) (e9764 (b x y) x))
theorem e9766 [Identities X] (x y : X) : (T (x*(K y x)) (s (K x y) x)) = (b (b x (K x y)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s (K x y) x))) (e9761 x y))) (e9765 x (K x y)))
theorem e9767 [Identities X] (x y : X) : (b (b x (K x y)) (1:X)) = (b (b x (1:X)) (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9760 x y y)) (e9766 x y)))
theorem e9768 [Identities X] (x y : X) : (b (b (x*(K y x)) (1:X)) (1:X)) = (b (b x (1:X)) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e4627 x y)))) (e9767 x y))
theorem e9769 [Identities X] (x y : X) : (R (b (b (s x (s (1:X) y)) (1:X)) (1:X)) (b y (1:X)) y) = (b (b (x*y) (1:X)) (1:X)) :=
  (Eq.trans (e1552 (s x (s (1:X) y)) (b y (1:X)) y) (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e1080 x y)))
theorem e9770 [Identities X] (x y z : X) : (R (T (s x (s (1:X) y)) z) (s (1:X) y) y) = (T (x*y) z) :=
  (Eq.trans (e55 (s x (s (1:X) y)) z (s (1:X) y) y) (congrArg (fun j : X => (T j z)) (e52 x y)))
theorem e9771 [Identities X] (x y z : X) : (R (T (s x (s (1:X) y)) z) (b y (1:X)) y) = (T (x*y) z) :=
  (Eq.trans (Eq.symm (e1079 (T (s x (s (1:X) y)) z) y)) (e9770 x y z))
theorem e9772 [Identities X] (x y : X) : (T (x*y) (b x (s (1:X) y))) = (R (b (b (s x (s (1:X) y)) (1:X)) (1:X)) (b y (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b y (1:X)) y)) (e3237 x (s (1:X) y)))) (e9771 x y (b x (s (1:X) y)))))
theorem e9773 [Identities X] (x y : X) : (T (x*y) (b x (s (1:X) y))) = (b (b (x*y) (1:X)) (1:X)) :=
  (Eq.trans (e9772 x y) (e9769 x y))
theorem e9774 [Identities X] (x y z : X) : (T (x*(K y z)) (b x (K z y))) = (b (b (x*(K y z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(K y z)) (b x j))) (e2533 y z))) (e9773 x (K y z)))
theorem e9775 [Identities X] (x y : X) : (T (x*(K y x)) (b x (K x y))) = (b (b x (1:X)) (K y x)) :=
  (Eq.trans (e9774 x y x) (e9768 x y))
theorem e9776 [Identities X] (x y z : X) : (b (R (K x y) y (b (y*(K x y)) z)) z) = (y*(b (y*(K x y)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j y (b (y*(K x y)) z)) z)) (e1304 y x))) (e1773 (y*(K x y)) y z))
theorem e9777 [Identities X] (x y z : X) : (T (x*(y*(b x (1:X)))) z) = (x*((T y z)*(b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e6704 x y z))) (e3 x (T (x*(y*(b x (1:X)))) z))))
theorem e9778 [Identities X] (x y z : X) : (T ((x*(K y x))*(b (R (K y x) x (b (x*(K y x)) (1:X))) (1:X))) z) = ((x*(K y x))*((T x z)*(b (x*(K y x)) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*(K y x))*j) z)) (Eq.symm (e9776 y x (1:X))))) (e9777 (x*(K y x)) x z))
theorem e9779 [Identities X] (x y z : X) : (T ((x*(K y x))*(b (R (K y x) x (b (x*(K y x)) (1:X))) (1:X))) z) = ((x*(K y x))*((T x z)*(b x (K x y)))) :=
  (Eq.trans (e9778 x y z) (congrArg (fun j : X => ((x*(K y x))*((T x z)*j))) (e4627 x y)))
theorem e9780 [Identities X] (x y z : X) : ((x*(K y x))*((T x z)*(b x (K x y)))) = (T ((x*(K y x))*(b (K y x) (1:X))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*(K y x))*(b j (1:X))) z)) (e5245 y x (b (x*(K y x)) (1:X))))) (e9779 x y z)))
theorem e9781 [Identities X] (x y z : X) : ((x*(K y x))*((T x z)*(b x (K x y)))) = (T ((x*(K y x))*(K x y)) z) :=
  (Eq.trans (e9780 x y z) (congrArg (fun j : X => (T ((x*(K y x))*j) z)) (e2399 y x)))
theorem e9782 [Identities X] (x y z : X) : ((x*(K y x))*((T x z)*(b x (K x y)))) = (T x z) :=
  (Eq.trans (e9781 x y z) (congrArg (fun j : X => (T j z)) (e2474 x y x)))
theorem e9783 [Identities X] (x y z : X) : (s (T x y) ((T x y)*(b x (K x z)))) = (x*(K z x)) :=
  (e19 (x*(K z x)) ((T x y)*(b x (K x z))) (T x y) (e9782 x z y))
theorem e9784 [Identities X] (x y : X) : (s x (x*(b (b y (1:X)) (1:X)))) = (b (b (s x (x*y)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (x*(b (b j (1:X)) (1:X))))) (e9 x y))) (e3247 x (x*y)))
theorem e9785 [Identities X] (x y : X) : (T (s x (x*y)) y) = (b (b (s x (x*y)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x (x*y)) j)) (e9 x y))) (e3237 x (x*y)))
theorem e9786 [Identities X] (x y : X) : (T (s x (x*y)) y) = (s x (x*(b (b y (1:X)) (1:X)))) :=
  (Eq.trans (e9785 x y) (Eq.symm (e9784 x y)))
theorem e9787 [Identities X] (x y : X) : (s x (x*(T y (b y (1:X))))) = (T (s x (x*y)) y) :=
  (Eq.symm (Eq.trans (e9786 x y) (congrArg (fun j : X => (s x (x*j))) (Eq.symm (e145 y (1:X))))))
theorem e9788 [Identities X] (x y : X) : (b (T (s x (x*y)) y) x) = (x*(T y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e9787 x y))) (e97 x (x*(T y (b y (1:X))))))
theorem e9789 [Identities X] (x y z : X) : ((T x y)*(T (b x (K x z)) (b (b x (K x z)) (1:X)))) = (b (T (x*(K z x)) (b x (K x z))) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j (b x (K x z))) (T x y))) (e9783 x y z))) (e9788 (T x y) (b x (K x z)))))
theorem e9790 [Identities X] (x y z : X) : ((T x y)*(T (b x (K x z)) (b (b x (K x z)) (1:X)))) = (b (b (b x (1:X)) (K z x)) (T x y)) :=
  (Eq.trans (e9789 x y z) (congrArg (fun j : X => (b j (T x y))) (e9775 x z)))
theorem e9791 [Identities X] (x y z : X) : ((T x y)*(T (b x (K x z)) (b (b x (1:X)) (K z x)))) = (b (b (b x (1:X)) (K z x)) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(T (b x (K x z)) j))) (e9767 x z))) (e9790 x y z))
theorem e9792 [Identities X] (x y z : X) : ((T x y)*(T (b x (K x z)) (T x z))) = (b (b (b x (1:X)) (K z x)) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e9749 (b x (K x z)) x z))) (e9791 x y z))
theorem e9793 [Identities X] (x y z : X) : (b (b (b x (1:X)) (K y x)) (T x z)) = ((T x z)*(T (b x (K x y)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x z)*j)) (e9747 x y y))) (e9792 x z y)))
theorem e9794 [Identities X] (x y z : X) : ((T x y)*(T (b x (K x z)) x)) = ((b x (K x z))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e9747 x z y))) (e23 (T x y) (b x (K x z))))
theorem e9795 [Identities X] (x y z : X) : (b (b (b x (1:X)) (K y x)) (T x z)) = ((b x (K x y))*(T x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9793 x y z))) (e9794 x z y))
theorem e9796 [Identities X] (x y z : X) : (L x (K y z) z) = x :=
  (e230 z (K y z) x x (e5144 z y x))
theorem e9797 [Identities X] (x y z : X) : (a x (K y x) z) = (1:X) :=
  (e2736 z (K y x) x (e9796 z y x))
theorem e9798 [Identities X] (x y z u : X) : (a (K x y) (K z y) u) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e9057 x y (K z y) u))) (e9797 y z (K x u)))
theorem e9799 [Identities X] (x y z u : X) : (L x (K y z) (K u z)) = x :=
  (e265 (K u z) (K y z) x (e9798 u z y x))
theorem e9800 [Identities X] (x y z u : X) : (b ((K x y)*(K z y)) u) = ((K y z)*((K y x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9799 ((K y z)*((K y x)*u)) z y x)) (e6284 y z y x u)))
theorem e9801 [Identities X] (x y z u : X) : (R (K x y) (K x z) u) = (K x y) :=
  (Eq.trans (e6674 x y (K x z) u) (congrArg (fun j : X => (K j y)) (e1938 x z u)))
theorem e9802 [Identities X] (x y z u : X) : (((K x y)*(K x z))*u) = ((K x y)*((K x z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K x z)*u))) (e9801 x y z u))) (e72 (K x y) (K x z) u)))
theorem e9803 [Identities X] (x y z u : X) : (L x (K y z) (K y u)) = x :=
  (e230 (K y u) (K y z) x x (e9802 y u z x))
theorem e9804 [Identities X] (x y z : X) : (b (K x y) (T z (K y x))) = (z*(K y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2524 x y (T z (K y x))))) (e23 (K y x) z))
theorem e9805 [Identities X] (x y z : X) : (b (K x y) (K z x)) = ((K z x)*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e7732 z x y))) (e9804 x y (K z x)))
theorem e9806 [Identities X] (x y z : X) : (L (b x (K y z)) x (K z y)) = (b ((K z y)*x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x (K z y))) (e2399 z y))) (e212 x (K z y) (1:X)))
theorem e9807 [Identities X] (x y z : X) : (L ((K x y)*(K z y)) (K y z) (K y x)) = (b ((K y x)*(K y z)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K y z) (K y x))) (e9805 y z x))) (e9806 (K y z) x y))
theorem e9808 [Identities X] (x y z : X) : (b ((K x y)*(K x z)) (1:X)) = ((K y x)*(K z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9803 ((K y x)*(K z x)) x z y)) (e9807 y x z)))
theorem e9809 [Identities X] (x y z : X) : (T ((K x y)*(K x z)) (b (K x y) (K z x))) = (b (b ((K x z)*(K x y)) (1:X)) (1:X)) :=
  (Eq.trans (e9774 (K x y) x z) (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e2722 x y z)))
theorem e9810 [Identities X] (x y z : X) : (T ((K x y)*(K x z)) ((K z x)*(K y x))) = (b (b ((K x z)*(K x y)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((K x y)*(K x z)) j)) (e9805 x y z))) (e9809 x y z))
theorem e9811 [Identities X] (x y z : X) : (T ((K x y)*(K x z)) ((K z x)*(K y x))) = (b ((K z x)*(K y x)) (1:X)) :=
  (Eq.trans (e9810 x y z) (congrArg (fun j : X => (b j (1:X))) (e9808 x z y)))
theorem e9812 [Identities X] (x y z : X) : (T ((K x y)*(K x z)) ((K z x)*(K y x))) = ((K x y)*((K x z)*(1:X))) :=
  (Eq.trans (e9811 x y z) (e9800 z x y (1:X)))
theorem e9813 [Identities X] (x y z : X) : (T ((K x y)*(K x z)) ((K z x)*(K y x))) = ((K x y)*(K x z)) :=
  (Eq.trans (e9812 x y z) (congrArg (fun j : X => ((K x y)*j)) (e11 (K x z))))
theorem e9814 [Identities X] (x y z : X) : (K ((K x y)*(K x z)) ((K z x)*(K y x))) = (1:X) :=
  (e0 ((K x y)*(K x z)) ((K z x)*(K y x)) (e9813 x y z))
theorem e9815 [Identities X] (x y z : X) : (s (K (T x y) (T z y)) (T z y)) = (s (1:X) ((K z x)*(T z y))) :=
  (Eq.trans (e3464 (T x y) (T z y)) (congrArg (fun j : X => (s (1:X) j)) (e2640 z y x)))
theorem e9816 [Identities X] (x y z : X) : (s (1:X) ((K x y)*(T x z))) = (s (K y x) (T x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T x z))) (e2600 y z x))) (e9815 y z x)))
theorem e9817 [Identities X] (x y z : X) : (s ((K x y)*(T x z)) (T x y)) = (K x z) :=
  (e19 (K x z) (T x y) ((K x y)*(T x z)) (e4925 x z y))
theorem e9818 (x y z : X) : (b (s x ((s y z)*z)) x) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e97 x ((s y z)*z)))) (e17 y z))
theorem e9819 [Identities X] (x y z u : X) : (b (s x ((K y z)*(T y u))) x) = ((K y u)*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x (j*(T y u))) x)) (e9817 y u z))) (e9818 x ((K y u)*(T y z)) (T y u)))
theorem e9820 [Identities X] (x y z : X) : (b (s (K x y) (T y z)) (1:X)) = ((K y z)*(T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e9816 y x z))) (e9819 (1:X) y x z))
theorem e9821 [Identities X] (x y z u : X) : (b ((K x y)*(K x z)) u) = ((K z x)*((K y x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9803 ((K z x)*((K y x)*u)) x z y)) (e6284 z x y x u)))
theorem e9822 [Identities X] (x y : X) : (T x (b x (K x y))) = (b (b x (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2604 y x))) (e5753 x y))
theorem e9823 [Identities X] (x y z : X) : ((b x (K x y))*(T (b (b x (1:X)) (1:X)) z)) = ((T x z)*(b x (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (K x y))*(T j z))) (e9822 x y))) (e99 (b x (K x y)) x z))
theorem e9824 [Identities X] (x y z : X) : ((T x y)*(b x (K x z))) = ((K x z)*(K x y)) :=
  (Eq.trans (e2768 x y (K x z)) (e2722 x y z))
theorem e9825 [Identities X] (x y z : X) : ((b x (K x y))*(T (b (b x (1:X)) (1:X)) z)) = ((K x y)*(K x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9823 x y z))) (e9824 x z y))
theorem e9826 [Identities X] (x y z : X) : (s (x*(T y z)) (T (T y (b y (1:X))) z)) = (x*(K (b (T y z) (1:X)) (T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(T y z)) j)) (Eq.symm (e562 y z)))) (e857 x (T y z)))
theorem e9827 [Identities X] (x y z : X) : (s (x*(T y z)) (T (T y (b y (1:X))) z)) = (x*(K (b y (1:X)) y)) :=
  (Eq.trans (e9826 x y z) (congrArg (fun j : X => (x*j)) (e1121 y z)))
theorem e9828 [Identities X] (x y z : X) : (s (x*(T y z)) (T (b (b y (1:X)) (1:X)) z)) = (x*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(T y z)) (T j z))) (e145 y (1:X)))) (e9827 x y z))
theorem e9829 [Identities X] (x y z : X) : ((x*(K (b y (1:X)) y))*(T (b (b y (1:X)) (1:X)) z)) = (x*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b (b y (1:X)) (1:X)) z))) (e9828 x y z))) (e17 (x*(T y z)) (T (b (b y (1:X)) (1:X)) z)))
theorem e9830 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(y*(T (b (b x (1:X)) (1:X)) z))) = (y*(T x z)) :=
  (Eq.trans (Eq.symm (e1797 y x (T (b (b x (1:X)) (1:X)) z))) (e9829 y x z))
theorem e9831 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*((K x y)*(K x z))) = ((b x (K x y))*(T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e9825 x y z))) (e9830 x (b x (K x y)) z))

end AimBound.Cert
