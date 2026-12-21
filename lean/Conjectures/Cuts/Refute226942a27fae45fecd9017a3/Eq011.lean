import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq010

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:12297. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e6270 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (R (u*(K y x)) (K x y) (K z x))) = (K u ((K z x)*(K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K x y)*(K z x)) (R j (K x y) (K z x)))) (e2795 u x y))) (e6269 x y z u))
theorem e6271 [Identities X] (x y z u : X) : (K ((K x y)*(K z x)) (u*(K y x))) = (K u ((K z x)*(K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K x y)*(K z x)) j)) (e5422 (u*(K y x)) x y z))) (e6270 x y z u))
theorem e6272 (x y z : X) : ((R x y z)*(y*z)) = ((x*y)*(b y (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y j)*(y*z))) (e9 y z))) (e639 x y (y*z)))
theorem e6273 (x y z u : X) : ((x*y)*(b y (y*z))) = (u*(y*z)) → (R x y z) = u :=
  fun h1 => (e18 (R x y z) (y*z) u (Eq.trans (e6272 x y z) h1))
theorem e6274 [Identities X] (x y z u : X) : (R (K x y) (K y z) u) = (K x y) :=
  (e6273 (K x y) (K y z) u (K x y) (e6136 x y z ((K y z)*u)))
theorem e6275 [Identities X] (x y z u : X) : (s ((K x y)*((K y z)*u)) u) = ((K x y)*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*((K y z)*u)) u)) (e6274 x y z u))) (e2090 (K x y) (K y z) u))
theorem e6276 [Identities X] (x y z u : X) : (s ((K x y)*z) ((K u y)*z)) = ((K x y)*(K y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x y)*j) ((K u y)*z))) (e2615 y u z))) (e6275 x y u ((K u y)*z)))
theorem e6277 [Identities X] (x y z u : X) : (s (x*(K y z)) ((K u (T z x))*x)) = ((K y (T z x))*(K (T z x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((K u (T z x))*x))) (e2595 y z x))) (e6276 y (T z x) x u))
theorem e6278 [Identities X] (x y z u : X) : (s (x*(K y z)) (x*(K u z))) = ((K y (T z x))*(K (T z x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(K y z)) j)) (e2595 u z x))) (e6277 x y z u))
theorem e6279 [Identities X] (x y z u : X) : (s (x*(K y z)) (x*(K u z))) = ((K y (T z x))*(K z (T u x))) :=
  (Eq.trans (e6278 x y z u) (congrArg (fun j : X => ((K y (T z x))*j)) (e2562 z x u)))
theorem e6280 [Identities X] (x y z u : X) : ((x*(K y z))*((K z y)*(K u z))) = (x*(K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u z))) (e2474 x y z))) (e4609 (x*(K y z)) z y u)))
theorem e6281 [Identities X] (x y z u : X) : (b (s (x*(K y z)) (x*(K u z))) (1:X)) = (b ((K z u)*(K y z)) (K ((K z u)*(K y z)) (x*(K u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j (x*(K u z))) (1:X))) (e6280 x u z y))) (e2604 (x*(K u z)) ((K z u)*(K y z))))
theorem e6282 [Identities X] (x y z u : X) : (b ((K x (T y z))*(K y (T u z))) (1:X)) = (b ((K y u)*(K x y)) (K ((K y u)*(K x y)) (z*(K u y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e6279 z x y u))) (e6281 z x y u))
theorem e6283 [Identities X] (x y z u : X) : (L x (K y z) (K z u)) = x :=
  (e230 (K z u) (K y z) x x (e6149 z u y x))
theorem e6284 [Identities X] (x y z u w : X) : (L ((K x y)*((K z u)*w)) (K y x) (K u z)) = (b ((K u z)*(K y x)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K y x) (K u z))) (e2524 y x ((K z u)*w)))) (e3731 (K y x) z u w))
theorem e6285 [Identities X] (x y z u : X) : (b ((K x y)*(K z x)) u) = ((K x z)*((K y x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6283 ((K x z)*((K y x)*u)) z x y)) (e6284 x z y x u)))
theorem e6286 [Identities X] (x y z u : X) : (b ((K x y)*(K y z)) u) = ((K y x)*((K z y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e2653 y z x))) (e6285 y z x u))
theorem e6287 [Identities X] (x y z u w : X) : (b ((K x (T y z))*(K y u)) w) = ((K y (T x z))*((K u y)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(K y u)) w)) (e2562 x z y))) (e6286 (T x z) y u w))
theorem e6288 [Identities X] (x y z u : X) : (b ((K x y)*(K z x)) (K ((K x y)*(K z x)) (u*(K y x)))) = ((K x (T z u))*((K (T y u) x)*(1:X))) :=
  (Eq.trans (Eq.symm (e6282 z x u y)) (e6287 z x u (T y u) (1:X)))
theorem e6289 [Identities X] (x y z u : X) : (b ((K x y)*(K z x)) (K ((K x y)*(K z x)) (u*(K y x)))) = ((K x (T z u))*((K y (T x u))*(1:X))) :=
  (Eq.trans (e6288 x y z u) (congrArg (fun j : X => ((K x (T z u))*(j*(1:X)))) (e2562 y u x)))
theorem e6290 [Identities X] (x y z u : X) : (b ((K x y)*(K z x)) (K ((K x y)*(K z x)) (u*(K y x)))) = ((K x (T z u))*(K y (T x u))) :=
  (Eq.trans (e6289 x y z u) (congrArg (fun j : X => ((K x (T z u))*j)) (e11 (K y (T x u)))))
theorem e6291 [Identities X] (x y z u : X) : (b ((K x y)*(K z x)) (K u ((K z x)*(K x y)))) = ((K x (T z u))*(K y (T x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K x y)*(K z x)) j)) (e6271 x y z u))) (e6290 x y z u))
theorem e6292 [Identities X] (x y z u : X) : (b (T ((K x y)*(K z x)) (T u (K x y))) (1:X)) = ((K x (T z u))*(K y (T x u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6194 (K x y) (K z x) u))) (e6291 x y z u))
theorem e6293 [Identities X] (x y z u : X) : (b (T ((K x y)*(K y z)) u) (1:X)) = ((K y (T x u))*(K z (T y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e6192 y z x u))) (e6292 y z x u))
theorem e6294 [Identities X] (x y z : X) : (K (K x y) (K y z)) = (1:X) :=
  (e0 (K x y) (K y z) (e1299 x y z))
theorem e6295 [Identities X] (x y z u : X) : (s (K ((K x y)*(K z x)) u) ((K y x)*(K x z))) = (s (1:X) (T ((K y x)*(K x z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((K y x)*(K x z)))) (Eq.symm (e6266 x y z u)))) (e3464 u ((K y x)*(K x z))))
theorem e6296 [Identities X] (x y z u : X) : (s x ((K y z)*(K z u))) = (x*((K u z)*(K z y))) :=
  (Eq.trans (e6235 x y z u) (congrArg (fun j : X => (x*j)) (e2653 z y u)))
theorem e6297 [Identities X] (x y z u : X) : ((K ((K x y)*(K z x)) u)*((K z x)*(K x y))) = (s (1:X) (T ((K y x)*(K x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6295 x y z u)) (e6296 (K ((K x y)*(K z x)) u) y x z)))
theorem e6298 [Identities X] (x y z u : X) : ((K (K x y) (K y z))*(T ((K y z)*(K x y)) u)) = (s (1:X) (T ((K z y)*(K y x)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6297 y z x u)) (e6211 (K y z) (K x y) u)))
theorem e6299 [Identities X] (x y z u : X) : (s (1:X) (T ((K x y)*(K y z)) u)) = ((1:X)*(T ((K y x)*(K z y)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T ((K y x)*(K z y)) u))) (e6294 z y x))) (e6298 z y x u)))
theorem e6300 [Identities X] (x y z u : X) : (s (1:X) (T ((K x y)*(K y z)) u)) = (T ((K y x)*(K z y)) u) :=
  (Eq.symm (e4773 (T ((K y x)*(K z y)) u) (s (1:X) (T ((K x y)*(K y z)) u)) (Eq.symm (e6299 x y z u))))
theorem e6301 [Identities X] (x y z u : X) : (s (1:X) (T ((K x y)*(K y z)) u)) = (T ((K z y)*(K y x)) u) :=
  (Eq.trans (e6300 x y z u) (congrArg (fun j : X => (T j u)) (e2653 y x z)))
theorem e6302 [Identities X] (x y z u : X) : (s (1:X) (T ((K x y)*(K z x)) u)) = (T ((K y x)*(K x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (T j u))) (Eq.symm (e2653 x y z)))) (e6301 z x y u))
theorem e6303 [Identities X] (x y z u : X) : (b (T ((K x y)*(K y z)) u) (1:X)) = (T ((K y x)*(K z y)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e6302 y x z u))) (e97 (1:X) (T ((K y x)*(K z y)) u)))
theorem e6304 [Identities X] (x y z u : X) : ((K x (T y z))*(K u (T x z))) = (T ((K x y)*(K u x)) z) :=
  (Eq.trans (Eq.symm (e6293 y x u z)) (e6303 y x u z))
theorem e6305 [Identities X] (x y z u w : X) : (L x (K y (T z u)) (K z w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (K z w))) (e2562 y u z))) (e6283 x (T y u) z w))
theorem e6306 [Identities X] (x y z u w : X) : (((K x y)*(K z (T x u)))*w) = ((K x y)*((K z (T x u))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(K z (T x u)))*j)) (e6305 w z x u y))) (e37 (K x y) (K z (T x u)) w))
theorem e6307 [Identities X] (x y z u w : X) : ((K x (T y z))*((K u (T x z))*w)) = ((T ((K x y)*(K u x)) z)*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e6304 x y z u))) (e6306 x (T y z) u z w)))
theorem e6308 [Identities X] (x y z u w v5 : X) : ((T (T x y) z)*((K (z*(R (T x y) u w)) (T x y))*v5)) = ((R (T x y) z (R x u w))*v5) :=
  (Eq.trans (e5559 (T x y) z u w v5) (congrArg (fun j : X => (j*v5)) (e5605 x y z u w)))
theorem e6309 [Identities X] (x y z u w v5 : X) : ((T (T x y) z)*((K (z*(R x u w)) (T x y))*v5)) = ((R (T x y) z (R x u w))*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (T x y) z)*(j*v5))) (e5599 z x y u w y))) (e6308 x y z u w v5))
theorem e6310 [Identities X] (x y z u w v5 : X) : ((T (T x y) z)*(b (T (T x y) (z*(R x u w))) v5)) = ((R (T x y) z (R x u w))*(b (T x y) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (T x y) z)*j)) (e2842 (z*(R x u w)) (T x y) v5))) (e6309 x y z u w (b (T x y) v5)))
theorem e6311 [Identities X] (x y z u : X) : ((K x y)*((K z x)*u)) = ((T x y)*(b (T x z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2523 x z u))) (e2577 x y (b (T x z) u)))
theorem e6312 [Identities X] (x y z u w v5 : X) : ((K (T x y) z)*((K (z*(R x u w)) (T x y))*v5)) = ((R (T x y) z (R x u w))*(b (T x y) v5)) :=
  (Eq.trans (e6311 (T x y) z (z*(R x u w)) v5) (e6310 x y z u w v5))
theorem e6313 [Identities X] (x y z u w v5 : X) : ((K x (T y z))*((K (y*(R x u w)) (T x z))*v5)) = ((R (T x z) y (R x u w))*(b (T x z) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K (y*(R x u w)) (T x z))*v5))) (e2562 x z y))) (e6312 x z y u w v5))
theorem e6314 [Identities X] (x y z u w v5 : X) : ((T ((K x y)*(K (y*(R x z u)) x)) w)*v5) = ((R (T x w) y (R x z u))*(b (T x w) v5)) :=
  (Eq.trans (Eq.symm (e6307 x y w (y*(R x z u)) v5)) (e6313 x y w z u v5))
theorem e6315 [Identities X] (x y z u w v5 : X) : ((R (T x y) z (R x u w))*(b (T x y) v5)) = ((a x z (R x u w))*v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (e6177 x z u w y))) (e6314 x z u w y v5)))
theorem e6316 [Identities X] (x y z u : X) : (L (L x y (T z u)) ((T z u)*y) (K u z)) = (b (z*y) ((K u z)*((T z u)*(y*x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K u z)*((T z u)*(y*x))))) (e5440 u z y))) (e1800 (K u z) (T z u) y x)))
theorem e6317 [Identities X] (x y z u : X) : (L (L x y (T z u)) ((T z u)*y) (K u z)) = (b (z*y) (z*(y*x))) :=
  (Eq.trans (e6316 x y z u) (congrArg (fun j : X => (b (z*y) j)) (e5440 u z (y*x))))
theorem e6318 [Identities X] (x y z u : X) : (L (L x y (T z u)) ((T z u)*y) (K u z)) = (L x y z) :=
  (Eq.symm (Eq.trans (e30 x y z) (Eq.symm (e6317 x y z u))))
theorem e6319 [Identities X] (x y z u w : X) : (L (L x y z) u (K w x)) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e3461 x u w))) (e190 x u (K w x) y z)))
theorem e6320 [Identities X] (x y z : X) : (L x y (T x z)) = (L x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e6318 x y x z)) (e6319 x y (T x z) ((T x z)*y) z)))
theorem e6321 [Identities X] (x y z u : X) : (L (T x y) z (T x u)) = (T (L x z x) y) :=
  (Eq.trans (e41 x y z (T x u)) (congrArg (fun j : X => (T j y)) (e6320 x z u)))
theorem e6322 [Identities X] (x y z u : X) : (L (T x y) z (T x u)) = (L (T x y) z x) :=
  (Eq.symm (Eq.trans (e41 x y z x) (Eq.symm (e6321 x y z u))))
theorem e6323 [Identities X] (x y z u : X) : ((T x y)*(b (L (T x y) z x) u)) = (u*(a (T x y) z (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(b j u))) (e6322 x y z y))) (e5395 (T x y) z u))
theorem e6324 [Identities X] (x y z : X) : (a (T x y) z (T x y)) = (a x z x) :=
  (e2 (1:X) (a x z x) ((T x y)*(b (L (T x y) z x) (1:X))) (a (T x y) z (T x y)) (Eq.symm (e5414 x y z (1:X))) (Eq.symm (e6323 x y z (1:X))))
theorem e6325 [Identities X] (x y z u : X) : (x*(a x y (R x z u))) = (R x y (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5563 x y z u))) (e3 x (R x y (R x z u))))
theorem e6326 [Identities X] (x y z u : X) : (R x y (R x (b x z) u)) = (x*(R (a x y x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e6123 x y z u))) (e6325 x y (b x z) u)))
theorem e6327 [Identities X] (x y z u w : X) : ((T x y)*(R (a (T x y) z (T x y)) u w)) = (R (T x y) z (R x (b (T x y) u) w)) :=
  (Eq.trans (Eq.symm (e6326 (T x y) z u w)) (e5605 x y z (b (T x y) u) w))
theorem e6328 [Identities X] (x y z u w : X) : (R (T x y) z (R x (b (T x y) u) w)) = ((T x y)*(R (a x z x) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(R j u w))) (e6324 x y z))) (e6327 x y z u w)))
theorem e6329 [Identities X] (x y z u w : X) : ((T x y)*(a x z (R x u w))) = (R (T x y) z (R x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e5997 x y z u w))) (e3 (T x y) (R (T x y) z (R x u w))))
theorem e6330 [Identities X] (x y z u w : X) : (R (T x y) z (R x (b x u) w)) = ((T x y)*(R (a x z x) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e6123 x z u w))) (e6329 x y z (b x u) w)))
theorem e6331 [Identities X] (x y z u w : X) : (R (T x y) z (R x (b (T x y) u) w)) = (R (T x y) z (R x (b x u) w)) :=
  (Eq.symm (Eq.trans (e6330 x y z u w) (Eq.symm (e6328 x y z u w))))
theorem e6332 [Identities X] (x y z u w : X) : (((R (T x y) z (T x y))*u)*w) = (((R (T x y) z (R x u w))*u)*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*u)*w)) (e5605 x y z u w))) (e5543 (T x y) z u w)))
theorem e6333 [Identities X] (x y z u w : X) : (((R (T x y) z (T x y))*(b (T x y) u))*w) = (((R (T x y) z (R x (b x u) w))*(b (T x y) u))*w) :=
  (Eq.trans (e6332 x y z (b (T x y) u) w) (congrArg (fun j : X => ((j*(b (T x y) u))*w)) (e6331 x y z u w)))
theorem e6334 [Identities X] (x y z u w : X) : (((R (T x y) z (T x y))*(b (T x y) u))*w) = (((a x z (R x (b x u) w))*u)*w) :=
  (Eq.trans (e6333 x y z u w) (congrArg (fun j : X => (j*w)) (e6315 x y z (b x u) w u)))
theorem e6335 [Identities X] (x y z u w : X) : (((R (T x y) z (T x y))*(b (T x y) u))*w) = (((R (a x z x) u w)*u)*w) :=
  (Eq.trans (e6334 x y z u w) (congrArg (fun j : X => ((j*u)*w)) (e6123 x z u w)))
theorem e6336 [Identities X] (x y z u w : X) : (((R (T x y) z x)*(b (T x y) u))*w) = (((R (a x z x) u w)*u)*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(b (T x y) u))*w)) (e4268 x y z y))) (e6335 x y z u w))
theorem e6337 [Identities X] (x y z u w : X) : (((T x y)*(b (L (T x y) z x) u))*w) = (((R (a x z x) u w)*u)*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e5460 x y z y u))) (e6336 x y z u w))
theorem e6338 [Identities X] (x y z u : X) : (((R (a x y x) z u)*z)*u) = ((z*(a x y x))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e5414 x (1:X) y z))) (e6337 x (1:X) y z u)))
theorem e6339 (x y z : X) : (b ((x*y)*z) (((R x y z)*y)*z)) = (a (R x y z) y z) :=
  (Eq.symm (Eq.trans (e267 (R x y z) y z) (congrArg (fun j : X => (b j (((R x y z)*y)*z))) (e72 x y z))))
theorem e6340 [Identities X] (x y z u : X) : (b (((a x y x)*z)*u) ((z*(a x y x))*u)) = (a (R (a x y x) z u) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (((a x y x)*z)*u) j)) (e6338 x y z u))) (e6339 (a x y x) z u))
theorem e6341 [Identities X] (x y z : X) : (b (((b x (s y z))*x)*z) y) = (K x (b z (b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e2363 x y z)))) (e2825 z x y))
theorem e6342 [Identities X] (x y z : X) : (b (((b x y)*x)*z) (y*z)) = (K x (b z (b x (y*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (((b x j)*x)*z) (y*z))) (e15 y z))) (e6341 x (y*z) z))
theorem e6343 [Identities X] (x y z : X) : (K x (b y (b x ((x*z)*y)))) = (b ((z*x)*y) ((x*z)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((j*x)*y) ((x*z)*y))) (e9 x z))) (e6342 x (x*z) y)))
theorem e6344 [Identities X] (x y z u w : X) : (K x (R (T y (b x z)) u w)) = (K x (T (R y u w) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e55 y (b x z) u w)))) (e3369 x (R y u w) z))
theorem e6345 [Identities X] (x y z u w : X) : (K x (R (T y (b x z)) u w)) = (K x (R (T y z) u w)) :=
  (Eq.trans (e6344 x y z u w) (congrArg (fun j : X => (K x j)) (Eq.symm (e55 y z u w))))
theorem e6346 [Identities X] (x y z u w : X) : (K x (R (T y (x*z)) u w)) = (K x (R (T y z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R (T y j) u w))) (e9 x z))) (e6345 x y (x*z) u w)))
theorem e6347 [Identities X] (x y z : X) : (K x (b (x*y) ((x*z)*y))) = (K x (R (T z (x*y)) x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e901 x y z))) (e2801 x (b (x*y) ((x*z)*y)))))
theorem e6348 [Identities X] (x y z : X) : (K x (b (x*y) ((x*z)*y))) = (K x (R (T z y) x y)) :=
  (Eq.trans (e6347 x y z) (e6346 x z y x y))
theorem e6349 [Identities X] (x y z : X) : (K x (b y (b x ((x*z)*y)))) = (K x (R (T z y) x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6348 x y z)) (e2878 x y ((x*z)*y))))
theorem e6350 [Identities X] (x y z : X) : (b ((x*y)*z) ((y*x)*z)) = (K y (R (T x z) y z)) :=
  (Eq.trans (Eq.symm (e6343 y z x)) (e6349 y z x))
theorem e6351 [Identities X] (x y z : X) : (b ((x*y)*z) ((y*x)*z)) = (K y (T x z)) :=
  (Eq.trans (e6350 x y z) (e4407 y (T x z) z))
theorem e6352 [Identities X] (x y z u : X) : (a (R (a x y x) z u) z u) = (K z (T (a x y x) u)) :=
  (Eq.trans (Eq.symm (e6340 x y z u)) (e6351 (a x y x) z u))
theorem e6353 [Identities X] (x y z u : X) : (a (R (a x y x) z u) z u) = (K z (a x y x)) :=
  (Eq.trans (e6352 x y z u) (congrArg (fun j : X => (K z j)) (e5401 x y u)))
theorem e6354 [Identities X] (x y z : X) : (T x (a y z y)) = x :=
  (e447 (a y z y) x (T x (a y z y)) (e5398 y z (T x (a y z y))))
theorem e6355 [Identities X] (x y z : X) : (K x (a y z y)) = (1:X) :=
  (e0 x (a y z y) (e6354 x y z))
theorem e6356 [Identities X] (x y z u : X) : (a (R (a x y x) z u) z u) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e6353 x y z u))) (e6355 z x y))
theorem e6357 [Identities X] (x y z u : X) : (L x y (R (a z u z) y x)) = x :=
  (e265 (R (a z u z) y x) y x (e6356 z u y x))
theorem e6358 [Identities X] (x y z : X) : (b (x*y) ((K x y)*(y*(x*z)))) = (L (L z x y) (y*x) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K x y)*(y*(x*z))))) (e2881 x y))) (e1800 (K x y) y x z))
theorem e6359 [Identities X] (x y z : X) : (b (x*y) (y*((K x y)*(x*z)))) = (L (L z x y) (y*x) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e3474 x y (x*z)))) (e6358 x y z))
theorem e6360 [Identities X] (x y z : X) : (L (L x y z) (z*y) (K y z)) = (b (y*z) (z*((T y z)*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (y*z) (z*j))) (e2577 y z x))) (e6359 y z x)))
theorem e6361 [Identities X] (x y z : X) : (L (L x y z) (z*y) (K y z)) = (L x (T y z) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e6360 x y z))) (e4679 y z x))
theorem e6362 [Identities X] (x y z : X) : (L x (T y z) z) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e5141 (L x y z) z y)) (e6361 x y z)))
theorem e6363 [Identities X] (x y z : X) : ((x*y)*(L z x y)) = (y*((T x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e6362 z x y))) (e494 x y z))
theorem e6364 [Identities X] (x y z : X) : (s (x*((T y x)*z)) (L z y x)) = (y*x) :=
  (e19 (y*x) (L z y x) (x*((T y x)*z)) (e6363 y x z))
theorem e6365 [Identities X] (x y z u : X) : (s ((R (a x y x) z u)*((T z (R (a x y x) z u))*u)) u) = (z*(R (a x y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R (a x y x) z u)*((T z (R (a x y x) z u))*u)) j)) (e6357 u z x y))) (e6364 (R (a x y x) z u) z u))
theorem e6366 [Identities X] (x y z u : X) : (s ((R (a x y x) z u)*(z*u)) u) = (z*(R (a x y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R (a x y x) z u)*(j*u)) u)) (e5403 z x y z u))) (e6365 x y z u))
theorem e6367 [Identities X] (x y z u : X) : (x*(R (a y z y) x u)) = ((a y z y)*x) :=
  (Eq.trans (Eq.symm (e6366 y z x u)) (e2090 (a y z y) x u))
theorem e6368 [Identities X] (x y z u : X) : (R (a x y x) z u) = (a x y x) :=
  (e2 z (a x y x) ((a x y x)*z) (R (a x y x) z u) (Eq.symm (e5398 x y z)) (e6367 z x y u))
theorem e6369 [Identities X] (x y z u : X) : (a x y (R x z u)) = (a x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e6368 x y (x*z) u)) (e6122 x y z u)))
theorem e6370 [Identities X] (x y z u : X) : (a x (b (R x y z) u) (R x y z)) = (a x (b x u) (R x y z)) :=
  (Eq.trans (Eq.symm (e6105 x y z (b (R x y z) u))) (e6038 x y z u))
theorem e6371 [Identities X] (x y z u w v5 : X) : (a x (s y (R x z u)) (R x w v5)) = (a x (b (R x z u) y) (R x w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (R x w v5))) (e43 y (R x z u)))) (e5567 x (s y (R x z u)) z u w v5)))
theorem e6372 [Identities X] (x y z : X) : (((K x y)*(K y z))*(K y x)) = (K y z) :=
  (e16 (K y z) (K x y) ((K x y)*(K y z)) (((K x y)*(K y z))*(K y x)) (e2653 y z x) (e2474 ((K x y)*(K y z)) y x))
theorem e6373 [Identities X] (x y z u : X) : ((a x y (R x z u))*(K x (y*(R x z u)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (y*(R x z u))))) (e5564 y x z u))) (e6372 (y*(R x z u)) x y))
theorem e6374 [Identities X] (x y z u : X) : ((a x (s y (R x z u)) (R x z u))*(K x y)) = (K x (s y (R x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x (s y (R x z u)) (R x z u))*(K x j))) (e17 y (R x z u)))) (e6373 x (s y (R x z u)) z u))
theorem e6375 [Identities X] (x y z u : X) : ((a x (b (R x y z) u) (R x y z))*(K x u)) = (K x (s u (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x u))) (e6371 x u y z y z))) (e6374 x u y z))
theorem e6376 [Identities X] (x y z u : X) : (K x (s y (R x z u))) = (K x (b (R x z u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e43 y (R x z u)))) (e5546 x (s y (R x z u)) z u)))
theorem e6377 [Identities X] (x y z u : X) : ((a x (b (R x y z) u) (R x y z))*(K x u)) = (K x (b (R x y z) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6375 x y z u))) (e6376 x u y z))
theorem e6378 [Identities X] (x y z u : X) : ((a x (b x y) (R x z u))*(K x y)) = (K x (b (R x z u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e6370 x z u y))) (e6377 x z u y))
theorem e6379 [Identities X] (x y z u w : X) : (s (L (x*(K (b y (b x z)) x)) u w) (L x u w)) = (K (b (y*x) z) (L x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L (x*j) u w) (L x u w))) (e3011 y x z))) (e3133 x (b (y*x) z) u w))
theorem e6380 [Identities X] (x y z u w : X) : (K (b (x*y) z) (L y u w)) = (K (b x (b y z)) (L y u w)) :=
  (Eq.trans (Eq.symm (e6379 y x z u w)) (e3133 y (b x (b y z)) u w))
theorem e6381 [Identities X] (x y z u w : X) : (K x (K y (L z (u*y) w))) = (K x (K z (L y u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2490 z y u w))) (e4875 x z y (u*y) w)))
theorem e6382 [Identities X] (x y z u w : X) : (K x (K (b (y*z) (b u w)) (L z y u))) = (K x (K z (b (u*(y*z)) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K z j))) (e212 (y*z) u w))) (e6381 x z (b (y*z) (b u w)) y u)))
theorem e6383 [Identities X] (x y z u w : X) : (K x (K (b y (b z (b u w))) (L z y u))) = (K x (K z (b (u*(y*z)) w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6380 y z (b u w) y u))) (e6382 x y z u w))
theorem e6384 [Identities X] (x y z : X) : ((K x (s (b y z) (b y (1:X))))*(b y (T z x))) = (b y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s (b y z) (b y (1:X))))*j)) (e466 y z x))) (e3938 x (b y z) (b y (1:X))))
theorem e6385 [Identities X] (x y z u : X) : (b (L (T x y) z u) (L x z u)) = (K y (L x z u)) :=
  (Eq.symm (Eq.trans (e2347 y (L x z u)) (congrArg (fun j : X => (b j (L x z u))) (Eq.symm (e41 x y z u)))))
theorem e6386 [Identities X] (x y z u w v5 v6 : X) : (K (x*(K (L y z u) w)) (L y v5 v6)) = (b (L (T y x) v5 v6) (L y v5 v6)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j v5 v6) (L y v5 v6))) (e3878 y x z u w))) (e6385 y (x*(K (L y z u) w)) v5 v6)))
theorem e6387 [Identities X] (x y z u w v5 v6 : X) : (K (x*(K (L y z u) w)) (L y v5 v6)) = (K x (L y v5 v6)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6386 x y z u w v5 v6))) (e6385 y x v5 v6))
theorem e6388 [Identities X] (x y z u w v5 v6 : X) : (K ((K (L x y z) u)*w) (L x v5 v6)) = (K w (L x v5 v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (L x v5 v6))) (e2557 w (L x y z) u))) (e6387 w x y z (T u w) v5 v6))
theorem e6389 [Identities X] (x y z u w : X) : (K ((K x y)*z) (L x u w)) = (K z (L x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K j y)*z) (L x u w))) (e2343 x (1:X)))) (e6388 x (1:X) (1:X) y z u w))
theorem e6390 [Identities X] (x y z u w : X) : (K (b x (T y z)) (L z u w)) = (K (b x y) (L z u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (L z u w))) (e6384 z x y))) (e6389 z (s (b x y) (b x (1:X))) (b x (T y z)) u w)))
theorem e6391 [Identities X] (x y z u w : X) : (K (b x (s y z)) (L z u w)) = (K (b x (b z y)) (L z u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) (L z u w))) (e43 y z))) (e6390 x (s y z) z u w)))
theorem e6392 [Identities X] (x y z u w : X) : (K (L (K x y) z u) w) = (K y (K w (L x z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4872 x y w z u)) (e5091 x y w z u)))
theorem e6393 [Identities X] (x y z u : X) : (K x (K y (b z (u*x)))) = (K x (K y (b z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4230 x y z u))) (e4233 x y u z))
theorem e6394 [Identities X] (x y z u : X) : (T (K x y) (b (b z (u*x)) (1:X))) = ((K x y)*(K x (K y (b z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e6393 x y z u))) (e5084 x y (b z (u*x)))))
theorem e6395 [Identities X] (x y z u : X) : (T (K x y) (b (b z (u*x)) (1:X))) = (T (K x y) (b z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6394 x y z u))) (e2584 x y (b z u)))
theorem e6396 [Identities X] (x y z u : X) : (T (K x y) (b z (u*x))) = (T (K x y) (b z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6395 x y z u)) (e5085 x y (b z (u*x)))))
theorem e6397 [Identities X] (x y z u : X) : (T (K x y) (b z (s u x))) = (T (K x y) (b z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) (b z j))) (e17 u x))) (e6396 x y z (s u x))))
theorem e6398 [Identities X] (x y z u w v5 : X) : (b (L (K x y) z u) (L (T (K x y) (b w v5)) z u)) = (K (L (K x y) z u) (b w (s v5 x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (K x y) z u) (L j z u))) (e6397 x y w v5))) (e3538 (K x y) z u (b w (s v5 x))))
theorem e6399 [Identities X] (x y z u w v5 : X) : (K (L (K x y) z u) (b w (s v5 x))) = (K (L (K x y) z u) (b w v5)) :=
  (Eq.trans (Eq.symm (e6398 x y z u w v5)) (e3538 (K x y) z u (b w v5)))
theorem e6400 [Identities X] (x y z u w v5 : X) : (K (L (K x y) z u) (b w (s v5 x))) = (K y (K (b w v5) (L x z u))) :=
  (Eq.trans (e6399 x y z u w v5) (e6392 x y z u (b w v5)))
theorem e6401 [Identities X] (x y z u w v5 : X) : (K x (K (b y (s z u)) (L u w v5))) = (K x (K (b y z) (L u w v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6400 u x w v5 y z)) (e6392 u x w v5 (b y (s z u)))))
theorem e6402 [Identities X] (x y z u w v5 : X) : (K x (K (b y (b z u)) (L z w v5))) = (K x (K (b y u) (L z w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6391 y u z w v5))) (e6401 x y u z w v5))
theorem e6403 [Identities X] (x y z u w : X) : (K x (K (b y (b z u)) (L w y z))) = (K x (K w (b (z*(y*w)) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6383 x y w z u)) (e6402 x y w (b z u) y z)))
theorem e6404 [Identities X] (x y z u w : X) : (K x (K (b y (b z u)) (L w y z))) = (K w (K x (b (z*y) u))) :=
  (Eq.trans (e5097 x (b y (b z u)) w y z) (congrArg (fun j : X => (K w (K x j))) (e212 y z u)))
theorem e6405 [Identities X] (x y z u w : X) : (K x (K y (b (z*(u*y)) w))) = (K y (K x (b (z*u) w))) :=
  (Eq.trans (Eq.symm (e6403 x u z w y)) (e6404 x u z w y))
theorem e6406 [Identities X] (x y z u w : X) : (K x (K y (b (z*(u*x)) w))) = (K x (K y (b (z*u) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6405 y x z u w)) (e2620 y x (b (z*(u*x)) w))))
theorem e6407 [Identities X] (x y z : X) : ((K (b (s x (x*y)) (1:X)) z)*(x*y)) = (x*(T y z)) :=
  (Eq.trans (e2830 x (x*y) z) (congrArg (fun j : X => (x*(T j z))) (e9 x y)))
theorem e6408 [Identities X] (x y z u : X) : (K (b x ((K y z)*u)) z) = (K (b x u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) z)) (e2615 z y u))) (e3733 x z y ((K y z)*u))))
theorem e6409 [Identities X] (x y z u : X) : (K (b x (y*(T z u))) u) = (K (b x (y*z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) u)) (e6407 y z u))) (e6408 x (b (s y (y*z)) (1:X)) u (y*z)))
theorem e6410 [Identities X] (x y z : X) : (K (b (x*(y*z)) ((x*z)*y)) z) = (K (a x z (T y z)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e3688 x y z))) (e6409 (x*(y*z)) (x*z) y z)))
theorem e6411 [Identities X] (x y z u : X) : (K (b (x*(y*z)) ((x*z)*y)) (K z u)) = (K (K (a x z (T y z)) z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e6410 x y z))) (e2589 (b (x*(y*z)) ((x*z)*y)) z u)))
theorem e6412 [Identities X] (x y z u : X) : (K (b (x*(y*z)) ((x*z)*y)) (K z u)) = (K z (K u (a x z (T y z)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6411 x y z u))) (e2588 (a x z (T y z)) z u))
theorem e6413 [Identities X] (x y z u : X) : (K x (K y (b (z*(u*x)) ((z*x)*u)))) = (K x (K y (a z x (T u x)))) :=
  (Eq.trans (e2590 x y (b (z*(u*x)) ((z*x)*u))) (e6412 z u x y))
theorem e6414 [Identities X] (x y z u : X) : (K x (K y (a z x (T u x)))) = (K x (K y (b (z*u) ((z*x)*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6406 x y z u ((z*x)*u))) (e6413 x y z u)))
theorem e6415 [Identities X] (x y z u : X) : (K (T x y) (R (T z (y*u)) y u)) = (K x (b (y*u) ((y*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) j)) (e901 y u z))) (e2600 x y (b (y*u) ((y*z)*u))))
theorem e6416 [Identities X] (x y z u : X) : (K x (K y (b (z*u) ((z*x)*u)))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6415 y z x u))) (e5587 x (T y z) (z*u) z u))
theorem e6417 [Identities X] (x y z u : X) : (K x (K y (a z x (T u x)))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e6414 x y z u))) (e6416 x y z u))
theorem e6418 [Identities X] (x y z u : X) : (K x (K y (a z x u))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (a z x j)))) (e53 x u))) (e6417 x y z (s (x*u) x)))
theorem e6419 [Identities X] (x y z u : X) : (T (a x y z) (K u y)) = ((a x y z)*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (e6418 y u x z))) (e2621 (a x y z) y u)))
theorem e6420 [Identities X] (x y z u : X) : (T (a x y z) (K u y)) = (a x y z) :=
  (Eq.symm (e111 (a x y z) (T (a x y z) (K u y)) (Eq.symm (e6419 x y z u))))
theorem e6421 [Identities X] (x y z : X) : (T x (K y (b y z))) = (T x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K y j))) (e3 y z))) (e2685 x y (b y z))))
theorem e6422 [Identities X] (x y z u : X) : (T (a x (b y z) u) (K y z)) = (a x (b y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e6420 x (b y z) u y)) (e6421 (a x (b y z) u) y z)))
theorem e6423 [Identities X] (x y z u : X) : ((a x (b y z) u)*(K y z)) = ((K y z)*(a x (b y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y z)*j)) (e6422 x y z u))) (e23 (K y z) (a x (b y z) u))))
theorem e6424 [Identities X] (x y z u : X) : ((K x y)*(a x (b x y) (R x z u))) = (K x (b (R x z u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6378 x y z u)) (e6423 x x y (R x z u))))
theorem e6425 [Identities X] (x y z u : X) : (K x (b (R x y z) u)) = ((K x u)*(a x (b x u) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x u)*j)) (e6369 x (b x u) y z))) (e6424 x u y z)))
theorem e6426 [Identities X] (x y : X) : ((K x y)*(a x (b x y) x)) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(a x (b x y) x))) (e3 x y))) (e5336 x (b x y)))
theorem e6427 [Identities X] (x y z u : X) : (K x (b (R x y z) u)) = (K x (b x u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6425 x y z u))) (e6426 x u))
theorem e6428 [Identities X] (x y z : X) : (K x (s (y*x) z)) = (K x (b (s z y) x)) :=
  (Eq.trans (e4525 x y z) (e5004 x y z))
theorem e6429 [Identities X] (x y z : X) : (K x (T (b y (z*x)) z)) = (K x (s (z*x) y)) :=
  (e16 (K x (s (z*x) y)) (z*x) ((z*x)*(K x (b y (z*x)))) (K x (T (b y (z*x)) z)) (e2836 x (z*x) y) (e3364 x (b y (z*x)) z))
theorem e6430 [Identities X] (x y z : X) : (K x (T (b y (z*x)) z)) = (K x (b (s y z) x)) :=
  (Eq.trans (e6429 x y z) (e6428 x z y))
theorem e6431 [Identities X] (x y z : X) : (K x (T (b (b y z) x) y)) = (K x (b (s z y) x)) :=
  (Eq.trans (e4228 x y z y) (e6430 x z y))
theorem e6432 [Identities X] (x y z : X) : (K x (b (s (y*z) y) x)) = (K x (T (b z x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b j x) y))) (e9 y z))) (e6431 x y (y*z))))
theorem e6433 [Identities X] (x y z : X) : (K x (T (b y x) (b y z))) = (K x (b (s z (s z y)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (e2255 y z))) (e6432 x (b y z) y)))
theorem e6434 [Identities X] (x y z : X) : (K x (T (b y x) (z*y))) = (K x (T (b y x) z)) :=
  (Eq.trans (Eq.symm (e3893 x y x z)) (e3365 x (b y x) z))
theorem e6435 [Identities X] (x y z : X) : (K x (T (b y x) (s z y))) = (K x (T (b y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b y x) j))) (e17 z y))) (e6434 x y (s z y))))
theorem e6436 [Identities X] (x y z : X) : (T (b x y) (T z y)) = (T (b x y) (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x y) (T z j))) (e165 y x))) (e3485 (b x y) z y)))
theorem e6437 [Identities X] (x y z : X) : (K x (T (b y x) (T z y))) = (K x (T (b y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6436 y x z))) (e4748 x (b y x) z))
theorem e6438 [Identities X] (x y z : X) : (K x (T (b y x) (s z y))) = (K x (T (b y x) (b y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b y x) j))) (e43 z y))) (e6437 x y (s z y))))
theorem e6439 [Identities X] (x y z : X) : (K x (T (b y x) (b y z))) = (K x (T (b y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6435 x y z)) (e6438 x y z)))
theorem e6440 [Identities X] (x y z : X) : (K x (b (s y (s y z)) x)) = (K x (T (b z x) y)) :=
  (Eq.trans (Eq.symm (e6433 x z y)) (e6439 x z y))
theorem e6441 [Identities X] (x y z : X) : (K x (T (b y x) (x*z))) = (K x (s (s (x*z) y) z)) :=
  (Eq.trans (Eq.symm (e6440 x (x*z) y)) (e5005 x z (s (x*z) y)))
theorem e6442 [Identities X] (x y z : X) : (K x (s (s (x*y) z) y)) = (K x (T (b z x) y)) :=
  (Eq.trans (Eq.symm (e6441 x z y)) (e3370 x (b z x) y))
theorem e6443 [Identities X] (x y z u w : X) : (K x (b (T (R x y z) u) w)) = (K x (b (R x y z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2842 u (R x y z) w))) (e3976 x u y z (b (R x y z) w)))
theorem e6444 [Identities X] (x y z u w : X) : (K x (b (R (T x y) z u) w)) = (K x (b (R x z u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (Eq.symm (e55 x y z u)))) (e6443 x z u y w))
theorem e6445 [Identities X] (x y z : X) : (K (T x y) (s z y)) = (K x (b y z)) :=
  (Eq.trans (e2562 x y (s z y)) (congrArg (fun j : X => (K x j)) (e43 z y)))
theorem e6446 [Identities X] (x y z u w : X) : (K x (s y (R (T x z) u w))) = (K x (b (R (T x z) u w) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (s y (R (T x z) u w)))) (e5012 x z u w))) (e6445 x (R (T x z) u w) y))
theorem e6447 [Identities X] (x y z u w : X) : (K x (s y (R (T x z) u w))) = (K x (b (R x u w) y)) :=
  (Eq.trans (e6446 x y z u w) (e6444 x z u w y))
theorem e6448 [Identities X] (x y z u w : X) : (K x (b (R x y z) (s (x*(R (T x u) y z)) w))) = (K x (T (b w x) (R (T x u) y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6442 x (R (T x u) y z) w)) (e6447 x (s (x*(R (T x u) y z)) w) u y z)))
theorem e6449 [Identities X] (x y z u w : X) : (K x (b (R x y z) (s (x*(R (T x u) y z)) w))) = (K x (b w x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6448 x y z u w))) (e5013 x (b w x) u y z))
theorem e6450 [Identities X] (x y z u w : X) : (K x (b x (s (x*(R (T x y) z u)) w))) = (K x (b w x)) :=
  (Eq.trans (Eq.symm (e6427 x z u (s (x*(R (T x y) z u)) w))) (e6449 x z u y w))
theorem e6451 [Identities X] (x y z : X) : (K x (s (b x y) z)) = (K x (b x (s y z))) :=
  (Eq.trans (e4529 x y z) (e5501 x y z))
theorem e6452 [Identities X] (x y z : X) : (K x (b x (s (x*y) z))) = (K x (s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j z))) (e9 x y))) (e6451 x (x*y) z)))
theorem e6453 [Identities X] (x y z u w : X) : (K x (s (R (T x y) z u) w)) = (K x (b w x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6450 x y z u w)) (e6452 x (R (T x y) z u) w)))
theorem e6454 [Identities X] (x y z u w v5 : X) : ((K x y)*((R (T y z) u w)*((K (T y z) (T x z))*v5))) = ((R (T y z) u w)*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((R (T y z) u w)*((K (T y z) (T x z))*v5)))) (e2600 x z y))) (e5445 (T x z) (T y z) u w v5))
theorem e6455 [Identities X] (x y z u w v5 : X) : ((K x y)*((R (T y z) u w)*((K y x)*v5))) = ((R (T y z) u w)*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((R (T y z) u w)*(j*v5)))) (e2600 y z x))) (e6454 x y z u w v5))
theorem e6456 [Identities X] (x y z : X) : (x*(K (T x y) (T z y))) = (T x z) :=
  (Eq.symm (Eq.trans (e2349 x z) (congrArg (fun j : X => (x*j)) (Eq.symm (e2600 x y z)))))
theorem e6457 [Identities X] (x y z : X) : ((K x y)*(T (T y x) z)) = (y*(K (T y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (Eq.symm (e2348 (T y x) z)))) (e2523 y x (T (T y x) z))))
theorem e6458 [Identities X] (x y z u : X) : (x*(T (T (T y x) z) u)) = ((T (T y z) u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T j u))) (e63 y z x))) (e99 x (T y z) u))
theorem e6459 [Identities X] (x y z u : X) : ((T (T x y) z)*(K u x)) = ((K u x)*(T (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K u x)*(T (T j y) z))) (e1070 x u))) (e6458 (K u x) x y z)))
theorem e6460 [Identities X] (x y z : X) : ((T (T x y) z)*(K y x)) = (x*(K (T x y) z)) :=
  (Eq.trans (e6459 x y z y) (e6457 y x z))
theorem e6461 [Identities X] (x y z u : X) : (b (K x y) (T (T x z) u)) = ((T (T x z) u)*(K y x)) :=
  (Eq.symm (Eq.trans (e6459 x z u y) (Eq.symm (e2524 x y (T (T x z) u)))))
theorem e6462 [Identities X] (x y z : X) : (T (K x y) (T x z)) = (K x y) :=
  (e25 (T x z) (K x y) (K x y) (e2567 x z y))
theorem e6463 (x y z : X) : (s ((x*y)*z) ((T x y)*z)) = (R y (T x y) z) :=
  (Eq.symm (Eq.trans (e48 y (T x y) z) (congrArg (fun j : X => (s (j*z) ((T x y)*z))) (e23 y x))))
theorem e6464 [Identities X] (x y z u : X) : (s ((T (T x y) (T z y))*u) ((T (K x y) (T x z))*u)) = (R (T x z) (T (K x y) (T x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*u) ((T (K x y) (T x z))*u))) (Eq.symm (e4927 x y z)))) (e6463 (K x y) (T x z) u))
theorem e6465 [Identities X] (x y z u : X) : (R (T x y) (T (K x z) (T x y)) u) = (s ((T (T x z) (T y z))*u) ((K x z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((T (T x z) (T y z))*u) (j*u))) (e6462 x z y))) (e6464 x z y u)))
theorem e6466 [Identities X] (x y z u : X) : (s ((T (T x y) (T z y))*u) ((K x y)*u)) = (R (T x z) (K x y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T x z) j u)) (e6462 x y z))) (e6465 x z y u)))
theorem e6467 [Identities X] (x y z u w v5 : X) : (((K x y)*z)*(R (b ((K x y)*z) ((T (T x y) (T u y))*z)) w v5)) = ((R (R (T x u) (K x y) z) w v5)*((K x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j w v5)*((K x y)*z))) (e6466 x y u z))) (e546 ((T (T x y) (T u y))*z) ((K x y)*z) w v5)))
theorem e6468 [Identities X] (x y z u w v5 : X) : (((K x y)*z)*(R (b ((K x y)*z) ((T (T x y) (T u y))*z)) w v5)) = (((R (T x u) w v5)*(K x y))*z) :=
  (Eq.trans (Eq.symm (Eq.symm (e6467 x y z u w v5))) (e921 (T x u) (K x y) z w v5))
theorem e6469 [Identities X] (x y z u w v5 : X) : (((K x y)*(R (b (K x y) (T (T x y) (T z y))) u w))*v5) = (((R (T x z) u w)*(K x y))*v5) :=
  (Eq.symm (Eq.trans (Eq.symm (e6468 x y v5 z u w)) (e924 (K x y) v5 (T (T x y) (T z y)) u w)))
theorem e6470 [Identities X] (x y z u w v5 : X) : (((K x y)*(R ((T (T x y) (T z y))*(K y x)) u w))*v5) = (((R (T x z) u w)*(K x y))*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(R j u w))*v5)) (e6461 x y y (T z y)))) (e6469 x y z u w v5))
theorem e6471 [Identities X] (x y z u w v5 : X) : (((K x y)*(R (x*(K (T x y) (T z y))) u w))*v5) = (((R (T x z) u w)*(K x y))*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(R j u w))*v5)) (e6460 x y (T z y)))) (e6470 x y z u w v5))
theorem e6472 [Identities X] (x y z u w v5 : X) : (((R (T x y) z u)*(K x w))*v5) = (((K x w)*(R (T x y) z u))*v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x w)*(R j z u))*v5)) (e6456 x w y))) (e6471 x w y z u v5)))
theorem e6473 [Identities X] (x y z u : X) : (R (T x y) (K x z) u) = (T x y) :=
  (Eq.trans (e55 x y (K x z) u) (congrArg (fun j : X => (T j y)) (e1938 x z u)))
theorem e6474 [Identities X] (x y z u w v5 : X) : (((R (T x y) z u)*(K x w))*v5) = ((R (T x y) z u)*((K x w)*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j z u)*((K x w)*v5))) (e6473 x y w v5))) (e921 (T x y) (K x w) v5 z u)))
theorem e6475 [Identities X] (x y z u w v5 : X) : (((K x y)*(R (T x z) u w))*v5) = ((R (T x z) u w)*((K x y)*v5)) :=
  (Eq.trans (Eq.symm (e6472 x z u w y v5)) (e6474 x z u w y v5))
theorem e6476 [Identities X] (x y z : X) : (R x y z) = (s (b x ((x*y)*z)) (b x (y*z))) :=
  (Eq.symm (e19 (R x y z) (b x (y*z)) (b x ((x*y)*z)) (e1356 x y z)))
theorem e6477 [Identities X] (x y z u w v5 : X) : (s (b (K x y) ((R (T x z) u w)*((K x y)*v5))) (b (K x y) ((R (T x z) u w)*v5))) = (R (K x y) (R (T x z) u w) v5) :=
  (Eq.symm (Eq.trans (e6476 (K x y) (R (T x z) u w) v5) (congrArg (fun j : X => (s (b (K x y) j) (b (K x y) ((R (T x z) u w)*v5)))) (e6475 x y z u w v5))))
theorem e6478 [Identities X] (x y z u w v5 : X) : (s ((K x y)*((R (T y z) u w)*((K y x)*v5))) (b (K y x) ((R (T y z) u w)*v5))) = (R (K y x) (R (T y z) u w) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (K y x) ((R (T y z) u w)*v5)))) (e2524 y x ((R (T y z) u w)*((K y x)*v5))))) (e6477 y x z u w v5))
theorem e6479 [Identities X] (x y z u w v5 : X) : (s ((R (T x y) z u)*w) (b (K x v5) ((R (T x y) z u)*w))) = (R (K x v5) (R (T x y) z u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (K x v5) ((R (T x y) z u)*w)))) (e6455 v5 x y z u w))) (e6478 v5 x y z u w))
theorem e6480 [Identities X] (x y z u w v5 : X) : (R (K x y) (R (T x z) u w) v5) = (K x y) :=
  (Eq.trans (Eq.symm (e6479 x z u w v5 y)) (e165 ((R (T x z) u w)*v5) (K x y)))
theorem e6481 [Identities X] (x y z : X) : (R (K x (s y z)) y (b z (1:X))) = (K x (y*(b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1773 z y (1:X)))) (e3155 x z y y (b z (1:X)))))
theorem e6482 [Identities X] (x y z u w : X) : (K x ((R (T x y) z u)*(b w (1:X)))) = (K x (s (R (T x y) z u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6480 x (s (R (T x y) z u) w) y z u (b w (1:X)))) (e6481 x (R (T x y) z u) w)))
theorem e6483 [Identities X] (x y z u w : X) : (K x (s (R (T x y) z u) w)) = (K x (b w (R (T x y) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (s (R (T x y) z u) w))) (e5012 x y z u))) (e4755 x (R (T x y) z u) w))
theorem e6484 [Identities X] (x y z u w : X) : (K x ((R (T x y) z u)*(b w (1:X)))) = (K x (b w (R (T x y) z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6482 x y z u w))) (e6483 x y z u w))
theorem e6485 [Identities X] (x y z u w : X) : (K x (b (R x y z) ((R x y z)*((T (R x y z) u)*w)))) = (K x ((R x y z)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1175 (R x y z) u w))) (e6443 x y z u ((R x y z)*((T (R x y z) u)*w)))))
theorem e6486 [Identities X] (x y z u w : X) : (K x (b (R x y z) ((R x y z)*((R (T x u) y z)*w)))) = (K x ((R x y z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (R x y z) ((R x y z)*(j*w))))) (Eq.symm (e55 x u y z)))) (e6485 x y z u w))
theorem e6487 [Identities X] (x y z u w : X) : (K x ((R (T x y) z u)*w)) = (K x ((R x z u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e9 (R x z u) ((R (T x y) z u)*w)))) (e6486 x z u y w))
theorem e6488 [Identities X] (x y z u w : X) : (K x (b y (R (T x z) u w))) = (K x ((R x u w)*(b y (1:X)))) :=
  (Eq.trans (Eq.symm (e6484 x z u w y)) (e6487 x z u w (b y (1:X))))
theorem e6489 [Identities X] (x y z u : X) : (K x ((R x y z)*(b u (1:X)))) = (K x (b u (R x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b u (R j y z)))) (e14 x))) (e6488 x u x y z)))
theorem e6490 [Identities X] (x y z u w : X) : (K x (b y (R (T x z) u w))) = (K x (b y (R x u w))) :=
  (Eq.trans (e6488 x y z u w) (e6489 x u w y))
theorem e6491 [Identities X] (x y z u w : X) : (K x (s (R (T x y) z u) w)) = (K x (b w (R x z u))) :=
  (Eq.trans (e6483 x y z u w) (e6490 x w y z u))
theorem e6492 [Identities X] (x y z u : X) : (K x (b y (R x z u))) = (K x (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6453 x (1:X) z u y)) (e6491 x (1:X) z u y)))
theorem e6493 [Identities X] (x y z u : X) : (b ((R x y z)*(b x u)) ((R x y z)*u)) = (T x ((R x y z)*(b x u))) :=
  (Eq.symm (Eq.trans (e13 x ((R x y z)*(b x u))) (congrArg (fun j : X => (b ((R x y z)*(b x u)) j)) (e6107 x y z u))))
theorem e6494 [Identities X] (x y z u : X) : (K (b (b x y) z) (b u (x*z))) = (K (b y (x*z)) (b (b x u) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3136 x y z (b (b x u) z))) (e2897 (b (b x y) z) x u z)))
theorem e6495 [Identities X] (x y z u w : X) : (K (b (b (R x y z) ((R x y z)*(b x u))) u) (b w ((R x y z)*u))) = (K (T x ((R x y z)*(b x u))) (b (b (R x y z) w) u)) :=
  (Eq.trans (e6494 (R x y z) ((R x y z)*(b x u)) u w) (congrArg (fun j : X => (K j (b (b (R x y z) w) u))) (e6493 x y z u)))
theorem e6496 [Identities X] (x y z u w : X) : (K (T x ((R x y z)*(b x u))) (b (b (R x y z) w) u)) = (K (b (b x u) u) (b w ((R x y z)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) (b w ((R x y z)*u)))) (e9 (R x y z) (b x u)))) (e6495 x y z u w)))
theorem e6497 [Identities X] (x y z : X) : (K (b (b x y) y) z) = (K x (T z y)) :=
  (Eq.trans (e2520 x y z) (Eq.symm (e2558 x z y)))
theorem e6498 [Identities X] (x y z u w : X) : (K (T x ((R x y z)*(b x u))) (b (b (R x y z) w) u)) = (K x (T (b w ((R x y z)*u)) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6496 x y z u w))) (e6497 x u (b w ((R x y z)*u))))
theorem e6499 [Identities X] (x y z u w : X) : (K x (T (b y ((R x z u)*w)) w)) = (K x (s ((R x z u)*w) y)) :=
  (Eq.trans (Eq.symm (e3996 x (b y ((R x z u)*w)) z u w)) (e5183 x y ((R x z u)*w)))
theorem e6500 [Identities X] (x y z u w : X) : (K (T x ((R x y z)*(b x u))) (b (b (R x y z) w) u)) = (K x (s ((R x y z)*u) w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6498 x y z u w))) (e6499 x w y z u))
theorem e6501 [Identities X] (x y z u w : X) : (K x (T (b (b (R x y z) u) w) ((R x y z)*(b x w)))) = (K x (s ((R x y z)*w) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6500 x y z w u)) (e2562 x ((R x y z)*(b x w)) (b (b (R x y z) u) w))))
theorem e6502 [Identities X] (x y z u : X) : (K x (T y (z*(u*x)))) = (K x (T y (z*(x*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e2796 z u x))) (e4976 x y (z*(u*x)) (L u x z))))
theorem e6503 [Identities X] (x y z u : X) : (K x (T y (z*(x*u)))) = (K x (T y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2987 x y z u)) (e6502 x y z u)))
theorem e6504 [Identities X] (x y z u : X) : (K x (T y (z*(b x u)))) = (K x (T y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (z*j)))) (e3 x u))) (e6503 x y z (b x u))))
theorem e6505 [Identities X] (x y z u w : X) : (K x (T (b (b (R x y z) u) w) ((R x y z)*w))) = (K x (s ((R x y z)*w) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6501 x y z u w)) (e6504 x (b (b (R x y z) u) w) (R x y z) w)))
theorem e6506 [Identities X] (x y z u w : X) : (K x (T (b (b (R x y z) u) w) w)) = (K x (s ((R x y z)*w) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6505 x y z u w)) (e3996 x (b (b (R x y z) u) w) y z w)))
theorem e6507 [Identities X] (x y z u w : X) : (K x (s ((R x y z)*u) w)) = (K x (s u (b (R x y z) w))) :=
  (Eq.trans (Eq.symm (e6506 x y z w u)) (e5183 x (b (R x y z) w) u))
theorem e6508 [Identities X] (x y z u w : X) : (R (K x y) (R x z u) w) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) (R j z u) w)) (e14 x))) (e6480 x y x z u w))
theorem e6509 [Identities X] (x y z u w : X) : (K x (s ((R x y z)*u) w)) = (K x (s (R x y z) (s w u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6508 x (s (R x y z) (s w u)) y z u)) (e3158 x (R x y z) w u)))
theorem e6510 [Identities X] (x y z u w : X) : (K x (s (R x y z) (s u w))) = (K x (s w (b (R x y z) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6507 x y z w u)) (e6509 x y z w u)))
theorem e6511 [Identities X] (x y z u : X) : (K x (s (R x y z) u)) = (K x (b u (R x y z))) :=
  (e16 (K x (b u (R x y z))) (R x y z) ((R x y z)*(K x (b u (R x y z)))) (K x (s (R x y z) u)) (Eq.symm (e5453 x y z (b u (R x y z)))) (e2836 x (R x y z) u))
theorem e6512 [Identities X] (x y z u w : X) : (K x (s y (b (R x z u) w))) = (K x (b (s w y) (R x z u))) :=
  (Eq.trans (Eq.symm (e6510 x z u w y)) (e6511 x z u (s w y)))
theorem e6513 [Identities X] (x y z u w : X) : (K x (y*(K z (R x u w)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2933 z y (R x u w)))) (e3976 x (T z y) u w y))
theorem e6514 [Identities X] (x y z u w : X) : (K x (s y (s z (R x u w)))) = (K x (s y (b (R x u w) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4522 y (R x u w) z))) (e6513 x (s y (b (R x u w) z)) (s z (R x u w)) u w))
theorem e6515 [Identities X] (x y z u w : X) : (K x (s (y*(R x z u)) w)) = (K x (s y (s w (R x z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3984 x (s y (s w (R x z u))) y z u)) (e3158 x y w (R x z u))))
theorem e6516 [Identities X] (x y z u w : X) : (K x (s (y*(R x z u)) w)) = (K x (s y (b (R x z u) w))) :=
  (Eq.trans (e6515 x y z u w) (e6514 x y w z u))
theorem e6517 [Identities X] (x y z u w : X) : (K x (s (y*(R x z u)) w)) = (K x (b (s w y) (R x z u))) :=
  (Eq.trans (e6516 x y z u w) (e6512 x y z u w))
theorem e6518 [Identities X] (x y z : X) : (((s ((x*y)*z) (x*y))*x)*y) = ((x*y)*(R z x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e57 (x*y) z x y)) (e72 (s ((x*y)*z) (x*y)) x y)))
theorem e6519 [Identities X] (x y z : X) : ((x*((K (y*z) x)*y))*z) = ((y*z)*(R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e4572 (y*z) x y))) (e6518 y z x))
theorem e6520 (x y z u : X) : (R (R (s x y) y z) (y*z) u) = (s ((x*z)*u) ((y*z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (y*z) u)) (Eq.symm (e49 x y z)))) (e49 (x*z) (y*z) u))
theorem e6521 [Identities X] (x y z : X) : (K x (b (R y x z) (1:X))) = (K x (b y (1:X))) :=
  (e16 (K x (b y (1:X))) (x*z) (((K x (b y (1:X)))*x)*z) (K x (b (R y x z) (1:X))) (Eq.symm (e4100 x (b y (1:X)) z)) (e3153 x y x z))
theorem e6522 [Identities X] (x y z u w : X) : (K x (b (R (R y x z) u w) (1:X))) = (K x (b (R y u w) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e547 y u w x z))) (e6521 x (R y u w) z))
theorem e6523 [Identities X] (x y z u : X) : (K x (b (R (s y x) (x*z) u) (1:X))) = (K x (b (s ((y*z)*u) ((x*z)*u)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e6520 y x z u))) (e6522 x (s y x) z (x*z) u)))
theorem e6524 [Identities X] (x y z u : X) : (K x (b (R (s y x) (x*z) u) (1:X))) = (K x (s ((x*z)*u) ((y*z)*u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6523 x y z u))) (e2834 x ((y*z)*u) ((x*z)*u)))
theorem e6525 [Identities X] (x y z u : X) : (R (K x (s x y)) (x*z) u) = (K x (s ((x*z)*u) ((y*z)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6524 x y z u)) (e3155 x y x (x*z) u)))
theorem e6526 [Identities X] (x y z u : X) : (R (K x (b y x)) (x*z) u) = (K x (s ((x*z)*u) ((y*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*z) u)) (e3150 x y))) (e6525 x y z u))
theorem e6527 [Identities X] (x y z u : X) : (K x (s ((x*y)*z) ((u*y)*z))) = (K (R x y z) (b u x)) :=
  (Eq.trans (Eq.symm (e6526 x u y z)) (e3991 x (b u x) y z))
theorem e6528 [Identities X] (x y z u : X) : (K x (s ((y*z)*(R x y z)) ((u*((K (y*z) x)*y))*z))) = (K (R x ((K (y*z) x)*y) z) (b u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j ((u*((K (y*z) x)*y))*z)))) (e6519 x y z))) (e6527 x ((K (y*z) x)*y) z u))
theorem e6529 [Identities X] (x y z u w : X) : (K x (s y (((K x z)*u)*w))) = (K x (s y (u*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (j*w)))) (e2556 x z u))) (e4431 x y ((K x z)*u) (T z u) w)))
theorem e6530 [Identities X] (x y z u w v5 : X) : (K x (s y ((z*((K u x)*w))*v5))) = (K x (s y ((z*w)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (j*v5)))) (e3942 x z w u))) (e6529 x y (s (z*w) (z*(b u w))) (z*((K u x)*w)) v5)))
theorem e6531 [Identities X] (x y z u : X) : (K (R x ((K (y*z) x)*y) z) (b u x)) = (K x (s ((y*z)*(R x y z)) ((u*y)*z))) :=
  (Eq.trans (Eq.symm (e6528 x y z u)) (e6530 x ((y*z)*(R x y z)) u (y*z) y z))
theorem e6532 [Identities X] (x y z u : X) : (K (R x ((K (y*z) x)*y) z) (b u x)) = (K x (b (s ((u*y)*z) (y*z)) (R x y z))) :=
  (Eq.trans (e6531 x y z u) (e6517 x (y*z) y z ((u*y)*z)))
theorem e6533 [Identities X] (x y z u : X) : (K (R x ((K (y*z) x)*y) z) (b u x)) = (K x (b (R u y z) (R x y z))) :=
  (Eq.trans (e6532 x y z u) (congrArg (fun j : X => (K x (b j (R x y z)))) (Eq.symm (e48 u y z))))
theorem e6534 [Identities X] (x y z u w : X) : (K (R x ((K y x)*z) u) w) = (K (R x z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x j u) w)) (e2615 x y z))) (e5227 x y ((K y x)*z) u w)))
theorem e6535 [Identities X] (x y z u : X) : (K x (b (R y z u) (R x z u))) = (K (R x z u) (b y x)) :=
  (Eq.trans (Eq.symm (e6533 x z u y)) (e6534 x (z*u) z u (b y x)))
theorem e6536 [Identities X] (x y z u : X) : (K (R x y z) (b u x)) = (K x (b (R u y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6492 x (R u y z) y z)) (e6535 x u y z)))
theorem e6537 [Identities X] (x y z : X) : (b (R (s x y) y (K z x)) (s (z*x) z)) = (y*(K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (s x y) y (K z x)) j)) (Eq.symm (e2350 z x)))) (e2138 x y (K z x)))
theorem e6538 [Identities X] (x y : X) : ((K (b x y) x)*(s y x)) = (b x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x y) x)*(s j x))) (e3 x y))) (e3044 (b x y) x))
theorem e6539 [Identities X] (x y z : X) : (K (b x (s y z)) (b z y)) = (K (b x (b z y)) (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) (b z y))) (e6538 z y))) (e3733 x (b z y) z (s y z))))
theorem e6540 [Identities X] (x y z u w : X) : (b (R ((b x y)*(K (b z (b x y)) (b x y))) u w) (R (b x y) u w)) = (K (R (b x y) u w) (b z (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R ((b x y)*j) u w) (R (b x y) u w))) (e6539 z y x))) (e5610 (b x y) (b z (s y x)) u w))
theorem e6541 [Identities X] (x y z u w : X) : (K (R (b x y) z u) (b w (s y x))) = (K (R (b x y) z u) (b w (b x y))) :=
  (Eq.trans (Eq.symm (e6540 x y w z u)) (e5610 (b x y) (b w (b x y)) z u))
theorem e6542 [Identities X] (x y z u w : X) : (K (R (b x (x*y)) z u) (b (R (s y w) w (K x y)) (b x (x*y)))) = (K (R (b x (x*y)) z u) (w*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R (b x (x*y)) z u) j)) (e6537 y w x))) (e6541 x (x*y) z u (R (s y w) w (K x y)))))
theorem e6543 [Identities X] (x y z u w : X) : (K (R (b x (x*y)) z u) (b (R (s y w) w (K x y)) (b x (x*y)))) = (K (R y z u) (w*(K x y))) :=
  (Eq.trans (e6542 x y z u w) (congrArg (fun j : X => (K (R j z u) (w*(K x y)))) (e9 x y)))
theorem e6544 [Identities X] (x y z u w : X) : (K (R x y z) (u*(K w x))) = (K (R x y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x y z) j)) (e2474 u w x))) (e5612 x y z (u*(K w x)) w)))
theorem e6545 [Identities X] (x y z u w : X) : (K (R (b x (x*y)) z u) (b (R (s y w) w (K x y)) (b x (x*y)))) = (K (R y z u) w) :=
  (Eq.trans (Eq.symm (Eq.symm (e6543 x y z u w))) (e6544 y z u w x))
theorem e6546 [Identities X] (x y z u w : X) : (K (R x y z) (b (R (s x u) u (K w x)) (b w (w*x)))) = (K (R x y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R j y z) (b (R (s x u) u (K w x)) (b w (w*x))))) (e9 w x))) (e6545 w x y z u))
theorem e6547 [Identities X] (x y z u w : X) : (K (R x y z) (b (R (s x u) u (K w x)) x)) = (K (R x y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x y z) (b (R (s x u) u (K w x)) j))) (e9 w x))) (e6546 x y z u w))
theorem e6548 [Identities X] (x y z u w v5 v6 : X) : (K (R x y z) (b (R (s x u) u (L (K w x) v5 v6)) x)) = (K (R x y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x y z) (b (R (s x u) u j) x))) (e3062 w v5 v6 x))) (e6547 x y z u (s (1:X) (L (s (1:X) w) v5 v6))))
theorem e6549 [Identities X] (x y z u w v5 v6 : X) : (K x (b (R (R (s x y) y (L (K z x) u w)) v5 v6) x)) = (K (R x v5 v6) y) :=
  (Eq.trans (Eq.symm (e6536 x v5 v6 (R (s x y) y (L (K z x) u w)))) (e6548 x v5 v6 y z u w))
theorem e6550 [Identities X] (x y z u : X) : (K x (s y ((z*x)*u))) = (K x (b x (s y (z*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5501 x y (z*u))) (e4042 x y z u)))
theorem e6551 [Identities X] (x y z u : X) : (K x (s y (((b x z)*x)*u))) = (K x (s y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (j*u)))) (e7 z x))) (e4431 x y z (b x z) u))
theorem e6552 [Identities X] (x y z u : X) : (K x (b x (s y ((b x z)*u)))) = (K x (s y (z*u))) :=
  (Eq.trans (Eq.symm (e6550 x y (b x z) u)) (e6551 x y z u))
theorem e6553 [Identities X] (x y z u : X) : (K x (s (x*y) (z*u))) = (K x (s y ((b x z)*u))) :=
  (Eq.trans (Eq.symm (e6552 x (x*y) z u)) (e6452 x y ((b x z)*u)))
theorem e6554 [Identities X] (x y z u : X) : (K x (s y ((b x z)*u))) = (K x (b (s (z*u) y) x)) :=
  (Eq.trans (Eq.symm (e6553 x y z u)) (e5003 x y (z*u)))
theorem e6555 [Identities X] (x y z : X) : ((T x y)*(T (b (T x y) y) z)) = (T (x*(T (b x y) z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(T (b x j) z)) y)) (e15 y y))) (e535 x y y z)))
theorem e6556 [Identities X] (x y z : X) : ((T x y)*(T (b (T x y) y) z)) = (T (y*(K (b x y) z)) y) :=
  (Eq.trans (e6555 x y z) (congrArg (fun j : X => (T j y)) (e2516 x y z)))
theorem e6557 [Identities X] (x y z : X) : (b x (T (x*(K (b y x) z)) x)) = (K (b (T y x) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e6556 y x z))) (e2503 x (T y x) z))
theorem e6558 [Identities X] (x y z : X) : (K (b (T (s x y) x) x) z) = (b x (T (x*(K y z)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T (x*(K j z)) x))) (e97 x y))) (e6557 x (s x y) z)))
theorem e6559 [Identities X] (x y : X) : (b (x*(s y x)) (y*(s y x))) = (T (s y x) x) :=
  (Eq.trans (Eq.symm (e897 y x (s y x))) (e136 (s y x) x))
theorem e6560 [Identities X] (x y : X) : (b (x*(s y x)) (y*(s y x))) = (b x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e6559 x y))) (e43 y x))
theorem e6561 [Identities X] (x y : X) : ((x*(s y x))*(b x y)) = (y*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s y x))*j)) (e6560 x y))) (e3 (x*(s y x)) (y*(s y x))))
theorem e6562 [Identities X] (x y : X) : (((s x y)*(s x (s x y)))*y) = (x*(s x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s x y)*(s x (s x y)))*j)) (e97 x y))) (e6561 (s x y) x))
theorem e6563 [Identities X] (x y : X) : (((b x y)*x)*x) = (y*(s y (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e2247 y x))) (e6562 y x))
theorem e6564 [Identities X] (x y : X) : (((b x (T y x))*(T x y))*(T x y)) = (y*(s y (s y (T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(T x y))*(T x y))) (e3836 x y))) (e6563 (T x y) y))
theorem e6565 [Identities X] (x y : X) : (((b x y)*x)*(T x y)) = (y*(s y (s y (T x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x y))) (e3107 x y))) (e6564 x y))
theorem e6566 [Identities X] (x y : X) : (((b x y)*x)*(T x y)) = (x*((b x y)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x y)*x)*j)) (e2305 x y))) (e23 ((b x y)*x) x))
theorem e6567 [Identities X] (x y : X) : (x*(s x (s x (T y x)))) = (y*((b y x)*y)) :=
  (Eq.trans (Eq.symm (e6565 y x)) (e6566 y x))
theorem e6568 [Identities X] (x y : X) : (s x (s x (T y x))) = (T (s x (s x y)) x) :=
  (e2 x (T (s x (s x y)) x) (y*((b y x)*y)) (s x (s x (T y x))) (e2257 x y) (e6567 x y))
theorem e6569 [Identities X] (x y : X) : (b (T (s x (s x y)) x) x) = (s x (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e6568 x y))) (e97 x (s x (T y x))))
theorem e6570 [Identities X] (x y : X) : (s x (T (b y x) x)) = (b (T (s x y) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (s x j) x) x)) (e165 x y))) (e6569 x (b y x))))
theorem e6571 [Identities X] (x y z : X) : ((s (x*y) x)*(b y z)) = ((K x y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e3 y z))) (e2619 x y (b y z))))
theorem e6572 [Identities X] (x y z u : X) : (b x (y*(s (z*(b y (x*u))) z))) = ((b x y)*(s (z*(b (b x y) u)) z)) :=
  (e117 x ((b x y)*(s (z*(b (b x y) u)) z)) (y*(s (z*(b y (x*u))) z)) (e377 x y z u))
theorem e6573 [Identities X] (x y z u : X) : ((b x (y*z))*(s (u*(b (b x (y*z)) z)) u)) = (b x ((y*(s (u*(b y x)) u))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e75 y z u x))) (e6572 x (y*z) u z)))
theorem e6574 [Identities X] (x y z : X) : ((b x (y*x))*(s (z*(b (b x (y*x)) x)) z)) = (T (y*(s (z*(b y x)) z)) x) :=
  (Eq.symm (Eq.trans (e13 (y*(s (z*(b y x)) z)) x) (Eq.symm (e6573 x y x z))))
theorem e6575 [Identities X] (x y z : X) : ((T x y)*(s (z*(b (b y (x*y)) y)) z)) = (T (x*(s (z*(b x y)) z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (z*(b (b y (x*y)) y)) z))) (Eq.symm (e13 x y)))) (e6574 y x z))
theorem e6576 [Identities X] (x y z : X) : ((T x y)*(s (z*(b (T x y) y)) z)) = (T (x*(s (z*(b x y)) z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(s (z*(b j y)) z))) (Eq.symm (e13 x y)))) (e6575 x y z))
theorem e6577 [Identities X] (x y z : X) : (s (T (x*(s (y*(b x z)) y)) z) z) = (K y (b (s (T x z) z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e6576 x z y))) (e4034 (T x z) y z))
theorem e6578 [Identities X] (x y z : X) : (s (T ((s (x*y) x)*(b y z)) z) z) = (K x (b (s (T (b y z) z) z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j z) z)) (e334 y z x))) (e6577 (b y z) x z))
theorem e6579 [Identities X] (x y z : X) : (K x (b (s (T (b y z) z) z) (1:X))) = (s (T ((K x y)*z) z) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j z) z)) (e6571 x y z))) (e6578 x y z)))
theorem e6580 [Identities X] (x y z : X) : (K x (b (s (T (b y z) z) z) (1:X))) = (b z (T (z*(K x y)) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6579 x y z))) (e366 (K x y) z))
theorem e6581 [Identities X] (x y z : X) : (K x (s y (T (b z y) y))) = (b y (T (y*(K x z)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6580 x z y)) (e2834 x (T (b z y) y) y)))
theorem e6582 [Identities X] (x y z : X) : (K x (b (T (s y z) y) y)) = (b y (T (y*(K x z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6570 y z))) (e6581 x y z))
theorem e6583 [Identities X] (x y z : X) : (K (b (T (s x y) x) x) z) = (K y (b (T (s x z) x) x)) :=
  (Eq.symm (Eq.trans (e6582 y x z) (Eq.symm (e6558 x y z))))
theorem e6584 [Identities X] (x y z : X) : (T x (K y (x*(K y z)))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e6026 y x z)))) (e1070 x y))
theorem e6585 [Identities X] (x y z : X) : (K x (K y (x*(K y z)))) = (1:X) :=
  (e0 x (K y (x*(K y z))) (e6584 x y z))
theorem e6586 [Identities X] (x y z : X) : (b (K x (T y z)) (1:X)) = (K y (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e2562 x z y))) (e2399 (T x z) y))
theorem e6587 [Identities X] (x y z : X) : (b (x*y) (x*(K z y))) = (L (b (T y z) (1:X)) y x) :=
  (Eq.symm (Eq.trans (e30 (b (T y z) (1:X)) y x) (congrArg (fun j : X => (b (x*y) (x*j))) (Eq.symm (e2662 z y)))))
theorem e6588 [Identities X] (x y z : X) : (b (b x (T (x*y) x)) (y*(K z (K (x*y) x)))) = (L (b (T (K (x*y) x) z) (1:X)) (K (x*y) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(K z (K (x*y) x))))) (Eq.symm (e3109 x y)))) (e6587 y (K (x*y) x) z))
theorem e6589 [Identities X] (x y z : X) : (b (b x (T (x*y) x)) (y*(K x (K z (x*y))))) = (L (b (T (K (x*y) x) z) (1:X)) (K (x*y) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (T (x*y) x)) (y*j))) (e2590 z (x*y) x))) (e6588 x y z))
theorem e6590 [Identities X] (x y z : X) : (b (b x (T (x*y) x)) (y*(K x (K z (x*y))))) = (L (b (K (x*y) (T x z)) (1:X)) (K (x*y) x) y) :=
  (Eq.trans (e6589 x y z) (congrArg (fun j : X => (L (b j (1:X)) (K (x*y) x) y)) (Eq.symm (e2558 (x*y) x z))))
theorem e6591 [Identities X] (x y z : X) : (b (b x (T (x*y) x)) (y*(K x (K z (x*y))))) = (L (K x (T (x*y) z)) (K (x*y) x) y) :=
  (Eq.trans (e6590 x y z) (congrArg (fun j : X => (L j (K (x*y) x) y)) (e6586 (x*y) x z)))
theorem e6592 [Identities X] (x y z : X) : (b (b x (T (x*y) x)) (y*(K x (K z (x*y))))) = (K x (T (x*y) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6591 x y z))) (e2664 x (T (x*y) z) (x*y) y))
theorem e6593 [Identities X] (x y z u : X) : (b (K x (b (T (s y z) y) y)) ((K x z)*(K y (K u (y*(K x z)))))) = (K y (T (y*(K x z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K x z)*(K y (K u (y*(K x z))))))) (Eq.symm (e6582 x y z)))) (e6592 y (K x z) u))
theorem e6594 [Identities X] (x y z : X) : (b (K x (b (T (s y z) y) y)) ((K x z)*(1:X))) = (K y (T (y*(K x z)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b (T (s y z) y) y)) ((K x z)*j))) (e6585 y x z))) (e6593 x y z x))
theorem e6595 [Identities X] (x y z : X) : (b (K x (b (T (s y z) y) y)) (K x z)) = (K y (T (y*(K x z)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x (b (T (s y z) y) y)) j)) (e11 (K x z)))) (e6594 x y z))
theorem e6596 [Identities X] (x y z : X) : ((K (b (T (s x y) x) x) z)*(K z y)) = (K x (T (x*(K z y)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6595 z x y)) (e2524 z (b (T (s x y) x) x) (K z y))))
theorem e6597 [Identities X] (x y z : X) : ((K x (b (T (s y z) y) y))*(K z x)) = (K y (T (y*(K z x)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z x))) (e6583 y x z))) (e6596 y x z))
theorem e6598 [Identities X] (x y z : X) : (b (K x y) (y*z)) = ((T y x)*z) :=
  (e117 (K x y) ((T y x)*z) (y*z) (e5440 x y z))
theorem e6599 [Identities X] (x y z : X) : (K x (b (K y x) z)) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2744 x z y)) (e2724 x z y)))
theorem e6600 [Identities X] (x y z : X) : (K x ((T x y)*z)) = (K x (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e6598 y x z))) (e6599 x y (x*z)))
theorem e6601 [Identities X] (x y z : X) : (K x (T (x*(K y z)) y)) = (K x (x*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2715 x y z)))) (e6600 x y (K y z)))
theorem e6602 [Identities X] (x y z : X) : ((K x (b (T (s y z) y) y))*(K z x)) = (K y (y*(K z x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6597 x y z))) (e6601 y z x))
theorem e6603 [Identities X] (x y z : X) : (b (b x y) (T ((b x y)*x) z)) = (s (T y z) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) (T ((b x y)*j) z))) (e165 y x))) (e2041 (b x y) y z))
theorem e6604 [Identities X] (x y : X) : (b (b x y) (T ((b x y)*x) x)) = (s (y*x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e6603 x y x))) (e2287 y x))
theorem e6605 [Identities X] (x y z : X) : (x*(y*(T (b y (b x (1:X))) z))) = (K (b (x*y) (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2360 (x*y) z)) (e357 x y (1:X) z)))
theorem e6606 [Identities X] (x y z : X) : ((s (1:X) x)*(y*(T (b y x) z))) = (K (b ((s (1:X) x)*y) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*(y*(T (b y j) z)))) (e97 (1:X) x))) (e6605 (s (1:X) x) y z))
theorem e6607 [Identities X] (x y z : X) : (K (b ((s (1:X) x)*(b y (1:X))) (1:X)) z) = ((s (1:X) x)*(b y (T (y*x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e248 y x z))) (e6606 x (b y (1:X)) z)))
theorem e6608 [Identities X] (x y z : X) : ((x*(T (b x y) z))*(b y (1:X))) = (K (b (x*(b y (1:X))) (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e6605 x (b y (1:X)) z)) (e6128 x y (1:X) z)))
theorem e6609 [Identities X] (x y z : X) : (((s (1:X) x)*(T (b (s (1:X) x) y) z))*(b y (1:X))) = ((s (1:X) x)*(b y (T (y*x) z))) :=
  (Eq.trans (e6608 (s (1:X) x) y z) (e6607 x y z))
theorem e6610 [Identities X] (x y z : X) : ((s (T (x*y) z) y)*(b x (1:X))) = ((s (1:X) y)*(b x (T (x*y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e102 y x z))) (e6609 y x z))
theorem e6611 [Identities X] (x y : X) : ((s (1:X) x)*(b (b x y) (T ((b x y)*x) x))) = ((b x (T y x))*(b (b x y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x y) (1:X)))) (e365 x y))) (e6610 (b x y) x x)))
theorem e6612 [Identities X] (x y : X) : ((b x (T y x))*(b (b x y) (1:X))) = ((s (1:X) x)*(s (y*x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e6604 x y))) (e6611 x y)))
theorem e6613 [Identities X] (x y : X) : (K x y) = ((s (1:X) y)*(s (x*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) y)*j)) (Eq.symm (e2350 x y)))) (e1314 y x)))
theorem e6614 [Identities X] (x y : X) : (K x y) = ((b y (T x y))*(b (b y x) (1:X))) :=
  (Eq.trans (e6613 x y) (Eq.symm (e6612 y x)))
theorem e6615 [Identities X] (x y : X) : ((b x (T (x*y) x))*(b y (1:X))) = (K (x*y) x) :=
  (Eq.symm (Eq.trans (e6614 (x*y) x) (congrArg (fun j : X => ((b x (T (x*y) x))*(b j (1:X)))) (e9 x y))))
theorem e6616 [Identities X] (x y z : X) : ((b x (T (x*(K y z)) x))*((K z y)*(1:X))) = (K (x*(K y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (T (x*(K y z)) x))*j)) (e2524 y z (1:X)))) (e6615 x (K y z)))
theorem e6617 [Identities X] (x y z : X) : ((K x (b (T (s y z) y) y))*((K z x)*(1:X))) = (K (y*(K x z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z x)*(1:X)))) (Eq.symm (e6582 x y z)))) (e6616 y x z))
theorem e6618 [Identities X] (x y z : X) : ((K x (b (T (s y z) y) y))*(K z x)) = (K (y*(K x z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b (T (s y z) y) y))*j)) (e11 (K z x)))) (e6617 x y z))
theorem e6619 [Identities X] (x y z : X) : (K (x*(K y z)) x) = (K x (x*(K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6602 y x z)) (e6618 y x z)))
theorem e6620 [Identities X] (x y z : X) : (T (T (x*(K (x*y) x)) z) y) = (T (R x y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e2789 x y))) (e63 (x*(K (x*y) x)) y z)))
theorem e6621 [Identities X] (x y z : X) : (T (T (x*(K (x*y) x)) z) y) = (R (T x z) y x) :=
  (Eq.symm (Eq.trans (e55 x z y x) (Eq.symm (e6620 x y z))))
theorem e6622 [Identities X] (x y z u : X) : (T (T (x*(K x (x*(K y z)))) u) (K z y)) = (R (T x u) (K z y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T (x*j) u) (K z y))) (e6619 x z y))) (e6621 x (K z y) u))
theorem e6623 [Identities X] (x y z u : X) : (T (T (T x (x*(K y z))) u) (K z y)) = (R (T x u) (K z y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j u) (K z y))) (Eq.symm (e2349 x (x*(K y z)))))) (e6622 x y z u))
theorem e6624 [Identities X] (x y z : X) : (R (T x (K y z)) (K z y) x) = (T x (x*(K y z))) :=
  (Eq.trans (Eq.symm (e6623 x y z (K y z))) (e2720 (T x (x*(K y z))) y z))
theorem e6625 [Identities X] (x y : X) : (T (x*y) (s (x*y) x)) = (T (x*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) (s (x*y) j))) (e15 x y))) (e2265 (x*y) y))
theorem e6626 [Identities X] (x y : X) : (T (x*y) (y*(K x y))) = (T (x*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) j)) (e2350 x y))) (e6625 x y))
theorem e6627 [Identities X] (x y z : X) : (T ((K x y)*z) (T z (K y x))) = (T ((K x y)*z) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((K x y)*z) j)) (e2542 z x y))) (e6626 (K x y) z))
theorem e6628 [Identities X] (x y z : X) : (b (R (T x y) z x) (T ((T x y)*z) (T x y))) = (T z (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T ((T x y)*z) (T x y)))) (e4268 x y z y))) (e1359 (T x y) z))
theorem e6629 [Identities X] (x y z : X) : (b (R (T x (K y z)) (K z y) x) (T ((K z y)*x) (T x (K y z)))) = (T (K z y) (T x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (T x (K y z)) (K z y) x) (T j (T x (K y z))))) (e2544 x y z))) (e6628 x (K y z) (K z y)))
theorem e6630 [Identities X] (x y z : X) : (b (R (T x (K y z)) (K z y) x) (T ((K z y)*x) x)) = (T (K z y) (T x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (T x (K y z)) (K z y) x) j)) (e6627 z y x))) (e6629 x y z))
theorem e6631 [Identities X] (x y z u : X) : (K x (T y (T z (K u x)))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e2621 z x u))) (e4976 x y z (K u z)))
theorem e6632 [Identities X] (x y z u : X) : (T (K x y) (T z (K u x))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6631 x y z u)) (e2558 x y (T z (K u x)))))
theorem e6633 [Identities X] (x y z : X) : (b (R (T x (K y z)) (K z y) x) (T ((K z y)*x) x)) = (K z (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6630 x y z))) (e6632 z y x y))
theorem e6634 [Identities X] (x y z : X) : (b (T x (x*(K y z))) (T ((K z y)*x) x)) = (K z (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T ((K z y)*x) x))) (e6624 x y z))) (e6633 x y z))
theorem e6635 [Identities X] (x y z u w : X) : (b (T x (x*(K (b (y*z) (u*w)) w))) (T ((K w (b (y*(b w z)) u))*x) x)) = (K w (T (b (y*(b w z)) u) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (x*j)) (T ((K w (b (y*(b w z)) u))*x) x))) (e3103 y w z u))) (e6634 x (b (y*(b w z)) u) w))
theorem e6636 [Identities X] (x y z u w : X) : (b (T x (x*(K (b (y*z) (u*w)) w))) (T ((K w (b (y*z) (u*w)))*x) x)) = (K w (T (b (y*(b w z)) u) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (x*(K (b (y*z) (u*w)) w))) (T (j*x) x))) (e2928 w y z u))) (e6635 x y z u w))
theorem e6637 [Identities X] (x y z u w : X) : (K x (T (b (y*(b x z)) u) w)) = (K x (T (b (y*z) (u*x)) w)) :=
  (Eq.trans (Eq.symm (e6636 w y z u x)) (e6634 w (b (y*z) (u*x)) x))
theorem e6638 [Identities X] (x y z u : X) : (K x (T (b (y*(b x z)) u) (y*z))) = (K x (s u (y*(b x z)))) :=
  (Eq.trans (Eq.symm (e6504 x (b (y*(b x z)) u) y z)) (e3182 x (y*(b x z)) u))
theorem e6639 [Identities X] (x y z u : X) : (K x (T (b (y*z) (u*x)) (y*z))) = (K x (s u (y*(b x z)))) :=
  (Eq.trans (Eq.symm (e6637 x y z u (y*z))) (e6638 x y z u))
theorem e6640 [Identities X] (x y z u : X) : (K x (s (y*x) (z*u))) = (K x (s y (z*(b x u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6639 x z u y)) (e3182 x (z*u) (y*x))))
theorem e6641 [Identities X] (x y z u : X) : (K x (s y (z*(b x u)))) = (K x (b (s (z*u) y) x)) :=
  (Eq.trans (Eq.symm (e6640 x y z u)) (e6428 x y (z*u)))
theorem e6642 [Identities X] (x y z : X) : ((x*(b y z))*(T y (b y z))) = ((x*(s z y))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e2803 x y z))) (e2445 (x*(b y z)) y (b y z))))
theorem e6643 [Identities X] (x y z : X) : ((x*(b y z))*(T y (b y z))) = ((R x (s z y) y)*z) :=
  (Eq.symm (Eq.trans (e751 x z y) (Eq.symm (e6642 x y z))))
theorem e6644 [Identities X] (x y z u : X) : ((R x (s y z) z)*(u*(b u y))) = ((x*(b z y))*(T z (b z y))) :=
  (Eq.trans (e637 (R x (s y z) z) u y) (Eq.symm (e6643 x z y)))
theorem e6645 [Identities X] (x y z : X) : (R x (b y z) (T y (b y z))) = (R x (s z y) y) :=
  (Eq.symm (e16 (R x (b y z) (T y (b y z))) (y*(b y z)) ((x*(b y z))*(T y (b y z))) (R x (s z y) y) (e2259 x (b y z) y) (e6644 x z y y)))
theorem e6646 [Identities X] (x y z u : X) : (R (R x y (T z u)) (y*(T z u)) (K u z)) = (s (((x*y)*(T z u))*(K u z)) (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (((x*y)*(T z u))*(K u z)) j)) (e5592 y z u))) (e4263 x y (T z u) (K u z))))
theorem e6647 [Identities X] (x y z u : X) : (R (R x y (T z u)) (y*(T z u)) (K u z)) = (s ((x*y)*z) (y*z)) :=
  (Eq.trans (e6646 x y z u) (congrArg (fun j : X => (s j (y*z))) (e5592 (x*y) z u)))
theorem e6648 [Identities X] (x y z u : X) : (R (R x y (T z u)) (y*(T z u)) (K u z)) = (R x y z) :=
  (Eq.symm (Eq.trans (e48 x y z) (Eq.symm (e6647 x y z u))))
theorem e6649 [Identities X] (x y z : X) : (R (R x (b y z) (T y (b y z))) z (K (b y z) y)) = (R x (b y z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (R x (b y z) (T y (b y z))) j (K (b y z) y))) (e1157 y z))) (e6648 x (b y z) y (b y z)))
theorem e6650 [Identities X] (x y z : X) : (R (R x (s y z) z) y (K (b z y) z)) = (R x (b z y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (K (b z y) z))) (e6645 x z y))) (e6649 x z y))
theorem e6651 [Identities X] (x y z : X) : (R x (s y z) z) = (R x (b z y) z) :=
  (Eq.trans (Eq.symm (e3016 (R x (s y z) z) y z)) (e6650 x y z))
theorem e6652 [Identities X] (x y z u : X) : (R (K x (s (s y z) u)) (b z y) z) = (K x (s y (u*z))) :=
  (Eq.trans (Eq.symm (e6651 (K x (s (s y z) u)) y z)) (e4039 x y z u))
theorem e6653 [Identities X] (x y z u w : X) : (R (K x (b (s (y*z) (s u w)) x)) (b w u) w) = (K x (s u ((y*(b x z))*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b w u) w)) (e6641 x (s u w) y z))) (e6652 x u w (y*(b x z))))
theorem e6654 [Identities X] (x y z u : X) : (R (K x (b (s y (s z u)) x)) (s z u) u) = (K x (s z ((b x y)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s z u) u)) (e5004 x (s z u) y))) (e4039 x z u (b x y)))
theorem e6655 [Identities X] (x y z u : X) : (R (K x (b (s y (s z u)) x)) (b u z) u) = (K x (s z ((b x y)*u))) :=
  (Eq.trans (Eq.symm (e6651 (K x (b (s y (s z u)) x)) z u)) (e6654 x y z u))
theorem e6656 [Identities X] (x y z u w : X) : (K x (s y ((b x (z*u))*w))) = (K x (s y ((z*(b x u))*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6653 x z u y w)) (e6655 x (z*u) y w)))
theorem e6657 [Identities X] (x y z u w : X) : (K x (s y ((z*(b x u))*w))) = (K x (b (s ((z*u)*w) y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6554 x y (z*u) w)) (e6656 x y z u w)))
theorem e6658 [Identities X] (x y z u : X) : (K (R x (b x y) z) (b u x)) = (K x (s (y*z) ((u*(b x y))*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (j*z) ((u*(b x y))*z)))) (e3 x y))) (e6527 x (b x y) z u)))
theorem e6659 [Identities X] (x y z u : X) : (K x (s (y*z) ((u*(b x y))*z))) = (R (K x (b u x)) y z) :=
  (Eq.trans (Eq.symm (e6658 x y z u)) (e3990 x y z (b u x)))
theorem e6660 [Identities X] (x y z u : X) : (K x (b (s ((y*z)*u) (z*u)) x)) = (R (K x (b y x)) z u) :=
  (Eq.trans (Eq.symm (e6657 x (z*u) y z u)) (e6659 x z u y))
theorem e6661 [Identities X] (x y z u : X) : (R (K x (b y x)) z u) = (K x (b (R y z u) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (Eq.symm (e48 y z u)))) (e6660 x y z u)))
theorem e6662 [Identities X] (x y z u : X) : (K x (b (R (b y x) z u) x)) = (R (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e3149 x y))) (e6661 x (b y x) z u)))
theorem e6663 [Identities X] (x y z u : X) : (b (b (R (s x y) z u) x) x) = (R (b y x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e146 x y))) (e5519 (s x y) x z u)))
theorem e6664 [Identities X] (x y : X) : ((b (b x y) y)*(K (b x y) x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x y) x))) (e145 x y))) (e2799 x (b x y)))
theorem e6665 (x y z : X) : ((s x (T y (b y z)))*(b (b y z) z)) = x :=
  (Eq.trans (Eq.symm (e1081 (s x (T y (b y z))) y z)) (e17 x (T y (b y z))))
theorem e6666 [Identities X] (x y z u : X) : (K x (b (y*(b (b z x) x)) u)) = (K x (b (y*z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) u))) (e165 x z))) (e3919 x y (b z x) u)))
theorem e6667 [Identities X] (x y z u : X) : (K x (b ((s y (T z (b z x)))*z) u)) = (K x (b y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e6665 y z x))) (e6666 x (s y (T z (b z x))) z u)))
theorem e6668 [Identities X] (x y z u : X) : (K x (b (y*(K (b z x) z)) u)) = (K x (b y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e2709 y z (b z x)))) (e6667 x y z u))
theorem e6669 [Identities X] (x y z : X) : (K x (b (b (b y x) x) z)) = (K x (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (e6664 y x))) (e6668 x (b (b y x) x) y z)))
theorem e6670 [Identities X] (x y z u w : X) : (K x (b (R (s x y) z u) w)) = (K x (b (R (b y x) z u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e6663 x y z u))) (e6669 x (R (s x y) z u) w)))
theorem e6671 [Identities X] (x y z u w v5 : X) : (R (K x (b (R (b y x) z u) x)) w v5) = (K x (b (R (R (s x y) z u) w v5) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j w v5)) (e6670 x y z u x))) (e6661 x (R (s x y) z u) w v5))
theorem e6672 [Identities X] (x y z u w v5 : X) : (K x (b (R (R (s x y) z u) w v5) x)) = (R (R (K x y) z u) w v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j w v5)) (e6662 x y z u))) (e6671 x y z u w v5)))
theorem e6673 [Identities X] (x y z u w v5 v6 : X) : (R (R (K x y) y (L (K z x) u w)) v5 v6) = (K (R x v5 v6) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e6549 x y z u w v5 v6)) (e6672 x y y (L (K z x) u w) v5 v6)))
theorem e6674 [Identities X] (x y z u : X) : (R (K x y) z u) = (K (R x z u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e5245 x y (L (K (1:X) x) (1:X) (1:X))))) (e6673 x y (1:X) (1:X) (1:X) z u))
theorem e6675 [Identities X] (x y z : X) : (R (x*(K y x)) z x) = ((R x z x)*(K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x z x)*j)) (e3456 y x z))) (e4988 x z x y)))
theorem e6676 [Identities X] (x y z u w : X) : (R (x*(K (b (R (b y (1:X)) z u) (1:X)) x)) w x) = ((R x w x)*(R (K y x) z u)) :=
  (Eq.trans (e6675 x (b (R (b y (1:X)) z u) (1:X)) w) (congrArg (fun j : X => ((R x w x)*j)) (e4766 y z u x)))
theorem e6677 [Identities X] (x y z u w : X) : (R (x*(R (K y x) z u)) w x) = ((R x w x)*(R (K y x) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*j) w x)) (e4766 y z u x))) (e6676 x y z u w))
theorem e6678 [Identities X] (x y z u w : X) : (b (R (x*(R (K y x) z u)) w x) (R x w x)) = (R (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (R x w x))) (Eq.symm (e6677 x y z u w)))) (e4828 (R x w x) y x z u))
theorem e6679 [Identities X] (x y z u w : X) : (b (R (x*(K (R y z u) x)) w x) (R x w x)) = (R (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (x*j) w x) (R x w x))) (e6674 y x z u))) (e6678 x y z u w))
theorem e6680 [Identities X] (x y z : X) : (T (x*(s (1:X) y)) y) = (z*(s (1:X) y)) → ((b y x)*y) = z :=
  fun h1 => (e18 ((b y x)*y) (s (1:X) y) z (Eq.trans (e371 y x) h1))
theorem e6681 [Identities X] (x y z u : X) : (L (x*(K y (b y (1:X)))) z u) = ((K y (b y (1:X)))*(L x z u)) :=
  (Eq.symm (Eq.trans (e944 y (L x z u)) (Eq.symm (e2218 x y z u))))
theorem e6682 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(L x y z)) = (L (T x (b x (1:X))) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e574 x))) (e6681 x x y z)))
theorem e6683 [Identities X] (x y z : X) : (x*((L x y z)*(s (1:X) x))) = (L (T x (b x (1:X))) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e6682 x y z)) (e634 x y z)))
theorem e6684 [Identities X] (x y z : X) : (x*((L x y z)*(s (1:X) x))) = (L (b (b x (1:X)) (1:X)) y z) :=
  (Eq.trans (e6683 x y z) (congrArg (fun j : X => (L j y z)) (e145 x (1:X))))
theorem e6685 [Identities X] (x y z : X) : (b x (L (b (b x (1:X)) (1:X)) y z)) = ((L x y z)*(s (1:X) x)) :=
  (e117 x ((L x y z)*(s (1:X) x)) (L (b (b x (1:X)) (1:X)) y z) (e6684 x y z))
theorem e6686 [Identities X] (x y z : X) : (T ((L x y z)*(s (1:X) x)) x) = (b x (L (b (b x (1:X)) (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e656 x y z))) (e43 (L (b (b x (1:X)) (1:X)) y z) x))
theorem e6687 [Identities X] (x y z : X) : (T ((L x y z)*(s (1:X) x)) x) = ((L x y z)*(s (1:X) x)) :=
  (Eq.trans (e6686 x y z) (e6685 x y z))
theorem e6688 [Identities X] (x y z : X) : ((b x (L x y z))*x) = (L x y z) :=
  (e6680 (L x y z) x (L x y z) (e6687 x y z))
theorem e6689 [Identities X] (x y z : X) : (b (b x (L x y z)) (L x y z)) = x :=
  (e117 (b x (L x y z)) x (L x y z) (e6688 x y z))
theorem e6690 [Identities X] (x y z u : X) : ((T x y)*(b x (L x z u))) = ((b x (L x z u))*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x z u))*(T j y))) (e6689 x z u))) (e459 x (L x z u) y)))
theorem e6691 [Identities X] (x y z u : X) : ((b x (L x y z))*(T x u)) = ((K x u)*(L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2768 x u (L x y z))) (e6690 x u y z)))
theorem e6692 [Identities X] (x y z : X) : (T (s x (R y z y)) y) = (b (R y z y) x) :=
  (Eq.trans (Eq.symm (e2494 (s x (R y z y)) y z)) (e43 x (R y z y)))
theorem e6693 [Identities X] (x y z : X) : ((s x (R y z y))*y) = (y*(b (R y z y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e6692 x y z))) (e23 y (s x (R y z y)))))
theorem e6694 [Identities X] (x y z u : X) : ((s x (R y z y))*y) = (y*u) → (b (R y z y) x) = u :=
  fun h1 => (e24 y (b (R y z y) x) u (Eq.trans (Eq.symm (e6693 x y z)) h1))
theorem e6695 [Identities X] (x y : X) : ((K x (x*y))*(K y x)) = (b x (L x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e5380 x y))) (e2704 x (x*y) (K y x))))
theorem e6696 [Identities X] (x y : X) : ((K x y)*(K y (y*x))) = (b y (L y x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6695 y x)) (e2653 y (y*x) x)))
theorem e6697 [Identities X] (x y z : X) : (x*((K y z)*(K z (z*y)))) = ((s x (R z y z))*z) :=
  (Eq.trans (Eq.symm (e2665 x y z (z*y))) (e5435 x y z))
theorem e6698 [Identities X] (x y z : X) : ((s x (R y z y))*y) = (x*(b y (L y z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e6696 z y))) (e6697 x z y)))
theorem e6699 [Identities X] (x y : X) : (b (R x y x) x) = (b x (L x y x)) :=
  (e6694 x x y (b x (L x y x)) (e6698 x x y))
theorem e6700 [Identities X] (x y z : X) : (b x (b (R x y z) x)) = (b (R x y z) (1:X)) :=
  (e117 x (b (R x y z) (1:X)) (b (R x y z) x) (e5715 x y z))
theorem e6701 [Identities X] (x y : X) : (b x (b x (L x y x))) = (b (R x y x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e6699 x y))) (e6700 x y x))
theorem e6702 [Identities X] (x y z u : X) : (b x ((b x (L x y z))*(T x u))) = ((T x u)*(b x (b x (L x y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e6690 x u y z))) (e875 x u (b x (L x y z))))
theorem e6703 [Identities X] (x y z : X) : (b x ((b x (L x y x))*(T x z))) = ((T x z)*(b (R x y x) (1:X))) :=
  (Eq.trans (e6702 x y x z) (congrArg (fun j : X => ((T x z)*j)) (e6701 x y)))
theorem e6704 [Identities X] (x y z : X) : (b x (T (x*(y*(b x (1:X)))) z)) = ((T y z)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (e248 x (y*(b x (1:X))) z)) (e887 (b x (1:X)) y z))
theorem e6705 [Identities X] (x y z u : X) : (b (R x y z) (T ((R x y z)*(b (R x y z) x)) u)) = ((T x u)*(b (R x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y z) (T ((R x y z)*j) u))) (e5715 x y z))) (e6704 (R x y z) x u))
theorem e6706 [Identities X] (x y z u : X) : ((T x y)*(b (R x z u) (1:X))) = (b (R x z u) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x z u) (T j y))) (e3 (R x z u) x))) (e6705 x z u y)))
theorem e6707 [Identities X] (x y z : X) : (b x ((b x (L x y x))*(T x z))) = (b (R x y x) (T x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6703 x y z))) (e6706 x z y x))
theorem e6708 [Identities X] (x y z : X) : (b x ((K x y)*(L x z x))) = (b (R x z x) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e6691 x z x y))) (e6707 x z y))
theorem e6709 [Identities X] (x y z : X) : (b (R x y x) (T x z)) = (b x (L (T x z) y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e5405 x z y))) (e6708 x z y)))
theorem e6710 [Identities X] (x y z : X) : (K (b x (R x y z)) x) = ((s (1:X) x)*x) :=
  (Eq.trans (e2537 (b x (R x y z)) x) (congrArg (fun j : X => ((s (1:X) j)*x)) (e4787 x y z)))
theorem e6711 [Identities X] (x y z : X) : (K (b x (R x y z)) x) = ((b x (K x (b x (1:X))))*x) :=
  (Eq.trans (e6710 x y z) (congrArg (fun j : X => (j*x)) (Eq.symm (e1013 x))))
theorem e6712 [Identities X] (x y z u w : X) : (K (b x (R x y z)) x) = ((b x (K x (R (b x (1:X)) u w)))*x) :=
  (Eq.trans (e6711 x y z) (congrArg (fun j : X => ((b x j)*x)) (Eq.symm (e1569 x u w))))
theorem e6713 [Identities X] (x y z u w : X) : (K (b x (R x y z)) x) = ((b x (1:X))*(T x (R (b x (1:X)) u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6712 x y z u w))) (e5626 x (R (b x (1:X)) u w)))
theorem e6714 [Identities X] (x y z u w v5 : X) : (K (b x (R x y z)) x) = ((b x (1:X))*u) → (T x (R (b x (1:X)) w v5)) = u :=
  fun h1 => (e24 (b x (1:X)) (T x (R (b x (1:X)) w v5)) u (Eq.trans (Eq.symm (e6713 x y z w v5)) h1))
theorem e6715 [Identities X] (x y z : X) : (K x (b (R x y z) (1:X))) = (K x (b x (1:X))) :=
  (e16 (K x (b x (1:X))) (y*z) (((K x (b x (1:X)))*y)*z) (K x (b (R x y z) (1:X))) (Eq.symm (e5713 x y z)) (e3153 x x y z))
theorem e6716 [Identities X] (x y z u w : X) : (K (b x (R x y z)) x) = ((b x (K x (b (R x u w) (1:X))))*x) :=
  (Eq.trans (e6711 x y z) (congrArg (fun j : X => ((b x j)*x)) (Eq.symm (e6715 x u w))))
theorem e6717 [Identities X] (x y z u w : X) : (K (b x (R x y z)) x) = ((b x (1:X))*(T x (b (R x u w) (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6716 x y z u w))) (e5626 x (b (R x u w) (1:X))))
theorem e6718 [Identities X] (x y z u w : X) : (T x (R (b x (1:X)) y z)) = (T x (b (R x u w) (1:X))) :=
  (e6714 x (1:X) (1:X) (T x (b (R x u w) (1:X))) y z (e6717 x (1:X) (1:X) u w))
theorem e6719 [Identities X] (x y z : X) : (T x (b (R x y z) (1:X))) = (T x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e5371 (b x (1:X)) (1:X)))) (e6718 x (1:X) (1:X) y z)))
theorem e6720 [Identities X] (x y z : X) : ((b (R x y z) (1:X))*(T x (b (R x y z) (1:X)))) = (b (R x y z) x) :=
  (Eq.trans (e23 (b (R x y z) (1:X)) x) (e5715 x y z))
theorem e6721 [Identities X] (x y z : X) : ((b (R x y z) (1:X))*(T x (b x (1:X)))) = (b (R x y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (R x y z) (1:X))*j)) (e6719 x y z))) (e6720 x y z))
theorem e6722 [Identities X] (x y z : X) : ((b (R x y z) (1:X))*(b (b x (1:X)) (1:X))) = (b (R x y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (R x y z) (1:X))*j)) (e145 x (1:X)))) (e6721 x y z))
theorem e6723 [Identities X] (x y z : X) : (b (R x y z) (K (R x y z) (b x (1:X)))) = (s (1:X) (R x y z)) :=
  (e117 (R x y z) (s (1:X) (R x y z)) (K (R x y z) (b x (1:X))) (e5725 x y z))
theorem e6724 [Identities X] (x y z : X) : (b (R x y z) (K x (b x (1:X)))) = (s (1:X) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y z) j)) (e5722 x y z))) (e6723 x y z))
theorem e6725 [Identities X] (x y : X) : ((b x (1:X))*(K y (b y (1:X)))) = (b x (K y (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K y (b y (1:X))))) (e2018 x (b x (1:X)) y))) (e414 x (K y (b y (1:X))))))
theorem e6726 [Identities X] (x y : X) : ((b x (K y (b y (1:X))))*y) = ((b x (1:X))*(b (b y (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e6725 x y))) (e864 (b x (1:X)) y))
theorem e6727 [Identities X] (x y z : X) : ((b (R x y z) (1:X))*(b (b x (1:X)) (1:X))) = ((s (1:X) (R x y z))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e6724 x y z))) (e6726 (R x y z) x)))
theorem e6728 [Identities X] (x y z : X) : ((s (1:X) (R x y z))*x) = (b (R x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e6722 x y z)) (e6727 x y z)))
theorem e6729 [Identities X] (x y z : X) : ((s (1:X) (R x y z))*x) = (s x (R x y z)) :=
  (Eq.symm (e132 (R x y z) x ((s (1:X) (R x y z))*x) (R x y z) (e926 (s (1:X) (R x y z)) x y z)))
theorem e6730 [Identities X] (x y z : X) : (s x (R x y z)) = (b (R x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e6728 x y z)) (e6729 x y z)))
theorem e6731 [Identities X] (x y z : X) : ((b (R x y z) x)*(R x y z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R x y z))) (e6730 x y z))) (e17 x (R x y z)))
theorem e6732 [Identities X] (x y z u : X) : (s (T x y) (R x z u)) = (b (R x z u) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j y) (R x z u))) (e6731 x z u))) (e2043 (R x z u) x y))
theorem e6733 [Identities X] (x y z u : X) : ((s (K x y) (R x z u))*x) = (s (T x y) (R x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R x z u))) (Eq.symm (e2563 x y)))) (e6048 (K x y) x z u)))
theorem e6734 [Identities X] (x y z u : X) : ((s (K x y) (R x z u))*x) = (b (R x z u) (T x y)) :=
  (Eq.trans (e6733 x y z u) (e6732 x y z u))
theorem e6735 [Identities X] (x y z u : X) : (s (L (T (s x ((s (1:X) x)*x)) y) z u) x) = ((L (T (s (1:X) (s (1:X) x)) y) z u)*(s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L j z u) x)) (Eq.symm (e481 x (s (1:X) x) y)))) (e654 (T (s (1:X) (s (1:X) x)) y) x z u))
theorem e6736 [Identities X] (x y z u : X) : ((L (T (s (1:X) (s (1:X) x)) y) z u)*(s (1:X) x)) = (s (L (T x y) z u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L (T j y) z u) x)) (e51 x x))) (e6735 x y z u)))
theorem e6737 [Identities X] (x y z u w : X) : ((L (T (s x y) z) u w)*y) = (y*(L (T (b y x) z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(L j u w))) (e467 x y z))) (e77 y (T (s x y) z) u w)))
theorem e6738 [Identities X] (x y z u : X) : ((s (1:X) x)*(L (T (b (s (1:X) x) (1:X)) y) z u)) = (s (L (T x y) z u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e6736 x y z u)) (e6737 (1:X) (s (1:X) x) y z u)))
theorem e6739 [Identities X] (x y z u : X) : ((s (1:X) x)*(L (T x y) z u)) = (s (L (T x y) z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*(L (T j y) z u))) (e97 (1:X) x))) (e6738 x y z u))
theorem e6740 [Identities X] (x y z u : X) : (s (L (T (x*(K y x)) y) z u) (x*(K y x))) = ((s (1:X) (x*(K y x)))*(L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (x*(K y x)))*(L j z u))) (e2592 x y))) (e6739 (x*(K y x)) y z u)))
theorem e6741 [Identities X] (x y z u : X) : (s (L (T (x*(K y x)) y) z u) (x*(K y x))) = ((s (K x y) x)*(L x z u)) :=
  (Eq.trans (e6740 x y z u) (congrArg (fun j : X => (j*(L x z u))) (e3649 x y)))
theorem e6742 [Identities X] (x y z u : X) : (s (L x y z) (x*(K u x))) = ((s (K x u) x)*(L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L j y z) (x*(K u x)))) (e2592 x u))) (e6741 x u y z))
theorem e6743 [Identities X] (x y z u : X) : (b ((s (K x y) x)*(L x z u)) (L x z u)) = (x*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x z u))) (e6742 x z u y))) (e97 (L x z u) (x*(K y x))))
theorem e6744 [Identities X] (x y z : X) : (b ((s (K (R x y x) z) (R x y x))*x) (L (R x y x) y x)) = ((R x y x)*(K z (R x y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (K (R x y x) z) (R x y x))*j) (L (R x y x) y x))) (e2295 x y))) (e6743 (R x y x) z y x))
theorem e6745 [Identities X] (x y z : X) : (b ((s (K (R x y x) z) (R x y x))*x) x) = ((R x y x)*(K z (R x y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (K (R x y x) z) (R x y x))*x) j)) (e2295 x y))) (e6744 x y z))
theorem e6746 [Identities X] (x y z : X) : (b ((s (K (R x y x) z) (R x y x))*x) x) = (R (x*(K z x)) y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e6745 x y z))) (e4988 x y x z))
theorem e6747 [Identities X] (x y z : X) : (b ((s (K x y) (R x z x))*x) x) = (R (x*(K y x)) z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s j (R x z x))*x) x)) (e2513 x z y))) (e6746 x z y))
theorem e6748 [Identities X] (x y z : X) : (b (b (R x y x) (T x z)) x) = (R (x*(K z x)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e6734 x z y x))) (e6747 x z y))
theorem e6749 [Identities X] (x y z : X) : (b (b x (L (T x y) z x)) x) = (R (x*(K y x)) z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e6709 x z y))) (e6748 x z y))
theorem e6750 [Identities X] (x y z u : X) : (b (R (s x y) z u) (T (s x y) y)) = ((b y x)*(b (R (s x y) z u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (R (s x y) z u) (1:X)))) (e43 x y))) (e6706 (s x y) y z u)))
theorem e6751 [Identities X] (x y z u : X) : ((b x y)*(b (R (s y x) z u) (1:X))) = (b (R (s y x) z u) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (s y x) z u) j)) (e43 y x))) (e6750 y x z u)))
theorem e6752 [Identities X] (x y z u : X) : (b (R (s (x*y) x) z u) (b x (x*y))) = (y*(b (R (s (x*y) x) z u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (R (s (x*y) x) z u) (1:X)))) (e9 x y))) (e6751 x (x*y) z u)))
theorem e6753 [Identities X] (x y z u : X) : (x*(b (R (s (y*x) y) z u) (1:X))) = (b (R (s (y*x) y) z u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (s (y*x) y) z u) j)) (e9 y x))) (e6752 y x z u)))
theorem e6754 [Identities X] (x y z u : X) : ((R x y z)*(x*(b (s (u*(R x y z)) u) (1:X)))) = (x*(K (R x y z) u)) :=
  (Eq.trans (e766 x y z (b (s (u*(R x y z)) u) (1:X))) (congrArg (fun j : X => (x*j)) (Eq.symm (e2603 (R x y z) u))))
theorem e6755 [Identities X] (x y z u : X) : ((R x y z)*(x*(b (R (s (u*x) u) y z) (1:X)))) = (x*(K (R x y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*(x*(b j (1:X))))) (Eq.symm (e58 u x y z)))) (e6754 x y z u))
theorem e6756 [Identities X] (x y z u : X) : ((R x y z)*(b (R (s (u*x) u) y z) x)) = (x*(K (R x y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e6753 x u y z))) (e6755 x y z u))
theorem e6757 [Identities X] (x y : X) : (b (b x y) (s y x)) = (K x (b x y)) :=
  (Eq.symm (Eq.trans (e3709 x (b x y)) (congrArg (fun j : X => (b (b x y) (s j x))) (e3 x y))))
theorem e6758 [Identities X] (x y : X) : ((b x y)*(K x (b x y))) = ((s y x)*(1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e6757 x y))) (e35 (b x y) (s y x)))
theorem e6759 [Identities X] (x y z u : X) : ((s x (R x y z))*u) = ((b (R x y z) x)*u) :=
  (e20 (s x (R x y z)) (b (R x y z) x) u (e6730 x y z))
theorem e6760 [Identities X] (x y z : X) : (K (R x y z) (b (R x y z) x)) = (1:X) :=
  (e2 (s x (R x y z)) (1:X) ((b (R x y z) x)*(K (R x y z) (b (R x y z) x))) (K (R x y z) (b (R x y z) x)) (Eq.symm (e6758 (R x y z) x)) (e6759 x y z (K (R x y z) (b (R x y z) x))))
theorem e6761 [Identities X] (x y z : X) : (K x (b (s (y*x) y) z)) = (K x (b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (Eq.symm (e2350 y x)))) (e2813 x x y z))
theorem e6762 [Identities X] (x y : X) : (s (x*y) x) = ((K x y)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e2348 x y)))) (e1620 x y)))
theorem e6763 [Identities X] (x y z : X) : ((K x (b x y))*(b (s (z*x) z) y)) = (s (x*(b (s (z*x) z) y)) x) :=
  (Eq.symm (Eq.trans (e6762 x (b (s (z*x) z) y)) (congrArg (fun j : X => (j*(b (s (z*x) z) y))) (e6761 x z y))))
theorem e6764 [Identities X] (x y z u : X) : (s ((R x y z)*(b (s (u*(R x y z)) u) x)) (R x y z)) = ((1:X)*(b (s (u*(R x y z)) u) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (s (u*(R x y z)) u) x))) (e6760 x y z))) (e6763 (R x y z) x u)))
theorem e6765 [Identities X] (x y z u : X) : (s ((R x y z)*(b (s (u*(R x y z)) u) x)) (R x y z)) = ((1:X)*(b (R (s (u*x) u) y z) x)) :=
  (Eq.trans (e6764 x y z u) (congrArg (fun j : X => ((1:X)*(b j x))) (Eq.symm (e58 u x y z))))
theorem e6766 [Identities X] (x y z u : X) : (s ((R x y z)*(b (s (u*(R x y z)) u) x)) (R x y z)) = (b (R (s (u*x) u) y z) x) :=
  (Eq.symm (e4773 (b (R (s (u*x) u) y z) x) (s ((R x y z)*(b (s (u*(R x y z)) u) x)) (R x y z)) (Eq.symm (e6765 x y z u))))
theorem e6767 [Identities X] (x y z u : X) : (s ((R x y z)*(b (R (s (u*x) u) y z) x)) (R x y z)) = (b (R (s (u*x) u) y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R x y z)*(b j x)) (R x y z))) (Eq.symm (e58 u x y z)))) (e6766 x y z u))
theorem e6768 [Identities X] (x y z u : X) : (b (R (s (x*y) x) z u) y) = (s (y*(K (R y z u) x)) (R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (R y z u))) (e6756 y z u x))) (e6767 y z u x)))
theorem e6769 [Identities X] (x y z : X) : (b (R (s (x*y) x) z y) y) = (s (T y x) (R y z y)) :=
  (Eq.trans (e6768 x y z y) (congrArg (fun j : X => (s j (R y z y))) (e5510 y z x)))
theorem e6770 [Identities X] (x y z : X) : (b (R (s (x*y) x) z y) y) = (b (R y z y) (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6769 x y z))) (e6732 y x z y))
theorem e6771 [Identities X] (x y z : X) : (b (R (s (x*y) x) z y) y) = (b y (L (T y x) z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6770 x y z))) (e6709 y z x))
theorem e6772 [Identities X] (x y z u w : X) : (L (T (s x (s x y)) (b y x)) (K z u) (K u w)) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e6283 (T (s x (s x y)) (b y x)) z u w))) (e2245 x y))
theorem e6773 [Identities X] (x y z u w : X) : (K (R x y (L x z u)) w) = (K x w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (Eq.symm (e3574 x y z u)))) (e2513 x y w))
theorem e6774 [Identities X] (x y z u w v5 : X) : (K (T x y) (T z y)) = (K (R x u (L (T x y) w v5)) z) :=
  (Eq.trans (Eq.symm (e6773 (T x y) u w v5 (T z y))) (e4410 x y u (L (T x y) w v5) z))
theorem e6775 [Identities X] (x y z u w v5 : X) : (K (R x y (L (T x z) u w)) v5) = (K x v5) :=
  (Eq.trans (Eq.symm (e6774 x z v5 y u w)) (e2600 x z v5))
theorem e6776 [Identities X] (x y z u w v5 : X) : (T x (R y z (L (T y u) w v5))) = (b (s (K y x) x) (1:X)) :=
  (Eq.trans (e3465 x (R y z (L (T y u) w v5))) (congrArg (fun j : X => (b (s j x) (1:X))) (e6775 y z u w v5 x)))
theorem e6777 [Identities X] (x y z u w v5 : X) : (T x (R y z (L (T y u) w v5))) = (T x y) :=
  (Eq.symm (Eq.trans (e3465 x y) (Eq.symm (e6776 x y z u w v5))))
theorem e6778 [Identities X] (x y z u : X) : (T x (R (s y (s y z)) u z)) = (T x (s y (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R (s y (s y z)) u j))) (e6772 y z (1:X) (1:X) (1:X)))) (e6777 x (s y (s y z)) u (b z y) (K (1:X) (1:X)) (K (1:X) (1:X))))
theorem e6779 [Identities X] (x y z : X) : (R (x*(K y x)) z x) = ((K y x)*(R x z x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6675 x y z))) (e4990 x z x y))
theorem e6780 [Identities X] (x y z u : X) : (s x (R (y*(K z y)) u y)) = ((s x (R y u y))*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e6779 y z u)))) (e5663 x z y u y))
theorem e6781 [Identities X] (x y : X) : (L (b x y) (b (b x y) y) (b x y)) = (T (s y x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s y j) y)) (e165 y x))) (e2256 y (b x y))))
theorem e6782 [Identities X] (x y z : X) : (T x (T (s y z) y)) = (T x (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e6781 z y))) (e2493 x (b z y) (b (b z y) y)))
theorem e6783 [Identities X] (x y z : X) : (T x (b (b y z) z)) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j z))) (e165 z y))) (e6782 x z (b y z))))
theorem e6784 [Identities X] (x y z : X) : (T (s x (b (b y z) z)) (T y z)) = (b (b (b y z) z) x) :=
  (Eq.trans (Eq.symm (e6783 (s x (b (b y z) z)) y z)) (e43 x (b (b y z) z)))
theorem e6785 [Identities X] (x y z u : X) : (T (s x (b (b y (L (T y z) u y)) y)) (T (R (s (z*y) z) u y) y)) = (b (b (b (R (s (z*y) z) u y) y) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x (b j y)) (T (R (s (z*y) z) u y) y))) (e6771 z y u))) (e6784 x (R (s (z*y) z) u y) y))
theorem e6786 [Identities X] (x y z u : X) : (T (s x (R (y*(K z y)) u y)) (T (R (s (z*y) z) u y) y)) = (b (b (b (R (s (z*y) z) u y) y) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x j) (T (R (s (z*y) z) u y) y))) (e6749 y z u))) (e6785 x y z u))
theorem e6787 [Identities X] (x y z u : X) : (T ((s x (R y z y))*(K y u)) (T (R (s (u*y) u) z y) y)) = (b (b (b (R (s (u*y) u) z y) y) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T (R (s (u*y) u) z y) y))) (e6780 x y u z))) (e6786 x y u z))
theorem e6788 [Identities X] (x y z u : X) : (T ((s x (R y z y))*(K y u)) (R (T (s (u*y) u) y) z y)) = (b (b (b (R (s (u*y) u) z y) y) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s x (R y z y))*(K y u)) j)) (Eq.symm (e55 (s (u*y) u) y z y)))) (e6787 x y z u))
theorem e6789 [Identities X] (x y z u : X) : (T ((s x (R y z y))*(K y u)) (R (s (u*y) u) z y)) = (b (b (b (R (s (u*y) u) z y) y) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s x (R y z y))*(K y u)) (R j z y))) (e1036 u y))) (e6788 x y z u))
theorem e6790 [Identities X] (x y z u : X) : (T ((s x (R y z y))*(K y u)) (R (s u (s u y)) z y)) = (b (b (b (R (s (u*y) u) z y) y) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e6789 x y z u)) (e5299 ((s x (R y z y))*(K y u)) u y z y)))
theorem e6791 [Identities X] (x y z u : X) : (T ((s x (R y z y))*(K y u)) (s u (s u y))) = (b (b (b (R (s (u*y) u) z y) y) y) x) :=
  (Eq.trans (Eq.symm (e6778 ((s x (R y z y))*(K y u)) u y z)) (e6790 x y z u))
theorem e6792 [Identities X] (x y : X) : (T (s x (s x (s x y))) y) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x (s x (s x y))) j)) (e97 x y))) (e2245 x (s x y)))
theorem e6793 [Identities X] (x y : X) : (s (x*(s y x)) x) = (s y (s y (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e6792 y x))) (e65 x (s y (s y (s y x)))))
theorem e6794 [Identities X] (x y : X) : (R (s x y) (s x (s x y)) (s x y)) = (T (s (x*(s x y)) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s x (s x y)) (s x y))) (e6792 x y))) (e750 x x (s x y) y))
theorem e6795 [Identities X] (x y : X) : (R (s x y) (s x (s x y)) (s x y)) = (s (x*(b y x)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e6794 x y))) (e67 x x y))
theorem e6796 [Identities X] (x y : X) : (R (s x (s x y)) (s (y*(s x y)) y) (s x (s x y))) = (s (x*(b (s x y) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s x (s x y)) j (s x (s x y)))) (Eq.symm (e6793 y x)))) (e6795 x (s x y)))
theorem e6797 [Identities X] (x y : X) : (R (s x (s x y)) (s (y*(s x y)) y) (s x (s x y))) = (s (x*y) x) :=
  (Eq.trans (e6796 x y) (congrArg (fun j : X => (s (x*j) x)) (e97 x y)))
theorem e6798 [Identities X] (x y z : X) : (T x (s (y*z) y)) = (T x (s y (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e6797 y z))) (e2494 x (s y (s y z)) (s (z*(s y z)) z)))
theorem e6799 [Identities X] (x y z : X) : (T ((s x (y*(K z y)))*y) (s (z*y) z)) = (b (s (z*y) z) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s (z*y) z))) (e2352 x y z))) (e43 (x*y) (s (z*y) z)))
theorem e6800 [Identities X] (x y z : X) : (T ((s x (y*(K z y)))*y) (s z (s z y))) = (b (s (z*y) z) (x*y)) :=
  (Eq.trans (Eq.symm (e6798 ((s x (y*(K z y)))*y) z y)) (e6799 x y z))
theorem e6801 [Identities X] (x y z : X) : (T (x*(K y z)) (s z (s z y))) = (b (s (z*y) z) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s z (s z y)))) (e5200 x y z))) (e6800 x y z))
theorem e6802 [Identities X] (x y z u : X) : (b (b (b (R (s (x*y) x) z y) y) y) u) = (b (s (x*y) x) ((s u (R y z y))*y)) :=
  (Eq.trans (Eq.symm (e6791 u y z x)) (e6801 (s u (R y z y)) y x))
theorem e6803 [Identities X] (x y z u : X) : (b (b (b (R (s (x*y) x) z y) y) y) u) = (b (s (x*y) x) (y*(b (R y z y) u))) :=
  (Eq.trans (e6802 x y z u) (congrArg (fun j : X => (b (s (x*y) x) j)) (e6693 u y z)))
theorem e6804 [Identities X] (x y z : X) : (b (s (x*y) x) (y*z)) = ((T y x)*(b y z)) :=
  (Eq.trans (e1669 x y z) (e2902 y x z))
theorem e6805 [Identities X] (x y z u : X) : (b (b (b (R (s (x*y) x) z y) y) y) u) = ((T y x)*(b y (b (R y z y) u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6803 x y z u))) (e6804 x y (b (R y z y) u)))
theorem e6806 [Identities X] (x y z u : X) : (b (b (b x (L (T x y) z x)) x) u) = ((T x y)*(b x (b (R x z x) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j x) u)) (e6771 y x z))) (e6805 y x z u))
theorem e6807 [Identities X] (x y z u : X) : ((T x y)*(b x (b (R x z x) u))) = (b (R (x*(K y x)) z x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e6749 x y z))) (e6806 x y z u)))
theorem e6808 [Identities X] (x y z u : X) : (b (R (x*(K y x)) z x) u) = ((K x y)*(b (R x z x) u)) :=
  (Eq.trans (Eq.symm (e6807 x y z u)) (e2768 x y (b (R x z x) u)))
theorem e6809 [Identities X] (x y z u w : X) : ((K x (R y z u))*(b (R x w x) (R x w x))) = (R (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (e6679 x y z u w)) (e6808 x (R y z u) w (R x w x))))
theorem e6810 [Identities X] (x y z u : X) : ((K x (R y z u))*(1:X)) = (R (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (R y z u))*j)) (e243 (R x (1:X) x)))) (e6809 x y z u (1:X)))
theorem e6811 [Identities X] (x y z u : X) : (R (K x y) z u) = (K x (R y z u)) :=
  (Eq.symm (e111 (K x (R y z u)) (R (K x y) z u) (e6810 x y z u)))
theorem e6812 [Identities X] (x y z u : X) : (K (R x y z) u) = (K x (R u y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6811 x u y z)) (e6674 x u y z)))
theorem e6813 [Identities X] (x y z : X) : (K (b (b (x*y) x) (1:X)) z) = (K y z) :=
  (Eq.trans (e2504 (x*y) x z) (congrArg (fun j : X => (K j z)) (e9 x y)))
theorem e6814 [Identities X] (x y : X) : ((s (1:X) x)*(K (b x (1:X)) y)) = (T (s (1:X) x) y) :=
  (Eq.symm (Eq.trans (e2349 (s (1:X) x) y) (congrArg (fun j : X => ((s (1:X) x)*j)) (e1140 x y))))
theorem e6815 [Identities X] (x y z : X) : ((s (1:X) (b (x*y) x))*(K y z)) = (T (s (1:X) (b (x*y) x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (b (x*y) x))*j)) (e6813 x y z))) (e6814 (b (x*y) x) z))
theorem e6816 [Identities X] (x y z : X) : (b (b (L x y z) x) (b (L x y z) (1:X))) = (b x (1:X)) :=
  (e117 (b (L x y z) x) (b x (1:X)) (b (L x y z) (1:X)) (e5792 x y z))
theorem e6817 [Identities X] (x y z u w : X) : (((s x y)*(L y z u))*(T y w)) = ((x*(K y w))*(L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y z u))) (e2443 x y w))) (e6087 (s x y) y w z u)))
theorem e6818 [Identities X] (x y z u w : X) : (((s x y)*(L y z u))*(T y w)) = ((x*(L y z u))*(K y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T y w))) (e3598 x y z u))) (e2443 (x*(L y z u)) y w))
theorem e6819 [Identities X] (x y z u w : X) : ((x*(L y z u))*(K y w)) = ((x*(K y w))*(L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6817 x y z u w)) (e6818 x y z u w)))
theorem e6820 [Identities X] (x y z u w : X) : (s (x*(K y z)) (L y u w)) = ((s x (L y u w))*(K y z)) :=
  (e718 x (L y u w) (K y z) ((s x (L y u w))*(K y z)) (L y u w) (e6819 (s x (L y u w)) y u w z))
theorem e6821 [Identities X] (x y z u : X) : ((s x (L y z u))*(K y (b y x))) = (s (y*(s x y)) (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (L y z u))) (e3195 x y))) (e6820 x y (b y x) z u)))
theorem e6822 [Identities X] (x y z u : X) : (L (T x y) (K x z) u) = (T x y) :=
  (Eq.trans (e41 x y (K x z) u) (congrArg (fun j : X => (T j y)) (e2648 x z u)))
theorem e6823 [Identities X] (x y z u w v5 : X) : (L (L (T x y) z u) (K x w) v5) = (L (T x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e6822 x y w v5))) (e190 (T x y) (K x w) v5 z u)))
theorem e6824 [Identities X] (x y z u w v5 : X) : ((x*(K y z))*(L (T y u) w v5)) = (x*((K y z)*(L (T y u) w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(L j w v5))) (e6822 y u z x))) (e213 x (K y z) (T y u) w v5))
theorem e6825 [Identities X] (x y z u w : X) : ((x*(K y z))*(L (T y x) u w)) = ((L y u w)*(x*(K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(L j u w))) (e2651 y x z))) (e77 (x*(K y z)) y u w))
theorem e6826 [Identities X] (x y z u w : X) : (x*((K y z)*(L (T y x) u w))) = ((L y u w)*(x*(K y z))) :=
  (Eq.trans (Eq.symm (e6824 x y z x u w)) (e6825 x y z u w))
theorem e6827 (x y z : X) : (b (L x y z) (z*(y*x))) = (T (z*y) (L x y z)) :=
  (Eq.symm (Eq.trans (e13 (z*y) (L x y z)) (congrArg (fun j : X => (b (L x y z) j)) (e37 z y x))))
theorem e6828 [Identities X] (x y z u w : X) : (b (L (L (T x y) z u) (K x w) y) ((L x z u)*(y*(K x w)))) = (T (y*(K x w)) (L (L (T x y) z u) (K x w) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (L (T x y) z u) (K x w) y) j)) (e6826 y x w z u))) (e6827 (L (T x y) z u) (K x w) y))
theorem e6829 [Identities X] (x y z u w : X) : (T (x*(K y z)) (L (L (T y x) u w) (K y z) x)) = (b (L (T y x) u w) ((L y u w)*(x*(K y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((L y u w)*(x*(K y z))))) (e6823 y x u w z x))) (e6828 y x u w z)))
theorem e6830 [Identities X] (x y z u w : X) : (b (L (T x y) z u) ((L x z u)*w)) = ((K y (L x z u))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((L x z u)*w))) (Eq.symm (e41 x y z u)))) (e3473 (L x z u) y w))
theorem e6831 [Identities X] (x y z u w : X) : (T (x*(K y z)) (L (L (T y x) u w) (K y z) x)) = ((K x (L y u w))*(x*(K y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6829 x y z u w))) (e6830 y x u w (x*(K y z))))
theorem e6832 [Identities X] (x y z u w : X) : (T (x*(K y z)) (L (L (T y x) u w) (K y z) x)) = ((T x (L y u w))*(K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e6831 x y z u w))) (e2577 x (L y u w) (K y z)))
theorem e6833 [Identities X] (x y z u w : X) : (T (x*(K y z)) (L (T y x) u w)) = ((T x (L y u w))*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(K y z)) j)) (e6823 y x u w z x))) (e6832 x y z u w))
theorem e6834 [Identities X] (x y z u : X) : (T x (L (T y x) z u)) = (T x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e41 y x z u)))) (e1744 x (L y z u)))
theorem e6835 [Identities X] (x y z u w : X) : (T (x*(K y z)) (L (T y x) u w)) = (T (x*(K y z)) (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(K y z)) (L j u w))) (e2651 y x z))) (e6834 (x*(K y z)) y u w))
theorem e6836 [Identities X] (x y z u w : X) : (T (x*(K y z)) (L y u w)) = ((T x (L y u w))*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6833 x y z u w)) (e6835 x y z u w)))
theorem e6837 [Identities X] (x y z u w : X) : (T ((s x (L y z u))*(K y w)) (L y z u)) = ((b (L y z u) x)*(K y w)) :=
  (Eq.trans (e6836 (s x (L y z u)) y w z u) (congrArg (fun j : X => (j*(K y w))) (e43 x (L y z u))))
theorem e6838 [Identities X] (x y z u : X) : (T (s (x*(s y x)) (L x z u)) (L x z u)) = ((b (L x z u) y)*(K x (b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (L x z u))) (e6821 y x z u))) (e6837 y x z u (b x y)))
theorem e6839 [Identities X] (x y z u : X) : ((b (L x y z) u)*(K x (b x u))) = (b (L x y z) (x*(s u x))) :=
  (Eq.trans (Eq.symm (e6838 x u y z)) (e43 (x*(s u x)) (L x y z)))
theorem e6840 [Identities X] (x y z u : X) : ((b (L x y z) u)*(K x (b x u))) = (x*(b (L x y z) (s u x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6839 x y z u))) (e674 x y z (s u x)))
theorem e6841 [Identities X] (x y : X) : (x*((K x (b x (1:X)))*y)) = ((b (b x (1:X)) (1:X))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e943 x y)) (e1461 x y)))
theorem e6842 [Identities X] (x y : X) : (x*(y*(K x (b x (1:X))))) = ((b (b x (1:X)) (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e944 x y))) (e6841 x y))
theorem e6843 [Identities X] (x y z : X) : ((b (b x (1:X)) (1:X))*(b (L x y z) (1:X))) = (x*(x*(b (L x y z) (s (1:X) x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e6840 x y z (1:X)))) (e6842 x (b (L x y z) (1:X)))))
theorem e6844 [Identities X] (x y z u w : X) : ((b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))*(b (L x u w) (1:X))) = (x*(x*(b (L x u w) (s (1:X) x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*(b (L x u w) (1:X)))) (Eq.symm (e6816 x y z)))) (e6843 x u w))
theorem e6845 [Identities X] (x y : X) : ((b (b x (1:X)) (b x y))*(b x (1:X))) = (b x (T y (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e466 x y (b x (1:X)))) (e23 (b x (1:X)) (b (b x (1:X)) (b x y)))))
theorem e6846 [Identities X] (x y : X) : ((b x (s x y))*x) = ((s x y)*(K (b y (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e4774 x y))) (e7 (s x y) x)))
theorem e6847 [Identities X] (x y : X) : ((b x (1:X))*(s (s y x) (b x (1:X)))) = ((s y x)*(K (b x (1:X)) y)) :=
  (Eq.trans (e3208 x (s y x)) (congrArg (fun j : X => ((s y x)*(K (b x (1:X)) j))) (e17 y x)))
theorem e6848 [Identities X] (x y : X) : (b (b x (1:X)) ((s y x)*(K (b x (1:X)) y))) = (s (s y x) (b x (1:X))) :=
  (e117 (b x (1:X)) (s (s y x) (b x (1:X))) ((s y x)*(K (b x (1:X)) y)) (e6847 x y))
theorem e6849 [Identities X] (x y : X) : (b (b x (1:X)) ((b y (s y x))*y)) = (s (s y x) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (Eq.symm (e6846 y x)))) (e6848 x y))
theorem e6850 [Identities X] (x y : X) : (s (s x (b y x)) (b (b y x) (1:X))) = (b (b (b y x) (1:X)) ((b x y)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b y x) (1:X)) ((b x j)*x))) (e165 x y))) (e6849 (b y x) x)))
theorem e6851 [Identities X] (x y : X) : (b (b (b x y) (1:X)) ((b y x)*y)) = (s x (b (b x y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (b x y) (1:X)))) (e165 y x))) (e6850 y x)))
theorem e6852 [Identities X] (x y : X) : ((b (b x y) (1:X))*(s x (b (b x y) (1:X)))) = ((b y x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x y) (1:X))*j)) (e6851 x y))) (e3 (b (b x y) (1:X)) ((b y x)*y)))
theorem e6853 [Identities X] (x y : X) : (R ((b x (1:X))*(s y (b x (1:X)))) x (b x (1:X))) = ((b x (1:X))*(y*x)) :=
  (Eq.trans (e1633 (b x (1:X)) y x (b x (1:X))) (congrArg (fun j : X => ((b x (1:X))*j)) (e315 y x)))
theorem e6854 [Identities X] (x y : X) : (R ((b x y)*x) (b y x) (b (b y x) (1:X))) = ((b (b y x) (1:X))*(y*(b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b y x) (b (b y x) (1:X)))) (e6852 y x))) (e6853 (b y x) y))
theorem e6855 [Identities X] (x y : X) : (R ((b x y)*x) (b y x) (b (b y x) (1:X))) = ((b (b y x) (1:X))*x) :=
  (Eq.trans (e6854 x y) (congrArg (fun j : X => ((b (b y x) (1:X))*j)) (e3 y x)))
theorem e6856 [Identities X] (x y z : X) : (R ((b (b (L x y z) (1:X)) (b (L x y z) x))*(b (L x y z) (1:X))) (b x (1:X)) (b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))) = ((b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))*(b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R ((b (b (L x y z) (1:X)) (b (L x y z) x))*(b (L x y z) (1:X))) j (b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X)))) (e6816 x y z))) (e6855 (b (L x y z) (1:X)) (b (L x y z) x)))
theorem e6857 [Identities X] (x y z : X) : (R (b (L x y z) (T x (b (L x y z) (1:X)))) (b x (1:X)) (b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))) = ((b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))*(b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b x (1:X)) (b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X)))) (e6845 (L x y z) x))) (e6856 x y z))
theorem e6858 [Identities X] (x y z : X) : (R (b (L x y z) (T x (b (L x y z) (1:X)))) (b x (1:X)) (b (b x (1:X)) (1:X))) = ((b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))*(b (L x y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (b (L x y z) (T x (b (L x y z) (1:X)))) (b x (1:X)) (b j (1:X)))) (e6816 x y z))) (e6857 x y z))
theorem e6859 [Identities X] (x y z : X) : (R (b (L x y z) (T x (b (L x y z) (1:X)))) (b x (1:X)) x) = ((b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))*(b (L x y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6858 x y z)) (e4457 (b (L x y z) (T x (b (L x y z) (1:X)))) x)))
theorem e6860 [Identities X] (x y : X) : (R (x*(s y x)) (b x (1:X)) x) = (x*(y*(s (1:X) x))) :=
  (Eq.trans (e1633 x y (b x (1:X)) x) (congrArg (fun j : X => (x*j)) (e1078 y x)))
theorem e6861 [Identities X] (x y : X) : (R (b x (T y (b x (1:X)))) (b y (1:X)) y) = (y*((b x y)*(s (1:X) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b y (1:X)) y)) (Eq.symm (e2158 x y)))) (e6860 y (b x y)))
theorem e6862 [Identities X] (x y z : X) : ((b (b (b (L x y z) x) (b (L x y z) (1:X))) (1:X))*(b (L x y z) (1:X))) = (x*((b (L x y z) x)*(s (1:X) x))) :=
  (Eq.trans (Eq.symm (e6859 x y z)) (e6861 (L x y z) x))

end AimBound.Cert
