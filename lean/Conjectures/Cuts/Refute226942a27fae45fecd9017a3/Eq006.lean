import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq005

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:5961. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e3192 [Identities X] (x y z : X) : ((K x y)*(K y (T x z))) = (K (x*z) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e3191 y x z))) (e2668 x y (x*z)))
theorem e3193 [Identities X] (x y z : X) : (K (x*y) (K x z)) = (K y (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2669 x z y)) (e3192 x z y)))
theorem e3194 (x y : X) : (x*(K y (s x y))) = (y*(s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (s x y)))) (e17 x y))) (e6 (s x y) y))
theorem e3195 [Identities X] (x y : X) : (x*(K y (b y x))) = (y*(s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3189 y x))) (e3194 x y))
theorem e3196 [Identities X] (x y z : X) : (s (x*(K (b y (1:X)) z)) y) = ((s x y)*(K (b y (1:X)) z)) :=
  (Eq.symm (e16 (s (x*(K (b y (1:X)) z)) y) y (((s x y)*y)*(K (b y (1:X)) z)) ((s x y)*(K (b y (1:X)) z)) (e401 x (K (b y (1:X)) z) y y) (e2866 (s x y) y z)))
theorem e3197 [Identities X] (x y : X) : ((s (T x (b y (1:X))) y)*(K (b y (1:X)) x)) = (s x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e2799 x (b y (1:X))))) (e3196 (T x (b y (1:X))) y x)))
theorem e3198 [Identities X] (x y : X) : (b (s (T x (b y (1:X))) y) (s x y)) = (K (b y (1:X)) x) :=
  (e117 (s (T x (b y (1:X))) y) (K (b y (1:X)) x) (s x y) (e3197 x y))
theorem e3199 [Identities X] (x y : X) : (T x (s (1:X) y)) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s (1:X) j))) (e165 (1:X) y))) (e1478 x (b y (1:X))))
theorem e3200 [Identities X] (x y : X) : (K (s (1:X) x) (b (s (1:X) x) (s y x))) = (b (s (T y (s (1:X) x)) x) (s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s y x))) (e397 x y))) (e1528 (s (1:X) x) (s y x))))
theorem e3201 [Identities X] (x y : X) : (K (b x (1:X)) (b (s (1:X) x) (s y x))) = (b (s (T y (s (1:X) x)) x) (s y x)) :=
  (Eq.trans (Eq.symm (e1140 x (b (s (1:X) x) (s y x)))) (e3200 x y))
theorem e3202 [Identities X] (x y : X) : (K (b x (1:X)) (b (s (1:X) x) (s y x))) = (b (s (T y (b x (1:X))) x) (s y x)) :=
  (Eq.trans (e3201 x y) (congrArg (fun j : X => (b (s j x) (s y x))) (e3199 y x)))
theorem e3203 [Identities X] (x y : X) : (K (b x (1:X)) (b (s (1:X) x) (s y x))) = (K (b x (1:X)) y) :=
  (Eq.trans (e3202 x y) (e3198 y x))
theorem e3204 [Identities X] (x y : X) : (K (b x (1:X)) (b (s (1:X) x) y)) = (K (b x (1:X)) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) (b (s (1:X) x) j))) (e15 y x))) (e3203 x (y*x)))
theorem e3205 [Identities X] (x y : X) : (K (s (1:X) x) (b (s (1:X) x) y)) = (K (b x (1:X)) (y*x)) :=
  (Eq.trans (e1140 x (b (s (1:X) x) y)) (e3204 x y))
theorem e3206 [Identities X] (x y : X) : ((s (1:X) x)*(s y (s (1:X) x))) = (y*(K (b x (1:X)) (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e3205 x y))) (e3195 y (s (1:X) x))))
theorem e3207 [Identities X] (x y : X) : ((s (1:X) x)*(s y (s (1:X) x))) = ((b x (1:X))*(s y (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e723 y x))) (e1820 x (s y (b x (1:X)))))
theorem e3208 [Identities X] (x y : X) : ((b x (1:X))*(s y (b x (1:X)))) = (y*(K (b x (1:X)) (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3206 x y)) (e3207 x y)))
theorem e3209 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(s y x)) = (s y (b (b x (1:X)) (1:X))) :=
  (Eq.symm (e16 ((K (b x (1:X)) x)*(s y x)) (K x (b x (1:X))) (s y x) (s y (b (b x (1:X)) (1:X))) (e1584 x (s y x)) (e998 y x)))
theorem e3210 [Identities X] (x y : X) : ((b (b x (1:X)) (1:X))*(s y (b (b x (1:X)) (1:X)))) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x (1:X)) (1:X))*j)) (e3209 x y))) (e1826 x (s y x)))
theorem e3211 [Identities X] (x y : X) : (x*(K (b (b y (1:X)) (1:X)) (x*(b y (1:X))))) = (y*(s x y)) :=
  (Eq.trans (Eq.symm (e3208 (b y (1:X)) x)) (e3210 y x))
theorem e3212 [Identities X] (x y : X) : (x*(K y (x*(b y (1:X))))) = (y*(s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1141 y (x*(b y (1:X)))))) (e3211 x y))
theorem e3213 [Identities X] (x y : X) : (K x (y*(b x (1:X)))) = (K x (b x y)) :=
  (e2 y (K x (b x y)) (x*(s y x)) (K x (y*(b x (1:X)))) (e3195 y x) (e3212 y x))
theorem e3214 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(y*(s (1:X) x))) = (y*(b x (1:X))) :=
  (Eq.trans (e579 x (y*(s (1:X) x))) (e832 y x))
theorem e3215 [Identities X] (x y z : X) : (T x ((K (b y (1:X)) y)*z)) = (T x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e1584 y z))) (e2025 x ((K (b y (1:X)) y)*z) y)))
theorem e3216 [Identities X] (x y z : X) : (T x ((K y (s (1:X) y))*z)) = (T x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((K j (s (1:X) y))*z))) (e97 (1:X) y))) (e3215 x (s (1:X) y) z))
theorem e3217 [Identities X] (x y z : X) : (K x ((K y (s (1:X) y))*z)) = (b x (T x z)) :=
  (Eq.trans (e2348 x ((K y (s (1:X) y))*z)) (congrArg (fun j : X => (b x j)) (e3216 x y z)))
theorem e3218 [Identities X] (x y z : X) : (K x ((K y (s (1:X) y))*z)) = (K x z) :=
  (Eq.symm (Eq.trans (e2348 x z) (Eq.symm (e3217 x y z))))
theorem e3219 [Identities X] (x y z : X) : (K x ((K (b y (1:X)) y)*z)) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K (b y (1:X)) j)*z))) (e165 (1:X) y))) (e3218 x (b y (1:X)) z))
theorem e3220 [Identities X] (x y z : X) : (K x (y*(s (1:X) z))) = (K x (y*(b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3214 z y))) (e3219 x z (y*(s (1:X) z)))))
theorem e3221 [Identities X] (x y : X) : (K x (y*(s (1:X) x))) = (K x (b x y)) :=
  (Eq.trans (e3220 x y x) (e3213 x y))
theorem e3222 [Identities X] (x y : X) : (K (x*(s (1:X) y)) y) = (s (1:X) (K y (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e3221 y x))) (e2533 y (x*(s (1:X) y)))))
theorem e3223 [Identities X] (x y : X) : (K (x*(s (1:X) y)) y) = (K (b y x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3222 x y))) (e2533 y (b y x)))
theorem e3224 [Identities X] (x y : X) : (K (b (b x (1:X)) y) (b x (1:X))) = (K (y*x) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (y*j) (b x (1:X)))) (e165 (1:X) x))) (e3223 y (b x (1:X)))))
theorem e3225 [Identities X] (x y : X) : (T x (b (T y (b y x)) (1:X))) = (x*(K x (s (b y x) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K x (s j x)))) (e451 x y))) (e1625 x (T y (b y x)))))
theorem e3226 [Identities X] (x y z : X) : (T x (b (T y (b y x)) (1:X))) = (x*z) → (K x (s (b y x) x)) = z :=
  fun h1 => (e24 x (K x (s (b y x) x)) z (Eq.trans (Eq.symm (e3225 x y)) h1))
theorem e3227 [Identities X] (x y : X) : (T (b (T x y) x) (x*y)) = (b (x*y) (y*x)) :=
  (Eq.trans (e13 (b (T x y) x) (x*y)) (congrArg (fun j : X => (b (x*y) j)) (e1718 x y)))
theorem e3228 [Identities X] (x y : X) : (K x y) = (T (b (T y x) y) (y*x)) :=
  (Eq.trans (e5 x y) (Eq.symm (e3227 y x)))
theorem e3229 [Identities X] (x y : X) : (K x y) = (T (b x (T x y)) (y*x)) :=
  (Eq.trans (e3228 x y) (congrArg (fun j : X => (T j (y*x))) (e1741 y x)))
theorem e3230 [Identities X] (x y : X) : (b x (T x (b (T y ((b y (1:X))*x)) (1:X)))) = (K x (b y (1:X))) :=
  (Eq.trans (e1758 x y ((b y (1:X))*x)) (Eq.symm (e3229 x (b y (1:X)))))
theorem e3231 [Identities X] (x y : X) : (b x (T x (b (T y (b y x)) (1:X)))) = (K x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (T x (b j (1:X))))) (e2106 y x))) (e3230 x y))
theorem e3232 [Identities X] (x y : X) : (T x (b (T y (b y x)) (1:X))) = (x*(K x (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3231 x y))) (e3 x (T x (b (T y (b y x)) (1:X))))))
theorem e3233 [Identities X] (x y : X) : (K x (s (b y x) x)) = (K x (b y (1:X))) :=
  (e3226 x y (K x (b y (1:X))) (e3232 x y))
theorem e3234 [Identities X] (x y : X) : (T (b (b (s x y) (1:X)) (1:X)) y) = (b (b (b y x) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e43 x y))) (e563 (s x y) y)))
theorem e3235 [Identities X] (x y : X) : (s (x*(b (b (b x y) (1:X)) (1:X))) x) = (b (b (s y x) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e3234 y x))) (e65 x (b (b (s y x) (1:X)) (1:X))))
theorem e3236 [Identities X] (x y : X) : (s (x*(T (b x y) (b y x))) x) = (b (b (s y x) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (Eq.symm (e852 x y)))) (e3235 x y))
theorem e3237 [Identities X] (x y : X) : (T (s x y) (b x y)) = (b (b (s x y) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3236 y x)) (e468 y x (b x y))))
theorem e3238 [Identities X] (x y : X) : (T (s x y) (s y x)) = (b (b (s x y) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x y) (s y j))) (e17 x y))) (e1302 (s x y) y))
theorem e3239 [Identities X] (x y : X) : (T (s x y) (s y x)) = (T (s x y) (b x y)) :=
  (Eq.trans (e3238 x y) (Eq.symm (e3237 x y)))
theorem e3240 [Identities X] (x y : X) : (T (T (s x y) (b x y)) y) = (T (b y x) (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e3239 x y))) (e467 x y (s y x)))
theorem e3241 [Identities X] (x y : X) : (T (b x y) (s x y)) = (T (b x y) (b y x)) :=
  (Eq.trans (Eq.symm (e3240 y x)) (e467 y x (b y x)))
theorem e3242 [Identities X] (x y : X) : (T (b x y) (s x y)) = (b (b (b x y) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3241 x y))) (e852 x y))
theorem e3243 [Identities X] (x y : X) : (T (b x (b y x)) y) = (b (b (b x (b y x)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (b y x)) j)) (e165 x y))) (e3242 x (b y x)))
theorem e3244 [Identities X] (x y : X) : (x*(T (b x (b y x)) y)) = (b (b (b y (1:X)) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e1954 y x)) (e1186 y x)))
theorem e3245 [Identities X] (x y : X) : (x*(b (b (b x (b y x)) (1:X)) (1:X))) = (b (b (b y (1:X)) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3243 x y))) (e3244 x y))
theorem e3246 [Identities X] (x y : X) : (b (b (b (s x y) (1:X)) (1:X)) x) = (x*(b (b (b x y) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (b (b x j) (1:X)) (1:X)))) (e97 x y))) (e3245 x (s x y))))
theorem e3247 [Identities X] (x y : X) : (s x (x*(b (b (b x y) (1:X)) (1:X)))) = (b (b (s x y) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e3246 x y))) (e165 x (b (b (s x y) (1:X)) (1:X))))
theorem e3248 [Identities X] (x y : X) : (s x ((b (b (s y x) (1:X)) (1:X))*x)) = (b (b (s x y) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e1549 y x)))) (e3247 x y))
theorem e3249 [Identities X] (x y : X) : (s x ((b (b y (1:X)) (1:X))*x)) = (b (b (s x (y*x)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x ((b (b j (1:X)) (1:X))*x))) (e15 y x))) (e3248 x (y*x)))
theorem e3250 [Identities X] (x y : X) : (R (b x (1:X)) x y) = (s y ((b (b x (1:X)) (1:X))*y)) :=
  (Eq.symm (Eq.trans (e3249 y x) (Eq.symm (e1546 x y))))
theorem e3251 [Identities X] (x y : X) : (b (R (b x (1:X)) x y) y) = ((b (b x (1:X)) (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (Eq.symm (e3250 x y)))) (e97 y ((b (b x (1:X)) (1:X))*y)))
theorem e3252 [Identities X] (x y : X) : (b (R x (s (1:X) x) y) y) = ((b (b (s (1:X) x) (1:X)) (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j (s (1:X) x) y) y)) (e97 (1:X) x))) (e3251 (s (1:X) x) y))
theorem e3253 [Identities X] (x y : X) : (b (R x (s (1:X) x) y) y) = ((b x (1:X))*y) :=
  (Eq.trans (e3252 x y) (congrArg (fun j : X => ((b j (1:X))*y)) (e97 (1:X) x)))
theorem e3254 [Identities X] (x y : X) : (R x (s (1:X) x) y) = (s y ((b x (1:X))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (e3253 x y))) (e165 y (R x (s (1:X) x) y))))
theorem e3255 [Identities X] (x y : X) : (R x (s (1:X) x) y) = (R x (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (e2073 x y) (Eq.symm (e3254 x y))))
theorem e3256 [Identities X] (x y : X) : (L (R x (b x (1:X)) y) (b x (1:X)) x) = (R (s (1:X) (s (1:X) x)) (s (1:X) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) x)) (e3255 x y))) (e1400 x (s (1:X) x) y))
theorem e3257 [Identities X] (x y : X) : (R (s (1:X) (s (1:X) x)) (s (1:X) x) y) = (R (s (1:X) (s (1:X) x)) (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (e3256 x y)) (e1400 x (b x (1:X)) y))
theorem e3258 [Identities X] (x y : X) : (x*(R (s (1:X) y) y (b y x))) = (b y (T x (b y (1:X)))) :=
  (Eq.symm (Eq.trans (e2158 y x) (congrArg (fun j : X => (x*j)) (Eq.symm (e635 y x)))))
theorem e3259 [Identities X] (x y : X) : (x*(R (s (1:X) (s (1:X) y)) (s (1:X) y) (b (s (1:X) y) x))) = (b (s (1:X) y) (T x y)) :=
  (Eq.trans (e3258 x (s (1:X) y)) (congrArg (fun j : X => (b (s (1:X) y) (T x j))) (e97 (1:X) y)))
theorem e3260 [Identities X] (x y : X) : (x*(R (s (1:X) (s (1:X) y)) (b y (1:X)) (b (s (1:X) y) x))) = (b (s (1:X) y) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3257 y (b (s (1:X) y) x)))) (e3259 x y))
theorem e3261 [Identities X] (x y : X) : (R (s (1:X) (s (1:X) x)) (b x (1:X)) (b (s (1:X) x) y)) = (s (b (s (1:X) x) y) y) :=
  (Eq.trans (Eq.symm (e3257 x (b (s (1:X) x) y))) (e635 (s (1:X) x) y))
theorem e3262 [Identities X] (x y : X) : (b (b (s (1:X) x) y) (y*(R (s (1:X) (s (1:X) x)) (b x (1:X)) (b (s (1:X) x) y)))) = (K y (s (b (s (1:X) x) y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s (1:X) x) y) (y*j))) (Eq.symm (e3261 x y)))) (e205 (b (s (1:X) x) y) y))
theorem e3263 [Identities X] (x y : X) : (x*(b (b (b x (b (s (1:X) y) x)) (1:X)) (1:X))) = (b (b y (1:X)) x) :=
  (Eq.trans (e3245 x (s (1:X) y)) (congrArg (fun j : X => (b (b j (1:X)) x)) (e97 (1:X) y)))
theorem e3264 [Identities X] (x y : X) : (b (b (s (b (s (1:X) x) y) y) (1:X)) (1:X)) = (s (b (b x (1:X)) y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e3263 y x))) (e3235 y (b (s (1:X) x) y))))
theorem e3265 [Identities X] (x y z : X) : (K x (s (b (s (1:X) y) z) z)) = (K x (s (b (b y (1:X)) z) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3264 y z))) (e2432 x (s (b (s (1:X) y) z) z))))
theorem e3266 [Identities X] (x y : X) : (b (b (s (1:X) x) y) (y*(R (s (1:X) (s (1:X) x)) (b x (1:X)) (b (s (1:X) x) y)))) = (K y (s (b (b x (1:X)) y) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3262 x y))) (e3265 y x y))
theorem e3267 [Identities X] (x y : X) : (K x (s (b (b y (1:X)) x) x)) = (b (b (s (1:X) y) x) (b (s (1:X) y) (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s (1:X) y) x) j)) (e3260 x y))) (e3266 y x)))
theorem e3268 [Identities X] (x y : X) : (b (b (b x (1:X)) (1:X)) ((K x (b x (1:X)))*y)) = (b x y) :=
  (e874 (K x (b x (1:X))) x y (b (b x (1:X)) (1:X)) (b x y) (e943 x (b x y)))
theorem e3269 [Identities X] (x y : X) : (b (b (b x (1:X)) (1:X)) (b (b x (1:X)) y)) = (b x (b (s (1:X) x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b x (1:X)) (1:X)) j)) (e1984 x y))) (e3268 x (b (s (1:X) x) y)))
theorem e3270 (x y z : X) : ((b x y)*x) = (y*z) → (K (b x y) x) = z :=
  fun h1 => (e24 y (K (b x y) x) z (Eq.trans (e7 y x) h1))
theorem e3271 [Identities X] (x y z : X) : ((b (b (b x (1:X)) (1:X)) y)*(b (b x (1:X)) (1:X))) = (y*z) → (K (b x y) x) = z :=
  fun h1 => (e3270 x y z (Eq.trans (Eq.symm (e2087 x y)) h1))
theorem e3272 [Identities X] (x y : X) : (K (b (b (b x (1:X)) (1:X)) y) (b (b x (1:X)) (1:X))) = (K (b x y) x) :=
  (Eq.symm (e3271 x y (K (b (b (b x (1:X)) (1:X)) y) (b (b x (1:X)) (1:X))) (Eq.symm (e7 y (b (b x (1:X)) (1:X))))))
theorem e3273 [Identities X] (x y : X) : (K (b (b (b x (1:X)) (1:X)) y) x) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (e2432 (b (b (b x (1:X)) (1:X)) y) x)) (e3272 x y))
theorem e3274 [Identities X] (x y : X) : (K (b x (b (s (1:X) x) y)) x) = (K (b x (b (b x (1:X)) y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e3269 x y))) (e3273 x (b (b x (1:X)) y)))
theorem e3275 [Identities X] (x y z : X) : (L (T (b x y) z) x (s (1:X) x)) = (T ((s (1:X) x)*y) z) :=
  (Eq.trans (e41 (b x y) z x (s (1:X) x)) (congrArg (fun j : X => (T j z)) (e428 x y)))
theorem e3276 [Identities X] (x y z : X) : (b (s (1:X) x) (T ((s (1:X) x)*y) z)) = (x*(T (b x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e3275 x y z))) (e274 x (T (b x y) z)))
theorem e3277 [Identities X] (x y z : X) : (x*(T (b x (b (s (1:X) x) y)) z)) = (b (s (1:X) x) (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (T j z))) (e3 (s (1:X) x) y))) (e3276 x (b (s (1:X) x) y) z)))
theorem e3278 (x y : X) : (b x (y*(T (b y x) y))) = (K (b y x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e23 y (b y x))))) (e725 x y))
theorem e3279 [Identities X] (x y : X) : (b (b (s (1:X) x) y) (b (s (1:X) x) (T y x))) = (K (b x (b (s (1:X) x) y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s (1:X) x) y) j)) (e3277 x y x))) (e3278 (b (s (1:X) x) y) x))
theorem e3280 [Identities X] (x y : X) : (b (b (s (1:X) x) y) (b (s (1:X) x) (T y x))) = (K (b x (b (b x (1:X)) y)) x) :=
  (Eq.trans (e3279 x y) (e3274 x y))
theorem e3281 [Identities X] (x y : X) : (K (b x (b (b x (1:X)) y)) x) = (K y (s (b (b x (1:X)) y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e3267 y x))) (e3280 x y)))
theorem e3282 [Identities X] (x y : X) : (K (b x (b (b x (1:X)) y)) x) = (K y (b (b x (1:X)) (1:X))) :=
  (Eq.trans (e3281 x y) (e3233 y (b x (1:X))))
theorem e3283 [Identities X] (x y : X) : (K (b x (b (b x (1:X)) y)) x) = (K y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e3282 x y))) (e2432 y x))
theorem e3284 [Identities X] (x y : X) : (K ((b x (1:X))*y) x) = (K (b x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) x)) (e9 (b x (1:X)) y))) (e3283 x ((b x (1:X))*y))))
theorem e3285 [Identities X] (x y : X) : ((x*(K y (b y (1:X))))*y) = (x*(T y (b y (1:X)))) :=
  (Eq.trans (e864 x y) (congrArg (fun j : X => (x*j)) (Eq.symm (e145 y (1:X)))))
theorem e3286 [Identities X] (x y : X) : (((K x (b x (1:X)))*y)*x) = (y*(T x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e944 x y)))) (e3285 y x))
theorem e3287 [Identities X] (x y : X) : (b ((T x (b x (1:X)))*y) (((K x (b x (1:X)))*y)*x)) = (K ((K x (b x (1:X)))*y) x) :=
  (Eq.symm (Eq.trans (e5 ((K x (b x (1:X)))*y) x) (congrArg (fun j : X => (b j (((K x (b x (1:X)))*y)*x))) (e1811 x y))))
theorem e3288 [Identities X] (x y : X) : (b ((T x (b x (1:X)))*y) (y*(T x (b x (1:X))))) = (K ((K x (b x (1:X)))*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T x (b x (1:X)))*y) j)) (e3286 x y))) (e3287 x y))
theorem e3289 [Identities X] (x y : X) : (K ((K x (b x (1:X)))*y) x) = (K y (T x (b x (1:X)))) :=
  (Eq.symm (Eq.trans (e5 y (T x (b x (1:X)))) (e3288 x y)))
theorem e3290 [Identities X] (x y : X) : (K ((K x (b x (1:X)))*y) x) = (K y (b (b x (1:X)) (1:X))) :=
  (Eq.trans (e3289 x y) (congrArg (fun j : X => (K y j)) (e145 x (1:X))))
theorem e3291 [Identities X] (x y : X) : (K ((K x (b x (1:X)))*y) x) = (K y x) :=
  (Eq.trans (e3290 x y) (e2432 y x))
theorem e3292 [Identities X] (x y : X) : (K ((s (1:X) x)*y) x) = (K ((b x (1:X))*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e1817 x y))) (e3291 x ((b x (1:X))*y)))
theorem e3293 [Identities X] (x y : X) : (K ((s (1:X) x)*y) x) = (K (b x y) x) :=
  (Eq.trans (e3292 x y) (e3284 x y))
theorem e3294 [Identities X] (x y : X) : (K (b (b x (1:X)) y) (b x (1:X))) = (K (x*y) (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*y) (b x (1:X)))) (e165 (1:X) x))) (e3293 (b x (1:X)) y)))
theorem e3295 [Identities X] (x y : X) : (K (x*y) (b y (1:X))) = (K (y*x) (b y (1:X))) :=
  (Eq.trans (Eq.symm (e3224 y x)) (e3294 y x))
theorem e3296 [Identities X] (x y : X) : (K x y) = (s y (T y x)) :=
  (Eq.symm (Eq.trans (e1028 y x) (Eq.symm (e2347 x y))))
theorem e3297 [Identities X] (x y : X) : (x*(K (b x (s x (T x y))) x)) = (s (1:X) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e1117 x y)))) (e163 x))
theorem e3298 [Identities X] (x y : X) : (x*(K (b (T x y) (1:X)) x)) = (s (1:X) (s (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K j x))) (e1110 x y))) (e3297 x y))
theorem e3299 [Identities X] (x y : X) : (K (b (T x y) (1:X)) x) = (T (K (b x (1:X)) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e1110 x y))) (e1116 x y))
theorem e3300 [Identities X] (x y : X) : ((T x y)*((b (T x y) (1:X))*x)) = (x*(K (b x (s x (T x y))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e122 x (T x y))))) (e1047 x y (b (T x y) (1:X)))))
theorem e3301 [Identities X] (x y : X) : (L x (b (T x y) (1:X)) (T x y)) = (x*(K (b x (s x (T x y))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3300 x y)) (e246 (T x y) x)))
theorem e3302 [Identities X] (x y : X) : (L x (b (T x y) (1:X)) (T x y)) = (x*(T (K (b x (1:X)) x) y)) :=
  (Eq.trans (e3301 x y) (congrArg (fun j : X => (x*j)) (e1116 x y)))
theorem e3303 [Identities X] (x y : X) : (L (s (x*y) x) (b y (1:X)) y) = (s (x*(s (1:X) (s (1:X) y))) x) :=
  (Eq.trans (e79 x y (b y (1:X)) y) (congrArg (fun j : X => (s (x*j) x)) (e678 y)))
theorem e3304 [Identities X] (x y : X) : (L x (b (T x y) (1:X)) (T x y)) = (s (y*(s (1:X) (s (1:X) (T x y)))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (T x y) (1:X)) (T x y))) (e65 y x))) (e3303 y (T x y)))
theorem e3305 [Identities X] (x y : X) : (s (x*(s (1:X) (s (1:X) (T y x)))) x) = (y*(T (K (b y (1:X)) y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3302 y x)) (e3304 y x)))
theorem e3306 [Identities X] (x y : X) : (b (b x (x*y)) (s (x*y) x)) = ((s (x*y) x)*(b y (1:X))) :=
  (Eq.symm (e2 (b x (x*y)) (b (b x (x*y)) (s (x*y) x)) ((s (x*y) x)*(y*(b y (1:X)))) ((s (x*y) x)*(b y (1:X))) (e36 (b x (x*y)) (s (x*y) x) y) (e410 x y (b y (1:X)))))
theorem e3307 [Identities X] (x y : X) : (b (b x (x*(s (1:X) (s (1:X) (T y x))))) (y*(T (K (b y (1:X)) y) x))) = ((s (x*(s (1:X) (s (1:X) (T y x)))) x)*(b (s (1:X) (s (1:X) (T y x))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (x*(s (1:X) (s (1:X) (T y x))))) j)) (e3305 x y))) (e3306 x (s (1:X) (s (1:X) (T y x)))))
theorem e3308 [Identities X] (x y : X) : (b (b x (x*(s (1:X) (s (1:X) (T y x))))) (y*(T (K (b y (1:X)) y) x))) = ((s (x*(s (1:X) (s (1:X) (T y x)))) x)*(s (1:X) (T y x))) :=
  (Eq.trans (e3307 x y) (congrArg (fun j : X => ((s (x*(s (1:X) (s (1:X) (T y x)))) x)*j)) (e97 (1:X) (s (1:X) (T y x)))))
theorem e3309 [Identities X] (x y : X) : (b (b x (x*(s (1:X) (s (1:X) (T y x))))) (y*(T (K (b y (1:X)) y) x))) = ((s (1:X) (T y x))*(s (x*(b (s (1:X) (T y x)) (1:X))) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3308 x y))) (e68 x (1:X) (s (1:X) (T y x))))
theorem e3310 [Identities X] (x y : X) : (b (b x (x*(s (1:X) (s (1:X) (T y x))))) (y*(T (K (b y (1:X)) y) x))) = ((s (1:X) (T y x))*(s (x*(T y x)) x)) :=
  (Eq.trans (e3309 x y) (congrArg (fun j : X => ((s (1:X) (T y x))*(s (x*j) x))) (e97 (1:X) (T y x))))
theorem e3311 [Identities X] (x y : X) : (b (b x (x*(s (1:X) (s (1:X) (T y x))))) (y*(T (K (b y (1:X)) y) x))) = ((s (1:X) (T y x))*y) :=
  (Eq.trans (e3310 x y) (congrArg (fun j : X => ((s (1:X) (T y x))*j)) (e65 x y)))
theorem e3312 [Identities X] (x y : X) : (b (b x (x*(s (1:X) (s (1:X) (T y x))))) (y*(T (K (b y (1:X)) y) x))) = (s y (T y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3311 x y))) (e394 y x))
theorem e3313 [Identities X] (x y : X) : (b (s (1:X) (s (1:X) (T x y))) (x*(T (K (b x (1:X)) x) y))) = (s x (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(T (K (b x (1:X)) x) y)))) (e9 y (s (1:X) (s (1:X) (T x y)))))) (e3312 y x))
theorem e3314 [Identities X] (x y : X) : (b (s (1:X) (s (1:X) (T x y))) (x*(K (b (T x y) (1:X)) x))) = (s x (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (s (1:X) (T x y))) (x*j))) (Eq.symm (e3299 x y)))) (e3313 x y))
theorem e3315 [Identities X] (x y : X) : (b (T (s (1:X) (s (1:X) x)) y) (x*(K (b (T x y) (1:X)) x))) = (s x (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(K (b (T x y) (1:X)) x)))) (e1124 x y))) (e3314 x y))
theorem e3316 [Identities X] (x y : X) : (b (T (s (1:X) (s (1:X) x)) y) (s (1:X) (s (1:X) x))) = (s x (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (s (1:X) (s (1:X) x)) y) j)) (e3298 x y))) (e3315 x y))
theorem e3317 [Identities X] (x y : X) : (b (T (s (1:X) x) y) (s (1:X) (s (1:X) (b x (1:X))))) = (s (b x (1:X)) (T (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (s (1:X) j) y) (s (1:X) (s (1:X) (b x (1:X)))))) (e165 (1:X) x))) (e3316 (b x (1:X)) y))
theorem e3318 [Identities X] (x y : X) : (s (b x (1:X)) (T (b x (1:X)) y)) = (b (T (s (1:X) x) y) (s (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (s (1:X) x) y) (s (1:X) j))) (e165 (1:X) x))) (e3317 x y)))
theorem e3319 (x y z u : X) : ((b (s x y) x)*z) = u → (b y u) = z :=
  fun h1 => (e117 y z u (Eq.trans (Eq.symm (e350 x y z)) h1))
theorem e3320 [Identities X] (x y : X) : (b (T (s (1:X) x) y) (s (1:X) x)) = (b x (b (T (s (1:X) x) y) (1:X))) :=
  (Eq.symm (e3319 (1:X) x (b (T (s (1:X) x) y) (s (1:X) x)) (b (T (s (1:X) x) y) (1:X)) (e1230 (s (1:X) x) y)))
theorem e3321 [Identities X] (x y : X) : (s (b x (1:X)) (T (b x (1:X)) y)) = (b x (b (T (s (1:X) x) y) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3318 x y))) (e3320 x y))
theorem e3322 [Identities X] (x y : X) : (b x (b (T (s (1:X) x) y) (1:X))) = (K y (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e3296 y (b x (1:X))))) (e3321 x y)))
theorem e3323 [Identities X] (x y : X) : (b (T (s (1:X) x) y) (1:X)) = (x*(K y (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3322 x y))) (e3 x (b (T (s (1:X) x) y) (1:X)))))
theorem e3324 [Identities X] (x y z : X) : (K x (b (T (s (1:X) y) z) (1:X))) = (T (K x y) z) :=
  (Eq.trans (e2498 x (s (1:X) y) z) (congrArg (fun j : X => (T (K x j) z)) (e97 (1:X) y)))
theorem e3325 [Identities X] (x y z : X) : (K x (y*(K z (b y (1:X))))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3323 y z))) (e3324 x y z))
theorem e3326 [Identities X] (x y z : X) : (K x (y*(K (y*z) (b y (1:X))))) = (T (K x y) (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e3295 z y))) (e3325 x y (z*y)))
theorem e3327 [Identities X] (x y z : X) : (T (K x y) (z*y)) = (T (K x y) (y*z)) :=
  (Eq.trans (Eq.symm (e3326 x y z)) (e3325 x y (y*z)))
theorem e3328 [Identities X] (x y z : X) : ((T (K x y) (z*y))*(K y x)) = (K (K x y) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (Eq.symm (e3327 x y z)))) (e2540 x y (y*z)))
theorem e3329 [Identities X] (x y z : X) : (K (K x y) (y*z)) = (K (z*y) (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2538 x y (z*y))) (e3328 x y z)))
theorem e3330 [Identities X] (x y z : X) : (K (x*y) (K y z)) = (K (y*x) (K y z)) :=
  (Eq.trans (Eq.symm (e3329 z y x)) (e2541 z y (y*x)))
theorem e3331 [Identities X] (x y z : X) : (K (x*y) (K y z)) = (K x (K y z)) :=
  (Eq.trans (e3330 x y z) (e3193 y x z))
theorem e3332 [Identities X] (x y z : X) : (K x (K y (z*x))) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2590 x y (z*x)))) (e3331 z x y))
theorem e3333 [Identities X] (x y z : X) : (K x (K y (z*x))) = (K y (K z x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3332 x y z))) (e2590 z x y))
theorem e3334 [Identities X] (x y z : X) : (K x (K y (z*y))) = (K x (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3333 y x z)) (e2620 y x (z*y))))
theorem e3335 [Identities X] (x y z : X) : (K x (K y (z*y))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3334 x y z))) (e3184 x z y))
theorem e3336 [Identities X] (x y z : X) : (K x (K y (s z y))) = (K x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e17 z y))) (e3335 x y (s z y))))
theorem e3337 [Identities X] (x y z : X) : (K x (K y (b y z))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3189 y z))) (e3336 x y z))
theorem e3338 [Identities X] (x y z : X) : ((K x (s y z))*(K (b z y) x)) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3188 x y z))) (e3337 x z y))
theorem e3339 [Identities X] (x y z : X) : ((K x (K y z))*(K x (b y z))) = (K x (s z y)) :=
  (e2501 (K x (s z y)) (b y z) x (K x (K y z)) (e3338 x z y))
theorem e3340 [Identities X] (x y z u : X) : (x*((K y (K z x))*u)) = ((T x (K y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*u))) (Eq.symm (e2590 y z x)))) (e2560 x (K y z) u))
theorem e3341 [Identities X] (x y z : X) : ((T x (K y z))*(K y (b z x))) = (x*(K y (s x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3339 y z x))) (e3340 x y z (K y (b z x)))))
theorem e3342 [Identities X] (x y z : X) : (T (K x (b y z)) z) = (K x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e2837 x z y))) (e2593 x (s z y) z))
theorem e3343 [Identities X] (x y z : X) : ((K x (b y z))*z) = (z*(K x (s z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e3342 x y z))) (e23 z (K x (b y z)))))
theorem e3344 [Identities X] (x y z : X) : ((T x (K y z))*(K y (b z x))) = ((K y (b z x))*x) :=
  (Eq.symm (Eq.trans (e3343 y z x) (Eq.symm (e3341 x y z))))
theorem e3345 [Identities X] (x y z : X) : (T x (K y (b z x))) = (T x (K y z)) :=
  (Eq.symm (e16 (T x (K y (b z x))) (K y (b z x)) ((K y (b z x))*x) (T x (K y z)) (e3180 x y (b z x)) (e3344 x y z)))
theorem e3346 [Identities X] (x y z : X) : (x*(K x (K y z))) = (T x (K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2590 y z x))) (e2621 x y z))
theorem e3347 [Identities X] (x y z : X) : (T x (K y (b z x))) = (x*(K x (K z y))) :=
  (Eq.symm (Eq.trans (e3346 x z y) (Eq.symm (e3345 x y z))))
theorem e3348 [Identities X] (x y z : X) : (K x (K y (b z x))) = (K x (K z y)) :=
  (e3144 x (K y (b z x)) (K x (K z y)) (e3347 x y z))
theorem e3349 [Identities X] (x y z : X) : (K x (K (s x y) z)) = (K x (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K z j))) (e97 x y))) (e3348 x z (s x y))))
theorem e3350 [Identities X] (x y z : X) : (K x (K y (s y z))) = (K y (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3349 y z x)) (e2590 y (s y z) x)))
theorem e3351 [Identities X] (x y z : X) : (K x (K y (s y z))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3350 x y z))) (e2620 y x z))
theorem e3352 [Identities X] (x y z : X) : (K x (K y (s (1:X) z))) = (K x (K y (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3179 y y z))) (e3351 x y (z*y)))
theorem e3353 [Identities X] (x y z : X) : (K x (K y (s (1:X) z))) = (K x (K z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3352 x y z))) (e3334 x y z))
theorem e3354 [Identities X] (x y z : X) : (K x (K (b y (1:X)) z)) = (K x (K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K z j))) (e165 (1:X) y))) (e3353 x z (b y (1:X)))))
theorem e3355 [Identities X] (x y z : X) : ((K x (K y z))*z) = (T z (K x y)) :=
  (Eq.symm (Eq.trans (e2563 z (K x y)) (congrArg (fun j : X => (j*z)) (Eq.symm (e2590 x y z)))))
theorem e3356 [Identities X] (x y z : X) : (T x (K y (b z (1:X)))) = ((K y (K x z))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e3354 y z x))) (e3355 y (b z (1:X)) x)))
theorem e3357 [Identities X] (x y z : X) : ((K x (K y z))*y) = (T y (K x z)) :=
  (Eq.symm (Eq.trans (e2563 y (K x z)) (congrArg (fun j : X => (j*y)) (e2620 y x z))))
theorem e3358 [Identities X] (x y z : X) : (T x (K y (b z (1:X)))) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3356 x y z))) (e3357 y x z))
theorem e3359 [Identities X] (x y z : X) : (T (T x y) (K y z)) = (T x (T y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (e3358 (T x y) y z)) (e2581 x y (b z (1:X))))
theorem e3360 [Identities X] (x y z : X) : (T x (T y (b z (1:X)))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (e3359 x y z)) (e2581 x y z))
theorem e3361 [Identities X] (x y z : X) : (T x (T y (b z (1:X)))) = (x*(K x (T y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3360 x y z))) (e2349 x (T y z)))
theorem e3362 [Identities X] (x y z : X) : (K x (T y (b z (1:X)))) = (K x (T y z)) :=
  (e3144 x (T y (b z (1:X))) (K x (T y z)) (e3361 x y z))
theorem e3363 [Identities X] (x y z u : X) : (K x (T y (b z u))) = (K x (T y (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2628 y u z))) (e3362 x y (b u z)))
theorem e3364 [Identities X] (x y z : X) : ((K x (T y z))*(z*x)) = ((z*x)*(K x y)) :=
  (Eq.symm (Eq.trans (e2442 z x y) (Eq.symm (e2760 x y z))))
theorem e3365 [Identities X] (x y z : X) : (K x (T y (z*x))) = (K x (T y z)) :=
  (Eq.symm (e16 (K x (T y (z*x))) (z*x) ((z*x)*(K x y)) (K x (T y z)) (e2595 x y (z*x)) (e3364 x y z)))
theorem e3366 [Identities X] (x y z : X) : (K x (T y (s z x))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e17 z x))) (e3365 x y (s z x))))
theorem e3367 [Identities X] (x y z : X) : (K x (T y (b z (1:X)))) = (K x (T y (b z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1751 y z x))) (e3366 x y (b z x)))
theorem e3368 [Identities X] (x y z : X) : (K x (T y (b z x))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3362 x y z)) (e3367 x y z)))
theorem e3369 [Identities X] (x y z : X) : (K x (T y (b x z))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (e3363 x y z x)) (e3368 x y z))
theorem e3370 [Identities X] (x y z : X) : (K x (T y (x*z))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e9 x z))) (e3369 x y (x*z))))
theorem e3371 [Identities X] (x y z : X) : (K x (b y (b z (x*y)))) = (K x (T (b z x) y)) :=
  (Eq.trans (Eq.symm (e3176 x z y)) (e3370 x (b z x) y))
theorem e3372 [Identities X] (x y z u w v5 : X) : (K x ((L (K y z) u w)*(b v5 (x*(L (K z y) u w))))) = (K x (T (b v5 x) (L (K z y) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3073 z y u w (b v5 (x*(L (K z y) u w)))))) (e3371 x (L (K z y) u w) v5))
theorem e3373 [Identities X] (x y z u : X) : (K (x*(y*(K z u))) z) = (K (x*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e37 x y (K z u)))) (e2966 (x*y) z u y x))
theorem e3374 [Identities X] (x y z u : X) : (K (x*((K y z)*u)) y) = (K (x*u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) y)) (e2557 u y z))) (e3373 x u y (T z u)))
theorem e3375 [Identities X] (x y z u : X) : (s (L x y z) (L (x*(K u x)) y z)) = (K (L x y z) u) :=
  (Eq.symm (Eq.trans (e3045 (L x y z) u) (congrArg (fun j : X => (s (L x y z) j)) (Eq.symm (e3131 x u y z)))))
theorem e3376 [Identities X] (x y z u w v5 : X) : (K (L x y z) (u*((K x w)*v5))) = (s (L x y z) (L (x*(K (u*v5) x)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L x y z) (L (x*j) y z))) (e3374 u x w v5))) (e3375 x y z (u*((K x w)*v5)))))
theorem e3377 [Identities X] (x y z u w v5 : X) : (K (L x y z) (u*((K x w)*v5))) = (K (L x y z) (u*v5)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3376 x y z u w v5))) (e3375 x y z (u*v5)))
theorem e3378 [Identities X] (x y z u w : X) : (K (L x y z) ((K u x)*w)) = (K (L x y z) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) j)) (e2615 u x w))) (e3377 x y z (K u x) u w)))
theorem e3379 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) ((L (K u x) w v5)*v6)) = (K (L x y z) v6) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) (j*v6))) (e3062 u w v5 x))) (e3378 x y z (s (1:X) (L (s (1:X) u) w v5)) v6))
theorem e3380 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (b u ((L x y z)*(L (K x w) v5 v6)))) = (K (L x y z) (T (b u (L x y z)) (L (K x w) v5 v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3372 (L x y z) w x v5 v6 u)) (e3379 x y z w v5 v6 (b u ((L x y z)*(L (K x w) v5 v6))))))
theorem e3381 [Identities X] (x y z : X) : (K x (b y ((y*z)*x))) = (K x (x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3124 x z y)) (e3119 x z y)))
theorem e3382 [Identities X] (x y z : X) : (K x (b y (z*x))) = (K x (x*(b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (j*x)))) (e3 y z))) (e3381 x y (b y z)))
theorem e3383 [Identities X] (x y z : X) : (K x (b y (x*z))) = (K x (x*(b y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3382 x y z)) (e2896 x y z)))
theorem e3384 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (T (b u (L x y z)) (L (K x w) v5 v6))) = (K (L x y z) ((L x y z)*(b u (L (K x w) v5 v6)))) :=
  (Eq.trans (Eq.symm (e3380 x y z u w v5 v6)) (e3383 (L x y z) u (L (K x w) v5 v6)))
theorem e3385 [Identities X] (x y : X) : ((K x y)*(K y x)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2399 x y))) (e3 (K x y) (1:X)))
theorem e3386 [Identities X] (x y z : X) : ((K x y)*z) = (1:X) → (K y x) = z :=
  fun h1 => (e24 (K x y) (K y x) z (Eq.trans (e3385 x y) (Eq.symm h1)))
theorem e3387 [Identities X] (x y : X) : (T x (K (s (1:X) y) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K (s (1:X) y) j))) (e97 (1:X) y))) (e577 x (s (1:X) y)))
theorem e3388 [Identities X] (x y : X) : ((K (s (1:X) x) x)*y) = (y*(K (s (1:X) x) x)) :=
  (Eq.symm (e373 (K (s (1:X) x) x) y ((K (s (1:X) x) x)*y) (e3387 (((K (s (1:X) x) x)*y)*(s (1:X) (K (s (1:X) x) x))) x)))
theorem e3389 [Identities X] (x y z : X) : (L x y (K (s (1:X) z) z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y (K (s (1:X) z) j))) (e97 (1:X) z))) (e1571 x y (s (1:X) z)))
theorem e3390 [Identities X] (x y z : X) : (((K (s (1:X) x) x)*y)*z) = ((K (s (1:X) x) x)*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K (s (1:X) x) x)*y)*j)) (e3389 z y x))) (e37 (K (s (1:X) x) x) y z))
theorem e3391 [Identities X] (x y z : X) : ((x*(K (s (1:X) y) y))*z) = ((K (s (1:X) y) y)*(x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e3388 y x))) (e3390 y x z))
theorem e3392 [Identities X] (x y z : X) : (R x y (K (s (1:X) z) z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (Eq.symm (e567 z)))) (e2017 x y z))
theorem e3393 [Identities X] (x y z : X) : ((x*y)*(K (s (1:X) z) z)) = (x*(y*(K (s (1:X) z) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(K (s (1:X) z) z)))) (e3392 x y z))) (e72 x y (K (s (1:X) z) z))))
theorem e3394 (x y z : X) : (b (x*((T y x)*z)) ((y*x)*z)) = (a x (T y x) z) :=
  (Eq.symm (Eq.trans (e267 x (T y x) z) (congrArg (fun j : X => (b (x*((T y x)*z)) (j*z))) (e23 x y))))
theorem e3395 [Identities X] (x y z : X) : (b (((T x (K (s (1:X) y) y))*z)*(K (s (1:X) y) y)) ((x*(K (s (1:X) y) y))*z)) = (a (K (s (1:X) y) y) (T x (K (s (1:X) y) y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*(K (s (1:X) y) y))*z))) (e3388 y ((T x (K (s (1:X) y) y))*z)))) (e3394 (K (s (1:X) y) y) x z))
theorem e3396 [Identities X] (x y z : X) : (b ((x*y)*(K (s (1:X) z) z)) ((x*(K (s (1:X) z) z))*y)) = (a (K (s (1:X) z) z) (T x (K (s (1:X) z) z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((j*y)*(K (s (1:X) z) z)) ((x*(K (s (1:X) z) z))*y))) (e3387 x z))) (e3395 x z y))
theorem e3397 [Identities X] (x y z : X) : (b ((x*y)*(K (s (1:X) z) z)) ((x*(K (s (1:X) z) z))*y)) = (a (K (s (1:X) z) z) x y) :=
  (Eq.trans (e3396 x y z) (congrArg (fun j : X => (a (K (s (1:X) z) z) j y)) (e3387 x z)))
theorem e3398 [Identities X] (x y z : X) : (b (x*(y*(K (s (1:X) z) z))) ((x*(K (s (1:X) z) z))*y)) = (a (K (s (1:X) z) z) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*(K (s (1:X) z) z))*y))) (e3393 x y z))) (e3397 x y z))
theorem e3399 [Identities X] (x y z : X) : (b (x*(y*(K (s (1:X) z) z))) ((K (s (1:X) z) z)*(x*y))) = (a (K (s (1:X) z) z) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K (s (1:X) z) z))) j)) (e3391 x z y))) (e3398 x y z))
theorem e3400 [Identities X] (x y z : X) : (a (K (s (1:X) x) x) y z) = (1:X) :=
  (e2736 z y (K (s (1:X) x) x) (e3389 z y x))
theorem e3401 [Identities X] (x y z : X) : (b (x*(y*(K (s (1:X) z) z))) ((K (s (1:X) z) z)*(x*y))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e3399 x y z))) (e3400 z x y))
theorem e3402 [Identities X] (x y z : X) : (b (x*(y*(K (s (1:X) z) z))) ((x*(K (s (1:X) z) z))*y)) = (a x (K (s (1:X) z) z) y) :=
  (Eq.symm (Eq.trans (e267 x (K (s (1:X) z) z) y) (congrArg (fun j : X => (b (x*j) ((x*(K (s (1:X) z) z))*y))) (e3388 z y))))
theorem e3403 [Identities X] (x y z : X) : (b (x*(y*(K (s (1:X) z) z))) ((K (s (1:X) z) z)*(x*y))) = (a x (K (s (1:X) z) z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K (s (1:X) z) z))) j)) (e3391 x z y))) (e3402 x y z))
theorem e3404 [Identities X] (x y z : X) : (a x (K (s (1:X) y) y) z) = (1:X) :=
  (Eq.symm (Eq.trans (Eq.symm (e3401 x z y)) (e3403 x z y)))
theorem e3405 [Identities X] (x y z : X) : (a x (K y (b y (1:X))) z) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (K j (b y (1:X))) z)) (e165 (1:X) y))) (e3404 x (b y (1:X)) z))
theorem e3406 [Identities X] (x y z : X) : (L x (K y (b y (1:X))) z) = x :=
  (e265 z (K y (b y (1:X))) x (e3405 z y x))
theorem e3407 [Identities X] (x y z : X) : ((x*(K y (b y (1:X))))*z) = (x*((K y (b y (1:X)))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y (b y (1:X))))*j)) (e3406 z y x))) (e37 x (K y (b y (1:X))) z))
theorem e3408 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(y*z)) = (y*((K x (b x (1:X)))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3407 y x z)) (e1816 y x z)))
theorem e3409 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(y*((K (b x (1:X)) x)*z))) = (y*z) :=
  (Eq.trans (e3408 x y ((K (b x (1:X)) x)*z)) (congrArg (fun j : X => (y*j)) (e1963 x z)))
theorem e3410 [Identities X] (x y z : X) : ((x*y)*(K (b z (1:X)) z)) = (x*((K (b z (1:X)) z)*y)) :=
  (e1455 z (x*((K (b z (1:X)) z)*y)) (x*y) (e3409 z x y))
theorem e3411 (x y z : X) : (b (R x (b x y) z) (y*z)) = ((b x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (b x y) z) (j*z))) (e3 x y))) (e809 x (b x y) z))
theorem e3412 [Identities X] (x y z : X) : (b x (y*(K (b z (1:X)) z))) = ((b x y)*(K (b z (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(K (b z (1:X)) z)))) (e2017 x (b x y) z))) (e3411 x y (K (b z (1:X)) z)))
theorem e3413 [Identities X] (x y z u : X) : (b x (y*((K (b z (1:X)) z)*u))) = ((b x (y*u))*(K (b z (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3410 y u z))) (e3412 x (y*u) z))
theorem e3414 [Identities X] (x y z u : X) : (b (x*y) (x*((K (b z (1:X)) z)*(y*u)))) = ((L u y x)*(K (b z (1:X)) z)) :=
  (Eq.trans (e3413 (x*y) x z (y*u)) (congrArg (fun j : X => (j*(K (b z (1:X)) z))) (Eq.symm (e30 u y x))))
theorem e3415 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(y*z)) = (y*((K (b x (1:X)) x)*z)) :=
  (e1824 x (y*((K (b x (1:X)) x)*z)) (y*z) (e3409 x y z))
theorem e3416 [Identities X] (x y z u : X) : (b (x*y) (x*((K (b z (1:X)) z)*(y*u)))) = (L ((K (b z (1:X)) z)*u) y x) :=
  (Eq.symm (Eq.trans (e30 ((K (b z (1:X)) z)*u) y x) (congrArg (fun j : X => (b (x*y) (x*j))) (Eq.symm (e3415 z y u)))))
theorem e3417 [Identities X] (x y z u : X) : (L ((K (b x (1:X)) x)*y) z u) = ((L y z u)*(K (b x (1:X)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3414 u z x y)) (e3416 u z x y)))
theorem e3418 [Identities X] (x y z u : X) : (L (x*(K (b y (1:X)) y)) z u) = ((L x z u)*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e579 y x))) (e3417 y x z u))
theorem e3419 [Identities X] (x y z : X) : (K (b x (1:X)) (L x y z)) = (K (b x (1:X)) x) :=
  (e2 (L x y z) (K (b x (1:X)) x) (L (x*(K (b x (1:X)) x)) y z) (K (b x (1:X)) (L x y z)) (Eq.symm (e3418 x x y z)) (e2791 x y z (b x (1:X))))
theorem e3420 [Identities X] (x y z : X) : (x*(b (L x y z) (1:X))) = (b (L x y z) x) :=
  (e2 (L x y z) (b (L x y z) x) (x*((L x y z)*(b (L x y z) (1:X)))) (x*(b (L x y z) (1:X))) (e36 (L x y z) x (L x y z)) (e625 x y z (b (L x y z) (1:X))))
theorem e3421 [Identities X] (x y z : X) : (b x (b (L x y z) x)) = (b (L x y z) (1:X)) :=
  (e117 x (b (L x y z) (1:X)) (b (L x y z) x) (e3420 x y z))
theorem e3422 [Identities X] (x y z u : X) : ((L x y z)*(T (b (L x y z) (1:X)) u)) = (L (x*(T (b x (1:X)) u)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e260 x u y z))) (e122 u (L x y z))))
theorem e3423 [Identities X] (x y : X) : (T (x*(T (b x (1:X)) y)) (b x y)) = (K (b y (b x y)) y) :=
  (Eq.trans (e1114 x y (b x y)) (congrArg (fun j : X => (K (b y j) y)) (e451 y x)))
theorem e3424 [Identities X] (x y z : X) : (T ((L x y z)*(T (b (L x y z) (1:X)) x)) (x*(b (L x y z) (1:X)))) = (K (b x (b (L x y z) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((L x y z)*(T (b (L x y z) (1:X)) x)) j)) (Eq.symm (e3420 x y z)))) (e3423 (L x y z) x))
theorem e3425 [Identities X] (x y z : X) : (T (L (x*(T (b x (1:X)) x)) y z) (x*(b (L x y z) (1:X)))) = (K (b x (b (L x y z) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*(b (L x y z) (1:X))))) (e3422 x y z x))) (e3424 x y z))
theorem e3426 [Identities X] (x y z : X) : (T (L ((b x (1:X))*x) y z) (x*(b (L x y z) (1:X)))) = (K (b x (b (L x y z) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (L j y z) (x*(b (L x y z) (1:X))))) (e23 x (b x (1:X))))) (e3425 x y z))
theorem e3427 [Identities X] (x y z : X) : (T (L (K (b x (1:X)) x) y z) (x*(b (L x y z) (1:X)))) = (K (b x (b (L x y z) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (L j y z) (x*(b (L x y z) (1:X))))) (Eq.symm (e27 x)))) (e3426 x y z))
theorem e3428 [Identities X] (x y z : X) : (T (L (K (b x (1:X)) x) y z) (b (L x y z) x)) = (K (b x (b (L x y z) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (L (K (b x (1:X)) x) y z) j)) (e3420 x y z))) (e3427 x y z))
theorem e3429 [Identities X] (x y z : X) : (L (T (K (b x (1:X)) x) (b (L x y z) x)) y z) = (K (b x (b (L x y z) x)) x) :=
  (Eq.trans (e41 (K (b x (1:X)) x) (b (L x y z) x) y z) (e3428 x y z))
theorem e3430 [Identities X] (x y z : X) : (L (T (K (b x (1:X)) x) (b (L x y z) x)) y z) = (K (b (L x y z) (1:X)) x) :=
  (Eq.trans (e3429 x y z) (congrArg (fun j : X => (K j x)) (e3421 x y z)))
theorem e3431 [Identities X] (x y z : X) : (L (K (b x (1:X)) x) y z) = (K (b (L x y z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e1113 x (b (L x y z) x)))) (e3430 x y z))
theorem e3432 [Identities X] (x y z u w : X) : (L (K (b x (1:X)) (L x y z)) u w) = (K (b (L x u w) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (Eq.symm (e3419 x y z)))) (e3431 x u w))
theorem e3433 [Identities X] (x y z u w : X) : (K (b (L x y z) (1:X)) (L x u w)) = (K (b (L x y z) (1:X)) x) :=
  (Eq.trans (Eq.symm (e2383 x (L x u w) y z)) (e3432 x u w y z))
theorem e3434 [Identities X] (x y z : X) : (L (K (s (1:X) x) x) y z) = (K (s (1:X) x) x) :=
  (e230 z y (K (s (1:X) x) x) (K (s (1:X) x) x) (e3393 z y x))
theorem e3435 [Identities X] (x y z : X) : (a x y (K (s (1:X) z) z)) = (1:X) :=
  (e2736 (K (s (1:X) z) z) y x (e3434 z y x))
theorem e3436 [Identities X] (x y z : X) : (a x y (K (b z (1:X)) z)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e567 z))) (e3435 x y z))
theorem e3437 [Identities X] (x y z : X) : (L (K (b x (1:X)) x) y z) = (K (b x (1:X)) x) :=
  (e265 z y (K (b x (1:X)) x) (e3436 z y x))
theorem e3438 [Identities X] (x y z : X) : (K (b (L x y z) (1:X)) x) = (K (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e3437 x y z)) (e3431 x y z)))
theorem e3439 [Identities X] (x y z u w : X) : (K (b (L x y z) (1:X)) x) = (K (b x (1:X)) (L x u w)) :=
  (Eq.trans (e3438 x y z) (Eq.symm (e3419 x u w)))
theorem e3440 [Identities X] (x y z u w v5 v6 : X) : (K (b (L x y z) (1:X)) (L x u w)) = (K (b x (1:X)) (L x v5 v6)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3433 x y z u w))) (e3439 x y z v5 v6))
theorem e3441 [Identities X] (x y z u w v5 v6 : X) : ((K (b (L x y z) (1:X)) (L x u w))*(K (L x v5 v6) (b x (1:X)))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (L x v5 v6) (b x (1:X))))) (Eq.symm (e3440 x y z u w v5 v6)))) (e3385 (b x (1:X)) (L x v5 v6)))
theorem e3442 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (b (L x u w) (1:X))) = (K (L x v5 v6) (b x (1:X))) :=
  (e3386 (b (L x u w) (1:X)) (L x y z) (K (L x v5 v6) (b x (1:X))) (e3441 x u w y z v5 v6))
theorem e3443 [Identities X] (x y z u w : X) : (K (L x y z) (b (L x u w) (1:X))) = (K x (b x (1:X))) :=
  (Eq.trans (e3442 x y z u w (1:X) (1:X)) (congrArg (fun j : X => (K j (b x (1:X)))) (e2343 x (1:X))))
theorem e3444 [Identities X] (x y z : X) : (b (L x y z) (K x (b x (1:X)))) = (s (1:X) (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e3443 x y z y z))) (e1013 (L x y z)))
theorem e3445 [Identities X] (x y z : X) : (b (L x y z) (K x (b x (1:X)))) = (x*(b (L x y z) (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (Eq.symm (e166 x)))) (e674 x y z (s (1:X) x)))
theorem e3446 [Identities X] (x y z : X) : (x*(b (L x y z) (s (1:X) x))) = (s (1:X) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3444 x y z)) (e3445 x y z)))
theorem e3447 [Identities X] (x y z : X) : (b (L x y z) (s (1:X) x)) = (b x (s (1:X) (L x y z))) :=
  (Eq.symm (e117 x (b (L x y z) (s (1:X) x)) (s (1:X) (L x y z)) (e3446 x y z)))
theorem e3448 [Identities X] (x y z : X) : (K x (b y (b x (y*z)))) = (K x (b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3007 x z y)) (e3003 x z y)))
theorem e3449 [Identities X] (x y z : X) : (K x (b y (b x z))) = (K x (b x (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (b x j)))) (e3 y z))) (e3448 x y (b y z)))
theorem e3450 [Identities X] (x y z u : X) : (K x (b x (b (y*(b x z)) u))) = (K x (b (y*z) u)) :=
  (Eq.trans (Eq.symm (e3449 x (y*(b x z)) u)) (e2828 x y z u))
theorem e3451 [Identities X] (x y z u w : X) : (K (L x y z) (b (L x y z) (b (u*(b x (s (1:X) (L x y z)))) w))) = (K (L x y z) (b (u*(s (1:X) x)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) (b (L x y z) (b (u*j) w)))) (e3447 x y z))) (e3450 (L x y z) u (s (1:X) x) w))
theorem e3452 [Identities X] (x y : X) : ((K (b x y) x)*y) = ((b x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x y) x)*j)) (e3 x y))) (e2881 (b x y) x))
theorem e3453 [Identities X] (x y z u : X) : (T x (b (y*(K z x)) u)) = (x*(K x (b y u))) :=
  (Eq.trans (e2349 x (b (y*(K z x)) u)) (congrArg (fun j : X => (x*j)) (e2813 x y z u)))
theorem e3454 [Identities X] (x y z u : X) : (T x (b (y*(K z x)) u)) = (T x (b y u)) :=
  (Eq.symm (Eq.trans (e2349 x (b y u)) (Eq.symm (e3453 x y z u))))
theorem e3455 [Identities X] (x y z u : X) : (T x (b ((K y x)*z) u)) = (T x (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j u))) (e2884 z y x))) (e3454 x z (s z (s z y)) u))
theorem e3456 [Identities X] (x y z : X) : (K x (R y z y)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2340 y z))) (e2491 x (R y z y) z)))
theorem e3457 [Identities X] (x y z u : X) : (K x (s (y*z) ((b u y)*z))) = (R (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x j) y z)) (e165 y u))) (e3157 x y (b u y) z)))
theorem e3458 [Identities X] (x y z u : X) : (K x (R y (b y z) u)) = (R (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e1386 y z u)))) (e3457 x z u y))
theorem e3459 [Identities X] (x y z : X) : (R (K x y) z y) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3456 x y (b y z))) (e3458 x y z y)))
theorem e3460 [Identities X] (x y z : X) : (((K x y)*z)*y) = ((K x y)*(z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*y))) (e3459 x y z))) (e72 (K x y) z y)))
theorem e3461 [Identities X] (x y z : X) : (L x y (K z x)) = x :=
  (e230 (K z x) y x x (e3460 z x y))
theorem e3462 [Identities X] (x y z u : X) : (L (K x y) z (K u y)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3461 y (s z y) u))) (e2489 x y z (K u y))))
theorem e3463 [Identities X] (x y z u : X) : (K (L x y (K z u)) u) = (K x u) :=
  (Eq.symm (Eq.trans (Eq.symm (e3462 x u (y*x) z)) (e2510 x u y (K z u))))
theorem e3464 [Identities X] (x y : X) : (s (K x y) y) = (s (1:X) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (Eq.symm (e2347 x y)))) (e1026 y x))
theorem e3465 [Identities X] (x y : X) : (T x y) = (b (s (K y x) x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e3464 y x)))) (e97 (1:X) (T x y))))
theorem e3466 [Identities X] (x y z u : X) : (T x (L y z (K u x))) = (b (s (K y x) x) (1:X)) :=
  (Eq.trans (e3465 x (L y z (K u x))) (congrArg (fun j : X => (b (s j x) (1:X))) (e3463 y z u x)))
theorem e3467 [Identities X] (x y z u : X) : (T x (L y z (K u x))) = (T x y) :=
  (Eq.symm (Eq.trans (e3465 x y) (Eq.symm (e3466 x y z u))))
theorem e3468 [Identities X] (x y z u : X) : (T x (b ((K y x)*z) ((K y x)*u))) = (T x (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e209 z u (K y x)))) (e3467 x (b z u) z y))
theorem e3469 [Identities X] (x y z u : X) : (T x (b y ((K z x)*u))) = (T x (b y u)) :=
  (Eq.trans (Eq.symm (e3455 x z y ((K z x)*u))) (e3468 x z y u))
theorem e3470 [Identities X] (x y z : X) : (T x (b y ((b x z)*x))) = (T x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y j))) (e3452 x z))) (e3469 x y (b x z) z))
theorem e3471 [Identities X] (x y z : X) : (R (b (s x y) z) (s x y) y) = (T (s (z*y) x) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s x y))) (e179 z x y))) (e133 z (s x y) (s x y) y)))
theorem e3472 [Identities X] (x y z u : X) : (R (K x y) (y*z) u) = (K x (R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R y j u))) (e9 y z))) (e3458 x y (y*z) u)))
theorem e3473 [Identities X] (x y z : X) : (b (T x y) (x*z)) = ((K y x)*z) :=
  (Eq.trans (e416 x y z) (e2523 x y z))
theorem e3474 [Identities X] (x y z : X) : ((K x y)*(y*z)) = (y*((K x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e3473 y x z))) (e2523 y x (y*z))))
theorem e3475 [Identities X] (x y z u : X) : ((R (K x y) (y*z) u)*((y*z)*u)) = ((y*((K x y)*z))*u) :=
  (Eq.trans (e72 (K x y) (y*z) u) (congrArg (fun j : X => (j*u)) (e3474 x y z)))
theorem e3476 [Identities X] (x y z u : X) : ((K x (R y z u))*((y*z)*u)) = ((y*((K x y)*z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((y*z)*u))) (e3472 x y z u))) (e3475 x y z u))
theorem e3477 [Identities X] (x y z u w : X) : ((x*((K y x)*z))*u) = (w*((x*z)*u)) → (K y (R x z u)) = w :=
  fun h1 => (e18 (K y (R x z u)) ((x*z)*u) w (Eq.trans (e3476 y x z u) h1))
theorem e3478 [Identities X] (x y z : X) : ((x*((K y x)*z))*y) = ((K y x)*((x*z)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e3474 y x z))) (e2890 y x (x*z)))
theorem e3479 [Identities X] (x y z : X) : (K x (R y z x)) = (K x y) :=
  (e3477 y x z x (K x y) (e3478 y x z))
theorem e3480 [Identities X] (x y z : X) : (T x (R y z x)) = (x*(K x y)) :=
  (Eq.trans (e2349 x (R y z x)) (congrArg (fun j : X => (x*j)) (e3479 x y z)))
theorem e3481 [Identities X] (x y z : X) : (T x (R y z x)) = (T x y) :=
  (Eq.symm (Eq.trans (e2349 x y) (Eq.symm (e3480 x y z))))
theorem e3482 [Identities X] (x y z : X) : (T x (T (s (y*x) z) (s z x))) = (T x (b (s z x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3471 z x y))) (e3481 x (b (s z x) y) (s z x)))
theorem e3483 [Identities X] (x y z : X) : (K x (T y (s z x))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e3366 x y z))) (e2558 x y z))
theorem e3484 [Identities X] (x y z : X) : (T x (T y (s z x))) = (x*(T (K x y) z)) :=
  (Eq.trans (e2349 x (T y (s z x))) (congrArg (fun j : X => (x*j)) (e3483 x y z)))
theorem e3485 [Identities X] (x y z : X) : (T x (T y (s z x))) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3484 x y z))) (e2569 x y z))
theorem e3486 [Identities X] (x y z : X) : (T x (T (s (y*x) z) z)) = (T x (b (s z x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3482 x y z)) (e3485 x (s (y*x) z) z)))
theorem e3487 [Identities X] (x y z : X) : (T x (b (s y x) z)) = (T x (b y (z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e43 (z*x) y))) (e3486 x z y)))
theorem e3488 [Identities X] (x y z : X) : ((K x (b x y))*(b (s y x) z)) = (b (b x y) z) :=
  (e2616 (b x y) x (b (b x y) z) (b (s y x) z) (e2904 x y z))
theorem e3489 [Identities X] (x y z : X) : (T x (b (s y x) z)) = (T x (b (b x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3488 x y z))) (e2706 x (b x y) (b (s y x) z))))
theorem e3490 [Identities X] (x y z : X) : (T x (b (b x y) z)) = (T x (b y (z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3487 x y z)) (e3489 x y z)))
theorem e3491 [Identities X] (x y z : X) : (T x (b (b x y) (b x z))) = (T x (b y z)) :=
  (Eq.trans (e3490 x y (b x z)) (e3470 x y z))
theorem e3492 [Identities X] (x y z : X) : (T x (b (T y x) (b x z))) = (T x (b (y*x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j (b x z)))) (Eq.symm (e13 y x)))) (e3491 x (y*x) z))
theorem e3493 [Identities X] (x y z : X) : (T x (b (T y x) z)) = (T x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2843 y z x))) (e2651 x (b y z) (T y z)))
theorem e3494 [Identities X] (x y z : X) : (T x (b (y*x) z)) = (T x (b y (b x z))) :=
  (Eq.trans (Eq.symm (e3492 x y z)) (e3493 x y (b x z)))
theorem e3495 [Identities X] (x y z : X) : (T x (L (b x y) x z)) = (T x (b z (b x (z*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e209 x y z)))) (e3494 x z (z*y)))
theorem e3496 [Identities X] (x y z : X) : (T x (b y (b x (y*z)))) = (T x (b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3035 x (b x z) y)) (e3495 x z y)))
theorem e3497 [Identities X] (x y z u : X) : (K (b (x*(y*z)) u) z) = (K (b (x*(z*y)) u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) z)) (e2796 x y z))) (e2810 (x*(y*z)) z (L y z x) u)))
theorem e3498 [Identities X] (x y z u w : X) : (b (x*(K y (b (z*u) (b y w)))) x) = (K (b (z*(u*y)) w) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) x)) (e2826 y z u w))) (e2475 x y (b (z*(u*y)) w)))
theorem e3499 [Identities X] (x y z u : X) : (K (b (x*(y*z)) u) z) = (K (b (x*y) (b z u)) z) :=
  (Eq.trans (Eq.symm (e3498 (b (x*y) (b z u)) z x y u)) (e2386 (b (x*y) (b z u)) z))
theorem e3500 [Identities X] (x y z u : X) : (K (b (x*(y*z)) u) y) = (K (b (x*z) (b y u)) y) :=
  (Eq.trans (Eq.symm (e3497 x z y u)) (e3499 x z y u))
theorem e3501 [Identities X] (x y z u : X) : (s (1:X) (b x (K (b (y*z) (b x u)) x))) = (T x (b (y*(x*z)) u)) :=
  (Eq.symm (Eq.trans (e2950 x (b (y*(x*z)) u)) (congrArg (fun j : X => (s (1:X) (b x j))) (e3500 y x z u))))
theorem e3502 [Identities X] (x y z u : X) : (T x (b (y*(x*z)) u)) = (T x (b (y*z) (b x u))) :=
  (Eq.symm (Eq.trans (e2950 x (b (y*z) (b x u))) (e3501 x y z u)))
theorem e3503 [Identities X] (x y z u : X) : (T x (b (y*(K x z)) u)) = (T x (b y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j u))) (e2474 y x z))) (e3454 x (y*(K x z)) z u)))
theorem e3504 [Identities X] (x y z u : X) : (T x (b (y*(z*x)) u)) = (T x (b (y*(x*z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j u))) (e2796 y z x))) (e3503 x (y*(z*x)) (L z x y) u)))
theorem e3505 [Identities X] (x y z u : X) : (T x (b (y*(z*x)) u)) = (T x (b (y*z) (b x u))) :=
  (Eq.trans (e3504 x y z u) (e3502 x y z u))
theorem e3506 (x y z u : X) : (L (b (L x y z) u) (L x y z) (z*y)) = (b (z*(y*x)) ((z*y)*u)) :=
  (Eq.trans (e209 (L x y z) u (z*y)) (congrArg (fun j : X => (b j ((z*y)*u))) (e37 z y x)))
theorem e3507 [Identities X] (x y z u : X) : (T (L x y z) (b (z*(y*x)) ((z*y)*u))) = (T (L x y z) (b (L x y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (L x y z) j)) (e3506 x y z u))) (e3035 (L x y z) (b (L x y z) u) (z*y)))
theorem e3508 [Identities X] (x y z u : X) : (L (T x (b (y*(z*x)) ((y*z)*u))) z y) = (T (L x z y) (b (L x z y) u)) :=
  (Eq.trans (e41 x (b (y*(z*x)) ((y*z)*u)) z y) (e3507 x z y u))
theorem e3509 [Identities X] (x y z u : X) : (L (T x (b (y*z) (b x ((y*z)*u)))) z y) = (T (L x z y) (b (L x z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z y)) (e3505 x y z ((y*z)*u)))) (e3508 x y z u))
theorem e3510 [Identities X] (x y z u : X) : (T (L x y z) (b (L x y z) u)) = (L (T x (b x u)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e3496 x (z*y) u))) (e3509 x z y u)))
theorem e3511 [Identities X] (x y z : X) : (s (b x y) (b (T x z) y)) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x y) j)) (e2842 z x y))) (e2831 (b x y) z x))
theorem e3512 [Identities X] (x y z u w : X) : (s (b (L x y z) u) (b (L (T x (b x w)) y z) u)) = (K (L x y z) (b (L x y z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (L x y z) u) (b j u))) (e3510 x y z w))) (e3511 (L x y z) u (b (L x y z) w)))
theorem e3513 [Identities X] (x y z u w : X) : (s (b (L x y z) u) (b (L (T x w) y z) u)) = (K (L x y z) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (L x y z) u) (b j u))) (Eq.symm (e41 x w y z)))) (e3511 (L x y z) u w))
theorem e3514 [Identities X] (x y z u : X) : (K (L x y z) (b (L x y z) u)) = (K (L x y z) (b x u)) :=
  (Eq.trans (Eq.symm (e3512 x y z (1:X) u)) (e3513 x y z (1:X) (b x u)))
theorem e3515 [Identities X] (x y z u w : X) : (K (L x y z) (b x (b (u*(b x (s (1:X) (L x y z)))) w))) = (K (L x y z) (b (u*(s (1:X) x)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3451 x y z u w)) (e3514 x y z (b (u*(b x (s (1:X) (L x y z)))) w))))
theorem e3516 [Identities X] (x y z u w v5 : X) : (K (L x y z) (b x (b (u*(b x w)) v5))) = (L (K x (b (u*w) v5)) (y*x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (y*x) z)) (e3450 x u w v5))) (e2510 x (b x (b (u*(b x w)) v5)) y z)))
theorem e3517 [Identities X] (x y z u w v5 : X) : (K (L x y z) (b x (b (u*(b x w)) v5))) = (K (L x y z) (b (u*w) v5)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3516 x y z u w v5))) (e2510 x (b (u*w) v5) y z))
theorem e3518 [Identities X] (x y z u w : X) : (K (L x y z) (b (u*(s (1:X) (L x y z))) w)) = (K (L x y z) (b (u*(s (1:X) x)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3515 x y z u w)) (e3517 x y z u (s (1:X) (L x y z)) w)))
theorem e3519 [Identities X] (x y z u : X) : (K x (b (y*(s z x)) u)) = (K x (x*(b (y*z) u))) :=
  (Eq.trans (e3077 x y z u) (e3382 x (y*z) u))
theorem e3520 [Identities X] (x y z u w : X) : (K (L x y z) ((L x y z)*(b (u*(1:X)) w))) = (K (L x y z) (b (u*(s (1:X) x)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3518 x y z u w)) (e3519 (L x y z) u (1:X) w)))
theorem e3521 [Identities X] (x y z u w : X) : (K (L x y z) ((L x y z)*(b u w))) = (K (L x y z) (b (u*(s (1:X) x)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) ((L x y z)*(b j w)))) (e11 u))) (e3520 x y z u w))
theorem e3522 [Identities X] (x y : X) : ((K x (b x (1:X)))*(y*(b x (1:X)))) = (y*(s (1:X) x)) :=
  (e2 (K (b x (1:X)) x) (y*(s (1:X) x)) (y*(b x (1:X))) ((K x (b x (1:X)))*(y*(b x (1:X)))) (e3214 x y) (e1585 x (y*(b x (1:X)))))
theorem e3523 [Identities X] (x y z : X) : (b ((K x (b x (1:X)))*y) z) = ((b y z)*(K (b x (1:X)) x)) :=
  (Eq.trans (e1870 x y z) (e3412 y z x))
theorem e3524 [Identities X] (x y z : X) : (b ((K x (b x (1:X)))*y) z) = ((K (b x (1:X)) x)*(b y z)) :=
  (Eq.symm (Eq.trans (e579 x (b y z)) (Eq.symm (e3523 x y z))))
theorem e3525 [Identities X] (x y z u : X) : (K x (b ((K y (b y (1:X)))*z) u)) = (K x (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3524 y z u)))) (e3219 x y (b z u)))
theorem e3526 [Identities X] (x y z u : X) : (K x (b (y*(s (1:X) z)) u)) = (K x (b (y*(b z (1:X))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e3522 z y))) (e3525 x z (y*(b z (1:X))) u))
theorem e3527 [Identities X] (x y z u w : X) : (K (L x y z) ((L x y z)*(b u w))) = (K (L x y z) (b (u*(b x (1:X))) w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3521 x y z u w))) (e3526 (L x y z) u x w))
theorem e3528 [Identities X] (x y z u : X) : (K (b (x*(b y z)) u) y) = (K (y*(b (x*z) u)) y) :=
  (Eq.trans (e3103 x y z u) (e3130 (x*z) u y))
theorem e3529 [Identities X] (x y z u : X) : (b (L (x*(K y x)) z u) (L x z u)) = (K (L x z u) y) :=
  (Eq.symm (Eq.trans (e2385 (L x z u) y) (congrArg (fun j : X => (b j (L x z u))) (Eq.symm (e3131 x y z u)))))
theorem e3530 [Identities X] (x y z u w v5 : X) : (b (L (x*(K (x*(b (y*z) u)) x)) w v5) (L x w v5)) = (K (L x w v5) (b (y*(b x z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (x*j) w v5) (L x w v5))) (e3528 y x z u))) (e3529 x (b (y*(b x z)) u) w v5))
theorem e3531 [Identities X] (x y z u w v5 : X) : (K (L x y z) (b (u*(b x w)) v5)) = (K (L x y z) (x*(b (u*w) v5))) :=
  (Eq.trans (Eq.symm (e3530 x u w v5 y z)) (e3529 x (x*(b (u*w) v5)) y z))
theorem e3532 [Identities X] (x y z u w : X) : (K (L x y z) ((L x y z)*(b u w))) = (K (L x y z) (x*(b (u*(1:X)) w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3527 x y z u w))) (e3531 x y z u (1:X) w))
theorem e3533 [Identities X] (x y z u w : X) : (K (L x y z) ((L x y z)*(b u w))) = (K (L x y z) (x*(b u w))) :=
  (Eq.trans (e3532 x y z u w) (congrArg (fun j : X => (K (L x y z) (x*(b j w)))) (e11 u)))
theorem e3534 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (T (b u (L x y z)) (L (K x w) v5 v6))) = (K (L x y z) (x*(b u (L (K x w) v5 v6)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3384 x y z u w v5 v6))) (e3533 x y z u (L (K x w) v5 v6)))
theorem e3535 [Identities X] (x y z u w : X) : (L (K x (x*(b y z))) (u*x) w) = (K (L x u w) (b y (z*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (u*x) w)) (e3382 x y z))) (e2510 x (b y (z*x)) u w))
theorem e3536 [Identities X] (x y z u w : X) : (K (L x y z) (b u (w*x))) = (K (L x y z) (x*(b u w))) :=
  (Eq.trans (Eq.symm (e3535 x u w y z)) (e2510 x (x*(b u w)) y z))
theorem e3537 [Identities X] (x y z : X) : (T x (b y (z*x))) = (T x (b y (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y j))) (e2881 z x))) (e3469 x y z (x*z)))
theorem e3538 [Identities X] (x y z u : X) : (b (L x y z) (L (T x u) y z)) = (K (L x y z) u) :=
  (Eq.symm (Eq.trans (e2348 (L x y z) u) (congrArg (fun j : X => (b (L x y z) j)) (Eq.symm (e41 x u y z)))))
theorem e3539 [Identities X] (x y z u w : X) : (b (L x y z) (L (T x (b u (x*w))) y z)) = (K (L x y z) (b u (w*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) (L j y z))) (e3537 x u w))) (e3538 x y z (b u (w*x))))
theorem e3540 [Identities X] (x y z u w : X) : (K (L x y z) (b u (w*x))) = (K (L x y z) (b u (x*w))) :=
  (Eq.trans (Eq.symm (e3539 x y z u w)) (e3538 x y z (b u (x*w))))
theorem e3541 [Identities X] (x y z u w : X) : (K (L x y z) (b u (x*w))) = (K (L x y z) (x*(b u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3536 x y z u w)) (e3540 x y z u w)))
theorem e3542 [Identities X] (x y z u : X) : (b (s (1:X) x) (L (K x y) z u)) = (x*(L (K x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (L j z u))) (e2440 x y (s (1:X) x)))) (e275 x (K x y) z u))
theorem e3543 [Identities X] (x y z : X) : (K x (L y z x)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2511 x y (z*y))) (e2490 x y z x)))
theorem e3544 [Identities X] (x y z u w : X) : (K (L x y z) (L u w x)) = (L (K x u) (y*x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (y*x) z)) (e3543 x u w))) (e2510 x (L u w x) y z)))
theorem e3545 [Identities X] (x y z u w : X) : (K (L x y z) (L u w x)) = (K (L x y z) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e3544 x y z u w))) (e2510 x u y z))
theorem e3546 [Identities X] (x y z u w : X) : (K (L x y z) (b (b x u) w)) = (K (L x y z) (b u (x*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) j)) (e215 x u w))) (e3545 x y z (b (b x u) w) (b x u))))
theorem e3547 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (b u (b (s (1:X) x) (L (K x w) v5 v6)))) = (K (L x y z) (b (b x u) (L (K x w) v5 v6))) :=
  (Eq.symm (Eq.trans (e3546 x y z u (L (K x w) v5 v6)) (congrArg (fun j : X => (K (L x y z) (b u j))) (Eq.symm (e3542 x w v5 v6)))))
theorem e3548 [Identities X] (x y z : X) : (T (x*(K y z)) z) = ((T x z)*(K y z)) :=
  (Eq.trans (Eq.symm (e2716 y z (x*(K y z)))) (e887 (K y z) x z))
theorem e3549 [Identities X] (x y z : X) : ((K x y)*(T (b (K x y) z) x)) = (T z x) :=
  (Eq.symm (e16 ((K x y)*(T (b (K x y) z) x)) (K y x) (T (z*(K y x)) x) (T z x) (e2703 x y z x) (Eq.symm (e3548 z y x))))
theorem e3550 [Identities X] (x y z : X) : ((K (b x (1:X)) y)*(b x (K y z))) = (T (b x (K y z)) y) :=
  (Eq.trans (e2849 x y (K y z)) (e3549 y z (b x (K y z))))
theorem e3551 [Identities X] (x y z : X) : (K (b x (K y z)) y) = (K (b x (1:X)) y) :=
  (Eq.symm (e16 (K (b x (K y z)) y) (b x (K y z)) (T (b x (K y z)) y) (K (b x (1:X)) y) (Eq.symm (e2563 (b x (K y z)) y)) (e3550 x y z)))
theorem e3552 [Identities X] (x y z u w : X) : (K (b x (L (K y z) u w)) y) = (K (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) y)) (e2964 y z u w))) (e3551 x y (b (L (s (1:X) z) u w) (1:X))))
theorem e3553 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (b u (L (K x w) v5 v6))) = (b (L (x*(K (b u (1:X)) x)) y z) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (x*j) y z) (L x y z))) (e3552 u x w v5 v6))) (e3529 x (b u (L (K x w) v5 v6)) y z)))
theorem e3554 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (b u (L (K x w) v5 v6))) = (K (L x y z) (b u (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3553 x y z u w v5 v6))) (e3529 x (b u (1:X)) y z))
theorem e3555 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (b u (b (s (1:X) x) (L (K x w) v5 v6)))) = (K (L x y z) (b (b x u) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3547 x y z u w v5 v6))) (e3554 x y z (b x u) w v5 v6))
theorem e3556 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (b u (b (s (1:X) x) (L (K x w) v5 v6)))) = (K (L x y z) (b u x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3555 x y z u w v5 v6))) (e2484 (L x y z) x u))
theorem e3557 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (b u (x*(L (K x w) v5 v6)))) = (K (L x y z) (b u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) (b u j))) (e3542 x w v5 v6))) (e3556 x y z u w v5 v6))
theorem e3558 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (x*(b u (L (K x w) v5 v6)))) = (K (L x y z) (b u x)) :=
  (Eq.trans (Eq.symm (e3541 x y z u (L (K x w) v5 v6))) (e3557 x y z u w v5 v6))
theorem e3559 [Identities X] (x y z u w v5 v6 : X) : (K (L x y z) (T (b u (L x y z)) (L (K x w) v5 v6))) = (K (L x y z) (b u x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3534 x y z u w v5 v6))) (e3558 x y z u w v5 v6))
theorem e3560 [Identities X] (x y z u : X) : (K (L x y z) (b u (L x y z))) = (K (L x y z) (b u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x y z) j)) (e3143 (b u (L x y z)) x (1:X) (1:X)))) (e3559 x y z u (b u (L x y z)) (1:X) (1:X)))
theorem e3561 [Identities X] (x y z u w : X) : (K (b x (L y z u)) (L y z u)) = (b (w*(K (L y z u) (b x y))) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (w*j) w)) (e3560 y z u x))) (e2475 w (L y z u) (b x (L y z u)))))
theorem e3562 [Identities X] (x y z u : X) : (K (b x (L y z u)) (L y z u)) = (K (b x y) (L y z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3561 x y z u (b x y)))) (e2386 (b x y) (L y z u)))
theorem e3563 [Identities X] (x y z : X) : (T (b x (T (x*y) z)) x) = (b x (T (y*x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e2042 y x z))) (e43 (T (y*x) z) x))
theorem e3564 [Identities X] (x y z : X) : (T (x*(K (b (b y (1:X)) x) z)) y) = (b y (T (x*y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e3112 y x z))) (e3563 y x z))
theorem e3565 [Identities X] (x y z u : X) : (T ((L x y z)*(K (b (b u (1:X)) x) (L x y z))) u) = (b u (T ((L x y z)*u) (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((L x y z)*j) u)) (e3562 (b u (1:X)) x y z))) (e3564 (L x y z) u (L x y z)))
theorem e3566 [Identities X] (x y z u : X) : (T ((L x y z)*(K (x*(b (1:X) u)) (L x y z))) u) = (b u (T ((L x y z)*u) (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((L x y z)*j) u)) (e3141 u (1:X) x y z))) (e3565 x y z u))
theorem e3567 [Identities X] (x y z u : X) : (T ((L x y z)*(K (x*u) (L x y z))) u) = (b u (T ((L x y z)*u) (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((L x y z)*(K (x*j) (L x y z))) u)) (e10 u))) (e3566 x y z u))
theorem e3568 [Identities X] (x y z u : X) : (T (L (x*(K (x*y) x)) z u) y) = (b y (T ((L x z u)*y) (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2791 x z u (x*y)))) (e3567 x z u y))
theorem e3569 [Identities X] (x y z u : X) : (L (T (x*(K (x*y) x)) y) z u) = (b y (T ((L x z u)*y) (L x z u))) :=
  (Eq.trans (e41 (x*(K (x*y) x)) y z u) (e3568 x y z u))
theorem e3570 [Identities X] (x y z u : X) : (b x (T ((L y z u)*x) (L y z u))) = (L (R y x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e2789 y x))) (e3569 y x z u)))
theorem e3571 [Identities X] (x y z u : X) : (R (L x y z) u (L x y z)) = (L (R x u x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3570 u x y z)) (e2321 u (L x y z))))
theorem e3572 [Identities X] (x y z u : X) : ((x*y)*(L (R z u z) y x)) = (x*(y*(R z u (L z y x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e3571 z y x u))) (e284 x y z u (L z y x)))
theorem e3573 [Identities X] (x y z u : X) : (x*(R y z (L y x u))) = (x*(R y z y)) :=
  (Eq.symm (e2787 u x (R y z y) (x*(R y z (L y x u))) (e3572 u x y z)))
theorem e3574 [Identities X] (x y z u : X) : (R x y (L x z u)) = (R x y x) :=
  (Eq.symm (e2785 z (R x y (L x z u)) (R x y x) (e3573 z x y u)))
theorem e3575 [Identities X] (x y z : X) : (T (L x y z) x) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e14 x))) (e41 x x y z)))
theorem e3576 [Identities X] (x y z : X) : (T x (L x y z)) = x :=
  (e1 (L x y z) x (e3575 x y z))
theorem e3577 [Identities X] (x y z : X) : (T x (s y (z*y))) = (T x (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (s j (z*y)))) (e9 z y))) (e1751 x z (z*y)))
theorem e3578 [Identities X] (x y z : X) : (K (x*y) (T z (b x (1:X)))) = (K (x*y) (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) j)) (e3577 z y x))) (e3366 (x*y) z y))
theorem e3579 [Identities X] (x y z : X) : (K (x*y) (T z y)) = (K (x*y) (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3362 (x*y) z x)) (e3578 x y z)))
theorem e3580 [Identities X] (x y z u : X) : (K (x*(L y z u)) (T y x)) = (K (x*(L y z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(L y z u)) j)) (e3576 y z u))) (e3579 x (L y z u) y)))
theorem e3581 [Identities X] (x y z u : X) : (s ((x*y)*(L y z u)) (x*(L y z u))) = (y*(K (x*(L y z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*(L y z u)))) (e172 x y z u))) (e2350 (x*(L y z u)) y))
theorem e3582 [Identities X] (x y z u : X) : (T (x*(K (y*(L x z u)) x)) y) = (R x y (L x z u)) :=
  (Eq.symm (Eq.trans (e135 x y (L x z u)) (congrArg (fun j : X => (T j y)) (e3581 y x z u))))
theorem e3583 [Identities X] (x y z : X) : ((T x y)*(K z (T x y))) = (T (x*(K z x)) y) :=
  (Eq.symm (e16 ((T x y)*(K z (T x y))) z (z*(T x y)) (T (x*(K z x)) y) (e2543 (T x y) z) (e2788 x z y)))
theorem e3584 [Identities X] (x y z u : X) : ((T x y)*(K (y*(L x z u)) (T x y))) = (R x y (L x z u)) :=
  (Eq.trans (e3583 x y (y*(L x z u))) (e3582 x y z u))
theorem e3585 [Identities X] (x y z u : X) : ((T x y)*(K (y*(L x z u)) x)) = (R x y (L x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e3580 y x z u))) (e3584 x y z u))
theorem e3586 [Identities X] (x y z u w : X) : (b (x*(T y z)) (x*(R y z (L y u w)))) = (L (K (z*(L y u w)) y) (T y z) x) :=
  (Eq.symm (Eq.trans (e30 (K (z*(L y u w)) y) (T y z) x) (congrArg (fun j : X => (b (x*(T y z)) (x*j))) (e3585 y z u w))))
theorem e3587 [Identities X] (x y z : X) : (K (s (x*y) x) (T z x)) = (K y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e53 x y))) (e2562 (s (x*y) x) x z)))
theorem e3588 [Identities X] (x y z u : X) : (a x (T y z) (K u y)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y z) j)) (e3587 z u y))) (e2737 x (T y z) (s (z*u) z)))
theorem e3589 [Identities X] (x y z u : X) : (L (K x y) (T y z) u) = (K x y) :=
  (e265 u (T y z) (K x y) (e3588 u y z x))
theorem e3590 [Identities X] (x y z u w : X) : (b (x*(T y z)) (x*(R y z (L y u w)))) = (K (z*(L y u w)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3586 x y z u w))) (e3589 (z*(L y u w)) y z x))
theorem e3591 [Identities X] (x y z u w : X) : (K (x*(L y z u)) y) = (b (w*(T y x)) (w*(R y x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (w*(T y x)) (w*j))) (e3574 y x z u))) (e3590 w y x z u)))
theorem e3592 [Identities X] (x y : X) : ((K (x*y) x)*(T x y)) = (R x y x) :=
  (e2 (x*y) (R x y x) ((T (x*y) x)*(T x y)) ((K (x*y) x)*(T x y)) (Eq.symm (e2319 x y)) (e2560 (x*y) x (T x y)))
theorem e3593 [Identities X] (x y z : X) : ((T x y)*(K z x)) = ((K z x)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z x)*(T j y))) (e1070 x z))) (e99 (K z x) x y)))
theorem e3594 [Identities X] (x y : X) : ((T x y)*(K (x*y) x)) = (R x y x) :=
  (Eq.trans (e3593 x y (x*y)) (e3592 x y))
theorem e3595 [Identities X] (x y z : X) : (b (x*(T y z)) (x*(R y z y))) = (L (K (y*z) y) (T y z) x) :=
  (Eq.symm (Eq.trans (e30 (K (y*z) y) (T y z) x) (congrArg (fun j : X => (b (x*(T y z)) (x*j))) (e3594 y z))))
theorem e3596 [Identities X] (x y z : X) : (b (x*(T y z)) (x*(R y z y))) = (K (y*z) y) :=
  (Eq.trans (e3595 x y z) (e3589 (y*z) y z x))
theorem e3597 [Identities X] (x y z u : X) : (K (x*(L y z u)) y) = (K (y*x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3591 x y z u (1:X)))) (e3596 (1:X) y x))
theorem e3598 [Identities X] (x y z u : X) : (s (x*(L y z u)) y) = ((s x y)*(L y z u)) :=
  (Eq.symm (e16 (s (x*(L y z u)) y) y (((s x y)*y)*(L y z u)) ((s x y)*(L y z u)) (e401 x (L y z u) y y) (e172 (s x y) y z u)))
theorem e3599 [Identities X] (x y z u : X) : (b ((s x y)*(L y z u)) (x*(L y z u))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(L y z u)))) (e3598 x y z u))) (e97 (x*(L y z u)) y))
theorem e3600 [Identities X] (x y z u w : X) : ((x*(K y z))*(L y u w)) = (x*((K y z)*(L y u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(L j u w))) (e2648 y z x))) (e213 x (K y z) y u w))
theorem e3601 [Identities X] (x y z u w : X) : (K x (b ((s y z)*(L z u w)) (y*(L z u w)))) = (b (y*((K z x)*(L z u w))) (y*(L z u w))) :=
  (Eq.trans (e3025 x y z (L z u w)) (congrArg (fun j : X => (b j (y*(L z u w)))) (e3600 y z x u w)))
theorem e3602 [Identities X] (x y z : X) : ((s (1:X) x)*((K x y)*(b (s (1:X) x) z))) = ((K (b (s (1:X) x) (1:X)) y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*((K j y)*(b (s (1:X) x) z)))) (e97 (1:X) x))) (e2851 (s (1:X) x) y z))
theorem e3603 [Identities X] (x y z : X) : ((s (1:X) x)*((K x y)*(b (s (1:X) x) z))) = ((K x y)*z) :=
  (Eq.trans (e3602 x y z) (congrArg (fun j : X => ((K j y)*z)) (e97 (1:X) x)))
theorem e3604 [Identities X] (x y z : X) : ((K x y)*((s (1:X) x)*z)) = ((s (1:X) x)*((K x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*((K x y)*j))) (e9 (s (1:X) x) z))) (e3603 x y ((s (1:X) x)*z))))
theorem e3605 [Identities X] (x y z : X) : (b ((K x y)*z) ((K x y)*((s (1:X) x)*z))) = (T (s (1:X) x) ((K x y)*z)) :=
  (Eq.symm (Eq.trans (e13 (s (1:X) x) ((K x y)*z)) (congrArg (fun j : X => (b ((K x y)*z) j)) (Eq.symm (e3604 x y z)))))
theorem e3606 [Identities X] (x y z : X) : (L (T (s (1:X) x) y) y (K x z)) = (T (s (1:X) x) ((K x z)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3605 x z y)) (e151 (K x z) y (s (1:X) x))))
theorem e3607 [Identities X] (x y : X) : (s (1:X) (T (b x (1:X)) y)) = (b (T (s (1:X) x) y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) (T j y))) (e146 (1:X) x))) (e561 (s (1:X) x) y))
theorem e3608 [Identities X] (x y z : X) : (K (b (T (s (1:X) x) y) (1:X)) z) = (T (K x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e3607 x y))) (e2531 x y z))
theorem e3609 [Identities X] (x y z u w : X) : (K (b (L (T (s (1:X) x) y) z u) (1:X)) w) = (L (T (K x w) y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e3608 x y w))) (e2383 (T (s (1:X) x) y) w z u)))
theorem e3610 [Identities X] (x y z u : X) : (L (T (K x y) z) z (K x u)) = (K (b (T (s (1:X) x) ((K x u)*z)) (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) y)) (e3606 x z u))) (e3609 x z z (K x u) y)))
theorem e3611 [Identities X] (x y z u : X) : (L (T (K x y) z) z (K x u)) = (T (K x y) ((K x u)*z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3610 x y z u))) (e3608 x ((K x u)*z) y))
theorem e3612 [Identities X] (x y z u w : X) : (L (T (K x y) z) u (K x w)) = (T (K x y) z) :=
  (Eq.trans (e41 (K x y) z u (K x w)) (congrArg (fun j : X => (T j z)) (e2892 x y u w)))
theorem e3613 [Identities X] (x y z u : X) : (T (K x y) ((K x z)*u)) = (T (K x y) u) :=
  (Eq.trans (Eq.symm (e3611 x y u z)) (e3612 x y u u z))
theorem e3614 [Identities X] (x y z u : X) : (T (K x y) (z*(K x u))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e2595 x u z))) (e3613 x y (T u z) z))
theorem e3615 [Identities X] (x y z : X) : ((K x y)*(z*(K y x))) = (T z (K y x)) :=
  (Eq.symm (Eq.trans (e13 z (K y x)) (e2524 y x (z*(K y x)))))
theorem e3616 [Identities X] (x y z : X) : (T (x*(K y z)) (K z y)) = ((K y z)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y z)*j)) (e2474 x y z))) (e3615 y z (x*(K y z)))))
theorem e3617 [Identities X] (x y z : X) : (T (x*(K y z)) (K y z)) = ((K y z)*x) :=
  (Eq.trans (Eq.symm (e2623 (x*(K y z)) z y)) (e3616 x y z))
theorem e3618 [Identities X] (x y z : X) : (b (x*(y*z)) ((x*(T y z))*(T z y))) = (a x (T y z) (T z y)) :=
  (Eq.symm (Eq.trans (e267 x (T y z) (T z y)) (congrArg (fun j : X => (b (x*j) ((x*(T y z))*(T z y)))) (e1743 y z))))
theorem e3619 [Identities X] (x y z : X) : (b (x*(y*z)) ((x*y)*z)) = (a x (T y z) (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) j)) (e2752 x y z))) (e3618 x y z))
theorem e3620 [Identities X] (x y z : X) : (a x (T y z) (T z y)) = (a x y z) :=
  (Eq.symm (Eq.trans (e267 x y z) (e3619 x y z)))
theorem e3621 [Identities X] (x y z u : X) : (a x ((K y z)*u) (T (K y z) (u*(K y z)))) = (a x (u*(K y z)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (T (K y z) (u*(K y z))))) (e3617 u y z))) (e3620 x (u*(K y z)) (K y z)))
theorem e3622 [Identities X] (x y z u : X) : (a x ((K y z)*u) (T (K y z) u)) = (a x (u*(K y z)) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x ((K y z)*u) j)) (e3614 y z u z))) (e3621 x y z u))
theorem e3623 [Identities X] (x y z u : X) : (a x (y*(K z u)) (K z u)) = (a x y (K z u)) :=
  (Eq.trans (Eq.symm (e3071 z u (y*(K z u)) x)) (e3070 z u y x))
theorem e3624 [Identities X] (x y z u : X) : (a x ((K y z)*u) (T (K y z) u)) = (a x u (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3622 x y z u))) (e3623 x u y z))
theorem e3625 [Identities X] (x y z : X) : ((K (s x y) z)*y) = (y*(K (b y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e2937 x y z))) (e2557 y (s x y) z)))
theorem e3626 [Identities X] (x y z : X) : (b (s (x*(s y z)) x) y) = ((K (s y z) x)*z) :=
  (Eq.trans (e2903 x (s y z) y) (congrArg (fun j : X => ((K (s y z) x)*j)) (e97 y z)))
theorem e3627 [Identities X] (x y z : X) : (b (s (x*(s y z)) x) y) = (z*(K (b z y) x)) :=
  (Eq.trans (e3626 x y z) (e3625 y z x))
theorem e3628 [Identities X] (x y : X) : (T ((K x y)*y) x) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e2354 x y)))) (e2592 y x))
theorem e3629 [Identities X] (x y z u : X) : (K (b ((K x y)*z) (1:X)) u) = (K (b z (K y x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) u)) (e2524 y x z))) (e2504 (K y x) z u))
theorem e3630 [Identities X] (x y z u w : X) : (K (b (T ((K x y)*z) u) (1:X)) w) = (T (K (b z (K y x)) w) u) :=
  (Eq.trans (e2944 ((K x y)*z) u w) (congrArg (fun j : X => (T j u)) (e3629 x y z w)))
theorem e3631 [Identities X] (x y z : X) : (T (K (b x (K x y)) z) y) = (K (b x (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) z)) (e3628 y x))) (e3630 y x x y z)))
theorem e3632 [Identities X] (x y z : X) : (K (b x (K x y)) z) = (K (b x (1:X)) (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3631 x y (T z y))) (e2594 (b x (K x y)) z y)))
theorem e3633 [Identities X] (x y z : X) : (K (b (T x y) (1:X)) z) = (K (b x (K x y)) z) :=
  (Eq.trans (e2945 x y z) (Eq.symm (e3632 x y z)))
theorem e3634 [Identities X] (x y z : X) : (K (b (s (x*y) x) (1:X)) z) = (K (b (T y x) (1:X)) z) :=
  (Eq.symm (Eq.trans (e3633 y x z) (congrArg (fun j : X => (K j z)) (Eq.symm (e2604 x y)))))
theorem e3635 [Identities X] (x y z : X) : (K (b (s (x*(s (1:X) y)) x) (1:X)) z) = (T (K y z) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e3634 x (s (1:X) y) z))) (e3608 y x z))
theorem e3636 [Identities X] (x y z : X) : (K (x*(K (b x (1:X)) y)) z) = (T (K x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e3627 y (1:X) x))) (e3635 y x z))
theorem e3637 (x y z u : X) : (x*(b (s y (b z u)) y)) = u → x = z :=
  fun h1 => (e698 x z u (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e97 y (b z u)))) h1))
theorem e3638 (x y z u : X) : (x*(b (s y z) y)) = u → (s u z) = x :=
  fun h1 => (Eq.symm (e3637 x y (s u z) u (Eq.trans (congrArg (fun j : X => (x*(b (s y j) y))) (e97 u z)) h1)))
theorem e3639 [Identities X] (x y : X) : (b x (s ((L (b y (1:X)) y x)*x) (L (b y (1:X)) y x))) = ((x*(y*(T (b y (1:X)) x)))*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e1034 y x))) (e412 (L (b y (1:X)) y x) x)))
theorem e3640 [Identities X] (x y : X) : ((x*(y*(T (b y (1:X)) x)))*(b x (1:X))) = (b x (x*(y*(T (b y (1:X)) x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e1034 y x))) (e3639 x y)))
theorem e3641 [Identities X] (x y : X) : ((x*(y*(T (b y (1:X)) x)))*(b x (1:X))) = (y*(T (b y (1:X)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3640 x y))) (e9 x (y*(T (b y (1:X)) x))))
theorem e3642 [Identities X] (x y : X) : ((b (x*y) x)*(T (b (b (x*y) x) (1:X)) x)) = ((x*(K y x))*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b x (1:X)))) (Eq.symm (e1306 y x)))) (e3641 x (b (x*y) x))))
theorem e3643 [Identities X] (x y : X) : ((x*(K y x))*(b x (1:X))) = (K y x) :=
  (Eq.symm (Eq.trans (e1306 y x) (e3642 x y)))
theorem e3644 [Identities X] (x y : X) : ((s (1:X) x)*(K y (s (1:X) x))) = (s (K y (s (1:X) x)) x) :=
  (Eq.symm (e3638 ((s (1:X) x)*(K y (s (1:X) x))) (1:X) x (K y (s (1:X) x)) (e3643 (s (1:X) x) y)))
theorem e3645 [Identities X] (x y : X) : ((s (1:X) x)*(K y (s (1:X) x))) = (s (K y (b x (1:X))) x) :=
  (Eq.trans (e3644 x y) (congrArg (fun j : X => (s j x)) (e3178 y x)))
theorem e3646 [Identities X] (x y : X) : ((s (1:X) (s (x*y) x))*y) = (s y (s (x*y) x)) :=
  (Eq.symm (e132 (s (x*y) x) y ((s (1:X) (s (x*y) x))*y) (s (x*y) x) (e2262 (s (1:X) (s (x*y) x)) x y)))
theorem e3647 [Identities X] (x y : X) : (s (s x (s (y*x) y)) x) = (s (1:X) (s (y*x) y)) :=
  (e19 (s (1:X) (s (y*x) y)) x (s x (s (y*x) y)) (e3646 y x))
theorem e3648 [Identities X] (x y : X) : (s (K x y) x) = (s (1:X) (s (y*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (Eq.symm (e3045 x y)))) (e3647 x y))
theorem e3649 [Identities X] (x y : X) : (s (1:X) (x*(K y x))) = (s (K x y) x) :=
  (Eq.symm (Eq.trans (e3648 x y) (congrArg (fun j : X => (s (1:X) j)) (e2350 y x))))
theorem e3650 [Identities X] (x y : X) : (s (K (s (1:X) x) y) (s (1:X) x)) = (s (1:X) (s (K y (b x (1:X))) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e3645 x y))) (e3649 (s (1:X) x) y)))
theorem e3651 [Identities X] (x y z : X) : (T (K (s (1:X) (T x y)) z) y) = (K (s (1:X) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (Eq.symm (e2530 x y z)))) (e2593 (s (1:X) x) z y))
theorem e3652 [Identities X] (x y z : X) : (K (K x y) z) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3183 x y z))) (e2620 x z y))
theorem e3653 [Identities X] (x y z : X) : (b (K x y) (K (K x y) z)) = (b (T (K x y) z) (1:X)) :=
  (Eq.symm (Eq.trans (e2949 (K x y) z) (congrArg (fun j : X => (b (K x y) j)) (Eq.symm (e3652 x y z)))))
theorem e3654 [Identities X] (x y z : X) : (b (K (s (1:X) (T x y)) z) (K (K (s (1:X) (T x y)) z) y)) = (b (K (s (1:X) x) z) (1:X)) :=
  (Eq.trans (e3653 (s (1:X) (T x y)) z y) (congrArg (fun j : X => (b j (1:X))) (e3651 x y z)))
theorem e3655 [Identities X] (x y z : X) : (b (K (s (1:X) (T x y)) z) (K (K (s (1:X) (T x y)) z) y)) = (K z (s (1:X) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3654 x y z))) (e2399 (s (1:X) x) z))
theorem e3656 [Identities X] (x y z : X) : (b (K (s (1:X) x) y) (K (K (s (1:X) x) y) z)) = (b (K (s (1:X) (T x z)) y) (1:X)) :=
  (Eq.trans (e3653 (s (1:X) x) y z) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e2530 x z y))))
theorem e3657 [Identities X] (x y z : X) : (b (K (s (1:X) x) y) (K (K (s (1:X) x) y) z)) = (K y (s (1:X) (T x z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3656 x y z))) (e2399 (s (1:X) (T x z)) y))
theorem e3658 [Identities X] (x y z : X) : (K x (s (1:X) (T (T y z) z))) = (K x (s (1:X) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3655 y z x)) (e3657 (T y z) x z)))
theorem e3659 [Identities X] (x y z : X) : (K x (s (1:X) (s (y*z) y))) = (K x (s (1:X) (T z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (1:X) (T j y)))) (e53 y z))) (e3658 x (s (y*z) y) y)))
theorem e3660 [Identities X] (x y z : X) : (K x (s (K y z) y)) = (K x (s (1:X) (T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3648 y z)))) (e3659 x z y))
theorem e3661 [Identities X] (x y z : X) : (K x (s (1:X) (T (s (1:X) y) z))) = (T (K x y) z) :=
  (Eq.trans (e3178 x (T (s (1:X) y) z)) (e3324 x y z))
theorem e3662 [Identities X] (x y z : X) : (K x (s (K (s (1:X) y) z) (s (1:X) y))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e3660 x (s (1:X) y) z))) (e3661 x y z))
theorem e3663 [Identities X] (x y z : X) : (K x (s (1:X) (s (K y (b z (1:X))) z))) = (T (K x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3650 z y))) (e3662 x z y))
theorem e3664 [Identities X] (x y z : X) : (K x (s (1:X) (s y z))) = (K x (s z y)) :=
  (Eq.trans (e3178 x (s y z)) (e2834 x y z))
theorem e3665 [Identities X] (x y z u : X) : (K x (s (1:X) (s (K y z) u))) = (K x (u*(K z y))) :=
  (Eq.trans (e3664 x (K y z) u) (congrArg (fun j : X => (K x j)) (e2795 u y z)))
theorem e3666 [Identities X] (x y z : X) : (K x (y*(K (b y (1:X)) z))) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3663 x z y)) (e3665 x z (b y (1:X)) y)))
theorem e3667 [Identities X] (x y z u : X) : ((K x y)*(a z u (K y x))) = (L (K x y) u z) :=
  (e2616 y x (L (K x y) u z) (a z u (K y x)) (e3071 y x u z))
theorem e3668 [Identities X] (x y z u w : X) : ((T (K x y) z)*(a u w (K y (x*(K (b x (1:X)) z))))) = (L (K (x*(K (b x (1:X)) z)) y) w u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a u w (K y (x*(K (b x (1:X)) z)))))) (e3636 x z y))) (e3667 (x*(K (b x (1:X)) z)) y u w))
theorem e3669 [Identities X] (x y z u w : X) : ((T (K x y) z)*(a u w (T (K y x) z))) = (L (K (x*(K (b x (1:X)) z)) y) w u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K x y) z)*(a u w j))) (e3666 y x z))) (e3668 x y z u w))
theorem e3670 [Identities X] (x y z u w : X) : ((T (K x y) z)*(a u w (T (K y x) z))) = (L (T (K x y) z) w u) :=
  (Eq.trans (e3669 x y z u w) (congrArg (fun j : X => (L j w u)) (e3636 x z y)))
theorem e3671 [Identities X] (x y z u : X) : (L (T (K x y) z) ((K y x)*z) u) = (b (u*((K y x)*z)) (u*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j ((K y x)*z) u)) (e2554 y x z))) (e209 ((K y x)*z) z u))
theorem e3672 [Identities X] (x y z u : X) : (L (T (K x y) z) ((K y x)*z) u) = (b (u*(b (K x y) z)) (u*z)) :=
  (Eq.trans (e3671 x y z u) (congrArg (fun j : X => (b (u*j) (u*z))) (Eq.symm (e2524 x y z))))
theorem e3673 [Identities X] (x y z u : X) : (b (x*(b (K y z) u)) (x*u)) = ((T (K y z) u)*(a x ((K z y)*u) (T (K z y) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e3670 y z u x ((K z y)*u)))) (e3672 y z u x)))
theorem e3674 [Identities X] (x y z u : X) : (b (x*(b (K y z) u)) (x*u)) = ((T (K y z) u)*(a x u (K z y))) :=
  (Eq.trans (e3673 x y z u) (congrArg (fun j : X => ((T (K y z) u)*j)) (e3624 x z y u)))
theorem e3675 [Identities X] (x y z : X) : (x*(K y (K x z))) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2588 z y x))) (e2542 x z y))
theorem e3676 [Identities X] (x y z u : X) : ((L (K x y) z u)*(K y x)) = (a u z (K y x)) :=
  (Eq.trans (e3068 x y z u x) (e3071 y x z u))
theorem e3677 [Identities X] (x y z u : X) : ((K x (L y z u))*(K y x)) = (a u (z*y) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (e2490 x y z u))) (e3676 x y (z*y) u))
theorem e3678 [Identities X] (x y z u w : X) : (a x ((s y (T z u))*z) (K z w)) = ((L (K w z) y x)*(K z w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z w))) (e2690 w z y u x))) (e3677 w z (s y (T z u)) x)))
theorem e3679 [Identities X] (x y z u w : X) : (a x ((s y (T z u))*z) (K z w)) = (a x y (K z w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3678 x y z u w))) (e3676 w z y x))
theorem e3680 [Identities X] (x y z u w : X) : (a x (y*(K z u)) (K u w)) = (a x y (K u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K u w))) (e2709 y u z))) (e3679 x y u z w))
theorem e3681 [Identities X] (x y z u w : X) : (a x (y*(K z u)) (K z w)) = (a x y (K z w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K z w))) (e2474 y z u))) (e3680 x (y*(K z u)) u z w)))
theorem e3682 [Identities X] (x y z u w : X) : (a x (T y (K z u)) (K z w)) = (a x y (K z w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K z w))) (e3675 y z u))) (e3681 x y z (K y u) w))
theorem e3683 [Identities X] (x y z : X) : (K (K x y) z) = (K y (K x z)) :=
  (Eq.trans (e2589 x y z) (e2620 x y z))
theorem e3684 [Identities X] (x y z : X) : (x*(K (K y z) x)) = (T x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e3683 y z x)))) (e2621 x z y))
theorem e3685 [Identities X] (x y z : X) : ((x*(y*(K z y)))*z) = ((x*y)*(T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e2376 x y z))) (e2445 (x*y) z y))
theorem e3686 [Identities X] (x y z : X) : (b (x*(y*z)) ((x*(z*(K y z)))*y)) = (a x (z*(K y z)) y) :=
  (Eq.symm (Eq.trans (e267 x (z*(K y z)) y) (congrArg (fun j : X => (b (x*j) ((x*(z*(K y z)))*y))) (e2543 z y))))
theorem e3687 [Identities X] (x y z : X) : (b (x*(y*z)) ((x*z)*(T y z))) = (a x (z*(K y z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) j)) (e3685 x z y))) (e3686 x y z))
theorem e3688 (x y z : X) : (b (x*(y*z)) ((x*z)*(T y z))) = (a x z (T y z)) :=
  (Eq.symm (Eq.trans (e267 x z (T y z)) (congrArg (fun j : X => (b (x*j) ((x*z)*(T y z)))) (e23 z y))))
theorem e3689 [Identities X] (x y z : X) : (a x (y*(K z y)) z) = (a x y (T z y)) :=
  (Eq.trans (Eq.symm (e3687 x z y)) (e3688 x z y))
theorem e3690 [Identities X] (x y z u : X) : (a x (T y (K z u)) (K z u)) = (a x y (T (K z u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K z u))) (e3684 y z u))) (e3689 x y (K z u)))
theorem e3691 [Identities X] (x y z u : X) : (a x y (T (K z u) y)) = (a x y (K z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3682 x y z u u)) (e3690 x y z u)))
theorem e3692 [Identities X] (x y z u : X) : ((T (K x y) z)*(a u z (K y x))) = (L (T (K x y) z) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (K x y) z)*j)) (e3691 u z y x))) (e3670 x y z u z))
theorem e3693 [Identities X] (x y z u : X) : (b (x*(b (K y z) u)) (x*u)) = (L (T (K y z) u) u x) :=
  (Eq.trans (Eq.symm (Eq.symm (e3674 x y z u))) (e3692 y z u x))
theorem e3694 [Identities X] (x y z u : X) : (b (x*((K y z)*u)) (x*u)) = (L (T (K z y) u) u x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*u))) (e2524 z y u))) (e3693 x z y u))
theorem e3695 [Identities X] (x y z u : X) : (b (x*((K y z)*u)) (x*u)) = (L (K z (T y u)) u x) :=
  (Eq.trans (e3694 x y z u) (congrArg (fun j : X => (L j u x)) (Eq.symm (e2558 z y u))))
theorem e3696 [Identities X] (x y z u w : X) : (K x (b ((s y z)*(L z u w)) (y*(L z u w)))) = (L (K x (T z (L z u w))) (L z u w) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3601 x y z u w))) (e3695 y z x (L z u w)))
theorem e3697 [Identities X] (x y z u w : X) : (K x (b ((s y z)*(L z u w)) (y*(L z u w)))) = (L (K x z) (L z u w) y) :=
  (Eq.trans (e3696 x y z u w) (congrArg (fun j : X => (L (K x j) (L z u w) y)) (e3576 z u w)))
theorem e3698 [Identities X] (x y z u w : X) : (L (K x y) (L y z u) w) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3599 w y z u))) (e3697 x w y z u)))
theorem e3699 [Identities X] (x y z u : X) : (L (K (b x y) z) y u) = (K (L (b x y) x u) z) :=
  (Eq.trans (e2507 x y z u) (congrArg (fun j : X => (K j z)) (Eq.symm (e209 x y u))))
theorem e3700 [Identities X] (x y z : X) : (L (K (b x y) z) y (b x (1:X))) = (K ((s (1:X) x)*y) z) :=
  (Eq.trans (e3699 x y z (b x (1:X))) (congrArg (fun j : X => (K j z)) (e1862 x y)))
theorem e3701 [Identities X] (x y : X) : ((K x (s (1:X) x))*((b x (1:X))*y)) = ((s (1:X) x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b x (1:X))*y))) (Eq.symm (e144 x)))) (e1817 x y))
theorem e3702 [Identities X] (x y z : X) : (K ((K x (s (1:X) x))*y) z) = (s z (T z y)) :=
  (Eq.trans (e3296 ((K x (s (1:X) x))*y) z) (congrArg (fun j : X => (s z j)) (e3216 z x y)))
theorem e3703 [Identities X] (x y z : X) : (K ((K x (s (1:X) x))*y) z) = (K y z) :=
  (Eq.symm (Eq.trans (e3296 y z) (Eq.symm (e3702 x y z))))
theorem e3704 [Identities X] (x y z : X) : (K ((s (1:X) x)*y) z) = (K ((b x (1:X))*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e3701 x y))) (e3703 x ((b x (1:X))*y) z))
theorem e3705 [Identities X] (x y z : X) : (L (K (b x y) z) y (b x (1:X))) = (K ((b x (1:X))*y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e3700 x y z))) (e3704 x y z))
theorem e3706 [Identities X] (x y z u : X) : (K ((b x (1:X))*(L y z u)) y) = (K (b x (L y z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3698 (b x (L y z u)) y z u (b x (1:X)))) (e3705 x (L y z u) y)))
theorem e3707 [Identities X] (x y z u : X) : (K (b x (L y z u)) y) = (K (y*(b x (1:X))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3597 (b x (1:X)) y z u)) (e3706 x y z u)))
theorem e3708 [Identities X] (x y z : X) : (s (T (x*(s (1:X) y)) z) (s (1:X) y)) = (y*(T (b y x) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2042 x (s (1:X) y) z))) (e3276 y x z))
theorem e3709 [Identities X] (x y : X) : (K x y) = (b y (s (x*y) x)) :=
  (Eq.symm (Eq.trans (e1662 y x) (Eq.symm (e2348 x y))))
theorem e3710 [Identities X] (x y : X) : (b x (s (T (x*y) x) y)) = (K (x*y) x) :=
  (Eq.symm (Eq.trans (e3709 (x*y) x) (congrArg (fun j : X => (b x j)) (e2288 x y))))
theorem e3711 [Identities X] (x y : X) : (b x (y*(T (b y x) x))) = (K (x*(s (1:X) y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3708 x y x))) (e3710 x (s (1:X) y)))
theorem e3712 [Identities X] (x y : X) : (K (x*(s (1:X) y)) x) = (K (b y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e2503 x y x)) (e3711 x y)))
theorem e3713 [Identities X] (x y z : X) : (K ((K (b x (1:X)) x)*y) z) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K (b x (1:X)) j)*y) z)) (e165 (1:X) x))) (e3703 (b x (1:X)) y z))
theorem e3714 [Identities X] (x y z : X) : (K (x*(s (1:X) y)) z) = (K (x*(b y (1:X))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e3214 y x))) (e3713 y (x*(s (1:X) y)) z)))
theorem e3715 [Identities X] (x y : X) : (K (x*(b y (1:X))) x) = (K (b y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e3712 x y)) (e3714 x y x)))
theorem e3716 [Identities X] (x y z u : X) : (K (b x (L y z u)) y) = (K (b x y) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3707 x y z u))) (e3715 y x))
theorem e3717 [Identities X] (x y z u w : X) : (K (b (b x y) (L z u w)) z) = (K (b y (x*(L z u w))) z) :=
  (Eq.trans (Eq.symm (e3698 (b (b x y) (L z u w)) z u w x)) (e3136 x y (L z u w) z))
theorem e3718 [Identities X] (x y z u w : X) : (K (b x (y*(L z u w))) z) = (K (b (b y x) z) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3716 (b y x) z u w)) (e3717 y x z u w)))
theorem e3719 [Identities X] (x y z : X) : (K (b (b x y) z) z) = (K (b y (x*z)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3136 x y z z)) (e2377 (b (b x y) z) z x)))
theorem e3720 [Identities X] (x y z : X) : (K (b (b x y) z) z) = (K (z*(b y x)) z) :=
  (Eq.trans (e3719 x y z) (e3130 y x z))
theorem e3721 [Identities X] (x y z u w : X) : (K (b x (y*(L z u w))) z) = (K (z*(b x y)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e3718 x y z u w))) (e3720 y x z))
theorem e3722 [Identities X] (x y z u : X) : (K (b x (y*(z*u))) u) = (K (u*(b x (y*z))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) u)) (e37 y z u))) (e3721 x (y*z) u z y))
theorem e3723 [Identities X] (x y z u : X) : (K (b x (b y (z*(u*y)))) y) = (K (y*(b (x*y) (z*u))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3722 (x*y) z u y)) (e3011 x y (z*(u*y)))))
theorem e3724 [Identities X] (x y z : X) : (K (b x (T y z)) z) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2925 x y z))) (e2747 (b x y) (b z (s z (b (b x y) (b x (1:X))))) z))
theorem e3725 [Identities X] (x y z : X) : (K (b x (b y (z*y))) y) = (K (b x z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) y)) (e13 z y))) (e3724 x z y))
theorem e3726 [Identities X] (x y z : X) : (K (b (x*y) (z*y)) y) = (K (b x z) y) :=
  (Eq.trans (e3011 x y (z*y)) (e3725 x y z))
theorem e3727 [Identities X] (x y z : X) : (K (x*(b (y*x) z)) x) = (K (b y z) x) :=
  (Eq.trans (Eq.symm (e3130 (y*x) z x)) (e3726 y x z))
theorem e3728 [Identities X] (x y z u : X) : (K (b x (b y (z*(u*y)))) y) = (K (b x (z*u)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3723 x y z u))) (e3727 y x (z*u)))
theorem e3729 [Identities X] (x y z : X) : (((K x y)*z)*(K y (T x z))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (Eq.symm (e2558 y x z)))) (e2555 x y z))
theorem e3730 [Identities X] (x y z u : X) : (K (b ((K x y)*z) u) y) = (K (b z u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) y)) (e3729 x y z))) (e2810 ((K x y)*z) y (T x z) u)))
theorem e3731 [Identities X] (x y z u : X) : (L (b x ((K y z)*u)) x (K z y)) = (b ((K z y)*x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x (K z y))) (e2524 z y u))) (e212 x (K z y) u))
theorem e3732 [Identities X] (x y z u : X) : (K (b ((K x y)*z) u) y) = (K (b z ((K y x)*u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e3731 z y x u))) (e3463 (b z ((K y x)*u)) z x y))
theorem e3733 [Identities X] (x y z u : X) : (K (b x ((K y z)*u)) y) = (K (b x u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3730 z y x u)) (e3732 z y x u)))
theorem e3734 [Identities X] (x y z u : X) : (K (b x (y*(K z u))) z) = (K (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) z)) (e2595 z u y))) (e3733 x z (T u y) y))
theorem e3735 [Identities X] (x y z u : X) : (K (b x (y*(z*u))) u) = (K (b x (y*(u*z))) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) u)) (e2796 y z u))) (e3734 x (y*(z*u)) u (L z u y))))
theorem e3736 [Identities X] (x y z u : X) : (K (b (x*(y*z)) (x*((z*u)*y))) y) = (K (L (L u z y) (y*z) x) y) :=
  (Eq.trans (e3735 (x*(y*z)) x (z*u) y) (congrArg (fun j : X => (K j y)) (e1800 x y z u)))
theorem e3737 [Identities X] (x y z : X) : (K (L x y z) z) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2481 x z (y*x))) (e2510 x z y z)))
theorem e3738 [Identities X] (x y z u w : X) : (K (L (L x y z) u w) z) = (K (L x u w) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e190 x u w y z))) (e3737 (L x u w) y z))
theorem e3739 [Identities X] (x y z u : X) : (K (b (x*(y*z)) (x*((z*u)*y))) y) = (K (L u (y*z) x) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3736 x y z u))) (e3738 u z y (y*z) x))
theorem e3740 [Identities X] (x y z u : X) : (K (b (x*y) (b z (x*((y*u)*z)))) z) = (K (L u (z*y) x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3739 x z y u)) (e3500 x z y (x*((y*u)*z)))))
theorem e3741 [Identities X] (x y z u : X) : (K (L x (y*z) u) y) = (K (b (u*z) (u*(z*x))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3728 (u*z) y u (z*x))) (e3740 u z y x)))
theorem e3742 [Identities X] (x y z u : X) : (K (L x (y*z) u) y) = (K (L x z u) y) :=
  (Eq.trans (e3741 x y z u) (congrArg (fun j : X => (K j y)) (Eq.symm (e30 x z u))))
theorem e3743 [Identities X] (x y z u : X) : (K (L x y z) (b (b z u) (x*y))) = (K x (b u (z*(x*y)))) :=
  (Eq.trans (Eq.symm (e2657 x (b (b z u) (x*y)) y z)) (e2897 x z u (x*y)))
theorem e3744 [Identities X] (x y z u : X) : (K (L x (y*z) u) (b (b u (u*(x*y))) (x*(y*z)))) = (K x (L (L z y x) (x*y) u)) :=
  (Eq.trans (e3743 x (y*z) u (u*(x*y))) (congrArg (fun j : X => (K x j)) (e1800 u x y z)))
theorem e3745 [Identities X] (x y z u : X) : (K (L x (y*z) u) (b (x*y) (x*(y*z)))) = (K x (L (L z y x) (x*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x (y*z) u) (b j (x*(y*z))))) (e9 u (x*y)))) (e3744 x y z u))
theorem e3746 [Identities X] (x y z u : X) : (K (L x (y*z) u) (L z y x)) = (K x (L (L z y x) (x*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x (y*z) u) j)) (Eq.symm (e30 z y x)))) (e3745 x y z u))
theorem e3747 [Identities X] (x y z u : X) : (K (L x (y*z) u) z) = (K x (L (L z y x) (x*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3746 x y z u)) (e3545 x (y*z) u z y)))
theorem e3748 [Identities X] (x y z u w : X) : (K x (L (L y z x) u w)) = (K x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e190 y u w z x))) (e3543 x (L y u w) z))
theorem e3749 [Identities X] (x y z u : X) : (K (L x (y*z) u) z) = (K x (L z (x*y) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3747 x y z u))) (e3748 x z y (x*y) u))
theorem e3750 [Identities X] (x y z u : X) : (K (L x ((b x y)*z) u) z) = (K x (L z y u)) :=
  (Eq.trans (e3749 x (b x y) z u) (congrArg (fun j : X => (K x (L z j u))) (e3 x y)))
theorem e3751 [Identities X] (x y z u : X) : (K (L x (T (y*(b x z)) y) u) (R y (b x z) y)) = (K x (L (R y (b x z) y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x j u) (R y (b x z) y))) (e2315 (b x z) y))) (e3750 x z (R y (b x z) y) u))
theorem e3752 [Identities X] (x y z u : X) : (K (L x (T (y*(b x z)) y) u) y) = (K x (L (R y (b x z) y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3751 x y z u)) (e3456 (L x (T (y*(b x z)) y) u) y (b x z))))
theorem e3753 [Identities X] (x y z u w v5 : X) : (K x (b y (z*(L (K u x) w v5)))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (z*j)))) (e3062 u w v5 x))) (e2935 x y z (s (1:X) (L (s (1:X) u) w v5))))
theorem e3754 [Identities X] (x y z u w : X) : (K x (b y (z*(u*(K w x))))) = (K x (b y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e37 z u (K w x)))) (e3753 x y (z*u) w u z))
theorem e3755 [Identities X] (x y z u w : X) : (K x (b y (z*((K x u)*w)))) = (K x (b y (z*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (z*j)))) (e2556 x u w))) (e3754 x y z ((K x u)*w) (T u w))))
theorem e3756 [Identities X] (x y z u w : X) : (K x (L (L y z (K x u)) ((K x u)*z) w)) = (K x (b (w*((K x u)*z)) (w*(z*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1800 w (K x u) z y))) (e3755 x (w*((K x u)*z)) w u (z*y)))
theorem e3757 [Identities X] (x y z u w v5 : X) : (K x (L (L y z (K x u)) w v5)) = (K x (L y w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e190 y w v5 z (K x u)))) (e2893 x (L y w v5) z u))
theorem e3758 [Identities X] (x y z u w : X) : (K x (b (y*((K x z)*u)) (y*(u*w)))) = (K x (L w ((K x z)*u) y)) :=
  (Eq.trans (Eq.symm (e3756 x w u z y)) (e3757 x w u z ((K x z)*u) y))
theorem e3759 [Identities X] (x y z u w v5 : X) : (K x (b (y*(L (K z x) u w)) v5)) = (K x (b y v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) v5))) (e3062 z u w x))) (e2813 x y (s (1:X) (L (s (1:X) z) u w)) v5))
theorem e3760 [Identities X] (x y z u w : X) : (K x (b (y*(z*(K u x))) w)) = (K x (b (y*z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e37 y z (K u x)))) (e3759 x (y*z) u z y w))
theorem e3761 [Identities X] (x y z u w : X) : (K x (b (y*((K x z)*u)) w)) = (K x (b (y*u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) w))) (e2556 x z u))) (e3760 x y ((K x z)*u) (T z u) w)))
theorem e3762 [Identities X] (x y z u w : X) : (K x (L y ((K x z)*u) w)) = (K x (b (w*u) (w*(u*y)))) :=
  (Eq.trans (Eq.symm (e3758 x w z u y)) (e3761 x w z u (w*(u*y))))
theorem e3763 [Identities X] (x y z u w : X) : (K x (L y ((K x z)*u) w)) = (K x (L y u w)) :=
  (Eq.trans (e3762 x y z u w) (congrArg (fun j : X => (K x j)) (Eq.symm (e30 y u w))))
theorem e3764 [Identities X] (x y z u w : X) : (K (L x ((K y z)*u) w) y) = (s (b y (1:X)) (b y (K y (L x u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b y (1:X)) (b y j))) (e3763 y x z u w))) (e3099 y (L x ((K y z)*u) w))))
theorem e3765 [Identities X] (x y z u w : X) : (K (L x ((K y z)*u) w) y) = (K (L x u w) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3764 x y z u w))) (e3099 y (L x u w)))
theorem e3766 [Identities X] (x y z u : X) : (K (L x (T y z) u) z) = (K (L x y u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x j u) z)) (e2466 z y))) (e3765 x z y (T y z) u)))
theorem e3767 [Identities X] (x y z u : X) : (K x (L (R y (b x z) y) z u)) = (K (L x (y*(b x z)) u) y) :=
  (Eq.trans (Eq.symm (e3752 x y z u)) (e3766 x (y*(b x z)) y u))
theorem e3768 (x y z : X) : (b x ((s x y)*(y*z))) = (L z y (s x y)) :=
  (Eq.symm (Eq.trans (e30 z y (s x y)) (congrArg (fun j : X => (b j ((s x y)*(y*z)))) (e17 x y))))
theorem e3769 (x y : X) : (T (s (x*y) x) (x*y)) = (L y x (s (x*y) x)) :=
  (Eq.trans (e13 (s (x*y) x) (x*y)) (e3768 (x*y) x y))
theorem e3770 [Identities X] (x y : X) : ((L x y (s (y*x) y))*y) = (y*(T x (y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e3769 y x))) (e174 y x (y*x)))
theorem e3771 [Identities X] (x y z : X) : (x*(T y (x*y))) = (z*x) → (L y x (s (x*y) x)) = z :=
  fun h1 => (e18 (L y x (s (x*y) x)) x z (Eq.trans (e3770 y x) h1))
theorem e3772 [Identities X] (x y : X) : (L x y (s (y*x) y)) = (L x y x) :=
  (e3771 y x (L x y x) (e2304 y x))
theorem e3773 [Identities X] (x y : X) : (L x y (x*(K y x))) = (L x y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e2350 y x))) (e3772 x y))
theorem e3774 [Identities X] (x y : X) : (T (x*(K y x)) ((x*(K y x))*y)) = (L x y (x*(K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (x*(K y x)))) (e2592 x y))) (e152 (x*(K y x)) y)))
theorem e3775 [Identities X] (x y z : X) : (T x (T y (b x z))) = (x*(K x (T y z))) :=
  (Eq.trans (e2349 x (T y (b x z))) (congrArg (fun j : X => (x*j)) (e3369 x y z)))
theorem e3776 [Identities X] (x y z : X) : (T x (T y (b x z))) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (e2349 x (T y z)) (Eq.symm (e3775 x y z))))
theorem e3777 [Identities X] (x y z u w : X) : (b (L x y z) (L (T x (T u w)) y z)) = (K (L x y z) (T u (b x w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) (L j y z))) (e3776 x u w))) (e3538 x y z (T u (b x w))))
theorem e3778 [Identities X] (x y z u w : X) : (K (L x y z) (T u (b x w))) = (K (L x y z) (T u w)) :=
  (Eq.trans (Eq.symm (e3777 x y z u w)) (e3538 x y z (T u w)))
theorem e3779 [Identities X] (x y z u w : X) : (K (T x (b y z)) (L y u w)) = (s (1:X) (K (L y u w) (T x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e3778 y u w x z))) (e2533 (L y u w) (T x (b y z)))))
theorem e3780 [Identities X] (x y z u w : X) : (K (T x (b y z)) (L y u w)) = (K (T x z) (L y u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3779 x y z u w))) (e2533 (L y u w) (T x z)))
theorem e3781 [Identities X] (x y z u w : X) : (K (T x (b y z)) (L y u w)) = (K x (T (L y u w) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3780 x y z u w))) (e2562 x z (L y u w)))
theorem e3782 [Identities X] (x y z u w : X) : (K (T x (b y z)) (L y u w)) = (K x (L (T y z) u w)) :=
  (Eq.trans (e3781 x y z u w) (congrArg (fun j : X => (K x j)) (Eq.symm (e41 y z u w))))
theorem e3783 [Identities X] (x y z u w : X) : (K x (T (L y z u) (b y w))) = (K x (L (T y w) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3782 x y w z u)) (e2562 x (b y w) (L y z u))))
theorem e3784 [Identities X] (x y z u w : X) : (K x (L (T y (b y z)) u w)) = (K x (L (T y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e41 y (b y z) u w)))) (e3783 x y u w z))
theorem e3785 [Identities X] (x y z u w : X) : (K x (L (T y (y*z)) u w)) = (K x (L (T y z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (T y j) u w))) (e9 y z))) (e3784 x y (y*z) u w)))
theorem e3786 [Identities X] (x y z u w : X) : (K x (L (L y z (y*(K z y))) u w)) = (K x (L (T (y*(K z y)) z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u w))) (e3774 y z))) (e3785 x (y*(K z y)) z u w))
theorem e3787 [Identities X] (x y z u w : X) : (K x (L (L y z (y*(K z y))) u w)) = (K x (L y u w)) :=
  (Eq.trans (e3786 x y z u w) (congrArg (fun j : X => (K x (L j u w))) (e2592 y z)))
theorem e3788 [Identities X] (x y z u w : X) : (K x (L (L y z y) u w)) = (K x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u w))) (e3773 y z))) (e3787 x y z u w))
theorem e3789 [Identities X] (x y z u w : X) : (K x (L (R y z y) u w)) = (K x (L y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u w))) (e2340 y z))) (e3788 x (R y z y) z u w)))
theorem e3790 [Identities X] (x y z u : X) : (K (L x (y*(b x z)) u) y) = (K x (L y z u)) :=
  (Eq.trans (Eq.symm (e3767 x y z u)) (e3789 x y (b x z) z u))
theorem e3791 [Identities X] (x y z u : X) : (K (L x (b x y) z) u) = (K x (L u y z)) :=
  (Eq.trans (Eq.symm (e3742 x u (b x y) z)) (e3790 x u y z))
theorem e3792 [Identities X] (x y z u : X) : (K (L x (b x y) z) u) = (L (K x u) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L x j z) u)) (e451 y x))) (e2656 x y (b x y) z u))
theorem e3793 [Identities X] (x y z u : X) : (L (K x y) z u) = (K x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3791 x z u y)) (e3792 x z u y)))
theorem e3794 [Identities X] (x y z u : X) : (K x (L (T y x) z u)) = (K x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e41 y x z u)))) (e2801 x (L y z u)))
theorem e3795 [Identities X] (x y : X) : (T (x*y) (T x y)) = (T (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) j)) (e2301 x y))) (e3146 (x*y) x))
theorem e3796 [Identities X] (x y z : X) : ((T x y)*(K z (T (x*y) x))) = ((K z (x*y))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(K z j))) (e3795 x y))) (e2557 (T x y) z (x*y)))
theorem e3797 [Identities X] (x y z u : X) : ((T x y)*z) = ((K u (x*y))*(T x y)) → (K u (T (x*y) x)) = z :=
  fun h1 => (e24 (T x y) (K u (T (x*y) x)) z (Eq.trans (e3796 x y u) (Eq.symm h1)))
theorem e3798 [Identities X] (x y z u : X) : ((T x y)*z) = (x*u) → (x*(b (T x y) u)) = z :=
  fun h1 => (e24 (T x y) (x*(b (T x y) u)) z (Eq.trans (e1043 x y u) (Eq.symm h1)))
theorem e3799 [Identities X] (x y : X) : (x*(b (T x y) y)) = (T y x) :=
  (e3798 x y (T y x) y (e1743 x y))
theorem e3800 [Identities X] (x y : X) : (s (T x y) (b (T y x) x)) = y :=
  (e19 y (b (T y x) x) (T x y) (e3799 y x))
theorem e3801 [Identities X] (x y : X) : (b (s x y) (T x (s x (s x y)))) = (s (x*y) x) :=
  (e117 (s x y) (s (x*y) x) (T x (s x (s x y))) (e2260 x y))
theorem e3802 [Identities X] (x y : X) : (b (s x y) (T x y)) = (s (x*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e2265 x y))) (e3801 x y))
theorem e3803 [Identities X] (x y : X) : (s ((x*y)*y) (x*y)) = (b x (T (x*y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T (x*y) y))) (e15 x y))) (e3802 (x*y) y)))
theorem e3804 [Identities X] (x y z u : X) : (L (R (T x y) z u) y x) = (R (T x (x*y)) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e152 x y))) (e168 (T x y) y x z u)))
theorem e3805 [Identities X] (x y z u w v5 : X) : (x*(L (R (T y x) z u) w v5)) = ((L (R y z u) w v5)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j w v5))) (Eq.symm (e55 y x z u)))) (e77 x (R y z u) w v5))
theorem e3806 [Identities X] (x y z u : X) : (x*(R (T y (y*x)) z u)) = ((L (R y z u) x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3804 y x z u))) (e3805 x y z u x y))
theorem e3807 [Identities X] (x y : X) : ((L (R x y x) y x)*y) = (y*(T x (T y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e2283 x y))) (e3806 y x y x)))
theorem e3808 [Identities X] (x y : X) : (T (s (x*y) x) (T x y)) = (L (R y x y) x y) :=
  (Eq.symm (e16 (T (s (x*y) x) (T x y)) x (x*(T y (T x y))) (L (R y x y) x y) (e174 x y (T x y)) (e3807 y x)))
theorem e3809 [Identities X] (x y : X) : (T (b x (T (x*y) y)) (T (x*y) y)) = (L (R y (x*y) y) (x*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T (x*y) y))) (e3803 x y))) (e3808 (x*y) y))
theorem e3810 [Identities X] (x y : X) : (T (b x (T (x*y) y)) (T (x*y) y)) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e3809 x y))) (e2295 y (x*y)))
theorem e3811 [Identities X] (x y : X) : (b (T x y) (s (x*y) x)) = (b x y) :=
  (e117 (T x y) (b x y) (s (x*y) x) (e2726 x y))
theorem e3812 [Identities X] (x y : X) : (b (T x y) (s (x*y) x)) = (T (s y x) (T x y)) :=
  (Eq.symm (Eq.trans (e13 (s y x) (T x y)) (congrArg (fun j : X => (b (T x y) j)) (e731 y x))))
theorem e3813 [Identities X] (x y : X) : (T (s x y) (T y x)) = (b y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e3811 y x)) (e3812 y x)))
theorem e3814 [Identities X] (x y : X) : (b (b x y) (K (b (T y x) (s (y*x) y)) (T y x))) = (T (b (b x y) (1:X)) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) (K (b (T y x) j) (T y x)))) (e2287 y x))) (e1172 (b x y) (T y x)))
theorem e3815 [Identities X] (x y : X) : (b (b x y) (K (T (s x y) (T y x)) (T y x))) = (T (b (b x y) (1:X)) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) (K j (T y x)))) (e3812 y x))) (e3814 x y))
theorem e3816 [Identities X] (x y : X) : ((b x y)*(T (b (b x y) (1:X)) (T y x))) = (K (T (s x y) (T y x)) (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e3815 x y))) (e3 (b x y) (K (T (s x y) (T y x)) (T y x))))
theorem e3817 [Identities X] (x y : X) : (K (T (s x y) (T y x)) (T y x)) = (b x (y*(T (b y x) (T y x)))) :=
  (Eq.trans (Eq.symm (e3816 x y)) (e581 x y (T y x)))
theorem e3818 [Identities X] (x y : X) : (b x (y*(T (b y x) (T y x)))) = (K (b y x) (T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T y x))) (e3813 x y))) (e3817 x y)))
theorem e3819 [Identities X] (x y : X) : (T (b x y) (T x y)) = (T (b x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e3813 y x))) (e467 y x (T x y))))
theorem e3820 [Identities X] (x y : X) : (b x (y*(T (b y x) (T y x)))) = (K (b y x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*j))) (Eq.symm (e3819 y x)))) (e3278 x y))
theorem e3821 [Identities X] (x y : X) : (K (b x y) (T x y)) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (e3818 y x)) (e3820 y x))
theorem e3822 [Identities X] (x y : X) : (K (b x (x*y)) x) = (K y (T x (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T x (x*y)))) (e9 x y))) (e3821 x (x*y))))
theorem e3823 [Identities X] (x y : X) : (K x (T y (y*x))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e9 y x))) (e3822 y x)))
theorem e3824 [Identities X] (x y : X) : (K x (T y (x*y))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e2674 y x)))) (e3823 x y))
theorem e3825 [Identities X] (x y : X) : (K x (T (b x y) y)) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b x y) j))) (e3 x y))) (e3824 x (b x y)))

end AimBound.Cert
