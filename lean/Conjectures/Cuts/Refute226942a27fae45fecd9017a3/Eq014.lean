import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq013

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:13034. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e8029 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*u) ((R z w v5)*u)))) = (a (K x (K (R y z u) z)) w v5) :=
  (Eq.symm (Eq.trans (Eq.symm (e8025 x (R y z u) z w v5)) (e8028 x y z u w v5)))
theorem e8030 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*u) ((R z w v5)*u)))) = (a (K x (K z (R y z u))) w v5) :=
  (Eq.trans (e8029 x y z u w v5) (congrArg (fun j : X => (a j w v5)) (e3184 x (R y z u) z)))
theorem e8031 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*u) ((R z w v5)*u)))) = (a (K x (K z y)) w v5) :=
  (Eq.trans (e8030 x y z u w v5) (congrArg (fun j : X => (a (K x j) w v5)) (e4407 z y u)))
theorem e8032 [Identities X] (x y z u w v5 : X) : (K x (K (b (R y z u) y) (R w y v5))) = (a (K x (K y w)) z u) :=
  (Eq.trans (e8027 x y z u w v5) (e8031 x w y v5 z u))
theorem e8033 [Identities X] (x y z u w : X) : (K x (b (R (b y z) u w) (1:X))) = (R (K x (b z y)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e2484 x y z))) (e3154 x (b y z) u w)))
theorem e8034 [Identities X] (x y z u w : X) : (K x (K y (b (R (b z (R z u w)) z (u*w)) (1:X)))) = (K x (K (a z u w) (T y (z*(u*w))))) :=
  (Eq.trans (e4759 x y (R (b z (R z u w)) z (u*w))) (congrArg (fun j : X => (K x j)) (e7373 z u w y)))
theorem e8035 [Identities X] (x y z u w : X) : (K x (R (K y (b (R z u w) z)) z (u*w))) = (K x (K (a z u w) (T y (z*(u*w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8033 y z (R z u w) z (u*w)))) (e8034 x y z u w))
theorem e8036 [Identities X] (x y z u w : X) : (K x (K (b (R y z u) y) (R w y (z*u)))) = (K x (K (a y z u) (T w (y*(z*u))))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8035 x w y z u)) (e4772 x w (b (R y z u) y) y (z*u))))
theorem e8037 [Identities X] (x y z u w : X) : (K x (K (a y z u) (T w (y*(z*u))))) = (a (K x (K y w)) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (e8032 x y z u w (z*u))) (e8036 x y z u w)))
theorem e8038 [Identities X] (x y z u : X) : (a (K x (K y ((y*z)*u))) z u) = (K x (K (y*z) (a y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e7962 x y z u)) (e8037 x y z u ((y*z)*u))))
theorem e8039 [Identities X] (x y z u : X) : (K x (K (y*z) (a y z u))) = (a (K y (K x (z*u))) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e7761 x y z u))) (e8038 x y z u)))
theorem e8040 [Identities X] (x y z u : X) : (a (K (x*y) (K z u)) x y) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (K (x*y) (K z u)) x j)) (e9 x y))) (e7434 (x*y) z u x))
theorem e8041 [Identities X] (x y z u : X) : (a (K x (K y (z*u))) z u) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e2585 (z*u) y x))) (e8040 z u y x))
theorem e8042 [Identities X] (x y z u : X) : (K x (K (y*z) (a y z u))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e8039 x y z u))) (e8041 y x z u))
theorem e8043 [Identities X] (x y z u : X) : (K x (K (a y z u) (y*(z*u)))) = (1:X) :=
  (Eq.trans (e7927 x y z u) (e8042 x y z u))
theorem e8044 [Identities X] (x y z u : X) : (K x (s ((y*z)*u) (y*(z*u)))) = (K x (T (a y z u) (y*(z*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j (y*(z*u))))) (Eq.symm (e267 y z u)))) (e3182 x (y*(z*u)) ((y*z)*u))))
theorem e8045 [Identities X] (x y z u : X) : ((K x (a y z u))*(K x (K (a y z u) (y*(z*u))))) = (K x (s ((y*z)*u) (y*(z*u)))) :=
  (Eq.trans (e3968 x (a y z u) (y*(z*u))) (Eq.symm (e8044 x y z u)))
theorem e8046 [Identities X] (x y z u : X) : (K x (s ((y*z)*u) (y*(z*u)))) = ((K x (a y z u))*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (a y z u))*j)) (e8043 x y z u))) (e8045 x y z u)))
theorem e8047 [Identities X] (x y z u : X) : (K x (s ((y*z)*u) (y*(z*u)))) = (K x (a y z u)) :=
  (Eq.symm (e111 (K x (a y z u)) (K x (s ((y*z)*u) (y*(z*u)))) (Eq.symm (e8046 x y z u))))
theorem e8048 [Identities X] (x y z u : X) : (R (K x (b y z)) z u) = (K x (R (b y z) y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x (b y z)) j u)) (e3 y z))) (e5236 x (b y z) y u))
theorem e8049 [Identities X] (x y z u : X) : (R (K x (b y (R y z u))) (R y z u) (z*u)) = (K x (s ((y*z)*u) (y*(z*u)))) :=
  (Eq.trans (e8048 x y (R y z u) (z*u)) (congrArg (fun j : X => (K x j)) (e7368 y z u)))
theorem e8050 [Identities X] (x y z u : X) : (R (K x (b y (R y z u))) (R y z u) (z*u)) = (K x (a y z u)) :=
  (Eq.trans (e8049 x y z u) (e8047 x y z u))
theorem e8051 [Identities X] (x y z u : X) : (R (a (K x y) (z*y) u) (R y z u) (z*u)) = (K x (a y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (R y z u) (z*u))) (Eq.symm (e7760 x y z u)))) (e8050 x y z u))
theorem e8052 [Identities X] (x y : X) : ((K (x*y) x)*(K x y)) = (a x y x) :=
  (Eq.trans (e5329 x y) (e5334 x y))
theorem e8053 [Identities X] (x y : X) : ((a x y x)*(K y x)) = (K (x*y) x) :=
  (e2501 (K (x*y) x) x y (a x y x) (e8052 x y))
theorem e8054 [Identities X] (x y : X) : ((a x y x)*(K y x)) = (K (y*x) x) :=
  (Eq.symm (Eq.trans (e5463 y x) (Eq.symm (e8053 x y))))
theorem e8055 [Identities X] (x y z u : X) : (a (K (x*y) y) z u) = (a (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e8054 y x))) (e7360 y x (K x y) z u))
theorem e8056 [Identities X] (x y z u : X) : (a (K x (b y x)) z u) = (a (K y (b y x)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (K j (b y x)) z u)) (e3 y x))) (e8055 y (b y x) z u))
theorem e8057 [Identities X] (x y : X) : ((a x (s y x) x)*(K x y)) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e5327 y x))) (e6372 y x (b x y)))
theorem e8058 [Identities X] (x y z u : X) : (a (K x (b x y)) z u) = (a (K x y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e8057 x y))) (e7360 x (s y x) (K x y) z u))
theorem e8059 [Identities X] (x y z u : X) : (a (K x (b y x)) z u) = (a (K y x) z u) :=
  (Eq.trans (Eq.symm (Eq.symm (e8056 x y z u))) (e8058 y x z u))
theorem e8060 [Identities X] (x y z u : X) : (a (K (b x y) y) z u) = (a (K y x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e3149 y x))) (e8059 y (b x y) z u)))
theorem e8061 [Identities X] (x y : X) : (b (b x (R x y x)) (K (x*y) x)) = (K y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K (x*y) x))) (e5329 x y))) (e2475 (K (x*y) x) x y))
theorem e8062 [Identities X] (x y : X) : (b (a x y x) (K (x*y) x)) = (K y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K (x*y) x))) (e5334 x y))) (e8061 x y))
theorem e8063 [Identities X] (x y : X) : (b (a x (b y (1:X)) x) (K (b y x) x)) = (K (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x (b y (1:X)) x) j)) (e3715 x y))) (e8062 x (b y (1:X))))
theorem e8064 [Identities X] (x y z u : X) : (a (K (b x (1:X)) y) z u) = (a (K (b x y) y) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e8063 y x))) (e7361 y (b x (1:X)) (K (b x y) y) z u))
theorem e8065 [Identities X] (x y z u : X) : (a (K (b x (1:X)) y) z u) = (a (K y x) z u) :=
  (Eq.trans (e8064 x y z u) (e8060 x y z u))
theorem e8066 [Identities X] (x y z u : X) : (a (K x (b y (1:X))) z u) = (a (K y x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e1141 y x))) (e8065 (b y (1:X)) x z u)))
theorem e8067 [Identities X] (x y z u : X) : ((K (b x (1:X)) y)*(K y (b (R x z u) (1:X)))) = (a (K y (b x (1:X))) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) y)*j)) (e3154 y x z u))) (e7452 (b x (1:X)) y z u))
theorem e8068 [Identities X] (x y z u : X) : ((K (b x (1:X)) y)*(K y (b (R x z u) (1:X)))) = (a (K x y) z u) :=
  (Eq.trans (e8067 x y z u) (e8066 y x z u))
theorem e8069 [Identities X] (x y z u w v5 : X) : (a (K x (b (R y z u) (1:X))) w v5) = (a (K y (R x z u)) w v5) :=
  (Eq.trans (e8066 x (R y z u) w v5) (congrArg (fun j : X => (a j w v5)) (e6812 y z u x)))
theorem e8070 [Identities X] (x y : X) : (b (x*(T (b x (1:X)) y)) (1:X)) = (K y (b x (1:X))) :=
  (Eq.trans (e1880 x y) (Eq.symm (e2347 y (b x (1:X)))))
theorem e8071 [Identities X] (x y z u w v5 : X) : ((R (x*(T (b x (1:X)) y)) z u)*(R (b (R (x*(T (b x (1:X)) y)) z u) (1:X)) w v5)) = (R ((x*(T (b x (1:X)) y))*(R (K y (b x (1:X))) w v5)) z u) :=
  (Eq.trans (e1514 (x*(T (b x (1:X)) y)) z u w v5) (congrArg (fun j : X => (R ((x*(T (b x (1:X)) y))*(R j w v5)) z u)) (e8070 x y)))
theorem e8072 [Identities X] (x y z u w v5 : X) : ((K (b (R x y z) (1:X)) u)*(R (b (R (x*(T (b x (1:X)) u)) y z) (1:X)) w v5)) = (R ((x*(T (b x (1:X)) u))*(R (K u (b x (1:X))) w v5)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (R (x*(T (b x (1:X)) u)) y z) (1:X)) w v5))) (e3972 x u y z))) (e8071 x u y z w v5))
theorem e8073 [Identities X] (x y z u w v5 : X) : (R ((x*(T (b x (1:X)) y))*(R (K y (b x (1:X))) z u)) w v5) = ((K (b (R x w v5) (1:X)) y)*(R (b (K (b (R x w v5) (1:X)) y) (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b (R x w v5) (1:X)) y)*(R (b j (1:X)) z u))) (e3972 x y w v5))) (e8072 x w v5 y z u)))
theorem e8074 [Identities X] (x y z u w v5 : X) : (R ((x*(T (b x (1:X)) y))*(R (K y (b x (1:X))) z u)) w v5) = ((K (b (R x w v5) (1:X)) y)*(R (K y (b (R x w v5) (1:X))) z u)) :=
  (Eq.trans (e8073 x y z u w v5) (congrArg (fun j : X => ((K (b (R x w v5) (1:X)) y)*(R j z u))) (e2399 (b (R x w v5) (1:X)) y)))
theorem e8075 [Identities X] (x y z u w v5 : X) : (R ((x*(T (b x (1:X)) y))*(R (K y (b x (1:X))) z u)) w v5) = ((K (b (R x w v5) (1:X)) y)*(K y (b (R (R x w v5) z u) (1:X)))) :=
  (Eq.trans (e8074 x y z u w v5) (congrArg (fun j : X => ((K (b (R x w v5) (1:X)) y)*j)) (e3154 y (R x w v5) z u)))
theorem e8076 [Identities X] (x y z u w v5 : X) : ((K (b (R x y z) (1:X)) u)*(K u (b (R (R x y z) w v5) (1:X)))) = (R ((K (b x (1:X)) u)*(R (K u (b x (1:X))) w v5)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (j*(R (K u (b x (1:X))) w v5)) y z)) (e2360 x u))) (e8075 x u w v5 y z)))
theorem e8077 [Identities X] (x y z u w v5 : X) : ((K (b (R x y z) (1:X)) u)*(K u (b (R (R x y z) w v5) (1:X)))) = (R ((K (b x (1:X)) u)*(K u (b (R x w v5) (1:X)))) y z) :=
  (Eq.trans (e8076 x y z u w v5) (congrArg (fun j : X => (R ((K (b x (1:X)) u)*j) y z)) (e3154 u x w v5)))
theorem e8078 [Identities X] (x y z u w v5 : X) : (R ((K (b x (1:X)) y)*(K y (b (R x z u) (1:X)))) w v5) = (a (K y (b (R x w v5) (1:X))) z u) :=
  (Eq.trans (Eq.symm (e8077 x w v5 y z u)) (e8067 (R x w v5) y z u))
theorem e8079 [Identities X] (x y z u w v5 : X) : (R ((K (b x (1:X)) y)*(K y (b (R x z u) (1:X)))) w v5) = (a (K x (R y w v5)) z u) :=
  (Eq.trans (e8078 x y z u w v5) (e8069 y x w v5 z u))
theorem e8080 [Identities X] (x y z u w v5 : X) : (a (K x (R y z u)) w v5) = (R (a (K x y) w v5) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e8068 x y w v5))) (e8079 x y w v5 z u)))
theorem e8081 [Identities X] (x y z u : X) : (a (K x (R y (R y z u) (z*u))) (z*y) u) = (K x (a y z u)) :=
  (Eq.trans (e8080 x y (R y z u) (z*u) (z*y) u) (e8051 x y z u))
theorem e8082 [Identities X] (x y z u w : X) : (R (K (x*y) (x*(R y z u))) (x*(R y z u)) w) = (a (K x y) (z*y) u) :=
  (Eq.trans (e5245 (x*y) (x*(R y z u)) w) (e7719 x y z u))
theorem e8083 [Identities X] (x y z u w : X) : (R (a (K x y) (z*y) u) (x*(R y z u)) w) = (a (K x y) (z*y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*(R y z u)) w)) (e7719 x y z u))) (e8082 x y z u w))
theorem e8084 [Identities X] (x y z u w : X) : (a (K x (R y (x*(R y z u)) w)) (z*y) u) = (a (K x y) (z*y) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e8080 x y (x*(R y z u)) w (z*y) u))) (e8083 x y z u w))
theorem e8085 [Identities X] (x y z u w : X) : (K x (R (R y x z) u w)) = (K x (R y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e547 y u w x z))) (e4407 x (R y u w) z))
theorem e8086 [Identities X] (x y z u w : X) : (R (K x (R y z u)) ((y*z)*u) w) = (K x (R (R y z u) (z*u) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R (R y z u) j w))) (e809 y z u))) (e3458 x (R y z u) ((y*z)*u) w)))
theorem e8087 [Identities X] (x y z u : X) : (R (K x (R y x z)) ((y*x)*z) u) = (K x (R y (x*z) u)) :=
  (Eq.trans (e8086 x y x z u) (e8085 x y z (x*z) u))
theorem e8088 [Identities X] (x y z u : X) : (R (K x y) ((y*x)*z) u) = (K x (R y (x*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j ((y*x)*z) u)) (e4407 x y z))) (e8087 x y z u))
theorem e8089 [Identities X] (x y z u : X) : (K (b (R x (y*z) u) (1:X)) y) = (K (b x (1:X)) (R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3472 (b x (1:X)) y z u)) (e3973 x y (y*z) u)))
theorem e8090 [Identities X] (x y z u w v5 : X) : (a (R (K x y) ((y*x)*z) u) w v5) = (a (K (b (R y (x*z) u) (1:X)) x) w v5) :=
  (Eq.symm (Eq.trans (e8065 (R y (x*z) u) x w v5) (congrArg (fun j : X => (a j w v5)) (Eq.symm (e8088 x y z u)))))
theorem e8091 [Identities X] (x y z u w v5 : X) : (a (R (K x y) ((y*x)*z) u) w v5) = (a (K (b y (1:X)) (R x z u)) w v5) :=
  (Eq.trans (e8090 x y z u w v5) (congrArg (fun j : X => (a j w v5)) (e8089 y x z u)))
theorem e8092 [Identities X] (x y z u w v5 : X) : (a (R (K x y) ((y*x)*z) u) w v5) = (a (K (R x z u) y) w v5) :=
  (Eq.trans (Eq.symm (Eq.symm (e8091 x y z u w v5))) (e8065 y (R x z u) w v5))
theorem e8093 [Identities X] (x y z u w v5 : X) : (a (K x (R y (x*z) u)) w v5) = (a (K (R x z u) y) w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w v5)) (e8088 x y z u))) (e8092 x y z u w v5))
theorem e8094 [Identities X] (x y z u w v5 : X) : (a (K x (R y (x*z) u)) w v5) = (a (K x (R y z u)) w v5) :=
  (Eq.trans (e8093 x y z u w v5) (congrArg (fun j : X => (a j w v5)) (e6812 x z u y)))
theorem e8095 [Identities X] (x y z u w : X) : (a (K x (R y (R y z u) w)) (z*y) u) = (a (K x y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e8084 x y z u w)) (e8094 x y (R y z u) w (z*y) u)))
theorem e8096 [Identities X] (x y z u : X) : (a (K x y) (z*y) u) = (K x (a y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8081 x y z u)) (e8095 x y z u (z*u))))
theorem e8097 [Identities X] (x y z : X) : (T (x*(s y x)) (K z y)) = (x*(s y x)) :=
  (Eq.trans (e2136 x y (K z y)) (congrArg (fun j : X => (x*(s j x))) (e1070 y z)))
theorem e8098 [Identities X] (x y z u : X) : (T (x*(s y x)) (K z y)) = (x*u) → (s y x) = u :=
  fun h1 => (e24 x (s y x) u (Eq.trans (Eq.symm (e8097 x y z)) h1))
theorem e8099 [Identities X] (x y : X) : (T (s x y) (K y x)) = (s x y) :=
  (Eq.symm (e8098 y x y (T (s x y) (K y x)) (e2579 y (s x y) x)))
theorem e8100 [Identities X] (x y : X) : ((K x y)*(s y x)) = ((s y x)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e8099 y x))) (e23 (K x y) (s y x)))
theorem e8101 [Identities X] (x y : X) : (s x (y*(K x y))) = ((K y x)*(s x y)) :=
  (Eq.trans (e5197 x y x) (Eq.symm (e8100 y x)))
theorem e8102 [Identities X] (x y : X) : ((T x y)*(b x (s y x))) = (s y (x*(K y x))) :=
  (Eq.trans (e2768 x y (s y x)) (Eq.symm (e8101 y x)))
theorem e8103 [Identities X] (x y z : X) : ((s (s x y) y)*(T y z)) = (s x (y*(K z y))) :=
  (Eq.trans (e2443 (s x y) y z) (Eq.symm (e5197 x y z)))
theorem e8104 [Identities X] (x y : X) : ((s (s x y) y)*(T y x)) = ((T y x)*(b y (s x y))) :=
  (Eq.trans (e8103 x y x) (Eq.symm (e8102 y x)))
theorem e8105 [Identities X] (x y z u : X) : ((L (K x y) x z)*u) = ((T x y)*(b x u)) :=
  (Eq.symm (Eq.trans (e2768 x y u) (congrArg (fun j : X => (j*u)) (Eq.symm (e2440 x y z)))))
theorem e8106 [Identities X] (x y z : X) : ((s x y)*(y*(T (K y z) x))) = ((T y z)*(b y x)) :=
  (Eq.trans (e119 x y (K y z)) (e8105 y z (s x y) x))
theorem e8107 [Identities X] (x y z : X) : ((s x y)*(T y (T z x))) = ((T y z)*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e2569 y z x))) (e8106 x y z))
theorem e8108 [Identities X] (x y : X) : (T x (T y (s y x))) = (T x y) :=
  (e2 (s (s y x) x) (T x y) ((T x y)*(b x (s y x))) (T x (T y (s y x))) (e8104 y x) (e8107 (s y x) x y))
theorem e8109 [Identities X] (x y : X) : (T x (T (x*y) y)) = (T x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e6625 x y))) (e8108 x (x*y)))
theorem e8110 [Identities X] (x y : X) : ((K x (s y x))*(b x y)) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s y x))*j)) (e43 y x))) (e2466 x (s y x)))
theorem e8111 [Identities X] (x y z u : X) : (R (K x y) (s z x) u) = (R (K x y) (b x z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j u)) (e8110 x z))) (e5231 x y (s z x) (b x z) u))
theorem e8112 [Identities X] (x y z : X) : ((s (x*y) x)*(s x y)) = (y*z) → (s x (T y x)) = z :=
  fun h1 => (e24 y (s x (T y x)) z (Eq.trans (Eq.symm (e3859 x y)) h1))
theorem e8113 [Identities X] (x y : X) : ((K x y)*(s x y)) = (s x (T y x)) :=
  (Eq.symm (e8112 x y ((K x y)*(s x y)) (e4572 x y (s x y))))
theorem e8114 [Identities X] (x y z : X) : (b (R (K x y) (s x y) z) ((s x (T y x))*z)) = ((s x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (K x y) (s x y) z) (j*z))) (e8113 x y))) (e809 (K x y) (s x y) z))
theorem e8115 [Identities X] (x y z : X) : ((R (K x y) (s y x) z)*((s y (T x y))*z)) = ((s y x)*z) :=
  (Eq.trans (Eq.symm (e5063 y x (s y x) z ((s y (T x y))*z))) (e8114 y x z))
theorem e8116 [Identities X] (x y z : X) : ((R (K x y) (b x y) z)*((s y (T x y))*z)) = ((s y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((s y (T x y))*z))) (e8111 x y y z))) (e8115 x y z))
theorem e8117 [Identities X] (x y z u : X) : (x*((s y (T z y))*u)) = ((s y z)*u) → (R (K z y) (b z y) u) = x :=
  fun h1 => (e18 (R (K z y) (b z y) u) ((s y (T z y))*u) x (Eq.trans (e8116 z y u) (Eq.symm h1)))
theorem e8118 [Identities X] (x y z u : X) : ((R x y x)*(b (T x z) u)) = (((K z x)*u)*(a x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y x)*j)) (e4992 x z u))) (e6106 x y ((K z x)*u)))
theorem e8119 [Identities X] (x y z u : X) : (((K x y)*z)*(a y u y)) = (y*(b (L (T y x) u y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5443 y u x z)) (e8118 y u x z)))
theorem e8120 [Identities X] (x y z u : X) : ((a x y x)*((K z x)*u)) = (x*(b (L (T x z) y x) u)) :=
  (Eq.trans (e5398 x y ((K z x)*u)) (e8119 z x u y))
theorem e8121 (x y z u : X) : (b ((R x y (z*u))*(y*z)) ((x*y)*(z*u))) = (L (L u z y) (y*z) (R x y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((R x y (z*u))*(y*z)) j)) (e72 x y (z*u)))) (e1800 (R x y (z*u)) y z u))
theorem e8122 [Identities X] (x y z u : X) : (b ((R (a x y x) (K y x) (z*u))*((K y x)*z)) ((K (x*y) x)*(z*u))) = (L (L u z (K y x)) ((K y x)*z) (R (a x y x) (K y x) (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((R (a x y x) (K y x) (z*u))*((K y x)*z)) (j*(z*u)))) (e8053 x y))) (e8121 (a x y x) (K y x) z u))
theorem e8123 [Identities X] (x y z u : X) : (L (L x y (K z u)) ((K z u)*y) (R (a u z u) (K z u) (y*x))) = (b ((a u z u)*((K z u)*y)) ((K (u*z) u)*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*((K z u)*y)) ((K (u*z) u)*(y*x)))) (e6368 u z (K z u) (y*x)))) (e8122 u z y x)))
theorem e8124 [Identities X] (x y z u : X) : (L (L x y (K z u)) ((K z u)*y) (R (a u z u) (K z u) (y*x))) = (b (u*(b (L (T u z) z u) y)) ((K (u*z) u)*(y*x))) :=
  (Eq.trans (e8123 x y z u) (congrArg (fun j : X => (b j ((K (u*z) u)*(y*x)))) (e8120 u z z y)))
theorem e8125 [Identities X] (x y z u : X) : (L (L x y (K z u)) ((K z u)*y) (R (a u z u) (K z u) (y*x))) = (b (u*(b (T u (u*z)) y)) ((K (u*z) u)*(y*x))) :=
  (Eq.trans (e8124 x y z u) (congrArg (fun j : X => (b (u*(b j y)) ((K (u*z) u)*(y*x)))) (e152 u z)))
theorem e8126 [Identities X] (x y z u : X) : (L (L x y (K z u)) ((K z u)*y) (R (a u z u) (K z u) (y*x))) = (b ((K (u*z) u)*y) ((K (u*z) u)*(y*x))) :=
  (Eq.trans (e8125 x y z u) (congrArg (fun j : X => (b j ((K (u*z) u)*(y*x)))) (e2523 u (u*z) y)))
theorem e8127 [Identities X] (x y z u : X) : (L (L x y (K z u)) ((K z u)*y) (R (a u z u) (K z u) (y*x))) = (L x y (K (u*z) u)) :=
  (Eq.symm (Eq.trans (e30 x y (K (u*z) u)) (Eq.symm (e8126 x y z u))))
theorem e8128 [Identities X] (x y z u : X) : (L (L x y (K z u)) ((K z u)*y) (a u z u)) = (L x y (K (u*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L x y (K z u)) ((K z u)*y) j)) (e6368 u z (K z u) (y*x)))) (e8127 x y z u))
theorem e8129 [Identities X] (x y z u : X) : (L x y (K (z*u) z)) = (L x y (K u z)) :=
  (Eq.trans (Eq.symm (e8128 x y u z)) (e7302 (L x y (K u z)) ((K u z)*y) z u))
theorem e8130 [Identities X] (x y z u : X) : (L x y (K (b z u) z)) = (L x y (K u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y (K j z))) (e3 z u))) (e8129 x y z (b z u))))
theorem e8131 [Identities X] (x y z u : X) : (L x (s y z) (K (b z y) u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (s y z) j)) (e4416 y z u))) (e4101 x (s y z) (T u y)))
theorem e8132 [Identities X] (x y z : X) : (L x (s y z) (K y z)) = x :=
  (Eq.trans (Eq.symm (e8130 x (s y z) z y)) (e8131 x y z z))
theorem e8133 [Identities X] (x y z : X) : ((s x (T y x))*(L z (s x y) (K x y))) = ((K x y)*((s x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L z (s x y) (K x y)))) (e8113 x y))) (e37 (K x y) (s x y) z))
theorem e8134 [Identities X] (x y z : X) : ((K x y)*((s x y)*z)) = ((s x (T y x))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (T y x))*j)) (e8132 z x y))) (e8133 x y z)))
theorem e8135 [Identities X] (x y z : X) : ((K x y)*((s y (T x y))*z)) = ((s y x)*z) :=
  (e2616 y x ((s y x)*z) ((s y (T x y))*z) (e8134 y x z))
theorem e8136 [Identities X] (x y z : X) : (R (K x y) (b x y) z) = (K x y) :=
  (e8117 (K x y) y x z (e8135 x y z))
theorem e8137 [Identities X] (x y z : X) : (R (K x (x*y)) y z) = (K x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x (x*y)) j z)) (e9 x y))) (e8136 x (x*y) z))
theorem e8138 [Identities X] (x y z u : X) : (K x (b (R (b y (1:X)) z u) x)) = (R (K x (x*y)) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e7746 x y))) (e6661 x (b y (1:X)) z u)))
theorem e8139 [Identities X] (x y z u : X) : (T x (b (R (b y (1:X)) z u) x)) = (x*(R (K x (x*y)) z u)) :=
  (Eq.trans (e2349 x (b (R (b y (1:X)) z u) x)) (congrArg (fun j : X => (x*j)) (e8138 x y z u)))
theorem e8140 [Identities X] (x y z : X) : (T x (b (R (b y (1:X)) y z) x)) = (x*(K x (x*y))) :=
  (Eq.trans (e8139 x y y z) (congrArg (fun j : X => (x*j)) (e8137 x y z)))
theorem e8141 [Identities X] (x y z : X) : (T x (b (R (b y (1:X)) y z) x)) = (T x (x*y)) :=
  (Eq.symm (Eq.trans (e2349 x (x*y)) (Eq.symm (e8140 x y z))))
theorem e8142 [Identities X] (x y z u : X) : (T x (b (R (b y (1:X)) y z) u)) = (T x (b (s z (y*z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j u))) (Eq.symm (e1546 y z)))) (e7810 x (s z (y*z)) u))
theorem e8143 [Identities X] (x y z : X) : (T x (b (s y (z*y)) x)) = (T x (x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8141 x z y)) (e8142 x z y x)))
theorem e8144 [Identities X] (x y z : X) : (T x (b (s y z) x)) = (T x (x*(s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (s y j) x))) (e17 z y))) (e8143 x y (s z y)))
theorem e8145 [Identities X] (x y z u : X) : ((K x y)*(T x z)) = ((K x z)*u) → (T x y) = u :=
  fun h1 => (e24 (K x z) (T x y) u (Eq.trans (e4925 x z y) h1))
theorem e8146 [Identities X] (x y z u : X) : ((K x (s y (b x z)))*u) = ((K x (b (s z y) x))*u) :=
  (e20 (K x (s y (b x z))) (K x (b (s z y) x)) u (e5004 x y z))
theorem e8147 [Identities X] (x y z : X) : (T x (s y (b x z))) = (T x (b (s z y) x)) :=
  (e8145 x (s y (b x z)) (b (s z y) x) (T x (b (s z y) x)) (e8146 x y z (T x (b (s z y) x))))
theorem e8148 [Identities X] (x y z : X) : (T x (s (y*x) z)) = (T x (s y (s z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e179 y z x))) (e3481 x (s y (s z x)) (s z x)))
theorem e8149 [Identities X] (x y z : X) : ((s x (s (y*z) y))*(K y z)) = (s x z) :=
  (e2501 (s x z) z y (s x (s (y*z) y)) (Eq.symm (e5198 x y z)))
theorem e8150 [Identities X] (x y z : X) : ((s x (s y z))*(K z (b z y))) = (s x (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (s j z))*(K z (b z y)))) (e3 z y))) (e8149 x z (b z y)))
theorem e8151 [Identities X] (x y z : X) : (T x (s y (s z x))) = (T x (s y (b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e8150 y z x))) (e2651 x (s y (s z x)) (b x z))))
theorem e8152 [Identities X] (x y z : X) : (T x (s (y*x) z)) = (T x (s y (b x z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8148 x y z))) (e8151 x y z))
theorem e8153 [Identities X] (x y z : X) : (T x (s (y*x) z)) = (T x (b (s z y) x)) :=
  (Eq.trans (e8152 x y z) (e8147 x y z))
theorem e8154 [Identities X] (x y z : X) : (T x (s (y*x) z)) = (T x (x*(s y z))) :=
  (Eq.trans (e8153 x y z) (e8144 x z y))
theorem e8155 [Identities X] (x y z : X) : (x*(K x (x*(s y z)))) = (T x (s (y*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e8154 x y z))) (e2349 x (x*(s y z)))))
theorem e8156 [Identities X] (x y z : X) : (K x (s (y*x) z)) = (K x (x*(s y z))) :=
  (Eq.symm (e2 x (K x (s (y*x) z)) (T x (s (y*x) z)) (K x (x*(s y z))) (Eq.symm (e2349 x (s (y*x) z))) (e8155 x y z)))
theorem e8157 [Identities X] (x y z : X) : (s ((K x y)*z) (b x z)) = (T x y) :=
  (e19 (T x y) (b x z) ((K x y)*z) (e2768 x y z))
theorem e8158 [Identities X] (x y z : X) : (s (x*(K y z)) (b y x)) = (T y (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y x))) (e2595 y z x))) (e8157 y (T z x) x))
theorem e8159 [Identities X] (x y z u : X) : (s (x*(K y (y*(s z u)))) (b y x)) = (T y (T (s (z*y) u) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (b y x))) (e8156 y z u))) (e8158 x y (s (z*y) u)))
theorem e8160 [Identities X] (x y z u : X) : (T x (T (s (y*x) z) u)) = (T x (T (x*(s y z)) u)) :=
  (Eq.trans (Eq.symm (e8159 u x y z)) (e8158 u x (x*(s y z))))
theorem e8161 [Identities X] (x y z u : X) : (T x (T (s (y*x) z) u)) = (T x (T (s y (s z x)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e750 y z x u))) (e3481 x (T (s y (s z x)) u) (s z x)))
theorem e8162 [Identities X] (x y z u : X) : (T x (T (y*(K x z)) u)) = (s (u*(T x y)) (T u x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (u*j) (T u x))) (e2651 x y z))) (e6182 u x (y*(K x z)))))
theorem e8163 [Identities X] (x y z u : X) : (T x (T (y*(K x z)) u)) = (T x (T y u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8162 x y z u))) (e6182 u x y))
theorem e8164 [Identities X] (x y z u : X) : (T x (T (s y (s z x)) u)) = (T x (T (s y (b x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j u))) (e8150 y z x))) (e8163 x (s y (s z x)) (b x z) u)))
theorem e8165 [Identities X] (x y z u : X) : (T x (T (s (y*x) z) u)) = (T x (T (s y (b x z)) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8161 x y z u))) (e8164 x y z u))
theorem e8166 [Identities X] (x y z u : X) : (T x (T (s y (b x z)) u)) = (T x (T (x*(s y z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8160 x y z u)) (e8165 x y z u)))
theorem e8167 [Identities X] (x y z : X) : (K x (T (b y (x*z)) z)) = (K x (s (x*z) y)) :=
  (Eq.trans (Eq.symm (e3370 x (b y (x*z)) z)) (e5183 x y (x*z)))
theorem e8168 [Identities X] (x y z : X) : (K x (T (b y (x*z)) z)) = (K x (s z (b x y))) :=
  (Eq.trans (e8167 x y z) (e5002 x z y))
theorem e8169 [Identities X] (x y z u w : X) : ((K x (T (b y (x*z)) z))*u) = (u*w) → (K x (T (s z (b x y)) u)) = w :=
  fun h1 => (e2957 x (s z (b x y)) u w (Eq.trans (congrArg (fun j : X => (j*u)) (Eq.symm (e8168 x y z))) h1))
theorem e8170 [Identities X] (x y z : X) : (K x (T (b y (x*z)) z)) = (K x (b (s y z) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8167 x y z))) (e5003 x z y))
theorem e8171 [Identities X] (x y z u : X) : ((K x (T (b y (x*z)) z))*u) = (u*(K x (T (b (s y z) x) u))) :=
  (Eq.symm (Eq.trans (e2557 u x (b (s y z) x)) (congrArg (fun j : X => (j*u)) (Eq.symm (e8170 x y z)))))
theorem e8172 [Identities X] (x y z u : X) : (K x (T (s y (b x z)) u)) = (K x (T (b (s z y) x) u)) :=
  (e8169 x z y u (K x (T (b (s z y) x) u)) (e8171 x z y u))
theorem e8173 [Identities X] (x y z u : X) : (x*(K x (T (b (s y z) x) u))) = (T x (T (s z (b x y)) u)) :=
  (Eq.symm (Eq.trans (e2349 x (T (s z (b x y)) u)) (congrArg (fun j : X => (x*j)) (e8172 x z y u))))
theorem e8174 [Identities X] (x y z u : X) : (T x (T (s y (b x z)) u)) = (T x (T (b (s z y) x) u)) :=
  (Eq.symm (Eq.trans (e2349 x (T (b (s z y) x) u)) (e8173 x z y u)))
theorem e8175 [Identities X] (x y z u : X) : (T x (T (b (s y z) x) u)) = (T x (T (x*(s z y)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8166 x z y u)) (e8174 x z y u)))
theorem e8176 [Identities X] (x y z : X) : (s (x*(T y (b z y))) (T x y)) = (T y (T (y*(b z (1:X))) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (T x y))) (e4258 y z))) (e6182 x y (y*(b z (1:X)))))
theorem e8177 [Identities X] (x y z : X) : (T x (T (x*(b y (1:X))) z)) = (T x (T (b y x) z)) :=
  (Eq.trans (Eq.symm (e8176 z x y)) (e6182 z x (b y x)))
theorem e8178 [Identities X] (x y : X) : (s (x*(s y x)) (T x (b x y))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(s y x)) j)) (e2238 x y))) (e450 x (s y x)))
theorem e8179 [Identities X] (x y : X) : ((s x (b y x))*(s (b y x) x)) = (s (s (b y x) x) (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (b y x) x) (b j (1:X)))) (e165 x y))) (e1146 (b y x) x)))
theorem e8180 [Identities X] (x y : X) : (s (s (b x y) y) (b x (1:X))) = (x*(s (b x y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (b x y) y))) (e165 y x))) (e8179 y x)))
theorem e8181 [Identities X] (x y : X) : ((x*(s (b x y) y))*(b x (1:X))) = (s (b x y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e8180 x y))) (e17 (s (b x y) y) (b x (1:X))))
theorem e8182 [Identities X] (x y : X) : ((x*(s (b x y) y))*(b x (1:X))) = (R (s (1:X) x) x (b x y)) :=
  (Eq.symm (Eq.trans (e635 x y) (Eq.symm (e8181 x y))))
theorem e8183 [Identities X] (x y : X) : (((s x y)*(s (x*(s y x)) (T x (b x y))))*(b (s x y) (1:X))) = (R (s (1:X) (s x y)) (s x y) (b (s x y) (T x (b x y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s x y)*(s j (T x (b x y))))*(b (s x y) (1:X)))) (e4903 x y))) (e8182 (s x y) (T x (b x y))))
theorem e8184 [Identities X] (x y : X) : (R (s (1:X) (s x y)) (s x y) (b (s x y) (T x (b x y)))) = (((s x y)*(s y x))*(b (s x y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((s x y)*j)*(b (s x y) (1:X)))) (e8178 x y))) (e8183 x y)))
theorem e8185 [Identities X] (x y : X) : (((s x y)*(s y x))*(b (s x y) (1:X))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (s x y) (1:X)))) (e1146 y x))) (e17 (s y x) (b (s x y) (1:X))))
theorem e8186 [Identities X] (x y : X) : (R (s (1:X) (s x y)) (s x y) (b (s x y) (T x (b x y)))) = (s y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8184 x y))) (e8185 x y))
theorem e8187 [Identities X] (x y : X) : (R (s (1:X) (s x y)) (s x y) (x*(s y x))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s (1:X) (s x y)) (s x y) j)) (e4903 x y))) (e8186 x y))
theorem e8188 [Identities X] (x y : X) : ((b (s x y) (s (1:X) (s y x)))*(R (s (1:X) (s y x)) (s y x) (y*(s x y)))) = (s (1:X) (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (s (1:X) (s y x)))*(R (s (1:X) (s y x)) (s y x) (y*(s x y))))) (e8187 y x))) (e6731 (s (1:X) (s y x)) (s y x) (y*(s x y))))
theorem e8189 [Identities X] (x y : X) : ((b (s x y) (s (1:X) (s y x)))*(s x y)) = (s (1:X) (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s x y) (s (1:X) (s y x)))*j)) (e8187 y x))) (e8188 x y))
theorem e8190 [Identities X] (x y : X) : (T (s x y) (b (s x y) (s (1:X) (s y x)))) = (s x y) :=
  (e1158 (s x y) (s (1:X) (s y x)) (s x y) (e8189 x y))
theorem e8191 [Identities X] (x y z : X) : (T x (b y (s (1:X) z))) = (T x (b y (b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e5731 y z))) (e2026 x (b y (s (1:X) z)) z)))
theorem e8192 [Identities X] (x y : X) : (T (s x y) (b (s x y) (b (s y x) (1:X)))) = (s x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e8190 x y)) (e8191 (s x y) (s x y) (s y x))))
theorem e8193 [Identities X] (x y : X) : ((b (s x y) (b (s y x) (1:X)))*(s x y)) = (b (s y x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s x y) (b (s y x) (1:X)))*j)) (e8192 x y))) (e1157 (s x y) (b (s y x) (1:X))))
theorem e8194 [Identities X] (x y z : X) : (x*(s (T (y*x) z) x)) = (T (x*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) z)) (e15 y x))) (e2136 x (y*x) z)))
theorem e8195 [Identities X] (x y z : X) : (T x (T (y*x) z)) = (T x (T (x*y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e8194 x y z))) (e3873 x (T (y*x) z))))
theorem e8196 [Identities X] (x y z : X) : (T (K x y) (z*y)) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e15 z y))) (e3190 x y (z*y))))
theorem e8197 [Identities X] (x y z : X) : (T x (K y (T x z))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e8196 y x z))) (e7511 x y (z*x)))
theorem e8198 [Identities X] (x y z : X) : ((K x (T y z))*y) = (y*(K x (T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*j)) (e8197 y x z))) (e23 (K x (T y z)) y))
theorem e8199 [Identities X] (x y z u : X) : (R x y (T (K z x) u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e1894 x z u))) (e3880 x y (b x (s x (T (L (b z (1:X)) z x) u)))))
theorem e8200 [Identities X] (x y z u : X) : (b x (y*(T (K z x) u))) = ((b x y)*(T (K z x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(T (K z x) u)))) (e8199 x (b x y) z u))) (e3411 x y (T (K z x) u)))
theorem e8201 [Identities X] (x y z u : X) : (b x (y*(K z (T x u)))) = ((b x y)*(T (K z x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*j))) (Eq.symm (e2558 z x u)))) (e8200 x y z u))
theorem e8202 [Identities X] (x y z u w : X) : ((b x (R x y z))*(T (K u x) w)) = ((R x y z)*(b x (K u (T x w)))) :=
  (Eq.trans (Eq.symm (e8201 x (R x y z) u w)) (e1355 x y z (K u (T x w))))
theorem e8203 [Identities X] (x y z u : X) : (b x (R (x*(y*(b x (1:X)))) z u)) = ((b x (1:X))*(R (T y (b x (1:X))) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(R j z u))) (Eq.symm (e13 y (b x (1:X)))))) (e1590 x (y*(b x (1:X))) z u)))
theorem e8204 [Identities X] (x y z u : X) : (b x (R (x*(y*(b x (1:X)))) z u)) = ((R y z u)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8203 x y z u))) (e56 (b x (1:X)) y z u))
theorem e8205 [Identities X] (x y z u : X) : (b (T x y) (R ((T x y)*(b (T x y) x)) z u)) = ((R x z u)*(b (T x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (R ((T x y)*j) z u))) (e375 x y))) (e8204 (T x y) x z u))
theorem e8206 [Identities X] (x y z u : X) : ((R x y z)*(b (T x u) (1:X))) = (b (T x u) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x u) (R j y z))) (e3 (T x u) x))) (e8205 x u y z)))
theorem e8207 [Identities X] (x y z u w : X) : ((R x y z)*(b x (K u (T x w)))) = (b (T x (T u w)) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y z)*j)) (e6193 x u w))) (e8206 x y z (T u w)))
theorem e8208 [Identities X] (x y z u w : X) : ((b x (R x y z))*(T (K u x) w)) = (b (T x (T u w)) (R x y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8202 x y z u w))) (e8207 x y z u w))
theorem e8209 [Identities X] (x y : X) : ((K (x*y) y)*(K y x)) = (b y (R y x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (Eq.symm (e5463 x y)))) (e5329 y x))
theorem e8210 [Identities X] (x y z : X) : ((b x (R x y x))*(T (K y x) z)) = ((K (y*x) x)*(K y (K x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (K y x) z))) (e8209 y x))) (e6173 (K (y*x) x) x y z))
theorem e8211 [Identities X] (x y z : X) : ((K (x*y) y)*(K x (K y z))) = (b (T y (T x z)) (R y x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8208 y x y x z)) (e8210 y x z)))
theorem e8212 [Identities X] (x y z : X) : ((K (x*y) y)*(K x (K y z))) = (K (x*y) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (x*y) y)*j)) (e3331 x y z))) (e3968 (x*y) y z))
theorem e8213 [Identities X] (x y z : X) : (b (T x (T y z)) (R x y x)) = (K (y*x) (T x z)) :=
  (Eq.trans (Eq.symm (e8211 y x z)) (e8212 y x z))
theorem e8214 [Identities X] (x y z u : X) : ((K x (T y z))*(b y u)) = (b (T y (T x z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y u))) (e2562 x z y))) (e2842 (T x z) y u))
theorem e8215 [Identities X] (x y z u : X) : (b (T x (T y z)) (R x u x)) = ((K y (T x z))*(a x u x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y (T x z))*j)) (e5334 x u))) (e8214 y x z (R x u x))))
theorem e8216 [Identities X] (x y z : X) : ((K x (T y z))*(a y x y)) = (K (x*y) (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8213 y x z)) (e8215 y x z x)))
theorem e8217 [Identities X] (x y z : X) : (b (x*(a y z y)) (x*y)) = (L y z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e5364 x y z))) (e97 (x*y) (L y z y)))
theorem e8218 [Identities X] (x y z : X) : (b (K (x*y) (T y z)) ((K x (T y z))*y)) = (L y x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K x (T y z))*y))) (e8216 x y z))) (e8217 (K x (T y z)) y x))
theorem e8219 [Identities X] (x y z : X) : (b (K (x*y) (T y z)) (y*(K x (T y z)))) = (L y x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K (x*y) (T y z)) j)) (e8198 x y z))) (e8218 x y z))
theorem e8220 [Identities X] (x y z u : X) : (b (K x (T y z)) u) = ((K y (T x z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e2562 x z y))) (e2524 (T x z) y u))
theorem e8221 [Identities X] (x y z : X) : ((K x (T (y*x) z))*(x*(K y (T x z)))) = (L x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8219 y x z)) (e8220 (y*x) x z (x*(K y (T x z))))))
theorem e8222 [Identities X] (x y z : X) : ((T x (T (y*x) z))*(K y (T x z))) = (L x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8221 x y z)) (e2577 x (T (y*x) z) (K y (T x z)))))
theorem e8223 [Identities X] (x y z : X) : ((T x (T (x*y) z))*(K y (T x z))) = (L x y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (T x z)))) (e8195 x y z))) (e8222 x y z))
theorem e8224 [Identities X] (x y z u : X) : ((T x y)*(K z (T x u))) = ((K z (T x u))*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z (T x u))*(T j y))) (e8197 x z u))) (e99 (K z (T x u)) x y)))
theorem e8225 [Identities X] (x y z : X) : ((K x (T y z))*(T y (T (y*x) z))) = (L y x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e8223 y x z)) (e8224 y (T (y*x) z) x z)))
theorem e8226 [Identities X] (x y z : X) : ((K (x*y) z)*(T z (T (z*(y*x)) y))) = (L z (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T z (T (z*(y*x)) y)))) (e4746 y x z))) (e8225 (y*x) z y))
theorem e8227 [Identities X] (x y z : X) : ((K (b (s x y) (1:X)) z)*(T z (T (z*((s y x)*(b (s y x) (b (s x y) (1:X))))) (s y x)))) = (L z ((s y x)*(b (s y x) (b (s x y) (1:X)))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j z)*(T z (T (z*((s y x)*(b (s y x) (b (s x y) (1:X))))) (s y x))))) (e8193 y x))) (e8226 (b (s y x) (b (s x y) (1:X))) (s y x) z))
theorem e8228 [Identities X] (x y z : X) : ((K (s x y) z)*(T z (T (z*((s x y)*(b (s x y) (b (s y x) (1:X))))) (s x y)))) = (L z ((s x y)*(b (s x y) (b (s y x) (1:X)))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T z (T (z*((s x y)*(b (s x y) (b (s y x) (1:X))))) (s x y))))) (e2940 y x z))) (e8227 y x z))
theorem e8229 [Identities X] (x y z : X) : ((K (s x y) z)*(T z (T (z*(b (s y x) (1:X))) (s x y)))) = (L z ((s x y)*(b (s x y) (b (s y x) (1:X)))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (s x y) z)*(T z (T (z*j) (s x y))))) (e3 (s x y) (b (s y x) (1:X))))) (e8228 x y z))
theorem e8230 [Identities X] (x y z : X) : ((K (s x y) z)*(T z (T (b (s y x) z) (s x y)))) = (L z ((s x y)*(b (s x y) (b (s y x) (1:X)))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (s x y) z)*j)) (e8177 z (s y x) (s x y)))) (e8229 x y z))
theorem e8231 [Identities X] (x y z : X) : ((K (s x y) z)*(T z (T (z*(s x y)) (s x y)))) = (L z ((s x y)*(b (s x y) (b (s y x) (1:X)))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (s x y) z)*j)) (e8175 z y x (s x y)))) (e8230 x y z))
theorem e8232 [Identities X] (x y z : X) : (L x ((s y z)*(b (s y z) (b (s z y) (1:X)))) x) = ((K (s y z) x)*(T x (x*(s y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (s y z) x)*j)) (e8109 x (s y z)))) (e8231 y z x)))
theorem e8233 [Identities X] (x y z : X) : (L x ((s y z)*(b (s y z) (b (s z y) (1:X)))) x) = (L x (s y z) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8232 x y z))) (e5360 (s y z) x))
theorem e8234 [Identities X] (x y z : X) : (K x (b (y*(b x (1:X))) z)) = (K x (b y (z*x))) :=
  (Eq.trans (e2928 x y (1:X) z) (congrArg (fun j : X => (K x (b j (z*x)))) (e11 y)))
theorem e8235 [Identities X] (x y z : X) : (K x (b (y*(b x (1:X))) z)) = (K x (x*(b y z))) :=
  (Eq.trans (e8234 x y z) (e3382 x y z))
theorem e8236 [Identities X] (x y z : X) : (T x (b (y*(b x (1:X))) z)) = (x*(K x (x*(b y z)))) :=
  (Eq.trans (e2349 x (b (y*(b x (1:X))) z)) (congrArg (fun j : X => (x*j)) (e8235 x y z)))
theorem e8237 [Identities X] (x y z : X) : (T x (b (y*(b x (1:X))) z)) = (T x (x*(b y z))) :=
  (Eq.symm (Eq.trans (e2349 x (x*(b y z))) (Eq.symm (e8236 x y z))))
theorem e8238 [Identities X] (x y z : X) : (b x (L (x*(b y z)) (b x (1:X)) y)) = ((b x (1:X))*(b (y*(b x (1:X))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e212 (b x (1:X)) y z))) (e290 x (b y z) (b x (1:X)) y)))
theorem e8239 [Identities X] (x y z : X) : (K (b (b x y) z) x) = (K (b y (x*z)) x) :=
  (Eq.trans (Eq.symm (e2481 (b (b x y) z) x z)) (e3136 x y z x))
theorem e8240 [Identities X] (x y z : X) : (K (b (b x y) (b x z)) x) = (K (b y z) x) :=
  (Eq.trans (e8239 x y (b x z)) (congrArg (fun j : X => (K (b y j) x)) (e3 x z)))
theorem e8241 [Identities X] (x y : X) : ((s (1:X) x)*(K (b y (b x (1:X))) y)) = ((b y (s (1:X) x))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e7250 y x y))) (e7 (s (1:X) x) y))
theorem e8242 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*y) = ((b x (1:X))*z) → ((s (1:X) x)*z) = y :=
  fun h1 => (Eq.symm (e1581 x y ((s (1:X) x)*z) (Eq.trans h1 (Eq.symm (e1818 x z)))))
theorem e8243 [Identities X] (x y : X) : (L (x*(s y x)) (b y (1:X)) y) = (x*(s (s (1:X) (s (1:X) y)) x)) :=
  (Eq.trans (e4154 x y (b y (1:X)) y) (congrArg (fun j : X => (x*(s j x))) (e678 y)))
theorem e8244 [Identities X] (x y z : X) : (T (x*(s (s (1:X) (s (1:X) y)) x)) (K z y)) = (x*(s (s (1:X) (s (1:X) y)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(s (s (1:X) (s (1:X) y)) x)) j)) (e5177 z y))) (e8097 x (s (1:X) (s (1:X) y)) z))
theorem e8245 [Identities X] (x y z : X) : (T (x*(s (s (1:X) (s (1:X) y)) x)) (K z y)) = (L (x*(s y x)) (b y (1:X)) y) :=
  (Eq.trans (e8244 x y z) (Eq.symm (e8243 x y)))
theorem e8246 (x y z : X) : (L x (b y (1:X)) y) = (y*z) → ((b y (1:X))*x) = z :=
  fun h1 => (e24 y ((b y (1:X))*x) z (Eq.trans (e246 y x) h1))
theorem e8247 [Identities X] (x y z u : X) : (T (x*(s (s (1:X) (s (1:X) y)) x)) (K z y)) = (y*u) → ((b y (1:X))*(x*(s y x))) = u :=
  fun h1 => (e8246 (x*(s y x)) y u (Eq.trans (Eq.symm (e8245 x y z)) h1))
theorem e8248 [Identities X] (x y z : X) : (b (x*(K y (b y (1:X)))) z) = ((K (b y (1:X)) y)*(b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e944 y x))) (e3524 y x z))
theorem e8249 [Identities X] (x y z : X) : (b x ((K (b y (1:X)) y)*z)) = ((K (b y (1:X)) y)*(b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8248 x y z)) (e1998 x y z)))
theorem e8250 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(b y (s z (b x (1:X))))) = (b y (s z (s (1:X) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e5212 x z))) (e8249 y x (s z (b x (1:X))))))
theorem e8251 [Identities X] (x y z u : X) : (K x (b y (s z (s (1:X) u)))) = (K x (b y (s z (b u (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8250 u y z))) (e3219 x u (b y (s z (b u (1:X))))))
theorem e8252 [Identities X] (x y : X) : (x*((K (b x (1:X)) x)*(K y (b y (s (1:X) (s (1:X) x)))))) = (y*(s (s (1:X) (s (1:X) x)) y)) :=
  (Eq.trans (e1964 x (K y (b y (s (1:X) (s (1:X) x))))) (e3195 (s (1:X) (s (1:X) x)) y))
theorem e8253 [Identities X] (x y : X) : (x*((K (b x (1:X)) x)*(K y (b y (s (1:X) (b x (1:X))))))) = (y*(s (s (1:X) (s (1:X) x)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K (b x (1:X)) x)*j))) (e8251 y y (1:X) x))) (e8252 x y))
theorem e8254 [Identities X] (x y : X) : (x*((K (b x (1:X)) x)*(K y (b y x)))) = (y*(s (s (1:X) (s (1:X) x)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((K (b x (1:X)) x)*(K y (b y j))))) (e165 (1:X) x))) (e8253 x y))
theorem e8255 [Identities X] (x y z : X) : (T (x*(s (s (1:X) (s (1:X) y)) x)) (K z y)) = (y*((K (b y (1:X)) y)*(K x (b x y)))) :=
  (Eq.trans (e8244 x y z) (Eq.symm (e8254 y x)))
theorem e8256 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(K y (b y x))) = ((b x (1:X))*(y*(s x y))) :=
  (Eq.symm (e8247 y x (1:X) ((K (b x (1:X)) x)*(K y (b y x))) (e8255 y x (1:X))))
theorem e8257 [Identities X] (x y : X) : ((s (1:X) x)*(y*(s x y))) = (K y (b y x)) :=
  (e8242 x (K y (b y x)) (y*(s x y)) (e8256 x y))
theorem e8258 [Identities X] (x y : X) : (x*(y*(s (b x (1:X)) y))) = (K y (b y (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(s (b x (1:X)) y)))) (e165 (1:X) x))) (e8257 (b x (1:X)) y))
theorem e8259 [Identities X] (x y : X) : (K x (b y (b x (1:X)))) = (K x (b x (b y (1:X)))) :=
  (Eq.trans (Eq.symm (e4152 y x)) (e8258 y x))
theorem e8260 [Identities X] (x y z u : X) : (K x (b y ((K z (b z (1:X)))*u))) = (K x (b y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1869 z y u))) (e3525 x z y ((K z (b z (1:X)))*u))))
theorem e8261 [Identities X] (x y z : X) : (K x (b y (s (1:X) z))) = (K x (b y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e801 z))) (e8260 x y z (b z (1:X))))
theorem e8262 [Identities X] (x y : X) : ((b x (s (1:X) y))*(K x (b x (b y (1:X))))) = (s (s (1:X) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s (1:X) y))*j)) (e8261 x x y))) (e2717 x (s (1:X) y)))
theorem e8263 [Identities X] (x y : X) : ((b x (s (1:X) y))*(K x (b y (b x (1:X))))) = (s (s (1:X) y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s (1:X) y))*j)) (Eq.symm (e8259 x y)))) (e8262 x y))
theorem e8264 [Identities X] (x y : X) : (s (s (1:X) x) (T y (b x (b y (1:X))))) = (b y (s (1:X) x)) :=
  (Eq.symm (e16 (s (s (1:X) x) (T y (b x (b y (1:X))))) (K y (b x (b y (1:X)))) (s (s (1:X) x) y) (b y (s (1:X) x)) (e4521 (s (1:X) x) y (b x (b y (1:X)))) (e8263 y x)))
theorem e8265 [Identities X] (x y : X) : ((s (1:X) x)*(K (b x (b y (1:X))) y)) = ((b y (s (1:X) x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e8264 x y))) (e2709 (s (1:X) x) y (b x (b y (1:X))))))
theorem e8266 [Identities X] (x y : X) : (K (b x (b y (1:X))) y) = (K (b y (b x (1:X))) y) :=
  (e2 (s (1:X) x) (K (b y (b x (1:X))) y) ((b y (s (1:X) x))*y) (K (b x (b y (1:X))) y) (e8241 x y) (e8265 x y))
theorem e8267 [Identities X] (x y : X) : (K (b x (b (b x y) (1:X))) x) = (K (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8240 x y (1:X))) (e8266 (b x y) x)))
theorem e8268 [Identities X] (x y : X) : (T x (b x (b (b x y) (1:X)))) = (s (1:X) (b x (K (b y (1:X)) x))) :=
  (Eq.trans (e2950 x (b x (b (b x y) (1:X)))) (congrArg (fun j : X => (s (1:X) (b x j))) (e8267 x y)))
theorem e8269 [Identities X] (x y : X) : (T x (b x (b (b x y) (1:X)))) = (T x (b y (1:X))) :=
  (Eq.symm (Eq.trans (e2950 x (b y (1:X))) (Eq.symm (e8268 x y))))
theorem e8270 [Identities X] (x y z : X) : (T x (b (L (x*(b y z)) (b x (1:X)) y) (1:X))) = (T x (b x (b ((b x (1:X))*(b (y*(b x (1:X))) z)) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b x (b j (1:X))))) (e8238 x y z))) (e8269 x (L (x*(b y z)) (b x (1:X)) y))))
theorem e8271 [Identities X] (x y z : X) : (T x (b (x*y) z)) = (T x (b y (b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j (b x z)))) (e9 x y))) (e3491 x (x*y) z)))
theorem e8272 [Identities X] (x y : X) : (T x (b (x*y) (1:X))) = (T x (b x (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b x (b j (1:X))))) (e9 x y))) (e8269 x (x*y))))
theorem e8273 [Identities X] (x y : X) : (T x (b y (b x (1:X)))) = (T x (b x (b y (1:X)))) :=
  (Eq.trans (Eq.symm (e8271 x y (1:X))) (e8272 x y))
theorem e8274 [Identities X] (x y : X) : (T x (b x (b ((b x (1:X))*y) (1:X)))) = (T x (b y (1:X))) :=
  (Eq.trans (Eq.symm (e8273 x ((b x (1:X))*y))) (e2627 x (b x (1:X)) y))
theorem e8275 [Identities X] (x y z : X) : (T x (b (L (x*(b y z)) (b x (1:X)) y) (1:X))) = (T x (b (b (y*(b x (1:X))) z) (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8270 x y z))) (e8274 x (b (y*(b x (1:X))) z)))
theorem e8276 [Identities X] (x y z : X) : (T x (b (L (x*(b y z)) (b x (1:X)) y) (1:X))) = (T x (b z (y*(b x (1:X))))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8275 x y z))) (e2628 x (y*(b x (1:X))) z))
theorem e8277 [Identities X] (x y z : X) : (R x (K (b y (1:X)) z) y) = x :=
  (e5382 x (K (b y (1:X)) z) y x (e7038 x (b y (1:X)) z))
theorem e8278 [Identities X] (x y z : X) : (s ((x*y)*(K (b y (1:X)) z)) ((K (b y (1:X)) z)*y)) = (R x (K (b y (1:X)) z) y) :=
  (Eq.symm (Eq.trans (e48 x (K (b y (1:X)) z) y) (congrArg (fun j : X => (s j ((K (b y (1:X)) z)*y))) (e2866 x y z))))
theorem e8279 [Identities X] (x y z : X) : (s ((x*y)*(K (b y (1:X)) z)) (y*(K (b y (1:X)) z))) = (R x (K (b y (1:X)) z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*(K (b y (1:X)) z)) j)) (e1341 y z))) (e8278 x y z))
theorem e8280 [Identities X] (x y z : X) : (R x (K (b y (1:X)) z) y) = (R x y (K (b y (1:X)) z)) :=
  (Eq.symm (Eq.trans (e48 x y (K (b y (1:X)) z)) (e8279 x y z)))
theorem e8281 [Identities X] (x y z : X) : (R x y (K (b y (1:X)) z)) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e8277 x y z)) (e8280 x y z)))
theorem e8282 [Identities X] (x y z : X) : ((x*y)*(K (b y (1:X)) z)) = (x*(y*(K (b y (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(K (b y (1:X)) z)))) (e8281 x y z))) (e72 x y (K (b y (1:X)) z))))
theorem e8283 [Identities X] (x y z : X) : (L (K (b x (1:X)) y) x z) = (K (b x (1:X)) y) :=
  (e230 z x (K (b x (1:X)) y) (K (b x (1:X)) y) (e8282 z x y))
theorem e8284 [Identities X] (x y z : X) : (a x y (K (b y (1:X)) z)) = (1:X) :=
  (e2736 (K (b y (1:X)) z) y x (e8283 y z x))
theorem e8285 [Identities X] (x y z : X) : (a x (b y (1:X)) (K y z)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y (1:X)) j)) (e1141 y z))) (e8284 x (b y (1:X)) z))
theorem e8286 [Identities X] (x y z : X) : (L (K x y) (b x (1:X)) z) = (K x y) :=
  (e265 z (b x (1:X)) (K x y) (e8285 z x y))
theorem e8287 [Identities X] (x y z : X) : (K x (b (L y (b x (1:X)) z) (1:X))) = (K x (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8286 x (b y (1:X)) z)) (e2436 x y (b x (1:X)) z)))
theorem e8288 [Identities X] (x y z : X) : (T x (b (L y (b x (1:X)) z) (1:X))) = (x*(K x (b y (1:X)))) :=
  (Eq.trans (e2349 x (b (L y (b x (1:X)) z) (1:X))) (congrArg (fun j : X => (x*j)) (e8287 x y z)))
theorem e8289 [Identities X] (x y z : X) : (T x (b (L y (b x (1:X)) z) (1:X))) = (T x (b y (1:X))) :=
  (Eq.symm (Eq.trans (e2349 x (b y (1:X))) (Eq.symm (e8288 x y z))))
theorem e8290 [Identities X] (x y z : X) : (s (1:X) (b x (K (b y (b x z)) x))) = (T x (b (b z y) (b x (1:X)))) :=
  (Eq.symm (Eq.trans (e2950 x (b (b z y) (b x (1:X)))) (congrArg (fun j : X => (s (1:X) (b x j))) (e4181 z y x))))
theorem e8291 [Identities X] (x y z : X) : (T x (b (b y z) (b x (1:X)))) = (T x (b z (b x y))) :=
  (Eq.symm (Eq.trans (e2950 x (b z (b x y))) (e8290 x z y)))
theorem e8292 [Identities X] (x y z : X) : (T x (b (x*(b y z)) (1:X))) = (T x (b z (b x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8271 x (b y z) (1:X)))) (e8291 x y z))
theorem e8293 [Identities X] (x y z u : X) : (T x (b (L (x*(b y z)) (b x (1:X)) u) (1:X))) = (T x (b z (b x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8289 x (x*(b y z)) u))) (e8292 x y z))
theorem e8294 [Identities X] (x y z : X) : (T x (b y (z*(b x (1:X))))) = (T x (b y (b x z))) :=
  (Eq.trans (Eq.symm (e8276 x z y)) (e8293 x z y z))
theorem e8295 [Identities X] (x y z u : X) : (K x (K (T y z) (b u (y*z)))) = (K (T y z) (K x (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K (T y z) (b u j)))) (e23 z y))) (e7456 x (T y z) u z))
theorem e8296 [Identities X] (x y z u : X) : (K x (K y (T (b z (y*u)) u))) = (K (T y u) (K x (b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2562 y u (b z (y*u))))) (e8295 x y u z))
theorem e8297 [Identities X] (x y z u : X) : (K (T x y) (K z (b u y))) = (K z (K x (s (x*y) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K z j)) (e8167 x u y))) (e8296 z x u y)))
theorem e8298 [Identities X] (x y z u : X) : (K (T x y) (K z (b u y))) = (K x (K z (s (x*y) u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8297 x y z u))) (e2620 z x (s (x*y) u)))
theorem e8299 [Identities X] (x y z u : X) : (K x (K (T y z) (b u z))) = (K y (K x (s (y*z) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8298 y z x u)) (e2620 (T y z) x (b u z))))
theorem e8300 [Identities X] (x y z u : X) : (K x (K y (s (x*z) u))) = (K y (K x (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y j)) (e7796 x z u))) (e8299 y x z u)))
theorem e8301 [Identities X] (x y z u : X) : (K x (K y (s (x*z) u))) = (K x (K y (s z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8300 x y z u))) (e2620 y x (s z u)))
theorem e8302 [Identities X] (x y z : X) : (s ((b x y)*(b y (x*z))) (b x y)) = (L (s z (b x y)) (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x y)*j) (b x y))) (e215 x y z))) (e332 (b x y) z (b x y) x))
theorem e8303 [Identities X] (x y z : X) : (K x (s (y*z) y)) = (K x (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j y))) (e53 y z))) (e3181 x (s (y*z) y) y)))
theorem e8304 [Identities X] (x y z u : X) : (K x (L (s y (b z u)) (b z u) z)) = (K x (T (b u (z*y)) (b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8302 z u y))) (e8303 x (b z u) (b u (z*y))))
theorem e8305 [Identities X] (x y z u : X) : (K x (K y (L z u x))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2490 y z u x))) (e3543 x (K y z) (u*z)))
theorem e8306 [Identities X] (x y z u : X) : (K x (K y (T (b z (x*u)) (b x z)))) = (K x (K y (s u (b x z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8304 y u x z))) (e8305 x y (s u (b x z)) (b x z)))
theorem e8307 [Identities X] (x y z u : X) : (x*(K y (K z (T u x)))) = ((K y (K z u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K y j))) (Eq.symm (e2558 z u x)))) (e2557 x y (K z u)))
theorem e8308 [Identities X] (x y z : X) : ((x*y)*(K x (T z y))) = ((K x z)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e3370 x z y))) (e2557 (x*y) x z))
theorem e8309 [Identities X] (x y z u : X) : ((x*y)*(K x (K z (T u y)))) = ((K x (K z u))*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(K x j))) (Eq.symm (e2558 z u y)))) (e8308 x y (K z u)))
theorem e8310 [Identities X] (x y z u : X) : (K x (K y (T z (x*u)))) = (K x (K y (T z u))) :=
  (Eq.symm (e2 (x*u) (K x (K y (T z (x*u)))) ((K x (K y z))*(x*u)) (K x (K y (T z u))) (e8307 (x*u) x y z) (e8309 x u y z)))
theorem e8311 [Identities X] (x y z u : X) : (K x (K y (T z (b x u)))) = (K x (K y (T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (T z j)))) (e3 x u))) (e8310 x y z (b x u))))
theorem e8312 [Identities X] (x y z u : X) : (K x (K y (T (b z (x*u)) z))) = (K x (K y (s u (b x z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8306 x y z u)) (e8311 x y (b z (x*u)) z)))
theorem e8313 [Identities X] (x y z u : X) : (K x (K y (s (x*z) u))) = (K x (K y (s z (b x u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3182 y u (x*z)))) (e8312 x y u z))
theorem e8314 [Identities X] (x y z u : X) : (K x (K y (s z (b x u)))) = (K x (K y (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8301 x y z u)) (e8313 x y z u)))
theorem e8315 [Identities X] (x y z u : X) : (K x (K y (s z (x*u)))) = (K x (K y (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s z j)))) (e9 x u))) (e8314 x y z (x*u))))
theorem e8316 [Identities X] (x y z : X) : (T (K (b x y) z) x) = (K (s y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e2937 y x z))) (e2594 (s y x) z x))
theorem e8317 [Identities X] (x y z : X) : (K (b (x*y) z) (T x y)) = (K (s z (x*y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8316 (x*y) z x)) (e3191 (b (x*y) z) x y)))
theorem e8318 [Identities X] (x y z u : X) : ((K x y)*(K y (K z (T x u)))) = (K x (T y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e7956 y z x u)))) (e3968 x y (T z u)))
theorem e8319 [Identities X] (x y z u : X) : (K x (T y (T (b (x*z) u) z))) = ((K x y)*(K y (K (s u (x*z)) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(K y j))) (e8317 x z u))) (e8318 x y (b (x*z) u) z)))
theorem e8320 [Identities X] (x y z u : X) : (K x (T y (T (b (x*z) u) z))) = ((K x y)*(K x (K y (s u (x*z))))) :=
  (Eq.trans (e8319 x y z u) (congrArg (fun j : X => ((K x y)*j)) (e2590 y (s u (x*z)) x)))
theorem e8321 [Identities X] (x y z u : X) : (K x (T y (T (b (x*z) u) z))) = ((K x y)*(K x (K y (s u z)))) :=
  (Eq.trans (e8320 x y z u) (congrArg (fun j : X => ((K x y)*j)) (e8315 x y u z)))
theorem e8322 [Identities X] (x y z u : X) : (K x (T y (T (b (x*z) u) z))) = (K x (T y (s u z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8321 x y z u))) (e3968 x y (s u z)))
theorem e8323 [Identities X] (x y z u : X) : (K x (T y (T (b (x*z) u) z))) = (K x (T y (s u (x*z)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8320 x y z u))) (e3968 x y (s u (x*z))))
theorem e8324 [Identities X] (x y z u : X) : (K x (T y (s z (x*u)))) = (K x (T y (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8322 x y u z)) (e8323 x y u z)))
theorem e8325 [Identities X] (x y z u : X) : (K x (T y (s z (b x u)))) = (K x (T y (s z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (s z j)))) (e3 x u))) (e8324 x y z (b x u))))
theorem e8326 [Identities X] (x y z u : X) : (T x (T y (s z (b x u)))) = (x*(K x (T y (s z u)))) :=
  (Eq.trans (e2349 x (T y (s z (b x u)))) (congrArg (fun j : X => (x*j)) (e8325 x y z u)))
theorem e8327 [Identities X] (x y z u : X) : (T x (T y (s z (b x u)))) = (T x (T y (s z u))) :=
  (Eq.symm (Eq.trans (e2349 x (T y (s z u))) (Eq.symm (e8326 x y z u))))
theorem e8328 [Identities X] (x y z : X) : (T x (R y z (b x (1:X)))) = (x*(K x y)) :=
  (Eq.trans (e2349 x (R y z (b x (1:X)))) (congrArg (fun j : X => (x*j)) (e4986 x y z)))
theorem e8329 [Identities X] (x y z : X) : (T x (R y z (b x (1:X)))) = (T x y) :=
  (Eq.symm (Eq.trans (e2349 x y) (Eq.symm (e8328 x y z))))
theorem e8330 [Identities X] (x y z : X) : (T x (T (s (y*(b x (1:X))) z) (s z (b x (1:X))))) = (T x (b (s z (b x (1:X))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3471 z (b x (1:X)) y))) (e8329 x (b (s z (b x (1:X))) y) (s z (b x (1:X)))))
theorem e8331 [Identities X] (x y z : X) : (T x (T (s (y*(b x (1:X))) z) (s z (1:X)))) = (T x (b (s z (b x (1:X))) y)) :=
  (Eq.trans (Eq.symm (e8327 x (s (y*(b x (1:X))) z) z (1:X))) (e8330 x y z))
theorem e8332 [Identities X] (x y z : X) : (T x (T (s (y*(b x (1:X))) z) z)) = (T x (b (s z (b x (1:X))) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T (s (y*(b x (1:X))) z) j))) (e50 z))) (e8331 x y z))
theorem e8333 [Identities X] (x y z : X) : (T x (b (s y (b x (1:X))) z)) = (T x (b y (z*(b x (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e43 (z*(b x (1:X))) y))) (e8332 x z y)))
theorem e8334 [Identities X] (x y z : X) : (T x (b (s y (b x (1:X))) z)) = (T x (b y (b x z))) :=
  (Eq.trans (e8333 x y z) (e8294 x y z))
theorem e8335 [Identities X] (x y z : X) : (T x (b (s y (b x (1:X))) z)) = (T x (b (b (b x (1:X)) y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3488 (b x (1:X)) y z))) (e7061 x (b (b x (1:X)) y) (b (s y (b x (1:X))) z))))
theorem e8336 [Identities X] (x y z : X) : (T x (b (b (b x (1:X)) y) z)) = (T x (b y (b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8334 x y z)) (e8335 x y z)))
theorem e8337 [Identities X] (x y z : X) : (T x (b (y*(b x (1:X))) (b x z))) = (T x (b (T y (b x (1:X))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j z))) (Eq.symm (e13 y (b x (1:X)))))) (e8336 x (y*(b x (1:X))) z)))
theorem e8338 [Identities X] (x y z : X) : (T x (b (s y x) z)) = (T x (b y (x*z))) :=
  (Eq.trans (e3487 x y z) (e3537 x y z))
theorem e8339 [Identities X] (x y z : X) : (T x (b (R y (b x (1:X)) x) (x*z))) = (T x (b (y*(s (1:X) x)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j z))) (e1078 y x))) (e8338 x (R y (b x (1:X)) x) z)))
theorem e8340 [Identities X] (x y z u : X) : (T x (b ((K y (b y (1:X)))*z) u)) = (T x (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e3523 y z u)))) (e2026 x (b z u) y))
theorem e8341 [Identities X] (x y z u : X) : (T x (b (y*(s (1:X) z)) u)) = (T x (b (y*(b z (1:X))) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j u))) (e3522 z y))) (e8340 x z (y*(b z (1:X))) u))
theorem e8342 [Identities X] (x y z : X) : (T x (b (R y (b x (1:X)) x) (x*z))) = (T x (b (y*(b x (1:X))) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8339 x y z))) (e8341 x y x z))
theorem e8343 [Identities X] (x y z : X) : (T x (b (y*(b x (1:X))) (b x z))) = (T x (b (R y (b x (1:X)) x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b (R y (b x (1:X)) x) j))) (e3 x z))) (e8342 x y (b x z))))
theorem e8344 [Identities X] (x y z : X) : (T x (b (R y (b x (1:X)) x) z)) = (T x (b (T y (b x (1:X))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8337 x y z)) (e8343 x y z)))
theorem e8345 [Identities X] (x y z : X) : (T x (b (T y (b x (1:X))) z)) = (T x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2843 y z (b x (1:X))))) (e2869 x (b y z) (T y z)))
theorem e8346 [Identities X] (x y z : X) : (T x (b (R y (b x (1:X)) x) z)) = (T x (b y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8344 x y z))) (e8345 x y z))
theorem e8347 [Identities X] (x y z : X) : (T x (b (y*(b x (1:X))) z)) = (T x (b y (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8346 x y (x*z))) (e8342 x y z)))
theorem e8348 [Identities X] (x y z : X) : (T x (b y (x*z))) = (T x (x*(b y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8237 x y z)) (e8347 x y z)))
theorem e8349 [Identities X] (x y z : X) : (T x (b y (z*x))) = (T x (x*(b y z))) :=
  (Eq.trans (e3537 x y z) (e8348 x y z))
theorem e8350 [Identities X] (x y z : X) : (T x (b (y*z) (y*x))) = (x*(K x (b z x))) :=
  (Eq.trans (e2349 x (b (y*z) (y*x))) (congrArg (fun j : X => (x*j)) (e7194 x y z)))
theorem e8351 [Identities X] (x y z : X) : (T x (b (y*z) (y*x))) = (T x (b z x)) :=
  (Eq.symm (Eq.trans (e2349 x (b z x)) (Eq.symm (e8350 x y z))))
theorem e8352 [Identities X] (x y z : X) : (T x (b (b y z) x)) = (T x (b z (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j (y*x)))) (e3 y z))) (e8351 x y (b y z))))
theorem e8353 [Identities X] (x y : X) : ((T x (b y x))*(K (b y (1:X)) x)) = (L x (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y (1:X)) x))) (e4258 x y))) (e5380 x (b y (1:X))))
theorem e8354 [Identities X] (x y z : X) : ((T x (b (b y z) x))*(K (b z y) x)) = (L x (b (b y z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b (b y z) x))*j)) (e2504 y z x))) (e8353 x (b y z)))
theorem e8355 [Identities X] (x y z : X) : ((T x (b y (z*x)))*(K (b y z) x)) = (L x (b (b z y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y z) x))) (e8352 x z y))) (e8354 x z y))
theorem e8356 [Identities X] (x y z : X) : ((T x (x*(b y z)))*(K (b y z) x)) = (L x (b (b z y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y z) x))) (e8349 x y z))) (e8355 x y z))
theorem e8357 [Identities X] (x y z : X) : (L x (b (b y z) (1:X)) x) = (L x (b z y) x) :=
  (Eq.trans (Eq.symm (e8356 x z y)) (e5380 x (b z y)))
theorem e8358 [Identities X] (x y z : X) : (b (K x y) (T (T x y) z)) = (T x (T z y)) :=
  (e117 (K x y) (T x (T z y)) (T (T x y) z) (e4926 x y z))
theorem e8359 [Identities X] (x y z : X) : ((T (R x y x) z)*(y*x)) = ((y*x)*(T (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*(T j z))) (e136 x y))) (e99 (y*x) (R x y x) z)))
theorem e8360 [Identities X] (x y z : X) : ((x*y)*(T (T y x) z)) = (((T y z)*x)*y) :=
  (Eq.trans (Eq.symm (e8359 y x z)) (e359 y x y z))
theorem e8361 (x y z : X) : (L (b (K x y) z) (K x y) (y*x)) = (b (x*y) ((y*x)*z)) :=
  (Eq.trans (e209 (K x y) z (y*x)) (congrArg (fun j : X => (b j ((y*x)*z))) (e6 y x)))
theorem e8362 [Identities X] (x y z : X) : (L (b (K x y) (T (T x y) z)) (K x y) (y*x)) = (b (x*y) (((T x z)*y)*x)) :=
  (Eq.trans (e8361 x y (T (T x y) z)) (congrArg (fun j : X => (b (x*y) j)) (e8360 y x z)))
theorem e8363 [Identities X] (x y z : X) : (L (T x (T y z)) (K x z) (z*x)) = (b (x*z) (((T x y)*z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K x z) (z*x))) (e8358 x z y))) (e8362 x z y))
theorem e8364 [Identities X] (x y z : X) : (b (x*y) (((T x z)*y)*x)) = (T x (T z y)) :=
  (Eq.trans (Eq.symm (e8363 x z y)) (e6822 x (T z y) y (y*x)))
theorem e8365 [Identities X] (x y z u : X) : (b (x*y) (((T x (b z (u*x)))*y)*x)) = (T x (T (b (b u z) x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) ((j*y)*x))) (e8352 x u z))) (e8364 x y (b (b u z) x)))
theorem e8366 [Identities X] (x y z u : X) : (T x (T (b (b y z) x) u)) = (T x (T (b z (y*x)) u)) :=
  (Eq.trans (Eq.symm (e8365 x u z y)) (e8364 x u (b z (y*x))))
theorem e8367 [Identities X] (x y z : X) : (T ((K x (b x (1:X)))*y) z) = ((T y z)*(K x (b x (1:X)))) :=
  (Eq.symm (e1962 x (T ((K x (b x (1:X)))*y) z) (T y z) (e7949 x y z)))
theorem e8368 [Identities X] (x y z : X) : ((T (b (b (b x (1:X)) (1:X)) y) z)*(K x (b x (1:X)))) = (T (b x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e1955 x y))) (e8367 x (b (b (b x (1:X)) (1:X)) y) z)))
theorem e8369 [Identities X] (x y z u : X) : (T x (T (b (b (b y (1:X)) (1:X)) z) u)) = (T x (T (b y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e8368 y z u))) (e2025 x (T (b (b (b y (1:X)) (1:X)) z) u) y)))
theorem e8370 [Identities X] (x y z u : X) : (T x (T (b (s (1:X) y) z) u)) = (T x (T (b (b y (1:X)) z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T (b (b j (1:X)) z) u))) (e97 (1:X) y))) (e8369 x (s (1:X) y) z u)))
theorem e8371 [Identities X] (x y z : X) : (T x (b y (T x z))) = (T x (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y j))) (e2466 z x))) (e3469 x y z (T x z))))
theorem e8372 [Identities X] (x y z : X) : (s x (K y (T x z))) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (e5178 x (T y z)) (congrArg (fun j : X => (s x j)) (e2562 y z x))))
theorem e8373 [Identities X] (x y z : X) : (T x (b (T y z) (T x z))) = (s x (K (b y x) (T x z))) :=
  (Eq.trans (e5178 x (b (T y z) (T x z))) (congrArg (fun j : X => (s x j)) (e7186 y z x)))
theorem e8374 [Identities X] (x y z : X) : (T x (b (T y z) (T x z))) = (T x (T (b y x) z)) :=
  (Eq.trans (e8373 x y z) (e8372 x (b y x) z))
theorem e8375 [Identities X] (x y z : X) : (T x (b (T y z) x)) = (T x (T (b y x) z)) :=
  (Eq.trans (Eq.symm (e8371 x (T y z) z)) (e8374 x y z))
theorem e8376 [Identities X] (x y z : X) : (K (b (T (s (1:X) x) y) (1:X)) z) = (K (b (T (b x (1:X)) y) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e3607 x y))) (e1140 (T (b x (1:X)) y) z))
theorem e8377 [Identities X] (x y z : X) : ((T x (b (T (s (1:X) y) z) x))*(K (b (T (b y (1:X)) z) (1:X)) x)) = (L x (b (T (s (1:X) y) z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b (T (s (1:X) y) z) x))*j)) (e8376 y z x))) (e8353 x (T (s (1:X) y) z)))
theorem e8378 [Identities X] (x y z : X) : ((T x (T (b (s (1:X) y) x) z))*(K (b (T (b y (1:X)) z) (1:X)) x)) = (L x (b (T (s (1:X) y) z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (T (b y (1:X)) z) (1:X)) x))) (e8375 x (s (1:X) y) z))) (e8377 x y z))
theorem e8379 [Identities X] (x y z : X) : ((T x (T (b (b y (1:X)) x) z))*(K (b (T (b y (1:X)) z) (1:X)) x)) = (L x (b (T (s (1:X) y) z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (T (b y (1:X)) z) (1:X)) x))) (e8370 x y x z))) (e8378 x y z))
theorem e8380 [Identities X] (x y z : X) : ((T x (T (b (1:X) (y*x)) z))*(K (b (T (b y (1:X)) z) (1:X)) x)) = (L x (b (T (s (1:X) y) z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (T (b y (1:X)) z) (1:X)) x))) (e8366 x y (1:X) z))) (e8379 x y z))
theorem e8381 [Identities X] (x y z : X) : ((T x (T (y*x) z))*(K (b (T (b y (1:X)) z) (1:X)) x)) = (L x (b (T (s (1:X) y) z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (T j z))*(K (b (T (b y (1:X)) z) (1:X)) x))) (e10 (y*x)))) (e8380 x y z))
theorem e8382 [Identities X] (x y z : X) : ((T x (T (y*x) z))*(K (b (b y (1:X)) (1:X)) (T x z))) = (L x (b (T (s (1:X) y) z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (T (y*x) z))*j)) (e2945 (b y (1:X)) z x))) (e8381 x y z))
theorem e8383 [Identities X] (x y z : X) : ((T x (T (y*x) z))*(K y (T x z))) = (L x (b (T (s (1:X) y) z) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (T (y*x) z))*j)) (e1141 y (T x z)))) (e8382 x y z))
theorem e8384 [Identities X] (x y z : X) : (b ((K (b x (1:X)) x)*y) z) = (b y ((K x (b x (1:X)))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K x (b x (1:X)))*z))) (e1963 x y))) (e1869 x ((K (b x (1:X)) x)*y) z)))
theorem e8385 [Identities X] (x y z u : X) : (b (x*(y*(K (b z (1:X)) z))) u) = (b (x*y) ((K z (b z (1:X)))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e6935 z x y))) (e8384 z (x*y) u))
theorem e8386 [Identities X] (x y z u : X) : (b (x*(y*(K (b z (1:X)) z))) (x*((K (b z (1:X)) z)*(y*u)))) = (L u (y*(K (b z (1:X)) z)) x) :=
  (Eq.symm (Eq.trans (e30 u (y*(K (b z (1:X)) z)) x) (congrArg (fun j : X => (b (x*(y*(K (b z (1:X)) z))) (x*j))) (e1797 y z u))))
theorem e8387 [Identities X] (x y z u : X) : (b (x*y) ((K z (b z (1:X)))*(x*((K (b z (1:X)) z)*(y*u))))) = (L u (y*(K (b z (1:X)) z)) x) :=
  (Eq.trans (Eq.symm (e8385 x y z (x*((K (b z (1:X)) z)*(y*u))))) (e8386 x y z u))
theorem e8388 [Identities X] (x y z u : X) : (L x (y*(K (b z (1:X)) z)) u) = (b (u*y) (u*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*y) j)) (e3409 z u (y*x)))) (e8387 u y z x)))
theorem e8389 [Identities X] (x y z u : X) : (L x (y*(K (b z (1:X)) z)) u) = (L x y u) :=
  (Eq.symm (Eq.trans (e30 x y u) (Eq.symm (e8388 x y z u))))
theorem e8390 [Identities X] (x y z u w : X) : (L x (b (T (s (1:X) y) z) u) w) = (L x (b (T (b y (1:X)) z) u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j w)) (e1971 y z u))) (e8389 x (b (T (b y (1:X)) z) u) y w))
theorem e8391 [Identities X] (x y z : X) : ((T x (T (y*x) z))*(K y (T x z))) = (L x (b (T (b y (1:X)) z) (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8383 x y z))) (e8390 x y z (1:X) x))
theorem e8392 [Identities X] (x y z : X) : (L x (b (T (b y (1:X)) z) (1:X)) x) = (L x y x) :=
  (Eq.trans (Eq.symm (e8391 x y z)) (e8222 x y z))
theorem e8393 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(b (T x y) z)) = (b (b (b (T x y) (1:X)) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T x y) z))) (e1121 x y))) (e1954 (T x y) z))
theorem e8394 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(b (T x y) z)) = (b (T (b (b x (1:X)) (1:X)) y) z) :=
  (Eq.trans (e8393 x y z) (congrArg (fun j : X => (b j z)) (e563 x y)))
theorem e8395 [Identities X] (x y z : X) : ((b (T x y) z)*(K (b x (1:X)) x)) = (b (T (b (b x (1:X)) (1:X)) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e8394 x y z)) (e579 x (b (T x y) z))))
theorem e8396 [Identities X] (x y z u w : X) : (L x (b (T (b (b y (1:X)) (1:X)) z) u) w) = (L x (b (T y z) u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j w)) (e8395 y z u))) (e8389 x (b (T y z) u) y w))
theorem e8397 [Identities X] (x y z : X) : (L x (b (T y z) (1:X)) x) = (L x (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8392 x (b y (1:X)) z)) (e8396 x y z (1:X) x)))
theorem e8398 [Identities X] (x y z : X) : (L x (b (s y z) (1:X)) x) = (L x (b (b z y) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b j (1:X)) x)) (e43 y z))) (e8397 x (s y z) z)))
theorem e8399 [Identities X] (x y z : X) : (L x (b (s y z) (1:X)) x) = (L x (b y z) x) :=
  (Eq.trans (e8398 x y z) (e8357 x z y))
theorem e8400 [Identities X] (x y z u : X) : (L x (y*(b y (b (s z u) (1:X)))) x) = (L x (b z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (Eq.symm (e3 y (b (s z u) (1:X)))))) (e8399 x z u))
theorem e8401 [Identities X] (x y z : X) : (L x (s y z) x) = (L x (b z y) x) :=
  (Eq.trans (Eq.symm (e8233 x y z)) (e8400 x (s y z) z y))
theorem e8402 [Identities X] (x y z u : X) : (L x (R (b y (R y z u)) y (z*u)) x) = (L x (b (y*(z*u)) ((y*z)*u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (Eq.symm (e7368 y z u)))) (e8401 x ((y*z)*u) (y*(z*u))))
theorem e8403 [Identities X] (x y z u : X) : (L x (R (b y (R y z u)) y (z*u)) x) = (L x (a y z u) x) :=
  (Eq.trans (e8402 x y z u) (congrArg (fun j : X => (L x j x)) (Eq.symm (e267 y z u))))
theorem e8404 [Identities X] (x y z : X) : (R (x*(K y x)) y z) = (s ((y*x)*z) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e2350 y x))) (e49 (y*x) y z))
theorem e8405 [Identities X] (x y z u : X) : (L x (R (y*(K z y)) z u) x) = (L x (b (z*u) ((z*y)*u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (Eq.symm (e8404 y z u)))) (e8401 x ((z*y)*u) (z*u)))
theorem e8406 [Identities X] (x y z : X) : (L x y z) = (b (s (z*y) x) (s (z*(y*x)) x)) :=
  (Eq.symm (e117 (s (z*y) x) (L x y z) (s (z*(y*x)) x) (e5354 z y x)))
theorem e8407 [Identities X] (x y : X) : (b (x*(K y x)) (s (y*(x*y)) y)) = (L y x y) :=
  (Eq.symm (Eq.trans (e8406 y x y) (congrArg (fun j : X => (b j (s (y*(x*y)) y))) (e2350 y x))))
theorem e8408 [Identities X] (x y : X) : (b (b (x*(K y x)) (s (y*(x*y)) y)) (s (y*(x*y)) y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (y*(x*y)) y))) (Eq.symm (e8407 x y)))) (e5353 y x))
theorem e8409 [Identities X] (x y z : X) : (L x (b (b y z) z) x) = (L x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (e165 z y))) (e8401 x z (b y z))))
theorem e8410 [Identities X] (x y z : X) : (L x (y*(K z y)) x) = (L x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (e8408 y z))) (e8409 x (y*(K z y)) (s (z*(y*z)) z))))
theorem e8411 [Identities X] (x y z u w : X) : (L x (R (y*(K z y)) u w) x) = (L x (R y u w) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (e4988 y u w z))) (e8410 x (R y u w) z))
theorem e8412 [Identities X] (x y z u : X) : (L x (b (y*z) ((y*u)*z)) x) = (L x (R u y z) x) :=
  (Eq.trans (Eq.symm (e8405 x u y z)) (e8411 x u y y z))
theorem e8413 [Identities X] (x y z u : X) : (K ((L x y z)*u) x) = (K (u*(L x y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e6 u (L x y z)))) (e2967 (u*(L x y z)) x y z u))
theorem e8414 [Identities X] (x y z u : X) : ((K (x*(L y z u)) y)*(K y x)) = (a y x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e6094 y x z u)) (e2653 y x (x*(L y z u)))))
theorem e8415 [Identities X] (x y z u : X) : ((K ((L x y z)*u) x)*(K x u)) = (a x u (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x u))) (Eq.symm (e8413 x y z u)))) (e8414 u x y z))
theorem e8416 [Identities X] (x y z : X) : (T x (b (L x y z) (1:X))) = ((K x (b x (1:X)))*x) :=
  (Eq.trans (e2563 x (b (L x y z) (1:X))) (congrArg (fun j : X => (j*x)) (e5818 x y z)))
theorem e8417 [Identities X] (x y z u : X) : (K x (T y (b (L y z u) (1:X)))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e8416 y z u)))) (e4756 x y y))
theorem e8418 [Identities X] (x y z u : X) : (K ((L x y z)*u) (T x u)) = (K ((L x y z)*u) x) :=
  (Eq.trans (Eq.symm (e3578 (L x y z) u x)) (e8417 ((L x y z)*u) x y z))
theorem e8419 [Identities X] (x y z u : X) : (K (T ((L x y z)*u) u) x) = (K ((L x y z)*u) x) :=
  (Eq.trans (e2562 ((L x y z)*u) u x) (e8418 x y z u))
theorem e8420 [Identities X] (x y z : X) : (K x (y*(K z y))) = (K (T x z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x z) j)) (e2592 y z))) (e2600 x z (y*(K z y)))))
theorem e8421 [Identities X] (x y z : X) : (s (T x y) ((K z x)*(K x y))) = (T x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (e5186 x z y))) (e165 (T x y) (T x z)))
theorem e8422 [Identities X] (x y z : X) : (s x ((K y (x*(K z x)))*(K (x*(K z x)) z))) = (T (x*(K z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((K y (x*(K z x)))*(K (x*(K z x)) z)))) (e2592 x z))) (e8421 (x*(K z x)) z y))
theorem e8423 [Identities X] (x y z : X) : (s x ((K (T y z) x)*(K (x*(K z x)) z))) = (T (x*(K z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*(K (x*(K z x)) z)))) (e8420 y x z))) (e8422 x y z))
theorem e8424 [Identities X] (x y z : X) : (s x ((K (T y z) x)*(K x z))) = (T (x*(K z x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x ((K (T y z) x)*j))) (e5192 x z))) (e8423 x y z))
theorem e8425 [Identities X] (x y z : X) : (b (T (x*(K y x)) z) x) = ((K (T z y) x)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e8424 x z y))) (e97 x ((K (T z y) x)*(K x y))))
theorem e8426 [Identities X] (x y z : X) : (b (T (s (x*y) x) z) y) = ((K (T z x) y)*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j z) y)) (Eq.symm (e2350 x y)))) (e8425 y x z))
theorem e8427 [Identities X] (x y z : X) : (b (T (s (x*y) x) z) y) = ((K y x)*(K (T z x) y)) :=
  (Eq.symm (Eq.trans (e2653 y x (T z x)) (Eq.symm (e8426 x y z))))
theorem e8428 [Identities X] (x y z u : X) : ((K x y)*(K (T ((L x z u)*y) y) x)) = (b (L x y (L x z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e2977 y x z u))) (e8427 y x ((L x z u)*y))))
theorem e8429 [Identities X] (x y z u : X) : ((K x y)*(K ((L x z u)*y) x)) = (b (L x y (L x z u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e8419 x z u y))) (e8428 x y z u))
theorem e8430 [Identities X] (x y z u : X) : ((K ((L x y z)*u) x)*(K x u)) = (b (L x u (L x y z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8429 x u y z)) (e2653 x u ((L x y z)*u))))
theorem e8431 [Identities X] (x y z u : X) : (b (L x y (L x z u)) x) = (a x y (L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8415 x z u y)) (e8430 x z u y)))
theorem e8432 [Identities X] (x y z u : X) : (K x (T ((L x y z)*u) u)) = (K x ((L x y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14 ((L x y z)*u)))) (e2986 x ((L x y z)*u) y z u)))
theorem e8433 [Identities X] (x y z : X) : ((x*(K y x))*(K x (T z y))) = (T (x*(K y x)) z) :=
  (Eq.symm (Eq.trans (e2349 (x*(K y x)) z) (congrArg (fun j : X => ((x*(K y x))*j)) (e2969 x y z))))
theorem e8434 [Identities X] (x y z : X) : (b x (T (x*(K y x)) z)) = ((K y x)*(K x (T z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e8433 x y z))) (e7515 x y (K x (T z y))))
theorem e8435 [Identities X] (x y z u : X) : ((K x y)*(K y (T ((L y z u)*x) x))) = (b y (L y x (L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (e2978 y x z u))) (e8434 y x ((L y z u)*x))))
theorem e8436 [Identities X] (x y z u : X) : ((K x y)*(K y ((L y z u)*x))) = (b y (L y x (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e8432 y z u x))) (e8435 x y z u))
theorem e8437 [Identities X] (x y z u w : X) : ((L (K x y) z (L y u w))*((L y u w)*z)) = ((L y u w)*(z*(K x (T y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L y u w)*(z*j))) (e3891 x y u w z))) (e7532 (L y u w) z x y)))
theorem e8438 [Identities X] (x y z u w : X) : ((L (K x y) z (L y u w))*((L y u w)*z)) = ((L y u w)*((K x y)*z)) :=
  (Eq.trans (e8437 x y z u w) (congrArg (fun j : X => ((L y u w)*j)) (e2557 z x y)))
theorem e8439 [Identities X] (x y z u w : X) : ((L x y z)*((K u x)*w)) = ((K u x)*((L x y z)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((L x y z)*w))) (e2480 u x w y z))) (e8438 u x w y z)))
theorem e8440 [Identities X] (x y z u w : X) : ((K x y)*((L y z u)*(w*(K y x)))) = ((L y z u)*(T w (K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L y z u)*j)) (e3615 x y w))) (e8439 y z u x (w*(K y x)))))
theorem e8441 [Identities X] (x y z u w : X) : ((K x y)*((L y z u)*(w*(K y x)))) = (T ((L y z u)*w) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2465 y z u w x))) (e5593 x y ((L y z u)*w)))
theorem e8442 [Identities X] (x y z u w : X) : (T ((L x y z)*u) (K w x)) = ((L x y z)*(T u (K x w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8440 w x y z u)) (e8441 w x y z u)))
theorem e8443 [Identities X] (x y z u w : X) : (T ((L x y z)*u) (K x w)) = ((L x y z)*(T u (K x w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8442 x y z u w)) (e2623 ((L x y z)*u) w x)))
theorem e8444 [Identities X] (x y z u w : X) : (((L x y z)*u)*(K x (K w u))) = (T ((L x y z)*u) (K x w)) :=
  (Eq.trans (e2638 (L x y z) u x w) (Eq.symm (e8443 x y z u w)))
theorem e8445 [Identities X] (x y z u w : X) : (K x (K y ((L y z u)*w))) = (K y (K x w)) :=
  (Eq.symm (e2 ((L y z u)*w) (K x (K y ((L y z u)*w))) (T ((L y z u)*w) (K y x)) (K y (K x w)) (e2621 ((L y z u)*w) x y) (e8444 y z u w x)))
theorem e8446 [Identities X] (x y z u w : X) : (K x (K y ((L y z u)*w))) = (K x (K y w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8445 x y z u w))) (e2620 y x w))
theorem e8447 [Identities X] (x y z u w v5 : X) : (K x ((K y z)*(K z ((L z u w)*v5)))) = ((K x (K y z))*(K x (K z v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (e8446 x z u w v5))) (e6268 x y z ((L z u w)*v5))))
theorem e8448 [Identities X] (x y z u w : X) : (K x ((K y z)*(K z ((L z u w)*y)))) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e8447 x y z u w y))) (e7436 x y z))
theorem e8449 [Identities X] (x y z u w : X) : (K x (b y (L y z (L y u w)))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8436 z y u w))) (e8448 x z y u w))
theorem e8450 [Identities X] (x y : X) : (b (x*(K (b x y) x)) y) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e2236 y x))) (e97 y (s y x)))
theorem e8451 [Identities X] (x y : X) : (b ((b (b x (1:X)) (1:X))*(K (b x y) x)) y) = (s y (b (b x (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b (b x (1:X)) (1:X))*j) y)) (e3272 x y))) (e8450 (b (b x (1:X)) (1:X)) y))
theorem e8452 [Identities X] (x y : X) : (b (b (b x (1:X)) (K (b x y) x)) y) = (s y (b (b x (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e6967 x (b x y)))) (e8451 x y))
theorem e8453 [Identities X] (x y z u w : X) : (s x (b (b (b y (L y z (L y u w))) (1:X)) (1:X))) = (b (b (b (b y (L y z (L y u w))) (1:X)) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b (b y (L y z (L y u w))) (1:X)) j) x)) (e8449 (b (b y (L y z (L y u w))) x) y z u w))) (e8452 (b y (L y z (L y u w))) x)))
theorem e8454 [Identities X] (x y z u w : X) : (s x (b (b (b y (L y z (L y u w))) (1:X)) (1:X))) = (b (b (b (L y z (L y u w)) y) (1:X)) x) :=
  (Eq.trans (e8453 x y z u w) (congrArg (fun j : X => (b (b j (1:X)) x)) (e5925 y z (L y u w))))
theorem e8455 [Identities X] (x y z u w : X) : (s x (b (b (b y (L y z (L y u w))) (1:X)) (1:X))) = (b (b (a y z (L y u w)) (1:X)) x) :=
  (Eq.trans (e8454 x y z u w) (congrArg (fun j : X => (b (b j (1:X)) x)) (e8431 y z u w)))
theorem e8456 [Identities X] (x y z u w : X) : (s x (b (b (L y z (L y u w)) y) (1:X))) = (b (b (a y z (L y u w)) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (b j (1:X)))) (e5925 y z (L y u w)))) (e8455 x y z u w))
theorem e8457 [Identities X] (x y z u w : X) : (s x (b (a y z (L y u w)) (1:X))) = (b (b (a y z (L y u w)) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (b j (1:X)))) (e8431 y z u w))) (e8456 x y z u w))
theorem e8458 [Identities X] (x y z u : X) : (s x ((K y z)*(K u y))) = (x*((K z y)*(K y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K z y)*(K y u)))) (e17 x ((K y z)*(K u y))))) (e6234 (s x ((K y z)*(K u y))) y z u)))
theorem e8459 [Identities X] (x y z u w : X) : (x*((K y z)*(K z (y*(L z u w))))) = (s x (a z y (L z u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e6094 z y u w))) (e8458 x z y (y*(L z u w)))))
theorem e8460 [Identities X] (x y z u : X) : ((K x y)*(K y (x*(L y z u)))) = (b (a y x (L y z u)) (1:X)) :=
  (e2 ((b (1:X) (a y x (L y z u)))*(1:X)) (b (a y x (L y z u)) (1:X)) (s ((b (1:X) (a y x (L y z u)))*(1:X)) (a y x (L y z u))) ((K x y)*(K y (x*(L y z u)))) (e2206 (1:X) (a y x (L y z u))) (e8459 ((b (1:X) (a y x (L y z u)))*(1:X)) x y z u))
theorem e8461 [Identities X] (x y z u w : X) : (x*(b (a y z (L y u w)) (1:X))) = (s x (a y z (L y u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e8460 z y u w))) (e8459 x z y u w))
theorem e8462 [Identities X] (x y z u w : X) : (s x (b (a y z (L y u w)) (1:X))) = (x*(a y z (L y u w))) :=
  (Eq.symm (e16 (s x (b (a y z (L y u w)) (1:X))) (b (a y z (L y u w)) (1:X)) (s (x*(a y z (L y u w))) (a y z (L y u w))) (x*(a y z (L y u w))) (Eq.symm (e22 x (a y z (L y u w)) (b (a y z (L y u w)) (1:X)))) (e8461 (x*(a y z (L y u w))) y z u w)))
theorem e8463 [Identities X] (x y z u w : X) : (b (b (a x y (L x z u)) (1:X)) w) = (w*(a x y (L x z u))) :=
  (Eq.trans (Eq.symm (e8457 w x y z u)) (e8462 w x y z u))
theorem e8464 [Identities X] (x y z u w v5 : X) : (b ((b (b x y) y)*(L (K z u) w v5)) (T x (b x y))) = (L (K u z) w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x (b x y)))) (e1840 x y (L (K z u) w v5)))) (e2478 (T x (b x y)) z u w v5))
theorem e8465 [Identities X] (x y z u w v5 v6 : X) : (L (K x y) (L x z u) w) = (b ((b (b v5 v6) v6)*(K y x)) (T v5 (b v5 v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b (b v5 v6) v6)*j) (T v5 (b v5 v6)))) (e3698 y x z u w))) (e8464 v5 v6 y x (L x z u) w)))
theorem e8466 [Identities X] (x y z u : X) : (b ((b (b x y) y)*(K z u)) (T x (b x y))) = (K u z) :=
  (Eq.symm (e2 ((b (b x y) y)*(K z u)) (b ((b (b x y) y)*(K z u)) (T x (b x y))) (b (b x y) y) (K u z) (Eq.symm (e2178 x y ((b (b x y) y)*(K z u)))) (e2474 (b (b x y) y) z u)))
theorem e8467 [Identities X] (x y z u w : X) : (L (K x y) (L x z u) w) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e8465 x y z u w (1:X) (1:X)))) (e8466 (1:X) (1:X) y x))
theorem e8468 [Identities X] (x y z u w : X) : (K x (b (b y z) (L x u w))) = (K x (b z (y*(L x u w)))) :=
  (Eq.trans (Eq.symm (e8467 x (b (b y z) (L x u w)) u w y)) (e2897 x y z (L x u w)))
theorem e8469 [Identities X] (x y z : X) : (a x y z) = (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (1:X)) (1:X))) (e267 x y z))) (e5940 x y z)))
theorem e8470 [Identities X] (x y z : X) : ((R x y z)*(R (b (R x y z) (1:X)) x (b x (1:X)))) = (R (x*(T ((1:X)*(b x (1:X))) x)) y z) :=
  (Eq.trans (e1514 x y z x (b x (1:X))) (congrArg (fun j : X => (R (x*j) y z)) (e4932 x (1:X))))
theorem e8471 [Identities X] (x y z : X) : (R (x*(T ((1:X)*(b x (1:X))) x)) y z) = (a (s (1:X) (R x y z)) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (e8470 x y z)) (e5782 (R x y z) x))
theorem e8472 [Identities X] (x y z : X) : (a (s (1:X) (R x y z)) x (b x (1:X))) = (R (x*(T (b x (1:X)) x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*(T j x)) y z)) (e8 (b x (1:X))))) (e8471 x y z)))
theorem e8473 [Identities X] (x y z : X) : (a (s (1:X) (R x y z)) x (b x (1:X))) = (K (b (R x y z) (1:X)) x) :=
  (Eq.trans (e8472 x y z) (e3972 x x y z))
theorem e8474 [Identities X] (x y z : X) : (((s (1:X) (R x y z))*(1:X))*(K (b (R x y z) (1:X)) x)) = (((s (1:X) (R x y z))*x)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s (1:X) (R x y z))*(1:X))*j)) (e8473 x y z))) (e4588 (s (1:X) (R x y z)) (1:X) x))
theorem e8475 [Identities X] (x y z : X) : ((s (1:X) (R x y z))*(K (b (R x y z) (1:X)) x)) = (((s (1:X) (R x y z))*x)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b (R x y z) (1:X)) x))) (e11 (s (1:X) (R x y z))))) (e8474 x y z))
theorem e8476 [Identities X] (x y z : X) : (((s (1:X) (R x y z))*x)*(b x (1:X))) = (T (s (1:X) (R x y z)) x) :=
  (Eq.trans (Eq.symm (e8475 x y z)) (e6814 (R x y z) x))
theorem e8477 [Identities X] (x y z : X) : ((s x (R x y z))*(b x (1:X))) = (T (s (1:X) (R x y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e6729 x y z))) (e8476 x y z))
theorem e8478 [Identities X] (x y z : X) : (K (s (1:X) x) (K y z)) = (K y (K z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4232 y z x)) (e2590 y z (s (1:X) x))))
theorem e8479 [Identities X] (x y : X) : (s (K (s (1:X) x) y) x) = (T (s (1:X) x) y) :=
  (e3638 (T (s (1:X) x) y) (1:X) x (K (s (1:X) x) y) (Eq.symm (e2539 (s (1:X) x) y)))
theorem e8480 [Identities X] (x y z : X) : (T (s (1:X) x) (K y z)) = (s (K y (K z x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e8478 x y z))) (e8479 x (K y z))))
theorem e8481 [Identities X] (x y z u : X) : (T (s (1:X) (R x y z)) (K x u)) = (s (1:X) (R x y z)) :=
  (Eq.trans (e8480 (R x y z) x u) (congrArg (fun j : X => (s j (R x y z))) (e5588 x u y z)))
theorem e8482 [Identities X] (x y z u : X) : (T (s (1:X) (R x y z)) (T x u)) = (T (s (1:X) (R x y z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e8481 x y z u))) (e7733 (s (1:X) (R x y z)) x u)))
theorem e8483 [Identities X] (x y z u : X) : (((s x (R y z u))*y)*(R y z u)) = (x*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e17 x (R y z u)))) (e926 (s x (R y z u)) y z u)))
theorem e8484 [Identities X] (x y z u : X) : (s (T ((1:X)*x) y) (R x z u)) = ((s (1:X) (R x z u))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j y) (R x z u))) (e8483 (1:X) x z u))) (e355 (R x z u) x y))
theorem e8485 [Identities X] (x y z u : X) : ((s (1:X) (R x y z))*(T x u)) = (s (T x u) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j u) (R x y z))) (e8 x))) (e8484 x u y z)))
theorem e8486 [Identities X] (x y z u : X) : (b (T x y) (s (T x y) (R x z u))) = (T (s (1:X) (R x z u)) (T x y)) :=
  (Eq.symm (Eq.trans (e13 (s (1:X) (R x z u)) (T x y)) (congrArg (fun j : X => (b (T x y) j)) (e8485 x z u y))))
theorem e8487 [Identities X] (x y z u : X) : (b (T x y) (s (T x y) (R x z u))) = (T (s (1:X) (R x z u)) x) :=
  (Eq.trans (e8486 x y z u) (e8482 x z u y))
theorem e8488 [Identities X] (x y z u : X) : (b (T x y) (b (R x z u) (T x y))) = (T (s (1:X) (R x z u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e6732 x y z u))) (e8487 x y z u))
theorem e8489 [Identities X] (x y z u : X) : (b (T x y) (b (R x z u) (T x y))) = (b (R x z u) (1:X)) :=
  (e117 (T x y) (b (R x z u) (1:X)) (b (R x z u) (T x y)) (e6706 x y z u))
theorem e8490 [Identities X] (x y z : X) : (T (s (1:X) (R x y z)) x) = (b (R x y z) (1:X)) :=
  (Eq.trans (Eq.symm (e8488 x (1:X) y z)) (e8489 x (1:X) y z))
theorem e8491 [Identities X] (x y z : X) : ((s x (R x y z))*(b x (1:X))) = (b (R x y z) (1:X)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8477 x y z))) (e8490 x y z))
theorem e8492 [Identities X] (x y z : X) : ((b (R x y z) x)*(b x (1:X))) = (b (R x y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e6730 x y z))) (e8491 x y z))
theorem e8493 [Identities X] (x y z : X) : (T (b (R x y z) x) (b x (1:X))) = (b (b x (1:X)) (b (R x y z) (1:X))) :=
  (Eq.trans (e13 (b (R x y z) x) (b x (1:X))) (congrArg (fun j : X => (b (b x (1:X)) j)) (e8492 x y z)))
theorem e8494 [Identities X] (x y z : X) : (b (b x (1:X)) (b (R x y z) (1:X))) = (b (R x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5728 x y z)) (e5733 x y z)))
theorem e8495 [Identities X] (x y z : X) : (T (b (R x y z) x) (b x (1:X))) = (b (R x y z) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8493 x y z))) (e8494 x y z))
theorem e8496 [Identities X] (x y z : X) : (K (b (R x y z) x) (b x (1:X))) = (1:X) :=
  (e0 (b (R x y z) x) (b x (1:X)) (e8495 x y z))
theorem e8497 [Identities X] (x y : X) : (T (s (K x (b y (1:X))) y) x) = (s (1:X) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e3645 y x))) (e2592 (s (1:X) y) x))
theorem e8498 [Identities X] (x y z : X) : (T (s (1:X) x) (b (R x y z) x)) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j x) (b (R x y z) x))) (e8496 x y z))) (e8497 (b (R x y z) x) x))
theorem e8499 [Identities X] (x y z u w : X) : (T ((s (1:X) x)*(R (b (s (1:X) x) (1:X)) y z)) (b (R x u w) x)) = ((s (1:X) x)*(R (b (T (s (1:X) x) (b (R x u w) x)) (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (T (s (1:X) x) (b (R x u w) x)) (1:X)) y z))) (e8498 x u w))) (e553 (s (1:X) x) (b (R x u w) x) y z)))
theorem e8500 [Identities X] (x y z u w : X) : (T ((s (1:X) x)*(R (b (s (1:X) x) (1:X)) y z)) (b (R x u w) x)) = ((s (1:X) x)*(R (b (s (1:X) x) (1:X)) y z)) :=
  (Eq.trans (e8499 x y z u w) (congrArg (fun j : X => ((s (1:X) x)*(R (b j (1:X)) y z))) (e8498 x u w)))
theorem e8501 [Identities X] (x y z u w : X) : (T ((s (1:X) x)*(R (b (s (1:X) x) (1:X)) y z)) (b (R x u w) x)) = ((s (1:X) x)*(R x y z)) :=
  (Eq.trans (e8500 x y z u w) (congrArg (fun j : X => ((s (1:X) x)*(R j y z))) (e97 (1:X) x)))
theorem e8502 [Identities X] (x y z u w : X) : (T ((s (1:X) x)*(R (b (s (1:X) x) (1:X)) y z)) (b (R x u w) x)) = (b x (R x y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8501 x y z u w))) (e4784 x y z))
theorem e8503 [Identities X] (x y z u w : X) : (T ((s (1:X) x)*(R x y z)) (b (R x u w) x)) = (b x (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s (1:X) x)*(R j y z)) (b (R x u w) x))) (e97 (1:X) x))) (e8502 x y z u w))
theorem e8504 [Identities X] (x y z u w : X) : (T (b x (R x y z)) (b (R x u w) x)) = (b x (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (R x u w) x))) (e4784 x y z))) (e8503 x y z u w))
theorem e8505 [Identities X] (x y z : X) : (b (b (b x (R x y z)) (1:X)) (1:X)) = (b x (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8504 x y z y z)) (e852 x (R x y z))))
theorem e8506 [Identities X] (x y z : X) : (T (b (b (R (b x (R x y z)) x (y*z)) (1:X)) (1:X)) (x*(y*z))) = (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (b j (1:X)) (1:X)) (x*(y*z)))) (Eq.symm (e7368 x y z)))) (e3234 ((x*y)*z) (x*(y*z))))
theorem e8507 [Identities X] (x y z : X) : (T (R (b (b (b x (R x y z)) (1:X)) (1:X)) x (y*z)) (x*(y*z))) = (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*(y*z)))) (Eq.symm (e1552 (b x (R x y z)) x (y*z))))) (e8506 x y z))
theorem e8508 [Identities X] (x y z : X) : (T (R (b x (R x y z)) x (y*z)) (x*(y*z))) = (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (R j x (y*z)) (x*(y*z)))) (e8505 x y z))) (e8507 x y z))
theorem e8509 [Identities X] (x y z : X) : (T (R (b x y) x z) (x*z)) = (T (b (x*z) (y*z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*z))) (e134 y z x))) (e467 (y*z) (x*z) x))
theorem e8510 [Identities X] (x y z : X) : (T (b (x*(y*z)) ((R x y z)*(y*z))) x) = (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8508 x y z)) (e8509 x (R x y z) (y*z))))
theorem e8511 [Identities X] (x y z : X) : (T (b (x*(y*z)) ((x*y)*z)) x) = (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (x*(y*z)) j) x)) (e72 x y z))) (e8510 x y z))
theorem e8512 [Identities X] (x y z : X) : (b (b (b (x*(y*z)) ((x*y)*z)) (1:X)) (1:X)) = (T (a x y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e267 x y z)))) (e8511 x y z)))
theorem e8513 [Identities X] (x y z : X) : (T (a x y z) x) = (a x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e8469 x y z))) (e8512 x y z)))
theorem e8514 [Identities X] (x y z : X) : ((a x y z)*x) = (x*(a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e8513 x y z))) (e23 x (a x y z))))
theorem e8515 [Identities X] (x y z : X) : ((s (K x y) z)*(z*(K y x))) = (a (s (K x y) z) z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3071 x y z (s (K x y) z))) (e118 (K x y) (K y x) z)))
theorem e8516 [Identities X] (x y z : X) : (b ((s (K x y) z)*(z*(K y x))) (s (K x y) z)) = (s (1:X) (s z (K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (K x y) z)*j) (s (K x y) z))) (e2795 z x y))) (e775 (K x y) z))
theorem e8517 [Identities X] (x y z : X) : (b ((s (K x y) z)*(z*(K y x))) (s (K x y) z)) = (s (1:X) (z*(K y x))) :=
  (Eq.trans (e8516 x y z) (congrArg (fun j : X => (s (1:X) j)) (e2795 z x y)))
theorem e8518 [Identities X] (x y z : X) : (((s (K x y) z)*(z*(K y x)))*(s (1:X) (z*(K y x)))) = (s (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s (K x y) z)*(z*(K y x)))*j)) (e8517 x y z))) (e3 ((s (K x y) z)*(z*(K y x))) (s (K x y) z)))
theorem e8519 [Identities X] (x y z : X) : ((a (s (K x y) z) z (K x y))*(s (1:X) (z*(K y x)))) = (s (K x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (1:X) (z*(K y x))))) (e8515 x y z))) (e8518 x y z))
theorem e8520 [Identities X] (x y z : X) : (T (x*y) x) = (y*z) → (R x y x) = z :=
  fun h1 => (e24 y (R x y x) z (Eq.trans (e2315 y x) h1))
theorem e8521 [Identities X] (x y z : X) : (R (K x y) z (K x y)) = (K x y) :=
  (e8520 (K x y) z (K x y) (e5271 x y z))
theorem e8522 [Identities X] (x y z : X) : (L (K x y) z (K x y)) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z (K x y))) (e8521 x y z))) (e2295 (K x y) z))
theorem e8523 [Identities X] (x y z u w : X) : (T (L (K x y) z u) ((K x y)*w)) = (T (L (K x y) z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (L j z u) w)) (e8522 x y w))) (e621 (K x y) w z u)))
theorem e8524 [Identities X] (x y z u w : X) : (T (L (K x y) z u) ((K y x)*w)) = (T (L (K x y) z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (L (K x y) z u) j)) (e2615 x y w))) (e8523 x y z u ((K y x)*w))))
theorem e8525 [Identities X] (x y z : X) : (((K x y)*z)*(K y x)) = ((K x y)*(z*(K y x))) :=
  (Eq.symm (Eq.trans (e3615 x y z) (Eq.symm (e2545 x y z))))
theorem e8526 [Identities X] (x y z : X) : (L (K x y) z (K y x)) = (K x y) :=
  (e230 (K y x) z (K x y) (K x y) (e8525 y x z))
theorem e8527 [Identities X] (x y z u w : X) : (L (L (K x y) z u) w (K y x)) = (L (K x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e8526 x y w))) (e190 (K x y) w (K y x) z u)))
theorem e8528 [Identities X] (x y z u w : X) : ((K x y)*(z*(T (L (K y x) u w) ((K x y)*z)))) = ((L (K y x) u w)*((K x y)*z)) :=
  (Eq.trans (e3085 (K x y) z (L (K y x) u w)) (congrArg (fun j : X => (j*((K x y)*z))) (e8527 y x u w z)))
theorem e8529 [Identities X] (x y z u w : X) : ((K x y)*(z*(T (L (K y x) u w) z))) = ((L (K y x) u w)*((K x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(z*j))) (e8524 y x u w z))) (e8528 x y z u w))
theorem e8530 [Identities X] (x y z u w : X) : ((L (K x y) z u)*((K y x)*w)) = ((K y x)*((L (K x y) z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y x)*j)) (e23 w (L (K x y) z u)))) (e8529 y x w z u)))
theorem e8531 [Identities X] (x y z u w : X) : ((K x y)*(z*(L (T (K y x) z) u w))) = (((K x y)*(L (b (K x y) (1:X)) u w))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(z*(L j u w)))) (e7978 z x y))) (e646 (K x y) z u w))
theorem e8532 [Identities X] (x y z u w : X) : (((K x y)*(L (b (K x y) (1:X)) z u))*w) = ((K x y)*((L (K y x) z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e77 w (K y x) z u))) (e8531 x y w z u)))
theorem e8533 [Identities X] (x y z u w : X) : (((K x y)*(L (K y x) z u))*w) = ((K x y)*((L (K y x) z u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(L j z u))*w)) (e2399 x y))) (e8532 x y z u w))
theorem e8534 [Identities X] (x y z u w : X) : ((K x y)*((L (K y x) z u)*w)) = ((a u z (K x y))*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e3071 x y z u))) (e8533 x y z u w)))
theorem e8535 [Identities X] (x y z u w : X) : ((L (K x y) z u)*((K y x)*w)) = ((a u z (K y x))*w) :=
  (Eq.trans (Eq.symm (Eq.symm (e8530 x y z u w))) (e8534 y x z u w))
theorem e8536 [Identities X] (x y z u w : X) : ((a x y (K z u))*((L (K z u) y x)*w)) = ((K z u)*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z u)*j)) (e7213 u z y x w))) (e8534 z u y x ((L (K z u) y x)*w))))
theorem e8537 [Identities X] (x y z u w : X) : (b (a x y (K z u)) ((K z u)*w)) = ((L (K z u) y x)*w) :=
  (e117 (a x y (K z u)) ((L (K z u) y x)*w) ((K z u)*w) (e8536 x y z u w))
theorem e8538 [Identities X] (x y z u w : X) : ((L (K x y) z u)*((K y x)*w)) = (b (a u z (K x y)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a u z (K x y)) j)) (e2615 x y w))) (e8537 u z x y ((K y x)*w))))
theorem e8539 [Identities X] (x y z u w : X) : (b (a x y (K z u)) w) = ((a x y (K u z))*w) :=
  (Eq.symm (Eq.trans (Eq.symm (e8535 z u y x w)) (e8538 z u y x w)))
theorem e8540 [Identities X] (x y z u w : X) : ((a x y (K z u))*((a x y (K u z))*w)) = w :=
  (e2614 (a x y (K z u)) (a x y (K u z)) w ((a x y (K z u))*((a x y (K u z))*w)) (e8539 x y z u ((a x y (K z u))*((a x y (K u z))*w))))
theorem e8541 [Identities X] (x y z : X) : ((a (s (K x y) z) z (K y x))*(s (K x y) z)) = (s (1:X) (z*(K y x))) :=
  (e2 (a (s (K x y) z) z (K x y)) (s (1:X) (z*(K y x))) (s (K x y) z) ((a (s (K x y) z) z (K y x))*(s (K x y) z)) (e8519 x y z) (e8540 (s (K x y) z) z x y (s (K x y) z)))
theorem e8542 [Identities X] (x y z : X) : ((s (K x y) z)*(a (s (K x y) z) z (K y x))) = (s (1:X) (z*(K y x))) :=
  (Eq.trans (Eq.symm (e8514 (s (K x y) z) z (K y x))) (e8541 x y z))
theorem e8543 [Identities X] (x y z u w : X) : ((x*(L (K y z) u w))*(L (K z y) u w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(L (K y z) u w))*j)) (e2478 x y z u w))) (e3 (x*(L (K y z) u w)) x))
theorem e8544 [Identities X] (x y z u : X) : ((x*(y*(K z u)))*(L (K u z) y x)) = (x*y) :=
  (e16 (x*y) (L (K z u) y x) (x*(y*(K z u))) ((x*(y*(K z u)))*(L (K u z) y x)) (e37 x y (K z u)) (e8543 (x*(y*(K z u))) u z y x))
theorem e8545 [Identities X] (x y z u w : X) : (K x (y*(L (K x z) u w))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2964 x z u w))) (e6026 x y (b (L (s (1:X) z) u w) (1:X))))
theorem e8546 [Identities X] (x y z u : X) : (K x (y*(z*(K u x)))) = (K x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8544 y z u x))) (e8545 x (y*(z*(K u x))) u z y)))
theorem e8547 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(a u w (K x v5))))) = (K x (y*(z*(L (K v5 x) w u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e4621 z u w x v5))) (e8546 x y (z*(a u w (K x v5))) v5)))
theorem e8548 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(L (K u x) w v5)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e3062 u w v5 x))) (e8546 x y z (s (1:X) (L (s (1:X) u) w v5))))
theorem e8549 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(a u w (K x v5))))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8547 x y z u w v5))) (e8548 x y z v5 w u))
theorem e8550 [Identities X] (x y z u : X) : (K x (y*(s (1:X) (z*(K x u))))) = (K x (y*(s (K u x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e8542 u x z))) (e8549 x y (s (K u x) z) (s (K u x) z) z u))
theorem e8551 [Identities X] (x y z u : X) : (K x (y*(b (z*(K x u)) (1:X)))) = (K x (y*(s (K u x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8550 x y z u)) (e3220 x y (z*(K x u)))))
theorem e8552 [Identities X] (x y z u w : X) : ((K x (K y z))*(b ((K x u)*z) w)) = (b (T ((K x u)*z) (K x y)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b ((K x u)*z) w))) (e4213 x u z y))) (e7838 ((K x u)*z) x y w))
theorem e8553 [Identities X] (x y z u : X) : ((K x (K y z))*(b ((K x y)*z) u)) = (b (z*(K x y)) u) :=
  (Eq.trans (e8552 x y z y u) (congrArg (fun j : X => (b j u)) (e5271 x y z)))
theorem e8554 [Identities X] (x y z u : X) : (K x (y*(z*(K x u)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e37 y z (K x u)))) (e8545 x (y*z) u z y))
theorem e8555 [Identities X] (x y z u : X) : (K x (y*((K x z)*u))) = (K x (y*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e2557 u x z))) (e8554 x y u (T z u)))
theorem e8556 [Identities X] (x y z u w : X) : (K x (y*(b ((K x z)*u) w))) = (K x (y*(b (u*(K x z)) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e8553 x z u w))) (e8555 x y (K z u) (b ((K x z)*u) w))))
theorem e8557 [Identities X] (x y z u : X) : (K x (y*(b ((K x z)*u) (1:X)))) = (K x (y*(s (K z x) u))) :=
  (Eq.trans (e8556 x y z u (1:X)) (e8551 x y u z))
theorem e8558 [Identities X] (x y z : X) : (T ((K (b x (1:X)) x)*y) z) = ((K (b x (1:X)) x)*(T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(T j z))) (e1963 x y))) (e7949 x ((K (b x (1:X)) x)*y) z)))
theorem e8559 [Identities X] (x y z : X) : (T ((K (b x (1:X)) x)*y) z) = ((T y z)*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8558 x y z))) (e579 x (T y z)))
theorem e8560 [Identities X] (x y z : X) : (T (x*(K (b y (1:X)) y)) z) = ((T x z)*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e579 y x))) (e8559 y x z))
theorem e8561 [Identities X] (x y z u : X) : (b x (T (y*(K (b z (1:X)) z)) u)) = ((b x (T y u))*(K (b z (1:X)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e8560 y z u)))) (e3412 x (T y u) z))
theorem e8562 [Identities X] (x y z u w : X) : (K (b (x*((K y (b y (1:X)))*z)) u) w) = (K (b (x*z) u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j u) w)) (e3408 y x z))) (e7133 y (x*z) u w))
theorem e8563 [Identities X] (x y z u w : X) : (K (b (x*(s (s (1:X) y) z)) u) w) = (K (b (x*(s (b y (1:X)) z)) u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (x*j) u) w)) (e2182 y z))) (e8562 x y (s (b y (1:X)) z) u w))
theorem e8564 [Identities X] (x y z : X) : ((s (1:X) x)*(T (b (s (1:X) x) y) z)) = (b x (T (x*y) z)) :=
  (Eq.trans (e102 x y z) (e2042 y x z))
theorem e8565 [Identities X] (x y z u : X) : ((s (s (1:X) x) y)*(T (b (s (s (1:X) x) y) z) u)) = (s (b x (T (x*(z*y)) u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e8564 x (z*y) u))) (e755 (s (1:X) x) z y u)))
theorem e8566 [Identities X] (x y z : X) : ((s (s (1:X) x) y)*(T (b (s (s (1:X) x) y) (b y (1:X))) z)) = (s (b x (T (x*(K (b y (1:X)) y)) z)) y) :=
  (Eq.trans (e8565 x y (b y (1:X)) z) (congrArg (fun j : X => (s (b x (T (x*j) z)) y)) (Eq.symm (e27 y))))
theorem e8567 [Identities X] (x y z : X) : (b x (K (b (x*(s (s (1:X) y) x)) (1:X)) z)) = (s (b y (T (y*(K (b x (1:X)) x)) z)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e7331 x (s (s (1:X) y) x) z))) (e8566 y x z))
theorem e8568 [Identities X] (x y z : X) : (b x (K (b (x*(s (b y (1:X)) x)) (1:X)) z)) = (s (b y (T (y*(K (b x (1:X)) x)) z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e8563 x y x (1:X) z))) (e8567 x y z))
theorem e8569 [Identities X] (x y z : X) : (b x (K (b (x*(s (b y (1:X)) x)) (1:X)) z)) = (s ((b y (T y z))*(K (b x (1:X)) x)) x) :=
  (Eq.trans (e8568 x y z) (congrArg (fun j : X => (s j x)) (e8561 y y x z)))
theorem e8570 [Identities X] (x y z : X) : (b x (K (b (x*(s (b y (1:X)) x)) (1:X)) z)) = (s ((K y z)*(K (b x (1:X)) x)) x) :=
  (Eq.trans (e8569 x y z) (congrArg (fun j : X => (s (j*(K (b x (1:X)) x)) x)) (Eq.symm (e2348 y z))))
theorem e8571 [Identities X] (x y : X) : ((s x (T y (b y (1:X))))*y) = (x*(K (b y (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*y)) (Eq.symm (e145 y (1:X))))) (e856 x y))
theorem e8572 [Identities X] (x y : X) : (s (x*(K (b y (1:X)) y)) y) = (s x (T y (b y (1:X)))) :=
  (e19 (s x (T y (b y (1:X)))) y (x*(K (b y (1:X)) y)) (e8571 x y))
theorem e8573 [Identities X] (x y z : X) : (b x (K (b (x*(s (b y (1:X)) x)) (1:X)) z)) = (s (K y z) (T x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8570 x y z))) (e8572 (K y z) x))
theorem e8574 [Identities X] (x y z : X) : (K (b (x*(s (b y (1:X)) x)) (1:X)) z) = (x*(s (K y z) (T x (b x (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e8573 x y z))) (e3 x (K (b (x*(s (b y (1:X)) x)) (1:X)) z))))
theorem e8575 [Identities X] (x y z : X) : (K (b (x*(s (b y (1:X)) x)) (1:X)) z) = (x*(s (K y z) (b (b x (1:X)) (1:X)))) :=
  (Eq.trans (e8574 x y z) (congrArg (fun j : X => (x*(s (K y z) j))) (e145 x (1:X))))
theorem e8576 [Identities X] (x y z u : X) : (K x (s y (K z (b z (K u x))))) = (K x (s y (z*(s (K u x) z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e4195 z (K u x)))) (e4021 x y (K z (b z (K u x))) u)))
theorem e8577 [Identities X] (x y z u : X) : (K x (s y (z*(s (K u x) z)))) = (K x (y*(K (b z (K u x)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2795 y z (b z (K u x))))) (e8576 x y z u)))
theorem e8578 [Identities X] (x y z u : X) : (s x (y*(z*(K (b u (1:X)) u)))) = ((K u (b u (1:X)))*(s x (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e6935 u y z))) (e6941 x u (y*z)))
theorem e8579 [Identities X] (x y z u : X) : ((K (b x (1:X)) x)*(s y (z*(u*(K (b x (1:X)) x))))) = (s y (z*u)) :=
  (e1824 x (s y (z*u)) (s y (z*(u*(K (b x (1:X)) x)))) (Eq.symm (e8578 y z u x)))
theorem e8580 [Identities X] (x y z : X) : (s x ((K y (b y (1:X)))*z)) = ((K (b y (1:X)) y)*(s x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b y (1:X)) y)*(s x j))) (e1868 y z))) (e8579 y x (K y (b y (1:X))) z)))
theorem e8581 [Identities X] (x y z u : X) : (K x (s y ((K z (b z (1:X)))*u))) = (K x (s y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e8580 y z u)))) (e3219 x z (s y u)))
theorem e8582 [Identities X] (x y z u : X) : (K x (s y ((b (b z (1:X)) (1:X))*u))) = (K x (s y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e943 z u))) (e8581 x y z (z*u)))
theorem e8583 [Identities X] (x y z u : X) : (K x (y*(K (b (b (b z (1:X)) (1:X)) (K u x)) (b (b z (1:X)) (1:X))))) = (K x (s y (z*(s (K u x) (b (b z (1:X)) (1:X)))))) :=
  (Eq.trans (Eq.symm (e8577 x y (b (b z (1:X)) (1:X)) u)) (e8582 x y z (s (K u x) (b (b z (1:X)) (1:X)))))
theorem e8584 [Identities X] (x y z u : X) : (K x (y*(K (b (b (b z (1:X)) (1:X)) (K u x)) (b (b z (1:X)) (1:X))))) = (K x (s y (K (b (z*(s (b u (1:X)) z)) (1:X)) x))) :=
  (Eq.trans (e8583 x y z u) (congrArg (fun j : X => (K x (s y j))) (Eq.symm (e8575 z u x))))
theorem e8585 [Identities X] (x y z u : X) : (K x (y*(K (b (b (b z (1:X)) (1:X)) (K u x)) (b (b z (1:X)) (1:X))))) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e8584 x y z u))) (e2744 x y (b (z*(s (b u (1:X)) z)) (1:X))))
theorem e8586 [Identities X] (x y z u : X) : (K x (y*(K (b z (K u x)) z))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e3272 z (K u x)))) (e8585 x y z u))
theorem e8587 [Identities X] (x y z u : X) : (K x (y*(s (K z x) u))) = (K x (y*(b u (K z x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2804 y (K z x) u))) (e8586 x (y*(s (K z x) u)) u z)))
theorem e8588 [Identities X] (x y z u w : X) : ((L (T (K x y) z) u w)*z) = (z*(L (K x y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j u w)*z)) (e2591 x y z))) (e2790 (K x y) z u w))
theorem e8589 [Identities X] (x y z : X) : (((s (1:X) x)*((K y z)*x))*x) = (x*(L (K y z) x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e5070 (K y z) x))) (e8588 y z x x (b x (1:X))))
theorem e8590 [Identities X] (x y z u w : X) : (K x (b (L (T (b y (1:X)) z) u w) (1:X))) = (L (T (K x y) z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e2535 x y z))) (e2436 x (T (b y (1:X)) z) u w)))
theorem e8591 [Identities X] (x y z u w : X) : (K (b (L (T (b x (1:X)) y) z u) (1:X)) w) = (L (T (K x w) y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e2532 x y w))) (e2383 (T (b x (1:X)) y) w z u)))
theorem e8592 [Identities X] (x y z u w v5 : X) : ((K x (b (L (T (b y (1:X)) z) u w) (1:X)))*v5) = (b (L (T (K y x) z) u w) v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j v5)) (e8591 y z u w x))) (e2524 (b (L (T (b y (1:X)) z) u w) (1:X)) x v5)))
theorem e8593 [Identities X] (x y z u w v5 : X) : (b (L (T (K x y) z) u w) v5) = ((L (T (K y x) z) u w)*v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (e8590 y x z u w))) (e8592 y x z u w v5)))
theorem e8594 [Identities X] (x y z u : X) : ((L (T (K x y) z) z (b z (1:X)))*u) = (b ((s (1:X) z)*((K y x)*z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e5070 (K y x) z))) (e8593 y x z z (b z (1:X)) u)))
theorem e8595 [Identities X] (x y z u : X) : (b ((s (1:X) x)*((K y z)*x)) u) = (((s (1:X) x)*((K z y)*x))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e5070 (K z y) x))) (e8594 z y x u)))
theorem e8596 [Identities X] (x y z : X) : ((K x y)*(b (T y x) z)) = (b (T (T y x) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T y x) z))) (e2801 x y))) (e2842 x (T y x) z))
theorem e8597 [Identities X] (x y z u : X) : (x*((K y x)*(b (T x z) u))) = ((K y x)*((K z x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y x)*j)) (e2523 x z u))) (e3474 y x (b (T x z) u))))
theorem e8598 [Identities X] (x y z : X) : ((K x y)*((K x y)*z)) = (y*(b (T (T y x) x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e8596 x y z))) (e8597 y x x z)))
theorem e8599 [Identities X] (x y z : X) : (R (T (s x y) (y*z)) y z) = (b (y*z) (x*z)) :=
  (Eq.trans (Eq.symm (e5031 x z y (y*z))) (e43 (x*z) (y*z)))
theorem e8600 [Identities X] (x y z u : X) : (b (x*(R (s y x) z u)) (y*(R (s y x) z u))) = (T (s y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e2317 (s y x) x z u)) (e8599 y x (R (s y x) z u))))
theorem e8601 [Identities X] (x y z u : X) : (b (x*(R (s y x) z u)) (y*(R (s y x) z u))) = (b x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e8600 x y z u))) (e43 y x))
theorem e8602 [Identities X] (x y : X) : (b ((s (1:X) x)*(y*x)) (y*(R (s y (s (1:X) x)) (b x (1:X)) x))) = (b (s (1:X) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (1:X) x)*j) (y*(R (s y (s (1:X) x)) (b x (1:X)) x)))) (e1080 y x))) (e8601 (s (1:X) x) y (b x (1:X)) x))
theorem e8603 [Identities X] (x y : X) : (b ((s (1:X) x)*(y*x)) (y*(y*x))) = (b (s (1:X) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s (1:X) x)*(y*x)) (y*j))) (e1080 y x))) (e8602 x y))
theorem e8604 [Identities X] (x y z : X) : ((K x (b x (1:X)))*(y*(b (s (1:X) x) z))) = (y*(b (b x (1:X)) z)) :=
  (Eq.trans (e3408 x y (b (s (1:X) x) z)) (congrArg (fun j : X => (y*j)) (e1984 x z)))
theorem e8605 [Identities X] (x y z u : X) : (K x (y*(b (s (1:X) z) u))) = (K x (y*(b (b z (1:X)) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8604 z y u))) (e4756 x z (y*(b (s (1:X) z) u)))))
theorem e8606 [Identities X] (x y z u : X) : (K x (y*(b ((s (1:X) z)*(u*z)) (u*(u*z))))) = (K x (y*(b (b z (1:X)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (Eq.symm (e8603 z u)))) (e8605 x y z u))
theorem e8607 [Identities X] (x y z u w : X) : (K x (y*(b ((s (1:X) z)*((K u w)*z)) (w*(b (T (T w u) u) z))))) = (K x (y*(b (b z (1:X)) (K u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b ((s (1:X) z)*((K u w)*z)) j)))) (e8598 u w z))) (e8606 x y z (K u w)))
theorem e8608 [Identities X] (x y z u w : X) : (K x (y*(((s (1:X) z)*((K u w)*z))*(u*(b (T (T u w) w) z))))) = (K x (y*(b (b z (1:X)) (K w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e8595 z w u (u*(b (T (T u w) w) z))))) (e8607 x y z w u))
theorem e8609 [Identities X] (x y z u : X) : (((K x y)*z)*(K x u)) = ((K x y)*(z*(K x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (e2892 x u z y))) (e37 (K x y) z (K x u)))
theorem e8610 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(K u (K y z))) = (x*(u*(K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(u*(K y z)))) (e7682 x y z u z))) (e3018 x (K y z) u)))
theorem e8611 [Identities X] (x y z u w : X) : ((x*((K y z)*((K y u)*w)))*(K ((K y u)*w) (K y z))) = (x*((K y u)*(w*(K y z)))) :=
  (Eq.trans (e8610 x y z ((K y u)*w)) (congrArg (fun j : X => (x*j)) (e8609 y u w z)))
theorem e8612 [Identities X] (x y z u : X) : ((x*(y*(b (T (T y z) z) u)))*(K ((K z y)*u) (K z y))) = (x*((K z y)*(u*(K z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K ((K z y)*u) (K z y)))) (e8598 z y u))) (e8611 x z y y u))
theorem e8613 [Identities X] (x y z u : X) : ((x*(y*(b (T (T y z) z) u)))*(K z (K y u))) = (x*((K z y)*(u*(K z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*(b (T (T y z) z) u)))*j)) (e4213 z y u y))) (e8612 x y z u))
theorem e8614 [Identities X] (x y z u : X) : ((x*(y*(b (T (T y z) z) u)))*(K y (K z u))) = (x*((K z y)*(u*(K z y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*(b (T (T y z) z) u)))*j)) (e2620 z y u))) (e8613 x y z u))
theorem e8615 [Identities X] (x y z u w : X) : (K x (y*(z*((K u x)*(w*(K u x)))))) = (K x (y*(z*(x*(b (T (T x u) u) w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e8614 z x u w))) (e8554 x y (z*(x*(b (T (T x u) u) w))) (K u w)))
theorem e8616 [Identities X] (x y z u w v5 : X) : (K x (y*(z*(L (K x u) w v5)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e2964 x u w v5))) (e8554 x y z (b (L (s (1:X) u) w v5) (1:X))))
theorem e8617 [Identities X] (x y z u w : X) : (K x (y*(z*(u*(K w x))))) = (K x (y*(z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e8544 z u w x))) (e8616 x y (z*(u*(K w x))) w u z)))
theorem e8618 [Identities X] (x y z u w : X) : (K x (y*(z*((K u x)*w)))) = (K x (y*(z*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e2884 w u x))) (e8617 x y z w (s w (s w u))))
theorem e8619 [Identities X] (x y z u w : X) : (K x (y*(z*(x*(b (T (T x u) u) w))))) = (K x (y*(z*(w*(K u x))))) :=
  (Eq.trans (Eq.symm (e8615 x y z u w)) (e8618 x y z u (w*(K u x))))
theorem e8620 [Identities X] (x y z u w : X) : (K x (y*(z*(x*(b (T (T x u) u) w))))) = (K x (y*(z*w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8619 x y z u w))) (e8617 x y z w u))
theorem e8621 [Identities X] (x y z u : X) : (K x (y*(((s (1:X) z)*((K x u)*z))*z))) = (K x (y*(b (b z (1:X)) (K u x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8608 x y z x u)) (e8620 x y ((s (1:X) z)*((K x u)*z)) u z)))
theorem e8622 [Identities X] (x y z u : X) : (K x (y*(z*(L (K x u) z (b z (1:X)))))) = (K x (y*(b (b z (1:X)) (K u x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e8589 z x u))) (e8621 x y z u))
theorem e8623 [Identities X] (x y z u : X) : (K x (y*(b (b z (1:X)) (K u x)))) = (K x (y*z)) :=
  (Eq.trans (Eq.symm (e8622 x y z u)) (e8616 x y z u z (b z (1:X))))
theorem e8624 [Identities X] (x y z u : X) : (K x (y*(b (b (b z (1:X)) (1:X)) u))) = (K x (y*(b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(b j u)))) (e165 (1:X) z))) (e8605 x y (b z (1:X)) u)))
theorem e8625 [Identities X] (x y z u : X) : (K x (y*(b z (K u x)))) = (K x (y*(b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8623 x y (b z (1:X)) u)) (e8624 x y z (K u x))))

end AimBound.Cert
